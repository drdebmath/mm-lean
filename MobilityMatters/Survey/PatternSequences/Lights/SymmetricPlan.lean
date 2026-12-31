module

public import MobilityMatters.Assemble.Plane.Sequence
public import MobilityMatters.Formalization.Framework.SymmetricityPolygon
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.SetTheory.Cardinal.Order

@[expose] public section

/-!
# `pattern-sequences/lights-async`, step S4: the plan of the places (geometry)

Hub task #6867, design B for [Das2020Luminous] Theorem 17 (p. 90595) with `q(start) > 1` and no
central pattern.  This file is plane geometry only and does not import `EventSteps.lean`; the rule is
in `SymmetricDesign.lean`.

One symmetricity class, the **frame**, never moves.  Its `q` points and their centroid divide the
plane into `q` sectors, and a point has a complex coordinate in its sector (`rel`, `Cone`): the point
of the frame has coordinate 1.  A `Plan` gives the places of the other classes in one sector for
every pattern, and the lanes and levels by which the leaders signal the next pattern.  `rank` orders
the classes of the start; `Lights/ClassRank.lean` proves that equal rank means equal class.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| offset from the centre, as a complex number | `rel` | DEFINED |
| direct similarities multiply the offsets from the centroid | `rel_centroid_dirSim` | PROVED |
| an ordering of the classes, the same for all robots (in place of the one of the paper) | `cls`, `rank` | DEFINED |
| the ordering does not depend on the frame of the robot | `cls_dirSim`, `rank_dirSim` | PROVED |
| the ranks are `0, …, α - 1`, equal iff one class | `Ranks` | PROVED in `ClassRank.lean` (`ranks`) |
| places, lanes and levels (design B, not in the paper) | `Cone`, `Plan`, `Plan.Good` | DEFINED |
| every nonzero offset is in exactly one of the `q` sectors (design B, not in the paper) | `Cone.exists_sector`, `Cone.sector_unique` | PROVED (`2 ≤ q` for existence; `a, b < q` for uniqueness) |
| rotations by sectors; coordinate 1 is in the sector | `Cone.exp_sector`, `Cone.rel_rot`, `Cone.one_mem` | PROVED (`0 < q` for `Cone.one_mem`) |
| every sequence without central patterns has a good plan (piece P6) | `PlansExist` | STATED ONLY |

The order in `rank` is a well-order given by choice, on the pairs (configuration, point) up to direct
similarity.  It is a fixed function, so all robots use the same one; it is not an explicit formula.
The explicit key `Das2015.viewKey` has the same property, but its file would bring the import closure
of `SymmetricDesign.lean` to 61 of 60.
-/

namespace MobilityMatters.Survey.PatternSequences.Lights.SymmetricDesign

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane.Sequence
open MobilityMatters.Formalization.Symmetricity

noncomputable section

open Classical

variable {g μ m : ℕ}

/-! ### Offsets and classes -/

/-- The offset of `x` from `c`, as a complex number. -/
def rel (c x : P) : ℂ := pgC x - pgC c

theorem pgC_dirSim (r θ : ℝ) (b x : P) :
    pgC (dirSim r θ b x) = pgC b + r * Complex.exp (θ * Complex.I) * pgC x :=
  MobilityMatters.Formalization.Symmetricity.pgC_dirSim r θ b x

theorem dirSim_injective {r : ℝ} (hr : 0 < r) (θ : ℝ) (b : P) :
    Function.Injective (dirSim r θ b) :=
  MobilityMatters.Formalization.Symmetricity.dirSim_inj hr θ b

/-- A direct similarity multiplies the offsets from the centroid by one complex number. -/
theorem rel_centroid_dirSim {K : Finset P} (hK : K.Nonempty) {r : ℝ} (hr : 0 < r) (θ : ℝ)
    (b x : P) : rel (centroid (K.image (dirSim r θ b))) (dirSim r θ b x) =
      r * Complex.exp (θ * Complex.I) * rel (centroid K) x := by
  have hn : (K.card : ℂ) ≠ 0 := by exact_mod_cast hK.card_pos.ne'
  have hc : pgC (centroid (K.image (dirSim r θ b))) =
      pgC b + r * Complex.exp (θ * Complex.I) * pgC (centroid K) := by
    rw [pgC_centroid, pgC_centroid, Finset.card_image_of_injective _ (dirSim_injective hr θ b),
      Finset.sum_image fun x _ y _ h => dirSim_injective hr θ b h]
    simp only [pgC_dirSim, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    field_simp
  rw [rel, rel, hc, pgC_dirSim]; ring

/-- `(W, y)` is the image of `(V, x)` by a direct similarity. -/
def SamePair (a b : Finset P × P) : Prop :=
  ∃ r > 0, ∃ (θ : ℝ) (t : P), b = (a.1.image (dirSim r θ t), dirSim r θ t a.2)

/-- The point `x` in the configuration `V`, up to direct similarity. -/
def cls (V : Finset P) (x : P) : Quot SamePair := Quot.mk _ (V, x)

theorem cls_dirSim (V : Finset P) {r : ℝ} (hr : 0 < r) (θ : ℝ) (b x : P) :
    cls (V.image (dirSim r θ b)) (dirSim r θ b x) = cls V x :=
  (Quot.sound ⟨r, hr, θ, b, rfl⟩).symm

/-- The rank of the class of `x` among the classes of the set `W`. -/
def rank (W : Finset P) (x : P) : ℕ :=
  ((W.image (cls W)).filter fun c => WellOrderingRel c (cls W x)).card

theorem rank_dirSim (W : Finset P) {r : ℝ} (hr : 0 < r) (θ : ℝ) (b x : P) :
    rank (W.image (dirSim r θ b)) (dirSim r θ b x) = rank W x := by
  unfold rank
  rw [cls_dirSim W hr, Finset.image_image]
  congr 2
  exact Finset.image_congr fun y _ => cls_dirSim W hr θ b y

/-- The ranks number the classes of every configuration with a free centre.  Proved in
`Lights/ClassRank.lean` (`ranks`); the set-up piece P0 takes it as a hypothesis. -/
def Ranks : Prop := ∀ V : Finset P, centroid V ∉ V →
  (∀ x ∈ V, ∀ y ∈ V, rank V x = rank V y ↔ y ∈ orbit V x) ∧ (∀ x ∈ V, rank V x < alpha V) ∧
    ∀ k < alpha V, ∃ x ∈ V, rank V x = k

/-! ### The plan -/

/-- The sector of a point of the frame class: directions in `[0, 2π/q)`. -/
def Cone (q : ℕ) : Set ℂ := {z | z ≠ 0 ∧ 0 ≤ z.arg ∧ z.arg < 2 * Real.pi / q}

/-- The places of the groups in the sector, for every pattern, and the paths of the leaders. -/
structure Plan (m g μ : ℕ) where
  /-- the sequence is not empty -/
  pos : 0 < m
  /-- the place of group `j` in pattern `i` -/
  tar : Fin m → Fin g → ℂ
  /-- the place of the leaders in pattern `i` -/
  lead : Fin m → ℂ
  /-- the number of pattern `i` among the patterns similar to it -/
  occ : Fin m → Fin μ
  /-- the direction of the lanes of the leaders -/
  dir : ℂ
  /-- the level that signals pattern `i` -/
  lvl : Fin m → ℝ
  /-- the first `used` middle groups are enough for every pattern -/
  used : ℕ

namespace Plan
variable (p : Plan m g μ)

/-- The first pattern. -/
def first : Fin m := ⟨0, p.pos⟩
/-- The pattern after `i`, cyclically. -/
def nxt (i : Fin m) : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ p.pos⟩
/-- The lane of a point: its coordinate across the direction `dir`. -/
def lane (z : ℂ) : ℝ := (z * (starRingEnd ℂ) p.dir).im
/-- The height of a point: its coordinate along `dir`. -/
def height (z : ℂ) : ℝ := (z * (starRingEnd ℂ) p.dir).re
/-- The point in lane `u` at height `h`. -/
def at' (u h : ℝ) : ℂ := (⟨h, u⟩ : ℂ) * p.dir
/-- Above the place of the leaders in pattern `i`, at the level of pattern `j`. -/
def above (i j : Fin m) : ℂ := p.at' (p.lane (p.lead i)) (p.lvl j)
/-- The places of pattern `i` in one sector. -/
def marks (i : Fin m) : Finset ℂ :=
  insert 1 (insert (p.lead i) ((Finset.univ.filter fun j : Fin g => j.1 < p.used).image (p.tar i)))

/-- What the proofs need of a plan for the sequence `S` and symmetricity `q`. -/
structure Good (q : ℕ) (S : Fin m → Finset P) : Prop where
  tar_mem : ∀ i j, p.tar i j ∈ Cone q
  lead_mem : ∀ i, p.lead i ∈ Cone q
  dir_mem : p.dir ∈ Cone q ∧ 0 < p.dir.arg ∧ ‖p.dir‖ = 1
  lane_inj : ∀ i i', p.lane (p.lead i) = p.lane (p.lead i') → p.lead i = p.lead i'
  lvl_inj : Function.Injective p.lvl
  below : ∀ i j, p.height (p.lead i) < p.lvl j
  tar_marks : ∀ i j, p.tar i j ∈ p.marks i
  occ_inj : ∀ i i', (∀ j, j.1 < p.used → p.tar i j = p.tar i' j) → p.lead i = p.lead i' →
    p.occ i = p.occ i' → i = i'
  forms : ∀ i, ∃ s : ℂ, s ≠ 0 ∧ (S i).image (rel (centroid (S i))) =
    (Finset.range q ×ˢ p.marks i).image
      fun a => s * Complex.exp (2 * Real.pi * a.1 / q * Complex.I) * a.2
end Plan

/-- P6: plans exist.  `u` middle groups suffice as soon as `size(S_i) ≤ (u + 2) q`. -/
def PlansExist : Prop := ∀ (m g μ q u : ℕ) (S : Fin m → Finset P), 0 < m → 2 ≤ q → u ≤ g →
  (∀ i, (S i).Nonempty ∧ centroid (S i) ∉ S i ∧ q ∣ symQ (S i) ∧ (S i).card ≤ (u + 2) * q) →
  muS S ≤ μ → ∃ p : Plan m g μ, p.used = u ∧ p.Good q S

/-! ### Sectors

Shared by `SymmetricSetUp.lean`, `SymmetricPhases.lean` and `Central.lean` (#6892). -/

/-- The rotation by `a` sectors, with a real angle. -/
theorem Cone.exp_sector (q a : ℕ) : Complex.exp (2 * Real.pi * (a : ℕ) / q * Complex.I) =
    Complex.exp (((a * (2 * Real.pi / q) : ℝ) : ℂ) * Complex.I) := by
  congr 2; push_cast; ring

/-- Every nonzero number is in one of the `q` sectors. -/
theorem Cone.exists_sector {q : ℕ} (hq : 2 ≤ q) {w : ℂ} (hw : w ≠ 0) :
    ∃ a < q, ∃ z ∈ Cone q, w = z * Complex.exp (2 * Real.pi * (a : ℕ) / q * Complex.I) := by
  have hπ := Real.pi_pos
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  set d : ℝ := 2 * Real.pi / q with hd
  have hd0 : 0 < d := by positivity
  have hqd : q * d = 2 * Real.pi := by rw [hd]; field_simp
  have hdπ : d ≤ Real.pi := by nlinarith
  obtain ⟨β, h0, h1, hβ⟩ : ∃ β : ℝ, 0 ≤ β ∧ β < 2 * Real.pi ∧
      w = ‖w‖ * Complex.exp (β * Complex.I) := by
    have e := (Complex.norm_mul_exp_arg_mul_I w).symm
    have l1 := Complex.neg_pi_lt_arg w
    have l2 := Complex.arg_le_pi w
    by_cases h : 0 ≤ w.arg
    · exact ⟨w.arg, h, by linarith, e⟩
    · refine ⟨w.arg + 2 * Real.pi, by linarith, by linarith, ?_⟩
      have : ((w.arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
          w.arg * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
      rw [this, Complex.exp_periodic (w.arg * Complex.I)]
      exact e
  have f1 : (⌊β / d⌋₊ : ℝ) * d ≤ β := (le_div_iff₀ hd0).1 (Nat.floor_le (by positivity))
  have f2 : β < (⌊β / d⌋₊ + 1 : ℝ) * d := (div_lt_iff₀ hd0).1 (Nat.lt_floor_add_one _)
  generalize ⌊β / d⌋₊ = a at f1 f2
  have harg : (‖w‖ * Complex.exp ((β - a * d : ℝ) * Complex.I)).arg = β - a * d := by
    rw [Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I hw' ⟨by linarith, by linarith⟩
  refine ⟨a, ?_, ‖w‖ * Complex.exp ((β - a * d : ℝ) * Complex.I), ⟨?_, ?_, ?_⟩, ?_⟩
  · have : (a : ℝ) * d < q * d := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right this hd0.le
  · exact mul_ne_zero (by exact_mod_cast hw'.ne') (Complex.exp_ne_zero _)
  · rw [harg]; linarith
  · rw [harg]; linarith
  · rw [exp_sector, mul_assoc, ← Complex.exp_add, ← hd]
    refine hβ.trans ?_
    congr 2
    push_cast; ring

/-- The sector is unique. -/
theorem Cone.sector_unique {q a b : ℕ} (ha : a < q) (hb : b < q) {z z' : ℂ} (hz : z ∈ Cone q)
    (hz' : z' ∈ Cone q)
    (h : z * Complex.exp (2 * Real.pi * (a : ℕ) / q * Complex.I) =
      z' * Complex.exp (2 * Real.pi * (b : ℕ) / q * Complex.I)) : a = b := by
  have hπ := Real.pi_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_le a).trans_lt ha
  obtain ⟨hz0, h1, h2⟩ := hz
  obtain ⟨-, h1', h2'⟩ := hz'
  rw [exp_sector, exp_sector] at h
  set d : ℝ := 2 * Real.pi / q with hd
  have hd0 : 0 < d := by positivity
  have hqd : q * d = 2 * Real.pi := by rw [hd]; field_simp
  have hn : ‖z‖ = ‖z'‖ := by
    have := congrArg norm h
    simpa only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] using this
  have hn0 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hz0).ne'
  rw [← Complex.norm_mul_exp_arg_mul_I z, ← Complex.norm_mul_exp_arg_mul_I z', ← hn, mul_assoc,
    mul_assoc, ← Complex.exp_add, ← Complex.exp_add] at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hn0 h)
  have hk' : z.arg + a * d = z'.arg + b * d + k * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa using this
  have a1 : (a : ℝ) + 1 ≤ q := by exact_mod_cast ha
  have b1 : (b : ℝ) + 1 ≤ q := by exact_mod_cast hb
  have a2 : ((a : ℝ) + 1) * d ≤ q * d := mul_le_mul_of_nonneg_right a1 hd0.le
  have b2 : ((b : ℝ) + 1) * d ≤ q * d := mul_le_mul_of_nonneg_right b1 hd0.le
  have a3 : 0 ≤ (a : ℝ) * d := by positivity
  have b3 : 0 ≤ (b : ℝ) * d := by positivity
  have k1 : (k : ℝ) < 1 := by
    refine lt_of_mul_lt_mul_right (a := 2 * Real.pi) ?_ (by positivity); linarith
  have k2 : (-1 : ℝ) < k := by
    refine lt_of_mul_lt_mul_right (a := 2 * Real.pi) ?_ (by positivity); linarith
  have k3 : k = 0 := by
    have : k < 1 := by exact_mod_cast k1
    have : -1 < k := by exact_mod_cast k2
    omega
  rw [k3] at hk'
  have c1 : (a : ℝ) < b + 1 := by
    refine lt_of_mul_lt_mul_right (a := d) ?_ hd0.le; push_cast at hk'; linarith
  have c2 : (b : ℝ) < a + 1 := by
    refine lt_of_mul_lt_mul_right (a := d) ?_ hd0.le; push_cast at hk'; linarith
  have c1' : a < b + 1 := by exact_mod_cast c1
  have c2' : b < a + 1 := by exact_mod_cast c2
  omega

/-- The point of the frame, with coordinate 1, is in its sector. -/
theorem Cone.one_mem {q : ℕ} (hq : 0 < q) : (1 : ℂ) ∈ Cone q := by
  have : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨one_ne_zero, ?_, ?_⟩ <;> rw [Complex.arg_one]
  have := Real.pi_pos
  positivity

/-- The rotation about `c` by `j` sectors multiplies the offset from `c`. -/
theorem Cone.rel_rot (c x : P) (q j : ℕ) : rel c (rotAbout c (2 * Real.pi * j / q) x) =
    rel c x * Complex.exp (2 * Real.pi * (j : ℕ) / q * Complex.I) := by
  rw [rel, pgC_rotAbout, rel]; push_cast; ring

end

end MobilityMatters.Survey.PatternSequences.Lights.SymmetricDesign
