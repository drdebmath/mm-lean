module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# k-grouping (Partition(n, k)) without a compass, FSYNC

Source: Efrima and Peleg, Theoretical Computer Science 410 (2009) 1355-1368, Proposition 3.3
(`Efrima2009Partition`, PDF checked with `pdftotext`). Survey variant `k-grouping/no-compass`:
no common axes (no compass), deterministic, FSYNC, transparent point robots, unlimited
visibility, no faults.

## Model (defined here, not shared)

* Robots are points `p : Fin n → ℂ` of the plane. Robots are anonymous: a robot sees a
  multiset of positions, itself included (`snapshot`).
* A robot's local frame is a similarity `z ↦ a * z + b` (`a ≠ 0`), chosen per robot by the
  adversary. A deterministic oblivious algorithm `A : Multiset ℂ → ℂ` maps the snapshot to a
  destination in that frame (`Algo`).
* FSYNC: all robots look, compute and move in the same round (`step`, `run`).
* `PartitionAt n k ε η q`: Partition(n, k) at one time, as in the paper: a grouping of the
  robots into `k` groups of `n / k` robots, robots of one group within `ε` of each other, robots
  of different groups more than `2η` apart. The grouping may change with time.
* `Solves n k A p0 a b`: the start `p0` is injective (non-overlap), and for some `η > 0` and
  every `ε ∈ (0, η]`, eventually `PartitionAt` holds. This is the paper's goal.

## Status table

| paper statement (Efrima and Peleg 2009) | Lean name | status |
|---|---|---|
| Prop. 3.3: in the no-compass FSYNC model, Partition(n, k) is unsolvable for k > 1 (the proof uses a regular n-gon start with rotated frames, groups of several robots) | `no_compass_partition_impossible` | PROVED, for every `k ≥ 2` and `n / k ≥ 2`; the adversary's start is the regular n-gon and its frames are rotations about the centre, so it is a no-compass instance. Non-vacuity: the k = 1 case is solvable in the same model by `centroid_solves_one` (the smaller value of k exists and an algorithm meets the goal). |
| Prop. 3.1 / 3.5 and the algorithms of Section 2 (full compass, half compass, randomized no-compass) | - | STATED ONLY (not in scope; the no-compass deterministic case is the subject here) |
| Prop. 3.4: axes-only FSYNC unsolvable for some n, k | - | STATED ONLY (not formalised) |
| Trivial case k = 1 (convergence): the centroid algorithm solves Partition(n, 1) in one FSYNC round from any injective start, in any similarity frames (the vacuity witness) | `centroid_solves_one` | PROVED |

## Proof of the impossibility (sketch, following the paper)

Start at `ω^j`, `ω = exp(2πi/n)`, with frame `z ↦ ω^(n-i) z` for robot `i`. Every configuration
reached is of the form `c · ω^j`: each robot sees the same multiset `{c ω^j}` (reindexing by a
rotation of `Fin n`), so all robots apply the same `A` and move by the same rotation-equivariant
map. Hence all pairwise distances are `‖c‖ · ‖ω^i - ω^j‖`. If Partition holds with proximity `ε`
at some large time, two robots of one group (groups have at least two robots) are at distance
below `ε`, so `‖c‖ · s < ε` with `s` the least chord; choosing `ε = min(η, η s)` gives `‖c‖ < η`.
Then all distances are below `2η`, but two robots of different groups (there are at least two
groups) must be farther than `2η` apart: a contradiction.

## Caveats

* The impossibility is for the particular start and frames above (the adversary chooses them,
  as the survey's `no-compass` variant allows). Frames are rotations about a common centre with
  unit length; this is a no-compass instance (no common axes or orientation).
* The grouping may change with time, as in the paper's definition.
* The Lean `Solves` takes the paper's goal literally (for every `ε ∈ (0, η]`); this makes the
  impossibility the weakest-goal version of the paper's claim, so it is at least as strong.

**Survey linkage (artifact audit, hub task 335, 21 Nov 2026).** Classification (d), superseded. It proves the same Proposition 3.3 in a self-contained model. Generated record `k-grouping/no-compass/lower_bound/Efrima2009Partition` is proved through `Variants.KGrouping.NoCompass` and `Survey.KGrouping.NoCompassRows` (`obligation_lb_Efrima2009Partition_no_compass_0_proved`), and nothing imports this module except the library root. Bridging it would add nothing over that proof.
-/

namespace MobilityMatters.Variants.KGrouping.NoCompassHaiku

open Finset Filter Fin.NatCast

noncomputable section

/-- The view of a robot whose frame is `z ↦ a * z + b`: all robot positions, itself included,
in that frame. Robots are anonymous points. -/
def snapshot {n : ℕ} (p : Fin n → ℂ) (a b : ℂ) : Multiset ℂ :=
  (univ.val.map p).map (fun z => a * z + b)

/-- A deterministic oblivious algorithm: from the view in its own frame to a destination in
that frame. -/
abbrev Algo := Multiset ℂ → ℂ

/-- One FSYNC round: robot `i` with frame `(a i, b i)` moves to its destination, mapped back to
the plane. -/
def step {n : ℕ} (A : Algo) (a b : Fin n → ℂ) (p : Fin n → ℂ) : Fin n → ℂ :=
  fun i => (A (snapshot p (a i) (b i)) - b i) / a i

/-- The configuration at time `t`. -/
def run {n : ℕ} (A : Algo) (a b : Fin n → ℂ) (p0 : Fin n → ℂ) : ℕ → Fin n → ℂ
  | 0 => p0
  | t + 1 => step A a b (run A a b p0 t)

/-- Partition(n, k) at one time: `k` groups of `n / k` robots, proximity `ε` inside a group,
separation `2η` between groups. -/
def PartitionAt (n k : ℕ) (ε η : ℝ) (q : Fin n → ℂ) : Prop :=
  ∃ g : Fin n → Fin k, (∀ c : Fin k, (univ.filter fun i => g i = c).card = n / k) ∧
    (∀ i j, g i = g j → dist (q i) (q j) < ε) ∧
    (∀ i j, g i ≠ g j → 2 * η < dist (q i) (q j))

/-- Partition(n, k) is solved from the start `p0` in frames `(a, b)` by `A`: the start is
injective, and for some `η > 0` and every `ε ∈ (0, η]` the partition holds eventually. -/
def Solves (n k : ℕ) (A : Algo) (p0 a b : Fin n → ℂ) : Prop :=
  Function.Injective p0 ∧
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε ≤ η →
      ∀ᶠ t in atTop, PartitionAt n k ε η (run A a b p0 t)

/-! ### Roots of unity and the reindexing -/

/-- Powers of a primitive `n`-th root of unity `ζ` depend only on the exponent mod `n`: `ζ ^ (x % n) = ζ ^ x`, for every natural `x`. -/
theorem pow_mod_root {ζ : ℂ} {n : ℕ} (h : IsPrimitiveRoot ζ n) (x : ℕ) :
    ζ ^ (x % n) = ζ ^ x := by
  conv_rhs => rw [← Nat.mod_add_div x n]
  rw [pow_add, pow_mul, h.pow_eq_one, one_pow, mul_one]

/-- For a primitive `n`-th root `ζ` and robots `i`, `j : Fin n`, the product `ζ^(n-i) * ζ^j` equals `ζ` to the index `j + (n-i)` taken in `Fin n`: rotating robot `j` by the frame of robot `i` is a cyclic shift of the index. -/
theorem frame_shift {ζ : ℂ} {n : ℕ} [NeZero n] (h : IsPrimitiveRoot ζ n) (i j : Fin n) :
    ζ ^ (n - (i : ℕ)) * ζ ^ (j : ℕ) =
      ζ ^ ((j + (Nat.cast (n - (i : ℕ)) : Fin n)) : Fin n).val := by
  rw [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod, pow_mod_root h]
  ring

/-- Reindexing by a cyclic shift `s` of `Fin n` does not change a multiset: mapping `G` over `(j + s).val` for all `j` gives the same multiset as mapping `G` over `j.val`, since `j ↦ j + s` is a bijection of `Fin n`. -/
theorem map_shift {n : ℕ} [NeZero n] {β : Type*} (G : ℕ → β) (s : Fin n) :
    (univ.val.map fun j : Fin n => G (j + s : Fin n).val) =
      univ.val.map fun j : Fin n => G j.val := by
  have h := Multiset.map_univ_val_equiv (Equiv.addRight s)
  calc (univ.val.map fun j : Fin n => G (j + s : Fin n).val)
      = (univ.val.map (fun j : Fin n => j + s)).map (fun j : Fin n => G j.val) := by
        rw [Multiset.map_map]; rfl
    _ = univ.val.map fun j : Fin n => G j.val := by
        rw [show (univ.val.map (fun j : Fin n => j + s)) = univ.val from h]

/-- On the regular polygon `c · ω^j`, the view of robot `i` in its frame `ω^(n-i)` is the
same multiset as the view `c · ω^j` itself. -/
theorem snapshot_polygon {ζ : ℂ} {n : ℕ} [NeZero n] (h : IsPrimitiveRoot ζ n) (c : ℂ) (i : Fin n) :
    snapshot (fun j : Fin n => c * ζ ^ (j : ℕ)) (ζ ^ (n - (i : ℕ))) 0 =
      univ.val.map fun j : Fin n => c * ζ ^ (j : ℕ) := by
  unfold snapshot
  rw [Multiset.map_map]
  have key : ((fun z => ζ ^ (n - (i : ℕ)) * z + 0) ∘ fun j : Fin n => c * ζ ^ (j : ℕ)) =
      fun j : Fin n => c * ζ ^ ((j + (Nat.cast (n - (i : ℕ)) : Fin n)) : Fin n).val := by
    funext j
    simp only [Function.comp, add_zero]
    rw [show ζ ^ (n - (i : ℕ)) * (c * ζ ^ (j : ℕ)) = c * (ζ ^ (n - (i : ℕ)) * ζ ^ (j : ℕ)) by ring,
      frame_shift h]
  rw [key]
  exact map_shift (fun k => c * ζ ^ k) _

/-- Every configuration reached from the polygon is again a rotated, scaled polygon
`c · ω^j`, in the frames `ω^(n-i)`. -/
theorem run_polygon {ζ : ℂ} {n : ℕ} [NeZero n] (h : IsPrimitiveRoot ζ n) (A : Algo) (t : ℕ) :
    ∃ c : ℂ, run A (fun i : Fin n => ζ ^ (n - (i : ℕ))) (fun _ => 0)
        (fun j : Fin n => ζ ^ (j : ℕ)) t = fun j : Fin n => c * ζ ^ (j : ℕ) := by
  induction t with
  | zero => exact ⟨1, by funext j; simp [run]⟩
  | succ t ih =>
    obtain ⟨c, hc⟩ := ih
    set d := A (univ.val.map fun j : Fin n => c * ζ ^ (j : ℕ)) with hd
    refine ⟨d, ?_⟩
    funext i
    have hne : ζ ^ (n - (i : ℕ)) ≠ 0 := pow_ne_zero _ (h.ne_zero (NeZero.ne n))
    have hprod : ζ ^ (n - (i : ℕ)) * ζ ^ (i : ℕ) = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt i.isLt), h.pow_eq_one]
    change (A (snapshot (run A (fun i : Fin n => ζ ^ (n - (i : ℕ))) (fun _ => 0)
        (fun j : Fin n => ζ ^ (j : ℕ)) t) (ζ ^ (n - (i : ℕ))) 0) - 0) / ζ ^ (n - (i : ℕ)) =
      d * ζ ^ (i : ℕ)
    rw [hc, snapshot_polygon h c i, sub_zero, div_eq_iff hne]
    linear_combination (-d) * hprod

/-- The primitive root `exp (2πi/n)`. -/
def omega (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

/-! ### The impossibility for k ≥ 2 -/

/-- **Proposition 3.3 of Efrima and Peleg, no-compass FSYNC, k ≥ 2.** No deterministic
algorithm solves Partition(n, k) from the regular n-gon start `ω^j` in the frames
`z ↦ ω^(n-i) z` (rotations about the centre, no common orientation), when there are at least
two groups and each group has at least two robots. -/
theorem no_compass_partition_impossible {n k : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ n / k) (A : Algo) :
    ¬ Solves n k A (fun j : Fin n => omega n ^ (j : ℕ))
      (fun i : Fin n => omega n ^ (n - (i : ℕ))) (fun _ => 0) := by
  intro hS
  obtain ⟨-, η, hη, hpart⟩ := hS
  have hn : 2 ≤ n := le_trans hm (Nat.div_le_self n k)
  have : NeZero n := ⟨by omega⟩
  have hζ : IsPrimitiveRoot (omega n) n := Complex.isPrimitiveRoot_exp n (by omega)
  have hnorm : ‖omega n‖ = 1 := hζ.norm'_eq_one (by omega)
  -- the least chord of the polygon
  have hne : (univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _
    (fun p : Fin n × Fin n => ‖omega n ^ (p.1 : ℕ) - omega n ^ (p.2 : ℕ)‖) hne
  have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
  set s := ‖omega n ^ (p.1 : ℕ) - omega n ^ (p.2 : ℕ)‖ with hs_def
  have hs : 0 < s := by
    rw [hs_def, norm_pos_iff, sub_ne_zero]
    intro heq
    exact hpne (Fin.ext (hζ.pow_inj p.1.isLt p.2.isLt heq))
  have hbound : ∀ i j : Fin n, i ≠ j → s ≤ ‖omega n ^ (i : ℕ) - omega n ^ (j : ℕ)‖ := by
    intro i j hij
    exact hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  have hup : ∀ i j : Fin n, ‖omega n ^ (i : ℕ) - omega n ^ (j : ℕ)‖ ≤ 2 := by
    intro i j
    calc ‖omega n ^ (i : ℕ) - omega n ^ (j : ℕ)‖
        ≤ ‖omega n ^ (i : ℕ)‖ + ‖omega n ^ (j : ℕ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_pow, hnorm, one_pow, one_pow]; norm_num
  -- the threshold
  set ε : ℝ := min η (η * s) with hε_def
  have hε0 : 0 < ε := lt_min hη (mul_pos hη hs)
  have hεη : ε ≤ η := min_le_left _ _
  have hεs : ε ≤ η * s := min_le_right _ _
  obtain ⟨t, ht⟩ := (hpart ε hε0 hεη).exists
  obtain ⟨c, hc⟩ := run_polygon hζ A t
  set q := run A (fun i : Fin n => omega n ^ (n - (i : ℕ))) (fun _ => 0)
    (fun j : Fin n => omega n ^ (j : ℕ)) t with hq_def
  have hq : ∀ u : Fin n, q u = c * omega n ^ (u : ℕ) := fun u => congrFun hc u
  have hdist : ∀ u v : Fin n,
      dist (q u) (q v) = ‖c‖ * ‖omega n ^ (u : ℕ) - omega n ^ (v : ℕ)‖ := by
    intro u v
    rw [hq u, hq v, dist_eq_norm, ← mul_sub, norm_mul]
  obtain ⟨g, hsize, hprox, hsep⟩ := ht
  -- two robots of one group
  have hc0 : 1 < (univ.filter fun i => g i = ⟨0, by omega⟩).card := by
    rw [hsize]; exact lt_of_lt_of_le one_lt_two hm
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hc0
  have hgij : g i = g j := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  -- two robots of two different groups
  have hc1 : 0 < (univ.filter fun i => g i = ⟨1, by omega⟩).card := by
    rw [hsize]; exact lt_of_lt_of_le zero_lt_two hm
  have hc2 : 0 < (univ.filter fun i => g i = ⟨0, by omega⟩).card := by
    rw [hsize]; exact lt_of_lt_of_le zero_lt_two hm
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hc1
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hc2
  have hgxy : g x ≠ g y := by
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hy).2
    rw [h1, h2]
    intro h
    have := congrArg Fin.val h
    simp at this
  -- the contradiction
  have h1 := hprox i j hgij
  rw [hdist] at h1
  have h2 := hsep x y hgxy
  rw [hdist] at h2
  have hcn : 0 ≤ ‖c‖ := norm_nonneg _
  have hb := hbound i j hij
  have hu := hup x y
  have A1 : ‖c‖ * s ≤ ‖c‖ * ‖omega n ^ (i : ℕ) - omega n ^ (j : ℕ)‖ :=
    mul_le_mul_of_nonneg_left hb hcn
  have A2 : ‖c‖ * s < η * s := by linarith
  have hc_lt : ‖c‖ < η := lt_of_mul_lt_mul_right A2 hs.le
  have A3 : ‖c‖ * ‖omega n ^ (x : ℕ) - omega n ^ (y : ℕ)‖ ≤ ‖c‖ * 2 :=
    mul_le_mul_of_nonneg_left hu hcn
  linarith

/-! ### The vacuity witness: k = 1 (convergence) is solvable in the same model -/

/-- The centroid of the view: the average of all visible positions. -/
def centroid : Algo := fun V => V.sum / (Multiset.card V : ℂ)

/-- For `n ≥ 1` robots and any frames with nonzero scales `a i`, one FSYNC round of the centroid algorithm moves every robot to the average `(∑ j, q j) / n` of the current positions. The frame offset and scale cancel, so all robots meet at one node. -/
theorem step_centroid {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → ℂ) (ha : ∀ i, a i ≠ 0)
    (q : Fin n → ℂ) :
    step centroid a b q = fun _ => (∑ j, q j) / (n : ℂ) := by
  funext i
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hcard : Multiset.card (snapshot q (a i) (b i)) = n := by
    simp [snapshot]
  have hsum : (snapshot q (a i) (b i)).sum = a i * (∑ j, q j) + n * b i := by
    simp only [snapshot, Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum]
    rw [Multiset.sum_map_add, Multiset.sum_map_mul_left, Multiset.map_const', Multiset.sum_replicate]
    simp [Finset.sum_eq_multiset_sum, nsmul_eq_mul, Finset.card_univ]
  unfold step centroid
  rw [hsum, hcard]
  field_simp [ha i]
  ring

/-- The k = 1 instance (convergence) is solved by the centroid algorithm in one FSYNC round
from any injective start, in any similarity frames with nonzero scale. This is the smaller value
of `k` in the same no-compass model, so the impossibility above is not vacuous. -/
theorem centroid_solves_one {n : ℕ} (hn : 1 ≤ n) (p0 a b : Fin n → ℂ) (ha : ∀ i, a i ≠ 0)
    (hp : Function.Injective p0) : Solves n 1 centroid p0 a b := by
  refine ⟨hp, 1, one_pos, fun ε hε _ => ?_⟩
  refine Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  obtain ⟨M, hM⟩ : ∃ M : ℂ, run centroid a b p0 (u + 1) = fun _ => M :=
    ⟨_, step_centroid hn a b ha _⟩
  rw [hM]
  refine ⟨fun _ => 0, fun c => ?_, fun i j _ => ?_, fun i j hij => ?_⟩
  · rw [Subsingleton.elim c 0]
    simp
  · simp [hε]
  · exact absurd rfl hij

end

end MobilityMatters.Variants.KGrouping.NoCompassHaiku
