module

public import MobilityMatters.Plane.SmallestDisk
public import MobilityMatters.Formalization.Framework.Symmetricity
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section

/-!
# [Das2015Sequences] Lemmas 4 and 5: configurations with symmetricity more than one

Hub task #6848, step S5 of the plan for `pattern-sequences/ssync-chirality` (contract and plan on
#6841).  A file of plane geometry: sets of points, rules that commute with the direct similarities,
and fair SSYNC runs of such rules.  It does not use the engine, and it books no survey row.

**Source.**  [Das2015Sequences] Lemma 4 (statement p. 136, proof pp. 136-137) and Lemma 5 (p. 137),
used in Theorem 1 (p. 138).  Lemma 4: from a configuration with `ρ(γ) = q < n` the robots reach
`SCC(q')` with stretch `k`, `q' > 1` a factor of `q`, or `BCC` with stretch `(k+1)/2`.  Lemma 5: from
`SCC(q)`, `q > 1`, they form any pattern of size `n` with symmetricity `a q`, `a ≥ 1`; the regular
`n`-gon (`a q = n`) is included.

**The rule.**  A stretched configuration (`Str`) has inner robots `I` in a disk `(c, ρ)` and outer
robots `F` on the circle of radius `kρ`.  In every round one class of robots has to move:
1. *start*: a class nearest to the centre moves out along its rays to radius `kρ` (`start_step`);
2. *return*: if the outer robots are not one regular polygon of an order that divides `q`, one of
   their classes, not all of them, moves in along its rays, to a radius that no robot has
   (`reduce_step`);
3. *inner moves*: the outer robots are a regular `m`-gon and stay.  The pattern without one `m`-gon
   is placed in the disk with an outermost point on the ray of an outer robot; a class of misplaced
   inner robots moves to a class of free places (`inner_step`);
4. *completion*: the outer robots move to the missing points (`complete_step`).

In every step any set of the robots that have to move may be active.  The number of outer robots,
or with the same outer robots the number of misplaced inner robots, gets smaller.

**No order of the classes is assumed.**  `exists_rule` makes one equivariant rule from moves that
commute with the symmetries of the configuration, so this file does not wait for S3.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| Definition 4, `SCC(q)`, p. 136 | `IsSCC`, `IsSCC.isSED` | DEFINED; the outer circle is the smallest enclosing one: PROVED |
| Lemma 4, p. 136, the case `q > 1`, any active sets | `lemma4` | PROVED with stretch `k ≥ 16 q` (G2) and with `IsOneOut` in the place of `BCC` (G5) |
| Lemma 4, the case `q = 1` | — | NOT FORMALISED here (leader and bi-circular configuration: S3, S4) |
| Lemma 5, p. 137, any active sets | `lemma5` | PROVED with stretch `k ≥ 16 ρ(P)` (G2), for every pattern with `ρ(P) ≥ 2`, also the regular `n`-gon |
| p. 137, distances of the failed robots | `root_gap`, `sep_of_roots` | PROVED for `k ≥ 16 q` |
| p. 138, the stretch tells the pattern | `Str.unique` | PROVED for stretches in `[K, 2K]`, `K ≥ 16` |
| one round of each lemma, for S6 | `lemma4_good`, `lemma5_good`, `exists_rule` | PROVED |
| a robot at the centre of a stretched configuration (G4) | `centre_step` | PROVED |

**Gaps in the written proof of the source, and how they are closed here.**  They are gaps in the
proof, not errors in Theorem 1.
* G2, p. 137.  With `k ≥ 5 + sin⁻¹(π/q)` the product `k sin(π/q)` is only at least
  `1 + 5 sin(π/q)`, not the written `2 + 5 sin(π/q)`.  Here `k ≥ 16 q`; the function `F` of Theorem 1
  is free, so larger stretches cost nothing.  `Str.unique` asks for all stretches in some `[K, 2K]`.
* G3, p. 137.  The moves inside the disk have no order in the source.  Here a robot goes only to a
  free place, two robots never to the same one, and a robot on an inner place never moves again;
  the first places taken are on the circle of the disk, so its radius is never lost.
* G3, the centre.  While inner robots move, the disk may stop to be the smallest one around them
  (`n = 4`, `q = 2`: both inner robots have to move).  The centre is then read from the outer
  regular polygon (`Str.kind`).
* G3, the last step.  The source maps the additional robots "uniquely" to the missing points.  Here
  all of them use one number `z` (turn and shrink about the centre); any admissible `z` will do,
  because fewer robots are outside after each round.
* G5 (new).  When exactly one robot has moved out, p. 137 says that the result is `BCC`.
  Definition 3 (ii) needs the point of the inner circle opposite to the pivot on the outer circle,
  and that point can be empty: two concentric triangles, the outer one at 0, 120, 240 degrees, the
  inner one at 10, 130, 250 degrees; the pivot leaves at 10 degrees and no robot is at 190 degrees.
  This example is computed numerically; it is NOT proved in Lean.
  `lemma4` therefore ends in `IsOneOut`: the others have the smallest enclosing circle `(c, ρ)` and
  the one robot is at distance `kρ` from `c`.  Lemma 6 has to start from this shape.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.PatternSequences.Das2015.SymmetricCircles

open Classical ComplexConjugate

noncomputable section

/-! ## 1. Rotations, similarities, one round -/

/-- The point `x` turned and scaled by the complex number `u` about `c`. -/
def spin (c u x : ℂ) : ℂ := c + u * (x - c)

/-- The direct similarity `x ↦ b + z x` of the plane, written with complex numbers. -/
def sim (z b x : ℂ) : ℂ := b + z * x

/-- `S` is invariant under the rotations of order `m` about `c`. -/
def Inv (m : ℕ) (S : Finset ℂ) (c : ℂ) : Prop := ∀ u : ℂ, u ^ m = 1 → ∀ x ∈ S, spin c u x ∈ S

/-- One round on a set of points: the robots of `A` move by `φ`, the others stay. -/
def act (V : Finset ℂ) (φ : ℂ → ℂ) (A : Finset ℂ) : Finset ℂ :=
  V.image fun y => if y ∈ A then φ y else y

/-- The points `spin c u x`, `u ∈ B`, are replaced by the points `spin c u w`. -/
def swap (V : Finset ℂ) (c x w : ℂ) (B : Finset ℂ) : Finset ℂ :=
  (V \ B.image fun u => spin c u x) ∪ B.image fun u => spin c u w

theorem spin_one (c x : ℂ) : spin c 1 x = x := by simp [spin]

theorem spin_mul (c u v x : ℂ) : spin c u (spin c v x) = spin c (u * v) x := by
  simp only [spin]; ring

theorem spin_sub (c u x : ℂ) : spin c u x - c = u * (x - c) := by simp [spin]

theorem spin_inj_left {c x u v : ℂ} (hx : x ≠ c) (h : spin c u x = spin c v x) : u = v := by
  have : u * (x - c) = v * (x - c) := by rw [← spin_sub, ← spin_sub, h]
  exact mul_right_cancel₀ (sub_ne_zero.2 hx) this

theorem spin_inj {c u x y : ℂ} (hu : u ≠ 0) (h : spin c u x = spin c u y) : x = y := by
  have : u * (x - c) = u * (y - c) := by rw [← spin_sub, ← spin_sub, h]
  simpa using mul_left_cancel₀ hu this

theorem sim_inj {z b : ℂ} (hz : z ≠ 0) : Function.Injective (sim z b) := by
  intro x y h
  simpa [sim, hz] using h

theorem root_ne_zero {u : ℂ} {m : ℕ} (hm : 1 ≤ m) (h : u ^ m = 1) : u ≠ 0 := by
  rintro rfl
  rw [zero_pow (by omega)] at h
  exact zero_ne_one h

theorem root_norm {u : ℂ} {m : ℕ} (hm : 1 ≤ m) (h : u ^ m = 1) : ‖u‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one h (by omega)

theorem root_inv {u : ℂ} {m : ℕ} (h : u ^ m = 1) : u⁻¹ ^ m = 1 := by rw [inv_pow, h, inv_one]

theorem spin_norm {c u x : ℂ} {m : ℕ} (hm : 1 ≤ m) (h : u ^ m = 1) :
    ‖spin c u x - c‖ = ‖x - c‖ := by
  rw [spin_sub, norm_mul, root_norm hm h, one_mul]

/-- The `m`-th roots of unity, as a finite set. -/
def roots (m : ℕ) : Finset ℂ := Polynomial.nthRootsFinset m (1 : ℂ)

theorem mem_roots {m : ℕ} (hm : 1 ≤ m) {u : ℂ} : u ∈ roots m ↔ u ^ m = 1 :=
  Polynomial.mem_nthRootsFinset (by omega) _

theorem card_roots {m : ℕ} (hm : 1 ≤ m) : (roots m).card = m :=
  (Complex.isPrimitiveRoot_exp m (by omega)).card_nthRootsFinset

theorem card_orb {c x : ℂ} (hx : x ≠ c) (B : Finset ℂ) :
    (B.image fun u => spin c u x).card = B.card :=
  Finset.card_image_of_injective _ fun _ _ h => spin_inj_left hx h

/-- **The order of the rotations about `c` that keep `V`.** -/
theorem exists_order (V : Finset ℂ) (c : ℂ) (hV : ∃ x ∈ V, x ≠ c) :
    ∃ g : ℕ, 1 ≤ g ∧ ∀ u : ℂ, u ≠ 0 → ((∀ x ∈ V, spin c u x ∈ V) ↔ u ^ g = 1) := by
  obtain ⟨x0, hx0, hne⟩ := hV
  let H : Subgroup ℂˣ :=
    { carrier := {u | ∀ x ∈ V, spin c u x ∈ V}
      mul_mem' := by
        intro a b ha hb x hx
        rw [Units.val_mul, ← spin_mul]
        exact ha _ (hb x hx)
      one_mem' := by intro x hx; simpa [spin_one] using hx
      inv_mem' := by
        intro a ha x hx
        have hinj : Set.InjOn (spin c a) V := fun y _ z _ h => spin_inj a.ne_zero h
        obtain ⟨y, hy, hyx⟩ := Finset.surj_on_of_inj_on_of_card_le (s := V) (t := V)
          (fun y _ => spin c a y) (fun y hy => ha y hy)
          (fun y z hy hz h => hinj hy hz h) le_rfl x hx
        rw [hyx, spin_mul]
        simpa [spin_one] using hy }
  have hfin : Finite H := by
    refine Finite.of_injective (β := V) (fun u => ⟨spin c (u : ℂˣ) x0, u.2 x0 hx0⟩) ?_
    intro a b h
    have := spin_inj_left hne (Subtype.ext_iff.1 h)
    exact Subtype.ext (Units.ext this)
  have := Fintype.ofFinite H
  have hg : 1 ≤ Nat.card H := Nat.card_pos
  have h1 : ∀ u : H, ((u : ℂˣ) : ℂ) ^ Nat.card H = 1 := by
    intro u
    have h := congrArg (fun v : H => ((v : ℂˣ) : ℂ)) (pow_card_eq_one' (x := u))
    simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, Subgroup.coe_one, Units.val_one] using h
  have himg : (Finset.univ.image fun u : H => ((u : ℂˣ) : ℂ)) = roots (Nat.card H) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro v hv
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hv
      exact (mem_roots hg).2 (h1 u)
    · rw [card_roots hg, Finset.card_image_of_injective _
        (fun a b h => Subtype.ext (Units.ext h)), Finset.card_univ, Nat.card_eq_fintype_card]
  refine ⟨Nat.card H, hg, fun u hu => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact h1 ⟨Units.mk0 u hu, h⟩
  · have := (mem_roots hg).2 h
    rw [← himg] at this
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 this
    exact v.2

/-! ## 2. Rules -/

/-- `φ` commutes with every direct similarity that keeps `V`. -/
def Commutes (V : Finset ℂ) (φ : ℂ → ℂ) : Prop :=
  ∀ z b : ℂ, z ≠ 0 → V.image (sim z b) = V → ∀ y ∈ V, φ (sim z b y) = sim z b (φ y)

/-- `φ` is a **good move** on `V` for the states `St m` (with the measure `m`) and the exit `Ex`:
some robot has to move, robots never meet, and as soon as one robot that has to move is active, the
exit is reached or the measure is smaller; whichever set `A` of robots is active. -/
def Good (St : ℕ → Finset ℂ → Prop) (Ex : Finset ℂ → Prop) (V : Finset ℂ) (φ : ℂ → ℂ) : Prop :=
  (∃ y ∈ V, φ y ≠ y) ∧ ∀ A : Finset ℂ, (act V φ A).card = V.card ∧
    ((∃ y ∈ V, y ∈ A ∧ φ y ≠ y) →
      ∀ m, St m V → Ex (act V φ A) ∨ ∃ m' < m, St m' (act V φ A))

/-- A property of configurations that direct similarities keep. -/
def SimInv (S : Finset ℂ → Prop) : Prop :=
  ∀ z b : ℂ, z ≠ 0 → ∀ V, S V → S (V.image (sim z b))

/-- A rule that commutes with all direct similarities: robots with a common chirality can run it. -/
def EquivariantC (rule : Finset ℂ → ℂ → ℂ) : Prop :=
  ∀ z b : ℂ, z ≠ 0 → ∀ V, ∀ y ∈ V, rule (V.image (sim z b)) (sim z b y) = sim z b (rule V y)

theorem sim_sim (z b z' b' x : ℂ) : sim z b (sim z' b' x) = sim (z * z') (b + z * b') x := by
  simp only [sim]; ring

theorem image_sim_sim (z b z' b' : ℂ) (V : Finset ℂ) :
    (V.image (sim z' b')).image (sim z b) = V.image (sim (z * z') (b + z * b')) := by
  rw [Finset.image_image]
  exact Finset.image_congr fun x _ => sim_sim z b z' b' x

theorem image_sim_one (V : Finset ℂ) : V.image (sim 1 0) = V := by
  have : sim 1 0 = id := by funext x; simp [sim]
  rw [this, Finset.image_id]

theorem image_sim_inv {z b : ℂ} (hz : z ≠ 0) (V : Finset ℂ) :
    (V.image (sim z b)).image (sim z⁻¹ (-(z⁻¹ * b))) = V := by
  rw [image_sim_sim, inv_mul_cancel₀ hz, show -(z⁻¹ * b) + z⁻¹ * b = 0 by ring, image_sim_one]

theorem sim_inv_sim {z b : ℂ} (hz : z ≠ 0) (x : ℂ) :
    sim z⁻¹ (-(z⁻¹ * b)) (sim z b x) = x := by
  rw [sim_sim, inv_mul_cancel₀ hz]; simp [sim]

theorem Good.image {St : ℕ → Finset ℂ → Prop} {Ex : Finset ℂ → Prop} {V : Finset ℂ} {φ ψ : ℂ → ℂ}
    (hSt : ∀ m, SimInv (St m)) (hEx : SimInv Ex) (h : Good St Ex V φ) {z b : ℂ} (hz : z ≠ 0)
    (hψ : ∀ y ∈ V, ψ (sim z b y) = sim z b (φ y)) : Good St Ex (V.image (sim z b)) ψ := by
  have hinj := sim_inj (b := b) hz
  have key : ∀ A : Finset ℂ, act (V.image (sim z b)) ψ A =
      (act V φ (V.filter fun y => sim z b y ∈ A)).image (sim z b) := by
    intro A
    unfold act
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun y hy => ?_
    have hy' : y ∈ V := hy
    by_cases hA : sim z b y ∈ A <;> simp [hA, hy', hψ y hy']
  obtain ⟨⟨y, hy, hne⟩, h2⟩ := h
  refine ⟨⟨sim z b y, Finset.mem_image_of_mem _ hy, ?_⟩, fun A => ⟨?_, ?_⟩⟩
  · rw [hψ y hy]; exact fun h => hne (hinj h)
  · rw [key, Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj]
    exact (h2 _).1
  · rintro ⟨y', hy', hA, hne'⟩ m hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy'
    rw [hψ x hx] at hne'
    have hm' : St m V := by
      have := hSt m z⁻¹ (-(z⁻¹ * b)) (inv_ne_zero hz) _ hm
      rwa [image_sim_inv hz] at this
    rw [key]
    rcases (h2 (V.filter fun y => sim z b y ∈ A)).2
      ⟨x, hx, Finset.mem_filter.2 ⟨hx, hA⟩, fun h => hne' (by rw [h])⟩ m hm' with h | ⟨m', hl, h⟩
    · exact Or.inl (hEx z b hz _ h)
    · exact Or.inr ⟨m', hl, hSt m' z b hz _ h⟩

/-- **From moves to a rule.**  If every state has a good move that commutes with the symmetries of
the configuration, then one equivariant rule makes a good move in every state.  (No order of the
classes is needed: the rule fixes one choice for each similarity class of configurations.) -/
theorem exists_rule {St : ℕ → Finset ℂ → Prop} {Ex : Finset ℂ → Prop}
    (hSt : ∀ m, SimInv (St m)) (hEx : SimInv Ex)
    (h : ∀ m V, St m V → ¬ Ex V → ∃ φ, Commutes V φ ∧ Good St Ex V φ) :
    ∃ rule : Finset ℂ → ℂ → ℂ, EquivariantC rule ∧
      ∀ m V, St m V → ¬ Ex V → Good St Ex V (rule V) := by
  let s : Setoid (Finset ℂ) :=
    { r := fun V W => ∃ z b : ℂ, z ≠ 0 ∧ W = V.image (sim z b)
      iseqv := ⟨fun V => ⟨1, 0, one_ne_zero, (image_sim_one V).symm⟩,
        fun {V W} ⟨z, b, hz, e⟩ => ⟨z⁻¹, -(z⁻¹ * b), inv_ne_zero hz, by rw [e, image_sim_inv hz]⟩,
        fun {U V W} ⟨z, b, hz, e⟩ ⟨z', b', hz', e'⟩ =>
          ⟨z' * z, b' + z' * b, mul_ne_zero hz' hz, by rw [e', e, image_sim_sim]⟩⟩ }
  let rep : Finset ℂ → Finset ℂ := fun V => (Quotient.mk s V).out
  have hrep : ∀ V, ∃ z b : ℂ, z ≠ 0 ∧ V = (rep V).image (sim z b) := fun V =>
    Quotient.exact (s := s) (Quotient.out_eq (Quotient.mk s V))
  have hrep' : ∀ V (z b : ℂ), z ≠ 0 → rep (V.image (sim z b)) = rep V := fun V z b hz =>
    congrArg Quotient.out (Quotient.sound (s := s) (Setoid.symm' s ⟨z, b, hz, rfl⟩))
  choose zz bb hzz hbb using hrep
  have hφ : ∀ W, ∃ φ, Commutes W φ ∧ ((∃ m, St m W) → ¬ Ex W → Good St Ex W φ) := by
    intro W
    by_cases hW : (∃ m, St m W) ∧ ¬ Ex W
    · obtain ⟨⟨m, hm⟩, he⟩ := hW
      obtain ⟨φ, h1, h2⟩ := h m W hm he
      exact ⟨φ, h1, fun _ _ => h2⟩
    · exact ⟨id, fun _ _ _ _ _ _ => rfl, fun a b => absurd ⟨a, b⟩ hW⟩
  choose Φ hΦc hΦg using hφ
  let rule : Finset ℂ → ℂ → ℂ := fun V y =>
    sim (zz V) (bb V) (Φ (rep V) (sim (zz V)⁻¹ (-((zz V)⁻¹ * bb V)) y))
  have hr : ∀ V, ∀ y ∈ rep V, rule V (sim (zz V) (bb V) y) =
      sim (zz V) (bb V) (Φ (rep V) y) := by
    intro V y _
    show sim _ _ (Φ _ (sim _ _ (sim _ _ y))) = _
    rw [sim_inv_sim (hzz V)]
  refine ⟨rule, ?_, ?_⟩
  · intro z b hz V y hy
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ rep V, sim (zz V) (bb V) x = y := by
      rw [hbb V] at hy; exact Finset.mem_image.1 hy
    rw [hr V x hx]
    set V' := V.image (sim z b) with hV'
    have e : rep V' = rep V := hrep' V z b hz
    have hz' := hzz V'
    have e1 : V' = (rep V).image (sim (zz V') (bb V')) := by
      conv_lhs => rw [hbb V', e]
    -- the symmetry of the representative
    have hs := sim_inv_sim (b := bb V') hz'
    set a := (zz V')⁻¹
    set d := -(a * bb V')
    have hsy : (rep V).image (sim (a * (z * zz V)) (d + a * (b + z * bb V))) = rep V := by
      rw [← image_sim_sim, ← image_sim_sim, ← hbb V, ← hV']
      conv_lhs => rw [e1]
      exact image_sim_inv hz' _
    have hne : a * (z * zz V) ≠ 0 :=
      mul_ne_zero (inv_ne_zero hz') (mul_ne_zero hz (hzz V))
    have hc := hΦc (rep V) _ _ hne hsy x hx
    show sim (zz V') (bb V') (Φ (rep V') (sim a d (sim z b (sim (zz V) (bb V) x)))) = _
    rw [e, sim_sim z b, sim_sim a d, hc, ← sim_sim a d, ← sim_sim z b]
    have : ∀ y, sim (zz V') (bb V') (sim a d y) = y := by
      intro y
      rw [sim_sim]
      show _ = y
      have : zz V' * a = 1 := mul_inv_cancel₀ hz'
      simp only [sim, d, this]
      linear_combination (-bb V') * this
    exact this _
  · intro m V hm he
    have hback := image_sim_inv (b := bb V) (hzz V) (rep V)
    rw [← hbb V] at hback
    have hm' : St m (rep V) := by
      have := hSt m _ (-((zz V)⁻¹ * bb V)) (inv_ne_zero (hzz V)) _ hm
      rwa [hback] at this
    have he' : ¬ Ex (rep V) := fun h => he (by
      have := hEx _ (bb V) (hzz V) _ h
      rwa [← hbb V] at this)
    have := (hΦg (rep V) ⟨m, hm'⟩ he').image hSt hEx (b := bb V) (hzz V) (hr V)
    rwa [← hbb V] at this

theorem act_eq_self {V : Finset ℂ} {φ : ℂ → ℂ} {A : Finset ℂ}
    (h : ¬ ∃ y ∈ V, y ∈ A ∧ φ y ≠ y) : act V φ A = V := by
  unfold act
  conv_rhs => rw [← Finset.image_id (s := V)]
  refine Finset.image_congr fun y hy => ?_
  by_cases hA : y ∈ A
  · by_contra hne
    exact h ⟨y, hy, hA, fun e => hne (by simp [hA, e])⟩
  · simp [hA]

/-- The swap keeps the number of robots. -/
theorem card_swap {V : Finset ℂ} {c x w : ℂ} {B : Finset ℂ} (hx : x ≠ c) (hw : w ≠ c)
    (hB : ∀ u ∈ B, spin c u x ∈ V) (hw' : ∀ u ∈ B, spin c u w ∉ V) :
    (swap V c x w B).card = V.card := by
  unfold swap
  have h1 : (B.image fun u => spin c u x) ⊆ V := by
    intro y hy; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy; exact hB u hu
  rw [Finset.card_union_of_disjoint, Finset.card_sdiff_of_subset h1, card_orb hx, card_orb hw]
  · have := Finset.card_le_card h1
    rw [card_orb hx] at this
    omega
  · rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy'
    exact hw' u hu (Finset.mem_sdiff.1 hy).1

/-- **The move of one class.**  The class of `x` under the symmetries of `V` moves to the class of
`w`, which is free.  This commutes with the symmetries, and with any set of active robots the new
configuration is a swap. -/
theorem good_of_class {St : ℕ → Finset ℂ → Prop} {Ex : Finset ℂ → Prop} {V : Finset ℂ}
    {c x w : ℂ} {g : ℕ} (hg : 1 ≤ g)
    (hG : ∀ u : ℂ, u ≠ 0 → ((∀ x ∈ V, spin c u x ∈ V) ↔ u ^ g = 1))
    (hxV : x ∈ V) (hx : x ≠ c) (hw : w ≠ c) (hw' : ∀ u : ℂ, u ^ g = 1 → spin c u w ∉ V)
    (hfix : ∀ z b : ℂ, z ≠ 0 → V.image (sim z b) = V → sim z b c = c)
    (hstep : ∀ B : Finset ℂ, B.Nonempty → (∀ u ∈ B, u ^ g = 1) → ∀ m, St m V →
      Ex (swap V c x w B) ∨ ∃ m' < m, St m' (swap V c x w B)) :
    ∃ φ, Commutes V φ ∧ Good St Ex V φ := by
  let φ : ℂ → ℂ := fun y =>
    if h : ∃ u : ℂ, u ^ g = 1 ∧ y = spin c u x then spin c h.choose w else y
  have h1 : ∀ u : ℂ, u ^ g = 1 → φ (spin c u x) = spin c u w := by
    intro u hu
    have h : ∃ v : ℂ, v ^ g = 1 ∧ spin c u x = spin c v x := ⟨u, hu, rfl⟩
    show (if h : _ then _ else _) = _
    rw [dite_eq_left h, ← spin_inj_left hx h.choose_spec.2]
  have h2 : ∀ y, (¬ ∃ u : ℂ, u ^ g = 1 ∧ y = spin c u x) → φ y = y := fun y h => dite_eq_right h
  have hmem : ∀ u : ℂ, u ^ g = 1 → ∀ y ∈ V, spin c u y ∈ V := fun u hu =>
    (hG u (root_ne_zero hg hu)).2 hu
  have hmove : ∀ u : ℂ, u ^ g = 1 → φ (spin c u x) ≠ spin c u x := fun u hu h =>
    hw' u hu (by rw [← h1 u hu, h]; exact hmem u hu x hxV)
  refine ⟨φ, ?_, ⟨x, hxV, ?_⟩, fun A => ?_⟩
  · intro z b hz hV y hy
    have hc := hfix z b hz hV
    have e : ∀ y, sim z b y = spin c z y := by
      intro y
      have : b + z * c = c := hc
      simp only [sim, spin]; linear_combination this
    have hz1 : z ^ g = 1 := (hG z hz).1 fun y hy => by
      rw [← e, ← hV]; exact Finset.mem_image_of_mem _ hy
    rw [e, e]
    by_cases h : ∃ u : ℂ, u ^ g = 1 ∧ y = spin c u x
    · obtain ⟨u, hu, rfl⟩ := h
      rw [spin_mul, h1 u hu, h1 _ (by rw [mul_pow, hz1, hu, one_mul]), spin_mul]
    · rw [h2 y h, h2]
      rintro ⟨u, hu, hy'⟩
      refine h ⟨z⁻¹ * u, by rw [mul_pow, root_inv hz1, hu, one_mul], ?_⟩
      rw [← spin_mul, ← hy', spin_mul, inv_mul_cancel₀ hz, spin_one]
  · have := hmove 1 (one_pow g)
    rwa [spin_one] at this
  · set B : Finset ℂ := (roots g).filter fun u => spin c u x ∈ A with hBdef
    have hB : ∀ u, u ∈ B ↔ u ^ g = 1 ∧ spin c u x ∈ A := fun u => by
      rw [hBdef, Finset.mem_filter, mem_roots hg]
    have hact : act V φ A = swap V c x w B := by
      ext y
      simp only [act, swap, Finset.mem_image, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨y', hy', rfl⟩
        by_cases h : ∃ u : ℂ, u ^ g = 1 ∧ y' = spin c u x
        · obtain ⟨u, hu, rfl⟩ := h
          by_cases hA : spin c u x ∈ A
          · rw [ite_eq_left hA, h1 u hu]
            exact Or.inr ⟨u, (hB u).2 ⟨hu, hA⟩, rfl⟩
          · rw [ite_eq_right hA]
            refine Or.inl ⟨hy', ?_⟩
            rintro ⟨v, hv, e⟩
            exact hA (e ▸ ((hB v).1 hv).2)
        · rw [h2 y' h, ite_self]
          refine Or.inl ⟨hy', ?_⟩
          rintro ⟨v, hv, e⟩
          exact h ⟨v, ((hB v).1 hv).1, e.symm⟩
      · rintro (⟨hy, hn⟩ | ⟨u, hu, rfl⟩)
        · refine ⟨y, hy, ?_⟩
          by_cases hA : y ∈ A
          · rw [ite_eq_left hA]
            exact h2 y fun ⟨u, hu, e⟩ => hn ⟨u, (hB u).2 ⟨hu, e ▸ hA⟩, e.symm⟩
          · rw [ite_eq_right hA]
        · obtain ⟨hu1, hA⟩ := (hB u).1 hu
          exact ⟨spin c u x, hmem u hu1 x hxV, by rw [ite_eq_left hA, h1 u hu1]⟩
    rw [hact]
    refine ⟨card_swap hx hw (fun u hu => hmem u ((hB u).1 hu).1 x hxV)
      (fun u hu => hw' u ((hB u).1 hu).1), ?_⟩
    rintro ⟨y, hy, hA, hne⟩ m hm
    refine hstep B ?_ (fun u hu => ((hB u).1 hu).1) m hm
    by_contra hBe
    apply hne
    refine h2 y ?_
    rintro ⟨u, hu, rfl⟩
    exact hBe ⟨u, (hB u).2 ⟨hu, hA⟩⟩

/-- **Fair runs reach the exit.**  `conf t i` is the point of robot `i` at round `t`; the robots of
`active t` move by the rule, the others stay; every robot is active again and again. -/
theorem run_reaches {ι : Type*} [Fintype ι] {St : ℕ → Finset ℂ → Prop} {Ex : Finset ℂ → Prop}
    {rule : Finset ℂ → ℂ → ℂ} (hG : ∀ m V, St m V → ¬ Ex V → Good St Ex V (rule V))
    {conf : ℕ → ι → ℂ} {active : ℕ → Set ι}
    (hstep : ∀ t i, conf (t + 1) i =
      if i ∈ active t then rule (Finset.univ.image (conf t)) (conf t i) else conf t i)
    (hfair : ∀ i t, ∃ t' ≥ t, i ∈ active t') (h0 : Function.Injective (conf 0)) {m : ℕ}
    (hm : St m (Finset.univ.image (conf 0))) :
    ∃ t, (∀ s ≤ t, Function.Injective (conf s)) ∧ Ex (Finset.univ.image (conf t)) := by
  have hact : ∀ t, Function.Injective (conf t) → Finset.univ.image (conf (t + 1)) =
      act (Finset.univ.image (conf t)) (rule (Finset.univ.image (conf t)))
        ((Finset.univ.filter fun i => i ∈ active t).image (conf t)) := by
    intro t ht
    unfold act
    rw [Finset.image_image]
    refine Finset.image_congr fun i _ => ?_
    rw [hstep]
    have : conf t i ∈ (Finset.univ.filter fun i => i ∈ active t).image (conf t) ↔
        i ∈ active t := by
      rw [ht.mem_finset_image]; simp
    simp only [Function.comp_apply]
    by_cases h : i ∈ active t
    · rw [ite_eq_left h, ite_eq_left (this.2 h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (this.1 h'))]
  have hinj : ∀ t, Function.Injective (conf t) →
      (Finset.univ.image (conf (t + 1))).card = (Finset.univ.image (conf t)).card →
      Function.Injective (conf (t + 1)) := by
    intro t ht hc
    rw [Finset.card_image_of_injective _ ht] at hc
    exact fun a b h => Finset.card_image_iff.1 hc (Finset.mem_coe.2 (Finset.mem_univ a))
      (Finset.mem_coe.2 (Finset.mem_univ b)) h
  suffices H : ∀ m t, (∀ s ≤ t, Function.Injective (conf s)) → St m (Finset.univ.image (conf t)) →
      ∃ t, (∀ s ≤ t, Function.Injective (conf s)) ∧ Ex (Finset.univ.image (conf t)) from
    H m 0 (fun s hs => by rwa [Nat.le_zero.1 hs]) hm
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t ht hm
    by_cases hE : Ex (Finset.univ.image (conf t))
    · exact ⟨t, ht, hE⟩
    have hgood := hG m _ hm hE
    obtain ⟨⟨y, hy, hne⟩, h2⟩ := hgood
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    set V := Finset.univ.image (conf t) with hV
    have hex : ∃ d, ∃ i ∈ active (t + d), rule V (conf t i) ≠ conf t i := by
      obtain ⟨t', ht', hi⟩ := hfair i t
      exact ⟨t' - t, i, by rwa [Nat.add_sub_cancel' ht'], hne⟩
    let d := Nat.find hex
    have hsame : ∀ e ≤ d, conf (t + e) = conf t := by
      intro e
      induction e with
      | zero => intro _; rfl
      | succ e ihe =>
        intro he
        have h1 := ihe (by omega)
        have hn := Nat.find_min hex (show e < Nat.find hex from he)
        funext j
        rw [← Nat.add_assoc, hstep, h1]
        split_ifs with hj
        · by_contra hc; exact hn ⟨j, hj, hc⟩
        · rfl
    have hinjt : ∀ s ≤ t + d, Function.Injective (conf s) := by
      intro s hs
      rcases Nat.le_total s t with h | h
      · exact ht s h
      · have := hsame (s - t) (by omega)
        rw [Nat.add_sub_cancel' h] at this
        rw [this]; exact ht t le_rfl
    obtain ⟨j, hj, hjne⟩ := Nat.find_spec hex
    have ha := hact (t + d) (hinjt _ le_rfl)
    have hsd := hsame d le_rfl
    rw [hsd, ← hV] at ha
    have h3 := h2 ((Finset.univ.filter fun i => i ∈ active (t + d)).image (conf t))
    rw [← ha] at h3
    have hinjn : ∀ s ≤ t + d + 1, Function.Injective (conf s) := by
      intro s hs
      rcases Nat.lt_or_ge s (t + d + 1) with h | h
      · exact hinjt s (by omega)
      · obtain rfl : s = t + d + 1 := by omega
        refine hinj _ (hinjt _ le_rfl) ?_
        rw [h3.1, hsd]
    rcases h3.2 ⟨conf t j, Finset.mem_image_of_mem _ (Finset.mem_univ j),
      Finset.mem_image_of_mem _ (by simpa using hj), hjne⟩ m hm with h | ⟨m', hl, h⟩
    · exact ⟨_, hinjn, h⟩
    · exact ih m' hl _ hinjn h

/-! ## 3. Roots of unity: the gaps behind the larger stretch (G2) -/

theorem norm_one_sub_pow_le {u : ℂ} (hu : ‖u‖ = 1) (j : ℕ) : ‖1 - u ^ j‖ ≤ j * ‖1 - u‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : 1 - u ^ (j + 1) = (1 - u ^ j) + u ^ j * (1 - u) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, hu, one_pow, one_mul]
    push_cast
    linarith

/-- A `q`-th root of unity other than `1` is at least `1/q` away from `1`. -/
theorem root_gap {q : ℕ} (hq : 1 ≤ q) {u : ℂ} (h : u ^ q = 1) (h1 : u ≠ 1) :
    1 ≤ q * ‖u - 1‖ := by
  have hu := root_norm hq h
  have hs : ∑ j ∈ Finset.range q, u ^ j = 0 := by
    have := geom_sum_mul u q
    rw [h, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h1)
  have h2 : (q : ℂ) = ∑ j ∈ Finset.range q, (1 - u ^ j) := by
    rw [Finset.sum_sub_distrib, hs]; simp
  have h3 : (q : ℝ) ≤ q * (q * ‖u - 1‖) := by
    calc (q : ℝ) = ‖(q : ℂ)‖ := by simp
      _ ≤ ∑ j ∈ Finset.range q, ‖1 - u ^ j‖ := by rw [h2]; exact norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range q, (q * ‖u - 1‖ : ℝ) := by
          refine Finset.sum_le_sum fun j hj => (norm_one_sub_pow_le hu j).trans ?_
          rw [norm_sub_rev 1 u]
          have : (j : ℝ) ≤ q := by exact_mod_cast (Finset.mem_range.1 hj).le
          exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = q * (q * ‖u - 1‖) := by simp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  nlinarith

/-- Two corners of a regular `q`-gon of radius `kρ`, `k ≥ 16 q`, are at least `8ρ` apart, and they
are opposite or their midpoint is at least `4ρ` away from the centre. -/
theorem sep_of_roots {q : ℕ} (hq : 1 ≤ q) {k ρ : ℝ} (hk : 16 * q ≤ k) (hρ : 0 < ρ) {c w : ℂ}
    (hw : ‖w - c‖ = k * ρ) {u u' : ℂ} (hu : u ^ q = 1) (hu' : u' ^ q = 1) (hne : u ≠ u') :
    8 * ρ ≤ ‖spin c u w - spin c u' w‖ ∧ (spin c u w + spin c u' w = 2 * c ∨
      8 * ρ ≤ ‖spin c u w + spin c u' w - 2 * c‖) := by
  have h0 := root_ne_zero hq hu'
  have hn := root_norm hq hu'
  have hv : (u / u') ^ q = 1 := by rw [div_pow, hu, hu', div_one]
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have key : ∀ t : ℝ, 1 ≤ 2 * q * t → 0 ≤ t → 8 * ρ ≤ t * (k * ρ) := by
    intro t ht ht0
    have : 8 ≤ t * k := by nlinarith
    nlinarith
  constructor
  · have e : spin c u w - spin c u' w = u' * (u / u' - 1) * (w - c) := by
      simp only [spin]; field_simp; ring
    rw [e, norm_mul, norm_mul, hn, one_mul, hw]
    have := root_gap hq hv (fun h => hne ((div_eq_one_iff_eq h0).1 h))
    exact key _ (by nlinarith [norm_nonneg (u / u' - 1)]) (norm_nonneg _)
  · have e : spin c u w + spin c u' w - 2 * c = u' * (u / u' + 1) * (w - c) := by
      simp only [spin]; field_simp; ring
    by_cases h1 : u / u' = -1
    · left
      rw [h1] at e
      linear_combination e
    · right
      rw [e, norm_mul, norm_mul, hn, one_mul, hw]
      have h2 : (-(u / u')) ^ (2 * q) = 1 := by
        rw [pow_mul, neg_sq, ← pow_mul, mul_comm, pow_mul, hv, one_pow]
      have := root_gap (by omega) h2 (fun h => h1 (by linear_combination -h))
      have e2 : ‖-(u / u') - 1‖ = ‖u / u' + 1‖ := by
        rw [← norm_neg]; congr 1; ring
      rw [e2] at this
      push_cast at this
      exact key _ this (norm_nonneg _)

/-! ## 4. Balanced sets: the smallest enclosing circle -/

/-- The points of `I` at distance `ρ` from `c` are not in an open half plane at `c`.  With all of
`I` in the closed disk this says that the disk is the smallest enclosing one (`Bal.isSED`). -/
def Bal (I : Finset ℂ) (c : ℂ) (ρ : ℝ) : Prop :=
  ∀ v : ℂ, ∃ b ∈ I, ‖b - c‖ = ρ ∧ 0 ≤ ((b - c) * conj v).re

theorem Inv.image {m : ℕ} (hm : 1 ≤ m) {F : Finset ℂ} {c : ℂ} (h : Inv m F c) {u : ℂ}
    (hu : u ^ m = 1) : F.image (spin c u) = F := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact h u hu x hx
  · rw [Finset.card_image_of_injective _ fun _ _ h => spin_inj (root_ne_zero hm hu) h]

/-- A set with a nontrivial rotational symmetry about `c` has the centroid `c`. -/
theorem sum_inv {m : ℕ} (hm : 2 ≤ m) {F : Finset ℂ} {c : ℂ} (h : Inv m F c) :
    ∑ f ∈ F, (f - c) = 0 := by
  have hz := Complex.isPrimitiveRoot_exp m (by omega)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have h1 : ∑ f ∈ F, (f - c) = ζ * ∑ f ∈ F, (f - c) := by
    conv_lhs => rw [← h.image (by omega) hz.pow_eq_one]
    rw [Finset.sum_image fun _ _ _ _ h => spin_inj (root_ne_zero (by omega) hz.pow_eq_one) h,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => spin_sub _ _ _
  have h2 : (ζ - 1) * ∑ f ∈ F, (f - c) = 0 := by linear_combination -h1
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (hz.ne_one (by omega)))

theorem inv_orb {m : ℕ} (hm : 1 ≤ m) (c x : ℂ) :
    Inv m ((roots m).image fun u => spin c u x) c := by
  intro u hu y hy
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
  rw [spin_mul]
  exact Finset.mem_image_of_mem (fun u => spin c u x)
    ((mem_roots hm).2 (by rw [mul_pow, hu, (mem_roots hm).1 hv, one_mul]))

/-- A regular polygon on the circle balances it. -/
theorem bal_of_orbit {m : ℕ} (hm : 2 ≤ m) {S : Finset ℂ} {c t : ℂ} {ρ : ℝ}
    (hS : ∀ u : ℂ, u ^ m = 1 → spin c u t ∈ S) (ht : ‖t - c‖ = ρ) : Bal S c ρ := by
  intro v
  have hm1 : 1 ≤ m := by omega
  by_contra hcon
  push Not at hcon
  have h0 := sum_inv hm (inv_orb hm1 c t)
  have hneg : ∑ f ∈ (roots m).image (fun u => spin c u t), ((f - c) * conj v).re < 0 := by
    refine Finset.sum_neg ?_ ?_
    · intro y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
      have hu' := (mem_roots hm1).1 hu
      exact hcon _ (hS u hu') (by rw [spin_norm hm1 hu', ht])
    · exact ⟨_, Finset.mem_image_of_mem _ ((mem_roots hm1).2 (one_pow m))⟩
  rw [← Complex.re_sum, ← Finset.sum_mul, h0, zero_mul, Complex.zero_re] at hneg
  exact lt_irrefl _ hneg

theorem sq_norm_add (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * conj b).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]

theorem Bal.le {I : Finset ℂ} {c c' : ℂ} {ρ ρ' : ℝ} (h : Bal I c ρ)
    (h' : ∀ x ∈ I, ‖x - c'‖ ≤ ρ') : 0 ≤ ρ' ∧ ρ ^ 2 + ‖c - c'‖ ^ 2 ≤ ρ' ^ 2 := by
  obtain ⟨b, hb, h1, h2⟩ := h (c - c')
  have h3 := sq_norm_add (b - c) (c - c')
  rw [show b - c + (c - c') = b - c' by ring, h1] at h3
  have h4 := h' b hb
  have h5 := norm_nonneg (b - c')
  exact ⟨h5.trans h4, by nlinarith⟩

theorem Bal.unique {I : Finset ℂ} {c c' : ℂ} {ρ ρ' : ℝ} (h : Bal I c ρ) (h' : Bal I c' ρ')
    (hi : ∀ x ∈ I, ‖x - c‖ ≤ ρ) (hi' : ∀ x ∈ I, ‖x - c'‖ ≤ ρ') : c = c' := by
  have h1 := (h.le hi').2
  have h2 := (h'.le hi).2
  rw [norm_sub_rev c' c] at h2
  have : ‖c - c'‖ ^ 2 ≤ 0 := by linarith
  have : ‖c - c'‖ = 0 := by nlinarith [norm_nonneg (c - c')]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

theorem Bal.mono {I J : Finset ℂ} {c : ℂ} {ρ : ℝ} (h : Bal I c ρ)
    (hJ : ∀ x ∈ I, ‖x - c‖ = ρ → x ∈ J) : Bal J c ρ := fun v => by
  obtain ⟨b, hb, h1, h2⟩ := h v
  exact ⟨b, hJ b hb h1, h1, h2⟩

/-! ## 5. Stretched configurations -/

/-- `F` is a regular polygon about `c` with at least two corners, and their number divides `q`. -/
def Gon (q : ℕ) (F : Finset ℂ) (c : ℂ) : Prop := 2 ≤ F.card ∧ F.card ∣ q ∧ Inv F.card F c

/-- **A stretched configuration** `V = I ∪ F` with stretch `k`: the robots of `I` are in the closed
disk of centre `c` and radius `ρ`, with one of them on its circle; the robots of `F` are on the
circle of radius `kρ`.  The robots of `F` are pairwise far apart, and two of them are opposite or
their midpoint is far from `c`.  Either the disk is the smallest one that encloses `I`, or `F` is a
regular polygon; so the centre can be read from the configuration (`Str.unique`). -/
structure Str (q : ℕ) (k : ℝ) (V I F : Finset ℂ) (c : ℂ) (ρ : ℝ) : Prop where
  part : V = I ∪ F
  rho : 0 < ρ
  two : 2 ≤ I.card
  ne : F.Nonempty
  inn : ∀ x ∈ I, ‖x - c‖ ≤ ρ
  top : ∃ x ∈ I, ‖x - c‖ = ρ
  out : ∀ x ∈ F, ‖x - c‖ = k * ρ
  sep : ∀ f ∈ F, ∀ f' ∈ F, f ≠ f' →
    8 * ρ ≤ ‖f - f'‖ ∧ (f + f' = 2 * c ∨ 8 * ρ ≤ ‖f + f' - 2 * c‖)
  kind : Bal I c ρ ∨ Gon q F c

section Unique

variable {q : ℕ} {k k' : ℝ} {V I F I' F' : Finset ℂ} {c c' : ℂ} {ρ ρ' : ℝ}

theorem Str.far (h : Str q k V I F c ρ) {f x : ℂ} (hf : f ∈ F) (hx : x ∈ I) :
    (k - 1) * ρ ≤ ‖f - x‖ := by
  have h1 := h.out f hf
  have h2 := h.inn x hx
  have h3 := norm_sub_norm_le (f - c) (x - c)
  rw [show f - c - (x - c) = f - x by ring] at h3
  linarith

theorem Str.not_both (h : Str q k V I F c ρ) (hk : 16 ≤ k) {x : ℂ} (hx : x ∈ I) : x ∉ F := by
  intro hf
  have h1 := h.far hf hx
  rw [sub_self, norm_zero] at h1
  nlinarith [h.rho]

theorem Str.mem_out (h : Str q k V I F c ρ) (hk : 16 ≤ k) {x : ℂ} (hx : x ∈ V)
    (hn : ‖x - c‖ = k * ρ) : x ∈ F := by
  rw [h.part] at hx
  refine (Finset.mem_union.1 hx).resolve_left fun hI => ?_
  have := h.inn x hI
  nlinarith [h.rho]

theorem Str.mem_inn (h : Str q k V I F c ρ) {x : ℂ} (hx : x ∈ V)
    (hn : ‖x - c‖ ≠ k * ρ) : x ∈ I := by
  rw [h.part] at hx
  exact (Finset.mem_union.1 hx).resolve_right fun hF => hn (h.out x hF)

theorem Str.ne_c (h : Str q k V I F c ρ) (hk : 16 ≤ k) {f : ℂ} (hf : f ∈ F) : f ≠ c := by
  rintro rfl
  have h1 := h.out _ hf
  rw [sub_self, norm_zero] at h1
  nlinarith [h.rho]

theorem Str.parts_aux (h : Str q k V I F c ρ) (h' : Str q k' V I' F' c' ρ') (hk : 16 ≤ k)
    (hk' : 16 ≤ k') (hρ : ρ ≤ ρ') : I = I' ∧ F = F' := by
  have r := h.rho
  have r' := h'.rho
  have hI : I ⊆ I' := by
    intro x hx
    have hxV : x ∈ V := by rw [h.part]; exact Finset.mem_union_left _ hx
    by_contra hx'
    have hxF : x ∈ F' := by
      rw [h'.part] at hxV; exact (Finset.mem_union.1 hxV).resolve_left hx'
    obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne (show 1 < I.card from h.two) x
    have hyV : y ∈ V := by rw [h.part]; exact Finset.mem_union_left _ hy
    have hd : ‖x - y‖ ≤ 2 * ρ := by
      have h1 := norm_sub_le (x - c) (y - c)
      rw [show x - c - (y - c) = x - y by ring] at h1
      linarith [h.inn x hx, h.inn y hy]
    rw [h'.part] at hyV
    rcases Finset.mem_union.1 hyV with hy' | hy'
    · have := h'.far hxF hy'
      nlinarith
    · have := (h'.sep x hxF y hy' hne.symm).1
      linarith
  have hF : F' ⊆ F := by
    intro f hf
    have hfV : f ∈ V := by rw [h'.part]; exact Finset.mem_union_right _ hf
    rw [h.part] at hfV
    exact (Finset.mem_union.1 hfV).resolve_left fun hfI => h'.not_both hk' (hI hfI) hf
  have hdis : ∀ f ∈ F, f ∉ I' := by
    intro f hf hf'
    obtain ⟨f', hf1⟩ := h'.ne
    obtain ⟨x, hx, -⟩ := h.top
    have h1 := h.far hf hx
    have h2 : ‖f - x‖ ≤ 2 * ρ' := by
      have h1 := norm_sub_le (f - c') (x - c')
      rw [show f - c' - (x - c') = f - x by ring] at h1
      linarith [h'.inn f hf', h'.inn x (hI hx)]
    have h3 := h'.far hf1 hf'
    have h4 : ‖f' - f‖ ≤ 2 * (k * ρ) := by
      have h1 := norm_sub_le (f' - c) (f - c)
      rw [show f' - c - (f - c) = f' - f by ring] at h1
      linarith [h.out f hf, h.out f' (hF hf1)]
    have h5 : 15 * ρ' ≤ (k' - 1) * ρ' := by nlinarith
    nlinarith
  have hFe : F = F' := by
    refine Finset.Subset.antisymm (fun f hf => ?_) hF
    have hfV : f ∈ V := by rw [h.part]; exact Finset.mem_union_right _ hf
    rw [h'.part] at hfV
    exact (Finset.mem_union.1 hfV).resolve_left (hdis f hf)
  refine ⟨Finset.Subset.antisymm hI fun x hx => ?_, hFe⟩
  have hxV : x ∈ V := by rw [h'.part]; exact Finset.mem_union_left _ hx
  rw [h.part] at hxV
  exact (Finset.mem_union.1 hxV).resolve_right fun hf => hdis x hf hx

theorem Str.centre_aux (h : Str q k V I F c ρ) (h' : Str q k' V I F c' ρ')
    (hk' : 16 ≤ k') (hkk : k ≤ 2 * k') (hg : Gon q F c') : c = c' := by
  by_contra hne
  have r := h.rho
  have r' := h'.rho
  have he : c' - c ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  obtain ⟨h2, -, hinv⟩ := hg
  have ht : ∀ f ∈ F, 2 * ((f - c') * conj (c' - c)).re =
      (k * ρ) ^ 2 - (k' * ρ') ^ 2 - ‖c' - c‖ ^ 2 := by
    intro f hf
    have := sq_norm_add (f - c') (c' - c)
    rw [show f - c' + (c' - c) = f - c by ring, h.out f hf, h'.out f hf] at this
    linarith
  have h0 := sum_inv h2 hinv
  have hs : ∑ f ∈ F, 2 * ((f - c') * conj (c' - c)).re = 0 := by
    rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, h0]; simp
  rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul] at hs
  have hcard : (F.card : ℝ) ≠ 0 := by
    have : F.card ≠ 0 := by omega
    exact_mod_cast this
  have hT := (mul_eq_zero.1 hs).resolve_left hcard
  have ht0 : ∀ f ∈ F, ((f - c') * conj (c' - c)).re = 0 := fun f hf => by
    have := ht f hf; rw [hT] at this; linarith
  obtain ⟨f, hf⟩ := h.ne
  have hz := Complex.isPrimitiveRoot_exp F.card (by omega)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / F.card)
  have hf1 := hinv ζ hz.pow_eq_one f hf
  have e1 := ht0 f hf
  have e2 := ht0 _ hf1
  rw [spin_sub, mul_assoc] at e2
  have hy : ((f - c') * conj (c' - c)) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (h'.ne_c hk' hf)) ((map_ne_zero _).2 he)
  set y := (f - c') * conj (c' - c)
  have hyi : y.im ≠ 0 := fun hi => hy (Complex.ext e1 hi)
  have hzi : ζ.im = 0 := by
    rw [Complex.mul_re, e1, mul_zero, zero_sub, neg_eq_zero] at e2
    exact (mul_eq_zero.1 e2).resolve_right hyi
  have hzn := root_norm (by omega) hz.pow_eq_one
  have hz1 : ζ = -1 := by
    have h1 : ζ.re ^ 2 = 1 := by
      have := Complex.sq_norm ζ
      rw [hzn, Complex.normSq_apply, hzi] at this
      linarith
    have h2' : (ζ.re - 1) * (ζ.re + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h2' with h | h
    · exact absurd (Complex.ext (by simp; linarith) (by simpa using hzi)) (hz.ne_one (by omega))
    · exact Complex.ext (by simp; linarith) (by simpa using hzi)
  have hsum : f + spin c' ζ f = 2 * c' := by rw [hz1]; simp only [spin]; ring
  have hd : ‖f - spin c' ζ f‖ = 2 * (k' * ρ') := by
    rw [hz1, show f - spin c' (-1) f = 2 * (f - c') by simp only [spin]; ring, norm_mul,
      h'.out f hf]
    simp
  have hne' : f ≠ spin c' ζ f := by
    intro e
    rw [← e, sub_self, norm_zero] at hd
    nlinarith
  rcases (h.sep f hf _ hf1 hne').2 with h3 | h3
  · rw [hsum] at h3
    exact hne (mul_left_cancel₀ two_ne_zero h3).symm
  · rw [hsum, show 2 * c' - 2 * c = 2 * (c' - c) by ring, norm_mul] at h3
    norm_num at h3
    obtain ⟨x, hx, -⟩ := h.top
    have h4 := norm_sub_le (x - c) (x - c')
    rw [show x - c - (x - c') = c' - c by ring] at h4
    have h5 := h.inn x hx
    have h6 := h'.inn x hx
    have h7 := norm_sub_le (f - c) (spin c' ζ f - c)
    rw [show f - c - (spin c' ζ f - c) = f - spin c' ζ f by ring, hd, h.out f hf,
      h.out _ hf1] at h7
    nlinarith

/-- **The robots can read the stretch.**  With all stretches between `K` and `2K`, `K ≥ 16`, a
configuration is stretched in at most one way: outer robots, centre, radius and stretch are
determined. -/
theorem Str.unique (h : Str q k V I F c ρ) (h' : Str q k' V I' F' c' ρ') {K : ℝ} (hK : 16 ≤ K)
    (hk : K ≤ k) (hk2 : k ≤ 2 * K) (hk' : K ≤ k') (hk2' : k' ≤ 2 * K) :
    I = I' ∧ F = F' ∧ c = c' ∧ ρ = ρ' ∧ k = k' := by
  have hp : I = I' ∧ F = F' := by
    rcases le_total ρ ρ' with hl | hl
    · exact h.parts_aux h' (hK.trans hk) (hK.trans hk') hl
    · have := h'.parts_aux h (hK.trans hk') (hK.trans hk) hl
      exact ⟨this.1.symm, this.2.symm⟩
  obtain ⟨rfl, rfl⟩ := hp
  have hc : c = c' := by
    rcases h.kind with hb | hg
    · rcases h'.kind with hb' | hg'
      · exact hb.unique hb' h.inn h'.inn
      · exact h.centre_aux h' (hK.trans hk') (by linarith) hg'
    · exact (h'.centre_aux h (hK.trans hk) (by linarith) hg).symm
  subst hc
  have hr : ρ = ρ' := by
    obtain ⟨x, hx, e⟩ := h.top
    obtain ⟨x', hx', e'⟩ := h'.top
    exact le_antisymm (e ▸ h'.inn x hx) (e' ▸ h.inn x' hx')
  subst hr
  obtain ⟨f, hf⟩ := h.ne
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  exact mul_right_cancel₀ h.rho.ne' ((h.out f hf).symm.trans (h'.out f hf))

end Unique

/-! ## 6. Similarities keep the states -/

theorem sim_sub (z b x y : ℂ) : sim z b x - sim z b y = z * (x - y) := by simp only [sim]; ring

theorem sim_spin (z b c u x : ℂ) : spin (sim z b c) u (sim z b x) = sim z b (spin c u x) := by
  simp only [sim, spin]; ring

theorem Inv.sim {m : ℕ} {S : Finset ℂ} {c : ℂ} (h : Inv m S c) (z b : ℂ) :
    Inv m (S.image (sim z b)) (sim z b c) := by
  intro u hu y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  rw [sim_spin]
  exact Finset.mem_image_of_mem _ (h u hu x hx)

theorem Inv.of_sim {m : ℕ} {S : Finset ℂ} {c z b : ℂ} (hz : z ≠ 0)
    (h : Inv m (S.image (SymmetricCircles.sim z b)) (SymmetricCircles.sim z b c)) : Inv m S c := by
  intro u hu x hx
  have := h u hu _ (Finset.mem_image_of_mem _ hx)
  rw [sim_spin] at this
  exact (sim_inj hz).mem_finset_image.1 this

theorem Bal.sim {I : Finset ℂ} {c : ℂ} {ρ : ℝ} (h : Bal I c ρ) (z b : ℂ) :
    Bal (I.image (sim z b)) (sim z b c) (‖z‖ * ρ) := by
  intro v
  obtain ⟨x, hx, h1, h2⟩ := h (conj z * v)
  refine ⟨_, Finset.mem_image_of_mem _ hx, by rw [sim_sub, norm_mul, h1], ?_⟩
  rw [sim_sub]
  rw [map_mul, Complex.conj_conj] at h2
  rwa [show z * (x - c) * conj v = (x - c) * (z * conj v) by ring]

theorem card_image_sim {z b : ℂ} (hz : z ≠ 0) (S : Finset ℂ) :
    (S.image (sim z b)).card = S.card := Finset.card_image_of_injective _ (sim_inj hz)

theorem Gon.sim {q : ℕ} {F : Finset ℂ} {c : ℂ} (h : Gon q F c) {z : ℂ} (hz : z ≠ 0) (b : ℂ) :
    Gon q (F.image (sim z b)) (sim z b c) := by
  unfold Gon
  rw [card_image_sim hz]
  exact ⟨h.1, h.2.1, h.2.2.sim z b⟩

theorem Str.map {q : ℕ} {k : ℝ} {V I F : Finset ℂ} {c : ℂ} {ρ : ℝ} (h : Str q k V I F c ρ)
    {z : ℂ} (hz : z ≠ 0) (b : ℂ) :
    Str q k (V.image (sim z b)) (I.image (sim z b)) (F.image (sim z b)) (sim z b c)
      (‖z‖ * ρ) := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  refine ⟨by rw [h.part, Finset.image_union], mul_pos hz' h.rho, by
    rw [card_image_sim hz]; exact h.two, h.ne.image _, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [sim_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (h.inn x hx) hz'.le
  · obtain ⟨x, hx, e⟩ := h.top
    exact ⟨_, Finset.mem_image_of_mem _ hx, by rw [sim_sub, norm_mul, e]⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [sim_sub, norm_mul, h.out x hx]; ring
  · intro y hy y' hy' hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hy'
    obtain ⟨h1, h2⟩ := h.sep x hx x' hx' fun e => hne (by rw [e])
    refine ⟨?_, ?_⟩
    · rw [sim_sub, norm_mul]
      nlinarith
    · rcases h2 with h2 | h2
      · left; simp only [SymmetricCircles.sim]; linear_combination z * h2
      · right
        rw [show SymmetricCircles.sim z b x + SymmetricCircles.sim z b x' -
          2 * SymmetricCircles.sim z b c = z * (x + x' - 2 * c) by
            simp only [SymmetricCircles.sim]; ring, norm_mul]
        nlinarith
  · exact h.kind.imp (fun h => h.sim z b) (fun h => h.sim hz b)

/-- A symmetry of a stretched configuration fixes its centre. -/
theorem Str.fix {q : ℕ} {k : ℝ} {V I F : Finset ℂ} {c : ℂ} {ρ : ℝ} (h : Str q k V I F c ρ)
    (hk : 16 ≤ k) (z b : ℂ) (hz : z ≠ 0) (hV : V.image (sim z b) = V) : sim z b c = c := by
  have h1 := h.map hz b
  rw [hV] at h1
  exact (h1.unique h hk le_rfl (by linarith) le_rfl (by linarith)).2.2.1

/-- Every rotational symmetry of `V` about `c` has an order that divides `q`. -/
def SymD (q : ℕ) (c : ℂ) (V : Finset ℂ) : Prop := ∀ m, 1 ≤ m → Inv m V c → m ∣ q

/-- If the points of `V` at distance `r` from `c` are all in one class of order `g`, then the order
of every symmetry of `V` divides `g`. -/
theorem symD_of_circle {q g : ℕ} (hgq : g ∣ q) {V B : Finset ℂ} {c w : ℂ} (hw : w ≠ c)
    (hB : B.Nonempty) (hg : ∀ u ∈ B, u ^ g = 1) (hg1 : 1 ≤ g) (hBV : ∀ u ∈ B, spin c u w ∈ V)
    (hV : ∀ x ∈ V, ‖x - c‖ = ‖w - c‖ → ∃ u ∈ B, x = spin c u w) : SymD q c V := by
  intro m hm hinv
  have hz := Complex.isPrimitiveRoot_exp m (by omega)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  obtain ⟨b, hb⟩ := hB
  have h1 := hinv ζ hz.pow_eq_one _ (hBV b hb)
  obtain ⟨b', hb', e⟩ := hV _ h1 (by rw [spin_norm hm hz.pow_eq_one, spin_norm hg1 (hg b hb)])
  rw [spin_mul] at e
  have e' := spin_inj_left hw e
  refine dvd_trans (hz.dvd_of_pow_eq_one g ?_) hgq
  have := hg b' hb'
  rwa [← e', mul_pow, hg b hb, mul_one] at this

/-! ## 7. Lemma 4: the steps -/

/-- One class of `V` can be moved, and for every nonempty set of active robots of the class the new
configuration has the property `Q`. -/
def ClassStep (V : Finset ℂ) (c : ℂ) (Q : Finset ℂ → Prop) : Prop :=
  ∃ (g : ℕ) (x w : ℂ), 1 ≤ g ∧ (∀ u : ℂ, u ≠ 0 → ((∀ x ∈ V, spin c u x ∈ V) ↔ u ^ g = 1)) ∧
    x ∈ V ∧ x ≠ c ∧ w ≠ c ∧ (∀ u : ℂ, u ^ g = 1 → spin c u w ∉ V) ∧
    ∀ B : Finset ℂ, B.Nonempty → (∀ u ∈ B, u ^ g = 1) → Q (swap V c x w B)

theorem ClassStep.good {V : Finset ℂ} {c : ℂ} {Q : Finset ℂ → Prop} (h : ClassStep V c Q)
    (hfix : ∀ z b : ℂ, z ≠ 0 → V.image (sim z b) = V → sim z b c = c)
    {St : ℕ → Finset ℂ → Prop} {Ex : Finset ℂ → Prop}
    (hQ : ∀ V', Q V' → ∀ m, St m V → Ex V' ∨ ∃ m' < m, St m' V') :
    ∃ φ, Commutes V φ ∧ Good St Ex V φ := by
  obtain ⟨g, x, w, hg, hG, hxV, hx, hw, hw', hB⟩ := h
  exact good_of_class hg hG hxV hx hw hw' hfix fun B h1 h2 => hQ _ (hB B h1 h2)

/-- A stretched configuration in the course of Lemma 4: `m` robots are on the outer circle, no robot
is at the centre, and the order of every symmetry divides `q`. -/
def Red (q : ℕ) (k : ℝ) (m : ℕ) (V : Finset ℂ) : Prop :=
  ∃ I F c ρ, Str q k V I F c ρ ∧ F.card = m ∧ c ∉ V ∧ SymD q c V

/-- The `m`-symmetric circular configuration (`2 ≤ m`, `m ∣ q`) with stretch `k`. -/
def SccC (q : ℕ) (k : ℝ) (V : Finset ℂ) : Prop :=
  ∃ I F c ρ, Str q k V I F c ρ ∧ Gon q F c ∧ c ∉ V

/-- A start of Lemma 4: the symmetries about `c` have order `g`, `1 < g < |V|`, `g ∣ q`, and no
robot is at `c`. -/
def Start (q : ℕ) (V : Finset ℂ) : Prop :=
  ∃ (c : ℂ) (g : ℕ), c ∉ V ∧ 2 ≤ g ∧ g ∣ q ∧ g < V.card ∧
    ∀ u : ℂ, u ≠ 0 → ((∀ x ∈ V, spin c u x ∈ V) ↔ u ^ g = 1)

theorem spin_ne {c u x : ℂ} (hu : u ≠ 0) (hx : x ≠ c) : spin c u x ≠ c := by
  intro h
  have := spin_sub c u x
  rw [h, sub_self] at this
  exact mul_ne_zero hu (sub_ne_zero.2 hx) this.symm

/-- **Lemma 4, first move (p. 137).**  A class of robots nearest to the centre moves out along its
rays.  Whichever of them are active, the result is stretched. -/
theorem start_step {q : ℕ} (hq : 1 ≤ q) {k : ℝ} (hk : 16 * q ≤ k) {V : Finset ℂ} {c : ℂ} {g : ℕ}
    (hc : c ∉ V) (hg : 2 ≤ g) (hgq : g ∣ q) (hgV : g < V.card)
    (hG : ∀ u : ℂ, u ≠ 0 → ((∀ x ∈ V, spin c u x ∈ V) ↔ u ^ g = 1)) :
    ClassStep V c fun V' => ∃ m ≤ V.card, Red q k m V' := by
  have hg1 : 1 ≤ g := by omega
  have hk16 : 16 ≤ k := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hinv : Inv g V c := fun u hu => (hG u (root_ne_zero hg1 hu)).2 hu
  have hVne : V.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨x, hxV, hxmin⟩ := Finset.exists_min_image V (fun x => ‖x - c‖) hVne
  have hx : x ≠ c := fun h => hc (h ▸ hxV)
  set O := (roots g).image fun u => spin c u x with hO
  have hOc : O.card = g := by rw [hO, card_orb hx, card_roots hg1]
  have hT : (V \ O).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro h
    have := Finset.card_le_card h
    omega
  obtain ⟨t, htT, htmax⟩ := Finset.exists_max_image (V \ O) (fun x => ‖x - c‖) hT
  obtain ⟨htV, htO⟩ := Finset.mem_sdiff.1 htT
  have ht : t ≠ c := fun h => hc (h ▸ htV)
  set ρ := ‖t - c‖ with hρdef
  have hρ : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 ht)
  have hdisk : ∀ y ∈ V, ‖y - c‖ ≤ ρ := by
    intro y hy
    by_cases hyO : y ∈ O
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hyO
      rw [spin_norm hg1 ((mem_roots hg1).1 hu)]
      exact hxmin t htV
    · exact htmax y (Finset.mem_sdiff.2 ⟨hy, hyO⟩)
  have htu : ∀ u : ℂ, u ^ g = 1 → spin c u t ∈ V ∧ spin c u t ∉ O := by
    intro u hu
    refine ⟨hinv u hu t htV, fun h => htO ?_⟩
    have := inv_orb hg1 c x _ (root_inv hu) _ h
    rwa [spin_mul, inv_mul_cancel₀ (root_ne_zero hg1 hu), spin_one] at this
  have hxn : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  set w := c + ((k * ρ / ‖x - c‖ : ℝ) : ℂ) * (x - c) with hw
  have hkρ : 0 < k * ρ := by positivity
  have hwn : ‖w - c‖ = k * ρ := by
    rw [hw, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hwc : w ≠ c := fun h => by rw [h, sub_self, norm_zero] at hwn; linarith
  have hout : ∀ y ∈ V, ‖y - c‖ ≠ k * ρ := fun y hy h => by
    have := hdisk y hy
    nlinarith
  refine ⟨g, x, w, hg1, hG, hxV, hx, hwc, fun u hu h => hout _ h (by rw [spin_norm hg1 hu, hwn]),
    fun B hB hBg => ?_⟩
  have hsub : (B.image fun u => spin c u x) ⊆ O := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_image_of_mem (fun u => spin c u x) ((mem_roots hg1).2 (hBg u hu))
  have hTI : ∀ u : ℂ, u ^ g = 1 → spin c u t ∈ V \ B.image fun u => spin c u x := fun u hu =>
    Finset.mem_sdiff.2 ⟨(htu u hu).1, fun h => (htu u hu).2 (hsub h)⟩
  have ht1 : t ∈ V \ B.image fun u => spin c u x := by
    simpa [spin_one] using hTI 1 (one_pow g)
  have hqg : ∀ u : ℂ, u ^ g = 1 → u ^ q = 1 := by
    intro u hu
    obtain ⟨d, rfl⟩ := hgq
    rw [pow_mul, hu, one_pow]
  have hstr : Str q k (swap V c x w B) (V \ B.image fun u => spin c u x)
      (B.image fun u => spin c u w) c ρ := by
    refine ⟨rfl, hρ, ?_, hB.image _, fun y hy => hdisk y (Finset.mem_sdiff.1 hy).1,
      ⟨t, ht1, rfl⟩, ?_, ?_, Or.inl (bal_of_orbit hg hTI rfl)⟩
    · have hz := Complex.isPrimitiveRoot_exp g (by omega)
      refine Finset.one_lt_card.2 ⟨t, ht1, _, hTI _ hz.pow_eq_one, fun h => ?_⟩
      have := spin_inj_left ht ((spin_one c t).trans h)
      exact hz.ne_one (by omega) this.symm
    · intro y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
      rw [spin_norm hg1 (hBg u hu), hwn]
    · intro y hy y' hy' hne
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hy'
      exact sep_of_roots hq hk hρ hwn (hqg u (hBg u hu)) (hqg u' (hBg u' hu'))
        fun h => hne (by rw [h])
  have hcard : (swap V c x w B).card = V.card :=
    card_swap hx hwc (fun u hu => hinv u (hBg u hu) x hxV)
      fun u hu h => hout _ h (by rw [spin_norm hg1 (hBg u hu), hwn])
  refine ⟨_, ?_, _, _, _, _, hstr, rfl, ?_, ?_⟩
  · rw [← hcard]; exact Finset.card_le_card Finset.subset_union_right
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · exact hc (Finset.mem_sdiff.1 h).1
    · obtain ⟨u, hu, e⟩ := Finset.mem_image.1 h
      exact spin_ne (root_ne_zero hg1 (hBg u hu)) hwc e
  · refine symD_of_circle hgq hwc hB hBg hg1
      (fun u hu => Finset.mem_union_right _ (Finset.mem_image_of_mem (fun u => spin c u w) hu)) ?_
    intro y hy hn
    rw [hwn] at hn
    rcases Finset.mem_union.1 hy with h | h
    · exact absurd hn (hout y (Finset.mem_sdiff.1 h).1)
    · obtain ⟨u, hu, e⟩ := Finset.mem_image.1 h
      exact ⟨u, hu, e.symm⟩

/-- Outer robots that move to free places in the closed disk, while another one stays outside. -/
theorem Str.pull {q : ℕ} {k : ℝ} {V I F : Finset ℂ} {c : ℂ} {ρ : ℝ} (h : Str q k V I F c ρ)
    (hk : 16 ≤ k) (hb : Bal I c ρ) {f w : ℂ} {B : Finset ℂ}
    (hf : ∀ u ∈ B, spin c u f ∈ F) (hw : ∀ u ∈ B, ‖spin c u w - c‖ ≤ ρ)
    (hne : (F \ B.image fun u => spin c u f).Nonempty) :
    Str q k (swap V c f w B) (I ∪ B.image fun u => spin c u w)
      (F \ B.image fun u => spin c u f) c ρ := by
  have hsub : F \ (B.image fun u => spin c u f) ⊆ F := Finset.sdiff_subset
  refine ⟨?_, h.rho, h.two.trans (Finset.card_le_card Finset.subset_union_left), hne, ?_, ?_,
    fun y hy => h.out y (hsub hy), fun y hy y' hy' => h.sep y (hsub hy) y' (hsub hy'),
    Or.inl (hb.mono fun x hx _ => Finset.mem_union_left _ hx)⟩
  · unfold swap
    have hd : ∀ y ∈ I, y ∉ B.image fun u => spin c u f := by
      intro y hy hy'
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy'
      exact h.not_both hk hy (hf u hu)
    ext y
    rw [h.part]
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨h1 | h1, h2⟩ | h1)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl (Or.inr h1)
    · rintro ((h1 | h1) | ⟨h1, h2⟩)
      · exact Or.inl ⟨Or.inl h1, hd y h1⟩
      · exact Or.inr h1
      · exact Or.inl ⟨Or.inr h1, h2⟩
  · intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · exact h.inn y hy
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
      exact hw u hu
  · obtain ⟨x, hx, e⟩ := h.top
    exact ⟨x, Finset.mem_union_left _ hx, e⟩

theorem card_pull_lt {F : Finset ℂ} {c f : ℂ} {B : Finset ℂ} (hB : B.Nonempty)
    (hf : ∀ u ∈ B, spin c u f ∈ F) : (F \ B.image fun u => spin c u f).card < F.card := by
  obtain ⟨u, hu⟩ := hB
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.2
    ⟨_, hf u hu, fun h => (Finset.mem_sdiff.1 h).2 ?_⟩)
  exact Finset.mem_image_of_mem (fun u => spin c u f) hu

/-- The symmetries of a stretched configuration keep the outer robots. -/
theorem Str.spin_out {q : ℕ} {k : ℝ} {V I F : Finset ℂ} {c : ℂ} {ρ : ℝ} (h : Str q k V I F c ρ)
    (hk : 16 ≤ k) {g : ℕ} (hg : 1 ≤ g) (hinv : Inv g V c) {u f : ℂ} (hu : u ^ g = 1)
    (hf : f ∈ F) : spin c u f ∈ F :=
  h.mem_out hk (hinv u hu f (by rw [h.part]; exact Finset.mem_union_right _ hf))
    (by rw [spin_norm hg hu, h.out f hf])

theorem Str.exists_order {q : ℕ} {k : ℝ} {V I F : Finset ℂ} {c : ℂ} {ρ : ℝ}
    (h : Str q k V I F c ρ) (hk : 16 ≤ k) : ∃ g : ℕ, 1 ≤ g ∧
      ∀ u : ℂ, u ≠ 0 → ((∀ x ∈ V, spin c u x ∈ V) ↔ u ^ g = 1) := by
  obtain ⟨f, hf⟩ := h.ne
  exact SymmetricCircles.exists_order V c
    ⟨f, by rw [h.part]; exact Finset.mem_union_right _ hf, h.ne_c hk hf⟩

/-- A radius that no robot of `I` has. -/
theorem exists_fresh (I : Finset ℂ) (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ s : ℝ, 0 < s ∧ s < ρ ∧ ∀ x ∈ I, ‖x - c‖ ≠ s := by
  obtain ⟨s, hs, hs'⟩ := (Set.Ioo_infinite hρ).exists_notMem_finset (I.image fun x => ‖x - c‖)
  exact ⟨s, hs.1, hs.2, fun x hx e => hs' (Finset.mem_image.2 ⟨x, hx, e⟩)⟩

/-- **Lemma 4, the failed robots return (p. 137).**  If the outer robots are not one regular polygon
whose order divides `q`, then one of their classes, and not all of them, moves in along its rays to
a circle with no robot.  Whichever robots of the class are active, the result is stretched with
fewer outer robots, and its symmetries still divide `q`. -/
theorem reduce_step {q : ℕ} {k : ℝ} (hk : 16 ≤ k) {V I F : Finset ℂ} {c : ℂ} {ρ : ℝ}
    (h : Str q k V I F c ρ) (hc : c ∉ V) (hs : SymD q c V) (h2 : 2 ≤ F.card) (hng : ¬ Gon q F c) :
    ClassStep V c fun V' => ∃ m < F.card, Red q k m V' := by
  obtain ⟨g, hg1, hG⟩ := h.exists_order hk
  have hinv : Inv g V c := fun u hu => (hG u (root_ne_zero hg1 hu)).2 hu
  have hgq : g ∣ q := hs g hg1 hinv
  have hb : Bal I c ρ := h.kind.resolve_right hng
  obtain ⟨f, hf⟩ := h.ne
  have hfc := h.ne_c hk hf
  have horb : ∀ u : ℂ, u ^ g = 1 → spin c u f ∈ F := fun u hu => h.spin_out hk hg1 hinv hu hf
  obtain ⟨f', hf', hfO⟩ : ∃ f' ∈ F, f' ∉ (roots g).image fun u => spin c u f := by
    by_contra hcon
    push Not at hcon
    have e : F = (roots g).image fun u => spin c u f := by
      refine Finset.Subset.antisymm hcon fun y hy => ?_
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
      exact horb u ((mem_roots hg1).1 hu)
    have ec : F.card = g := by rw [e, card_orb hfc, card_roots hg1]
    refine hng ⟨h2, ec ▸ hgq, ?_⟩
    rw [ec]
    exact fun u hu y hy => h.spin_out hk hg1 hinv hu hy
  obtain ⟨s, hs0, hsρ, hsI⟩ := exists_fresh I c h.rho
  have hρ := h.rho
  have hkρ : 0 < k * ρ := by positivity
  set w := c + ((s / (k * ρ) : ℝ) : ℂ) * (f - c) with hw
  have hwn : ‖w - c‖ = s := by
    rw [hw, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      h.out f hf]
    field_simp
  have hwc : w ≠ c := fun e => by rw [e, sub_self, norm_zero] at hwn; linarith
  have hsV : ∀ y ∈ V, ‖y - c‖ ≠ s := by
    intro y hy hn
    rw [h.part] at hy
    rcases Finset.mem_union.1 hy with hy | hy
    · exact hsI y hy hn
    · rw [h.out y hy] at hn; nlinarith
  refine ⟨g, f, w, hg1, hG, by rw [h.part]; exact Finset.mem_union_right _ hf, hfc, hwc,
    fun u hu hV => hsV _ hV (by rw [spin_norm hg1 hu, hwn]), fun B hB hBg => ?_⟩
  have hstr := h.pull hk hb (f := f) (w := w) (B := B) (fun u hu => horb u (hBg u hu))
    (fun u hu => by rw [spin_norm hg1 (hBg u hu), hwn]; exact hsρ.le)
    ⟨f', Finset.mem_sdiff.2 ⟨hf', fun hy => by
      obtain ⟨u, hu, e⟩ := Finset.mem_image.1 hy
      exact hfO (Finset.mem_image.2 ⟨u, (mem_roots hg1).2 (hBg u hu), e⟩)⟩⟩
  refine ⟨_, card_pull_lt hB fun u hu => horb u (hBg u hu), _, _, _, _, hstr, rfl, ?_, ?_⟩
  · intro hy
    rcases Finset.mem_union.1 hy with hy | hy
    · exact hc (Finset.mem_sdiff.1 hy).1
    · obtain ⟨u, hu, e⟩ := Finset.mem_image.1 hy
      exact spin_ne (root_ne_zero hg1 (hBg u hu)) hwc e
  · refine symD_of_circle hgq hwc hB hBg hg1
      (fun u hu => Finset.mem_union_right _ (Finset.mem_image_of_mem (fun u => spin c u w) hu)) ?_
    intro y hy hn
    rw [hwn] at hn
    rcases Finset.mem_union.1 hy with hy | hy
    · exact absurd hn (hsV y (Finset.mem_sdiff.1 hy).1)
    · obtain ⟨u, hu, e⟩ := Finset.mem_image.1 hy
      exact ⟨u, hu, e.symm⟩

/-- **A robot at the centre (G4) of a stretched configuration.**  It moves to any point `w` at a
radius that no other robot has, in a direction that it may choose in its own frame.  After this one
move the configuration is still stretched with the same outer robots, no robot is at the centre, and
no rotation about the centre of an order `m ≥ 2` keeps the configuration (`SymD 1`: every such order
divides `1`). -/
theorem centre_step {q : ℕ} {k : ℝ} (hk : 16 ≤ k) {V I F : Finset ℂ} {c : ℂ} {ρ : ℝ}
    (h : Str q k V I F c ρ) (hc : c ∈ V) {w : ℂ} (hw0 : w ≠ c) (hwρ : ‖w - c‖ < ρ)
    (hwI : ∀ x ∈ I, ‖x - c‖ ≠ ‖w - c‖) :
    Red q k F.card (insert w (V.erase c)) ∧ (insert w (V.erase c)).card = V.card ∧
      SymD 1 c (insert w (V.erase c)) := by
  have hcF : c ∉ F := fun hf => h.ne_c hk hf rfl
  have hcI : c ∈ I := by
    rw [h.part] at hc; exact (Finset.mem_union.1 hc).resolve_right hcF
  have hwI' : w ∉ I := fun hw => hwI w hw rfl
  have hwF : w ∉ F := fun hw => by
    have := h.out w hw
    nlinarith [h.rho]
  have hwV : w ∉ V := by rw [h.part]; simp [hwI', hwF]
  have hρ := h.rho
  have hne : ∀ x, ‖x - c‖ = ρ → x ≠ c := fun x hx e => by
    rw [e, sub_self, norm_zero] at hx; linarith
  have hmem : ∀ x ∈ I, ‖x - c‖ = ρ → x ∈ insert w (I.erase c) := fun x hx hn =>
    Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne x hn, hx⟩)
  have hw1 : spin c 1 w = w := spin_one c w
  have hsym : SymD 1 c (insert w (V.erase c)) := by
    refine symD_of_circle (one_dvd 1) hw0 (Finset.singleton_nonempty 1)
      (fun u hu => by rw [Finset.mem_singleton.1 hu, one_pow]) le_rfl
      (fun u hu => by rw [Finset.mem_singleton.1 hu, hw1]; exact Finset.mem_insert_self _ _) ?_
    intro x hx hn
    refine ⟨1, Finset.mem_singleton_self 1, ?_⟩
    rw [hw1]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rfl
    · exfalso
      have hx := Finset.mem_of_mem_erase hx
      rw [h.part] at hx
      rcases Finset.mem_union.1 hx with hx | hx
      · exact hwI x hx hn
      · rw [h.out x hx] at hn; nlinarith
  refine ⟨⟨insert w (I.erase c), F, c, ρ, ⟨?_, hρ, ?_, h.ne, ?_, ?_, h.out, h.sep, ?_⟩, rfl, ?_, ?_⟩,
    ?_, hsym⟩
  · rw [h.part, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hcF, Finset.insert_union]
  · rw [Finset.card_insert_of_notMem fun hw => hwI' (Finset.mem_of_mem_erase hw),
      Finset.card_erase_of_mem hcI]
    have := h.two; omega
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hwρ.le
    · exact h.inn x (Finset.mem_of_mem_erase hx)
  · obtain ⟨x, hx, e⟩ := h.top
    exact ⟨x, hmem x hx e, e⟩
  · exact h.kind.imp (fun hb => hb.mono hmem) id
  · simp [hw0.symm]
  · exact fun m hm hi => (hsym m hm hi).trans (one_dvd q)
  · rw [Finset.card_insert_of_notMem fun hw => hwV (Finset.mem_of_mem_erase hw),
      Finset.card_erase_of_mem hc]
    have : 0 < V.card := Finset.card_pos.2 ⟨c, hc⟩
    omega

/-! ## 8. Lemma 5: the steps -/

/-- The map that puts a pattern with centre `e` and outer point `p0` into the disk: `e` goes to `c`
and `p0` goes to the ray from `c` to the outer robot `f`, at distance `ρ = ‖f - c‖ / k`. -/
def pl (c : ℂ) (k : ℝ) (e p0 f p : ℂ) : ℂ := c + (f - c) / (k * (p0 - e)) * (p - e)

/-- The inner places: the pattern without the class of the point `p1 m`, placed with the regular
`m`-gon `F`. -/
def T0 (S : Finset ℂ) (k : ℝ) (e p0 : ℂ) (p1 : ℕ → ℂ) (F : Finset ℂ) (c : ℂ) : Finset ℂ :=
  (F ×ˢ S.filter fun p => ∀ u : ℂ, u ^ F.card = 1 → p ≠ spin e u (p1 F.card)).image
    fun a => pl c k e p0 a.1 a.2

/-- **The pattern can be completed**: the inner robots balance their disk, and the outer robots,
turned and shrunk by one number `z` about the centre, are the missing points of a copy of `S`. -/
def Comp (S : Finset ℂ) (k : ℝ) (I F : Finset ℂ) (c : ℂ) (ρ : ℝ) : Prop :=
  Bal I c ρ ∧ ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ * k ≤ 1 ∧ (∀ f ∈ F, spin c z f ∉ I) ∧
    ∃ z' b : ℂ, z' ≠ 0 ∧ I ∪ F.image (spin c z) = S.image (sim z' b)

/-- What Lemma 5 uses of a pattern `S` with symmetricity `q`: its centre `e`, an outermost point
`p0`, and for every `m ∣ q`, `2 ≤ m < |S|`, a point `p1 m` that is not in the `m`-gon of `p0`.
(For `m = |S|` the pattern is that `m`-gon and there is no such point; but a stretched configuration
has inner robots, so its outer polygon has fewer than `|S|` corners.) -/
structure Pat (q : ℕ) (S : Finset ℂ) (e p0 : ℂ) (p1 : ℕ → ℂ) : Prop where
  pos : 1 ≤ q
  cen : e ∉ S
  mem : p0 ∈ S
  far : ∀ p ∈ S, ‖p - e‖ ≤ ‖p0 - e‖
  inv : Inv q S e
  other : ∀ m, 2 ≤ m → m ∣ q → m < S.card →
    p1 m ∈ S ∧ ∀ u : ℂ, u ^ m = 1 → p0 ≠ spin e u (p1 m)

/-- The states of Lemma 5, with the measure (outer robots, then misplaced inner robots). -/
def Con (q : ℕ) (k : ℝ) (S : Finset ℂ) (e p0 : ℂ) (p1 : ℕ → ℂ) (m : ℕ) (V : Finset ℂ) : Prop :=
  ∃ I F c ρ, Str q k V I F c ρ ∧ V.card = S.card ∧
    m = F.card * (S.card + 1) + (I \ T0 S k e p0 p1 F c).card ∧
    (Comp S k I F c ρ ∨ (c ∉ V ∧ Gon q F c))

/-- The configuration is a copy of the pattern. -/
def Formed (S V : Finset ℂ) : Prop := ∃ z b : ℂ, z ≠ 0 ∧ V = S.image (sim z b)

theorem lex_lt {a a' b b' N : ℕ} (h : a' < a) (hb : b' ≤ N) :
    a' * (N + 1) + b' < a * (N + 1) + b := by
  have : (a' + 1) * (N + 1) ≤ a * (N + 1) := Nat.mul_le_mul_right _ h
  rw [Nat.add_mul] at this
  omega

/-- **Lemma 5, last step (p. 137).**  The outer robots go to the missing points, class by class.
With any set of active robots, the pattern is formed or can still be completed, with fewer outer
robots. -/
theorem complete_step {q : ℕ} {k : ℝ} (hk : 16 ≤ k) {S : Finset ℂ} {e p0 : ℂ} {p1 : ℕ → ℂ}
    {V I F : Finset ℂ} {c : ℂ} {ρ : ℝ} (h : Str q k V I F c ρ) (hV : V.card = S.card)
    (hC : Comp S k I F c ρ) (n : ℕ) :
    ClassStep V c fun V' => Formed S V' ∨
      ∃ m < F.card * (S.card + 1) + n, Con q k S e p0 p1 m V' := by
  obtain ⟨g, hg1, hG⟩ := h.exists_order hk
  have hinv : Inv g V c := fun u hu => (hG u (root_ne_zero hg1 hu)).2 hu
  obtain ⟨hb, z, hz, hzk, hzI, z', b, hz', hS⟩ := hC
  obtain ⟨f, hf⟩ := h.ne
  have hfc := h.ne_c hk hf
  have hρ := h.rho
  have horb : ∀ u : ℂ, u ^ g = 1 → spin c u f ∈ F := fun u hu => h.spin_out hk hg1 hinv hu hf
  have hcomm : ∀ u, spin c u (spin c z f) = spin c z (spin c u f) := fun u => by
    rw [spin_mul, spin_mul, mul_comm]
  have hzn : ∀ y ∈ F, ‖spin c z y - c‖ ≤ ρ := by
    intro y hy
    rw [spin_sub, norm_mul, h.out y hy]
    nlinarith
  have hfree : ∀ y ∈ F, spin c z y ∉ V := by
    intro y hy hy'
    rw [h.part] at hy'
    rcases Finset.mem_union.1 hy' with h1 | h1
    · exact hzI y hy h1
    · have h2 := hzn y hy
      rw [h.out _ h1] at h2
      nlinarith
  have hwc : spin c z f ≠ c := spin_ne hz hfc
  refine ⟨g, f, spin c z f, hg1, hG, by rw [h.part]; exact Finset.mem_union_right _ hf, hfc, hwc,
    fun u hu => by rw [hcomm]; exact hfree _ (horb u hu), fun B hB hBg => ?_⟩
  have hfB : ∀ u ∈ B, spin c u f ∈ F := fun u hu => horb u (hBg u hu)
  have hFV : ∀ y ∈ F, y ∈ V := fun y hy => by rw [h.part]; exact Finset.mem_union_right _ hy
  have hcard : (swap V c f (spin c z f) B).card = V.card :=
    card_swap hfc hwc (fun u hu => hFV _ (hfB u hu))
      fun u hu => by rw [hcomm]; exact hfree _ (hfB u hu)
  have hunion : (I ∪ B.image fun u => spin c u (spin c z f)) ∪
      (F \ B.image fun u => spin c u f).image (spin c z) = I ∪ F.image (spin c z) := by
    ext y
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ((h1 | ⟨u, hu, rfl⟩) | ⟨x, ⟨hx, -⟩, rfl⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨_, hfB u hu, (hcomm u).symm⟩
      · exact Or.inr ⟨x, hx, rfl⟩
    · rintro (h1 | ⟨x, hx, rfl⟩)
      · exact Or.inl (Or.inl h1)
      · by_cases hxB : ∃ u ∈ B, spin c u f = x
        · obtain ⟨u, hu, rfl⟩ := hxB
          exact Or.inl (Or.inr ⟨u, hu, hcomm u⟩)
        · exact Or.inr ⟨x, ⟨hx, hxB⟩, rfl⟩
  by_cases hne : (F \ B.image fun u => spin c u f).Nonempty
  · right
    have hstr := h.pull hk hb (f := f) (w := spin c z f) (B := B) hfB
      (fun u hu => by rw [hcomm]; exact hzn _ (hfB u hu)) hne
    refine ⟨_, ?_, _, _, _, _, hstr, hcard.trans hV, rfl, Or.inl
      ⟨hb.mono fun x hx _ => Finset.mem_union_left _ hx, z, hz, hzk, ?_, z', b, hz', ?_⟩⟩
    · refine lex_lt (card_pull_lt hB hfB) ?_
      rw [← hV, ← hcard]
      refine Finset.card_le_card (Finset.sdiff_subset.trans ?_)
      rw [hstr.part]; exact Finset.subset_union_left
    · intro y hy hy'
      obtain ⟨hyF, hyB⟩ := Finset.mem_sdiff.1 hy
      rcases Finset.mem_union.1 hy' with h1 | h1
      · exact hzI y hyF h1
      · obtain ⟨u, hu, e1⟩ := Finset.mem_image.1 h1
        rw [hcomm] at e1
        exact hyB (Finset.mem_image.2 ⟨u, hu, spin_inj hz e1⟩)
    · rw [hunion, hS]
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨z', b, hz', ?_⟩
    rw [hne, Finset.image_empty, Finset.union_empty, hS] at hunion
    rw [← hunion]
    unfold swap
    congr 1
    ext y
    rw [h.part, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd (Finset.mem_sdiff.2 ⟨h1, h2⟩) (by rw [hne]; exact Finset.notMem_empty _)
    · intro h1
      refine ⟨Or.inl h1, fun h2 => ?_⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h2
      exact h.not_both hk h1 (hfB u hu)

theorem pl_spin_left (c : ℂ) (k : ℝ) (e p0 f p u : ℂ) :
    pl c k e p0 (spin c u f) p = spin c u (pl c k e p0 f p) := by simp only [pl, spin]; ring

theorem pl_spin_right (c : ℂ) (k : ℝ) (e p0 f p u : ℂ) :
    pl c k e p0 f (spin e u p) = spin c u (pl c k e p0 f p) := by simp only [pl, spin]; ring

theorem gon_eq {F : Finset ℂ} {c : ℂ} (h1 : 1 ≤ F.card) (h : Inv F.card F c) {f : ℂ} (hf : f ∈ F)
    (hfc : f ≠ c) : F = (roots F.card).image fun u => spin c u f := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
    exact h u ((mem_roots h1).1 hu) f hf
  · rw [card_orb hfc, card_roots h1]

/-- The facts about the inner places that Lemma 5 uses. -/
structure Places (S T F : Finset ℂ) (c g0 : ℂ) (ρ : ℝ) : Prop where
  card : T.card + F.card = S.card
  two : F.card ≤ T.card
  inv : Inv F.card T c
  inn : ∀ y ∈ T, ‖y - c‖ ≤ ρ
  cen : c ∉ T
  mem : g0 ∈ T
  top : ‖g0 - c‖ = ρ

theorem places {q : ℕ} {k ρ : ℝ} (hk : 16 ≤ k) (hρ : 0 < ρ) {S : Finset ℂ} {e p0 : ℂ}
    {p1 : ℕ → ℂ} (hP : Pat q S e p0 p1) {F : Finset ℂ} {c : ℂ} (hg : Gon q F c)
    (hFS : F.card < S.card) (hF : ∀ f ∈ F, ‖f - c‖ = k * ρ) {f : ℂ} (hf : f ∈ F) :
    Places S (T0 S k e p0 p1 F c) F c (pl c k e p0 f p0) ρ ∧
      Comp S k (T0 S k e p0 p1 F c) F c ρ := by
  obtain ⟨h2, hdvd, hinv⟩ := hg
  obtain ⟨hp1, hp1'⟩ := hP.other _ h2 hdvd hFS
  set m := F.card with hm
  have hm1 : 1 ≤ m := by omega
  have hkρ : 0 < k * ρ := by positivity
  have hfn := hF f hf
  have hfc : f ≠ c := fun h => by rw [h, sub_self, norm_zero] at hfn; linarith
  have hpe : ∀ p ∈ S, p ≠ e := fun p hp h => hP.cen (h ▸ hp)
  have hp0 := hpe _ hP.mem
  have hk0 : (k : ℂ) ≠ 0 := by
    have : k ≠ 0 := by linarith
    exact_mod_cast this
  have hFe := gon_eq (F := F) hm1 hinv hf hfc
  have hSm : Inv m S e := by
    intro u hu
    refine hP.inv u ?_
    obtain ⟨d, rfl⟩ := hdvd
    rw [pow_mul, hu, one_pow]
  -- the placement is a similarity
  set z' := (f - c) / (k * (p0 - e)) with hz'def
  have hz' : z' ≠ 0 :=
    div_ne_zero (sub_ne_zero.2 hfc) (mul_ne_zero hk0 (sub_ne_zero.2 hp0))
  have hpl : ∀ p, pl c k e p0 f p = sim z' (c - z' * e) p := fun p => by
    simp only [pl, sim]; ring
  have hplinj : Function.Injective (pl c k e p0 f) := fun a b h => by
    rw [hpl, hpl] at h; exact sim_inj hz' h
  set S' := S.filter fun p => ∀ u : ℂ, u ^ m = 1 → p ≠ spin e u (p1 m) with hS'
  have hT : T0 S k e p0 p1 F c = S'.image (pl c k e p0 f) := by
    ext y
    unfold T0
    rw [Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨f', p⟩, ha, rfl⟩
      obtain ⟨hf', hp⟩ := Finset.mem_product.1 ha
      obtain ⟨hpS, hp'⟩ := Finset.mem_filter.1 hp
      have hf2 : f' ∈ F := hf'
      rw [hFe] at hf2
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hf2
      have hu' := (mem_roots hm1).1 hu
      refine ⟨spin e u p, Finset.mem_filter.2 ⟨hSm u hu' p hpS, fun v hv h => ?_⟩, ?_⟩
      · refine hp' (u⁻¹ * v) (by rw [mul_pow, root_inv hu', hv, one_mul]) ?_
        rw [← spin_mul, ← h, spin_mul, inv_mul_cancel₀ (root_ne_zero hm1 hu'), spin_one]
      · show _ = pl c k e p0 (spin c u f) p
        rw [pl_spin_left, pl_spin_right]
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(f, p), Finset.mem_product.2 ⟨hf, hp⟩, rfl⟩
  have hO1 : ((roots m).image fun u => spin e u (p1 m)) ⊆ S := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
    exact hSm u ((mem_roots hm1).1 hu) _ hp1
  have hS'e : S' = S \ (roots m).image fun u => spin e u (p1 m) := by
    ext p
    rw [hS', Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro h ⟨u, hu, rfl⟩
      exact h u ((mem_roots hm1).1 hu) rfl
    · intro h u hu e1
      exact h ⟨u, (mem_roots hm1).2 hu, e1.symm⟩
  have hO1c : ((roots m).image fun u => spin e u (p1 m)).card = m := by
    rw [card_orb (hpe _ hp1), card_roots hm1]
  have hcS' : S'.card + m = S.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hO1
    rw [hO1c, ← hS'e] at h1
    exact h1
  have hS'inv : Inv m S' e := by
    intro u hu p hp
    obtain ⟨hpS, hp'⟩ := Finset.mem_filter.1 hp
    refine Finset.mem_filter.2 ⟨hSm u hu p hpS, fun v hv h => ?_⟩
    refine hp' (u⁻¹ * v) (by rw [mul_pow, root_inv hu, hv, one_mul]) ?_
    rw [← spin_mul, ← h, spin_mul, inv_mul_cancel₀ (root_ne_zero hm1 hu), spin_one]
  have hp0S' : p0 ∈ S' := Finset.mem_filter.2 ⟨hP.mem, hp1'⟩
  have hnorm : ∀ p, ‖pl c k e p0 f p - c‖ * ‖p0 - e‖ = ρ * ‖p - e‖ := by
    intro p
    have h0 : ‖p0 - e‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hp0)
    have hkpos : 0 < k := by linarith
    simp only [pl, add_sub_cancel_left, norm_mul, norm_div, hfn, Complex.norm_real,
      Real.norm_of_nonneg hkpos.le]
    field_simp
  have hp0n : 0 < ‖p0 - e‖ := norm_pos_iff.2 (sub_ne_zero.2 hp0)
  have hTinv : Inv m (T0 S k e p0 p1 F c) c := by
    rw [hT]
    intro u hu y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
    rw [← pl_spin_right]
    exact Finset.mem_image_of_mem _ (hS'inv u hu p hp)
  have hg0 : pl c k e p0 f p0 ∈ T0 S k e p0 p1 F c := by
    rw [hT]; exact Finset.mem_image_of_mem _ hp0S'
  have hg0n : ‖pl c k e p0 f p0 - c‖ = ρ := mul_right_cancel₀ hp0n.ne' (hnorm p0)
  have hg0c : pl c k e p0 f p0 ≠ c := fun h => by
    rw [h, sub_self, norm_zero] at hg0n; linarith
  refine ⟨⟨by rw [hT, Finset.card_image_of_injective _ hplinj]; exact hcS', ?_, hTinv, ?_, ?_,
    hg0, hg0n⟩, bal_of_orbit h2 (fun u hu => hTinv u hu _ hg0) hg0n, ?_⟩
  · calc m = ((roots m).image fun u => spin c u (pl c k e p0 f p0)).card := by
          rw [card_orb hg0c, card_roots hm1]
      _ ≤ _ := Finset.card_le_card fun y hy => by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
          exact hTinv u ((mem_roots hm1).1 hu) _ hg0
  · intro y hy
    rw [hT] at hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
    have h1 := hnorm p
    have h2 := hP.far p (Finset.mem_filter.1 hp).1
    by_contra hcon
    push Not at hcon
    nlinarith
  · intro hy
    rw [hT] at hy
    obtain ⟨p, hp, h1⟩ := Finset.mem_image.1 hy
    refine hpe p (Finset.mem_filter.1 hp).1 (hplinj (h1.trans ?_))
    simp [pl]
  · set z := (p1 m - e) / (k * (p0 - e)) with hz
    have hz0 : z ≠ 0 := div_ne_zero (sub_ne_zero.2 (hpe _ hp1))
      (mul_ne_zero hk0 (sub_ne_zero.2 hp0))
    have hzf : ∀ u, spin c z (spin c u f) = pl c k e p0 f (spin e u (p1 m)) := by
      intro u; simp only [spin, pl, hz]; ring
    have hFz : F.image (spin c z) =
        ((roots m).image fun u => spin e u (p1 m)).image (pl c k e p0 f) := by
      conv_lhs => rw [hFe]
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun u _ => hzf u
    refine ⟨z, hz0, ?_, ?_, z', c - z' * e, hz', ?_⟩
    · have hkpos : 0 < k := by linarith
      rw [hz, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hkpos.le]
      have := hP.far _ hp1
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      nlinarith
    · intro y hy hy'
      have h1 := Finset.mem_image_of_mem (spin c z) hy
      rw [hFz] at h1
      rw [hT] at hy'
      obtain ⟨p, hp, e1⟩ := Finset.mem_image.1 h1
      obtain ⟨p', hp', e2⟩ := Finset.mem_image.1 hy'
      have : p = p' := hplinj (e1.trans e2.symm)
      subst this
      rw [hS'e] at hp'
      exact (Finset.mem_sdiff.1 hp').2 hp
    · rw [hFz, hT, ← Finset.image_union, hS'e, Finset.sdiff_union_of_subset hO1]
      exact Finset.image_congr fun p _ => hpl p

/-- **Lemma 5, the moves inside the disk (p. 137), with an order (G3).**  The outer robots stay.  A
class of misplaced inner robots moves to a class of free places; while no robot is on an inner place
on the circle, the places are taken on the circle.  Whichever robots of the class are active, no
place is taken twice, the disk stays the same, and fewer inner robots are misplaced. -/
theorem inner_step {q : ℕ} {k : ℝ} (hk : 16 ≤ k) {S : Finset ℂ} {e p0 : ℂ} {p1 : ℕ → ℂ}
    (hP : Pat q S e p0 p1) {V I F : Finset ℂ} {c : ℂ} {ρ : ℝ} (h : Str q k V I F c ρ)
    (hV : V.card = S.card) (hc : c ∉ V) (hg : Gon q F c) (hC : ¬ Comp S k I F c ρ) :
    ClassStep V c fun V' => ∃ m < F.card * (S.card + 1) + (I \ T0 S k e p0 p1 F c).card,
      Con q k S e p0 p1 m V' := by
  obtain ⟨g, hg1, hG⟩ := h.exists_order hk
  have hinv : Inv g V c := fun u hu => (hG u (root_ne_zero hg1 hu)).2 hu
  obtain ⟨f, hf⟩ := h.ne
  have hfc := h.ne_c hk hf
  have hρ := h.rho
  have hdisj : Disjoint I F := Finset.disjoint_left.2 fun y hy => h.not_both hk hy
  have hcIF : I.card + F.card = S.card := by
    rw [← hV, h.part, Finset.card_union_of_disjoint hdisj]
  have hFS : F.card < S.card := by have := h.two; omega
  obtain ⟨hT, hTC⟩ := places hk hρ hP hg hFS h.out hf
  set T := T0 S k e p0 p1 F c with hTdef
  have hm1 : 1 ≤ F.card := by have := hg.1; omega
  have hIV : ∀ y ∈ I, y ∈ V := fun y hy => by rw [h.part]; exact Finset.mem_union_left _ hy
  have hFV : ∀ y ∈ F, y ∈ V := fun y hy => by rw [h.part]; exact Finset.mem_union_right _ hy
  have hcIT : I.card = T.card := by have := hT.card; omega
  -- symmetries of the configuration are symmetries of the outer polygon
  have hgm : ∀ u : ℂ, u ^ g = 1 → u ^ F.card = 1 := by
    intro u hu
    have h1 := h.spin_out hk hg1 hinv hu hf
    rw [gon_eq hm1 hg.2.2 hf hfc] at h1
    obtain ⟨v, hv, e1⟩ := Finset.mem_image.1 h1
    rw [← spin_inj_left hfc e1]
    exact (mem_roots hm1).1 hv
  have hTg : Inv g T c := fun u hu => hT.inv u (hgm u hu)
  have hIg : Inv g I c := by
    intro u hu y hy
    refine h.mem_inn (hinv u hu y (hIV y hy)) ?_
    rw [spin_norm hg1 hu]
    have := h.inn y hy
    intro h1
    nlinarith
  have back : ∀ {X : Finset ℂ}, Inv g X c → ∀ u : ℂ, u ^ g = 1 → ∀ y, spin c u y ∈ X → y ∈ X := by
    intro X hX u hu y hy
    have := hX _ (root_inv hu) _ hy
    rwa [spin_mul, inv_mul_cancel₀ (root_ne_zero hg1 hu), spin_one] at this
  have hne : I ≠ T := fun h1 => hC (h1 ▸ hTC)
  obtain ⟨x, hx⟩ : (I \ T).Nonempty := by
    rw [Finset.sdiff_nonempty]
    exact fun h1 => hne (Finset.eq_of_subset_of_card_le h1 hcIT.ge)
  obtain ⟨hxI, hxT⟩ := Finset.mem_sdiff.1 hx
  -- the free place
  obtain ⟨y, hyT, hyI, hytop⟩ : ∃ y ∈ T, y ∉ I ∧
      ((∃ y0 ∈ I, y0 ∈ T ∧ ‖y0 - c‖ = ρ) ∨ ‖y - c‖ = ρ) := by
    by_cases h1 : ∃ y0 ∈ I, y0 ∈ T ∧ ‖y0 - c‖ = ρ
    · obtain ⟨y, hy⟩ : (T \ I).Nonempty := by
        rw [Finset.sdiff_nonempty]
        exact fun h1 => hne (Finset.eq_of_subset_of_card_le h1 hcIT.le).symm
      exact ⟨y, (Finset.mem_sdiff.1 hy).1, (Finset.mem_sdiff.1 hy).2, Or.inl h1⟩
    · exact ⟨_, hT.mem, fun h2 => h1 ⟨_, h2, hT.mem, hT.top⟩, Or.inr hT.top⟩
  have hxc : x ≠ c := fun h1 => hc (h1 ▸ hIV x hxI)
  have hyc : y ≠ c := fun h1 => hT.cen (h1 ▸ hyT)
  have hyF : ∀ y ∈ T, y ∉ F := fun y hy hy' => by
    have h1 := hT.inn y hy
    rw [h.out y hy'] at h1
    nlinarith
  have hyfree : ∀ u : ℂ, u ^ g = 1 → spin c u y ∉ V := by
    intro u hu h1
    rw [h.part] at h1
    rcases Finset.mem_union.1 h1 with h1 | h1
    · exact hyI (back hIg u hu y h1)
    · exact hyF _ (hTg u hu y hyT) h1
  refine ⟨g, x, y, hg1, hG, hIV x hxI, hxc, hyc, hyfree, fun B hB hBg => ?_⟩
  set X := B.image fun u => spin c u x with hX
  set Y := B.image fun u => spin c u y with hY
  have hXI : X ⊆ I := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
    exact hIg u (hBg u hu) x hxI
  have hXT : ∀ a ∈ X, a ∉ T := by
    intro a ha h1
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
    exact hxT (back hTg u (hBg u hu) x h1)
  have hYT : Y ⊆ T := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
    exact hTg u (hBg u hu) y hyT
  have hYV : ∀ a ∈ Y, a ∉ V := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
    exact hyfree u (hBg u hu)
  have hcard : (swap V c x y B).card = V.card :=
    card_swap hxc hyc (fun u hu => hinv u (hBg u hu) x (hIV x hxI)) fun u hu => hyfree u (hBg u hu)
  have hpart : swap V c x y B = ((I \ X) ∪ Y) ∪ F := by
    show (V \ X) ∪ Y = _
    ext a
    rw [h.part]
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨h1 | h1, h2⟩ | h1)
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inr h1
      · exact Or.inl (Or.inr h1)
    · rintro ((⟨h1, h2⟩ | h1) | h1)
      · exact Or.inl ⟨Or.inl h1, h2⟩
      · exact Or.inr h1
      · exact Or.inl ⟨Or.inr h1, fun h2 => h.not_both hk (hXI h2) h1⟩
  have hI'c : ((I \ X) ∪ Y).card = I.card := by
    have hd : Disjoint (I \ X) Y := Finset.disjoint_left.2 fun a ha ha' =>
      hYV a ha' (hIV a (Finset.mem_sdiff.1 ha).1)
    rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hXI, hX, hY,
      card_orb hxc, card_orb hyc]
    have := Finset.card_le_card hXI
    rw [hX, card_orb hxc] at this
    omega
  have hstr : Str q k (swap V c x y B) ((I \ X) ∪ Y) F c ρ := by
    refine ⟨hpart, hρ, by rw [hI'c]; exact h.two, h.ne, ?_, ?_, h.out, h.sep, Or.inr hg⟩
    · intro a ha
      rcases Finset.mem_union.1 ha with ha | ha
      · exact h.inn a (Finset.mem_sdiff.1 ha).1
      · exact hT.inn a (hYT ha)
    · rcases hytop with ⟨y0, h1, h2, h3⟩ | h1
      · exact ⟨y0, Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨h1, fun h4 => hXT y0 h4 h2⟩), h3⟩
      · obtain ⟨u, hu⟩ := hB
        exact ⟨spin c u y, Finset.mem_union_right _
          (Finset.mem_image_of_mem (fun u => spin c u y) hu), by
            rw [spin_norm hg1 (hBg u hu), h1]⟩
  refine ⟨_, Nat.add_lt_add_left ?_ _, _, _, _, _, hstr, hcard.trans hV, rfl, Or.inr ⟨?_, hg⟩⟩
  · rw [← hTdef]
    obtain ⟨u, hu⟩ := hB
    have hxu : spin c u x ∈ X := Finset.mem_image_of_mem (fun u => spin c u x) hu
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2
      ⟨spin c u x, Finset.mem_sdiff.2 ⟨hXI hxu, hXT _ hxu⟩, ?_⟩)
    · intro a ha
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ha
      rcases Finset.mem_union.1 h1 with h1 | h1
      · exact Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 h1).1, h2⟩
      · exact absurd (hYT h1) h2
    · intro h1
      rcases Finset.mem_union.1 (Finset.mem_sdiff.1 h1).1 with h1 | h1
      · exact (Finset.mem_sdiff.1 h1).2 hxu
      · exact hYV _ h1 (hIV _ (hXI hxu))
  · rw [hpart]
    intro h1
    rcases Finset.mem_union.1 h1 with h1 | h1
    · rcases Finset.mem_union.1 h1 with h1 | h1
      · exact hc (hIV c (Finset.mem_sdiff.1 h1).1)
      · exact hT.cen (hYT h1)
    · exact hc (hFV c h1)

/-! ## 9. The states are invariant, and the two rules -/

theorem mem_image_sim {z b : ℂ} (hz : z ≠ 0) {S : Finset ℂ} {x : ℂ} :
    sim z b x ∈ S.image (sim z b) ↔ x ∈ S := (sim_inj hz).mem_finset_image

theorem red_simInv (q : ℕ) (k : ℝ) (m : ℕ) : SimInv (Red q k m) := by
  rintro z b hz V ⟨I, F, c, ρ, h, h1, h2, h3⟩
  exact ⟨_, _, _, _, h.map hz b, by rw [card_image_sim hz, h1],
    fun h => h2 ((mem_image_sim hz).1 h), fun m hm hi => h3 m hm (hi.of_sim hz)⟩

theorem sccC_simInv (q : ℕ) (k : ℝ) : SimInv (SccC q k) := by
  rintro z b hz V ⟨I, F, c, ρ, h, h1, h2⟩
  exact ⟨_, _, _, _, h.map hz b, h1.sim hz b, fun h => h2 ((mem_image_sim hz).1 h)⟩

theorem start_simInv (q : ℕ) : SimInv (Start q) := by
  rintro z b hz V ⟨c, g, h1, h2, h3, h4, h5⟩
  refine ⟨sim z b c, g, fun h => h1 ((mem_image_sim hz).1 h), h2, h3,
    by rwa [card_image_sim hz], fun u hu => ?_⟩
  rw [← h5 u hu]
  constructor
  · intro h x hx
    have := h _ (Finset.mem_image_of_mem _ hx)
    rw [sim_spin] at this
    exact (mem_image_sim hz).1 this
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [sim_spin]
    exact Finset.mem_image_of_mem _ (h x hx)

theorem simInv_of_inv {A : Finset ℂ → Prop} (h : SimInv A) {z b : ℂ} (hz : z ≠ 0) {V : Finset ℂ}
    (hV : A (V.image (sim z b))) : A V := by
  have := h _ (-(z⁻¹ * b)) (inv_ne_zero hz) _ hV
  rwa [image_sim_inv hz] at this

theorem T0_sim (S : Finset ℂ) (k : ℝ) (e p0 : ℂ) (p1 : ℕ → ℂ) (F : Finset ℂ) (c : ℂ) {z : ℂ}
    (hz : z ≠ 0) (b : ℂ) : T0 S k e p0 p1 (F.image (sim z b)) (sim z b c) =
      (T0 S k e p0 p1 F c).image (sim z b) := by
  have hpl : ∀ f p, pl (sim z b c) k e p0 (sim z b f) p = sim z b (pl c k e p0 f p) := by
    intro f p; simp only [pl, sim]; ring
  unfold T0
  rw [card_image_sim hz]
  ext y
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨_, p, ⟨⟨f, hf, rfl⟩, hp⟩, rfl⟩
    exact ⟨_, ⟨f, p, ⟨hf, hp⟩, rfl⟩, (hpl f p).symm⟩
  · rintro ⟨_, ⟨f, p, ⟨hf, hp⟩, rfl⟩, rfl⟩
    exact ⟨_, p, ⟨⟨f, hf, rfl⟩, hp⟩, hpl f p⟩

theorem Comp.map {S : Finset ℂ} {k : ℝ} {I F : Finset ℂ} {c : ℂ} {ρ : ℝ} (h : Comp S k I F c ρ)
    {z : ℂ} (hz : z ≠ 0) (b : ℂ) :
    Comp S k (I.image (sim z b)) (F.image (sim z b)) (sim z b c) (‖z‖ * ρ) := by
  obtain ⟨h1, w, hw, hwk, hwI, z', b', hz', hS⟩ := h
  refine ⟨h1.sim z b, w, hw, hwk, ?_, z * z', b + z * b', mul_ne_zero hz hz', ?_⟩
  · intro y hy
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hy
    rw [sim_spin]
    exact fun h => hwI f hf ((mem_image_sim hz).1 h)
  · have e : (F.image (sim z b)).image (spin (sim z b c) w) = (F.image (spin c w)).image
        (sim z b) := by
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun f _ => sim_spin z b c w f
    rw [e, ← Finset.image_union, hS, image_sim_sim]

theorem con_simInv (q : ℕ) (k : ℝ) (S : Finset ℂ) (e p0 : ℂ) (p1 : ℕ → ℂ) (m : ℕ) :
    SimInv (Con q k S e p0 p1 m) := by
  rintro z b hz V ⟨I, F, c, ρ, h, h1, h2, h3⟩
  refine ⟨_, _, _, _, h.map hz b, by rw [card_image_sim hz, h1], ?_, ?_⟩
  · rw [T0_sim _ _ _ _ _ _ _ hz, ← Finset.image_sdiff _ _ (sim_inj hz), card_image_sim hz,
      card_image_sim hz, h2]
  · exact h3.imp (fun h => h.map hz b)
      (fun h => ⟨fun h' => h.1 ((mem_image_sim hz).1 h'), h.2.sim hz b⟩)

theorem formed_simInv (S : Finset ℂ) : SimInv (Formed S) := by
  rintro z b hz V ⟨z', b', hz', rfl⟩
  exact ⟨z * z', b + z * b', mul_ne_zero hz hz', image_sim_sim _ _ _ _ _⟩

/-- The states of Lemma 4 with their measure: a stretched configuration counts its outer robots; a
start that is not yet stretched comes before all of them. -/
def St4 (q : ℕ) (k : ℝ) (m : ℕ) (V : Finset ℂ) : Prop :=
  Red q k m V ∨ (m = V.card + 1 ∧ (¬ ∃ m', Red q k m' V) ∧ Start q V)

/-- The exit of Lemma 4: symmetric circular, or one robot outside. -/
def Ex4 (q : ℕ) (k : ℝ) (V : Finset ℂ) : Prop := SccC q k V ∨ Red q k 1 V

theorem Red.eq {q : ℕ} {k : ℝ} (hk : 16 ≤ k) {m : ℕ} {V I F : Finset ℂ} {c : ℂ} {ρ : ℝ}
    (h : Red q k m V) (h' : Str q k V I F c ρ) : m = F.card := by
  obtain ⟨I', F', c', ρ', h1, rfl, -, -⟩ := h
  rw [(h1.unique h' hk le_rfl (by linarith) le_rfl (by linarith)).2.1]

theorem sixteen_le {q : ℕ} (hq : 1 ≤ q) {k : ℝ} (hk : 16 * q ≤ k) : 16 ≤ k := by
  have : (1 : ℝ) ≤ q := by exact_mod_cast hq
  linarith

/-- **Lemma 4, one round:** in every state that is not an exit there is a good move that commutes
with the symmetries. -/
theorem lemma4_good {q : ℕ} (hq : 1 ≤ q) {k : ℝ} (hk : 16 * q ≤ k) {m : ℕ} {V : Finset ℂ}
    (h : St4 q k m V) (hE : ¬ Ex4 q k V) :
    ∃ φ, Commutes V φ ∧ Good (St4 q k) (Ex4 q k) V φ := by
  have hk16 := sixteen_le hq hk
  rcases h with ⟨I, F, c, ρ, h, hm, hc, hs⟩ | ⟨-, hno, c, g, hc, hg, hgq, hgV, hG⟩
  · have hng : ¬ Gon q F c := fun hg => hE (Or.inl ⟨I, F, c, ρ, h, hg, hc⟩)
    have h2 : 2 ≤ F.card := by
      have h1 := Finset.card_pos.2 h.ne
      by_contra h3
      exact hE (Or.inr ⟨I, F, c, ρ, h, by omega, hc, hs⟩)
    refine (reduce_step hk16 h hc hs h2 hng).good (h.fix hk16) ?_
    rintro V' ⟨m', hl, hr⟩ m'' (hm'' | ⟨-, hno, -⟩)
    · exact Or.inr ⟨m', by rw [hm''.eq hk16 h]; exact hl, Or.inl hr⟩
    · exact absurd ⟨m, I, F, c, ρ, h, hm, hc, hs⟩ hno
  · have hinv : Inv g V c := fun u hu => (hG u (root_ne_zero (by omega) hu)).2 hu
    refine (start_step hq hk hc hg hgq hgV hG).good ?_ ?_
    · intro z b _ hV
      have h0 := sum_inv hg hinv
      have h1 : ∑ y ∈ V, (y - sim z b c) = 0 := by
        conv_lhs => rw [← hV]
        rw [Finset.sum_image fun _ _ _ _ h => sim_inj ‹z ≠ 0› h,
          Finset.sum_congr rfl fun x _ => sim_sub z b x c, ← Finset.mul_sum, h0, mul_zero]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h0 h1
      have hV0 : (V.card : ℂ) ≠ 0 := by
        have : V.card ≠ 0 := by omega
        exact_mod_cast this
      exact mul_left_cancel₀ hV0 (by linear_combination h0 - h1)
    · rintro V' ⟨m', hl, hr⟩ m'' (hm'' | ⟨rfl, -, -⟩)
      · exact absurd ⟨_, hm''⟩ hno
      · exact Or.inr ⟨m', by omega, Or.inl hr⟩

/-- **Lemma 5, one round:** until the pattern is formed there is a good move that commutes with the
symmetries. -/
theorem lemma5_good {q : ℕ} {k : ℝ} (hk : 16 ≤ k) {S : Finset ℂ} {e p0 : ℂ} {p1 : ℕ → ℂ}
    (hP : Pat q S e p0 p1) {m : ℕ} {V : Finset ℂ} (h : Con q k S e p0 p1 m V) :
    ∃ φ, Commutes V φ ∧ Good (Con q k S e p0 p1) (Formed S) V φ := by
  obtain ⟨I, F, c, ρ, h, hV, hm, hC⟩ := h
  have huniq : ∀ m', Con q k S e p0 p1 m' V → m' = m := by
    rintro m' ⟨I', F', c', ρ', h', -, hm', -⟩
    obtain ⟨rfl, rfl, rfl, -, -⟩ := h.unique h' hk le_rfl (by linarith) le_rfl (by linarith)
    rw [hm, hm']
  by_cases hC' : Comp S k I F c ρ
  · refine (complete_step (q := q) (e := e) (p0 := p0) (p1 := p1) hk h hV hC'
      (I \ T0 S k e p0 p1 F c).card).good (h.fix hk) ?_
    rintro V' (hf | ⟨m', hl, hr⟩) m'' hm''
    · exact Or.inl hf
    · exact Or.inr ⟨m', by rw [huniq _ hm'', hm]; exact hl, hr⟩
  · obtain ⟨hc, hg⟩ := hC.resolve_left hC'
    refine (inner_step hk hP h hV hc hg hC').good (h.fix hk) ?_
    rintro V' ⟨m', hl, hr⟩ m'' hm''
    exact Or.inr ⟨m', by rw [huniq _ hm'', hm]; exact hl, hr⟩

theorem lemma4_ruleC {q : ℕ} (hq : 1 ≤ q) {k : ℝ} (hk : 16 * q ≤ k) :
    ∃ rule : Finset ℂ → ℂ → ℂ, EquivariantC rule ∧
      ∀ m V, St4 q k m V → ¬ Ex4 q k V → Good (St4 q k) (Ex4 q k) V (rule V) := by
  refine exists_rule (fun m z b hz V h => ?_) (fun z b hz V h => ?_)
    fun m V h hE => lemma4_good hq hk h hE
  · rcases h with h | ⟨h1, h2, h3⟩
    · exact Or.inl (red_simInv q k m z b hz V h)
    · exact Or.inr ⟨by rw [card_image_sim hz]; exact h1,
        fun ⟨m', h⟩ => h2 ⟨m', simInv_of_inv (red_simInv q k m') hz h⟩, start_simInv q z b hz V h3⟩
  · exact h.imp (sccC_simInv q k z b hz V) (red_simInv q k 1 z b hz V)

theorem lemma5_ruleC {q : ℕ} {k : ℝ} (hk : 16 ≤ k) {S : Finset ℂ} {e p0 : ℂ} {p1 : ℕ → ℂ}
    (hP : Pat q S e p0 p1) : ∃ rule : Finset ℂ → ℂ → ℂ, EquivariantC rule ∧
      ∀ m V, Con q k S e p0 p1 m V → ¬ Formed S V →
        Good (Con q k S e p0 p1) (Formed S) V (rule V) :=
  exists_rule (con_simInv q k S e p0 p1) (formed_simInv S) fun _ _ h _ => lemma5_good hk hP h

/-! ## 10. The plane of the library -/

open MobilityMatters.Plane MobilityMatters.Formalization.Symmetricity
open MobilityMatters.Survey.UniformCircleFormation.AsyncCircle (IsSED)

/-- The points of the plane as complex numbers. -/
def toC : P ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

theorem toC_apply (x : P) : toC x = x 0 + x 1 * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply x

theorem toC_dist (x y : P) : ‖toC x - toC y‖ = dist x y := by
  rw [← map_sub, toC.norm_map, dist_eq_norm]

theorem toC_dirSim (r θ : ℝ) (b x : P) :
    toC (dirSim r θ b x) = sim (r * Complex.exp (θ * Complex.I)) (toC b) (toC x) := by
  simp only [toC_apply, dirSim, sim, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;> simp <;> ring

theorem toC_rotAbout (c : P) (θ : ℝ) (x : P) :
    toC (rotAbout c θ x) = spin (toC c) (Complex.exp (θ * Complex.I)) (toC x) := by
  simp only [toC_apply, rotAbout, spin, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  apply Complex.ext <;> simp
  ring

/-- A set of points as a set of complex numbers. -/
def imC (V : Finset P) : Finset ℂ := V.image toC

theorem mem_imC {V : Finset P} {x : P} : toC x ∈ imC V ↔ x ∈ V := toC.injective.mem_finset_image

theorem card_imC (V : Finset P) : (imC V).card = V.card :=
  Finset.card_image_of_injective _ toC.injective

theorem imC_inj {V W : Finset P} (h : imC V = imC W) : V = W :=
  Finset.image_injective toC.injective h

theorem imC_symm (X : Finset ℂ) : imC (X.image toC.symm) = X := by
  unfold imC
  rw [Finset.image_image]
  have : (toC ∘ toC.symm : ℂ → ℂ) = id := by funext x; simp
  rw [this, Finset.image_id]

theorem imC_dirSim (r θ : ℝ) (b : P) (V : Finset P) :
    imC (V.image (dirSim r θ b)) = (imC V).image (sim (r * Complex.exp (θ * Complex.I)) (toC b)) := by
  unfold imC
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun x _ => toC_dirSim r θ b x

/-- A rule of the robots: from the set of the points and the own point to the next point. -/
abbrev Rule := Finset P → P → P

/-- The rule commutes with every direct similarity: it does not depend on the frames of robots with
a common chirality. -/
def Equivariant (rule : Rule) : Prop :=
  ∀ r > 0, ∀ (θ : ℝ) (b : P) (V : Finset P), ∀ y ∈ V,
    rule (V.image (dirSim r θ b)) (dirSim r θ b y) = dirSim r θ b (rule V y)

/-- The set of the points of a configuration. -/
def pts {n : ℕ} (c : Fin n → P) : Finset P := Finset.univ.image c

/-- A fair SSYNC run: in round `t` exactly the robots of `active t` move, by the rule; any set of
robots may be active; every robot is active again and again. -/
structure FairRun (rule : Rule) {n : ℕ} (conf : ℕ → Fin n → P) (active : ℕ → Set (Fin n)) :
    Prop where
  step : ∀ t i, conf (t + 1) i =
    if i ∈ active t then rule (pts (conf t)) (conf t i) else conf t i
  fair : ∀ i t, ∃ t' ≥ t, i ∈ active t'

/-- **`SCC(m)` with stretch `k`** ([Das2015Sequences] Definition 4, p. 136): `m` robots form a
regular `m`-gon of centre `c` and radius `kρ`; the others are in the closed disk `(c, ρ)`, one of
them on its circle; no robot is at the centre.  (The outer circle is then the smallest enclosing
circle: `IsSCC.isSED`.) -/
def IsSCC (m : ℕ) (k : ℝ) (V : Finset P) : Prop :=
  ∃ (c : P) (ρ : ℝ) (I : Finset P) (f : P), 0 < ρ ∧ c ∉ V ∧
    V = I ∪ (Finset.range m).image (fun j : ℕ => rotAbout c (2 * Real.pi * j / m) f) ∧
    dist f c = k * ρ ∧ (∀ x ∈ I, dist x c ≤ ρ) ∧ ∃ x ∈ I, dist x c = ρ

/-- **One robot outside with stretch `k`**: the smallest circle that encloses the other robots has
centre `c` and radius `ρ`, and the robot `f` is at distance `kρ` from `c`; no robot is at `c`. -/
def IsOneOut (k : ℝ) (V : Finset P) : Prop :=
  ∃ (c : P) (ρ : ℝ) (I : Finset P) (f : P), 0 < ρ ∧ c ∉ V ∧ f ∉ I ∧ V = insert f I ∧
    IsSED I c ρ ∧ dist f c = k * ρ

/-- A balanced disk is the smallest enclosing disk. -/
theorem Bal.isSED {I : Finset P} {c : P} {ρ : ℝ} (h : Bal (imC I) (toC c) ρ)
    (hi : ∀ x ∈ I, dist x c ≤ ρ) : IsSED I c ρ := by
  refine ⟨hi, fun c' ρ' h' => ?_⟩
  obtain ⟨h0, h1⟩ := h.le (c' := toC c') (ρ' := ρ') fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [toC_dist]; exact h' x hx
  by_contra hlt
  push Not at hlt
  nlinarith [sq_nonneg ‖toC c - toC c'‖]

theorem roots_eq {m : ℕ} (hm : 1 ≤ m) : roots m = (Finset.range m).image
    fun j : ℕ => Complex.exp ((2 * Real.pi * j / m : ℝ) * Complex.I) := by
  have hz := Complex.isPrimitiveRoot_exp m (by omega)
  have e : ∀ j : ℕ, Complex.exp ((2 * Real.pi * j / m : ℝ) * Complex.I) =
      Complex.exp (2 * Real.pi * Complex.I / m) ^ j := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    rw [mem_roots hm, e, ← pow_mul, mul_comm j m, pow_mul, hz.pow_eq_one, one_pow]
  · rw [card_roots hm, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    simp only [e] at h
    exact hz.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h

theorem imC_polygon {m : ℕ} (hm : 1 ≤ m) (c f : P) :
    imC ((Finset.range m).image fun j : ℕ => rotAbout c (2 * Real.pi * j / m) f) =
      (roots m).image fun u => spin (toC c) u (toC f) := by
  unfold imC
  rw [roots_eq hm, Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun j _ => toC_rotAbout _ _ _

/-- The outer circle of `SCC(m)`, `m ≥ 2`, is the smallest circle that encloses all robots
(Definition 4 (i)). -/
theorem IsSCC.isSED {m : ℕ} (hm : 2 ≤ m) {k : ℝ} (hk : 1 ≤ k) {V : Finset P} (h : IsSCC m k V) :
    ∃ c ρ, 0 < ρ ∧ IsSED V c (k * ρ) := by
  obtain ⟨c, ρ, I, f, hρ, -, hV, hf, hI, -⟩ := h
  have hp := imC_polygon (show 1 ≤ m by omega) c f
  refine ⟨c, ρ, hρ, Bal.isSED (bal_of_orbit hm (t := toC f) ?_ (by rw [toC_dist, hf])) ?_⟩
  · intro u hu
    unfold imC
    rw [hV, Finset.image_union]
    refine Finset.mem_union_right _ ?_
    change _ ∈ imC _
    rw [hp]
    exact Finset.mem_image_of_mem (fun u => spin (toC c) u (toC f)) ((mem_roots (by omega)).2 hu)
  · intro x hx
    rw [hV] at hx
    rcases Finset.mem_union.1 hx with hx | hx
    · have := hI x hx
      nlinarith
    · have h1 : toC x ∈ imC _ := mem_imC.2 hx
      rw [hp] at h1
      obtain ⟨u, hu, e⟩ := Finset.mem_image.1 h1
      rw [← toC_dist, ← e, spin_norm (by omega) ((mem_roots (by omega)).1 hu), toC_dist, hf]

theorem isSCC_of_sccC {q : ℕ} {k : ℝ} (hk : 16 ≤ k) {V : Finset P} (h : SccC q k (imC V)) :
    ∃ m, 2 ≤ m ∧ m ∣ q ∧ IsSCC m k V := by
  obtain ⟨I, F, c, ρ, h, ⟨h2, hd, hinv⟩, hc⟩ := h
  obtain ⟨f, hf⟩ := h.ne
  refine ⟨F.card, h2, hd, toC.symm c, ρ, I.image toC.symm, toC.symm f, h.rho, ?_, ?_, ?_, ?_, ?_⟩
  · intro h1
    exact hc (by simpa using mem_imC.2 h1)
  · apply imC_inj
    conv_rhs => unfold imC
    rw [Finset.image_union]
    change _ = imC _ ∪ imC _
    rw [imC_symm, imC_polygon (by omega), h.part]
    congr 1
    simpa using gon_eq (by omega) hinv hf (h.ne_c hk hf)
  · rw [← toC_dist]; simpa using h.out f hf
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [← toC_dist]; simpa using h.inn y hy
  · obtain ⟨y, hy, e⟩ := h.top
    exact ⟨_, Finset.mem_image_of_mem _ hy, by rw [← toC_dist]; simpa using e⟩

theorem isOneOut_of_red {q : ℕ} {k : ℝ} (hk : 16 ≤ k) {V : Finset P} (h : Red q k 1 (imC V)) :
    IsOneOut k V := by
  obtain ⟨I, F, c, ρ, h, h1, hc, -⟩ := h
  obtain ⟨f, rfl⟩ := Finset.card_eq_one.1 h1
  have hf := Finset.mem_singleton_self f
  have hb : Bal I c ρ := h.kind.resolve_right fun hg => by have := hg.1; omega
  refine ⟨toC.symm c, ρ, I.image toC.symm, toC.symm f, h.rho, ?_, ?_, ?_, ?_, ?_⟩
  · intro h1
    exact hc (by simpa using mem_imC.2 h1)
  · intro h1
    have := mem_imC.2 h1
    rw [imC_symm] at this
    exact h.not_both hk (by simpa using this) hf
  · apply imC_inj
    conv_rhs => unfold imC
    rw [Finset.image_insert]
    change _ = insert _ (imC _)
    rw [imC_symm, h.part, Finset.union_comm, Finset.insert_eq]
    simp
  · refine Bal.isSED (by rw [imC_symm]; simpa using hb) fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [← toC_dist]; simpa using h.inn y hy
  · rw [← toC_dist]; simpa using h.out f hf

theorem toC_centroid (V : Finset P) :
    toC (centroid V) = ((V.card : ℝ)⁻¹ : ℝ) • ∑ x ∈ V, toC x := by
  unfold centroid
  rw [map_smul, map_sum]

/-- `IsRotSym` is invariance under all rotations of order `m` about the centroid. -/
theorem isRotSym_iff {V : Finset P} {m : ℕ} (hm : 1 ≤ m) :
    IsRotSym V m ↔ Inv m (imC V) (toC (centroid V)) := by
  have hz := Complex.isPrimitiveRoot_exp m (by omega)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / m) with hζ
  have e : Complex.exp ((2 * Real.pi / m : ℝ) * Complex.I) = ζ := by
    rw [hζ]; congr 1; push_cast; ring
  have himg : imC (V.image (rotAbout (centroid V) (2 * Real.pi / m))) =
      (imC V).image (spin (toC (centroid V)) ζ) := by
    unfold imC
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun x _ => ?_
    show toC (rotAbout _ _ _) = _
    rw [toC_rotAbout, e]; rfl
  constructor
  · intro h u hu
    have h1 : (imC V).image (spin (toC (centroid V)) ζ) = imC V := by rw [← himg, h]
    obtain ⟨i, -, rfl⟩ := (haveI : NeZero m := ⟨by omega⟩; hz.eq_pow_of_pow_eq_one hu)
    clear hu
    induction i with
    | zero => intro x hx; simpa [spin_one] using hx
    | succ i ih =>
      intro x hx
      rw [pow_succ', ← spin_mul, ← h1]
      exact Finset.mem_image_of_mem _ (ih x hx)
  · intro h
    apply imC_inj
    rw [himg, h.image hm hz.pow_eq_one]

/-- A configuration with symmetricity `1 < ρ(V) < |V|` is a start of Lemma 4. -/
theorem start_of_symQ {V : Finset P} (h1 : 1 < symQ V) (h2 : symQ V < V.card) {q : ℕ}
    (hq : symQ V ∣ q) : Start q (imC V) := by
  have hne : V.Nonempty := Finset.card_pos.1 (by omega)
  have hc : centroid V ∉ V := fun h => by rw [symQ_of_centroid_mem h] at h1; omega
  have hcC : toC (centroid V) ∉ imC V := fun h => hc (mem_imC.1 h)
  have hsym := (isRotSym_iff (by omega)).1 (isRotSym_symQ hne)
  obtain ⟨x, hx⟩ := hne
  have hxc : toC x ≠ toC (centroid V) := fun h => hcC (h ▸ mem_imC.2 hx)
  obtain ⟨g, hg, hG⟩ := exists_order (imC V) (toC (centroid V)) ⟨_, mem_imC.2 hx, hxc⟩
  have hinv : Inv g (imC V) (toC (centroid V)) := fun u hu => (hG u (root_ne_zero hg hu)).2 hu
  have hgV : g ≤ V.card := by
    calc g = ((roots g).image fun u => spin (toC (centroid V)) u (toC x)).card := by
          rw [card_orb hxc, card_roots hg]
      _ ≤ (imC V).card := Finset.card_le_card fun y hy => by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
          exact hinv u ((mem_roots hg).1 hu) _ (mem_imC.2 hx)
      _ = V.card := card_imC V
  have hle : g ≤ symQ V := le_symQ hg hgV hc ((isRotSym_iff hg).2 hinv)
  have hz := Complex.isPrimitiveRoot_exp (symQ V) (by omega)
  have hdvd : symQ V ∣ g := hz.dvd_of_pow_eq_one g
    ((hG _ (root_ne_zero (by omega) hz.pow_eq_one)).1 (hsym _ hz.pow_eq_one))
  have hgs : g = symQ V := le_antisymm hle (Nat.le_of_dvd (by omega) hdvd)
  exact ⟨_, g, hcC, by omega, hgs ▸ hq, by rw [card_imC]; omega, hG⟩

/-- A pattern with symmetricity `ρ(S) ≥ 2` has the data that Lemma 5 uses. -/
theorem exists_pat {S : Finset P} (h1 : 2 ≤ symQ S) :
    ∃ e p0 p1, Pat (symQ S) (imC S) e p0 p1 := by
  have hne : S.Nonempty := Finset.card_pos.1 (by have := symQ_le_card S; omega)
  have hc : centroid S ∉ S := fun h => by rw [symQ_of_centroid_mem h] at h1; omega
  have hinv := (isRotSym_iff (by omega)).1 (isRotSym_symQ hne)
  set e := toC (centroid S)
  have heS : e ∉ imC S := fun h => hc (mem_imC.1 h)
  obtain ⟨p0, hp0, hmax⟩ := Finset.exists_max_image (imC S) (fun p => ‖p - e‖) (hne.image _)
  have hex : ∀ m, 2 ≤ m → m ∣ symQ S → m < (imC S).card →
      ∃ p ∈ imC S, ∀ u : ℂ, u ^ m = 1 → p0 ≠ spin e u p := by
    intro m hm _ hlt
    by_contra hcon
    push Not at hcon
    have hsub : imC S ⊆ (roots m).image fun u => spin e u p0 := by
      intro p hp
      obtain ⟨u, hu, e1⟩ := hcon p hp
      refine Finset.mem_image.2 ⟨u⁻¹, (mem_roots (by omega)).2 (root_inv hu), ?_⟩
      rw [e1, spin_mul, inv_mul_cancel₀ (root_ne_zero (by omega) hu), spin_one]
    have h3 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [card_roots (by omega)] at h3
    omega
  choose! p1 hp1 using hex
  exact ⟨e, p0, p1, by omega, heS, hp0, hmax, hinv, hp1⟩

/-- `SCC(m)` with as many robots as the pattern has points is a state of Lemma 5. -/
theorem con_of_isSCC {S V : Finset P} {k : ℝ} {e p0 : ℂ} {p1 : ℕ → ℂ} {q m : ℕ}
    (hP : Pat q (imC S) e p0 p1) (hk : 16 * q ≤ k) (hV : V.card = S.card) (hm : 2 ≤ m)
    (hmq : m ∣ q) (h : IsSCC m k V) : ∃ N, Con q k (imC S) e p0 p1 N (imC V) := by
  obtain ⟨c, ρ, I, f, hρ, hc, hVe, hf, hI, htop⟩ := h
  have hk16 := sixteen_le hP.pos hk
  have hm1 : 1 ≤ m := by omega
  set F := (roots m).image fun u => spin (toC c) u (toC f) with hF
  have hfn : ‖toC f - toC c‖ = k * ρ := by rw [toC_dist, hf]
  have hfc : toC f ≠ toC c := fun h => by
    rw [h, sub_self, norm_zero] at hfn; nlinarith
  have hFc : F.card = m := by rw [hF, card_orb hfc, card_roots hm1]
  have hpart : imC V = imC I ∪ F := by
    rw [hF, ← imC_polygon hm1, hVe]; exact Finset.image_union _ _
  have hg : Gon q F (toC c) := by
    unfold Gon; rw [hFc]; exact ⟨hm, hmq, inv_orb hm1 _ _⟩
  have hout : ∀ x ∈ F, ‖x - toC c‖ = k * ρ := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    rw [spin_norm hm1 ((mem_roots hm1).1 hu), hfn]
  have hinn : ∀ x ∈ imC I, ‖x - toC c‖ ≤ ρ := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [toC_dist]; exact hI y hy
  have hfF : toC f ∈ F := Finset.mem_image.2 ⟨1, (mem_roots hm1).2 (one_pow m), spin_one _ _⟩
  have hd : Disjoint (imC I) F := Finset.disjoint_left.2 fun x hx hx' => by
    have h1 := hinn x hx
    rw [hout x hx'] at h1
    nlinarith
  have hcard : (imC I).card + F.card = (imC S).card := by
    rw [← Finset.card_union_of_disjoint hd, ← hpart, card_imC, card_imC, hV]
  -- the disk is not empty, so the outer polygon is not the whole configuration
  have hFS : F.card < (imC S).card := by
    obtain ⟨x, hx, -⟩ := htop
    have := Finset.card_pos.2 ⟨_, mem_imC.2 hx⟩
    omega
  have hT := (places hk16 hρ hP hg hFS hout hfF).1
  refine ⟨_, imC I, F, toC c, ρ, ⟨hpart, hρ, ?_, ⟨_, hfF⟩, hinn, ?_, hout, ?_, Or.inr hg⟩,
    by rw [card_imC, card_imC, hV], rfl, Or.inr ⟨fun h => hc (mem_imC.1 h), hg⟩⟩
  · have := hT.card; have := hT.two; omega
  · obtain ⟨x, hx, e1⟩ := htop
    exact ⟨_, mem_imC.2 hx, by rw [toC_dist, e1]⟩
  · have hmq' : ∀ u ∈ roots m, u ^ q = 1 := by
      intro u hu
      obtain ⟨d, rfl⟩ := hmq
      rw [pow_mul, (mem_roots hm1).1 hu, one_pow]
    intro y hy y' hy' hne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hy'
    exact sep_of_roots hP.pos hk hρ hfn (hmq' u hu) (hmq' u' hu') fun h => hne (by rw [h])

theorem directSim_of_formed {S V : Finset P} (h : Formed (imC S) (imC V)) : DirectSim S V := by
  obtain ⟨z, b, hz, e⟩ := h
  refine ⟨‖z‖, norm_pos_iff.2 hz, z.arg, toC.symm b, imC_inj ?_⟩
  rw [imC_dirSim, e, Complex.norm_mul_exp_arg_mul_I]
  simp

/-- A rule on complex numbers as a rule on the plane. -/
def ofC (rule : Finset ℂ → ℂ → ℂ) : Rule := fun V y => toC.symm (rule (imC V) (toC y))

theorem ofC_equivariant {rule : Finset ℂ → ℂ → ℂ} (h : EquivariantC rule) :
    Equivariant (ofC rule) := by
  intro r hr θ b V y hy
  apply toC.injective
  have hz : (r * Complex.exp (θ * Complex.I) : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)
  rw [toC_dirSim]
  unfold ofC
  rw [imC_dirSim, toC_dirSim, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]
  exact h _ _ hz _ _ (mem_imC.2 hy)

/-- Fair runs of the plane reach the exit. -/
theorem FairRun.reaches {St : ℕ → Finset ℂ → Prop} {Ex : Finset ℂ → Prop}
    {rule : Finset ℂ → ℂ → ℂ} (hG : ∀ m V, St m V → ¬ Ex V → Good St Ex V (rule V)) {n : ℕ}
    {conf : ℕ → Fin n → P} {active : ℕ → Set (Fin n)} (h : FairRun (ofC rule) conf active)
    (h0 : Function.Injective (conf 0)) {m : ℕ} (hm : St m (imC (pts (conf 0)))) :
    ∃ t, (∀ s ≤ t, Function.Injective (conf s)) ∧ Ex (imC (pts (conf t))) := by
  have e : ∀ t, imC (pts (conf t)) = Finset.univ.image fun i => toC (conf t i) := fun t => by
    unfold imC pts; rw [Finset.image_image]; rfl
  obtain ⟨t, h1, h2⟩ := run_reaches hG (conf := fun t i => toC (conf t i)) (active := active)
    (fun t i => by
      rw [← e]
      show toC (conf (t + 1) i) = _
      rw [h.step]
      split_ifs
      · exact toC.apply_symm_apply _
      · rfl)
    h.fair (toC.injective.comp h0) (m := m) (by rw [← e]; exact hm)
  exact ⟨t, fun s hs a b hab => h1 s hs (congrArg toC hab), by rw [e]; exact h2⟩

/-! ## 11. Lemmas 4 and 5 -/

/-- **[Das2015Sequences] Lemma 4 (p. 136), the case `q > 1`, with larger stretches (G2).**  For
every `q ≥ 1` and every stretch `k ≥ 16 q` there is one rule, the same for all numbers of robots and
all frames with a common chirality, such that every fair SSYNC run from distinct points with
symmetricity `1 < ρ(γ) < n`, `ρ(γ) ∣ q`, reaches `SCC(m)` with stretch `k` for some `m ≥ 2`, `m ∣ q`,
or a configuration with one robot outside with stretch `k`.  Until then robots never meet.  (With
`q = ρ(γ)` this is the case `q > 1` of the source, with `IsOneOut` in the place of `BCC`.) -/
theorem lemma4 {q : ℕ} (hq : 1 ≤ q) {k : ℝ} (hk : 16 * q ≤ k) :
    ∃ rule : Rule, Equivariant rule ∧ ∀ {n : ℕ} (conf : ℕ → Fin n → P) (active : ℕ → Set (Fin n)),
      FairRun rule conf active → Function.Injective (conf 0) →
      1 < symQ (pts (conf 0)) → symQ (pts (conf 0)) < n → symQ (pts (conf 0)) ∣ q →
      ∃ t, (∀ s ≤ t, Function.Injective (conf s)) ∧
        ((∃ m, 2 ≤ m ∧ m ∣ q ∧ IsSCC m k (pts (conf t))) ∨ IsOneOut k (pts (conf t))) := by
  obtain ⟨rule, hE, hG⟩ := lemma4_ruleC hq hk
  refine ⟨ofC rule, ofC_equivariant hE, fun {n} conf active hrun h0 h1 h2 h3 => ?_⟩
  have hk16 := sixteen_le hq hk
  have hcard : (pts (conf 0)).card = n := by
    unfold pts; rw [Finset.card_image_of_injective _ h0, Finset.card_univ, Fintype.card_fin]
  have hst : ∃ m, St4 q k m (imC (pts (conf 0))) := by
    by_cases hr : ∃ m', Red q k m' (imC (pts (conf 0)))
    · exact ⟨hr.choose, Or.inl hr.choose_spec⟩
    · exact ⟨_, Or.inr ⟨rfl, hr, start_of_symQ h1 (by rw [hcard]; exact h2) h3⟩⟩
  obtain ⟨m, hm⟩ := hst
  obtain ⟨t, h4, h5⟩ := hrun.reaches hG h0 hm
  exact ⟨t, h4, h5.imp (isSCC_of_sccC hk16) (isOneOut_of_red hk16)⟩

/-- **[Das2015Sequences] Lemma 5 (p. 137), with an order of the moves (G3).**  For every pattern `S`
with symmetricity `ρ(S) ≥ 2`, the regular polygon with `ρ(S) = |S|` included, and every stretch
`k ≥ 16 ρ(S)` there is one rule such that every fair SSYNC run of `|S|` robots from distinct points
in `SCC(m)` with stretch `k`, `m ≥ 2`, `m ∣ ρ(S)`, forms `S`.  Until then robots never meet. -/
theorem lemma5 {S : Finset P} (hS : 2 ≤ symQ S) {k : ℝ} (hk : 16 * symQ S ≤ k) :
    ∃ rule : Rule, Equivariant rule ∧ ∀ (conf : ℕ → Fin S.card → P)
      (active : ℕ → Set (Fin S.card)), FairRun rule conf active → Function.Injective (conf 0) →
      ∀ m, 2 ≤ m → m ∣ symQ S → IsSCC m k (pts (conf 0)) →
      ∃ t, (∀ s ≤ t, Function.Injective (conf s)) ∧ DirectSim S (pts (conf t)) := by
  obtain ⟨e, p0, p1, hP⟩ := exists_pat hS
  obtain ⟨rule, hE, hG⟩ := lemma5_ruleC (sixteen_le (by omega) hk) hP
  refine ⟨ofC rule, ofC_equivariant hE, fun conf active hrun h0 m hm hmq hscc => ?_⟩
  have hcard : (pts (conf 0)).card = S.card := by
    unfold pts; rw [Finset.card_image_of_injective _ h0, Finset.card_univ, Fintype.card_fin]
  obtain ⟨N, hN⟩ := con_of_isSCC hP hk hcard hm hmq hscc
  obtain ⟨t, h4, h5⟩ := hrun.reaches hG h0 hN
  exact ⟨t, h4, directSim_of_formed h5⟩

end

end MobilityMatters.Survey.PatternSequences.Das2015.SymmetricCircles
