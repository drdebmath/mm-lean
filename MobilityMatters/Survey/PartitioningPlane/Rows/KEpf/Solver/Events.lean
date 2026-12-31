module

public import MobilityMatters.Survey.PartitioningPlane.Rows.KEpf.Shared
public import MobilityMatters.Survey.PartitioningPlane.Rows.KEpf.Solver.Rule
public import MobilityMatters.Assemble.Plane.EventCycles
public import Mathlib.Order.WellFounded

@[expose] public section

/-!
# Runs of a rule, normal forms of the fixed points, and the program (hub task #7084)

* `ARun`: runs in which the stop point of a robot is fixed at its Look, which may be stale when the
  robot moves; a robot moves only along the segment to its stop point, and stops at its
  destination or at least `δ` away from the point where it looked.
* `Works.converge`: a rule with an invariant and a measure that no move raises and that every Look
  of a named robot lowers reaches the goal in every fair run, and stays there.
* `repr`: a normal form of the fixed points that depends only on their class under the coordinate
  changes of the one-axis agreement; `stab`: such a form has no symmetry but the reflection.
* `prog g`: the program for the group size `g`.  It reads the fixed points, the set of occupied
  points and its own point, in the frame of the Look.  No memory, no colours, no multiplicities.

| content | Lean name | status |
|---|---|---|
| a rule with an invariant and a measure converges | `Works.converge` | PROVED |
| the frames of the one-axis agreement are the coordinate changes `IsSim` | `isSim_toLocal` | PROVED |
| normal forms exist and have at most one symmetry | `repr_spec`, `stab` | PROVED |
| the program obeys one rule in every frame | `PR.sim`, `PR_iff` | PROVED |
| the program | `prog` | DEFINED |
-/

namespace MobilityMatters.Survey.PartitioningPlane.RowsKEpf.Solver

open Classical
open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.Symmetry (northMirror)
open MobilityMatters.Survey.PartitioningPlane.Models

noncomputable section

/-! ## Runs of a rule, with the stop point fixed at the Look -/

/-- Robot `i`, which waits, looks: if the rule `R` gives it a destination, its stop point is on
the way there, at the end or at least `δ` away; otherwise nothing changes. -/
def LookAt {n : ℕ} (R : Finset P → P → P → Prop) (δ : ℝ) (p t p' t' : Fin n → P) (i : Fin n) :
    Prop :=
  p i = t i ∧ p' = p ∧
    ((∃ z w, R (Finset.univ.image p) (p i) z ∧ w ∈ segment ℝ (p i) z ∧
        (w = z ∨ δ ≤ dist (p i) w) ∧ t' = Function.update t i w) ∨
      ((∀ z, ¬ R (Finset.univ.image p) (p i) z) ∧ t' = t))

/-- A run of a rule: the positions and the stop points at every time. -/
structure ARun (n : ℕ) (R : Finset P → P → P → Prop) (δ : ℝ) where
  pos : ℕ → Fin n → P
  tgt : ℕ → Fin n → P
  step : ∀ t, (pos (t + 1) = pos t ∧ tgt (t + 1) = tgt t) ∨
    (∃ k q, q ∈ segment ℝ (pos t k) (tgt t k) ∧ pos (t + 1) = Function.update (pos t) k q ∧
      tgt (t + 1) = tgt t) ∨
    ∃ i, LookAt R δ (pos t) (tgt t) (pos (t + 1)) (tgt (t + 1)) i
  fair : ∀ i T, ∃ t ≥ T, LookAt R δ (pos t) (tgt t) (pos (t + 1)) (tgt (t + 1)) i

/-- An invariant with a measure that proves a rule correct. -/
structure Works {n : ℕ} {α : Type*} [Preorder α] (R : Finset P → P → P → Prop) (δ : ℝ)
    (Good : (Fin n → P) → Prop) (Inv : (Fin n → P) → (Fin n → P) → α → Prop) : Prop where
  move : ∀ {p t m}, Inv p t m → ∀ {k q}, q ∈ segment ℝ (p k) (t k) →
    ∃ m' ≤ m, Inv (Function.update p k q) t m'
  look : ∀ {p t m}, Inv p t m → ∀ {i z w}, p i = t i → R (Finset.univ.image p) (p i) z →
    w ∈ segment ℝ (p i) z → (w = z ∨ δ ≤ dist (p i) w) →
    ∃ m' < m, Inv p (Function.update t i w) m'
  final : ∀ {p t m}, Inv p t m → (∀ i z, ¬ R (Finset.univ.image p) (p i) z) → Good p

/-- **A run whose rule has an invariant with a measure ends in the goal and stays there.** -/
theorem Works.converge {n : ℕ} {α : Type*} [Preorder α] [WellFoundedLT α]
    {R : Finset P → P → P → Prop} {δ : ℝ} {Good : (Fin n → P) → Prop}
    {Inv : (Fin n → P) → (Fin n → P) → α → Prop} (hW : Works R δ Good Inv) (r : ARun n R δ)
    {m : α} (h0 : Inv (r.pos 0) (r.tgt 0) m) :
    ∃ T, (∀ t ≥ T, r.pos t = r.pos T) ∧ Good (r.pos T) := by
  have hone : ∀ t m, Inv (r.pos t) (r.tgt t) m → ∃ m' ≤ m, Inv (r.pos (t + 1)) (r.tgt (t + 1)) m' ∧
      (r.tgt (t + 1) = r.tgt t ∨ m' < m) := by
    intro t m h
    rcases r.step t with ⟨h1, h2⟩ | ⟨k, q, hq, h1, h2⟩ | ⟨i, hi, h1, h2⟩
    · exact ⟨m, le_rfl, by rw [h1, h2]; exact h, Or.inl h2⟩
    · obtain ⟨m', hm, h'⟩ := hW.move h hq
      exact ⟨m', hm, by rw [h1, h2]; exact h', Or.inl h2⟩
    · rcases h2 with ⟨z, w, hR, hw, hwz, h2⟩ | ⟨-, h2⟩
      · obtain ⟨m', hm, h'⟩ := hW.look h hi hR hw hwz
        exact ⟨m', hm.le, by rw [h1, h2]; exact h', Or.inr hm⟩
      · exact ⟨m, le_rfl, by rw [h1, h2]; exact h, Or.inl h2⟩
  have hmono : ∀ s T m, Inv (r.pos T) (r.tgt T) m →
      ∃ m' ≤ m, Inv (r.pos (T + s)) (r.tgt (T + s)) m' := by
    intro s
    induction s with
    | zero => intro T m h; exact ⟨m, le_rfl, h⟩
    | succ s ih =>
      intro T m h
      obtain ⟨m', h1, h2⟩ := ih T m h
      obtain ⟨m'', h3, h4, -⟩ := hone _ _ h2
      exact ⟨m'', h3.trans h1, h4⟩
  suffices H : ∀ m T, Inv (r.pos T) (r.tgt T) m →
      ∃ T, (∀ t ≥ T, r.pos t = r.pos T) ∧ Good (r.pos T) from H m 0 h0
  intro m
  induction m using WellFoundedLT.induction with
  | ind m ih =>
  intro T hT
  by_cases hA : ∃ t ≥ T, ∃ i z w, r.pos t i = r.tgt t i ∧ R (Finset.univ.image (r.pos t)) (r.pos t i) z ∧
      w ∈ segment ℝ (r.pos t i) z ∧ (w = z ∨ δ ≤ dist (r.pos t i) w) ∧
      r.pos (t + 1) = r.pos t ∧ r.tgt (t + 1) = Function.update (r.tgt t) i w
  · obtain ⟨t, ht, i, z, w, h1, h2, h3, h4, h5, h6⟩ := hA
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
    obtain ⟨m', hm', h7⟩ := hmono s T m hT
    obtain ⟨m'', hm'', h8⟩ := hW.look h7 h1 h2 h3 h4
    exact ih m'' (hm''.trans_le hm') (T + s + 1) (by rw [h5, h6]; exact h8)
  · -- no robot is named any more
    have hq : ∀ t ≥ T, ∀ i, LookAt R δ (r.pos t) (r.tgt t) (r.pos (t + 1)) (r.tgt (t + 1)) i →
        (∀ z, ¬ R (Finset.univ.image (r.pos t)) (r.pos t i) z) ∧ r.tgt (t + 1) = r.tgt t := by
      rintro t ht i ⟨h1, h2, h3⟩
      rcases h3 with ⟨z, w, h3, h4, h5, h6⟩ | h3
      · exact absurd ⟨t, ht, i, z, w, h1, h3, h4, h5, h2, h6⟩ hA
      · exact h3
    have htg : ∀ s, r.tgt (T + s) = r.tgt T := by
      intro s
      induction s with
      | zero => rfl
      | succ s ihs =>
        rw [← ihs]
        rcases r.step (T + s) with ⟨-, h2⟩ | ⟨k, q, -, -, h2⟩ | ⟨i, hi⟩
        · exact h2
        · exact h2
        · exact (hq _ (Nat.le_add_right _ _) i hi).2
    have htg' : ∀ t ≥ T, r.tgt t = r.tgt T := fun t ht => by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht; exact htg s
    choose τ hτ hL using fun i => r.fair i T
    have hstay : ∀ i s, r.pos (τ i + s) i = r.tgt T i := by
      intro i s
      induction s with
      | zero => rw [Nat.add_zero, (hL i).1, htg' _ (hτ i)]
      | succ s ihs =>
        rcases r.step (τ i + s) with ⟨h1, -⟩ | ⟨k, q, hq', h1, -⟩ | ⟨l, -, h1, -⟩
        · show r.pos (τ i + s + 1) i = _; rw [h1]; exact ihs
        · show r.pos (τ i + s + 1) i = _
          rw [h1]
          by_cases hik : i = k
          · subst hik
            rw [Function.update_self]
            rw [ihs, htg' (τ i + s) (by have := hτ i; omega)] at hq'
            exact seg_self hq'
          · rw [Function.update_of_ne hik]; exact ihs
        · show r.pos (τ i + s + 1) i = _; rw [h1]; exact ihs
    have hfin : ∀ t ≥ T + Finset.univ.sup τ, r.pos t = r.tgt T := fun t ht => by
      funext i
      have h1 : τ i ≤ Finset.univ.sup τ := Finset.le_sup (Finset.mem_univ i)
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show τ i ≤ t by omega)
      exact hstay i s
    refine ⟨T + Finset.univ.sup τ, fun t ht => (hfin t ht).trans (hfin _ le_rfl).symm, ?_⟩
    obtain ⟨m', -, h1⟩ := hmono (Finset.univ.sup τ) T m hT
    refine hW.final h1 fun i z hR => ?_
    obtain ⟨t, ht, hLt⟩ := r.fair i (T + Finset.univ.sup τ)
    refine (hq t (by omega) i hLt).1 z ?_
    rw [hfin t ht]; rwa [hfin _ le_rfl] at hR

/-! ## The coordinate changes of the one-axis agreement -/

/-- A coordinate change that keeps the direction and orientation of the vertical axis. -/
def IsSim (f : P → P) (s : ℝ) : Prop :=
  0 < s ∧ ∃ e a b : ℝ, (e = 1 ∨ e = -1) ∧
    ∀ p, f p 0 = e * s * p 0 + a ∧ f p 1 = s * p 1 + b

theorem IsSim.comp {f h : P → P} {s r : ℝ} (hf : IsSim f s) (hh : IsSim h r) :
    IsSim (f ∘ h) (s * r) := by
  obtain ⟨hs, e, a, b, he, h1⟩ := hf
  obtain ⟨hr, e', a', b', he', h2⟩ := hh
  refine ⟨mul_pos hs hr, e * e', e * s * a' + a, s * b' + b, ?_, fun p => ?_⟩
  · rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> norm_num
  · simp only [Function.comp, (h1 _).1, (h1 _).2, (h2 p).1, (h2 p).2]
    constructor <;> ring

theorem IsSim.exists_inv {f : P → P} {s : ℝ} (hf : IsSim f s) :
    ∃ h, IsSim h s⁻¹ ∧ (∀ p, h (f p) = p) ∧ ∀ p, f (h p) = p := by
  obtain ⟨hs, e, a, b, he, h1⟩ := hf
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs.ne'
  refine ⟨fun p => !₂[e * s⁻¹ * (p 0 - a), s⁻¹ * (p 1 - b)],
    ⟨inv_pos.2 hs, e, -(e * s⁻¹ * a), -(s⁻¹ * b), he, fun p => ?_⟩, fun p => ?_, fun p => ?_⟩
  · constructor
    · simp only [Matrix.cons_val_zero]; ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  · refine pt_ext ?_ ?_
    · simp only [Matrix.cons_val_zero, (h1 p).1]
      linear_combination (e * e * p 0) * hss + p 0 * hee
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, (h1 p).2]
      linear_combination p 1 * hss
  · refine pt_ext ?_ ?_
    · rw [(h1 _).1]; simp only [Matrix.cons_val_zero]
      linear_combination (e * e * (p 0 - a)) * hss + (p 0 - a) * hee
    · rw [(h1 _).2]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination (p 1 - b) * hss

theorem IsSim.inj {f : P → P} {s : ℝ} (hf : IsSim f s) : Function.Injective f := by
  obtain ⟨h, -, h1, -⟩ := hf.exists_inv
  exact fun p q e => by rw [← h1 p, e, h1]

theorem IsSim.dist {f : P → P} {s : ℝ} (hf : IsSim f s) (p q : P) :
    dist (f p) (f q) = s * dist p q := by
  obtain ⟨hs, e, a, b, he, h1⟩ := hf
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  have key : ∀ X : ℝ, s * Real.sqrt X = Real.sqrt (s ^ 2 * X) := fun X => by
    rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  rw [key]
  congr 1
  simp only [Real.dist_eq, sq_abs, (h1 _).1, (h1 _).2]
  linear_combination (s ^ 2 * (p 0 - q 0) ^ 2) * hee

theorem IsSim.seg {f : P → P} {s : ℝ} (hf : IsSim f s) {x y z : P} (h : z ∈ segment ℝ x y) :
    f z ∈ segment ℝ (f x) (f y) := by
  obtain ⟨hs, e, a, b, he, h1⟩ := hf
  obtain ⟨t, h0, h2, h3, h4⟩ := mem_seg.1 h
  refine mem_seg.2 ⟨t, h0, h2, ?_, ?_⟩
  · simp only [(h1 _).1, h3]; ring
  · simp only [(h1 _).2, h4]; ring

theorem isSim_id : IsSim (id : P → P) 1 :=
  ⟨one_pos, 1, 0, 0, Or.inl rfl, fun p => ⟨by simp, by simp⟩⟩

/-- The frames of the one-axis agreement are such changes. -/
theorem isSim_toLocal {fr : Frame} (h : fr.similarity ∈ Common.Plane.oneAxisFrames) :
    IsSim fr.toLocal fr.scale := by
  obtain ⟨h01, h11⟩ := mem_oneAxisFrames_similarity.1 h
  have e00 := congrFun (congrFun fr.orthogonal 0) 0
  have e01 := congrFun (congrFun fr.orthogonal 0) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply,
    Fin.isValue, ite_true, zero_ne_one, ite_false, h01, h11] at e00 e01
  have h10 : fr.R 1 0 = 0 := by linarith
  rw [h10] at e00
  have he : fr.R 0 0 = 1 ∨ fr.R 0 0 = -1 := by
    have : (fr.R 0 0 - 1) * (fr.R 0 0 + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  refine ⟨fr.scale_pos, fr.R 0 0, -(fr.R 0 0 * fr.scale * fr.origin 0),
    -(fr.scale * fr.origin 1), he, fun p => ⟨?_, ?_⟩⟩
  · simp only [Frame.toLocal, Matrix.mulVec, dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h01]
    ring
  · simp only [Frame.toLocal, Matrix.mulVec, dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h10, h11]
    ring

/-! ## Normal forms of the fixed points -/

/-- A normal form: one point; or symmetric about the axis `x = 0`, with no point at distance less
than `2` from it except on it; or symmetric about no vertical line, all points at `x ≥ 2`. -/
def Nice (N : Finset P) : Prop :=
  N.card = 1 ∨ (2 ≤ N.card ∧ N.image mu = N ∧ ∀ f ∈ N, f 0 = 0 ∨ 2 ≤ |f 0|) ∨
    (2 ≤ N.card ∧ (∀ c, N.image (northMirror c) ≠ N) ∧ ∀ f ∈ N, 2 ≤ f 0)

/-- `N` is `F` in other coordinates. -/
def Orb (F N : Finset P) : Prop := ∃ f s, IsSim f s ∧ F.image f = N

/-- The normal form of `F`: a choice that depends on the class of `F` only. -/
def repr (F : Finset P) : Finset P := Classical.epsilon fun N => Nice N ∧ Orb F N

theorem image_image' (F : Finset P) (f h : P → P) : (F.image f).image h = F.image (h ∘ f) :=
  Finset.image_image

theorem repr_sim {f : P → P} {s : ℝ} (hf : IsSim f s) (F : Finset P) :
    repr (F.image f) = repr F := by
  unfold repr
  congr 1
  funext N
  refine propext (and_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨h, r, hh, e⟩
    exact ⟨h ∘ f, _, hh.comp hf, by rw [← e, image_image']⟩
  · rintro ⟨h, r, hh, e⟩
    obtain ⟨f', hf', h1, -⟩ := hf.exists_inv
    refine ⟨h ∘ f', _, hh.comp hf', ?_⟩
    rw [image_image', ← e]
    refine Finset.image_congr fun p _ => ?_
    simp [Function.comp, h1]

theorem exists_nice {F : Finset P} (hF : F.Nonempty) : ∃ N, Nice N ∧ Orb F N := by
  have hpos := Finset.card_pos.2 hF
  rcases Nat.lt_or_ge 1 F.card with h1 | h1
  swap
  · exact ⟨F, Or.inl (by omega), id, 1, isSim_id, Finset.image_id⟩
  by_cases hs : ∃ c, F.image (northMirror c) = F
  · obtain ⟨c, hc⟩ := hs
    have : ∃ K : ℝ, 0 < K ∧ ∀ x ∈ F, x 0 ≠ c → 2 ≤ K * |x 0 - c| := by
      rcases (F.filter fun x => x 0 ≠ c).eq_empty_or_nonempty with h2 | h2
      · refine ⟨1, one_pos, fun x hx hxc => ?_⟩
        have : x ∈ F.filter fun x => x 0 ≠ c := Finset.mem_filter.2 ⟨hx, hxc⟩
        rw [h2] at this; simp at this
      · obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image _ (fun x : P => |x 0 - c|) h2
        have hd : 0 < |u 0 - c| := abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hu).2)
        refine ⟨2 / |u 0 - c|, by positivity, fun x hx hxc => ?_⟩
        have := hmin x (Finset.mem_filter.2 ⟨hx, hxc⟩)
        rw [div_mul_eq_mul_div, le_div_iff₀ hd]; linarith
    obtain ⟨K, hK, h2⟩ := this
    let f : P → P := fun p => !₂[K * (p 0 - c), K * p 1]
    have hf : IsSim f K := ⟨hK, 1, -(K * c), 0, Or.inl rfl, fun p => by
      constructor
      · show K * (p 0 - c) = _; ring
      · show K * p 1 = _; ring⟩
    refine ⟨F.image f, Or.inr (Or.inl ⟨?_, ?_, ?_⟩), f, K, hf, rfl⟩
    · rw [Finset.card_image_of_injective _ hf.inj]; exact h1
    · conv_rhs => rw [← hc]
      rw [image_image', image_image']
      refine Finset.image_congr fun p _ => ?_
      refine pt_ext ?_ ?_
      · show mu (f p) 0 = K * (northMirror c p 0 - c)
        rw [mu_zero]; show -(K * (p 0 - c)) = K * (2 * c - p 0 - c); ring
      · show mu (f p) 1 = K * northMirror c p 1
        rw [mu_one]; rfl
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      show K * (p 0 - c) = 0 ∨ 2 ≤ |K * (p 0 - c)|
      by_cases h3 : p 0 = c
      · left; rw [h3, sub_self, mul_zero]
      · right; rw [abs_mul, abs_of_pos hK]; exact h2 p hp h3
  · push Not at hs
    obtain ⟨u, -, hmin⟩ := F.exists_min_image (fun x : P => x 0) hF
    let f : P → P := fun p => !₂[p 0 + (2 - u 0), p 1]
    have hf : IsSim f 1 := ⟨one_pos, 1, 2 - u 0, 0, Or.inl rfl, fun p => by
      constructor
      · show p 0 + (2 - u 0) = _; ring
      · show p 1 = _; ring⟩
    refine ⟨F.image f, Or.inr (Or.inr ⟨?_, fun c e => ?_, ?_⟩), f, 1, hf, rfl⟩
    · rw [Finset.card_image_of_injective _ hf.inj]; exact h1
    · refine hs (c - (2 - u 0)) (Finset.image_injective hf.inj ?_)
      show (F.image _).image f = F.image f
      rw [← e, image_image', image_image']
      refine Finset.image_congr fun p _ => ?_
      refine pt_ext ?_ ?_
      · show 2 * (c - (2 - u 0)) - p 0 + (2 - u 0) = 2 * c - (p 0 + (2 - u 0)); ring
      · rfl
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      show 2 ≤ p 0 + (2 - u 0)
      linarith [hmin p hp]

theorem repr_spec {F : Finset P} (hF : F.Nonempty) : Nice (repr F) ∧ Orb F (repr F) :=
  Classical.epsilon_spec (p := fun N => Nice N ∧ Orb F N) (exists_nice hF)

/-- **A normal form with two points has at most one symmetry**, the reflection in the axis. -/
theorem stab {N : Finset P} (hN : Nice N) (h2 : 2 ≤ N.card) {f : P → P} {s : ℝ}
    (hf : IsSim f s) (he : N.image f = N) : f = id ∨ (f = mu ∧ N.image mu = N) := by
  have hsum : ∀ h : P → ℝ, ∑ p ∈ N, h (f p) = ∑ p ∈ N, h p := fun h => by
    conv_rhs => rw [← he]
    rw [Finset.sum_image fun p _ q _ e => hf.inj e]
  have hd : ∑ p ∈ N, ∑ q ∈ N, dist (f p) (f q) = ∑ p ∈ N, ∑ q ∈ N, dist p q := by
    rw [← hsum fun p => ∑ q ∈ N, dist p q]
    exact Finset.sum_congr rfl fun p _ => hsum fun q => dist (f p) q
  have hs1 : s = 1 := by
    simp only [hf.dist, ← Finset.mul_sum] at hd
    have hpos : 0 < ∑ p ∈ N, ∑ q ∈ N, dist p q := by
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (show 1 < N.card by omega)
      refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg) ⟨p, hp, ?_⟩
      exact Finset.sum_pos' (fun _ _ => dist_nonneg) ⟨q, hq, dist_pos.2 hpq⟩
    have : (s - 1) * ∑ p ∈ N, ∑ q ∈ N, dist p q = 0 := by rw [sub_mul, hd]; ring
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hpos.ne'
  subst hs1
  obtain ⟨-, e, a, b, hee, h1⟩ := id hf
  have hcard : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have hb : b = 0 := by
    have := hsum fun p => p 1
    simp only [(h1 _).2, one_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at this
    have h3 : (N.card : ℝ) * b = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h hcard.ne'
    · exact h
  have hx := hsum fun p => p 0
  simp only [(h1 _).1, mul_one, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum] at hx
  rcases hee with rfl | rfl
  · left
    have h3 : (N.card : ℝ) * a = 0 := by linarith
    have ha : a = 0 := (mul_eq_zero.1 h3).resolve_left hcard.ne'
    funext p
    exact pt_ext (by rw [(h1 p).1, ha]; simp) (by rw [(h1 p).2, hb]; simp)
  · right
    have hfm : f = northMirror (a / 2) := by
      funext p
      refine pt_ext ?_ ?_
      · rw [(h1 p).1]; show _ = 2 * (a / 2) - p 0; ring
      · rw [(h1 p).2, hb]; show _ = p 1; ring
    rcases hN with h | ⟨-, h3, -⟩ | ⟨-, h3, -⟩
    · omega
    · have h4 : ∑ p ∈ N, p 0 = 0 := by
        have : ∑ p ∈ N, mu p 0 = ∑ p ∈ N, p 0 := by
          conv_rhs => rw [← h3]
          rw [Finset.sum_image fun p _ q _ e => mu_inj e]
        simp only [mu_zero, Finset.sum_neg_distrib] at this; linarith
      rw [h4] at hx
      have ha : a = 0 := by
        have h5 : (N.card : ℝ) * a = 0 := by linarith
        exact (mul_eq_zero.1 h5).resolve_left hcard.ne'
      exact ⟨by rw [hfm, ha, zero_div], h3⟩
    · exact absurd (hfm ▸ he) (h3 _)

/-! ## The program -/

/-- `T` enumerates the points of `N` on the axis and right of it, the latter deepest first. -/
def FixFor (N : Finset P) (T : Fix) : Prop :=
  (∀ i, T.ax i 0 = 0) ∧ (∀ i < T.a, ∀ j < T.a, T.ax i = T.ax j → i = j) ∧
    (∀ i < T.m, ∀ j < T.m, T.tg i = T.tg j → i = j) ∧
    (∀ i j, i ≤ j → j < T.m → T.tg j 0 ≤ T.tg i 0) ∧
    (Finset.range T.a).image T.ax = N.filter (fun p => p 0 = 0) ∧
    (Finset.range T.m).image T.tg = N.filter fun p => 0 < p 0

theorem exists_enum : ∀ (c : ℕ) (W : Finset P), W.card = c → ∃ tg : ℕ → P,
    (∀ i < c, ∀ j < c, tg i = tg j → i = j) ∧ (∀ i j, i ≤ j → j < c → tg j 0 ≤ tg i 0) ∧
      (Finset.range c).image tg = W := by
  intro c
  induction c with
  | zero => intro W h; exact ⟨fun _ => 0, by simp, by simp, by simp [Finset.card_eq_zero.1 h]⟩
  | succ c ih =>
    intro W h
    obtain ⟨x, hx, hmin⟩ := W.exists_min_image (fun p : P => p 0) (Finset.card_pos.1 (by omega))
    obtain ⟨tg, h1, h2, h3⟩ := ih (W.erase x) (by rw [Finset.card_erase_of_mem hx, h]; rfl)
    have hmem : ∀ i < c, tg i ∈ W.erase x := fun i hi =>
      h3 ▸ Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)
    refine ⟨fun i => if i = c then x else tg i, fun i hi j hj e => ?_, fun i j hij hj => ?_, ?_⟩
    · dsimp only at e
      split_ifs at e with h4 h5 h5
      · omega
      · exact absurd e.symm (Finset.ne_of_mem_erase (hmem j (by omega)))
      · exact absurd e (Finset.ne_of_mem_erase (hmem i (by omega)))
      · exact h1 i (by omega) j (by omega) e
    · dsimp only
      split_ifs with h4 h5 h5
      · exact le_rfl
      · exact hmin _ (Finset.mem_of_mem_erase (hmem i (by omega)))
      · omega
      · exact h2 i j hij (by omega)
    · rw [Finset.range_add_one, Finset.image_insert, ite_eq_left rfl,
        Finset.image_congr (g := tg) fun i hi => ?_, h3, Finset.insert_erase hx]
      exact ite_eq_right (Finset.mem_range.1 (Finset.mem_coe.1 hi)).ne

theorem exists_fix (N : Finset P) : ∃ T, FixFor N T := by
  obtain ⟨m, hm⟩ : ∃ m, (N.filter fun p => 0 < p 0).card = m := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, (N.filter fun p => p 0 = 0).card = a := ⟨_, rfl⟩
  obtain ⟨tg, h1, h2, h3⟩ := exists_enum m _ hm
  obtain ⟨ax, h4, h5, h6⟩ := exists_enum a _ ha
  have hax : ∀ i < a, ax i 0 = 0 := fun i hi => by
    have : ax i ∈ N.filter fun p => p 0 = 0 :=
      h6 ▸ Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)
    exact (Finset.mem_filter.1 this).2
  have hax' : ∀ i < a, (if i < a then ax i else 0) = ax i := fun i hi => ite_eq_left hi
  refine ⟨⟨m, a, tg, fun i => if i < a then ax i else 0⟩, ?_, ?_, h1, h2, ?_, h3⟩
  · intro i
    by_cases h : i < a
    · simp only [h, ite_true]; exact hax i h
    · simp only [h, ite_false]; rfl
  · intro i hi j hj e
    dsimp only at hi hj e
    rw [hax' i hi, hax' j hj] at e; exact h4 i hi j hj e
  · refine Eq.trans (Finset.image_congr fun i hi => ?_) h6
    exact hax' i (Finset.mem_range.1 (Finset.mem_coe.1 hi))

/-- The enumeration that the program uses. -/
def fixOf (N : Finset P) : Fix := Classical.choose (exists_fix N)

theorem fixOf_spec (N : Finset P) : FixFor N (fixOf N) := Classical.choose_spec (exists_fix N)

/-- **The rule in normal coordinates.** -/
def NRule (g : ℕ) (N S : Finset P) (x z : P) : Prop :=
  if N.card = 1 then x ∉ N ∧ z ∈ N
  else if N.image mu = N then SymRule (fixOf N) g S x z
  else SideRule (fixOf N).tg (fixOf N).m g 1 S x z

theorem NRule.stab {g : ℕ} {N : Finset P} (hN : Nice N) (hne : N.Nonempty) {f : P → P} {s : ℝ}
    (hf : IsSim f s) (he : N.image f = N) {S : Finset P} {x z : P} (h : NRule g N S x z) :
    NRule g N (S.image f) (f x) (f z) := by
  by_cases h1 : N.card = 1
  · unfold NRule at *
    rw [ite_eq_left h1] at h ⊢
    refine ⟨fun h' => h.1 ?_, he ▸ Finset.mem_image_of_mem _ h.2⟩
    rw [← he] at h'
    obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h'
    rwa [← hf.inj e]
  · have := Finset.card_pos.2 hne
    rcases Solver.stab hN (by omega) hf he with rfl | ⟨rfl, h2⟩
    · rw [Finset.image_id]; exact h
    · unfold NRule at *
      rw [ite_eq_right h1, ite_eq_left h2] at h ⊢
      exact h.mu (fixOf_spec N).1

/-- The rule of the program: in coordinates in which the fixed points are in normal form. -/
def PR (g : ℕ) (F S : Finset P) (x z : P) : Prop :=
  ∃ f s, IsSim f s ∧ F.image f = repr F ∧ NRule g (repr F) (S.image f) (f x) (f z)

theorem PR.sim {g : ℕ} {F S : Finset P} {x z : P} {h : P → P} {r : ℝ} (hh : IsSim h r) :
    PR g (F.image h) (S.image h) (h x) (h z) ↔ PR g F S x z := by
  unfold PR
  rw [repr_sim hh]
  constructor
  · rintro ⟨f, s, hf, h1, h2⟩
    refine ⟨f ∘ h, _, hf.comp hh, by rw [← image_image']; exact h1, ?_⟩
    rw [← image_image']; exact h2
  · rintro ⟨f, s, hf, h1, h2⟩
    obtain ⟨h', hh', e1, -⟩ := hh.exists_inv
    have e2 : ∀ W : Finset P, (W.image h).image (f ∘ h') = W.image f := fun W => by
      rw [image_image']; exact Finset.image_congr fun p _ => by simp [Function.comp, e1]
    refine ⟨f ∘ h', _, hf.comp hh', by rw [e2]; exact h1, ?_⟩
    rw [e2]; simp only [Function.comp, e1]; exact h2

/-- In fixed normal coordinates the rule of the program is the rule `NRule`. -/
theorem PR_iff {g : ℕ} {F S : Finset P} (hF : F.Nonempty) {x z : P} {f : P → P} {s : ℝ}
    (hf : IsSim f s) (he : F.image f = repr F) :
    PR g F S x z ↔ NRule g (repr F) (S.image f) (f x) (f z) := by
  refine ⟨?_, fun h => ⟨f, s, hf, he, h⟩⟩
  rintro ⟨h, r, hh, h1, h2⟩
  obtain ⟨h', hh', e1, -⟩ := hh.exists_inv
  have hne : (repr F).Nonempty := he ▸ hF.image f
  have e2 : (repr F).image (f ∘ h') = repr F := by
    conv_lhs => rw [← h1]
    rw [image_image', ← he]
    exact Finset.image_congr fun p _ => by simp [Function.comp, e1]
  have := h2.stab (repr_spec hF).1 hne (hf.comp hh') e2
  have e3 : (S.image h).image (f ∘ h') = S.image f := by
    rw [image_image']; exact Finset.image_congr fun p _ => by simp [Function.comp, e1]
  rw [e3] at this
  simp only [Function.comp, e1] at this
  exact this

/-- **The program for the group size `g`**: it reads the fixed points, the set of occupied points
and its own point, and has no memory and no colours. -/
def prog (g : ℕ) : PlaneUniformProgram axes_k_epf where
  c := 0
  init := ()
  initLight := ()
  compute := fun F v =>
    ((), (), if h : ∃ z, PR g F.toFinset (show View .none from v).seen (show View .none from v).own z
      then Classical.choose h else (show View .none from v).own)

end

end MobilityMatters.Survey.PartitioningPlane.RowsKEpf.Solver
