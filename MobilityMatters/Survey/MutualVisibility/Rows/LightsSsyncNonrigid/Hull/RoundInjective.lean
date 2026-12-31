module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2015Optimal.Program
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.ViewSide
public import MobilityMatters.Survey.MutualVisibility.Shared.Inner2

@[expose] public section


/-!
# hullProg (hub task #1844, piece of #1923): no collision after one round

Status: PROVED (CONDITIONAL: `MoverInsideStmt`, `TargetSafeStmt`) for `round_injective`
(hub task #1928; new program, no paper attribution, no row credit).

Proof: a robot stays, makes an outward move (R2) or moves towards a target (R3).  Two staying
robots are distinct by the invariant; R3 against a staying robot or another R3 move is
`TargetSafeStmt`.  An R2 mover `i` with normal `n` gains `⟪c' i - c i, n⟫ > 0`, while every robot
(`ViewSide.view_side`) and every R3 point (a target is in an open segment of two robots) has
`⟪· - c i, n⟫ ≤ 0`.  Two R2 movers: if both are strictly inside each other's line,
`MoverInsideStmt` separates them; if one is on the other's line, the other's segment lies on that
line, the two unit normals are parallel (plane, `inner_sq_one_of_perp`), and equal endpoints force
equal points (`r2r2_aux`).

| source | Lean name | status |
|---|---|---|
| no collision after one round (new program, #1844) | `round_injective` | PROVED (CONDITIONAL: `MoverInsideStmt`, `TargetSafeStmt`) |
| two unit normals of one nonzero vector in the plane are parallel | `inner_sq_one_of_perp` | PROVED |
| two outward moves, one robot on the other's line, do not meet | `r2r2_aux` | PROVED |
| a robot's move is a stay, an R2 move or an R3 move | `move_kind` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.RoundInjective

open MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program

/-- **An outward (R2) move stays strictly inside every other supporting line**: if every robot is
in the closed half-plane `⟪x - c j, m⟫ ≤ 0` of a supporting line through the robot `c j`, the
mover `c i` is strictly inside it, and `c j` is off the mover's line (`⟪c j - c i, n⟫ ≠ 0`), then
every point `c i + θ (outDest - c i)`, `0 < θ ≤ 1`, of the move is strictly inside it. -/
def MoverInsideStmt : Prop :=
  ∀ (k : ℕ) (c : Config k), Function.Injective c → ∀ (l : Fin k → Fin 2) (i j : Fin k)
    (a b n m : P), Bdry (c i) (pts (gview c l i)) a b n →
    (∀ x, inner ℝ (c x - c j) m ≤ 0) → inner ℝ (c i - c j) m < 0 →
    inner ℝ (c j - c i) n ≠ 0 → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
    inner ℝ (c i + θ • (outDest (c i) a b n (pts (gview c l i)) - c i) - c j) m < 0

/-- **An interior (R3) move lands on no robot and on no other interior move**: from a
configuration with the invariant, a point `c i + θ (f - c i)`, `0 < θ ≤ 1`, of a move towards a
target `f` is no other robot's point, and (both robots not extreme in their views) no point of
another robot's move towards its target. -/
def TargetSafeStmt : Prop :=
  ∀ (k : ℕ) (c : Config k) (l : Fin k → Fin 2), Inv c l → ∀ (i : Fin k) (f : P) (θ : ℝ),
    Target (c i) (gview c l i) f → 0 < θ → θ ≤ 1 →
    (∀ j, j ≠ i → c i + θ • (f - c i) ≠ c j) ∧
    (¬ IsExt (c i) (pts (gview c l i)) → ∀ (j : Fin k) (f' : P) (θ' : ℝ), j ≠ i →
      ¬ IsExt (c j) (pts (gview c l j)) → Target (c j) (gview c l j) f' → 0 < θ' → θ' ≤ 1 →
      c i + θ • (f - c i) ≠ c j + θ' • (f' - c j))

/-- **No collision after one round.** -/
def RoundInjStmt : Prop :=
  ∀ (k : ℕ) (c c' : Config k) (l l' : Fin k → Fin 2), RoundRel c l c' l' → Inv c l →
    Function.Injective c'

/-- Inner product in coordinates; the proof is the shared `Shared.Inner2.inner_coord2`. -/
theorem inner_coord (x y : P) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.Inner2.inner_coord2 x y

/-- **Two unit vectors orthogonal to one nonzero vector of the plane are parallel.** -/
theorem inner_sq_one_of_perp {n n' v : P} (hn : ‖n‖ = 1) (hn' : ‖n'‖ = 1) (hv : v ≠ 0)
    (h1 : inner ℝ v n = 0) (h2 : inner ℝ v n' = 0) : inner ℝ n n' ^ 2 = 1 := by
  have hn2 : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hn2' : inner ℝ n' n' = 1 := by rw [real_inner_self_eq_norm_sq, hn']; norm_num
  rw [inner_coord] at h1 h2 hn2 hn2' ⊢
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    fin_cases i <;> simp [h.1, h.2]
  have hc0 : (n 0 * n' 1 - n 1 * n' 0) * v 0 = 0 := by linear_combination n' 1 * h1 - n 1 * h2
  have hc1 : (n 0 * n' 1 - n 1 * n' 0) * v 1 = 0 := by linear_combination -n' 0 * h1 + n 0 * h2
  have hcross : n 0 * n' 1 - n 1 * n' 0 = 0 := by
    rcases hv' with h | h
    · exact (mul_eq_zero.1 hc0).resolve_right h
    · exact (mul_eq_zero.1 hc1).resolve_right h
  linear_combination (n' 0 ^ 2 + n' 1 ^ 2) * hn2 + hn2' - (n 0 * n' 1 - n 1 * n' 0) * hcross

/-- A point of an open segment between two points of a closed half-plane is in it. -/
theorem seg_half {p n u v z : P} (hu : inner ℝ (u - p) n ≤ 0) (hv : inner ℝ (v - p) n ≤ 0)
    (hz : z ∈ openSegment ℝ u v) : inner ℝ (z - p) n ≤ 0 := by
  obtain ⟨s, t, hs, ht, hst, hz'⟩ := hz
  have e : s • (u - p) + t • (v - p) = s • u + t • v - (s + t) • p := by module
  rw [hst, one_smul, hz'] at e
  rw [← e, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith [mul_le_mul_of_nonneg_left hu hs.le, mul_le_mul_of_nonneg_left hv ht.le]

/-- A point of a view is a robot's point. -/
theorem pts_robot {k : ℕ} {c : Config k} {l : Fin k → Fin 2} {i : Fin k} {x : P}
    (hx : x ∈ pts (gview c l i)) : ∃ r, c r = x := by
  unfold pts gview at hx
  rw [Finset.image_image, Finset.mem_image] at hx
  obtain ⟨r, -, hr⟩ := hx
  exact ⟨r, hr⟩

/-- The point of an outward move. -/
theorem r2_eq (p a b n : P) (V : Finset P) (θ : ℝ) :
    p + θ • (outDest p a b n V - p) = p + (θ * stepLen p a b n V) • n := by
  unfold outDest
  rw [add_sub_cancel_left, smul_smul]

/-- A positive step along a unit normal leaves the closed half-plane. -/
theorem r2_ne {p z n : P} {α : ℝ} (hn : ‖n‖ = 1) (hα : 0 < α) (hz : inner ℝ (z - p) n ≤ 0) :
    p + α • n ≠ z := by
  intro h
  rw [← h, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn] at hz
  nlinarith

/-- **An outward move lands on no point of the closed half-plane of its line.** -/
theorem r2_vs {p a b n z : P} {V : Finset P} {θ : ℝ} (hB : Bdry p V a b n) (hθ : 0 < θ)
    (hz : inner ℝ (z - p) n ≤ 0) : p + θ • (outDest p a b n V - p) ≠ z := by
  rw [r2_eq]
  exact r2_ne hB.2.2.2.2.1 (mul_pos hθ (stepLen_pos hB)) hz

/-- **A point of an R3 move is in every closed half-plane holding all robots.** -/
theorem r3_half {k : ℕ} {c : Config k} {l : Fin k → Fin 2} {p n : P}
    (hall : ∀ s, inner ℝ (c s - p) n ≤ 0) {j : Fin k} {f : P} {θ : ℝ}
    (hTf : Target (c j) (gview c l j) f) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    inner ℝ (c j + θ • (f - c j) - p) n ≤ 0 := by
  obtain ⟨u, v, hC, rfl, -⟩ := hTf
  obtain ⟨hu, hv, -, hseg, -⟩ := hC
  obtain ⟨r, hr⟩ := pts_robot (c := c) (l := l) (i := j) (x := u)
    (by exact Finset.mem_image_of_mem Prod.fst hu)
  obtain ⟨s, hs⟩ := pts_robot (c := c) (l := l) (i := j) (x := v)
    (by exact Finset.mem_image_of_mem Prod.fst hv)
  have hf := seg_half (u := u) (v := v) (by rw [← hr]; exact hall r) (by rw [← hs]; exact hall s)
    hseg
  rw [show c j + θ • (foot (c j) u v - c j) - p =
      (1 - θ) • (c j - p) + θ • (foot (c j) u v - p) by module, inner_add_left,
    real_inner_smul_left, real_inner_smul_left]
  have h0 := hall j
  nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hθ1), mul_le_mul_of_nonneg_left hf hθ.le]

/-- **Two outward moves meet only at one point** when the first robot `q` is on the line of the
second `p` (`⟪q - p, n⟫ = 0`): `q`'s segment `ab` then lies on that line, so the unit normals are
parallel. -/
theorem r2r2_aux {p q a b n n' : P} {α β : ℝ} (hn : ‖n‖ = 1) (hn' : ‖n'‖ = 1) (hα : 0 < α)
    (hβ : 0 < β) (ha : inner ℝ (a - p) n ≤ 0) (hb : inner ℝ (b - p) n ≤ 0) (hab : a ≠ b)
    (hq : q ∈ openSegment ℝ a b) (hperp : inner ℝ (b - a) n' = 0)
    (hx : inner ℝ (q - p) n = 0) (heq : p + α • n = q + β • n') : p = q := by
  obtain ⟨s, t, hs, ht, hst, hq'⟩ := hq
  have e : s • (a - p) + t • (b - p) = s • a + t • b - (s + t) • p := by module
  rw [hst, one_smul, hq'] at e
  have hx' := hx
  rw [← e, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hx'
  have ha0 : inner ℝ (a - p) n = 0 := by nlinarith [mul_le_mul_of_nonneg_left hb ht.le]
  have hb0 : inner ℝ (b - p) n = 0 := by nlinarith [mul_le_mul_of_nonneg_left ha hs.le]
  have hv : inner ℝ (b - a) n = 0 := by
    rw [show b - a = (b - p) - (a - p) by abel, inner_sub_left, ha0, hb0, sub_zero]
  have hsq := inner_sq_one_of_perp hn hn' (sub_ne_zero.2 (Ne.symm hab)) hv hperp
  have hqp : q - p = α • n - β • n' := by
    rw [show q = p + α • n - β • n' by rw [heq, add_sub_cancel_right]]
    abel
  rw [hqp, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hn, real_inner_comm n n'] at hx
  have hdpos : 0 < inner ℝ n n' := by nlinarith
  have hd1 : inner ℝ n n' = 1 := by
    have h3 : (inner ℝ n n' - 1) * (inner ℝ n n' + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · linarith
  have hαβ : α = β := by rw [hd1] at hx; linarith
  have hnn : n = n' := by
    have h4 : ‖n - n'‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hn, hn', hd1]; norm_num
    exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h4))
  have h5 : q - p = 0 := by rw [hqp, hnn, hαβ, sub_self]
  exact (sub_eq_zero.1 h5).symm

/-- **A robot's move in one round** is a stay, an outward move (R2) or a move towards a target
(R3). -/
theorem move_kind {k : ℕ} {c c' : Config k} {l l' : Fin k → Fin 2} (hR : RoundRel c l c' l')
    (i : Fin k) :
    c' i = c i ∨
    (∃ (a b n : P) (θ : ℝ), Bdry (c i) (pts (gview c l i)) a b n ∧ 0 < θ ∧ θ ≤ 1 ∧
      c' i = c i + θ • (outDest (c i) a b n (pts (gview c l i)) - c i)) ∨
    (∃ (f : P) (θ : ℝ), ¬ IsExt (c i) (pts (gview c l i)) ∧ Target (c i) (gview c l i) f ∧ 0 < θ ∧
      θ ≤ 1 ∧ c' i = c i + θ • (f - c i)) := by
  rcases hR i with h | ⟨D, θ, hA, hθ, hθ1, he, -⟩
  · exact Or.inl h.1
  · rcases hA with h | ⟨-, a, b, n, hB, h⟩ | ⟨hE, -, hTD, -⟩ | ⟨-, -, -, h⟩
    · have hD : D = c i := (Prod.ext_iff.1 h.2).2
      left
      rw [he, hD, sub_self, smul_zero, add_zero]
    · have hD : D = outDest (c i) a b n (pts (gview c l i)) := (Prod.ext_iff.1 h).2
      exact Or.inr (Or.inl ⟨a, b, n, θ, hB, hθ, hθ1, by rw [he, hD]⟩)
    · exact Or.inr (Or.inr ⟨D, θ, hE, hTD, hθ, hθ1, he⟩)
    · have hD : D = c i := (Prod.ext_iff.1 h).2
      left
      rw [he, hD, sub_self, smul_zero, add_zero]

/-- **No collision after one round** (`RoundInjStmt`), conditional on `MoverInsideStmt` (`hK`) and
`TargetSafeStmt` (`hT`): if `c'` follows `c` by one round (`RoundRel c l c' l'`) and `c` satisfies
the invariant `Inv c l` (in particular `c` is injective), then `c'` is injective. By `move_kind`
each robot stays, makes an outward (R2) move or moves towards a target (R3); the proof splits on
the nine pairs of kinds. Stay/stay uses injectivity of `c`; R2 against anything uses `r2_vs` with
the supporting half-plane (`r3_half` for an R3 point); R3 pairs use `hT`; two R2 moves use `hK`,
or `r2r2_aux` when one robot lies on the other's line. -/
theorem round_injective (hK : MoverInsideStmt) (hT : TargetSafeStmt) : RoundInjStmt := by
  intro k c c' l l' hR hI i j hij
  by_contra hne
  have hc := hI.1
  have hne' : c i ≠ c j := fun h => hne (hc h)
  have hall : ∀ r a b n, Bdry (c r) (pts (gview c l r)) a b n →
      ∀ s, inner ℝ (c s - c r) n ≤ 0 :=
    fun r a b n hB => (ViewSide.view_side k c hc l r n).1 hB.2.2.2.2.2.2
  have hpts : ∀ r a b n, Bdry (c r) (pts (gview c l r)) a b n → ∀ s x,
      x ∈ pts (gview c l s) → inner ℝ (x - c r) n ≤ 0 := by
    intro r a b n hB s x hx
    obtain ⟨t, ht⟩ := pts_robot hx
    rw [← ht]
    exact hall r a b n hB t
  rcases move_kind hR i with hi | ⟨a, b, n, θ, hB, hθ, hθ1, hi⟩ | ⟨f, θ, hE, hTf, hθ, hθ1, hi⟩ <;>
  rcases move_kind hR j with hj | ⟨a', b', n', θ', hB', hθ', hθ1', hj⟩ |
    ⟨f', θ', hE', hTf', hθ', hθ1', hj⟩ <;>
  rw [hi, hj] at hij
  · exact hne' hij
  · exact r2_vs hB' hθ' (hall j a' b' n' hB' i) hij.symm
  · exact (hT k c l hI j f' θ' hTf' hθ' hθ1').1 i hne hij.symm
  · exact r2_vs hB hθ (hall i a b n hB j) hij
  · have hx := hall i a b n hB j
    have hy := hall j a' b' n' hB' i
    have hij2 := hij
    rw [r2_eq, r2_eq] at hij2
    have hα := mul_pos hθ (stepLen_pos hB)
    have hβ := mul_pos hθ' (stepLen_pos hB')
    rcases hx.lt_or_eq with hx | hx
    · rcases hy.lt_or_eq with hy | hy
      · have h1 := hK k c hc l i j a b n n' hB (hall j a' b' n' hB') hy hx.ne θ hθ hθ1
        rw [hij, r2_eq, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          hB'.2.2.2.2.1] at h1
        nlinarith
      · exact hne' (r2r2_aux hB'.2.2.2.2.1 hB.2.2.2.2.1 hβ hα (hpts j a' b' n' hB' i a hB.1)
          (hpts j a' b' n' hB' i b hB.2.1) hB.2.2.1 hB.2.2.2.1 hB.2.2.2.2.2.1 hy
          hij2.symm).symm
    · exact hne' (r2r2_aux hB.2.2.2.2.1 hB'.2.2.2.2.1 hα hβ (hpts i a b n hB j a' hB'.1)
        (hpts i a b n hB j b' hB'.2.1) hB'.2.2.1 hB'.2.2.2.1 hB'.2.2.2.2.2.1 hx hij2)
  · exact r2_vs hB hθ (r3_half (hall i a b n hB) hTf' hθ' hθ1') hij
  · exact (hT k c l hI i f θ hTf hθ hθ1).1 j (Ne.symm hne) hij
  · exact r2_vs hB' hθ' (r3_half (hall j a' b' n' hB') hTf hθ hθ1) hij.symm
  · exact (hT k c l hI i f θ hTf hθ hθ1).2 hE j f' θ' (Ne.symm hne) hE' hTf' hθ' hθ1' hij

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.RoundInjective
