module

public import MobilityMatters.Plane.Robots

@[expose] public section

/-!
# Go to COG in full ASYNC: the abstract runs, the hull and the potential

Hub task 136 (18 Nov 2026), part 1 of 2 (the rows are in `GravitationalAsync.lean`).  Source:
[Cohen2005Gravitational] (R. Cohen, D. Peleg, *Convergence properties of the gravitational
algorithm in asynchronous robot systems*, SIAM J. Comput. 34(6), 2005), §1.2 (pp. 1518-1519,
the model and Algorithm Go to COG) and §2 (pp. 1519-1523, Lemmas 2.1-2.8, Theorem 2.9), read in
the plane (`d = 2`).

**The abstract run** (`CogRun N δ`).  The event runs of the model `model_async` are read through
two quantities per robot, as in the paper (p. 1519): its location `x t i` (`r̄ᵢ[t]`) and its
destination `γ t i` (`γ̄ᵢ[t]`, "the final point of the movement made by `i` following the last
Look performed by `i` before or at time `t`").  At every step either one robot whose location is
its destination looks (`looker t = some i`): the locations stay, the robot's new destination lies
on the segment from its location to the centre of gravity `cog (x t)` of the locations it saw, and
it is that centre or at least `δ` away ("sudden stops", minimal move `S = δ`, p. 1518); or nobody
looks: the destinations stay and every robot advances along the segment to its destination.
Fairness (`Fair`): every robot looks infinitely often and then reaches its destination.
`GravitationalAsync.toCogRun` maps every event run of Go to COG in `model_async` to such a run
(`δ = 1`).  Several robots may advance in one step: the abstract runs contain more than the event
runs, so the results below are not weaker than the paper's.

**The measures** (p. 1520), per coordinate `ν` of the plane: `top`, `bot` and the width
`width = h⁽ᵛ⁾` of the hull of the locations and destinations, `phi = φ⁽ᵛ⁾ = φ₁ + φ₂`,
`psi = ψ⁽ᵛ⁾ = φ / (2N) + h`, and `Psi = Ψ = ψ⁽⁰⁾ + ψ⁽¹⁾` (the proof of Theorem 2.9, p. 1523).

| source | Lean name | status |
|---|---|---|
| p. 1519, Algorithm Go to COG, centre of gravity | `cog` | DEFINITION |
| §1.2 + §2, the sudden-stop ASYNC model, read on locations and destinations | `CogRun`, `CogRun.Fair` | DEFINITION |
| Lemma 2.1 (p. 1519), any convex set containing the locations and destinations keeps them | `CogRun.mem_of_convex` | PROVED |
| Corollary 2.2 (p. 1520), `H[t₁] ⊆ H[t₀]` | `CogRun.hull_mono`, `CogRun.slab_of_le`, `CogRun.top_antitone`, `CogRun.bot_monotone` | PROVED |
| p. 1520, `h`, `φ₁`, `φ₂`, `φ`, `ψ`; p. 1523, `Ψ` | `width`, `phi`, `psi`, `Psi` | DEFINITION |
| Lemma 2.3 (p. 1520), `φ` never increases (a *Look* keeps it, moves do not increase it) | `CogRun.phi_look`, `CogRun.phi_move`, `CogRun.phi_succ_le` | PROVED |
| Lemma 2.4 (p. 1521), `ψ` never increases | `CogRun.psi_antitone` | PROVED |
| Lemma 2.5 (p. 1521), lower half `h ≤ ψ` | `CogRun.width_le_psi` | PROVED |
| Lemmas 2.6-2.8 (pp. 1521-1523), `Ψ` decreases by a constant factor or a constant | `CogRun.Psi_round` (`Theorems/CentreOfGravity/Round.lean`) | PROVED |
| Theorem 2.9 (p. 1523), convergence | `CogRun.converges` (`Theorems/CentreOfGravity/Converges.lean`) | PROVED from `Psi_round` |
-/

namespace MobilityMatters.Survey.Convergence.Gravitational

open MobilityMatters.Plane

noncomputable section

/-- The **centre of gravity** of a configuration, `c̄ = (1/N) Σ r̄ⱼ` (p. 1519). -/
def cog {N : ℕ} (x : Config N) : P := (N : ℝ)⁻¹ • ∑ i, x i

/-- An **abstract run of Go to COG** with `N` robots and the minimal move `δ`
([Cohen2005Gravitational] §1.2, the sudden-stop ASYNC model, read on locations and
destinations). -/
structure CogRun (N : ℕ) (δ : ℝ) where
  /-- the locations of the robots -/
  x : ℕ → Config N
  /-- the destinations of the robots -/
  γ : ℕ → Config N
  /-- the robot that looks at each time, if any -/
  looker : ℕ → Option (Fin N)
  /-- at the start every robot waits at its location -/
  init : ∀ i, γ 0 i = x 0 i
  /-- a *Look* moves nobody -/
  look_x : ∀ t i, looker t = some i → x (t + 1) = x t
  /-- a robot looks only when it is at its destination -/
  look_idle : ∀ t i, looker t = some i → γ t i = x t i
  /-- a *Look* changes only the destination of the robot that looks -/
  look_other : ∀ t i j, looker t = some i → j ≠ i → γ (t + 1) j = γ t j
  /-- the new destination lies on the way to the centre of gravity of the snapshot -/
  look_seg : ∀ t i, looker t = some i → γ (t + 1) i ∈ segment ℝ (x t i) (cog (x t))
  /-- sudden stops: the robot reaches the centre of gravity or moves at least `δ` -/
  look_far : ∀ t i, looker t = some i →
    γ (t + 1) i = cog (x t) ∨ δ ≤ dist (x t i) (γ (t + 1) i)
  /-- without a *Look* the destinations stay -/
  move_γ : ∀ t, looker t = none → γ (t + 1) = γ t
  /-- without a *Look* every robot advances along the segment to its destination -/
  move_seg : ∀ t, looker t = none → ∀ i, x (t + 1) i ∈ segment ℝ (x t i) (γ t i)

namespace CogRun

variable {N : ℕ} {δ : ℝ}

/-- **Fairness**: after every time, every robot looks and later reaches its destination. -/
def Fair (r : CogRun N δ) : Prop :=
  ∀ i T, ∃ a ≥ T, r.looker a = some i ∧ ∃ b > a, r.x b i = r.γ b i

/-- The centre of gravity of points of a convex set lies in it. -/
theorem cog_mem {K : Set P} (hK : Convex ℝ K) (hN : 0 < N) (x : Config N) (hx : ∀ i, x i ∈ K) :
    cog x ∈ K := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h := hK.sum_mem (t := Finset.univ) (w := fun _ => (N : ℝ)⁻¹) (z := x)
    (fun _ _ => (inv_pos.2 hNr).le) (by simp [Finset.card_univ, hNr.ne'])
    (fun i _ => hx i)
  simpa [cog, Finset.smul_sum] using h

/-- One step keeps the locations and destinations in a convex set. -/
theorem step_mem (r : CogRun N δ) {K : Set P} (hK : Convex ℝ K) (t : ℕ)
    (h : ∀ i, r.x t i ∈ K ∧ r.γ t i ∈ K) : ∀ i, r.x (t + 1) i ∈ K ∧ r.γ (t + 1) i ∈ K := by
  intro i
  cases hl : r.looker t with
  | none =>
    refine ⟨hK.segment_subset (h i).1 (h i).2 (r.move_seg t hl i), ?_⟩
    rw [r.move_γ t hl]; exact (h i).2
  | some j =>
    refine ⟨by rw [r.look_x t j hl]; exact (h i).1, ?_⟩
    by_cases hij : i = j
    · subst hij
      have hN : 0 < N := Fin.pos i
      exact hK.segment_subset (h i).1 (cog_mem hK hN _ fun k => (h k).1) (r.look_seg t i hl)
    · rw [r.look_other t j i hl hij]; exact (h i).2

/-- **Lemma 2.1** ([Cohen2005Gravitational] p. 1519): a convex set that contains every location
and every destination at time `t₀` contains them at every later time. -/
theorem mem_of_convex (r : CogRun N δ) {K : Set P} (hK : Convex ℝ K) {t₀ : ℕ}
    (h : ∀ i, r.x t₀ i ∈ K ∧ r.γ t₀ i ∈ K) : ∀ t ≥ t₀, ∀ i, r.x t i ∈ K ∧ r.γ t i ∈ K := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact r.step_mem hK t ih

/-- The locations and destinations at time `t` (the `2N` points of `H[t]`, p. 1520). -/
def values (r : CogRun N δ) (t : ℕ) : Set P := Set.range (r.x t) ∪ Set.range (r.γ t)

/-- **Corollary 2.2** (p. 1520): the hull of the locations and destinations never grows. -/
theorem hull_mono (r : CogRun N δ) {t₀ t : ℕ} (ht : t₀ ≤ t) :
    convexHull ℝ (r.values t) ⊆ convexHull ℝ (r.values t₀) := by
  apply convexHull_min _ (convex_convexHull ℝ _)
  have h := r.mem_of_convex (convex_convexHull ℝ (r.values t₀)) (t₀ := t₀)
    (fun i => ⟨subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩),
      subset_convexHull ℝ _ (Or.inr ⟨i, rfl⟩)⟩) t ht
  rintro p (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact (h i).1
  · exact (h i).2

/-! ## The measures of the paper, per coordinate -/

/-- The largest coordinate `ν` of the robots and of their destinations at time `t`. -/
def top (r : CogRun N δ) (t : ℕ) (ν : Fin 2) : ℝ := ⨆ i, max (r.x t i ν) (r.γ t i ν)

/-- The smallest coordinate `ν` of the robots and of their destinations at time `t`. -/
def bot (r : CogRun N δ) (t : ℕ) (ν : Fin 2) : ℝ := ⨅ i, min (r.x t i ν) (r.γ t i ν)

/-- `h⁽ᵛ⁾[t]`: the width of the hull in the coordinate `ν`. -/
def width (r : CogRun N δ) (t : ℕ) (ν : Fin 2) : ℝ := r.top t ν - r.bot t ν

/-- `φ⁽ᵛ⁾[t] = φ₁ + φ₂`. -/
def phi (r : CogRun N δ) (t : ℕ) (ν : Fin 2) : ℝ :=
  (∑ i, |cog (r.x t) ν - r.γ t i ν|) + ∑ i, |r.γ t i ν - r.x t i ν|

/-- `ψ⁽ᵛ⁾[t] = φ⁽ᵛ⁾[t] / (2N) + h⁽ᵛ⁾[t]`. -/
def psi (r : CogRun N δ) (t : ℕ) (ν : Fin 2) : ℝ := r.phi t ν / (2 * N) + r.width t ν

/-- `Ψ[t] = ψ⁽⁰⁾[t] + ψ⁽¹⁾[t]`. -/
def Psi (r : CogRun N δ) (t : ℕ) : ℝ := r.psi t 0 + r.psi t 1

/-- Every coordinate is at most `top`. -/
theorem le_top (r : CogRun N δ) (t : ℕ) (ν : Fin 2) (i : Fin N) :
    r.x t i ν ≤ r.top t ν ∧ r.γ t i ν ≤ r.top t ν := by
  have h : max (r.x t i ν) (r.γ t i ν) ≤ r.top t ν :=
    le_ciSup (f := fun i => max (r.x t i ν) (r.γ t i ν)) (Set.finite_range _).bddAbove i
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

/-- Every coordinate is at least `bot`. -/
theorem bot_le (r : CogRun N δ) (t : ℕ) (ν : Fin 2) (i : Fin N) :
    r.bot t ν ≤ r.x t i ν ∧ r.bot t ν ≤ r.γ t i ν := by
  have h : r.bot t ν ≤ min (r.x t i ν) (r.γ t i ν) :=
    ciInf_le (f := fun i => min (r.x t i ν) (r.γ t i ν)) (Set.finite_range _).bddBelow i
  exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩

/-- The width is nonnegative. -/
theorem width_nonneg (r : CogRun N δ) (hN : 0 < N) (t : ℕ) (ν : Fin 2) : 0 ≤ r.width t ν := by
  have i : Fin N := ⟨0, hN⟩
  unfold width
  linarith [(r.le_top t ν i).1, (r.bot_le t ν i).1]

/-- The slab between two values of the coordinate `ν` is convex. -/
theorem convex_slab (ν : Fin 2) (a b : ℝ) : Convex ℝ {p : P | a ≤ p ν ∧ p ν ≤ b} := by
  rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ s u hs hu hsu
  have hc : (s • p + u • q) ν = s * p ν + u * q ν := rfl
  show a ≤ (s • p + u • q) ν ∧ (s • p + u • q) ν ≤ b
  rw [hc]
  have ha : a = s * a + u * a := by rw [← add_mul, hsu, one_mul]
  have hb : b = s * b + u * b := by rw [← add_mul, hsu, one_mul]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hp1 hs, mul_le_mul_of_nonneg_left hq1 hu,
    mul_le_mul_of_nonneg_left hp2 hs, mul_le_mul_of_nonneg_left hq2 hu]

/-- **The hull never grows, per coordinate** (Corollary 2.2): after `t₀` every robot and every
destination stays between `bot t₀ ν` and `top t₀ ν`. -/
theorem slab_of_le (r : CogRun N δ) (ν : Fin 2) {t₀ t : ℕ} (ht : t₀ ≤ t) (i : Fin N) :
    (r.bot t₀ ν ≤ r.x t i ν ∧ r.x t i ν ≤ r.top t₀ ν) ∧
      (r.bot t₀ ν ≤ r.γ t i ν ∧ r.γ t i ν ≤ r.top t₀ ν) :=
  r.mem_of_convex (convex_slab ν (r.bot t₀ ν) (r.top t₀ ν))
    (fun j => ⟨⟨(r.bot_le t₀ ν j).1, (r.le_top t₀ ν j).1⟩,
      ⟨(r.bot_le t₀ ν j).2, (r.le_top t₀ ν j).2⟩⟩) t ht i

/-- `top` never increases. -/
theorem top_antitone (r : CogRun N δ) (hN : 0 < N) (ν : Fin 2) : Antitone fun t => r.top t ν := by
  intro t₀ t ht
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact ciSup_le fun i => max_le (r.slab_of_le ν ht i).1.2 (r.slab_of_le ν ht i).2.2

/-- `bot` never decreases. -/
theorem bot_monotone (r : CogRun N δ) (hN : 0 < N) (ν : Fin 2) : Monotone fun t => r.bot t ν := by
  intro t₀ t ht
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact le_ciInf fun i => le_min (r.slab_of_le ν ht i).1.1 (r.slab_of_le ν ht i).2.1

/-! ## The remaining lemmas -/

/-- The coordinate of the centre of gravity is the mean of the coordinates. -/
theorem cog_apply (x : Config N) (ν : Fin 2) : cog x ν = (N : ℝ)⁻¹ * ∑ i, x i ν := by
  simp [cog, WithLp.ofLp_sum]

/-- A point of a segment, in a coordinate. -/
theorem segment_coord {a b g : P} (h : g ∈ segment ℝ a b) (ν : Fin 2) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ g ν = a ν + θ * (b ν - a ν) := by
  obtain ⟨s, u, hs, hu, hsu, rfl⟩ := h
  refine ⟨u, hu, by linarith, ?_⟩
  have hc : (s • a + u • b) ν = s * a ν + u * b ν := rfl
  rw [hc, show s = 1 - u by linarith]
  ring

/-- The contribution of robot `i` to `φ`. -/
def phiTerm (r : CogRun N δ) (t : ℕ) (ν : Fin 2) (i : Fin N) : ℝ :=
  |cog (r.x t) ν - r.γ t i ν| + |r.γ t i ν - r.x t i ν|

/-- `φ` is the sum of the contributions of the robots. -/
theorem phi_eq_sum (r : CogRun N δ) (t : ℕ) (ν : Fin 2) :
    r.phi t ν = ∑ i, r.phiTerm t ν i := by
  rw [phi, ← Finset.sum_add_distrib]; rfl

/-- `φ ≥ 0`. -/
theorem phi_nonneg (r : CogRun N δ) (t : ℕ) (ν : Fin 2) : 0 ≤ r.phi t ν := by
  unfold phi; positivity

/-- **A *Look* does not change `φ`** (Lemma 2.3, first part). -/
theorem phi_look (r : CogRun N δ) {t : ℕ} {i : Fin N} (h : r.looker t = some i) (ν : Fin 2) :
    r.phi (t + 1) ν ≤ r.phi t ν := by
  rw [r.phi_eq_sum, r.phi_eq_sum]
  apply Finset.sum_le_sum
  intro j _
  unfold phiTerm
  rw [r.look_x t i h]
  by_cases hji : j = i
  · subst hji
    obtain ⟨θ, h0, h1, hg⟩ := segment_coord (r.look_seg t j h) ν
    rw [r.look_idle t j h, hg, sub_self, abs_zero, add_zero]
    have e1 : cog (r.x t) ν - (r.x t j ν + θ * (cog (r.x t) ν - r.x t j ν)) =
        (1 - θ) * (cog (r.x t) ν - r.x t j ν) := by ring
    have e2 : r.x t j ν + θ * (cog (r.x t) ν - r.x t j ν) - r.x t j ν =
        θ * (cog (r.x t) ν - r.x t j ν) := by ring
    rw [e1, e2, abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ),
      abs_of_nonneg h0]
    linarith
  · rw [r.look_other t i j h hji]

/-- **Moves do not increase `φ`** (Lemma 2.3, second part). -/
theorem phi_move (r : CogRun N δ) {t : ℕ} (h : r.looker t = none) (ν : Fin 2) :
    r.phi (t + 1) ν ≤ r.phi t ν := by
  have hγ := r.move_γ t h
  choose θ h0 h1 hθ using fun i => segment_coord (r.move_seg t h i) ν
  set D : Fin N → ℝ := fun i => r.x (t + 1) i ν - r.x t i ν with hD
  have hDi : ∀ i, |D i| = θ i * |r.γ t i ν - r.x t i ν| := by
    intro i
    simp only [hD, hθ i, add_sub_cancel_left, abs_mul, abs_of_nonneg (h0 i)]
  have h2 : ∀ i, |r.γ (t + 1) i ν - r.x (t + 1) i ν| = |r.γ t i ν - r.x t i ν| - |D i| := by
    intro i
    rw [hγ, hDi i, hθ i]
    have e : r.γ t i ν - (r.x t i ν + θ i * (r.γ t i ν - r.x t i ν)) =
        (1 - θ i) * (r.γ t i ν - r.x t i ν) := by ring
    rw [e, abs_mul, abs_of_nonneg (by linarith [h1 i] : (0 : ℝ) ≤ 1 - θ i)]
    ring
  have hN : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have hc : |cog (r.x (t + 1)) ν - cog (r.x t) ν| ≤ (N : ℝ)⁻¹ * ∑ i, |D i| := by
    rw [cog_apply, cog_apply, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hN]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hN
  have h1' : ∀ i, |cog (r.x (t + 1)) ν - r.γ (t + 1) i ν| ≤
      |cog (r.x t) ν - r.γ t i ν| + (N : ℝ)⁻¹ * ∑ j, |D j| := by
    intro i
    rw [hγ]
    calc |cog (r.x (t + 1)) ν - r.γ t i ν|
        = |(cog (r.x (t + 1)) ν - cog (r.x t) ν) + (cog (r.x t) ν - r.γ t i ν)| := by ring_nf
      _ ≤ |cog (r.x (t + 1)) ν - cog (r.x t) ν| + |cog (r.x t) ν - r.γ t i ν| := abs_add_le _ _
      _ ≤ _ := by linarith [hc]
  unfold phi
  have hs1 : ∑ i, |cog (r.x (t + 1)) ν - r.γ (t + 1) i ν| ≤
      ∑ i, |cog (r.x t) ν - r.γ t i ν| + ∑ j, |D j| := by
    calc ∑ i, |cog (r.x (t + 1)) ν - r.γ (t + 1) i ν|
        ≤ ∑ i, (|cog (r.x t) ν - r.γ t i ν| + (N : ℝ)⁻¹ * ∑ j, |D j|) :=
          Finset.sum_le_sum fun i _ => h1' i
      _ = ∑ i, |cog (r.x t) ν - r.γ t i ν| + N * ((N : ℝ)⁻¹ * ∑ j, |D j|) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ _ := by
          rcases Nat.eq_zero_or_pos N with hN0 | hN0
          · subst hN0; simp
          · rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hN0.ne' : (N : ℝ) ≠ 0), one_mul]
  have hs2 : ∑ i, |r.γ (t + 1) i ν - r.x (t + 1) i ν| =
      ∑ i, |r.γ t i ν - r.x t i ν| - ∑ j, |D j| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => h2 i
  linarith

/-- **Lemma 2.3** (p. 1520), one step. -/
theorem phi_succ_le (r : CogRun N δ) (t : ℕ) (ν : Fin 2) : r.phi (t + 1) ν ≤ r.phi t ν := by
  cases h : r.looker t with
  | none => exact r.phi_move h ν
  | some i => exact r.phi_look h ν

/-- **Lemma 2.4**: `ψ` never increases. -/
theorem psi_antitone (r : CogRun N δ) (hN : 2 ≤ N) (ν : Fin 2) :
    Antitone fun t => r.psi t ν := by
  have hphi : Antitone fun t => r.phi t ν := antitone_nat_of_succ_le fun t => r.phi_succ_le t ν
  intro a b hab
  have hw : r.width b ν ≤ r.width a ν := by
    unfold width
    linarith [r.top_antitone (by omega) ν hab, r.bot_monotone (by omega) ν hab]
  have hNr : (0 : ℝ) < 2 * N := by positivity
  show r.phi b ν / (2 * N) + r.width b ν ≤ r.phi a ν / (2 * N) + r.width a ν
  have := div_le_div_of_nonneg_right (hphi hab) hNr.le
  linarith

/-- **Lemma 2.5**, lower half: `h ≤ ψ`. -/
theorem width_le_psi (r : CogRun N δ) (t : ℕ) (ν : Fin 2) : r.width t ν ≤ r.psi t ν := by
  unfold psi
  have := r.phi_nonneg t ν
  have : 0 ≤ r.phi t ν / (2 * N) := by positivity
  linarith

end CogRun

end

end MobilityMatters.Survey.Convergence.Gravitational
