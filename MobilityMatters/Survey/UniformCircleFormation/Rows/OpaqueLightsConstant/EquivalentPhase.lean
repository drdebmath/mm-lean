module

public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant.Contract
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant.Compose
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# UCF, opaque lights, ASYNC, phase 4: from a circle, robots all equivalent (split of hub task #6287)

| Source | Lean name | Status |
|---|---|---|
| [Feletti2024Optimal] sect. 5, transition 3, and Lemma 2 (biangular configurations) | `equivalent_phase` | PROVED |
| [Feletti2024Optimal] sect. 2.1.1 (all robots equivalent: regular or biangular) | `EqPhase.classify` | PROVED |

Regular and biangular configurations of at least five robots. Every robot may have the same view.

**Algorithm** (three colours, two epochs). Regular: the robots only change their colour. Biangular:
the robots lie two by two on alternate edges of a regular `n`-gon, `n = 2m`, and each robot slides
along its edge to its vertex. A robot in the colour `0` takes the colour `1` and goes to its target;
a robot in the colour `1` that looks has arrived, and it takes the last colour `2`.

**Invariant.** At any mix of started, moving and arrived robots the robots are two by two on the same
edges (`EqPhase.Bi`), so no robot hides another one (`EqPhase.Bi.sees`). The view of a robot that has
not started determines its target (`EqPhase.NF.unique`): its nearest robot is its partner, the line
through both is its edge, and the parallel supporting lines of the view fix the centre and the size.

The algorithm is the slide of the source with colours of this library's phase contract; the source
is not followed colour by colour.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant

open MobilityMatters.Plane
open MobilityMatters.Assemble.PlaneEvents

/-! ## Part 1: a phase in which every robot goes once to a fixed target -/

/-- The linear part of a frame, as a linear map. -/
noncomputable def EqPhase.L (f : Frame) : P →ₗ[ℝ] P where
  toFun := loc f
  map_add' x y := by
    ext k; simp [loc, Matrix.mulVec_add]
  map_smul' c x := by
    ext k; simp [loc, Matrix.mulVec_smul]; ring

/-- The linear map of a frame is `loc`. -/
theorem EqPhase.L_apply (f : Frame) (v : P) : EqPhase.L f v = loc f v := rfl

/-- A frame scales inner products by the square of its unit. -/
theorem EqPhase.inner_L (f : Frame) (x y : P) :
    inner ℝ (EqPhase.L f x) (EqPhase.L f y) = f.scale ^ 2 * inner ℝ x y := by
  have h := f.orthogonal
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
  simp only [EqPhase.L_apply, loc, PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
    Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  linear_combination f.scale ^ 2 * (x.ofLp 0 * y.ofLp 0 * h00 +
    (x.ofLp 0 * y.ofLp 1 + x.ofLp 1 * y.ofLp 0) * h01 + x.ofLp 1 * y.ofLp 1 * h11)

/-- A frame scales lengths by its unit. -/
theorem EqPhase.norm_L (f : Frame) (x : P) : ‖EqPhase.L f x‖ = f.scale * ‖x‖ := by
  have h := EqPhase.inner_L f x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg f.scale_pos.le (norm_nonneg _))).mp h

/-- `glo` undoes the linear map of the frame. -/
theorem EqPhase.glo_L (f : Frame) (v : P) : glo f (EqPhase.L f v) = v := by
  simp only [EqPhase.L_apply, glo, loc]
  rw [Matrix.mulVec_smul, Frame.rot_rot_transpose, smul_smul, inv_mul_cancel₀ f.scale_pos.ne',
    one_smul]

/-- The local positions a robot sees when nobody is hidden. -/
noncomputable def EqPhase.view {n : ℕ} (f : Frame) (p : Config n) (i : Fin n) : Finset P := by
  classical exact Finset.univ.image fun j => EqPhase.L f (p j - p i)

open Classical in
/-- The target that the relation `T` gives for the local positions `S`, or the robot's own place. -/
noncomputable def EqPhase.pick (T : Finset P → P → Prop) (S : Finset P) : P :=
  if h : ∃ y, T S y then h.choose else 0

open Classical in
/-- **The rule**: a robot in the first colour `0` takes the colour `1` and goes to its target; any
other robot takes the last colour `2` and stays. -/
noncomputable def EqPhase.rule (T : Finset P → P → Prop) : Rule (Fin 3) := fun c V =>
  if c = 0 then (1, EqPhase.pick T (V.image Prod.fst)) else (2, 0)

/-- Without hidden robots the positions in the view are `EqPhase.view`. -/
theorem EqPhase.lview_fst {n : ℕ} (f : Frame) (p : Config n) (col : Fin n → Fin 3) (i : Fin n)
    (h : ∀ j, i ≠ j → SeesOpaque p i j) : by
      classical exact (lview f p col i).image Prod.fst = EqPhase.view f p i := by
  classical
  ext x
  simp only [lview, EqPhase.view, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨j, _, rfl⟩, rfl⟩
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    refine ⟨_, ⟨j, ?_, rfl⟩, rfl⟩
    by_cases hj : j = i
    · exact Or.inl hj
    · exact Or.inr (h j (Ne.symm hj))

/-- The state of one robot: started at `c`, on its way to `g`, or finished at `g`. -/
def EqPhase.RInv (c g x : P) (col : Fin 3) (ph : APh (Fin 3)) : Prop :=
  (col = 0 ∧ x = c ∧ (ph = .idle ∨ ph = .pend 0 c ∨ ph = .move c ∨ ph = .pend 1 g)) ∨
  (col = 1 ∧ ((ph = .move g ∧ x ∈ segment ℝ c g) ∨
    (x = g ∧ (ph = .idle ∨ ph = .pend 2 g)))) ∨
  (col = 2 ∧ x = g ∧ (ph = .idle ∨ ph = .pend 2 g ∨ ph = .move g))

/-- A robot is always on the segment from its start to its target. -/
theorem EqPhase.RInv.seg {c g x : P} {col ph} (h : EqPhase.RInv c g x col ph) :
    x ∈ segment ℝ c g := by
  rcases h with ⟨_, rfl, _⟩ | ⟨_, ⟨_, h⟩ | ⟨rfl, _⟩⟩ | ⟨_, rfl, _⟩
  · exact left_mem_segment _ _ _
  · exact h
  · exact right_mem_segment _ _ _
  · exact right_mem_segment _ _ _

/-- What the geometry has to give: whatever part of their way the robots have covered, all see all,
and a robot at its start reads its target off its view. -/
def EqPhase.Track (T : Finset P → P → Prop) {n : ℕ} (c g : Config n) : Prop :=
  ∀ p : Config n, (∀ i, p i ∈ segment ℝ (c i) (g i)) →
    (∀ i j, i ≠ j → SeesOpaque p i j) ∧
    ∀ (f : Frame) (i : Fin n), p i = c i →
      EqPhase.pick T (EqPhase.view f p i) = EqPhase.L f (g i - p i)

/-- One event keeps the state of every robot. -/
theorem EqPhase.step {T : Finset P → P → Prop} {n : ℕ} {c g : Config n} (hT : EqPhase.Track T c g)
    (f : Fin n → Frame) (s : ASt n (Fin 3)) (e : Ev n P)
    (h : ∀ i, EqPhase.RInv (c i) (g i) (s.pos i) (s.col i) (s.ph i)) (i : Fin n) :
    EqPhase.RInv (c i) (g i) ((s.next (EqPhase.rule T) f e).pos i)
      ((s.next (EqPhase.rule T) f e).col i) ((s.next (EqPhase.rule T) f e).ph i) := by
  classical
  obtain ⟨hsee, hpick⟩ := hT s.pos fun i => (h i).seg
  have hi := h i
  rcases next_robot (EqPhase.rule T) f s e i with ⟨h1, h2, h3⟩ | ⟨_, h0, h1, h3, h2⟩ |
    ⟨k, y, h0, h1, h3, h2⟩ | ⟨y, h0, h1, h3, h2⟩
  · rw [h1, h2]
    rcases h3 with h3 | ⟨y, h0, h3⟩
    · rw [h3]; exact hi
    · rcases hi with ⟨a, b, hp⟩ | ⟨a, ⟨hp, b⟩ | ⟨b, hp⟩⟩ | ⟨a, b, hp⟩
      · rcases hp with hp | hp | hp | hp <;> rw [hp] at h0 <;> cases h0
        rw [b, segment_same] at h3
        exact Or.inl ⟨a, h3, Or.inr (Or.inr (Or.inl hp))⟩
      · rw [hp] at h0; cases h0
        exact Or.inr (Or.inl ⟨a, Or.inl ⟨hp,
          (convex_segment (c i) (g i)).segment_subset b (right_mem_segment _ _ _) h3⟩⟩)
      · rcases hp with hp | hp <;> rw [hp] at h0 <;> cases h0
      · rcases hp with hp | hp | hp <;> rw [hp] at h0 <;> cases h0
        rw [b, segment_same] at h3
        exact Or.inr (Or.inr ⟨a, h3, Or.inr (Or.inr hp)⟩)
  · rw [h1, h2, h3]
    rcases hi with ⟨a, b, hp⟩ | ⟨a, ⟨hp, b⟩ | ⟨b, hp⟩⟩ | ⟨a, b, hp⟩
    · refine Or.inl ⟨a, b, Or.inr (Or.inr (Or.inr ?_))⟩
      have hl := EqPhase.lview_fst (f i) s.pos s.col i (hsee i)
      have ho : out (EqPhase.rule T) (f i) s i = (1, EqPhase.L (f i) (g i - s.pos i)) := by
        simp only [out, EqPhase.rule, a, ite_true]
        rw [← hpick (f i) i b, ← hl]
      rw [ho]
      simp only [EqPhase.glo_L, add_sub_cancel]
    · rw [hp] at h0; cases h0
    · refine Or.inr (Or.inl ⟨a, Or.inr ⟨b, Or.inr ?_⟩⟩)
      simp [out, EqPhase.rule, a, glo_zero, b]
    · refine Or.inr (Or.inr ⟨a, b, Or.inr (Or.inl ?_)⟩)
      simp [out, EqPhase.rule, a, glo_zero, b]
  · rw [h1, h2, h3]
    rcases hi with ⟨a, b, hp⟩ | ⟨a, ⟨hp, b⟩ | ⟨b, hp⟩⟩ | ⟨a, b, hp⟩
    · rcases hp with hp | hp | hp | hp <;> rw [hp] at h0 <;> cases h0
      · exact Or.inl ⟨rfl, b, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, b ▸ left_mem_segment _ _ _⟩⟩)
    · rw [hp] at h0; cases h0
    · rcases hp with hp | hp <;> rw [hp] at h0 <;> cases h0
      exact Or.inr (Or.inr ⟨rfl, b, Or.inr (Or.inr rfl)⟩)
    · rcases hp with hp | hp | hp <;> rw [hp] at h0 <;> cases h0
      exact Or.inr (Or.inr ⟨rfl, b, Or.inr (Or.inr rfl)⟩)
  · rw [h1, h2, h3]
    rcases hi with ⟨a, b, hp⟩ | ⟨a, ⟨hp, b⟩ | ⟨b, hp⟩⟩ | ⟨a, b, hp⟩
    · rcases hp with hp | hp | hp | hp <;> rw [hp] at h0 <;> cases h0
      exact Or.inl ⟨a, rfl, Or.inl rfl⟩
    · rw [hp] at h0; cases h0
      exact Or.inr (Or.inl ⟨a, Or.inr ⟨rfl, Or.inl rfl⟩⟩)
    · rcases hp with hp | hp <;> rw [hp] at h0 <;> cases h0
    · rcases hp with hp | hp | hp <;> rw [hp] at h0 <;> cases h0
      exact Or.inr (Or.inr ⟨a, rfl, Or.inl rfl⟩)

/-- **The run of the phase**: two epochs. -/
theorem EqPhase.spec (T : Finset P → P → Prop) {Pre Post : Cfg}
    (h : ∀ n, ∀ c : Config n, Pre n c → ∃ g : Config n, Post n g ∧ EqPhase.Track T c g) :
    Spec (EqPhase.rule T) 0 2 2 Pre Post := by
  classical
  have inv : ∀ {n : ℕ} (f : Fin n → Frame) (s₀ : ASt n (Fin 3)) (ev : ℕ → Ev n P) (g : Config n),
      EqPhase.Track T s₀.pos g → Quiet 0 s₀ → ∀ t i, EqPhase.RInv (s₀.pos i) (g i)
        ((arun (EqPhase.rule T) f s₀ ev t).pos i) ((arun (EqPhase.rule T) f s₀ ev t).col i)
        ((arun (EqPhase.rule T) f s₀ ev t).ph i) := by
    intro n f s₀ ev g hT hq t
    induction t with
    | zero =>
      intro i
      refine Or.inl ⟨(hq i).1, rfl, ?_⟩
      rcases (hq i).2 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    | succ t ih => exact EqPhase.step hT f _ (ev t) ih
  refine ⟨by decide, fun V => by simp [EqPhase.rule], ?_, ?_⟩
  · intro n _ f s₀ ev hq hpre t i hi hv
    obtain ⟨g, hg, hT⟩ := h n _ hpre
    have I := inv f s₀ ev g hT hq t
    have hsee := (hT _ fun i => (I i).seg).1
    have hall : ∀ j, (arun (EqPhase.rule T) f s₀ ev t).col j = 2 := by
      intro j
      by_cases hj : i = j
      · exact hj ▸ hi
      · exact hv j (hsee i j hj)
    have hfin : ∀ j, (arun (EqPhase.rule T) f s₀ ev t).pos j = g j ∧
        ((arun (EqPhase.rule T) f s₀ ev t).ph j = .idle ∨
          (arun (EqPhase.rule T) f s₀ ev t).ph j = .pend 2 (g j) ∨
          (arun (EqPhase.rule T) f s₀ ev t).ph j = .move (g j)) := by
      intro j
      rcases I j with ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, a⟩
      · rw [hall j] at a; exact absurd a (by decide)
      · rw [hall j] at a; exact absurd a (by decide)
      · exact a
    refine ⟨fun j => ⟨hall j, ?_⟩, ?_⟩
    · rw [(hfin j).1]; exact (hfin j).2
    · rw [show (arun (EqPhase.rule T) f s₀ ev t).pos = g from funext fun j => (hfin j).1]
      exact hg
  · rintro n _ f s₀ ev hq hpre s U ⟨u, hu, v, hv, hvU⟩ i
    obtain ⟨g, hg, hT⟩ := h n _ hpre
    have I := inv f s₀ ev g hT hq
    have hne : ∀ t, u ≤ t → (arun (EqPhase.rule T) f s₀ ev t).col i ≠ 0 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        exact gone (ini := 0) (fun x V => by unfold EqPhase.rule; split_ifs <;> simp) f s₀ ev hu i
      | succ t _ ih =>
        rcases next_robot (EqPhase.rule T) f (arun (EqPhase.rule T) f s₀ ev t) (ev t) i with
          ⟨h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨k, y, h0, h1, _⟩ | ⟨y, h0, h1, _⟩
        · exact h1 ▸ ih
        · exact h1 ▸ ih
        · refine fun hc => ih ?_
          have hk : k = 0 := h1.symm.trans hc
          rcases I t i with ⟨a, _⟩ | ⟨_, ⟨a, _⟩ | ⟨_, a | a⟩⟩ | ⟨_, _, a | a | a⟩
          · exact a
          all_goals
            rw [h0] at a
            first
            | (cases a; done)
            | (cases a; exact absurd hk (by decide))
        · exact h1 ▸ ih
    obtain ⟨a, b, hua, hab, hbv, ⟨hea, hpa⟩, -, y, hpb⟩ := hv.2 i
    have J : ∀ t, a + 1 ≤ t → (arun (EqPhase.rule T) f s₀ ev t).col i = 2 ∨
        ∃ y, (arun (EqPhase.rule T) f s₀ ev t).ph i = .pend 2 y := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        right
        have := hne a hua
        exact ⟨(arun (EqPhase.rule T) f s₀ ev a).pos i, by
          simp [arun, hea, ASt.next, hpa, out, EqPhase.rule, this, glo_zero]⟩
      | succ t _ ih =>
        rcases next_robot (EqPhase.rule T) f (arun (EqPhase.rule T) f s₀ ev t) (ev t) i with
          ⟨h1, h2, _⟩ | ⟨_, h0, h1, _⟩ | ⟨k, y, h0, h1, _⟩ | ⟨y, h0, h1, _⟩
        · rcases ih with h | ⟨y, h⟩
          · exact Or.inl (h1.trans h)
          · exact Or.inr ⟨y, h2.trans h⟩
        · rcases ih with h | ⟨y, h⟩
          · exact Or.inl (h1.trans h)
          · rw [h0] at h; cases h
        · left
          rcases ih with h | ⟨z, h⟩
          · refine h1.trans ?_
            rcases I t i with ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, _, a | a | a⟩
            · rw [h] at a; exact absurd a (by decide)
            · rw [h] at a; exact absurd a (by decide)
            all_goals rw [h0] at a; cases a
            rfl
          · rw [h0] at h; cases h; exact h1
        · rcases ih with h | ⟨z, h⟩
          · exact Or.inl (h1.trans h)
          · rw [h0] at h; cases h
    have hab' : a + 1 ≤ b := by
      rcases Nat.lt_or_ge a b with h | h
      · exact h
      · have : a = b := le_antisymm hab h
        subst this; rw [hpa] at hpb; cases hpb
    have hb2 : (arun (EqPhase.rule T) f s₀ ev b).col i = 2 := by
      rcases J b hab' with h | ⟨z, h⟩
      · exact h
      · rw [hpb] at h; cases h
    have G : ∀ t, b ≤ t → (arun (EqPhase.rule T) f s₀ ev t).col i = 2 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact hb2
      | succ t _ ih =>
        rcases next_robot (EqPhase.rule T) f (arun (EqPhase.rule T) f s₀ ev t) (ev t) i with
          ⟨h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨k, y, h0, h1, _⟩ | ⟨y, h0, h1, _⟩
        · exact h1.trans ih
        · exact h1.trans ih
        · refine h1.trans ?_
          rcases I t i with ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, _, a | a | a⟩
          · rw [ih] at a; exact absurd a (by decide)
          · rw [ih] at a; exact absurd a (by decide)
          all_goals rw [h0] at a; cases a
          rfl
        · exact h1.trans ih
    exact G U (hbv.le.trans hvU)

/-! ## Part 2: pairs of robots on alternate edges of a regular polygon -/

/-- The direction of the normal of the edge `j`, in the basis `b₁, b₂`. -/
noncomputable def EqPhase.fi (m : ℕ) (b₁ b₂ : P) (j : ℤ) : P :=
  Real.cos (2 * Real.pi * j / m) • b₁ + Real.sin (2 * Real.pi * j / m) • b₂

/-- The direction of the edge `j`. -/
noncomputable def EqPhase.ta (m : ℕ) (b₁ b₂ : P) (j : ℤ) : P :=
  (-Real.sin (2 * Real.pi * j / m)) • b₁ + Real.cos (2 * Real.pi * j / m) • b₂

/-- An orthonormal pair, of either orientation. -/
def EqPhase.ON (b₁ b₂ : P) : Prop :=
  inner ℝ b₁ b₁ = (1 : ℝ) ∧ inner ℝ b₂ b₂ = (1 : ℝ) ∧ inner ℝ b₁ b₂ = (0 : ℝ)

/-- Half of an edge of the regular `2m`-gon with apothem `ρ`. -/
noncomputable def EqPhase.half (m : ℕ) (ρ : ℝ) : ℝ := ρ * Real.tan (Real.pi / (2 * m))

/-- **The robots two by two on alternate edges** of the regular `2m`-gon with centre `o`, apothem
`ρ` and axes `b₁, b₂`: robot `i` is on the edge `k i`, on the side `s i = ± 1` of the middle of the
edge and at distance `w i` from it. -/
structure EqPhase.Bi {N : ℕ} (p : Config N) (m : ℕ) (o b₁ b₂ : P) (ρ : ℝ) (k : Fin N → ℤ)
    (s w : Fin N → ℝ) : Prop where
  hm : 3 ≤ m
  card : N = 2 * m
  hρ : 0 < ρ
  on : EqPhase.ON b₁ b₂
  hs : ∀ i, s i = 1 ∨ s i = -1
  w0 : ∀ i, 0 < w i
  wh : ∀ i, w i ≤ EqPhase.half m ρ
  pos : ∀ i, p i = o + ρ • EqPhase.fi m b₁ b₂ (k i) + (s i * w i) • EqPhase.ta m b₁ b₂ (k i)
  inj : ∀ i j, s i = s j → (m : ℤ) ∣ k i - k j → i = j
  surj : ∀ (j : ℤ) (σ : ℝ), σ = 1 ∨ σ = -1 → ∃ i, s i = σ ∧ (m : ℤ) ∣ k i - j

/-- The vertex of robot `i`. -/
noncomputable def EqPhase.tg {N : ℕ} (m : ℕ) (o b₁ b₂ : P) (ρ : ℝ) (k : Fin N → ℤ)
    (s : Fin N → ℝ) : Config N := fun i =>
  o + ρ • EqPhase.fi m b₁ b₂ (k i) + (s i * EqPhase.half m ρ) • EqPhase.ta m b₁ b₂ (k i)

/-- The inner product in orthonormal coordinates. -/
theorem EqPhase.ON.inn {b₁ b₂ : P} (h : EqPhase.ON b₁ b₂) (x y x' y' : ℝ) :
    inner ℝ (x • b₁ + y • b₂) (x' • b₁ + y' • b₂) = x * x' + y * y' := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : inner ℝ b₂ b₁ = (0 : ℝ) := by rw [real_inner_comm]; exact h3
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h1, h2,
    h3, h4]
  ring

/-- The squared length in orthonormal coordinates. -/
theorem EqPhase.ON.nsq {b₁ b₂ : P} (h : EqPhase.ON b₁ b₂) (x y : ℝ) :
    ‖x • b₁ + y • b₂‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, h.inn]; ring

/-- `cos (2πd/q)` is at most `cos (2π/q)` when `q` does not divide `d`. -/
theorem EqPhase.cos_le {q : ℕ} (hq : 2 ≤ q) {d : ℤ} (hd : ¬ (q : ℤ) ∣ d) :
    Real.cos (2 * Real.pi * d / q) ≤ Real.cos (2 * Real.pi / q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqz : (0 : ℤ) < q := by omega
  have hπ := Real.pi_pos
  set e := d % q with he
  have he0 : 1 ≤ e := by
    have := Int.emod_nonneg d hqz.ne'
    have h2 : d % q ≠ 0 := fun h => hd (Int.dvd_of_emod_eq_zero h)
    omega
  have he1 : e + 1 ≤ q := Int.emod_lt_of_pos d hqz
  have h1 : (1 : ℝ) ≤ e := by exact_mod_cast he0
  have h2 : (e : ℝ) + 1 ≤ q := by exact_mod_cast he1
  have hde : (d : ℝ) = e + q * (d / q : ℤ) := by
    have := Int.emod_add_mul_ediv d q
    exact_mod_cast this.symm
  have hc : Real.cos (2 * Real.pi * d / q) = Real.cos (2 * Real.pi * e / q) := by
    rw [hde, show 2 * Real.pi * ((e : ℝ) + q * (d / q : ℤ)) / q =
      2 * Real.pi * e / q + (d / q : ℤ) * (2 * Real.pi) by field_simp,
      Real.cos_add_int_mul_two_pi]
  rw [hc]
  have h3 : 2 * Real.pi / q ≤ 2 * Real.pi * e / q := by
    rw [div_le_div_iff_of_pos_right hq0]; nlinarith
  have h4 : 2 * Real.pi * e / q ≤ 2 * Real.pi - 2 * Real.pi / q := by
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hq0]; nlinarith
  have h5 : 0 ≤ 2 * Real.pi / q := by positivity
  rcases le_total (2 * Real.pi * e / q) Real.pi with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi h5 h h3
  · rw [← Real.cos_two_pi_sub (2 * Real.pi * e / q)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h5 (by linarith) (by linarith)

/-- The trigonometric facts about the half angle `e = π/(2m)`. -/
theorem EqPhase.half_facts {m : ℕ} (hm : 3 ≤ m) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ S C : ℝ, 0 < S ∧ 0 < C ∧ S ^ 2 + C ^ 2 = 1 ∧ EqPhase.half m ρ * C = ρ * S ∧
      0 < C ^ 2 - S ^ 2 ∧ 0 < EqPhase.half m ρ ∧
      Real.cos (2 * Real.pi / m) = 2 * (C ^ 2 - S ^ 2) ^ 2 - 1 := by
  have hm0 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hπ := Real.pi_pos
  have he0 : 0 < Real.pi / (2 * m) := by positivity
  have he1 : Real.pi / (2 * m) < Real.pi / 4 := by
    apply div_lt_div_of_pos_left hπ (by norm_num); linarith
  have hS : 0 < Real.sin (Real.pi / (2 * m)) := Real.sin_pos_of_pos_of_lt_pi he0 (by linarith)
  have hC : 0 < Real.cos (Real.pi / (2 * m)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2 : Real.cos (2 * (Real.pi / (2 * m))) =
      Real.cos (Real.pi / (2 * m)) ^ 2 - Real.sin (Real.pi / (2 * m)) ^ 2 := Real.cos_two_mul' _
  refine ⟨_, _, hS, hC, Real.sin_sq_add_cos_sq _, ?_, ?_, ?_, ?_⟩
  · rw [EqPhase.half, Real.tan_eq_sin_div_cos]; field_simp
  · rw [← h2]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  · rw [EqPhase.half, Real.tan_eq_sin_div_cos]; positivity
  · rw [← h2, ← Real.cos_two_mul]; congr 1; field_simp

/-- The angle between two different edges: `x` is half of it. -/
theorem EqPhase.edge_facts {m : ℕ} (hm : 3 ≤ m) {ρ : ℝ} (hρ : 0 < ρ) {d : ℤ}
    (hd : ¬ (m : ℤ) ∣ d) : ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧
      Real.cos (2 * Real.pi * d / m) = 1 - 2 * x ^ 2 ∧
      Real.sin (2 * Real.pi * d / m) = 2 * x * y ∧
      EqPhase.half m ρ * (1 + |y|) ≤ ρ * |x| ∧ 0 < |x| := by
  obtain ⟨S, C, hS, hC, h1, hh, hD, hh0, hc⟩ := EqPhase.half_facts hm hρ
  have hle := EqPhase.cos_le (by omega) hd
  have e2 : 2 * Real.pi * d / m = 2 * (Real.pi * d / m) := by ring
  have hsq := Real.sin_sq_add_cos_sq (Real.pi * d / m)
  rw [hc, e2, Real.cos_two_mul] at hle
  refine ⟨Real.sin (Real.pi * d / m), Real.cos (Real.pi * d / m), hsq, ?_, ?_, ?_⟩
  · rw [e2, Real.cos_two_mul]; linarith
  · rw [e2, Real.sin_two_mul]
  · set x := Real.sin (Real.pi * d / m)
    set y := Real.cos (Real.pi * d / m)
    have hy : |y| ≤ C ^ 2 - S ^ 2 := by
      refine abs_le_of_sq_le_sq ?_ hD.le
      linarith
    have hx : 2 * S * C ≤ |x| := by
      have h4 : (2 * S * C) ^ 2 + (C ^ 2 - S ^ 2) ^ 2 = 1 := by
        rw [show (2 * S * C) ^ 2 + (C ^ 2 - S ^ 2) ^ 2 = (S ^ 2 + C ^ 2) ^ 2 by ring, h1]; norm_num
      refine (sq_le_sq₀ (by positivity) (abs_nonneg x)).mp ?_
      rw [sq_abs]; linarith
    have hSC : 0 < 2 * S * C := by positivity
    refine ⟨?_, hSC.trans_le hx⟩
    have h3 : EqPhase.half m ρ * (1 + |y|) * C ≤ ρ * |x| * C := by
      calc EqPhase.half m ρ * (1 + |y|) * C = ρ * S * (1 + |y|) := by rw [← hh]; ring
        _ ≤ ρ * S * (1 + (C ^ 2 - S ^ 2)) := by gcongr
        _ = ρ * (2 * S * C) * C := by
          rw [show 1 + (C ^ 2 - S ^ 2) = 2 * C ^ 2 by linarith]; ring
        _ ≤ ρ * |x| * C := by gcongr
    exact le_of_mul_le_mul_right h3 hC

/-- `fi` and `ta` depend on the edge modulo `m` only. -/
theorem EqPhase.per {m : ℕ} (hm : 3 ≤ m) (b₁ b₂ : P) {j j' : ℤ} (h : (m : ℤ) ∣ j - j') :
    EqPhase.fi m b₁ b₂ j = EqPhase.fi m b₁ b₂ j' ∧
      EqPhase.ta m b₁ b₂ j = EqPhase.ta m b₁ b₂ j' := by
  obtain ⟨c, hc⟩ := h
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hj : (j : ℝ) = j' + m * c := by
    have : j = j' + m * c := by linarith
    exact_mod_cast this
  have e : 2 * Real.pi * j / m = 2 * Real.pi * j' / m + c * (2 * Real.pi) := by
    rw [hj]; field_simp
  unfold EqPhase.fi EqPhase.ta
  rw [e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  exact ⟨rfl, rfl⟩

/-- The coordinates of edge `a` in the axes of edge `b`. -/
theorem EqPhase.ON.edge {b₁ b₂ : P} (h : EqPhase.ON b₁ b₂) (m : ℕ) (ρ v : ℝ) (a b : ℤ) :
    inner ℝ (ρ • EqPhase.fi m b₁ b₂ a + v • EqPhase.ta m b₁ b₂ a) (EqPhase.fi m b₁ b₂ b) =
      ρ * Real.cos (2 * Real.pi * (a - b : ℤ) / m) - v * Real.sin (2 * Real.pi * (a - b : ℤ) / m) := by
  have e : ρ • EqPhase.fi m b₁ b₂ a + v • EqPhase.ta m b₁ b₂ a =
      (ρ * Real.cos (2 * Real.pi * a / m) - v * Real.sin (2 * Real.pi * a / m)) • b₁ +
      (ρ * Real.sin (2 * Real.pi * a / m) + v * Real.cos (2 * Real.pi * a / m)) • b₂ := by
    unfold EqPhase.fi EqPhase.ta; module
  rw [e]
  unfold EqPhase.fi
  rw [h.inn, show 2 * Real.pi * ((a - b : ℤ) : ℝ) / m =
    2 * Real.pi * a / m - 2 * Real.pi * b / m by push_cast; ring, Real.cos_sub, Real.sin_sub]
  ring

/-- The position of a robot relative to the centre. -/
theorem EqPhase.Bi.sub_o {N : ℕ} {p : Config N} {m : ℕ} {o b₁ b₂ : P} {ρ : ℝ}
    {k : Fin N → ℤ} {s w : Fin N → ℝ} (h : EqPhase.Bi p m o b₁ b₂ ρ k s w) (i : Fin N) :
    p i - o = ρ • EqPhase.fi m b₁ b₂ (k i) + (s i * w i) • EqPhase.ta m b₁ b₂ (k i) := by
  rw [h.pos i]; abel

/-- A robot is within half a side of the middle of its edge. -/
theorem EqPhase.Bi.sw {N : ℕ} {p : Config N} {m : ℕ} {o b₁ b₂ : P} {ρ : ℝ}
    {k : Fin N → ℤ} {s w : Fin N → ℝ} (h : EqPhase.Bi p m o b₁ b₂ ρ k s w) (i : Fin N) :
    |s i * w i| ≤ EqPhase.half m ρ := by
  rw [abs_mul, abs_of_pos (h.w0 i)]
  rcases h.hs i with e | e <;> rw [e] <;> simpa using h.wh i

/-- A robot of the edge `j` is on the supporting line of `j`. -/
theorem EqPhase.Bi.on_edge {N : ℕ} {p : Config N} {m : ℕ} {o b₁ b₂ : P} {ρ : ℝ}
    {k : Fin N → ℤ} {s w : Fin N → ℝ} (h : EqPhase.Bi p m o b₁ b₂ ρ k s w) (i : Fin N) (j : ℤ)
    (hj : (m : ℤ) ∣ k i - j) : inner ℝ (p i - o) (EqPhase.fi m b₁ b₂ j) = ρ := by
  rw [← (EqPhase.per h.hm b₁ b₂ hj).1, h.sub_o, h.on.edge]
  simp

/-- A robot of another edge is strictly inside the supporting line of `j`. -/
theorem EqPhase.Bi.off_edge {N : ℕ} {p : Config N} {m : ℕ} {o b₁ b₂ : P} {ρ : ℝ}
    {k : Fin N → ℤ} {s w : Fin N → ℝ} (h : EqPhase.Bi p m o b₁ b₂ ρ k s w) (i : Fin N) (j : ℤ)
    (hj : ¬ (m : ℤ) ∣ k i - j) : inner ℝ (p i - o) (EqPhase.fi m b₁ b₂ j) < ρ := by
  obtain ⟨x, y, h1, hc, hs, hh, hx⟩ := EqPhase.edge_facts h.hm h.hρ hj
  obtain ⟨-, -, -, -, -, -, -, hh0, -⟩ := EqPhase.half_facts h.hm h.hρ
  rw [h.sub_o, h.on.edge, hc, hs]
  have h2 : |s i * w i * (x * y)| ≤ EqPhase.half m ρ * (|x| * |y|) := by
    rw [abs_mul, abs_mul x y]
    exact mul_le_mul_of_nonneg_right (h.sw i) (by positivity)
  have h3 := neg_abs_le (s i * w i * (x * y))
  have h4 : EqPhase.half m ρ * (1 + |y|) * |x| ≤ ρ * |x| * |x| :=
    mul_le_mul_of_nonneg_right hh hx.le
  have h5 : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
  have h6 : 0 < EqPhase.half m ρ * |x| := mul_pos hh0 hx
  have h7 : EqPhase.half m ρ * |x| + EqPhase.half m ρ * (|x| * |y|) ≤ ρ * x ^ 2 := by
    rw [← h5]; linarith
  have h8 : ρ * (1 - 2 * x ^ 2) - s i * w i * (2 * x * y) =
    ρ - 2 * (ρ * x ^ 2 + s i * w i * (x * y)) := by ring
  rw [h8]; linarith

/-- Every robot is on the inner side of every supporting line. -/
theorem EqPhase.Bi.le_edge {N : ℕ} {p : Config N} {m : ℕ} {o b₁ b₂ : P} {ρ : ℝ}
    {k : Fin N → ℤ} {s w : Fin N → ℝ} (h : EqPhase.Bi p m o b₁ b₂ ρ k s w) (i : Fin N) (j : ℤ) :
    inner ℝ (p i - o) (EqPhase.fi m b₁ b₂ j) ≤ ρ := by
  by_cases hj : (m : ℤ) ∣ k i - j
  · exact (h.on_edge i j hj).le
  · exact (h.off_edge i j hj).le

/-- **No robot hides another one.** -/
theorem EqPhase.Bi.sees {N : ℕ} {p : Config N} {m : ℕ} {o b₁ b₂ : P} {ρ : ℝ}
    {k : Fin N → ℤ} {s w : Fin N → ℝ} (h : EqPhase.Bi p m o b₁ b₂ ρ k s w) (i j : Fin N) (hij : i ≠ j) :
    SeesOpaque p i j := by
  rintro l hli hlj ⟨a, b, ha, hb, hab, hl⟩
  have h1 := h.on_edge l (k l) (by simp)
  have e : p l - o = a • (p i - o) + b • (p j - o) := by
    rw [← hl]
    have : o = a • o + b • o := by rw [← add_smul, hab, one_smul]
    nth_rw 1 [this]; module
  rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h1
  have hρ' : a * ρ + b * ρ = ρ := by rw [← add_mul, hab, one_mul]
  have key : ∀ x y : Fin N, (m : ℤ) ∣ k x - k l → (m : ℤ) ∣ k y - k l → s x = s y → x = y :=
    fun x y hx hy hs => h.inj x y hs (by have := dvd_sub hx hy; simpa using this)
  have hi : (m : ℤ) ∣ k i - k l := by
    by_contra hc
    have q1 := mul_lt_mul_of_pos_left (h.off_edge i _ hc) ha
    have q2 := mul_le_mul_of_nonneg_left (h.le_edge j (k l)) hb.le
    linarith
  have hj : (m : ℤ) ∣ k j - k l := by
    by_contra hc
    have q1 := mul_lt_mul_of_pos_left (h.off_edge j _ hc) hb
    have q2 := mul_le_mul_of_nonneg_left (h.le_edge i (k l)) ha.le
    linarith
  have hll : (m : ℤ) ∣ k l - k l := by simp
  rcases h.hs i with a1 | a1 <;> rcases h.hs j with a2 | a2 <;> rcases h.hs l with a3 | a3
  all_goals first
    | exact hij (key i j hi hj (a1.trans a2.symm))
    | exact hli (key l i hll hi (a3.trans a1.symm))
    | exact hlj (key l j hll hj (a3.trans a2.symm))

/-- Robots of different edges are at least one side of the polygon apart. -/
theorem EqPhase.Bi.far {N : ℕ} {p : Config N} {m : ℕ} {o b₁ b₂ : P} {ρ : ℝ}
    {k : Fin N → ℤ} {s w : Fin N → ℝ} (h : EqPhase.Bi p m o b₁ b₂ ρ k s w) (i j : Fin N)
    (hij : ¬ (m : ℤ) ∣ k j - k i) : 2 * EqPhase.half m ρ ≤ ‖p j - p i‖ := by
  obtain ⟨x, y, h1, hc, hs, hh, hx⟩ := EqPhase.edge_facts h.hm h.hρ hij
  obtain ⟨-, -, -, -, -, -, -, hh0, -⟩ := EqPhase.half_facts h.hm h.hρ
  set u := s i * w i with hu
  set v := s j * w j with hv
  have hn : ‖p j - p i‖ ^ 2 = (2 * ρ * x + (v - u) * y) ^ 2 + ((v + u) * x) ^ 2 := by
    have e : p j - p i = (p j - o) - (p i - o) := by abel
    have ei : p i - o = (ρ * Real.cos (2 * Real.pi * k i / m) - u * Real.sin (2 * Real.pi * k i / m)) • b₁ +
        (ρ * Real.sin (2 * Real.pi * k i / m) + u * Real.cos (2 * Real.pi * k i / m)) • b₂ := by
      rw [h.sub_o]; unfold EqPhase.fi EqPhase.ta; module
    have ej : p j - o = (ρ * Real.cos (2 * Real.pi * k j / m) - v * Real.sin (2 * Real.pi * k j / m)) • b₁ +
        (ρ * Real.sin (2 * Real.pi * k j / m) + v * Real.cos (2 * Real.pi * k j / m)) • b₂ := by
      rw [h.sub_o]; unfold EqPhase.fi EqPhase.ta; module
    rw [show 2 * Real.pi * ((k j - k i : ℤ) : ℝ) / m =
      2 * Real.pi * k j / m - 2 * Real.pi * k i / m by push_cast; ring] at hc hs
    rw [Real.cos_sub] at hc
    rw [Real.sin_sub] at hs
    have si := Real.sin_sq_add_cos_sq (2 * Real.pi * k i / m)
    have sj := Real.sin_sq_add_cos_sq (2 * Real.pi * k j / m)
    rw [e, ei, ej]
    rw [show ∀ a b c d : ℝ, a • b₁ + b • b₂ - (c • b₁ + d • b₂) = (a - c) • b₁ + (b - d) • b₂ from
      fun a b c d => by module, h.on.nsq]
    set ci := Real.cos (2 * Real.pi * k i / m)
    set si' := Real.sin (2 * Real.pi * k i / m)
    set cj := Real.cos (2 * Real.pi * k j / m)
    set sj' := Real.sin (2 * Real.pi * k j / m)
    linear_combination (ρ ^ 2 + u ^ 2) * si + (ρ ^ 2 + v ^ 2) * sj - 2 * (ρ ^ 2 + u * v) * hc +
      2 * ρ * (v - u) * hs - (v - u) ^ 2 * h1
  have h2 : |(v - u) * y| ≤ 2 * EqPhase.half m ρ * |y| := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have := abs_sub v u
    have := h.sw i; have := h.sw j
    linarith
  have h3 : 2 * EqPhase.half m ρ ≤ |2 * ρ * x + (v - u) * y| := by
    have h4 : |2 * ρ * x| = 2 * ρ * |x| := by
      rw [abs_mul, abs_of_pos (by linarith [h.hρ] : (0:ℝ) < 2 * ρ)]
    have h5 := abs_sub_abs_le_abs_sub (2 * ρ * x) (-((v - u) * y))
    rw [abs_neg, sub_neg_eq_add] at h5
    linarith
  have h6 : (2 * EqPhase.half m ρ) ^ 2 ≤ ‖p j - p i‖ ^ 2 := by
    rw [hn, ← sq_abs (2 * ρ * x + (v - u) * y)]
    nlinarith [sq_nonneg ((v + u) * x)]
  exact (sq_le_sq₀ (by linarith) (norm_nonneg _)).mp h6

/-- The vector from a robot to the other robot of its edge. -/
theorem EqPhase.Bi.partner {N : ℕ} {p : Config N} {m : ℕ} {o b₁ b₂ : P} {ρ : ℝ}
    {k : Fin N → ℤ} {s w : Fin N → ℝ} (h : EqPhase.Bi p m o b₁ b₂ ρ k s w) {i j : Fin N} (hij : j ≠ i)
    (hd : (m : ℤ) ∣ k j - k i) :
    p j - p i = (-(w j + w i)) • (s i • EqPhase.ta m b₁ b₂ (k i)) := by
  have hs : s j = - s i := by
    rcases h.hs i with a | a <;> rcases h.hs j with b | b
    · exact absurd (h.inj j i (b.trans a.symm) hd) hij
    · rw [a, b]
    · rw [a, b]; norm_num
    · exact absurd (h.inj j i (b.trans a.symm) hd) hij
  obtain ⟨e1, e2⟩ := EqPhase.per h.hm b₁ b₂ hd
  rw [h.pos i, h.pos j, e1, e2, hs]; module

/-- The robots are on distinct points. -/
theorem EqPhase.Bi.inj' {N : ℕ} {p : Config N} {m : ℕ} {o b₁ b₂ : P} {ρ : ℝ}
    {k : Fin N → ℤ} {s w : Fin N → ℝ} (h : EqPhase.Bi p m o b₁ b₂ ρ k s w) : Function.Injective p := by
  intro j i hp
  by_contra hij
  by_cases hd : (m : ℤ) ∣ k j - k i
  · have h1 := h.partner hij hd
    have h2 : inner ℝ (EqPhase.ta m b₁ b₂ (k i)) (EqPhase.ta m b₁ b₂ (k i)) = (1 : ℝ) := by
      unfold EqPhase.ta
      rw [h.on.inn]; nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * k i / m)]
    rw [hp, sub_self, smul_smul] at h1
    rcases smul_eq_zero.mp h1.symm with h3 | h3
    · have := h.w0 i; have := h.w0 j
      rcases h.hs i with a | a <;> rw [a] at h3 <;> linarith
    · rw [h3, inner_zero_left] at h2; norm_num at h2
  · have h1 := h.off_edge j (k i) hd
    rw [hp, h.on_edge i (k i) (by simp)] at h1
    exact lt_irrefl _ h1

/-! ## Part 3: the view determines the target -/

/-- **The local form** of the pairs, seen from a robot at `0` that has not reached its vertex: the
supporting lines of the point set `S`, the partner `q`, and the target `y`. -/
def EqPhase.NF (S : Finset P) (y : P) : Prop :=
  ∃ (m : ℕ) (o b₁ b₂ : P) (ρ u c : ℝ), 3 ≤ m ∧ S.card = 2 * m ∧ 0 < ρ ∧ EqPhase.ON b₁ b₂ ∧
    o + ρ • b₁ + u • b₂ = 0 ∧ 0 < c ∧ c < 2 * EqPhase.half m ρ ∧ (-c) • b₂ ∈ S ∧
    (∀ x ∈ S, x ≠ 0 → x ≠ (-c) • b₂ → 2 * EqPhase.half m ρ ≤ ‖x‖) ∧
    (∀ j, ∀ x ∈ S, inner ℝ (x - o) (EqPhase.fi m b₁ b₂ j) ≤ ρ) ∧
    (∀ j, ∃ x ∈ S, inner ℝ (x - o) (EqPhase.fi m b₁ b₂ j) = ρ) ∧
    (∃ x ∈ S, inner ℝ x b₁ < 0) ∧ y = (EqPhase.half m ρ - u) • b₂

/-- The second axis is a unit vector. -/
theorem EqPhase.ON.norm₂ {b₁ b₂ : P} (h : EqPhase.ON b₁ b₂) : ‖b₂‖ = 1 := by
  have h1 := h.2.1
  rw [real_inner_self_eq_norm_sq] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1

/-- In the plane the second axis determines the first one up to its sign. -/
theorem EqPhase.ON.axis {b₁ b₁' b₂ : P} (h : EqPhase.ON b₁ b₂) (h' : EqPhase.ON b₁' b₂) :
    b₁' = b₁ ∨ b₁' = -b₁ := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', -, h3'⟩ := h'
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at h1 h2 h3 h1' h3'
  set a := b₁.ofLp 0; set b := b₁.ofLp 1
  set c := b₂.ofLp 0; set d := b₂.ofLp 1
  set a' := b₁'.ofLp 0; set b' := b₁'.ofLp 1
  have ha : a = (a * d - b * c) * d := by linear_combination c * h3 - a * h2
  have hb : b = -((a * d - b * c) * c) := by linear_combination d * h3 - b * h2
  have ha' : a' = (a' * d - b' * c) * d := by linear_combination c * h3' - a' * h2
  have hb' : b' = -((a' * d - b' * c) * c) := by linear_combination d * h3' - b' * h2
  have e : (a * d - b * c) ^ 2 = 1 := by
    linear_combination (c * c + d * d) * h1 + h2 - (c * a + d * b) * h3
  have e' : (a' * d - b' * c) ^ 2 = 1 := by
    linear_combination (c * c + d * d) * h1' + h2 - (c * a' + d * b') * h3'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e'.trans e.symm) with q | q
  · left
    ext x; fin_cases x
    · change a' = a; rw [ha', q, ← ha]
    · change b' = b; rw [hb', q, ← hb]
  · right
    ext x; fin_cases x
    · change a' = -a; rw [ha', q, neg_mul, ← ha]
    · change b' = -b; rw [hb', q, neg_mul, ← hb]

/-- **The local form has only one target.** -/
theorem EqPhase.NF.unique {S : Finset P} {y y' : P} (h : EqPhase.NF S y) (h' : EqPhase.NF S y') :
    y = y' := by
  obtain ⟨m, o, b₁, b₂, ρ, u, c, hm, hcard, hρ, hon, ho, hc, hc2, hq, hfar, hle, hat, ⟨z, hz, hzn⟩,
    rfl⟩ := h
  obtain ⟨m', o', b₁', b₂', ρ', u', c', hm', hcard', hρ', hon', ho', hc', hc2', hq', hfar', hle',
    hat', -, rfl⟩ := h'
  obtain rfl : m = m' := by omega
  have n2 := hon.norm₂
  have n2' := hon'.norm₂
  have nq : ‖(-c) • b₂‖ = c := by rw [norm_smul, n2, norm_neg, Real.norm_of_nonneg hc.le, mul_one]
  have nq' : ‖(-c') • b₂'‖ = c' := by
    rw [norm_smul, n2', norm_neg, Real.norm_of_nonneg hc'.le, mul_one]
  have qq : (-c) • b₂ = (-c') • b₂' := by
    by_contra hne
    have h1 := hfar' _ hq (fun h => by rw [h, norm_zero] at nq; exact hc.ne nq) hne
    have h2 := hfar _ hq' (fun h => by rw [h, norm_zero] at nq'; exact hc'.ne nq') (Ne.symm hne)
    rw [nq] at h1; rw [nq'] at h2; linarith
  obtain rfl : c = c' := by rw [← nq, ← nq', qq]
  obtain rfl : b₂ = b₂' := smul_right_injective P (neg_ne_zero.mpr hc.ne') qq
  have f0 : ∀ b₁ : P, EqPhase.fi m b₁ b₂ 0 = b₁ := fun b₁ => by simp [EqPhase.fi]
  obtain rfl : b₁' = b₁ := by
    rcases hon.axis hon' with h | h
    · exact h
    · exfalso
      have h1 := hle' 0 z hz
      have e : z - o' = z + ρ' • b₁' + u' • b₂ := by
        rw [eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact ho' : o' + (ρ' • b₁' + u' • b₂) = 0)]
        abel
      rw [f0, e, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hon'.1, real_inner_comm b₁' b₂, hon'.2.2, h, inner_neg_right] at h1
      linarith
  have sup : ∀ j : ℤ, ρ * (1 - Real.cos (2 * Real.pi * j / m)) - u * Real.sin (2 * Real.pi * j / m) =
      ρ' * (1 - Real.cos (2 * Real.pi * j / m)) - u' * Real.sin (2 * Real.pi * j / m) := by
    intro j
    have io : ∀ (o : P) (ρ u : ℝ), o + ρ • b₁' + u • b₂ = 0 → ∀ x : P,
        inner ℝ (x - o) (EqPhase.fi m b₁' b₂ j) = inner ℝ x (EqPhase.fi m b₁' b₂ j) +
          (ρ * Real.cos (2 * Real.pi * j / m) + u * Real.sin (2 * Real.pi * j / m)) := by
      intro o ρ u ho x
      have e : x - o = x + (ρ • b₁' + u • b₂) := by
        rw [eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact ho : o + (ρ • b₁' + u • b₂) = 0)]
        abel
      rw [e, inner_add_left]
      congr 1
      unfold EqPhase.fi
      rw [hon.inn]
    obtain ⟨x, hx, e⟩ := hat j
    obtain ⟨x', hx', e'⟩ := hat' j
    have h1 := hle j x' hx'
    have h2 := hle' j x hx
    rw [io o ρ u ho] at e h1
    rw [io o' ρ' u' ho'] at e' h2
    linarith
  have hnd : ¬ (m : ℤ) ∣ 1 := by
    intro h
    have := Int.le_of_dvd one_pos h
    omega
  obtain ⟨x, y, h1, hcos, hsin, hh, hx⟩ := EqPhase.edge_facts hm hρ hnd
  have s1 := sup 1
  have s2 := sup (-1)
  rw [show 2 * Real.pi * ((-1 : ℤ) : ℝ) / m = -(2 * Real.pi * ((1 : ℤ) : ℝ) / m) by
    push_cast; ring, Real.cos_neg, Real.sin_neg] at s2
  have hx2 : 0 < x ^ 2 := by rw [← sq_abs]; positivity
  have r : ρ = ρ' := by
    rw [hcos, hsin] at s1 s2
    have : (ρ - ρ') * x ^ 2 = 0 := by linear_combination (s1 + s2) / 4
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hx2.ne'
  have hs0 : 0 < Real.sin (2 * Real.pi * ((1 : ℤ) : ℝ) / m) := by
    have hm0 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hπ := Real.pi_pos
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ (by linarith)]; push_cast; nlinarith
  have huu : u = u' := by
    subst r
    have : (u - u') * Real.sin (2 * Real.pi * ((1 : ℤ) : ℝ) / m) = 0 := by linear_combination -s1
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hs0.ne'
  rw [r, huu]

/-- A robot that has not reached its vertex sees the local form, in every frame. -/
theorem EqPhase.Bi.nf {N : ℕ} {p : Config N} {m : ℕ} {o b₁ b₂ : P} {ρ : ℝ} {k : Fin N → ℤ}
    {s w : Fin N → ℝ} (h : EqPhase.Bi p m o b₁ b₂ ρ k s w) (f : Frame) (i : Fin N)
    (hi : w i < EqPhase.half m ρ) :
    EqPhase.NF (EqPhase.view f p i) (EqPhase.L f (EqPhase.tg m o b₁ b₂ ρ k s i - p i)) := by
  classical
  set a := f.scale with ha
  have ha0 : 0 < a := f.scale_pos
  set φ := EqPhase.fi m b₁ b₂ (k i) with hφ
  set τ := EqPhase.ta m b₁ b₂ (k i) with hτ
  have ss : s i * s i = 1 := by rcases h.hs i with e | e <;> rw [e] <;> norm_num
  have cs := Real.sin_sq_add_cos_sq (2 * Real.pi * k i / m)
  have i1 : inner ℝ φ φ = (1 : ℝ) := by
    rw [hφ]; unfold EqPhase.fi; rw [h.on.inn]; linarith
  have i2 : inner ℝ τ τ = (1 : ℝ) := by
    rw [hτ]; unfold EqPhase.ta; rw [h.on.inn]; linarith
  have i3 : inner ℝ φ τ = (0 : ℝ) := by
    rw [hφ, hτ]; unfold EqPhase.fi EqPhase.ta; rw [h.on.inn]; ring
  have hh : EqPhase.half m (a * ρ) = a * EqPhase.half m ρ := by unfold EqPhase.half; ring
  have hfi : ∀ j : ℤ, ∃ j' : ℤ, EqPhase.fi m (a⁻¹ • EqPhase.L f φ) ((a⁻¹ * s i) • EqPhase.L f τ) j =
      a⁻¹ • EqPhase.L f (EqPhase.fi m b₁ b₂ j') := by
    intro j
    rcases h.hs i with e | e
    · refine ⟨k i + j, ?_⟩
      rw [hφ, hτ, e]
      unfold EqPhase.fi EqPhase.ta
      rw [show 2 * Real.pi * ((k i + j : ℤ) : ℝ) / m =
        2 * Real.pi * k i / m + 2 * Real.pi * j / m by push_cast; ring, Real.cos_add, Real.sin_add]
      simp only [map_add, map_smul]
      module
    · refine ⟨k i - j, ?_⟩
      rw [hφ, hτ, e]
      unfold EqPhase.fi EqPhase.ta
      rw [show 2 * Real.pi * ((k i - j : ℤ) : ℝ) / m =
        2 * Real.pi * k i / m - 2 * Real.pi * j / m by push_cast; ring, Real.cos_sub, Real.sin_sub]
      simp only [map_add, map_smul]
      module
  have hin : ∀ (l : Fin N) (v : P), inner ℝ (EqPhase.L f (p l - p i) - EqPhase.L f (o - p i))
      (a⁻¹ • EqPhase.L f v) = a * inner ℝ (p l - o) v := by
    intro l v
    rw [← map_sub, real_inner_smul_right, EqPhase.inner_L]
    rw [show p l - p i - (o - p i) = p l - o by abel, ← ha]
    field_simp
  have hmem : ∀ l, EqPhase.L f (p l - p i) ∈ EqPhase.view f p i := fun l =>
    Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
  obtain ⟨l, hl1, hl2⟩ := h.surj (k i) (-s i) (by
    rcases h.hs i with e | e <;> rw [e] <;> norm_num)
  have hli : l ≠ i := by
    rintro rfl
    rcases h.hs l with e | e <;> rw [e] at hl1 <;> norm_num at hl1
  have hq : EqPhase.L f (p l - p i) = (-(a * (w l + w i))) • ((a⁻¹ * s i) • EqPhase.L f τ) := by
    rw [h.partner hli hl2, map_smul, map_smul, ← hτ, smul_smul, smul_smul]
    congr 1; field_simp
  have hinj : Function.Injective fun j => EqPhase.L f (p j - p i) := by
    intro x y hxy
    have h1 : glo f (EqPhase.L f (p x - p i)) = glo f (EqPhase.L f (p y - p i)) := congrArg _ hxy
    rw [EqPhase.glo_L, EqPhase.glo_L] at h1
    exact h.inj' (sub_left_injective h1)
  refine ⟨m, EqPhase.L f (o - p i), a⁻¹ • EqPhase.L f φ, (a⁻¹ * s i) • EqPhase.L f τ, a * ρ,
    a * w i, a * (w l + w i), h.hm, ?_, mul_pos ha0 h.hρ, ⟨?_, ?_, ?_⟩, ?_,
    mul_pos ha0 (add_pos (h.w0 l) (h.w0 i)), ?_, hq ▸ hmem l, ?_, ?_, ?_, ?_, ?_⟩
  · rw [EqPhase.view, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      h.card]
  · rw [real_inner_smul_left, real_inner_smul_right, EqPhase.inner_L, i1, ← ha]; field_simp
  · rw [real_inner_smul_left, real_inner_smul_right, EqPhase.inner_L, i2, ← ha]
    field_simp; linarith
  · rw [real_inner_smul_left, real_inner_smul_right, EqPhase.inner_L, i3]; ring
  · rw [smul_smul, smul_smul, show a * ρ * a⁻¹ = ρ by field_simp,
      show a * w i * (a⁻¹ * s i) = s i * w i by field_simp, ← map_smul, ← map_smul, ← map_add,
      ← map_add]
    have : o - p i + ρ • φ + (s i * w i) • τ = 0 := by rw [h.pos i]; abel
    rw [this, map_zero]
  · rw [hh]
    have := h.wh l
    nlinarith
  · intro x hx hx0 hxq
    obtain ⟨l', -, rfl⟩ := Finset.mem_image.mp hx
    rw [hh, EqPhase.norm_L, ← ha]
    have hd : ¬ (m : ℤ) ∣ k l' - k i := by
      intro hd
      by_cases he : s l' = s i
      · exact hx0 (by rw [h.inj l' i he hd, sub_self, map_zero])
      · have : s l' = s l := by
          rw [hl1]
          rcases h.hs l' with e | e <;> rcases h.hs i with e' | e' <;> rw [e, e'] at he ⊢ <;>
            first | exact absurd rfl he | norm_num
        exact hxq (by rw [← hq, h.inj l' l this (by have := dvd_sub hd hl2; simpa using this)])
    have := mul_le_mul_of_nonneg_left (h.far i l' hd) ha0.le
    linarith
  · intro j x hx
    obtain ⟨l', -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j', e⟩ := hfi j
    rw [e, hin]
    exact mul_le_mul_of_nonneg_left (h.le_edge l' j') ha0.le
  · intro j
    obtain ⟨j', e⟩ := hfi j
    obtain ⟨l', -, hl'⟩ := h.surj j' 1 (Or.inl rfl)
    exact ⟨_, hmem l', by rw [e, hin, h.on_edge l' j' hl']⟩
  · obtain ⟨l', -, hl'⟩ := h.surj (k i + 1) 1 (Or.inl rfl)
    refine ⟨_, hmem l', ?_⟩
    have hd : ¬ (m : ℤ) ∣ k l' - k i := by
      intro hd
      have h1 := dvd_sub hd hl'
      rw [show k l' - k i - (k l' - (k i + 1)) = 1 by ring] at h1
      have := Int.le_of_dvd one_pos h1
      have := h.hm
      omega
    have h1 := h.off_edge l' (k i) hd
    have h2 := h.on_edge i (k i) (by simp)
    rw [real_inner_smul_right, EqPhase.inner_L, show p l' - p i = (p l' - o) - (p i - o) by abel,
      inner_sub_left, h2, ← ha]
    have h3 : 0 < a⁻¹ * a ^ 2 := by positivity
    rw [← mul_assoc]
    exact mul_neg_of_pos_of_neg h3 (by linarith)
  · rw [smul_smul, hh, show (a * EqPhase.half m ρ - a * w i) * (a⁻¹ * s i) =
      s i * EqPhase.half m ρ - s i * w i by field_simp, ← map_smul]
    congr 1
    rw [h.pos i, EqPhase.tg]
    module

/-- Distances in a regular polygon. -/
theorem EqPhase.ngon_dist {n : ℕ} (o : P) (r θ : ℝ) (i j : Fin n) :
    ‖Specs.ngonVertex o r θ j - Specs.ngonVertex o r θ i‖ ^ 2 =
      2 * r ^ 2 * (1 - Real.cos (2 * Real.pi * ((j : ℤ) - (i : ℤ) : ℤ) / n)) := by
  rw [show 2 * Real.pi * (((j : ℤ) - (i : ℤ) : ℤ) : ℝ) / n =
    (θ + 2 * Real.pi * j / n) - (θ + 2 * Real.pi * i / n) by push_cast; ring, Real.cos_sub,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Specs.ngonVertex, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.add_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (θ + 2 * Real.pi * j / n) +
    r ^ 2 * Real.sin_sq_add_cos_sq (θ + 2 * Real.pi * i / n)

/-- A robot of a regular polygon does not see the local form: its nearest robot is not unique. -/
theorem EqPhase.no_nf {n : ℕ} (hn : 5 ≤ n) {c : Config n} (hc : IsRegularPolygon c) (f : Frame)
    (i : Fin n) (y : P) : ¬ EqPhase.NF (EqPhase.view f c i) y := by
  classical
  rintro ⟨m, o, b₁, b₂, ρ, u, q, -, -, -, hon, -, hq, hq2, hqS, hfar, -⟩
  obtain ⟨O, r, θ, σ, hr, hv⟩ := hc
  have hcinj := isRegularPolygon_injective ⟨O, r, θ, σ, hr, hv⟩
  have n2 := hon.norm₂
  have nq : ‖(-q) • b₂‖ = q := by rw [norm_smul, n2, norm_neg, Real.norm_of_nonneg hq.le, mul_one]
  obtain ⟨l, -, hl⟩ := Finset.mem_image.mp hqS
  have a0 := f.scale_pos
  have hD : ∀ j, ‖c j - c i‖ ^ 2 = 2 * r ^ 2 *
      (1 - Real.cos (2 * Real.pi * (((σ.symm j : Fin n) : ℤ) - ((σ.symm i : Fin n) : ℤ) : ℤ) / n)) := by
    intro j
    rw [← EqPhase.ngon_dist O r θ, ← hv, ← hv]; simp
  set I := σ.symm i with hI
  have hli : l ≠ i := by
    rintro rfl
    simp only [sub_self, map_zero] at hl
    rw [← hl, norm_zero] at nq
    exact hq.ne nq
  -- the two neighbours
  have nb : ∀ e : ℤ, e = 1 ∨ e = -1 → ∃ j, j ≠ i ∧ ((n : ℤ) ∣ ((σ.symm j : Fin n) : ℤ) - (I : ℤ) - e) ∧
      ‖c j - c i‖ ≤ ‖c l - c i‖ := by
    intro e he
    have hnz : (0 : ℤ) < n := by omega
    have hb0 := Int.emod_nonneg ((I : ℤ) + e) hnz.ne'
    have hb1 := Int.emod_lt_of_pos ((I : ℤ) + e) hnz
    let J : Fin n := ⟨(((I : ℤ) + e) % n).toNat, by omega⟩
    have hJ : ((J : Fin n) : ℤ) = ((I : ℤ) + e) % n := by simp [J, Int.toNat_of_nonneg hb0]
    have hdv : (n : ℤ) ∣ (J : ℤ) - (I : ℤ) - e := by
      rw [hJ, show ((I : ℤ) + e) % n - I - e = -(((I : ℤ) + e) - ((I : ℤ) + e) % n) by ring]
      exact (Int.dvd_self_sub_emod).neg_right
    refine ⟨σ J, ?_, by simpa using hdv, ?_⟩
    · intro h
      have h1 : J = I := by rw [hI, ← h]; simp
      rw [h1, sub_self, zero_sub] at hdv
      have := Int.le_of_dvd one_pos (by rcases he with rfl | rfl <;> simpa using hdv)
      omega
    · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [hD, hD]
      have h1 : Real.cos (2 * Real.pi * (((σ.symm (σ J) : Fin n) : ℤ) - (I : ℤ) : ℤ) / n) =
          Real.cos (2 * Real.pi / n) := by
        obtain ⟨t, ht⟩ := hdv
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        have h2 : (((σ.symm (σ J) : Fin n) : ℤ) - (I : ℤ) : ℤ) = e + n * t := by
          simp only [Equiv.symm_apply_apply]; linarith
        rw [h2, show 2 * Real.pi * ((e + n * t : ℤ) : ℝ) / n = 2 * Real.pi * e / n + t * (2 * Real.pi) by
          push_cast; field_simp, Real.cos_add_int_mul_two_pi]
        rcases he with rfl | rfl
        · simp
        · rw [← Real.cos_neg]; congr 1; push_cast; ring
      rw [h1]
      have h2 := EqPhase.cos_le (q := n) (by omega)
        (d := ((σ.symm l : Fin n) : ℤ) - (I : ℤ)) (by
          rintro ⟨t, ht⟩
          have b1 := (σ.symm l).isLt
          have b2 := I.isLt
          have t0 : t = 0 := by
            have hnn : (0 : ℤ) < n := by omega
            have u1 : n * t < n * 1 := by omega
            have u2 : n * (-1) < n * t := by omega
            have := lt_of_mul_lt_mul_left u1 hnn.le
            have := lt_of_mul_lt_mul_left u2 hnn.le
            omega
          rw [t0, mul_zero] at ht
          apply hli
          have : σ.symm l = σ.symm i := Fin.ext (by omega)
          exact σ.symm.injective this)
      have : 0 < 2 * r ^ 2 := by positivity
      nlinarith
  have eqq : ∀ j, j ≠ i → ‖c j - c i‖ ≤ ‖c l - c i‖ → j = l := by
    intro j hji hle
    by_contra hjl
    have h1 := hfar (EqPhase.L f (c j - c i)) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      (by
        intro h0
        have h1 := congrArg norm h0
        rw [EqPhase.norm_L, norm_zero] at h1
        rcases mul_eq_zero.mp h1 with h | h
        · exact a0.ne' h
        · exact hji (hcinj (sub_eq_zero.mp (norm_eq_zero.mp h))))
      (by
        rw [← hl]
        intro h0
        have h1 := congrArg (glo f) h0
        simp only [EqPhase.glo_L] at h1
        exact hjl (hcinj (sub_left_injective h1)))
    have h2 : ‖EqPhase.L f (c l - c i)‖ = q := by rw [hl, nq]
    rw [EqPhase.norm_L] at h1 h2
    have := mul_le_mul_of_nonneg_left hle a0.le
    linarith
  obtain ⟨j, hj, hj1, hj2⟩ := nb 1 (Or.inl rfl)
  obtain ⟨j', hj', hj1', hj2'⟩ := nb (-1) (Or.inr rfl)
  rw [eqq j hj hj2] at hj1
  rw [eqq j' hj' hj2'] at hj1'
  have h1 := dvd_sub hj1' hj1
  rw [show ∀ x y : ℤ, x - y - -1 - (x - y - 1) = 2 by intros; ring] at h1
  have := Int.le_of_dvd two_pos h1
  omega

/-! ## Part 4: which sets on a circle have only equivalent points -/

/-- The point of the circle `(o, r)` at the angle `t`. -/
noncomputable def EqPhase.Z (o : P) (r t : ℝ) : P := o + !₂[r * Real.cos t, r * Real.sin t]

/-- The squared distance of two points of a circle. -/
theorem EqPhase.Z_dist (o : P) (r s t : ℝ) :
    dist (EqPhase.Z o r s) (EqPhase.Z o r t) ^ 2 = 2 * r ^ 2 * (1 - Real.cos (s - t)) := by
  rw [dist_eq_norm, Real.cos_sub, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [EqPhase.Z, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.add_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq s + r ^ 2 * Real.sin_sq_add_cos_sq t

/-- Every point of a circle has an angle in `(-π, π]`. -/
theorem EqPhase.exists_angle {o x : P} {r : ℝ} (hx : dist x o = r) :
    ∃ t, -Real.pi < t ∧ t ≤ Real.pi ∧ x = EqPhase.Z o r t := by
  set z : ℂ := ⟨(x - o).ofLp 0, (x - o).ofLp 1⟩ with hz
  have hn : ‖z‖ = r := by
    rw [← hx, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def,
      Complex.normSq_apply]
    simp only [hz, Real.norm_eq_abs, sq_abs]
    congr 1; ring
  refine ⟨z.arg, Complex.neg_pi_lt_arg z, Complex.arg_le_pi z, ?_⟩
  have h1 := Complex.norm_mul_cos_arg z
  have h2 := Complex.norm_mul_sin_arg z
  rw [hn] at h1 h2
  ext k
  fin_cases k
  · change x.ofLp 0 = o.ofLp 0 + r * Real.cos z.arg
    rw [h1]; simp [hz]
  · change x.ofLp 1 = o.ofLp 1 + r * Real.sin z.arg
    rw [h2]; simp [hz]

/-- The angles after `q` rounds of the circle. -/
theorem EqPhase.per_int {n : ℕ} {θ : ℤ → ℝ} (hper : ∀ k, θ (k + n) = θ k + 2 * Real.pi) (k q : ℤ) :
    θ (k + n * q) = θ k + q * (2 * Real.pi) := by
  induction q using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show k + (n : ℤ) * (i + 1) = k + n * i + n by ring, hper, ih]; push_cast; ring
  | pred i ih =>
    have := hper (k + n * (-i - 1))
    rw [show k + (n : ℤ) * (-i - 1) + n = k + n * -i by ring, ih] at this
    push_cast at this ⊢; linarith

/-- **The robots of a circle in the order of their angles.** -/
theorem EqPhase.enum {n : ℕ} (hn : 0 < n) {c : Config n} (hc : Function.Injective c) {o : P} {r : ℝ}
    (hr : ∀ i, dist (c i) o = r) : ∃ (θ : ℤ → ℝ) (a : Fin n → ℤ), StrictMono θ ∧
      (∀ k, θ (k + n) = θ k + 2 * Real.pi) ∧ (∀ i, c i = EqPhase.Z o r (θ (a i))) ∧
      (∀ k, ∃ i, (n : ℤ) ∣ a i - k) ∧ ∀ i j, (n : ℤ) ∣ a i - a j → i = j := by
  classical
  choose t ht0 ht1 ht using fun i => EqPhase.exists_angle (hr i)
  have tinj : Function.Injective t := fun i j h => hc (by rw [ht i, ht j, h])
  have hA : (Finset.univ.image t).card = n := by
    rw [Finset.card_image_of_injective _ tinj, Finset.card_univ, Fintype.card_fin]
  let emb := (Finset.univ.image t).orderEmbOfFin hA
  have hmem : ∀ e, ∃ i, t i = emb e := fun e => by
    have := Finset.orderEmbOfFin_mem (Finset.univ.image t) hA e
    obtain ⟨i, -, h⟩ := Finset.mem_image.mp this
    exact ⟨i, h⟩
  have hsur : ∀ i, ∃ e, emb e = t i := fun i => by
    have h : t i ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact h
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  have hlt : ∀ k : ℤ, (k % n).toNat < n := fun k => by
    have := Int.emod_nonneg k hnz.ne'; have := Int.emod_lt_of_pos k hnz; omega
  let θ : ℤ → ℝ := fun k => emb ⟨(k % n).toNat, hlt k⟩ + (k / n : ℤ) * (2 * Real.pi)
  have hθ : ∀ (e : Fin n) (q : ℤ), θ (e + n * q) = emb e + q * (2 * Real.pi) := by
    intro e q
    have h1 : ((e : ℤ) + n * q) % n = e := by
      rw [Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by omega) (by omega)
    have h2 : ((e : ℤ) + n * q) / n = q := by
      rw [Int.add_mul_ediv_left _ _ hnz.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    simp only [θ]
    rw [h2]
    have h3 : (⟨(((e : ℤ) + n * q) % n).toNat, hlt _⟩ : Fin n) = e := Fin.ext (by simp [h1])
    rw [h3]
  have hdec : ∀ k : ℤ, ∃ (e : Fin n) (q : ℤ), k = e + n * q := fun k =>
    ⟨⟨(k % n).toNat, hlt k⟩, k / n, by
      have := Int.emod_nonneg k hnz.ne'
      have h2 := Int.emod_add_mul_ediv k n
      simp only [Int.toNat_of_nonneg this]; linarith⟩
  choose a' ha' using hsur
  have hpos := Real.pi_pos
  refine ⟨θ, fun i => a' i, strictMono_int_of_lt_succ ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    obtain ⟨e, q, rfl⟩ := hdec k
    by_cases he : (e : ℕ) + 1 < n
    · have h1 := hθ ⟨e + 1, he⟩ q
      rw [show ((e : ℤ) + n * q + 1) = (((⟨e + 1, he⟩ : Fin n) : ℕ) : ℤ) + n * q by push_cast; ring, h1, hθ]
      have := emb.strictMono (show e < ⟨e + 1, he⟩ from Fin.lt_def.mpr (Nat.lt_succ_self _))
      linarith
    · have h1 := hθ ⟨0, hn⟩ (q + 1)
      have h2 : (n : ℤ) = e + 1 := by have := e.isLt; omega
      rw [show ((e : ℤ) + n * q + 1) = (((⟨0, hn⟩ : Fin n) : ℕ) : ℤ) + n * (q + 1) by
        push_cast; linear_combination -h2, h1, hθ]
      obtain ⟨i, hi⟩ := hmem e
      obtain ⟨j, hj⟩ := hmem ⟨0, hn⟩
      have := ht1 i; have := ht0 j
      push_cast; linarith
  · intro k
    obtain ⟨e, q, rfl⟩ := hdec k
    rw [show ((e : ℤ) + n * q + n) = e + n * (q + 1) by ring, hθ, hθ]; push_cast; ring
  · intro i
    have := hθ (a' i) 0
    rw [mul_zero, add_zero] at this
    rw [this, ha', ht i]; simp
  · intro k
    obtain ⟨e, q, rfl⟩ := hdec k
    obtain ⟨i, hi⟩ := hmem e
    refine ⟨i, ?_⟩
    have : a' i = e := emb.injective ((ha' i).trans hi)
    exact ⟨-q, by simp only [this]; ring⟩
  · rintro i j ⟨t', h⟩
    change ((a' i : ℕ) : ℤ) - ((a' j : ℕ) : ℤ) = n * t' at h
    have b1 := (a' i).isLt
    have b2 := (a' j).isLt
    have t0 : t' = 0 := by
      have u1 : n * t' < n * 1 := by omega
      have u2 : n * (-1) < n * t' := by omega
      have := lt_of_mul_lt_mul_left u1 hnz.le
      have := lt_of_mul_lt_mul_left u2 hnz.le
      omega
    rw [t0, mul_zero] at h
    have : a' i = a' j := Fin.ext (by omega)
    exact tinj (by rw [← ha' i, ← ha' j, this])

/-- Two angles in `(0, 2π)` with one cosine are equal or add up to `2π`. -/
theorem EqPhase.cos_two {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 2 * Real.pi) (hy0 : 0 < y)
    (hy1 : y < 2 * Real.pi) (h : Real.cos x = Real.cos y) : x = y ∨ x = 2 * Real.pi - y := by
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp h
  · left
    have hπ := Real.pi_pos
    have h1 : (k : ℝ) < 1 := by nlinarith
    have h2 : (-1 : ℝ) < k := by nlinarith
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    have : k = 0 := by omega
    subst this; simp at hk; linarith
  · right
    have hπ := Real.pi_pos
    have h1 : (k : ℝ) < 2 := by nlinarith
    have h2 : (0 : ℝ) < k := by nlinarith
    have h1' : k < 2 := by exact_mod_cast h1
    have h2' : 0 < k := by exact_mod_cast h2
    have : k = 1 := by omega
    subst this; push_cast at hk; linarith

/-- A function on the integers with constant steps is linear. -/
theorem EqPhase.arith {f : ℤ → ℝ} {δ : ℝ} (h : ∀ j, f (j + 1) = f j + δ) (j : ℤ) :
    f j = f 0 + j * δ := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih => rw [h, ih]; push_cast; ring
  | pred i ih =>
    have := h (-i - 1)
    rw [sub_add_cancel, ih] at this
    push_cast at this ⊢; linarith

/-- **The gaps of a set with equivalent points** are all equal, or they alternate. -/
theorem EqPhase.gaps {n : ℕ} (hn : 5 ≤ n) {θ : ℤ → ℝ} (hmono : StrictMono θ)
    (hper : ∀ k, θ (k + n) = θ k + 2 * Real.pi)
    (hE : ∀ k l d₁ d₂ : ℤ, 0 < d₁ → d₁ < n → 0 < d₂ → d₂ < n → d₁ ≠ d₂ →
      ∃ e₁ e₂ : ℤ, 0 < e₁ ∧ e₁ < n ∧ 0 < e₂ ∧ e₂ < n ∧ e₁ ≠ e₂ ∧
        Real.cos (θ (l + e₁) - θ l) = Real.cos (θ (k + d₁) - θ k) ∧
        Real.cos (θ (l + e₂) - θ l) = Real.cos (θ (k + d₂) - θ k)) :
    (∀ k : ℤ, θ k = θ 0 + 2 * Real.pi * k / n) ∨
      ∃ (m : ℕ) (k₀ : ℤ) (α : ℝ), n = 2 * m ∧ 0 < α ∧ α < Real.pi / m ∧
        ∀ j : ℤ, θ (k₀ + 2 * j) = θ k₀ + 2 * Real.pi * j / m ∧
          θ (k₀ + 2 * j + 1) = θ k₀ + 2 * Real.pi * j / m + α := by
  classical
  have hπ := Real.pi_pos
  have hnz : (0 : ℤ) < n := by omega
  have D0 : ∀ l d : ℤ, 0 < d → 0 < θ (l + d) - θ l := fun l d hd =>
    sub_pos.mpr (hmono (by omega))
  have D1 : ∀ l d : ℤ, d < n → θ (l + d) - θ l < 2 * Real.pi := fun l d hd => by
    have := hmono (show l + d < l + n by omega)
    rw [hper] at this; linarith
  -- one distance realised at `l`, on one side or on the other
  have two : ∀ (l e : ℤ) (y : ℝ), 0 < e → e < n → 0 < y → y < 2 * Real.pi →
      Real.cos (θ (l + e) - θ l) = Real.cos y →
      θ (l + e) - θ l = y ∨ θ l - θ (l + e - n) = y := by
    intro l e y h0 h1 hy0 hy1 h
    rcases EqPhase.cos_two (D0 l e h0) (D1 l e h1) hy0 hy1 h with h | h
    · exact Or.inl h
    · right
      have := hper (l + e - n)
      rw [sub_add_cancel] at this; linarith
  set g : ℤ → ℝ := fun k => θ (k + 1) - θ k with hg
  have g0 : ∀ k, 0 < g k := fun k => D0 k 1 one_pos
  have gper : ∀ k q : ℤ, g (k + n * q) = g k := fun k q => by
    simp only [hg]
    rw [show k + (n : ℤ) * q + 1 = k + 1 + n * q by ring, EqPhase.per_int hper, EqPhase.per_int hper]
    ring
  have gmod : ∀ k : ℤ, g k = g ((k % n).toNat : ℤ) := fun k => by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg k hnz.ne'), ← gper (k % n) (k / n),
      Int.emod_add_mul_ediv]
  have hrange : ∀ k : ℤ, (k % n).toNat ∈ Finset.range n := fun k => by
    have := Int.emod_nonneg k hnz.ne'; have := Int.emod_lt_of_pos k hnz
    rw [Finset.mem_range]; omega
  obtain ⟨k0, -, hk0⟩ := Finset.exists_min_image (Finset.range n) (fun k => g (k : ℤ))
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  set α := g (k0 : ℤ) with hα
  have hmin : ∀ k, α ≤ g k := fun k => by rw [gmod k]; exact hk0 _ (hrange k)
  by_cases hall : ∀ k, g k = α
  · left
    have h1 := EqPhase.arith (f := θ) (δ := α) (fun j => by have := hall j; simp only [hg] at this; linarith)
    have h2 := hper 0
    rw [zero_add, h1 n] at h2
    push_cast at h2
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    intro k
    rw [h1 k, show α = 2 * Real.pi / n by field_simp; linarith]; ring
  right
  push Not at hall
  obtain ⟨c0, hc0⟩ := hall
  obtain ⟨c1, hc1m, hc1⟩ := Finset.exists_min_image ((Finset.range n).filter fun k : ℕ => g (k : ℤ) ≠ α)
    (fun k => g (k : ℤ)) ⟨(c0 % n).toNat, Finset.mem_filter.mpr ⟨hrange c0, by rw [← gmod]; exact hc0⟩⟩
  set β := g (c1 : ℤ) with hβ
  have hβα : α < β := lt_of_le_of_ne (hmin _) (Ne.symm (Finset.mem_filter.mp hc1m).2)
  have hmin2 : ∀ k, g k ≠ α → β ≤ g k := fun k hk => by
    rw [gmod k]; exact hc1 _ (Finset.mem_filter.mpr ⟨hrange k, by rw [← gmod]; exact hk⟩)
  have small : ∀ k, g k < β → g k = α := fun k hk => by
    by_contra h; exact absurd (hmin2 k h) (not_le.mpr hk)
  have mono' : ∀ {x y : ℤ}, x ≤ y → θ x ≤ θ y := fun h => hmono.monotone h
  have A : ∀ l, g l = α ∨ g (l - 1) = α := by
    intro l
    obtain ⟨e, -, h0, h1, -, -, -, h, -⟩ := hE k0 l 1 2 (by omega) (by omega) (by omega) (by omega)
      (by omega)
    rcases two l e α h0 h1 (g0 _) (D1 _ 1 (by omega)) h with h | h
    · left
      refine le_antisymm ?_ (hmin l)
      have := mono' (show l + 1 ≤ l + e by omega)
      simp only [hg]; linarith
    · right
      refine le_antisymm ?_ (hmin _)
      have := mono' (show l + e - n ≤ l - 1 by omega)
      simp only [hg, sub_add_cancel]; linarith
  have B : ∀ l, ¬ (g l = α ∧ g (l - 1) = α) := by
    rintro l ⟨h1, h2⟩
    obtain ⟨e₁, e₂, a0, a1, b0, b1, hne, h3, h4⟩ := hE l c1 1 (n - 1) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have h4' : Real.cos (θ (l + (n - 1)) - θ l) = Real.cos α := by
      rw [show l + ((n : ℤ) - 1) = l - 1 + n by ring, hper, ← h2]
      simp only [hg, sub_add_cancel]
      rw [← Real.cos_two_pi_sub]; congr 1; ring
    have h3' : Real.cos (θ (l + 1) - θ l) = Real.cos α := by rw [← h1]
    have αlt : α < 2 * Real.pi := D1 _ 1 (by omega)
    have one : ∀ e : ℤ, 0 < e → e < n → Real.cos (θ (c1 + e) - θ c1) = Real.cos α →
        θ c1 - θ (c1 + e - n) = α := by
      intro e h0 h1 h
      rcases two c1 e α h0 h1 (g0 _) αlt h with h | h
      · have := mono' (show (c1 : ℤ) + 1 ≤ c1 + e by omega)
        have : β ≤ α := by rw [hβ]; simp only [hg]; linarith
        linarith
      · exact h
    have q1 := one e₁ a0 a1 (h3.trans h3')
    have q2 := one e₂ b0 b1 (h4.trans h4')
    have := hmono.injective (show θ (c1 + e₁ - n) = θ (c1 + e₂ - n) by linarith)
    omega
  have C : ∀ l, g l = β ∨ g (l - 1) = β := by
    intro l
    obtain ⟨e, -, h0, h1, -, -, -, h, -⟩ := hE c1 l 1 2 (by omega) (by omega) (by omega) (by omega)
      (by omega)
    rcases two l e β h0 h1 (g0 _) (D1 _ 1 (by omega)) h with h | h
    · left
      by_contra hne
      have he : e ≠ 1 := by rintro rfl; exact hne h
      have u := mono' (show l + 1 + 1 ≤ l + e by omega)
      have g1 := g0 l; have g2 := g0 (l + 1)
      have x1 := small l (by simp only [hg] at *; linarith)
      have x2 := small (l + 1) (by simp only [hg] at *; linarith)
      exact B (l + 1) ⟨x2, by rw [add_sub_cancel_right]; exact x1⟩
    · right
      by_contra hne
      have he : l + e - n ≠ l - 1 := by
        intro he; rw [he] at h; exact hne (by simp only [hg, sub_add_cancel]; exact h)
      have u := mono' (show l + e - n ≤ l - 1 - 1 by omega)
      have g1 := g0 (l - 1); have g2 := g0 (l - 1 - 1)
      have x1 := small (l - 1) (by simp only [hg, sub_add_cancel] at *; linarith)
      have x2 := small (l - 1 - 1) (by simp only [hg, sub_add_cancel] at *; linarith)
      exact B (l - 1) ⟨x1, x2⟩
  have S1 : ∀ l, g l = α → g (l + 1) = β := by
    intro l h
    rcases C (l + 1) with h' | h'
    · exact h'
    · rw [add_sub_cancel_right] at h'; linarith
  have S2 : ∀ l, g l = β → g (l + 1) = α := by
    intro l h
    rcases A (l + 1) with h' | h'
    · exact h'
    · rw [add_sub_cancel_right] at h'; linarith
  have E : ∀ j : ℤ, g (k0 + 2 * j) = α := by
    intro j
    induction j using Int.induction_on with
    | zero => simp [hα]
    | succ i ih =>
      have := S2 _ (S1 _ ih)
      rw [show (k0 : ℤ) + 2 * (i + 1) = k0 + 2 * i + 1 + 1 by ring]; exact this
    | pred i ih =>
      rw [show (k0 : ℤ) + 2 * (-i - 1) = k0 + 2 * -i - 1 - 1 by ring]
      have h1 : g (k0 + 2 * -i - 1) ≠ α := fun h => B _ ⟨ih, h⟩
      exact (A _).resolve_left h1
  have hT : ∀ j : ℤ, θ (k0 + 2 * j) = θ k0 + j * (α + β) := by
    intro j
    have := EqPhase.arith (f := fun j => θ (k0 + 2 * j)) (δ := α + β) (fun j => by
      have h1 := E j
      have h2 := S1 _ h1
      simp only [hg] at h1 h2
      rw [show (k0 : ℤ) + 2 * (j + 1) = k0 + 2 * j + 1 + 1 by ring]; linarith) j
    simpa using this
  rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have h1 := hT m
    rw [show (k0 : ℤ) + 2 * m = k0 + n by omega, hper] at h1
    push_cast at h1
    have hs : α + β = 2 * Real.pi / m := by field_simp; linarith
    refine ⟨m, k0, α, hm, g0 _, ?_, fun j => ?_⟩
    · have : 2 * (Real.pi / m) = α + β := by rw [hs]; ring
      linarith
    · have h2 := hT j
      have h3 := E j
      simp only [hg] at h3
      rw [hs] at h2
      have e : (j : ℝ) * (2 * Real.pi / m) = 2 * Real.pi * j / m := by ring
      rw [e] at h2
      exact ⟨h2, by linarith⟩
  · exfalso
    have h1 := S1 _ (E m)
    rw [show (k0 : ℤ) + 2 * m + 1 = k0 + n * 1 by omega, gper] at h1
    linarith

/-- Equivalent points see the same distances. -/
theorem EqPhase.same_dist {n : ℕ} {c : Config n} (hE : AllEquivalent (pts c)) {o : P} {r : ℝ}
    (hr : 0 < r) (hn : 0 < n) {θ : ℤ → ℝ} {a : Fin n → ℤ} (hmono : StrictMono θ)
    (hper : ∀ k, θ (k + n) = θ k + 2 * Real.pi) (hc : ∀ i, c i = EqPhase.Z o r (θ (a i)))
    (hsur : ∀ k, ∃ i, (n : ℤ) ∣ a i - k) (k l d₁ d₂ : ℤ) (h1 : 0 < d₁) (h1' : d₁ < n) (h2 : 0 < d₂)
    (h2' : d₂ < n) (h12 : d₁ ≠ d₂) :
    ∃ e₁ e₂ : ℤ, 0 < e₁ ∧ e₁ < n ∧ 0 < e₂ ∧ e₂ < n ∧ e₁ ≠ e₂ ∧
      Real.cos (θ (l + e₁) - θ l) = Real.cos (θ (k + d₁) - θ k) ∧
      Real.cos (θ (l + e₂) - θ l) = Real.cos (θ (k + d₂) - θ k) := by
  classical
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  have hZ : ∀ x y : ℤ, (n : ℤ) ∣ x - y → EqPhase.Z o r (θ x) = EqPhase.Z o r (θ y) := by
    rintro x y ⟨q, hq⟩
    rw [show x = y + n * q by linarith, EqPhase.per_int hper]
    unfold EqPhase.Z
    rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have hmem : ∀ x : ℤ, EqPhase.Z o r (θ x) ∈ pts c := fun x => by
    obtain ⟨i, hi⟩ := hsur x
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [hc i, hZ _ _ hi]⟩
  have hex : ∀ x ∈ pts c, ∃ e : ℤ, 0 ≤ e ∧ e < n ∧ x = EqPhase.Z o r (θ (l + e)) := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨(a i - l) % n, Int.emod_nonneg _ hnz.ne', Int.emod_lt_of_pos _ hnz, ?_⟩
    rw [hc i]
    refine hZ _ _ ⟨(a i - l) / n, ?_⟩
    have := Int.emod_add_mul_ediv (a i - l) n
    linarith
  have hr2 : (0 : ℝ) < 2 * r ^ 2 := by positivity
  have hne : ∀ x y : ℤ, x < y → y < x + n → EqPhase.Z o r (θ y) ≠ EqPhase.Z o r (θ x) := by
    intro x y hxy hyx h
    have h3 := EqPhase.Z_dist o r (θ y) (θ x)
    rw [h, dist_self] at h3
    have h4 : Real.cos (θ y - θ x) = 1 := by
      have : 2 * r ^ 2 * (1 - Real.cos (θ y - θ x)) = 0 := by rw [← h3]; ring
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hr2.ne'
      · linarith
    have h5 := hmono hxy
    have h6 := hmono hyx
    rw [hper] at h6
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith)).mp h4
    linarith
  obtain ⟨e, he, hek, hed⟩ := hE _ (hmem k) _ (hmem l)
  obtain ⟨e₁, a0, a1, q1⟩ := hex _ (he _ (hmem (k + d₁)))
  obtain ⟨e₂, b0, b1, q2⟩ := hex _ (he _ (hmem (k + d₂)))
  have cosd : ∀ x y x' y' : ℝ, dist (EqPhase.Z o r x) (EqPhase.Z o r y) =
      dist (EqPhase.Z o r x') (EqPhase.Z o r y') → Real.cos (x - y) = Real.cos (x' - y') := by
    intro x y x' y' h
    have h3 := EqPhase.Z_dist o r x y
    rw [h, EqPhase.Z_dist] at h3
    have := mul_left_cancel₀ hr2.ne' h3
    linarith
  have r1 := hed _ (hmem (k + d₁)) _ (hmem k)
  have r2 := hed _ (hmem (k + d₂)) _ (hmem k)
  have r3 := hed _ (hmem (k + d₁)) _ (hmem (k + d₂))
  rw [q1, hek] at r1
  rw [q2, hek] at r2
  rw [q1, q2] at r3
  have z : ∀ d x : ℤ, 0 < d → d < n → 0 ≤ x → dist (EqPhase.Z o r (θ (l + x))) (EqPhase.Z o r (θ l)) =
      dist (EqPhase.Z o r (θ (k + d))) (EqPhase.Z o r (θ k)) → 0 < x := by
    intro d x hd hd' hx h
    refine lt_of_le_of_ne hx ?_
    rintro rfl
    rw [add_zero, dist_self] at h
    exact hne k (k + d) (by omega) (by omega) (dist_eq_zero.mp h.symm)
  refine ⟨e₁, e₂, z d₁ e₁ h1 h1' a0 r1, a1, z d₂ e₂ h2 h2' b0 r2, b1, ?_, cosd _ _ _ _ r1,
    cosd _ _ _ _ r2⟩
  rintro rfl
  rw [dist_self] at r3
  have r4 := dist_eq_zero.mp r3.symm
  rcases lt_or_gt_of_ne h12 with h | h
  · exact hne (k + d₁) (k + d₂) (by omega) (by omega) r4.symm
  · exact hne (k + d₂) (k + d₁) (by omega) (by omega) r4

/-- Robots at the angles of a regular polygon, one at each. -/
theorem EqPhase.regular_of_angles {n : ℕ} (hn : 0 < n) {c : Config n} {o : P} {r θ : ℝ} (hr : 0 < r)
    (a : Fin n → ℤ) (hc : ∀ i, c i = EqPhase.Z o r (θ + 2 * Real.pi * a i / n))
    (hinj : ∀ i j, (n : ℤ) ∣ a i - a j → i = j) : IsRegularPolygon c := by
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let e : Fin n → Fin n := fun i => ⟨(a i % n).toNat, by
    have := Int.emod_nonneg (a i) hnz.ne'; have := Int.emod_lt_of_pos (a i) hnz; omega⟩
  have he : ∀ i, ((e i : ℕ) : ℤ) = a i % n := fun i =>
    Int.toNat_of_nonneg (Int.emod_nonneg (a i) hnz.ne')
  have hei : Function.Injective e := fun i j h => hinj i j (by
    have h1 : a i % n = a j % n := by rw [← he i, ← he j, h]
    exact Int.ModEq.dvd h1.symm)
  let σ : Fin n ≃ Fin n := (Equiv.ofBijective e (Finite.injective_iff_bijective.mp hei)).symm
  refine ⟨o, r, θ, σ, hr, fun i => ?_⟩
  have h1 : e (σ i) = i := (Equiv.ofBijective e (Finite.injective_iff_bijective.mp hei)).apply_symm_apply i
  have h2 := he (σ i)
  rw [h1] at h2
  have h3 : (a (σ i) : ℝ) = (i : ℕ) + n * (a (σ i) / n : ℤ) := by
    have := Int.emod_add_mul_ediv (a (σ i)) n
    rw [← h2] at this
    exact_mod_cast this.symm
  rw [hc, h3, show θ + 2 * Real.pi * (((i : ℕ) : ℝ) + n * (a (σ i) / n : ℤ)) / n =
    θ + 2 * Real.pi * i / n + (a (σ i) / n : ℤ) * (2 * Real.pi) by field_simp; ring]
  unfold EqPhase.Z Specs.ngonVertex
  rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-! ## Part 5: the two kinds of start, and the theorem -/

/-- The axes at the angle `μ`. -/
noncomputable def EqPhase.ax (μ : ℝ) : P := !₂[Real.cos μ, Real.sin μ]

/-- A point of the edge `j` in polar form. -/
theorem EqPhase.polar (m : ℕ) (o : P) (r μ γ ρ v : ℝ) (j : ℤ) (h1 : r * Real.cos γ = ρ)
    (h2 : r * Real.sin γ = v) :
    o + ρ • EqPhase.fi m (EqPhase.ax μ) (EqPhase.ax (μ + Real.pi / 2)) j +
      v • EqPhase.ta m (EqPhase.ax μ) (EqPhase.ax (μ + Real.pi / 2)) j =
      EqPhase.Z o r (μ + 2 * Real.pi * j / m + γ) := by
  subst h1 h2
  ext x
  fin_cases x
  · simp [EqPhase.fi, EqPhase.ta, EqPhase.ax, EqPhase.Z, Real.cos_add, Real.sin_add]; ring
  · simp [EqPhase.fi, EqPhase.ta, EqPhase.ax, EqPhase.Z, Real.cos_add, Real.sin_add]; ring

/-- **A regular or biangular start**: the robots are the vertices of a regular polygon, or they lie
two by two on alternate edges of one, whose vertices are the targets. -/
theorem EqPhase.classify {n : ℕ} (hn : 5 ≤ n) {c : Config n} (hc : OnCircle n c)
    (hE : AllEquivalent (pts c)) : IsRegularPolygon c ∨
      ∃ (m : ℕ) (o b₁ b₂ : P) (ρ : ℝ) (k : Fin n → ℤ) (s w : Fin n → ℝ),
        EqPhase.Bi c m o b₁ b₂ ρ k s w ∧ (∀ i, w i < EqPhase.half m ρ) ∧
          IsRegularPolygon (EqPhase.tg m o b₁ b₂ ρ k s) := by
  obtain ⟨hinj, o, r, hr, hd⟩ := hc
  obtain ⟨θ, a, hmono, hper, hZ, hsur, hai⟩ := EqPhase.enum (by omega) hinj hd
  have hπ := Real.pi_pos
  rcases EqPhase.gaps hn hmono hper
    (EqPhase.same_dist hE hr (by omega) hmono hper hZ hsur) with h | ⟨m, k₀, α, hm, hα, hα1, h⟩
  · left
    exact EqPhase.regular_of_angles (by omega) hr a (fun i => by rw [hZ i, h (a i)]) hai
  right
  have hm3 : 3 ≤ m := by omega
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hpm : Real.pi / m ≤ Real.pi / 3 := div_le_div_of_nonneg_left hπ.le (by norm_num) hmR
  have he : Real.pi / (2 * m) = Real.pi / m / 2 := by field_simp
  set k : Fin n → ℤ := fun i => (a i - k₀) / 2 with hk
  set s : Fin n → ℝ := fun i => if (a i - k₀) % 2 = 0 then -1 else 1 with hs
  set μ := θ k₀ + α / 2 with hμ
  -- the index of a robot
  have ha : ∀ i, (s i = -1 ∧ a i = k₀ + 2 * k i) ∨ (s i = 1 ∧ a i = k₀ + 2 * k i + 1) := by
    intro i
    by_cases h0 : (a i - k₀) % 2 = 0
    · exact Or.inl ⟨ite_eq_left h0, by simp only [hk]; omega⟩
    · exact Or.inr ⟨ite_eq_right h0, by simp only [hk]; omega⟩
  have hcosα : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsinα : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcose : 0 < Real.cos (Real.pi / (2 * m)) := by
    rw [he]; exact Real.cos_pos_of_mem_Ioo ⟨by have : 0 < Real.pi / m := by positivity
                                               linarith, by linarith⟩
  have hw : r * Real.sin (α / 2) < EqPhase.half m (r * Real.cos (α / 2)) := by
    have h1 : Real.tan (α / 2) < Real.tan (Real.pi / (2 * m)) := by
      rw [he]
      exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ hcosα] at h1
    unfold EqPhase.half
    calc r * Real.sin (α / 2) < r * (Real.tan (Real.pi / (2 * m)) * Real.cos (α / 2)) := by gcongr
      _ = _ := by ring
  refine ⟨m, o, EqPhase.ax μ, EqPhase.ax (μ + Real.pi / 2), r * Real.cos (α / 2), k, s,
    fun _ => r * Real.sin (α / 2), ⟨hm3, hm, mul_pos hr hcosα, ⟨?_, ?_, ?_⟩, ?_,
      fun _ => mul_pos hr hsinα, fun _ => hw.le, ?_, ?_, ?_⟩, fun _ => hw, ?_⟩
  · simp only [EqPhase.ax, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith [Real.sin_sq_add_cos_sq μ]
  · simp only [EqPhase.ax, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith [Real.sin_sq_add_cos_sq (μ + Real.pi / 2)]
  · simp only [EqPhase.ax, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; ring
  · intro i
    rcases ha i with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inr h1
    · exact Or.inl h1
  · intro i
    rcases ha i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [EqPhase.polar m o r μ (-(α / 2)) _ _ (k i) (by rw [Real.cos_neg])
        (by rw [Real.sin_neg, h1]; ring), hZ i, h2, (h (k i)).1]
      congr 1; rw [hμ]; ring
    · rw [EqPhase.polar m o r μ (α / 2) _ _ (k i) rfl (by rw [h1]; ring), hZ i, h2, (h (k i)).2]
      congr 1; rw [hμ]; ring
  · rintro i j hij ⟨t, ht⟩
    refine hai i j ⟨t, ?_⟩
    have hn' : (n : ℤ) * t = 2 * (m * t) := by rw [hm]; push_cast; ring
    rw [hn', ← ht]
    rcases ha i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ha j with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · omega
    · rw [h1, h3] at hij; norm_num at hij
    · rw [h1, h3] at hij; norm_num at hij
    · omega
  · intro j σ hσ
    have key : ∀ ε : ℤ, ε = 0 ∨ ε = 1 → ∃ i, a i = k₀ + 2 * k i + ε ∧ (m : ℤ) ∣ k i - j := by
      intro ε hε
      obtain ⟨i, t, ht⟩ := hsur (k₀ + 2 * j + ε)
      have hn' : (n : ℤ) * t = 2 * (m * t) := by rw [hm]; push_cast; ring
      rw [hn'] at ht
      have : k i = j + m * t := by simp only [hk]; omega
      exact ⟨i, by omega, t, by omega⟩
    rcases hσ with rfl | rfl
    · obtain ⟨i, h1, h2⟩ := key 1 (Or.inr rfl)
      refine ⟨i, ?_, h2⟩
      rcases ha i with ⟨-, h3⟩ | ⟨h3, -⟩
      · omega
      · exact h3
    · obtain ⟨i, h1, h2⟩ := key 0 (Or.inl rfl)
      refine ⟨i, ?_, h2⟩
      rcases ha i with ⟨h3, -⟩ | ⟨-, h3⟩
      · exact h3
      · omega
  · set ρ := r * Real.cos (α / 2) with hρ
    set e := Real.pi / (2 * m) with hedef
    have hρ0 : 0 < ρ := mul_pos hr hcosα
    have c1 : ρ / Real.cos e * Real.cos e = ρ := by field_simp
    have c2 : ρ / Real.cos e * Real.sin e = EqPhase.half m ρ := by
      rw [EqPhase.half, ← hedef, Real.tan_eq_sin_div_cos]; ring
    have hn2 : (n : ℝ) = 2 * m := by rw [hm]; push_cast; ring
    refine EqPhase.regular_of_angles (θ := μ - e) (by omega) (div_pos hρ0 hcose)
      (fun i => a i - k₀) (o := o) (fun i => ?_) (fun i j hij => hai i j (by simpa using hij))
    unfold EqPhase.tg
    rcases ha i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [EqPhase.polar m o (ρ / Real.cos e) μ (-e) _ _ (k i) (by rw [Real.cos_neg, c1])
        (by rw [Real.sin_neg, h1, mul_neg, c2]; ring)]
      congr 1
      rw [h2, hn2]; push_cast; field_simp; ring
    · rw [EqPhase.polar m o (ρ / Real.cos e) μ e _ _ (k i) c1 (by rw [h1, c2]; ring)]
      congr 1
      rw [h2, hn2, hedef]; push_cast; field_simp; ring

/-- The rule finds the target of the local form. -/
theorem EqPhase.pick_eq {S : Finset P} {y : P} (h : EqPhase.NF S y) :
    EqPhase.pick EqPhase.NF S = y := by
  have hex : ∃ y, EqPhase.NF S y := ⟨y, h⟩
  rw [EqPhase.pick, dite_eq_left hex]
  exact EqPhase.NF.unique hex.choose_spec h

/-- From the biangular start: at any mix of started, moving and arrived robots the robots are two by
two on the same edges. -/
theorem EqPhase.Bi.track {n : ℕ} {c : Config n} {m : ℕ} {o b₁ b₂ : P} {ρ : ℝ} {k : Fin n → ℤ}
    {s w : Fin n → ℝ} (h : EqPhase.Bi c m o b₁ b₂ ρ k s w) (hw : ∀ i, w i < EqPhase.half m ρ) :
    EqPhase.Track EqPhase.NF c (EqPhase.tg m o b₁ b₂ ρ k s) := by
  intro p hp
  have hex : ∀ i, ∃ v, 0 < v ∧ v ≤ EqPhase.half m ρ ∧
      p i = o + ρ • EqPhase.fi m b₁ b₂ (k i) + (s i * v) • EqPhase.ta m b₁ b₂ (k i) ∧
      (p i = c i → v = w i) := by
    intro i
    by_cases hi : p i = c i
    · exact ⟨w i, h.w0 i, h.wh i, hi.trans (h.pos i), fun _ => rfl⟩
    · obtain ⟨x, y, hx, hy, hxy, e⟩ := hp i
      have h0 := h.w0 i
      have h1 := hw i
      refine ⟨x * w i + y * EqPhase.half m ρ, ?_, ?_, ?_, fun h => absurd h hi⟩
      · have : x * w i + y * w i = w i := by rw [← add_mul, hxy, one_mul]
        nlinarith
      · have : x * EqPhase.half m ρ + y * EqPhase.half m ρ = EqPhase.half m ρ := by
          rw [← add_mul, hxy, one_mul]
        nlinarith
      · rw [← e, h.pos i, EqPhase.tg]
        obtain rfl : x = 1 - y := by linarith
        module
  choose v v0 v1 hv hvw using hex
  have hB : EqPhase.Bi p m o b₁ b₂ ρ k s v :=
    ⟨h.hm, h.card, h.hρ, h.on, h.hs, v0, v1, hv, h.inj, h.surj⟩
  exact ⟨hB.sees, fun f i hi => EqPhase.pick_eq (hB.nf f i (by rw [hvw i hi]; exact hw i))⟩

/-- From the regular start nothing moves. -/
theorem EqPhase.regular_track {n : ℕ} (hn : 5 ≤ n) {c : Config n} (hc : OnCircle n c)
    (hreg : IsRegularPolygon c) : EqPhase.Track EqPhase.NF c c := by
  intro p hp
  obtain rfl : p = c := funext fun i => by simpa [segment_same] using hp i
  obtain ⟨hinj, o, r, hr, hd⟩ := hc
  refine ⟨?_, fun f i _ => ?_⟩
  · rintro i j hij l - - ⟨a, b, ha, hb, hab, hl⟩
    have h1 := norm_combo_lt_of_ne (x := p i - o) (y := p j - o) (r := r)
      (by rw [← dist_eq_norm, hd]) (by rw [← dist_eq_norm, hd])
      (fun h => hij (hinj (sub_left_injective h))) ha hb hab
    have h2 : a • (p i - o) + b • (p j - o) = p l - o := by
      rw [← hl]
      have : o = a • o + b • o := by rw [← add_smul, hab, one_smul]
      nth_rw 3 [this]; module
    rw [h2, ← dist_eq_norm, hd] at h1
    exact lt_irrefl _ h1
  · have hno : ¬ ∃ y, EqPhase.NF (EqPhase.view f p i) y := fun ⟨y, hy⟩ =>
      EqPhase.no_nf hn hreg f i y hy
    rw [EqPhase.pick, dite_eq_right hno, sub_self, map_zero]

/-- **From a regular or biangular configuration to the regular polygon**, at least five robots. -/
theorem equivalent_phase :
    Solvable (fun n c => OnCircle n c ∧ 5 ≤ n ∧ AllEquivalent (pts c)) Regular := by
  refine ⟨Fin 3, inferInstance, EqPhase.rule EqPhase.NF, 0, 2, 2, EqPhase.spec EqPhase.NF ?_⟩
  rintro n c ⟨hc, hn, hE⟩
  rcases EqPhase.classify hn hc hE with h | ⟨m, o, b₁, b₂, ρ, k, s, w, hB, hw, hreg⟩
  · exact ⟨c, h, EqPhase.regular_track hn hc h⟩
  · exact ⟨_, hreg, hB.track hw⟩

end MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant
