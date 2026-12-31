module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2015Optimal.Program
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.Step
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.Invariant
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.TargetSafe
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.SeenFirst

@[expose] public section

/-!
# hullProg (hub task #1844, piece of #1933): after the extreme set is stable, no mover reaches its foot

Status: PROVED (`no_landing`, hub task #1936), from the proved pieces `Step.step_stmt`,
`Invariant.round_inv` and `SeenFirst.seen_first`.  New program (#1844), no paper attribution and
no row credit (coordinator ruling 28 Nov 2026).

| statement | Lean name | status |
|---|---|---|
| view membership (local copies of `Eligible` helpers, import budget) | `mem_view`, `of_mem_view`, `of_mem_pts'` | PROVED |
| a closed half-plane holds a point of a segment of two of its points | `seg_nonpos` | PROVED |
| (a) the half-plane beyond the foot of a candidate edge holds every robot | `half_init` | PROVED |
| a robot strictly between two robots on the boundary of a half-plane holding all robots has a boundary witness in its view | `bdry_of` | PROVED |
| (b)-(d) no landing on a target after `T0` | `no_landing` | PROVED |

Proof of `no_landing`: if robot `i` ends round `t` at the foot `f` of a target, every robot lies
in the closed half-plane `H` beyond `f` (normal `f - p`) at round `t` (`half_init`) and at every
later round (a mover after `T0` goes towards the foot of a candidate edge, a point of `H`); the
ends of the edge are corners and never move (`ext_stays`), so `i` has a boundary witness at every
round from `t + 1` on (`bdry_of`), hence never moves (the hypothesis on `T0`); but fairness
activates it, and an activated robot with a boundary witness leaves its point
(`allowed_bdry_ne`).
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.NoLanding

open MobilityMatters MobilityMatters.Plane MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program

/-- A robot the robot `i` sees (or `i` itself) is in its view. -/
theorem mem_view {k : ℕ} (c : Config k) (l : Fin k → Fin 2) {i j : Fin k}
    (h : j = i ∨ SeesOpaque c i j) : (c j, l j) ∈ gview c l i := by
  classical
  unfold gview
  exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩

/-- An entry of a view is a robot with its colour. -/
theorem of_mem_view {k : ℕ} {c : Config k} {l : Fin k → Fin 2} {i : Fin k} {x : P × Fin 2}
    (h : x ∈ gview c l i) : ∃ j, x = (c j, l j) := by
  unfold gview at h
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
  exact ⟨j, hj.symm⟩

/-- A seen point is the point of a robot. -/
theorem of_mem_pts' {k : ℕ} {c : Config k} {l : Fin k → Fin 2} {i : Fin k} {x : P}
    (h : x ∈ pts (gview c l i)) : ∃ j, x = c j := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
  obtain ⟨j, rfl⟩ := of_mem_view hy
  exact ⟨j, rfl⟩

/-- A closed half-plane `{x | ⟪x - f, v⟫ ≤ 0}` holds the points of a segment of two of its
points. -/
theorem seg_nonpos {a b f v : P} {θ : ℝ} (ha : inner ℝ (a - f) v ≤ 0)
    (hb : inner ℝ (b - f) v ≤ 0) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    inner ℝ (a + θ • (b - a) - f) v ≤ 0 := by
  have e : a + θ • (b - a) - f = (1 - θ) • (a - f) + θ • (b - f) := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 ha), mul_nonneg h0 (neg_nonneg.2 hb)]

/-- **(a)** The closed half-plane beyond the foot `f` of a candidate edge of robot `i` (normal
`f - p`) holds every robot. -/
theorem half_init {k : ℕ} {c : Config k} {l : Fin k → Fin 2} (hI : Inv c l) (i : Fin k)
    {c0 d0 : P} (hC : Cand (c i) (gview c l i) c0 d0) :
    ∀ j, inner ℝ (c j - foot (c i) c0 d0) (foot (c i) c0 d0 - c i) ≤ 0 := by
  obtain ⟨f, hf⟩ : ∃ f, f = foot (c i) c0 d0 := ⟨_, rfl⟩
  obtain ⟨-, -, -, -, -, hside, hoff⟩ := hC
  rw [← hf] at hside hoff
  rw [← hf]
  have hpts : ∀ j, (j = i ∨ SeesOpaque c i j) → inner ℝ (c j - f) (f - c i) ≤ 0 :=
    fun j hj => hside _ (Finset.mem_image.2 ⟨_, mem_view c l hj, rfl⟩)
  intro j
  by_cases hji : j = i
  · exact hpts j (Or.inl hji)
  obtain ⟨j', hj'i, hsee, μ, hμ0, hμ1, hμ⟩ := SeenFirst.seen_first k c hI.1 i j hji
  rcases hμ1.lt_or_eq with hlt | heq
  · have hjj : j' ≠ j := by
      rintro rfl
      apply hj'i
      apply hI.1
      have h0 : (1 - μ) • (c j' - c i) = 0 := by
        rw [sub_smul, one_smul, ← hμ, sub_self]
      rcases smul_eq_zero.1 h0 with h | h
      · exfalso
        linarith
      · exact sub_eq_zero.1 h
    rcases TargetSafe.fin2_cases (l j') with hc | hc
    · have h0 : inner ℝ (c j' - c i) (f - c i) ≤ 0 :=
        hoff _ (mem_view c l (Or.inr hsee)) hc
      rw [hμ, real_inner_smul_left] at h0
      have h1 : inner ℝ (c j - c i) (f - c i) ≤ 0 := by
        by_contra hneg
        linarith [mul_pos hμ0 (not_le.1 hneg)]
      have e : c j - f = (c j - c i) - (f - c i) := by abel
      rw [e, inner_sub_left]
      linarith [real_inner_self_nonneg (x := f - c i)]
    · exfalso
      have hE := hI.2 j' hc
      refine TargetSafe.not_extIn (c := c) (m := j') (S := {c i, c j}) ?_ ?_ hE
      · intro x hx
        rcases hx with rfl | hx
        · exact ⟨i, fun h => hj'i h.symm, rfl⟩
        · rw [Set.mem_singleton_iff] at hx
          subst hx
          exact ⟨j, fun h => hjj h.symm, rfl⟩
      · rw [convexHull_pair]
        refine ⟨1 - μ, μ, by linarith, hμ0.le, by ring, ?_⟩
        rw [show c j' = c i + μ • (c j - c i) by rw [← hμ]; abel]
        simp only [sub_smul, one_smul, smul_sub]
        abel
  · subst heq
    rw [one_smul] at hμ
    have h := sub_left_inj.1 hμ
    rw [← h]
    exact hpts j' (Or.inr hsee)

/-- **A boundary witness**: a robot strictly between two robots `a0`, `b0` of a line through it,
with every robot in the closed half-plane of that line opposite to `v`, sees a boundary
witness. -/
theorem bdry_of {k : ℕ} {c : Config k} (hc : Function.Injective c) (l : Fin k → Fin 2)
    {i a0 b0 : Fin k} {v : P} (hv : v ≠ 0) (hne : c a0 ≠ c b0)
    (hseg : c i ∈ openSegment ℝ (c a0) (c b0)) (ha : inner ℝ (c a0 - c i) v = 0)
    (hb : inner ℝ (c b0 - c i) v = 0) (hH : ∀ j, inner ℝ (c j - c i) v ≤ 0) :
    ∃ a b n, Bdry (c i) (pts (gview c l i)) a b n := by
  have ha0 : a0 ≠ i := by
    rintro rfl
    exact hne (left_mem_openSegment_iff.1 hseg)
  have hb0 : b0 ≠ i := by
    rintro rfl
    exact hne (right_mem_openSegment_iff.1 hseg)
  obtain ⟨β, hβ0, hβ1, hβ⟩ := SeenFirst.openSegment_sub hseg
  obtain ⟨j1, -, hs1, μ, hμ0, -, hμ⟩ := SeenFirst.seen_first k c hc i a0 ha0
  obtain ⟨j2, -, hs2, ν, hν0, -, hν⟩ := SeenFirst.seen_first k c hc i b0 hb0
  have hw0 : c b0 - c a0 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hua : c a0 - c i = -(β • (c b0 - c a0)) := by
    rw [← hβ]
    abel
  have hub : c b0 - c i = (1 - β) • (c b0 - c a0) := by
    rw [sub_smul, one_smul, ← hβ]
    abel
  obtain ⟨A, hAdef⟩ : ∃ A, A = ν * (1 - β) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = μ * β := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hAdef]
    exact mul_pos hν0 (by linarith)
  have hB0 : 0 < B := by
    rw [hBdef]
    exact mul_pos hμ0 hβ0
  have hj1 : c j1 = c i - B • (c b0 - c a0) := by
    have h := hμ
    rw [hua, smul_neg, smul_smul, ← hBdef] at h
    calc c j1 = (c j1 - c i) + c i := (sub_add_cancel _ _).symm
      _ = c i - B • (c b0 - c a0) := by rw [h]; abel
  have hj2 : c j2 = c i + A • (c b0 - c a0) := by
    have h := hν
    rw [hub, smul_smul, ← hAdef] at h
    calc c j2 = (c j2 - c i) + c i := (sub_add_cancel _ _).symm
      _ = c i + A • (c b0 - c a0) := by rw [h]; abel
  have hK : 0 < A + B := add_pos hA0 hB0
  refine ⟨c j1, c j2, ‖v‖⁻¹ • v, Finset.mem_image.2 ⟨_, mem_view c l (Or.inr hs1), rfl⟩,
    Finset.mem_image.2 ⟨_, mem_view c l (Or.inr hs2), rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [hj1, hj2] at h
    have h' := sub_eq_zero.2 h
    have h2 : (B + A) • (c b0 - c a0) = 0 := by
      calc (B + A) • (c b0 - c a0)
          = -(c i - B • (c b0 - c a0) - (c i + A • (c b0 - c a0))) := by
            rw [add_smul]
            abel
        _ = 0 := by rw [h', neg_zero]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact hw0 h3
  · refine ⟨A / (A + B), B / (A + B), div_pos hA0 hK, div_pos hB0 hK,
      by rw [← add_div, div_self hK.ne'], ?_⟩
    rw [hj1, hj2]
    have e1 : A / (A + B) + B / (A + B) = 1 := by rw [← add_div, div_self hK.ne']
    have e2 : B / (A + B) * A - A / (A + B) * B = 0 := by ring
    calc (A / (A + B)) • (c i - B • (c b0 - c a0)) + (B / (A + B)) • (c i + A • (c b0 - c a0))
        = (A / (A + B) + B / (A + B)) • c i
            + (B / (A + B) * A - A / (A + B) * B) • (c b0 - c a0) := by
          simp only [smul_sub, smul_add, add_smul, sub_smul, smul_smul]
          abel
      _ = c i := by rw [e1, e2, one_smul, zero_smul, add_zero]
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  · have e : c j2 - c j1 = ν • (c b0 - c i) - μ • (c a0 - c i) := by
      rw [← hμ, ← hν]
      abel
    rw [real_inner_smul_right, e, inner_sub_left, real_inner_smul_left, real_inner_smul_left, ha,
      hb]
    simp
  · intro x hx
    obtain ⟨j, rfl⟩ := of_mem_pts' hx
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _)) (hH j)

/-- **No landing**: once the extreme set is constant and no robot with a boundary witness moves
(from `T0` on), a robot never ends a round at the foot of a target of its view. -/
theorem no_landing {k : ℕ} {inst : PlaneInstance k} (hk : 2 ≤ k)
    (hinj : Function.Injective inst.start)
    (e : MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program.Run k inst)
    (he : RunAdmitted inst e) (T0 : ℕ)
    (hT0 : ∀ t, T0 ≤ t → extSet (pos e t) = extSet (pos e T0) ∧
      ∀ i, (∃ a b n, Bdry (pos e t i) (pts (gview (pos e t) (col e t) i)) a b n) →
        pos e (t + 1) i = pos e t i) :
    ∀ t, T0 ≤ t → ∀ (i : Fin k) (f : P), Target (pos e t i) (gview (pos e t) (col e t) i) f →
      pos e (t + 1) i ≠ f := by
  intro t ht i f hT hland
  have hI : ∀ s, Inv (pos e s) (col e s) :=
    fun s => inv_of_stmts Invariant.round_inv Step.step_stmt hk hinj e he s
  obtain ⟨c0, d0, hC, hf, -⟩ := hT
  obtain ⟨v, hvdef⟩ : ∃ v, v = f - pos e t i := ⟨_, rfl⟩
  have hv : v ≠ 0 := by
    rw [hvdef, hf]
    exact sub_ne_zero.2 hC.2.2.2.2.1
  -- (a) the half-plane `H` holds every robot at round `t`
  have hH0 : ∀ j, inner ℝ (pos e t j - f) v ≤ 0 := by
    have h := half_init (hI t) i hC
    rw [← hf, ← hvdef] at h
    exact h
  -- (b) a round after `T0` keeps `H`
  have hstep : ∀ s, T0 ≤ s → (∀ j, inner ℝ (pos e s j - f) v ≤ 0) →
      ∀ j, inner ℝ (pos e (s + 1) j - f) v ≤ 0 := by
    intro s hs hHs j
    by_cases hmv : pos e (s + 1) j = pos e s j
    · rw [hmv]
      exact hHs j
    have h := (Step.step_stmt k inst hk e he).2 s (hI s).1 j
    by_cases hsc : j ∈ e.sched s
    · obtain ⟨D, θ, hA, hθ0, hθ1, hpos, -⟩ := h.2 hsc
      rcases hA with h1 | h1 | h1 | h1
      · exfalso
        apply hmv
        rw [hpos, (Prod.mk.inj h1.2).2, sub_self, smul_zero, add_zero]
      · exfalso
        obtain ⟨-, a, b, n, hb, -⟩ := h1
        exact hmv ((hT0 s hs).2 j ⟨a, b, n, hb⟩)
      · obtain ⟨c, d, hCd, hfd, -⟩ := h1.2.2.1
        have hfd' : D = foot (pos e s j) c d := hfd
        obtain ⟨jc, hjc⟩ := of_mem_view hCd.1
        obtain ⟨jd, hjd⟩ := of_mem_view hCd.2.1
        have hc : inner ℝ (c - f) v ≤ 0 := by
          rw [(Prod.mk.inj hjc).1]
          exact hHs jc
        have hd : inner ℝ (d - f) v ≤ 0 := by
          rw [(Prod.mk.inj hjd).1]
          exact hHs jd
        obtain ⟨β, hβ0, hβ1, hβ⟩ := SeenFirst.openSegment_sub hCd.2.2.2.1
        have hD : inner ℝ (D - f) v ≤ 0 := by
          have e1 : D = c + β • (d - c) := by
            rw [hfd', ← hβ]
            abel
          rw [e1]
          exact seg_nonpos hc hd hβ0.le hβ1.le
        rw [hpos]
        exact seg_nonpos (hHs j) hD hθ0.le hθ1
      · exfalso
        apply hmv
        rw [hpos, (Prod.mk.inj h1.2.2.2).2, sub_self, smul_zero, add_zero]
    · exact absurd (h.1 hsc).1 hmv
  have hHm : ∀ m j, inner ℝ (pos e (t + m) j - f) v ≤ 0 := by
    intro m
    induction m with
    | zero => exact hH0
    | succ m ih => exact hstep (t + m) (by omega) ih
  have hH : ∀ r, t ≤ r → ∀ j, inner ℝ (pos e r j - f) v ≤ 0 := by
    intro r hr
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
    exact hHm m
  -- (c) the ends of the candidate edge are corners and never move
  obtain ⟨a0, ha0⟩ := of_mem_view hC.1
  obtain ⟨b0, hb0⟩ := of_mem_view hC.2.1
  have hfix : ∀ (x : Fin k) (y : P), (y, cExt) = (pos e t x, col e t x) →
      ∀ r, t ≤ r → pos e r x = y := by
    intro x y hxy r hr
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
    have hE : ExtIn (pos e t) x := (hI t).2 x (Prod.mk.inj hxy).2.symm
    exact (ext_stays Invariant.round_inv Step.step_stmt hk hinj e he hE m).1.trans
      (Prod.mk.inj hxy).1.symm
  have hperp := TargetSafe.cand_perp hC
  rw [← hf, ← hvdef] at hperp
  have hseg : f ∈ openSegment ℝ c0 d0 := by
    rw [hf]
    exact hC.2.2.2.1
  have hBd : ∀ r, t + 1 ≤ r → pos e r i = f →
      ∃ a b n, Bdry (pos e r i) (pts (gview (pos e r) (col e r) i)) a b n := by
    intro r hr hri
    have hra := hfix a0 c0 ha0 r (by omega)
    have hrb := hfix b0 d0 hb0 r (by omega)
    refine bdry_of (hI r).1 (col e r) (a0 := a0) (b0 := b0) hv ?_ ?_ ?_ ?_ ?_
    · rw [hra, hrb]
      exact hC.2.2.1
    · rw [hri, hra, hrb]
      exact hseg
    · rw [hri, hra]
      exact hperp.1
    · rw [hri, hrb]
      exact hperp.2
    · intro j
      rw [hri]
      exact hH r (by omega) j
  -- robot `i` stays at `f` from round `t + 1` on
  have hstay : ∀ m, pos e (t + 1 + m) i = f := by
    intro m
    induction m with
    | zero => exact hland
    | succ m ih =>
        exact ((hT0 (t + 1 + m) (by omega)).2 i (hBd _ (by omega) ih)).trans ih
  -- (d) fairness activates `i`, and an activated robot with a boundary witness leaves its point
  have hfair : ∀ a s, ∃ s' ≥ s, a ∈ e.sched s' :=
    (show MobilityMatters.Schedule.IsSSync e.sched from he.2.1).2
  obtain ⟨t', ht', hsch⟩ := hfair i (t + 1)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht'
  have hb := hBd _ ht' (hstay m)
  have hst := (hT0 (t + 1 + m) (by omega)).2 i hb
  obtain ⟨D, θ, hA, hθ0, -, hpos, -⟩ :=
    ((Step.step_stmt k inst hk e he).2 _ (hI _).1 i).2 hsch
  have hne := allowed_bdry_ne hA hb
  rw [hst] at hpos
  have h0 := congrArg (fun z => z - pos e (t + 1 + m) i) hpos
  simp only [sub_self, add_sub_cancel_left] at h0
  rcases smul_eq_zero.1 h0.symm with h | h
  · exact hθ0.ne' h
  · exact hne (sub_eq_zero.1 h)

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.NoLanding
