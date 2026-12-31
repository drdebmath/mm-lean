module

public import MobilityMatters.Survey.Gathering.HeribanTwoLightsAsyncRigid

@[expose] public section

/-!
# Heriban's two-light rendezvous gathers under true ASYNC with non-rigid moves

The statement of row 33 of `verify/survey/gathering.md`, at the event level: Algorithm 1 of
[Heriban2018Optimally] (`HeribanTwoLights.planeAlgorithm`, generated system with non-rigid moves
and `δ = 1`) gathers in **every** fair event run of `Assemble/PlaneAsync.lean`: any start
(positions and colours; every robot waiting), any frames, any stopping points.

The proof extends the mode proof of `HeribanTwoLightsAsyncRigid`.  With non-rigid moves the mode
graph has a cycle (both white, both to "their" midpoint, both black at distinct points, back to
white); it is closed by a measure: the distance `d` between the robots when one of them has just
turned white while the other, black, holds a snapshot that will turn it white.  One turn of the
cycle brings `⌈d⌉` down by one or ends in gathering or frozen colours (`double_h_bound`, a
real-arithmetic lemma on the line through the two robots).
-/

namespace MobilityMatters.Survey.Gathering.HeribanTwoLightsAsync

open Classical MobilityMatters MobilityMatters.Common
open MobilityMatters.Plane hiding other
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Survey.Gathering.HeribanTwoLights
open MobilityMatters.Variants.Gathering.TwoFcomRendezvous (other other_zero other_one other_other
  other_ne eq_or_eq_other)

/-! ## The line through two points -/

/-- The line through `q` and `a`, parametrised from `q`. -/
def Ln (q a : P) (t : ℝ) : P := q + t • (a - q)

theorem dist_Ln (q a : P) (s t : ℝ) : dist (Ln q a s) (Ln q a t) = |s - t| * dist q a := by
  rw [dist_eq_norm, dist_eq_norm, Ln, Ln]
  have : q + s • (a - q) - (q + t • (a - q)) = (s - t) • (a - q) := by module
  rw [this, norm_smul, Real.norm_eq_abs, norm_sub_rev]

theorem Ln_zero (q a : P) : Ln q a 0 = q := by simp [Ln]
theorem Ln_one (q a : P) : Ln q a 1 = a := by simp [Ln]

theorem midpoint_Ln (q a : P) (s t : ℝ) :
    Plane.midpoint (Ln q a s) (Ln q a t) = Ln q a ((s + t) / 2) := by
  simp only [Plane.midpoint, Ln]; module

theorem mem_segment_Ln {q a z : P} {s t : ℝ} (h : z ∈ segment ℝ (Ln q a s) (Ln q a t)) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ z = Ln q a (s + c * (t - s)) := by
  rw [segment_eq_image'] at h
  obtain ⟨c, ⟨hc0, hc1⟩, rfl⟩ := h
  refine ⟨c, hc0, hc1, ?_⟩
  simp only [Ln]; module

theorem mem_segment_qa {q a z : P} (h : z ∈ segment ℝ q a) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = Ln q a t := by
  have h' : z ∈ segment ℝ (Ln q a 0) (Ln q a 1) := by rwa [Ln_zero, Ln_one]
  obtain ⟨c, h0, h1, rfl⟩ := mem_segment_Ln h'
  exact ⟨c, h0, h1, by ring_nf⟩

theorem cycle_real (d N ε ω ν μ : ℝ) (hd0 : 0 < d) (hdN : d ≤ N) (hN1 : 1 ≤ N)
    (hN2 : 1 < d → 2 ≤ N) (hε0 : 0 < ε) (hεω : ε ≤ ω) (hω1 : ω ≤ 1)
    (hν1 : ε / 2 ≤ ν) (hν2 : ν ≤ ε) (hμ1 : 0 ≤ μ) (hμ2 : μ ≤ ω / 2)
    (far1 : ν = ε / 2 ∨ 1 ≤ (ε - ν) * d) (far2 : μ = ω / 2 ∨ 1 ≤ μ * d)
    (bud : ε = 1 ∨ ε * d ≤ d - 1) : |ν - μ| * d ≤ N - 1 := by
  rcases bud with rfl | hb
  · have hω : ω = 1 := le_antisymm hω1 hεω
    subst hω
    have hνμ : 0 ≤ ν - μ := by linarith
    rw [abs_of_nonneg hνμ]
    rcases far1 with h1 | h1 <;> rcases far2 with h2 | h2
    · rw [h1, h2]; nlinarith
    · rw [h1]; nlinarith
    · rw [h2]; nlinarith
    · nlinarith
  · have hd1 : 1 < d := by nlinarith
    have hN := hN2 hd1
    rcases le_total μ ν with h | h
    · rw [abs_of_nonneg (by linarith)]
      nlinarith
    · rw [abs_of_nonpos (by linarith)]
      nlinarith

theorem midpoint_Ln_q (q a : P) (s : ℝ) : Plane.midpoint (Ln q a s) q = Ln q a (s / 2) := by
  simp only [Plane.midpoint, Ln]; module

theorem midpoint_q_Ln (q a : P) (s : ℝ) : Plane.midpoint q (Ln q a s) = Ln q a (s / 2) := by
  simp only [Plane.midpoint, Ln]; module

theorem dist_Ln_q (q a : P) (s : ℝ) : dist (Ln q a s) q = |s| * dist q a := by
  have := dist_Ln q a s 0; rwa [Ln_zero, sub_zero] at this

theorem dist_q_Ln (q a : P) (s : ℝ) : dist q (Ln q a s) = |s| * dist q a := by
  rw [dist_comm]; exact dist_Ln_q q a s

theorem Ln_inj {q a : P} (h : a ≠ q) {s t : ℝ} (hst : Ln q a s = Ln q a t) : s = t := by
  have hd := dist_Ln q a s t
  rw [hst, dist_self] at hd
  have hpos : 0 < dist q a := dist_pos.2 (Ne.symm h)
  have : |s - t| = 0 := by
    rcases mul_eq_zero.1 hd.symm with h' | h'
    · exact h'
    · linarith
  linarith [abs_eq_zero.1 this]

/-- **One cycle of the non-rigid analysis.**  Robot `z` at `e` and robot `z'` at `q` both go to
"their" midpoint: `z` towards the midpoint of `e` and `q`, `z'` towards the midpoint of `q` and
the (possibly stale) position `w` at which it saw `z`.  If `e` lies between `q` and `w`, `w`
between `q` and `a`, and `z` has either not moved from `a` or already moved by at least `1`
towards `q`, then the two stopping points are at distance at most `N - 1`, where `N ≥ dist q a`
is a natural number. -/
theorem double_h_bound {q a e w : P} {N : ℕ} (haq : a ≠ q) (hd : dist q a ≤ N)
    (hw : w ∈ segment ℝ q a) (hew : e ∈ segment ℝ q w) (heq : e ≠ q)
    (hbud : e = a ∨ dist e q ≤ dist q a - 1) (τz τ' : ℝ) :
    dist (stopPoint e (Plane.midpoint e q) τz 1) (stopPoint q (Plane.midpoint q w) τ' 1) ≤
      (N : ℝ) - 1 := by
  have hdpos : 0 < dist q a := dist_pos.2 (Ne.symm haq)
  obtain ⟨ω, hω0, hω1, rfl⟩ := mem_segment_qa hw
  have hew' : e ∈ segment ℝ (Ln q a 0) (Ln q a ω) := by rwa [Ln_zero]
  obtain ⟨c, hc0, hc1, he⟩ := mem_segment_Ln hew'
  set ε := 0 + c * (ω - 0) with hεdef
  subst he
  have hε0 : 0 < ε := by
    rcases (show 0 ≤ ε by rw [hεdef]; nlinarith).lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [← h, Ln_zero]) heq
  have hεω : ε ≤ ω := by rw [hεdef]; nlinarith
  -- `z`'s stopping point
  rw [midpoint_Ln_q]
  obtain ⟨c1, hc10, hc11, hv⟩ := mem_segment_Ln (stopPoint_mem_segment (Ln q a ε) (Ln q a (ε / 2)) τz 1)
  have far1 := stopPoint_reaches_or_far (Ln q a ε) (Ln q a (ε / 2)) τz 1
  rw [hv] at far1 ⊢
  set ν := ε + c1 * (ε / 2 - ε) with hνdef
  -- `z'`'s stopping point
  rw [midpoint_q_Ln]
  have hseg' : stopPoint q (Ln q a (ω / 2)) τ' 1 ∈ segment ℝ (Ln q a 0) (Ln q a (ω / 2)) := by
    rw [Ln_zero]; exact stopPoint_mem_segment _ _ _ _
  obtain ⟨c2, hc20, hc21, hv'⟩ := mem_segment_Ln hseg'
  have far2 := stopPoint_reaches_or_far q (Ln q a (ω / 2)) τ' 1
  rw [hv'] at far2 ⊢
  set μ := 0 + c2 * (ω / 2 - 0) with hμdef
  rw [dist_Ln]
  have hν1 : ε / 2 ≤ ν := by rw [hνdef]; nlinarith
  have hν2 : ν ≤ ε := by rw [hνdef]; nlinarith
  have hμ1 : 0 ≤ μ := by rw [hμdef]; nlinarith
  have hμ2 : μ ≤ ω / 2 := by rw [hμdef]; nlinarith
  refine cycle_real (dist q a) N ε ω ν μ hdpos hd ?_ ?_ hε0 hεω hω1 hν1 hν2 hμ1 hμ2 ?_ ?_ ?_
  · have : (0 : ℝ) < N := lt_of_lt_of_le hdpos hd
    have : 0 < N := by exact_mod_cast this
    exact_mod_cast this
  · intro h1
    have : (1 : ℝ) < N := lt_of_lt_of_le h1 hd
    have : 1 < N := by exact_mod_cast this
    exact_mod_cast this
  · rcases far1 with h | h
    · exact Or.inl (Ln_inj haq h)
    · right
      rw [dist_Ln, abs_of_nonneg (by linarith)] at h
      exact h
  · rcases far2 with h | h
    · exact Or.inl (Ln_inj haq h)
    · right
      rw [dist_q_Ln, abs_of_nonneg hμ1] at h
      exact h
  · rcases hbud with h | h
    · left; exact Ln_inj haq (h.trans (Ln_one q a).symm)
    · right
      rw [dist_Ln_q, abs_of_nonneg hε0.le] at h
      linarith


/-! ## The invariant without full travel, and leaving a mode -/

/-- A robot holding a snapshot has not moved nor changed colour since its *Look*. -/
def GOwn (g : GS) : Prop := ∀ i τ cf, g.ph i = .looked τ cf → cf i = (g.pos i, g.col i)

theorem gown_step {g : GS} {adv : PlaneAdv 2} (ev : Ev 2 P) (hI : GOwn g) :
    GOwn (gstep g adv ev) := by
  intro i τ' cf' hph
  rcases gstep_cases g adv ev with h1 | ⟨j, rfl, hj, h1⟩ | ⟨j, τ, cf, rfl, hj, h1⟩ |
    ⟨j, q, y, rfl, hj, hq, h1⟩ | ⟨j, y, rfl, hj, h1⟩ <;> rw [h1] at hph ⊢
  · exact hI i τ' cf' hph
  · by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, GPh.looked.injEq] at hph
      obtain ⟨rfl, rfl⟩ := hph
      rfl
    · simp only [Function.update_apply, hij, ite_false] at hph
      exact hI i τ' cf' hph
  · by_cases hij : i = j
    · subst hij; simp at hph
    · simp only [Function.update_apply, hij, ite_false] at hph ⊢
      exact hI i τ' cf' hph
  · by_cases hij : i = j
    · subst hij; rw [hj] at hph; cases hph
    · simp only [Function.update_apply, hij, ite_false] at hph ⊢
      exact hI i τ' cf' hph
  · by_cases hij : i = j
    · subst hij; simp at hph
    · simp only [Function.update_apply, hij, ite_false] at hph ⊢
      exact hI i τ' cf' hph

theorem gown_gst (r : Run) : ∀ t, GOwn (gst r t) := by
  intro t
  induction t with
  | zero => intro i τ cf h; simp [gst_zero] at h
  | succ t ih => rw [gst_succ]; exact gown_step _ ih

theorem exitN (r : Run) (hF : r.Fair) {M L : GS → Prop} (i : Fin 2)
    (hM : ∀ g adv ev, GOwn g → M g → ¬ L (gstep g adv ev) → M (gstep g adv ev))
    (hT : ∀ g adv ev, GOwn g → M g → GTrans g ev i → L (gstep g adv ev))
    {t₀ : ℕ} (h₀ : M (gst r t₀)) : ∃ t ≥ t₀, L (gst r t) := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hall : ∀ t ≥ t₀, M (gst r t) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact h₀
    | succ t ht ih =>
      have hL := hno (t + 1) (by omega)
      rw [gst_succ] at hL ⊢
      exact hM _ _ _ (gown_gst r t) ih hL
  obtain ⟨t, ht, htr⟩ := fair_trans r hF i t₀
  have := hT _ (r.adv t) (r.ev t) (gown_gst r t) (hall t ht) htr
  rw [← gst_succ] at this
  exact hno (t + 1) (by omega) this

theorem exit_phaseN (r : Run) (hF : r.Fair) {M L : GS → Prop} (i : Fin 2) (Φ : GPh → Prop)
    (hM : ∀ g adv ev, GOwn g → M g → ¬ L (gstep g adv ev) → M (gstep g adv ev))
    (hT : ∀ g adv ev, GOwn g → M g → Φ (g.ph i) → GTrans g ev i → L (gstep g adv ev))
    {t₀ : ℕ} (h₀ : M (gst r t₀)) (hΦ : Φ ((gst r t₀).ph i)) : ∃ t ≥ t₀, L (gst r t) := by
  refine exitN (M := fun g => M g ∧ Φ (g.ph i)) r hF i ?_ ?_ ⟨h₀, hΦ⟩
  · intro g adv ev hI ⟨hm, hφ⟩ hL
    refine ⟨hM g adv ev hI hm hL, ?_⟩
    by_cases htr : GTrans g ev i
    · exact absurd (hT g adv ev hI hm hφ htr) hL
    · rw [ph_stable g adv ev i htr]; exact hφ
  · intro g adv ev hI ⟨hm, hφ⟩ htr
    exact hT g adv ev hI hm hφ htr

/-! ## Gathered and frozen modes without full travel -/

/-- **The gathered mode is absorbing.** -/
theorem g_stepN (p : P) : ∀ g adv ev, GOwn g → G p g → G p (gstep g adv ev) := by
  intro g adv ev hI hG
  rcases gstep_cases g adv ev with h1 | ⟨j, rfl, hj, h1⟩ | ⟨j, τ, cf, rfl, hj, h1⟩ |
    ⟨j, q, y, rfl, hj, hq, h1⟩ | ⟨j, y, rfl, hj, h1⟩ <;> rw [h1]
  · exact hG
  · intro i
    by_cases hij : i = j
    · subst hij
      refine ⟨(hG i).1, ?_, ?_⟩
      · intro τ cf h
        simp only [Function.update_self, GPh.looked.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp only [outcome, (hG i).1, (hG (other i)).1]
        exact rule_dest_self p _ _
      · intro y h; simp at h
    · simpa [Function.update_apply, hij] using hG i
  · intro i
    by_cases hij : i = j
    · subst hij
      refine ⟨(hG i).1, ?_, ?_⟩
      · intro τ' cf' h; simp at h
      · intro y h
        simp only [Function.update_self, GPh.moving.injEq] at h
        subst h
        have hcf := (hI i τ cf hj)
        rw [(hG i).2.1 τ cf hj, hcf, (hG i).1]
        exact stop_self' p τ
    · simpa [Function.update_apply, hij] using hG i
  · intro i
    by_cases hij : i = j
    · subst hij
      have hy := (hG i).2.2 y hj
      rw [(hG i).1, hy] at hq
      refine ⟨by simpa using mem_segment_same hq, ?_, ?_⟩
      · intro τ cf h; exact (hG i).2.1 τ cf h
      · intro y' h; exact (hG i).2.2 y' h
    · simpa [Function.update_apply, hij] using hG i
  · intro i
    by_cases hij : i = j
    · subst hij
      refine ⟨by simpa using (hG i).2.2 y hj, ?_, ?_⟩
      · intro τ cf h; simp at h
      · intro y' h; simp at h
    · simpa [Function.update_apply, hij] using hG i


theorem g_foreverN (r : Run) {p : P} {t₀ : ℕ} (h : G p (gst r t₀)) :
    ∀ t ≥ t₀, G p (gst r t) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih => rw [gst_succ]; exact g_stepN p _ _ _ (gown_gst r t) ih

/-- **Frozen colours stay frozen.** -/
theorem frz_stepN (b : Fin 2) (p : P) :
    ∀ g adv ev, GOwn g → Frz b p g → Frz b p (gstep g adv ev) := by
  intro g adv ev hI hM
  obtain ⟨hcb, hb, hcw, hw⟩ := hM
  rcases gstep_cases g adv ev with h1 | ⟨j, rfl, hj, h1⟩ | ⟨j, τ, cf, rfl, hj, h1⟩ |
    ⟨j, q, y, rfl, hj, hq, h1⟩ | ⟨j, y, rfl, hj, h1⟩ <;> rw [h1]
  · exact ⟨hcb, hb, hcw, hw⟩
  · rcases eq_or_eq_other b j with rfl | rfl
    · have hpb : g.pos j = p := by
        rcases hb with h | ⟨h, -⟩
        · rw [hj] at h; cases h
        · exact h
      refine ⟨hcb, Or.inr ⟨hpb, Or.inr ⟨adv.travel j, fun k => (g.pos k, g.col k), by simp,
        by simpa using hcw⟩⟩, hcw, ?_⟩
      intro τ cf h
      simp [Function.update_apply, other_ne j] at h
      exact hw τ cf h
    · refine ⟨hcb, ?_, hcw, ?_⟩
      · simpa [Function.update_apply, other_ne b, (other_ne b).symm] using hb
      · intro τ cf h
        simp only [Function.update_self, GPh.looked.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp only [outcome, other_other, hcw, hcb]
        exact outcome_W_B_col _ _
  · rcases eq_or_eq_other b j with rfl | rfl
    · rcases hb with h | ⟨hpb, h | ⟨τ', cf', h, hcf⟩⟩
      · rw [hj] at h; cases h
      · rw [hj] at h; cases h
      · rw [hj] at h
        simp only [GPh.looked.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hown := (hI j τ cf hj)
        have hout : outcome cf j = (black, p) := by
          simp only [outcome, hown, hcb, hpb, hcf]
          exact rule_B_W _ _
        refine ⟨by simp [hout], Or.inl (by simp [hout, hown, hpb, stop_self']), ?_, ?_⟩
        · simpa [Function.update_apply, other_ne j] using hcw
        · intro τ' cf' h'
          simp [Function.update_apply, other_ne j] at h'
          exact hw τ' cf' h'
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [Function.update_apply, other_ne b, (other_ne b).symm] using hcb
      · simpa [Function.update_apply, other_ne b, (other_ne b).symm] using hb
      · simpa using hw τ cf hj
      · intro τ' cf' h'; simp at h'
  · rcases eq_or_eq_other b j with rfl | rfl
    · have hy : y = p := by
        rcases hb with h | ⟨-, h | ⟨_, _, h, -⟩⟩ <;> rw [hj] at h <;> first | (cases h; rfl) | cases h
      exact ⟨hcb, Or.inl (by rw [hj, hy]), hcw, fun τ cf h => hw τ cf (by simpa using h)⟩
    · refine ⟨hcb, ?_, hcw, hw⟩
      simpa [Function.update_apply, other_ne b, (other_ne b).symm] using hb
  · rcases eq_or_eq_other b j with rfl | rfl
    · have hy : y = p := by
        rcases hb with h | ⟨-, h | ⟨_, _, h, -⟩⟩ <;> rw [hj] at h <;> first | (cases h; rfl) | cases h
      refine ⟨hcb, Or.inr ⟨by simp [hy], Or.inl (by simp)⟩, hcw, ?_⟩
      intro τ cf h
      simp [Function.update_apply, other_ne j] at h
      exact hw τ cf h
    · refine ⟨hcb, ?_, hcw, ?_⟩
      · simpa [Function.update_apply, other_ne b, (other_ne b).symm] using hb
      · intro τ cf h; simp at h

theorem fza_stepN (b : Fin 2) (p : P) :
    ∀ g adv ev, GOwn g → FzA b p g → FzA b p (gstep g adv ev) := by
  intro g adv ev hI ⟨hM, hpb⟩
  refine ⟨frz_stepN b p g adv ev hI hM, ?_⟩
  rcases gstep_cases g adv ev with h1 | ⟨j, rfl, hj, h1⟩ | ⟨j, τ, cf, rfl, hj, h1⟩ |
    ⟨j, q, y, rfl, hj, hq, h1⟩ | ⟨j, y, rfl, hj, h1⟩ <;> rw [h1]
  · exact hpb
  · exact hpb
  · exact hpb
  · by_cases hjb : b = j
    · subst hjb
      have hy := frz_moving_eq hM hj
      rw [hpb, hy] at hq
      simpa using mem_segment_same hq
    · simpa [Function.update_apply, hjb] using hpb
  · by_cases hjb : b = j
    · subst hjb
      simpa using frz_moving_eq hM hj
    · simpa [Function.update_apply, hjb] using hpb

/-- Every phase transition of `b` from frozen colours leaves `b` at `p`. -/
theorem frz_to_fzaN (b : Fin 2) (p : P) :
    ∀ g adv ev, GOwn g → Frz b p g → GTrans g ev b → FzA b p (gstep g adv ev) := by
  intro g adv ev hI hM htr
  refine ⟨frz_stepN b p g adv ev hI hM, ?_⟩
  rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ, cf, hj⟩ | ⟨rfl, y, hj⟩
  · rw [gstep_look_idle hj]
    rcases hM.2.1 with h | ⟨h, -⟩
    · rw [hj] at h; cases h
    · exact h
  · rw [gstep_compute_looked hj]
    rcases hM.2.1 with h | ⟨h, -⟩
    · rw [hj] at h; cases h
    · exact h
  · rw [gstep_arrive_moving hj]
    simpa using frz_moving_eq hM hj


theorem fza_idle_G {b : Fin 2} {p : P} {g : GS} (hI : GOwn g) (hm : FzA b p g)
    (hi : g.ph (other b) = .idle) (hp : g.pos (other b) = p) : G p g := by
  obtain ⟨⟨hcb, hb, hcw, hwl⟩, hpb⟩ := hm
  intro i
  rcases eq_or_eq_other b i with hh | hh <;> subst i
  · refine ⟨hpb, ?_, fun y h => frz_moving_eq ⟨hcb, hb, hcw, hwl⟩ h⟩
    intro τ cf h
    rcases hb with h' | ⟨-, h' | ⟨τ', cf', h', hcf⟩⟩ <;> rw [h] at h'
    · cases h'
    · cases h'
    · simp only [GPh.looked.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      have hown := hI b τ cf h
      simp only [outcome, hown, hcb, hpb, hcf]
      rw [rule_B_W]
  · exact ⟨hp, (fun τ cf h => by rw [hi] at h; cases h), (fun y h => by rw [hi] at h; cases h)⟩

theorem pos_stable_idle (g : GS) (adv : PlaneAdv 2) (ev : Ev 2 P) (i : Fin 2)
    (h : g.ph i = .idle) : (gstep g adv ev).pos i = g.pos i := by
  rcases gstep_cases g adv ev with h1 | ⟨j, rfl, hj, h1⟩ | ⟨j, τ, cf, rfl, hj, h1⟩ |
    ⟨j, q, y, rfl, hj, hq, h1⟩ | ⟨j, y, rfl, hj, h1⟩ <;> rw [h1]
  · by_cases hij : i = j
    · subst hij; rw [h] at hj; cases hj
    · simp [Function.update_apply, hij]
  · by_cases hij : i = j
    · subst hij; rw [h] at hj; cases hj
    · simp [Function.update_apply, hij]

theorem dist_stop_le {x D : P} (τ : ℝ) :
    stopPoint x D τ 1 = D ∨ dist (stopPoint x D τ 1) D + 1 ≤ dist x D := by
  rcases stopPoint_reaches_or_far x D τ 1 with h | h
  · exact Or.inl h
  · right
    have := dist_add_dist_of_mem_segment (stopPoint_mem_segment x D τ 1)
    linarith

/-- **Frozen colours gather** (non-rigid moves): once `b` has settled at `p`, every fresh cycle
of the white robot brings it to `p` or at least `1` closer. -/
theorem frz_reachN (r : Run) (hF : r.Fair) {b : Fin 2} {p : P} {t₀ : ℕ}
    (h₀ : Frz b p (gst r t₀)) : ∃ t ≥ t₀, G p (gst r t) := by
  set w := other b with hw
  have hA : ∀ g adv ev, GOwn g → FzA b p g → ∀ {L : GS → Prop},
      ¬ L (gstep g adv ev) → FzA b p (gstep g adv ev) :=
    fun g adv ev hI hm _ _ => fza_stepN b p g adv ev hI hm
  obtain ⟨t₁, ht₁, h₁⟩ := exitN (M := Frz b p) (L := FzA b p) r hF b
    (fun g adv ev hI hm _ => frz_stepN b p g adv ev hI hm) (frz_to_fzaN b p) h₀
  -- the white robot gets to waiting
  have hmov : ∀ {t}, FzA b p (gst r t) → (∃ y, (gst r t).ph w = .moving y) →
      ∃ t' ≥ t, FzA b p (gst r t') ∧ (gst r t').ph w = .idle := by
    intro t hAt ⟨y, hy⟩
    exact exit_phaseN (M := FzA b p) (L := fun g => FzA b p g ∧ g.ph w = .idle) r hF w
      (fun ph => ∃ y, ph = .moving y) (fun g adv ev hI hm _ => fza_stepN b p g adv ev hI hm)
      (by
        intro g adv ev hI hm ⟨y, hy⟩ htr
        refine ⟨fza_stepN b p g adv ev hI hm, ?_⟩
        rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ, cf, hj⟩ | ⟨rfl, y', hj⟩
        · rw [hj] at hy; cases hy
        · rw [hj] at hy; cases hy
        · rw [gstep_arrive_moving hj]; simp) hAt ⟨y, hy⟩
  have hidle : ∃ t ≥ t₁, FzA b p (gst r t) ∧ (gst r t).ph w = .idle := by
    cases hph : (gst r t₁).ph w with
    | idle => exact ⟨t₁, le_rfl, h₁, hph⟩
    | moving y =>
      obtain ⟨t', ht', h'⟩ := hmov h₁ ⟨y, hph⟩
      exact ⟨t', by omega, h'⟩
    | looked τ cf =>
      obtain ⟨t₂, ht₂, h₂, y, hy⟩ := exit_phaseN (M := FzA b p)
        (L := fun g => FzA b p g ∧ ∃ y, g.ph w = .moving y) r hF w
        (fun ph => ∃ τ cf, ph = .looked τ cf) (fun g adv ev hI hm _ => fza_stepN b p g adv ev hI hm)
        (by
          intro g adv ev hI hm ⟨τ, cf, hl⟩ htr
          refine ⟨fza_stepN b p g adv ev hI hm, ?_⟩
          rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y', hj⟩
          · rw [hj] at hl; cases hl
          · rw [gstep_compute_looked hj]; simp
          · rw [hj] at hl; cases hl) h₁ ⟨τ, cf, hph⟩
      obtain ⟨t', ht', h'⟩ := hmov h₂ ⟨y, hy⟩
      exact ⟨t', by omega, h'⟩
  obtain ⟨t₂, ht₂, h₂, hi₂⟩ := hidle
  -- induction on the distance of the waiting white robot to `p`
  have key : ∀ K : ℕ, ∀ t, FzA b p (gst r t) → (gst r t).ph w = .idle →
      dist ((gst r t).pos w) p ≤ K → ∃ t' ≥ t, G p (gst r t') := by
    intro K
    induction K with
    | zero =>
      intro t hAt hit hd
      have : (gst r t).pos w = p := dist_le_zero.1 (by exact_mod_cast hd)
      exact ⟨t, le_rfl, fza_idle_G (gown_gst r t) hAt hit this⟩
    | succ K ih =>
      intro t hAt hit hd
      -- it looks: a fresh snapshot of `b` at `p`
      obtain ⟨t₃, ht₃, h₃, τ, cf, hl₃, hcf₃, hd₃⟩ := exitN
        (M := fun g => FzA b p g ∧ g.ph w = .idle ∧ dist (g.pos w) p ≤ K + 1)
        (L := fun g => FzA b p g ∧ ∃ τ cf, g.ph w = .looked τ cf ∧ cf b = (p, black) ∧
          dist (cf w).1 p ≤ K + 1) r hF w
        (fun g adv ev hI ⟨hm, hi, hdg⟩ hL => by
          refine ⟨fza_stepN b p g adv ev hI hm, ?_, ?_⟩
          · by_cases htr : GTrans g ev w
            · exfalso; apply hL
              rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y', hj⟩
              · refine ⟨fza_stepN b p g adv _ hI hm, ?_⟩
                rw [gstep_look_idle hj]
                exact ⟨adv.travel w, fun k => (g.pos k, g.col k), by simp,
                  by simp [hm.2, hm.1.1], by simpa using hdg⟩
              · rw [hi] at hj; cases hj
              · rw [hi] at hj; cases hj
            · rw [ph_stable g adv ev w htr]; exact hi
          · rw [pos_stable_idle g adv ev w hi]; exact hdg)
        (fun g adv ev hI ⟨hm, hi, hdg⟩ htr => by
          refine ⟨fza_stepN b p g adv ev hI hm, ?_⟩
          rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y', hj⟩
          · rw [gstep_look_idle hj]
            exact ⟨adv.travel w, fun k => (g.pos k, g.col k), by simp,
              by simp [hm.2, hm.1.1], by simpa using hdg⟩
          · rw [hi] at hj; cases hj
          · rw [hi] at hj; cases hj) ⟨hAt, hit, by exact_mod_cast hd⟩
      -- it computes: the target is `p`, or at least `1` closer to `p`
      obtain ⟨t₄, ht₄, h₄, y, hy₄, hyd₄⟩ := exit_phaseN (M := FzA b p)
        (L := fun g => FzA b p g ∧ ∃ y, g.ph w = .moving y ∧ (y = p ∨ dist y p ≤ K)) r hF w
        (fun ph => ∃ τ cf, ph = .looked τ cf ∧ cf b = (p, black) ∧ dist (cf w).1 p ≤ K + 1)
        (fun g adv ev hI hm _ => fza_stepN b p g adv ev hI hm)
        (by
          intro g adv ev hI hm ⟨τ, cf, hl, hcf, hdc⟩ htr
          refine ⟨fza_stepN b p g adv ev hI hm, ?_⟩
          rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y', hj⟩
          · rw [hj] at hl; cases hl
          · rw [hl] at hj
            simp only [GPh.looked.injEq] at hj
            obtain ⟨rfl, rfl⟩ := hj
            rw [gstep_compute_looked hl]
            have hown := hI w τ cf hl
            have hcw : g.col w = white := hm.1.2.2.1
            have hob : other w = b := by rw [hw, other_other]
            have hdest : (outcome cf w).2 = p := by
              simp only [outcome, hob, hcf, hown, hcw]
              exact outcome_W_B_dest _ _
            refine ⟨stopPoint (cf w).1 p τ 1, by simp [hdest], ?_⟩
            rcases dist_stop_le (x := (cf w).1) (D := p) τ with h | h
            · exact Or.inl h
            · right; linarith
          · rw [hj] at hl; cases hl) h₃ ⟨τ, cf, hl₃, hcf₃, hd₃⟩
      -- it arrives
      obtain ⟨t₅, ht₅, h₅, hi₅, hp₅⟩ := exit_phaseN (M := FzA b p)
        (L := fun g => FzA b p g ∧ g.ph w = .idle ∧ (g.pos w = p ∨ dist (g.pos w) p ≤ K)) r hF w
        (fun ph => ∃ y, ph = .moving y ∧ (y = p ∨ dist y p ≤ K))
        (fun g adv ev hI hm _ => fza_stepN b p g adv ev hI hm)
        (by
          intro g adv ev hI hm ⟨y, hmv, hyp⟩ htr
          refine ⟨fza_stepN b p g adv ev hI hm, ?_⟩
          rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y', hj⟩
          · rw [hj] at hmv; cases hmv
          · rw [hj] at hmv; cases hmv
          · rw [hmv] at hj
            simp only [GPh.moving.injEq] at hj
            subst hj
            rw [gstep_arrive_moving hmv]
            exact ⟨by simp, by simpa using hyp⟩) h₄ ⟨y, hy₄, hyd₄⟩
      rcases hp₅ with hp | hdk
      · exact ⟨t₅, by omega, fza_idle_G (gown_gst r t₅) h₅ hi₅ hp⟩
      · obtain ⟨t', ht', h'⟩ := ih t₅ h₅ hi₅ hdk
        exact ⟨t', by omega, h'⟩
  obtain ⟨t', ht', h'⟩ := key ⌈dist ((gst r t₂).pos w) p⌉₊ t₂ h₂ hi₂ (Nat.le_ceil _)
  exact ⟨t', by omega, h'⟩

/-! ## The cycle: both white -/

theorem seg_sub {q w x y : P} (hx : x ∈ segment ℝ q w) (hy : y ∈ segment ℝ x q) :
    y ∈ segment ℝ q w :=
  (convex_segment q w).segment_subset hx (left_mem_segment ℝ q w) hy

theorem seg_sub2 {q w x y z : P} (hx : x ∈ segment ℝ q w) (hy : y ∈ segment ℝ q w)
    (hz : z ∈ segment ℝ x y) : z ∈ segment ℝ q w :=
  (convex_segment q w).segment_subset hx hy hz

theorem seg_progress {x y z q : P} (hz : z ∈ segment ℝ x y) (hy : y ∈ segment ℝ x q) :
    y ∈ segment ℝ z q := by
  rw [mem_segment_iff_wbtw] at *
  exact Wbtw.trans_left_right hy hz

/-- The budget of the robot `z` that left `a` for `q`: it is still at `a`, or at `q`, or it has
already moved by at least `1` towards `q`. -/
def Bud (a q x : P) : Prop := x = a ∨ x = q ∨ dist x q ≤ dist q a - 1

theorem bud_stop {a q x : P} (hb : Bud a q x) (τ : ℝ) : Bud a q (stopPoint x q τ 1) := by
  rcases dist_stop_le (x := x) (D := q) τ with h | h
  · exact Or.inr (Or.inl h)
  · right; right
    rcases hb with rfl | rfl | hb
    · rw [dist_comm q x]; linarith
    · linarith [dist_nonneg (x := stopPoint x x τ 1) (y := x), dist_self x]
    · linarith

/-- The white robot `z` of the cycle: on the segment from `q` to `a`, within its budget, holding
(if anything) a snapshot of the other robot at `q`, moving (if at all) towards `q`. -/
def ZPart (z : Fin 2) (a q : P) (g : GS) : Prop :=
  g.col z = white ∧ g.pos z ∈ segment ℝ q a ∧
  ((g.ph z = .idle ∧ Bud a q (g.pos z)) ∨
   (∃ τ cf, g.ph z = .looked τ cf ∧ Bud a q (g.pos z) ∧ (cf (other z)).1 = q) ∨
   (∃ y, g.ph z = .moving y ∧ y ∈ segment ℝ (g.pos z) q ∧ Bud a q y))

theorem zpart_congr {z : Fin 2} {a q : P} {g g' : GS} (hc : g'.col z = g.col z)
    (hp : g'.pos z = g.pos z) (hph : g'.ph z = g.ph z) (h : ZPart z a q g) : ZPart z a q g' := by
  unfold ZPart; rw [hc, hp, hph]; exact h

theorem zpart_look {z : Fin 2} {a q : P} {g : GS} {adv : PlaneAdv 2} (h : ZPart z a q g)
    (hi : g.ph z = .idle) (hq : g.pos (other z) = q) :
    ZPart z a q { g with ph := (Function.update g.ph z
      (.looked (adv.travel z) (fun j => (g.pos j, g.col j)))) } := by
  obtain ⟨hc, hp, hph⟩ := h
  have hb : Bud a q (g.pos z) := by
    rcases hph with ⟨-, hb⟩ | ⟨_, _, h', -⟩ | ⟨_, h', -⟩
    · exact hb
    · rw [hi] at h'; cases h'
    · rw [hi] at h'; cases h'
  exact ⟨hc, hp, Or.inr (Or.inl ⟨adv.travel z, fun j => (g.pos j, g.col j), by simp, hb, by simp [hq]⟩)⟩

theorem zpart_moving {z : Fin 2} {a q : P} {g : GS} (h : ZPart z a q g) {y : P}
    (hm : g.ph z = .moving y) : y ∈ segment ℝ (g.pos z) q ∧ Bud a q y := by
  rcases h.2.2 with ⟨h', -⟩ | ⟨_, _, h', -⟩ | ⟨y', h', hy, hb⟩ <;> rw [hm] at h'
  · cases h'
  · cases h'
  · cases h'; exact ⟨hy, hb⟩

theorem zpart_progress {z : Fin 2} {a q : P} {g : GS} (h : ZPart z a q g) {y q' : P}
    (hm : g.ph z = .moving y) (hq' : q' ∈ segment ℝ (g.pos z) y) :
    ZPart z a q { g with pos := (Function.update g.pos z q') } := by
  obtain ⟨hy, hb⟩ := zpart_moving h hm
  have hyqa : y ∈ segment ℝ q a := seg_sub h.2.1 hy
  refine ⟨h.1, by simpa using seg_sub2 h.2.1 hyqa hq', Or.inr (Or.inr ⟨y, hm, ?_, hb⟩)⟩
  simpa using seg_progress hq' hy

theorem zpart_arrive {z : Fin 2} {a q : P} {g : GS} (h : ZPart z a q g) {y : P}
    (hm : g.ph z = .moving y) :
    ZPart z a q { g with pos := (Function.update g.pos z y), ph := (Function.update g.ph z .idle) } := by
  obtain ⟨hy, hb⟩ := zpart_moving h hm
  exact ⟨h.1, by simpa using seg_sub h.2.1 hy, Or.inl ⟨by simp, by simpa using hb⟩⟩

theorem zpart_computeW {z : Fin 2} {a q : P} {g : GS} (h : ZPart z a q g) (hI : GOwn g)
    {τ : ℝ} {cf : Fin 2 → P × Fin 2} (hl : g.ph z = .looked τ cf)
    (hout : outcome cf z = (white, q)) :
    ZPart z a q { g with col := (Function.update g.col z (outcome cf z).1),
                         ph := (Function.update g.ph z
                           (.moving (stopPoint (cf z).1 (outcome cf z).2 τ 1))) } := by
  have hb : Bud a q (g.pos z) := by
    rcases h.2.2 with ⟨h', -⟩ | ⟨_, _, h', hb, -⟩ | ⟨_, h', -⟩ <;> rw [hl] at h'
    · cases h'
    · exact hb
    · cases h'
  have hown := hI z τ cf hl
  refine ⟨by simp [hout], h.2.1, Or.inr (Or.inr ⟨stopPoint (g.pos z) q τ 1, by simp [hout, hown], ?_,
    bud_stop hb τ⟩)⟩
  exact stopPoint_mem_segment _ _ _ _

/-- **Both white** (the cycle frame `q`, `a`): `z` as in `ZPart`; the other robot is white at `q`,
waiting, finishing a null move, or holding a snapshot of `z` white at a point `w` of `[q, a]`,
with `z` still between `q` and `w`. -/
def E1N (z : Fin 2) (a q : P) (g : GS) : Prop :=
  ZPart z a q g ∧ g.col (other z) = white ∧ g.pos (other z) = q ∧
  (g.ph (other z) = .idle ∨ g.ph (other z) = .moving q ∨
   ∃ τ cf, g.ph (other z) = .looked τ cf ∧ (cf z).2 = white ∧ (cf z).1 ∈ segment ℝ q a ∧
     g.pos z ∈ segment ℝ q (cf z).1)

/-- The robot `x` white about to go to its midpoint; the other black heading to or at `vy`; the
two stopping points within `M`. -/
def HHN (x : Fin 2) (vy : P) (M : ℝ) (g : GS) : Prop :=
  g.col x = white ∧
  (∃ τ cf, g.ph x = .looked τ cf ∧ (outcome cf x).1 = black ∧
    dist (stopPoint (cf x).1 (outcome cf x).2 τ 1) vy ≤ M) ∧
  g.col (other x) = black ∧
  (g.ph (other x) = .moving vy ∨ (g.pos (other x) = vy ∧ (g.ph (other x) = .idle ∨
    ∃ τ cf, g.ph (other x) = .looked τ cf ∧ (cf x).2 = white)))

/-- Where a turn of the cycle from both-white leads. -/
def ExitN (N : ℕ) (g : GS) : Prop :=
  AnyFrzAll g ∨ (∃ x vy, HHN x vy ((N : ℝ) - 1) g) ∨ ∃ p, G p g

theorem bud_ne {a q x : P} (hb : Bud a q x) (hx : x ≠ q) : x = a ∨ dist x q ≤ dist q a - 1 := by
  rcases hb with h | h | h
  · exact Or.inl h
  · exact absurd h hx
  · exact Or.inr h

theorem e1n_step (z : Fin 2) {a q : P} (haq : a ≠ q) {N : ℕ} (hd : dist q a ≤ N) :
    ∀ g adv ev, GOwn g → E1N z a q g → E1N z a q (gstep g adv ev) ∨ ExitN N (gstep g adv ev) := by
  intro g adv ev hI hE
  obtain ⟨hZ, hco, hpo, hpho⟩ := hE
  have hne : other z ≠ z := other_ne z
  have hne' : z ≠ other z := (other_ne z).symm
  rcases gstep_cases g adv ev with h1 | ⟨j, rfl, hj, h1⟩ | ⟨j, τ, cf, rfl, hj, h1⟩ |
    ⟨j, q', y, rfl, hj, hq, h1⟩ | ⟨j, y, rfl, hj, h1⟩ <;> rw [h1]
  · exact Or.inl ⟨hZ, hco, hpo, hpho⟩
  · left
    rcases eq_or_eq_other z j with hh | hh <;> subst j
    · exact ⟨zpart_look hZ hj hpo, hco, hpo, by simpa [Function.update_apply, hne] using hpho⟩
    · refine ⟨zpart_congr (g := g) rfl rfl (by simp [Function.update_apply, hne']) hZ, hco, hpo,
        Or.inr (Or.inr ⟨adv.travel (other z), fun k => (g.pos k, g.col k), by simp, by simp [hZ.1],
          by simpa using hZ.2.1, by simpa using right_mem_segment ℝ q (g.pos z)⟩)⟩
  · rcases eq_or_eq_other z j with hh | hh <;> subst j
    · -- `z` computes
      have hown := hI z τ cf hj
      obtain ⟨hcz, hpz, hph⟩ := hZ
      have hsn : Bud a q (g.pos z) ∧ (cf (other z)).1 = q := by
        rcases hph with ⟨h', -⟩ | ⟨τ', cf', h', hb, hc⟩ | ⟨_, h', -⟩ <;> rw [hj] at h'
        · cases h'
        · simp only [GPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact ⟨hb, hc⟩
        · cases h'
      have hZ : ZPart z a q g := ⟨hcz, hpz, hph⟩
      have hcfz : cf z = (g.pos z, white) := by rw [hown, hcz]
      have hpho' : (Function.update g.ph z (GPh.moving (stopPoint (cf z).1 (outcome cf z).2 τ 1)))
          (other z) = g.ph (other z) := by simp [Function.update_apply, hne]
      have hcol' : (Function.update g.col z (outcome cf z).1) (other z) = g.col (other z) := by
        simp [Function.update_apply, hne]
      by_cases hx : g.pos z = q
      · have hout : outcome cf z = (white, q) := by
          simp only [outcome, hcfz, hsn.2, hx]; rw [rule_W_eq]
        left
        exact ⟨zpart_computeW hZ hI hj hout, hcol'.trans hco, hpo, by
          simpa [Function.update_apply, hne] using hpho⟩
      · rcases col_cases (cf (other z)).2 with hc | hc
        · have hout : outcome cf z = (black, Plane.midpoint (g.pos z) q) := by
            simp only [outcome, hcfz, hsn.2, hc]; exact rule_W_W hx
          right
          have hmv : (Function.update g.ph z (GPh.moving (stopPoint (cf z).1 (outcome cf z).2 τ 1)))
              z = .moving (stopPoint (g.pos z) (Plane.midpoint (g.pos z) q) τ 1) := by
            simp [hout, hcfz]
          rcases hpho with h' | h' | ⟨τ', cf', h', hcw, hwqa, hzw⟩
          · left
            refine ⟨z, _, by simp [hout], Or.inl hmv, hcol'.trans hco, ?_⟩
            intro τ'' cf'' h''
            have h3 : g.ph (other z) = .looked τ'' cf'' := hpho'.symm.trans h''
            rw [h'] at h3; cases h3
          · left
            refine ⟨z, _, by simp [hout], Or.inl hmv, hcol'.trans hco, ?_⟩
            intro τ'' cf'' h''
            have h3 : g.ph (other z) = .looked τ'' cf'' := hpho'.symm.trans h''
            rw [h'] at h3; cases h3
          · right; left
            have hwq : (cf' z).1 ≠ q := by
              intro hw; rw [hw] at hzw; exact hx (mem_segment_same hzw)
            have hown' := hI (other z) τ' cf' h'
            have hout' : outcome cf' (other z) = (black, Plane.midpoint q (cf' z).1) := by
              simp only [outcome, other_other, hown', hco, hpo]
              rw [show cf' z = ((cf' z).1, white) by rw [← hcw]]
              exact rule_W_W (Ne.symm hwq)
            refine ⟨other z, stopPoint (g.pos z) (Plane.midpoint (g.pos z) q) τ 1,
              hcol'.trans hco, ⟨τ', cf', hpho'.trans h', by simp [hout'], ?_⟩, by simp [hout],
              Or.inl (by simpa using hmv)⟩
            rw [hout', hown', hpo, dist_comm]
            exact double_h_bound haq hd hwqa hzw hx (bud_ne hsn.1 hx) τ τ'
        · have hout : outcome cf z = (white, q) := by
            simp only [outcome, hcfz, hsn.2, hc]; exact rule_W_B hx
          left
          exact ⟨zpart_computeW hZ hI hj hout, hcol'.trans hco, hpo, by
            simpa [Function.update_apply, hne] using hpho⟩
    · -- the other robot computes
      rcases hpho with h' | h' | ⟨τ', cf', h', hcw, hwqa, hzw⟩ <;> rw [hj] at h'
      · cases h'
      · cases h'
      simp only [GPh.looked.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      have hown := hI (other z) τ cf hj
      have hZ' : ZPart z a q { g with col := (Function.update g.col (other z) (outcome cf (other z)).1),
                                      ph := (Function.update g.ph (other z)
            (.moving (stopPoint (cf (other z)).1 (outcome cf (other z)).2 τ 1))) } :=
        zpart_congr (g := g) (by simp [Function.update_apply, hne']) rfl
          (by simp [Function.update_apply, hne']) hZ
      have hcfz : cf z = ((cf z).1, white) := by rw [← hcw]
      by_cases hwq : (cf z).1 = q
      · have hout : outcome cf (other z) = (white, q) := by
          simp only [outcome, other_other, hown, hco, hpo]; rw [hcfz, hwq, rule_W_eq]
        left
        exact ⟨hZ', by simp [hout], hpo, Or.inr (Or.inl (by simp [hout, hown, hpo, stop_self']))⟩
      · have hout : outcome cf (other z) = (black, Plane.midpoint q (cf z).1) := by
          simp only [outcome, other_other, hown, hco, hpo]; rw [hcfz]; exact rule_W_W (Ne.symm hwq)
        right
        set v' := stopPoint q (Plane.midpoint q (cf z).1) τ 1 with hv'
        have hmv : (Function.update g.ph (other z)
            (GPh.moving (stopPoint (cf (other z)).1 (outcome cf (other z)).2 τ 1))) (other z) =
            .moving v' := by simp [hout, hown, hpo, hv']
        have hcolz : (Function.update g.col (other z) (outcome cf (other z)).1) z = white := by
          simp [Function.update_apply, hne', hZ.1]
        have hphz : (Function.update g.ph (other z)
            (GPh.moving (stopPoint (cf (other z)).1 (outcome cf (other z)).2 τ 1))) z = g.ph z := by
          simp [Function.update_apply, hne']
        obtain ⟨hcz, hpz, hph⟩ := hZ
        rcases hph with ⟨hi, -⟩ | ⟨τz, cfz, hl, hb, hcq⟩ | ⟨y, hm, -⟩
        · left
          refine ⟨other z, v', by simp [hout], Or.inl hmv, by simpa using hcolz, ?_⟩
          intro τ'' cf'' h''
          simp only [other_other] at h''
          have h3 := hphz.symm.trans h''
          rw [hi] at h3; cases h3
        · have hownz := hI z τz cfz hl
          have hcfz' : cfz z = (g.pos z, white) := by rw [hownz, hcz]
          by_cases hxq : g.pos z = q
          · left
            refine ⟨other z, v', by simp [hout], Or.inl hmv, by simpa using hcolz, ?_⟩
            intro τ'' cf'' h''
            simp only [other_other] at h''
            have h3 := hphz.symm.trans h''
            rw [hl] at h3
            simp only [GPh.looked.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
            simp only [outcome, other_other, hcfz', hcq, hxq]; rw [rule_W_eq]
          · rcases col_cases (cfz (other z)).2 with hc | hc
            · right; left
              have houtz : outcome cfz z = (black, Plane.midpoint (g.pos z) q) := by
                simp only [outcome, hcfz', hcq, hc]; exact rule_W_W hxq
              refine ⟨z, v', hcolz, ⟨τz, cfz, hphz.trans hl, by simp [houtz], ?_⟩,
                by simp [hout], Or.inl hmv⟩
              rw [houtz, hcfz']
              exact double_h_bound haq hd hwqa hzw hxq (bud_ne hb hxq) τz τ
            · left
              refine ⟨other z, v', by simp [hout], Or.inl hmv, by simpa using hcolz, ?_⟩
              intro τ'' cf'' h''
              simp only [other_other] at h''
              have h3 := hphz.symm.trans h''
              rw [hl] at h3
              simp only [GPh.looked.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
              simp only [outcome, other_other, hcfz', hcq, hc]; exact outcome_W_B_col _ _
        · left
          refine ⟨other z, v', by simp [hout], Or.inl hmv, by simpa using hcolz, ?_⟩
          intro τ'' cf'' h''
          simp only [other_other] at h''
          have h3 := hphz.symm.trans h''
          rw [hm] at h3; cases h3
  · left
    rcases eq_or_eq_other z j with hh | hh <;> subst j
    · obtain ⟨hy, -⟩ := zpart_moving hZ hj
      refine ⟨zpart_progress hZ hj hq, hco, by simpa [Function.update_apply, hne] using hpo, ?_⟩
      rcases hpho with h' | h' | ⟨τ', cf', h', hcw, hwqa, hzw⟩
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · refine Or.inr (Or.inr ⟨τ', cf', h', hcw, hwqa, ?_⟩)
        simpa using seg_sub2 hzw (seg_sub hzw hy) hq
    · have hyq : y = q := by
        rcases hpho with h' | h' | ⟨_, _, h', -⟩ <;> rw [hj] at h' <;>
          first | (cases h'; rfl) | cases h'
      subst hyq
      rw [hpo] at hq
      have := mem_segment_same hq
      subst this
      exact ⟨zpart_congr (g := g) rfl (by simp [Function.update_apply, hne']) rfl hZ, hco, by simp, by
        simpa [Function.update_apply, hne'] using hpho⟩
  · left
    rcases eq_or_eq_other z j with hh | hh <;> subst j
    · obtain ⟨hy, -⟩ := zpart_moving hZ hj
      refine ⟨zpart_arrive hZ hj, hco, by simpa [Function.update_apply, hne] using hpo, ?_⟩
      rcases hpho with h' | h' | ⟨τ', cf', h', hcw, hwqa, hzw⟩
      · exact Or.inl (by simpa [Function.update_apply, hne] using h')
      · exact Or.inr (Or.inl (by simpa [Function.update_apply, hne] using h'))
      · exact Or.inr (Or.inr ⟨τ', cf', by simpa [Function.update_apply, hne] using h', hcw, hwqa,
          by simpa using seg_sub hzw hy⟩)
    · have hyq : y = q := by
        rcases hpho with h' | h' | ⟨_, _, h', -⟩ <;> rw [hj] at h' <;>
          first | (cases h'; rfl) | cases h'
      subst hyq
      exact ⟨zpart_congr (g := g) rfl (by simp [Function.update_apply, hne'])
        (by simp [Function.update_apply, hne']) hZ, hco, by simp, Or.inl (by simp)⟩

theorem e1nq_G {z : Fin 2} {a q : P} {g : GS} (hI : GOwn g) (hE : E1N z a q g)
    (hp : g.pos z = q) (hno : ∀ τ cf, g.ph (other z) = .looked τ cf → (cf z).1 = q) : G q g := by
  obtain ⟨⟨hcz, -, hph⟩, hco, hpo, hpho⟩ := hE
  intro i
  rcases eq_or_eq_other z i with hh | hh <;> subst i
  · refine ⟨hp, ?_, ?_⟩
    · intro τ cf h
      have hown := hI z τ cf h
      have hcq : (cf (other z)).1 = q := by
        rcases hph with ⟨h', -⟩ | ⟨τ', cf', h', -, hc⟩ | ⟨_, h', -⟩ <;> rw [h] at h'
        · cases h'
        · simp only [GPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact hc
        · cases h'
      simp only [outcome, hown, hp, hcq]
      exact rule_dest_self q _ _
    · intro y h
      rcases hph with ⟨h', -⟩ | ⟨_, _, h', -⟩ | ⟨y', h', hy, -⟩ <;> rw [h] at h'
      · cases h'
      · cases h'
      · cases h'; rw [hp] at hy; exact mem_segment_same hy
  · refine ⟨hpo, ?_, ?_⟩
    · intro τ cf h
      have hown := hI (other z) τ cf h
      simp only [outcome, other_other, hown, hpo, hno τ cf h]
      exact rule_dest_self q _ _
    · intro y h
      rcases hpho with h' | h' | ⟨_, _, h', -⟩ <;> rw [h] at h' <;>
        first | (cases h'; rfl) | cases h'

/-- **A turn of the cycle from both-white** ends gathered, with frozen colours, or with one
robot about to go to its midpoint while the other, black, goes to its own, within `N - 1`. -/
theorem e1n_reach (r : Run) (hF : r.Fair) {z : Fin 2} {a q : P} (haq : a ≠ q) {N : ℕ}
    (hd : dist q a ≤ N) {t₀ : ℕ} (h₀ : E1N z a q (gst r t₀)) :
    ∃ t ≥ t₀, ExitN N (gst r t) := by
  have hstep := e1n_step z haq hd
  have hM : ∀ {L : GS → Prop}, (∀ g, ExitN N g → L g) →
      ∀ g adv ev, GOwn g → E1N z a q g → ¬ L (gstep g adv ev) → E1N z a q (gstep g adv ev) :=
    fun hL g adv ev hI hm hn => (hstep g adv ev hI hm).resolve_right (fun h => hn (hL _ h))
  -- stage Q: `z` at `q`
  have stQ : ∀ t, E1N z a q (gst r t) → (gst r t).pos z = q → ∃ t' ≥ t, ExitN N (gst r t') := by
    intro t ht hp
    by_cases hno : ∀ τ cf, (gst r t).ph (other z) = .looked τ cf → (cf z).1 = q
    · exact ⟨t, le_rfl, Or.inr (Or.inr ⟨q, e1nq_G (gown_gst r t) ht hp hno⟩)⟩
    · simp only [not_forall] at hno
      obtain ⟨τ, cf, hl, hx⟩ := hno
      refine exit_phaseN (M := fun g => E1N z a q g ∧ g.pos z = q) (L := ExitN N) r hF (other z)
        (fun ph => ∃ τ cf, ph = .looked τ cf ∧ (cf z).1 ≠ q) ?_ ?_ ⟨ht, hp⟩ ⟨τ, cf, hl, hx⟩
      · intro g adv ev hI ⟨hm, hpz⟩ hL
        have h' := (hstep g adv ev hI hm).resolve_right hL
        refine ⟨h', ?_⟩
        rcases gstep_cases g adv ev with h1 | ⟨j, rfl, hj, h1⟩ | ⟨j, τ', cf', rfl, hj, h1⟩ |
          ⟨j, q', y, rfl, hj, hq, h1⟩ | ⟨j, y, rfl, hj, h1⟩ <;> rw [h1] <;> try exact hpz
        · by_cases hjz : z = j
          · subst hjz
            obtain ⟨hy, -⟩ := zpart_moving hm.1 hj
            rw [hpz] at hy hq
            rw [mem_segment_same hy] at hq
            simpa using mem_segment_same hq
          · simpa [Function.update_apply, hjz] using hpz
        · by_cases hjz : z = j
          · subst hjz
            obtain ⟨hy, -⟩ := zpart_moving hm.1 hj
            rw [hpz] at hy
            simpa using mem_segment_same hy
          · simpa [Function.update_apply, hjz] using hpz
      · intro g adv ev hI ⟨hm, hpz⟩ ⟨τ, cf, hl, hx⟩ htr
        rcases hstep g adv ev hI hm with h | h
        · exfalso
          rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y, hj⟩
          · rw [hl] at hj; cases hj
          · rw [hl] at hj
            simp only [GPh.looked.injEq] at hj
            obtain ⟨rfl, rfl⟩ := hj
            obtain ⟨-, hco, hpo, hpho⟩ := hm
            have hown := hI (other z) τ cf hl
            have hcw : (cf z).2 = white := by
              rcases hpho with h' | h' | ⟨τ'', cf'', h', hc, -⟩ <;> rw [hl] at h'
              · cases h'
              · cases h'
              · simp only [GPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact hc
            have hout : (outcome cf (other z)).1 = black := by
              simp only [outcome, other_other, hown, hco, hpo]
              rw [show cf z = ((cf z).1, white) by rw [← hcw], rule_W_W (Ne.symm hx)]
            have hc' := h.2.1
            rw [gstep_compute_looked hl] at hc'
            simp [hout] at hc'
            exact white_ne_black hc'.symm
          · rw [hl] at hj; cases hj
        · exact h
  -- stage F: `z` holds a fresh snapshot (the other robot white at `q`)
  have stF : ∀ t, E1N z a q (gst r t) →
      (∃ τ cf, (gst r t).ph z = .looked τ cf ∧ cf (other z) = (q, white)) →
      ∃ t' ≥ t, ExitN N (gst r t') := by
    intro t ht hf
    obtain ⟨t₁, ht₁, h₁⟩ := exit_phaseN (M := E1N z a q)
      (L := fun g => ExitN N g ∨ (E1N z a q g ∧ g.pos z = q)) r hF z
      (fun ph => ∃ τ cf, ph = .looked τ cf ∧ cf (other z) = (q, white))
      (fun g adv ev hI hm hn => (hstep g adv ev hI hm).resolve_right (fun h => hn (Or.inl h)))
      (by
        intro g adv ev hI hm ⟨τ, cf, hl, hcf⟩ htr
        rcases hstep g adv ev hI hm with h | h
        · rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y, hj⟩
          · rw [hl] at hj; cases hj
          · rw [hl] at hj
            simp only [GPh.looked.injEq] at hj
            obtain ⟨rfl, rfl⟩ := hj
            have hown := hI z τ cf hl
            by_cases hx : g.pos z = q
            · right; refine ⟨h, ?_⟩
              rw [gstep_compute_looked hl]; exact hx
            · exfalso
              have hout : (outcome cf z).1 = black := by
                simp only [outcome, hown, hm.1.1, hcf]; rw [rule_W_W hx]
              have hc' := h.1.1
              rw [gstep_compute_looked hl] at hc'
              simp [hout] at hc'
              exact white_ne_black hc'.symm
          · rw [hl] at hj; cases hj
        · exact Or.inl h) ht hf
    rcases h₁ with h | ⟨h, hp⟩
    · exact ⟨t₁, ht₁, h⟩
    · obtain ⟨t₂, ht₂, h₂⟩ := stQ t₁ h hp
      exact ⟨t₂, by omega, h₂⟩
  -- stage I: `z` waits
  have stI : ∀ t, E1N z a q (gst r t) → (gst r t).ph z = .idle → ∃ t' ≥ t, ExitN N (gst r t') := by
    intro t ht hi
    obtain ⟨t₁, ht₁, h₁⟩ := exit_phaseN (M := E1N z a q)
      (L := fun g => ExitN N g ∨ (E1N z a q g ∧
        ∃ τ cf, g.ph z = .looked τ cf ∧ cf (other z) = (q, white))) r hF z
      (fun ph => ph = .idle) (fun g adv ev hI hm hn => (hstep g adv ev hI hm).resolve_right (fun h => hn (Or.inl h)))
      (by
        intro g adv ev hI hm hi htr
        rcases hstep g adv ev hI hm with h | h
        · right; refine ⟨h, ?_⟩
          rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y, hj⟩
          · rw [gstep_look_idle hj]
            exact ⟨adv.travel z, fun k => (g.pos k, g.col k), by simp, by simp [hm.2.2.1, hm.2.1]⟩
          · rw [hi] at hj; cases hj
          · rw [hi] at hj; cases hj
        · exact Or.inl h) ht hi
    rcases h₁ with h | ⟨h, hf⟩
    · exact ⟨t₁, ht₁, h⟩
    · obtain ⟨t₂, ht₂, h₂⟩ := stF t₁ h hf
      exact ⟨t₂, by omega, h₂⟩
  -- stage M: `z` moves
  have stM : ∀ t, E1N z a q (gst r t) → (∃ y, (gst r t).ph z = .moving y) →
      ∃ t' ≥ t, ExitN N (gst r t') := by
    intro t ht hmv
    obtain ⟨t₁, ht₁, h₁⟩ := exit_phaseN (M := E1N z a q)
      (L := fun g => ExitN N g ∨ (E1N z a q g ∧ g.ph z = .idle)) r hF z
      (fun ph => ∃ y, ph = .moving y) (fun g adv ev hI hm hn => (hstep g adv ev hI hm).resolve_right (fun h => hn (Or.inl h)))
      (by
        intro g adv ev hI hm ⟨y, hy⟩ htr
        rcases hstep g adv ev hI hm with h | h
        · right; refine ⟨h, ?_⟩
          rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y', hj⟩
          · rw [hy] at hj; cases hj
          · rw [hy] at hj; cases hj
          · rw [gstep_arrive_moving hj]; simp
        · exact Or.inl h) ht hmv
    rcases h₁ with h | ⟨h, hi⟩
    · exact ⟨t₁, ht₁, h⟩
    · obtain ⟨t₂, ht₂, h₂⟩ := stI t₁ h hi
      exact ⟨t₂, by omega, h₂⟩
  -- the start
  cases hph : (gst r t₀).ph z with
  | idle => exact stI t₀ h₀ hph
  | moving y => exact stM t₀ h₀ ⟨y, hph⟩
  | looked τ cf =>
    obtain ⟨t₁, ht₁, h₁⟩ := exit_phaseN (M := E1N z a q)
      (L := fun g => ExitN N g ∨ (E1N z a q g ∧ ∃ y, g.ph z = .moving y)) r hF z
      (fun ph => ∃ τ cf, ph = .looked τ cf) (fun g adv ev hI hm hn => (hstep g adv ev hI hm).resolve_right (fun h => hn (Or.inl h)))
      (by
        intro g adv ev hI hm ⟨τ, cf, hl⟩ htr
        rcases hstep g adv ev hI hm with h | h
        · right; refine ⟨h, ?_⟩
          rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y', hj⟩
          · rw [hl] at hj; cases hj
          · rw [gstep_compute_looked hj]; simp
          · rw [hl] at hj; cases hj
        · exact Or.inl h) h₀ ⟨τ, cf, hph⟩
    rcases h₁ with h | ⟨h, hmv⟩
    · exact ⟨t₁, ht₁, h⟩
    · obtain ⟨t₂, ht₂, h₂⟩ := stM t₁ h hmv
      exact ⟨t₂, by omega, h₂⟩

/-! ## The cycle: one white, the other black with a pending switch -/

/-- `z` white as in `ZPart`, holding (if anything) a snapshot of the other robot black; the other
robot black at `q`, holding a snapshot in which `z` is black (it will turn white). -/
def D1N (z : Fin 2) (a q : P) (g : GS) : Prop :=
  ZPart z a q g ∧ (∀ τ cf, g.ph z = .looked τ cf → (cf (other z)).2 = black) ∧
  g.col (other z) = black ∧ g.pos (other z) = q ∧
  (∃ τ cf, g.ph (other z) = .looked τ cf ∧ (cf z).2 = black)

theorem d1n_step (z : Fin 2) (a q : P) :
    ∀ g adv ev, GOwn g → D1N z a q g → D1N z a q (gstep g adv ev) ∨ E1N z a q (gstep g adv ev) := by
  intro g adv ev hI hD
  obtain ⟨hZ, hxb, hco, hpo, ⟨τo, cfo, hlo, hcfo⟩⟩ := hD
  have hne : other z ≠ z := other_ne z
  have hne' : z ≠ other z := (other_ne z).symm
  rcases gstep_cases g adv ev with h1 | ⟨j, rfl, hj, h1⟩ | ⟨j, τ, cf, rfl, hj, h1⟩ |
    ⟨j, q', y, rfl, hj, hq, h1⟩ | ⟨j, y, rfl, hj, h1⟩ <;> rw [h1]
  · exact Or.inl ⟨hZ, hxb, hco, hpo, ⟨τo, cfo, hlo, hcfo⟩⟩
  · left
    rcases eq_or_eq_other z j with hh | hh <;> subst j
    · refine ⟨zpart_look hZ hj hpo, ?_, hco, hpo, ⟨τo, cfo, by simpa [Function.update_apply, hne]
        using hlo, hcfo⟩⟩
      intro τ' cf' h'
      simp only [Function.update_self, GPh.looked.injEq] at h'
      obtain ⟨-, rfl⟩ := h'
      simpa using hco
    · rw [hlo] at hj; cases hj
  · rcases eq_or_eq_other z j with hh | hh <;> subst j
    · left
      have hown := hI z τ cf hj
      have hcq : (cf (other z)).1 = q := by
        rcases hZ.2.2 with ⟨h', -⟩ | ⟨τ', cf', h', -, hc⟩ | ⟨_, h', -⟩ <;> rw [hj] at h'
        · cases h'
        · simp only [GPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact hc
        · cases h'
      have hout : outcome cf z = (white, q) := by
        simp only [outcome, hown, hZ.1, hcq, hxb τ cf hj]
        exact Prod.ext (outcome_W_B_col _ _) (outcome_W_B_dest _ _)
      refine ⟨zpart_computeW hZ hI hj hout, ?_, by simpa [Function.update_apply, hne] using hco, hpo,
        ⟨τo, cfo, by simpa [Function.update_apply, hne] using hlo, hcfo⟩⟩
      intro τ' cf' h'; simp at h'
    · right
      rw [hlo] at hj
      simp only [GPh.looked.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      have hown := hI (other z) τo cfo hlo
      have hout : outcome cfo (other z) = (white, q) := by
        simp only [outcome, other_other, hown, hco, hpo, hcfo]; rw [rule_B_B]
      exact ⟨zpart_congr (g := g) (by simp [Function.update_apply, hne']) rfl
          (by simp [Function.update_apply, hne']) hZ, by simp [hout], hpo,
        Or.inr (Or.inl (by simp [hout, hown, hpo, stop_self']))⟩
  · left
    rcases eq_or_eq_other z j with hh | hh <;> subst j
    · refine ⟨zpart_progress hZ hj hq, ?_, hco, by simpa [Function.update_apply, hne] using hpo,
        ⟨τo, cfo, hlo, hcfo⟩⟩
      intro τ' cf' h'; rw [hj] at h'; cases h'
    · rw [hlo] at hj; cases hj
  · left
    rcases eq_or_eq_other z j with hh | hh <;> subst j
    · refine ⟨zpart_arrive hZ hj, ?_, by simpa [Function.update_apply, hne] using hco,
        by simpa [Function.update_apply, hne] using hpo,
        ⟨τo, cfo, by simpa [Function.update_apply, hne] using hlo, hcfo⟩⟩
      intro τ' cf' h'; simp at h'
    · rw [hlo] at hj; cases hj

theorem d1n_reach (r : Run) (hF : r.Fair) {z : Fin 2} {a q : P} {t₀ : ℕ}
    (h₀ : D1N z a q (gst r t₀)) : ∃ t ≥ t₀, E1N z a q (gst r t) := by
  refine exitN (M := D1N z a q) (L := E1N z a q) r hF (other z)
    (fun g adv ev hI hm hL => (d1n_step z a q g adv ev hI hm).resolve_right hL) ?_ h₀
  intro g adv ev hI hm htr
  rcases d1n_step z a q g adv ev hI hm with h | h
  · exfalso
    obtain ⟨-, -, hco, hpo, ⟨τo, cfo, hlo, hcfo⟩⟩ := id hm
    rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y, hj⟩
    · rw [hlo] at hj; cases hj
    · rw [hlo] at hj
      simp only [GPh.looked.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      have hown := hI (other z) τo cfo hlo
      have hout : (outcome cfo (other z)).1 = white := by
        simp only [outcome, other_other, hown, hco, hpo, hcfo]; rw [rule_B_B]
      have hc' := h.2.2.1
      rw [gstep_compute_looked hlo] at hc'
      simp [hout] at hc'
      exact white_ne_black hc'
    · rw [hlo] at hj; cases hj
  · exact h

/-! ## The cycle: both going to their midpoints, both black -/

/-- **Both black**, each moving to or sitting at its stopping point `v i`; the two stopping points
within `M`. -/
def BBM (v : Fin 2 → P) (M : ℝ) (g : GS) : Prop :=
  dist (v 0) (v 1) ≤ M ∧ ∀ i, g.col i = black ∧ (g.ph i = .moving (v i) ∨
    (g.pos i = v i ∧ (g.ph i = .idle ∨ ∃ τ cf, g.ph i = .looked τ cf)))

theorem hhn_step (x : Fin 2) (vy : P) (M : ℝ) :
    ∀ g adv ev, GOwn g → HHN x vy M g →
      HHN x vy M (gstep g adv ev) ∨ ∃ v, BBM v M (gstep g adv ev) := by
  intro g adv ev hI hH
  obtain ⟨hcx, ⟨τx, cfx, hlx, hox, hdx⟩, hcy, hy⟩ := hH
  have hne : other x ≠ x := other_ne x
  have hne' : x ≠ other x := (other_ne x).symm
  rcases gstep_cases g adv ev with h1 | ⟨j, rfl, hj, h1⟩ | ⟨j, τ, cf, rfl, hj, h1⟩ |
    ⟨j, q', y, rfl, hj, hq, h1⟩ | ⟨j, y, rfl, hj, h1⟩ <;> rw [h1]
  · exact Or.inl ⟨hcx, ⟨τx, cfx, hlx, hox, hdx⟩, hcy, hy⟩
  · rcases eq_or_eq_other x j with hh | hh <;> subst j
    · rw [hlx] at hj; cases hj
    · left
      have hpm : g.pos (other x) = vy := by
        rcases hy with h | ⟨h, -⟩
        · rw [hj] at h; cases h
        · exact h
      exact ⟨hcx, ⟨τx, cfx, by simpa [Function.update_apply, hne'] using hlx, hox, hdx⟩, hcy,
        Or.inr ⟨hpm, Or.inr ⟨adv.travel (other x), fun k => (g.pos k, g.col k), by simp,
          by simpa using hcx⟩⟩⟩
  · rcases eq_or_eq_other x j with hh | hh <;> subst j
    · right
      rw [hlx] at hj
      simp only [GPh.looked.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      set vx := stopPoint (cfx x).1 (outcome cfx x).2 τx 1 with hvx
      refine ⟨fun i => if i = x then vx else vy, ?_, ?_⟩
      · rcases fin_two' x with rfl | rfl
        · simpa using hdx
        · simpa [dist_comm] using hdx
      · intro i
        rcases eq_or_eq_other x i with hh | hh <;> subst i
        · exact ⟨by simp [hox], Or.inl (by simp [hvx])⟩
        · simp only [hne, if_false, Function.update_apply, ite_false]
          exact ⟨hcy, by
            rcases hy with h | ⟨hp, h | ⟨τ', cf', h, -⟩⟩
            · exact Or.inl h
            · exact Or.inr ⟨hp, Or.inl h⟩
            · exact Or.inr ⟨hp, Or.inr ⟨τ', cf', h⟩⟩⟩
    · left
      rcases hy with h | ⟨hpm, h | ⟨τ', cf', h, hcf⟩⟩ <;> rw [hj] at h
      · cases h
      · cases h
      · simp only [GPh.looked.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hown := hI (other x) τ cf hj
        have hout : outcome cf (other x) = (black, vy) := by
          simp only [outcome, other_other, hown, hcy, hpm, hcf]; rw [rule_B_W]
        exact ⟨by simpa [Function.update_apply, hne'] using hcx,
          ⟨τx, cfx, by simpa [Function.update_apply, hne'] using hlx, hox, hdx⟩, by simp [hout],
          Or.inl (by simp [hout, hown, hpm, stop_self'])⟩
  · rcases eq_or_eq_other x j with hh | hh <;> subst j
    · rw [hlx] at hj; cases hj
    · left
      have hym : y = vy := by
        rcases hy with h | ⟨-, h | ⟨_, _, h, -⟩⟩ <;> rw [hj] at h <;>
          first | (cases h; rfl) | cases h
      subst hym
      exact ⟨hcx, ⟨τx, cfx, hlx, hox, hdx⟩, hcy, Or.inl hj⟩
  · rcases eq_or_eq_other x j with hh | hh <;> subst j
    · rw [hlx] at hj; cases hj
    · left
      have hym : y = vy := by
        rcases hy with h | ⟨-, h | ⟨_, _, h, -⟩⟩ <;> rw [hj] at h <;>
          first | (cases h; rfl) | cases h
      subst hym
      exact ⟨hcx, ⟨τx, cfx, by simpa [Function.update_apply, hne'] using hlx, hox, hdx⟩, hcy,
        Or.inr ⟨by simp, Or.inl (by simp)⟩⟩

theorem hhn_reach (r : Run) (hF : r.Fair) {x : Fin 2} {vy : P} {M : ℝ} {t₀ : ℕ}
    (h₀ : HHN x vy M (gst r t₀)) : ∃ t ≥ t₀, ∃ v, BBM v M (gst r t) := by
  refine exitN (M := HHN x vy M) (L := fun g => ∃ v, BBM v M g) r hF x
    (fun g adv ev hI hm hL => (hhn_step x vy M g adv ev hI hm).resolve_right hL) ?_ h₀
  intro g adv ev hI hm htr
  obtain ⟨-, ⟨τx, cfx, hlx, -⟩, -⟩ := id hm
  rcases hhn_step x vy M g adv ev hI hm with h | h
  · exfalso
    obtain ⟨-, ⟨τ', cf', hl', -⟩, -⟩ := h
    rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ, cf, hj⟩ | ⟨rfl, y, hj⟩
    · rw [hlx] at hj; cases hj
    · rw [gstep_compute_looked hj] at hl'; simp at hl'
    · rw [hlx] at hj; cases hj
  · exact h

/-- Where both-black leads. -/
def ExitB (v : Fin 2 → P) (g : GS) : Prop :=
  AnyFrzAll g ∨ (∃ p, G p g) ∨ ∃ z, v z ≠ v (other z) ∧ D1N z (v z) (v (other z)) g

theorem bbm_step (v : Fin 2 → P) (M : ℝ) :
    ∀ g adv ev, GOwn g → BBM v M g → BBM v M (gstep g adv ev) ∨ ExitB v (gstep g adv ev) := by
  intro g adv ev hI hB
  obtain ⟨hdv, hB⟩ := hB
  rcases gstep_cases g adv ev with h1 | ⟨j, rfl, hj, h1⟩ | ⟨j, τ, cf, rfl, hj, h1⟩ |
    ⟨j, q', y, rfl, hj, hq, h1⟩ | ⟨j, y, rfl, hj, h1⟩ <;> rw [h1]
  · exact Or.inl ⟨hdv, hB⟩
  · left
    refine ⟨hdv, fun i => ?_⟩
    rcases eq_or_eq_other j i with hh | hh <;> subst i
    · have hp : g.pos j = v j := by
        rcases (hB j).2 with h | ⟨h, -⟩
        · rw [hj] at h; cases h
        · exact h
      exact ⟨(hB j).1, Or.inr ⟨hp, Or.inr ⟨adv.travel j, fun k => (g.pos k, g.col k), by simp⟩⟩⟩
    · simpa [Function.update_apply, other_ne j] using hB (other j)
  · obtain ⟨hcj, hj'⟩ := hB j
    have hpj : g.pos j = v j := by
      rcases hj' with h | ⟨h, -⟩
      · rw [hj] at h; cases h
      · exact h
    have hown := hI j τ cf hj
    rcases col_cases (cf (other j)).2 with hc | hc
    · left
      have hout : outcome cf j = (black, v j) := by
        simp only [outcome, hown, hcj, hpj, hc]; rw [rule_B_W]
      refine ⟨hdv, fun i => ?_⟩
      rcases eq_or_eq_other j i with hh | hh <;> subst i
      · exact ⟨by simp [hout], Or.inl (by simp [hout, hown, hpj, stop_self'])⟩
      · simpa [Function.update_apply, other_ne j] using hB (other j)
    · right
      have hout : outcome cf j = (white, v j) := by
        simp only [outcome, hown, hcj, hpj, hc]; rw [rule_B_B]
      have hmv : (Function.update g.ph j (GPh.moving (stopPoint (cf j).1 (outcome cf j).2 τ 1))) j =
          .moving (v j) := by simp [hout, hown, hpj, stop_self']
      have hcol : (Function.update g.col j (outcome cf j).1) j = white := by simp [hout]
      have hne : other j ≠ j := other_ne j
      have hoc : (Function.update g.col j (outcome cf j).1) (other j) = black := by
        simp [Function.update_apply, hne, (hB (other j)).1]
      have hop : (Function.update g.ph j (GPh.moving (stopPoint (cf j).1 (outcome cf j).2 τ 1)))
          (other j) = g.ph (other j) := by simp [Function.update_apply, hne]
      have hfrz : ∀ hb : (g.ph (other j) = .moving (v (other j)) ∨ (g.pos (other j) = v (other j) ∧
          (g.ph (other j) = .idle ∨ ∃ τ cf, g.ph (other j) = .looked τ cf ∧ (cf j).2 = white))),
          AnyFrzAll { g with col := (Function.update g.col j (outcome cf j).1),
                             ph := (Function.update g.ph j
                               (GPh.moving (stopPoint (cf j).1 (outcome cf j).2 τ 1))) } := by
        intro hb
        refine ⟨other j, v (other j), hoc, ?_, by simpa using hcol, ?_⟩
        · rcases hb with h | ⟨hp, h | ⟨τ', cf', h, hc'⟩⟩
          · exact Or.inl (hop.trans h)
          · exact Or.inr ⟨hp, Or.inl (hop.trans h)⟩
          · exact Or.inr ⟨hp, Or.inr ⟨τ', cf', hop.trans h, by simpa using hc'⟩⟩
        · intro τ'' cf'' h''
          simp only [other_other] at h''
          have h3 : (Function.update g.ph j
              (GPh.moving (stopPoint (cf j).1 (outcome cf j).2 τ 1))) j = _ := h''
          rw [hmv] at h3; cases h3
      obtain ⟨hco, ho⟩ := hB (other j)
      rcases ho with h | ⟨hpo, h | ⟨τ', cf', h⟩⟩
      · exact Or.inl (hfrz (Or.inl h))
      · exact Or.inl (hfrz (Or.inr ⟨hpo, Or.inl h⟩))
      · rcases col_cases (cf' j).2 with hc' | hc'
        · exact Or.inl (hfrz (Or.inr ⟨hpo, Or.inr ⟨τ', cf', h, hc'⟩⟩))
        · have hown' := hI (other j) τ' cf' h
          by_cases hv : v j = v (other j)
          · right; left
            refine ⟨v (other j), fun i => ?_⟩
            rcases eq_or_eq_other j i with hh | hh <;> subst i
            · refine ⟨by rw [hpj, hv], fun τ'' cf'' h'' => ?_, fun y h'' => ?_⟩
              · have h3 : (Function.update g.ph j
                    (GPh.moving (stopPoint (cf j).1 (outcome cf j).2 τ 1))) j = _ := h''
                rw [hmv] at h3; cases h3
              · have h3 : (Function.update g.ph j
                    (GPh.moving (stopPoint (cf j).1 (outcome cf j).2 τ 1))) j = _ := h''
                rw [hmv] at h3; cases h3; exact hv
            · refine ⟨hpo, fun τ'' cf'' h'' => ?_, fun y h'' => ?_⟩
              · have h3 := hop.symm.trans h''
                rw [h] at h3
                simp only [GPh.looked.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
                simp only [outcome, other_other, hown', hco, hpo, hc']
                rw [rule_B_B]
              · have h3 := hop.symm.trans h''
                rw [h] at h3; cases h3
          · right; right
            refine ⟨j, hv, ⟨hcol, by simpa [hpj] using right_mem_segment ℝ (v (other j)) (v j),
              Or.inr (Or.inr ⟨v j, hmv, by simpa [hpj] using left_mem_segment ℝ (v j) (v (other j)),
                Or.inl rfl⟩)⟩, ?_, hoc, hpo, ⟨τ', cf', hop.trans h, hc'⟩⟩
            intro τ'' cf'' h''
            have h3 : (Function.update g.ph j
                (GPh.moving (stopPoint (cf j).1 (outcome cf j).2 τ 1))) j = _ := h''
            rw [hmv] at h3; cases h3
  · left
    refine ⟨hdv, fun i => ?_⟩
    by_cases hij : i = j
    · subst hij
      obtain ⟨hc, hi⟩ := hB i
      have hy : y = v i := by
        rcases hi with h | ⟨-, h | ⟨_, _, h⟩⟩ <;> rw [hj] at h <;> first | (cases h; rfl) | cases h
      subst hy
      exact ⟨hc, Or.inl hj⟩
    · simpa [Function.update_apply, hij] using hB i
  · left
    refine ⟨hdv, fun i => ?_⟩
    by_cases hij : i = j
    · subst hij
      obtain ⟨hc, hi⟩ := hB i
      have hy : y = v i := by
        rcases hi with h | ⟨-, h | ⟨_, _, h⟩⟩ <;> rw [hj] at h <;> first | (cases h; rfl) | cases h
      subst hy
      exact ⟨hc, Or.inr ⟨by simp, Or.inl (by simp)⟩⟩
    · simpa [Function.update_apply, hij] using hB i

theorem bbm_reach (r : Run) (hF : r.Fair) {v : Fin 2 → P} {M : ℝ} {t₀ : ℕ}
    (h₀ : BBM v M (gst r t₀)) : ∃ t ≥ t₀, ExitB v (gst r t) := by
  have hstep := bbm_step v M
  -- stage F: robot 0 holds a snapshot of robot 1 black
  have stF : ∀ t, BBM v M (gst r t) →
      (∃ τ cf, (gst r t).ph 0 = .looked τ cf ∧ (cf (other 0)).2 = black) →
      ∃ t' ≥ t, ExitB v (gst r t') := by
    intro t ht hf
    refine exit_phaseN (M := BBM v M) (L := ExitB v) r hF 0
      (fun ph => ∃ τ cf, ph = .looked τ cf ∧ (cf (other 0)).2 = black)
      (fun g adv ev hI hm hL => (hstep g adv ev hI hm).resolve_right hL) ?_ ht hf
    intro g adv ev hI hm ⟨τ, cf, hl, hc⟩ htr
    rcases hstep g adv ev hI hm with h | h
    · exfalso
      rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y, hj⟩
      · rw [hl] at hj; cases hj
      · rw [hl] at hj
        simp only [GPh.looked.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        have hown := hI 0 τ cf hl
        have hout : (outcome cf 0).1 = white := by
          simp only [outcome, hown, (hm.2 0).1, hc]; rw [rule_B_B]
        have hc' := (h.2 0).1
        rw [gstep_compute_looked hl] at hc'
        simp [hout] at hc'
        exact white_ne_black hc'
      · rw [hl] at hj; cases hj
    · exact h
  -- stage I: robot 0 waits
  have stI : ∀ t, BBM v M (gst r t) → (gst r t).ph 0 = .idle → ∃ t' ≥ t, ExitB v (gst r t') := by
    intro t ht hi
    obtain ⟨t₁, ht₁, h₁⟩ := exit_phaseN (M := BBM v M)
      (L := fun g => ExitB v g ∨ (BBM v M g ∧
        ∃ τ cf, g.ph 0 = .looked τ cf ∧ (cf (other 0)).2 = black)) r hF 0
      (fun ph => ph = .idle)
      (fun g adv ev hI hm hn => (hstep g adv ev hI hm).resolve_right (fun h => hn (Or.inl h)))
      (by
        intro g adv ev hI hm hi htr
        rcases hstep g adv ev hI hm with h | h
        · right; refine ⟨h, ?_⟩
          rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y, hj⟩
          · rw [gstep_look_idle hj]
            exact ⟨adv.travel 0, fun k => (g.pos k, g.col k), by simp, by simpa using (hm.2 (other 0)).1⟩
          · rw [hi] at hj; cases hj
          · rw [hi] at hj; cases hj
        · exact Or.inl h) ht hi
    rcases h₁ with h | ⟨h, hf⟩
    · exact ⟨t₁, ht₁, h⟩
    · obtain ⟨t₂, ht₂, h₂⟩ := stF t₁ h hf
      exact ⟨t₂, by omega, h₂⟩
  -- stage M: robot 0 moves
  have stM : ∀ t, BBM v M (gst r t) → (∃ y, (gst r t).ph 0 = .moving y) →
      ∃ t' ≥ t, ExitB v (gst r t') := by
    intro t ht hmv
    obtain ⟨t₁, ht₁, h₁⟩ := exit_phaseN (M := BBM v M)
      (L := fun g => ExitB v g ∨ (BBM v M g ∧ g.ph 0 = .idle)) r hF 0
      (fun ph => ∃ y, ph = .moving y)
      (fun g adv ev hI hm hn => (hstep g adv ev hI hm).resolve_right (fun h => hn (Or.inl h)))
      (by
        intro g adv ev hI hm ⟨y, hy⟩ htr
        rcases hstep g adv ev hI hm with h | h
        · right; refine ⟨h, ?_⟩
          rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y', hj⟩
          · rw [hy] at hj; cases hj
          · rw [hy] at hj; cases hj
          · rw [gstep_arrive_moving hj]; simp
        · exact Or.inl h) ht hmv
    rcases h₁ with h | ⟨h, hi⟩
    · exact ⟨t₁, ht₁, h⟩
    · obtain ⟨t₂, ht₂, h₂⟩ := stI t₁ h hi
      exact ⟨t₂, by omega, h₂⟩
  cases hph : (gst r t₀).ph 0 with
  | idle => exact stI t₀ h₀ hph
  | moving y => exact stM t₀ h₀ ⟨y, hph⟩
  | looked τ cf =>
    obtain ⟨t₁, ht₁, h₁⟩ := exit_phaseN (M := BBM v M)
      (L := fun g => ExitB v g ∨ (BBM v M g ∧ ∃ y, g.ph 0 = .moving y)) r hF 0
      (fun ph => ∃ τ cf, ph = .looked τ cf)
      (fun g adv ev hI hm hn => (hstep g adv ev hI hm).resolve_right (fun h => hn (Or.inl h)))
      (by
        intro g adv ev hI hm ⟨τ, cf, hl⟩ htr
        rcases hstep g adv ev hI hm with h | h
        · right; refine ⟨h, ?_⟩
          rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y', hj⟩
          · rw [hl] at hj; cases hj
          · rw [gstep_compute_looked hj]; simp
          · rw [hl] at hj; cases hj
        · exact Or.inl h) h₀ ⟨τ, cf, hph⟩
    rcases h₁ with h | ⟨h, hmv⟩
    · exact ⟨t₁, ht₁, h⟩
    · obtain ⟨t₂, ht₂, h₂⟩ := stM t₁ h hmv
      exact ⟨t₂, by omega, h₂⟩

/-! ## The induction on the cycle measure, and the theorem -/

section MainN

variable (r : Run) (hF : r.Fair)
include hF

theorem frzAll_reachGN {t₀ : ℕ} (h : AnyFrzAll (gst r t₀)) : ReachG r t₀ := by
  obtain ⟨b, p, hb⟩ := h
  obtain ⟨t, ht, hG⟩ := frz_reachN r hF hb
  exact ⟨t, ht, p, hG⟩

/-- From both-black with stopping points within `M`: gathered, frozen, or a new turn of the
cycle from both-white, with the frame at distance at most `M`. -/
theorem bbm_reachE {v : Fin 2 → P} {M : ℝ} {t₀ : ℕ} (h : BBM v M (gst r t₀)) :
    ReachG r t₀ ∨ ∃ t ≥ t₀, ∃ z a q, a ≠ q ∧ dist q a ≤ M ∧ E1N z a q (gst r t) := by
  obtain ⟨t₁, ht₁, hz | ⟨p, hp⟩ | ⟨z, hv, hD⟩⟩ := bbm_reach r hF h
  · exact Or.inl (reachG_of ht₁ (frzAll_reachGN r hF hz))
  · exact Or.inl ⟨t₁, ht₁, p, hp⟩
  · obtain ⟨t₂, ht₂, hE⟩ := d1n_reach r hF hD
    refine Or.inr ⟨t₂, by omega, z, v z, v (other z), hv, ?_, hE⟩
    have hdv := h.1
    rcases fin_two' z with rfl | rfl
    · simpa [dist_comm] using hdv
    · simpa using hdv

/-- **The cycle terminates**: by strong induction on `N ≥ dist q a`. -/
theorem e1n_reachG : ∀ N : ℕ, ∀ t z a q, a ≠ q → dist q a ≤ N → E1N z a q (gst r t) →
    ReachG r t := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro t z a q haq hd hE
    obtain ⟨t₁, ht₁, hz | ⟨x, vy, hH⟩ | ⟨p, hp⟩⟩ := e1n_reach r hF haq hd hE
    · exact reachG_of ht₁ (frzAll_reachGN r hF hz)
    · obtain ⟨t₂, ht₂, v, hB⟩ := hhn_reach r hF hH
      rcases bbm_reachE r hF hB with hG | ⟨t₃, ht₃, z', a', q', haq', hd', hE'⟩
      · exact reachG_of (by omega) hG
      · have hpos : 0 < dist q' a' := dist_pos.2 (Ne.symm haq')
        have hN : 2 ≤ N := by
          have : (1 : ℝ) < N := by linarith
          have : 1 < N := by exact_mod_cast this
          omega
        have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        exact reachG_of (by omega) (ih (N - 1) (by omega) t₃ z' a' q' haq' (by rw [hcast]; exact hd') hE')
    · exact ⟨t₁, ht₁, p, hp⟩

/-- **Every fair event run reaches a gathered mode**, from every start, with any stopping
points. -/
theorem reach_GN : ReachG r 0 := by
  set u : Fin 2 → P := fun i => (r.c₀ i).1.1 with hu
  set c : Fin 2 → Fin 2 := fun i => (r.c₀ i).1.2 with hc
  have h0 : gst r 0 = ⟨u, c, fun _ => .idle⟩ := gst_zero r
  by_cases hpos : u 0 = u 1
  · refine ⟨0, le_rfl, u 0, ?_⟩
    rw [h0]
    intro i
    refine ⟨?_, (fun τ cf h => by simp at h), (fun y h => by simp at h)⟩
    rcases fin_two' i with rfl | rfl
    · rfl
    · exact hpos.symm
  · rcases col_cases (c 0) with h0c | h0c <;> rcases col_cases (c 1) with h1c | h1c
    · refine e1n_reachG r hF ⌈dist (u 1) (u 0)⌉₊ 0 0 (u 0) (u 1) hpos (Nat.le_ceil _) ?_
      rw [h0]
      exact ⟨⟨h0c, by simpa using right_mem_segment ℝ (u 1) (u 0), Or.inl ⟨rfl, Or.inl rfl⟩⟩,
        by simpa using h1c, rfl, Or.inl rfl⟩
    · refine frzAll_reachGN r hF ⟨1, u 1, ?_⟩
      rw [h0]
      exact ⟨h1c, Or.inr ⟨rfl, Or.inl rfl⟩, by simpa using h0c, (fun τ cf h => by simp at h)⟩
    · refine frzAll_reachGN r hF ⟨0, u 0, ?_⟩
      rw [h0]
      exact ⟨h0c, Or.inr ⟨rfl, Or.inl rfl⟩, by simpa using h1c, (fun τ cf h => by simp at h)⟩
    · have hB : BBM u (dist (u 0) (u 1)) (gst r 0) := by
        rw [h0]
        refine ⟨le_rfl, fun i => ?_⟩
        rcases fin_two' i with rfl | rfl
        · exact ⟨h0c, Or.inr ⟨rfl, Or.inl rfl⟩⟩
        · exact ⟨h1c, Or.inr ⟨rfl, Or.inl rfl⟩⟩
      rcases bbm_reachE r hF hB with hG | ⟨t₁, ht₁, z, a, q, haq, hd, hE⟩
      · exact hG
      · refine reachG_of (Nat.zero_le _) (e1n_reachG r hF ⌈dist (u 0) (u 1)⌉₊ t₁ z a q haq ?_ hE)
        exact hd.trans (Nat.le_ceil _)

/-- **Heriban's algorithm gathers under true ASYNC** (non-rigid moves, `δ = 1`, any frames, any
start): in every fair event run both robots are at one point from some time on. -/
theorem gathersN : ∃ p T, ∀ t ≥ T, ∀ i, r.pos t i = p := by
  obtain ⟨T, -, p, hG⟩ := reach_GN r hF
  refine ⟨p, T, fun t ht i => ?_⟩
  rw [pos_eq]
  exact (g_foreverN r hG t ht i).1

end MainN

/-- **Row 33 at the event level**: Heriban's program meets the gathering goal of the event model
in every fair run of the generated system (`axes_two_lights`: full lights, two colours,
non-rigid with `δ = 1`). -/
theorem heriban_async (r : Run) (hF : r.Fair) :
    ∃ T, r.HoldsFrom (gatheredAt axes_two_lights planeAlgorithm) T := by
  obtain ⟨p, T, h⟩ := gathersN r hF
  exact ⟨T, p, fun t ht i => h t ht i⟩

/-- **Re-targeting** (`Compose.Parts.gathers_of_event`, the parts form of the legacy
`PlaneEvents.gathers_of_event`): the event-level theorem discharges the
gathering goal on every fault-free **atomic-round** ASYNC run (`PlaneAsync.holdsRun`, the
assembler's ASYNC runs before 11 Nov 2026), for the generated system of row 33, from any start.
Since 11 Nov 2026 the generated model's ASYNC runs are event runs, and the rows rest on
`gathersN` directly (`HeribanTwoLightsSolves`). -/
theorem heriban_current_async_runs (c₀ : Configuration Sys (planeState axes_two_lights.memory))
    (e : PlaneRun axes_two_lights planeAlgorithm) (h0 : e.conf 0 = c₀)
    (hasync : PlaneAsync.holdsRun e)
    (hframes : (parts_two_lights.readings axes_two_lights goal_two_lights).frames _ _ e)
    (hnf : NoFaults e) : gatheringHolds (fun t i => (e.conf t i).1.1) :=
  Assemble.Plane.Compose.Parts.gathers_of_event parts_two_lights planeAlgorithm (by norm_num)
    (PlaneAlgo.noKeep_of_axes _ rfl) (fun r _ hF _ => heriban_async r hF) e h0 hasync hframes hnf

end MobilityMatters.Survey.Gathering.HeribanTwoLightsAsync
