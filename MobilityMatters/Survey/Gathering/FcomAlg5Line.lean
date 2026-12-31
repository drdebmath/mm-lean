module

public import MobilityMatters.Survey.Gathering.FcomAlg5

@[expose] public section

/-!
# Algorithm 5: the line through the two robots

Every destination of Algorithm 5 is `own + λ (other - own)` and every stopping point and every
progress point lies on the segment to the target, so every position, snapshot position and
target stays on the line `Lp u₀ e t = u₀ + t • e` (`‖e‖ = 1`) through the two starting points
(`OnLineG`).  On that line the global system is the one-dimensional system `LS`/`lstep`
(`absL_step`); the modes of `proof/gathering-fcom-alg5.md` are stated on it.
-/

namespace MobilityMatters.Survey.Gathering.FcomAlg5

open Classical MobilityMatters MobilityMatters.Common
open MobilityMatters.Plane hiding other
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Variants.Gathering.TwoFcomRendezvous (other other_zero other_one other_other
  other_ne eq_or_eq_other)

/-! ## The line -/

section Line

variable (u₀ e : P)

/-- The point of parameter `t`. -/
def Lp (t : ℝ) : P := u₀ + t • e

/-- The parameter of a point (its orthogonal projection). -/
noncomputable def prj (x : P) : ℝ := inner ℝ (x - u₀) e

variable {u₀ e}

theorem prj_Lp (he : ‖e‖ = 1) (t : ℝ) : prj u₀ e (Lp u₀ e t) = t := by
  simp only [prj, Lp, add_sub_cancel_left, inner_smul_left, real_inner_self_eq_norm_sq, he]
  simp

theorem dist_Lp (he : ‖e‖ = 1) (s t : ℝ) : dist (Lp u₀ e s) (Lp u₀ e t) = |s - t| := by
  rw [dist_eq_norm, Lp, Lp, show u₀ + s • e - (u₀ + t • e) = (s - t) • e by module, norm_smul,
    he, mul_one, Real.norm_eq_abs]

theorem Lp_affine (a b l : ℝ) :
    Lp u₀ e a + l • (Lp u₀ e b - Lp u₀ e a) = Lp u₀ e (a + l * (b - a)) := by
  simp only [Lp]; module

theorem Lp_inj (he : ‖e‖ = 1) {s t : ℝ} (h : Lp u₀ e s = Lp u₀ e t) : s = t := by
  have := congrArg (prj u₀ e) h
  rwa [prj_Lp he, prj_Lp he] at this

/-- The one-dimensional stopping point (`stopPoint` with `δ = 1`). -/
noncomputable def stop1 (a D τ : ℝ) : ℝ :=
  if 1 ≤ τ then D
  else if 0 ≤ τ ∧ 1 ≤ τ * |D - a| then a + τ * (D - a)
  else if 1 ≤ |D - a| then a + (1 / |D - a|) * (D - a)
  else D

theorem stopPoint_Lp (he : ‖e‖ = 1) (a D τ : ℝ) :
    stopPoint (Lp u₀ e a) (Lp u₀ e D) τ 1 = Lp u₀ e (stop1 a D τ) := by
  have hd : dist (Lp u₀ e a) (Lp u₀ e D) = |D - a| := by rw [dist_Lp he, abs_sub_comm]
  have hsub : Lp u₀ e D - Lp u₀ e a = (D - a) • e := by simp only [Lp]; module
  simp only [stopPoint, stop1, hd, zero_lt_one, true_and, hsub]
  split_ifs <;> first | rfl | (simp only [Lp, smul_smul]; module)

theorem mem_segment_Lp (he : ‖e‖ = 1) {a b : ℝ} {q : P}
    (h : q ∈ segment ℝ (Lp u₀ e a) (Lp u₀ e b)) :
    q = Lp u₀ e (prj u₀ e q) ∧ prj u₀ e q ∈ Set.uIcc a b := by
  rw [segment_eq_image'] at h
  obtain ⟨c, ⟨hc0, hc1⟩, rfl⟩ := h
  beta_reduce
  have hq : Lp u₀ e a + c • (Lp u₀ e b - Lp u₀ e a) = Lp u₀ e (a + c * (b - a)) := Lp_affine a b c
  rw [hq, prj_Lp he]
  refine ⟨rfl, ?_⟩
  rw [Set.mem_uIcc]
  rcases le_total a b with hab | hab
  · left; constructor <;> nlinarith
  · right; constructor <;> nlinarith

end Line

/-! ## The one-dimensional system -/

/-- The phase of a robot on the line. -/
inductive LPh where
  | idle : LPh
  | looked (τ : ℝ) (cf : Fin 2 → ℝ × Fin 3) : LPh
  | moving (y : ℝ) : LPh

/-- A state on the line: positions, colours, phases, terminated robots. -/
structure LS where
  pos : Fin 2 → ℝ
  col : Fin 2 → Fin 3
  ph : Fin 2 → LPh
  hal : Fin 2 → Prop

/-- A snapshot on the line. -/
abbrev LCF := Fin 2 → ℝ × Fin 3

/-- The distance robot `i` sees. -/
noncomputable def ld (cf : LCF) (i : Fin 2) : ℝ := |(cf (other i)).1 - (cf i).1|

/-- The destination of robot `i`. -/
noncomputable def ldest (cf : LCF) (i : Fin 2) : ℝ :=
  (cf i).1 + lam (ld cf i) (cf (other i)).2 * ((cf (other i)).1 - (cf i).1)

/-- The colour robot `i` writes. -/
noncomputable def lcol (cf : LCF) (i : Fin 2) : Fin 3 := newCol (ld cf i) (cf (other i)).2

/-- Robot `i` terminates. -/
def lhalt (cf : LCF) (i : Fin 2) : Prop := (cf (other i)).2 = cC ∧ ld cf i = 0

/-- The effect of an event on the line, ignoring terminated robots. -/
noncomputable def lstep0 (u₀ e : P) (l : LS) (adv : PlaneAdv 2) : Ev 2 P → LS
  | .idle => l
  | .look i =>
    match l.ph i with
    | .idle => { l with ph := Function.update l.ph i (.looked (adv.travel i)
        (fun j => (l.pos j, l.col j))) }
    | _ => l
  | .compute i =>
    match l.ph i with
    | .looked τ cf =>
      { l with col := Function.update l.col i (lcol cf i)
               ph := Function.update l.ph i (.moving (stop1 (cf i).1 (ldest cf i) τ))
               hal := Function.update l.hal i (l.hal i ∨ lhalt cf i) }
    | _ => l
  | .progress i q =>
    match l.ph i with
    | .moving y => if q ∈ segment ℝ (Lp u₀ e (l.pos i)) (Lp u₀ e y) then
        { l with pos := Function.update l.pos i (prj u₀ e q) } else l
    | _ => l
  | .arrive i =>
    match l.ph i with
    | .moving y => { l with pos := Function.update l.pos i y
                            ph := Function.update l.ph i .idle }
    | _ => l

/-- The effect of an event on the line. -/
noncomputable def lstep (u₀ e : P) (l : LS) (adv : PlaneAdv 2) (ev : Ev 2 P) : LS :=
  if ∃ i, ev.robot = some i ∧ l.hal i then l else lstep0 u₀ e l adv ev

/-- The phase on the line of a global phase. -/
noncomputable def absLPh (u₀ e : P) : GPh → LPh
  | .idle => .idle
  | .looked _ τ cf => .looked τ (fun j => (prj u₀ e (cf j).1, (cf j).2))
  | .moving y => .moving (prj u₀ e y)

/-- The state on the line of a global state. -/
noncomputable def absL (u₀ e : P) (g : GS) : LS :=
  ⟨fun i => prj u₀ e (g.pos i), g.col, fun i => absLPh u₀ e (g.ph i), g.hal⟩

/-- Every point of the global state is on the line, and every snapshot was taken with the
unit `1`. -/
def OnLineG (u₀ e : P) (g : GS) : Prop :=
  (∀ i, g.pos i = Lp u₀ e (prj u₀ e (g.pos i))) ∧
  (∀ i σ τ cf, g.ph i = .looked σ τ cf → σ = 1 ∧ ∀ j, (cf j).1 = Lp u₀ e (prj u₀ e (cf j).1)) ∧
  (∀ i y, g.ph i = .moving y → y = Lp u₀ e (prj u₀ e y))

/-- The frames of the adversary have the global unit. -/
def UnitOne (adv : PlaneAdv 2) : Prop := ∀ i, (adv.frames i).scale = 1

theorem gd_line (he : ‖e‖ = 1) {u₀ : P} (cf : CF) (i : Fin 2)
    (hcf : ∀ j, (cf j).1 = Lp u₀ e (prj u₀ e (cf j).1)) :
    gd 1 cf i = ld (fun j => (prj u₀ e (cf j).1, (cf j).2)) i := by
  simp only [gd, ld, one_mul]
  rw [hcf i, hcf (other i), dist_Lp he, abs_sub_comm, prj_Lp he, prj_Lp he]

theorem gdest_line (he : ‖e‖ = 1) {u₀ : P} (cf : CF) (i : Fin 2)
    (hcf : ∀ j, (cf j).1 = Lp u₀ e (prj u₀ e (cf j).1)) :
    gdest 1 cf i = Lp u₀ e (ldest (fun j => (prj u₀ e (cf j).1, (cf j).2)) i) := by
  rw [gdest, gd_line he cf i hcf]
  conv_lhs => rw [hcf i, hcf (other i)]
  rw [Lp_affine]
  rfl

/-- **The global system on the line is the one-dimensional system.** -/
theorem absL_step (he : ‖e‖ = 1) {u₀ : P} {g : GS} {adv : PlaneAdv 2} (ev : Ev 2 P)
    (hL : OnLineG u₀ e g) (hA : UnitOne adv) :
    OnLineG u₀ e (gstep g adv ev) ∧ absL u₀ e (gstep g adv ev) = lstep u₀ e (absL u₀ e g) adv ev := by
  obtain ⟨hp, hl, hm⟩ := hL
  unfold gstep lstep
  by_cases hh : ∃ i, ev.robot = some i ∧ g.hal i
  · rw [if_pos hh, if_pos (show ∃ i, ev.robot = some i ∧ (absL u₀ e g).hal i from hh)]
    exact ⟨⟨hp, hl, hm⟩, by first | rfl | trivial⟩
  rw [if_neg hh, if_neg (show ¬ ∃ i, ev.robot = some i ∧ (absL u₀ e g).hal i from hh)]
  have hph : ∀ i, (absL u₀ e g).ph i = absLPh u₀ e (g.ph i) := fun _ => rfl
  rcases ev with _ | i | i | ⟨i, q⟩ | i
  · exact ⟨⟨hp, hl, hm⟩, by first | rfl | trivial⟩
  · cases hgi : g.ph i with
    | idle =>
      simp only [gstep0, lstep0, hgi, hph, absLPh]
      refine ⟨⟨hp, fun j σ τ cf hj => ?_, fun j y hj => ?_⟩, ?_⟩
      · by_cases hji : j = i
        · subst hji
          simp only [Function.update_self, GPh.looked.injEq] at hj
          obtain ⟨rfl, -, rfl⟩ := hj
          exact ⟨hA j, fun k => hp k⟩
        · simp only [Function.update_of_ne hji] at hj; exact hl j σ τ cf hj
      · by_cases hji : j = i
        · subst hji; simp at hj
        · simp only [Function.update_of_ne hji] at hj; exact hm j y hj
      · simp only [absL]
        congr 1
        funext j
        by_cases hji : j = i
        · subst hji; simp [absLPh]
        · simp [Function.update_of_ne hji]
    | looked σ τ cf => simp only [gstep0, lstep0, hgi, hph, absLPh]; exact ⟨⟨hp, hl, hm⟩, by first | rfl | trivial⟩
    | moving y => simp only [gstep0, lstep0, hgi, hph, absLPh]; exact ⟨⟨hp, hl, hm⟩, by first | rfl | trivial⟩
  · cases hgi : g.ph i with
    | looked σ τ cf =>
      simp only [gstep0, lstep0, hgi, hph, absLPh]
      obtain ⟨hσ, hcf⟩ := hl i σ τ cf hgi
      subst hσ
      have htg : stopPoint (cf i).1 (gdest 1 cf i) τ 1 =
          Lp u₀ e (stop1 (prj u₀ e (cf i).1) (ldest (fun j => (prj u₀ e (cf j).1, (cf j).2)) i) τ) := by
        rw [gdest_line he cf i hcf]
        conv_lhs => rw [hcf i]
        exact stopPoint_Lp he _ _ _
      refine ⟨⟨hp, fun j σ' τ' cf' hj => ?_, fun j y hj => ?_⟩, ?_⟩
      · by_cases hji : j = i
        · subst hji; simp at hj
        · simp only [Function.update_of_ne hji] at hj; exact hl j σ' τ' cf' hj
      · by_cases hji : j = i
        · subst hji
          simp only [Function.update_self, GPh.moving.injEq] at hj
          rw [← hj, htg, prj_Lp he]
        · simp only [Function.update_of_ne hji] at hj; exact hm j y hj
      · simp only [absL]
        congr 1
        · funext j
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self, gcol, lcol]
            rw [gd_line he cf j hcf]
          · simp [Function.update_of_ne hji]
        · funext j
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self, absLPh]
            rw [htg, prj_Lp he]
          · simp [Function.update_of_ne hji]
        · funext j
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self, ghalt, lhalt]
            rw [gd_line he cf j hcf]
          · simp [Function.update_of_ne hji]
    | idle => simp only [gstep0, lstep0, hgi, hph, absLPh]; exact ⟨⟨hp, hl, hm⟩, by first | rfl | trivial⟩
    | moving y => simp only [gstep0, lstep0, hgi, hph, absLPh]; exact ⟨⟨hp, hl, hm⟩, by first | rfl | trivial⟩
  · cases hgi : g.ph i with
    | moving y =>
      simp only [gstep0, lstep0, hgi, hph, absLPh]
      have hseg : (q ∈ segment ℝ (g.pos i) y) ↔
          q ∈ segment ℝ (Lp u₀ e ((absL u₀ e g).pos i)) (Lp u₀ e (prj u₀ e y)) := by
        simp only [absL]; rw [← hp i, ← hm i y hgi]
      by_cases hq : q ∈ segment ℝ (g.pos i) y
      · rw [if_pos hq, if_pos (hseg.1 hq)]
        have hq' := (mem_segment_Lp he (hseg.1 hq)).1
        refine ⟨⟨fun j => ?_, hl, hm⟩, ?_⟩
        · by_cases hji : j = i
          · subst hji; simpa using hq'
          · simp only [Function.update_of_ne hji]; exact hp j
        · simp only [absL]
          congr 1
          funext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [Function.update_of_ne hji]
      · rw [if_neg hq, if_neg (fun h => hq (hseg.2 h))]
        exact ⟨⟨hp, hl, hm⟩, by first | rfl | trivial⟩
    | idle => simp only [gstep0, lstep0, hgi, hph, absLPh]; exact ⟨⟨hp, hl, hm⟩, by first | rfl | trivial⟩
    | looked σ τ cf => simp only [gstep0, lstep0, hgi, hph, absLPh]; exact ⟨⟨hp, hl, hm⟩, by first | rfl | trivial⟩
  · cases hgi : g.ph i with
    | moving y =>
      simp only [gstep0, lstep0, hgi, hph, absLPh]
      refine ⟨⟨fun j => ?_, fun j σ τ cf hj => ?_, fun j y' hj => ?_⟩, ?_⟩
      · by_cases hji : j = i
        · subst hji; simp only [Function.update_self]; exact hm j y hgi
        · simp only [Function.update_of_ne hji]; exact hp j
      · by_cases hji : j = i
        · subst hji; simp at hj
        · simp only [Function.update_of_ne hji] at hj; exact hl j σ τ cf hj
      · by_cases hji : j = i
        · subst hji; simp at hj
        · simp only [Function.update_of_ne hji] at hj; exact hm j y' hj
      · simp only [absL]
        congr 1
        · funext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [Function.update_of_ne hji]
        · funext j
          by_cases hji : j = i
          · subst hji; simp [absLPh]
          · simp [Function.update_of_ne hji]
    | idle => simp only [gstep0, lstep0, hgi, hph, absLPh]; exact ⟨⟨hp, hl, hm⟩, by first | rfl | trivial⟩
    | looked σ τ cf => simp only [gstep0, lstep0, hgi, hph, absLPh]; exact ⟨⟨hp, hl, hm⟩, by first | rfl | trivial⟩

end MobilityMatters.Survey.Gathering.FcomAlg5
