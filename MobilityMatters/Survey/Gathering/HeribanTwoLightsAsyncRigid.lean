module

public import MobilityMatters.Survey.Gathering.HeribanTwoLightsAsync

@[expose] public section

/-!
# Heriban's two-light rendezvous gathers under true ASYNC with rigid moves

The positive example of the ASYNC prototype (`proof/plane-async-prototype.md`).  The program is
Algorithm 1 of [Heriban2018Optimally] (`HeribanTwoLights.planeAlgorithm`), run in the event
model of `Assemble/PlaneAsync.lean`, from **every** start (any positions, any colours, every
robot waiting), with every frame the adversary likes, under the restriction that the adversary
lets every move reach its destination (`Rigid`: the travel it chooses is at least `1`).

The proof works on the global transition system `GS`/`gstep` of `HeribanTwoLightsAsync`
(`abs_run`).  It is a proof by **modes**: predicates on the global state, each preserved by every
event until the state enters a later mode, and each left for good when a designated robot makes
its next phase transition, which fairness forces (`exit`).  The modes follow the configuration
graph of [Heriban2018Optimally] §4, specialised to rigid moves, where it has no cycle:

* `G p`: both robots at `p`, every pending destination and every target is `p` (absorbing);
* `Frz b p`: colours frozen, `b` black heading to or sitting at `p`, the other white;
* `ConvB m`, `HH x m`: both robots heading to the midpoint `m` after a white-white look;
* `E1a`, `E1b`: both white after a black-to-white desynchronisation;
* `D1`: one robot white, the other black with a pending switch to white;
* `BB`: both black.
-/

namespace MobilityMatters.Survey.Gathering.HeribanTwoLightsAsync

open Classical MobilityMatters MobilityMatters.Common
open MobilityMatters.Plane hiding other
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Survey.Gathering.HeribanTwoLights
open MobilityMatters.Variants.Gathering.TwoFcomRendezvous (other other_zero other_one other_other
  other_ne eq_or_eq_other)

/-! ## Colours and the rule -/

theorem col_cases (c : Fin 2) : c = white ∨ c = black := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem white_ne_black : white ≠ black := by decide

theorem rule_W_eq (p : P) (b : Fin 2) : rule p p white b = (white, p) := by
  simp [rule]

theorem rule_W_W {p q : P} (h : p ≠ q) : rule p q white white = (black, Plane.midpoint p q) := by
  simp [rule, h]

theorem rule_W_B {p q : P} (h : p ≠ q) : rule p q white black = (white, q) := by
  simp [rule, h, white, black]

theorem rule_B_B (p q : P) : rule p q black black = (white, p) := by
  simp [rule, white, black]

theorem rule_B_W (p q : P) : rule p q black white = (black, p) := by
  simp [rule, white, black]

theorem rule_dest_self (p : P) (a b : Fin 2) : (rule p p a b).2 = p := by
  unfold rule
  simp only [ite_true]
  split_ifs <;> rfl

theorem stop_rigid (p D : P) {τ : ℝ} (h : 1 ≤ τ) : stopPoint p D τ 1 = D := by
  simp [stopPoint, h]

theorem stop_self' (p : P) (τ : ℝ) : stopPoint p p τ 1 = p := by
  unfold stopPoint
  split_ifs <;> simp

theorem midpoint_ne_left {p q : P} (h : p ≠ q) : Plane.midpoint p q ≠ p := by
  intro hm
  apply h
  have h2 : (2 : ℝ) • Plane.midpoint p q = p + q := by
    simp only [Plane.midpoint, smul_smul]; norm_num
  rw [hm, two_smul] at h2
  exact (add_left_cancel h2)

theorem fin_two' (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

theorem other_eq_iff {i j : Fin 2} : j ≠ i ↔ j = other i := by
  fin_cases i <;> fin_cases j <;> decide

/-! ## The global steps -/

/-- The adversary lets every move reach its destination. -/
def Rigid (adv : PlaneAdv 2) : Prop := ∀ i, 1 ≤ adv.travel i

/-- The invariant of the reachable global states: a robot holding a snapshot has not moved nor
changed colour since, and the travel recorded at its *Look* is a full one. -/
def GInv (g : GS) : Prop :=
  ∀ i τ cf, g.ph i = .looked τ cf → cf i = (g.pos i, g.col i) ∧ 1 ≤ τ

/-- A phase transition of robot `i`: a *Look* of a waiting robot, a *Compute* of a robot holding
a snapshot, an arrival of a moving robot. -/
def GTrans (g : GS) (ev : Ev 2 P) (i : Fin 2) : Prop :=
  (ev = .look i ∧ g.ph i = .idle) ∨ (ev = .compute i ∧ ∃ τ cf, g.ph i = .looked τ cf) ∨
    (ev = .arrive i ∧ ∃ y, g.ph i = .moving y)

theorem gstep_look_idle {g : GS} {adv : PlaneAdv 2} {i : Fin 2} (h : g.ph i = .idle) :
    gstep g adv (.look i) =
      { g with ph := (Function.update g.ph i (.looked (adv.travel i) (fun j => (g.pos j, g.col j)))) } := by
  simp [gstep, h]

theorem gstep_compute_looked {g : GS} {adv : PlaneAdv 2} {i : Fin 2} {τ : ℝ}
    {cf : Fin 2 → P × Fin 2} (h : g.ph i = .looked τ cf) :
    gstep g adv (.compute i) =
      { g with col := (Function.update g.col i (outcome cf i).1),
               ph := (Function.update g.ph i (.moving (stopPoint (cf i).1 (outcome cf i).2 τ 1))) } := by
  simp [gstep, h]

theorem gstep_progress_moving {g : GS} {adv : PlaneAdv 2} {i : Fin 2} {q y : P}
    (h : g.ph i = .moving y) (hq : q ∈ segment ℝ (g.pos i) y) :
    gstep g adv (.progress i q) = { g with pos := Function.update g.pos i q } := by
  simp [gstep, h, hq]

theorem gstep_arrive_moving {g : GS} {adv : PlaneAdv 2} {i : Fin 2} {y : P}
    (h : g.ph i = .moving y) :
    gstep g adv (.arrive i) =
      { g with pos := (Function.update g.pos i y), ph := (Function.update g.ph i .idle) } := by
  simp [gstep, h]

/-- **Every step is one of five kinds**: nothing changes, a *Look*, a *Compute*, a progress or
an arrival of one robot. -/
theorem gstep_cases (g : GS) (adv : PlaneAdv 2) (ev : Ev 2 P) :
    gstep g adv ev = g ∨
    (∃ i, ev = .look i ∧ g.ph i = .idle ∧ gstep g adv ev =
      { g with ph := (Function.update g.ph i (.looked (adv.travel i) (fun j => (g.pos j, g.col j)))) }) ∨
    (∃ i τ cf, ev = .compute i ∧ g.ph i = .looked τ cf ∧ gstep g adv ev =
      { g with col := (Function.update g.col i (outcome cf i).1),
               ph := (Function.update g.ph i (.moving (stopPoint (cf i).1 (outcome cf i).2 τ 1))) }) ∨
    (∃ i q y, ev = .progress i q ∧ g.ph i = .moving y ∧ q ∈ segment ℝ (g.pos i) y ∧
      gstep g adv ev = { g with pos := (Function.update g.pos i q) }) ∨
    (∃ i y, ev = .arrive i ∧ g.ph i = .moving y ∧ gstep g adv ev =
      { g with pos := (Function.update g.pos i y), ph := (Function.update g.ph i .idle) }) := by
  rcases ev with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl rfl
  · cases h : g.ph i with
    | idle => exact Or.inr (Or.inl ⟨i, rfl, h, gstep_look_idle h⟩)
    | looked τ cf => left; simp [gstep, h]
    | moving y => left; simp [gstep, h]
  · cases h : g.ph i with
    | looked τ cf => exact Or.inr (Or.inr (Or.inl ⟨i, τ, cf, rfl, h, gstep_compute_looked h⟩))
    | idle => left; simp [gstep, h]
    | moving y => left; simp [gstep, h]
  · cases h : g.ph i with
    | moving y =>
      by_cases hq : q ∈ segment ℝ (g.pos i) y
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, q, y, rfl, h, hq,
          gstep_progress_moving h hq⟩)))
      · left; simp [gstep, h, hq]
    | idle => left; simp [gstep, h]
    | looked τ cf => left; simp [gstep, h]
  · cases h : g.ph i with
    | moving y => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, y, rfl, h, gstep_arrive_moving h⟩)))
    | idle => left; simp [gstep, h]
    | looked τ cf => left; simp [gstep, h]

/-- The phase of a robot changes only at its own phase transitions. -/
theorem ph_stable (g : GS) (adv : PlaneAdv 2) (ev : Ev 2 P) (i : Fin 2) (h : ¬ GTrans g ev i) :
    (gstep g adv ev).ph i = g.ph i := by
  rcases gstep_cases g adv ev with h1 | ⟨j, rfl, hj, h1⟩ | ⟨j, τ, cf, rfl, hj, h1⟩ |
    ⟨j, q, y, rfl, hj, hq, h1⟩ | ⟨j, y, rfl, hj, h1⟩ <;> rw [h1]
  · by_cases hij : i = j
    · subst hij; exact absurd (Or.inl ⟨rfl, hj⟩) h
    · simp [Function.update_apply, hij]
  · by_cases hij : i = j
    · subst hij; exact absurd (Or.inr (Or.inl ⟨rfl, τ, cf, hj⟩)) h
    · simp [Function.update_apply, hij]
  · by_cases hij : i = j
    · subst hij; exact absurd (Or.inr (Or.inr ⟨rfl, y, hj⟩)) h
    · simp [Function.update_apply, hij]

/-- The invariant is preserved by every step with full travel. -/
theorem ginv_step {g : GS} {adv : PlaneAdv 2} (ev : Ev 2 P) (hI : GInv g) (hR : Rigid adv) :
    GInv (gstep g adv ev) := by
  intro i τ' cf' hph
  rcases gstep_cases g adv ev with h1 | ⟨j, rfl, hj, h1⟩ | ⟨j, τ, cf, rfl, hj, h1⟩ |
    ⟨j, q, y, rfl, hj, hq, h1⟩ | ⟨j, y, rfl, hj, h1⟩ <;> rw [h1] at hph ⊢
  · exact hI i τ' cf' hph
  · by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, Phase.looked.injEq] at hph
      simp only [Function.update_self, GPh.looked.injEq] at hph
      obtain ⟨rfl, rfl⟩ := hph
      exact ⟨rfl, hR i⟩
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

/-! ## Runs: the invariant, fairness, and leaving a mode -/

/-- The adversary of a run lets every move reach its destination. -/
def RunRigid (r : Run) : Prop := ∀ m, Rigid (r.adv m)

theorem ginv_gst (r : Run) (hR : RunRigid r) : ∀ t, GInv (gst r t) := by
  intro t
  induction t with
  | zero => intro i τ cf h; simp [gst_zero] at h
  | succ t ih => rw [gst_succ]; exact ginv_step _ ih (hR t)

/-- **Fairness forces phase transitions**: every robot makes a phase transition after every
time. -/
theorem fair_trans (r : Run) (hF : r.Fair) (i : Fin 2) (T : ℕ) :
    ∃ t ≥ T, GTrans (gst r t) (r.ev t) i := by
  obtain ⟨t, ht, hc⟩ := hF i T
  rw [completes_iff] at hc
  exact ⟨t, ht, Or.inr (Or.inr hc)⟩

/-- **Leaving a mode.**  If the mode `M` is preserved by every step (or the state enters `L`),
and every phase transition of robot `i` from `M` enters `L`, then a fair run in `M` enters `L`. -/
theorem exit (r : Run) (hF : r.Fair) (hR : RunRigid r) {M L : GS → Prop} (i : Fin 2)
    (hM : ∀ g adv ev, GInv g → Rigid adv → M g → ¬ L (gstep g adv ev) → M (gstep g adv ev))
    (hT : ∀ g adv ev, GInv g → Rigid adv → M g → GTrans g ev i → L (gstep g adv ev))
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
      exact hM _ _ _ (ginv_gst r hR t) (hR t) ih hL
  obtain ⟨t, ht, htr⟩ := fair_trans r hF i t₀
  have := hT _ (r.adv t) (r.ev t) (ginv_gst r hR t) (hR t) (hall t ht) htr
  rw [← gst_succ] at this
  exact hno (t + 1) (by omega) this

/-- **Leaving a sub-mode fixed by the phase of robot `i`.**  The phase of `i` only changes at its
own transitions, so it suffices that the mode `M` is preserved (or `L` entered) and that a
transition of `i` from `M` with phase in `Φ` enters `L`. -/
theorem exit_phase (r : Run) (hF : r.Fair) (hR : RunRigid r) {M L : GS → Prop} (i : Fin 2)
    (Φ : GPh → Prop)
    (hM : ∀ g adv ev, GInv g → Rigid adv → M g → ¬ L (gstep g adv ev) → M (gstep g adv ev))
    (hT : ∀ g adv ev, GInv g → Rigid adv → M g → Φ (g.ph i) → GTrans g ev i →
      L (gstep g adv ev))
    {t₀ : ℕ} (h₀ : M (gst r t₀)) (hΦ : Φ ((gst r t₀).ph i)) : ∃ t ≥ t₀, L (gst r t) := by
  refine exit (M := fun g => M g ∧ Φ (g.ph i)) r hF hR i ?_ ?_ ⟨h₀, hΦ⟩
  · intro g adv ev hI hRa ⟨hm, hφ⟩ hL
    refine ⟨hM g adv ev hI hRa hm hL, ?_⟩
    by_cases htr : GTrans g ev i
    · exact absurd (hT g adv ev hI hRa hm hφ htr) hL
    · rw [ph_stable g adv ev i htr]; exact hφ
  · intro g adv ev hI hRa ⟨hm, hφ⟩ htr
    exact hT g adv ev hI hRa hm hφ htr

/-! ## The gathered mode -/

/-- Both robots at `p`, every pending destination and every target is `p`. -/
def G (p : P) (g : GS) : Prop :=
  ∀ i, g.pos i = p ∧ (∀ τ cf, g.ph i = .looked τ cf → (outcome cf i).2 = p) ∧
    (∀ y, g.ph i = .moving y → y = p)

theorem mem_segment_same {x q : P} (h : q ∈ segment ℝ x x) : q = x := by
  rw [segment_same] at h; exact h

/-- **The gathered mode is absorbing.** -/
theorem g_step (p : P) : ∀ g adv ev, GInv g → Rigid adv → G p g → G p (gstep g adv ev) := by
  intro g adv ev hI _ hG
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
        have hcf := (hI i τ cf hj).1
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

theorem g_forever (r : Run) (hR : RunRigid r) {p : P} {t₀ : ℕ} (h : G p (gst r t₀)) :
    ∀ t ≥ t₀, G p (gst r t) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih => rw [gst_succ]; exact g_step p _ _ _ (ginv_gst r hR t) (hR t) ih

/-! ## Frozen colours -/

/-- **Frozen colours**: `b` is black and is moving to `p` or waits at `p` (holding, if anything,
a snapshot in which the other robot is white); the other robot is white and holds, if anything,
a snapshot that keeps it white. -/
def Frz (b : Fin 2) (p : P) (g : GS) : Prop :=
  g.col b = black ∧
  (g.ph b = .moving p ∨ (g.pos b = p ∧ (g.ph b = .idle ∨
    ∃ τ cf, g.ph b = .looked τ cf ∧ (cf (other b)).2 = white))) ∧
  g.col (other b) = white ∧
  (∀ τ cf, g.ph (other b) = .looked τ cf → (outcome cf (other b)).1 = white)

theorem outcome_W_B_col (x z : P) : (rule x z white black).1 = white := by
  by_cases h : x = z
  · subst h; rw [rule_W_eq]
  · rw [rule_W_B h]

theorem outcome_W_B_dest (x z : P) : (rule x z white black).2 = z := by
  by_cases h : x = z
  · subst h; rw [rule_W_eq]
  · rw [rule_W_B h]

/-- **Frozen colours stay frozen.** -/
theorem frz_step (b : Fin 2) (p : P) :
    ∀ g adv ev, GInv g → Rigid adv → Frz b p g → Frz b p (gstep g adv ev) := by
  intro g adv ev hI _ hM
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
        have hown := (hI j τ cf hj).1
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

/-- Frozen colours with `b` at `p`. -/
def FzA (b : Fin 2) (p : P) (g : GS) : Prop := Frz b p g ∧ g.pos b = p

theorem frz_moving_eq {b : Fin 2} {p : P} {g : GS} (h : Frz b p g) {y : P}
    (hy : g.ph b = .moving y) : y = p := by
  rcases h.2.1 with h' | ⟨-, h' | ⟨_, _, h', -⟩⟩ <;> rw [hy] at h' <;>
    first | (cases h'; rfl) | cases h'

theorem fza_step (b : Fin 2) (p : P) :
    ∀ g adv ev, GInv g → Rigid adv → FzA b p g → FzA b p (gstep g adv ev) := by
  intro g adv ev hI hR ⟨hM, hpb⟩
  refine ⟨frz_step b p g adv ev hI hR hM, ?_⟩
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
theorem frz_to_fza (b : Fin 2) (p : P) :
    ∀ g adv ev, GInv g → Rigid adv → Frz b p g → GTrans g ev b → FzA b p (gstep g adv ev) := by
  intro g adv ev hI hR hM htr
  refine ⟨frz_step b p g adv ev hI hR hM, ?_⟩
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

/-- **Frozen colours gather** (rigid moves): the white robot's next full cycle after `b` has
settled at `p` takes it to `p`. -/
theorem frz_reach (r : Run) (hF : r.Fair) (hR : RunRigid r) {b : Fin 2} {p : P} {t₀ : ℕ}
    (h₀ : Frz b p (gst r t₀)) : ∃ t ≥ t₀, G p (gst r t) := by
  set w := other b with hw
  have hstay : ∀ g adv ev, GInv g → Rigid adv → FzA b p g → ∀ {L : GS → Prop},
      ¬ L (gstep g adv ev) → FzA b p (gstep g adv ev) :=
    fun g adv ev hI hRa hm _ _ => fza_step b p g adv ev hI hRa hm
  -- `b` settles at `p`
  obtain ⟨t₁, ht₁, h₁⟩ := exit (M := Frz b p) (L := FzA b p) r hF hR b
    (fun g adv ev hI hRa hm _ => frz_step b p g adv ev hI hRa hm) (frz_to_fza b p) h₀
  -- the white robot gets to waiting
  have hidle : ∃ t ≥ t₁, FzA b p (gst r t) ∧ (gst r t).ph w = .idle := by
    have hmov : ∀ {t}, FzA b p (gst r t) → (∃ y, (gst r t).ph w = .moving y) →
        ∃ t' ≥ t, FzA b p (gst r t') ∧ (gst r t').ph w = .idle := by
      intro t hA ⟨y, hy⟩
      exact exit_phase (M := FzA b p) (L := fun g => FzA b p g ∧ g.ph w = .idle) r hF hR w
        (fun ph => ∃ y, ph = .moving y) (fun g adv ev hI hRa hm _ => fza_step b p g adv ev hI hRa hm)
        (by
          intro g adv ev hI hRa hm ⟨y, hy⟩ htr
          refine ⟨fza_step b p g adv ev hI hRa hm, ?_⟩
          rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ, cf, hj⟩ | ⟨rfl, y', hj⟩
          · rw [hj] at hy; cases hy
          · rw [hj] at hy; cases hy
          · rw [gstep_arrive_moving hj]; simp) hA ⟨y, hy⟩
    cases hph : (gst r t₁).ph w with
    | idle => exact ⟨t₁, le_rfl, h₁, hph⟩
    | moving y =>
      obtain ⟨t', ht', h'⟩ := hmov h₁ ⟨y, hph⟩
      exact ⟨t', by omega, h'⟩
    | looked τ cf =>
      obtain ⟨t₂, ht₂, h₂, y, hy⟩ := exit_phase (M := FzA b p)
        (L := fun g => FzA b p g ∧ ∃ y, g.ph w = .moving y) r hF hR w
        (fun ph => ∃ τ cf, ph = .looked τ cf) (fun g adv ev hI hRa hm _ => fza_step b p g adv ev hI hRa hm)
        (by
          intro g adv ev hI hRa hm ⟨τ, cf, hl⟩ htr
          refine ⟨fza_step b p g adv ev hI hRa hm, ?_⟩
          rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y', hj⟩
          · rw [hj] at hl; cases hl
          · rw [gstep_compute_looked hj]; simp
          · rw [hj] at hl; cases hl) h₁ ⟨τ, cf, hph⟩
      obtain ⟨t', ht', h'⟩ := hmov h₂ ⟨y, hy⟩
      exact ⟨t', by omega, h'⟩
  obtain ⟨t₂, ht₂, h₂, hi₂⟩ := hidle
  -- it looks: a fresh snapshot of `b` at `p`
  obtain ⟨t₃, ht₃, h₃, τ, cf, hl₃, hcf₃⟩ := exit_phase (M := FzA b p)
    (L := fun g => FzA b p g ∧ ∃ τ cf, g.ph w = .looked τ cf ∧ cf b = (p, black)) r hF hR w
    (fun ph => ph = .idle) (fun g adv ev hI hRa hm _ => fza_step b p g adv ev hI hRa hm)
    (by
      intro g adv ev hI hRa hm hi htr
      refine ⟨fza_step b p g adv ev hI hRa hm, ?_⟩
      rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y', hj⟩
      · rw [gstep_look_idle hj]
        refine ⟨adv.travel w, fun k => (g.pos k, g.col k), by simp, ?_⟩
        simp [hm.2, hm.1.1]
      · rw [hj] at hi; cases hi
      · rw [hj] at hi; cases hi) h₂ hi₂
  -- it computes: the target is `p`
  obtain ⟨t₄, ht₄, h₄, hm₄⟩ := exit_phase (M := FzA b p)
    (L := fun g => FzA b p g ∧ g.ph w = .moving p) r hF hR w
    (fun ph => ∃ τ cf, ph = .looked τ cf ∧ cf b = (p, black))
    (fun g adv ev hI hRa hm _ => fza_step b p g adv ev hI hRa hm)
    (by
      intro g adv ev hI hRa hm ⟨τ, cf, hl, hcf⟩ htr
      refine ⟨fza_step b p g adv ev hI hRa hm, ?_⟩
      rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y', hj⟩
      · rw [hj] at hl; cases hl
      · rw [hl] at hj
        simp only [GPh.looked.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        rw [gstep_compute_looked hl]
        have hown := hI w τ cf hl
        have hcw : g.col w = white := hm.1.2.2.1
        have hob : other w = b := by rw [hw, other_other]
        have hcfw : cf w = (g.pos w, white) := by rw [hown.1, hcw]
        have hdest : (outcome cf w).2 = p := by
          simp only [outcome, hob, hcf, hcfw]
          exact outcome_W_B_dest _ _
        simp [hdest, stop_rigid _ _ hown.2]
      · rw [hj] at hl; cases hl) h₃ ⟨τ, cf, hl₃, hcf₃⟩
  -- it arrives at `p`
  obtain ⟨t₅, ht₅, h₅⟩ := exit_phase (M := FzA b p) (L := G p) r hF hR w
    (fun ph => ph = .moving p) (fun g adv ev hI hRa hm _ => fza_step b p g adv ev hI hRa hm)
    (by
      intro g adv ev hI hRa hm hmp htr
      rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y', hj⟩
      · rw [hj] at hmp; cases hmp
      · rw [hj] at hmp; cases hmp
      · rw [hj] at hmp
        simp only [GPh.moving.injEq] at hmp
        subst hmp
        rw [gstep_arrive_moving hj]
        obtain ⟨⟨hcb, hb, hcw, hwl⟩, hpb⟩ := hm
        intro i
        rcases eq_or_eq_other b i with rfl | rfl
        · have hne : i ≠ w := by intro h; rw [hw] at h; exact other_ne _ h.symm
          simp only [Function.update_apply, hne, ite_false]
          refine ⟨hpb, ?_, fun y h => frz_moving_eq ⟨hcb, hb, hcw, hwl⟩ h⟩
          intro τ cf h
          rcases hb with h' | ⟨-, h' | ⟨τ', cf', h', hcf⟩⟩ <;> rw [h] at h'
          · cases h'
          · cases h'
          · simp only [GPh.looked.injEq] at h'
            obtain ⟨rfl, rfl⟩ := h'
            have hown := hI i τ cf h
            simp only [outcome, hown.1, hcb, hpb, hcf]
            rw [rule_B_W]
        · simp [hw]) h₄ hm₄
  exact ⟨t₅, by omega, h₅⟩

/-! ## Both robots converge on a midpoint -/

/-- **Convergence on `m`**: each robot is moving to `m` (black, unless already at `m`), or waits
at `m` holding, if anything, a snapshot whose destination is `m`. -/
def ConvB (m : P) (g : GS) : Prop :=
  ∀ i, (g.ph i = .moving m ∧ (g.pos i ≠ m → g.col i = black)) ∨
    (g.pos i = m ∧ (g.ph i = .idle ∨ ∃ τ cf, g.ph i = .looked τ cf ∧ (outcome cf i).2 = m))

/-- Some robot has frozen colours with the target `m`. -/
def AnyFrz (m : P) (g : GS) : Prop := ∃ b, Frz b m g

theorem convB_moving_eq {m : P} {g : GS} (h : ConvB m g) {i : Fin 2} {y : P}
    (hy : g.ph i = .moving y) : y = m := by
  rcases h i with ⟨h', -⟩ | ⟨-, h' | ⟨_, _, h', -⟩⟩ <;> rw [hy] at h' <;>
    first | (cases h'; rfl) | cases h'

/-- **Convergence is preserved**, unless a white robot at `m` looks at the other robot on its way
and the colours freeze. -/
theorem convB_step (m : P) :
    ∀ g adv ev, GInv g → Rigid adv → ConvB m g →
      ConvB m (gstep g adv ev) ∨ AnyFrz m (gstep g adv ev) := by
  intro g adv ev hI _ hC
  rcases gstep_cases g adv ev with h1 | ⟨j, rfl, hj, h1⟩ | ⟨j, τ, cf, rfl, hj, h1⟩ |
    ⟨j, q, y, rfl, hj, hq, h1⟩ | ⟨j, y, rfl, hj, h1⟩ <;> rw [h1]
  · exact Or.inl hC
  · -- a Look of `j`, waiting at `m`
    have hpj : g.pos j = m := by
      rcases hC j with ⟨h, -⟩ | ⟨h, -⟩
      · rw [hj] at h; cases h
      · exact h
    by_cases hpo : g.pos (other j) = m
    · left
      intro i
      rcases eq_or_eq_other j i with hh | hh <;> subst i
      · right
        refine ⟨hpj, Or.inr ⟨adv.travel j, fun k => (g.pos k, g.col k), by simp, ?_⟩⟩
        simp only [outcome, hpj, hpo]
        exact rule_dest_self m _ _
      · simpa [Function.update_apply, other_ne j] using hC (other j)
    · have hmo : g.ph (other j) = .moving m ∧ g.col (other j) = black := by
        rcases hC (other j) with ⟨h, hc⟩ | ⟨h, -⟩
        · exact ⟨h, hc hpo⟩
        · exact absurd h hpo
      rcases col_cases (g.col j) with hcj | hcj
      · right
        refine ⟨other j, hmo.2, Or.inl (by simp [Function.update_apply, other_ne j, hmo.1]),
          by simpa using hcj, ?_⟩
        intro τ cf h
        simp only [other_other, Function.update_self, GPh.looked.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp only [outcome, other_other, hcj, hmo.2]
        exact outcome_W_B_col _ _
      · left
        intro i
        rcases eq_or_eq_other j i with hh | hh <;> subst i
        · right
          refine ⟨hpj, Or.inr ⟨adv.travel j, fun k => (g.pos k, g.col k), by simp, ?_⟩⟩
          simp only [outcome, hpj, hcj, hmo.2]
          rw [rule_B_B]
        · simpa [Function.update_apply, other_ne j] using hC (other j)
  · -- a Compute of `j`, waiting at `m` with destination `m`
    left
    rcases hC j with ⟨h, -⟩ | ⟨hpj, h | ⟨τ', cf', h, hd⟩⟩ <;> rw [hj] at h
    · cases h
    · cases h
    · simp only [GPh.looked.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hown := (hI j τ cf hj).1
      intro i
      rcases eq_or_eq_other j i with hh | hh <;> subst i
      · left
        refine ⟨by simp [hown, hpj, hd, stop_self'], fun hne => absurd hpj hne⟩
      · simpa [Function.update_apply, other_ne j] using hC (other j)
  · -- progress of `j` on its way to `m`
    left
    have hy := convB_moving_eq hC hj
    subst hy
    intro i
    rcases eq_or_eq_other j i with hh | hh <;> subst i
    · left
      refine ⟨by simpa using hj, ?_⟩
      intro hq'
      simp only [Function.update_self] at hq'
      rcases hC j with ⟨-, hc⟩ | ⟨h, -⟩
      · by_cases hpj : g.pos j = y
        · rw [hpj] at hq; exact absurd (mem_segment_same hq) hq'
        · simpa using hc hpj
      · rw [h] at hq; exact absurd (mem_segment_same hq) hq'
    · simpa [Function.update_apply, other_ne j] using hC (other j)
  · -- arrival of `j` at `m`
    left
    have hy := convB_moving_eq hC hj
    subst hy
    intro i
    rcases eq_or_eq_other j i with hh | hh <;> subst i
    · right; exact ⟨by simp, Or.inl (by simp)⟩
    · simpa [Function.update_apply, other_ne j] using hC (other j)

/-- Every phase transition of a robot in convergence leaves it at `m`. -/
theorem convB_trans_pos (m : P) :
    ∀ g adv ev i, GInv g → ConvB m g → GTrans g ev i → (gstep g adv ev).pos i = m := by
  intro g adv ev i _ hC htr
  rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ, cf, hj⟩ | ⟨rfl, y, hj⟩
  · rw [gstep_look_idle hj]
    rcases hC i with ⟨h, -⟩ | ⟨h, -⟩
    · rw [hj] at h; cases h
    · exact h
  · rw [gstep_compute_looked hj]
    rcases hC i with ⟨h, -⟩ | ⟨h, -⟩
    · rw [hj] at h; cases h
    · exact h
  · rw [gstep_arrive_moving hj]
    simpa using convB_moving_eq hC hj

/-- A robot at `m` in convergence stays at `m`. -/
theorem convB_pos_stable (m : P) (i : Fin 2) :
    ∀ g adv ev, GInv g → ConvB m g → g.pos i = m → (gstep g adv ev).pos i = m := by
  intro g adv ev _ hC hp
  rcases gstep_cases g adv ev with h1 | ⟨j, rfl, hj, h1⟩ | ⟨j, τ, cf, rfl, hj, h1⟩ |
    ⟨j, q, y, rfl, hj, hq, h1⟩ | ⟨j, y, rfl, hj, h1⟩ <;> rw [h1]
  · exact hp
  · exact hp
  · exact hp
  · by_cases hij : i = j
    · subst hij
      have hy := convB_moving_eq hC hj
      rw [hp, hy] at hq
      simpa using mem_segment_same hq
    · simpa [Function.update_apply, hij] using hp
  · by_cases hij : i = j
    · subst hij; simpa using convB_moving_eq hC hj
    · simpa [Function.update_apply, hij] using hp

theorem convB_G {m : P} {g : GS} (hC : ConvB m g) (h0 : g.pos 0 = m) (h1 : g.pos 1 = m) :
    G m g := by
  intro i
  have hp : g.pos i = m := by fin_cases i <;> assumption
  refine ⟨hp, ?_, fun y hy => convB_moving_eq hC hy⟩
  intro τ cf hl
  rcases hC i with ⟨h, -⟩ | ⟨-, h | ⟨τ', cf', h, hd⟩⟩ <;> rw [hl] at h
  · cases h
  · cases h
  · simp only [GPh.looked.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hd

/-- **Convergence ends gathered, or with frozen colours.** -/
theorem convB_reach (r : Run) (hF : r.Fair) (hR : RunRigid r) {m : P} {t₀ : ℕ}
    (h₀ : ConvB m (gst r t₀)) : ∃ t ≥ t₀, G m (gst r t) ∨ AnyFrz m (gst r t) := by
  obtain ⟨t₁, ht₁, h₁⟩ := exit (M := ConvB m)
    (L := fun g => (ConvB m g ∧ g.pos 0 = m) ∨ AnyFrz m g) r hF hR 0
    (fun g adv ev hI hRa hm hL => by
      rcases convB_step m g adv ev hI hRa hm with h | h
      · exact h
      · exact absurd (Or.inr h) hL)
    (fun g adv ev hI hRa hm htr => by
      rcases convB_step m g adv ev hI hRa hm with h | h
      · exact Or.inl ⟨h, convB_trans_pos m g adv ev 0 hI hm htr⟩
      · exact Or.inr h) h₀
  rcases h₁ with ⟨hC₁, hp₁⟩ | hz
  · obtain ⟨t₂, ht₂, h₂⟩ := exit (M := fun g => ConvB m g ∧ g.pos 0 = m)
      (L := fun g => G m g ∨ AnyFrz m g) r hF hR 1
      (fun g adv ev hI hRa ⟨hm, hp⟩ hL => by
        rcases convB_step m g adv ev hI hRa hm with h | h
        · exact ⟨h, convB_pos_stable m 0 g adv ev hI hm hp⟩
        · exact absurd (Or.inr h) hL)
      (fun g adv ev hI hRa ⟨hm, hp⟩ htr => by
        rcases convB_step m g adv ev hI hRa hm with h | h
        · exact Or.inl (convB_G h (convB_pos_stable m 0 g adv ev hI hm hp)
            (convB_trans_pos m g adv ev 1 hI hm htr))
        · exact Or.inr h) ⟨hC₁, hp₁⟩
    exact ⟨t₂, by omega, h₂⟩
  · exact ⟨t₁, ht₁, Or.inr hz⟩

/-! ## One white robot about to go to the midpoint -/

/-- **`x` will go to the midpoint `m`**: `x` is white, away from `m`, and holds a snapshot whose
outcome is "black, go to `m`"; the other robot is black, moving to `m` or waiting at `m`. -/
def HH (x : Fin 2) (m : P) (g : GS) : Prop :=
  g.col x = white ∧ g.pos x ≠ m ∧ (∃ τ cf, g.ph x = .looked τ cf ∧ outcome cf x = (black, m)) ∧
  g.col (other x) = black ∧
  (g.ph (other x) = .moving m ∨ (g.pos (other x) = m ∧ (g.ph (other x) = .idle ∨
    ∃ τ cf, g.ph (other x) = .looked τ cf ∧ (cf x).2 = white)))

theorem hh_step (x : Fin 2) (m : P) :
    ∀ g adv ev, GInv g → Rigid adv → HH x m g →
      HH x m (gstep g adv ev) ∨ ConvB m (gstep g adv ev) := by
  intro g adv ev hI hR hH
  obtain ⟨hcx, hpx, ⟨τx, cfx, hlx, hox⟩, hcy, hy⟩ := hH
  rcases gstep_cases g adv ev with h1 | ⟨j, rfl, hj, h1⟩ | ⟨j, τ, cf, rfl, hj, h1⟩ |
    ⟨j, q, y, rfl, hj, hq, h1⟩ | ⟨j, y, rfl, hj, h1⟩ <;> rw [h1]
  · exact Or.inl ⟨hcx, hpx, ⟨τx, cfx, hlx, hox⟩, hcy, hy⟩
  · rcases eq_or_eq_other x j with hh | hh <;> subst j
    · rw [hlx] at hj; cases hj
    · left
      have hpm : g.pos (other x) = m := by
        rcases hy with h | ⟨h, -⟩
        · rw [hj] at h; cases h
        · exact h
      refine ⟨hcx, hpx, ⟨τx, cfx, by simp [Function.update_apply, (other_ne x).symm, hlx], hox⟩,
        hcy, Or.inr ⟨hpm, Or.inr ⟨adv.travel (other x), fun k => (g.pos k, g.col k), by simp,
        by simpa using hcx⟩⟩⟩
  · rcases eq_or_eq_other x j with hh | hh <;> subst j
    · -- `x` computes: both converge on `m`
      right
      rw [hlx] at hj
      simp only [GPh.looked.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      have hown := hI x τx cfx hlx
      intro i
      rcases eq_or_eq_other x i with hh | hh <;> subst i
      · left
        refine ⟨by simp [hox, stop_rigid _ _ hown.2], fun _ => by simp [hox]⟩
      · have hne : other x ≠ x := other_ne x
        simp only [Function.update_apply, hne, ite_false]
        rcases hy with h | ⟨hpm, h | ⟨τ', cf', h, hcf⟩⟩
        · exact Or.inl ⟨h, fun _ => hcy⟩
        · exact Or.inr ⟨hpm, Or.inl h⟩
        · refine Or.inr ⟨hpm, Or.inr ⟨τ', cf', h, ?_⟩⟩
          have hown' := (hI (other x) τ' cf' h).1
          simp only [outcome, other_other, hown', hcy, hpm, hcf]
          rw [rule_B_W]
    · -- the black robot computes: it stays black and goes to `m`
      left
      rcases hy with h | ⟨hpm, h | ⟨τ', cf', h, hcf⟩⟩ <;> rw [hj] at h
      · cases h
      · cases h
      · simp only [GPh.looked.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hown := (hI (other x) τ cf hj).1
        have hout : outcome cf (other x) = (black, m) := by
          simp only [outcome, other_other, hown, hcy, hpm, hcf]
          rw [rule_B_W]
        refine ⟨by simpa [Function.update_apply, (other_ne x).symm] using hcx, hpx,
          ⟨τx, cfx, by simp [Function.update_apply, (other_ne x).symm, hlx], hox⟩, by simp [hout],
          Or.inl (by simp [hout, hown, hpm, stop_self'])⟩
  · rcases eq_or_eq_other x j with hh | hh <;> subst j
    · rw [hlx] at hj; cases hj
    · left
      have hym : y = m := by
        rcases hy with h | ⟨-, h | ⟨_, _, h, -⟩⟩ <;> rw [hj] at h <;>
          first | (cases h; rfl) | cases h
      subst hym
      refine ⟨hcx, by simpa [Function.update_apply, (other_ne x).symm] using hpx,
        ⟨τx, cfx, hlx, hox⟩, hcy, Or.inl hj⟩
  · rcases eq_or_eq_other x j with hh | hh <;> subst j
    · rw [hlx] at hj; cases hj
    · left
      have hym : y = m := by
        rcases hy with h | ⟨-, h | ⟨_, _, h, -⟩⟩ <;> rw [hj] at h <;>
          first | (cases h; rfl) | cases h
      subst hym
      refine ⟨hcx, by simpa [Function.update_apply, (other_ne x).symm] using hpx,
        ⟨τx, cfx, by simp [Function.update_apply, (other_ne x).symm, hlx], hox⟩, hcy,
        Or.inr ⟨by simp, Or.inl (by simp)⟩⟩

theorem hh_reach (r : Run) (hF : r.Fair) (hR : RunRigid r) {x : Fin 2} {m : P} {t₀ : ℕ}
    (h₀ : HH x m (gst r t₀)) : ∃ t ≥ t₀, ConvB m (gst r t) := by
  refine exit (M := HH x m) (L := ConvB m) r hF hR x
    (fun g adv ev hI hRa hm hL => (hh_step x m g adv ev hI hRa hm).resolve_right hL) ?_ h₀
  intro g adv ev hI hRa hm htr
  obtain ⟨-, -, ⟨τx, cfx, hlx, -⟩, -⟩ := id hm
  rcases hh_step x m g adv ev hI hRa hm with h | h
  · exfalso
    obtain ⟨-, -, ⟨τ', cf', hl', -⟩, -⟩ := h
    rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ, cf, hj⟩ | ⟨rfl, y, hj⟩
    · rw [hlx] at hj; cases hj
    · rw [gstep_compute_looked hj] at hl'; simp at hl'
    · rw [hlx] at hj; cases hj
  · exact h

/-! ## Both white after a black-to-white desynchronisation -/

/-- Some robot has frozen colours, with any target. -/
def AnyFrzAll (g : GS) : Prop := ∃ b p, Frz b p g

/-- **`z` committed to `q`**: both white; the other robot waits at `q` (holding, if anything, a
snapshot in which `z` is white); `z` is moving to `q` or waits at `q`. -/
def E1b (z : Fin 2) (q : P) (g : GS) : Prop :=
  g.col (other z) = white ∧ g.pos (other z) = q ∧
  (g.ph (other z) = .idle ∨ g.ph (other z) = .moving q ∨
    ∃ τ cf, g.ph (other z) = .looked τ cf ∧ (cf z).2 = white) ∧
  g.col z = white ∧
  (g.ph z = .moving q ∨ (g.pos z = q ∧ (g.ph z = .idle ∨
    ∃ τ cf, g.ph z = .looked τ cf ∧ (cf (other z)).1 = q)))

theorem e1b_step (z : Fin 2) (q : P) :
    ∀ g adv ev, GInv g → Rigid adv → E1b z q g →
      E1b z q (gstep g adv ev) ∨ AnyFrzAll (gstep g adv ev) := by
  intro g adv ev hI hR hE
  obtain ⟨hco, hpo, hpho, hcz, hz⟩ := hE
  have hne : other z ≠ z := other_ne z
  have hne' : z ≠ other z := (other_ne z).symm
  rcases gstep_cases g adv ev with h1 | ⟨j, rfl, hj, h1⟩ | ⟨j, τ, cf, rfl, hj, h1⟩ |
    ⟨j, q', y, rfl, hj, hq, h1⟩ | ⟨j, y, rfl, hj, h1⟩ <;> rw [h1]
  · exact Or.inl ⟨hco, hpo, hpho, hcz, hz⟩
  · left
    rcases eq_or_eq_other z j with hh | hh <;> subst j
    · have hpz : g.pos z = q := by
        rcases hz with h | ⟨h, -⟩
        · rw [hj] at h; cases h
        · exact h
      refine ⟨by simpa using hco, hpo, by simpa [Function.update_apply, hne] using hpho, hcz,
        Or.inr ⟨hpz, Or.inr ⟨adv.travel z, fun k => (g.pos k, g.col k), by simp, by simpa using hpo⟩⟩⟩
    · refine ⟨hco, hpo, Or.inr (Or.inr ⟨adv.travel (other z), fun k => (g.pos k, g.col k),
        by simp, by simpa using hcz⟩), hcz, by simpa [Function.update_apply, hne'] using hz⟩
  · rcases eq_or_eq_other z j with hh | hh <;> subst j
    · left
      rcases hz with h | ⟨hpz, h | ⟨τ', cf', h, hcf⟩⟩ <;> rw [hj] at h
      · cases h
      · cases h
      · simp only [GPh.looked.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hown := (hI z τ cf hj).1
        have hout : outcome cf z = (white, q) := by
          simp only [outcome, hown, hcz, hpz, hcf]
          rw [rule_W_eq]
        refine ⟨by simpa [Function.update_apply, hne] using hco, hpo,
          by simpa [Function.update_apply, hne] using hpho, by simp [hout],
          Or.inl (by simp [hout, hown, hpz, stop_self'])⟩
    · rcases hpho with h | h | ⟨τ', cf', h, hcf⟩ <;> rw [hj] at h
      · cases h
      · cases h
      · simp only [GPh.looked.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hown := hI (other z) τ cf hj
        by_cases hx : (cf z).1 = q
        · left
          have hout : outcome cf (other z) = (white, q) := by
            simp only [outcome, other_other, hown.1, hco, hpo, hcf]
            rw [← hx, rule_W_eq]
          refine ⟨by simp [hout], hpo, Or.inr (Or.inl (by simp [hout, hown.1, hpo, stop_self'])),
            by simpa [Function.update_apply, hne'] using hcz,
            by simpa [Function.update_apply, hne'] using hz⟩
        · right
          have hcfz : cf z = ((cf z).1, white) := by rw [← hcf]
          have hout : outcome cf (other z) = (black, Plane.midpoint q (cf z).1) := by
            simp only [outcome, other_other, hown.1, hco, hpo, hcf]
            exact rule_W_W (Ne.symm hx)
          refine ⟨other z, Plane.midpoint q (cf z).1, by simp [hout],
            Or.inl (by simp [hout, hown.1, hpo, stop_rigid _ _ hown.2]),
            by simpa [Function.update_apply, hne'] using hcz, ?_⟩
          intro τ' cf' h'
          simp only [other_other, Function.update_apply, hne', ite_false] at h'
          rcases hz with h'' | ⟨hpz, h'' | ⟨τ'', cf'', h'', hcf''⟩⟩ <;> rw [h'] at h''
          · cases h''
          · cases h''
          · simp only [GPh.looked.injEq] at h''
            obtain ⟨rfl, rfl⟩ := h''
            have hown' := (hI z τ' cf' h').1
            simp only [outcome, other_other, hown', hcz, hpz, hcf'']
            rw [rule_W_eq]
  · left
    rcases eq_or_eq_other z j with hh | hh <;> subst j
    · have hy : y = q := by
        rcases hz with h | ⟨-, h | ⟨_, _, h, -⟩⟩ <;> rw [hj] at h <;>
          first | (cases h; rfl) | cases h
      subst hy
      exact ⟨hco, by simpa [Function.update_apply, hne] using hpo, hpho, hcz, Or.inl hj⟩
    · have hy : y = q := by
        rcases hpho with h | h | ⟨_, _, h, -⟩ <;> rw [hj] at h <;>
          first | (cases h; rfl) | cases h
      subst hy
      rw [hpo] at hq
      have := mem_segment_same hq
      subst this
      refine ⟨hco, by simp, hpho, hcz, by simpa [Function.update_apply, hne'] using hz⟩
  · left
    rcases eq_or_eq_other z j with hh | hh <;> subst j
    · have hy : y = q := by
        rcases hz with h | ⟨-, h | ⟨_, _, h, -⟩⟩ <;> rw [hj] at h <;>
          first | (cases h; rfl) | cases h
      subst hy
      exact ⟨by simpa [Function.update_apply, hne] using hco,
        by simpa [Function.update_apply, hne] using hpo,
        by simpa [Function.update_apply, hne] using hpho, hcz, Or.inr ⟨by simp, Or.inl (by simp)⟩⟩
    · have hy : y = q := by
        rcases hpho with h | h | ⟨_, _, h, -⟩ <;> rw [hj] at h <;>
          first | (cases h; rfl) | cases h
      subst hy
      exact ⟨hco, by simp, Or.inl (by simp), hcz, by simpa [Function.update_apply, hne'] using hz⟩

theorem e1b_trans_pos (z : Fin 2) (q : P) :
    ∀ g adv ev, E1b z q g → GTrans g ev z → (gstep g adv ev).pos z = q := by
  intro g adv ev hE htr
  obtain ⟨-, -, -, -, hz⟩ := hE
  rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ, cf, hj⟩ | ⟨rfl, y, hj⟩
  · rw [gstep_look_idle hj]
    rcases hz with h | ⟨h, -⟩
    · rw [hj] at h; cases h
    · exact h
  · rw [gstep_compute_looked hj]
    rcases hz with h | ⟨h, -⟩
    · rw [hj] at h; cases h
    · exact h
  · rw [gstep_arrive_moving hj]
    have hy : y = q := by
      rcases hz with h | ⟨-, h | ⟨_, _, h, -⟩⟩ <;> rw [hj] at h <;>
        first | (cases h; rfl) | cases h
    simp [hy]

theorem e1b_pos_stable (z : Fin 2) (q : P) :
    ∀ g adv ev, E1b z q g → g.pos z = q → (gstep g adv ev).pos z = q := by
  intro g adv ev hE hp
  obtain ⟨-, -, -, -, hz⟩ := hE
  rcases gstep_cases g adv ev with h1 | ⟨j, rfl, hj, h1⟩ | ⟨j, τ, cf, rfl, hj, h1⟩ |
    ⟨j, q', y, rfl, hj, hq, h1⟩ | ⟨j, y, rfl, hj, h1⟩ <;> rw [h1]
  · exact hp
  · exact hp
  · exact hp
  · by_cases hij : z = j
    · subst hij
      have hy : y = q := by
        rcases hz with h | ⟨-, h | ⟨_, _, h, -⟩⟩ <;> rw [hj] at h <;>
          first | (cases h; rfl) | cases h
      rw [hp, hy] at hq
      simpa using mem_segment_same hq
    · simpa [Function.update_apply, hij] using hp
  · by_cases hij : z = j
    · subst hij
      have hy : y = q := by
        rcases hz with h | ⟨-, h | ⟨_, _, h, -⟩⟩ <;> rw [hj] at h <;>
          first | (cases h; rfl) | cases h
      simp [hy]
    · simpa [Function.update_apply, hij] using hp

theorem e1b_G {z : Fin 2} {q : P} {g : GS} (hI : GInv g) (hE : E1b z q g) (hp : g.pos z = q)
    (hno : ∀ τ cf, g.ph (other z) = .looked τ cf → (cf z).1 = q) : G q g := by
  obtain ⟨hco, hpo, hpho, hcz, hz⟩ := hE
  intro i
  rcases eq_or_eq_other z i with hh | hh <;> subst i
  · refine ⟨hp, ?_, ?_⟩
    · intro τ cf h
      rcases hz with h' | ⟨-, h' | ⟨τ', cf', h', hcf⟩⟩ <;> rw [h] at h'
      · cases h'
      · cases h'
      · simp only [GPh.looked.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        have hown := (hI z τ cf h).1
        simp only [outcome, hown, hp, hcf]
        exact rule_dest_self q _ _
    · intro y h
      rcases hz with h' | ⟨-, h' | ⟨_, _, h', -⟩⟩ <;> rw [h] at h' <;>
        first | (cases h'; rfl) | cases h'
  · refine ⟨hpo, ?_, ?_⟩
    · intro τ cf h
      have hown := (hI (other z) τ cf h).1
      have hx := hno τ cf h
      simp only [outcome, other_other, hown, hpo, hx]
      exact rule_dest_self q _ _
    · intro y h
      rcases hpho with h' | h' | ⟨_, _, h', -⟩ <;> rw [h] at h' <;>
        first | (cases h'; rfl) | cases h'

theorem e1b_reach (r : Run) (hF : r.Fair) (hR : RunRigid r) {z : Fin 2} {q : P} {t₀ : ℕ}
    (h₀ : E1b z q (gst r t₀)) : ∃ t ≥ t₀, G q (gst r t) ∨ AnyFrzAll (gst r t) := by
  obtain ⟨t₁, ht₁, h₁⟩ := exit (M := E1b z q)
    (L := fun g => (E1b z q g ∧ g.pos z = q) ∨ AnyFrzAll g) r hF hR z
    (fun g adv ev hI hRa hm hL => by
      rcases e1b_step z q g adv ev hI hRa hm with h | h
      · exact h
      · exact absurd (Or.inr h) hL)
    (fun g adv ev hI hRa hm htr => by
      rcases e1b_step z q g adv ev hI hRa hm with h | h
      · exact Or.inl ⟨h, e1b_trans_pos z q g adv ev hm htr⟩
      · exact Or.inr h) h₀
  rcases h₁ with ⟨hE₁, hp₁⟩ | hz
  · by_cases hno : ∀ τ cf, (gst r t₁).ph (other z) = .looked τ cf → (cf z).1 = q
    · exact ⟨t₁, ht₁, Or.inl (e1b_G (ginv_gst r hR t₁) hE₁ hp₁ hno)⟩
    · simp only [not_forall] at hno
      obtain ⟨τ, cf, hl, hx⟩ := hno
      obtain ⟨t₂, ht₂, h₂⟩ := exit_phase (M := fun g => E1b z q g ∧ g.pos z = q)
        (L := AnyFrzAll) r hF hR (other z) (fun ph => ∃ τ cf, ph = .looked τ cf ∧ (cf z).1 ≠ q)
        (fun g adv ev hI hRa ⟨hm, hp⟩ hL => by
          rcases e1b_step z q g adv ev hI hRa hm with h | h
          · exact ⟨h, e1b_pos_stable z q g adv ev hm hp⟩
          · exact absurd h hL)
        (fun g adv ev hI hRa ⟨hm, hp⟩ ⟨τ, cf, hl, hx⟩ htr => by
          rcases e1b_step z q g adv ev hI hRa hm with h | h
          · exfalso
            rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y, hj⟩
            · rw [hl] at hj; cases hj
            · rw [hl] at hj
              simp only [GPh.looked.injEq] at hj
              obtain ⟨rfl, rfl⟩ := hj
              obtain ⟨hco, hpo, hpho, -, -⟩ := hm
              have hown := (hI (other z) τ cf hl).1
              have hcfz : (cf z).2 = white := by
                rcases hpho with h' | h' | ⟨τ'', cf'', h', hc⟩ <;> rw [hl] at h'
                · cases h'
                · cases h'
                · simp only [GPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact hc
              have hout : outcome cf (other z) = (black, Plane.midpoint q (cf z).1) := by
                simp only [outcome, other_other, hown, hco, hpo, hcfz]
                exact rule_W_W (Ne.symm hx)
              obtain ⟨hco', -⟩ := h
              rw [gstep_compute_looked hl] at hco'
              simp [hout] at hco'
              exact white_ne_black hco'.symm
            · rw [hl] at hj; cases hj
          · exact h) ⟨hE₁, hp₁⟩ ⟨τ, cf, hl, hx⟩
      exact ⟨t₂, by omega, Or.inr h₂⟩
  · exact ⟨t₁, ht₁, Or.inr hz⟩

/-- **Both white, `z` not committed**: the other robot waits at `q` (holding, if anything, a
snapshot of `z` white at `a`); `z` waits at `a` (holding, if anything, a snapshot of the other
robot at `q`, of either colour). -/
def E1a (z : Fin 2) (a q : P) (g : GS) : Prop :=
  g.col (other z) = white ∧ g.pos (other z) = q ∧
  (g.ph (other z) = .idle ∨ g.ph (other z) = .moving q ∨
    ∃ τ cf, g.ph (other z) = .looked τ cf ∧ cf z = (a, white)) ∧
  g.col z = white ∧ g.pos z = a ∧
  (g.ph z = .idle ∨ g.ph z = .moving a ∨ ∃ τ cf, g.ph z = .looked τ cf ∧ (cf (other z)).1 = q)

/-- The modes `E1a` leads to. -/
def E1aExit (z : Fin 2) (a q : P) (g : GS) : Prop :=
  E1b z q g ∨ (∃ x, HH x (Plane.midpoint a q) g) ∨ AnyFrzAll g

theorem midpoint_ne_right {p q : P} (h : p ≠ q) : Plane.midpoint p q ≠ q := by
  rw [Plane.midpoint_comm]; exact midpoint_ne_left (Ne.symm h)

theorem e1a_step (z : Fin 2) {a q : P} (haq : a ≠ q) :
    ∀ g adv ev, GInv g → Rigid adv → E1a z a q g →
      E1a z a q (gstep g adv ev) ∨ E1aExit z a q (gstep g adv ev) := by
  intro g adv ev hI hR hE
  obtain ⟨hco, hpo, hpho, hcz, hpz, hz⟩ := hE
  have hne : other z ≠ z := other_ne z
  have hne' : z ≠ other z := (other_ne z).symm
  rcases gstep_cases g adv ev with h1 | ⟨j, rfl, hj, h1⟩ | ⟨j, τ, cf, rfl, hj, h1⟩ |
    ⟨j, q', y, rfl, hj, hq, h1⟩ | ⟨j, y, rfl, hj, h1⟩ <;> rw [h1]
  · exact Or.inl ⟨hco, hpo, hpho, hcz, hpz, hz⟩
  · left
    rcases eq_or_eq_other z j with hh | hh <;> subst j
    · exact ⟨hco, hpo, by simpa [Function.update_apply, hne] using hpho, hcz, hpz,
        Or.inr (Or.inr ⟨adv.travel z, fun k => (g.pos k, g.col k), by simp, by simpa using hpo⟩)⟩
    · exact ⟨hco, hpo, Or.inr (Or.inr ⟨adv.travel (other z), fun k => (g.pos k, g.col k), by simp,
        by simp [hpz, hcz]⟩), hcz, hpz, by simpa [Function.update_apply, hne'] using hz⟩
  · right
    rcases eq_or_eq_other z j with hh | hh <;> subst j
    · -- `z` computes
      rcases hz with h | h | ⟨τ', cf', h, hcf⟩ <;> rw [hj] at h
      · cases h
      · cases h
      simp only [GPh.looked.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hown := hI z τ cf hj
      rcases col_cases (cf (other z)).2 with hc | hc
      · -- it saw the other robot white: it goes to the midpoint
        have hout : outcome cf z = (black, Plane.midpoint a q) := by
          simp only [outcome, hown.1, hcz, hpz, hcf, hc]
          exact rule_W_W haq
        rcases hpho with h' | h' | ⟨τ', cf', h', hcf'⟩
        · right; right
          refine ⟨z, Plane.midpoint a q, by simp [hout],
            Or.inl (by simp [hout, hown.1, hpz, stop_rigid _ _ hown.2]),
            by simpa [Function.update_apply, hne] using hco, ?_⟩
          intro τ'' cf'' h''
          simp [Function.update_apply, hne, h'] at h''
        · right; right
          refine ⟨z, Plane.midpoint a q, by simp [hout],
            Or.inl (by simp [hout, hown.1, hpz, stop_rigid _ _ hown.2]),
            by simpa [Function.update_apply, hne] using hco, ?_⟩
          intro τ'' cf'' h''
          simp [Function.update_apply, hne, h'] at h''
        · right; left
          refine ⟨other z, by simpa [Function.update_apply, hne] using hco,
            by rw [hpo]; exact (midpoint_ne_right haq).symm, ?_,
            by simp [hout], ?_⟩
          · refine ⟨τ', cf', by simpa [Function.update_apply, hne] using h', ?_⟩
            have hown' := (hI (other z) τ' cf' h').1
            simp only [outcome, other_other, hown', hco, hpo, hcf']
            rw [rule_W_W (Ne.symm haq), Plane.midpoint_comm]
          · left; simp [hout, hown.1, hpz, stop_rigid _ _ hown.2]
      · -- it saw the other robot black: it commits to `q`
        have hout : outcome cf z = (white, q) := by
          simp only [outcome, hown.1, hcz, hpz, hcf, hc]
          exact rule_W_B haq
        left
        refine ⟨by simpa [Function.update_apply, hne] using hco, hpo, ?_, by simp [hout],
          Or.inl (by simp [hout, hown.1, hpz, stop_rigid _ _ hown.2])⟩
        rcases hpho with h' | h' | ⟨τ', cf', h', hcf'⟩
        · exact Or.inl (by simpa [Function.update_apply, hne] using h')
        · exact Or.inr (Or.inl (by simpa [Function.update_apply, hne] using h'))
        · exact Or.inr (Or.inr ⟨τ', cf', by simpa [Function.update_apply, hne] using h',
            by simp [hcf']⟩)
    · -- the other robot computes: it goes to the midpoint
      rcases hpho with h | h | ⟨τ', cf', h, hcf⟩ <;> rw [hj] at h
      · cases h
      · cases h
      simp only [GPh.looked.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hown := hI (other z) τ cf hj
      have hout : outcome cf (other z) = (black, Plane.midpoint a q) := by
        simp only [outcome, other_other, hown.1, hco, hpo, hcf]
        rw [rule_W_W (Ne.symm haq), Plane.midpoint_comm]
      have hmv : (Function.update g.ph (other z)
          (GPh.moving (stopPoint (cf (other z)).1 (outcome cf (other z)).2 τ 1))) (other z) =
          .moving (Plane.midpoint a q) := by
        simp [hout, hown.1, hpo, stop_rigid _ _ hown.2]
      rcases hz with h' | h' | ⟨τ', cf', h', hcf'⟩
      · right; right
        refine ⟨other z, Plane.midpoint a q, by simp [hout], Or.inl hmv,
          by simpa [Function.update_apply, hne'] using hcz, ?_⟩
        intro τ'' cf'' h''
        simp [Function.update_apply, hne', h'] at h''
      · right; right
        refine ⟨other z, Plane.midpoint a q, by simp [hout], Or.inl hmv,
          by simpa [Function.update_apply, hne'] using hcz, ?_⟩
        intro τ'' cf'' h''
        simp [Function.update_apply, hne', h'] at h''
      · have hown' := (hI z τ' cf' h').1
        rcases col_cases (cf' (other z)).2 with hc | hc
        · right; left
          refine ⟨z, by simpa [Function.update_apply, hne'] using hcz,
            by rw [hpz]; exact (midpoint_ne_left haq).symm, ⟨τ', cf',
            by simpa [Function.update_apply, hne'] using h', ?_⟩, by simp [hout], Or.inl hmv⟩
          simp only [outcome, hown', hcz, hpz, hcf', hc]
          exact rule_W_W haq
        · right; right
          refine ⟨other z, Plane.midpoint a q, by simp [hout], Or.inl hmv,
            by simpa [Function.update_apply, hne'] using hcz, ?_⟩
          intro τ'' cf'' h''
          simp only [other_other, Function.update_apply, hne', ite_false] at h''
          rw [h'] at h''
          simp only [GPh.looked.injEq] at h''
          obtain ⟨rfl, rfl⟩ := h''
          simp only [outcome, other_other, hown', hcz, hpz, hcf', hc]
          exact outcome_W_B_col _ _
  · left
    rcases eq_or_eq_other z j with hh | hh <;> subst j
    · have hy : y = a := by
        rcases hz with h | h | ⟨_, _, h, -⟩ <;> rw [hj] at h <;> first | (cases h; rfl) | cases h
      subst hy
      rw [hpz] at hq
      have := mem_segment_same hq
      subst this
      exact ⟨hco, by simpa [Function.update_apply, hne] using hpo, hpho, hcz, by simp, hz⟩
    · have hy : y = q := by
        rcases hpho with h | h | ⟨_, _, h, -⟩ <;> rw [hj] at h <;> first | (cases h; rfl) | cases h
      subst hy
      rw [hpo] at hq
      have := mem_segment_same hq
      subst this
      exact ⟨hco, by simp, hpho, hcz, by simpa [Function.update_apply, hne'] using hpz, hz⟩
  · left
    rcases eq_or_eq_other z j with hh | hh <;> subst j
    · have hy : y = a := by
        rcases hz with h | h | ⟨_, _, h, -⟩ <;> rw [hj] at h <;> first | (cases h; rfl) | cases h
      subst hy
      exact ⟨by simpa [Function.update_apply, hne] using hco,
        by simpa [Function.update_apply, hne] using hpo,
        by simpa [Function.update_apply, hne] using hpho, hcz, by simp, Or.inl (by simp)⟩
    · have hy : y = q := by
        rcases hpho with h | h | ⟨_, _, h, -⟩ <;> rw [hj] at h <;> first | (cases h; rfl) | cases h
      subst hy
      exact ⟨hco, by simp, Or.inl (by simp), hcz,
        by simpa [Function.update_apply, hne'] using hpz,
        by simpa [Function.update_apply, hne'] using hz⟩

theorem e1a_reach (r : Run) (hF : r.Fair) (hR : RunRigid r) {z : Fin 2} {a q : P} (haq : a ≠ q)
    {t₀ : ℕ} (h₀ : E1a z a q (gst r t₀)) : ∃ t ≥ t₀, E1aExit z a q (gst r t) := by
  have hstep := e1a_step z haq
  -- the other robot holds a snapshot: its Compute leaves `E1a`
  have hL3 : ∀ t, E1a z a q (gst r t) → (∃ τ cf, (gst r t).ph (other z) = .looked τ cf) →
      ∃ t' ≥ t, E1aExit z a q (gst r t') := by
    intro t ht hl
    refine exit_phase (M := E1a z a q) (L := E1aExit z a q) r hF hR (other z)
      (fun ph => ∃ τ cf, ph = .looked τ cf)
      (fun g adv ev hI hRa hm hL => (hstep g adv ev hI hRa hm).resolve_right hL) ?_ ht hl
    intro g adv ev hI hRa hm ⟨τ, cf, hl⟩ htr
    rcases hstep g adv ev hI hRa hm with h | h
    · exfalso
      rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y, hj⟩
      · rw [hl] at hj; cases hj
      · rw [hl] at hj
        simp only [GPh.looked.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        obtain ⟨hco, hpo, hpho, -, -, -⟩ := hm
        have hown := (hI (other z) τ cf hl).1
        have hcfz : cf z = (a, white) := by
          rcases hpho with h' | h' | ⟨τ'', cf'', h', hc⟩ <;> rw [hl] at h'
          · cases h'
          · cases h'
          · simp only [GPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact hc
        have hout : (outcome cf (other z)).1 = black := by
          simp only [outcome, other_other, hown, hco, hpo, hcfz]
          rw [rule_W_W (Ne.symm haq)]
        obtain ⟨hco', -⟩ := h
        rw [gstep_compute_looked hl] at hco'
        simp [hout] at hco'
        exact white_ne_black hco'.symm
      · rw [hl] at hj; cases hj
    · exact h
  -- the other robot waits: its Look gives it a snapshot
  have hL2 : ∀ t, E1a z a q (gst r t) → (gst r t).ph (other z) = .idle →
      ∃ t' ≥ t, E1aExit z a q (gst r t') := by
    intro t ht hi
    obtain ⟨t₁, ht₁, h₁⟩ := exit_phase (M := E1a z a q)
      (L := fun g => E1aExit z a q g ∨ (E1a z a q g ∧ ∃ τ cf, g.ph (other z) = .looked τ cf)) r hF hR
      (other z) (fun ph => ph = .idle)
      (fun g adv ev hI hRa hm hL => (hstep g adv ev hI hRa hm).resolve_right (fun h => hL (Or.inl h)))
      (by
        intro g adv ev hI hRa hm hi htr
        rcases hstep g adv ev hI hRa hm with h | h
        · right
          refine ⟨h, ?_⟩
          rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y, hj⟩
          · rw [gstep_look_idle hj]
            exact ⟨adv.travel (other z), fun k => (g.pos k, g.col k), by simp⟩
          · rw [hi] at hj; cases hj
          · rw [hi] at hj; cases hj
        · exact Or.inl h) ht hi
    rcases h₁ with h | ⟨h, hl⟩
    · exact ⟨t₁, ht₁, h⟩
    · obtain ⟨t₂, ht₂, h₂⟩ := hL3 t₁ h hl
      exact ⟨t₂, by omega, h₂⟩
  obtain ⟨hco, hpo, hpho, -⟩ := id h₀
  rcases hpho with hi | hm | hl
  · exact hL2 t₀ h₀ hi
  · obtain ⟨t₁, ht₁, h₁⟩ := exit_phase (M := E1a z a q)
      (L := fun g => E1aExit z a q g ∨ (E1a z a q g ∧ g.ph (other z) = .idle)) r hF hR
      (other z) (fun ph => ph = .moving q)
      (fun g adv ev hI hRa hm hL => (hstep g adv ev hI hRa hm).resolve_right (fun h => hL (Or.inl h)))
      (by
        intro g adv ev hI hRa hm hmv htr
        rcases hstep g adv ev hI hRa hm with h | h
        · right
          refine ⟨h, ?_⟩
          rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y, hj⟩
          · rw [hmv] at hj; cases hj
          · rw [hmv] at hj; cases hj
          · rw [gstep_arrive_moving hj]; simp
        · exact Or.inl h) h₀ hm
    rcases h₁ with h | ⟨h, hi⟩
    · exact ⟨t₁, ht₁, h⟩
    · obtain ⟨t₂, ht₂, h₂⟩ := hL2 t₁ h hi
      exact ⟨t₂, by omega, h₂⟩
  · obtain ⟨τ, cf, hl, -⟩ := hl
    exact hL3 t₀ h₀ ⟨τ, cf, hl⟩

/-! ## One robot white, the other black with a pending switch -/

/-- **`z` white, the other robot black at `q` and about to turn white**: `z` waits at `a`
(holding at most a snapshot of the other black at `q`, or finishing a null move), is moving to
`q`, or waits at `q`. -/
def D1 (z : Fin 2) (a q : P) (g : GS) : Prop :=
  g.col (other z) = black ∧ g.pos (other z) = q ∧
  (∃ τ cf, g.ph (other z) = .looked τ cf ∧ (cf z).2 = black) ∧ g.col z = white ∧
  ((g.pos z = a ∧ (g.ph z = .idle ∨ g.ph z = .moving a ∨
      ∃ τ cf, g.ph z = .looked τ cf ∧ cf (other z) = (q, black))) ∨
    g.ph z = .moving q ∨
    (g.pos z = q ∧ (g.ph z = .idle ∨ ∃ τ cf, g.ph z = .looked τ cf ∧ cf (other z) = (q, black))))

theorem d1_step (z : Fin 2) (a q : P) :
    ∀ g adv ev, GInv g → Rigid adv → D1 z a q g →
      D1 z a q (gstep g adv ev) ∨ (E1a z a q (gstep g adv ev) ∨ E1b z q (gstep g adv ev)) := by
  intro g adv ev hI hR hD
  obtain ⟨hco, hpo, ⟨τo, cfo, hlo, hcfo⟩, hcz, hz⟩ := hD
  have hne : other z ≠ z := other_ne z
  have hne' : z ≠ other z := (other_ne z).symm
  rcases gstep_cases g adv ev with h1 | ⟨j, rfl, hj, h1⟩ | ⟨j, τ, cf, rfl, hj, h1⟩ |
    ⟨j, q', y, rfl, hj, hq, h1⟩ | ⟨j, y, rfl, hj, h1⟩ <;> rw [h1]
  · exact Or.inl ⟨hco, hpo, ⟨τo, cfo, hlo, hcfo⟩, hcz, hz⟩
  · left
    rcases eq_or_eq_other z j with hh | hh <;> subst j
    · have hsnap : (fun k => (g.pos k, g.col k)) (other z) = (q, black) := by simp [hpo, hco]
      refine ⟨hco, hpo, ⟨τo, cfo, by simpa [Function.update_apply, hne] using hlo, hcfo⟩, hcz, ?_⟩
      rcases hz with ⟨hpz, h | h | ⟨_, _, h, -⟩⟩ | h | ⟨hpz, h | ⟨_, _, h, -⟩⟩ <;> rw [hj] at h <;>
        try cases h
      · exact Or.inl ⟨hpz, Or.inr (Or.inr ⟨adv.travel z, fun k => (g.pos k, g.col k), by simp, hsnap⟩)⟩
      · exact Or.inr (Or.inr ⟨hpz, Or.inr ⟨adv.travel z, fun k => (g.pos k, g.col k), by simp,
          hsnap⟩⟩)
    · rw [hlo] at hj; cases hj
  · rcases eq_or_eq_other z j with hh | hh <;> subst j
    · left
      have hsn : ∃ τ' cf', g.ph z = .looked τ' cf' ∧ cf' (other z) = (q, black) := by
        rcases hz with ⟨-, h | h | h⟩ | h | ⟨-, h | h⟩
        all_goals first | exact h | (rw [hj] at h; cases h)
      obtain ⟨τ', cf', h', hcf⟩ := hsn
      rw [hj] at h'
      simp only [GPh.looked.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      have hown := hI z τ cf hj
      have hout : outcome cf z = (white, q) := by
        simp only [outcome, hown.1, hcz, hcf]
        exact Prod.ext (outcome_W_B_col _ _) (outcome_W_B_dest _ _)
      refine ⟨by simpa [Function.update_apply, hne] using hco, hpo,
        ⟨τo, cfo, by simpa [Function.update_apply, hne] using hlo, hcfo⟩, by simp [hout],
        Or.inr (Or.inl (by simp [hout, stop_rigid _ _ hown.2]))⟩
    · right
      rw [hlo] at hj
      simp only [GPh.looked.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      have hown := hI (other z) τo cfo hlo
      have hout : outcome cfo (other z) = (white, q) := by
        simp only [outcome, other_other, hown.1, hco, hpo, hcfo]
        rw [rule_B_B]
      have hmv : (Function.update g.ph (other z)
          (GPh.moving (stopPoint (cfo (other z)).1 (outcome cfo (other z)).2 τo 1))) (other z) =
          .moving q := by simp [hout, hown.1, hpo, stop_self']
      have hcw : (Function.update g.col (other z) (outcome cfo (other z)).1) (other z) = white := by
        simp [hout]
      rcases hz with ⟨hpz, hz'⟩ | h | ⟨hpz, hz'⟩
      · left
        refine ⟨hcw, hpo, Or.inr (Or.inl hmv), by simpa [Function.update_apply, hne'] using hcz,
          hpz, ?_⟩
        rcases hz' with h | h | ⟨τ', cf', h, hcf⟩
        · exact Or.inl (by simpa [Function.update_apply, hne'] using h)
        · exact Or.inr (Or.inl (by simpa [Function.update_apply, hne'] using h))
        · exact Or.inr (Or.inr ⟨τ', cf', by simpa [Function.update_apply, hne'] using h, by simp [hcf]⟩)
      · right
        exact ⟨hcw, hpo, Or.inr (Or.inl hmv), by simpa [Function.update_apply, hne'] using hcz,
          Or.inl (by simpa [Function.update_apply, hne'] using h)⟩
      · right
        refine ⟨hcw, hpo, Or.inr (Or.inl hmv), by simpa [Function.update_apply, hne'] using hcz,
          Or.inr ⟨hpz, ?_⟩⟩
        rcases hz' with h | ⟨τ', cf', h, hcf⟩
        · exact Or.inl (by simpa [Function.update_apply, hne'] using h)
        · exact Or.inr ⟨τ', cf', by simpa [Function.update_apply, hne'] using h, by simp [hcf]⟩
  · left
    rcases eq_or_eq_other z j with hh | hh <;> subst j
    · refine ⟨hco, by simpa [Function.update_apply, hne] using hpo, ⟨τo, cfo, hlo, hcfo⟩, hcz, ?_⟩
      rcases hz with ⟨hpz, h | h | ⟨_, _, h, -⟩⟩ | h | ⟨hpz, h | ⟨_, _, h, -⟩⟩ <;> rw [hj] at h <;>
        try cases h
      · rw [hpz] at hq
        have := mem_segment_same hq
        subst this
        exact Or.inl ⟨by simp, Or.inr (Or.inl hj)⟩
      · exact Or.inr (Or.inl hj)
    · rw [hlo] at hj; cases hj
  · left
    rcases eq_or_eq_other z j with hh | hh <;> subst j
    · refine ⟨by simpa [Function.update_apply, hne] using hco,
        by simpa [Function.update_apply, hne] using hpo,
        ⟨τo, cfo, by simpa [Function.update_apply, hne] using hlo, hcfo⟩, hcz, ?_⟩
      rcases hz with ⟨hpz, h | h | ⟨_, _, h, -⟩⟩ | h | ⟨hpz, h | ⟨_, _, h, -⟩⟩ <;> rw [hj] at h <;>
        try cases h
      · exact Or.inl ⟨by simp, Or.inl (by simp)⟩
      · exact Or.inr (Or.inr ⟨by simp, Or.inl (by simp)⟩)
    · rw [hlo] at hj; cases hj

theorem d1_reach (r : Run) (hF : r.Fair) (hR : RunRigid r) {z : Fin 2} {a q : P} {t₀ : ℕ}
    (h₀ : D1 z a q (gst r t₀)) : ∃ t ≥ t₀, E1a z a q (gst r t) ∨ E1b z q (gst r t) := by
  refine exit (M := D1 z a q) (L := fun g => E1a z a q g ∨ E1b z q g) r hF hR (other z)
    (fun g adv ev hI hRa hm hL => (d1_step z a q g adv ev hI hRa hm).resolve_right hL) ?_ h₀
  intro g adv ev hI hRa hm htr
  rcases d1_step z a q g adv ev hI hRa hm with h | h
  · exfalso
    obtain ⟨-, -, ⟨τo, cfo, hlo, hcfo⟩, -⟩ := id hm
    rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y, hj⟩
    · rw [hlo] at hj; cases hj
    · rw [hlo] at hj
      simp only [GPh.looked.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      have hown := (hI (other z) τo cfo hlo).1
      have hout : (outcome cfo (other z)).1 = white := by
        simp only [outcome, other_other, hown, hm.1, hm.2.1, hcfo]
        rw [rule_B_B]
      obtain ⟨hco', -⟩ := h
      rw [gstep_compute_looked hlo] at hco'
      simp [hout] at hco'
      exact white_ne_black hco'
    · rw [hlo] at hj; cases hj
  · exact h

/-! ## Both black -/

/-- **Both black**, at the positions `u`, each waiting or holding a snapshot of the other black. -/
def BB (u : Fin 2 → P) (g : GS) : Prop :=
  ∀ i, g.col i = black ∧ g.pos i = u i ∧
    (g.ph i = .idle ∨ ∃ τ cf, g.ph i = .looked τ cf ∧ (cf (other i)).2 = black)

/-- The modes `BB` leads to. -/
def BBExit (u : Fin 2 → P) (g : GS) : Prop := AnyFrzAll g ∨ ∃ z, D1 z (u z) (u (other z)) g

theorem bb_step (u : Fin 2 → P) :
    ∀ g adv ev, GInv g → Rigid adv → BB u g → BB u (gstep g adv ev) ∨ BBExit u (gstep g adv ev) := by
  intro g adv ev hI _ hB
  rcases gstep_cases g adv ev with h1 | ⟨j, rfl, hj, h1⟩ | ⟨j, τ, cf, rfl, hj, h1⟩ |
    ⟨j, q', y, rfl, hj, hq, h1⟩ | ⟨j, y, rfl, hj, h1⟩ <;> rw [h1]
  · exact Or.inl hB
  · left
    intro i
    rcases eq_or_eq_other j i with hh | hh <;> subst i
    · exact ⟨(hB j).1, (hB j).2.1, Or.inr ⟨adv.travel j, fun k => (g.pos k, g.col k), by simp,
        (hB (other j)).1⟩⟩
    · simpa [Function.update_apply, other_ne j] using hB (other j)
  · right
    obtain ⟨hcj, hpj, hj'⟩ := hB j
    rcases hj' with h | ⟨τ', cf', h, hcf⟩ <;> rw [hj] at h
    · cases h
    simp only [GPh.looked.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hown := hI j τ cf hj
    have hout : outcome cf j = (white, u j) := by
      simp only [outcome, hown.1, hcj, hpj, hcf]
      rw [rule_B_B]
    have hmv : (Function.update g.ph j
        (GPh.moving (stopPoint (cf j).1 (outcome cf j).2 τ 1))) j = .moving (u j) := by
      simp [hout, hown.1, hpj, stop_self']
    obtain ⟨hco, hpo, ho⟩ := hB (other j)
    rcases ho with h | ⟨τ', cf', h, hcf'⟩
    · left
      refine ⟨other j, u (other j), by simpa [Function.update_apply, other_ne j] using hco,
        Or.inr ⟨hpo, Or.inl (by simpa [Function.update_apply, other_ne j] using h)⟩,
        by simp [hout], ?_⟩
      intro τ'' cf'' h''
      simp [hmv] at h''
    · right
      refine ⟨j, by simpa [Function.update_apply, other_ne j] using hco, hpo,
        ⟨τ', cf', by simpa [Function.update_apply, other_ne j] using h, by simpa using hcf'⟩,
        by simp [hout], Or.inl ⟨hpj, Or.inr (Or.inl hmv)⟩⟩
  · left
    rcases (hB j).2.2 with h | ⟨_, _, h, -⟩ <;> rw [hj] at h <;> cases h
  · left
    rcases (hB j).2.2 with h | ⟨_, _, h, -⟩ <;> rw [hj] at h <;> cases h

theorem bb_reach (r : Run) (hF : r.Fair) (hR : RunRigid r) {u : Fin 2 → P} {t₀ : ℕ}
    (h₀ : BB u (gst r t₀)) : ∃ t ≥ t₀, BBExit u (gst r t) := by
  have hL2 : ∀ t, BB u (gst r t) → (∃ τ cf, (gst r t).ph 0 = .looked τ cf) →
      ∃ t' ≥ t, BBExit u (gst r t') := by
    intro t ht hl
    refine exit_phase (M := BB u) (L := BBExit u) r hF hR 0 (fun ph => ∃ τ cf, ph = .looked τ cf)
      (fun g adv ev hI hRa hm hL => (bb_step u g adv ev hI hRa hm).resolve_right hL) ?_ ht hl
    intro g adv ev hI hRa hm ⟨τ, cf, hl⟩ htr
    rcases bb_step u g adv ev hI hRa hm with h | h
    · exfalso
      rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y, hj⟩
      · rw [hl] at hj; cases hj
      · rw [hl] at hj
        simp only [GPh.looked.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        obtain ⟨hc0, hp0, h0'⟩ := hm 0
        have hcf : (cf (other 0)).2 = black := by
          rcases h0' with h' | ⟨τ'', cf'', h', hc⟩ <;> rw [hl] at h'
          · cases h'
          · simp only [GPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact hc
        have hown := (hI 0 τ cf hl).1
        have hout : (outcome cf 0).1 = white := by
          simp only [outcome, hown, hc0, hcf]
          rw [rule_B_B]
        have hc := (h 0).1
        rw [gstep_compute_looked hl] at hc
        simp [hout] at hc
        exact white_ne_black hc
      · rw [hl] at hj; cases hj
    · exact h
  rcases (h₀ 0).2.2 with hi | hl
  · obtain ⟨t₁, ht₁, h₁⟩ := exit_phase (M := BB u)
      (L := fun g => BBExit u g ∨ (BB u g ∧ ∃ τ cf, g.ph 0 = .looked τ cf)) r hF hR 0
      (fun ph => ph = .idle)
      (fun g adv ev hI hRa hm hL => (bb_step u g adv ev hI hRa hm).resolve_right (fun h => hL (Or.inl h)))
      (by
        intro g adv ev hI hRa hm hi htr
        rcases bb_step u g adv ev hI hRa hm with h | h
        · right
          refine ⟨h, ?_⟩
          rcases htr with ⟨rfl, hj⟩ | ⟨rfl, τ', cf', hj⟩ | ⟨rfl, y, hj⟩
          · rw [gstep_look_idle hj]
            exact ⟨adv.travel 0, fun k => (g.pos k, g.col k), by simp⟩
          · rw [hi] at hj; cases hj
          · rw [hi] at hj; cases hj
        · exact Or.inl h) h₀ hi
    rcases h₁ with h | ⟨h, hl⟩
    · exact ⟨t₁, ht₁, h⟩
    · obtain ⟨t₂, ht₂, h₂⟩ := hL2 t₁ h hl
      exact ⟨t₂, by omega, h₂⟩
  · obtain ⟨τ, cf, hl, -⟩ := hl
    exact hL2 t₀ h₀ ⟨τ, cf, hl⟩

/-! ## Every mode leads to gathering -/

/-- The run reaches a gathered mode at or after `t₀`. -/
def ReachG (r : Run) (t₀ : ℕ) : Prop := ∃ t ≥ t₀, ∃ p, G p (gst r t)

theorem reachG_of {r : Run} {t₀ t₁ : ℕ} (h : t₀ ≤ t₁) (h₁ : ReachG r t₁) : ReachG r t₀ := by
  obtain ⟨t, ht, p, hp⟩ := h₁
  exact ⟨t, by omega, p, hp⟩

section Chain

variable (r : Run) (hF : r.Fair) (hR : RunRigid r)
include hF hR

theorem frzAll_reachG {t₀ : ℕ} (h : AnyFrzAll (gst r t₀)) : ReachG r t₀ := by
  obtain ⟨b, p, hb⟩ := h
  obtain ⟨t, ht, hG⟩ := frz_reach r hF hR hb
  exact ⟨t, ht, p, hG⟩

theorem convB_reachG {m : P} {t₀ : ℕ} (h : ConvB m (gst r t₀)) : ReachG r t₀ := by
  obtain ⟨t, ht, hG | ⟨b, hb⟩⟩ := convB_reach r hF hR h
  · exact ⟨t, ht, m, hG⟩
  · exact reachG_of ht (frzAll_reachG r hF hR ⟨b, m, hb⟩)

theorem hh_reachG {x : Fin 2} {m : P} {t₀ : ℕ} (h : HH x m (gst r t₀)) : ReachG r t₀ := by
  obtain ⟨t, ht, hC⟩ := hh_reach r hF hR h
  exact reachG_of ht (convB_reachG r hF hR hC)

theorem e1b_reachG {z : Fin 2} {q : P} {t₀ : ℕ} (h : E1b z q (gst r t₀)) : ReachG r t₀ := by
  obtain ⟨t, ht, hG | hz⟩ := e1b_reach r hF hR h
  · exact ⟨t, ht, q, hG⟩
  · exact reachG_of ht (frzAll_reachG r hF hR hz)

theorem e1a_reachG {z : Fin 2} {a q : P} (haq : a ≠ q) {t₀ : ℕ} (h : E1a z a q (gst r t₀)) :
    ReachG r t₀ := by
  obtain ⟨t, ht, h1 | ⟨x, hx⟩ | hz⟩ := e1a_reach r hF hR haq h
  · exact reachG_of ht (e1b_reachG r hF hR h1)
  · exact reachG_of ht (hh_reachG r hF hR hx)
  · exact reachG_of ht (frzAll_reachG r hF hR hz)

theorem d1_reachG {z : Fin 2} {a q : P} (haq : a ≠ q) {t₀ : ℕ} (h : D1 z a q (gst r t₀)) :
    ReachG r t₀ := by
  obtain ⟨t, ht, h1 | h1⟩ := d1_reach r hF hR h
  · exact reachG_of ht (e1a_reachG r hF hR haq h1)
  · exact reachG_of ht (e1b_reachG r hF hR h1)

theorem bb_reachG {u : Fin 2 → P} (hu : u 0 ≠ u 1) {t₀ : ℕ} (h : BB u (gst r t₀)) :
    ReachG r t₀ := by
  obtain ⟨t, ht, hz | ⟨z, hz⟩⟩ := bb_reach r hF hR h
  · exact reachG_of ht (frzAll_reachG r hF hR hz)
  · have hne : u z ≠ u (other z) := by
      rcases fin_two' z with rfl | rfl
      · exact hu
      · exact Ne.symm hu
    exact reachG_of ht (d1_reachG r hF hR hne hz)

/-- **Every fair run with full moves reaches a gathered mode**, from every start. -/
theorem reach_G : ReachG r 0 := by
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
    · -- both white
      refine e1a_reachG r hF hR (z := 0) (a := u 0) (q := u 1) hpos ?_
      rw [h0]
      exact ⟨by simpa using h1c, rfl, Or.inl rfl, h0c, rfl, Or.inl rfl⟩
    · -- robot 1 black
      refine frzAll_reachG r hF hR ⟨1, u 1, ?_⟩
      rw [h0]
      exact ⟨h1c, Or.inr ⟨rfl, Or.inl rfl⟩, by simpa using h0c, (fun τ cf h => by simp at h)⟩
    · -- robot 0 black
      refine frzAll_reachG r hF hR ⟨0, u 0, ?_⟩
      rw [h0]
      exact ⟨h0c, Or.inr ⟨rfl, Or.inl rfl⟩, by simpa using h1c, (fun τ cf h => by simp at h)⟩
    · -- both black
      refine bb_reachG r hF hR (u := u) hpos ?_
      rw [h0]
      intro i
      rcases fin_two' i with rfl | rfl
      · exact ⟨h0c, rfl, Or.inl rfl⟩
      · exact ⟨h1c, rfl, Or.inl rfl⟩

/-- **Heriban's algorithm gathers under true ASYNC with full moves**: in every fair event run
whose adversary lets every move reach its destination -- any start, any colours, any frames --
both robots are at one point from some time on, and stay there. -/
theorem gathers : ∃ p T, ∀ t ≥ T, ∀ i, r.pos t i = p := by
  obtain ⟨T, -, p, hG⟩ := reach_G r hF hR
  refine ⟨p, T, fun t ht i => ?_⟩
  rw [pos_eq]
  exact (g_forever r hR hG t ht i).1

end Chain

/-- **The goal of the event model**: under true ASYNC, with full moves, Heriban's program meets
the gathering goal of `Assemble/PlaneAsync.lean` in every fair run. -/
theorem heriban_async_rigid (r : Run) (hR : RunRigid r) (hF : r.Fair) :
    ∃ T, r.HoldsFrom (gatheredAt axes_two_lights planeAlgorithm) T := by
  obtain ⟨p, T, h⟩ := gathers r hF hR
  exact ⟨T, p, fun t ht i => h t ht i⟩

/-- **ASYNC solvability transfers to the rounds** (the embedding of `Assemble/PlaneAsync.lean`
at work): every round execution of Heriban's program with a fair schedule and full moves
gathers, as a consequence of the event-level theorem. -/
theorem heriban_rounds_rigid (e : Execution Sys Alg) (hfair : e.sched.Fair)
    (hrig : ∀ t, Rigid (e.adv t)) :
    ∃ T, RoundHoldsFrom e (gatheredAt axes_two_lights planeAlgorithm) T :=
  round_solves_of_event_ok (paths := Pth) (Ok := fun a => Rigid a)
    (planePaths_plain (PlaneAlgo.noKeep_of_axes _ rfl)) (by norm_num)
    (fun r _ hF hok => heriban_async_rigid r hok hF) e rfl hfair hrig

end MobilityMatters.Survey.Gathering.HeribanTwoLightsAsync
