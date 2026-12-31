module

public import MobilityMatters.Survey.Gathering.FcomAlg5Start

@[expose] public section

/-!
# Algorithm 5 on the line: the *Come* phase (HH, X, Y) and the gathered mode G

`proof/gathering-fcom-alg5.md` §1.  The positions `q` at the first `Come` (`q 1 - q 0 ∈ (1, 2]`),
the interval `I = [q 0, q 1]`, its midpoint `mid q`, and the half-intervals `seg i = [q i, mid q]`.
-/

namespace MobilityMatters.Survey.Gathering.FcomAlg5

open Classical MobilityMatters
open MobilityMatters.Plane hiding other
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Variants.Gathering.TwoFcomRendezvous (other other_zero other_one other_other
  other_ne eq_or_eq_other)

set_option linter.unusedSectionVars false

/-! ## The interval of the first `Come` -/

section Geo

variable (q : Fin 2 → ℝ)

/-- The midpoint. -/
noncomputable def mid : ℝ := (q 0 + q 1) / 2

/-- The point is in `I`. -/
def inI (x : ℝ) : Prop := q 0 ≤ x ∧ x ≤ q 1

/-- The point is in the half-interval of robot `i`. -/
def inSeg (i : Fin 2) (x : ℝ) : Prop := x ∈ Set.uIcc (q i) (mid q)

/-- The interval of the first `Come` is a band interval. -/
def QOk : Prop := 1 < q 1 - q 0 ∧ q 1 - q 0 ≤ 2

variable {q}

theorem mid_seg (i : Fin 2) : inSeg q i (mid q) := Set.right_mem_uIcc
theorem q_seg (i : Fin 2) : inSeg q i (q i) := Set.left_mem_uIcc

theorem seg_I (hq : QOk q) {i : Fin 2} {x : ℝ} (h : inSeg q i x) : inI q x := by
  unfold inSeg mid at h; unfold inI
  rw [Set.mem_uIcc] at h
  rcases fin_two' i with rfl | rfl <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;>
    linarith [hq.1]

theorem mid_I (hq : QOk q) : inI q (mid q) := seg_I hq (mid_seg 0)
theorem q_I (hq : QOk q) (i : Fin 2) : inI q (q i) := seg_I hq (q_seg i)

theorem abs_mid (hq : QOk q) {x : ℝ} (h : inI q x) : |x - mid q| ≤ 1 := by
  unfold inI at h; unfold mid
  rw [abs_le]; constructor <;> linarith [hq.2]

theorem I_close (hq : QOk q) {x y : ℝ} (hx : inI q x) (hy : inI q y) : |x - y| ≤ 2 := by
  unfold inI at hx hy
  rw [abs_le]; constructor <;> linarith [hq.2]

theorem seg_close (hq : QOk q) {i : Fin 2} {x y : ℝ} (hx : inSeg q i x) (hy : inSeg q i y) :
    |x - y| ≤ 1 := by
  unfold inSeg mid at hx hy
  rw [Set.mem_uIcc] at hx hy
  rw [abs_le]
  rcases fin_two' i with rfl | rfl <;> rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hy with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> constructor <;> linarith [hq.1, hq.2]

theorem uIcc_I {a b z : ℝ} (ha : inI q a) (hb : inI q b) (hz : z ∈ Set.uIcc a b) : inI q z := by
  unfold inI at ha hb ⊢
  rw [Set.mem_uIcc] at hz
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith

theorem uIcc_seg {i : Fin 2} {a b z : ℝ} (ha : inSeg q i a) (hb : inSeg q i b)
    (hz : z ∈ Set.uIcc a b) : inSeg q i z :=
  Set.uIcc_subset_uIcc ha hb hz

theorem midpt_I {a b : ℝ} (ha : inI q a) (hb : inI q b) : inI q ((a + b) / 2) := by
  unfold inI at ha hb ⊢; constructor <;> linarith

end Geo

/-! ## The gathered mode -/

/-- **Gathered at `p`**: both robots at `p`, every pending action keeps them there. -/
def G (p : ℝ) (l : LS) : Prop :=
  ∀ i, l.pos i = p ∧ (∀ τ cf, l.ph i = .looked τ cf → stop1 (cf i).1 (ldest cf i) τ = p) ∧
    (∀ y, l.ph i = .moving y → y = p)

theorem ldest_same {cf : LCF} {i : Fin 2} (h : (cf (other i)).1 = (cf i).1) :
    ldest cf i = (cf i).1 := by simp [ldest, h]

section GSec

variable {u₀ e : P} (he : ‖e‖ = 1)
include he

theorem g_step {p : ℝ} {l : LS} {adv : PlaneAdv 2} {ev : Ev 2 P} (hG : G p l) :
    G p (lstep u₀ e l adv ev) := by
  rcases lstep_cases' he l adv ev with h | ⟨j, rfl, hn, hj, h⟩ | ⟨j, τ, cf, rfl, hn, hj, h⟩ |
    ⟨j, y, z, hn, hj, hz, h⟩ | ⟨j, y, rfl, hn, hj, h⟩ <;> rw [h]
  · exact hG
  · intro i
    by_cases hij : i = j
    · subst hij
      refine ⟨(hG i).1, fun τ cf h => ?_, fun y h => by simp [lookS] at h⟩
      simp only [lookS, Function.update_self, LPh.looked.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hs : (lcur l (other i)).1 = (lcur l i).1 := by
        simp [lcur, (hG i).1, (hG (other i)).1]
      rw [ldest_same hs, stop1_exact _ (by simp)]
      exact (hG i).1
    · obtain ⟨h1, h2, h3⟩ := hG i
      refine ⟨h1, fun τ cf h => h2 τ cf ?_, fun y h => h3 y ?_⟩ <;>
        simpa [lookS, Function.update_of_ne hij] using h
  · intro i
    by_cases hij : i = j
    · subst hij
      refine ⟨(hG i).1, fun τ' cf' h => by simp [compS] at h, fun y h => ?_⟩
      simp only [compS, Function.update_self, LPh.moving.injEq] at h
      rw [← h]; exact (hG i).2.1 τ cf hj
    · obtain ⟨h1, h2, h3⟩ := hG i
      refine ⟨h1, fun τ cf h => h2 τ cf ?_, fun y h => h3 y ?_⟩ <;>
        simpa [compS, Function.update_of_ne hij] using h
  · intro i
    by_cases hij : i = j
    · subst hij
      have hy := (hG i).2.2 y hj
      rw [(hG i).1, hy] at hz
      refine ⟨by simp [progS, uIcc_self_eq hz], fun τ cf h => (hG i).2.1 τ cf h,
        fun y' h => (hG i).2.2 y' h⟩
    · obtain ⟨h1, h2, h3⟩ := hG i
      exact ⟨by simpa [progS, Function.update_of_ne hij] using h1, h2, h3⟩
  · intro i
    by_cases hij : i = j
    · subst hij
      refine ⟨by simp [arrS, (hG i).2.2 y hj], fun τ cf h => by simp [arrS] at h,
        fun y' h => by simp [arrS] at h⟩
    · obtain ⟨h1, h2, h3⟩ := hG i
      refine ⟨by simpa [arrS, Function.update_of_ne hij] using h1, fun τ cf h => h2 τ cf ?_,
        fun y h => h3 y ?_⟩ <;> simpa [arrS, Function.update_of_ne hij] using h

end GSec

/-! ## Y: one robot terminated -/

/-- **Y `a`**: robot `a` terminated at a point of `I`, showing `Come`, its move ended; the other
robot inside `I`, every target inside `I`, and a snapshot of `Come` at distance `0` only at the
terminated robot's point. -/
def Y (q : Fin 2 → ℝ) (a : Fin 2) (l : LS) : Prop :=
  l.hal a ∧ l.col a = cC ∧ l.ph a = .moving (l.pos a) ∧ inI q (l.pos a) ∧
  ¬ l.hal (other a) ∧ inI q (l.pos (other a)) ∧
  (l.ph (other a) = .idle ∨ (∃ y, l.ph (other a) = .moving y ∧ inI q y) ∨
   ∃ τ cf, l.ph (other a) = .looked τ cf ∧
    (((cf a).2 = cS ∧ 1 < sds cf (other a) ∧ sds cf (other a) ≤ 2) ∨
     ((cf a).2 ≠ cS ∧ inI q (cf a).1 ∧
       ((cf a).2 = cC → (cf a).1 = l.pos (other a) → l.pos (other a) = l.pos a))))

theorem eq_other_of_hal {l : LS} {a j : Fin 2} (ha : l.hal a) (hj : ¬ l.hal j) : j = other a := by
  rcases eq_or_eq_other a j with h | h
  · subst h; exact absurd ha hj
  · exact h

section YSec

variable {u₀ e : P} (he : ‖e‖ = 1)
include he

theorem y_step {q : Fin 2 → ℝ} (hq : QOk q) {a : Fin 2} {l : LS} {adv : PlaneAdv 2}
    {ev : Ev 2 P} (hI : LInv l) (hY : Y q a l) :
    Y q a (lstep u₀ e l adv ev) ∨ G (l.pos a) (lstep u₀ e l adv ev) := by
  obtain ⟨hha, hca, hpa, hIa, hnb, hIb, hph⟩ := hY
  have hoa : other (other a) = a := other_other a
  have hab : a ≠ other a := (other_ne a).symm
  rcases lstep_cases' he l adv ev with h | ⟨j, rfl, hn, hj, h⟩ | ⟨j, τ, cf, rfl, hn, hj, h⟩ |
    ⟨j, y, z, hn, hj, hz, h⟩ | ⟨j, y, rfl, hn, hj, h⟩ <;> rw [h]
  · exact Or.inl ⟨hha, hca, hpa, hIa, hnb, hIb, hph⟩
  all_goals obtain rfl : j = other a := eq_other_of_hal hha hn
  · -- the other robot looks
    left
    refine ⟨hha, hca, by simp [lookS, hab, hpa], hIa, hnb, hIb, Or.inr (Or.inr ⟨adv.travel (other a), lcur l,
      by simp [lookS], Or.inr ⟨?_, ?_, fun _ h' => ?_⟩⟩)⟩
    · simp [lcur, hca, cC, cS]
    · exact hIa
    · simp only [lookS, lcur] at h' ⊢; exact h'.symm
  · -- the other robot computes
    have hcf := hI _ τ cf hj
    have hcb : (cf (other a)).1 = l.pos (other a) := by rw [hcf]
    rcases hph with h' | ⟨y, h', -⟩ | ⟨τ', cf', h', hsnap⟩ <;> rw [hj] at h'
    · cases h'
    · cases h'
    simp only [LPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'
    have hcolC : (compS l (other a) τ cf).col a = cC := by simp [compS, hab, hca]
    rcases hsnap with ⟨hS, hd1, hd2⟩ | ⟨hnS, hIc, hzero⟩
    · -- a stale snapshot of `Start` in the band: stay
      have hS' : (cf (other (other a))).2 = cS := by rw [hoa]; exact hS
      obtain ⟨-, ht, hnh⟩ := S_compute τ hS' (by linarith)
      left
      refine ⟨by simp [compS, hab, hha], hcolC, by simp [compS, hab, hpa], hIa, ?_, hIb,
        Or.inr (Or.inl ⟨stop1 (cf (other a)).1 (ldest cf (other a)) τ, by simp [compS], ?_⟩)⟩
      · simp only [compS, Function.update_self]; rintro (h | h); exact hnb h; exact hnh h
      · rw [ht, hcb, sact_band hd1 hd2, mul_zero, add_zero]; exact hIb
    · rcases col_cases (cf a).2 with hS | hR | hC
      · exact absurd hS hnS
      · have hR' : (cf (other (other a))).2 = cR := by rw [hoa]; exact hR
        obtain ⟨-, ht, hnh⟩ := R_compute τ hR'
        left
        refine ⟨by simp [compS, hab, hha], hcolC, by simp [compS, hab, hpa], hIa, ?_, hIb,
          Or.inr (Or.inl ⟨stop1 (cf (other a)).1 (ldest cf (other a)) τ, by simp [compS], ?_⟩)⟩
        · simp only [compS, Function.update_self]; rintro (h | h); exact hnb h; exact hnh h
        · rw [ht]; split_ifs
          · rw [hoa, hcb]; exact midpt_I hIb hIc
          · rw [hcb]; exact hIb
      · have hC' : (cf (other (other a))).2 = cC := by rw [hoa]; exact hC
        by_cases h0 : (cf a).1 = l.pos (other a)
        · -- terminates at the terminated robot's point: gathered
          have h0' : (cf (other (other a))).1 = (cf (other a)).1 := by rw [hoa, h0, hcb]
          obtain ⟨-, ht, -⟩ := C_compute_zero τ hC' h0'
          have hpb : l.pos (other a) = l.pos a := hzero hC h0
          right
          intro i
          by_cases hi : i = other a
          · subst hi
            refine ⟨by simp [compS, hpb], fun τ' cf' h => by simp [compS] at h, fun y h => ?_⟩
            simp only [compS, Function.update_self, LPh.moving.injEq] at h
            rw [← h, ht, hcb, hpb]
          · obtain rfl : i = a := by
              rcases eq_or_eq_other a i with h' | h'; exact h'; exact absurd h' hi
            refine ⟨rfl, fun τ' cf' h => ?_, fun y h => ?_⟩
            · simp [compS, hab, hpa] at h
            · simp only [compS, Function.update_of_ne hab, hpa, LPh.moving.injEq] at h
              exact h.symm
        · have h0' : (cf (other (other a))).1 ≠ (cf (other a)).1 := by rw [hoa, hcb]; exact h0
          obtain ⟨-, hdest, hnh⟩ := C_compute_pos τ hC' h0'
          left
          refine ⟨by simp [compS, hab, hha], hcolC, by simp [compS, hab, hpa], hIa, ?_, hIb,
            Or.inr (Or.inl ⟨stop1 (cf (other a)).1 (ldest cf (other a)) τ, by simp [compS], ?_⟩)⟩
          · simp only [compS, Function.update_self]; rintro (h | h); exact hnb h; exact hnh h
          · rw [hdest, hoa]
            exact uIcc_I (by rw [hcb]; exact hIb) hIc (stop1_mem _ _ _)
  · -- progress of the other robot
    left
    rcases hph with h' | ⟨y', h', hy'⟩ | ⟨τ', cf', h', -⟩ <;> rw [hj] at h'
    · cases h'
    · simp only [LPh.moving.injEq] at h'; subst h'
      refine ⟨hha, hca, by simp [progS, hab, hpa], by simpa [progS, hab] using hIa, hnb,
        by simpa [progS] using uIcc_I hIb hy' hz, Or.inr (Or.inl ⟨y, hj, hy'⟩)⟩
    · cases h'
  · -- arrival of the other robot
    left
    rcases hph with h' | ⟨y', h', hy'⟩ | ⟨τ', cf', h', -⟩ <;> rw [hj] at h'
    · cases h'
    · simp only [LPh.moving.injEq] at h'; subst h'
      refine ⟨hha, hca, by simp [arrS, hab, hpa], by simpa [arrS, hab] using hIa, hnb,
        by simpa [arrS] using hy', Or.inl (by simp [arrS])⟩
    · cases h'

end YSec

/-! ## X: `B` to the midpoint, `A` chasing -/

/-- The robot `B` of X: shows `Come`, moving to the midpoint inside its half-interval, or at the
midpoint with a snapshot of `Ready` inside `I` or of `Come` at the midpoint. -/
def XB (q : Fin 2 → ℝ) (B : Fin 2) (l : LS) : Prop :=
  l.col B = cC ∧ ((l.ph B = .moving (mid q) ∧ inSeg q B (l.pos B)) ∨
    (l.pos B = mid q ∧ (l.ph B = .idle ∨ l.ph B = .moving (mid q) ∨
      ∃ τ cf, l.ph B = .looked τ cf ∧ (((cf (other B)).2 = cR ∧ inI q (cf (other B)).1) ∨
        ((cf (other B)).2 = cC ∧ (cf (other B)).1 = mid q)))))

/-- The robot `A` of X: shows `Ready`, inside `I`, targets inside `I`, a snapshot of `Start`
in the band (stale) or of `Come` inside `B`'s half-interval. -/
def XA (q : Fin 2 → ℝ) (A : Fin 2) (l : LS) : Prop :=
  l.col A = cR ∧ inI q (l.pos A) ∧ (l.ph A = .idle ∨ (∃ y, l.ph A = .moving y ∧ inI q y) ∨
    ∃ τ cf, l.ph A = .looked τ cf ∧ (((cf (other A)).2 = cS ∧ 1 < sds cf A ∧ sds cf A ≤ 2) ∨
      ((cf (other A)).2 = cC ∧ inSeg q (other A) (cf (other A)).1)))

/-- If `B` holds a snapshot of `Come`, every terminating snapshot of `A` is at the midpoint. -/
def XInv (q : Fin 2 → ℝ) (B : Fin 2) (l : LS) : Prop :=
  (∃ τ cf, l.ph B = .looked τ cf ∧ (cf (other B)).2 = cC) →
    ∀ τ cf, l.ph (other B) = .looked τ cf → (cf B).2 = cC → (cf B).1 = l.pos (other B) →
      l.pos (other B) = mid q

/-- **X `B`**. -/
def X (q : Fin 2 → ℝ) (B : Fin 2) (l : LS) : Prop :=
  (∀ i, ¬ l.hal i) ∧ XB q B l ∧ XA q (other B) l ∧ XInv q B l

theorem not_hal_compS {l : LS} (h : ∀ i, ¬ l.hal i) {j : Fin 2} {τ : ℝ} {cf : LCF}
    (hn : ¬ lhalt cf j) : ∀ i, ¬ (compS l j τ cf).hal i := by
  intro i
  by_cases hij : i = j
  · subst hij; simp only [compS, Function.update_self]; rintro (h' | h'); exact h i h'; exact hn h'
  · simp only [compS, Function.update_of_ne hij]; exact h i

/-- The phase part of `XB` at the midpoint, transported to a state with the same phase. -/
theorem XBm_congr {q : Fin 2 → ℝ} {B : Fin 2} {l l' : LS} (hph : l'.ph B = l.ph B)
    (h : l.ph B = .idle ∨ l.ph B = .moving (mid q) ∨
      ∃ τ cf, l.ph B = .looked τ cf ∧ (((cf (other B)).2 = cR ∧ inI q (cf (other B)).1) ∨
        ((cf (other B)).2 = cC ∧ (cf (other B)).1 = mid q))) :
    l'.ph B = .idle ∨ l'.ph B = .moving (mid q) ∨
      ∃ τ cf, l'.ph B = .looked τ cf ∧ (((cf (other B)).2 = cR ∧ inI q (cf (other B)).1) ∨
        ((cf (other B)).2 = cC ∧ (cf (other B)).1 = mid q)) := by
  rw [hph]; exact h

/-- The phase part of `XA`, transported to a state with the same phase. -/
theorem XAph_congr {q : Fin 2 → ℝ} {A : Fin 2} {l l' : LS} (hph : l'.ph A = l.ph A)
    (h : l.ph A = .idle ∨ (∃ y, l.ph A = .moving y ∧ inI q y) ∨
      ∃ τ cf, l.ph A = .looked τ cf ∧ (((cf (other A)).2 = cS ∧ 1 < sds cf A ∧ sds cf A ≤ 2) ∨
        ((cf (other A)).2 = cC ∧ inSeg q (other A) (cf (other A)).1))) :
    l'.ph A = .idle ∨ (∃ y, l'.ph A = .moving y ∧ inI q y) ∨
      ∃ τ cf, l'.ph A = .looked τ cf ∧ (((cf (other A)).2 = cS ∧ 1 < sds cf A ∧ sds cf A ≤ 2) ∨
        ((cf (other A)).2 = cC ∧ inSeg q (other A) (cf (other A)).1)) := by
  rw [hph]; exact h


section XSec

variable {u₀ e : P} (he : ‖e‖ = 1)
include he

theorem x_step {q : Fin 2 → ℝ} (hq : QOk q) {B : Fin 2} {l : LS} {adv : PlaneAdv 2}
    {ev : Ev 2 P} (hI : LInv l) (hX : X q B l) :
    X q B (lstep u₀ e l adv ev) ∨ Y q B (lstep u₀ e l adv ev) ∨
      Y q (other B) (lstep u₀ e l adv ev) := by
  obtain ⟨hh, ⟨hcB, hBst⟩, ⟨hcA, hIA, hAst⟩, hinv⟩ := hX
  have hoo : other (other B) = B := other_other B
  have hBA : B ≠ other B := (other_ne B).symm
  have hIB : inI q (l.pos B) := by
    rcases hBst with ⟨-, hs⟩ | ⟨hm, -⟩
    · exact seg_I hq hs
    · rw [hm]; exact mid_I hq
  have hsegB : inSeg q B (l.pos B) := by
    rcases hBst with ⟨-, hs⟩ | ⟨hm, -⟩
    · exact hs
    · rw [hm]; exact mid_seg B
  rcases lstep_cases' he l adv ev with h | ⟨j, rfl, hn, hj, h⟩ | ⟨j, τ, cf, rfl, hn, hj, h⟩ |
    ⟨j, y, z, hn, hj, hz, h⟩ | ⟨j, y, rfl, hn, hj, h⟩ <;> rw [h]
  · exact Or.inl ⟨hh, ⟨hcB, hBst⟩, ⟨hcA, hIA, hAst⟩, hinv⟩
  · -- a *Look*
    by_cases hjB : j = B
    · subst hjB
      have hm : l.pos j = mid q := by
        rcases hBst with ⟨h', -⟩ | ⟨hm, -⟩
        · rw [hj] at h'; cases h'
        · exact hm
      refine Or.inl ⟨hh, ⟨hcB, Or.inr ⟨hm, Or.inr (Or.inr ⟨adv.travel j, lcur l, by simp [lookS],
        Or.inl ⟨by simp [lcur, hcA], hIA⟩⟩)⟩⟩, ⟨hcA, hIA, XAph_congr (by simp [lookS, hBA.symm]) hAst⟩,
        ?_⟩
      rintro ⟨τ', cf', h', hC⟩
      simp only [lookS, Function.update_self, LPh.looked.injEq] at h'
      obtain ⟨-, rfl⟩ := h'
      simp [lcur, hcA, cR, cC] at hC
    · obtain rfl : j = other B := other_eq_iff.1 hjB
      refine Or.inl ⟨hh, ⟨hcB, ?_⟩, ⟨hcA, hIA, Or.inr (Or.inr ⟨adv.travel (other B), lcur l,
        by simp [lookS], Or.inr ⟨by simp [lcur, hoo, hcB], by simp [lcur, hoo]; exact hsegB⟩⟩)⟩, ?_⟩
      · rcases hBst with h' | ⟨hm, h'⟩
        · exact Or.inl (by simpa [lookS, hBA] using h')
        · exact Or.inr ⟨hm, XBm_congr (by simp [lookS, hBA]) h'⟩
      · rintro ⟨τ', cf', h', hC⟩ τ'' cf'' h''
        simp only [lookS, Function.update_of_ne hBA] at h'
        simp only [lookS, Function.update_self, LPh.looked.injEq] at h''
        obtain ⟨-, rfl⟩ := h''
        intro _ hpos
        have hm : l.pos B = mid q := by
          rcases hBst with ⟨h0, -⟩ | ⟨hm, -⟩
          · rw [h0] at h'; cases h'
          · exact hm
        simp only [lcur, lookS] at hpos ⊢
        rw [← hpos, hm]
  · -- a *Compute*
    have hcf := hI j τ cf hj
    by_cases hjB : j = B
    · subst hjB
      rcases hBst with ⟨h', -⟩ | ⟨hm, h'⟩
      · rw [hj] at h'; cases h'
      rcases h' with h' | h' | ⟨τ', cf', h', hR | hC⟩ <;> rw [hj] at h'
      · cases h'
      · cases h'
      · simp only [LPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'
        obtain ⟨hcol, ht, hnh⟩ := R_compute τ hR.1
        have hcj : (cf j).1 = mid q := by rw [hcf, hm]
        have hd : ¬ (1 < ld cf j ∧ ld cf j ≤ 2) := by
          rintro ⟨h1, -⟩
          have := abs_mid hq hR.2
          rw [ld, hcj] at h1
          linarith
        rw [if_neg hd, hcj] at ht
        refine Or.inl ⟨not_hal_compS hh hnh, ⟨by simp [compS, hcol], Or.inr ⟨by simp [compS, hm],
          Or.inr (Or.inl (by simp [compS, hcj, ht]))⟩⟩, ⟨by simp [compS, hBA.symm, hcA],
          by simpa [compS] using hIA, XAph_congr (by simp [compS, hBA.symm]) hAst⟩, ?_⟩
        rintro ⟨τ', cf', h', -⟩; simp [compS] at h'
      · simp only [LPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'
        -- terminates at the midpoint
        have hcj : (cf j).1 = mid q := by rw [hcf, hm]
        obtain ⟨hcol, ht, hhalt⟩ := C_compute_zero τ hC.1 (by rw [hC.2, hcj])
        rw [hcj] at ht
        right; left
        refine ⟨by simp [compS, hhalt], by simp [compS, hcol], by simp [compS, ht, hcj, hm],
          by simpa [compS, hm] using mid_I hq, by simpa [compS, hBA.symm] using hh (other j),
          by simpa [compS] using hIA, ?_⟩
        rcases hAst with h' | ⟨y', h', hy'⟩ | ⟨τ', cf', h', hS | hC'⟩
        · exact Or.inl (by simp [compS, hBA.symm, h'])
        · exact Or.inr (Or.inl ⟨y', by simp [compS, hBA.symm, h'], hy'⟩)
        · refine Or.inr (Or.inr ⟨τ', cf', by simp [compS, hBA.symm, h'], Or.inl ?_⟩)
          rw [hoo] at hS; exact hS
        · refine Or.inr (Or.inr ⟨τ', cf', by simp [compS, hBA.symm, h'], Or.inr ⟨?_, ?_, ?_⟩⟩)
          · rw [hoo] at hC'; rw [hC'.1]; decide
          · rw [hoo] at hC'; exact seg_I hq hC'.2
          · intro _ hpos
            rw [hoo] at hC'
            have := hinv ⟨τ, cf, hj, hC.1⟩ τ' cf' h' hC'.1 hpos
            simp only [compS]
            rw [this, hm]
    · obtain rfl : j = other B := other_eq_iff.1 hjB
      rcases hAst with h' | ⟨y', h', -⟩ | ⟨τ', cf', h', hS | hC⟩ <;> rw [hj] at h'
      · cases h'
      · cases h'
      · simp only [LPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'
        -- stale `Start` in the band: stay, `Ready`
        obtain ⟨hcol, ht, hnh⟩ := S_compute τ hS.1 (by linarith [hS.2.1])
        refine Or.inl ⟨not_hal_compS hh hnh, ⟨by simp [compS, hBA, hcB], ?_⟩,
          ⟨by simp [compS, hcol, scol_band hS.2.1 hS.2.2], by simpa [compS] using hIA,
            Or.inr (Or.inl ⟨stop1 (cf (other B)).1 (ldest cf (other B)) τ, by simp [compS], ?_⟩)⟩, ?_⟩
        · rcases hBst with hb | ⟨hm, hb⟩
          · exact Or.inl (by simpa [compS, hBA] using hb)
          · exact Or.inr ⟨by simpa [compS] using hm, XBm_congr (by simp [compS, hBA]) hb⟩
        · rw [ht, sact_band hS.2.1 hS.2.2, mul_zero, add_zero, hcf]; exact hIA
        · rintro - τ'' cf'' h''; simp [compS] at h''
      · simp only [LPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'
        have hcj : (cf (other B)).1 = l.pos (other B) := by rw [hcf]
        rw [hoo] at hC
        have hC1 : (cf (other (other B))).2 = cC := by rw [hoo]; exact hC.1
        by_cases h0 : (cf B).1 = l.pos (other B)
        · -- terminates
          obtain ⟨hcol, ht, hhalt⟩ := C_compute_zero τ hC1 (by rw [hoo, h0, hcj])
          rw [hcj] at ht
          right; right
          refine ⟨by simp [compS, hhalt], by simp [compS, hcol], by simp [compS, ht, hcj],
            by simpa [compS] using hIA, ?_, ?_, ?_⟩
          · rw [hoo]; simpa [compS, hBA] using hh B
          · rw [hoo]; simpa [compS] using hIB
          · rw [hoo]
            rcases hBst with ⟨hb, -⟩ | ⟨hm, hb⟩
            · exact Or.inr (Or.inl ⟨mid q, by simp [compS, hBA, hb], mid_I hq⟩)
            · rcases hb with hb | hb | ⟨τ'', cf'', hb, hR | hC'⟩
              · exact Or.inl (by simp [compS, hBA, hb])
              · exact Or.inr (Or.inl ⟨mid q, by simp [compS, hBA, hb], mid_I hq⟩)
              · refine Or.inr (Or.inr ⟨τ'', cf'', by simp [compS, hBA, hb], Or.inr ⟨?_, ?_, ?_⟩⟩)
                · rw [hR.1]; decide
                · exact hR.2
                · intro hc; rw [hR.1] at hc; exact absurd hc (by decide)
              · refine Or.inr (Or.inr ⟨τ'', cf'', by simp [compS, hBA, hb], Or.inr ⟨?_, ?_, ?_⟩⟩)
                · rw [hC'.1]; decide
                · rw [hC'.2]; exact mid_I hq
                · intro _ _
                  have := hinv ⟨τ'', cf'', hb, hC'.1⟩ τ cf hj hC.1 h0
                  simp only [compS]; rw [this, hm]
        · obtain ⟨hcol, hdest, hnh⟩ := C_compute_pos τ hC1 (by rw [hoo, hcj]; exact h0)
          refine Or.inl ⟨not_hal_compS hh hnh, ⟨by simp [compS, hBA, hcB], ?_⟩,
            ⟨by simp [compS, hcol], by simpa [compS] using hIA,
              Or.inr (Or.inl ⟨stop1 (cf (other B)).1 (ldest cf (other B)) τ, by simp [compS], ?_⟩)⟩,
            ?_⟩
          · rcases hBst with hb | ⟨hm, hb⟩
            · exact Or.inl (by simpa [compS, hBA] using hb)
            · exact Or.inr ⟨by simpa [compS] using hm, XBm_congr (by simp [compS, hBA]) hb⟩
          · rw [hdest, hoo]
            exact uIcc_I (by rw [hcj]; exact hIA) (seg_I hq hC.2) (stop1_mem _ _ _)
          · rintro - τ'' cf'' h''; simp [compS] at h''
  · -- a progress
    by_cases hjB : j = B
    · subst hjB
      have hy : y = mid q := by
        rcases hBst with ⟨h', -⟩ | ⟨-, h' | h' | ⟨τ', cf', h', -⟩⟩ <;> rw [hj] at h'
        · simp only [LPh.moving.injEq] at h'; exact h'
        · cases h'
        · simp only [LPh.moving.injEq] at h'; exact h'
        · cases h'
      subst hy
      have hz' : inSeg q j z := uIcc_seg hsegB (mid_seg j) hz
      refine Or.inl ⟨hh, ⟨hcB, Or.inl ⟨by simp [progS, hj], by simpa [progS] using hz'⟩⟩,
        ⟨hcA, by simpa [progS, hBA.symm] using hIA, XAph_congr rfl hAst⟩, ?_⟩
      rintro ⟨τ', cf', h', -⟩; simp only [progS] at h'; rw [hj] at h'; cases h'
    · obtain rfl : j = other B := other_eq_iff.1 hjB
      have hy : inI q y := by
        rcases hAst with h' | ⟨y', h', hy'⟩ | ⟨τ', cf', h', -⟩ <;> rw [hj] at h'
        · cases h'
        · simp only [LPh.moving.injEq] at h'; subst h'; exact hy'
        · cases h'
      refine Or.inl ⟨hh, ⟨hcB, ?_⟩, ⟨hcA, by simpa [progS] using uIcc_I hIA hy hz,
        Or.inr (Or.inl ⟨y, hj, hy⟩)⟩, ?_⟩
      · rcases hBst with h' | ⟨hm, h'⟩
        · exact Or.inl ⟨h'.1, by simpa [progS, hBA] using h'.2⟩
        · exact Or.inr ⟨by simpa [progS, hBA] using hm, h'⟩
      · rintro - τ' cf' h'; simp only [progS] at h'; rw [hj] at h'; cases h'
  · -- an arrival
    by_cases hjB : j = B
    · subst hjB
      have hy : y = mid q := by
        rcases hBst with ⟨h', -⟩ | ⟨-, h' | h' | ⟨τ', cf', h', -⟩⟩ <;> rw [hj] at h'
        · simp only [LPh.moving.injEq] at h'; exact h'
        · cases h'
        · simp only [LPh.moving.injEq] at h'; exact h'
        · cases h'
      subst hy
      refine Or.inl ⟨hh, ⟨hcB, Or.inr ⟨by simp [arrS], Or.inl (by simp [arrS])⟩⟩,
        ⟨hcA, by simpa [arrS, hBA.symm] using hIA, XAph_congr (by simp [arrS, hBA.symm]) hAst⟩, ?_⟩
      rintro ⟨τ', cf', h', -⟩; simp [arrS] at h'
    · obtain rfl : j = other B := other_eq_iff.1 hjB
      have hy : inI q y := by
        rcases hAst with h' | ⟨y', h', hy'⟩ | ⟨τ', cf', h', -⟩ <;> rw [hj] at h'
        · cases h'
        · simp only [LPh.moving.injEq] at h'; subst h'; exact hy'
        · cases h'
      refine Or.inl ⟨hh, ⟨hcB, ?_⟩, ⟨hcA, by simpa [arrS] using hy, Or.inl (by simp [arrS])⟩, ?_⟩
      · rcases hBst with h' | ⟨hm, h'⟩
        · exact Or.inl ⟨by simpa [arrS, hBA] using h'.1, by simpa [arrS, hBA] using h'.2⟩
        · exact Or.inr ⟨by simpa [arrS, hBA] using hm, XBm_congr (by simp [arrS, hBA]) h'⟩
      · rintro - τ' cf' h'; simp [arrS] at h'

end XSec


/-! ## HH: both robots to the midpoint -/

/-- Robot `i` holds the band snapshot of `Ready` that sends it to the midpoint. -/
def PendH (q : Fin 2 → ℝ) (i : Fin 2) (l : LS) : Prop :=
  l.pos i = q i ∧ l.col i = cR ∧ ∃ τ cf, l.ph i = .looked τ cf ∧ cf (other i) = (q (other i), cR)

/-- Robot `i` moves to the midpoint showing `Come`. -/
def MovH (q : Fin 2 → ℝ) (i : Fin 2) (l : LS) : Prop :=
  l.col i = cC ∧ l.ph i = .moving (mid q) ∧ inSeg q i (l.pos i)

/-- Robot `i` holds a snapshot of `Come` away from the midpoint. -/
def CnM (q : Fin 2 → ℝ) (i : Fin 2) (l : LS) : Prop :=
  ∃ τ cf, l.ph i = .looked τ cf ∧ (cf (other i)).2 = cC ∧ (cf (other i)).1 ≠ mid q

/-- Robot `i` is at the midpoint showing `Come`, with a snapshot of `Ready` inside `I` or of
`Come` inside the other's half-interval (the other robot then shows `Come`). -/
def AtmH (q : Fin 2 → ℝ) (i : Fin 2) (l : LS) : Prop :=
  l.pos i = mid q ∧ l.col i = cC ∧ (l.ph i = .idle ∨ l.ph i = .moving (mid q) ∨
    ∃ τ cf, l.ph i = .looked τ cf ∧ (((cf (other i)).2 = cR ∧ inI q (cf (other i)).1) ∨
      ((cf (other i)).2 = cC ∧ inSeg q (other i) (cf (other i)).1 ∧ l.col (other i) = cC)))

/-- **HH**. -/
def HH (q : Fin 2 → ℝ) (l : LS) : Prop :=
  (∀ i, ¬ l.hal i) ∧ (∀ i, PendH q i l ∨ MovH q i l ∨ AtmH q i l) ∧ ¬ (CnM q 0 l ∧ CnM q 1 l)

theorem not_CnM_of_not_looked {q : Fin 2 → ℝ} {i : Fin 2} {l : LS}
    (h : ∀ τ cf, l.ph i ≠ .looked τ cf) : ¬ CnM q i l := by
  rintro ⟨τ, cf, h', -⟩; exact h τ cf h'

theorem CnM_congr {q : Fin 2 → ℝ} {i : Fin 2} {l l' : LS} (hph : l'.ph i = l.ph i) :
    CnM q i l' ↔ CnM q i l := by unfold CnM; rw [hph]

theorem CnM_pair {q : Fin 2 → ℝ} {l : LS} {j : Fin 2} :
    (CnM q 0 l ∧ CnM q 1 l) ↔ (CnM q j l ∧ CnM q (other j) l) := by
  rcases fin_two' j with rfl | rfl
  · rfl
  · simp only [other_one]; exact And.comm

theorem PendH_congr {q : Fin 2 → ℝ} {i : Fin 2} {l l' : LS} (h : PendH q i l)
    (hp : l'.pos i = l.pos i) (hc : l'.col i = l.col i) (hph : l'.ph i = l.ph i) : PendH q i l' := by
  obtain ⟨h1, h2, τ, cf, h3, h4⟩ := h
  exact ⟨hp.trans h1, hc.trans h2, τ, cf, hph.trans h3, h4⟩

theorem MovH_congr {q : Fin 2 → ℝ} {i : Fin 2} {l l' : LS} (h : MovH q i l)
    (hp : l'.pos i = l.pos i) (hc : l'.col i = l.col i) (hph : l'.ph i = l.ph i) : MovH q i l' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨hc.trans h1, hph.trans h2, by rw [hp]; exact h3⟩

theorem AtmH_congr {q : Fin 2 → ℝ} {i : Fin 2} {l l' : LS} (h : AtmH q i l)
    (hp : l'.pos i = l.pos i) (hc : l'.col i = l.col i) (hph : l'.ph i = l.ph i)
    (hco : l.col (other i) = cC → l'.col (other i) = cC) : AtmH q i l' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨hp.trans h1, hc.trans h2, ?_⟩
  rw [hph]
  rcases h3 with h3 | h3 | ⟨τ, cf, h3, hR | ⟨hC1, hC2, hC3⟩⟩
  · exact Or.inl h3
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr ⟨τ, cf, h3, Or.inl hR⟩)
  · exact Or.inr (Or.inr ⟨τ, cf, h3, Or.inr ⟨hC1, hC2, hco hC3⟩⟩)

theorem HH_col {q : Fin 2 → ℝ} {l : LS} {i : Fin 2}
    (h : PendH q i l ∨ MovH q i l ∨ AtmH q i l) : l.col i = cR ∨ l.col i = cC := by
  rcases h with h | h | h
  · exact Or.inl h.2.1
  · exact Or.inr h.1
  · exact Or.inr h.2.1

theorem HH_pos {q : Fin 2 → ℝ} (hq : QOk q) {l : LS} {i : Fin 2}
    (h : PendH q i l ∨ MovH q i l ∨ AtmH q i l) : inSeg q i (l.pos i) := by
  rcases h with h | h | h
  · rw [h.1]; exact q_seg i
  · exact h.2.2
  · rw [h.1]; exact mid_seg i


section HHSec

variable {u₀ e : P} (he : ‖e‖ = 1)
include he

theorem hh_step {q : Fin 2 → ℝ} (hq : QOk q) {l : LS} {adv : PlaneAdv 2} {ev : Ev 2 P}
    (hI : LInv l) (hH : HH q l) :
    HH q (lstep u₀ e l adv ev) ∨ (∃ B, X q B (lstep u₀ e l adv ev)) ∨
      (∃ a, Y q a (lstep u₀ e l adv ev)) := by
  obtain ⟨hh, hst, hcnm⟩ := hH
  rcases lstep_cases' he l adv ev with h | ⟨j, rfl, hn, hj, h⟩ | ⟨j, τ, cf, rfl, hn, hj, h⟩ |
    ⟨j, y, z, hn, hj, hz, h⟩ | ⟨j, y, rfl, hn, hj, h⟩ <;> rw [h]
  · exact Or.inl ⟨hh, hst, hcnm⟩
  all_goals have hoo : other (other j) = j := other_other j
  all_goals have hjo : j ≠ other j := (other_ne j).symm
  · -- a *Look*: only a robot at the midpoint is waiting
    have hA : AtmH q j l := by
      rcases hst j with ⟨-, -, τ, cf, h'⟩ | ⟨-, h', -⟩ | h'
      · rw [hj] at h'; cases h'.1
      · rw [hj] at h'; cases h'
      · exact h'
    obtain ⟨hm, hc, -⟩ := hA
    have hso := hst (other j)
    have hpo := HH_pos hq hso
    left
    refine ⟨hh, fun i => ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij
        refine Or.inr (Or.inr ⟨hm, hc, Or.inr (Or.inr ⟨adv.travel i, lcur l, by simp [lookS], ?_⟩)⟩)
        rcases hso with ho | ho | ho
        · exact Or.inl ⟨by simp [lcur, ho.2.1], by simp only [lcur]; exact seg_I hq hpo⟩
        · exact Or.inr ⟨by simp [lcur, ho.1], by simp only [lcur]; exact hpo, by simp [lookS, ho.1]⟩
        · exact Or.inr ⟨by simp [lcur, ho.2.1], by simp only [lcur]; exact hpo, by simp [lookS, ho.2.1]⟩
      · obtain rfl : i = other j := other_eq_iff.1 hij
        rcases hso with ho | ho | ho
        · exact Or.inl (PendH_congr ho rfl rfl (by simp [lookS, hjo.symm]))
        · exact Or.inr (Or.inl (MovH_congr ho rfl rfl (by simp [lookS, hjo.symm])))
        · exact Or.inr (Or.inr (AtmH_congr ho rfl rfl (by simp [lookS, hjo.symm]) (fun h => h)))
    · rw [CnM_pair (j := j)]
      rintro ⟨⟨τ', cf', h1, h2, h3⟩, hco⟩
      simp only [lookS, Function.update_self, LPh.looked.injEq] at h1
      obtain ⟨-, rfl⟩ := h1
      simp only [lcur] at h2 h3
      rcases hso with ho | ho | ho
      · rw [ho.2.1] at h2; exact absurd h2 (by decide)
      · rw [CnM_congr (l := l) (by simp [lookS, hjo.symm])] at hco
        exact not_CnM_of_not_looked (fun τ cf h' => by rw [ho.2.1] at h'; cases h') hco
      · exact h3 ho.1
  · -- a *Compute*
    have hcf := hI j τ cf hj
    have hso := hst (other j)
    have hpo := HH_pos hq hso
    rcases hst j with ⟨hp, hcR, τ', cf', h', hcfo⟩ | ⟨-, h', -⟩ | ⟨hm, hc, hA⟩
    · -- the band snapshot of `Ready`: to the midpoint
      rw [hj] at h'; simp only [LPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'
      have hR : (cf (other j)).2 = cR := by rw [hcfo]
      obtain ⟨hcol, ht, hnh⟩ := R_compute τ hR
      have hld : ld cf j = q 1 - q 0 := by
        simp only [ld, hcfo, hcf, hp]
        rcases fin_two' j with rfl | rfl
        · simp [abs_of_pos (by linarith [hq.1] : (0 : ℝ) < q 1 - q 0)]
        · simp only [other_one]; rw [abs_of_neg (by linarith [hq.1])]; ring
      have htm : (q j + q (other j)) / 2 = mid q := by
        rcases fin_two' j with rfl | rfl
        · rfl
        · simp only [other_one, mid]; ring
      have hcj1 : (cf j).1 = q j := by rw [hcf, hp]
      have ht' : stop1 (cf j).1 (ldest cf j) τ = mid q := by
        rw [ht, if_pos (by rw [hld]; exact hq), hcfo, hcj1]; exact htm
      left
      refine ⟨not_hal_compS hh hnh, fun i => ?_, ?_⟩
      · by_cases hij : i = j
        · subst hij
          exact Or.inr (Or.inl ⟨by simp [compS, hcol], by simp [compS, ht'],
            by simpa [compS, hp] using q_seg i⟩)
        · obtain rfl : i = other j := other_eq_iff.1 hij
          rcases hso with ho | ho | ho
          · exact Or.inl (PendH_congr ho rfl (by simp [compS, hjo.symm]) (by simp [compS, hjo.symm]))
          · exact Or.inr (Or.inl (MovH_congr ho rfl (by simp [compS, hjo.symm])
              (by simp [compS, hjo.symm])))
          · exact Or.inr (Or.inr (AtmH_congr ho rfl (by simp [compS, hjo.symm])
              (by simp [compS, hjo.symm]) (fun _ => by rw [hoo]; simp [compS, hcol])))
      · rw [CnM_pair (j := j)]
        rintro ⟨⟨τ', cf', h1, -⟩, -⟩; simp [compS] at h1
    · rw [hj] at h'; cases h'
    · rcases hA with hA | hA | ⟨τ', cf', h', hRs | ⟨hC, hseg, hco⟩⟩
      · rw [hj] at hA; cases hA
      · rw [hj] at hA; cases hA
      · -- a snapshot of `Ready` within 1: stay
        rw [hj] at h'; simp only [LPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'
        obtain ⟨hcol, ht, hnh⟩ := R_compute τ hRs.1
        have hcj : (cf j).1 = mid q := by rw [hcf, hm]
        have hd : ¬ (1 < ld cf j ∧ ld cf j ≤ 2) := by
          rintro ⟨h1, -⟩
          have := abs_mid hq hRs.2
          rw [ld, hcj] at h1
          linarith
        rw [if_neg hd, hcj] at ht
        left
        refine ⟨not_hal_compS hh hnh, fun i => ?_, ?_⟩
        · by_cases hij : i = j
          · subst hij
            exact Or.inr (Or.inr ⟨by simp [compS, hm], by simp [compS, hcol],
              Or.inr (Or.inl (by simp [compS, hcj, ht]))⟩)
          · obtain rfl : i = other j := other_eq_iff.1 hij
            rcases hso with ho | ho | ho
            · exact Or.inl (PendH_congr ho rfl (by simp [compS, hjo.symm]) (by simp [compS, hjo.symm]))
            · exact Or.inr (Or.inl (MovH_congr ho rfl (by simp [compS, hjo.symm])
                (by simp [compS, hjo.symm])))
            · exact Or.inr (Or.inr (AtmH_congr ho rfl (by simp [compS, hjo.symm])
                (by simp [compS, hjo.symm]) (fun _ => by rw [hoo]; simp [compS, hcol])))
        · rw [CnM_pair (j := j)]
          rintro ⟨⟨τ', cf', h1, -⟩, -⟩; simp [compS] at h1
      · rw [hj] at h'; simp only [LPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'
        have hcj : (cf j).1 = mid q := by rw [hcf, hm]
        by_cases h0 : (cf (other j)).1 = mid q
        · -- terminates at the midpoint
          obtain ⟨hcol, ht, hhalt⟩ := C_compute_zero τ hC (by rw [h0, hcj])
          rw [hcj] at ht
          right; right
          refine ⟨j, by simp [compS, hhalt], by simp [compS, hcol], by simp [compS, hcj, ht, hm],
            by simpa [compS, hm] using mid_I hq, by simpa [compS, hjo.symm] using hh (other j),
            by simpa [compS] using seg_I hq hpo, ?_⟩
          rcases hso with ⟨-, -, τ'', cf'', ho, ho'⟩ | ⟨-, ho, -⟩ | ⟨hmo, -, ho⟩
          · refine Or.inr (Or.inr ⟨τ'', cf'', by simp [compS, hjo.symm, ho], Or.inr ⟨?_, ?_, ?_⟩⟩)
            · rw [hoo] at ho'; simp [ho', cR, cS]
            · rw [hoo] at ho'; rw [ho']; exact q_I hq j
            · rw [hoo] at ho'; intro hc'; simp [ho', cR, cC] at hc'
          · exact Or.inr (Or.inl ⟨mid q, by simp [compS, hjo.symm, ho], mid_I hq⟩)
          · rcases ho with ho | ho | ⟨τ'', cf'', ho, hR' | ⟨hC', hs', -⟩⟩
            · exact Or.inl (by simp [compS, hjo.symm, ho])
            · exact Or.inr (Or.inl ⟨mid q, by simp [compS, hjo.symm, ho], mid_I hq⟩)
            · refine Or.inr (Or.inr ⟨τ'', cf'', by simp [compS, hjo.symm, ho], Or.inr ⟨?_, ?_, ?_⟩⟩)
              · rw [hoo] at hR'; rw [hR'.1]; decide
              · rw [hoo] at hR'; exact hR'.2
              · rw [hoo] at hR'; intro hc'; rw [hR'.1] at hc'; exact absurd hc' (by decide)
            · refine Or.inr (Or.inr ⟨τ'', cf'', by simp [compS, hjo.symm, ho], Or.inr ⟨?_, ?_, ?_⟩⟩)
              · rw [hoo] at hC'; rw [hC']; decide
              · rw [hoo] at hs'; exact seg_I hq hs'
              · intro _ _; simp only [compS]; rw [hmo, hm]
        · -- chases the other robot, which is on its way: X
          have hC2 : (cf (other j)).1 ≠ (cf j).1 := by rw [hcj]; exact h0
          obtain ⟨hcol, hdest, hnh⟩ := C_compute_pos τ hC hC2
          have hex : stop1 (cf j).1 (ldest cf j) τ = (cf (other j)).1 := by
            rw [hdest]; apply stop1_exact
            rw [hcj]; exact seg_close hq hseg (mid_seg _)
          right; left
          refine ⟨other j, not_hal_compS hh hnh, ⟨by simp [compS, hjo.symm, hco], ?_⟩,
            ⟨by rw [hoo]; simp [compS, hcol], by rw [hoo]; simpa [compS, hm] using mid_I hq,
              Or.inr (Or.inl ⟨(cf (other j)).1, by rw [hoo]; simp [compS, hex], seg_I hq hseg⟩)⟩, ?_⟩
          · rcases hso with ⟨-, hcR', -⟩ | ho | ⟨hmo, -, ho⟩
            · rw [hcR'] at hco; exact absurd hco (by decide)
            · exact Or.inl ⟨by simp [compS, hjo.symm, ho.2.1], by simpa [compS] using ho.2.2⟩
            · refine Or.inr ⟨by simpa [compS] using hmo, ?_⟩
              rcases ho with ho | ho | ⟨τ'', cf'', ho, hR' | ⟨hC', hs', -⟩⟩
              · exact Or.inl (by simp [compS, hjo.symm, ho])
              · exact Or.inr (Or.inl (by simp [compS, hjo.symm, ho]))
              · exact Or.inr (Or.inr ⟨τ'', cf'', by simp [compS, hjo.symm, ho], Or.inl hR'⟩)
              · refine Or.inr (Or.inr ⟨τ'', cf'', by simp [compS, hjo.symm, ho], Or.inr ⟨hC', ?_⟩⟩)
                by_contra hne
                apply hcnm
                rw [CnM_pair (j := j)]
                exact ⟨⟨τ, cf, hj, hC, h0⟩, ⟨τ'', cf'', ho, hC', hne⟩⟩
          · rintro - τ'' cf'' h''; rw [hoo] at h''; simp [compS] at h''
  · -- a progress
    left
    have hso := hst (other j)
    refine ⟨hh, fun i => ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij
        rcases hst i with ⟨-, -, τ, cf, h'⟩ | ho | ⟨hm, hc, hA⟩
        · rw [hj] at h'; cases h'.1
        · have hy : y = mid q := by rw [ho.2.1] at hj; simp only [LPh.moving.injEq] at hj; exact hj.symm
          subst hy
          exact Or.inr (Or.inl ⟨ho.1, by simp [progS, ho.2.1], by
            simpa [progS] using uIcc_seg ho.2.2 (mid_seg i) hz⟩)
        · have hy : y = mid q := by
            rcases hA with h' | h' | ⟨τ, cf, h', -⟩ <;> rw [hj] at h'
            · cases h'
            · simp only [LPh.moving.injEq] at h'; exact h'
            · cases h'
          subst hy
          rw [hm] at hz
          have : progS l i z = l := by rw [uIcc_self_eq hz]; simp only [progS, ← hm, update_same_eq]
          rw [this]; exact Or.inr (Or.inr ⟨hm, hc, hA⟩)
      · obtain rfl : i = other j := other_eq_iff.1 hij
        rcases hso with ho | ho | ho
        · exact Or.inl (PendH_congr ho (by simp [progS, hjo.symm]) rfl rfl)
        · exact Or.inr (Or.inl (MovH_congr ho (by simp [progS, hjo.symm]) rfl rfl))
        · exact Or.inr (Or.inr (AtmH_congr ho (by simp [progS, hjo.symm]) rfl rfl (fun h => h)))
    · rw [CnM_pair (j := j)]
      rintro ⟨⟨τ', cf', h1, -⟩, -⟩; simp only [progS] at h1; rw [hj] at h1; cases h1
  · -- an arrival
    left
    have hso := hst (other j)
    refine ⟨hh, fun i => ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij
        have hy : y = mid q := by
          rcases hst i with ⟨-, -, τ, cf, h'⟩ | ⟨-, h', -⟩ | ⟨-, -, h' | h' | ⟨τ, cf, h', -⟩⟩ <;>
            rw [hj] at h'
          · cases h'.1
          · simp only [LPh.moving.injEq] at h'; exact h'
          · cases h'
          · simp only [LPh.moving.injEq] at h'; exact h'
          · cases h'
        have hc : l.col i = cC := by
          rcases hst i with ⟨-, -, τ, cf, h'⟩ | ho | ho
          · rw [hj] at h'; cases h'.1
          · exact ho.1
          · exact ho.2.1
        exact Or.inr (Or.inr ⟨by simp [arrS, hy], by simpa [arrS] using hc, Or.inl (by simp [arrS])⟩)
      · obtain rfl : i = other j := other_eq_iff.1 hij
        rcases hso with ho | ho | ho
        · exact Or.inl (PendH_congr ho (by simp [arrS, hjo.symm]) rfl (by simp [arrS, hjo.symm]))
        · exact Or.inr (Or.inl (MovH_congr ho (by simp [arrS, hjo.symm]) rfl (by simp [arrS, hjo.symm])))
        · exact Or.inr (Or.inr (AtmH_congr ho (by simp [arrS, hjo.symm]) rfl
            (by simp [arrS, hjo.symm]) (fun h => h)))
    · rw [CnM_pair (j := j)]
      rintro ⟨⟨τ', cf', h1, -⟩, -⟩; simp [arrS] at h1

end HHSec


/-! ## From Band to the *Come* phase -/

/-- **The first `Come`**: a robot of Band computes on its snapshot of `Ready`: it goes to the
midpoint of the current positions, and the other robot is pending to the midpoint too (HH) or
waits showing `Ready` (X). -/
theorem band_exit {l : LS} {j : Fin 2} {τ : ℝ} {cf : LCF} (hI : LInv l) (hB : Band l)
    (hj : l.ph j = .looked τ cf) (hR : (cf (other j)).2 = cR) :
    QOk l.pos ∧ (HH l.pos (compS l j τ cf) ∨ X l.pos j (compS l j τ cf)) := by
  obtain ⟨hh, hc, hD1, hD2, hF1, hF2, hph, hnn, hcr⟩ := hB
  have hjo : j ≠ other j := (other_ne j).symm
  have hoo : other (other j) = j := other_other j
  have hcf := hI j τ cf hj
  have hRs : (cf (other j)).1 = l.pos (other j) ∧ l.col (other j) = cR ∧ ∀ k, ¬ Nz l k := by
    rcases hph j with h' | ⟨y, h', -⟩ | ⟨τ', cf', h', ⟨hS, -⟩ | ⟨-, h2, h3, h4⟩⟩ <;> rw [hj] at h'
    · cases h'
    · cases h'
    · simp only [LPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; rw [hR] at hS
      exact absurd hS (by decide)
    · simp only [LPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact ⟨h2, h3, h4⟩
  obtain ⟨hpo, hco, hnz⟩ := hRs
  have hq : QOk l.pos := ⟨hD1, hD2⟩
  obtain ⟨hcol, ht, hnh⟩ := R_compute τ hR
  have hcj : (cf j).1 = l.pos j := by rw [hcf]
  have hld : ld cf j = Dst l := by
    rw [ld, hpo, hcj, Dst_eq l j]
    rcases fin_two' j with rfl | rfl
    · simp only [ori, ite_true, other_zero]; rw [abs_of_pos (by unfold Dst at hD1; linarith)]; ring
    · simp only [ori, show (1 : Fin 2) ≠ 0 by decide, ite_false, other_one, one_mul]
      rw [abs_of_neg (by unfold Dst at hD1; linarith)]; ring
  have ht' : stop1 (cf j).1 (ldest cf j) τ = mid l.pos := by
    rw [ht, if_pos (by rw [hld]; exact ⟨hD1, hD2⟩), hpo, hcj]
    rcases fin_two' j with rfl | rfl
    · rfl
    · simp only [other_one, mid]; ring
  have hmovj : MovH l.pos j (compS l j τ cf) :=
    ⟨by simp [compS, hcol], by simp [compS, ht'], by simpa [compS] using q_seg j⟩
  have hno : ¬ Nz l (other j) := hnz _
  refine ⟨hq, ?_⟩
  rcases hph (other j) with h' | ⟨y, h', hy⟩ | ⟨τ', cf', h', ⟨hS, hd⟩ | ⟨hR', h2, h3, -⟩⟩
  · right
    exact ⟨not_hal_compS hh hnh, ⟨hmovj.1, Or.inl ⟨hmovj.2.1, hmovj.2.2⟩⟩,
      ⟨by simp [compS, hjo.symm, hco], by simpa [compS] using q_I hq (other j),
        Or.inl (by simp [compS, hjo.symm, h'])⟩, fun ⟨τ', cf', h'', _⟩ => by simp [compS] at h''⟩
  · right
    have hyo : y = l.pos (other j) := by
      by_contra hne; exact hno (Or.inl ⟨y, h', hne⟩)
    exact ⟨not_hal_compS hh hnh, ⟨hmovj.1, Or.inl ⟨hmovj.2.1, hmovj.2.2⟩⟩,
      ⟨by simp [compS, hjo.symm, hco], by simpa [compS] using q_I hq (other j),
        Or.inr (Or.inl ⟨y, by simp [compS, hjo.symm, h'], by rw [hyo]; exact q_I hq (other j)⟩)⟩,
      fun ⟨τ', cf', h'', _⟩ => by simp [compS] at h''⟩
  · right
    have hb : 1 < sds cf' (other j) ∧ sds cf' (other j) ≤ 2 := by
      by_contra hne; exact hno (Or.inr ⟨τ', cf', h', hS, hne⟩)
    exact ⟨not_hal_compS hh hnh, ⟨hmovj.1, Or.inl ⟨hmovj.2.1, hmovj.2.2⟩⟩,
      ⟨by simp [compS, hjo.symm, hco], by simpa [compS] using q_I hq (other j),
        Or.inr (Or.inr ⟨τ', cf', by simp [compS, hjo.symm, h'], Or.inl ⟨hS, hb⟩⟩)⟩,
      fun ⟨τ', cf', h'', _⟩ => by simp [compS] at h''⟩
  · left
    refine ⟨not_hal_compS hh hnh, fun i => ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij; exact Or.inr (Or.inl hmovj)
      · obtain rfl : i = other j := other_eq_iff.1 hij
        refine Or.inl ⟨by simp [compS], by simp [compS, hjo.symm, hco], τ', cf',
          by simp [compS, hjo.symm, h'], ?_⟩
        rw [hoo] at hR' h2 ⊢
        rw [Prod.ext_iff]
        exact ⟨h2, hR'⟩
    · rw [CnM_pair (j := j)]
      rintro ⟨⟨τ'', cf'', h1, -⟩, -⟩; simp [compS] at h1


end MobilityMatters.Survey.Gathering.FcomAlg5
