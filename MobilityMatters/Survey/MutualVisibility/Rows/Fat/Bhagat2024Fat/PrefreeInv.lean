module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrStepExpND
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Final

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): `free` implies no dodger (PrefreeInv, #3721)

The pivot of a side turns `prefree` when it sees free space, Looks once more and only then turns
`free` (deviation (xii) of `Program`).  This file proves, as an invariant of the arranged window, that
a `free` pivot excludes every dodging robot and every held `move1` output (`FreeInv`), from the sight
of the second *Look* (`sight_obl`), and derives `ExpNoFree`, `ExpNoDodge` at `t + 1` (`window`) from
the aligner clause `AlignLow` and the band clause `BandOut`, both discharged in `PrefreeWindow`.
The second pivot *Look* is our addition to [Bhagat2024Fat] §3.4 (p. 90 claims the property, that no
robot moves when an expansion starts, without a mechanism).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.4–3.5 (auxiliary; `free` implies no dodger, the free side has room) | `freeInv_step`, `freeInv_window` | PROVED |
| [Bhagat2024Fat] §3.4–3.5 (auxiliary; sight of a dodger at the second pivot *Look*) | `sight_obl` | PROVED |
| [Bhagat2024Fat] §3.4–3.5 (auxiliary; `ExpNoFree`, `ExpNoDodge` at `t + 1` from `AlignLow`, `BandOut`) | `window` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeInv

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrStepExpND

section

/-- Robot `l` dodges at `t`, or holds a snapshot whose rule outputs `move1`. -/
def Dodger {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (l : Fin k) : Prop :=
  colAt r t l ∈ mvFam ∨ ∃ (a : PlaneAdv k) (cf : Fin k → P × Col), (r.state t).phase l = .looked a cf ∧
    (colAt r t l = cOff ∨ colAt r t l = cMid) ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cMv1

/-- Pivot `p` is `free`, or `prefree` holding a snapshot whose rule outputs `free`. -/
def Trig {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (p : Fin k) : Prop :=
  colAt r t p = cFree ∨ (colAt r t p = cPrefree ∧ ∃ (a : PlaneAdv k) (cf : Fin k → P × Col),
    (r.state t).phase p = .looked a cf ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).1 = cFree)

/-- **The geometric obligation at the second *Look*** of a `prefree` pivot `p` at `t`, when its rule
gives `free`: no robot dodges or holds a `move1` output. -/
def SightObl {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t : ℕ) : Prop :=
  ∀ p, (p = x ∨ p = y) → r.ev t = .look p → (r.state t).phase p = .idle → colAt r t p = cPrefree →
    ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → TwoPiv (flipO σ (viewAt r t p)) →
    lowS (flipO σ (viewAt r t p)) ≠ ∅ → FreeOk (flipX σ (r.posAt t p)) (flipO σ (viewAt r t p)) →
    ∀ l, ¬ Dodger r t l

/-- The three clauses, for the pivots `x`, `y`. -/
def FreeInv {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ t : ℕ) : Prop :=
  ∀ p, (p = x ∨ p = y) → Trig r t p →
    (∀ l, ¬ Dodger r t l) ∧ (colAt r t x ∉ expFam ∧ colAt r t y ∉ expFam) ∧
    ∀ v, colAt r t v = cVertex →
      0 < (r.posAt t v 0 - cxAt r x y t) * (r.posAt t p 0 - cxAt r x y t) →
      r.posAt t v 1 + 4 ≤ lpY r x t₀ + radAt r x y t

theorem pr_out (p : P) (O : Finset (P × Col)) (h : (bRule p cPrefree O).1 = cFree) :
    TwoPiv O ∧ lowS O ≠ ∅ ∧ FreeOk p O := by
  simp (config := {decide := true}) only [bRule, ite_true, ite_false] at h
  unfold prefreeRule at h
  split_ifs at h with h1
  · exact h1
  · dsimp only at h; exact absurd h (by decide)

/-- Only `free` and `prefree` output `free`. -/
theorem fr_src (p : P) (c : Col) (O : Finset (P × Col)) (h : (bRule p c O).1 = cFree) :
    c = cFree ∨ c = cPrefree := by
  by_contra hc
  fin_cases c <;> simp (config := {decide := true}) only [bRule, ite_true, ite_false] at h hc
  all_goals first
    | exact absurd h (by decide)
    | (unfold offRule at h; split_ifs at h <;> (try unfold selectRule at h) <;>
        (try unfold interRule at h) <;> (try unfold markCol at h) <;>
        (try split_ifs at h) <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold candRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold hmoveRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold pivotRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expandedRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold vertexRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold mvRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))

/-- `vertex` comes from `vertex`, `emove` or `move4`. -/
theorem vt_src (p : P) (c : Col) (O : Finset (P × Col)) (h : (bRule p c O).1 = cVertex) :
    c = cVertex ∨ c = cEmove ∨ c = cMv4 := by
  by_contra hc
  by_cases hm : c = cMv1 ∨ c = cMv2 ∨ c = cMv3
  · rcases hm with rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [bRule, mvRule, ite_true, ite_false] at h <;>
      (split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
  fin_cases c <;> simp (config := {decide := true}) only [bRule, ite_true, ite_false] at h hc hm
  all_goals first
    | exact absurd h (by decide)
    | exact absurd trivial hm
    | exact absurd trivial hc
    | (unfold offRule at h; split_ifs at h <;> (try unfold selectRule at h) <;>
        (try unfold interRule at h) <;> (try unfold markCol at h) <;>
        (try split_ifs at h) <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold candRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold hmoveRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold pivotRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold prefreeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold freeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expandedRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold mvRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))

/-- A two-pivot view shows both `x` and `y`. -/
theorem two_both {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (m : ℕ)
    (p x y : Fin k) (σ : ℝ) (hE : ∀ l, colAt r m l ∈ pivFam → l = x ∨ l = y)
    (hT : TwoPiv (flipO σ (viewAt r m p))) :
    (flipX σ (r.posAt m x), colAt r m x) ∈ pivs (flipO σ (viewAt r m p)) ∧
      (flipX σ (r.posAt m y), colAt r m y) ∈ pivs (flipO σ (viewAt r m p)) := by
  have hsub : pivs (flipO σ (viewAt r m p)) ⊆
      {(flipX σ (r.posAt m x), colAt r m x), (flipX σ (r.posAt m y), colAt r m y)} := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
    obtain ⟨j, rfl⟩ := nd_view_mem r m p σ z hz1
    rcases hE j hz2 with h | h <;> rw [h] <;> simp
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hT.1]; exact Finset.card_le_two)
  rw [heq]; simp

/-- **A fresh `move1` output needs both pivots `pivot`.** -/
theorem fresh_mv1 {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (x y : Fin k) (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y) (l : Fin k)
    (hc : colAt r t l = cOff ∨ colAt r t l = cMid) (σ : ℝ)
    (h : (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 = cMv1) :
    colAt r t x = cPivot ∧ colAt r t y = cPivot := by
  have h' : (bRule (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ (viewAt r t l))).1 = cMv1 := h
  rcases nd_om_out (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ (viewAt r t l)) hc with
    h1 | ⟨-, hb⟩ | ⟨h1 | h1, -⟩
  · exact absurd (by rw [h']; decide) h1
  · obtain ⟨⟨z1, hz1, hs1, hc1⟩, ⟨z2, hz2, hs2, hc2⟩⟩ := hb
    obtain ⟨j1, rfl⟩ := nd_view_mem r t l σ z1 (Finset.mem_filter.1 hz1).1
    obtain ⟨j2, rfl⟩ := nd_view_mem r t l σ z2 (Finset.mem_filter.1 hz2).1
    have hc1' : colAt r t j1 = cPivot := hc1
    have hc2' : colAt r t j2 = cPivot := hc2
    have hne : j1 ≠ j2 := by rintro rfl; linarith
    have p1 : colAt r t j1 ∈ pivFam := by rw [hc1']; decide
    have p2 : colAt r t j2 ∈ pivFam := by rw [hc2']; decide
    rcases hE j1 p1 with h1 | h1 <;> rcases hE j2 p2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [← h1, ← h2]; exact ⟨hc1', hc2'⟩
    · rw [← h1, ← h2]; exact ⟨hc2', hc1'⟩
    · exact absurd (h1.trans h2.symm) hne
  · rw [h'] at h1; exact absurd h1 (by decide)
  · rw [h'] at h1; exact absurd h1 (by decide)

/-- **A dodger at `t + 1`** was one at `t`, or it makes its selecting *Look* at `t` with both pivots
`pivot`. -/
theorem dodger_back {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (x y : Fin k)
    (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y) (l : Fin k) (h : Dodger r (t + 1) l) :
    Dodger r t l ∨ (r.ev t = .look l ∧ colAt r t x = cPivot ∧ colAt r t y = cPivot) := by
  rcases h with hm | ⟨a', cf, hph, hc, σ, hσ, hm⟩
  · left
    by_cases hcc : colAt r (t + 1) l = colAt r t l
    · exact Or.inl (hcc ▸ hm)
    · obtain ⟨hcomp, a', cf, hph⟩ := EntryLook.el_col (r.state t) (r.adv t) (r.ev t) l hcc
      obtain ⟨-, σ, hσ, hout, -⟩ := Bridge.compute_gRule inst r d hadm t l a' cf hcomp hph
      have hcl : (cf l).2 = colAt r t l := congrArg Prod.snd (si_looked r t l a' cf hph).2
      have hout' : colAt r (t + 1) l =
          (bRule (flipX σ (cf l).1) (cf l).2 (flipO σ (gviewF cf l))).1 := hout
      rw [hout'] at hm
      rcases nd_mv_src _ _ _ hm with h | ⟨h, h1⟩ <;> rw [hcl] at h
      · exact Or.inl h
      · exact Or.inr ⟨a', cf, hph, h, σ, hσ, h1⟩
  · rcases EntryLook.el_step (r.state t) (r.adv t) (r.ev t) l a' cf hph with
      ⟨hph0, hcol⟩ | ⟨hev, -, -, hcf, hconf⟩
    · have hcc : colAt r (t + 1) l = colAt r t l := hcol
      exact Or.inl (Or.inr ⟨a', cf, hph0, hcc ▸ hc, σ, hσ, hm⟩)
    · have hcc : colAt r (t + 1) l = colAt r t l := congrArg (fun c => (c l).1.2) hconf
      subst hcf
      exact Or.inr ⟨hev, fresh_mv1 r t x y hE l (hcc ▸ hc) σ hm⟩

/-- **A trigger at `t + 1`** was one at `t`, or it is the second *Look* at `t`. -/
theorem trig_back {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (p : Fin k)
    (h : Trig r (t + 1) p) :
    Trig r t p ∨ (r.ev t = .look p ∧ (r.state t).phase p = .idle ∧ colAt r t p = cPrefree ∧
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ TwoPiv (flipO σ (viewAt r t p)) ∧
        lowS (flipO σ (viewAt r t p)) ≠ ∅ ∧
        FreeOk (flipX σ (r.posAt t p)) (flipO σ (viewAt r t p))) := by
  rcases h with hm | ⟨hc, a', cf, hph, σ, hσ, hm⟩
  · left
    by_cases hcc : colAt r (t + 1) p = colAt r t p
    · exact Or.inl (hcc ▸ hm)
    · obtain ⟨hcomp, a', cf, hph⟩ := EntryLook.el_col (r.state t) (r.adv t) (r.ev t) p hcc
      obtain ⟨-, σ, hσ, hout, -⟩ := Bridge.compute_gRule inst r d hadm t p a' cf hcomp hph
      have hcl : (cf p).2 = colAt r t p := congrArg Prod.snd (si_looked r t p a' cf hph).2
      have hout' : colAt r (t + 1) p = (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).1 := hout
      have hfr := hout'.symm.trans hm
      rcases fr_src _ _ _ hfr with h | h <;> rw [hcl] at h
      · exact Or.inl h
      · exact Or.inr ⟨h, a', cf, hph, σ, hσ, hfr⟩
  · rcases EntryLook.el_step (r.state t) (r.adv t) (r.ev t) p a' cf hph with
      ⟨hph0, hcol⟩ | ⟨hev, hid, -, hcf, hconf⟩
    · have hcc : colAt r (t + 1) p = colAt r t p := hcol
      exact Or.inl (Or.inr ⟨hcc ▸ hc, a', cf, hph0, σ, hσ, hm⟩)
    · have hcc : colAt r (t + 1) p = colAt r t p := congrArg (fun c => (c p).1.2) hconf
      have hcp : colAt r t p = cPrefree := hcc ▸ hc
      subst hcf
      refine Or.inr ⟨hev, hid, hcp, σ, hσ, ?_⟩
      have h' : (bRule (flipX σ (r.posAt t p)) (colAt r t p) (flipO σ (viewAt r t p))).1 = cFree :=
        hm
      rw [hcp] at h'
      exact pr_out _ _ h'

/-- A pivot of the trigger shows `free` or `prefree`. -/
theorem trig_col {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {t : ℕ}
    {p : Fin k} (h : Trig r t p) : colAt r t p = cFree ∨ colAt r t p = cPrefree :=
  h.elim Or.inl (fun h => Or.inr h.1)

/-- A vertex at `t + 1` was a `vertex` at `t`, at the same point, when nobody dodges or
`emove`s at `t`. -/
theorem vert_back {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ)
    (hD : ∀ l, ¬ Dodger r t l) (hEm : ∀ l, colAt r t l ≠ cEmove) (v : Fin k)
    (hv : colAt r (t + 1) v = cVertex) :
    colAt r t v = cVertex ∧ r.posAt (t + 1) v = r.posAt t v := by
  have h : colAt r t v = cVertex := by
    rcases nd_col_out inst r d hadm t v with h | ⟨P', O', h⟩
    · rw [← h]; exact hv
    · rcases vt_src _ _ _ (h.symm.trans hv) with h1 | h1 | h1
      · exact h1
      · exact absurd h1 (hEm v)
      · exact absurd (Or.inl (by rw [h1]; decide)) (hD v)
  exact ⟨h, nd_still inst r d hadm t v (by rw [h]; decide)⟩

/-- **Sight along a chord**: two robots on the upper part of a circle see each other when every other
robot is on the circle or more than `2` below its centre. -/
theorem chord_sees {n : ℕ} (c : Fin n → P) (O : P) (R : ℝ)
    (hfat : ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) (i j : Fin n) (hij : i ≠ j) (hR : 1 < R)
    (hi : dist (c i) O = R ∧ O 1 ≤ c i 1) (hj : dist (c j) O = R ∧ O 1 ≤ c j 1)
    (ho : ∀ l, l ≠ i → l ≠ j → dist (c l) O = R ∨ c l 1 + 2 < O 1) : SeesFatBoundary c i j := by
  have hR0 : 0 < R := by linarith
  have hR' : ∀ m, dist (c m) O = R → ‖c m - O‖ = R := fun m h => by rw [← dist_eq_norm]; exact h
  have hd : ∀ m m', m ≠ m' → 2 ≤ ‖(c m - O) - (c m' - O)‖ := fun m m' h => by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]; exact hfat m m' h
  have hsph : ∀ m, dist (c m) O = R → c m + R⁻¹ • (O - c m) ∈ Metric.sphere (c m) 1 := fun m h => by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hR0.le), ← dist_eq_norm, dist_comm O (c m), h,
      inv_mul_cancel₀ hR0.ne']
  refine ⟨_, hsph i hi.1, _, hsph j hj.1, ?_⟩
  intro l hli hlj
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, hxl⟩
  rw [segment_eq_image] at hx
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hx
  rw [Metric.mem_closedBall] at hxl
  rcases ho l hli hlj with hl | hl
  · rw [dist_eq_norm] at hxl
    have key := Final.inner_chord_clear (c i - O) (c j - O) (c l - O) R θ hR (hR' i hi.1)
      (hR' j hj.1) (hR' l hl) hθ0 hθ1 (hd i l (Ne.symm hli)) (hd j l (Ne.symm hlj))
    have hid : (1 - θ) • (c i + R⁻¹ • (O - c i)) + θ • (c j + R⁻¹ • (O - c j)) - c l =
        (1 - R⁻¹) • ((1 - θ) • (c i - O) + θ • (c j - O)) - (c l - O) := by module
    rw [hid] at hxl
    linarith
  · have h1 := (pc_vertical hxl).1
    have h2 : ((1 - θ) • (c i + R⁻¹ • (O - c i)) + θ • (c j + R⁻¹ • (O - c j)) : P) 1 =
        O 1 + (1 - R⁻¹) * ((1 - θ) * (c i 1 - O 1) + θ * (c j 1 - O 1)) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    have h3 : 0 ≤ 1 - R⁻¹ := by
      have := inv_le_one_of_one_le₀ hR.le; linarith
    have h4 : 0 ≤ (1 - R⁻¹) * ((1 - θ) * (c i 1 - O 1) + θ * (c j 1 - O 1)) :=
      mul_nonneg h3 (add_nonneg (mul_nonneg (by linarith) (by linarith [hi.2]))
        (mul_nonneg hθ0 (by linarith [hj.2])))
    dsimp only at h1
    rw [h2] at h1
    linarith

/-- **A pivot sees every `vertex` robot** when nobody dodges and no pivot expands. -/
theorem vert_sight {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ t : ℕ} (hA : ArrInvW r x y t₀ t) (hW : Win r x y t₀ t) (hinv : Inv r t)
    (hD : ∀ l, ¬ Dodger r t l) (hX : colAt r t x ∉ expFam ∧ colAt r t y ∉ expFam) (p : Fin k)
    (hp : p = x ∨ p = y) (v : Fin k) (hv : colAt r t v = cVertex) :
    SeesFatBoundary (r.posAt t) p v := by
  obtain ⟨-, ⟨hpx, hpy, hyx, hyy, -, hgap, -, -⟩, ⟨hrf, -, -, hS⟩, ⟨hd1, hd2, -⟩, -⟩ := hA.2
  obtain ⟨hEE, -, -, -, -, -, -, -, -, -, -, -, -, hVH⟩ := hW
  have hw : ∀ c : Col, c ∈ pivFam → c ∉ expFam → c = cPivot ∨ c = cPrefree ∨ c = cFree := by decide
  have hon := hS (hw _ hpx hX.1) (hw _ hpy hX.2)
  have hO : (!₂[cxAt r x y t, lpY r x t₀] : P) 0 = cxAt r x y t ∧
      (!₂[cxAt r x y t, lpY r x t₀] : P) 1 = lpY r x t₀ := ⟨rfl, rfl⟩
  have hr : 7 ≤ radAt r x y t := by unfold radAt; linarith
  have hpiv : ∀ q, q = x ∨ q = y →
      dist (r.posAt t q) !₂[cxAt r x y t, lpY r x t₀] = radAt r x y t ∧ r.posAt t q 1 = lpY r x t₀ := by
    intro q hq
    have h1 : r.posAt t q 1 = lpY r x t₀ := by rcases hq with rfl | rfl <;> assumption
    refine ⟨?_, h1⟩
    have hsq := pc_dist_sq (r.posAt t q) !₂[cxAt r x y t, lpY r x t₀]
    rw [hO.1, hO.2, h1] at hsq
    have h2 : (r.posAt t q 0 - cxAt r x y t) ^ 2 = radAt r x y t ^ 2 := by
      unfold cxAt radAt
      rw [div_pow, sq_abs]
      rcases hq with rfl | rfl <;> ring
    rw [h2] at hsq
    have h3 : (0 : ℝ) ≤ dist (r.posAt t q) !₂[cxAt r x y t, lpY r x t₀] := dist_nonneg
    nlinarith
  have hvp : p ≠ v := by
    rintro rfl
    have : colAt r t p ∈ pivFam := by rcases hp with rfl | rfl <;> assumption
    rw [hv] at this; exact absurd this (by decide)
  have hhi : ∀ u, colAt r t u = cVertex → lpY r x t₀ + 3 ≤ r.posAt t u 1 := fun u hu =>
    (hVH.1 u (by rw [hu]; decide)).1
  refine chord_sees (r.posAt t) !₂[cxAt r x y t, lpY r x t₀] (radAt r x y t) (sep_of_inv r t hinv)
    p v hvp (by linarith) ⟨(hpiv p hp).1, by rw [hO.2, (hpiv p hp).2]⟩
    ⟨hon v hv, by rw [hO.2]; linarith [hhi v hv]⟩ ?_
  intro l _ _
  rw [hO.2]
  by_cases hl : l = x ∨ l = y
  · exact Or.inl (hpiv l hl).1
  · push Not at hl
    have hcls : ∀ c : Col, c ∈ restFam → c ∉ mvFam → c ≠ cEmove →
        (c = cOff ∨ c = cMid) ∨ (c = cAlign1 ∨ c = cAlign2 ∨ c = cAlign1o) ∨ c = cVertex := by
      decide
    rcases hcls _ (hrf l hl.1 hl.2) (fun h => hD l (Or.inl h))
      (fun h => (hEE l h).elim hX.1 hX.2) with h | h | h
    · right; rcases hd1 l h with h' | ⟨h', -⟩ <;> linarith
    · right; linarith [(hd2 l h).1]
    · exact Or.inl (hon l h)

/-- **The step** of `FreeInv`, from the geometric obligation at `t`. -/
theorem freeInv_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (ht : t₀ ≤ t) (hA : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hW : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hEnt : Entrants r {x, y} (t + 1))
    (hinv : Inv r t) (hS : SightObl r x y t) (hF : FreeInv r x y t₀ t) : FreeInv r x y t₀ (t + 1) := by
  have hE : ∀ s ≤ t + 1, ∀ l, colAt r s l ∈ pivFam → l = x ∨ l = y := by
    intro s hs l hl
    by_contra hn
    exact hEnt s hs l (by simpa using hn) (Finset.mem_union_right _ hl)
  obtain ⟨-, ⟨hpx, hpy, hyx, hyy, -, hgap, -, -⟩, -⟩ := (hA t ht le_rfl).2
  obtain ⟨hEE, -, -, -, -, -, -, -, -, -, -, -, -, hVH⟩ := hW t ht le_rfl
  intro p hp hT
  have hppv : colAt r t p ∈ pivFam := by rcases hp with rfl | rfl <;> assumption
  -- at `t`: no dodger, no expansion, and the side of `p` is low
  have key : (∀ l, ¬ Dodger r t l) ∧ (colAt r t x ∉ expFam ∧ colAt r t y ∉ expFam) ∧
      (∀ v, colAt r t v = cVertex →
        0 < (r.posAt t v 0 - cxAt r x y t) * (r.posAt t p 0 - cxAt r x y t) →
        r.posAt t v 1 + 4 ≤ lpY r x t₀ + radAt r x y t) ∧
      (colAt r t p = cFree ∨ colAt r t p = cPrefree) := by
    rcases trig_back inst r d hadm t p hT with h | ⟨hev, hid, hcp, σ, hσ, hTw, hlow, hok⟩
    · obtain ⟨h1, h2, h3⟩ := hF p hp h
      exact ⟨h1, h2, h3, trig_col h⟩
    · have hnd := hS p hp hev hid hcp σ hσ hTw hlow hok
      obtain ⟨-, hfs, -, -, hnx⟩ := hok
      obtain ⟨hbx, hby⟩ := two_both r t p x y σ (hE t (by omega)) hTw
      have hne : ∀ c : Col, c ≠ cExpansion ∧ c ≠ cPemove ∧ c ≠ cExpanded → c ∉ expFam := by decide
      have hX : colAt r t x ∉ expFam ∧ colAt r t y ∉ expFam :=
        ⟨hne (colAt r t x) (hnx (flipX σ (r.posAt t x), colAt r t x) hbx),
          hne (colAt r t y) (hnx (flipX σ (r.posAt t y), colAt r t y) hby)⟩
      have hsee := vert_sight (hA t ht le_rfl) (hW t ht le_rfl) hinv hnd hX p hp
      refine ⟨hnd, hX, ?_, Or.inr hcp⟩
      intro v hv hside
      obtain ⟨hcxO, hradO, hpYO⟩ := nd_view_piv r t p x y σ hσ (hE t (by omega)) hTw
      have hpY : pY (flipO σ (viewAt r t p)) = lpY r x t₀ := (hpYO (hyx.trans hyy.symm)).trans hyx
      have hhi : lpY r x t₀ + 3 ≤ r.posAt t v 1 := (hVH.1 v (by rw [hv]; decide)).1
      have hvp : v ≠ p := by
        rintro rfl; rw [hcp] at hv; exact absurd hv (by decide)
      have hmem : (flipX σ (r.posAt t v), colAt r t v) ∈ flipO σ (viewAt r t p) := by
        refine Finset.mem_image.2 ⟨(r.posAt t v, colAt r t v), ?_, rfl⟩
        exact (Bridge.fb_mem_gviewF _ _ _).2 ⟨v, Or.inr ⟨hvp, hsee v hv⟩, rfl⟩
      set s := sgn (flipX σ (r.posAt t p) 0 - cx (flipO σ (viewAt r t p))) with hs
      have hA' : flipX σ (r.posAt t p) 0 - cx (flipO σ (viewAt r t p)) =
          σ * (r.posAt t p 0 - cxAt r x y t) := by
        rw [flip_apply0, hcxO]; unfold cxAt; ring
      have hB' : flipX σ (r.posAt t v) 0 - cx (flipO σ (viewAt r t p)) =
          σ * (r.posAt t v 0 - cxAt r x y t) := by
        rw [flip_apply0, hcxO]; unfold cxAt; ring
      have hsp : 0 < s * (flipX σ (r.posAt t v) 0 - cx (flipO σ (viewAt r t p))) := by
        rw [hs, hA', hB']
        have hss := sq_sigma hσ
        have h0 : 0 < (σ * (r.posAt t v 0 - cxAt r x y t)) * (σ * (r.posAt t p 0 - cxAt r x y t)) := by
          have : (σ * (r.posAt t v 0 - cxAt r x y t)) * (σ * (r.posAt t p 0 - cxAt r x y t)) =
            (σ * σ) * ((r.posAt t v 0 - cxAt r x y t) * (r.posAt t p 0 - cxAt r x y t)) := by ring
          rw [this, hss, one_mul]; exact hside
        unfold sgn
        rcases lt_trichotomy (σ * (r.posAt t p 0 - cxAt r x y t)) 0 with h | h | h
        · rw [ite_eq_right (by linarith), ite_eq_left h]; nlinarith
        · rw [h, mul_zero] at h0; exact absurd h0 (lt_irrefl _)
        · rw [ite_eq_left h]; nlinarith
      have harc : (flipX σ (r.posAt t v), colAt r t v) ∈ arcS (flipO σ (viewAt r t p)) s := by
        refine Finset.mem_filter.2 ⟨hmem, hv, hsp, ?_⟩
        rw [hpY]; show lpY r x t₀ ≤ flipX σ (r.posAt t v) 1
        rw [flip_apply1]; linarith
      have htop : r.posAt t v 1 ≤ topY (flipO σ (viewAt r t p)) s := by
        have hle := Finset.le_sup' (fun z : P × Col => z.1 1) harc
        dsimp only at hle
        rw [flip_apply1] at hle
        unfold topY; rw [dite_eq_left ⟨_, harc⟩]
        exact hle.trans (le_max_right _ _)
      have h4 := hfs.2
      rw [hpY, hradO] at h4
      unfold radAt
      linarith
  obtain ⟨hD, hX, hL, hcp⟩ := key
  have hEm : ∀ l, colAt r t l ≠ cEmove := fun l hl => (hEE l hl).elim hX.1 hX.2
  have hD1 : ∀ l, ¬ Dodger r (t + 1) l := by
    intro l hl
    rcases dodger_back inst r d hadm t x y (hE t (by omega)) l hl with h | ⟨-, h1, h2⟩
    · exact hD l h
    · have : colAt r t p = cPivot := by rcases hp with rfl | rfl <;> assumption
      rw [this] at hcp; exact absurd hcp (by decide)
  -- the pivots do not move
  have hstat : ∀ c : Col, c ∈ pivFam → c ∉ expFam → c ∈ statFam := by decide
  have hmx := nd_still inst r d hadm t x (hstat _ hpx hX.1)
  have hmy := nd_still inst r d hadm t y (hstat _ hpy hX.2)
  have hcxe : cxAt r x y (t + 1) = cxAt r x y t := by unfold cxAt; rw [hmx, hmy]
  have hrade : radAt r x y (t + 1) = radAt r x y t := by unfold radAt; rw [hmx, hmy]
  have hmp : r.posAt (t + 1) p = r.posAt t p := by rcases hp with rfl | rfl <;> assumption
  refine ⟨hD1, ?_, ?_⟩
  · -- an expansion entered at `t` puts a high vertex on the side of `p`
    by_contra hn
    have hexp1 : colAt r (t + 1) x ∈ expFam ∨ colAt r (t + 1) y ∈ expFam := by
      by_contra h; exact hn (not_or.1 h)
    obtain ⟨-, hhigh⟩ := nd_entry_high inst r d hadm x y t₀ t ht hA hW hE hexp1
      (fun h => h.elim hX.1 hX.2)
    have hne : r.posAt t p 0 - cxAt r x y t ≠ 0 := by
      intro h0
      have : r.posAt t x 0 - r.posAt t y 0 = 0 := by
        unfold cxAt at h0
        rcases hp with h | h <;> rw [h] at h0 <;> linarith
      rw [this, abs_zero] at hgap; linarith
    obtain ⟨e, he, hpe⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * (r.posAt t p 0 - cxAt r x y t) := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨-1, Or.inr rfl, by linarith⟩
      · exact ⟨1, Or.inl rfl, by linarith⟩
    obtain ⟨v, hv1, hv2, hv3⟩ := hhigh e he
    have hs : 0 < (r.posAt t v 0 - cxAt r x y t) * (r.posAt t p 0 - cxAt r x y t) := by
      have h := mul_pos hv2 hpe
      have hee := sq_sigma he
      have h2 : e * (r.posAt t v 0 - cxAt r x y t) * (e * (r.posAt t p 0 - cxAt r x y t)) =
        (e * e) * ((r.posAt t v 0 - cxAt r x y t) * (r.posAt t p 0 - cxAt r x y t)) := by ring
      rw [h2, hee, one_mul] at h; exact h
    linarith [hL v hv1 hs]
  · intro v hv hs
    obtain ⟨hv0, hvp⟩ := vert_back inst r d hadm t hD hEm v hv
    rw [hcxe, hvp, hmp] at hs
    rw [hvp, hrade]
    exact hL v hv0 hs

/-- **`free` implies no dodger, and `ExpNoFree`**, on the whole window, from the geometric obligation
at the second *Look*s. -/
theorem freeInv_window {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (ht : t₀ ≤ t) (hA : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hW : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hEnt : Entrants r {x, y} (t + 1))
    (hinv : ∀ s ≤ t, Inv r s)
    (hS : ∀ s, t₀ ≤ s → s ≤ t → SightObl r x y s) :
    FreeInv r x y t₀ (t + 1) ∧ ExpNoFree r x y (t + 1) := by
  have h0 : FreeInv r x y t₀ t₀ := by
    intro p hp hT
    obtain ⟨⟨-, h1, h2, -⟩, -⟩ := (hA t₀ le_rfl ht).1
    have : colAt r t₀ p = cPivot := by rcases hp with rfl | rfl <;> assumption
    have hc := trig_col hT
    rw [this] at hc; exact absurd hc (by decide)
  have hall : ∀ s, t₀ ≤ s → s ≤ t + 1 → FreeInv r x y t₀ s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => intro _; exact h0
    | succ s hs ih =>
      intro hst
      exact freeInv_step inst r d hadm x y t₀ s hs (fun u h1 h2 => hA u h1 (by omega))
        (fun u h1 h2 => hW u h1 (by omega)) (fun u hu => hEnt u (by omega))
        (hinv s (by omega)) (hS s hs (by omega)) (ih (by omega))
  have h1 := hall (t + 1) (by omega) le_rfl
  refine ⟨h1, fun hx => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact hx.elim (h1 x (Or.inl rfl) (Or.inl h)).2.1.1 (h1 x (Or.inl rfl) (Or.inl h)).2.1.2
  · exact hx.elim (h1 y (Or.inr rfl) (Or.inl h)).2.1.1 (h1 y (Or.inr rfl) (Or.inl h)).2.1.2

end

section

theorem sg_seg {p z w : P} (hw : w ∈ segment ℝ p z) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ ∀ i, w i = p i + τ * (z i - p i) := by
  obtain ⟨τ, ⟨h0, h1⟩, rfl⟩ := pc_segment_parameter p z w hw
  exact ⟨τ, h0, h1, fun i => by simp [smul_eq_mul]⟩

theorem sg_lin {o0 o1 z0 z1 R : ℝ} (hR : 0 < R) (ho : o0 ^ 2 + o1 ^ 2 = R ^ 2)
    (h : o0 * z0 + o1 * z1 < R ^ 2 - R) : 1 < (z0 - o0) ^ 2 + (z1 - o1) ^ 2 := by
  have h1 : R < o0 * (o0 - z0) + o1 * (o1 - z1) := by nlinarith
  have h2 : (o0 * (o0 - z0) + o1 * (o1 - z1)) ^ 2 ≤
      R ^ 2 * ((z0 - o0) ^ 2 + (z1 - o1) ^ 2) := by
    rw [← ho]; nlinarith [sq_nonneg (o0 * (o1 - z1) - o1 * (o0 - z0))]
  have h3 : R ^ 2 < R ^ 2 * ((z0 - o0) ^ 2 + (z1 - o1) ^ 2) := by nlinarith
  by_contra hc
  nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hc) (sq_nonneg R)]

theorem sg_aim {R m0 m1 : ℝ} (hR : 7 ≤ R) (h0 : 3 / 2 ≤ m0) (h1 : -2 ≤ m1)
    (hd : m0 ^ 2 + m1 ^ 2 ≤ R ^ 2) :
    ∃ q0 q1, (q0 - m0) ^ 2 + (q1 - m1) ^ 2 = 1 ∧ 0 ≤ q0 ∧ -2 ≤ q1 ∧ 1 < q0 ^ 2 + (2 + min q1 0) ^ 2 ∧
      ∀ o0 o1, o0 ^ 2 + o1 ^ 2 = R ^ 2 → 4 ≤ (o0 - m0) ^ 2 + (o1 - m1) ^ 2 →
        o0 * q0 + o1 * q1 < R ^ 2 - R := by
  have hn := Real.sq_sqrt (by positivity : 0 ≤ m0 ^ 2 + m1 ^ 2)
  have hn0 := Real.sqrt_nonneg (m0 ^ 2 + m1 ^ 2)
  set n := Real.sqrt (m0 ^ 2 + m1 ^ 2)
  have n1 : 3 / 2 ≤ n := by nlinarith [sq_nonneg m1]
  have nR : n ≤ R := by nlinarith
  obtain ⟨i, hi⟩ : ∃ i, i * n = 1 := ⟨n⁻¹, inv_mul_cancel₀ (by linarith)⟩
  have i0 : 0 < i := by
    by_contra h
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h)) hn0]
  have i1 : i < 1 := by nlinarith
  refine ⟨(1 - i) * m0, (1 - i) * m1, ?_, by nlinarith, by nlinarith, ?_, ?_⟩
  · have : ((1 - i) * m0 - m0) ^ 2 + ((1 - i) * m1 - m1) ^ 2 = (i * n) ^ 2 := by
      rw [mul_pow, hn]; ring
    rw [this, hi]; norm_num
  · have a1 : 3 / 2 * (1 - i) ≤ (1 - i) * m0 := by nlinarith
    have a2 : 2 * i ≤ 2 + min ((1 - i) * m1) 0 := by
      rcases min_choice ((1 - i) * m1) 0 with h | h <;> rw [h] <;> nlinarith
    have b1 := pow_le_pow_left₀ (by nlinarith : (0:ℝ) ≤ 3 / 2 * (1 - i)) a1 2
    have b2 := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 2 * i) a2 2
    nlinarith [sq_nonneg (i - 9 / 25)]
  · intro o0 o1 ho hom
    have hcs : o0 * m0 + o1 * m1 ≤ R * n := by
      by_contra h
      have h := not_le.1 h
      have : (R * n) ^ 2 < (o0 * m0 + o1 * m1) ^ 2 := by
        have : 0 ≤ R * n := by positivity
        nlinarith
      rw [mul_pow, hn, ← ho] at this
      nlinarith [sq_nonneg (o0 * m1 - o1 * m0)]
    have e : o0 * ((1 - i) * m0) + o1 * ((1 - i) * m1) = (1 - i) * (o0 * m0 + o1 * m1) := by ring
    have e2 : (1 - i) * (R * n) = R * n - R := by linear_combination (-R) * hi
    rw [e]
    rcases nR.lt_or_eq with h | h
    · nlinarith [mul_le_mul_of_nonneg_left hcs (sub_nonneg.2 i1.le)]
    · have : o0 * m0 + o1 * m1 < R * n := by rw [h]; rw [h] at hn; nlinarith
      have := mul_lt_mul_of_pos_left this (sub_pos.2 i1)
      rw [e2, h] at this; nlinarith


/-- **A pivot sees every robot of the highest low line**, unless a robot of the band is on the way
(those are kept off by their side). -/
theorem top_sees {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b)) (p m : Fin k)
    (Y C : ℝ) (hp : c p 1 = Y) (hm : c m 1 < Y - 2)
    (hob : ∀ l, l ≠ p → l ≠ m → Y ≤ c l 1 ∨ c l 1 ≤ c m 1 ∨ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      0 ≤ e * (c p 0 - C) ∧ 0 ≤ e * (c m 0 - C) ∧ e * (c l 0 - C) ≤ -(3 / 2)) :
    SeesFatBoundary c p m := by
  have ha : dist (!₂[c p 0, c p 1 - 1] : P) (c p) ≤ 1 := by
    rw [pc_unit_sq]; simp
  have hb : dist (!₂[c m 0, c m 1 + 1] : P) (c m) ≤ 1 := by
    rw [pc_unit_sq]; simp
  have hs : ∀ (u v : P), (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = 1 → dist u v = 1 := by
    intro u v h
    have h1 := pc_dist_sq u v
    rw [h] at h1
    nlinarith [dist_nonneg (x := u) (y := v)]
  refine ⟨_, Metric.mem_sphere.2 (hs !₂[c p 0, c p 1 - 1] (c p) (by simp)), _,
    Metric.mem_sphere.2 (hs !₂[c m 0, c m 1 + 1] (c m) (by simp)), ?_⟩
  intro l hlp hlm
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hz, hzl⟩
  have hzl := Metric.mem_closedBall.1 hzl
  obtain ⟨τ, τ0, τ1, hτ⟩ := sg_seg hz
  have z0 : z 0 = c p 0 + τ * (c m 0 - c p 0) := hτ 0
  have z1 : z 1 = c p 1 - 1 + τ * (c m 1 + 1 - (c p 1 - 1)) := hτ 1
  obtain ⟨v1, v2⟩ := pc_vertical hzl
  rcases hob l hlp hlm with h | h | ⟨e, he, h1, h2, h3⟩
  · have hτ0 : τ = 0 := by
      by_contra hn
      have : 0 < τ := lt_of_le_of_ne τ0 (Ne.symm hn)
      nlinarith
    have hzp : dist z (c p) ≤ 1 := by
      rw [pc_unit_sq, z0, z1, hτ0]; norm_num
    have := (pc_two_balls hzp hzl (hsep p l (Ne.symm hlp))).2
    rw [z1, hτ0] at this; linarith
  · have hτ1 : τ = 1 := by
      by_contra hn
      have : τ < 1 := lt_of_le_of_ne τ1 hn
      nlinarith
    have hzm : dist z (c m) ≤ 1 := by
      rw [pc_unit_sq, z0, z1, hτ1]; ring_nf; norm_num
    have := (pc_two_balls hzm hzl (hsep m l (Ne.symm hlm))).2
    rw [z1, hτ1] at this; linarith
  · have hx := (pc_abs_x z (c l)).trans hzl
    have h4 : 0 ≤ e * (z 0 - C) := by
      have : e * (z 0 - C) = (1 - τ) * (e * (c p 0 - C)) + τ * (e * (c m 0 - C)) := by
        rw [z0]; ring
      rw [this]
      exact add_nonneg (mul_nonneg (by linarith) h1) (mul_nonneg τ0 h2)
    rcases he with rfl | rfl
    · linarith [le_abs_self (z 0 - c l 0)]
    · linarith [neg_abs_le (z 0 - c l 0)]

/-- **A pivot sees a dodger in the band**: `δ = 1` when the dodger is on the pivot's side. -/
theorem band_sees {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b)) (p m : Fin k)
    (hpm : p ≠ m) {C Y R e δ : ℝ} (hR : 7 ≤ R) (he : e = 1 ∨ e = -1) (hδ : δ = 1 ∨ δ = -1)
    (hp1 : c p 1 = Y) (hp0 : e * (c p 0 - C) = δ * R)
    (h0 : 3 / 2 ≤ e * (c m 0 - C)) (h1 : Y - 2 ≤ c m 1)
    (hd : (c m 0 - C) ^ 2 + (c m 1 - Y) ^ 2 ≤ R ^ 2)
    (hob : ∀ l, l ≠ p → l ≠ m → (c l 0 - C) ^ 2 + (c l 1 - Y) ^ 2 = R ^ 2 ∨ c l 1 + 3 < Y ∨
      (δ = 1 ∧ (e * (c l 0 - C) ≤ -(3 / 2) ∨ (e * (c l 0 - C) ≤ 0 ∧ c l 1 ≤ Y - 2)))) :
    SeesFatBoundary c p m := by
  have hee : e * e = 1 := sq_sigma he
  have hdd : δ * δ = 1 := sq_sigma hδ
  have fsq : ∀ u : ℝ, (e * u) ^ 2 = u ^ 2 := fun u => by linear_combination u ^ 2 * hee
  have hsq2 : ∀ a b, a ≠ b → 4 ≤ (e * (c a 0 - C) - e * (c b 0 - C)) ^ 2 + (c a 1 - Y - (c b 1 - Y)) ^ 2 := by
    intro a b hab
    have h := pc_sep_sq (hsep a b hab)
    have e1 : e * (c a 0 - C) - e * (c b 0 - C) = e * (c a 0 - c b 0) := by ring
    have e2 : c a 1 - Y - (c b 1 - Y) = c a 1 - c b 1 := by ring
    rw [e1, e2, fsq]; exact h
  obtain ⟨q0, q1, hq, hq0, hq1, hq2, haim⟩ := sg_aim (R := R) (m0 := e * (c m 0 - C))
    (m1 := c m 1 - Y) hR h0 (by linarith) (by rw [fsq]; exact hd)
  have hs : ∀ (u v : P), (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = 1 → dist u v = 1 := by
    intro u v h
    have h1 := pc_dist_sq u v
    rw [h] at h1
    nlinarith [dist_nonneg (x := u) (y := v)]
  refine ⟨!₂[C + e * (δ * (R - 1)), Y], Metric.mem_sphere.2 (hs _ _ ?_),
    !₂[C + e * q0, Y + q1], Metric.mem_sphere.2 (hs _ _ ?_), ?_⟩
  · show (C + e * (δ * (R - 1)) - c p 0) ^ 2 + (Y - c p 1) ^ 2 = 1
    rw [← fsq (C + e * (δ * (R - 1)) - c p 0), hp1]
    have : e * (C + e * (δ * (R - 1)) - c p 0) = -δ := by
      linear_combination (δ * (R - 1)) * hee - hp0
    rw [this]; linear_combination hdd
  · show (C + e * q0 - c m 0) ^ 2 + (Y + q1 - c m 1) ^ 2 = 1
    rw [← fsq (C + e * q0 - c m 0), ← hq]
    have : e * (C + e * q0 - c m 0) = q0 - e * (c m 0 - C) := by linear_combination q0 * hee
    rw [this]; ring
  · intro l hlp hlm
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz, hzl⟩
    have hzl := Metric.mem_closedBall.1 hzl
    obtain ⟨τ, τ0, τ1, hτ⟩ := sg_seg hz
    have z0' : z 0 = C + e * (δ * (R - 1)) + τ * (C + e * q0 - (C + e * (δ * (R - 1)))) := hτ 0
    have z1' : z 1 = Y + τ * (Y + q1 - Y) := hτ 1
    have z0 : e * (z 0 - C) = (1 - τ) * (δ * (R - 1)) + τ * q0 := by
      rw [z0']; linear_combination ((1 - τ) * (δ * (R - 1)) + τ * q0) * hee
    have z1 : z 1 - Y = τ * q1 := by rw [z1']; ring
    have hzd := (pc_unit_sq z (c l)).1 hzl
    have hzd' : (e * (z 0 - C) - e * (c l 0 - C)) ^ 2 + (z 1 - Y - (c l 1 - Y)) ^ 2 ≤ 1 := by
      have e1 : e * (z 0 - C) - e * (c l 0 - C) = e * (z 0 - c l 0) := by ring
      have e2 : z 1 - Y - (c l 1 - Y) = z 1 - c l 1 := by ring
      rw [e1, e2, fsq]; exact hzd
    have hmin : min q1 0 ≤ z 1 - Y := by
      rw [z1]
      rcases le_total q1 0 with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; exact mul_nonneg τ0 h
    have hmin2 : -2 ≤ min q1 0 := le_min hq1 (by norm_num)
    rcases hob l hlp hlm with h | h | ⟨hδ1, h⟩
    · -- a robot of the circle
      have hc : (e * (c l 0 - C)) ^ 2 + (c l 1 - Y) ^ 2 = R ^ 2 := by rw [fsq]; exact h
      have k1 := haim _ _ hc (hsq2 l m hlm)
      have k4 : δ * (e * (c l 0 - C)) < R := by
        have k3 := hsq2 l p hlp
        rw [hp0, hp1] at k3
        have e3 : (e * (c l 0 - C) - δ * R) ^ 2 + (c l 1 - Y - (Y - Y)) ^ 2 =
            2 * R ^ 2 - 2 * (R * (δ * (e * (c l 0 - C)))) := by
          linear_combination hc + R ^ 2 * hdd
        rw [e3] at k3
        by_contra hn
        have := mul_le_mul_of_nonneg_left (not_lt.1 hn) (by linarith : (0 : ℝ) ≤ R)
        linarith [sq R]
      have k2 : e * (c l 0 - C) * (δ * (R - 1)) < R ^ 2 - R := by
        have := mul_lt_mul_of_pos_right k4 (by linarith : (0 : ℝ) < R - 1)
        linarith
      have k5 := sg_lin (z0 := e * (z 0 - C)) (z1 := z 1 - Y) (by linarith) hc (by
        rw [z0, z1]
        have e4 : e * (c l 0 - C) * ((1 - τ) * (δ * (R - 1)) + τ * q0) + (c l 1 - Y) * (τ * q1) =
          (1 - τ) * (e * (c l 0 - C) * (δ * (R - 1))) +
            τ * (e * (c l 0 - C) * q0 + (c l 1 - Y) * q1) := by ring
        rw [e4]
        have g2 := mul_le_mul_of_nonneg_left k2.le (by linarith : 0 ≤ 1 - τ)
        rcases eq_or_lt_of_le τ0 with h | h
        · rw [← h]; linarith
        · have g1 := mul_lt_mul_of_pos_left k1 h
          linarith)
      linarith
    · have d1 : 1 < z 1 - Y - (c l 1 - Y) := by linarith
      have d2 := mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 1) d1
      linarith [sq_nonneg (e * (z 0 - C) - e * (c l 0 - C)), sq (z 1 - Y - (c l 1 - Y))]
    · subst hδ1
      have hqR : q0 ≤ R - 1 := by
        have := haim (1 * R) 0 (by ring) (by
          have := hsq2 p m hpm; rw [hp0, hp1, sub_self] at this; exact this)
        by_contra hn
        have := mul_lt_mul_of_pos_left (not_le.1 hn) (by linarith : (0 : ℝ) < R)
        linarith [sq R]
      have hz0 : q0 ≤ e * (z 0 - C) := by
        rw [z0]
        have := mul_le_mul_of_nonneg_left hqR (by linarith : 0 ≤ 1 - τ)
        linarith
      rcases h with h | ⟨h, h'⟩
      · have d1 : 1 < e * (z 0 - C) - e * (c l 0 - C) := by linarith
        have d2 := mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 1) d1
        linarith [sq_nonneg (z 1 - Y - (c l 1 - Y)), sq (e * (z 0 - C) - e * (c l 0 - C))]
      · have g1 := pow_le_pow_left₀ hq0 (show q0 ≤ e * (z 0 - C) - e * (c l 0 - C) by linarith) 2
        have g2 := pow_le_pow_left₀ (show 0 ≤ 2 + min q1 0 by linarith)
          (show 2 + min q1 0 ≤ z 1 - Y - (c l 1 - Y) by linarith) 2
        linarith

end

section

/-- Robot `u` has shown only `off`/`mid` since `t₀`. -/
def Never {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t₀ t : ℕ)
    (u : Fin k) : Prop := ∀ s, t₀ ≤ s → s ≤ t → colAt r s u = cOff ∨ colAt r s u = cMid

/-- (D1) a robot that never left `off`/`mid` is not above a dodger. -/
def DodgeTop {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t₀ t : ℕ) : Prop :=
  ∀ l, Dodger r t l → ∀ u, Never r t₀ t u → r.posAt t u 1 ≤ r.posAt t l 1

/-- (D2) a held `move1` output is strictly inside the window. -/
def HeldIn {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t : ℕ) : Prop :=
  ∀ l, colAt r t l ∉ mvFam → Dodger r t l → |r.posAt t l 0 - cxAt r x y t| < radAt r x y t

/-- (D3) the side of a landed robot has free space until it is placed. -/
def LandedLow {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ t : ℕ) : Prop :=
  ∀ u, (colAt r t u = cOff ∨ colAt r t u = cMid) → ¬ Never r t₀ t u → ∀ v, colAt r t v = cVertex →
    0 < (r.posAt t v 0 - cxAt r x y t) * (r.posAt t u 0 - cxAt r x y t) →
    r.posAt t v 1 + 4 ≤ lpY r x t₀ + radAt r x y t

/-- (D4) a dodger in the band is in the closed disc, `3/2` out (`bs_disc`, `bs_out` of `ArrStep`). -/
def BandOut {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ t : ℕ) : Prop :=
  ∀ l, colAt r t l ∈ mvFam → lpY r x t₀ - 2 ≤ r.posAt t l 1 →
    (r.posAt t l 0 - cxAt r x y t) ^ 2 + (r.posAt t l 1 - lpY r x t₀) ^ 2 ≤ radAt r x y t ^ 2 ∧
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 3 / 2 ≤ e * (r.posAt t l 0 - cxAt r x y t)

/-- A robot of the secondary line inside the window, on a side with low vertices, blocks. -/
theorem hblock_of (O : Finset (P × Col)) (H R s : ℝ) (hrad : rad O = R) (hR : 7 ≤ R)
    (hs : s = 1 ∨ s = -1) (z : P × Col) (hz : z ∈ O) (hzH : z.1 1 = H) (hH : H < pY O)
    (hmax : ∀ w ∈ O, w.1 1 < pY O → w.1 1 ≤ H) (h0 : 0 < s * (z.1 0 - cx O))
    (h1 : s * (z.1 0 - cx O) < R)
    (hlow : ∀ w ∈ O, w.2 = cVertex → 0 < s * (w.1 0 - cx O) → w.1 1 + 4 ≤ pY O + R) :
    HBlock O s := by
  have hzl : z ∈ lowS O := Finset.mem_filter.2 ⟨hz, by rw [hzH]; exact hH⟩
  have hsec : secY O = H := by
    unfold secY; rw [dite_eq_left ⟨z, hzl⟩]
    refine le_antisymm (Finset.sup'_le _ _ fun w hw => ?_) ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw; exact hmax w h1 h2
    · have := Finset.le_sup' (fun w : P × Col => w.1 1) hzl
      rw [← hzH]; exact this
  have hpiv : s * (pivX O s - cx O) = R := by
    rw [← hrad]; unfold pivX cx rad
    rcases hs with rfl | rfl
    · rw [ite_eq_left (by norm_num)]; ring
    · rw [ite_eq_right (by norm_num)]; ring
  refine ⟨⟨z, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hzl, by rw [hsec]; exact hzH⟩, h0, ?_⟩⟩, ?_⟩
  · have : s * (z.1 0 - pivX O s) = s * (z.1 0 - cx O) - s * (pivX O s - cx O) := by ring
    rw [this, hpiv]; linarith
  · have hT0 : pY O ≤ topY O s := by
      unfold topY; split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    have hT1 : topY O s ≤ pY O + R - 4 := by
      unfold topY; split_ifs with h
      · refine max_le (by linarith) (Finset.sup'_le _ _ fun w hw => ?_)
        obtain ⟨a1, a2, a3, -⟩ := Finset.mem_filter.1 hw
        have := hlow w a1 a2 a3
        dsimp only; linarith
      · linarith
    refine ⟨?_, by rw [hrad]; linarith⟩
    unfold arcX; rw [hrad]
    have e : s * (cx O + s * Real.sqrt (R ^ 2 - (topY O s - pY O) ^ 2) - cx O) =
        (s * s) * Real.sqrt (R ^ 2 - (topY O s - pY O) ^ 2) := by ring
    rw [e, sq_sigma hs, one_mul]
    apply Real.le_sqrt_of_sq_le
    have := pow_le_pow_left₀ (sub_nonneg.2 hT0) (by linarith : topY O s - pY O ≤ R - 4) 2
    nlinarith

theorem mv_moving : ∀ c : Col, c ∈ mvFam → c ∈ movingS := by decide
theorem al_moving : ∀ c : Col, (c = cAlign1 ∨ c = cAlign2 ∨ c = cAlign1o) → c ∈ movingS := by decide

/-- **`SightObl`**: at the second *Look* of a `prefree` pivot whose guard holds nobody dodges. -/
theorem sight_obl {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ t : ℕ} (hA : ArrInvW r x y t₀ t) (hW : Win r x y t₀ t) (hinv : Inv r t)
    (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y)
    (h1 : DodgeTop r t₀ t) (h2 : HeldIn r x y t) (h3 : LandedLow r x y t₀ t)
    (h4 : BandOut r x y t₀ t) : SightObl r x y t := by
  intro p hp hev hid hcp σ hσ hTw _ hok l0 hl0
  obtain ⟨-, ⟨hpx, hpy, hyx, hyy, -, hgap, -, -⟩, ⟨hrf, -, -, hS⟩, ⟨hd1, hd2, -⟩, -⟩ := hA.2
  obtain ⟨hEE, -, -, hDE, -, -, -, -, -, hLd, -, -, ⟨⟨hDH, -⟩, -⟩, hVH⟩ := hW
  obtain ⟨hNM, -, hB1, hB2, hnx⟩ := hok
  have hsep := sep_of_inv r t hinv
  obtain ⟨hcxO, hradO, hpYO⟩ := nd_view_piv r t p x y σ hσ hE hTw
  have hpY : pY (flipO σ (viewAt r t p)) = lpY r x t₀ := (hpYO (hyx.trans hyy.symm)).trans hyx
  have hcxO' : cx (flipO σ (viewAt r t p)) = σ * cxAt r x y t := hcxO
  have hradO' : rad (flipO σ (viewAt r t p)) = radAt r x y t := hradO
  have hX : colAt r t x ∉ expFam ∧ colAt r t y ∉ expFam := by
    obtain ⟨hbx, hby⟩ := two_both r t p x y σ hE hTw
    have hne : ∀ c : Col, c ≠ cExpansion ∧ c ≠ cPemove ∧ c ≠ cExpanded → c ∉ expFam := by decide
    exact ⟨hne (colAt r t x) (hnx (flipX σ (r.posAt t x), colAt r t x) hbx),
      hne (colAt r t y) (hnx (flipX σ (r.posAt t y), colAt r t y) hby)⟩
  have hw : ∀ c : Col, c ∈ pivFam → c ∉ expFam → c = cPivot ∨ c = cPrefree ∨ c = cFree := by decide
  have hon := hS (hw _ hpx hX.1) (hw _ hpy hX.2)
  have hR : 7 ≤ radAt r x y t := by unfold radAt; linarith
  set C := cxAt r x y t with hC
  set R := radAt r x y t with hRdef
  set Y := lpY r x t₀ with hYdef
  have hmem : ∀ m, SeesFatBoundary (r.posAt t) p m → m ≠ p →
      (flipX σ (r.posAt t m), colAt r t m) ∈ flipO σ (viewAt r t p) := fun m hm hne =>
    Finset.mem_image.2 ⟨(r.posAt t m, colAt r t m),
      (Bridge.fb_mem_gviewF _ _ _).2 ⟨m, Or.inr ⟨hne, hm⟩, rfl⟩, rfl⟩
  have hnm : ∀ m, SeesFatBoundary (r.posAt t) p m → m ≠ p → colAt r t m ∉ movingS :=
    fun m hm hne => hNM (flipX σ (r.posAt t m), colAt r t m) (hmem m hm hne)
  have hpivC : ∀ q, q = x ∨ q = y → (r.posAt t q 0 - C) ^ 2 + (r.posAt t q 1 - Y) ^ 2 = R ^ 2 ∧
      r.posAt t q 1 = Y := by
    intro q hq
    have g1 : r.posAt t q 1 = Y := by rcases hq with rfl | rfl <;> assumption
    refine ⟨?_, g1⟩
    rw [g1, hC, hRdef]; unfold cxAt radAt
    rw [div_pow, sq_abs]
    rcases hq with rfl | rfl <;> ring
  have hvC : ∀ v, colAt r t v = cVertex →
      (r.posAt t v 0 - C) ^ 2 + (r.posAt t v 1 - Y) ^ 2 = R ^ 2 ∧ Y + 3 ≤ r.posAt t v 1 := by
    intro v hv
    refine ⟨?_, (hVH.1 v (by rw [hv]; decide)).1⟩
    have := pc_dist_sq (r.posAt t v) !₂[C, Y]
    rw [hon v hv] at this
    exact this.symm
  have hppv : colAt r t p ∈ pivFam := by rcases hp with rfl | rfl <;> assumption
  have hpp := hpivC p hp
  obtain ⟨ep, hep, hpe⟩ : ∃ ep : ℝ, (ep = 1 ∨ ep = -1) ∧ ep * (r.posAt t p 0 - C) = R := by
    have h := hpp.1
    rw [hpp.2, sub_self] at h
    rcases le_total 0 (r.posAt t p 0 - C) with g | g
    · exact ⟨1, Or.inl rfl, by nlinarith⟩
    · exact ⟨-1, Or.inr rfl, by nlinarith⟩
  -- classification
  have hcls : ∀ m, (m = x ∨ m = y) ∨ colAt r t m = cVertex ∨
      (colAt r t m ∉ mvFam ∧ r.posAt t m 1 + 5 < Y ∧
        ((colAt r t m = cOff ∨ colAt r t m = cMid) ∨ colAt r t m ∈ movingS)) ∨
      colAt r t m ∈ mvFam := by
    intro m
    by_cases hm : m = x ∨ m = y
    · exact Or.inl hm
    · right
      push Not at hm
      have hc : ∀ c : Col, c ∈ restFam → c ∉ mvFam → c ≠ cEmove →
          (c = cOff ∨ c = cMid) ∨ (c = cAlign1 ∨ c = cAlign2 ∨ c = cAlign1o) ∨ c = cVertex := by
        decide
      by_cases hmv : colAt r t m ∈ mvFam
      · exact Or.inr (Or.inr hmv)
      · rcases hc _ (hrf m hm.1 hm.2) hmv (fun h => (hEE m h).elim hX.1 hX.2) with h | h | h
        · exact Or.inr (Or.inl ⟨hmv, by rcases hd1 m h with h' | ⟨h', -⟩ <;> linarith, Or.inl h⟩)
        · exact Or.inr (Or.inl ⟨hmv, (hd2 m h).1, Or.inr (al_moving _ h)⟩)
        · exact Or.inl h
  have hmvne : ∀ m, colAt r t m ∈ mvFam → m ≠ p := by
    rintro m hm rfl; rw [hcp] at hm; exact absurd hm (by decide)
  -- two dodgers are on opposite sides
  have hopp : ∀ m m', colAt r t m ∈ mvFam → colAt r t m' ∈ mvFam → m' ≠ m → ∀ e : ℝ,
      (e = 1 ∨ e = -1) → 0 < e * (r.posAt t m 0 - C) → e * (r.posAt t m' 0 - C) ≤ 0 := by
    intro m m' hm hm' hne e he hpos
    obtain ⟨e', he', h0', hx', -⟩ := hDE m hm
    have hee : e = e' := by
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> first | rfl | (exfalso; linarith)
    rw [hee]
    exact not_lt.1 (hx' m' hne hm')
  have hbo : ∀ m, colAt r t m ∈ mvFam → Y - 2 ≤ r.posAt t m 1 → ∀ e : ℝ, (e = 1 ∨ e = -1) →
      e * (r.posAt t m 0 - C) ≤ 0 → e * (r.posAt t m 0 - C) ≤ -(3 / 2) := by
    intro m hm hb e he h0
    obtain ⟨-, e', he', h'⟩ := h4 m hm hb
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> linarith
  -- Case A: a dodger in the band on the pivot's side
  by_cases cA : ∃ m, colAt r t m ∈ mvFam ∧ Y - 2 ≤ r.posAt t m 1 ∧ 0 < ep * (r.posAt t m 0 - C)
  · obtain ⟨m, hm, hmb, hms⟩ := cA
    have hd := h4 m hm hmb
    refine hnm m (band_sees (r.posAt t) hsep p m (hmvne m hm).symm hR hep (Or.inl rfl) hpp.2
      (by rw [hpe, one_mul]) ?_ hmb hd.1 ?_) (hmvne m hm) (mv_moving _ hm)
    · obtain ⟨-, e', he', h'⟩ := hd
      rcases hep with rfl | rfl <;> rcases he' with rfl | rfl <;> linarith
    · intro l _ hlm
      rcases hcls l with h | h | ⟨-, h, -⟩ | h
      · exact Or.inl (hpivC l h).1
      · exact Or.inl (hvC l h).1
      · exact Or.inr (Or.inl (by linarith))
      · right; right
        have g := hopp m l hm h hlm ep hep hms
        refine ⟨rfl, ?_⟩
        by_cases hb : Y - 2 ≤ r.posAt t l 1
        · exact Or.inl (hbo l h hb ep hep g)
        · exact Or.inr ⟨g, (not_le.1 hb).le⟩
  by_cases cB : ∃ m, colAt r t m ∈ mvFam ∧ Y - 2 ≤ r.posAt t m 1
  · obtain ⟨m, hm, hmb⟩ := cB
    have hms : ep * (r.posAt t m 0 - C) ≤ 0 := by
      by_contra h; exact cA ⟨m, hm, hmb, not_le.1 h⟩
    have hms' := hbo m hm hmb ep hep hms
    by_cases cB1 : ∃ m2, colAt r t m2 ∈ mvFam ∧ 0 < ep * (r.posAt t m2 0 - C) ∧
        Y - 3 ≤ r.posAt t m2 1
    · obtain ⟨m2, hm2, h2s, h2y⟩ := cB1
      have h2b : r.posAt t m2 1 < Y - 2 := by
        by_contra h; exact cA ⟨m2, hm2, not_lt.1 h, h2s⟩
      refine hnm m2 (top_sees (r.posAt t) hsep p m2 Y C hpp.2 h2b ?_) (hmvne m2 hm2) (mv_moving _ hm2)
      intro l _ hl2
      rcases hcls l with h | h | ⟨-, h, -⟩ | h
      · exact Or.inl (hpivC l h).2.ge
      · exact Or.inl (by linarith [(hvC l h).2])
      · exact Or.inr (Or.inl (by linarith))
      · right; right
        refine ⟨ep, hep, by rw [hpe]; linarith, h2s.le, ?_⟩
        by_cases hlm : l = m
        · rw [hlm]; exact hms'
        · exfalso
          have g1 := hopp m2 l hm2 h hl2 ep hep h2s
          have g2 := hopp m l hm h hlm (-ep) (by rcases hep with rfl | rfl <;> norm_num) (by linarith)
          obtain ⟨e', he', h', -⟩ := hDE l h
          rcases hep with rfl | rfl <;> rcases he' with rfl | rfl <;> linarith
    · refine hnm m (band_sees (r.posAt t) hsep p m (hmvne m hm).symm hR
        (e := -ep) (δ := -1) (by rcases hep with rfl | rfl <;> norm_num) (Or.inr rfl) hpp.2
        (by linarith) (by linarith) hmb (h4 m hm hmb).1 ?_) (hmvne m hm) (mv_moving _ hm)
      intro l _ hlm
      rcases hcls l with h | h | ⟨-, h, -⟩ | h
      · exact Or.inl (hpivC l h).1
      · exact Or.inl (hvC l h).1
      · exact Or.inr (Or.inl (by linarith))
      · right; left
        by_contra hn
        have g2 := hopp m l hm h hlm (-ep) (by rcases hep with rfl | rfl <;> norm_num) (by linarith)
        obtain ⟨e', he', h', -⟩ := hDE l h
        exact cB1 ⟨l, h, by rcases hep with rfl | rfl <;> rcases he' with rfl | rfl <;> linarith,
          by linarith⟩
  -- Case C: nobody in the band; the highest low line
  have hlowm : ∀ m, colAt r t m ∈ mvFam → r.posAt t m 1 < Y - 2 := fun m hm => by
    by_contra h; exact cB ⟨m, hm, not_lt.1 h⟩
  have hl0y : r.posAt t l0 1 < Y - 2 := by
    rcases hl0 with h | ⟨-, -, -, h, -⟩
    · exact hlowm l0 h
    · rcases hd1 l0 h with h' | ⟨h', -⟩ <;> linarith
  obtain ⟨u, hu, humax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun m => r.posAt t m 1 < Y - 2)) (fun m => r.posAt t m 1)
    ⟨l0, by simp [hl0y]⟩
  have hu2 : r.posAt t u 1 < Y - 2 := (Finset.mem_filter.1 hu).2
  have hdich : ∀ m, Y ≤ r.posAt t m 1 ∨ r.posAt t m 1 ≤ r.posAt t u 1 := by
    intro m
    rcases hcls m with h | h | ⟨-, h, -⟩ | h
    · exact Or.inl (hpivC m h).2.ge
    · exact Or.inl (by linarith [(hvC m h).2])
    · exact Or.inr (humax m (by simp; linarith))
    · exact Or.inr (humax m (by simp [hlowm m h]))
  have hneP : ∀ m, r.posAt t m 1 < Y - 2 → m ≠ p := by
    rintro m hm rfl; rw [hpp.2] at hm; linarith
  have hseeT : ∀ m, r.posAt t m 1 = r.posAt t u 1 → SeesFatBoundary (r.posAt t) p m := by
    intro m hm
    refine top_sees (r.posAt t) hsep p m Y C hpp.2 (by rw [hm]; exact hu2) fun l _ _ => ?_
    rcases hdich l with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [hm]; exact h))
  have hblk : ∀ m, r.posAt t m 1 = r.posAt t u 1 → ∀ e : ℝ, (e = 1 ∨ e = -1) →
      0 < e * (r.posAt t m 0 - C) → e * (r.posAt t m 0 - C) < R →
      (∀ v, colAt r t v = cVertex → 0 < e * (r.posAt t v 0 - C) → r.posAt t v 1 + 4 ≤ Y + R) →
      False := by
    intro m hm e he g0 g1 glow
    have hmy : r.posAt t m 1 < Y - 2 := by rw [hm]; exact hu2
    have hσσ := sq_sigma hσ
    have hfl : ∀ q : Fin k, σ * e * (flipX σ (r.posAt t q) 0 - cx (flipO σ (viewAt r t p))) =
        e * (r.posAt t q 0 - C) := by
      intro q
      rw [flip_apply0, hcxO']; linear_combination (e * (r.posAt t q 0 - C)) * hσσ
    have hse : σ * e = 1 ∨ σ * e = -1 := by
      rcases hσ with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num
    have hb := hblock_of (flipO σ (viewAt r t p)) (r.posAt t u 1) R (σ * e) hradO' hR hse
      (flipX σ (r.posAt t m), colAt r t m) (hmem m (hseeT m hm) (hneP m hmy))
      (by rw [flip_apply1, hm]) (by rw [hpY]; linarith) (by
        intro w hw hwy
        obtain ⟨q, rfl⟩ := nd_view_mem r t p σ w hw
        rw [flip_apply1] at hwy ⊢
        rw [hpY] at hwy
        rcases hdich q with h | h
        · exact absurd hwy (not_lt.2 h)
        · exact h) (by rw [hfl]; exact g0) (by rw [hfl]; exact g1) (by
        intro w hw hwc hws
        obtain ⟨q, rfl⟩ := nd_view_mem r t p σ w hw
        rw [hfl] at hws
        rw [flip_apply1, hpY]
        exact glow q hwc hws)
    rcases hse with h | h <;> rw [h] at hb
    · exact hB1 hb
    · exact hB2 hb
  have hside : ∀ a : ℝ, a ≠ 0 → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * a ∧ e * a = |a| := by
    intro a ha
    rcases lt_or_gt_of_ne ha with h | h
    · exact ⟨-1, Or.inr rfl, by linarith, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, Or.inl rfl, by linarith, by rw [abs_of_pos h]; ring⟩
  -- a dodger on the top line is impossible
  have hl0T : r.posAt t l0 1 ≠ r.posAt t u 1 := by
    intro hT
    by_cases hmv : colAt r t l0 ∈ mvFam
    · exact hnm l0 (hseeT l0 hT) (hneP l0 hl0y) (mv_moving _ hmv)
    · have hin := h2 l0 hmv hl0
      rcases hl0 with h | ⟨a', cf, hph, hc, hσ'⟩
      · exact hmv h
      · obtain ⟨e, he, g0, -, -, glow⟩ := hDH l0 a' cf hph hc hσ'
        refine hblk l0 hT e he g0 (lt_of_le_of_lt ?_ hin) glow
        rcases he with rfl | rfl
        · rw [one_mul]; exact le_abs_self _
        · rw [neg_one_mul]; exact neg_le_abs _
  have hl0u : r.posAt t l0 1 < r.posAt t u 1 :=
    lt_of_le_of_ne (humax l0 (by simp [hl0y])) hl0T
  rcases hcls u with h | h | ⟨-, -, h | h⟩ | h
  · linarith [(hpivC u h).2]
  · linarith [(hvC u h).2]
  · by_cases hnv : Never r t₀ t u
    · linarith [h1 l0 hl0 u hnv]
    · have hex : ∃ s, t₀ ≤ s ∧ s ≤ t ∧ ¬ (colAt r s u = cOff ∨ colAt r s u = cMid) := by
        by_contra hn
        exact hnv fun s a b => by_contra fun c => hn ⟨s, a, b, c⟩
      obtain ⟨g0, g1⟩ := hLd (Or.inl hX.1) u h hex
      obtain ⟨e, he, g2, g3⟩ := hside _ (abs_pos.1 g0)
      refine hblk u rfl e he g2 (by rw [g3]; exact g1) fun v hv hvs => h3 u h hnv v hv ?_
      have := mul_pos hvs g2
      have hee := sq_sigma he
      have e5 : e * (r.posAt t v 0 - C) * (e * (r.posAt t u 0 - C)) =
        (e * e) * ((r.posAt t v 0 - C) * (r.posAt t u 0 - C)) := by ring
      rw [e5, hee, one_mul] at this; exact this
  · exact hnm u (hseeT u rfl) (hneP u hu2) h
  · exact hnm u (hseeT u rfl) (hneP u hu2) (mv_moving _ h)

end

section

theorem up_ge (p : P) (O : Finset (P × Col)) (t : ℝ) : p 1 ≤ upDest' p O t 3 1 := by
  unfold upDest'
  split_ifs
  · show p 1 ≤ p 1 + 3 / Real.cos (upAngle' p O (-t)) * Real.cos (upAngle' p O (-t))
    by_cases h : Real.cos (upAngle' p O (-t)) = 0
    · rw [h]; simp
    · rw [div_mul_cancel₀ _ h]; linarith
  · show p 1 ≤ p 1 + 3; linarith

/-- An `off`/`mid` robot outputting `move1`: its view and its target. -/
theorem mv1_sel (p : P) (c : Col) (O : Finset (P × Col)) (hc : c = cOff ∨ c = cMid)
    (h : (bRule p c O).1 = cMv1) : TwoPiv O ∧ p 1 < pY O ∧ p 1 = secY O ∧ DodgeSel p O ∧
      p 1 ≤ (bRule p c O).2 1 := by
  have e : bRule p c O = offRule p c O := by
    rcases hc with rfl | rfl <;> simp (config := {decide := true}) only [bRule, ite_true]
  rw [e] at h ⊢
  unfold offRule at h ⊢
  split_ifs at h ⊢ with g
  · unfold interRule at h ⊢
    split_ifs at h ⊢ with g1 g2 g3 g4 g5
    · dsimp only at h; rw [h] at hc; exact absurd hc (by decide)
    · exact ⟨g.1, g.2, not_not.1 g1, g3, up_ge _ _ _⟩
    · dsimp only at h; rw [h] at hc; exact absurd hc (by decide)
    · dsimp only at h; exact absurd h (by decide)
    · dsimp only at h; exact absurd h (by decide)
    · dsimp only at h; rw [h] at hc; exact absurd hc (by decide)
  · exfalso
    unfold selectRule at h
    split_ifs at h <;> (try unfold markCol at h) <;> (try split_ifs at h) <;>
      (try dsimp only at h) <;>
      first
        | exact absurd h (by decide)
        | (rw [h] at hc; exact absurd hc (by decide))

/-- An output `move1` of a `move1` robot keeps it in place. -/
theorem mv1_keep (p : P) (O : Finset (P × Col)) (h : (bRule p cMv1 O).1 = cMv1) :
    (bRule p cMv1 O).2 = p := by
  simp (config := {decide := true}) only [bRule, mvRule, ite_true, ite_false] at h ⊢
  split_ifs at h ⊢
  · dsimp only at h; exact absurd h (by decide)
  · rfl

/-- (D1) with the pending target. -/
def DodgeTop' {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t₀ t : ℕ) :
    Prop :=
  ∀ l, Dodger r t l → ∀ u, Never r t₀ t u → r.posAt t u 1 ≤ r.posAt t l 1 ∧
    ∀ z : P, (r.state t).phase l = .moving z → r.posAt t u 1 ≤ z 1

/-- **The aligner clause** (the one open clause): while a robot aligns, holds an aligning output,
or has landed and is not placed, some side has room; for a landed robot it is its own side. -/
def AlignLow {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ t : ℕ) : Prop :=
  (((∃ l, colAt r t l = cAlign1 ∨ colAt r t l = cAlign2 ∨ colAt r t l = cAlign1o) ∨
    (∃ l, ∃ a' : PlaneAdv k, ∃ cf : Fin k → P × Col, (r.state t).phase l = .looked a' cf ∧
      (colAt r t l = cOff ∨ colAt r t l = cMid) ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ∈ ({cAlign1, cAlign1o} : Finset Col))) →
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ v, colAt r t v = cVertex →
      0 < e * (r.posAt t v 0 - cxAt r x y t) → r.posAt t v 1 + 4 ≤ lpY r x t₀ + radAt r x y t) ∧
  LandedLow r x y t₀ t

/-- **`FreeSide`** from the aligner clause, the dodge clauses and `FreeInv`. -/
theorem freeSide_of {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ t : ℕ} (hF : FreeInv r x y t₀ t) (hDE : DodgeExcl r x y t₀ t) (hDH : DodgeHeld r x y t₀ t)
    (hAL : AlignLow r x y t₀ t) (hgap : r.posAt t x 0 ≠ r.posAt t y 0) : FreeSide r x y t₀ t := by
  have hfree : ∀ p, (p = x ∨ p = y) → colAt r t p = cFree → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ∀ v, colAt r t v = cVertex → 0 < e * (r.posAt t v 0 - cxAt r x y t) →
        r.posAt t v 1 + 4 ≤ lpY r x t₀ + radAt r x y t := by
    intro p hp hc
    have h3 := (hF p hp (Or.inl hc)).2.2
    have hne : r.posAt t p 0 - cxAt r x y t ≠ 0 := by
      intro h; apply hgap
      unfold cxAt at h
      rcases hp with rfl | rfl <;> linarith
    rcases lt_or_gt_of_ne hne with g | g
    · exact ⟨-1, Or.inr rfl, fun v hv hs => h3 v hv (mul_pos_of_neg_of_neg (by linarith) g)⟩
    · exact ⟨1, Or.inl rfl, fun v hv hs => h3 v hv (mul_pos (by linarith) g)⟩
  rintro (h | h | h | ⟨l, a', cf, hph, hc, σ, hσ, hm⟩ | ⟨l, h⟩)
  · exact hfree x (Or.inl rfl) h
  · exact hfree y (Or.inr rfl) h
  · exact hAL.1 (Or.inl h)
  · by_cases h1 : (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cMv1
    · obtain ⟨e, he, -, -, -, h⟩ := hDH l a' cf hph hc ⟨σ, hσ, h1⟩
      exact ⟨e, he, h⟩
    · refine hAL.1 (Or.inr ⟨l, a', cf, hph, hc, σ, hσ, ?_⟩)
      have : ∀ c : Col, c ∈ ({cAlign1, cMv1, cAlign1o} : Finset Col) → c ≠ cMv1 →
          c ∈ ({cAlign1, cAlign1o} : Finset Col) := by decide
      exact this _ hm h1
  · obtain ⟨e, he, -, -, h⟩ := hDE l h
    exact ⟨e, he, h⟩

theorem never_of {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {t₀ t : ℕ}
    {u : Fin k} (h : Never r t₀ (t + 1) u) : Never r t₀ t u := fun s a b => h s a (by omega)

/-- **What a selecting dodge *Look* shows**: no `off`/`mid` robot is higher, and the robot is strictly
inside the window. -/
theorem look_mv1 {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ t : ℕ} (hA : ArrInvW r x y t₀ t) (hinv : Inv r t)
    (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y) (l : Fin k)
    (hc : colAt r t l = cOff ∨ colAt r t l = cMid) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (h : (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 = cMv1) :
    (∀ u, (colAt r t u = cOff ∨ colAt r t u = cMid) → r.posAt t u 1 ≤ r.posAt t l 1) ∧
      |r.posAt t l 0 - cxAt r x y t| < radAt r x y t := by
  obtain ⟨-, ⟨-, -, hyx, hyy, -⟩, -, ⟨hd1, -⟩, -⟩ := hA.2
  obtain ⟨hTw, -, hsec, hDS, -⟩ := mv1_sel (flipX σ (r.posAt t l)) (colAt r t l)
    (flipO σ (viewAt r t l)) hc h
  obtain ⟨hcxO, hradO, hpYO⟩ := nd_view_piv r t l x y σ hσ hE hTw
  have hpY : pY (flipO σ (viewAt r t l)) = lpY r x t₀ := (hpYO (hyx.trans hyy.symm)).trans hyx
  constructor
  · intro u hu
    by_contra hlt
    have hlt := not_le.1 hlt
    have hul : u ≠ l := by rintro rfl; exact lt_irrefl _ hlt
    obtain ⟨f, hfl, hf1, hf2, -, hsee⟩ :=
      sees_up_of_above (r.posAt t) (sep_of_inv r t hinv) l u hul hlt
    have hmem : (flipX σ (r.posAt t f), colAt r t f) ∈ flipO σ (viewAt r t l) :=
      Finset.mem_image.2 ⟨(r.posAt t f, colAt r t f),
        (Bridge.fb_mem_gviewF _ _ _).2 ⟨f, Or.inr ⟨hfl, hsee⟩, rfl⟩, rfl⟩
    have hu5 : r.posAt t u 1 + 5 < lpY r x t₀ := by
      rcases hd1 u hu with h' | ⟨h', -⟩ <;> linarith
    have hlow : (flipX σ (r.posAt t f), colAt r t f) ∈ lowS (flipO σ (viewAt r t l)) := by
      refine Finset.mem_filter.2 ⟨hmem, ?_⟩
      show flipX σ (r.posAt t f) 1 < pY (flipO σ (viewAt r t l))
      rw [flip_apply1, hpY]; linarith
    have hle : flipX σ (r.posAt t f) 1 ≤ secY (flipO σ (viewAt r t l)) := by
      unfold secY; rw [dite_eq_left ⟨_, hlow⟩]
      exact Finset.le_sup' (fun x : P × Col => x.1 1) hlow
    rw [← hsec, flip_apply1, flip_apply1] at hle
    linarith
  · obtain ⟨hs0, hs1, -⟩ := hDS
    set s := sgn (flipX σ (r.posAt t l) 0 - cx (flipO σ (viewAt r t l))) with hs
    have hsv : (s = 1 ∨ s = -1) ∧
        s * (flipX σ (r.posAt t l) 0 - cx (flipO σ (viewAt r t l))) =
          |flipX σ (r.posAt t l) 0 - cx (flipO σ (viewAt r t l))| := by
      rw [hs] at hs0 ⊢
      unfold sgn at hs0 ⊢
      split_ifs at hs0 ⊢ with g1 g2
      · exact ⟨Or.inl rfl, by rw [abs_of_pos g1, one_mul]⟩
      · exact ⟨Or.inr rfl, by rw [abs_of_neg g2, neg_one_mul]⟩
      · exact absurd rfl hs0
    have hpiv : s * (pivX (flipO σ (viewAt r t l)) s - cx (flipO σ (viewAt r t l))) =
        rad (flipO σ (viewAt r t l)) := by
      unfold pivX cx rad
      rcases hsv.1 with g | g <;> rw [g]
      · rw [ite_eq_left (by norm_num)]; ring
      · rw [ite_eq_right (by norm_num)]; ring
    have e : |flipX σ (r.posAt t l) 0 - cx (flipO σ (viewAt r t l))| =
        |r.posAt t l 0 - cxAt r x y t| := by
      rw [flip_apply0, hcxO, ← mul_sub, abs_mul]
      rcases hσ with g | g <;> rw [g] <;> simp [cxAt]
    have e2 : rad (flipO σ (viewAt r t l)) = radAt r x y t := hradO
    rw [← e, ← hsv.2, ← e2, ← hpiv]
    have : s * (flipX σ (r.posAt t l) 0 - pivX (flipO σ (viewAt r t l)) s) =
      s * (flipX σ (r.posAt t l) 0 - cx (flipO σ (viewAt r t l))) -
        s * (pivX (flipO σ (viewAt r t l)) s - cx (flipO σ (viewAt r t l))) := by ring
    linarith

/-- **A held `move1` output at `t + 1`**: held at `t` at the same point, or a selecting *Look* at `t`. -/
theorem held_back {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {t : ℕ}
    {l : Fin k} (hm : colAt r (t + 1) l ∉ mvFam) (h : Dodger r (t + 1) l) :
    (colAt r t l ∉ mvFam ∧ Dodger r t l ∧ r.posAt (t + 1) l = r.posAt t l) ∨
    (r.posAt (t + 1) l = r.posAt t l ∧ (colAt r t l = cOff ∨ colAt r t l = cMid) ∧
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 = cMv1) := by
  rcases h with h | ⟨a', cf, hph, hc, σ, hσ, hout⟩
  · exact absurd h hm
  · have hp1 : (cf l).1 = r.posAt (t + 1) l :=
      congrArg Prod.fst (si_looked r (t + 1) l a' cf hph).2
    rcases EntryLook.el_step (r.state t) (r.adv t) (r.ev t) l a' cf hph with
      ⟨hph0, hcol⟩ | ⟨-, -, -, hcf, hconf⟩
    · have hcc : colAt r (t + 1) l = colAt r t l := hcol
      have hp0 : (cf l).1 = r.posAt t l := congrArg Prod.fst (si_looked r t l a' cf hph0).2
      exact Or.inl ⟨hcc ▸ hm, Or.inr ⟨a', cf, hph0, hcc ▸ hc, σ, hσ, hout⟩, hp1.symm.trans hp0⟩
    · have hcc : colAt r (t + 1) l = colAt r t l := congrArg (fun c => (c l).1.2) hconf
      have hpp : r.posAt (t + 1) l = r.posAt t l := congrArg (fun c => (c l).1.1) hconf
      subst hcf
      exact Or.inr ⟨hpp, hcc ▸ hc, σ, hσ, hout⟩

/-- **The step of (D2)**. -/
theorem heldIn_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (hA : ArrInvW r x y t₀ t) (hX : ExpNoDodge r x y t) (hinv : Inv r t)
    (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y) (h : HeldIn r x y t) :
    HeldIn r x y (t + 1) := by
  intro l hm hl
  obtain ⟨-, ⟨hpx, hpy, -⟩, -⟩ := hA.2
  have hback := held_back hm hl
  have hND : Dodger r t l ∨ (colAt r t x = cPivot ∧ colAt r t y = cPivot) := by
    rcases hback with ⟨-, g, -⟩ | ⟨-, hc, σ, -, g⟩
    · exact Or.inl g
    · exact Or.inr (fresh_mv1 r t x y hE l hc σ g)
  have hne : colAt r t x ∉ expFam ∧ colAt r t y ∉ expFam := by
    rcases hND with g | ⟨g1, g2⟩
    · by_contra hn
      have hexp : colAt r t x ∈ expFam ∨ colAt r t y ∈ expFam := by
        by_contra h'; exact hn (not_or.1 h')
      obtain ⟨a1, a2⟩ := hX hexp l
      rcases g with g | ⟨a', cf, hph, hc, σ, hσ, hout⟩
      · exact a1 ((by decide : ∀ c : Col, c ∈ mvFam → c ∈ dodgeFam) _ g)
      · exact a2 a' cf hph hc σ hσ (by rw [hout]; decide)
    · rw [g1, g2]; decide
  have hstat : ∀ c : Col, c ∈ pivFam → c ∉ expFam → c ∈ statFam := by decide
  have hmx := nd_still inst r d hadm t x (hstat _ hpx hne.1)
  have hmy := nd_still inst r d hadm t y (hstat _ hpy hne.2)
  have hcxe : cxAt r x y (t + 1) = cxAt r x y t := by unfold cxAt; rw [hmx, hmy]
  have hrade : radAt r x y (t + 1) = radAt r x y t := by unfold radAt; rw [hmx, hmy]
  rw [hcxe, hrade]
  rcases hback with ⟨g1, g2, g3⟩ | ⟨g3, hc, σ, hσ, g⟩ <;> rw [g3]
  · exact h l g1 g2
  · exact (look_mv1 hA hinv hE l hc σ hσ g).2

/-- **The step of (D1)**. -/
theorem dodgeTop_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (ht : t₀ ≤ t) (hA : ArrInvW r x y t₀ t) (hA1 : ArrInv r x y t₀ (t + 1)) (hW : Win r x y t₀ t)
    (hinv : Inv r t) (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y) (h : DodgeTop' r t₀ t) :
    DodgeTop' r t₀ (t + 1) := by
  intro l hl u hu
  have hu0 := never_of hu
  have hS : OffStill r t₀ t := hW.2.2.2.2.2.2.2.2.1
  have hum : r.posAt (t + 1) u = r.posAt t u :=
    ((offStill_step inst r d hadm t₀ t ht hS) u hu).trans (hS u hu0).symm
  obtain ⟨-, -, -, ⟨hd1, -, -, -, hm2, hm3, hm4, -⟩, -⟩ := hA1
  have hu5 : r.posAt t u 1 + 5 < lpY r x t₀ := by
    rw [← hum]
    rcases hd1 u (hu (t + 1) (by omega) le_rfl) with h' | ⟨h', -⟩ <;> linarith
  rw [hum]
  -- the position
  have hpos : r.posAt t u 1 ≤ r.posAt (t + 1) l 1 := by
    rcases dodger_back inst r d hadm t x y hE l hl with g | ⟨hev, g1, g2⟩
    · obtain ⟨a1, a2⟩ := h l g u hu0
      rcases si_cases (r.state t) (r.adv t) (r.ev t) l (r.state (t + 1)) rfl with
        ⟨hc, -⟩ | ⟨-, -, hc, -⟩ | ⟨-, a, cf, -, hc, -⟩ | ⟨z, q, -, hph, hon, hc, -⟩ |
          ⟨z, -, hph, hc, -⟩
      · have : r.posAt (t + 1) l = r.posAt t l := congrArg (fun c => c.1.1) hc
        rw [this]; exact a1
      · have : r.posAt (t + 1) l = r.posAt t l := congrArg (fun c => c.1.1) hc
        rw [this]; exact a1
      · have : r.posAt (t + 1) l = r.posAt t l := hc
        rw [this]; exact a1
      · have hq : r.posAt (t + 1) l = q := hc
        have hon' : q ∈ segment ℝ (r.posAt t l) z := hon
        obtain ⟨τ, τ0, τ1, hτ⟩ := sg_seg hon'
        have a3 := a2 z hph
        rw [hq, hτ 1]
        nlinarith [mul_le_mul_of_nonneg_left a1 (by linarith : 0 ≤ 1 - τ),
          mul_le_mul_of_nonneg_left a3 τ0]
      · have hq : r.posAt (t + 1) l = z := hc
        rw [hq]; exact a2 z hph
    · -- a selecting *Look*
      have hconf : r.posAt (t + 1) l = r.posAt t l ∧ colAt r (t + 1) l = colAt r t l := by
        rcases si_cases (r.state t) (r.adv t) (r.ev t) l (r.state (t + 1)) rfl with
          ⟨hc, -⟩ | ⟨-, -, hc, -⟩ | ⟨he, -⟩ | ⟨z, q, he, -⟩ | ⟨z, he, -⟩
        · exact ⟨congrArg (fun c => c.1.1) hc, congrArg (fun c => c.1.2) hc⟩
        · exact ⟨congrArg (fun c => c.1.1) hc, congrArg (fun c => c.1.2) hc⟩
        · rw [hev] at he; cases he
        · rw [hev] at he; cases he
        · rw [hev] at he; cases he
      by_cases hmv : colAt r (t + 1) l ∈ mvFam
      · have := (h l (Or.inl (hconf.2 ▸ hmv)) u hu0).1
        rw [hconf.1]; exact this
      · rw [hconf.1]
        rcases held_back hmv hl with ⟨-, g, -⟩ | ⟨-, hc, σ, hσ, g⟩
        · exact (h l g u hu0).1
        · exact (look_mv1 hA hinv hE l hc σ hσ g).1 u (hu0 t ht le_rfl)
  refine ⟨hpos, fun z hz => ?_⟩
  have hmv : colAt r (t + 1) l ∈ mvFam := by
    rcases hl with g | ⟨a', cf, hph, -⟩
    · exact g
    · rw [hph] at hz; cases hz
  have h4 : ∀ c : Col, c ∈ mvFam → c = cMv1 ∨ c = cMv2 ∨ c = cMv3 ∨ c = cMv4 := by decide
  rcases h4 _ hmv with g | g | g | g
  · rcases si_cases (r.state t) (r.adv t) (r.ev t) l (r.state (t + 1)) rfl with
      ⟨hc, hp⟩ | ⟨-, -, -, hp⟩ | ⟨he, (a : PlaneAdv k), (cf : Fin k → P × Col), hph, hc, hp⟩ | ⟨z', q, he, hph, -, hc, hp⟩ |
        ⟨z', -, -, -, hp⟩
    · have hcc : colAt r (t + 1) l = colAt r t l := congrArg (fun c => c.1.2) hc
      exact (h l (Or.inl (hcc ▸ hmv)) u hu0).2 z (hp ▸ hz)
    · rw [hp] at hz; cases hz
    · obtain ⟨hcf, σ, hσ, hout, hmvv⟩ := Bridge.compute_gRule inst r d hadm t l a cf he hph
      have hcl : (cf l).2 = colAt r t l := congrArg Prod.snd (si_looked r t l a cf hph).2
      have hout' : (bRule (flipX σ (cf l).1) (cf l).2 (flipO σ (gviewF cf l))).1 = cMv1 :=
        hout.symm.trans g
      rw [hmvv] at hz
      injection hz with hz
      have hzy : z 1 = (bRule (flipX σ (cf l).1) (cf l).2 (flipO σ (gviewF cf l))).2 1 := by
        rw [← hz]; exact flip_apply1 _ _
      have hpp : r.posAt (t + 1) l = r.posAt t l := hc
      have hge : (cf l).1 1 ≤ z 1 := by
        rw [hzy, ← flip_apply1 σ (cf l).1]
        rcases nd_mv_src _ _ _ (by rw [hout']; decide) with g' | ⟨g', -⟩
        · have g1 : (cf l).2 = cMv1 := by
            rcases h4 _ g' with e | e | e | e
            · exact e
            all_goals
              exfalso; rw [e] at hout'
              simp (config := {decide := true}) only [bRule, mvRule, ite_true, ite_false] at hout' <;>
              first
                | exact absurd hout' (by decide)
                | (split_ifs at hout' <;> (try dsimp only at hout') <;> exact absurd hout' (by decide))
          rw [g1] at hout' ⊢
          rw [mv1_keep _ _ hout']
        · exact (mv1_sel _ _ _ g' hout').2.2.2.2
      rw [hcf, ← hpp] at hge
      exact hpos.trans hge
    · have hcc : colAt r (t + 1) l = colAt r t l := by
        by_contra hne
        have := (EntryLook.el_col (r.state t) (r.adv t) (r.ev t) l hne).1
        rw [he] at this; cases this
      rw [hp] at hz; injection hz with hz
      exact hz ▸ (h l (Or.inl (hcc ▸ hmv)) u hu0).2 z' hph
    · rw [hp] at hz; cases hz
  · obtain ⟨e, -, -, g1, -⟩ := hm2 l g
    rw [g1 z hz]; show _ ≤ lpY r x t₀ + 1; linarith
  · linarith [((hm3 l g).2.2 z hz).1]
  · linarith [((hm4 l g).2.2.1 z hz).1]

/-- At the cut nobody dodges. -/
theorem no_dodger_cut {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {x y : Fin k} {t₀ : ℕ} (hA : ArrInvW r x y t₀ t₀) (hW : Win r x y t₀ t₀) (l : Fin k) :
    ¬ Dodger r t₀ l := by
  rintro (h | ⟨a', cf, hph, hc, σ, hσ, hout⟩)
  · rcases readyW_cols hA.1 l with g | g | g <;> rw [g] at h <;> exact absurd h (by decide)
  · obtain ⟨-, -, -, -, -, hAH, -⟩ := hW
    obtain ⟨s, h1, h2, -⟩ := hAH.2 l a' cf hph hc ⟨σ, hσ, by rw [hout]; decide⟩
    omega

/-- **The window**: from the certificate on `[t₀, t]`, the aligner clause and the band clause there,
at `t + 1`: `free` implies no dodger, `ExpNoFree`, `ExpNoDodge`. -/
theorem window {k : ℕ} (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ) (ht : t₀ ≤ t)
    (hA : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s) (hW : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s)
    (hinv : ∀ s ≤ t + 1, Inv r s) (hEnt : Entrants r {x, y} (t + 1))
    (hno : NoEntryRule r {x, y} t)
    (hAL : ∀ s, t₀ ≤ s → s ≤ t → AlignLow r x y t₀ s)
    (hBO : ∀ s, t₀ ≤ s → s ≤ t → BandOut r x y t₀ s) :
    (∀ p, (p = x ∨ p = y) → colAt r (t + 1) p = cFree → ∀ l, ¬ Dodger r (t + 1) l) ∧
      ExpNoFree r x y (t + 1) ∧ ExpNoDodge r x y (t + 1) ∧ FreeInv r x y t₀ (t + 1) := by
  have hE : ∀ s ≤ t + 1, ∀ l, colAt r s l ∈ pivFam → l = x ∨ l = y := by
    intro s hs l hl
    by_contra hn
    exact hEnt s hs l (by simpa using hn) (Finset.mem_union_right _ hl)
  have hD : ∀ s, t₀ ≤ s → s ≤ t → DodgeTop' r t₀ s ∧ HeldIn r x y s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => intro _; exact ⟨fun l hl => absurd hl (no_dodger_cut (hA t₀ le_rfl ht) (hW t₀ le_rfl ht) l),
        fun l _ hl => absurd hl (no_dodger_cut (hA t₀ le_rfl ht) (hW t₀ le_rfl ht) l)⟩
    | succ s hs ih =>
      intro hst
      obtain ⟨i1, i2⟩ := ih (by omega)
      have hWs := hW s hs (by omega)
      exact ⟨dodgeTop_step inst r d hadm x y t₀ s hs (hA s hs (by omega)) (hA (s + 1) (by omega) hst).2
          hWs (hinv s (by omega)) (hE s (by omega)) i1,
        heldIn_step inst r d hadm x y t₀ s (hA s hs (by omega)) hWs.2.2.2.2.2.2.2.2.2.2.2.1
          (hinv s (by omega)) (hE s (by omega)) i2⟩
  obtain ⟨g1, g2⟩ := freeInv_window inst r d hadm x y t₀ t ht hA hW hEnt (fun s hs => hinv s (by omega))
    (fun s h1 h2 => sight_obl (hA s h1 h2) (hW s h1 h2) (hinv s (by omega)) (hE s (by omega))
      (fun l hl u hu => ((hD s h1 h2).1 l hl u hu).1) (hD s h1 h2).2 (hAL s h1 h2).2 (hBO s h1 h2))
  exact ⟨fun p hp hc => (g1 p hp (Or.inl hc)).1, g2,
    exp_nd k inst hk hinj hfat r d hadm x y x y t₀ t rfl ht hA hW hinv hEnt hno, g1⟩

end

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeInv
