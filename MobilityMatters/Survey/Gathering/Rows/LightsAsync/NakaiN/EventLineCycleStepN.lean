module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventLineCycleOut

@[expose] public section

/-!
# Clean midpoint cycle: one event in the S-to-M phase

| Source | Lean name | Status |
| --- | --- | --- |
| Nakai et al. (2021), Algorithm 5, pp. 23–24; Lemma 16, pp. 25–28 | `cyc_stepN` | PROVED |
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open Nakai (cS cM cE)

/-! ## Helpers (prefix `cys_`) -/

theorem cys_cyM_mem (A B : P) : cyM A B ∈ segment ℝ A B :=
  ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by norm_num, by norm_num, by norm_num, by simp only [cyM]; module⟩

theorem cys_stop_seg {A B p q : P} (hp : p ∈ segment ℝ A B) (hq : q ∈ segment ℝ A B) (τ : ℝ) :
    stopPoint p q τ 1 ∈ segment ℝ A B :=
  (convex_segment (𝕜 := ℝ) A B).segment_subset hp hq (stopPoint_mem_segment p q τ 1)

theorem cys_ne {n : ℕ} {g : NState n} {i j : Fin n} {a b : Fin 3} (hab : a ≠ b)
    (hi : g.lt i = a) (hj : g.lt j = b) : i ≠ j := by
  rintro rfl; exact hab (hi.symm.trans hj)

/-- A robot that an event leaves alone keeps `CyC` (no E robot in the S-to-M phase). -/
theorem cys_frame {n : ℕ} {A B : P} {g g' : NState n} {i : Fin n} (hC : CyC A B g i)
    (hE : g.lt i ≠ cE) (hp : g'.pos i = g.pos i) (hl : g'.lt i = g.lt i)
    (hph : g'.ph i = g.ph i) : CyC A B g' i := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp]; exact hC.seg
  · rw [elg_es_congr hp hph]; exact hC.stopSeg
  · intro τ cf r h; rw [hp]; exact hC.snap τ cf r (hph.symm.trans h)
  · intro h; rw [hp]; exact hC.sPos (hl.symm.trans h)
  · intro h y h2; rw [hp]; exact hC.sMove (hl.symm.trans h) y (hph.symm.trans h2)
  · intro h; exact absurd (hl.symm.trans h) hE
  · intro h; exact absurd (hl.symm.trans h) hE

/-! ### An idle Look of robot `j` -/

/-- The effect of an idle Look of `j`. -/
structure CysLook {n : ℕ} (g g' : NState n) (j : Fin n) (τ : ℝ) (cf : Fin n → P × Fin 3)
    (o : Fin 3 × P) : Prop where
  fpos : g'.pos = g.pos
  flt : g'.lt = g.lt
  fphj : g'.ph j = .looked τ cf o
  fcf : (cf j).1 = g.pos j
  fph : ∀ i, i ≠ j → g'.ph i = g.ph i
  fidle : g.ph j = .idle

theorem CysLook.out_eq {n : ℕ} {g g' : NState n} {j : Fin n} {τ : ℝ} {cf : Fin n → P × Fin 3}
    {o : Fin 3 × P} (hF : CysLook g g' j τ cf o) {τ' : ℝ} {cf' : Fin n → P × Fin 3}
    {r' : Fin 3 × P} (h : g'.ph j = .looked τ' cf' r') : r' = o ∧ cf' = cf := by
  rw [hF.fphj] at h
  simp only [NPhase.looked.injEq] at h
  exact ⟨h.2.2.symm, h.2.1.symm⟩

theorem cys_lookC {n : ℕ} {A B : P} {g g' : NState n} {j : Fin n} {τ : ℝ}
    {cf : Fin n → P × Fin 3} {o : Fin 3 × P} (hC : ∀ i, CyC A B g i) (hN : CyN A B g)
    (hF : CysLook g g' j τ cf o) (ho : o.2 ∈ segment ℝ A B) : ∀ i, CyC A B g' i := by
  intro i
  by_cases hij : i = j
  · subst hij
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hF.fpos]; exact (hC i).seg
    · rw [elg_es_looked hF.fphj, hF.fcf]; exact cys_stop_seg (hC i).seg ho τ
    · intro τ' cf' r' h
      rw [(hF.out_eq h).2, hF.fpos]; exact hF.fcf
    · intro h; rw [hF.flt] at h; rw [hF.fpos]; exact (hC i).sPos h
    · intro _ y h2; rw [hF.fphj] at h2; cases h2
    · intro h; rw [hF.flt] at h; exact absurd h (hN.noE i)
    · intro h; rw [hF.flt] at h; exact absurd h (hN.noE i)
  · exact cys_frame (hC i) (hN.noE i) (by rw [hF.fpos]) (by rw [hF.flt]) (hF.fph i hij)

/-- An S robot's Look towards the midpoint keeps the S-to-M phase. -/
theorem cys_lookSM {n : ℕ} {A B : P} {g g' : NState n} {j : Fin n} {τ : ℝ}
    {cf : Fin n → P × Fin 3} {o : Fin 3 × P} (hN : CyN A B g)
    (hF : CysLook g g' j τ cf o) (hS : g.lt j = cS) (ho : o = (cM, cyM A B)) :
    CyN A B g' := by
  have hMS : cM ≠ cS := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [hF.flt]; exact hN.noE i
  · intro i τ' cf' r' hi hph
    rw [hF.flt] at hi
    by_cases hij : i = j
    · subst hij; right; rw [(hF.out_eq hph).1, ho]
    · rw [hF.fph i hij] at hph; rw [hF.fpos]; exact hN.sLook i τ' cf' r' hi hph
  · intro i hi
    rw [hF.flt] at hi
    have hij := cys_ne hMS hi hS
    rw [elg_es_congr (by rw [hF.fpos]) (hF.fph i hij)]; exact hN.mStop i hi
  · intro i τ' cf' r' hi hph
    rw [hF.flt] at hi
    have hij := cys_ne hMS hi hS
    rw [hF.fph i hij] at hph; rw [hF.fpos, hF.flt]; exact hN.mLook i τ' cf' r' hi hph
  · rw [hF.flt, hF.fpos]; exact hN.ends

/-- An S robot that saw a single S point turns E there: gathering at that endpoint starts. -/
theorem cys_lookSE {n : ℕ} {A B : P} {g g' : NState n} {j : Fin n} {τ : ℝ}
    {cf : Fin n → P × Fin 3} {o : Fin 3 × P} (hC : ∀ i, CyC A B g i) (hN : CyN A B g)
    (hF : CysLook g g' j τ cf o) (hS : g.lt j = cS) (ho : o = (cE, g.pos j))
    (hall : ∀ k, g.lt k = cS → g.pos k = g.pos j) : CyG A B (g.pos j) g' := by
  have hMS : cM ≠ cS := by decide
  refine ⟨(hC j).sPos hS, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [hF.flt] at hi; rw [hF.fpos]; exact hall i hi
  · intro i hi; rw [hF.flt] at hi; exact absurd hi (hN.noE i)
  · intro i τ' cf' r' hi hph
    rw [hF.flt] at hi
    by_cases hij : i = j
    · subst hij; right; right; rw [(hF.out_eq hph).1, ho]
    · rw [hF.fph i hij] at hph
      rcases hN.sLook i τ' cf' r' hi hph with h | h
      · left; rw [h, hall i hi]
      · right; left; exact h
  · intro i τ' cf' r' hi hph
    rw [hF.flt] at hi
    have hij := cys_ne hMS hi hS
    rw [hF.fph i hij] at hph
    rcases (hN.mLook i τ' cf' r' hi hph).2 with h | ⟨-, h⟩
    · left; rw [h, hF.fpos]
    · exact absurd hS (h j)
  · exact ⟨j, Or.inr ⟨by rw [hF.flt]; exact hS, τ, cf, by rw [hF.fphj, ho]⟩⟩

/-- An M robot's Look stays put (S present) or turns E in place (no S): phase kept. -/
theorem cys_lookM {n : ℕ} {A B : P} {g g' : NState n} {j : Fin n} {τ : ℝ}
    {cf : Fin n → P × Fin 3} {o : Fin 3 × P} (hN : CyN A B g)
    (hF : CysLook g g' j τ cf o) (hM : g.lt j = cM)
    (hr : o = (cM, g.pos j) ∨ (o = (cE, g.pos j) ∧ ∀ k, g.lt k ≠ cS)) : CyN A B g' := by
  have hMS : cM ≠ cS := by decide
  have hcore : CyCore A B (g.pos j) := by rw [← elg_es_idle hF.fidle]; exact hN.mStop j hM
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [hF.flt]; exact hN.noE i
  · intro i τ' cf' r' hi hph
    rw [hF.flt] at hi
    have hij := cys_ne hMS.symm hi hM
    rw [hF.fph i hij] at hph; rw [hF.fpos]; exact hN.sLook i τ' cf' r' hi hph
  · intro i hi
    rw [hF.flt] at hi
    by_cases hij : i = j
    · subst hij
      rw [elg_es_looked hF.fphj, hF.fcf]
      rcases hr with h | ⟨h, -⟩ <;> simp only [h, elg_stop_self] <;> exact hcore
    · rw [elg_es_congr (by rw [hF.fpos]) (hF.fph i hij)]; exact hN.mStop i hi
  · intro i τ' cf' r' hi hph
    rw [hF.flt] at hi
    by_cases hij : i = j
    · subst hij
      rw [(hF.out_eq hph).1, hF.fpos, hF.flt]
      exact ⟨hcore, hr⟩
    · rw [hF.fph i hij] at hph; rw [hF.fpos, hF.flt]; exact hN.mLook i τ' cf' r' hi hph
  · rw [hF.flt, hF.fpos]; exact hN.ends

theorem cys_look {n : ℕ} {A B : P} (hAB : A ≠ B) {g g' : NState n} {j : Fin n} {τ : ℝ}
    {cf : Fin n → P × Fin 3} {o : Fin 3 × P} (hC : ∀ i, CyC A B g i) (hN : CyN A B g)
    (hF : CysLook g g' j τ cf o) (hb : ∃ b, Out4 (eventSupport g) (g.pos j) (g.lt j) b o) :
    (∀ i, CyC A B g' i) ∧ (CyN A B g' ∨ CyG A B A g' ∨ CyG A B B g' ∨ CyE A B g') := by
  obtain ⟨b, hb⟩ := hb
  have ho := cyc_outN hAB hC hN j b o hb
  rcases cyo_noE (fun ⟨k, hk⟩ => hN.noE k hk) j with hS | hM
  · rcases ho.1 hS with h | ⟨h, hall⟩
    · exact ⟨cys_lookC hC hN hF (by rw [h]; exact cys_cyM_mem A B),
        Or.inl (cys_lookSM hN hF hS h)⟩
    · refine ⟨cys_lookC hC hN hF (by rw [h]; exact (hC j).seg), ?_⟩
      have hG := cys_lookSE hC hN hF hS h hall
      rcases (hC j).sPos hS with hX | hX
      · rw [hX] at hG; exact Or.inr (Or.inl hG)
      · rw [hX] at hG; exact Or.inr (Or.inr (Or.inl hG))
  · have hr : o = (cM, g.pos j) ∨ (o = (cE, g.pos j) ∧ ∀ k, g.lt k ≠ cS) := by
      rcases ho.2 hM with ⟨-, h⟩ | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h2, h1⟩
    have ho2 : o.2 ∈ segment ℝ A B := by
      rcases hr with h | ⟨h, -⟩ <;> rw [h] <;> exact (hC j).seg
    exact ⟨cys_lookC hC hN hF ho2, Or.inl (cys_lookM hN hF hM hr)⟩

/-! ### A Compute of robot `j` -/

/-- The effect of a Compute of `j` holding the Look `(τ, cf, r)`. -/
structure CysComp {n : ℕ} (g g' : NState n) (j : Fin n) (τ : ℝ) (cf : Fin n → P × Fin 3)
    (r : Fin 3 × P) : Prop where
  fpos : g'.pos = g.pos
  fltj : g'.lt j = r.1
  flt : ∀ i, i ≠ j → g'.lt i = g.lt i
  fphj : g'.ph j = .moving (stopPoint (cf j).1 r.2 τ 1)
  fph : ∀ i, i ≠ j → g'.ph i = g.ph i
  flook : g.ph j = .looked τ cf r

theorem cys_compC {n : ℕ} {A B : P} {g g' : NState n} {j : Fin n} {τ : ℝ}
    {cf : Fin n → P × Fin 3} {r : Fin 3 × P} (hC : ∀ i, CyC A B g i) (hN : CyN A B g)
    (hF : CysComp g g' j τ cf r) (hr2 : r.2 ∈ segment ℝ A B)
    (hrS : r.1 = cS → g.lt j = cS ∧ r.2 = g.pos j) (hrE : r.1 = cE → r.2 = g.pos j) :
    ∀ i, CyC A B g' i := by
  have hcf : (cf j).1 = g.pos j := (hC j).snap τ cf r hF.flook
  intro i
  by_cases hij : i = j
  · subst hij
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hF.fpos]; exact (hC i).seg
    · rw [elg_es_moving hF.fphj, hcf]; exact cys_stop_seg (hC i).seg hr2 τ
    · intro τ' cf' r' h; rw [hF.fphj] at h; cases h
    · intro h; rw [hF.fltj] at h; rw [hF.fpos]; exact (hC i).sPos (hrS h).1
    · intro h y h2
      rw [hF.fltj] at h
      rw [hF.fphj, NPhase.moving.injEq] at h2
      rw [← h2, hcf, (hrS h).2, elg_stop_self, hF.fpos]
    · intro h
      rw [hF.fltj] at h
      simp only [Stationary, hF.fphj]
      rw [hcf, hrE h, elg_stop_self, hF.fpos]
    · intro _ τ' cf' r' h; rw [hF.fphj] at h; cases h
  · exact cys_frame (hC i) (hN.noE i) (by rw [hF.fpos]) (hF.flt i hij) (hF.fph i hij)

/-- A Compute that does not produce E keeps the S-to-M phase. -/
theorem cys_compN {n : ℕ} {A B : P} {g g' : NState n} {j : Fin n} {τ : ℝ}
    {cf : Fin n → P × Fin 3} {r : Fin 3 × P} (hC : ∀ i, CyC A B g i) (hN : CyN A B g)
    (hF : CysComp g g' j τ cf r) (hrE : r.1 ≠ cE) (hrS : r.1 = cS → g.lt j = cS)
    (hrM : r.1 = cM → CyCore A B (stopPoint (g.pos j) r.2 τ 1)) : CyN A B g' := by
  have hcf : (cf j).1 = g.pos j := (hC j).snap τ cf r hF.flook
  have hlt : ∀ k, g'.lt k = cS → g.lt k = cS := by
    intro k hk
    by_cases hkj : k = j
    · subst hkj; rw [hF.fltj] at hk; exact hrS hk
    · rw [hF.flt k hkj] at hk; exact hk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hij : i = j
    · subst hij; rw [hF.fltj]; exact hrE
    · rw [hF.flt i hij]; exact hN.noE i
  · intro i τ' cf' r' hi hph
    by_cases hij : i = j
    · subst hij; rw [hF.fphj] at hph; cases hph
    · rw [hF.fph i hij] at hph; rw [hF.flt i hij] at hi; rw [hF.fpos]
      exact hN.sLook i τ' cf' r' hi hph
  · intro i hi
    by_cases hij : i = j
    · subst hij; rw [hF.fltj] at hi; rw [elg_es_moving hF.fphj, hcf]; exact hrM hi
    · rw [hF.flt i hij] at hi
      rw [elg_es_congr (by rw [hF.fpos]) (hF.fph i hij)]; exact hN.mStop i hi
  · intro i τ' cf' r' hi hph
    by_cases hij : i = j
    · subst hij; rw [hF.fphj] at hph; cases hph
    · rw [hF.fph i hij] at hph; rw [hF.flt i hij] at hi; rw [hF.fpos]
      obtain ⟨hc, hor⟩ := hN.mLook i τ' cf' r' hi hph
      refine ⟨hc, ?_⟩
      rcases hor with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, fun k hk => h2 k (hlt k hk)⟩
  · intro hall
    rw [hF.fpos]
    exact hN.ends fun k => hlt k (hall k)

/-- The Compute of an M robot holding `(E, pos)` (no S left) starts the M-to-E phase. -/
theorem cys_compE {n : ℕ} {A B : P} {g g' : NState n} {j : Fin n} {τ : ℝ}
    {cf : Fin n → P × Fin 3} {r : Fin 3 × P} (hN : CyN A B g)
    (hF : CysComp g g' j τ cf r) (hr : r = (cE, g.pos j)) (hcore : CyCore A B (g.pos j))
    (hnS : ∀ k, g.lt k ≠ cS) : CyE A B g' := by
  have hES : cE ≠ cS := by decide
  have hEM : cE ≠ cM := by decide
  refine ⟨?_, ?_, ?_, ?_, ⟨j, by simp only [hF.fltj, hr]⟩⟩
  · intro i
    by_cases hij : i = j
    · subst hij; rw [hF.fltj, hr]; exact hES
    · rw [hF.flt i hij]; exact hnS i
  · intro i hi
    by_cases hij : i = j
    · subst hij; rw [hF.fpos]; exact hcore
    · rw [hF.flt i hij] at hi; exact absurd hi (hN.noE i)
  · intro i hi
    by_cases hij : i = j
    · subst hij; rw [hF.fltj, hr] at hi; exact absurd hi hEM
    · rw [hF.flt i hij] at hi
      rw [elg_es_congr (by rw [hF.fpos]) (hF.fph i hij)]; exact hN.mStop i hi
  · intro i τ' cf' r' hi hph
    by_cases hij : i = j
    · subst hij; rw [hF.fphj] at hph; cases hph
    · rw [hF.fph i hij] at hph; rw [hF.flt i hij] at hi; rw [hF.fpos]
      obtain ⟨hc, hor⟩ := hN.mLook i τ' cf' r' hi hph
      rcases hor with h | ⟨h, -⟩
      · rw [h]; exact ⟨hc, hc, Or.inl rfl⟩
      · rw [h]; exact ⟨hc, hc, Or.inr ⟨rfl, rfl⟩⟩

theorem cys_comp {n : ℕ} {A B : P} (hAB : A ≠ B) {g g' : NState n} {j : Fin n} {τ : ℝ}
    {cf : Fin n → P × Fin 3} {r : Fin 3 × P} (hC : ∀ i, CyC A B g i) (hN : CyN A B g)
    (hF : CysComp g g' j τ cf r) :
    (∀ i, CyC A B g' i) ∧ (CyN A B g' ∨ CyG A B A g' ∨ CyG A B B g' ∨ CyE A B g') := by
  have hSM : cS ≠ cM := by decide
  have hSE : cS ≠ cE := by decide
  have hME : cM ≠ cE := by decide
  have hES : cE ≠ cS := by decide
  rcases cyo_noE (fun ⟨k, hk⟩ => hN.noE k hk) j with hS | hM
  · rcases hN.sLook j τ cf r hS hF.flook with hr | hr
    · subst hr
      exact ⟨cys_compC hC hN hF (hC j).seg (fun _ => ⟨hS, rfl⟩) (fun h => absurd h hSE),
        Or.inl (cys_compN hC hN hF hSE (fun _ => hS) (fun h => absurd h hSM))⟩
    · subst hr
      refine ⟨cys_compC hC hN hF (cys_cyM_mem A B) (fun h => absurd h hSM.symm)
        (fun h => absurd h hME), Or.inl (cys_compN hC hN hF hME (fun h => absurd h hSM.symm) ?_)⟩
      intro _
      rcases (hC j).sPos hS with h | h
      · rw [h]; exact (cyc_core_stop hAB τ).1
      · rw [h]; exact (cyc_core_stop hAB τ).2
  · obtain ⟨hcore, hor⟩ := hN.mLook j τ cf r hM hF.flook
    rcases hor with hr | ⟨hr, hnS⟩
    · subst hr
      refine ⟨cys_compC hC hN hF (hC j).seg (fun h => absurd h hSM.symm) (fun h => absurd h hME),
        Or.inl (cys_compN hC hN hF hME (fun h => absurd h hSM.symm) ?_)⟩
      intro _
      show CyCore A B (stopPoint (g.pos j) (g.pos j) τ 1)
      rw [elg_stop_self]; exact hcore
    · subst hr
      exact ⟨cys_compC hC hN hF (hC j).seg (fun h => absurd h hES) (fun _ => rfl),
        Or.inr (Or.inr (Or.inr (cys_compE hN hF rfl hcore hnS)))⟩

/-! ### A Progress or an Arrive of robot `j` -/

/-- The effect of a Progress or an Arrive of `j` moving to `y`. -/
structure CysMove {n : ℕ} (g g' : NState n) (j : Fin n) (y : P) : Prop where
  fmov : g.ph j = .moving y
  fposj : g'.pos j ∈ segment ℝ (g.pos j) y
  fposi : ∀ i, i ≠ j → g'.pos i = g.pos i
  flt : g'.lt = g.lt
  fph : ∀ i, i ≠ j → g'.ph i = g.ph i
  fphj : g'.ph j = .moving y ∨ (g'.ph j = .idle ∧ g'.pos j = y)

theorem cys_move {n : ℕ} {A B : P} {g g' : NState n} {j : Fin n} {y : P}
    (hC : ∀ i, CyC A B g i) (hN : CyN A B g) (hF : CysMove g g' j y) :
    (∀ i, CyC A B g' i) ∧ (CyN A B g' ∨ CyG A B A g' ∨ CyG A B B g' ∨ CyE A B g') := by
  have hy : eventStop g j = y := elg_es_moving hF.fmov
  have hyAB : y ∈ segment ℝ A B := by rw [← hy]; exact (hC j).stopSeg
  have hy' : eventStop g' j = y := by
    rcases hF.fphj with h | ⟨h, h2⟩
    · exact elg_es_moving h
    · rw [elg_es_idle h, h2]
  have hSp : g.lt j = cS → g'.pos j = g.pos j := by
    intro h
    have h1 := hF.fposj
    rw [(hC j).sMove h y hF.fmov, segment_same] at h1
    exact Set.mem_singleton_iff.1 h1
  have hnl : ∀ τ cf r, g'.ph j ≠ .looked τ cf r := by
    intro τ cf r h
    rcases hF.fphj with h2 | ⟨h2, -⟩ <;> rw [h2] at h <;> cases h
  have hpos : ∀ i, g.lt i = cS → g'.pos i = g.pos i := by
    intro i hi
    by_cases hij : i = j
    · subst hij; exact hSp hi
    · exact hF.fposi i hij
  refine ⟨fun i => ?_, Or.inl ?_⟩
  · by_cases hij : i = j
    · subst hij
      refine ⟨(convex_segment (𝕜 := ℝ) A B).segment_subset (hC i).seg hyAB hF.fposj,
        by rw [hy']; exact hyAB, fun τ cf r h => absurd h (hnl τ cf r), ?_, ?_, ?_, ?_⟩
      · intro h; rw [hF.flt] at h; rw [hSp h]; exact (hC i).sPos h
      · intro h y' h2
        rw [hF.flt] at h
        rcases hF.fphj with h3 | ⟨h3, -⟩
        · rw [h3, NPhase.moving.injEq] at h2
          rw [← h2, hSp h]; exact (hC i).sMove h y hF.fmov
        · rw [h3] at h2; cases h2
      · intro h; rw [hF.flt] at h; exact absurd h (hN.noE i)
      · intro h; rw [hF.flt] at h; exact absurd h (hN.noE i)
    · exact cys_frame (hC i) (hN.noE i) (hF.fposi i hij) (by rw [hF.flt]) (hF.fph i hij)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i; rw [hF.flt]; exact hN.noE i
    · intro i τ cf r hi hph
      rw [hF.flt] at hi
      by_cases hij : i = j
      · subst hij; exact absurd hph (hnl τ cf r)
      · rw [hF.fph i hij] at hph; rw [hF.fposi i hij]; exact hN.sLook i τ cf r hi hph
    · intro i hi
      rw [hF.flt] at hi
      by_cases hij : i = j
      · subst hij; rw [hy', ← hy]; exact hN.mStop i hi
      · rw [elg_es_congr (hF.fposi i hij) (hF.fph i hij)]; exact hN.mStop i hi
    · intro i τ cf r hi hph
      rw [hF.flt] at hi
      by_cases hij : i = j
      · subst hij; exact absurd hph (hnl τ cf r)
      · rw [hF.fph i hij] at hph; rw [hF.fposi i hij, hF.flt]; exact hN.mLook i τ cf r hi hph
    · intro hall
      rw [hF.flt] at hall
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hN.ends hall
      exact ⟨⟨a, (hpos a (hall a)).trans ha⟩, ⟨b, (hpos b (hall b)).trans hb⟩⟩

/-- One event of the S-to-M phase keeps it, or starts gathering at an endpoint, or the
M-to-E phase. -/
theorem cyc_stepN {n : ℕ} {A B : P} (hAB : A ≠ B) {g : NState n} {tr : Fin n → ℝ}
    {out : Fin n → Fin 3 × P} {e : Ev n P}
    (hC : ∀ i, CyC A B g i) (hN : CyN A B g) (hL : CyLegal g out e) :
    (∀ i, CyC A B (eventStep g tr out e) i) ∧
      (CyN A B (eventStep g tr out e) ∨ CyG A B A (eventStep g tr out e) ∨
        CyG A B B (eventStep g tr out e) ∨ CyE A B (eventStep g tr out e)) := by
  cases e with
  | idle =>
    have hs : eventStep g tr out .idle = g := rfl
    rw [hs]; exact ⟨hC, Or.inl hN⟩
  | look j =>
    rcases hph : g.ph j with _ | ⟨_, _, _⟩ | _
    · have hs : eventStep g tr out (.look j) =
          { g with ph := Function.update g.ph j (.looked (tr j) (eventSnap g) (out j)) } := by
        simp only [eventStep, hph]
      rw [hs]
      exact cys_look hAB hC hN ⟨rfl, rfl, Function.update_self _ _ _, rfl,
        fun i h => Function.update_of_ne h _ _, hph⟩ (hL j rfl hph)
    · have hs : eventStep g tr out (.look j) = g := by simp only [eventStep, hph]
      rw [hs]; exact ⟨hC, Or.inl hN⟩
    · have hs : eventStep g tr out (.look j) = g := by simp only [eventStep, hph]
      rw [hs]; exact ⟨hC, Or.inl hN⟩
  | compute j =>
    rcases hph : g.ph j with _ | ⟨τ, cf, r⟩ | _
    · have hs : eventStep g tr out (.compute j) = g := by simp only [eventStep, hph]
      rw [hs]; exact ⟨hC, Or.inl hN⟩
    · have hs : eventStep g tr out (.compute j) =
          { g with lt := Function.update g.lt j r.1,
                   ph := Function.update g.ph j (.moving (stopPoint (cf j).1 r.2 τ 1)) } := by
        simp only [eventStep, hph]
      rw [hs]
      exact cys_comp hAB hC hN ⟨rfl, Function.update_self _ _ _,
        fun i h => Function.update_of_ne h _ _, Function.update_self _ _ _,
        fun i h => Function.update_of_ne h _ _, hph⟩
    · have hs : eventStep g tr out (.compute j) = g := by simp only [eventStep, hph]
      rw [hs]; exact ⟨hC, Or.inl hN⟩
  | progress j q =>
    rcases hph : g.ph j with _ | ⟨_, _, _⟩ | y
    · have hs : eventStep g tr out (.progress j q) = g := by simp only [eventStep, hph]
      rw [hs]; exact ⟨hC, Or.inl hN⟩
    · have hs : eventStep g tr out (.progress j q) = g := by simp only [eventStep, hph]
      rw [hs]; exact ⟨hC, Or.inl hN⟩
    · by_cases hq : q ∈ segment ℝ (g.pos j) y
      · have hs : eventStep g tr out (.progress j q) =
            { g with pos := Function.update g.pos j q } := by
          simp only [eventStep, hph, hq, ↓reduceIte]
        rw [hs]
        refine cys_move hC hN ⟨hph, ?_, fun i h => Function.update_of_ne h _ _, rfl,
          fun i _ => rfl, Or.inl hph⟩
        show Function.update g.pos j q j ∈ segment ℝ (g.pos j) y
        rw [Function.update_self]; exact hq
      · have hs : eventStep g tr out (.progress j q) = g := by
          simp only [eventStep, hph, hq, ↓reduceIte]
        rw [hs]; exact ⟨hC, Or.inl hN⟩
  | arrive j =>
    rcases hph : g.ph j with _ | ⟨_, _, _⟩ | y
    · have hs : eventStep g tr out (.arrive j) = g := by simp only [eventStep, hph]
      rw [hs]; exact ⟨hC, Or.inl hN⟩
    · have hs : eventStep g tr out (.arrive j) = g := by simp only [eventStep, hph]
      rw [hs]; exact ⟨hC, Or.inl hN⟩
    · have hs : eventStep g tr out (.arrive j) =
          { g with pos := Function.update g.pos j y, ph := Function.update g.ph j .idle } := by
        simp only [eventStep, hph]
      rw [hs]
      refine cys_move hC hN ⟨hph, ?_, fun i h => Function.update_of_ne h _ _, rfl,
        fun i h => Function.update_of_ne h _ _,
        Or.inr ⟨Function.update_self _ _ _, Function.update_self _ _ _⟩⟩
      show Function.update g.pos j y j ∈ segment ℝ (g.pos j) y
      rw [Function.update_self]; exact right_mem_segment ℝ _ _

end MobilityMatters.Survey.Gathering.NakaiN
