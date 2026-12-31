module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventLineCycleOut

@[expose] public section

/-!
# Clean midpoint cycle: one event while gathering at an end or in the M-to-E phase

| Source | Lean name | Status |
| --- | --- | --- |
| Nakai et al. (2021), Algorithm 5, pp. 23–24; Lemma 16, pp. 25–28 | `cyc_stepG`, `cyc_stepE` | PROVED |

Both steps case on the five ways one event changes a robot (`elg_r_step`). The shared lemma
`cyg_robot` keeps the per-robot facts `CyC`; the mode-specific lemmas `cyg_G_robot`,
`cyg_E_robot` keep the rest of `CyG` resp. `CyE`, and `cyg_G_mark`, `cyg_E_some` keep the
mark resp. the existence of an E robot.
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open Nakai (cS cM cE)

/-! ## Helpers (prefix `cyg_`) -/

theorem cyg_SM : cS ≠ cM := by decide
theorem cyg_SE : cS ≠ cE := by decide
theorem cyg_ME : cM ≠ cE := by decide

theorem cyg_st_idle {n : ℕ} {g : NState n} {i : Fin n} (h : g.ph i = .idle) :
    Stationary g i := by
  simp [Stationary, h]

theorem cyg_st_look {n : ℕ} {g : NState n} {i : Fin n} {τ : ℝ} {cf : Fin n → P × Fin 3}
    {r : Fin 3 × P} (h : g.ph i = .looked τ cf r) :
    Stationary g i ↔ ((cf i).1 = g.pos i ∧ r.2 = g.pos i) := by
  simp [Stationary, h]

theorem cyg_st_mov {n : ℕ} {g : NState n} {i : Fin n} {y : P} (h : g.ph i = .moving y) :
    Stationary g i ↔ y = g.pos i := by
  simp [Stationary, h]

theorem cyg_st_congr {n : ℕ} {g g' : NState n} {i : Fin n} (hp : g'.pos i = g.pos i)
    (hph : g'.ph i = g.ph i) (h : Stationary g i) : Stationary g' i := by
  cases hq : g.ph i with
  | idle => exact cyg_st_idle (hph.trans hq)
  | looked τ cf r =>
    have h1 := (cyg_st_look hq).1 h
    exact (cyg_st_look (hph.trans hq)).2 (by rw [hp]; exact h1)
  | moving y =>
    have h1 := (cyg_st_mov hq).1 h
    exact (cyg_st_mov (hph.trans hq)).2 (by rw [hp]; exact h1)

theorem cyg_seg_sub {A B p q x : P} (hp : p ∈ segment ℝ A B) (hq : q ∈ segment ℝ A B)
    (hx : x ∈ segment ℝ p q) : x ∈ segment ℝ A B :=
  (convex_segment A B).segment_subset hp hq hx

theorem cyg_prog_pos {p q y : P} (hy : y = p) (hq : q ∈ segment ℝ p y) : q = p := by
  rw [hy, segment_same] at hq
  exact hq

theorem cyg_mid_seg (A B : P) : cyM A B ∈ segment ℝ A B := by
  refine ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [cyM]
  module

theorem cyg_core_seg {A B x : P} (h : CyCore A B x) : x ∈ segment ℝ A B := by
  have hf0 : 0 ≤ cyFrac A B := le_min (inv_nonneg.2 dist_nonneg) (by norm_num)
  have hf1 : cyFrac A B ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have h1 : cyK1 A B ∈ segment ℝ A B := by
    rw [segment_eq_image']
    exact ⟨cyFrac A B, ⟨hf0, hf1⟩, rfl⟩
  have h2 : cyK2 A B ∈ segment ℝ A B := by
    rw [segment_symm, segment_eq_image']
    exact ⟨cyFrac A B, ⟨hf0, hf1⟩, rfl⟩
  exact (convex_segment A B).segment_subset h1 h2 h

theorem cyg_core_conv {A B p q x : P} (hp : CyCore A B p) (hq : CyCore A B q)
    (hx : x ∈ segment ℝ p q) : CyCore A B x :=
  (convex_segment (cyK1 A B) (cyK2 A B)).segment_subset hp hq hx

theorem cyg_X_seg {n : ℕ} {A B X : P} {g : NState n} (hG : CyG A B X g) :
    X ∈ segment ℝ A B := by
  rcases hG.endpt with h | h
  · rw [h]; exact left_mem_segment ℝ A B
  · rw [h]; exact right_mem_segment ℝ A B

/-- `CyC` is kept by one event, given the facts about a Look outcome and a held outcome. -/
theorem cyg_robot {n : ℕ} {A B : P} {g g' : NState n} {tr : Fin n → ℝ}
    {out : Fin n → Fin 3 × P} {e : Ev n P} {i : Fin n} (hR : ElgR g g' tr out e i)
    (hC : CyC A B g i)
    (hlook : e = .look i → g.ph i = .idle →
      (out i).2 ∈ segment ℝ A B ∧ (g.lt i = cE → (out i).1 = cE ∧ (out i).2 = g.pos i))
    (hheld : ∀ τ cf r, g.ph i = .looked τ cf r →
      r.2 ∈ segment ℝ A B ∧ (r.1 = cS → r.2 = g.pos i ∧ (g.pos i = A ∨ g.pos i = B)) ∧
        (r.1 = cE → r.2 = g.pos i)) :
    CyC A B g' i := by
  rcases hR with ⟨hp, hl, hph⟩ | ⟨he, hid, hp, hl, cf, hcf, hph⟩ |
    ⟨τ, cf, r, hph, hp, hl, hph'⟩ | ⟨y, hph, hp, hl, hph'⟩ | ⟨y, hph, hp, hl, hph'⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hp]; exact hC.seg
    · rw [elg_es_congr hp hph]; exact hC.stopSeg
    · intro τ cf r h; rw [hph] at h; rw [hp]; exact hC.snap τ cf r h
    · intro h; rw [hl] at h; rw [hp]; exact hC.sPos h
    · intro h y h'; rw [hl] at h; rw [hph] at h'; rw [hp]; exact hC.sMove h y h'
    · intro h; rw [hl] at h; exact cyg_st_congr hp hph (hC.eStat h)
    · intro h τ cf r h'; rw [hl] at h; rw [hph] at h'; exact hC.eLook h τ cf r h'
  · obtain ⟨hoseg, hoE⟩ := hlook he hid
    have h1 : (cf i).1 ∈ segment ℝ A B := by rw [hcf]; exact hC.seg
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hp]; exact hC.seg
    · rw [elg_es_looked hph]; exact cyg_seg_sub h1 hoseg (stopPoint_mem_segment _ _ _ _)
    · intro τ' cf' r' h'
      rw [hph] at h'
      obtain ⟨-, rfl, -⟩ := NPhase.looked.inj h'
      rw [hp]; exact hcf
    · intro h; rw [hl] at h; rw [hp]; exact hC.sPos h
    · intro h y h'; rw [hph] at h'; cases h'
    · intro h; rw [hl] at h
      exact (cyg_st_look hph).2 ⟨by rw [hp]; exact hcf, by rw [hp]; exact (hoE h).2⟩
    · intro h τ' cf' r' h'; rw [hl] at h; rw [hph] at h'
      obtain ⟨-, -, rfl⟩ := NPhase.looked.inj h'
      exact (hoE h).1
  · obtain ⟨hr1, hr2, hr3⟩ := hheld τ cf r hph
    have hcf := hC.snap τ cf r hph
    have h1 : (cf i).1 ∈ segment ℝ A B := by rw [hcf]; exact hC.seg
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hp]; exact hC.seg
    · rw [elg_es_moving hph']; exact cyg_seg_sub h1 hr1 (stopPoint_mem_segment _ _ _ _)
    · intro τ' cf' r' h'; rw [hph'] at h'; cases h'
    · intro h; rw [hl] at h; rw [hp]; exact (hr2 h).2
    · intro h y' h'; rw [hl] at h; rw [hph'] at h'
      have hy := NPhase.moving.inj h'
      rw [← hy, hcf, hp, (hr2 h).1]
      exact elg_stop_self _ _ _
    · intro h; rw [hl] at h
      refine (cyg_st_mov hph').2 ?_
      rw [hcf, hp, hr3 h]
      exact elg_stop_self _ _ _
    · intro h τ' cf' r' h'; rw [hph'] at h'; cases h'
  · have hys : eventStop g i = y := elg_es_moving hph
    have hy_seg : y ∈ segment ℝ A B := by
      have := hC.stopSeg
      rwa [hys] at this
    have hpp : y = g.pos i → g'.pos i = g.pos i := fun hy => cyg_prog_pos hy hp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact cyg_seg_sub hC.seg hy_seg hp
    · rw [elg_es_moving hph']; exact hy_seg
    · intro τ' cf' r' h'; rw [hph'] at h'; cases h'
    · intro h; rw [hl] at h
      have hy := hC.sMove h y hph
      rw [hpp hy]; exact hC.sPos h
    · intro h y' h'; rw [hl] at h; rw [hph'] at h'
      have hy := hC.sMove h y hph
      have h2 := NPhase.moving.inj h'
      rw [← h2, hy, hpp hy]
    · intro h; rw [hl] at h
      have hy := (cyg_st_mov hph).1 (hC.eStat h)
      exact (cyg_st_mov hph').2 (by rw [hpp hy]; exact hy)
    · intro h τ' cf' r' h'; rw [hph'] at h'; cases h'
  · have hys : eventStop g i = y := elg_es_moving hph
    have hy_seg : y ∈ segment ℝ A B := by
      have := hC.stopSeg
      rwa [hys] at this
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hp]; exact hy_seg
    · rw [elg_es_idle hph', hp]; exact hy_seg
    · intro τ' cf' r' h'; rw [hph'] at h'; cases h'
    · intro h; rw [hl] at h
      have hy := hC.sMove h y hph
      rw [hp, hy]; exact hC.sPos h
    · intro h y' h'; rw [hph'] at h'; cases h'
    · intro h; exact cyg_st_idle hph'
    · intro h τ' cf' r' h'; rw [hph'] at h'; cases h'

/-! ## Gathering at the endpoint -/

/-- Held outcomes while gathering at `X`. -/
theorem cyg_heldG {n : ℕ} {A B X : P} {g : NState n} (hC : ∀ i, CyC A B g i)
    (hG : CyG A B X g) (i : Fin n) : ∀ τ cf r, g.ph i = .looked τ cf r →
    r.2 ∈ segment ℝ A B ∧ (r.1 = cS → r.2 = g.pos i ∧ g.pos i = X) ∧
      (r.1 = cE → r.2 = g.pos i ∧ g.pos i = X) := by
  have hxAB := cyg_X_seg hG
  intro τ cf r hph
  rcases cyo_fin3 (g.lt i) with h1 | h1 | h1
  · have hpos := hG.sAt i h1
    rcases hG.sLook i τ cf r h1 hph with rfl | rfl | rfl
    · exact ⟨hxAB, fun _ => ⟨hpos.symm, hpos⟩, fun hc => absurd hc cyg_SE⟩
    · exact ⟨cyg_mid_seg A B, fun hc => absurd hc cyg_SM.symm, fun hc => absurd hc cyg_ME⟩
    · exact ⟨hxAB, fun hc => absurd hc cyg_SE.symm, fun _ => ⟨hpos.symm, hpos⟩⟩
  · rcases hG.mLook i τ cf r h1 hph with rfl | rfl | ⟨rfl, hpX⟩
    · exact ⟨(hC i).seg, fun hc => absurd hc cyg_SM.symm, fun hc => absurd hc cyg_ME⟩
    · exact ⟨hxAB, fun hc => absurd hc cyg_SM.symm, fun hc => absurd hc cyg_ME⟩
    · exact ⟨hxAB, fun hc => absurd hc cyg_SE.symm, fun _ => ⟨hpX.symm, hpX⟩⟩
  · have hr1 := (hC i).eLook h1 τ cf r hph
    have hst := (cyg_st_look hph).1 ((hC i).eStat h1)
    have hpos := hG.eAt i h1
    exact ⟨by rw [hst.2]; exact (hC i).seg,
      fun hc => absurd (hc.symm.trans hr1) cyg_SE, fun _ => ⟨hst.2, hpos⟩⟩

/-- Legal Look outcomes while gathering at `X`. -/
theorem cyg_G_out {n : ℕ} {A B X : P} (hAB : A ≠ B) {g : NState n} (hC : ∀ i, CyC A B g i)
    (hG : CyG A B X g) (i : Fin n) (b : Bool) (r : Fin 3 × P)
    (h : Out4 (eventSupport g) (g.pos i) (g.lt i) b r) :
    r.2 ∈ segment ℝ A B ∧ (g.lt i = cE → r.1 = cE ∧ r.2 = g.pos i) ∧
    (g.lt i = cS → r = (cS, X) ∨ r = (cE, X)) ∧
    (g.lt i = cM → r = (cM, g.pos i) ∨ r = (cM, X) ∨ (r = (cE, X) ∧ g.pos i = X)) := by
  have hxAB := cyg_X_seg hG
  obtain ⟨o1, o2, o3⟩ := cyc_outG hAB hC hG i b r h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases cyo_fin3 (g.lt i) with h1 | h1 | h1
    · rcases o1 h1 with h2 | ⟨h2, -⟩
      · rw [h2]; exact hxAB
      · rw [h2]; exact hxAB
    · rcases o2 h1 with ⟨h2, -⟩ | h2 | ⟨h2, -⟩
      · rw [h2]; exact hxAB
      · rw [h2]; exact hxAB
      · rw [h2]; exact (hC i).seg
    · rw [o3 h1]; exact hxAB
  · intro h1
    have hr := o3 h1
    exact ⟨congrArg Prod.fst hr, (congrArg Prod.snd hr).trans (hG.eAt i h1).symm⟩
  · intro h1
    rcases o1 h1 with h2 | ⟨h2, -⟩
    · exact Or.inr h2
    · exact Or.inl h2
  · intro h1
    rcases o2 h1 with ⟨h2, h3⟩ | h2 | ⟨h2, -⟩
    · exact Or.inr (Or.inr ⟨h2, h3⟩)
    · exact Or.inr (Or.inl h2)
    · exact Or.inl h2

theorem cyg_G_robot {n : ℕ} {A B X : P} (hAB : A ≠ B) {g g' : NState n} {tr : Fin n → ℝ}
    {out : Fin n → Fin 3 × P} {e : Ev n P} (hC : ∀ i, CyC A B g i) (hG : CyG A B X g)
    (hL : CyLegal g out e) (i : Fin n) (hR : ElgR g g' tr out e i) :
    CyC A B g' i ∧ (g'.lt i = cS → g'.pos i = X) ∧ (g'.lt i = cE → g'.pos i = X) ∧
    (∀ τ cf r, g'.lt i = cS → g'.ph i = .looked τ cf r →
      r = (cS, X) ∨ r = (cM, cyM A B) ∨ r = (cE, X)) ∧
    (∀ τ cf r, g'.lt i = cM → g'.ph i = .looked τ cf r →
      r = (cM, g'.pos i) ∨ r = (cM, X) ∨ (r = (cE, X) ∧ g'.pos i = X)) := by
  have hheld := cyg_heldG hC hG i
  have hCi : CyC A B g' i := by
    refine cyg_robot hR (hC i) ?_ ?_
    · intro he hid
      obtain ⟨b, hb⟩ := hL i he hid
      obtain ⟨s1, s2, -, -⟩ := cyg_G_out hAB hC hG i b (out i) hb
      exact ⟨s1, s2⟩
    · intro τ cf r hph
      obtain ⟨a1, a2, a3⟩ := hheld τ cf r hph
      exact ⟨a1, fun hc => ⟨(a2 hc).1, by rw [(a2 hc).2]; exact hG.endpt⟩, fun hc => (a3 hc).1⟩
  refine ⟨hCi, ?_⟩
  rcases hR with ⟨hp, hl, hph⟩ | ⟨he, hid, hp, hl, cf, hcf, hph⟩ |
    ⟨τ, cf, r, hph, hp, hl, hph'⟩ | ⟨y, hph, hp, hl, hph'⟩ | ⟨y, hph, hp, hl, hph'⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; rw [hl] at h; rw [hp]; exact hG.sAt i h
    · intro h; rw [hl] at h; rw [hp]; exact hG.eAt i h
    · intro τ cf r h h'; rw [hl] at h; rw [hph] at h'; exact hG.sLook i τ cf r h h'
    · intro τ cf r h h'; rw [hl] at h; rw [hph] at h'; rw [hp]
      exact hG.mLook i τ cf r h h'
  · obtain ⟨b, hb⟩ := hL i he hid
    obtain ⟨-, -, s3, s4⟩ := cyg_G_out hAB hC hG i b (out i) hb
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; rw [hl] at h; rw [hp]; exact hG.sAt i h
    · intro h; rw [hl] at h; rw [hp]; exact hG.eAt i h
    · intro τ' cf' r' h h'
      rw [hl] at h; rw [hph] at h'
      obtain ⟨-, -, rfl⟩ := NPhase.looked.inj h'
      rcases s3 h with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inr h2)
    · intro τ' cf' r' h h'
      rw [hl] at h; rw [hph] at h'
      obtain ⟨-, -, rfl⟩ := NPhase.looked.inj h'
      rw [hp]; exact s4 h
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; rw [hl] at h; rw [hp]; exact ((hheld τ cf r hph).2.1 h).2
    · intro h; rw [hl] at h; rw [hp]; exact ((hheld τ cf r hph).2.2 h).2
    · intro τ' cf' r' _ h'; rw [hph'] at h'; cases h'
    · intro τ' cf' r' _ h'; rw [hph'] at h'; cases h'
  · have hpp : y = g.pos i → g'.pos i = g.pos i := fun hy => cyg_prog_pos hy hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; rw [hl] at h
      have hy := (hC i).sMove h y hph
      rw [hpp hy]; exact hG.sAt i h
    · intro h; rw [hl] at h
      have hy := (cyg_st_mov hph).1 ((hC i).eStat h)
      rw [hpp hy]; exact hG.eAt i h
    · intro τ' cf' r' _ h'; rw [hph'] at h'; cases h'
    · intro τ' cf' r' _ h'; rw [hph'] at h'; cases h'
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; rw [hl] at h
      have hy := (hC i).sMove h y hph
      rw [hp, hy]; exact hG.sAt i h
    · intro h; rw [hl] at h
      have hy := (cyg_st_mov hph).1 ((hC i).eStat h)
      rw [hp, hy]; exact hG.eAt i h
    · intro τ' cf' r' _ h'; rw [hph'] at h'; cases h'
    · intro τ' cf' r' _ h'; rw [hph'] at h'; cases h'

/-- The mark of the gathering phase persists. -/
theorem cyg_G_mark {n : ℕ} {A B X : P} {g g' : NState n} {tr : Fin n → ℝ}
    {out : Fin n → Fin 3 × P} {e : Ev n P} (hC : ∀ i, CyC A B g i) (hG : CyG A B X g)
    (hR : ∀ i, ElgR g g' tr out e i) :
    ∃ j, g'.lt j = cE ∨ (g'.lt j = cS ∧ ∃ τ cf, g'.ph j = .looked τ cf (cE, X)) := by
  obtain ⟨j, hj⟩ := hG.mark
  refine ⟨j, ?_⟩
  rcases hj with hjE | ⟨hjS, τ0, cf0, hph0⟩
  · left
    rcases hR j with ⟨_, hl, _⟩ | ⟨_, _, _, hl, _⟩ | ⟨τ, cf, r, hph, _, hl, _⟩ |
      ⟨y, _, _, hl, _⟩ | ⟨y, _, _, hl, _⟩
    · rw [hl]; exact hjE
    · rw [hl]; exact hjE
    · rw [hl]; exact (hC j).eLook hjE τ cf r hph
    · rw [hl]; exact hjE
    · rw [hl]; exact hjE
  · rcases hR j with ⟨_, hl, hph⟩ | ⟨_, hid, _, hl, _⟩ | ⟨τ, cf, r, hph, _, hl, _⟩ |
      ⟨y, hph, _, hl, _⟩ | ⟨y, hph, _, hl, _⟩
    · right
      exact ⟨by rw [hl]; exact hjS, τ0, cf0, by rw [hph]; exact hph0⟩
    · rw [hph0] at hid; cases hid
    · left
      have h1 := hph.symm.trans hph0
      obtain ⟨-, -, hr⟩ := NPhase.looked.inj h1
      exact hl.trans (congrArg Prod.fst hr)
    · have h1 := hph.symm.trans hph0; cases h1
    · have h1 := hph.symm.trans hph0; cases h1

/-- One event keeps gathering at the endpoint `X`. -/
theorem cyc_stepG {n : ℕ} {A B X : P} (hAB : A ≠ B) {g : NState n} {tr : Fin n → ℝ}
    {out : Fin n → Fin 3 × P} {e : Ev n P}
    (hC : ∀ i, CyC A B g i) (hG : CyG A B X g) (hL : CyLegal g out e) :
    (∀ i, CyC A B (eventStep g tr out e) i) ∧ CyG A B X (eventStep g tr out e) := by
  have hR : ∀ i, ElgR g (eventStep g tr out e) tr out e i := fun i => elg_r_step g tr out e i
  have hall := fun i => cyg_G_robot hAB hC hG hL i (hR i)
  exact ⟨fun i => (hall i).1, hG.endpt, fun i => (hall i).2.1, fun i => (hall i).2.2.1,
    fun i τ cf r => (hall i).2.2.2.1 τ cf r, fun i τ cf r => (hall i).2.2.2.2 τ cf r,
    cyg_G_mark hC hG hR⟩

/-! ## The M-to-E phase -/

/-- Held outcomes in the M-to-E phase. -/
theorem cyg_heldE {n : ℕ} {A B : P} {g : NState n} (hC : ∀ i, CyC A B g i) (hE : CyE A B g)
    (i : Fin n) : ∀ τ cf r, g.ph i = .looked τ cf r →
    r.1 ≠ cS ∧ CyCore A B r.2 ∧ (r.1 = cE → r.2 = g.pos i) ∧ CyCore A B (g.pos i) := by
  intro τ cf r hph
  rcases cyo_fin3 (g.lt i) with h1 | h1 | h1
  · exact absurd h1 (hE.noS i)
  · obtain ⟨hp, hr, hor⟩ := hE.mLook i τ cf r h1 hph
    rcases hor with h2 | ⟨h2, h3⟩
    · exact ⟨fun hc => cyg_SM (hc.symm.trans h2), hr,
        fun hc => absurd (h2.symm.trans hc) cyg_ME, hp⟩
    · exact ⟨fun hc => cyg_SE (hc.symm.trans h2), hr, fun _ => h3, hp⟩
  · have hr1 := (hC i).eLook h1 τ cf r hph
    have hst := (cyg_st_look hph).1 ((hC i).eStat h1)
    have hcp := hE.eCore i h1
    exact ⟨fun hc => cyg_SE (hc.symm.trans hr1), by rw [hst.2]; exact hcp,
      fun _ => hst.2, hcp⟩

/-- Legal Look outcomes of an idle robot in the M-to-E phase. -/
theorem cyg_E_out {n : ℕ} {A B : P} (hAB : A ≠ B) {g : NState n} (hC : ∀ i, CyC A B g i)
    (hE : CyE A B g) (hne : ∃ j, g.lt j ≠ cE) {i : Fin n} (hid : g.ph i = .idle)
    (b : Bool) (r : Fin 3 × P) (h : Out4 (eventSupport g) (g.pos i) (g.lt i) b r) :
    CyCore A B r.2 ∧ (g.lt i = cE → r.1 = cE ∧ r.2 = g.pos i) ∧
    (g.lt i = cM → r.1 = cM ∨ (r.1 = cE ∧ r.2 = g.pos i)) := by
  obtain ⟨o1, o2⟩ := cyc_outE hAB hC hE hne i b r h
  have hpc : g.lt i = cM → CyCore A B (g.pos i) := by
    intro hm
    have := hE.mStop i hm
    rwa [elg_es_idle hid] at this
  rcases cyo_fin3 (g.lt i) with h1 | h1 | h1
  · exact absurd h1 (hE.noS i)
  · rcases o2 h1 with hr | ⟨hr1, hr2, -, -⟩
    · refine ⟨?_, fun hc => absurd (h1.symm.trans hc) cyg_ME,
        fun _ => Or.inr ⟨congrArg Prod.fst hr, congrArg Prod.snd hr⟩⟩
      rw [hr]; exact hpc h1
    · exact ⟨hr2, fun hc => absurd (h1.symm.trans hc) cyg_ME, fun _ => Or.inl hr1⟩
  · have hr := o1 h1
    refine ⟨?_, fun _ => ⟨congrArg Prod.fst hr, congrArg Prod.snd hr⟩,
      fun hc => absurd (h1.symm.trans hc) cyg_ME.symm⟩
    rw [hr]; exact hE.eCore i h1

theorem cyg_E_robot {n : ℕ} {A B : P} (hAB : A ≠ B) {g g' : NState n} {tr : Fin n → ℝ}
    {out : Fin n → Fin 3 × P} {e : Ev n P} (hC : ∀ i, CyC A B g i) (hE : CyE A B g)
    (hne : ∃ j, g.lt j ≠ cE) (hL : CyLegal g out e) (i : Fin n)
    (hR : ElgR g g' tr out e i) :
    CyC A B g' i ∧ g'.lt i ≠ cS ∧ (g'.lt i = cE → CyCore A B (g'.pos i)) ∧
    (g'.lt i = cM → CyCore A B (eventStop g' i)) ∧
    (∀ τ cf r, g'.lt i = cM → g'.ph i = .looked τ cf r →
      CyCore A B (g'.pos i) ∧ CyCore A B r.2 ∧ (r.1 = cM ∨ (r.1 = cE ∧ r.2 = g'.pos i))) := by
  have hheld := cyg_heldE hC hE i
  have hCi : CyC A B g' i := by
    refine cyg_robot hR (hC i) ?_ ?_
    · intro he hid
      obtain ⟨b, hb⟩ := hL i he hid
      obtain ⟨c1, c2, -⟩ := cyg_E_out hAB hC hE hne hid b (out i) hb
      exact ⟨cyg_core_seg c1, c2⟩
    · intro τ cf r hph
      obtain ⟨h1, h2, h3, -⟩ := hheld τ cf r hph
      exact ⟨cyg_core_seg h2, fun hc => absurd hc h1, h3⟩
  refine ⟨hCi, ?_⟩
  rcases hR with ⟨hp, hl, hph⟩ | ⟨he, hid, hp, hl, cf, hcf, hph⟩ |
    ⟨τ, cf, r, hph, hp, hl, hph'⟩ | ⟨y, hph, hp, hl, hph'⟩ | ⟨y, hph, hp, hl, hph'⟩
  · refine ⟨by rw [hl]; exact hE.noS i, ?_, ?_, ?_⟩
    · intro h; rw [hl] at h; rw [hp]; exact hE.eCore i h
    · intro h; rw [hl] at h; rw [elg_es_congr hp hph]; exact hE.mStop i h
    · intro τ cf r h h'; rw [hl] at h; rw [hph] at h'; rw [hp]
      exact hE.mLook i τ cf r h h'
  · obtain ⟨b, hb⟩ := hL i he hid
    obtain ⟨c1, c2, c3⟩ := cyg_E_out hAB hC hE hne hid b (out i) hb
    have hpc : g.lt i = cM → CyCore A B (g.pos i) := by
      intro hm
      have := hE.mStop i hm
      rwa [elg_es_idle hid] at this
    refine ⟨by rw [hl]; exact hE.noS i, ?_, ?_, ?_⟩
    · intro h; rw [hl] at h; rw [hp]; exact hE.eCore i h
    · intro h; rw [hl] at h
      rw [elg_es_looked hph]
      have h1 : CyCore A B (cf i).1 := by rw [hcf]; exact hpc h
      exact cyg_core_conv h1 c1 (stopPoint_mem_segment _ _ _ _)
    · intro τ' cf' r' h h'
      rw [hl] at h; rw [hph] at h'
      obtain ⟨-, -, rfl⟩ := NPhase.looked.inj h'
      refine ⟨by rw [hp]; exact hpc h, c1, ?_⟩
      rw [hp]; exact c3 h
  · obtain ⟨hn1, hcr, hrE, hcp⟩ := hheld τ cf r hph
    have hcf := (hC i).snap τ cf r hph
    refine ⟨by rw [hl]; exact hn1, ?_, ?_, ?_⟩
    · intro h; rw [hl] at h; rw [hp]; exact hcp
    · intro h; rw [hl] at h
      rw [elg_es_moving hph']
      have h1 : CyCore A B (cf i).1 := by rw [hcf]; exact hcp
      exact cyg_core_conv h1 hcr (stopPoint_mem_segment _ _ _ _)
    · intro τ' cf' r' h h'; rw [hph'] at h'; cases h'
  · have hpp : y = g.pos i → g'.pos i = g.pos i := fun hy => cyg_prog_pos hy hp
    refine ⟨by rw [hl]; exact hE.noS i, ?_, ?_, ?_⟩
    · intro h; rw [hl] at h
      have hy := (cyg_st_mov hph).1 ((hC i).eStat h)
      rw [hpp hy]; exact hE.eCore i h
    · intro h; rw [hl] at h
      rw [elg_es_moving hph', ← elg_es_moving hph]; exact hE.mStop i h
    · intro τ' cf' r' h h'; rw [hph'] at h'; cases h'
  · refine ⟨by rw [hl]; exact hE.noS i, ?_, ?_, ?_⟩
    · intro h; rw [hl] at h
      have hy := (cyg_st_mov hph).1 ((hC i).eStat h)
      rw [hp, hy]; exact hE.eCore i h
    · intro h; rw [hl] at h
      rw [elg_es_idle hph', hp, ← elg_es_moving hph]; exact hE.mStop i h
    · intro τ' cf' r' h h'; rw [hph'] at h'; cases h'

/-- Some robot stays E. -/
theorem cyg_E_some {n : ℕ} {A B : P} {g g' : NState n} {tr : Fin n → ℝ}
    {out : Fin n → Fin 3 × P} {e : Ev n P} (hC : ∀ i, CyC A B g i) (hE : CyE A B g)
    (hR : ∀ i, ElgR g g' tr out e i) : ∃ j, g'.lt j = cE := by
  obtain ⟨j, hj⟩ := hE.someE
  refine ⟨j, ?_⟩
  rcases hR j with ⟨_, hl, _⟩ | ⟨_, _, _, hl, _⟩ | ⟨τ, cf, r, hph, _, hl, _⟩ |
    ⟨y, _, _, hl, _⟩ | ⟨y, _, _, hl, _⟩
  · rw [hl]; exact hj
  · rw [hl]; exact hj
  · rw [hl]; exact (hC j).eLook hj τ cf r hph
  · rw [hl]; exact hj
  · rw [hl]; exact hj

/-- One event keeps the M-to-E phase while some robot is not E. -/
theorem cyc_stepE {n : ℕ} {A B : P} (hAB : A ≠ B) {g : NState n} {tr : Fin n → ℝ}
    {out : Fin n → Fin 3 × P} {e : Ev n P}
    (hC : ∀ i, CyC A B g i) (hE : CyE A B g) (hne : ∃ j, g.lt j ≠ cE)
    (hL : CyLegal g out e) :
    (∀ i, CyC A B (eventStep g tr out e) i) ∧ CyE A B (eventStep g tr out e) := by
  have hR : ∀ i, ElgR g (eventStep g tr out e) tr out e i := fun i => elg_r_step g tr out e i
  have hall := fun i => cyg_E_robot hAB hC hE hne hL i (hR i)
  exact ⟨fun i => (hall i).1, fun i => (hall i).2.1, fun i => (hall i).2.2.1,
    fun i => (hall i).2.2.2.1, fun i τ cf r => (hall i).2.2.2.2 τ cf r,
    cyg_E_some hC hE hR⟩

end MobilityMatters.Survey.Gathering.NakaiN
