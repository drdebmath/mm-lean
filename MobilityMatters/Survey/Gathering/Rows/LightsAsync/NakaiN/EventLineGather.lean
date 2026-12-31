module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventCore
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.Convex.Between

@[expose] public section

/-!
# Gather the M ends at the E midpoint

| Source | Lean name | Status |
| --- | --- | --- |
| Nakai et al. (2021), Lemma 22, p. 29 | `event_line_gather` | PROVED |

Invariant (`ElgInv`, preserved by every event): every position lies on the segment `A B`, every
stop lies on the segment from the position to the midpoint `m`, a robot is M or an E robot at
`m`, some robot is E, and a held Look snapshots the robot's position, has destination `m` or the
position, and keeps the colour or turns E at `m`. Hence the only point showing E is `m`, so
`num E = 1`, `pE = m`, and every legal Look outcome is `(own colour, m)` or `(E, m)` at `m`
(`elg_lumi`). Termination: only a Look changes a stop, and an idle Look off `m` moves the stop
to `m` or at least `1` closer to it (`stopPoint_reaches_or_far`); fairness gives an idle Look
between two arrivals (`elg_idle_look`), so every stop reaches `m` (`elg_reach`), the next
arrival puts the robot at `m`, and position = stop = `m` persists (`elg_keep_step`).
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open Nakai (cS cM cE)

/-- A non-rigid stop from a point to itself stays at the point. -/
theorem elg_stop_self (p : P) (τ δ : ℝ) : stopPoint p p τ δ = p := by
  unfold stopPoint
  split_ifs <;> simp

theorem elg_es_idle {n : ℕ} {g : NState n} {i : Fin n} (h : g.ph i = .idle) :
    eventStop g i = g.pos i := by
  unfold eventStop; simp only [h]

theorem elg_es_looked {n : ℕ} {g : NState n} {i : Fin n} {τ : ℝ} {cf : Fin n → P × Fin 3}
    {r : Fin 3 × P} (h : g.ph i = .looked τ cf r) :
    eventStop g i = stopPoint (cf i).1 r.2 τ 1 := by
  unfold eventStop; simp only [h]

theorem elg_es_moving {n : ℕ} {g : NState n} {i : Fin n} {y : P} (h : g.ph i = .moving y) :
    eventStop g i = y := by
  unfold eventStop; simp only [h]

theorem elg_es_congr {n : ℕ} {g g' : NState n} {i : Fin n} (hp : g'.pos i = g.pos i)
    (hph : g'.ph i = g.ph i) : eventStop g' i = eventStop g i := by
  rcases h : g.ph i with _ | ⟨τ, cf, r⟩ | y
  · rw [elg_es_idle (hph.trans h), elg_es_idle h, hp]
  · rw [elg_es_looked (hph.trans h), elg_es_looked h]
  · rw [elg_es_moving (hph.trans h), elg_es_moving h]

/-- How one event changes robot `i`. -/
abbrev ElgR {n : ℕ} (g g' : NState n) (tr : Fin n → ℝ) (out : Fin n → Fin 3 × P)
    (e : Ev n P) (i : Fin n) : Prop :=
  (g'.pos i = g.pos i ∧ g'.lt i = g.lt i ∧ g'.ph i = g.ph i) ∨
  (e = .look i ∧ g.ph i = .idle ∧ g'.pos i = g.pos i ∧ g'.lt i = g.lt i ∧
    ∃ cf : Fin n → P × Fin 3, (cf i).1 = g.pos i ∧ g'.ph i = .looked (tr i) cf (out i)) ∨
  (∃ τ cf r, g.ph i = .looked τ cf r ∧ g'.pos i = g.pos i ∧ g'.lt i = r.1 ∧
    g'.ph i = .moving (stopPoint (cf i).1 r.2 τ 1)) ∨
  (∃ y, g.ph i = .moving y ∧ g'.pos i ∈ segment ℝ (g.pos i) y ∧ g'.lt i = g.lt i ∧
    g'.ph i = .moving y) ∨
  (∃ y, g.ph i = .moving y ∧ g'.pos i = y ∧ g'.lt i = g.lt i ∧ g'.ph i = .idle)

theorem elg_r_look {n : ℕ} (g : NState n) (tr : Fin n → ℝ) (out : Fin n → Fin 3 × P)
    (j i : Fin n) : ElgR g (eventStep g tr out (.look j)) tr out (.look j) i := by
  rcases hph : g.ph j with _ | ⟨τ, cf, r⟩ | y
  · have hs : eventStep g tr out (.look j) =
        { g with ph := Function.update g.ph j (.looked (tr j) (eventSnap g) (out j)) } := by
      simp only [eventStep, hph]
    rw [hs]
    by_cases hij : i = j
    · rw [hij]
      exact Or.inr (Or.inl ⟨rfl, hph, rfl, rfl, eventSnap g, rfl, Function.update_self _ _ _⟩)
    · exact Or.inl ⟨rfl, rfl, Function.update_of_ne hij _ _⟩
  · have hs : eventStep g tr out (.look j) = g := by simp only [eventStep, hph]
    rw [hs]; exact Or.inl ⟨rfl, rfl, rfl⟩
  · have hs : eventStep g tr out (.look j) = g := by simp only [eventStep, hph]
    rw [hs]; exact Or.inl ⟨rfl, rfl, rfl⟩

theorem elg_r_compute {n : ℕ} (g : NState n) (tr : Fin n → ℝ) (out : Fin n → Fin 3 × P)
    (j i : Fin n) : ElgR g (eventStep g tr out (.compute j)) tr out (.compute j) i := by
  rcases hph : g.ph j with _ | ⟨τ, cf, r⟩ | y
  · have hs : eventStep g tr out (.compute j) = g := by simp only [eventStep, hph]
    rw [hs]; exact Or.inl ⟨rfl, rfl, rfl⟩
  · have hs : eventStep g tr out (.compute j) =
        { g with lt := Function.update g.lt j r.1,
                 ph := Function.update g.ph j (.moving (stopPoint (cf j).1 r.2 τ 1)) } := by
      simp only [eventStep, hph]
    rw [hs]
    by_cases hij : i = j
    · rw [hij]
      exact Or.inr (Or.inr (Or.inl ⟨τ, cf, r, hph, rfl, Function.update_self _ _ _,
        Function.update_self _ _ _⟩))
    · exact Or.inl ⟨rfl, Function.update_of_ne hij _ _, Function.update_of_ne hij _ _⟩
  · have hs : eventStep g tr out (.compute j) = g := by simp only [eventStep, hph]
    rw [hs]; exact Or.inl ⟨rfl, rfl, rfl⟩

theorem elg_r_progress {n : ℕ} (g : NState n) (tr : Fin n → ℝ) (out : Fin n → Fin 3 × P)
    (j i : Fin n) (q : P) : ElgR g (eventStep g tr out (.progress j q)) tr out (.progress j q) i := by
  rcases hph : g.ph j with _ | ⟨τ, cf, r⟩ | y
  · have hs : eventStep g tr out (.progress j q) = g := by simp only [eventStep, hph]
    rw [hs]; exact Or.inl ⟨rfl, rfl, rfl⟩
  · have hs : eventStep g tr out (.progress j q) = g := by simp only [eventStep, hph]
    rw [hs]; exact Or.inl ⟨rfl, rfl, rfl⟩
  · by_cases hq : q ∈ segment ℝ (g.pos j) y
    · have hs : eventStep g tr out (.progress j q) =
          { g with pos := Function.update g.pos j q } := by
        simp only [eventStep, hph, hq, ↓reduceIte]
      rw [hs]
      by_cases hij : i = j
      · rw [hij]
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hph, ?_, rfl, hph⟩)))
        show Function.update g.pos j q j ∈ segment ℝ (g.pos j) y
        rw [Function.update_self]
        exact hq
      · exact Or.inl ⟨Function.update_of_ne hij _ _, rfl, rfl⟩
    · have hs : eventStep g tr out (.progress j q) = g := by
        simp only [eventStep, hph, hq, ↓reduceIte]
      rw [hs]; exact Or.inl ⟨rfl, rfl, rfl⟩

theorem elg_r_arrive {n : ℕ} (g : NState n) (tr : Fin n → ℝ) (out : Fin n → Fin 3 × P)
    (j i : Fin n) : ElgR g (eventStep g tr out (.arrive j)) tr out (.arrive j) i := by
  rcases hph : g.ph j with _ | ⟨τ, cf, r⟩ | y
  · have hs : eventStep g tr out (.arrive j) = g := by simp only [eventStep, hph]
    rw [hs]; exact Or.inl ⟨rfl, rfl, rfl⟩
  · have hs : eventStep g tr out (.arrive j) = g := by simp only [eventStep, hph]
    rw [hs]; exact Or.inl ⟨rfl, rfl, rfl⟩
  · have hs : eventStep g tr out (.arrive j) =
        { g with pos := Function.update g.pos j y, ph := Function.update g.ph j .idle } := by
      simp only [eventStep, hph]
    rw [hs]
    by_cases hij : i = j
    · rw [hij]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨y, hph, Function.update_self _ _ _, rfl,
        Function.update_self _ _ _⟩)))
    · exact Or.inl ⟨Function.update_of_ne hij _ _, rfl, Function.update_of_ne hij _ _⟩

/-- Every event changes each robot in one of the five ways of `ElgR`. -/
theorem elg_r_step {n : ℕ} (g : NState n) (tr : Fin n → ℝ) (out : Fin n → Fin 3 × P)
    (e : Ev n P) (i : Fin n) : ElgR g (eventStep g tr out e) tr out e i := by
  cases e with
  | idle => exact Or.inl ⟨rfl, rfl, rfl⟩
  | look j => exact elg_r_look g tr out j i
  | compute j => exact elg_r_compute g tr out j i
  | progress j q => exact elg_r_progress g tr out j i q
  | arrive j => exact elg_r_arrive g tr out j i

/-- The per-robot part of the invariant. -/
abbrev ElgRI {n : ℕ} (A B m : P) (g : NState n) (i : Fin n) : Prop :=
  g.pos i ∈ segment ℝ A B ∧ eventStop g i ∈ segment ℝ (g.pos i) m ∧
  (g.lt i = cM ∨ (g.lt i = cE ∧ g.pos i = m)) ∧
  ∀ τ cf r, g.ph i = .looked τ cf r →
    (cf i).1 = g.pos i ∧ (r.2 = m ∨ r.2 = g.pos i) ∧ (r.1 = g.lt i ∨ (r.1 = cE ∧ g.pos i = m))

/-- The invariant of the M-to-midpoint phase. -/
abbrev ElgInv {n : ℕ} (A B m : P) (g : NState n) : Prop :=
  (∀ i, ElgRI A B m g i) ∧ ∃ j, g.lt j = cE

/-- A legal idle Look of robot `i` heads for `m`, keeping its colour or turning E at `m`. -/
abbrev ElgOut {n : ℕ} (m : P) (g : NState n) (out : Fin n → Fin 3 × P) (e : Ev n P)
    (i : Fin n) : Prop :=
  e = .look i → g.ph i = .idle →
    (out i).2 = m ∧ ((out i).1 = g.lt i ∨ ((out i).1 = cE ∧ g.pos i = m))

theorem elg_ri_step {n : ℕ} {A B m : P} (hm : m ∈ segment ℝ A B) {g g' : NState n}
    {tr : Fin n → ℝ} {out : Fin n → Fin 3 × P} {e : Ev n P} {i : Fin n}
    (hR : ElgR g g' tr out e i) (hI : ElgRI A B m g i) (ho : ElgOut m g out e i) :
    ElgRI A B m g' i := by
  obtain ⟨hseg, hstop, hcol, hheld⟩ := hI
  rcases hR with ⟨hp, hl, hph⟩ | ⟨he, hidle, hp, hl, cf, hcf, hph⟩ |
    ⟨τ, cf, r, hold, hp, hl, hph⟩ | ⟨y, hold, hp, hl, hph⟩ | ⟨y, hold, hp, hl, hph⟩
  · refine ⟨by rw [hp]; exact hseg, ?_, ?_, ?_⟩
    · rw [elg_es_congr hp hph, hp]; exact hstop
    · rw [hl, hp]; exact hcol
    · intro τ cf r h
      rw [hph] at h
      rw [hp, hl]
      exact hheld τ cf r h
  · obtain ⟨hd, hc⟩ := ho he hidle
    refine ⟨by rw [hp]; exact hseg, ?_, ?_, ?_⟩
    · rw [elg_es_looked hph, hcf, hd, hp]
      exact stopPoint_mem_segment _ _ _ _
    · rw [hl, hp]; exact hcol
    · intro τ' cf' r' h
      rw [hph] at h
      simp only [NPhase.looked.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      rw [hp, hl]
      exact ⟨hcf, Or.inl hd, hc⟩
  · obtain ⟨-, -, hc⟩ := hheld τ cf r hold
    have hst : eventStop g' i = eventStop g i := by
      rw [elg_es_moving hph, elg_es_looked hold]
    refine ⟨by rw [hp]; exact hseg, ?_, ?_, ?_⟩
    · rw [hst, hp]; exact hstop
    · rw [hl, hp]
      rcases hc with hc | hc
      · rw [hc]; exact hcol
      · exact Or.inr hc
    · intro τ' cf' r' h
      rw [hph] at h
      cases h
  · have hy : y ∈ segment ℝ (g.pos i) m := by
      have h := hstop
      rwa [elg_es_moving hold] at h
    have hyAB : y ∈ segment ℝ A B :=
      (convex_segment (𝕜 := ℝ) A B).segment_subset hseg hm hy
    refine ⟨(convex_segment (𝕜 := ℝ) A B).segment_subset hseg hyAB hp, ?_, ?_, ?_⟩
    · rw [elg_es_moving hph]
      rw [mem_segment_iff_wbtw] at hy hp ⊢
      exact hy.trans_left_right hp
    · rw [hl]
      rcases hcol with hc | ⟨hc, hpm⟩
      · exact Or.inl hc
      · refine Or.inr ⟨hc, ?_⟩
        rw [hpm, segment_same] at hy
        rw [hpm, Set.mem_singleton_iff.1 hy, segment_same] at hp
        exact Set.mem_singleton_iff.1 hp
    · intro τ' cf' r' h
      rw [hph] at h
      cases h
  · have hy : y ∈ segment ℝ (g.pos i) m := by
      have h := hstop
      rwa [elg_es_moving hold] at h
    have hyAB : y ∈ segment ℝ A B :=
      (convex_segment (𝕜 := ℝ) A B).segment_subset hseg hm hy
    refine ⟨by rw [hp]; exact hyAB, ?_, ?_, ?_⟩
    · rw [elg_es_idle hph, hp]
      exact left_mem_segment ℝ y m
    · rw [hl, hp]
      rcases hcol with hc | ⟨hc, hpm⟩
      · exact Or.inl hc
      · refine Or.inr ⟨hc, ?_⟩
        rw [hpm, segment_same] at hy
        exact Set.mem_singleton_iff.1 hy
    · intro τ' cf' r' h
      rw [hph] at h
      cases h

theorem elg_E_step {n : ℕ} {A B m : P} {g g' : NState n} {tr : Fin n → ℝ}
    {out : Fin n → Fin 3 × P} {e : Ev n P} {j : Fin n}
    (hR : ElgR g g' tr out e j) (hI : ElgRI A B m g j) (hE : g.lt j = cE) : g'.lt j = cE := by
  rcases hR with ⟨_, hl, _⟩ | ⟨_, _, _, hl, _⟩ | ⟨τ, cf, r, hold, _, hl, _⟩ |
    ⟨y, _, _, hl, _⟩ | ⟨y, _, _, hl, _⟩
  · rw [hl, hE]
  · rw [hl, hE]
  · rw [hl]
    rcases (hI.2.2.2 τ cf r hold).2.2 with h | h
    · rw [h, hE]
    · exact h.1
  · rw [hl, hE]
  · rw [hl, hE]

theorem elg_inv_step {n : ℕ} {A B m : P} (hm : m ∈ segment ℝ A B) {g : NState n}
    {tr : Fin n → ℝ} {out : Fin n → Fin 3 × P} {e : Ev n P}
    (hI : ElgInv A B m g) (ho : ∀ i, ElgOut m g out e i) :
    ElgInv A B m (eventStep g tr out e) := by
  obtain ⟨hR, j, hj⟩ := hI
  exact ⟨fun i => elg_ri_step hm (elg_r_step g tr out e i) (hR i) (ho i),
    j, elg_E_step (elg_r_step g tr out e j) (hR j) hj⟩

/-! ## The legal Look outcomes under the invariant -/

theorem elg_mem_pts {n : ℕ} (g : NState n) (x : P) :
    x ∈ pts (eventSupport g) ↔ ∃ i, g.pos i = x := by
  simp only [pts, eventSupport, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨eventSnap g i, ⟨i, rfl⟩, rfl⟩

theorem elg_colsAt {n : ℕ} (g : NState n) (x : P) (c : Fin 3) :
    c ∈ colsAt (eventSupport g) x ↔ ∃ i, g.pos i = x ∧ g.lt i = c := by
  simp only [colsAt, eventSupport, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨q, ⟨⟨i, rfl⟩, h1⟩, rfl⟩
    exact ⟨i, h1, rfl⟩
  · rintro ⟨i, h1, rfl⟩
    exact ⟨eventSnap g i, ⟨⟨i, rfl⟩, h1⟩, rfl⟩

theorem elg_colset {n : ℕ} (g : NState n) (c : Fin 3) :
    c ∈ colset (eventSupport g) ↔ ∃ i, g.lt i = c := by
  simp only [colset, eventSupport, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨eventSnap g i, ⟨i, rfl⟩, rfl⟩

/-- Points on one segment are collinear. -/
theorem elg_col_seg {A B : P} {F : Finset P} (h : ∀ z ∈ F, z ∈ segment ℝ A B) : Col F := by
  intro a ha b hb c hc
  obtain ⟨a1, a2, -, -, ha12, rfl⟩ := h a ha
  obtain ⟨b1, b2, -, -, hb12, rfl⟩ := h b hb
  obtain ⟨c1, c2, -, -, hc12, rfl⟩ := h c hc
  obtain rfl : a1 = 1 - a2 := by linarith
  obtain rfl : b1 = 1 - b2 := by linarith
  obtain rfl : c1 = 1 - c2 := by linarith
  unfold Nakai.orient Nakai.cross
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem elg_lumi_far (S : Sp) (x m : P) (o : Fin 3) (tb : Bool)
    (n1 : ¬ colset S = {cS}) (n2 : ¬ colset S = {cS, cM}) (n3 : ¬ colset S = {cS, cE})
    (n4 : ¬ colset S = {cM}) (h : colset S = {cM, cE})
    (hnum : num S cE = 1) (hpE : pE S = m) (hx : ¬ x = m) (hk : 2 ≤ (pts S).card) :
    lumiN S x o tb = (o, m) := by
  unfold lumiN
  dsimp only
  simp only [n1, n2, n3, n4, ↓reduceIte]
  simp only [h, hnum, hpE, hk, hx, eq_self, and_self, ne_eq, not_false_eq_true,
    ↓reduceIte]

theorem elg_lumi_mid (S : Sp) (m : P) (o : Fin 3) (tb : Bool)
    (n1 : ¬ colset S = {cS}) (n2 : ¬ colset S = {cS, cM}) (n3 : ¬ colset S = {cS, cE})
    (n4 : ¬ colset S = {cM}) (h : colset S = {cM, cE})
    (hnum : num S cE = 1) (hpE : pE S = m) :
    lumiN S m o tb = (o, m) ∨ lumiN S m o tb = (cE, m) := by
  unfold lumiN
  dsimp only
  simp only [n1, n2, n3, n4, ↓reduceIte]
  simp only [h, hnum, hpE, eq_self, true_and, ne_eq, not_true_eq_false, ↓reduceIte]
  split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem elg_lumi_E (S : Sp) (m : P) (o : Fin 3) (tb : Bool)
    (n1 : ¬ colset S = {cS}) (n2 : ¬ colset S = {cS, cM}) (n3 : ¬ colset S = {cS, cE})
    (n4 : ¬ colset S = {cM}) (h1 : ¬ colset S = {cM, cE}) (h : colset S = {cE})
    (hk : (pts S).card = 1) :
    lumiN S m o tb = (o, m) := by
  unfold lumiN
  dsimp only
  simp only [n1, n2, n3, n4, h1, ↓reduceIte]
  simp only [h, hk, eq_self, ↓reduceIte]

/-- LUMI on a line where E is shown exactly at `m`: the robot heads for `m`, keeping its
colour, or (only at `m`) turns E. -/
theorem elg_lumi (S : Sp) (x m : P) (o : Fin 3) (tb : Bool)
    (hE : cE ∈ colset S) (hS : cS ∉ colset S)
    (hcs : colset S = {cM, cE} ∨ colset S = {cE})
    (hnum : num S cE = 1) (hpE : pE S = m)
    (hk1 : (pts S).card = 1 → x = m) (hk2 : x ≠ m → 2 ≤ (pts S).card)
    (hEk : colset S = {cE} → (pts S).card = 1) :
    lumiN S x o tb = (o, m) ∨ (x = m ∧ lumiN S x o tb = (cE, m)) := by
  have n1 : ¬ colset S = {cS} := fun h => hS (by rw [h]; exact Finset.mem_singleton_self _)
  have n2 : ¬ colset S = {cS, cM} := fun h => hS (by rw [h]; exact Finset.mem_insert_self _ _)
  have n3 : ¬ colset S = {cS, cE} := fun h => hS (by rw [h]; exact Finset.mem_insert_self _ _)
  have n4 : ¬ colset S = {cM} := fun h => by
    rw [h] at hE
    exact absurd (Finset.mem_singleton.1 hE) (by decide)
  rcases hcs with h | h
  · by_cases hx : x = m
    · rw [hx]
      rcases elg_lumi_mid S m o tb n1 n2 n3 n4 h hnum hpE with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨rfl, h2⟩
    · exact Or.inl (elg_lumi_far S x m o tb n1 n2 n3 n4 h hnum hpE hx (hk2 hx))
  · have h1 : ¬ colset S = {cM, cE} := fun h3 => by
      have hM : cM ∈ colset S := by rw [h3]; exact Finset.mem_insert_self _ _
      rw [h] at hM
      exact absurd (Finset.mem_singleton.1 hM) (by decide)
    have hk := hEk h
    rw [hk1 hk]
    exact Or.inl (elg_lumi_E S m o tb n1 n2 n3 n4 h1 h hk)

theorem elg_out {n : ℕ} {A B m : P} {g : NState n}
    (hI : ElgInv A B m g) (i : Fin n) (b : Bool) (r : Fin 3 × P)
    (h : Out4 (eventSupport g) (g.pos i) (g.lt i) b r) :
    r.2 = m ∧ (r.1 = g.lt i ∨ (r.1 = cE ∧ g.pos i = m)) := by
  obtain ⟨hR, j, hj⟩ := hI
  have hEpos : ∀ k, g.lt k = cE → g.pos k = m := fun k hk => by
    rcases (hR k).2.2.1 with h1 | h1
    · rw [hk] at h1; exact absurd h1 (by decide)
    · exact h1.2
  have hjm : g.pos j = m := hEpos j hj
  have hcol : Col (pts (eventSupport g)) := by
    apply elg_col_seg (A := A) (B := B)
    intro z hz
    obtain ⟨k, rfl⟩ := (elg_mem_pts g z).1 hz
    exact (hR k).1
  have hE : cE ∈ colset (eventSupport g) := (elg_colset g cE).2 ⟨j, hj⟩
  have hlt : ∀ k, g.lt k = cM ∨ g.lt k = cE := fun k => by
    rcases (hR k).2.2.1 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1.1
  have hS : cS ∉ colset (eventSupport g) := by
    intro h1
    obtain ⟨k, hk⟩ := (elg_colset g cS).1 h1
    rcases hlt k with h2 | h2 <;> rw [h2] at hk <;> exact absurd hk (by decide)
  have hcs : colset (eventSupport g) = {cM, cE} ∨ colset (eventSupport g) = {cE} := by
    by_cases hM : cM ∈ colset (eventSupport g)
    · left
      ext c
      rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hc
        obtain ⟨k, rfl⟩ := (elg_colset g c).1 hc
        exact hlt k
      · rintro (rfl | rfl)
        · exact hM
        · exact hE
    · right
      ext c
      rw [Finset.mem_singleton]
      constructor
      · intro hc
        obtain ⟨k, rfl⟩ := (elg_colset g c).1 hc
        rcases hlt k with h2 | h2
        · exact absurd ((elg_colset g cM).2 ⟨k, h2⟩) hM
        · exact h2
      · rintro rfl
        exact hE
  have hfilt : (pts (eventSupport g)).filter (fun x => cE ∈ colsAt (eventSupport g) x) = {m} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, elg_colsAt, elg_mem_pts]
    constructor
    · rintro ⟨-, k, hk, hkc⟩
      rw [← hk]; exact hEpos k hkc
    · intro hx
      rw [hx]
      exact ⟨⟨j, hjm⟩, j, hjm, hj⟩
  have hnum : num (eventSupport g) cE = 1 := by
    unfold num; rw [hfilt]; exact Finset.card_singleton m
  have hpE : pE (eventSupport g) = m := by
    unfold pE; rw [hfilt]
    exact MobilityMatters.Variants.Gathering.ThreeColourWitness.centre_singleton m
  have hxm : g.pos i ∈ pts (eventSupport g) := (elg_mem_pts g _).2 ⟨i, rfl⟩
  have hmm : m ∈ pts (eventSupport g) := (elg_mem_pts g _).2 ⟨j, hjm⟩
  have hk1 : (pts (eventSupport g)).card = 1 → g.pos i = m := fun h1 => by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
    rw [ha, Finset.mem_singleton] at hxm hmm
    rw [hxm, hmm]
  have hk2 : g.pos i ≠ m → 2 ≤ (pts (eventSupport g)).card := fun hne =>
    Finset.one_lt_card.2 ⟨_, hxm, _, hmm, hne⟩
  have hEk : colset (eventSupport g) = {cE} → (pts (eventSupport g)).card = 1 := fun h1 => by
    apply Finset.card_eq_one.2 ⟨m, ?_⟩
    ext x
    rw [Finset.mem_singleton, elg_mem_pts]
    constructor
    · rintro ⟨k, rfl⟩
      apply hEpos
      have hk : g.lt k ∈ colset (eventSupport g) := (elg_colset g _).2 ⟨k, rfl⟩
      rw [h1] at hk
      exact Finset.mem_singleton.1 hk
    · intro hx
      exact ⟨j, hjm.trans hx.symm⟩
  unfold Out4 at h
  simp only [hcol, ↓reduceIte] at h
  rcases elg_lumi (eventSupport g) (g.pos i) m (g.lt i) b hE hS hcs hnum hpE hk1 hk2 hEk with
    h1 | ⟨h1, h2⟩
  · rw [h, h1]; exact ⟨rfl, Or.inl rfl⟩
  · rw [h, h2]; exact ⟨rfl, Or.inr ⟨rfl, h1⟩⟩

/-! ## Along the run -/

theorem elg_hout {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B m : P}
    (t : ℕ) (hI : ElgInv A B m (g t)) (i : Fin n) : ElgOut m (g t) (out t) (ev t) i := by
  intro he hidle
  obtain ⟨b, hb⟩ := hr.legalLook t i he hidle
  exact elg_out hI i b _ hb

theorem elg_inv_run {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B m : P}
    (hm : m ∈ segment ℝ A B) (T : ℕ) (h0 : ElgInv A B m (g T)) :
    ∀ k, ElgInv A B m (g (T + k)) := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    show ElgInv A B m (g (T + k + 1))
    rw [hr.step (T + k)]
    exact elg_inv_step hm ih (elg_hout hr (T + k) ih)

theorem elg_R {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) (t : ℕ)
    (i : Fin n) : ElgR (g t) (g (t + 1)) (tr t) (out t) (ev t) i := by
  rw [hr.step t]; exact elg_r_step _ _ _ _ i

/-- Only a Look changes a stop. -/
theorem elg_stop_cases {n : ℕ} {g g' : NState n} {tr : Fin n → ℝ} {out : Fin n → Fin 3 × P}
    {e : Ev n P} {i : Fin n} (hR : ElgR g g' tr out e i) :
    eventStop g' i = eventStop g i ∨
      (e = .look i ∧ g.ph i = .idle ∧
        eventStop g' i = stopPoint (g.pos i) (out i).2 (tr i) 1) := by
  rcases hR with ⟨hp, _, hph⟩ | ⟨he, hidle, _, _, cf, hcf, hph⟩ | ⟨τ, cf, r, hold, _, _, hph⟩ |
    ⟨y, hold, _, _, hph⟩ | ⟨y, hold, hp, _, hph⟩
  · exact Or.inl (elg_es_congr hp hph)
  · exact Or.inr ⟨he, hidle, by rw [elg_es_looked hph, hcf]⟩
  · exact Or.inl (by rw [elg_es_moving hph, elg_es_looked hold])
  · exact Or.inl (by rw [elg_es_moving hph, elg_es_moving hold])
  · exact Or.inl (by rw [elg_es_idle hph, hp, elg_es_moving hold])

theorem elg_look_ph {n : ℕ} (g : NState n) (tr : Fin n → ℝ) (out : Fin n → Fin 3 × P)
    (i : Fin n) (h : g.ph i = .idle) :
    eventStop (eventStep g tr out (.look i)) i = stopPoint (g.pos i) (out i).2 (tr i) 1 := by
  have hs : eventStep g tr out (.look i) =
      { g with ph := Function.update g.ph i (.looked (tr i) (eventSnap g) (out i)) } := by
    simp only [eventStep, h]
  rw [hs]
  have hph : ({ g with ph := Function.update g.ph i (.looked (tr i) (eventSnap g) (out i)) } :
      NState n).ph i = .looked (tr i) (eventSnap g) (out i) := Function.update_self _ _ _
  rw [elg_es_looked hph]
  rfl

theorem elg_idle_stays {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) (t : ℕ)
    (i : Fin n) (h : (g t).ph i = .idle) (hne : ev t ≠ .look i) :
    (g (t + 1)).ph i = .idle := by
  rcases elg_R hr t i with ⟨_, _, hph⟩ | ⟨he, _⟩ | ⟨τ, cf, r, hold, _⟩ | ⟨y, hold, _⟩ |
    ⟨y, hold, _⟩
  · rw [hph, h]
  · exact absurd he hne
  · rw [h] at hold; cases hold
  · rw [h] at hold; cases hold
  · rw [h] at hold; cases hold

theorem elg_look_or_idle {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) (i : Fin n)
    (s : ℕ) (h : (g s).ph i = .idle) :
    ∀ k, (g (s + k)).ph i = .idle ∨ ∃ t ≥ s, ev t = .look i ∧ (g t).ph i = .idle := by
  intro k
  induction k with
  | zero => exact Or.inl h
  | succ k ih =>
    rcases ih with h1 | h1
    · by_cases he : ev (s + k) = .look i
      · exact Or.inr ⟨s + k, by omega, he, h1⟩
      · exact Or.inl (elg_idle_stays hr (s + k) i h1 he)
    · exact Or.inr h1

/-- Fairness: between two arrivals of a robot there is an idle Look of it. -/
theorem elg_idle_look {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) (i : Fin n)
    (T : ℕ) : ∃ t ≥ T, ev t = .look i ∧ (g t).ph i = .idle := by
  obtain ⟨t1, ht1, ha1, y1, hy1⟩ := hr.fair i T
  have hidle : (g (t1 + 1)).ph i = .idle := by
    rw [hr.step t1, ha1]
    simp only [eventStep, hy1]
    exact Function.update_self _ _ _
  obtain ⟨t2, ht2, _, y2, hy2⟩ := hr.fair i (t1 + 1)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht2
  rcases elg_look_or_idle hr i (t1 + 1) hidle k with h | ⟨t, ht, h⟩
  · rw [h] at hy2; cases hy2
  · exact ⟨t, by omega, h⟩

theorem elg_dist_step {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B m : P}
    (t : ℕ) (hI : ElgInv A B m (g t)) (i : Fin n) :
    dist (eventStop (g (t + 1)) i) m ≤ dist (eventStop (g t) i) m ∧
    (ev t = .look i → (g t).ph i = .idle → eventStop (g t) i ≠ m →
      eventStop (g (t + 1)) i = m ∨
        dist (eventStop (g (t + 1)) i) m + 1 ≤ dist (eventStop (g t) i) m) := by
  by_cases hl : ev t = .look i ∧ (g t).ph i = .idle
  · obtain ⟨he, hidle⟩ := hl
    have h1 : eventStop (g (t + 1)) i = stopPoint ((g t).pos i) (out t i).2 (tr t i) 1 := by
      rw [hr.step t, he]; exact elg_look_ph _ _ _ i hidle
    have hd : (out t i).2 = m := (elg_hout hr t hI i he hidle).1
    rw [h1, elg_es_idle hidle, hd]
    have hseg := dist_add_dist_of_mem_segment (stopPoint_mem_segment ((g t).pos i) m (tr t i) 1)
    have hnn : 0 ≤ dist ((g t).pos i) (stopPoint ((g t).pos i) m (tr t i) 1) := dist_nonneg
    refine ⟨by linarith, fun _ _ _ => ?_⟩
    rcases stopPoint_reaches_or_far ((g t).pos i) m (tr t i) 1 with h2 | h2
    · exact Or.inl h2
    · right; linarith
  · rcases elg_stop_cases (elg_R hr t i) with h | ⟨he, hidle, _⟩
    · exact ⟨le_of_eq (by rw [h]), fun he hidle _ => (hl ⟨he, hidle⟩).elim⟩
    · exact (hl ⟨he, hidle⟩).elim

theorem elg_keep_step {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B m : P}
    (t : ℕ) (hI : ElgInv A B m (g t)) (i : Fin n)
    (hp : (g t).pos i = m) (hs : eventStop (g t) i = m) :
    (g (t + 1)).pos i = m ∧ eventStop (g (t + 1)) i = m := by
  have hstop : eventStop (g (t + 1)) i = m := by
    by_cases hl : ev t = .look i ∧ (g t).ph i = .idle
    · obtain ⟨he, hidle⟩ := hl
      have hd : (out t i).2 = m := (elg_hout hr t hI i he hidle).1
      rw [hr.step t, he, elg_look_ph _ _ _ i hidle, hd, hp]
      exact elg_stop_self m _ _
    · rcases elg_stop_cases (elg_R hr t i) with h | ⟨he, hidle, _⟩
      · rw [h, hs]
      · exact (hl ⟨he, hidle⟩).elim
  refine ⟨?_, hstop⟩
  rcases elg_R hr t i with ⟨hp', _, _⟩ | ⟨_, _, hp', _⟩ | ⟨_, _, _, _, hp', _⟩ |
    ⟨y, hold, hp', _⟩ | ⟨y, hold, hp', _⟩
  · rw [hp', hp]
  · rw [hp', hp]
  · rw [hp', hp]
  · rw [elg_es_moving hold] at hs
    rw [hp, hs, segment_same] at hp'
    exact Set.mem_singleton_iff.1 hp'
  · rw [elg_es_moving hold] at hs
    rw [hp', hs]

theorem elg_mono {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B m : P}
    (T : ℕ) (hInv : ∀ t, T ≤ t → ElgInv A B m (g t)) (i : Fin n) (t : ℕ) (ht : T ≤ t) :
    ∀ k, dist (eventStop (g (t + k)) i) m ≤ dist (eventStop (g t) i) m := by
  intro k
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    exact le_trans (elg_dist_step hr (t + k) (hInv (t + k) (by omega)) i).1 ih

theorem elg_reach {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B m : P}
    (T : ℕ) (hInv : ∀ t, T ≤ t → ElgInv A B m (g t)) (i : Fin n) :
    ∀ N : ℕ, ∀ t, T ≤ t → dist (eventStop (g t) i) m ≤ N →
      ∃ t' ≥ t, eventStop (g t') i = m := by
  intro N
  induction N with
  | zero =>
    intro t _ hd
    exact ⟨t, le_refl t, dist_le_zero.1 (by exact_mod_cast hd)⟩
  | succ N ih =>
    intro t ht hd
    by_cases h0 : eventStop (g t) i = m
    · exact ⟨t, le_refl t, h0⟩
    obtain ⟨t1, ht1, he, hidle⟩ := elg_idle_look hr i t
    have hmono : dist (eventStop (g t1) i) m ≤ dist (eventStop (g t) i) m := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht1
      exact elg_mono hr T hInv i t ht k
    by_cases h1 : eventStop (g t1) i = m
    · exact ⟨t1, ht1, h1⟩
    rcases (elg_dist_step hr t1 (hInv t1 (by omega)) i).2 he hidle h1 with h2 | h2
    · exact ⟨t1 + 1, by omega, h2⟩
    · obtain ⟨t', ht', h'⟩ := ih (t1 + 1) (by omega) (by push_cast at hd; linarith)
      exact ⟨t', by omega, h'⟩

theorem elg_robot_done {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B m : P}
    (T : ℕ) (hInv : ∀ t, T ≤ t → ElgInv A B m (g t)) (i : Fin n) :
    ∃ u, ∀ t, u ≤ t → (g t).pos i = m ∧ eventStop (g t) i = m := by
  obtain ⟨t0, ht0, h0⟩ :=
    elg_reach hr T hInv i ⌈dist (eventStop (g T) i) m⌉₊ T (le_refl T) (Nat.le_ceil _)
  have hstay : ∀ k, eventStop (g (t0 + k)) i = m := fun k => by
    have h := elg_mono hr T hInv i t0 ht0 k
    rw [h0, dist_self] at h
    exact dist_le_zero.1 h
  obtain ⟨t1, ht1, ha, y, hy⟩ := hr.fair i t0
  have hpos : (g (t1 + 1)).pos i = m ∧ eventStop (g (t1 + 1)) i = m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht1
    have hs := hstay k
    rw [elg_es_moving hy] at hs
    have hph : (g (t0 + k + 1)).ph i = .idle ∧ (g (t0 + k + 1)).pos i = y := by
      rw [hr.step (t0 + k), ha]
      simp only [eventStep, hy]
      exact ⟨Function.update_self _ _ _, Function.update_self _ _ _⟩
    refine ⟨hph.2.trans hs, ?_⟩
    rw [elg_es_idle hph.1, hph.2, hs]
  have hkeep : ∀ k, (g (t1 + 1 + k)).pos i = m ∧ eventStop (g (t1 + 1 + k)) i = m := by
    intro k
    induction k with
    | zero => exact hpos
    | succ k ih =>
      exact elg_keep_step hr (t1 + 1 + k) (hInv _ (by omega)) i ih.1 ih.2
  refine ⟨t1 + 1, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact hkeep k

/-- The start of the phase satisfies the invariant. -/
theorem elg_init {n : ℕ} {g : NState n} {A B : P}
    (hm : (2 : ℝ)⁻¹ • (A + B) ∈ segment ℝ A B)
    (hpts : eventPoints g = {A, (2 : ℝ)⁻¹ • (A + B), B})
    (hready : ∀ i, Stationary g i ∧
        (∀ τ cf r, g.ph i = .looked τ cf r → r.1 = g.lt i) ∧
        (g.pos i = (2 : ℝ)⁻¹ • (A + B) → g.lt i = cE) ∧
        (g.pos i ≠ (2 : ℝ)⁻¹ • (A + B) → g.lt i = cM)) :
    ElgInv A B ((2 : ℝ)⁻¹ • (A + B)) g := by
  have hmem : ∀ i, g.pos i ∈ ({A, (2 : ℝ)⁻¹ • (A + B), B} : Finset P) := fun i => by
    rw [← hpts]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨fun i => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have h := hmem i
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h <;> rw [h]
    · exact left_mem_segment ℝ A B
    · exact hm
    · exact right_mem_segment ℝ A B
  · have hst := (hready i).1
    unfold Stationary at hst
    rcases hph : g.ph i with _ | ⟨τ, cf, r⟩ | y
    · rw [elg_es_idle hph]; exact left_mem_segment ℝ _ _
    · simp only [hph] at hst
      rw [elg_es_looked hph, hst.1, hst.2, elg_stop_self]; exact left_mem_segment ℝ _ _
    · simp only [hph] at hst
      rw [elg_es_moving hph, hst]; exact left_mem_segment ℝ _ _
  · by_cases h : g.pos i = (2 : ℝ)⁻¹ • (A + B)
    · exact Or.inr ⟨(hready i).2.2.1 h, h⟩
    · exact Or.inl ((hready i).2.2.2 h)
  · intro τ cf r hph
    have hst := (hready i).1
    unfold Stationary at hst
    simp only [hph] at hst
    exact ⟨hst.1, Or.inr hst.2, Or.inl ((hready i).2.1 τ cf r hph)⟩
  · have hmid : (2 : ℝ)⁻¹ • (A + B) ∈ eventPoints g := by
      rw [hpts]; simp
    unfold eventPoints at hmid
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hmid
    exact ⟨j, (hready j).2.2.1 hj⟩

theorem event_line_gather {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P}
    (hr : NRun g tr out ev) (T : ℕ) {A B : P} (hAB : A ≠ B)
    (hpts : eventPoints (g T) = {A, (2 : ℝ)⁻¹ • (A + B), B})
    (hready : ∀ i, Stationary (g T) i ∧
        (∀ τ cf r, (g T).ph i = .looked τ cf r → r.1 = (g T).lt i) ∧
        ((g T).pos i = (2 : ℝ)⁻¹ • (A + B) → (g T).lt i = cE) ∧
        ((g T).pos i ≠ (2 : ℝ)⁻¹ • (A + B) → (g T).lt i = cM)) :
    ∃ U ≥ T, GatheredAtRest (g U) := by
  have _h := hAB
  have hm : (2 : ℝ)⁻¹ • (A + B) ∈ segment ℝ A B := by
    refine ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [smul_add]
  have h0 : ElgInv A B ((2 : ℝ)⁻¹ • (A + B)) (g T) := elg_init hm hpts hready
  have hInv : ∀ t, T ≤ t → ElgInv A B ((2 : ℝ)⁻¹ • (A + B)) (g t) := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact elg_inv_run hr hm T h0 k
  have hdone := fun i => elg_robot_done hr T hInv i
  choose u hu using hdone
  refine ⟨T + Finset.univ.sup u, by omega, (2 : ℝ)⁻¹ • (A + B), fun i => hu i _ ?_⟩
  have := Finset.le_sup (f := u) (Finset.mem_univ i)
  omega

end MobilityMatters.Survey.Gathering.NakaiN
