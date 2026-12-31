module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventCore

@[expose] public section

/-!
# Preserve settled gathering under every event

| Source | Lean name | Status |
| --- | --- | --- |
| Nakai et al. (2021), Algorithm 5, p. 23 | `event_line_stable` | PROVED |
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open Nakai (cS cM cE)

/-- A non-rigid stop from a point to itself stays at the point. -/
theorem els_stop_self (p : P) (τ δ : ℝ) : stopPoint p p τ δ = p := by
  unfold stopPoint
  split_ifs <;> simp

/-- On a single occupied point, every colour branch of LUMI keeps the destination. -/
theorem els_lumiN_dest (S : Sp) (x : P) (o : Fin 3) (tb : Bool) (hk : (pts S).card = 1) :
    (lumiN S x o tb).2 = x := by
  have hn : ∀ c, num S c ≤ 1 := fun c => by
    unfold num
    rw [← hk]
    exact Finset.card_filter_le _ _
  have h1 := hn cS
  have h2 := hn cE
  unfold lumiN
  dsimp only
  split_ifs <;> first | rfl | (exfalso; omega)

/-- In a gathered state every legal Look outcome stays at the gathering point. -/
theorem els_out {n : ℕ} (g : NState n) (q : P) (hq : ∀ i, g.pos i = q) (i : Fin n)
    (b : Bool) (r : Fin 3 × P)
    (h : Out4 (eventSupport g) (g.pos i) (g.lt i) b r) : r.2 = q := by
  have hpts : pts (eventSupport g) = {q} := by
    ext z
    simp only [pts, eventSupport, eventSnap, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨a, ⟨j, rfl⟩, rfl⟩
      exact hq j
    · rintro rfl
      exact ⟨_, ⟨i, rfl⟩, hq i⟩
  have hcol : Col (pts (eventSupport g)) := by
    rw [hpts]
    intro a ha b' hb c hc
    rw [Finset.mem_singleton] at ha hb hc
    rw [ha, hb, hc]
    simp [Nakai.orient, Nakai.cross]
  have hcard : (pts (eventSupport g)).card = 1 := by
    rw [hpts]
    simp
  unfold Out4 at h
  simp only [hcol, ↓reduceIte] at h
  rw [h, els_lumiN_dest _ _ _ _ hcard]
  exact hq i

/-- One event preserves a settled gathering at the same point. -/
theorem els_step {n : ℕ} (g : NState n) (tr : Fin n → ℝ) (out : Fin n → Fin 3 × P)
    (e : Ev n P) (q : P) (hI : ∀ i, g.pos i = q ∧ eventStop g i = q)
    (hleg : ∀ i, e = .look i → g.ph i = .idle →
      ∃ b, Out4 (eventSupport g) (g.pos i) (g.lt i) b (out i)) :
    ∀ i, (eventStep g tr out e).pos i = q ∧ eventStop (eventStep g tr out e) i = q := by
  have hq : ∀ i, g.pos i = q := fun i => (hI i).1
  cases e with
  | idle =>
    intro i
    simp only [eventStep]
    exact hI i
  | look j =>
    rcases hph : g.ph j with _ | ⟨τ, cf, r⟩ | y
    · obtain ⟨b, hb⟩ := hleg j rfl hph
      have hr := els_out g q hq j b _ hb
      intro i
      simp only [eventStep, hph]
      refine ⟨hq i, ?_⟩
      by_cases hij : i = j
      · rw [hij]
        simp [eventStop, eventSnap, hq j, hr, els_stop_self]
      · simpa [eventStop, Function.update_of_ne hij] using (hI i).2
    · intro i
      simp only [eventStep, hph]
      exact hI i
    · intro i
      simp only [eventStep, hph]
      exact hI i
  | compute j =>
    rcases hph : g.ph j with _ | ⟨τ, cf, r⟩ | y
    · intro i
      simp only [eventStep, hph]
      exact hI i
    · intro i
      simp only [eventStep, hph]
      refine ⟨hq i, ?_⟩
      have hj := (hI j).2
      simp only [eventStop, hph] at hj
      by_cases hij : i = j
      · rw [hij]
        simpa [eventStop] using hj
      · simpa [eventStop, Function.update_of_ne hij] using (hI i).2
    · intro i
      simp only [eventStep, hph]
      exact hI i
  | progress j q' =>
    rcases hph : g.ph j with _ | ⟨τ, cf, r⟩ | y
    · intro i
      simp only [eventStep, hph]
      exact hI i
    · intro i
      simp only [eventStep, hph]
      exact hI i
    · have hy := (hI j).2
      simp only [eventStop, hph] at hy
      simp only [eventStep, hph]
      split_ifs with hm
      · rw [hq j, hy, segment_same] at hm
        have hq' : q' = q := hm
        have hpos' : ∀ i, Function.update g.pos j q' i = q := by
          intro i
          by_cases hij : i = j
          · rw [hij]
            simp [hq']
          · rw [Function.update_of_ne hij]
            exact hq i
        intro i
        refine ⟨hpos' i, ?_⟩
        have h2 := (hI i).2
        simp only [eventStop] at h2 ⊢
        rcases hp : g.ph i with _ | ⟨τ', cf', r'⟩ | y' <;> simp only [hp] at h2 ⊢ <;>
          first | exact h2 | exact hpos' i
      · exact hI
  | arrive j =>
    rcases hph : g.ph j with _ | ⟨τ, cf, r⟩ | y
    · intro i
      simp only [eventStep, hph]
      exact hI i
    · intro i
      simp only [eventStep, hph]
      exact hI i
    · have hy := (hI j).2
      simp only [eventStop, hph] at hy
      intro i
      simp only [eventStep, hph]
      by_cases hij : i = j
      · rw [hij]
        simp [eventStop, hy]
      · refine ⟨?_, ?_⟩
        · rw [Function.update_of_ne hij]
          exact hq i
        · simpa [eventStop, Function.update_of_ne hij] using (hI i).2

theorem event_line_stable {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P}
    (hr : NRun g tr out ev) (T : ℕ) (hG : GatheredAtRest (g T)) :
    ∃ q, ∀ t ≥ T, ∀ i, (g t).pos i = q := by
  obtain ⟨q, hq⟩ := hG
  refine ⟨q, ?_⟩
  have key : ∀ k, ∀ i, (g (T + k)).pos i = q ∧ eventStop (g (T + k)) i = q := by
    intro k
    induction k with
    | zero => exact hq
    | succ k ih =>
      have hs := hr.step (T + k)
      show ∀ i, (g (T + k + 1)).pos i = q ∧ eventStop (g (T + k + 1)) i = q
      rw [hs]
      exact els_step (g (T + k)) (tr (T + k)) (out (T + k)) (ev (T + k)) q ih
        (fun i he hph => hr.legalLook (T + k) i he hph)
  intro t ht i
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact (key k i).1

end MobilityMatters.Survey.Gathering.NakaiN
