module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventLineCycleStepGE

@[expose] public section

/-!
# Clean midpoint cycle: gathering at an endpoint completes

| Source | Lean name | Status |
| --- | --- | --- |
| Nakai et al. (2021), Algorithm 5, pp. 23–24; Lemma 16, pp. 25–28 | `cyc_liveG` | PROVED |

The gathering phase `CyG` persists (`cyl_inv`, from `cyc_stepG`). After each robot's next idle
Look no S robot holds the stale midpoint Look (`cyl_ns_step`), so S and E robots rest at `X`
(`cyl_S_settled`, `cyl_E_settled`). An S robot's idle Look either finds every robot non-M at
`X` (then the robots are gathered at rest) or turns it E (`cyl_mark_step`, `cyl_E_stay`); S is
never created (`cyl_S_from`). With no S robot every idle Look heads to `X`, so every stop reaches
`X` and stays there (`cyl_robot_done`, the pattern of `elg_robot_done`).
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open Nakai (cS cM cE)

/-! ## Helpers (prefix `cyl_`) -/

/-- The gathering phase persists along the run. -/
theorem cyl_inv {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B X : P}
    (hAB : A ≠ B) (t0 : ℕ) (hC : ∀ i, CyC A B (g t0) i) (hG : CyG A B X (g t0)) :
    ∀ k, (∀ i, CyC A B (g (t0 + k)) i) ∧ CyG A B X (g (t0 + k)) := by
  intro k
  induction k with
  | zero => exact ⟨hC, hG⟩
  | succ k ih =>
    show (∀ i, CyC A B (g (t0 + k + 1)) i) ∧ CyG A B X (g (t0 + k + 1))
    rw [hr.step (t0 + k)]
    exact cyc_stepG hAB ih.1 ih.2 (hr.legalLook (t0 + k))

/-- An S robot without the stale midpoint Look rests at `X`. -/
theorem cyl_S_settled {n : ℕ} {A B X : P} {g : NState n} (hC : ∀ i, CyC A B g i)
    (hG : CyG A B X g) (i : Fin n) (hS : g.lt i = cS)
    (hns : ∀ τ cf, g.ph i ≠ .looked τ cf (cM, cyM A B)) :
    g.pos i = X ∧ eventStop g i = X := by
  have hp := hG.sAt i hS
  refine ⟨hp, ?_⟩
  rcases hph : g.ph i with _ | ⟨τ, cf, r⟩ | y
  · rw [elg_es_idle hph, hp]
  · rw [elg_es_looked hph, (hC i).snap τ cf r hph, hp]
    rcases hG.sLook i τ cf r hS hph with rfl | rfl | rfl
    · exact elg_stop_self _ _ _
    · exact absurd hph (hns τ cf)
    · exact elg_stop_self _ _ _
  · rw [elg_es_moving hph, (hC i).sMove hS y hph, hp]

/-- An E robot rests at `X`. -/
theorem cyl_E_settled {n : ℕ} {A B X : P} {g : NState n} (hC : ∀ i, CyC A B g i)
    (hG : CyG A B X g) (i : Fin n) (hE : g.lt i = cE) :
    g.pos i = X ∧ eventStop g i = X :=
  ⟨hG.eAt i hE, (cyo_stat_stop ((hC i).eStat hE)).trans (hG.eAt i hE)⟩

/-- No Look while gathering creates the stale midpoint Look of an S robot. -/
theorem cyl_ns_step {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B X : P}
    (hAB : A ≠ B) (t : ℕ) (hC : ∀ i, CyC A B (g t) i) (hG : CyG A B X (g t)) (i : Fin n)
    (h : (g t).lt i = cS → ∀ τ cf, (g t).ph i ≠ .looked τ cf (cM, cyM A B)) :
    (g (t + 1)).lt i = cS → ∀ τ cf, (g (t + 1)).ph i ≠ .looked τ cf (cM, cyM A B) := by
  intro hS τ cf hph
  rcases elg_R hr t i with ⟨_, hl, hph'⟩ | ⟨he, hid, _, hl, cf', _, hph'⟩ |
    ⟨τ', cf', r, _, _, _, hph'⟩ | ⟨y, _, _, _, hph'⟩ | ⟨y, _, _, _, hph'⟩
  · rw [hl] at hS; rw [hph'] at hph; exact h hS τ cf hph
  · rw [hl] at hS
    rw [hph'] at hph
    obtain ⟨-, -, hro⟩ := NPhase.looked.inj hph
    obtain ⟨b, hb⟩ := hr.legalLook t i he hid
    rcases (cyc_outG hAB hC hG i b _ hb).1 hS with h1 | ⟨h1, -⟩
    · rw [hro] at h1
      exact cyg_ME (congrArg Prod.fst h1)
    · rw [hro] at h1
      exact cyg_SM.symm (congrArg Prod.fst h1)
  · rw [hph'] at hph; cases hph
  · rw [hph'] at hph; cases hph
  · rw [hph'] at hph; cases hph

/-- An S robot was S before. -/
theorem cyl_S_from {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B X : P}
    (t : ℕ) (hC : ∀ i, CyC A B (g t) i) (hG : CyG A B X (g t)) (i : Fin n)
    (hS : (g (t + 1)).lt i = cS) : (g t).lt i = cS := by
  rcases elg_R hr t i with ⟨_, hl, _⟩ | ⟨_, _, _, hl, _⟩ | ⟨τ, cf, r, hph, _, hl, _⟩ |
    ⟨y, _, _, hl, _⟩ | ⟨y, _, _, hl, _⟩
  · rw [← hl]; exact hS
  · rw [← hl]; exact hS
  · rw [hl] at hS
    rcases cyo_fin3 ((g t).lt i) with h1 | h1 | h1
    · exact h1
    · rcases hG.mLook i τ cf r h1 hph with rfl | rfl | ⟨rfl, -⟩
      · exact absurd hS.symm cyg_SM
      · exact absurd hS.symm cyg_SM
      · exact absurd hS.symm cyg_SE
    · exact absurd (hS.symm.trans ((hC i).eLook h1 τ cf r hph)) cyg_SE
  · rw [← hl]; exact hS
  · rw [← hl]; exact hS

/-- An E robot stays E. -/
theorem cyl_E_stay {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B : P}
    (t : ℕ) (hC : ∀ i, CyC A B (g t) i) (i : Fin n) (hE : (g t).lt i = cE) :
    (g (t + 1)).lt i = cE := by
  rcases elg_R hr t i with ⟨_, hl, _⟩ | ⟨_, _, _, hl, _⟩ | ⟨τ, cf, r, hph, _, hl, _⟩ |
    ⟨y, _, _, hl, _⟩ | ⟨y, _, _, hl, _⟩
  · rw [hl]; exact hE
  · rw [hl]; exact hE
  · rw [hl]; exact (hC i).eLook hE τ cf r hph
  · rw [hl]; exact hE
  · rw [hl]; exact hE

/-- A robot that is E, or S holding the Look `(E, X)`, keeps this (per robot `cyg_G_mark`). -/
theorem cyl_mark_step {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B X : P}
    (t : ℕ) (hC : ∀ i, CyC A B (g t) i) (i : Fin n)
    (h : (g t).lt i = cE ∨ ((g t).lt i = cS ∧ ∃ τ cf, (g t).ph i = .looked τ cf (cE, X))) :
    (g (t + 1)).lt i = cE ∨
      ((g (t + 1)).lt i = cS ∧ ∃ τ cf, (g (t + 1)).ph i = .looked τ cf (cE, X)) := by
  rcases h with hjE | ⟨hjS, τ0, cf0, hph0⟩
  · exact Or.inl (cyl_E_stay hr t hC i hjE)
  · rcases elg_R hr t i with ⟨_, hl, hph⟩ | ⟨_, hid, _, hl, _⟩ | ⟨τ, cf, r, hph, _, hl, _⟩ |
      ⟨y, hph, _, hl, _⟩ | ⟨y, hph, _, hl, _⟩
    · right
      exact ⟨by rw [hl]; exact hjS, τ0, cf0, by rw [hph]; exact hph0⟩
    · rw [hph0] at hid; cases hid
    · left
      have h1 := hph.symm.trans hph0
      obtain ⟨-, -, hro⟩ := NPhase.looked.inj h1
      exact hl.trans (congrArg Prod.fst hro)
    · have h1 := hph.symm.trans hph0; cases h1
    · have h1 := hph.symm.trans hph0; cases h1

/-- From time `T` on, every idle Look heads to `m`. -/
abbrev CylD {n : ℕ} (g : ℕ → NState n) (out : ℕ → Fin n → Fin 3 × P) (ev : ℕ → Ev n P)
    (m : P) (T : ℕ) : Prop :=
  ∀ t, T ≤ t → ∀ i, ev t = .look i → (g t).ph i = .idle → (out t i).2 = m

theorem cyl_dist_step {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {m : P}
    (t : ℕ) (i : Fin n) (hd : ev t = .look i → (g t).ph i = .idle → (out t i).2 = m) :
    dist (eventStop (g (t + 1)) i) m ≤ dist (eventStop (g t) i) m ∧
    (ev t = .look i → (g t).ph i = .idle → eventStop (g t) i ≠ m →
      eventStop (g (t + 1)) i = m ∨
        dist (eventStop (g (t + 1)) i) m + 1 ≤ dist (eventStop (g t) i) m) := by
  by_cases hl : ev t = .look i ∧ (g t).ph i = .idle
  · obtain ⟨he, hidle⟩ := hl
    have h1 : eventStop (g (t + 1)) i = stopPoint ((g t).pos i) (out t i).2 (tr t i) 1 := by
      rw [hr.step t, he]; exact elg_look_ph _ _ _ i hidle
    rw [h1, elg_es_idle hidle, hd he hidle]
    have hseg := dist_add_dist_of_mem_segment (stopPoint_mem_segment ((g t).pos i) m (tr t i) 1)
    have hnn : 0 ≤ dist ((g t).pos i) (stopPoint ((g t).pos i) m (tr t i) 1) := dist_nonneg
    refine ⟨by linarith, fun _ _ _ => ?_⟩
    rcases stopPoint_reaches_or_far ((g t).pos i) m (tr t i) 1 with h2 | h2
    · exact Or.inl h2
    · right; linarith
  · rcases elg_stop_cases (elg_R hr t i) with h | ⟨he, hidle, _⟩
    · exact ⟨le_of_eq (by rw [h]), fun he hidle _ => (hl ⟨he, hidle⟩).elim⟩
    · exact (hl ⟨he, hidle⟩).elim

theorem cyl_keep_step {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {m : P}
    (t : ℕ) (i : Fin n) (hd : ev t = .look i → (g t).ph i = .idle → (out t i).2 = m)
    (hp : (g t).pos i = m) (hs : eventStop (g t) i = m) :
    (g (t + 1)).pos i = m ∧ eventStop (g (t + 1)) i = m := by
  have hstop : eventStop (g (t + 1)) i = m := by
    by_cases hl : ev t = .look i ∧ (g t).ph i = .idle
    · obtain ⟨he, hidle⟩ := hl
      rw [hr.step t, he, elg_look_ph _ _ _ i hidle, hd he hidle, hp]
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

theorem cyl_mono {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {m : P}
    (T : ℕ) (hD : CylD g out ev m T) (i : Fin n) (t : ℕ) (ht : T ≤ t) :
    ∀ k, dist (eventStop (g (t + k)) i) m ≤ dist (eventStop (g t) i) m := by
  intro k
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    exact le_trans (cyl_dist_step hr (t + k) i (hD (t + k) (by omega) i)).1 ih

theorem cyl_reach {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {m : P}
    (T : ℕ) (hD : CylD g out ev m T) (i : Fin n) :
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
      exact cyl_mono hr T hD i t ht k
    by_cases h1 : eventStop (g t1) i = m
    · exact ⟨t1, ht1, h1⟩
    rcases (cyl_dist_step hr t1 i (hD t1 (by omega) i)).2 he hidle h1 with h2 | h2
    · exact ⟨t1 + 1, by omega, h2⟩
    · obtain ⟨t', ht', h'⟩ := ih (t1 + 1) (by omega) (by push_cast at hd; linarith)
      exact ⟨t', by omega, h'⟩

theorem cyl_robot_done {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {m : P}
    (T : ℕ) (hD : CylD g out ev m T) (i : Fin n) :
    ∃ u, ∀ t, u ≤ t → (g t).pos i = m ∧ eventStop (g t) i = m := by
  obtain ⟨t0, ht0, h0⟩ :=
    cyl_reach hr T hD i ⌈dist (eventStop (g T) i) m⌉₊ T (le_refl T) (Nat.le_ceil _)
  have hstay : ∀ k, eventStop (g (t0 + k)) i = m := fun k => by
    have h := cyl_mono hr T hD i t0 ht0 k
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
      exact cyl_keep_step hr (t1 + 1 + k) i (hD _ (by omega) i) ih.1 ih.2
  refine ⟨t1 + 1, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact hkeep k

/-- Gathering at an endpoint completes: all robots end at rest on one point. -/
theorem cyc_liveG {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) (hn : 3 ≤ n)
    {A B X : P} (hAB : A ≠ B) (t0 : ℕ) (hC : ∀ i, CyC A B (g t0) i)
    (hG : CyG A B X (g t0)) :
    ∃ U ≥ t0, GatheredAtRest (g U) := by
  have _hn := hn
  have hI : ∀ t, t0 ≤ t → (∀ i, CyC A B (g t) i) ∧ CyG A B X (g t) := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact cyl_inv hr hAB t0 hC hG k
  by_contra hno
  have hno' : ∀ U, t0 ≤ U → ¬ GatheredAtRest (g U) := fun U hU h => hno ⟨U, hU, h⟩
  -- Phase A: no stale midpoint Look after each robot's next idle Look.
  have hA : ∀ i, ∃ s, t0 ≤ s ∧ ∀ t, s ≤ t →
      ((g t).lt i = cS → ∀ τ cf, (g t).ph i ≠ .looked τ cf (cM, cyM A B)) := by
    intro i
    obtain ⟨s, hs, -, hid⟩ := elg_idle_look hr i t0
    refine ⟨s, hs, fun t ht => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction k with
    | zero =>
      intro _ τ cf h
      rw [Nat.add_zero, hid] at h
      cases h
    | succ k ih =>
      exact cyl_ns_step hr hAB (s + k) (hI _ (by omega)).1 (hI _ (by omega)).2 i
        (ih (by omega))
  choose s hs0 hs using hA
  set T1 := t0 + Finset.univ.sup s with hT1
  have hsT : ∀ i, s i ≤ T1 := fun i => by
    have := Finset.le_sup (f := s) (Finset.mem_univ i)
    omega
  -- Phase B: every robot is eventually never S.
  have hB : ∀ i, ∃ u, ∀ t, u ≤ t → (g t).lt i ≠ cS := by
    intro i
    obtain ⟨t, ht, he, hid⟩ := elg_idle_look hr i T1
    have htt : t0 ≤ t := by omega
    by_cases hS : (g t).lt i = cS
    · obtain ⟨b, hb⟩ := hr.legalLook t i he hid
      rcases (cyc_outG hAB (hI t htt).1 (hI t htt).2 i b _ hb).1 hS with h1 | ⟨-, hall⟩
      · have hph1 : (g (t + 1)).ph i = .looked (tr t i) (eventSnap (g t)) (out t i) := by
          rw [hr.step t, he]; simp only [eventStep, hid]; exact Function.update_self _ _ _
        have hl1 : (g (t + 1)).lt i = (g t).lt i := by
          rw [hr.step t, he]; simp only [eventStep, hid]
        have hQ : ∀ k, (g (t + 1 + k)).lt i = cE ∨ ((g (t + 1 + k)).lt i = cS ∧
            ∃ τ cf, (g (t + 1 + k)).ph i = .looked τ cf (cE, X)) := by
          intro k
          induction k with
          | zero => exact Or.inr ⟨hl1.trans hS, tr t i, eventSnap (g t), hph1.trans (by rw [h1])⟩
          | succ k ih => exact cyl_mark_step hr (t + 1 + k) (hI _ (by omega)).1 i ih
        obtain ⟨t2, ht2, -, y, hy⟩ := hr.fair i (t + 1)
        have hE2 : (g t2).lt i = cE := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht2
          rcases hQ k with h2 | ⟨-, τ, cf, h2⟩
          · exact h2
          · rw [hy] at h2; cases h2
        refine ⟨t2, fun t' ht' => ?_⟩
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht'
        have hEk : (g (t2 + k)).lt i = cE := by
          induction k with
          | zero => exact hE2
          | succ k ih => exact cyl_E_stay hr (t2 + k) (hI _ (by omega)).1 i (ih (by omega))
        exact fun h => cyg_SE (h.symm.trans hEk)
      · exfalso
        refine hno' t htt ⟨X, fun j => ?_⟩
        rcases cyo_fin3 ((g t).lt j) with h1 | h1 | h1
        · exact cyl_S_settled (hI t htt).1 (hI t htt).2 j h1
            (hs j t (by have := hsT j; omega) h1)
        · exact absurd h1 (hall j).1
        · exact cyl_E_settled (hI t htt).1 (hI t htt).2 j h1
    · refine ⟨t, fun t' ht' => ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht'
      induction k with
      | zero => exact hS
      | succ k ih =>
        intro h
        exact ih (by omega) (cyl_S_from hr (t + k) (hI _ (by omega)).1 (hI _ (by omega)).2 i h)
  choose u hu using hB
  set T2 := T1 + Finset.univ.sup u with hT2
  have hnoS : ∀ t, T2 ≤ t → ∀ j, (g t).lt j ≠ cS := fun t ht j => by
    have := Finset.le_sup (f := u) (Finset.mem_univ j)
    exact hu j t (by omega)
  -- Phase C: every idle Look heads to `X`.
  have hD : CylD g out ev X T2 := by
    intro t ht i he hid
    have htt : t0 ≤ t := by omega
    obtain ⟨b, hb⟩ := hr.legalLook t i he hid
    obtain ⟨-, o2, o3⟩ := cyc_outG hAB (hI t htt).1 (hI t htt).2 i b _ hb
    rcases cyo_fin3 ((g t).lt i) with h1 | h1 | h1
    · exact absurd h1 (hnoS t ht i)
    · rcases o2 h1 with ⟨h2, -⟩ | h2 | ⟨-, j, hj⟩
      · rw [h2]
      · rw [h2]
      · exact absurd hj (hnoS t ht j)
    · rw [o3 h1]
  choose v hv using fun i => cyl_robot_done hr T2 hD i
  refine hno' (T2 + Finset.univ.sup v) (by omega) ⟨X, fun i => hv i _ ?_⟩
  have := Finset.le_sup (f := v) (Finset.mem_univ i)
  omega

end MobilityMatters.Survey.Gathering.NakaiN
