module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventLineCycleStepGE

@[expose] public section

/-!
# Clean midpoint cycle: the M-to-E phase reaches all E

| Source | Lean name | Status |
| --- | --- | --- |
| Nakai et al. (2021), Algorithm 5, pp. 23–24; Lemma 16, pp. 25–28 | `cyc_liveE` | PROVED |

`CyC` and `CyE` persist while some robot is not E (`cyc_stepE`), so the first all-E time
(`Nat.find`) has them. If no time is all E (`cle_false`): E is permanent and E robots stay put
(`cle_Eat`); an idle Look with an E outcome makes the robot E (`cle_look_E`). If two E robots
sit at distinct points, every M robot's next idle Look has an E outcome (`cyc_outE`) and it
turns E (`cle_caseA`). Otherwise all E robots sit at one point `p`; every M Look aims at `p`,
so every robot settles at `p` (`cle_done`, the argument of `elg_robot_done`), and then an M
Look must be E (`cle_caseB`). So every robot turns E, a contradiction.
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open Nakai (cS cM cE)

/-! ## Helpers (prefix `cle_`) -/

/-- An E robot stays E and stays put. -/
theorem cle_E_keep {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B : P}
    (t : ℕ) (hC : ∀ i, CyC A B (g t) i) (i : Fin n) (h : (g t).lt i = cE) :
    (g (t + 1)).lt i = cE ∧ (g (t + 1)).pos i = (g t).pos i := by
  rcases elg_R hr t i with ⟨hp, hl, _⟩ | ⟨_, _, hp, hl, _⟩ | ⟨τ, cf, r, hph, hp, hl, _⟩ |
    ⟨y, hph, hp, hl, _⟩ | ⟨y, hph, hp, hl, _⟩
  · exact ⟨hl.trans h, hp⟩
  · exact ⟨hl.trans h, hp⟩
  · exact ⟨hl.trans ((hC i).eLook h τ cf r hph), hp⟩
  · have hy := (cyg_st_mov hph).1 ((hC i).eStat h)
    exact ⟨hl.trans h, cyg_prog_pos hy hp⟩
  · have hy := (cyg_st_mov hph).1 ((hC i).eStat h)
    exact ⟨hl.trans h, hp.trans hy⟩

theorem cle_Eat {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B : P}
    {t0 : ℕ} (hI : ∀ t, t0 ≤ t → (∀ i, CyC A B (g t) i) ∧ CyE A B (g t))
    {t t' : ℕ} (ht : t0 ≤ t) (htt : t ≤ t') {i : Fin n} (h : (g t).lt i = cE) :
    (g t').lt i = cE ∧ (g t').pos i = (g t).pos i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le htt
  induction k with
  | zero => exact ⟨h, rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 := cle_E_keep hr (t + k) (hI (t + k) (by omega)).1 i h1
    exact ⟨h3.1, h3.2.trans h2⟩

/-- A held Look with an E outcome makes the robot E where it stands. -/
theorem cle_looked {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B : P}
    {t0 : ℕ} (hI : ∀ t, t0 ≤ t → (∀ i, CyC A B (g t) i) ∧ CyE A B (g t))
    {s : ℕ} (hs : t0 ≤ s) {i : Fin n} {τ : ℝ} {cf : Fin n → P × Fin 3} {r : Fin 3 × P}
    (hL : (g s).ph i = .looked τ cf r) (hr1 : r.1 = cE) :
    ∃ t ≥ s, (g t).lt i = cE ∧ (g t).pos i = (g s).pos i := by
  have hP : ∀ k, ((g (s + k)).ph i = .looked τ cf r ∧ (g (s + k)).pos i = (g s).pos i) ∨
      ((g (s + k)).lt i = cE ∧ (g (s + k)).pos i = (g s).pos i) := by
    intro k
    induction k with
    | zero => exact Or.inl ⟨hL, rfl⟩
    | succ k ih =>
      show ((g (s + k + 1)).ph i = .looked τ cf r ∧ (g (s + k + 1)).pos i = (g s).pos i) ∨
        ((g (s + k + 1)).lt i = cE ∧ (g (s + k + 1)).pos i = (g s).pos i)
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases elg_R hr (s + k) i with ⟨hp, _, hph⟩ | ⟨_, hid, _⟩ |
          ⟨τ', cf', r', hph2, hp, hl, _⟩ | ⟨y, hph2, _⟩ | ⟨y, hph2, _⟩
        · exact Or.inl ⟨hph.trans h1, hp.trans h2⟩
        · rw [h1] at hid; cases hid
        · have hrr := (NPhase.looked.inj (hph2.symm.trans h1)).2.2
          refine Or.inr ⟨?_, hp.trans h2⟩
          rw [hl, hrr, hr1]
        · rw [h1] at hph2; cases hph2
        · rw [h1] at hph2; cases hph2
      · have h3 := cle_E_keep hr (s + k) (hI (s + k) (by omega)).1 i h1
        exact Or.inr ⟨h3.1, h3.2.trans h2⟩
  obtain ⟨t1, ht1, _, y, hy⟩ := hr.fair i s
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht1
  rcases hP k with ⟨h1, _⟩ | h1
  · rw [h1] at hy; cases hy
  · exact ⟨s + k, Nat.le_add_right s k, h1⟩

/-- An idle Look with an E outcome makes the robot E where it stands. -/
theorem cle_look_E {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B : P}
    {t0 : ℕ} (hI : ∀ t, t0 ≤ t → (∀ i, CyC A B (g t) i) ∧ CyE A B (g t))
    {t : ℕ} (ht : t0 ≤ t) {i : Fin n} (he : ev t = .look i) (hid : (g t).ph i = .idle)
    (h1 : (out t i).1 = cE) :
    ∃ t' ≥ t, (g t').lt i = cE ∧ (g t').pos i = (g t).pos i := by
  have hs : g (t + 1) = { g t with
      ph := Function.update (g t).ph i (.looked (tr t i) (eventSnap (g t)) (out t i)) } := by
    rw [hr.step t, he]; simp only [eventStep, hid]
  have hph : (g (t + 1)).ph i = .looked (tr t i) (eventSnap (g t)) (out t i) := by
    rw [hs]; exact Function.update_self _ _ _
  have hp : (g (t + 1)).pos i = (g t).pos i := by rw [hs]
  obtain ⟨t', ht', h', hp'⟩ := cle_looked hr hI (by omega) hph h1
  exact ⟨t', by omega, h', hp'.trans hp⟩

/-- Legal outcomes of an idle M robot while some robot is not E. -/
theorem cle_out {n : ℕ} {A B : P} (hAB : A ≠ B) {g : NState n}
    (hC : ∀ i, CyC A B g i) (hE : CyE A B g) (hne : ∃ j, g.lt j ≠ cE) {i : Fin n}
    {r : Fin 3 × P} (hb : ∃ b, Out4 (eventSupport g) (g.pos i) (g.lt i) b r)
    (hM : g.lt i = cM) :
    r.1 = cE ∨ (r.1 = cM ∧ (∀ j, g.lt j = cE → g.pos j = r.2) ∧ ∃ j, g.pos j ≠ r.2) := by
  obtain ⟨b, hb⟩ := hb
  rcases (cyc_outE hAB hC hE hne i b r hb).2 hM with h | ⟨h1, -, h3, h4⟩
  · left; rw [h]
  · exact Or.inr ⟨h1, h3, h4⟩

/-! ## Settling at a point (the argument of `elg_robot_done`, with the outcome as hypothesis) -/

theorem cle_dist_step {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {p : P}
    (t : ℕ) (i : Fin n) (hO : ev t = .look i → (g t).ph i = .idle → (out t i).2 = p) :
    dist (eventStop (g (t + 1)) i) p ≤ dist (eventStop (g t) i) p ∧
    (ev t = .look i → (g t).ph i = .idle → eventStop (g t) i ≠ p →
      eventStop (g (t + 1)) i = p ∨
        dist (eventStop (g (t + 1)) i) p + 1 ≤ dist (eventStop (g t) i) p) := by
  by_cases hl : ev t = .look i ∧ (g t).ph i = .idle
  · obtain ⟨he, hidle⟩ := hl
    have h1 : eventStop (g (t + 1)) i = stopPoint ((g t).pos i) (out t i).2 (tr t i) 1 := by
      rw [hr.step t, he]; exact elg_look_ph _ _ _ i hidle
    have hd : (out t i).2 = p := hO he hidle
    rw [h1, elg_es_idle hidle, hd]
    have hseg := dist_add_dist_of_mem_segment (stopPoint_mem_segment ((g t).pos i) p (tr t i) 1)
    have hnn : 0 ≤ dist ((g t).pos i) (stopPoint ((g t).pos i) p (tr t i) 1) := dist_nonneg
    refine ⟨by linarith, fun _ _ _ => ?_⟩
    rcases stopPoint_reaches_or_far ((g t).pos i) p (tr t i) 1 with h2 | h2
    · exact Or.inl h2
    · right; linarith
  · rcases elg_stop_cases (elg_R hr t i) with h | ⟨he, hidle, _⟩
    · exact ⟨le_of_eq (by rw [h]), fun he hidle _ => (hl ⟨he, hidle⟩).elim⟩
    · exact (hl ⟨he, hidle⟩).elim

theorem cle_keep_step {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {p : P}
    (t : ℕ) (i : Fin n) (hO : ev t = .look i → (g t).ph i = .idle → (out t i).2 = p)
    (hp : (g t).pos i = p) (hs : eventStop (g t) i = p) :
    (g (t + 1)).pos i = p ∧ eventStop (g (t + 1)) i = p := by
  have hstop : eventStop (g (t + 1)) i = p := by
    by_cases hl : ev t = .look i ∧ (g t).ph i = .idle
    · obtain ⟨he, hidle⟩ := hl
      have hd : (out t i).2 = p := hO he hidle
      rw [hr.step t, he, elg_look_ph _ _ _ i hidle, hd, hp]
      exact elg_stop_self p _ _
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

theorem cle_mono {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {p : P}
    (T : ℕ) (i : Fin n)
    (hO : ∀ t, T ≤ t → ev t = .look i → (g t).ph i = .idle → (out t i).2 = p)
    (t : ℕ) (ht : T ≤ t) :
    ∀ k, dist (eventStop (g (t + k)) i) p ≤ dist (eventStop (g t) i) p := by
  intro k
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    exact le_trans (cle_dist_step hr (t + k) i (hO (t + k) (by omega))).1 ih

theorem cle_reach {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {p : P}
    (T : ℕ) (i : Fin n)
    (hO : ∀ t, T ≤ t → ev t = .look i → (g t).ph i = .idle → (out t i).2 = p) :
    ∀ N : ℕ, ∀ t, T ≤ t → dist (eventStop (g t) i) p ≤ N →
      ∃ t' ≥ t, eventStop (g t') i = p := by
  intro N
  induction N with
  | zero =>
    intro t _ hd
    exact ⟨t, le_refl t, dist_le_zero.1 (by exact_mod_cast hd)⟩
  | succ N ih =>
    intro t ht hd
    by_cases h0 : eventStop (g t) i = p
    · exact ⟨t, le_refl t, h0⟩
    obtain ⟨t1, ht1, he, hidle⟩ := elg_idle_look hr i t
    have hmono : dist (eventStop (g t1) i) p ≤ dist (eventStop (g t) i) p := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht1
      exact cle_mono hr T i hO t ht k
    by_cases h1 : eventStop (g t1) i = p
    · exact ⟨t1, ht1, h1⟩
    rcases (cle_dist_step hr t1 i (hO t1 (by omega))).2 he hidle h1 with h2 | h2
    · exact ⟨t1 + 1, by omega, h2⟩
    · obtain ⟨t', ht', h'⟩ := ih (t1 + 1) (by omega) (by push_cast at hd; linarith)
      exact ⟨t', by omega, h'⟩

theorem cle_done {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {p : P}
    (T : ℕ) (i : Fin n)
    (hO : ∀ t, T ≤ t → ev t = .look i → (g t).ph i = .idle → (out t i).2 = p) :
    ∃ u, ∀ t, u ≤ t → (g t).pos i = p ∧ eventStop (g t) i = p := by
  obtain ⟨t0, ht0, h0⟩ :=
    cle_reach hr T i hO ⌈dist (eventStop (g T) i) p⌉₊ T (le_refl T) (Nat.le_ceil _)
  have hstay : ∀ k, eventStop (g (t0 + k)) i = p := fun k => by
    have h := cle_mono hr T i hO t0 ht0 k
    rw [h0, dist_self] at h
    exact dist_le_zero.1 h
  obtain ⟨t1, ht1, ha, y, hy⟩ := hr.fair i t0
  have hpos : (g (t1 + 1)).pos i = p ∧ eventStop (g (t1 + 1)) i = p := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht1
    have hs := hstay k
    rw [elg_es_moving hy] at hs
    have hph : (g (t0 + k + 1)).ph i = .idle ∧ (g (t0 + k + 1)).pos i = y := by
      rw [hr.step (t0 + k), ha]
      simp only [eventStep, hy]
      exact ⟨Function.update_self _ _ _, Function.update_self _ _ _⟩
    refine ⟨hph.2.trans hs, ?_⟩
    rw [elg_es_idle hph.1, hph.2, hs]
  have hkeep : ∀ k, (g (t1 + 1 + k)).pos i = p ∧ eventStop (g (t1 + 1 + k)) i = p := by
    intro k
    induction k with
    | zero => exact hpos
    | succ k ih =>
      exact cle_keep_step hr (t1 + 1 + k) i (hO _ (by omega)) ih.1 ih.2
  refine ⟨t1 + 1, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact hkeep k

/-! ## No all-E time is impossible -/

/-- When all E robots sit at one point `p`, every robot settles at `p`. -/
theorem cle_atp {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B : P}
    (hAB : A ≠ B) {t0 : ℕ} (hI : ∀ t, t0 ≤ t → (∀ i, CyC A B (g t) i) ∧ CyE A B (g t))
    (hne : ∀ t, t0 ≤ t → ∃ j, (g t).lt j ≠ cE) {p : P}
    (hB : ∀ t, t0 ≤ t → ∀ j, (g t).lt j = cE → (g t).pos j = p)
    (hE0 : ∃ j, ∀ t, t0 ≤ t → (g t).lt j = cE) (k : Fin n) :
    ∃ u, ∀ t, u ≤ t → (g t).pos k = p := by
  by_cases hk : ∃ t, t0 ≤ t ∧ (g t).lt k = cE
  · obtain ⟨t1, ht1, h1⟩ := hk
    exact ⟨t1, fun t ht => hB t (by omega) k (cle_Eat hr hI ht1 ht h1).1⟩
  · push Not at hk
    have hO : ∀ t, t0 ≤ t → ev t = .look k → (g t).ph k = .idle → (out t k).2 = p := by
      intro t ht he hid
      obtain ⟨hC, hE⟩ := hI t ht
      have hM : (g t).lt k = cM := by
        rcases cyo_fin3 ((g t).lt k) with h | h | h
        · exact absurd h (hE.noS k)
        · exact h
        · exact absurd h (hk t ht)
      rcases cle_out hAB hC hE (hne t ht) (hr.legalLook t k he hid) hM with h | ⟨-, h2, -⟩
      · obtain ⟨t', ht', h', -⟩ := cle_look_E hr hI ht he hid h
        exact absurd h' (hk t' (by omega))
      · obtain ⟨j, hj⟩ := hE0
        rw [← h2 j (hj t ht)]; exact hB t ht j (hj t ht)
    obtain ⟨u, hu⟩ := cle_done hr t0 k hO
    exact ⟨u, fun t ht => (hu t ht).1⟩

/-- Two E robots at distinct points: every robot turns E. -/
theorem cle_caseA {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B : P}
    (hAB : A ≠ B) {t0 : ℕ} (hI : ∀ t, t0 ≤ t → (∀ i, CyC A B (g t) i) ∧ CyE A B (g t))
    (hne : ∀ t, t0 ≤ t → ∃ j, (g t).lt j ≠ cE) {t1 : ℕ} (ht1 : t0 ≤ t1) {j k : Fin n}
    (hj : (g t1).lt j = cE) (hk : (g t1).lt k = cE) (hjk : (g t1).pos j ≠ (g t1).pos k)
    (i : Fin n) : ∃ t, t0 ≤ t ∧ (g t).lt i = cE := by
  obtain ⟨t, ht, he, hid⟩ := elg_idle_look hr i t1
  have htt : t0 ≤ t := by omega
  obtain ⟨hC, hE⟩ := hI t htt
  rcases cyo_fin3 ((g t).lt i) with h | h | h
  · exact absurd h (hE.noS i)
  · rcases cle_out hAB hC hE (hne t htt) (hr.legalLook t i he hid) h with h1 | ⟨-, h2, -⟩
    · obtain ⟨t', ht', h', -⟩ := cle_look_E hr hI htt he hid h1
      exact ⟨t', by omega, h'⟩
    · obtain ⟨hj1, hj2⟩ := cle_Eat hr hI ht1 ht hj
      obtain ⟨hk1, hk2⟩ := cle_Eat hr hI ht1 ht hk
      exact absurd (hj2.symm.trans ((h2 j hj1).trans ((h2 k hk1).symm.trans hk2))) hjk
  · exact ⟨t, htt, h⟩

/-- All E robots at one point: every robot turns E. -/
theorem cle_caseB {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B : P}
    (hAB : A ≠ B) {t0 : ℕ} (hI : ∀ t, t0 ≤ t → (∀ i, CyC A B (g t) i) ∧ CyE A B (g t))
    (hne : ∀ t, t0 ≤ t → ∃ j, (g t).lt j ≠ cE)
    (hB2 : ∀ t, t0 ≤ t → ∀ j k, (g t).lt j = cE → (g t).lt k = cE →
      (g t).pos j = (g t).pos k)
    (i : Fin n) : ∃ t, t0 ≤ t ∧ (g t).lt i = cE := by
  obtain ⟨j0, hj0⟩ := (hI t0 le_rfl).2.someE
  have hE0 : ∀ t, t0 ≤ t → (g t).lt j0 = cE ∧ (g t).pos j0 = (g t0).pos j0 :=
    fun t ht => cle_Eat hr hI le_rfl ht hj0
  have hB : ∀ t, t0 ≤ t → ∀ j, (g t).lt j = cE → (g t).pos j = (g t0).pos j0 :=
    fun t ht j hj => (hB2 t ht j j0 hj (hE0 t ht).1).trans (hE0 t ht).2
  have hall := fun k => cle_atp hr hAB hI hne hB ⟨j0, fun t ht => (hE0 t ht).1⟩ k
  choose u hu using hall
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht, he, hid⟩ := elg_idle_look hr i (Finset.univ.sup u + t0)
  have htt : t0 ≤ t := by omega
  have hpos : ∀ k, (g t).pos k = (g t0).pos j0 := fun k =>
    hu k t (le_trans (Finset.le_sup (f := u) (Finset.mem_univ k)) (by omega))
  obtain ⟨hC, hE⟩ := hI t htt
  have hM : (g t).lt i = cM := by
    rcases cyo_fin3 ((g t).lt i) with h | h | h
    · exact absurd h (hE.noS i)
    · exact h
    · exact absurd h (hcon t htt)
  rcases cle_out hAB hC hE (hne t htt) (hr.legalLook t i he hid) hM with h | ⟨-, h2, j, hj⟩
  · obtain ⟨t', ht', h', -⟩ := cle_look_E hr hI htt he hid h
    exact hcon t' (by omega) h'
  · apply hj
    rw [hpos j, ← h2 j0 (hE0 t htt).1]
    exact (hpos j0).symm

/-- The M-to-E phase cannot keep a non-E robot forever. -/
theorem cle_false {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B : P}
    (hAB : A ≠ B) {t0 : ℕ} (hI : ∀ t, t0 ≤ t → (∀ i, CyC A B (g t) i) ∧ CyE A B (g t))
    (hne : ∀ t, t0 ≤ t → ∃ j, (g t).lt j ≠ cE) : False := by
  have hev : ∀ i, ∃ t, t0 ≤ t ∧ (g t).lt i = cE := by
    by_cases hA : ∃ t1, t0 ≤ t1 ∧ ∃ j k, (g t1).lt j = cE ∧ (g t1).lt k = cE ∧
        (g t1).pos j ≠ (g t1).pos k
    · obtain ⟨t1, ht1, j, k, hj, hk, hjk⟩ := hA
      exact cle_caseA hr hAB hI hne ht1 hj hk hjk
    · push Not at hA
      exact cle_caseB hr hAB hI hne hA
  choose f hf0 hf using hev
  obtain ⟨j, hj⟩ := hne (Finset.univ.sup f + t0) (by omega)
  exact hj (cle_Eat hr hI (hf0 j)
    (le_trans (Finset.le_sup (f := f) (Finset.mem_univ j)) (by omega)) (hf j)).1

/-- `CyC` and `CyE` persist while some robot is not E. -/
theorem cle_inv {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B : P}
    (hAB : A ≠ B) {t0 : ℕ} (hC : ∀ i, CyC A B (g t0) i) (hE : CyE A B (g t0)) :
    ∀ k, (∀ s, s < k → ∃ j, (g (t0 + s)).lt j ≠ cE) →
      (∀ i, CyC A B (g (t0 + k)) i) ∧ CyE A B (g (t0 + k)) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨hC, hE⟩
  | succ k ih =>
    intro hs
    obtain ⟨hC1, hE1⟩ := ih (fun s hs' => hs s (by omega))
    show (∀ i, CyC A B (g (t0 + k + 1)) i) ∧ CyE A B (g (t0 + k + 1))
    rw [hr.step (t0 + k)]
    exact cyc_stepE hAB hC1 hE1 (hs k (by omega)) (hr.legalLook (t0 + k))

/-- The M-to-E phase reaches a state where every robot is E. -/
theorem cyc_liveE {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) (hn : 3 ≤ n)
    {A B : P} (hAB : A ≠ B) (t0 : ℕ) (hC : ∀ i, CyC A B (g t0) i) (hE : CyE A B (g t0)) :
    ∃ U ≥ t0, (∀ i, CyC A B (g U) i) ∧ CyE A B (g U) ∧ ∀ i, (g U).lt i = cE := by
  have _h := hn
  by_cases hex : ∃ U, t0 ≤ U ∧ ∀ i, (g U).lt i = cE
  · have hspec := Nat.find_spec hex
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hspec.1
    have hI := cle_inv hr hAB hC hE k (fun s hs => by
      by_contra h
      push Not at h
      exact Nat.find_min hex (show t0 + s < Nat.find hex by omega) ⟨by omega, h⟩)
    rw [← hk] at hI
    exact ⟨Nat.find hex, hspec.1, hI.1, hI.2, hspec.2⟩
  · push Not at hex
    have hI : ∀ t, t0 ≤ t → (∀ i, CyC A B (g t) i) ∧ CyE A B (g t) := by
      intro t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      exact cle_inv hr hAB hC hE k (fun s _ => hex (t0 + s) (by omega))
    exact (cle_false hr hAB hI hex).elim

end MobilityMatters.Survey.Gathering.NakaiN
