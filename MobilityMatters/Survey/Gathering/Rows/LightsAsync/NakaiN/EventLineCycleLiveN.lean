module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventLineCycleStepN
public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventLineGather

@[expose] public section

/-!
# Clean midpoint cycle: the S-to-M phase ends

| Source | Lean name | Status |
| --- | --- | --- |
| Nakai et al. (2021), Algorithm 5, pp. 23–24; Lemma 16, pp. 25–28 | `cyc_liveN` | PROVED |

If the S-to-M phase held forever from `T`, every S robot's idle Look (fairness,
`elg_idle_look`) would select `(M, midpoint)` (`cyc_outN`, an `(E, x)` outcome contradicts
`CyN.sLook` at the next state), its held Look is computed before its next arrival, and M is
permanent in the phase; once every robot is M, an idle Look selects `(E, pos)` and its Compute
contradicts `CyN.noE`. Every event keeps `CyC` and leaves the phase only for `CyG A`, `CyG B` or
`CyE` (`cyc_stepN`).
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open Nakai (cS cM cE)

/-! ## Helpers (prefix `cyl_`) -/

/-- Only a Compute of a held Look changes a robot's colour. -/
theorem cyl_lt {n : ℕ} (g : NState n) (tr : Fin n → ℝ) (out : Fin n → Fin 3 × P) (e : Ev n P)
    (i : Fin n) :
    (eventStep g tr out e).lt i = g.lt i ∨ ∃ τ cf r, e = .compute i ∧ g.ph i = .looked τ cf r ∧
      (eventStep g tr out e).lt i = r.1 := by
  cases e with
  | idle => exact Or.inl rfl
  | look j =>
    left
    rcases hph : g.ph j with _ | ⟨τ, cf, r⟩ | y <;> simp only [eventStep, hph]
  | compute j =>
    by_cases hij : i = j
    · subst hij
      rcases hph : g.ph i with _ | ⟨τ, cf, r⟩ | y
      · exact Or.inl (by simp only [eventStep, hph])
      · exact Or.inr ⟨τ, cf, r, rfl, rfl, by simp [eventStep, hph]⟩
      · exact Or.inl (by simp only [eventStep, hph])
    · left
      rcases hph : g.ph j with _ | ⟨τ, cf, r⟩ | y <;>
        simp [eventStep, hph, hij]
  | progress j q =>
    left
    rcases hph : g.ph j with _ | ⟨τ, cf, r⟩ | y <;> simp only [eventStep, hph]
    split_ifs <;> rfl
  | arrive j =>
    left
    rcases hph : g.ph j with _ | ⟨τ, cf, r⟩ | y <;> simp only [eventStep, hph]

/-- A held Look stays held until its Compute. -/
theorem cyl_ph_looked {n : ℕ} {g : NState n} {tr : Fin n → ℝ} {out : Fin n → Fin 3 × P}
    {e : Ev n P} {i : Fin n} {τ : ℝ} {cf : Fin n → P × Fin 3} {r : Fin 3 × P}
    (h : g.ph i = .looked τ cf r) (he : e ≠ .compute i) :
    (eventStep g tr out e).ph i = .looked τ cf r := by
  cases e with
  | idle => exact h
  | look j =>
    by_cases hij : i = j
    · subst hij; simp [eventStep, h]
    · rcases hph : g.ph j with _ | ⟨τ', cf', r'⟩ | y <;>
        simp [eventStep, hph, hij, h]
  | compute j =>
    by_cases hij : i = j
    · subst hij; exact absurd rfl he
    · rcases hph : g.ph j with _ | ⟨τ', cf', r'⟩ | y <;>
        simp [eventStep, hph, hij, h]
  | progress j q =>
    by_cases hij : i = j
    · subst hij; simp [eventStep, h]
    · rcases hph : g.ph j with _ | ⟨τ', cf', r'⟩ | y <;> simp only [eventStep, hph] <;>
        (try split_ifs) <;> simp [h]
  | arrive j =>
    by_cases hij : i = j
    · subst hij; simp [eventStep, h]
    · rcases hph : g.ph j with _ | ⟨τ', cf', r'⟩ | y <;>
        simp [eventStep, hph, hij, h]

/-- An idle Look holds the selected outcome and keeps the colour. -/
theorem cyl_look {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {t : ℕ} {i : Fin n}
    (he : ev t = .look i) (hi : (g t).ph i = .idle) :
    (g (t + 1)).ph i = .looked (tr t i) (eventSnap (g t)) (out t i) ∧
      (g (t + 1)).lt i = (g t).lt i := by
  rw [hr.step t, he]
  constructor <;> simp [eventStep, hi]

/-- A held Look is computed before the robot's next arrival (fairness). -/
theorem cyl_held {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {s : ℕ} {i : Fin n}
    {τ : ℝ} {cf : Fin n → P × Fin 3} {r : Fin 3 × P} (h : (g s).ph i = .looked τ cf r) :
    ∃ t ≥ s, (g (t + 1)).lt i = r.1 := by
  have key : ∀ k, (g (s + k)).ph i = .looked τ cf r ∨ ∃ t ≥ s, (g (t + 1)).lt i = r.1 := by
    intro k
    induction k with
    | zero => exact Or.inl h
    | succ k ih =>
      rcases ih with h1 | h1
      · by_cases he : ev (s + k) = .compute i
        · right
          refine ⟨s + k, by omega, ?_⟩
          rw [hr.step (s + k), he]
          simp [eventStep, h1]
        · left
          show (g (s + k + 1)).ph i = _
          rw [hr.step (s + k)]
          exact cyl_ph_looked h1 he
      · exact Or.inr h1
  obtain ⟨t2, ht2, -, y, hy⟩ := hr.fair i s
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht2
  rcases key k with h1 | h1
  · rw [h1] at hy; cases hy
  · exact h1

/-- In the S-to-M phase an M robot stays M. -/
theorem cyl_Mstep {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B : P} (t : ℕ)
    (hN0 : CyN A B (g t)) (hN1 : CyN A B (g (t + 1))) (i : Fin n) (hM : (g t).lt i = cM) :
    (g (t + 1)).lt i = cM := by
  rw [hr.step t] at hN1 ⊢
  rcases cyl_lt (g t) (tr t) (out t) (ev t) i with h | ⟨τ, cf, r, -, hph, h⟩
  · rw [h, hM]
  · rcases (hN0.mLook i τ cf r hM hph).2 with hro | ⟨hro, -⟩
    · rw [h, hro]
    · exfalso
      apply hN1.noE i
      rw [h, hro]

/-- The S-to-M phase ends: gathering at an endpoint starts, or the M-to-E phase. -/
theorem cyc_liveN {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) (hn : 3 ≤ n)
    {A B : P} (hAB : A ≠ B) (T : ℕ) (hC : ∀ i, CyC A B (g T) i) (hN : CyN A B (g T)) :
    ∃ t ≥ T, (∀ i, CyC A B (g t) i) ∧
      (CyG A B A (g t) ∨ CyG A B B (g t) ∨ CyE A B (g t)) := by
  by_contra hno
  have hK : ∀ k, (∀ i, CyC A B (g (T + k)) i) ∧ CyN A B (g (T + k)) := by
    intro k
    induction k with
    | zero => exact ⟨hC, hN⟩
    | succ k ih =>
      have hL : CyLegal (g (T + k)) (out (T + k)) (ev (T + k)) :=
        fun i he hi => hr.legalLook (T + k) i he hi
      obtain ⟨hC', hor⟩ := cyc_stepN (tr := tr (T + k)) hAB ih.1 ih.2 hL
      rw [← hr.step (T + k)] at hC' hor
      show (∀ i, CyC A B (g (T + k + 1)) i) ∧ CyN A B (g (T + k + 1))
      rcases hor with h | h | h | h
      · exact ⟨hC', h⟩
      · exact (hno ⟨T + k + 1, by omega, hC', Or.inl h⟩).elim
      · exact (hno ⟨T + k + 1, by omega, hC', Or.inr (Or.inl h)⟩).elim
      · exact (hno ⟨T + k + 1, by omega, hC', Or.inr (Or.inr h)⟩).elim
  have hI : ∀ t ≥ T, (∀ i, CyC A B (g t) i) ∧ CyN A B (g t) := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact hK k
  -- M is permanent in the S-to-M phase.
  have hMk : ∀ t ≥ T, ∀ i, (g t).lt i = cM → ∀ k, (g (t + k)).lt i = cM := by
    intro t ht i hM k
    induction k with
    | zero => exact hM
    | succ k ih => exact cyl_Mstep hr (t + k) (hI _ (by omega)).2 (hI _ (by omega)).2 i ih
  -- (a) every robot becomes M.
  have hev : ∀ i, ∃ t ≥ T, (g t).lt i = cM := by
    intro i
    obtain ⟨t1, ht1, he, hid⟩ := elg_idle_look hr i T
    obtain ⟨hC1, hN1⟩ := hI t1 ht1
    rcases cyo_noE (fun ⟨k, hk⟩ => hN1.noE k hk) i with hS | hM
    · obtain ⟨b, hb⟩ := hr.legalLook t1 i he hid
      have ho := (cyc_outN hAB hC1 hN1 i b (out t1 i) hb).1 hS
      obtain ⟨hph, hlt⟩ := cyl_look hr he hid
      have hs := (hI (t1 + 1) (by omega)).2.sLook i _ _ _ (by rw [hlt, hS]) hph
      have h1 : (out t1 i).1 = cM := by
        rcases ho with h | ⟨h, -⟩
        · rw [h]
        · have e1 : (out t1 i).1 = cE := by rw [h]
          rcases hs with h' | h'
          · have e2 : (out t1 i).1 = cS := by rw [h']
            exact absurd (e1.symm.trans e2) (by decide)
          · have e2 : (out t1 i).1 = cM := by rw [h']
            exact absurd (e1.symm.trans e2) (by decide)
      obtain ⟨t, ht, hlt'⟩ := cyl_held hr hph
      exact ⟨t + 1, by omega, by rw [hlt', h1]⟩
    · exact ⟨t1, ht1, hM⟩
  -- (b) after every robot is M, a Look selects E and its Compute breaks `CyN.noE`.
  choose f hfT hfM using hev
  obtain ⟨tM, hTM, hfM'⟩ : ∃ tM, T ≤ tM ∧ ∀ i, f i ≤ tM :=
    ⟨max T (Finset.univ.sup f), le_max_left _ _,
      fun i => le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _)⟩
  have hall : ∀ t ≥ tM, ∀ i, (g t).lt i = cM := by
    intro t ht i
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_trans (hfM' i) ht)
    rw [hk]
    exact hMk (f i) (hfT i) i (hfM i) k
  obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨t3, ht3, he, hid⟩ := elg_idle_look hr i0 tM
  obtain ⟨hC3, hN3⟩ := hI t3 (by omega)
  obtain ⟨b, hb⟩ := hr.legalLook t3 i0 he hid
  have ho := (cyc_outN hAB hC3 hN3 i0 b (out t3 i0) hb).2 (hall t3 ht3 i0)
  have hE : (out t3 i0).1 = cE := by
    rcases ho with ⟨⟨j, hj⟩, -⟩ | ⟨-, h⟩
    · rw [hall t3 ht3 j] at hj; exact absurd hj (by decide)
    · rw [h]
  obtain ⟨hph, -⟩ := cyl_look hr he hid
  obtain ⟨t, ht, hlt⟩ := cyl_held hr hph
  exact (hI (t + 1) (by omega)).2.noE i0 (by rw [hlt, hE])

end MobilityMatters.Survey.Gathering.NakaiN
