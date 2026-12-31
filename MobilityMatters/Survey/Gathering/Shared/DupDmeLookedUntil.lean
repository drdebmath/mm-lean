module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventCore

@[expose] public section

/-!
# Shared Look/Compute fairness helpers (hub task 7776)

`EventDirtyAfterS` (`dme_*`) and `EventSim` (`esr_*`) proved the same chain:
an event concerns robot `i` (`dupEvAbout`), the other robots are untouched
by an event not about them (`dup_other`), an idle / looked phase is preserved
by events other than the matching Look / Compute (`dup_idle_step`,
`dup_looked_step`), and fairness then yields a later Compute for a held Look
(`dup_looked_until`) and a later Look after an idle phase (`dup_exists_look`).
The statements and proofs were identical up to the file-local prefix, and
both files import only `EventCore`, so the single proof lives here and each
file keeps its old public name as a thin wrapper.
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open Nakai (cS cM cE)

/-- The event concerns robot `i`. -/
def dupEvAbout {n : ℕ} (e : Ev n P) (i : Fin n) : Prop :=
  e = .look i ∨ e = .compute i ∨ (∃ q, e = .progress i q) ∨ e = .arrive i

theorem dup_other {n : ℕ} {G : NState n} {τs : Fin n → ℝ} {o : Fin n → Fin 3 × P} {e : Ev n P}
    {i : Fin n} (h : ¬ dupEvAbout e i) :
    (eventStep G τs o e).pos i = G.pos i ∧ (eventStep G τs o e).lt i = G.lt i ∧
      (eventStep G τs o e).ph i = G.ph i := by
  rcases e with _ | j | j | ⟨j, q⟩ | j
  · exact ⟨rfl, rfl, rfl⟩
  all_goals
    have hij : i ≠ j := by
      rintro rfl; exact h (by simp [dupEvAbout])
    rcases hph : G.ph j with _ | ⟨τ, cf, r⟩ | y <;> simp only [eventStep, hph] <;>
      (try split_ifs) <;> simp [Function.update_of_ne hij]

theorem dup_idle_step {n : ℕ} {G : NState n} {τs : Fin n → ℝ} {o : Fin n → Fin 3 × P} {e : Ev n P}
    {i : Fin n} (h : G.ph i = .idle) (hne : e ≠ .look i) : (eventStep G τs o e).ph i = .idle := by
  by_cases hab : dupEvAbout e i
  · rcases hab with rfl | rfl | ⟨q, rfl⟩ | rfl
    · exact absurd rfl hne
    all_goals simp [eventStep, h]
  · rw [(dup_other hab).2.2, h]

theorem dup_looked_step {n : ℕ} {G : NState n} {τs : Fin n → ℝ} {o : Fin n → Fin 3 × P} {e : Ev n P}
    {i : Fin n} {τ : ℝ} {cf : Fin n → P × Fin 3} {r : Fin 3 × P}
    (h : G.ph i = .looked τ cf r) (hne : e ≠ .compute i) :
    (eventStep G τs o e).ph i = .looked τ cf r := by
  by_cases hab : dupEvAbout e i
  · rcases hab with rfl | rfl | ⟨q, rfl⟩ | rfl
    · simp [eventStep, h]
    · exact absurd rfl hne
    · simp [eventStep, h]
    · simp [eventStep, h]
  · rw [(dup_other hab).2.2, h]

theorem dup_looked_until {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) (i : Fin n)
    (a : ℕ) {τ : ℝ} {cf : Fin n → P × Fin 3} {r : Fin 3 × P}
    (ha : (g a).ph i = .looked τ cf r) :
    ∃ s ≥ a, ev s = .compute i ∧ (g s).ph i = .looked τ cf r := by
  by_contra hne
  push Not at hne
  have hstay : ∀ s ≥ a, (g s).ph i = .looked τ cf r := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact ha
    | succ s hs ih =>
      rw [hr.step s]
      exact dup_looked_step ih (fun he => hne s hs he ih)
  obtain ⟨t, ht, -, y, hy⟩ := hr.fair i a
  rw [hstay t ht] at hy
  cases hy

theorem dup_exists_look {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) (i : Fin n)
    (a : ℕ) : ∃ s ≥ a, ev s = .look i ∧ (g s).ph i = .idle := by
  obtain ⟨t1, ht1, he1, y1, hy1⟩ := hr.fair i a
  have hid : (g (t1 + 1)).ph i = .idle := by
    rw [hr.step t1, he1]; simp [eventStep, hy1]
  by_contra hne
  push Not at hne
  have hstay : ∀ s ≥ t1 + 1, (g s).ph i = .idle := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact hid
    | succ s hs ih =>
      rw [hr.step s]
      exact dup_idle_step ih (fun he => hne s (by omega) he ih)
  obtain ⟨t2, ht2, -, y, hy⟩ := hr.fair i (t1 + 1)
  rw [hstay t2 ht2] at hy
  cases hy

end MobilityMatters.Survey.Gathering.NakaiN
