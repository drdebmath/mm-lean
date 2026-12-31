module

public import MobilityMatters.Common.FiniteTrace

@[expose] public section

/-!
# Coverage with finite deterministic control

This file isolates the finite-control step used by the known-size exploration bridge. A finite
deterministic control has an ultimately periodic state sequence. If the position update is a
state-dependent displacement in a finite additive group, eventual stopping and surjectivity
require at least as many control states as positions.

The theorem is deliberately stated for additive positions, so a ring model can instantiate it
with its cyclic additive group without assumptions about graph ports or a robot's view.
-/

namespace MobilityMatters.Common.FiniteControlCoverage

private theorem state_repeat {C : Type*} [Fintype C]
    (c : ℕ → C) :
    ∃ i j, i < j ∧ j ≤ Fintype.card C ∧ c i = c j := by
  let f : Fin (Fintype.card C + 1) → C := fun t => c t.val
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hcard := Fintype.card_le_of_injective f hinj
    simp at hcard
  have hnotinj' : ¬ ∀ a b : Fin (Fintype.card C + 1), f a = f b → a = b := hnotinj
  push Not at hnotinj'
  obtain ⟨a, b, heq, hab⟩ := hnotinj'
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a.val, b.val, h, by omega, heq⟩
  · exact ⟨b.val, a.val, h, by omega, heq.symm⟩

private theorem state_repeat_forward {C : Type*}
    (step : C → C) (c : ℕ → C) (hc : ∀ t, c (t + 1) = step (c t))
    {i j : ℕ} (hij : c i = c j) :
    ∀ n, c (i + n) = c (j + n) := by
  intro n
  induction n with
  | zero => simpa using hij
  | succ n ih =>
      calc
        c (i + (n + 1)) = c ((i + n) + 1) := by congr 1
        _ = step (c (i + n)) := hc (i + n)
        _ = step (c (j + n)) := congrArg step ih
        _ = c ((j + n) + 1) := (hc (j + n)).symm
        _ = c (j + (n + 1)) := by congr 1

private theorem state_repeat_periodic {C : Type*}
    (step : C → C) (c : ℕ → C) (hc : ∀ t, c (t + 1) = step (c t))
    {i p : ℕ}
    (hperiod : c i = c (i + p)) :
    ∀ t, i ≤ t → c t = c (t + p) := by
  intro t hit
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hit
  have h := state_repeat_forward step c hc hperiod n
  simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

private theorem state_repeat_periodic_multiple {C : Type*}
    (step : C → C) (c : ℕ → C) (hc : ∀ t, c (t + 1) = step (c t))
    {i p : ℕ}
    (hperiod : c i = c (i + p)) :
    ∀ t q, i ≤ t → c t = c (t + q * p) := by
  intro t q hit
  induction q with
  | zero => simp
  | succ q ih =>
      have hnext : i ≤ t + q * p := by omega
      calc
        c t = c (t + q * p) := ih
        _ = c (t + q * p + p) :=
          state_repeat_periodic step c hc hperiod (t + q * p) hnext
        _ = c (t + (q + 1) * p) := by
          rw [Nat.succ_mul]
          simp [Nat.add_assoc]

/-- A finite deterministic control cannot cover a finite additive position space and stop
eventually when each control state determines a fixed displacement. -/
theorem card_le_of_stopped_surjective
    {C A : Type*} [Fintype C] [Fintype A] [AddCommGroup A]
    (step : C → C) (displacement : C → A)
    (control : ℕ → C) (position : ℕ → A)
    (hcontrol : ∀ t, control (t + 1) = step (control t))
    (hposition : ∀ t, position (t + 1) = position t + displacement (control t))
    (hstop : ∃ T, ∀ t, T ≤ t → position t = position T)
    (hcover : Function.Surjective position) :
    Fintype.card A ≤ Fintype.card C := by
  obtain ⟨i, j, hij, hj, hrepeat⟩ := state_repeat control
  let p := j - i
  have hp : 0 < p := by dsimp [p]; omega
  have hperiod : control i = control (i + p) := by
    have : j = i + p := by dsimp [p]; omega
    simpa [this] using hrepeat
  obtain ⟨T, hstable⟩ := hstop
  have hfuture : ∀ t, i ≤ t → displacement (control t) = 0 := by
    intro t hit
    let q := T
    have hlarge : T ≤ t + q * p := by
      have hm : T ≤ T * p := Nat.le_mul_of_pos_right T hp
      dsimp [q]
      omega
    have hstate := state_repeat_periodic_multiple step control hcontrol hperiod t q hit
    have hpos0 := hstable (t + q * p) hlarge
    have hpos1 := hstable (t + q * p + 1) (by omega)
    have hstep := hposition (t + q * p)
    have hzero : displacement (control (t + q * p)) = 0 := by
      rw [hpos0, hpos1] at hstep
      have : position T + displacement (control (t + q * p)) = position T + 0 := by
        simpa using hstep.symm
      simpa using add_left_cancel this
    rw [← hstate] at hzero
    exact hzero
  have hstable' : ∀ t, i ≤ t → position t = position i := by
    intro t hit
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hit
    induction n with
    | zero => simp
    | succ n ih =>
        rw [show i + (n + 1) = (i + n) + 1 by omega, hposition]
        rw [hfuture (i + n) (by omega)]
        simpa [add_assoc] using ih
  have hsurjPrefix : Function.Surjective (fun t : Fin (i + 1) => position t.val) := by
    intro a
    obtain ⟨t, ht⟩ := hcover a
    by_cases hti : t < i
    · exact ⟨⟨t, by omega⟩, ht⟩
    · exact ⟨⟨i, by omega⟩, (hstable' t (by omega)).symm.trans ht⟩
  have hcard := Fintype.card_le_of_surjective _ hsurjPrefix
  have hbound : i + 1 ≤ Fintype.card C := by omega
  exact le_trans (by simpa using hcard) (by simpa using hbound)

end MobilityMatters.Common.FiniteControlCoverage
