module

public import MobilityMatters.Survey.Dispersion.AsvlStrength

@[expose] public section

/-!
# Asvl: the cases of the rule (layer 4, infrastructure) — 11 Nov 2026

For the core invariant (`proof/dispersion-next-rows.md` §9.7): what the rule does to

* every agent's `pin` (the arrival port of its move: `ruleCore_pin`);
* a settled agent (`ruleCore_settled_cases`): unchanged strength and rotor; captured by the
  strongest leader (new strength, rotor = the leader's port); or a rotor step together with the
  group's forward move;
* the strongest leader (`ruleCore_amax_rec`): stays a leader, new level, `port` = its port;
* any other non-settled agent (`ruleCore_other`): becomes a zombie with the same strength, or
  settles (on a node without a settled agent) with the strongest leader's new strength.
-/

namespace MobilityMatters.Survey.Dispersion.Asvl

open Classical

section rulecases

variable {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × Rec} {O : Multiset (ℕ × Rec)}

theorem ruleCore_pin : (ruleCore deg arr me O).1.pin = (ruleCore deg arr me O).2.map arr := by
  unfold ruleCore
  dsimp only
  rcases hl : amaxL (me ::ₘ O) with _ | l <;> rcases hs : settledOf (me ::ₘ O) with _ | s <;>
    simp only [hl, hs] <;> (try split_ifs) <;> (try split) <;> (try split_ifs) <;> rfl

/-- A settled agent with no strongest leader at its node, or alone: nothing changes. -/
theorem ruleCore_settled_plain (h : me.2.mode = .S)
    (hc : amaxL (me ::ₘ O) = none ∨ Multiset.card (me ::ₘ O) < 2) :
    (ruleCore deg arr me O).1.lv = me.2.lv ∧ (ruleCore deg arr me O).1.leader = me.2.leader ∧
      (ruleCore deg arr me O).1.last = me.2.last := by
  unfold ruleCore
  dsimp only
  rcases hl : amaxL (me ::ₘ O) with _ | l <;> rcases hs : settledOf (me ::ₘ O) with _ | s <;>
    simp only [hl, hs, h, ↓reduceIte] <;> (try exact ⟨rfl, rfl, rfl⟩)
  all_goals
    rcases hc with hc | hc
    · rw [hl] at hc; cases hc
    · rw [if_neg (by omega)]; exact ⟨rfl, rfl, rfl⟩

/-- A settled agent that is not a minion of the strongest leader is **captured**. -/
theorem ruleCore_settled_capture (h : me.2.mode = .S) {l : ℕ × Rec}
    (hl : amaxL (me ::ₘ O) = some l) (h2 : 2 ≤ Multiset.card (me ::ₘ O))
    (hm : ¬ (me.2.lv = newLv l (me ::ₘ O) ∧ me.2.leader = l.2.leader)) :
    (ruleCore deg arr me O).1.lv = newLv l (me ::ₘ O) ∧
      (ruleCore deg arr me O).1.leader = l.2.leader ∧
      (ruleCore deg arr me O).1.last = portOf l.2 := by
  unfold ruleCore
  dsimp only
  rcases hs : settledOf (me ::ₘ O) with _ | s <;>
    simp only [hl, hs, h, ↓reduceIte, h2, hm] <;> exact ⟨rfl, rfl, rfl⟩

/-- A minion of the strongest leader keeps its strength; its rotor advances exactly when the
group leaves forward (port = rotor, slot 0). -/
theorem ruleCore_settled_minion (h : me.2.mode = .S) {l : ℕ × Rec}
    (hl : amaxL (me ::ₘ O) = some l) (h2 : 2 ≤ Multiset.card (me ::ₘ O))
    (hm : me.2.lv = newLv l (me ::ₘ O) ∧ me.2.leader = l.2.leader) :
    (ruleCore deg arr me O).1.lv = me.2.lv ∧ (ruleCore deg arr me O).1.leader = me.2.leader ∧
      (ruleCore deg arr me O).1.last =
        (if portOf l.2 = me.2.last ∧ l.2.slot % 4 = 0 then (portOf l.2 + 1) % deg
          else me.2.last) := by
  unfold ruleCore
  dsimp only
  rcases hs : settledOf (me ::ₘ O) with _ | s <;>
    simp only [hl, hs, h, ↓reduceIte, h2, hm, and_self] <;>
    by_cases hp : portOf l.2 = me.2.last <;> by_cases hsl : l.2.slot % 4 = 0 <;>
    simp [hp, hsl, tick] <;> exact hm

/-- **The strongest leader**: stays a leader, takes the new level, records its port. -/
theorem ruleCore_amax_rec {l : ℕ × Rec} (hl : amaxL (me ::ₘ O) = some l) (h1 : me.1 = l.1)
    (hL : me.2.mode = .L) :
    (ruleCore deg arr me O).1.mode = .L ∧
      (ruleCore deg arr me O).1.lv = newLv l (me ::ₘ O) ∧
      (ruleCore deg arr me O).1.leader = me.2.leader ∧
      (ruleCore deg arr me O).1.port = some (portOf l.2) := by
  have hS : me.2.mode ≠ .S := by rw [hL]; decide
  unfold ruleCore
  dsimp only
  rcases hs : settledOf (me ::ₘ O) with _ | s <;> simp only [hl, hs, hS, h1, ↓reduceIte] <;>
    split_ifs <;> (try split) <;> simp [tick, hL]

/-- A non-settled agent other than the strongest leader becomes a zombie with the same level,
leader field and port, unless it settles. -/
theorem ruleCore_other_Z (hS : me.2.mode ≠ .S)
    (hnot : ∀ l, amaxL (me ::ₘ O) = some l → me.1 ≠ l.1)
    (hns : (ruleCore deg arr me O).1.mode ≠ .S) :
    (ruleCore deg arr me O).1.lv = me.2.lv ∧ (ruleCore deg arr me O).1.leader = me.2.leader ∧
      (ruleCore deg arr me O).1.port = me.2.port ∧
      ((ruleCore deg arr me O).1.mode = .Z ∨
        (amaxL (me ::ₘ O) = none ∧ settledOf (me ::ₘ O) = none)) := by
  unfold ruleCore at hns ⊢
  dsimp only at hns ⊢
  rcases hl : amaxL (me ::ₘ O) with _ | l <;> rcases hs : settledOf (me ::ₘ O) with _ | s <;>
    simp only [hl, hs, hS, ↓reduceIte] at hns ⊢
  · exact ⟨rfl, rfl, rfl, Or.inr ⟨trivial, trivial⟩⟩
  · split_ifs <;> exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
  all_goals
    have h1 := hnot l hl
    simp only [h1, ↓reduceIte] at hns ⊢
    split_ifs at hns ⊢ <;> first | exact ⟨rfl, rfl, rfl, Or.inl rfl⟩ | simp [tick] at hns

/-- A non-settled agent that settles takes the strongest leader's new strength and port. -/
theorem ruleCore_other_S (hS : me.2.mode ≠ .S) (hs : (ruleCore deg arr me O).1.mode = .S) :
    ∃ l, amaxL (me ::ₘ O) = some l ∧ settledOf (me ::ₘ O) = none ∧
      IsChosen me l (me ::ₘ O) ∧
      (ruleCore deg arr me O).1.lv = newLv l (me ::ₘ O) ∧
      (ruleCore deg arr me O).1.leader = l.2.leader ∧
      (ruleCore deg arr me O).1.last = portOf l.2 := by
  obtain ⟨l, hl, hso, hc, -⟩ := ruleCore_mode_S deg arr me O hS hs
  refine ⟨l, hl, hso, hc, ?_⟩
  unfold ruleCore
  dsimp only
  have h1 : me.1 ≠ l.1 := hc.1
  simp only [hl, hso, hS, h1, ↓reduceIte]
  have h2 : 2 ≤ (me ::ₘ O).card := by
    by_contra h2
    unfold ruleCore at hs; dsimp only at hs
    simp only [hl, hso, hS, h1, ↓reduceIte, h2] at hs
    simp [tick] at hs
  rw [if_pos h2, if_pos hc]
  exact ⟨rfl, rfl, rfl⟩

end rulecases

end MobilityMatters.Survey.Dispersion.Asvl
