module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation

@[expose] public section

/-!
# Shared helpers for the Dobrev token protocol (cleanup batch 15, hub #4635)

One copy of helper lemmas that were proved several times across
`MobilityMatters/Survey/BlackHoleSearch/Tokens*.lean`. They live in the namespace of
`TokensProtocolImplementation`, which every user already opens.

| statement | Lean name |
|---|---|
| `arrive` keeps the control stack | `arrive_stk` |
| `arrive` keeps the map | `arrive_map` |
| `coreRule` unfolded on a decodable state | `coreRule_of_decode` |
| a 2-connected instance has a node outside any two given nodes | `exists_ne_ne` |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.TokenPlaces

/-- `arrive` leaves the control stack unchanged (it only updates `pending` and `trace`). -/
theorem arrive_stk (u : NView) (m : Mem) : (arrive u m).stk = m.stk := by
  unfold arrive; split
  · rfl
  · split <;> rfl

/-- `arrive` leaves the map unchanged (it only updates `pending` and `trace`). -/
theorem arrive_map (u : NView) (m : Mem) : (arrive u m).map = m.map := by
  unfold arrive; split
  · rfl
  · split <;> rfl

/-- `coreRule` on a state that decodes to `m0`: arrival bookkeeping, the R4 trigger, then the
interpreter's reply turned into a rule output. -/
theorem coreRule_of_decode (N Δ s : ℕ) (u : NView) (m0 : Mem)
    (hd : Encodable.decode (α := Mem) s = some m0) :
    coreRule N Δ s u =
      match exec N Δ u 256 (r4auto u (arrive u m0)) with
      | .act o a wf m' =>
        match a with
        | .wait => ⟨o, Encodable.encode m', .wait, wf, none⟩
        | .go p =>
          if p < u.degree then ⟨o, Encodable.encode { m' with pending := some p }, .go p, wf, none⟩
          else ⟨o, Encodable.encode m', .wait, wf, none⟩
      | .fin g m' => ⟨none, Encodable.encode m', .stop, [], some g⟩
      | .ctl m' => ⟨none, Encodable.encode m', .wait, [], none⟩ := by
  simp only [coreRule, hd]
  rfl

/-- Outside two nodes there is a third (`TwoConnected` gives at least three nodes). -/
theorem exists_ne_ne (w : GraphInst) (a c : Fin w.n) : ∃ x : Fin w.n, x ≠ a ∧ x ≠ c := by
  by_contra H
  push Not at H
  have hsub : (Finset.univ : Finset (Fin w.n)) ⊆ {a, c} := by
    intro x _
    by_cases hx : x = a
    · simp [hx]
    · simp [H x hx]
  have h1 := Finset.card_le_card hsub
  have h2 : ({a, c} : Finset (Fin w.n)).card ≤ 2 := Finset.card_le_two
  have h3 := w.twoConnected.1
  simp only [Finset.card_univ, Fintype.card_fin] at h1 h3
  omega

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
