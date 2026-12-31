module

public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPhases
public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyConvoyMask
public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyConvoyGather
public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyConvoyReturn

@[expose] public section

/-!
# The convoy: all lights meet at the root, then go home (hub task #2393 split)

| source | Lean name | status |
|---|---|---|
| [Chand2025Butterfly] §4, Phase 2, counting at each home (Euler-tour convoy) | `exists_bcounting` | PROVED (counting phase from `SideTree` and packed neighbour labels) |
| composition of the convoy phases | `convoy_cert` | PROVED |

The rule is `ButterflyConvoyRule.convoyRule` (see that file for the protocol). The proof composes
`mask_phase` (rounds `0..5`), `gather_phase` (rounds `5..7+4(n-1)`) and `return_phase` (from
`7+4(n-1)` on; everyone home at `9+8(n-1) ≤ 9n ≤ budget`). The time bound `O(n)` and the register
bound `O(D log n)` come from those lemmas; `0 < D` follows from a non-root agent's parent port.
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.ButterflyConvoy

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPhases

open MobilityMatters.Survey.SubgraphCountingAgents.ButterflyConvoyRule in
/-- The convoy rule has the counting certificate. -/
theorem convoy_cert : ∃ C : ℕ, BCountingCert convoyRule convoyOut C := by
  obtain ⟨C1, hM⟩ := ButterflyConvoyMask.mask_phase
  obtain ⟨C2, hG⟩ := ButterflyConvoyGather.gather_phase
  obtain ⟨C3, hR⟩ := ButterflyConvoyReturn.return_phase
  refine ⟨C1 + C2 + C3 + 9, ?_⟩
  intro w k R par side hn hbij htree h0
  let e : Fin k ≃ Fin w.n := Equiv.ofBijective (R.pos 0) hbij
  have he : ∀ i, R.pos 0 i = e i := fun _ => rfl
  obtain ⟨rt, hrt, hrtu⟩ := htree.2
  have hk : 1 < Fintype.card (Fin k) := by rw [Fintype.card_fin, R.hkn]; omega
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card hk rt
  have hD : 0 < w.D := by
    cases hpj : par j with
    | none => exact absurd (hrtu j hpj) hj
    | some q => exact q.pos
  obtain ⟨hb1, h5⟩ := hM w k R par side e hD hn he htree h0
  obtain ⟨hb2, hmid⟩ := hG w k R par side e hD rt hn he htree hrt h5
  obtain ⟨hb3, hend⟩ := hR w k R par side e hD rt hn he htree hrt hmid
  have hlog : 1 ≤ Nat.log2 w.n := (Nat.le_log2 (by omega)).2 (by simpa using hn)
  refine ⟨?_, 9 + 8 * (w.n - 1), ?_, hend⟩
  · intro t i
    set X := w.D * Nat.log2 w.n
    have key : ∀ c, c ≤ C1 + C2 + C3 + 9 → c * X + c ≤ (C1 + C2 + C3 + 9) * X + (C1 + C2 + C3 + 9) :=
      fun c hc => Nat.add_le_add (Nat.mul_le_mul_right _ hc) hc
    by_cases h1 : t ≤ 5
    · exact (hb1 t h1 i).trans (key _ (by omega))
    · by_cases h2 : t ≤ 7 + 4 * (w.n - 1)
      · exact (hb2 t (by omega) h2 i).trans (key _ (by omega))
      · exact (hb3 t (by omega) i).trans (key _ (by omega))
  · unfold budget
    have h1 : w.n ≤ w.n * Nat.log2 w.n := Nat.le_mul_of_pos_right _ hlog
    have h2 : 9 * (w.n * Nat.log2 w.n + w.D) ≤ (C1 + C2 + C3 + 9) * (w.n * Nat.log2 w.n + w.D) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- From dispersed homes with a side tree and the packed neighbour labels, every agent reports
`bflyPairs` at its home within `budget` rounds, with `O(D log n)`-bit registers. -/
theorem exists_bcounting :
    ∃ (rule : TRule 1) (out : ∀ D, TMem 1 D → Option ℕ) (C : ℕ), BCountingCert rule out C := by
  obtain ⟨C, h⟩ := convoy_cert
  exact ⟨_, _, C, h⟩

end MobilityMatters.Survey.SubgraphCountingAgents.ButterflyConvoy

