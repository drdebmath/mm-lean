module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.RetraceWalk

@[expose] public section

/-!
# Runs of `rootedRule`: `O(k)` Retrace barriers (hub task 3447 split)

Retrace walks the DFS tree in reverse (`last`, `sib`): every tree edge once down and once up, `2(k - 1)` moves.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 6 `Retrace`, Thm 2 p. 19, for `rootedRule` | `rootedRule_retraceEntries_le` | PROVED here (`C = 4`) from `retraceEntry_walk` (Run/RetraceWalk, #3615, sorry-free at the 21 Dec build) |
| (helper) a potential rising by one between consecutive counted rounds bounds the count | `card_filter_le_of_pot` | PROVED |

Proof (potential): with the ghosts of `retraceEntry_walk`, `pot = 2·done + dep` rises by exactly one
from one Retrace entry to the next (down: `dep + 1`; up: `done + 1`, `dep - 1`) and is at most
`2(done + dep) ≤ 4k` at a Retrace entry, so at most `4k + 1` Retrace entries occur.

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- **Counting by a potential**: if `pot` is at most `B` at the counted rounds `u ≥ t0` and rises by
at least one from each counted round to the next, at most `B + 1` rounds are counted. -/
theorem card_filter_le_of_pot {P : ℕ → Prop} [DecidablePred P] (pot : ℕ → ℕ) (B t0 : ℕ)
    (hB : ∀ u, t0 ≤ u → P u → pot u ≤ B)
    (hstep : ∀ u v, t0 ≤ u → u < v → P u → P v → (∀ w, u < w → w < v → ¬ P w) →
      pot u + 1 ≤ pot v) :
    ∀ t, ((Finset.Ico t0 t).filter P).card ≤ B + 1 := by
  have key : ∀ s, ((Finset.Ico t0 (t0 + s)).filter P).card = 0 ∨
      ∃ u, t0 ≤ u ∧ u < t0 + s ∧ P u ∧ (∀ w, u < w → w < t0 + s → ¬ P w) ∧
        ((Finset.Ico t0 (t0 + s)).filter P).card ≤ pot u + 1 := by
    intro s
    induction s with
    | zero => left; simp
    | succ s ih =>
      have hsplit : ((Finset.Ico t0 (t0 + s + 1)).filter P).card =
          ((Finset.Ico t0 (t0 + s)).filter P).card + (if P (t0 + s) then 1 else 0) := by
        rw [← Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right t0 s) (Nat.le_succ _),
          Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
            (Finset.Ico_disjoint_Ico_consecutive _ _ _)), Nat.Ico_succ_singleton,
          Finset.filter_singleton]
        split_ifs <;> simp
      rw [show t0 + (s + 1) = t0 + s + 1 by omega, hsplit]
      by_cases hp : P (t0 + s)
      · simp only [hp, ↓reduceIte]
        right
        rcases ih with h0 | ⟨u, hu1, hu2, hPu, hno, hc⟩
        · exact ⟨t0 + s, by omega, by omega, hp, fun w h1 h2 => absurd h2 (by omega),
            by rw [h0]; omega⟩
        · have := hstep u (t0 + s) hu1 hu2 hPu hp hno
          exact ⟨t0 + s, by omega, by omega, hp, fun w h1 h2 => absurd h2 (by omega), by omega⟩
      · simp only [hp, ↓reduceIte, add_zero]
        rcases ih with h0 | ⟨u, hu1, hu2, hPu, hno, hc⟩
        · exact Or.inl h0
        · refine Or.inr ⟨u, hu1, by omega, hPu, fun w h1 h2 => ?_, hc⟩
          by_cases h : w < t0 + s
          · exact hno w h1 h
          · rw [show w = t0 + s by omega]; exact hp
  intro t
  by_cases ht : t ≤ t0
  · rw [Finset.Ico_eq_empty_of_le ht]; simp
  · obtain ⟨s, rfl⟩ : ∃ s, t = t0 + s := ⟨t - t0, by omega⟩
    rcases key s with h0 | ⟨u, hu1, -, hPu, -, hc⟩
    · rw [h0]; omega
    · have := hB u hu1 hPu; omega

open Classical in
/-- **Retrace count**: at most `C·k + C` barriers whose members are all in Retrace mode
(mode `≠ 0`) are entered after the start phase. -/
theorem rootedRule_retraceEntries_le : ∃ C : ℕ, ∀ (n D k : ℕ) (R : ARun rootedDs rootedRule rootedInit n D k),
    (∀ i j, R.pos 0 i = R.pos 0 j) → ∀ t0, InitState R t0 → ∀ t, t0 ≤ t →
      ((Finset.Ico t0 t).filter (fun u => ¬ Barrier R u ∧ Barrier R (u + 1) ∧
        ∀ i, IsMember R (u + 1) i → (decode (R.lt (u + 1) i).reg).mode ≠ 0)).card ≤ C * k + C := by
  refine ⟨4, fun n D k R hroot t0 hinit t _ => ?_⟩
  obtain ⟨done, dep, hB, hstep⟩ := retraceEntry_walk R hroot hinit
  have h := card_filter_le_of_pot (P := fun u => ¬ Barrier R u ∧ Barrier R (u + 1) ∧
        ∀ i, IsMember R (u + 1) i → (decode (R.lt (u + 1) i).reg).mode ≠ 0)
    (fun u => 2 * done (u + 1) + dep (u + 1)) (4 * k) t0
    (fun u hu hP => by have := hB u hu hP; omega)
    (fun u v hu huv hPu hPv hno => by
      rcases hstep u v hu huv hPu hPv hno with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega) t
  omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
