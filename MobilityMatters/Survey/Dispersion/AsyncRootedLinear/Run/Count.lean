module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.GroupSize
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.CountDfs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.CountRetrace

@[expose] public section

/-!
# Runs of `rootedRule`: `O(k)` macro-steps (hub task 3412 split)

After the start phase the group enters at most `C·k + C` barriers: the probe batches at a node
`x` are at most (visited neighbours of `x`) / (group size) + (arrivals at `x`) + 1, the group
keeps at least `(k - 3)/2` members (vacating, helpers), and Retrace makes `2(k - 1)` moves.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Thm 2 p. 19 (counting of probe batches), Lemma 8, for `rootedRule` | `rootedRule_entries_le` | PROVED from `rootedRule_dfsEntries_le` (Run/CountDfs, #3508, which uses `rootedRule_group_large`, Run/GroupSize, #3507) and `rootedRule_retraceEntries_le` (Run/CountRetrace, #3509); graphs without self-loops (`hloop`, source p. 5 "simple, undirected, connected graph"; coordinator ruling 16 Dec 2026 on #3507) |
| (helper) every barrier entry has a DFS-mode member or only Retrace-mode members | `entries_le_split` | PROVED |

Proof: an entry `u` has some member in mode `0` at `u + 1` or none; the two filters cover the
entries (`entries_le_split`), and the constants add.

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

open Classical in
/-- Every barrier entry is a DFS-mode entry or a Retrace-mode entry. -/
theorem entries_le_split {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (a b : ℕ) :
    entries R a b ≤
      ((Finset.Ico a b).filter (fun u => ¬ Barrier R u ∧ Barrier R (u + 1) ∧
        ∃ i, IsMember R (u + 1) i ∧ (decode (R.lt (u + 1) i).reg).mode = 0)).card +
      ((Finset.Ico a b).filter (fun u => ¬ Barrier R u ∧ Barrier R (u + 1) ∧
        ∀ i, IsMember R (u + 1) i → (decode (R.lt (u + 1) i).reg).mode ≠ 0)).card := by
  unfold entries
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro u hu
  rw [Finset.mem_filter] at hu
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  by_cases h : ∃ i, IsMember R (u + 1) i ∧ (decode (R.lt (u + 1) i).reg).mode = 0
  · exact Or.inl ⟨hu.1, hu.2.1, hu.2.2, h⟩
  · push Not at h
    exact Or.inr ⟨hu.1, hu.2.1, hu.2.2, h⟩

/-- **Counting**: at most `C·k + C` barriers are entered after the start phase. -/
theorem rootedRule_entries_le : ∃ C : ℕ, ∀ (n D k : ℕ) (R : ARun rootedDs rootedRule rootedInit n D k),
    (∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x) →
    (∀ i j, R.pos 0 i = R.pos 0 j) → ∀ t0, InitState R t0 → ∀ t, t0 ≤ t →
      entries R t0 t ≤ C * k + C := by
  obtain ⟨C1, h1⟩ := rootedRule_dfsEntries_le
  obtain ⟨C2, h2⟩ := rootedRule_retraceEntries_le
  refine ⟨C1 + C2, fun n D k R hloop hroot t0 hinit t ht => ?_⟩
  have hs := entries_le_split R t0 t
  have ha := h1 n D k R hloop hroot t0 hinit t ht
  have hb := h2 n D k R hroot t0 hinit t ht
  have he : (C1 + C2) * k + (C1 + C2) = (C1 * k + C1) + (C2 * k + C2) := by ring
  omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
