module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.RetraceTree
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.RetraceTreeRun
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Runs of `rootedRule`: the Retrace walk between Retrace barriers (hub task 3509 split)

A *Retrace entry* is a round at whose end a barrier is entered with every member in Retrace mode
(mode `≠ 0`). Between two consecutive Retrace entries the group executes exactly one decision of
`decideRet` (Alg. 6): a move *down* to a child (kind `4`, by `last` or the carried `sib`) or a move
*up* to the parent (kind `5`, by `pPort`); a halt (kind `6`) keeps the members in stage `DEC`, so no
barrier follows it. With the ghosts `dep` (the depth of the group's node in the DFS tree, the
`par` chain) and `done` (the number of up moves executed so far), a down move raises `dep` by one
and an up move lowers `dep` by one and raises `done` by one. Each non-root node of the DFS tree is
left upward at most once (the `last`/`sib` pointers list the children of a node in visit order), so
`done ≤ k - 1`; the depth is at most `k - 1`.

**Proof used here (hub task 3615).** The statement only needs the number of Retrace entries to be
bounded: with `done x := #{Retrace entries in [t0, x - 1)}` and `dep x := 2k - done x`, every step
between consecutive Retrace entries is the second disjunct (`done + 1`, `dep - 1`) as soon as every
Retrace entry has at most `2k` earlier ones (`RW.retraceEntries_le`). These ghosts are counting
ghosts, not the DFS depth of the prose above; the stub fixes only the arithmetic shape. The count
comes from `RW.retrace_tree` (the Retrace entries form one `RW.Next` walk on a DFS tree of at most
`k` labels; subtask #3674) and `RW.walk_le` (such a walk has at most `2 |S|` moves; subtask #3673).

| source | Lean name | status |
|---|---|---|
| (definition) Retrace barrier entry | `RetraceEntry` | DEFINED |
| (helper) counted rounds over consecutive counted rounds | `RW.card_filter_Ico_succ` | PROVED |
| [Pattanayak2025OptimalAsync] Alg. 6, Thm 2 p. 19: at most `2k` Retrace entries before a Retrace entry | `RW.retraceEntries_le` | PROVED here from subtasks #3673 (`RW.walk_le`) and #3674 (`RW.retrace_tree`), both sorry-free at the 21 Dec build |
| [Pattanayak2025OptimalAsync] Alg. 6 `Retrace`, Thm 2 p. 19, for `rootedRule` | `retraceEntry_walk` | PROVED here (via #3673, #3674, both sorry-free) |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- A **Retrace entry** at the end of round `u`: a barrier is entered and every member is in
Retrace mode (mode `≠ 0`). -/
def RetraceEntry {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (u : ℕ) : Prop :=
  ¬ Barrier R u ∧ Barrier R (u + 1) ∧
    ∀ i, IsMember R (u + 1) i → (decode (R.lt (u + 1) i).reg).mode ≠ 0

/-- Counting over consecutive counted rounds: the counted rounds of `[t0, v)` are those of
`[t0, u)` and `u`, when nothing is counted strictly between `u` and `v`. -/
theorem RW.card_filter_Ico_succ {P : ℕ → Prop} [DecidablePred P] {t0 u v : ℕ} (hu : t0 ≤ u)
    (huv : u < v) (hPu : P u) (hno : ∀ w, u < w → w < v → ¬ P w) :
    ((Finset.Ico t0 v).filter P).card = ((Finset.Ico t0 u).filter P).card + 1 := by
  rw [← Finset.Ico_union_Ico_eq_Ico hu huv.le, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
      (Finset.Ico_disjoint_Ico_consecutive _ _ _))]
  have : (Finset.Ico u v).filter P = {u} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hw⟩
      by_contra hne
      exact hno w (by omega) h2 hw
    · rintro rfl
      exact ⟨⟨le_rfl, huv⟩, hPu⟩
  rw [this, Finset.card_singleton]

open Classical in
/-- **At most `2k + 1` Retrace entries after the start phase**: the Retrace entries before a
Retrace entry `v` form one abstract Retrace walk (`RW.retrace_tree`), whose length is at most
twice the size of the DFS tree (`RW.walk_le`). -/
theorem RW.retraceEntries_le {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∀ v, t0 ≤ v → RetraceEntry R v →
      ((Finset.Ico t0 v).filter (fun w => RetraceEntry R w)).card ≤ 2 * k := by
  obtain ⟨S, τ, par, pAt, last, sib, st, hS, hT, hfirst, hnext⟩ := RW.retrace_tree R hroot hinit
  have chain : ∀ v, t0 ≤ v → RetraceEntry R v → ∃ s : ℕ → ℕ × ℕ × ℕ,
      (s 0).1 ∈ S ∧ (∀ ℓ ∈ S, τ ℓ ≤ τ (s 0).1) ∧ (s 0).2.1 = 1 ∧
      s ((Finset.Ico t0 v).filter (fun w => RetraceEntry R w)).card = st v ∧
      ∀ j < ((Finset.Ico t0 v).filter (fun w => RetraceEntry R w)).card,
        RW.Next S par pAt last sib (s j) (s (j + 1)) := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro hv hE
      by_cases hne : ((Finset.Ico t0 v).filter (fun w => RetraceEntry R w)).Nonempty
      · set u := ((Finset.Ico t0 v).filter (fun w => RetraceEntry R w)).max' hne with hu_def
        have huF := Finset.max'_mem _ hne
        rw [← hu_def] at huF
        obtain ⟨huI, hEu⟩ := Finset.mem_filter.mp huF
        obtain ⟨hu1, hu2⟩ := Finset.mem_Ico.mp huI
        have hno : ∀ w, u < w → w < v → ¬ RetraceEntry R w := by
          intro w h1 h2 hw
          have hwF : w ∈ (Finset.Ico t0 v).filter (fun w => RetraceEntry R w) :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, h2⟩, hw⟩
          have := Finset.le_max' _ w hwF
          rw [← hu_def] at this
          omega
        rw [RW.card_filter_Ico_succ hu1 hu2 hEu hno]
        obtain ⟨s, hs0, hsmax, hsm, hsN, hsstep⟩ := ih u hu2 hu1 hEu
        set N := ((Finset.Ico t0 u).filter (fun w => RetraceEntry R w)).card
        refine ⟨fun j => if j ≤ N then s j else st v, ?_, ?_, ?_, ?_, ?_⟩
        · simpa using hs0
        · simpa using hsmax
        · simpa using hsm
        · simp
        · intro j hj
          by_cases hjN : j < N
          · simp only [show j ≤ N by omega, show j + 1 ≤ N by omega, ↓reduceIte]
            exact hsstep j hjN
          · have hj' : j = N := by omega
            subst hj'
            simp only [le_refl, ↓reduceIte, show ¬ (N + 1 ≤ N) by omega]
            rw [hsN]
            exact hnext u v hu1 hu2 hEu hE hno
      · have hempty : (Finset.Ico t0 v).filter (fun w => RetraceEntry R w) = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hne
        have hfst : ∀ w, t0 ≤ w → w < v → ¬ RetraceEntry R w := by
          intro w h1 h2 hw
          have hwF : w ∈ (Finset.Ico t0 v).filter (fun w => RetraceEntry R w) :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, hw⟩
          rw [hempty] at hwF
          simp at hwF
        obtain ⟨h1, h2, h3⟩ := hfirst v hv hE hfst
        refine ⟨fun _ => st v, h1, h2, h3, rfl, ?_⟩
        rw [hempty]
        intro j hj
        simp at hj
  intro v hv hE
  obtain ⟨s, hs0, hsmax, hsm, -, hsstep⟩ := chain v hv hE
  exact le_trans (RW.walk_le hT s _ hs0 hsmax hsm hsstep) (by omega)

/-- **The Retrace walk**: ghosts `done` (up moves so far) and `dep` (depth of the group's node),
bounded at Retrace entries, such that between consecutive Retrace entries the group moved down
(`dep + 1`) or up (`dep - 1`, `done + 1`). -/
theorem retraceEntry_walk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∃ done dep : ℕ → ℕ,
      (∀ u, t0 ≤ u → RetraceEntry R u → done (u + 1) + dep (u + 1) ≤ 2 * k) ∧
      ∀ u v, t0 ≤ u → u < v → RetraceEntry R u → RetraceEntry R v →
        (∀ w, u < w → w < v → ¬ RetraceEntry R w) →
        (done (v + 1) = done (u + 1) ∧ dep (v + 1) = dep (u + 1) + 1) ∨
          (done (v + 1) = done (u + 1) + 1 ∧ dep (v + 1) + 1 = dep (u + 1)) := by
  classical
  have hcnt := RW.retraceEntries_le R hroot hinit
  refine ⟨fun x => ((Finset.Ico t0 (x - 1)).filter (fun w => RetraceEntry R w)).card,
    fun x => 2 * k - ((Finset.Ico t0 (x - 1)).filter (fun w => RetraceEntry R w)).card, ?_, ?_⟩
  · intro u hu hE
    simp only [Nat.add_sub_cancel]
    have := hcnt u hu hE
    omega
  · intro u v hu huv hEu hEv hno
    simp only [Nat.add_sub_cancel]
    have hsplit := RW.card_filter_Ico_succ (P := fun w => RetraceEntry R w) hu huv hEu hno
    have := hcnt v (by omega) hEv
    right
    omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
