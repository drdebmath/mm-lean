module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroMoveKeep
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroMoveDfs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroMoveRetrace

@[expose] public section

/-!
# Runs of `rootedRule`: no stop decision and valid recorded moves (clauses C5, C6 of `MacroInv`) (hub task 3456 split)

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Thm 2 p. 19, Lemma 8, Alg. 4-6, for `rootedRule`: C5 and C6 | `macroInv_move_run` | PROVED here by strong induction on rounds; rests on hub subtasks 3631 (`macroMove_kept_decision`), 3632 (`macroMove_fresh_dfs`), 3633 (`macroMove_fresh_retrace`) |

Clauses of `MacroInv` (Run/MacroInv.lean); the earlier clauses are hypotheses (proved by the
sibling subtasks of hub task 3456 and assembled there).
Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

open Classical in
/-- **C5, C6**: no member records the stop decision (kind `6`); a recorded move (kinds `2`-`5`)
leaves through a valid port to another node. -/
theorem macroInv_move_run {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0)
    (hbasic : ∀ u, t0 ≤ u → ∀ i, (decode (R.lt u i).reg).kk = k ∧
      1 ≤ (R.lt u i).mem.data.val ∧ (R.lt u i).mem.data.val ≤ 3)
    (hgroup : ∀ u, t0 ≤ u → Barrier R u → ∃ G m, (Finset.univ.filter (fun i => IsMember R u i)).card = G ∧ m ≤ 2 ∧
        ∀ i j, IsMember R u i → IsMember R u j →
          (decode (R.lt u i).reg).gsz = G ∧ (decode (R.lt u i).reg).mode = m ∧
          (m = 0 → (decode (R.lt u i).reg).head = (decode (R.lt u j).reg).head) ∧
          (m ≠ 0 → (decode (R.lt u i).reg).carry = (decode (R.lt u j).reg).carry))
    (howner : ∀ u, t0 ≤ u →
      (Barrier R u → ∀ i, IsMember R u i → (decode (R.lt u i).reg).mode = 0 →
        ∃ o, R.lab o = (decode (R.lt u i).reg).head ∧ R.pos u o = R.pos u i ∧
          ((R.lt u o).mem.data.val = 1 ∨ IsMember R u o)) ∧
      (Barrier R u → ∀ i, IsMember R u i → (decode (R.lt u i).reg).mode ≠ 0 →
        ∃ o, R.pos u o = R.pos u i ∧ (R.lt u o).mem.data.val = 1)) :
    ∀ u, t0 ≤ u →
    (∀ i, IsMember R u i → (decode (R.lt u i).reg).stage = 4 →
      (decode (R.lt u i).reg).dkind ≠ 6) ∧
    (∀ i, IsMember R u i → (decode (R.lt u i).reg).stage = 4 →
      (decode (R.lt u i).reg).dkind ∈ ({2, 3, 4, 5} : Finset ℕ) →
      ∃ h : (decode (R.lt u i).reg).dport < D,
        (decode (R.lt u i).reg).dport < R.G.degree (R.pos u i) ∧
          R.G.nbr (R.pos u i) ⟨(decode (R.lt u i).reg).dport, h⟩ ≠ R.pos u i) := by
  have hs : ∀ u, t0 ≤ u → ∀ i, IsMember R u i → (decode (R.lt u i).reg).stage = 4 →
    (decode (R.lt u i).reg).dkind ≠ 6 ∧
    ((decode (R.lt u i).reg).dkind ∈ ({2, 3, 4, 5} : Finset ℕ) →
      ∃ hp : (decode (R.lt u i).reg).dport < D,
        (decode (R.lt u i).reg).dport < R.G.degree (R.pos u i) ∧
          R.G.nbr (R.pos u i) ⟨(decode (R.lt u i).reg).dport, hp⟩ ≠ R.pos u i) := by
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
      intro hu i hi hstage
      by_cases same : u = t0
      · subst u
        change (viewOf (R.lt t0 i)).r.stage = 4 at hstage
        rw [hinit.2 i] at hstage
        split at hstage <;> simp at hstage
      · cases u with
        | zero => omega
        | succ t =>
          have ht : t0 ≤ t := by omega
          have prior := fun (s : ℕ) (hs : t0 ≤ s) (hst : s ≤ t) => ih s (by omega : s < t + 1) hs
          by_cases old : IsMember R t i ∧ (decode (R.lt t i).reg).stage = 4
          · obtain ⟨hkind, hport, hpos⟩ := macroMove_kept_decision R hinit hbasic ht i
              old.1 old.2 hi hstage
            rw [hkind, hport, hpos]
            exact prior t ht (le_refl t) i old.1 old.2
          · by_cases mode : (decode (R.lt (t + 1) i).reg).mode = 0
            · exact macroMove_fresh_dfs R hroot hinit hbasic hgroup howner ht prior
                i old hi hstage mode
            · exact macroMove_fresh_retrace R hroot hinit hbasic hgroup howner ht prior
                i old hi hstage mode
  intro u hu
  exact ⟨fun i hi ht => (hs u hu i hi ht).1, fun i hi ht => (hs u hu i hi ht).2⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
