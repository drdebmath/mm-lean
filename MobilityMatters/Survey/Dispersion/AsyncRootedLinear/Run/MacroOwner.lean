module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate

@[expose] public section

/-!
# Runs of `rootedRule`: the owner of the head and a settled agent at barriers (clauses C3, C4 of `MacroInv`) (hub task 3456 split)

| source | Lean name | status |
|---|---|---|
| (helper) the traversal certificate holds on every round from any start-phase round `t0` | `MO.cert_from` | PROVED (from `TC.cert_init`, `TC.cert_succ`, #3722) |
| [Pattanayak2025OptimalAsync] Thm 2 p. 19, Lemma 8, Alg. 4-6, for `rootedRule`: C3 and C4 | `macroInv_owner_run` | PROVED (projection `TC.cert_c3c4` of the traversal certificate, #3722) |

Clauses of `MacroInv` (Run/MacroInv.lean); the earlier clauses are hypotheses (proved by the
sibling subtasks of hub task 3456 and assembled there). C3/C4 are not inductive alone (finding of
this task, 12 Dec); they follow from the joint traversal certificate `TC.Cert` of #3722.
`hgroup` is not needed. Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- The traversal certificate holds on every round `u ≥ t0`, for any round `t0` at which no agent
is fresh (in particular any start-phase round `t0` with `hbasic`): the first such round is the
start of the certificate induction of `TC.cert_all`, and it is at most `t0`. -/
theorem MO.cert_from {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ}
    (hnz : ∀ i, (R.lt t0 i).mem.data.val ≠ 0) :
    ∀ u, t0 ≤ u → ∃ home disc, TC.Cert R u home disc := by
  classical
  have hex : ∃ t, ∀ i, (R.lt t i).mem.data.val ≠ 0 := ⟨t0, hnz⟩
  have hbefore : ∀ s < Nat.find hex, ∃ j, (R.lt s j).mem.data.val = 0 := by
    intro s hs
    have := Nat.find_min hex hs
    push Not at this
    exact this
  have hpre : ∀ s ≤ Nat.find hex, Inv R s := fun s hs =>
    (inv_run R hroot s (fun u hu => hbefore u (by omega))).1
  have hinit' : InitState R (Nat.find hex) := by
    refine ⟨(hpre _ le_rfl).1, fun i => ?_⟩
    rcases (hpre _ le_rfl).2 i with h | h
    · exact absurd (congrArg View.role h) (Nat.find_spec hex i)
    · rw [h]; rfl
  have hle : Nat.find hex ≤ t0 := Nat.find_min' hex hnz
  intro u hu
  have hu' : Nat.find hex ≤ u := le_trans hle hu
  clear hu
  induction u, hu' using Nat.le_induction with
  | base => exact ⟨_, _, TC.cert_init R hroot hpre hinit'⟩
  | succ w hw ihw =>
    obtain ⟨home, disc, h⟩ := ihw
    exact ⟨_, _, TC.cert_succ R hroot hinit' hw h⟩

open Classical in
/-- **C3, C4**: at a DFS barrier the owner of the head stands at the node (settled or a member);
at a Retrace barrier a settled agent stands at the node. -/
theorem macroInv_owner_run {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0)
    (hbasic : ∀ u, t0 ≤ u → ∀ i, (decode (R.lt u i).reg).kk = k ∧
      1 ≤ (R.lt u i).mem.data.val ∧ (R.lt u i).mem.data.val ≤ 3)
    (hgroup : ∀ u, t0 ≤ u → Barrier R u → ∃ G m, (Finset.univ.filter (fun i => IsMember R u i)).card = G ∧ m ≤ 2 ∧
        ∀ i j, IsMember R u i → IsMember R u j →
          (decode (R.lt u i).reg).gsz = G ∧ (decode (R.lt u i).reg).mode = m ∧
          (m = 0 → (decode (R.lt u i).reg).head = (decode (R.lt u j).reg).head) ∧
          (m ≠ 0 → (decode (R.lt u i).reg).carry = (decode (R.lt u j).reg).carry)) :
    ∀ u, t0 ≤ u →
    (Barrier R u → ∀ i, IsMember R u i → (decode (R.lt u i).reg).mode = 0 →
      ∃ o, R.lab o = (decode (R.lt u i).reg).head ∧ R.pos u o = R.pos u i ∧
        ((R.lt u o).mem.data.val = 1 ∨ IsMember R u o)) ∧
    (Barrier R u → ∀ i, IsMember R u i → (decode (R.lt u i).reg).mode ≠ 0 →
      ∃ o, R.pos u o = R.pos u i ∧ (R.lt u o).mem.data.val = 1) := by
  intro u hu
  have hnz : ∀ i, (R.lt t0 i).mem.data.val ≠ 0 := fun i => by
    have hi := (hbasic t0 le_rfl i).2.1
    omega
  obtain ⟨home, disc, h⟩ := MO.cert_from R hroot hnz u hu
  exact TC.cert_c3c4 h

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
