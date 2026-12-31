module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate

@[expose] public section

/-!
# Runs of `rootedRule`: group consistency at barriers (clause C2 of `MacroInv`) (hub task 3456 split)

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Thm 2 p. 19, Lemma 8, Alg. 4-6, for `rootedRule`: C2, the members agree at a barrier | `macroInv_group_run` | PROVED (projection of the traversal certificate `TC.Cert`, `Run/TraversalCertificate.lean`: `TC.GroupOk` gives size and agreement, `TC.ShapeOk` bounds the mode) |
| (helper) the traversal certificate on every round from `t0` | `macroGroup_cert_from` | PROVED |

Clauses of `MacroInv` (Run/MacroInv.lean); the earlier clauses are hypotheses (proved by the
sibling subtasks of hub task 3456 and assembled there).
Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- The traversal certificate holds on every round from any round `t0` at which no agent is fresh
(the start phase of `TC.cert_all`, ended at its first such round, which is at most `t0`). -/
theorem macroGroup_cert_from {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ}
    (h0 : ∀ i, (R.lt t0 i).mem.data.val ≠ 0) :
    ∀ t, t0 ≤ t → ∃ home disc, TC.Cert R t home disc := by
  classical
  have hex : ∃ t, ∀ i, (R.lt t i).mem.data.val ≠ 0 := ⟨t0, h0⟩
  have hle : Nat.find hex ≤ t0 := Nat.find_min' hex h0
  have hbefore : ∀ s < Nat.find hex, ∃ j, (R.lt s j).mem.data.val = 0 := by
    intro s hs
    have := Nat.find_min hex hs
    push Not at this
    exact this
  have hpre : ∀ s ≤ Nat.find hex, Inv R s := fun s hs =>
    (inv_run R hroot s (fun u hu => hbefore u (by omega))).1
  have hinit : InitState R (Nat.find hex) := by
    refine ⟨(hpre _ le_rfl).1, fun i => ?_⟩
    rcases (hpre _ le_rfl).2 i with h | h
    · exact absurd (congrArg View.role h) (Nat.find_spec hex i)
    · rw [h]; rfl
  have hall : ∀ t, Nat.find hex ≤ t → ∃ home disc, TC.Cert R t home disc := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact ⟨_, _, TC.cert_init R hroot hpre hinit⟩
    | succ t ht ih =>
      obtain ⟨home, disc, h⟩ := ih
      exact ⟨_, _, TC.cert_succ R hroot hinit ht h⟩
  intro t ht
  exact hall t (le_trans hle ht)

open Classical in
/-- **C2**: at every barrier after the start phase the members agree on the group size
(= the number of members), on a mode `≤ 2`, on the head (DFS) or the carried pointer (Retrace). -/
theorem macroInv_group_run {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0)
    (hbasic : ∀ u, t0 ≤ u → ∀ i, (decode (R.lt u i).reg).kk = k ∧
      1 ≤ (R.lt u i).mem.data.val ∧ (R.lt u i).mem.data.val ≤ 3) :
    ∀ u, t0 ≤ u → Barrier R u → ∃ G m, (Finset.univ.filter (fun i => IsMember R u i)).card = G ∧ m ≤ 2 ∧
      ∀ i j, IsMember R u i → IsMember R u j →
        (decode (R.lt u i).reg).gsz = G ∧ (decode (R.lt u i).reg).mode = m ∧
        (m = 0 → (decode (R.lt u i).reg).head = (decode (R.lt u j).reg).head) ∧
        (m ≠ 0 → (decode (R.lt u i).reg).carry = (decode (R.lt u j).reg).carry) := by
  clear hinit
  intro u hu hb
  have h0 : ∀ i, (R.lt t0 i).mem.data.val ≠ 0 := fun i => by
    have := (hbasic t0 le_rfl i).2.1
    omega
  obtain ⟨home, disc, h⟩ := macroGroup_cert_from R hroot h0 u hu
  obtain ⟨⟨w, hw⟩, hall⟩ := hb
  have hst : ∀ i, IsMember R u i → (decode (R.lt u i).reg).stage = 0 :=
    fun i hi => (hall i i hi hi).2
  have hne : ∀ i, IsMember R u i → (decode (R.lt u i).reg).stage ≠ 4 := fun i hi => by
    rw [hst i hi]; decide
  have hcard := h.group.2.2.2 hne
  refine ⟨_, (decode (R.lt u w).reg).mode, rfl, (h.shape.2.2.2.2.2.2.2 w hw).1,
    fun i j hi hj => ?_⟩
  obtain ⟨-, hmi, -, -⟩ := h.group.1 i w hi hw (hne i hi) (hne w hw)
  obtain ⟨-, -, hhd, hcy⟩ := h.group.1 i j hi hj (hne i hi) (hne j hj)
  exact ⟨(hcard i hi).symm, hmi, fun hm => hhd (hmi.trans hm), fun _ => hcy⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
