module

public import MobilityMatters.Papers.BlackHoleModel

@[expose] public section

/-!
# A checked port route is a walk avoiding the deleted node

Shared helper (cleanup task 5100). It replaces the two identical proof copies of
`cRoute_sound` in

* `Survey/BlackHoleSearch/TokensProtocolFaithful.lean` (`TokensProtocolFaithful.cRoute_sound`),
* `Survey/BlackHoleSearch/TokensProtocolRefute.lean` (`TokensProtocolRefute.cRoute_sound`).

Each file defines its own six-node graph `cGraph` and its own Boolean route checker `cRouteOK`;
the lemma is stated over an arbitrary port graph `G` and an arbitrary checker `ok` given by its
two defining equations, so each file applies it with its own definitions (both equations hold by
`rfl`). The old names stay as thin applications.

No survey claim.

| Source | Lean name | Status |
|---|---|---|
| helper (two-connectivity check of the counterexample graphs) | `Shared.CrouteSound.checkedRoute_sound` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Shared.CrouteSound

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel hiding Protocol

/-- If a Boolean checker `ok` follows the route equations (an empty route must end at `r`; each
port `p` must be valid at `x`, and both `x` and its neighbour through `p` must differ from `z`),
then every route it accepts from `x` is a walk from `x` to `r` in `G` with node `z` deleted. -/
theorem checkedRoute_sound {V : Type*} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (z r : V)
    (ok : V → List (Fin D) → Bool)
    (hnil : ∀ x, ok x [] = decide (x = r))
    (hcons : ∀ x p ps, ok x (p :: ps) =
      (decide (x ≠ z ∧ G.nbr x p ≠ z ∧ p.val < G.degree x) && ok (G.nbr x p) ps))
    (x : V) (ps : List (Fin D)) (h : ok x ps = true) :
    Relation.ReflTransGen (fun a b => a ≠ z ∧ b ≠ z ∧ Adj G a b) x r := by
  induction ps generalizing x with
  | nil =>
    rw [hnil] at h
    have he : x = r := of_decide_eq_true h
    subst he
    exact .refl
  | cons p ps ih =>
    rw [hcons] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact Relation.ReflTransGen.head ⟨h.1.1, h.1.2.1, ⟨p, h.1.2.2, rfl⟩⟩ (ih _ h.2)

end MobilityMatters.Survey.BlackHoleSearch.Shared.CrouteSound
