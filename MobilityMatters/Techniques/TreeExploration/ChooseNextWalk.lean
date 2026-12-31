module

public import MobilityMatters.Graphs.AgentsRound
public import MobilityMatters.Techniques.TreeExploration.ChooseNextTree

@[expose] public section

/-!
# The CHOOSE-NEXT walk on darts (technique layer)

Moved on 18 Dec 2026 (hub task 4676) from `Survey/Exploration/ChooseNext.lean`, verbatim and with
the same namespace and names: the families `exploration`, `collaborative-exploration` and
`rendezvous` use it.  The rule of CHOOSE-NEXT (Diks, Fraigniaud, Kranakis, Pelc 2004,
Proposition 2.2, p. 591): leave the start by port `0`; after entering a node of degree `d` by
port `i`, leave it by port `(i + 1) mod d`.

| Content | Lean name | Status |
|---|---|---|
| the port CHOOSE-NEXT leaves by | `cnPort` | definition |
| the one-agent update of (position, arrival port) | `cnStep` | definition |
| the state `x` leaves by the dart `d` | `Good` | definition |
| one step of `cnStep` follows the dart map `next` | `good_step` | PROVED |
| the iterates of `cnStep` follow the orbit of the dart map | `iterate_good` | PROVED |

With `ChooseNextTree.orbit_visits` (the orbit of a dart visits every node of a finite tree) the
iterates of `cnStep` visit every node of a tree.  The engine side (a run of the program applies
`cnStep`) stays with each family's program.
-/

namespace MobilityMatters.Survey.Exploration.ChooseNext

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Exploration.ChooseNextTree

/-- The port CHOOSE-NEXT leaves by, as a number: `0` at the start, and
`(i + 1) mod d` after entering a node of degree `d` by port `i`. -/
def cnPort {D : ℕ} (en : Option (Fin D)) (deg : ℕ) : ℕ :=
  match en with
  | none => 0
  | some e => (e.val + 1) % deg

/-- The one-agent update of (position, arrival port). -/
def cnStep {V : Type*} {D : ℕ} (G : PortGraph V D) (x : V × Option (Fin D)) :
    V × Option (Fin D) :=
  if h : cnPort x.2 (G.degree x.1) < G.degree x.1 ∧ cnPort x.2 (G.degree x.1) < D then
    (G.nbr x.1 ⟨_, h.2⟩, some (G.rev x.1 ⟨_, h.2⟩))
  else x

/-- The state `x` leaves by the dart `d`. -/
def Good {V : Type*} {D : ℕ} (G : PortGraph V D) (x : V × Option (Fin D)) (d : Dart G) : Prop :=
  x.1 = d.1.1 ∧ cnPort x.2 (G.degree x.1) = d.1.2.val

/-- One step of `cnStep` preserves `Good`: if the state `x` leaves by the dart `d`, then the state
`cnStep G x` leaves by the next dart `next G d` of the CHOOSE-NEXT map on darts.  It is the
induction step of `iterate_good`. -/
theorem good_step {V : Type*} {D : ℕ} (G : PortGraph V D) (x : V × Option (Fin D)) (d : Dart G)
    (h : Good G x d) : Good G (cnStep G x) (next G d) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  subst h1
  have hc : cnPort x2 (G.degree d.1.1) < G.degree d.1.1 ∧ cnPort x2 (G.degree d.1.1) < D := by
    rw [h2]; exact ⟨d.2, d.1.2.isLt⟩
  have hp : (⟨_, hc.2⟩ : Fin D) = d.1.2 := Fin.ext h2
  unfold cnStep
  simp only
  rw [dite_eq_left_of_eq_true (eq_true hc), hp]
  exact ⟨rfl, rfl⟩

/-- The iterates of `cnStep` follow the orbit of the dart map: if `x` leaves by the dart `d`, then
after `j` steps the state `(cnStep G)^[j] x` leaves by `(next G)^[j] d`.  Used in
`chooseNext_solves_all` to transfer the orbit of `(start, 0)`, which visits every node of the
tree, to the positions of the agent. -/
theorem iterate_good {V : Type*} {D : ℕ} (G : PortGraph V D) (x : V × Option (Fin D))
    (d : Dart G) (h : Good G x d) (j : ℕ) : Good G ((cnStep G)^[j] x) ((next G)^[j] d) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact good_step G _ _ ih

end MobilityMatters.Survey.Exploration.ChooseNext
