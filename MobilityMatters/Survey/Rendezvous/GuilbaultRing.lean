module

public import MobilityMatters.Survey.Rendezvous.Goal
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts

@[expose] public section

/-!
# The "only if" side of [Guilbault2011Asynchronous] Theorem 1 is not empty (task 309, R7)

On the oriented ring `C_3` (`ComposeFacts.ring3PortGraph`: port `0` to the next node, port `1` to
the previous one, entry port `1 - p`) two distinct nodes have the same view, and no palindrome joins
them: every edge contributes the ports `(0, 1)` or `(1, 0)`, so a palindrome pairs each step with
the opposite step, has an even number of steps, and returns to its start.  So the condition of
Theorem 1 (`AsyncAnonFeasible`) fails there, and the restated row R7 (a `ClaimOn` the condition plus
an impossibility off it) has instances on both sides.

| source | Lean | status |
|---|---|---|
| [Guilbault2011Asynchronous] §2 p.426 (views), on `C_3`: nodes `0`, `1` have equal views | `ring3_sameView` | PROVED |
| [Guilbault2011Asynchronous] §2 p.430 (palindromes), on `C_3`: none joins `0` and `1` | `ring3_not_palindrome` | PROVED |
| [Guilbault2011Asynchronous] Thm 1 p.431, its condition fails on `C_3` at `0`, `1` | `ring3_not_feasible` | PROVED |

Proof route: every port sequence induces the port list `pairs ps` (each port `p` followed by its
entry port `1 - p`) and ends at `u + #0 + 2·#1 (mod 3)` (`ring3_portPath`); the reverse of
`pairs ps` is `pairs` of the reversed, flipped sequence (`pairs_reverse`), `pairs` is injective, so
a palindrome has as many `0`s as `1`s and returns to its start.
-/

namespace MobilityMatters.Survey.Rendezvous.GuilbaultRing

open MobilityMatters.Assemble.GraphAgents

/-- The ports met along a port sequence on `C_3`: each port `p` and its entry port `1 - p`. -/
def pairs : List (Fin 2) → List ℕ
  | [] => []
  | p :: ps => p.val :: (1 - p.val) :: pairs ps

/-- The opposite port on `C_3`. -/
def flipPort (p : Fin 2) : Fin 2 := ⟨1 - p.val, by omega⟩

/-- The number of ports `0` in a sequence. -/
def c0 : List (Fin 2) → ℕ
  | [] => 0
  | p :: ps => (if p.val = 0 then 1 else 0) + c0 ps

/-- The number of ports `1` in a sequence. -/
def c1 : List (Fin 2) → ℕ
  | [] => 0
  | p :: ps => (if p.val = 0 then 0 else 1) + c1 ps

/-- `pairs` distributes over concatenation: for port sequences `a` and `b` on `C_3`, `pairs (a ++ b) = pairs a ++ pairs b`. -/
theorem pairs_append (a b : List (Fin 2)) : pairs (a ++ b) = pairs a ++ pairs b := by
  induction a with
  | nil => rfl
  | cons p ps ih => simp [pairs, ih]

/-- Reversing the port list of a sequence `L` equals the port list of the reversed sequence with every port flipped: `(pairs L).reverse = pairs (L.reverse.map flipPort)`. The entry port of a step becomes the exit port of the opposite step. -/
theorem pairs_reverse (L : List (Fin 2)) :
    (pairs L).reverse = pairs (L.reverse.map flipPort) := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
    have := p.isLt
    rw [List.reverse_cons, List.map_append, pairs_append, ← ih]
    simp [pairs, flipPort]
    omega

/-- `pairs` is injective: if two port sequences `a`, `b` on `C_3` have the same port list `pairs a = pairs b`, then `a = b`. -/
theorem pairs_inj : ∀ {a b : List (Fin 2)}, pairs a = pairs b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [pairs] at h
  | _ :: _, [], h => by simp [pairs] at h
  | _ :: _, _ :: _, h => by
      simp only [pairs, List.cons.injEq] at h
      rw [Fin.ext h.1, pairs_inj h.2.2]

/-- The number of ports `1` is additive over concatenation: `c1 (a ++ b) = c1 a + c1 b`. -/
theorem c1_append (a b : List (Fin 2)) : c1 (a ++ b) = c1 a + c1 b := by
  induction a with
  | nil => simp [c1]
  | cons p ps ih => simp only [List.cons_append, c1, ih]; omega

/-- Reversing a port sequence does not change the number of ports `1`: `c1 L.reverse = c1 L`. -/
theorem c1_reverse (L : List (Fin 2)) : c1 L.reverse = c1 L := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
    rw [List.reverse_cons, c1_append, ih]
    simp only [c1]
    omega

theorem c0_map_flip (L : List (Fin 2)) : c0 (L.map flipPort) = c1 L := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
    have := p.isLt
    simp only [List.map_cons, c0, c1, flipPort, ih]
    split_ifs <;> omega

/-- On `C_3` every port sequence is a path: it ends at `u + #0 + 2·#1 (mod 3)` and meets the ports
`pairs ps`. -/
theorem ring3_portPath (u : Fin 3) (ps : List (Fin 2)) :
    portPath ComposeFacts.ring3PortGraph u ps =
      some (⟨(u.val + c0 ps + 2 * c1 ps) % 3, Nat.mod_lt _ (by omega)⟩, pairs ps) := by
  induction ps generalizing u with
  | nil =>
    have := u.isLt
    simp only [portPath, c0, c1, pairs, Option.some.injEq, Prod.mk.injEq, and_true]
    apply Fin.ext
    simp only
    omega
  | cons p ps ih =>
    have hd : p.val < ComposeFacts.ring3PortGraph.degree u := p.isLt
    rw [portPath]
    simp only [hd, ↓reduceIte]
    rw [ih]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, rfl⟩
    apply Fin.ext
    have := p.isLt
    simp only [ComposeFacts.ring3PortGraph, c0, c1]
    split_ifs <;> simp only <;> omega

theorem ring3_viewTrace (u v : Fin 3) (ps : List (Fin 2)) :
    viewTrace ComposeFacts.ring3PortGraph u ps = viewTrace ComposeFacts.ring3PortGraph v ps := by
  induction ps generalizing u v with
  | nil => rfl
  | cons p ps ih =>
    have hu : p.val < ComposeFacts.ring3PortGraph.degree u := p.isLt
    have hv : p.val < ComposeFacts.ring3PortGraph.degree v := p.isLt
    rw [viewTrace, viewTrace]
    simp only [hu, hv, ↓reduceIte]
    rw [ih (ComposeFacts.ring3PortGraph.nbr u p) (ComposeFacts.ring3PortGraph.nbr v p)]
    rfl

theorem ring3_sameView : MobilityMatters.Survey.Rendezvous.SameView ComposeFacts.ring3PortGraph 0 1 := by
  intro ps
  exact ring3_viewTrace 0 1 ps

theorem ring3_not_palindrome :
    ¬ MobilityMatters.Survey.Rendezvous.PalindromePath ComposeFacts.ring3PortGraph 0 1 := by
  rintro ⟨ps, tr, h, hrev⟩
  rw [ring3_portPath] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hv, rfl⟩ := h
  rw [pairs_reverse] at hrev
  have hps := pairs_inj hrev
  have hc := congrArg c0 hps
  rw [c0_map_flip, c1_reverse] at hc
  have hval := congrArg Fin.val hv
  simp only [Fin.val_zero, Fin.val_one] at hval
  omega

theorem ring3_not_feasible :
    ¬ MobilityMatters.Survey.Rendezvous.AsyncAnonFeasible ComposeFacts.ring3PortGraph 0 1 := by
  rintro (h | h)
  · exact h ring3_sameView
  · exact ring3_not_palindrome h

end MobilityMatters.Survey.Rendezvous.GuilbaultRing
