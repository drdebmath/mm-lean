module

public import MobilityMatters.Papers.BlackHoleModel

@[expose] public section

/-!
# Mobile Search for a Black Hole in an Anonymous Ring

Stefan Dobrev, Paola Flocchini, Giuseppe Prencipe, Nicola Santoro.
*Algorithmica* 48(1): 67–90, 2007 (DISC 2001).  DOI 10.1007/s00453-006-1232-z.
Read: `papers/Dobrev2007Ring.pdf` (the journal version), §§1–2.

## The model (§2.1)

A ring of `n` anonymous nodes, each with two ports; a team of `k` asynchronous agents that
start at the same node (the *home base*, co-located agents), communicate through whiteboards
accessed in mutual exclusion, and obey the same protocol; a black hole that destroys every agent
arriving at it without trace.  "BHS is solved if at least one agent survives and if all surviving
agents know the location of the black hole within finite time (explicit termination)."

This is the model of `Papers/BlackHoleModel.lean` on its ring graph `ring n` (ports `0` and `1`
lead to the next and the previous node: an oriented ring, which the adversary may choose; the
port type `Fin D` is any `D ≥ 2`, so that the protocol may also be one for larger degrees).  Two differences, both of which only make the impossibility results stronger:

* the paper's agents are anonymous; the model gives them distinct identifiers;
* the paper's agents must know the location of the black hole; the model asks a terminated
  agent to report one path to it.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| §2.1, the model | `BlackHoleModel.Protocol`, `run`, `Fair`, `Solved`, `Solves`; `BlackHoleModel.ring` | DEFINED |
| Lemma 1, p. 71: at least two agents are needed | `lemma1`, `lemma1_team` | PROVED (every ring of `n ≥ 3` nodes) |
| Lemma 2, p. 71: the black hole cannot be found if the size of the ring is not known | `lemma2` (= `BlackHoleModel.rings_size_unknown`) | PROVED for the rings of 3 and 5 nodes (see below) |
| Lemma 3, p. 71 (the adversary forces two agents out, and a causal chain) | — | NOT STATED |
| Theorem 1, p. 72: `(n - 1) log (n - 1) + O(n)` moves, whatever the number of agents | — | NOT STATED (the adversary's stages and its "virtual executions" are not formalised; the model has no cost measure) |
| Theorems 2, 3 (Algorithm DIVIDE: two agents, `2 n log n + O(n)` moves; optimality) | — | NOT STATED |
| Theorems 4–6 (`2n - 4` ideal time; Algorithm OPTTIME) | — | NOT STATED |
| Theorem 7 (Algorithm TRADEOFF) | — | NOT STATED |
| §4: dispersed agents (Theorems 8–12, Lemmas 4–10) | — | NOT STATED (the model has co-located agents only) |

Genuinely proved: Lemma 1 (for every ring), and Lemma 2 in the form "no protocol solves both
the 3-node ring and the 5-node ring for every position of the black hole", which is the
impossibility the lemma states (a protocol that does not know `n` must work on every ring).
The paper proves Lemma 2 with a ring of any size `n` and the ring of size `n + 2`; the Lean
proof is the same argument with `n = 3`, and the general `n` is not formalised.

## The proof of Lemma 2, as formalised

"Consider a synchronous execution of `A` on a ring `R = x_0, …, x_{n-1}` where `k ≥ 2` agents are
initially co-located in `x_0` and where `x_b` is the black hole.  After a finite time `t` all
surviving agents know the location of the black hole `x_b`.  Consider now a ring
`R' = x_0, …, x_{b-1}, u, z, v, x_{b+1}, …, x_{n-1}` ... any movement from `x_{b-1}` to `u` and from
`x_{b+1}` to `v` will take more than `t` time units."  Here `R` is the 3-node ring with the
black hole at `1`, and `R'` is the 5-node ring in which `1` is replaced by `u, z, v = 1, 2, 3`
(`f` maps the nodes `0, 2` of `R` to `0, 4`).  The agents destroyed in `R` are delayed in `R'`
(`BlackHoleModel.transfer`, which is Lemma 2.1 of [Dobrev2006Searching] across two networks);
the other agents see the same things.  A terminated agent reports a path; in `R'` this path leads
to one node, and the adversary puts the black hole at another node among `u, z, v`, none of
which has been visited.

## Remarks on the paper

* The paper's proof of Lemma 2 says that the agents "will incorrectly report that the links
  incident to the black hole are those from `u` and `v`".  With the model's weaker report (one
  path to the black hole), the path reported in `R'` might lead to `z`; the formal proof then
  puts the black hole at `u` or at `v` instead.  The argument is otherwise the paper's.

[Dobrev2007Ring]: https://doi.org/10.1007/s00453-006-1232-z
[Dobrev2006Searching]: https://doi.org/10.1007/s00446-006-0154-y
-/

namespace MobilityMatters.Papers.Dobrev2007Ring

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

/-! ## Lemma 1: at least two agents -/

/-- **Lemma 1 of [Dobrev2007Ring]**: "At least two agents are needed to locate the black hole."
("If there is only one agent, the BHS problem is obviously unsolvable because the only agent
would necessarily disappear in the black hole.")  For every protocol run by a single agent on
a ring of `n ≥ 3` nodes there is a position of the black hole where it fails. -/
theorem lemma1 {S W : Type*} (n : ℕ) (hn : 3 ≤ n) (D : ℕ) (hD : 2 ≤ D) (P : Protocol S W D) :
    ∃ b : ZMod n, b ≠ 0 ∧ ¬ Solves (ring n hn D hD) 0 b P 1 := by
  have h1 : ((1 : ℕ) : ZMod n) ≠ 0 := zmod_natCast_ne_zero (by norm_num) (by omega)
  have h2 : ((2 : ℕ) : ZMod n) ≠ 0 := zmod_natCast_ne_zero (by norm_num) (by omega)
  have h12 : (1 : ZMod n) ≠ 2 := by
    intro h; apply h1; push_cast; linear_combination -h
  obtain ⟨b, hb, hf⟩ := one_agent_fails (ring n hn D hD) (ring_noLoops hn hD) P 0 1 2
    (by exact_mod_cast h1) (by exact_mod_cast h2) h12
  exact ⟨b, hb, not_solves_of_fails hf⟩

/-- **Lemma 1, in terms of the size of the team**: a protocol that locates the black hole
wherever it is on a ring of `n ≥ 3` nodes uses at least two agents. -/
theorem lemma1_team {S W : Type*} (n : ℕ) (hn : 3 ≤ n) (D : ℕ) (hD : 2 ≤ D)
    (P : Protocol S W D) (k : ℕ) (hsolves : ∀ b : ZMod n, b ≠ 0 → Solves (ring n hn D hD) 0 b P k) :
    2 ≤ k := by
  by_contra hk
  interval_cases k
  · have h1 : ((1 : ℕ) : ZMod n) ≠ 0 := zmod_natCast_ne_zero (by norm_num) (by omega)
    exact not_solves_zero _ _ _ _ (hsolves 1 (by exact_mod_cast h1))
  · obtain ⟨b, hb, hf⟩ := lemma1 n hn D hD P
    exact hf (hsolves b hb)

/-! ## Lemma 2: the size of the ring must be known -/

/-- **Lemma 2 of [Dobrev2007Ring]**: "It is impossible to find the black hole if the size of the
ring is not known."  A protocol that does not know the size of the ring is one protocol for all
rings; no protocol, with any number of agents, locates the black hole both on the 3-node ring
(black hole at `1`) and on the 5-node ring (black hole anywhere).  The proof is the paper's
(see the module docstring); it is `BlackHoleModel.rings_size_unknown`. -/
theorem lemma2 {S W : Type*} (D : ℕ) (hD : 2 ≤ D) (P : Protocol S W D) (k : ℕ) :
    ¬ Solves (ring 3 le_rfl D hD) 0 1 P k ∨
      ∃ b : ZMod 5, b ≠ 0 ∧ ¬ Solves (ring 5 (by norm_num) D hD) 0 b P k :=
  rings_size_unknown D hD P k

end MobilityMatters.Papers.Dobrev2007Ring
