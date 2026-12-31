module

public import MobilityMatters.Formalization.SourceScopes

@[expose] public section

/-!
# The least team on a ring of a given size (task #59, step 2a, 16 Nov 2026)

Additive Framework module (APPROVAL #59, D1).  The survey's optimality records of the
`oblivious-exploration` ring variants give the least team **per ring size `n`**, by classes of `n`
(parity, divisibility by 5 or 10, `3 ∤ n`).  These shapes state that per size, on the existing
model interface only (`M.size`, `M.agents`, `M.admits`, `M.Solves`), through the existing
`fixedSizeTeamScope` (`SourceScopes.lean`) and `ScopedClaim` / `ScopedQuestion` (`Contracts.lean`).
No `Model` field, `Assemble/` part or existing Framework definition changes.

* `TeamSolvesAt M n k`: one program with exactly `k` robots solves every admitted instance of
  size `n`, and that class has an admitted instance (the guard of `ScopedClaim`).
* `TeamFailsAt M n k`: no such program (`ScopedQuestion`, the negation).
* `LeastTeamAt M n c`: `c` robots suffice on the size-`n` rings and every **positive** smaller team
  fails there.  The empty team is excluded on purpose: the exclusive perpetual goal holds vacuously
  for zero robots (`Common/Goals.lean`), and the sources only speak of `k ≥ 1` robots.  This matches
  `DivisibilityRingQuestion` and `PeriodicRingQuestion`, which also require `0 < k`.

The size and the team are fixed **before** the program is chosen, as in the sources ("a ring of
size `n` with `k` robots").  In the ring model, `admits` depends only on the team
(`GraphRobots/Ring.lean`), so a program cannot shrink its class of instances.

| shape | Lean | status |
|---|---|---|
| a team of `k` solves the size-`n` rings | `TeamSolvesAt` | definition |
| a team of `k` cannot | `TeamFailsAt` | definition |
| the least positive team is `c` | `LeastTeamAt` | definition |
| `TeamFailsAt` is the negation of `TeamSolvesAt` | `teamFailsAt_iff_not_teamSolvesAt` | PROVED (`Iff.rfl`) |
| `PeriodicRingQuestion` gives `TeamFailsAt` | `PeriodicRingQuestion.teamFailsAt` | PROVED |
-/

namespace MobilityMatters.Formalization

/-- **A team of `k` robots solves the rings of size `n`**: some program with exactly `k` robots
solves every admitted instance of size `n`, and some size-`n` instance is admitted for it. -/
def TeamSolvesAt (M : Model) (n k : ℕ) : Prop :=
  ScopedClaim M (fixedSizeTeamScope M n k) .finite .finite .finite .finite

/-- **No team of `k` robots solves the rings of size `n`**: the negation of `TeamSolvesAt`.  The
adversary may pick a different admitted size-`n` instance against each program. -/
def TeamFailsAt (M : Model) (n k : ℕ) : Prop :=
  ScopedQuestion M (fixedSizeTeamScope M n k) .finite .finite .finite .finite

/-- **The least positive team on the rings of size `n` is `c`**: `c` robots suffice, and every
team of `k` robots with `0 < k < c` fails. -/
def LeastTeamAt (M : Model) (n c : ℕ) : Prop :=
  TeamSolvesAt M n c ∧ ∀ k, 0 < k → k < c → TeamFailsAt M n k

theorem teamFailsAt_iff_not_teamSolvesAt (M : Model) (n k : ℕ) :
    TeamFailsAt M n k ↔ ¬ TeamSolvesAt M n k := Iff.rfl

/-- The periodic impossibility (`PeriodicRingQuestion`, [Ilcinkas2019Exploration] Lemma 1) read at
one size and one team. -/
theorem PeriodicRingQuestion.teamFailsAt {M : Model} (h : PeriodicRingQuestion M)
    {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k) (hd : k ∣ n) (hlt : 2 * k < n) :
    TeamFailsAt M n k :=
  h n k hn hk hd hlt

end MobilityMatters.Formalization
