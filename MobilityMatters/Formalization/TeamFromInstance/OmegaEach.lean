module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The team from the instance: a time `Ω(f)` on **each** instance (task #62, step 2a, 16 Nov 2026)

New, additive module (APPROVAL #62 (2/4), R1).  The lower bound of [Czyzowicz2017Collisionfree],
Theorem 3.4, p. 9 (printed; PDF p. 10), holds "for any network G" with universal constants: its
proof (pp. 9-10 (printed; PDF pp. 10-11)) applies to any collision-free exploration strategies of
the `n` agents on that `G`.  `NeedsOmegaTimeEachOn M f P` says so: one constant `c > 0` such that
on **every** admitted instance of the class `P`, every algorithm that solves it within a uniform
time bound takes time at least `f / c` (`f w ≤ c · time + c`).

It differs from `NeedsOmegaTimeT` (the growth clause: some instance of each size carries the
bound, and `c` may depend on the algorithm), from `NeedsOmegaTimeEveryTeam` (a worst case for
every size and team) and from `NeedsOmegaEach` (algorithm-only measures).

| shape | meaning | status |
|---|---|---|
| `NeedsOmegaTimeEachOn M f P` | one `c > 0`; every algorithm, every admitted `P`-instance it solves within a uniform time: `f ≤ c · time + c` | DEFINED |
| `ThetaBoundTimeEach M a c b t f P` | `ClaimT M a c b t ∧ NeedsOmegaTimeEachOn M f P` | DEFINED |
-/

namespace MobilityMatters.Formalization

/-- **A time `Ω(f)` on each instance of the class `P`** (task #62, APPROVAL R1): one constant
`c > 0`, independent of the algorithm and of the instance, such that every algorithm that solves
an admitted instance of `P` with a uniform time bound takes time at least `f / c` there. -/
def NeedsOmegaTimeEachOn (M : Model) (f : M.World → ℕ) (P : M.World → Prop) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ (alg : M.Algo) (w : M.World), M.admits alg w → P w → M.Solves alg w →
    M.timeBounded alg w → f w ≤ c * M.time alg w + c

/-- **The tightness of the time, the lower side on each instance** (task #62, APPROVAL R1): the
claim (upper side) and `NeedsOmegaTimeEachOn` (lower side, on the class `P`). -/
def ThetaBoundTimeEach (M : Model) (a c b t : Bound M.World) (f : M.World → ℕ)
    (P : M.World → Prop) : Prop :=
  ClaimT M a c b t ∧ NeedsOmegaTimeEachOn M f P

end MobilityMatters.Formalization
