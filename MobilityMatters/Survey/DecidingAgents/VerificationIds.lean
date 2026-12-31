module

public import MobilityMatters.Assemble.DecidingAgentsVerify

@[expose] public section

/-!
# Verification with identifier-dependent certificates (variant `verification` of `deciding-agents`)

LEMMA MODULE (task #193, step 2, 18 Nov 2026); NOT GENERATED. It gives the class `MAVid` that
the open question `Claims.deciding_agents.open_verification_deciding_agents_0` reads:
[Bampas2018Mobile], §8 Discussion, printed p.33: "the certificates ... do not depend on the agent
identifiers ... it would also be interesting to consider mobile agent verification classes in
which the certificates may depend on the agent identifiers."

`MAVid ax P prog` is `MAV ax P prog` (Definition 5, p.9; `Assemble/DecidingAgentsVerify.lean`)
with the order of the certificate and the identifiers swapped on the yes side: for every
injective assignment of identifiers some certificate makes every agent accept. The no side is
unchanged (every certificate, every injective assignment: every agent decides and some agent
rejects).

Reading (F1 of the contract #193): `P` ranges over the problems of the engine, the predicates of
`(G, s, x)` closed under port-preserving isomorphisms (no identifiers, no computability
requirement), and programs are arbitrary deterministic functions with unbounded state, not Turing
machines. So the open question is stated for the model's classes, not literally for the paper's
Turing-machine protocols.

Not a fact here: `teamsize ∉ MAVid` (the gluing of Proposition 7, p.23, still applies, since the
no side quantifies over all certificates); this is an unproved sketch.

## Why open_0 (`MAVid ⊋ MAV`) stays open in the model (task #348, ruling 6 Dec 2026)

`Claims.deciding_agents.open_verification_deciding_agents_0` is neither proved nor refuted here;
its statement is unchanged.  Two arguments were tried (Step-1 notes of #348, 4 Dec 2026):

* (b) **Collapse `MAVid ⊆ MAV` by fake identifiers.**  A program can read its certificate as a
  pair (fake identifier `f_i`, certificate `y_i`), ignore its real identifier and run the `MAVid`
  program with `f_i` and `y_i`.  The yes side then holds uniformly (honest `f_i := i`, the `MAVid`
  certificate for those identifiers, for every real assignment).  The no side fails in general: a
  dishonest certificate may give two agents the **same** fake identifier, and `MAVid`'s no side
  says nothing about non-injective assignments.  Pairing the fake identifier with the real one
  restores injectivity but makes the yes certificate depend on the real identifiers again.  With
  one agent no collision is possible: `mavid_imp_mav_single` (`VerificationIdsOpen.lean`, PROVED,
  a partial result beside the open row).
* (a) **Separation.**  Certificates are per agent, so in `MAV` they already break every symmetry,
  and real identifiers are injective in both classes; the only extra power of `MAVid` is that the
  honest certificate may describe the identifier assignment, which is unchecked on no-instances.
  The standard gluing impossibilities (Prop. 7, p.23) transfer to `MAVid` whenever each
  interaction cluster of the glued no-instance is a full copy of the yes-team.  A separating
  problem would need a gluing across copies together with a `MAVid` program robust to the
  collision gap of (b); none was found.

| source | Lean | status |
|---|---|---|
| §8 p.33, identifier-dependent certificates | `MAVid` | definition |
| `MAV ⊆ MAVid` (a certificate chosen before the identifiers serves every assignment) | `mav_imp_mavid` | PROVED |
| `teamsize ∉ MAVid` | none | NOT STATED (sketch only) |
| `MAVid ⊋ MAV` (open_0) | `open_verification_deciding_agents_0` | OPEN, NOT PROVED (arguments (a), (b) above) |
-/

namespace MobilityMatters.Survey.DecidingAgents.Models

open MobilityMatters.Assemble.DecidingAgents

/-- **Verification with identifier-dependent certificates**: on every well-formed yes-instance,
for every injective assignment of identifiers, some certificate makes every agent accept; on every
well-formed no-instance, for every certificate and every injective assignment of identifiers,
every agent decides and some agent rejects. -/
def MAVid (ax : DecideAxes) (P : Problem) (prog : Program) : Prop :=
  ∀ c : Config, VerifyWF ax c →
    (P.1 c → ∀ ids : Fin c.k → ℕ, Function.Injective ids →
        ∃ y : Fin c.k → List Bool, AllAccept ax prog c y ids) ∧
    (¬ P.1 c → ∀ y : Fin c.k → List Bool, ∀ ids : Fin c.k → ℕ, Function.Injective ids →
        SomeReject ax prog c y ids)

/-- **`MAV ⊆ MAVid`**: a certificate chosen before the identifiers serves every assignment of
identifiers. -/
theorem mav_imp_mavid {ax : DecideAxes} {P : Problem} {prog : Program}
    (h : MAV ax P prog) : MAVid ax P prog :=
  fun c hc => ⟨fun hp ids hi =>
    let ⟨y, hy⟩ := (h c hc).1 hp
    ⟨y, hy ids hi⟩, (h c hc).2⟩

end MobilityMatters.Survey.DecidingAgents.Models
