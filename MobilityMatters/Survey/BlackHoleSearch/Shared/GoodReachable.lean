module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation

@[expose] public section

/-!
# Reachable-configuration invariants of `dobrevProtocol` from a rule invariant

Source: Dobrev, Flocchini, Královič and Santoro, TCS 472 (2013), §3 (the token protocol); this file is
only an induction principle over `Reachable` used by the stack-shape invariants of the proof files.

| Source | Lean name | Status |
|---|---|---|
| induction over `Reachable`: an invariant `P` of decoded agent memories that holds for `mem0` and is kept by the protocol rule holds for every agent of every reachable configuration | `reachable_inv_of_rule` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Shared.GoodReachable
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- **Invariant of decoded memories on reachable configurations.** If `P` holds for `mem0` and the
rule of `dobrevProtocol w` keeps `P` of decoded states, then on every `Reachable` configuration (any
team size `k`, any black-hole node `b`) every agent's decoded memory satisfies `P`. Induction on
`Reachable`: initial states are the code of `mem0`; a delay changes nothing; node and arrival steps
change only the selected agent's state, by the rule (`delivered` keeps the states); a death keeps
all states. -/
theorem reachable_inv_of_rule (w : GraphInst) (P : Mem → Prop) (h0 : P mem0)
    (hr : ∀ (s : ℕ) (v : LocalView w.D),
      (∀ m, Encodable.decode (α := Mem) s = some m → P m) →
      ∀ m, Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m → P m)
    {k : ℕ} (b : Fin w.n) {c : Configuration w k}
    (h : Reachable b (dobrevProtocol w) c) :
    ∀ i m, Encodable.decode (α := Mem) (c.agents.state i) = some m → P m := by
  induction h with
  | initial =>
    intro i m hm
    change Encodable.decode (α := Mem) (Encodable.encode mem0) = some m at hm
    rw [Encodable.encodek, Option.some.injEq] at hm
    subst hm
    exact h0
  | @next c _ i _ _ hs ih =>
    cases hs with
    | delay => exact ih
    | node _ r en hc ht =>
      intro j
      rw [compute_state]
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact hr _ _ (ih j)
      · rw [Function.update_of_ne hj]; exact ih j
    | arrival _ p tail transit fifo safe r hc ht =>
      intro j
      rw [compute_state]
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]
        exact hr _ _ (by rw [delivered_state]; exact ih j)
      · rw [Function.update_of_ne hj, delivered_state]; exact ih j
    | death i p tail transit fifo black =>
      intro j
      show ∀ m, Encodable.decode (α := Mem) ((delivered c b i p).agents.state j) = some m → P m
      rw [delivered_state]; exact ih j

end MobilityMatters.Survey.BlackHoleSearch.Shared.GoodReachable
