module

public import MobilityMatters.Survey.BfsAgents.Dispersed.LeaderDefs

@[expose] public section

/-!
# bfs-agents / dispersed: the visit model of the election for one guess (subtask of hub task 3038)

Definitions only (sorry-free), shared by the pieces of hub task 3038 (`exists_guessSpec`,
[Chand2025Trees] Alg. 1-6 for one guessed length). The route separates the movement from the
algorithm:

* **the visit model** (`VProg`, `vRun`): in every macro round every agent, standing on its start
  node, either stays home or visits one neighbour through a port of its choice; all agents that
  stand on the same node in the middle of the round see each other's labels, states and arrival
  ports (`none`: the agent is at home there), update their states and return home. Meeting with
  Neighbor ([Chand2025Trees] Alg. 1), the convergecasts and broadcasts over fragment trees and the
  fragment merges of Alg. 2-6 are programs of this model;
* **the simulation** (`vStep`): one macro round is two rounds of the abstract run (go, come
  back), so every agent is home in every even round. Records: `vEven s` in the even rounds after
  the first, `vOdd s a d` in the odd rounds (state, code of the arrival port, home degree); the
  start record is read as the first state (`vState`), which is sound when its tag is not `0`
  (`encGuess L B` with `0 < L`);
* `VSim`: the simulation is exact; `VGuessSpec`: `GuessSpec` for a program of the visit model,
  on the macro run up to macro round `B / 2`.

| source | Lean name | status |
|---|---|---|
| visit model | `VProg`, `vPort`, `vLoc`, `vArr`, `vObs`, `vNext`, `vRun` | definitions |
| decoding inverts coding | `optDec_optCode` | PROVED |
| records of the simulation | `optCode`, `optDec`, `vEven`, `vOdd`, `vState`, `vIsOdd`, `vArrCode`, `vHome` | definitions |
| the simulating rule | `vStep` | definition |
| exact simulation | `VSim` | definition |
| Alg. 1-6 and §4.3 aggregation in the visit model | `VGuessSpec` | definition |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- A **program of the visit model**. `act d l s`: from the degree of the home node, the label and
the state, the port to visit (`none`: stay home). `upd d l s me obs`: the new state, from the
degree of the home node, the label, the state, the agent's own arrival port at the meeting node
(`none` when it stayed home) and the multiset of the labels, states and arrival ports of the other
agents at the meeting node. -/
structure VProg where
  /-- the port to visit -/
  act : ℕ → ℕ → ℕ → Option ℕ
  /-- the new state -/
  upd : ℕ → ℕ → ℕ → Option ℕ → Multiset (ℕ × ℕ × Option ℕ) → ℕ

/-- The port agent `i` visits in the macro configuration `s` (a real port of its home node). -/
def vPort (P : VProg) (w : GraphAgentInstance) (s : Fin w.team → ℕ) (i : Fin w.team) :
    Option (Fin w.D) :=
  match P.act (w.G.degree (w.start i)) (w.labels i) (s i) with
  | some p => if h : p < w.D ∧ p < w.G.degree (w.start i) then some ⟨p, h.1⟩ else none
  | none => none

/-- The meeting node of agent `i`: the neighbour it visits, or its home. -/
def vLoc (P : VProg) (w : GraphAgentInstance) (s : Fin w.team → ℕ) (i : Fin w.team) : Fin w.n :=
  match vPort P w s i with
  | some p => w.G.nbr (w.start i) p
  | none => w.start i

/-- The arrival port of agent `i` at its meeting node (`none`: it stayed home). -/
def vArr (P : VProg) (w : GraphAgentInstance) (s : Fin w.team → ℕ) (i : Fin w.team) :
    Option ℕ :=
  (vPort P w s i).map fun p => (w.G.rev (w.start i) p).val

/-- The labels, states and arrival ports of the other agents at the meeting node of agent `i`. -/
def vObs (P : VProg) (w : GraphAgentInstance) (s : Fin w.team → ℕ) (i : Fin w.team) :
    Multiset (ℕ × ℕ × Option ℕ) :=
  (Finset.univ.filter (fun j => j ≠ i ∧ vLoc P w s j = vLoc P w s i)).val.map
    (fun j => (w.labels j, s j, vArr P w s j))

/-- One macro round of agent `i`. -/
def vNext (P : VProg) (w : GraphAgentInstance) (s : Fin w.team → ℕ) (i : Fin w.team) : ℕ :=
  P.upd (w.G.degree (w.start i)) (w.labels i) (s i) (vArr P w s i) (vObs P w s i)

/-- **The macro run** of the visit model from the states `s₀`. -/
def vRun (P : VProg) (w : GraphAgentInstance) (s₀ : Fin w.team → ℕ) : ℕ → Fin w.team → ℕ
  | 0 => s₀
  | k + 1 => fun i => vNext P w (vRun P w s₀ k) i

/-- The code of an optional port. -/
def optCode : Option ℕ → ℕ
  | none => 0
  | some q => q + 1

/-- The optional port of a code. -/
def optDec : ℕ → Option ℕ
  | 0 => none
  | q + 1 => some q

/-- Decoding inverts coding. -/
theorem optDec_optCode (x : Option ℕ) : optDec (optCode x) = x := by
  cases x <;> rfl

/-- The record of the state `s` in an even round (after the first). -/
def vEven (s : ℕ) : ℕ := Nat.pair 0 (Nat.pair 0 s)

/-- The record in an odd round: the state `s`, the code `a` of the arrival port and the degree
`d` of the home node. -/
def vOdd (s a d : ℕ) : ℕ := Nat.pair 0 (Nat.pair 1 (Nat.pair s (Nat.pair a d)))

/-- The record is an odd-round record. -/
def vIsOdd (r : ℕ) : Bool := decide (r.unpair.1 = 0 ∧ r.unpair.2.unpair.1 ≠ 0)

/-- The state held in a record (a record of tag other than `0` is a start record, read as is). -/
def vState (r : ℕ) : ℕ :=
  if r.unpair.1 = 0 then
    (if r.unpair.2.unpair.1 = 0 then r.unpair.2.unpair.2 else r.unpair.2.unpair.2.unpair.1)
  else r

/-- The code of the arrival port in an odd-round record. -/
def vArrCode (r : ℕ) : ℕ := r.unpair.2.unpair.2.unpair.2.unpair.1

/-- The home degree in an odd-round record. -/
def vHome (r : ℕ) : ℕ := r.unpair.2.unpair.2.unpair.2.unpair.2

/-- **The simulating rule**: in an even round (at home) the agent asks the program for a port and
goes there, keeping its state, its arrival code and its home degree; in an odd round (at the
meeting node) it updates its state from the co-located agents' odd records and goes back through
its arrival port. -/
def vStep (P : VProg) : Step := fun d arr l r obs =>
  if vIsOdd r then
    (vEven (P.upd (vHome r) l (vState r) (optDec (vArrCode r))
        (obs.map fun p => (p.1, vState p.2, optDec (vArrCode p.2)))),
      optDec (vArrCode r))
  else
    match P.act d l (vState r) with
    | some p => if p < d then (vOdd (vState r) (arr p + 1) d, some p) else (vOdd (vState r) 0 d, none)
    | none => (vOdd (vState r) 0 d, none)

/-- **The simulation is exact**: from start records of tag other than `0`, in round `2k` every
agent is home with the record of its `k`-th macro state, and in round `2k+1` it stands on its
meeting node with the odd record of that state. -/
def VSim : Prop :=
  ∀ (P : VProg) (w : GraphAgentInstance) (s₀ : Fin w.team → ℕ), (∀ i, (s₀ i).unpair.1 ≠ 0) →
    ∀ k : ℕ,
      (∀ i, runFrom (vStep P) w (homeConf w s₀) (2 * k) i =
        (w.start i, if k = 0 then s₀ i else vEven (vRun P w s₀ k i))) ∧
      (∀ i, runFrom (vStep P) w (homeConf w s₀) (2 * k + 1) i =
        (vLoc P w (vRun P w s₀ k) i,
          vOdd (vRun P w s₀ k i) (optCode (vArr P w (vRun P w s₀ k) i)) (w.G.degree (w.start i))))

/-- **`GuessSpec` in the visit model** ([Chand2025Trees] Alg. 1-6 and the aggregation of §4.3
for the guessed length `L` and the budget `B`, as a program of the visit model): from the start
states `encGuess L B`, in macro round `B / 2` the flags `ok` agree, a raised flag certifies a
`LeaderPost`, the flag is raised when every label fits `L`, `L ≤ 6 log₂ n + 18` and the budget
suffices, and every state up to macro round `B / 2` has `O(log n + L + log B)` bits. -/
def VGuessSpec : Prop :=
  ∃ P : VProg, ∃ ok : ℕ → Bool, ∃ info : ℕ → LeaderInfo, ∃ C : ℕ,
    ∀ w : GraphAgentInstance, Admitted w → ∀ L B : ℕ, 0 < L → B % 2 = 0 →
      (∀ i j, ok (vRun P w (fun _ => encGuess L B) (B / 2) i) =
        ok (vRun P w (fun _ => encGuess L B) (B / 2) j)) ∧
      ((∃ i, ok (vRun P w (fun _ => encGuess L B) (B / 2) i) = true) →
        LeaderPost w fun i => info (vRun P w (fun _ => encGuess L B) (B / 2) i)) ∧
      (Fits w L → L ≤ 6 * Nat.log2 (instanceSize w) + 18 →
        C * (instanceSize w * Nat.log2 (instanceSize w) +
          maxDeg w * L * Nat.log2 (instanceSize w)) + C ≤ B →
        ∀ i, ok (vRun P w (fun _ => encGuess L B) (B / 2) i) = true) ∧
      (∀ k ≤ B / 2, ∀ i, Nat.size (vRun P w (fun _ => encGuess L B) k i) ≤
        C * (Nat.log2 w.n + L + Nat.size B) + C)

end MobilityMatters.Survey.BfsAgents.DispersedAbs
