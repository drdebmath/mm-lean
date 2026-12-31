module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

set_option linter.unusedVariables false

/-!
# Terminating O(1)-bit dispersion on a ring, when terminated agents are detectable

This file formalises **Theorem 2** of the report `proof/dispersion-ring.md` (*Terminating
O(1)-bit dispersion of anonymous randomized agents on rings from arbitrary configurations*), in
the model `M_vis` of its Section 3, with the algorithm **Straight-Settle**.

The report's theorem:

> **Theorem 2.** In `M_vis`, on any ring with any port labelling, any `1 ≤ k ≤ n`, any initial
> configuration, and with `n` and `k` unknown, Straight-Settle uses `O(1)` bits per agent. With
> probability 1, every agent terminates by the end of round `k - 1` (rounds numbered from 0),
> and the final configuration is dispersed.

The model `M_vis` is the model of Molla–Moses (TAMC 2019) and Das–Bose–Sau (CALDAM 2021) —
an anonymous ring `C_n` with an arbitrary port labelling, synchronous rounds, anonymous agents
that know neither `n` nor `k` — with one extra bit of sensing: **an active agent can tell
whether a terminated agent sits at its current node**.  The report's Theorem 1 (impossibility in
the model `M_inv`, where a terminated agent is invisible) is *not* formalised here.

The Local Leader Election (LLE) of Molla–Moses is abstracted, exactly as the report does: the
election is an arbitrary choice function, and the theorem holds for **every** outcome of it, so
it holds for the randomized LLE of the paper as well.  The randomness of the LLE and its
`O(log k)` sub-rounds are therefore not formalised; what is proved is the report's *Safety*,
*Liveness and time*, and *Memory*.  Since the theorem holds for every outcome of the election,
the report's "with probability 1" comes for free.

One reading of the algorithm is worth spelling out.  Step 1 of **Straight-Settle** says: "If a
terminated agent is present at `v`, do nothing in this step."  We read this as: the agent does
not run the election and does not terminate at `v`; it nevertheless moves on in step 3.  This is
the reading under which the report's own liveness argument works, since the agent has to visit
`k` distinct nodes, one per round.

## Linkage (audit task 327)

Class (c): a result in its own model `M_vis` (ring, detectable terminated agents, abstracted
election), not a proof of a generated row. Work-registry id
`dispersion-visible-stop-abstract-election-construction`, canonical theorem `straightSettle`.
Its users: `ObligationsDispersion.Visible.straight_settle_terminates`
(`Formalization/ObligationsDispersion.lean`) applies `straightSettle` to prove a Framework
`Claim` over `ringVisibleModelWith`, restated as `question_ring_termination_visible` in
`Survey/Dispersion/Proofs.lean`. That model is not the generated `model_ring`: it grants the
detection of terminated agents, which is not an axis of the survey, so no generated declaration
of `dispersion/ring` is proved from this file, and no bridge can exist without that axis
(`no_terminating_dispersion_invisible_ring` refutes the question in the model without it).
`Theorems/DispersionRingVisible/Bridge.lean` (`step_agrees_stepCfg`) is not a bridge to a
generated row: it shows that one round of `M_vis` with a lone agent agrees with the engine of
`Common/Round.lean` (instantiated through `Graphs/AgentsRound.lean`).
The survey question this file speaks to is the generated `Claims.dispersion.open_ring_dispersion_0`
(record `dispersion/ring/open/content-bc9a05bc6f4f03fd94c18d7855a44a04a6f9086220fa824f90e68047a1ccd3ba`).
That generated declaration is a `True` placeholder (`Formalization/Claims/Dispersion/Ring.lean`:
the question names no measure the model can state). `Survey/Dispersion/Proofs.lean`
discharges it by `trivial`, not from this file.

## The model

* The ring has `n ≥ 3` nodes, `ZMod n`; the successor of `x` is `x + 1` ("clockwise").
  Each node has the two ports `0` and `1`; the **port labelling** `lab` says, at each node
  independently, which of the two neighbours is the port `0`.  As in Molla–Moses and
  Das–Bose–Sau, "there is no relation between the two port numbers of an edge", so there is no
  orientation and no chirality in general.
* The `k ≤ n` agents are anonymous and know neither `n` nor `k`.  A configuration gives, for
  every agent, its node and its memory.
* The memory of an agent of **Straight-Settle** is its **status** (`active` or `terminated`) and
  the **port through which it entered its current node** (`none` before its first move): six
  states, that is three bits.  Nothing else is stored, because the LLE is abstracted.
* Rounds are synchronous.  In a round, an agent that has terminated does not move.  An active
  agent at a node that holds a terminated agent does not run the election and does not
  terminate (step 1 of the algorithm): it only moves on (step 3).  At every other node the
  election names exactly one of the active agents there, and that agent terminates at the node
  (step 2).  Every other active agent leaves through port `0` if it has not moved yet, and
  through the port it did **not** enter by otherwise, recording the port it entered its new
  node by (step 3).

## The proof, in outline

1. **Safety.** At most one agent is terminated at each node, at all times (`run_safe`).
2. **The straight line.** An active agent keeps the same direction around the ring: after `t`
   rounds it is at `x₀ + t * s`, where `s` is the offset of its first move (`run_straight`).
   Hence the `k` nodes it visits in the rounds `0, …, k - 1` are distinct, because `k ≤ n`.
3. **Liveness and time.** If an agent were still active after round `k - 1`, then each of the
   `k` distinct nodes it visited would hold a terminated agent other than itself, which would
   need `k + 1` agents (`round_terminates`, `straight_terminates`).

## Correspondence

| human proof (report `proof/dispersion-ring.md`) | Lean declaration | status |
|---|---|---|
| §1, the model: ring with an arbitrary port labelling | `Node`, `Lab`, `cwPort`, `ccwPort`, `nbr` | proved |
| §1, the model: synchronous rounds, `k ≤ n` anonymous agents | `Config`, `run`, `stepCfg` | proved |
| §3, `M_vis`: a terminated agent is detectable (one presence bit) | `hasTerm`, `leaderAt` | proved |
| §3, the memory of Straight-Settle: status and entry port | `Status`, `AgentState`, `card_agentState` | proved |
| §3, the algorithm: steps 1, 2 and 3 of Straight-Settle | `stepCfg`, `exitPort`, `revPort` | proved |
| §3, the Local Leader Election abstracted as an arbitrary choice | `Election`, `ElectionOK` | proved |
| §3, *Safety*: at most one terminated agent per node | `Safe`, `run_safe` | proved |
| §3, *Liveness and time*: the agent keeps the same direction | `run_straight`, `nbr_other`, `moveOff_of_entry` | proved |
| §3, *Liveness and time*: each visited node holds a terminated agent | `round_terminates` | proved |
| §3, *Liveness and time*: the counting, `k + 1` agents | `straight_terminates` | proved |
| §3, *Memory*: `O(1)` bits per agent | `card_agentState` | proved |
| §3, Theorem 2 | `straightSettle` | proved |
| §3, "each round's LLE ends with probability 1 in `O(log k)` sub-rounds" | — | not formalised (the LLE is abstracted) |
| §3, "time `O(k)` is optimal up to a factor of 2" | — | not formalised (a lower bound) |
-/

namespace MobilityMatters.Theorems.DispersionRingVisible

/-! ## The ring -/

/-- The nodes of a ring of `n` nodes; the clockwise successor of `x` is `x + 1`.  The report
requires `n ≥ 3`, so that the ring is a simple cycle. -/
abbrev Node (n : ℕ) := ZMod n

/-- A **port labelling** of a ring of `n` nodes: `lab x = true` means that port `0` of the node
`x` leads to the clockwise neighbour `x + 1` and port `1` to `x - 1`; `lab x = false` swaps the
two.  The adversary chooses the labelling independently at each node, so — as in Molla–Moses and
Das–Bose–Sau — "there is no relation between the two port numbers of an edge", and there is no
orientation or chirality in general. -/
def Lab (n : ℕ) := Node n → Bool

variable {n : ℕ} {lab : Lab n}

/-- The other port: the port an agent leaves through when it entered through `p`. -/
def otherPort (p : Fin 2) : Fin 2 := if p = 0 then 1 else 0

/-- The port of `x` that leads to the clockwise neighbour `x + 1`. -/
def cwPort (lab : Lab n) (x : Node n) : Fin 2 := if lab x then 0 else 1

/-- The port of `x` that leads to the counterclockwise neighbour `x - 1`. -/
def ccwPort (lab : Lab n) (x : Node n) : Fin 2 := otherPort (cwPort lab x)

/-- The offset from `x` to the neighbour reached through the port `p`: `+1` if `p` is the
clockwise port of `x`, `-1` otherwise. -/
def off (lab : Lab n) (x : Node n) (p : Fin 2) : Node n :=
  if p = cwPort lab x then 1 else -1

/-- The neighbour of `x` reached through the port `p`. -/
def nbr (lab : Lab n) (x : Node n) (p : Fin 2) : Node n := x + off lab x p

/-- The offset from `x` to its port `0` neighbour: `+1` if `lab x` is true, `-1` otherwise.
This is the direction of the first move of an agent that starts at `x`, since an agent that has
not moved yet leaves through port `0`. -/
def dir (lab : Lab n) (x : Node n) : Node n := if lab x then 1 else -1

/-! ### Elementary facts about the ring -/

lemma otherPort_zero : otherPort (0 : Fin 2) = 1 := rfl

lemma otherPort_one : otherPort (1 : Fin 2) = 0 := rfl

lemma otherPort_ne (p : Fin 2) : otherPort p ≠ p := by
  fin_cases p <;> simp [otherPort]

lemma otherPort_involutive (p : Fin 2) : otherPort (otherPort p) = p := by
  fin_cases p <;> simp [otherPort]

lemma cwPort_ne (lab : Lab n) (x : Node n) : cwPort lab x ≠ ccwPort lab x := by
  cases hb : lab x <;> simp [cwPort, ccwPort, otherPort, hb]

lemma otherPort_cwPort (lab : Lab n) (x : Node n) :
    otherPort (cwPort lab x) = ccwPort lab x := rfl

lemma otherPort_ccwPort (lab : Lab n) (x : Node n) :
    otherPort (ccwPort lab x) = cwPort lab x := by
  cases hb : lab x <;> simp [cwPort, ccwPort, otherPort, hb]

lemma eq_cw_or_ccw (lab : Lab n) (x : Node n) (p : Fin 2) :
    p = cwPort lab x ∨ p = ccwPort lab x := by
  fin_cases p <;> cases hb : lab x <;> simp [cwPort, ccwPort, otherPort, hb]

lemma nbr_cwPort (lab : Lab n) (x : Node n) : nbr lab x (cwPort lab x) = x + 1 := by
  simp [nbr, off]

lemma nbr_ccwPort (lab : Lab n) (x : Node n) : nbr lab x (ccwPort lab x) = x - 1 := by
  rw [nbr, off, ite_eq_right (fun h => cwPort_ne lab x h.symm), sub_eq_add_neg]

lemma nbr_zero (lab : Lab n) (x : Node n) : nbr lab x 0 = x + dir lab x := by
  cases hb : lab x <;> simp [nbr, off, cwPort, dir, hb]

lemma nbr_one (lab : Lab n) (x : Node n) : nbr lab x 1 = x - dir lab x := by
  cases hb : lab x <;> simp [nbr, off, cwPort, dir, hb, sub_eq_add_neg]

lemma two_ne_zero (hn : 3 ≤ n) : (2 : Node n) ≠ 0 := by
  intro h
  have hd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h
  have := Nat.le_of_dvd (by omega) hd
  omega

/-- If, in the ring of the nodes, `x + 1 = x + (-1)`, then `2 = 0`. -/
lemma two_eq_zero_of (h : (x : Node n) + 1 = x + (-1)) : (2 : Node n) = 0 := by
  have h2 : (1 : Node n) = -(1 : Node n) := add_left_cancel (a := (x : Node n)) h
  have h4 : (1 : Node n) + (1 : Node n) = 0 := by
    have hh := congrArg (fun z : Node n => z + (1 : Node n)) h2
    calc _ = -(1 : Node n) + (1 : Node n) := hh
      _ = 0 := by ring
  calc (2 : Node n) = (1 : Node n) + (1 : Node n) := by ring
    _ = 0 := h4

lemma dir_cases (lab : Lab n) (x : Node n) : dir lab x = 1 ∨ dir lab x = -1 := by
  cases hb : lab x <;> simp [dir, hb]

lemma dir_ne_zero (hn : 3 ≤ n) (lab : Lab n) (x : Node n) : dir lab x ≠ 0 := by
  have h1 : (1 : Node n) ≠ 0 := by
    intro h
    have := ZMod.one_eq_zero_iff.mp h
    omega
  cases hb : lab x
  · have h2 : (-1 : Node n) ≠ 0 := by
      intro h
      apply h1
      exact neg_eq_zero.mp h
    have h3 : dir lab x = -1 := by simp [dir, hb]
    rw [h3]
    exact h2
  · have h3 : dir lab x = 1 := by simp [dir, hb]
    rw [h3]
    exact h1

/-- **The other port keeps the direction.** If an agent entered `x` through the port `p`, then the
other port of `x` leads to the node on the other side: if `nbr lab x p = x - s` for `s = ±1`,
then `nbr lab x (otherPort p) = x + s`. -/
lemma nbr_other (hn : 3 ≤ n) (lab : Lab n) (x : Node n) (p : Fin 2) (s : Node n)
    (hs : s = 1 ∨ s = -1) (h : nbr lab x p = x - s) :
    nbr lab x (otherPort p) = x + s := by
  rcases hs with rfl | rfl
  · -- s = 1: the agent came from the counterclockwise side
    by_cases hc : p = cwPort lab x
    · have h1 : x + 1 = x + (-1) := by
        have this := h
        rw [show nbr lab x p = x + 1 by simp [nbr, off, hc]] at this
        simpa only [sub_eq_add_neg] using this
      exact (two_ne_zero hn (two_eq_zero_of h1)).elim
    · have hcc : p = ccwPort lab x := (eq_cw_or_ccw lab x p).resolve_left hc
      rw [hcc, otherPort_ccwPort, nbr_cwPort]
  · -- s = -1: the agent came from the clockwise side
    by_cases hc : p = cwPort lab x
    · rw [hc, otherPort_cwPort, nbr_ccwPort, sub_eq_add_neg]
    · have h1 : x + 1 = x + (-1) := by
        have this := h
        rw [show nbr lab x p = x + (-1) by simp [nbr, off, hc]] at this
        have this2 : x - (-1) = x + 1 := by ring
        rw [this2] at this
        exact this.symm
      exact (two_ne_zero hn (two_eq_zero_of h1)).elim

/-! ## The agents -/

/-- Whether an agent is still active or has terminated. -/
inductive Status where
  | active
  | terminated
  deriving DecidableEq, Repr

instance : Fintype Status where
  elems := {Status.active, Status.terminated}
  complete := by intro s; cases s <;> simp

/-- The memory of an agent of **Straight-Settle**: its status, and the port through which it
entered its current node (`none` before its first move).  Nothing else is stored: the Local
Leader Election is abstracted, so it costs no memory here. -/
structure AgentState where
  /-- Whether the agent is still active. -/
  status : Status
  /-- The port through which the agent last entered its node; `none` at the start. -/
  entry : Option (Fin 2)
  deriving DecidableEq, Repr

/-- The agent state, as a pair; this is how it is counted below. -/
def AgentState.equivProd : AgentState ≃ (Status × Option (Fin 2)) where
  toFun := fun s => (s.status, s.entry)
  invFun := fun p => ⟨p.1, p.2⟩
  left_inv := by intro s; rfl
  right_inv := by intro p; rfl

instance : Fintype AgentState :=
  Fintype.ofEquiv (Status × Option (Fin 2)) AgentState.equivProd.symm

/-- **The memory of Straight-Settle is `O(1)` bits.** The state of an agent is its status (two
values) and its entry port (three values), so there are six states, that is three bits. -/
theorem card_agentState : Fintype.card AgentState = 6 := by
  rw [Fintype.card_congr AgentState.equivProd, Fintype.card_prod]
  rw [Fintype.card_option]
  have h : Fintype.card Status = 2 := rfl
  rw [h]
  norm_num

/-- A configuration of `k` agents on a ring of `n` nodes: each agent is at a node, with its
memory.  Several agents may share a node. -/
abbrev Config (n k : ℕ) := Fin k → (Node n × AgentState)

variable {k : ℕ} {c₀ : Config n k}

/-- The agents at the node `x`. -/
def agentsAt (c : Config n k) (x : Node n) : Finset (Fin k) :=
  Finset.univ.filter fun i => (c i).1 = x

/-- Is there a **terminated** agent at the node `x`?  This is the presence bit of the model
`M_vis`: an active agent can tell a terminated agent from an empty node. -/
def hasTerm (c : Config n k) (x : Node n) : Prop :=
  ∃ i ∈ agentsAt c x, (c i).2.status = .terminated

instance (c : Config n k) (x : Node n) : Decidable (hasTerm c x) := by
  unfold hasTerm
  infer_instance

/-- The outcome of the Local Leader Election: in the round `t`, the agent elected at the node
`x` (if any).  The report abstracts the randomized election of Molla–Moses by an arbitrary
choice function, so that the theorem holds for every outcome of it. -/
def Election (n k : ℕ) := ℕ → Node n → Option (Fin k)

variable {el : Election n k}

/-- The agent that terminates at the node `x` in the round `t`, if any.  Following step 1 of
**Straight-Settle**, no agent terminates at a node that holds a terminated agent; following
step 2, the election names one active agent of the node, and that agent terminates there. -/
def leaderAt (el : Election n k) (t : ℕ) (c : Config n k) (x : Node n) : Option (Fin k) :=
  if hasTerm c x then none
  else if ∃ j, el t x = some j ∧ (c j).1 = x ∧ (c j).2.status = .active then el t x
  else none

/-- The port through which an agent leaves its node: port `0` if it has not moved yet, and the
other port otherwise ("keep going straight"). -/
def exitPort (e : Option (Fin 2)) : Fin 2 := match e with | none => 0 | some p => otherPort p

/-- The offset of the move an agent makes from the node `x`, given its memory. -/
def moveOff (lab : Lab n) (x : Node n) (e : Option (Fin 2)) : Node n :=
  match e with
  | none => dir lab x
  | some p => -off lab x p

/-- The port of the node `nbr lab x p` through which `x` is reached: the entry port of an agent
that arrives at `nbr lab x p` from `x`. -/
def revPort (lab : Lab n) (x : Node n) (p : Fin 2) : Fin 2 :=
  if p = cwPort lab x then ccwPort lab (nbr lab x p) else cwPort lab (nbr lab x p)

/-- One round of **Straight-Settle**.  A terminated agent never moves.  An active agent at a node
that holds a terminated agent does not run the election and does not terminate (step 1 of the
algorithm): it only moves on (step 3).  At every other node the election names exactly one of
the active agents there, and that agent terminates at the node (step 2).  Every other active
agent leaves through port `0` if it has not moved yet, and through the port it did **not** enter
by otherwise, recording the port it entered its new node by (step 3). -/
def stepCfg (lab : Lab n) (el : Election n k) (t : ℕ) (c : Config n k) : Config n k := fun i =>
  if (c i).2.status = .terminated then c i
  else if leaderAt el t c (c i).1 = some i then
    ((c i).1, ⟨.terminated, (c i).2.entry⟩)
  else
    (nbr lab (c i).1 (exitPort (c i).2.entry),
     ⟨.active, some (revPort lab (c i).1 (exitPort (c i).2.entry))⟩)

/-- The run of **Straight-Settle** from the configuration `c₀`.  The configuration at the time
`t` is the one after `t` rounds; round `t` leads from `t` to `t + 1`. -/
def run (lab : Lab n) (el : Election n k) (c₀ : Config n k) : ℕ → Config n k
  | 0 => c₀
  | t + 1 => stepCfg lab el t (run lab el c₀ t)

/-- **Well-formedness of the election.** In every round, at every node that holds an active agent
but no terminated agent, the election names an active agent of that node.  This is the guarantee
of step 2 of **Straight-Settle**: the Local Leader Election always ends with exactly one leader
among the active agents of the node. -/
def ElectionOK (lab : Lab n) (el : Election n k) (c₀ : Config n k) : Prop :=
  ∀ t x, (∃ i, (run lab el c₀ t i).1 = x ∧ (run lab el c₀ t i).2.status = .active) →
    (¬ hasTerm (run lab el c₀ t) x) →
    ∃ i, (run lab el c₀ t i).1 = x ∧ (run lab el c₀ t i).2.status = .active ∧ el t x = some i

/-- Every agent of the configuration `c` has terminated. -/
def AllTerminated (c : Config n k) : Prop := ∀ i, (c i).2.status = .terminated

/-- The configuration `c` is **dispersed**: at most one agent per node. -/
def Dispersed (c : Config n k) : Prop := ∀ i j, i ≠ j → (c i).1 ≠ (c j).1

/-- **Safety.** At most one agent is terminated at each node. -/
def Safe (c : Config n k) : Prop :=
  ∀ x i j, (c i).1 = x → (c j).1 = x → (c i).2.status = .terminated → (c j).2.status = .terminated →
    i = j

/-! ### The round, and the properties of the step function -/

lemma leaderAt_some (el : Election n k) (t : ℕ) (c : Config n k) (x : Node n) (i : Fin k)
    (h : leaderAt el t c x = some i) :
    (c i).1 = x ∧ (c i).2.status = .active ∧ ¬ hasTerm c x := by
  have hn : ¬ hasTerm c x := by
    intro hh
    have h2 : leaderAt el t c x = none := by simp [leaderAt, hh]
    rw [h2] at h
    simp at h
  rw [leaderAt, ite_eq_right hn] at h
  by_cases hex : ∃ j, el t x = some j ∧ (c j).1 = x ∧ (c j).2.status = .active
  · rw [ite_eq_left hex] at h
    obtain ⟨j, hj, hpos, hact⟩ := hex
    have hji : j = i := by
      rw [hj] at h
      exact Option.some.inj h
    subst hji
    exact ⟨hpos, hact, hn⟩
  · rw [ite_eq_right hex] at h
    simp at h

lemma stepCfg_terminated (lab : Lab n) (el : Election n k) (t : ℕ) (c : Config n k) (i : Fin k)
    (h : (c i).2.status = .terminated) : stepCfg lab el t c i = c i := by
  simp [stepCfg, h]

lemma stepCfg_leader (lab : Lab n) (el : Election n k) (t : ℕ) (c : Config n k) (i : Fin k)
    (ha : (c i).2.status = .active) (hl : leaderAt el t c (c i).1 = some i) :
    (stepCfg lab el t c i).1 = (c i).1 ∧ (stepCfg lab el t c i).2.status = .terminated := by
  simp [stepCfg, ha, hl]

lemma stepCfg_move (lab : Lab n) (el : Election n k) (t : ℕ) (c : Config n k) (i : Fin k)
    (ha : (c i).2.status = .active) (hl : leaderAt el t c (c i).1 ≠ some i) :
    (stepCfg lab el t c i).1 = nbr lab (c i).1 (exitPort (c i).2.entry) ∧
    (stepCfg lab el t c i).2.status = .active ∧
    (stepCfg lab el t c i).2.entry = some (revPort lab (c i).1 (exitPort (c i).2.entry)) := by
  simp [stepCfg, ha, hl]

lemma revPort_spec (lab : Lab n) (x : Node n) (p : Fin 2) :
    nbr lab (nbr lab x p) (revPort lab x p) = x := by
  by_cases hc : p = cwPort lab x
  · subst hc
    rw [revPort, ite_eq_left rfl, nbr_cwPort, nbr_ccwPort]
    ring
  · have hcc : p = ccwPort lab x := (eq_cw_or_ccw lab x p).resolve_left hc
    subst hcc
    rw [revPort, ite_eq_right (fun h => cwPort_ne lab x h.symm), nbr_ccwPort, nbr_cwPort]
    ring

lemma off_otherPort (lab : Lab n) (x : Node n) (p : Fin 2) :
    off lab x (otherPort p) = -off lab x p := by
  cases hb : lab x <;> fin_cases p <;> simp [off, cwPort, otherPort, hb]

lemma moveOff_some (lab : Lab n) (x : Node n) (p : Fin 2) : moveOff lab x (some p) = -off lab x p := rfl

lemma moveOff_none (lab : Lab n) (x : Node n) : moveOff lab x none = dir lab x := rfl

lemma nbr_exitPort (lab : Lab n) (x : Node n) (e : Option (Fin 2)) :
    nbr lab x (exitPort e) = x + moveOff lab x e := by
  cases e with
  | none => rw [exitPort, nbr_zero, moveOff_none]
  | some p => rw [exitPort, nbr, off_otherPort, moveOff_some]

/-- If an agent entered `x` through the port `p` and came from the node `x - s`, then its next
move is the offset `s`: it keeps the same direction around the ring. -/
lemma moveOff_of_entry (lab : Lab n) (x : Node n) (p : Fin 2) (s : Node n)
    (h : nbr lab x p = x - s) : moveOff lab x (some p) = s := by
  have h1 : off lab x p = -s := by
    have h2 := h
    rw [nbr, sub_eq_add_neg] at h2
    exact add_left_cancel (a := (x : Node n)) h2
  rw [moveOff_some, h1]
  ring

/-! ## The agents of the run -/

/-- **A terminated agent never moves again.** -/
lemma terminated_stays (lab : Lab n) (el : Election n k) (c₀ : Config n k) (t : ℕ) (i : Fin k)
    (h : (run lab el c₀ t i).2.status = .terminated) :
    ∀ t' ≥ t, (run lab el c₀ t' i).2.status = .terminated ∧
      (run lab el c₀ t' i).1 = (run lab el c₀ t i).1 := by
  intro t' ht'
  induction t', ht' using Nat.le_induction with
  | base => exact ⟨h, rfl⟩
  | succ t' ht' ih =>
    have hstep : (run lab el c₀ (t' + 1) i) = stepCfg lab el t' (run lab el c₀ t') i := rfl
    rw [hstep, stepCfg_terminated _ _ _ _ _ ih.1]
    exact ⟨ih.1, ih.2⟩

/-- An agent that is active at the time `t + 1` was active at the time `t`. -/
lemma active_succ (lab : Lab n) (el : Election n k) (c₀ : Config n k) (t : ℕ) (i : Fin k)
    (h : (run lab el c₀ (t + 1) i).2.status = .active) :
    (run lab el c₀ t i).2.status = .active := by
  by_cases hter : (run lab el c₀ t i).2.status = .terminated
  · rw [show run lab el c₀ (t + 1) i = stepCfg lab el t (run lab el c₀ t) i from rfl,
      stepCfg_terminated _ _ _ _ _ hter] at h
    have hcontra : Status.terminated = Status.active := hter.symm.trans h
    simp at hcontra
  · cases h : (run lab el c₀ t i).2.status <;> simp_all

/-- An agent that is active at the time `t` was active at every earlier time. -/
lemma active_mono (lab : Lab n) (el : Election n k) (c₀ : Config n k) (t : ℕ) (i : Fin k)
    (h : (run lab el c₀ t i).2.status = .active) :
    ∀ t' ≤ t, (run lab el c₀ t' i).2.status = .active := by
  induction t with
  | zero =>
    intro t' ht'
    have : t' = 0 := by omega
    subst this
    exact h
  | succ t ih =>
    intro t' ht'
    by_cases heq : t' = t + 1
    · subst heq
      exact h
    · have hlt : t' ≤ t := by omega
      exact ih (active_succ lab el c₀ t i h) t' hlt

/-! ## Safety -/

/-- **Safety.** At every time, at most one agent is terminated at each node: an agent terminates
only at a node that holds no terminated agent, the election names one leader per node and round,
and terminated agents never move. -/
lemma run_safe (hc0 : ∀ i, (c₀ i).2 = ⟨.active, none⟩) :
    ∀ t, Safe (run lab el c₀ t) := by
  intro t
  induction t with
  | zero =>
    intro x i j hi hj ht hu
    simp [run, hc0 i] at ht
  | succ t ih =>
    intro x i j hi hj ht hu
    have hstepi : (run lab el c₀ (t + 1) i) = stepCfg lab el t (run lab el c₀ t) i := rfl
    have hstepj : (run lab el c₀ (t + 1) j) = stepCfg lab el t (run lab el c₀ t) j := rfl
    by_cases hit : (run lab el c₀ t i).2.status = .terminated
    · -- the agent `i` was already terminated at the node `x`
      have hii : (stepCfg lab el t (run lab el c₀ t) i) = run lab el c₀ t i :=
        stepCfg_terminated _ _ _ _ _ hit
      have hi' : (run lab el c₀ t i).1 = x := by
        rw [hstepi, hii] at hi
        exact hi
      by_cases hjt : (run lab el c₀ t j).2.status = .terminated
      · have hjj : (stepCfg lab el t (run lab el c₀ t) j) = run lab el c₀ t j :=
          stepCfg_terminated _ _ _ _ _ hjt
        have hj' : (run lab el c₀ t j).1 = x := by
          rw [hstepj, hjj] at hj
          exact hj
        exact ih x i j hi' hj' hit hjt
      · -- the agent `j` was active and is the leader at its node; but `i` is terminated there
        have haj : (run lab el c₀ t j).2.status = .active := by
          cases h : (run lab el c₀ t j).2.status <;> simp_all
        have hlead : leaderAt el t (run lab el c₀ t) (run lab el c₀ t j).1 = some j := by
          by_contra hnl
          have hmv := stepCfg_move lab el t _ j haj hnl
          rw [hstepj, hmv.2.1] at hu
          simp at hu
        have hlead2 := stepCfg_leader lab el t _ j haj hlead
        have hxj : (run lab el c₀ t j).1 = x := by
          rw [hstepj, hlead2.1] at hj
          exact hj
        obtain ⟨_, _, hnterm⟩ :=
          leaderAt_some el t (run lab el c₀ t) (run lab el c₀ t j).1 j hlead
        have htermj : hasTerm (run lab el c₀ t) (run lab el c₀ t j).1 :=
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi'.trans hxj.symm⟩, hit⟩
        exact (hnterm htermj).elim
    · -- the agent `i` was active and is the leader at its node
      have hai : (run lab el c₀ t i).2.status = .active := by
        cases h : (run lab el c₀ t i).2.status <;> simp_all
      have hlead : leaderAt el t (run lab el c₀ t) (run lab el c₀ t i).1 = some i := by
        by_contra hnl
        have hmv := stepCfg_move lab el t _ i hai hnl
        rw [hstepi, hmv.2.1] at ht
        simp at ht
      have hlead2 := stepCfg_leader lab el t _ i hai hlead
      have hxi : (run lab el c₀ t i).1 = x := by
        rw [hstepi, hlead2.1] at hi
        exact hi
      by_cases hjt : (run lab el c₀ t j).2.status = .terminated
      · -- the agent `j` was already terminated at the node `x`
        have hjj : (stepCfg lab el t (run lab el c₀ t) j) = run lab el c₀ t j :=
          stepCfg_terminated _ _ _ _ _ hjt
        have hj' : (run lab el c₀ t j).1 = x := by
          rw [hstepj, hjj] at hj
          exact hj
        obtain ⟨_, _, hnterm⟩ :=
          leaderAt_some el t (run lab el c₀ t) (run lab el c₀ t i).1 i hlead
        have htermi : hasTerm (run lab el c₀ t) (run lab el c₀ t i).1 :=
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj'.trans hxi.symm⟩, hjt⟩
        exact (hnterm htermi).elim
      · -- both agents were active: both are leaders at the node `x`
        have haj : (run lab el c₀ t j).2.status = .active := by
          cases h : (run lab el c₀ t j).2.status <;> simp_all
        have hleadj : leaderAt el t (run lab el c₀ t) (run lab el c₀ t j).1 = some j := by
          by_contra hnl
          have hmv := stepCfg_move lab el t _ j haj hnl
          rw [hstepj, hmv.2.1] at hu
          simp at hu
        have hleadj2 := stepCfg_leader lab el t _ j haj hleadj
        have hxj : (run lab el c₀ t j).1 = x := by
          rw [hstepj, hleadj2.1] at hj
          exact hj
        have hij : i = j := by
          rw [hxi] at hlead
          rw [hxj] at hleadj
          exact Option.some.inj (hlead.symm.trans hleadj)
        exact hij

/-! ## The straight line -/

/-- **The straight line.** If the agent `i` is active at the time `t`, then it is at the node
`(c₀ i).1 + t * s`, where `s = dir lab (c₀ i).1` is the offset of its first move, and it has
entered its node through the port that leads to the node it came from.  So an active agent keeps
the same direction around the ring. -/
lemma run_straight (hc0 : ∀ i, (c₀ i).2 = ⟨.active, none⟩) :
    ∀ t i, (run lab el c₀ t i).2.status = .active →
      (run lab el c₀ t i).1 = (c₀ i).1 + (t : Node n) * dir lab (c₀ i).1 ∧
      (t = 0 → (run lab el c₀ t i).2.entry = none) ∧
      (t > 0 → ∃ p, (run lab el c₀ t i).2.entry = some p ∧
        nbr lab (run lab el c₀ t i).1 p = (run lab el c₀ t i).1 - dir lab (c₀ i).1) := by
  intro t
  induction t with
  | zero =>
    intro i hi
    have h0 := hc0 i
    constructor
    · simp [run]
    constructor
    · intro ht
      simp [run, h0]
    · intro ht
      omega
  | succ t ih =>
    intro i hi
    have hat : (run lab el c₀ t i).2.status = .active := active_succ lab el c₀ t i hi
    obtain ⟨hpos, hnone, hentry⟩ := ih i hat
    have hnl : leaderAt el t (run lab el c₀ t) (run lab el c₀ t i).1 ≠ some i := by
      intro h
      have h2 := stepCfg_leader lab el t _ i hat h
      rw [show run lab el c₀ (t + 1) i = stepCfg lab el t (run lab el c₀ t) i from rfl, h2.2] at hi
      simp at hi
    obtain ⟨hnew, hstat, hnewentry⟩ := stepCfg_move lab el t _ i hat hnl
    -- the offset of the move of the agent
    have hoff : moveOff lab (run lab el c₀ t i).1 (run lab el c₀ t i).2.entry = dir lab (c₀ i).1 := by
      by_cases he : (run lab el c₀ t i).2.entry = none
      · -- the agent has not moved yet: it is in round `0`, and its first move is through port `0`
        have ht0 : t = 0 := by
          by_contra hne
          have hpos' : t > 0 := by omega
          obtain ⟨p, hp, _⟩ := hentry hpos'
          rw [he] at hp
          simp at hp
        have hx : (run lab el c₀ t i).1 = (c₀ i).1 := by simp [run, ht0]
        have hent : (run lab el c₀ t i).2.entry = none := by simp [run, ht0, hc0 i]
        rw [hx, hent, moveOff_none]
      · -- the agent has moved: it entered its node from `pos - s`
        have ht0 : t ≠ 0 := by
          intro hz
          rw [hz] at he
          simp [run, hc0 i] at he
        have hpos' : t > 0 := by omega
        obtain ⟨p, hp, hnp⟩ := hentry hpos'
        rw [hp]
        exact moveOff_of_entry lab (run lab el c₀ t i).1 p (dir lab (c₀ i).1) hnp
    refine ⟨?_, ?_, ?_⟩
    · -- the position
      have hstepi : (run lab el c₀ (t + 1) i) = stepCfg lab el t (run lab el c₀ t) i := rfl
      have hnp : (run lab el c₀ (t + 1) i).1 = (run lab el c₀ t i).1 + dir lab (c₀ i).1 := by
        rw [hstepi, hnew, nbr_exitPort, hoff]
      calc (run lab el c₀ (t + 1) i).1 = (run lab el c₀ t i).1 + dir lab (c₀ i).1 := hnp
        _ = ((c₀ i).1 + (t : Node n) * dir lab (c₀ i).1) + dir lab (c₀ i).1 :=
          congrArg (fun z => z + dir lab (c₀ i).1) hpos
        _ = (c₀ i).1 + (((t + 1 : ℕ) : Node n)) * dir lab (c₀ i).1 := by
          rw [Nat.cast_add, Nat.cast_one]
          ring
    · intro ht
      omega
    · intro ht
      refine ⟨revPort lab (run lab el c₀ t i).1 (exitPort (run lab el c₀ t i).2.entry), hnewentry, ?_⟩
      have hstepi : (run lab el c₀ (t + 1) i) = stepCfg lab el t (run lab el c₀ t) i := rfl
      rw [hstepi, hnew, revPort_spec, nbr_exitPort, hoff]
      rw [sub_eq_add_neg]
      ring

/-! ## Liveness -/

/-- **Liveness, one round.** If the agent `i` is active at the time `r + 1`, then at the end of
the round `r` the node `v = (run r i).1` holds a terminated agent other than `i`: either it
already held one (step 1 of the algorithm), or the election elected another agent, which
terminated there in the round `r` (step 2). -/
lemma round_terminates (hwf : ElectionOK lab el c₀) (i : Fin k) (r : ℕ)
    (hact : (run lab el c₀ (r + 1) i).2.status = .active) :
    ∃ j, j ≠ i ∧ (run lab el c₀ (r + 1) j).2.status = .terminated ∧
      (run lab el c₀ (r + 1) j).1 = (run lab el c₀ r i).1 := by
  have hat : (run lab el c₀ r i).2.status = .active := active_succ lab el c₀ r i hact
  by_cases hnterm : hasTerm (run lab el c₀ r) (run lab el c₀ r i).1
  · -- the node already holds a terminated agent
    obtain ⟨j, hjmem, hterm⟩ := hnterm
    have hjpos : (run lab el c₀ r j).1 = (run lab el c₀ r i).1 :=
      (Finset.mem_filter.mp hjmem).2
    have hji : j ≠ i := by
      intro hji
      subst hji
      rw [hat] at hterm
      simp at hterm
    have hst : (run lab el c₀ (r + 1) j).2.status = .terminated := by
      rw [show run lab el c₀ (r + 1) j = stepCfg lab el r (run lab el c₀ r) j from rfl,
          stepCfg_terminated _ _ _ _ _ hterm]
      exact hterm
    have hpos : (run lab el c₀ (r + 1) j).1 = (run lab el c₀ r i).1 := by
      rw [show run lab el c₀ (r + 1) j = stepCfg lab el r (run lab el c₀ r) j from rfl,
          stepCfg_terminated _ _ _ _ _ hterm]
      exact hjpos
    exact ⟨j, hji, hst, hpos⟩
  · -- the election runs at that node and elects another agent
    obtain ⟨j, hjpos, hjact, hjel⟩ :=
      hwf r (run lab el c₀ r i).1 ⟨i, rfl, hat⟩ hnterm
    have hlead : leaderAt el r (run lab el c₀ r) (run lab el c₀ r i).1 = some j := by
      simp [leaderAt, hnterm, hjel, hjpos, hjact]
    have hleadj : leaderAt el r (run lab el c₀ r) (run lab el c₀ r j).1 = some j := by
      rw [hjpos]
      exact hlead
    have hlead2 := stepCfg_leader lab el r _ j hjact hleadj
    have hst : (run lab el c₀ (r + 1) j).2.status = .terminated := by
      rw [show run lab el c₀ (r + 1) j = stepCfg lab el r (run lab el c₀ r) j from rfl,
          hlead2.2]
    have hpos : (run lab el c₀ (r + 1) j).1 = (run lab el c₀ r i).1 := by
      rw [show run lab el c₀ (r + 1) j = stepCfg lab el r (run lab el c₀ r) j from rfl,
          hlead2.1]
      exact hjpos
    have hji : j ≠ i := by
      intro hji
      subst hji
      rw [hst] at hact
      simp at hact
    exact ⟨j, hji, hst, hpos⟩

/-- Two different natural numbers below `n` are different modulo `n`. -/
lemma zmod_ne_of_lt {n r r' : ℕ} (hr : r < n) (hr' : r' < n) (hne : r ≠ r')
    (h : ((r : ℕ) : ZMod n) = ((r' : ℕ) : ZMod n)) : False := by
  have hmod : r ≡ r' [MOD n] := (ZMod.natCast_eq_natCast_iff r r' n).mp h
  exact hne (Nat.ModEq.eq_of_lt_of_lt hmod hr hr')

/-- **Liveness and time.** Every agent has terminated by the end of round `k - 1`.

Suppose the agent `i` were still active after round `k - 1`.  It has then visited the `k`
distinct nodes `v₀, …, v_{k-1}` (the straight line), and at each of them a terminated agent
other than `i` is sitting (the round lemma): that would need `k + 1` agents. -/
lemma straight_terminates (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hc0 : ∀ i, (c₀ i).2 = ⟨.active, none⟩) (hwf : ElectionOK lab el c₀) :
    AllTerminated (run lab el c₀ k) := by
  intro i
  by_contra hnot
  have hact : (run lab el c₀ k i).2.status = .active := by
    cases h : (run lab el c₀ k i).2.status <;> simp_all
  -- the `k` nodes visited by the agent `i` are distinct
  have hdistinct : ∀ r r' : Fin k, r ≠ r' → (run lab el c₀ r i).1 ≠ (run lab el c₀ r' i).1 := by
    intro r r' hne hr_eq
    have h1 := (run_straight hc0 r i (active_mono lab el c₀ k i hact r.val r.isLt.le)).1
    have h2 := (run_straight hc0 r' i (active_mono lab el c₀ k i hact r'.val r'.isLt.le)).1
    have h3 : (c₀ i).1 + (r.val : Node n) * dir lab (c₀ i).1
        = (c₀ i).1 + (r'.val : Node n) * dir lab (c₀ i).1 := by
      rw [← h1, ← h2]
      exact hr_eq
    have heq : (r.val : Node n) * dir lab (c₀ i).1 = (r'.val : Node n) * dir lab (c₀ i).1 :=
      add_left_cancel (a := (c₀ i).1) h3
    have hs : dir lab (c₀ i).1 = 1 ∨ dir lab (c₀ i).1 = -1 := dir_cases lab (c₀ i).1
    rcases hs with hs | hs
    · have hz : (r.val : Node n) = (r'.val : Node n) := by
        have h4 := heq
        rw [hs, mul_one, mul_one] at h4
        exact h4
      exact (zmod_ne_of_lt (n := n) (lt_of_lt_of_le r.isLt hkn) (lt_of_lt_of_le r'.isLt hkn)
        (fun h => hne (Fin.ext h)) hz).elim
    · have hz : (r.val : Node n) = (r'.val : Node n) := by
        have h4 := heq
        rw [hs, mul_neg, mul_neg, mul_one, mul_one] at h4
        exact neg_injective h4
      exact (zmod_ne_of_lt (n := n) (lt_of_lt_of_le r.isLt hkn) (lt_of_lt_of_le r'.isLt hkn)
        (fun h => hne (Fin.ext h)) hz).elim
  -- at each of those nodes, a terminated agent other than `i` is sitting at the end
  have hex : ∀ r : Fin k, ∃ j : Fin k, j ≠ i ∧
      (run lab el c₀ k j).2.status = .terminated ∧
      (run lab el c₀ k j).1 = (run lab el c₀ r i).1 := by
    intro r
    obtain ⟨j, hj, hterm, hpos⟩ :=
      round_terminates hwf i r.val (active_mono lab el c₀ k i hact (r.val + 1) (by omega))
    obtain ⟨hst, hstay⟩ := terminated_stays lab el c₀ (r.val + 1) j hterm k (by omega)
    exact ⟨j, hj, hst, by rw [hstay]; exact hpos⟩
  let z : Fin k → Fin k := fun r => Classical.choose (hex r)
  have hz : ∀ r, z r ≠ i ∧ (run lab el c₀ k (z r)).2.status = .terminated ∧
      (run lab el c₀ k (z r)).1 = (run lab el c₀ r i).1 :=
    fun r => Classical.choose_spec (hex r)
  have hzinj : Function.Injective z := by
    intro r r' heq
    have h1 := (hz r).2.2
    have h2 := (hz r').2.2
    have h3 : (run lab el c₀ r i).1 = (run lab el c₀ r' i).1 := by
      rw [← h1, ← h2, heq]
    by_contra hne
    exact hdistinct r r' hne h3
  -- counting: the `k` terminated agents are distinct, and `i` is not one of them
  let T : Finset (Fin k) := Finset.univ.filter fun j => (run lab el c₀ k j).2.status = .terminated
  have hzT : ∀ r, z r ∈ T := fun r => by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hz r).2.1
  have hiT : i ∉ T := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    exact absurd (h.symm.trans hact) (by simp)
  have hcard : k ≤ T.card := by
    have himg : (Finset.image z (Finset.univ : Finset (Fin k))) ⊆ T := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      exact hzT r
    calc k = (Finset.univ : Finset (Fin k)).card := by simp
      _ = (Finset.image z (Finset.univ : Finset (Fin k))).card :=
        (Finset.card_image_of_injective (Finset.univ : Finset (Fin k)) hzinj).symm
      _ ≤ T.card := Finset.card_le_card himg
  have hlt : T.card < k := by
    have hsub : T ⊆ (Finset.univ : Finset (Fin k)) := Finset.filter_subset _ _
    have hnot : ¬ ((Finset.univ : Finset (Fin k)) ⊆ T) := by
      intro h
      exact hiT (h (Finset.mem_univ i))
    have hproper : T ⊂ (Finset.univ : Finset (Fin k)) := ⟨hsub, hnot⟩
    have hlt' := Finset.card_lt_card hproper
    simpa using hlt'
  omega

/-! ## Theorem 2 -/

/-- **Theorem 2 (Straight-Settle).** In the model `M_vis`, on any ring of `n ≥ 3` nodes with any
port labelling, for any `1 ≤ k ≤ n` agents, any initial configuration and any well-formed
sequence of Local Leader Elections, every agent has terminated by the end of round `k - 1`
(rounds numbered from 0) — that is, in the configuration `run lab el c₀ k`, which is the one
reached after `k` rounds — and the final configuration is dispersed: the final positions of the
agents are pairwise distinct. -/
theorem straightSettle (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hc0 : ∀ i, (c₀ i).2 = ⟨.active, none⟩) (hwf : ElectionOK lab el c₀) :
    AllTerminated (run lab el c₀ k) ∧ Dispersed (run lab el c₀ k) := by
  constructor
  · exact straight_terminates hn hk hkn hc0 hwf
  · -- the final configuration is dispersed, by safety
    intro i j hne hpos
    have hsafe := run_safe hc0 k (run lab el c₀ k i).1 i j rfl hpos.symm
      (straight_terminates hn hk hkn hc0 hwf i) (straight_terminates hn hk hkn hc0 hwf j)
    exact hne (hsafe)

end MobilityMatters.Theorems.DispersionRingVisible
