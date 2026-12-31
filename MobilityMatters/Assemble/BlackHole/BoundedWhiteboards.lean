module

public import MobilityMatters.Assemble.BlackHole

@[expose] public section

/-!
# Bounded whiteboards for black-hole search

A cap of `B` bits at a node allows its natural-number board to hold a value below `2 ^ B`.
The cap applies to initial and later configurations. For asynchronous runs we quantify over
all schedules, including unfair ones. In token variants this predicate bounds the stored
node count after the marking transformation. The bounds here concern node storage.

| Source | Lean name | Status |
|---|---|---|
| Dobrev2007Ring §2.1, p. 69, finite board reading | `BoardFits`, `WhiteboardBits`, `BoundedSolvesAt` | DEFINED |
| Hub audit #169, finding E2 | `counter_separates`, `counter_ring_separates`, `boundedSolves_imp`, `boundedSolves_iff` | PROVED |
| Dobrev2007Ring Lemma 1, p. 71 (R2), Theorem 1, p. 72 (R3) | `needs_boundedModel`, `needsOmegaTime_boundedModel` | PROVED by transfer |
| Dobrev2006Searching §2.2.2, p. 6 (M2, S2) | `needs_boundedModel` | PROVED by transfer |
| Dobrev2007Ring Theorem 2, p. 76 (R1 with the board cap) | `RingDivideBoardBits` | CONDITIONAL survey credit, pending generated wiring |
| Dobrev2006Searching §2.1, p. 4 (M1, S1 board size) | — | WITHHELD: whiteboard size not measured |
| Dobrev2007Ring §2.1, p. 69 (agent storage) | — | NOT FORMALISED: no quantitative source bound |

The transfer model strengthens the solver predicate and uses the assembled move measure.
Generated models still use the assembler's existing `bits` field.
-/

namespace MobilityMatters.Assemble.BlackHole.BoundedWhiteboards

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleSyncModel (srun)
open MobilityMatters.Papers.BlackHoleEmerging (erun)

variable {V S : Type*} {D k : ℕ}

/-- Each node's natural-number board fits in `B` bits. -/
def BoardFits (B : ℕ) (c : Config V S ℕ D k) : Prop :=
  ∀ v, c.board v < 2 ^ B

/-- Every instant of every asynchronous run fits the cap. -/
def WhiteboardBits (N : Net V D) (b h : V) (P : Protocol S ℕ D) (k B : ℕ) : Prop :=
  ∀ (σ : ℕ → Fin k × Bool) t, BoardFits B (run N b h P σ t)

/-- The board cap in each execution semantics used by the assembler. -/
def BoardBoundWith : (tm : Timing) → Appearance → {U : Type} → [DecidableEq U] →
    {d : ℕ} → PortGraph U d → U → ProtoT tm d → ℕ → ℕ → Prop
  | .async, _, _, _, _, G, h, P, k, B =>
    ∀ b, b ≠ h → WhiteboardBits (net G) b h P k B
  | .sync, .initial, _, _, _, G, h, P, k, B =>
    ∀ b, b ≠ h → ∀ t v, (srun (k := k) (net G) b h P t).board v < 2 ^ B
  | .sync, .eventual, _, _, _, G, h, P, k, B =>
    ∀ b t₀, (b = h → 1 ≤ t₀) → ∀ t v, (erun (k := k) (net G) b t₀ h P t).board v < 2 ^ B

/-- The cap for the actual protocol, after the variant's marking transformation. -/
def BoardBoundAt (axes : BlackHoleAxes) (alg : Algo axes) (w : World axes.topology)
    (B : ℕ) : Prop :=
  BoardBoundWith axes.timing axes.appearance (graph axes.topology w) (home axes.topology w)
    (proto axes alg w) (team axes alg) B

/-- The assembled goal is met and every node stays within the size-dependent cap. -/
def BoundedSolvesAt (axes : BlackHoleAxes) (cap : ℕ → ℕ)
    (alg : Algo axes) (w : World axes.topology) : Prop :=
  SolvesAt axes alg w ∧ BoardBoundAt axes alg w (cap (size axes.topology w))

/-- Forgetting the board cap: if the capped solver predicate holds, then the assembled goal `SolvesAt` holds (the first conjunct). -/
theorem boundedSolves_imp {axes : BlackHoleAxes} {cap : ℕ → ℕ}
    {alg : Algo axes} {w : World axes.topology} :
    BoundedSolvesAt axes cap alg w → SolvesAt axes alg w :=
  And.left

/-- On the subcase satisfying the cap, the two solver predicates agree. -/
theorem boundedSolves_iff {axes : BlackHoleAxes} {cap : ℕ → ℕ}
    {alg : Algo axes} {w : World axes.topology}
    (hcap : BoardBoundAt axes alg w (cap (size axes.topology w))) :
    BoundedSolvesAt axes cap alg w ↔ SolvesAt axes alg w :=
  ⟨boundedSolves_imp, fun h => ⟨h, hcap⟩⟩

/-- The assembled model with a size-dependent board cap in its solver predicate. -/
noncomputable def boundedModel (axes : BlackHoleAxes) (cap : ℕ → ℕ) : Model :=
  { assemble axes blackHoleGoal with
    goal := BoundedSolvesAt axes cap
    Solves := BoundedSolvesAt axes cap }

/-- A `Needs` lower bound (measure `μ`, bound `b`) for the assembled black-hole model transfers to the capped model `boundedModel axes cap`, because a capped solver is in particular a solver (`boundedSolves_imp`). -/
theorem needs_boundedModel {axes : BlackHoleAxes} (cap : ℕ → ℕ)
    {μ : Algo axes → World axes.topology → ℕ} {b : ℕ}
    (lower : Needs (assemble axes blackHoleGoal) μ b) :
    Needs (boundedModel axes cap) μ b := by
  intro alg w hadm hμ hsolve
  exact lower alg w hadm hμ (boundedSolves_imp hsolve)

/-- A `NeedsOmegaTime` lower bound for the assembled black-hole model transfers to the capped model `boundedModel axes cap`: every capped solver on admissible worlds is a solver, so the original bound applies. -/
theorem needsOmegaTime_boundedModel {axes : BlackHoleAxes} (cap : ℕ → ℕ)
    {f : World axes.topology → ℕ}
    (lower : NeedsOmegaTime (assemble axes blackHoleGoal) f) :
    NeedsOmegaTime (boundedModel axes cap) f := by
  intro alg hsolve
  exact lower alg (fun w hadm => boundedSolves_imp (hsolve w hadm))

/-- A single agent can keep incrementing the board at home. -/
def counterP (D : ℕ) : Protocol ℕ ℕ D where
  init _ := 0
  board0 := 0
  act s v := (s, v.board + 1, .wait)

/-- The schedule activating the single agent at every instant. -/
def counterSchedule (_ : ℕ) : Fin 1 × Bool := (0, true)

/-- The schedule `counterSchedule` is fair: for every agent `i` and instant `t`, some instant `t'` at or after `t` activates `i` (here `i` is the unique agent, activated at every instant). -/
private theorem counterSchedule_fair : Fair counterSchedule := by
  intro i t
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact ⟨t, le_rfl, rfl⟩

/-- Trace of the counter protocol under `counterSchedule` on any network: after `t` instants the agent is still at the home node `h` with status `.here`, and the board of `h` holds exactly `t`. -/
private theorem counter_trace (N : Net V D) (b h : V) (t : ℕ) :
    let c := run N b h (counterP D) counterSchedule t
    c.pos 0 = h ∧ c.status 0 = .here ∧ c.board h = t := by
  classical
  induction t with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨hpos, hstatus, hboard⟩ := ih
    simp only [run, counterSchedule, step_here _ _ _ _ _ hstatus]
    let c := run N b h (counterP D) counterSchedule t
    change c.pos 0 = h ∧ Function.update c.status 0 .here 0 = .here ∧
      Function.update c.board (c.pos 0) (c.board (c.pos 0) + 1) h = t + 1
    change c.pos 0 = h at hpos
    change c.board h = t at hboard
    simp [hpos, hboard]

/-- One fair execution crosses every finite cap, on any network. -/
theorem counter_separates (N : Net V D) (b h : V) :
    ∃ σ : ℕ → Fin 1 × Bool, Fair σ ∧
      ∀ B, ∃ t, ¬ BoardFits B (run N b h (counterP D) σ t) := by
  refine ⟨counterSchedule, counterSchedule_fair, fun B => ⟨2 ^ B, ?_⟩⟩
  intro hfit
  have hhome := hfit h
  rw [(counter_trace N b h (2 ^ B)).2.2] at hhome
  exact (Nat.lt_irrefl _) hhome

/-- The counter is an algorithm of the unbounded async-ring type and violates every cap
on the three-node ring with a safe home base. -/
theorem counter_ring_separates :
    ∃ alg : KnownAlgo .async, alg.k = 1 ∧
      ∀ B, ¬ WhiteboardBits
        (net (Papers.BlackHoleRingTwoAgents.ringL 3 le_rfl (fun _ => 0)))
        (1 : ZMod 3) 0 (alg.P 3 2) alg.k B := by
  refine ⟨⟨fun _ D => counterP D, 1, 0⟩, rfl, ?_⟩
  intro B hfit
  obtain ⟨σ, _, hσ⟩ := counter_separates
    (net (Papers.BlackHoleRingTwoAgents.ringL 3 le_rfl (fun _ => 0))) 1 0
  obtain ⟨t, ht⟩ := hσ B
  exact ht (hfit σ t)

#print axioms boundedSolves_iff
#print axioms needs_boundedModel
#print axioms needsOmegaTime_boundedModel
#print axioms counter_separates
#print axioms counter_ring_separates

end MobilityMatters.Assemble.BlackHole.BoundedWhiteboards
