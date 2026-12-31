module

public import MobilityMatters.Theorems.ExplorationKnownN

@[expose] public section

/-!
# Increasing-DFS: return-port stack component

**Linkage to the survey (artifact audit, hub task 329).**  Class (c): a component in its own model
with no survey row.  Reason: it formalises one operational component of a source, the
return-port stack of [Fraigniaud et al. 2005], Figure 2, in a model of its own (not a generated
one), and claims no exploration or memory bound; it is not class (d) because it is not a side
development of a row proof.  **Not reachable from the root**: no module imports it
(`proof/unreachable-modules-review.md`, ASK item 5, decision pending).  No generated declaration
bears on it.

Fraigniaud et al. (2005), Figure 2 and Theorem 6, store the incoming
port on a forward traversal and use the top port to return. This file isolates
that operational component, not the figure's choice of forward/backward moves,
port enumeration, depth control, phases, or memory bound. Commands are external;
they do not assert or imply exploration. Ports here are zero-based, unlike the
figure's displayed initial output 1. A return is atomic (pop and traversal
combined); the figure schedules the pop/output before the traversal. Invalid
commands stutter, a totalization not claimed to occur in a correct DFS phase.
-/
namespace MobilityMatters.Theorems.IncreasingDFSStack

open MobilityMatters.Theorems.ExplorationKnownN

variable {n : ℕ}

/-- Stack head is the port at the current node leading toward the root. -/
structure Config (n : ℕ) where
  pos : Fin n
  stack : List ℕ
  deriving DecidableEq

inductive Command where
  | forward (port : ℕ)
  | back
  deriving DecidableEq

/-- Real port traversals; a forward traversal records the actual arrival port. -/
def step (G : PortGraph n) (c : Config n) : Command → Config n
  | .forward p =>
    match G.port c.pos p with
    | none => c
    | some (w, q) => ⟨w, q :: c.stack⟩
  | .back =>
    match c.stack with
    | [] => c
    | q :: qs =>
      match G.port c.pos q with
      | none => c
      | some (w, _) => ⟨w, qs⟩

/-- Following the stack from the physical position reaches the initial node.
Intermediate nodes are witnesses in the proof, not stored by the robot. -/
def Returns (G : PortGraph n) (root : Fin n) : Fin n → List ℕ → Prop
  | v, [] => v = root
  | v, q :: qs => ∃ w p, G.port v q = some (w, p) ∧ Returns G root w qs

theorem step_preserves_returns (G : PortGraph n) (root : Fin n)
    (c : Config n) (cmd : Command) (h : Returns G root c.pos c.stack) :
    Returns G root (step G c cmd).pos (step G c cmd).stack := by
  cases cmd with
  | forward p =>
    cases hp : G.port c.pos p with
    | none => simpa [step, hp] using h
    | some pair =>
      rcases pair with ⟨w, q⟩
      simp only [step, hp]
      exact ⟨c.pos, p, G.inv c.pos p w q hp, h⟩
  | back =>
    cases hs : c.stack with
    | nil => simpa [step, hs] using h
    | cons q qs =>
      have hh : ∃ w p, G.port c.pos q = some (w, p) ∧ Returns G root w qs := by
        simpa [hs, Returns] using h
      obtain ⟨w, p, hp, hw⟩ := hh
      simpa [step, hs, hp] using hw

/-- A command is enabled exactly when it performs a port traversal.  This is
separate from the totalized `step`: `execute` does not require enablement. -/
def Enabled (G : PortGraph n) (c : Config n) : Command → Prop
  | .forward p => (G.port c.pos p).isSome
  | .back => ∃ q qs, c.stack = q :: qs ∧ (G.port c.pos q).isSome

theorem step_disabled (G : PortGraph n) (c : Config n) (cmd : Command)
    (h : ¬ Enabled G c cmd) : step G c cmd = c := by
  cases cmd with
  | forward p =>
    cases hp : G.port c.pos p with
    | none => simp [step, hp]
    | some pair => exact False.elim (h (by simp [Enabled, hp]))
  | back =>
    cases hs : c.stack with
    | nil => simp [step, hs]
    | cons q qs =>
      cases hp : G.port c.pos q with
      | none => simp [step, hs, hp]
      | some pair => exact False.elim (h ⟨q, qs, hs, by simp [hp]⟩)

/-- A nonempty valid return stack always enables a real back traversal. -/
theorem back_enabled (G : PortGraph n) (root : Fin n) (c : Config n)
    (h : Returns G root c.pos c.stack) (hne : c.stack ≠ []) :
    Enabled G c .back := by
  cases hs : c.stack with
  | nil => exact False.elim (hne hs)
  | cons q qs =>
    have hh : ∃ w p, G.port c.pos q = some (w, p) ∧ Returns G root w qs := by
      simpa [hs, Returns] using h
    obtain ⟨w, p, hp, _⟩ := hh
    exact ⟨q, qs, hs, by simp [hp]⟩

/-- Execute an arbitrary finite command sequence. -/
def execute (G : PortGraph n) : Config n → List Command → Config n
  | c, [] => c
  | c, cmd :: cmds => execute G (step G c cmd) cmds

/-- Each command is enabled at the configuration reached by its predecessors. -/
def AllEnabled (G : PortGraph n) : Config n → List Command → Prop
  | _, [] => True
  | c, cmd :: cmds => Enabled G c cmd ∧ AllEnabled G (step G c cmd) cmds

theorem execute_returns (G : PortGraph n) (root : Fin n) (cmds : List Command) :
    Returns G root (execute G ⟨root, []⟩ cmds).pos
      (execute G ⟨root, []⟩ cmds).stack := by
  suffices h : ∀ c, Returns G root c.pos c.stack →
      Returns G root (execute G c cmds).pos (execute G c cmds).stack by
    exact h ⟨root, []⟩ rfl
  induction cmds with
  | nil => intro c hc; simpa [execute] using hc
  | cons cmd cmds ih =>
    intro c hc
    exact ih (step G c cmd) (step_preserves_returns G root c cmd hc)

/-- Empty stack in an initialized execution certifies return to the start. -/
theorem empty_stack_at_root (G : PortGraph n) (root : Fin n) (cmds : List Command)
    (h : (execute G ⟨root, []⟩ cmds).stack = []) :
    (execute G ⟨root, []⟩ cmds).pos = root := by
  have hr := execute_returns G root cmds
  simpa [h, Returns] using hr

/-- None of the return commands needed to unwind a valid stack stutters. -/
theorem unwind_enabled (G : PortGraph n) (root : Fin n) (c : Config n)
    (h : Returns G root c.pos c.stack) :
    AllEnabled G c (List.replicate c.stack.length .back) := by
  obtain ⟨v, stack⟩ := c
  induction stack generalizing v with
  | nil => simp [AllEnabled]
  | cons q qs ih =>
    obtain ⟨w, p, hp, hw⟩ := h
    have he : Enabled G ⟨v, q :: qs⟩ .back :=
      ⟨q, qs, rfl, by simp [hp]⟩
    simpa [List.replicate_succ, AllEnabled, step, hp] using
      And.intro he (ih w hw)

/-- The prescribed number of return commands really unwinds a valid stack. -/
theorem unwind (G : PortGraph n) (root : Fin n) (c : Config n)
    (h : Returns G root c.pos c.stack) :
    execute G c (List.replicate c.stack.length .back) = ⟨root, []⟩ := by
  obtain ⟨v, stack⟩ := c
  induction stack generalizing v with
  | nil =>
    simp only [Returns] at h
    subst v
    rfl
  | cons q qs ih =>
    obtain ⟨w, p, hp, hw⟩ := h
    simpa [List.replicate_succ, execute, step, hp] using ih w hw

/-- On a 3-cycle, three forward traversals revisit the root with a nonempty
stack; the stored arrival ports differ from the outgoing ports. -/
example : execute (orientedCycle 3) ⟨0, []⟩
    [.forward 0, .forward 0, .forward 0] = ⟨0, [1, 1, 1]⟩ := by
  decide

/-- An unavailable forward port and a return with no stack both stutter;
external commands are not automatically enabled. -/
example : step (orientedCycle 3) ⟨0, []⟩ (.forward 2) = ⟨0, []⟩ ∧
    step (orientedCycle 3) ⟨0, []⟩ .back = ⟨0, []⟩ := by
  decide

/-- The first back step really traverses to the preceding node and pops one
entry, rather than merely resetting a stack at the root. -/
example : step (orientedCycle 3) ⟨0, [1, 1, 1]⟩ .back = ⟨2, [1, 1]⟩ := by
  decide

/-- The same cyclic walk is subsequently unwound, rather than silently erased. -/
example :
    execute (orientedCycle 3) ⟨0, []⟩
      [.forward 0, .forward 0, .forward 0, .back, .back, .back] = ⟨0, []⟩ := by
  decide

/-! ## Figure 2 arrival-time control

This is a literal control fragment, separate from `step`. Labels here are the
paper's one-based naturals. The transition is evaluated after an arrival; the
previous output has already been traversed. `none` exposes an undefined
`top(empty)` rather than choosing a value. No port-validity or graph transition
is silently added. -/
namespace Figure2

structure State where
  stack : List ℕ
  bound : ℕ
  depth : ℕ
  forward : Bool
  output : ℕ
  deriving DecidableEq, Repr

def initial : State := ⟨[], 1, 1, true, 1⟩

/-- The input stack after Figure 2's conditional push. -/
def arrivalStack (s : State) (coming : ℕ) : List ℕ :=
  if s.forward then coming :: s.stack else s.stack

/-- Literal branch order, including the root reset before inspecting `top`.
`none` means the source pseudocode would inspect an empty stack or require
an empty pop. This is conservative about evaluation order of `or`: even if
the cutoff disjunct short-circuits, the selected branch still pops the stack. -/
def transition (s : State) (d coming : ℕ) : Option State :=
  let st := arrivalStack s coming
  if st.isEmpty && coming == d then
    some ⟨st, s.bound + 1, s.depth + 1, true, 1⟩
  else
    match st with
    | [] => none
    | top :: rest =>
      if coming + 1 = top ∨ s.depth = s.bound then
        some ⟨rest, s.bound, s.depth - 1, false, top⟩
      else
        some ⟨st, s.bound, s.depth + 1, true, coming + 1⟩

/-- Pending forward output accounts for one stack entry not yet pushed;
backward output has already popped its return entry. -/
def DepthSafe (s : State) : Prop :=
  0 < s.bound ∧ s.depth ≤ s.bound ∧
    (if s.forward then s.stack.length + 1 = s.depth
     else s.stack.length = s.depth)

theorem initial_safe : DepthSafe initial := by simp [DepthSafe, initial]

theorem arrival_length (s : State) (coming : ℕ) (h : DepthSafe s) :
    (arrivalStack s coming).length = s.depth := by
  rcases h with ⟨_, _, hlen⟩
  cases hf : s.forward <;> simp_all [arrivalStack]

/-- Every defined arrival update preserves the depth bound and the exact
pending-move stack accounting. This is local safety, not phase termination. -/
theorem transition_safe (s t : State) (d coming : ℕ)
    (h : DepthSafe s) (ht : transition s d coming = some t) : DepthSafe t := by
  have hl := arrival_length s coming h
  rcases h with ⟨hb, hd, _⟩
  unfold transition at ht
  dsimp only at ht
  split at ht
  · rename_i hr
    have he : arrivalStack s coming = [] := by
      exact List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp hr).1
    have hz : s.depth = 0 := by simpa [he] using hl.symm
    cases ht
    simp [DepthSafe, he, hz]
  · cases hs : arrivalStack s coming with
    | nil => simp [hs] at ht
    | cons q qs =>
      simp only [hs] at ht
      have hlen : qs.length + 1 = s.depth := by simpa [hs] using hl
      split at ht
      · cases ht
        simp [DepthSafe]
        omega
      · rename_i hc
        cases ht
        simp [DepthSafe]
        have hne : s.depth ≠ s.bound := fun he => hc (Or.inr he)
        omega

/-- At a defined cutoff the controller schedules a back traversal and pops
exactly the incoming return port. -/
theorem cutoff (s : State) (d coming q : ℕ) (qs : List ℕ)
    (hs : arrivalStack s coming = q :: qs) (hc : s.depth = s.bound) :
    transition s d coming = some ⟨qs, s.bound, s.depth - 1, false, q⟩ := by
  simp [transition, hs, hc]

/-- Away from the cutoff and the stored return port, the next output advances
by one and the pending depth increases by one. -/
theorem next_port (s : State) (d coming q : ℕ) (qs : List ℕ)
    (hs : arrivalStack s coming = q :: qs)
    (hp : coming + 1 ≠ q) (hc : s.depth ≠ s.bound) :
    transition s d coming =
      some ⟨q :: qs, s.bound, s.depth + 1, true, coming + 1⟩ := by
  simp [transition, hs, hp, hc]

/-- After returning to the root through its last port, the next phase is
scheduled with incremented bound and initial port 1. -/
theorem reset (s : State) (d coming : ℕ)
    (hs : arrivalStack s coming = []) (hc : coming = d) :
    transition s d coming = some ⟨[], s.bound + 1, s.depth + 1, true, 1⟩ := by
  subst coming
  simp [transition, hs]

/-- A nonempty two-level stack: the depth cutoff schedules a return, then
encountering the saved parent port schedules another return. -/
example :
    transition ⟨[2], 2, 2, true, 1⟩ 3 1 =
      some ⟨[2], 2, 1, false, 1⟩ ∧
    transition ⟨[2], 2, 1, false, 1⟩ 2 1 =
      some ⟨[], 2, 0, false, 2⟩ ∧
    transition ⟨[], 2, 0, false, 2⟩ 2 2 =
      some ⟨[], 3, 1, true, 1⟩ := by decide

/-- The literal empty-stack case after returning through a non-last root port
is undefined; returning through the last port resets the phase. These inputs
are explicit, not a graph run. -/
example :
    transition initial 2 2 = some ⟨[], 1, 0, false, 2⟩ ∧
    transition ⟨[], 1, 0, false, 2⟩ 2 1 = none ∧
    transition ⟨[], 1, 0, false, 2⟩ 2 2 =
      some ⟨[], 2, 1, true, 1⟩ := by decide

/-- Actual first-phase traversals on the zero-based graph, translated to the
figure's one-based labels. The first return reaches the root through port 1 of
2, so the next literal update is undefined, before phase 1 completes. -/
example :
    (orientedCycle 3).port 0 0 = some (1, 1) ∧
    transition initial 2 (1 + 1) = some ⟨[], 1, 0, false, 2⟩ ∧
    (orientedCycle 3).port 1 (2 - 1) = some (0, 0) ∧
    transition ⟨[], 1, 0, false, 2⟩ 2 (0 + 1) = none := by decide

/-- Conditional phase-2 start: if the unspecified root case is completed as
ordinary DFS and reaches the next phase, the unwrapped literal successor at
this arrival requests one-based port 3 at a degree-2 node. This is not a run
of the partial transition through its earlier undefined case. -/
example :
    (orientedCycle 3).port 0 0 = some (1, 1) ∧
    transition ⟨[], 2, 1, true, 1⟩ 2 (1 + 1) =
      some ⟨[2], 2, 2, true, 3⟩ ∧
    (orientedCycle 3).port 1 (3 - 1) = none := by decide

/-- Even a true cutoff cannot make an empty-stack pop defined. -/
example : transition ⟨[], 1, 1, false, 1⟩ 2 1 = none := by decide

end Figure2

/-! ## Explicit policy-dependent completion

This is a separate operational proposal, not an interpretation attributed to
Figure 2. The root policy selects a reset, another port, or refusal; the
successor policy is used both in the parent-port comparison and as output.
The runtime checks reject out-of-range outputs and depth-unsafe moves. Thus a
policy may block: neither totality nor DFS coverage is asserted. -/
namespace Completion

open Figure2

inductive RootAction where
  | reset
  | advance (port : ℕ)
  | refuse
  deriving DecidableEq, Repr

structure Policy where
  root : ℕ → ℕ → RootAction
  successor : ℕ → ℕ → ℕ

/-- Candidate update after the conditional arrival push. -/
def candidate (p : Policy) (s : State) (d coming : ℕ) : Option State :=
  match arrivalStack s coming with
  | [] =>
    match p.root d coming with
    | .reset => some ⟨[], s.bound + 1, s.depth + 1, true, 1⟩
    | .advance out => some ⟨[], s.bound, s.depth + 1, true, out⟩
    | .refuse => none
  | top :: rest =>
    let next := p.successor d coming
    if next = top ∨ s.depth = s.bound then
      some ⟨rest, s.bound, s.depth - 1, false, top⟩
    else
      some ⟨top :: rest, s.bound, s.depth + 1, true, next⟩

instance (s : State) : Decidable (DepthSafe s) := by
  unfold DepthSafe
  infer_instance

/-- Reject malformed policy choices rather than issuing an invalid traversal or
violating pending-move depth accounting. The checks are part of this completion. -/
def transition (p : Policy) (s : State) (d coming : ℕ) : Option State :=
  match candidate p s d coming with
  | none => none
  | some t => if DepthSafe t ∧ 1 ≤ t.output ∧ t.output ≤ d then some t else none

theorem transition_safety (p : Policy) (s t : State) (d coming : ℕ)
    (h : transition p s d coming = some t) :
    DepthSafe t ∧ 1 ≤ t.output ∧ t.output ≤ d := by
  unfold transition at h
  split at h
  · simp_all
  · split at h
    · rename_i _ _ hc
      cases h
      exact hc
    · simp_all

/-- Every accepted output is a real zero-based port in the graph at the
arrival node, independently of the selected policies. -/
theorem accepted_port_exists (G : PortGraph n) (v : Fin n) (p : Policy)
    (s t : State) (coming : ℕ)
    (h : transition p s (G.deg v) coming = some t) :
    (G.port v (t.output - 1)).isSome := by
  obtain ⟨_, hlo, hhi⟩ := transition_safety p s t (G.deg v) coming h
  apply (G.exists_port v (t.output - 1)).2
  omega

/-- Repeated accepted arrival updates preserve depth safety and output range
at every update. The varying inputs are supplied externally, not asserted to
be a graph run. -/
inductive Updates (p : Policy) : State → List (ℕ × ℕ) → State → Prop where
  | nil (s) : Updates p s [] s
  | cons {s t u d coming inputs} :
      transition p s d coming = some t → Updates p t inputs u →
      Updates p s ((d, coming) :: inputs) u

theorem updates_safe (p : Policy) (s t : State) (inputs : List (ℕ × ℕ))
    (hinit : DepthSafe s) (h : Updates p s inputs t) : DepthSafe t := by
  induction h with
  | nil => exact hinit
  | cons ht _ ih => exact ih (transition_safety p _ _ _ _ ht).1

/-- Two root policies make genuinely different decisions at the same reachable
first-phase root arrival. The successor wraps at the last one-based port. -/
def cyclic (d coming : ℕ) : ℕ := if coming = d then 1 else coming + 1

def enumerateRoot : Policy := ⟨fun d coming =>
  if coming = d then .reset else .advance (coming + 1), cyclic⟩

def refuseRoot : Policy := ⟨fun _ _ => .refuse, cyclic⟩

example :
    (orientedCycle 3).port 0 (initial.output - 1) = some (1, 1) ∧
    transition enumerateRoot initial 2 (1 + 1) = some ⟨[], 1, 0, false, 2⟩ ∧
    (orientedCycle 3).port 1 (2 - 1) = some (0, 0) ∧
    transition enumerateRoot ⟨[], 1, 0, false, 2⟩ 2 (0 + 1) =
      some ⟨[], 1, 1, true, 2⟩ ∧
    transition refuseRoot ⟨[], 1, 0, false, 2⟩ 2 1 = none ∧
    (orientedCycle 3).port 0 (2 - 1) = some (2, 0) := by decide

/-- Alternative successor decisions are observable, even with the same root
policy. They remain subject to the same safety checks. -/
example :
    transition enumerateRoot ⟨[], 2, 1, true, 1⟩ 2 2 =
      some ⟨[2], 2, 2, true, 1⟩ ∧
    transition ⟨enumerateRoot.root, fun _ _ => 2⟩
      ⟨[], 2, 1, true, 1⟩ 2 2 = some ⟨[], 2, 0, false, 2⟩ := by decide

/-- The output-range guard blocks an unwrapped successor; rejection is not
converted into a stuttering update. The supplied state is depth-safe. -/
example :
    DepthSafe (⟨[], 2, 1, true, 1⟩ : State) ∧
    candidate ⟨enumerateRoot.root, fun _ coming => coming + 1⟩
      ⟨[], 2, 1, true, 1⟩ 2 2 = some ⟨[2], 2, 2, true, 3⟩ ∧
    transition ⟨enumerateRoot.root, fun _ coming => coming + 1⟩
      ⟨[], 2, 1, true, 1⟩ 2 2 = none := by decide

/-- Accepted updates do not validate the externally supplied arrival port:
zero is not a one-based port, but this artificial input is accepted. -/
example : transition enumerateRoot ⟨[], 1, 0, false, 1⟩ 2 0 =
    some ⟨[], 1, 1, true, 1⟩ := by decide

/-! ## Coupled physical movement

A state is at its departure node, with its output pending. On a backward
move the return port has already been popped, so the pending output is part
of the physical return path. Labels in the controller are one-based. -/
def Physical (G : PortGraph n) (root pos : Fin n) (s : State) : Prop :=
  Returns G root pos ((if s.forward then [] else [s.output - 1]) ++
    s.stack.map (fun p => p - 1))

/-- Traverse the pending one-based output and feed the actual arrival port and
 degree into the policy. Zero, invalid movement, or a rejected update gives `none`. -/
def physicalStep (G : PortGraph n) (p : Policy) (pos : Fin n) (s : State) :
    Option (Fin n × State) :=
  if s.output = 0 then none else do
    let (w, q) ← G.port pos (s.output - 1)
    let t ← transition p s (G.deg w) (q + 1)
    pure (w, t)

/-- Diagnostic outcomes of the proposed coupled operation. A rejected arrival
retains the actual destination and zero-based arrival port; it does not specify
any subsequent controller state or behavior. -/
inductive PhysicalOutcome (n : ℕ) where
  | blockedBeforeMove
  | movedThenRejected (destination : Fin n) (arrivalPort : ℕ)
  | accepted (destination : Fin n) (arrivalPort : ℕ) (state : State)
  deriving DecidableEq, Repr

/-- Distinguish a missing departure from an arrival update that is refused.
This is an operational decomposition of the proposal, not a source policy. -/
def physicalOutcome (G : PortGraph n) (p : Policy) (pos : Fin n) (s : State) :
    PhysicalOutcome n :=
  if s.output = 0 then .blockedBeforeMove else
    match G.port pos (s.output - 1) with
    | none => .blockedBeforeMove
    | some (w, q) =>
      match transition p s (G.deg w) (q + 1) with
      | none => .movedThenRejected w q
      | some t => .accepted w q t

/-- Erasing diagnostic information recovers the original combined operation. -/
def PhysicalOutcome.toOption : PhysicalOutcome n → Option (Fin n × State)
  | .blockedBeforeMove => none
  | .movedThenRejected _ _ => none
  | .accepted w _ t => some (w, t)

theorem physicalOutcome_corresponds (G : PortGraph n) (p : Policy)
    (pos : Fin n) (s : State) :
    (physicalOutcome G p pos s).toOption = physicalStep G p pos s := by
  by_cases hz : s.output = 0
  · simp [physicalOutcome, physicalStep, hz, PhysicalOutcome.toOption]
  · cases hp : G.port pos (s.output - 1) with
    | none => simp [physicalOutcome, physicalStep, hz, hp, PhysicalOutcome.toOption]
    | some pair =>
      rcases pair with ⟨w, q⟩
      cases ht : transition p s (G.deg w) (q + 1) <;>
        simp [physicalOutcome, physicalStep, hz, hp, ht, PhysicalOutcome.toOption]

/-- Successful legacy steps are exactly the accepted outcomes after erasing the
arrival port; rejection and blocking never count as successful steps. -/
theorem physicalStep_success_iff (G : PortGraph n) (p : Policy)
    (pos w : Fin n) (s t : State) :
    physicalStep G p pos s = some (w, t) ↔
      ∃ q, physicalOutcome G p pos s = .accepted w q t := by
  have hc := physicalOutcome_corresponds G p pos s
  cases h : physicalOutcome G p pos s with
  | blockedBeforeMove => simp [h, PhysicalOutcome.toOption] at hc ⊢; simp [← hc]
  | movedThenRejected v q => simp [h, PhysicalOutcome.toOption] at hc ⊢; simp [← hc]
  | accepted v q u =>
    simp [h, PhysicalOutcome.toOption] at hc ⊢
    rw [← hc]
    simp

/-- The blocked outcome is precisely a zero output or an unavailable port. -/
theorem physicalOutcome_blocked_iff (G : PortGraph n) (p : Policy)
    (pos : Fin n) (s : State) :
    physicalOutcome G p pos s = .blockedBeforeMove ↔
      s.output = 0 ∨ G.port pos (s.output - 1) = none := by
  by_cases hz : s.output = 0
  · simp [physicalOutcome, hz]
  · cases hp : G.port pos (s.output - 1) with
    | none => simp [physicalOutcome, hz, hp]
    | some pair =>
      rcases pair with ⟨w, q⟩
      cases ht : transition p s (G.deg w) (q + 1) <;>
        simp [physicalOutcome, hz, hp, ht]

/-- Rejection happens after exactly the recorded traversal, at its destination. -/
theorem physicalOutcome_rejected_iff (G : PortGraph n) (p : Policy)
    (pos w : Fin n) (s : State) (q : ℕ) :
    physicalOutcome G p pos s = .movedThenRejected w q ↔
      s.output ≠ 0 ∧ G.port pos (s.output - 1) = some (w, q) ∧
        transition p s (G.deg w) (q + 1) = none := by
  by_cases hz : s.output = 0
  · simp [physicalOutcome, hz]
  · cases hp : G.port pos (s.output - 1) with
    | none => simp [physicalOutcome, hz, hp]
    | some pair =>
      rcases pair with ⟨v, r⟩
      cases ht : transition p s (G.deg v) (r + 1) <;>
        simp [physicalOutcome, hz, hp, ht] <;> aesop

/-- A successful outcome records both the traversed port and exact update. -/
theorem physicalOutcome_accepted_iff (G : PortGraph n) (p : Policy)
    (pos w : Fin n) (s t : State) (q : ℕ) :
    physicalOutcome G p pos s = .accepted w q t ↔
      s.output ≠ 0 ∧ G.port pos (s.output - 1) = some (w, q) ∧
        transition p s (G.deg w) (q + 1) = some t := by
  by_cases hz : s.output = 0
  · simp [physicalOutcome, hz]
  · cases hp : G.port pos (s.output - 1) with
    | none => simp [physicalOutcome, hz, hp]
    | some pair =>
      rcases pair with ⟨v, r⟩
      cases ht : transition p s (G.deg v) (r + 1) <;>
        simp [physicalOutcome, hz, hp, ht] <;> aesop

/-- Both outcomes marked as moved witness the actual pending traversal and
its arrival update. This does not imply the destination differs from the
source: the graph permits self-loops. -/
theorem physicalOutcome_movement (G : PortGraph n) (p : Policy)
    (pos w : Fin n) (s : State) (q : ℕ)
    (h : physicalOutcome G p pos s = .movedThenRejected w q ∨
      ∃ t, physicalOutcome G p pos s = .accepted w q t) :
    s.output ≠ 0 ∧ G.port pos (s.output - 1) = some (w, q) ∧
      (transition p s (G.deg w) (q + 1) = none ∨
        ∃ t, transition p s (G.deg w) (q + 1) = some t) := by
  have hz : s.output ≠ 0 := by
    intro hz
    simp [physicalOutcome, hz] at h
  simp only [physicalOutcome, ite_eq_right hz] at h
  cases hp : G.port pos (s.output - 1) with
  | none => simp [hp] at h
  | some pair =>
    rcases pair with ⟨v, r⟩
    cases ht : transition p s (G.deg v) (r + 1) with
    | none =>
      simp [hp, ht] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hz, rfl, Or.inl ht⟩
    | some t =>
      simp [hp, ht] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hz, rfl, Or.inr ⟨t, ht⟩⟩

/-- An accepted coupled step contains a real traversal, a valid one-based
arrival label, and a valid pending output at both departure and destination. -/
theorem physicalStep_witness (G : PortGraph n) (p : Policy) (pos w : Fin n)
    (s t : State) (hs : physicalStep G p pos s = some (w, t)) :
    1 ≤ s.output ∧ s.output ≤ G.deg pos ∧
    ∃ q, G.port pos (s.output - 1) = some (w, q) ∧
      1 ≤ q + 1 ∧ q + 1 ≤ G.deg w ∧
      transition p s (G.deg w) (q + 1) = some t ∧
      1 ≤ t.output ∧ t.output ≤ G.deg w := by
  have hz : s.output ≠ 0 := by
    intro hz
    simp [physicalStep, hz] at hs
  simp only [physicalStep, ite_eq_right hz] at hs
  cases hp : G.port pos (s.output - 1) with
  | none => simp [hp] at hs
  | some pair =>
    rcases pair with ⟨v, q⟩
    cases ht : transition p s (G.deg v) (q + 1) with
    | none => simp [hp, ht] at hs
    | some u =>
      simp [hp, ht] at hs
      rcases hs with ⟨rfl, rfl⟩
      have hq : q < G.deg v := (G.exists_port v q).1 (by
        simp [G.inv pos (s.output - 1) v q hp])
      have hport : s.output - 1 < G.deg pos := (G.exists_port pos _).1 (by simp [hp])
      obtain ⟨_, hlo, hhi⟩ := transition_safety p s u (G.deg v) (q + 1) ht
      exact ⟨by omega, by omega, q, rfl, by omega, by omega, ht, hlo, hhi⟩

/-- Immediately after a real traversal, the conditional arrival push restores
exactly the physical return path, including for an already-popped back move. -/
theorem arrival_physical (G : PortGraph n) (root pos w : Fin n) (s : State)
    (q : ℕ) (hp : G.port pos (s.output - 1) = some (w, q))
    (h : Physical G root pos s) :
    Returns G root w ((arrivalStack s (q + 1)).map (fun p => p - 1)) := by
  cases hf : s.forward with
  | false =>
    simp only [Physical, hf, Bool.false_eq_true, ↓reduceIte, List.singleton_append,
      Returns] at h
    obtain ⟨v, r, hv, hr⟩ := h
    rw [hp] at hv
    cases hv
    simpa [arrivalStack, hf] using hr
  | true =>
    simp [Physical, hf] at h
    simp only [arrivalStack, hf, ↓reduceIte, List.map_cons, Nat.add_sub_cancel]
    exact ⟨pos, s.output - 1, G.inv pos (s.output - 1) w q hp, h⟩

/-- An accepted policy update rearranges the same return path between the
stored stack and a pending backward output. -/
theorem transition_physical (G : PortGraph n) (root w : Fin n) (p : Policy)
    (s t : State) (d coming : ℕ)
    (hpath : Returns G root w ((arrivalStack s coming).map (fun x => x - 1)))
    (ht : transition p s d coming = some t) : Physical G root w t := by
  unfold transition at ht
  cases hc : candidate p s d coming with
  | none => simp [hc] at ht
  | some u =>
    simp only [hc] at ht
    split at ht
    · cases ht
      unfold candidate at hc
      cases hs : arrivalStack s coming with
      | nil =>
        simp only [hs] at hc
        cases ha : p.root d coming <;> simp [ha] at hc
        all_goals cases hc; simpa [Physical, hs] using hpath
      | cons top rest =>
        simp only [hs] at hc
        split at hc <;> cases hc <;> simpa [Physical, hs] using hpath
    · simp at ht

/-- One accepted, graph-coupled policy step preserves the physical return-path
invariant. This makes no claim that a step exists or that a DFS phase progresses. -/
theorem physicalStep_preserves (G : PortGraph n) (root pos w : Fin n)
    (p : Policy) (s t : State) (h : Physical G root pos s)
    (hs : physicalStep G p pos s = some (w, t)) : Physical G root w t := by
  have hz : s.output ≠ 0 := by
    intro hz
    simp [physicalStep, hz] at hs
  simp only [physicalStep, ite_eq_right hz] at hs
  cases hp : G.port pos (s.output - 1) with
  | none => simp [hp] at hs
  | some pair =>
    rcases pair with ⟨v, q⟩
    cases ht : transition p s (G.deg v) (q + 1) with
    | none => simp [hp, ht] at hs
    | some u =>
      simp [hp, ht] at hs
      rcases hs with ⟨rfl, rfl⟩
      exact transition_physical G root v p s u (G.deg v) (q + 1)
        (arrival_physical G root pos v s q hp h) ht

/-- The initial pending forward move has the empty return path. -/
theorem initial_physical (G : PortGraph n) (root : Fin n) :
    Physical G root root initial := by simp [Physical, initial, Returns]

/-- For the very same departure state, an externally forged zero arrival
is accepted and stored by the uncoupled controller, whereas the real edge
arrives through zero-based port 1 and the coupled step stores one-based 2. -/
example :
    transition enumerateRoot ⟨[], 2, 1, true, 1⟩ 2 0 =
      some ⟨[0], 2, 2, true, 1⟩ ∧
    (orientedCycle 3).port 0 (1 - 1) = some (1, 1) ∧
    physicalStep (orientedCycle 3) enumerateRoot 0
      ⟨[], 2, 1, true, 1⟩ = some (1, ⟨[2], 2, 2, true, 1⟩) := by decide

/-- Depth safety and the physical invariant do not exclude a malformed output
zero. The guard rejects it instead of aliasing port zero under subtraction. -/
example :
    DepthSafe (⟨[], 1, 1, true, 0⟩ : State) ∧
    Physical (orientedCycle 3) 0 0 ⟨[], 1, 1, true, 0⟩ ∧
    (orientedCycle 3).port 0 (0 - 1) = some (1, 1) ∧
    physicalStep (orientedCycle 3) enumerateRoot 0 ⟨[], 1, 1, true, 0⟩ = none := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  simp [Physical, Returns]

/-- `Physical` alone is not a one-based stack well-formedness predicate:
zero in a manufactured stored stack aliases zero-based port zero. -/
example : Physical (orientedCycle 3) 1 0 ⟨[0], 1, 1, true, 1⟩ := by
  simp [Physical, Returns, orientedCycle, orientedCyclePort, finSucc, finSuccVal]

/-- A backward pending port is essential: the stored stack alone is empty
at node 1, while output 2 takes the robot physically back to node 0. -/
example :
    Physical (orientedCycle 3) 0 1 ⟨[], 1, 0, false, 2⟩ ∧
    ¬ Returns (orientedCycle 3) 0 1 [] ∧
    physicalStep (orientedCycle 3) enumerateRoot 1 ⟨[], 1, 0, false, 2⟩ =
      some (0, ⟨[], 1, 1, true, 2⟩) := by
  refine ⟨?_, ?_, by decide⟩
  · simp [Physical, Returns, orientedCycle, orientedCyclePort, finPred, finPredVal]
  · simp [Returns]

/-- `none` may follow a real edge traversal: it denotes failure of the combined
operation, not evidence that the robot stayed at the departure node. -/
example :
    (orientedCycle 3).port 1 (2 - 1) = some (0, 0) ∧
    physicalStep (orientedCycle 3) refuseRoot 1 ⟨[], 1, 0, false, 2⟩ = none := by decide

/-- The same erased failure has two different physical explanations. In the
second case the robot has arrived at node 0 through zero-based port 0. -/
example :
    physicalOutcome (orientedCycle 3) enumerateRoot 0 ⟨[], 1, 1, true, 0⟩ =
      .blockedBeforeMove ∧
    physicalOutcome (orientedCycle 3) refuseRoot 1 ⟨[], 1, 0, false, 2⟩ =
      .movedThenRejected 0 0 ∧
    physicalStep (orientedCycle 3) enumerateRoot 0 ⟨[], 1, 1, true, 0⟩ = none ∧
    physicalStep (orientedCycle 3) refuseRoot 1 ⟨[], 1, 0, false, 2⟩ = none := by decide

example : physicalOutcome (orientedCycle 3) enumerateRoot 0 initial =
    .accepted 1 1 ⟨[], 1, 0, false, 2⟩ := by decide

/-- A real initialized step traverses the edge and schedules its return. -/
example : physicalStep (orientedCycle 3) enumerateRoot 0 initial =
    some (1, ⟨[], 1, 0, false, 2⟩) := by decide

end Completion

end MobilityMatters.Theorems.IncreasingDFSStack
