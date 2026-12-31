module

public import MobilityMatters.Basic

@[expose] public section

/-!
# Programmable matter (amoebots on the triangular lattice)

Axes `orientation`, `scheduler`, `memory`, `algorithm`, `shape` and `connectivity`.

The triangular lattice is `ℤ × ℤ` with the six neighbours
`(±1, 0), (0, ±1), (1, -1), (-1, 1)`; direction `d : ZMod 6` is the `d`-th of these in
counter-clockwise order.
-/

namespace MobilityMatters.Matter

open AtlasAxis

/-- Nodes of the triangular lattice. -/
abbrev Node := ℤ × ℤ

/-- The six unit vectors of the triangular lattice, counter-clockwise from East. -/
def dirVec : ZMod 6 → Node
  | 0 => (1, 0) | 1 => (0, 1) | 2 => (-1, 1) | 3 => (-1, 0) | 4 => (0, -1) | 5 => (1, -1)

/-- Opposite directions differ by three. -/
theorem dirVec_add_three : ∀ d : ZMod 6, dirVec (d + 3) = -dirVec d := by decide

/-- The triangular lattice as a graph. -/
def lattice : SimpleGraph Node where
  Adj x y := ∃ d, y = x + dirVec d
  symm := ⟨fun x y => by
    rintro ⟨d, rfl⟩
    refine ⟨d + 3, ?_⟩
    rw [dirVec_add_three]; abel⟩
  loopless := ⟨fun x => by
    rintro ⟨d, hd⟩
    fin_cases d <;> simp [dirVec, Prod.ext_iff] at hd⟩

/-! ## Orientation

A particle labels the six directions by a rotation, possibly composed with a
reflection: local label `i` means global direction `rot + i` (or `rot - i` when
reflected). -/

structure LocalOrientation where
  rot : ZMod 6
  flip : Bool

def LocalOrientation.toGlobal (o : LocalOrientation) (i : ZMod 6) : ZMod 6 :=
  if o.flip then o.rot - i else o.rot + i

variable {ι : Type*}

-- atlas: programmable-matter/orientation/none
/-- **No common orientation, no chirality**: any labelling per particle. -/
def NoOrientation (_ : ι → LocalOrientation) : Prop := True

-- atlas: programmable-matter/orientation/chirality
/-- **Common chirality**: all particles agree on clockwise order (no reflection). -/
def CommonChirality (o : ι → LocalOrientation) : Prop := ∀ p, (o p).flip = false

-- atlas: programmable-matter/orientation/direction
/-- **A common direction, no chirality**: all particles give local label `0` to the
same lattice direction. -/
def CommonDirection (o : ι → LocalOrientation) : Prop :=
  ∀ p q, (o p).toGlobal 0 = (o q).toGlobal 0

-- atlas: programmable-matter/orientation/full
/-- **Full common orientation**: all particles agree on all six directions. -/
def FullOrientation (o : ι → LocalOrientation) : Prop :=
  ∀ p q, (o p).toGlobal = (o q).toGlobal

/-- A common direction together with common chirality is a full common orientation,
the lattice analogue of "one axis and chirality give a compass". -/
theorem CommonDirection.full_of_chirality {o : ι → LocalOrientation}
    (hd : CommonDirection o) (hc : CommonChirality o) : FullOrientation o := by
  intro p q
  funext i
  have := hd p q
  simp only [LocalOrientation.toGlobal, hc p, hc q, Bool.false_eq_true, ↓reduceIte,
    add_zero] at this ⊢
  rw [this]

theorem FullOrientation.commonDirection {o : ι → LocalOrientation} (h : FullOrientation o) :
    CommonDirection o := fun p q => congrFun (h p q) 0

/-- A full common orientation fixes whether labels run clockwise: all particles are
reflected or none is. -/
theorem FullOrientation.flip_eq {o : ι → LocalOrientation} (h : FullOrientation o)
    (p q : ι) : (o p).flip = (o q).flip := by
  have h0 := congrFun (h p q) 0
  have h1 := congrFun (h p q) 1
  simp only [LocalOrientation.toGlobal] at h0 h1
  cases hp : (o p).flip <;> cases hq : (o q).flip <;> simp [hp, hq] at h0 h1 ⊢ <;>
    · rw [h0] at h1
      revert h1; generalize (o q).rot = r; revert r; decide

/-! ## Shape and connectivity -/

/-- The subgraph of the lattice induced by a set of nodes. -/
def induced (S : Set Node) : SimpleGraph S := lattice.induce S

-- atlas: programmable-matter/shape/holes
/-- **Connected, holes allowed**: the occupied nodes induce a connected subgraph. -/
def ConnectedShape (S : Set Node) : Prop := (induced S).Connected

/-- A *hole* node: an empty node that cannot reach infinity through empty nodes, i.e.
its component in the empty region is finite. -/
def IsHoleNode (S : Set Node) (x : Node) : Prop :=
  x ∉ S ∧ {y | ∃ h : x ∉ S, ∃ hy : y ∉ S,
    (lattice.induce Sᶜ).Reachable ⟨x, h⟩ ⟨y, hy⟩}.Finite

-- atlas: programmable-matter/shape/simply-connected
/-- **Simply connected**: connected and enclosing no empty node. -/
def SimplyConnectedShape (S : Set Node) : Prop :=
  ConnectedShape S ∧ ∀ x, ¬ IsHoleNode S x

-- atlas: programmable-matter/connectivity/connected
/-- **Must stay connected**: at every time the occupied nodes are connected. -/
def StaysConnected (S : ℕ → Set Node) : Prop := ∀ t, ConnectedShape (S t)

-- atlas: programmable-matter/connectivity/may-disconnect
/-- **May disconnect temporarily**: connected initially and at the end (time `T`). -/
def ConnectedAtEnds (T : ℕ) (S : ℕ → Set Node) : Prop :=
  ConnectedShape (S 0) ∧ ConnectedShape (S T)

theorem StaysConnected.connectedAtEnds {S : ℕ → Set Node} (h : StaysConnected S) (T : ℕ) :
    ConnectedAtEnds T S := ⟨h 0, h T⟩

/-! ## Scheduler, memory, randomness -/

/-- An activation of particle `p` occupies the time interval `[s, e]`. -/
structure Activation (ι : Type*) where
  particle : ι
  start : ℝ
  finish : ℝ
  le : start ≤ finish

/-- A run of activations. -/
abbrev Run (ι : Type*) := ℕ → Activation ι

/-- Fairness: every particle is activated infinitely often. -/
def Run.Fair (r : Run ι) : Prop := ∀ p t, ∃ t' ≥ t, (r t').particle = p

-- atlas: programmable-matter/scheduler/weak
/-- **Weak scheduler**: activations need not be atomic and may overlap. -/
def WeakScheduler (_ : Run ι) : Prop := True

/-- Atomic activations: two activations never overlap in time (they can be
serialised, so each acts on a configuration no other activation is changing). -/
def Atomic (r : Run ι) : Prop :=
  ∀ i j, i ≠ j → (r i).finish ≤ (r j).start ∨ (r j).finish ≤ (r i).start

-- atlas: programmable-matter/scheduler/strong
/-- **Strong scheduler**: every activation is atomic, the adversary orders them
fairly. -/
def StrongScheduler (r : Run ι) : Prop := Atomic r ∧ r.Fair

-- atlas: programmable-matter/scheduler/sequential
/-- **Sequential scheduler**: at most one particle is active at any time; activations
happen one after the other, in order. -/
def SequentialScheduler (r : Run ι) : Prop :=
  (∀ t, (r t).finish ≤ (r (t + 1)).start) ∧ r.Fair

theorem SequentialScheduler.atomic {r : Run ι} (h : SequentialScheduler r) : Atomic r := by
  have mono : ∀ i j, i < j → (r i).finish ≤ (r j).start := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h' | rfl
      · exact (ih h').trans (((r j).le).trans (h.1 j))
      · exact h.1 i
  intro i j hij
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact Or.inl (mono i j h')
  · exact Or.inr (mono j i h')

theorem SequentialScheduler.strong {r : Run ι} (h : SequentialScheduler r) :
    StrongScheduler r := ⟨h.atomic, h.2⟩

-- atlas: programmable-matter/memory/oblivious
/-- **Oblivious, silent particles** (SILBOT): an action is a function of the view. -/
def ObliviousRule (View Act : Type*) := View → Act

-- atlas: programmable-matter/memory/constant
/-- **Constant memory and local communication**: a finite state set `Q`; the action
and the new states of the particle and its neighbours depend on the view and on its
and its neighbours' states. -/
def ConstantMemoryRule (View Act Q : Type*) [Fintype Q] :=
  View → Q → (ZMod 6 → Option Q) → Act × Q × (ZMod 6 → Option Q)

-- atlas: programmable-matter/algorithm/deterministic
/-- **Deterministic**: no random choices. -/
def DeterministicRule (I O : Type*) := I → O

-- atlas: programmable-matter/algorithm/randomized
/-- **Randomized**: fair coins. -/
def RandomizedRule (I O : Type*) := I → Bool → O

end MobilityMatters.Matter
