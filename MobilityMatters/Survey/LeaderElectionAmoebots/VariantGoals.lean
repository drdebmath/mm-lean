module

public import MobilityMatters.Survey.LeaderElectionAmoebots.Goal

@[expose] public section

/-!
# Source-specific goals for leader election among amoebots

| Source | Lean reading | Status |
| --- | --- | --- |
| Chalopin2026Holes, §3 p. 8 and Theorem 1 p. 17 | `Holes.Goal` | DEFINED |
| Bazzi2019Stationary, §§5.1–5.3 and §6, PDF pp. 12–15 | `Bazzi.Goal`, `Bazzi.FewerGoal` | DEFINED |
| Chalopin2026Stationary, p. 2 and Theorem 1 p. 6 | `Stationary.ImplicitGoal`, `Stationary.ExplicitGoal` | DEFINED |
| Chalopin2025SelfStab, §3 p. 11 and Theorem 2 p. 13 | `SelfStab.Goal` | DEFINED |

These predicates are read on executions supplied by the source-specific runtimes.
Start admission, scheduler quantification, and the corresponding survey rows are
staged for those runtimes and their generator integration. The sanity theorems below
check the goal predicates on concrete traces.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.VariantGoals

open MobilityMatters.Matter

namespace Holes

/-- Figure 2 numbers directions clockwise from East. -/
def paperDirection (d : ZMod 6) : ZMod 6 := -d

/-- The positional leader test checks neighbours of either occupied endpoint.
Only other particles contribute to the test. -/
def IsLeader {ι : Type*} (shape : ι → Amp) (p : ι) : Prop :=
  ∀ x ∈ (shape p).occupied, ∀ d ∈ ({0, 1, 2, 5} : Finset (ZMod 6)),
    ∀ q, q ≠ p → x + dirVec (paperDirection d) ∉ (shape q).occupied

/-- The move predicate records a performed move from step `t` to `t + 1`,
including a compound move that returns to the same occupied nodes. -/
def GoalAt {ι : Type*} (shape : ℕ → ι → Amp) (moved : ℕ → Prop) (T : ℕ) : Prop :=
  (∀ t ≥ T, ¬ moved t) ∧ ∃! p, IsLeader (shape T) p

def Goal {ι : Type*} (shape : ℕ → ι → Amp) (moved : ℕ → Prop) : Prop :=
  ∃ T, GoalAt shape moved T

end Holes

namespace Bazzi

/-- The counterclockwise sixty-degree rotation about the origin in axial coordinates. -/
def rotate60 (x : Node) : Node := (-x.2, x.1 + x.2)

/-- An affine rotation with a fixed centre possibly between lattice nodes.
The action has period `k` on the lattice and every occupied node has `k` distinct
images, so its order is exactly `k` on a nonempty start. -/
structure StartRotation (k : ℕ) (S : Finset Node) (g : Node → Node) : Prop where
  supportedOrder : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 6
  nonempty : S.Nonempty
  affine : ∃ (turn : Fin 6) (offset : Node), g = fun x => offset + rotate60^[turn.val] x
  period : g^[k] = id
  preserves : ∀ x ∈ S, g x ∈ S
  free : ∀ x ∈ S, Function.Injective (fun i : Fin k => g^[i.val] x)

/-- The start support `S` is rotationally symmetric of order `k`: some map `g` satisfies `StartRotation k S g`, i.e. an affine rotation of order `k ∈ {1,2,3,6}` that preserves `S` and acts freely on it. -/
def RotSymmetric (k : ℕ) (S : Finset Node) : Prop :=
  ∃ g, StartRotation k S g

/-- The largest order of a rotation acting freely on the start support. -/
def Symmetricity (k : ℕ) (S : Finset Node) : Prop :=
  RotSymmetric k S ∧ ∀ j, RotSymmetric j S → j ≤ k

/-- The orbit of the start node `x` under the rotation `g` of `h`: the image of `Fin k` under `i ↦ g^[i] x`, as a `Finset Node`. It is well defined because `h.free` makes this map injective, so the orbit has `k` nodes. -/
def StartRotation.orbit {k : ℕ} {S : Finset Node} {g : Node → Node}
    (h : StartRotation k S g) (x : ↥S) : Finset Node :=
  Finset.univ.map ⟨fun i : Fin k => g^[i.val] x.val, h.free x.val x.property⟩

/-- The orbit `h.orbit x` of a start node `x : ↥S` under a rotation `h : StartRotation k S g` has exactly `k` nodes: the orbit is the image of `Fin k` under `i ↦ g^[i.val] x.val`, and `h.free` makes this map injective. -/
@[simp] theorem StartRotation.card_orbit {k : ℕ} {S : Finset Node} {g : Node → Node}
    (h : StartRotation k S g) (x : ↥S) : (h.orbit x).card = k := by
  simp [StartRotation.orbit]

/-- For a rotation `h : StartRotation k S g` and a start node `x ∈ S`, the orbit `h.orbit x` is contained in `S`. Proof: every iterate `g^[n] x` stays in `S` by induction, using `h.preserves`. -/
theorem StartRotation.orbit_subset {k : ℕ} {S : Finset Node} {g : Node → Node}
    (h : StartRotation k S g) (x : ↥S) : h.orbit x ⊆ S := by
  have iterate_mem (n : ℕ) : g^[n] x.val ∈ S := by
    induction n with
    | zero => exact x.property
    | succ n ih => rw [Function.iterate_succ_apply']; exact h.preserves _ ih
  intro y hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
  exact iterate_mem i.val

/-- `none` means the particle has yet to settle on an outcome. `some true` and
`some false` are the elected and resolved follower outcomes. -/
def StableOutcomesAt (S : Finset Node) (outcome : ℕ → Node → Option Bool)
    (leaders : Finset Node) (T : ℕ) : Prop :=
  ∀ t ≥ T, ∀ x ∈ S, outcome t x = some (decide (x ∈ leaders))

/-- The final leaders are one full orbit for a rotation witnessing the start's
symmetricity. In particular there are exactly `k` leaders. -/
def GoalAt (S : Finset Node) (outcome : ℕ → Node → Option Bool) (T : ℕ) : Prop :=
  ∃ k, Symmetricity k S ∧
    ∃ (g : Node → Node) (h : StartRotation k S g) (x : ↥S),
      StableOutcomesAt S outcome (h.orbit x) T

def Goal (S : Finset Node) (outcome : ℕ → Node → Option Bool) : Prop :=
  ∃ T, GoalAt S outcome T

/-- The separate success criterion that §5.3 rules out on symmetric starts:
a fixed, nonempty set of fewer than `k` final candidates. -/
def FewerGoalAt (k : ℕ) (S : Finset Node) (outcome : ℕ → Node → Option Bool) (T : ℕ) : Prop :=
  ∃ leaders : Finset Node, leaders ⊆ S ∧ leaders.Nonempty ∧ leaders.card < k ∧
    ∀ t ≥ T, ∀ x ∈ S, outcome t x = some true ↔ x ∈ leaders

/-- Eventually (for some time `T`) the outcomes satisfy `FewerGoalAt k S outcome T`: a fixed nonempty set of fewer than `k` nodes of `S` is exactly the set of nodes with outcome `some true` at every later step. -/
def FewerGoal (k : ℕ) (S : Finset Node) (outcome : ℕ → Node → Option Bool) : Prop :=
  ∃ T, FewerGoalAt k S outcome T

end Bazzi

namespace Stationary

/-- All protocol registers become constant and the final outputs identify one
leader. Actual leader declarations, when exposed, persist and belong to that
leader. Use `fun _ => false` when the protocol has no declaration channel. -/
def ImplicitGoalAt {ι State : Type*} (state : ℕ → ι → State)
    (elected declared : State → Bool) (T : ℕ) : Prop :=
  (∀ t ≥ T, ∀ p, state t p = state T p) ∧
    ∃ p, (∀ q, elected (state T q) = true ↔ q = p) ∧
      (∀ t q, declared (state t q) = true →
        q = p ∧ ∀ u ≥ t, declared (state u q) = true)

/-- Some time `T` exists at which `ImplicitGoalAt state elected declared T` holds: from `T` on all particle states are constant, exactly one particle `p` has `elected = true`, and any leader declaration ever made belongs to `p` and persists. -/
def ImplicitGoal {ι State : Type*} (state : ℕ → ι → State)
    (elected declared : State → Bool) : Prop :=
  ∃ T, ImplicitGoalAt state elected declared T

/-- Terminal states are marked locally by the protocol. An activation in a terminal
state leaves that state unchanged and emits no output, for every activation input.
The input can include messages received at activation. -/
structure TerminalStates {State Input Output : Type*}
    (activate : State → Input → State × Option Output) where
  terminal : State → Bool
  absorbs : ∀ s, terminal s = true → ∀ input, activate s input = (s, none)

/-- The explicit stationary goal at time `T`: `ImplicitGoalAt state elected declared T` holds, and in addition every particle `p` is in a terminal state at time `T`, i.e. `terminal.terminal (state T p) = true`, where `terminal` witnesses `TerminalStates` for `activate`. -/
def ExplicitGoalAt {ι State Input Output : Type*} (state : ℕ → ι → State)
    (elected declared : State → Bool) {activate : State → Input → State × Option Output}
    (terminal : TerminalStates activate) (T : ℕ) : Prop :=
  ImplicitGoalAt state elected declared T ∧ ∀ p, terminal.terminal (state T p) = true

/-- Some time `T` exists at which `ExplicitGoalAt state elected declared terminal T` holds: the implicit goal is eventually reached and every particle is then in a terminal state for `activate`. -/
def ExplicitGoal {ι State Input Output : Type*} (state : ℕ → ι → State)
    (elected declared : State → Bool) {activate : State → Input → State × Option Output}
    (terminal : TerminalStates activate) : Prop :=
  ∃ T, ExplicitGoalAt state elected declared terminal T

end Stationary

namespace SelfStab

/-- Direction bits are read in the fixed lattice coordinates after interpreting
each particle's private ports. Bits at empty ports do not contribute. -/
def Outgoing (S : Set Node) (mark : Node → ZMod 6 → Bool) (x : Node) (d : ZMod 6) : Prop :=
  x ∈ S ∧ x + dirVec d ∈ S ∧ mark x d = true

/-- R1: the two marks on each occupied edge agree on its orientation. -/
def R1 (S : Set Node) (mark : Node → ZMod 6 → Bool) : Prop :=
  ∀ x ∈ S, ∀ d, x + dirVec d ∈ S →
    (mark x d = true ↔ mark (x + dirVec d) (d + 3) = false)

/-- R2: at most three occupied edges point out of a particle. -/
def R2 (S : Set Node) (mark : Node → ZMod 6 → Bool) : Prop :=
  ∀ x ∈ S, ∃ ports : Finset (ZMod 6), ports.card ≤ 3 ∧
    ∀ d, d ∈ ports ↔ Outgoing S mark x d

/-- R3: the outgoing ports constitute a cyclic interval, possibly empty. -/
def R3 (S : Set Node) (mark : Node → ZMod 6 → Bool) : Prop :=
  ∀ x ∈ S, ∃ (start : ZMod 6) (len : Fin 7), ∀ d,
    Outgoing S mark x d ↔ ∃ i : Fin len.val, d = start + (i.val : ZMod 6)

/-- There is a directed edge from `x` to `y` in the marked configuration: some direction `d` is outgoing from `x` (`Outgoing S mark x d`) and `y` is the neighbour `x + dirVec d` in that direction. -/
def Directed (S : Set Node) (mark : Node → ZMod 6 → Bool) (x y : Node) : Prop :=
  ∃ d, Outgoing S mark x d ∧ y = x + dirVec d

/-- R4: no three occupied nodes form a directed triangle. -/
def R4 (S : Set Node) (mark : Node → ZMod 6 → Bool) : Prop :=
  ∀ x y z, ¬ (Directed S mark x y ∧ Directed S mark y z ∧ Directed S mark z x)

/-- `x` is a sink of the marked configuration: `x ∈ S` and `x` has no outgoing port, i.e. `¬ Outgoing S mark x d` for every direction `d`. -/
def IsSink (S : Set Node) (mark : Node → ZMod 6 → Bool) (x : Node) : Prop :=
  x ∈ S ∧ ∀ d, ¬ Outgoing S mark x d

/-- A silent valid orientation with exactly one sink. The runtime supplies the
enabled predicate on configurations and hence reads actual local rule changes. -/
def GoalAt {Config : Type*} (S : Set Node) (conf : ℕ → Config)
    (mark : Config → Node → ZMod 6 → Bool) (enabled : Config → Node → Prop) (T : ℕ) : Prop :=
  (∀ x ∈ S, ¬ enabled (conf T) x) ∧ (∀ t ≥ T, conf t = conf T) ∧
    R1 S (mark (conf T)) ∧ R2 S (mark (conf T)) ∧ R3 S (mark (conf T)) ∧ R4 S (mark (conf T)) ∧
    ∃! x, IsSink S (mark (conf T)) x

def Goal {Config : Type*} (S : Set Node) (conf : ℕ → Config)
    (mark : Config → Node → ZMod 6 → Bool) (enabled : Config → Node → Prop) : Prop :=
  ∃ T, GoalAt S conf mark enabled T

end SelfStab

/-! ## Goal sanity checks -/

/-- The left node `(0, 0)` of the two-node pair fixture. -/
def west : Node := (0, 0)
/-- The right node `(1, 0)` of the two-node pair fixture. -/
def east : Node := (1, 0)
/-- The two-node fixture support `{west, east}`. -/
def pair : Finset Node := {west, east}

namespace Holes

/-- Sanity check for `Holes.Goal`: the constant single-particle execution `fun _ (_ : Unit) => ⟨east, some west⟩`, with `moved = fun _ => False` (no moves), satisfies the goal, witnessed by `T = 0`, with the sole particle the unique leader. -/
theorem expanded_singleton_succeeds :
    Goal (fun _ (_ : Unit) => ⟨east, some west⟩) (fun _ => False) := by
  refine ⟨0, fun _ _ h => h, (), ?_, ?_⟩
  · intro x hx d hd q hq
    exact (hq (Subsingleton.elim q ())).elim
  · intro q _
    exact Subsingleton.elim q ()

/-- The five contracted particles of the fork fixture, indexed by `p : Fin 5`: particle `p` occupies the single node `![(0, 0), (0, 1), (0, 2), (1, 0), (1, 2)] p` and has no tail (`none`). -/
def fork (p : Fin 5) : Amp :=
  ⟨![((0, 0) : Node), (0, 1), (0, 2), (1, 0), (1, 2)] p, none⟩

/-- The constant execution `fun _ => fork` with `moved = fun _ => False` does not satisfy `Holes.Goal`: although nothing moves, both `fork 3` and `fork 4` are leaders, so `GoalAt` cannot have a unique leader. -/
theorem silent_fork_fails : ¬ Goal (fun _ => fork) (fun _ => False) := by
  have lowerBranch : IsLeader fork 3 := by unfold IsLeader; decide
  have upperBranch : IsLeader fork 4 := by unfold IsLeader; decide
  rintro ⟨_, _, p, _, unique⟩
  exact (by decide : (3 : Fin 5) ≠ 4) ((unique 3 lowerBranch).trans (unique 4 upperBranch).symm)

/-- A two-particle fixture indexed by `p : Bool`. For `p = false` the particle is expanded, with head `east` and tail `west`; for `p = true` it is contracted at `(0, -1)`, with no tail. -/
def tailNeighbour (p : Bool) : Amp :=
  if p then ⟨(0, -1), none⟩ else ⟨east, some west⟩

/-- `tailNeighbour false` is not a leader: its tail endpoint `west` has, in paper direction `2`, the occupied neighbour of `tailNeighbour true`, so `IsLeader` fails at `x = west`, `d = 2`, `q = true`. -/
theorem expanded_tail_neighbour_excludes_leader : ¬ IsLeader tailNeighbour false := by
  intro h
  exact h west (by decide) 2 (by decide) true (by decide) (by decide)

/-- No execution `shape` satisfies `Holes.Goal` when `moved = fun _ => True` at every step: `GoalAt shape (fun _ => True) T` requires `¬ moved T`, which is false at `T` itself. -/
theorem perpetual_moves_fail {ι : Type*} (shape : ℕ → ι → Amp) :
    ¬ Goal shape (fun _ => True) := by
  rintro ⟨T, silent, _⟩
  exact silent T le_rfl trivial

end Holes

namespace Bazzi

/-- The half-turn of the two-node pair fixture: `halfTurn x = (1 - x.1, -x.2)`, the half-turn about the midpoint `(1/2, 0)` of the edge from `west` to `east`, swapping `west` and `east`. -/
def halfTurn (x : Node) : Node := (1 - x.1, -x.2)

/-- `halfTurn` witnesses `StartRotation 2 pair halfTurn`: it is an affine rotation of order `2` (a half-turn) that preserves `pair` and acts freely on it, swapping `west` and `east`. -/
private theorem pair_halfTurn : StartRotation 2 pair halfTurn where
  supportedOrder := Or.inr (Or.inl rfl)
  nonempty := ⟨west, by decide⟩
  affine := by
    refine ⟨3, east, ?_⟩
    funext x
    change halfTurn x = east + rotate60 (rotate60 (rotate60 x))
    simp [halfTurn, east, rotate60, Prod.ext_iff]
    omega
  period := by
    funext x
    change halfTurn (halfTurn x) = x
    simp [halfTurn]
  preserves := by
    intro x hx
    rcases (show x = west ∨ x = east by simpa [pair] using hx) with rfl | rfl <;> decide
  free := by
    intro x hx
    rcases (show x = west ∨ x = east by simpa [pair] using hx) with rfl | rfl
    · exact (by decide : ∀ i j : Fin 2, halfTurn^[i.val] west = halfTurn^[j.val] west → i = j)
    · exact (by decide : ∀ i j : Fin 2, halfTurn^[i.val] east = halfTurn^[j.val] east → i = j)

/-- The symmetricity of `pair` is exactly `2`: `halfTurn` gives `RotSymmetric 2 pair` via `pair_halfTurn`, and any rotation witnessing `RotSymmetric j pair` has its orbit contained in `pair`, so `j ≤ 2` by `StartRotation.card_orbit` and `pair.card = 2`. -/
private theorem pair_order : Symmetricity 2 pair := by
  refine ⟨⟨halfTurn, pair_halfTurn⟩, ?_⟩
  rintro j ⟨g, h⟩
  obtain ⟨x, hx⟩ := h.nonempty
  simpa [show pair.card = 2 by decide] using Finset.card_le_card (h.orbit_subset ⟨x, hx⟩)

/-- For any `k` and rotation `g` with `hk : Symmetricity k pair` and `h : StartRotation k pair g`, the orbit `h.orbit x` of a start node `x : ↥pair` is all of `pair`: symmetricity forces `k = 2`, and `h.orbit x ⊆ pair` with both sides of cardinality `2` gives equality. -/
private theorem pair_orbit {k : ℕ} {g : Node → Node}
    (hk : Symmetricity k pair) (h : StartRotation k pair g) (x : ↥pair) :
    h.orbit x = pair := by
  have htwo := Nat.le_antisymm (pair_order.2 k hk.1) (hk.2 2 pair_order.1)
  apply Finset.eq_of_subset_of_card_le (h.orbit_subset x)
  simp [htwo, show pair.card = 2 by decide]

/-- The midpoint of this edge is not a lattice node, but its half-turn acts freely. -/
theorem pair_both_marked_succeeds :
    Goal pair (fun _ _ => some true) := by
  refine ⟨0, 2, pair_order, halfTurn, pair_halfTurn, ⟨west, by decide⟩, ?_⟩
  intro t ht x hx
  simp [pair_orbit pair_order, hx]

theorem pair_unresolved_fails : ¬ Goal pair (fun _ _ => none) := by
  rintro ⟨T, k, hk, g, rot, x, stable⟩
  have impossible := stable T le_rfl x.val x.property
  simp at impossible

/-- A fixed occupied centre does not provide distinct images for a nontrivial rotation. -/
theorem singleton_has_no_nontrivial_free_rotation (x : Node) {k : ℕ} (hk : 1 < k) :
    ¬ RotSymmetric k {x} := by
  rintro ⟨g, h⟩
  have hcard := Finset.card_le_card (h.orbit_subset ⟨x, Finset.mem_singleton_self x⟩)
  exact (not_le_of_gt hk) (by simpa using hcard)

theorem pair_one_marked_fails :
    ¬ Goal pair (fun _ x => some (decide (x = west))) := by
  rintro ⟨T, k, hk, g, rot, x, stable⟩
  have he : east ∈ pair := by decide
  have wrong := stable T le_rfl east he
  simp [pair_orbit hk, he, show east ≠ west by decide] at wrong

theorem pair_one_candidate_meets_fewer_goal :
    FewerGoal 2 pair (fun _ x => if x = west then some true else none) := by
  refine ⟨0, {west}, ?_, ⟨west, Finset.mem_singleton_self west⟩, by decide, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    decide
  · intro t ht x hx
    by_cases hw : x = west <;> simp [hw]

end Bazzi

namespace Stationary

def fixtureActivate (s : Bool × Bool) (input : Bool) :
    (Bool × Bool) × Option Unit :=
  if s.2 then (s, none) else ((s.1, input), none)

def fixtureTerminal : TerminalStates fixtureActivate where
  terminal := Prod.snd
  absorbs := by
    intro s hs input
    simp [fixtureActivate, hs]

theorem terminal_singleton_succeeds :
    ExplicitGoal (fun _ (_ : Unit) => (true, true)) Prod.fst Prod.fst fixtureTerminal := by
  refine ⟨0, ⟨fun _ _ _ => rfl, (), ?_, ?_⟩, fun _ => rfl⟩
  · intro q
    simp [Subsingleton.elim q ()]
  · intro t q _
    exact ⟨Subsingleton.elim q (), fun _ _ => rfl⟩

theorem quiet_nonterminal_singleton_succeeds_implicitly :
    ImplicitGoal (fun _ (_ : Unit) => (true, false)) Prod.fst Prod.fst := by
  refine ⟨0, fun _ _ _ => rfl, (), ?_, ?_⟩
  · intro q
    simp [Subsingleton.elim q ()]
  · intro t q _
    exact ⟨Subsingleton.elim q (), fun _ _ => rfl⟩

theorem quiet_nonterminal_singleton_fails_explicitly :
    ¬ ExplicitGoal (fun _ (_ : Unit) => (true, false)) Prod.fst Prod.fst fixtureTerminal := by
  rintro ⟨_, _, terminated⟩
  exact Bool.noConfusion (terminated ())

theorem quiet_unresolved_singleton_fails_implicitly :
    ¬ ImplicitGoal (fun _ (_ : Unit) => false) id (fun _ => false) := by
  rintro ⟨_, _, p, output, _⟩
  exact Bool.noConfusion ((output p).mpr rfl)

end Stationary

namespace SelfStab

def finalMark (x : Node) (d : ZMod 6) : Bool :=
  decide (x = west ∧ d = 0)

def repairMark (repaired : Bool) (x : Node) (d : ZMod 6) : Bool :=
  if repaired then finalMark x d else decide ((x = west ∧ d = 0) ∨ (x = east ∧ d = 3))

private theorem outgoing_final (x : Node) (d : ZMod 6) :
    Outgoing (↑pair : Set Node) finalMark x d ↔ x = west ∧ d = 0 := by
  constructor
  · intro h
    simpa [finalMark] using h.2.2
  · rintro ⟨rfl, rfl⟩
    exact ⟨by decide, by decide, by decide⟩

private theorem directed_final {x y : Node}
    (h : Directed (↑pair : Set Node) finalMark x y) : x = west ∧ y = east := by
  obtain ⟨d, hd, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := (outgoing_final x d).mp hd
  exact ⟨rfl, by decide⟩

theorem repaired_pair_succeeds :
    Goal (↑pair : Set Node) (fun t => decide (0 < t)) repairMark
      (fun repaired x => repaired = false ∧ x = east) := by
  refine ⟨1, ?_, ?_, ?_⟩
  · intro x hx
    simp
  · intro t ht
    simp [show 0 < t by omega]
  change R1 (↑pair : Set Node) finalMark ∧ R2 (↑pair : Set Node) finalMark ∧
    R3 (↑pair : Set Node) finalMark ∧ R4 (↑pair : Set Node) finalMark ∧
    ∃! x, IsSink (↑pair : Set Node) finalMark x
  refine ⟨?_, ?_, ?_, ?_, east, ?_, ?_⟩
  · change ∀ x ∈ pair, ∀ d, x + dirVec d ∈ pair →
      (finalMark x d = true ↔ finalMark (x + dirVec d) (d + 3) = false)
    decide
  · intro x hx
    by_cases hw : x = west
    · exact ⟨{0}, by simp, by simp [outgoing_final, hw]⟩
    · exact ⟨∅, by simp, by simp [outgoing_final, hw]⟩
  · intro x hx
    by_cases hw : x = west
    · refine ⟨0, 1, fun d => ?_⟩
      rw [outgoing_final, hw]
      change (west = west ∧ d = 0) ↔ ∃ i : Fin 1, d = 0 + (i.val : ZMod 6)
      constructor
      · rintro ⟨_, rfl⟩
        exact ⟨0, rfl⟩
      · rintro ⟨i, hi⟩
        fin_cases i
        exact ⟨rfl, hi⟩
    · exact ⟨0, 0, by simp [outgoing_final, hw]⟩
  · rintro x y z ⟨xy, yz, _⟩
    exact (by decide : east ≠ west) ((directed_final xy).2.symm.trans (directed_final yz).1)
  · exact ⟨by decide, by simp [outgoing_final, show east ≠ west by decide]⟩
  · intro x hx
    rcases (show x = west ∨ x = east by simpa [pair] using hx.1) with rfl | he
    · exact (hx.2 0 ((outgoing_final west 0).mpr ⟨rfl, rfl⟩)).elim
    · exact he

theorem quiet_unoriented_pair_fails :
    ¬ Goal (↑pair : Set Node) (fun _ => ()) (fun _ _ _ => false) (fun _ _ => False) := by
  rintro ⟨T, _, _, agrees, _⟩
  have h := agrees west (by decide) 0 (by decide)
  exact Bool.noConfusion (h.mpr rfl)

end SelfStab

end MobilityMatters.Survey.LeaderElectionAmoebots.VariantGoals
