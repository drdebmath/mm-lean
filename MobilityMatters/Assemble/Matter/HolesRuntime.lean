module

public import MobilityMatters.Survey.LeaderElectionAmoebots.VariantGoals
public import MobilityMatters.Assemble.Matter.ObjectView

@[expose] public section

/-!
# Runtime for leader election with holes ([Chalopin2026Holes], oblivious, common direction)

Task #2981, Step 2 (Step-1 contract approved 7 Dec 2026, items (1)-(5) and conditions
(a)-(e); reopened 7 Dec 2026 08:14 to add the pairing bit of §2 p. 6 to the view and
replace the earlier no-leak fact). This is an opt-in leaf module: it changes no existing reading. It supplies the
executions on which the accepted goal `VariantGoals.Holes.Goal` (#1376) is read, over
the accepted two-endpoint union view of #144 (`Assemble/Matter/ObjectView.lean`).

## Source readings ([Chalopin2026Holes])

* **Starts with holes, common compass** (§1 p. 6: "a connected system instead of a
  simply connected one"; §2 p. 7: "all particles have a common sense of orientation (i.e.,
  all particles agree on all directions), as shown in Figure 2"; §3 p. 8: "any number of
  particles may initially be expanded"). `Start` admits every finite, nonempty,
  well-formed, exclusive, connected configuration (no simple-connectivity field), with
  any mix of contracted and expanded particles. Finiteness comes from the index type
  `Fin n` of `Solves`. All particles use `compass`, so local and global directions agree.
  Figure 2 numbers directions clockwise; the goal layer converts with
  `Holes.paperDirection d = -d`.
* **Head of an expanded particle** (§3 p. 8: "it assigns its head to be the end occupying
  the lower node if one exists, otherwise ... the rightmost node"). `normalize` makes the
  lower endpoint (smaller second axial coordinate) the head, and on a horizontal edge the
  rightmost one (larger first coordinate). The head/tail choice is a function of the
  occupied pair only: `normalize_eq_of_occupied` (with `normalize_occupied` and
  `normalize_idem`). With the common compass every particle can compute it from its own
  occupied pair, so the labels of the viewer's own slots add no information, and other
  particles' head/tail labels do not enter the view (`holesView_eq_of_local`).
* **N2 two-endpoint view** (§2 p. 6: "the neighbourhood of an expanded particle [is] the
  union of the neighbourhood of the two endpoints"; "a particle p knows whether two
  adjacent nodes in N(p) are occupied by one expanded particle or by two different
  particles"; p. 7: "if p is adjacent to only one endpoint of an expanded particle it does
  not know whether the neighbouring particle is expanded or contracted"; p. 7: a particle
  "detects which of its neighbouring nodes are occupied, whether any of those nodes are
  occupied by an expanded particle"). `holesView b i : HView` has two parts.
  `cells` is the #144 view with no objects and unit memory, stripped of the expanded bit
  and the memory: a slot (a port of `Matter/Ports.lean`) shows `empty` or
  `particle same`, where `same` marks the viewer's own other endpoint. `paired s s'` is
  the pairing bit of p. 6: the two slot targets are distinct nodes held by one particle
  `j ≠ i`, which is then expanded on that edge (`holesView_paired_iff`; seen:
  `pairedDemo_seen`; contracted neighbours: `paired_false_of_contracted`,
  `contractedDemo_unpaired`). No-leak facts: the view depends only on the viewer's body
  and, on its exterior nodes, on occupancy and on "held by one same other particle"
  (`holesView_eq_of_local`); a neighbour with only one endpoint among the viewer's slot
  targets looks the same as a contracted particle on that endpoint
  (`holesView_update_contract`, the one-endpoint sentence of p. 6).
* **N3 contract-then-expand, one atomic move** (§2 p. 7: "it performs at most one
  contraction and at most one expansion, in this order ... a move is assumed to be
  atomic"; "two contract operations: contract to head and contract to tail").
  `Command` = optional contraction (keep head or tail) and optional expansion direction,
  computed from the view of the same configuration and committed in one step by
  `commit`. Exclusion and shape legality are checked at the move (the expansion target
  must be free of every other particle; the vacated endpoint counts as free); an illegal
  command performs nothing. Connectivity is not a guard: it is a correctness requirement
  of `Solves`.
* **Unfair sequential scheduler** (§2 pp. 7-8: "only one particle is active at any step";
  "at each step, some activable particle is activated ... any number of activable
  particles [may be] perpetually ignored"). `UnfairSequential` picks one enabled particle
  at every step and pads by identity only when no particle is enabled. No fairness.
* **Theorem 1, p. 17.** `ClaimHoles`: some oblivious algorithm keeps every configuration
  connected and reaches a configuration with a unique positional leader after which no
  particle moves (`Holes.Goal`).

**Enabled and no-op activations (condition (b)).** `Enabled A b i` holds when the
command of `i` performs a nonempty legal move. The paper calls a particle *activable*
when one of its conditions is enabled (p. 7); this module counts a step only when the
activated particle moves. Runs are thus identified up to activations that change
nothing. That is harmless: `stepBody_of_not_enabled` (such an activation leaves the
configuration unchanged), and `run_prune`, `moved_prune` (deleting such activations from
any activation sequence changes neither the configurations nor `moved`). Declared
deviation: an activation whose command is empty or blocked is not a step of the run here,
while the paper's scheduler may activate an activable particle whose actions change
nothing.

## Status table

| Source | Lean name | Status |
| --- | --- | --- |
| §2 p. 7, Fig. 2 | `compass`, `frame` | DEFINED |
| §3 p. 8 | `normalize`; `normalize_occupied`, `normalize_idem`, `normalize_eq_of_occupied` | DEFINED; PROVED |
| §1 p. 6, §3 p. 8 | `Start` | DEFINED |
| §2 pp. 6-7 | `HCell`, `holesCells`, `SameOther`, `holesPaired`, `HView`, `holesView` | DEFINED |
| §2 pp. 6-7 | `holesView_eq`, `holesView_particle`, `holesView_empty`, `holesView_paired_iff` | PROVED |
| §2 p. 6 (no leak) | `holesView_eq_of_local`, `holesView_update_contract` | PROVED |
| §2 p. 6 (pairing bit) | `pairedDemo_seen`, `paired_false_of_contracted`, `contractedDemo_unpaired` | PROVED |
| §2 p. 6 | `exterior`; `exterior_card_contracted` (6), `exterior_card_expanded` (8) | DEFINED; PROVED |
| §2 p. 7 | `Command`, `Algorithm`, `commit`, `performed`, `stepBody` | DEFINED |
| — | `stepBody_valid`, `run_valid` (well formed, exclusive, normalized) | PROVED |
| §2 pp. 7-8 | `Enabled`, `run`, `UnfairSequential`, `moved` | DEFINED |
| review of #1376 | `body_const_of_not_moved`, `moved_iff_actor`, `moved_iff_performed`, `roundtrip_commit`, `roundtrip_moved` | PROVED |
| condition (b) | `stepBody_of_not_enabled`, `run_prune`, `moved_prune` | PROVED |
| — | `unfairSequential_exists` | PROVED |
| Theorem 1 p. 17 | `Solves`, `ClaimHoles` | STATED ONLY (no row booked) |
| sanity | `connected_of_two`, `silent_solves_singleton`, `silent_fails_vertical_pair`, `roundtrip_fails_expanded_singleton`, `verticalPair_start`, `expandedSingleton_start` | PROVED |
-/

namespace MobilityMatters.Assemble.Matter.HolesRuntime

open MobilityMatters.Matter
open MobilityMatters.Matter.Ports
open MobilityMatters.Survey.LeaderElectionAmoebots.VariantGoals

/-! ## (1) Starts and frame -/

/-- The common compass: local label `d` is global direction `d`. -/
def compass : LocalOrientation := ⟨0, false⟩

/-- Every particle uses the common compass throughout. -/
def frame (ι : Type*) : ι → LocalOrientation := fun _ => compass

@[simp] theorem compass_toGlobal (d : ZMod 6) : compass.toGlobal d = d := by
  simp [compass, LocalOrientation.toGlobal]

/-- The head of an expanded particle is its lower endpoint, or its rightmost endpoint on a
horizontal edge (§3 p. 8). -/
def normalize (a : Amp) : Amp :=
  match a.tail with
  | none => a
  | some t => if t.2 < a.head.2 ∨ (t.2 = a.head.2 ∧ a.head.1 < t.1) then ⟨t, some a.head⟩ else a

theorem normalize_contracted (h : Node) : normalize ⟨h, none⟩ = ⟨h, none⟩ := rfl

theorem normalize_swap (h t : Node) (hc : t.2 < h.2 ∨ (t.2 = h.2 ∧ h.1 < t.1)) :
    normalize ⟨h, some t⟩ = ⟨t, some h⟩ := by
  simp only [normalize]
  rw [ite_eq_left hc]

theorem normalize_keep (h t : Node) (hc : ¬ (t.2 < h.2 ∨ (t.2 = h.2 ∧ h.1 < t.1))) :
    normalize ⟨h, some t⟩ = ⟨h, some t⟩ := by
  simp only [normalize]
  rw [ite_eq_right hc]

theorem normalize_occupied (a : Amp) : (normalize a).occupied = a.occupied := by
  rcases a with ⟨h, _ | t⟩
  · rfl
  · by_cases hc : t.2 < h.2 ∨ (t.2 = h.2 ∧ h.1 < t.1)
    · rw [normalize_swap h t hc]
      simp [Amp.occupied, Finset.pair_comm]
    · rw [normalize_keep h t hc]

theorem normalize_idem (a : Amp) : normalize (normalize a) = normalize a := by
  rcases a with ⟨h, _ | t⟩
  · rfl
  · by_cases hc : t.2 < h.2 ∨ (t.2 = h.2 ∧ h.1 < t.1)
    · have hc' : ¬ (h.2 < t.2 ∨ (h.2 = t.2 ∧ t.1 < h.1)) := by omega
      rw [normalize_swap h t hc, normalize_keep t h hc']
    · rw [normalize_keep h t hc, normalize_keep h t hc]

theorem normalize_wellFormed {a : Amp} (ha : a.WellFormed) : (normalize a).WellFormed := by
  rcases a with ⟨h, _ | t⟩
  · exact ha
  · by_cases hc : t.2 < h.2 ∨ (t.2 = h.2 ∧ h.1 < t.1)
    · rw [normalize_swap h t hc]
      have hadj : lattice.Adj h t := ha
      exact hadj.symm
    · rw [normalize_keep h t hc]
      exact ha

private theorem occ_some (h t : Node) : (⟨h, some t⟩ : Amp).occupied = {h, t} := rfl
private theorem occ_none (h : Node) : (⟨h, none⟩ : Amp).occupied = {h} := rfl

/-- The head/tail choice depends only on the occupied nodes (condition (c)). -/
theorem normalize_eq_of_occupied {a a' : Amp} (ha : a.WellFormed) (ha' : a'.WellFormed)
    (hocc : a.occupied = a'.occupied) : normalize a = normalize a' := by
  rcases a with ⟨x, _ | y⟩ <;> rcases a' with ⟨x', _ | y'⟩
  · rw [occ_none, occ_none, Finset.singleton_inj] at hocc
    subst hocc; rfl
  · exfalso
    rw [occ_none, occ_some] at hocc
    have hadj : lattice.Adj x' y' := ha'
    have h1 : x' ∈ ({x} : Finset Node) := by rw [hocc]; simp
    have h2 : y' ∈ ({x} : Finset Node) := by rw [hocc]; simp
    rw [Finset.mem_singleton] at h1 h2
    exact lattice.ne_of_adj hadj (h1.trans h2.symm)
  · exfalso
    rw [occ_none, occ_some] at hocc
    have hadj : lattice.Adj x y := ha
    have h1 : x ∈ ({x'} : Finset Node) := by rw [← hocc]; simp
    have h2 : y ∈ ({x'} : Finset Node) := by rw [← hocc]; simp
    rw [Finset.mem_singleton] at h1 h2
    exact lattice.ne_of_adj hadj (h1.trans h2.symm)
  · rw [occ_some, occ_some] at hocc
    have hadj : lattice.Adj x y := ha
    have hadj' : lattice.Adj x' y' := ha'
    have hxy : x ≠ y := lattice.ne_of_adj hadj
    have hxy' : x' ≠ y' := lattice.ne_of_adj hadj'
    have hx : x ∈ ({x', y'} : Finset Node) := by rw [← hocc]; simp
    have hy : y ∈ ({x', y'} : Finset Node) := by rw [← hocc]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact absurd (hx.trans hy.symm) hxy
    · subst hx; subst hy; rfl
    · subst hx; subst hy
      have hne : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
        by_contra hc
        push Not at hc
        exact hxy (Prod.ext hc.1 hc.2)
      by_cases hc : y.2 < x.2 ∨ (y.2 = x.2 ∧ x.1 < y.1)
      · have hc' : ¬ (x.2 < y.2 ∨ (x.2 = y.2 ∧ y.1 < x.1)) := by omega
        rw [normalize_swap x y hc, normalize_keep y x hc']
      · have hc' : x.2 < y.2 ∨ (x.2 = y.2 ∧ y.1 < x.1) := by omega
        rw [normalize_keep x y hc, normalize_swap y x hc']
    · exact absurd (hx.trans hy.symm) hxy

/-- Admissible starts: finite (through `Fin n` in `Solves`), nonempty, well formed,
exclusive, normalized and connected; holes and expanded particles are allowed. There are
no registers or messages: the particles are oblivious. -/
structure Start {ι : Type*} (b : ι → Amp) : Prop where
  nonempty : Nonempty ι
  wellFormed : ∀ i, (b i).WellFormed
  exclusive : Exclusive b
  /-- The head is the lower (or rightmost) endpoint (§3 p. 8). Harmless: the head is a
  function of the occupied pair (`normalize_eq_of_occupied`), so this fixes labels only. -/
  normalized : ∀ i, normalize (b i) = b i
  connected : ConnectedShape (occupiedNodes b)

/-! ## (2) The two-endpoint view (N2), reusing #144 -/

/-- What a slot shows: an empty node, or a particle node with the same-particle bit. -/
inductive HCell where
  | empty
  | particle (same : Bool)
  deriving DecidableEq

/-- Forget the expanded bit and the memory of a #144 cell. No objects occur here. -/
def strip : ObjectView.Cell Unit → HCell
  | .empty => .empty
  | .object => .empty
  | .particle same _ _ => .particle same

/-- The occupancy cells of particle `i`: the #144 union view with no objects, unit memory
and the common compass, stripped to occupancy and the viewer's own same-particle bit. -/
noncomputable def holesCells {ι : Type*} (b : ι → Amp) (i : ι) : Slot → Option HCell :=
  fun s => (ObjectView.view ∅ (frame ι) ⟨b, fun _ => ()⟩ i s).map strip

/-- Two nodes are occupied by one and the same particle other than the viewer. -/
def SameOther {ι : Type*} (b : ι → Amp) (i : ι) (x x' : Node) : Prop :=
  ∃ j, j ≠ i ∧ x ∈ (b j).occupied ∧ x' ∈ (b j).occupied

open Classical in
/-- The pairing bit of §2 p. 6: slots `s`, `s'` end in two distinct nodes occupied by one
particle `j ≠ i` (so `j` is expanded on that edge). -/
noncomputable def holesPaired {ι : Type*} (b : ι → Amp) (i : ι) (s s' : Slot) : Bool :=
  decide (∃ x x', target (b i) compass s = some x ∧ target (b i) compass s' = some x' ∧
    x ≠ x' ∧ SameOther b i x x')

/-- What a particle sees (N2): per slot, an empty node or a particle node with the
viewer's own same-particle bit; and for each pair of slots, whether their two nodes are
occupied by one expanded neighbour. -/
structure HView where
  cells : Slot → Option HCell
  paired : Slot → Slot → Bool

theorem HView.ext' {v w : HView} (h1 : v.cells = w.cells) (h2 : v.paired = w.paired) :
    v = w := by
  cases v; cases w; cases h1; cases h2; rfl

/-- The view of particle `i`. -/
noncomputable def holesView {ι : Type*} (b : ι → Amp) (i : ι) : HView :=
  ⟨holesCells b i, holesPaired b i⟩

@[simp] theorem target_head (a : Amp) (d : ZMod 6) :
    target a compass (false, d) = some (a.head + dirVec d) := by
  simp [target, origin]

@[simp] theorem target_tail (a : Amp) (d : ZMod 6) :
    target a compass (true, d) = a.tail.map (· + dirVec d) := by
  simp [target, origin]

/-- The exterior nodes seen through the slots: slot targets outside the particle. -/
def exterior (a : Amp) : Finset Node :=
  ((Finset.univ : Finset Slot).biUnion fun s => (target a compass s).toFinset).filter
    (· ∉ a.occupied)

theorem mem_exterior {a : Amp} {y : Node} :
    y ∈ exterior a ↔ (∃ s, target a compass s = some y) ∧ y ∉ a.occupied := by
  simp only [exterior, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Option.mem_toFinset, Option.mem_def]

section View
variable {ι : Type*}

open Classical in
/-- The cells read only the occupied set and the viewer's own body. -/
theorem holesView_eq {b : ι → Amp} (hex : Exclusive b) (i : ι) (s : Slot) :
    (holesView b i).cells s = (target (b i) compass s).map (fun x =>
      if x ∈ occupiedNodes b then HCell.particle (decide (x ∈ (b i).occupied))
      else HCell.empty) := by
  simp only [holesView, holesCells, ObjectView.view, frame, Option.map_map]
  cases target (b i) compass s with
  | none => rfl
  | some x =>
    simp only [Option.map_some, Function.comp]
    by_cases hx : ∃ j, x ∈ (b j).occupied
    · obtain ⟨j, hj⟩ := hx
      rw [ObjectView.cellAt_of_mem (c := ⟨b, fun _ => ()⟩) hex i hj]
      have hmem : x ∈ occupiedNodes b := ⟨j, hj⟩
      simp [strip, hmem]
    · have hx' : ∀ j, x ∉ (b j).occupied := fun j hj => hx ⟨j, hj⟩
      rw [ObjectView.cellAt_empty (c := ⟨b, fun _ => ()⟩) i hx' (Set.notMem_empty x)]
      have hmem : x ∉ occupiedNodes b := fun ⟨j, hj⟩ => hx' j hj
      simp [strip, hmem]

/-- The same-particle bit of a slot ending in particle `j` is set exactly when `j` is the
viewer (from `ObjectView.sameBit_iff`). -/
theorem holesView_particle [DecidableEq ι] {b : ι → Amp} (hex : Exclusive b) {i j : ι}
    {s : Slot} {x : Node} (hs : target (b i) compass s = some x) (hx : x ∈ (b j).occupied) :
    (holesView b i).cells s = some (.particle (decide (j = i))) := by
  classical
  rw [holesView_eq hex, hs, Option.map_some]
  have hmem : x ∈ occupiedNodes b := ⟨j, hx⟩
  rw [ite_eq_left hmem]
  have hd : decide (x ∈ (b i).occupied) = decide (j = i) :=
    decide_eq_decide.mpr (ObjectView.sameBit_iff hex hx)
  rw [hd]

/-- An unoccupied target shows `empty`. -/
theorem holesView_empty {b : ι → Amp} (hex : Exclusive b) {i : ι} {s : Slot} {x : Node}
    (hs : target (b i) compass s = some x) (hx : ∀ j, x ∉ (b j).occupied) :
    (holesView b i).cells s = some .empty := by
  classical
  rw [holesView_eq hex, hs, Option.map_some]
  have hmem : x ∉ occupiedNodes b := fun ⟨j, hj⟩ => hx j hj
  rw [ite_eq_right hmem]

/-- The pairing bit (§2 p. 6). -/
theorem holesView_paired_iff {b : ι → Amp} {i : ι} {s s' : Slot} :
    (holesView b i).paired s s' = true ↔ ∃ x x', target (b i) compass s = some x ∧
      target (b i) compass s' = some x' ∧ x ≠ x' ∧ SameOther b i x x' := by
  classical
  simp only [holesView, holesPaired, decide_eq_true_iff]

/-- **No leak (a).** The view depends only on the viewer's own body and, on its exterior
nodes, on occupancy and on the relation "occupied by one same other particle". -/
theorem holesView_eq_of_local {b b' : ι → Amp} (hex : Exclusive b) (hex' : Exclusive b')
    {i : ι} (hi : b i = b' i)
    (hocc : ∀ x ∈ exterior (b i), x ∈ occupiedNodes b ↔ x ∈ occupiedNodes b')
    (hsame : ∀ x ∈ exterior (b i), ∀ x' ∈ exterior (b i),
      SameOther b i x x' ↔ SameOther b' i x x') :
    holesView b i = holesView b' i := by
  have own : ∀ {c : ι → Amp}, Exclusive c → ∀ {x x' : Node}, x ∈ (c i).occupied →
      ¬ SameOther c i x x' := by
    rintro c hc x x' hx ⟨j, hj, hxj, -⟩
    exact Finset.disjoint_left.mp (hc i j (Ne.symm hj)) hx hxj
  have own' : ∀ {c : ι → Amp}, Exclusive c → ∀ {x x' : Node}, x' ∈ (c i).occupied →
      ¬ SameOther c i x x' := by
    rintro c hc x x' hx ⟨j, hj, -, hxj⟩
    exact Finset.disjoint_left.mp (hc i j (Ne.symm hj)) hx hxj
  have hS : ∀ x x' s s', target (b i) compass s = some x → target (b i) compass s' = some x' →
      (SameOther b i x x' ↔ SameOther b' i x x') := by
    intro x x' s s' hs hs'
    by_cases hx : x ∈ (b i).occupied
    · exact iff_of_false (own hex hx) (own hex' (by rw [← hi]; exact hx))
    by_cases hx' : x' ∈ (b i).occupied
    · exact iff_of_false (own' hex hx') (own' hex' (by rw [← hi]; exact hx'))
    exact hsame x (mem_exterior.mpr ⟨⟨s, hs⟩, hx⟩) x' (mem_exterior.mpr ⟨⟨s', hs'⟩, hx'⟩)
  refine HView.ext' ?_ ?_
  · funext s
    rw [holesView_eq hex, holesView_eq hex', ← hi]
    cases hs : target (b i) compass s with
    | none => rfl
    | some x =>
      simp only [Option.map_some]
      by_cases hx : x ∈ (b i).occupied
      · have h1 : x ∈ occupiedNodes b := ⟨i, hx⟩
        have h2 : x ∈ occupiedNodes b' := ⟨i, by rw [← hi]; exact hx⟩
        simp [h1, h2]
      · have ho := hocc x (mem_exterior.mpr ⟨⟨s, hs⟩, hx⟩)
        by_cases h1 : x ∈ occupiedNodes b
        · simp [h1, ho.mp h1]
        · simp [h1, mt ho.mpr h1]
  · funext s s'
    apply Bool.eq_iff_iff.mpr
    rw [holesView_paired_iff, holesView_paired_iff, ← hi]
    constructor
    · rintro ⟨x, x', hs, hs', hne, h⟩
      exact ⟨x, x', hs, hs', hne, (hS x x' s s' hs hs').mp h⟩
    · rintro ⟨x, x', hs, hs', hne, h⟩
      exact ⟨x, x', hs, hs', hne, (hS x x' s s' hs hs').mpr h⟩

/-- **No leak (b), the one-endpoint case of §2 p. 6.** If an endpoint `f` of a neighbour
`j` is not among the viewer's slot targets, the view does not change when `j` is replaced
by a contracted particle on its other endpoint `e`. -/
theorem holesView_update_contract [DecidableEq ι] {b : ι → Amp} (hex : Exclusive b)
    {i j : ι} (hij : j ≠ i) {e f : Node} (hbj : (b j).occupied = {e, f})
    (hf : ∀ s, target (b i) compass s ≠ some f) :
    holesView (Function.update b j ⟨e, none⟩) i = holesView b i := by
  have hsub : ∀ k, (Function.update b j ⟨e, none⟩ k).occupied ⊆ (b k).occupied := by
    intro k
    by_cases hk : k = j
    · subst hk
      rw [Function.update_self, hbj]
      intro y hy
      simp only [Amp.occupied, Finset.mem_singleton] at hy
      simp [hy]
    · rw [Function.update_of_ne hk]
  have hex' : Exclusive (Function.update b j ⟨e, none⟩) := fun k l hkl =>
    Disjoint.mono (hsub k) (hsub l) (hex k l hkl)
  have hi : Function.update b j ⟨e, none⟩ i = b i := Function.update_of_ne (Ne.symm hij) _ _
  have hxf : ∀ x ∈ exterior (Function.update b j ⟨e, none⟩ i), x ≠ f := by
    rintro x hx rfl
    rw [hi] at hx
    obtain ⟨⟨s, hs⟩, -⟩ := mem_exterior.mp hx
    exact hf s hs
  have back : ∀ k x, x ≠ f → x ∈ (b k).occupied →
      x ∈ (Function.update b j ⟨e, none⟩ k).occupied := by
    intro k x hx hk
    by_cases hkj : k = j
    · subst hkj
      rw [hbj, Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Function.update_self]
      simp [Amp.occupied, hk.resolve_right hx]
    · rwa [Function.update_of_ne hkj]
  refine holesView_eq_of_local hex' hex hi (fun x hx => ?_) (fun x hx x' hx' => ?_)
  · constructor
    · rintro ⟨k, hk⟩; exact ⟨k, hsub k hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k, back k x (hxf x hx) hk⟩
  · constructor
    · rintro ⟨k, hk, h1, h2⟩; exact ⟨k, hk, hsub k h1, hsub k h2⟩
    · rintro ⟨k, hk, h1, h2⟩
      exact ⟨k, hk, back k x (hxf x hx) h1, back k x' (hxf x' hx') h2⟩

/-- Contracted neighbours are never paired. -/
theorem paired_false_of_contracted {b : ι → Amp} {i : ι}
    (h : ∀ j, j ≠ i → (b j).tail = none) (s s' : Slot) :
    (holesView b i).paired s s' = false := by
  apply Bool.eq_false_iff.mpr
  intro hp
  obtain ⟨x, x', -, -, hne, j, hj, hx, hx'⟩ := holesView_paired_iff.mp hp
  have ht := h j hj
  simp only [Amp.occupied, ht, Finset.mem_singleton] at hx hx'
  exact hne (hx.trans hx'.symm)

end View

/-- A contracted viewer at the origin, next to both endpoints of an expanded neighbour on
the edge `(1,0)`-`(0,1)`. -/
def pairedDemo : Fin 2 → Amp := ![⟨(0, 0), none⟩, ⟨(1, 0), some (0, 1)⟩]

/-- Positive check: the viewer sees that its slots `0` and `1` end in one particle. -/
theorem pairedDemo_seen : (holesView pairedDemo 0).paired (false, 0) (false, 1) = true := by
  rw [holesView_paired_iff]
  refine ⟨(1, 0), (0, 1), by simp [pairedDemo, dirVec], by simp [pairedDemo, dirVec],
    by decide, 1, by decide, ?_, ?_⟩ <;> simp [pairedDemo, Amp.occupied]

/-- The same two nodes held by two contracted particles. -/
def contractedDemo : Fin 3 → Amp := ![⟨(0, 0), none⟩, ⟨(1, 0), none⟩, ⟨(0, 1), none⟩]

/-- Negative check: two adjacent contracted neighbours are not paired. -/
theorem contractedDemo_unpaired :
    (holesView contractedDemo 0).paired (false, 0) (false, 1) = false :=
  paired_false_of_contracted (fun j hj => by fin_cases j <;> simp_all [contractedDemo]) _ _

/-- A contracted particle sees six distinct exterior nodes. -/
theorem exterior_card_contracted (a : Amp) (ha : a.tail = none) : (exterior a).card = 6 := by
  have he : exterior a = Finset.univ.image (fun d => a.head + dirVec d) := by
    ext y
    rw [mem_exterior, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨_ | _, d⟩, hs⟩, -⟩
      · exact ⟨d, Finset.mem_univ _, by simpa using hs⟩
      · simp [ha] at hs
    · rintro ⟨d, -, rfl⟩
      refine ⟨⟨(false, d), by simp⟩, ?_⟩
      rcases a with ⟨h, tl⟩
      simp only at ha
      subst ha
      rw [occ_none, Finset.mem_singleton]
      simpa using neighbour_ne_self h compass d
  rw [he, Finset.card_image_of_injective _ (fun d e hde => dirVec_injective (add_left_cancel hde))]
  simp [ZMod.card]

/-- The exterior of an expanded particle with head `0` and tail `dirVec d0`. -/
def ringS (d0 : ZMod 6) : Finset Node :=
  ((Finset.univ.image dirVec) ∪ Finset.univ.image (fun e => dirVec d0 + dirVec e)).filter
    (fun z => z ≠ 0 ∧ z ≠ dirVec d0)

theorem ringS_card : ∀ d0 : ZMod 6, (ringS d0).card = 8 := by decide

/-- A well-formed expanded particle sees eight distinct exterior nodes. -/
theorem exterior_card_expanded (a : Amp) (ha : a.WellFormed) (hexp : a.expanded) :
    (exterior a).card = 8 := by
  rcases a with ⟨h, tl⟩
  obtain ⟨t, ht⟩ := hexp
  simp only at ht
  subst ht
  have hadj : lattice.Adj h t := ha
  obtain ⟨d0, rfl⟩ := hadj
  have he : exterior ⟨h, some (h + dirVec d0)⟩ = (ringS d0).image (h + ·) := by
    ext y
    rw [mem_exterior, Finset.mem_image, occ_some]
    constructor
    · rintro ⟨⟨⟨_ | _, d⟩, hs⟩, hy⟩
      · simp only [target_head, Option.some.injEq] at hs
        subst hs
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        refine ⟨dirVec d, ?_, rfl⟩
        simp only [ringS, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and]
        refine ⟨Or.inl ⟨d, rfl⟩, fun hz => hy.1 ?_, fun hz => hy.2 ?_⟩
        · rw [hz, add_zero]
        · rw [hz]
      · simp only [target_tail, Option.map_some, Option.some.injEq] at hs
        subst hs
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        refine ⟨dirVec d0 + dirVec d, ?_, by rw [add_assoc]⟩
        simp only [ringS, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and]
        refine ⟨Or.inr ⟨d, rfl⟩, fun hz => hy.1 ?_, fun hz => hy.2 ?_⟩
        · rw [add_assoc, hz, add_zero]
        · rw [add_assoc, hz]
    · rintro ⟨z, hz, rfl⟩
      simp only [ringS, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and] at hz
      obtain ⟨hz | hz, hz0, hzd⟩ := hz
      · obtain ⟨e, rfl⟩ := hz
        refine ⟨⟨(false, e), by simp⟩, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun hc => hz0 ?_, fun hc => hzd (add_left_cancel hc)⟩
        exact add_left_cancel (hc.trans (add_zero h).symm)
      · obtain ⟨e, rfl⟩ := hz
        refine ⟨⟨(true, e), by simp [add_assoc]⟩, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun hc => hz0 ?_, fun hc => hzd (add_left_cancel hc)⟩
        exact add_left_cancel (hc.trans (add_zero h).symm)
  rw [he, Finset.card_image_of_injective _ (add_right_injective h), ringS_card]

/-! ## (3) Contract-then-expand, one atomic commit (N3) -/

/-- A command: an optional contraction (`some true` keeps the head, `some false` keeps the
tail), then an optional expansion direction from the retained node. -/
structure Command where
  contract : Option Bool
  expand : Option (ZMod 6)

/-- A deterministic oblivious algorithm: the command is a function of the view (cells and
pairing bits). -/
abbrev Algorithm := HView → Command

/-- The body after the optional contraction; a no-op on a contracted body. -/
def afterContract (a : Amp) : Option Bool → Amp
  | none => a
  | some keepHead =>
    match a.tail with
    | none => a
    | some t => if keepHead then ⟨a.head, none⟩ else ⟨t, none⟩

theorem afterContract_occupied (a : Amp) (c : Option Bool) :
    (afterContract a c).occupied ⊆ a.occupied := by
  rcases c with _ | k
  · exact subset_rfl
  · rcases a with ⟨h, _ | t⟩
    · exact subset_rfl
    · cases k <;> simp [afterContract]

theorem afterContract_wellFormed {a : Amp} (ha : a.WellFormed) (c : Option Bool) :
    (afterContract a c).WellFormed := by
  rcases c with _ | k
  · exact ha
  · rcases a with ⟨h, _ | t⟩
    · exact ha
    · cases k <;> exact trivial

/-- The expanded body from the head of `a` in direction `d`. -/
def expandBody (a : Amp) (d : ZMod 6) : Amp := ⟨a.head, some (a.head + dirVec d)⟩

/-- An expansion is legal when the body is contracted and the target is free of every
other particle (the viewer's vacated endpoint counts as free). -/
def ExpandLegal {ι : Type*} (b : ι → Amp) (i : ι) (a : Amp) (d : ZMod 6) : Prop :=
  a.tail = none ∧ ∀ j, j ≠ i → a.head + dirVec d ∉ (b j).occupied

open Classical in
/-- The atomic commit of a command; `none` means the command is illegal and nothing is
performed. -/
noncomputable def commit {ι : Type*} (b : ι → Amp) (i : ι) (cmd : Command) : Option Amp :=
  match cmd.expand with
  | none => some (normalize (afterContract (b i) cmd.contract))
  | some d =>
    if ExpandLegal b i (afterContract (b i) cmd.contract) d then
      some (normalize (expandBody (afterContract (b i) cmd.contract) d))
    else none

/-- The command performed a nonempty move: it is legal and it contracts an expanded body
or expands. -/
noncomputable def performed {ι : Type*} (b : ι → Amp) (i : ι) (cmd : Command) : Bool :=
  (commit b i cmd).isSome && ((cmd.contract.isSome && (b i).tail.isSome) || cmd.expand.isSome)

/-- A particle is enabled when its command performs a nonempty move. -/
def Enabled {ι : Type*} (A : Algorithm) (b : ι → Amp) (i : ι) : Prop :=
  performed b i (A (holesView b i)) = true

noncomputable instance {ι : Type*} (A : Algorithm) (b : ι → Amp) (i : ι) : Decidable (Enabled A b i) :=
  inferInstanceAs (Decidable (_ = true))

/-- One activation of particle `i`. -/
noncomputable def stepBody {ι : Type*} [DecidableEq ι] (A : Algorithm) (b : ι → Amp) (i : ι) :
    ι → Amp :=
  if Enabled A b i then
    match commit b i (A (holesView b i)) with
    | some a' => Function.update b i a'
    | none => b
  else b

/-- Condition (b): an activation that performs nothing leaves the configuration unchanged. -/
theorem stepBody_of_not_enabled {ι : Type*} [DecidableEq ι] {A : Algorithm} {b : ι → Amp}
    {i : ι} (h : ¬ Enabled A b i) : stepBody A b i = b := by
  simp only [stepBody, ite_eq_right h]

/-- The physical validity carried along runs. -/
def Valid {ι : Type*} (b : ι → Amp) : Prop :=
  (∀ i, (b i).WellFormed) ∧ Exclusive b ∧ ∀ i, normalize (b i) = b i

theorem Start.valid {ι : Type*} {b : ι → Amp} (h : Start b) : Valid b :=
  ⟨h.wellFormed, h.exclusive, h.normalized⟩

theorem commit_spec {ι : Type*} {b : ι → Amp} (hv : Valid b) {i : ι} {cmd : Command}
    {a' : Amp} (h : commit b i cmd = some a') :
    a'.WellFormed ∧ normalize a' = a' ∧
      ∀ x ∈ a'.occupied, x ∈ (b i).occupied ∨ ∀ j, j ≠ i → x ∉ (b j).occupied := by
  classical
  have hwf1 := afterContract_wellFormed (hv.1 i) cmd.contract
  have hsub := afterContract_occupied (b i) cmd.contract
  cases hE : cmd.expand with
  | none =>
    simp only [commit, hE, Option.some.injEq] at h
    subst h
    refine ⟨normalize_wellFormed hwf1, normalize_idem _, fun x hx => Or.inl (hsub ?_)⟩
    rwa [normalize_occupied] at hx
  | some d =>
    simp only [commit, hE] at h
    split_ifs at h with hL
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨normalize_wellFormed ⟨d, rfl⟩, normalize_idem _, fun x hx => ?_⟩
    rw [normalize_occupied, expandBody, occ_some, Finset.mem_insert,
      Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Or.inl (hsub (Amp.mem_occupied_head _))
    · exact Or.inr hL.2

theorem valid_update {ι : Type*} [DecidableEq ι] {b : ι → Amp} (hv : Valid b) {i : ι}
    {a' : Amp} (hwf : a'.WellFormed) (hn : normalize a' = a')
    (hocc : ∀ x ∈ a'.occupied, x ∈ (b i).occupied ∨ ∀ j, j ≠ i → x ∉ (b j).occupied) :
    Valid (Function.update b i a') := by
  refine ⟨fun j => ?_, fun j k hjk => ?_, fun j => ?_⟩
  · by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact hwf
    · rw [Function.update_of_ne hj]; exact hv.1 j
  · have key : ∀ k, k ≠ i → Disjoint a'.occupied (b k).occupied := by
      intro k hk
      rw [Finset.disjoint_left]
      intro x hx hxk
      rcases hocc x hx with h | h
      · exact Finset.disjoint_left.mp (hv.2.1 i k (Ne.symm hk)) h hxk
      · exact h k hk hxk
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_of_ne (Ne.symm hjk)]
      exact key k (Ne.symm hjk)
    · by_cases hk : k = i
      · subst hk
        rw [Function.update_self, Function.update_of_ne hj]
        exact (key j hj).symm
      · rw [Function.update_of_ne hj, Function.update_of_ne hk]
        exact hv.2.1 j k hjk
  · by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact hn
    · rw [Function.update_of_ne hj]; exact hv.2.2 j

/-- Validity is preserved by an activation. -/
theorem stepBody_valid {ι : Type*} [DecidableEq ι] {A : Algorithm} {b : ι → Amp}
    (hv : Valid b) (i : ι) : Valid (stepBody A b i) := by
  unfold stepBody
  split_ifs
  · cases hc : commit b i (A (holesView b i)) with
    | none => exact hv
    | some a' =>
      obtain ⟨h1, h2, h3⟩ := commit_spec hv hc
      exact valid_update hv h1 h2 h3
  · exact hv

/-! ## (4) Unfair sequential scheduler -/

/-- The run under an activation sequence: `none` pads by identity, `some i` activates `i`. -/
noncomputable def run {ι : Type*} [DecidableEq ι] (A : Algorithm) (b0 : ι → Amp)
    (actor : ℕ → Option ι) : ℕ → ι → Amp
  | 0 => b0
  | t + 1 =>
    match actor t with
    | none => run A b0 actor t
    | some i => stepBody A (run A b0 actor t) i

section Sched
variable {ι : Type*} [DecidableEq ι]

theorem run_succ_none {A : Algorithm} {b0 : ι → Amp} {actor : ℕ → Option ι} {t : ℕ}
    (h : actor t = none) : run A b0 actor (t + 1) = run A b0 actor t := by
  simp only [run, h]

theorem run_succ_some {A : Algorithm} {b0 : ι → Amp} {actor : ℕ → Option ι} {t : ℕ} {i : ι}
    (h : actor t = some i) : run A b0 actor (t + 1) = stepBody A (run A b0 actor t) i := by
  simp only [run, h]

theorem run_valid {A : Algorithm} {b0 : ι → Amp} (hv : Valid b0) (actor : ℕ → Option ι) :
    ∀ t, Valid (run A b0 actor t)
  | 0 => hv
  | t + 1 => by
    cases h : actor t with
    | none => rw [run_succ_none h]; exact run_valid hv actor t
    | some i => rw [run_succ_some h]; exact stepBody_valid (run_valid hv actor t) i

/-- The unfair sequential scheduler: exactly one enabled particle acts at every nonfinal
step; identity padding only when no particle is enabled. No fairness. -/
structure UnfairSequential (A : Algorithm) (b0 : ι → Amp) (actor : ℕ → Option ι) : Prop where
  picks : ∀ t i, actor t = some i → Enabled A (run A b0 actor t) i
  pads : ∀ t, actor t = none → ∀ i, ¬ Enabled A (run A b0 actor t) i

/-- A move is performed from step `t` to `t + 1`. -/
def moved (A : Algorithm) (b0 : ι → Amp) (actor : ℕ → Option ι) (t : ℕ) : Prop :=
  ∃ i, actor t = some i ∧ Enabled A (run A b0 actor t) i

/-- The configuration is constant when no move is performed (for every activation
sequence). -/
theorem body_const_of_not_moved {A : Algorithm} {b0 : ι → Amp} {actor : ℕ → Option ι}
    {t : ℕ} (h : ¬ moved A b0 actor t) : run A b0 actor (t + 1) = run A b0 actor t := by
  cases ha : actor t with
  | none => exact run_succ_none ha
  | some i =>
    rw [run_succ_some ha]
    exact stepBody_of_not_enabled (fun hE => h ⟨i, ha, hE⟩)

/-- `moved` is the performance of the activated particle's command. -/
theorem moved_iff_performed {A : Algorithm} {b0 : ι → Amp} {actor : ℕ → Option ι} {t : ℕ} :
    moved A b0 actor t ↔ ∃ i, actor t = some i ∧
      performed (run A b0 actor t) i (A (holesView (run A b0 actor t) i)) = true :=
  Iff.rfl

/-- Under the unfair sequential scheduler a move is performed exactly at non-padded steps. -/
theorem moved_iff_actor {A : Algorithm} {b0 : ι → Amp} {actor : ℕ → Option ι}
    (hs : UnfairSequential A b0 actor) (t : ℕ) : moved A b0 actor t ↔ actor t ≠ none := by
  constructor
  · rintro ⟨i, hi, -⟩; rw [hi]; exact Option.some_ne_none i
  · intro h
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp h
    exact ⟨i, hi, hs.picks t i hi⟩

/-- Delete the activations that perform nothing (condition (b)). -/
noncomputable def prune (A : Algorithm) (b0 : ι → Amp) (actor : ℕ → Option ι) :
    ℕ → Option ι := fun t =>
  match actor t with
  | none => none
  | some i => if Enabled A (run A b0 actor t) i then some i else none

/-- Deleting no-op activations does not change the configurations. -/
theorem run_prune (A : Algorithm) (b0 : ι → Amp) (actor : ℕ → Option ι) :
    ∀ t, run A b0 (prune A b0 actor) t = run A b0 actor t
  | 0 => rfl
  | t + 1 => by
    have ih := run_prune A b0 actor t
    cases ha : actor t with
    | none =>
      have hp : prune A b0 actor t = none := by simp only [prune, ha]
      rw [run_succ_none hp, run_succ_none ha, ih]
    | some i =>
      by_cases hE : Enabled A (run A b0 actor t) i
      · have hp : prune A b0 actor t = some i := by simp only [prune, ha, ite_eq_left hE]
        rw [run_succ_some hp, run_succ_some ha, ih]
      · have hp : prune A b0 actor t = none := by simp only [prune, ha, ite_eq_right hE]
        rw [run_succ_none hp, run_succ_some ha, ih, stepBody_of_not_enabled hE]

/-- Deleting no-op activations does not change `moved`. -/
theorem moved_prune (A : Algorithm) (b0 : ι → Amp) (actor : ℕ → Option ι) (t : ℕ) :
    moved A b0 (prune A b0 actor) t ↔ moved A b0 actor t := by
  unfold moved
  rw [run_prune]
  constructor
  · rintro ⟨i, hi, hE⟩
    refine ⟨i, ?_, hE⟩
    cases ha : actor t with
    | none => simp only [prune, ha, reduceCtorEq] at hi
    | some j =>
      by_cases hj : Enabled A (run A b0 actor t) j
      · simp only [prune, ha, ite_eq_left hj, Option.some.injEq] at hi
        rw [hi]
      · simp only [prune, ha, ite_eq_right hj, reduceCtorEq] at hi
  · rintro ⟨i, hi, hE⟩
    exact ⟨i, by simp only [prune, hi, ite_eq_left hE], hE⟩

open Classical in
/-- A greedy unfair sequential schedule. -/
noncomputable def greedy (A : Algorithm) (b0 : ι → Amp) : ℕ → ι → Amp
  | 0 => b0
  | t + 1 =>
    if h : ∃ i, Enabled A (greedy A b0 t) i then stepBody A (greedy A b0 t) (Classical.choose h)
    else greedy A b0 t

open Classical in
/-- The activations of the greedy schedule. -/
noncomputable def greedyActor (A : Algorithm) (b0 : ι → Amp) (t : ℕ) : Option ι :=
  if h : ∃ i, Enabled A (greedy A b0 t) i then some (Classical.choose h) else none

theorem run_greedy (A : Algorithm) (b0 : ι → Amp) :
    ∀ t, run A b0 (greedyActor A b0) t = greedy A b0 t
  | 0 => rfl
  | t + 1 => by
    classical
    have ih := run_greedy A b0 t
    by_cases h : ∃ i, Enabled A (greedy A b0 t) i
    · have ha : greedyActor A b0 t = some (Classical.choose h) := by
        simp only [greedyActor, dite_eq_left h]
      rw [run_succ_some ha, ih]
      simp only [greedy, dite_eq_left h]
    · have ha : greedyActor A b0 t = none := by simp only [greedyActor, dite_eq_right h]
      rw [run_succ_none ha, ih]
      simp only [greedy, dite_eq_right h]

/-- Unfair sequential schedules exist for every algorithm and start, so `Solves` is not
vacuous. -/
theorem unfairSequential_exists (A : Algorithm) (b0 : ι → Amp) :
    ∃ actor, UnfairSequential A b0 actor := by
  classical
  refine ⟨greedyActor A b0, fun t i hi => ?_, fun t hn i hE => ?_⟩
  · rw [run_greedy]
    by_cases h : ∃ i, Enabled A (greedy A b0 t) i
    · simp only [greedyActor, dite_eq_left h, Option.some.injEq] at hi
      rw [← hi]; exact Classical.choose_spec h
    · simp only [greedyActor, dite_eq_right h, reduceCtorEq] at hi
  · rw [run_greedy] at hE
    have h : ∃ i, Enabled A (greedy A b0 t) i := ⟨i, hE⟩
    simp only [greedyActor, dite_eq_left h, reduceCtorEq] at hn

omit [DecidableEq ι] in
/-- Contract to the head and re-expand into the old tail: a legal, performed move that
returns to the same body. -/
theorem roundtrip_commit {b : ι → Amp} (hex : Exclusive b) {i : ι} {h : Node} {d : ZMod 6}
    (hb : b i = ⟨h, some (h + dirVec d)⟩) (hn : normalize (b i) = b i) :
    commit b i ⟨some true, some d⟩ = some (b i) ∧ performed b i ⟨some true, some d⟩ = true := by
  classical
  have hac : afterContract (b i) (some true) = ⟨h, none⟩ := by
    rw [hb]; simp [afterContract]
  have hL : ExpandLegal b i (afterContract (b i) (some true)) d := by
    rw [hac]
    refine ⟨rfl, fun j hj hx => ?_⟩
    have hmem : h + dirVec d ∈ (b i).occupied := by rw [hb, occ_some]; simp
    exact Finset.disjoint_left.mp (hex i j (Ne.symm hj)) hmem hx
  have hc : commit b i ⟨some true, some d⟩ = some (b i) := by
    simp only [commit, ite_eq_left hL]
    rw [hac]
    simp only [expandBody]
    rw [← hb, hn]
  refine ⟨hc, ?_⟩
  simp [performed, hc, hb]

/-- Review of #1376: the round trip returns to the same occupied set, and still counts as
a move. -/
theorem roundtrip_moved {A : Algorithm} {b0 : ι → Amp} {actor : ℕ → Option ι} {t : ℕ} {i : ι}
    {h : Node} {d : ZMod 6} (hex : Exclusive (run A b0 actor t))
    (hb : run A b0 actor t i = ⟨h, some (h + dirVec d)⟩)
    (hn : normalize (run A b0 actor t i) = run A b0 actor t i)
    (hact : actor t = some i) (hA : A (holesView (run A b0 actor t) i) = ⟨some true, some d⟩) :
    moved A b0 actor t ∧ run A b0 actor (t + 1) = run A b0 actor t := by
  obtain ⟨hc, hp⟩ := roundtrip_commit hex hb hn
  have hE : Enabled A (run A b0 actor t) i := by
    unfold Enabled; rw [hA]; exact hp
  refine ⟨⟨i, hact, hE⟩, ?_⟩
  rw [run_succ_some hact]
  unfold stepBody
  rw [ite_eq_left hE, hA, hc]
  exact Function.update_eq_self i _

end Sched

/-! ## (5) Model entry point and sanity checks -/

/-- The reading of [Chalopin2026Holes] Theorem 1 (p. 17) for algorithm `A`: from every
admissible start, under every unfair sequential schedule, every configuration is
connected and the run reaches a unique positional leader after which nothing moves. -/
def Solves (A : Algorithm) : Prop :=
  ∀ (n : ℕ) (b0 : Fin n → Amp), Start b0 → ∀ actor : ℕ → Option (Fin n),
    UnfairSequential A b0 actor →
      (∀ t, ConnectedShape (occupiedNodes (run A b0 actor t))) ∧
        Holes.Goal (run A b0 actor) (moved A b0 actor)

/-- [Chalopin2026Holes] Theorem 1 (p. 17), STATED ONLY. -/
def ClaimHoles : Prop := ∃ A : Algorithm, Solves A

/-- The algorithm that never moves. -/
def silent : Algorithm := fun _ => ⟨none, none⟩

theorem silent_not_enabled {ι : Type*} (b : ι → Amp) (i : ι) : ¬ Enabled silent b i := by
  simp [Enabled, performed, silent]

theorem silent_run {ι : Type*} [DecidableEq ι] (b0 : ι → Amp) (actor : ℕ → Option ι) :
    ∀ t, run silent b0 actor t = b0
  | 0 => rfl
  | t + 1 => by
    rw [body_const_of_not_moved (fun ⟨i, _, hE⟩ => silent_not_enabled _ i hE)]
    exact silent_run b0 actor t

/-- Success sanity check: the silent algorithm solves every one-particle start. -/
theorem silent_solves_singleton (b0 : Fin 1 → Amp) (hs : Start b0) (actor : ℕ → Option (Fin 1))
    (_hsch : UnfairSequential silent b0 actor) :
    (∀ t, ConnectedShape (occupiedNodes (run silent b0 actor t))) ∧
      Holes.Goal (run silent b0 actor) (moved silent b0 actor) := by
  refine ⟨fun t => by rw [silent_run]; exact hs.connected, 0, fun t _ hm => ?_, ?_⟩
  · obtain ⟨i, -, hE⟩ := hm
    exact silent_not_enabled _ i hE
  · refine ⟨0, ?_, fun p _ => Subsingleton.elim _ _⟩
    intro x _ d _ q hq
    exact absurd (Subsingleton.elim q 0) hq

/-- Two particles connected along one lattice edge form a connected shape. -/
theorem connected_of_two {S : Set Node} {x y : Node} (hxy : lattice.Adj x y) (hx : x ∈ S)
    (hy : y ∈ S) (hS : ∀ z ∈ S, z = x ∨ z = y) : ConnectedShape S := by
  let X : S := ⟨x, hx⟩
  have reach : ∀ z : S, (induced S).Reachable X z := by
    rintro ⟨z, hz⟩
    rcases hS z hz with rfl | rfl
    · rfl
    · exact SimpleGraph.Adj.reachable (G := induced S) (u := X) (v := ⟨z, hz⟩) hxy
  exact SimpleGraph.Connected.mk (preconnected := fun u v => (reach u).symm.trans (reach v))
    (nonempty := ⟨X⟩)

/-- Two contracted particles on a vertical edge. -/
def verticalPair : Fin 2 → Amp := ![⟨(0, 0), none⟩, ⟨(0, 1), none⟩]

theorem verticalPair_start : Start verticalPair := by
  refine ⟨⟨0⟩, fun i => ?_, fun i j hij => ?_, fun i => ?_, ?_⟩
  · fin_cases i <;> trivial
  · fin_cases i <;> fin_cases j <;> simp_all [verticalPair]
  · fin_cases i <;> rfl
  · refine connected_of_two (x := (0, 0)) (y := (0, 1)) ⟨1, by decide⟩
      ⟨0, by simp [verticalPair]⟩ ⟨1, by simp [verticalPair]⟩ ?_
    rintro z ⟨i, hi⟩
    fin_cases i <;> simp_all [verticalPair]

/-- Failure sanity check: on two contracted particles one above the other, the silent
algorithm never elects a leader. -/
theorem silent_fails_vertical_pair (actor : ℕ → Option (Fin 2)) :
    ¬ Holes.Goal (run silent verticalPair actor) (moved silent verticalPair actor) := by
  rintro ⟨T, -, p, hp, -⟩
  rw [silent_run] at hp
  fin_cases p
  · exact hp (0, 0) (by decide) 5 (by decide) 1 (by decide) (by decide)
  · exact hp (0, 1) (by decide) 2 (by decide) 0 (by decide) (by decide)

/-- One expanded particle on a vertical edge, head at the lower node. -/
def expandedSingleton : Fin 1 → Amp := fun _ => ⟨(0, 0), some (0, 1)⟩

theorem expandedSingleton_start : Start expandedSingleton := by
  have hadj : lattice.Adj ((0, 0) : Node) (0, 1) := ⟨1, by decide⟩
  refine ⟨⟨0⟩, fun _ => hadj, fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun _ => normalize_keep _ _ (by decide), ?_⟩
  refine connected_of_two hadj ⟨0, by simp [expandedSingleton]⟩
    ⟨0, by simp [expandedSingleton]⟩ ?_
  rintro z ⟨i, hi⟩
  simpa [expandedSingleton, occ_some] using hi

/-- Contract to the head and re-expand upwards, from every view. -/
def roundtrip : Algorithm := fun _ => ⟨some true, some 1⟩

/-- Failure sanity check against vacuity: the round-trip algorithm never stops moving on
the expanded singleton although its occupied set never changes, so it misses the goal. -/
theorem roundtrip_fails_expanded_singleton (actor : ℕ → Option (Fin 1))
    (hsch : UnfairSequential roundtrip expandedSingleton actor) :
    (∀ t, run roundtrip expandedSingleton actor t = expandedSingleton ∧
        moved roundtrip expandedSingleton actor t) ∧
      ¬ Holes.Goal (run roundtrip expandedSingleton actor)
        (moved roundtrip expandedSingleton actor) := by
  have hb : ∀ i, expandedSingleton i = ⟨(0, 0), some ((0, 0) + dirVec 1)⟩ := fun _ => by
    simp [expandedSingleton, dirVec]
  have hex : Exclusive expandedSingleton := expandedSingleton_start.exclusive
  have hn : ∀ i, normalize (expandedSingleton i) = expandedSingleton i :=
    expandedSingleton_start.normalized
  have key : ∀ t, run roundtrip expandedSingleton actor t = expandedSingleton := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hE : Enabled roundtrip (run roundtrip expandedSingleton actor t) 0 := by
        rw [ih]; exact (roundtrip_commit hex (hb 0) (hn 0)).2
      cases ha : actor t with
      | none => exact absurd hE (hsch.pads t ha 0)
      | some i =>
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        refine (roundtrip_moved (actor := actor) (t := t) (h := (0, 0)) ?_ ?_ ?_ ha rfl).2.trans ih
        · rw [ih]; exact hex
        · rw [ih]; exact hb 0
        · rw [ih]; exact hn 0
  have hm : ∀ t, moved roundtrip expandedSingleton actor t := by
    intro t
    have hE : Enabled roundtrip (run roundtrip expandedSingleton actor t) 0 := by
      rw [key]; exact (roundtrip_commit hex (hb 0) (hn 0)).2
    cases ha : actor t with
    | none => exact absurd hE (hsch.pads t ha 0)
    | some i =>
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact ⟨0, ha, hE⟩
  refine ⟨fun t => ⟨key t, hm t⟩, ?_⟩
  rintro ⟨T, hT, -⟩
  exact hT T le_rfl (hm T)

end MobilityMatters.Assemble.Matter.HolesRuntime
