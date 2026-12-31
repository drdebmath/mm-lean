module

public import MobilityMatters.Assemble.ObliviousGraphGatheringNVT
public import MobilityMatters.Survey.GatheringObliviousGraphs.GridClasses
public import Mathlib.Combinatorics.SimpleGraph.Prod

@[expose] public section

/-!
# Gathering by oblivious robots on finite grids, ASYNC (hub task #819, 8 Dec 2026)

The engine of the variant `gathering-oblivious-graphs/grid-async-blind` ("Finite grids, ASYNC,
no multiplicity detection"), source [DAngelo2016Gathering] (G. D'Angelo, G. Di Stefano,
R. Klasing, A. Navarra, *Gathering of robots on anonymous grids and trees without multiplicity
detection*, TCS 610 (2016) 158–168).  Contract and ruling: notes of hub task #819 (coordinator
ruling of 8 Dec 2026: approved with conditions; this file is a new additive leaf, it imports no
other async leaf, decision D2).

## The model, read from the source

* **Grid** (§3, p.160: "We consider an anonymous and undirected grid of n × m nodes, with
  m ≥ n"): `fgGraph n m = P_n □ P_m` on `Fin n × Fin m`, with `1 ≤ n ≤ m` (`FGInstance`).  The
  source does not exclude `n = 1`, so the paths `1 × m` are admitted, as the source's text admits
  them.
* **Robots** (§2, p.160): oblivious, anonymous, one deterministic rule for all (`FGRule`); the
  rule reads the sides, the robot's own node in its frame and the view.  "Initially, each node is
  occupied by at most one robot" (§2 p.160): the start is dispersed (the axis `initial`).
* **View** (§3, p.160: "each robot can perceive the current configuration with respect to
  different rotations and reflections leading to any view of the grid satisfying the n × m
  dimension"): the occupancy read through a frame `φ`, an automorphism of the grid chosen by the
  adversary at every Look; the number of robots at a node is capped by the multiplicity axis
  (`cap .none`: occupied or empty, "it cannot distinguish how many robots reside on an occupied
  node", p.159).
* **ASYNC** (§2, p.160: "the time between Look, Compute, and Move operations is finite but
  unbounded, and is decided by the adversary for each robot"; the move is instantaneous to a
  neighbour): `FGExecution`.  At every step the adversary activates a set of robots; an
  activated robot without a pending move Looks and Computes on the **current** configuration
  (its destination becomes pending), one with a pending move Moves.  So a robot may move on an
  outdated view.  Every robot is activated infinitely often.  The SSYNC and FSYNC rounds are the
  executions that activate the same set twice in a row.
* **Goal** (p.160: "A configuration is final when only one node is occupied. A gathering
  algorithm is a procedure ... that eventually leads to a final configuration"): `Gathers` of
  the family's `Goal.lean`; `fgSolves`: the start is admitted and **every** ASYNC execution
  gathers.
* **Measures**: the source gives no time bound ("Time is not analysed", survey; decision D1 of
  the ruling).  `time` is the **junk value `0`, not a measure**, and `timeBounded := fgSolves`;
  only `Bound.finite` time claims are stated over this model.

## The classes (`Survey/GatheringObliviousGraphs/GridClasses.lean`, reused)

* `thm2Start`: not odd × odd, and the occupied set is periodic (Definition 1, p.160) or symmetric
  about an axis through edges (Theorem 2, p.161).
* `thm4Start`: the `2 × 2` grid with at least two occupied nodes (Theorem 4, p.163).
* `fgSolvableStart`: neither (Theorems 1, 3, 5); `fgSolvableStart_iff`: the complement of
  `GridClasses.Ungatherable`.
* `fgLbStart`: the class of the lower bound, `thm2Start ∨ thm4Start`; `fgLbStart_iff`: it is
  `GridClasses.Ungatherable`.

## Table

| source | Lean | status |
|---|---|---|
| [DAngelo2016Gathering] Thm 2 p.161 (periodic or edge-axis symmetric, a side even: ungatherable) | `fg_not_solves_of_thm2`, `assembleFiniteGridAsync_thm2` | PROVED (multiplicity `none`, the variant's axis) |
| Thm 2, proof p.161 (the synchronous symmetric adversary) | `fg_not_solves_of_involution` (frames `fgInvFrame`, execution `fgSyncExec`) | PROVED |
| Thm 4 p.163 (`2 × 2`, ≥ 2 occupied nodes), two or four occupied nodes | `fg_not_solves_of_thm4_card_ne_three` (these starts are in the class of Thm 2: `thm4_thm2_of_card_ne_three`) | PROVED |
| Thm 4 p.163, three occupied nodes (the ring argument of [28], an SSYNC adversary) | — | NOT FORMALISED here |
| the generated lower-bound row over `fgLbStart` (Thms 2 and 4, per start) | `fg_not_solves_of_lbStart` covers every start but the three-occupied `2 × 2` ones | STATED ONLY (the row) |
| Thms 1, 3, 5 pp.160–165 (one rule gathers every start of `fgSolvableStart`) | the generated result row over `fgSolvableStart` | STATED ONLY (follow-up) |
| model: an ASYNC execution exists for every instance and rule | `fgExecution_nonempty` | PROVED |
| non-vacuity: `1 × 3` path, robots at the two ends | `fgCentreRule_solves`, `fgIdleRule_not_solves`, `fgAsync_nonvacuous` | PROVED |
| non-vacuity of the classes | `fgPair_thm2`, `fgDiag_thm4`, `fgEnds_solvable` | PROVED |
-/

namespace MobilityMatters.Assemble.ObliviousGraphGathering

open MobilityMatters.Formalization
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## The grid, the instances, the rules -/

/-- The `n × m` grid ([DAngelo2016Gathering] §3, p.160): `P_n □ P_m`. -/
def fgGraph (n m : ℕ) : SimpleGraph (Fin n × Fin m) :=
  SimpleGraph.pathGraph n □ SimpleGraph.pathGraph m

theorem fgGraph_adj {n m : ℕ} {p q : Fin n × Fin m} : (fgGraph n m).Adj p q ↔
    ((p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val) ∧ p.2.val = q.2.val) ∨
    ((p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) ∧ p.1.val = q.1.val) := by
  simp only [fgGraph, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff]

/-- An instance: an `n × m` grid with `1 ≤ n ≤ m` (p.160: "a grid of n × m nodes, with
m ≥ n") and a start of `k ≥ 1` robots. -/
structure FGInstance where
  n : ℕ
  m : ℕ
  one_le_n : 1 ≤ n
  n_le_m : n ≤ m
  k : ℕ
  one_le_k : 1 ≤ k
  start : Fin k → Fin n × Fin m

/-- A rule: the target node in the robot's frame, from the sides, the robot's own node in the
frame and the view (the occupancy, capped by the multiplicity axis). -/
structure FGRule where
  move : (n m : ℕ) → Fin n × Fin m → (Fin n × Fin m → ℕ) → Fin n × Fin m

/-- The number of robots at a node. -/
def fgcount {n m k : ℕ} (c : Fin k → Fin n × Fin m) (x : Fin n × Fin m) : ℕ :=
  (Finset.univ.filter (fun j => c j = x)).card

/-- The view through the frame `φ`, an automorphism of the grid chosen by the adversary. -/
def fgview (μ : Common.Multiplicity) {n m k : ℕ} (c : Fin k → Fin n × Fin m)
    (φ : fgGraph n m ≃g fgGraph n m) : Fin n × Fin m → ℕ :=
  fun z => cap μ (fgcount c (φ z))

open Classical in
/-- The node a robot at `p` computes with the frame `φ`: the image of its target if it is a
neighbour, else `p` (a move is to a neighbour or none, p.160). -/
noncomputable def fgdest (μ : Common.Multiplicity) {n m k : ℕ} (u : FGRule)
    (c : Fin k → Fin n × Fin m) (p : Fin n × Fin m) (φ : fgGraph n m ≃g fgGraph n m) :
    Fin n × Fin m :=
  if (fgGraph n m).Adj p (φ (u.move n m (φ.symm p) (fgview μ c φ))) then
    φ (u.move n m (φ.symm p) (fgview μ c φ)) else p

/-- **An ASYNC execution** (p.160): at every step the adversary activates a set of robots; an
activated robot without a pending move Looks and Computes on the current configuration (`pend`
becomes its destination), one with a pending move Moves to it; the others do nothing.  Every
robot is activated infinitely often. -/
structure FGExecution (axes : GatherAxes) (w : FGInstance) (u : FGRule) where
  pos : ℕ → Fin w.k → Fin w.n × Fin w.m
  pend : ℕ → Fin w.k → Option (Fin w.n × Fin w.m)
  active : ℕ → Set (Fin w.k)
  frame : ℕ → Fin w.k → (fgGraph w.n w.m ≃g fgGraph w.n w.m)
  start : pos 0 = w.start
  pend_zero : ∀ j, pend 0 j = none
  look : ∀ t j, j ∈ active t → pend t j = none →
    pend (t + 1) j = some (fgdest axes.multiplicity u (pos t) (pos t j) (frame t j)) ∧
      pos (t + 1) j = pos t j
  move : ∀ t j x, j ∈ active t → pend t j = some x → pos (t + 1) j = x ∧ pend (t + 1) j = none
  idle : ∀ t j, j ∉ active t → pos (t + 1) j = pos t j ∧ pend (t + 1) j = pend t j
  fair : ∀ j T, ∃ t, T ≤ t ∧ j ∈ active t

/-- The rule solves the instance: the start is admitted and every ASYNC execution gathers. -/
def fgSolves (axes : GatherAxes) (u : FGRule) (w : FGInstance) : Prop :=
  axes.initial.okAt w.start ∧ ∀ e : FGExecution axes w u, Gathers e.pos

/-- The **assumptions**: the axes of `axes` in the order of `axesToAssumptions`, with the network
`finite-grid` and the scheduler `async` written by the engine (the fields `axes.network` and
`axes.scheduler` are not read: the family's `Network` and `Scheduler` have no such value). -/
def fgAsyncAssumptions (axes : GatherAxes) (_ : GatherGoal) : Assumptions :=
  [("direction", axes.direction.id), ("dynamics", axes.dynamics.id),
   ("faults", axes.faults.id), ("initial", axes.initial.id),
   ("multiplicity", multId axes.multiplicity), ("network", "finite-grid")] ++
  (match axes.order with
   | .roundRobin => [("order", "round-robin")]
   | .arbitrary => []) ++
  [("scheduler", "async")]

/-! ## The classes of the source -/

/-- The occupied nodes of a start. -/
def fgOcc (w : FGInstance) : Finset (Fin w.n × Fin w.m) := Finset.univ.image w.start

/-- The class of Theorem 2 (p.161; Definition 1, p.160): not odd × odd, and periodic or
symmetric about an axis through edges. -/
def thm2Start (w : FGInstance) : Prop :=
  ¬ (Odd w.n ∧ Odd w.m) ∧
    (GridClasses.Periodic (fgOcc w) ∨ GridClasses.EdgeAxisSymmetric (fgOcc w))

/-- The class of Theorem 4 (p.163): the `2 × 2` grid with at least two occupied nodes. -/
def thm4Start (w : FGInstance) : Prop :=
  w.n = 2 ∧ w.m = 2 ∧ 2 ≤ (fgOcc w).card

/-- The gatherable starts of Theorems 1, 3 and 5 (pp.160–165). -/
def fgSolvableStart (w : FGInstance) : Prop :=
  ¬ thm2Start w ∧ ¬ thm4Start w

/-- The class of the lower bound: the starts of Theorem 2 or of Theorem 4. -/
def fgLbStart (w : FGInstance) : Prop :=
  thm2Start w ∨ thm4Start w

theorem fgOcc_nonempty (w : FGInstance) : (fgOcc w).Nonempty :=
  ⟨w.start ⟨0, w.one_le_k⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- The solvable starts are the complement of `GridClasses.Ungatherable`. -/
theorem fgSolvableStart_iff (w : FGInstance) :
    fgSolvableStart w ↔ ¬ GridClasses.Ungatherable (fgOcc w) := by
  have := fgOcc_nonempty w
  simp only [fgSolvableStart, thm2Start, thm4Start, GridClasses.Ungatherable]
  tauto

/-- The class of the lower bound is `GridClasses.Ungatherable`. -/
theorem fgLbStart_iff (w : FGInstance) :
    fgLbStart w ↔ GridClasses.Ungatherable (fgOcc w) := by
  have := fgOcc_nonempty w
  simp only [fgLbStart, thm2Start, thm4Start, GridClasses.Ungatherable]
  tauto

/-! ## The assembled model -/

/-- The assembled model (network `finite-grid`, scheduler `async`; the engine writes both).
`time` is a junk value (`0`), not a measure: the source gives only "finite" (decision D1). -/
noncomputable def assembleFiniteGridAsync (axes : GatherAxes) (goal : GatherGoal) : Model where
  assumptions := fgAsyncAssumptions axes goal
  World := FGInstance
  Algo := FGRule
  goal u w := fgSolves axes u w
  Solves u w := fgSolves axes u w
  team w := w.k
  size w := w.n * w.m
  edges w := Nat.card (fgGraph w.n w.m).edgeSet
  degree w := by classical exact (fgGraph w.n w.m).maxDegree
  diameter w := graphDiameter (fgGraph w.n w.m)
  startDistance w := startSpread (fgGraph w.n w.m) w.start
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time _ _ := 0
  admits _ w := axes.initial.okAt w.start
  timeBounded u w := fgSolves axes u w
  teamAt _ w := w.k

@[simp] theorem assembleFiniteGridAsync_assumptions (axes : GatherAxes) (goal : GatherGoal) :
    (assembleFiniteGridAsync axes goal).assumptions = fgAsyncAssumptions axes goal := rfl

/-! ## Synchronous executions (an ASYNC execution exists for every instance) -/

/-- The configuration after `s` synchronous rounds, the robot at `q` using the frame `F q`. -/
noncomputable def fgSyncCfg (axes : GatherAxes) (w : FGInstance) (u : FGRule)
    (F : Fin w.n × Fin w.m → (fgGraph w.n w.m ≃g fgGraph w.n w.m)) :
    ℕ → Fin w.k → Fin w.n × Fin w.m
  | 0 => w.start
  | s + 1 => fun j => fgdest axes.multiplicity u (fgSyncCfg axes w u F s)
      (fgSyncCfg axes w u F s j) (F (fgSyncCfg axes w u F s j))

/-- The synchronous execution: every robot is active at every step; at the even steps all Look,
at the odd steps all Move. -/
noncomputable def fgSyncExec (axes : GatherAxes) (w : FGInstance) (u : FGRule)
    (F : Fin w.n × Fin w.m → (fgGraph w.n w.m ≃g fgGraph w.n w.m)) : FGExecution axes w u where
  pos t := fgSyncCfg axes w u F (t / 2)
  pend t j := if t % 2 = 1 then some (fgSyncCfg axes w u F (t / 2 + 1) j) else none
  active _ := Set.univ
  frame t j := F (fgSyncCfg axes w u F (t / 2) j)
  start := rfl
  pend_zero j := by simp
  look t j _ hp := by
    have ht : ¬ t % 2 = 1 := fun h => by simp [h] at hp
    have h1 : (t + 1) % 2 = 1 := by omega
    have h2 : (t + 1) / 2 = t / 2 := by omega
    refine ⟨?_, ?_⟩
    · simp only [h1, h2, ↓reduceIte]
      rfl
    · simp only [h2]
  move t j x _ hp := by
    have ht : t % 2 = 1 := by
      by_contra h
      simp [h] at hp
    have h1 : ¬ (t + 1) % 2 = 1 := by omega
    have h2 : (t + 1) / 2 = t / 2 + 1 := by omega
    simp only [ht, ↓reduceIte, Option.some.injEq] at hp
    refine ⟨?_, ?_⟩
    · show fgSyncCfg axes w u F ((t + 1) / 2) j = x
      rw [h2]; exact hp
    · simp only [h1, ↓reduceIte]
  idle t j hj := absurd (Set.mem_univ j) hj
  fair j T := ⟨T, le_rfl, Set.mem_univ j⟩

/-- **An ASYNC execution exists** for every instance and every rule. -/
theorem fgExecution_nonempty (axes : GatherAxes) (w : FGInstance) (u : FGRule) :
    Nonempty (FGExecution axes w u) :=
  ⟨fgSyncExec axes w u (fun _ => RelIso.refl _)⟩

/-! ## Theorem 2: the symmetric adversary -/

/-- With no multiplicity detection, two nodes with the same occupancy look the same. -/
theorem cap_none_fgcount_eq {n m k : ℕ} (c : Fin k → Fin n × Fin m) {x y : Fin n × Fin m}
    (h : (∃ j, c j = x) ↔ (∃ j, c j = y)) :
    cap .none (fgcount c x) = cap .none (fgcount c y) := by
  have key : ∀ z, fgcount c z = 0 ↔ ¬ ∃ j, c j = z := by
    intro z
    simp [fgcount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [cap]
  by_cases hx : ∃ j, c j = x
  · have h1 : fgcount c x ≠ 0 := fun h0 => (key x).1 h0 hx
    have h2 : fgcount c y ≠ 0 := fun h0 => (key y).1 h0 (h.1 hx)
    omega
  · rw [(key x).2 hx, (key y).2 (fun hy => hx (h.2 hy))]

/-- **Equivariance**: if the occupancy is invariant under the automorphism `g` and the frame at
`g q` is `g` after the frame at `q`, the robot at `g q` computes the image under `g` of what the
robot at `q` computes. -/
theorem fgdest_equivariant {n m k : ℕ} (u : FGRule) (c : Fin k → Fin n × Fin m)
    (g φ ψ : fgGraph n m ≃g fgGraph n m) (hψ : ∀ z, ψ z = g (φ z))
    (hocc : ∀ x, (∃ j, c j = g x) ↔ (∃ j, c j = x)) (q : Fin n × Fin m) :
    fgdest .none u c (g q) ψ = g (fgdest .none u c q φ) := by
  have hv : fgview .none c ψ = fgview .none c φ := by
    funext z
    simp only [fgview, hψ]
    exact cap_none_fgcount_eq c (hocc _)
  have hs : ψ.symm (g q) = φ.symm q := by
    rw [RelIso.symm_apply_eq, hψ, RelIso.apply_symm_apply]
  unfold fgdest
  rw [hv, hs, hψ]
  by_cases hA : (fgGraph n m).Adj q (φ (u.move n m (φ.symm q) (fgview .none c φ)))
  · have hA' : (fgGraph n m).Adj (g q) (g (φ (u.move n m (φ.symm q) (fgview .none c φ)))) :=
      g.map_adj_iff.mpr hA
    simp only [hA, hA', ↓reduceIte]
  · have hA' : ¬ (fgGraph n m).Adj (g q) (g (φ (u.move n m (φ.symm q) (fgview .none c φ)))) :=
      fun h => hA (g.map_adj_iff.mp h)
    simp only [hA, hA', ↓reduceIte]

/-- The lexicographic order of the nodes (to pick one node of each pair `{q, g q}`). -/
def fgLe {n m : ℕ} (p q : Fin n × Fin m) : Prop :=
  p.1.val < q.1.val ∨ (p.1.val = q.1.val ∧ p.2.val ≤ q.2.val)

open Classical in
/-- The frames of the symmetric adversary for an involution `g`: the identity at the smaller node
of each pair `{q, g q}`, `g` at the other. -/
noncomputable def fgInvFrame {n m : ℕ} (g : fgGraph n m ≃g fgGraph n m) (q : Fin n × Fin m) :
    fgGraph n m ≃g fgGraph n m :=
  if fgLe q (g q) then RelIso.refl _ else g

/-- **The symmetric adversary** ([DAngelo2016Gathering] Theorem 2, proof p.161: "a possible
execution ... might be the one where all the robots are synchronized"): if an automorphism `g` of
the grid is an involution without a fixed node and the start's occupancy is invariant under it,
no rule gathers (no multiplicity detection).  The synchronous execution with the frames
`fgInvFrame g` keeps the occupancy invariant, so two distinct nodes stay occupied. -/
theorem fg_not_solves_of_involution (axes : GatherAxes) (hμ : axes.multiplicity = .none)
    (u : FGRule) (w : FGInstance) (g : fgGraph w.n w.m ≃g fgGraph w.n w.m)
    (hinv : ∀ p, g (g p) = p) (hfree : ∀ p, g p ≠ p)
    (hS : ∀ j, ∃ j', w.start j' = g (w.start j)) : ¬ fgSolves axes u w := by
  rintro ⟨-, hsol⟩
  have hD : ∀ c : Fin w.k → Fin w.n × Fin w.m, (∀ j, ∃ j', c j' = g (c j)) → ∀ q,
      fgdest axes.multiplicity u c (g q) (fgInvFrame g (g q)) =
        g (fgdest axes.multiplicity u c q (fgInvFrame g q)) := by
    intro c hc q
    have hocc : ∀ x, (∃ j, c j = g x) ↔ (∃ j, c j = x) := by
      intro x
      constructor
      · rintro ⟨j, hj⟩
        obtain ⟨j', hj'⟩ := hc j
        exact ⟨j', by rw [hj', hj, hinv]⟩
      · rintro ⟨j, hj⟩
        obtain ⟨j', hj'⟩ := hc j
        exact ⟨j', by rw [hj', hj]⟩
    rw [hμ]
    have hlt : ∀ a b : Fin w.n × Fin w.m, a ≠ b → fgLe a b → ¬ fgLe b a := by
      intro a b hab h1 h2
      apply hab
      unfold fgLe at h1 h2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    by_cases hq : fgLe q (g q)
    · have hq' : ¬ fgLe (g q) (g (g q)) := by
        rw [hinv]; exact hlt q (g q) (Ne.symm (hfree q)) hq
      unfold fgInvFrame
      simp only [hq, hq', ↓reduceIte]
      exact fgdest_equivariant u c g (RelIso.refl _) g (fun _ => rfl) hocc q
    · have hq' : fgLe (g q) (g (g q)) := by
        rw [hinv]; unfold fgLe at hq ⊢; omega
      unfold fgInvFrame
      simp only [hq, hq', ↓reduceIte]
      exact fgdest_equivariant u c g g (RelIso.refl _) (fun z => (hinv z).symm) hocc q
  have hInv : ∀ s, ∀ j, ∃ j', fgSyncCfg axes w u (fgInvFrame g) s j' =
      g (fgSyncCfg axes w u (fgInvFrame g) s j) := by
    intro s
    induction s with
    | zero => exact hS
    | succ s ih =>
      intro j
      obtain ⟨j', hj'⟩ := ih j
      refine ⟨j', ?_⟩
      simp only [fgSyncCfg]
      rw [hj']
      exact hD _ ih _
  obtain ⟨T, x, hT⟩ := hsol (fgSyncExec axes w u (fgInvFrame g))
  obtain ⟨j', hj'⟩ := hInv (T / 2) ⟨0, w.one_le_k⟩
  have h1 : fgSyncCfg axes w u (fgInvFrame g) (T / 2) j' = x := hT T le_rfl j'
  have h2 : fgSyncCfg axes w u (fgInvFrame g) (T / 2) ⟨0, w.one_le_k⟩ = x := hT T le_rfl _
  apply hfree x
  calc g x = g (fgSyncCfg axes w u (fgInvFrame g) (T / 2) ⟨0, w.one_le_k⟩) := by rw [h2]
    _ = fgSyncCfg axes w u (fgInvFrame g) (T / 2) j' := hj'.symm
    _ = x := h1

/-! ### The three involutions of the grid -/

/-- An automorphism of the grid from an involution that preserves adjacency. -/
def fgInvolution {n m : ℕ} (f : Fin n × Fin m → Fin n × Fin m) (hf : ∀ p, f (f p) = p)
    (hadj : ∀ p q, (fgGraph n m).Adj (f p) (f q) ↔ (fgGraph n m).Adj p q) :
    fgGraph n m ≃g fgGraph n m where
  toFun := f
  invFun := f
  left_inv := hf
  right_inv := hf
  map_rel_iff' := hadj _ _

@[simp] theorem fgInvolution_apply {n m : ℕ} (f : Fin n × Fin m → Fin n × Fin m) (hf hadj)
    (p : Fin n × Fin m) : fgInvolution f hf hadj p = f p := rfl

/-- The rotation by 180 degrees, as an automorphism. -/
def fgRot180 (n m : ℕ) : fgGraph n m ≃g fgGraph n m :=
  fgInvolution GridClasses.rot180 (fun p => by simp [GridClasses.rot180]) (fun p q => by
    have := p.1.isLt; have := p.2.isLt; have := q.1.isLt; have := q.2.isLt
    simp only [fgGraph_adj, GridClasses.rot180, Fin.val_rev]
    constructor <;> intro h <;> omega)

/-- The reflection of the side of length `n`, as an automorphism. -/
def fgReflA (n m : ℕ) : fgGraph n m ≃g fgGraph n m :=
  fgInvolution GridClasses.reflectA (fun p => by simp [GridClasses.reflectA]) (fun p q => by
    have := p.1.isLt; have := p.2.isLt; have := q.1.isLt; have := q.2.isLt
    simp only [fgGraph_adj, GridClasses.reflectA, Fin.val_rev]
    constructor <;> intro h <;> omega)

/-- The reflection of the side of length `m`, as an automorphism. -/
def fgReflB (n m : ℕ) : fgGraph n m ≃g fgGraph n m :=
  fgInvolution GridClasses.reflectB (fun p => by simp [GridClasses.reflectB]) (fun p q => by
    have := p.1.isLt; have := p.2.isLt; have := q.1.isLt; have := q.2.isLt
    simp only [fgGraph_adj, GridClasses.reflectB, Fin.val_rev]
    constructor <;> intro h <;> omega)

theorem fgRot180_ne {n m : ℕ} (h : ¬ (Odd n ∧ Odd m)) (p : Fin n × Fin m) :
    fgRot180 n m p ≠ p := by
  intro hp
  apply h
  have := p.1.isLt; have := p.2.isLt
  have h1 := congrArg (fun q => q.1.val) hp
  have h2 := congrArg (fun q => q.2.val) hp
  simp only [fgRot180, fgInvolution_apply, GridClasses.rot180, Fin.val_rev] at h1 h2
  exact ⟨⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩⟩

theorem fgReflA_ne {n m : ℕ} (h : Even n) (p : Fin n × Fin m) : fgReflA n m p ≠ p := by
  intro hp
  obtain ⟨r, hr⟩ := h
  have := p.1.isLt
  have h1 := congrArg (fun q => q.1.val) hp
  simp only [fgReflA, fgInvolution_apply, GridClasses.reflectA, Fin.val_rev] at h1
  omega

theorem fgReflB_ne {n m : ℕ} (h : Even m) (p : Fin n × Fin m) : fgReflB n m p ≠ p := by
  intro hp
  obtain ⟨r, hr⟩ := h
  have := p.2.isLt
  have h2 := congrArg (fun q => q.2.val) hp
  simp only [fgReflB, fgInvolution_apply, GridClasses.reflectB, Fin.val_rev] at h2
  omega

theorem rot90_rot90 {a b : ℕ} (h : a = b) (p : Fin a × Fin b) :
    GridClasses.rot90 h (GridClasses.rot90 h p) = GridClasses.rot180 p := by
  subst h
  ext <;> simp [GridClasses.rot90, GridClasses.rot180, Fin.val_rev]

/-- A start invariant under the rotation by 90 degrees is invariant under the one by 180. -/
theorem invariant_rot180_of_rot90 {a b : ℕ} (h : a = b) {S : Finset (Fin a × Fin b)}
    (hS : GridClasses.Invariant (GridClasses.rot90 h) S) :
    GridClasses.Invariant GridClasses.rot180 S := by
  intro p
  rw [hS p, hS (GridClasses.rot90 h p), rot90_rot90]

theorem invariant_congr {a b : ℕ} {f f' : Fin a × Fin b → Fin a × Fin b}
    {S : Finset (Fin a × Fin b)} (h : ∀ p, f p = f' p) (hS : GridClasses.Invariant f S) :
    GridClasses.Invariant f' S := fun p => by rw [← h]; exact hS p

/-- Every start of the class of Theorem 2 is invariant under an involution of the grid without a
fixed node. -/
theorem thm2_involution (w : FGInstance) (h : thm2Start w) :
    ∃ g : fgGraph w.n w.m ≃g fgGraph w.n w.m, (∀ p, g (g p) = p) ∧ (∀ p, g p ≠ p) ∧
      GridClasses.Invariant (⇑g) (fgOcc w) := by
  obtain ⟨hodd, hP | hE⟩ := h
  · have h180 : GridClasses.Invariant GridClasses.rot180 (fgOcc w) := by
      rcases hP with h180 | ⟨hnm, h90⟩
      · exact h180
      · exact invariant_rot180_of_rot90 hnm h90
    exact ⟨fgRot180 w.n w.m, fun p => by simp [fgRot180, GridClasses.rot180],
      fgRot180_ne hodd, invariant_congr (fun p => (fgInvolution_apply _ _ _ p).symm) h180⟩
  · rcases hE with ⟨hev, hA⟩ | ⟨hev, hB⟩
    · exact ⟨fgReflA w.n w.m, fun p => by simp [fgReflA, GridClasses.reflectA],
        fgReflA_ne hev, invariant_congr (fun p => (fgInvolution_apply _ _ _ p).symm) hA⟩
    · exact ⟨fgReflB w.n w.m, fun p => by simp [fgReflB, GridClasses.reflectB],
        fgReflB_ne hev, invariant_congr (fun p => (fgInvolution_apply _ _ _ p).symm) hB⟩

/-- **[DAngelo2016Gathering] Theorem 2** (p.161): no rule gathers a start of `thm2Start`
(no multiplicity detection). -/
theorem fg_not_solves_of_thm2 (axes : GatherAxes) (hμ : axes.multiplicity = .none)
    (u : FGRule) (w : FGInstance) (h : thm2Start w) : ¬ fgSolves axes u w := by
  obtain ⟨g, hinv, hfree, hI⟩ := thm2_involution w h
  refine fg_not_solves_of_involution axes hμ u w g hinv hfree (fun j => ?_)
  have hmem : g (w.start j) ∈ fgOcc w :=
    (hI (w.start j)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  obtain ⟨j', -, hj'⟩ := Finset.mem_image.1 hmem
  exact ⟨j', hj'⟩

/-- Theorem 2 over the assembled model: `∀ alg w, admits ∧ thm2Start w → ¬ Solves`. -/
theorem assembleFiniteGridAsync_thm2 (axes : GatherAxes) (goal : GatherGoal)
    (hμ : axes.multiplicity = .none) (u : FGRule) (w : FGInstance)
    (h : (assembleFiniteGridAsync axes goal).admits u w ∧ thm2Start w) :
    ¬ (assembleFiniteGridAsync axes goal).Solves u w :=
  fg_not_solves_of_thm2 axes hμ u w h.2


/-! ## Theorem 4: two or four occupied nodes of the `2 × 2` grid -/

theorem two_two_periodic_or_edge {a b : ℕ} (ha : a = 2) (hb : b = 2)
    (S : Finset (Fin a × Fin b)) (h2 : 2 ≤ S.card) (h3 : S.card ≠ 3) :
    GridClasses.Periodic S ∨ GridClasses.EdgeAxisSymmetric S := by
  subst ha; subst hb
  revert S
  decide

/-- On the `2 × 2` grid, two or four occupied nodes are a start of Theorem 2. -/
theorem thm4_thm2_of_card_ne_three (w : FGInstance) (h : thm4Start w)
    (h3 : (fgOcc w).card ≠ 3) : thm2Start w :=
  ⟨by rw [h.1]; rintro ⟨⟨r, hr⟩, -⟩; omega,
    two_two_periodic_or_edge h.1 h.2.1 _ h.2.2 h3⟩

/-- **[DAngelo2016Gathering] Theorem 4** (p.163), the starts with two or four occupied nodes.
The starts with three occupied nodes are not formalised here (STATED ONLY, the row). -/
theorem fg_not_solves_of_thm4_card_ne_three (axes : GatherAxes)
    (hμ : axes.multiplicity = .none) (u : FGRule) (w : FGInstance) (h : thm4Start w)
    (h3 : (fgOcc w).card ≠ 3) : ¬ fgSolves axes u w :=
  fg_not_solves_of_thm2 axes hμ u w (thm4_thm2_of_card_ne_three w h h3)

/-- **The lower bound's class, all but three occupied nodes of the `2 × 2` grid**: no rule
gathers a start of `fgLbStart` unless it is a `2 × 2` start with exactly three occupied
nodes (the case not formalised here). -/
theorem fg_not_solves_of_lbStart (axes : GatherAxes) (hμ : axes.multiplicity = .none)
    (u : FGRule) (w : FGInstance) (h : fgLbStart w) (h3 : thm4Start w → (fgOcc w).card ≠ 3) :
    ¬ fgSolves axes u w := by
  rcases h with h2 | h4
  · exact fg_not_solves_of_thm2 axes hμ u w h2
  · exact fg_not_solves_of_thm4_card_ne_three axes hμ u w h4 (h3 h4)

/-! ## Non-vacuity: the `1 × 3` path with robots at its two ends -/

/-- The rule that targets the centre `(⌊n/2⌋, ⌊m/2⌋)` of the grid in the robot's frame (it moves
only when the centre is a neighbour; it is a witness, not the algorithm of Theorem 1). -/
def fgCentreRule : FGRule where
  move n m p _ := (⟨n / 2, by have := p.1.isLt; omega⟩, ⟨m / 2, by have := p.2.isLt; omega⟩)

/-- The idle rule: every robot stays. -/
def fgIdleRule : FGRule where
  move _ _ p _ := p

/-- The `1 × 3` path with two robots on its two ends. -/
def fgEndsInstance : FGInstance where
  n := 1
  m := 3
  one_le_n := le_rfl
  n_le_m := by norm_num
  k := 2
  one_le_k := by norm_num
  start := ![(0, 0), (0, 2)]

theorem fgEnds_injective : Function.Injective (![(0, 0), (0, 2)] : Fin 2 → Fin 1 × Fin 3) := by
  decide

theorem fg13_two_nbrs (c x y : Fin 1 × Fin 3) (hx : (fgGraph 1 3).Adj c x)
    (hy : (fgGraph 1 3).Adj c y) (hxy : x ≠ y) : c = (0, 1) := by
  have := c.1.isLt; have := x.1.isLt; have := y.1.isLt
  have := c.2.isLt; have := x.2.isLt; have := y.2.isLt
  rw [fgGraph_adj] at hx hy
  have hne : ¬ (x.1.val = y.1.val ∧ x.2.val = y.2.val) :=
    fun h => hxy (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  exact Prod.ext (Fin.ext (by show c.1.val = 0; omega)) (Fin.ext (by show c.2.val = 1; omega))

/-- Every automorphism of the `1 × 3` path fixes its centre. -/
theorem fg13_aut_centre (φ : fgGraph 1 3 ≃g fgGraph 1 3) : φ (0, 1) = (0, 1) :=
  fg13_two_nbrs _ (φ (0, 0)) (φ (0, 2))
    (φ.map_adj_iff.mpr (by rw [fgGraph_adj]; decide))
    (φ.map_adj_iff.mpr (by rw [fgGraph_adj]; decide))
    (fun h => absurd (φ.injective h) (by decide))

/-- On the `1 × 3` path the centre rule always computes the centre. -/
theorem fgEnds_dest (μ : Common.Multiplicity) {k : ℕ} (c : Fin k → Fin 1 × Fin 3)
    (p : Fin 1 × Fin 3) (φ : fgGraph 1 3 ≃g fgGraph 1 3) :
    fgdest μ fgCentreRule c p φ = (0, 1) := by
  unfold fgdest
  have hc : ∀ q v, fgCentreRule.move 1 3 q v = ((0 : Fin 1), (1 : Fin 3)) := fun _ _ => rfl
  rw [hc, fg13_aut_centre]
  split_ifs with hA
  · rfl
  · by_contra hp
    apply hA
    have := p.1.isLt; have := p.2.isLt
    have hne : ¬ (p.1.val = 0 ∧ p.2.val = 1) :=
      fun h => hp (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
    rw [fgGraph_adj]
    show ((p.1.val + 1 = 0 ∨ 0 + 1 = p.1.val) ∧ p.2.val = 1) ∨
      ((p.2.val + 1 = 1 ∨ 1 + 1 = p.2.val) ∧ p.1.val = 0)
    omega

/-- The potential of a robot of the `1 × 3` path: `0` at the centre, `1` with a pending move,
`2` otherwise. -/
def fgEndsPot (p : Fin 1 × Fin 3) (q : Option (Fin 1 × Fin 3)) : ℕ :=
  if p = (0, 1) then 0 else if q = none then 2 else 1

theorem fgEndsPot_look (p : Fin 1 × Fin 3) (x : Fin 1 × Fin 3) :
    fgEndsPot p (some x) ≤ fgEndsPot p none ∧
      (fgEndsPot p none ≠ 0 → fgEndsPot p (some x) < fgEndsPot p none) := by
  unfold fgEndsPot
  split_ifs <;> simp_all

theorem fgEndsPot_move (p : Fin 1 × Fin 3) (q x : Option (Fin 1 × Fin 3)) :
    fgEndsPot (0, 1) x ≤ fgEndsPot p q ∧
      (fgEndsPot p q ≠ 0 → fgEndsPot (0, 1) x < fgEndsPot p q) := by
  have h : fgEndsPot (0, 1) x = 0 := by simp [fgEndsPot]
  omega

theorem fgEndsPot_le_two (p : Fin 1 × Fin 3) (q : Option (Fin 1 × Fin 3)) :
    fgEndsPot p q ≤ 2 := by
  unfold fgEndsPot
  split_ifs <;> omega

theorem fgEndsPot_eq_zero (p : Fin 1 × Fin 3) (q : Option (Fin 1 × Fin 3))
    (h : fgEndsPot p q = 0) : p = (0, 1) := by
  unfold fgEndsPot at h
  split_ifs at h with h1
  exact h1

/-- **The centre rule gathers the two ends of the `1 × 3` path** under every ASYNC execution. -/
theorem fgCentreRule_solves (axes : GatherAxes) : fgSolves axes fgCentreRule fgEndsInstance := by
  refine ⟨?_, fun e => ?_⟩
  · cases h : axes.initial
    · exact trivial
    · exact fgEnds_injective
  have hI : ∀ t j, e.pend t j = none ∨ e.pend t j = some ((0 : Fin 1), (1 : Fin 3)) := by
    intro t
    induction t with
    | zero => exact fun j => Or.inl (e.pend_zero j)
    | succ t ih =>
      intro j
      by_cases ha : j ∈ e.active t
      · rcases h : e.pend t j with _ | x
        · exact Or.inr (by rw [(e.look t j ha h).1]; exact congrArg some (fgEnds_dest _ _ _ _))
        · exact Or.inl (e.move t j x ha h).2
      · rw [(e.idle t j ha).2]; exact ih j
  have hstep : ∀ t j, fgEndsPot (e.pos (t + 1) j) (e.pend (t + 1) j) ≤
      fgEndsPot (e.pos t j) (e.pend t j) ∧ (j ∈ e.active t →
        fgEndsPot (e.pos t j) (e.pend t j) ≠ 0 →
        fgEndsPot (e.pos (t + 1) j) (e.pend (t + 1) j) < fgEndsPot (e.pos t j) (e.pend t j)) := by
    intro t j
    by_cases ha : j ∈ e.active t
    · rcases hI t j with hn | hs
      · obtain ⟨hp1, hpos⟩ := e.look t j ha hn
        rw [hp1, hpos, hn]
        exact ⟨(fgEndsPot_look _ _).1, fun _ => (fgEndsPot_look _ _).2⟩
      · obtain ⟨hpos, hp1⟩ := e.move t j _ ha hs
        rw [hpos, hp1]
        exact ⟨(fgEndsPot_move _ _ _).1, fun _ => (fgEndsPot_move _ _ _).2⟩
    · obtain ⟨hpos, hp1⟩ := e.idle t j ha
      rw [hpos, hp1]
      exact ⟨le_rfl, fun h => absurd h ha⟩
  have hmono : ∀ j t t', t ≤ t' → fgEndsPot (e.pos t' j) (e.pend t' j) ≤
      fgEndsPot (e.pos t j) (e.pend t j) := by
    intro j t t' htt'
    induction t', htt' using Nat.le_induction with
    | base => exact le_rfl
    | succ t' _ ih => exact le_trans (hstep t' j).1 ih
  have hzero : ∀ j v T, fgEndsPot (e.pos T j) (e.pend T j) ≤ v →
      ∃ T', fgEndsPot (e.pos T' j) (e.pend T' j) = 0 := by
    intro j v
    induction v with
    | zero => exact fun T hT => ⟨T, by omega⟩
    | succ v ih =>
      intro T hT
      obtain ⟨t, hTt, ha⟩ := e.fair j T
      by_cases h0 : fgEndsPot (e.pos t j) (e.pend t j) = 0
      · exact ⟨t, h0⟩
      · have h1 := (hstep t j).2 ha h0
        have h2 := hmono j T t hTt
        exact ih (t + 1) (by omega)
  have hev : ∀ j, ∃ T, ∀ t, T ≤ t → e.pos t j = ((0 : Fin 1), (1 : Fin 3)) := by
    intro j
    obtain ⟨T, hT⟩ := hzero j 2 0 (fgEndsPot_le_two _ _)
    refine ⟨T, fun t ht => ?_⟩
    have h := hmono j T t ht
    rw [hT] at h
    exact fgEndsPot_eq_zero _ (e.pend t j) (by omega)
  choose Tj hTj using hev
  exact ⟨Finset.univ.sup Tj, ((0 : Fin 1), (1 : Fin 3)), fun t ht j =>
    hTj j t (le_trans (Finset.le_sup (Finset.mem_univ j)) ht)⟩

/-- With the idle rule every robot computes its own node. -/
theorem fgdest_idle (μ : Common.Multiplicity) {n m k : ℕ} (c : Fin k → Fin n × Fin m)
    (p : Fin n × Fin m) (φ : fgGraph n m ≃g fgGraph n m) : fgdest μ fgIdleRule c p φ = p := by
  unfold fgdest
  simp [fgIdleRule]

/-- **The idle rule fails** on every start with two occupied nodes. -/
theorem fgIdleRule_not_solves (axes : GatherAxes) (w : FGInstance)
    (h : ∃ i j, w.start i ≠ w.start j) : ¬ fgSolves axes fgIdleRule w := by
  rintro ⟨-, hsol⟩
  obtain ⟨i, j, hij⟩ := h
  have hc : ∀ s, fgSyncCfg axes w fgIdleRule (fun _ => RelIso.refl _) s = w.start := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      funext j
      simp only [fgSyncCfg, fgdest_idle]
      rw [ih]
  obtain ⟨T, x, hT⟩ := hsol (fgSyncExec axes w fgIdleRule (fun _ => RelIso.refl _))
  have hi : fgSyncCfg axes w fgIdleRule (fun _ => RelIso.refl _) (T / 2) i = x := hT T le_rfl i
  have hj : fgSyncCfg axes w fgIdleRule (fun _ => RelIso.refl _) (T / 2) j = x := hT T le_rfl j
  rw [hc] at hi hj
  exact hij (hi.trans hj.symm)

/-- **Non-vacuity in the assembled model**: the `1 × 3` start is admitted, the centre rule solves
it and the idle rule does not. -/
theorem fgAsync_nonvacuous (axes : GatherAxes) (goal : GatherGoal) :
    (assembleFiniteGridAsync axes goal).admits fgCentreRule fgEndsInstance ∧
      (assembleFiniteGridAsync axes goal).Solves fgCentreRule fgEndsInstance ∧
      ¬ (assembleFiniteGridAsync axes goal).Solves fgIdleRule fgEndsInstance :=
  ⟨(fgCentreRule_solves axes).1, fgCentreRule_solves axes,
    fgIdleRule_not_solves axes fgEndsInstance ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩⟩

/-- The `1 × 3` start is in the class of the result (odd × odd). -/
theorem fgEnds_solvable : fgSolvableStart fgEndsInstance :=
  ⟨fun h => h.1 ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩, fun h => absurd h.1 (by decide)⟩

/-! ## Non-vacuity of the lower bound's classes -/

/-- The `1 × 2` grid with both nodes occupied (edge-axis symmetric). -/
def fgPairInstance : FGInstance where
  n := 1
  m := 2
  one_le_n := le_rfl
  n_le_m := by norm_num
  k := 2
  one_le_k := by norm_num
  start := ![(0, 0), (0, 1)]

theorem fgPair_admitted : Function.Injective fgPairInstance.start :=
  (by decide : Function.Injective (![(0, 0), (0, 1)] : Fin 2 → Fin 1 × Fin 2))

theorem fgPair_thm2 : thm2Start fgPairInstance :=
  ⟨fun h => by obtain ⟨-, r, hr⟩ := h; change 2 = 2 * r + 1 at hr; omega,
    Or.inr (Or.inr ⟨⟨1, rfl⟩, by decide⟩)⟩

/-- The `2 × 2` grid with two opposite corners occupied. -/
def fgDiagInstance : FGInstance where
  n := 2
  m := 2
  one_le_n := by norm_num
  n_le_m := le_rfl
  k := 2
  one_le_k := by norm_num
  start := ![(0, 0), (1, 1)]

theorem fgDiag_admitted : Function.Injective fgDiagInstance.start :=
  (by decide : Function.Injective (![(0, 0), (1, 1)] : Fin 2 → Fin 2 × Fin 2))

theorem fgDiag_thm4 : thm4Start fgDiagInstance := ⟨rfl, rfl, by decide⟩

end MobilityMatters.Assemble.ObliviousGraphGathering
