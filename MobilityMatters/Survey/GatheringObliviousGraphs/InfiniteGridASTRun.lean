module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.InfiniteGridRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.CoversLen
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EpochsfitMulLeCommon

@[expose] public section

/-!
# Infinite grid, round robin: rules from symmetric target relations, and runs

Source: [Cicerone2025Gathering] section 6 pp.19-23 (algorithm `A_ST`, Theorem 5 p.21); the robots
are disoriented: the frame is one of the 8 symmetries of the grid fixing the robot's node, chosen
by the adversary per activation (hub engine finding E4).  Subtask of #1155 (`grid_AST_claim`).

* `Targets`: a target relation, the nodes the active robot on `p` may move to when the occupied
  nodes are `S`; `Symmetric`: invariant under the isometries `iso g v` of the grid; `Local`:
  every target set contains a move of the engine (stay or one unit step).
* `ruleOf T`: the engine rule of `T` (a move whose displacement is a target of the origin in the
  occupied nodes of the view).
* `IsTRun T pos act`: an abstract run, the active robot lands on a target, the others stay;
  `rrAct π hk`: round robin, the robot `π (t mod k)` is active in round `t`.
* **`solves_of_runs`**: if every round-robin run of `T` from a start of `notUST` has all robots on
  one node from round `B w * k` on, then `ruleOf T` solves every such start in the model
  `model_infinite_grid_rr` (axes `infiniteGridRrAxes`) within `B w` epochs.

| Source | Lean name | Status |
| --- | --- | --- |
| frames, E4; round robin p.3 | `solves_of_runs` | PROVED (bridge lemma; the run hypothesis `hrun` is the input of the sibling tasks) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTRun

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Schedule

/-- A **target relation**: for the occupied nodes `S` and the node `p` of the active robot, the
nodes the robot may move to. -/
abbrev Targets : Type := Finset (ℤ × ℤ) → (ℤ × ℤ) → Set (ℤ × ℤ)

/-- The isometry `x ↦ v + gsym g x` of the grid. -/
def iso (g : Bool × Bool × Bool) (v : ℤ × ℤ) (x : ℤ × ℤ) : ℤ × ℤ := v + gsym g x

/-- **Invariance** under the isometries of the grid (translations and the 8 symmetries). -/
def Symmetric (T : Targets) : Prop :=
  ∀ (g : Bool × Bool × Bool) (v : ℤ × ℤ) (S : Finset (ℤ × ℤ)) (p q : ℤ × ℤ),
    q ∈ T S p → iso g v q ∈ T (S.image (iso g v)) (iso g v p)

/-- Every target set contains a move of the engine: stay or one unit step. -/
def Local (T : Targets) : Prop :=
  ∀ (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ), ∃ m : GMove, p + m.delta ∈ T S p

/-- The occupied nodes a view shows (empty for a view with infinitely many occupied nodes, which
no execution produces). -/
noncomputable def viewSet (f : (ℤ × ℤ) → ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact if h : {z | f z ≠ 0}.Finite then h.toFinset else ∅

/-- **The rule of a target relation**: a move whose displacement is a target of the origin in the
occupied nodes of the view (stay if there is none). -/
noncomputable def ruleOf (T : Targets) : GRule := by
  classical
  exact ⟨fun f => if h : ∃ m : GMove, (0, 0) + m.delta ∈ T (viewSet f) (0, 0) then h.choose
    else GMove.stay⟩

/-- Round robin, abstractly: the robot `π (t mod k)` is active in round `t`. -/
def rrAct {k : ℕ} (π : Equiv.Perm (Fin k)) (hk : 0 < k) (t : ℕ) : Fin k :=
  π ⟨t % k, Nat.mod_lt _ hk⟩

/-- A **run** of a target relation: the active robot lands on a target, the others stay. -/
structure IsTRun (T : Targets) {k : ℕ} (pos : ℕ → Fin k → ℤ × ℤ) (act : ℕ → Fin k) : Prop where
  lands : ∀ t, pos (t + 1) (act t) ∈ T (occupied (pos t)) (pos t (act t))
  stays : ∀ t r, r ≠ act t → pos (t + 1) r = pos t r

/-! ## Helpers: the grid symmetries, views and executions -/

/-- The grid symmetry `gsym g` fixes the origin: sign flips and the coordinate swap all send `0` to `0`. Holds for every `g : Bool × Bool × Bool`. -/
theorem gsym_zero (g : Bool × Bool × Bool) : gsym g 0 = 0 := by
  obtain ⟨a, b, c⟩ := g
  cases a <;> cases b <;> cases c <;> simp [gsym]

/-- The grid symmetry `gsym g` is surjective: every target node `y` has a preimage `z` with `gsym g z = y`, obtained by undoing the coordinate swap and sign flips of `g`. -/
theorem gsym_surj (g : Bool × Bool × Bool) (y : ℤ × ℤ) : ∃ z, gsym g z = y := by
  obtain ⟨a, b, c⟩ := g
  obtain ⟨y1, y2⟩ := y
  refine ⟨if a then ((if c then -y2 else y2), (if b then -y1 else y1))
    else ((if b then -y1 else y1), (if c then -y2 else y2)), ?_⟩
  cases a <;> cases b <;> cases c <;> simp [gsym]

/-- The grid symmetry `gsym g` is injective: it only swaps coordinates and flips signs, so equal images force equal inputs for every `g : Bool × Bool × Bool`. -/
theorem gsym_inj (g : Bool × Bool × Bool) : Function.Injective (gsym g) := by
  obtain ⟨a, b, c⟩ := g
  rintro ⟨z1, z2⟩ ⟨z1', z2'⟩ h
  cases a <;> cases b <;> cases c <;> simp [gsym, Prod.ext_iff] at h ⊢ <;> omega

/-- The isometry `iso g v` (translation by `v` composed with the symmetry `gsym g`) is injective, since `gsym g` is injective (`gsym_inj`) and translation by `v` cancels on the left. -/
theorem iso_inj (g : Bool × Bool × Bool) (v : ℤ × ℤ) : Function.Injective (iso g v) := by
  intro z z' h
  exact gsym_inj g (add_left_cancel (a := v) h)

/-- A view without multiplicity detection shows a node iff its image is occupied. -/
theorem gview_ne_zero_iff {k : ℕ} (c : Fin k → ℤ × ℤ) (p : ℤ × ℤ) (g : Bool × Bool × Bool)
    (z : ℤ × ℤ) : gview .none c p g z ≠ 0 ↔ iso g p z ∈ occupied c := by
  simp only [gview, cap, gcount, iso, occupied, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h
    have h' : (Finset.univ.filter (fun j => c j = p + gsym g z)).card ≠ 0 := by
      intro h0; rw [h0] at h; simp at h
    obtain ⟨j, hj⟩ := Finset.card_ne_zero.1 h'
    exact ⟨j, (Finset.mem_filter.1 hj).2⟩
  · rintro ⟨j, hj⟩
    have hpos : 0 < (Finset.univ.filter (fun j => c j = p + gsym g z)).card :=
      Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
    omega

/-- **Step (1)**: the occupied nodes of the view, moved back by the frame, are the occupied
nodes. -/
theorem viewSet_gview {k : ℕ} (c : Fin k → ℤ × ℤ) (p : ℤ × ℤ) (g : Bool × Bool × Bool) :
    (viewSet (gview .none c p g)).image (iso g p) = occupied c := by
  classical
  have hset : {z | gview .none c p g z ≠ 0} = iso g p ⁻¹' ↑(occupied c) := by
    ext z; exact gview_ne_zero_iff c p g z
  have hfin : {z | gview .none c p g z ≠ 0}.Finite := by
    rw [hset]; exact (occupied c).finite_toSet.preimage (iso_inj g p).injOn
  ext x
  simp only [viewSet, hfin, dite_true, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (gview_ne_zero_iff c p g z).1 hz
  · intro hx
    obtain ⟨z, hz⟩ := gsym_surj g (x - p)
    have hzx : iso g p z = x := by simp [iso, hz]
    exact ⟨z, (gview_ne_zero_iff c p g z).2 (hzx ▸ hx), hzx⟩

/-- **Step (2)**: the rule of a symmetric, local target relation moves the robot to a target. -/
theorem ruleOf_dest (T : Targets) (hT : Symmetric T) (hL : Local T) {k : ℕ}
    (c : Fin k → ℤ × ℤ) (p : ℤ × ℤ) (g : Bool × Bool × Bool) :
    gdest .none (ruleOf T) c p g ∈ T (occupied c) p := by
  classical
  have hex : ∃ m : GMove, (0, 0) + m.delta ∈ T (viewSet (gview .none c p g)) (0, 0) := hL _ _
  have hmove : (ruleOf T).move (gview .none c p g) = hex.choose := by
    simp only [ruleOf]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  have h2 := hT g p _ _ _ hex.choose_spec
  rw [viewSet_gview] at h2
  have e1 : iso g p (0, 0) = p := by
    show p + gsym g 0 = p
    rw [gsym_zero, add_zero]
  have e2 : iso g p ((0, 0) + hex.choose.delta) = gdest .none (ruleOf T) c p g := by
    show p + gsym g (0 + hex.choose.delta) = p + gsym g ((ruleOf T).move _).delta
    rw [hmove, zero_add]
  rw [e1, e2] at h2
  exact h2

/-- **Step (3)**: every execution of `ruleOf T` in the variant is a round-robin run of `T`. -/
theorem exec_isTRun (T : Targets) (hT : Symmetric T) (hL : Local T) (w : GInstance)
    (e : GExecution infiniteGridRrAxes w (ruleOf T)) :
    ∃ π : Equiv.Perm (Fin w.k), IsTRun T e.pos (rrAct π w.one_le) ∧
      ∀ t, e.active t = {rrAct π w.one_le t} := by
  have hs : IsSequential e.active ∧ RoundRobin e.active := e.sched
  obtain ⟨π, hπ⟩ := hs.2
  have hact : ∀ t, e.active t = {rrAct π w.one_le t} := fun t => hπ t _ rfl
  refine ⟨π, ⟨fun t => ?_, fun t r hr => ?_⟩, hact⟩
  · have hmem : rrAct π w.one_le t ∈ e.active t := by rw [hact]; rfl
    rw [e.step_active t _ hmem]
    exact ruleOf_dest T hT hL (e.pos t) (e.pos t (rrAct π w.one_le t))
      (e.frame t (rrAct π w.one_le t))
  · apply e.step_idle t r
    rw [hact]
    exact hr

/-! ## Epochs of a sequential schedule (as `HypercubeAHExec.lean`) -/

/-- Under a sequential schedule an epoch `[s, e)` has at least `k` rounds. -/
theorem covers_len' {k : ℕ} {σ : RoundSchedule (Fin k)} (hseq : ∀ t, ∃ a, σ t = {a})
    {s e : ℕ} (hc : Covers σ s e) : k ≤ e - s :=
  Shared.CoversLen.covers_len_of_sequential hseq hc

/-- `m` epochs need `m k` rounds. -/
theorem epochsFit_mul_le' {k : ℕ} {σ : RoundSchedule (Fin k)} (hseq : ∀ t, ∃ a, σ t = {a})
    {m T : ℕ} (h : EpochsFit σ m T) : m * k ≤ T  :=
  Shared.EpochsfitMulLeCommon.epochsFit_mul_le_of_sequential hseq h

/-- Under a sequential schedule `σ` on `Fin k` (every `σ t` is a singleton), the number of epochs fitting within `T` rounds, `epochsWithin σ T`, is at most `T / k`: `m` epochs need at least `m * k` rounds (`epochsFit_mul_le'`). No positivity hypothesis on `k` is needed. -/
theorem epochsWithin_le_div' {k : ℕ} {σ : RoundSchedule (Fin k)} (hseq : ∀ t, ∃ a, σ t = {a})
    (T : ℕ) : epochsWithin σ T ≤ T / k :=
  Shared.EpochsfitMulLeCommon.epochsWithin_le_div_of_sequential hseq T

/-- **From runs to the engine**: if every round-robin run of a symmetric, local target relation
from a start of `notUST` has all robots on one node from round `B w * k` on, its rule solves every
such start, and every execution takes at most `B w` epochs. -/
theorem solves_of_runs (T : Targets) (hT : Symmetric T) (hL : Local T) (B : GInstance → ℕ)
    (hrun : ∀ w : GInstance, notUST w → ∀ (π : Equiv.Perm (Fin w.k)) (pos : ℕ → Fin w.k → ℤ × ℤ),
      pos 0 = w.start → IsTRun T pos (rrAct π w.one_le) →
      ∃ x : ℤ × ℤ, ∀ t, B w * w.k ≤ t → ∀ j, pos t j = x)
    (w : GInstance) (hw : notUST w) :
    gSolves infiniteGridRrAxes (ruleOf T) w ∧ gTimeBounded infiniteGridRrAxes (ruleOf T) w ∧
      gTime infiniteGridRrAxes (ruleOf T) w ≤ B w := by
  have hall : ∀ e : GExecution infiniteGridRrAxes w (ruleOf T),
      Gathers e.pos ∧ gEpochTime e ≤ B w := by
    intro e
    obtain ⟨π, hrun', hact⟩ := exec_isTRun T hT hL w e
    obtain ⟨x, hx⟩ := hrun w hw π e.pos e.start hrun'
    refine ⟨⟨B w * w.k, x, hx⟩, ?_⟩
    have hseq : ∀ t, ∃ a, e.active t = {a} := fun t => ⟨_, hact t⟩
    have hG : gatherRoundOf e.pos ≤ B w * w.k := Nat.sInf_le ⟨x, hx⟩
    calc gEpochTime e ≤ gatherRoundOf e.pos / w.k := epochsWithin_le_div' hseq _
      _ ≤ B w * w.k / w.k := Nat.div_le_div_right hG
      _ = B w := Nat.mul_div_cancel _ w.one_le
  exact ⟨⟨trivial, fun e => (hall e).1⟩, ⟨B w, hall⟩, Nat.sInf_le hall⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTRun
