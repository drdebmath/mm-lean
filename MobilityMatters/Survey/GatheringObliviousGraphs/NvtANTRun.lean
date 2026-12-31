module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.NonVertexTransitiveRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.CoversLen
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EpochsfitMulLeCommon

@[expose] public section

/-!
# Graphs that are not vertex-transitive, round robin: rules from symmetric target relations

Source: [Cicerone2025NonVertexTransitive] §2 p.3 (robots, LCM cycle, round robin), §3.2 p.5
(canonical labelling: the robots agree on everything an automorphism preserves); the robots are
disoriented: the frame is an automorphism of `G` chosen by the adversary per activation, and a
move goes along one edge or nowhere (hub engine finding E4, `ndest`).  Subtask of #1156
(`nvt_ANT_claim`).

* `NTargets`: a target relation, the nodes the active robot on `p` may move to when the graph is
  `G` on `Fin n` and the occupied nodes are `S`; `Symmetric`: invariant under every automorphism
  of `G`; `Local`: every target set contains `p` or a neighbour of `p`.
* `ruleOf T`: the engine rule of `T` (a target of the robot's own node, in the occupied nodes of
  the view, that is that node or a neighbour; stay if there is none).
* `IsTRun T G pos act`: an abstract run, the active robot lands on a target, the others stay;
  `rrAct π hk`: round robin, the robot `π (t mod k)` is active in round `t`.
* **`solves_of_runs`**: if every round-robin run of `T` from a start of the class `P` has all
  robots on one node from round `B w * k` on, then `ruleOf T` solves every such start in the
  engine `assembleNVT` with the axes `nvtRrAxes`, and every execution takes at most `B w` epochs.

| Source | Lean name | Status |
| --- | --- | --- |
| frames (E4), one edge per move, round robin p.3 | `solves_of_runs` | PROVED (bridge lemma; the run hypothesis `hrun` is the input of the sibling task #1163) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.NvtANTRun

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Schedule

/-- A **target relation**: for the graph `G` on `Fin n`, the occupied nodes `S` and the node `p`
of the active robot, the nodes the robot may move to. -/
abbrev NTargets : Type :=
  (n : ℕ) → SimpleGraph (Fin n) → Finset (Fin n) → Fin n → Set (Fin n)

/-- **Invariance** under the automorphisms of the graph. -/
def Symmetric (T : NTargets) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (φ : G ≃g G) (S : Finset (Fin n)) (p q : Fin n),
    q ∈ T n G S p → φ q ∈ T n G (S.image φ) (φ p)

/-- Every target set contains a move of the engine: stay, or go to a neighbour. -/
def Local (T : NTargets) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (p : Fin n),
    ∃ q ∈ T n G S p, q = p ∨ G.Adj p q

/-- The occupied nodes a view shows. -/
noncomputable def viewSet {n : ℕ} (f : Fin n → ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun z => f z ≠ 0)

/-- **The rule of a target relation**: from the robot's own node `p` in the frame, a target of
`p` in the occupied nodes of the view that is `p` or a neighbour of `p` (stay if there is none). -/
noncomputable def ruleOf (T : NTargets) : NRule := by
  classical
  exact ⟨fun n G p f =>
    if h : ∃ q, q ∈ T n G (viewSet f) p ∧ (q = p ∨ G.Adj p q) then h.choose else p⟩

/-- Round robin, abstractly: the robot `π (t mod k)` is active in round `t`. -/
def rrAct {k : ℕ} (π : Equiv.Perm (Fin k)) (hk : 0 < k) (t : ℕ) : Fin k :=
  π ⟨t % k, Nat.mod_lt _ hk⟩

/-- The occupied nodes of a placement. -/
def occupiedN {n k : ℕ} (s : Fin k → Fin n) : Finset (Fin n) := Finset.univ.image s

/-- A **run** of a target relation on the graph `G`: the active robot lands on a target, the
others stay. -/
structure IsTRun (T : NTargets) {n k : ℕ} (G : SimpleGraph (Fin n)) (pos : ℕ → Fin k → Fin n)
    (act : ℕ → Fin k) : Prop where
  lands : ∀ t, pos (t + 1) (act t) ∈ T n G (occupiedN (pos t)) (pos t (act t))
  stays : ∀ t r, r ≠ act t → pos (t + 1) r = pos t r

/-! ## Helpers: views through a frame, executions and epochs -/

/-- A view without multiplicity detection shows the node `z` of the frame iff its image is
occupied. -/
theorem mem_viewSet_nview {n k : ℕ} {G : SimpleGraph (Fin n)} (c : Fin k → Fin n)
    (φ : G ≃g G) (z : Fin n) : z ∈ viewSet (nview .none c φ) ↔ φ z ∈ occupiedN c := by
  classical
  have hv : z ∈ viewSet (nview .none c φ) ↔ nview .none c φ z ≠ 0 := by
    unfold viewSet
    simp
  rw [hv]
  simp only [nview, cap, ncount, occupiedN, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h
    have h' : (Finset.univ.filter (fun j => c j = φ z)).card ≠ 0 := by
      intro h0; rw [h0] at h; simp at h
    obtain ⟨j, hj⟩ := Finset.card_ne_zero.1 h'
    exact ⟨j, (Finset.mem_filter.1 hj).2⟩
  · rintro ⟨j, hj⟩
    have hpos : 0 < (Finset.univ.filter (fun j => c j = φ z)).card :=
      Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
    omega

/-- **Step (1)**: the occupied nodes of the view, moved by the frame, are the occupied nodes;
i.e. `viewSet (nview .none c φ) = (occupiedN c).image φ.symm`. -/
theorem viewSet_image {n k : ℕ} {G : SimpleGraph (Fin n)} (c : Fin k → Fin n) (φ : G ≃g G) :
    (viewSet (nview .none c φ)).image φ = occupiedN c := by
  ext x
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (mem_viewSet_nview c φ z).1 hz
  · intro hx
    refine ⟨φ.symm x, (mem_viewSet_nview c φ _).2 ?_, φ.apply_symm_apply x⟩
    rw [φ.apply_symm_apply]
    exact hx

/-- **Step (2)**: the rule of a symmetric, local target relation moves the robot to a target
(the adjacent target, or `p` itself when the chosen target is the robot's own node). -/
theorem ruleOf_dest (T : NTargets) (hT : Symmetric T) (hL : Local T) {n k : ℕ}
    (G : SimpleGraph (Fin n)) (c : Fin k → Fin n) (p : Fin n) (φ : G ≃g G) :
    ndest .none G (ruleOf T) c p φ ∈ T n G (occupiedN c) p := by
  classical
  have hex : ∃ q, q ∈ T n G (viewSet (nview .none c φ)) (φ.symm p) ∧
      (q = φ.symm p ∨ G.Adj (φ.symm p) q) := by
    obtain ⟨q, hq, h⟩ := hL n G (viewSet (nview .none c φ)) (φ.symm p)
    exact ⟨q, hq, h⟩
  have hmove : (ruleOf T).move n G (φ.symm p) (nview .none c φ) = hex.choose := by
    simp only [ruleOf]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨hq, hloc⟩ := hex.choose_spec
  have h2 := hT n G φ _ _ _ hq
  rw [viewSet_image, φ.apply_symm_apply] at h2
  unfold ndest
  rw [hmove]
  split_ifs with hadj
  · exact h2
  · rcases hloc with he | ha
    · rw [he, φ.apply_symm_apply] at h2
      exact h2
    · have h3 := φ.map_adj_iff.2 ha
      rw [φ.apply_symm_apply] at h3
      exact absurd h3 hadj

/-- **Step (3)**: every execution of `ruleOf T` in the variant is a round-robin run of `T`. -/
theorem exec_isTRun (T : NTargets) (hT : Symmetric T) (hL : Local T) (w : NInstance)
    (e : NExecution nvtRrAxes w (ruleOf T)) :
    ∃ π : Equiv.Perm (Fin w.k), IsTRun T w.G e.pos (rrAct π w.one_le) ∧
      ∀ t, e.active t = {rrAct π w.one_le t} := by
  have hs : IsSequential e.active ∧ RoundRobin e.active := e.sched
  obtain ⟨π, hπ⟩ := hs.2
  have hact : ∀ t, e.active t = {rrAct π w.one_le t} := fun t => hπ t _ rfl
  refine ⟨π, ⟨fun t => ?_, fun t r hr => ?_⟩, hact⟩
  · have hmem : rrAct π w.one_le t ∈ e.active t := by rw [hact]; rfl
    rw [e.step_active t _ hmem]
    exact ruleOf_dest T hT hL w.G (e.pos t) (e.pos t (rrAct π w.one_le t))
      (e.frame t (rrAct π w.one_le t))
  · apply e.step_idle t r
    rw [hact]
    exact hr

/-- Under a sequential schedule an epoch `[s, e)` has at least `k` rounds. -/
theorem covers_len_nvt {k : ℕ} {σ : RoundSchedule (Fin k)} (hseq : ∀ t, ∃ a, σ t = {a})
    {s e : ℕ} (hc : Covers σ s e) : k ≤ e - s :=
  Shared.CoversLen.covers_len_of_sequential hseq hc

/-- `m` epochs need `m k` rounds. -/
theorem epochsFit_mul_le_nvt {k : ℕ} {σ : RoundSchedule (Fin k)} (hseq : ∀ t, ∃ a, σ t = {a})
    {m T : ℕ} (h : EpochsFit σ m T) : m * k ≤ T  :=
  Shared.EpochsfitMulLeCommon.epochsFit_mul_le_of_sequential hseq h

theorem epochsWithin_le_div_nvt {k : ℕ} {σ : RoundSchedule (Fin k)}
    (hseq : ∀ t, ∃ a, σ t = {a}) (T : ℕ) : epochsWithin σ T ≤ T / k :=
  Shared.EpochsfitMulLeCommon.epochsWithin_le_div_of_sequential hseq T

/-- **From runs to the engine**: if every round-robin run of a symmetric, local target relation
from a start of the class `P` has all robots on one node from round `B w * k` on, its rule solves
every such start, and every execution takes at most `B w` epochs. -/
theorem solves_of_runs (T : NTargets) (hT : Symmetric T) (hL : Local T) (P : NInstance → Prop)
    (B : NInstance → ℕ)
    (hrun : ∀ w : NInstance, P w → ∀ (π : Equiv.Perm (Fin w.k)) (pos : ℕ → Fin w.k → Fin w.n),
      pos 0 = w.start → IsTRun T w.G pos (rrAct π w.one_le) →
      ∃ x : Fin w.n, ∀ t, B w * w.k ≤ t → ∀ j, pos t j = x)
    (w : NInstance) (hw : P w) :
    nSolves nvtRrAxes (ruleOf T) w ∧ nTimeBounded nvtRrAxes (ruleOf T) w ∧
      nTime nvtRrAxes (ruleOf T) w ≤ B w := by
  have hall : ∀ e : NExecution nvtRrAxes w (ruleOf T),
      Gathers e.pos ∧ nEpochTime e ≤ B w := by
    intro e
    obtain ⟨π, hrun', hact⟩ := exec_isTRun T hT hL w e
    obtain ⟨x, hx⟩ := hrun w hw π e.pos e.start hrun'
    refine ⟨⟨B w * w.k, x, hx⟩, ?_⟩
    have hseq : ∀ t, ∃ a, e.active t = {a} := fun t => ⟨_, hact t⟩
    have hG : gatherRoundOf e.pos ≤ B w * w.k := Nat.sInf_le ⟨x, hx⟩
    calc nEpochTime e ≤ gatherRoundOf e.pos / w.k := epochsWithin_le_div_nvt hseq _
      _ ≤ B w * w.k / w.k := Nat.div_le_div_right hG
      _ = B w := Nat.mul_div_cancel _ w.one_le
  exact ⟨⟨trivial, fun e => (hall e).1⟩, ⟨B w, hall⟩, Nat.sInf_le hall⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.NvtANTRun
