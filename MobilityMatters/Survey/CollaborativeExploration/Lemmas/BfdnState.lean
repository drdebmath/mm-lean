module

public import MobilityMatters.Assemble.CollaborativeExploration
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PortTree
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PortRuleEngine
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The state and the program of breadth-first depth-next, shared by two rows

The declarations that the files `Rows/TreeGlobal/Bfdn.lean` and `Rows/TreeAsyncGlobal/Bfdn.lean` had
in common (hub task 6422, follow-up of 6341), in the namespace of the first file, which the second
one (namespace `Rows.Bfdn.Async`) sees by nesting.

| source | Lean name | status |
|---|---|---|
| [Cosson2023BFDN] Algorithm 1, p. 6: the state of the team | `St`, `St.init`, `openS`, `load`, `exists_anchor`, `asg`, `transit`, `npos`, `rem` | DEFINED |
| [Cosson2023BFDN] Section 3, p. 8: the open nodes of a depth | `U`, `mem_U`, `mem_openS`, `rem_asg_self`, `rem_asg_ne` | PROVED (helper lemmas) |
| [Cosson2023BFDN] Lemma 2, p. 7: harmonic sums | `harm_pow`, `harm_le`, `log2_le_log2` | PROVED (helper lemmas) |
| the program of a rule on the global view, now in `Lemmas/PortRuleEngine.lean` (hub task 6430) | `BfdnRule`, `bfdnProg` (abbreviations), `outV`, `lightE`, `viewE`, `move_toAct`, `lights_viewE` (exports), `engine_step` (with the label kept) | PROVED (no paper statement) |

Not shared, because the two files differ in their hypotheses: `rea`, `act`, `mv`, `W`, `Ph`, `g`,
`step`, `Good`, `rule`, `stOf` (the asynchronous version has a set of active robots and no depth or
degree parameter).
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Rows.Bfdn

open MobilityMatters.Survey.CollaborativeExploration.PortTree (Nd nxt rd toAct)


/-- **The state of the team**, which every robot computes from the shared history: the visited
nodes `vis`, the nodes `kn` whose child ports `cs` are known, the position `pos`, the anchor `anc`
and the breadth-first flag `bf` of every robot (named by its label), and three counters used in the
analysis: `cnt d` anchor assignments at depth `d`, `idle` idle robot-rounds, `tm` rounds. -/
structure St where
  /-- the visited nodes -/
  vis : Finset (List ℕ)
  /-- the nodes whose child ports are known -/
  kn : Finset (List ℕ)
  /-- the known child ports -/
  cs : List ℕ → Finset ℕ
  /-- the positions -/
  pos : ℕ → List ℕ
  /-- the anchors -/
  anc : ℕ → List ℕ
  /-- the robot is on its way to its anchor, or has just reached it -/
  bf : ℕ → Prop
  /-- the number of anchor assignments at each depth -/
  cnt : ℕ → ℕ
  /-- the number of idle robot-rounds -/
  idle : ℕ
  /-- the number of rounds -/
  tm : ℕ

/-- The initial state: every robot at the root. -/
def St.init : St where
  vis := {[]}
  kn := ∅
  cs := fun _ => ∅
  pos := fun _ => []
  anc := fun _ => []
  bf := fun _ => False
  cnt := fun _ => 0
  idle := 0
  tm := 0

open Classical in
/-- **The open nodes**: visited nodes with a dangling child port, or whose child ports are not yet
known to the team (nodes first reached in the last round). -/
noncomputable def openS (s : St) : Finset (List ℕ) :=
  s.vis.filter fun p => p ∉ s.kn ∨ ∃ q ∈ s.cs p, q :: p ∉ s.vis

open Classical in
/-- The number of robots anchored at `v`. -/
noncomputable def load (K : Finset ℕ) (s : St) (v : List ℕ) : ℕ :=
  (K.filter fun i => s.anc i = v).card

/-- The choice of `Reanchor`: an open node of least depth and, among these, of least load. -/
theorem exists_anchor (O : Finset (List ℕ)) (f : List ℕ → ℕ) (h : O.Nonempty) :
    ∃ v ∈ O, (∀ u ∈ O, v.length ≤ u.length) ∧ ∀ u ∈ O, u.length = v.length → f v ≤ f u := by
  classical
  obtain ⟨a, ha, hmin⟩ := O.exists_min_image List.length h
  obtain ⟨v, hv, hv2⟩ := (O.filter fun u => u.length = a.length).exists_min_image f
    ⟨a, by simp [ha]⟩
  rw [Finset.mem_filter] at hv
  refine ⟨v, hv.1, fun u hu => hv.2 ▸ hmin u hu, fun u hu hl => hv2 u ?_⟩
  rw [Finset.mem_filter]
  exact ⟨hu, hl.trans hv.2⟩

/-- The state after robot `i` is given the anchor `v`. -/
noncomputable def asg (s : St) (i : ℕ) (v : List ℕ) : St :=
  { s with
    anc := Function.update s.anc i v
    bf := Function.update s.bf i True
    cnt := Function.update s.cnt v.length (s.cnt v.length + 1) }

/-- Robot `i` makes a breadth-first move: it has not reached its anchor. -/
def transit (s : St) (i : ℕ) : Prop := s.bf i ∧ ∃ q, (q :: s.pos i) <:+ s.anc i

/-- The position after the move `a`. -/
def npos (p : List ℕ) : Option ℕ → List ℕ
  | some q => q :: p
  | none => p.tail


open Classical in
/-- The breadth-first moves robot `i` still has to make. -/
noncomputable def rem (s : St) (i : ℕ) : ℕ :=
  if s.bf i then (s.anc i).length - (s.pos i).length else 0

open Classical in
/-- The open nodes of depth `d`. -/
noncomputable def U (d : ℕ) (s : St) : Finset (List ℕ) := (openS s).filter fun p => p.length = d

/-- If robot `i` is at the root (`s.pos i = []`), then after giving it the anchor `v`, its remaining breadth-first moves are `v.length`: `rem (asg s i v) i = v.length`. -/
theorem rem_asg_self {i : ℕ} (v : List ℕ) (hp : s.pos i = []) : rem (asg s i v) i = v.length := by
  simp [rem, asg, hp]

/-- Giving robot `i` the anchor `v` leaves the remaining breadth-first moves of every other robot `j ≠ i` unchanged: `rem (asg s i v) j = rem s j`. -/
theorem rem_asg_ne {i j : ℕ} (v : List ℕ) (hj : j ≠ i) : rem (asg s i v) j = rem s j := by
  have h1 : (asg s i v).bf j = s.bf j := by simp [asg, hj]
  have h2 : (asg s i v).anc j = s.anc j := by simp [asg, hj]
  unfold rem
  rw [h2]
  by_cases hb : s.bf j
  · rw [ite_eq_left hb, ite_eq_left (h1 ▸ hb)]; rfl
  · rw [ite_eq_right hb, ite_eq_right (h1 ▸ hb)]


section
variable {ch : List ℕ → Finset ℕ} {s : St}

/-- Assuming `hk : ∀ p ∈ s.kn, s.cs p = ch p`, a node `p` is open (`p ∈ openS s`) exactly when it is visited (`p ∈ s.vis`) and either it is not yet known (`p ∉ s.kn`) or it has a child port `q ∈ ch p` whose child `q :: p` is not visited. -/
theorem mem_openS (hk : ∀ p ∈ s.kn, s.cs p = ch p) {p : List ℕ} :
    p ∈ openS s ↔ p ∈ s.vis ∧ (p ∉ s.kn ∨ ∃ q ∈ ch p, q :: p ∉ s.vis) := by
  classical
  unfold openS
  rw [Finset.mem_filter]
  by_cases h : p ∈ s.kn
  · rw [hk p h]
  · simp [h]
end

/-- Membership in the open nodes of depth `d`: `p ∈ U d s` holds exactly when `p` is open in `s` (`p ∈ openS s`) and `p` has depth `d` (`p.length = d`). This is the defining filter for `U`, with all of `s`, `d` and `p` implicit. -/
theorem mem_U {s : St} {d : ℕ} {p : List ℕ} : p ∈ U d s ↔ p ∈ openS s ∧ p.length = d := by
  classical
  simp [U]

/-- A harmonic-type bound over a power of two: for every `k` and `j`, the sum of the integer divisions `k / (u + 1)` over `u` in `Finset.range (2 ^ j)` is at most `k * (j + 1)`. The sum is proved by induction on `j`, splitting the range for `2 ^ (j + 1)` into two blocks of size `2 ^ j` and bounding each summand in the second block by `k / 2 ^ j`. -/
theorem harm_pow (k j : ℕ) : ∑ u ∈ Finset.range (2 ^ j), k / (u + 1) ≤ k * (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have : ∑ x ∈ Finset.range (2 ^ j), k / (2 ^ j + x + 1) ≤ k := by
      calc ∑ x ∈ Finset.range (2 ^ j), k / (2 ^ j + x + 1)
          ≤ ∑ _x ∈ Finset.range (2 ^ j), k / 2 ^ j :=
            Finset.sum_le_sum fun x _ => Nat.div_le_div_left (by omega) (by positivity)
        _ = 2 ^ j * (k / 2 ^ j) := by simp
        _ ≤ k := Nat.mul_div_le _ _
    calc _ ≤ k * (j + 1) + k := add_le_add ih this
      _ = _ := by ring

/-- A harmonic-type bound for an arbitrary range: for every `k` and `m`, the sum of the integer divisions `k / (u + 1)` over `u` in `Finset.range m` is at most `k * (Nat.log2 m + 2)`. It follows from `harm_pow` by enlarging the range to `Finset.range (2 ^ (Nat.log2 m + 1))`, which contains `m` since `m ≤ 2 ^ (Nat.log2 m + 1)`. -/
theorem harm_le (k m : ℕ) : ∑ u ∈ Finset.range m, k / (u + 1) ≤ k * (Nat.log2 m + 2) := by
  have h : m ≤ 2 ^ (Nat.log2 m + 1) := by
    rw [Nat.log2_eq_log_two]; exact (Nat.lt_pow_succ_log_self (by norm_num) m).le
  exact (Finset.sum_le_sum_of_subset (Finset.range_mono h)).trans (harm_pow k _)

/-- Monotonicity of the base-two logarithm on natural numbers: if `a ≤ b` (hypothesis `h`), then `Nat.log2 a ≤ Nat.log2 b`. The arguments `a` and `b` are implicit. -/
theorem log2_le_log2 {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right h

/-! ## The program of a rule, on the global view -/

export MobilityMatters.Survey.CollaborativeExploration.PortRule
  (outV lightE viewE move_toAct lights_viewE)

/-- A rule of a robot (the rule of `PortRule`). -/
abbrev BfdnRule := MobilityMatters.Survey.CollaborativeExploration.PortRule.Rule

open MobilityMatters.Assemble.GraphAgents in
/-- **The program of a rule**: the register is the only memory, and holds the shared map. -/
noncomputable abbrev bfdnProg (r : BfdnRule) : GraphUniformProgram :=
  MobilityMatters.Survey.CollaborativeExploration.PortRule.prog r

section

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound

variable {r : BfdnRule} {w : GraphAgentInstance}
  {e : RelaxedExecution (graphAgentSystem w ((bfdnProg r).runProgram w.team))
    (((bfdnProg r).runProgram w.team).toAlgorithm w)}

/-- One round of a robot on the global step, with its label kept. -/
theorem engine_step (t : ℕ) (i : Fin ((bfdnProg r).runProgram w.team).agents)
    (hf : (e.viewAs true).FollowsStep t i) (ha : i ∈ e.sched t) :
    (e.conf (t + 1) i).1.1 =
        (outV r w.D (viewE e t i)).2.elim (e.conf t i).1.1 (nxt w (e.conf t i).1.1) ∧
      rd (lightE e (t + 1) i) = ((rd (lightE e t i)).1, (outV r w.D (viewE e t i)).1) ∧
      (lightE e (t + 1) i).label = (lightE e t i).label :=
  ⟨(MobilityMatters.Survey.CollaborativeExploration.PortRule.engine_step t i hf ha).1,
    (MobilityMatters.Survey.CollaborativeExploration.PortRule.engine_step t i hf ha).2,
    MobilityMatters.Survey.CollaborativeExploration.PortRule.engine_label t i hf ha⟩

end

end MobilityMatters.Survey.CollaborativeExploration.Rows.Bfdn
