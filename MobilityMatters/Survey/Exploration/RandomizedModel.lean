module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import MobilityMatters.Graphs.Agents

@[expose] public section

/-!
# Randomized exploration with a node-count bound

The graphs of Aleliunas–Karp–Lipton–Lovász–Rackoff are taken as simple. There is one
agent on a finite connected static undirected graph, with arbitrary local port numbering
and start node. The read-only input is an upper bound on the number of nodes. The program
sees the current degree and chooses a local port using fresh randomness on each activation.
The visited set belongs to the verifier and is neither observable nor charged to the agent.

| Source | Lean name | Status |
|---|---|---|
| Aleliunas et al. (1979), §2, Thm. 4, p. 219 | `Model.ExpectedCoverBound` | STATED ONLY |
| Markov consequence of Thm. 4 with only a node-count bound | `cutoffGuarantee_of_expectedCoverBound` | PROVED (CONDITIONAL: Thm. 4) |
| Timed-walk sanity checks | `twoNode_move_then_halt`, `twoNode_immediate_halt`, `singleton_immediate_halt` | PROVED |
| Survey time/memory optimality and high-probability memory question | — | NOT STATED |

The stopping programs here are timed uniform walks. A deadline depending on the graph's
actual edge count would require additional input. The memory bound uses the supplied node
bound, which may be loose. Uniform sampling of a local port is a primitive. The port
charge accounts for storing the chosen port, and the controller charge counts its counter.
-/

namespace MobilityMatters.Survey.Exploration.RandomizedModel

open scoped BigOperators ENNReal

/-- A world includes a graph, any local port bijections, any start, and a read-only bound.
The start itself ensures that the graph has at least one node. -/
structure World where
  n : ℕ
  graph : SimpleGraph (Fin n)
  decAdj : DecidableRel graph.Adj
  connected : graph.Connected
  ports : @Graphs.PortNumbering _ graph (by letI := decAdj; infer_instance)
  start : Fin n
  bound : ℕ
  size_le_bound : n ≤ bound

/-- Each undirected edge is counted once. -/
def World.edges (w : World) : ℕ :=
  letI := w.decAdj
  w.graph.edgeFinset.card

/-- A finite verifier state of the random walk. -/
structure Snapshot (w : World) where
  node : Fin w.n
  visited : Finset (Fin w.n)

/-- Uniformly select one of the current node's local ports. -/
noncomputable def uniformPort (d : ℕ) (hd : 0 < d) : PMF (Fin d) :=
  PMF.ofFintype (fun _ => (d : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast hd.ne') (by simp))

/-- Every port of a node of positive degree `d` has probability `d⁻¹` under `uniformPort`. -/
theorem uniformPort_apply {d : ℕ} (hd : 0 < d) (p : Fin d) :
    uniformPort d hd p = (d : ℝ≥0∞)⁻¹ :=
  PMF.ofFintype_apply _ _

def visit {w : World} (s : Snapshot w) (v : Fin w.n) : Snapshot w :=
  ⟨v, insert v s.visited⟩

/-- The uniform choice is local. The port bijection and the visited set are used by the
semantics to carry out and record the move. A node of degree zero stays in place. -/
noncomputable def walkStep (w : World) (s : Snapshot w) : PMF (Snapshot w) :=
  letI := w.decAdj
  if hd : 0 < w.graph.degree s.node then
    (uniformPort _ hd).map fun p => visit s ((w.ports.port s.node).symm p).val
  else PMF.pure s

/-- The stopped and unstopped laws share one stochastic transition kernel. -/
structure Model where
  assumptions : List (String × String)
  step : (w : World) → Snapshot w → PMF (Snapshot w)

/-- The single-agent, locally uniform walk on the exploration variant's worlds. -/
noncomputable def model : Model where
  assumptions := [("algorithm", "randomized"), ("direction", "undirected"),
    ("dynamics", "static"), ("knowledge", "bound-n"), ("termination", "stop")]
  step := walkStep

/-- The starting node is already visited at time zero. -/
def initial (w : World) : Snapshot w := ⟨w.start, {w.start}⟩

/-- At each activation the kernel generates a fresh choice from the current node. -/
noncomputable def Model.walkLaw (M : Model) (w : World) : ℕ → PMF (Snapshot w)
  | 0 => PMF.pure (initial w)
  | t + 1 => (M.walkLaw w t).bind (M.step w)

/-- Coverage is an event on the verifier's state. -/
def covered (w : World) : Set (Snapshot w) := {s | s.visited = Finset.univ}

/-- Probability that some node has yet to be visited after `t` walk steps. -/
noncomputable def Model.coverTail (M : Model) (w : World) (t : ℕ) : ℝ≥0∞ :=
  (M.walkLaw w t).toOuterMeasure (covered w)ᶜ

/-- Tail-sum definition of the expected first node-cover time, allowing infinity. -/
noncomputable def Model.expectedCoverTime (M : Model) (w : World) : ℝ≥0∞ :=
  ∑' t, M.coverTail w t

/-- Aleliunas et al., Theorem 4, for every graph, port numbering, start and bound. -/
def Model.ExpectedCoverBound (M : Model) : Prop :=
  ∀ w : World, M.expectedCoverTime w ≤ (↑(2 * w.edges * (w.n - 1)) : ℝ≥0∞)

/-- A timed uniform walk's deadline is a function of the read-only node bound. -/
structure Program where
  deadline : ℕ → ℕ

/-- The counter saturates at the deadline and is the only persistent controller state. -/
def counter (p : Program) (N t : ℕ) : Fin (p.deadline N + 1) :=
  ⟨min t (p.deadline N), Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The stopped law uses the same walk and freezes both position and coverage at halt. -/
noncomputable def Model.stoppedLaw (M : Model) (w : World) (p : Program) (t : ℕ) : PMF (Snapshot w) :=
  M.walkLaw w (counter p w.bound t).val

/-- Once the time `t` reaches the deadline for the supplied bound, the stopped law no longer changes: it equals the stopped law at the deadline. -/
theorem Model.stoppedLaw_absorbing (M : Model) (w : World) (p : Program) {t : ℕ}
    (ht : p.deadline w.bound ≤ t) :
    M.stoppedLaw w p t = M.stoppedLaw w p (p.deadline w.bound) := by
  simp [Model.stoppedLaw, counter, min_eq_right ht]

/-- The controller halts as soon as its counter reaches the deadline. -/
theorem counter_at_deadline_iff (p : Program) (N t : ℕ) :
    (counter p N t).val = p.deadline N ↔ p.deadline N ≤ t := by
  change min t (p.deadline N) = p.deadline N ↔ _
  exact min_eq_right_iff

/-- Coverage is evaluated at the program's actual halt. -/
noncomputable def Model.successProbability (M : Model) (w : World) (p : Program) : ℝ≥0∞ :=
  (M.stoppedLaw w p (p.deadline w.bound)).toOuterMeasure (covered w)

/-- Bits for the counter, plus bits for a local port index of degree at most the input bound. -/
def memoryBits (p : Program) (N : ℕ) : ℕ :=
  Nat.clog 2 (p.deadline N + 1) + Nat.clog 2 N

/-- The degree of any node is at most `2 ^ clog 2 bound`, so a local port index fits in `clog 2 bound` bits. -/
theorem port_card_le_bound (w : World) (v : Fin w.n) :
    let _ := w.decAdj
    w.graph.degree v ≤ 2 ^ Nat.clog 2 w.bound := by
  let _ := w.decAdj
  exact ((SimpleGraph.degree_lt_card_verts (G := w.graph) v).le.trans
    (by simpa using w.size_le_bound)).trans ((Nat.clog_le_iff_le_pow (by decide)).mp le_rfl)

/-- A deadline derived from the supplied node bound alone. -/
def cutoff : Program := ⟨fun N => 2 * N ^ 3⟩

private theorem edge_cover_bound_le (w : World) : 2 * w.edges * (w.n - 1) ≤ w.bound ^ 3 := by
  let _ := w.decAdj
  have hd (v : Fin w.n) : w.graph.degree v ≤ w.n :=
    by simpa using (SimpleGraph.degree_lt_card_verts (G := w.graph) v).le
  have hsum : 2 * w.edges ≤ w.n * w.n := by
    have h : (∑ v : Fin w.n, w.graph.degree v) ≤ (Finset.univ : Finset (Fin w.n)).card • w.n :=
      Finset.sum_le_card_nsmul Finset.univ (fun v => w.graph.degree v) w.n (fun v _ => hd v)
    simpa [World.edges, w.graph.sum_degrees_eq_twice_card_edges, nsmul_eq_mul] using h
  calc
    2 * w.edges * (w.n - 1) ≤ (w.n * w.n) * w.n :=
      Nat.mul_le_mul hsum (Nat.sub_le _ _)
    _ = w.n ^ 3 := by rw [pow_succ, pow_two]
    _ ≤ w.bound ^ 3 := Nat.pow_le_pow_left w.size_le_bound 3

private theorem walkStep_stays_covered (w : World) {s : Snapshot w} (hs : s ∈ covered w) :
    (walkStep w s).support ⊆ covered w := by
  let _ := w.decAdj
  have hu : s.visited = Finset.univ := hs
  unfold walkStep
  split
  · rw [PMF.support_map]
    rintro _ ⟨p, _, rfl⟩
    simp [covered, visit, hu]
  · simpa [PMF.support_pure, Set.singleton_subset_iff] using hs

private theorem coverTail_antitone (w : World) : Antitone (model.coverTail w) := by
  apply antitone_nat_of_succ_le
  intro t
  rw [Model.coverTail, Model.walkLaw, PMF.toOuterMeasure_bind_apply, Model.coverTail,
    PMF.toOuterMeasure_apply]
  change (∑' s, model.walkLaw w t s * (walkStep w s).toOuterMeasure (covered w)ᶜ) ≤ _
  apply ENNReal.tsum_le_tsum
  intro s
  by_cases hs : s ∈ covered w
  · have hzero : (walkStep w s).toOuterMeasure (covered w)ᶜ = 0 := by
      rw [← PMF.toOuterMeasure_apply_inter_support]
      have hempty : (covered w)ᶜ ∩ (walkStep w s).support = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun u hu => hu.1 (walkStep_stays_covered w hs hu.2)
      simp [hempty]
    simp [hzero]
  · rw [Set.indicator_of_mem (Set.mem_compl hs)]
    calc
      _ ≤ model.walkLaw w t s * 1 := by
        apply mul_le_mul_right
        calc
          _ ≤ (walkStep w s).toOuterMeasure Set.univ := (walkStep w s).toOuterMeasure_mono (Set.subset_univ _)
          _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
      _ = model.walkLaw w t s := mul_one _

private theorem deadline_mul_tail_le (w : World) (T : ℕ) :
    (T : ℝ≥0∞) * model.coverTail w T ≤ model.expectedCoverTime w := by
  calc
    _ = ∑ _t ∈ Finset.range T, model.coverTail w T := by simp [nsmul_eq_mul]
    _ ≤ ∑ t ∈ Finset.range T, model.coverTail w t := by
      exact Finset.sum_le_sum fun t ht => coverTail_antitone w (Finset.mem_range.mp ht).le
    _ ≤ model.expectedCoverTime w := ENNReal.sum_le_tsum _

private theorem success_add_tail (w : World) (p : Program) :
    model.successProbability w p + model.coverTail w (p.deadline w.bound) = 1 := by
  simp only [Model.successProbability, Model.stoppedLaw, counter, min_self, Model.coverTail, PMF.toOuterMeasure_apply]
  rw [← ENNReal.tsum_add, ← PMF.tsum_coe (model.walkLaw w (p.deadline w.bound))]
  congr 1
  ext s
  by_cases hs : s ∈ covered w <;> simp [Set.indicator, hs]

/-- The `cutoff` program uses at most `2 + 4 * clog 2 (N + 1)` bits of memory for node bound `N`: logarithmic in the bound. -/
theorem cutoff_memory_log (N : ℕ) :
    memoryBits cutoff N ≤ 2 + 4 * Nat.clog 2 (N + 1) := by
  let L := Nat.clog 2 (N + 1)
  have hL : N + 1 ≤ 2 ^ L := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  have hpow := Nat.pow_le_pow_left hL 3
  have hN : N ^ 3 ≤ (N + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ N) 3
  have hp : 0 < (N + 1) ^ 3 := by positivity
  have hcounter : Nat.clog 2 (2 * N ^ 3 + 1) ≤ 2 + 3 * L := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    rw [pow_add, Nat.mul_comm 3 L, pow_mul]
    exact (show 2 * N ^ 3 + 1 ≤ 2 ^ 2 * (N + 1) ^ 3 by norm_num; omega).trans
      (Nat.mul_le_mul_left _ hpow)
  have hport : Nat.clog 2 N ≤ L := Nat.clog_monotone 2 (Nat.le_succ _)
  change Nat.clog 2 (2 * N ^ 3 + 1) + Nat.clog 2 N ≤ 2 + 4 * L
  omega

/-- The survey's stopping consequence uses the bound supplied to the controller, and
the cover time hypothesis refers to the unstopped walk. -/
def Model.CutoffGuarantee (M : Model) : Prop :=
  M.ExpectedCoverBound → ∀ w : World,
    (2 : ℝ≥0∞)⁻¹ ≤ M.successProbability w cutoff ∧
    memoryBits cutoff w.bound ≤ 2 + 4 * Nat.clog 2 (w.bound + 1)

/-- Markov's inequality in tail-sum form, at the actual halt of the cutoff program. -/
theorem cutoffGuarantee_of_expectedCoverBound : model.CutoffGuarantee := by
  intro hcover w
  refine ⟨?_, cutoff_memory_log _⟩
  have hN : 0 < w.bound := (Nat.zero_le w.start.val).trans_lt (w.start.isLt.trans_le w.size_le_bound)
  have ht : 0 < cutoff.deadline w.bound := by
    change 0 < 2 * w.bound ^ 3
    positivity
  have hc : (↑(cutoff.deadline w.bound) : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht.ne'
  have hprod : (↑(cutoff.deadline w.bound) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = (↑(w.bound ^ 3) : ℝ≥0∞) := by
    simp only [cutoff, Nat.cast_mul, Nat.cast_ofNat]
    rw [mul_comm (2 : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by simp), mul_one]
  have ht_le : model.coverTail w (cutoff.deadline w.bound) ≤ (2 : ℝ≥0∞)⁻¹ := by
    apply (ENNReal.mul_le_mul_iff_right hc (by simp)).mp
    rw [hprod]
    exact (deadline_mul_tail_le _ _).trans ((hcover w).trans (by exact_mod_cast edge_cover_bound_le w))
  have hhalf : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp)]
  calc
    (2 : ℝ≥0∞)⁻¹ = 1 - (2 : ℝ≥0∞)⁻¹ := by
      exact (ENNReal.sub_eq_of_eq_add (by simp) hhalf.symm).symm
    _ ≤ model.successProbability w cutoff := tsub_le_iff_right.mpr
      ((success_add_tail w cutoff).ge.trans (add_le_add_right ht_le _))

/-- Complete graphs supply the singleton and two-node sanity worlds below. -/
noncomputable abbrev completeWorld {n : ℕ} (start : Fin n) : World where
  n := n
  graph := SimpleGraph.completeGraph _
  decAdj := inferInstance
  connected := by
    let _ : Nonempty (Fin n) := ⟨start⟩
    exact SimpleGraph.connected_top
  ports := ⟨fun v => Fintype.equivFinOfCardEq (SimpleGraph.card_neighborSet_eq_degree _ v)⟩
  start := start
  bound := n
  size_le_bound := le_rfl

/-- The model has at least one world: the singleton complete graph. -/
theorem admittedWorld : Nonempty World := ⟨completeWorld (0 : Fin 1)⟩

/-- Immediate halt succeeds in the singleton world because the start is already visited. -/
theorem singleton_immediate_halt (start : Fin 1) :
    model.successProbability (completeWorld start) ⟨fun _ => 0⟩ = 1 := by
  simp only [Model.successProbability, Model.stoppedLaw, counter, min_self, Model.walkLaw, PMF.toOuterMeasure_pure_apply]
  have h : initial (completeWorld start) ∈ covered (completeWorld start) := by
    change ({start} : Finset (Fin 1)) = Finset.univ
    ext v
    exact iff_of_true (Finset.mem_singleton.mpr (Subsingleton.elim v start)) (Finset.mem_univ v)
  simp [h]

/-- Immediate halt misses the other node of the two-node world, from either start. -/
theorem twoNode_immediate_halt (start : Fin 2) :
    model.successProbability (completeWorld start) ⟨fun _ => 0⟩ = 0 := by
  simp only [Model.successProbability, Model.stoppedLaw, counter, min_self, Model.walkLaw, PMF.toOuterMeasure_pure_apply]
  have h : initial (completeWorld start) ∉ covered (completeWorld start) := by
    change ({start} : Finset (Fin 2)) ≠ Finset.univ
    intro he
    have := congrArg Finset.card he
    simp at this
  simp [h]

/-- The only port on either node of the two-node world reaches the other node. -/
theorem twoNode_move_then_halt (start : Fin 2) :
    model.successProbability (completeWorld start) ⟨fun _ => 1⟩ = 1 := by
  let w := completeWorld start
  let other : Fin w.n := if start = 0 then 1 else 0
  have hother : other ≠ start := by fin_cases start <;> decide
  have hadj : w.graph.Adj start other := by
    change start ≠ other
    exact hother.symm
  let _ : DecidableRel w.graph.Adj := w.decAdj
  let v : Fin w.n := start
  have hdeg : 0 < w.graph.degree v := by
    have hp := (w.ports.port start ⟨other, hadj⟩).isLt
    exact (Nat.zero_le _).trans_lt hp
  change model.successProbability w ⟨fun _ => 1⟩ = 1
  simp only [Model.successProbability, Model.stoppedLaw, counter, min_self, Model.walkLaw, PMF.pure_bind, model]
  have hnext : walkStep w (initial w) = PMF.pure (visit (initial w) other) := by
    unfold walkStep
    split
    · have happ : ∀ p : Fin (w.graph.degree v),
          ((w.ports.port start).symm p).val = other := by
        intro p
        have ha := ((w.ports.port start).symm p).property
        change start ≠ ((w.ports.port start).symm p).val at ha
        have hne := Ne.symm ha
        let next := ((w.ports.port start).symm p).val
        have hnext : next.val < 2 := next.isLt
        have hother_lt : other.val < 2 := other.isLt
        have hstart_lt : start.val < 2 := start.isLt
        have hnext_ne : next.val ≠ start.val := fun h => hne (Fin.ext h)
        have hother_ne : other.val ≠ start.val := fun h => hother (Fin.ext h)
        exact Fin.ext (by change next.val = other.val; omega)
      have hf : (fun p : Fin (w.graph.degree v) =>
          visit (initial w) ((w.ports.port start).symm p).val) =
          Function.const _ (visit (initial w) other) := by
        funext p
        rw [happ]
        rfl
      change (uniformPort _ hdeg).map (fun p => visit (initial w) ((w.ports.port start).symm p).val) = _
      rw [hf, PMF.map_const]
    · rename_i hzero
      exact (hzero hdeg).elim
  rw [hnext, PMF.toOuterMeasure_pure_apply, ite_eq_left]
  change insert other ({start} : Finset (Fin 2)) = Finset.univ
  ext v
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
  omega

end MobilityMatters.Survey.Exploration.RandomizedModel
