module

public import MobilityMatters.Survey.Exploration.Models.DesignerPorts
public import MobilityMatters.Survey.Exploration.Models.Assumptions.DesignerPorts
public import MobilityMatters.Techniques.GraphInstances.PathInstance

@[expose] public section

/-!
# Periodic exploration with designer ports: the period is at least `2n − 2` (hub task 124)

Over the generated model `model_designer_ports` (`Assemble/GraphAgents/DesignerPorts.lean`): the
algorithm is a port labelling chosen by the designer and a Mealy automaton, the time the
**period**, the length of the cycle of the configuration orbit (node, state, entry port),
maximised over the start node.

**The source.**  [Czyzowicz2012Periodic] §5, PDF p. 17: "The only known lower bound `2n − 2`
holds independently of the size of the available memory, and it refers to trees"; the survey
records it as folklore, "any agent, whatever its memory: on a tree every edge is traversed in
both directions".

**The argument** (on the path, a tree).  The row is read per size: for every admitted instance
`w₀` an admitted instance `w₁` of the same size `n` on which the period is at least `2n − 2`.
For `n ≥ 2`, `w₁` is the path of `n` nodes with one agent (`pathOne`, the path instance of
`Survey/Dispersion/PathInstance.lean`; the designer may relabel its ports, but every move still
follows an edge of the path or stays, `move_node`), so a move changes the index of the node by at
most one (`path_step`).  The configuration after `card Conf` moves lies on the cycle of the orbit
(`isPeriodicPt_cycleLength`), and the agent visits every node infinitely often, so both ends `0`
and `n − 1` of the path are visited on the cycle.  Going from one end to the other and back
around the cycle takes at least `n − 1` moves each way (`closed_walk_bound`), so the cycle has
length at least `2(n − 1)` (`cycleLength_ge`), and so has the period.  For `n ≤ 1` the bound is
`0` and `w₁ = w₀`.

**Non-vacuity.**  The oblivious agent with the adversary's ports that always leaves through its
port `0` (`bounce`) explores the two-node path periodically from both start nodes, on an admitted
instance (`bounce_admitted_solves`).

| source | Lean name | status |
|---|---|---|
| [Czyzowicz2012Periodic] §5 p. 17 (folklore `2n − 2`, the survey's row) | `obligation_lb_Czyzowicz2012Periodic_designer_ports_0_proved` | PROVED |
| the period on the path of `m + 2` nodes is at least `2(m + 1)` | `period_ge` | PROVED |
| a closed walk with steps of at most one through `0` and `m + 1` has length `≥ 2(m + 1)` | `closed_walk_bound` | PROVED |
| the path instance is admitted | `pathOne_ok` | PROVED |
| non-vacuity: an algorithm solves an admitted instance | `bounce_admitted_solves` | PROVED |
-/

namespace MobilityMatters.Survey.Exploration.DesignerPortsLower

open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Assemble.GraphAgents.DesignerPorts
open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Survey.Dispersion.PathInstance

/-! ## Walks whose steps change a number by at most one -/

/-- Along the iterates of a map whose steps change `node` by at most one, `k` steps change it by
at most `k`. -/
theorem iter_close {C : Type*} (f : C → C) (node : C → ℕ)
    (hstep : ∀ c, node (f c) ≤ node c + 1 ∧ node c ≤ node (f c) + 1) (y : C) (s k : ℕ) :
    node (f^[s + k] y) ≤ node (f^[s] y) + k ∧ node (f^[s] y) ≤ node (f^[s + k] y) + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hstep (f^[s + k] y)
    have e : f^[s + (k + 1)] y = f (f^[s + k] y) := by
      rw [← Nat.add_assoc]
      exact Function.iterate_succ_apply' f (s + k) y
    rw [e]
    omega

/-- **A closed walk through `0` and `m + 1`** with steps of at most one has length at least
`2(m + 1)`: from one end to the other, and back to the first around the cycle. -/
theorem closed_walk_bound {C : Type*} (f : C → C) (node : C → ℕ)
    (hstep : ∀ c, node (f c) ≤ node c + 1 ∧ node c ≤ node (f c) + 1) (y : C) (p m : ℕ)
    (hper : f^[p] y = y) {i j : ℕ} (hi : i < p) (hj : j < p)
    (hi0 : node (f^[i] y) = 0) (hjm : node (f^[j] y) = m + 1) : 2 * (m + 1) ≤ p := by
  have hshift : ∀ k, f^[k + p] y = f^[k] y := fun k => by
    rw [Function.iterate_add_apply, hper]
  rcases le_total i j with hij | hij
  · have h1 := (iter_close f node hstep y i (j - i)).1
    have h2 := (iter_close f node hstep y j (i + p - j)).2
    rw [show i + (j - i) = j by omega] at h1
    rw [show j + (i + p - j) = i + p by omega, hshift] at h2
    omega
  · have h1 := (iter_close f node hstep y j (i - j)).2
    have h2 := (iter_close f node hstep y i (j + p - i)).1
    rw [show j + (i - j) = i by omega] at h1
    rw [show i + (j + p - i) = j + p by omega, hshift] at h2
    omega

/-! ## The path with one agent -/

/-- The path of `m + 2` nodes with one agent on node `0` (`PathInstance.pathInst`). -/
noncomputable abbrev pathOne (m : ℕ) : GraphAgentInstance := pathInst m 1 le_rfl

/-- The path instance is well formed for the variant (connected, undirected, one agent). -/
theorem pathOne_ok (m : ℕ) : parts_designer_ports.instanceOk axes_designer_ports (pathOne m) := by
  have hconn : (SimpleGraph.pathGraph (m + 2)).Connected := SimpleGraph.pathGraph_connected (m + 1)
  dsimp only [Parts.instanceOk]
  refine ⟨?_, trivial, ?_, ⟨le_rfl, le_rfl, fun _ => rfl⟩, trivial, hconn, fun _ => hconn,
    fun _ u v huv => huv.symm, ?_, ?_, rfl, LabelSpaceOk.of_zero _ _ rfl⟩
  · exact (le_rfl : (1 : ℕ) ≤ 1)
  · intro i
    exact i.isLt
  · exact (le_rfl : (1 : ℕ) ≤ 1)
  · exact (inferInstance : Countable (Fin (m + 2)))

/-- Adjacent nodes of the path have consecutive indices. -/
theorem pathOne_adj (m : ℕ) (x y : Fin (pathOne m).n) (h : (pathOne m).H.Adj x y) :
    x.val + 1 = y.val ∨ y.val + 1 = x.val :=
  SimpleGraph.pathGraph_adj.mp h

/-- On the path, a move changes the index of the node by at most one, whatever the designer's
ports. -/
theorem path_step (a : DPAlgo) (m : ℕ) (c : Conf a (pathOne m)) :
    (move a (pathOne m) c).1.val ≤ c.1.val + 1 ∧ c.1.val ≤ (move a (pathOne m) c).1.val + 1 := by
  rcases move_node a (pathOne m) c with h | h
  · rw [h]
    omega
  · have h' := pathOne_adj m _ _ h
    omega

/-- **The cycle from every start is at least `2(m + 1)` long** on the path of `m + 2` nodes, for
an agent that explores it periodically. -/
theorem cycleLength_ge (a : DPAlgo) (m : ℕ) (hex : Explores a (pathOne m))
    (v₀ : Fin (pathOne m).n) : 2 * (m + 1) ≤ cycleLength a (pathOne m) v₀ := by
  have hp := cycleLength_pos a (pathOne m) v₀
  have hper := isPeriodicPt_cycleLength a (pathOne m) v₀
  -- every node is on the cycle
  have hon : ∀ u : Fin (pathOne m).n, ∃ i < cycleLength a (pathOne m) v₀,
      ((move a (pathOne m))^[i] (cycleStart a (pathOne m) v₀)).1 = u := by
    intro u
    obtain ⟨t, ht, htu⟩ := hex v₀ u (Fintype.card (Conf a (pathOne m)))
    refine ⟨(t - Fintype.card (Conf a (pathOne m))) % cycleLength a (pathOne m) v₀,
      Nat.mod_lt _ hp, ?_⟩
    rw [hper.iterate_mod_apply, iterate_cycleStart, Nat.sub_add_cancel ht]
    exact htu
  obtain ⟨i, hi, hiu⟩ := hon ⟨0, by show 0 < m + 2; omega⟩
  obtain ⟨j, hj, hju⟩ := hon ⟨m + 1, by show m + 1 < m + 2; omega⟩
  exact closed_walk_bound (move a (pathOne m)) (fun c => c.1.val) (fun c => path_step a m c)
    (cycleStart a (pathOne m) v₀) _ m hper hi hj (congrArg Fin.val hiu) (congrArg Fin.val hju)

/-- **The period on the path** of `m + 2` nodes is at least `2(m + 1) = 2n − 2`. -/
theorem period_ge (a : DPAlgo) (m : ℕ) (hex : Explores a (pathOne m)) :
    2 * (m + 1) ≤ period a (pathOne m) :=
  (cycleLength_ge a m hex ⟨0, by show 0 < m + 2; omega⟩).trans (cycleLength_le_period _ _ _)

/-! ## The survey's row -/

/-- **[Czyzowicz2012Periodic] §5 p. 17, the folklore lower bound `2n − 2`**, the generated row
`obligation_lb_Czyzowicz2012Periodic_designer_ports_0` over the generated model: for every
algorithm (port labelling and automaton, any memory) that solves every admitted instance and every
admitted `w₀`, the path with as many nodes is admitted and its period is at least `2n − 2`. -/
theorem obligation_lb_Czyzowicz2012Periodic_designer_ports_0_proved :
    Claims.exploration.obligation_lb_Czyzowicz2012Periodic_designer_ports_0 model_designer_ports
      model_designer_ports_assumptions := by
  intro alg _ hsol w₀ hw₀
  by_cases hn : 2 ≤ w₀.n
  · have hadm : model_designer_ports.admits alg (pathOne (w₀.n - 2)) := ⟨rfl, pathOne_ok _⟩
    refine ⟨pathOne (w₀.n - 2), hadm, ?_, Or.inr ?_⟩
    · show w₀.n - 2 + 2 = w₀.n
      omega
    · have hex : Explores alg (pathOne (w₀.n - 2)) := (hsol _ hadm).2
      have := period_ge alg (w₀.n - 2) hex
      show 2 * (w₀.n - 2 + 2) - 2 ≤ period alg (pathOne (w₀.n - 2))
      omega
  · refine ⟨w₀, hw₀, rfl, Or.inr ?_⟩
    show 2 * w₀.n - 2 ≤ period alg w₀
    omega

/-! ## Non-vacuity: an oblivious agent explores the two-node path -/

/-- The oblivious automaton that always leaves through its port `0`. -/
def bounceAuto : PortAutomaton where
  states := 1
  states_pos := Nat.one_pos
  step _ _ _ := (⟨0, Nat.one_pos⟩, 0)

/-- The adversary's ports and the oblivious bouncing agent. -/
def bounce : DPAlgo := ⟨PortChoice.adversary, bounceAuto⟩

/-- On the two-node path, every move of `bounce` goes to the other node. -/
theorem bounce_move (c : Conf bounce (pathOne 0)) :
    (move bounce (pathOne 0) c).1.val + c.1.val = 1 := by
  have hdeg : 0 < (bounce.ports.relabel (pathOne 0)).degree c.1 := by
    show 0 < pdeg 0 c.1
    unfold pdeg
    split_ifs <;> omega
  have h' := pathOne_adj 0 _ _ (move_adj bounce (pathOne 0) c hdeg)
  have h1 : c.1.val < 2 := c.1.isLt
  have h2 : (move bounce (pathOne 0) c).1.val < 2 := (move bounce (pathOne 0) c).1.isLt
  omega

/-- The node of `bounce` after `t` moves from `v₀`. -/
theorem bounce_orbit (v₀ : Fin (pathOne 0).n) (t : ℕ) :
    (orbit bounce (pathOne 0) v₀ t).1.val = (v₀.val + t) % 2 := by
  induction t with
  | zero =>
    show v₀.val = (v₀.val + 0) % 2
    have : v₀.val < 2 := v₀.isLt
    omega
  | succ t ih =>
    have h := bounce_move (orbit bounce (pathOne 0) v₀ t)
    have e : orbit bounce (pathOne 0) v₀ (t + 1) =
        move bounce (pathOne 0) (orbit bounce (pathOne 0) v₀ t) := by
      unfold orbit
      exact Function.iterate_succ_apply' _ _ _
    rw [e]
    omega

/-- **Non-vacuity**: the model has an algorithm that solves an admitted instance (the oblivious
`bounce` on the two-node path, from both start nodes). -/
theorem bounce_admitted_solves :
    model_designer_ports.admits bounce (pathOne 0) ∧
      model_designer_ports.Solves bounce (pathOne 0) := by
  refine ⟨⟨rfl, pathOne_ok 0⟩, rfl, ?_⟩
  intro v₀ u t
  have hu : u.val < 2 := u.isLt
  by_cases h : (v₀.val + t) % 2 = u.val
  · refine ⟨t, le_rfl, Fin.ext ?_⟩
    show (orbit bounce (pathOne 0) v₀ t).1.val = u.val
    rw [bounce_orbit]
    exact h
  · refine ⟨t + 1, Nat.le_succ t, Fin.ext ?_⟩
    show (orbit bounce (pathOne 0) v₀ (t + 1)).1.val = u.val
    rw [bounce_orbit]
    omega

end MobilityMatters.Survey.Exploration.DesignerPortsLower
