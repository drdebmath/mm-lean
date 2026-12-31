module

public import MobilityMatters.Formalization.Bound.Rendezvous.LabelledInfiniteTrees
public import MobilityMatters.Survey.Rendezvous.PathLabelLower
public import MobilityMatters.Assemble.GraphAgents.Execution
public import MobilityMatters.Survey.Rendezvous.Shared.KInstancetimedLe
public import MobilityMatters.Survey.Rendezvous.Shared.SoloRunBridge
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Basic.Denumerable
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Labelled rendezvous in internally regular trees in `O(z(D) log L)` rounds (hub task #6714)

The upper row of the variant `rendezvous/labelled-infinite-trees`, over
`model_labelled_infinite_trees_regBall`, on the class `InternalRegular`.

| Source | Lean name | Status |
|---|---|---|
| [Bhagat2024Deterministic] Theorem 2.1 (PDF p.18), finite internally regular trees (§4, PDF p.25) | `obligation_Bhagat2024Deterministic_labelled_infinite_trees_0` | PROVED (restricted: finite trees; a dormant agent can be met) |
| the same on one instance, with the constant `32768` | `urt_instance` | PROVED |
| [Bhagat2024Deterministic] Theorem 2.1 on infinite regular trees | none | NOT STATED (the engine has the nodes `Fin n`) |
| the search of the ball of radius `r` in `2 (z(r) - 1)` moves | `dfs_ball` | PROVED |
| the transformed label, two labels differ under every shift | `cbit`, `cbit_differ` | PROVED |
| the solo run, block by block | `run_inv`, `walks_run` | PROVED |
| the role of Lemmas 2.5 to 2.11: the agents meet for every delay | `meet_level`, `meet_same`, `meet_ordered`, `solo_meet` | PROVED for the schedule below |
| the degree learnt from the start or its neighbour | `learnt`, `learnt_spec` | PROVED |
| engine bridge | `instance_of_solo` | PROVED (CONDITIONAL: a meeting bound for the two solo runs) |

**The algorithm.**  It keeps the ideas of the source's Algorithm URT (search balls of growing
radius, wait, follow a transformed label, use `z` as a clock) with a different schedule, so the
source's Lemmas 2.5 to 2.11 are not formalised one by one.

1. Rounds `0` and `1`: an agent on a node of degree one visits its neighbour, reads its degree
   and comes back; any other agent waits.  Now it knows the internal degree `Δ` (`Δ = 1`: the
   tree is one edge).
2. The epoch `E` is the interval `[2^E, 2^(E+1))` of the agent's own clock.  It is cut into
   `32 · 4^i` blocks of equal length `Y`, `4^i` at least the number of bits of the label, `i`
   least.
3. In a block of a bit `1` of the transformed label the agent searches the ball of the largest
   radius `r` with `8 z(r) ≤ Y`, in the first quarter of the block, and waits at its start; in a
   block of a bit `0` it waits.

**The meeting.**  Epochs have the same length for both agents, so they are shifted by the delay
only.  If the delay is long, the earlier agent finds the later one dormant.  Otherwise, when the
labels have different classes `i`, the blocks of one agent are at least four times shorter and one
of its searches falls into the waiting part of a block of the other; when the classes are equal,
the blocks are far from aligned and a search falls into a waiting part, or they are almost aligned
and two different bits face each other.  The constant does not depend on `Δ`.

**Declared deviations** (hub task #310): time is counted from the later wake-up (M3, at most the
source's time); a dormant agent occupies its start and can be met (M1), and this proof uses it for
long delays; the trees are finite (M4).

The class of the row is inhabited: `Rows/LabelledInfiniteTrees.lean`
(`…_at_model_inhabited`), and `admits_edge` here for this algorithm.
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.LabelledInfiniteTreesUpper

open MobilityMatters.Graphs.AgentsRound

/-! ## 1. Decision rules and their solo runs -/

/-- A deterministic decision rule: label, port bound `D`, degree, arrival ports, state ↦ the next
state and the action. -/
abbrev Rule (St : Type) : Type := Shared.SoloRun.Rule St

section walker

variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-- Where an action takes the agent; a port the node does not have is a stay, as in the engine. -/
def actTo (u : V) : AgentAct (Fin D) → V
  | .leave p => if p.val < G.degree u then G.nbr u p else u
  | .stay => u
  | .terminate => u

/-- The arrival ports the engine shows at `v`. -/
def arrivalAt (v : V) : Fin D → Fin D := fun q => if q.val < G.degree v then G.rev v q else q

/-- One step of the solo run of the rule `dec`. -/
def step {St : Type} (dec : Rule St) (lab : ℕ) (x : V × St) : V × St :=
  (actTo G x.1 (dec lab D (G.degree x.1) (arrivalAt G x.1) x.2).2,
    (dec lab D (G.degree x.1) (arrivalAt G x.1) x.2).1)

/-! ## 2. Depth-first search of a ball with a stack

A frame `(e, q)` of the stack belongs to a node of the current branch: `e` is the port towards the
parent plus one (`0` at the root) and `q` the next port to try. -/

/-- The next port to try, the parent port `e - 1` skipped. -/
def nx (e q : ℕ) : ℕ := if q + 1 = e then q + 1 else q

/-- One decision of the depth-first search of the ball of radius `r`. -/
def dfsDec (r D deg : ℕ) (arr : Fin D → Fin D) :
    List (ℕ × ℕ) → List (ℕ × ℕ) × AgentAct (Fin D)
  | [] => ([], .stay)
  | (e, q) :: rest =>
    if h : q < D ∧ q < deg ∧ rest.length < r then
      (((arr ⟨q, h.1⟩).val + 1, nx ((arr ⟨q, h.1⟩).val + 1) 0) :: (e, nx e (q + 1)) :: rest,
        .leave ⟨q, h.1⟩)
    else if h2 : 0 < e ∧ e - 1 < D then (rest, .leave ⟨e - 1, h2.2⟩)
    else ((e, q) :: rest, .stay)

/-- One step of the search on the graph. -/
def ds (r : ℕ) (x : V × List (ℕ × ℕ)) : V × List (ℕ × ℕ) :=
  (actTo G x.1 (dfsDec r D (G.degree x.1) (arrivalAt G x.1) x.2).2,
    (dfsDec r D (G.degree x.1) (arrivalAt G x.1) x.2).1)

/-- The search goes down through an untried port. -/
theorem ds_down (r : ℕ) (v : V) (e : ℕ) (p : Fin D) (rest : List (ℕ × ℕ))
    (hq : p.val < G.degree v) (hr : rest.length < r) :
    ds G r (v, (e, p.val) :: rest) = (G.nbr v p,
      ((G.rev v p).val + 1, nx ((G.rev v p).val + 1) 0) :: (e, nx e (p.val + 1)) :: rest) := by
  have h : p.val < D ∧ p.val < G.degree v ∧ rest.length < r := ⟨p.isLt, hq, hr⟩
  simp only [ds, dfsDec, dite_eq_left h, actTo, arrivalAt, Fin.eta, ite_eq_left hq]

/-- The search goes back to the parent when the ports are exhausted or the radius is reached. -/
theorem ds_up (r : ℕ) (v : V) (e q : ℕ) (rest : List (ℕ × ℕ))
    (h : ¬ (q < G.degree v ∧ rest.length < r)) (he : 0 < e) (hd : e - 1 < G.degree v) :
    ds G r (v, (e, q) :: rest) =
      (G.nbr v ⟨e - 1, lt_of_lt_of_le hd (G.degree_le v)⟩, rest) := by
  have h1 : ¬ (q < D ∧ q < G.degree v ∧ rest.length < r) := fun h' => h h'.2
  have h2 : 0 < e ∧ e - 1 < D := ⟨he, lt_of_lt_of_le hd (G.degree_le v)⟩
  simp only [ds, dfsDec, dite_eq_right h1, dite_eq_left h2, actTo, ite_eq_left hd]

/-- The search ends at the root. -/
theorem ds_root (r : ℕ) (v : V) (q : ℕ) (rest : List (ℕ × ℕ))
    (h : ¬ (q < G.degree v ∧ rest.length < r)) :
    ds G r (v, (0, q) :: rest) = (v, (0, q) :: rest) := by
  have h1 : ¬ (q < D ∧ q < G.degree v ∧ rest.length < r) := fun h' => h h'.2
  have h2 : ¬ (0 < 0 ∧ 0 - 1 < D) := fun h' => absurd h'.1 (lt_irrefl _)
  simp only [ds, dfsDec, dite_eq_right h1, dite_eq_right h2, actTo]

/-- `Reach h v e u`: `u` is reached from `v` in at most `h` moves, none of them back through the
port just used (`e - 1` at `v`). -/
def Reach : ℕ → V → ℕ → V → Prop
  | 0, v, _, u => u = v
  | h + 1, v, e, u => u = v ∨ ∃ p : Fin D, p.val < G.degree v ∧ p.val + 1 ≠ e ∧
      Reach h (G.nbr v p) ((G.rev v p).val + 1) u

/-- Every node of the ball of radius `h` is reached without going back. -/
theorem reach_of_dist (H : SimpleGraph V)
    (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (hconn : H.Connected) (u : V) : ∀ (h : ℕ) (v : V) (e : ℕ), H.dist v u ≤ h →
      (∀ p : Fin D, p.val < G.degree v → p.val + 1 = e → H.dist v u ≤ H.dist (G.nbr v p) u) →
      Reach G h v e u
  | 0, v, e, hd, _ => ((hconn.dist_eq_zero_iff).1 (Nat.le_zero.1 hd)).symm
  | h + 1, v, e, hd, hb => by
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      obtain ⟨wk, hwk⟩ := hconn.exists_walk_length_eq_dist v u
      cases wk with
      | nil => exact absurd rfl huv
      | @cons _ x _ hadj wk' =>
        rw [SimpleGraph.Walk.length_cons] at hwk
        have h1 : H.dist x u ≤ wk'.length := SimpleGraph.dist_le wk'
        have h2 : H.dist v u ≤ H.dist x u + 1 := by
          obtain ⟨w2, hw2⟩ := hconn.exists_walk_length_eq_dist x u
          rw [← hw2]
          exact SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj w2)
        obtain ⟨p, hp, rfl⟩ := (compat v x).1 hadj
        refine ⟨p, hp, fun hpe => ?_, reach_of_dist H compat hconn u h _ _ (by omega) ?_⟩
        · have := hb p hp hpe
          omega
        · intro p' _ hp'e
          have hpp : p' = G.rev v p := Fin.ext (by omega)
          rw [hpp, G.rev_spec v p hp]
          omega

/-- The cost of the search below a non-root node with `h` levels left, without the move back. -/
def subCost (Δ : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => (Δ - 1) * (subCost Δ h + 2)

/-- `subCost Δ h + 2 = 2 ∑_{i ≤ h} (Δ - 1)^i`. -/
theorem subCost_eq (Δ : ℕ) : ∀ h, subCost Δ h + 2 = 2 * ∑ i ∈ Finset.range (h + 1), (Δ - 1) ^ i
  | 0 => by simp [subCost]
  | h + 1 => by
    rw [subCost, subCost_eq Δ h, geom_sum_succ (n := h + 1)]
    ring

/-- The search below a non-root node visits its branch and goes back to the parent. -/
def SubOk (r Δ h : ℕ) : Prop :=
  ∀ (v : V) (e : ℕ) (rest : List (ℕ × ℕ)), rest.length + h = r → 0 < e →
    ∀ hd : e - 1 < G.degree v, ∃ n ≤ subCost Δ h + 1,
      (ds G r)^[n] (v, (e, nx e 0) :: rest) =
        (G.nbr v ⟨e - 1, lt_of_lt_of_le hd (G.degree_le v)⟩, rest) ∧
      ∀ u, Reach G h v e u → ∃ m ≤ n, ((ds G r)^[m] (v, (e, nx e 0) :: rest)).1 = u

/-- The number of ports still to try. -/
def left (deg e q : ℕ) : ℕ := (deg - q) - (if q < e ∧ e ≤ deg then 1 else 0)

theorem left_succ {deg e q : ℕ} (hq : q < deg) (he : q + 1 ≠ e) :
    left deg e q = left deg e (nx e (q + 1)) + 1 := by
  unfold left nx
  split_ifs <;> omega

theorem nx_ne (e q : ℕ) : nx e q + 1 ≠ e := by
  unfold nx; split_ifs <;> omega

/-- The loop over the ports of one node. -/
theorem port_loop {r Δ h : ℕ} (hs : SubOk G r Δ h) : ∀ (k : ℕ) (v : V) (e q : ℕ)
    (rest : List (ℕ × ℕ)), G.degree v - q ≤ k → rest.length + (h + 1) = r → q + 1 ≠ e →
    ∃ n ≤ left (G.degree v) e q * (subCost Δ h + 2), ∃ q', G.degree v ≤ q' ∧
      (ds G r)^[n] (v, (e, q) :: rest) = (v, (e, q') :: rest) ∧
      ∀ p : Fin D, q ≤ p.val → p.val < G.degree v → p.val + 1 ≠ e →
        ∀ u, Reach G h (G.nbr v p) ((G.rev v p).val + 1) u →
          ∃ m ≤ n, ((ds G r)^[m] (v, (e, q) :: rest)).1 = u := by
  intro k
  induction k with
  | zero =>
    intro v e q rest hk _ _
    exact ⟨0, Nat.zero_le _, q, by omega, rfl, fun p h1 h2 => by omega⟩
  | succ k ih =>
    intro v e q rest hk hr hq
    by_cases hdq : G.degree v ≤ q
    · exact ⟨0, Nat.zero_le _, q, hdq, rfl, fun p h1 h2 => by omega⟩
    · push Not at hdq
      obtain ⟨p0, hp0⟩ : ∃ p0 : Fin D, p0.val = q :=
        ⟨⟨q, lt_of_lt_of_le hdq (G.degree_le v)⟩, rfl⟩
      have hpd : p0.val < G.degree v := by omega
      have hdown := ds_down G r v e p0 rest hpd (by omega)
      rw [hp0] at hdown
      have hval : (G.rev v p0).val + 1 - 1 < G.degree (G.nbr v p0) := G.rev_valid v p0 hpd
      obtain ⟨n1, hn1, e1, c1⟩ := hs (G.nbr v p0) ((G.rev v p0).val + 1)
        ((e, nx e (q + 1)) :: rest) (by simp only [List.length_cons]; omega) (Nat.succ_pos _) hval
      have hback : G.nbr (G.nbr v p0) ⟨(G.rev v p0).val + 1 - 1,
          lt_of_lt_of_le hval (G.degree_le _)⟩ = v := G.rev_spec v p0 hpd
      rw [hback] at e1
      have hnx : q + 1 ≤ nx e (q + 1) := by unfold nx; split_ifs <;> omega
      obtain ⟨n2, hn2, q', hq', e2, c2⟩ := ih v e (nx e (q + 1)) rest (by omega) hr (nx_ne _ _)
      have hit : ∀ m, (ds G r)^[m + (n1 + 1)] (v, (e, q) :: rest) =
          (ds G r)^[m] (v, (e, nx e (q + 1)) :: rest) := by
        intro m
        rw [Function.iterate_add_apply, Function.iterate_succ_apply, hdown, e1]
      refine ⟨n2 + (n1 + 1), ?_, q', hq', by rw [hit, e2], ?_⟩
      · rw [left_succ hdq hq, Nat.add_mul, one_mul]
        omega
      · intro p h1 h2 h3 u hu
        by_cases hpq : p = p0
        · subst hpq
          obtain ⟨m, hm, hmu⟩ := c1 u hu
          exact ⟨m + 1, by omega, by rw [Function.iterate_succ_apply, hdown]; exact hmu⟩
        · have hne : p.val ≠ q := fun h => hpq (Fin.ext (h.trans hp0.symm))
          obtain ⟨m, hm, hmu⟩ := c2 p (by unfold nx; split_ifs <;> omega) h2 h3 u hu
          exact ⟨m + (n1 + 1), by omega, by rw [hit]; exact hmu⟩

/-- The search below a node works at every depth, in graphs of maximum degree `Δ`. -/
theorem subOk {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (r : ℕ) : ∀ h, SubOk G r Δ h
  | 0 => by
    intro v e rest hr he hd
    have hup := ds_up G r v e (nx e 0) rest (by omega) he hd
    exact ⟨1, by simp [subCost], hup, fun u hu => ⟨0, by omega, hu.symm⟩⟩
  | h + 1 => by
    intro v e rest hr he hd
    obtain ⟨n, hn, q', hq', hend, hcov⟩ := port_loop G (subOk hΔ r h) _ v e (nx e 0) rest
      le_rfl hr (nx_ne _ _)
    have hup := ds_up G r v e q' rest (by omega) he hd
    have hleft : left (G.degree v) e (nx e 0) ≤ Δ - 1 := by
      have := hΔ v
      unfold left nx
      split_ifs <;> omega
    refine ⟨n + 1, ?_, by rw [Function.iterate_succ_apply', hend, hup], ?_⟩
    · have := Nat.mul_le_mul_right (subCost Δ h + 2) hleft
      rw [subCost]
      omega
    · rintro u (rfl | ⟨p, hp, hpe, hu⟩)
      · exact ⟨0, by omega, rfl⟩
      · obtain ⟨m, hm, hmu⟩ := hcov p (by unfold nx; split_ifs <;> omega) hp hpe u hu
        exact ⟨m, by omega, hmu⟩

/-- **The search of the ball of radius `r`**: it is over after at most `2 (z(r) - 1)` moves, the
agent is then at its start for ever, and it has visited every node within distance `r`. -/
theorem dfs_ball (H : SimpleGraph V)
    (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (hconn : H.Connected) {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (r : ℕ) (s : V) :
    ∃ n, n + 2 ≤ 2 * regularBall Δ r ∧ (∀ o ≥ n, ((ds G r)^[o] (s, [(0, 0)])).1 = s) ∧
      ∀ u, H.dist s u ≤ r → ∃ m ≤ n, ((ds G r)^[m] (s, [(0, 0)])).1 = u := by
  cases r with
  | zero =>
    have hfix : ds G 0 (s, [(0, 0)]) = (s, [(0, 0)]) := ds_root G 0 s 0 [] (by simp)
    exact ⟨0, by simp [regularBall], fun o _ => by rw [Function.iterate_fixed hfix],
      fun u hu => ⟨0, le_rfl, (hconn.dist_eq_zero_iff).1 (Nat.le_zero.1 hu)⟩⟩
  | succ h =>
    obtain ⟨n, hn, q', hq', hend, hcov⟩ := port_loop G (subOk G hΔ (h + 1) h) _ s 0 0 [] le_rfl
      (by simp) (by omega)
    have hfix : ds G (h + 1) (s, [(0, q')]) = (s, [(0, q')]) :=
      ds_root G _ s q' [] (by omega)
    refine ⟨n, ?_, fun o ho => ?_, fun u hu => ?_⟩
    · have h1 : left (G.degree s) 0 0 ≤ Δ := by
        have := hΔ s
        unfold left
        omega
      have h2 := Nat.mul_le_mul_right (subCost Δ h + 2) h1
      have h3 : Δ * (subCost Δ h + 2) + 2 = 2 * regularBall Δ (h + 1) := by
        rw [subCost_eq, regularBall]; ring
      omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' ho
      rw [Function.iterate_add_apply, hend, Function.iterate_fixed hfix]
    · rcases reach_of_dist G H compat hconn u (h + 1) s 0 hu (fun p _ hp => by omega) with
        rfl | ⟨p, hp, -, hr⟩
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · exact hcov p (Nat.zero_le _) hp (by omega) u hr

end walker

/-! ## 3. The transformed label -/

/-- The class of a label: `4 ^ lvl ℓ` is at least its number of bits. -/
def lvl (ℓ : ℕ) : ℕ := Nat.clog 4 (Nat.size ℓ)

/-- An epoch has `2 ^ expo ℓ = 32 · 4 ^ lvl ℓ` blocks. -/
def expo (ℓ : ℕ) : ℕ := 2 * lvl ℓ + 5

/-- The periodic word of the label for the length `N`: `1^(N+1) 0`, the `N` low bits, `0`. -/
def word (N ℓ j : ℕ) : Bool :=
  if j % (2 * N + 3) ≤ N then true
  else if j % (2 * N + 3) = N + 1 ∨ j % (2 * N + 3) = 2 * N + 2 then false
  else ℓ.testBit (j % (2 * N + 3) - (N + 2))

/-- The transformed label: every other bit is `1`, the others are the word of the label. -/
def cbit (ℓ q : ℕ) : Bool := decide (q % 2 = 0) || word (4 ^ lvl ℓ) ℓ (q / 2)

theorem cbit_even (ℓ q : ℕ) (h : q % 2 = 0) : cbit ℓ q = true := by simp [cbit, h]

theorem cbit_odd (ℓ j : ℕ) : cbit ℓ (2 * j + 1) = word (4 ^ lvl ℓ) ℓ j := by
  have h1 : (2 * j + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  simp [cbit, h2]

/-- Every residue occurs in every window of `P` integers. -/
theorem exists_residue (P r b : ℕ) (hr : r < P) : ∃ m, b ≤ m ∧ m < b + P ∧ m % P = r := by
  have h1 := Nat.div_add_mod b P
  have h2 := Nat.mod_lt b (by omega : 0 < P)
  by_cases h : b % P ≤ r
  · exact ⟨P * (b / P) + r, by omega, by omega, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
  · refine ⟨P * (b / P + 1) + r, by rw [Nat.mul_add]; omega, by rw [Nat.mul_add]; omega,
      by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩

/-- Two different labels of at most `N` bits have words that differ under every shift. -/
theorem word_differ {N a b : ℕ} (ha : Nat.size a ≤ N) (hb : Nat.size b ≤ N) (hab : a ≠ b)
    (σ : ℕ) : ∃ j < 2 * N + 3, word N a (j + σ) ≠ word N b j := by
  have hsm : σ % (2 * N + 3) < 2 * N + 3 := Nat.mod_lt _ (by omega)
  have hmod : ∀ j, (j + σ) % (2 * N + 3) = (j + σ % (2 * N + 3)) % (2 * N + 3) := by
    intro j; rw [Nat.add_mod_mod]
  have hone : ∀ j ≤ N, word N b j = true := by
    intro j hj
    unfold word
    rw [ite_eq_left (by rw [Nat.mod_eq_of_lt (by omega)]; exact hj)]
  have hzero : ∀ j, (j + σ) % (2 * N + 3) = N + 1 ∨ (j + σ) % (2 * N + 3) = 2 * N + 2 →
      word N a (j + σ) = false := by
    intro j hj
    unfold word
    rw [ite_eq_right (by omega), ite_eq_left hj]
  rcases Nat.eq_zero_or_pos (σ % (2 * N + 3)) with h0 | h0
  · obtain ⟨k, hk⟩ : ∃ k, a.testBit k ≠ b.testBit k := by
      by_contra hc
      push Not at hc
      exact hab (Nat.eq_of_testBit_eq hc)
    have hkN : k < N := by
      by_contra hc
      push Not at hc
      have h1 : ∀ x, Nat.size x ≤ N → x.testBit k = false := fun x hx =>
        Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le (Nat.lt_size_self x) (Nat.pow_le_pow_right (by norm_num) (hx.trans hc)))
      exact hk ((h1 a ha).trans (h1 b hb).symm)
    have hj : ∀ x, ∀ i, i % (2 * N + 3) = N + 2 + k → word N x i = x.testBit k := by
      intro x i hi
      unfold word
      rw [hi, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
    refine ⟨N + 2 + k, by omega, ?_⟩
    rw [hj a _ (by rw [hmod, h0, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]),
      hj b _ (Nat.mod_eq_of_lt (by omega))]
    exact hk
  · by_cases h1 : σ % (2 * N + 3) ≤ N + 1
    · refine ⟨N + 1 - σ % (2 * N + 3), by omega, ?_⟩
      rw [hone _ (by omega), hzero _ (Or.inl (by rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega))]
      simp
    · refine ⟨2 * N + 2 - σ % (2 * N + 3), by omega, ?_⟩
      rw [hone _ (by omega), hzero _ (Or.inr (by rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega))]
      simp

theorem word_mod (N ℓ j : ℕ) : word N ℓ (j % (2 * N + 3)) = word N ℓ j := by
  unfold word; rw [Nat.mod_mod]

theorem size_le_pow (ℓ : ℕ) : Nat.size ℓ ≤ 4 ^ lvl ℓ := Nat.le_pow_clog (by norm_num) _

/-- **Two different labels of one class are told apart under every shift**, in every window of
`4 N + 8` blocks. -/
theorem cbit_differ {a b : ℕ} (hab : a ≠ b) (hl : lvl a = lvl b) (s base : ℕ) :
    ∃ q, base ≤ q ∧ q < base + (4 * 4 ^ lvl a + 8) ∧ cbit a (q + s) ≠ cbit b q := by
  set N := 4 ^ lvl a with hN
  rcases Nat.even_or_odd' s with ⟨σ, rfl | rfl⟩
  · obtain ⟨j0, hj0, hd⟩ := word_differ (N := N) (size_le_pow a)
      (by rw [hN, hl]; exact size_le_pow b) hab σ
    obtain ⟨j, h1, h2, h3⟩ := exists_residue (2 * N + 3) j0 base hj0
    obtain ⟨j', h1', h2', h3'⟩ := exists_residue (2 * N + 3) j0 (base / 2) hj0
    refine ⟨2 * j' + 1, by omega, by omega, ?_⟩
    rw [show 2 * j' + 1 + 2 * σ = 2 * (j' + σ) + 1 by ring, cbit_odd, cbit_odd, ← hl, ← hN,
      ← word_mod N a, ← word_mod N b, h3', ← Nat.mod_add_mod, h3', word_mod]
    exact hd
  · obtain ⟨m, h1, h2, h3⟩ := exists_residue (2 * N + 3) (N + 1) (base / 2 + 1 + σ) (by omega)
    refine ⟨2 * (m - σ), by omega, by omega, ?_⟩
    rw [show 2 * (m - σ) + (2 * σ + 1) = 2 * m + 1 by omega, cbit_odd, cbit_even b _ (by omega),
      ← hN]
    unfold word
    rw [h3, ite_eq_right (by omega), ite_eq_left (Or.inl rfl)]
    simp

/-! ## 4. The algorithm -/

/-- The state: the degree learnt, the clock, the stack of the search. -/
abbrev St : Type := ℕ × ℕ × List (ℕ × ℕ)

/-- The length of the blocks of the epoch `[2^E, 2^(E+1))` that contains the clock `t`. -/
def blockLen (ℓ t : ℕ) : ℕ := 2 ^ (Nat.log2 t - expo ℓ)

/-- The radius searched in a block of length `Y`: the largest `r` with `8 z(r) ≤ Y`. -/
def rad (Δ Y : ℕ) : ℕ := Nat.findGreatest (fun r => 8 * regularBall Δ r ≤ Y) Y

/-- **The rule of the agent.**  Rounds `0` and `1`: an agent on a leaf reads the degree of the
neighbour and comes back.  Then, in the block `t / Y` of the epoch of `t`: search the ball of
radius `rad Δ Y` and wait if the bit of the transformed label is `1`, wait otherwise. -/
def dec : Rule St := fun lab D deg arr st =>
  if st.2.1 = 0 then
    if h : deg = 1 ∧ 0 < D then
      ((1, 1, [((arr ⟨0, h.2⟩).val + 1, 0)]), .leave ⟨0, h.2⟩)
    else ((deg, 1, []), .stay)
  else if st.2.1 = 1 then
    match st.2.2 with
    | [] => ((st.1, 2, []), .stay)
    | (e, _) :: _ => if h : 0 < e ∧ e - 1 < D then ((deg, 2, []), .leave ⟨e - 1, h.2⟩)
        else ((deg, 2, []), .stay)
  else if cbit lab (st.2.1 / blockLen lab st.2.1) = true then
    ((st.1, st.2.1 + 1, (dfsDec (rad st.1 (blockLen lab st.2.1)) D deg arr
        (if st.2.1 % blockLen lab st.2.1 = 0 then [(0, 0)] else st.2.2)).1),
      (dfsDec (rad st.1 (blockLen lab st.2.1)) D deg arr
        (if st.2.1 % blockLen lab st.2.1 = 0 then [(0, 0)] else st.2.2)).2)
  else ((st.1, st.2.1 + 1, []), .stay)

/-- The initial state. -/
def init : St := (0, 0, [])

section run

variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-- The solo run at the clock `t`. -/
def run (lab : ℕ) (s : V) (t : ℕ) : V × St := (step G dec lab)^[t] (s, init)

/-- The degree learnt in the two first rounds. -/
def learnt (s : V) : ℕ :=
  if h : G.degree s = 1 ∧ 0 < D then G.degree (G.nbr s ⟨0, h.2⟩) else G.degree s

theorem run_succ (lab : ℕ) (s : V) (t : ℕ) :
    run G lab s (t + 1) = step G dec lab (run G lab s t) := Function.iterate_succ_apply' _ _ _

theorem run_two (lab : ℕ) (s : V) : run G lab s 2 = (s, (learnt G s, 2, [])) := by
  show step G dec lab (step G dec lab (s, init)) = _
  by_cases h : G.degree s = 1 ∧ 0 < D
  · have h0 : (⟨0, h.2⟩ : Fin D).val < G.degree s := by show 0 < G.degree s; omega
    have h1 : step G dec lab (s, init) =
        (G.nbr s ⟨0, h.2⟩, (1, 1, [((G.rev s ⟨0, h.2⟩).val + 1, 0)])) := by
      simp [step, dec, init, h.1, h.2, actTo, arrivalAt]
    have h2 : 0 < (G.rev s ⟨0, h.2⟩).val + 1 ∧ (G.rev s ⟨0, h.2⟩).val + 1 - 1 < D :=
      ⟨Nat.succ_pos _, (G.rev s ⟨0, h.2⟩).isLt⟩
    have h3 : (G.rev s ⟨0, h.2⟩).val < G.degree (G.nbr s ⟨0, h.2⟩) := G.rev_valid s _ h0
    rw [h1]
    simp [step, dec, actTo, learnt, h.1, h.2, h3, G.rev_spec s _ h0]
  · have h1 : step G dec lab (s, init) = (s, (G.degree s, 1, [])) := by
      simp only [step, dec, init, ite_true, dite_eq_right h, actTo]
    rw [h1]
    simp only [step, dec, actTo, learnt, dite_eq_right h]
    simp

/-- The clock advances inside a block or enters a new block. -/
theorem block_succ (ℓ t : ℕ) (ht : 1 ≤ t) :
    (blockLen ℓ (t + 1) = blockLen ℓ t ∧ (t + 1) / blockLen ℓ t = t / blockLen ℓ t ∧
        (t + 1) % blockLen ℓ t = t % blockLen ℓ t + 1) ∨
      ((t + 1) % blockLen ℓ (t + 1) = 0 ∧ t % blockLen ℓ t + 1 = blockLen ℓ t) := by
  have hY : 0 < blockLen ℓ t := by unfold blockLen; positivity
  have h1 := Nat.div_add_mod t (blockLen ℓ t)
  have h2 := Nat.mod_lt t hY
  have hlo : 2 ^ Nat.log2 t ≤ t := Nat.log2_self_le (by omega)
  have hhi : t < 2 ^ (Nat.log2 t + 1) := Nat.lt_log2_self
  by_cases he : t + 1 < 2 ^ (Nat.log2 t + 1)
  · have hlog : Nat.log2 (t + 1) = Nat.log2 t :=
      (Nat.log2_eq_iff (by omega)).2 ⟨by omega, he⟩
    have hb : blockLen ℓ (t + 1) = blockLen ℓ t := by unfold blockLen; rw [hlog]
    by_cases ho : t % blockLen ℓ t + 1 = blockLen ℓ t
    · right
      refine ⟨?_, ho⟩
      rw [hb, show t + 1 = blockLen ℓ t * (t / blockLen ℓ t + 1) by rw [Nat.mul_add]; omega,
        Nat.mul_mod_right]
    · left
      have h3 : t + 1 = blockLen ℓ t * (t / blockLen ℓ t) + (t % blockLen ℓ t + 1) := by omega
      have h4 : t % blockLen ℓ t + 1 < blockLen ℓ t := by omega
      refine ⟨hb, ?_, ?_⟩
      · conv_lhs => rw [h3]
        rw [Nat.mul_add_div hY, Nat.div_eq_of_lt h4, Nat.add_zero]
      · conv_lhs => rw [h3]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h4]
  · right
    have he' : t + 1 = 2 ^ (Nat.log2 t + 1) := by omega
    constructor
    · have hlog : Nat.log2 (t + 1) = Nat.log2 t + 1 := by rw [he', Nat.log2_two_pow]
      unfold blockLen
      rw [hlog]
      conv_lhs => rw [he']
      exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (Nat.sub_le _ _))
    · have hd : blockLen ℓ t ∣ blockLen ℓ t * (t / blockLen ℓ t) + (t % blockLen ℓ t + 1) := by
        rw [← Nat.add_assoc, h1, he']
        exact pow_dvd_pow 2 (by omega)
      have := Nat.le_of_dvd (Nat.succ_pos _) ((Nat.dvd_add_right (Nat.dvd_mul_right _ _)).1 hd)
      omega

theorem rad_cost (Δ Y : ℕ) (n : ℕ) (hn : n + 2 ≤ 2 * regularBall Δ (rad Δ Y)) : 4 * n ≤ Y := by
  by_cases h0 : rad Δ Y = 0
  · rw [h0] at hn
    simp [regularBall] at hn
    omega
  · have := Nat.findGreatest_of_ne_zero (P := fun r => 8 * regularBall Δ r ≤ Y) (n := Y)
      (m := rad Δ Y) rfl h0
    omega

theorem le_regularBall {Δ d : ℕ} (hΔ : 2 ≤ Δ) : d + 1 ≤ regularBall Δ d := by
  have h1 : ∑ _i ∈ Finset.range d, 1 ≤ ∑ i ∈ Finset.range d, (Δ - 1) ^ i :=
    Finset.sum_le_sum fun i _ => Nat.one_le_pow _ _ (by omega)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h1
  have h2 := Nat.mul_le_mul (show 1 ≤ Δ by omega) h1
  unfold regularBall
  omega

theorem regularBall_mono (Δ : ℕ) {d e : ℕ} (h : d ≤ e) : regularBall Δ d ≤ regularBall Δ e := by
  unfold regularBall
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Finset.sum_le_sum_of_subset (Finset.range_mono h))) _

theorem regularBall_pos (Δ d : ℕ) : 1 ≤ regularBall Δ d := by unfold regularBall; omega

theorem le_rad {Δ Y d : ℕ} (h : 8 * regularBall Δ d ≤ Y) (hd : 2 ≤ Δ ∨ d ≤ 1) :
    d ≤ rad Δ Y := by
  have h1 := regularBall_pos Δ d
  refine Nat.le_findGreatest ?_ h
  rcases hd with hd | hd
  · have := le_regularBall (d := d) hd
    omega
  · omega

variable (H : SimpleGraph V)
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
  (hconn : H.Connected)

include compat hconn in
/-- **The solo run, block by block**: at the start of a block and in the blocks of a bit `0` the
agent is at its start; in a block of a bit `1` it makes the search. -/
theorem run_inv (lab : ℕ) (s : V) (hΔ : ∀ v, G.degree v ≤ learnt G s) : ∀ t, 2 ≤ t →
    (run G lab s t).2.1 = learnt G s ∧ (run G lab s t).2.2.1 = t ∧
    (t % blockLen lab t = 0 ∨ cbit lab (t / blockLen lab t) = false → (run G lab s t).1 = s) ∧
    (t % blockLen lab t ≠ 0 → cbit lab (t / blockLen lab t) = true →
      ((run G lab s t).1, (run G lab s t).2.2.2) =
        (ds G (rad (learnt G s) (blockLen lab t)))^[t % blockLen lab t] (s, [(0, 0)])) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    have h1 : blockLen lab 2 = 1 := by
      unfold blockLen expo
      rw [show Nat.log2 2 - (2 * lvl lab + 5) = 0 by
        have : Nat.log2 2 = 1 := by decide
        omega]
      rfl
    rw [run_two, h1]
    exact ⟨rfl, rfl, fun _ => rfl, fun h => absurd (Nat.mod_one 2) h⟩
  | succ t ht ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    rw [run_succ]
    generalize hx : run G lab s t = x at i1 i2 i3 i4 ⊢
    obtain ⟨v, Δ', c, fs⟩ := x
    simp only at i1 i2 i3 i4
    subst i1
    subst i2
    have hY : 0 < blockLen lab c := by unfold blockLen; positivity
    by_cases hc : cbit lab (c / blockLen lab c) = true
    · -- an active block
      have hstep : step G dec lab (v, (learnt G s, c, fs)) =
          ((ds G (rad (learnt G s) (blockLen lab c))
              (v, if c % blockLen lab c = 0 then [(0, 0)] else fs)).1,
            (learnt G s, c + 1, (ds G (rad (learnt G s) (blockLen lab c))
              (v, if c % blockLen lab c = 0 then [(0, 0)] else fs)).2)) := by
        simp only [step, dec, ite_eq_right (show ¬ c = 0 by omega), ite_eq_right (show ¬ c = 1 by omega),
          ite_eq_left hc, ds]
      have hds : ds G (rad (learnt G s) (blockLen lab c))
          (v, if c % blockLen lab c = 0 then [(0, 0)] else fs) =
          (ds G (rad (learnt G s) (blockLen lab c)))^[c % blockLen lab c + 1] (s, [(0, 0)]) := by
        rw [Function.iterate_succ_apply']
        by_cases ho : c % blockLen lab c = 0
        · rw [ite_eq_left ho, ho, i3 (Or.inl ho)]; rfl
        · rw [ite_eq_right ho, ← i4 ho hc]
      rw [hstep, hds]
      refine ⟨rfl, rfl, ?_, ?_⟩
      · intro hor
        rcases block_succ lab c (by omega) with ⟨h1, h2, h3⟩ | ⟨-, h2⟩
        · rw [h1, h2, h3] at hor
          rcases hor with h | h
          · omega
          · rw [hc] at h; exact absurd h (by simp)
        · obtain ⟨n, hn, hhome, -⟩ := dfs_ball G H compat hconn hΔ
            (rad (learnt G s) (blockLen lab c)) s
          have := rad_cost _ _ n hn
          exact hhome _ (by omega)
      · intro hne _
        rcases block_succ lab c (by omega) with ⟨h1, h2, h3⟩ | ⟨h1, -⟩
        · rw [h1, h3]
        · exact absurd h1 hne
    · -- an idle block
      have hc' : cbit lab (c / blockLen lab c) = false := by simpa using hc
      have hstep : step G dec lab (v, (learnt G s, c, fs)) = (v, (learnt G s, c + 1, [])) := by
        simp only [step, dec, ite_eq_right (show ¬ c = 0 by omega), ite_eq_right (show ¬ c = 1 by omega),
          ite_eq_right hc, actTo]
      rw [hstep, i3 (Or.inr hc')]
      refine ⟨rfl, rfl, fun _ => rfl, fun hne hb => ?_⟩
      rcases block_succ lab c (by omega) with ⟨h1, h2, h3⟩ | ⟨h1, -⟩
      · rw [h1, h2] at hb; exact absurd hb hc
      · exact absurd h1 hne

end run

/-- **What the meeting argument uses of a solo run** `p` from `s`, with `2 ^ K` blocks per epoch
and the bits `c`: it is at `s` in the blocks of a bit `0` and in the last three quarters of every
block; a block of a bit `1` visits the ball of radius `d` in its first quarter if `8 z` is at most
its length. -/
structure Walks {V : Type*} (H : SimpleGraph V) (d z : ℕ) (p : ℕ → V) (s : V) (K : ℕ)
    (c : ℕ → Bool) : Prop where
  zero : p 0 = s
  home : ∀ F q o, 1 ≤ F → o < 2 ^ (F - K) → 2 ^ F ≤ q * 2 ^ (F - K) + o →
    q * 2 ^ (F - K) + o < 2 ^ (F + 1) → (c q = false ∨ 2 ^ (F - K) ≤ 4 * o) →
    p (q * 2 ^ (F - K) + o) = s
  cover : ∀ F q, 1 ≤ F → 8 * z ≤ 2 ^ (F - K) → 2 ^ F ≤ q * 2 ^ (F - K) →
    q * 2 ^ (F - K) + 2 ^ (F - K) ≤ 2 ^ (F + 1) → c q = true → ∀ u, H.dist s u ≤ d →
    ∃ m, 4 * m ≤ 2 ^ (F - K) ∧ p (q * 2 ^ (F - K) + m) = u

theorem walks_run {V : Type*} {D : ℕ} (G : PortGraph V D) (H : SimpleGraph V)
    (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (hconn : H.Connected) (lab : ℕ) (s : V) (hΔ : ∀ v, G.degree v ≤ learnt G s) (d : ℕ)
    (hd : 2 ≤ learnt G s ∨ d ≤ 1) :
    Walks H d (regularBall (learnt G s) d) (fun t => (run G lab s t).1) s (expo lab)
      (cbit lab) := by
  have key : ∀ F q o, 1 ≤ F → o < 2 ^ (F - expo lab) → 2 ^ F ≤ q * 2 ^ (F - expo lab) + o →
      q * 2 ^ (F - expo lab) + o < 2 ^ (F + 1) →
      2 ≤ q * 2 ^ (F - expo lab) + o ∧
      blockLen lab (q * 2 ^ (F - expo lab) + o) = 2 ^ (F - expo lab) ∧
      (q * 2 ^ (F - expo lab) + o) / 2 ^ (F - expo lab) = q ∧
      (q * 2 ^ (F - expo lab) + o) % 2 ^ (F - expo lab) = o := by
    intro F q o hF ho h1 h2
    have h2F : 2 ^ 1 ≤ 2 ^ F := Nat.pow_le_pow_right (by norm_num) hF
    have h3 : 2 ≤ q * 2 ^ (F - expo lab) + o := by omega
    refine ⟨h3, ?_, ?_, ?_⟩
    · unfold blockLen
      rw [(Nat.log2_eq_iff (by omega)).2 ⟨h1, h2⟩]
    · rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt ho, Nat.add_zero]
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ho]
  refine ⟨rfl, ?_, ?_⟩
  · intro F q o hF ho h1 h2 hor
    obtain ⟨k1, k2, k3, k4⟩ := key F q o hF ho h1 h2
    obtain ⟨-, -, i3, i4⟩ := run_inv G H compat hconn lab s hΔ _ k1
    rw [k2, k3, k4] at i3 i4
    by_cases h0 : o = 0 ∨ cbit lab q = false
    · exact i3 h0
    · push Not at h0
      have hq : cbit lab q = true := by simpa using h0.2
      have h4 := congrArg Prod.fst (i4 h0.1 hq)
      obtain ⟨n, hn, hhome, -⟩ := dfs_ball G H compat hconn hΔ
        (rad (learnt G s) (2 ^ (F - expo lab))) s
      have := rad_cost _ _ n hn
      refine h4.trans (hhome _ ?_)
      rcases hor with h | h
      · exact absurd h h0.2
      · omega
  · intro F q hF hz h1 h2 hq u hu
    obtain ⟨n, hn, -, hcov⟩ := dfs_ball G H compat hconn hΔ
      (rad (learnt G s) (2 ^ (F - expo lab))) s
    have hc := rad_cost _ _ n hn
    obtain ⟨m, hm, hmu⟩ := hcov u (hu.trans (le_rad hz hd))
    have hY : 0 < 2 ^ (F - expo lab) := by positivity
    refine ⟨m, by omega, ?_⟩
    obtain ⟨k1, k2, k3, k4⟩ := key F q m hF (by omega) (by omega) (by omega)
    obtain ⟨-, -, i3, i4⟩ := run_inv G H compat hconn lab s hΔ _ k1
    rw [k2, k3, k4] at i3 i4
    by_cases h0 : m = 0
    · subst h0
      exact (i3 (Or.inl rfl)).trans hmu
    · exact (congrArg Prod.fst (i4 h0 hq)).trans hmu

/-! ## 5. The meeting -/

section meeting

variable {V : Type*} {H : SimpleGraph V} {d z : ℕ}

/-- **Labels of different classes** (Lemmas 2.5-2.11 in this schedule): in one epoch the blocks of
the agent `S` are at least four times shorter, so one of its searches falls into the waiting part
of a block of the agent `L`. -/
theorem meet_level {pS pL : ℕ → V} {sS sL : V} {KS KL : ℕ} {cS cL : ℕ → Bool}
    (hS : Walks H d z pS sS KS cS) (hL : Walks H d z pL sL KL cL)
    (hev : ∀ q, q % 2 = 0 → cS q = true) (hK : KL + 2 ≤ KS) (hKL : 5 ≤ KL)
    (hdist : H.dist sS sL ≤ d) (F h a b : ℕ) (hF : KS ≤ F) (hh : 2 ^ F = 4 * h)
    (hz : 1 ≤ z) (hY : 8 * z ≤ 2 ^ (F - KS))
    (ha : 4 * h ≤ a) (ha' : a ≤ 5 * h) (hb : 4 * h ≤ b) (hb' : b ≤ 5 * h) :
    ∃ x < 3 * h, pS (a + x) = pL (b + x) := by
  have hF1 : 2 ^ (F + 1) = 8 * h := by rw [pow_succ, hh]; ring
  have hX : ∃ g, 2 ^ (F - KL) = 4 * g ∧ 2 ^ (F - KS) ≤ g := by
    refine ⟨2 ^ (F - KL - 2), ?_, Nat.pow_le_pow_right (by norm_num) (by omega)⟩
    rw [show F - KL = F - KL - 2 + 2 by omega, pow_add]
    simp; ring
  have h32 : 32 * 2 ^ (F - KL) ≤ 2 ^ F := by
    calc 32 * 2 ^ (F - KL) = 2 ^ (5 + (F - KL)) := by rw [pow_add]; norm_num
      _ ≤ 2 ^ F := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨g, hg, hYg⟩ := hX
  have hcovS := hS.cover F
  have hhomeL := hL.home F
  rw [hF1, hh] at hcovS hhomeL
  rw [hh] at h32
  generalize 2 ^ (F - KS) = Y at *
  generalize 2 ^ (F - KL) = X at *
  -- a block of the agent `L`
  have hXpos : 0 < X := by omega
  have e1 := Nat.div_add_mod b X
  have e2 := Nat.mod_lt b hXpos
  have e3 : (b / X + 1) * X = X * (b / X) + X := by ring
  -- an even block of the agent `S` in its waiting part
  obtain ⟨u, hu⟩ : ∃ u, u = a + ((b / X + 1) * X + g - b) := ⟨_, rfl⟩
  have f1 := Nat.div_add_mod u (2 * Y)
  have f2 := Nat.mod_lt u (show 0 < 2 * Y by omega)
  have f3 : 2 * (u / (2 * Y) + 1) * Y = 2 * Y * (u / (2 * Y)) + 2 * Y := by ring
  obtain ⟨m, hm, hmu⟩ := hcovS (2 * (u / (2 * Y) + 1)) (by omega) hY (by omega) (by omega)
    (hev _ (by omega)) sL hdist
  refine ⟨2 * (u / (2 * Y) + 1) * Y + m - a, by omega, ?_⟩
  have hhome := hhomeL (b / X + 1) (b + (2 * (u / (2 * Y) + 1) * Y + m - a) - (b / X + 1) * X)
    (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
  rw [show a + (2 * (u / (2 * Y) + 1) * Y + m - a) = 2 * (u / (2 * Y) + 1) * Y + m by omega, hmu]
  rw [show (b / X + 1) * X + (b + (2 * (u / (2 * Y) + 1) * Y + m - a) - (b / X + 1) * X) =
    b + (2 * (u / (2 * Y) + 1) * Y + m - a) by omega] at hhome
  exact hhome.symm

/-- **Labels of one class**: the blocks have the same length; either a search of the later agent
`B` falls into the waiting part of a block of `A`, or the blocks are almost aligned and a position
where the shifted transformed labels differ gives the meeting. -/
theorem meet_same {pA pB : ℕ → V} {sA sB : V} {K N : ℕ} {cA cB : ℕ → Bool}
    (hA : Walks H d z pA sA K cA) (hB : Walks H d z pB sB K cB)
    (hev : ∀ q, q % 2 = 0 → cB q = true) (hN : 1 ≤ N) (hKN : 2 ^ K = 32 * N)
    (hdiff : ∀ s base, ∃ q, base ≤ q ∧ q < base + (4 * N + 8) ∧ cA (q + s) ≠ cB q)
    (hAB : H.dist sA sB ≤ d) (hBA : H.dist sB sA ≤ d) (F h δ : ℕ) (hF : K ≤ F) (hF1 : 1 ≤ F)
    (hh : 2 ^ F = 4 * h) (hz : 1 ≤ z) (hY : 8 * z ≤ 2 ^ (F - K)) (hδ : δ ≤ h) :
    ∃ t, 4 * h ≤ t ∧ t < 7 * h ∧ pA (t + δ) = pB t := by
  have hF2 : 2 ^ (F + 1) = 8 * h := by rw [pow_succ, hh]; ring
  have hW : 4 * h = 32 * (N * 2 ^ (F - K)) := by
    rw [← hh, ← Nat.mul_assoc, ← hKN, ← pow_add]; congr 1; omega
  obtain ⟨g, hg⟩ : ∃ g, 2 ^ (F - K) = 4 * g := by
    have h3 : 2 ≤ F - K := by
      by_contra hc
      have : 2 ^ (F - K) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact ⟨2 ^ (F - K - 2), by rw [show F - K = F - K - 2 + 2 by omega, pow_add]; simp; ring⟩
  have cA' := hA.cover F
  have cB' := hB.cover F
  have oA := hA.home F
  have oB := hB.home F
  rw [hF2, hh] at cA' cB' oA oB
  generalize 2 ^ (F - K) = Y at *
  have hYpos : 0 < Y := by omega
  obtain ⟨W, hWdef⟩ : ∃ W, W = N * Y := ⟨_, rfl⟩
  rw [← hWdef] at hW
  have hYW : Y ≤ W := by rw [hWdef]; exact Nat.le_mul_of_pos_left _ hN
  have e1 := Nat.div_add_mod δ Y
  have e2 := Nat.mod_lt δ hYpos
  obtain ⟨s, hs⟩ : ∃ s, s = δ / Y := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = δ % Y := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = s * Y := ⟨_, rfl⟩
  have e3 : δ = S + ρ := by rw [hS, hs, hρ, Nat.mul_comm]; exact e1.symm
  rw [← hρ] at e2
  have hrange : ∀ q, 32 * N + 1 ≤ q → q < 32 * N + 1 + (4 * N + 8) →
      32 * W + Y ≤ q * Y ∧ q * Y + Y ≤ 45 * W := by
    intro q h1 h2
    have i1 := Nat.mul_le_mul_right Y h1
    have i2 := Nat.mul_le_mul_right Y (show q + 1 ≤ 45 * N by omega)
    have i3 : (32 * N + 1) * Y = 32 * W + Y := by rw [hWdef]; ring
    have i4 : 45 * N * Y = 45 * W := by rw [hWdef]; ring
    have i5 : (q + 1) * Y = q * Y + Y := by ring
    omega
  have hadd : ∀ q, (q + s) * Y = q * Y + S := fun q => by rw [hS]; ring
  have hadd1 : ∀ q, (q + (s + 1)) * Y = q * Y + S + Y := fun q => by rw [hS]; ring
  by_cases h1 : ρ < g
  · obtain ⟨q, hq1, hq2, hq⟩ := hdiff s (32 * N + 1)
    obtain ⟨r1, r2⟩ := hrange q hq1 hq2
    have ha := hadd q
    cases hcB : cB q with
    | true =>
      have hcA : cA (q + s) = false := by rw [hcB] at hq; simpa using hq
      obtain ⟨m, hm, hmu⟩ := cB' q hF1 hY (by omega) (by omega) hcB sA hBA
      refine ⟨q * Y + m, by omega, by omega, ?_⟩
      have := oA (q + s) (ρ + m) hF1 (by omega) (by omega) (by omega) (Or.inl hcA)
      rw [show (q + s) * Y + (ρ + m) = q * Y + m + δ by omega] at this
      rw [this, hmu]
    | false =>
      have hcA : cA (q + s) = true := by rw [hcB] at hq; simpa using hq
      obtain ⟨m, hm, hmu⟩ := cA' (q + s) hF1 hY (by omega) (by omega) hcA sB hAB
      refine ⟨q * Y + m - ρ, by omega, by omega, ?_⟩
      rw [show q * Y + m - ρ + δ = (q + s) * Y + m by omega, hmu]
      by_cases hmr : ρ ≤ m
      · have := oB q (m - ρ) hF1 (by omega) (by omega) (by omega) (Or.inl hcB)
        rw [show q * Y + (m - ρ) = q * Y + m - ρ by omega] at this
        exact this.symm
      · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        have i5 : (q' + 1) * Y = q' * Y + Y := by ring
        have := oB q' (Y + m - ρ) hF1 (by omega) (by omega) (by omega) (Or.inr (by omega))
        rw [show q' * Y + (Y + m - ρ) = (q' + 1) * Y + m - ρ by omega] at this
        exact this.symm
  · by_cases h2 : ρ < 3 * g
    · obtain ⟨r1, r2⟩ := hrange (2 * (16 * N + 1)) (by omega) (by omega)
      have ha := hadd (2 * (16 * N + 1))
      obtain ⟨m, hm, hmu⟩ := cB' (2 * (16 * N + 1)) hF1 hY (by omega) (by omega)
        (hev _ (by omega)) sA hBA
      refine ⟨2 * (16 * N + 1) * Y + m, by omega, by omega, ?_⟩
      have := oA (2 * (16 * N + 1) + s) (ρ + m) hF1 (by omega) (by omega) (by omega)
        (Or.inr (by omega))
      rw [show (2 * (16 * N + 1) + s) * Y + (ρ + m) = 2 * (16 * N + 1) * Y + m + δ by omega]
        at this
      rw [this, hmu]
    · obtain ⟨q, hq1, hq2, hq⟩ := hdiff (s + 1) (32 * N + 1)
      obtain ⟨r1, r2⟩ := hrange q hq1 hq2
      have ha := hadd q
      have ha1 := hadd1 q
      cases hcB : cB q with
      | true =>
        have hcA : cA (q + (s + 1)) = false := by rw [hcB] at hq; simpa using hq
        obtain ⟨m, hm, hmu⟩ := cB' q hF1 hY (by omega) (by omega) hcB sA hBA
        refine ⟨q * Y + m, by omega, by omega, ?_⟩
        rw [hmu]
        by_cases hmr : ρ + m < Y
        · have := oA (q + s) (ρ + m) hF1 hmr (by omega) (by omega) (Or.inr (by omega))
          rwa [show (q + s) * Y + (ρ + m) = q * Y + m + δ by omega] at this
        · have := oA (q + (s + 1)) (ρ + m - Y) hF1 (by omega) (by omega) (by omega) (Or.inl hcA)
          rwa [show (q + (s + 1)) * Y + (ρ + m - Y) = q * Y + m + δ by omega] at this
      | false =>
        have hcA : cA (q + (s + 1)) = true := by rw [hcB] at hq; simpa using hq
        obtain ⟨m, hm, hmu⟩ := cA' (q + (s + 1)) hF1 hY (by omega) (by omega) hcA sB hAB
        refine ⟨q * Y + (Y - ρ + m), by omega, by omega, ?_⟩
        rw [show q * Y + (Y - ρ + m) + δ = (q + (s + 1)) * Y + m by omega, hmu]
        exact (oB q (Y - ρ + m) hF1 (by omega) (by omega) (by omega) (Or.inl hcB)).symm

/-- **The meeting of two solo runs**, `A` woken first: if the delay is at least `2 ^ (E + 1)`, the
first search of the epoch `E` of `A` finds `B` dormant; otherwise they meet in the epoch `E + 3`. -/
theorem meet_ordered {pA pB : ℕ → V} {sA sB : V} {KA KB : ℕ} {cA cB : ℕ → Bool}
    (hA : Walks H d z pA sA KA cA) (hB : Walks H d z pB sB KB cB)
    (hevA : ∀ q, q % 2 = 0 → cA q = true) (hevB : ∀ q, q % 2 = 0 → cB q = true)
    (hKA : 5 ≤ KA) (hKB : 5 ≤ KB)
    (hsep : KA + 2 ≤ KB ∨ KB + 2 ≤ KA ∨ (KA = KB ∧ ∃ N, 1 ≤ N ∧ 2 ^ KA = 32 * N ∧
      ∀ s base, ∃ q, base ≤ q ∧ q < base + (4 * N + 8) ∧ cA (q + s) ≠ cB q))
    (hdist : H.dist sA sB ≤ d) (hz : 1 ≤ z) (E : ℕ) (hEA : KA ≤ E) (hEB : KB ≤ E)
    (hzA : 8 * z ≤ 2 ^ (E - KA)) (hzB : 8 * z ≤ 2 ^ (E - KB)) (wA wB : ℕ) (hw : wA ≤ wB) :
    ∃ r, r - wB ≤ 2 ^ (E + 4) ∧ r - wA ≤ 2 ^ (E + 5) ∧ pA (r - wA) = pB (r - wB) := by
  have hBA : H.dist sB sA ≤ d := by rw [SimpleGraph.dist_comm]; exact hdist
  have p1 : 2 ^ (E + 1) = 2 * 2 ^ E := by rw [pow_succ]; ring
  have p3 : 2 ^ (E + 3) = 4 * (2 * 2 ^ E) := by rw [pow_add]; ring
  have p4 : 2 ^ (E + 4) = 16 * 2 ^ E := by rw [pow_add]; ring
  have p5 : 2 ^ (E + 5) = 32 * 2 ^ E := by rw [pow_add]; ring
  rw [p4, p5]
  by_cases hδ : 2 * 2 ^ E ≤ wB - wA
  · have hq : 2 ^ KA * 2 ^ (E - KA) = 2 ^ E := by rw [← pow_add]; congr 1; omega
    have hle : 2 ^ (E - KA) ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    have hpar : 2 ^ KA % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    obtain ⟨m, hm, hmu⟩ := hA.cover E (2 ^ KA) (by omega) hzA hq.ge (by rw [hq, p1]; omega)
      (hevA _ hpar) sB hdist
    rw [hq] at hmu
    refine ⟨wA + (2 ^ E + m), by omega, by omega, ?_⟩
    rw [show wA + (2 ^ E + m) - wA = 2 ^ E + m by omega, hmu,
      show wA + (2 ^ E + m) - wB = 0 by omega, hB.zero]
  · push Not at hδ
    have mono : ∀ K, 8 * z ≤ 2 ^ (E - K) → 8 * z ≤ 2 ^ (E + 3 - K) := fun K h =>
      h.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rcases hsep with h | h | ⟨rfl, N, hN, hKN, hdiff⟩
    · obtain ⟨x, hx, hxe⟩ := meet_level hB hA hevB h hKA hBA (E + 3) (2 * 2 ^ E)
        (4 * (2 * 2 ^ E)) (4 * (2 * 2 ^ E) + (wB - wA)) (by omega) p3 hz (mono _ hzB)
        le_rfl (by omega) (by omega) (by omega)
      refine ⟨wB + (4 * (2 * 2 ^ E) + x), by omega, by omega, ?_⟩
      rw [show wB + (4 * (2 * 2 ^ E) + x) - wA = 4 * (2 * 2 ^ E) + (wB - wA) + x by omega,
        show wB + (4 * (2 * 2 ^ E) + x) - wB = 4 * (2 * 2 ^ E) + x by omega]
      exact hxe.symm
    · obtain ⟨x, hx, hxe⟩ := meet_level hA hB hevA h hKB hdist (E + 3) (2 * 2 ^ E)
        (4 * (2 * 2 ^ E) + (wB - wA)) (4 * (2 * 2 ^ E)) (by omega) p3 hz (mono _ hzA)
        (by omega) (by omega) le_rfl (by omega)
      refine ⟨wB + (4 * (2 * 2 ^ E) + x), by omega, by omega, ?_⟩
      rw [show wB + (4 * (2 * 2 ^ E) + x) - wA = 4 * (2 * 2 ^ E) + (wB - wA) + x by omega,
        show wB + (4 * (2 * 2 ^ E) + x) - wB = 4 * (2 * 2 ^ E) + x by omega]
      exact hxe
    · obtain ⟨t, h1, h2, ht⟩ := meet_same hA hB hevB hN hKN hdiff hdist hBA (E + 3) (2 * 2 ^ E)
        (wB - wA) (by omega) (by omega) p3 hz (mono _ hzA) (by omega)
      refine ⟨wB + t, by omega, by omega, ?_⟩
      rw [show wB + t - wA = t + (wB - wA) by omega, show wB + t - wB = t by omega]
      exact ht

end meeting

/-! ## 6. The time bound -/

/-- The epoch that decides: its blocks are long enough for both labels. -/
def epoch (z la lb : ℕ) : ℕ := Nat.clog 2 (8 * z) + max (expo la) (expo lb)

theorem two_pow_expo (ℓ : ℕ) : 2 ^ expo ℓ = 32 * 4 ^ lvl ℓ := by
  unfold expo
  rw [pow_add, pow_mul]
  norm_num
  ring

theorem size_le_log2 {ℓ L : ℕ} (h : ℓ ≤ L) : Nat.size ℓ ≤ Nat.log2 L + 1 :=
  (Nat.size_le_size h).trans (Nat.size_le.2 Nat.lt_log2_self)

theorem two_pow_expo_le {ℓ L : ℕ} (h : ℓ ≤ L) : 2 ^ expo ℓ ≤ 128 * (Nat.log2 L + 1) := by
  rw [two_pow_expo]
  have h1 := size_le_log2 h
  have h2 : 4 ^ lvl ℓ ≤ 4 * (Nat.log2 L + 1) := by
    unfold lvl
    by_cases hs : Nat.size ℓ ≤ 1
    · rw [Nat.clog_of_right_le_one hs]; omega
    · have hp := Nat.pow_pred_clog_lt_self (b := 4) (by norm_num) (show 1 < Nat.size ℓ by omega)
      have hc : 0 < Nat.clog 4 (Nat.size ℓ) := Nat.clog_pos (by norm_num) (by omega)
      have e : 4 ^ Nat.clog 4 (Nat.size ℓ) = 4 * 4 ^ (Nat.clog 4 (Nat.size ℓ)).pred := by
        rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos hc).symm
      omega
  omega

/-- The length of the deciding epoch is `O(z log L)`. -/
theorem epoch_le {z la lb L : ℕ} (hz : 1 ≤ z) (ha : la ≤ L) (hb : lb ≤ L) :
    2 ^ (epoch z la lb + 4) ≤ 32768 * (z * (Nat.log2 L + 1)) := by
  have h1 : 2 ^ Nat.clog 2 (8 * z) ≤ 16 * z := by
    have hp := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < 8 * z by omega)
    have hc : 0 < Nat.clog 2 (8 * z) := Nat.clog_pos (by norm_num) (by omega)
    have e : 2 ^ Nat.clog 2 (8 * z) = 2 * 2 ^ (Nat.clog 2 (8 * z)).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos hc).symm
    omega
  have h2 : 2 ^ max (expo la) (expo lb) ≤ 128 * (Nat.log2 L + 1) := by
    rcases max_choice (expo la) (expo lb) with h | h <;> rw [h]
    · exact two_pow_expo_le ha
    · exact two_pow_expo_le hb
  unfold epoch
  rw [pow_add, pow_add]
  calc 2 ^ Nat.clog 2 (8 * z) * 2 ^ max (expo la) (expo lb) * 2 ^ 4
      ≤ 16 * z * (128 * (Nat.log2 L + 1)) * 2 ^ 4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
    _ = 32768 * (z * (Nat.log2 L + 1)) := by ring

/-- The classes of two different labels are far apart, or equal with distinguishable bits. -/
theorem labels_sep {la lb : ℕ} (hab : la ≠ lb) :
    expo la + 2 ≤ expo lb ∨ expo lb + 2 ≤ expo la ∨ (expo la = expo lb ∧ ∃ N, 1 ≤ N ∧
      2 ^ expo la = 32 * N ∧ ∀ s base, ∃ q, base ≤ q ∧ q < base + (4 * N + 8) ∧
        cbit la (q + s) ≠ cbit lb q) := by
  unfold expo
  rcases lt_trichotomy (lvl la) (lvl lb) with h | h | h
  · left; omega
  · right; right
    exact ⟨by omega, 4 ^ lvl la, Nat.one_le_pow _ _ (by norm_num), two_pow_expo la,
      cbit_differ hab h⟩
  · right; left; omega

/-- **Two solo runs with different labels meet** within `2 ^ (epoch + 4)` rounds of the later
wake-up, for every pair of wake-up rounds. -/
theorem solo_meet {V : Type*} {D : ℕ} (G : PortGraph V D) (H : SimpleGraph V)
    (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (hconn : H.Connected) {la lb : ℕ} (hab : la ≠ lb) (sA sB : V) {Δ d : ℕ}
    (hA : learnt G sA = Δ) (hB : learnt G sB = Δ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (hdist : H.dist sA sB ≤ d) (hd : 2 ≤ Δ ∨ d ≤ 1) (wA wB : ℕ) :
    ∃ r, r - max wA wB ≤ 2 ^ (epoch (regularBall Δ d) la lb + 4) ∧
      r - min wA wB ≤ 2 ^ (epoch (regularBall Δ d) la lb + 5) ∧
      (run G la sA (r - wA)).1 = (run G lb sB (r - wB)).1 := by
  have WA := walks_run G H compat hconn la sA (by rw [hA]; exact hΔ) d (by rw [hA]; exact hd)
  have WB := walks_run G H compat hconn lb sB (by rw [hB]; exact hΔ) d (by rw [hB]; exact hd)
  rw [hA] at WA
  rw [hB] at WB
  have hz := regularBall_pos Δ d
  have hcl : 8 * regularBall Δ d ≤ 2 ^ Nat.clog 2 (8 * regularBall Δ d) :=
    Nat.le_pow_clog (by norm_num) _
  have h5 : ∀ ℓ, 5 ≤ expo ℓ := fun ℓ => by unfold expo; omega
  have hma := le_max_left (expo la) (expo lb)
  have hmb := le_max_right (expo la) (expo lb)
  have hzA : 8 * regularBall Δ d ≤ 2 ^ (epoch (regularBall Δ d) la lb - expo la) :=
    hcl.trans (Nat.pow_le_pow_right (by norm_num) (by unfold epoch; omega))
  have hzB : 8 * regularBall Δ d ≤ 2 ^ (epoch (regularBall Δ d) la lb - expo lb) :=
    hcl.trans (Nat.pow_le_pow_right (by norm_num) (by unfold epoch; omega))
  have hEA : expo la ≤ epoch (regularBall Δ d) la lb := by unfold epoch; omega
  have hEB : expo lb ≤ epoch (regularBall Δ d) la lb := by unfold epoch; omega
  rcases le_total wA wB with hw | hw
  · rw [max_eq_right hw, min_eq_left hw]
    exact meet_ordered WA WB (cbit_even la) (cbit_even lb) (h5 _) (h5 _) (labels_sep hab)
      hdist hz _ hEA hEB hzA hzB wA wB hw
  · rw [max_eq_left hw, min_eq_right hw]
    obtain ⟨r, h1, h2, h3⟩ := meet_ordered WB WA (cbit_even lb) (cbit_even la) (h5 _) (h5 _)
      (labels_sep hab.symm) (by rw [SimpleGraph.dist_comm]; exact hdist) hz _ hEB hEA hzB hzA
      wB wA hw
    exact ⟨r, h1, h2, h3.symm⟩

/-! ## 7. The degree of an internally regular tree -/

section degree

variable {k D : ℕ} (G : PortGraph (Fin k) D) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)

include compat in
/-- The ports of a node are its neighbours. -/
theorem degree_eq_nbrCount (v : Fin k) : G.degree v = nbrCount H v := by
  have h1 : Finset.univ.filter (H.Adj v) =
      (Finset.univ.filter (fun p : Fin D => p.val < G.degree v)).image (G.nbr v) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, compat]
  unfold nbrCount
  rw [h1, Finset.card_image_of_injOn]
  · rw [Fin.card_filter_val_lt]; exact (min_eq_right (G.degree_le v)).symm
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
    by_contra hne
    exact G.nbr_inj v p q hp hq hne hpq

include compat in
/-- **The learnt degree is the internal degree**: it bounds every degree and is attained; if it is
`1` the tree is one edge. -/
theorem learnt_spec (hconn : H.Connected) (hreg : InternalRegularGraph H) (s : Fin k) :
    (∀ v, G.degree v ≤ learnt G s) ∧ (∃ v, G.degree v = learnt G s) ∧
      (2 ≤ learnt G s ∨ ∀ u, H.dist s u ≤ 1) := by
  obtain ⟨hk, c, hc⟩ := hreg
  simp only [← degree_eq_nbrCount G H compat] at hc
  have big : ∀ v, 2 ≤ G.degree v → ∀ u, G.degree u ≤ G.degree v := by
    intro v hv u
    by_cases hu : 2 ≤ G.degree u
    · rw [hc u hu, hc v hv]
    · omega
  have hpos : 1 ≤ G.degree s := by
    have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
    obtain ⟨x, hx⟩ := hconn.preconnected.exists_adj_of_nontrivial s
    obtain ⟨p, hp, -⟩ := (compat s x).1 hx
    omega
  by_cases h : G.degree s = 1 ∧ 0 < D
  · have h0 : (⟨0, h.2⟩ : Fin D).val < G.degree s := by show 0 < G.degree s; omega
    have hl : learnt G s = G.degree (G.nbr s ⟨0, h.2⟩) := by unfold learnt; rw [dite_eq_left h]
    rw [hl]
    by_cases h2 : 2 ≤ G.degree (G.nbr s ⟨0, h.2⟩)
    · exact ⟨big _ h2, ⟨_, rfl⟩, Or.inl h2⟩
    · have hr := G.rev_valid s ⟨0, h.2⟩ h0
      have hr0 : G.rev s ⟨0, h.2⟩ = ⟨0, h.2⟩ := Fin.ext (show (G.rev s ⟨0, h.2⟩).val = 0 by omega)
      have hs := G.rev_spec s ⟨0, h.2⟩ h0
      rw [hr0] at hs
      have hcl : ∀ a u, H.Walk a u → (a = s ∨ a = G.nbr s ⟨0, h.2⟩) →
          (u = s ∨ u = G.nbr s ⟨0, h.2⟩) := by
        intro a u wk
        induction wk with
        | nil => exact id
        | @cons a x _ hadj _ ih =>
          intro ha
          refine ih ?_
          obtain ⟨p, hp, hpx⟩ := (compat a x).1 hadj
          rcases ha with rfl | rfl
          · have : p = ⟨0, h.2⟩ := Fin.ext (show p.val = 0 by omega)
            right; rw [← hpx, this]
          · have : p = ⟨0, h.2⟩ := Fin.ext (show p.val = 0 by omega)
            left; rw [← hpx, this, hs]
      have hall : ∀ u, u = s ∨ u = G.nbr s ⟨0, h.2⟩ := fun u =>
        (hconn.preconnected s u).elim fun wk => hcl s u wk (Or.inl rfl)
      refine ⟨fun v => ?_, ⟨_, rfl⟩, Or.inr fun u => ?_⟩
      · rcases hall v with rfl | rfl <;> omega
      · rcases hall u with rfl | rfl
        · rw [SimpleGraph.dist_self]; omega
        · exact (SimpleGraph.dist_eq_one_iff_adj.2 ((compat _ _).2 ⟨_, h0, rfl⟩)).le
  · have hD := G.degree_le s
    have h2 : 2 ≤ G.degree s := by
      by_contra hlt
      exact h ⟨by omega, by omega⟩
    have hl : learnt G s = G.degree s := by unfold learnt; rw [dite_eq_right h]
    rw [hl]
    exact ⟨big _ h2, ⟨_, rfl⟩, Or.inl h2⟩

end degree

/-! ## 8. The engine: the run of the program is the two solo runs until they meet

The register program, the solo-step lemmas and the theorem that the run follows the two solo runs
until they meet are shared with `Rows/LabelledTaShmaEngine.lean` in
`Shared/SoloRunBridge.lean` (hub task #6725; `soProgram`, `soAlgorithm`, `stateAt` and
`two_agents` here are thin names for it); `instance_of_solo` is stated per instance, for
`model_labelled_infinite_trees_regBall`. -/


/-- Of three agents of a team of two, two are equal. -/
theorem two_agents (a b i : Fin 2) (hab : a ≠ b) : i = a ∨ i = b :=
  Shared.SoloRun.two_agents a b i hab

/-- Encode the solo state in a register and stay once both agents occupy the same node
(`Shared.SoloRun.soloProgram`). -/
abbrev soProgram {St : Type} [Denumerable St] (init : St) (dec : Rule St) :
    MobilityMatters.Assemble.GraphAgents.GraphAgentProgram :=
  Shared.SoloRun.soloProgram init dec

/-- The program, with an output channel that produces nothing. -/
abbrev soAlgorithm {St : Type} [Denumerable St] (init : St) (dec : Rule St) :
    MobilityMatters.Assemble.GraphAgents.GraphAgentAlgorithm :=
  Shared.SoloRun.soloAlgorithm init dec

open MobilityMatters.Survey.Rendezvous.Shared.SoloRun (stateAt)

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Survey.Rendezvous.Models in
/-- The program as an algorithm of the variant's model: it is silent. -/
def soAlgo {St : Type} [Denumerable St] (init : St) (dec : Rule St) :
    model_labelled_infinite_trees_regBall.Algo :=
  ⟨soAlgorithm init dec, fun _ _ _ _ => rfl⟩

open MobilityMatters.Common MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models in
/-- **From the solo runs to the model**: on an admitted instance whose two solo runs meet within
`B` rounds of the later wake-up and `K` rounds of the earlier one, for every pair of wake-up
rounds, the program solves the instance, in time at most `B`. -/
theorem instance_of_solo {St : Type} [Denumerable St] (init : St) (dec : Rule St)
    (w : GraphAgentInstance)
    (hw : model_labelled_infinite_trees_regBall.admits (soAlgo init dec) w) (B K : ℕ)
    (hS : ∀ i j : Fin w.team, i ≠ j → ∀ wA wB : ℕ, ∃ r, r - max wA wB ≤ B ∧ r - min wA wB ≤ K ∧
      ((step w.G dec (w.labels i))^[r - wA] (w.start i, init)).1 =
        ((step w.G dec (w.labels j))^[r - wB] (w.start j, init)).1) :
    model_labelled_infinite_trees_regBall.Solves (soAlgo init dec) w ∧
      model_labelled_infinite_trees_regBall.time (soAlgo init dec) w ≤ B ∧
      model_labelled_infinite_trees_regBall.timeBounded (soAlgo init dec) w := by
  classical
  have hteam : w.team = 2 := hw.1
  have hgood : w.goodCount = 2 := by
    obtain ⟨-, -, -, -, hgood, -⟩ := hw
    rw [hgood.2.2 rfl, hteam]
  let a : Fin (soProgram init dec).agents := ⟨0, by show 0 < 2; decide⟩
  let b : Fin (soProgram init dec).agents := ⟨1, by show 1 < 2; decide⟩
  have hab : a ≠ b := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have h : (soProgram init dec).agents = w.team := hteam.symm
  let label (i : Fin (soProgram init dec).agents) := w.labels (Fin.cast h i)
  let start (i : Fin (soProgram init dec).agents) := w.start (Fin.cast h i)
  have hrun (e : GraphAgentExecution (soAlgorithm init dec) w)
      (hT : Assemble.GraphAgentsDelay.IsDelayedFSync e.sched)
      (h0 : e.conf 0 = parts_labelled_infinite_trees.initialConf w (soProgram init dec) h)
      (hok : parts_labelled_infinite_trees.execOk axes_labelled_infinite_trees w h e) :
      (∃ r ≤ execDelay e + B, parts_labelled_infinite_trees.holdsAt e r) ∧
        ∀ t i, ∃ j ≤ K, (e.conf t i).1.2.reg =
          Encodable.encode ((step w.G dec (label i))^[j] (start i, init)).2 := by
    obtain ⟨wake, hds⟩ := hT
    obtain ⟨r, htime, hmem, hmeet⟩ := hS (Fin.cast h a) (Fin.cast h b)
      (fun he => hab (Fin.cast_injective h he)) (wake a) (wake b)
    have hex : ∃ r, ((step w.G dec (label a))^[r - wake a] (start a, init)).1 =
        ((step w.G dec (label b))^[r - wake b] (start b, init)).1 := ⟨r, hmeet⟩
    let r0 := Nat.find hex
    have hmeet0 := Nat.find_spec hex
    have hmin0 : ∀ j < r0, ((step w.G dec (label a))^[j - wake a] (start a, init)).1 ≠
        ((step w.G dec (label b))^[j - wake b] (start b, init)).1 :=
      fun j hj => Nat.find_min hex hj
    have hle : r0 ≤ r := Nat.find_min' hex hmeet
    have hlabel (i : Fin (soProgram init dec).agents) :
        (e.conf 0 i).1.2.label = some (label i) := by
      rw [h0]
      rfl
    have hinit (i : Fin (soProgram init dec).agents) :
        stateAt init dec (e.conf 0) i = (start i, init) := by
      rw [h0]
      change (start i, Denumerable.ofNat St (Encodable.encode init)) = (start i, init)
      rw [Denumerable.ofNat_encode]
    have hfol : ∀ t i, e.FollowsStep t i := hok.1
    have hR := Shared.SoloRun.solo_run_eq init dec (fun lab => step w.G dec lab) (fun _ _ => rfl) e hfol wake hds a b hab (label a) (label b)
      (hlabel a) (hlabel b) r0 (by rw [hinit a, hinit b]; exact hmeet0)
      (by rw [hinit a, hinit b]; exact hmin0)
    have hpos0 : (e.conf r0 a).1.1 = (e.conf r0 b).1.1 := by
      obtain ⟨ha, hb⟩ := hR r0
      change (stateAt init dec (e.conf r0) a).1 = (stateAt init dec (e.conf r0) b).1
      rw [ha, hb, min_self, hinit a, hinit b]
      exact hmeet0
    have hd : max (wake a) (wake b) ≤ execDelay e :=
      max_le (Shared.SoloRun.solo_wake_le_execDelay init dec e wake hds a)
        (Shared.SoloRun.solo_wake_le_execDelay init dec e wake hds b)
    refine ⟨⟨r0, by omega, a, b, ?_, ?_, hab, hpos0⟩, fun t i => ?_⟩
    · simp only [goodTeamOf]
      rw [hgood]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a.isLt⟩
    · simp only [goodTeamOf]
      rw [hgood]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b.isLt⟩
    · have hreg : (e.conf t i).1.2.reg = Encodable.encode (stateAt init dec (e.conf t) i).2 :=
        (Denumerable.encode_ofNat _).symm
      have hj : min t r0 - wake i ≤ K := by
        have hi : min (wake a) (wake b) ≤ wake i := by
          rcases two_agents a b i hab with rfl | rfl
          · exact min_le_left _ _
          · exact min_le_right _ _
        have ht := min_le_right t r0
        omega
      refine ⟨min t r0 - wake i, hj, ?_⟩
      rcases two_agents a b i hab with rfl | rfl
      · rw [hreg, (hR t).1, hinit]
      · rw [hreg, (hR t).2, hinit]
  have hTB : parts_labelled_infinite_trees.TimeBoundD axes_labelled_infinite_trees
      (soAlgorithm init dec) w h B :=
    fun e hT h0 hok => (hrun e hT h0 hok).1
  have htime : model_labelled_infinite_trees_regBall.time (soAlgo init dec) w ≤ B :=
    Shared.instanceTimeD_le_of_timeBoundD parts_labelled_infinite_trees
      axes_labelled_infinite_trees (soAlgorithm init dec) w h B hTB
  refine ⟨?_, htime, ⟨h, B, hTB⟩⟩
  refine ⟨h, ⟨fun _ _ _ _ => rfl, ?_⟩, fun he => absurd he (by decide), fun _ => hteam, ?_⟩
  · let bits (i : Fin (soProgram init dec).agents) (j : ℕ) :=
      Nat.size (Encodable.encode ((step w.G dec (label i))^[j] (start i, init)).2)
    let maxima (i : Fin (soProgram init dec).agents) := (Finset.range (K + 1)).sup (bits i)
    refine ⟨Finset.univ.sup maxima, ?_⟩
    rintro _ ⟨reg, ⟨h', e, t, i, hT, h0, hok, -, -, rfl⟩, rfl⟩
    obtain ⟨j, hjK, hjreg⟩ := (hrun e hT h0 hok).2 t i
    show Nat.size (e.conf t i).1.2.reg ≤ _
    rw [hjreg]
    exact (Finset.le_sup (f := bits i) (Finset.mem_range.2 (Nat.lt_succ_of_le hjK))).trans
      (Finset.le_sup (f := maxima) (Finset.mem_univ i))
  · intro h' e hT h0 hok
    obtain ⟨r, -, a', b', -, -, hab', hmeet⟩ := (hrun e hT h0 hok).1
    exact ⟨r, a', b', hab', hmeet⟩

/-! ## 9. The row -/

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Survey.Rendezvous.Models in
/-- The facts of an admitted instance the row uses: distinct labels on a connected graph. -/
theorem admitted_facts (w : GraphAgentInstance)
    (hw : model_labelled_infinite_trees_regBall.admits (soAlgo init dec) w) :
    Function.Injective w.labels ∧ w.H.Connected := by
  obtain ⟨-, -, hinj, -, -, -, -, hconn, -⟩ := hw
  exact ⟨hinj, hconn trivial⟩

open MobilityMatters.Assemble.GraphAgents in
/-- On an internally regular tree every agent learns the largest degree. -/
theorem learnt_eq_largestDegree (w : GraphAgentInstance) (hconn : w.H.Connected)
    (hreg : InternalRegular w) (s : Fin w.n) : learnt w.G s = largestDegree w := by
  obtain ⟨h1, ⟨v, hv⟩, -⟩ := @learnt_spec w.n w.D w.G w.H w.hAdj w.compat hconn hreg s
  have hdg := @degree_eq_nbrCount w.n w.D w.G w.H w.hAdj w.compat
  refine le_antisymm ?_ (Finset.sup_le fun u _ => ?_)
  · rw [← hv, hdg v]
    exact Finset.le_sup (f := fun v : Fin w.n => @nbrCount w.n w.H w.hAdj v) (Finset.mem_univ v)
  · exact (hdg u).ge.trans (h1 u)

open MobilityMatters.Assemble.GraphAgents in
/-- On an instance of the class the solo runs of two agents meet in `O(z(D) log L)` rounds of the
later wake-up, and in a number of rounds of the earlier one that does not depend on the delay. -/
theorem solo_instance (w : GraphAgentInstance) (hinj : Function.Injective w.labels)
    (hconn : w.H.Connected) (hreg : InternalRegular w) :
    ∃ K, ∀ i j : Fin w.team, i ≠ j → ∀ wA wB : ℕ, ∃ r,
      r - max wA wB ≤
        32768 * (regBall w * (Nat.log2 (Assemble.GraphAgentsArbitraryLabels.labelSpace w) + 1)) ∧
      r - min wA wB ≤ K ∧
      (run w.G (w.labels i) (w.start i) (r - wA)).1 =
        (run w.G (w.labels j) (w.start j) (r - wB)).1 := by
  have hspec := @learnt_spec w.n w.D w.G w.H w.hAdj w.compat hconn hreg
  have hdeg := learnt_eq_largestDegree w hconn hreg
  have hD0 : 2 ≤ largestDegree w ∨
      Assemble.GraphAgentsArbitraryLabels.startDistance w ≤ 1 := by
    by_cases h2 : 2 ≤ largestDegree w
    · exact Or.inl h2
    · refine Or.inr (Finset.sup_le fun ij _ => ?_)
      obtain ⟨-, -, h | h⟩ := hspec (w.start ij.1)
      · rw [hdeg] at h; exact absurd h h2
      · exact h _
  have hΔ : ∀ v, w.G.degree v ≤ largestDegree w := fun v => by
    rw [← hdeg v]; exact (hspec v).1 v
  refine ⟨(Finset.univ : Finset (Fin w.team × Fin w.team)).sup
    fun ij => 2 ^ (epoch (regBall w) (w.labels ij.1) (w.labels ij.2) + 5), ?_⟩
  intro i j hij wA wB
  have hdist : w.H.dist (w.start i) (w.start j) ≤
      Assemble.GraphAgentsArbitraryLabels.startDistance w :=
    Finset.le_sup (f := fun ij : Fin w.team × Fin w.team =>
      w.H.dist (w.start ij.1) (w.start ij.2)) (Finset.mem_univ (i, j))
  obtain ⟨r, h1, h2, h3⟩ := solo_meet w.G w.H w.compat hconn (fun he => hij (hinj he))
    (w.start i) (w.start j) (hdeg _) (hdeg _) hΔ hdist hD0 wA wB
  have hz : 1 ≤ regBall w := regularBall_pos _ _
  have hB := epoch_le hz (Assemble.GraphAgentsArbitraryLabels.label_le_space w i)
    (Assemble.GraphAgentsArbitraryLabels.label_le_space w j)
  have hK := Finset.le_sup (f := fun ij : Fin w.team × Fin w.team =>
    2 ^ (epoch (regBall w) (w.labels ij.1) (w.labels ij.2) + 5)) (Finset.mem_univ (i, j))
  exact ⟨r, le_trans h1 hB, le_trans h2 hK, h3⟩

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Survey.Rendezvous.Models in
/-- **[Bhagat2024Deterministic] Theorem 2.1 on one instance** of the class: the algorithm solves it
in at most `32768 z(D) (log₂ L + 1)` rounds from the later wake-up, `D` the initial distance and
`L` the largest label. -/
theorem urt_instance (w : GraphAgentInstance)
    (hw : model_labelled_infinite_trees_regBall.admits (soAlgo init dec) w)
    (hreg : InternalRegular w) :
    model_labelled_infinite_trees_regBall.Solves (soAlgo init dec) w ∧
      model_labelled_infinite_trees_regBall.time (soAlgo init dec) w ≤
        32768 * (regBall w * (Nat.log2 (Assemble.GraphAgentsArbitraryLabels.labelSpace w) + 1)) ∧
      model_labelled_infinite_trees_regBall.timeBounded (soAlgo init dec) w := by
  obtain ⟨hinj, hconn⟩ := admitted_facts w hw
  obtain ⟨K, hK⟩ := solo_instance w hinj hconn hreg
  exact instance_of_solo init dec w hw _ K hK

/-- The class of the row has an instance the algorithm is admitted on: the two-node path. -/
theorem admits_edge : MobilityMatters.Survey.Rendezvous.Models.model_labelled_infinite_trees_regBall.admits
    (soAlgo init dec) (PathLabelLower.pathOf 0 2 (by decide) (fun _ => 0) (fun i => i.val + 1)) :=
  ⟨rfl, PathLabelLower.pathOf_ok .delay _ _ _ _ _ (fun _ _ h => Fin.ext (Nat.succ_injective h))
    fun _ => Nat.succ_pos _⟩

/-- The class of the row has a member that the model admits for this algorithm: the two-node path.
Stated here because the credit check reads the witness from the module of the row's proof. -/
theorem obligation_Bhagat2024Deterministic_labelled_infinite_trees_0_at_model_inhabited :
    Claims.rendezvous.obligation_Bhagat2024Deterministic_labelled_infinite_trees_0_at_model_inhabited :=
  ⟨soAlgo init dec, _, admits_edge, PathLabelLower.pathOf_regular _ _ _ _ _⟩

/-- **[Bhagat2024Deterministic] Theorem 2.1, the generated row**: `O(z(D) log L)` rounds on finite
internally regular trees, with one constant for all degrees. -/
theorem obligation_Bhagat2024Deterministic_labelled_infinite_trees_0 :
    Claims.rendezvous.obligation_Bhagat2024Deterministic_labelled_infinite_trees_0_at_model :=
  ⟨soAlgo init dec, 0, ⟨_, ⟨admits_edge, trivial⟩, PathLabelLower.pathOf_regular _ _ _ _ _⟩,
    trivial, trivial,
    ⟨⟨32768, fun w hw => (urt_instance w hw.1.1 hw.2).2.1.trans (Nat.le_add_right _ _)⟩,
      fun w hw => (urt_instance w hw.1.1 hw.2).2.2⟩,
    fun w hw => (urt_instance w hw.1.1 hw.2).1⟩

end MobilityMatters.Survey.Rendezvous.Rows.LabelledInfiniteTreesUpper
