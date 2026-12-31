module

public import MobilityMatters.Survey.MapConstruction.Capture.Moves
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Map construction by a team, `n` and `k` known: Explore-and-Capture ([Das2007Map] Theorems 6.1, 6.2)

Hub task 6810.  Source: S. Das, P. Flocchini, S. Kutten, A. Nayak, N. Santoro, *Map construction of
unknown graphs by multiple agents*, §6 (pp.45-47).  Model: `model_team_coprime .both` of
`Survey/MapConstruction/Model.lean` (hub task 94), unchanged.  The time is the number of edge
traversals of all agents (p.35), the least bound that holds in every fair asynchronous execution.

| [Das2007Map] | Lean | status |
|---|---|---|
| Lemma 3.1, p.39 and Observation 6.1, p.46: in every phase the territories are disjoint, and a finished search names every port of its territory once | `Capture.Glob.disj`, `Capture.Expl` (in `Capture.inv_run`) | PROVED (that the territories are trees is NOT FORMALISED: the proofs do not need it) |
| Lemma 6.1, p.46 | `Capture.Glob.bdry` | PROVED as: the far ends of the ports of a territory of phase `i` carry a mark of phase `i` or higher |
| Lemma 6.2 (a), p.46: while there are two agents, one reaches the next phase | `Capture.leader_exists` | PROVED as: the agents cannot all become passive |
| Lemma 6.2 (b), p.46: at most half of the agents reach the next phase | `Capture.half` | PROVED |
| Theorem 6.1, p.47: LMC is solved if and only if `gcd(n, k) = 1` | `capture_solves_iff`; failure is declared at once otherwise: `capture_failure` | PROVED for the algorithm with one repair, see below |
| Theorem 6.1, p.47: at most `log k` phases | `Capture.phases_le` | PROVED with `log2 k + 1` in place of `log k` (off by one in the paper: its inequality `k / 2^(i-1) ≥ 1` gives `i ≤ log2 k + 1`) |
| Theorem 6.2, p.47: `O(m log k)` edge traversals | `capture_costBound`: at most `14 m (log2 k + 1)` | PROVED for the algorithm with one repair |
| the row with the time `O(m (log2 k + 1))`, on every instance with `gcd(n, k) = 1` | `Das2007Map_team_1_succ` | PROVED |
| the row with the time `O(m log2 k)`, on the instances with `k ≥ 2` | `Das2007Map_team_1_two` | PROVED |
| the row with the time `O(m log2 k)`, on every instance with `gcd(n, k) = 1` | `Das2007Map_team_1_printed_false` | FALSE, its negation is PROVED: for `k = 1` the bound is constant, but one agent needs `n - 2` moves on a star (`Capture.one_agent_moves`) |
| Theorem 6.2, p.47: `O(log n)` memory at each node | | NOT FORMALISED (the model does not measure memory, and the full map is written on the boards here) |

Non-vacuity: `twoOnStar` (two agents on the star with three nodes) is admitted
(`twoOnStar_admitted`), solved by `capture` (`capture_solves_twoOnStar`) and not solved by
`stopAlgo` (`stopAlgo_fails_twoOnStar`).

## One repair

The algorithm is Explore-and-Capture **with one repair of ours**.  The paper does not say what an agent
does that starts phase `i + 1` when its homebase already carries a mark of phase `i + 1` or higher of
another agent (in phase 1 all homebases are marked beforehand).  If it goes on with its homebase as
territory, two territories of a phase can overlap, against Observation 6.1, and the algorithm can
deadlock although `gcd(n, k) = 1`.  This rests on an argument by hand (a path of 9 nodes with 4 agents)
and on simulations (195 deadlocks in 40000 runs with `n ≤ 7`); it is NOT proved in Lean.  Here such
an agent becomes passive (`Capture.St.start`).

## Other differences from the printed text

* Marks, Tokens, ADD-ME and DEFEATED carry their phase, and symbols are not deleted when a higher phase
  marks the node (the paper says only that marks are overwritten): otherwise an agent that waits for
  DEFEATED could miss it.
* The winner looks for ADD-ME when it comes back through an edge, not at every visit of the node; its
  Win-Count is kept only as zero or positive.
* If a node has a Token of the phase and a higher mark, the Token is read first (the paper allows
  either).
* COMPLETE-MAP is that of MERGE-TREE (hub task 6809); the leader writes the map and the labels on the
  boards, where the passive agents find them at their homebases.
* An agent may write on a board and leave through a port in one atomic action, as the model allows.
* If `gcd(n, k) > 1` every agent stops at once with the empty map, which represents no graph.

The memory slots of the rows are `finite` and constant in the model: the rows say nothing about memory.
-/

namespace MobilityMatters.Survey.MapConstruction

open MobilityMatters.Formalization

/-! ## One agent on a star: the bound `m log2 k` fails for `k = 1` -/

namespace Capture

/-- The ports of `G` with one more edge between `u` and `v`. -/
def addPort {n : ℕ} (G : MapGraph n) (u v x : Fin n) (p : ℕ) : Option (Fin n × ℕ) :=
  if x = u ∧ p = G.deg u then some (v, G.deg v)
  else if x = v ∧ p = G.deg v then some (u, G.deg u) else G.port x p

theorem port_lt {n : ℕ} (G : MapGraph n) {x : Fin n} {p : ℕ} {e : Fin n × ℕ}
    (h : G.port x p = some e) : p < G.deg x := (G.exists_port x p).1 (by rw [h]; rfl)

theorem addPort_some {n : ℕ} {G : MapGraph n} {u v x y : Fin n} {p q : ℕ}
    (h : addPort G u v x p = some (y, q)) :
    (x = u ∧ p = G.deg u ∧ y = v ∧ q = G.deg v) ∨ (x = v ∧ p = G.deg v ∧ y = u ∧ q = G.deg u) ∨
      G.port x p = some (y, q) := by
  unfold addPort at h
  split_ifs at h with h1 h2
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact Or.inl ⟨h1.1, h1.2, h.1.symm, h.2.symm⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inr (Or.inl ⟨h2.1, h2.2, h.1.symm, h.2.symm⟩)
  · exact Or.inr (Or.inr h)

theorem addPort_old {n : ℕ} {G : MapGraph n} {u v x : Fin n} {p : ℕ} (h : p < G.deg x) :
    addPort G u v x p = G.port x p := by
  unfold addPort
  rw [ite_eq_right, ite_eq_right]
  · rintro ⟨rfl, rfl⟩; exact lt_irrefl _ h
  · rintro ⟨rfl, rfl⟩; exact lt_irrefl _ h

/-- `G` with one more edge between two nodes that are not neighbours. -/
def addEdge {n : ℕ} (G : MapGraph n) (u v : Fin n) (huv : u ≠ v)
    (hn : ∀ p q, G.port u p ≠ some (v, q)) : MapGraph n where
  deg x := if x = u ∨ x = v then G.deg x + 1 else G.deg x
  port := addPort G u v
  exists_port x p := by
    have := G.exists_port x p
    unfold addPort
    by_cases h1 : x = u
    · subst h1
      by_cases h2 : p = G.deg x
      · simp [h2]
      · simp only [h2, and_false, ite_false, huv, false_and, true_or, ite_true, this]; omega
    · by_cases h2 : x = v
      · subst h2
        by_cases h3 : p = G.deg x
        · simp [h3, h1]
        · simp only [h3, and_false, ite_false, h1, false_and, or_true, ite_true, this]; omega
      · simp only [h1, h2, false_and, ite_false, or_self, this]
  inv x p y q h := by
    rcases addPort_some h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | h
    · unfold addPort; rw [ite_eq_right (fun h => huv h.1.symm), ite_eq_left ⟨rfl, rfl⟩]
    · unfold addPort; rw [ite_eq_left ⟨rfl, rfl⟩]
    · have h' := G.inv _ _ _ _ h
      rw [addPort_old (port_lt G h')]; exact h'
  noLoop x p y q h := by
    rcases addPort_some h with ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩ | h
    · exact huv.symm
    · exact huv
    · exact G.noLoop _ _ _ _ h
  simple x p p' y q q' h h' := by
    have hn' : ∀ p q, G.port v p ≠ some (u, q) := fun p q h => hn _ _ (G.inv _ _ _ _ h)
    rcases addPort_some h with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ | h1 <;>
      rcases addPort_some h' with ⟨e1, e2, e3, -⟩ | ⟨e1, e2, e3, -⟩ | h2
    · exact e2.symm
    · exact absurd e1 huv
    · exact absurd h2 (hn _ _)
    · exact absurd e1.symm huv
    · exact e2.symm
    · exact absurd h2 (hn' _ _)
    · subst e1 e3; exact absurd h1 (hn _ _)
    · subst e1 e3; exact absurd h1 (hn' _ _)
    · exact G.simple _ _ _ _ _ _ h1 h2
  connected a b := by
    have h := G.connected a b
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨p, q, h⟩ := h
      exact ih.tail ⟨p, q, by rw [addPort_old (port_lt G h)]; exact h⟩

/-- One agent, one schedule. -/
def one : ℕ → Fin 1 := fun _ => 0

theorem one_fair : Fair one := fun _ t => ⟨t, le_rfl, Subsingleton.elim _ _⟩

variable {n : ℕ}

/-- The nodes the agent has been at. -/
def seen (G : MapGraph n) (home : Fin 1 → Fin n) (P : Protocol) (T : ℕ) : Finset (Fin n) :=
  (Finset.range (T + 1)).image fun t => (run G home P one t).pos 0

theorem moves_succ (G : MapGraph n) (home : Fin 1 → Fin n) (P : Protocol) (T : ℕ) :
    movesBefore G home P one (T + 1) = movesBefore G home P one T +
      if ((run G home P one T).status 0).isHere = true ∧
        ((run G home P one (T + 1)).status 0).isTransit = true then 1 else 0 := by
  unfold movesBefore
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : ((run G home P one T).status (one T)).isHere = true ∧
      ((run G home P one (T + 1)).status (one T)).isTransit = true
  · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp)]
    exact (congrArg (fun x : ℕ => movesBefore G home P one T + x) (ite_eq_left h)).symm
  · rw [ite_eq_right h]
    split_ifs with h'
    · exact absurd h' h
    · rfl

/-- An agent sees at most one new node for a move. -/
theorem seen_card (G : MapGraph n) (home : Fin 1 → Fin n) (P : Protocol) (T : ℕ) :
    (seen G home P T).card + (if ((run G home P one T).status 0).isTransit = true then 1 else 0)
      ≤ movesBefore G home P one T + 1 := by
  induction T with
  | zero => simp [seen, run, init, Status.isTransit, movesBefore]
  | succ T ih =>
    have hs : seen G home P (T + 1) =
        insert ((run G home P one (T + 1)).pos 0) (seen G home P T) := by
      unfold seen; rw [Finset.range_add_one (n := T + 1), Finset.image_insert]
    have hmem : (run G home P one T).pos 0 ∈ seen G home P T :=
      Finset.mem_image.2 ⟨T, Finset.self_mem_range_succ T, rfl⟩
    have hc := Finset.card_insert_le ((run G home P one (T + 1)).pos 0) (seen G home P T)
    rw [moves_succ, hs]
    have hr : run G home P one (T + 1) = step G P (run G home P one T) 0 := rfl
    cases hst : (run G home P one T).status 0 with
    | here =>
      have hp : (run G home P one (T + 1)).pos 0 = (run G home P one T).pos 0 := by
        rw [hr]; simp [step, hst, actStep]
      have a1 : Status.isTransit .here = false := rfl
      have a2 : Status.isHere .here = true := rfl
      rw [hp, Finset.insert_eq_of_mem hmem]
      rw [hst] at ih
      simp only [a1, a2, true_and, Bool.false_eq_true, ite_false] at ih ⊢
      omega
    | transit p =>
      have hp : ((run G home P one (T + 1)).status 0).isTransit = false := by
        rw [hr]; simp only [step, hst, arriveStep]; split <;> simp [Status.isTransit]
      have a1 : Status.isTransit (.transit p) = true := rfl
      rw [hst] at ih
      simp only [hp, a1, Bool.false_eq_true, and_false, ite_false, ite_true] at ih ⊢
      omega
    | done m =>
      have hp : run G home P one (T + 1) = run G home P one T := by rw [hr]; simp [step, hst]
      have a1 : Status.isTransit (.done m) = false := rfl
      rw [hst] at ih
      rw [hp, Finset.insert_eq_of_mem hmem, hst]
      simp only [a1, Bool.false_eq_true, and_false, ite_false] at ih ⊢
      omega

theorem run_done {G : MapGraph n} {home : Fin 1 → Fin n} {P : Protocol} {T : ℕ} {m : LabelledMap}
    (h : (run G home P one T).status 0 = .done m) :
    ∀ s, T ≤ s → (run G home P one s).status 0 = .done m := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact h
  | succ s _ ih =>
    show (step G P (run G home P one s) 0).status 0 = _
    simp [step, ih]

/-- While the agent has not been at `u` or `v`, it cannot notice the edge between them. -/
theorem run_addEdge {G : MapGraph n} {home : Fin 1 → Fin n} {P : Protocol} {u v : Fin n}
    (huv : u ≠ v) (hn : ∀ p q, G.port u p ≠ some (v, q)) (T : ℕ)
    (hu : u ∉ seen G home P T) (hv : v ∉ seen G home P T) :
    ∀ t ≤ T, run (addEdge G u v huv hn) home P one t = run G home P one t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have hx : (run G home P one t).pos 0 ∈ seen G home P T :=
      Finset.mem_image.2 ⟨t, Finset.mem_range.2 (by omega), rfl⟩
    have h1 : (run G home P one t).pos 0 ≠ u := fun h => hu (h ▸ hx)
    have h2 : (run G home P one t).pos 0 ≠ v := fun h => hv (h ▸ hx)
    show step _ P (run _ home P one t) 0 = step G P (run G home P one t) 0
    rw [ih (by omega)]
    have hd : (addEdge G u v huv hn).deg ((run G home P one t).pos 0) =
        G.deg ((run G home P one t).pos 0) := by simp [addEdge, h1, h2]
    have hp : ∀ p, (addEdge G u v huv hn).port ((run G home P one t).pos 0) p =
        G.port ((run G home P one t).pos 0) p := by intro p; simp [addEdge, addPort, h1, h2]
    unfold step
    split
    · simp only [actStep, viewOf, hd]
      congr 2
      cases (P.act ((run G home P one t).state 0) _).2.2 <;> simp [afterAct, hd]
    · simp only [arriveStep, hp]
    · rfl

theorem rep_sum {G : MapGraph n} {f : Fin n → ℕ} {h : Fin n} {m : LabelledMap}
    (hf : Function.Injective f) (hr : Represents G f h m) :
    ∑ l ∈ m.nodes, m.deg l = ∑ v, G.deg v := by
  rw [hr.1, Finset.sum_image (fun a _ b _ e => hf e)]
  exact Finset.sum_congr rfl fun v _ => hr.2.1 v

theorem addEdge_sum {G : MapGraph n} {u v : Fin n} (huv : u ≠ v)
    (hn : ∀ p q, G.port u p ≠ some (v, q)) :
    ∑ x, G.deg x < ∑ x, (addEdge G u v huv hn).deg x := by
  refine Finset.sum_lt_sum (fun x _ => ?_) ⟨u, Finset.mem_univ _, ?_⟩
  · simp only [addEdge]; split_ifs <;> omega
  · simp [addEdge]

/-- **One agent needs `n - 2` moves on the star**: an algorithm, whatever it knows, that is right on
every instance with one agent and `n` nodes. -/
theorem one_agent_moves {kn : Knowledge} (alg : Algo kn) (n : ℕ) (hn0 : 0 < n)
    (hs : ∀ w : Inst, w.n = n → w.k = 1 → SolvesAt alg w) (c : ℕ)
    (hc : CostBound alg ⟨n, star n, 1, Nat.one_pos, fun _ => ⟨0, hn0⟩,
      fun a b _ => Subsingleton.elim a b⟩ c) : n ≤ c + 2 := by
  by_contra hlt
  obtain ⟨T, ⟨maps, hd, f, hf, hr⟩, hm⟩ := hc one one_fair
  let home : Fin 1 → Fin n := fun _ => ⟨0, hn0⟩
  let P : Protocol := alg.1 n 1
  change movesBefore (star n) home P one T ≤ c at hm
  change ∀ i, (run (star n) home P one T).status i = .done (maps i) at hd
  have hcard := seen_card (star n) home P T
  have h2 : 1 < (Finset.univ \ seen (star n) home P T).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 h2
  have hu := (Finset.mem_sdiff.1 hu).2
  have hv := (Finset.mem_sdiff.1 hv).2
  have h0 : (⟨0, hn0⟩ : Fin n) ∈ seen (star n) home P T :=
    Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩
  have hu0 : u.val ≠ 0 := fun h => hu ((Fin.ext h : u = ⟨0, hn0⟩) ▸ h0)
  have hv0 : v.val ≠ 0 := fun h => hv ((Fin.ext h : v = ⟨0, hn0⟩) ▸ h0)
  have hna : ∀ p q, (star n).port u p ≠ some (v, q) := by
    intro p q h
    rcases starPort_some h with ⟨h, -⟩ | ⟨-, -, h, -⟩
    · exact hu0 h
    · exact hv0 h
  obtain ⟨T', maps', hd', f', hf', hr'⟩ := hs ⟨n, addEdge (star n) u v huv hna, 1, Nat.one_pos,
    home, fun a b _ => Subsingleton.elim a b⟩ rfl rfl one one_fair
  change ∀ i, (run (addEdge (star n) u v huv hna) home P one T').status i = .done (maps' i) at hd'
  have e1 : (run (addEdge (star n) u v huv hna) home P one T).status 0 = .done (maps 0) := by
    rw [run_addEdge huv hna T hu hv T le_rfl]; exact hd 0
  have e2 := run_done e1 (max T T') (le_max_left _ _)
  have e3 := run_done (hd' 0) (max T T') (le_max_right _ _)
  rw [e2] at e3
  have e4 : maps 0 = maps' 0 := by injection e3
  have s1 := rep_sum hf (hr 0)
  have s2 := rep_sum hf' (hr' 0)
  rw [← e4, s1] at s2
  exact absurd s2 (addEdge_sum huv hna).ne

end Capture

/-- **The row with the time `O(m log2 k)` is false at the model**: for `k = 1` the bound
`C m log2 k + C` is constant, but one agent needs `n - 2` moves on a star. -/
theorem Das2007Map_team_1_printed_false :
    ¬ ClaimT (model_team_coprime .both) .finite .finite .finite
      (.bigO fun w => (model_team_coprime .both).edges w *
        Nat.log2 ((model_team_coprime .both).team w)) := by
  rintro ⟨alg, C0, -, -, -, ⟨⟨C, hC⟩, hb⟩, hs⟩
  have adm : ∀ w : Inst, w.k = 1 → Nat.gcd w.n w.k = 1 := fun w h => by rw [h]; exact Nat.gcd_one_right _
  let w0 : Inst := ⟨C + 3, star (C + 3), 1, Nat.one_pos, fun _ => ⟨0, by omega⟩,
    fun a b _ => Subsingleton.elim a b⟩
  have a0 := adm w0 rfl
  have ht : cost alg w0 ≤ C := by
    have := hC w0 ⟨⟨trivial, a0⟩, trivial⟩
    change cost alg w0 ≤ C * (edges w0 * Nat.log2 1) + C at this
    rw [show Nat.log2 1 = 0 from by decide, Nat.mul_zero, Nat.mul_zero, Nat.zero_add] at this
    exact this
  have hcb : CostBound alg w0 (cost alg w0) := by
    classical
    have hex : ∃ m, CostBound alg w0 m := hb w0 ⟨⟨trivial, a0⟩, trivial⟩
    unfold cost
    rw [dite_eq_left hex]
    exact Nat.find_spec hex
  have := Capture.one_agent_moves alg (C + 3) (by omega)
    (fun w _ hk => (hs w ⟨⟨trivial, adm w hk⟩, trivial⟩).1) _ hcb
  omega

/-! ## The algorithm -/

namespace Capture

/-- The protocol that declares failure: it stops at once with the empty map. -/
def failProto : Protocol := ⟨0, fun s v => (s, v.board, .stop MergeTree.noMap)⟩

/-- A protocol that always stops with the map `m` gives nothing else, and makes no move. -/
theorem stops_run {n k : ℕ} (G : MapGraph n) (home : Fin k → Fin n) {P : Protocol}
    {m : LabelledMap} (hP : ∀ s v, (P.act s v).2.2 = .stop m) (σ : ℕ → Fin k) (T : ℕ) :
    (∀ i, (run G home P σ T).status i = .here ∨ (run G home P σ T).status i = .done m) ∧
      movesBefore G home P σ T = 0 := by
  have h1 : ∀ T i, (run G home P σ T).status i = .here ∨
      (run G home P σ T).status i = .done m := by
    intro T
    induction T with
    | zero => exact fun i => Or.inl rfl
    | succ T ih =>
      intro i
      by_cases hi : i = σ T
      · subst hi
        rcases ih (σ T) with h | h
        · right; simp [run, step, h, actStep, hP, afterAct]
        · right; simp [run, step, h]
      · rw [run, MergeTree.status_step_ne G P _ hi]; exact ih i
  refine ⟨h1 T, ?_⟩
  unfold movesBefore
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro t - ⟨-, h2⟩
  rcases h1 (t + 1) (σ t) with h | h <;> rw [h] at h2 <;> simp [Status.isTransit] at h2

/-- All agents stop. -/
theorem stops_done {n k : ℕ} (G : MapGraph n) (home : Fin k → Fin n) {P : Protocol}
    {m : LabelledMap} (hP : ∀ s v, (P.act s v).2.2 = .stop m) {σ : ℕ → Fin k} (hσ : Fair σ) :
    ∃ T, ∀ i, (run G home P σ T).status i = .done m := by
  have stay : ∀ i t, (run G home P σ t).status i = .done m → ∀ t', t ≤ t' →
      (run G home P σ t').status i = .done m := by
    intro i t ht t' h'
    induction t', h' using Nat.le_induction with
    | base => exact ht
    | succ s hs ih =>
      by_cases hi : i = σ s
      · subst hi; simp [run, step, ih]
      · rw [run, MergeTree.status_step_ne G _ _ hi, ih]
  have one : ∀ i, ∃ T, (run G home P σ T).status i = .done m := by
    intro i
    obtain ⟨t, -, ht⟩ := hσ i 0
    refine ⟨t + 1, ?_⟩
    rcases (stops_run G home hP σ t).1 i with h | h
    · rw [run, ht]; simp [step, h, actStep, hP, afterAct]
    · exact stay i t h _ (by omega)
  choose T hT using one
  exact ⟨Finset.univ.sup T, fun i => stay i _ (hT i) _ (Finset.le_sup (Finset.mem_univ i))⟩

/-- The number of ports is twice the number of edges. -/
theorem ports_eq (w : Inst) : Fintype.card (MergeTree.Darts w.G) = 2 * edges w := by
  classical
  have h : (∑ _d : MergeTree.Darts w.G, (1 : ZMod 2)) = 0 := by
    refine Finset.sum_involution (fun d _ => ⟨(MergeTree.opp w.G (d.1, d.2)).1,
      ⟨(MergeTree.opp w.G (d.1, d.2)).2, MergeTree.opp_valid w.G (d := (d.1, d.2.val)) d.2.isLt⟩⟩)
      (fun _ _ => by decide) (fun d _ _ h => ?_) (fun _ _ => Finset.mem_univ _) (fun d _ => ?_)
    · exact MergeTree.opp_ne w.G (d := (d.1, d.2.val)) d.2.isLt (congrArg Sigma.fst h)
    · have h2 := MergeTree.opp_opp w.G (d := (d.1, d.2.val)) d.2.isLt
      have key : ∀ (a : Fin w.n × ℕ) (ha : a.2 < w.G.deg a.1) (b : MergeTree.Darts w.G),
          a = (b.1, b.2.val) → (⟨a.1, ⟨a.2, ha⟩⟩ : MergeTree.Darts w.G) = b := by
        rintro _ ha ⟨x, y⟩ rfl; rfl
      exact key _ _ d h2
  rw [Finset.sum_const, Finset.card_univ, nsmul_one] at h
  have h3 := (ZMod.natCast_eq_zero_iff_even).1 h
  rw [MergeTree.card_darts] at h3 ⊢
  unfold edges
  exact (Nat.two_mul_div_two_of_even h3).symm

end Capture

/-- **Algorithm Explore-and-Capture** ([Das2007Map] pp.45-46), with the repair of the module
docstring, for agents that know `n` and `k`: if `gcd(n, k) > 1` it declares failure. -/
noncomputable def capture : Algo .both :=
  ⟨fun n k => if Nat.gcd n k = 1 then Capture.proto n else Capture.failProto, trivial⟩

/-- **[Das2007Map] Theorems 6.1 and 6.2**: if `gcd(n, k) = 1`, every fair execution of
Explore-and-Capture ends with the same labelled map of the graph at every agent, after at most
`14 m (log2 k + 1)` moves. -/
theorem capture_costBound (w : Inst) (hw : Nat.gcd w.n w.k = 1) :
    CostBound capture w (14 * (edges w * (Nat.log2 w.k + 1))) := by
  intro σ hσ
  have hP : protoOf capture w = Capture.proto w.n := ite_eq_left hw
  rw [hP]
  obtain ⟨T, h1, h2⟩ := Capture.capture_runs (G := w.G) w.home_inj w.hk hw hσ
  refine ⟨T, h1, h2.trans (le_of_eq ?_)⟩
  rw [Capture.ports_eq]
  ring

/-- **If `gcd(n, k) > 1` every agent declares failure**: it terminates with the empty map, and
nobody moves. -/
theorem capture_failure (w : Inst) (hw : Nat.gcd w.n w.k ≠ 1) (σ : ℕ → Fin w.k) (hσ : Fair σ) :
    ∃ T, (∀ i, (run w.G w.home (protoOf capture w) σ T).status i = .done MergeTree.noMap) ∧
      movesBefore w.G w.home (protoOf capture w) σ T = 0 := by
  have hP : protoOf capture w = Capture.failProto := ite_eq_right hw
  rw [hP]
  obtain ⟨T, hT⟩ := Capture.stops_done w.G w.home (P := Capture.failProto) (fun _ _ => rfl) hσ
  exact ⟨T, hT, (Capture.stops_run w.G w.home (P := Capture.failProto) (fun _ _ => rfl) σ T).2⟩

/-- A protocol that always stops with a map of the wrong number of nodes solves nothing. -/
theorem Capture.stops_fails (w : Inst) {P : Protocol} {m : LabelledMap}
    (hP : ∀ s v, (P.act s v).2.2 = .stop m) (hm : m.nodes.card ≠ w.n) : ¬ SolvesP w.G w.home P := by
  intro h
  have hσ : Fair (fun t => (⟨t % w.k, Nat.mod_lt _ w.hk⟩ : Fin w.k)) := by
    intro i t
    refine ⟨i.val + w.k * t, ?_, Fin.ext ?_⟩
    · have := Nat.le_mul_of_pos_left t w.hk; omega
    · simp [Nat.mod_eq_of_lt i.isLt]
  obtain ⟨T, maps, hd, f, hf, hr⟩ := h _ hσ
  let i : Fin w.k := ⟨0, w.hk⟩
  have h1 : maps i = m := by
    rcases (Capture.stops_run w.G w.home hP _ T).1 i with h2 | h2 <;> rw [hd i] at h2
    · cases h2
    · injection h2
  have h2 := congrArg Finset.card (hr i).1
  rw [h1, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin] at h2
  exact hm h2

/-- **[Das2007Map] Theorem 6.1**: Explore-and-Capture solves LMC if and only if `gcd(n, k) = 1`. -/
theorem capture_solves_iff (w : Inst) : SolvesAt capture w ↔ Nat.gcd w.n w.k = 1 := by
  constructor
  · intro h
    by_contra hw
    have hP : protoOf capture w = Capture.failProto := ite_eq_right hw
    unfold SolvesAt at h
    rw [hP] at h
    refine Capture.stops_fails w (P := Capture.failProto) (m := MergeTree.noMap) (fun _ _ => rfl)
      ?_ h
    have := (w.home ⟨0, w.hk⟩).isLt
    simp only [MergeTree.noMap, Finset.card_empty]
    omega
  · exact fun hw σ hσ => (capture_costBound w hw σ hσ).imp fun _ h => h.1

/-! ## The row -/

/-- **The row [Das2007Map] `_1` with the time `O(m (log2 k + 1))`**: Explore-and-Capture solves LMC
on every instance with `gcd(n, k) = 1` within that time. -/
theorem Das2007Map_team_1_succ :
    ClaimT (model_team_coprime .both) .finite .finite .finite
      (.bigO fun w => (model_team_coprime .both).edges w *
        (Nat.log2 ((model_team_coprime .both).team w) + 1)) := by
  refine ⟨capture, 0, ⟨single, ⟨trivial, rfl⟩, trivial⟩, trivial, trivial, ⟨⟨14, ?_⟩, ?_⟩, ?_⟩
  · intro w hw
    exact (cost_le capture w _ (capture_costBound w hw.1.2)).trans (Nat.le_add_right _ _)
  · intro w hw
    exact ⟨_, capture_costBound w hw.1.2⟩
  · intro w hw
    exact ⟨(capture_solves_iff w).2 hw.1.2, hw.1.2⟩

/-- **An admitted instance**: two agents on the star with three nodes. -/
def twoOnStar : Inst :=
  ⟨3, star 3, 2, Nat.two_pos, fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩

/-- **Row `obligation_Das2007Map_team_1`** (restated 29 Dec 2026 with the bound `m (log₂ k + 1)`). -/
theorem Das2007Map_team_1_at_model :
    Claims.map_construction.obligation_Das2007Map_team_1 (model_team_coprime .both)
      (model_team_coprime_assumptions .both) :=
  Das2007Map_team_1_succ

/-- **The row [Das2007Map] `_1` with the time `O(m log2 k)`, as printed in Theorem 6.2, on the
instances with at least two agents.** -/
theorem Das2007Map_team_1_two :
    ClaimTOn (model_team_coprime .both) (fun w => 2 ≤ (model_team_coprime .both).team w)
      .finite .finite .finite
      (.bigO fun w => (model_team_coprime .both).edges w *
        Nat.log2 ((model_team_coprime .both).team w)) := by
  refine ⟨capture, 0, ⟨twoOnStar, ⟨⟨trivial, rfl⟩, trivial⟩, le_rfl⟩, trivial, trivial,
    ⟨⟨28, ?_⟩, ?_⟩, ?_⟩
  · intro w hw
    have h1 := cost_le capture w _ (capture_costBound w hw.1.1.2)
    have h2 : 1 ≤ Nat.log2 (Inst.k w) := by
      have h3 : 2 ≤ Inst.k w := hw.2
      exact (Nat.le_log2 (by omega)).2 (by simpa using h3)
    have h4 : edges w * (Nat.log2 (Inst.k w) + 1) ≤ 2 * (edges w * Nat.log2 (Inst.k w)) := by
      nlinarith [Nat.zero_le (edges w)]
    change cost capture w ≤ 28 * (edges w * Nat.log2 (Inst.k w)) + 28
    omega
  · intro w hw
    exact ⟨_, capture_costBound w hw.1.1.2⟩
  · intro w hw
    exact ⟨(capture_solves_iff w).2 hw.1.1.2, hw.1.1.2⟩

/-! ## Non-vacuity -/

theorem twoOnStar_admitted (alg : Algo .both) : (model_team_coprime .both).admits alg twoOnStar :=
  ⟨trivial, rfl⟩

/-- **A solver**: Explore-and-Capture solves `twoOnStar`. -/
theorem capture_solves_twoOnStar : SolvesAt capture twoOnStar := (capture_solves_iff _).2 rfl

/-- **A failing algorithm**: stopping at once with the map of one node does not solve
`twoOnStar`. -/
theorem stopAlgo_fails_twoOnStar (kn : Knowledge) : ¬ SolvesAt (stopAlgo kn) twoOnStar :=
  Capture.stops_fails twoOnStar (P := stopProto) (m := oneMap) (fun _ _ => rfl)
    (by simp [oneMap, twoOnStar])

end MobilityMatters.Survey.MapConstruction
