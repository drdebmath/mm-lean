module

public import MobilityMatters.Survey.ExplorationRecolourable.OnceBase
public import MobilityMatters.Formalization.Claims.ExplorationRecolourable.OnceKnownN
public import MobilityMatters.Formalization.Previews.ExplorationRecolourable

@[expose] public section

/-!
# Once-colourable nodes, `n` known: `n - 1` colours are enough, `n - 2` are needed (hub task #6813)

HAND-WRITTEN.  The variant `once-known-n` of the family `exploration-recolourable`: as the variant `once`
(one agent without memory, it sees the colours of its node and of the neighbours, no port numbers, and may
colour a node only while it is uncoloured; it has to visit every node, return to its start and stop), but
the agent is told the number `n` of nodes.  The source is [Bockenhauer2023Inports] (arXiv version).

## The model `model_once_known_n`

As `model_once` (`Once.lean`), except that the rule may depend on `n`.
* `World = GraphWorld`: every finite connected simple graph with a start node.
* `Algo = SizedAgent`: one rule `rule n : UniformAgent` for every size `n`, and the least size `least` for
  which the algorithm is written.  On `w` it runs `rule w.n`.  The colours are the natural numbers, `0` is
  the uncoloured state `c₀`.
* `admits a w`: `least ≤ n`.  Theorem 5 is for `n ≥ 5` only.  A search over all rules (a program, not a
  proof) found none for `n = 3`, `4` that keeps the bound of Theorem 5.
* `Solves` (= `goal`): `ViewAgent.ExploresReturn` (p. 6): against every adversary no run is infinite, and
  every run that has ended has visited every node and has stopped at the start.
* `coloursAt a w`: the largest number of colours on the nodes of `w` in a run, over all runs, **`c₀` always
  counted** (`Once.used`, a true maximum, at most `n + 1`).  The paper does not count `c₀` (p. 6): its
  `n - 2` and `n - 3` are `n - 1` and `n - 2` here.
* `colours a`: the supremum of `coloursAt a` over all instances.  It is the junk value `0` for every
  algorithm that is correct from some size on (`OnceKnownN.colours_eq_zero`), so the rows read `coloursAt`.
* `time`: the moves of the longest run; `bits = 0`: a `ViewAgent` has no state (p. 5, "no persistent
  memory"); `team = agents = 1`; `size = n`, `edges = m`, `degree`, `diameter`: of the graph.

**Deviations**: a rule that asks for a colour no neighbour has is allowed, and its run fails (the paper
forbids such rules, p. 5).  The palette is `ℕ` and is not bounded in the type or in `admits`; as in
`Once.lean`, the colours used are counted by `coloursAt`.

## Rows and theorems

| Source | Lean name | Status |
|---|---|---|
| [Bockenhauer2023Inports] Thm 5, p. 17: for every `n ≥ 5` an algorithm explores all graphs with `n` nodes with at most `n - 1` colours (`c₀` included) | `Bockenhauer2023Inports_thm5_at_model`, `OnceKnownN.dfsN_correct` | PROVED for the repaired `DFS_n`; **the repair is ours** |
| [Bockenhauer2023Inports] pp. 17-20, `DFS_n` as printed | `OnceKnownN.printed_fails` | the algorithm FAILS on the path with 5 nodes: PROVED |
| [Bockenhauer2023Inports] Thm 6, p. 20: an algorithm that explores all graphs with `n` nodes uses at least `n - 2` colours (`c₀` included) on one of them | `Bockenhauer2023Inports_thm6_at_model`, `OnceKnownN.exists_used_ge` | PROVED for every `n ≥ 1`; **a missing step is ours** |
| generated row `obligation_Bockenhauer2023Inports_once_known_n_0` | `Bockenhauer2023Inports_once_known_n_0_at_model` | PROVED, with `least = 5`; the row leaves the time `finite` |
| generated row `obligation_optimal_memory_once_known_n` | `optimal_memory_once_known_n_at_model` | PROVED (same statement) |
| generated row `obligation_optimal_colours_once_known_n` (since 29 Dec 2026) | `optimal_colours_once_known_n_row_at_model` | PROVED (the statement of the preview) |
| preview row `Previews…obligation_optimal_colours_once_known_n` | `optimal_colours_once_known_n_at_model` | PROVED (Theorems 5 and 6) |
| generated row `obligation_lb_Bockenhauer2023Inports_once_known_n_0` (uniform since 29 Dec 2026, over `coloursAt`) | `lb_Bockenhauer2023Inports_once_known_n_0_at_model` | PROVED |
| its earlier shape (`colours < n - 2 → ¬ Solves`, per instance) | `lb_Bockenhauer2023Inports_once_known_n_0_false`, `lb_Bockenhauer2023Inports_once_known_n_0_at_false` | FALSE; the negation is PROVED (see below) |
| open question: `n - 2` or `n - 1` colours | none | NOT STATED (text only in the survey file) |
| time of `DFS_n` | none | NOT STATED (the paper does not analyse it) |
| an admitted instance, solved by `DFS_n` | `OnceKnownN.path5_solved` | PROVED |
| an algorithm that fails on an admitted instance | `OnceKnownN.path5_printed_fails` | PROVED |

**What the generated upper row says.**  With `least` free, the row by itself says only that some algorithm
is good from some size on.  Theorem 5, for every `n ≥ 5`, is the separate theorem
`Bockenhauer2023Inports_thm5_at_model`, and the row is proved from it at `least = 5`.

**The earlier shape of the lower-bound row** is per instance: it says that an agent with fewer than `n - 2` colours
fails on *every* graph with `n` nodes.  An agent with two colours that explores the star with four leaves
from its centre refutes it.  This refutes the shape of the row, not Theorem 6, which says that *some* graph
needs the colours.  The negation is written out here, not through the generated name.

## The proof of Theorem 5

*The error in the printed algorithm.*  Let `x`, `y`, `z` be the last three nodes, `K = n - 2` the colour of
`x`, and `z` adjacent to `y` only.  If `y` gets colour `1`, then `z` gets `1` and the agent goes back to `y`.
Subcase 3.2 (p. 20) then uses Rule 3 at `y`, but Rule 3 asks for a colour above `1`; so the agent stops at
`y` as if it were the start.  This happens on the path with `n` nodes started at an end (for `n = 5`:
`OnceKnownN.printed_fails`; for every `n ≥ 5` by hand).  *The repair*: a node of colour `1` that sees no `0`
and no `2`, but `K`, sends the agent to its largest colour.  The start always sees `2` when `K` is given.

*The proof.*  While no node has colour `K`, `DFS_n` does what DepthFirstSearch does, and `Once.DfsInv` holds
(`act_eq`, `safe_of_inv`).  When `K` is given, the path from the start has `n - 2` nodes, and only `y` and
`z` are left (`Frame`).  From there on the cases of the paper are followed; the smallest unproblematic
colour never misleads the agent on its way back (`fine_sp`, `down`).

## The proof of Theorem 6

Let `m = n - 3`.  All graphs are a clique with `m` nodes, each of which has one neighbour among three outer
nodes (`Host`).  So the agent cannot tell the nodes of the clique apart when it first visits them, and
`fresh k` is what it does at the `k`-th one.
1. It can be led through the whole clique, and each node gets a colour (`walk_all`).
2. No two of these colours are equal: `fresh_inj` for `n ≥ 6`, with the graph of p. 20 (`two`), and
   `fresh_five` for `n = 5`, with the cycle.
3. So there are `n - 3` colours and `c₀`.  `n = 4` is `four_ne`; for `n ≤ 3` there is nothing to prove.
   The paper starts the clique construction at `n = 6` and refers to Lemma 8 for `n ≤ 5`; the proofs for
   `n = 4` and `n = 5` here do not use Lemma 8.

*The gap in the printed proof.*  P. 20 uses Lemma 7 for all nodes of the clique, but Lemma 7 needs a second
unvisited node with the same neighbours, and the last node of the clique has none.  `ne_zero_last` closes
this, with the graph `twin`: the node `k` of the clique and an outer node see the same colours, each has a
leaf, and the adversary never lets the agent return to the outer one (`TwinTrap`).  **This step is ours**;
the same graph also replaces Lemmas 6 and 7 for the other nodes.
-/

namespace MobilityMatters.Survey.ExplorationRecolourable

open MobilityMatters.Formalization OnceTrees Once

namespace OnceKnownN

/-! ## Runs that end well -/

/-- **From `c` on every run is finite and ends well**: at the start node, with a stop, all other nodes
coloured; and no colour above `K` is ever on a node. -/
inductive Safe (a : ViewAgent ℕ) (w : GraphWorld) (K : ℕ) : ViewAgent.Conf ℕ w → Prop
  | mk (c : ViewAgent.Conf ℕ w) (hc : ∀ v, c.col v ≤ K)
      (hend : (¬ ∃ c', a.Step c c') → a.Stops c ∧ c.pos = w.start ∧ ∀ v, c.col v ≠ 0 ∨ v = c.pos)
      (hnext : ∀ c', a.Step c c' → Safe a w K c') : Safe a w K c

section Safe

variable {a : ViewAgent ℕ} {w : GraphWorld} {K : ℕ}

theorem Safe.no_infinite {c : ViewAgent.Conf ℕ w} (h : Safe a w K c) :
    ¬ ∃ ρ : ℕ → ViewAgent.Conf ℕ w, ρ 0 = c ∧ ∀ t, a.Step (ρ t) (ρ (t + 1)) := by
  induction h with
  | mk c _ _ _ ih =>
    rintro ⟨ρ, h0, hs⟩
    exact ih (ρ 1) (h0 ▸ hs 0) ⟨fun t => ρ (t + 1), rfl, fun t => hs (t + 1)⟩

theorem Safe.run (h : Safe a w K (a.start w)) {ρ : ℕ → ViewAgent.Conf ℕ w} {T : ℕ}
    (hρ : a.IsRun w ρ T) : ∀ t ≤ T, Safe a w K (ρ t) := by
  intro t
  induction t with
  | zero => intro _; rw [hρ.1]; exact h
  | succ t ih =>
    intro ht
    cases ih (by omega) with
    | mk _ _ _ hn => exact hn _ (hρ.2 t (by omega))

/-- the agent is correct on the instance -/
theorem Safe.explores (h0 : a.init = 0) (h : Safe a w K (a.start w)) : a.ExploresReturn w := by
  refine ⟨?_, fun ρ T hρ hend => ?_⟩
  · rintro ⟨ρ, hρ⟩
    exact h.no_infinite ⟨ρ, (hρ 0).1, fun t => (hρ (t + 1)).2 t (by omega)⟩
  · cases h.run hρ T le_rfl with
    | mk _ _ he _ =>
      obtain ⟨h1, h2, h3⟩ := he hend
      refine ⟨h1, h2, fun v => ?_⟩
      rcases h3 v with h | h
      · exact visited_of_coloured hρ v T le_rfl (h0 ▸ h)
      · exact ⟨T, le_rfl, h.symm⟩

/-- it uses at most `K + 1` colours, `0` included -/
theorem Safe.used_le (h : Safe a w K (a.start w)) : used a w ≤ K + 1 := by
  obtain ⟨ρ, T, hρ, hk⟩ := (used_isGreatest a w).1
  rw [hk]
  cases h.run hρ T le_rfl with
  | mk _ hc _ _ =>
    calc (palette (ρ T)).card ≤ (Finset.range (K + 1)).card := Finset.card_le_card fun x hx => by
          rw [Finset.mem_range]
          rcases Finset.mem_insert.1 hx with h' | h'
          · omega
          · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h'
            have := hc v
            omega
      _ = K + 1 := Finset.card_range _

theorem safe_stop {c : ViewAgent.Conf ℕ w} (hc : ∀ v, c.col v ≤ K) (h : (a.act c).2 = .stop)
    (hp : c.pos = w.start) (hv : ∀ v, c.col v ≠ 0) : Safe a w K c :=
  .mk c hc (fun _ => ⟨h, hp, fun v => Or.inl (hv v)⟩) fun c' hs =>
    ((ViewAgent.no_step_iff a c).2 (Or.inl h) ⟨c', hs⟩).elim

theorem safe_move {c : ViewAgent.Conf ℕ w} {m d : ℕ} (hc : ∀ v, c.col v ≤ K)
    (h : a.act c = (m, .move d)) (hd : d ∈ ViewAgent.nbrs c)
    (hn : ∀ u, w.G.Adj c.pos u → c.col u = d → Safe a w K ⟨u, Function.update c.col c.pos m⟩) :
    Safe a w K c := by
  refine .mk c hc (fun he => ?_) fun c' hs => ?_
  · obtain ⟨u, hu, hcu⟩ := ViewAgent.mem_nbrs.1 hd
    exact (he ⟨_, .move (by rw [h]) hu hcu⟩).elim
  · cases hs with
    | stay h' => rw [h] at h'; cases h'
    | @move e u h' hu hcu =>
      rw [h] at h' ⊢
      cases h'
      exact hn u hu hcu

theorem step_congr {b : ViewAgent ℕ} {c c' : ViewAgent.Conf ℕ w} (h : a.act c = b.act c)
    (hs : a.Step c c') : b.Step c c' := by
  cases hs with
  | stay h' => rw [h] at h' ⊢; exact .stay h'
  | move h1 h2 h3 => rw [h] at h1 ⊢; exact .move h1 h2 h3

/-- the number of neighbours of one colour -/
theorem count_nbrs {c : ViewAgent.Conf ℕ w} {k : ℕ} (S : Finset (Fin w.n))
    (h : ∀ u, u ∈ S ↔ w.G.Adj c.pos u ∧ c.col u = k) : (ViewAgent.nbrs c).count k = S.card := by
  classical
  unfold ViewAgent.nbrs
  rw [Multiset.count_map]
  have : S = (w.G.neighborFinset c.pos).filter (fun u => k = c.col u) := by
    ext u
    rw [h, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact and_congr_right fun _ => eq_comm
  rw [this]; rfl

end Safe

/-! ## Theorem 5: the algorithm `DFS_n` -/

theorem sp_exists (M : Multiset ℕ) : ∃ j, 1 ≤ j ∧ j + 1 ∉ M :=
  ⟨M.sup + 1, by omega, fun h => by have := Multiset.le_sup h; omega⟩

/-- **the smallest unproblematic colour** (p. 18): the least `j ≥ 1` such that no neighbour has the
colour `j + 1` -/
def sp (M : Multiset ℕ) : ℕ := Nat.find (sp_exists M)

theorem sp_pos (M : Multiset ℕ) : 1 ≤ sp M := (Nat.find_spec (sp_exists M)).1

theorem sp_not (M : Multiset ℕ) : sp M + 1 ∉ M := (Nat.find_spec (sp_exists M)).2

theorem sp_le {M : Multiset ℕ} {K : ℕ} (hK : 1 ≤ K) (h : ∀ m ∈ M, m ≤ K) : sp M ≤ K :=
  Nat.find_min' _ ⟨hK, fun h' => by have := h _ h'; omega⟩

theorem sp_mem {M : Multiset ℕ} {i : ℕ} (h1 : 1 ≤ i) (h2 : i < sp M) : i + 1 ∈ M := by
  by_contra h
  exact Nat.find_min (sp_exists M) h2 ⟨h1, h⟩

/-- the least colour in view -/
noncomputable def low (M : Multiset ℕ) : ℕ := sInf {m | m ∈ M}

theorem low_mem {M : Multiset ℕ} {m : ℕ} (h : m ∈ M) : low M ∈ M := Nat.sInf_mem (s := {m | m ∈ M}) ⟨m, h⟩

theorem sup_mem {M : Multiset ℕ} : M ≠ 0 → M.sup ∈ M := by
  induction M using Multiset.induction with
  | empty => intro h; exact (h rfl).elim
  | cons x M ih =>
    intro _
    rw [Multiset.sup_cons]
    by_cases hM : M = 0
    · subst hM; simp
    · rcases le_total x M.sup with h | h
      · rw [sup_eq_right.2 h]; exact Multiset.mem_cons_of_mem (ih hM)
      · rw [sup_eq_left.2 h]; exact Multiset.mem_cons_self _ _

/-- **The rule of `DFS_n`** ([Bockenhauer2023Inports] pp. 17-18), `K = n - 2`.  At an uncoloured node:
Rule 1 (one neighbour of colour `K`), Rule 2 (two of them), else DepthFirstSearch.  At a coloured node:
go to an uncoloured neighbour, else to the previous colour, else (Rule 3, for a colour above `1`) to the
largest one.  `fix = false` is the printed algorithm.  `fix = true` adds our repair: a node of colour `1`
that sees no `0`, no `2`, but `K`, is not the start, and the agent goes to the largest colour. -/
noncomputable def dfsNRule (fix : Bool) (K c : ℕ) (M : Multiset ℕ) : ℕ × ViewAct ℕ :=
  if c = 0 then
    if M.count K = 1 then (sp M, .move (if 0 ∈ M then 0 else K))
    else if M.count K = 2 then (sp M, .move (low M))
    else dfsRule 0 M
  else (c, if 0 ∈ M then .move 0
    else if 1 < c then .move (if c - 1 ∈ M then c - 1 else M.sup)
    else if fix = true ∧ 2 ∉ M ∧ K ∈ M then .move M.sup else .stop)

/-- **`DFS_n`**, `K = n - 2`; printed (`fix = false`) or repaired (`fix = true`) -/
noncomputable def dfsN (fix : Bool) (K : ℕ) : UniformAgent := ⟨⟨0, dfsNRule fix K⟩, rfl, by
  intro c M hc
  have hc : c ≠ 0 := hc
  simp only [dfsNRule, hc, ite_false], by
  intro c M
  have := dfs.2.2.2 0 M
  change (dfsRule 0 M).2 ≠ .stay at this
  simp only [dfsNRule]
  split_ifs <;> first | exact this | simp⟩

/-- The situation once the colour `K` was given: `s 1, …, s K` is the path from the start, and `y`,
`z` are the two other nodes. -/
structure Frame (w : GraphWorld) (K : ℕ) (s : ℕ → Fin w.n) (y z : Fin w.n) : Prop where
  /-- at least five nodes -/
  three : 3 ≤ K
  /-- the path begins at the start -/
  bot : s 1 = w.start
  /-- it is a path -/
  adj : ∀ i, 1 ≤ i → i < K → w.G.Adj (s i) (s (i + 1))
  /-- `y` is next to its last node -/
  xy : w.G.Adj (s K) y
  /-- there is no other node -/
  all : ∀ v, (∃ i, 1 ≤ i ∧ i ≤ K ∧ v = s i) ∨ v = y ∨ v = z
  /-- `y` is off the path -/
  ny : ∀ i, 1 ≤ i → i ≤ K → s i ≠ y
  /-- `z` is off the path -/
  nz : ∀ i, 1 ≤ i → i ≤ K → s i ≠ z
  /-- two nodes -/
  yz : y ≠ z

/-- the colour of `v` does not mislead the agent at a neighbour on the path -/
def Quiet (w : GraphWorld) (K : ℕ) (s : ℕ → Fin w.n) (g : Fin w.n → ℕ) (v : Fin w.n) : Prop :=
  ∀ j, 2 ≤ j → j ≤ K → w.G.Adj v (s j) → g v ≠ j - 1

/-- a node has a colour between `1` and `K` that misleads nobody -/
structure Fine (w : GraphWorld) (K : ℕ) (s : ℕ → Fin w.n) (g : Fin w.n → ℕ) (v : Fin w.n) :
    Prop where
  /-- coloured -/
  ne : g v ≠ 0
  /-- at most `K` -/
  le : g v ≤ K
  /-- not misleading -/
  quiet : Quiet w K s g v

section DFSn

variable {w : GraphWorld} {K : ℕ} {s : ℕ → Fin w.n} {y z : Fin w.n}

/-- the path has the colours `1, …, K` -/
def Cols (K : ℕ) (s : ℕ → Fin w.n) (g : Fin w.n → ℕ) : Prop := ∀ i, 1 ≤ i → i ≤ K → g (s i) = i

theorem actN (c : ViewAgent.Conf ℕ w) :
    (dfsN true K).1.act c = dfsNRule true K (c.col c.pos) (ViewAgent.nbrs c) := rfl

theorem Fine.congr {g g' : Fin w.n → ℕ} {v : Fin w.n} (h : Fine w K s g v) (e : g' v = g v) :
    Fine w K s g' v :=
  ⟨e ▸ h.ne, e ▸ h.le, fun j h1 h2 h3 => e ▸ h.quiet j h1 h2 h3⟩

theorem Frame.le (F : Frame w K s y z) {g : Fin w.n → ℕ} (hs : Cols K s g) (hy : g y ≤ K)
    (hz : g z ≤ K) : ∀ v, g v ≤ K := fun v => by
  rcases F.all v with ⟨i, h1, h2, rfl⟩ | rfl | rfl
  · rw [hs i h1 h2]; exact h2
  · exact hy
  · exact hz

/-- the smallest unproblematic colour is fine -/
theorem fine_sp {c : ViewAgent.Conf ℕ w} (hK : 3 ≤ K) (hs : Cols K s c.col) (hc : ∀ v, c.col v ≤ K)
    {g : Fin w.n → ℕ} (hg : g c.pos = sp (ViewAgent.nbrs c)) : Fine w K s g c.pos := by
  refine ⟨?_, ?_, fun j h1 h2 h3 h4 => ?_⟩
  · have := sp_pos (ViewAgent.nbrs c); omega
  · rw [hg]
    refine sp_le (by omega) fun m hm => ?_
    obtain ⟨u, -, rfl⟩ := ViewAgent.mem_nbrs.1 hm
    exact hc u
  · refine sp_not (ViewAgent.nbrs c) (ViewAgent.mem_nbrs.2 ⟨s j, h3, ?_⟩)
    rw [hs j (by omega) h2]; omega

/-- **Backtracking**: when all nodes are coloured and `y`, `z` mislead nobody, the agent goes down the
path to the start and stops. -/
theorem down (F : Frame w K s y z) : ∀ j, 1 ≤ j → j ≤ K → ∀ c : ViewAgent.Conf ℕ w, c.pos = s j →
    Cols K s c.col → Fine w K s c.col y → Fine w K s c.col z → Safe (dfsN true K).1 w K c := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ hj c hp hs hy hz
    have hK := F.three
    have hle := F.le hs hy.le hz.le
    have hne : ∀ v, c.col v ≠ 0 := fun v => by
      rcases F.all v with ⟨i, h1, h2, rfl⟩ | rfl | rfl
      · rw [hs i h1 h2]; omega
      · exact hy.ne
      · exact hz.ne
    have h0 : 0 ∉ ViewAgent.nbrs c := fun h => by
      obtain ⟨u, -, hu⟩ := ViewAgent.mem_nbrs.1 h; exact hne u hu
    have hcol : c.col c.pos = j + 1 := by rw [hp]; exact hs _ (by omega) hj
    by_cases hj0 : j = 0
    · subst hj0
      have h2 : 2 ∈ ViewAgent.nbrs c :=
        ViewAgent.mem_nbrs.2 ⟨s 2, by rw [hp]; exact F.adj 1 le_rfl (by omega), hs 2 (by omega) (by omega)⟩
      refine safe_stop hle ?_ (hp.trans F.bot) hne
      rw [actN, hcol]
      simp [dfsNRule, h0, h2]
    · have h2 : j ∈ ViewAgent.nbrs c :=
        ViewAgent.mem_nbrs.2 ⟨s j, by rw [hp]; exact (F.adj j (by omega) (by omega)).symm,
          hs j (by omega) (by omega)⟩
      refine safe_move (m := j + 1) (d := j) hle ?_ h2 fun u hu hcu => ?_
      · rw [actN, hcol]
        have : 1 < j + 1 := by omega
        simp [dfsNRule, h0, h2, this, hj0]
        try omega
      · have e : Function.update c.col c.pos (j + 1) = c.col := by
          rw [← hcol]; exact Function.update_eq_self _ _
        rw [e]
        rw [hp] at hu
        rcases F.all u with ⟨i, h1, h3, rfl⟩ | rfl | rfl
        · rw [hs i h1 h3] at hcu; subst hcu
          exact ih (by omega) (by omega) _ rfl hs hy hz
        · exact (hy.quiet (j + 1) (by omega) hj hu.symm (by omega)).elim
        · exact (hz.quiet (j + 1) (by omega) hj hu.symm (by omega)).elim

/-- `z` is the only uncoloured node, it is not next to `y`, and the agent arrives there. -/
theorem at_z_alone (F : Frame w K s y z) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ K)
    (hzj : w.G.Adj z (s j)) (hmax : ∀ i, j < i → i ≤ K → ¬ w.G.Adj z (s i))
    (hyz : ¬ w.G.Adj z y) {c : ViewAgent.Conf ℕ w} (hp : c.pos = z) (hs : Cols K s c.col)
    (hy : Fine w K s c.col y) (hz : c.col z = 0) : Safe (dfsN true K).1 w K c := by
  have hK := F.three
  have hle := F.le hs hy.le (by omega)
  have hnb : ∀ u, w.G.Adj c.pos u → ∃ i, 1 ≤ i ∧ i ≤ j ∧ u = s i := fun u hu => by
    rw [hp] at hu
    rcases F.all u with ⟨i, h1, h2, rfl⟩ | rfl | rfl
    · refine ⟨i, h1, ?_, rfl⟩
      by_contra h; exact hmax i (by omega) h2 hu
    · exact (hyz hu).elim
    · exact (w.G.loopless.irrefl _ hu).elim
  have hmem : ∀ m ∈ ViewAgent.nbrs c, 1 ≤ m ∧ m ≤ j := fun m hm => by
    obtain ⟨u, hu, rfl⟩ := ViewAgent.mem_nbrs.1 hm
    obtain ⟨i, h1, h2, rfl⟩ := hnb u hu
    rw [hs i h1 (by omega)]; exact ⟨h1, h2⟩
  have h0 : 0 ∉ ViewAgent.nbrs c := fun h => by have := hmem 0 h; omega
  have hjm : j ∈ ViewAgent.nbrs c := ViewAgent.mem_nbrs.2 ⟨s j, hp ▸ hzj, hs j hj1 hj⟩
  have hM0 : ViewAgent.nbrs c ≠ 0 := fun h => by rw [h] at hjm; exact Multiset.notMem_zero _ hjm
  -- the end: the agent goes to `s j`, and the new colour of `z` is fine
  have fin : ∀ m, Fine w K s (Function.update c.col c.pos m) z → ∀ u, w.G.Adj c.pos u →
      c.col u = j → Safe (dfsN true K).1 w K ⟨u, Function.update c.col c.pos m⟩ := by
    intro m hm u hu hcu
    obtain ⟨i, h1, h2, rfl⟩ := hnb u hu
    refine down F i h1 (by omega) _ rfl (fun i h1 h2 => ?_) (hy.congr ?_) hm
    · exact (Function.update_of_ne (hp ▸ F.nz i h1 h2) _ _).trans (hs i h1 h2)
    · exact Function.update_of_ne (hp ▸ F.yz) _ _
  by_cases hjK : j = K
  · subst hjK
    have hcount : (ViewAgent.nbrs c).count j = 1 := by
      refine (count_nbrs {s j} fun u => ?_).trans (Finset.card_singleton _)
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨hp ▸ hzj, hs j hj1 hj⟩
      · rintro ⟨hu, hcu⟩
        obtain ⟨i, h1, h2, rfl⟩ := hnb u hu
        rw [hs i h1 h2] at hcu; rw [hcu]
    refine safe_move (m := sp (ViewAgent.nbrs c)) (d := j) hle ?_ hjm (fin _ ?_)
    · rw [actN, hp, hz]; simp [dfsNRule, hcount, h0]
    · have := fine_sp (g := Function.update c.col c.pos (sp (ViewAgent.nbrs c))) hK hs hle
        (Function.update_self _ _ _)
      rw [hp] at this ⊢; exact this
  · have hcount : (ViewAgent.nbrs c).count K = 0 :=
      Multiset.count_eq_zero.2 fun h => by have := hmem K h; omega
    have hsup : (ViewAgent.nbrs c).sup = j :=
      le_antisymm (Multiset.sup_le.2 fun m hm => (hmem m hm).2) (Multiset.le_sup hjm)
    refine safe_move (m := j) (d := j) hle ?_ hjm (fin _ ?_)
    · rw [actN, hp, hz]; simp [dfsNRule, dfsRule, hcount, h0, hsup, hM0]
    · have e : Function.update c.col c.pos j z = j := by rw [hp]; exact Function.update_self _ _ _
      refine ⟨by omega, by omega, fun i h1 h2 h3 h4 => ?_⟩
      have : i ≤ j := by by_contra h; exact hmax i (by omega) h2 h3
      omega

/-- `z` is the only uncoloured node and not next to `y`: the agent goes down the path until it sees
`z`. -/
theorem down_z (F : Frame w K s y z) (hyz : ¬ w.G.Adj z y) : ∀ j, 1 ≤ j → j ≤ K →
    (∀ i, j < i → i ≤ K → ¬ w.G.Adj z (s i)) → ∀ c : ViewAgent.Conf ℕ w, c.pos = s j →
    Cols K s c.col → Fine w K s c.col y → c.col z = 0 → Safe (dfsN true K).1 w K c := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ hj hmax c hp hs hy hz
    have hK := F.three
    have hle := F.le hs hy.le (by omega)
    have hcol : c.col c.pos = j + 1 := by rw [hp]; exact hs _ (by omega) hj
    have e : Function.update c.col c.pos (j + 1) = c.col := by
      rw [← hcol]; exact Function.update_eq_self _ _
    have hzero : ∀ u, c.col u = 0 → u = z := fun u hu => by
      rcases F.all u with ⟨i, h1, h2, rfl⟩ | rfl | rfl
      · rw [hs i h1 h2] at hu; omega
      · exact (hy.ne hu).elim
      · rfl
    by_cases hzj : w.G.Adj z (s (j + 1))
    · have h0 : 0 ∈ ViewAgent.nbrs c := ViewAgent.mem_nbrs.2 ⟨z, hp ▸ hzj.symm, hz⟩
      refine safe_move (m := j + 1) (d := 0) hle ?_ h0 fun u hu hcu => ?_
      · rw [actN, hcol]; simp [dfsNRule, h0]
      · obtain rfl := hzero u hcu
        rw [e]
        exact at_z_alone F (by omega) hj hzj hmax hyz rfl hs hy hz
    · have h0 : 0 ∉ ViewAgent.nbrs c := fun h => by
        obtain ⟨u, hu, hcu⟩ := ViewAgent.mem_nbrs.1 h
        obtain rfl := hzero u hcu
        exact hzj (hp ▸ hu.symm)
      by_cases hj0 : j = 0
      · subst hj0
        exfalso
        have hreach := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (w.conn.preconnected z (s 1))
        rcases Relation.ReflTransGen.cases_head hreach with h | ⟨u, hu, -⟩
        · exact F.nz 1 le_rfl (by omega) h.symm
        · rcases F.all u with ⟨i, h1, h2, rfl⟩ | rfl | rfl
          · by_cases hi : i = 1
            · subst hi; exact hzj hu
            · exact hmax i (by omega) h2 hu
          · exact hyz hu
          · exact w.G.loopless.irrefl _ hu
      · have h2 : j ∈ ViewAgent.nbrs c :=
          ViewAgent.mem_nbrs.2 ⟨s j, by rw [hp]; exact (F.adj j (by omega) (by omega)).symm,
            hs j (by omega) (by omega)⟩
        refine safe_move (m := j + 1) (d := j) hle ?_ h2 fun u hu hcu => ?_
        · rw [actN, hcol]
          have : 1 < j + 1 := by omega
          simp [dfsNRule, h0, h2, this, hj0]
          try omega
        · rw [e]
          rw [hp] at hu
          rcases F.all u with ⟨i, h1, h3, rfl⟩ | rfl | rfl
          · rw [hs i h1 h3] at hcu; subst hcu
            refine ih (by omega) (by omega) (fun i' h4 h5 => ?_) _ rfl hs hy hz
            by_cases h6 : i' = i + 1
            · subst h6; exact hzj
            · exact hmax i' (by omega) h5
          · exact (hy.quiet (j + 1) (by omega) hj hu.symm (by omega)).elim
          · exact (hzj hu.symm).elim

/-- All nodes are coloured, and the agent is back at `y`.  Rule 3 and the repair are used here. -/
theorem at_y_back (F : Frame w K s y z) {c : ViewAgent.Conf ℕ w} (hp : c.pos = y)
    (hs : Cols K s c.col) (hy : Fine w K s c.col y) (hz : Fine w K s c.col z)
    (h : (c.col y = K ∧ w.G.Adj y (s (K - 1)) ∧ c.col z ≠ K - 1) ∨
      (c.col z = c.col y ∧ c.col y < K)) : Safe (dfsN true K).1 w K c := by
  have hK := F.three
  have hle := F.le hs hy.le hz.le
  have hy0 := hy.ne
  have h0 : 0 ∉ ViewAgent.nbrs c := fun h => by
    obtain ⟨u, -, hu⟩ := ViewAgent.mem_nbrs.1 h
    rcases F.all u with ⟨i, h1, h2, rfl⟩ | rfl | rfl
    · rw [hs i h1 h2] at hu; omega
    · exact hy.ne hu
    · exact hz.ne hu
  have hKm : K ∈ ViewAgent.nbrs c :=
    ViewAgent.mem_nbrs.2 ⟨s K, hp ▸ F.xy.symm, hs K (by omega) le_rfl⟩
  have hsup : (ViewAgent.nbrs c).sup = K :=
    le_antisymm (Multiset.sup_le.2 fun m hm => by
      obtain ⟨u, -, rfl⟩ := ViewAgent.mem_nbrs.1 hm; exact hle u) (Multiset.le_sup hKm)
  have e : Function.update c.col c.pos (c.col y) = c.col := by
    rw [hp]; exact Function.update_eq_self _ _
  have fin : ∀ d, c.col z ≠ d → d ∈ ViewAgent.nbrs c →
      (dfsN true K).1.act c = (c.col y, .move d) → Safe (dfsN true K).1 w K c := by
    intro d h1 h2 h3
    refine safe_move hle h3 h2 fun u hu hcu => ?_
    rw [e]
    rcases F.all u with ⟨i, h4, h5, rfl⟩ | rfl | rfl
    · exact down F i h4 h5 _ rfl hs hy hz
    · rw [hp] at hu; exact (w.G.loopless.irrefl _ hu).elim
    · exact (h1 hcu).elim
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · have hm : K - 1 ∈ ViewAgent.nbrs c :=
      ViewAgent.mem_nbrs.2 ⟨s (K - 1), hp ▸ h2, hs _ (by omega) (by omega)⟩
    refine fin (K - 1) h3 hm ?_
    have : 1 < K := by omega
    rw [actN, hp, h1]; simp [dfsNRule, h0, hm, this, show K ≠ 0 by omega]
  · by_cases h3 : 1 < c.col y
    · by_cases hm : c.col y - 1 ∈ ViewAgent.nbrs c
      · refine fin (c.col y - 1) (by omega) hm ?_
        rw [actN, hp]; simp [dfsNRule, h0, hm, h3, hy0]
      · refine fin K (by omega) hKm ?_
        rw [actN, hp]; simp [dfsNRule, h0, hm, h3, hy0, hsup]
    · have h4 : c.col y = 1 := by omega
      have h5 : 2 ∉ ViewAgent.nbrs c := fun h => by
        obtain ⟨u, hu, hcu⟩ := ViewAgent.mem_nbrs.1 h
        rcases F.all u with ⟨i, h6, h7, rfl⟩ | rfl | rfl
        · rw [hs i h6 h7] at hcu; subst hcu
          rw [hp] at hu
          exact hy.quiet 2 le_rfl (by omega) hu h4
        · omega
        · omega
      refine fin K (by omega) hKm ?_
      rw [actN, hp, h4]; simp [dfsNRule, h0, h5, hKm, hsup]

/-- The agent arrives from `y` at the uncoloured node `z`. -/
theorem at_z_from_y (F : Frame w K s y z) {c : ViewAgent.Conf ℕ w} (hp : c.pos = z)
    (hs : Cols K s c.col) (hy : Fine w K s c.col y) (hz : c.col z = 0) (hyz : w.G.Adj z y)
    (hyK : c.col y = K → w.G.Adj y (s (K - 1))) : Safe (dfsN true K).1 w K c := by
  have hK := F.three
  have hle := F.le hs hy.le (by omega)
  have hnb : ∀ u, w.G.Adj c.pos u → (∃ i, 1 ≤ i ∧ i ≤ K ∧ u = s i) ∨ u = y := fun u hu => by
    rcases F.all u with h | h | rfl
    · exact Or.inl h
    · exact Or.inr h
    · rw [hp] at hu; exact (w.G.loopless.irrefl _ hu).elim
  have h0 : 0 ∉ ViewAgent.nbrs c := fun h => by
    obtain ⟨u, hu, hcu⟩ := ViewAgent.mem_nbrs.1 h
    rcases hnb u hu with ⟨i, h1, h2, rfl⟩ | rfl
    · rw [hs i h1 h2] at hcu; omega
    · exact hy.ne hcu
  have hym : c.col y ∈ ViewAgent.nbrs c := ViewAgent.mem_nbrs.2 ⟨y, hp ▸ hyz, rfl⟩
  have hM0 : ViewAgent.nbrs c ≠ 0 := fun h => by rw [h] at hym; exact Multiset.notMem_zero _ hym
  have hcols : ∀ m, Cols K s (Function.update c.col c.pos m) := fun m i h1 h2 =>
    (Function.update_of_ne (hp ▸ F.nz i h1 h2) _ _).trans (hs i h1 h2)
  have hyu : ∀ m, Function.update c.col c.pos m y = c.col y := fun m =>
    Function.update_of_ne (hp ▸ F.yz) _ _
  have hzu : ∀ m, Function.update c.col c.pos m z = m := fun m => by
    rw [hp]; exact Function.update_self _ _ _
  by_cases hcase : ¬ w.G.Adj z (s K) ∧ c.col y ≠ K
  · -- no neighbour of colour `K`
    have hKm : K ∉ ViewAgent.nbrs c := fun h => by
      obtain ⟨u, hu, hcu⟩ := ViewAgent.mem_nbrs.1 h
      rcases hnb u hu with ⟨i, h1, h2, rfl⟩ | rfl
      · rw [hs i h1 h2] at hcu; subst hcu; rw [hp] at hu; exact hcase.1 hu
      · exact hcase.2 hcu
    have hcount : (ViewAgent.nbrs c).count K = 0 := Multiset.count_eq_zero.2 hKm
    have hsm := sup_mem hM0
    have hub : ∀ m ∈ ViewAgent.nbrs c, m ≤ (ViewAgent.nbrs c).sup := fun m hm => Multiset.le_sup hm
    have hact : (dfsN true K).1.act c = ((ViewAgent.nbrs c).sup, .move (ViewAgent.nbrs c).sup) := by
      rw [actN, hp, hz]; simp [dfsNRule, dfsRule, hcount, h0, hM0]
    generalize (ViewAgent.nbrs c).sup = m at hsm hub hact
    have hmK : m < K := by
      obtain ⟨u, -, rfl⟩ := ViewAgent.mem_nbrs.1 hsm
      exact lt_of_le_of_ne (hle u) fun h => hKm (h ▸ hsm)
    have hfz : Fine w K s (Function.update c.col c.pos m) z := by
      have := hzu m
      have hm0 : m ≠ 0 := fun h => h0 (h ▸ hsm)
      refine ⟨by omega, by omega, fun j h1 h2 h3 h4 => ?_⟩
      have := hub j (ViewAgent.mem_nbrs.2 ⟨s j, hp ▸ h3, hs j (by omega) h2⟩)
      omega
    refine safe_move hle hact hsm fun u hu hcu => ?_
    rcases hnb u hu with ⟨i, h1, h2, rfl⟩ | rfl
    · exact down F i h1 h2 _ rfl (hcols m) (hy.congr (hyu m)) hfz
    · refine at_y_back F rfl (hcols m) (hy.congr (hyu m)) hfz (Or.inr ⟨?_, ?_⟩)
      · show Function.update c.col c.pos m z = Function.update c.col c.pos m _
        rw [hzu, hyu, hcu]
      · show Function.update c.col c.pos m _ < K
        rw [hyu, hcu]; exact hmK
  · have hKm : K ∈ ViewAgent.nbrs c := by
      by_cases h : w.G.Adj z (s K)
      · exact ViewAgent.mem_nbrs.2 ⟨s K, hp ▸ h, hs K (by omega) le_rfl⟩
      · have : c.col y = K := by by_contra h'; exact hcase ⟨h, h'⟩
        exact this ▸ hym
    obtain ⟨d, hact, hdm, hd⟩ : ∃ d, (dfsN true K).1.act c = (sp (ViewAgent.nbrs c), .move d) ∧
        d ∈ ViewAgent.nbrs c ∧ (c.col y ≠ K → d = K) := by
      have hiff : ∀ u, (w.G.Adj c.pos u ∧ c.col u = K) ↔
          (u = s K ∧ w.G.Adj z (s K)) ∨ (u = y ∧ c.col y = K) := by
        intro u
        constructor
        · rintro ⟨hu, hcu⟩
          rcases hnb u hu with ⟨i, h1, h2, rfl⟩ | rfl
          · rw [hs i h1 h2] at hcu; subst hcu; rw [hp] at hu; exact Or.inl ⟨rfl, hu⟩
          · exact Or.inr ⟨rfl, hcu⟩
        · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
          · exact ⟨hp ▸ h, hs K (by omega) le_rfl⟩
          · exact ⟨hp ▸ hyz, h⟩
      have hone : (ViewAgent.nbrs c).count K = 1 →
          (dfsN true K).1.act c = (sp (ViewAgent.nbrs c), .move K) := fun h => by
        rw [actN, hp, hz]; simp [dfsNRule, h, h0]
      by_cases h1 : w.G.Adj z (s K)
      · by_cases h2 : c.col y = K
        · have hcount : (ViewAgent.nbrs c).count K = 2 := by
            refine (count_nbrs {s K, y} fun u => ?_).trans
              (Finset.card_pair (F.ny K (by omega) le_rfl))
            rw [hiff u]; simp [h1, h2]
          refine ⟨low (ViewAgent.nbrs c), ?_, low_mem hKm, fun h => (h h2).elim⟩
          rw [actN, hp, hz]; simp [dfsNRule, hcount]
        · refine ⟨K, hone ?_, hKm, fun _ => rfl⟩
          refine (count_nbrs {s K} fun u => ?_).trans (Finset.card_singleton _)
          rw [hiff u]; simp [h1, h2]
      · have h2 : c.col y = K := by by_contra h'; exact hcase ⟨h1, h'⟩
        refine ⟨K, hone ?_, hKm, fun _ => rfl⟩
        refine (count_nbrs {y} fun u => ?_).trans (Finset.card_singleton _)
        rw [hiff u]; simp [h1, h2]
    have hfz : Fine w K s (Function.update c.col c.pos (sp (ViewAgent.nbrs c))) z := by
      have := fine_sp (g := Function.update c.col c.pos (sp (ViewAgent.nbrs c))) hK hs hle
        (Function.update_self _ _ _)
      rw [hp] at this ⊢; exact this
    refine safe_move hle hact hdm fun u hu hcu => ?_
    rcases hnb u hu with ⟨i, h1, h2, rfl⟩ | rfl
    · exact down F i h1 h2 _ rfl (hcols _) (hy.congr (hyu _)) hfz
    · have h2 : c.col u = K := by
        by_contra h'; exact h' (hcu.trans (hd h'))
      refine at_y_back F rfl (hcols _) (hy.congr (hyu _)) hfz (Or.inl ⟨?_, hyK h2, ?_⟩)
      · show Function.update c.col c.pos _ _ = K
        rw [hyu]; exact h2
      · show Function.update c.col c.pos _ z ≠ K - 1
        rw [hzu]
        intro h
        refine sp_not (ViewAgent.nbrs c) ?_
        rw [h, show K - 1 + 1 = K by omega]; exact hKm

/-- **The colour `K` was given to `s K`, and the agent arrives at the uncoloured node `y`.** -/
theorem at_y_first (F : Frame w K s y z) {c : ViewAgent.Conf ℕ w} (hp : c.pos = y)
    (hs : Cols K s c.col) (hy : c.col y = 0)
    (hz : c.col z = 0 ∨ (Fine w K s c.col z ∧ ¬ w.G.Adj z y)) : Safe (dfsN true K).1 w K c := by
  have hK := F.three
  have hle := F.le hs (by omega) (by rcases hz with h | h; · omega
                                     · exact h.1.le)
  have hnb : ∀ u, w.G.Adj c.pos u → (∃ i, 1 ≤ i ∧ i ≤ K ∧ u = s i) ∨ (u = z ∧ c.col z = 0) :=
    fun u hu => by
      rcases F.all u with h | rfl | rfl
      · exact Or.inl h
      · rw [hp] at hu; exact (w.G.loopless.irrefl _ hu).elim
      · rcases hz with h | h
        · exact Or.inr ⟨rfl, h⟩
        · rw [hp] at hu; exact (h.2 hu.symm).elim
  have hKm : K ∈ ViewAgent.nbrs c :=
    ViewAgent.mem_nbrs.2 ⟨s K, hp ▸ F.xy.symm, hs K (by omega) le_rfl⟩
  have hcount : (ViewAgent.nbrs c).count K = 1 := by
    refine (count_nbrs {s K} fun u => ?_).trans (Finset.card_singleton _)
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨hp ▸ F.xy.symm, hs K (by omega) le_rfl⟩
    · rintro ⟨hu, hcu⟩
      rcases hnb u hu with ⟨i, h1, h2, rfl⟩ | ⟨rfl, h⟩
      · rw [hs i h1 h2] at hcu; rw [hcu]
      · omega
  have hcols : ∀ m, Cols K s (Function.update c.col c.pos m) := fun m i h1 h2 =>
    (Function.update_of_ne (hp ▸ F.ny i h1 h2) _ _).trans (hs i h1 h2)
  have hzu : ∀ m, Function.update c.col c.pos m z = c.col z := fun m =>
    Function.update_of_ne (hp ▸ F.yz.symm) _ _
  have hfy : Fine w K s (Function.update c.col c.pos (sp (ViewAgent.nbrs c))) y := by
    have := fine_sp (g := Function.update c.col c.pos (sp (ViewAgent.nbrs c))) hK hs hle
      (Function.update_self _ _ _)
    rw [hp] at this ⊢; exact this
  by_cases hyz : w.G.Adj z y
  · have hz0 : c.col z = 0 := by
      rcases hz with h | h
      · exact h
      · exact (h.2 hyz).elim
    have h0 : 0 ∈ ViewAgent.nbrs c := ViewAgent.mem_nbrs.2 ⟨z, hp ▸ hyz.symm, hz0⟩
    refine safe_move (m := sp (ViewAgent.nbrs c)) (d := 0) hle ?_ h0 fun u hu hcu => ?_
    · rw [actN, hp, hy]; simp [dfsNRule, hcount, h0]
    · rcases hnb u hu with ⟨i, h1, h2, rfl⟩ | ⟨rfl, h⟩
      · rw [hs i h1 h2] at hcu; omega
      · refine at_z_from_y F rfl (hcols _) hfy ((hzu _).trans hz0) hyz fun h => ?_
        change Function.update c.col c.pos _ y = K at h
        rw [hp, Function.update_self] at h
        have := sp_mem (M := ViewAgent.nbrs c) (i := K - 2) (by omega) (by omega)
        obtain ⟨u', hu', hcu'⟩ := ViewAgent.mem_nbrs.1 this
        rcases hnb u' hu' with ⟨i, h1, h2, rfl⟩ | ⟨rfl, h⟩
        · rw [hs i h1 h2] at hcu'
          rw [hp] at hu'
          rwa [show K - 1 = i by omega]
        · omega
  · have h0 : 0 ∉ ViewAgent.nbrs c := fun h => by
      obtain ⟨u, hu, hcu⟩ := ViewAgent.mem_nbrs.1 h
      rcases hnb u hu with ⟨i, h1, h2, rfl⟩ | ⟨rfl, h⟩
      · rw [hs i h1 h2] at hcu; omega
      · rw [hp] at hu; exact hyz hu.symm
    refine safe_move (m := sp (ViewAgent.nbrs c)) (d := K) hle ?_ hKm fun u hu hcu => ?_
    · rw [actN, hp, hy]; simp [dfsNRule, hcount, h0]
    · rcases hnb u hu with ⟨i, h1, h2, rfl⟩ | ⟨rfl, h⟩
      · rw [hs i h1 h2] at hcu; subst hcu
        rcases hz with hz | hz
        · exact down_z F hyz i h1 le_rfl (fun i' h3 h4 => by omega) _ rfl (hcols _) hfy
            ((hzu _).trans hz)
        · exact down F i h1 le_rfl _ rfl (hcols _) hfy (hz.1.congr (hzu _))
      · omega

/-- While no node has the colour `K`, `DFS_n` does what DepthFirstSearch does. -/
theorem act_eq {t k : ℕ} {c : ViewAgent.Conf ℕ w} (h : DfsInv w t c s k) (hc : ∀ v, c.col v < K) :
    (dfsN true K).1.act c = dfs.1.act c := by
  have hKm : K ∉ ViewAgent.nbrs c := fun h => by
    obtain ⟨u, -, hu⟩ := ViewAgent.mem_nbrs.1 h; have := hc u; omega
  have hcount : (ViewAgent.nbrs c).count K = 0 := Multiset.count_eq_zero.2 hKm
  by_cases h0 : c.col c.pos = 0
  · rw [actN, h0]
    show _ = dfsRule (c.col c.pos) (ViewAgent.nbrs c)
    rw [h0]; simp [dfsNRule, hcount]
  · have hk : c.col c.pos = k := h.pos.resolve_left h0
    have h1 : (dfs.1.act c).1 = c.col c.pos := dfs.2.2.1 _ _ h0
    refine Prod.ext ?_ ?_
    · rw [h1, actN]; simp [dfsNRule, h0]
    · rcases h.act with ⟨h2, h3⟩ | ⟨h2, h3, h4, h5, -⟩ | ⟨h2, h3, h4, -⟩
      · rw [h3, actN]; simp [dfsNRule, h0, h2]
      · rw [h4, actN, hk]
        have : 1 < k := by omega
        simp [dfsNRule, h2, h5, this, show k ≠ 0 by omega]
      · rw [h4, actN, hk, h3]; simp [dfsNRule, h2, hKm]

/-- **`DFS_n` ends well from every configuration of DepthFirstSearch without the colour `K = n - 2`.** -/
theorem safe_of_inv (hK : 3 ≤ K) (hn : w.n = K + 2) : ∀ r t c s k, DfsInv w t c s k →
    (∀ v, c.col v < K) → 2 * w.n ≤ t + r → Safe (dfsN true K).1 w K c := by
  intro r
  induction r with
  | zero =>
    intro t c s k h _ hr
    have h1 := h.moves
    have h2 := h.one
    have h3 : (visited c).card ≤ w.n := (Finset.card_le_univ _).trans (by simp)
    omega
  | succ r ih =>
    intro t c s k h hc hr
    have hact := act_eq h hc
    refine .mk c (fun v => (hc v).le) (fun hend => ?_) fun c' hs => ?_
    · obtain ⟨h1, h2, h3⟩ := h.at_end fun ⟨c', hs⟩ => hend ⟨c', step_congr hact.symm hs⟩
      exact ⟨by unfold ViewAgent.Stops at h1 ⊢; rw [hact]; exact h1, h2, h3⟩
    · have hs := step_congr hact hs
      obtain ⟨s', k', h'⟩ := h.step hs
      obtain ⟨hcol, d, hd, hadj, hcd⟩ : c'.col = Function.update c.col c.pos (dfs.1.act c).1 ∧
          ∃ d, (dfs.1.act c).2 = .move d ∧ w.G.Adj c.pos c'.pos ∧ c.col c'.pos = d := by
        cases hs with
        | stay hst => exact (dfs.2.2.2 _ _ hst).elim
        | move h1 h2 h3 => exact ⟨rfl, _, h1, h2, h3⟩
      have hself : c'.col c.pos = (dfs.1.act c).1 := by rw [hcol]; exact Function.update_self _ _ _
      have hoth : ∀ v, v ≠ c.pos → c'.col v = c.col v := fun v hv => by
        rw [hcol]; exact Function.update_of_ne hv _ _
      by_cases hm : (dfs.1.act c).1 < K
      · refine ih (t + 1) c' s' k' h' (fun v => ?_) (by omega)
        by_cases hv : v = c.pos
        · rw [hv, hself]; exact hm
        · rw [hoth v hv]; exact hc v
      · -- the colour `K` is given now
        have hk1 : 2 ≤ k → k - 1 < K := fun h2 => by
          have := hc (s (k - 1)); rwa [h.col (k - 1) (by omega) (by omega)] at this
        have hone := h.one
        have hcp := hc c.pos
        obtain ⟨hkK, hd0⟩ : (dfs.1.act c).1 = K ∧ d = 0 := by
          rcases h.act with ⟨h2, h3⟩ | ⟨h2, h3, h4, -, h5⟩ | ⟨-, -, h4, -⟩
          · rw [h3] at hm hd ⊢
            simp only at hm hd ⊢
            refine ⟨by omega, ?_⟩
            injection hd with hd; exact hd.symm
          · omega
          · rw [h4] at hd; cases hd
        rw [hkK] at hself
        have hne : c'.pos ≠ c.pos := fun e => w.G.loopless.irrefl _ (e ▸ hadj)
        have hy0 : c'.col c'.pos = 0 := by rw [hoth _ hne, hcd, hd0]
        have hle : ∀ v, c'.col v ≤ K := fun v => by
          by_cases hv : v = c.pos
          · rw [hv, hself]
          · rw [hoth v hv]; exact (hc v).le
        have hk' : k' = K + 1 ∧ s' K = c.pos := by
          have h1' := h'.one
          rcases h'.fin c.pos (by omega) with ⟨i, h1, h2, h3⟩ | ⟨h1, -⟩
          · have hik : i ≠ k' := by
              rintro rfl; rw [h'.top] at h3; exact hne h3
            have h4 := h'.col i h1 (by omega)
            rw [h3, hself] at h4
            subst h4
            have h5 := h'.col (k' - 1) (by omega) (by omega)
            have h6 := hle (s' (k' - 1))
            exact ⟨by omega, h3⟩
          · exact (h1 _ hadj hy0).elim
        obtain ⟨rfl, hsK⟩ := hk'
        have hcols : Cols K s' c'.col := fun i h1 h2 => h'.col i h1 (by omega)
        have hny : ∀ i, 1 ≤ i → i ≤ K → s' i ≠ c'.pos := fun i h1 h2 e => by
          have := hcols i h1 h2; rw [e] at this; omega
        -- the last node
        obtain ⟨z, hz⟩ : ∃ z, Finset.univ \ (Finset.Icc 1 (K + 1)).image s' = {z} := by
          rw [← Finset.card_eq_one, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_image_of_injOn, Finset.card_univ, Fintype.card_fin, Nat.card_Icc]
          · omega
          · intro i hi j hj e
            have hi := Finset.mem_Icc.1 (Finset.mem_coe.1 hi)
            have hj := Finset.mem_Icc.1 (Finset.mem_coe.1 hj)
            have hcol : ∀ i, 1 ≤ i → i ≤ K + 1 → c'.col (s' i) = if i ≤ K then i else 0 := by
              intro i h1 h2
              split_ifs with h3
              · exact hcols i h1 h3
              · rw [show i = K + 1 by omega, h'.top]; exact hy0
            have h1 := hcol i hi.1 hi.2
            have h2 := hcol j hj.1 hj.2
            change s' i = s' j at e
            rw [e, h2] at h1
            split_ifs at h1 <;> omega
        have hmem : ∀ v, v = z ↔ ∀ i, 1 ≤ i → i ≤ K + 1 → s' i ≠ v := fun v => by
          rw [← Finset.mem_singleton, ← hz]; simp
        have hznot := (hmem z).1 rfl
        have F : Frame w K s' c'.pos z := by
          refine ⟨hK, h'.bot, fun i h1 h2 => h'.adj i h1 (by omega), hsK ▸ hadj, fun v => ?_, hny,
            fun i h1 h2 => hznot i h1 (by omega), fun e => hznot (K + 1) (by omega) le_rfl
              (h'.top.trans e)⟩
          by_cases hv : v = z
          · exact Or.inr (Or.inr hv)
          · rw [hmem v] at hv
            push Not at hv
            obtain ⟨i, h1, h2, h3⟩ := hv
            by_cases hi : i = K + 1
            · subst hi; exact Or.inr (Or.inl (h3.symm.trans h'.top))
            · exact Or.inl ⟨i, h1, by omega, h3.symm⟩
        refine at_y_first F rfl hcols hy0 ?_
        by_cases hz0 : c'.col z = 0
        · exact Or.inl hz0
        · right
          rcases h'.fin z hz0 with ⟨i, h1, h2, h3⟩ | ⟨h1, h2⟩
          · exact (hznot i h1 h2 h3).elim
          · refine ⟨⟨hz0, hle z, fun j h3 h4 h5 h6 => ?_⟩, fun h => h1 _ h hy0⟩
            have := h2 j (by omega) (by omega) h5
            omega

theorem dfsN_safe (hK : 3 ≤ K) (hn : w.n = K + 2) :
    Safe (dfsN true K).1 w K ((dfsN true K).1.start w) :=
  safe_of_inv hK hn (2 * w.n) 0 _ _ _ (dfsInv_start w) (fun _ => by show 0 < K; omega) (by omega)

end DFSn

/-- **[Bockenhauer2023Inports] Theorem 5** (p. 17), for the repaired `DFS_n`: for every `n ≥ 5` it is
correct on every graph with `n` nodes and uses at most `n - 1` colours there, `c₀` included. -/
theorem dfsN_correct {n : ℕ} (hn : 5 ≤ n) (w : GraphWorld) (hw : w.n = n) :
    (dfsN true (n - 2)).1.ExploresReturn w ∧ used (dfsN true (n - 2)).1 w ≤ n - 1 := by
  have h := dfsN_safe (w := w) (K := n - 2) (by omega) (by omega)
  refine ⟨h.explores rfl, h.used_le.trans (by omega)⟩

/-! ## Theorem 6: the adversary

`a` is the rule for the size `m + 3`.  It need not be correct on graphs of another size. -/

section Lower

variable {a : ViewAgent ℕ}

/-- `NumGraph.finish` for one graph, with the new colouring spelt out (as `Once.trap`, which asks for
correctness on all graphs). -/
theorem trap_at (h0 : a.init = 0) (honce : a.Once) (hstay : NeverStays a) {G : NumGraph}
    (h : a.ExploresReturn G.world) (S : ℕ → (ℕ → ℕ) → Set ℕ → Prop)
    (hs : ∀ p g H q, p < G.N → S p g H → G.CanGo a ⟨p, g, H⟩ q → ∀ g' : ℕ → ℕ,
      g' p = (a.rule (g p) (G.view g p)).1 → (∀ u, u ≠ p → g' u = g u) →
      (g p ≠ 0 → g' p = g p) → ∃ q', G.CanGo a ⟨p, g, H⟩ q' ∧ S q' g' (insert q' H))
    {p : ℕ} {g : ℕ → ℕ} {H : Set ℕ} (hr : G.Reach a ⟨p, g, H⟩) (hS : S p g H) :
    ∃ p g H, S p g H ∧ p = 0 ∧ (a.rule (g p) (G.view g p)).2 = .stop ∧ ∀ v < G.N, v ∈ H := by
  obtain ⟨⟨p, g, H⟩, h1, h2, h3, h4⟩ := NumGraph.finish hstay h
    (fun x => S x.pos x.col x.vis) (by
      rintro ⟨p, g, H⟩ hp hS ⟨q, hq⟩
      exact hs p g H q hp hS hq _ (Function.update_self _ _ _)
        (fun u hu => Function.update_of_ne hu _ _)
        (fun hg => (Function.update_self _ _ _).trans (honce _ _ (h0 ▸ hg)))) hr hS
  exact ⟨p, g, H, h1, h2, h3, h4⟩

/-- **The graphs of the proof**: a clique `0, …, m-1`, and three more nodes `m`, `m+1`, `m+2`.  Every
node `u` of the clique has exactly one neighbour `o u` outside the clique; `X` are the edges `u < v`
between the three outer nodes. -/
structure Host (m : ℕ) where
  /-- the outer neighbour -/
  o : ℕ → ℕ
  /-- the edges between outer nodes -/
  X : ℕ → ℕ → Prop
  /-- the clique is not empty -/
  hm : 0 < m
  /-- outer nodes -/
  ho : ∀ u < m, m ≤ o u ∧ o u < m + 3
  /-- every outer node has a smaller neighbour -/
  hd : ∀ v, m ≤ v → v < m + 3 → (∃ u < m, o u = v) ∨ ∃ u, m ≤ u ∧ u < v ∧ X u v

/-- the graph of a host -/
def Host.G {m : ℕ} (h : Host m) : NumGraph where
  N := m + 3
  E u v := v < m ∨ (u < m ∧ v = h.o u) ∨ (m ≤ u ∧ h.X u v)
  pos := by omega
  down v h0 hv := by
    by_cases h1 : v < m
    · exact ⟨0, h0, Or.inl h1⟩
    · rcases h.hd v (by omega) hv with ⟨u, hu, e⟩ | ⟨u, h2, h3, h4⟩
      · exact ⟨u, by omega, Or.inr (Or.inl ⟨hu, e.symm⟩)⟩
      · exact ⟨u, h3, Or.inr (Or.inr ⟨h2, h4⟩)⟩

theorem Host.N {m : ℕ} (h : Host m) : h.G.N = m + 3 := rfl

theorem Host.adj {m : ℕ} (h : Host m) {u v : ℕ} : h.G.Adj u v ↔
    (u < v ∧ (v < m ∨ (u < m ∧ v = h.o u) ∨ (m ≤ u ∧ h.X u v))) ∨
    (v < u ∧ (u < m ∨ (v < m ∧ u = h.o v) ∨ (m ≤ v ∧ h.X v u))) := Iff.rfl

/-- the neighbours of a node of the clique -/
theorem Host.adj_in {m : ℕ} (h : Host m) {p z : ℕ} (hp : p < m) :
    h.G.Adj p z ↔ (z < m ∧ z ≠ p) ∨ z = h.o p := by
  have := h.ho p hp
  rw [h.adj]
  constructor
  · rintro (⟨h1, h2 | ⟨-, h2⟩ | ⟨h2, -⟩⟩ | ⟨h1, -⟩)
    · exact Or.inl ⟨h2, by omega⟩
    · exact Or.inr h2
    · omega
    · exact Or.inl ⟨by omega, by omega⟩
  · rintro (⟨h1, h2⟩ | h1)
    · rcases lt_or_gt_of_ne h2 with h3 | h3
      · exact Or.inr ⟨h3, Or.inl hp⟩
      · exact Or.inl ⟨h3, Or.inl h1⟩
    · exact Or.inl ⟨by omega, Or.inr (Or.inl ⟨hp, h1⟩)⟩

/-- the neighbours of an outer node in the clique -/
theorem Host.adj_out {m : ℕ} (h : Host m) {p z : ℕ} (hp : m ≤ p) (hz : z < m) :
    h.G.Adj p z ↔ h.o z = p := by
  rw [h.adj]
  constructor
  · rintro (⟨h1, -⟩ | ⟨-, h2 | ⟨-, h2⟩ | ⟨h2, -⟩⟩)
    · omega
    · omega
    · exact h2.symm
    · omega
  · intro e; exact Or.inr ⟨by omega, Or.inr (Or.inl ⟨hz, e.symm⟩)⟩

/-- the colours on the clique without `p`, and one more colour `e` -/
def cview (m : ℕ) (g : ℕ → ℕ) (p e : ℕ) : Multiset ℕ := e ::ₘ ((Finset.range m).erase p).val.map g

theorem cview_congr {m : ℕ} {g g' : ℕ → ℕ} {p e : ℕ} (h : ∀ u < m, u ≠ p → g u = g' u) :
    cview m g p e = cview m g' p e := by
  unfold cview
  congr 1
  refine Multiset.map_congr rfl fun u hu => ?_
  have := Finset.mem_erase.1 (show u ∈ (Finset.range m).erase p from hu)
  exact h u (Finset.mem_range.1 this.2) this.1

/-- Two nodes of the clique with the same colour have the same colours around them. -/
theorem cview_swap {m : ℕ} {g : ℕ → ℕ} {p q e : ℕ} (hp : p < m) (hq : q < m) (h : g p = g q) :
    cview m g p e = cview m g q e := by
  have key : ∀ x, x < m → g x ::ₘ ((Finset.range m).erase x).val.map g = (Finset.range m).val.map g :=
    fun x hx => by
      rw [← Multiset.map_cons, Finset.erase_val,
        Multiset.cons_erase (show x ∈ (Finset.range m).val from Finset.mem_range.2 hx)]
  have h1 := (key p hp).trans (key q hq).symm
  rw [h, Multiset.cons_inj_right] at h1
  unfold cview; rw [h1]

/-- the view of a node whose neighbours are a set and one more node -/
theorem view_cons (G : NumGraph) (g : ℕ → ℕ) {p x : ℕ} (S : Finset ℕ) (hx : x ∉ S)
    (h : ∀ z, (z < G.N ∧ G.Adj p z) ↔ z ∈ S ∨ z = x) : G.view g p = g x ::ₘ S.val.map g := by
  classical
  have : (Finset.range G.N).filter (G.Adj p) = Finset.cons x S hx := by
    ext z
    rw [Finset.mem_filter, Finset.mem_range, h z, Finset.mem_cons]; tauto
  unfold NumGraph.view
  rw [this, Finset.cons_val, Multiset.map_cons]

theorem view_one (G : NumGraph) (g : ℕ → ℕ) {p : ℕ} (u : ℕ)
    (h : ∀ z, (z < G.N ∧ G.Adj p z) ↔ z = u) : G.view g p = (([g u] : List ℕ) : Multiset ℕ) :=
  G.view_eq g [u] (by simp) (fun z => by rw [h z]; simp)

/-- **What a node of the clique sees.** -/
theorem Host.view_in {m : ℕ} (h : Host m) (g : ℕ → ℕ) {p : ℕ} (hp : p < m) :
    h.G.view g p = cview m g p (g (h.o p)) := by
  have := h.ho p hp
  refine view_cons _ _ _ (by simp; omega) fun z => ?_
  rw [h.adj_in hp, h.N, Finset.mem_erase, Finset.mem_range]
  omega

/-- **The colours on the walk through the clique**: `col k` is the colouring when the agent arrives at
the node `k` after `0, …, k-1`. -/
def col (a : ViewAgent ℕ) (m : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | k + 1 => Function.update (col a m k) k (a.rule 0 (cview m (col a m k) k 0)).1

/-- what the agent does when it arrives at the node `k` -/
def fresh (a : ViewAgent ℕ) (m k : ℕ) : ℕ × ViewAct ℕ := a.rule 0 (cview m (col a m k) k 0)

theorem col_self {m k : ℕ} : col a m (k + 1) k = (fresh a m k).1 := Function.update_self _ _ _

theorem col_ne {m k u : ℕ} (h : u ≠ k) : col a m (k + 1) u = col a m k u :=
  Function.update_of_ne h _ _

theorem col_ge {m k : ℕ} : ∀ u, k ≤ u → col a m k u = 0 := by
  induction k with
  | zero => intro u _; rfl
  | succ k ih => intro u hu; rw [col_ne (by omega)]; exact ih u (by omega)

theorem col_lt {m k : ℕ} : ∀ u, u < k → col a m k u = (fresh a m u).1 := by
  induction k with
  | zero => intro u hu; omega
  | succ k ih =>
    intro u hu
    by_cases h : u = k
    · subst h; exact col_self
    · rw [col_ne h]; exact ih u (by omega)

/-- a new colouring after the visit of `k` -/
theorem eq_col_succ {m k : ℕ} {g' : ℕ → ℕ} (h1 : g' k = (fresh a m k).1)
    (h2 : ∀ u, u ≠ k → g' u = col a m k u) : g' = col a m (k + 1) := by
  funext u
  by_cases h : u = k
  · rw [h, h1, col_self]
  · rw [h2 u h, col_ne h]

theorem Host.rule_fresh {m : ℕ} (h : Host m) {k : ℕ} (hk : k < m) :
    a.rule (col a m k k) (h.G.view (col a m k) k) = fresh a m k := by
  have := h.ho k hk
  rw [h.view_in _ hk, col_ge k le_rfl, col_ge (h.o k) (by omega)]; rfl

/-- **The agent can be led through the clique**: in every host it arrives at `k` after `0, …, k-1`. -/
def Walk (a : ViewAgent ℕ) (m k : ℕ) : Prop :=
  ∀ h : Host m, ∃ H, h.G.Reach a ⟨k, col a m k, H⟩ ∧ ∀ v ∈ H, v ≤ k

theorem walk_zero (h0 : a.init = 0) (m : ℕ) : Walk a m 0 := fun h => by
  refine ⟨{0}, ?_, fun v hv => (Set.mem_singleton_iff.1 hv).le⟩
  have : (⟨0, col a m 0, {0}⟩ : NumGraph.St ℕ) = NumGraph.init a := by
    unfold NumGraph.init; rw [h0]; rfl
  rw [this]; exact .refl

/-- correct on all graphs of the size -/
def CorrectAt (a : ViewAgent ℕ) (n : ℕ) : Prop := ∀ w : GraphWorld, w.n = n → a.ExploresReturn w

/-- **The host with twins**: the nodes `k` and `m` are not adjacent; both are adjacent to the rest of
the clique, and each has a leaf (`m + 1` at `k`, `m + 2` at `m`). -/
def twin (m k : ℕ) (hm : 2 ≤ m) (hk : k < m) : Host m where
  o u := if u = k then m + 1 else m
  X u v := u = m ∧ v = m + 2
  hm := by omega
  ho u hu := by split_ifs <;> omega
  hd v h1 h2 := by
    obtain rfl | rfl | rfl : v = m ∨ v = m + 1 ∨ v = m + 2 := by omega
    · refine Or.inl ⟨if k = 0 then 1 else 0, by split_ifs <;> omega, ?_⟩
      rw [ite_eq_right]; split_ifs <;> omega
    · exact Or.inl ⟨k, hk, ite_eq_left rfl⟩
    · exact Or.inr ⟨m, le_rfl, by omega, rfl, rfl⟩

section Twin

variable {m k : ℕ} {hm : 2 ≤ m} {hk : k < m}

theorem twin_o : (twin m k hm hk).o k = m + 1 := ite_eq_left rfl

theorem twin_o_ne {u : ℕ} (h : u ≠ k) : (twin m k hm hk).o u = m := ite_eq_right h

/-- the neighbours of `m` -/
theorem twin_adj_m {z : ℕ} : (z < m + 3 ∧ (twin m k hm hk).G.Adj m z) ↔ (z < m ∧ z ≠ k) ∨ z = m + 2 := by
  by_cases hz : z < m
  · rw [Host.adj_out _ le_rfl hz]
    by_cases h : z = k
    · subst h; rw [twin_o]; omega
    · rw [twin_o_ne h]; omega
  · rw [Host.adj]
    show _ ∧ ((_ ∧ (_ ∨ _ ∨ (_ ∧ (m = m ∧ z = m + 2)))) ∨ (_ ∧ (_ ∨ _ ∨ (_ ∧ (z = m ∧ m = m + 2))))) ↔ _
    omega

/-- **What the node `m` sees**: the same as `k`, if their leaves have the same colour. -/
theorem twin_view_m (g : ℕ → ℕ) :
    (twin m k hm hk).G.view g m = cview m g k (g (m + 2)) := by
  refine view_cons _ _ _ (by simp) fun z => ?_
  rw [Host.N, twin_adj_m, Finset.mem_erase, Finset.mem_range]; omega

/-- **The trap**: when `k` and `m` have the same colour, the agent is not at `m` or its leaf, and that
leaf is unvisited, then it is never visited: the adversary answers a request for the colour by `k`. -/
def TwinTrap (m k p : ℕ) (g : ℕ → ℕ) (H : Set ℕ) : Prop :=
  g k ≠ 0 ∧ g m = g k ∧ m + 2 ∉ H ∧ p ≠ m ∧ p ≠ m + 2

theorem TwinTrap.step {p q : ℕ} {g g' : ℕ → ℕ} {H : Set ℕ} (hp : p < m + 3)
    (hS : TwinTrap m k p g H) (hq : (twin m k hm hk).G.CanGo a ⟨p, g, H⟩ q)
    (hoth : ∀ u, u ≠ p → g' u = g u) (hkeep : g p ≠ 0 → g' p = g p) :
    ∃ q', (twin m k hm hk).G.CanGo a ⟨p, g, H⟩ q' ∧ TwinTrap m k q' g' (insert q' H) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := hS
  have hk' : ∀ u, g u ≠ 0 → g' u = g u := fun u hu => by
    by_cases h : u = p
    · subst h; exact hkeep hu
    · exact hoth u h
  have e1 := hk' k s1
  have e2 := hk' m (by omega)
  have hfin : ∀ q', q' ≠ m → q' ≠ m + 2 → TwinTrap m k q' g' (insert q' H) := fun q' h1 h2 =>
    ⟨by omega, by omega, fun h => by
      rcases h with h | h
      · exact h2 h.symm
      · exact s3 h, h1, h2⟩
  obtain ⟨hqN, hadj, hact⟩ := id hq
  change (twin m k hm hk).G.Adj p q at hadj
  change (a.rule (g p) _).2 = .move (g q) at hact
  change q < m + 3 at hqN
  have hq2 : q ≠ m + 2 := by
    rintro rfl
    by_cases h : p < m
    · rw [Host.adj_in _ h] at hadj
      by_cases h' : p = k
      · subst h'; rw [twin_o] at hadj; omega
      · rw [twin_o_ne h'] at hadj; omega
    · rw [Host.adj] at hadj
      change (_ ∧ (_ ∨ _ ∨ (_ ∧ (p = m ∧ _)))) ∨ (_ ∧ (_ ∨ _ ∨ (_ ∧ (m + 2 = m ∧ _)))) at hadj
      omega
  by_cases hqm : q = m
  · subst hqm
    have hpk : p < q ∧ p ≠ k := by
      by_cases h : p < q
      · refine ⟨h, ?_⟩
        rintro rfl
        rw [Host.adj_in _ h, twin_o] at hadj; omega
      · rw [Host.adj] at hadj
        change (_ ∧ (_ ∨ _ ∨ (_ ∧ (p = q ∧ _)))) ∨ (_ ∧ (_ ∨ _ ∨ (_ ∧ (q = q ∧ _)))) at hadj
        omega
    exact ⟨k, canGo_mk (by rw [Host.N]; omega) ((Host.adj_in _ hpk.1).2 (Or.inl ⟨hk, hpk.2.symm⟩))
      (by rw [← s2]; exact hact), hfin k (by omega) (by omega)⟩
  · exact ⟨q, hq, hfin q hqm hq2⟩

end Twin

/-- positions of the agent after its visit of `k`, while it asks for no uncoloured node -/
inductive Exc (a : ViewAgent ℕ) (m k : ℕ) : ℕ → Prop
  | first (p : ℕ) (hp : p < k) (h : (fresh a m k).2 = .move (fresh a m p).1) : Exc a m k p
  | next (p q : ℕ) (hp : Exc a m k p) (hq : q ≤ k) (hqp : q ≠ p)
      (h : (a.rule (fresh a m p).1 (cview m (col a m (k + 1)) p 0)).2 = .move (fresh a m q).1) :
      Exc a m k q

theorem Exc.le {m k p : ℕ} (h : Exc a m k p) : p ≤ k := by cases h <;> omega

section Main

variable {m : ℕ} (h0 : a.init = 0) (honce : a.Once) (hstay : NeverStays a) (hm : 2 ≤ m)
  (hc : CorrectAt a (m + 3))

include h0 honce hstay hm hc

/-- **A node of the clique gets a colour**, unless it is the last one and the agent asks for an
uncoloured node there. -/
theorem ne_zero_of {k : ℕ} (hk : k < m) (hw : Walk a m k) (hn : ∀ j < k, (fresh a m j).1 ≠ 0)
    (hor : k + 1 < m ∨ (fresh a m k).2 ≠ .move 0) : (fresh a m k).1 ≠ 0 := by
  intro hz
  obtain ⟨H, hr, hH⟩ := hw (twin m k hm hk)
  generalize twin m k hm hk = T at hr
  obtain ⟨p, g, H, ⟨-, -, -, hS⟩, -, -, huniv⟩ := trap_at h0 honce hstay (hc T.G.world rfl)
    (fun p g H => g = col a m k ∧ p ≤ k + 1 ∧ (p = k + 1 → k + 1 < m) ∧ ∀ v ∈ H, v < m) (by
    rintro p g H q hp ⟨rfl, s1, s2, s3⟩ hq g' hself hoth hkeep
    have hpm : p < m := by omega
    have hrule : k ≤ p → a.rule (col a m k p) (T.G.view (col a m k) p) = fresh a m k := fun h => by
      have ho := T.ho p hpm
      rw [T.view_in _ hpm, col_ge p h, col_ge (T.o p) (by omega),
        cview_swap hpm hk ((col_ge p h).trans (col_ge k le_rfl).symm)]; rfl
    have hg : g' = col a m k := by
      funext u
      by_cases hu : u = p
      · subst hu
        by_cases h : k ≤ u
        · rw [hself, hrule h, hz, col_ge u h]
        · exact hkeep (by rw [col_lt u (by omega)]; exact hn u (by omega))
      · exact hoth u hu
    subst hg
    obtain ⟨hqN, hadj, hact⟩ := id hq
    change (a.rule (col a m k p) (T.G.view (col a m k) p)).2 = .move (col a m k q) at hact
    have hfin : ∀ q', q' ≤ k + 1 → (q' = k + 1 → k + 1 < m) →
        col a m k = col a m k ∧ q' ≤ k + 1 ∧ (q' = k + 1 → k + 1 < m) ∧ ∀ v ∈ insert q' H, v < m :=
      fun q' h1 h2 => ⟨rfl, h1, h2, fun v hv => by
        rcases hv with rfl | hv
        · omega
        · exact s3 v hv⟩
    by_cases hq0 : col a m k q = 0
    · have hgo : ∀ q', k ≤ q' → q' < m → q' ≠ p → T.G.CanGo a ⟨p, col a m k, H⟩ q' :=
        fun q' h1 h2 h3 => canGo_mk (by rw [T.N]; omega) ((T.adj_in hpm).2 (Or.inl ⟨h2, h3⟩))
          (by rw [hact, hq0, col_ge q' h1])
      by_cases hpk : p = k
      · subst hpk
        have hk1 : p + 1 < m := hor.resolve_right fun h => h (by rw [← hrule le_rfl, hact, hq0])
        exact ⟨p + 1, hgo _ (by omega) hk1 (by omega), hfin _ le_rfl fun _ => hk1⟩
      · exact ⟨k, hgo k le_rfl hk (Ne.symm hpk), hfin k (by omega) fun h => by omega⟩
    · have : q < k := by by_contra h; exact hq0 (col_ge q (by omega))
      exact ⟨q, hq, hfin q (by omega) fun h => by omega⟩)
    hr ⟨rfl, by omega, fun h => by omega, fun v hv => by have := hH v hv; omega⟩
  have := hS m (huniv m (by rw [T.N]; omega))
  omega

/-- **The last node of the clique gets a colour, too** (ours; the printed proof does not show it).  If
not, the agent goes on to an uncoloured node; in the host with the twins `m - 2` and `m` that node is
`m`, it gets the colour of `m - 2`, and its leaf is never visited. -/
theorem ne_zero_last {k : ℕ} (hk : k + 2 = m) (hw : Walk a m (k + 1))
    (hn : ∀ j < k + 1, (fresh a m j).1 ≠ 0) : (fresh a m (k + 1)).1 ≠ 0 := by
  intro hz
  have hmove : (fresh a m (k + 1)).2 = .move 0 := by
    by_contra h
    exact ne_zero_of h0 honce hstay hm hc (by omega) hw hn (Or.inr h) hz
  have hkm : k < m := by omega
  obtain ⟨H, hr, hH⟩ := hw (twin m k hm hkm)
  have hlf : ∀ q' H, m + 2 ∉ H → q' ≠ m + 2 → m + 2 ∉ (insert q' H : Set ℕ) := fun q' H h1 h2 h => by
    rcases h with h | h
    · exact h2 h.symm
    · exact h1 h
  obtain ⟨p, g, H, hS, -, -, huniv⟩ := trap_at h0 honce hstay (hc (twin m k hm hkm).G.world rfl)
    (fun p g H => (g = col a m (k + 1) ∧ (p = k + 1 ∨ p = m) ∧ m + 2 ∉ H) ∨ TwinTrap m k p g H) (by
    rintro p g H q hp (⟨rfl, s1, s2⟩ | hS) hq g' hself hoth hkeep
    · obtain ⟨hqN, hadj, hact⟩ := id hq
      change (a.rule (col a m (k + 1) p) ((twin m k hm hkm).G.view (col a m (k + 1)) p)).2 =
        .move (col a m (k + 1) q) at hact
      change (twin m k hm hkm).G.Adj p q at hadj
      rcases s1 with rfl | rfl
      · -- at the last node of the clique
        rw [Host.rule_fresh _ (by omega)] at hself hact
        have hg : g' = col a m (k + 1) := by
          funext u
          by_cases hu : u = k + 1
          · subst hu; rw [hself, hz, col_ge _ le_rfl]
          · exact hoth u hu
        have hq0 : col a m (k + 1) q = 0 := by
          rw [hmove] at hact; injection hact with h; exact h.symm
        have hqm : q = m := by
          rw [Host.adj_in _ (by omega), twin_o_ne (by omega)] at hadj
          rcases hadj with ⟨h1, h2⟩ | h
          · rw [col_lt q (by omega)] at hq0; exact (hn q (by omega) hq0).elim
          · exact h
        exact ⟨q, hq, Or.inl ⟨hg, Or.inr hqm, hlf q H s2 (by omega)⟩⟩
      · -- at the twin
        have hview : a.rule (col a p (k + 1) p) ((twin p k hm hkm).G.view (col a p (k + 1)) p) =
            fresh a p k := by
          rw [twin_view_m, col_ge p (by omega), col_ge (p + 2) (by omega)]
          unfold fresh
          rw [cview_congr fun u _ hu => col_ne hu]
        rw [hview] at hself hact
        have hck := hn k (by omega)
        have hgk : g' k = (fresh a p k).1 := by rw [hoth k (by omega), col_self]
        have hfin : ∀ q', q' ≠ p → q' ≠ p + 2 → TwinTrap p k q' g' (insert q' H) := fun q' h1 h2 =>
          ⟨by omega, by omega, hlf q' H s2 h2, h1, h2⟩
        have hadj' := twin_adj_m.1 ⟨hqN, hadj⟩
        by_cases hqp : q = p + 2
        · refine ⟨k + 1, canGo_mk (by rw [Host.N]; omega) (twin_adj_m.2 (Or.inl ⟨by omega, by omega⟩)).2
            ?_, Or.inr (hfin _ (by omega) (by omega))⟩
          rw [hview, hact, hqp, col_ge (p + 2) (by omega), col_ge (k + 1) le_rfl]
        · exact ⟨q, hq, Or.inr (hfin q (by omega) hqp)⟩
    · obtain ⟨q', h1, h2⟩ := hS.step hp hq hoth hkeep
      exact ⟨q', h1, Or.inr h2⟩)
    hr (Or.inl ⟨rfl, Or.inl rfl, fun h => by have := hH _ h; omega⟩)
  have hv := huniv (m + 2) (by rw [Host.N]; omega)
  rcases hS with ⟨-, -, h⟩ | ⟨-, -, h, -⟩ <;> exact h hv

/-- **After its visit of `k` the agent asks for an uncoloured node at `k`**, at once or after some moves
between coloured nodes.  Otherwise the adversary leads it from a node before `k` to the twin of `k`. -/
theorem asks_zero {k : ℕ} (hk : k < m) (hw : Walk a m k) (hn : ∀ j < k + 1, (fresh a m j).1 ≠ 0) :
    (fresh a m k).2 = .move 0 ∨ (Exc a m k k ∧
      (a.rule (fresh a m k).1 (cview m (col a m (k + 1)) k 0)).2 = .move 0) := by
  by_contra hno
  rw [not_or, not_and] at hno
  obtain ⟨hno1, hno2⟩ := hno
  obtain ⟨H, hr, hH⟩ := hw (twin m k hm hk)
  have hlf : ∀ q' H, m + 2 ∉ H → q' ≠ m + 2 → m + 2 ∉ (insert q' H : Set ℕ) := fun q' H h1 h2 h => by
    rcases h with h | h
    · exact h2 h.symm
    · exact h1 h
  obtain ⟨p, g, H, hS, -, -, huniv⟩ := trap_at h0 honce hstay (hc (twin m k hm hk).G.world rfl)
    (fun p g H => (m + 2 ∉ H ∧ ((g = col a m k ∧ p = k) ∨
      (g = col a m (k + 1) ∧ (Exc a m k p ∨ p = m)))) ∨ TwinTrap m k p g H) (by
    rintro p g H q hp (⟨s2, ⟨rfl, rfl⟩ | ⟨rfl, hE | rfl⟩⟩ | hS) hq g' hself hoth hkeep
    · -- the first visit of `k`
      obtain ⟨-, -, hact⟩ := id hq
      change (a.rule (col a m p p) ((twin m p hm hk).G.view (col a m p) p)).2 =
        .move (col a m p q) at hact
      rw [Host.rule_fresh _ hk] at hself hact
      have hqp : q < p := by
        by_contra h; rw [col_ge q (by omega)] at hact; exact hno1 hact
      rw [col_lt q hqp] at hact
      exact ⟨q, hq, Or.inl ⟨hlf q H s2 (by omega), Or.inr ⟨eq_col_succ hself hoth,
        Or.inl (.first q hqp hact)⟩⟩⟩
    · -- between coloured nodes
      have hpk := hE.le
      obtain ⟨-, hadj, hact⟩ := id hq
      change (twin m k hm hk).G.Adj p q at hadj
      change (a.rule (col a m (k + 1) p) ((twin m k hm hk).G.view (col a m (k + 1)) p)).2 =
        .move (col a m (k + 1) q) at hact
      have hcp : col a m (k + 1) p = (fresh a m p).1 := col_lt p (by omega)
      have ho := (twin m k hm hk).ho p (by omega)
      have hg : g' = col a m (k + 1) := by
        funext u
        by_cases hu : u = p
        · subst hu; exact hkeep (by rw [hcp]; exact hn u (by omega))
        · exact hoth u hu
      have hact' := hact
      rw [Host.view_in (twin m k hm hk) _ (show p < m by omega), hcp, col_ge (Host.o _ p) (by omega)] at hact'
      by_cases hq0 : k < q
      · rw [col_ge q (by omega)] at hact hact'
        have hpk' : p ≠ k := by rintro rfl; exact hno2 hE hact'
        refine ⟨m, canGo_mk (by rw [Host.N]; omega) ((Host.adj_in _ (by omega)).2
          (Or.inr (twin_o_ne hpk').symm)) (by rw [hact, col_ge m (by omega)]),
          Or.inl ⟨hlf m H s2 (by omega), Or.inr ⟨hg, Or.inr rfl⟩⟩⟩
      · rw [col_lt q (by omega)] at hact'
        have hqp : q ≠ p := by
          rintro rfl
          rcases hadj with h | h <;> exact absurd h.1 (lt_irrefl _)
        exact ⟨q, hq, Or.inl ⟨hlf q H s2 (by omega), Or.inr ⟨hg,
          Or.inl (.next p q hE (by omega) hqp hact')⟩⟩⟩
    · -- at the twin
      obtain ⟨hqN, hadj, hact⟩ := id hq
      change (a.rule (col a p (k + 1) p) ((twin p k hm hk).G.view (col a p (k + 1)) p)).2 =
        .move (col a p (k + 1) q) at hact
      have hview : a.rule (col a p (k + 1) p) ((twin p k hm hk).G.view (col a p (k + 1)) p) =
          fresh a p k := by
        rw [twin_view_m, col_ge p (by omega), col_ge (p + 2) (by omega)]
        unfold fresh
        rw [cview_congr fun u _ hu => col_ne hu]
      rw [hview] at hself hact
      have hck := hn k (by omega)
      have hgk : g' k = (fresh a p k).1 := by rw [hoth k (by omega), col_self]
      have hadj' := twin_adj_m.1 ⟨hqN, hadj⟩
      have hqp : q ≠ p + 2 := by
        rintro rfl; rw [col_ge (p + 2) (by omega)] at hact; exact hno1 hact
      exact ⟨q, hq, Or.inr ⟨by omega, by omega, hlf q H s2 hqp, by omega, hqp⟩⟩
    · obtain ⟨q', h1, h2⟩ := hS.step hp hq hoth hkeep
      exact ⟨q', h1, Or.inr h2⟩)
    hr (Or.inl ⟨fun h => by have := hH _ h; omega, Or.inl ⟨rfl, rfl⟩⟩)
  have hv := huniv (m + 2) (by rw [Host.N]; omega)
  rcases hS with ⟨h, -⟩ | ⟨-, -, h, -⟩ <;> exact h hv

/-- **One more node of the clique**, in every host. -/
theorem walk_succ {k : ℕ} (hk : k + 1 < m) (hw : Walk a m k)
    (hn : ∀ j < k + 1, (fresh a m j).1 ≠ 0) : Walk a m (k + 1) := by
  intro h
  obtain ⟨H, hr, hH⟩ := hw h
  have hvis : ∀ {q H}, q ≤ k + 1 → (∀ v ∈ H, v ≤ k + 1) → ∀ v ∈ (insert q H : Set ℕ), v ≤ k + 1 :=
    fun h1 h2 v hv => by
      rcases hv with rfl | hv
      · exact h1
      · exact h2 v hv
  have hH : ∀ v ∈ H, v ≤ k + 1 := fun v hv => by have := hH v hv; omega
  have hfirst : ∀ q, q < m → q ≠ k → (fresh a m k).2 = .move (col a m k q) →
      h.G.Reach a ⟨q, col a m (k + 1), insert q H⟩ := fun q h1 h2 h3 => by
    obtain ⟨g', hr', hself, hoth, -⟩ := reach_next (q := q) h0 honce hr
      (canGo_mk (by rw [h.N]; omega) ((h.adj_in (by omega)).2 (Or.inl ⟨h1, h2⟩))
        (by rw [h.rule_fresh (by omega)]; exact h3))
    rw [h.rule_fresh (by omega)] at hself
    rwa [eq_col_succ hself hoth] at hr'
  have hnext : ∀ p q H, p ≤ k → q < m → q ≠ p → h.G.Reach a ⟨p, col a m (k + 1), H⟩ →
      (a.rule (fresh a m p).1 (cview m (col a m (k + 1)) p 0)).2 = .move (col a m (k + 1) q) →
      h.G.Reach a ⟨q, col a m (k + 1), insert q H⟩ := fun p q H h1 h2 h3 h4 h5 => by
    have hcp : col a m (k + 1) p = (fresh a m p).1 := col_lt p (by omega)
    have ho := h.ho p (by omega)
    obtain ⟨g', hr', -, hoth, hkeep⟩ := reach_next (q := q) h0 honce h4
      (canGo_mk (by rw [h.N]; omega) ((h.adj_in (by omega)).2 (Or.inl ⟨h2, h3⟩))
        (by rw [h.view_in _ (by omega), hcp, col_ge (h.o p) (by omega)]; exact h5))
    have hg : g' = col a m (k + 1) := by
      funext u
      by_cases hu : u = p
      · subst hu; exact hkeep (by rw [hcp]; exact hn u (by omega))
      · exact hoth u hu
    rwa [hg] at hr'
  rcases asks_zero h0 honce hstay hm hc (by omega) hw hn with h1 | ⟨h1, h2⟩
  · exact ⟨_, hfirst (k + 1) hk (by omega) (by rw [col_ge (k + 1) (by omega)]; exact h1),
      hvis le_rfl hH⟩
  · have key : ∀ p, Exc a m k p → ∃ H, h.G.Reach a ⟨p, col a m (k + 1), H⟩ ∧ ∀ v ∈ H, v ≤ k + 1 := by
      intro p hp
      induction hp with
      | first p hp h' =>
        exact ⟨_, hfirst p (by omega) (by omega) (by rw [col_lt p hp]; exact h'),
          hvis (by omega) hH⟩
      | next p q hp hq hqp h' ih =>
        obtain ⟨H', h3, h4⟩ := ih
        exact ⟨_, hnext p q H' hp.le (by omega) hqp h3 (by rw [col_lt q (by omega)]; exact h'),
          hvis (by omega) h4⟩
    obtain ⟨H', h3, h4⟩ := key k h1
    exact ⟨_, hnext k (k + 1) H' le_rfl hk (by omega) h3
      (by rw [col_ge (k + 1) le_rfl]; exact h2), hvis le_rfl h4⟩

/-- **The agent can be led through the whole clique, and every node of it gets a colour.** -/
theorem walk_all : ∀ k < m, Walk a m k ∧ ∀ j < k + 1, (fresh a m j).1 ≠ 0 := by
  have main : ∀ k < m, Walk a m k ∧ ∀ j < k, (fresh a m j).1 ≠ 0 := by
    intro k
    induction k with
    | zero => intro _; exact ⟨walk_zero h0 m, fun j hj => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := ne_zero_of h0 honce hstay hm hc (by omega) h1 h2 (Or.inl hk)
      have h4 : ∀ j < k + 1, (fresh a m j).1 ≠ 0 := fun j hj => by
        by_cases h : j = k
        · subst h; exact h3
        · exact h2 j (by omega)
      exact ⟨walk_succ h0 honce hstay hm hc hk h1 h4, h4⟩
  intro k hk
  obtain ⟨h1, h2⟩ := main k hk
  refine ⟨h1, fun j hj => ?_⟩
  by_cases h : j = k
  · subst h
    by_cases hj1 : j + 1 < m
    · exact ne_zero_of h0 honce hstay hm hc hk h1 h2 (Or.inl hj1)
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact ne_zero_last h0 honce hstay hm hc (by omega) h1 h2
  · exact h2 j (by omega)

end Main

/-- what the agent does at a leaf -/
theorem leaf_keep {G : NumGraph} {p x c e : ℕ} {g g' : ℕ → ℕ}
    (hv : ∀ z, (z < G.N ∧ G.Adj p z) ↔ z = x) (hx : g x = c)
    (he : (a.rule 0 (([c] : List ℕ) : Multiset ℕ)).1 = e) (hp : g p = 0 ∨ g p = e)
    (hself : g' p = (a.rule (g p) (G.view g p)).1) (hkeep : g p ≠ 0 → g' p = g p) : g' p = e := by
  by_cases h : g p = 0
  · rw [hself, h, view_one G g x hv, hx, he]
  · rw [hkeep h]; exact hp.resolve_left h

/-- **The host of the last step** (the graph of p. 20): the nodes `i` and `j` of the clique have the
leaves `m` and `m + 1`; the other ones are adjacent to `m + 2`. -/
def two (m i j : ℕ) (hm : 3 ≤ m) (hij : i < j) (hj : j < m) : Host m where
  o u := if u = i then m else if u = j then m + 1 else m + 2
  X _ _ := False
  hm := by omega
  ho u hu := by split_ifs <;> omega
  hd v h1 h2 := by
    left
    obtain rfl | rfl | rfl : v = m ∨ v = m + 1 ∨ v = m + 2 := by omega
    · exact ⟨i, by omega, by simp⟩
    · exact ⟨j, hj, by rw [ite_eq_right (by omega)]; simp⟩
    · by_cases h3 : i = 0
      · by_cases h4 : j = 1
        · exact ⟨2, by omega, by rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
        · exact ⟨1, by omega, by rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
      · exact ⟨0, by omega, by rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩

/-- the states of the adversary after the walk through the clique.  `x`, `y` are the two nodes of the
colour `c`, with the leaves `lx`, `ly`; `e` is the colour a leaf gets -/
def TwoInv (a : ViewAgent ℕ) (m c e x y lx ly p : ℕ) (g : ℕ → ℕ) (H : Set ℕ) : Prop :=
  -- no leaf was visited
  (g lx = 0 ∧ g ly = 0 ∧ lx ∉ H ∧ ly ∉ H ∧ p ≠ lx ∧ p ≠ ly) ∨
  -- the agent arrives at the leaf of `x`
  (p = lx ∧ g lx = 0 ∧ g ly = 0 ∧ ly ∉ H) ∨
  ((a.rule 0 (([c] : List ℕ) : Multiset ℕ)).2 = .move c ∧ g lx = e ∧
    -- the leaf of `x` was visited, that of `y` not
    ((g ly = 0 ∧ ly ∉ H ∧ p ≠ y ∧ p ≠ ly) ∨
    -- the agent went from `x` to `y`, or on to the leaf of `y`, or both leaves were visited
    ((a.rule c (cview m g x e)).2 = .move c ∧
      ((g ly = 0 ∧ ly ∉ H ∧ p = y) ∨ (g ly = 0 ∧ p = ly) ∨ (g ly = e ∧ (p = x ∨ p = y))))))

/-- The adversary keeps the states: it leads the agent to `y` only from `x`. -/
theorem TwoInv.step {m c e x y lx ly p q : ℕ} {T : Host m}
    (hx : x < m) (hy : y < m) (hxy : x ≠ y) (hlx : T.o x = lx) (hly : T.o y = ly) (hl : lx ≠ ly)
    (hux : ∀ z, (z < T.G.N ∧ T.G.Adj lx z) ↔ z = x) (huy : ∀ z, (z < T.G.N ∧ T.G.Adj ly z) ↔ z = y)
    (he : (a.rule 0 (([c] : List ℕ) : Multiset ℕ)).1 = e)
    {g g' : ℕ → ℕ} {H : Set ℕ} (hgx : g x = c) (hgy : g y = c) (hnz : ∀ u < m, g u ≠ 0)
    (hpN : p < T.G.N) (hS : TwoInv a m c e x y lx ly p g H) (hq : T.G.CanGo a ⟨p, g, H⟩ q)
    (hself : g' p = (a.rule (g p) (T.G.view g p)).1) (hoth : ∀ u, u ≠ p → g' u = g u)
    (hkeep : g p ≠ 0 → g' p = g p) :
    ∃ q', T.G.CanGo a ⟨p, g, H⟩ q' ∧ (TwoInv a m c e x y lx ly q' g' (insert q' H) ∨
      TwoInv a m c e y x ly lx q' g' (insert q' H)) := by
  have hox := T.ho x hx
  have hoy := T.ho y hy
  obtain ⟨hqN, hadj, hact⟩ := id hq
  change T.G.Adj p q at hadj
  change (a.rule (g p) (T.G.view g p)).2 = .move (g q) at hact
  change q < T.G.N at hqN
  have hins : ∀ {l q' : ℕ}, l ∉ H → q' ≠ l → l ∉ (insert q' H : Set ℕ) := fun h1 h2 h => by
    rcases h with h | h
    · exact h2 h.symm
    · exact h1 h
  have hgu : ∀ u < m, g' u = g u := fun u hu => by
    by_cases h : u = p
    · subst h; exact hkeep (hnz u hu)
    · exact hoth u h
  have hview' : ∀ u, cview m g' u e = cview m g u e := fun u => cview_congr fun v hv _ => hgu v hv
  have hqp : q ≠ p := by
    rintro rfl; rcases hadj with h | h <;> exact absurd h.1 (lt_irrefl _)
  -- the only neighbour of a leaf
  have hpx : q = lx → p = x := fun h => (hux p).1 ⟨hpN, Or.symm (h ▸ hadj)⟩
  have hpy : q = ly → p = y := fun h => (huy p).1 ⟨hpN, Or.symm (h ▸ hadj)⟩
  have hqx : p = lx → q = x := fun h => (hux q).1 ⟨hqN, h ▸ hadj⟩
  have hqy : p = ly → q = y := fun h => (huy q).1 ⟨hqN, h ▸ hadj⟩
  have hmove : ∀ u < m, u ≠ p → (p < m ∨ T.o u = p) → g u = g q → T.G.CanGo a ⟨p, g, H⟩ u :=
    fun u h1 h2 h3 h4 => canGo_mk (by rw [T.N]; omega) (by
      by_cases h : p < m
      · exact (T.adj_in h).2 (Or.inl ⟨h1, h2⟩)
      · exact (T.adj_out (by omega) h1).2 (h3.resolve_left h)) (by rw [h4]; exact hact)
  rcases hS with ⟨s1, s2, s3, s4, s5, s6⟩ | ⟨s1, s2, s3, s4⟩ | ⟨M, s1, ⟨s2, s3, s4, s5⟩ | ⟨L, hS⟩⟩
  · have e1 := (hoth lx (Ne.symm s5)).trans s1
    have e2 := (hoth ly (Ne.symm s6)).trans s2
    refine ⟨q, hq, ?_⟩
    by_cases h1 : q = lx
    · exact Or.inl (Or.inr (Or.inl ⟨h1, e1, e2, hins s4 (by omega)⟩))
    · by_cases h2 : q = ly
      · exact Or.inr (Or.inr (Or.inl ⟨h2, e2, e1, hins s3 h1⟩))
      · exact Or.inl (Or.inl ⟨e1, e2, hins s3 h1, hins s4 h2, h1, h2⟩)
  · have h1 := hqx s1
    have e2 := (hoth ly (by omega)).trans s3
    have hM : (a.rule 0 (([c] : List ℕ) : Multiset ℕ)).2 = .move c := by
      rw [s1, s2, view_one T.G g x hux, hgx, h1, hgx] at hact; exact hact
    have e1 : g' lx = e := by
      rw [← s1]
      exact leaf_keep (x := x) (by rw [s1]; exact hux) hgx he (Or.inl (by rw [s1]; exact s2)) hself hkeep
    exact ⟨q, hq, Or.inl (Or.inr (Or.inr ⟨hM, e1, Or.inl ⟨e2, hins s4 (by omega), by omega,
      by omega⟩⟩))⟩
  · have e2 := (hoth ly (Ne.symm s5)).trans s2
    have e1 : g' lx = e := by
      by_cases h : p = lx
      · rw [← h]
        exact leaf_keep (x := x) (by rw [h]; exact hux) hgx he (Or.inr (by rw [h]; exact s1)) hself hkeep
      · exact (hoth lx (Ne.symm h)).trans s1
    have hqly : q ≠ ly := fun h => s4 (hpy h)
    by_cases h1 : q = y
    · by_cases h2 : p = x
      · refine ⟨q, hq, Or.inl (Or.inr (Or.inr ⟨M, e1, Or.inr ⟨?_, Or.inl ⟨e2, hins s3 hqly, h1⟩⟩⟩))⟩
        rw [h2, T.view_in g hx, hlx, s1, hgx, h1, hgy] at hact
        rw [hview']; exact hact
      · refine ⟨x, hmove x hx (Ne.symm h2) (Or.inl ?_) (by rw [h1, hgx, hgy]),
          Or.inl (Or.inr (Or.inr ⟨M, e1, Or.inl ⟨e2, hins s3 (by omega), hxy, by omega⟩⟩))⟩
        by_contra h
        have := (T.adj_out (by omega) hy).1 (h1 ▸ hadj)
        omega
    · exact ⟨q, hq, Or.inl (Or.inr (Or.inr ⟨M, e1, Or.inl ⟨e2, hins s3 hqly, h1, hqly⟩⟩))⟩
  · have L' : (a.rule c (cview m g' x e)).2 = .move c := by rw [hview']; exact L
    have hsw : cview m g y e = cview m g x e := cview_swap hy hx (hgy.trans hgx.symm)
    rcases hS with ⟨s2, s3, s4⟩ | ⟨s2, s4⟩ | ⟨s2, s4⟩
    · have e1 := (hoth lx (by omega)).trans s1
      have e2 := (hoth ly (by omega)).trans s2
      refine ⟨q, hq, Or.inl (Or.inr (Or.inr ⟨M, e1, ?_⟩))⟩
      by_cases h : q = ly
      · exact Or.inr ⟨L', Or.inr (Or.inl ⟨e2, h⟩)⟩
      · exact Or.inl ⟨e2, hins s3 h, by omega, h⟩
    · have e1 := (hoth lx (by omega)).trans s1
      have e2 : g' ly = e := by
        rw [← s4]
        exact leaf_keep (x := y) (by rw [s4]; exact huy) hgy he (Or.inl (by rw [s4]; exact s2)) hself hkeep
      exact ⟨q, hq, Or.inl (Or.inr (Or.inr ⟨M, e1, Or.inr ⟨L', Or.inr (Or.inr ⟨e2,
        Or.inr (hqy s4)⟩)⟩⟩))⟩
    · have hpm : p < m := by omega
      have e1 := (hoth lx (by omega)).trans s1
      have e2 := (hoth ly (by omega)).trans s2
      have hfin : ∀ q', (q' = x ∨ q' = y) → TwoInv a m c e x y lx ly q' g' (insert q' H) :=
        fun q' h => Or.inr (Or.inr ⟨M, e1, Or.inr ⟨L', Or.inr (Or.inr ⟨e2, h⟩)⟩⟩)
      have hgq : g q = c := by
        rcases s4 with rfl | rfl
        · rw [T.view_in g hx, hlx, s1, hgx, L] at hact; injection hact with h; exact h.symm
        · rw [T.view_in g hy, hly, s2, hgy, hsw, L] at hact; injection hact with h; exact h.symm
      rcases s4 with h | h
      · exact ⟨y, hmove y hy (by omega) (Or.inl hpm) (by rw [hgq, hgy]), Or.inl (hfin y (Or.inr rfl))⟩
      · exact ⟨x, hmove x hx (by omega) (Or.inl hpm) (by rw [hgq, hgx]), Or.inl (hfin x (Or.inl rfl))⟩

/-- In these states the agent has not explored the graph with a stop. -/
theorem TwoInv.no_end {m c e x y lx ly p : ℕ} {T : Host m}
    (hx : x < m) (hy : y < m) (hlx : T.o x = lx) (hly : T.o y = ly)
    (huy : ∀ z, (z < T.G.N ∧ T.G.Adj ly z) ↔ z = y)
    {g : ℕ → ℕ} {H : Set ℕ} (hgx : g x = c) (hgy : g y = c)
    (hS : TwoInv a m c e x y lx ly p g H) (hstop : (a.rule (g p) (T.G.view g p)).2 = .stop)
    (hv : ∀ v < T.G.N, v ∈ H) : False := by
  have hvl : ly ∈ H := hv ly (by have := T.ho y hy; rw [T.N]; omega)
  rcases hS with ⟨-, -, -, h, -⟩ | ⟨-, -, -, h⟩ | ⟨M, s1, ⟨-, h, -⟩ | ⟨L, ⟨-, h, -⟩ | ⟨s2, rfl⟩ | ⟨s2, h⟩⟩⟩
  · exact h hvl
  · exact h hvl
  · exact h hvl
  · exact h hvl
  · rw [s2, view_one T.G g y huy, hgy, M] at hstop; cases hstop
  · rcases h with rfl | rfl
    · rw [T.view_in g hx, hlx, s1, hgx, L] at hstop; cases hstop
    · rw [T.view_in g hy, hly, s2, hgy, cview_swap hy hx (hgy.trans hgx.symm), L] at hstop
      cases hstop

/-- **No colour is given twice in the clique** (`m ≥ 3`, that is `n ≥ 6`; p. 20). -/
theorem fresh_inj (h0 : a.init = 0) (honce : a.Once) (hstay : NeverStays a) {m : ℕ} (hm : 3 ≤ m)
    (hc : CorrectAt a (m + 3)) {i j : ℕ} (hij : i < j) (hj : j < m) :
    (fresh a m i).1 ≠ (fresh a m j).1 := by
  intro heq
  obtain ⟨hw, hn⟩ := walk_all h0 honce hstay (by omega) hc (m - 1) (by omega)
  obtain ⟨H, hr, hH⟩ := hw (two m i j hm hij hj)
  have hoi : (two m i j hm hij hj).o i = m := ite_eq_left rfl
  have hoj : (two m i j hm hij hj).o j = m + 1 := by
    show (if j = i then m else if j = j then m + 1 else m + 2) = _
    rw [ite_eq_right (by omega), ite_eq_left rfl]
  have hoo : ∀ u, u ≠ i → u ≠ j → (two m i j hm hij hj).o u = m + 2 := fun u h1 h2 => by
    show (if u = i then m else if u = j then m + 1 else m + 2) = _
    rw [ite_eq_right h1, ite_eq_right h2]
  have hout : ∀ l z, m ≤ l → m ≤ z → ¬ (two m i j hm hij hj).G.Adj l z := fun l z h1 h2 h => by
    rcases (Host.adj _).1 h with ⟨h3, h4 | ⟨h4, h5⟩ | ⟨h4, h5⟩⟩ | ⟨h3, h4 | ⟨h4, h5⟩ | ⟨h4, h5⟩⟩
    · omega
    · omega
    · exact h5
    · omega
    · omega
    · exact h5
  have hcase : ∀ z, (z = i ∧ (two m i j hm hij hj).o z = m) ∨ (z = j ∧ (two m i j hm hij hj).o z = m + 1) ∨
      (z ≠ i ∧ z ≠ j ∧ (two m i j hm hij hj).o z = m + 2) := fun z => by
    by_cases h1 : z = i
    · subst h1; exact Or.inl ⟨rfl, hoi⟩
    · by_cases h2 : z = j
      · subst h2; exact Or.inr (Or.inl ⟨rfl, hoj⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, hoo z h1 h2⟩)
  have hui : ∀ z, (z < (two m i j hm hij hj).G.N ∧ (two m i j hm hij hj).G.Adj m z) ↔ z = i := fun z => by
    by_cases hz : z < m
    · rw [Host.adj_out _ le_rfl hz, Host.N]; have := hcase z; omega
    · exact ⟨fun h => (hout _ _ le_rfl (by omega) h.2).elim, fun h => by omega⟩
  have huj : ∀ z, (z < (two m i j hm hij hj).G.N ∧ (two m i j hm hij hj).G.Adj (m + 1) z) ↔ z = j :=
    fun z => by
      by_cases hz : z < m
      · rw [Host.adj_out _ (by omega) hz, Host.N]; have := hcase z; omega
      · exact ⟨fun h => (hout _ _ (by omega) (by omega) h.2).elim, fun h => by omega⟩
  have hcorr := hc (two m i j hm hij hj).G.world rfl
  generalize two m i j hm hij hj = T at *
  have hnz : ∀ u < m, (fresh a m u).1 ≠ 0 := fun u hu => hn u (by omega)
  obtain ⟨p, g, H, hS, -, hstop, huniv⟩ := trap_at h0 honce hstay hcorr
    (fun p g H => (p = m - 1 ∧ g = col a m (m - 1) ∧ ∀ v ∈ H, v < m) ∨
      ((∀ u < m, g u = (fresh a m u).1) ∧
        (TwoInv a m (fresh a m i).1 (a.rule 0 (([(fresh a m i).1] : List ℕ) : Multiset ℕ)).1
            i j m (m + 1) p g H ∨
          TwoInv a m (fresh a m i).1 (a.rule 0 (([(fresh a m i).1] : List ℕ) : Multiset ℕ)).1
            j i (m + 1) m p g H))) (by
    rintro p g H q hp (⟨rfl, rfl, s1⟩ | ⟨hg, hS⟩) hq g' hself hoth hkeep
    · rw [T.rule_fresh (by omega)] at hself
      have hg' : g' = col a m m := by
        have := eq_col_succ hself hoth
        rwa [show m - 1 + 1 = m by omega] at this
      have hins : ∀ l, m ≤ l → q ≠ l → l ∉ (insert q H : Set ℕ) := fun l h1 h2 h => by
        rcases h with h | h
        · exact h2 h.symm
        · have := s1 l h; omega
      have e1 : g' m = 0 := by rw [hg']; exact col_ge m le_rfl
      have e2 : g' (m + 1) = 0 := by rw [hg']; exact col_ge _ (by omega)
      refine ⟨q, hq, Or.inr ⟨fun u hu => by rw [hg']; exact col_lt u hu, ?_⟩⟩
      by_cases h1 : q = m
      · exact Or.inl (Or.inr (Or.inl ⟨h1, e1, e2, hins _ (by omega) (by omega)⟩))
      · by_cases h2 : q = m + 1
        · exact Or.inr (Or.inr (Or.inl ⟨h2, e2, e1, hins _ le_rfl h1⟩))
        · exact Or.inl (Or.inl ⟨e1, e2, hins _ le_rfl h1, hins _ (by omega) h2, h1, h2⟩)
    · have hnz' : ∀ u < m, g u ≠ 0 := fun u hu => by rw [hg u hu]; exact hnz u hu
      have hg' : ∀ u < m, g' u = (fresh a m u).1 := fun u hu => by
        rw [← hg u hu]
        by_cases h : u = p
        · subst h; exact hkeep (hnz' u hu)
        · exact hoth u h
      have hgi := hg i (by omega)
      have hgj := (hg j hj).trans heq.symm
      rcases hS with hS | hS
      · obtain ⟨q', h1, h2⟩ := hS.step (by omega) hj (by omega) hoi hoj (by omega) hui huj rfl hgi hgj
          hnz' hp hq hself hoth hkeep
        exact ⟨q', h1, Or.inr ⟨hg', h2⟩⟩
      · obtain ⟨q', h1, h2⟩ := hS.step hj (by omega) (by omega) hoj hoi (by omega) huj hui rfl hgj hgi
          hnz' hp hq hself hoth hkeep
        exact ⟨q', h1, Or.inr ⟨hg', h2.symm⟩⟩)
    hr (Or.inl ⟨rfl, rfl, fun v hv => by have := hH v hv; omega⟩)
  rcases hS with ⟨-, -, h⟩ | ⟨hg, hS⟩
  · have := h m (huniv m (by rw [T.N]; omega)); omega
  · have hgi := hg i (by omega)
    have hgj := (hg j hj).trans heq.symm
    rcases hS with hS | hS
    · exact hS.no_end (by omega) hj hoi hoj huj hgi hgj hstop huniv
    · exact hS.no_end hj (by omega) hoj hoi hui hgj hgi hstop huniv

/-! ### Small sizes -/

/-- the cycle `0, 1, 2, 3, 4` -/
def five : Host 2 where
  o u := if u = 0 then 4 else 2
  X u v := v = u + 1
  hm := by omega
  ho u hu := by split_ifs <;> omega
  hd v h1 h2 := by
    obtain rfl | rfl | rfl : v = 2 ∨ v = 3 ∨ v = 4 := by omega
    · exact Or.inl ⟨1, by omega, rfl⟩
    · exact Or.inr ⟨2, by omega, by omega, rfl⟩
    · exact Or.inl ⟨0, by omega, rfl⟩

theorem five_adj {u v : ℕ} (hu : u < 5) (hv : v < 5) : five.G.Adj u v ↔
    v = u + 1 ∨ u = v + 1 ∨ (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) := by
  rw [Host.adj]
  show (_ ∧ (_ ∨ (_ ∧ v = if u = 0 then 4 else 2) ∨ (_ ∧ v = u + 1))) ∨
    (_ ∧ (_ ∨ (_ ∧ u = if v = 0 then 4 else 2) ∨ (_ ∧ u = v + 1))) ↔ _
  split_ifs <;> omega

/-- **`n = 5`**: the two colours differ.  Otherwise the agent walks around the cycle, and the adversary
never leads it back to the start. -/
theorem fresh_five (h0 : a.init = 0) (honce : a.Once) (hstay : NeverStays a) (hc : CorrectAt a 5) :
    (fresh a 2 0).1 ≠ (fresh a 2 1).1 := by
  intro heq
  obtain ⟨hw, hn⟩ := walk_all (m := 2) h0 honce hstay le_rfl hc 1 (by omega)
  have hn0 := hn 0 (by omega)
  have e0 : col a 2 2 0 = (fresh a 2 0).1 := col_lt 0 (by omega)
  have e1 : col a 2 2 1 = (fresh a 2 1).1 := col_lt 1 (by omega)
  have hmove : (fresh a 2 1).2 = .move 0 := by
    rcases asks_zero (m := 2) h0 honce hstay le_rfl hc (by omega) hw hn with h | ⟨h1, h2⟩
    · exact h
    · exfalso
      cases h1 with
      | first _ h _ => omega
      | next p _ hp _ hqp h =>
        obtain rfl : p = 0 := by have := hp.le; omega
        rw [cview_swap (by omega) (show 1 < 2 by omega) (by rw [e0, e1, heq]), heq, h2] at h
        injection h with h
        omega
  have hv : ∀ g : ℕ → ℕ, cview 2 g 1 0 = (([0, g 0] : List ℕ) : Multiset ℕ) := fun g => by
    unfold cview
    rw [show (Finset.range 2).erase 1 = {0} by decide]; rfl
  have hrule : a.rule 0 (([0, (fresh a 2 0).1] : List ℕ) : Multiset ℕ) = fresh a 2 1 := by
    have : col a 2 1 0 = (fresh a 2 0).1 := col_lt 0 (by omega)
    rw [← this, ← hv]; rfl
  obtain ⟨H, hr, -⟩ := hw five
  -- the walk around the cycle
  obtain ⟨g2, hr2, hs2, ho2, -⟩ := reach_next (q := 2) h0 honce hr
    (canGo_mk (by rw [Host.N]; omega) ((five_adj (by omega) (by omega)).2 (by omega))
      (by rw [Host.rule_fresh _ (by omega), hmove, col_ge 2 (by omega)]))
  rw [Host.rule_fresh _ (by omega)] at hs2
  have g20 : g2 0 = (fresh a 2 0).1 := (ho2 0 (by omega)).trans (col_lt 0 (by omega))
  have g22 : g2 2 = 0 := (ho2 2 (by omega)).trans (col_ge 2 (by omega))
  have g23 : g2 3 = 0 := (ho2 3 (by omega)).trans (col_ge 3 (by omega))
  have g24 : g2 4 = 0 := (ho2 4 (by omega)).trans (col_ge 4 (by omega))
  have hN : five.G.N = 5 := rfl
  have r2 : a.rule (g2 2) (five.G.view g2 2) = fresh a 2 1 := by
    rw [view_two five.G g2 3 1 (by omega) fun z => ?_, g22, g23, hs2, ← heq, hrule]
    rw [hN]
    by_cases hz : z < 5
    · rw [five_adj (by omega) hz]; omega
    · omega
  obtain ⟨g3, hr3, hs3, ho3, -⟩ := reach_next (q := 3) h0 honce hr2
    (canGo_mk (by rw [hN]; omega) ((five_adj (by omega) (by omega)).2 (by omega))
      (by rw [r2, hmove, g23]))
  rw [r2] at hs3
  have r3 : a.rule (g3 3) (five.G.view g3 3) = fresh a 2 1 := by
    rw [view_two five.G g3 4 2 (by omega) fun z => ?_, ho3 3 (by omega), ho3 4 (by omega), g23, g24, hs3,
      ← heq, hrule]
    rw [hN]
    by_cases hz : z < 5
    · rw [five_adj (by omega) hz]; omega
    · omega
  obtain ⟨g4, hr4, hs4, ho4, -⟩ := reach_next (q := 4) h0 honce hr3
    (canGo_mk (by rw [hN]; omega) ((five_adj (by omega) (by omega)).2 (by omega))
      (by rw [r3, hmove, ho3 4 (by omega), g24]))
  rw [r3] at hs4
  have h40 := (ho4 0 (by omega)).trans ((ho3 0 (by omega)).trans g20)
  have h41 := (ho4 1 (by omega)).trans ((ho3 1 (by omega)).trans hs2)
  have h42 := (ho4 2 (by omega)).trans hs3
  obtain ⟨p, g, H, ⟨h1, -⟩, h2, -⟩ := trap_at h0 honce hstay (hc five.G.world rfl)
    (fun p g _ => 2 ≤ p ∧ ∀ u < 4, g u = (fresh a 2 0).1) (by
    rintro p g H q hp ⟨s1, s2⟩ hq g' - hoth hkeep
    obtain ⟨hqN, hadj, hact⟩ := id hq
    change q < 5 at hqN
    change p < 5 at hp
    change five.G.Adj p q at hadj
    rw [five_adj hp hqN] at hadj
    have hg' : ∀ u < 4, g' u = (fresh a 2 0).1 := fun u hu => by
      rw [← s2 u hu]
      by_cases h : u = p
      · subst h; exact hkeep (by rw [s2 u hu]; exact hn0)
      · exact hoth u h
    by_cases h : 2 ≤ q
    · exact ⟨q, hq, h, hg'⟩
    · refine ⟨3, canGo_mk (by rw [hN]; omega) ((five_adj hp (by omega)).2 (by omega)) ?_, by omega, hg'⟩
      rw [s2 3 (by omega), ← s2 q (by omega)]; exact hact)
    hr4 ⟨by omega, fun u hu => by
      obtain rfl | rfl | rfl | rfl : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
      · exact h40
      · exact h41.trans heq.symm
      · exact h42.trans heq.symm
      · exact hs4.trans heq.symm⟩
  omega

/-- the clique on four nodes -/
def four : NumGraph where
  N := 4
  E _ _ := True
  pos := by omega
  down _ h _ := ⟨0, h, trivial⟩

/-- **`n = 4`**: the start gets a colour.  Otherwise nothing ever changes on the clique. -/
theorem four_ne (h0 : a.init = 0) (honce : a.Once) (hstay : NeverStays a) (hc : CorrectAt a 4) :
    ∃ x, four.Reach a x ∧ x.col 0 ≠ 0 := by
  have hreach : four.Reach a ⟨0, fun _ => 0, {0}⟩ := by
    have : (⟨0, fun _ => 0, {0}⟩ : NumGraph.St ℕ) = NumGraph.init a := by
      unfold NumGraph.init; rw [h0]
    rw [this]; exact .refl
  have hview : ∀ p < 4, four.view (fun _ => 0) p = (([0, 0, 0] : List ℕ) : Multiset ℕ) := fun p hp => by
    refine view_three four (fun _ => 0) ((p + 1) % 4) ((p + 2) % 4) ((p + 3) % 4) (by omega) (by omega)
      (by omega) fun z => ?_
    have : four.Adj p z ↔ p ≠ z :=
      ⟨fun h => by rcases h with h | h <;> have := h.1 <;> omega,
        fun h => (lt_or_gt_of_ne h).imp (⟨·, trivial⟩) (⟨·, trivial⟩)⟩
    rw [this]; show z < 4 ∧ _ ↔ _; omega
  obtain ⟨q, hq⟩ := NumGraph.must_move hstay (hc four.world rfl) hreach (v := 1)
    (show 1 < 4 by omega) (by simp)
  have hmove : (a.rule 0 (([0, 0, 0] : List ℕ) : Multiset ℕ)).2 = .move 0 := by
    rw [← hview 0 (by omega)]; exact hq.2.2
  by_cases hz : (a.rule 0 (([0, 0, 0] : List ℕ) : Multiset ℕ)).1 = 0
  · obtain ⟨p, g, H, ⟨s, rfl⟩, -, hstop, -⟩ := trap_at h0 honce hstay (hc four.world rfl)
      (fun p g _ => p < 4 ∧ g = fun _ => 0) (by
      rintro p g H q hp ⟨s, rfl⟩ hq g' hself hoth -
      rw [hview p s] at hself
      refine ⟨q, hq, hq.1, funext fun u => ?_⟩
      by_cases h : u = p
      · rw [h, hself]; exact hz
      · exact hoth u h) hreach ⟨by omega, rfl⟩
    rw [hview p s, hmove] at hstop
    cases hstop
  · obtain ⟨g', hr', hself, -, -⟩ := reach_next h0 honce hreach hq
    rw [hview 0 (by omega)] at hself
    exact ⟨_, hr', by show g' 0 ≠ 0; rw [hself]; exact hz⟩

/-- `m` nodes with different colours, none of them `0`, make `m + 1` used colours. -/
theorem lt_used_of_reach {G : NumGraph} {x : NumGraph.St ℕ} (hr : G.Reach a x) {m : ℕ} (hm : m ≤ G.N)
    (hnz : ∀ u < m, x.col u ≠ 0) (hx : ∀ u < m, ∀ v < m, x.col u = x.col v → u = v) :
    m + 1 ≤ used a G.world := by
  obtain ⟨ρ, T, hρ, hT, -⟩ := hr.run
  refine le_trans ?_ (le_csSup ⟨_, usedSet_le a G.world⟩ ⟨ρ, T, hρ, rfl⟩)
  have hcard : (insert 0 ((Finset.range m).image x.col)).card = m + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn, Finset.card_range]
    · intro u hu v hv e
      exact hx u (Finset.mem_range.1 (Finset.mem_coe.1 hu)) v (Finset.mem_range.1 (Finset.mem_coe.1 hv)) e
    · intro h
      obtain ⟨u, hu, e⟩ := Finset.mem_image.1 h
      exact hnz u (Finset.mem_range.1 hu) e
  rw [← hcard, hT]
  refine Finset.card_le_card (Finset.insert_subset_insert _ fun k hk => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hk
  exact Finset.mem_image.2 ⟨(⟨u, (Finset.mem_range.1 hu).trans_le hm⟩ : Fin G.N), Finset.mem_univ _, rfl⟩

/-- the path `0, 1, …, n-1` -/
def pathN (n : ℕ) (hn : 0 < n) : NumGraph :=
  ⟨n, fun u v => v = u + 1, hn, fun v h _ => ⟨v - 1, by omega, by omega⟩⟩

end Lower

/-- **[Bockenhauer2023Inports] Theorem 6** (p. 20), for one rule: if it is correct on all graphs with `n`
nodes, it uses at least `n - 2` colours, `c₀` included, on one of them. -/
theorem exists_used_ge (a : UniformAgent) (n : ℕ) (hn : 1 ≤ n) (h : CorrectAt a.1 n) :
    ∃ w : GraphWorld, w.n = n ∧ n - 2 ≤ used a.1 w := by
  obtain ⟨a, h0, honce, hstay⟩ := a
  change CorrectAt a n at h
  show ∃ w : GraphWorld, w.n = n ∧ n - 2 ≤ used a w
  by_cases h3 : n ≤ 3
  · refine ⟨(pathN n hn).world, rfl, le_trans (by omega) (lt_used_of_reach (m := 0) .refl (Nat.zero_le _)
      (fun u hu => by omega) (fun u hu => by omega))⟩
  by_cases h4 : n = 4
  · subst h4
    obtain ⟨x, hr, hx⟩ := four_ne h0 honce hstay h
    refine ⟨four.world, rfl, lt_used_of_reach (m := 1) hr (show 1 ≤ 4 by omega) (fun u hu => ?_)
      fun u hu v hv _ => by omega⟩
    obtain rfl : u = 0 := by omega
    exact hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hm : 2 ≤ m := by omega
  obtain ⟨hw, hnz⟩ := walk_all h0 honce hstay hm h (m - 1) (by omega)
  have hinj : ∀ i j, i < j → j < m → (fresh a m i).1 ≠ (fresh a m j).1 := fun i j hij hj => by
    by_cases h2 : m = 2
    · subst h2
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      exact fresh_five h0 honce hstay h
    · exact fresh_inj h0 honce hstay (by omega) h hij hj
  obtain ⟨H, hr, hH⟩ := hw (twin m 0 hm (by omega))
  generalize twin m 0 hm (by omega) = T at hr
  obtain ⟨q, hq⟩ := NumGraph.must_move hstay (h T.G.world rfl) hr (v := m) (by rw [T.N]; omega)
    fun h' => by have := hH m h'; omega
  obtain ⟨g', hr', hself, hoth, -⟩ := reach_next h0 honce hr hq
  rw [T.rule_fresh (by omega)] at hself
  have hg := eq_col_succ hself hoth
  have hcol : ∀ u < m, g' u = (fresh a m u).1 := fun u hu => by rw [hg]; exact col_lt u (by omega)
  refine ⟨T.G.world, rfl, le_trans (by omega) (lt_used_of_reach (m := m) hr' (by rw [T.N]; omega)
    (fun u hu => ?_) fun u hu v hv e => ?_)⟩
  · show g' u ≠ 0
    rw [hcol u hu]; exact hnz u (by omega)
  · change g' u = g' v at e
    rw [hcol u hu, hcol v hv] at e
    rcases lt_trichotomy u v with h1 | h1 | h1
    · exact (hinj u v h1 hv e).elim
    · exact h1
    · exact (hinj v u h1 hu e.symm).elim

/-! ## The printed `DFS_n` fails -/

/-- the path on five nodes, started at an end -/
noncomputable def path5 : GraphWorld := (pathN 5 (by omega)).world

theorem pathN_adj {n : ℕ} {hn : 0 < n} {u v : ℕ} : (pathN n hn).Adj u v ↔ v = u + 1 ∨ u = v + 1 := by
  show (u < v ∧ v = u + 1) ∨ (v < u ∧ u = v + 1) ↔ _
  omega

/-- **The printed `DFS_n` is not correct for `n = 5`**: on the path `0, …, 4` started at `0` the nodes get
the colours `1, 2, 3, 1, 1`, the agent goes back from `4` to `3`, and it stops there: `3` has colour `1`
and Rule 3 asks for a colour above `1`. -/
theorem printed_fails : ¬ (dfsN false 3).1.ExploresReturn path5 := by
  intro h
  have h0 : (dfsN false 3).1.init = 0 := rfl
  have honce := (dfsN false 3).2.2.1
  have hstay := (dfsN false 3).2.2.2
  have hN : (pathN 5 (by omega)).N = 5 := rfl
  have hr : ∀ c M, (dfsN false 3).1.rule c M = dfsNRule false 3 c M := fun _ _ => rfl
  have sp1 : sp (([3, 0] : List ℕ) : Multiset ℕ) = 1 :=
    (Nat.find_eq_iff _).2 ⟨⟨le_rfl, by simp⟩, fun j hj h => by omega⟩
  have r0 : (dfsN false 3).1.rule 0 (([0] : List ℕ) : Multiset ℕ) = (1, .move 0) := by
    rw [hr]
    simp [dfsNRule, dfsRule]
  have r1 : (dfsN false 3).1.rule 0 (([1, 0] : List ℕ) : Multiset ℕ) = (2, .move 0) := by
    rw [hr]
    simp [dfsNRule, dfsRule]
  have r2 : (dfsN false 3).1.rule 0 (([2, 0] : List ℕ) : Multiset ℕ) = (3, .move 0) := by
    rw [hr]
    simp [dfsNRule, dfsRule]
  have r3 : (dfsN false 3).1.rule 0 (([3, 0] : List ℕ) : Multiset ℕ) = (1, .move 0) := by
    rw [hr]
    simp only [dfsNRule, sp1]; simp
  have r4 : (dfsN false 3).1.rule 0 (([1] : List ℕ) : Multiset ℕ) = (1, .move 1) := by
    rw [hr]
    simp [dfsNRule, dfsRule]
  have r5 : ((dfsN false 3).1.rule 1 (([3, 1] : List ℕ) : Multiset ℕ)).2 = .stop := by
    rw [hr]
    simp [dfsNRule]
  change (dfsN false 3).1.ExploresReturn (pathN 5 (by omega)).world at h
  generalize (dfsN false 3).1 = a at *
  have hreach : (pathN 5 (by omega)).Reach a ⟨0, fun _ => 0, {0}⟩ := by
    have : (⟨0, fun _ => 0, {0}⟩ : NumGraph.St ℕ) = NumGraph.init a := by
      unfold NumGraph.init; rw [h0]
    rw [this]; exact .refl
  have v0 : ∀ g : ℕ → ℕ, (pathN 5 (by omega)).view g 0 = (([g 1] : List ℕ) : Multiset ℕ) := fun g =>
    view_one _ g 1 fun z => by rw [pathN_adj, hN]; omega
  have v4 : ∀ g : ℕ → ℕ, (pathN 5 (by omega)).view g 4 = (([g 3] : List ℕ) : Multiset ℕ) := fun g =>
    view_one _ g 3 fun z => by rw [pathN_adj, hN]; omega
  have vm : ∀ (g : ℕ → ℕ) (k : ℕ), k < 3 →
      (pathN 5 (by omega)).view g (k + 1) = (([g k, g (k + 2)] : List ℕ) : Multiset ℕ) := fun g k hk =>
    view_two _ g k (k + 2) (by omega) fun z => by rw [pathN_adj, hN]; omega
  have go : ∀ {p q : ℕ} {g : ℕ → ℕ} {H : Set ℕ} {x : ℕ × ViewAct ℕ}, q < 5 → (q = p + 1 ∨ p = q + 1) →
      (pathN 5 (by omega)).Reach a ⟨p, g, H⟩ → a.rule (g p) ((pathN 5 (by omega)).view g p) = x →
      x.2 = .move (g q) → ∃ g' H', (pathN 5 (by omega)).Reach a ⟨q, g', H'⟩ ∧ g' p = x.1 ∧
        ∀ u, u ≠ p → g' u = g u := by
    intro p q g H x h1 h2 h3 h4 h5
    obtain ⟨g', h6, h7, h8, -⟩ := reach_next (q := q) h0 honce h3
      (canGo_mk h1 (pathN_adj.2 h2) (by rw [h4]; exact h5))
    exact ⟨g', _, h6, h7.trans (by rw [h4]), h8⟩
  obtain ⟨g1, H1, c1, a1, b1⟩ := go (q := 1) (x := (1, .move 0)) (by omega) (by omega) hreach (by rw [v0]; exact r0) rfl
  obtain ⟨g2, H2, c2, a2, b2⟩ := go (q := 2) (x := (2, .move 0)) (by omega) (by omega) c1
    (by rw [vm g1 0 (by omega), a1, b1 1 (by omega), b1 (0 + 2) (by omega)]; exact r1)
    (by rw [b1 2 (by omega)])
  obtain ⟨g3, H3, c3, a3, b3⟩ := go (q := 3) (x := (3, .move 0)) (by omega) (by omega) c2
    (by rw [vm g2 1 (by omega), a2, b2 2 (by omega), b2 (1 + 2) (by omega), b1 2 (by omega),
          b1 (1 + 2) (by omega)]; exact r2)
    (by rw [b2 3 (by omega), b1 3 (by omega)])
  have z3 : g3 3 = 0 := by rw [b3 3 (by omega), b2 3 (by omega), b1 3 (by omega)]
  have z4 : g3 4 = 0 := by rw [b3 4 (by omega), b2 4 (by omega), b1 4 (by omega)]
  obtain ⟨g4, H4, c4, a4, b4⟩ := go (q := 4) (x := (1, .move 0)) (by omega) (by omega) c3
    (by rw [vm g3 2 (by omega), a3, z3, show g3 (2 + 2) = 0 from z4]; exact r3) (by rw [z4])
  obtain ⟨g5, H5, c5, a5, b5⟩ := go (q := 3) (x := (1, .move 1)) (by omega) (by omega) c4
    (by rw [v4, a4, b4 4 (by omega), z4]; exact r4) (by rw [a4])
  have hstop : (a.rule (g5 3) ((pathN 5 (by omega)).view g5 3)).2 = .stop := by
    rw [vm g5 2 (by omega), show g5 (2 + 2) = 1 from a5, b5 3 (by omega), a4, b5 2 (by omega),
      b4 2 (by omega), a3]
    exact r5
  obtain ⟨y, rfl, h1, -⟩ := NumGraph.finish hstay h (fun y => y = ⟨3, g5, H5⟩)
    (fun y _ hy hq => by
      subst hy
      obtain ⟨q, -, -, hq⟩ := hq
      change (a.rule (g5 3) ((pathN 5 (by omega)).view g5 3)).2 = _ at hq
      rw [hstop] at hq; cases hq) c5 rfl
  exact absurd h1 (by show ¬ (3 = 0); omega)

/-! ## The star, which needs two colours only -/

/-- the star with four leaves, from its centre -/
noncomputable def star5 : GraphWorld :=
  (⟨5, fun u _ => u = 0, by omega, fun v h _ => ⟨0, h, rfl⟩⟩ : NumGraph).world

theorem star5_adj (u v : Fin star5.n) :
    star5.G.Adj u v ↔ (u = star5.start ∧ v ≠ star5.start) ∨ (u ≠ star5.start ∧ v = star5.start) := by
  have h : ∀ x : Fin star5.n, x = star5.start ↔ x.1 = 0 := fun x => Fin.ext_iff
  rw [ne_eq, ne_eq, h, h]
  show (u.1 < v.1 ∧ u.1 = 0) ∨ (v.1 < u.1 ∧ v.1 = 0) ↔ _
  omega

/-- From the centre the two-colour agent visits the uncoloured leaves one by one. -/
theorem star_center : ∀ r (c : ViewAgent.Conf ℕ star5), c.pos = star5.start → (∀ v, c.col v ≤ 1) →
    (∃ v, v ≠ star5.start ∧ c.col v = 0) ∨ c.col star5.start ≠ 0 →
    (Finset.univ.filter fun v => v ≠ star5.start ∧ c.col v = 0).card ≤ r →
    Safe starAgent.1 star5 1 c := by
  intro r
  induction r with
  | zero =>
    intro c hp hc hor hr
    have hno : ∀ v, v ≠ star5.start → c.col v ≠ 0 := fun v h1 h2 => by
      have : 0 < (Finset.univ.filter fun v => v ≠ star5.start ∧ c.col v = 0).card :=
        Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩
      omega
    have h0 : 0 ∉ ViewAgent.nbrs c := fun h => by
      obtain ⟨u, hu, hcu⟩ := ViewAgent.mem_nbrs.1 h
      rw [hp, star5_adj] at hu
      exact hno u (by tauto) hcu
    have hs : c.col star5.start ≠ 0 := hor.resolve_left fun ⟨v, h1, h2⟩ => hno v h1 h2
    refine safe_stop hc ?_ hp fun v => ?_
    · show (starRule (c.col c.pos) (ViewAgent.nbrs c)).2 = _
      rw [hp]; simp [starRule, h0, hs]
    · by_cases h : v = star5.start
      · rw [h]; exact hs
      · exact hno v h
  | succ r ih =>
    intro c hp hc hor hr
    by_cases hex : ∃ v, v ≠ star5.start ∧ c.col v = 0
    · obtain ⟨v, hv1, hv2⟩ := hex
      have h0 : 0 ∈ ViewAgent.nbrs c :=
        ViewAgent.mem_nbrs.2 ⟨v, by rw [hp, star5_adj]; exact Or.inl ⟨rfl, hv1⟩, hv2⟩
      refine safe_move (m := 1) (d := 0) hc ?_ h0 fun u hu hcu => ?_
      · show starRule (c.col c.pos) (ViewAgent.nbrs c) = _
        have := hc c.pos
        have : c.col c.pos = 0 ∨ c.col c.pos = 1 := by omega
        rcases this with h | h <;> simp [starRule, h0, h]
      · rw [hp, star5_adj] at hu
        have hus : u ≠ star5.start := by tauto
        rw [hp]
        -- at the leaf `u`
        have e1 : Function.update c.col star5.start 1 star5.start = 1 := Function.update_self _ _ _
        have e2 : ∀ x, x ≠ star5.start → Function.update c.col star5.start 1 x = c.col x :=
          fun x hx => Function.update_of_ne hx _ _
        have hc1 : ∀ x, Function.update c.col star5.start 1 x ≤ 1 := fun x => by
          by_cases h : x = star5.start
          · rw [h, e1]
          · rw [e2 x h]; exact hc x
        generalize Function.update c.col star5.start 1 = g at *
        have hnb : ∀ x, star5.G.Adj u x → x = star5.start := fun x hx => by
          rw [star5_adj] at hx; tauto
        have h1 : 1 ∈ ViewAgent.nbrs (⟨u, g⟩ : ViewAgent.Conf ℕ star5) :=
          ViewAgent.mem_nbrs.2 ⟨star5.start, (star5_adj _ _).2 (Or.inr ⟨hus, rfl⟩), e1⟩
        have h2 : 0 ∉ ViewAgent.nbrs (⟨u, g⟩ : ViewAgent.Conf ℕ star5) := fun h => by
          obtain ⟨x, hx, hgx⟩ := ViewAgent.mem_nbrs.1 h
          rw [hnb x hx] at hgx
          change g star5.start = 0 at hgx
          omega
        refine safe_move (m := 1) (d := 1) hc1 ?_ h1 fun x hx _ => ?_
        · show starRule (g u) (ViewAgent.nbrs (⟨u, g⟩ : ViewAgent.Conf ℕ star5)) = _
          rw [e2 u hus, hcu]; simp [starRule, h2]
        · obtain rfl := hnb x hx
          have e3 : Function.update g u 1 u = 1 := Function.update_self _ _ _
          have e4 : ∀ x, x ≠ u → Function.update g u 1 x = g x := fun x hx =>
            Function.update_of_ne hx _ _
          refine ih _ rfl (fun x => ?_) (Or.inr ?_) ?_
          · show Function.update g u 1 x ≤ 1
            by_cases h : x = u
            · rw [h, e3]
            · rw [e4 x h]; exact hc1 x
          · show Function.update g u 1 star5.start ≠ 0
            rw [e4 _ (Ne.symm hus), e1]; omega
          · refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hr)
            refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun h => ?_⟩
            · obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 hx
              change Function.update g u 1 x = 0 at h4
              by_cases h : x = u
              · rw [h, e3] at h4; omega
              · rw [e4 x h, e2 x h3] at h4
                exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, h4⟩
            · have h3 : u ∈ Finset.univ.filter fun v => v ≠ star5.start ∧ c.col v = 0 :=
                Finset.mem_filter.2 ⟨Finset.mem_univ u, hus, hcu⟩
              rw [← h] at h3
              have h4 : Function.update g u 1 u = 0 := (Finset.mem_filter.1 h3).2.2
              omega
    · refine ih c hp hc hor ?_
      rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun v _ h => hex ⟨v, h⟩)]
      exact Nat.zero_le _

/-- the two-colour agent is correct on the star -/
theorem star_explores : starAgent.1.ExploresReturn star5 :=
  (star_center 5 _ rfl (fun _ => Nat.zero_le _)
    (Or.inl ⟨(⟨1, by show 1 < 5; omega⟩ : Fin 5), fun h => absurd (congrArg Fin.val h) (by
      show ¬ (1 = 0); omega), rfl⟩)
    ((Finset.card_le_univ _).trans (Fintype.card_fin _).le)).explores rfl

/-! ## The model -/

/-- **An algorithm that is told `n`**: one rule for every size, and the least size it is written for. -/
structure SizedAgent where
  /-- the least size the algorithm is written for -/
  least : ℕ
  /-- the rule for each size -/
  rule : ℕ → UniformAgent

end OnceKnownN

open OnceKnownN

/-- **The model of the variant `once-known-n`** (see the module docstring).  `colours` is the junk value
`0` when the numbers of colours are unbounded over the instances; the rows read `coloursAt`. -/
noncomputable def model_once_known_n : Model where
  assumptions := [("colouring", "uniform"), ("direction", "undirected"), ("dynamics", "static"),
    ("knowledge", "exact-n"), ("memory", "oblivious"), ("ports", "none"), ("recolouring", "once"),
    ("termination", "return"), ("view", "neighbours")]
  World := GraphWorld
  Algo := SizedAgent
  goal a w := (a.rule w.n).1.ExploresReturn w
  Solves a w := (a.rule w.n).1.ExploresReturn w
  admits a w := a.least ≤ w.n
  team _ := 1
  size w := w.n
  edges w := w.m
  degree w := w.G.maxDegree
  agents _ := 1
  colours a := sSup (Set.range fun w : GraphWorld => used (a.rule w.n).1 w)
  coloursAt a w := used (a.rule w.n).1 w
  bits _ _ := 0
  time a w := sSup (runLengths (a.rule w.n).1 w)
  timeBounded a w := ∃ B, (a.rule w.n).1.RunsWithin w B
  diameter w := w.D

theorem model_once_known_n_assumptions : model_once_known_n.assumptions = Claims.exploration_recolourable.assumptions_once_known_n := rfl

namespace OnceKnownN

/-- **`DFS_n`**, repaired, for all sizes from `5` on -/
noncomputable def dfsNAll : SizedAgent := ⟨5, fun n => dfsN true (n - 2)⟩

/-- the printed `DFS_n` -/
noncomputable def dfsNPrinted : SizedAgent := ⟨5, fun n => dfsN false (n - 2)⟩

/-- the agent with two colours, for every size -/
def star : SizedAgent := ⟨0, fun _ => starAgent⟩

/-- an admitted instance and its solver -/
theorem path5_solved : model_once_known_n.admits dfsNAll path5 ∧ model_once_known_n.Solves dfsNAll path5 :=
  ⟨le_refl 5, (dfsN_correct (n := 5) le_rfl path5 rfl).1⟩

/-- **An algorithm that fails on an admitted instance**: the printed `DFS_n`. -/
theorem path5_printed_fails :
    model_once_known_n.admits dfsNPrinted path5 ∧ ¬ model_once_known_n.Solves dfsNPrinted path5 :=
  ⟨le_refl 5, printed_fails⟩

/-- the two-colour agent has `colours ≤ 2`, a true supremum and not the junk value -/
theorem star_colours_le_two : model_once_known_n.colours star ≤ 2 :=
  csSup_le ⟨_, star5, rfl⟩ (by rintro k ⟨w, rfl⟩; exact star_used_le w)

/-- **`colours` is the junk value `0` for an algorithm that is correct on all graphs from some size on**:
its numbers of colours are unbounded. -/
theorem colours_eq_zero (a : SizedAgent)
    (h : ∀ w, model_once_known_n.admits a w → model_once_known_n.Solves a w) :
    model_once_known_n.colours a = 0 := by
  refine Nat.sSup_of_not_bddAbove ?_
  rintro ⟨B, hB⟩
  obtain ⟨w, hw, h1⟩ := exists_used_ge (a.rule (a.least + B + 3)) (a.least + B + 3) (by omega)
    fun w hw => by
      have := h w (show a.least ≤ w.n by omega)
      change (a.rule w.n).1.ExploresReturn w at this
      rwa [hw] at this
  have h2 := hB ⟨w, rfl⟩
  simp only [hw] at h2
  omega

end OnceKnownN

/-! ## The rows -/

/-- **[Bockenhauer2023Inports] Theorem 5** (p. 17): for every `n ≥ 5` the repaired `DFS_n` is correct on
every graph with `n` nodes and uses at most `n - 1` colours there, `c₀` included. -/
theorem Bockenhauer2023Inports_thm5_at_model (w : model_once_known_n.World)
    (hw : 5 ≤ model_once_known_n.size w) :
    model_once_known_n.admits dfsNAll w ∧ model_once_known_n.Solves dfsNAll w ∧
      model_once_known_n.coloursAt dfsNAll w ≤ model_once_known_n.size w - 1 :=
  ⟨hw, dfsN_correct hw w rfl⟩

/-- **[Bockenhauer2023Inports] Theorem 6** (p. 20): an algorithm that is correct on all graphs with `n`
nodes uses at least `n - 2` colours, `c₀` included, on one of them. -/
theorem Bockenhauer2023Inports_thm6_at_model (a : model_once_known_n.Algo) (n : ℕ) (hn : 1 ≤ n)
    (h : ∀ w, model_once_known_n.size w = n → model_once_known_n.Solves a w) :
    ∃ w, model_once_known_n.size w = n ∧ n - 2 ≤ model_once_known_n.coloursAt a w := by
  obtain ⟨w, hw, h1⟩ := exists_used_ge (a.rule n) n hn fun w hw => by
    have := h w hw
    change (a.rule w.n).1.ExploresReturn w at this
    rwa [hw] at this
  refine ⟨w, hw, ?_⟩
  show n - 2 ≤ used (a.rule w.n).1 w
  rw [hw]; exact h1

/-- **Row `obligation_Bockenhauer2023Inports_once_known_n_0`** ([Bockenhauer2023Inports] Theorem 5): the
repaired `DFS_n`, written for all sizes from `5` on. -/
theorem Bockenhauer2023Inports_once_known_n_0_at_model :
    Claims.exploration_recolourable.obligation_Bockenhauer2023Inports_once_known_n_0
      model_once_known_n model_once_known_n_assumptions :=
  ⟨dfsNAll, 0, ⟨path5, le_refl 5, trivial⟩,
    fun w hw => (Bockenhauer2023Inports_thm5_at_model w hw.1).2.2, fun _ _ => rfl, trivial,
    fun w hw => (Bockenhauer2023Inports_thm5_at_model w hw.1).2.1⟩

/-- **Row `obligation_optimal_memory_once_known_n`**: the same algorithm, zero bits. -/
theorem optimal_memory_once_known_n_at_model :
    Claims.exploration_recolourable.obligation_optimal_memory_once_known_n
      model_once_known_n model_once_known_n_assumptions :=
  Bockenhauer2023Inports_once_known_n_0_at_model

/-- **Preview row `obligation_optimal_colours_once_known_n`** (task #58): Theorem 5 for every `n ≥ 5` and
Theorem 6 for every `n ≥ 3`. -/
theorem optimal_colours_once_known_n_at_model :
    Previews.exploration_recolourable.obligation_optimal_colours_once_known_n
      model_once_known_n model_once_known_n_assumptions := by
  refine ⟨fun n hn => ⟨dfsNAll, ⟨(pathN n (by omega)).world, rfl⟩, fun w hw => ?_⟩, fun n hn a ha _ =>
    Bockenhauer2023Inports_thm6_at_model a n (by omega) fun w hw => (ha w hw).2⟩
  obtain ⟨h1, h2, h3⟩ := Bockenhauer2023Inports_thm5_at_model w (hw ▸ hn)
  exact ⟨h1, h2, hw ▸ h3, rfl⟩

/-- **The per-instance shape (until 29 Dec 2026) of the generated row `obligation_lb_Bockenhauer2023Inports_once_known_n_0`
is false**: two colours are enough on the star with four leaves from its centre, and `2 < 5 - 2`. -/
theorem lb_Bockenhauer2023Inports_once_known_n_0_false :
    ¬ ∀ (a : model_once_known_n.Algo) (w : model_once_known_n.World),
      model_once_known_n.colours a < model_once_known_n.size w - 2 →
      ¬ model_once_known_n.Solves a w := fun h =>
  h star star5 (lt_of_le_of_lt star_colours_le_two (show 2 < 5 - 2 by omega)) star_explores

/-- **It is also false for the colours used on the instance.** -/
theorem lb_Bockenhauer2023Inports_once_known_n_0_at_false :
    ¬ ∀ (a : model_once_known_n.Algo) (w : model_once_known_n.World),
      model_once_known_n.coloursAt a w < model_once_known_n.size w - 2 →
      ¬ model_once_known_n.Solves a w := fun h =>
  h star star5 (lt_of_le_of_lt (star_used_le star5) (show 2 < 5 - 2 by omega)) star_explores

/-- **Row `obligation_lb_Bockenhauer2023Inports_once_known_n_0`** (uniform shape since 29 Dec 2026): Theorem 6, in the colours used on the instance. -/
theorem lb_Bockenhauer2023Inports_once_known_n_0_at_model :
    Claims.exploration_recolourable.obligation_lb_Bockenhauer2023Inports_once_known_n_0
      model_once_known_n model_once_known_n_assumptions :=
  fun a n hn h => Bockenhauer2023Inports_thm6_at_model a n hn fun w hw => (h w hw).2

/-- **Row `obligation_optimal_colours_once_known_n`**: the statement of the preview. -/
theorem optimal_colours_once_known_n_row_at_model :
    Claims.exploration_recolourable.obligation_optimal_colours_once_known_n
      model_once_known_n model_once_known_n_assumptions :=
  optimal_colours_once_known_n_at_model

end MobilityMatters.Survey.ExplorationRecolourable
