module

public import MobilityMatters.Papers.BlackHoleModel

@[expose] public section

/-!
# Searching for a Black Hole in Arbitrary Networks: Optimal Mobile Agent Protocols

Stefan Dobrev, Paola Flocchini, Giuseppe Prencipe, Nicola Santoro.
*Distributed Computing* 19(1): 1–19, 2006 (PODC 2002).  DOI 10.1007/s00446-006-0154-y.
Read: `papers/Dobrev2006Searching.pdf` (the preprint, 35 pages; the page numbers below are the
preprint's), §§1–3 in full, §§4–5 for the statements.

## The model (§2.1)

A simple 2-connected graph of `n` nodes, anonymous, with a port labelling; a team of
asynchronous agents with distinct identifiers that start at the home base, communicate through
whiteboards accessed in mutual exclusion, see the port labels of their node and, on arrival,
the label of the link at both ends; a black hole that destroys every agent arriving at it,
without trace; the problem is solved when at least one agent survives and all surviving agents
know where the black hole is.  The agents know `n` (and, for the lower bounds of §3, an upper
bound `Δ` on the degrees).  This is the model of `Papers/BlackHoleModel.lean`, which records
how each clause is formalised; the only weakening of the goal (a surviving agent reports one
path to the black hole, rather than the status of every edge) makes the impossibilities
stronger.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| §2.1, the model | `BlackHoleModel.Protocol`, `step`, `run`, `Fair`, `Solved`, `Solves`, `TwoConnected`, `NoLoops`, `MaxDegreeLE` | DEFINED |
| §2.2.1, the cautious walk | — | NOT STATED (a protocol technique; no protocol of the paper is formalised) |
| §2.2.2, p. 6: at least two agents are needed | `BlackHoleModel.one_agent_fails`, `two_agents_needed` | PROVED (on every simple graph with at least three nodes) |
| Lemma 2.1, p. 6: two unexplored nodes ⇒ Bhs not solved | `BlackHoleModel.lemma2_1` | PROVED |
| Lemma 2.2, p. 6: the existence of a black hole cannot be verified | — | NOT STATED (the model always has a black hole) |
| Corollary 2.3, p. 6: a cut vertex other than the home base makes Bhs unsolvable | `corollary2_3` | PROVED |
| Corollary 2.4, p. 6: Bhs is unsolvable if `n` is not known | `corollary2_4` | PROVED (on the 2-connected rings of 3 and 5 nodes; see the remarks) |
| §3.1.1, the adversary: link delays, consistent witness graphs | `BlackHoleModel.run_sim`, `simRel_step`, `run_congr` | PROVED (the principle: an execution reads the network only where the agents go) |
| Observations 3.1–3.3, pp. 8–9 | — | NOT STATED (not used by the proof of Theorem 3.4 as formalised) |
| Theorem 3.4, p. 9, case `3 ≤ Δ ≤ n - 4`: `Δ + 1` agents are needed | `theorem3_4`, `theorem3_4_team`; for any uniquely decoding goal `theorem3_4_by`, for the covering goal `theorem3_4_cover` | PROVED |
| Theorem 3.4, case `n - 4 < Δ < n`: `Δ` agents are needed | — | NOT STATED |
| Lemma 3.5 and Theorem 3.6, pp. 12–13: `Ω(n²)` moves for `Δ + 1` agents | — | NOT STATED (the model has no cost measure; the adversary on the ring of basic cells is not formalised) |
| Theorem 3.7, p. 15: Algorithm Ignorance, `Δ + 1` agents, `O(n²)` moves | — | NOT STATED |
| Theorem 4.1, p. 18: two agents with sense of direction, `O(n²)` | — | NOT STATED |
| Theorem 4.2, p. 20: `Ω(n²)` moves with sense of direction | — | NOT STATED |
| Lemmas 5.1, 5.2 and Theorem 5.3, pp. 22–25: two agents and `Θ(n log n)` moves with a map | — | NOT STATED |

Genuinely proved: §2.2.2 (two agents), Lemma 2.1, Corollary 2.3, Corollary 2.4 (on rings) and
Theorem 3.4 for `3 ≤ Δ ≤ n - 4`.  None has a hypothesis that carries part of the argument.  The
model is not degenerate (`BlackHoleModel.triangle_solves`: two agents solve the triangle).  The
matching upper bound of Theorem 3.4 (Theorem 3.7: `Δ + 1` agents suffice) is not formalised, so
the non-vacuity of the class of Theorem 3.4 is not witnessed in Lean.

## The proof of Theorem 3.4, as formalised

The paper's adversary plays on the *spoked ring* `G'` (an `(n-1)`-node ring whose nodes are all
joined to a central black hole): "The first agent leaving a node via an unexplored link is sent
via the link leading to the Bh."  Then it switches to the graph `G` of Figure 2(b), which keeps the
links to the black hole of `Δ` nodes only and joins the two neighbours of the completed path by
a chord; "while the number of completed nodes is at most `Δ`, `A` sees only a path of degree-3
nodes and therefore behaves the same on `G` and `G'`".

1. **The adversary's play** (`Dec`, `vnet`, `decideG`, `vstep`, `vrun`): the ring is unrolled into
   the integers, and the adversary chooses the port labels while the protocol runs: the port
   through which a node is first entered is `0`; the first other port used at a node leads to
   the black hole; at the home base, the first port used leads to the black hole, the second to
   `1`, the third to `-1`.  The agents are scheduled in turn (a fair schedule).
2. **The invariant** (`Inv`, `inv_vstep`): the completed nodes (those with a port to the black
   hole) form an interval `[cl, ch]` containing the home base; every agent is within one node of
   it; every port through which an agent travels has been decided; and there are at least as
   many lost agents (destroyed, or travelling to the black hole) as completed nodes.
3. **At most `k` completed nodes** (`width_le`), so at most `Δ`; the interval stops growing
   (`exists_hull`), and the decisions have a limit (`dinf`).
4. **The final graph** (`Spoke`, `Spoke.graph`): the ring of `n - 1` nodes, the black hole joined
   to `Δ` consecutive nodes that contain the completed ones, and the chord; it is a simple
   2-connected port-labelled graph of `n` nodes and maximum degree `Δ` (`card_graph`,
   `twoConnected`, `noLoops`, `maxDegree`, `degree_hub`).  The paper needs `Δ ≤ n - 4` exactly
   here: the two ends of the chord are not adjacent on the ring.
5. **Indistinguishability** (`agree`, then `simRel_step`): through every port that an agent uses,
   the spoked line and the final graph lead to corresponding nodes with the same labels; so the
   execution on the final graph (black hole at the hub) is the image of the adversary's play,
   and it never visits the ring node opposite to the home base.
6. **Conclusion** (Lemma 2.1): with the hub and the opposite node unexplored, either the execution
   with the black hole at the hub is never solved, or (`lemma2_1`) a fair execution with the
   black hole at the opposite node is never solved.

## Gaps and remarks on the paper (checked against the PDF)

* The proof of Theorem 3.4 gives `G` only once `Δ` nodes are completed.  If the algorithm never
  completes `Δ` nodes, the paper's argument still needs a graph of the class: the formal proof
  takes `Δ` consecutive nodes containing the completed ones, which always exist since at most
  `k ≤ Δ` nodes are ever completed.  This is a detail the paper leaves implicit.
* The paper's last sentence ("at the moment when there are `Δ` completed nodes there are still at
  least two unexplored nodes and at least one more agent is needed") counts the black hole among
  the unexplored nodes; the formal proof uses the hub and the ring node opposite to the home
  base.
* The paper's statement of Theorem 3.4 speaks of "an `n` node graph `G` with maximum degree `Δ`";
  the graph depends on the algorithm (it is built by the adversary), as in the formal statement.
* Corollary 2.4 is proved in the paper by splitting the black hole of an arbitrary graph into two
  nodes; the formal proof uses rings (the black hole of the 3-node ring replaced by three
  nodes), which suffices for the impossibility and is the argument of [Dobrev2007Ring], Lemma 2.
* No error was found in the statements formalised.

[Dobrev2006Searching]: https://doi.org/10.1007/s00446-006-0154-y
[Dobrev2007Ring]: https://doi.org/10.1007/s00453-006-1232-z
-/

namespace MobilityMatters.Papers.Dobrev2006Searching

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open Classical

noncomputable section

/-! ## The graph of Theorem 3.4

A ring of `m` nodes (the integers `L, …, L + m - 1`, the last one adjacent to the first), a
node `hub` (the black hole) adjacent to the `Δ` ring nodes `J = {L + 1, …, L + Δ}`, and a chord
between the two neighbours `L` and `L + Δ + 1` of `J`: the graph `G` of the proof of
Theorem 3.4 (Figure 2(b)).  The port labels of the nodes of `J` and of the two ends of the
chord are parameters (`hv`, `h0`, `o0`): the adversary fixes them while the protocol plays. -/

/-- The parameters of the graph of Theorem 3.4. -/
structure Spoke (D : ℕ) where
  /-- the number of ring nodes (`n = m + 1`) -/
  m : ℕ
  /-- the maximum degree -/
  Δ : ℕ
  /-- the first node of the window of integers that names the ring nodes -/
  L : ℤ
  /-- the label of the port to the hub (or to the chord) at a ring node other than `0` -/
  hv : ℤ → ℕ
  /-- the label of the port to the hub at the home base `0` -/
  h0 : ℕ
  /-- the label of the port to the node `1` at the home base `0` -/
  o0 : ℕ
  hΔ : 3 ≤ Δ
  hm : Δ + 3 ≤ m
  hD : Δ ≤ D
  hL1 : L + 1 ≤ 0
  hL2 : 0 ≤ L + Δ
  hhv : ∀ x, hv x = 1 ∨ hv x = 2
  h03 : h0 < 3
  o03 : o0 < 3
  ho : h0 ≠ o0

namespace Spoke

variable {D : ℕ} (A : Spoke D)

/-- The ring nodes: the integers of the window `[L, L + m)`. -/
abbrev Win := {x : ℤ // x ∈ Finset.Ico A.L (A.L + A.m)}

/-- An integer is in the window. -/
def InWin (x : ℤ) : Prop := A.L ≤ x ∧ x < A.L + A.m

/-- The nodes of `J` and the two ends of the chord: the nodes of degree three. -/
def inJF (x : ℤ) : Prop := A.L ≤ x ∧ x ≤ A.L + A.Δ + 1

/-- The nodes of `J`, adjacent to the hub. -/
def inJ (x : ℤ) : Prop := A.L + 1 ≤ x ∧ x ≤ A.L + A.Δ

/-- The label of the port to the previous ring node. -/
def prevP (x : ℤ) : ℕ :=
  if A.inJF x then (if 0 < x then 0 else if x < 0 then 3 - A.hv x else 3 - A.h0 - A.o0) else 0

/-- The label of the port to the next ring node. -/
def nextP (x : ℤ) : ℕ :=
  if A.inJF x then (if 0 < x then 3 - A.hv x else if x < 0 then 0 else A.o0) else 1

/-- The label of the third port (to the hub, or along the chord). -/
def extraP (x : ℤ) : ℕ := if A.inJF x then (if x = 0 then A.h0 else A.hv x) else 2

/-- The degree of a ring node. -/
def deg (x : ℤ) : ℕ := if A.inJF x then 3 else 2

/-- The previous ring node. -/
def pred (x : ℤ) : ℤ := if x = A.L then A.L + A.m - 1 else x - 1

/-- The next ring node. -/
def succ (x : ℤ) : ℤ := if x = A.L + A.m - 1 then A.L else x + 1

/-- The other end of the chord. -/
def partner (x : ℤ) : ℤ := if x = A.L then A.L + A.Δ + 1 else A.L

/-- The neighbour of a ring node through a port (`none` is the hub). -/
def nbrR (x : ℤ) (p : ℕ) : Option ℤ :=
  if p = A.prevP x then some (A.pred x)
  else if p = A.nextP x then some (A.succ x)
  else if A.inJ x then none else some (A.partner x)

/-- The label, at the neighbour, of the link through a port of a ring node. -/
def revR (x : ℤ) (p : ℕ) : ℕ :=
  if p = A.prevP x then A.nextP (A.pred x)
  else if p = A.nextP x then A.prevP (A.succ x)
  else if A.inJ x then (x - A.L - 1).toNat else A.extraP (A.partner x)

/-- From integers to nodes (`none` is the hub; an integer out of the window also goes to
`none`, which never happens for the neighbours of ring nodes). -/
def toV (o : Option ℤ) : Option A.Win :=
  match o with
  | none => none
  | some x => if h : x ∈ Finset.Ico A.L (A.L + A.m) then some ⟨x, h⟩ else none

lemma mem_win (x : ℤ) : x ∈ Finset.Ico A.L (A.L + A.m) ↔ A.InWin x := by
  simp [InWin, Finset.mem_Ico]

lemma toV_some (x : ℤ) (hx : A.InWin x) :
    A.toV (some x) = some ⟨x, (A.mem_win x).mpr hx⟩ := by
  simp [toV, (A.mem_win x).mpr hx]

/-! ### Arithmetic of the ring -/

section Arith

variable {A}

lemma pred_win {x : ℤ} (hx : A.InWin x) : A.InWin (A.pred x) := by
  have := A.hm; have := A.hΔ
  unfold pred InWin at *; split_ifs <;> omega

lemma succ_win {x : ℤ} (hx : A.InWin x) : A.InWin (A.succ x) := by
  have := A.hm; have := A.hΔ
  unfold succ InWin at *; split_ifs <;> omega

lemma partner_win (x : ℤ) : A.InWin (A.partner x) := by
  have := A.hm; have := A.hΔ
  unfold partner InWin; split_ifs <;> omega

lemma succ_pred {x : ℤ} (hx : A.InWin x) : A.succ (A.pred x) = x := by
  have := A.hm; have := A.hΔ
  unfold succ pred InWin at *; split_ifs <;> omega

lemma pred_succ {x : ℤ} (hx : A.InWin x) : A.pred (A.succ x) = x := by
  have := A.hm; have := A.hΔ
  unfold succ pred InWin at *; split_ifs <;> omega

lemma pred_ne {x : ℤ} (hx : A.InWin x) : A.pred x ≠ x := by
  have := A.hm; have := A.hΔ
  unfold pred InWin at *; split_ifs <;> omega

lemma succ_ne {x : ℤ} (hx : A.InWin x) : A.succ x ≠ x := by
  have := A.hm; have := A.hΔ
  unfold succ InWin at *; split_ifs <;> omega

lemma pred_ne_succ {x : ℤ} (hx : A.InWin x) : A.pred x ≠ A.succ x := by
  have := A.hm; have := A.hΔ
  unfold pred succ InWin at *; split_ifs <;> omega

/-- The three labels of a node of degree three are `0, 1, 2` in some order. -/
lemma roles {x : ℤ} (hx : A.inJF x) :
    A.prevP x < 3 ∧ A.nextP x < 3 ∧ A.extraP x < 3 ∧ A.prevP x ≠ A.nextP x ∧
      A.prevP x ≠ A.extraP x ∧ A.nextP x ≠ A.extraP x := by
  have h1 := A.hhv x; have := A.h03; have := A.o03; have := A.ho
  unfold prevP nextP extraP
  simp only [hx, if_true]
  split_ifs <;> omega

lemma roles_out {x : ℤ} (hx : ¬ A.inJF x) : A.prevP x = 0 ∧ A.nextP x = 1 ∧ A.extraP x = 2 := by
  unfold prevP nextP extraP; simp [hx]

lemma prevP_lt (x : ℤ) : A.prevP x < 3 := by
  by_cases hx : A.inJF x
  · exact (roles hx).1
  · rw [(roles_out hx).1]; norm_num

lemma nextP_lt (x : ℤ) : A.nextP x < 3 := by
  by_cases hx : A.inJF x
  · exact (roles hx).2.1
  · rw [(roles_out hx).2.1]; norm_num

lemma extraP_lt (x : ℤ) : A.extraP x < 3 := by
  by_cases hx : A.inJF x
  · exact (roles hx).2.2.1
  · rw [(roles_out hx).2.2]; norm_num

lemma prevP_ne_nextP (x : ℤ) : A.prevP x ≠ A.nextP x := by
  by_cases hx : A.inJF x
  · exact (roles hx).2.2.2.1
  · rw [(roles_out hx).1, (roles_out hx).2.1]; norm_num

lemma deg_le (x : ℤ) : A.deg x ≤ 3 := by unfold deg; split_ifs <;> omega

/-- A port of a node is one of its roles. -/
lemma port_cases {x : ℤ} {p : ℕ} (hp : p < A.deg x) :
    p = A.prevP x ∨ p = A.nextP x ∨ (A.inJF x ∧ p = A.extraP x) := by
  by_cases hx : A.inJF x
  · have := roles hx
    unfold deg at hp; rw [if_pos hx] at hp
    rcases (by omega : p = A.prevP x ∨ p = A.nextP x ∨ p = A.extraP x) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hx, h⟩)
  · have := roles_out hx
    unfold deg at hp; rw [if_neg hx] at hp
    omega

lemma inJ_inJF {x : ℤ} (hx : A.inJ x) : A.inJF x := by
  unfold inJ inJF at *; omega

lemma inJF_win {x : ℤ} (hx : A.inJF x) : A.InWin x := by
  have := A.hm; unfold inJF InWin at *; omega

lemma chord_partner {x : ℤ} (hx : A.inJF x) (hnJ : ¬ A.inJ x) :
    A.inJF (A.partner x) ∧ ¬ A.inJ (A.partner x) ∧ A.partner (A.partner x) = x := by
  have := A.hΔ
  unfold inJF inJ partner at *
  split_ifs <;> omega

lemma partner_ne_pred {x : ℤ} (hx : A.inJF x) (hnJ : ¬ A.inJ x) : A.partner x ≠ A.pred x := by
  have := A.hΔ; have := A.hm
  unfold inJF inJ partner pred at *
  split_ifs <;> omega

lemma partner_ne_succ {x : ℤ} (hx : A.inJF x) (hnJ : ¬ A.inJ x) : A.partner x ≠ A.succ x := by
  have := A.hΔ; have := A.hm
  unfold inJF inJ partner succ at *
  split_ifs <;> omega

lemma partner_ne {x : ℤ} (hx : A.inJF x) (hnJ : ¬ A.inJ x) : A.partner x ≠ x := by
  have := A.hΔ
  unfold inJF inJ partner at *
  split_ifs <;> omega

end Arith

/-! ### The port-labelled graph -/

lemma revR_lt (x : ℤ) (p : ℕ) : A.revR x p < D := by
  have := A.hΔ; have := A.hD
  unfold revR
  split_ifs with h1 h2 h3
  · have := A.nextP_lt (A.pred x); omega
  · have := A.prevP_lt (A.succ x); omega
  · unfold inJ at h3; omega
  · have := A.extraP_lt (A.partner x); omega

lemma extraP_ltD (x : ℤ) : A.extraP x < D := by
  have := A.extraP_lt x; have := A.hΔ; have := A.hD; omega

lemma hub_win (q : ℕ) (hq : q < A.Δ) : A.InWin (A.L + 1 + q) := by
  have := A.hm; unfold InWin; omega

/-- The degree of a node. -/
def degV : Option A.Win → ℕ
  | none => A.Δ
  | some w => A.deg w.1

/-- The neighbour through a port. -/
def nbrV : Option A.Win → Fin D → Option A.Win
  | none, q => A.toV (some (A.L + 1 + q.val))
  | some w, p => A.toV (A.nbrR w.1 p.val)

/-- The label of the link at the neighbour. -/
def revV : Option A.Win → Fin D → Fin D
  | none, q => ⟨A.extraP (A.L + 1 + q.val), A.extraP_ltD _⟩
  | some w, p => ⟨A.revR w.1 p.val, A.revR_lt w.1 p.val⟩

lemma toV_inj {a b : Option ℤ} (ha : ∀ x, a = some x → A.InWin x)
    (hb : ∀ x, b = some x → A.InWin x) (hab : a ≠ b) : A.toV a ≠ A.toV b := by
  cases a with
  | none =>
    cases b with
    | none => exact absurd rfl hab
    | some y => rw [A.toV_some y (hb y rfl)]; simp [toV]
  | some x =>
    cases b with
    | none => rw [A.toV_some x (ha x rfl)]; simp [toV]
    | some y =>
      rw [A.toV_some x (ha x rfl), A.toV_some y (hb y rfl)]
      intro h
      apply hab
      simp only [Option.some.injEq, Subtype.mk.injEq] at h
      rw [h]

lemma nbrR_win {x : ℤ} (hx : A.InWin x) (p : ℕ) : ∀ y, A.nbrR x p = some y → A.InWin y := by
  intro y hy
  unfold nbrR at hy
  split_ifs at hy <;> simp only [Option.some.injEq] at hy <;> subst hy
  · exact pred_win hx
  · exact succ_win hx
  · exact partner_win x

lemma nbrR_prev (x : ℤ) : A.nbrR x (A.prevP x) = some (A.pred x) := by simp [nbrR]

lemma nbrR_next (x : ℤ) : A.nbrR x (A.nextP x) = some (A.succ x) := by
  simp [nbrR, (A.prevP_ne_nextP x).symm]

lemma nbrR_extra {x : ℤ} (hx : A.inJF x) :
    A.nbrR x (A.extraP x) = if A.inJ x then none else some (A.partner x) := by
  have := roles hx
  simp [nbrR, this.2.2.2.2.1.symm, this.2.2.2.2.2.symm]

lemma revR_prev (x : ℤ) : A.revR x (A.prevP x) = A.nextP (A.pred x) := by simp [revR]

lemma revR_next (x : ℤ) : A.revR x (A.nextP x) = A.prevP (A.succ x) := by
  simp [revR, (A.prevP_ne_nextP x).symm]

lemma revR_extra {x : ℤ} (hx : A.inJF x) :
    A.revR x (A.extraP x) = if A.inJ x then (x - A.L - 1).toNat else A.extraP (A.partner x) := by
  have := roles hx
  simp [revR, this.2.2.2.2.1.symm, this.2.2.2.2.2.symm]

/-- **The graph of Theorem 3.4**, as a port-labelled graph. -/
def graph : PortGraph (Option A.Win) D where
  degree := A.degV
  degree_le := by
    intro v
    cases v with
    | none => exact A.hD
    | some w => have := A.deg_le w.1; have := A.hΔ; have := A.hD; simp only [degV]; omega
  nbr := A.nbrV
  nbr_inj := by
    intro v p q hp hq hpq
    have hpq' : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    cases v with
    | none =>
      simp only [degV] at hp hq
      simp only [nbrV]
      apply A.toV_inj
      · intro x hx; cases hx; exact A.hub_win p.val hp
      · intro x hx; cases hx; exact A.hub_win q.val hq
      · intro h; simp only [Option.some.injEq] at h; omega
    | some w =>
      simp only [degV] at hp hq
      simp only [nbrV]
      have hw : A.InWin w.1 := (A.mem_win w.1).mp w.2
      apply A.toV_inj (A.nbrR_win hw p.val) (A.nbrR_win hw q.val)
      rcases A.port_cases hp with h1 | h1 | ⟨hJF, h1⟩ <;>
      rcases A.port_cases hq with h2 | h2 | ⟨hJF', h2⟩
      · omega
      · rw [h1, h2, nbrR_prev, nbrR_next]; simpa using pred_ne_succ hw
      · rw [h1, h2, nbrR_prev, nbrR_extra A hJF']
        split_ifs with hJ
        · simp
        · simpa using (partner_ne_pred hJF' hJ).symm
      · rw [h1, h2, nbrR_prev, nbrR_next]; simpa using (pred_ne_succ hw).symm
      · omega
      · rw [h1, h2, nbrR_next, nbrR_extra A hJF']
        split_ifs with hJ
        · simp
        · simpa using (partner_ne_succ hJF' hJ).symm
      · rw [h1, h2, nbrR_prev, nbrR_extra A hJF]
        split_ifs with hJ
        · simp
        · simpa using partner_ne_pred hJF hJ
      · rw [h1, h2, nbrR_next, nbrR_extra A hJF]
        split_ifs with hJ
        · simp
        · simpa using partner_ne_succ hJF hJ
      · omega
  rev := A.revV
  rev_valid := by
    intro v p hp
    cases v with
    | none =>
      simp only [degV] at hp
      simp only [nbrV, revV, A.toV_some _ (A.hub_win p.val hp), degV]
      have hJ : A.inJF (A.L + 1 + p.val) := by unfold inJF; omega
      have := roles hJ
      unfold deg; rw [if_pos hJ]; exact this.2.2.1
    | some w =>
      simp only [degV] at hp
      have hw : A.InWin w.1 := (A.mem_win w.1).mp w.2
      simp only [nbrV, revV]
      rcases A.port_cases hp with h1 | h1 | ⟨hJF, h1⟩
      · rw [h1, nbrR_prev, revR_prev, A.toV_some _ (pred_win hw)]
        simp only [degV]
        by_cases hJ : A.inJF (A.pred w.1)
        · unfold deg; rw [if_pos hJ]; exact (roles hJ).2.1
        · unfold deg; rw [if_neg hJ, (roles_out hJ).2.1]; norm_num
      · rw [h1, nbrR_next, revR_next, A.toV_some _ (succ_win hw)]
        simp only [degV]
        by_cases hJ : A.inJF (A.succ w.1)
        · unfold deg; rw [if_pos hJ]; exact (roles hJ).1
        · unfold deg; rw [if_neg hJ, (roles_out hJ).1]; norm_num
      · rw [h1, nbrR_extra A hJF, revR_extra A hJF]
        by_cases hJ : A.inJ w.1
        · simp only [hJ, if_true, toV, degV]
          unfold inJ at hJ; omega
        · simp only [hJ, if_false, A.toV_some _ (partner_win w.1), degV]
          obtain ⟨hJF', -, -⟩ := chord_partner hJF hJ
          unfold deg; rw [if_pos hJF']; exact (roles hJF').2.2.1
  rev_spec := by
    intro v p hp
    cases v with
    | none =>
      simp only [degV] at hp
      have hJF : A.inJF (A.L + 1 + p.val) := by unfold inJF; omega
      have hJ : A.inJ (A.L + 1 + p.val) := by unfold inJ; omega
      have hy : A.nbrV none p = some ⟨A.L + 1 + p.val, (A.mem_win _).mpr (A.hub_win p.val hp)⟩ :=
        A.toV_some _ (A.hub_win p.val hp)
      rw [hy]
      show A.toV (A.nbrR (A.L + 1 + p.val) (A.extraP (A.L + 1 + p.val))) = none
      rw [nbrR_extra A hJF, if_pos hJ]
      rfl
    | some w =>
      simp only [degV] at hp
      have hw : A.InWin w.1 := (A.mem_win w.1).mp w.2
      have hrv : (A.revV (some w) p).val = A.revR w.1 p.val := rfl
      have hnb : A.nbrV (some w) p = A.toV (A.nbrR w.1 p.val) := rfl
      have key : ∀ (y : ℤ) (hy : A.InWin y), A.nbrR w.1 p.val = some y →
          A.nbrR y (A.revR w.1 p.val) = some w.1 →
          A.nbrV (A.nbrV (some w) p) (A.revV (some w) p) = some w := by
        intro y hy h1 h2
        rw [hnb, h1, A.toV_some y hy]
        show A.toV (A.nbrR y (A.revV (some w) p).val) = some w
        rw [hrv, h2, A.toV_some _ hw]
      rcases A.port_cases hp with h1 | h1 | ⟨hJF, h1⟩
      · apply key (A.pred w.1) (pred_win hw)
        · rw [h1, nbrR_prev]
        · rw [h1, revR_prev, nbrR_next, succ_pred hw]
      · apply key (A.succ w.1) (succ_win hw)
        · rw [h1, nbrR_next]
        · rw [h1, revR_next, nbrR_prev, pred_succ hw]
      · by_cases hJ : A.inJ w.1
        · have hx : A.L + 1 + ((w.1 - A.L - 1).toNat : ℤ) = w.1 := by unfold inJ at hJ; omega
          have hq : (w.1 - A.L - 1).toNat < A.Δ := by unfold inJ at hJ; omega
          rw [hnb, h1, nbrR_extra A hJF, if_pos hJ]
          show A.toV (some (A.L + 1 + ((A.revV (some w) p).val : ℤ))) = some w
          rw [hrv, h1, revR_extra A hJF, if_pos hJ, hx, A.toV_some _ hw]
        · obtain ⟨hJF', hJ', hpp⟩ := chord_partner hJF hJ
          apply key (A.partner w.1) (partner_win w.1)
          · rw [h1, nbrR_extra A hJF, if_neg hJ]
          · rw [h1, revR_extra A hJF, if_neg hJ, nbrR_extra A hJF', if_neg hJ', hpp]

/-! ### The graph is in the class of Theorem 3.4 -/

lemma card_graph : Fintype.card (Option A.Win) = A.m + 1 := by
  rw [Fintype.card_option, Fintype.card_coe, Int.card_Ico]
  congr 1
  omega

lemma degree_hub : A.graph.degree none = A.Δ := rfl

lemma maxDegree : MaxDegreeLE A.graph A.Δ := by
  intro v
  cases v with
  | none => exact le_rfl
  | some w => have := A.deg_le w.1; have := A.hΔ; show A.deg w.1 ≤ A.Δ; omega

lemma noLoops : NoLoops A.graph := by
  intro v p hp
  cases v with
  | none =>
    show A.toV (some (A.L + 1 + p.val)) ≠ none
    rw [A.toV_some _ (A.hub_win p.val hp)]; simp
  | some w =>
    have hw : A.InWin w.1 := (A.mem_win w.1).mp w.2
    show A.toV (A.nbrR w.1 p.val) ≠ some w
    rcases A.port_cases hp with h1 | h1 | ⟨hJF, h1⟩
    · rw [h1, nbrR_prev, A.toV_some _ (pred_win hw)]
      intro h; simp only [Option.some.injEq] at h
      exact pred_ne hw (congrArg Subtype.val h)
    · rw [h1, nbrR_next, A.toV_some _ (succ_win hw)]
      intro h; simp only [Option.some.injEq] at h
      exact succ_ne hw (congrArg Subtype.val h)
    · rw [h1, nbrR_extra A hJF]
      split_ifs with hJ
      · simp [toV]
      · rw [A.toV_some _ (partner_win w.1)]
        intro h; simp only [Option.some.injEq] at h
        exact partner_ne hJF hJ (congrArg Subtype.val h)

/-- The ring node with a given integer name. -/
def node (x : ℤ) (hx : A.InWin x) : Option A.Win := some ⟨x, (A.mem_win x).mpr hx⟩

lemma adj_pred (w : A.Win) :
    Adj A.graph (some w) (A.node (A.pred w.1) (pred_win ((A.mem_win w.1).mp w.2))) := by
  have hw : A.InWin w.1 := (A.mem_win w.1).mp w.2
  refine ⟨⟨A.prevP w.1, by have := A.prevP_lt w.1; have := A.hΔ; have := A.hD; omega⟩, ?_, ?_⟩
  · show A.prevP w.1 < A.deg w.1
    by_cases hJ : A.inJF w.1
    · unfold deg; rw [if_pos hJ]; exact (roles hJ).1
    · unfold deg; rw [if_neg hJ, (roles_out hJ).1]; norm_num
  · show A.toV (A.nbrR w.1 (A.prevP w.1)) = _
    rw [nbrR_prev, A.toV_some _ (pred_win hw)]; rfl

lemma adj_succ (w : A.Win) :
    Adj A.graph (some w) (A.node (A.succ w.1) (succ_win ((A.mem_win w.1).mp w.2))) := by
  have hw : A.InWin w.1 := (A.mem_win w.1).mp w.2
  refine ⟨⟨A.nextP w.1, by have := A.nextP_lt w.1; have := A.hΔ; have := A.hD; omega⟩, ?_, ?_⟩
  · show A.nextP w.1 < A.deg w.1
    by_cases hJ : A.inJF w.1
    · unfold deg; rw [if_pos hJ]; exact (roles hJ).2.1
    · unfold deg; rw [if_neg hJ, (roles_out hJ).2.1]; norm_num
  · show A.toV (A.nbrR w.1 (A.nextP w.1)) = _
    rw [nbrR_next, A.toV_some _ (succ_win hw)]; rfl

lemma adj_hub (q : ℕ) (hq : q < A.Δ) :
    Adj A.graph none (A.node (A.L + 1 + q) (A.hub_win q hq)) := by
  refine ⟨⟨q, by have := A.hD; omega⟩, hq, ?_⟩
  show A.toV (some (A.L + 1 + q)) = _
  rw [A.toV_some _ (A.hub_win q hq)]; rfl

/-- Adjacency in a port-labelled graph is symmetric. -/
lemma adj_symm {V : Type*} {G : PortGraph V D} {x y : V} (h : Adj G x y) : Adj G y x := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨G.rev x p, G.rev_valid x p hp, G.rev_spec x p hp⟩

/-- **The graph of Theorem 3.4 is 2-connected.** -/
lemma twoConnected : TwoConnected A.graph := by
  have hm := A.hm; have hΔ := A.hΔ
  refine ⟨by rw [card_graph]; omega, ?_⟩
  intro z x y hx hy
  set R : Option A.Win → Option A.Win → Prop := fun a c => a ≠ z ∧ c ≠ z ∧ Adj A.graph a c
  have hsymm : ∀ a c, R a c → R c a := fun a c ⟨h1, h2, h3⟩ => ⟨h2, h1, adj_symm h3⟩
  have hrsymm : ∀ a c, Relation.ReflTransGen R a c → Relation.ReflTransGen R c a := by
    intro a c h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hsymm _ _ hbc) ih
  -- it suffices to connect every node other than `z` to one base node
  suffices hbase : ∃ base, ∀ a, a ≠ z → Relation.ReflTransGen R a base by
    obtain ⟨base, hb⟩ := hbase
    exact (hb x hx).trans (hrsymm _ _ (hb y hy))
  cases z with
  | none =>
    -- without the hub: walk back along the ring to `L`
    refine ⟨A.node A.L (by unfold InWin; omega), ?_⟩
    intro a ha
    cases a with
    | none => exact absurd rfl ha
    | some w =>
      have hw : A.InWin w.1 := (A.mem_win w.1).mp w.2
      obtain ⟨x, hx'⟩ := w
      have key : ∀ d : ℕ, ∀ x (hx : A.InWin x), (x - A.L).toNat = d →
          Relation.ReflTransGen R (A.node x hx) (A.node A.L (by unfold InWin; omega)) := by
        intro d
        induction d with
        | zero =>
          intro x hx hd
          have : x = A.L := by unfold InWin at hx; omega
          subst this; exact Relation.ReflTransGen.refl
        | succ d ih =>
          intro x hx hd
          have hxL : x ≠ A.L := by omega
          have hp : A.pred x = x - 1 := by unfold pred; rw [if_neg hxL]
          have hwin : A.InWin (x - 1) := by unfold InWin at hx ⊢; omega
          have hadj := A.adj_pred ⟨x, (A.mem_win x).mpr hx⟩
          simp only [hp] at hadj
          refine Relation.ReflTransGen.head ⟨by simp [node], by simp [node], hadj⟩ ?_
          exact ih (x - 1) hwin (by omega)
      exact key _ x hw rfl
  | some zw =>
    have hz : A.InWin zw.1 := (A.mem_win zw.1).mp zw.2
    set s := A.succ zw.1 with hs
    have hsw : A.InWin s := succ_win hz
    refine ⟨A.node s hsw, ?_⟩
    -- every ring node other than `zw` reaches `s` walking backwards
    have ring : ∀ d : ℕ, ∀ x (hx : A.InWin x), x ≠ zw.1 →
        (if s ≤ x then x - s else x - s + A.m).toNat = d →
        Relation.ReflTransGen R (A.node x hx) (A.node s hsw) := by
      intro d
      induction d with
      | zero =>
        intro x hx hxz hd
        have : x = s := by
          unfold InWin at hx hsw; split_ifs at hd <;> omega
        subst this; exact Relation.ReflTransGen.refl
      | succ d ih =>
        intro x hx hxz hd
        have hxs : x ≠ s := by intro h; subst h; simp at hd
        have hpz : A.pred x ≠ zw.1 := by
          intro h; apply hxs; rw [hs, ← h, succ_pred hx]
        have hadj := A.adj_pred ⟨x, (A.mem_win x).mpr hx⟩
        refine Relation.ReflTransGen.head ⟨?_, ?_, hadj⟩ ?_
        · intro h; simp only [node, Option.some.injEq] at h; exact hxz (congrArg Subtype.val h)
        · intro h; simp only [node, Option.some.injEq] at h; exact hpz (congrArg Subtype.val h)
        · apply ih (A.pred x) (pred_win hx) hpz
          unfold pred InWin at *
          split_ifs at hd ⊢ <;> omega
    intro a ha
    cases a with
    | none =>
      -- the hub reaches a node of `J` other than `zw`
      have hq : ∃ q, q < A.Δ ∧ A.L + 1 + (q : ℤ) ≠ zw.1 := by
        by_cases h : A.L + 1 = zw.1
        · exact ⟨1, by omega, by omega⟩
        · exact ⟨0, by omega, by simpa using h⟩
      obtain ⟨q, hqΔ, hqz⟩ := hq
      refine Relation.ReflTransGen.head ⟨by simp, ?_, A.adj_hub q hqΔ⟩ ?_
      · intro h; simp only [node, Option.some.injEq] at h; exact hqz (congrArg Subtype.val h)
      · exact ring _ _ (A.hub_win q hqΔ) hqz rfl
    | some w =>
      have hw : A.InWin w.1 := (A.mem_win w.1).mp w.2
      have hwz : w.1 ≠ zw.1 := fun h => ha (by rw [Subtype.ext h])
      exact ring _ w.1 hw hwz rfl

end Spoke

/-! ## The adversary's play on the spoked line

The adversary of the proof of Theorem 3.4 plays on the *spoked ring* `G'` (every ring node
adjacent to the black hole), choosing the port labels while the protocol runs: "The first agent
leaving a node via an unexplored link is sent via the link leading to the Bh"
([Dobrev2006Searching], §3.1.2).  The ring is unrolled into the integers (the explored part
never wraps around, since it has fewer nodes than the ring), so that the side of a node is the
sign of its name.  The adversary's decisions are recorded in `Dec`:

* `hub x`: the port of the node `x` that leads to the black hole -- the first port through
  which an agent leaves `x`, other than the port it came in through;
* `on0`: the port of the home base `0` that leads to the node `1` -- the second port used at
  the home base (the third one leads to `-1`).

At a node `x > 0` the port `0` leads back to `x - 1` (the adversary labels with `0` the port
through which a node is first entered), the port `hub x` to the black hole, and the third port
onwards to `x + 1`; symmetrically for `x < 0`. -/

/-- The adversary's decisions. -/
structure Dec (D : ℕ) where
  /-- the port to the black hole of each node, once decided -/
  hub : ℤ → Option (Fin D)
  /-- the port of the home base to the node `1`, once decided -/
  on0 : Option (Fin D)

namespace Dec

variable {D : ℕ}

/-- No decision yet. -/
def empty : Dec D := ⟨fun _ => none, none⟩

/-- The label of the port to the black hole at a node other than `0` (`1` or `2`). -/
def hvd (d : Dec D) (x : ℤ) : ℕ :=
  match d.hub x with
  | some p => if p.val = 2 then 2 else 1
  | none => 1

/-- The label of the port to the black hole at the home base. -/
def h0d (d : Dec D) : ℕ :=
  match d.hub 0 with
  | some p => if p.val < 3 then p.val else 0
  | none => 0

/-- The label of the port to the node `1` at the home base. -/
def o0d (d : Dec D) : ℕ :=
  match d.on0 with
  | some p => if p.val < 3 ∧ p.val ≠ d.h0d then p.val else (d.h0d + 1) % 3
  | none => (d.h0d + 1) % 3

lemma hvd_cases (d : Dec D) (x : ℤ) : d.hvd x = 1 ∨ d.hvd x = 2 := by
  unfold hvd; split
  · split_ifs <;> simp
  · simp

lemma h0d_lt (d : Dec D) : d.h0d < 3 := by
  unfold h0d; split
  · split_ifs with h <;> omega
  · omega

lemma o0d_spec (d : Dec D) : d.o0d < 3 ∧ d.o0d ≠ d.h0d := by
  have := d.h0d_lt
  unfold o0d; split
  · split_ifs with h
    · exact h
    · omega
  · omega

lemma hvd_of (d : Dec D) (x : ℤ) (p : Fin D) (h : d.hub x = some p) (hp : p.val = 1 ∨ p.val = 2) :
    d.hvd x = p.val := by
  unfold hvd; rw [h]; simp only; split_ifs <;> omega

lemma h0d_of (d : Dec D) (p : Fin D) (h : d.hub 0 = some p) (hp : p.val < 3) : d.h0d = p.val := by
  unfold h0d; rw [h]; simp [hp]

lemma o0d_of (d : Dec D) (p : Fin D) (h : d.on0 = some p) (hp : p.val < 3) (hne : p.val ≠ d.h0d) :
    d.o0d = p.val := by
  unfold o0d; rw [h]; simp [hp, hne]

/-- The label of the port to `x - 1`. -/
def vprev (d : Dec D) (x : ℤ) : ℕ :=
  if 0 < x then 0 else if x < 0 then 3 - d.hvd x else 3 - d.h0d - d.o0d

/-- The label of the port to `x + 1`. -/
def vnext (d : Dec D) (x : ℤ) : ℕ :=
  if 0 < x then 3 - d.hvd x else if x < 0 then 0 else d.o0d

lemma vroles (d : Dec D) (x : ℤ) :
    d.vprev x < 3 ∧ d.vnext x < 3 ∧ d.vprev x ≠ d.vnext x ∧
      (x ≠ 0 → d.vprev x ≠ d.hvd x ∧ d.vnext x ≠ d.hvd x) ∧
      (x = 0 → d.vprev 0 ≠ d.h0d ∧ d.vnext 0 ≠ d.h0d) := by
  have h1 := d.hvd_cases x; have h2 := d.h0d_lt; have h3 := d.o0d_spec
  unfold vprev vnext
  split_ifs <;> omega

end Dec

section Virtual

variable {S W : Type*} {D k : ℕ} (hD : 3 ≤ D) (P : Protocol S W D)

/-- A port label (smaller than three) as a port. -/
def port (v : ℕ) : Fin D := ⟨v % D, Nat.mod_lt _ (by omega)⟩

lemma port_val {v : ℕ} (hv : v < 3) : (port hD v).val = v := by
  simp [port, Nat.mod_eq_of_lt (by omega : v < D)]

/-- **The spoked line**, with the adversary's current decisions: the network on which the
adversary plays.  The node `none` is the black hole (every port of a ring node that does not
lead to a ring neighbour leads to it). -/
def vnet (d : Dec D) : Net (Option ℤ) D where
  degree := fun v => match v with
    | none => 0
    | some _ => 3
  nbr := fun v p => match v with
    | none => none
    | some x =>
      if p.val = d.vprev x then some (x - 1)
      else if p.val = d.vnext x then some (x + 1) else none
  rev := fun v p => match v with
    | none => p
    | some x =>
      if p.val = d.vprev x then port hD (d.vnext (x - 1))
      else if p.val = d.vnext x then port hD (d.vprev (x + 1)) else port hD 0

/-- The adversary's decision when an agent at `x` leaves through the port `p`, with the
update of the interval `[cl, ch]` that contains the nodes with a port to the black hole. -/
def decideG (d : Dec D) (cl ch x : ℤ) (p : Fin D) : Dec D × ℤ × ℤ :=
  if x = 0 then
    if d.hub 0 = none then ({ d with hub := Function.update d.hub 0 (some p) }, cl, ch)
    else if d.hub 0 ≠ some p ∧ d.on0 = none then ({ d with on0 := some p }, cl, ch)
    else (d, cl, ch)
  else if p.val ≠ 0 ∧ d.hub x = none then
    ({ d with hub := Function.update d.hub x (some p) }, min cl x, max ch x)
  else (d, cl, ch)

/-- The state of the adversary's play: the configuration, the decisions, and the interval
`[cl, ch]` of the nodes with a port to the black hole (the *completed* nodes, and `0`). -/
structure VState (S W : Type*) (D k : ℕ) where
  /-- the configuration -/
  c : Config (Option ℤ) S W D k
  /-- the decisions -/
  d : Dec D
  /-- the leftmost completed node (or `0`) -/
  cl : ℤ
  /-- the rightmost completed node (or `0`) -/
  ch : ℤ

/-- The decisions taken at an event. -/
def vdec (s : VState S W D k) (e : Fin k × Bool) : Dec D × ℤ × ℤ :=
  if e.2 = true ∧ s.c.status e.1 = .here then
    match s.c.pos e.1, (P.act (s.c.state e.1) (viewOf (vnet hD s.d) s.c e.1)).2.2 with
    | some x, .go p => if p.val < 3 then decideG s.d s.cl s.ch x p else (s.d, s.cl, s.ch)
    | _, _ => (s.d, s.cl, s.ch)
  else (s.d, s.cl, s.ch)

/-- One event of the adversary's play: the decisions, then the step of the execution on the
spoked line with the new decisions. -/
def vstep (s : VState S W D k) (e : Fin k × Bool) : VState S W D k :=
  let g := vdec hD P s e
  ⟨step (vnet hD g.1) none P s.c e, g.1, g.2.1, g.2.2⟩

/-- The adversary's play, along the schedule `σ`. -/
def vrun (σ : ℕ → Fin k × Bool) : ℕ → VState S W D k
  | 0 => ⟨init P (some 0), Dec.empty, 0, 0⟩
  | t + 1 => vstep hD P (vrun σ t) (σ t)

end Virtual

/-! ### The invariant of the adversary's play -/

section Invariant

variable {S W : Type*} {D k : ℕ} (hD : 3 ≤ D) (P : Protocol S W D)

/-- The node `x` is within reach: at most one step beyond the completed nodes, and, if it is
not the home base, the home base has already sent agents to the black hole and to `1`. -/
def Reach (d : Dec D) (cl ch x : ℤ) : Prop :=
  cl - 1 ≤ x ∧ x ≤ ch + 1 ∧ (x ≠ 0 → d.hub 0 ≠ none ∧ d.on0 ≠ none)

/-- The port `p` of the node `x` has been decided by the adversary (unless it is the port
through which `x` was entered). -/
def Decided (d : Dec D) (x : ℤ) (p : Fin D) : Prop :=
  (x ≠ 0 → p.val ≠ 0 → d.hub x ≠ none) ∧
    (x = 0 → d.hub 0 ≠ none ∧ (d.hub 0 ≠ some p → d.on0 ≠ none))

/-- The agent `i` is travelling to the black hole. -/
def HubBound (d : Dec D) (c : Config (Option ℤ) S W D k) (i : Fin k) : Prop :=
  ∃ x p, c.pos i = some x ∧ c.status i = .transit p ∧ d.hub x = some p

/-- The agents lost: destroyed, or travelling to the black hole. -/
def lost (d : Dec D) (c : Config (Option ℤ) S W D k) : Finset (Fin k) :=
  Finset.univ.filter (fun i => c.status i = .dead ∨ HubBound d c i)

/-- The completed nodes: the nodes with a port to the black hole. -/
def completed (d : Dec D) (cl ch : ℤ) : Finset ℤ :=
  (Finset.Icc cl ch).filter (fun x => d.hub x ≠ none)

/-- The invariant of the decisions. -/
structure DInv (d : Dec D) (cl ch : ℤ) : Prop where
  cl_le : cl ≤ 0
  ch_ge : 0 ≤ ch
  hub0none : d.hub 0 = none → cl = 0 ∧ ch = 0 ∧ d.on0 = none
  hubiff : ∀ x, d.hub x ≠ none ↔ (cl ≤ x ∧ x ≤ ch ∧ d.hub 0 ≠ none)
  on0_ch : 0 < ch → d.on0 ≠ none
  on0_cl : cl < 0 → d.on0 ≠ none
  valid_hub : ∀ x (p : Fin D), d.hub x = some p → p.val < 3 ∧ (x ≠ 0 → p.val ≠ 0)
  valid_on0 : ∀ p : Fin D, d.on0 = some p → p.val < 3 ∧ d.hub 0 ≠ some p ∧ d.hub 0 ≠ none

/-- The invariant of the adversary's play. -/
structure Inv (s : VState S W D k) : Prop where
  dinv : DInv s.d s.cl s.ch
  pos : ∀ i, ∃ x, s.c.pos i = some x ∧ Reach s.d s.cl s.ch x
  transit : ∀ i p, s.c.status i = .transit p →
    ∃ x, s.c.pos i = some x ∧ p.val < 3 ∧ Decided s.d x p
  count : (completed s.d s.cl s.ch).card ≤ (lost s.d s.c).card

/-! #### The spoked line, port by port -/

lemma vnet_nbr (d : Dec D) (x : ℤ) (p : Fin D) :
    (vnet hD d).nbr (some x) p =
      if p.val = d.vprev x then some (x - 1)
      else if p.val = d.vnext x then some (x + 1) else none := rfl

lemma vnet_rev (d : Dec D) (x : ℤ) (p : Fin D) :
    (vnet hD d).rev (some x) p =
      if p.val = d.vprev x then port hD (d.vnext (x - 1))
      else if p.val = d.vnext x then port hD (d.vprev (x + 1)) else port hD 0 := rfl

/-- The hub label of a node. -/
def hubLabel (d : Dec D) (x : ℤ) : ℕ := if x = 0 then d.h0d else d.hvd x

/-- A port (smaller than three) leads to the black hole exactly when it is the hub port. -/
lemma vnet_none_iff (d : Dec D) (x : ℤ) (p : Fin D) (hp : p.val < 3) :
    (vnet hD d).nbr (some x) p = none ↔ p.val = hubLabel d x := by
  have := d.vroles x
  have h1 := d.hvd_cases x; have h2 := d.h0d_lt; have h3 := d.o0d_spec
  rw [vnet_nbr]
  unfold hubLabel
  unfold Dec.vprev Dec.vnext at *
  split_ifs <;> simp <;> omega

/-- Where a port leads, when it does not lead to the black hole. -/
lemma vnet_some (d : Dec D) (x : ℤ) (p : Fin D) (y : ℤ)
    (h : (vnet hD d).nbr (some x) p = some y) :
    (x ≠ 0 → p.val = 0 → (0 < x ∧ y = x - 1 ∨ x < 0 ∧ y = x + 1)) ∧
    (x ≠ 0 → p.val ≠ 0 → (0 < x ∧ y = x + 1 ∨ x < 0 ∧ y = x - 1)) ∧
    (x = 0 → (y = 1 ∨ y = -1)) := by
  have h1 := d.hvd_cases x
  rw [vnet_nbr] at h
  unfold Dec.vprev Dec.vnext at h
  split_ifs at h with ha hb hc hd he hf hg <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> refine ⟨?_, ?_, ?_⟩ <;> intros <;> omega

lemma hvd_eq_of_hub (d : Dec D) (x : ℤ) (q : Fin D) (h : d.hub x = some q)
    (hq : q.val < 3 ∧ (x ≠ 0 → q.val ≠ 0)) (hx : x ≠ 0) : d.hvd x = q.val :=
  d.hvd_of x q h (by have := hq.2 hx; omega)

/-- The hub port of a decided node leads to the black hole. -/
lemma vnet_hub (d : Dec D) (dv : ∀ x (p : Fin D), d.hub x = some p → p.val < 3 ∧ (x ≠ 0 → p.val ≠ 0))
    (x : ℤ) (q : Fin D) (h : d.hub x = some q) (p : Fin D) (hp : p.val < 3) :
    (vnet hD d).nbr (some x) p = none ↔ p = q := by
  rw [vnet_none_iff hD d x p hp]
  have hq := dv x q h
  unfold hubLabel
  split_ifs with hx
  · subst hx; rw [d.h0d_of q h hq.1]; exact ⟨fun e => Fin.ext e, fun e => by rw [e]⟩
  · rw [hvd_eq_of_hub d x q h hq hx]; exact ⟨fun e => Fin.ext e, fun e => by rw [e]⟩

/-- **Targets are within reach.** -/
lemma target_reach (d : Dec D) (cl ch : ℤ) (hI : DInv d cl ch) (x : ℤ) (p : Fin D)
    (hx : Reach d cl ch x) (hp : p.val < 3) (hdec : Decided d x p) (y : ℤ)
    (hy : (vnet hD d).nbr (some x) p = some y) : Reach d cl ch y := by
  have hcl := hI.cl_le; have hch := hI.ch_ge
  obtain ⟨hs1, hs2, hs3⟩ := vnet_some hD d x p y hy
  obtain ⟨hx1, hx2, hx3⟩ := hx
  by_cases hx0 : x = 0
  · subst hx0
    obtain ⟨h0, hon⟩ := hdec.2 rfl
    have hnot : d.hub 0 ≠ some p := by
      intro hc
      have := (vnet_hub hD d hI.valid_hub 0 p hc p hp).mpr rfl
      rw [hy] at this; cases this
    have hy1 := hs3 rfl
    refine ⟨by omega, by omega, fun _ => ⟨h0, hon hnot⟩⟩
  · have hx3' := hx3 hx0
    by_cases hp0 : p.val = 0
    · have := hs1 hx0 hp0
      refine ⟨by omega, by omega, fun _ => hx3'⟩
    · have hhub := hdec.1 hx0 hp0
      have hin := (hI.hubiff x).mp hhub
      have := hs2 hx0 hp0
      refine ⟨by omega, by omega, fun _ => hx3'⟩

end Invariant

/-! ### The adversary's decisions keep the invariant -/

section Preservation

variable {S W : Type*} {D k : ℕ} (hD : 3 ≤ D) (P : Protocol S W D)

/-- The decisions `d'` extend the decisions `d`. -/
def Ext (d d' : Dec D) : Prop :=
  (∀ y q, d.hub y = some q → d'.hub y = some q) ∧ (∀ q, d.on0 = some q → d'.on0 = some q)

lemma ne_none_of_ext {d d' : Dec D} (h : Ext d d') {y : ℤ} (hy : d.hub y ≠ none) :
    d'.hub y ≠ none := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hy
  rw [h.1 y q hq]; simp

lemma on0_ne_none_of_ext {d d' : Dec D} (h : Ext d d') (hy : d.on0 ≠ none) : d'.on0 ≠ none := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hy
  rw [h.2 q hq]; simp

lemma reach_mono {d d' : Dec D} {cl ch cl' ch' x : ℤ} (h : Reach d cl ch x) (he : Ext d d')
    (hcl : cl' ≤ cl) (hch : ch ≤ ch') : Reach d' cl' ch' x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, by omega, fun hx => ?_⟩
  obtain ⟨h4, h5⟩ := h3 hx
  exact ⟨ne_none_of_ext he h4, on0_ne_none_of_ext he h5⟩

lemma decided_mono {d d' : Dec D} {x : ℤ} {p : Fin D} (h : Decided d x p) (he : Ext d d') :
    Decided d' x p := by
  refine ⟨fun hx hp => ne_none_of_ext he (h.1 hx hp), fun hx => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 hx
  refine ⟨ne_none_of_ext he h1, fun hne => on0_ne_none_of_ext he (h2 fun hc => ?_)⟩
  exact hne (he.1 0 p hc)

lemma hubBound_mono {d d' : Dec D} {c c' : Config (Option ℤ) S W D k} {j : Fin k}
    (h : HubBound d c j) (he : Ext d d') (hp : c'.pos j = c.pos j)
    (hs : c'.status j = c.status j) : HubBound d' c' j := by
  obtain ⟨x, p, h1, h2, h3⟩ := h
  exact ⟨x, p, hp.trans h1, hs.trans h2, he.1 x p h3⟩

/-- **The adversary's decision keeps the invariant of the decisions.** -/
lemma decideG_good (d : Dec D) (cl ch x : ℤ) (p : Fin D) (hI : DInv d cl ch)
    (hx : Reach d cl ch x) (hp : p.val < 3) :
    DInv (decideG d cl ch x p).1 (decideG d cl ch x p).2.1 (decideG d cl ch x p).2.2 ∧
    Ext d (decideG d cl ch x p).1 ∧ (decideG d cl ch x p).2.1 ≤ cl ∧
    ch ≤ (decideG d cl ch x p).2.2 ∧ Decided (decideG d cl ch x p).1 x p ∧
    completed (decideG d cl ch x p).1 (decideG d cl ch x p).2.1 (decideG d cl ch x p).2.2 ⊆
      insert x (completed d cl ch) ∧
    (x ∉ completed d cl ch →
      x ∈ completed (decideG d cl ch x p).1 (decideG d cl ch x p).2.1 (decideG d cl ch x p).2.2 →
      (decideG d cl ch x p).1.hub x = some p) := by
  have hcl := hI.cl_le; have hch := hI.ch_ge
  obtain ⟨hx1, hx2, hx3⟩ := hx
  unfold decideG
  by_cases hx0 : x = 0
  · subst hx0
    rw [if_pos rfl]
    by_cases h0 : d.hub 0 = none
    · -- the first departure from the home base: its port leads to the black hole
      rw [if_pos h0]
      dsimp only
      obtain ⟨hcl0, hch0, hon⟩ := hI.hub0none h0
      have hall : ∀ y, d.hub y = none := fun y => by
        by_contra hy; exact ((hI.hubiff y).mp hy).2.2 h0
      refine ⟨⟨hcl, hch, fun h => by simp at h, fun y => ?_, fun h => by omega,
        fun h => by omega, fun y q hq => ?_, fun q hq => by simp [hon] at hq⟩, ?_, le_rfl, le_rfl,
        ⟨fun h => absurd rfl h, fun _ => ⟨by simp, fun h => by simp at h⟩⟩, fun y hy => ?_,
        fun _ _ => by simp⟩
      · by_cases hy : y = 0
        · subst hy; simp; omega
        · simp [Function.update_of_ne hy, hall y]; omega
      · by_cases hy : y = 0
        · subst hy; simp at hq; subst hq; exact ⟨hp, fun h => absurd rfl h⟩
        · simp [Function.update_of_ne hy, hall y] at hq
      · constructor
        · intro y q hq; rw [hall y] at hq; cases hq
        · intro q hq; rw [hon] at hq; cases hq
      · simp only [completed, Finset.mem_filter, Finset.mem_Icc] at hy
        simp only [Finset.mem_insert]
        left; omega
    · rw [if_neg h0]
      by_cases h1 : d.hub 0 ≠ some p ∧ d.on0 = none
      · -- the second port of the home base leads to `1`
        rw [if_pos h1]
        dsimp only
        refine ⟨⟨hcl, hch, fun h => absurd h h0, hI.hubiff, fun _ => by simp, fun _ => by simp,
          hI.valid_hub, fun r hr => ?_⟩, ?_, le_rfl, le_rfl,
          ⟨fun h => absurd rfl h, fun _ => ⟨h0, fun _ => by simp⟩⟩,
          Finset.subset_insert _ _, fun h1' h2' => absurd h2' h1'⟩
        · simp only [Option.some.injEq] at hr; subst hr; exact ⟨hp, h1.1, h0⟩
        · constructor
          · intro y r hr; exact hr
          · intro r hr; rw [h1.2] at hr; cases hr
      · rw [if_neg h1]
        dsimp only
        refine ⟨hI, ⟨fun y r hr => hr, fun r hr => hr⟩, le_rfl, le_rfl,
          ⟨fun h => absurd rfl h, fun _ => ⟨h0, fun hne => ?_⟩⟩, Finset.subset_insert _ _,
          fun h1' h2' => absurd h2' h1'⟩
        intro hon
        exact h1 ⟨hne, hon⟩
  · rw [if_neg hx0]
    obtain ⟨hh0, hon⟩ := hx3 hx0
    by_cases h1 : p.val ≠ 0 ∧ d.hub x = none
    · -- the first departure from `x` through a new port: it leads to the black hole
      rw [if_pos h1]
      dsimp only
      have hxout : ¬ (cl ≤ x ∧ x ≤ ch) := fun h => (hI.hubiff x).mpr ⟨h.1, h.2, hh0⟩ h1.2
      have hu0 : Function.update d.hub x (some p) 0 = d.hub 0 :=
        Function.update_of_ne (Ne.symm hx0) _ _
      refine ⟨⟨by omega, by omega, fun h => ?_, fun y => ?_, fun _ => hon, fun _ => hon,
        fun y q hq => ?_, fun q hq => ?_⟩, ?_, min_le_left _ _, le_max_left _ _,
        ⟨fun _ _ => by simp, fun h => absurd h hx0⟩, fun y hy => ?_, fun _ _ => by simp⟩
      all_goals try dsimp only at *
      · rw [hu0] at h; exact absurd h hh0
      · rw [hu0]
        by_cases hy : y = x
        · subst hy; simp only [Function.update_self]
          refine ⟨fun _ => ⟨by omega, by omega, hh0⟩, fun _ => by simp⟩
        · rw [Function.update_of_ne hy, hI.hubiff y]
          constructor
          · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
          · rintro ⟨a, b, c⟩
            refine ⟨?_, ?_, c⟩ <;> omega
      · by_cases hy : y = x
        · subst hy; simp at hq; subst hq; exact ⟨hp, fun _ => h1.1⟩
        · rw [Function.update_of_ne hy] at hq; exact hI.valid_hub y q hq
      · obtain ⟨a, b, c⟩ := hI.valid_on0 q hq
        exact ⟨a, by rw [hu0]; exact b, by rw [hu0]; exact c⟩
      · constructor
        · intro y q hq
          dsimp only
          by_cases hy : y = x
          · subst hy; rw [h1.2] at hq; cases hq
          · rw [Function.update_of_ne hy]; exact hq
        · intro q hq; exact hq
      · simp only [completed, Finset.mem_filter, Finset.mem_Icc] at hy
        simp only [Finset.mem_insert, completed, Finset.mem_filter, Finset.mem_Icc]
        by_cases hyx : y = x
        · left; exact hyx
        · right
          rw [Function.update_of_ne hyx] at hy
          have := (hI.hubiff y).mp hy.2
          exact ⟨⟨this.1, this.2.1⟩, hy.2⟩
    · rw [if_neg h1]
      dsimp only
      refine ⟨hI, ⟨fun y r hr => hr, fun r hr => hr⟩, le_rfl, le_rfl,
        ⟨fun _ hp0 => fun hc => h1 ⟨hp0, hc⟩, fun h => absurd h hx0⟩, Finset.subset_insert _ _,
        fun h1' h2' => absurd h2' h1'⟩

/-- Counting the completed nodes against the lost agents, across one event. -/
lemma count_step {C C' : Finset ℤ} {Lo Lo' : Finset (Fin k)} {x : ℤ} {i : Fin k}
    (hC : C' ⊆ insert x C) (hnew : x ∉ C → x ∈ C' → i ∈ Lo') (hL : Lo ⊆ Lo') (hi : i ∉ Lo)
    (hle : C.card ≤ Lo.card) : C'.card ≤ Lo'.card := by
  by_cases hx : x ∉ C ∧ x ∈ C'
  · have h1 : C'.card ≤ C.card + 1 :=
      (Finset.card_le_card hC).trans (Finset.card_insert_le _ _)
    have h2 : insert i Lo ⊆ Lo' := Finset.insert_subset (hnew hx.1 hx.2) hL
    have h3 := Finset.card_le_card h2
    rw [Finset.card_insert_of_notMem hi] at h3
    omega
  · have hsub : C' ⊆ C := by
      intro y hy
      rcases Finset.mem_insert.mp (hC hy) with h | h
      · subst h; by_contra hc; exact hx ⟨hc, hy⟩
      · exact h
    exact (Finset.card_le_card hsub).trans (hle.trans (Finset.card_le_card hL))

/-- The invariant after an agent acts at its node. -/
lemma inv_of_act (s : VState S W D k) (hs : Inv s) (i : Fin k) (x : ℤ)
    (hxpos : s.c.pos i = some x) (hhere : s.c.status i = .here)
    (c' : Config (Option ℤ) S W D k) (d' : Dec D) (cl' ch' : ℤ)
    (hpos : c'.pos = s.c.pos) (hst : ∀ j, j ≠ i → c'.status j = s.c.status j)
    (hDI : DInv d' cl' ch') (hext : Ext s.d d') (hcl : cl' ≤ s.cl) (hch : s.ch ≤ ch')
    (hti : ∀ p, c'.status i = .transit p → p.val < 3 ∧ Decided d' x p)
    (hC : completed d' cl' ch' ⊆ insert x (completed s.d s.cl s.ch))
    (hnew : x ∉ completed s.d s.cl s.ch → x ∈ completed d' cl' ch' → HubBound d' c' i) :
    Inv ⟨c', d', cl', ch'⟩ := by
  refine ⟨hDI, fun j => ?_, fun j p hp => ?_, ?_⟩
  · obtain ⟨y, hy, hr⟩ := hs.pos j
    exact ⟨y, by rw [hpos]; exact hy, reach_mono hr hext hcl hch⟩
  · by_cases hj : j = i
    · subst hj
      obtain ⟨h1, h2⟩ := hti p hp
      exact ⟨x, by rw [hpos]; exact hxpos, h1, h2⟩
    · rw [hst j hj] at hp
      obtain ⟨y, hy, h1, h2⟩ := hs.transit j p hp
      exact ⟨y, by rw [hpos]; exact hy, h1, decided_mono h2 hext⟩
  · have hiL : i ∉ lost s.d s.c := by
      simp only [lost, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      refine ⟨by rw [hhere]; simp, ?_⟩
      rintro ⟨y, p, -, hp, -⟩
      rw [hhere] at hp; cases hp
    have hL : lost s.d s.c ⊆ lost d' c' := by
      intro j hj
      have hji : j ≠ i := fun h => hiL (h ▸ hj)
      simp only [lost, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases hj with hj | hj
      · left; rw [hst j hji]; exact hj
      · right; exact hubBound_mono hj hext (by rw [hpos]) (hst j hji)
    exact count_step hC (fun h1 h2 => by
      simp only [lost, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr (hnew h1 h2)) hL hiL hs.count

lemma viewOf_vnet (d d' : Dec D) (c : Config (Option ℤ) S W D k) (i : Fin k) :
    viewOf (vnet hD d) c i = viewOf (vnet hD d') c i := rfl

/-- **The adversary's play keeps the invariant.** -/
theorem inv_vstep (s : VState S W D k) (hs : Inv s) (e : Fin k × Bool) :
    Inv (vstep hD P s e) := by
  obtain ⟨i, b⟩ := e
  by_cases hact : b = true ∧ s.c.status i = .here
  · obtain ⟨rfl, hhere⟩ := hact
    obtain ⟨x, hxpos, hxr⟩ := hs.pos i
    have hstep : ∀ d₁ : Dec D, step (vnet hD d₁) none P s.c (i, true) =
        actStep (vnet hD d₁) P s.c i := fun d₁ => step_here _ _ _ _ i hhere
    have hother : ∀ (d₁ : Dec D) j, j ≠ i →
        (actStep (vnet hD d₁) P s.c i).status j = s.c.status j := by
      intro d₁ j hj; simp [actStep, Function.update_of_ne hj]
    have hposA : ∀ d₁ : Dec D, (actStep (vnet hD d₁) P s.c i).pos = s.c.pos := fun _ => rfl
    have hstatusA : ∀ d₁ : Dec D, (actStep (vnet hD d₁) P s.c i).status i =
        afterAct (vnet hD d₁) (some x)
          (P.act (s.c.state i) (viewOf (vnet hD s.d) s.c i)).2.2 := by
      intro d₁; simp [actStep, hxpos, viewOf_vnet hD d₁ s.d]
    rcases hA : (P.act (s.c.state i) (viewOf (vnet hD s.d) s.c i)).2.2 with _ | p | o
    · -- the agent waits
      have hv : vdec hD P s (i, true) = (s.d, s.cl, s.ch) := by
        unfold vdec; simp [hhere, hxpos, hA]
      simp only [vstep, hv, hstep]
      refine inv_of_act s hs i x hxpos hhere _ s.d s.cl s.ch (hposA _) (hother _) hs.dinv
        ⟨fun _ _ h => h, fun _ h => h⟩ le_rfl le_rfl (fun p hp => ?_) (Finset.subset_insert _ _)
        (fun h1 h2 => absurd h2 h1)
      rw [hstatusA, hA] at hp; simp [afterAct] at hp
    · -- the agent leaves through the port `p`
      by_cases hp3 : p.val < 3
      · have hv : vdec hD P s (i, true) = decideG s.d s.cl s.ch x p := by
          unfold vdec; simp [hhere, hxpos, hA, hp3]
        obtain ⟨hDI, hext, hcl, hch, hdec, hC, hnew⟩ :=
          decideG_good s.d s.cl s.ch x p hs.dinv hxr hp3
        simp only [vstep, hv, hstep]
        have hti : (actStep (vnet hD (decideG s.d s.cl s.ch x p).1) P s.c i).status i =
            .transit p := by
          rw [hstatusA, hA]; simp [afterAct, vnet, hp3]
        refine inv_of_act s hs i x hxpos hhere _ _ _ _ (hposA _) (hother _) hDI hext hcl hch
          (fun q hq => ?_) hC (fun h1 h2 => ⟨x, p, by rw [hposA]; exact hxpos, hti, hnew h1 h2⟩)
        rw [hti] at hq; cases hq; exact ⟨hp3, hdec⟩
      · have hv : vdec hD P s (i, true) = (s.d, s.cl, s.ch) := by
          unfold vdec; simp [hhere, hxpos, hA, hp3]
        simp only [vstep, hv, hstep]
        refine inv_of_act s hs i x hxpos hhere _ s.d s.cl s.ch (hposA _) (hother _) hs.dinv
          ⟨fun _ _ h => h, fun _ h => h⟩ le_rfl le_rfl (fun q hq => ?_) (Finset.subset_insert _ _)
          (fun h1 h2 => absurd h2 h1)
        rw [hstatusA, hA] at hq; simp [afterAct, vnet, hp3] at hq
    · -- the agent terminates
      have hv : vdec hD P s (i, true) = (s.d, s.cl, s.ch) := by
        unfold vdec; simp [hhere, hxpos, hA]
      simp only [vstep, hv, hstep]
      refine inv_of_act s hs i x hxpos hhere _ s.d s.cl s.ch (hposA _) (hother _) hs.dinv
        ⟨fun _ _ h => h, fun _ h => h⟩ le_rfl le_rfl (fun p hp => ?_) (Finset.subset_insert _ _)
        (fun h1 h2 => absurd h2 h1)
      rw [hstatusA, hA] at hp; simp [afterAct] at hp
  · have hv : vdec hD P s (i, b) = (s.d, s.cl, s.ch) := by unfold vdec; rw [if_neg hact]
    simp only [vstep, hv]
    cases b with
    | false => simpa using hs
    | true =>
      cases hst : s.c.status i with
      | here => exact absurd ⟨rfl, hst⟩ hact
      | dead => rw [step_dead _ _ _ _ i hst]; exact hs
      | done o => rw [step_done _ _ _ _ i o hst]; exact hs
      | transit p =>
        rw [step_transit _ _ _ _ i p hst]
        obtain ⟨x, hxpos, hp3, hdec⟩ := hs.transit i p hst
        obtain ⟨-, hxr⟩ := hs.pos i
        have hxr' : Reach s.d s.cl s.ch x := by
          obtain ⟨y, hy, hr⟩ := hs.pos i; rw [hxpos] at hy; cases hy; exact hr
        unfold arriveStep
        rw [hxpos]
        by_cases hn : (vnet hD s.d).nbr (some x) p = none
        · -- the agent is destroyed by the black hole
          rw [if_pos hn]
          refine ⟨hs.dinv, hs.pos, fun j q hq => ?_, ?_⟩
          · by_cases hj : j = i
            · subst hj; simp at hq
            · simp [Function.update_of_ne hj] at hq; exact hs.transit j q hq
          · refine hs.count.trans (Finset.card_le_card fun j hj => ?_)
            simp only [lost, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            by_cases hji : j = i
            · subst hji; left; simp
            · rcases hj with hj | ⟨y, q, h1, h2, h3⟩
              · left; simpa [Function.update_of_ne hji] using hj
              · right; exact ⟨y, q, h1, by simpa [Function.update_of_ne hji] using h2, h3⟩
        · -- the agent arrives at a ring node
          obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hn
          rw [hy, if_neg (by simp)]
          have hyr := target_reach hD s.d s.cl s.ch hs.dinv x p hxr' hp3 hdec y hy
          refine ⟨hs.dinv, fun j => ?_, fun j q hq => ?_, ?_⟩
          · by_cases hj : j = i
            · subst hj; exact ⟨y, by simp, hyr⟩
            · obtain ⟨z, hz, hr⟩ := hs.pos j
              exact ⟨z, by simp [Function.update_of_ne hj, hz], hr⟩
          · by_cases hj : j = i
            · subst hj; simp at hq
            · simp only [Function.update_of_ne hj] at hq
              obtain ⟨z, hz, h1, h2⟩ := hs.transit j q hq
              exact ⟨z, by simp [Function.update_of_ne hj, hz], h1, h2⟩
          · have hiL : i ∉ lost s.d s.c := by
              simp only [lost, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
              refine ⟨by rw [hst]; simp, ?_⟩
              rintro ⟨z, q, hz, hq, hh⟩
              rw [hxpos] at hz; cases hz
              rw [hst] at hq; cases hq
              have := (vnet_hub hD s.d hs.dinv.valid_hub x p hh p hp3).mpr rfl
              rw [hy] at this; cases this
            refine hs.count.trans (Finset.card_le_card fun j hj => ?_)
            have hji : j ≠ i := fun h => hiL (h ▸ hj)
            simp only [lost, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            rcases hj with hj | ⟨z, q, h1, h2, h3⟩
            · left; simpa [Function.update_of_ne hji] using hj
            · right
              exact ⟨z, q, by simpa [Function.update_of_ne hji] using h1,
                by simpa [Function.update_of_ne hji] using h2, h3⟩

end Preservation

/-! ### Along the whole play -/

section Play

variable {S W : Type*} {D k : ℕ} (hD : 3 ≤ D) (P : Protocol S W D) (σ : ℕ → Fin k × Bool)

lemma inv_init : Inv (⟨init P (some 0), Dec.empty, 0, 0⟩ : VState S W D k) := by
  refine ⟨⟨le_rfl, le_rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun x => ?_, fun h => absurd h (by simp),
    fun h => absurd h (by simp), fun x p hp => by simp [Dec.empty] at hp,
    fun p hp => by simp [Dec.empty] at hp⟩, fun i => ⟨0, rfl, by simp [Reach]⟩,
    fun i p hp => by simp [init] at hp, ?_⟩
  · simp [Dec.empty]
  · simp [completed, Dec.empty]

lemma inv_vrun (t : ℕ) : Inv (vrun hD P σ t) := by
  induction t with
  | zero => exact inv_init P
  | succ t ih => exact inv_vstep hD P _ ih (σ t)

/-- The decisions of one event extend the previous ones, and the interval grows. -/
lemma vdec_mono (s : VState S W D k) (hs : Inv s) (e : Fin k × Bool) :
    Ext s.d (vdec hD P s e).1 ∧ (vdec hD P s e).2.1 ≤ s.cl ∧ s.ch ≤ (vdec hD P s e).2.2 := by
  unfold vdec
  split_ifs with h
  · obtain ⟨x, hx, hr⟩ := hs.pos e.1
    rcases hA : (P.act (s.c.state e.1) (viewOf (vnet hD s.d) s.c e.1)).2.2 with _ | p | o
    · simp only [hx, hA]; exact ⟨⟨fun _ _ h => h, fun _ h => h⟩, le_rfl, le_rfl⟩
    · simp only [hx, hA]
      split_ifs with hp
      · obtain ⟨-, h2, h3, h4, -⟩ := decideG_good _ _ _ _ _ hs.dinv hr hp
        exact ⟨h2, h3, h4⟩
      · exact ⟨⟨fun _ _ h => h, fun _ h => h⟩, le_rfl, le_rfl⟩
    · simp only [hx, hA]; exact ⟨⟨fun _ _ h => h, fun _ h => h⟩, le_rfl, le_rfl⟩
  · exact ⟨⟨fun _ _ h => h, fun _ h => h⟩, le_rfl, le_rfl⟩

lemma ext_trans {d₁ d₂ d₃ : Dec D} (h₁ : Ext d₁ d₂) (h₂ : Ext d₂ d₃) : Ext d₁ d₃ :=
  ⟨fun y q h => h₂.1 y q (h₁.1 y q h), fun q h => h₂.2 q (h₁.2 q h)⟩

/-- Decisions are never revised, and the interval of completed nodes only grows. -/
lemma vrun_mono {t t' : ℕ} (h : t ≤ t') :
    Ext (vrun hD P σ t).d (vrun hD P σ t').d ∧ (vrun hD P σ t').cl ≤ (vrun hD P σ t).cl ∧
      (vrun hD P σ t).ch ≤ (vrun hD P σ t').ch := by
  induction h with
  | refl => exact ⟨⟨fun _ _ h => h, fun _ h => h⟩, le_rfl, le_rfl⟩
  | step _ ih =>
    obtain ⟨h1, h2, h3⟩ := vdec_mono hD P _ (inv_vrun hD P σ _) (σ _)
    exact ⟨ext_trans ih.1 h1, h2.trans ih.2.1, ih.2.2.trans h3⟩

/-- **At most `k` completed nodes**: each completed node has destroyed (or is destroying) an
agent of its own. -/
lemma width_le (s : VState S W D k) (hs : Inv s) (hk : 0 < k) : s.ch - s.cl + 1 ≤ k := by
  have hc := hs.count
  have hlost : (lost s.d s.c).card ≤ k := by
    simpa using Finset.card_le_univ (lost s.d s.c)
  by_cases h0 : s.d.hub 0 = none
  · obtain ⟨h1, h2, -⟩ := hs.dinv.hub0none h0
    rw [h1, h2]
    omega
  · have hall : completed s.d s.cl s.ch = Finset.Icc s.cl s.ch := by
      ext x
      simp only [completed, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, (hs.dinv.hubiff x).mpr ⟨h.1, h.2, h0⟩⟩
    rw [hall, Int.card_Icc] at hc
    omega

end Play

/-! ### The spoked line and the final graph agree where the agents go -/

section Agree

variable {D : ℕ} (hD : 3 ≤ D)

lemma Spoke.prevP_JF (A : Spoke D) {x : ℤ} (hx : A.inJF x) :
    A.prevP x = if 0 < x then 0 else if x < 0 then 3 - A.hv x else 3 - A.h0 - A.o0 := by
  simp [Spoke.prevP, hx]

lemma Spoke.nextP_JF (A : Spoke D) {x : ℤ} (hx : A.inJF x) :
    A.nextP x = if 0 < x then 3 - A.hv x else if x < 0 then 0 else A.o0 := by
  simp [Spoke.nextP, hx]

lemma hvd_ext {d dI : Dec D} (h : Ext d dI) {y : ℤ} (hy : d.hub y ≠ none) : d.hvd y = dI.hvd y := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hy
  unfold Dec.hvd; rw [hq, h.1 y q hq]

lemma h0d_ext {d dI : Dec D} (h : Ext d dI) (hy : d.hub 0 ≠ none) : d.h0d = dI.h0d := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hy
  unfold Dec.h0d; rw [hq, h.1 0 q hq]

lemma o0d_ext {d dI : Dec D} (h : Ext d dI) (hy : d.hub 0 ≠ none) (ho : d.on0 ≠ none) :
    d.o0d = dI.o0d := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp ho
  unfold Dec.o0d; rw [hq, h.2 q hq, h0d_ext h hy]

lemma Dec.vprev_lt (d : Dec D) (x : ℤ) : d.vprev x < 3 := (d.vroles x).1

lemma Dec.vnext_lt (d : Dec D) (x : ℤ) : d.vnext x < 3 := (d.vroles x).2.1

/-- **Agreement, port by port.**  At a node within reach, through a decided port, the spoked
line and the final graph lead to the same node, with the same label at the other end. -/
lemma agree (A : Spoke D) (d dI : Dec D) (hA : A.hv = dI.hvd ∧ A.h0 = dI.h0d ∧ A.o0 = dI.o0d)
    (hext : Ext d dI) (cl ch : ℤ) (hI : DInv d cl ch) (hJ : ∀ y, d.hub y ≠ none → A.inJ y)
    (hcl : A.L ≤ cl - 1) (hch : ch + 1 ≤ A.L + A.Δ + 1)
    (x : ℤ) (hx : Reach d cl ch x) (p : Fin D) (hp : p.val < 3) (hdec : Decided d x p) :
    (vnet hD d).nbr (some x) p = A.nbrR x p.val ∧
      ((vnet hD d).nbr (some x) p ≠ none →
        ((vnet hD d).rev (some x) p).val = A.revR x p.val) := by
  obtain ⟨hAv, hA0, hAo⟩ := hA
  have hm := A.hm; have hΔ := A.hΔ; have hL1 := A.hL1; have hL2 := A.hL2
  have hcl0 := hI.cl_le; have hch0 := hI.ch_ge
  obtain ⟨hx1, hx2, hx3⟩ := hx
  have hxJF : A.inJF x := ⟨by omega, by omega⟩
  have hsucc : ∀ y, y ≤ A.L + A.Δ + 1 → A.succ y = y + 1 := fun y hy => by
    unfold Spoke.succ; rw [if_neg (by omega)]
  have hpred : ∀ y, y ≠ A.L → A.pred y = y - 1 := fun y hy => by
    unfold Spoke.pred; rw [if_neg hy]
  have hJF : ∀ y, A.L ≤ y → y ≤ A.L + A.Δ + 1 → A.inJF y := fun y h1 h2 => ⟨h1, h2⟩
  have dv1 := d.hvd_cases; have dv2 := d.h0d_lt; have dv3 := d.o0d_spec
  have iv1 := dI.hvd_cases; have iv2 := dI.h0d_lt; have iv3 := dI.o0d_spec
  rcases lt_trichotomy x 0 with hneg | hzero | hpos
  · -- a node on the left side
    obtain ⟨hh0, hon⟩ := hx3 (by omega)
    by_cases hp0 : p.val = 0
    · -- back towards the home base
      have hvp : d.vprev x = 3 - d.hvd x := by simp [Dec.vprev, hneg, not_lt.mpr hneg.le]
      have hvn : d.vnext x = 0 := by simp [Dec.vnext, hneg, not_lt.mpr hneg.le]
      have hAp : A.prevP x = 3 - dI.hvd x := by
        rw [A.prevP_JF hxJF, hAv]; simp [hneg, not_lt.mpr hneg.le]
      have hAn : A.nextP x = 0 := by rw [A.nextP_JF hxJF]; simp [hneg, not_lt.mpr hneg.le]
      have hnb : (vnet hD d).nbr (some x) p = some (x + 1) := by
        rw [vnet_nbr, hvp, hvn, if_neg (by have := dv1 x; omega), if_pos hp0]
      refine ⟨?_, fun _ => ?_⟩
      · rw [hnb, Spoke.nbrR, hAp, hAn, if_neg (by have := iv1 x; omega), if_pos hp0,
          hsucc x (by omega)]
      · rw [vnet_rev, hvp, hvn, if_neg (by have := dv1 x; omega), if_pos hp0, Spoke.revR, hAp, hAn,
          if_neg (by have := iv1 x; omega), if_pos hp0, hsucc x (by omega),
          A.prevP_JF (hJF _ (by omega) (by omega)), hAv, hA0, hAo]
        rw [port_val hD (Dec.vprev_lt _ _)]
        unfold Dec.vprev
        by_cases hx1' : x + 1 < 0
        · have hdec' : d.hub (x + 1) ≠ none := (hI.hubiff _).mpr ⟨by omega, by omega, hh0⟩
          simp [hx1', not_lt.mpr hx1'.le, hvd_ext hext hdec']
        · have : x + 1 = 0 := by omega
          simp [this, h0d_ext hext hh0, o0d_ext hext hh0 hon]
    · -- through a decided port: to the black hole, or onwards
      have hdx := hdec.1 (by omega) hp0
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hdx
      have hqv := hI.valid_hub x q hq
      have hq0 := hqv.2 (by omega)
      have hvq : d.hvd x = q.val := d.hvd_of x q hq (by omega)
      have hIq : dI.hvd x = q.val := by rw [← hvd_ext hext hdx, hvq]
      have hvp : d.vprev x = 3 - q.val := by simp [Dec.vprev, hneg, not_lt.mpr hneg.le, hvq]
      have hvn : d.vnext x = 0 := by simp [Dec.vnext, hneg, not_lt.mpr hneg.le]
      have hAp : A.prevP x = 3 - q.val := by
        rw [A.prevP_JF hxJF, hAv]; simp [hneg, not_lt.mpr hneg.le, hIq]
      have hAn : A.nextP x = 0 := by rw [A.nextP_JF hxJF]; simp [hneg, not_lt.mpr hneg.le]
      have hxJ := hJ x hdx
      by_cases hpq : p.val = q.val
      · have hnb : (vnet hD d).nbr (some x) p = none := by
          rw [vnet_nbr, hvp, hvn, if_neg (by omega), if_neg hp0]
        refine ⟨?_, fun h => absurd hnb h⟩
        rw [hnb, Spoke.nbrR, hAp, hAn, if_neg (by omega), if_neg hp0, if_pos hxJ]
      · have hxL : x ≠ A.L := by unfold Spoke.inJ at hxJ; omega
        refine ⟨?_, fun _ => ?_⟩
        · rw [vnet_nbr, hvp, if_pos (by omega), Spoke.nbrR, hAp, if_pos (by omega), hpred x hxL]
        · rw [vnet_rev, hvp, if_pos (by omega), Spoke.revR, hAp, if_pos (by omega), hpred x hxL,
            A.nextP_JF (hJF _ (by unfold Spoke.inJ at hxJ; omega) (by omega))]
          rw [port_val hD (Dec.vnext_lt _ _)]
          have h1 : ¬ (0 < x - 1) := by omega
          have h2 : x - 1 < 0 := by omega
          simp only [Dec.vnext, h1, h2, ite_false, ite_true]
  · -- the home base
    subst hzero
    obtain ⟨hh0, hon0⟩ := hdec.2 rfl
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hh0
    have hqv := (hI.valid_hub 0 q hq).1
    have hvq : d.h0d = q.val := d.h0d_of q hq hqv
    have hIq : dI.h0d = q.val := by rw [← h0d_ext hext hh0, hvq]
    have h0J : A.inJ 0 := ⟨by omega, by omega⟩
    have h0JF : A.inJF 0 := ⟨by omega, by omega⟩
    by_cases hpq : p = q
    · subst hpq
      have hnb : (vnet hD d).nbr (some 0) p = none := by
        rw [vnet_none_iff hD d 0 p hp]; simp [hubLabel, hvq]
      refine ⟨?_, fun h => absurd hnb h⟩
      rw [hnb, Spoke.nbrR, A.prevP_JF h0JF, A.nextP_JF h0JF, hA0, hAo, hIq]
      simp only [lt_irrefl, if_false]
      rw [if_neg (by have := iv3; omega), if_neg (by have := iv3; omega), if_pos h0J]
    · have hon := hon0 (fun h => hpq (by rw [hq] at h; exact (Option.some_injective _ h).symm))
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hon
      obtain ⟨hr3, hrq, -⟩ := hI.valid_on0 r hr
      have hrq' : r.val ≠ q.val := fun h => hrq (by rw [hq, Fin.ext h])
      have hvo : d.o0d = r.val := d.o0d_of r hr hr3 (by rw [hvq]; exact hrq')
      have hIo : dI.o0d = r.val := by rw [← o0d_ext hext hh0 hon, hvo]
      have hpq' : p.val ≠ q.val := fun h => hpq (Fin.ext h)
      have hvp : d.vprev 0 = 3 - q.val - r.val := by simp [Dec.vprev, hvq, hvo]
      have hvn : d.vnext 0 = r.val := by simp [Dec.vnext, hvo]
      have hAp : A.prevP 0 = 3 - q.val - r.val := by
        rw [A.prevP_JF h0JF, hA0, hAo, hIq, hIo]; simp
      have hAn : A.nextP 0 = r.val := by rw [A.nextP_JF h0JF, hAo, hIo]; simp
      have h0L : (0 : ℤ) ≠ A.L := by omega
      by_cases hpr : p.val = r.val
      · refine ⟨?_, fun _ => ?_⟩
        · rw [vnet_nbr, hvp, hvn, if_neg (by omega), if_pos hpr, Spoke.nbrR, hAp, hAn,
            if_neg (by omega), if_pos hpr, hsucc 0 (by omega)]
        · rw [vnet_rev, hvp, hvn, if_neg (by omega), if_pos hpr, Spoke.revR, hAp, hAn,
            if_neg (by omega), if_pos hpr, hsucc 0 (by omega),
            A.prevP_JF (hJF _ (by omega) (by omega))]
          rw [port_val hD (Dec.vprev_lt _ _)]
          simp [Dec.vprev]
      · have hp3qr : p.val = 3 - q.val - r.val := by omega
        refine ⟨?_, fun _ => ?_⟩
        · rw [vnet_nbr, hvp, if_pos hp3qr, Spoke.nbrR, hAp, if_pos hp3qr, hpred 0 h0L]
        · rw [vnet_rev, hvp, if_pos hp3qr, Spoke.revR, hAp, if_pos hp3qr, hpred 0 h0L,
            A.nextP_JF (hJF _ (by omega) (by omega))]
          rw [port_val hD (Dec.vnext_lt _ _)]
          simp [Dec.vnext]
  · -- a node on the right side
    obtain ⟨hh0, hon⟩ := hx3 (by omega)
    have hxL : x ≠ A.L := by omega
    by_cases hp0 : p.val = 0
    · -- back towards the home base
      have hvp : d.vprev x = 0 := by simp [Dec.vprev, hpos]
      have hAp : A.prevP x = 0 := by rw [A.prevP_JF hxJF]; simp [hpos]
      refine ⟨?_, fun _ => ?_⟩
      · rw [vnet_nbr, hvp, if_pos hp0, Spoke.nbrR, hAp, if_pos hp0, hpred x hxL]
      · rw [vnet_rev, hvp, if_pos hp0, Spoke.revR, hAp, if_pos hp0, hpred x hxL,
          A.nextP_JF (hJF _ (by omega) (by omega)), hAv, hAo]
        rw [port_val hD (Dec.vnext_lt _ _)]
        unfold Dec.vnext
        by_cases hx1' : 0 < x - 1
        · have hdec' : d.hub (x - 1) ≠ none := (hI.hubiff _).mpr ⟨by omega, by omega, hh0⟩
          simp only [hx1', ite_true, hvd_ext hext hdec']
        · have h2 : ¬ (x - 1 < 0) := by omega
          simp only [hx1', h2, ite_false, o0d_ext hext hh0 hon]
    · have hdx := hdec.1 (by omega) hp0
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hdx
      have hqv := hI.valid_hub x q hq
      have hq0 := hqv.2 (by omega)
      have hvq : d.hvd x = q.val := d.hvd_of x q hq (by omega)
      have hIq : dI.hvd x = q.val := by rw [← hvd_ext hext hdx, hvq]
      have hvp : d.vprev x = 0 := by simp [Dec.vprev, hpos]
      have hvn : d.vnext x = 3 - q.val := by simp [Dec.vnext, hpos, hvq]
      have hAp : A.prevP x = 0 := by rw [A.prevP_JF hxJF]; simp [hpos]
      have hAn : A.nextP x = 3 - q.val := by rw [A.nextP_JF hxJF, hAv]; simp [hpos, hIq]
      have hxJ := hJ x hdx
      by_cases hpq : p.val = q.val
      · have hnb : (vnet hD d).nbr (some x) p = none := by
          rw [vnet_nbr, hvp, hvn, if_neg hp0, if_neg (by omega)]
        refine ⟨?_, fun h => absurd hnb h⟩
        rw [hnb, Spoke.nbrR, hAp, hAn, if_neg hp0, if_neg (by omega), if_pos hxJ]
      · have hxs : x ≤ A.L + A.Δ := hxJ.2
        refine ⟨?_, fun _ => ?_⟩
        · rw [vnet_nbr, hvp, hvn, if_neg hp0, if_pos (by omega), Spoke.nbrR, hAp, hAn,
            if_neg hp0, if_pos (by omega), hsucc x (by omega)]
        · rw [vnet_rev, hvp, hvn, if_neg hp0, if_pos (by omega), Spoke.revR, hAp, hAn,
            if_neg hp0, if_pos (by omega), hsucc x (by omega),
            A.prevP_JF (hJF _ (by omega) (by omega))]
          rw [port_val hD (Dec.vprev_lt _ _)]
          simp [Dec.vprev, show 0 < x + 1 by omega]

end Agree

/-! ### The end of the play: the final graph -/

section Final

variable {S W : Type*} {D k : ℕ} (hD : 3 ≤ D) (P : Protocol S W D) (σ : ℕ → Fin k × Bool)

/-- **The interval of completed nodes stops growing**: there is an instant after which it is
the largest it will ever be. -/
lemma exists_hull (hk : 0 < k) : ∃ tm, ∀ t, (vrun hD P σ tm).cl ≤ (vrun hD P σ t).cl ∧
    (vrun hD P σ t).ch ≤ (vrun hD P σ tm).ch := by
  set q : ℕ → ℕ := fun t => ((vrun hD P σ t).ch - (vrun hD P σ t).cl).toNat with hq
  have hqk : ∀ t, q t ≤ k := fun t => by
    have := width_le _ (inv_vrun hD P σ t) hk
    simp only [hq]; omega
  set N := Nat.findGreatest (fun n => ∃ t, q t = n) k
  have hN : ∃ t, q t = N := Nat.findGreatest_spec (P := fun n => ∃ t, q t = n) (Nat.zero_le k)
    ⟨0, by simp [hq, vrun]⟩
  obtain ⟨tm, htm⟩ := hN
  have hle : ∀ t, q t ≤ N := fun t =>
    Nat.le_findGreatest (P := fun n => ∃ t, q t = n) (hqk t) ⟨t, rfl⟩
  refine ⟨tm, fun t => ?_⟩
  obtain ⟨-, h1, h2⟩ := vrun_mono hD P σ (le_max_left t tm)
  obtain ⟨-, h3, h4⟩ := vrun_mono hD P σ (le_max_right t tm)
  have hb := hle (max t tm)
  have hi1 := (inv_vrun hD P σ tm).dinv
  have hi2 := (inv_vrun hD P σ (max t tm)).dinv
  have hc1 := hi1.cl_le; have hc2 := hi1.ch_ge; have hc3 := hi2.cl_le; have hc4 := hi2.ch_ge
  simp only [hq] at hb htm
  constructor <;> omega

/-- The final decisions: every decision ever taken. -/
def dinf : Dec D where
  hub := fun x =>
    if h : ∃ t, (vrun hD P σ t).d.hub x ≠ none then (vrun hD P σ (Nat.find h)).d.hub x else none
  on0 := if h : ∃ t, (vrun hD P σ t).d.on0 ≠ none then (vrun hD P σ (Nat.find h)).d.on0 else none

lemma ext_dinf (t : ℕ) : Ext (vrun hD P σ t).d (dinf hD P σ) := by
  constructor
  · intro y q hq
    have hex : ∃ t, (vrun hD P σ t).d.hub y ≠ none := ⟨t, by rw [hq]; simp⟩
    simp only [dinf, dif_pos hex]
    obtain ⟨q', hq'⟩ := Option.ne_none_iff_exists'.mp (Nat.find_spec hex)
    have hle : Nat.find hex ≤ t := Nat.find_min' hex (by rw [hq]; simp)
    have := (vrun_mono hD P σ hle).1.1 y q' hq'
    rw [hq] at this
    rw [hq', this]
  · intro q hq
    have hex : ∃ t, (vrun hD P σ t).d.on0 ≠ none := ⟨t, by rw [hq]; simp⟩
    simp only [dinf, dif_pos hex]
    obtain ⟨q', hq'⟩ := Option.ne_none_iff_exists'.mp (Nat.find_spec hex)
    have hle : Nat.find hex ≤ t := Nat.find_min' hex (by rw [hq]; simp)
    have := (vrun_mono hD P σ hle).1.2 q' hq'
    rw [hq] at this
    rw [hq', this]

end Final


/-! ## Theorem 3.4: `Δ + 1` agents are necessary -/

lemma Spoke.toV_val (A : Spoke D) (y : Option A.Win) : A.toV (Option.map Subtype.val y) = y := by
  cases y with
  | none => rfl
  | some w => rw [Option.map_some, A.toV_some w.1 ((A.mem_win w.1).mp w.2)]

/-- **Theorem 3.4 of [Dobrev2006Searching]** (the case `3 ≤ Δ ≤ n - 4`): "There is an `n` node
graph `G` with maximum degree `3 ≤ Δ ≤ n - 4` such that, without topological information, any
algorithm for locating the black hole in arbitrary networks needs at least `Δ + 1` agents
in `G`."

For every protocol (that may know `n` and `Δ`: it is chosen once `n` and `Δ` are fixed) and
every team of at most `Δ` agents, there is a simple 2-connected port-labelled graph of `n`
nodes and maximum degree `Δ`, a home base and a position of the black hole on which the
protocol does not solve the black hole search.

The proof is the paper's adversary argument (§3.1.2): the adversary plays on the spoked ring
(`vrun`), sending to the black hole the first agent that leaves a node through a port other than
the one through which the node was first entered; each such *completion* costs an agent
(`width_le`), so at most `k ≤ Δ` nodes are completed, and they form an interval containing the
home base (`exists_hull`).  The graph `G` of the paper (Figure 2(b): the black hole keeps its
links to `Δ` consecutive ring nodes containing the completed ones, and the two neighbours of
these are joined by a chord) is `Spoke.graph`; the protocol cannot tell it from the spoked ring
(`agree`, `simRel_step`), so its execution on `G` never visits the ring node opposite to the home
base.  Then two nodes stay unexplored, and Lemma 2.1 (`lemma2_1`) concludes: either the
execution with the black hole at the hub is never solved, or the execution with the black hole
at the opposite node is never solved.

Stated for any output criterion `Ok` that decodes uniquely (`Decodes`): the argument reads the
goal only through Lemma 2.1 (`lemma2_1_by`).  `theorem3_4` (port path) and `theorem3_4_cover`
(covering walk) are its instances. -/
theorem theorem3_4_by {S W : Type*} (n Δ D : ℕ)
    (Ok : ∀ V : Type, Net V D → V → V → List (Fin D) → Prop)
    (hOk : ∀ (V : Type) (N : Net V D), Decodes (Ok V N))
    (hΔ : 3 ≤ Δ) (hn : Δ + 4 ≤ n) (hDΔ : Δ ≤ D)
    (P : Protocol S W D) (k : ℕ) (hk : k ≤ Δ) :
    ∃ (V : Type) (_ : Fintype V) (G : PortGraph V D) (h b : V),
      Fintype.card V = n ∧ TwoConnected G ∧ MaxDegreeLE G Δ ∧ (∃ x, G.degree x = Δ) ∧
      NoLoops G ∧ b ≠ h ∧ ¬ SolvesBy (Ok V) G h b P k := by
  have hD : 3 ≤ D := by omega
  by_cases hk0 : k = 0
  · subst hk0
    let A : Spoke D :=
      { m := n - 1, Δ := Δ, L := -1, hv := fun _ => 1, h0 := 0, o0 := 1, hΔ := hΔ,
        hm := by omega, hD := hDΔ, hL1 := by norm_num, hL2 := by omega,
        hhv := fun _ => Or.inl rfl, h03 := by norm_num, o03 := by norm_num, ho := by norm_num }
    refine ⟨Option A.Win, inferInstance, A.graph, A.toV (some 0), none, ?_, A.twoConnected,
      A.maxDegree, ⟨none, A.degree_hub⟩, A.noLoops, ?_, not_solvesBy_zero _ _ _ _ _⟩
    · rw [A.card_graph]; show n - 1 + 1 = n; omega
    · have h0w : A.InWin 0 := by
        have hm : A.m = n - 1 := rfl
        have hL : A.L = -1 := rfl
        unfold Spoke.InWin; rw [hm, hL]; omega
      rw [A.toV_some 0 h0w]
      simp
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    set σ := roundRobin k hkpos with hσ
    obtain ⟨tm, htm⟩ := exists_hull hD P σ hkpos
    have hI := inv_vrun hD P σ tm
    have hw := width_le _ hI hkpos
    have hcl0 := hI.dinv.cl_le
    have hch0 := hI.dinv.ch_ge
    set dI := dinf hD P σ
    let A : Spoke D :=
      { m := n - 1, Δ := Δ, L := (vrun hD P σ tm).cl - 1, hv := dI.hvd, h0 := dI.h0d,
        o0 := dI.o0d, hΔ := hΔ, hm := by omega, hD := hDΔ, hL1 := by omega,
        hL2 := by omega, hhv := dI.hvd_cases, h03 := dI.h0d_lt, o03 := dI.o0d_spec.1,
        ho := dI.o0d_spec.2.symm }
    have hAL : A.L = (vrun hD P σ tm).cl - 1 := rfl
    have hAΔ : A.Δ = Δ := rfl
    have hAm : A.m = n - 1 := rfl
    -- every agent stays within the nodes of degree three of the final graph
    have hreach : ∀ t i, ∃ x, (vrun hD P σ t).c.pos i = some x ∧ Reach (vrun hD P σ t).d
        (vrun hD P σ t).cl (vrun hD P σ t).ch x ∧ A.L ≤ x ∧ x ≤ A.L + A.Δ + 1 := by
      intro t i
      obtain ⟨x, hx, hr⟩ := (inv_vrun hD P σ t).pos i
      obtain ⟨h1, h2⟩ := htm t
      refine ⟨x, hx, hr, ?_, ?_⟩
      · have := hr.1; rw [hAL]; omega
      · have := hr.2.1; rw [hAL, hAΔ]; omega
    have hwin : ∀ x, A.L ≤ x → x ≤ A.L + A.Δ + 1 → A.InWin x := fun x h1 h2 => by
      unfold Spoke.InWin; have := A.hm; omega
    set h₂ := A.toV (some 0)
    -- the execution on the final graph is the image of the adversary's play
    have hsim : ∀ t, SimRel A.toV (Option.map Subtype.val) (vrun hD P σ t).c
        (run (net A.graph) none h₂ P σ t) := by
      intro t
      induction t with
      | zero => exact simRel_init P _ _ _ _ rfl
      | succ t ih =>
        show SimRel _ _ (step (vnet hD (vrun hD P σ (t + 1)).d) none P (vrun hD P σ t).c (σ t))
          (step (net A.graph) none P (run (net A.graph) none h₂ P σ t) (σ t))
        apply simRel_step _ _ _ _ P _ _ A.toV_val _ _ (σ t) ih
        · intro _ _
          obtain ⟨x, hx, -, hx1, hx2⟩ := hreach t (σ t).1
          rw [hx, A.toV_some x (hwin x hx1 hx2)]
          refine ⟨rfl, ?_⟩
          show A.deg x = 3
          unfold Spoke.deg; rw [if_pos ⟨hx1, hx2⟩]
        · intro p _ htr
          have hIt := inv_vrun hD P σ t
          obtain ⟨x, hx, hp3, hdec⟩ := hIt.transit _ p htr
          obtain ⟨x', hx', hr, hx1, hx2⟩ := hreach t (σ t).1
          rw [hx] at hx'; cases hx'
          have hd : (vrun hD P σ (t + 1)).d = (vrun hD P σ t).d := by
            show (vdec hD P (vrun hD P σ t) (σ t)).1 = _
            unfold vdec; rw [if_neg (by rw [htr]; simp)]
          rw [hd, hx]
          obtain ⟨h1, h2⟩ := htm t
          obtain ⟨hag1, hag2⟩ := agree hD A (vrun hD P σ t).d dI ⟨rfl, rfl, rfl⟩
            (ext_dinf hD P σ t) _ _ hIt.dinv
            (fun y hy => by
              have := ((hIt.dinv.hubiff y).mp hy)
              refine ⟨?_, ?_⟩
              · rw [hAL]; omega
              · rw [hAL, hAΔ]; omega)
            (by rw [hAL]; omega) (by rw [hAL, hAΔ]; omega) x hr p hp3 hdec
          have hxw := hwin x hx1 hx2
          have hN2 : (net A.graph).nbr (A.toV (some x)) p = A.toV (A.nbrR x p.val) := by
            rw [A.toV_some x hxw]; rfl
          rw [hN2, ← hag1]
          refine ⟨?_, fun hne => ⟨rfl, ?_⟩⟩
          · constructor
            · intro h; rw [h]; rfl
            · intro h
              by_contra hne
              obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
              rw [hy, A.toV_some y (A.nbrR_win hxw p.val y (hag1 ▸ hy))] at h
              cases h
          · rw [A.toV_some x hxw]
            exact Fin.ext (hag2 hne).symm
    -- the ring node opposite to the home base is never visited
    set v := A.toV (some (A.L + A.m - 1))
    have hvw : A.InWin (A.L + A.m - 1) := by unfold Spoke.InWin; have := A.hm; omega
    have hnv : ∀ t i, (run (net A.graph) none h₂ P σ t).pos i ≠ v := by
      intro t i
      rw [(hsim t).1]
      obtain ⟨x, hx, -, hx1, hx2⟩ := hreach t i
      simp only [Function.comp, hx]
      apply A.toV_inj (fun y hy => by cases hy; exact hwin x hx1 hx2)
        (fun y hy => by cases hy; exact hvw)
      intro h; simp only [Option.some.injEq] at h; have := A.hm; omega
    have h0w : A.InWin 0 := hwin 0 (by rw [hAL]; omega) (by rw [hAL, hAΔ]; omega)
    have hvh : v ≠ h₂ := by
      apply A.toV_inj (fun y hy => by cases hy; exact hvw) (fun y hy => by cases hy; exact h0w)
      intro h
      simp only [Option.some.injEq] at h
      rw [hAL, hAm] at h
      omega
    have hhub : (none : Option A.Win) ≠ h₂ := by
      simp only [h₂, A.toV_some 0 h0w]; simp
    have hcard : Fintype.card (Option A.Win) = n := by rw [A.card_graph, hAm]; omega
    by_cases hsol : ∃ T, SolvedBy (Ok _ (net A.graph)) none (run (net A.graph) none h₂ P σ T)
    · -- solved with the black hole at the hub: then Lemma 2.1 moves it to `v`
      obtain ⟨T, hT⟩ := hsol
      obtain ⟨σ', hσ', hnever⟩ := lemma2_1_by (net A.graph) P h₂ none v (Ok _ (net A.graph))
        (hOk _ _) (by simp [v, A.toV_some _ hvw]) σ T hT (fun t _ i => hnv t i)
      exact ⟨Option A.Win, inferInstance, A.graph, h₂, v, hcard, A.twoConnected, A.maxDegree,
        ⟨none, A.degree_hub⟩, A.noLoops, hvh, not_solvesBy_of_failsBy ⟨σ', hσ', hnever⟩⟩
    · push Not at hsol
      exact ⟨Option A.Win, inferInstance, A.graph, h₂, none, hcard, A.twoConnected, A.maxDegree,
        ⟨none, A.degree_hub⟩, A.noLoops, hhub,
        not_solvesBy_of_failsBy ⟨σ, roundRobin_fair k hkpos, hsol⟩⟩

/-- **Theorem 3.4 of [Dobrev2006Searching]** for the goal `Solved` (a port path to the black
hole): the instance of `theorem3_4_by` for the criterion `Reaches`. -/
theorem theorem3_4 {S W : Type*} (n Δ D : ℕ) (hΔ : 3 ≤ Δ) (hn : Δ + 4 ≤ n) (hDΔ : Δ ≤ D)
    (P : Protocol S W D) (k : ℕ) (hk : k ≤ Δ) :
    ∃ (V : Type) (_ : Fintype V) (G : PortGraph V D) (h b : V),
      Fintype.card V = n ∧ TwoConnected G ∧ MaxDegreeLE G Δ ∧ (∃ x, G.degree x = Δ) ∧
      NoLoops G ∧ b ≠ h ∧ ¬ Solves G h b P k :=
  theorem3_4_by n Δ D (fun _ N => Reaches N) (fun _ N => reaches_decodes N) hΔ hn hDΔ P k hk

/-- **Theorem 3.4 of [Dobrev2006Searching]** for the covering goal (`SolvesCover`: every
survivor stops with a walk that avoids the black hole and passes through every other node;
the goal of the asynchronous variants without a map on arbitrary graphs since 10 Nov 2026):
the instance of `theorem3_4_by` for the criterion `CoversSafe`.  The paper's argument reads the
goal only through Lemma 2.1, so it holds for every uniquely decoding goal. -/
theorem theorem3_4_cover {S W : Type*} (n Δ D : ℕ) (hΔ : 3 ≤ Δ) (hn : Δ + 4 ≤ n)
    (hDΔ : Δ ≤ D) (P : Protocol S W D) (k : ℕ) (hk : k ≤ Δ) :
    ∃ (V : Type) (_ : Fintype V) (G : PortGraph V D) (h b : V),
      Fintype.card V = n ∧ TwoConnected G ∧ MaxDegreeLE G Δ ∧ (∃ x, G.degree x = Δ) ∧
      NoLoops G ∧ b ≠ h ∧ ¬ SolvesCover G h b P k :=
  theorem3_4_by n Δ D (fun _ N => CoversSafe N) (fun _ N => coversSafe_decodes N) hΔ hn hDΔ P k hk

/-- **Theorem 3.4, in terms of the size of the team**: a protocol that, with `k` agents,
locates the black hole in every simple 2-connected graph of `n` nodes and maximum degree at
most `Δ` (for every home base and every position of the black hole) has `k ≥ Δ + 1`, when
`3 ≤ Δ ≤ n - 4`. -/
theorem theorem3_4_team {S W : Type*} (n Δ D : ℕ) (hΔ : 3 ≤ Δ) (hn : Δ + 4 ≤ n) (hDΔ : Δ ≤ D)
    (P : Protocol S W D) (k : ℕ)
    (hsolves : ∀ (V : Type) (_ : Fintype V) (G : PortGraph V D) (h b : V),
      Fintype.card V = n → TwoConnected G → MaxDegreeLE G Δ → NoLoops G → b ≠ h →
      Solves G h b P k) :
    Δ + 1 ≤ k := by
  by_contra hk
  obtain ⟨V, inst, G, h, b, h1, h2, h3, -, h5, h6, h7⟩ :=
    theorem3_4 n Δ D hΔ hn hDΔ P k (by omega)
  exact h7 (hsolves V inst G h b h1 h2 h3 h5 h6)

/-! ## The basic limits of §2.2.2 -/

/-- **At least two agents are needed** ([Dobrev2006Searching], §2.2.2): a protocol that
locates the black hole wherever it is, in a simple graph with at least two nodes besides the
home base, uses at least two agents. -/
theorem two_agents_needed {S W : Type*} {V : Type*} {D : ℕ} (G : PortGraph V D) (hG : NoLoops G)
    (h u v : V) (hu : u ≠ h) (hv : v ≠ h) (huv : u ≠ v) (P : Protocol S W D) (k : ℕ)
    (hsolves : ∀ b, b ≠ h → Solves G h b P k) : 2 ≤ k := by
  by_contra hk
  interval_cases k
  · exact not_solves_zero G h u P (hsolves u hu)
  · obtain ⟨b, hb, hf⟩ := one_agent_fails G hG P h u v hu hv huv
    exact not_solves_of_fails hf (hsolves b hb)

section CutVertex

variable {S W : Type*} {V : Type*} {D k : ℕ} (G : PortGraph V D) (P : Protocol S W D)

/-- The relation "adjacent, avoiding the node `c`". -/
def AdjAvoid (c : V) (a a' : V) : Prop := a ≠ c ∧ a' ≠ c ∧ Adj G a a'

/-- With the black hole at `c`, every agent stays at nodes reachable from the home base
without passing through `c`. -/
lemma pos_avoid (h c : V) (hch : c ≠ h) (σ : ℕ → Fin k × Bool) (t : ℕ) (i : Fin k) :
    Relation.ReflTransGen (AdjAvoid G c) h ((run (net G) c h P σ t).pos i) := by
  induction t with
  | zero => exact Relation.ReflTransGen.refl
  | succ t ih =>
    change Relation.ReflTransGen (AdjAvoid G c) h
      ((step (net G) c P (run (net G) c h P σ t) (σ t)).pos i)
    set C := run (net G) c h P σ t
    have hne : C.pos i ≠ c := by
      rcases Relation.ReflTransGen.cases_tail ih with h1 | ⟨a, -, h2⟩
      · rw [h1]; exact hch.symm
      · exact h2.2.1
    by_cases hi : i = (σ t).1
    · generalize hE : σ t = E at hi
      obtain ⟨j, x⟩ := E
      simp only at hi
      subst hi
      cases x with
      | false => simpa using ih
      | true =>
        cases hs : C.status i with
        | here => rw [step_here _ _ _ C i hs]; exact ih
        | dead => rw [step_dead _ _ _ C i hs]; exact ih
        | done o => rw [step_done _ _ _ C i o hs]; exact ih
        | transit p =>
          rw [step_transit _ _ _ C i p hs]
          unfold arriveStep
          by_cases hb : (net G).nbr (C.pos i) p = c
          · rw [if_pos hb]; exact ih
          · rw [if_neg hb]
            simp only [Function.update_self]
            exact ih.tail ⟨hne, hb, p, transit_valid (net G) c h P σ t i p hs, rfl⟩
    · rw [(step_other _ _ _ C (σ t) i hi).1]; exact ih

/-- **Corollary 2.3 of [Dobrev2006Searching]**: "If `G` has a cut vertex different from the
home base, then it is impossible to determine the location of the Bh."

If every path from the home base `h` to a node `w` passes through the node `c ≠ h`, then no
protocol locates the black hole both when it is at `c` and when it is at `w`.  The paper's
proof: "If the Bh is located in the cut vertex, any algorithm terminating in finite time
leaves at least two nodes unexplored. Contradiction with Lemma 2.1." -/
theorem corollary2_3 (h c w : V) (hch : c ≠ h) (hwc : w ≠ c)
    (hcut : ¬ Relation.ReflTransGen (AdjAvoid G c) h w) :
    ¬ Solves G h c P k ∨ ¬ Solves G h w P k := by
  by_cases hk : k = 0
  · subst hk; exact Or.inl (not_solves_zero G h c P)
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    set σ := roundRobin k hkpos
    by_cases hsol : ∃ T, Solved (net G) c (run (net G) c h P σ T)
    · obtain ⟨T, hT⟩ := hsol
      right
      obtain ⟨σ', hσ', hn⟩ := lemma2_1 (net G) P h c w hwc.symm σ T hT
        (fun t _ i hpos => hcut (hpos ▸ pos_avoid G P h c hch σ t i))
      exact not_solves_of_fails ⟨σ', hσ', hn⟩
    · push Not at hsol
      exact Or.inl (not_solves_of_fails ⟨σ, roundRobin_fair k hkpos, hsol⟩)

end CutVertex

/-- **Corollary 2.4 of [Dobrev2006Searching]**: "It is impossible to determine the location of
the black hole if the size of `G` is not known."  A protocol that does not know the size is one
protocol for all sizes; no protocol, with any number of agents, locates the black hole on both of
the simple 2-connected graphs `ring 3` and `ring 5` for every position of the black hole.  The
paper replaces the black hole `v` of `G` by two nodes `v₁, v₂` and slows down the links into
them; the Lean proof is the same argument on rings, where `1` is replaced by three nodes
(`BlackHoleModel.rings_size_unknown`, which is Lemma 2 of [Dobrev2007Ring]). -/
theorem corollary2_4 {S W : Type*} (D : ℕ) (hD : 2 ≤ D) (P : Protocol S W D) (k : ℕ) :
    (TwoConnected (ring 3 le_rfl D hD) ∧ NoLoops (ring 3 le_rfl D hD) ∧
      TwoConnected (ring 5 (by norm_num) D hD) ∧ NoLoops (ring 5 (by norm_num) D hD)) ∧
    (¬ Solves (ring 3 le_rfl D hD) 0 1 P k ∨
      ∃ b : ZMod 5, b ≠ 0 ∧ ¬ Solves (ring 5 (by norm_num) D hD) 0 b P k) :=
  ⟨⟨ring_twoConnected _ _, ring_noLoops _ _, ring_twoConnected _ _, ring_noLoops _ _⟩,
    rings_size_unknown D hD P k⟩

end

end MobilityMatters.Papers.Dobrev2006Searching
