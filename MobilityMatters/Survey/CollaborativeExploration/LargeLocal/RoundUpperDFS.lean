module

public import MobilityMatters.Survey.CollaborativeExploration.Models.LargeLocal
public import MobilityMatters.Assemble.CollaborativeExploration
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any

@[expose] public section

/-!
# Collaborative exploration, `large_local`: a DFS program for every team (subtask of hub task 469)

The fallback of the proof of [Dereniowski2015Fast] Thm 3.4 (p.46, "we perform an arbitrary valid
exploration algorithm, e.g. Depth First Search (DFS) with a single agent"): one index-free program
that explores every well-formed instance of `large_local` **with any team size** (the team axis read
as `Team.Any`, `1 ≤ team`; the class `n ≤ team` of `Team.Large` is dropped because task 469 runs this
program with one agent) within a bound `F n` depending on the number of nodes only, with bounded
registers.  Used by `LargeLocal/RoundUpperCombine.lean` for the small graphs.

## Source → Lean name → status

| Source | Lean name | Status |
|---|---|---|
| [Dereniowski2015Fast] proof of Thm 3.4, p.46: "an arbitrary valid exploration algorithm, e.g. Depth First Search (DFS) with a single agent" | `largeLocal_dfs_program` | PROVED (engine reading below; GA-nbr-ids) |
| the DFS program | `dfsU` | definition |
| one round of the DFS on its memory | `dstep` | definition |
| every agent's position and register is the abstract single-agent run | `conf_eq` | PROVED |
| the DFS invariant is kept by a round | `inv_step` | PROVED |
| the potential drops in every round before the DFS is done; it starts at most `3 n² + 2 n + 1` | `phi_lt`, `phi_init_le` | PROVED |
| the DFS is done by round `3 n² + 2 n + 2` and then frozen | `done_at`, `done_le` | PROVED |
| every node is visited by round `3 n² + 2 n + 2` (connected graph) | `explored` | PROVED |
| the degree of a node is at most `n` (`nbr_inj`) | `degree_le_n` | PROVED |

## The algorithm actually formalised

`dfsU` has one state, one data value and a register (`usesReg = true`) holding `enc m`, the code
(`Encodable`, shifted by one; register `0` is the initial memory) of the memory
`m = (vis, stk, md)`: the list `vis` of the labels of the visited nodes, the DFS stack `stk` of
frames `(label of the node, next port to try, port back to the parent)`, and `md = some b` right
after a forward move (with `b` the port back, read off the arrival port `arrival q = G.rev v q`
before leaving), `none` otherwise.  One round (`dstep`), at a node of label `ℓ` (the view's `node`)
and degree `d`:
* after a forward move: if `ℓ ∈ vis`, go back through `b`; else mark `ℓ` visited and push
  `(ℓ, 0, b)` (stay);
* otherwise, with top frame `(x, q, b)`: if `q < d`, leave through `q` (top becomes `(x, q + 1, b)`);
  if `q ≥ d`, pop it and go back through `b` (stay forever, halted, when the stack is empty).
Only valid ports (`p < degree`) are ever used.  Every agent runs the DFS alone: it reads only its
own light, the degree, the arrival ports and the node label, never the co-located lights or the
number of agents, so all agents move together and the same proof covers every team `k ≥ 1`.

Bound: `F n = 3 n² + 2 n + 2` (the potential `3 (Σ_stack (deg − q) + Σ_unvisited deg) +
2 #unvisited + |stack| + [probing]`, at most `3 n² + 2 n + 1` initially since every degree is at
most `n`, drops by at least one per round).  The registers are bounded on every instance because
the run is frozen from round `F n` on (`done_le`): the bound is the maximum register size over the
rounds `0 … F n`.

Model notes: the engine gives no neighbour identifiers (engine finding GA-nbr-ids); the DFS needs
none, it recognises visited nodes by the label of the node it stands on (`node-ids = labelled`,
`labelsVisible`) and returns through arrival ports.  Time is `TeamExploresBy` (the first round by
which every node was visited), as in the variant.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LargeLocalRoundUpperDFS

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.CollaborativeExploration.Models

/-- A frame of the DFS stack: the label of its node, the next port to try, the port back to
the parent. -/
abbrev Frame : Type := ℕ × ℕ × ℕ

/-- The memory of the DFS: visited labels, the stack, and `some b` right after a forward move
(with the port `b` back). -/
abbrev DMem : Type := List ℕ × List Frame × Option ℕ

/-- The initial DFS memory: no visited labels, an empty stack, and the probing marker `some 0`.
Used for register `0` through `dec_zero` and as the fallback in `dec`. -/
def dInit : DMem := ([], [], some 0)

/-- One round of the DFS at a node of label `ℓ`, degree `d`, arrival ports `rv`: the new memory
and the port to leave by (`none`: stay). -/
def dstep (m : DMem) (ℓ d : ℕ) (rv : ℕ → ℕ) : DMem × Option ℕ :=
  match m with
  | (vis, stk, some b) =>
      if ℓ ∈ vis then ((vis, stk, none), some b)
      else ((ℓ :: vis, (ℓ, 0, b) :: stk, none), none)
  | (vis, (x, q, b) :: rest, none) =>
      if q < d then ((vis, (x, q + 1, b) :: rest, some (rv q)), some q)
      else if rest = [] then ((vis, [], none), none)
      else ((vis, rest, none), some b)
  | (vis, [], none) => ((vis, [], none), none)

/-- Encode a DFS memory `m` as a register value, shifted by one so that register `0` is reserved
for the initial memory `dInit` and every code produced here is positive. -/
def enc (m : DMem) : ℕ := Encodable.encode m + 1

/-- Decode a register value `r` back to a DFS memory: `0` gives `dInit`, and any other `r` decodes
`r - 1`, falling back to `dInit` when that value does not decode. -/
def dec (r : ℕ) : DMem := if r = 0 then dInit else (Encodable.decode (r - 1)).getD dInit

/-- Decoding the shifted `Encodable` code of any memory `m` recovers `m`. -/
theorem dec_enc (m : DMem) : dec (enc m) = m := by
  unfold dec enc
  rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, Encodable.encodek]
  rfl

/-- Register `0` decodes to the initial memory `dInit`. -/
theorem dec_zero : dec 0 = dInit := by simp [dec]

/-- The arrival port of a port, as a number. -/
def rvOf {D : ℕ} (f : Fin D → Fin D) (q : ℕ) : ℕ := if h : q < D then (f ⟨q, h⟩).val else 0

/-! ## The abstract run on an instance -/

/-- The start node of agent `0` in the instance `w`, used as the start of the abstract run. -/
def root (w : GraphAgentInstance) : Fin w.n := w.start ⟨0, w.hteam⟩

/-- The neighbour through the port `p` (staying on a number that is not a port of `u`, as the
engine does since hub task #2389). -/
def nb (w : GraphAgentInstance) (u : Fin w.n) (p : ℕ) : Fin w.n :=
  if h : p < w.G.degree u then w.G.nbr u ⟨p, lt_of_lt_of_le h (w.G.degree_le u)⟩ else u

/-- The arrival port at `u` for port `p`, as a natural number, as the engine shows it: the value
of `w.G.rev u p` when `p` is a port of `u`, `p` itself when `p < D` is not a port of `u`, and `0`
otherwise. -/
def rvn (w : GraphAgentInstance) (u : Fin w.n) (p : ℕ) : ℕ :=
  rvOf (fun q => if q.val < w.G.degree u then w.G.rev u q else q) p

/-- Move from `v` according to an optional port: `none` stays at `v`, and `some p` goes to the
neighbour `nb w v p` (staying at `v` when `p` is not a valid port). -/
def mv (w : GraphAgentInstance) (v : Fin w.n) : Option ℕ → Fin w.n
  | none => v
  | some p => nb w v p

/-- One round of the abstract DFS run on the instance `w`, from state `s = (position, register)`:
decode the register with `dec`, apply `dstep` at `s.1` using its node label, degree and arrival
ports `rvn w s.1`, move with `mv` by the port `dstep` returns, and encode the new memory with
`enc`. -/
def aStep (w : GraphAgentInstance) (s : Fin w.n × ℕ) : Fin w.n × ℕ :=
  (mv w s.1 (dstep (dec s.2) (w.nodeLabel s.1) (w.G.degree s.1) (rvn w s.1)).2,
    enc (dstep (dec s.2) (w.nodeLabel s.1) (w.G.degree s.1) (rvn w s.1)).1)

/-- The abstract DFS run on `w`, by rounds: round `0` is `(root w, 0)`, and round `t + 1` applies
`aStep w` to round `t`. -/
def aRun (w : GraphAgentInstance) : ℕ → Fin w.n × ℕ
  | 0 => (root w, 0)
  | t + 1 => aStep w (aRun w t)

/-- The position component of the abstract run `aRun w` at round `t`. -/
def pos (w : GraphAgentInstance) (t : ℕ) : Fin w.n := (aRun w t).1
/-- The decoded DFS memory at round `t` of the abstract run `aRun w`: `dec` applied to its
register component. -/
def mem (w : GraphAgentInstance) (t : ℕ) : DMem := dec (aRun w t).2

/-- The decoded DFS memory at round `0` is the initial memory `dInit` (no visited labels, an empty stack, and the probing marker `some 0`): round `0` of `aRun w` is `(root w, 0)`, and register `0` decodes to `dInit` by `dec_zero`. -/
theorem mem_zero (w : GraphAgentInstance) : mem w 0 = dInit := by simp [mem, aRun, dec_zero]

/-- The decoded DFS memory at round `t + 1` is the first component of `dstep` applied to `mem w t`, evaluated at the label, degree and arrival ports (`rvn w (pos w t)`) of the position `pos w t` at round `t`. There are no extra hypotheses. -/
theorem mem_succ (w : GraphAgentInstance) (t : ℕ) :
    mem w (t + 1) = (dstep (mem w t) (w.nodeLabel (pos w t)) (w.G.degree (pos w t))
      (rvn w (pos w t))).1 := by
  simp [mem, aRun, aStep, dec_enc, pos]

/-- The position at round `t + 1` is obtained from `pos w t` by `mv`, using the port returned as the second component of the same `dstep` step as in `mem_succ` (label, degree and arrival ports at `pos w t`). -/
theorem pos_succ (w : GraphAgentInstance) (t : ℕ) :
    pos w (t + 1) = mv w (pos w t) (dstep (mem w t) (w.nodeLabel (pos w t)) (w.G.degree (pos w t))
      (rvn w (pos w t))).2 := by
  simp [mem, aRun, aStep, pos]

/-- If `p` is a port below the degree of `u`, then `p < w.D`: the degree of `u` is at most `w.D` (`w.G.degree_le u`), so `p` is a valid index for `w.G.nbr u`. -/
theorem nb_valid (w : GraphAgentInstance) (u : Fin w.n) (p : ℕ) (hp : p < w.G.degree u) :
    p < w.D := lt_of_lt_of_le hp (w.G.degree_le u)

/-- For `p` below the degree of `u`, moving from `u` through `p` to `nb w u p` and then back through the arrival port `rvn w u p` returns to `u`, and `rvn w u p` is below the degree of `nb w u p`. This is `w.G.rev_spec` and `w.G.rev_valid` for the port `p`. -/
theorem nb_rvn (w : GraphAgentInstance) (u : Fin w.n) (p : ℕ) (hp : p < w.G.degree u) :
    nb w (nb w u p) (rvn w u p) = u ∧ rvn w u p < w.G.degree (nb w u p) := by
  have hD := nb_valid w u p hp
  have h1 := w.G.rev_valid u ⟨p, hD⟩ hp
  have h2 := w.G.rev_spec u ⟨p, hD⟩ hp
  have hr : rvn w u p = (w.G.rev u ⟨p, hD⟩).val := by simp [rvn, rvOf, hD, hp]
  have hn : nb w u p = w.G.nbr u ⟨p, hD⟩ := by simp [nb, hp]
  rw [hr, hn]
  refine ⟨?_, h1⟩
  simp [nb, h1, h2]

/-- The degree of `u` is at most the number of nodes `w.n`: the map sending each port `p` below the degree of `u` to its neighbour `w.G.nbr u p` is injective (`w.G.nbr_inj`), so the number of such ports is at most the number of nodes. -/
theorem degree_le_n (w : GraphAgentInstance) (u : Fin w.n) : w.G.degree u ≤ w.n := by
  have hinj : Function.Injective (fun p : Fin (w.G.degree u) =>
      w.G.nbr u ⟨p.val, lt_of_lt_of_le p.isLt (w.G.degree_le u)⟩) := by
    intro p q hpq
    by_contra hne
    exact w.G.nbr_inj u _ _ p.isLt q.isLt (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) hpq
  simpa using Fintype.card_le_of_injective _ hinj

/-! ## The invariant of the DFS -/

open Classical in
/-- The node of label `x`, chosen noncomputably: if some node has label `x`, `nodeOf w x` is one such node (`h.choose`); otherwise it falls back to `root w`. No hypothesis says that `x` is a label. -/
noncomputable def nodeOf (w : GraphAgentInstance) (x : ℕ) : Fin w.n :=
  if h : ∃ u, w.nodeLabel u = x then h.choose else root w

/-- For every node `u`, `nodeOf w (w.nodeLabel u) = u`: the label of `u` is a label (of `u` itself), and `w.nodeLabel` is injective, so the chosen node with that label is `u`. -/
theorem nodeOf_lab (w : GraphAgentInstance) (u : Fin w.n) : nodeOf w (w.nodeLabel u) = u := by
  have h : ∃ v, w.nodeLabel v = w.nodeLabel u := ⟨u, rfl⟩
  unfold nodeOf
  simp only [h, ↓reduceDIte]
  exact w.nodeLabel.injective h.choose_spec

/-- The node represented by a DFS frame `f`: `nodeOf w f.1`, i.e. the node whose label is the frame's first component, falling back to `root w` if no node has that label. -/
noncomputable def fnode (w : GraphAgentInstance) (f : Frame) : Fin w.n := nodeOf w f.1

abbrev Vis (w : GraphAgentInstance) (vis : List ℕ) (u : Fin w.n) : Prop := w.nodeLabel u ∈ vis

/-- The mode condition: where the agent is with respect to the top frame. -/
def ModeOk (w : GraphAgentInstance) (v : Fin w.n) (vis : List ℕ) : List Frame → Option ℕ → Prop
  | [], none => vis ≠ []
  | f :: _, none => fnode w f = v
  | [], some _ => vis = [] ∧ v = root w
  | f :: _, some b => 1 ≤ f.2.1 ∧ f.2.1 - 1 < w.G.degree (fnode w f) ∧
      nb w (fnode w f) (f.2.1 - 1) = v ∧ b = rvn w (fnode w f) (f.2.1 - 1)

/-- The ports already tried at the top frame lead to visited nodes. -/
def TopOk (w : GraphAgentInstance) (vis : List ℕ) : List Frame → Option ℕ → Prop
  | [], _ => True
  | f :: _, md => ∀ p < w.G.degree (fnode w f), p < f.2.1 → (md = none ∨ p + 1 < f.2.1) →
      Vis w vis (nb w (fnode w f) p)

/-- A frame `f` links to a frame `g` when `f`'s return port `f.2.2` is below the degree of `fnode w f` and the neighbour through that port, `nb w (fnode w f) f.2.2`, is `fnode w g`. -/
def Link (w : GraphAgentInstance) (f g : Frame) : Prop :=
  f.2.2 < w.G.degree (fnode w f) ∧ nb w (fnode w f) f.2.2 = fnode w g

structure Inv (w : GraphAgentInstance) (v : Fin w.n) (m : DMem) : Prop where
  visLab : ∀ x ∈ m.1, ∃ u, w.nodeLabel u = x
  nodup : m.1.Nodup
  stkVis : ∀ f ∈ m.2.1, f.1 ∈ m.1
  chain : List.IsChain (Link w) m.2.1
  top : TopOk w m.1 m.2.1 m.2.2
  tail : ∀ f ∈ m.2.1.tail, ∀ p < w.G.degree (fnode w f), p < f.2.1 → Vis w m.1 (nb w (fnode w f) p)
  fin : ∀ u, Vis w m.1 u → w.nodeLabel u ∉ m.2.1.map Prod.fst →
      ∀ p < w.G.degree u, Vis w m.1 (nb w u p)
  rt : m.1 = [] ∨ Vis w m.1 (root w)
  mode : ModeOk w v m.1 m.2.1 m.2.2

/-- The DFS memory `m` is done when its stack `m.2.1` is empty and its probing marker `m.2.2` is `none`. -/
def Done (m : DMem) : Prop := m.2.1 = [] ∧ m.2.2 = none

/-- The DFS invariant `Inv` holds at the start: at `root w`, with the initial memory `dInit` (empty visited list, empty stack, probing marker `some 0`). -/
theorem inv_init (w : GraphAgentInstance) : Inv w (root w) dInit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [dInit, TopOk, ModeOk, Vis]


theorem lab_fnode (w : GraphAgentInstance) (f : Frame) (h : ∃ u, w.nodeLabel u = f.1) :
    w.nodeLabel (fnode w f) = f.1 := by
  obtain ⟨u, hu⟩ := h
  unfold fnode; rw [← hu, nodeOf_lab]

theorem chain_q (w : GraphAgentInstance) (x q q' b : ℕ) (rest : List Frame)
    (h : List.IsChain (Link w) ((x, q, b) :: rest)) : List.IsChain (Link w) ((x, q', b) :: rest) := by
  cases rest with
  | nil => exact List.IsChain.singleton _
  | cons g rest => rw [List.isChain_cons_cons] at h ⊢; exact h

theorem dstep_vis (vis : List ℕ) (stk : List Frame) (b ℓ d : ℕ) (rv : ℕ → ℕ) (h : ℓ ∈ vis) :
    dstep (vis, stk, some b) ℓ d rv = ((vis, stk, none), some b) := by simp [dstep, h]

theorem dstep_push (vis : List ℕ) (stk : List Frame) (b ℓ d : ℕ) (rv : ℕ → ℕ) (h : ℓ ∉ vis) :
    dstep (vis, stk, some b) ℓ d rv = ((ℓ :: vis, (ℓ, 0, b) :: stk, none), none) := by
  simp [dstep, h]

theorem dstep_done (vis : List ℕ) (ℓ d : ℕ) (rv : ℕ → ℕ) :
    dstep (vis, [], none) ℓ d rv = ((vis, [], none), none) := by simp [dstep]

theorem dstep_probe (vis : List ℕ) (x q b : ℕ) (rest : List Frame) (ℓ d : ℕ) (rv : ℕ → ℕ)
    (h : q < d) :
    dstep (vis, (x, q, b) :: rest, none) ℓ d rv =
      ((vis, (x, q + 1, b) :: rest, some (rv q)), some q) := by simp [dstep, h]

theorem dstep_pop1 (vis : List ℕ) (x q b : ℕ) (ℓ d : ℕ) (rv : ℕ → ℕ) (h : ¬ q < d) :
    dstep (vis, [(x, q, b)], none) ℓ d rv = ((vis, [], none), none) := by simp [dstep, h]

theorem dstep_pop (vis : List ℕ) (x q b : ℕ) (g : Frame) (rest : List Frame) (ℓ d : ℕ)
    (rv : ℕ → ℕ) (h : ¬ q < d) :
    dstep (vis, (x, q, b) :: g :: rest, none) ℓ d rv = ((vis, g :: rest, none), some b) := by
  simp [dstep, h]

/-- **The invariant is preserved by a round.** -/
theorem inv_step (w : GraphAgentInstance) (v : Fin w.n) (m : DMem) (hI : Inv w v m) :
    Inv w (mv w v (dstep m (w.nodeLabel v) (w.G.degree v) (rvn w v)).2)
      (dstep m (w.nodeLabel v) (w.G.degree v) (rvn w v)).1 := by
  obtain ⟨vis, stk, md⟩ := m
  obtain ⟨hvl, hnd, hsv, hch, htop, htl, hfin, hrt, hmode⟩ := hI
  simp only at hvl hnd hsv hch htop htl hfin hrt hmode
  cases md with
  | some b =>
    by_cases hv : w.nodeLabel v ∈ vis
    · rw [dstep_vis _ _ _ _ _ _ hv]
      cases stk with
      | nil =>
        simp only [ModeOk] at hmode
        rw [hmode.1] at hv; simp at hv
      | cons f rest =>
        obtain ⟨hq1, hqd, hnbv, hb⟩ := hmode
        have hback := nb_rvn w (fnode w f) (f.2.1 - 1) hqd
        refine ⟨hvl, hnd, hsv, hch, ?_, htl, hfin, hrt, ?_⟩
        · intro p hp hpq _
          by_cases hp1 : p + 1 < f.2.1
          · exact htop p hp hpq (Or.inr hp1)
          · have : p = f.2.1 - 1 := by omega
            rw [this, hnbv]; exact hv
        · show fnode w f = nb w v b
          rw [hb, ← hnbv, hback.1]
    · rw [dstep_push _ _ _ _ _ _ hv]
      have hfv : fnode w (w.nodeLabel v, 0, b) = v := nodeOf_lab w v
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨v, rfl⟩
        · exact hvl x hx
      · exact List.nodup_cons.2 ⟨hv, hnd⟩
      · intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsv f hf)
      · cases stk with
        | nil => exact List.IsChain.singleton _
        | cons f rest =>
          obtain ⟨hq1, hqd, hnbv, hb⟩ := hmode
          have hback := nb_rvn w (fnode w f) (f.2.1 - 1) hqd
          rw [List.isChain_cons_cons]
          refine ⟨⟨?_, ?_⟩, hch⟩
          · show b < w.G.degree (fnode w (w.nodeLabel v, 0, b))
            rw [hfv, hb, ← hnbv]; exact hback.2
          · show nb w (fnode w (w.nodeLabel v, 0, b)) b = fnode w f
            rw [hfv, hb, ← hnbv]; exact hback.1
      · intro p _ hp; simp at hp
      · intro f hf p hp hpq
        simp only [List.tail_cons] at hf
        cases stk with
        | nil => simp at hf
        | cons f0 rest =>
          rcases List.mem_cons.1 hf with rfl | hf
          · obtain ⟨hq1, hqd, hnbv, hb⟩ := hmode
            by_cases hp1 : p + 1 < f.2.1
            · exact List.mem_cons_of_mem _ (htop p hp hpq (Or.inr hp1))
            · have : p = f.2.1 - 1 := by omega
              show w.nodeLabel _ ∈ _
              rw [this, hnbv]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (htl f hf p hp hpq)
      · intro u hu hnot p hp
        have huv : u ≠ v := by
          rintro rfl; exact hnot List.mem_cons_self
        have hu' : w.nodeLabel u ∈ vis := by
          rcases List.mem_cons.1 hu with h | h
          · exact absurd (w.nodeLabel.injective h) huv
          · exact h
        have hnot' : w.nodeLabel u ∉ stk.map Prod.fst := fun h => hnot (List.mem_cons_of_mem _ h)
        exact List.mem_cons_of_mem _ (hfin u hu' hnot' p hp)
      · right
        rcases hrt with h | h
        · subst h
          cases stk with
          | nil => rw [hmode.2]; exact List.mem_cons_self
          | cons f rest => exact absurd (hsv f List.mem_cons_self) (by simp)
        · exact List.mem_cons_of_mem _ h
      · exact hfv
  | none =>
    cases stk with
    | nil =>
      rw [dstep_done]
      exact ⟨hvl, hnd, hsv, hch, htop, htl, hfin, hrt, hmode⟩
    | cons f rest =>
      obtain ⟨x, q, b⟩ := f
      have hxv : fnode w (x, q, b) = v := hmode
      have hlx : w.nodeLabel v = x := by
        rw [← hxv]; exact lab_fnode w _ (hvl x (hsv _ List.mem_cons_self))
      by_cases hq : q < w.G.degree v
      · rw [dstep_probe _ _ _ _ _ _ _ _ hq]
        refine ⟨hvl, hnd, ?_, chain_q w x q (q + 1) b rest hch, ?_, htl, hfin, hrt, ?_⟩
        · intro f hf
          rcases List.mem_cons.1 hf with rfl | hf
          · exact hsv (x, q, b) List.mem_cons_self
          · exact hsv f (List.mem_cons_of_mem _ hf)
        · intro p hp _ hpq
          rcases hpq with h | h
          · simp at h
          · exact htop p hp (by simp only at h ⊢; omega) (Or.inl rfl)
        · show 1 ≤ q + 1 ∧ q + 1 - 1 < w.G.degree (fnode w (x, q, b)) ∧
            nb w (fnode w (x, q, b)) (q + 1 - 1) = mv w v (some q) ∧
            rvn w v q = rvn w (fnode w (x, q, b)) (q + 1 - 1)
          rw [hxv, Nat.add_sub_cancel]
          exact ⟨by omega, hq, rfl, rfl⟩
      · have hfinv : ∀ p < w.G.degree v, Vis w vis (nb w v p) := by
          intro p hp
          have := htop p (by rw [hxv]; exact hp) (by simp only; omega) (Or.inl rfl)
          rwa [hxv] at this
        have hfin' : ∀ u, Vis w vis u → w.nodeLabel u ∉ rest.map Prod.fst →
            ∀ p < w.G.degree u, Vis w vis (nb w u p) := by
          intro u hu hnot p hp
          by_cases huv : u = v
          · subst huv; exact hfinv p hp
          · refine hfin u hu ?_ p hp
            intro h
            rcases List.mem_cons.1 h with h | h
            · exact huv (w.nodeLabel.injective (h.trans hlx.symm))
            · exact hnot h
        cases rest with
        | nil =>
          rw [dstep_pop1 _ _ _ _ _ _ _ hq]
          refine ⟨hvl, hnd, by simp, List.IsChain.nil, trivial, by simp, ?_, hrt, ?_⟩
          · intro u hu _ p hp; exact hfin' u hu (by simp) p hp
          · show vis ≠ []
            intro h; have := hsv _ List.mem_cons_self; rw [h] at this; simp at this
        | cons g rest =>
          rw [dstep_pop _ _ _ _ _ _ _ _ _ hq]
          rw [List.isChain_cons_cons] at hch
          obtain ⟨⟨hbd, hbn⟩, hch'⟩ := hch
          refine ⟨hvl, hnd, fun f hf => hsv f (List.mem_cons_of_mem _ hf), hch', ?_, ?_, hfin', hrt, ?_⟩
          · intro p hp hpq _
            exact htl g List.mem_cons_self p hp hpq
          · intro f hf p hp hpq
            exact htl f (List.mem_cons_of_mem _ hf) p hp hpq
          · show fnode w g = nb w v b
            rw [← hbn, hxv]

/-! ## The potential -/

/-- The unvisited nodes. -/
def unv (w : GraphAgentInstance) (vis : List ℕ) : Finset (Fin w.n) :=
  Finset.univ.filter (fun u => w.nodeLabel u ∉ vis)

/-- **The potential**: it drops in every round before the DFS is done. -/
noncomputable def Phi (w : GraphAgentInstance) (m : DMem) : ℕ :=
  3 * ((m.2.1.map (fun f => w.G.degree (fnode w f) - f.2.1)).sum +
      ∑ u ∈ unv w m.1, w.G.degree u) +
    2 * (unv w m.1).card + m.2.1.length + (if m.2.2 = none then 0 else 1)

theorem unv_cons (w : GraphAgentInstance) (vis : List ℕ) (v : Fin w.n) :
    unv w (w.nodeLabel v :: vis) = (unv w vis).erase v := by
  ext u
  simp only [unv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, List.mem_cons,
    not_or]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (h ▸ rfl), h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (w.nodeLabel.injective h), h2⟩

theorem phi_lt (w : GraphAgentInstance) (v : Fin w.n) (m : DMem) (hI : Inv w v m)
    (hd : ¬ Done m) :
    Phi w (dstep m (w.nodeLabel v) (w.G.degree v) (rvn w v)).1 < Phi w m := by
  obtain ⟨vis, stk, md⟩ := m
  cases md with
  | some b =>
    by_cases hv : w.nodeLabel v ∈ vis
    · rw [dstep_vis _ _ _ _ _ _ hv]
      simp [Phi]
    · rw [dstep_push _ _ _ _ _ _ hv]
      have hmem : v ∈ unv w vis := by simp [unv, hv]
      have hs := Finset.sum_erase_add (unv w vis) (fun u => w.G.degree u) hmem
      have hc := Finset.card_erase_add_one hmem
      have hfv : fnode w (w.nodeLabel v, 0, b) = v := nodeOf_lab w v
      simp only [Phi, unv_cons, List.map_cons, List.sum_cons, hfv, List.length_cons,
        reduceCtorEq, ite_false, ite_true, Nat.sub_zero]
      omega
  | none =>
    cases stk with
    | nil => exact absurd ⟨rfl, rfl⟩ hd
    | cons f rest =>
      obtain ⟨x, q, b⟩ := f
      have hxv : fnode w (x, q, b) = v := hI.mode
      by_cases hq : q < w.G.degree v
      · rw [dstep_probe _ _ _ _ _ _ _ _ hq]
        have h1 : fnode w (x, q + 1, b) = v := hxv
        simp only [Phi, List.map_cons, List.sum_cons, h1, hxv, List.length_cons]
        simp
        omega
      · cases rest with
        | nil =>
          rw [dstep_pop1 _ _ _ _ _ _ _ hq]
          simp only [Phi, List.map_cons, List.sum_cons, hxv, List.length_cons, List.map_nil,
            List.sum_nil, List.length_nil]
          simp
        | cons g rest =>
          rw [dstep_pop _ _ _ _ _ _ _ _ _ hq]
          simp only [Phi, List.map_cons, List.sum_cons, hxv, List.length_cons]
          simp
          omega

theorem phi_init_le (w : GraphAgentInstance) : Phi w dInit ≤ 3 * w.n * w.n + 2 * w.n + 1 := by
  have h1 : ∑ u ∈ unv w [], w.G.degree u ≤ ∑ _u ∈ (Finset.univ : Finset (Fin w.n)), w.n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _) |>.trans
      (Finset.sum_le_sum (fun u _ => degree_le_n w u))
  have h2 : (unv w []).card ≤ w.n := (Finset.card_le_univ _).trans (by simp)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  simp only [Phi, dInit, List.map_nil, List.sum_nil, List.length_nil]
  simp
  nlinarith

/-! ## The run -/

theorem dstep_vis_sub (m : DMem) (ℓ d : ℕ) (rv : ℕ → ℕ) (x : ℕ)
    (hx : x ∈ (dstep m ℓ d rv).1.1) : x = ℓ ∨ x ∈ m.1 := by
  obtain ⟨vis, stk, md⟩ := m
  cases md with
  | some b =>
    by_cases hv : ℓ ∈ vis
    · rw [dstep_vis _ _ _ _ _ _ hv] at hx; exact Or.inr hx
    · rw [dstep_push _ _ _ _ _ _ hv] at hx; exact List.mem_cons.1 hx
  | none =>
    cases stk with
    | nil => rw [dstep_done] at hx; exact Or.inr hx
    | cons f rest =>
      obtain ⟨x', q, b⟩ := f
      by_cases hq : q < d
      · rw [dstep_probe _ _ _ _ _ _ _ _ hq] at hx; exact Or.inr hx
      · cases rest with
        | nil => rw [dstep_pop1 _ _ _ _ _ _ _ hq] at hx; exact Or.inr hx
        | cons g rest => rw [dstep_pop _ _ _ _ _ _ _ _ _ hq] at hx; exact Or.inr hx

theorem inv_run (w : GraphAgentInstance) (t : ℕ) :
    Inv w (pos w t) (mem w t) ∧
      ∀ u, Vis w (mem w t).1 u → ∃ t' ≤ t, pos w t' = u := by
  induction t with
  | zero =>
    rw [mem_zero]
    exact ⟨inv_init w, fun u hu => by simp [dInit] at hu⟩
  | succ t ih =>
    refine ⟨?_, ?_⟩
    · rw [mem_succ, pos_succ]; exact inv_step w _ _ ih.1
    · intro u hu
      rw [mem_succ] at hu
      rcases dstep_vis_sub _ _ _ _ _ hu with h | h
      · exact ⟨t, Nat.le_succ t, w.nodeLabel.injective h.symm⟩
      · obtain ⟨t', ht', h'⟩ := ih.2 u h
        exact ⟨t', by omega, h'⟩

theorem done_succ (w : GraphAgentInstance) (t : ℕ) (hd : Done (mem w t)) :
    mem w (t + 1) = mem w t ∧ pos w (t + 1) = pos w t := by
  rcases hm : mem w t with ⟨vis, stk, md⟩
  rw [hm] at hd
  obtain ⟨rfl, rfl⟩ := hd
  rw [mem_succ, pos_succ, hm, dstep_done]
  exact ⟨rfl, rfl⟩

theorem done_or (w : GraphAgentInstance) (t : ℕ) :
    Done (mem w t) ∨ Phi w (mem w t) + t ≤ Phi w dInit := by
  induction t with
  | zero => right; rw [mem_zero]; simp
  | succ t ih =>
    rcases ih with h | h
    · left; rw [(done_succ w t h).1]; exact h
    · by_cases hd : Done (mem w (t + 1))
      · exact Or.inl hd
      · right
        by_cases hd' : Done (mem w t)
        · exact absurd (by rw [(done_succ w t hd').1]; exact hd') hd
        have := phi_lt w (pos w t) (mem w t) (inv_run w t).1 hd'
        rw [← mem_succ] at this
        omega

/-- The DFS is done by the round `3 n² + 2 n + 2`. -/
theorem done_at (w : GraphAgentInstance) : Done (mem w (3 * w.n * w.n + 2 * w.n + 2)) := by
  rcases done_or w (3 * w.n * w.n + 2 * w.n + 2) with h | h
  · exact h
  · have := phi_init_le w; omega

theorem done_le (w : GraphAgentInstance) (t : ℕ) (ht : 3 * w.n * w.n + 2 * w.n + 2 ≤ t) :
    aRun w t = aRun w (3 * w.n * w.n + 2 * w.n + 2) := by
  set T := 3 * w.n * w.n + 2 * w.n + 2
  have key : ∀ s, Done (mem w (T + s)) ∧ aRun w (T + s) = aRun w T := by
    intro s
    induction s with
    | zero => exact ⟨done_at w, rfl⟩
    | succ s ih =>
      have hds := done_succ w (T + s) ih.1
      refine ⟨by rw [← Nat.add_assoc, hds.1]; exact ih.1, ?_⟩
      rw [← ih.2, ← Nat.add_assoc]
      have hT : 1 ≤ T + s := by omega
      obtain ⟨r, hr⟩ : ∃ r, T + s = r + 1 := ⟨T + s - 1, by omega⟩
      have h2 : (aRun w (T + s)).2 = enc (mem w (T + s)) := by
        rw [hr, mem_succ]; simp [aRun, aStep, pos, mem]
      have hp := hds.2
      have hm := hds.1
      apply Prod.ext
      · exact hp
      · show (aStep w (aRun w (T + s))).2 = _
        rw [h2]
        show enc (dstep (mem w (T + s)) (w.nodeLabel (pos w (T + s))) (w.G.degree (pos w (T + s)))
          (rvn w (pos w (T + s)))).1 = _
        rw [← mem_succ, hm]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact (key s).2

/-- **Every node is visited by the round `3 n² + 2 n + 2`** on a connected graph. -/
theorem explored (w : GraphAgentInstance) (hconn : w.H.Connected) (u : Fin w.n) :
    ∃ t ≤ 3 * w.n * w.n + 2 * w.n + 2, pos w t = u := by
  set T := 3 * w.n * w.n + 2 * w.n + 2
  obtain ⟨hI, hR⟩ := inv_run w T
  have hd := done_at w
  rcases hm : mem w T with ⟨vis, stk, md⟩
  rw [hm] at hd hI hR
  obtain ⟨rfl, rfl⟩ := hd
  have hne : vis ≠ [] := hI.mode
  have hroot : Vis w vis (root w) := hI.rt.resolve_left hne
  have hclos : ∀ a b, w.H.Adj a b → Vis w vis a → Vis w vis b := by
    intro a b hab ha
    obtain ⟨p, hp, hpb⟩ := (w.compat a b).1 hab
    have := hI.fin a ha (by simp) p.val hp
    have hpe : nb w a p.val = b := by simp [nb, hp, hpb]
    rwa [hpe] at this
  have hwalk : ∀ a b (q : w.H.Walk a b), Vis w vis a → Vis w vis b := by
    intro a b q
    induction q with
    | nil => exact id
    | cons h _ ih => exact fun ha => ih (hclos _ _ h ha)
  obtain ⟨q⟩ := hconn.preconnected (root w) u
  exact hR u (hwalk _ _ q hroot)

/-! ## The program -/

/-- The action of a port number (`none`: stay). -/
def toAct {D : ℕ} : Option ℕ → MobilityMatters.Graphs.AgentsRound.AgentAct (Fin D)
  | none => .stay
  | some p => if h : p < D then .leave ⟨p, h⟩ else .stay

/-- **The DFS program**: one state, one data value, the DFS memory in the register. -/
noncomputable def dfsU : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight _ := ⟨⟨none, 0⟩, none, (0 : ℕ)⟩
  compute _ s v :=
    (s, ⟨⟨none, 0⟩, v.own.label,
      (enc (dstep (dec v.own.reg) (v.node.getD 0) v.degree (rvOf v.arrival)).1 : ℕ)⟩,
      toAct (dstep (dec v.own.reg) (v.node.getD 0) v.degree (rvOf v.arrival)).2)
  output _ := ⟨fun _ _ => ⟨none, none, none, none⟩⟩

theorem conf_eq (w : GraphAgentInstance) (hvis : w.labelsVisible = true)
    (hroot : ∀ a b, w.start a = w.start b)
    (h : (dfsU.runProgram w.team).agents = w.team)
    (e : MobilityMatters.Common.RelaxedExecution (graphAgentSystem w (dfsU.runProgram w.team))
      ((dfsU.runProgram w.team).toAlgorithm w))
    (hs : ∀ t, e.sched t = Set.univ) (hf : ∀ t i, e.FollowsStep t i)
    (h0 : e.conf 0 = parts_large_local.initialConf w (dfsU.runProgram w.team) h) :
    ∀ t i, (e.conf t i).1.1 = pos w t ∧ (e.conf t i).1.2.reg = (aRun w t).2 := by
  intro t
  induction t with
  | zero =>
    intro i
    rw [h0]
    exact ⟨hroot _ _, rfl⟩
  | succ t ih =>
    intro i
    have hfi := hf t i
    unfold MobilityMatters.Common.RelaxedExecution.FollowsStep at hfi
    rw [hfi, MobilityMatters.Common.step]
    simp only [hs, Set.mem_univ, ↓reduceIte]
    obtain ⟨ih1, ih2⟩ := ih i
    dsimp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed,
      GraphUniformProgram.runProgram, dfsU, collapseView, graphAgentSystem,
      MobilityMatters.Graphs.AgentsRound.labelledAgentSystem]
    simp only [hvis, ↓reduceIte, Option.getD_some, ih1, ih2]
    refine ⟨?_, rfl⟩
    show _ = mv w (pos w t) (dstep (dec (aRun w t).2) (w.nodeLabel (pos w t))
      (w.G.degree (pos w t)) (rvOf (fun q => if q.val < w.G.degree (pos w t) then w.G.rev (pos w t) q else q))).2
    generalize (dstep (dec (aRun w t).2) (w.nodeLabel (pos w t))
      (w.G.degree (pos w t)) (rvOf (fun q => if q.val < w.G.degree (pos w t) then w.G.rev (pos w t) q else q))).2 = a
    cases a with
    | none => rfl
    | some p =>
      by_cases hp : p < w.D
      · by_cases hd : p < w.G.degree (pos w t)
        · simp [toAct, mv, nb, hp, hd]
        · simp [toAct, mv, nb, hp, hd]
      · have hd : ¬ p < w.G.degree (pos w t) := fun hd =>
          hp (lt_of_lt_of_le hd (w.G.degree_le _))
        simp [toAct, mv, nb, hp, hd]

/-- **A DFS program for every team**: one index-free program `u` and a bound `F` such that on every
instance of `large_local` with any team (`Team.Any`) the registers stay bounded and every admitted run
(synchronous schedule, initial configuration, no faults, empty boards) has visited every node by the
round `F n`. -/
theorem largeLocal_dfs_program :
    ∃ u : GraphUniformProgram, ∃ F : ℕ → ℕ, ∀ w : GraphAgentInstance,
      { parts_large_local with
          team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
        }.instanceOk axes_large_local w →
      parts_large_local.RegBoundedOn axes_large_local w (u.runProgram w.team) ∧
        ∀ (h : (u.runProgram w.team).agents = w.team)
          (e : MobilityMatters.Common.RelaxedExecution (graphAgentSystem w (u.runProgram w.team))
            ((u.runProgram w.team).toAlgorithm w)),
          parts_large_local.timing.predicate e.sched →
          e.conf 0 = parts_large_local.initialConf w (u.runProgram w.team) h →
          parts_large_local.execOk axes_large_local w h e →
          ∃ r ≤ F w.n, MobilityMatters.Specs.TeamExploresBy (agentPosition e) r := by
  refine ⟨dfsU, fun n => 3 * n * n + 2 * n + 2, ?_⟩
  intro w hw
  have hroot : ∀ a b, w.start a = w.start b := hw.2.2.2.2.1
  have hconn : w.H.Connected := hw.2.2.2.2.2.1
  have hvis : w.labelsVisible = true := hw.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_⟩
  · set T := 3 * w.n * w.n + 2 * w.n + 2
    refine ⟨(Finset.range (T + 1)).sup (fun t => Nat.size (aRun w t).2), ?_⟩
    rintro _ ⟨r, ⟨h, e, t, i, hT, h0, hex, -, -, rfl⟩, rfl⟩
    have hc := (conf_eq w hvis hroot h e hT hex.1 h0 t i).2
    change Nat.size (e.conf t i).1.2.reg ≤ _
    rw [hc]
    by_cases ht : t ≤ T
    · exact Finset.le_sup (f := fun t => Nat.size (aRun w t).2) (Finset.mem_range.2 (by omega))
    · rw [done_le w t (by omega)]
      exact Finset.le_sup (f := fun t => Nat.size (aRun w t).2) (Finset.mem_range.2 (by omega))
  · intro h e hT h0 hex
    refine ⟨3 * w.n * w.n + 2 * w.n + 2, le_rfl, fun u => ?_⟩
    obtain ⟨t, ht, hu⟩ := explored w hconn u
    have h0lt : 0 < (dfsU.runProgram w.team).agents :=
      lt_of_lt_of_le Nat.zero_lt_one (dfsU.runProgram w.team).hagents
    exact ⟨t, ht, ⟨0, h0lt⟩, (conf_eq w hvis hroot h e hT hex.1 h0 t _).1.trans hu⟩

end MobilityMatters.Survey.CollaborativeExploration.LargeLocalRoundUpperDFS
