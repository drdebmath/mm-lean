module

public import MobilityMatters.Survey.CollisionFreeExploration.Models.Assumptions.TwoPresencePebbles
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.ThreeColourProtocol

@[expose] public section

/-!
# Collision-free exploration, `two-presence-pebbles`: the three audited rows

Hub task 409. Variant `two_presence_pebbles` of the family `collision-free-exploration` (two
identical agents on an anonymous connected graph, told `n`, sensing the presence of the other
agent on a neighbouring node, adversarial wake-up, coloured pebbles placed by an oracle), model
`Models.model_two_presence_pebbles`. Audit: hub task 186 (accepted, commit `372e68de`).

| source | Lean name | status |
|---|---|---|
| [Das2025Collisionfree] Theorem 2.2, p. 28 (time: remark of §2.3, p. 29) | `obligation_Das2025Collisionfree_two_presence_pebbles_0` | PROVED (via `ThreeColourProtocol.three_colour_explore`, subtask 494 and its subtasks, all sorry-free; time from `lastWake`, declared) |
| [Das2025Collisionfree] Lemmas 2.1, 2.2, Theorem 2.1, pp. 6-7 (class `G`: p. 5) | `obligation_lb_Das2025Collisionfree_two_presence_pebbles_0` | PROVED |
| survey "2 or 3" (Theorem 2.2 and Theorem 2.1) | `obligation_optimal_colours_two_presence_pebbles` | PROVED (gap 2 or 3: three colours suffice, one does not; whether two suffice is open) |

**The lower bound (Theorem 2.1).** The class `G` of §2.1 (p. 5): the 4-cycle `x, x', y, y'`
with the chord `x - y`, the port `2` of the chord exchanged with the port `j` at `x` and `y`
(`gG j`, `j = 0, 1, 2`), the agents on `x` and `y`. Every node other than `x` is a neighbour of
`x` (and likewise for `y`), so as long as neither agent has made its first move each agent sees
the same view in every round, `V b` (degree `3`, its pebble `b`, the other agent present, no
entry port): its rounds up to its first move are a function of `b` alone (`act'`). Its first
action that changes something is `Move(p, t)` (`Mv`) or a stop, or there is none (the paper's
`Nevermove()`). `inv_all`/`stay`/`first_move`/`home` follow the run up to the first move.
Lemma 2.1 (`hne`): in every `G_j` the two start nodes carry different colours, otherwise both
agents never move (`never_never`: `x'` is never visited), or move by the port `j` with the agent
on `x` woken one round earlier (`collide`), or move together by another port into the same node
(`same_node`). Lemma 2.2 (`key`): with at most one colour the two values are `0` and `1`; the
value whose first move `Move(p, t)` comes first (ties included) is, in the graph `G_p`, on one of
the two start nodes, and woken one round before the other agent it enters the other start node
while that agent is still there (`collide`). The paper fixes the placement before choosing the
graph `G_i` of its cases; the placement may depend on the graph, and the proof above covers that
by using only that the two values are `0` and `1` in every `G_j`.
`obligation_lb_Das2025Collisionfree_two_presence_pebbles_0_met`: the question is not vacuous
(`degRule`, no pebble, solves an admitted instance on the path of three nodes).

**Model readings and declared deviations the proof relies on** (audit #186, model docstring):
the oracle reads the graph, the team and the start nodes, not the wake-up rounds (finding E1,
fixed in Lean `275e2cd2`: `pebbles` passes `wake := 0`; `pebbles_inst` is `rfl`), which is the
paper's `L : (G, v₁, v₂) ↦ …` (p. 3); the agents are told `n` (`knowledge := .exactN`, E2) and
both are told the same thing (`know_inst`); a sleeping agent is sensed by its neighbours (model
docstring, "Vision"); the adversary chooses the wake-up rounds (`start := .delay`). The lower
bound uses one admitted instance class only (`n = 4`, `3 ≤ n` holds).

The upper half (Theorem 2.2, three colours, time `O(Δ^D)`) is
`ThreeColourProtocol.three_colour_explore` (hub task 494, a lemma file), stated as the generated
row; rows 1 and 3 are term-level uses of it. It relies on the declared deviations listed in that
file: time counted from the later wake-up (`lastWake`), exact `n` (E2), the entry port (E3), the
oracle of E1, a sleeping agent sensed. The algorithm is an own protocol in the shape of Das's four
phases (docstring of `Lemmas/ThreeColourAlgo.lean`); the row is an existence statement.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.RowsTwoPresencePebbles

open MobilityMatters.Formalization hiding Covers
open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models

/-! ## The class `G` of [Das2025Collisionfree] §2.1 -/

/-- The port `2` exchanged with the port `j`. -/
def sw (j p : ℕ) : ℕ := if p = j then 2 else if p = 2 then j else p

/-- The base graph (the graph `G₂`): nodes `0 = x`, `1 = x'`, `2 = y`, `3 = y'`. -/
def baseNbr (v : Fin 4) (p : ℕ) : Fin 4 :=
  if v.val = 0 then (if p = 0 then 1 else if p = 1 then 3 else 2)
  else if v.val = 1 then (if p = 0 then 0 else 2)
  else if v.val = 2 then (if p = 0 then 1 else if p = 1 then 3 else 0)
  else (if p = 0 then 2 else 0)

/-- The port at the destination `baseNbr v p` that returns to `v` in the base graph, before the swap `sw` is applied in `gG`. For example, port `0` from `0` leads to `1`, and `baseBack 0 0 = 0`, the port at `1` leading back to `0`. -/
def baseBack (v : Fin 4) (p : ℕ) : ℕ :=
  if v.val = 0 then (if p = 0 then 0 else if p = 1 then 1 else 2)
  else if v.val = 1 then (if p = 0 then 0 else 0)
  else if v.val = 2 then (if p = 0 then 1 else if p = 1 then 0 else 2)
  else (if p = 0 then 1 else 1)

/-- A start node (`x` or `y`). -/
def isXY (v : Fin 4) : Bool := v.val = 0 || v.val = 2

/-- The graph `G_j`. -/
abbrev gG (j : ℕ) : CFGraph where
  n := 4
  deg v := if isXY v then 3 else 2
  nbr v p := baseNbr v (if isXY v then sw j p else p)
  back v p :=
    let q := if isXY v then sw j p else p
    if isXY (baseNbr v q) then sw j (baseBack v q) else baseBack v q

/-- The port numbering of `gG j` satisfies `CFGraph.PortsOk`: the degrees are `3` on the start nodes (`isXY`) and `2` elsewhere, and the neighbours given by `baseNbr` after the swap `sw j` do not identify two distinct ports of a node. -/
theorem gG_portsOk (j : Fin 3) : (gG j).PortsOk := by
  have h3 : ∀ v : Fin 4, ∀ p, p < 3 → ∀ q, q < 3 → p < (gG j).deg v → q < (gG j).deg v →
      (gG j).nbr v p = (gG j).nbr v q → p = q := by
    fin_cases j <;> decide
  have hd : ∀ v : Fin 4, (gG j).deg v ≤ 3 := by
    intro v; show (if isXY v then 3 else 2) ≤ 3; split <;> omega
  refine ⟨by fin_cases j <;> decide, by fin_cases j <;> decide, ?_⟩
  intro v p q hp hq
  exact h3 v p (lt_of_lt_of_le hp (hd v)) q (lt_of_lt_of_le hq (hd v)) hp hq

/-- All port words of length at most `2` over the ports `0`, `1` and `2`: the empty word, the three singletons and the nine pairs. Used in `gG_connected` as the list of candidate witnesses for reachability between nodes of `gG j`. -/
def cands : List (List ℕ) :=
  [[], [0], [1], [2], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [2, 0], [2, 1], [2, 2]]

/-- The graph `gG j` is connected: for every pair of nodes `u` and `v` of `Fin 4` there is a port word `w` with `(gG j).endNode u w = some v`. -/
theorem gG_connected (j : Fin 3) : (gG j).Connected := by
  have h : ∀ u v : Fin 4, ∃ w ∈ cands, (gG j).endNode u w = some v := by
    fin_cases j <;> decide +kernel
  intro u v
  obtain ⟨w, -, hw⟩ := h u v
  exact ⟨w, hw⟩

/-- The instance: the graph `G_j`, the agents on `x` and `y`, woken in the rounds `wk`. -/
abbrev inst (j : ℕ) (wk : Fin 2 → ℕ) : CFInstance where
  g := gG j
  k := 2
  start := ![(0 : Fin 4), 2]
  wake := wk
  bound := 4

/-- The instance `inst j wk` — the graph `gG j`, two agents starting on the distinct start nodes `0` and `2`, woken in the rounds given by `wk`, with bound `4` — is well-formed under `axes_two_presence_pebbles`. This uses `gG_portsOk j` and `gG_connected j`; no fault hypothesis is involved. -/
theorem inst_wf (j : Fin 3) (wk : Fin 2 → ℕ) :
    WellFormed axes_two_presence_pebbles (inst j wk) := by
  refine ⟨gG_portsOk j, gG_connected j, ?_, ?_, ?_, ?_, trivial⟩
  · intro a b hab
    change Fin 2 at a b
    fin_cases a <;> fin_cases b <;> first | rfl | (simp at hab)
  · show 2 = 2 ∧ 3 ≤ 4
    exact ⟨rfl, by omega⟩
  · intro h; cases h
  · intro h; cases h

/-- The view of an agent on its start node, the other agent on its start node. -/
def V (b : ℕ) : View where
  deg := 3
  label := 0
  nbrLabels := []
  pebble := b
  presence := true
  ball _ := none
  same _ _ := false
  link _ _ _ := false
  entry := none

/-- The initial view of agent `i` in `inst j wk`, seen with no entry port, is `V` of the pebble colour the oracle puts on the start node `(inst j wk).start i`. That is, the view has degree `3`, the pebble colour `pebbles alg (inst j wk) ((inst j wk).start i)`, and `presence = true`, since the other agent is on its start node. -/
theorem view_start (j : Fin 3) (wk : Fin 2 → ℕ) (alg : CFAlgo) (i : Fin 2) :
    viewAt axes_two_presence_pebbles alg (inst j wk) (inst j wk).start i none =
      V (pebbles alg (inst j wk) ((inst j wk).start i)) := by
  change Fin 2 at i
  fin_cases j <;> fin_cases i <;> rfl

/-! ## The run while the agents are on their start nodes -/

/-- The colour the oracle puts on the start node of agent `i` in `G_j`: it does not depend on the
wake-up rounds (finding E1 of hub task 186: the oracle reads `wake := 0`). -/
def peb (alg : CFAlgo) (j : ℕ) (i : Fin 2) : ℕ :=
  alg.oracle (inst j (fun _ => 0)) (![(0 : Fin 4), 2] i)

/-- The pebble colour on the start node of agent `i` in `inst j wk` is `peb alg j i`. In particular it does not depend on the wake-up rounds `wk`: `peb` is defined through the instance with all wake-up rounds `0`, as the oracle reads only the graph and the start nodes. -/
theorem pebbles_inst (alg : CFAlgo) (j : ℕ) (wk : Fin 2 → ℕ) (i : Fin 2) :
    pebbles alg (inst j wk) ((inst j wk).start i) = peb alg j i := rfl

/-- What both agents are told: `n = 4`. -/
def K : Know := ⟨some 4, none⟩

/-- Agent `i` in `inst j wk` is told exactly `K = ⟨some 4, none⟩`: the bound `n = 4` and nothing else. The same knowledge is given to both agents. -/
theorem know_inst (j : ℕ) (wk : Fin 2 → ℕ) (i : Fin 2) :
    know axes_two_presence_pebbles (inst j wk) i = K := rfl

/-- The action of an agent that has seen the view `V b` in each of its `m` rounds. -/
def act' (alg : CFAlgo) (b m : ℕ) : CFAction := alg.act K (List.replicate m (V b))

/-- An action that changes something on a start node (of degree `3`): stop, or cross a port. -/
def Eff : CFAction → Prop
  | .stop => True
  | .move p => p < 3
  | .stay => False

/-- `Move(p, t)` of the paper: the first action that changes something is the move by the
port `p`, in the local round `t`. -/
def Mv (alg : CFAlgo) (b p t : ℕ) : Prop :=
  1 ≤ t ∧ p < 3 ∧ act' alg b t = .move p ∧ ∀ m, 1 ≤ m → m < t → ¬ Eff (act' alg b m)

/-- The first effective move of the algorithm `alg` seeing the view `V b` repeatedly is unique: if `Mv alg b p t` and `Mv alg b p' t'` both hold, then the port and the local round agree, `p = p'` and `t = t'`. -/
theorem Mv_unique {alg : CFAlgo} {b p t p' t' : ℕ} (h : Mv alg b p t) (h' : Mv alg b p' t') :
    p = p' ∧ t = t' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  rcases lt_trichotomy t t' with hl | rfl | hl
  · exact absurd (by rw [h3]; exact h2) (h4' t h1 hl)
  · rw [h3] at h3'; cases h3'; exact ⟨rfl, rfl⟩
  · exact absurd (by rw [h3']; exact h2') (h4 t' h1' hl)

/-- No action that changes something up to the global round `s`. -/
def Quiet (alg : CFAlgo) (b w s : ℕ) : Prop := ∀ m, 1 ≤ m → m + w ≤ s → ¬ Eff (act' alg b m)

/-- The state of an agent that has done nothing yet. -/
def qstate (alg : CFAlgo) (j : ℕ) (wk : Fin 2 → ℕ) (s : ℕ) (i : Fin 2) : AState 4 :=
  ⟨![(0 : Fin 4), 2] i, List.replicate (s - wk i) (V (peb alg j i)), false, none⟩

local notation "ax" => axes_two_presence_pebbles

/-- **The invariant** of an agent: it has done nothing yet, or it has stopped on its start node,
or it has made its first move. -/
def Inv (alg : CFAlgo) (j : Fin 3) (wk : Fin 2 → ℕ) (s : ℕ) (i : Fin 2) : Prop :=
  (Quiet alg (peb alg j i) (wk i) s ∧ run ax alg (inst j wk) s i = qstate alg j wk s i) ∨
  ((run ax alg (inst j wk) s i).pos = ![(0 : Fin 4), 2] i ∧
    (run ax alg (inst j wk) s i).stopped = true ∧
    ∃ m, 1 ≤ m ∧ m + wk i ≤ s ∧ Eff (act' alg (peb alg j i) m)) ∨
  (∃ p t, Mv alg (peb alg j i) p t ∧ t + wk i ≤ s)

/-- The start node of agent `i`, `![(0 : Fin 4), 2] i`, is one of the two start nodes `x = 0` or `y = 2`, so `isXY` of it is `true`. -/
theorem isXY_start (i : Fin 2) : isXY (![(0 : Fin 4), 2] i) = true := by
  change Fin 2 at i
  fin_cases i <;> rfl

/-- One round of an agent that has done nothing yet, both agents on their start nodes. -/
theorem step_quiet (alg : CFAlgo) (j : Fin 3) (wk : Fin 2 → ℕ) (s : ℕ) (i : Fin 2)
    (hpos : ∀ k, pos ax alg (inst j wk) s k = ![(0 : Fin 4), 2] k)
    (hrun : run ax alg (inst j wk) s i = qstate alg j wk s i) (hw : wk i ≤ s) :
    run ax alg (inst j wk) (s + 1) i =
      applyAct (gG j) (![(0 : Fin 4), 2] i) none
        (List.replicate (s + 1 - wk i) (V (peb alg j i)))
        (act' alg (peb alg j i) (s + 1 - wk i)) := by
  have hs : (run ax alg (inst j wk) s i).stopped = false := by rw [hrun]; rfl
  rw [run_succ_of_awake ax alg (inst j wk) s i hw hs]
  have hposf : pos ax alg (inst j wk) s = (inst j wk).start := funext hpos
  have hrep : List.replicate (s - wk i) (V (peb alg j i)) ++ [V (peb alg j i)] =
      List.replicate (s + 1 - wk i) (V (peb alg j i)) := by
    rw [show s + 1 - wk i = (s - wk i) + 1 by omega, List.replicate_succ']
  rw [hposf, hrun]
  simp only [qstate]
  rw [view_start, pebbles_inst, know_inst, hrep]
  rfl

/-- At global round `0`, the invariant `Inv alg j wk 0 i` holds for agent `i`: the quiet alternative of `Inv` applies, vacuously, since `1 ≤ m` and `m + wk i ≤ 0` cannot both hold, and the state is `qstate alg j wk 0 i`. -/
theorem inv_zero (alg : CFAlgo) (j : Fin 3) (wk : Fin 2 → ℕ) (i : Fin 2) : Inv alg j wk 0 i :=
  Or.inl ⟨fun m h1 h2 => by omega, by simp [qstate]; rfl⟩

/-- The invariant is preserved from round `s` to round `s + 1`. Assuming every agent `k` is still on its start node `![(0 : Fin 4), 2] k` at round `s` (`hpos`) and `Inv alg j wk s i` holds for agent `i`, then `Inv alg j wk (s + 1) i` holds. The proof distinguishes whether agent `i` is still asleep, still quiet and awake, stopping, making its first move by a port below `3`, or already in one of the stopped / first-move cases of `Inv`. -/
theorem inv_succ (alg : CFAlgo) (j : Fin 3) (wk : Fin 2 → ℕ) (s : ℕ) (i : Fin 2)
    (hpos : ∀ k, pos ax alg (inst j wk) s k = ![(0 : Fin 4), 2] k)
    (h : Inv alg j wk s i) : Inv alg j wk (s + 1) i := by
  rcases h with ⟨hq, hrun⟩ | ⟨hp, hst⟩ | ⟨p, t, hm, ht⟩
  · by_cases hw : s < wk i
    · left
      refine ⟨fun m h1 h2 => by omega, ?_⟩
      rw [run_succ_of_asleep ax alg (inst j wk) s i hw, hrun]
      simp only [qstate, show s + 1 - wk i = s - wk i by omega]
    · unfold Inv
      rw [step_quiet alg j wk s i hpos hrun (by omega)]
      have hq' : ∀ m, 1 ≤ m → m < s + 1 - wk i → ¬ Eff (act' alg (peb alg j i) m) :=
        fun m h1 h2 => hq m h1 (by omega)
      have hquiet : ¬ Eff (act' alg (peb alg j i) (s + 1 - wk i)) →
          Quiet alg (peb alg j i) (wk i) (s + 1) := by
        intro hne m h1 h2
        rcases Nat.lt_or_ge (m + wk i) (s + 1) with hl | hl
        · exact hq m h1 (by omega)
        · rw [show m = s + 1 - wk i by omega]; exact hne
      cases ha : act' alg (peb alg j i) (s + 1 - wk i) with
      | stay =>
        left
        refine ⟨hquiet (by rw [ha]; exact id), rfl⟩
      | stop =>
        right; left
        exact ⟨rfl, rfl, s + 1 - wk i, by omega, by omega, by rw [ha]; trivial⟩
      | move p =>
        by_cases hp : p < 3
        · right; right
          exact ⟨p, s + 1 - wk i, ⟨by omega, hp, ha, hq'⟩, by omega⟩
        · left
          refine ⟨hquiet (by rw [ha]; exact hp), ?_⟩
          simp only [applyAct, CFGraph.after, qstate, isXY_start, ite_true]
          simp only [hp, ite_false]
  · obtain ⟨hst, m, hm1, hm2, hm3⟩ := hst
    right; left
    rw [run_succ_of_stopped ax alg (inst j wk) s i hst]
    exact ⟨hp, hst, m, hm1, by omega, hm3⟩
  · right; right
    exact ⟨p, t, hm, by omega⟩

theorem inv_all (alg : CFAlgo) (j : Fin 3) (wk : Fin 2 → ℕ) (S : ℕ)
    (hpos : ∀ s < S, ∀ k, pos ax alg (inst j wk) s k = ![(0 : Fin 4), 2] k) :
    ∀ s ≤ S, ∀ i, Inv alg j wk s i := by
  intro s
  induction s with
  | zero => intro _ i; exact inv_zero alg j wk i
  | succ s ih =>
    intro hs i
    exact inv_succ alg j wk s i (hpos s (by omega)) (ih (by omega) i)

/-- **An agent that has not made its first move is on its start node.** -/
theorem stay (alg : CFAlgo) (j : Fin 3) (wk : Fin 2 → ℕ) (S : ℕ) (i : Fin 2)
    (hpos : ∀ s < S, ∀ k, pos ax alg (inst j wk) s k = ![(0 : Fin 4), 2] k)
    (hno : ¬ ∃ p t, Mv alg (peb alg j i) p t ∧ t + wk i ≤ S) :
    pos ax alg (inst j wk) S i = ![(0 : Fin 4), 2] i := by
  rcases inv_all alg j wk S hpos S le_rfl i with ⟨-, hrun⟩ | ⟨hp, -, -⟩ | h
  · unfold pos; rw [hrun]; rfl
  · exact hp
  · exact absurd h hno

/-- **The first move**: `Move(p, t)` puts the agent behind the port `p` of its start node at
the global round `t + wake`. -/
theorem first_move (alg : CFAlgo) (j : Fin 3) (wk : Fin 2 → ℕ) (i : Fin 2) {p t : ℕ}
    (hm : Mv alg (peb alg j i) p t)
    (hpos : ∀ s < t + wk i, ∀ k, pos ax alg (inst j wk) s k = ![(0 : Fin 4), 2] k) :
    pos ax alg (inst j wk) (t + wk i) i = (gG j).nbr (![(0 : Fin 4), 2] i) p := by
  obtain ⟨h1, hp3, hact, hfirst⟩ := hm
  have hsS : t + wk i = (t - 1 + wk i) + 1 := by omega
  rcases inv_all alg j wk (t - 1 + wk i) (fun s hs => hpos s (by omega)) _ le_rfl i with
    ⟨-, hrun⟩ | ⟨-, hst⟩ | ⟨p', t', hm', ht'⟩
  · rw [hsS]
    unfold pos
    rw [step_quiet alg j wk _ i (hpos _ (by omega)) hrun (by omega),
      show t - 1 + wk i + 1 - wk i = t by omega, hact]
    simp only [applyAct, CFGraph.after, isXY_start, ite_true]
    simp only [hp3, ite_true]
  · obtain ⟨-, m, hm1, hm2, hm3⟩ := hst
    exact absurd hm3 (hfirst m hm1 (by omega))
  · exact absurd (Mv_unique ⟨h1, hp3, hact, hfirst⟩ hm').2 (by omega)

/-- **Both agents are home** in every round before the first move of either. -/
theorem home (alg : CFAlgo) (j : Fin 3) (wk : Fin 2 → ℕ) (S : ℕ)
    (hS : ∀ k p t, Mv alg (peb alg j k) p t → S < t + wk k) :
    ∀ k, pos ax alg (inst j wk) S k = ![(0 : Fin 4), 2] k := by
  induction S using Nat.strong_induction_on with
  | _ S ih =>
    intro k
    refine stay alg j wk S k (fun s hs => ih s hs fun k p t h => by have := hS k p t h; omega) ?_
    rintro ⟨p, t, hm, ht⟩
    have := hS k p t hm
    omega

/-- The port `j` of a start node of `G_j` leads to the other start node. -/
theorem nbr_start_j (j : Fin 3) (i : Fin 2) :
    (gG j).nbr (![(0 : Fin 4), 2] i) j = ![(0 : Fin 4), 2] (1 - i) := by
  change Fin 2 at i
  fin_cases j <;> fin_cases i <;> rfl

/-- Every other port of a start node of `G_j` leads to the node the same port of the other start
node leads to. -/
theorem nbr_start_ne (j : Fin 3) (p : ℕ) (hp : p < 3) (hpj : p ≠ j) :
    (gG j).nbr (![(0 : Fin 4), 2] 0) p = (gG j).nbr (![(0 : Fin 4), 2] 1) p := by
  have : ∀ q < 3, q ≠ (j : ℕ) →
      (gG j).nbr (![(0 : Fin 4), 2] 0) q = (gG j).nbr (![(0 : Fin 4), 2] 1) q := by
    fin_cases j <;> decide
  exact this p hp hpj

/-- **Lemma 2.2 (cases 1-4) and Lemma 2.1 (case 2, `i = 0`)**: in `G_j`, if agent `i` makes the
move `Move(j, t)` and the other agent does not move before its local round `t`, the adversary
wakes agent `i` one round before the other, and agent `i` enters the start node of the other
agent while it is still there. -/
theorem collide (alg : CFAlgo) (j : Fin 3) (i : Fin 2) {t : ℕ}
    (hm : Mv alg (peb alg j i) j t)
    (hother : ∀ p' t', Mv alg (peb alg j (1 - i)) p' t' → t ≤ t') :
    ¬ NoCollision ax alg (inst j (fun k => if k = i then 0 else 1)) := by
  intro hnc
  set wk : Fin 2 → ℕ := fun k => if k = i then 0 else 1 with hwk
  have hwi : wk i = 0 := by simp [hwk]
  have hwo : wk (1 - i) = 1 := by
    change Fin 2 at i; fin_cases i <;> simp [hwk]
  have hk : ∀ k : Fin 2, k = i ∨ k = 1 - i := by
    change Fin 2 at i; intro k; fin_cases i <;> fin_cases k <;> simp
  have hpos : ∀ s < t + wk i, ∀ k, pos ax alg (inst j wk) s k = ![(0 : Fin 4), 2] k := by
    intro s hs
    refine home alg j wk s fun k p t' h => ?_
    rcases hk k with rfl | rfl
    · have := (Mv_unique hm h).2; omega
    · have := hother p t' h; omega
  have h1 := first_move alg j wk i hm hpos
  rw [hwi, Nat.add_zero, nbr_start_j] at h1
  have h2 : pos ax alg (inst j wk) t (1 - i) = ![(0 : Fin 4), 2] (1 - i) := by
    refine stay alg j wk t (1 - i) (fun s hs => hpos s (by omega)) ?_
    rintro ⟨p, t', h, ht⟩
    have := hother p t' h
    omega
  have hne : (i : Fin 2) ≠ 1 - i := by fin_cases i <;> decide
  exact hnc t i (1 - i) hne (h1.trans h2.symm)

/-- **Lemma 2.1, case 2 (`i ≠ 0`)**: in `G_j`, if both agents make the move `Move(p, t)` with
`p ≠ j`, woken together they step on the same node in the same round. -/
theorem same_node (alg : CFAlgo) (j : Fin 3) {p t : ℕ} (hpj : p ≠ j)
    (h0 : Mv alg (peb alg j 0) p t) (h1 : Mv alg (peb alg j 1) p t) :
    ¬ NoCollision ax alg (inst j (fun _ => 0)) := by
  intro hnc
  have hpos : ∀ s < t, ∀ k, pos ax alg (inst j (fun _ => 0)) s k = ![(0 : Fin 4), 2] k := by
    intro s hs
    refine home alg j _ s fun k p' t' h => ?_
    change Fin 2 at k
    fin_cases k
    · have := (Mv_unique h0 h).2; simp; omega
    · have := (Mv_unique h1 h).2; simp; omega
  have e0 := first_move alg j (fun _ => 0) 0 h0 hpos
  have e1 := first_move alg j (fun _ => 0) 1 h1 hpos
  exact hnc t 0 1 (show (0 : Fin 2) ≠ 1 by decide) (e0.trans ((nbr_start_ne j p h0.2.1 hpj).trans e1.symm))

/-- **Lemma 2.1, case 1**: if neither agent ever moves, the node `x'` is never visited. -/
theorem never_never (alg : CFAlgo) (j : Fin 3) (hno : ∀ k p t, ¬ Mv alg (peb alg j k) p t) :
    ¬ Covers ax alg (inst j (fun _ => 0)) := by
  intro hcov
  obtain ⟨t, i, hi⟩ := (hcov : ∀ v : Fin 4, ∃ t i, pos ax alg (inst j (fun _ => 0)) t i = v) 1
  rw [home alg j _ t (fun k p t' h => absurd h (hno k p t')) i] at hi
  change Fin 2 at i
  fin_cases i <;> simp [Fin.ext_iff] at hi

/-- **Theorem 2.1 of [Das2025Collisionfree]**: no algorithm whose pebbles have at most one
colour explores all of `G_0`, `G_1`, `G_2` from `x` and `y` under every wake-up schedule. -/
theorem one_colour_fails (alg : CFAlgo) (hadm : Admissible ax alg) (hc : alg.colours ≤ 1)
    (hsol : ∀ (j : Fin 3) (wk : Fin 2 → ℕ), Solves ax alg (inst j wk)) : False := by
  have hle : ∀ (j : Fin 3) k, peb alg j k ≤ 1 := fun j k => (hadm.1 _ _).trans hc
  -- Lemma 2.1: the two start nodes carry different colours in every `G_j`.
  have hne : ∀ j : Fin 3, peb alg j 0 ≠ peb alg j 1 := by
    intro j heq
    by_cases hm : ∃ p t, Mv alg (peb alg j 0) p t
    · obtain ⟨p, t, hm⟩ := hm
      by_cases hpj : p = j
      · subst hpj
        refine collide alg j 0 hm (fun p' t' h => ?_) (hsol j _).1
        rw [show (1 : Fin 2) - 0 = 1 from rfl, ← heq] at h
        exact (Mv_unique hm h).2.le
      · exact same_node alg j hpj hm (heq ▸ hm) (hsol j _).1
    · refine never_never alg j (fun k p t h => hm ?_) (hsol j _).2.1
      change Fin 2 at k
      fin_cases k
      · exact ⟨p, t, h⟩
      · exact ⟨p, t, heq ▸ h⟩
  -- The colours of the two start nodes are `0` and `1`, in some order.
  have hval : ∀ (j : Fin 3) (v : ℕ), v ≤ 1 → ∃ i : Fin 2, peb alg j i = v ∧
      ∀ u, u ≤ 1 → u ≠ v → peb alg j (1 - i) = u := by
    intro j v hv
    have h0 := hle j 0
    have h1 := hle j 1
    have hn := hne j
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with rfl | rfl
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h0 with h | h
      · exact ⟨0, h, fun u hu hu0 => by
          show peb alg j 1 = u; omega⟩
      · exact ⟨1, by omega, fun u hu hu0 => by
          show peb alg j 0 = u; omega⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h0 with h | h
      · exact ⟨1, by omega, fun u hu hu0 => by
          show peb alg j 0 = u; omega⟩
      · exact ⟨0, h, fun u hu hu0 => by
          show peb alg j 1 = u; omega⟩
  -- Lemma 2.2: the colour whose first move comes first fails in the graph of its port.
  have key : ∀ v u p t, v ≤ 1 → u ≤ 1 → u ≠ v → Mv alg v p t →
      (∀ p' t', Mv alg u p' t' → t ≤ t') → False := by
    intro v u p t hv hu huv hm hu'
    obtain ⟨i, hi, hoth⟩ := hval ⟨p, hm.2.1⟩ v hv
    refine collide alg ⟨p, hm.2.1⟩ i (by rw [hi]; exact hm) (fun p' t' h => hu' p' t' ?_)
      (hsol _ _).1
    rw [hoth u hu huv] at h
    exact h
  by_cases h0 : ∃ p t, Mv alg 0 p t
  · obtain ⟨p, t, hm0⟩ := h0
    by_cases h1 : ∃ p t, Mv alg 1 p t
    · obtain ⟨p1, t1, hm1⟩ := h1
      rcases le_total t t1 with h | h
      · exact key 0 1 p t (by omega) le_rfl (by omega) hm0
          fun p' t' h' => (Mv_unique hm1 h').2 ▸ h
      · exact key 1 0 p1 t1 le_rfl (by omega) (by omega) hm1
          fun p' t' h' => (Mv_unique hm0 h').2 ▸ h
    · exact key 0 1 p t (by omega) le_rfl (by omega) hm0 fun p' t' h' => absurd ⟨p', t', h'⟩ h1
  · by_cases h1 : ∃ p t, Mv alg 1 p t
    · obtain ⟨p1, t1, hm1⟩ := h1
      exact key 1 0 p1 t1 le_rfl (by omega) (by omega) hm1 fun p' t' h' => absurd ⟨p', t', h'⟩ h0
    · refine never_never alg 0 (fun k p t h => ?_) (hsol 0 _).2.1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle 0 k) with hk | hk
      · exact h0 ⟨p, t, hk ▸ h⟩
      · exact h1 ⟨p, t, hk ▸ h⟩

/-! ## Non-vacuity: the class of the lower bound is met

An algorithm with no pebble at all (`degRule`, as `Proofs.degRule`, repeated here because
`Proofs.lean` is a row-proof file and is not imported) solves an admitted instance: the path of
three nodes, the agents on an end and on the middle node, woken together.  The graph `p3` and its
facts `p3_portsOk`, `p3_connected` are those of the lemma file `Lemmas/BipartiteProtocol.lean`
(in this file's imports through `Lemmas/ThreeColourProtocol.lean`; hub task 691 removed the copy
kept here).  The instance `easyInst`, its well-formedness under this variant's `ax` and `degRule`
are local. -/

/-- One agent on an end, the other on the middle node, woken together, on the path of three nodes
`BipartiteProtocol.p3`. -/
abbrev easyInst : CFInstance where
  g := BipartiteProtocol.p3
  k := 2
  start := ![0, 1]
  wake := ![0, 0]
  bound := 3

theorem easyInst_wf : WellFormed ax easyInst := by
  refine ⟨BipartiteProtocol.p3_portsOk, BipartiteProtocol.p3_connected, ?_, ?_, ?_, ?_, trivial⟩
  · intro a b hab
    change Fin 2 at a b
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  · show 2 = 2 ∧ 3 ≤ 3
    exact ⟨rfl, le_refl _⟩
  · intro h; cases h
  · intro h; cases h

/-- The rule: on a node of degree `2`, cross the port `1`; elsewhere stop (as `Proofs.degRule`). -/
def degRule : CFAlgo where
  colours := 0
  oracle _ _ := 0
  act _ h := match h.getLast? with
    | some V => if V.deg = 2 then .move 1 else .stop
    | none => .stop

theorem degRule_solves : Solves ax degRule easyInst := by
  have hrun2 : ∀ i, (run ax degRule easyInst 2 i).stopped = true := by decide
  have hpos : ∀ t < 3, ∀ i j, i ≠ j → pos ax degRule easyInst t i ≠ pos ax degRule easyInst t j := by
    decide
  have hconst := fun s i => run_add_of_stopped ax degRule easyInst 2 i (hrun2 i) s
  refine ⟨?_, ?_, ?_⟩
  · intro t i j hij
    rcases Nat.lt_or_ge t 3 with ht | ht
    · exact hpos t ht i j hij
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
      have := hpos 2 (by omega) i j hij
      unfold pos at this ⊢
      rw [hconst s i, hconst s j]
      exact this
  · show ∀ v : Fin 3, ∃ t i, pos ax degRule easyInst t i = v
    intro v
    fin_cases v
    · exact ⟨0, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
    · exact ⟨1, 1, by decide⟩
  · intro i
    exact ⟨2, hrun2 i, fun h => by cases h⟩

/-! ## The rows -/

/-- **Row `obligation_lb_Das2025Collisionfree_two_presence_pebbles_0`** ([Das2025Collisionfree]
Lemmas 2.1, 2.2, Theorem 2.1, pp. 6-7): no algorithm whose pebbles have at most one colour
explores every admitted instance without collision. -/
theorem obligation_lb_Das2025Collisionfree_two_presence_pebbles_0 :
    Claims.collision_free_exploration.obligation_lb_Das2025Collisionfree_two_presence_pebbles_0
      model_two_presence_pebbles model_two_presence_pebbles_assumptions := by
  rintro ⟨alg, C, ⟨w₀, hw₀⟩, hc, -, -, hsol⟩
  exact one_colour_fails alg.1 alg.2 (hc w₀ hw₀)
    fun j wk => hsol ⟨inst j wk, inst_wf j wk⟩ ⟨trivial, trivial⟩

/-- **Non-vacuity of the lower bound**: an algorithm with at most one colour (in fact none)
covers an admitted instance and solves it, so the question does not hold for want of a solvable
instance. -/
theorem obligation_lb_Das2025Collisionfree_two_presence_pebbles_0_met :
    ∃ (alg : model_two_presence_pebbles.Algo) (w : model_two_presence_pebbles.World),
      model_two_presence_pebbles.colours alg ≤ 1 ∧
      MobilityMatters.Formalization.Covers model_two_presence_pebbles Bound.finite 0 alg w ∧
      model_two_presence_pebbles.Solves alg w :=
  ⟨⟨degRule, fun _ _ => Nat.zero_le _, fun h => by cases h⟩, ⟨easyInst, easyInst_wf⟩,
    Nat.zero_le _, ⟨trivial, trivial⟩, degRule_solves⟩

/-- **Row `obligation_Das2025Collisionfree_two_presence_pebbles_0`** ([Das2025Collisionfree]
Theorem 2.2): the subtask's theorem, which states the row. -/
theorem obligation_Das2025Collisionfree_two_presence_pebbles_0 :
    Claims.collision_free_exploration.obligation_Das2025Collisionfree_two_presence_pebbles_0
      model_two_presence_pebbles model_two_presence_pebbles_assumptions :=
  ThreeColourProtocol.three_colour_explore

/-- **Row `obligation_optimal_colours_two_presence_pebbles`** (the survey's "2 or 3"): three
colours suffice (Theorem 2.2) and one does not (Theorem 2.1). -/
theorem obligation_optimal_colours_two_presence_pebbles :
    Claims.collision_free_exploration.obligation_optimal_colours_two_presence_pebbles
      model_two_presence_pebbles model_two_presence_pebbles_assumptions :=
  ⟨ThreeColourProtocol.three_colour_explore,
    obligation_lb_Das2025Collisionfree_two_presence_pebbles_0⟩

end MobilityMatters.Survey.CollisionFreeExploration.RowsTwoPresencePebbles
