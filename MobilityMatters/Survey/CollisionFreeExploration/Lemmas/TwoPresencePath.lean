module

public import MobilityMatters.Assemble.CollisionFree
public import MobilityMatters.Survey.CollisionFreeExploration.Models.TwoPresence
public import MobilityMatters.Survey.CollisionFreeExploration.Models.TwoPresencePebblesBipartite

@[expose] public section

/-!
# The path of three nodes and the two-presence obstruction

Lemma file of the family `collision-free-exploration` (hub task 410, coordinator ruling of
20 Nov 2026; deduplicated by hub task 673). It is the only home of the path of three nodes of
the two-presence obstruction and of its glue to the bipartite axes; `Proofs.lean` (the
family's row-proof file), `Bipartite.lean` and the row file `Rows/TwoPresencePebblesBipartite.lean`
use it, so no row file imports another row's proof file.

| source | Lean name | status |
|---|---|---|
| (graph) the path of three nodes `0 - 1 - 2` | `p3`, `p3_portsOk`, `p3_connected`, `p3_bipartite` | PROVED |
| (instance) agents on the two ends, woken together | `p3Inst`, `tpInst` | definitions |
| (generic) without help an admissible algorithm places no pebble | `pebbles_zero` | PROVED |
| [Das2025Collisionfree] §1.2, p. 2-3: two agents sensing presence, without pebbles, cannot explore the path of three nodes from its ends | `tp_not_solves` (over `axes_two_presence`) | PROVED |
| (glue) the run of `two-presence-pebbles-bipartite` is the run of `two-presence` (the run reads only `nodeIds`, `vision`, `knowledge`) | `run_bip_eq`, `solves_bip_iff` | PROVED |
| (glue) `tpInst` is a well-formed bipartite instance | `tpInst_wf_bip` | PROVED |

Helpers (`viewCore_presence`, `TPInv`, `tp_step`) are private.
No deviation of an audit is used: `tp_not_solves` is a statement about one instance of the
engine's run.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoPresencePath

open MobilityMatters.Formalization hiding Covers
open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models

/-- Without help, the oracle of an admissible algorithm places no pebble. -/
theorem pebbles_zero {axes : CFAxes} (hhelp : axes.help = .none) {alg : CFAlgo}
    (h : Admissible axes alg) (w : CFInstance) : pebbles alg w = fun _ => 0 := by
  funext v
  have h1 := h.1 { w with wake := fun _ => 0, bound := w.g.n } v
  rw [h.2 hhelp] at h1
  exact Nat.le_zero.mp h1

/-! ## The path of three nodes -/

/-- The **path of three nodes** `0 - 1 - 2`: the middle node has the port `0` toward `0` and
the port `1` toward `2`. -/
abbrev p3 : CFGraph where
  n := 3
  deg v := if v.val = 1 then 2 else 1
  nbr v p := if v.val = 1 then (if p = 0 then 0 else 2) else 1
  back v _ := if v.val = 1 then 0 else (if v.val = 0 then 0 else 1)

/-- The path `p3` has consistent ports: its degrees are positive, its neighbour and back-port maps stay in range, and following a port and then its back-port returns to the start node. -/
theorem p3_portsOk : p3.PortsOk := by
  refine ⟨by decide, by decide, ?_⟩
  intro v p q hp hq h
  change Fin 3 at v
  fin_cases v <;> simp [p3] at hp hq h ⊢ <;>
    first | omega | (split_ifs at h <;> omega)

/-- The path `p3` is connected: every node is reachable from every other by an explicit port sequence. -/
theorem p3_connected : p3.Connected := by
  intro u v
  change Fin 3 at u v
  fin_cases u <;> fin_cases v
  exacts [⟨[], by decide⟩, ⟨[0], by decide⟩, ⟨[0, 1], by decide⟩, ⟨[0], by decide⟩,
    ⟨[], by decide⟩, ⟨[1], by decide⟩, ⟨[0, 0], by decide⟩, ⟨[0], by decide⟩, ⟨[], by decide⟩]

/-- The path of three nodes is bipartite (the middle node on one side). -/
theorem p3_bipartite : TopologyOk .bipartite p3 :=
  ⟨fun v => decide (v.val = 1), by decide⟩

/-- Two agents on the path of three nodes, from the start nodes `s`, woken in the rounds
`wk`, told the bound `3`. -/
abbrev p3Inst (s : Fin 2 → Fin 3) (wk : Fin 2 → ℕ) : CFInstance where
  g := p3
  k := 2
  start := s
  wake := wk
  bound := 3

/-! ## `two-presence`: two agents sensing presence cannot explore -/

section TwoPresence

/-- The view under the vision `presence`, on anonymous nodes. -/
private theorem viewCore_presence (g : CFGraph) (peb : Fin g.n → ℕ) (v : Fin g.n)
    (occ : Fin g.n → Bool) (e : Option ℕ) :
    viewCore .anonymous .presence g peb v occ e =
      { deg := g.deg v, label := 0, nbrLabels := [], pebble := peb v,
        presence := decide (∃ p : Fin (g.deg v), occ (g.nbr v p) = true),
        ball := fun _ => none, same := fun _ _ => false, link := fun _ _ _ => false,
        entry := e } := rfl

/-- The instance: the agents on the two ends, woken together. -/
abbrev tpInst : CFInstance := p3Inst ![0, 2] ![0, 0]

variable (alg : CFAlgo) (hadm : Admissible axes_two_presence alg)

/-- The **invariant**: while the agents are on the two ends, they have the same history and
the same entry port, and have both stopped or neither has. -/
def TPInv (t : ℕ) : Prop :=
  pos axes_two_presence alg tpInst t 0 = (0 : Fin 3) ∧
    pos axes_two_presence alg tpInst t 1 = (2 : Fin 3) ∧
    (run axes_two_presence alg tpInst t 0).hist = (run axes_two_presence alg tpInst t 1).hist ∧
    (run axes_two_presence alg tpInst t 0).stopped =
      (run axes_two_presence alg tpInst t 1).stopped ∧
    (run axes_two_presence alg tpInst t 0).entry = (run axes_two_presence alg tpInst t 1).entry

include hadm in
/-- **One round**: the invariant goes on, or both agents step on the middle node. -/
private theorem tp_step (t : ℕ) (hinv : TPInv alg t) :
    TPInv alg (t + 1) ∨ (pos axes_two_presence alg tpInst (t + 1) 0 = (1 : Fin 3) ∧
      pos axes_two_presence alg tpInst (t + 1) 1 = (1 : Fin 3)) := by
  obtain ⟨h0, h1, hh, hs, he⟩ := hinv
  cases hst : (run axes_two_presence alg tpInst t 0).stopped with
  | true =>
    have hst1 : (run axes_two_presence alg tpInst t 1).stopped = true := hs ▸ hst
    left
    unfold TPInv pos
    rw [run_succ_of_stopped _ _ _ _ 0 hst, run_succ_of_stopped _ _ _ _ 1 hst1]
    exact ⟨h0, h1, hh, hs, he⟩
  | false =>
    have hst1 : (run axes_two_presence alg tpInst t 1).stopped = false := hs ▸ hst
    have hpeb := pebbles_zero (axes := axes_two_presence) rfl hadm tpInst
    -- the two agents see the same view
    have hocc0 : occOf (pos axes_two_presence alg tpInst t) 0 (1 : Fin 3) = false := by
      unfold occOf
      apply decide_eq_false
      rintro ⟨j, hj, hj1⟩
      change Fin 2 at j
      fin_cases j
      · exact hj rfl
      · rw [show pos axes_two_presence alg tpInst t ⟨1, by omega⟩ = (2 : Fin 3) from h1] at hj1
        exact absurd hj1 (by decide)
    have hocc1 : occOf (pos axes_two_presence alg tpInst t) 1 (1 : Fin 3) = false := by
      unfold occOf
      apply decide_eq_false
      rintro ⟨j, hj, hj1⟩
      change Fin 2 at j
      fin_cases j
      · rw [show pos axes_two_presence alg tpInst t ⟨0, by omega⟩ = (0 : Fin 3) from h0] at hj1
        exact absurd hj1 (by decide)
      · exact hj rfl
    have hview : viewAt axes_two_presence alg tpInst (pos axes_two_presence alg tpInst t) 0
          (run axes_two_presence alg tpInst t 0).entry =
        viewAt axes_two_presence alg tpInst (pos axes_two_presence alg tpInst t) 1
          (run axes_two_presence alg tpInst t 1).entry := by
      unfold viewAt
      rw [show axes_two_presence.nodeIds = .anonymous from rfl,
        show axes_two_presence.vision = .presence from rfl, viewCore_presence,
        viewCore_presence, hpeb, h0, h1, he]
      have e0 : (∃ p : Fin (tpInst.g.deg (0 : Fin 3)),
          occOf (pos axes_two_presence alg tpInst t) 0 (tpInst.g.nbr (0 : Fin 3) p) = true) ↔
          False := by
        constructor
        · rintro ⟨p, hp⟩
          have : tpInst.g.nbr (0 : Fin 3) p = (1 : Fin 3) := rfl
          rw [this, hocc0] at hp
          exact Bool.false_ne_true hp
        · intro h; exact h.elim
      have e1 : (∃ p : Fin (tpInst.g.deg (2 : Fin 3)),
          occOf (pos axes_two_presence alg tpInst t) 1 (tpInst.g.nbr (2 : Fin 3) p) = true) ↔
          False := by
        constructor
        · rintro ⟨p, hp⟩
          have : tpInst.g.nbr (2 : Fin 3) p = (1 : Fin 3) := rfl
          rw [this, hocc1] at hp
          exact Bool.false_ne_true hp
        · intro h; exact h.elim
      simp only [e0, e1]
      rfl
    have hknow : know axes_two_presence tpInst 0 = know axes_two_presence tpInst 1 := rfl
    unfold TPInv pos
    rw [run_succ_of_awake _ _ _ _ 0 (by show 0 ≤ t; omega) hst,
      run_succ_of_awake _ _ _ _ 1 (by show 0 ≤ t; omega) hst1, hview, hknow, hh, he]
    unfold pos at h0 h1
    rw [h0, h1]
    generalize alg.act (know axes_two_presence tpInst 1)
      ((run axes_two_presence alg tpInst t 1).hist ++
        [viewAt axes_two_presence alg tpInst (pos axes_two_presence alg tpInst t) 1
          (run axes_two_presence alg tpInst t 1).entry]) = a
    cases a with
    | stay => left; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | stop => left; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | move p =>
      by_cases hp : p < 1
      · right
        refine ⟨?_, ?_⟩ <;>
        · show (if p < tpInst.g.deg _ then _ else _) = _
          split_ifs with hd
          · rfl
          · exact absurd hp hd
      · left
        have hd0 : ¬ p < tpInst.g.deg (0 : Fin 3) := hp
        have hd2 : ¬ p < tpInst.g.deg (2 : Fin 3) := hp
        refine ⟨?_, ?_, rfl, rfl, ?_⟩
        · show (if p < tpInst.g.deg _ then _ else _) = _
          rw [ite_eq_right hd0]
        · show (if p < tpInst.g.deg _ then _ else _) = _
          rw [ite_eq_right hd2]
        · show (if p < tpInst.g.deg (0 : Fin 3) then _ else _) =
            (if p < tpInst.g.deg (2 : Fin 3) then _ else _)
          rw [ite_eq_right hd0, ite_eq_right hd2]

include hadm in
/-- **No algorithm explores the path of three nodes** from its two ends, woken together. -/
theorem tp_not_solves : ¬ Solves axes_two_presence alg tpInst := by
  rintro ⟨hnc, hcov, -⟩
  have hinv : ∀ t, TPInv alg t := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | succ t ih =>
      rcases tp_step alg hadm t ih with h | ⟨h0, h1⟩
      · exact h
      · exact absurd (h0.trans h1.symm) (hnc (t + 1) 0 1 (by decide))
  obtain ⟨t, i, hi⟩ := (hcov : ∀ v : Fin 3, ∃ t i, pos axes_two_presence alg tpInst t i = v) 1
  obtain ⟨h0, h1, -, -, -⟩ := hinv t
  change Fin 2 at i
  fin_cases i
  · exact absurd (h0.symm.trans hi) (by decide)
  · exact absurd (h1.symm.trans hi) (by decide)

end TwoPresence

/-! ## Glue to the bipartite axes -/

/-- The run reads only `nodeIds`, `vision` and `knowledge` of the axes. -/
theorem run_bip_eq (alg : CFAlgo) (w : CFInstance) :
    run axes_two_presence_pebbles_bipartite alg w = run axes_two_presence alg w := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    show step _ alg w t (run _ alg w t) = step _ alg w t (run _ alg w t)
    rw [ih]; rfl

/-- For every algorithm and instance, solving exploration under the axes `axes_two_presence_pebbles_bipartite` is equivalent to solving it under `axes_two_presence`, because the two runs coincide (`run_bip_eq`). -/
theorem solves_bip_iff (alg : CFAlgo) (w : CFInstance) :
    Solves axes_two_presence_pebbles_bipartite alg w ↔ Solves axes_two_presence alg w := by
  unfold Solves NoCollision Covers AllStop pos
  rw [run_bip_eq]; rfl

/-- The path of three nodes with the agents on its ends is a well-formed bipartite instance. -/
theorem tpInst_wf_bip : WellFormed axes_two_presence_pebbles_bipartite tpInst := by
  -- The field `(fun hh => by cases hh)` is the clause
  -- `axes.start = .simultaneous → ∀ i, w.wake i = 0` of `WellFormed`: the variant has
  -- `start := .delay` (adversarial wake-up), so its hypothesis `.delay = .simultaneous` is
  -- impossible. It would hold for `tpInst` anyway, whose wake rounds are `![0, 0]`.
  refine ⟨p3_portsOk, p3_connected, ?_, ⟨rfl, le_refl _⟩, fun _ => le_refl _,
    (fun hh => by cases hh), p3_bipartite⟩
  intro a b hab
  change Fin 2 at a b
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

end MobilityMatters.Survey.CollisionFreeExploration.TwoPresencePath
