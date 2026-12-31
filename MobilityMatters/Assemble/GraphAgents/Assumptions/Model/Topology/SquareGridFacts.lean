module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.SquareGridOriented

@[expose] public section

/-!
# Square-grid topology witnesses

| Source | Lean name | Status |
| --- | --- | --- |
| Banerjee2025OrientedGridsFT, pp. 2 and 7, straight-line movement | `gridPG_straightThrough`, `of_gridPG` | PROVED for the canonical port graph |
| Square and rectangular grid sanity checks | `one_by_one`, `corner_start`, `not_linear` | PROVED |

The canonical numbering lists the two directions of one coordinate first, then
the two of the other. At a side node the ambiguous middle entry port is resolved
by its reverse port.
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.SquareGridFacts

open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Graphs.GridPortGraph

def portFor {side : ℕ} (v : Fin side × Fin side) (d : Dir) (hd : inB v d) : Fin 4 :=
  ⟨(dirs v).idxOf d,
    ((List.idxOf_lt_length_iff.mpr ((mem_dirs v d).mpr hd)).trans_le
      ((gridPG side).degree_le v))⟩

private theorem portFor_val {side : ℕ} (v : Fin side × Fin side) (d : Dir) (hd : inB v d) :
    (portFor v d hd).val = (dirs v).idxOf d := rfl

private theorem portFor_valid {side : ℕ} (v : Fin side × Fin side) (d : Dir) (hd : inB v d) :
    (portFor v d hd).val < (gridPG side).degree v :=
  List.idxOf_lt_length_iff.mpr ((mem_dirs v d).mpr hd)

private theorem nbr_portFor {side : ℕ} (v : Fin side × Fin side) (d : Dir) (hd : inB v d) :
    (gridPG side).nbr v (portFor v d hd) = stepDir v d := by
  rw [gridPG_nbr]
  have hi : (dirs v).idxOf d < (dirs v).length :=
    List.idxOf_lt_length_iff.mpr ((mem_dirs v d).mpr hd)
  change stepDir v ((dirs v).getD ((dirs v).idxOf d) up) = stepDir v d
  rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf hi]

private theorem rev_portFor {side : ℕ} (v : Fin side × Fin side) (d : Dir) (hd : inB v d) :
    (gridPG side).rev v (portFor v d hd) =
      portFor (stepDir v d) (opp d) (inB_opp v d hd) := by
  by_contra hne
  have hp := (gridPG side).rev_valid v _ (portFor_valid v d hd)
  have hback := (gridPG side).rev_spec v _ (portFor_valid v d hd)
  rw [nbr_portFor v d hd] at hp hback
  exact (gridPG side).nbr_inj _ _ _ hp (portFor_valid _ _ _) hne
    (hback.trans ((nbr_portFor _ _ _).trans (stepDir_opp v d hd)).symm)

def straightPort (degree : ℕ) (entry reverseEntry : Fin 4) : Fin 4 :=
  if degree = 4 then ![1, 0, 3, 2] entry
  else if entry = 1 then (if reverseEntry = 0 then 0 else 2)
  else 1

private theorem straightPort_portFor {side : ℕ} (v : Fin side × Fin side) (d : Dir)
    (hd : inB v d) (ho : inB v (opp d)) :
    straightPort (gridPG side |>.degree v) (portFor v d hd)
      ((gridPG side).rev v (portFor v d hd)) = portFor v (opp d) ho := by
  have hrow := v.1.isLt
  have hcol := v.2.isLt
  rw [rev_portFor, gridPG_degree]
  rcases hd with ⟨rfl, hu⟩ | ⟨rfl, hd⟩ | ⟨rfl, hl⟩ | ⟨rfl, hr⟩
  · have hd : v.1.val + 1 < side := by simpa [inB, opp, up, down, leftD, rightD] using ho
    by_cases hl : 0 < v.2.val <;> by_cases hr : v.2.val + 1 < side
    all_goals simp [straightPort, portFor, dirs, opp, hu, hd, hl, hr, up, down, leftD, rightD]
  · have hu : 0 < v.1.val := by simpa [inB, opp, up, down, leftD, rightD] using ho
    have hrev : portFor (stepDir v down) (opp down)
        (inB_opp v down (by exact Or.inr (Or.inl ⟨rfl, hd⟩))) = 0 := by
      apply Fin.ext
      rw [portFor_val, stepDir_down v hd]
      have hpos : 0 < v.1.val + 1 := by omega
      simp [dirs, hpos, opp, up, down, leftD, rightD]
    rw [hrev]
    by_cases hl : 0 < v.2.val <;> by_cases hr : v.2.val + 1 < side
    all_goals simp [straightPort, portFor, dirs, opp, hu, hd, hl, hr, up, down, leftD, rightD]
  · have hr : v.2.val + 1 < side := by simpa [inB, opp, up, down, leftD, rightD] using ho
    have hright : v.2.val - 1 + 1 < side := by omega
    have hrev : portFor (stepDir v leftD) (opp leftD)
        (inB_opp v leftD (by exact Or.inr (Or.inr (Or.inl ⟨rfl, hl⟩)))) ≠ 0 := by
      intro heq
      have heq := congrArg Fin.val heq
      rw [portFor_val, stepDir_left v hl] at heq
      by_cases hu : 0 < v.1.val <;> by_cases hd : v.1.val + 1 < side <;>
        by_cases hleft : 0 < v.2.val - 1
      all_goals
        solve | omega | simp [dirs, opp, hu, hd, hleft, hright, up, down, leftD, rightD] at heq
    generalize portFor (stepDir v leftD) (opp leftD)
      (inB_opp v leftD (by exact Or.inr (Or.inr (Or.inl ⟨rfl, hl⟩)))) = reverseEntry at hrev ⊢
    by_cases hu : 0 < v.1.val <;> by_cases hd : v.1.val + 1 < side
    all_goals simp [straightPort, hrev, portFor, dirs, opp, hu, hd, hl, hr, up, down, leftD, rightD]
  · have hl : 0 < v.2.val := by simpa [inB, opp, up, down, leftD, rightD] using ho
    by_cases hu : 0 < v.1.val <;> by_cases hd : v.1.val + 1 < side
    all_goals solve | simp [straightPort, portFor, dirs, opp, hu, hd, hl, hr, up, down, leftD, rightD] | omega

/-- The existing grid numbering admits a straight-through rule for every side length. -/
theorem gridPG_straightThrough (side : ℕ) :
    SquareGridOriented.StraightThrough (gridPG side) (Equiv.refl _) := by
  refine ⟨straightPort, ?_⟩
  intro v q d hq hd hnbr ho
  change (gridPG side).nbr v q = stepDir v d at hnbr
  have hport : q = portFor v d hd := by
    by_contra hne
    exact (gridPG side).nbr_inj v _ _ hq (portFor_valid v d hd) hne
      (hnbr.trans (nbr_portFor v d hd).symm)
  subst q
  change (straightPort ((gridPG side).degree v) (portFor v d hd)
        ((gridPG side).rev v (portFor v d hd))).val < (gridPG side).degree v ∧
    (gridPG side).nbr v (straightPort ((gridPG side).degree v) (portFor v d hd)
      ((gridPG side).rev v (portFor v d hd))) = stepDir v (opp d)
  rw [straightPort_portFor v d hd ho]
  exact ⟨portFor_valid _ _ _, nbr_portFor _ _ _⟩

/-- The canonical witness remains oriented when its nodes are transported. -/
theorem of_gridPG {w : GraphAgentInstance} {side : ℕ} (hs : 0 < side)
    (coords : w.H ≃g gridGraph side side) (ports : w.D = 4)
    (hdegree : ∀ v, w.G.degree v = (gridPG side).degree (coords v))
    (hnbr : ∀ v (q : Fin w.D), coords (w.G.nbr v q) =
      (gridPG side).nbr (coords v) (Fin.cast ports q))
    (hrev : ∀ v (q : Fin w.D), Fin.cast ports (w.G.rev v q) =
      (gridPG side).rev (coords v) (Fin.cast ports q)) :
    SquareGridOriented.meaning.ok w := by
  have : NeZero side := ⟨Nat.ne_of_gt hs⟩
  refine ⟨coords.connected_iff.mpr gridGraph_connected, side, coords, ?_⟩
  obtain ⟨straight, hstraight⟩ := gridPG_straightThrough side
  refine ⟨fun degree q reverseEntry => Fin.cast ports.symm
    (straight degree (Fin.cast ports q) (Fin.cast ports reverseEntry)), ?_⟩
  intro v q d hq hd hqdir ho
  have h := hstraight (coords v) (Fin.cast ports q) d
    (by simpa [hdegree v] using hq) hd ((hnbr v q).symm.trans hqdir) ho
  simpa [hdegree v, hnbr, hrev] using h

/-- The square topology includes the single-node grid. -/
theorem one_by_one {w : GraphAgentInstance} (coords : w.H ≃g gridGraph 1 1) :
    SquareGrid.meaning.ok w :=
  ⟨coords.connected_iff.mpr gridGraph_connected, 1, ⟨coords⟩⟩

private theorem square_two_neighbors {side : ℕ} (hs : 2 ≤ side) (x : Fin side × Fin side) :
    ∃ y z, (gridGraph side side).Adj x y ∧ (gridGraph side side).Adj x z ∧ y ≠ z := by
  let vertical := if 0 < x.1.val then up else down
  let horizontal := if 0 < x.2.val then leftD else rightD
  have hv : inB x vertical := by
    by_cases h : 0 < x.1.val
    · simp [vertical, h, inB, up, down, leftD, rightD]
    · have hd : x.1.val + 1 < side := by omega
      simp [vertical, h, hd, inB, up, down, leftD, rightD]
  have hh : inB x horizontal := by
    by_cases h : 0 < x.2.val
    · simp [horizontal, h, inB, up, down, leftD, rightD]
    · have hr : x.2.val + 1 < side := by omega
      simp [horizontal, h, hr, inB, up, down, leftD, rightD]
  refine ⟨stepDir x vertical, stepDir x horizontal, stepDir_adj x _ hv, stepDir_adj x _ hh, ?_⟩
  intro heq
  have h := stepDir_inj x _ _ hv hh heq
  unfold vertical horizontal at h
  split_ifs at h <;> simp [up, down, leftD, rightD] at h



/-- At a corner of a nontrivial square, the least port starts along a side. -/
theorem corner_start {w : GraphAgentInstance} {side : ℕ}
    (coords : w.H ≃g gridGraph side side) (hs : 2 ≤ side) (v : Fin w.n)
    (hrow : (coords v).1.val = 0 ∨ (coords v).1.val + 1 = side)
    (hcol : (coords v).2.val = 0 ∨ (coords v).2.val + 1 = side) :
    ∃ p : Fin w.D, p.val = 0 ∧ p.val < w.G.degree v ∧
      ((coords (w.G.nbr v p)).1 = (coords v).1 ∨ (coords (w.G.nbr v p)).2 = (coords v).2) := by
  obtain ⟨y, _, hy, _, _⟩ := square_two_neighbors hs (coords v)
  obtain ⟨p, hp, _⟩ := (w.compat v (coords.toEquiv.symm y)).mp
    (coords.map_adj_iff.mp (by
      rw [show coords (coords.toEquiv.symm y) = y from coords.toEquiv.apply_symm_apply y]
      exact hy))
  have hdegree : 0 < w.G.degree v := Nat.zero_lt_of_lt hp
  let first : Fin w.D := ⟨0, hdegree.trans_le (w.G.degree_le v)⟩
  have hside := SquareGridOriented.corner_port_along_side coords v first hdegree hrow hcol
  exact ⟨first, rfl, hdegree, hside.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩

/-- A rectangular grid of width one and length at least two is never square. -/
theorem not_linear {w : GraphAgentInstance} {length : ℕ} (hn : 2 ≤ length)
    (line : w.H ≃g gridGraph 1 length) : ¬ SquareGrid.meaning.ok w := by
  rintro ⟨_, side, ⟨square⟩⟩
  let e : gridGraph 1 length ≃g gridGraph side side := line.symm.trans square
  let first : Fin 1 × Fin length := (0, ⟨0, by omega⟩)
  let next : Fin 1 × Fin length := (0, ⟨1, by omega⟩)
  have hadj : (gridGraph 1 length).Adj first next := Or.inl ⟨rfl, Or.inl rfl⟩
  have hs : 2 ≤ side := by
    have h := e.map_adj_iff.mpr hadj
    have h₁ := (e first).1.isLt
    have h₂ := (e first).2.isLt
    have h₃ := (e next).1.isLt
    have h₄ := (e next).2.isLt
    rw [gridGraph_adj_iff] at h
    omega
  have unique_next (x : Fin 1 × Fin length) (h : (gridGraph 1 length).Adj first x) :
      x = next := by
    have hx : x.1.val = 0 := by have := x.1.isLt; omega
    rw [gridGraph_adj_iff] at h
    change ((0 : ℕ) = x.1.val ∧ (0 + 1 = x.2.val ∨ x.2.val + 1 = 0)) ∨
      (0 = x.2.val ∧ (0 + 1 = x.1.val ∨ x.1.val + 1 = 0)) at h
    exact Prod.ext (Fin.ext hx) (Fin.ext (by change x.2.val = 1; omega))
  obtain ⟨y, z, hy, hz, hne⟩ := square_two_neighbors hs (e first)
  have inv_adj {v : Fin side × Fin side} (hv : (gridGraph side side).Adj (e first) v) :
      (gridGraph 1 length).Adj first (e.symm v) := by
    have h := e.symm.map_adj_iff.mpr hv
    rw [show e.symm (e first) = first from e.toEquiv.symm_apply_apply first] at h
    exact h
  have hy' := unique_next _ (inv_adj hy)
  have hz' := unique_next _ (inv_adj hz)
  exact hne (e.symm.injective (hy'.trans hz'.symm))

#print axioms gridPG_straightThrough
#print axioms of_gridPG
#print axioms not_linear

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Topology.SquareGridFacts
