module

public import MobilityMatters.Survey.BroadcastAgents.Confine
public import MobilityMatters.Survey.BroadcastAgents.Models.DynamicGrid
public import MobilityMatters.Survey.BroadcastAgents.Models.Assumptions.DynamicGrid

@[expose] public section

/-!
# Row 19: fewer than `(√n − 1)² + 1` agents fail on the square grid
([Das2026Broadcast], Lemmas 5.4–5.5)

The graph is the `(d + 1) × (d + 1)` grid (`gridG`), `n = (d + 1)²`, with rows and columns
`0, …, d`.  The team has at most `d² = (√n − 1)²` agents.  The source agent starts on the row `0`
and the ignorant agents on the rows `1, …, d`, at most `d` of them on each row and at most
`d - 1` on the row `1` (`gridStart`).

**The adversary** (`gridAdv`) opens every row (a path) and one **rung** between every two
consecutive rows (`comb`), so the snapshot is a connected spanning subgraph of the grid
(`comb_connected`):

* the rung between the rows `0` and `1` joins two holes (`holeCol`), so nobody crosses it: the
  source agent stays on the row `0` and no ignorant agent reaches it (Theorem 5.1 for the two
  bottom rows of the source);
* the rung between the rows `j` and `j + 1`, `j ≥ 1`, hangs below the node of the row `j + 1`
  with the **fewest** agents (`minCol`).

**The invariant** (`GInv`, the counting of Lemmas 5.4–5.5 in one inequality): the rows
`0, …, j` hold at most `j·d` agents, for `1 ≤ j ≤ d` (`T s j ≤ j * d`).  In a round only the `μ`
agents of the node below the rung can enter the rows `0, …, j` (`T_next_le`).  If `μ ≥ 1`, every
node of the row `j + 1` holds at least `μ` agents, so the row `j + 1` holds at least `(d + 1)μ`,
and the rows `0, …, j` held at most `(j + 1)d − (d + 1)μ`; after the round they hold at most
`(j + 1)d − dμ ≤ j·d`.  With `j = 1`: the row `1` holds at most `d − 1` agents, so two of its
`d + 1` nodes are holes and one of them is not below the source agent: the rung of the source's
rows exists (`exists_holeCol`).  With `j = d` the bound is the team, `k ≤ d²`.

This is the source's argument with its bookkeeping made exact: the source puts `L - 1` ignorant
agents on each row of `G1` and controls the agents entering the two bottom rows `G2` row by row
(Lemma 5.4, an induction on the rows); here one inequality per row does it.  The source's bound
`k < (L − 1)(W − 1)` ignorant agents is `k ≤ d²` agents with the source agent.

Non-vacuity: `holeProgram` solves the grid with `n - 3` agents (`hole_solves`, a grid is
bipartite), at every size of the shape (`lb_grid_worst_nonvacuous`).
-/

namespace MobilityMatters.Survey.BroadcastAgents.GridLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BroadcastAgents
open MobilityMatters.Survey.BroadcastAgents.Models
open MobilityMatters.Survey.BroadcastAgents.HoleProgram
open MobilityMatters.Survey.BroadcastAgents.Confine

variable {d : ℕ}

/-! ## The grid -/

/-- The row of a node of the `(d + 1) × (d + 1)` grid. -/
def row (u : Fin ((d + 1) * (d + 1))) : ℕ := u.val / (d + 1)

/-- The column of a node. -/
def col (u : Fin ((d + 1) * (d + 1))) : ℕ := u.val % (d + 1)

theorem row_le (u : Fin ((d + 1) * (d + 1))) : row u ≤ d := by
  have h := u.isLt
  have : u.val / (d + 1) < d + 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 h
  unfold row; omega

theorem col_le (u : Fin ((d + 1) * (d + 1))) : col u ≤ d := by
  have : u.val % (d + 1) < d + 1 := Nat.mod_lt _ (by omega)
  unfold col; omega

theorem eq_of_row_col {u v : Fin ((d + 1) * (d + 1))} (h1 : row u = row v) (h2 : col u = col v) :
    u = v := by
  apply Fin.ext
  have hu := Nat.div_add_mod u.val (d + 1)
  have hv := Nat.div_add_mod v.val (d + 1)
  unfold row at h1; unfold col at h2
  rw [h1, h2] at hu
  omega

/-- The node on the row `i` and the column `j`. -/
def node (d i j : ℕ) (hi : i ≤ d) (hj : j ≤ d) : Fin ((d + 1) * (d + 1)) :=
  ⟨j + (d + 1) * i, by
    have : (d + 1) * i ≤ (d + 1) * d := Nat.mul_le_mul_left _ hi
    have : (d + 1) * (d + 1) = (d + 1) * d + (d + 1) := by ring
    omega⟩

@[simp] theorem row_node (i j : ℕ) (hi : i ≤ d) (hj : j ≤ d) : row (node d i j hi hj) = i := by
  unfold row node
  simp only
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

@[simp] theorem col_node (i j : ℕ) (hi : i ≤ d) (hj : j ≤ d) : col (node d i j hi hj) = j := by
  unfold col node
  simp only
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem node_row_col (u : Fin ((d + 1) * (d + 1))) :
    node d (row u) (col u) (row_le u) (col_le u) = u :=
  eq_of_row_col (by simp) (by simp)

/-- **The `(d + 1) × (d + 1)` grid.** -/
def gridG (d : ℕ) : SimpleGraph (Fin ((d + 1) * (d + 1))) where
  Adj u v := (row u = row v ∧ (col u + 1 = col v ∨ col v + 1 = col u)) ∨
    (col u = col v ∧ (row u + 1 = row v ∨ row v + 1 = row u))
  symm := ⟨fun _ _ h => h.imp (fun h => ⟨h.1.symm, h.2.symm⟩) (fun h => ⟨h.1.symm, h.2.symm⟩)⟩
  loopless := ⟨fun _ h => by rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> omega⟩

theorem gridG_isGrid : IsGrid (gridG d) := by
  refine ⟨d + 1, d + 1, by omega, by omega, finProdFinEquiv.symm, fun u v => ?_⟩
  have h1 : ∀ w : Fin ((d + 1) * (d + 1)), ((finProdFinEquiv.symm w).1 : ℕ) = row w :=
    fun w => by simp [row]
  have h2 : ∀ w : Fin ((d + 1) * (d + 1)), ((finProdFinEquiv.symm w).2 : ℕ) = col w :=
    fun w => by simp [col]
  simp only [Fin.ext_iff, h1, h2]
  rfl

/-! ## The comb: every row and one rung between two consecutive rows -/

/-- **The snapshot**: the edges of the grid inside a row, and the vertical edge between the rows
`i` and `i + 1` on the column `cs i`. -/
def comb (d : ℕ) (cs : ℕ → ℕ) : SimpleGraph (Fin ((d + 1) * (d + 1))) where
  Adj u v := (gridG d).Adj u v ∧
    (row u = row v ∨ (col u = col v ∧ col u = cs (min (row u) (row v))))
  symm := ⟨fun u v h => ⟨h.1.symm, h.2.imp Eq.symm (fun h' => ⟨h'.1.symm, by
    rw [← h'.1, h'.2, min_comm]⟩)⟩⟩
  loopless := ⟨fun _ h => (gridG d).loopless.irrefl _ h.1⟩

theorem comb_le (cs : ℕ → ℕ) : comb d cs ≤ gridG d := fun _ _ h => h.1

/-- **The comb is connected** when every rung is on a column of the grid. -/
theorem comb_connected (cs : ℕ → ℕ) (hcs : ∀ i, cs i ≤ d) : (comb d cs).Connected := by
  have h0 : (0 : ℕ) ≤ d := Nat.zero_le d
  -- along a row
  have hrow : ∀ i (hi : i ≤ d) j (hj : j ≤ d),
      (comb d cs).Reachable (node d i j hi hj) (node d i 0 hi h0) := by
    intro i hi j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hadj : (comb d cs).Adj (node d i (j + 1) hi hj) (node d i j hi (by omega)) :=
        ⟨Or.inl ⟨by simp, Or.inr (by simp)⟩, Or.inl (by simp)⟩
      exact hadj.reachable.trans (ih (by omega))
  -- down the rungs
  have hall : ∀ i (hi : i ≤ d) j (hj : j ≤ d),
      (comb d cs).Reachable (node d i j hi hj) (node d 0 0 h0 h0) := by
    intro i
    induction i with
    | zero => intro hi j hj; exact hrow 0 hi j hj
    | succ i ih =>
      intro hi j hj
      have hadj : (comb d cs).Adj (node d (i + 1) (cs i) hi (hcs i))
          (node d i (cs i) (by omega) (hcs i)) :=
        ⟨Or.inr ⟨by simp, Or.inr (by simp)⟩, Or.inr ⟨by simp, by simp⟩⟩
      exact (hrow (i + 1) hi j hj).trans ((hrow (i + 1) hi (cs i) (hcs i)).symm.trans
        (hadj.reachable.trans (ih (by omega) (cs i) (hcs i))))
  have : Nonempty (Fin ((d + 1) * (d + 1))) := ⟨node d 0 0 h0 h0⟩
  refine ⟨fun u v => ?_⟩
  have hu := hall (row u) (row_le u) (col u) (col_le u)
  have hv := hall (row v) (row_le v) (col v) (col_le v)
  rw [node_row_col] at hu hv
  exact hu.trans hv.symm

theorem gridG_connected : (gridG d).Connected :=
  (comb_connected (fun _ => 0) (fun _ => Nat.zero_le d)).mono (comb_le _)

/-- **A move along the comb that leaves the rows `≥ j + 1` for the rows `≤ j`** goes up the rung
below the row `j`, from the row `j + 1`. -/
theorem comb_cross {cs : ℕ → ℕ} {u v : Fin ((d + 1) * (d + 1))} (h : (comb d cs).Adj u v)
    {j : ℕ} (hv : row v ≤ j) (hu : j < row u) : row u = j + 1 ∧ col u = cs j := by
  obtain ⟨hg, hc⟩ := h
  rcases hc with hc | ⟨hcol, hcs⟩
  · omega
  · rcases hg with ⟨hr, -⟩ | ⟨-, hr⟩
    · omega
    · have hvu : row v + 1 = row u := by omega
      have hm : min (row u) (row v) = j := by omega
      exact ⟨by omega, by rw [hcs, hm]⟩

/-! ## The adversary -/

/-- The number of agents on the node of the row `r` and the column `c`. -/
def count {k : ℕ} (s : BState ((d + 1) * (d + 1)) k) (r c : ℕ) : ℕ :=
  (Finset.univ.filter fun a => row (s.pos a) = r ∧ col (s.pos a) = c).card

/-- The number of agents on the rows `0, …, j`. -/
def T {k : ℕ} (s : BState ((d + 1) * (d + 1)) k) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun a => row (s.pos a) ≤ j).card

/-- A column with no agent on the rows `0` and `1` (the column `0` when there is none). -/
noncomputable def holeCol {k : ℕ} (s : BState ((d + 1) * (d + 1)) k) : ℕ := by
  classical
  exact if h : ∃ c, c ≤ d ∧ ∀ a, row (s.pos a) ≤ 1 → col (s.pos a) ≠ c then h.choose else 0

/-- A node of the row `r` with the fewest agents. -/
noncomputable def minCol {k : ℕ} (s : BState ((d + 1) * (d + 1)) k) (r : ℕ) : ℕ := by
  classical
  exact if h : ∃ c, c ≤ d ∧ ∀ c', c' ≤ d → count s r c ≤ count s r c' then h.choose else 0

/-- The rungs: two holes between the rows `0` and `1`, the emptiest node of the row `i + 1`
below the row `i ≥ 1`. -/
noncomputable def rungs {k : ℕ} (s : BState ((d + 1) * (d + 1)) k) (i : ℕ) : ℕ :=
  if i = 0 then holeCol s else minCol s (i + 1)

theorem holeCol_le {k : ℕ} (s : BState ((d + 1) * (d + 1)) k) : holeCol s ≤ d := by
  classical
  unfold holeCol
  split_ifs with h
  · exact h.choose_spec.1
  · exact Nat.zero_le d

theorem minCol_spec {k : ℕ} (s : BState ((d + 1) * (d + 1)) k) (r : ℕ) :
    minCol s r ≤ d ∧ ∀ c', c' ≤ d → count s r (minCol s r) ≤ count s r c' := by
  classical
  have h : ∃ c, c ≤ d ∧ ∀ c', c' ≤ d → count s r c ≤ count s r c' := by
    obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image (Finset.range (d + 1)) (count s r)
      ⟨0, by simp⟩
    exact ⟨c, by simp at hc; omega, fun c' hc' => hmin c' (by simp; omega)⟩
  unfold minCol
  rw [dite_eq_left h]
  exact h.choose_spec

theorem rungs_le {k : ℕ} (s : BState ((d + 1) * (d + 1)) k) (i : ℕ) : rungs s i ≤ d := by
  unfold rungs
  split_ifs
  · exact holeCol_le s
  · exact (minCol_spec s _).1

/-- **The adversary of Lemmas 5.4–5.5**: the comb with the rungs of the state. -/
noncomputable def gridAdv (d k : ℕ) : BAdversary ((d + 1) * (d + 1)) k :=
  fun s => comb d (rungs s)

theorem gridAdv_ok (ax : BroadcastAxes) (hdyn : ax.dynamics = .oneInterval) (k : ℕ) :
    AdvOk ax (gridG d) (gridAdv d k) :=
  advOk_of ax hdyn _ (fun _ => comb_le _) (fun s => comb_connected _ (rungs_le s))

/-! ## The invariant -/

/-- **The invariant**: only the source agent is informed, it is on the row `0`, every other
agent is on a row `≥ 1`, and the rows `0, …, j` hold at most `j·d` agents for `1 ≤ j ≤ d`. -/
def GInv {k : ℕ} (src : Fin k) (s : BState ((d + 1) * (d + 1)) k) : Prop :=
  (∀ a, a ≠ src → ¬ s.informed a) ∧ row (s.pos src) = 0 ∧ (∀ a, a ≠ src → row (s.pos a) ≠ 0) ∧
    ∀ j, 1 ≤ j → j ≤ d → T s j ≤ j * d

/-- **The rung of the source's rows exists**: the rows `0` and `1` hold at most `d` agents, so
one of the `d + 1` columns has a hole on both. -/
theorem exists_holeCol {k : ℕ} (s : BState ((d + 1) * (d + 1)) k) (hT : T s 1 ≤ d) :
    ∃ c, c ≤ d ∧ ∀ a, row (s.pos a) ≤ 1 → col (s.pos a) ≠ c := by
  classical
  obtain ⟨I, hI⟩ : ∃ I : Finset ℕ,
      I = (Finset.univ.filter fun a => row (s.pos a) ≤ 1).image fun a => col (s.pos a) :=
    ⟨_, rfl⟩
  have hIc : I.card ≤ d := by
    rw [hI]; exact Finset.card_image_le.trans hT
  have hdiff : 1 ≤ (Finset.range (d + 1) \ I).card := by
    have := Finset.le_card_sdiff I (Finset.range (d + 1))
    simp only [Finset.card_range] at this
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hdiff
  rw [Finset.mem_sdiff, Finset.mem_range] at hc
  refine ⟨c, by omega, fun a ha he => hc.2 ?_⟩
  rw [hI]
  exact Finset.mem_image.mpr ⟨a, by simpa using ha, he⟩

/-- **Only the agents below the rung enter the rows `0, …, j`.** -/
theorem T_next_le (alg : BAlgorithm) (G : SimpleGraph (Fin ((d + 1) * (d + 1))))
    (s : BState ((d + 1) * (d + 1)) alg.agents) (cs : ℕ → ℕ) (j : ℕ) :
    T (s.next alg G (comb d cs)) j ≤ T s j + count s (j + 1) (cs j) := by
  classical
  unfold T count
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ha ⊢
  rcases next_pos_cases alg G (comb d cs) s a with h | h
  · rw [h] at ha; exact Or.inl ha
  · by_cases hj : row (s.pos a) ≤ j
    · exact Or.inl hj
    · exact Or.inr (comb_cross h ha (by omega))

/-- The agents of the row `j + 1` number at least `d + 1` times the fewest on one of its
nodes. -/
theorem row_count_ge {k : ℕ} (s : BState ((d + 1) * (d + 1)) k) (r μ : ℕ)
    (hμ : ∀ c, c ≤ d → μ ≤ count s r c) :
    (d + 1) * μ ≤ (Finset.univ.filter fun a => row (s.pos a) = r).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a => col (s.pos a)) (t := Finset.range (d + 1))
    (fun a _ => by simp only [Finset.coe_range, Set.mem_Iio]; have := col_le (s.pos a); omega)]
  calc (d + 1) * μ = ∑ _c ∈ Finset.range (d + 1), μ := by simp
    _ ≤ _ := Finset.sum_le_sum fun c hc => by
      rw [Finset.filter_filter]
      exact hμ c (by simp at hc; omega)

/-- The rows `0, …, j + 1` are the rows `0, …, j` and the row `j + 1`. -/
theorem T_succ_ge {k : ℕ} (s : BState ((d + 1) * (d + 1)) k) (j : ℕ) :
    T s j + (Finset.univ.filter fun a => row (s.pos a) = j + 1).card ≤ T s (j + 1) := by
  classical
  unfold T
  rw [← Finset.card_union_of_disjoint]
  · apply Finset.card_le_card
    intro a ha
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    omega
  · rw [Finset.disjoint_filter]
    intro a _ h1 h2
    omega

/-- **One round keeps the invariant.** -/
theorem ginv_next (alg : BAlgorithm) (src : Fin alg.agents)
    (s : BState ((d + 1) * (d + 1)) alg.agents) (hs : GInv src s) (hd : 1 ≤ d) :
    GInv src (s.next alg (gridG d) (gridAdv d alg.agents s)) := by
  classical
  obtain ⟨honly, hsrc, hign, hT⟩ := hs
  have hhc : ∃ c, c ≤ d ∧ ∀ a, row (s.pos a) ≤ 1 → col (s.pos a) ≠ c :=
    exists_holeCol s (by simpa using hT 1 le_rfl hd)
  have hhole := (show holeCol s = hhc.choose by unfold holeCol; rw [dite_eq_left hhc]) ▸
    hhc.choose_spec.2
  have hadv : gridAdv d alg.agents s = comb d (rungs s) := rfl
  -- the rows `0` and `≥ 1` are separated: the rung between them joins two holes
  let R : Fin ((d + 1) * (d + 1)) → Bool := fun u => decide (row u = 0)
  have hH : ∀ u v, (comb d (rungs s)).Adj u v → R u ≠ R v → IsHole s.pos u := by
    rintro u v ⟨hg, hc⟩ hR a ha
    have hne : row u ≠ row v := fun h => hR (by simp [R, h])
    have h01 : row u = 0 ∨ row v = 0 := by
      by_contra h
      rw [not_or] at h
      exact hR (by simp [R, h.1, h.2])
    rcases hc with hc | ⟨-, hcs⟩
    · exact hne hc
    · rcases hg with ⟨hr, -⟩ | ⟨-, hr⟩
      · exact hne hr
      · have hm : min (row u) (row v) = 0 := by omega
        rw [hm] at hcs
        have hcs' : col u = holeCol s := by rw [hcs]; simp [rungs]
        exact hhole a (by rw [ha]; omega) (by rw [ha, hcs'])
  have hreg := region_next alg (gridG d) _ s R hH
  rw [hadv]
  have hsrc' : row ((s.next alg (gridG d) (comb d (rungs s))).pos src) = 0 := by
    have := hreg src
    simp only [R, hsrc, decide_true, decide_eq_true_eq] at this
    exact this
  have hign' : ∀ a, a ≠ src → row ((s.next alg (gridG d) (comb d (rungs s))).pos a) ≠ 0 := by
    intro a ha
    have := hreg a
    simp only [R, hign a ha, decide_false, decide_eq_false_iff_not] at this
    exact this
  refine ⟨fun a ha => informed_next_of_sep alg (gridG d) _ s src R honly
    (fun b hb => by simp [R, hsrc', hign' b hb]) a ha, hsrc', hign', fun j hj1 hjd => ?_⟩
  -- the count of the rows `0, …, j`
  have hstep := T_next_le alg (gridG d) s (rungs s) j
  by_cases hμ : count s (j + 1) (rungs s j) = 0
  · rw [hμ] at hstep
    exact hstep.trans (by simpa using hT j hj1 hjd)
  · have hjd' : j < d := by
      by_contra hjd'
      apply hμ
      unfold count
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _ h
      have := row_le (s.pos a)
      omega
    have hrung : rungs s j = minCol s (j + 1) := by simp [rungs]; omega
    have hmin : ∀ c, c ≤ d → count s (j + 1) (rungs s j) ≤ count s (j + 1) c := by
      rw [hrung]; exact (minCol_spec s (j + 1)).2
    have h1 := row_count_ge s (j + 1) _ hmin
    have h2 := T_succ_ge s j
    have h3 := hT (j + 1) (by omega) (by omega)
    set μ := count s (j + 1) (rungs s j)
    have hμ1 : 1 ≤ μ := Nat.one_le_iff_ne_zero.mpr hμ
    have h4 : d ≤ d * μ := Nat.le_mul_of_pos_right d hμ1
    have e1 : (d + 1) * μ = d * μ + μ := by ring
    have e2 : (j + 1) * d = j * d + d := by ring
    omega

/-! ## The start, the instance and the lower bound -/

/-- **The start**: the source agent on the node `(0, 0)`; the ignorant agent `a` (`i = a - 1`) on
the row `d - i / d` and the column `i mod d`, filling the rows from the row `d` up, `d` agents a
row.  With `k ≤ d²` the rows `0, …, j` get at most `j·d` agents. -/
def gridStart (d k : ℕ) (_hk : k ≤ d * d) (hd : 1 ≤ d) (a : Fin k) : Fin ((d + 1) * (d + 1)) :=
  if a.val = 0 then node d 0 0 (Nat.zero_le d) (Nat.zero_le d)
  else node d (d - (a.val - 1) / d) ((a.val - 1) % d) (Nat.sub_le _ _)
    (Nat.mod_lt _ (by omega)).le

theorem gridStart_zero (d k : ℕ) (hk : k ≤ d * d) (hd : 1 ≤ d) (a : Fin k) (ha : a.val = 0) :
    row (gridStart d k hk hd a) = 0 := by
  simp [gridStart, ha]

theorem gridStart_pos (d k : ℕ) (hk : k ≤ d * d) (hd : 1 ≤ d) (a : Fin k) (ha : a.val ≠ 0) :
    row (gridStart d k hk hd a) = d - (a.val - 1) / d ∧
      col (gridStart d k hk hd a) = (a.val - 1) % d ∧ (a.val - 1) / d < d := by
  refine ⟨by simp [gridStart, ha], by simp [gridStart, ha], ?_⟩
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have := a.isLt
  omega

theorem gridStart_injective (d k : ℕ) (hk : k ≤ d * d) (hd : 1 ≤ d) :
    Function.Injective (gridStart d k hk hd) := by
  intro a b h
  have hr := congrArg row h
  have hc := congrArg col h
  apply Fin.ext
  by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
  · omega
  · rw [gridStart_zero d k hk hd _ ha, (gridStart_pos d k hk hd _ hb).1] at hr
    have := (gridStart_pos d k hk hd _ hb).2.2
    omega
  · rw [gridStart_zero d k hk hd _ hb, (gridStart_pos d k hk hd _ ha).1] at hr
    have := (gridStart_pos d k hk hd _ ha).2.2
    omega
  · obtain ⟨ra, ca, la⟩ := gridStart_pos d k hk hd _ ha
    obtain ⟨rb, cb, lb⟩ := gridStart_pos d k hk hd _ hb
    rw [ra, rb] at hr
    rw [ca, cb] at hc
    have hq : (a.val - 1) / d = (b.val - 1) / d := by omega
    have e1 := Nat.div_add_mod (a.val - 1) d
    have e2 := Nat.div_add_mod (b.val - 1) d
    rw [hq, hc] at e1
    omega

/-- **The start's count**: the rows `0, …, j` hold at most `j·d` agents. -/
theorem gridStart_T {k' : ℕ} (d k : ℕ) (hk : k ≤ d * d) (hd : 1 ≤ d) (h : k' = k)
    (p : Fin k' → Fin ((d + 1) * (d + 1))) (hp : ∀ a, p a = gridStart d k hk hd (Fin.cast h a))
    (j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ d) :
    (Finset.univ.filter fun a => row (p a) ≤ j).card ≤ j * d := by
  classical
  have hsub : ∀ a : Fin k', row (p a) ≤ j → a.val = 0 ∨ (d - j) * d + 1 ≤ a.val := by
    intro a ha
    rw [hp] at ha
    by_cases h0 : a.val = 0
    · exact Or.inl h0
    · right
      have h0' : (Fin.cast h a).val ≠ 0 := h0
      rw [(gridStart_pos d k hk hd _ h0').1] at ha
      have hlt := (gridStart_pos d k hk hd _ h0').2.2
      have : d - j ≤ ((Fin.cast h a).val - 1) / d := by omega
      have := (Nat.le_div_iff_mul_le (by omega)).1 this
      change (d - j) * d ≤ a.val - 1 at this
      omega
  have hcard : (Finset.univ.filter fun a => row (p a) ≤ j).card ≤
      (insert 0 (Finset.Ico ((d - j) * d + 1) k')).card := by
    apply Finset.card_le_card_of_injOn Fin.val
    · intro a ha
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
      simp only [Finset.coe_insert, Finset.coe_Ico, Set.mem_insert_iff, Set.mem_Ico]
      rcases hsub a ha with h0 | h0
      · exact Or.inl h0
      · exact Or.inr ⟨h0, a.isLt⟩
    · intro a _ b _ hab; exact Fin.ext hab
  have hins := Finset.card_insert_le 0 (Finset.Ico ((d - j) * d + 1) k')
  rw [Nat.card_Ico] at hins
  have e : (d - j) * d + j * d = d * d := by rw [← Nat.add_mul, Nat.sub_add_cancel hjd]
  have hjd1 : 1 ≤ j * d := Nat.mul_pos hj1 hd
  omega

/-- The `(d + 1) × (d + 1)` grid with `k ≤ d²` agents from `gridStart`. -/
def gridInstance (d k : ℕ) (hk : k ≤ d * d) (hd : 1 ≤ d) : BInstance :=
  ⟨(d + 1) * (d + 1), gridG d, k, gridStart d k hk hd⟩

theorem gridInstance_ok (ax : BroadcastAxes) (htop : ax.topology = .grid) (d k : ℕ)
    (hk : k ≤ d * d) (hd : 1 ≤ d) (h2 : 2 ≤ k) : InstanceOk ax (gridInstance d k hk hd) := by
  refine ⟨gridG_connected, ?_, h2, gridStart_injective d k hk hd⟩
  rw [htop]; exact gridG_isGrid

/-- **The invariant holds at the start.** -/
theorem ginv_init {k' : ℕ} (d k : ℕ) (hk : k ≤ d * d) (hd : 1 ≤ d) (h : k' = k)
    (src : Fin k') (hsrc : src.val = 0)
    (p : Fin k' → Fin ((d + 1) * (d + 1))) (hp : ∀ a, p a = gridStart d k hk hd (Fin.cast h a)) :
    GInv src (initState p) := by
  refine ⟨fun a ha h0 => ha (Fin.ext (h0.trans hsrc.symm)), ?_, fun a ha => ?_,
    fun j hj1 hjd => gridStart_T d k hk hd h p hp j hj1 hjd⟩
  · change row (p src) = 0
    rw [hp]; exact gridStart_zero d k hk hd _ hsrc
  · change row (p a) ≠ 0
    have ha0 : (Fin.cast h a).val ≠ 0 := fun h0 => ha (Fin.ext (h0.trans hsrc.symm))
    rw [hp, (gridStart_pos d k hk hd _ ha0).1]
    have := (gridStart_pos d k hk hd _ ha0).2.2
    omega

/-- **[Das2026Broadcast], Lemmas 5.4–5.5, on any variant with 1-interval dynamics**: on the
`(d + 1) × (d + 1)` grid from `gridStart`, no algorithm with at most `d²` agents solves the
instance. -/
theorem grid_lower (ax : BroadcastAxes) (hdyn : ax.dynamics = .oneInterval) (alg : BAlgorithm)
    (d k : ℕ) (hk : k ≤ d * d) (hd : 1 ≤ d) : ¬ BSolves ax alg (gridInstance d k hk hd) := by
  rintro ⟨-, hteam, hall⟩
  have h2 := alg.two_le
  let src : Fin alg.agents := ⟨0, by omega⟩
  let a1 : Fin alg.agents := ⟨1, by omega⟩
  obtain ⟨r, hr⟩ := hall (gridAdv d alg.agents) (gridAdv_ok ax hdyn _)
  refine never_broadcast alg (gridG d) _ (gridAdv d alg.agents) (GInv src) ?_
    (fun s hs => ginv_next alg src s hs hd)
    (fun s hs hb => hs.1 a1 (fun h => absurd (congrArg Fin.val h) (by simp [src, a1])) (hb a1))
    r hr
  exact ginv_init d k hk hd hteam src rfl _ (fun a => rfl)

/-- **Row 19, as generated** (`NeedsAgentsWorst`, `f = (√n − 1)² + 1`): at every size
`(N + 3)²`, every admitted team below `(√n − 1)² + 1 = (N + 2)² + 1` has the square grid with
that team and the start of Lemmas 5.4–5.5, which every program fails. -/
theorem lb_grid_worst :
    Claims.broadcast_agents.obligation_lb_Das2026Broadcast_dynamic_grid_0
      model_dynamic_grid model_dynamic_grid_assumptions := by
  intro N
  have hsq : Nat.sqrt ((N + 2 + 1) * (N + 2 + 1)) - 1 = N + 2 := by
    rw [Nat.sqrt_eq]; omega
  have hN : N ≤ (N + 2 + 1) * (N + 2 + 1) := le_trans (by omega) (Nat.le_mul_self (N + 2 + 1))
  have h4 : 4 ≤ (N + 2) * (N + 2) := by nlinarith
  refine ⟨(N + 2 + 1) * (N + 2 + 1), hN,
    ⟨gridInstance (N + 2) 2 (by omega) (by omega), rfl, fun u => ?_, ?_⟩, ?_⟩
  · exact (assembleT_admits _ _ _ _).2 (gridInstance_ok _ rfl _ _ _ _ le_rfl)
  · change 2 < (Nat.sqrt ((N + 2 + 1) * (N + 2 + 1)) - 1) ^ 2 + 1
    rw [hsq, sq]
    omega
  · intro w hn hadm hlt
    have hn' : w.n = (N + 2 + 1) * (N + 2 + 1) := hn
    have hlt' : w.team < (Nat.sqrt w.n - 1) ^ 2 + 1 := hlt
    rw [hn', hsq, sq] at hlt'
    have h2 : 2 ≤ w.team := ((assembleT_admits _ _ _ _).1 (hadm holeProgram)).2.2.1
    refine ⟨gridInstance (N + 2) w.team (by omega) (by omega), rfl, rfl, fun u => ?_,
      fun u hs => ?_⟩
    · exact (assembleT_admits _ _ _ _).2 (gridInstance_ok _ rfl _ _ _ _ h2)
    · change BSolves axes_dynamic_grid (u.runAlgorithm w.team) (gridInstance (N + 2) w.team _ _)
        at hs
      exact grid_lower axes_dynamic_grid rfl _ _ _ _ _ hs

/-- The `(d + 1) × (d + 1)` grid with `n - 3` agents on the nodes `0, …, n - 4`. -/
def gridFull (d : ℕ) : BInstance :=
  ⟨(d + 1) * (d + 1), gridG d, (d + 1) * (d + 1) - 3, Fin.castLE (by omega)⟩

/-- **Row 19 is not vacuous**: at every size of the shape, `holeProgram` solves the square grid
with `n - 3` agents (at most three holes on a bipartite graph, row 18); the threshold
`(√n − 1)² + 1` is at most `n - 3`. -/
theorem lb_grid_worst_nonvacuous (N : ℕ) :
    ∃ u w, model_dynamic_grid.admits u w ∧
      model_dynamic_grid.size w = (N + 2 + 1) * (N + 2 + 1) ∧
      model_dynamic_grid.team w = model_dynamic_grid.size w - 3 ∧
      (Nat.sqrt (model_dynamic_grid.size w) - 1) ^ 2 + 1 ≤ model_dynamic_grid.team w ∧
      model_dynamic_grid.Solves u w := by
  have e : (N + 2 + 1) * (N + 2 + 1) = (N + 2) * (N + 2) + 2 * (N + 2) + 1 := by ring
  have h4 : 4 ≤ (N + 2) * (N + 2) := by nlinarith
  have hok : InstanceOk axes_dynamic_grid (gridFull (N + 2)) :=
    ⟨gridG_connected, gridG_isGrid, by change 2 ≤ (N + 2 + 1) * (N + 2 + 1) - 3; omega,
      Fin.castLE_injective (show (N + 2 + 1) * (N + 2 + 1) - 3 ≤ (N + 2 + 1) * (N + 2 + 1) by
        omega)⟩
  refine ⟨holeProgram, gridFull (N + 2), (assembleT_admits _ _ _ _).2 hok, rfl, rfl, ?_, ?_⟩
  · change (Nat.sqrt ((N + 2 + 1) * (N + 2 + 1)) - 1) ^ 2 + 1 ≤ (N + 2 + 1) * (N + 2 + 1) - 3
    rw [Nat.sqrt_eq, sq]
    simp only [Nat.add_sub_cancel]
    omega
  · exact hole_solves axes_dynamic_grid _ hok (Or.inr ⟨by
      change (N + 2 + 1) * (N + 2 + 1) ≤ (N + 2 + 1) * (N + 2 + 1) - 3 + 3; omega,
      isGrid_bipartite gridG_isGrid⟩)

end MobilityMatters.Survey.BroadcastAgents.GridLower
