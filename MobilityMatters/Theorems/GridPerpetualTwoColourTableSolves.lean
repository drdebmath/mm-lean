module

public import MobilityMatters.Theorems.GridPerpetualTwoColourTableThin
public import MobilityMatters.Theorems.GridPerpetualTwoColourTableTwo

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Two robots with two colours explore every grid perpetually (`φ = 1`, chirality)

Linkage (audit task 327): class (a), a proof of the generated row. The bridge is
`Survey/ExplorationLuminous/GeneratedGridPerpetualRefute.lean` (`twoColAlgo_admitted`), which
uses `twoColAlgo_solves` to refute the obligation
`lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_1` ([Bramas2023Chirality], Theorem 3,
which this file contradicts in the generated model). Caveat, not settled: the start `s0 m n`
depends on the grid size (several branches); the refutation stands for the generated model,
whose `start` may depend on `m` and `n`, but whether the paper's model admits such starts has
not been checked, so this is not yet a refutation of the paper's theorem. Catalogue record:
`exploration-luminous/grid-fsync-perpetual-chirality/lower_bound/Bramas2023Chirality#eb751469b5cdc6163909a578db8e668cf8bc4af274725d0703ad183c37dad7e5`.

The algorithm `twoColAlgo` (the 30-view table `Rw` of `GridPerpetualTwoColourTable.lean`, two
robots, two colours) meets the goal of the generated model `assemblePerpChirality` on **every**
`m × n` grid with `m, n ≥ 2` (`twoColAlgo_solves`), from the designated start `s0 m n`:

* both sides at most `5`: the pair "colour `0` on `(0, 0)`, colour `1` on `(0, 1)`"; the run is
  checked by the kernel (`small_ok`: after `20` rounds it is on a cycle that occupies every node);
* two rows: `E2 0` (`tour_closed2`); two columns: its quarter turn;
* three rows: `Z3` (`tour_closed3`); three columns: its quarter turn;
* otherwise (both sides at least four, not both at most five): `Zs (m - 4)` (`tour_closed`).

The run of the model, under every admissible scheduler, is the iterate of `nextS`
(`runC_iter`), so a closed tour that occupies every node gives perpetual exploration.
-/

namespace MobilityMatters.Theorems.GridPerpetualTwoColourTable

open MobilityMatters.Formalization
open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot nbrPos Move allNodes)
open MobilityMatters.Assemble.LuminousGrid (GCell GBot GConfig countG contentG nbhdG GridAlgo
  StartOnGrid)
open MobilityMatters.Assemble.LuminousGridVariants (rots canonR viewR stepC runC AdmissibleC moveG)
open MobilityMatters.Assemble.LuminousGridPerpetual
open MobilityMatters.Theorems.GridPerpetualVTwo22 (sig sig_lt)

/-! ## The designated starts -/

/-- The pair of a grid with three rows, on column `1`. -/
def Z3 : St := ⟨(0, 1), 1, (1, 1), 0⟩

/-- **The designated start** of the `m × n` grid. -/
def s0 (m n : ℕ) : St :=
  if m ≤ 5 ∧ n ≤ 5 then ⟨(0, 0), 0, (0, 1), 1⟩
  else if m = 2 then E2 0
  else if n = 2 then sigS 2 m (E2 0)
  else if m = 3 then Z3
  else if n = 3 then sigS 3 m Z3
  else Zs (m - 4)

/-- **The algorithm**: two robots, two colours, the rule `Rw` on the classes of the canonical
view. -/
def twoColAlgo : GridAlgo where
  robots := 2
  colours := 2
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule v := Rw v.own (tw v.self) (fun j => cl (v.nb j))
  start m n := toC (s0 m n)

lemma stepC_world (m n : ℕ) (σ : Fin twoColAlgo.robots → Dir → Dir) (c : GConfig 2 2)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ j, nbhdG m n c (c i).pos (σ i j) = canonR (nbhdG m n c (c i).pos) j) :
    stepC twoColAlgo m n σ c = wstep m n c :=
  funext fun i => world_move m n _ _ _ _ _ (hσ i).1 (hσ i).2

/-- **The run is the iterate of `nextS`**, for every admissible scheduler. -/
theorem runC_iter (m n : ℕ) (σ : ℕ → Fin twoColAlgo.robots → Dir → Dir)
    (hσ : AdmissibleC twoColAlgo m n σ) :
    ∀ t, runC twoColAlgo m n σ t = toC ((nextS m n)^[t] (s0 m n)) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have hσt := hσ t
    rw [ih] at hσt
    show stepC twoColAlgo m n (σ t) (runC twoColAlgo m n σ t) = _
    rw [ih, stepC_world m n (σ t) _ hσt, wstep_toC, Function.iterate_succ_apply']

/-! ## The small grids -/

/-- The period of the run on the small grids (sides `2 … 5`), after `20` rounds. -/
def Psmall (m n : ℕ) : ℕ :=
  match m, n with
  | 2, 2 => 2 | 2, 3 => 6 | 2, 4 => 6 | 2, 5 => 8
  | 3, 2 => 6 | 3, 3 => 32 | 3, 4 => 46 | 3, 5 => 38
  | 4, 2 => 6 | 4, 3 => 46 | 4, 4 => 64 | 4, 5 => 56
  | 5, 2 => 8 | 5, 3 => 38 | 5, 4 => 56 | 5, 5 => 44
  | _, _ => 1

/-- `s` comes back after `P` rounds, and the `P + 1` states from `s` occupy every node. -/
def cyc (m n P : ℕ) (s : St) : Bool :=
  decide ((nextS m n)^[P] s = s) &&
    (List.range m).all fun x => (List.range n).all fun y =>
      (List.iterate (nextS m n) s (P + 1)).any fun u => decide (u.p = (x, y)) || decide (u.q = (x, y))

lemma tour_of_cyc {m n P : ℕ} {s : St} (h : cyc m n P s = true) :
    Tour m n s s (fun v => v.1 < m ∧ v.2 < n) := by
  unfold cyc at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.any_eq_true, Bool.or_eq_true] at h
  obtain ⟨hP, hc⟩ := h
  refine ⟨P, Or.inl hP, fun v ⟨h1, h2⟩ => ?_⟩
  obtain ⟨u, hu, hvu⟩ := hc v.1 h1 v.2 h2
  obtain ⟨i, hi, rfl⟩ := List.mem_iterate.1 hu
  refine ⟨i, by omega, ?_⟩
  rcases hvu with e | e
  · left; simpa using e
  · right; simpa using e

-- the kernel evaluates the runs on the sixteen small grids
set_option maxRecDepth 100000 in
lemma small_ok : ∀ i j : Fin 4, cyc (i.val + 2) (j.val + 2) (Psmall (i.val + 2) (j.val + 2))
    ((nextS (i.val + 2) (j.val + 2))^[20] ⟨(0, 0), 0, (0, 1), 1⟩) = true := by
  decide +kernel

/-! ## Every grid -/

/-- From the start, after `T` rounds, a closed tour that occupies every node. -/
def Good (m n : ℕ) : Prop :=
  ∃ T s, (nextS m n)^[T] (s0 m n) = s ∧ Tour m n s s (fun v => v.1 < m ∧ v.2 < n)

lemma onG_E2 {n : ℕ} (hn : 3 ≤ n) : OnG 2 n (E2 0) := by unfold OnG E2; simp; omega
lemma onG_Z3 {n : ℕ} (hn : 3 ≤ n) : OnG 3 n Z3 := by unfold OnG Z3; simp; omega

lemma good (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) : Good m n := by
  by_cases hs : m ≤ 5 ∧ n ≤ 5
  · refine ⟨20, _, rfl, ?_⟩
    have := small_ok ⟨m - 2, by omega⟩ ⟨n - 2, by omega⟩
    simp only [show m - 2 + 2 = m by omega, show n - 2 + 2 = n by omega] at this
    unfold s0; rw [if_pos hs]
    exact tour_of_cyc this
  refine ⟨0, s0 m n, rfl, ?_⟩
  unfold s0
  rw [if_neg hs]
  by_cases h2 : m = 2
  · subst h2; rw [if_pos rfl]; exact tour_closed2 (by omega)
  rw [if_neg h2]
  by_cases h2' : n = 2
  · subst h2'; rw [if_pos rfl]
    refine tour_mono (tour_sig' (m := m) (n := 2) (W := fun _ => True) (onG_E2 (by omega))
      (tour_closed2 (n := m) (by omega)) (fun v h1 h2 _ => ⟨by simp; omega, by simp; omega⟩))
      (fun v ⟨h1, h2⟩ => ⟨h1, h2, trivial⟩)
  rw [if_neg h2']
  by_cases h3 : m = 3
  · subst h3; rw [if_pos rfl]; exact tour_closed3 (by omega)
  rw [if_neg h3]
  by_cases h3' : n = 3
  · subst h3'; rw [if_pos rfl]
    refine tour_mono (tour_sig' (m := m) (n := 3) (W := fun _ => True) (onG_Z3 (by omega))
      (tour_closed3 (n := m) (by omega)) (fun v h1 h2 _ => ⟨by simp; omega, by simp; omega⟩))
      (fun v ⟨h1, h2⟩ => ⟨h1, h2, trivial⟩)
  rw [if_neg h3']
  exact tour_closed (k := m - 4) (l := n - 4) (by omega) (by omega) (by omega)

lemma s0_on (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) : OnG m n (s0 m n) := by
  unfold s0
  by_cases hs : m ≤ 5 ∧ n ≤ 5
  · rw [if_pos hs]; unfold OnG; simp; omega
  rw [if_neg hs]
  by_cases h2 : m = 2
  · subst h2; rw [if_pos rfl]; exact onG_E2 (by omega)
  rw [if_neg h2]
  by_cases h2' : n = 2
  · subst h2'; rw [if_pos rfl]; exact onG_sig (onG_E2 (by omega))
  rw [if_neg h2']
  by_cases h3 : m = 3
  · subst h3; rw [if_pos rfl]; exact onG_Z3 (by omega)
  rw [if_neg h3]
  by_cases h3' : n = 3
  · subst h3'; rw [if_pos rfl]; exact onG_sig (onG_Z3 (by omega))
  rw [if_neg h3']
  exact onG_Zs (by omega) (by omega)

/-- **Two robots with two colours explore every grid with at least two rows and two columns
perpetually** (FSYNC, `φ = 1`, common chirality), for every admissible scheduler. -/
theorem twoColAlgo_solves (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) : PerpC twoColAlgo m n := by
  obtain ⟨T, s, hT, htour⟩ := good m n hm hn
  have hon := s0_on m n hm hn
  refine ⟨fun i => ?_, fun σ hσ => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hon
    fin_cases i
    · exact ⟨h1, h2⟩
    · exact ⟨h3, h4⟩
  · intro u hu t
    obtain ⟨x, y⟩ := u
    have hu' : x < m ∧ y < n := by simpa [allNodes, Finset.mem_product] using hu
    obtain ⟨t', ht', ho⟩ := often_of_tour hm hn htour (x, y) hu'.1 hu'.2 t
    refine ⟨T + t', by omega, ?_⟩
    rw [runC_iter m n σ hσ, show T + t' = t' + T by omega, Function.iterate_add_apply, hT]
    rcases ho with e | e
    · exact ⟨⟨0, by decide⟩, e⟩
    · exact ⟨⟨1, by decide⟩, e⟩

end MobilityMatters.Theorems.GridPerpetualTwoColourTable

#print axioms MobilityMatters.Theorems.GridPerpetualTwoColourTable.twoColAlgo_solves
