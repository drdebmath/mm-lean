module

public import MobilityMatters.Survey.Dispersion.CrashGridSqrt.Solver
public import MobilityMatters.Formalization.Bound.Dispersion.CrashGrid

@[expose] public section

/-!
# The upper row of the variant `crash_grid` of `dispersion` (hub task 6075)

Over the generated model `model_crash_grid` (synchronous, unique labels in `[0, k)`, `k ≤ n`,
arbitrary start, unoriented square grid, crash faults with budget one), exactly as bound in
`Formalization/Bound/Dispersion/CrashGrid.lean`; the program is told the exact number `n` of nodes
(`Knowledge.MaxLabel.withTold`), as the row says.

| Source | Lean name | Status |
|---|---|---|
| [Banerjee2024UnorientedGrids] Thm 12 (§6, p. 17): `O(√n log n)` rounds, `O(√n log n)` bits, `n` known | `obligation_Banerjee2024UnorientedGrids_crash_grid_0_at_model` | PROVED (own algorithm, at most one crash) |
| the instance class is inhabited (no source) | `oneInst_ok` | PROVED |

**The program** (`CrashGridSqrt/Rule.lean` describes it; `CrashGridSqrt.prog` is the engine
program) runs `≤ 100000 √n log₂ n + 100000` rounds and uses `O(log n)` bits, the identifier charge
`⌈log₂ k⌉` included, which is below the memory bound of the row.

**Declared deviations**
* The program is **not** Algorithm 3 of the source (pp. 13-14) and its analysis is not that of
  Lemmas 7-10; the row asserts that an algorithm with these bounds exists.
* GA-budget: the model admits at most one crash (`crashes := 1`), the source any number `f ≤ k`.
  The proof uses this bound; it says nothing about two or more crashes.
* GA-crash-vis: a crashed robot stays visible with its memory frozen, the source's robots vanish
  (p. 4).  The program ignores a robot whose clock stands still.
* The goal is stabilisation of the good robots; the source also asks for termination (Def. 2, p. 5).
* The labels are in `[0, k)`, a narrower range than the source's `O(log k)`-bit labels.
* `n` is told exactly, as in the source (Alg. 3 reads `n`; abstract, p. 1).
* The constants are large: a long step has `2050` rounds.

Helper files: `CrashGridSqrt/Grid`, `Rule`, `Explore`, `Macro`, `Reach`, `Gather`, `Place`,
`Solver`.
Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Dispersion.RowsCrashGrid

open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.CrashGridSqrt

/-- The instance with one node and one agent, labelled `0`. -/
def oneInst : GraphAgentInstance where
  n := 1
  D := 0
  G :=
    { degree := fun _ => 0
      degree_le := fun _ => le_rfl
      nbr := fun v _ => v
      nbr_inj := fun _ p => p.elim0
      rev := fun _ p => p
      rev_valid := fun _ p => p.elim0
      rev_spec := fun _ p => p.elim0 }
  H := ⊥
  hAdj := inferInstance
  compat := by
    intro v w
    simp only [SimpleGraph.bot_adj, false_iff, not_exists]
    exact fun p => p.elim0
  team := 1
  hteam := le_rfl
  start := fun _ => 0
  labels := fun _ => 0
  blackHole := 0
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

theorem oneInst_connected : oneInst.H.Connected := by
  have : Nonempty (Fin oneInst.n) := ⟨(0 : Fin 1)⟩
  exact ⟨fun u v => by rw [Subsingleton.elim (α := Fin 1) u v]⟩

/-- The one-node instance (one agent, labelled `0`) is an admitted instance of `model_crash_grid`:
its graph is the square grid of side one. -/
theorem oneInst_ok : parts_crash_grid.instanceOk axes_crash_grid oneInst := by
  refine ⟨⟨le_rfl, le_rfl⟩, fun a b _ => Subsingleton.elim (α := Fin 1) a b, fun i => ?_,
    ⟨le_rfl, le_rfl, fun _ => rfl⟩, trivial, ⟨oneInst_connected, 1, ⟨?_⟩⟩,
    fun _ => oneInst_connected, fun _ u v huv => huv.symm, ?_, ?_, ?_,
    LabelSpaceOk.of_zero _ _ rfl⟩
  · show 0 < 1; omega
  · exact
      { toFun := fun _ => (0, 0)
        invFun := fun _ => (0 : Fin 1)
        left_inv := fun a => Subsingleton.elim (α := Fin 1) _ a
        right_inv := fun a => Subsingleton.elim _ a
        map_rel_iff' := by
          intro a b
          constructor
          · intro h; exact absurd h (SimpleGraph.irrefl _)
          · intro h; exact absurd h (by
              rw [Subsingleton.elim (α := Fin 1) a b]; exact SimpleGraph.irrefl _) }
  · exact le_refl 1
  · exact (inferInstance : Countable (Fin 1))
  · trivial

/-- `⌈log₂ k⌉ ≤ log₂ n + 1` for `k ≤ n`. -/
theorem clog_team_le {k n : ℕ} (h : k ≤ n) : Nat.clog 2 k ≤ Nat.log2 n + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.log2_eq_log_two]
  exact h.trans (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n).le

/-- The family of the programs told `n`: every member runs with the team of the instance. -/
noncomputable def family : BoundedFamily model_crash_grid :=
  ⟨fun n => (alg n : model_crash_grid.Algo), fun _ => rfl⟩

/-- **Row 0** ([Banerjee2024UnorientedGrids] Thm 12, §6, p. 17, at `f ≤ 1`): with the number `n`
of nodes told, `O(√n log n)` rounds and `O(√n log n)` bits (the program uses `O(log n)`). -/
theorem obligation_Banerjee2024UnorientedGrids_crash_grid_0_at_model :
    Claims.dispersion.obligation_Banerjee2024UnorientedGrids_crash_grid_0_at_model := by
  obtain ⟨K, hK⟩ := bits_NS
  have hadm : ∀ w : GraphAgentInstance, model_crash_grid.admits (alg w.n) w →
      parts_crash_grid.instanceOk axes_crash_grid w :=
    fun w hw => (admits_iff (alg w.n) w).1 hw
  refine ⟨family, 0, ⟨⟨oneInst, ?_, trivial⟩, trivial, ⟨K + 1, fun w hw => ?_⟩,
    ⟨⟨100000, fun w hw => ?_⟩, fun w hw => ?_⟩, fun w hw => ?_⟩⟩
  · exact (admits_iff (alg 1)
      oneInst).2 oneInst_ok
  · have hi := hadm w hw.1
    have h1 : (composeTCounted axes_crash_grid familyGoal false parts_crash_grid).bits (alg w.n) w ≤
        (composeU axes_crash_grid familyGoal false parts_crash_grid).bits (alg w.n) w +
          Nat.clog 2 w.team := Nat.add_le_add_left (labelCharge_le _ _) _
    have h2 : (composeU axes_crash_grid familyGoal false parts_crash_grid).bits (alg w.n) w ≤
        Nat.clog 2 (NS (par w.n).tend (w.n + 1)) := bits_le hi
    have h3 : Nat.clog 2 w.team ≤ Nat.log2 w.n + 1 := clog_team_le hi.1.2
    have h4 := hK w.n
    have h5 := log_le w.n
    show (composeTCounted axes_crash_grid familyGoal false parts_crash_grid).bits (alg w.n) w ≤
      (K + 1) * (Nat.sqrt w.n * Nat.log2 w.n) + (K + 1)
    have h6 := Nat.mul_le_mul_left K h5
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · exact (time_le (hadm w hw.1)).1.trans (tend_le w.n)
  · exact (time_le (hadm w hw.1)).2
  · exact solves (hadm w hw.1)

end MobilityMatters.Survey.Dispersion.RowsCrashGrid
