module

public import MobilityMatters.Survey.Dispersion.Models.ByzantineGrid
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.ByzantineGrid
public import MobilityMatters.Formalization.Claims.Dispersion.ByzantineGrid
public import MobilityMatters.Survey.Dispersion.CrashGridLabelSymmetry

@[expose] public section

/-!
# Dispersion, `byzantine_grid`: the `Ω(log n)` memory row by the identifier charge (hub task 417)

| Source | Declaration | Status |
| --- | --- | --- |
| Augustine2018Tradeoffs Thm 2 (PDF p.6, `Ω(log n)` bits), as the survey row of Kshemkalyani2020Grids' byzantine grid variant (`k = n`) | `obligation_lb_Augustine2018Tradeoffs_byzantine_grid_1` | PROVED over the generated model `model_byzantine_grid` by the identifier charge |
| symmetry on the `2 × 2` grid with `k = n = 4` | `not_labelBlind_full` | PROVED |

**Where the bound comes from.** The bound holds by the identifier charge (engine finding
"Identifier charge"): the generated counted model (`composeTCounted`) charges every program that
reads the robots' labels `Nat.clog 2 k` bits (`labelCharge`), and `Nat.log2 k ≤ Nat.clog 2 k`.
The stored identifier IS the bound; this is not a formalisation of Augustine's pigeonhole
argument over arbitrary memory encodings (as in the accepted grid rows, hub task 367).

**Symmetry.** The row quantifies over algorithms that solve the admitted instances with `k = n`,
so the `k = 2` witness of `CrashGridLabelSymmetry.not_labelBlind` does not apply.  Here the witness
is the `2 × 2` grid with `k = n = 4` robots on one corner (`initial = arbitrary`, `count = k-le-n`,
anonymous nodes): in the fault-free synchronous run, admitted under weak-Byzantine faults with the
empty faulty set (`fullExecution_admitted`), a label-blind program moves co-located robots
identically (`sym_run`), so robots `0` and `1` never separate and dispersion fails.  The argument is
`not_labelBlind`'s, with the team `4`.  The hard family: square grids of side `2^N` with
`k = n = 4^N`, so `log2 n ≥ N` is unbounded.

Declared deviations used: GA-grid (any connected a × b grid; the witnesses are square) and
GA-ports (`orientation = oriented` is read by no meaning; the proof does not use a compass).
Weak-Byzantine faults (budget f = 1, GA-budget) only enlarge the adversary; the witness runs are
fault-free.  Non-vacuity (a solver of `model_byzantine_grid`) is not checked in this file.
-/

namespace MobilityMatters.Survey.Dispersion.RowsByzantineGrid

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Graphs MobilityMatters.Graphs.GridPortGraph
open MobilityMatters.Survey.Dispersion.CrashGridLabelSymmetry

/-- **No label-blind program solves the `k = n` instances**: on the `2 × 2` grid with four robots
on one corner, a label-blind program never separates robots `0` and `1` (the argument of
`CrashGridLabelSymmetry.not_labelBlind`, with the team `4 = n`). -/
theorem not_labelBlind_full (u : model_byzantine_grid.Algo)
    (hsol : ∀ w, model_byzantine_grid.admits u w → model_byzantine_grid.team w =
      model_byzantine_grid.size w → model_byzantine_grid.Solves u w) : ¬ u.1.LabelBlind := by
  classical
  intro hb
  let w := gridInst 2 4 (by norm_num) (by norm_num)
  have hadm : model_byzantine_grid.admits u w :=
    (assembleUniform_admits _ _ _ _).2
      (gridInst_ok' axes_byzantine_grid 2 4 (by norm_num) (by norm_num) (by norm_num) rfl rfl
        rfl rfl rfl)
  have hS := hsol w hadm rfl
  set alg := (partsOf axes_byzantine_grid familyGoal).uniformRun (axes := axes_byzantine_grid)
    (goal := familyGoal) (epochs := false) u () w.team
  have h : alg.1.program.agents = w.team := rfl
  have hag : alg.1.program.agents = 4 := by rw [h]; rfl
  change (partsOf axes_byzantine_grid familyGoal).graphTask axes_byzantine_grid alg.1 w
    (fun e => (partsOf axes_byzantine_grid familyGoal).read alg.1 w e) at hS
  set E := (graphAgentExecution w alg.1.program
    ((partsOf axes_byzantine_grid familyGoal).initialConf w alg.1.program h)).toRelaxed
  have hadmE := fullExecution_admitted axes_byzantine_grid familyGoal (a := alg.1) h (by decide)
  have hread := hS.2.2.2.2 h E hadmE.1 hadmE.2.1 hadmE.2.2
  change GoodDisperses (goodTeam (a := alg.1) (w := w)) (trajectory E) at hread
  obtain ⟨T, hdT, -⟩ := hread
  have hgood : ∀ a : Fin alg.1.program.agents, a ∈ goodTeam (a := alg.1) (w := w) := by
    intro a
    simp [goodTeam, goodTeamOf, w, gridInst]
    have : a.val < 4 := by
      calc a.val < alg.1.program.agents := a.isLt
           _ = 4 := hag
    omega
  have h0 : 0 < alg.1.program.agents := by rw [hag]; norm_num
  have h1 : 1 < alg.1.program.agents := by rw [hag]; norm_num
  let i0 : Fin alg.1.program.agents := ⟨0, h0⟩
  let i1 : Fin alg.1.program.agents := ⟨1, h1⟩
  have hsym := sym_run (w := w) (k := w.team) hb
    ((partsOf axes_byzantine_grid familyGoal).initialConf w alg.1.program h)
    (fun i j => ⟨rfl, rfl, rfl⟩) T i0 i1
  have hne : i0 ≠ i1 := fun h' => by have := congrArg Fin.val h'; simp [i0, i1] at this
  exact hdT i0 i1 (hgood _) (hgood _) hne hsym

/-- `log2 (2^N · 2^N) ≥ N`. -/
theorem le_log2_sq (N : ℕ) : N ≤ Nat.log2 (2 ^ N * 2 ^ N) := by
  rw [← pow_add, Nat.log2_eq_log_two, Nat.log_pow (by norm_num)]
  omega

/-- **Row `lb_Augustine2018Tradeoffs_byzantine_grid_1`**: `Ω(log n)` bits on the `k = n`
instances of `model_byzantine_grid`, by the identifier charge. -/
theorem obligation_lb_Augustine2018Tradeoffs_byzantine_grid_1 :
    Claims.dispersion.obligation_lb_Augustine2018Tradeoffs_byzantine_grid_1
      model_byzantine_grid model_byzantine_grid_assumptions := by
  intro u hsol
  have hnb := not_labelBlind_full u hsol
  refine ⟨1, by norm_num, fun N => ?_⟩
  have hs : 0 < 2 ^ N := Nat.two_pow_pos N
  have hk : 1 ≤ 2 ^ N * 2 ^ N := Nat.mul_pos hs hs
  refine ⟨gridInst (2 ^ N) (2 ^ N * 2 ^ N) hs hk, (assembleUniform_admits _ _ _ _).2
    (gridInst_ok' axes_byzantine_grid (2 ^ N) (2 ^ N * 2 ^ N) hs hk le_rfl rfl rfl rfl rfl rfl),
    rfl, ?_, ?_⟩
  · change N ≤ Nat.log2 (2 ^ N * 2 ^ N)
    exact le_log2_sq N
  · have hcharge : labelCharge u.1 (gridInst (2 ^ N) (2 ^ N * 2 ^ N) hs hk) =
        Nat.clog 2 (gridInst (2 ^ N) (2 ^ N * 2 ^ N) hs hk).team := by
      unfold labelCharge
      exact ite_eq_right hnb
    have := clog_ge_log2 (gridInst (2 ^ N) (2 ^ N * 2 ^ N) hs hk).team
    change Nat.log2 (2 ^ N * 2 ^ N) ≤
      1 * ((composeU axes_byzantine_grid familyGoal false
          (partsOf axes_byzantine_grid familyGoal)).bits u
          (gridInst (2 ^ N) (2 ^ N * 2 ^ N) hs hk) +
        labelCharge u.1 (gridInst (2 ^ N) (2 ^ N * 2 ^ N) hs hk)) + 1
    change Nat.log2 (2 ^ N * 2 ^ N) ≤ Nat.clog 2 (2 ^ N * 2 ^ N) at this
    have hc2 : labelCharge u.1 (gridInst (2 ^ N) (2 ^ N * 2 ^ N) hs hk) =
        Nat.clog 2 (2 ^ N * 2 ^ N) := hcharge
    omega

end MobilityMatters.Survey.Dispersion.RowsByzantineGrid
