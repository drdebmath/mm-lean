module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHT1D
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHExec
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHPhaseB

@[expose] public section

/-!
# Hypercubes, round robin: algorithm `A_H` (Theorem 4)

Source: [Cicerone2025Gathering] section 5 pp.8-19, Theorem 4 p.18: from every start of `Q_d`,
`d >= 3`, not in `U_H`, gathering under round robin in `O(d) = O(log n)` epochs.  The printed
`A_H` fails on the class 4.4 of Figure 6 (12 Nov 2026 simulation); the row asks for some rule, so
a corrected rule may be used.  Subtask of #773 (rows `obligation_Cicerone2025Gathering_hypercube_rr_0`
and `obligation_optimal_time_hypercube_rr`).

**The rule is the corrected `A_H`** (`HypercubeAH.ahRule`, `HypercubeAHDests.lean`): in class 4.4
of Figure 6 a robot on an inner node moves to its own end of the path (not to the other inner
node, as printed), and a full sub-cube `Q_3` inside `Q_d`, `d ≥ 4` (no class of Figure 6) is read
as Task T8.  Theorem 4 is proved for this rule, not for the printed one.

Proof (split, 24 Nov 2026): every engine execution is a round-robin run (`exec_isRun`).  A start
in the phase of Task T1 (`b ≤ 3`, at most seven nodes; not a `P₂`/`P₃` since not in `U_H`)
gathers for good within `rankD + 1 ≤ 10` epochs (`gather_T1_d`).  Otherwise the subtask
`phaseB_reaches_T1` (Tasks T2–T8, `HypercubeAHPhaseB.lean`) reaches that entry state within
`(C d + C) k` rounds; the run from there is again a round-robin run (`isRun_shift`, the order
rotated), so the robots are gathered for good from round `(C d + C + 10) k` on, and the time is at
most `C d + C + 10 ≤ (C + 10) log₂ n + (C + 10)` epochs (`log₂ 2^d = d`).  The class is
inhabited by `witness` (`Q_3`, one robot).

| Source | Lean name | Status |
| --- | --- | --- |
| Theorem 4 p.18 (corrected `A_H`) | `cube_AH_claim` | PROVED |
| (helper) a rotated round-robin order is round robin | `rrAct_shift` | PROVED |
| (helper) the suffix of a round-robin run is a round-robin run | `isRun_shift` | PROVED |
| proof of Theorem 4 p.18, per execution (given the phase `b ≥ 4` bound as a hypothesis) | `exec_gathers` | PROVED (CONDITIONAL: the hypothesis `hC`, discharged in `cube_AH_claim` by `phaseB_reaches_T1`) |
| (witness) one robot on `Q_3` | `witness` | DEFINED |
| (witness) the witness is in the class of Theorem 4 | `witness_solvable` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHClaim

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

open HypercubeAH in
/-- **A round-robin order rotated by `s` rounds is again a round-robin order.**  For a cyclic
order `σ` of the `k` robots (`0 < k`) and any shift `s`, the order
`σ' = (· + s mod k) ≫ σ` activates in round `t` the robot that `σ` activates in round `s + t`.
Used by `isRun_shift` to restart a run at round `s`. -/
theorem rrAct_shift {k : ℕ} (σ : Equiv.Perm (Fin k)) (hk : 0 < k) (s : ℕ) :
    ∃ σ' : Equiv.Perm (Fin k), ∀ t, rrAct σ' hk t = rrAct σ hk (s + t) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  refine ⟨(Equiv.addLeft (⟨s % (m + 1), Nat.mod_lt _ hk⟩ : Fin (m + 1))).trans σ, fun t => ?_⟩
  unfold rrAct
  simp only [Equiv.trans_apply, Equiv.coe_addLeft]
  congr 1
  ext
  simp only [Fin.val_add]
  exact (Nat.add_mod s t (m + 1)).symm

open HypercubeAH in
/-- **The run from round `s` on is a round-robin run.**  If `pos` is a run of the corrected
`A_H` on `Q_d` under the round-robin order `σ` (`IsRun pos (rrAct σ hk)`: in each round the
active robot lands in `ahNext`, the others stay), then the suffix `t ↦ pos (s + t)` is a run under
some rotated order `σ'` (`rrAct_shift`).  In `exec_gathers` this lets `gather_T1_d`, stated for
runs from round `0`, start at the entry round `s` of Task T1. -/
theorem isRun_shift {d k : ℕ} {σ : Equiv.Perm (Fin k)} {hk : 0 < k} {pos : ℕ → Fin k → W d}
    (h : IsRun pos (rrAct σ hk)) (s : ℕ) :
    ∃ σ' : Equiv.Perm (Fin k), IsRun (fun t => pos (s + t)) (rrAct σ' hk) := by
  obtain ⟨σ', hσ'⟩ := rrAct_shift σ hk s
  refine ⟨σ', ⟨fun t => ?_, fun t r hr => ?_⟩⟩
  · rw [hσ']
    exact h.lands (s + t)
  · rw [hσ'] at hr
    exact h.stays (s + t) r hr

open HypercubeAH in
/-- **Every execution of the corrected `A_H` from an admitted start gathers within
`C d + C + 10` epochs**, given the phase `b ≥ 4` with constant `C`.

Hypotheses: `hC` is exactly the statement of `HypercubeAH.phaseB_reaches_T1` for the constant
`C` (a round-robin run on `Q_d`, `d ≥ 3`, that does not fill `Q_d` and starts with `b ≥ 4` or
at least eight occupied nodes reaches within `(C d + C) k` rounds a set with `b ≤ 3`, at most
seven nodes, neither a `P₂` nor a `P₃`); `hw` says the start of `w` is in the class of
Theorem 4 (`d ≥ 3`, not in `U_H`); `e` is any execution of `ahRule` in the variant
`hypercube-rr` (the adversary chooses the cyclic order and the frames).

Conclusion: the robots of `e` are gathered for good (`Gathers e.pos`) and the epochs before
that are at most `C d + C + 10` ([Cicerone2025Gathering] proof of Theorem 4 p.18).

Proof: `e` is a round-robin run (`exec_isRun`); the start does not fill `Q_d`
(`unsolvable_of_full`).  If the start already has `b ≤ 3` and at most seven nodes, it is the
entry state at `s = 0` (not a `P₂`/`P₃` by `unsolvable_of_P2`, `unsolvable_of_P3`); otherwise
`hC` gives the entry round `s ≤ (C d + C) k`.  From `s` on the run is a round-robin run
(`isRun_shift`) and `gather_T1_d` gathers it on one node `x` after `(rankD + 1) k ≤ 10 k` more
rounds (`rankD_le_nine`); `hEpochTime_le` turns the round `(C d + C + 10) k` into the epoch
bound. -/
theorem exec_gathers (C : ℕ)
    (hC : ∀ {d k : ℕ}, 3 ≤ d → ∀ (σ : Equiv.Perm (Fin k)) (hk : 0 < k)
      (pos : ℕ → Fin k → W d), IsRun pos (rrAct σ hk) → occ (pos 0) ≠ Finset.univ →
      (4 ≤ (free (occ (pos 0))).card ∨ 8 ≤ (occ (pos 0)).card) →
      ∃ s, s ≤ (C * d + C) * k ∧ (free (occ (pos s))).card ≤ 3 ∧ (occ (pos s)).card ≤ 7 ∧
        ¬ IsP2 (occ (pos s)) ∧ ¬ IsP3 (occ (pos s)))
    (w : HInstance) (hw : Models.solvableStart_hypercube_rr w)
    (e : HExecution Models.axes_hypercube_rr w ahRule) :
    Gathers e.pos ∧ hEpochTime e ≤ C * w.d + C + 10 := by
  obtain ⟨d, hd1, k, hk, start⟩ := w
  have hd : 3 ≤ d := hw.1
  obtain ⟨π, hrun, hact⟩ := exec_isRun e
  have hseq : ∀ t, ∃ a, e.active t = {a} := fun t => ⟨_, hact t⟩
  have hun := hw.2
  have h0 : e.pos 0 = start := e.start
  have hfull : occ (e.pos 0) ≠ Finset.univ := fun h => hun (h0 ▸ unsolvable_of_full _ h)
  -- the entry state of Task T1, within `(C d + C) k` rounds
  have hentry : ∃ s, s ≤ (C * d + C) * k ∧ (free (occ (e.pos s))).card ≤ 3 ∧
      (occ (e.pos s)).card ≤ 7 ∧ ¬ IsP2 (occ (e.pos s)) ∧ ¬ IsP3 (occ (e.pos s)) := by
    by_cases hph : (free (occ (e.pos 0))).card ≤ 3 ∧ (occ (e.pos 0)).card ≤ 7
    · exact ⟨0, Nat.zero_le _, hph.1, hph.2, fun h => hun (h0 ▸ unsolvable_of_P2 _ h),
        fun h => hun (h0 ▸ unsolvable_of_P3 _ h)⟩
    · have h48 : 4 ≤ (free (occ (e.pos 0))).card ∨ 8 ≤ (occ (e.pos 0)).card := by omega
      exact hC hd π (instK_pos _) e.pos hrun hfull h48
  obtain ⟨s, hs, hb, h7, hn2, hn3⟩ := hentry
  obtain ⟨σ', hrun'⟩ := isRun_shift hrun s
  obtain ⟨x, hx⟩ := gather_T1_d hd hrun' hb h7 hn2 hn3
  have hx2 : ∀ t, (rankD hd (occ (e.pos s)) + 1) * k ≤ t → ∀ r, e.pos (s + t) r = x := hx
  have hne : (occ (e.pos s)).Nonempty := ⟨_, (mem_occ _ _).2 ⟨⟨0, hk⟩, rfl⟩⟩
  have hR : rankD hd (occ (e.pos s)) ≤ 9 := rankD_le_nine hd hb h7 hne
  have hx' : ∀ t, s + (rankD hd (occ (e.pos s)) + 1) * k ≤ t → ∀ j, e.pos t j = x := by
    intro t ht j
    have := hx2 (t - s) (by omega) j
    rwa [Nat.add_sub_cancel' (by omega)] at this
  refine ⟨⟨_, x, hx'⟩, ?_⟩
  have hle : hEpochTime e ≤ (s + (rankD hd (occ (e.pos s)) + 1) * k) / k := hEpochTime_le e hseq hx'
  have hRk : (rankD hd (occ (e.pos s)) + 1) * k ≤ 10 * k := Nat.mul_le_mul_right _ (by omega)
  have hT : s + (rankD hd (occ (e.pos s)) + 1) * k ≤ (C * d + C + 10) * k :=
    (Nat.add_le_add hs hRk).trans (Nat.add_mul (C * d + C) 10 k).ge
  have hdiv : (s + (rankD hd (occ (e.pos s)) + 1) * k) / k ≤ C * d + C + 10 :=
    Nat.div_le_of_le_mul (hT.trans (Nat.mul_comm _ _).le)
  exact hle.trans hdiv

/-- **The covered instance: one robot on `Q_3`** (`d = 3`, `k = 1`, the robot on the word
`000`).  It is the inhabitation witness of the class of Theorem 4 in `cube_AH_claim`; the
start is admitted (the variant's starts are arbitrary). -/
def witness : HInstance where
  d := 3
  one_le_d := by norm_num
  k := 1
  one_le := le_refl 1
  start := fun _ _ => false

/-- **The witness is in the class of Theorem 4** (`solvableStart_hypercube_rr`): `d = 3 ≥ 3`,
and the start is not in `U_H`.  The only occupied node is `000`, so a `P₂` or a `P₃` would need
`cubeAdj 000 000`, which fails (the two words differ in no coordinate); and not every node is
occupied, since `111` differs from `000` in coordinate `0`. -/
theorem witness_solvable : Models.solvableStart_hypercube_rr witness := by
  refine ⟨le_refl 3, ?_⟩
  rintro (⟨x, y, hxy, -, ⟨j, hj⟩, ⟨j', hj'⟩⟩ | ⟨x, y, z, hxy, -, -, -, ⟨j, hj⟩, ⟨j', hj'⟩, -⟩ | h)
  · have hx : x = fun _ => false := hj.symm
    have hy : y = fun _ => false := hj'.symm
    subst hx hy
    unfold Models.cubeAdj at hxy
    simp at hxy
  · have hx : x = fun _ => false := hj.symm
    have hy : y = fun _ => false := hj'.symm
    subst hx hy
    unfold Models.cubeAdj at hxy
    simp at hxy
  · obtain ⟨j, hj⟩ := h (fun _ => true)
    exact Bool.false_ne_true (congrFun hj ⟨0, Nat.zero_lt_succ 2⟩)

/-- **[Cicerone2025Gathering] Theorem 4 p.18 (for the corrected `A_H`)**: one rule gathers
every admitted start of the class within `O(log n)` epochs.

Statement: `ClaimTOn` over `model_hypercube_rr` on the class `solvableStart_hypercube_rr`
(`Q_d`, `d ≥ 3`, start not in `U_H`), with finite agents, colours and bits bounds and the time
bound `O(log₂ n)`, `n = 2^d`.  The rule is `HypercubeAH.ahRule`; the class is inhabited by
`witness` (`witness_solvable`).

Proof: `phaseB_reaches_T1` gives the constant `C`; `exec_gathers` gives, for every admitted
start of the class and every execution, gathering within `C d + C + 10` epochs, so `hTime` is at
most that (`Nat.sInf_le`), and `C d + C + 10 ≤ (C + 10) log₂ 2^d + (C + 10)`
(`Nat.log2_two_pow`). -/
theorem cube_AH_claim :
    ClaimTOn Models.model_hypercube_rr Models.solvableStart_hypercube_rr
      Bound.finite Bound.finite Bound.finite
      (Bound.bigO (fun w => Nat.log2 (Models.model_hypercube_rr.size w))) := by
  obtain ⟨C, hC⟩ := HypercubeAH.phaseB_reaches_T1
  have key := exec_gathers C hC
  refine ⟨HypercubeAH.ahRule, 0, ⟨witness, ⟨trivial, trivial⟩, witness_solvable⟩, trivial, trivial,
    ⟨⟨C + 10, fun w hw => ?_⟩, fun w hw => ⟨_, fun e => key w hw.2 e⟩⟩,
    fun w hw => ⟨trivial, fun e => (key w hw.2 e).1⟩⟩
  show hTime Models.axes_hypercube_rr HypercubeAH.ahRule w ≤
    (C + 10) * Nat.log2 (2 ^ w.d) + (C + 10)
  rw [Nat.log2_two_pow]
  have h1 : hTime Models.axes_hypercube_rr HypercubeAH.ahRule w ≤ C * w.d + C + 10 :=
    Nat.sInf_le (fun e => key w hw.2 e)
  have h2 : C * w.d ≤ (C + 10) * w.d := Nat.mul_le_mul_right _ (by omega)
  omega

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHClaim
