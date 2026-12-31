module

public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Deploy
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Learner

@[expose] public section

/-!
# Theorem 5 of [Shibata2022Almost]: the learner followed by `dyn`'s deployment phase

Subtask of hub task #3402 (Theorem 5 of [Shibata2022Almost], agents know `k` only,
`k ≥ 4`).

`comp L` runs the learner `L` (`KnowsKT5Learner.Learner`) with a clock, and at the switch
round `L.Tsw n` (when the read-out reports the ring size `n`) every agent enters `dyn`'s
deployment phase in the decided state `KnowsKT5Deploy.depSt n k δ β ρ` built from its read-out
(no move in that round); from then on it runs `dyn`'s program `DynamicSolver.pstep` with the
learned `n`. States are numbers: a selection-phase state is `2 · ⟪τ, s⟫` (clock, learner
state), a deployment-phase state is `2 · ⟪n, e⟫ + 1` (`e` the number of the state of `dyn`).

`compose_solver`: if `L` is a learner (`LearnerOk L C`), then `comp L` solves every
well-formed instance with `k ≥ 4` under `axes_dynamic_ring_almost`, finitely many states occur,
at most `2 ^ (C' k log₂ n + C')` of them, every run is done after `C' n² + C'` rounds and makes
at most `C' n² + C'` moves. Proof plan: up to the switch round the run of `comp L` is the run
of `L.alg` with the clock (`LearnerOk`: the learner never halts and never reports a wrong `n`);
in the switch round every agent enters `depSt`; afterwards the decoded configurations follow
`KnowsKT5Deploy.stepD` against the missing edges of the run, so `deploy_generic` applies;
time `Tsw n + 1 + (Tend n k - 3n)`, moves (learner) + 0 + `16kn + 16`, states
`(Tsw n + 1) · 2^(C k log n + C)` + `|St n k|` (`DynamicSolver.card_St`, `dyn_bits_le`).

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §4, proof of Theorem 5 (p. 15): selection, then the deployment of §3.2 | `comp`, `compose_solver` | DEFINED; PROVED (for every learner `L` with `LearnerOk L C`; axioms propext, Classical.choice, Quot.sound; the learner itself comes from `KnowsKT5Learner.learner_exists`) |
| selection phase simulated up to the switch round | `sim_learn`, `run_analysis` (first clause) | PROVED |
| the switch round: every agent enters `depSt`, no move | `sim_switch` | PROVED |
| deployment phase follows `stepD` (so `deploy_generic` applies) | `sim_dep`, `run_analysis` | PROVED |
| bounds: time `Tsw n + 1 + (Tend n k - 3n)`, moves learner + `16kn + 16`, states `(Tsw n + 1)·|learner states| + |St n k|`, with `C' = 2C + 40` | `time_arith`, `moves_arith`, `states_arith`, `compose_solver` | PROVED |
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Compose

open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.Models
open MobilityMatters.Survey.UniformDeploymentGraphs.DynamicSolver
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Deploy
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Learner

/-- The number of a selection-phase state: the clock `τ` and the learner's state `s`. -/
def encL (τ s : ℕ) : ℕ := 2 * Nat.pair τ s

/-- The number of a deployment-phase state: the learned ring size `n` and the state of `dyn`. -/
noncomputable def encD (n k : ℕ) (s : St n k) : ℕ :=
  2 * Nat.pair n (Fintype.equivFin (St n k) s) + 1

/-- The deployment-phase state numbered `x` (odd), when the number is in range. -/
noncomputable def decD (k x : ℕ) : Option (Σ n : ℕ, St n k) :=
  if h : (Nat.unpair (x / 2)).2 < Fintype.card (St (Nat.unpair (x / 2)).1 k) then
    some ⟨(Nat.unpair (x / 2)).1, (Fintype.equivFin _).symm ⟨_, h⟩⟩
  else none

/-- **The algorithm of Theorem 5**: the learner `L` with a clock until the switch round, then
`dyn`'s deployment phase with the learned `n`. It reads `k`, never `n`. -/
noncomputable def comp (L : Learner) : KAlgorithm where
  init k := encL 0 (L.alg.init k)
  halted k x :=
    if x % 2 = 1 then
      match decD k x with
      | some p => decide (p.2.ph = .done)
      | none => true
    else false
  step k x v :=
    if x % 2 = 1 then
      match decD k x with
      | some p => (encD p.1 k (pstep p.1 k p.2 v).1, (pstep p.1 k p.2 v).2)
      | none => (x, .stay)
    else
      match L.out k (Nat.unpair (x / 2)).2 with
      | some I =>
        if (Nat.unpair (x / 2)).1 = L.Tsw I.n then
          (encD I.n k (depSt I.n k I.δ I.β I.ρ), .stay)
        else
          (encL ((Nat.unpair (x / 2)).1 + 1) (L.alg.step k (Nat.unpair (x / 2)).2 v).1,
            (L.alg.step k (Nat.unpair (x / 2)).2 v).2)
      | none =>
        (encL ((Nat.unpair (x / 2)).1 + 1) (L.alg.step k (Nat.unpair (x / 2)).2 v).1,
          (L.alg.step k (Nat.unpair (x / 2)).2 v).2)

/-- The clock half of a selection-phase number: `encL τ s / 2 = Nat.pair τ s`, so `comp`
reads the clock `τ` (first component) and the learner state `s` (second) back from the
state number. -/
theorem encL_div (τ s : ℕ) : encL τ s / 2 = Nat.pair τ s := by unfold encL; omega
/-- Selection-phase numbers are even (`encL τ s % 2 = 0`), which is how `halted` and `step`
of `comp` recognise the selection phase. -/
theorem encL_mod (τ s : ℕ) : encL τ s % 2 = 0 := by unfold encL; omega
/-- Deployment-phase numbers are odd (`encD n k s % 2 = 1`), which is how `halted` and
`step` of `comp` recognise the deployment phase and route through `decD`. -/
theorem encD_mod (n k : ℕ) (s : St n k) : encD n k s % 2 = 1 := by unfold encD; omega

/-- Decoding recovers the encoded state (`decD k (encD n k s) = some ⟨n, s⟩`), so `halted`
and `step` of `comp` on a deployment number act on the state `s` of `dyn`. -/
theorem decD_encD (n k : ℕ) (s : St n k) : decD k (encD n k s) = some ⟨n, s⟩ := by
  have h : encD n k s / 2 = Nat.pair n (Fintype.equivFin (St n k) s) := by unfold encD; omega
  unfold decD
  rw [h, Nat.unpair_pair]
  split
  · next hlt =>
    show some (⟨n, (Fintype.equivFin (St n k)).symm (Fintype.equivFin (St n k) s)⟩ :
      Σ n : ℕ, St n k) = _
    rw [Equiv.symm_apply_apply]
  · next hlt => exact absurd (Fintype.equivFin (St n k) s).isLt hlt

/-- Changing the state of every agent by `f` (`Conf.mapSt`) does not change an agent's view:
`viewOf` does not read the states (the proof is `rfl`). The simulation lemmas of this file use
the direct form `viewOf_mk`. -/
theorem viewOf_mapSt {n k : ℕ} {σ τ : Type} (f : σ → τ) (home : Fin k → ZMod n)
    (c : Conf n k σ) (i : Fin k) : viewOf home (c.mapSt f) i = viewOf home c i := rfl

/-- The same as `viewOf_mapSt` for a state function given directly: the view of
`⟨c.pos, f, c.blocked⟩` is the view of `c`. Used by `sim_learn`, `sim_switch` and `sim_dep`
to compare the runs of `comp L` with those of `L.alg` and `dyn`. -/
theorem viewOf_mk {n k : ℕ} {σ τ : Type} (f : Fin k → τ) (home : Fin k → ZMod n)
    (c : Conf n k σ) (i : Fin k) :
    viewOf home (⟨c.pos, f, c.blocked⟩ : Conf n k τ) i = viewOf home c i := rfl

/-- A selection-phase state is never halted (the clock keeps running until the switch
round), so the learner's run is not cut short by `halted`. -/
theorem comp_halted_L (L : Learner) (k τ s : ℕ) : (comp L).halted k (encL τ s) = false := by
  simp [comp, encL_mod]

/-- In the deployment phase `comp L` halts exactly when `dyn`'s state is done
(`decide (s.ph = .done)`); `sim_dep` and `run_analysis` use this stopping condition. -/
theorem comp_halted_D (L : Learner) (n k : ℕ) (s : St n k) :
    (comp L).halted k (encD n k s) = decide (s.ph = .done) := by
  simp [comp, encD_mod, decD_encD]

/-- A deployment-phase step of `comp L` is one step of `dyn`'s program `pstep`, with `n` and
`k` unchanged; this is what makes `sim_dep` a simulation of `stepD`. -/
theorem comp_step_D (L : Learner) (n k : ℕ) (s : St n k) (v : View) :
    (comp L).step k (encD n k s) v = (encD n k (pstep n k s v).1, (pstep n k s v).2) := by
  simp [comp, encD_mod, decD_encD]

/-- A selection-phase step of `comp L` is one step of the learner and advances the clock by
one, provided `τ` is not the switch round `L.Tsw I.n` of the reported ring size `I.n`
(that case is `comp_step_sw`); `sim_learn` applies this to every agent. -/
theorem comp_step_L (L : Learner) (k τ s : ℕ) (v : View)
    (h : ∀ I, L.out k s = some I → τ ≠ L.Tsw I.n) :
    (comp L).step k (encL τ s) v =
      (encL (τ + 1) (L.alg.step k s v).1, (L.alg.step k s v).2) := by
  cases hI : L.out k s with
  | none => simp [comp, encL_mod, encL_div, hI]
  | some I => simp [comp, encL_mod, encL_div, hI, h I hI]

/-- At the switch round `L.Tsw I.n` the agent enters `dyn`'s decided deployment state
`depSt I.n k I.δ I.β I.ρ` and does not move; `sim_switch` applies this to every agent. -/
theorem comp_step_sw (L : Learner) (k τ s : ℕ) (v : View) (I : LInfo)
    (h : L.out k s = some I) (hτ : τ = L.Tsw I.n) :
    (comp L).step k (encL τ s) v = (encD I.n k (depSt I.n k I.δ I.β I.ρ), .stay) := by
  simp [comp, encL_mod, encL_div, h, hτ]

/-- One step of `comp L` in the selection phase is one step of the learner. -/
theorem sim_learn (L : Learner) (hh : ∀ k s, L.alg.halted k s = false) (n k : ℕ)
    (home : Fin k → ZMod n) (miss : Option (ZMod n)) (τ : ℕ)
    (c : Conf n k ℕ) (hout : ∀ i I, L.out k (c.st i) = some I → τ ≠ L.Tsw I.n) :
    (c.mapSt (encL τ)).nextN (comp L) .undirected n k home (fun _ => true) miss =
      (c.nextN L.alg .undirected n k home (fun _ => true) miss).mapSt (encL (τ + 1)) := by
  have hs : ∀ i, (comp L).step k (encL τ (c.st i)) (viewOf home c i) =
      (encL (τ + 1) (L.alg.step k (c.st i) (viewOf home c i)).1,
        (L.alg.step k (c.st i) (viewOf home c i)).2) := fun i =>
    comp_step_L L k τ _ _ (hout i)
  unfold Conf.nextN Conf.mapSt
  dsimp only
  congr 1 <;> funext i
  · show (if true && !(comp L).halted k (encL τ (c.st i)) then _ else _) = _
    simp only [comp_halted_L, hh, viewOf_mk, hs i]
  · show (if true && !(comp L).halted k (encL τ (c.st i)) then _ else _) = _
    simp only [comp_halted_L, hh, viewOf_mk, hs i]; simp
  · show (if true && !(comp L).halted k (encL τ (c.st i)) then _ else _) = _
    simp only [comp_halted_L, hh, viewOf_mk, hs i]

/-- The switch round. -/
theorem sim_switch (L : Learner) (n k : ℕ) (home : Fin k → ZMod n) (miss : Option (ZMod n))
    (τ : ℕ) (c : Conf n k ℕ) (I : Fin k → LInfo) (hI : ∀ i, L.out k (c.st i) = some (I i))
    (hn : ∀ i, (I i).n = n) (hτ : τ = L.Tsw n) :
    (c.mapSt (encL τ)).nextN (comp L) .undirected n k home (fun _ => true) miss =
      ⟨c.pos, fun i => encD n k (depSt n k (I i).δ (I i).β (I i).ρ), fun _ => false⟩ := by
  have hs : ∀ i, (comp L).step k (encL τ (c.st i)) (viewOf home c i) =
      (encD n k (depSt n k (I i).δ (I i).β (I i).ρ), .stay) := by
    intro i
    rw [comp_step_sw L k τ _ _ (I i) (hI i) (by rw [hn i]; exact hτ), hn i]
  unfold Conf.nextN Conf.mapSt
  dsimp only
  congr 1 <;> funext i
  · show (if true && !(comp L).halted k (encL τ (c.st i)) then _ else _) = _
    simp only [comp_halted_L, viewOf_mk, hs i]; rfl
  · show (if true && !(comp L).halted k (encL τ (c.st i)) then _ else _) = _
    simp only [comp_halted_L, viewOf_mk, hs i]; simp
  · show (if true && !(comp L).halted k (encL τ (c.st i)) then _ else _) = _
    simp only [comp_halted_L, viewOf_mk, hs i]; simp

/-- One step of `comp L` in the deployment phase is one step of `stepD`. -/
theorem sim_dep (L : Learner) (n k : ℕ) (home : Fin k → ZMod n) (miss : Option (ZMod n))
    (c : Conf n k (St n k)) :
    (c.mapSt (encD n k)).nextN (comp L) .undirected n k home (fun _ => true) miss =
      (stepD n k home miss c).mapSt (encD n k) := by
  unfold Conf.nextN Conf.mapSt stepD
  dsimp only
  congr 1 <;> funext i
  · show (if true && !(comp L).halted k (encD n k (c.st i)) then _ else _) = _
    simp only [comp_halted_D, viewOf_mk, comp_step_D]
    by_cases h : (c.st i).ph = .done <;> simp [h]
  · show (if true && !(comp L).halted k (encD n k (c.st i)) then _ else _) = _
    simp only [comp_halted_D, viewOf_mk, comp_step_D]
    by_cases h : (c.st i).ph = .done <;> simp [h]
  · show (if true && !(comp L).halted k (encD n k (c.st i)) then _ else _) = _
    simp only [comp_halted_D, viewOf_mk, comp_step_D]
    by_cases h : (c.st i).ph = .done <;> simp [h]

/-- The deployment-phase configurations, iterated by `stepD`. -/
noncomputable def iterD (n k : ℕ) (home : Fin k → ZMod n) (e : ℕ → Option (ZMod n))
    (c0 : Conf n k (St n k)) : ℕ → Conf n k (St n k)
  | 0 => c0
  | u + 1 => stepD n k home (e u) (iterD n k home e c0 u)

/-- The adversary of the learner inside a run of `comp L`: the adversary `adv` of `comp L`
read on the learner's configurations `c.mapSt (encL t)`; `run_analysis` uses it to write the
selection phase of `comp L` as a run of `L.alg`. -/
def advL {n k : ℕ} (adv : KAdversary n k) : KAdversary n k :=
  fun t c => adv t (c.mapSt (encL t))

/-- Every adversary is valid under `axes_dynamic_ring_almost` (`AdvOkN` imposes no
constraint); `run_analysis` uses this to apply `LearnerOk` to the induced adversary
`advL adv`. -/
theorem advOk_dyn {n k : ℕ} (adv : KAdversary n k) : AdvOkN axes_dynamic_ring_almost adv := by
  intro h; cases h

/-- **The run of `comp L`**: the learner's run up to the switch round, then a run of `stepD`;
done after `Tsw n + 1 + (Tend n k - 3n)` steps, with the learner's moves plus `16kn + 16`. -/
theorem run_analysis (L : Learner) (C : ℕ) (hL : LearnerOk L C) (w : UInstance)
    (hw : InstanceOk w) (hk : 4 ≤ w.k) (sch : USchedule w.k) (adv : KAdversary w.n w.k)
    (hs : SchedOk axes_dynamic_ring_almost sch) :
    (∀ t ≤ L.Tsw w.n, runN (comp L) axes_dynamic_ring_almost.direction w sch adv t =
      (runN L.alg axes_dynamic_ring_almost.direction w sch (advL adv) t).mapSt (encL t)) ∧
    (∀ u, ∃ c : Conf w.n w.k (St w.n w.k),
      runN (comp L) axes_dynamic_ring_almost.direction w sch adv (L.Tsw w.n + 1 + u) =
        c.mapSt (encD w.n w.k)) ∧
    (∀ t, L.Tsw w.n + 1 + (Tend w.n w.k - 3 * w.n) ≤ t →
      DoneN axes_dynamic_ring_almost (comp L) w
        (runN (comp L) axes_dynamic_ring_almost.direction w sch adv t)) ∧
    (∀ t, movesByN (comp L) axes_dynamic_ring_almost.direction w sch adv t ≤
      C * w.n ^ 2 + C + (16 * (w.k * w.n) + 16)) := by
  obtain ⟨hh, -, hrest⟩ := hL
  obtain ⟨-, -, hrun⟩ := hrest w hw hk
  have hsync : ∀ t i, sch t i = true := hs
  have hsch : ∀ t, sch t = fun _ => true := fun t => funext (hsync t)
  obtain ⟨hm, hsound, I, hI1, hI2, hI3, hI4, hI5⟩ := hrun sch (advL adv) hs (advOk_dyn _)
  obtain ⟨hn3, -, hkn, -⟩ := hw
  set T := L.Tsw w.n with hT
  set R := runN (comp L) axes_dynamic_ring_almost.direction w sch adv with hR
  set Lr := runN L.alg axes_dynamic_ring_almost.direction w sch (advL adv) with hLr
  have sim1 : ∀ t ≤ T, R t = (Lr t).mapSt (encL t) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      show (R t).nextN (comp L) .undirected w.n w.k w.start (sch t) (adv t (R t)) =
        ((Lr t).nextN L.alg .undirected w.n w.k w.start (sch t)
          (advL adv t (Lr t))).mapSt (encL (t + 1))
      rw [h1, hsch t]
      exact sim_learn L hh w.n w.k w.start _ t (Lr t) fun i J hJ => by
        rw [hsound t (by omega) i J hJ]; omega
  have hIn : ∀ i, (I i).n = w.n := fun i => hsound T le_rfl i (I i) (hI1 i)
  have hsw : R (T + 1) = ⟨(Lr T).pos,
      fun i => encD w.n w.k (depSt w.n w.k (I i).δ (I i).β (I i).ρ), fun _ => false⟩ := by
    show (R T).nextN (comp L) .undirected w.n w.k w.start (sch T) (adv T (R T)) = _
    rw [sim1 T le_rfl, hsch T]
    exact sim_switch L w.n w.k w.start _ T (Lr T) I hI1 hIn rfl
  set e : ℕ → Option (ZMod w.n) := fun u => adv (T + 1 + u) (R (T + 1 + u)) with he
  set c := iterD w.n w.k w.start e
    ⟨(Lr T).pos, fun i => depSt w.n w.k (I i).δ (I i).β (I i).ρ, fun _ => false⟩ with hc
  have sim2 : ∀ u, R (T + 1 + u) = (c u).mapSt (encD w.n w.k) := by
    intro u
    induction u with
    | zero => exact hsw
    | succ u ih =>
      show (R (T + 1 + u)).nextN (comp L) .undirected w.n w.k w.start (sch (T + 1 + u)) (e u) = _
      rw [hsch, ih]
      exact sim_dep L w.n w.k w.start (e u) (c u)
  obtain ⟨hdone, hmov⟩ := deploy_generic hn3 (by omega) hkn w.start e c (fun u => rfl)
    (fun i => (I i).δ) (fun i => (I i).β) (fun i => (I i).ρ) hI3 (fun i => rfl)
    (fun i => by show (Lr T).pos i = _; rw [hI2 i]; ring) hI4 hI5
  refine ⟨sim1, fun u => ⟨c u, sim2 u⟩, fun t ht => ?_, fun t => ?_⟩
  · obtain ⟨u, rfl⟩ : ∃ u, t = T + 1 + u := ⟨t - (T + 1), by omega⟩
    have hd := hdone u (by omega)
    refine ⟨?_, fun i => ?_⟩
    · rw [sim2 u]; exact hd.1
    · rw [sim2 u]
      show (comp L).halted w.k (encD w.n w.k ((c u).st i)) = true
      rw [comp_halted_D]; simp [hd.2 i]
  · let f : ℕ → ℕ := fun s => ∑ i : Fin w.k, if (R (s + 1)).pos i = (R s).pos i then 0 else 1
    show ∑ s ∈ Finset.range t, f s ≤ _
    have h1 : ∑ s ∈ Finset.range T, f s ≤ C * w.n ^ 2 + C := by
      refine le_trans (le_of_eq ?_) hm
      unfold movesByN
      apply Finset.sum_congr rfl
      intro s hs
      have hs' := Finset.mem_range.mp hs
      show (∑ i : Fin w.k, if (R (s + 1)).pos i = (R s).pos i then 0 else 1) = _
      rw [sim1 (s + 1) (by omega), sim1 s (by omega)]
      rfl
    have h2 : f T = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hsw, sim1 T le_rfl]
      simp [Conf.mapSt]
    have h3 : ∑ x ∈ Finset.range t, f (T + 1 + x) ≤ 16 * (w.k * w.n) + 16 := by
      refine le_trans (le_of_eq ?_) (hmov t)
      apply Finset.sum_congr rfl
      intro x _
      show (∑ i : Fin w.k, if (R (T + 1 + x + 1)).pos i = (R (T + 1 + x)).pos i then 0 else 1) = _
      rw [show T + 1 + x + 1 = T + 1 + (x + 1) by omega, sim2, sim2]
      rfl
    calc ∑ s ∈ Finset.range t, f s ≤ ∑ s ∈ Finset.range (T + 1 + t), f s :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      _ = ∑ s ∈ Finset.range T, f s + f T + ∑ x ∈ Finset.range t, f (T + 1 + x) := by
          rw [Finset.sum_range_add, Finset.sum_range_succ]
      _ ≤ C * w.n ^ 2 + C + (16 * (w.k * w.n) + 16) := by omega

/-- The time arithmetic of the composition: with switch time `T ≤ C n² + C` and `s ≤ k ≤ n`,
the total time `T + 1 + (6n + 1 + s·n - 3n)` (the switch time `T + 1` plus the
deployment time `6n + 1 + s·n - 3n`, i.e. `Tend n k - 3n` in `compose_solver`) is at most `(2C + 40) n² + (2C + 40)`; used for `TimeBoundN`
in `compose_solver`. -/
theorem time_arith (C n k T s : ℕ) (hT : T ≤ C * n ^ 2 + C) (hs : s ≤ k) (hkn : k ≤ n) :
    T + 1 + (6 * n + 1 + s * n - 3 * n) ≤ (2 * C + 40) * n ^ 2 + (2 * C + 40) := by
  have h1 : s * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n (hs.trans hkn)
  have h2 : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
  have h3 : (2 * C + 40) * n ^ 2 = 2 * (C * n ^ 2) + 40 * n ^ 2 := by ring
  rw [h3]
  generalize C * n ^ 2 = P at *
  generalize n ^ 2 = N at *
  omega

/-- The move arithmetic of the composition: the learner's `C n² + C` moves plus the
deployment phase's `16kn + 16` (`deploy_generic`) is at most `(2C + 40) n² + (2C + 40)` when
`k ≤ n`; used for `MoveBoundN` in `compose_solver`. -/
theorem moves_arith (C n k : ℕ) (hkn : k ≤ n) :
    C * n ^ 2 + C + (16 * (k * n) + 16) ≤ (2 * C + 40) * n ^ 2 + (2 * C + 40) := by
  have h1 : k * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n hkn
  have h3 : (2 * C + 40) * n ^ 2 = 2 * (C * n ^ 2) + 40 * n ^ 2 := by ring
  rw [h3]
  generalize C * n ^ 2 = P at *
  generalize n ^ 2 = N at *
  generalize k * n = M at *
  omega

/-- The state-count arithmetic of the composition: `(T + 1)·a + b` is at most
`2^((2C + 40)·(k log₂ n) + (2C + 40))`, given `1 ≤ k`, `T ≤ C n² + C`, at most `2^(C·(k log₂ n) + C)`
selection states `a` and `clog 2 b ≤ 13·(k log₂ n) + 13` deployment states `b` (`dyn_bits_le`);
used for `UsedStatesN` in `compose_solver`. -/
theorem states_arith (C n k T a b : ℕ) (hk : 1 ≤ k) (hT : T ≤ C * n ^ 2 + C)
    (ha : a ≤ 2 ^ (C * (k * Nat.log2 n) + C)) (hb : Nat.clog 2 b ≤ 13 * (k * Nat.log2 n) + 13) :
    (T + 1) * a + b ≤ 2 ^ ((2 * C + 40) * (k * Nat.log2 n) + (2 * C + 40)) := by
  set L := k * Nat.log2 n with hL
  have hlog : Nat.log2 n ≤ L := Nat.le_mul_of_pos_left _ hk
  have hn : n ≤ 2 ^ (L + 1) :=
    (Nat.lt_log2_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hn2 : n ^ 2 ≤ 2 ^ (2 * L + 2) := by
    calc n ^ 2 ≤ (2 ^ (L + 1)) ^ 2 := Nat.pow_le_pow_left hn 2
      _ = 2 ^ (2 * L + 2) := by rw [← pow_mul]; ring_nf
  have hC : C + 1 ≤ 2 ^ (C + 1) := Nat.lt_two_pow_self.le
  have hT1 : T + 1 ≤ 2 ^ (C + 1) * 2 ^ (2 * L + 3) := by
    have h4 : n ^ 2 + 1 ≤ 2 ^ (2 * L + 3) := by
      have : 2 ^ (2 * L + 3) = 2 * 2 ^ (2 * L + 2) := by ring
      have h5 : 1 ≤ 2 ^ (2 * L + 2) := Nat.one_le_two_pow
      omega
    calc T + 1 ≤ (C + 1) * (n ^ 2 + 1) := by nlinarith
      _ ≤ 2 ^ (C + 1) * 2 ^ (2 * L + 3) := Nat.mul_le_mul hC h4
  have hA : (T + 1) * a ≤ 2 ^ (C * L + 15 * L + 2 * C + 17) := by
    calc (T + 1) * a ≤ 2 ^ (C + 1) * 2 ^ (2 * L + 3) * 2 ^ (C * L + C) := Nat.mul_le_mul hT1 ha
      _ = 2 ^ (C * L + 2 * L + 2 * C + 4) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB : b ≤ 2 ^ (C * L + 15 * L + 2 * C + 17) :=
    (Nat.le_pow_clog (by norm_num) b).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h6 : (2 * C + 40) * L + (2 * C + 40) = 2 * (C * L) + 40 * L + 2 * C + 40 := by ring
  calc (T + 1) * a + b ≤ 2 ^ (C * L + 15 * L + 2 * C + 17) * 2 := by omega
    _ = 2 ^ (C * L + 15 * L + 2 * C + 17 + 1) := (pow_succ 2 _).symm
    _ ≤ _ := by rw [h6]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Composition** (proof of Theorem 5, p. 15): a learner followed by `dyn`'s deployment
phase solves almost uniform deployment with the bounds of Theorem 5. -/
theorem compose_solver (L : Learner) (C : ℕ) (hL : LearnerOk L C) :
    ∃ C' : ℕ, ∀ w : UInstance, InstanceOk w → 4 ≤ w.k →
      USolvesN axes_dynamic_ring_almost (comp L) w ∧
      OccursFinite axes_dynamic_ring_almost (comp L) w ∧
      usedStatesN axes_dynamic_ring_almost (comp L) w ≤ 2 ^ (C' * (w.k * Nat.log2 w.n) + C') ∧
      TimeBoundN axes_dynamic_ring_almost (comp L) w (C' * w.n ^ 2 + C') ∧
      MoveBoundN axes_dynamic_ring_almost (comp L) w (C' * w.n ^ 2 + C') := by
  refine ⟨2 * C + 40, fun w hw hk => ?_⟩
  have key := fun sch adv hs => run_analysis L C hL w hw hk sch adv hs
  have hTsw := hL.2.1 w.n
  obtain ⟨hOccFin, hOccCard, -⟩ := hL.2.2 w hw hk
  obtain ⟨hn3, hk1, hkn, hinj⟩ := hw
  have hnk : nSub w.k ≤ w.k := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hTend : Tend w.n w.k - 3 * w.n = 6 * w.n + 1 + nSub w.k * w.n - 3 * w.n := rfl
  set T := L.Tsw w.n with hT
  set A : Set ℕ := (fun p : ℕ × ℕ => encL p.1 p.2) ''
    (((Finset.range (T + 1) : Finset ℕ) : Set ℕ) ×ˢ {s | OccursBy L.alg w T s}) with hA
  set B : Set ℕ := Set.range (encD w.n w.k) with hB
  have hsub : {s | OccursN axes_dynamic_ring_almost (comp L) w s} ⊆ A ∪ B := by
    rintro s ⟨sch, adv, hs, -, t, i, rfl⟩
    obtain ⟨h1, h2, -, -⟩ := key sch adv hs
    by_cases ht : t ≤ T
    · left
      refine ⟨(t, (runN L.alg axes_dynamic_ring_almost.direction w sch (advL adv) t).st i),
        ⟨Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
          ⟨sch, advL adv, hs, advOk_dyn _, t, ht, i, rfl⟩⟩, ?_⟩
      rw [h1 t ht]; rfl
    · right
      obtain ⟨u, rfl⟩ : ∃ u, t = T + 1 + u := ⟨t - (T + 1), by omega⟩
      obtain ⟨c, hc⟩ := h2 u
      exact ⟨c.st i, by rw [hc]; rfl⟩
  have hfin : (A ∪ B).Finite :=
    (((Finset.range (T + 1)).finite_toSet.prod hOccFin).image _).union (Set.finite_range _)
  refine ⟨⟨⟨hn3, hk1, hkn, hinj⟩, fun sch adv hs _ => ⟨_, (key sch adv hs).2.2.1 _ le_rfl⟩⟩,
    hfin.subset hsub, ?_, ?_, ?_⟩
  · have hAc : A.ncard ≤ (T + 1) * {s | OccursBy L.alg w T s}.ncard := by
      calc A.ncard ≤ (((Finset.range (T + 1) : Finset ℕ) : Set ℕ) ×ˢ
            {s | OccursBy L.alg w T s}).ncard :=
            Set.ncard_image_le ((Finset.range (T + 1)).finite_toSet.prod hOccFin)
        _ = (T + 1) * {s | OccursBy L.alg w T s}.ncard := by
            rw [Set.ncard_prod, Set.ncard_coe_finset, Finset.card_range]
    have hBc : B.ncard ≤ Fintype.card (St w.n w.k) := by
      rw [hB, ← Set.image_univ]
      calc _ ≤ (Set.univ : Set (St w.n w.k)).ncard := Set.ncard_image_le Set.finite_univ
        _ = Fintype.card (St w.n w.k) := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    have hbits := dyn_bits_le w.n w.k hn3 hk1 hkn
    calc usedStatesN axes_dynamic_ring_almost (comp L) w
        ≤ (A ∪ B).ncard := Set.ncard_le_ncard hsub hfin
      _ ≤ A.ncard + B.ncard := Set.ncard_union_le A B
      _ ≤ (T + 1) * {s | OccursBy L.alg w T s}.ncard + Fintype.card (St w.n w.k) :=
          Nat.add_le_add hAc hBc
      _ ≤ _ := states_arith C w.n w.k T _ _ hk1 hTsw hOccCard hbits
  · intro sch adv hs _ t ht
    apply (key sch adv hs).2.2.1
    have h1 := le_of_roundsBy hk1 sch _ t ht
    have h2 := time_arith C w.n w.k T (nSub w.k) hTsw hnk hkn
    rw [hTend]; omega
  · intro sch adv hs _ t
    exact ((key sch adv hs).2.2.2 t).trans (moves_arith C w.n w.k hkn)


end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Compose
