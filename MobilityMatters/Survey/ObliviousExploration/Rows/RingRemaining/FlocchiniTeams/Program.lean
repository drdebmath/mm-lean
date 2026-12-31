module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Dynamics
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpStep
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpTerm
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Towers
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Explore

@[expose] public section

/-!
# `k ≥ 17` robots explore every ring with `gcd(n, k) = 1`: the program

Part of hub task 1894 (part B of hub task 905).  [Flocchini2013Ring] Algorithmica 65(3) 2013,
Theorem 3.4 (PDF p.19, printed p.18), using the program of Section 3.  For every `17 ≤ k < n`
with `gcd(n, k) = 1`, the `k`-robot program explores every tower-free start and terminates
under fair atomic rounds with adversarial orientations and strong multiplicity detection.
The statement uses the SSYNC dynamics of `Dynamics.lean`.

`program k` in `Rules.lean` implements Set-Up (types A, B1, B2, C, D), Tower-Creation and
Exploration.  `SetUpStep.lean` and `SetUpTerm.lean` establish that a tower-free start reaches
Set-Up's final configuration.  `Towers.lean` establishes completion of Tower-Creation, and
`Explore.lean` establishes coverage and termination.  `Reading.lean` connects the robots'
views to the shared rules.

| Source | Lean | Status |
|---|---|---|
| Shifted round sequences | `step_shift`, `fair_shift` | PROVED |
| Towers and occupied nodes | `cfgOf_le_one`, `exists_of_cfgOf_pos` | PROVED |
| [Flocchini2013Ring] Theorem 3.1 | `setup_reaches_final` | PROVED in the abstract SSYNC dynamics |
| [Flocchini2013Ring] Theorem 3.4 | `exists_explorer` | PROVED in the abstract SSYNC dynamics |

`#print axioms` for `setup_reaches_final` and `exists_explorer` reports
`propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- A round sequence shifted by `s` rounds is a round sequence. -/
theorem step_shift {p : ObliviousRingProgram} {n : ℕ} {c : ℕ → Fin p.robots → ZMod n}
    (h : ∀ t, Step p n (c t) (c (t + 1))) (s : ℕ) :
    ∀ t, Step p n (c (s + t)) (c (s + t + 1)) := fun t => h (s + t)

/-- A fair sequence shifted by `s` rounds is fair. -/
theorem fair_shift {p : ObliviousRingProgram} {n : ℕ} {c : ℕ → Fin p.robots → ZMod n}
    (h : FairSeq p n c) (s : ℕ) : FairSeq p n (fun t => c (s + t)) := by
  intro i T
  obtain ⟨t, ht, b, hb⟩ := h i (s + T)
  refine ⟨t - s, by omega, b, ?_⟩
  have e1 : s + (t - s + 1) = t + 1 := by omega
  have e2 : s + (t - s) = t := by omega
  simp only [e1, e2]
  exact hb

/-- An injective placement has no tower. -/
theorem cfgOf_le_one {n k : ℕ} {c : Fin k → ZMod n} (hc : Function.Injective c) (x : ℕ) :
    cfgOf c x ≤ 1 := by
  unfold cfgOf ringCount
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact hc (ha.trans hb.symm)

/-- An occupied node holds a robot. -/
theorem exists_of_cfgOf_pos {n k : ℕ} {c : Fin k → ZMod n} {x : ℕ} (h : 0 < cfgOf c x) :
    ∃ i, c i = (x : ZMod n) := by
  unfold cfgOf ringCount at h
  obtain ⟨i, hi⟩ := Finset.card_pos.mp h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact ⟨i, hi⟩

/-- **Set-Up** ([Flocchini2013Ring] Thm 3.1): every fair sequence of rounds from a tower-free
start reaches a no-towers-final configuration. -/
theorem setup_reaches_final (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : ℕ → Fin k → ZMod n) (h0 : Function.Injective (c 0))
    (hstep : ∀ t, Step (program k) n (c t) (c (t + 1))) (hfair : FairSeq (program k) n c) :
    ∃ t, IsFinal n (cfgOf (c t)) := by
  by_contra hno
  simp only [not_exists] at hno
  have hfree : ∀ t, ∀ x < n, cfgOf (c t) x ≤ 1 := by
    intro t
    induction t with
    | zero => exact fun x _ => cfgOf_le_one h0 x
    | succ t ih => exact setup_step_towerFree n k hk hkn hc _ _ ih (hno t) (hstep t)
  exact setup_terminates n k hk hkn hc c hstep hfair fun t => ⟨hfree t, hno t⟩


/-- **[Flocchini2013Ring] Theorem 3.4**, in the abstract dynamics: for `17 ≤ k < n` with
`gcd(n, k) = 1` some program with `k` robots explores the ring of `n` nodes with stop. -/
theorem exists_explorer : ∀ n k : ℕ, 17 ≤ k → k < n → Nat.Coprime n k →
    ∃ p : ObliviousRingProgram, p.robots = k ∧ Explores p n := by
  intro n k hk hkn hc
  refine ⟨program k, rfl, ?_⟩
  intro c h0 hstep hfair
  have : NeZero n := ⟨by omega⟩
  obtain ⟨t0, hD⟩ := setup_reaches_final n k hk hkn hc c h0 hstep hfair
  obtain ⟨t1, done, hsel, hrest, hsame⟩ := towers_completed n k hk hkn hc (fun t => c (t0 + t))
    (step_shift hstep t0) (fair_shift hfair t0) hD
  have hstep2 := step_shift hstep (t0 + t1)
  have hfair2 := fair_shift hfair (t0 + t1)
  obtain ⟨hcov, T, hT⟩ := explore_completed n k hk hkn hc (fun t => c (t0 + t1 + t)) hstep2
    hfair2 (cfgOf (c t0)) done hD hsel hrest hsame
  refine ⟨fun y => ?_, t0 + t1 + T, fun t ht => ?_⟩
  · have hy : ((y.val : ℕ) : ZMod n) = y := ZMod.natCast_zmod_val y
    rcases hcov y.val (ZMod.val_lt y) with hpos | ⟨t, i, hi⟩
    · obtain ⟨i, hi⟩ := exists_of_cfgOf_pos hpos
      exact ⟨t0, i, hi.trans hy⟩
    · exact ⟨t0 + t1 + t, i, hi.trans hy⟩
  · have h1 := hT (t - (t0 + t1)) (by omega)
    have e : t0 + t1 + (t - (t0 + t1)) = t := by omega
    simp only [e] at h1
    exact h1


end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
