module

public import MobilityMatters.Survey.ScatteringAmoebots.Models.Silbot
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformGeometry
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformIsolated
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformInteracting

@[expose] public section

/-!
# Certificate: the uniform SILBOT candidate scatters every 3-particle start (hub #3147)

Decides #2005 (parent #948) over the routed `model_silbot` (committed expansion, stale views,
fixed per-particle frames). Since `uniformCandidate_solves` holds, the fixed-frame model admits a
uniform non-reversing program that scatters three particles, against Navarra2025Scattering
Thm 4 (p. 5): a model-fidelity finding.

| Source | Lean | Status |
| --- | --- | --- |
| an admissible run exists (round robin) | `roundRobin_admissible` | PROVED |
| #2017 candidate scatters every admitted 3-particle start | `uniformCandidate_solves` | PROVED (via subtasks #3149 `isolated_pair_scatters`, #3150 `interacting_scatters`, #3148 `calm_success`, all sorry-free) |
| Navarra2025Scattering Thm 4 (p. 5) over `model_silbot`, uniform non-reversing case | `uniformCandidate_refutes` | PROVED (the row statement is refuted over `model_silbot`: model-fidelity finding) |

The case split: either some adjacent pair has the third particle at distance at least 3 from
both its ends (isolated pair), or every adjacent pair has it within distance 2 (interacting).
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining
open MobilityMatters.Formalization MobilityMatters.Assemble.Matter
open MobilityMatters.Survey.ScatteringAmoebots.Models

/-- Round-robin activation: particle `(t / 2) % n` looks at even `t` and moves at odd `t`. -/
def roundRobin (n : ℕ) (hn : 0 < n) : Silbot.Run (Fin n) :=
  ⟨fun t => if t % 2 = 0 then .look ⟨(t / 2) % n, Nat.mod_lt _ hn⟩
    else .move ⟨(t / 2) % n, Nat.mod_lt _ hn⟩, fun _ => ⟨0, false⟩⟩

/-- At every even time `2 * k`, the `roundRobin n hn` run has no pending move: its `pending` component is `fun _ => none`. The hypotheses `hn : 0 < n` (so the index `(t / 2) % n` is a valid element of `Fin n`), the program `P`, the sensing `sig`, and the initial shapes `init` are otherwise arbitrary; the statement is proved by induction on `k`, using that each pair of steps is a `look` followed by a `move`. -/
theorem roundRobin_pending (n : ℕ) (hn : 0 < n) (P : Silbot.Program) (sig : Silbot.Sensing)
    (init : Fin n → Silbot.Shape) (k : ℕ) :
    ((roundRobin n hn).state P sig init (2 * k)).pending = fun _ => none := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e0 : (roundRobin n hn).ev (2 * k) = .look ⟨k % n, Nat.mod_lt _ hn⟩ := by
      simp [roundRobin]
    have e1 : (roundRobin n hn).ev (2 * k + 1) = .move ⟨k % n, Nat.mod_lt _ hn⟩ := by
      simp only [roundRobin]
      rw [ite_eq_right (by omega)]
      congr 2
      rw [show (2 * k + 1) / 2 = k by omega]
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Silbot.Run.state_succ, Silbot.Run.state_succ,
      e0, e1]
    simp only [Silbot.State.step, ih]
    funext x
    simp

/-- The round-robin run `roundRobin w.n hn` is an admissible run for the program `P` on the instance `w` under `Silbot.scatteringReading`. The only hypothesis is `hn : 0 < w.n`, which makes the round-robin indices elements of `Fin w.n`; `P` is arbitrary. The proof shows that even steps are `look`s and odd steps are `move`s with no pending move at the preceding even time (`roundRobin_pending`), and that every particle is looked at and moved infinitely often in the round-robin order. -/
theorem roundRobin_admissible (P : Silbot.Program) (w : MatterInstance) (hn : 0 < w.n) :
    Silbot.Admissible Silbot.scatteringReading P w (roundRobin w.n hn) := by
  refine ⟨trivial, fun t i => ?_, fun i t => ?_⟩
  · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' t
    · refine ⟨fun _ => by rw [roundRobin_pending], fun h => ?_⟩
      simp [roundRobin] at h
    · have e0 : (roundRobin w.n hn).ev (2 * k) = .look ⟨k % w.n, Nat.mod_lt _ hn⟩ := by
        simp [roundRobin]
      have e1 : (roundRobin w.n hn).ev (2 * k + 1) = .move ⟨k % w.n, Nat.mod_lt _ hn⟩ := by
        simp only [roundRobin]
        rw [ite_eq_right (by omega)]
        congr 2
        rw [show (2 * k + 1) / 2 = k by omega]
      refine ⟨fun h => (by rw [e1] at h; cases h), fun h => ?_⟩
      rw [e1] at h
      cases h
      rw [Silbot.Run.state_succ, e0]
      simp [Silbot.State.step, roundRobin_pending]
  · refine ⟨⟨2 * (w.n * t + i.val), by nlinarith [i.isLt], ?_⟩,
      ⟨2 * (w.n * t + i.val) + 1, by nlinarith [i.isLt], ?_⟩⟩
    · simp only [roundRobin]
      rw [ite_eq_left (by omega)]
      congr 1
      ext
      simp only []
      rw [show 2 * (w.n * t + i.val) / 2 = w.n * t + i.val by omega]
      simp [Nat.mod_eq_of_lt i.isLt]
    · simp only [roundRobin]
      rw [ite_eq_right (by omega)]
      congr 1
      ext
      simp only []
      rw [show (2 * (w.n * t + i.val) + 1) / 2 = w.n * t + i.val by omega]
      simp [Nat.mod_eq_of_lt i.isLt]

/-- For a three-particle instance `w` admitted by `model_silbot` for `SilbotUniformGeometry.program` (`hw`), the uniform candidate solves `w` (`model_silbot.Solves SilbotUniformGeometry.program w`). The hypothesis `hn : w.n = 3` fixes the particle count. The proof splits on whether some adjacent pair `i, j` is isolated from the third particle `k` (distance at least 3 from both ends, as expressed by `hfar`), discharging that case with `UniformCert.isolated_pair_scatters` and the remaining interacting case with `UniformCert.interacting_scatters`. In each case the argument is applied to an arbitrary run `r` with `hr` its admissibility hypothesis. -/
theorem uniformCandidate_solves (w : MatterInstance) (hn : w.n = 3)
    (hw : model_silbot.admits SilbotUniformGeometry.program w) :
    model_silbot.Solves SilbotUniformGeometry.program w := by
  refine ⟨⟨_, roundRobin_admissible _ w hw.1⟩, fun r hr => ?_⟩
  by_cases hiso : ∃ i j k : Fin w.n, i ≠ j ∧ k ≠ i ∧ k ≠ j ∧
      MobilityMatters.Matter.lattice.Adj (w.init i).head (w.init j).head ∧
      ∀ x ∈ [(w.init i).head, (w.init j).head], ¬ MobilityMatters.Matter.lattice.Adj (w.init k).head x ∧
        ∀ z, MobilityMatters.Matter.lattice.Adj (w.init k).head z → ¬ MobilityMatters.Matter.lattice.Adj z x
  · obtain ⟨i, j, k, hij, hki, hkj, hadj, hfar⟩ := hiso
    exact UniformCert.isolated_pair_scatters w hn hw i j k hij hki hkj hadj hfar r hr
  · refine UniformCert.interacting_scatters w hn hw (fun i j k hij hki hkj hadj => ?_) r hr
    by_contra hno
    refine hiso ⟨i, j, k, hij, hki, hkj, hadj, fun x hx => ⟨fun h => hno ⟨x, hx, Or.inl h⟩,
      fun z hz hzx => hno ⟨x, hx, Or.inr ⟨z, hz, hzx⟩⟩⟩⟩

/-- The universal claim that every uniform non-reversing program `P` with response function `f : ZMod 6 → ZMod 6` fails to scatter some admitted three-particle instance is false. More precisely, the statement negates the universal claim over `P` and `f`: the hypotheses on `P` and `f` are that `P` stays on the empty view, `P` expands by `f a` when its only visible contracted neighbour is at direction `a`, every `f a` is `a + 2`, `a + 3` or `a + 4`, `f` is non-reversing (`f b ≠ f a + 3`), and `f` is uniform (either `f a ≠ a + 2` for all `a`, or `f a ≠ a + 4` for all `a`); the negated conclusion is that there is an admitted three-particle instance `w` (`w.n = 3`, `model_silbot.admits P w`) with `¬ model_silbot.Solves P w`. Thus only the claim that every such program has a failing instance is refuted: the witness `SilbotUniformGeometry.program`, with response `SilbotUniformGeometry.response`, satisfies the hypotheses and has no failing instance. The proof applies the assumed universal statement to that program and response and contradicts the resulting instance with `uniformCandidate_solves`. -/
theorem uniformCandidate_refutes :
    ¬ ∀ (P : Silbot.Program) (f : ZMod 6 → ZMod 6),
      P ⟨fun _ => .empty, fun _ _ => .hidden, fun _ => false, fun _ _ => false⟩ = .stay →
      (∀ a, P ⟨fun d => if d = a then .contracted else .empty, fun _ _ => .hidden,
        fun _ => false, fun _ _ => false⟩ = .expand (f a)) →
      (∀ a, f a = a + 2 ∨ f a = a + 3 ∨ f a = a + 4) →
      (∀ a b, f b ≠ f a + 3) →
      ((∀ a, f a ≠ a + 2) ∨ ∀ a, f a ≠ a + 4) →
      ∃ w : MatterInstance, w.n = 3 ∧ model_silbot.admits P w ∧ ¬ model_silbot.Solves P w := by
  intro h
  obtain ⟨w, hn, hw, hns⟩ := h SilbotUniformGeometry.program SilbotUniformGeometry.response
    SilbotUniformGeometry.isolated SilbotUniformGeometry.oneNeighbour SilbotUniformGeometry.away
    SilbotUniformGeometry.nonReversing (Or.inl SilbotUniformGeometry.uniform)
  exact hns (uniformCandidate_solves w hn hw)

end MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining
