module

public import MobilityMatters.Assemble.UniformDeployment.KnowsKStates
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GSound
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GComplete
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GMoves

@[expose] public section

/-!
# Theorem 5 of [Shibata2022Almost]: agents gathered on one node learn `n`

Subtask of hub task #3414 (the selection phase of Theorem 5, agents know `k` only,
`k ≥ 4`, synchronous 1-interval connected ring with chirality and strong multiplicity
detection).

This is case (b) of the selection phase ([Shibata2022Almost] §4.1, Algorithms 4-6, Lemma 3 and
the proof of Theorem 5, pp. 12-15): all `k` agents are on one node `x` (they saw it in the same
round), with distinct ranks `rk i < k`; agent `i` also knows how many clockwise moves `m i` it
made from its home to `x`. A **gathered-phase protocol** `G` is a program on `ℕ` states
(started from `G.init k (rk i) (m i)`) with a read-out `G.out` of the ring size it has learned.
`GOk G C` says: on every such gathered start, against every sequence of missing edges,

* `G.out` never reports a wrong ring size;
* from round `C n² + C` (counted from the gathering) every agent reports `n`;
* the agents make at most `C n² + C` moves in all, at every round;
* by round `T`, at most `(T + 1) ^ C * 2 ^ (C k log₂ n + C)` states occur (over all gathered
  starts and missing-edge sequences with the same tokens).

The adversary of the model chooses the missing edge from the step and the configuration; `G`
is deterministic, so a missing-edge sequence `e` (the edges of one run) is the same thing.

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §4.1, Algorithms 4-6 (own variant, `KnowsKT5GProtocol`) | `gP` | DEFINED |
| [Shibata2022Almost] §4.1, Algorithms 4-6, Lemma 3, proof of Theorem 5 (pp. 12-15) | `gathered_exists` | PROVED |

`gathered_exists` takes `G := gP` and `C := 60`: soundness is `protocol_sound`; every agent
reports `n` from round `16 n² + 40 n + 19 ≤ 60 n² + 60` (`protocol_complete` with soundness);
the moves are `protocol_moves`; the states are `protocol_count`.
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Gathered

open MobilityMatters.Assemble.UniformDeployment

/-- A **gathered-phase protocol**: the initial state (from `k`, the rank and the clockwise moves
made from the home to the gathering node), the program (from `k`, the state and the view), and
the read-out of the learned ring size. -/
structure GProto where
  init : ℕ → ℕ → ℕ → ℕ
  step : ℕ → ℕ → View → ℕ × Move
  out : ℕ → ℕ → Option ℕ

/-- The program as a knows-`k` algorithm that never halts. -/
def GProto.toK (G : GProto) : KAlgorithm := ⟨fun _ => 0, fun _ _ => false, G.step⟩

/-- The synchronous run of `G` from the configuration `c0`, tokens on `home`, the edge `e t`
missing in step `t`. -/
def runG (G : GProto) (n k : ℕ) (home : Fin k → ZMod n) (e : ℕ → Option (ZMod n))
    (c0 : Conf n k ℕ) : ℕ → Conf n k ℕ
  | 0 => c0
  | t + 1 => (runG G n k home e c0 t).nextN G.toK .undirected n k home (fun _ => true) (e t)

/-- The gathered start: every agent on `x`, agent `i` in `G.init k (rk i) (m i)`, blocked
flags `bl` (left over from the previous phase). -/
def gStart (G : GProto) (n k : ℕ) (x : ZMod n) (rk m : Fin k → ℕ) (bl : Fin k → Bool) :
    Conf n k ℕ :=
  ⟨fun _ => x, fun i => G.init k (rk i) (m i), bl⟩

/-- The moves of a sequence of configurations by step `t` (as `movesByN`). -/
def movesG {n k : ℕ} (c : ℕ → Conf n k ℕ) (t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range t, ∑ i : Fin k, if (c (s + 1)).pos i = (c s).pos i then 0 else 1

/-- A well-formed gathered start: `n ≥ 3`, `4 ≤ k ≤ n`, tokens on distinct homes, distinct ranks
below `k`, and `m i` clockwise moves (at most `3n`) lead from the home of `i` to `x`. -/
def GStartOk (n k : ℕ) (home : Fin k → ZMod n) (x : ZMod n) (rk m : Fin k → ℕ) : Prop :=
  3 ≤ n ∧ 4 ≤ k ∧ k ≤ n ∧ Function.Injective home ∧ Function.Injective rk ∧
    (∀ i, rk i < k) ∧ (∀ i, home i + (m i : ZMod n) = x) ∧ ∀ i, m i ≤ 3 * n

/-- **The specification of a gathered-phase protocol** with the constant `C`. -/
def GOk (G : GProto) (C : ℕ) : Prop :=
  (∀ (n k : ℕ) (home : Fin k → ZMod n) (x : ZMod n) (rk m : Fin k → ℕ) (bl : Fin k → Bool)
      (e : ℕ → Option (ZMod n)), GStartOk n k home x rk m →
    (∀ t i v, G.out k ((runG G n k home e (gStart G n k x rk m bl) t).st i) = some v →
      v = n) ∧
    (∀ t, C * n ^ 2 + C ≤ t → ∀ i,
      G.out k ((runG G n k home e (gStart G n k x rk m bl) t).st i) = some n) ∧
    ∀ t, movesG (runG G n k home e (gStart G n k x rk m bl)) t ≤ C * n ^ 2 + C) ∧
  ∀ (n k : ℕ) (home : Fin k → ZMod n) (T : ℕ), ∃ S : Finset ℕ,
    S.card ≤ (T + 1) ^ C * 2 ^ (C * (k * Nat.log2 n) + C) ∧
    ∀ (x : ZMod n) (rk m : Fin k → ℕ) (bl : Fin k → Bool) (e : ℕ → Option (ZMod n)),
      GStartOk n k home x rk m → ∀ t ≤ T, ∀ i,
        (runG G n k home e (gStart G n k x rk m bl) t).st i ∈ S

/-- The gathered-phase protocol `KnowsKT5GProtocol` as a `GProto`. -/
def gP : GProto :=
  ⟨KnowsKT5GProtocol.pInit, KnowsKT5GProtocol.pStep, KnowsKT5GProtocol.pOut⟩

/-- The run `runG gP` from the gathered start is a run in the sense of `KnowsKT5GProtocol`. -/
theorem gP_isRun (n k : ℕ) (home : Fin k → ZMod n) (x : ZMod n) (rk m : Fin k → ℕ)
    (bl : Fin k → Bool) (e : ℕ → Option (ZMod n)) :
    KnowsKT5GProtocol.IsRun n k home x rk m bl e (runG gP n k home e (gStart gP n k x rk m bl)) :=
  ⟨by simp only [runG, gStart, gP], fun _ => rfl⟩

/-- The read-out of `gP` is `pOut` (stated pointwise: unfolding `pOut` by `whnf` is costly). -/
theorem gP_out (k s : ℕ) : gP.out k s = KnowsKT5GProtocol.pOut k s := by
  simp only [gP]

/-- **Case (b) of the selection phase of Theorem 5** ([Shibata2022Almost] §4.1, Algorithms 4-6,
Lemma 3): `k ≥ 4` agents gathered on one node with distinct ranks all learn `n` within `O(n²)`
rounds and `O(n²)` moves, with `O(k log n)` bits at polynomially many rounds. -/
theorem gathered_exists : ∃ G : GProto, ∃ C : ℕ, GOk G C := by
  refine ⟨gP, 60, ?_, ?_⟩
  · intro n k home x rk m bl e hst
    obtain ⟨h3, h4, hkn, hh, hr, hrk, -, -⟩ := hst
    have hs : KnowsKT5GProtocol.StartOk n k home rk := ⟨h3, h4, hkn, hh, hr, hrk⟩
    have hc := gP_isRun n k home x rk m bl e
    have hsound := KnowsKT5GSound.protocol_sound hs hc
    have hcompl := KnowsKT5GComplete.protocol_complete hs hc hsound
    simp only [gP_out]
    refine ⟨hsound, fun t ht i => ?_, KnowsKT5GMoves.protocol_moves hs hc hsound hcompl⟩
    have hT : 16 * n ^ 2 + 40 * n + 19 ≤ t := by nlinarith
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hcompl t hT i)
    have hvn := hsound t i v hv
    subst hvn
    exact hv
  · intro n k home T
    obtain ⟨S, hS, hmem⟩ := KnowsKT5GProtocol.protocol_count n k home T
    refine ⟨S, hS, fun x rk m bl e hst t ht i => ?_⟩
    obtain ⟨h3, h4, hkn, hh, hr, hrk, -, -⟩ := hst
    exact hmem x rk m bl e _ ⟨h3, h4, hkn, hh, hr, hrk⟩ (gP_isRun n k home x rk m bl e) t ht i

end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Gathered
