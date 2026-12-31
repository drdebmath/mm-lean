module

public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LProtocol
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LWalk
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LSep
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LGath

@[expose] public section

/-!
# Theorem 5 of [Shibata2022Almost], selection phase: Moves (hub task #3436 split)

For the learner `KnowsKT5LProtocol.lAlg G C` from a gathered-phase protocol with `GOk G C`:
the moves: at most one per agent per round of the walk (`≤ 3nk ≤ 3n²`), `movesG` of `G`'s run (`≤ C n² + C` by `GOk`), none after. Use the case split `KnowsKT5LWalk.walk_dichotomy` with `walk_inv`, `KnowsKT5LSep.sep_final`
and `KnowsKT5LGath.gath_run`.

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §4.1, Lemma 3, proof of Theorem 5 (pp. 12-15) | `learner_moves` | PROVED (with `D = C + 4`: rounds `< g + 1` (meeting round `g ≤ 3n`) or `< 3n + 1` (no meeting) cost at most `k ≤ n` moves each; the rounds of `G` are `movesG` of `gath_run`'s `runG`, `≤ C n² + C` by `GOk`; no move after round `Tsw - 1` / `3n + 1`) |
| helpers: moves of one round, sum bound | `stepMv`, `stepMv_le`, `stepMv_zero`, `stepMv_congr`, `sum_first_le` | PROVED |
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LMoves

open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.Models
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5Gathered
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LProtocol

/-- The moves of round `s` of a sequence of configurations `c : ℕ → Conf n k σ`: the number of
agents of `Fin k` whose position in `c (s + 1)` differs from their position in `c s`. The
per-agent state `σ` takes no part (the learner's `LSt` here, `ℕ` in the gathered phase). It is the
round term of `movesByN` and `movesG`, and `learner_moves` rewrites `movesByN … (Tsw C n)` into
`∑ s ∈ range (Tsw C n), stepMv … s` by `rfl`. -/
def stepMv {n k : ℕ} {σ : Type} (c : ℕ → Conf n k σ) (s : ℕ) : ℕ :=
  ∑ i : Fin k, if (c (s + 1)).pos i = (c s).pos i then 0 else 1

/-- **One round costs at most `k` moves**: each of the `k` agents contributes `0` or `1` to the sum
of `stepMv`. It needs neither an instance hypothesis nor a scheduler: only the number of agents
enters. In `learner_moves` it is the pointwise bound `hfk` handed to `sum_first_le` for the rounds
up to the meeting round `g` and, in the no-meeting branch, for the rounds up to `3n`. -/
theorem stepMv_le {n k : ℕ} {σ : Type} (c : ℕ → Conf n k σ) (s : ℕ) : stepMv c s ≤ k := by
  unfold stepMv
  calc (∑ i : Fin k, if (c (s + 1)).pos i = (c s).pos i then 0 else 1)
      ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> omega
    _ = k := by simp

/-- **A round in which nobody moves costs nothing** (`h : ∀ i, (c (s + 1)).pos i = (c s).pos i`,
a round with no move). `learner_moves` applies it twice: after the switch to `G` (rounds
`s ≥ Tsw C n - 1`), where the learner is done and `KnowsKT5LGath.gath_run`'s `hstay` fixes the
positions, and in the no-meeting branch to every round after `3n`, where
`KnowsKT5LSep.sep_final` supplies the frozen positions of its `.2`. -/
theorem stepMv_zero {n k : ℕ} {σ : Type} (c : ℕ → Conf n k σ) (s : ℕ)
    (h : ∀ i, (c (s + 1)).pos i = (c s).pos i) : stepMv c s = 0 := by
  unfold stepMv
  exact Finset.sum_eq_zero fun i _ => ite_eq_left_of_eq_true _ _ (eq_true (h i))

/-- **The cost of a round depends only on the positions of its two rounds**: if `c` and `c'` agree
on round `s` (`h0`) and round `s + 1` (`h1`), then `stepMv c s = stepMv c' u`. The per-agent state
types `σ` and `τ` may differ, since `stepMv` ignores the states. `learner_moves` uses it to charge
rounds `g + 1 + u` of the learner's own run `rN G C w sch adv` (positions given by
`gath_run`'s `hrun` at round `u` of `G`'s run `R = runG …`, the same agent order there) to the
round `u` of `R`, whose move bound is the `GOk` conjunct. -/
theorem stepMv_congr {n k : ℕ} {σ τ : Type} (c : ℕ → Conf n k σ) (c' : ℕ → Conf n k τ)
    (s u : ℕ) (h1 : ∀ i, (c (s + 1)).pos i = (c' (u + 1)).pos i)
    (h0 : ∀ i, (c s).pos i = (c' u).pos i) : stepMv c s = stepMv c' u := by
  unfold stepMv
  exact Finset.sum_congr rfl fun i _ => by rw [h1 i, h0 i]

/-- **A sum of `a` terms each bounded by `k` is at most `a * k`** (`hf : ∀ s, f s ≤ k`). In
`learner_moves` `f` is `stepMv` of the learner's run, bounded by `stepMv_le`, summed over the
`g + 1` rounds up to the meeting round `g ≤ 3n` of `KnowsKT5LWalk.walk_dichotomy`, and over the
`3n + 1` rounds before the switch in the no-meeting branch; combined with `k ≤ n` it gives the
`4 n²` allowance of `D = C + 4`. -/
theorem sum_first_le {k : ℕ} (f : ℕ → ℕ) (hf : ∀ s, f s ≤ k) (a : ℕ) :
    ∑ s ∈ Finset.range a, f s ≤ a * k := by
  calc ∑ s ∈ Finset.range a, f s ≤ ∑ _s ∈ Finset.range a, k := Finset.sum_le_sum fun s _ => hf s
    _ = a * k := by simp

/-- **The moves up to the switch round**: every gathered-phase protocol `G` satisfying `GOk G C`
has a constant `D` (namely `C + 4`) such that on every instance `w` with `InstanceOk w` and
`4 ≤ w.k`, every synchronous schedule (`SchedOk axes_dynamic_ring_almost sch`) and every admissible
adversary (`AdvOkN axes_dynamic_ring_almost adv`), the learner `lAlg G C` makes at most
`D * n ^ 2 + D` moves in the rounds `0, …, Tsw C n - 1` (`Tsw C n = 3n + C n² + C + 2`).

The hypotheses are those of the selection phase in the paper's setting: `4 ≤ w.k` is the `k ≥ 4`
of case (b) of Theorem 5, needed by the walk lemmas `walk_dichotomy` and `gath_run`, and
`axes_dynamic_ring_almost` is the synchronous 1-interval-connected dynamic ring. The proof writes
the moves as `∑ s < Tsw C n, stepMv … s` and splits the sum there: in the meeting branch
`walk_dichotomy` gives the meeting round `g ≤ 3n`, from round `g + 1` the run is `G`'s
(`gath_run`), so `stepMv_congr` and the move bound `C n² + C` of `GOk` charge those rounds and
`hstay` the ones after the switch; in the no-meeting branch `sep_final` freezes every position
after round `3n` and `stepMv_zero` kills that tail. The first `g + 1 ≤ 3n + 1` resp. `3n + 1`
rounds cost at most `k ≤ n` each (`stepMv_le`, `sum_first_le`), and `(3n + 1) k ≤ 4 n²` finishes.

Role: `KnowsKT5LearnerOf.learner_of_gathered` takes this `D` as its `D2` and supplies the moves
conjunct `movesByN … (Tsw w.n) ≤ C' n² + C'` of the learner's specification, with
`C' = D1 + D2 + C + 5`. -/
theorem learner_moves (G : GProto) (C : ℕ) (hG : GOk G C) : ∃ D : ℕ,
    ∀ w : UInstance, InstanceOk w → 4 ≤ w.k →
      ∀ (sch : USchedule w.k) (adv : KAdversary w.n w.k),
        SchedOk axes_dynamic_ring_almost sch → AdvOkN axes_dynamic_ring_almost adv →
        movesByN (lAlg G C) axes_dynamic_ring_almost.direction w sch adv (Tsw C w.n) ≤
          D * w.n ^ 2 + D := by
  refine ⟨C + 4, ?_⟩
  intro w hw hk sch adv hsch _
  have hsync : ∀ t i, sch t i = true := hsch
  have hkn : w.k ≤ w.n := hw.2.2.1
  have e : movesByN (lAlg G C) axes_dynamic_ring_almost.direction w sch adv (Tsw C w.n) =
      ∑ s ∈ Finset.range (Tsw C w.n), stepMv (rN G C w sch adv) s := rfl
  rw [e]
  have hfk : ∀ s, stepMv (rN G C w sch adv) s ≤ w.k := fun s => stepMv_le _ s
  have hsq : (3 * w.n + 1) * w.k ≤ 4 * w.n ^ 2 := by
    have := Nat.mul_le_mul_left (3 * w.n + 1) hkn
    nlinarith
  rcases KnowsKT5LWalk.walk_dichotomy G C w hw hk sch adv hsync with
    ⟨g, hg, hGg, hfirst⟩ | ⟨hsep, -⟩
  · obtain ⟨x, hst, -, hrun, hstay, -⟩ :=
      KnowsKT5LGath.gath_run G C hG w hw hk sch adv hsync g hg hGg hfirst
    set R := runG G w.n w.k w.start (fun u => edN G C w sch adv (g + 1 + u))
      (gStart G w.n w.k x (fun j => rkOf w j (DynamicSelection.progress (edN G C w sch adv) (w.start j) g))
        (fun j => DynamicSelection.progress (edN G C w sch adv) (w.start j) g) fun _ => false) with hR
    have hGb := (hG.1 w.n w.k w.start x _ _ (fun _ => false)
      (fun u => edN G C w sch adv (g + 1 + u)) hst).2.2
    have hle : ∀ u, stepMv (rN G C w sch adv) (g + 1 + u) ≤ stepMv R u := by
      intro u
      by_cases hu : g + 1 + u + 1 ≤ Tsw C w.n - 1
      · refine le_of_eq (stepMv_congr _ _ _ _ (fun i => ?_) (fun i => ?_))
        · exact (hrun (u + 1) hu i).1
        · exact (hrun u (by omega) i).1
      · rw [stepMv_zero _ _ (fun i => by
          rw [hstay (g + 1 + u + 1) (by omega) i, hstay (g + 1 + u) (by omega) i])]
        exact Nat.zero_le _
    have hT : Tsw C w.n = (g + 1) + (Tsw C w.n - (g + 1)) := by unfold Tsw; omega
    rw [hT, Finset.sum_range_add]
    have h1 := sum_first_le _ hfk (g + 1)
    have h2 : ∑ u ∈ Finset.range (Tsw C w.n - (g + 1)), stepMv (rN G C w sch adv) (g + 1 + u) ≤
        C * w.n ^ 2 + C :=
      (Finset.sum_le_sum fun u _ => hle u).trans (hGb (Tsw C w.n - (g + 1)))
    have h3 : (g + 1) * w.k ≤ (3 * w.n + 1) * w.k := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · have hfin := KnowsKT5LSep.sep_final G C w hw hk sch adv hsync hsep
    have hT : Tsw C w.n = (3 * w.n + 1) + (Tsw C w.n - (3 * w.n + 1)) := by unfold Tsw; omega
    rw [hT, Finset.sum_range_add]
    have h1 := sum_first_le _ hfk (3 * w.n + 1)
    have h2 : ∑ u ∈ Finset.range (Tsw C w.n - (3 * w.n + 1)),
        stepMv (rN G C w sch adv) (3 * w.n + 1 + u) = 0 :=
      Finset.sum_eq_zero fun u _ => stepMv_zero _ _ fun i => by
        rw [(hfin (3 * w.n + 1 + u + 1) (by omega) i).2, (hfin (3 * w.n + 1 + u) (by omega) i).2]
    rw [h2]
    nlinarith

end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5LMoves
