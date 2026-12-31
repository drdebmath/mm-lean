module

public import MobilityMatters.Techniques.GraphDFS.CoverDFSSim6

@[expose] public section

/-!
# The covering DFS, simulation (7): the round `≡ 3` is the abstract step
-/

namespace MobilityMatters.Survey.Dispersion.CoverSim

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.CoverDFS
open MobilityMatters.Survey.Dispersion.CoverAbs

variable {n D k : ℕ}

/-- The record of a settler whose node has the data `s`. -/
noncomputable def recOf (C : Ctx n D k) (x : Fin n) (s : SD D) (c : ℕ) : St :=
  { clk := c, set := true, par := oN s.par, ps := oN s.ps, lc := oN s.lc, cov := oN s.cov,
    lcu := oN s.lcu, pu := s.cov.map (fun q => (C.G.rev x q).val), stp := s.stp }

/-- **The record `setRec` rebuilt through `recOf`.**

For the settler of node `x` in the state `σ`, with clock `c`, last child `l` (an option over `Fin D`)
and stop flag `b`, the record `setRec C σ x c l b` is definitionally equal to `recOf C x s' c`, where
`s'` is the settler data of `x` with its `lcu` replaced by `l` and its `stp` replaced by `b`.

* `C`: the context of the cycle (graph, labeling, root).
* `σ`: the state at the start of the cycle.
* `x`: the node of the settler.
* `c`: an arbitrary natural number, stored unchanged as the clock `clk` of the record (no reduction).
* `l`: the new last child port, replacing `(σ.sd x).lcu`.
* `b`: the new stop flag, replacing `(σ.sd x).stp`.

Both sides build the settler record from the same fields: `par`, `ps`, `lc`, `cov`, `lcu` and `stp`
of the (possibly modified) settler data, converted with `oN` where `recOf` does so, and the clock `c`.
The field `pu` is not stored in the settler data: `recOf` computes it by mapping the reverse ports
`C.G.rev x` over `cov`. The equality holds by `rfl`. -/
theorem setRec_eq (C : Ctx n D k) (σ : LS n D k) (x : Fin n) (c : ℕ) (l : Option (Fin D))
    (b : Bool) : setRec C σ x c l b = recOf C x { σ.sd x with lcu := l, stp := b } c := rfl

section r3
variable (C : Ctx n D k) (σ : LS n D k)

/-- The fact a forward move needs of a port of the batch. -/
theorem minU_mem {q : Fin D} (hq : CoverAbs.minU C σ = some q) : q ∈ U C σ := by
  unfold CoverAbs.minU at hq
  split_ifs at hq with h
  · cases hq; exact Finset.min'_mem _ _

/-- **The settler's record after the decision.** -/
theorem out_set (hI : SInv C σ) {i : Fin k} {x : Fin n} (hh : σ.home i = some x) :
    (out C (posR C σ 3) (recR C σ 3) i).2 = .stay ∧
    (out C (posR C σ 3) (recR C σ 3) i).1 = recOf C x
      (match (if x = σ.head ∧ 0 < σ.F ∧ σ.mode = .scan then CoverAbs.minU C σ else none) with
        | some q => sdFwd ((pre C σ).sd x) q
        | none => (pre C σ).sd x) 0 := by
  unfold out
  rw [rule_set (set_recR_set C σ hh 3), recR3_set C σ hh, setRule_clk _ 3 rfl]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, posR3_set C σ hh]
  have hfw := fwdOf_set C σ hI hh
  refine ⟨trivial, ?_⟩
  rw [hfw]
  by_cases hc : x = σ.head ∧ 0 < σ.F ∧ σ.mode = .scan
  · rw [if_pos hc, if_pos hc]
    rcases hm : CoverAbs.minU C σ with _ | q
    · simp [setRec, recOf, tick]
    · simp only [Option.map_some]
      rcases hcv : (σ.sd x).cov with _ | q'
      · simp [setRec, recOf, tick, hcv, sdFwd, oN, arrN_val]
      · simp [setRec, recOf, tick, hcv, sdFwd, oN]
  · rw [if_neg hc, if_neg hc]
    simp [setRec, recOf, tick]

/-- The homes of the settled agents do not change. -/
theorem step_home_some {i : Fin k} {x : Fin n} (hh : σ.home i = some x) :
    (step C σ).home i = some x := by
  have key : ∀ (a0 : Fin k) (y : Fin n), minFree C σ = some a0 →
      Function.update σ.home a0 (some y) i = some x := by
    intro a0 y ha
    have := (minFree_spec ha).1
    rw [Function.update_of_ne (by rintro rfl; rw [hh] at this; cases this)]; exact hh
  unfold step
  rcases σ.mode with _ | _ | _
  · unfold stepScan
    rcases CoverAbs.minU C σ with _ | q
    · dsimp only
      split_ifs
      · rcases upPort σ with _ | b
        · exact hh
        · exact hh
      · exact hh
    · show (if First σ then σ.home else _) i = _
      split_ifs
      · exact hh
      · rcases ha : minFree C σ with _ | a0
        · exact hh
        · exact key a0 _ ha
  all_goals
    unfold stepTour
    rcases eff σ with _ | q
    · show (if Fills σ then _ else σ.home) i = _
      split_ifs
      · rcases ha : minFree C σ with _ | a0
        · exact hh
        · exact key a0 _ ha
      · exact hh
    · exact hh

end r3

end MobilityMatters.Survey.Dispersion.CoverSim
