module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymUnlockedOrdFinishUni
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymUnlockedOrdFinishLock

@[expose] public section

/-!
# Five robots in ASYNC, ordinary unlocked walkers: the n = 5 finish set is the set of walker targets

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 73–75 (subtask of #1657) | `fsuo_finishSet` | PROVED (via subtasks #2251 `fsuo_fs_notUni`, #2252 `fsuo_fs_notLocked`) |

With `M = (A \ W) ∪ W.image (antiFoot A)` and `R = W.image (target A) = tentativeFinish M`:
the Uni-aperiodic branch of `finishSet5 M` fails (#2251), the Bi branch is excluded by `hguard`,
and `finishSet M = R` because the locked/unlocking override fails on `extPts M ∪ R` (#2252;
`FinishOverride M R` itself is automatic for `M.card ≤ 5`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Five robots, ASYNC, ordinary unlocked walkers (Flocchini2017Uniform, Thm 5.4.3, pp. 73–75).

Hypotheses: `h` is a valid chain link from `A` to `B` for `fiveWalker`/`fiveFinish` with 5 robots; `v` is an axis of both `A` and `B`; `ht` says the targets of `A` and `B` coincide as sets; `hfix` says non-walkers of `A` keep their target in `B`; `hu` says `A` is not locked; `hguard` says the bi-finish case does not hold on `extPts M ∪ principalReloc M` for `M = (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)`; `hb` excludes the bi-walker case on `footSet A`; `hW` says the walkers are those on the smallest enclosing circle; `htent` says the tentative finish of `M` is the image of the walkers under `target A`.

Result: `finishSet5 M` equals `(fiveWalker A).image (target A)`. Proof: the uniform-aperiodic branch fails (`fsuo_fs_notUni`, #2251), the bi branch is excluded by `hguard`, and the locked/unlocking override fails (`fsuo_fs_notLocked`, #2252), so `finishSet M` is the tentative finish. -/
theorem fsuo_finishSet {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (ht : A.image (target A) = B.image (target B))
    (hfix : ∀ x ∈ A \ fiveWalker A, target A x = target B x)
    (hu : ¬ IsLocked A)
    (hguard :
      let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
      ¬ FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M))
    (hb : ¬ FiveBiWalkerCase (footSet A))
    (hW : fiveWalker A = walkersOnSEC A)
    (htent : tentativeFinish ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) = (fiveWalker A).image (target A)) :
    finishSet5 ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) = (fiveWalker A).image (target A) := by
  have h1 := fsuo_fs_notUni h hvA hvB ht hfix hu hguard hb hW htent
  have h2 := fsuo_fs_notLocked h hvA hvB ht hfix hu hguard hb hW htent
  have hfs : finishSet ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) =
      (fiveWalker A).image (target A) := by
    unfold finishSet
    simp only [htent]
    rw [ite_eq_right_of_eq_false _ _ <| eq_false (fun hc => h2 ⟨hc.1, hc.2.1⟩)]
  unfold finishSet5
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ <| eq_false (fun hc => h1 ⟨hc.2.1, hc.2.2.1, hc.2.2.2⟩), ite_eq_right_of_eq_false _ _ <| eq_false (fun hc => hguard hc.2), hfs]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
