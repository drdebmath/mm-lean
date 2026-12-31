module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedTentAsymPool
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedTentAsymCase
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedTentAsymHeavy

@[expose] public section

/-!
# Locked asymmetric many-robot link: the walker target is not a relocation

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.12 p. 69 (second case of the claim
that `T` is not a relocation of `I(S*)`), with targets in Valid Ready and non-Ready sets (pp. 25–26),
Proposition 4.1.18 and Observation 4.1.2. Subtask of #1012. `A` is locked without an axis, hence
Uni-aperiodic, `W(A) = {p}`, and `S* = E(M) ∪ principalReloc M` is Uni-aperiodic. If the target of
`F'(p)` in `M` were a relocation, it would join a concordance class with the most points on
`SEC(M) = A \ {p}`, so `p` could reach its own target in `A`, against `IsLocked A`.

Restubbed (same statement) with a proof route that does NOT compare the `ChosenClass` tie-breaks of
`pool1 A` and `pool2 M S*` (the obstacle of the first attempt). Let `t = target M F'(p)` and suppose
`{t}` is a relocation of `I(M) = {F'(p)}` (so `t` lies on `SEC` in the open sector of `p` in
`E(M) = A \ {p}`; if `M` has no target map, `t = F'(p)` is not on `SEC`).
1. `S*` is aperiodic (a periodic set has no singleton analogy class, against `hnp`), and by `hUB`
   with `alphaMin A ≠ betaMin A` (no axis) it is Uni-aperiodic, so has no axis: the target of `M`
   is the second case of `IsTargetMap`, with `τ'` fixing `D = C ∩ E(M)` for a `ChosenClass` `C` of
   `pool2 M S*`, and `t = τ'(q)` where `P = {q}`.
2. Concordance among points of `E(M)` is the same in `A`, `S*` and `E(M) ∪ {t}` (`p`, `q`, `t` lie
   in one sector of `E(M)`; `acc_concordant_iff`, `concordant_trans`). Hence `D ∪ {t}` is a
   concordance class of `(A \ {p}) ∪ {t}` (`acc_poly_conc`, `acc_iso`), and `D` is a concordance
   class of `A` with `p ∉ D`: otherwise the class of `p` would be the only class of `A` of the
   largest size, `τ'_A` would fix `p`, and `p` would be satisfied, against `hm.some_unsatisfied`.
   The same argument shows that `D` has the largest size among the concordance classes of `A`.
3. So `D` passes the `H'` filter of `pool1 A`, with the movable class `{p}` and `R = {t}`. Hence that
   filter is nonempty and the chosen class `C_A` of `A` passes it, with some movable `{x}` disjoint
   from `C_A` and a relocation `{r}` with `C_A ∪ {r}` concordant. Then `target A x = r` (the order
   isomorphism to the polygon fixes `C_A`), `x` reaches `r`, and `x ∉ C_A` is unsatisfied: `{x}` is
   improvable, against `hl`. No comparison of `mu A` with `mu S*` is needed.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.12 p. 69, asymmetric case | `many_link_tentative_asym` | PROVED (via #1047 `mlta_pool1_improvable` (step 3), #1048 `mlta_target_case2` (step 1), #1049 `mlta_heavy_transfer` (step 2)) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem many_link_tentative_asym {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (hl : IsLocked A) (hc : numClasses B = numClasses A)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e)
    (hnp : ¬ ∃ C, IsAnalogyClass (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) C ∧
      principalReloc (manyLinkMiddle A) ⊂ C)
    (ha : ¬ HasAxis A) (hUB : ¬ (alphaMin A ≠ betaMin A ∧ IsBiAperiodic (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)))) :
    ¬ IsRelocation (manyLinkMiddle A) ((intPts (manyLinkMiddle A)).image (target (manyLinkMiddle A))) := by
  intro hR
  obtain ⟨p, q, hW, hq, φ, τ', C, hτ, hC, hfix, ht⟩ :=
    mlta_target_case2 hn h hm hg hp hl hc hsep hnp ha hUB hR
  obtain ⟨D, hD, hdis, hDR⟩ := mlta_heavy_transfer hn h hm hp ha hR hW hq hτ hC hfix ht
  exact mlta_pool1_improvable h.2.1 h.2.2.1 ha hl hD hm.movable hdis hR hDR

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
