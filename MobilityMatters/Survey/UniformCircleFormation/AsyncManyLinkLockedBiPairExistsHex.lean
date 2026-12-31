module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses

@[expose] public section

/-!
# Lemma 5.3.12, Bi-aperiodic locked case: E(M) ∪ R' is not the regular hexagon

Source: [Flocchini2017Uniform] (arXiv version), finish-set definition p. 30 (Bi-aperiodic
branch), Proposition 4.1.20 and Lemma 5.3.12 pp. 68-69. Subtask of #1050.

| Source | Lean name | Status |
| --- | --- | --- |
| finish set p. 30, Lemma 5.3.12 p. 69 (hexagon case excluded by T locked) | `mllbe_not_hex` | PROVED |
| helper: all gaps `π/3` give constant angle sequences | `mllbeh_alpha`, `mllbeh_mu` | PROVED |
| helper: such a set has at most one analogy class, every point a midpoint | `mllbeh_classes`, `mllbeh_mid` | PROVED |

Proof notes. If `H = E(M) ∪ {r, r*}` has all clockwise gaps `π/3`, every angle sequence of `H` is
the constant list, so every point of `H` is a midpoint and `numClasses H ≤ 1`. Hence `{r, r*}` is
a principal relocation of `M`; by uniqueness of the principal relocation of the Valid set `M`
(`fr_principalReloc_unique`, §4.1 p. 23) it equals `P = principalReloc M`, so `T = E(M) ∪ P = H`
has one class, contradicting `1 < numClasses T` (`T` locked). Axioms: propext, Classical.choice,
Quot.sound. Only `hm.valid`, `hp`, `hLU`, `hrel`, `hon`, `hcen`, `hhex` are used.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- A set whose clockwise gaps all equal `π / 3` has constant angle sequences. -/
theorem mllbeh_alpha {H : Finset P} (hne : ∀ z ∈ H, z ≠ center H)
    (hgap : ∀ x ∈ H, cw (center H) x (cwNext H x) = Real.pi / 3) {x : P} (hx : x ∈ H) :
    alphaSeq H x = List.replicate H.card (Real.pi / 3) := by
  have hent : ∀ z ∈ H, theta H z (cwNext H z) = Real.pi / 3 := by
    intro z hz
    rw [mlg_theta_eq_cw H (hne z hz) (hne _ (fc_next_mem hz))
      (by rw [hgap z hz]; linarith [Real.pi_pos])]
    exact hgap z hz
  rw [← List.ofFn_const]
  unfold alphaSeq
  congr 1
  funext i
  rw [fc_seq_succ]
  exact hent _ (fc_seq_mem hx i)

/-- If every clockwise gap of `H` is `π / 3` (and no point of `H` is its center), then the analogy invariant `mu H x` of every point `x ∈ H` is the constant list of `π / 3`. -/
theorem mllbeh_mu {H : Finset P} (hne : ∀ z ∈ H, z ≠ center H)
    (hgap : ∀ x ∈ H, cw (center H) x (cwNext H x) = Real.pi / 3) {x : P} (hx : x ∈ H) :
    mu H x = List.replicate H.card (Real.pi / 3) := by
  unfold mu betaSeq
  rw [mllbeh_alpha hne hgap hx, List.reverse_replicate, min_self]

/-- If every clockwise gap of `H` is `π / 3` (and no point of `H` is its center), then `H` has at most one analogy class. -/
theorem mllbeh_classes {H : Finset P} (hne : ∀ z ∈ H, z ≠ center H)
    (hgap : ∀ x ∈ H, cw (center H) x (cwNext H x) = Real.pi / 3) : numClasses H ≤ 1 := by
  unfold numClasses
  refine Finset.card_le_one.2 ?_
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
  rw [mllbeh_mu hne hgap hx, mllbeh_mu hne hgap hy]

/-- If every clockwise gap of `H` is `π / 3` (and no point of `H` is its center), then every point of `H` is a midpoint in `H`. -/
theorem mllbeh_mid {H : Finset P} (hne : ∀ z ∈ H, z ≠ center H)
    (hgap : ∀ x ∈ H, cw (center H) x (cwNext H x) = Real.pi / 3) {x : P} (hx : x ∈ H) :
    IsMidpointIn H x := by
  unfold IsMidpointIn betaSeq
  rw [mllbeh_alpha hne hgap hx, List.reverse_replicate]

/-- Lemma 5.3.12, Bi-aperiodic locked case: for a locked many-link configuration, no relocation `{r, r*}` of the middle set with `r` on the SEC and `E(M) ∪ {r, r*}` a regular hexagon (centered at the center of `M`) can exist. Such a hexagon would make `{r, r*}` a principal relocation, hence equal to `principalReloc M`, so the locked set `E(M) ∪ principalReloc M` would have one class, a contradiction. -/
theorem mllbe_not_hex {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (hl : IsLocked A) (hc : numClasses B = numClasses A)
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e)
    (hR : tentativeFinish (manyLinkMiddle A) = principalReloc (manyLinkMiddle A))
    (hB : B = extPts (manyLinkMiddle A) ∪ finishSet (manyLinkMiddle A))
    (hbi : alphaMin A = betaMin A)
    (hLU : IsLocked (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) ∧
      IsUnlocking (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A))
        (principalReloc (manyLinkMiddle A)))
    (hnu : ¬ IsUniAperiodic (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A))) {r : P}
    (hrel : IsRelocation (manyLinkMiddle A) {r, antipode (manyLinkMiddle A) r})
    (hon : OnSEC (manyLinkMiddle A) r)
    (hcen : center (extPts (manyLinkMiddle A) ∪ {r, antipode (manyLinkMiddle A) r}) =
      center (manyLinkMiddle A))
    (hhex : (extPts (manyLinkMiddle A) ∪ {r, antipode (manyLinkMiddle A) r}).card = 6 ∧
      ∀ x ∈ extPts (manyLinkMiddle A) ∪ {r, antipode (manyLinkMiddle A) r},
        cw (center (extPts (manyLinkMiddle A) ∪ {r, antipode (manyLinkMiddle A) r})) x
          (cwNext (extPts (manyLinkMiddle A) ∪ {r, antipode (manyLinkMiddle A) r}) x) =
            Real.pi / 3) :
    False := by
  set M := manyLinkMiddle A with hM
  set R : Finset P := {r, antipode M r} with hRdef
  set H := extPts M ∪ R with hH
  have hρ : 0 < radius M := fr_radius_pos hm.valid
  have hne : ∀ z ∈ H, z ≠ center H := by
    intro z hz
    rw [hcen]
    have hd : dist z (center M) = radius M := by
      rcases Finset.mem_union.1 hz with hz | hz
      · exact (Finset.mem_filter.1 hz).2
      · rcases Finset.mem_insert.1 hz with rfl | hz
        · exact hon
        · rw [Finset.mem_singleton.1 hz]
          have hs : antipode M r - center M = -(r - center M) := by
            unfold antipode; abel
          rw [dist_eq_norm, hs, norm_neg, ← dist_eq_norm]
          exact hon
    intro hzc
    rw [hzc, dist_self] at hd
    linarith
  have hprin : IsPrincipalRelocation M R :=
    ⟨hrel, fun x hx => mllbeh_mid hne hhex.2 (Finset.mem_union_right _ hx)⟩
  have hPeq : principalReloc M = R := fr_principalReloc_unique hm.valid hp hprin
  have h1 := hLU.1.1
  rw [hPeq] at h1
  have h2 : numClasses (extPts M ∪ R) ≤ 1 := mllbeh_classes hne hhex.2
  omega

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
