module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveAsymMiddle
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedOrbit
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedBiPairHalfTurn

@[expose] public section

/-!
# Five robots: the asymmetric principal relocation chooses a reachable antipode

Source: Flocchini2017Uniform, arXiv Theorem 5.4.3 (p. 75), asymmetric case.

| Source | Lean statement | Status |
| --- | --- | --- |
| Thm 5.4.3, p. 74–75 (Uni-aperiodic finish: antipode of the candidate with least angle sequence) | `five_asym_unilateral_finish` | PROVED |

Proof: with `M = fiveAsymMid A w`, `T = E(M) ∪ P(M) = insert p (A.erase w)` and `P(M) = {p}`.
The reachable antipode of `hex` is reachable from `p` too (`mht_trans` with `principal_sector`),
so its point is a candidate. The candidates form a finite set with a least `μ`; it is unique
because `T` is Valid and Uni-aperiodic, so its analogy classes are singletons (`lcl_uni_class`).
Hence `finishSet5 M` takes the Uni-aperiodic override `{antipode q}` for the least candidate
`q`, which is external since `q ≠ p`. The singleton relocation to `antipode q`: it lies on
`SEC(M)` (antipode of an external point), and in the sector of `antiFoot A w`, which is the
sector of `p` (original principal relocation) and hence of `antipode q` (`mht_trans`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- In the Uni-aperiodic branch the chosen finish point is the antipode of an external point. -/
theorem five_asym_unilateral_finish {A : Finset P} {w p : P}
    (hm : FiveAsymMiddle A w p)
    (hU : IsUniAperiodic (insert p (A.erase w)))
    (hex : ∃ q ∈ A.erase w, Reachable A w (antipode A q)) :
    ∃ q ∈ A.erase w, finishSet5 (fiveAsymMid A w) = {antipode A q} ∧
      IsRelocation (fiveAsymMid A w) {antipode A q} := by
  obtain ⟨q0, hq0, hreach0⟩ := hex
  have hext := hm.external
  have hPr := hm.principal
  have hpE : p ∉ A.erase w := fr_sameSector_ne hm.principal_sector
  have hT : extPts (fiveAsymMid A w) ∪ principalReloc (fiveAsymMid A w) =
      insert p (A.erase w) := by
    rw [hext, hPr, Finset.union_comm, ← Finset.insert_eq]
  have hTe : (insert p (A.erase w)).erase p = A.erase w := Finset.erase_insert hpE
  have hanti : ∀ x, antipode (fiveAsymMid A w) x = antipode A x := by
    intro x; unfold antipode; rw [hm.middle_center]
  have hreachT : ∀ x, SameSector (center A) (A.erase w) p (antipode A x) →
      Reachable (insert p (A.erase w)) p (antipode (fiveAsymMid A w) x) := by
    intro x h
    unfold Reachable
    rw [hm.projected_center, hTe, hanti]
    exact h
  -- the reachable antipode of `hex` gives a candidate
  have hr0 : SameSector (center A) (A.erase w) w (antipode A q0) := by
    unfold Reachable at hreach0; exact hreach0
  have hp0 : SameSector (center A) (A.erase w) p (antipode A q0) :=
    mht_trans hq0 hm.principal_sector hr0
  have hcand0 : FiveUniCand (fiveAsymMid A w) (insert p (A.erase w)) {p} q0 :=
    ⟨Finset.mem_insert_of_mem hq0, fun p' hp' => by
      rw [Finset.mem_singleton.1 hp']
      exact ⟨fun h => hpE (by rw [← h]; exact hq0), hreachT q0 hp0⟩⟩
  -- a unique finish point
  have hu : ∃! z, FiveUniFinishPt (fiveAsymMid A w) (insert p (A.erase w)) {p} z := by
    have hne : ((insert p (A.erase w)).filter
        (FiveUniCand (fiveAsymMid A w) (insert p (A.erase w)) {p})).Nonempty :=
      ⟨q0, Finset.mem_filter.2 ⟨hcand0.1, hcand0⟩⟩
    obtain ⟨qm, hqm, hmin⟩ := Finset.exists_min_image _ (mu (insert p (A.erase w))) hne
    have hqm' := Finset.mem_filter.1 hqm
    refine ⟨antipode (fiveAsymMid A w) qm,
      ⟨qm, hqm'.2, rfl, fun q' hq' => hmin q' (Finset.mem_filter.2 ⟨hq'.1, hq'⟩)⟩, ?_⟩
    rintro z ⟨q1, hc1, rfl, hm1⟩
    have heq : mu (insert p (A.erase w)) q1 = mu (insert p (A.erase w)) qm :=
      le_antisymm (hm1 qm hqm'.2) (hmin q1 (Finset.mem_filter.2 ⟨hc1.1, hc1⟩))
    have hmem : q1 ∈ analogyClass (insert p (A.erase w)) qm :=
      Finset.mem_filter.2 ⟨hc1.1, heq⟩
    rw [lcl_uni_class hm.projected_valid hU hqm'.1, Finset.mem_singleton] at hmem
    rw [hmem]
  have hcond : (fiveAsymMid A w).card = 5 ∧ IsUniAperiodic (insert p (A.erase w)) ∧
      ({p} : Finset P).card = 1 ∧ ∃ q, FiveUniCand (fiveAsymMid A w) (insert p (A.erase w)) {p} q :=
    ⟨hm.middle_card, hU, Finset.card_singleton p, q0, hcand0⟩
  have hcond' := hcond
  have hu' := hu
  rw [← hT, ← hPr] at hcond' hu'
  have hfs : finishSet5 (fiveAsymMid A w) = {Classical.choose hu'.exists} := by
    unfold finishSet5
    dsimp only
    rw [ite_eq_left hcond', dite_eq_left_of_eq_true (eq_true hu')]
  -- the chosen candidate
  have hspec := Classical.choose_spec hu'.exists
  generalize Classical.choose hu'.exists = z at hspec hfs
  rw [hT, hPr] at hspec
  obtain ⟨qs, hcs, hzs, -⟩ := hspec
  obtain ⟨hqsp, hreachs⟩ := hcs.2 p (Finset.mem_singleton_self p)
  have hqs : qs ∈ A.erase w := by
    rcases Finset.mem_insert.1 hcs.1 with h | h
    · exact absurd h hqsp
    · exact h
  unfold Reachable at hreachs
  rw [hm.projected_center, hTe, hanti] at hreachs
  refine ⟨qs, hqs, by rw [hfs, hzs, hanti], ?_⟩
  -- the singleton relocation
  obtain ⟨⟨f, hf, hR⟩, -⟩ := std_principalReloc_spec hm.middle_valid
  rw [hPr, hm.internal, Finset.image_singleton] at hR
  have hfp : f (antiFoot A w) = p := (Finset.singleton_inj.1 hR).symm
  have hmemI : antiFoot A w ∈ intPts (fiveAsymMid A w) := by
    rw [hm.internal]; exact Finset.mem_singleton_self _
  have hAF := (hf.2 _ hmemI).2
  rw [hfp, hm.middle_center, hext] at hAF
  have hsec2 : SameSector (center A) (A.erase w) (antiFoot A w) (antipode A qs) :=
    mht_trans hq0 hAF.symm hreachs
  refine ⟨fun _ => antipode A qs, ⟨?_, fun x hx => ?_⟩, ?_⟩
  · intro x hx y hy _
    have hx' : x ∈ intPts (fiveAsymMid A w) := hx
    have hy' : y ∈ intPts (fiveAsymMid A w) := hy
    rw [hm.internal, Finset.mem_singleton] at hx' hy'
    rw [hx', hy']
  · have hx' : x = antiFoot A w := by
      rw [hm.internal, Finset.mem_singleton] at hx; exact hx
    subst hx'
    refine ⟨?_, ?_⟩
    · show OnSEC (fiveAsymMid A w) (antipode A qs)
      have hq := (fc_ext_mem (show qs ∈ extPts (fiveAsymMid A w) by rw [hext]; exact hqs)).2
      unfold OnSEC at hq ⊢
      have hv : antipode A qs - center (fiveAsymMid A w) =
          -(qs - center (fiveAsymMid A w)) := by
        unfold antipode; rw [hm.middle_center]; abel
      rw [dist_eq_norm, hv, norm_neg, ← dist_eq_norm]
      exact hq
    · show SameSector (center (fiveAsymMid A w)) (extPts (fiveAsymMid A w)) (antiFoot A w)
        (antipode A qs)
      rw [hm.middle_center, hext]
      exact hsec2
  · rw [hm.internal, Finset.image_singleton]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
