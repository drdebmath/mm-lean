module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleTargetSymUnique
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymTransport
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymFinish
public import MobilityMatters.Survey.UniformCircleFormation.Shared.MsgImprovable

@[expose] public section

/-!
# A symmetric unlocked link satisfies a new point

Source: Flocchini2017Uniform.arxiv.pdf, Lemma 5.3.11 (pp. 66–67), with the tentative finish set
and the finish set (pp. 29–30).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 pp. 66–67, tentative finish p. 29 (no merger) | `many_link_symmetric_noMerge` | PROVED |
| Lemma 5.3.11 pp. 66–67, finish set pp. 29–30 (new satisfied point) | `many_link_symmetric_gain_of_noMerge` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-! ## Status after #999

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.11 pp. 66–67, tentative finish p. 29, finish set p. 30 (no merger) | `many_link_symmetric_noMerge` | PROVED (the frozen `hn`, `hp` are unused; `B = E(M) ∪ finishSet M` is derived from the active `stdFinish` choice and `hg.onSEC`) |
| Lemma 5.3.11 pp. 66–67 (new satisfied point) | `many_link_symmetric_gain_of_noMerge` | PROVED (from subtask #1058 `many_link_symmetric_middle_target`, `many_link_symmetric_finish_keep`, `many_link_symmetric_landing_target`, #998 `many_link_symmetric_targetMap` and #997 `target_eq_of_isTargetMap_axis`, all sorry-free; standard axioms only; `finishSet` as amended on 24 Nov 2026 with `FinishOverride`) |

The gain: the walker targets are a relocation of `M` (reachability in the unlocked source), so with
no merger `tentativeFinish M` is that set; #1058 keeps it as the finish set and lands each walker on
its target; the #998 target map of `B` composed with `manyLinkMap A` and `target A` are order
isomorphisms onto the same polygon agreeing at a fixed point, hence equal
(`msf_iso_unique`, AsyncManyLinkSymFinish.lean), so a
landing point is its own target in `B`.
-/

/-- The only finish correspondence values at internal points that land on
the enclosing circle are their standard finish points. -/
private theorem msg_finish_unique {M : Finset P} {x : P}
    (hx : x ∈ intPts M) (hon : OnSEC M (stdFinish M x)) :
    ∃! y, ∃ g, IsFinishCorr M g (finishSet M) ∧ g x = y := by
  classical
  by_contra hn
  have heq : stdFinish M x = x := dite_eq_right hn
  rw [heq] at hon
  exact (fc_int_mem hx).2 hon

/-- For a `ValidChainLink stdWalker stdFinish n A B`, with `hm : ManyLinkRadialFacts A` giving the facts about the intermediate set `manyLinkMiddle A` and `hg : ManyLinkRelocationFacts A B` giving that `B` is valid, lies on its smallest enclosing circle and has the same center and radius as `A`, the next set `B` is the external points of `manyLinkMiddle A` together with the finish set of `manyLinkMiddle A`: `B = extPts (manyLinkMiddle A) ∪ finishSet (manyLinkMiddle A)`. The chain link first gives `B = extPts (manyLinkMiddle A) ∪ manyLinkLanding A`; the landing points are then identified with `finishSet (manyLinkMiddle A)` by the uniqueness of finish correspondence values on internal points. -/
private theorem msg_finish_union {A B : Finset P} {n : ℕ}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B) :
    B = extPts (manyLinkMiddle A) ∪ finishSet (manyLinkMiddle A) := by
  classical
  let M := manyLinkMiddle A
  have hB : B = extPts M ∪ manyLinkLanding A := h.2.2.2.2
  have hI : (intPts M).Nonempty := by
    change (intPts (manyLinkMiddle A)).Nonempty
    rw [hm.internal]
    exact h.2.2.2.1.image _
  have hunique (x : P) (hx : x ∈ intPts M) :
      ∃! y, ∃ g, IsFinishCorr M g (finishSet M) ∧ g x = y := by
    have hl : stdFinish M x ∈ manyLinkLanding A := Finset.mem_image_of_mem _ hx
    have hs := hg.onSEC _ (hB ▸ Finset.mem_union_right _ hl)
    apply msg_finish_unique hx
    unfold OnSEC at hs ⊢
    change dist (stdFinish M x) (center (manyLinkMiddle A)) = radius (manyLinkMiddle A)
    rwa [hm.center_eq, hm.radius_eq, ← hg.center_eq, ← hg.radius_eq]
  obtain ⟨x, hx⟩ := hI
  obtain ⟨y, ⟨g, hcorr, -⟩⟩ := (hunique x hx).exists
  have hpoint (z : P) (hz : z ∈ intPts M) : g z = stdFinish M z := by
    have hu := hunique z hz
    have heq : stdFinish M z = Classical.choose hu.exists := dite_eq_left hu
    rw [heq]
    exact hu.unique ⟨g, hcorr, rfl⟩ (Classical.choose_spec hu.exists)
  rw [hB]
  ext z
  change z ∈ extPts M ∪ manyLinkLanding A ↔ z ∈ extPts M ∪ finishSet M
  by_cases hz : z ∈ extPts M
  · simp [hz]
  simp only [Finset.mem_union, hz, false_or]
  constructor
  · intro hl
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hl
    have hwE : w ∉ extPts M := fun he => (fc_int_mem hw).2 (fc_ext_mem he).2
    have hmapped := hcorr.1.1.mapsTo (fc_int_mem hw).1
    change (if w ∈ extPts M then w else g w) ∈ extPts M ∪ finishSet M at hmapped
    rw [ite_eq_right hwE, hpoint w hw] at hmapped
    exact (Finset.mem_union.mp hmapped).resolve_left hz
  · intro hf
    obtain ⟨w, hw, hwz⟩ := hcorr.1.1.surjOn (Finset.mem_union_right (extPts M) hf)
    change (if w ∈ extPts M then w else g w) = z at hwz
    have hwE : w ∉ extPts M := by
      intro he
      rw [ite_eq_left he] at hwz
      exact hz (hwz ▸ he)
    have hwI : w ∈ intPts M :=
      Finset.mem_filter.mpr ⟨hw, fun ho => hwE (Finset.mem_filter.mpr ⟨hw, ho⟩)⟩
    rw [ite_eq_right hwE, hpoint w hwI] at hwz
    exact Finset.mem_image.mpr ⟨w, hwI, hwz⟩

/-- No merger at the intermediate set, under a valid chain link `h : ValidChainLink stdWalker stdFinish n A B` with `hn : 5 < n`, radial facts `hm : ManyLinkRadialFacts A`, relocation facts `hg : ManyLinkRelocationFacts A B`, and `hp` saying `principalReloc (manyLinkMiddle A)` is a principal relocation of `manyLinkMiddle A`. The separation hypothesis `hsep` says distinct `mu B` values hold between every landing point `l ∈ manyLinkLanding A` and every non-walker `e ∈ A \ stdWalker A` of the source. Then `principalReloc (manyLinkMiddle A)` is not a proper subset of any analogy class `C` of `extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)`: there is no `C` with `IsAnalogyClass (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) C` and `principalReloc (manyLinkMiddle A) ⊂ C`. The proof does not use `hn` or `hp`. -/
theorem many_link_symmetric_noMerge {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (hsep : ∀ l ∈ manyLinkLanding A, ∀ e ∈ A \ stdWalker A, mu B l ≠ mu B e) :
    ¬ ∃ C, IsAnalogyClass (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) C ∧
      principalReloc (manyLinkMiddle A) ⊂ C := by
  classical
  let M := manyLinkMiddle A
  let R := principalReloc M
  let E := extPts M
  let T := E ∪ R
  clear hn hp
  intro hmerge
  obtain ⟨C, hC, hproper⟩ := hmerge
  change IsAnalogyClass T C at hC
  change R ⊂ C at hproper
  obtain ⟨c, hcT, hc⟩ := hC
  have hmember (x : P) (hx : x ∈ C) : x ∈ T ∧ mu T x = mu T c := by
    rw [hc] at hx
    exact Finset.mem_filter.mp hx
  have hneq : ¬ IsAnalogyClass T R := by
    rintro ⟨r, hrT, hr⟩
    have hrR : r ∈ R := hr ▸ Finset.mem_filter.mpr ⟨hrT, rfl⟩
    have hrc := (hmember r (hproper.subset hrR)).2
    apply hproper.ne
    rw [hr, hc]
    simp only [analogyClass, hrc]
  have htent : tentativeFinish M = R := ite_eq_left ⟨C, ⟨c, hcT, hc⟩, hproper⟩
  have hunlock : ¬ (IsLocked (extPts M ∪ tentativeFinish M) ∧
      IsUnlocking (extPts M ∪ tentativeFinish M) (tentativeFinish M) ∧
      FinishOverride M (tentativeFinish M)) := by
    rw [htent]
    exact fun hu => hneq hu.2.1.2.1.1
  have hfinish : finishSet M = R :=
    (ite_eq_right hunlock : finishSet M = tentativeFinish M).trans htent
  have hB : B = T := (msg_finish_union h hm hg).trans
    (show extPts M ∪ finishSet M = T by rw [hfinish])
  have hne : (manyLinkLanding A).Nonempty := by
    unfold manyLinkLanding
    rw [hm.internal]
    exact (h.2.2.2.1.image _).image _
  obtain ⟨l, hlL⟩ := hne
  have hlR : l ∈ R := by
    have hlB : l ∈ B := h.2.2.2.2 ▸ Finset.mem_union_right _ hlL
    have hlT : l ∈ T := hB ▸ hlB
    have hlE : l ∉ E := by
      intro he
      apply Finset.disjoint_left.mp hg.landing_disjoint hlL
      rwa [← hm.external]
    exact (Finset.mem_union.mp hlT).resolve_left hlE
  obtain ⟨e, heC, heR⟩ := Finset.exists_of_ssubset hproper
  have heE : e ∈ E :=
    (Finset.mem_union.mp (hmember e heC).1).resolve_right heR
  have hml := (hmember l (hproper.subset hlR)).2
  have hme := (hmember e heC).2
  have hefixed : e ∈ A \ stdWalker A := by rwa [← hm.external]
  apply hsep l hlL e hefixed
  rw [hB]
  exact hml.trans hme.symm

/-- An unlocked source with walkers selects an improvable analogy class (thin application of the
shared `stdWalker_isImprovable_of_unlocked`, Shared/MsgImprovable.lean). -/
private theorem msg_improvable {n : ℕ} {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B) (hu : ¬ IsLocked A) :
    IsImprovable A (stdWalker A) :=
  stdWalker_isImprovable_of_unlocked h hu

/-- The targets of the original walkers form a relocation of the intermediate
internal points, by reachability at the source and radial invariance. -/
private theorem msg_source_target_relocation {n : ℕ} {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B) (hm : ManyLinkRadialFacts A)
    (hu : ¬ IsLocked A) :
    IsRelocation (manyLinkMiddle A) ((stdWalker A).image (target A)) := by
  classical
  let M := manyLinkMiddle A
  let W := stdWalker A
  have hWSub (x : P) (hx : x ∈ W) : x ∈ A := (Finset.mem_filter.mp hx).1
  have hA := h.2.1
  have hon := h.2.2.1
  have himp := msg_improvable h hu
  have hrad := ft_radius_pos hA
  have htarget : ∃ τ, IsTargetMap A τ := by
    by_contra hnone
    obtain ⟨w, hw, hn⟩ := hm.some_unsatisfied
    apply hn
    exact (mlg_foot_self hrad (hon w (hWSub w hw))).trans
      (show target A w = w from dite_eq_right hnone).symm
  have hinj : Set.InjOn (target A) (A : Set P) := by
    intro x hx y hy he
    have ht : target A = Classical.choose htarget := by
      funext x
      exact dite_eq_left htarget
    rw [ht] at he
    obtain ⟨σ, φ, τ, hσ, -, hτ, hcomp, -⟩ := Classical.choose_spec htarget
    rw [hcomp x hx, hcomp y hy] at he
    exact hσ.1.injOn hx hy (hτ.1.injOn (hσ.1.mapsTo hx) (hσ.1.mapsTo hy) he)
  have hwit (z : P) (hz : z ∈ intPts M) : ∃ w ∈ W, antiFoot A w = z := by
    change z ∈ intPts (manyLinkMiddle A) at hz
    rw [hm.internal] at hz
    exact Finset.mem_image.mp hz
  let source (z : P) : P := if hz : z ∈ intPts M then Classical.choose (hwit z hz) else z
  have hsource (z : P) (hz : z ∈ intPts M) :
      source z ∈ W ∧ antiFoot A (source z) = z := by
    simp only [source, dite_eq_left hz]
    exact Classical.choose_spec (hwit z hz)
  let f : P → P := target A ∘ source
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy he
    change target A (source x) = target A (source y) at he
    have hx' := hsource x hx
    have hy' := hsource y hy
    have hxy := hinj (hWSub _ hx'.1) (hWSub _ hy'.1) he
    exact hx'.2.symm.trans ((congrArg (antiFoot A) hxy).trans hy'.2)
  · intro z hz
    have hs := hsource z hz
    have ht := std_target_onSEC hA hon (hWSub _ hs.1)
    constructor
    · change dist (target A (source z)) (center M) = radius M
      rwa [show center M = center A from hm.center_eq, show radius M = radius A from hm.radius_eq]
    · have hreach := himp.2.2 (source z) hs.1
      have harg : argAt (center A) (antiFoot A (source z)) = argAt (center A) (source z) :=
        mlg_arg (by norm_num : (0 : ℝ) < 1 / 3) (mlg_anti_sub hrad (hon _ (hWSub _ hs.1)))
      have he (e : P) (he : e ∈ extPts M) : e ∈ A.erase (source z) := by
        have hfix : e ∈ A \ W := by
          change e ∈ extPts (manyLinkMiddle A) at he
          rwa [hm.external] at he
        obtain ⟨heA, heW⟩ := Finset.mem_sdiff.mp hfix
        exact Finset.mem_erase.mpr ⟨fun h => heW (h.symm ▸ hs.1), heA⟩
      change SameSector (center M) (extPts M) z (target A (source z))
      rw [show center M = center A from hm.center_eq]
      nth_rw 1 [← hs.2]
      rcases hreach with hreach | hreach
      · exact Or.inl fun e he' => by
          simpa only [cw, harg] using hreach e (he e he')
      · exact Or.inr fun e he' => by
          simpa only [cw, harg] using hreach e (he e he')
  · ext q
    constructor
    · intro hq
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
      have hz : antiFoot A w ∈ intPts M := by
        change antiFoot A w ∈ intPts (manyLinkMiddle A)
        rw [hm.internal]
        exact Finset.mem_image_of_mem _ hw
      have hs := hsource _ hz
      have hradIso := mlg_rad_facts hA hon hm
      have hEq : source (antiFoot A w) = w := by
        apply hradIso.1.injOn (hWSub _ hs.1) (hWSub _ hw)
        have hsW : source (antiFoot A w) ∈ stdWalker A := hs.1
        simpa only [mlgRad, ite_eq_left hsW, ite_eq_left hw] using hs.2
      exact Finset.mem_image.mpr ⟨antiFoot A w, hz, congrArg (target A) hEq⟩
    · intro hq
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_image_of_mem _ (hsource z hz).1


/-- If every point of `S` lies on the smallest enclosing circle, `hsec : ∀ x ∈ S, OnSEC S x`, then the external points of `S` are all of `S`: `extPts S = S`, since `extPts S` is `S` filtered by `OnSEC S`. -/
private theorem msg_sec_ext {S : Finset P} (hsec : ∀ x ∈ S, OnSEC S x) : extPts S = S :=
  Finset.filter_true_of_mem hsec

/-- On a Valid set on `SEC`, a target map is an order isomorphism onto its image. -/
private theorem msg_targetMap_iso {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    {τ : P → P} (hτ : IsTargetMap S τ) : IsOrderIso S (S.image τ) τ := by
  obtain ⟨σ, φ, τ', hσ, hσE, hτ', hcomp, -⟩ := hτ
  have hτ'' : IsOrderIso S ((Finset.range S.card).image
      (polyVertex (center S) (radius S) φ S.card)) τ' := by
    have hP := primeSet_eq_of_onSEC hS hsec
    rw [hP] at hτ'; exact hτ'
  have hiso : IsOrderIso S ((Finset.range S.card).image
      (polyVertex (center S) (radius S) φ S.card)) τ := by
    refine mlg_iso_congr hτ'' (fun x hx => ?_)
    rw [hcomp x hx, hσE x (by rw [msg_sec_ext hsec]; exact hx)]
  have himg : S.image τ = (Finset.range S.card).image
      (polyVertex (center S) (radius S) φ S.card) := by
    apply Finset.coe_injective
    rw [Finset.coe_image]
    exact hiso.1.image_eq
  rw [himg]
  exact hiso

/-- A symmetric unlocked link with no merger gains a satisfied landing point. Under `hn : 5 < n`, a valid chain link `h : ValidChainLink stdWalker stdFinish n A B`, radial facts `hm : ManyLinkRadialFacts A`, relocation facts `hg : ManyLinkRelocationFacts A B`, `hp` saying `principalReloc (manyLinkMiddle A)` is a principal relocation of `manyLinkMiddle A`, an axis `ha : HasAxis A`, and `hu : ¬ IsLocked A`, together with `hno`, the no-merger statement that `principalReloc (manyLinkMiddle A)` is not a proper subset of any analogy class of `extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)`, there exists `l ∈ manyLinkLanding A` with `Satisfied B l`, i.e. `foot B l = target B l`. The proof keeps the tentative finish set as the finish set, lands a walker on its target, and identifies the target maps of `A` and `B` at a fixed point. -/
theorem many_link_symmetric_gain_of_noMerge {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hg : ManyLinkRelocationFacts A B)
    (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : HasAxis A) (hu : ¬ IsLocked A)
    (hno : ¬ ∃ C, IsAnalogyClass (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A)) C ∧
      principalReloc (manyLinkMiddle A) ⊂ C) :
    ∃ l ∈ manyLinkLanding A, Satisfied B l := by
  classical
  have hA := h.2.1
  have hon := h.2.2.1
  have hWsub : ∀ x ∈ stdWalker A, x ∈ A := fun x hx => (Finset.mem_filter.mp hx).1
  -- the tentative finish set is the set of walker targets
  have hX := many_link_symmetric_middle_target hn h hm hg hp ha hu
  have himgT : (intPts (manyLinkMiddle A)).image (target (manyLinkMiddle A)) =
      (stdWalker A).image (target A) := by
    rw [hm.internal, Finset.image_image]
    exact Finset.image_congr (fun w hw => hX w hw)
  have hrel : IsRelocation (manyLinkMiddle A)
      ((intPts (manyLinkMiddle A)).image (target (manyLinkMiddle A))) := by
    rw [himgT]; exact msg_source_target_relocation h hm hu
  have htent : tentativeFinish (manyLinkMiddle A) = (stdWalker A).image (target A) := by
    unfold tentativeFinish
    rw [himgT] at hrel
    simp only [hno, ↓reduceIte, himgT, hrel]
  have hF := many_link_symmetric_finish_keep hn h hm hg hp ha hu htent
  have hZ := many_link_symmetric_landing_target hn h hm hg hu hF
  -- the target map of `B` from #998, equal to `target B` by #997
  obtain ⟨τ, hτ, himg, hfix⟩ := many_link_symmetric_targetMap hn h hm hg ha
  have hBax : HasAxis (primeSet B) := by
    obtain ⟨v, hv⟩ := ha
    rw [primeSet_eq_of_onSEC hg.valid hg.onSEC]
    exact ⟨v, hg.axes v hv⟩
  have hτB := target_eq_of_isTargetMap_axis hg.valid hBax hτ
  -- `target A` is a target map of `A`
  have htarget : ∃ τ, IsTargetMap A τ := by
    by_contra hnone
    obtain ⟨w, hw, hn'⟩ := hm.some_unsatisfied
    apply hn'
    exact (mlg_foot_self (ft_radius_pos hA) (hon w (hWsub w hw))).trans
      (show target A w = w from dite_eq_right hnone).symm
  have htA : IsTargetMap A (target A) := by
    have ht : target A = Classical.choose htarget := by
      funext x
      exact dite_eq_left htarget
    rw [ht]
    exact Classical.choose_spec htarget
  have hisoA := msg_targetMap_iso hA hon htA
  have hisoB := msg_targetMap_iso hg.valid hg.onSEC hτ
  rw [himg] at hisoB
  have hcomp := mlg_iso_comp hg.order hisoB
  -- a fixed point anchors the comparison
  obtain ⟨-, hWne, -, -⟩ := hm.movable
  have hssub : stdWalker A ⊂ A :=
    Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => hWsub x hx, hWne⟩
  obtain ⟨e, heA, heW⟩ := Finset.exists_of_ssubset hssub
  have he : e ∈ A \ stdWalker A := Finset.mem_sdiff.mpr ⟨heA, heW⟩
  have hmapE : manyLinkMap A e = e := by simp only [manyLinkMap, heW, ↓reduceIte]
  have hagree := msf_iso_unique hA.2.1 hcomp hisoA heA
    (by show τ (manyLinkMap A e) = target A e; rw [hmapE]; exact hfix e he)
  -- a landing point
  obtain ⟨w, hw⟩ := h.2.2.2.1
  have hint : antiFoot A w ∈ intPts (manyLinkMiddle A) := by
    rw [hm.internal]; exact Finset.mem_image_of_mem _ hw
  have hmapW : manyLinkMap A w = stdFinish (manyLinkMiddle A) (antiFoot A w) := by
    simp only [manyLinkMap, hw, ↓reduceIte]
  refine ⟨manyLinkMap A w, ?_, ?_⟩
  · rw [hmapW]; exact Finset.mem_image_of_mem _ hint
  · have hlB : manyLinkMap A w ∈ B := hg.order.1.mapsTo (hWsub w hw)
    unfold Satisfied
    rw [mlg_foot_self (ft_radius_pos hg.valid) (hg.onSEC _ hlB), hτB _ hlB]
    have h1 : τ (manyLinkMap A w) = target A w := hagree w (hWsub w hw)
    rw [h1, hmapW, hZ w hw]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
