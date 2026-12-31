module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveAsymMiddle
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LctReflectFixedOnLine
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FasfCwCases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedBiWalkerPair
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleTargetSymUnique
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymMeanCases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets

@[expose] public section

/-!
# Five robots: the symmetric principal relocation is retained

Source: Flocchini2017Uniform, arXiv Theorem 5.4.3 (p. 75), asymmetric case.

Write `M` for the radial intermediate set and `T = insert p (A.erase w)`. Neither five-point
override of `finishSet5` applies (`T` is not Uni-aperiodic and `P = {p}`), and the locked override
of `finishSet` is excluded by `locked_sec_aperiodic` (equiangular `T`) or
`mllb_unlocking_class_two` (Bi-aperiodic `T`). The tentative finish set is `{p}`: either `{p}` is a
proper subset of an analogy class of `T`, or `p` lies on the axis of `T` (`lcl_bi_axis`); then the
mean-angle target map of `T` (`symMeanTarget_isTargetMap`, third case) fixes `p`, and composed
with the order isomorphism `M → T` moving the internal point to `p` (`fasf_move_iso`) it is a
point-target correspondence of `M`, so `target M a = p` (`target_eq_of_isTargetMap_axis`).

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 5.4.3 p. 75, asymmetric case, symmetric `T` | `five_asym_symmetric_finish` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Move the single point `a` to `p`, fixing every other point. -/
noncomputable def fasfMove (a p : P) (x : P) : P := if x = a then p else x

/-- If `p` is fixed by reflection in the line through `c` with direction `v`, i.e. `reflect c v p = p`, then `p` lies on that line, `OnLine c v p`. This is the coordinate form of a fixed point of a reflection. -/
private theorem fasf_line {c v p : P} (h : reflect c v p = p) : OnLine c v p := by
  exact ucf_reflect_fixed_on_line h

/-- The two possible relations between the clockwise angles from `b` to `x` and from `b` to `w` about `c`, and the corresponding value of `cw c x w`. Either `cw c b x ≤ cw c b w` and `cw c x w = cw c b w - cw c b x`, or `cw c b w < cw c b x` and `cw c x w = cw c b w - cw c b x + 2 * Real.pi`, the extra turn accounting for going clockwise past the reference direction. -/
private theorem fasf_cw_cases (c b x w : P) :
    (cw c b x ≤ cw c b w ∧ cw c x w = cw c b w - cw c b x) ∨
    (cw c b w < cw c b x ∧ cw c x w = cw c b w - cw c b x + 2 * Real.pi) := ucf_cw_cases c b x w

/-- Moving one point within its main sector keeps the clockwise order. -/
private theorem fasf_move_iso {S T : Finset P} {a p : P} {f : P → P}
    (hCS : ¬ IsCoRadial S) (hCT : ¬ IsCoRadial T) (hc : center T = center S)
    (ha : a ∈ S) (hcard : 3 ≤ S.card)
    (hT : T = insert p (S.erase a)) (hpS : p ∉ S.erase a)
    (hsec : SameSector (center S) (S.erase a) a p)
    (hfa : f a = p) (hfo : ∀ x, x ≠ a → f x = x) : IsOrderIso S T f := by
  have hfT : ∀ x ∈ S, f x ∈ T := by
    intro x hx
    rw [hT]
    by_cases hxa : x = a
    · rw [hxa, hfa]; exact Finset.mem_insert_self _ _
    · rw [hfo x hxa]; exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxa, hx⟩)
  have hinj : Set.InjOn f (S : Set P) := by
    intro x hx y hy hxy
    have hx' : x ∈ S := Finset.mem_coe.1 hx
    have hy' : y ∈ S := Finset.mem_coe.1 hy
    by_cases hxa : x = a <;> by_cases hya : y = a
    · rw [hxa, hya]
    · exfalso
      rw [hxa, hfa, hfo y hya] at hxy
      exact hpS (by rw [hxy]; exact Finset.mem_erase.2 ⟨hya, hy'⟩)
    · exfalso
      rw [hya, hfa, hfo x hxa] at hxy
      exact hpS (by rw [← hxy]; exact Finset.mem_erase.2 ⟨hxa, hx'⟩)
    · rwa [hfo x hxa, hfo y hya] at hxy
  have hsurj : Set.SurjOn f (S : Set P) (T : Set P) := by
    intro t ht
    have ht' : t ∈ insert p (S.erase a) := by rw [← hT]; exact Finset.mem_coe.1 ht
    rcases Finset.mem_insert.1 ht' with h | h
    · exact ⟨a, Finset.mem_coe.2 ha, by rw [hfa, h]⟩
    · obtain ⟨hta, htS⟩ := Finset.mem_erase.1 h
      exact ⟨t, Finset.mem_coe.2 htS, hfo t hta⟩
  have hf : Set.BijOn f (S : Set P) (T : Set P) :=
    ⟨fun x hx => Finset.mem_coe.2 (hfT x (Finset.mem_coe.1 hx)), hinj, hsurj⟩
  obtain ⟨e, heS'⟩ : (S.erase a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha]; omega
  have heA : e ∈ S := Finset.mem_of_mem_erase heS'
  have hea : e ≠ a := Finset.ne_of_mem_erase heS'
  have hee : cw (center S) e e = 0 := fc_cw_self _ _
  have hbd : ∀ q : P, 0 ≤ cw (center S) e q ∧ cw (center S) e q < 2 * Real.pi :=
    fun q => fc_cw_mem _ _ _
  have hpos : ∀ x ∈ S, x ≠ e → 0 < cw (center S) e x := by
    intro x hx hxe
    rcases (hbd x).1.lt_or_eq with h | h
    · exact h
    · exact absurd (fc_theta_inj hCS heA hx (hee.trans h)).symm hxe
  have hloc : ∀ x ∈ S, ∀ z ∈ S, z ≠ x →
      (cw (center S) e z < cw (center S) e x → cw (center S) e z < cw (center S) e (f x)) ∧
      (cw (center S) e x < cw (center S) e z → cw (center S) e (f x) < cw (center S) e z) := by
    intro x hx z hz hzx
    by_cases hxa : x = a
    · rw [hxa, hfa]
      rw [hxa] at hzx
      have hax := hpos a ha hea.symm
      have hzm : z ∈ S.erase a := Finset.mem_erase.2 ⟨hzx, hz⟩
      obtain ⟨b1, b2⟩ := hbd p
      obtain ⟨b3, b4⟩ := hbd z
      rcases hsec with hR | hR
      · have h1 := hR e heS'
        have h2 := hR z hzm
        rcases fasf_cw_cases (center S) e a e with ⟨p1, q1⟩ | ⟨p1, q1⟩ <;>
        rcases fasf_cw_cases (center S) e a p with ⟨p2, q2⟩ | ⟨p2, q2⟩ <;>
        rcases fasf_cw_cases (center S) e a z with ⟨p3, q3⟩ | ⟨p3, q3⟩ <;>
        constructor <;> intro h <;> linarith
      · have h1 := hR e heS'
        have h2 := hR z hzm
        rcases fasf_cw_cases (center S) e p a with ⟨p1, q1⟩ | ⟨p1, q1⟩ <;>
        rcases fasf_cw_cases (center S) e p e with ⟨p2, q2⟩ | ⟨p2, q2⟩ <;>
        rcases fasf_cw_cases (center S) e p z with ⟨p3, q3⟩ | ⟨p3, q3⟩ <;>
        constructor <;> intro h <;> linarith
    · rw [hfo x hxa]
      exact ⟨id, id⟩
  have hop : ∀ x ∈ S, ∀ y ∈ S, cw (center S) e x < cw (center S) e y →
      cw (center S) e (f x) < cw (center S) e (f y) := by
    intro x hx y hy hxy
    have hne : x ≠ y := by rintro rfl; exact lt_irrefl _ hxy
    by_cases hxa : x = a
    · have hya : y ≠ a := fun h => hne (hxa.trans h.symm)
      rw [hfo y hya]
      exact (hloc x hx y hy hne.symm).2 hxy
    · rw [hfo x hxa]
      exact (hloc y hy x hx hne).1 hxy
  have hpair : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      (cw (center S) e u < cw (center S) e v ∧
        cw (center S) e (f u) < cw (center S) e (f v)) ∨
      (cw (center S) e v < cw (center S) e u ∧
        cw (center S) e (f v) < cw (center S) e (f u)) := by
    intro u hu v hv' huv
    have : cw (center S) e u ≠ cw (center S) e v := fun h => huv (fc_theta_inj hCS hu hv' h)
    rcases lt_or_gt_of_ne this with h | h
    · exact Or.inl ⟨h, hop u hu v hv' h⟩
    · exact Or.inr ⟨h, hop v hv' u hu h⟩
  refine ⟨hf, fun x hx => ?_⟩
  have hne : (S.erase x).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx]; omega
  obtain ⟨hym, hmin⟩ := fc_next_spec hne
  obtain ⟨hyx, hy⟩ := Finset.mem_erase.1 hym
  symm
  apply fc_next_eq hCT
    (Finset.mem_erase.2 ⟨fun h => hyx (hf.injOn hy hx h), hfT _ hy⟩)
  intro z' hz'
  obtain ⟨hz'x, hz'T⟩ := Finset.mem_erase.1 hz'
  obtain ⟨z, hz, rfl⟩ := hf.surjOn hz'T
  have hzx : z ≠ x := by rintro rfl; exact hz'x rfl
  rw [hc]
  by_cases hzy : z = cwNext S x
  · rw [hzy]
  have hle := hmin z (Finset.mem_erase.2 ⟨hzx, hz⟩)
  obtain ⟨b1, b2⟩ := hbd (cwNext S x)
  obtain ⟨b3, b4⟩ := hbd z
  obtain ⟨b5, b6⟩ := hbd (f (cwNext S x))
  obtain ⟨b7, b8⟩ := hbd (f z)
  rcases hpair x hx _ hy (Ne.symm hyx) with ⟨o1, i1⟩ | ⟨o1, i1⟩ <;>
  rcases hpair x hx z hz (Ne.symm hzx) with ⟨o2, i2⟩ | ⟨o2, i2⟩ <;>
  rcases hpair _ hy z hz (Ne.symm hzy) with ⟨o3, i3⟩ | ⟨o3, i3⟩ <;>
  rcases fasf_cw_cases (center S) e x (cwNext S x) with ⟨p1, q1⟩ | ⟨p1, q1⟩ <;>
  rcases fasf_cw_cases (center S) e x z with ⟨p2, q2⟩ | ⟨p2, q2⟩ <;>
  rcases fasf_cw_cases (center S) e (f x) (f (cwNext S x)) with ⟨p3, q3⟩ | ⟨p3, q3⟩ <;>
  rcases fasf_cw_cases (center S) e (f x) (f z) with ⟨p4, q4⟩ | ⟨p4, q4⟩ <;>
  linarith

/-! ## Facts about the intermediate set -/

/-- For a five-robot asymmetric middle configuration `FiveAsymMiddle A w p`, the antipodal foot `antiFoot A w` is not in `A.erase w`. Indeed, `hm` puts `antiFoot A w` in both the external part `extPts (fiveAsymMid A w)` and the internal part `intPts (fiveAsymMid A w)`, whose defining filters exclude each other. -/
private theorem fasf_haext {A : Finset P} {w p : P} (hm : FiveAsymMiddle A w p) :
    antiFoot A w ∉ A.erase w := by
  intro h
  have h1 : antiFoot A w ∈ extPts (fiveAsymMid A w) := by rw [hm.external]; exact h
  have h2 : antiFoot A w ∈ intPts (fiveAsymMid A w) := by
    rw [hm.internal]; exact Finset.mem_singleton_self _
  exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2

/-- Erasing `antiFoot A w` from the intermediate set `fiveAsymMid A w` recovers `A.erase w`, for `hm : FiveAsymMiddle A w p`. This is `Finset.erase_insert` once `fasf_haext` says the erased point is not already in `A.erase w`. -/
private theorem fasf_erase {A : Finset P} {w p : P} (hm : FiveAsymMiddle A w p) :
    (fiveAsymMid A w).erase (antiFoot A w) = A.erase w :=
  Finset.erase_insert (fasf_haext hm)

/-- For `hm : FiveAsymMiddle A w p`, the principal point `p` is not in `A.erase w`. In either case of `hm.principal_sector`, the clockwise-angle condition on `p` relative to `w` would contradict itself, in the second case via `cw (center A) p p = 0` and nonnegativity of the clockwise angle from `p` to `w`. -/
private theorem fasf_hpext {A : Finset P} {w p : P} (hm : FiveAsymMiddle A w p) :
    p ∉ A.erase w := by
  intro hp
  rcases hm.principal_sector with h | h
  · exact lt_irrefl _ (h p hp)
  · have h' := h p hp
    rw [fc_cw_self] at h'
    linarith [(fc_cw_mem (center A) p w).1]

/-- For `hm : FiveAsymMiddle A w p`, the external points of `fiveAsymMid A w` together with its principal relocation form the projected five-point set: `extPts (fiveAsymMid A w) ∪ principalReloc (fiveAsymMid A w) = insert p (A.erase w)`, by the `external` and `principal` components of `hm`. -/
private theorem fasf_union {A : Finset P} {w p : P} (hm : FiveAsymMiddle A w p) :
    extPts (fiveAsymMid A w) ∪ principalReloc (fiveAsymMid A w) = insert p (A.erase w) := by
  rw [hm.external, hm.principal, Finset.union_comm, ← Finset.insert_eq]

/-- For `hm : FiveAsymMiddle A w p`, the prime set of the intermediate set is the projected five-point set, `primeSet (fiveAsymMid A w) = insert p (A.erase w)`. Since `hm.middle_ready` holds, `primeSet` unfolds to the union computed in `fasf_union`. -/
private theorem fasf_prime {A : Finset P} {w p : P} (hm : FiveAsymMiddle A w p) :
    primeSet (fiveAsymMid A w) = insert p (A.erase w) := by
  unfold primeSet
  rw [if_pos hm.middle_ready]
  exact fasf_union hm

/-- For `hm : FiveAsymMiddle A w p`, the principal point `p` lies in the same main sector as `antiFoot A w` relative to the remaining points `(fiveAsymMid A w).erase (antiFoot A w)`, centred at `center (fiveAsymMid A w)`. The centre is that of `A`, and `antiFoot A w` has the same argument about `center A` as `w`, so this is `hm.principal_sector` transported along `fasf_erase` and `hm.middle_center`. -/
private theorem fasf_sector {A : Finset P} {w p : P} (hm : FiveAsymMiddle A w p) :
    SameSector (center (fiveAsymMid A w)) ((fiveAsymMid A w).erase (antiFoot A w))
      (antiFoot A w) p := by
  have hrA : 0 < radius A := by rw [← hm.middle_radius]; exact ft_radius_pos hm.middle_valid
  have harg : argAt (center A) (antiFoot A w) = argAt (center A) w := by
    by_cases hwc : w = center A
    · have : antiFoot A w = center A := by simp [antiFoot, hwc]
      rw [this, hwc]
    · have hd : 0 < dist w (center A) := dist_pos.2 hwc
      apply mlg_arg (t := radius A / 3 / dist w (center A))
        (div_pos (div_pos hrA (by norm_num)) hd)
      rw [antiFoot, add_sub_cancel_left]
  rw [fasf_erase hm, hm.middle_center]
  have hcw1 : ∀ y, cw (center A) (antiFoot A w) y = cw (center A) w y := fun y => by
    unfold cw; rw [harg]
  have hcw2 : ∀ y, cw (center A) y (antiFoot A w) = cw (center A) y w := fun y => by
    unfold cw; rw [harg]
  rcases hm.principal_sector with h | h
  · left; intro e he; simp only [hcw1]; exact h e he
  · right; intro e he; rw [hcw2]; exact h e he

/-! ## The principal singleton in a larger analogy class -/

/-- If `p ∈ T` and another point `q ∈ analogyClass T p` with `q ≠ p`, then the singleton `{p}` is a proper subset of an analogy class of `T`, namely `analogyClass T p` itself, which contains both `p` and the distinct point `q`. -/
private theorem fasf_class {T : Finset P} {p q : P} (hpT : p ∈ T) (hq : q ∈ analogyClass T p)
    (hqp : q ≠ p) : ∃ C, IsAnalogyClass T C ∧ ({p} : Finset P) ⊂ C := by
  have hpC : p ∈ analogyClass T p := by
    show p ∈ T.filter (fun y => mu T y = mu T p)
    rw [Finset.mem_filter]
    exact ⟨hpT, rfl⟩
  refine ⟨analogyClass T p, ⟨p, hpT, rfl⟩, ?_⟩
  rw [Finset.ssubset_iff_of_subset (Finset.singleton_subset_iff.2 hpC)]
  exact ⟨q, hq, by simpa using hqp⟩

/-- In a five-point equiangular set `T`, every point lies in an analogy class properly containing its singleton. Equiangularity makes all `alphaSeq T` values equal, hence all `mu T` values equal, so any other point `q` of `T` (one exists since `T.card = 5` and `p ∈ T`) lies in `analogyClass T p`, and `fasf_class` applies. -/
private theorem fasf_equi_class {T : Finset P} {p : P} (hpT : p ∈ T) (hcard : T.card = 5)
    (he : IsEquiangular T) : ∃ C, IsAnalogyClass T C ∧ ({p} : Finset P) ⊂ C := by
  have hcard1 : (T.image (alphaSeq T)).card = 1 := he
  obtain ⟨s, hs⟩ := Finset.card_eq_one.1 hcard1
  have hall : ∀ x ∈ T, alphaSeq T x = s := fun x hx =>
    Finset.mem_singleton.1 (by rw [← hs]; exact Finset.mem_image_of_mem _ hx)
  obtain ⟨q, hq⟩ : (T.erase p).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hpT, hcard]; norm_num
  have hqT : q ∈ T := Finset.mem_of_mem_erase hq
  apply fasf_class hpT (q := q) _ (Finset.ne_of_mem_erase hq)
  show q ∈ T.filter (fun y => mu T y = mu T p)
  rw [Finset.mem_filter]
  refine ⟨hqT, ?_⟩
  unfold mu betaSeq
  rw [hall q hqT, hall p hpT]

/-! ## The target of the internal point on the axis -/

/-- If `hm : FiveAsymMiddle A w p`, `v` is an axis of the projected set `insert p (A.erase w)`, and `p` is fixed by reflection in that axis (`reflect (center (insert p (A.erase w))) v p = p`), then the target of the internal point `antiFoot A w` in the intermediate set is `p`. The mean-angle target map of the projected set fixes points on an axis, and composing it with the order isomorphism `fasf_move_iso` moving `antiFoot A w` to `p` gives a target map of `fiveAsymMid A w`. -/
private theorem fasf_target_axis {A : Finset P} {w p v : P} (hm : FiveAsymMiddle A w p)
    (hv : IsAxis (insert p (A.erase w)) v)
    (hfix : reflect (center (insert p (A.erase w))) v p = p) :
    target (fiveAsymMid A w) (antiFoot A w) = p := by
  have hTv : IsValid (insert p (A.erase w)) := hm.projected_valid
  have hTsec := hm.projected_sec
  have hrT : 0 < radius (insert p (A.erase w)) := ft_radius_pos hTv
  have hpT : p ∈ insert p (A.erase w) := Finset.mem_insert_self _ _
  have hon : OnSomeAxis (insert p (A.erase w)) p := ⟨v, hv, fasf_line hfix⟩
  obtain ⟨σT, φ, τ', hτT⟩ := symMeanTarget_isTargetMap hTv hTsec ⟨v, hv⟩
  dsimp only at hτT
  obtain ⟨-, -, hτ', -, hcase⟩ := hτT
  have hPT : primeSet (insert p (A.erase w)) = insert p (A.erase w) := acc_primeSet hrT hTsec
  rw [hPT] at hτ' hcase
  have hfixτ : ∀ x ∈ insert p (A.erase w), OnSomeAxis (insert p (A.erase w)) x → τ' x = x := by
    rcases hcase with ⟨hn, -⟩ | ⟨hn, -⟩ | ⟨-, -, h⟩ | ⟨-, hn, -⟩
    · exact absurd ⟨v, hv⟩ hn
    · exact absurd ⟨v, hv⟩ hn
    · exact h
    · exact absurd ⟨p, hpT, hon⟩ hn
  have haM : antiFoot A w ∈ fiveAsymMid A w := Finset.mem_insert_self _ _
  have hσiso : IsOrderIso (fiveAsymMid A w) (insert p (A.erase w))
      (fasfMove (antiFoot A w) p) := by
    apply fasf_move_iso hm.middle_valid.2.1 hTv.2.1
      (hm.projected_center.trans hm.middle_center.symm) haM
      (by rw [hm.middle_card]; norm_num) (by rw [fasf_erase hm])
      (by rw [fasf_erase hm]; exact fasf_hpext hm) (fasf_sector hm)
    · simp [fasfMove]
    · intro x hx; simp [fasfMove, hx]
  rw [hm.projected_center, hm.projected_radius, hm.projected_card] at hτ'
  have hτM : IsTargetMap (fiveAsymMid A w) (fun x => τ' (fasfMove (antiFoot A w) p x)) := by
    refine ⟨fasfMove (antiFoot A w) p, φ, τ', ?_⟩
    dsimp only
    rw [fasf_prime hm, hm.middle_center, hm.middle_radius, hm.middle_card]
    refine ⟨hσiso, ?_, hτ', fun x _ => rfl,
      Or.inr (Or.inr (Or.inl ⟨⟨v, hv⟩, ⟨p, hpT, hon⟩, hfixτ⟩))⟩
    intro x hx
    rw [hm.external] at hx
    have hxa : x ≠ antiFoot A w := fun h => fasf_haext hm (h ▸ hx)
    simp [fasfMove, hxa]
  have heq := target_eq_of_isTargetMap_axis hm.middle_valid
    (by rw [fasf_prime hm]; exact ⟨v, hv⟩) hτM _ haM
  rw [heq]
  have hmv : fasfMove (antiFoot A w) p (antiFoot A w) = p := if_pos rfl
  show τ' (fasfMove (antiFoot A w) p (antiFoot A w)) = p
  rw [hmv]
  exact hfixτ p hpT hon

/-! ## The tentative finish set -/

/-- If `hm : FiveAsymMiddle A w p` and the projected set `insert p (A.erase w)` is equiangular or bi-aperiodic, then the tentative finish set of `fiveAsymMid A w` is `{p}`. Either `{p}` is a proper subset of an analogy class of the projected set, or `fasf_target_axis` (via the axis supplied by `lcl_bi_axis` in the bi-aperiodic case) gives `target (fiveAsymMid A w) (antiFoot A w) = p`, so the internal point's target is the singleton `{p}`. -/
private theorem fasf_tentative {A : Finset P} {w p : P} (hm : FiveAsymMiddle A w p)
    (hT : IsEquiangular (insert p (A.erase w)) ∨ IsBiAperiodic (insert p (A.erase w))) :
    tentativeFinish (fiveAsymMid A w) = {p} := by
  unfold tentativeFinish
  rw [fasf_union hm, hm.principal]
  by_cases hcls : ∃ C, IsAnalogyClass (insert p (A.erase w)) C ∧ ({p} : Finset P) ⊂ C
  · rw [if_pos hcls]
  rw [if_neg hcls]
  have hpT : p ∈ insert p (A.erase w) := Finset.mem_insert_self _ _
  have htg : target (fiveAsymMid A w) (antiFoot A w) = p := by
    rcases hT with he | hb
    · exact absurd (fasf_equi_class hpT hm.projected_card he) hcls
    · obtain ⟨v, hv, hcl⟩ := lcl_bi_axis hm.projected_valid hm.projected_sec hb
      by_cases hfix : reflect (center (insert p (A.erase w))) v p = p
      · exact fasf_target_axis hm hv hfix
      · exact absurd (fasf_class hpT (by rw [hcl p hpT]; simp) hfix) hcls
  rw [hm.internal, Finset.image_singleton, htg]
  exact ite_self _

/-- A symmetric principal configuration keeps the principal point as its finish point. -/
theorem five_asym_symmetric_finish {A : Finset P} {w p : P}
    (hm : FiveAsymMiddle A w p)
    (hT : IsEquiangular (insert p (A.erase w)) ∨ IsBiAperiodic (insert p (A.erase w))) :
    finishSet5 (fiveAsymMid A w) = {p} ∧ IsRelocation (fiveAsymMid A w) {p} := by
  have hPr : principalReloc (fiveAsymMid A w) = {p} := hm.principal
  have hTU' : extPts (fiveAsymMid A w) ∪ {p} = insert p (A.erase w) := by
    rw [← hPr]; exact fasf_union hm
  have hTv : IsValid (insert p (A.erase w)) := hm.projected_valid
  have hTsec : ∀ x ∈ insert p (A.erase w), OnSEC (insert p (A.erase w)) x := hm.projected_sec
  have hTc : (insert p (A.erase w)).card = 5 := hm.projected_card
  -- the principal singleton is a relocation
  have hrel : IsRelocation (fiveAsymMid A w) {p} := by
    have hex : ∃ R, IsPrincipalRelocation (fiveAsymMid A w) R := by
      by_contra h
      have h0 := hPr
      unfold principalReloc at h0
      rw [dif_neg h] at h0
      exact (Finset.singleton_ne_empty p) h0.symm
    have hP : IsPrincipalRelocation (fiveAsymMid A w) (principalReloc (fiveAsymMid A w)) := by
      unfold principalReloc
      rw [dif_pos hex]
      exact Classical.choose_spec hex
    rw [hPr] at hP
    exact hP.1
  have htf := fasf_tentative hm hT
  have hUni : ¬ IsUniAperiodic (insert p (A.erase w)) := by
    rintro ⟨hap, hne⟩
    rcases hT with he | hb
    · have h1 : period (insert p (A.erase w)) = 1 := he
      have h2 : period (insert p (A.erase w)) = (insert p (A.erase w)).card := hap
      omega
    · exact hne hb.2
  have hF5 : finishSet5 (fiveAsymMid A w) = finishSet (fiveAsymMid A w) := by
    simp only [finishSet5, fasf_union hm, hPr, hTU']
    rw [if_neg (fun h => hUni h.2.1), if_neg (fun h => absurd h.2.2.1 (by simp))]
  have hnot : ¬ (IsLocked (insert p (A.erase w)) ∧ IsUnlocking (insert p (A.erase w)) {p} ∧
      FinishOverride (fiveAsymMid A w) {p}) := by
    rintro ⟨hl, hu, -⟩
    rcases hT with he | hb
    · have h1 : period (insert p (A.erase w)) = 1 := he
      have h2 : period (insert p (A.erase w)) = (insert p (A.erase w)).card :=
        locked_sec_aperiodic hTv hTsec hl
      omega
    · have := mllb_unlocking_class_two hTv hTsec hb.2 hu
      simp at this
  refine ⟨?_, hrel⟩
  rw [hF5]
  simp only [finishSet, htf, hTU']
  rw [if_neg hnot]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
