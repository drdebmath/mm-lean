module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets

@[expose] public section

/-!
# Cardinalities of occupied sectors

Proof of Flocchini2017Uniform (arXiv) Proposition 4.1.9: in a Valid and Ready set `S`, either
every occupied sector holds exactly one internal point or every occupied sector holds exactly two.

Proof. `IsReady` gives a relocation `R = f(I(S))` that is an analogy class of `T = E(S) ∪ R`
(all of `T` on `SEC(S)`, same centre: `ft_center_radius`). Through `f` and the sector starts of
`AsyncCircleFrameReloc` (`fr_start_sector`, `fr_sameSector_start`, `fr_sameSector_of`) the
internal points of the sector started by `a ∈ E(S)` correspond to the points of `R` in that
sector, i.e. the maximal run of `R` after `a` in the clockwise order of `T`. Shifting the start
point of the clockwise angle sequence rotates it (`osc_alpha_rot`), so two analogous points
(`α^(y) = α^(x)` or `α^(y) = reverse α^(x)`) see their clockwise and counterclockwise neighbours
with the same analogy classes, possibly swapped (`osc_mu_of_alpha`, `osc_mu_of_rev`). Hence the
number of immediate neighbours in `R` is the same for every point of `R`: two would close `R`
under `cwNext` and force `E(S) ⊆ R`, impossible; one gives runs of length two; zero gives runs of
length one.

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform arXiv, Proposition 4.1.9, PDF p. 23 | `fsc_occupied_sector_count` | PROVED |
| (helper) the clockwise sequence: shift, period, rank order, onto `T` | `osc_seq_add`, `osc_seq_mod`, `osc_seq_lt`, `osc_seq_inj`, `osc_seq_surj` | PROVED |
| (helper) angle sequence of a shifted start is a rotation; analogous points | `osc_alpha_rot`, `osc_mu_of_alpha`, `osc_mu_of_rev`, `osc_alpha_cases` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Iterating `cwSeq T` is additive in the step count: stepping `j` times from the point `cwSeq T x i` already reached after `i` steps from `x` gives the same point as stepping `i + j` times directly from `x`. No hypothesis on `T` or `x` is needed, since `cwSeq` is by definition iteration of `cwNext T`. -/
theorem osc_seq_add (T : Finset P) (x : P) (i j : ℕ) :
    cwSeq T (cwSeq T x i) j = cwSeq T x (i + j) := by
  show (cwNext T)^[j] ((cwNext T)^[i] x) = (cwNext T)^[i + j] x
  rw [add_comm, Function.iterate_add_apply]

/-- The clockwise sequence `cwSeq T x` is periodic with period `T.card` when `T` is not co-radial (`hC`) and `x ∈ T` (`hx`): stepping `m` times gives the same point as stepping `m % T.card` times. -/
theorem osc_seq_mod {T : Finset P} (hC : ¬ IsCoRadial T) {x : P} (hx : x ∈ T) (m : ℕ) :
    cwSeq T x (m % T.card) = cwSeq T x m := by
  have hp : Function.IsPeriodicPt (cwNext T) T.card x := fc_seq_card hC hx
  exact hp.iterate_mod_apply m

/-- Order reflection for the clockwise angles around `center T`: if `T` is not co-radial (`hC`), `x ∈ T` (`hx`), and the indices `i` and `j` are both below `T.card` (`hi`, `hj`), then `cw (center T) x (cwSeq T x j) ≤ cw (center T) x (cwSeq T x i)` implies `j ≤ i`. The angle bound is measured from the start point `x`, not from the centre alone. -/
theorem osc_seq_le_of_le {T : Finset P} (hC : ¬ IsCoRadial T) {x : P} (hx : x ∈ T) {i j : ℕ}
    (hj : j < T.card) (hi : i < T.card)
    (h : cw (center T) x (cwSeq T x j) ≤ cw (center T) x (cwSeq T x i)) : j ≤ i := by
  have hsub : (T.filter fun z => cw (center T) x z < cw (center T) x (cwSeq T x j)) ⊆
      T.filter fun z => cw (center T) x z < cw (center T) x (cwSeq T x i) := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lt_of_lt_of_le hz.2 h⟩
  have := Finset.card_le_card hsub
  rwa [fc_seq_rank hC hx j hj, fc_seq_rank hC hx i hi] at this

/-- The clockwise angles strictly increase along `cwSeq T x`: if `T` is not co-radial (`hC`), `x ∈ T` (`hx`), `i < j` (`hij`) and `j < T.card` (`hj`), then the clockwise angle from `x` to `cwSeq T x i` is strictly less than that from `x` to `cwSeq T x j`, both around `center T`. -/
theorem osc_seq_lt {T : Finset P} (hC : ¬ IsCoRadial T) {x : P} (hx : x ∈ T) {i j : ℕ}
    (hij : i < j) (hj : j < T.card) :
    cw (center T) x (cwSeq T x i) < cw (center T) x (cwSeq T x j) := by
  by_contra h
  have := osc_seq_le_of_le hC hx hj (lt_trans hij hj) (not_lt.1 h)
  omega

/-- `cwSeq T x` is injective on indices below `T.card`: if `T` is not co-radial (`hC`), `x ∈ T` (`hx`), `i < T.card` (`hi`), `j < T.card` (`hj`), and `cwSeq T x i = cwSeq T x j`, then `i = j`. -/
theorem osc_seq_inj {T : Finset P} (hC : ¬ IsCoRadial T) {x : P} (hx : x ∈ T) {i j : ℕ}
    (hi : i < T.card) (hj : j < T.card) (h : cwSeq T x i = cwSeq T x j) : i = j := by
  have h1 := fc_seq_rank hC hx i hi
  rw [h, fc_seq_rank hC hx j hj] at h1
  exact h1.symm

/-- `cwSeq T x` reaches every point of `T` within `T.card` steps: if `T` is not co-radial (`hC`), `x ∈ T` (`hx`) and `z ∈ T` (`hz`), then some `i < T.card` satisfies `cwSeq T x i = z`. -/
theorem osc_seq_surj {T : Finset P} (hC : ¬ IsCoRadial T) {x : P} (hx : x ∈ T) {z : P}
    (hz : z ∈ T) : ∃ i, i < T.card ∧ cwSeq T x i = z := by
  have hsub : (Finset.range T.card).image (cwSeq T x) ⊆ T := by
    intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    exact fc_seq_mem hx i
  have hcard : T.card ≤ ((Finset.range T.card).image (cwSeq T x)).card := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj h
      exact osc_seq_inj hC hx (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  rw [← heq] at hz
  obtain ⟨i, hi, h⟩ := Finset.mem_image.1 hz
  exact ⟨i, Finset.mem_range.1 hi, h⟩

/-- The clockwise angle sequence `alphaSeq T x` has one entry for each point of `T`: its length is `T.card`. This holds for every `T` and `x`, with no hypothesis on `T`. -/
theorem osc_alpha_len (T : Finset P) (x : P) : (alphaSeq T x).length = T.card := by
  simp [alphaSeq]

/-- Shifting the start point rotates the angle sequence: if `T` is not co-radial (`hC`) and `x ∈ T` (`hx`), then the clockwise angle sequence started at `cwSeq T x i` is `(alphaSeq T x).rotate i`, the rotation of the sequence started at `x` by `i` entries. -/
theorem osc_alpha_rot {T : Finset P} (hC : ¬ IsCoRadial T) {x : P} (hx : x ∈ T) (i : ℕ) :
    alphaSeq T (cwSeq T x i) = (alphaSeq T x).rotate i := by
  apply List.ext_getElem
  · simp [alphaSeq]
  · intro j h1 h2
    rw [List.getElem_rotate]
    simp only [alphaSeq, List.getElem_ofFn, List.length_ofFn]
    rw [osc_alpha_len] at h1
    rw [osc_seq_add, osc_seq_add, fc_seq_succ T x ((j + i) % T.card), osc_seq_mod hC hx,
      ← fc_seq_succ, add_comm j i, add_assoc]

/-- Points with the same clockwise angle sequence have the same `mu` at corresponding clockwise positions: if `T` is not co-radial (`hC`), `x ∈ T` (`hx`), `y ∈ T` (`hy`) and `alphaSeq T y = alphaSeq T x` (`h`), then for every `i`, `mu T (cwSeq T y i) = mu T (cwSeq T x i)`. Here `mu` is the lexicographically smaller of the clockwise and counterclockwise (`reverse`ed) angle sequences. -/
theorem osc_mu_of_alpha {T : Finset P} (hC : ¬ IsCoRadial T) {x y : P} (hx : x ∈ T) (hy : y ∈ T)
    (h : alphaSeq T y = alphaSeq T x) (i : ℕ) : mu T (cwSeq T y i) = mu T (cwSeq T x i) := by
  unfold mu betaSeq
  rw [osc_alpha_rot hC hy, osc_alpha_rot hC hx, h]

/-- Points whose clockwise angle sequences are reverses of each other have swapped `mu` values at the immediate clockwise and counterclockwise neighbours: if `T` is not co-radial (`hC`), `2 ≤ T.card` (`h2`), `x ∈ T` (`hx`), `y ∈ T` (`hy`) and `alphaSeq T y = (alphaSeq T x).reverse` (`h`), then `mu T (cwSeq T y 1) = mu T (cwSeq T x (T.card - 1))` and `mu T (cwSeq T y (T.card - 1)) = mu T (cwSeq T x 1)`. The hypothesis `h2` makes both indices `1` and `T.card - 1` positive and below `T.card`, so they are genuine steps away from the start point. -/
theorem osc_mu_of_rev {T : Finset P} (hC : ¬ IsCoRadial T) (h2 : 2 ≤ T.card) {x y : P}
    (hx : x ∈ T) (hy : y ∈ T) (h : alphaSeq T y = (alphaSeq T x).reverse) :
    mu T (cwSeq T y 1) = mu T (cwSeq T x (T.card - 1)) ∧
      mu T (cwSeq T y (T.card - 1)) = mu T (cwSeq T x 1) := by
  unfold mu betaSeq
  rw [osc_alpha_rot hC hy, osc_alpha_rot hC hy, osc_alpha_rot hC hx, osc_alpha_rot hC hx, h,
    List.rotate_reverse, List.rotate_reverse, osc_alpha_len,
    Nat.mod_eq_of_lt (show 1 < T.card by omega),
    Nat.mod_eq_of_lt (show T.card - 1 < T.card by omega),
    show T.card - (T.card - 1) = 1 by omega, List.reverse_reverse, List.reverse_reverse]
  exact ⟨min_comm _ _, min_comm _ _⟩

/-- Equal `mu` values force the clockwise angle sequences to agree up to reversal: if `mu T x = mu T y` (`h`), then either `alphaSeq T y = alphaSeq T x` or `alphaSeq T y = (alphaSeq T x).reverse`. No hypothesis on `T`, `x` or `y` is needed, since `mu T z` is by definition the smaller of `alphaSeq T z` and its reverse. -/
theorem osc_alpha_cases {T : Finset P} {x y : P} (h : mu T x = mu T y) :
    alphaSeq T y = alphaSeq T x ∨ alphaSeq T y = (alphaSeq T x).reverse := by
  unfold mu betaSeq at h
  rcases min_choice (alphaSeq T x) (alphaSeq T x).reverse with hx | hx <;>
    rcases min_choice (alphaSeq T y) (alphaSeq T y).reverse with hy | hy <;>
    rw [hx, hy] at h
  · exact Or.inl h.symm
  · right; rw [h, List.reverse_reverse]
  · right; rw [← h]
  · left; rw [← List.reverse_reverse (alphaSeq T y), ← h, List.reverse_reverse]

/-- Every occupied sector holds one internal point, or every occupied sector holds two. -/
theorem fsc_occupied_sector_count {S : Finset P} (hS : IsValid S) (hR : IsReady S) :
    (∀ x ∈ intPts S, ((intPts S).filter fun y => SameSector (center S) (extPts S) x y).card = 1) ∨
      (∀ x ∈ intPts S,
        ((intPts S).filter fun y => SameSector (center S) (extPts S) x y).card = 2) := by
  by_cases hI : (intPts S).Nonempty
  swap
  · left; intro x hx; exact absurd ⟨x, hx⟩ hI
  have hSn : S.Nonempty := fr_valid_ne hS
  obtain ⟨R, ⟨f, hf, hRf⟩, r, hrT, hRr⟩ := hR.2
  have hTv := std_relocation_valid hS ⟨f, hf, hRf⟩
  set T := extPts S ∪ R with hT
  have hET : ∀ e ∈ extPts S, e ∈ T := fun e he => Finset.mem_union_left _ he
  have hRT : ∀ p ∈ R, p ∈ T := fun p hp => Finset.mem_union_right _ hp
  have hon : ∀ t ∈ T, OnSEC S t := by rw [hT, hRf]; exact fc_union_onSEC hf
  have hcT : center T = center S :=
    (ft_center_radius hSn (fun e he => hET e he) hon).1
  have hC : ¬ IsCoRadial T := hTv.1.2.1
  have hn : 5 ≤ T.card := hTv.1.1
  have hE : ∀ e ∈ extPts S, dist e (center S) = radius S := fun e he => (fc_ext_mem he).2
  have h2 := fr_ext_two hS
  have hdisj : ∀ p ∈ R, p ∉ extPts S := by
    intro p hp
    rw [hRf] at hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hp
    exact fr_sameSector_ne (hf.2 y hy).2
  have hfR : ∀ y ∈ intPts S, f y ∈ R := fun y hy => by
    rw [hRf]; exact Finset.mem_image_of_mem f hy
  have hlt : ∀ a ∈ T, ∀ i j, i < j → j < T.card →
      cw (center S) a (cwSeq T a i) < cw (center S) a (cwSeq T a j) := by
    intro a ha i j hij hj
    rw [← hcT]; exact osc_seq_lt hC ha hij hj
  have hle : ∀ a ∈ T, ∀ i j, i ≤ j → j < T.card →
      cw (center S) a (cwSeq T a i) ≤ cw (center S) a (cwSeq T a j) := by
    intro a ha i j hij hj
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (hlt a ha i j h hj).le
  have hG1 : ∀ a ∈ extPts S, ∀ i j, i < T.card → j < T.card → 1 ≤ j →
      cwSeq T a j ∈ extPts S → fr_IsStart (center S) (extPts S) a (cwSeq T a i) → i < j := by
    intro a ha i j hi hj hj1 hjE hst
    have haT := hET a ha
    have hne : cwSeq T a j ≠ a := by
      intro h
      have := osc_seq_inj hC haT hj (by omega : 0 < T.card)
        (show cwSeq T a j = cwSeq T a 0 from h)
      omega
    have hgap := (fr_gap_spec hE ha (h2 a ha)).2.2.2 _ (Finset.mem_erase.2 ⟨hne, hjE⟩)
    have hlt' := (fr_isStart_iff hE ha (h2 a ha) _).1 hst
    by_contra hji
    have := hle a haT j i (by omega) hi
    linarith
  have hG2 : ∀ a ∈ extPts S, ∀ i, i < T.card →
      (∀ j, 1 ≤ j → j ≤ i → cwSeq T a j ∉ extPts S) →
      fr_IsStart (center S) (extPts S) a (cwSeq T a i) := by
    intro a ha i hi hno
    have haT := hET a ha
    rw [fr_isStart_iff hE ha (h2 a ha)]
    obtain ⟨b, hb, hbg⟩ := (fr_gap_spec hE ha (h2 a ha)).2.2.1
    obtain ⟨hba, hbE⟩ := Finset.mem_erase.1 hb
    obtain ⟨j, hj, rfl⟩ := osc_seq_surj hC haT (hET _ hbE)
    have hj0 : j ≠ 0 := by
      rintro rfl
      exact hba rfl
    have hij : i < j := by
      by_contra h
      exact hno j (by omega) (by omega) hbE
    rw [← hbg]
    exact hlt a haT i j hij hj
  have hgenI : ∀ z ∈ intPts S, ∀ e ∈ extPts S, argAt (center S) e ≠ argAt (center S) z :=
    fun z hz => fr_gen_int hS hz
  have hcount : ∀ x ∈ intPts S, ∀ a, fr_IsStart (center S) (extPts S) a x →
      ((intPts S).filter fun y => SameSector (center S) (extPts S) x y).card =
        (R.filter fun p => fr_IsStart (center S) (extPts S) a p).card := by
    intro x hx a hxa
    have ha := hxa.1
    have hfil : ((intPts S).filter fun y => SameSector (center S) (extPts S) x y) =
        (intPts S).filter fun y => fr_IsStart (center S) (extPts S) a y := by
      apply Finset.filter_congr
      intro y hy
      constructor
      · intro hs
        exact (fr_sameSector_start hE h2 (hgenI x hx) (hgenI y hy) hs a).1 hxa
      · intro hya
        rcases le_total (cw (center S) a x) (cw (center S) a y) with hxy | hxy
        · exact Or.inl (fr_sameSector_of hE ha (h2 a ha) (hgenI x hx a ha) hxy
            ((fr_isStart_iff hE ha (h2 a ha) y).1 hya))
        · exact Or.inr (fr_sameSector_of hE ha (h2 a ha) (hgenI y hy a ha) hxy
            ((fr_isStart_iff hE ha (h2 a ha) x).1 hxa))
    have hinj : Set.InjOn f
        ↑((intPts S).filter fun y => fr_IsStart (center S) (extPts S) a y) :=
      hf.1.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
    rw [hfil, ← Finset.card_image_of_injOn hinj]
    congr 1
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, hRf]
    constructor
    · rintro ⟨y, ⟨hy, hya⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, (fr_start_sector hS hf hy a).1 hya⟩
    · rintro ⟨⟨y, hy, rfl⟩, hya⟩
      exact ⟨y, ⟨hy, (fr_start_sector hS hf hy a).2 hya⟩, rfl⟩
  have hfirst : ∀ x ∈ intPts S, ∀ a, fr_IsStart (center S) (extPts S) a x →
      cwSeq T a 1 ∈ R := by
    intro x hx a hxa
    have ha := hxa.1
    have haT := hET a ha
    obtain ⟨i, hi, hfi⟩ := osc_seq_surj hC haT (hRT _ (hfR x hx))
    have hst : fr_IsStart (center S) (extPts S) a (cwSeq T a i) := by
      rw [hfi]; exact (fr_start_sector hS hf hx a).1 hxa
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact hdisj _ (hfR x hx) (by rw [← hfi]; exact ha)
    rcases Finset.mem_union.1 (fc_seq_mem haT 1) with h1 | h1
    · have := hG1 a ha i 1 hi (by omega) le_rfl h1 hst
      omega
    · exact h1
  have hmem : ∀ z, z ∈ R ↔ z ∈ T ∧ mu T z = mu T r := by
    intro z
    rw [hRr]
    exact Finset.mem_filter
  have hmemR : ∀ z ∈ T, ∀ w ∈ T, mu T z = mu T w → (z ∈ R ↔ w ∈ R) := by
    intro z hz w hw h
    rw [hmem, hmem, h]
    exact ⟨fun h' => ⟨hw, h'.2⟩, fun h' => ⟨hz, h'.2⟩⟩
  have hkey : ∀ x ∈ R, ∀ y ∈ R,
      ((cwSeq T x 1 ∈ R ∧ cwSeq T x (T.card - 1) ∈ R) →
        (cwSeq T y 1 ∈ R ∧ cwSeq T y (T.card - 1) ∈ R)) ∧
      ((cwSeq T x 1 ∈ R ∨ cwSeq T x (T.card - 1) ∈ R) →
        (cwSeq T y 1 ∈ R ∨ cwSeq T y (T.card - 1) ∈ R)) := by
    intro x hx y hy
    have hxT := hRT x hx
    have hyT := hRT y hy
    have hmu : mu T x = mu T y := ((hmem x).1 hx).2.trans ((hmem y).1 hy).2.symm
    rcases osc_alpha_cases hmu with h | h
    · have e1 := hmemR _ (fc_seq_mem hyT 1) _ (fc_seq_mem hxT 1) (osc_mu_of_alpha hC hxT hyT h 1)
      have e2 := hmemR _ (fc_seq_mem hyT (T.card - 1)) _ (fc_seq_mem hxT (T.card - 1))
        (osc_mu_of_alpha hC hxT hyT h (T.card - 1))
      tauto
    · obtain ⟨m1, m2⟩ := osc_mu_of_rev hC (by omega) hxT hyT h
      have e1 := hmemR _ (fc_seq_mem hyT 1) _ (fc_seq_mem hxT _) m1
      have e2 := hmemR _ (fc_seq_mem hyT _) _ (fc_seq_mem hxT 1) m2
      tauto
  obtain ⟨x0, hx0⟩ := hI
  have hr0 := hfR x0 hx0
  by_cases hB : cwSeq T (f x0) 1 ∈ R ∧ cwSeq T (f x0) (T.card - 1) ∈ R
  · exfalso
    have hall : ∀ i, cwSeq T (f x0) i ∈ R := by
      intro i
      induction i with
      | zero => exact hr0
      | succ k ih =>
        rw [← osc_seq_add]
        exact ((hkey _ hr0 _ ih).1 hB).1
    obtain ⟨e, he⟩ := fr_ext_ne hSn
    obtain ⟨i, -, hi⟩ := osc_seq_surj hC (hRT _ hr0) (hET e he)
    exact hdisj e (hi ▸ hall i) he
  by_cases hO : cwSeq T (f x0) 1 ∈ R ∨ cwSeq T (f x0) (T.card - 1) ∈ R
  · right
    intro x hx
    obtain ⟨a, hxa⟩ := fr_start_exists (c := center S) (fr_ext_ne hSn) x
    have ha := hxa.1
    have haT := hET a ha
    rw [hcount x hx a hxa]
    have h1 := hfirst x hx a hxa
    have hp1 : cwSeq T (cwSeq T a 1) (T.card - 1) = a := by
      rw [osc_seq_add, show 1 + (T.card - 1) = T.card by omega]
      exact fc_seq_card hC haT
    have e2 : cwSeq T (cwSeq T a 1) 1 = cwSeq T a 2 := osc_seq_add T a 1 1
    have e3 : cwSeq T (cwSeq T a 2) 1 = cwSeq T a 3 := osc_seq_add T a 2 1
    have hone1 := (hkey _ hr0 _ h1).2 hO
    have h2R : cwSeq T a 2 ∈ R := by
      rw [hp1, e2] at hone1
      rcases hone1 with h | h
      · exact h
      · exact absurd ha (hdisj a h)
    have hp2 : cwSeq T (cwSeq T a 2) (T.card - 1) = cwSeq T a 1 := by
      rw [osc_seq_add, ← osc_seq_mod hC haT, show 2 + (T.card - 1) = 1 + T.card by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h3E : cwSeq T a 3 ∈ extPts S := by
      have hnb2 : ¬ (cwSeq T (cwSeq T a 2) 1 ∈ R ∧ cwSeq T (cwSeq T a 2) (T.card - 1) ∈ R) :=
        fun h => hB ((hkey _ h2R _ hr0).1 h)
      rw [hp2, e3] at hnb2
      rcases Finset.mem_union.1 (fc_seq_mem haT 3) with h | h
      · exact h
      · exact absurd ⟨h, h1⟩ hnb2
    have hfilt : (R.filter fun p => fr_IsStart (center S) (extPts S) a p) =
        {cwSeq T a 1, cwSeq T a 2} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hp, hpa⟩
        obtain ⟨i, hi, rfl⟩ := osc_seq_surj hC haT (hRT p hp)
        have hi3 := hG1 a ha i 3 hi (by omega) (by norm_num) h3E hpa
        have hi0 : i ≠ 0 := by
          rintro rfl
          exact hdisj _ hp ha
        rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · refine ⟨h1, hG2 a ha 1 (by omega) ?_⟩
          intro j hj1 hj2
          obtain rfl : j = 1 := by omega
          exact hdisj _ h1
        · refine ⟨h2R, hG2 a ha 2 (by omega) ?_⟩
          intro j hj1 hj2
          rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
          · exact hdisj _ h1
          · exact hdisj _ h2R
    rw [hfilt, Finset.card_pair]
    intro h
    have := osc_seq_inj hC haT (by omega) (by omega) h
    omega
  · left
    intro x hx
    obtain ⟨a, hxa⟩ := fr_start_exists (c := center S) (fr_ext_ne hSn) x
    have ha := hxa.1
    have haT := hET a ha
    rw [hcount x hx a hxa]
    have h1 := hfirst x hx a hxa
    have e2 : cwSeq T (cwSeq T a 1) 1 = cwSeq T a 2 := osc_seq_add T a 1 1
    have hno : ¬ (cwSeq T (cwSeq T a 1) 1 ∈ R ∨ cwSeq T (cwSeq T a 1) (T.card - 1) ∈ R) :=
      fun h => hO ((hkey _ h1 _ hr0).2 h)
    have h2E : cwSeq T a 2 ∈ extPts S := by
      rcases Finset.mem_union.1 (fc_seq_mem haT 2) with h | h
      · exact h
      · exact absurd (Or.inl (by rw [e2]; exact h)) hno
    have hfilt : (R.filter fun p => fr_IsStart (center S) (extPts S) a p) = {cwSeq T a 1} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hp, hpa⟩
        obtain ⟨i, hi, rfl⟩ := osc_seq_surj hC haT (hRT p hp)
        have hi2 := hG1 a ha i 2 hi (by omega) (by norm_num) h2E hpa
        have hi0 : i ≠ 0 := by
          rintro rfl
          exact hdisj _ hp ha
        obtain rfl : i = 1 := by omega
        rfl
      · rintro rfl
        refine ⟨h1, hG2 a ha 1 (by omega) ?_⟩
        intro j hj1 hj2
        obtain rfl : j = 1 := by omega
        exact hdisj _ h1
    rw [hfilt, Finset.card_singleton]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
