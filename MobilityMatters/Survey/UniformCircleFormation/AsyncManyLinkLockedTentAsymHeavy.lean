module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkAsymLocked
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses
public import MobilityMatters.Survey.UniformCircleFormation.Shared.AuConcSymm

@[expose] public section

/-!
# Locked asymmetric link: the heaviest `pool2` class of `S*` is a heaviest class of `A`

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.12 p. 69, concordance p. 22, targets
pp. 25–26. Subtask of #1035 (step 2).

`E(M) = A \ {p}` keeps the disk of `A` (`hm.movable`), so `A`, `S* = E(M) ∪ {q}` and
`X = E(M) ∪ {t}` share centre and radius with `M` and the target polygon. The points `p`, `q`, `t`
lie in one open main sector of `E(M)`, so the clockwise rank residues (`accRes`) of the points of
`E(M)` agree in `A`, `S*` and `X`, hence so does their concordance. The order isomorphism
`X → S* → Tg` fixes `D ∪ {t}` (`D = C ∩ E(M)`), so `D ∪ {t}` is the concordance class of `t` in
`X`. Every class of `A` has at most `|D|` points off `p`; a class with `|D| + 1` points would be
the satisfied class (`satisfied_card_eq_maxConc`, `mll_satisfied_conc`) and contain `p`, which is
unsatisfied (`hm.some_unsatisfied`). Hence `D` is a heaviest concordance class of `A`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.12 p. 69 (concordance on `E(M)`) | `mlta_heavy_transfer` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- If `y` lies strictly before both `b` and `z` in the clockwise order from `x`
(`hb` and `hz`), then replacing `x` by `y` does not change either the `≤` or the `<`
comparison, from `b`, against `z`. -/
theorem mhx_sector_one {c b x y z : P} (hb : cw c x y < cw c x b)
    (hz : cw c x y < cw c x z) :
    (cw c b x ≤ cw c b z ↔ cw c b y ≤ cw c b z) ∧
      (cw c b x < cw c b z ↔ cw c b y < cw c b z) := by
  have hbb := fc_cw_self c b
  obtain ⟨h0x, -⟩ := ucf_cw_mem c x y
  obtain ⟨h1, -⟩ := ucf_cw_mem c b x
  obtain ⟨h2, -⟩ := ucf_cw_mem c b y
  rcases acc_cw_cases c b x b with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
  rcases acc_cw_cases c b x y with ⟨f1, e2⟩ | ⟨f1, e2⟩ <;>
  rcases acc_cw_cases c b x z with ⟨g1, e3⟩ | ⟨g1, e3⟩ <;>
  first
  | (exfalso; linarith)
  | (constructor <;> constructor <;> intro <;> linarith)

/-- Two points in one open main sector of `E` sit at the same place of the clockwise order of
`E` read from any point of `E`. -/
theorem mhx_sector {c b x y z : P} {E : Finset P} (h : SameSector c E x y)
    (hb : b ∈ E) (hz : z ∈ E) :
    (cw c b x ≤ cw c b z ↔ cw c b y ≤ cw c b z) ∧
      (cw c b x < cw c b z ↔ cw c b y < cw c b z) := by
  rcases h with h | h
  · exact mhx_sector_one (h b hb) (h z hz)
  · obtain ⟨h1, h2⟩ := mhx_sector_one (h b hb) (h z hz)
    exact ⟨h1.symm, h2.symm⟩

/-- The second point of a `SameSector` pair is not a point of `E`: membership would
force a strict clockwise comparison of `y` with itself (or its reverse) to hold. -/
theorem mhx_not_mem {c x y : P} {E : Finset P} (h : SameSector c E x y) : y ∉ E := by
  intro hy
  rcases h with h | h
  · exact lt_irrefl _ (h y hy)
  · have h' := h y hy
    rw [fc_cw_self] at h'
    linarith [(ucf_cw_mem c y x).1]

/-- A superset `S` of a nonempty `E`, all of whose points lie in the disk of `E`
(`dist x (center E) ≤ radius E`), has the same smallest enclosing disk as `E`: by
uniqueness of the SED, `center S = center E` and `radius S = radius E`. -/
theorem mhx_sed_super {E S : Finset P} (hE : E.Nonempty) (hsub : E ⊆ S)
    (hS : ∀ x ∈ S, dist x (center E) ≤ radius E) :
    center S = center E ∧ radius S = radius E := by
  have h1 : IsSED S (center E) (radius E) :=
    ⟨hS, fun c' ρ' h => (isSED_center hE).2 c' ρ' (fun x hx => h x (hsub hx))⟩
  exact isSED_unique (isSED_center (hE.mono hsub)) h1

/-- Filtering `insert x E` by `Q`, with `x ∉ E`, counts one more than filtering `E`
exactly when `Q x` holds; otherwise the counts agree. -/
theorem mhx_count {E : Finset P} {x : P} (hx : x ∉ E) (Q : P → Prop) [DecidablePred Q] :
    ((insert x E).filter Q).card = (E.filter Q).card + if Q x then 1 else 0 := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun hm => hx (Finset.mem_filter.1 hm).1)]
  · rfl

/-- The clockwise rank residue `accRes` of `z`, read from `b`, is the same in
`insert x E` and `insert y E` when `x` and `y` are both outside `E`, both inserts
have centre `c`, and the `≤` comparison from `b` to `x` agrees with that to `y`
against `z` (`hle`). -/
theorem mhx_res_eq {E : Finset P} {c x y b z : P} (hx : x ∉ E) (hy : y ∉ E)
    (hcx : center (insert x E) = c) (hcy : center (insert y E) = c)
    (hle : cw c b x ≤ cw c b z ↔ cw c b y ≤ cw c b z) :
    accRes (insert x E) b z = accRes (insert y E) b z := by
  unfold accRes
  rw [hcx, hcy, mhx_count hx, mhx_count hy, Finset.card_insert_of_notMem hx,
    Finset.card_insert_of_notMem hy]
  by_cases h : cw c b x ≤ cw c b z
  · have h' := hle.1 h
    simp only [h, h', ite_true]
  · have h' : ¬ cw c b y ≤ cw c b z := fun h'' => h (hle.2 h'')
    simp only [h, h', ite_false]

/-- Concordance of two points `u v` of `E` is the same in `insert x E` and
`insert y E` when `x` and `y` are outside `E`, both inserts have centre `c`, neither
insert is co-radial (`hCx`, `hCy`), and for every `z ∈ E` the `≤` comparison from `b`
to `x` agrees with that to `y` against `z` (`hle`). -/
theorem mhx_conc_iff {E : Finset P} {c x y b : P} (hx : x ∉ E) (hy : y ∉ E)
    (hcx : center (insert x E) = c) (hcy : center (insert y E) = c)
    (hCx : ¬ IsCoRadial (insert x E)) (hCy : ¬ IsCoRadial (insert y E))
    (hle : ∀ z ∈ E, (cw c b x ≤ cw c b z ↔ cw c b y ≤ cw c b z)) {u v : P} (hu : u ∈ E)
    (hv : v ∈ E) :
    Concordant (insert x E) u v ↔ Concordant (insert y E) u v := by
  rw [acc_concordant_iff hCx b (Finset.mem_insert_of_mem hu) (Finset.mem_insert_of_mem hv),
    acc_concordant_iff hCy b (Finset.mem_insert_of_mem hu) (Finset.mem_insert_of_mem hv),
    mhx_res_eq hx hy hcx hcy (hle u hu), mhx_res_eq hx hy hcx hcy (hle v hv)]

/-- The number of points of `insert x E` strictly before `z` in the clockwise order
from `b` equals that for `insert y E` strictly before `z'`, when `x` and `y` are
outside `E`, the `<` comparison of each `w ∈ E` against `z` matches that against `z'`
(`hE`), and the `<` comparison of `x` against `z` matches that of `y` against `z'`
(`hxy`). -/
theorem mhx_rank_eq {E : Finset P} {c x y b z z' : P} (hx : x ∉ E) (hy : y ∉ E)
    (hE : ∀ w ∈ E, (cw c b w < cw c b z ↔ cw c b w < cw c b z'))
    (hxy : (cw c b x < cw c b z ↔ cw c b y < cw c b z')) :
    ((insert x E).filter fun w => cw c b w < cw c b z).card =
      ((insert y E).filter fun w => cw c b w < cw c b z').card := by
  rw [mhx_count hx, mhx_count hy, Finset.filter_congr hE]
  by_cases h : cw c b x < cw c b z
  · simp only [h, hxy.1 h, ite_true]
  · have h' : ¬ cw c b y < cw c b z' := fun h'' => h (hxy.2 h'')
    simp only [h, h', ite_false]

/-- `Concordant S x y` is symmetric: a witness `k` for `x` and `y` witnesses `y` and `x`
with the equality reversed. -/
theorem mhx_symm {S : Finset P} {x y : P} (h : Concordant S x y) : Concordant S y x :=
  ucf_conc_symm h

/-- The abstract core of `mlta_heavy_transfer`, with `A = E ∪ {p}`, `S* = E ∪ {q}`,
`X = E ∪ {t}`. -/
theorem mhx_core {A E C Tg : Finset P} {p q t c : P} {r : ℝ} {τ' : P → P}
    (hAv : IsValid A) (hsecA : ∀ x ∈ A, OnSEC A x) (ha : ¬ HasAxis A)
    (hunsat : ¬ Satisfied A p)
    (hAins : A = insert p E) (hpE : p ∉ E) (hqE : q ∉ E) (htE : t ∉ E)
    (hcA : center A = c) (hrA : radius A = r) (hcE : center E = c) (hrE : radius E = r)
    (hqr : dist q c = r) (htr : dist t c = r)
    (hpq : ∀ b ∈ E, ∀ z ∈ E, (cw c b p ≤ cw c b z ↔ cw c b q ≤ cw c b z))
    (htq : ∀ b ∈ E, ∀ z ∈ E, (cw c b t ≤ cw c b z ↔ cw c b q ≤ cw c b z) ∧
      (cw c b t < cw c b z ↔ cw c b q < cw c b z))
    (hτ : IsOrderIso (insert q E) Tg τ') (hcT : center Tg = c) (hCT : ¬ IsCoRadial Tg)
    (hcardT : Tg.card = A.card) (hconcT : ∀ x ∈ Tg, ∀ y ∈ Tg, Concordant Tg x y)
    (hC : C ∈ heaviestClasses (insert q E) (fun K => (K ∩ E).card))
    (hfix : ∀ x ∈ C ∩ E, τ' x = x) (ht : τ' q = t) :
    ∃ D ∈ heaviestClasses A Finset.card, p ∉ D ∧
      IsConcordanceClass (insert t E) (D ∪ {t}) := by
  subst hAins
  have hEne : E.Nonempty := by
    have h5 := hAv.1
    rw [Finset.card_insert_of_notMem hpE] at h5
    exact Finset.card_pos.1 (by omega)
  obtain ⟨b, hb⟩ := hEne
  have hEr : ∀ x ∈ E, dist x c = r := by
    intro x hx
    have h := hsecA x (Finset.mem_insert_of_mem hx)
    unfold OnSEC at h
    rw [hcA, hrA] at h
    exact h
  have hsedS : ∀ y, dist y c = r → center (insert y E) = c ∧ radius (insert y E) = r := by
    intro y hy
    have h := mhx_sed_super ⟨b, hb⟩ (Finset.subset_insert y E) (by
      intro x hx
      rw [hcE, hrE]
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hy.le
      · exact (hEr x hx).le)
    rw [hcE, hrE] at h
    exact h
  obtain ⟨hcS, -⟩ := hsedS q hqr
  obtain ⟨hcX, -⟩ := hsedS t htr
  have hsecY : ∀ y, dist y c = r → ∀ x ∈ insert y E, OnSEC (insert y E) x := by
    intro y hy x hx
    obtain ⟨h1, h2⟩ := hsedS y hy
    unfold OnSEC
    rw [h1, h2]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hy
    · exact hEr x hx
  have hsecS := hsecY q hqr
  have hsecX := hsecY t htr
  have hCS : ¬ IsCoRadial (insert q E) := fc_noCoRad_onSEC hsecS
  have hCX : ¬ IsCoRadial (insert t E) := fc_noCoRad_onSEC hsecX
  have hCA : ¬ IsCoRadial (insert p E) := hAv.2.1
  have hcardS : (insert q E).card = (insert p E).card := by
    rw [Finset.card_insert_of_notMem hqE, Finset.card_insert_of_notMem hpE]
  have hcardX : (insert t E).card = (insert p E).card := by
    rw [Finset.card_insert_of_notMem htE, Finset.card_insert_of_notMem hpE]
  have hAS : ∀ u ∈ E, ∀ v ∈ E, Concordant (insert p E) u v ↔ Concordant (insert q E) u v :=
    fun u hu v hv => mhx_conc_iff hpE hqE hcA hcS hCA hCS (fun z hz => hpq b hb z hz) hu hv
  have hXS : ∀ u ∈ E, ∀ v ∈ E, Concordant (insert t E) u v ↔ Concordant (insert q E) u v :=
    fun u hu v hv => mhx_conc_iff htE hqE hcX hcS hCX hCS
      (fun z hz => (htq b hb z hz).1) hu hv
  -- the order isomorphism `X → S*` moving `t` to `q` and fixing `E`
  have hiso := acc_iso hCX hCS (hcardS.trans hcardX.symm) (Finset.mem_insert_of_mem hb)
    (Finset.mem_insert_of_mem (b := q) hb)
  have hfixE : ∀ z ∈ E, cwSeq (insert q E) b (((insert t E).filter fun w =>
      cw (center (insert t E)) b w < cw (center (insert t E)) b z).card) = z := by
    intro z hz
    apply acc_seq_rank_eq hCS (Finset.mem_insert_of_mem hb) (Finset.mem_insert_of_mem hz)
    rw [hcS, hcX]
    exact mhx_rank_eq hqE htE (fun w _ => Iff.rfl) (htq b hb z hz).2.symm
  have hfixT : cwSeq (insert q E) b (((insert t E).filter fun w =>
      cw (center (insert t E)) b w < cw (center (insert t E)) b t).card) = q := by
    apply acc_seq_rank_eq hCS (Finset.mem_insert_of_mem hb) (Finset.mem_insert_self q E)
    rw [hcS, hcX]
    refine mhx_rank_eq hqE htE (fun w hw => ?_) (iff_of_false (lt_irrefl _) (lt_irrefl _))
    rw [← not_le, ← not_le, (htq b hb w hw).1]
  obtain ⟨f, hf, hfE, hft⟩ : ∃ f : P → P, IsOrderIso (insert t E) (insert q E) f ∧
      (∀ z ∈ E, f z = z) ∧ f t = q := ⟨_, hiso, hfixE, hfixT⟩
  obtain ⟨g, hg, hgD, hgt⟩ : ∃ g : P → P, IsOrderIso (insert t E) Tg g ∧
      (∀ x ∈ C ∩ E, g x = x) ∧ g t = t :=
    ⟨fun x => τ' (f x), mlg_iso_comp hf hτ, fun x hx => by
      show τ' (f x) = x
      rw [hfE x (Finset.mem_inter.1 hx).2]
      exact hfix x hx, by
      show τ' (f t) = t
      rw [hft]
      exact ht⟩
  have htT : t ∈ Tg := by
    have h := hg.1.mapsTo (Finset.mem_insert_self t E)
    rw [hgt] at h
    exact h
  -- the heaviest class `C` of `S*`
  obtain ⟨hCimg, hCmax⟩ := Finset.mem_filter.1 hC
  obtain ⟨w, hwS, hCw⟩ := Finset.mem_image.1 hCimg
  have hmemC : ∀ x, x ∈ C ↔ x ∈ insert q E ∧ Concordant (insert q E) w x := by
    intro x
    rw [← hCw]
    exact Finset.mem_filter
  have hbcl : b ∈ concordanceClass (insert q E) b ∩ E :=
    Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hb,
      concordant_refl hsecS (Finset.mem_insert_of_mem hb)⟩, hb⟩
  have hk1 : (concordanceClass (insert q E) b ∩ E).card ≤ (C ∩ E).card := hCmax _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (b := q) hb))
  obtain ⟨d0, hd0⟩ := Finset.card_pos.1
    (lt_of_lt_of_le (Finset.card_pos.2 ⟨b, hbcl⟩) hk1)
  have hd0E := (Finset.mem_inter.1 hd0).2
  -- points of `D = C ∩ E` are pairwise concordant in `S*`, and `D` is closed in `E`
  have hDS : ∀ x ∈ C ∩ E, ∀ y ∈ C ∩ E, Concordant (insert q E) x y := by
    intro x hx y hy
    obtain ⟨hxS, hwx⟩ := (hmemC x).1 (Finset.mem_inter.1 hx).1
    obtain ⟨hyS, hwy⟩ := (hmemC y).1 (Finset.mem_inter.1 hy).1
    exact concordant_trans hsecS hxS hwS hyS (mhx_symm hwx) hwy
  have hDcl : ∀ x ∈ C ∩ E, ∀ y ∈ E, Concordant (insert q E) x y → y ∈ C ∩ E := by
    intro x hx y hy hxy
    obtain ⟨hxS, hwx⟩ := (hmemC x).1 (Finset.mem_inter.1 hx).1
    have hyS := Finset.mem_insert_of_mem (b := q) hy
    exact Finset.mem_inter.2 ⟨(hmemC y).2 ⟨hyS, concordant_trans hsecS hwS hxS hyS hwx hxy⟩, hy⟩
  -- `D ∪ {t}` is the concordance class of `t` in `X`
  have hconcX : ∀ x ∈ C ∩ E, Concordant (insert t E) t x := by
    intro x hx
    have hxE := (Finset.mem_inter.1 hx).2
    have hxT : x ∈ Tg := by
      have h := hg.1.mapsTo (Finset.mem_insert_of_mem (b := t) hxE)
      rw [hgD x hx] at h
      exact h
    exact (mlg_concordant hg (hcT.trans hcX.symm) hCX hCT (hcardT.trans hcardX.symm)
      (Finset.mem_insert_self t E) (Finset.mem_insert_of_mem hxE) hgt (hgD x hx)).1
      (hconcT t htT x hxT)
  have hXclass : IsConcordanceClass (insert t E) ((C ∩ E) ∪ {t}) := by
    refine ⟨t, Finset.mem_insert_self t E, ?_⟩
    ext y
    constructor
    · intro hy
      rcases Finset.mem_union.1 hy with hy | hy
      · exact Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_inter.1 hy).2,
          hconcX y hy⟩
      · rw [Finset.mem_singleton.1 hy]
        exact Finset.mem_filter.2 ⟨Finset.mem_insert_self t E,
          concordant_refl hsecX (Finset.mem_insert_self t E)⟩
    · intro hy
      obtain ⟨hyX, hty⟩ := Finset.mem_filter.1 hy
      rcases Finset.mem_insert.1 hyX with rfl | hyE
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · apply Finset.mem_union_left
        have h1 : Concordant (insert t E) d0 y :=
          concordant_trans hsecX (Finset.mem_insert_of_mem hd0E) (Finset.mem_insert_self t E)
            hyX (mhx_symm (hconcX d0 hd0)) hty
        exact hDcl d0 hd0 y hyE ((hXS d0 hd0E y hyE).1 h1)
  -- every class of `A` has at most `k = |D|` points off `p`
  set k := (C ∩ E).card with hk
  have hH1 : ∀ y ∈ insert p E, ((concordanceClass (insert p E) y).erase p).card ≤ k := by
    intro y hy
    rcases ((concordanceClass (insert p E) y).erase p).eq_empty_or_nonempty with he | ⟨e0, he0⟩
    · rw [he, Finset.card_empty]
      exact Nat.zero_le _
    obtain ⟨he0p, he0K⟩ := Finset.mem_erase.1 he0
    obtain ⟨he0A, hye0⟩ := Finset.mem_filter.1 he0K
    have he0E : e0 ∈ E := (Finset.mem_insert.1 he0A).resolve_left he0p
    have hsub : (concordanceClass (insert p E) y).erase p ⊆
        concordanceClass (insert q E) e0 ∩ E := by
      intro z hz
      obtain ⟨hzp, hzK⟩ := Finset.mem_erase.1 hz
      obtain ⟨hzA, hyz⟩ := Finset.mem_filter.1 hzK
      have hzE : z ∈ E := (Finset.mem_insert.1 hzA).resolve_left hzp
      have h1 : Concordant (insert p E) e0 z :=
        concordant_trans hsecA he0A hy hzA (mhx_symm hye0) hyz
      exact Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hzE,
        (hAS e0 he0E z hzE).1 h1⟩, hzE⟩
    exact (Finset.card_le_card hsub).trans
      (hCmax _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem he0E)))
  have hH2 : ∀ y ∈ insert p E, (concordanceClass (insert p E) y).card ≤ k + 1 := by
    intro y hy
    have h := hH1 y hy
    by_cases hp : p ∈ concordanceClass (insert p E) y
    · rw [← Finset.card_erase_add_one hp]
      omega
    · rw [Finset.erase_eq_of_notMem hp] at h
      omega
  have hH3 : ∀ y ∈ insert p E, (concordanceClass (insert p E) y).card ≤ k := by
    intro y hy
    by_contra hlt
    have hky : (concordanceClass (insert p E) y).card = k + 1 := by
      have := hH2 y hy
      omega
    have hmax : maxConc (insert p E) = k + 1 := by
      apply le_antisymm
      · exact Finset.sup_le fun x hx => hH2 x hx
      · rw [← hky]
        exact Finset.le_sup (f := fun x => (concordanceClass (insert p E) x).card) hy
    have hcard := satisfied_card_eq_maxConc hAv hsecA ha
    rw [hmax] at hcard
    obtain ⟨x0, hx0⟩ := Finset.card_pos.1 (by rw [hcard]; omega)
    have hsub := mll_satisfied_conc hAv hsecA ha hx0
    have hx0A := (Finset.mem_filter.1 hx0).1
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hH2 x0 hx0A)
    have hpcl : p ∈ concordanceClass (insert p E) x0 := by
      by_contra hpn
      have h := hH1 x0 hx0A
      rw [Finset.erase_eq_of_notMem hpn, ← heq, hcard] at h
      omega
    rw [← heq] at hpcl
    exact hunsat (Finset.mem_filter.1 hpcl).2
  -- `D` is the concordance class of `d0` in `A`
  have hDA : C ∩ E ⊆ concordanceClass (insert p E) d0 := by
    intro x hx
    have hxE := (Finset.mem_inter.1 hx).2
    exact Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hxE,
      (hAS d0 hd0E x hxE).2 (hDS d0 hd0 x hx)⟩
  have hDeq : C ∩ E = concordanceClass (insert p E) d0 :=
    Finset.eq_of_subset_of_card_le hDA (hH3 d0 (Finset.mem_insert_of_mem hd0E))
  refine ⟨C ∩ E, ?_, fun hpD => hpE (Finset.mem_inter.1 hpD).2, hXclass⟩
  refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨d0, Finset.mem_insert_of_mem hd0E,
    hDeq.symm⟩, ?_⟩
  intro K hK
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hK
  exact hH3 y hy

/-- Heavy-class transfer for a principal relocation in a many-link chain.
Starting from a valid chain link with `5 < n`, radial facts `hm`, a principal
relocation of the middle, no axis, and a relocation of the interior points, with
`stdWalker A = {p}` and `principalReloc (manyLinkMiddle A) = {q}`, suppose the
order isomorphism `τ'` carries `extPts (manyLinkMiddle A) ∪ principalReloc …` to the
regular polygon, `C` is heaviest for the number of points in `extPts …`, `τ'` fixes
`C ∩ extPts …`, and `τ' q` is the relocation target of `antiFoot A p`. Then some
`D` is a heaviest concordance class of `A` by cardinality, is disjoint from
`stdWalker A`, and `D` together with the relocated interior points is a concordance
class of `(A \ stdWalker A)` together with those relocated points. -/
theorem mlta_heavy_transfer {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hp : IsPrincipalRelocation (manyLinkMiddle A) (principalReloc (manyLinkMiddle A)))
    (ha : ¬ HasAxis A)
    (hR : IsRelocation (manyLinkMiddle A) ((intPts (manyLinkMiddle A)).image (target (manyLinkMiddle A))))
    {p q : P} (hW : stdWalker A = {p}) (hq : principalReloc (manyLinkMiddle A) = {q})
    {φ : ℝ} {τ' : P → P} {C : Finset P}
    (hτ : IsOrderIso (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A))
          ((Finset.range (manyLinkMiddle A).card).image
            (polyVertex (center (manyLinkMiddle A)) (radius (manyLinkMiddle A)) φ (manyLinkMiddle A).card)) τ')
    (hC : C ∈ heaviestClasses (extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A))
          (fun K => (K ∩ extPts (manyLinkMiddle A)).card))
    (hfix : ∀ x ∈ C ∩ extPts (manyLinkMiddle A), τ' x = x)
    (ht : τ' q = target (manyLinkMiddle A) (antiFoot A p)) :
    ∃ D ∈ heaviestClasses A Finset.card, Disjoint (stdWalker A) D ∧
      IsConcordanceClass ((A \ stdWalker A) ∪
          (intPts (manyLinkMiddle A)).image (target (manyLinkMiddle A)))
        (D ∪ (intPts (manyLinkMiddle A)).image (target (manyLinkMiddle A))) := by
  obtain ⟨-, hAv, hsec, -, -⟩ := h
  have hr : 0 < radius A := ft_radius_pos hAv
  have hpW : p ∈ stdWalker A := by rw [hW]; exact Finset.mem_singleton_self p
  have hpA : p ∈ A := (Finset.mem_filter.1 hpW).1
  have hEeq : extPts (manyLinkMiddle A) = A.erase p := by
    rw [hm.external, hW, Finset.sdiff_singleton_eq_erase]
  have hpE : p ∉ extPts (manyLinkMiddle A) := by
    rw [hEeq]
    exact Finset.notMem_erase p A
  have hAins : A = insert p (extPts (manyLinkMiddle A)) := by
    rw [hEeq, Finset.insert_erase hpA]
  have hcM := hm.center_eq
  have hrM := hm.radius_eq
  have hcE : center (extPts (manyLinkMiddle A)) = center A := by
    rw [hm.external]
    exact hm.movable.2.2.1
  have hrE : radius (extPts (manyLinkMiddle A)) = radius A := by
    rw [hm.external]
    exact hm.movable.2.2.2
  have hint : intPts (manyLinkMiddle A) = {antiFoot A p} := by
    rw [hm.internal, hW, Finset.image_singleton]
  have hargp : argAt (center A) (antiFoot A p) = argAt (center A) p :=
    mlg_arg (by norm_num : (0 : ℝ) < 1 / 3) (mlg_anti_sub hr (hsec p hpA))
  have hcwp : ∀ b, cw (center A) b (antiFoot A p) = cw (center A) b p := by
    intro b
    unfold cw
    rw [hargp]
  have hmemI : antiFoot A p ∈ intPts (manyLinkMiddle A) := by
    rw [hint]
    exact Finset.mem_singleton_self _
  -- the principal relocation `q`
  have hrel := hp.1
  rw [hq] at hrel
  obtain ⟨f, ⟨-, hf⟩, hfq⟩ := hrel
  rw [hint, Finset.image_singleton] at hfq
  have hqf : q = f (antiFoot A p) := Finset.singleton_inj.1 hfq
  obtain ⟨hqsec, hqsect⟩ := hf _ hmemI
  rw [← hqf] at hqsec hqsect
  -- the relocation target `t`
  obtain ⟨g, ⟨-, hg⟩, hgt⟩ := hR
  rw [hint, Finset.image_singleton, Finset.image_singleton] at hgt
  have htg : target (manyLinkMiddle A) (antiFoot A p) = g (antiFoot A p) :=
    Finset.singleton_inj.1 hgt
  obtain ⟨htsec, htsect⟩ := hg _ hmemI
  rw [← htg] at htsec htsect
  rw [hcM] at hqsect htsect
  have hqr : dist q (center A) = radius A := by
    have h1 := hqsec
    unfold OnSEC at h1
    rwa [hcM, hrM] at h1
  have htr : dist (target (manyLinkMiddle A) (antiFoot A p)) (center A) = radius A := by
    have h1 := htsec
    unfold OnSEC at h1
    rwa [hcM, hrM] at h1
  have hpq : ∀ b ∈ extPts (manyLinkMiddle A), ∀ z ∈ extPts (manyLinkMiddle A),
      (cw (center A) b p ≤ cw (center A) b z ↔ cw (center A) b q ≤ cw (center A) b z) := by
    intro b hb z hz
    rw [← hcwp]
    exact (mhx_sector hqsect hb hz).1
  have htq : ∀ b ∈ extPts (manyLinkMiddle A), ∀ z ∈ extPts (manyLinkMiddle A),
      (cw (center A) b (target (manyLinkMiddle A) (antiFoot A p)) ≤ cw (center A) b z ↔
          cw (center A) b q ≤ cw (center A) b z) ∧
        (cw (center A) b (target (manyLinkMiddle A) (antiFoot A p)) < cw (center A) b z ↔
          cw (center A) b q < cw (center A) b z) := by
    intro b hb z hz
    have h1 := mhx_sector htsect hb hz
    have h2 := mhx_sector hqsect hb hz
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  have hunsat : ¬ Satisfied A p := by
    obtain ⟨x, hx, hxs⟩ := hm.some_unsatisfied
    rw [hW, Finset.mem_singleton] at hx
    rw [hx] at hxs
    exact hxs
  have hrM' : 0 < radius (manyLinkMiddle A) := by rw [hrM]; exact hr
  have hn2 : 2 ≤ (manyLinkMiddle A).card := by
    rw [hm.card_eq]
    have := hAv.1
    omega
  have hS : extPts (manyLinkMiddle A) ∪ principalReloc (manyLinkMiddle A) =
      insert q (extPts (manyLinkMiddle A)) := by
    rw [hq, Finset.union_comm, ← Finset.insert_eq]
  rw [hS] at hτ hC
  obtain ⟨D, hD, hpD, hDc⟩ := mhx_core hAv hsec ha hunsat hAins hpE (mhx_not_mem hqsect)
    (mhx_not_mem htsect) rfl rfl hcE hrE hqr htr hpq htq hτ
    ((acc_poly_center _ hrM' φ hn2).1.trans hcM) (acc_poly_noCoRad _ hrM' φ hn2)
    ((acc_poly_card _ hrM' φ (by omega)).trans hm.card_eq)
    (fun x hx y hy => acc_poly_conc _ hrM' φ hn2 hx hy) hC hfix ht
  refine ⟨D, hD, ?_, ?_⟩
  · rw [hW]
    exact Finset.disjoint_singleton_left.2 hpD
  · rw [hint, Finset.image_singleton, ← hm.external, Finset.union_comm (extPts _),
      ← Finset.insert_eq]
    exact hDc

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
