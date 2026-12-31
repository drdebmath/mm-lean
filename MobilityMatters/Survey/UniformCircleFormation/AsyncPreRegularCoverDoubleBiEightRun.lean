module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicCrit
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiEightCore
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiEightRunTrack
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiEightRunIndexed
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiEightRunSqueeze
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiEightRunFloor

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the n = 8 Double-biangular run invariant (Lemma 5.2.21)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.21 pp. 48–49, Thms 5.1.2,
5.1.4, and §4.2.1 pp. 33–34. Subtask of #1282 (#1127, #1109).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.21 (selected completions only shrink along the move: envelope) | `d8_run_mono` | PROVED (via #1827–#1830) |
| Lemma 5.2.21 / Thm 5.2.22 (a formed Pre-regular configuration is selected at every instant) | `d8_run_cover` | PROVED (via #1827–#1830) |

For a nonflat companion completion, the critical level is either its family's flat
completion or a completion at the initial lead. If that level is larger than the
completion's least residual, the completion also has a residual strictly above the
level. The latter robot keeps a robot at the critical level from starting past it.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- For an injective indexing `a` of eight nodes, a node is in the image of `a` minus the image of `movers` exactly when it is `a i` for some robot `i` outside `movers` (a still robot). -/
private theorem d8_still_mem_index {a : Fin 8 → P} (ha : Function.Injective a)
    (movers : Finset (Fin 8)) (x : P) :
    x ∈ Finset.univ.image a \ movers.image a ↔ ∃ i ∉ movers, a i = x := by
  constructor
  · intro hx
    obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hmem
    exact ⟨i, fun hi => hnot (Finset.mem_image_of_mem _ hi), rfl⟩
  · rintro ⟨i, hi, rfl⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    intro h
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h
    exact hi (ha hji ▸ hj)

/-- The predicate `d8_nc` depends only on the set of still nodes: if `S \ M = S' \ M'`, then `d8_nc S M T` and `d8_nc S' M' T` are equivalent. -/
private theorem d8_nc_congr_still {S M S' M' T : Finset P} (h : S \ M = S' \ M') :
    d8_nc S M T ↔ d8_nc S' M' T := by
  have transfer : ∀ {A N A' N' : Finset P}, A \ N = A' \ N' →
      d8_nc A N T → d8_nc A' N' T := by
    intro A N A' N' hh hnc
    obtain ⟨o, ρ, φ, pm, hp, he⟩ := hnc
    refine ⟨o, ρ, φ, pm, hp, ?_⟩
    intro i x y hx hy hxN hyN hxE hyE
    have hx' : x ∈ A \ N := hh ▸ Finset.mem_sdiff.mpr ⟨hx, hxN⟩
    have hy' : y ∈ A \ N := hh ▸ Finset.mem_sdiff.mpr ⟨hy, hyN⟩
    exact he i x y (Finset.mem_sdiff.mp hx').1 (Finset.mem_sdiff.mp hy').1
      (Finset.mem_sdiff.mp hx').2 (Finset.mem_sdiff.mp hy').2 hxE hyE
  exact ⟨transfer h, transfer h.symm⟩

/-- On a nonempty set `m` of robots, a real-valued function `f` attains its minimum at some robot `j ∈ m`. -/
private theorem d8_residual_attained {m : Finset (Fin 8)} (hm : m.Nonempty) (f : Fin 8 → ℝ) :
    ∃ j ∈ m, ∀ i ∈ m, f j ≤ f i := by
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp (Finset.min'_mem (m.image f) (hm.image f))
  exact ⟨j, hj, fun i hi => he.trans_le (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi))⟩

/-- If `L` is a lower bound of `f` on `m` and is attained at some robot of `m`, then the minimum of `m.image f` (in `WithTop ℝ`) equals `L`. -/
private theorem d8_min_of_attained {m : Finset (Fin 8)} {f : Fin 8 → ℝ} {L : ℝ}
    (hL : ∀ i ∈ m, L ≤ f i) (ha : ∃ i ∈ m, f i = L) :
    (m.image f).min = (L : WithTop ℝ) := by
  refine le_antisymm (Finset.min_le (Finset.mem_image.mpr ha)) (Finset.le_min_iff.mpr ?_)
  intro y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  exact WithTop.coe_le_coe.mpr (hL i hi)

/-- Core of the Lemma 5.2.21 envelope. Along a cautious prefix from a frozen class-2 configuration of eight robots, let `b` be a Pre-regular completion moving the movers along their segments towards the ends `E`, reaching at least as far as the positions at time `v`, and selected at time `v` (or equal to the positions at `v`). Then `b` is selected by `d8_sel` at every instant `s` with `start ≤ s ≤ t` and `s ≤ v`. The proof splits on whether the completion is non-crossing, flat, or leads in residual, and excludes a completion below the critical level using the squeeze and floor lemmas. -/
private theorem d8_run_selected {Cr : CritRule}
    (hfin : ∀ S : Finset P, ¬ IsCoRadial S → ucfClass S = 2 → S.card = 8 → (d8_sel S).Finite)
    (hCr : ∀ S, ¬ IsCoRadial S → ucfClass S = 2 → S.card = 8 →
      Cr S = crHalf S ∪ pcritOf (d8_sel S))
    {tg : View .none → P} (hG : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo 8 tg)) {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin 8)} (hF : FrozenAt r start) (h2 : ucfClass (cfgAt r start) = 2)
    (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t, Function.Injective (r.posAt s))
    {E : Fin 8 → P} (hE : ∀ i ∈ movers, E i = d8_end (cfgAt r start) dir (r.posAt start i))
    {v : ℕ} (hv : v ≤ t + 1) {b : Fin 8 → P}
    (hpre : IsPreRegular (Finset.univ.image b)) (hb : d8Along (r.posAt start) b movers E)
    (hReach : ∀ i ∈ movers, dist (b i) (E i) ≤ dist (r.posAt v i) (E i))
    (hV : (v ≤ t ∧ Finset.univ.image b ∈ d8_sel (cfgAt r v)) ∨ b = r.posAt v)
    {s : ℕ} (hs : start ≤ s) (hst : s ≤ t) (hsv : s ≤ v) :
    Finset.univ.image b ∈ d8_sel (cfgAt r s) := by
  let S (u : ℕ) := cfgAt r u
  let M (u : ℕ) := movers.image (r.posAt u)
  let T := Finset.univ.image b
  let R (u : ℕ) (i : Fin 8) := dist (r.posAt u i) (E i)
  let fB (i : Fin 8) := dist (b i) (E i)
  have job (u : ℕ) (hu : start ≤ u) (hut : u ≤ t) :
      cautiousJob stdWalker stdFinish (S u) = some (dir, M u) := (hP.2 u hu hut).1
  have ends (u : ℕ) (hu : start ≤ u) (hut : u ≤ t) (i : Fin 8) (hi : i ∈ movers) :
      E i = d8_end (S u) dir (r.posAt u i) := by
    obtain ⟨hf, ha⟩ := (hP.2 u hu hut).2.2.2.1 i hi
    rw [hE i hi]
    unfold d8_end
    change (if dir then foot (cfgAt r start) (r.posAt start i)
        else antiFoot (cfgAt r start) (r.posAt start i)) =
      (if dir then foot (cfgAt r u) (r.posAt u i) else antiFoot (cfgAt r u) (r.posAt u i))
    rw [hf, ha]
  have track (u : ℕ) (hu : start ≤ u) (huv : u ≤ t + 1) :=
    d8_run_track hG r hF hP hI hE (u := start) (v := u) le_rfl hu huv
  have residual_mono (u w : ℕ) (hu : start ≤ u) (huw : u ≤ w) (hw : w ≤ t + 1)
      (i : Fin 8) (hi : i ∈ movers) : R w i ≤ R u i :=
    (d8_segment_residual ((track u hu (huw.trans hw)).1 i hi)
      ((track w (hu.trans huw) hw).1 i hi)).1 ((d8_run_track hG r hF hP hI hE hu huw hw).1 i hi)
  have reach (u : ℕ) (hu : start ≤ u) (huv : u ≤ v) (i : Fin 8) (hi : i ∈ movers) :
      fB i ≤ R u i := (hReach i hi).trans (residual_mono u v hu huv hv i hi)
  have along (u : ℕ) (hu : start ≤ u) (hut : u ≤ t) {f : Fin 8 → P}
      (hf : d8Along (r.posAt start) f movers E)
      (hr : ∀ i ∈ movers, dist (f i) (E i) ≤ R u i) :
      d8Along (r.posAt u) f movers E := by
    have ht := track u hu (by omega)
    exact ⟨hf.1, fun i hi => (hf.2.1 i hi).trans (ht.2 i hi).symm,
      fun i hi => (d8_segment_residual (ht.1 i hi) (hf.2.2 i hi)).2 (hr i hi)⟩
  have live (u : ℕ) (hut : u ≤ t) : d8Along (r.posAt u) (r.posAt u) movers E :=
    ⟨hI u hut, fun _ _ => rfl, fun _ _ => left_mem_segment ℝ _ _⟩
  have bAlong := along s hs hst hb (reach s hs hsv)
  change T ∈ d8_sel (S s)
  rw [d8_sel, job s hs hst]
  change T ∈ d8_selOf (S s) (M s) dir
  refine ⟨(d8_seg_index (hI s hst) (ends s hs hst)).2 ⟨hpre, b, rfl, bAlong⟩, ?_⟩
  by_cases hn : d8_nc (S s) (M s) T
  · exact Or.inl hn
  have statB := d8_index_stats (hI s hst) (job s hs hst) (ends s hs hst) bAlong
  by_cases hflat : ∀ i ∈ movers, ∀ j ∈ movers, fB i = fB j
  · exact Or.inr (Or.inr (statB.2.mpr hflat))
  have hnonflat : ∃ i ∈ movers, ∃ j ∈ movers, fB i ≠ fB j := by
    push Not at hflat
    exact hflat
  have hm : movers.Nonempty := by
    obtain ⟨i, hi, _, _, _⟩ := hnonflat
    exact ⟨i, hi⟩
  obtain ⟨l, hl, hlmin⟩ := d8_residual_attained hm (R start)
  let L := R start l
  have hL (i : Fin 8) (hi : i ∈ movers) : L ≤ R start i := hlmin i hi
  have hns (u : ℕ) (hu : start ≤ u) (hut : u ≤ t) :
      ¬ d8_nc (S u) (M u) T := by
    apply mt (d8_nc_congr_still ?_).mp hn
    ext x
    change (x ∈ Finset.univ.image (r.posAt u) \ (movers.image (r.posAt u))) ↔
      (x ∈ Finset.univ.image (r.posAt s) \ (movers.image (r.posAt s)))
    rw [d8_still_mem_index (hI u hut), d8_still_mem_index (hI s hst)]
    exact exists_congr fun i => and_congr_right fun hi =>
      by rw [(track u hu (by omega)).2 i hi, (track s hs (by omega)).2 i hi]
  have liveMin (u : ℕ) (hu : start ≤ u) (hut : u ≤ t) {B : ℝ}
      (hBL : B = L) (hfloor : ∀ i ∈ movers, B ≤ R u i) :
      (movers.image (R u)).min = (B : WithTop ℝ) := by
    refine d8_min_of_attained hfloor ⟨l, hl, le_antisymm ?_ (hfloor l hl)⟩
    exact (residual_mono start u le_rfl hu (by omega) l hl).trans_eq hBL.symm
  by_cases hlt : ∃ i ∈ movers, fB i < L
  · exfalso
    obtain ⟨B, f, hBL, hbelow, habove, hfpre, hfI, hffix, hfseg, hfbound, hfhit, hfkind⟩ :=
      d8_squeeze (hI start hP.1) (job start le_rfl hP.1) h2 hE hpre hb.1
        hb.2.1 hb.2.2 (hns start le_rfl hP.1) hnonflat hL hlt
    have hcrit (u : ℕ) (hu : start ≤ u) (huv : u < v)
        (hfloor : ∀ i ∈ movers, B ≤ R u i) :
        ∃ q ∈ Cr (S u), dist q (center (S u)) =
          if dir then radius (S u) - B else radius (S u) / 3 + B := by
      have hut : u ≤ t := by omega
      have hf := along u hu hut ⟨hfI, hffix, hfseg⟩ fun i hi =>
        (hfbound i hi).trans (max_le (hfloor i hi) (reach u hu huv.le i hi))
      have zstats := d8_index_stats (hI u hut) (job u hu hut) (ends u hu hut) hf
      have hsel : Finset.univ.image f ∈ d8_sel (S u) := by
        rw [d8_sel, job u hu hut]
        change Finset.univ.image f ∈ d8_selOf (S u) (M u) dir
        refine ⟨(d8_seg_index (hI u hut) (ends u hu hut)).2 ⟨hfpre, f, rfl, hf⟩, Or.inr ?_⟩
        rcases hfkind with hflatF | ⟨hEq, hflo⟩
        · exact Or.inr (zstats.2.mpr (fun i hi j hj => (hflatF i hi).trans (hflatF j hj).symm))
        · left
          calc
            _ = (movers.image fun i => dist (f i) (E i)).min := zstats.1
            _ = (B : WithTop ℝ) := d8_min_of_attained hflo hfhit
            _ = (movers.image (R u)).min := (liveMin u hu hut hEq hfloor).symm
            _ = _ := (d8_index_stats (hI u hut) (job u hu hut) (ends u hu hut) (live u hut)).1.symm
      obtain ⟨j, hj, hjB⟩ := hfhit
      have h8 : (S u).card = 8 := by
        change (Finset.univ.image (r.posAt u)).card = 8
        rw [Finset.card_image_of_injective _ (hI u hut), Finset.card_univ, Fintype.card_fin]
      have hc := (pcd_job (job u hu hut)).2
      have h2u : ucfClass (S u) = 2 := (ucfClass_prefix hP hI hu hut).trans h2
      have hq := pcrit_cover (hfin (S u) hc h2u h8) hsel
        (Finset.mem_image_of_mem f (Finset.mem_univ j))
      have hqC : f j ∈ Cr (S u) := by
        rw [hCr (S u) hc h2u h8]
        exact Finset.mem_union_right _ hq
      have hjs : f j ∈ segment ℝ (r.posAt u j) (d8_end (S u) dir (r.posAt u j)) := by
        rw [← ends u hu hut j hj]
        exact hf.2.2 j hj
      have hlevel := d8_residual_level (job u hu hut)
        (Finset.mem_image_of_mem (r.posAt u) (Finset.mem_univ j)) hjs
      rw [← ends u hu hut j hj, hjB] at hlevel
      exact ⟨f j, hqC, hlevel⟩
    have hfloor := d8_run_floor hG r hF hP hI hE hv
      (fun i hi => hBL.trans (hL i hi))
      (fun u hu huv => by
        obtain ⟨j, hj, h⟩ := habove
        exact ⟨j, hj, h.trans_le (reach u hu huv.le j hj)⟩)
      hcrit v (hs.trans hsv) le_rfl
    obtain ⟨j, hj, hjB⟩ := hbelow
    rcases hV with ⟨hvt, hsel⟩ | he
    · have hvAlong := along v (hs.trans hsv) hvt hb hReach
      have vStats := d8_index_stats (hI v hvt) (job v (hs.trans hsv) hvt)
        (ends v (hs.trans hsv) hvt) hvAlong
      rw [d8_sel, job v (hs.trans hsv) hvt] at hsel
      change T ∈ d8_selOf (S v) (M v) dir at hsel
      rcases hsel.2 with hnV | hlead | hfV
      · exact hns v (hs.trans hsv) hvt hnV
      · obtain ⟨k, hk, hkmin⟩ := d8_residual_attained hm (R v)
        have hlead' : (movers.image fB).min = (movers.image (R v)).min :=
          vStats.1.symm.trans (hlead.trans
            (d8_index_stats (hI v hvt) (job v (hs.trans hsv) hvt)
              (ends v (hs.trans hsv) hvt) (live v hvt)).1)
        have hle := Finset.min_le (Finset.mem_image_of_mem fB hj)
        rw [hlead', d8_min_of_attained hkmin ⟨k, hk, rfl⟩] at hle
        exact (not_lt_of_ge (hfloor k hk)) ((WithTop.coe_le_coe.mp hle).trans_lt hjB)
      · exact hflat (vStats.2.mp hfV)
    · exact (not_lt_of_ge (hfloor j hj)) (by simpa only [fB, R, he] using hjB)
  · have hlo (i : Fin 8) (hi : i ∈ movers) : L ≤ fB i :=
      le_of_not_gt (fun h => hlt ⟨i, hi, h⟩)
    have hfloor (i : Fin 8) (hi : i ∈ movers) : L ≤ R s i :=
      (hlo i hi).trans (reach s hs hsv i hi)
    have hlB : fB l = L := le_antisymm
      ((reach s hs hsv l hl).trans (residual_mono start s le_rfl hs (by omega) l hl)) (hlo l hl)
    refine Or.inr (Or.inl ?_)
    calc
      _ = (movers.image fB).min := statB.1
      _ = (L : WithTop ℝ) := d8_min_of_attained hlo ⟨l, hl, hlB⟩
      _ = (movers.image (R s)).min := (liveMin s hs hst rfl hfloor).symm
      _ = _ := (d8_index_stats (hI s hst) (job s hs hst) (ends s hs hst) (live s hst)).1.symm

/-- Lemma 5.2.21 (envelope): along a cautious prefix from a frozen class-2 configuration of eight robots, the selected completions only shrink, that is `d8_sel (cfgAt r t) ⊆ d8_sel (cfgAt r start)`. -/
theorem d8_run_mono {Cr : CritRule}
    (hfin : ∀ S : Finset P, ¬ IsCoRadial S → ucfClass S = 2 → S.card = 8 → (d8_sel S).Finite)
    (hCr : ∀ S, ¬ IsCoRadial S → ucfClass S = 2 → S.card = 8 →
      Cr S = crHalf S ∪ pcritOf (d8_sel S))
    {tg : View .none → P} (hG : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo 8 tg)) {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin 8)} (hF : FrozenAt r start) (h2 : ucfClass (cfgAt r start) = 2)
    (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t, Function.Injective (r.posAt s)) :
    d8_sel (cfgAt r t) ⊆ d8_sel (cfgAt r start) := by
  intro T hT
  let E := fun i => d8_end (cfgAt r start) dir (r.posAt start i)
  have hE : ∀ i ∈ movers, E i = d8_end (cfgAt r start) dir (r.posAt start i) := fun _ _ => rfl
  obtain ⟨hjob, -, -, hfeet, -⟩ := hP.2 t hP.1 le_rfl
  have hEt : ∀ i ∈ movers, E i = d8_end (cfgAt r t) dir (r.posAt t i) := by
    intro i hi
    obtain ⟨hf, ha⟩ := hfeet i hi
    rw [hE i hi, d8_end, d8_end, hf, ha]
  have hseg : T ∈ d8_seg (cfgAt r t) (movers.image (r.posAt t)) dir := by
    have h := hT
    rw [d8_sel, hjob] at h
    exact h.1
  obtain ⟨hpre, b, rfl, hb⟩ := (d8_seg_index (hI t le_rfl) hEt).1 hseg
  have ht := d8_run_track hG r hF hP hI hE (u := start) (v := t) le_rfl hP.1 (by omega)
  have hb₀ : d8Along (r.posAt start) b movers E :=
    ⟨hb.1, fun i hi => (hb.2.1 i hi).trans (ht.2 i hi), fun i hi =>
      (convex_segment _ _).segment_subset (ht.1 i hi) (right_mem_segment ℝ _ _) (hb.2.2 i hi)⟩
  have hreach (i : Fin 8) (hi : i ∈ movers) : dist (b i) (E i) ≤ dist (r.posAt t i) (E i) :=
    (d8_segment_residual (ht.1 i hi) (hb₀.2.2 i hi)).1 (hb.2.2 i hi)
  exact d8_run_selected hfin hCr hG r hF h2 hP hI hE (by omega) hpre hb₀ hreach
    (Or.inl ⟨le_rfl, hT⟩) le_rfl hP.1 hP.1

/-- Lemma 5.2.21 / Thm 5.2.22: if the configuration after the cautious prefix, `cfgAt r (t + 1)`, is Pre-regular (with positions injective up to `t + 1`), then it is selected by `d8_sel` at every instant `s` with `start ≤ s ≤ t`. -/
theorem d8_run_cover {Cr : CritRule}
    (hfin : ∀ S : Finset P, ¬ IsCoRadial S → ucfClass S = 2 → S.card = 8 → (d8_sel S).Finite)
    (hCr : ∀ S, ¬ IsCoRadial S → ucfClass S = 2 → S.card = 8 →
      Cr S = crHalf S ∪ pcritOf (d8_sel S))
    {tg : View .none → P} (hG : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo 8 tg)) {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin 8)} (hF : FrozenAt r start) (h2 : ucfClass (cfgAt r start) = 2)
    (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t + 1, Function.Injective (r.posAt s))
    (hPre : IsPreRegular (cfgAt r (t + 1))) {s : ℕ} (hs1 : start ≤ s) (hs2 : s ≤ t) :
    cfgAt r (t + 1) ∈ d8_sel (cfgAt r s) := by
  let E := fun i => d8_end (cfgAt r start) dir (r.posAt start i)
  have hE : ∀ i ∈ movers, E i = d8_end (cfgAt r start) dir (r.posAt start i) := fun _ _ => rfl
  have hIt : ∀ u ≤ t, Function.Injective (r.posAt u) := fun u hu => hI u (by omega)
  obtain ⟨hseg, hfix⟩ := d8_run_track hG r hF hP hIt hE
    (u := start) (v := t + 1) le_rfl (by omega) le_rfl
  exact d8_run_selected hfin hCr hG r hF h2 hP hIt hE le_rfl hPre
    ⟨hI (t + 1) le_rfl, hfix, hseg⟩ (fun _ _ => le_rfl) (Or.inr rfl) hs1 hs2 (by omega)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
