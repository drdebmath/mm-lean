module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCoRadial
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialResidual

@[expose] public section

/-!
# ASYNC uniform circle formation: Central phase, pending radial move outside Half-disk

Subtask of `central_look_or_entry` (AsyncCircleLookCentral). From a frozen, not Regular, not
Pre-regular, Central configuration at `u0`, only the robot `c` at the centre has moved: at `u1` it
has left the centre for the first time, every other robot still stands at its `u0` position with a
singleton path, and the path of `c` lies in the radius `[centre, d]`, where `d` is on `SEC/3` and
co-radial with no other robot (procedure Central, p. 36). Here the configuration at `u1` is not
Half-disk: it is Co-radial (procedure Co-radial moves only the non-co-radial robots inside SED/3,
radially, while the move of `c` is pending; radial moves keep it not Half-disk) or of a later class
(then `u1` itself should be an inner-disk entry). Flocchini2017Uniform arXiv, Lemma 5.3.6 p. 61,
Lemmas 5.3.4-5.3.5 pp. 59-60.

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6 (Central then Co-radial or later), pp. 59-61 | `central_pending_radial_look_or_entry` | PROVED (Look safety or phase entry) |
-/
namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Co-radial rays chain: if `b` is not the centre of `S`, then `a` co-radial with `b` and `b` co-radial with `c` give `a` co-radial with `c`. -/
private theorem centralRadial_trans {S : Finset P} {a b c : P} (hb : b ≠ center S)
    (hab : CoRadialRay S a b) (hbc : CoRadialRay S b c) : CoRadialRay S a c :=
  hab.trans hbc fun hz => (hb (sub_eq_zero.mp hz)).elim

/-- The closed disk SED/3 is convex: a point on the segment between two points of SED/3 lies in SED/3. -/
private theorem centralRadial_segment_disk {S : Finset P} {a b q : P}
    (ha : InSED3 S a) (hb : InSED3 S b) (hq : q ∈ segment ℝ a b) : InSED3 S q :=
  (convex_closedBall (center S) (radius S / 3)).segment_subset ha hb hq

/-- A residual segment that reaches the boundary of SED/3 has reached its endpoint. -/
private theorem centralRadial_at_boundary {S : Finset P} {a b q : P}
    (ha : InInt3 S a) (hb : InSED3 S b) (hq : q ∈ segment ℝ a b)
    (hn : ¬ InInt3 S q) : q = b := by
  by_contra hqb
  have hqa : q ≠ a := fun h => hn (h.symm ▸ ha)
  have hab : a ≠ b := by
    intro he
    apply hqa
    simpa only [← he, segment_same, Set.mem_singleton_iff] using hq
  exact hn (openSegment_subset_ball_of_ne ha.le hb hab
    (mem_openSegment_of_ne_left_right hqa.symm (fun h => hqb h.symm) hq))

/-- For a point `a` strictly inside SED/3 and not at the centre, every point `q` of the segment from `a` to its `antiFoot` is not the centre, is co-radial with `a`, and lies in SED/3. -/
private theorem centralRadial_antiFoot {S : Finset P} {a q : P}
    (ha : a ≠ center S) (hi : InInt3 S a) (hq : q ∈ segment ℝ a (antiFoot S a)) :
    q ≠ center S ∧ CoRadialRay S a q ∧ InSED3 S q := by
  let k := (radius S / 3) / dist a (center S)
  have hd := dist_pos.mpr ha
  have hk : 0 < k := div_pos (hd.trans hi) hd
  have he : antiFoot S a - center S = k • (a - center S) := add_sub_cancel_left _ _
  have hb : InSED3 S (antiFoot S a) := by
    unfold InSED3
    rw [dist_eq_norm, he, norm_smul, Real.norm_of_nonneg hk.le, ← dist_eq_norm]
    exact (div_mul_cancel₀ _ hd.ne').le
  obtain ⟨s, hs, hs1, hqs⟩ := chg_seg_param hq
  have hdiff : antiFoot S a - a = (k - 1) • (a - center S) := by
    rw [sub_smul, one_smul, ← he]
    abel
  have hq' : q - center S = (1 - s + s * k) • (a - center S) := by
    calc
      q - center S = (q - a) + (a - center S) := by abel
      _ = _ := by rw [hqs, hdiff]; module
  have hp : 0 < 1 - s + s * k := by
    rcases hs.eq_or_lt with hz | hs'
    · simp [← hz]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hs1) (mul_pos hs' hk)
  refine ⟨sub_ne_zero.mp (hq' ▸ smul_ne_zero hp.ne' (sub_ne_zero.mpr ha)), ?_,
    centralRadial_segment_disk hi.le hb hq⟩
  change SameRay ℝ (a - center S) (q - center S)
  rw [hq']
  exact SameRay.sameRay_nonneg_smul_right _ hp.le

/-- During the first Co-radial branch, only robots on exclusive rays can have pending paths. -/
structure CentralRadialPath {n : ℕ} (S : Finset P) (x : Fin n → P)
    (i : Fin n) (a : P) (p : Set P) : Prop where
  ray : ∀ q ∈ p, q ≠ center S ∧ CoRadialRay S (x i) q
  disk : p = {x i} ∨ InSED3 S (x i) ∧ p ⊆ {q | InSED3 S q}
  active : p = {a} ∨ InInt3 S a ∧
    ∀ j, j ≠ i → ¬ CoRadialRay S (x i) (x j)

/-- Lemma 5.3.6 after the Central move starts, when the configuration is not Half-disk. -/
theorem central_pending_radial_look_or_entry {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P)
    (pos_mem : ∀ u i, r.posAt u i ∈ path u i)
    (idle : ∀ u i, (r.state u).phase i = .idle → path u i = {r.posAt u i})
    (frozen : ∀ u, FrozenAt r u ↔ ∀ i, path u i = {r.posAt u i})
    (shrink : ∀ u i, ¬ (r.ev u = .look i ∧ (r.state u).phase i = .idle) →
      path (u + 1) i ⊆ path u i)
    (fresh : ∀ u i, (r.state u).phase i = .idle → r.ev u = .look i →
      r.posAt (u + 1) i = r.posAt u i ∧
        ∃ d ∈ genDest W Fs Cr (cfgAt r u) (r.posAt u i),
          path (u + 1) i ⊆ segment ℝ (r.posAt u i) d)
    (moving : ∀ u i d, (r.state u).phase i = .moving d → path u i = segment ℝ (r.posAt u i) d)
    (looked : ∀ u i a cf, (r.state u).phase i = .looked a cf →
      path u i = segment ℝ (r.posAt u i)
        ((PlaneAlgo.system axes_async (localAlgo n tg)).move a cf i
          ((PlaneAlgo.algorithm axes_async (localAlgo n tg)).compute ((r.state u).conf i).2
            ((PlaneAlgo.system axes_async (localAlgo n tg)).look a cf i)).2.2))
    (u0 t : ℕ) (hF : FrozenAt r u0)
    (hreg : ¬ IsRegular (cfgAt r u0)) (hpre : ¬ IsPreRegular (cfgAt r u0))
    (hcen : IsCentral (cfgAt r u0))
    (hD : ∀ s ≤ t, ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (c : Fin n) (u1 : ℕ) (h01 : u0 < u1) (h1t : u1 ≤ t) (d : P)
    (hc0 : r.posAt u0 c = center (cfgAt r u0))
    (hd3 : OnSEC3 (cfgAt r u0) d)
    (hdray : ∀ z ∈ cfgAt r u0, z ≠ center (cfgAt r u0) →
      ¬ SameRay ℝ (d - center (cfgAt r u0)) (z - center (cfgAt r u0)))
    (hstill : ∀ s, u0 ≤ s → s ≤ u1 → ∀ j, j ≠ c →
      r.posAt s j = r.posAt u0 j ∧ path s j = {r.posAt u0 j})
    (hcstill : ∀ s, u0 ≤ s → s < u1 → r.posAt s c = center (cfgAt r u0))
    (hmove : r.posAt u1 c ≠ center (cfgAt r u0))
    (hpath : path u1 c ⊆ segment ℝ (center (cfgAt r u0)) d)
    (hhalf : ¬ IsHalfDisk (cfgAt r u1)) :
    (∀ i, (r.state t).phase i = .idle → r.ev t = .look i →
        ∀ j, j ≠ i → Disjoint (path (t + 1) i) (path t j)) ∨
      ∃ u ≤ t,
        (¬ IsRegular (cfgAt r u) ∧ ¬ IsPreRegular (cfgAt r u) ∧ ¬ IsCentral (cfgAt r u) ∧
          ¬ IsHalfDisk (cfgAt r u) ∧ ¬ IsCoRadial (cfgAt r u) ∧
          (∀ i, path u i = {r.posAt u i} ∨
            InInt3 (cfgAt r u) (r.posAt u i) ∧ path u i ⊆ {x | InSED3 (cfgAt r u) x}) ∧
          ∀ i j, i ≠ j → ∀ x ∈ path u i, ∀ y ∈ path u j,
            ¬ SameRay ℝ (x - center (cfgAt r u)) (y - center (cfgAt r u))) ∨
        (FrozenAt r u ∧ (IsRegular (cfgAt r u) ∨ IsPreRegular (cfgAt r u))) := by
  classical
  -- These start-class hypotheses are supplied by the parent; the residual geometry suffices here.
  have _ := And.intro hF (And.intro hreg (And.intro hpre hcen))
  let S := cfgAt r u0
  let x := r.posAt u1
  let Inv (u : ℕ) := ∀ i, CentralRadialPath S x i (r.posAt u i) (path u i)
  have mem (u : ℕ) (i : Fin n) : r.posAt u i ∈ cfgAt r u :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have inj (u : ℕ) (hu : u ≤ t) : Function.Injective (r.posAt u) := by
    intro i j he
    by_contra hij
    exact Set.disjoint_left.mp (hD u hu i j hij) (pos_mem u i) (he ▸ pos_mem u j)
  have card (u : ℕ) (hu : u ≤ t) : 5 ≤ (cfgAt r u).card := by
    unfold cfgAt
    rw [Finset.card_image_of_injective _ (inj u hu), Finset.card_fin]
    exact hn
  have hS : S.Nonempty := ⟨_, mem u0 c⟩
  have hR : 0 < radius S := by
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by
      intro he
      have hv := congrArg Fin.val he
      change (0 : ℕ) = 1 at hv
      omega
    exact radius_pos (mem u0 i) (mem u0 j) (fun h => hij (inj u0 (by omega) h))
  have old (i : Fin n) (hi : i ≠ c) : x i = r.posAt u0 i ∧ path u1 i = {x i} := by
    obtain ⟨hp, hq⟩ := hstill u1 h01.le le_rfl i hi
    refine ⟨hp, ?_⟩
    change path u1 i = {r.posAt u1 i}
    simpa only [hp] using hq
  have away_old (i : Fin n) (hi : i ≠ c) : r.posAt u0 i ≠ center S :=
    fun h => hi (inj u0 (by omega) (h.trans hc0.symm))
  have c_disk : path u1 c ⊆ {q | InSED3 S q} :=
    fun q hq => centralRadial_segment_disk (by
      unfold InSED3
      rw [dist_self]
      linarith) hd3.le (hpath hq)
  have c_excl (j : Fin n) (hj : j ≠ c) : ¬ CoRadialRay S (x c) (x j) := by
    rw [(old j hj).1]
    intro h
    exact hdray _ (mem u0 j) (away_old j hj)
      (chg_ray_transfer (hpath (pos_mem u1 c)) hmove h (sub_ne_zero.mpr (away_old j hj)))
  have c_path : (∀ q ∈ path u1 c, q ≠ center S) ∧
      (path u1 c = {x c} ∨ InInt3 S (x c)) := by
    obtain ⟨w, rfl⟩ : ∃ w, u1 = w + 1 := ⟨u1 - 1, by omega⟩
    have hw : r.posAt w c = center S := hcstill w (by omega) (by omega)
    rcases chg_step r w c with he | hi | ⟨y, hy, hxy⟩
    · exact (hmove (he.trans hw)).elim
    · have hp := idle _ _ hi
      exact ⟨fun q hq => (Set.mem_singleton_iff.mp (hp ▸ hq)) ▸ hmove, Or.inl hp⟩
    · have hp := moving _ _ _ hy
      rw [hw] at hxy
      refine ⟨fun q hq => chg_seg_ne hxy hmove (hp ▸ hq), ?_⟩
      by_cases hc : InInt3 S (x c)
      · exact Or.inr hc
      · left
        have hyD : InSED3 S y := c_disk (hp.symm ▸ right_mem_segment ℝ (x c) y)
        have hyx := centralRadial_at_boundary (show InInt3 S (center S) by
          unfold InInt3; rw [dist_self]; linarith) hyD hxy hc
        simpa only [← hyx, segment_same] using hp
  have init : Inv u1 := by
    intro i
    by_cases hi : i = c
    · subst i
      exact ⟨fun q hq => ⟨c_path.1 q hq,
        chg_sameRay (hpath (pos_mem u1 c)) (hpath hq) hmove⟩,
        Or.inr ⟨c_disk (pos_mem u1 c), c_disk⟩,
        c_path.2.imp_right fun h => ⟨h, c_excl⟩⟩
    · have hp := (old i hi).2
      refine ⟨?_, Or.inl hp, Or.inl hp⟩
      intro q hq
      have he : q = x i := Set.mem_singleton_iff.mp (hp ▸ hq)
      rw [he]
      exact ⟨(old i hi).1.symm ▸ away_old i hi, SameRay.refl _⟩
  have xaway (i : Fin n) : x i ≠ center S := (init i).ray _ (pos_mem u1 i) |>.1
  have original_bound (i : Fin n) : dist (x i) (center S) ≤ radius S := by
    by_cases hi : i = c
    · subst i
      have hh : dist (x c) (center S) ≤ radius S / 3 := c_disk (pos_mem u1 c)
      linarith
    · rw [(old i hi).1]
      exact (isSED_center hS).1 _ (mem u0 i)
  have c_stays (u : ℕ) (I : Inv u) : InSED3 S (r.posAt u c) := by
    rcases (I c).disk with hp | ⟨_, hq⟩
    · have he : r.posAt u c = x c := Set.mem_singleton_iff.mp (hp ▸ pos_mem u c)
      exact he.symm ▸ c_disk (pos_mem u1 c)
    · exact hq (pos_mem u c)
  have fixed (u : ℕ) (I : Inv u) :
      center (cfgAt r u) = center S ∧ radius (cfgAt r u) = radius S := by
    apply coRadial_sed_of_ext hS ⟨_, mem u c⟩
    · intro q hq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      rcases (I i).disk with hp | ⟨_, hs⟩
      · have he : r.posAt u i = x i := Set.mem_singleton_iff.mp (hp ▸ pos_mem u i)
        rw [he]
        exact original_bound i
      · have hh : dist (r.posAt u i) (center S) ≤ radius S / 3 := hs (pos_mem u i)
        linarith
    · intro q hq
      obtain ⟨hr, hsec⟩ := Finset.mem_filter.mp hq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      have hi : i ≠ c := by
        intro hic
        subst i
        change dist (r.posAt u0 c) (center S) = radius S at hsec
        rw [hc0, dist_self] at hsec
        linarith
      have he := (old i hi).1
      have hp := (I i).disk.resolve_right (by
        rintro ⟨hh, _⟩
        change dist (x i) (center S) ≤ radius S / 3 at hh
        change dist (r.posAt u0 i) (center S) = radius S at hsec
        rw [he, hsec] at hh
        linarith)
      have hpos : r.posAt u i = x i := Set.mem_singleton_iff.mp (hp ▸ pos_mem u i)
      rw [← he, ← hpos]
      exact mem u i
  have classes (u : ℕ) (hu : u ≤ t) (I : Inv u) :
      ¬ IsRegular (cfgAt r u) ∧ ¬ IsPreRegular (cfgAt r u) ∧ ¬ IsCentral (cfgAt r u) ∧
        ¬ IsHalfDisk (cfgAt r u) := by
    obtain ⟨hc, hr⟩ := fixed u I
    have hcd : InSED3 (cfgAt r u) (r.posAt u c) := by
      simpa only [InSED3, hc, hr] using c_stays u I
    refine ⟨?_, fun h => preRegular_not_inSED3 (card u hu) h _ (mem u c) hcd, ?_, ?_⟩
    · intro h
      have hh := coRadial_regular_onSEC (card u hu) h _ (mem u c)
      unfold OnSEC at hh
      unfold InSED3 at hcd
      rw [hh, hr] at hcd
      linarith
    · intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact (I i).ray _ (pos_mem u i) |>.1 (hi.trans hc)
    · rintro ⟨v, hv, hside⟩
      apply hhalf
      refine ⟨v, hv, ?_⟩
      intro q hq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨ha, hray⟩ := (I i).ray _ (pos_mem u i)
      have hs := hside _ (mem u i)
      rw [hc] at hs
      rw [(fixed u1 init).1]
      exact coRadial_cross_sameRay hray (sub_ne_zero.mpr (xaway i)) (sub_ne_zero.mpr ha) hs
  have ray_iff (u : ℕ) (I : Inv u) (i j : Fin n) {a b : P}
      (ha : a ∈ path u i) (hb : b ∈ path u j) :
      CoRadialRay S a b ↔ CoRadialRay S (x i) (x j) := by
    obtain ⟨ha0, hai⟩ := (I i).ray a ha
    obtain ⟨hb0, hbj⟩ := (I j).ray b hb
    exact ⟨fun h => centralRadial_trans hb0 (centralRadial_trans ha0 hai h) hbj.symm,
      fun h => centralRadial_trans (xaway j) (centralRadial_trans (xaway i) hai.symm h) hbj⟩
  have shared (u : ℕ) (hu : u ≤ t) (I : Inv u) (i : Fin n) :
      IsCoRadialPt (cfgAt r u) (r.posAt u i) ↔
        ∃ j, j ≠ i ∧ CoRadialRay S (x i) (x j) := by
    constructor
    · rintro ⟨q, hq, hne, hray⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
      refine ⟨j, fun h => hne (congrArg (r.posAt u) h.symm), ?_⟩
      apply (ray_iff u I i j (pos_mem u i) (pos_mem u j)).mp
      simpa only [(fixed u I).1] using hray
    · rintro ⟨j, hji, hray⟩
      refine ⟨_, mem u j, fun h => hji (inj u hu h).symm, ?_⟩
      have hh := (ray_iff u I i j (pos_mem u i) (pos_mem u j)).mpr hray
      simpa only [(fixed u I).1] using hh
  by_cases hco : IsCoRadial (cfgAt r u1)
  · have co (u : ℕ) (hu : u ≤ t) (I : Inv u) : IsCoRadial (cfgAt r u) := by
      obtain ⟨q, hq, hqco⟩ := hco
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨_, mem u i, (shared u hu I i).mpr ((shared u1 h1t init i).mp hqco)⟩
    by_contra hfail
    have not_frozen (u : ℕ) (hu : u ≤ t) (I : Inv u) : ¬ FrozenAt r u := by
      intro hf
      obtain ⟨hr, hp, hc, hh⟩ := classes u hu I
      exact hfail (coRadial_look_or_entry hn (W := W) (Fs := Fs) (Cr := Cr) r path pos_mem
        idle frozen shrink fresh moving looked u t hu hf hr hp hc hh (co u hu I) hD)
    have look_step (u : ℕ) (hu : u ≤ t) (I : Inv u) (i : Fin n)
        (hi : (r.state u).phase i = .idle) (he : r.ev u = .look i) :
        CentralRadialPath S x i (r.posAt (u + 1) i) (path (u + 1) i) ∧
        (path (u + 1) i = path u i ∨ ∀ j, j ≠ i → ¬ CoRadialRay S (x i) (x j)) := by
      obtain ⟨hc, hr⟩ := fixed u I
      obtain ⟨hrg, hpr, hcn, hh⟩ := classes u hu I
      have hjob : ∃ y ∈ cfgAt r u, ¬ IsCoRadialPt (cfgAt r u) y ∧ InInt3 (cfgAt r u) y := by
        have hex : ∃ k, path u k ≠ {r.posAt u k} := by
          by_contra! hn
          exact not_frozen u hu I ((frozen u).mpr hn)
        obtain ⟨k, hk⟩ := hex
        obtain ⟨hint, hexcl⟩ := (I k).active.resolve_left hk
        exact ⟨_, mem u k, fun h => by
          obtain ⟨j, hj, hjr⟩ := (shared u hu I k).mp h
          exact hexcl j hj hjr, by simpa only [InInt3, hc, hr] using hint⟩
      obtain ⟨hpos, D, hD', hsub⟩ := fresh u i hi he
      have hd : D = if ¬ IsCoRadialPt (cfgAt r u) (r.posAt u i) ∧
          InInt3 (cfgAt r u) (r.posAt u i) then antiFoot (cfgAt r u) (r.posAt u i)
          else r.posAt u i := by
        by_cases hm : ¬ IsCoRadialPt (cfgAt r u) (r.posAt u i) ∧
            InInt3 (cfgAt r u) (r.posAt u i) <;>
          simpa [genDest, genStep, coRadialDest, orStay, hrg, hpr, hcn, hh, co u hu I, hjob, hm]
            using hD'
      split at hd
      · rename_i hm
        obtain ⟨ha, hRay⟩ := (I i).ray _ (pos_mem u i)
        have hint : InInt3 S (r.posAt u i) := by simpa only [InInt3, hc, hr] using hm.2
        have hexcl (j : Fin n) (hj : j ≠ i) : ¬ CoRadialRay S (x i) (x j) :=
          fun h => hm.1 ((shared u hu I i).mpr ⟨j, hj, h⟩)
        rw [hd, show antiFoot (cfgAt r u) (r.posAt u i) = antiFoot S (r.posAt u i) by
          simp only [antiFoot, hc, hr]] at hsub
        have geom (q : P) (hq : q ∈ path (u + 1) i) :=
          centralRadial_antiFoot ha hint (hsub hq)
        have hx : InSED3 S (x i) := by
          rcases (I i).disk with hs | ⟨hs, _⟩
          · have he' : r.posAt u i = x i := Set.mem_singleton_iff.mp (hs ▸ pos_mem u i)
            exact he' ▸ hint.le
          · exact hs
        exact ⟨⟨fun q hq => ⟨(geom q hq).1, centralRadial_trans ha hRay (geom q hq).2.1⟩,
          Or.inr ⟨hx, fun q hq => (geom q hq).2.2⟩,
          Or.inr ⟨hpos.symm ▸ hint, hexcl⟩⟩, Or.inr hexcl⟩
      · have hp : path (u + 1) i = path u i := by
          rw [idle u i hi]
          apply Set.Subset.antisymm
          · simpa only [hd, segment_same] using hsub
          · exact Set.singleton_subset_iff.mpr (hpos ▸ pos_mem (u + 1) i)
        exact ⟨by rw [hp, hpos]; exact I i, Or.inl hp⟩
    have step (u : ℕ) (hu : u ≤ t) (I : Inv u) : Inv (u + 1) := by
      intro i
      by_cases he : r.ev u = .look i ∧ (r.state u).phase i = .idle
      · exact (look_step u hu I i he.2 he.1).1
      have hs := shrink u i he
      have hm := hs (pos_mem (u + 1) i)
      have fixed_singleton {a : P} (hp : path u i = {a}) : path (u + 1) i = {a} := by
        have hq : r.posAt (u + 1) i = a := Set.mem_singleton_iff.mp (hp ▸ hm)
        exact Set.Subset.antisymm (hp ▸ hs) (Set.singleton_subset_iff.mpr
          (hq ▸ pos_mem (u + 1) i))
      refine ⟨fun q hq => (I i).ray q (hs hq),
        (I i).disk.imp fixed_singleton (fun ⟨hx, hd⟩ => ⟨hx, hs.trans hd⟩), ?_⟩
      rcases (I i).active with hp | ⟨hint, hexcl⟩
      · have hq : r.posAt (u + 1) i = r.posAt u i := Set.mem_singleton_iff.mp (hp ▸ hm)
        exact Or.inl (hq.symm ▸ fixed_singleton hp)
      by_cases hi : InInt3 S (r.posAt (u + 1) i)
      · exact Or.inr ⟨hi, hexcl⟩
      left
      rcases coRadial_event_residual r path idle moving looked he with hp | ⟨d', hp, hp'⟩
      · exact hp
      rcases (I i).disk with hfix | ⟨_, hdisk⟩
      · have hq : r.posAt (u + 1) i = x i := Set.mem_singleton_iff.mp (hfix ▸ hm)
        exact hq.symm ▸ fixed_singleton hfix
      have hd : InSED3 S d' := hdisk (hp.symm ▸ right_mem_segment ℝ (r.posAt u i) d')
      have heq := centralRadial_at_boundary hint hd (hp ▸ hm) hi
      simpa only [← heq, segment_same] using hp'
    have all (k : ℕ) : u1 + k ≤ t → Inv (u1 + k) := by
      induction k with
      | zero => simpa only [Nat.add_zero] using fun _ : u1 ≤ t => init
      | succ k ih =>
        intro hk
        exact step (u1 + k) (by omega) (ih (by omega))
    have It : Inv t := by
      have h := all (t - u1) (by omega)
      rwa [Nat.add_sub_of_le h1t] at h
    apply hfail
    left
    intro i hi he j hj
    obtain ⟨Inew, hp | hexcl⟩ := look_step t le_rfl It i hi he
    · rw [hp]
      exact hD t le_rfl i j hj.symm
    · exact Set.disjoint_left.mpr fun q hq hq' => hexcl j hj
        (centralRadial_trans (Inew.ray q hq).1 (Inew.ray q hq).2 ((It j).ray q hq').2.symm)
  · right
    refine ⟨u1, h1t, Or.inl ?_⟩
    obtain ⟨hr, hp, hc, hh⟩ := classes u1 h1t init
    obtain ⟨hcenter, hradius⟩ := fixed u1 init
    refine ⟨hr, hp, hc, hh, hco, ?_, ?_⟩
    · intro i
      rcases (init i).active with h | ⟨hi, _⟩
      · exact Or.inl h
      rcases (init i).disk with h | ⟨_, hd⟩
      · exact Or.inl h
      · exact Or.inr (by simpa only [InInt3, InSED3, hcenter, hradius] using And.intro hi hd)
    · intro i j hij a ha b hb hab
      apply hco
      refine ⟨_, mem u1 i, (shared u1 h1t init i).mpr ⟨j, hij.symm, ?_⟩⟩
      exact (ray_iff u1 init i j ha hb).mp (by simpa only [hcenter] using hab)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
