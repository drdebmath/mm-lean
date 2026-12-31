module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseFinish
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCautiousEntry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseWalkAll
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseWalkWalkers
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleOccupiedSectorCount

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the link `t_i → t_(i+1)` without a Biangular partial move

Source: [Flocchini2017Uniform] (arXiv version): Move All to SEC p. 35, Proposition 4.1.9 p. 23,
Lemmas 5.3.8-5.3.10 pp. 63-66, second paragraph of the proof of Lemma 5.3.13 p. 70. Task #6991 of
the tree of #721.

**Question.** `waiting_moves_all_foot` (#1268, Lemma 5.3.9) has a fourth outcome: in a Biangular
configuration Move All to SEC sends only one strong analogy class to `SEC`, and the configuration
reached can be Ready with internal robots off their new finish lines. Can this happen inside a link
`t_i → t_(i+1)`?

**Answer: no, for any walker and finish rules with `RulesOk`.** The link starts Move All to SEC from
`finishCfg Fs R(t_i)`, which is Valid *and Ready* (Lemma 5.3.10). In a Valid and Ready set an
occupied sector holds one or two internal points (Proposition 4.1.9). The partial move needs every
external point in one strong class `C` and an internal point `y ∈ C`; both neighbours of `y` lie in
the other strong class, so they are internal and in the sector of `y`, which then holds three
internal points. Hence `selectC` contains every internal robot (`ready_subset_selectC`), one class
move brings all robots to `SEC` (`waiting_moves_all_ready`), and the statements of `walk_phase`
(#974) and `phases_link` (#964) hold unchanged.

The configuration with `n = 12`, `E = {0, 10, 120, 130, 240, 250}` degrees and internal robots at
`{60, 70, 180, 190, 300, 310}` (note on #964) is not a counterexample: `E` meets both strong
classes, so the first rule of p. 35 does not apply and all internal robots move together.

The fourth outcome of `waiting_moves_all_foot` is still needed there, since that lemma also starts
from Waiting configurations that are not Ready. The proof of Lemma 5.3.9 (pp. 64-65) omits it; the
proof of Lemma 5.3.13 needs Lemma 5.3.9 after `t_1` only from Ready configurations (p. 70), where
the omission is harmless by `ready_subset_selectC`.

| Source | Lean name | Status |
| --- | --- | --- |
| p. 35 with Prop. 4.1.9: from Valid, Waiting and Ready, Move All to SEC selects every internal robot | `ready_subset_selectC` | PROVED |
| Lemma 5.3.9 from a Ready configuration (no partial move) | `waiting_moves_all_ready` | PROVED, assuming `RulesOk`, `CritOk`, `GenSpec`, collision freedom `hI` (#962), fairness |
| Lemma 5.3.10, state of `finishCfg` | `finishCfg_facts` | PROVED, same hypotheses, `¬ Goal`, `LinkAt` |
| p. 35, walkers already home | `link_home_stay` | PROVED, same hypotheses |
| Lemmas 5.3.8-5.3.9, statement of `walk_phase` (#974) | `walk_phase_two` | PROVED, same hypotheses |
| Lemma 5.3.13, second paragraph p. 70, statement of `phases_link` (#964) | `phases_link_two` | PROVED, same hypotheses |

No definition changes: `LinkAt`, `nextS`, `ValidChainLink` and `finish_phase` (#973) stay, so the
consumers (`phases`, `no_valid_chain`, `five_solver`, `many_solver`) keep their statements.
`finishCfg_facts`, `link_home_stay` and the Lemma 5.3.8 part of `walk_phase_two` are the proofs of
#974 (`AsyncCirclePhaseWalk`), repeated because that file held an open `sorry`.

Remaining, for the coordinator (no statement is open): in `AsyncCirclePhaseWalk` import this module
and close `walk_phase` with
`walk_phase_two hn hR hC hT r h0 hI hF hG hL ht1 hz hc`; #964, #973 and #751 need no restub.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- A point and its clockwise successor in a set of period 2 have different clockwise angle
sequences (the two strong analogy classes alternate). -/
private theorem alpha_succ_ne {S : Finset P} (hC : ¬ IsCoRadial S) (hp : period S = 2) {x : P}
    (hx : x ∈ S) : alphaSeq S (cwSeq S x 1) ≠ alphaSeq S x := by
  classical
  intro h
  rw [osc_alpha_rot hC hx 1] at h
  have hs : S.image (alphaSeq S) ⊆ {alphaSeq S x} := by
    intro L hL
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hL
    obtain ⟨i, -, rfl⟩ := osc_seq_surj hC hx hz
    rw [osc_alpha_rot hC hx i, p4s_rot_mod h i, Nat.mod_one, List.rotate_zero]
    exact Finset.mem_singleton_self _
  have hc := Finset.card_le_card hs
  have hp' : (S.image (alphaSeq S)).card = 2 := by
    unfold period at hp
    convert hp
  rw [hp', Finset.card_singleton] at hc
  omega

open Classical in
open Classical in
/-- If `z` and its clockwise successor are internal, they lie in the same main sector of the
external points. -/
private theorem succ_sameSector {S : Finset P} (hC : ¬ IsCoRadial S) {z : P}
    (hz : z ∈ S) (hzE : z ∉ extPts S) (hsE : cwSeq S z 1 ∉ extPts S) :
    ∀ e ∈ extPts S, cw (center S) z (cwSeq S z 1) < cw (center S) z e := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := osc_seq_surj hC hz (Finset.mem_filter.1 he).1
  have h0 : i ≠ 0 := by
    rintro rfl
    exact hzE he
  have h1 : i ≠ 1 := by
    rintro rfl
    exact hsE he
  exact osc_seq_lt hC hz (by omega) hi

/-- From a Valid, Waiting and Ready configuration, Move All to SEC (p. 35) selects every internal
robot. In the Biangular branch an internal point `y` of the strong class holding all external points
would have both neighbours internal and in its own sector, but an occupied sector of a Valid and
Ready set holds at most two internal points (Proposition 4.1.9). -/
theorem ready_subset_selectC {S : Finset P} (hV : IsValid S) (hW : IsWaiting S)
    (hRd : IsReady S) : intPts S ⊆ selectC S := by
  classical
  by_cases hint : (intPts S).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hint]
    exact Finset.empty_subset _
  have h5 : 5 ≤ S.card := hV.1
  have hC : ¬ IsCoRadial S := hV.2.1
  unfold selectC
  rcases hb : (if IsBiangular S then extClass (strongClass S) S else none) with _ | C
  · -- the other branches select an analogy class holding an internal point
    rcases hd : (if IsDoubleBiangular S then extClass (analogyClass S) S else none) with _ | D
    · dsimp only
      obtain ⟨x0, hx0⟩ := hint
      obtain ⟨hx0I, hx0o⟩ := Finset.mem_filter.1 hx0
      have hT : (S.filter fun z => ∃ y ∈ analogyClass S z, ¬ OnSEC S y).Nonempty :=
        ⟨x0, Finset.mem_filter.2 ⟨hx0I, x0, Finset.mem_filter.2 ⟨hx0I, rfl⟩, hx0o⟩⟩
      obtain ⟨z0, hz0, hmin⟩ := Finset.exists_min_image _ (fun z => (analogyClass S z).card) hT
      obtain ⟨hz0I, hz0y⟩ := Finset.mem_filter.1 hz0
      exact (mas_pick (Q := fun C => (∃ y ∈ C, ¬ OnSEC S y) ∧
          ∀ z ∈ S, (∃ y ∈ analogyClass S z, ¬ OnSEC S y) → C.card ≤ (analogyClass S z).card)
        hW (fun C hC => hC.1)
        ⟨z0, hz0I, hz0y, fun z hz hzy => hmin z (Finset.mem_filter.2 ⟨hz, hzy⟩)⟩).2
    · dsimp only
      split_ifs at hd with hdb
      obtain ⟨⟨e, -, he⟩, -, y, hy, hyo⟩ := cj_extClass_spec hd
      exact (mas_class (m := mu S e) hW (by rw [he]; rfl) hy hyo).2
  · exfalso
    split_ifs at hb with hbi
    obtain ⟨⟨e, -, he⟩, hEC, y, hyC, hyo⟩ := cj_extClass_spec hb
    have hmC : ∀ z, z ∈ C ↔ z ∈ S ∧ alphaSeq S z = alphaSeq S e := fun z => by
      rw [he]
      exact Finset.mem_filter
    obtain ⟨hyS, hya⟩ := (hmC y).1 hyC
    have hyE : y ∉ extPts S := fun h => hyo (Finset.mem_filter.1 h).2
    -- the clockwise neighbour `u` and the counterclockwise neighbour `z` of `y`
    have huS : cwSeq S y 1 ∈ S := fc_seq_mem hyS 1
    have hzS : cwSeq S y (S.card - 1) ∈ S := fc_seq_mem hyS _
    have hzy : cwSeq S (cwSeq S y (S.card - 1)) 1 = y := by
      rw [osc_seq_add, Nat.sub_add_cancel (by omega)]
      exact fc_seq_card hC hyS
    have huE : cwSeq S y 1 ∉ extPts S := fun h =>
      alpha_succ_ne hC hbi hyS (((hmC _).1 (hEC h)).2.trans hya.symm)
    have hzE : cwSeq S y (S.card - 1) ∉ extPts S := fun h => by
      have hne := alpha_succ_ne hC hbi hzS
      rw [hzy] at hne
      exact hne (hya.trans ((hmC _).1 (hEC h)).2.symm)
    have hin : ∀ w ∈ S, w ∉ extPts S → w ∈ intPts S := fun w hw hwE =>
      Finset.mem_filter.2 ⟨hw, fun h => hwE (Finset.mem_filter.2 ⟨hw, h⟩)⟩
    have hsu : SameSector (center S) (extPts S) y (cwSeq S y 1) :=
      Or.inl (succ_sameSector hC hyS hyE huE)
    have hsz : SameSector (center S) (extPts S) y (cwSeq S y (S.card - 1)) := by
      right
      have h := succ_sameSector hC hzS hzE (by rw [hzy]; exact hyE)
      rwa [hzy] at h
    have hsy : SameSector (center S) (extPts S) y y := by
      left
      intro e' he'
      obtain ⟨i, hi, rfl⟩ := osc_seq_surj hC hyS (Finset.mem_filter.1 he').1
      have h0 : i ≠ 0 := by
        rintro rfl
        exact hyE he'
      exact osc_seq_lt hC hyS (i := 0) (by omega) hi
    have hy0 : cwSeq S y 0 = y := rfl
    have hyu : y ≠ cwSeq S y 1 := fun h => by
      have := osc_seq_inj hC hyS (i := 0) (j := 1) (by omega) (by omega) (hy0.trans h)
      omega
    have hyz : y ≠ cwSeq S y (S.card - 1) := fun h => by
      have := osc_seq_inj hC hyS (i := 0) (j := S.card - 1) (by omega) (by omega) (hy0.trans h)
      omega
    have huz : cwSeq S y 1 ≠ cwSeq S y (S.card - 1) := fun h => by
      have := osc_seq_inj hC hyS (i := 1) (j := S.card - 1) (by omega) (by omega) h
      omega
    have h3 : 3 ≤ ((intPts S).filter fun w => SameSector (center S) (extPts S) y w).card := by
      rw [← Finset.card_eq_three.2 ⟨y, cwSeq S y 1, cwSeq S y (S.card - 1), hyu, hyz, huz, rfl⟩]
      apply Finset.card_le_card
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_filter.2 ⟨hin _ hyS hyE, hsy⟩
      · exact Finset.mem_filter.2 ⟨hin _ huS huE, hsu⟩
      · exact Finset.mem_filter.2 ⟨hin _ hzS hzE, hsz⟩
    rcases fsc_occupied_sector_count hV hRd with h | h
    · have := h y (hin y hyS hyE)
      omega
    · have := h y (hin y hyS hyE)
      omega

/-- Lemma 5.3.9 from a Ready configuration: frozen in a Valid, Waiting and Ready configuration with
the internal robots on their finish lines, some of them not walkers, a fair collision-free run
freezes later Regular, Pre-regular, or Valid and Waiting with every robot on `SEC` and the same
footprint set. The Biangular partial move (fourth outcome of `waiting_moves_all_foot`) does not
occur, because the selected class holds every internal robot (`ready_subset_selectC`). -/
theorem waiting_moves_all_ready {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {s : ℕ} (hz : FrozenAt r s)
    (hV : IsValid (cfgAt r s)) (hW : IsWaiting (cfgAt r s)) (hRd : IsReady (cfgAt r s))
    (hFL : ∀ x ∈ intPts (cfgAt r s), OnFinishLine Fs (cfgAt r s) x)
    (hsub : ¬ intPts (cfgAt r s) ⊆ W (cfgAt r s))
    (hNR : ¬ IsRegular (cfgAt r s)) (hNP : ¬ IsPreRegular (cfgAt r s))
    (hNC : ¬ IsCentral (cfgAt r s)) :
    ∃ t', s ≤ t' ∧ FrozenAt r t' ∧ (IsRegular (cfgAt r t') ∨ IsPreRegular (cfgAt r t') ∨
      (IsValid (cfgAt r t') ∧ IsWaiting (cfgAt r t') ∧ ¬ IsCentral (cfgAt r t') ∧
        (∀ x ∈ cfgAt r t', OnSEC (cfgAt r t') x) ∧
        footSet (cfgAt r t') = footSet (cfgAt r s))) := by
  classical
  have hsel := ready_subset_selectC hV hW hRd
  have hjob := (moveAll_start_job hn hR
    (by simp [cfgAt, Finset.card_image_of_injective _ (hI s)]) hV hW (fun _ => hFL) hsub hNR hNP
    hNC).1
  clear hV hW hRd hFL hsub hNR hNP hNC
  have hcard (u : ℕ) : (cfgAt r u).card = n := by
    simp [cfgAt, Finset.card_image_of_injective _ (hI u)]
  generalize hS : cfgAt r s = S at hjob hsel ⊢
  let movers : Finset (Fin n) := Finset.univ.filter fun i => r.posAt s i ∈ selectC S
  have hmv : movers.image (r.posAt s) = selectC S := by
    ext x
    simp only [movers, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      have hxS := selectC_subset S hx
      rw [← hS] at hxS
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxS
      exact ⟨i, hx, rfl⟩
  have hjob' : cautiousJob W Fs (cfgAt r s) = some (true, movers.image (r.posAt s)) := by
    rw [hmv, hS]
    exact hjob
  obtain ⟨t1, hst1, hz1, hout1⟩ :=
    cautious_phase_end hn hR hC hT r hI hF hz (dir := true) (movers := movers) hjob'
  rcases hout1 with hpre | hpos
  · exact ⟨t1, hst1, hz1, Or.inr (Or.inl hpre)⟩
  have hcfg : cfgAt r t1 = (S \ selectC S) ∪ (selectC S).image (foot S) := by
    ext x
    change x ∈ Finset.univ.image (r.posAt t1) ↔ _
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : r.posAt s i ∈ selectC S
      · have hm : i ∈ movers := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        rw [hpos i]
        simp only [hm, ↓reduceIte, hS]
        exact Or.inr ⟨_, hi, rfl⟩
      · have hm : i ∉ movers := fun h => hi (Finset.mem_filter.mp h).2
        rw [hpos i]
        simp only [hm, ↓reduceIte]
        refine Or.inl ⟨?_, hi⟩
        rw [← hS]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · rintro (⟨hx, hxC⟩ | ⟨y, hy, rfl⟩)
      · rw [← hS] at hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        have hm : i ∉ movers := fun h => hxC (Finset.mem_filter.mp h).2
        exact ⟨i, by rw [hpos i]; simp only [hm, ↓reduceIte]⟩
      · have hyS := selectC_subset S hy
        rw [← hS] at hyS
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hyS
        have hm : i ∈ movers := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
        exact ⟨i, by rw [hpos i]; simp only [hm, ↓reduceIte, hS]⟩
  have hcardS : S.card = n := by
    rw [← hS]
    exact hcard s
  have hG := moveAll_step_geometry hn hR hcardS hjob (Or.inl hsel)
  simp only [← hcfg] at hG
  obtain ⟨-, -, -, hf1, hnc1, -, hI1, hcls⟩ := hG
  have hemp : intPts (cfgAt r t1) = ∅ := by
    rw [hI1]
    exact Finset.sdiff_eq_empty_iff_subset.2 hsel
  rcases hcls with h | h | ⟨hv, hw, hall⟩ | ⟨-, -, x, hx, -⟩ | ⟨-, ⟨x, hx⟩, -⟩
  · exact ⟨t1, hst1, hz1, Or.inl h⟩
  · exact ⟨t1, hst1, hz1, Or.inr (Or.inl h)⟩
  · exact ⟨t1, hst1, hz1, Or.inr (Or.inr ⟨hv, hw, hnc1, hall, hf1⟩)⟩
  · rw [hemp] at hx
    exact absurd hx (Finset.notMem_empty x)
  · rw [hemp] at hx
    exact absurd (Finset.mem_inter.1 hx).1 (Finset.notMem_empty x)

/-- The configuration `finishCfg Fs R(t_i)` reached by Lemma 5.3.10 (proof of Lemma 5.3.13 p. 70,
with Lemmas 5.3.9-5.3.10): it is Valid and Ready (the invariant `finish_run_safe` at the first time
the internal robots are home), its internal robots stand on their finish lines (each is the
anti-footprint of its own finish point), hence it is Waiting (`ready_finished_waiting`), and no
robot is at the centre. -/
theorem finishCfg_facts {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hL : LinkAt W r t) {t1 : ℕ}
    (hc : cfgAt r t1 = finishCfg Fs (cfgAt r t)) :
    IsValid (cfgAt r t1) ∧ IsReady (cfgAt r t1) ∧ IsWaiting (cfgAt r t1) ∧
      ¬ IsCentral (cfgAt r t1) ∧ ∀ x ∈ intPts (cfgAt r t1), OnFinishLine Fs (cfgAt r t1) x := by
  classical
  have hex : ∃ s, t ≤ s ∧ FinHome Fs r t s := by
    obtain ⟨s0, hs0t, hs0⟩ := finish_run_home hn hR hC hT r h0 hI hF hG hL
    exact ⟨s0, hs0t, hs0⟩
  have hs : t ≤ Nat.find hex ∧ FinHome Fs r t (Nat.find hex) := Nat.find_spec hex
  have hmin : ∀ u, t ≤ u → u < Nat.find hex → ¬ FinHome Fs r t u :=
    fun u hu hus hH => Nat.find_min hex hus ⟨hu, hH⟩
  obtain ⟨hcard, hV, hRd, hcen, hrad, -, hext, hint, -⟩ :=
    finish_run_safe hn hR hC hT r h0 hI hF hG hL hs.1 hmin
  -- the configuration at the first home time is the finish configuration
  have hcs : cfgAt r (Nat.find hex) = finishCfg Fs (cfgAt r t) := by
    unfold finishCfg
    ext y
    rw [Finset.mem_union, Finset.image_image]
    constructor
    · intro hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      have hR0 : r.posAt t i ∈ cfgAt r t := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      by_cases he : OnSEC (cfgAt r t) (r.posAt t i)
      · have he' : r.posAt t i ∈ extPts (cfgAt r t) := Finset.mem_filter.2 ⟨hR0, he⟩
        left
        rw [(hext i he').1]
        exact he'
      · have hi' : r.posAt t i ∈ intPts (cfgAt r t) := Finset.mem_filter.2 ⟨hR0, he⟩
        right
        rw [hs.2 i hi']
        exact Finset.mem_image.2 ⟨_, hi', rfl⟩
    · rintro (hy | hy)
      · obtain ⟨hyR, -⟩ := Finset.mem_filter.1 hy
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hyR
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, (hext i hy).1⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨hxR, -⟩ := Finset.mem_filter.1 hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hxR
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hs.2 i hx⟩
  rw [hc, ← hcs]
  have hr : 0 < radius (cfgAt r (Nat.find hex)) := ft_radius_pos hV
  -- external robots stay on `SEC`; internal robots stand at their own finish targets
  have hclass : ∀ i, OnSEC (cfgAt r (Nat.find hex)) (r.posAt (Nat.find hex) i) ∨
      (r.posAt (Nat.find hex) i ∈ intPts (cfgAt r (Nat.find hex)) ∧
        finishTarget Fs (cfgAt r (Nat.find hex)) (r.posAt (Nat.find hex) i) =
          r.posAt (Nat.find hex) i) := by
    intro i
    have hR0 : r.posAt t i ∈ cfgAt r t := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    by_cases he : OnSEC (cfgAt r t) (r.posAt t i)
    · left
      have he' : r.posAt t i ∈ extPts (cfgAt r t) := Finset.mem_filter.2 ⟨hR0, he⟩
      unfold OnSEC at he ⊢
      rw [(hext i he').1, hcen, hrad]
      exact he
    · right
      have hi' : r.posAt t i ∈ intPts (cfgAt r t) := Finset.mem_filter.2 ⟨hR0, he⟩
      obtain ⟨-, -, hmem, hft, -⟩ := hint i hi'
      exact ⟨hmem, hft.trans (hs.2 i hi').symm⟩
  have hint' : ∀ x ∈ intPts (cfgAt r (Nat.find hex)),
      finishTarget Fs (cfgAt r (Nat.find hex)) x = x := by
    intro x hx
    obtain ⟨hxS, hxn⟩ := Finset.mem_filter.1 hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hxS
    rcases hclass i with h | ⟨-, h⟩
    · exact absurd h hxn
    · exact h
  have hFL : ∀ x ∈ intPts (cfgAt r (Nat.find hex)),
      OnFinishLine Fs (cfgAt r (Nat.find hex)) x := by
    intro x hx
    have h := hint' x hx
    unfold finishTarget antiFoot at h
    have hk : (0 : ℝ) ≤ radius (cfgAt r (Nat.find hex)) / 3 /
        dist (Fs (cfgAt r (Nat.find hex)) x) (center (cfgAt r (Nat.find hex))) :=
      div_nonneg (div_nonneg hr.le (by norm_num)) dist_nonneg
    have e : x - center (cfgAt r (Nat.find hex)) = (radius (cfgAt r (Nat.find hex)) / 3 /
        dist (Fs (cfgAt r (Nat.find hex)) x) (center (cfgAt r (Nat.find hex)))) •
          (Fs (cfgAt r (Nat.find hex)) x - center (cfgAt r (Nat.find hex))) :=
      sub_eq_iff_eq_add'.2 h.symm
    unfold OnFinishLine
    rw [e]
    exact SameRay.sameRay_nonneg_smul_left _ hk
  have hno : ∀ x ∈ cfgAt r (Nat.find hex), ¬ InInt3 (cfgAt r (Nat.find hex)) x := by
    intro x hx hlt
    unfold InInt3 at hlt
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    rcases hclass i with h | ⟨hmem, h⟩
    · unfold OnSEC at h
      rw [h] at hlt
      linarith
    · have hon := (hR.finish_corr _ hcard hV hRd).2 _ hmem
      unfold OnSEC at hon
      unfold finishTarget at h
      have hd := dist_antiFoot (S := cfgAt r (Nat.find hex))
        (x := Fs (cfgAt r (Nat.find hex)) (r.posAt (Nat.find hex) i)) hr.le (by rw [hon]; exact hr)
      rw [h] at hd
      rw [hd] at hlt
      exact lt_irrefl _ hlt
  refine ⟨hV, hRd, ready_finished_waiting hR hcard hV hRd hno hFL, fun h => ?_, hFL⟩
  exact hno _ h (by unfold InInt3; rw [dist_self]; exact div_pos hr (by norm_num))

/-- A time `t_i` whose internal robots (the walkers, on `SEC/3`) already stand on their finish
lines does not move: Algorithm UCF runs Move Walkers to SEC/3 with every walker at its endpoint, so
every destination is the robot's own position, the next event changes nothing and the swarm stays
frozen. -/
theorem link_home_stay {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hL : LinkAt W r t)
    (hFL : ∀ x ∈ intPts (cfgAt r t), OnFinishLine Fs (cfgAt r t) x) :
    LinkAt W r (t + 1) ∧ cfgAt r (t + 1) = cfgAt r t := by
  classical
  obtain ⟨hz, hcard, hV, hW, hRd, hpos⟩ := hL
  have hr : 0 < radius (cfgAt r t) := ft_radius_pos hV
  have hNR : ¬ IsRegular (cfgAt r t) := fun h =>
    hG (goal_of_frozen_preRegular hn hR hC hT r h0 hI hF hz (Or.inl h))
  have hNP : ¬ IsPreRegular (cfgAt r t) := fun h =>
    hG (goal_of_frozen_preRegular hn hR hC hT r h0 hI hF hz (Or.inr h))
  have hNC : ¬ IsCentral (cfgAt r t) := fun h =>
    hW.1 _ h (by unfold InInt3; rw [dist_self]; exact div_pos hr (by norm_num))
  have hnoInt : ¬ ∃ y ∈ cfgAt r t, InInt3 (cfgAt r t) y := fun ⟨y, hy, h⟩ => hW.1 y hy h
  have hnoFL : ¬ ∃ y ∈ intPts (cfgAt r t), ¬ OnFinishLine Fs (cfgAt r t) y :=
    fun ⟨y, hy, h⟩ => h (hFL y hy)
  have hsubW : intPts (cfgAt r t) ⊆ W (cfgAt r t) := by
    intro x hx
    obtain ⟨hxS, hxn⟩ := Finset.mem_filter.1 hx
    by_contra hxW
    exact hxn ((hpos x hxS).2 hxW)
  have hjob : cautiousJob W Fs (cfgAt r t) = some (false, W (cfgAt r t)) := by
    simp only [cautiousJob, ite_eq_right hNR, ite_eq_right hNP, ite_eq_right hNC,
      ite_eq_right hV.2.2.1, ite_eq_right hV.2.1,
      ite_eq_left (And.intro hV hRd), ite_eq_right hnoInt, ite_eq_right hnoFL, ite_eq_left hsubW]
  -- every destination allowed by Algorithm UCF is the robot's own position
  have hdest : ∀ x ∈ cfgAt r t, ∀ D ∈ genDest W Fs Cr (cfgAt r t) x, D = x := by
    intro x hx D hD
    rw [genDest_eq_cautiousDest hjob] at hD
    obtain ⟨hseg, hsel⟩ := pc_segment_spec hD
    by_contra hne
    obtain ⟨hxW, -⟩ := hsel hne
    have hend : pcEnd (cfgAt r t) false x = x :=
      pc_end_self (by rw [ite_eq_right (by decide)]; exact (hpos x hx).1 hxW)
    rw [hend, segment_same, Set.mem_singleton_iff] at hseg
    exact hne hseg
  have hk : ∀ k, r.posAt (t + 1) k = r.posAt t k ∧ pcPend r (t + 1) k = r.posAt t k := by
    intro k
    have hfz := (pc_frozen_iff r t).1 hz k
    by_cases hlk : r.ev t = .look k ∧ (r.state t).phase k = .idle
    · obtain ⟨hx, -, D, hD, τ, hpend⟩ := pc_look hT r t k hlk.2 hlk.1
      have hDx := hdest _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) D hD
      refine ⟨hx, ?_⟩
      rw [hpend, hDx]
      have hsp := stopPoint_mem_segment (r.posAt t k) (r.posAt t k) τ 1
      rwa [segment_same, Set.mem_singleton_iff] at hsp
    · obtain ⟨hpe, hpos'⟩ := pc_other r t k hlk
      rw [hfz, segment_same, Set.mem_singleton_iff] at hpos'
      exact ⟨hpos', hpe.trans hfz⟩
  have hfun : r.posAt (t + 1) = r.posAt t := funext fun k => (hk k).1
  have hcfg : cfgAt r (t + 1) = cfgAt r t := by
    unfold cfgAt
    rw [hfun]
  have hz' : FrozenAt r (t + 1) := (pc_frozen_iff r (t + 1)).2 fun k => by
    rw [(hk k).2, (hk k).1]
  refine ⟨⟨hz', ?_⟩, hcfg⟩
  rw [hcfg]
  exact ⟨hcard, hV, hW, hRd, hpos⟩

/-- Lemmas 5.3.8-5.3.9: once the internal robots of `R(t_i)` stand frozen on their finish lines,
the run reaches a later time `t_(i+1)` (`LinkAt`) by radial moves only (footprint set unchanged).
Same statement as `walk_phase` (#974). -/
theorem walk_phase_two {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hL : LinkAt W r t) {t1 : ℕ}
    (ht1 : t ≤ t1) (hz : FrozenAt r t1) (hc : cfgAt r t1 = finishCfg Fs (cfgAt r t)) :
    ∃ t' > t1, LinkAt W r t' ∧ footSet (cfgAt r t') = footSet (cfgAt r t1) := by
  classical
  -- `ht1` belongs to the statement of `walk_phase`; the proof does not use it
  have _ := ht1
  -- `ht1` belongs to the statement of `walk_phase`; the proof does not use it
  have _ := ht1
  obtain ⟨hV1, hRd1, hW1, hNC1, hFL1⟩ := finishCfg_facts hn hR hC hT r h0 hI hF hG hL hc
  have hRP : ∀ u, FrozenAt r u → ¬ (IsRegular (cfgAt r u) ∨ IsPreRegular (cfgAt r u)) :=
    fun u hzu hP => hG (goal_of_frozen_preRegular hn hR hC hT r h0 hI hF hzu hP)
  have hNR1 : ¬ IsRegular (cfgAt r t1) := fun h => hRP t1 hz (Or.inl h)
  have hNP1 : ¬ IsPreRegular (cfgAt r t1) := fun h => hRP t1 hz (Or.inr h)
  have hcard : ∀ u, (cfgAt r u).card = n := fun u => by
    rw [cfgAt, Finset.card_image_of_injective _ (hI u), Finset.card_univ, Fintype.card_fin]
  -- Lemma 5.3.8 (with footprints) from a suitable frozen configuration
  have walk : ∀ u, t1 ≤ u → FrozenAt r u → IsValid (cfgAt r u) → IsWaiting (cfgAt r u) →
      (IsReady (cfgAt r u) → ∀ x ∈ intPts (cfgAt r u), OnFinishLine Fs (cfgAt r u) x) →
      intPts (cfgAt r u) ⊆ W (cfgAt r u) → ¬ IsCentral (cfgAt r u) →
      footSet (cfgAt r u) = footSet (cfgAt r t1) →
      ∃ t', t1 ≤ t' ∧ LinkAt W r t' ∧ footSet (cfgAt r t') = footSet (cfgAt r t1) := by
    intro u hu hzu hVu hWu hLu hsub hcu hfu
    have hru : ¬ IsRegular (cfgAt r u) := fun h => hRP u hzu (Or.inl h)
    have hpu : ¬ IsPreRegular (cfgAt r u) := fun h => hRP u hzu (Or.inr h)
    have hne : (W (cfgAt r u)).Nonempty := by
      by_cases hi : (intPts (cfgAt r u)).Nonempty
      · obtain ⟨x, hx⟩ := hi
        exact ⟨x, hsub hx⟩
      have hall : ∀ x ∈ cfgAt r u, OnSEC (cfgAt r u) x := by
        intro x hx
        by_contra h
        exact hi ⟨x, Finset.mem_filter.2 ⟨hx, h⟩⟩
      by_cases hk : numClasses (cfgAt r u) = 1
      · rcases single_class_regular_or_preRegular (by rw [hcard u]; exact hn) hall hk with h | h
        · exact absurd h hru
        · exact absurd h hpu
      have hpos : 0 < numClasses (cfgAt r u) := by
        unfold numClasses
        exact Finset.card_pos.2
          ((Finset.card_pos.1 (by rw [hcard u]; omega : 0 < (cfgAt r u).card)).image _)
      obtain ⟨⟨x, hx, hxC⟩, -⟩ := hR.walker_movable _ (hcard u) hVu hWu hall (by omega)
      refine ⟨x, ?_⟩
      rw [hxC]
      exact Finset.mem_filter.2 ⟨hx, rfl⟩
    rcases waiting_moves_walkers_foot hn hR hC hT r h0 hI hF hG hzu hVu hWu hLu hsub hne hru hpu
        hcu with ⟨t', -, hz', hP'⟩ | ⟨t', ht', hz', hc', hV', hW', hRd', hpos', hf'⟩
    · exact (hRP t' hz' hP').elim
    · exact ⟨t', hu.trans ht', ⟨hz', hc', hV', hW', hRd', hpos'⟩, hf'.trans hfu⟩
  -- Lemma 5.3.9 (with footprints) first, if some internal robot is not a walker
  have main : ∃ t', t1 ≤ t' ∧ LinkAt W r t' ∧ footSet (cfgAt r t') = footSet (cfgAt r t1) := by
    by_cases hsub : intPts (cfgAt r t1) ⊆ W (cfgAt r t1)
    · exact walk t1 le_rfl hz hV1 hW1 (fun _ => hFL1) hsub hNC1 rfl
    obtain ⟨t2, ht2, hz2, h⟩ := waiting_moves_all_ready hn hR hC hT r hI hF hz hV1 hW1 hRd1
      hFL1 hsub hNR1 hNP1 hNC1
    rcases h with h | h | ⟨hV2, hW2, hc2, hS2, hf2⟩
    · exact (hRP t2 hz2 (Or.inl h)).elim
    · exact (hRP t2 hz2 (Or.inr h)).elim
    have hempty : intPts (cfgAt r t2) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun x hx h => h (hS2 x hx)
    exact walk t2 ht2 hz2 hV2 hW2 (fun _ x hx => by simp [hempty] at hx)
      (by rw [hempty]; exact Finset.empty_subset _) hc2 hf2
  obtain ⟨t', ht', hL', hf'⟩ := main
  rcases ht'.lt_or_eq with hlt | heq
  · exact ⟨t', hlt, hL', hf'⟩
  · rw [← heq] at hL'
    obtain ⟨hL2, hc2⟩ := link_home_stay hn hR hC hT r h0 hI hF hG hL' hFL1
    exact ⟨t1 + 1, by omega, hL2, by rw [hc2]⟩

/-- One link of the proof of Lemma 5.3.13: from a time `t_i` a fair collision-free run that never
reaches the goal reaches a later time `t_(i+1)`, and the footprint sets form a `ValidChainLink`.
Same statement as `phases_link` (#964). -/
theorem phases_link_two {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hL : LinkAt W r t) :
    ∃ t' > t, LinkAt W r t' ∧
      ValidChainLink W Fs n (footSet (cfgAt r t)) (footSet (cfgAt r t')) := by
  obtain ⟨hcard, hV, hS, hW, hnext⟩ := link_footSet hn hR hC hT r h0 hI hF hG hL
  obtain ⟨t1, ht1, hz, hc⟩ := finish_phase hn hR hC hT r h0 hI hF hG hL
  obtain ⟨t', ht', hL', hfoot⟩ := walk_phase_two hn hR hC hT r h0 hI hF hG hL ht1 hz hc
  refine ⟨t', by omega, hL', hcard, hV, hS, hW, ?_⟩
  rw [hfoot, hc, hnext]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
