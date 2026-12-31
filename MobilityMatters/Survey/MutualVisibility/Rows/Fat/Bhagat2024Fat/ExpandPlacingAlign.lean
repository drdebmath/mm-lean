module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Arranged
public import MobilityMatters.Survey.MutualVisibility.Shared.EpEpSplit
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.ExpandQuietGrow
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.ExpandRunEmove
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PlaceMv
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.ExpandPlacingAlignSym
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.ExpandPlacingAlignSees
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Final
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Safety
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS1B4Seen
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificate
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArranged

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): an aligning robot without free space (S4)

Piece of hub task #3506 (`ExpandPlacing.expand_placing`, [Bhagat2024Fat] §3.4, Lemmas 3.7-3.9).
**Proved here** `placing_align`: no expansion colour, no dodging colour (`mv1`-`mv4`) and no `free`
pivot at `t`, some robot shows `align1`, `align1 other` or `align2`, FreeSpaceChecking fails on the whole
configuration (`¬ FreeAt`); within 20 epochs one more robot is placed or `FreeAt` holds.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.4 (an aligning robot was selected while a pivot was free) | `placing_align` | PROVED |

Status (hub task #3636): `placing_align` is PROVED by splitting the 20 epochs into `1+1+1+1+16`.
If any robot enters `cMv1..cMv4` or a pivot enters `expFam` in the first 4 epochs, `PlaceMv.mv_finish`
(#3499) or `ExpandQuietGrow.grow_step` (#3630) finishes; `ExpandRunEmove.emove_exp` (#3634)
excludes `cEmove`. Otherwise, local pivot visibility (`epa_pivot_sees_all`, via `Final.inner_chord_clear`,
`LowerSeen.lower_seen`, `Safety.safety`) and `ExpandPlacingAlignSees.align1_sees_pivs` (#3774, using
`ExpandPlacingAlignSym.piv_sym`, #3773) show: epoch 1 clears `cFree` and `cPrefree`, epoch 2 clears `cAlign1`, `cAlign1o` and
pre-`u₁` snapshots, epoch 3 clears `cAlign2` (`NoMoving`), and epoch 4 fires `pivotRule` branch 4
(`cExpansion`), contradiction.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ExpandPlacingAlign

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Arranged

private theorem epa_arrInv
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : PhaseCertificate.ReadyW r a b t₀) :
    ∀ u, t₀ ≤ u → ArrangedInv.ArrInv r a b t₀ u := by
  exact PhaseCertArranged.arrInv_of_ready k inst hk hinj hfat r d hadm a b t₀ hR

private theorem epa_ep_split {k : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (C : Set (Fin k)) :
    ∀ (m n s t : ℕ), r.EpochsOn C (m + n) s t → ∃ u, r.EpochsOn C m s u ∧ r.EpochsOn C n u t :=
    MobilityMatters.Survey.MutualVisibility.Shared.EpEpSplit.ep_ep_split r C

private theorem epa_ep_le {k : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (C : Set (Fin k)) :
    ∀ (m s t : ℕ), r.EpochsOn C m s t → s ≤ t
  | 0, _, _, h => h
  | m + 1, _, t, ⟨u, hu, hr⟩ => hu.1.trans (epa_ep_le r C m u t hr)

private theorem epa_ep_one {k : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (C : Set (Fin k)) {s t : ℕ}
    (h : r.EpochsOn C 1 s t) : r.EpochOn C s t := by
  obtain ⟨u, hu, hut⟩ := h
  exact ⟨hu.1.trans hut, fun i hi => by
    rcases hu.2 i hi with ⟨t', ht', hH⟩ | ⟨a, c, hsa, hac, hcu, hL, hC⟩
    · exact Or.inl ⟨t', lt_of_lt_of_le ht' hut, hH⟩
    · exact Or.inr ⟨a, c, hsa, hac, lt_of_lt_of_le hcu hut, hL, hC⟩⟩

private theorem epa_looked_succ {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) {t : ℕ} {i : Fin n} {a : sys.Adv}
    {cf : Fin n → sys.Pos × sys.Light}
    (hi : (r.state t).phase i = .looked a cf) (hev : r.ev t ≠ .compute i) :
    (r.state (t + 1)).phase i = .looked a cf := by
  show ((r.state t).run alg paths (r.adv t) (r.ev t)).phase i = .looked a cf
  generalize r.state t = s at hi
  generalize r.ev t = e at hev
  cases e with
  | idle => exact hi
  | look j =>
    simp only [Assemble.PlaneEvents.EState.run]
    split
    · by_cases hji : j = i
      · subst hji; simp_all
      · simp [Function.update_of_ne (Ne.symm hji), hi]
    · exact hi
  | compute j =>
    have hji : j ≠ i := fun h => hev (h ▸ rfl)
    simp only [Assemble.PlaneEvents.EState.run]
    split
    · simp [Function.update_of_ne (Ne.symm hji), hi]
    · exact hi
  | progress j q =>
    simp only [Assemble.PlaneEvents.EState.run]
    split
    · split <;> exact hi
    · exact hi
  | arrive j =>
    simp only [Assemble.PlaneEvents.EState.run]
    split
    · by_cases hji : j = i
      · subst hji; simp_all
      · simp [Function.update_of_ne (Ne.symm hji), hi]
    · exact hi

private theorem epa_to_moving {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) {t : ℕ} {i : Fin n}
    (hn : ∀ y, (r.state t).phase i ≠ .moving y) {y : sys.Pos}
    (h : (r.state (t + 1)).phase i = .moving y) :
    r.ev t = .compute i ∧ ∃ a cf, (r.state t).phase i = .looked a cf := by
  rcases hph : (r.state t).phase i with _ | ⟨a, cf⟩ | z
  · exfalso
    by_cases hev : r.ev t = .look i
    · have h' : ((r.state t).run alg paths (r.adv t) (r.ev t)).phase i = .moving y := h
      rw [hev] at h'; simp only [Assemble.PlaneEvents.EState.run, hph, Function.update_self] at h'
      cases h'
    · rw [Stmts.ep_phase_idle_succ r hph hev] at h; cases h
  · by_cases hev : r.ev t = .compute i
    · exact ⟨hev, a, cf, rfl⟩
    · rw [epa_looked_succ r hph hev] at h; cases h
  · exact absurd hph (hn z)

private theorem epa_compute_between {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) {a : ℕ} {i : Fin n}
    (ha : (r.state a).phase i = .idle) :
    ∀ b, a ≤ b → ∀ y, (r.state b).phase i = .moving y →
      ∃ c, a ≤ c ∧ c < b ∧ r.ev c = .compute i ∧ ∃ a' cf, (r.state c).phase i = .looked a' cf := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro y hy; rw [ha] at hy; cases hy
  | succ b hab ih =>
    intro y hy
    by_cases hm : ∃ z, (r.state b).phase i = .moving z
    · obtain ⟨z, hz⟩ := hm; obtain ⟨c, h1, h2, h3⟩ := ih z hz; exact ⟨c, h1, by omega, h3⟩
    · simp only [not_exists] at hm; exact ⟨b, hab, by omega, epa_to_moving r hm hy⟩

private theorem epa_fresh_cycle {k : ℕ} {inst : PlaneInstance k}
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) {x y : ℕ}
    (hep : r.EpochOn d.crashedᶜ x y) (i : Fin k) :
    ∃ m c, x ≤ m ∧ m < c ∧ c < y ∧ r.ev m = .look i ∧ (r.state m).phase i = .idle ∧
      r.ev c = .compute i ∧ (∀ v, m < v → v < c → r.ev v ≠ .compute i) ∧
      ∃ a', (r.state c).phase i = .looked a' (r.state m).seen := by
  have hcr : d.crashed = ∅ := by
    obtain ⟨-, -, ⟨hfin, hcard⟩, -, -⟩ := hadm
    exact (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hcard)
  have hall : i ∈ d.crashedᶜ := by simp [hcr]
  rcases hep.2 i hall with ⟨t', -, hH⟩ | ⟨m, a, hxm, hma, hay, hLk, hC⟩
  · exact absurd hH.1 (by rw [show axes_fat.terminate = false from rfl]; decide)
  obtain ⟨y', hy'⟩ := hC.2
  obtain ⟨c, hmc, hca, hcomp, a', cf, hph⟩ := epa_compute_between r hLk.2 a hma y' hy'
  have hm_lt : m < c := by
    rcases Nat.eq_or_lt_of_le hmc with rfl | hlt
    · rw [hLk.2] at hph; cases hph
    · exact hlt
  have hex : ∃ c', m < c' ∧ c' < y ∧ r.ev c' = .compute i := ⟨c, hm_lt, by omega, hcomp⟩
  classical
  let c₀ := Nat.find hex
  have hc₀ : m < c₀ ∧ c₀ < y ∧ r.ev c₀ = .compute i := Nat.find_spec hex
  have hmin : ∀ v, m < v → v < c₀ → r.ev v ≠ .compute i := fun v h1 h2 hv =>
    Nat.find_min hex h2 ⟨h1, by omega, hv⟩
  have hph1 : ∃ a'', (r.state (m + 1)).phase i = .looked a'' (r.state m).seen := by
    refine ⟨r.adv m, ?_⟩
    show ((r.state m).run _ _ (r.adv m) (r.ev m)).phase i = _
    rw [hLk.1]; simp [Assemble.PlaneEvents.EState.run, hLk.2]
  obtain ⟨a'', ha''⟩ := hph1
  have hphc : ∀ u, m + 1 ≤ u → u ≤ c₀ → (r.state u).phase i = .looked a'' (r.state m).seen := by
    intro u h1 h2
    induction u, h1 using Nat.le_induction with
    | base => exact ha''
    | succ u hu ih => exact epa_looked_succ r (ih (by omega)) (hmin u (by omega) (by omega))
  exact ⟨m, c₀, hxm, hc₀.1, hc₀.2.1, hLk.1, hLk.2, hc₀.2.2, hmin, a'', hphc c₀ (by omega) le_rfl⟩

private theorem epa_snap_after_compute {k : ℕ} {inst : PlaneInstance k}
    (r : Stmts.Run bhagatProg k inst) {c u : ℕ} {i : Fin k}
    (hcu : c < u) (hcomp : r.ev c = .compute i)
    (hlook : ∃ a cf, (r.state c).phase i = .looked a cf)
    {a' : PlaneAdv k} {cf' : Fin k → P × Col} (hph : (r.state u).phase i = .looked a' cf') :
    ∃ m, c < m ∧ m < u ∧ r.ev m = .look i ∧ (r.state m).phase i = .idle ∧
      cf' = (r.state m).seen := by
  have hnotl : ∀ a'' cf'', (r.state (c + 1)).phase i ≠ .looked a'' cf'' := by
    obtain ⟨a0, cf0, h0⟩ := hlook
    intro a'' cf'' h
    change ((r.state c).run _ _ (r.adv c) (r.ev c)).phase i = .looked a'' cf'' at h
    rw [hcomp] at h; simp [Assemble.PlaneEvents.EState.run, h0] at h
  rcases PhaseCertificate.snap_since r (c + 1) u (by omega) i a' cf' hph with
    ⟨m, h1, h2, h3, h4, h5, -⟩ | ⟨h0, -⟩
  · exact ⟨m, by omega, h2, h3, h4, h5⟩
  · exact absurd h0 (hnotl a' cf')

/-! ### flipX and view helpers -/

private theorem epa_pivs_flip {σ : ℝ} (O : Finset (P × Col)) :
    pivs (O.image (fun x => (flipX σ x.1, x.2))) =
      (pivs O).image (fun x => (flipX σ x.1, x.2)) := by
  ext z; simp only [pivs, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hz⟩; exact ⟨x, ⟨hx, hz⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hz⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hz⟩

private theorem epa_pY_flip {σ : ℝ} (O : Finset (P × Col)) :
    pY (O.image (fun x => (flipX σ x.1, x.2))) = pY O := by
  unfold pY; rw [epa_pivs_flip]
  by_cases h : (pivs O).Nonempty
  · have h' : ((pivs O).image (fun x => (flipX σ x.1, x.2))).Nonempty := h.image _
    simp only [h', h, ↓reduceDIte, Finset.sup'_image]; rfl
  · have h' : ¬ ((pivs O).image (fun x => (flipX σ x.1, x.2))).Nonempty := by
      simpa [Finset.image_nonempty] using h
    simp only [h', h, ↓reduceDIte]

private theorem epa_pyMin_flip {σ : ℝ} (O : Finset (P × Col)) :
    pyMin (O.image (fun x => (flipX σ x.1, x.2))) = pyMin O := by
  unfold pyMin; rw [epa_pivs_flip]
  by_cases h : (pivs O).Nonempty
  · have h' : ((pivs O).image (fun x => (flipX σ x.1, x.2))).Nonempty := h.image _
    simp only [h', h, ↓reduceDIte, Finset.inf'_image]; rfl
  · have h' : ¬ ((pivs O).image (fun x => (flipX σ x.1, x.2))).Nonempty := by
      simpa [Finset.image_nonempty] using h
    simp only [h', h, ↓reduceDIte]

private theorem epa_tp_flip {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {O : Finset (P × Col)} (h : TwoPiv O) :
    TwoPiv (O.image (fun x => (flipX σ x.1, x.2))) := by
  have hinj : Function.Injective (fun x : P × Col => (flipX σ x.1, x.2)) := by
    intro x y e
    have h1 := congrArg (fun z => flipX σ z.1) e
    have h2 := congrArg Prod.snd e
    simp only [Bridge.fb_flip_flip hσ] at h1
    exact Prod.ext h1 h2
  have hcard : (pivs (O.image (fun x => (flipX σ x.1, x.2)))).card = 2 := by
    rw [epa_pivs_flip, Finset.card_image_of_injective _ hinj]; exact h.1
  exact ⟨hcard, by rw [epa_pyMin_flip, epa_pY_flip]; exact h.2⟩

private theorem epa_pxMin_pxMax_flip {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (O : Finset (P × Col)) :
    cx (O.image (fun x => (flipX σ x.1, x.2))) = σ * cx O ∧
    rad (O.image (fun x => (flipX σ x.1, x.2))) = rad O := by
  rcases hσ with rfl | rfl
  · have hid : (fun x : P × Col => (flipX 1 x.1, x.2)) = id := by
      funext x; apply Prod.ext
      · ext i; fin_cases i <;> simp [flipX]
      · rfl
    simp [hid]
  · unfold cx rad pxMin pxMax; rw [epa_pivs_flip]
    by_cases h : (pivs O).Nonempty
    · have h' : ((pivs O).image (fun x => (flipX (-1) x.1, x.2))).Nonempty := h.image _
      simp only [h', h, ↓reduceDIte, Finset.inf'_image, Finset.sup'_image]
      have hmin : (pivs O).inf' h ((fun x : P × Col => x.1 0) ∘ fun x => (flipX (-1) x.1, x.2)) =
          - (pivs O).sup' h (fun x => x.1 0) := by
        apply le_antisymm
        · obtain ⟨x, hx, hxeq⟩ := Finset.exists_mem_eq_sup' h (fun x : P × Col => x.1 0)
          rw [hxeq]
          have hle := Finset.inf'_le (f := (fun x : P × Col => x.1 0) ∘ fun x => (flipX (-1) x.1, x.2)) hx
          have hval : ((fun x : P × Col => x.1 0) ∘ fun x => (flipX (-1) x.1, x.2)) x = - x.1 0 := by
            simp [flipX]
          exact hle.trans_eq hval
        · rw [Finset.le_inf'_iff]; intro x hx
          have := Finset.le_sup' (f := fun x : P × Col => x.1 0) hx
          simp only [Function.comp_apply, flipX, neg_one_mul, Matrix.cons_val_zero]; linarith
      have hmax : (pivs O).sup' h ((fun x : P × Col => x.1 0) ∘ fun x => (flipX (-1) x.1, x.2)) =
          - (pivs O).inf' h (fun x => x.1 0) := by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]; intro x hx
          have := Finset.inf'_le (f := fun x : P × Col => x.1 0) hx
          simp only [Function.comp_apply, flipX, neg_one_mul, Matrix.cons_val_zero]; linarith
        · obtain ⟨x, hx, hxeq⟩ := Finset.exists_mem_eq_inf' h (fun x : P × Col => x.1 0)
          rw [hxeq]
          have hle := Finset.le_sup' (f := (fun x : P × Col => x.1 0) ∘ fun x => (flipX (-1) x.1, x.2)) hx
          have hval : - x.1 0 = ((fun x : P × Col => x.1 0) ∘ fun x => (flipX (-1) x.1, x.2)) x := by
            simp [flipX]
          exact hval.trans_le hle
      rw [hmin, hmax]; constructor <;> ring
    · have h' : ¬ ((pivs O).image (fun x => (flipX (-1) x.1, x.2))).Nonempty := by
        simpa [Finset.image_nonempty] using h
      simp only [h', h, ↓reduceDIte]
      constructor <;> norm_num

private theorem epa_arcS_flip {σ s : ℝ} (hσ : σ = 1 ∨ σ = -1) (O : Finset (P × Col)) :
    arcS (O.image (fun x => (flipX σ x.1, x.2))) s =
      (arcS O (σ * s)).image (fun x => (flipX σ x.1, x.2)) := by
  have hcx := (epa_pxMin_pxMax_flip hσ O).1
  have hpY := epa_pY_flip (σ := σ) O
  ext z; simp only [arcS, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hv, hs, hy⟩
    refine ⟨x, ⟨hx, hv, ?_, ?_⟩, rfl⟩
    · rw [hcx] at hs
      have h1 : s * (flipX σ x.1 0 - σ * cx O) = (σ * s) * (x.1 0 - cx O) := by
        simp only [flipX, Matrix.cons_val_zero]; ring
      linarith
    · rw [hpY] at hy; exact hy
  · rintro ⟨x, ⟨hx, hv, hs, hy⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, hv, ?_, ?_⟩
    · rw [hcx]
      have h1 : s * (flipX σ x.1 0 - σ * cx O) = (σ * s) * (x.1 0 - cx O) := by
        simp only [flipX, Matrix.cons_val_zero]; ring
      linarith
    · rw [hpY]; exact hy

private theorem epa_topY_flip {σ s : ℝ} (hσ : σ = 1 ∨ σ = -1) (O : Finset (P × Col)) :
    topY (O.image (fun x => (flipX σ x.1, x.2))) s = topY O (σ * s) := by
  unfold topY; rw [epa_arcS_flip hσ, epa_pY_flip]
  by_cases h : (arcS O (σ * s)).Nonempty
  · have h' : ((arcS O (σ * s)).image (fun x => (flipX σ x.1, x.2))).Nonempty := h.image _
    rw [dif_pos h', dif_pos h, Finset.sup'_image]; rfl
  · have h' : ¬ ((arcS O (σ * s)).image (fun x => (flipX σ x.1, x.2))).Nonempty := by
      simpa [Finset.image_nonempty] using h
    rw [dif_neg h', dif_neg h]

private theorem epa_freeS_flip {σ s : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : s = 1 ∨ s = -1)
    (O : Finset (P × Col)) :
    FreeS (O.image (fun x => (flipX σ x.1, x.2))) s ↔ FreeS O (σ * s) := by
  unfold FreeS arcX
  rw [epa_topY_flip hσ, epa_pY_flip, (epa_pxMin_pxMax_flip hσ O).1, (epa_pxMin_pxMax_flip hσ O).2]
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> ring
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> ring
  have h1 : s * (σ * cx O + s * Real.sqrt (rad O ^ 2 - (topY O (σ * s) - pY O) ^ 2) - σ * cx O) =
      Real.sqrt (rad O ^ 2 - (topY O (σ * s) - pY O) ^ 2) := by
    calc s * (σ * cx O + s * Real.sqrt (rad O ^ 2 - (topY O (σ * s) - pY O) ^ 2) - σ * cx O)
        = (s * s) * Real.sqrt (rad O ^ 2 - (topY O (σ * s) - pY O) ^ 2) := by ring
      _ = _ := by rw [hs2, one_mul]
  have h2 : (σ * s) * (cx O + (σ * s) * Real.sqrt (rad O ^ 2 - (topY O (σ * s) - pY O) ^ 2) - cx O) =
      Real.sqrt (rad O ^ 2 - (topY O (σ * s) - pY O) ^ 2) := by
    calc (σ * s) * (cx O + (σ * s) * Real.sqrt (rad O ^ 2 - (topY O (σ * s) - pY O) ^ 2) - cx O)
        = (σ * σ) * (s * s) * Real.sqrt (rad O ^ 2 - (topY O (σ * s) - pY O) ^ 2) := by ring
      _ = _ := by rw [hσ2, hs2]; ring
  rw [h1, h2]

private theorem epa_lowS_flip {σ : ℝ} (O : Finset (P × Col)) :
    lowS (O.image (fun x => (flipX σ x.1, x.2))) =
      (lowS O).image (fun x => (flipX σ x.1, x.2)) := by
  ext z; simp only [lowS, Finset.mem_filter, Finset.mem_image, epa_pY_flip]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hy⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hy⟩

private theorem epa_freeS_of_eq {O₁ O₂ : Finset (P × Col)} {s : ℝ}
    (hp : pivs O₁ = pivs O₂) (ha : arcS O₁ s = arcS O₂ s) :
    FreeS O₁ s ↔ FreeS O₂ s := by
  have h1 : pxMin O₁ = pxMin O₂ := by unfold pxMin; rw [hp]
  have h2 : pxMax O₁ = pxMax O₂ := by unfold pxMax; rw [hp]
  have h3 : pY O₁ = pY O₂ := by unfold pY; rw [hp]
  have h4 : cx O₁ = cx O₂ := by unfold cx; rw [h1, h2]
  have h5 : rad O₁ = rad O₂ := by unfold rad; rw [h1, h2]
  have h6 : topY O₁ s = topY O₂ s := by unfold topY; rw [ha, h3]
  unfold FreeS arcX; rw [h3, h4, h5, h6]

private theorem epa_twoPiv_of_ab {k : ℕ} {inst : PlaneInstance k}
    (r : Stmts.Run bhagatProg k inst) {a b : Fin k} {t₀ u : ℕ}
    (arr : ArrangedInv.ArrInv r a b t₀ u) (hab : a ≠ b)
    (O : Finset (P × Col)) (hsub : ∀ x ∈ O, ∃ j, (r.posAt u j, colAt r u j) = x)
    (haO : (r.posAt u a, colAt r u a) ∈ O) (hbO : (r.posAt u b, colAt r u b) ∈ O) :
    pivs O = {(r.posAt u a, colAt r u a), (r.posAt u b, colAt r u b)} ∧
    TwoPiv O ∧ pY O = ArrangedInv.lpY r a t₀ ∧
    cx O = ArrangedInv.cxAt r a b u ∧ rad O = ArrangedInv.radAt r a b u := by
  have hpiv := arr.2.1
  have hrest := arr.2.2.1
  have hpab : pivs O = {(r.posAt u a, colAt r u a), (r.posAt u b, colAt r u b)} := by
    ext x; simp only [pivs, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxO, hxp⟩; obtain ⟨j, rfl⟩ := hsub x hxO
      by_cases hja : j = a; · left; subst hja; rfl
      by_cases hjb : j = b; · right; subst hjb; rfl
      exact absurd hxp (ar_rest_np _ (hrest.1 j hja hjb))
    · rintro (rfl | rfl)
      · exact ⟨haO, hpiv.1⟩
      · exact ⟨hbO, hpiv.2.1⟩
  have hne_pt : (r.posAt u a, colAt r u a) ≠ (r.posAt u b, colAt r u b) := by
    intro h; have hx := congrArg (fun z : P × Col => z.1 0) h
    have hgap := hpiv.2.2.2.2.2.1; rw [hx, sub_self, abs_zero] at hgap; linarith
  have hcard : (pivs O).card = 2 := by rw [hpab, Finset.card_pair hne_pt]
  have hne : (pivs O).Nonempty := Finset.card_pos.mp (by omega)
  have hpy : pY O = ArrangedInv.lpY r a t₀ := by
    unfold pY; rw [dif_pos hne]; simp [hpab, hpiv.2.2.1, hpiv.2.2.2.1]
  have hpymin : pyMin O = ArrangedInv.lpY r a t₀ := by
    unfold pyMin; rw [dif_pos hne]; simp [hpab, hpiv.2.2.1, hpiv.2.2.2.1]
  have hpxmin : pxMin O = min (r.posAt u a 0) (r.posAt u b 0) := by
    unfold pxMin; rw [dif_pos hne]; simp [hpab]
  have hpxmax : pxMax O = max (r.posAt u a 0) (r.posAt u b 0) := by
    unfold pxMax; rw [dif_pos hne]; simp [hpab]
  have hcx : cx O = ArrangedInv.cxAt r a b u := by
    unfold cx ArrangedInv.cxAt; rw [hpxmin, hpxmax]
    rcases le_total (r.posAt u a 0) (r.posAt u b 0) with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; ring
  have hrad : rad O = ArrangedInv.radAt r a b u := by
    unfold rad ArrangedInv.radAt; rw [hpxmin, hpxmax]
    rcases le_total (r.posAt u a 0) (r.posAt u b 0) with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
  exact ⟨hpab, ⟨hcard, hpymin.trans hpy.symm⟩, hpy, hcx, hrad⟩

/-! ### Visibility lemmas -/

private theorem epa_circle_sees {k : ℕ} (c : Fin k → P) (Oc : P) (R : ℝ)
    (hR : 1 < R) (hsep : ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j))
    {i j : Fin k} (hij : i ≠ j)
    (hi : dist (c i) Oc = R ∧ Oc 1 ≤ c i 1)
    (hj : dist (c j) Oc = R ∧ Oc 1 ≤ c j 1)
    (hother : ∀ l, l ≠ i → l ≠ j → R ≤ dist (c l) Oc ∨ c l 1 + 1 < Oc 1) :
    SeesFatBoundary c i j := by
  have hR0 : 0 < R := by linarith
  have hk0 : 0 ≤ 1 - R⁻¹ := by have : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR; linarith
  have hsph : ∀ m, dist (c m) Oc = R → c m + R⁻¹ • (Oc - c m) ∈ Metric.sphere (c m) 1 := by
    intro m hm
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hR0.le), ← dist_eq_norm, dist_comm Oc (c m), hm,
      inv_mul_cancel₀ hR0.ne']
  refine ⟨_, hsph i hi.1, _, hsph j hj.1, ?_⟩
  intro l hli hlj
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, hxl⟩
  rw [segment_eq_image] at hx
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hxl
  rcases hother l hli hlj with hgeR | hlo
  · rcases eq_or_lt_of_le hgeR with hEq | hGt
    · have h1 := Final.inner_chord_clear (c i - Oc) (c j - Oc) (c l - Oc) R θ hR
        (by rw [← dist_eq_norm]; exact hi.1)
        (by rw [← dist_eq_norm]; exact hj.1)
        (by rw [← dist_eq_norm]; exact hEq.symm)
        hθ0 hθ1
        (by rw [sub_sub_sub_cancel_right, ← dist_eq_norm]; exact hsep i l (Ne.symm hli))
        (by rw [sub_sub_sub_cancel_right, ← dist_eq_norm]; exact hsep j l (Ne.symm hlj))
      have heq : (1 - θ) • (c i + R⁻¹ • (Oc - c i)) + θ • (c j + R⁻¹ • (Oc - c j)) - c l =
          (1 - R⁻¹) • ((1 - θ) • (c i - Oc) + θ • (c j - Oc)) - (c l - Oc) := by module
      rw [heq] at hxl; linarith
    · set pt : P := (1 - θ) • (c i + R⁻¹ • (Oc - c i)) + θ • (c j + R⁻¹ • (Oc - c j))
      have hkx : dist pt Oc ≤ R - 1 := by
        rw [dist_eq_norm]
        have heq : pt - Oc = (1 - R⁻¹) • ((1 - θ) • (c i - Oc) + θ • (c j - Oc)) := by
          simp only [pt]; module
        rw [heq, norm_smul, Real.norm_of_nonneg hk0]
        have htri : ‖(1 - θ) • (c i - Oc) + θ • (c j - Oc)‖ ≤ R := by
          calc ‖(1 - θ) • (c i - Oc) + θ • (c j - Oc)‖
              ≤ ‖(1 - θ) • (c i - Oc)‖ + ‖θ • (c j - Oc)‖ := norm_add_le _ _
            _ = (1 - θ) * R + θ * R := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ0,
                ← dist_eq_norm, ← dist_eq_norm, hi.1, hj.1]
            _ = R := by ring
        have hkR : (1 - R⁻¹) * R = R - 1 := by field_simp [hR0.ne']
        nlinarith
      have htri2 := dist_triangle (c l) pt Oc
      have hxl' : dist (c l) pt ≤ 1 := by rw [dist_comm, dist_eq_norm]; exact hxl
      linarith
  · have hpy : ∀ m, Oc 1 ≤ c m 1 → Oc 1 ≤ (c m + R⁻¹ • (Oc - c m)) 1 := fun m hm => by
      have : (c m + R⁻¹ • (Oc - c m)) 1 = (1 - R⁻¹) * c m 1 + R⁻¹ * Oc 1 := by simp; ring
      rw [this]; nlinarith [inv_nonneg.2 hR0.le]
    set pt : P := (1 - θ) • (c i + R⁻¹ • (Oc - c i)) + θ • (c j + R⁻¹ • (Oc - c j))
    have hxy : Oc 1 ≤ pt 1 := by
      have hpt1 : pt 1 = (1 - θ) * (c i + R⁻¹ • (Oc - c i)) 1 + θ * (c j + R⁻¹ • (Oc - c j)) 1 := by
        simp only [pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hpt1]
      have h1 := hpy i hi.2
      have h2 := hpy j hj.2
      nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - θ),
        mul_le_mul_of_nonneg_left h2 hθ0]
    have hdist : |pt 1 - c l 1| ≤ ‖pt - c l‖ := by
      simpa using PiLp.norm_apply_le (pt - c l) 1
    have hpos : 1 < pt 1 - c l 1 := by linarith
    rw [abs_of_pos (by linarith)] at hdist
    linarith

private theorem epa_sees_neg {k : ℕ} (c : Fin k → P) {i j : Fin k}
    (h : SeesFatBoundary (fun l => - c l) i j) : SeesFatBoundary c i j := by
  obtain ⟨x, hx, y, hy, hcl⟩ := h
  refine ⟨-x, ?_, -y, ?_, ?_⟩
  · rw [Metric.mem_sphere, ← dist_neg_neg (-x) (c i), neg_neg]; exact Metric.mem_sphere.1 hx
  · rw [Metric.mem_sphere, ← dist_neg_neg (-y) (c j), neg_neg]; exact Metric.mem_sphere.1 hy
  · intro l hli hlj
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz, hzl⟩
    have h1 : -z ∈ segment ℝ x y := by
      rw [segment_eq_image] at hz ⊢; obtain ⟨θ, hθ, rfl⟩ := hz; exact ⟨θ, hθ, by module⟩
    have h2 : -z ∈ Metric.closedBall (-c l) 1 := by
      rw [Metric.mem_closedBall, dist_neg_neg]; exact Metric.mem_closedBall.1 hzl
    exact Set.eq_empty_iff_forall_notMem.mp (hcl l hli hlj) (-z) ⟨h1, h2⟩

private theorem epa_sees_below {k : ℕ} (c : Fin k → P)
    (hsep : ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) (p j : Fin k) (hj : c j 1 < c p 1) :
    ∃ f, f ≠ p ∧ c f 1 < c p 1 ∧ SeesFatBoundary c p f := by
  have hsep' : ∀ i l, i ≠ l → 2 ≤ dist (- c i) (- c l) := fun i l h => by
    rw [dist_neg_neg]; exact hsep i l h
  have hj' : (- c p) 1 < (- c j) 1 := by simp; linarith
  obtain ⟨f, hfp, hf1, _, hsees⟩ := LowerSeen.lower_seen (fun l => - c l) hsep' p j hj'
  exact ⟨f, hfp, by simp at hf1; linarith, epa_sees_neg c hsees⟩

private theorem epa_pivot_sees_all {k : ℕ} {inst : PlaneInstance k}
    (r : Stmts.Run bhagatProg k inst) {a b : Fin k} {t₀ u : ℕ}
    (hab : a ≠ b) (arr : ArrangedInv.ArrInv r a b t₀ u)
    (hsep : ∀ i j, i ≠ j → 2 ≤ dist (r.posAt u i) (r.posAt u j))
    (ha : colAt r u a = cPivot ∨ colAt r u a = cPrefree ∨ colAt r u a = cFree)
    (hb : colAt r u b = cPivot ∨ colAt r u b = cPrefree ∨ colAt r u b = cFree)
    (hnomv : ∀ l, colAt r u l ∉ ({cMv1, cMv2, cMv3, cMv4, cEmove} : Finset Col))
    (hlt : placed r u < k - 2)
    {p : Fin k} (hp : p = a ∨ p = b) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    let O := gviewF (fun j => (r.posAt u j, colAt r u j)) p
    let Oσ := O.image (fun x => (flipX σ x.1, x.2))
    TwoPiv Oσ ∧ pY Oσ = ArrangedInv.lpY r a t₀ ∧
    cx Oσ = σ * ArrangedInv.cxAt r a b u ∧ rad Oσ = ArrangedInv.radAt r a b u ∧
    (lowS Oσ).Nonempty ∧
    (∀ s, (s = 1 ∨ s = -1) → (FreeS Oσ s ↔ FreeS (fullView r u) (σ * s))) := by
  intro O Oσ
  have hpiv := arr.2.1; have hrest := arr.2.2.1; have hdodge := arr.2.2.2.1
  let Oc : P := !₂[ArrangedInv.cxAt r a b u, ArrangedInv.lpY r a t₀]
  let R : ℝ := ArrangedInv.radAt r a b u
  have hR1 : 1 < R := by have := hpiv.2.2.2.2.2.1; unfold R ArrangedInv.radAt; linarith
  let S : Fin k → Prop := fun j => j = a ∨ j = b ∨ colAt r u j = cVertex
  have hdist_piv : ∀ j, j = a ∨ j = b → dist (r.posAt u j) Oc = R ∧ Oc 1 ≤ r.posAt u j 1 := by
    intro j hj
    have hy : r.posAt u j 1 = ArrangedInv.lpY r a t₀ := by
      rcases hj with rfl | rfl
      · exact hpiv.2.2.1
      · exact hpiv.2.2.2.1
    have hOy : Oc 1 = ArrangedInv.lpY r a t₀ := by simp [Oc]
    refine ⟨?_, by rw [hy, hOy]⟩
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hdiff : |r.posAt u j 0 - Oc 0| = R := by
      simp only [Oc, Matrix.cons_val_zero, ArrangedInv.cxAt, R, ArrangedInv.radAt]
      rcases hj with hj | hj <;> subst hj
      · rw [show r.posAt u j 0 - (r.posAt u j 0 + r.posAt u b 0) / 2 =
            (r.posAt u j 0 - r.posAt u b 0) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      · rw [show r.posAt u j 0 - (r.posAt u a 0 + r.posAt u j 0) / 2 =
            -((r.posAt u a 0 - r.posAt u j 0) / 2) by ring, abs_neg, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp only [PiLp.sub_apply, hy, hOy, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
      Real.norm_eq_abs, hdiff]
    exact Real.sqrt_sq (by linarith)
  have hS : ∀ j, S j → dist (r.posAt u j) Oc = R ∧ Oc 1 ≤ r.posAt u j 1 := by
    intro j hj
    rcases hj with hj | hj | hv
    · exact hdist_piv j (Or.inl hj)
    · exact hdist_piv j (Or.inr hj)
    · exact ⟨hrest.2.2.2 ha hb j hv, by simpa [Oc] using hrest.2.2.1 j (by simp [hv])⟩
  have hlow : ∀ j, ¬ S j → r.posAt u j 1 + 1 < Oc 1 := by
    intro j hj
    have hja : j ≠ a := fun h => hj (Or.inl h)
    have hjb : j ≠ b := fun h => hj (Or.inr (Or.inl h))
    have hjv : colAt r u j ≠ cVertex := fun h => hj (Or.inr (Or.inr h))
    have hrf := hrest.1 j hja hjb; have hnm := hnomv j
    have hcl : colAt r u j = cOff ∨ colAt r u j = cMid ∨ colAt r u j = cAlign1 ∨
        colAt r u j = cAlign2 ∨ colAt r u j = cAlign1o := by
      unfold ArrangedInv.restFam at hrf
      revert hrf hnm hjv; generalize colAt r u j = c; revert c; decide
    have h5 : r.posAt u j 1 + 5 < ArrangedInv.lpY r a t₀ := by
      rcases hcl with h | h | h
      · rcases hdodge.1 j (Or.inl h) with h8 | h5'
        · linarith
        · exact h5'.1
      · rcases hdodge.1 j (Or.inr h) with h8 | h5'
        · linarith
        · exact h5'.1
      · exact (hdodge.2.1 j h).1
    have hOy : Oc 1 = ArrangedInv.lpY r a t₀ := by simp [Oc]
    linarith
  have hSp : S p := by rcases hp with rfl | rfl <;> simp [S]
  have hseesS : ∀ j, S j → (r.posAt u j, colAt r u j) ∈ O := by
    intro j hj; rw [Bridge.fb_mem_gviewF]
    by_cases hjp : j = p
    · exact ⟨j, Or.inl hjp, rfl⟩
    · refine ⟨j, Or.inr ⟨hjp, epa_circle_sees (r.posAt u) Oc R hR1 hsep (Ne.symm hjp)
        (hS p hSp) (hS j hj) (fun l _ _ => ?_)⟩, rfl⟩
      by_cases hl : S l
      · exact Or.inl (hS l hl).1.ge
      · exact Or.inr (hlow l hl)
  have hsubO : ∀ x ∈ O, ∃ j, (r.posAt u j, colAt r u j) = x := by
    intro x hx; obtain ⟨j, -, rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).1 hx; exact ⟨j, rfl⟩
  have hsubF : ∀ x ∈ fullView r u, ∃ j, (r.posAt u j, colAt r u j) = x := by
    intro x hx; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx; exact ⟨j, rfl⟩
  have hO := epa_twoPiv_of_ab r arr hab O hsubO (hseesS a (Or.inl rfl)) (hseesS b (Or.inr (Or.inl rfl)))
  have hF := epa_twoPiv_of_ab r arr hab (fullView r u) hsubF
    (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    (Finset.mem_image_of_mem _ (Finset.mem_univ b))
  have hp_eq : pivs O = pivs (fullView r u) := hO.1.trans hF.1.symm
  have harc_eq : ∀ s', arcS O s' = arcS (fullView r u) s' := by
    intro s'; ext x; simp only [arcS, Finset.mem_filter, hO.2.2.1, hO.2.2.2.1, hF.2.2.1, hF.2.2.2.1]
    constructor
    · rintro ⟨hxO, hv, hs', hy⟩; obtain ⟨j, rfl⟩ := hsubO x hxO
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hv, hs', hy⟩
    · rintro ⟨hxF, hv, hs', hy⟩; obtain ⟨j, rfl⟩ := hsubF x hxF
      exact ⟨hseesS j (Or.inr (Or.inr hv)), hv, hs', hy⟩
  have htpσ : TwoPiv Oσ := epa_tp_flip hσ hO.2.1
  have hlowO : (lowS O).Nonempty := by
    have hex : ∃ j : Fin k, j ≠ a ∧ j ≠ b ∧ colAt r u j ∉ vertFam := by
      by_contra h; push_neg at h
      have hsub : (Finset.univ.filter (fun j : Fin k => j ≠ a ∧ j ≠ b)) ⊆
          Finset.univ.filter (fun j : Fin k => colAt r u j ∈ vertFam) := by
        intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact h j hj.1 hj.2
      have hcard1 : (Finset.univ.filter (fun j : Fin k => j ≠ a ∧ j ≠ b)).card = k - 2 := by
        have hEq : Finset.univ.filter (fun j : Fin k => j ≠ a ∧ j ≠ b) =
            (Finset.univ : Finset (Fin k)) \ {a, b} := by ext j; simp [and_comm]
        rw [hEq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_pair hab]
      have hle := Finset.card_le_card hsub; rw [hcard1] at hle
      exact absurd hle (not_le.mpr hlt)
    obtain ⟨j, hja, hjb, hjnv⟩ := hex
    have hjnS : ¬ S j := by
      rintro (rfl | rfl | hv)
      · exact hja rfl
      · exact hjb rfl
      · exact hjnv (by simp [vertFam, hv])
    have hpyp : r.posAt u p 1 = ArrangedInv.lpY r a t₀ := by
      rcases hp with rfl | rfl
      · exact hpiv.2.2.1
      · exact hpiv.2.2.2.1
    have hjy : r.posAt u j 1 < r.posAt u p 1 := by
      have h1 := hlow j hjnS
      have hOy : Oc 1 = ArrangedInv.lpY r a t₀ := by simp [Oc]
      linarith
    obtain ⟨f, hfp, hfy, hsees⟩ := epa_sees_below (r.posAt u) hsep p j hjy
    refine ⟨(r.posAt u f, colAt r u f), ?_⟩
    rw [lowS, Finset.mem_filter]
    exact ⟨(Bridge.fb_mem_gviewF _ _ _).2 ⟨f, Or.inr ⟨hfp, hsees⟩, rfl⟩, by rw [hO.2.2.1]; linarith⟩
  refine ⟨htpσ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [epa_pY_flip, hO.2.2.1]
  · rw [(epa_pxMin_pxMax_flip hσ O).1, hO.2.2.2.1]
  · rw [(epa_pxMin_pxMax_flip hσ O).2, hO.2.2.2.2]
  · rw [epa_lowS_flip]; exact hlowO.image _
  · intro s hs; rw [epa_freeS_flip hσ hs]; exact epa_freeS_of_eq hp_eq (harc_eq (σ * s))

/-! ### Rule helpers for the 4-epoch argument -/

private theorem epa_pivot_no_free (p : P) (col : Col) (O : Finset (P × Col))
    (hc : col = cPivot ∨ col = cPrefree ∨ col = cFree)
    (hp1 : ¬ (p 1 < pY O))
    (hF1 : ¬ FreeS O 1) (hFm1 : ¬ FreeS O (-1))
    (hsgn : sgn (p 0 - cx O) = 1 ∨ sgn (p 0 - cx O) = -1) :
    (bRule p col O).1 ≠ cFree ∧ (bRule p col O).1 ≠ cPrefree := by
  have hFs : ¬ FreeS O (sgn (p 0 - cx O)) := by
    rcases hsgn with h | h <;> rw [h] <;> assumption
  rcases hc with rfl | rfl | rfl
  · simp (config := {decide := true}) only [bRule, ↓reduceIte, pivotRule]
    split_ifs with h1 h2 h3 h4
    · exact absurd h1.2 hp1
    · dsimp only; decide
    · exact absurd h3.2.1 hFs
    · dsimp only; decide
    · dsimp only; decide
  · simp (config := {decide := true}) only [bRule, ↓reduceIte, prefreeRule]
    split_ifs with h1
    · exact absurd h1.2.2.2.1 hFs
    · dsimp only; decide
  · simp (config := {decide := true}) only [bRule, ↓reduceIte, freeRule]
    split_ifs with h1
    · dsimp only; decide
    · exfalso; exact h1 (Or.inr (Or.inr (Or.inl hFs)))

private theorem epa_pivot_expansion (p : P) (O : Finset (P × Col))
    (htp : TwoPiv O) (hlow : (lowS O).Nonempty) (hp1 : ¬ (p 1 < pY O))
    (hnm : NoMoving O) (hF1 : ¬ FreeS O 1) (hFm1 : ¬ FreeS O (-1))
    (hsgn : sgn (p 0 - cx O) = 1 ∨ sgn (p 0 - cx O) = -1) :
    (bRule p cPivot O).1 = cExpansion := by
  have hFs : ¬ FreeS O (sgn (p 0 - cx O)) := by
    rcases hsgn with h | h <;> rw [h] <;> assumption
  simp (config := {decide := true}) only [bRule, ↓reduceIte, pivotRule]
  split_ifs with h1 h2 h3 h4
  · exact absurd h1.2 hp1
  · rcases h2 with h2 | h2
    · exact absurd htp h2
    · exact absurd h2 (Finset.nonempty_iff_ne_empty.1 hlow)
  · exact absurd h3.2.1 hFs
  · rfl
  · exact absurd ⟨hnm, hF1, hFm1⟩ h4

private theorem epa_align1_needs_free (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 = cAlign1 ∨ (bRule p col O).1 = cAlign1o)
    (hne : ¬ (col = cAlign1 ∨ col = cAlign1o)) :
    ∃ x ∈ O, x.2 = cFree := by
  by_cases h2 : col = cOff ∨ col = cMid
  · simp only [bRule, h2, ↓reduceIte, offRule] at h
    split_ifs at h with htp
    · unfold interRule at h
      split_ifs at h <;> first
        | exact absurd h hne
        | (dsimp only at h; exact absurd h (by decide))
        | (rcases (by assumption : AlignSel p O ∧ FreeS O (alignSide p O)).1.2.1 with
              ⟨x, hx, -, hxf⟩ | ⟨x, hx, -, hxf⟩ <;>
            exact ⟨x, (Finset.mem_filter.1 hx).1, hxf⟩)
    · unfold selectRule markCol at h
      split_ifs at h <;> first | (dsimp only at h; exact absurd h (by decide)) | (rcases h2 with rfl | rfl <;> (dsimp only at h; exact absurd h (by decide)))
  · exfalso
    have hother : col = cCand ∨ col = cVmove ∨ col = cHmove ∨ col = cAmove ∨ col = cPivot ∨
        col = cPrefree ∨ col = cFree ∨ col = cExpansion ∨ col = cPemove ∨ col = cExpanded ∨
        col = cVertex ∨ col = cEmove ∨ col = cAlign2 ∨ col = cMv1 ∨ col = cMv2 ∨ col = cMv3 ∨ col = cMv4 := by
      clear h; revert hne h2 col; decide
    rcases hother with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    all_goals simp (config := {decide := true}) only [bRule, ↓reduceIte] at h
    all_goals try unfold candRule at h
    all_goals try unfold hmoveRule at h
    all_goals try unfold pivotRule at h
    all_goals try unfold prefreeRule at h
    all_goals try unfold freeRule at h
    all_goals try unfold expRule at h
    all_goals try unfold expandedRule at h
    all_goals try unfold vertexRule at h
    all_goals try unfold mvRule at h
    all_goals repeat split_ifs at h
    all_goals try dsimp only at h
    all_goals exact absurd h (by decide)

private theorem epa_align2_needs_align1 (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 = cAlign2) : col = cAlign1 ∨ col = cAlign1o := by
  by_contra hne
  have hother : col = cOff ∨ col = cMid ∨ col = cCand ∨ col = cVmove ∨ col = cHmove ∨
      col = cAmove ∨ col = cPivot ∨ col = cPrefree ∨ col = cFree ∨ col = cExpansion ∨ col = cPemove ∨
      col = cExpanded ∨ col = cVertex ∨ col = cEmove ∨ col = cAlign2 ∨
      col = cMv1 ∨ col = cMv2 ∨ col = cMv3 ∨ col = cMv4 := by
    clear h; revert hne col; decide
  rcases hother with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp (config := {decide := true}) only [bRule, ↓reduceIte] at h
  all_goals try unfold offRule at h
  all_goals try unfold interRule at h
  all_goals try unfold selectRule at h
  all_goals try unfold markCol at h
  all_goals try unfold candRule at h
  all_goals try unfold hmoveRule at h
  all_goals try unfold pivotRule at h
  all_goals try unfold prefreeRule at h
  all_goals try unfold freeRule at h
  all_goals try unfold expRule at h
  all_goals try unfold expandedRule at h
  all_goals try unfold vertexRule at h
  all_goals try unfold mvRule at h
  all_goals repeat split_ifs at h
  all_goals try dsimp only at h
  all_goals exact absurd h (by decide)

/-- **An aligning robot without free space: a robot is placed or space is free within 20 epochs**
([Bhagat2024Fat] §3.4, Lemmas 3.7-3.9). -/
theorem placing_align
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : Arranged.ArrangedReady r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (hlt : placed r t < k - 2) (hnf : ¬ FreeAt r t)
    (hNE : ¬ (colAt r t a ∈ ({cExpansion, cPemove, cExpanded} : Finset Col) ∨
      colAt r t b ∈ ({cExpansion, cPemove, cExpanded} : Finset Col) ∨ ∃ l, colAt r t l = cEmove))
    (hmv : ∀ l, colAt r t l ∉ ({cMv1, cMv2, cMv3, cMv4} : Finset Col))
    (hF : colAt r t a ≠ cFree ∧ colAt r t b ≠ cFree)
    (hA : ∃ l, colAt r t l = cAlign1 ∨ colAt r t l = cAlign1o ∨ colAt r t l = cAlign2) :
    ∀ T, r.EpochsOn d.crashedᶜ 20 t T →
      ∃ t', t ≤ t' ∧ t' ≤ T ∧ (placed r t < placed r t' ∨ FreeAt r t') := by
  intro T hT
  have hR' := ar_ready r a b t₀ hR
  have harr := epa_arrInv k inst hk hinj hfat r d hadm a b hU t₀ hR'
  have hsep : ∀ s i j, i ≠ j → 2 ≤ dist (r.posAt s i) (r.posAt s j) := fun s i j hij =>
    (Safety.safety k inst hk hinj hfat r d hadm s i j hij (r.posAt s i)
      (left_mem_segment ℝ _ _) (r.posAt s j) (left_mem_segment ℝ _ _)).1
  have hab : a ≠ b := hR'.1.1
  have hSym := ExpandPlacingAlignSym.piv_sym k inst hk hinj hfat r d hadm a b hU t₀ hR'
  -- Split 20 = 1 + (1 + (1 + (1 + 16)))
  obtain ⟨u₁, h1, h19⟩ := epa_ep_split r _ 1 19 t T (by simpa using hT)
  obtain ⟨u₂, h2, h18⟩ := epa_ep_split r _ 1 18 u₁ T (by simpa using h19)
  obtain ⟨u₃, h3, h17⟩ := epa_ep_split r _ 1 17 u₂ T (by simpa using h18)
  obtain ⟨u₄, h4, h16⟩ := epa_ep_split r _ 1 16 u₃ T (by simpa using h17)
  have he1 := epa_ep_one r _ h1
  have he2 := epa_ep_one r _ h2
  have he3 := epa_ep_one r _ h3
  have he4 := epa_ep_one r _ h4
  have le1 := he1.1; have le2 := he2.1; have le3 := he3.1; have le4 := he4.1
  have le16 := epa_ep_le r _ 16 u₄ T h16
  by_contra hno
  push Not at hno
  have hpl : ∀ u, t ≤ u → u ≤ T → placed r u = placed r t := fun u h1' h2' =>
    le_antisymm (hno u h1' h2').1 (placed_mono r d hadm t u h1')
  have hnf_all : ∀ u, t ≤ u → u ≤ T → ¬ FreeAt r u := fun u h1' h2' => (hno u h1' h2').2
  have hnoexp : ∀ u, t ≤ u → u ≤ u₄ →
      colAt r u a ∉ ({cExpansion, cPemove, cExpanded} : Finset Col) ∧
      colAt r u b ∉ ({cExpansion, cPemove, cExpanded} : Finset Col) := by
    intro u h1' h2'
    have hE : ¬ (colAt r u a ∈ ({cExpansion, cPemove, cExpanded} : Finset Col) ∨
        colAt r u b ∈ ({cExpansion, cPemove, cExpanded} : Finset Col)) := by
      intro hexp
      have hpu := hpl u h1' (by omega)
      obtain ⟨t', ht'1, ht'2, hres⟩ := ExpandQuietGrow.grow_step k inst hk hinj hfat r d hadm a b hU t₀ hR u (by omega)
        (hpu ▸ hlt) (hnf_all u h1' (by omega)) hexp u₄ T h2' h16
      have hcontr := hno t' (by omega) ht'2
      rcases hres with hres | hres
      · have : placed r t < placed r t' := hpu ▸ hres; omega
      · exact hcontr.2 hres
    exact not_or.1 hE
  have hnomv4 : ∀ u, t ≤ u → u ≤ u₄ → ∀ l, colAt r u l ∉ ({cMv1, cMv2, cMv3, cMv4} : Finset Col) := by
    intro u h1' h2' l hmem
    obtain ⟨v10, h10, h6⟩ := epa_ep_split r _ 10 6 u₄ T (by simpa using h16)
    have hle6 := epa_ep_le r _ 6 v10 T h6
    have hcases : colAt r u l = cMv1 ∨ colAt r u l = cMv2 ∨ colAt r u l = cMv3 ∨ colAt r u l = cMv4 := by
      simpa using hmem
    obtain ⟨t', ht'1, ht'2, hres⟩ := PlaceMv.mv_finish k inst hk hinj hfat r d hadm a b hU t₀ hR u (by omega) l hcases u₄ v10 h2' h10
    have hpu := hpl u h1' (by omega)
    have hcontr := (hno t' (by omega) (ht'2.trans hle6)).1
    omega
  have hnoem : ∀ u, t ≤ u → u ≤ u₄ → ∀ l, colAt r u l ≠ cEmove := fun u h1' h2' l h => by
    rcases ExpandRunEmove.emove_exp k inst hk hinj hfat r d hadm a b hU t₀ hR u (by omega) l h with ha | hb
    · exact (hnoexp u h1' h2').1 ha
    · exact (hnoexp u h1' h2').2 hb
  have hnomv5 : ∀ u, t ≤ u → u ≤ u₄ → ∀ l,
      colAt r u l ∉ ({cMv1, cMv2, cMv3, cMv4, cEmove} : Finset Col) := by
    intro u h1' h2' l h
    have h4' := hnomv4 u h1' h2' l
    have he' := hnoem u h1' h2' l
    revert h h4' he'; generalize colAt r u l = c; revert c; decide
  have hpiv_cf : ∀ u, t ≤ u → u ≤ u₄ →
      (colAt r u a = cPivot ∨ colAt r u a = cPrefree ∨ colAt r u a = cFree) ∧
      (colAt r u b = cPivot ∨ colAt r u b = cPrefree ∨ colAt r u b = cFree) := by
    intro u h1' h2'
    have hpa := (harr u (by omega)).2.1.1
    have hpb := (harr u (by omega)).2.1.2.1
    have hna := (hnoexp u h1' h2').1
    have hnb := (hnoexp u h1' h2').2
    constructor
    · revert hpa hna; generalize colAt r u a = c; revert c; decide
    · revert hpb hnb; generalize colAt r u b = c; revert c; decide
  -- Helper: a pivot's sgn (flipX σ p 0 - cx Oσ) is 1 or -1
  have hsgn_piv : ∀ u, t ≤ u → u ≤ u₄ → ∀ p, (p = a ∨ p = b) → ∀ σ, (σ = 1 ∨ σ = -1) →
      sgn (flipX σ (r.posAt u p) 0 - σ * ArrangedInv.cxAt r a b u) = 1 ∨
      sgn (flipX σ (r.posAt u p) 0 - σ * ArrangedInv.cxAt r a b u) = -1 := by
    intro u h1' h2' p hp σ hσ
    have hgap := (harr u (by omega)).2.1.2.2.2.2.2.1
    have hne : r.posAt u p 0 - ArrangedInv.cxAt r a b u ≠ 0 := by
      unfold ArrangedInv.cxAt
      intro h0
      have : r.posAt u a 0 = r.posAt u b 0 := by rcases hp with rfl | rfl <;> linarith
      rw [this, sub_self, abs_zero] at hgap; linarith
    have hne' : flipX σ (r.posAt u p) 0 - σ * ArrangedInv.cxAt r a b u ≠ 0 := by
      simp only [flipX, Matrix.cons_val_zero]
      have : σ * r.posAt u p 0 - σ * ArrangedInv.cxAt r a b u =
          σ * (r.posAt u p 0 - ArrangedInv.cxAt r a b u) := by ring
      rw [this]; exact mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) hne
    unfold sgn
    rcases lt_or_gt_of_ne hne' with hlt' | hgt'
    · right; rw [if_neg (not_lt.2 hlt'.le), if_pos hlt']
    · left; rw [if_pos hgt']
  -- Epoch 1: both pivots become cPivot and stay cPivot throughout [u₁, u₄]
  have hE1 : ∀ p, (p = a ∨ p = b) → ∀ u, u₁ ≤ u → u ≤ u₄ → colAt r u p = cPivot := by
    intro p hp
    have hcomp_nf : ∀ s m', t ≤ m' → m' < s → s < u₄ → r.ev s = .compute p →
        ∀ a', (r.state s).phase p = .looked a' (r.state m').seen →
        colAt r (s + 1) p = cPivot := by
      intro s m' hm1 hm2 hs hcomp a' hph
      obtain ⟨-, σ, hσ, hcol, -⟩ := Bridge.compute_gRule inst r d hadm s p a' _ hcomp hph
      have hcfp : colAt r m' p = cPivot ∨ colAt r m' p = cPrefree ∨ colAt r m' p = cFree := by
        rcases hp with rfl | rfl
        · exact (hpiv_cf m' hm1 (by omega)).1
        · exact (hpiv_cf m' hm1 (by omega)).2
      have hvis := epa_pivot_sees_all r hab (harr m' (by omega)) (hsep m')
        (hpiv_cf m' hm1 (by omega)).1 (hpiv_cf m' hm1 (by omega)).2
        (hnomv5 m' hm1 (by omega)) (hpl m' hm1 (by omega) ▸ hlt) hp hσ
      have hpyp : flipX σ (r.posAt m' p) 1 = ArrangedInv.lpY r a t₀ := by
        simp only [flipX, Matrix.cons_val_one, Matrix.head_cons]
        rcases hp with rfl | rfl
        · exact (harr m' (by omega)).2.1.2.2.1
        · exact (harr m' (by omega)).2.1.2.2.2.1
      have hnf' := hnf_all m' hm1 (by omega)
      have hF1 : ¬ FreeS ((gviewF (fun j => (r.posAt m' j, colAt r m' j)) p).image (fun x => (flipX σ x.1, x.2))) 1 := by
        rw [hvis.2.2.2.2.2 1 (Or.inl rfl)]
        rcases hσ with rfl | rfl
        · simpa using (not_or.1 hnf').1
        · simpa using (not_or.1 hnf').2
      have hFm1 : ¬ FreeS ((gviewF (fun j => (r.posAt m' j, colAt r m' j)) p).image (fun x => (flipX σ x.1, x.2))) (-1) := by
        rw [hvis.2.2.2.2.2 (-1) (Or.inr rfl)]
        rcases hσ with rfl | rfl
        · simpa using (not_or.1 hnf').2
        · simpa using (not_or.1 hnf').1
      have hne_free : colAt r (s + 1) p ≠ cFree ∧ colAt r (s + 1) p ≠ cPrefree := by
        show ((r.state (s + 1)).conf p).1.2 ≠ cFree ∧ ((r.state (s + 1)).conf p).1.2 ≠ cPrefree
        rw [hcol, gRule]
        have hseen : (r.state m').seen = fun j => (r.posAt m' j, colAt r m' j) := rfl
        rw [hseen]
        exact epa_pivot_no_free _ _ _ hcfp (by rw [hvis.2.1, hpyp]; exact lt_irrefl _) hF1 hFm1
          (by rw [hvis.2.2.1]; exact hsgn_piv m' hm1 (by omega) p hp σ hσ)
      have hcf_s1 : colAt r (s + 1) p = cPivot ∨ colAt r (s + 1) p = cPrefree ∨ colAt r (s + 1) p = cFree := by
        rcases hp with rfl | rfl
        · exact (hpiv_cf (s + 1) (by omega) (by omega)).1
        · exact (hpiv_cf (s + 1) (by omega) (by omega)).2
      rcases hcf_s1 with h | h | h
      · exact h
      · exact absurd h hne_free.2
      · exact absurd h hne_free.1
    obtain ⟨m, c, htm, hmc, hcu₁, -, -, hcomp, -, a', hph⟩ := epa_fresh_cycle r d hadm he1 p
    have hc1 : colAt r (c + 1) p = cPivot := hcomp_nf c m htm hmc (by omega) hcomp a' hph
    have hstay : ∀ u, c + 1 ≤ u → u ≤ u₄ → colAt r u p = cPivot := by
      intro u h1' h2'
      induction u, h1' using Nat.le_induction with
      | base => exact hc1
      | succ u h1' ih =>
        by_cases heq : colAt r (u + 1) p = colAt r u p
        · rw [heq]; exact ih (by omega)
        · obtain ⟨hcomp', a'', cf'', hph'⟩ := EntryLook.el_col (r.state u) (r.adv u) (r.ev u) p heq
          obtain ⟨m', hm'1, hm'2, -, -, rfl⟩ :=
            epa_snap_after_compute r (by omega) hcomp ⟨a', _, hph⟩ hph'
          exact hcomp_nf u m' (by omega) hm'2 (by omega) hcomp' a'' hph'
    intro u h1' h2'
    exact hstay u (by omega) h2'
  -- Epoch 2: no robot shows cAlign1 or cAlign1o throughout [u₂, u₄]
  have hE2 : ∀ l, ∀ u, u₂ ≤ u → u ≤ u₄ → ¬ (colAt r u l = cAlign1 ∨ colAt r u l = cAlign1o) := by
    intro l
    have hno_enter : ∀ s m', u₁ ≤ m' → m' < s → s < u₄ → r.ev s = .compute l →
        ∀ a', (r.state s).phase l = .looked a' (r.state m').seen →
        ¬ (colAt r m' l = cAlign1 ∨ colAt r m' l = cAlign1o) →
        ¬ (colAt r (s + 1) l = cAlign1 ∨ colAt r (s + 1) l = cAlign1o) := by
      intro s m' hm1 hm2 hs hcomp a' hph hne1 heq1
      obtain ⟨-, σ, hσ, hcol, -⟩ := Bridge.compute_gRule inst r d hadm s l a' _ hcomp hph
      have hout : (bRule (flipX σ (r.posAt m' l)) (colAt r m' l)
          ((gviewF (r.state m').seen l).image (fun x => (flipX σ x.1, x.2)))).1 = cAlign1 ∨
          (bRule (flipX σ (r.posAt m' l)) (colAt r m' l)
          ((gviewF (r.state m').seen l).image (fun x => (flipX σ x.1, x.2)))).1 = cAlign1o :=
        hcol ▸ heq1
      obtain ⟨x, hx, hxf⟩ := epa_align1_needs_free _ _ _ hout hne1
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, -, hj⟩ := (Bridge.fb_mem_gviewF _ _ _).1 hz
      have hjf : colAt r m' j = cFree := (congrArg Prod.snd hj).trans hxf
      have hjab : j = a ∨ j = b := hU m' j (by rw [hjf]; decide)
      have hjp : colAt r m' j = cPivot := hE1 j hjab m' hm1 (by omega)
      rw [hjf] at hjp; exact absurd hjp (by decide)
    obtain ⟨m, c, hm1, hmc, hcu₂, -, hidle, hcomp, -, a', hph⟩ := epa_fresh_cycle r d hadm he2 l
    have hc1 : ¬ (colAt r (c + 1) l = cAlign1 ∨ colAt r (c + 1) l = cAlign1o) := by
      by_cases hca : colAt r m l = cAlign1 ∨ colAt r m l = cAlign1o
      · obtain ⟨-, σ, hσ, hcol, -⟩ := Bridge.compute_gRule inst r d hadm c l a' _ hcomp hph
        have hsees := ExpandPlacingAlignSees.align1_sees_pivs k inst hk hinj hfat r d hadm a b hU
          t₀ hR' hSym m (by omega) (hpiv_cf m (by omega) (by omega)).1
          (hpiv_cf m (by omega) (by omega)).2 (hnomv5 m (by omega) (by omega)) l hca hidle
        have hseen : (r.state m).seen = fun j => (r.posAt m j, colAt r m j) := rfl
        have hsub : ∀ x ∈ gviewF (fun j => (r.posAt m j, colAt r m j)) l, ∃ j, (r.posAt m j, colAt r m j) = x := by
          intro x hx; obtain ⟨j, -, rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).1 hx; exact ⟨j, rfl⟩
        have haO : (r.posAt m a, colAt r m a) ∈ gviewF (fun j => (r.posAt m j, colAt r m j)) l := by
          rw [Bridge.fb_mem_gviewF]
          by_cases hla : a = l
          · exact ⟨a, Or.inl hla, rfl⟩
          · exact ⟨a, Or.inr ⟨hla, hsees.1⟩, rfl⟩
        have hbO : (r.posAt m b, colAt r m b) ∈ gviewF (fun j => (r.posAt m j, colAt r m j)) l := by
          rw [Bridge.fb_mem_gviewF]
          by_cases hlb : b = l
          · exact ⟨b, Or.inl hlb, rfl⟩
          · exact ⟨b, Or.inr ⟨hlb, hsees.2⟩, rfl⟩
        have htp := (epa_twoPiv_of_ab r (harr m (by omega)) hab _ hsub haO hbO).2.1
        have htpσ := epa_tp_flip hσ htp
        show ¬ (((r.state (c + 1)).conf l).1.2 = cAlign1 ∨ ((r.state (c + 1)).conf l).1.2 = cAlign1o)
        rw [hcol, gRule, hseen]
        dsimp only
        have hbrule : (bRule (flipX σ (r.posAt m l)) (colAt r m l)
            ((gviewF (fun j => (r.posAt m j, colAt r m j)) l).image (fun x => (flipX σ x.1, x.2)))).1 = cAlign2 := by
          rcases hca with hca | hca <;> rw [hca] <;>
            simp (config := {decide := true}) only [bRule, ↓reduceIte] <;> rw [ite_eq_left htpσ]
        rw [hbrule]
        exact (by decide : ¬ (cAlign2 = cAlign1 ∨ cAlign2 = cAlign1o))
      · exact hno_enter c m hm1 hmc (by omega) hcomp a' hph hca
    have hstay : ∀ u, c + 1 ≤ u → u ≤ u₄ → ¬ (colAt r u l = cAlign1 ∨ colAt r u l = cAlign1o) := by
      intro u h1' h2'
      induction u, h1' using Nat.le_induction with
      | base => exact hc1
      | succ u h1' ih =>
        by_cases heq : colAt r (u + 1) l = colAt r u l
        · rw [heq]; exact ih (by omega)
        · obtain ⟨hcomp', a'', cf'', hph'⟩ := EntryLook.el_col (r.state u) (r.adv u) (r.ev u) l heq
          obtain ⟨m', hm'1, hm'2, -, -, rfl⟩ :=
            epa_snap_after_compute r (by omega) hcomp ⟨a', _, hph⟩ hph'
          have hcm' : colAt r m' l = colAt r u l := ar_snap r u l a'' _ hph'
          exact hno_enter u m' (by omega) hm'2 (by omega) hcomp' a'' hph' (hcm' ▸ ih (by omega))
    intro u h1' h2'
    exact hstay u (by omega) h2'
  -- Epoch 3: no robot shows cAlign2 throughout [u₃, u₄]
  have hE3 : ∀ l, ∀ u, u₃ ≤ u → u ≤ u₄ → colAt r u l ≠ cAlign2 := by
    intro l
    obtain ⟨m, c, hm1, hmc, hcu₃, -, -, hcomp, -, a', hph⟩ := epa_fresh_cycle r d hadm he3 l
    have hc1 : colAt r (c + 1) l ≠ cAlign2 := by
      intro heq2
      obtain ⟨-, σ, -, hcol, -⟩ := Bridge.compute_gRule inst r d hadm c l a' _ hcomp hph
      have hout : (bRule (flipX σ (r.posAt m l)) (colAt r m l) _).1 = cAlign2 := hcol.symm.trans heq2
      exact hE2 l m hm1 (by omega) (epa_align2_needs_align1 _ _ _ hout)
    have hstay : ∀ u, c + 1 ≤ u → u ≤ u₄ → colAt r u l ≠ cAlign2 := by
      intro u h1' h2'
      induction u, h1' using Nat.le_induction with
      | base => exact hc1
      | succ u h1' ih =>
        by_cases heq : colAt r (u + 1) l = colAt r u l
        · rw [heq]; exact ih (by omega)
        · intro heq2
          obtain ⟨hcomp', a'', cf'', hph'⟩ := EntryLook.el_col (r.state u) (r.adv u) (r.ev u) l heq
          obtain ⟨-, σ, -, hcol, -⟩ := Bridge.compute_gRule inst r d hadm u l a'' cf'' hcomp' hph'
          have hout : (bRule (flipX σ (cf'' l).1) (cf'' l).2 _).1 = cAlign2 := hcol.symm.trans heq2
          have h1 := epa_align2_needs_align1 _ _ _ hout
          have h2 := ar_snap r u l a'' cf'' hph'
          rw [h2] at h1
          exact hE2 l u (by omega) (by omega) h1
    intro u h1' h2'
    exact hstay u (by omega) h2'
  -- Epoch 4: pivot a sees NoMoving, TwoPiv, lowS.Nonempty, ¬FreeS 1, ¬FreeS (-1) and turns cExpansion
  obtain ⟨m, c, hm1, hmc, hcu₄, -, -, hcomp, -, a', hph⟩ := epa_fresh_cycle r d hadm he4 a
  obtain ⟨-, σ, hσ, hcol, -⟩ := Bridge.compute_gRule inst r d hadm c a a' _ hcomp hph
  have hca : colAt r m a = cPivot := hE1 a (Or.inl rfl) m (by omega) (by omega)
  have hvis := epa_pivot_sees_all r hab (harr m (by omega)) (hsep m)
    (Or.inl hca) (hpiv_cf m (by omega) (by omega)).2
    (hnomv5 m (by omega) (by omega)) (hpl m (by omega) (by omega) ▸ hlt) (Or.inl rfl) hσ
  have hpya : flipX σ (r.posAt m a) 1 = ArrangedInv.lpY r a t₀ := by
    simp only [flipX, Matrix.cons_val_one, Matrix.head_cons]; exact (harr m (by omega)).2.1.2.2.1
  have hnf' := hnf_all m (by omega) (by omega)
  have hF1 : ¬ FreeS ((gviewF (fun j => (r.posAt m j, colAt r m j)) a).image (fun x => (flipX σ x.1, x.2))) 1 := by
    rw [hvis.2.2.2.2.2 1 (Or.inl rfl)]
    rcases hσ with rfl | rfl
    · simpa using (not_or.1 hnf').1
    · simpa using (not_or.1 hnf').2
  have hFm1 : ¬ FreeS ((gviewF (fun j => (r.posAt m j, colAt r m j)) a).image (fun x => (flipX σ x.1, x.2))) (-1) := by
    rw [hvis.2.2.2.2.2 (-1) (Or.inr rfl)]
    rcases hσ with rfl | rfl
    · simpa using (not_or.1 hnf').2
    · simpa using (not_or.1 hnf').1
  have hnm : NoMoving ((gviewF (fun j => (r.posAt m j, colAt r m j)) a).image (fun x => (flipX σ x.1, x.2))) := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).1 hz
    have h1 := hnomv5 m (by omega) (by omega) j
    have h2 := hE2 j m (by omega) (by omega)
    have h3 := hE3 j m hm1 (by omega)
    dsimp only
    revert h1 h2 h3; generalize colAt r m j = c; revert c; decide
  have hexp : colAt r (c + 1) a = cExpansion := by
    show ((r.state (c + 1)).conf a).1.2 = cExpansion
    rw [hcol, gRule]
    have hseen : (r.state m).seen = fun j => (r.posAt m j, colAt r m j) := rfl
    rw [hseen]
    dsimp only
    rw [hca]
    exact epa_pivot_expansion _ _ hvis.1 hvis.2.2.2.2.1
      (by rw [hvis.2.1, hpya]; exact lt_irrefl _) hnm hF1 hFm1
      (by rw [hvis.2.2.1]; exact hsgn_piv m (by omega) (by omega) a (Or.inl rfl) σ hσ)
  exact (hnoexp (c + 1) (by omega) (by omega)).1 (by simp [hexp])


end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ExpandPlacingAlign
