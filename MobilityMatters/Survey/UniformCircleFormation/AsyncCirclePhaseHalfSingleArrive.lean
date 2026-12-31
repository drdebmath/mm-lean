module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfSingleInv

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the case-B movers arrive (Lemma 5.3.6, p. 62)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.6 pp. 61-62, procedure Half-disk (p. 36).
Piece of hub #4854 (`hfs_run`, coordinator request of 18 Dec 2026). If the invariant `HfsInv` holds
at every time from `t2`, the run reaches a time `T` with `HfsGoal r T`: in a fair run every pending
leg of `t2` ends, the case-B mover of a ray stays the mover and gains `min(δ, rest)` with `δ = 1`
at each of its cycles (non-rigid moves, `stopPoint`), so it reaches the point of its ray on
`SEC/3`; afterwards that ray meets `SED/3` and has no mover again, so at most two movers arrive.

**Proof.** A ray that meets `SED/3` keeps meeting it (`hfa_met`: its robot in `SED/3` is on the
principal line, so it is neither `EarlyRadial` nor a mover, hence frozen). If from some time `k0`
no new ray meets `SED/3`, a ray `τ` stays in case B. Then some robot gets a case-B mover leg
(`hfa_some_leg`: otherwise every robot freezes by fairness and the fresh *Look* of the mover of `τ`
would be told to stay, which `hfa_nostay` excludes). The robot of that leg moves (fairness); after
its first move another robot lies strictly above it in angle, or the opposite ray meets `SED/3`
(`hfa_arrive_wit`), so it is the mover of its ray only and every *Look* sends it to the point of
its ray on `SEC/3` (`hfa_dest_eq`); `hfa_step` keeps this through every event (moved robots end
strictly above the mover, `hfa_above`), and the relay of `halfShort_relay_reaches` (`hfa_relay`)
brings it there: its ray meets `SED/3`, a contradiction. Two such steps make both principal rays
meet `SED/3`, and `hfs_goal` gives the conclusion.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6 p. 62, the case-B movers arrive | `hfs_inv_arrive` | PROVED |
| Lemma 5.3.6 p. 62, a ray meeting `SED/3` keeps meeting it | `hfa_met` | PROVED |
| Lemma 5.3.6 p. 62, case-B mover keeps its role and its target | `hfa_keep`, `hfa_step` | PROVED |
| Lemma 5.3.6 p. 62, a case-B mover leg ends on `SEC/3` (fairness) | `hfa_leg_arrives` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- Ray `σ` meets `SED/3` after `k` events. -/
abbrev HfaMet {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (k : ℕ) (u : P) (σ : ℝ) : Prop :=
  ∃ z ∈ rayPts (cfgAt r k) u σ, InSED3 (cfgAt r k) z

/-- A witness that robot `m` is not the case-B mover of the ray of sign `-τ`: another robot,
not at the end of that ray, lies at a strictly larger angle from the end of the ray of sign `τ`. -/
abbrev HfaWit {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (k : ℕ) (c u : P) (R : ℝ) (m : Fin n) (τ : ℝ) : Prop :=
  ∃ j, j ≠ m ∧ r.posAt k j ≠ c + (-τ * R) • u ∧
    theta (cfgAt r k) (c + (τ * R) • u) (r.posAt k m) <
      theta (cfgAt r k) (c + (τ * R) • u) (r.posAt k j)

theorem hfa_th {S S' : Finset P} {c : P} (h : center S = c) (h' : center S' = c) (a b : P) :
    theta S a b = theta S' a b := by
  unfold theta; rw [h, h']

/-- A robot with no pending move keeps its position through one event. -/
theorem hfa_stay {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (k : ℕ) (i : Fin n) (h : pcPend r k i = r.posAt k i) : r.posAt (k + 1) i = r.posAt k i := by
  by_cases hl : r.ev k = .look i ∧ (r.state k).phase i = .idle
  · exact (hfs_step_engine r k).2 i i hl.1
  · have hs := (pc_other r k i hl).2
    rw [h, segment_same, Set.mem_singleton_iff] at hs
    exact hs

/-- A robot that moves in an event does not land on an end of the principal line. -/
theorem hfa_end_moved {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} (hI : ∀ t, Function.Injective (r.posAt t))
    {t2 : ℕ} {c u : P} {R : ℝ} {k : ℕ} (hinv : HfsInv r t2 c u R k) {j : Fin n} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hmv : r.posAt (k + 1) j ≠ r.posAt k j) :
    r.posAt (k + 1) j ≠ c + (σ * R) • u := by
  intro he
  have hB := hfs_shape_base hinv.1
  obtain ⟨j', hj'⟩ := rif_cfg r k (hB.sec_mem σ hσ)
  have hst := hfa_stay r k j' (hfs_end_frozen hn hI hinv hσ hj')
  have hjj : j = j' := hI (k + 1) (by rw [he, hst, hj'])
  subst hjj
  exact hmv hst

/-- A principal ray that meets `SED/3` keeps meeting it (its robot in `SED/3` is frozen). -/
theorem hfa_met {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} (hI : ∀ t, Function.Injective (r.posAt t))
    {t2 : ℕ} {c u : P} {R : ℝ} {k : ℕ} (hinv : HfsInv r t2 c u R k)
    (hinv' : HfsInv r t2 c u R (k + 1)) {σ : ℝ} (h : HfaMet r k u σ) :
    HfaMet r (k + 1) u σ := by
  obtain ⟨z, hz, hz3⟩ := h
  have hB := hfs_shape_base hinv.1
  have hB' := hfs_shape_base hinv'.1
  have h5 : 5 ≤ (cfgAt r k).card := by rw [rif_card r (hI k)]; exact hn
  obtain ⟨i, rfl⟩ := rif_cfg r k (Finset.mem_filter.1 hz).1
  have hl : cross u (r.posAt k i - c) = 0 ∧ 0 < σ * dot u (r.posAt k i - c) := by
    have := (Finset.mem_filter.1 hz).2; rwa [hB.center_eq] at this
  have hd3 : dist (r.posAt k i) c ≤ R / 3 := by
    unfold InSED3 at hz3; rwa [hB.center_eq, hB.radius_eq] at hz3
  have hfz : pcPend r k i = r.posAt k i := by
    rcases hinv.2.1 i with h | ⟨-, -, hE⟩ | ⟨σ', -, hm', -⟩
    · exact h
    · exact absurd hE (hfs_line_notER hB (rif_mem r k i) hl.1)
    · exact absurd hd3 (not_le.2 (hfs_mover_line hinv.1 h5 hm' (rif_mem r k i) hl.1).1)
  have hst := hfa_stay r k i hfz
  refine ⟨r.posAt (k + 1) i, Finset.mem_filter.2 ⟨rif_mem r (k + 1) i, ?_⟩, ?_⟩
  · rw [hB'.center_eq, hst]; exact hl
  · unfold InSED3; rw [hB'.center_eq, hB'.radius_eq, hst]; exact hd3

/-- A ray in case B has a case-B mover (lexicographic minimum of angle and distance). -/
theorem hfa_exists {S : Finset P} {c u : P} {R : ℝ} (h5 : 5 ≤ S.card) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hno : ∀ z ∈ rayPts S u σ, ¬ InSED3 S z) :
    ∃ x ∈ S, HfsMover S c u R x σ := by
  classical
  have hT : (S.erase (c + (σ * R) • u)).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.pred_card_le_card_erase (s := S) (a := c + (σ * R) • u)
    omega
  obtain ⟨z0, hz0, hmin0⟩ := Finset.exists_min_image _ (theta S (c + (σ * R) • u)) hT
  have hT' : ((S.erase (c + (σ * R) • u)).filter
      (fun z => theta S (c + (σ * R) • u) z = theta S (c + (σ * R) • u) z0)).Nonempty :=
    ⟨z0, Finset.mem_filter.2 ⟨hz0, rfl⟩⟩
  obtain ⟨x, hx, hminx⟩ := Finset.exists_min_image _ (fun z => dist z c) hT'
  obtain ⟨hxT, hxth⟩ := Finset.mem_filter.1 hx
  obtain ⟨hxe, hxS⟩ := Finset.mem_erase.1 hxT
  refine ⟨x, hxS, hσ, hno, hxe, fun z hz hze => ?_, fun z hz hze hth => ?_⟩
  · rw [hxth]; exact hmin0 z (Finset.mem_erase.2 ⟨hze, hz⟩)
  · exact hminx z (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hze, hz⟩, hth.trans hxth⟩)

/-- Algorithm UCF never tells a case-B mover to stay. -/
theorem hfa_nostay {S : Finset P} {c u : P} {R : ℝ} (hsh : HfsShape S c u R) (h5 : 5 ≤ S.card)
    (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule) {x : P} (hxS : x ∈ S) {τ : ℝ}
    (hm : HfsMover S c u R x τ) : x ∉ genDest W Fs Cr S x := by
  intro hD
  have hB := hfs_shape_base hsh
  have hsh0 := hsh
  have hBc : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ rayPts S u σ, ¬ InSED3 S z := ⟨τ, hm.1, hm.2.1⟩
  have hnA : ∀ σ, HfsMover S c u R x σ → x ≠ c + (σ * (R / 3)) • u := by
    intro σ hm' hx
    have hAS : c + (σ * (R / 3)) • u ∈ S := by rw [← hx]; exact hxS
    exact hm'.2.1 _ (hfs_A_ray hB.unit hB.rpos hm'.1 hB.center_eq hAS)
      (hfs_A_sed3 hB.unit hB.rpos hm'.1 hB.center_eq hB.radius_eq)
  rcases hsh with hC | ⟨hu, hR, hcS, hrS, hend, hnc, hcol, σ0, hσ0, h2, hA⟩
  · rw [genDest, hC.genStep_eq h5 hBc W Fs Cr x, orStay] at hD
    split_ifs at hD with hne
    · obtain ⟨σ, hm', hx⟩ := hD
      exact hnA σ hm' hx
    · exact hne ⟨_, τ, hm, rfl⟩
  · have hτ : τ = -σ0 := by
      by_cases h : τ = σ0
      · subst h
        exact absurd (hfs_A_sed3 hu hR hm.1 hcS hrS) (hm.2.1 _ (hfs_A_ray hu hR hm.1 hcS hA))
      · rcases hm.1 with h1 | h1 <;> rcases hσ0 with h0 | h0 <;> rw [h1, h0] at h ⊢ <;>
          first | exact absurd rfl h | norm_num
    subst hτ
    rw [hfs_caseA_bridge hu hR hcS hrS h5 hσ0 hend hcol hnc h2 W Fs Cr hxS] at hD
    split_ifs at hD with hcl h3
    · exact hm.2.1 x hcl.1 h3
    · exact hnA _ hm (Set.mem_singleton_iff.1 hD)
    · apply hcl
      have hσ' : -σ0 = 1 ∨ -σ0 = -1 := hm.1
      have hxc := hB.ne_c hxS
      have hlt := hfs_mover_lt_pi hsh0 h5 hm
      have h0 : theta S (c + (-σ0 * R) • u) x = 0 := by
        rcases hfs_th_line hu hR hσ' hcS hxc (hcol x hxS) with h | h
        · exact h
        · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
      refine ⟨?_, fun w hw => ?_⟩
      · unfold rayPts; rw [Finset.mem_filter, hcS]
        exact ⟨hxS, (hfs_th_zero hu hR hσ' hcS hxc).1 h0⟩
      · have hwS := (Finset.mem_filter.1 hw).1
        rw [hcS]
        by_cases hwe : w = c + (-σ0 * R) • u
        · rw [hwe, hfr_sec_dist hu hR hσ']; exact hB.dist_le hxS
        · have hw0 : theta S (c + (-σ0 * R) • u) w = 0 := by
            have := (Finset.mem_filter.1 hw).2; rw [hcS] at this
            exact (hfs_th_zero hu hR hσ' hcS (hB.ne_c hwS)).2 this
          exact hm.2.2.2.2 w hwS hwe (by rw [hw0, h0])

/-- A witness at a larger angle rules out the mover of the opposite ray. -/
theorem hfa_notboth {S : Finset P} {c u : P} {R : ℝ} (hc : center S = c) {x z : P} {τ : ℝ}
    (hzS : z ∈ S) (hze : z ≠ c + (-τ * R) • u)
    (hlt : theta S (c + (τ * R) • u) x < theta S (c + (τ * R) • u) z) :
    ¬ HfsMover S c u R x (-τ) := by
  intro hm
  have h := hm.2.2.2.1 z hzS hze
  rw [hfs_th_neg hc R τ x, hfs_th_neg hc R τ z] at h
  linarith

/-- The mover of exactly one ray is sent to the point of that ray on `SEC/3` and nowhere else. -/
theorem hfa_dest_eq {S : Finset P} {c u : P} {R : ℝ} (hsh : HfsShape S c u R) (h5 : 5 ≤ S.card)
    (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule) {x : P} (hxS : x ∈ S) {τ : ℝ}
    (hm : HfsMover S c u R x τ) (hnb : ¬ HfsMover S c u R x (-τ)) {D : P}
    (hD : D ∈ genDest W Fs Cr S x) : D = c + (τ * (R / 3)) • u := by
  rcases hfs_dest hsh h5 ⟨τ, hm.1, hm.2.1⟩ W Fs Cr hxS hD with h | ⟨σ, hm', h⟩
  · rw [h] at hD; exact absurd hD (hfa_nostay hsh h5 W Fs Cr hxS hm)
  · rw [h]
    by_cases hs : σ = τ
    · rw [hs]
    · have h' : σ = -τ := by
        rcases hm'.1 with h1 | h1 <;> rcases hm.1 with h0 | h0 <;> rw [h1, h0] at hs ⊢ <;>
          first | exact absurd rfl hs | norm_num
      rw [h'] at hm'
      exact absurd hm' hnb

/-- A robot other than the case-B mover of ray `τ` that moves in an event ends strictly above
the mover in angle from the end of ray `τ` (clause I4 of the invariant, made strict). -/
theorem hfa_above {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} (hI : ∀ t, Function.Injective (r.posAt t))
    {t2 : ℕ} {c u : P} {R : ℝ} {k : ℕ} (hinv : HfsInv r t2 c u R k) {m j : Fin n} {τ : ℝ}
    (hm : HfsMover (cfgAt r k) c u R (r.posAt k m) τ) (hjm : j ≠ m)
    (hMj : r.posAt (k + 1) j ∈ segment ℝ (r.posAt k j) (pcPend r k j))
    (hmv : r.posAt (k + 1) j ≠ r.posAt k j) :
    theta (cfgAt r k) (c + (τ * R) • u) (r.posAt k m) <
      theta (cfgAt r k) (c + (τ * R) • u) (r.posAt (k + 1) j) := by
  have hsh := hinv.1
  have hB := hfs_shape_base hsh
  have h5 : 5 ≤ (cfgAt r k).card := by rw [rif_card r (hI k)]; exact hn
  have hmx : r.posAt k m ≠ r.posAt k j := fun h => hjm (hI k h).symm
  rcases hinv.2.1 j with hf | ⟨-, -, hE⟩ | ⟨σ, -, hmv', hseg⟩
  · rw [hf, segment_same, Set.mem_singleton_iff] at hMj
    exact absurd hMj hmv
  · obtain ⟨hxR, q, -, hdq, hcl⟩ := hfs_ER_clean hB (rif_mem r k j) hE
    have hy : r.posAt (k + 1) j ∈ segment ℝ (r.posAt k j) q :=
      (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hdq hMj
    exact hfs_ER_above hB (rif_mem r k j) hxR hm (rif_mem r k m) hmx hcl _ hy
  · by_cases hst : σ = τ
    · subst hst
      exact absurd (hfs_mover_unique hB (rif_mem r k m) (rif_mem r k j) hm hmv') hmx
    have hσ : σ = -τ := by
      rcases hmv'.1 with h1 | h1 <;> rcases hm.1 with h0 | h0 <;> rw [h1, h0] at hst ⊢ <;>
        first | exact absurd rfl hst | norm_num
    subst hσ
    have hτ' : -τ = 1 ∨ -τ = -1 := hmv'.1
    have hy : r.posAt (k + 1) j ∈ segment ℝ (r.posAt k j) (c + (-τ * (R / 3)) • u) :=
      (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hseg hMj
    have hch := hfs_chord hB.unit hB.rpos hτ' hB.center_eq (hB.ne_c (rif_mem r k j))
      (hfs_mover_line hsh h5 hmv' (rif_mem r k j)) hy
    rw [hfs_th_neg hB.center_eq R τ, hfs_th_neg hB.center_eq R τ] at hch
    have hje : r.posAt k j ≠ c + (τ * R) • u := by
      have := hfs_mover_ne_end hsh h5 hmv'
      rwa [neg_neg] at this
    have hle := hm.2.2.2.1 _ (rif_mem r k j) hje
    rcases hle.lt_or_eq with h | h
    · linarith [hch.1]
    · exact absurd (hfs_movers_opp hsh h5 (rif_mem r k m) (rif_mem r k j) hm hmv' h) hmx

/-- The case-B mover of ray `τ`, idle or moving along its leg towards the point of the ray on
`SEC/3`, stays the mover through one event while the ray is still in case B; its angle from the
end of the ray does not grow. -/
theorem hfa_keep {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} (hI : ∀ t, Function.Injective (r.posAt t))
    {t2 : ℕ} {c u : P} {R : ℝ} {k : ℕ} (hinv : HfsInv r t2 c u R k)
    (hinv' : HfsInv r t2 c u R (k + 1)) {m : Fin n} {τ : ℝ}
    (hm : HfsMover (cfgAt r k) c u R (r.posAt k m) τ)
    (hp : pcPend r k m = r.posAt k m ∨
      pcPend r k m ∈ segment ℝ (r.posAt k m) (c + (τ * (R / 3)) • u))
    (hno : ∀ z ∈ rayPts (cfgAt r (k + 1)) u τ, ¬ InSED3 (cfgAt r (k + 1)) z) :
    HfsMover (cfgAt r (k + 1)) c u R (r.posAt (k + 1) m) τ ∧
      theta (cfgAt r k) (c + (τ * R) • u) (r.posAt (k + 1) m) ≤
        theta (cfgAt r k) (c + (τ * R) • u) (r.posAt k m) := by
  have hB := hfs_shape_base hinv.1
  have hB' := hfs_shape_base hinv'.1
  have h5 : 5 ≤ (cfgAt r k).card := by rw [rif_card r (hI k)]; exact hn
  have hth : ∀ a b, theta (cfgAt r (k + 1)) a b = theta (cfgAt r k) a b :=
    hfa_th hB'.center_eq hB.center_eq
  by_cases hL : ∃ j, r.ev k = .look j ∧ (r.state k).phase j = .idle
  · obtain ⟨j, hev, -⟩ := hL
    have hpos : ∀ i, r.posAt (k + 1) i = r.posAt k i := fun i => (hfs_step_engine r k).2 j i hev
    have hcfg : cfgAt r (k + 1) = cfgAt r k := by
      have hfun := funext hpos
      unfold cfgAt; rw [hfun]
    rw [hcfg, hpos]
    exact ⟨hm, le_rfl⟩
  · have hM : ∀ i, pcPend r (k + 1) i = pcPend r k i ∧
        r.posAt (k + 1) i ∈ segment ℝ (r.posAt k i) (pcPend r k i) :=
      fun i => pc_other r k i fun h => hL ⟨i, h⟩
    have h1 := (hfs_step_engine r k).1
    have hxS := rif_mem r k m
    have hx'A : r.posAt (k + 1) m ∈ segment ℝ (r.posAt k m) (c + (τ * (R / 3)) • u) := by
      rcases hp with h | h
      · have h2 := (hM m).2
        rw [h, segment_same, Set.mem_singleton_iff] at h2
        rw [h2]; exact left_mem_segment ℝ _ _
      · exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) h (hM m).2
    have hch := hfs_chord hB.unit hB.rpos hm.1 hB.center_eq (hB.ne_c hxS)
      (hfs_mover_line hinv.1 h5 hm hxS) hx'A
    refine ⟨⟨hm.1, hno, ?_, fun z hz hze => ?_, fun z hz hze hthz => ?_⟩, hch.1⟩
    · intro he
      by_cases hmv : r.posAt (k + 1) m = r.posAt k m
      · exact hm.2.2.1 (hmv.symm.trans he)
      · exact hfa_end_moved hn hI hinv hm.1 hmv he
    · obtain ⟨j, rfl⟩ := rif_cfg r (k + 1) hz
      by_cases hjm : j = m
      · subst hjm; exact le_rfl
      rw [hth, hth]
      by_cases hmv : r.posAt (k + 1) j = r.posAt k j
      · rw [hmv] at hze ⊢
        exact hch.1.trans (hm.2.2.2.1 _ (rif_mem r k j) hze)
      · rw [h1 j m hjm hmv]
        exact (hfa_above hn hI hinv hm hjm (hM j).2 hmv).le
    · obtain ⟨j, rfl⟩ := rif_cfg r (k + 1) hz
      by_cases hjm : j = m
      · subst hjm; exact le_rfl
      rw [hth, hth] at hthz
      by_cases hmv : r.posAt (k + 1) j = r.posAt k j
      · rw [hmv] at hze hthz ⊢
        have hle := hm.2.2.2.1 _ (rif_mem r k j) hze
        have heq : theta (cfgAt r k) (c + (τ * R) • u) (r.posAt (k + 1) m) =
            theta (cfgAt r k) (c + (τ * R) • u) (r.posAt k m) :=
          le_antisymm hch.1 (hle.trans hthz.le)
        exact (hch.2 heq).trans (hm.2.2.2.2 _ (rif_mem r k j) hze (hthz.trans heq))
      · have hst := h1 j m hjm hmv
        have hab := hfa_above hn hI hinv hm hjm (hM j).2 hmv
        rw [hst] at hthz
        exact absurd hthz.symm (ne_of_lt hab)

/-- One event for a case-B mover with a witness: its destination is exactly the point of its ray
on `SEC/3`, and the mover, the witness and the leg towards that point are kept. -/
theorem hfa_step {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    {r : PlaneEventRun axes_async (localAlgo n target)} (hI : ∀ t, Function.Injective (r.posAt t))
    {t2 : ℕ} {c u : P} {R : ℝ} {k : ℕ} (hinv : HfsInv r t2 c u R k)
    (hinv' : HfsInv r t2 c u R (k + 1)) {m : Fin n} {τ : ℝ}
    (hm : HfsMover (cfgAt r k) c u R (r.posAt k m) τ)
    (hw : HfaMet r k u (-τ) ∨ HfaWit r k c u R m τ)
    (hp : pcPend r k m = r.posAt k m ∨
      pcPend r k m ∈ segment ℝ (r.posAt k m) (c + (τ * (R / 3)) • u))
    (hno : ∀ z ∈ rayPts (cfgAt r (k + 1)) u τ, ¬ InSED3 (cfgAt r (k + 1)) z) :
    (∀ D ∈ genDest W Fs Cr (cfgAt r k) (r.posAt k m), D = c + (τ * (R / 3)) • u) ∧
    HfsMover (cfgAt r (k + 1)) c u R (r.posAt (k + 1) m) τ ∧
    (HfaMet r (k + 1) u (-τ) ∨ HfaWit r (k + 1) c u R m τ) ∧
    (pcPend r (k + 1) m = r.posAt (k + 1) m ∨
      pcPend r (k + 1) m ∈ segment ℝ (r.posAt (k + 1) m) (c + (τ * (R / 3)) • u)) := by
  have hB := hfs_shape_base hinv.1
  have hB' := hfs_shape_base hinv'.1
  have h5 : 5 ≤ (cfgAt r k).card := by rw [rif_card r (hI k)]; exact hn
  have hth : ∀ a b, theta (cfgAt r (k + 1)) a b = theta (cfgAt r k) a b :=
    hfa_th hB'.center_eq hB.center_eq
  have hnb : ¬ HfsMover (cfgAt r k) c u R (r.posAt k m) (-τ) := by
    rcases hw with ⟨z, hz, hz3⟩ | ⟨j, -, hje, hlt⟩
    · exact fun hm' => hm'.2.1 z hz hz3
    · exact hfa_notboth hB.center_eq (rif_mem r k j) hje hlt
  have hdest : ∀ D ∈ genDest W Fs Cr (cfgAt r k) (r.posAt k m), D = c + (τ * (R / 3)) • u :=
    fun D hD => hfa_dest_eq hinv.1 h5 W Fs Cr (rif_mem r k m) hm hnb hD
  have hkeep := hfa_keep hn hI hinv hinv' hm hp hno
  refine ⟨hdest, hkeep.1, ?_, ?_⟩
  · rcases hw with hmet | ⟨j, hjm, hje, hlt⟩
    · exact Or.inl (hfa_met hn hI hinv hinv' hmet)
    · right
      by_cases hmv : r.posAt (k + 1) j = r.posAt k j
      · refine ⟨j, hjm, by rw [hmv]; exact hje, ?_⟩
        rw [hth, hth, hmv]
        exact lt_of_le_of_lt hkeep.2 hlt
      · have hseg : r.posAt (k + 1) j ∈ segment ℝ (r.posAt k j) (pcPend r k j) := by
          rcases hsrs_event hT r k j with ⟨hpos, -⟩ | ⟨-, hseg⟩
          · exact absurd hpos hmv
          · exact hseg
        have hms := (hfs_step_engine r k).1 j m hjm hmv
        have hσ' : -τ = 1 ∨ -τ = -1 := by
          rcases hm.1 with h | h <;> rw [h] <;> norm_num
        refine ⟨j, hjm, hfa_end_moved hn hI hinv hσ' hmv, ?_⟩
        rw [hth, hth, hms]
        exact hfa_above hn hI hinv hm hjm hseg hmv
  · rcases hsrs_event hT r k m with ⟨hpos, D, hD, hpj⟩ | ⟨hpe, hseg⟩
    · right; rw [hpos, ← hdest D hD]; exact hpj
    · rcases hp with h | h
      · left
        rw [h, segment_same, Set.mem_singleton_iff] at hseg
        rw [hpe, h, hseg]
      · right; rw [hpe]; exact relay_seg_step h hseg

/-- After the first move of a case-B mover along its leg, the opposite ray meets `SED/3` or a
witness lies strictly above the mover (the mover is then not the mover of the opposite ray). -/
theorem hfa_arrive_wit {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    {r : PlaneEventRun axes_async (localAlgo n target)} (hI : ∀ t, Function.Injective (r.posAt t))
    {t2 : ℕ} {c u : P} {R : ℝ} {k : ℕ} (hinv : HfsInv r t2 c u R k)
    (hinv' : HfsInv r t2 c u R (k + 1)) {m : Fin n} {τ : ℝ}
    (hm : HfsMover (cfgAt r k) c u R (r.posAt k m) τ)
    (hp : pcPend r k m ∈ segment ℝ (r.posAt k m) (c + (τ * (R / 3)) • u))
    (hmv : r.posAt (k + 1) m ≠ r.posAt k m)
    (hno : ∀ z ∈ rayPts (cfgAt r (k + 1)) u τ, ¬ InSED3 (cfgAt r (k + 1)) z) :
    HfaMet r (k + 1) u (-τ) ∨ HfaWit r (k + 1) c u R m τ := by
  classical
  have hB := hfs_shape_base hinv.1
  have hB' := hfs_shape_base hinv'.1
  have h5 : 5 ≤ (cfgAt r k).card := by rw [rif_card r (hI k)]; exact hn
  have hth : ∀ a b, theta (cfgAt r (k + 1)) a b = theta (cfgAt r k) a b :=
    hfa_th hB'.center_eq hB.center_eq
  have hτ := hm.1
  have hR := hB.rpos
  have hxS := rif_mem r k m
  have hseg : r.posAt (k + 1) m ∈ segment ℝ (r.posAt k m) (pcPend r k m) := by
    rcases hsrs_event hT r k m with ⟨hpos, -⟩ | ⟨-, hseg⟩
    · exact absurd hpos hmv
    · exact hseg
  have hx'A : r.posAt (k + 1) m ∈ segment ℝ (r.posAt k m) (c + (τ * (R / 3)) • u) :=
    (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hp hseg
  have hoth : ∀ j, j ≠ m → r.posAt (k + 1) j = r.posAt k j :=
    fun j hjm => (hfs_step_engine r k).1 m j (Ne.symm hjm) hmv
  rcases hinv'.1 with hC | ⟨hu, -, hcS, hrS, -, -, -, σ0, hσ0, -, hA⟩
  · by_cases hx0 : cross u (r.posAt k m - c) = 0
    · obtain ⟨-, hpos⟩ := hfs_mover_line hinv.1 h5 hm hxS hx0
      obtain ⟨t, ht0, ht1, hcr, hdt, -⟩ := hfs_chord_pt hB.unit hτ hx'A
      have hc0 : cross u (r.posAt (k + 1) m - c) = 0 := by rw [hcr, hx0, mul_zero]
      have hd0 : 0 < τ * dot u (r.posAt (k + 1) m - c) := by
        rw [hdt]
        rcases eq_or_lt_of_le ht1 with h | h
        · rw [h]; linarith
        · have h1 := mul_pos (sub_pos.2 h) hpos
          have h2 := mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ R / 3)
          linarith
      have hz0 := (hfs_th_zero (S := cfgAt r (k + 1)) hB.unit hR hτ hC.center_eq
        (hB'.ne_c (rif_mem r (k + 1) m))).2 ⟨hc0, hd0⟩
      obtain ⟨z, hz, hzoff⟩ := hC.off
      obtain ⟨j, rfl⟩ := rif_cfg r (k + 1) hz
      have hoff := hfs_th_off (S := cfgAt r (k + 1)) hR hτ hC.center_eq hzoff
      right
      refine ⟨j, fun h => by subst h; exact hzoff hc0, fun he => ?_, by rw [hz0]; exact hoff.1⟩
      rw [he, hfs_th_end_opp hB.unit hR hτ hC.center_eq] at hoff
      exact lt_irrefl _ hoff.2
    · have hτ0 : τ ≠ 0 := by rcases hτ with h | h <;> rw [h] <;> norm_num
      rcases ucf_chord (o := c) (k := 1 / 3) (hfs_w_ne hB.unit hR hτ) (by norm_num)
          (by rw [add_sub_cancel_left, smul_smul]; congr 1; ring)
          (by rw [hfr_cross_smul_left]; exact mul_ne_zero (mul_ne_zero hτ0 hR.ne') hx0)
          hx'A with h | h | ⟨-, hlt⟩
      · exact absurd h hmv
      · exfalso
        have hAS : c + (τ * (R / 3)) • u ∈ cfgAt r (k + 1) := by
          rw [← h]; exact rif_mem r (k + 1) m
        exact hno _ (hfs_A_ray hB.unit hR hτ hB'.center_eq hAS)
          (hfs_A_sed3 hB.unit hR hτ hB'.center_eq hB'.radius_eq)
      · have hlt' : theta (cfgAt r k) (c + (τ * R) • u) (r.posAt (k + 1) m) <
            theta (cfgAt r k) (c + (τ * R) • u) (r.posAt k m) := by
          rw [hfs_th_e hB.center_eq, hfs_th_e hB.center_eq]; exact hlt
        have hcard : 0 < ((((cfgAt r k).erase (r.posAt k m)).erase (c + (τ * R) • u)).erase
            (c + (-τ * R) • u)).card := by
          have e1 := Finset.pred_card_le_card_erase (s := cfgAt r k) (a := r.posAt k m)
          have e2 := Finset.pred_card_le_card_erase (s := (cfgAt r k).erase (r.posAt k m))
            (a := c + (τ * R) • u)
          have e3 := Finset.pred_card_le_card_erase
            (s := ((cfgAt r k).erase (r.posAt k m)).erase (c + (τ * R) • u))
            (a := c + (-τ * R) • u)
          omega
        obtain ⟨z, hz⟩ := Finset.card_pos.1 hcard
        simp only [Finset.mem_erase] at hz
        obtain ⟨hz1, hz2, hz3, hzS⟩ := hz
        obtain ⟨j, rfl⟩ := rif_cfg r k hzS
        have hjm : j ≠ m := fun h => hz3 (by rw [h])
        right
        refine ⟨j, hjm, by rw [hoth j hjm]; exact hz1, ?_⟩
        rw [hth, hth, hoth j hjm]
        exact lt_of_lt_of_le hlt' (hm.2.2.2.1 _ hzS hz2)
  · have hmet : HfaMet r (k + 1) u σ0 :=
      ⟨_, hfs_A_ray hu hR hσ0 hcS hA, hfs_A_sed3 hu hR hσ0 hcS hrS⟩
    by_cases h : σ0 = τ
    · rw [h] at hmet
      obtain ⟨z, hz, hz3⟩ := hmet
      exact absurd hz3 (hno z hz)
    · have h' : σ0 = -τ := by
        rcases hσ0 with h1 | h1 <;> rcases hτ with h0 | h0 <;> rw [h1, h0] at h ⊢ <;>
          first | exact absurd rfl h | norm_num
      left; rw [← h']; exact hmet

/-- Fair progress to a fixed destination when every *Look* commands only that destination
(the argument of `halfShort_relay_reaches`, with `genDest ⊆ {D}` in place of `= {D}`). -/
theorem hfa_relay {n : ℕ} {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) (hF : r.Fair)
    (i : Fin n) (D : P) (I : ℕ → Prop) {s : ℕ} (hInit : I s)
    (hStep : ∀ k, s ≤ k → I k → r.posAt k i ≠ D →
      I (k + 1) ∧ ∀ D' ∈ genDest W Fs Cr (cfgAt r k) (r.posAt k i), D' = D) :
    ∃ u, s ≤ u ∧ r.posAt u i = D ∧ I u := by
  classical
  by_contra hcon
  have hno : ∀ u, s ≤ u → I u → r.posAt u i ≠ D := fun u hu hI he => hcon ⟨u, hu, he, hI⟩
  have hall : ∀ k, s ≤ k → I k ∧ r.posAt k i ≠ D := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨hInit, hno s le_rfl hInit⟩
    | succ k hk ih =>
      have h := (hStep k hk ih.1 ih.2).1
      exact ⟨h, hno (k + 1) (by omega) h⟩
  have hdest : ∀ k, s ≤ k → ∀ D' ∈ genDest W Fs Cr (cfgAt r k) (r.posAt k i), D' = D :=
    fun k hk => (hStep k hk (hall k hk).1 (hall k hk).2).2
  have hfresh : ∀ k, s ≤ k → r.ev k = .look i → (r.state k).phase i = .idle →
      r.posAt (k + 1) i = r.posAt k i ∧ (r.state (k + 1)).phase i ≠ .idle ∧
        ∃ τ : ℝ, pcPend r (k + 1) i = stopPoint (r.posAt k i) D τ 1 := by
    intro k hk hev hid
    obtain ⟨hp, hph, D', hD', τ, hτ⟩ := pc_look hT r k i hid hev
    rw [hdest k hk D' hD'] at hτ
    exact ⟨hp, hph, τ, hτ⟩
  obtain ⟨L0, hL0, hev0, hid0⟩ := pc_look_after r hF i s
  have hJ : ∀ k, L0 + 1 ≤ k → pcPend r k i ∈ segment ℝ (r.posAt k i) D := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      obtain ⟨hp, -, τ, hτ⟩ := hfresh L0 hL0 hev0 hid0
      rw [hp, hτ]
      exact stopPoint_mem_segment _ _ _ _
    | succ k hk ih =>
      by_cases hl : r.ev k = .look i ∧ (r.state k).phase i = .idle
      · obtain ⟨hp, -, τ, hτ⟩ := hfresh k (by omega) hl.1 hl.2
        rw [hp, hτ]
        exact stopPoint_mem_segment _ _ _ _
      · obtain ⟨hpe, hseg⟩ := pc_other r k i hl
        rw [hpe]
        exact relay_seg_step ih hseg
  have hmstep : ∀ k, L0 + 1 ≤ k → dist (r.posAt (k + 1) i) D ≤ dist (r.posAt k i) D := by
    intro k hk
    by_cases hl : r.ev k = .look i ∧ (r.state k).phase i = .idle
    · rw [(hfresh k (by omega) hl.1 hl.2).1]
    · exact relay_dist_le (hJ k hk) (pc_other r k i hl).2
  have hmono : ∀ a b, L0 + 1 ≤ a → a ≤ b →
      dist (r.posAt b i) D ≤ dist (r.posAt a i) D := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hb ih => exact (hmstep b (by omega)).trans ih
  have hprog : ∀ k, L0 + 1 ≤ k → ∃ k', L0 + 1 ≤ k' ∧
      dist (r.posAt k' i) D ≤ dist (r.posAt k i) D - 1 := by
    intro k hk
    obtain ⟨L, hL, hev, hid⟩ := pc_look_after r hF i k
    obtain ⟨-, hph, τ, hτ⟩ := hfresh L (by omega) hev hid
    obtain ⟨c, hc, hpos⟩ := pc_arrives r hF L i hph
    refine ⟨c + 1, by omega, ?_⟩
    have h1 := relay_stop_dist (r.posAt L i) D τ
    rw [← hτ, ← hpos] at h1
    have h2 := hmono k L hk hL
    have h3 : 0 < dist (r.posAt (c + 1) i) D := dist_pos.2 (hall (c + 1) (by omega)).2
    rcases le_total 1 (dist (r.posAt L i) D) with h | h
    · rw [min_eq_left h] at h1; linarith
    · rw [min_eq_right h] at h1; linarith
  have hiter : ∀ m : ℕ, ∃ k, L0 + 1 ≤ k ∧
      dist (r.posAt k i) D ≤ dist (r.posAt (L0 + 1) i) D - m := by
    intro m
    induction m with
    | zero => exact ⟨L0 + 1, le_rfl, by simp⟩
    | succ m ih =>
      obtain ⟨k, hk, hd⟩ := ih
      obtain ⟨k', hk', hd'⟩ := hprog k hk
      refine ⟨k', hk', ?_⟩
      push_cast
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (dist (r.posAt (L0 + 1) i) D)
  obtain ⟨k, -, hd⟩ := hiter m
  linarith [dist_nonneg (x := r.posAt k i) (y := D)]

/-- Under the invariant, if ray `τ` stays in case B from `k0` on, some robot has a case-B mover
leg at some time `≥ k0` (otherwise every robot freezes and the mover's fresh *Look* is told to
stay, which Algorithm UCF never does). -/
theorem hfa_some_leg {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t2 : ℕ} {c u : P} {R : ℝ}
    (hinv : ∀ k, t2 ≤ k → HfsInv r t2 c u R k) {k0 : ℕ} (hk0 : t2 ≤ k0) {τ : ℝ}
    (hτ : τ = 1 ∨ τ = -1) (hno : ∀ k, k0 ≤ k → ¬ HfaMet r k u τ) :
    ∃ s, k0 ≤ s ∧ ∃ m σ, HfsMoverLeg r s c u R m σ := by
  classical
  by_contra hNo
  have hNo' : ∀ s, k0 ≤ s → ∀ m σ, ¬ HfsMoverLeg r s c u R m σ :=
    fun s hs m σ h => hNo ⟨s, hs, m, σ, h⟩
  have h5 : ∀ k, 5 ≤ (cfgAt r k).card := fun k => by rw [rif_card r (hI k)]; exact hn
  have hBc : ∀ k, k0 ≤ k → ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ z ∈ rayPts (cfgAt r k) u σ, ¬ InSED3 (cfgAt r k) z :=
    fun k hk => ⟨τ, hτ, fun z hz h3 => hno k hk ⟨z, hz, h3⟩⟩
  have hidle : ∀ k, k0 ≤ k → ∀ i, pcPend r k i = r.posAt k i →
      pcPend r (k + 1) i = r.posAt (k + 1) i := by
    intro k hk i h
    rcases hsrs_event hT r k i with ⟨hpos, D, hD, hpj⟩ | ⟨hpe, hseg⟩
    · rcases (hinv (k + 1) (by omega)).2.1 i with h' | ⟨hne, -, hE⟩ | ⟨σ, hml⟩
      · exact h'
      · exfalso
        rcases hfs_dest (hinv k (by omega)).1 (h5 k) (hBc k hk) W Fs Cr (rif_mem r k i) hD with
          hD' | ⟨σ, hmv, hD'⟩
        · rw [hD', segment_same, Set.mem_singleton_iff, ← hpos] at hpj
          exact hne hpj
        · rw [hD', ← hpos] at hpj
          exact hfs_noER (hfs_shape_base (hinv (k + 1) (by omega)).1) hmv.1 hE hne hpj
      · exact absurd hml (hNo' (k + 1) (by omega) i σ)
    · rw [h, segment_same, Set.mem_singleton_iff] at hseg
      rw [hpe, h, hseg]
  have hfz : ∀ i, ∀ a b, k0 ≤ a → a ≤ b → pcPend r a i = r.posAt a i →
      pcPend r b i = r.posAt b i := by
    intro i a b ha hab h
    induction b, hab using Nat.le_induction with
    | base => exact h
    | succ b hb ih => exact hidle b (by omega) i ih
  have hev : ∀ i, ∃ T, k0 ≤ T ∧ pcPend r T i = r.posAt T i := by
    intro i
    by_cases h0 : pcPend r k0 i = r.posAt k0 i
    · exact ⟨k0, le_rfl, h0⟩
    have hph0 : (r.state k0).phase i ≠ .idle := fun h => h0 (hfs_idle r k0 i h)
    by_cases h1 : pcPend r (k0 + 1) i = r.posAt (k0 + 1) i
    · exact ⟨k0 + 1, by omega, h1⟩
    have hph1 : (r.state (k0 + 1)).phase i ≠ .idle := fun h => h1 (hfs_idle r _ i h)
    obtain ⟨c', hc', hpos⟩ := pc_arrives r hF k0 i hph1
    have hJ : ∀ k, k0 + 1 ≤ k → pcPend r k i = pcPend r (k0 + 1) i ∨
        pcPend r k i = r.posAt k i := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact Or.inl rfl
      | succ k hk ih =>
        by_cases hf : pcPend r k i = r.posAt k i
        · exact Or.inr (hidle k (by omega) i hf)
        · rcases ih with h | h
          · have hph : (r.state k).phase i ≠ .idle := fun h' => hf (hfs_idle r k i h')
            exact Or.inl ((pc_other r k i fun h' => hph h'.2).1.trans h)
          · exact absurd h hf
    rcases hJ (c' + 1) (by omega) with h | h
    · exact ⟨c' + 1, by omega, by rw [h, hpos]⟩
    · exact ⟨c' + 1, by omega, h⟩
  choose T hT0 hT1 using hev
  obtain ⟨M, hM⟩ : ∃ M, M = k0 + Finset.univ.sup T := ⟨_, rfl⟩
  have hle : ∀ i, T i ≤ M := fun i => by
    have := Finset.le_sup (f := T) (Finset.mem_univ i); omega
  have hallf : ∀ i, ∀ k, M ≤ k → pcPend r k i = r.posAt k i := fun i k hk =>
    hfz i (T i) k (hT0 i) (le_trans (hle i) hk) (hT1 i)
  have hconst : ∀ k, M ≤ k → r.posAt k = r.posAt M := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => funext i; rw [hfa_stay r k i (hallf i k hk), ih]
  have hkM : k0 ≤ M := by omega
  obtain ⟨x, hxS, hmx⟩ := hfa_exists (c := c) (R := R) (h5 M) hτ
    fun z hz h3 => hno M hkM ⟨z, hz, h3⟩
  obtain ⟨j, rfl⟩ := rif_cfg r M hxS
  obtain ⟨L, hL, hevL, hidL⟩ := pc_look_after r hF j M
  obtain ⟨-, -, D, hD, τ', hτ'⟩ := pc_look hT r L j hidL hevL
  have hcL : r.posAt L = r.posAt M := hconst L hL
  have hc1 : r.posAt (L + 1) = r.posAt M := hconst (L + 1) (by omega)
  have hpL := hallf j (L + 1) (by omega)
  rw [hτ', hc1, hcL] at hpL
  have hd := (relay_stop (r.posAt M j) D τ').2
  rw [hpL, dist_self] at hd
  have hDx : D = r.posAt M j := by
    have h0 : dist (r.posAt M j) D = 0 := by
      rcases min_le_iff.1 hd with h | h
      · norm_num at h
      · exact le_antisymm h dist_nonneg
    exact (dist_eq_zero.1 h0).symm
  have hcfg : cfgAt r L = cfgAt r M := by unfold cfgAt; rw [hcL]
  rw [hcfg, hcL, hDx] at hD
  exact hfa_nostay (hinv M (by omega)).1 (h5 M) W Fs Cr hxS hmx hD

/-- A case-B mover leg ends with its ray meeting `SED/3`: if the ray stays in case B from `s0`
on, the robot first moves (fairness), then carries a witness, then relays to the point of its
ray on `SEC/3` (non-rigid `delta = 1`), a contradiction. -/
theorem hfa_leg_arrives {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t2 : ℕ} {c u : P} {R : ℝ}
    (hinv : ∀ k, t2 ≤ k → HfsInv r t2 c u R k) {s0 : ℕ} (hs0 : t2 ≤ s0) {m : Fin n} {σ : ℝ}
    (hml : HfsMoverLeg r s0 c u R m σ)
    (hno : ∀ k, s0 ≤ k → ∀ z ∈ rayPts (cfgAt r k) u σ, ¬ InSED3 (cfgAt r k) z) : False := by
  classical
  obtain ⟨hdx, hm0, hseg0⟩ := hml
  have hex : ∃ a, s0 ≤ a ∧ r.posAt (a + 1) m ≠ r.posAt a m := by
    by_contra hne
    have hst : ∀ a, s0 ≤ a → r.posAt (a + 1) m = r.posAt a m := fun a ha => by
      by_contra h; exact hne ⟨a, ha, h⟩
    have hconst : ∀ k, s0 ≤ k → r.posAt k m = r.posAt s0 m := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih => rw [hst k hk, ih]
    have hpend : ∀ k, s0 ≤ k → pcPend r k m = pcPend r s0 m := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        have hph : (r.state k).phase m ≠ .idle := fun h => by
          have := hfs_idle r k m h
          rw [ih, hconst k hk] at this; exact hdx this
        rw [(pc_other r k m fun h => hph h.2).1, ih]
    have hph1 : (r.state (s0 + 1)).phase m ≠ .idle := fun h => by
      have := hfs_idle r (s0 + 1) m h
      rw [hpend (s0 + 1) (by omega), hconst (s0 + 1) (by omega)] at this; exact hdx this
    obtain ⟨c', hc', hpos⟩ := pc_arrives r hF s0 m hph1
    rw [hconst (c' + 1) (by omega), hpend (s0 + 1) (by omega)] at hpos
    exact hdx hpos.symm
  obtain ⟨ha0, hmv⟩ := Nat.find_spec hex
  have hmin : ∀ k, s0 ≤ k → k < Nat.find hex → r.posAt (k + 1) m = r.posAt k m :=
    fun k hk hlt => by
      by_contra h; exact Nat.find_min hex hlt ⟨hk, h⟩
  have hK : ∀ k, s0 ≤ k → k ≤ Nat.find hex → r.posAt k m = r.posAt s0 m ∧
      pcPend r k m = pcPend r s0 m ∧ HfsMover (cfgAt r k) c u R (r.posAt k m) σ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, rfl, hm0⟩
    | succ k hk ih =>
      intro hle
      obtain ⟨hp1, hp2, hp3⟩ := ih (by omega)
      have hph : (r.state k).phase m ≠ .idle := fun h => by
        have := hfs_idle r k m h
        rw [hp2, hp1] at this; exact hdx this
      have hpk : pcPend r k m ∈ segment ℝ (r.posAt k m) (c + (σ * (R / 3)) • u) := by
        rw [hp1, hp2]; exact hseg0
      refine ⟨by rw [hmin k hk (by omega), hp1],
        by rw [(pc_other r k m fun h => hph h.2).1, hp2],
        (hfa_keep hn hI (hinv k (by omega)) (hinv (k + 1) (by omega)) hp3 (Or.inr hpk)
          (hno (k + 1) (by omega))).1⟩
  obtain ⟨hpa1, hpa2, hma⟩ := hK (Nat.find hex) ha0 le_rfl
  have hpa : pcPend r (Nat.find hex) m ∈
      segment ℝ (r.posAt (Nat.find hex) m) (c + (σ * (R / 3)) • u) := by
    rw [hpa1, hpa2]; exact hseg0
  have hpha : (r.state (Nat.find hex)).phase m ≠ .idle := fun h => by
    have := hfs_idle r (Nat.find hex) m h; rw [hpa2, hpa1] at this; exact hdx this
  obtain ⟨hpe, hsg⟩ := pc_other r (Nat.find hex) m fun h => hpha h.2
  have hinvA := hinv (Nat.find hex) (by omega)
  have hinvA1 := hinv (Nat.find hex + 1) (by omega)
  have hw := hfa_arrive_wit hn hT hI hinvA hinvA1 hma hpa hmv (hno (Nat.find hex + 1) (by omega))
  have hm1 := (hfa_keep hn hI hinvA hinvA1 hma (Or.inr hpa)
    (hno (Nat.find hex + 1) (by omega))).1
  have hp1 : pcPend r (Nat.find hex + 1) m = r.posAt (Nat.find hex + 1) m ∨
      pcPend r (Nat.find hex + 1) m ∈
        segment ℝ (r.posAt (Nat.find hex + 1) m) (c + (σ * (R / 3)) • u) := by
    right; rw [hpe]; exact relay_seg_step hpa hsg
  obtain ⟨U, hU, hUD, -⟩ := hfa_relay hT r hF m (c + (σ * (R / 3)) • u)
    (fun k => Nat.find hex + 1 ≤ k ∧ HfsMover (cfgAt r k) c u R (r.posAt k m) σ ∧
      (HfaMet r k u (-σ) ∨ HfaWit r k c u R m σ) ∧
      (pcPend r k m = r.posAt k m ∨
        pcPend r k m ∈ segment ℝ (r.posAt k m) (c + (σ * (R / 3)) • u)))
    ⟨le_rfl, hm1, hw, hp1⟩ (fun k _ hIk _ => by
      obtain ⟨hk, hmk, hwk, hpk⟩ := hIk
      obtain ⟨hd, h1, h2, h3⟩ := hfa_step hn hT hI (hinv k (by omega)) (hinv (k + 1) (by omega))
        hmk hwk hpk (hno (k + 1) (by omega))
      exact ⟨⟨by omega, h1, h2, h3⟩, hd⟩)
  have hB := hfs_shape_base (hinv U (by omega)).1
  have hAS : c + (σ * (R / 3)) • u ∈ cfgAt r U := by rw [← hUD]; exact rif_mem r U m
  exact hno U (by omega) _ (hfs_A_ray hB.unit hB.rpos hm0.1 hB.center_eq hAS)
    (hfs_A_sed3 hB.unit hB.rpos hm0.1 hB.center_eq hB.radius_eq)

/-- Fair arrival (p. 62): a fair run in which the invariant holds at every time from `t2` reaches
a time `T ≥ t2` with the conclusion of `hfs_run`. -/
theorem hfs_inv_arrive {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t2 : ℕ} {c u : P} {R : ℝ}
    (hinv : ∀ k, t2 ≤ k → HfsInv r t2 c u R k) : ∃ T, t2 ≤ T ∧ HfsGoal r T := by
  classical
  by_contra hG
  have hG' : ∀ T, t2 ≤ T → ¬ HfsGoal r T := fun T hT hg => hG ⟨T, hT, hg⟩
  have hmono : ∀ σ a b, t2 ≤ a → a ≤ b → HfaMet r a u σ → HfaMet r b u σ := by
    intro σ a b ha hab h
    induction b, hab using Nat.le_induction with
    | base => exact h
    | succ b hb ih => exact hfa_met hn hI (hinv b (by omega)) (hinv (b + 1) (by omega)) ih
  have hcaseB : ∀ k, t2 ≤ k → ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ¬ HfaMet r k u σ := by
    intro k hk
    by_contra h
    exact hG' k hk (hfs_goal (hinv k hk) fun σ hσ => by
      by_contra h'; exact h ⟨σ, hσ, h'⟩)
  have hprog : ∀ k0, t2 ≤ k0 → ∃ k, k0 ≤ k ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ¬ HfaMet r k0 u σ ∧ HfaMet r k u σ := by
    intro k0 hk0
    by_contra hP
    have hP' : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ¬ HfaMet r k0 u σ → ∀ k, k0 ≤ k →
        ¬ HfaMet r k u σ :=
      fun σ hσ h k hk hm => hP ⟨k, hk, σ, hσ, h, hm⟩
    obtain ⟨τ, hτ, hτn⟩ := hcaseB k0 hk0
    obtain ⟨s0, hs0, m, σ, hml⟩ := hfa_some_leg hn hT r hI hF hinv hk0 hτ (hP' τ hτ hτn)
    have hmov : HfsMover (cfgAt r s0) c u R (r.posAt s0 m) σ := hml.2.1
    have hσ := hmov.1
    have hns0 : ¬ HfaMet r s0 u σ := fun ⟨z, hz, h3⟩ => hmov.2.1 z hz h3
    have hnk0 : ¬ HfaMet r k0 u σ := fun h => hns0 (hmono σ k0 s0 hk0 hs0 h)
    exact hfa_leg_arrives hn hT r hI hF hinv (by omega) hml
      fun k hk z hz h3 => hP' σ hσ hnk0 k (by omega) ⟨z, hz, h3⟩
  obtain ⟨k1, hk1, σ1, hσ1, -, hm1⟩ := hprog t2 le_rfl
  obtain ⟨k2, hk2, σ2, hσ2, hn2, hm2⟩ := hprog k1 (by omega)
  have hne : σ1 ≠ σ2 := fun h => hn2 (by rw [← h]; exact hm1)
  have hm12 := hmono σ1 k1 k2 (by omega) hk2 hm1
  exact hG' k2 (by omega) (hfs_goal (hinv k2 (by omega)) fun σ hσ => by
    rcases hσ with h | h <;> rcases hσ1 with h1 | h1 <;> rcases hσ2 with h2 | h2 <;>
      rw [h1] at hm12 hne <;> rw [h2] at hm2 hne <;> rw [h] <;>
      first | exact hm12 | exact hm2 | exact absurd rfl hne)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
