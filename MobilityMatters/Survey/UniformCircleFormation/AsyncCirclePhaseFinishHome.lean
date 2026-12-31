module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseFinishSafe
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseFinishGeom

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Lemma 5.3.10, the internal robots reach their finish targets

Source: [Flocchini2017Uniform] (arXiv version), §5.3 Lemma 5.3.10 pp. 65-66 (with Proposition
4.1.21 as `RulesOk.finish_reach`). Subtask of #993 (part of #973/#964/#751/#732, shared with #731).

Termination of Move to Finish Line: in a fair run (non-rigid moves of at least `δ = 1`) the
internal robots of a time `t_i` (`LinkAt`) all stand at their finish targets at some later time.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.10 (termination part), pp. 65-66 | `finish_run_home` | PROVED (from the invariant `finish_run_safe`, assuming collision freedom as that lemma does) |

Proof (the paper's termination argument with an explicit rank). Suppose no later time has every
internal robot at its target; then `finish_run_safe` holds at every time. For an internal robot
with target `g` on `SEC/3` (radius `R`, centre `c`) the rank of a point `z` is
`fhPhi c g R z = 2R(R+2)·h(z) + max (R - |z - c|) 0 + [z ∈ int SED/3] + [z ≠ g]`, where
`h(z) = |(g - c) × (z - c)| / (R |z - c| + (g - c)·(z - c))` is `tan` of half the angle at `c`
between `z` and `g`. It is read at the end of the robot's pending move, which changes only at
its *Look*s. A *Look* either gives a trivial move or lowers the rank by at least `1`: a radial
move to `SEC/3` keeps `h` and stops at `SEC/3` or travels at least `δ = 1`; a move along the
chord from `SEC/3` to `g` (only when `g` is reachable, so the chord avoids `c`) reaches `g` or
travels at least `1`, and `h` drops by the fraction travelled (Cauchy-Schwarz), at least
`1/(2R)`. So every robot makes finitely many non-trivial *Look*s; afterwards all robots stand
still, and fairness lets the robot chosen by Procedure Valid and Ready (a robot inside `SED/3`,
or the robot of `RulesOk.finish_reach`) look again and get a non-trivial move: contradiction.

Cleanup #6424: the helper lemmas repeated in the finish-line files (`fr_*`, `fh_*`, `fa_*`, `fb_*` and the
run definitions `finGoal`, `FinHome`, `PendIn`, `FinishRunInvariant`) are stated once in
`AsyncCirclePhaseFinishGeom`, which this file imports; where this docstring speaks of private copies,
the copies are now those shared declarations.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

private lemma fh_goal {n : ℕ} {W : WalkerRule} {Fs : FinishRule} (hR : RulesOk W Fs n)
    {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg)) {t : ℕ}
    (hL : LinkAt W r t) {i : Fin n} (hi : r.posAt t i ∈ intPts (cfgAt r t)) :
    dist (finGoal Fs r t i) (center (cfgAt r t)) = radius (cfgAt r t) / 3 :=
  (fr_anti (ft_radius_pos hL.2.2.1) (fc_sec_ne (ft_radius_pos hL.2.2.1)
    ((hR.finish_corr _ hL.2.1 hL.2.2.1 hL.2.2.2.2.1).2 _ hi))).1

/-- **A *Look* of an internal robot** before every internal robot is home: the new pending end
is its position, or the rank of the pending end drops by at least `1`. -/
private theorem fh_look_drop {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hL : LinkAt W r t)
    (hne : ∀ s ≥ t, ¬ FinHome Fs r t s) {u : ℕ} (hu : t ≤ u) {i : Fin n}
    (hi : r.posAt t i ∈ intPts (cfgAt r t)) (hidle : (r.state u).phase i = .idle)
    (hev : r.ev u = .look i) :
    fr_pending (r.state (u + 1)) i = r.posAt u i ∨
      fhPhi (center (cfgAt r t)) (finGoal Fs r t i) (radius (cfgAt r t) / 3)
          (fr_pending (r.state (u + 1)) i) + 1 ≤
        fhPhi (center (cfgAt r t)) (finGoal Fs r t i) (radius (cfgAt r t) / 3) (r.posAt u i) := by
  classical
  obtain ⟨hcard, hv, hrd, hc, hr, hgs, -, hint, -⟩ :=
    finish_run_safe hn hR hC hT r h0 hI hF hG hL hu (fun w hw _ => hne w hw)
  obtain ⟨hsed, hp0, -, hft, -⟩ := hint i hi
  have hact := fr_active hR r (hI u) hv hrd
    (fun j hj => ⟨(hint j hj).2.2.1, (hint j hj).2.2.2.1⟩) (hne u hu)
  obtain ⟨-, D, hD, τ, hpend⟩ := fh_look hT r u i hidle hev
  have hg := fh_goal hR r hL hi
  have hR0 : 0 < radius (cfgAt r t) / 3 := by
    have := ft_radius_pos hL.2.2.1
    positivity
  rw [hpend]
  rcases fh_choice hgs hact hD with hDp | ⟨h3, hDa⟩ | ⟨h3, -, hreach, hDg⟩
  · left
    rw [hDp]
    exact fh_stop_self _ τ
  · right
    have h3' : dist (r.posAt u i) (center (cfgAt r t)) < radius (cfgAt r t) / 3 := by
      have h := h3
      unfold InInt3 at h
      rwa [hc, hr] at h
    have ha : antiFoot (cfgAt r u) (r.posAt u i) = center (cfgAt r t) +
        (radius (cfgAt r t) / 3 / dist (r.posAt u i) (center (cfgAt r t))) •
          (r.posAt u i - center (cfgAt r t)) := by
      unfold antiFoot
      rw [hc, hr]
    rw [hDa, ha]
    exact fh_radial hR0 hg hp0 h3' (fh_stop _ _ τ)
  · rw [hDg, hft]
    by_cases hpg : r.posAt u i = finGoal Fs r t i
    · left
      rw [← hpg]
      exact fh_stop_self _ τ
    · right
      have hpR : dist (r.posAt u i) (center (cfgAt r t)) = radius (cfgAt r t) / 3 := by
        refine le_antisymm hsed (not_lt.1 ?_)
        intro h
        apply h3
        unfold InInt3
        rwa [hc, hr]
      have hden : 0 < (radius (cfgAt r t) / 3) ^ 2 +
          dot (finGoal Fs r t i - center (cfgAt r t)) (r.posAt u i - center (cfgAt r t)) := by
        by_contra hd
        push Not at hd
        have hG' : ‖finGoal Fs r t i - center (cfgAt r t)‖ = radius (cfgAt r t) / 3 := by
          rw [← dist_eq_norm]
          exact hg
        have hP' : ‖r.posAt u i - center (cfgAt r t)‖ = radius (cfgAt r t) / 3 := by
          rw [← dist_eq_norm]
          exact hpR
        have hcs := fh_cs' (finGoal Fs r t i - center (cfgAt r t))
          (r.posAt u i - center (cfgAt r t))
        rw [hG', hP'] at hcs
        have hsum : ‖(finGoal Fs r t i - center (cfgAt r t)) +
            (r.posAt u i - center (cfgAt r t))‖ ^ 2 = 0 := by
          rw [fh_norm_add_sq, hG', hP']
          nlinarith
        have hz : (finGoal Fs r t i - center (cfgAt r t)) +
            (r.posAt u i - center (cfgAt r t)) = 0 :=
          norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsum)
        obtain ⟨z, hz', hzp⟩ := Finset.exists_mem_ne
          (show 1 < (cfgAt r u).card by rw [hcard]; omega) (r.posAt u i)
        apply hreach ((1 / 2 : ℝ) • r.posAt u i + (1 / 2 : ℝ) • finishTarget Fs (cfgAt r u)
          (r.posAt u i)) ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩ z hz' hzp
        rw [hft, hc]
        have e : (1 / 2 : ℝ) • r.posAt u i + (1 / 2 : ℝ) • finGoal Fs r t i - center (cfgAt r t) =
            (1 / 2 : ℝ) • ((finGoal Fs r t i - center (cfgAt r t)) +
              (r.posAt u i - center (cfgAt r t))) := by module
        rw [e, hz, smul_zero]
        exact SameRay.zero_left _
      exact fh_chord hR0 hg hpR hpg hden (fh_stop _ _ τ)

/-- Lemma 5.3.10, termination: some time `s ≥ t` has every internal robot of `cfgAt r t` at its
finish target `F'(F(x))`. -/
theorem finish_run_home {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (h0 : Function.Injective (r.posAt 0))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    (hG : ¬ UniformCircleFormation.Goal r.posAt) {t : ℕ} (hL : LinkAt W r t) :
    ∃ s ≥ t, FinHome Fs r t s := by
  classical
  by_contra hne'
  have hne : ∀ s ≥ t, ¬ FinHome Fs r t s := fun s hs h => hne' ⟨s, hs, h⟩
  have safe := fun (s : ℕ) (hs : t ≤ s) =>
    finish_run_safe hn hR hC hT r h0 hI hF hG hL hs (fun w hw _ => hne w hw)
  -- every robot makes finitely many non-trivial *Look*s
  have hfin : ∀ i, ∃ T, ∀ u ≥ T, ¬ (r.ev u = .look i ∧ (r.state u).phase i = .idle ∧
      fr_pending (r.state (u + 1)) i ≠ r.posAt u i) := by
    intro i
    rcases fr_partition (fr_mem r t i) with hiE | hiI
    · refine ⟨t, fun u hu hnt => hnt.2.2 ?_⟩
      obtain ⟨-, -, -, -, -, -, hext, -, -⟩ := safe (u + 1) (by omega)
      obtain ⟨hpos, hpend⟩ := hext i hiE
      have hm := (fr_pending_iff r (u + 1) i
        (show r.posAt (u + 1) i ∈ ({r.posAt t i} : Set P) from hpos)).1 hpend
      obtain ⟨-, -, -, -, -, -, hext', -, -⟩ := safe u hu
      rw [Set.mem_singleton_iff.1 hm, (hext' i hiE).1]
    · let v : ℕ → ℝ := fun u => fhPhi (center (cfgAt r t)) (finGoal Fs r t i)
        (radius (cfgAt r t) / 3) (fr_pending (r.state u) i)
      have hstep : ∀ u ≥ t, v (u + 1) ≤ v u ∧
          ((r.ev u = .look i ∧ (r.state u).phase i = .idle ∧
            fr_pending (r.state (u + 1)) i ≠ r.posAt u i) → v (u + 1) + 1 ≤ v u) := by
        intro u hu
        by_cases hfr : r.ev u = .look i ∧ (r.state u).phase i = .idle
        · have hpu := fh_pending_idle r u i hfr.2
          rcases fh_look_drop hn hR hC hT r h0 hI hF hG hL hne hu hiI hfr.2 hfr.1 with h | h
          · have e : v (u + 1) = v u := by simp only [v, h, hpu]
            exact ⟨e.le, fun hnt => (hnt.2.2 h).elim⟩
          · have e : v (u + 1) + 1 ≤ v u := by simp only [v, hpu]; exact h
            exact ⟨by linarith, fun _ => e⟩
        · have heq := (fr_advance r u i hfr).2
          have e : v (u + 1) = v u := by simp only [v, heq]
          exact ⟨e.le, fun hnt => (hfr ⟨hnt.1, hnt.2.1⟩).elim⟩
      have hmono : ∀ u ≥ t, ∀ k, v (u + k) ≤ v u := by
        intro u hu k
        induction k with
        | zero => exact le_rfl
        | succ k ih => exact le_trans (hstep (u + k) (by omega)).1 ih
      have hR0 : 0 < radius (cfgAt r t) / 3 := by
        have := ft_radius_pos hL.2.2.1
        positivity
      have hpos : ∀ u, 0 ≤ v u := fun u => fhPhi_nonneg hR0 (fh_goal hR r hL hiI) _
      by_contra hall
      push Not at hall
      have hdrop : ∀ m : ℕ, ∃ u ≥ t, v u + m ≤ v t := by
        intro m
        induction m with
        | zero => exact ⟨t, le_rfl, by simp⟩
        | succ m ih =>
          obtain ⟨u, hu, hvu⟩ := ih
          obtain ⟨u', hu', hnt⟩ := hall u
          have h1 := (hstep u' (by omega)).2 hnt
          have h2 := hmono u hu (u' - u)
          rw [Nat.add_sub_cancel' hu'] at h2
          exact ⟨u' + 1, by omega, by push_cast; linarith⟩
      obtain ⟨m, hm⟩ := exists_nat_gt (v t)
      obtain ⟨u, -, hu⟩ := hdrop m
      linarith [hpos u]
  choose T hTb using hfin
  have hNT : ∀ u ≥ t + ∑ i, T i, ∀ i, ¬ (r.ev u = .look i ∧ (r.state u).phase i = .idle ∧
      fr_pending (r.state (u + 1)) i ≠ r.posAt u i) := by
    intro u hu i
    apply hTb i u
    have := Finset.single_le_sum (f := T) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  -- after one more *Look* of each robot, nobody moves any more
  have hstable : ∀ k, ∃ ℓ ≥ t + ∑ i, T i, ∀ u ≥ ℓ,
      fr_pending (r.state u) k = r.posAt u k ∧ r.posAt u k = r.posAt ℓ k := by
    intro k
    obtain ⟨ℓ, hℓ, -, hidle⟩ := fh_looks_after r hF k (t + ∑ i, T i)
    refine ⟨ℓ, hℓ, fun u hu => ?_⟩
    induction u, hu using Nat.le_induction with
    | base => exact ⟨fh_pending_idle r ℓ k hidle, rfl⟩
    | succ u hu ih =>
      obtain ⟨hpe, hpo⟩ := ih
      by_cases hfr : r.ev u = .look k ∧ (r.state u).phase k = .idle
      · obtain ⟨hmove, -⟩ := fh_look hT r u k hfr.2 hfr.1
        have h : fr_pending (r.state (u + 1)) k = r.posAt u k := by
          by_contra h
          exact hNT u (by omega) k ⟨hfr.1, hfr.2, h⟩
        exact ⟨h.trans hmove.symm, hmove.trans hpo⟩
      · obtain ⟨hsub, heq⟩ := fr_advance r u k hfr
        have hm := hsub (fr_pos_mem r (u + 1) k)
        rw [fr_path, hpe, segment_same, Set.mem_singleton_iff] at hm
        exact ⟨by rw [heq, hpe, hm], hm.trans hpo⟩
  choose ℓ hℓ hst using hstable
  set Ts := t + ∑ i, T i + ∑ k, ℓ k with hTs
  have hℓTs : ∀ k, ℓ k ≤ Ts := fun k => by
    have := Finset.single_le_sum (f := ℓ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have hconst : ∀ u ≥ Ts, r.posAt u = r.posAt Ts := by
    intro u hu
    funext k
    exact (hst k u (le_trans (hℓTs k) hu)).2.trans (hst k Ts (hℓTs k)).2.symm
  have hcfg : ∀ u ≥ Ts, cfgAt r u = cfgAt r Ts := by
    intro u hu
    unfold cfgAt
    rw [hconst u hu]
  have htTs : t ≤ Ts := by omega
  obtain ⟨hcardS, hvS, hrdS, hcS, hrS, hgsS, hextS, hintS, -⟩ := safe Ts htTs
  have hr := ft_radius_pos hvS
  have hact := fr_active hR r (hI Ts) hvS hrdS
    (fun j hj => ⟨(hintS j hj).2.2.1, (hintS j hj).2.2.2.1⟩) (hne Ts htTs)
  -- the robot that Procedure Valid and Ready moves
  have key : ∃ j, ∀ D ∈ genDest W Fs Cr (cfgAt r Ts) (r.posAt Ts j), D ≠ r.posAt Ts j := by
    by_cases h3 : ∃ y ∈ cfgAt r Ts, InInt3 (cfgAt r Ts) y
    · obtain ⟨y, hy, hyi⟩ := h3
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      refine ⟨j, fun D hD => ?_⟩
      rw [genDest, hgsS] at hD
      have h3' : ∃ y ∈ cfgAt r Ts, InInt3 (cfgAt r Ts) y := ⟨_, hy, hyi⟩
      have hDa : D = antiFoot (cfgAt r Ts) (r.posAt Ts j) := by
        simpa [readyDest, h3', hyi, orStay] using hD
      have hj0 : r.posAt Ts j ≠ center (cfgAt r Ts) := by
        rcases fr_partition (fr_mem r t j) with hjE | hjI
        · exfalso
          have hpos := (hextS j hjE).1
          have hon := (fc_ext_mem hjE).2
          have hr0 := ft_radius_pos hL.2.2.1
          unfold InInt3 at hyi
          unfold OnSEC at hon
          rw [hpos, hcS, hrS, hon] at hyi
          linarith
        · rw [hcS]
          exact (hintS j hjI).2.1
      intro hDe
      rw [hDa] at hDe
      have h := (fr_anti hr hj0).1
      rw [hDe] at h
      unfold OnSEC3 at h
      unfold InInt3 at hyi
      linarith
    · have hoff := hact.resolve_left h3
      obtain ⟨x, hx, hxoff, hxr⟩ := hR.finish_reach _ hcardS hvS hrdS hoff
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (fc_int_mem hx).1
      refine ⟨j, fun D hD => ?_⟩
      rw [genDest, hgsS] at hD
      have hDf : D = finishTarget Fs (cfgAt r Ts) (r.posAt Ts j) := by
        simpa [readyDest, h3, hoff, hx, hxr, orStay] using hD
      intro hDe
      rw [hDf] at hDe
      apply hxoff
      have hF0 := fc_sec_ne hr ((hR.finish_corr _ hcardS hvS hrdS).2 _ hx)
      have ha := (fr_anti hr hF0).2.2
      unfold finishTarget at hDe
      rw [hDe] at ha
      exact ha.symm
  obtain ⟨j, hj⟩ := key
  obtain ⟨ℓ', hℓ', hev, hidle⟩ := fh_looks_after r hF j Ts
  obtain ⟨-, D, hD, τ, hpend⟩ := fh_look hT r ℓ' j hidle hev
  have hc := hconst ℓ' hℓ'
  rw [hcfg ℓ' hℓ', hc] at hD
  apply hNT ℓ' (by omega) j
  refine ⟨hev, hidle, ?_⟩
  rw [hpend, hc]
  exact fh_stop_ne τ (hj D hD)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
