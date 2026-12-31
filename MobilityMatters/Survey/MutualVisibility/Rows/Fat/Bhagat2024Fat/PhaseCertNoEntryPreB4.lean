module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertNoEntryTopB2
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS1B4Seen
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS1Rule

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertNoEntryPreB4 (piece of #3796, `no_entry_s1`)

[Bhagat2024Fat] Lemma 3.1 (two entrants), case S1, pp. 87–88: case S1 before the first ready time, no `off` robot other than the ends sees the branch-4 view.
Consumer: `PhaseCertNoEntry.no_entry_s1` (hub task #3796), which supplies every hypothesis:
the certificate `hP` on the prefix up to the *Look* time `m`, the idle *Look* of `l ∉ {a, b}`
showing `off`, and the entering rule output `hin` (`EntryRuleS1.entry_rule_s1` reduces it to
MarkEntry or EntryRule.Branch4 of the global view).

Plan: a pivot colour before the ready time is on an end more than 8 above Y (`EN`). If some robot e above l has height ≤ Y + 6, LowerSeen.lower_seen gives a seen robot f above l with f ≤ Y + 8, not a pivot: branch 4 fails. Otherwise only the two ends are above l; show l sees both (the pivot end turned pivot only when the other end was not higher in moverS1 and not cand/vmove, hmoveRule; so no end hides the other), hence aboveS has two elements or a non-pivot.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.1, §3.2–3.4 (case S1) | `pre_b4` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertNoEntryPreB4

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

-- Geometry from EntrantsS1B4Partner, isolated from the old global trace dependencies.
theorem partner_sight {k : ℕ} (c : Fin k → P) {l a b : Fin k}
    (habove : c l 1 < c b 1)
    (hdistinct : ∀ m, m ≠ l → m ≠ a → m ≠ b → c m ≠ c l)
    (hlower : ∀ m, m ≠ l → m ≠ a → m ≠ b → c m 1 ≤ c l 1)
    (hside : c a 0 + 1 < min (c l 0) (c b 0) ∨ max (c l 0) (c b 0) + 1 < c a 0) :
    SeesFatBoundary c l b := by
  let q (u : P) : P := !₂[u 0, u 1 + 1]
  have hq (u : P) : q u ∈ Metric.sphere u 1 := by
    rw [Metric.mem_sphere]
    have hd := pc_dist_sq (q u) u
    change dist (q u) u ^ 2 = (u 0 - u 0) ^ 2 + (u 1 + 1 - u 1) ^ 2 at hd
    nlinarith only [hd, dist_nonneg (x := q u) (y := u)]
  refine ⟨q (c l), hq _, q (c b), hq _, ?_⟩
  intro m hml hmb
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro z ⟨hz, hm⟩
  rw [segment_eq_image] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  let z : P := (1 - t) • q (c l) + t • q (c b)
  change z ∈ Metric.closedBall (c m) 1 at hm
  have hz0 : z 0 = (1 - t) * c l 0 + t * c b 0 := rfl
  have hz1 : z 1 = (1 - t) * (c l 1 + 1) + t * (c b 1 + 1) := rfl
  rw [Metric.mem_closedBall] at hm
  have hs : (z 0 - c m 0) ^ 2 + (z 1 - c m 1) ^ 2 ≤ 1 := by
    rw [← pc_dist_sq]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm)
      (show 0 ≤ 1 + dist z (c m) by positivity)]
  by_cases hma : m = a
  · subst m
    rcases hside with hleft | hright
    · have h₁ := hleft.trans_le (min_le_left _ _)
      have h₂ := hleft.trans_le (min_le_right _ _)
      have hmin : c a 0 + 1 < z 0 := by
        rcases le_total (c l 0) (c b 0) with h | h
        · have hprod := mul_nonneg ht.1 (sub_nonneg.mpr h)
          nlinarith only [hz0, h₁, hprod]
        · have hprod := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)
          nlinarith only [hz0, h₂, hprod]
      have hp := mul_pos (show 0 < z 0 - c a 0 - 1 by linarith only [hmin])
        (show 0 < z 0 - c a 0 + 1 by linarith only [hmin])
      nlinarith only [hs, hp, sq_nonneg (z 1 - c a 1)]
    · have h₁ := (max_le_iff.mp (le_refl (max (c l 0) (c b 0)))).1
      have h₂ := (max_le_iff.mp (le_refl (max (c l 0) (c b 0)))).2
      have hmax : z 0 + 1 < c a 0 := by
        rcases le_total (c l 0) (c b 0) with h | h
        · have hp := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)
          nlinarith only [hz0, h₂, hright, hp]
        · have hp := mul_nonneg ht.1 (sub_nonneg.mpr h)
          nlinarith only [hz0, h₁, hright, hp]
      have hp := mul_pos (show 0 < c a 0 - z 0 - 1 by linarith only [hmax])
        (show 0 < c a 0 - z 0 + 1 by linarith only [hmax])
      nlinarith only [hs, hp, sq_nonneg (z 1 - c a 1)]
  · have hmlo := hlower m hml hma hmb
    by_cases ht0 : t = 0
    · rw [ht0, sub_zero, one_mul, zero_mul, add_zero] at hz0 hz1
      have hyeq : c m 1 = c l 1 := by
        by_contra! hne
        have hlt := lt_of_le_of_ne hmlo hne
        have hp := mul_pos (show 0 < z 1 - c m 1 - 1 by linarith only [hz1, hlt])
          (show 0 < z 1 - c m 1 + 1 by linarith only [hz1, hlt])
        nlinarith only [hs, hp, sq_nonneg (z 0 - c m 0)]
      have hxeq : c m 0 = c l 0 := by
        rw [hz0, hz1, hyeq] at hs
        nlinarith only [hs, sq_nonneg (c m 0 - c l 0)]
      apply hdistinct m hml hma hmb
      ext j
      fin_cases j
      · exact hxeq
      · exact hyeq
    · have hp := mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0))
        (sub_pos.mpr habove)
      have hy : c m 1 + 1 < z 1 := by
        nlinarith only [hz1, hmlo, hp]
      have hp := mul_pos (show 0 < z 1 - c m 1 - 1 by linarith only [hy])
        (show 0 < z 1 - c m 1 + 1 by linarith only [hy])
      nlinarith only [hs, hp, sq_nonneg (z 0 - c m 0)]

theorem partner_outside {k : ℕ} (before now : Fin k → P) {l a b : Fin k} (d : ℝ)
    (hla : l ≠ a) (hlb : l ≠ b)
    (hstatic : ∀ m, m ≠ a → m ≠ b → before m = now m)
    (hdistinct : ∀ m, m ≠ l → m ≠ a → m ≠ b → now m ≠ now l)
    (hmax : ∀ m, m ≠ a → m ≠ b → now m 1 ≤ now l 1)
    (hahigh : before l 1 < before a 1)
    (hd : 1 < d)
    (hlen : SeesFatBoundary before a l → |before l 0 - before a 0| + 1 < d)
    (hdir :
      (before a 0 + 1 < before b 0 ∧ before a 0 + 1 < now b 0 ∧
        now a 0 = before a 0 - d) ∨
      (before b 0 + 1 < before a 0 ∧ now b 0 + 1 < before a 0 ∧
        now a 0 = before a 0 + d)) :
    now a 0 + 1 < min (now l 0) (now b 0) ∨
      max (now l 0) (now b 0) + 1 < now a 0 := by
  have hls := hstatic l hla hlb
  have hsee (hside : before b 0 + 1 < min (before l 0) (before a 0) ∨
      max (before l 0) (before a 0) + 1 < before b 0) :
      SeesFatBoundary before a l := by
    obtain ⟨p, hp, q, hq, hs⟩ := partner_sight before (a := b) (b := a) hahigh
      (fun m hml hmb hma => by rw [hstatic m hma hmb, hls]; exact hdistinct m hml hma hmb)
      (fun m _ hmb hma => by rw [hstatic m hma hmb, hls]; exact hmax m hma hmb) hside
    refine ⟨q, hq, p, hp, fun m hma hml => ?_⟩
    rw [segment_symm]
    exact hs m hml hma
  rcases hdir with ⟨hbefore, hnow, hax⟩ | ⟨hbefore, hnow, hax⟩
  · left
    refine lt_min ?_ (by linarith only [hax, hnow, hd])
    by_cases h : before a 0 ≤ before l 0
    · rw [← hls]
      linarith only [hax, h, hd]
    · have hla' := lt_of_not_ge h
      have hs := hsee (Or.inr (by rwa [max_eq_right hla'.le]))
      have hlen' := hlen hs
      rw [abs_of_nonpos (sub_nonpos.mpr hla'.le)] at hlen'
      rw [← hls]
      linarith only [hax, hlen']
  · right
    rw [← lt_sub_iff_add_lt, max_lt_iff]
    refine ⟨?_, by linarith only [hax, hnow, hd]⟩
    by_cases h : before l 0 ≤ before a 0
    · rw [← hls]
      linarith only [hax, h, hd]
    · have hla' := lt_of_not_ge h
      have hs := hsee (Or.inl (by rwa [min_eq_right hla'.le]))
      have hlen' := hlen hs
      rw [abs_of_nonneg (sub_nonneg.mpr hla'.le)] at hlen'
      rw [← hls]
      linarith only [hax, hlen']


/-- Record the Look that determined the last horizontal target. The other
coordinates may change during alignment. -/
def Origin {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (c : Fin k)
    (t : ℕ) (X : ℝ) : Prop :=
  ∃ m ≤ t, (r.state m).phase c = .idle ∧ colAt r m c = cVmove ∧
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (gRule σ (r.posAt m c) (colAt r m c) (viewAt r m c)).2 0 = X

theorem trace_later {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {c : Fin k} {t : ℕ} {X : ℝ} (h : Origin r c t X) : Origin r c (t+1) X := by
  obtain ⟨m,hm,h⟩ := h
  exact ⟨m,by omega,h⟩

def Trace {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (c : Fin k)
    (s : ℕ) : Prop :=
  (colAt r s c = cHmove ∨ colAt r s c = cAmove ∨ colAt r s c = cPivot) →
    ∃ X : ℝ, Origin r c s X ∧
      (∀ y : P, (r.state s).phase c = .moving y → y 0 = X) ∧
      ((∀ y : P, (r.state s).phase c ≠ .moving y) → r.posAt s c 0 = X)

-- Adapt PhaseCertificate.xi_step to keep the originating Look alongside the target.
theorem trace_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (Y e f : ℝ) (he : e = 1 ∨ e = -1) (hf : f = -e) (c o : Fin k) (hco : c ≠ o)
    (hExc : Ext inst Y e c) (hExo : Ext inst Y f o) (htop : ∀ i, inst.start i 1 ≤ Y)
    (T : ℕ) (hG : ∀ u ≤ T, G inst r Y c o u) (hInv : ∀ u ≤ T, Inv r u)
    (hnr : ∀ u < T, ¬ ReadyS1 r u) (s : ℕ) (hs : s + 1 ≤ T)
    (ih : ∀ u ≤ s, XA r e c u ∧ Trace r c u ∧ XA r f o u) :
    XA r e c (s + 1) ∧ Trace r c (s + 1) := by
  subst hf
  obtain ⟨hA, hB, hAo⟩ := ih s le_rfl
  have hstep := xa_step r hA
  have hostep := xa_step r hAo
  have hA1 : 0 ≤ e * (r.posAt (s + 1) c 0 - inst.start c 0) := by have := hA.1; nlinarith
  have hAo1 : 0 ≤ -e * (r.posAt (s + 1) o 0 - inst.start o 0) := by have := hAo.1; nlinarith
  rcases si_cases (r.state s) (r.adv s) (r.ev s) c (r.state (s + 1)) rfl with
      ⟨hc1, hp1⟩ | ⟨-, hidle, hc1, hp1⟩ | ⟨hev, a, cf, hph0, hc1, hp1⟩ |
        ⟨y, q, hev, hph0, hon, hc1, hp1⟩ | ⟨y, hev, hph0, hc1, hp1⟩
  · -- nothing happens to `c`
    have e1 : r.posAt (s + 1) c = r.posAt s c := congrArg (fun x => x.1.1) hc1
    have ec : colAt r (s + 1) c = colAt r s c := congrArg (fun x => x.1.2) hc1
    refine ⟨⟨hA1, fun y hy => ?_⟩, fun hc => ?_⟩
    · rw [e1]; exact hA.2 y (by rw [← hp1]; exact hy)
    · rw [ec] at hc
      obtain ⟨X, hX, hm, hn⟩ := hB hc
      refine ⟨X, trace_later hX, fun y hy => hm y (by rw [← hp1]; exact hy), fun h => ?_⟩
      rw [e1]; exact hn (fun y => by rw [← hp1]; exact h y)
  · -- *Look*
    have e1 : r.posAt (s + 1) c = r.posAt s c := congrArg (fun x => x.1.1) hc1
    have ec : colAt r (s + 1) c = colAt r s c := congrArg (fun x => x.1.2) hc1
    refine ⟨⟨hA1, fun y hy => by rw [hp1] at hy; cases hy⟩, fun hc => ?_⟩
    rw [ec] at hc
    obtain ⟨X, hX, -, hn⟩ := hB hc
    refine ⟨X, trace_later hX, fun y hy => (by rw [hp1] at hy; cases hy), fun _ => ?_⟩
    rw [e1]; exact hn (fun y hy => by rw [hidle] at hy; cases hy)
  · -- *Compute* on a snapshot of time `m`
    have e1 : r.posAt (s + 1) c = r.posAt s c := hc1
    obtain ⟨hcfp, σ, hσ, hcol1, hph1⟩ := Bridge.compute_gRule inst r d hadm s c a cf hev hph0
    obtain ⟨m, hms, -, hidle, -, rfl, hcolm, -⟩ :=
      snap_prefix r (fun _ => True) s c a cf (fun _ _ => trivial) hph0
    have hmT : m < T := by omega
    obtain ⟨hAm, -, hAom⟩ := ih m (by omega)
    obtain ⟨hin, hpY, hend, hno, hsepm, hwit⟩ := look_facts inst r Y e c o hco hExc hExo htop m
      (hG m (by omega)) (hInv m (by omega)) (hnr m hmT) hAm hAom
    have hp : r.posAt m c = r.posAt s c := hcfp
    have hph1' : (r.state (s + 1)).phase c =
        .moving (gRule σ (r.posAt m c) (colAt r m c) (viewAt r m c)).2 := hph1
    have hout : colAt r (s + 1) c =
        (bRule (flipX σ (r.posAt m c)) (colAt r m c) (flipO σ (viewAt r m c))).1 := hcol1
    have hdir : 0 ≤ e * ((gRule σ (r.posAt m c) (colAt r m c) (viewAt r m c)).2 0 -
        r.posAt m c 0) := g_end_dir hσ he hend hpY hin (hno σ) (fun hv => hwit hidle hv)
    refine ⟨⟨hA1, fun y' hy' => ?_⟩, fun hc => ?_⟩
    · rw [hph1'] at hy'; cases hy'
      rw [e1, ← hp]; exact hdir
    · by_cases hprev : colAt r m c = cHmove ∨ colAt r m c = cAmove ∨ colAt r m c = cPivot
      · obtain ⟨X, hX, -, hn⟩ := hB (by rw [hcolm]; exact hprev)
        have hpX : r.posAt s c 0 = X := hn (fun y hy => by rw [hph0] at hy; cases hy)
        refine ⟨X, trace_later hX, fun y' hy' => ?_, fun h => absurd hph1' (h _)⟩
        rw [hph1'] at hy'; cases hy'
        rw [g_x_fixed hσ _ _ _ hprev, hp, hpX]
      · have hv : colAt r m c = cVmove := by
          rcases hend with h | h | h | h | h | h
          · have := off_cand_out (flipX σ (r.posAt m c)) (colAt r m c) (flipO σ (viewAt r m c))
              (Or.inl h) (hno σ)
            rw [hout] at hc
            rcases hc with h' | h' | h'
            exacts [(this.1 h').elim, (this.2.1 h').elim, (this.2.2 h').elim]
          · have := off_cand_out (flipX σ (r.posAt m c)) (colAt r m c) (flipO σ (viewAt r m c))
              (Or.inr h) (hno σ)
            rw [hout] at hc
            rcases hc with h' | h' | h'
            exacts [(this.1 h').elim, (this.2.1 h').elim, (this.2.2 h').elim]
          · exact h
          · exact absurd (Or.inl h) hprev
          · exact absurd (Or.inr (Or.inl h)) hprev
          · exact absurd (Or.inr (Or.inr h)) hprev
        refine ⟨(gRule σ (r.posAt m c) (colAt r m c) (viewAt r m c)).2 0, ?_,
          fun y' hy' => ?_, fun h => absurd hph1' (h _)⟩
        · exact ⟨m,by omega,hidle,hv,σ,hσ,rfl⟩
        · rw [hph1'] at hy'; cases hy'; rfl
  · -- *progress*
    change P at y
    have e1 : r.posAt (s + 1) c = q := hc1
    have ec : colAt r (s + 1) c = colAt r s c :=
      col_keep r s c (by rw [hev]; intro h; cases h)
    refine ⟨⟨hA1, fun y' hy' => ?_⟩, fun hc => ?_⟩
    · rw [hp1] at hy'; cases hy'
      have hseg : q ∈ segment ℝ (r.posAt s c) y := hon
      obtain ⟨u, v, hu, hv, huv, rfl⟩ := hseg
      rw [e1]
      change 0 ≤ e * (y 0 - (u * r.posAt s c 0 + v * y 0))
      have hy := hA.2 y hph0
      have hq : e * (y 0 - (u * r.posAt s c 0 + v * y 0)) = u * (e * (y 0 - r.posAt s c 0)) := by
        rw [show v = 1 - u by linarith]; ring
      rw [hq]; exact mul_nonneg hu hy
    · rw [ec] at hc
      obtain ⟨X, hX, hm, -⟩ := hB hc
      refine ⟨X, trace_later hX, fun y' hy' => ?_, fun h => absurd hp1 (h y)⟩
      rw [hp1] at hy'; cases hy'; exact hm y hph0
  · -- *arrive*
    change P at y
    have e1 : r.posAt (s + 1) c = y := hc1
    have ec : colAt r (s + 1) c = colAt r s c :=
      col_keep r s c (by rw [hev]; intro h; cases h)
    refine ⟨⟨hA1, fun y' hy' => by rw [hp1] at hy'; cases hy'⟩, fun hc => ?_⟩
    rw [ec] at hc
    obtain ⟨X, hX, hm, -⟩ := hB hc
    refine ⟨X, trace_later hX, fun y' hy' => (by rw [hp1] at hy'; cases hy'), fun _ => ?_⟩
    rw [e1]; exact hm y hph0


noncomputable def reach (p : P) (O : Finset (P × Col)) : ℝ :=
  8 * ((oth p O).card : ℝ) * (⌈farD p O + (p 1 - hl2Y p O)⌉₊ : ℝ)

theorem reach_bound (p : P) (O : Finset (P × Col)) (x : P × Col)
    (hx : x ∈ oth p O) (hs : 2 ≤ dist x.1 p) : |x.1 0 - p 0| + 1 < reach p O := by
  have hle : hl2Y p O ≤ p 1 := by
    unfold hl2Y
    split
    · exact Finset.sup'_le _ _ (fun v hv => (Finset.mem_filter.mp hv).2.le)
    · exact le_rfl
  have hf : dist x.1 p ≤ farD p O := by
    unfold farD
    rw [dite_eq_left (show (oth p O).Nonempty from ⟨x,hx⟩)]
    exact Finset.le_sup' (fun v : P × Col => dist v.1 p) hx
  have hn : (1 : ℝ) ≤ ((oth p O).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (show (oth p O).Nonempty from ⟨x,hx⟩)
  have hc := Nat.le_ceil (farD p O + (p 1 - hl2Y p O))
  have hm : 8 * dist x.1 p ≤ reach p O := by
    unfold reach
    exact mul_le_mul (by linarith) (by linarith) (dist_nonneg) (by positivity)
  linarith [pc_abs_x x.1 p]

theorem move_length {σ e Y : ℝ} (hσ : σ = 1 ∨ σ = -1) (he : e = 1 ∨ e = -1)
    {p : P} {O : Finset (P × Col)} (hin : Inward e Y p O) (hw : Witness Y p O)
    (sep : ∀ x ∈ oth p O, 2 ≤ dist x.1 p) :
    ∃ D : ℝ, 1 < D ∧ (gRule σ p cVmove O).2 0 = p 0 + e * D ∧
      ∀ x ∈ oth p O, |x.1 0 - p 0| + 1 < D := by
  have se : σ * e = 1 ∨ σ * e = -1 := by
    rcases hσ with rfl|rfl <;> rcases he with rfl|rfl <;> norm_num
  let D := reach (flipX σ p) (flipO σ O)
  have bound (x : P × Col) (hx : x ∈ oth p O) : |x.1 0 - p 0| + 1 < D := by
    have h := reach_bound _ _ _ (oth_flip' hσ hx) (by rw [flip_dist hσ]; exact sep x hx)
    simp only [flip_apply0, ← mul_sub, abs_mul] at h
    have ha : |σ| = 1 := by rcases hσ with rfl|rfl <;> simp
    rw [ha,one_mul] at h
    exact h
  refine ⟨D,?_,?_,bound⟩
  · obtain ⟨x,hx,_⟩ := hw
    linarith [bound x hx,abs_nonneg (x.1 0 - p 0)]
  · rw [gRule_eq,vmove_out,flip_apply0,hDest_x,
      hSide_inward se (inward_flip hσ hin) (witness_flip hσ hw),flip_apply0]
    change σ * (σ * p 0 + σ * e * D) = _
    rcases hσ with h|h <;> rw [h] <;> ring

theorem outside_observer {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (Y e : ℝ) (he : e = 1 ∨ e = -1) (c o : Fin k) (hco : c ≠ o)
    (hc : Ext inst Y e c) (ho : Ext inst Y (-e) o) (top : ∀ i, inst.start i 1 ≤ Y)
    (T : ℕ) (hg : ∀ u ≤ T, G inst r Y c o u) (inv : ∀ u ≤ T, Inv r u)
    (hn : ∀ u ≤ T, ¬ ReadyS1 r u)
    (xa : ∀ u ≤ T, XA r e c u) (xb : ∀ u ≤ T, XA r (-e) o u)
    (gap : 2 ≤ e * (inst.start c 0 - inst.start o 0))
    (l : Fin k) (lc : l ≠ c) (lo : l ≠ o)
    (maximal : ∀ j, j ≠ c → j ≠ o → r.posAt T j 1 ≤ r.posAt T l 1)
    (hpiv : colAt r T c = cPivot) :
    r.posAt T c 0 + 1 < min (r.posAt T l 0) (r.posAt T o 0) ∨
      max (r.posAt T l 0) (r.posAt T o 0) + 1 < r.posAt T c 0 := by
  have tr : ∀ s ≤ T, Trace r c s := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro hs
      cases s with
      | zero =>
        intro h
        rw [col_zero inst r d hadm c] at h
        rcases h with h|h|h <;> exact absurd h (by decide)
      | succ s =>
        exact (trace_step inst r d hadm Y e (-e) he rfl c o hco hc ho top T hg inv
          (fun u hu => hn u hu.le) s hs (fun u hu =>
            ⟨xa u (by omega),ih u (by omega) (by omega),xb u (by omega)⟩)).2
  obtain ⟨X,⟨m,hm,hidle,hv,σ,hσ,hx⟩,moving,still⟩ := tr T le_rfl (.inr (.inr hpiv))
  have hpX : r.posAt T c 0 = X := by
    by_cases hmv : ∃ y, (r.state T).phase c = .moving y
    · obtain ⟨y,hy⟩ := hmv
      rw [← piv_pending inst r d hadm T c y hpiv hy]
      exact moving y hy
    · push Not at hmv
      exact still hmv
  obtain ⟨hin,_,_,_,sep,hw⟩ := look_facts inst r Y e c o hco hc ho top m
    (hg m hm) (inv m hm) (hn m hm) (xa m hm) (xb m hm)
  obtain ⟨D,hd,heq,hlen⟩ := move_length hσ he hin (hw hidle hv) sep
  rw [hv,heq] at hx
  have high : Y + 8 < r.posAt m c 1 := by
    rcases (hg m hm c).2 (.inl rfl) with ⟨h|h,_⟩|⟨_,_,_,h⟩|⟨_,h,_⟩
    · rw [hv] at h; exact absurd h (by decide)
    · rw [hv] at h; exact absurd h (by decide)
    · rcases h with ⟨y,hy,_⟩|⟨_,hh⟩
      · rw [hidle] at hy; cases hy
      · exact hh
    · exact h
  refine partner_outside (r.posAt m) (r.posAt T) D lc lo ?_ ?_ maximal ?_ hd ?_ ?_
  · intro j jc jo; rw [g_unmoved (hg m hm) j jc jo,g_unmoved (hg T le_rfl) j jc jo]
  · intro j jl _ _ eq
    have h := sep_of_inv r T (inv T le_rfl) j l jl
    rw [eq,dist_self] at h; norm_num at h
  · rw [g_unmoved (hg m hm) l lc lo]; linarith [top l]
  · intro hs
    exact hlen _ (PhaseCertificate.view_oth r m c l lc hs (sep_of_inv r m (inv m hm) l c lc))
  · have h1 := (xa m hm).1
    have h2 := (xb m hm).1
    have h3 := (xb T le_rfl).1
    rcases he with rfl|rfl
    · right; exact ⟨by linarith,by linarith,by linarith⟩
    · left; exact ⟨by linarith,by linarith,by linarith⟩

theorem low_prefix {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {Y : ℝ} {a b : Fin k} {T : ℕ} (hg : ∀ u ≤ T, G inst r Y a b u)
    (ha : inst.start a 1 = Y) (hlow : r.posAt T a 1 ≤ Y) :
    ∀ s ≤ T, r.posAt s a 1 ≤ Y := by
  intro s hs
  induction hs using Nat.decreasingInduction with
  | self => exact hlow
  | of_succ s hs ih =>
    by_contra! high
    have target (y : P) (hy : (r.state s).phase a = .moving y) : Y < y 1 := by
      rcases (hg s hs.le a).2 (.inl rfl) with ⟨_,h,_⟩ | ⟨_,_,_,h⟩ | ⟨_,_,h⟩
      · rw [h,ha] at high; exact (lt_irrefl _ high).elim
      · rcases h with ⟨z,hz,hz'⟩|⟨h,_⟩
        · rw [hy] at hz; cases hz; linarith
        · exact absurd hy (h y)
      · linarith [h y hy]
    rcases si_cases (r.state s) (r.adv s) (r.ev s) a (r.state (s+1)) rfl with
        ⟨hc,_⟩ | ⟨_,_,hc,_⟩ | ⟨_,_,_,_,hc,_⟩ | ⟨y,q,_,hy,hseg,hc,_⟩ | ⟨y,_,hy,hc,_⟩
    · exact high.not_ge (by rw [← show r.posAt (s+1) a = r.posAt s a from congrArg (fun x => x.1.1) hc]; exact ih)
    · exact high.not_ge (by rw [← show r.posAt (s+1) a = r.posAt s a from congrArg (fun x => x.1.1) hc]; exact ih)
    · exact high.not_ge (by rw [← show r.posAt (s+1) a = r.posAt s a from hc]; exact ih)
    · change P at y q
      have he : r.posAt (s+1) a = q := hc
      rw [he] at ih
      have hq : q ∈ segment ℝ (r.posAt s a) y := hseg
      rw [segment_eq_image'] at hq
      obtain ⟨t,ht,rfl⟩ := hq
      change r.posAt s a 1 + t * (y 1 - r.posAt s a 1) ≤ Y at ih
      rcases le_total (r.posAt s a 1) (y 1) with h|h
      · nlinarith [ht.1]
      · nlinarith [ht.2,target y hy]
    · exact (target y hy).not_ge (by rw [← show r.posAt (s+1) a = y from hc]; exact ih)

open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertNoEntryTopB2 in
theorem no_lone_pivot {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    {Y : ℝ} {a b : Fin k} {m : ℕ} (top : ∀ i, inst.start i 1 ≤ Y)
    (hg : ∀ s ≤ m, G inst r Y a b s) (hn : ∀ s ≤ m, ¬ ReadyS1 r s)
    (sep : ∀ s ≤ m, ∀ x y, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y))
    {l n : Fin k} (la : l ≠ a) (lb : l ≠ b) (na : n ≠ a) (nb : n ≠ b)
    (hl : inst.start l 1 = Y) (ho : colAt r m l = cOff) (hnY : inst.start n 1 = Y)
    (line : ∀ s ≤ m, r.posAt s a = inst.start a →
      (r.posAt s n,colAt r s n) ∈ lineS (r.posAt s a) (viewAt r s a))
    (hb : inst.start b 1 = Y) (low : r.posAt m b 1 ≤ Y) : colAt r m a ≠ cPivot := by
  have off := off_before d hadm top hg hn l la lb ho
  have bl := low_prefix (fun u hu => g_swap (hg u hu)) hb low
  have H : ∀ t ≤ m, Guard (colAt r t a) (colAt r t n) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      cases t with
      | zero => rw [col_zero inst r d hadm a]; exact .inl (.inl rfl)
      | succ t =>
        refine guard_next d hadm top hg hn (.inl rfl) na nb ht
          (fun s hs => ih s (by omega) (by omega)) ?_
          (fun s hs h => line s (by omega) (ground_pos ((hg s (by omega) a).2 (.inl rfl)) h)) ?_
        · intro s hs j
          by_cases ja : j = a
          · subst j; exact guard_np (ih s (by omega) (by omega))
          by_cases jb : j = b
          · subst j
            rcases (hg s (by omega) b).2 (.inr rfl) with ⟨h|h,_⟩|⟨h,_⟩|⟨_,h,_⟩
            all_goals first | (rw [h]; decide) | linarith [bl s (by omega)]
          rcases ((hg s (by omega) j).1 ja jb).1 with h|h <;> rw [h] <;> decide
        · intro s hs hh hm σ hσ
          have gs := hg s (by omega)
          have high : Y < r.posAt s a 1 := by
            rcases (gs a).2 (.inl rfl) with ⟨h|h,_⟩|⟨h,_⟩|⟨_,h,_⟩
            all_goals first | (rw [hh] at h; exact absurd h (by decide)) | linarith
          refine mid_wait (l := l) (n := n) (sep s (by omega)) high ?_
            (by rw [g_unmoved gs l la lb,hl]) (by rw [g_unmoved gs n na nb,hnY])
            (off s (by omega)) hm hσ
          intro w hw
          by_cases he : w = b
          · subst w; exact bl s (by omega)
          rw [g_unmoved gs w hw he]
          exact top w
  intro hp
  have np := guard_np (H m le_rfl)
  rw [hp] at np
  exact np (by decide)

/-- Case S1 before the first ready time, no `off` robot other than the ends sees the branch-4 view. -/
theorem pre_b4
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (Y : ℝ) (a b : Fin k) (hS : S1Config inst Y a b) (m : ℕ)
    (hP : ∀ s ≤ m, Inv r s ∧ PhaseQ (G inst r Y a b) r a b s)
    (l : Fin k) (hla : l ≠ a) (hlb : l ≠ b) (hev : r.ev m = .look l)
    (hidle : (r.state m).phase l = .idle) (hoff : colAt r m l = cOff)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hin : (gRule σ (r.posAt m l) cOff (viewAt r m l)).1 ∈ candFam ∪ pivFam)
    (hG : ∀ s ≤ m, G inst r Y a b s) (hnr : ∀ s ≤ m, ¬ ReadyS1 r s)
    :
    ¬ EntryRule.Branch4 (r.posAt m l) (viewAt r m l) := by
  intro branch
  obtain ⟨top,hab,hYa,hYb,hext⟩ := hS
  have cfg : S1Config inst Y a b := ⟨top,hab,hYa,hYb,hext⟩
  have hExa : Ext inst Y (-1) a := ⟨hYa, fun l hl hla => by
    have h1 := (hext l hl).1
    have hne : inst.start l 0 ≠ inst.start a 0 :=
      fun he => hla (hinj (PhaseCertificate.point_ext he (hl.trans hYa.symm)))
    have := lt_of_le_of_ne h1 (Ne.symm hne)
    linarith⟩
  have hExb : Ext inst Y 1 b := ⟨hYb, fun l hl hlb => by
    have h1 := (hext l hl).2
    have hne : inst.start l 0 ≠ inst.start b 0 :=
      fun he => hlb (hinj (PhaseCertificate.point_ext he (hl.trans hYb.symm)))
    have := lt_of_le_of_ne h1 hne
    linarith⟩
  have sep := sep_prefix r _ m hP
  have xi := xi_all inst r d hadm Y top a b hab hExa hExb m
    (fun s hs => ⟨(hP s hs).1,hG s hs⟩) (fun s hs => hnr s hs.le) m le_rfl
  have sight (s : ℕ) (hs : s ≤ m) (i j : Fin k) (adj : PhaseCertNoEntryTopB2.Adj inst Y i j) :=
    PhaseCertNoEntryTopB2.adj_seen cfg (hG s hs) (xi s hs).1.1 (xi s hs).2.1 hfat (sep s hs) adj
  have gm := hG m le_rfl
  have pl := g_unmoved gm l hla hlb
  have inv := fun s hs => (hP s hs).1
  have ab := PhaseCertNoEntryTopB2.start_gap (hfat a b hab) (hYa.trans hYb.symm) (hext b hYb).1
  have distinct (j i : Fin k) (ne : j ≠ i) : r.posAt m j ≠ r.posAt m i := by
    intro he
    have h := sep m le_rfl j i ne
    rw [he,dist_self] at h; norm_num at h
  have visible (j : Fin k) (hj : r.posAt m l 1 < r.posAt m j 1)
      (hs : SeesFatBoundary (r.posAt m) l j) :
      (r.posAt m j,colAt r m j) ∈ aboveS (r.posAt m l) (viewAt r m l) := by
    have ne : j ≠ l := by rintro rfl; exact lt_irrefl _ hj
    exact Finset.mem_filter.mpr ⟨PhaseCertificate.view_oth r m l j ne hs (sep m le_rfl j l ne),hj⟩
  have pivot (j : Fin k) (hp : colAt r m j = cPivot) :
      (j = a ∨ j = b) ∧ Y + 8 < r.posAt m j 1 := by
    by_cases he : j = a ∨ j = b
    · refine ⟨he,?_⟩
      rcases (gm j).2 he with ⟨h|h,_⟩ | ⟨h,_⟩ | ⟨_,h,_⟩
      all_goals first | (rw [hp] at h; exact absurd h (by decide)) | exact h
    push Not at he
    rcases ((gm j).1 he.1 he.2).1 with h|h <;> rw [hp] at h <;> exact absurd h (by decide)
  have maximal (j : Fin k) (ja : j ≠ a) (jb : j ≠ b) : r.posAt m j 1 ≤ r.posAt m l 1 := by
    by_contra! higher
    obtain ⟨f,_,hf,hbound,hs⟩ := LowerSeen.lower_seen _ (sep m le_rfl) l j higher
    have high := (pivot f (branch.2.1 _ (visible f hf hs))).2
    rw [g_unmoved gm j ja jb] at hbound
    linarith [top j]
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp branch.1
  have hz' : z ∈ aboveS (r.posAt m l) (viewAt r m l) := by rw [hz]; simp
  have hzcol := branch.2.1 z hz'
  obtain ⟨i,_,he⟩ := PhaseCertificate.oth_view (Finset.mem_filter.mp hz').1
  subst z
  change colAt r m i = cPivot at hzcol
  have other (j : Fin k) (ji : j ≠ i) (up : r.posAt m l 1 < r.posAt m j 1)
      (hs : SeesFatBoundary (r.posAt m) l j) : False := by
    have hv := visible j up hs
    rw [hz,Finset.mem_singleton] at hv
    exact distinct j i ji (congrArg Prod.fst hv)
  rcases (pivot i hzcol).1 with ia|ib
  · subst i
    have up : r.posAt m l 1 < r.posAt m b 1 := by
      by_contra! le
      rw [pl] at le
      have low := le.trans (top l)
      have hb : r.posAt m b = inst.start b := (g_hpos gm b).resolve_right (not_lt.mpr low)
      rw [hb,hYb] at le
      have hl := le_antisymm (top l) le
      have al := hExa.2 l hl hla
      have bl := hExb.2 l hl hlb
      obtain ⟨n,an,_,hn⟩ := PhaseCertNoEntryTopB2.near_side (inst := inst) (l := a) (w := l)
        hYa hl 1 (.inl rfl) (by linarith)
      have na := an.2.2.1.symm
      have nb : n ≠ b := by intro he; rw [he] at hn; linarith
      exact no_lone_pivot d hadm top hG hnr sep hla hlb na nb hl hoff an.2.1
        (fun s hs h => sight s hs a n an h (g_unmoved (hG s hs) n na nb)) hYb low hzcol
    have side := outside_observer inst r d hadm Y (-1) (.inr rfl) a b hab hExa
      (by simpa using hExb) top m hG inv hnr (fun s hs => (xi s hs).1.1)
      (fun s hs => by simpa using (xi s hs).2.1) (by linarith) l hla hlb maximal hzcol
    exact other b hab.symm up (partner_sight _ (a := a) up
      (fun j jl _ _ => distinct j l jl) (fun j _ ja jb => maximal j ja jb) side)
  · subst i
    have up : r.posAt m l 1 < r.posAt m a 1 := by
      by_contra! le
      rw [pl] at le
      have low := le.trans (top l)
      have ha : r.posAt m a = inst.start a := (g_hpos gm a).resolve_right (not_lt.mpr low)
      rw [ha,hYa] at le
      have hl := le_antisymm (top l) le
      have al := hExa.2 l hl hla
      have bl := hExb.2 l hl hlb
      obtain ⟨n,bn,_,hn⟩ := PhaseCertNoEntryTopB2.near_side (inst := inst) (l := b) (w := l)
        hYb hl (-1) (.inr rfl) (by linarith)
      have nb := bn.2.2.1.symm
      have na : n ≠ a := by intro he; rw [he] at hn; linarith
      exact no_lone_pivot d hadm top (fun s hs => g_swap (hG s hs)) hnr sep hlb hla nb na hl hoff bn.2.1
        (fun s hs h => sight s hs b n bn h (g_unmoved (hG s hs) n na nb)) hYa low hzcol
    have side := outside_observer inst r d hadm Y 1 (.inl rfl) b a hab.symm hExb hExa
      top m (fun s hs => g_swap (hG s hs)) inv hnr (fun s hs => (xi s hs).2.1)
      (fun s hs => (xi s hs).1.1) (by linarith) l hlb hla (fun j jb ja => maximal j ja jb) hzcol
    exact other a hab up (partner_sight _ (a := b) up
      (fun j jl _ _ => distinct j l jl) (fun j _ jb ja => maximal j ja jb) side)


end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertNoEntryPreB4
