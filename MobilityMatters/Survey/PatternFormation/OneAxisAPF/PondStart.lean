module

public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PondMatched

@[expose] public section

/-!
# The first move of a mirror-symmetric start of the serialised one-axis rule

Hub task 6952: obligation 10 (`StartObl`) of the design in `PondDesign.lean` (hub task 6924).  The
rule and its invariant are **our own (repaired) program in the spirit of Algorithm Pond**
([Flocchini2008Arbitrary] §5.2, pp. 425-434), *not* the printed one; the first move replaces the
printed `GetUnbalanced` (p. 425).

**Proof.**  A configuration `S` of distinct positions that is not good is mirror-symmetric in its
middle axis `x = a` (`kap = 0`).  The number of robots is odd, so a robot stands on the axis; let `m`
be the topmost one and `X` the others.  Only `m` moves, to its local East, for both East bits.
* Class 0.  The heights are distinct, so all robots are on the axis; `m` is the top robot and moves
  horizontally to its place.  The heights do not change, and the side of `m` fixes the frame.
* Otherwise `S` has no anchor, no leaving robot and no unpaired top robot, so its class is 4.
  * The top row of `X` is off the axis (`Pod.Bsym`): the target is `qPt`.  At every interior point of
    the leg `m` is the leaving robot of class 2, with the same target.
  * If not, `m` is strictly above `X`, and the target is `upPt`.  At every interior point `m` is the
    only top robot, off the middle axis of the new configuration, so the class is 3 with the same
    target.  It is not an anchor before the end of the leg, because the anchored region is a half-plane
    with the target on its boundary and the start outside.  It is not leaving: that needs the same
    middle axis and `Pod.Bsym`.  The heights match only if `m` has the height `yUp`; before the end
    this means that the leg is horizontal, and then `S` was in class 0 already.

| source | Lean name | status |
|---|---|---|
| own: `kap` is `0` exactly for mirror-symmetric sets | `kap_eq_zero_iff` | PROVED |
| own: a symmetric set of odd size has a topmost robot on the axis | `start_exists_brk` | PROVED (hypotheses: `Odd S.card`, symmetry) |
| own: the rule on a symmetric start outside class 0 | `start_move` | PROVED (hypotheses: `kap = 0`, at least 3 robots, `IsBrk S m`) |
| own: the leg to `qPt` | `start_leg_leave` | PROVED (hypotheses: `m` on the axis, `Bsym` of the others) |
| own: the leg to `upPt` | `start_leg_up` | PROVED (hypotheses: symmetry, `IsBrk S m`, no `Bsym`, `0 < ratY G (G.card - 2) < 1`, not class 0) |
| own: the first move in class 0 | `start_matched` | PROVED (hypotheses: `IsMatch`, all robots on one vertical line, `F.Nodup`, `IsNF F (nf F)`) |
| own: obligation 10 of hub task 6924 | `startObl` | PROVED (no hypothesis; `StartObl` itself assumes `F.Nodup`, `IsNF F (nf F)`, `3 ≤ n`, `Odd n`, `F.card = n`, `c` injective, `¬ pondGood c`) |

No survey row is booked by this file.

**Import closure**: 66 files (`PondDesign.lean` alone is 62; up to 66 allowed by the brief of hub
task 6952).
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open Classical MobilityMatters.Plane

namespace PondDesign

open Pod

private theorem start_pt0 (x y : ℝ) : pt x y 0 = x := Pod.pt_apply0 x y

private theorem start_pt1 (x y : ℝ) : pt x y 1 = y := Pod.pt_apply1 x y

/-! ## Symmetric sets -/

/-- `kap` is `0` exactly if the set is mirror-symmetric. -/
theorem kap_eq_zero_iff {a : ℝ} {X : Finset P} : kap a X = 0 ↔ ∀ u ∈ X, mir a u ∈ X := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨v, hv, hm⟩ := hc
    obtain ⟨w, hw, hwmax⟩ := (X.filter (fun p => mir a p ∉ X)).exists_max_image (fun p => p 1)
      ⟨v, Finset.mem_filter.mpr ⟨hv, hm⟩⟩
    obtain ⟨u, hu, humax⟩ := ((X.filter (fun p => mir a p ∉ X)).filter
      (fun p => p 1 = w 1)).exists_max_image (fun p => |p 0 - a|)
      ⟨w, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
    obtain ⟨huF, huy⟩ := Finset.mem_filter.mp hu
    obtain ⟨huX, hum⟩ := Finset.mem_filter.mp huF
    have hK : ∃ u, IsKap a X u := by
      refine ⟨u, huX, hum, fun p hp hpm => ?_⟩
      have hpF : p ∈ X.filter (fun p => mir a p ∉ X) := Finset.mem_filter.mpr ⟨hp, hpm⟩
      rcases lt_or_eq_of_le (hwmax p hpF) with hlt | heq
      · exact Or.inl (hlt.trans_eq huy.symm)
      · exact Or.inr ⟨heq.trans huy.symm, humax p (Finset.mem_filter.mpr ⟨hpF, heq⟩)⟩
    unfold kap at h
    rw [dite_eq_left hK] at h
    split_ifs at h <;> norm_num at h
  · intro h
    unfold kap
    exact dite_eq_right fun ⟨u, hu⟩ => hu.2.1 (h u hu.1)

private theorem start_kap_ne {a : ℝ} {X : Finset P} {v : P} (hv : v ∈ X) (hm : mir a v ∉ X) :
    kap a X ≠ 0 := fun h => hm (kap_eq_zero_iff.mp h v hv)

private theorem start_mir_mir (a : ℝ) (v : P) : mir a (mir a v) = v :=
  P_ext (by rw [ps_mir0, ps_mir0]; ring) (by rw [ps_mir1, ps_mir1])

private theorem start_axis_of_mir {a : ℝ} {v : P} (h : mir a v = v) : v 0 = a := by
  have := congrArg (fun z : P => z 0) h
  simp only [ps_mir0] at this
  linarith

/-- A mirror-symmetric set with an odd number of robots has a topmost robot on its middle axis. -/
theorem start_exists_brk {S : Finset P} (hodd : Odd S.card) (hs : ∀ u ∈ S, mir (ax S) u ∈ S) :
    ∃ m, IsBrk S m := by
  have hlr : lam S = rho S := by
    unfold lam rho
    refine Finset.card_bij (fun p _ => mir (ax S) p) ?_ ?_ ?_
    · intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hs p h1, by rw [ps_mir0]; linarith⟩
    · intro p _ q _ h
      rw [← start_mir_mir (ax S) p, h, start_mir_mir]
    · intro q hq
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨mir (ax S) q, Finset.mem_filter.mpr ⟨hs q h1, by rw [ps_mir0]; linarith⟩,
        start_mir_mir _ _⟩
  have hne : (S.filter (fun p => p 0 = ax S)).Nonempty := by
    rw [← Finset.card_pos]
    have := ps_card_split S
    obtain ⟨k, hk⟩ := hodd
    omega
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ (fun p => p 1) hne
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hm
  exact ⟨m, h1, h2, fun v hv hv0 => hmax v (Finset.mem_filter.mpr ⟨hv, hv0⟩)⟩

/-! ## The rule on a symmetric start outside class 0 -/

/-- The target of the breaking robot `m` on the side `σ`. -/
noncomputable def startT (G : Multiset P) (S : Finset P) (m : P) (σ : ℝ) : P :=
  if Bsym (ax S) (S.erase m) then qPt S m σ else upPt G (S.erase m) σ

private theorem start_dest {G : Multiset P} {S : Finset P} {u T : P} (hM : ¬ Matched G S)
    (h : pondMove G S = some (u, T)) (x : P) : destNF G S x = if x = u then T else x := by
  unfold destNF
  rw [ite_eq_right hM, h]

/-- On a mirror-symmetric start outside class 0 the topmost robot on the axis moves to its local
East, and nobody else moves. -/
theorem start_move (G : Multiset P) {S : Finset P} (hk : kap (ax S) S = 0) (h3 : 3 ≤ S.card)
    {m : P} (hm : IsBrk S m) : pondMove G S = some (m, startT G S m 1) := by
  have hs := kap_eq_zero_iff.mp hk
  have hA : ¬ ∃ T, IsAnchor G S T := by
    rintro ⟨T, ⟨hT, htop⟩, -, hside⟩
    have hTm : mir (ax S) T = T := by
      by_contra hne
      have := htop _ (hs T hT) hne
      rw [ps_mir1] at this
      exact lt_irrefl _ this
    have hT0 := start_axis_of_mir hTm
    obtain ⟨v, hv⟩ : (S.erase T).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hT]; omega
    obtain ⟨hvT, hvS⟩ := Finset.mem_erase.mp hv
    have hv' : mir (ax S) v ∈ S.erase T := Finset.mem_erase.mpr
      ⟨fun e => hvT (by rw [← start_mir_mir (ax S) v, e, hTm]), hs v hvS⟩
    have h1 : yB (S.erase T) ≤ v 1 := lo_le hv 1
    have h2 := htop v hvS hvT
    have r1 : v 0 ≤ xR (S.erase T) := le_hi hv 0
    have r2 : mir (ax S) v 0 ≤ xR (S.erase T) := le_hi hv' 0
    have l1 : xL (S.erase T) ≤ v 0 := lo_le hv 0
    have l2 : xL (S.erase T) ≤ mir (ax S) v 0 := lo_le hv' 0
    rw [ps_mir0] at r2 l2
    rcases hside with h | h <;> linarith
  have hQ : ¬ ∃ u, IsQ S u := by
    rintro ⟨u, huS, hu0, hlt, -⟩
    have h1 : mir (ax S) u ∈ S.erase u :=
      Finset.mem_erase.mpr ⟨fun e => hu0 (start_axis_of_mir e), hs u huS⟩
    have h2 : mir (ax S) u 0 ≠ ax S := fun e => hu0 (by rw [ps_mir0] at e; linarith)
    have h3 := theta_le h1 h2
    rw [ps_mir0, show 2 * ax S - u 0 - ax S = -(u 0 - ax S) by ring, abs_neg] at h3
    linarith [abs_nonneg (u 0 - ax S)]
  have hU : ¬ ∃ u, IsUp S u := fun ⟨u, h1, h2, _⟩ => h2 (hs u (Finset.mem_filter.mp h1).1)
  have hB : ∃ m, IsBrk S m := ⟨m, hm⟩
  have e : choose hB = m := IsBrk_unique (choose_spec hB) hm
  have hsd : axSide S (m 0) = 1 := by
    unfold axSide side
    rw [hm.2.1, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), ite_eq_left hk]
  unfold pondMove startT
  rw [dite_eq_right hA, dite_eq_right hQ, dite_eq_right hU, dite_eq_left hB, e, hsd]

/-! ## Reflection -/

private theorem start_yB_fl {X : Finset P} (hX : X.Nonempty) : yB (X.image flipEast) = yB X := by
  obtain ⟨p, hp, hpe⟩ := exists_lo hX 1
  refine ps_lo_eq (i := 1) ⟨flipEast p, ps_mem_fl.mpr hp, by rw [ps_fl1]; exact hpe⟩ ?_
  intro q hq
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
  rw [ps_fl1]; exact lo_le hr 1

private theorem start_kap_fl {S : Finset P} (hk : kap (ax S) S = 0) :
    kap (ax (S.image flipEast)) (S.image flipEast) = 0 := by
  rw [kap_eq_zero_iff] at hk ⊢
  intro u hu
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
  rw [ps_ax_fl, ps_mir_fl]
  exact ps_mem_fl.mpr (hk v hv)

/-- The local East of a reflected robot is the global West. -/
theorem startT_flip (G : Multiset P) {S : Finset P} {m : P} (hX : (S.erase m).Nonempty) :
    flipEast (startT G (S.image flipEast) (flipEast m) 1) = startT G S m (-1) := by
  unfold startT
  rw [← Finset.image_erase ps_fl_inj, ps_ax_fl, ps_Bsym_fl]
  by_cases hB : Bsym (ax S) (S.erase m)
  · rw [ite_eq_left hB, ite_eq_left hB]
    unfold qPt
    rw [← Finset.image_erase ps_fl_inj, ps_ax_fl, ps_theta_fl, ps_ystar_fl]
    exact P_ext (by simp only [ps_fl0, start_pt0]; ring) (by simp only [ps_fl1, start_pt1])
  · rw [ite_eq_right hB, ite_eq_right hB]
    have hy : yUp G ((S.erase m).image flipEast) = yUp G (S.erase m) := by
      unfold yUp; rw [start_yB_fl hX, ps_yT_fl, ps_wd_fl]
    unfold upPt
    rw [hy, start_yB_fl hX, ps_xR_fl, ite_eq_left one_pos,
      ite_eq_right (by norm_num : ¬ (0 : ℝ) < -1)]
    exact P_ext (by simp only [ps_fl0, start_pt0]; ring) (by simp only [ps_fl1, start_pt1])

/-! ## The leg to `qPt` -/

/-- The leg of `m` from the axis to `qPt`: `p` is the point at the fraction `t` of the leg. -/
theorem start_leg_leave (G : Multiset P) {S : Finset P} {m : P} (hm : m ∈ S) (hm0 : m 0 = ax S)
    (hB : Bsym (ax S) (S.erase m)) {e : ℝ} (he : e = 1 ∨ e = -1) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) {p : P} (hp : p 0 = m 0 + t * (qPt S m e 0 - m 0)) :
    p 0 ≠ m 0 ∧ p ∉ S.erase m ∧ kap (ax (insert p (S.erase m))) (insert p (S.erase m)) ≠ 0 ∧
      (t < 1 → ∀ x, destNF G (insert p (S.erase m)) x = if x = p then qPt S m e else x) := by
  obtain ⟨v, hv⟩ : (top (S.erase m)).Nonempty := Finset.card_pos.mp (by have := hB.1; omega)
  obtain ⟨hv0, hvm⟩ := hB.2 v hv
  obtain ⟨hvX, hvy⟩ := Finset.mem_filter.mp hv
  have hfar : ∀ u ∈ S.erase m, u 0 ≠ ax S → 2 * theta (ax S) (S.erase m) ≤ |u 0 - ax S| :=
    fun u hu hu0 => by have := theta_le hu hu0; linarith
  have hθpos := ps_theta_pos hvX hv0
  have hvin := ps_abs_le (Finset.mem_of_mem_erase hvX)
  have hvfar := hfar v hvX hv0
  have hq0 : qPt S m e 0 = ax S + e * theta (ax S) (S.erase m) := start_pt0 _ _
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = theta (ax S) (S.erase m) := ⟨_, rfl⟩
  rw [← hθ] at hfar hθpos hvfar hq0
  have hpa : p 0 - ax S = e * (t * θ) := by rw [hp, hq0, hm0]; ring
  have htθ : 0 < t * θ := mul_pos ht0 hθpos
  have htθ1 : t * θ ≤ θ := mul_le_of_le_one_left hθpos.le ht1
  have hpabs : |p 0 - ax S| = t * θ := by
    rw [hpa]
    rcases he with rfl | rfl
    · rw [one_mul, abs_of_pos htθ]
    · rw [neg_one_mul, abs_neg, abs_of_pos htθ]
  have hpne : p 0 ≠ ax S := fun h => by rw [h, sub_self, abs_zero] at hpabs; linarith
  have hpX : p ∉ S.erase m := fun h => by have := hfar p h hpne; linarith
  have hmir : mir (ax S) p ∉ insert p (S.erase m) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hpne (start_axis_of_mir h)
    · have h2 := hfar _ h fun h0 => hpne (by rw [ps_mir0] at h0; linarith)
      rw [ps_mir0, show 2 * ax S - p 0 - ax S = -(p 0 - ax S) by ring, abs_neg] at h2
      linarith
  obtain ⟨-, -, fa, fw⟩ := ps_frame (by linarith : 0 < wd S).ne' hm hm0
    (p := p) (by linarith)
  refine ⟨by rw [hm0]; exact hpne, hpX, ?_, fun hlt => ?_⟩
  · rw [fa]; exact start_kap_ne (Finset.mem_insert_self _ _) hmir
  have htθ2 : t * θ < θ := by nlinarith
  have hvne : mir (ax S) v ≠ v := fun h => hv0 (start_axis_of_mir h)
  have hM : ¬ Matched G (insert p (S.erase m)) := fun h => hvne
    (h.1 _ (Finset.mem_insert_of_mem hvm) _ (Finset.mem_insert_of_mem hvX) (ps_mir1 _ _))
  have hA : ¬ ∃ T, IsAnchor G (insert p (S.erase m)) T := by
    rintro ⟨T, ⟨hT, htop⟩, -, hside⟩
    rcases Finset.mem_insert.mp hT with rfl | hTX
    · rw [Finset.erase_insert hpX] at hside
      have h1 := htop v (Finset.mem_insert_of_mem hvX) fun h => hpX (h ▸ hvX)
      have h2 : yB (S.erase m) ≤ v 1 := lo_le hvX 1
      have r1 : v 0 ≤ xR (S.erase m) := le_hi hvX 0
      have r2 : mir (ax S) v 0 ≤ xR (S.erase m) := le_hi hvm 0
      have l1 : xL (S.erase m) ≤ v 0 := lo_le hvX 0
      have l2 : xL (S.erase m) ≤ mir (ax S) v 0 := lo_le hvm 0
      rw [ps_mir0] at r2 l2
      have b := abs_le.mp hpabs.le
      rcases abs_cases (v 0 - ax S) with ⟨h, -⟩ | ⟨h, -⟩ <;> rcases hside with h' | h' <;>
        linarith [b.1, b.2]
    · have h1 : T 1 ≤ v 1 := by rw [hvy]; exact le_hi hTX 1
      have h2 : v = T := by
        by_contra hne
        exact absurd (htop v (Finset.mem_insert_of_mem hvX) hne) (not_lt.mpr h1)
      subst h2
      have := htop _ (Finset.mem_insert_of_mem hvm) hvne
      rw [ps_mir1] at this
      exact lt_irrefl _ this
  have hQ : IsQ (insert p (S.erase m)) p := by
    refine ⟨Finset.mem_insert_self _ _, by rw [fa]; exact hpne, ?_, ?_⟩
    · rw [Finset.erase_insert hpX, fa, ← hθ, hpabs]; exact htθ2
    · rw [Finset.erase_insert hpX, fa]; exact hB
  have hex : ∃ u, IsQ (insert p (S.erase m)) u := ⟨p, hQ⟩
  have hch : choose hex = p := IsQ_unique (choose_spec hex) hQ
  have hsd : axSide (insert p (S.erase m)) (p 0) = e := by
    unfold axSide
    refine side_of_pos _ he ?_
    rw [fa, hpa]
    rcases he with rfl | rfl <;> linarith
  refine start_dest hM ?_
  unfold pondMove
  rw [dite_eq_right hA, dite_eq_left hex, hch, hsd]
  unfold qPt ystar
  rw [Finset.erase_insert hpX, fa, fw]

/-! ## The leg to `upPt` -/

private theorem start_lo_insert (p : P) {X : Finset P} (hX : X.Nonempty) (i : Fin 2) :
    lo i (insert p X) ≤ lo i X ∧ lo i (insert p X) ≤ p i ∧
      (lo i (insert p X) = p i ∨ lo i (insert p X) = lo i X) := by
  obtain ⟨r, hr, hre⟩ := exists_lo hX i
  have h1 : lo i (insert p X) ≤ lo i X := hre ▸ lo_le (Finset.mem_insert_of_mem hr) i
  refine ⟨h1, lo_le (Finset.mem_insert_self _ _) i, ?_⟩
  obtain ⟨q, hq, hqe⟩ := exists_lo (Finset.insert_nonempty p X) i
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact Or.inl hqe.symm
  · exact Or.inr (le_antisymm h1 (hqe ▸ lo_le hq i))

private theorem start_hi_insert (p : P) {X : Finset P} (hX : X.Nonempty) (i : Fin 2) :
    hi i X ≤ hi i (insert p X) ∧ p i ≤ hi i (insert p X) ∧
      (hi i (insert p X) = p i ∨ hi i (insert p X) = hi i X) := by
  obtain ⟨r, hr, hre⟩ := exists_hi hX i
  have h1 : hi i X ≤ hi i (insert p X) := hre ▸ le_hi (Finset.mem_insert_of_mem hr) i
  refine ⟨h1, le_hi (Finset.mem_insert_self _ _) i, ?_⟩
  obtain ⟨q, hq, hqe⟩ := exists_hi (Finset.insert_nonempty p X) i
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact Or.inl hqe.symm
  · exact Or.inr (le_antisymm (hqe ▸ le_hi hq i) h1)

/-- If the others have no `Bsym` top row, the breaking robot is strictly above them. -/
private theorem start_above {S : Finset P} (hs : ∀ u ∈ S, mir (ax S) u ∈ S) {m : P}
    (hm : IsBrk S m) (hB : ¬ Bsym (ax S) (S.erase m)) : ∀ v ∈ S.erase m, v 1 < m 1 := by
  intro v hv
  by_contra hlt
  push Not at hlt
  apply hB
  have hvT : v 1 ≤ yT (S.erase m) := le_hi hv 1
  have key : ∀ w ∈ top (S.erase m), w 0 ≠ ax S ∧ mir (ax S) w ∈ S.erase m := by
    intro w hw
    obtain ⟨hwX, hwy⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwm, hwS⟩ := Finset.mem_erase.mp hwX
    have h0 : w 0 ≠ ax S := fun h => by
      have := hm.2.2 w hwS h
      exact hwm (P_ext (h.trans hm.2.1.symm) (by linarith))
    refine ⟨h0, Finset.mem_erase.mpr ⟨fun h => h0 ?_, hs w hwS⟩⟩
    have := congrArg (fun z : P => z 0) h
    simp only [ps_mir0, hm.2.1] at this
    linarith
  refine ⟨?_, key⟩
  obtain ⟨w, hwX, hwy⟩ := exists_hi ⟨v, hv⟩ 1
  have hw : w ∈ top (S.erase m) := Finset.mem_filter.mpr ⟨hwX, hwy⟩
  obtain ⟨h0, h1⟩ := key w hw
  exact Finset.one_lt_card.mpr ⟨w, hw, mir (ax S) w,
    Finset.mem_filter.mpr ⟨h1, by rw [ps_mir1]; exact hwy⟩,
    fun h => h0 (start_axis_of_mir h.symm)⟩

/-- The height of `upPt` is above the other robots. -/
private theorem start_yUp {G : Multiset P} (hr0 : 0 < ratY G (G.card - 2))
    (hr1 : ratY G (G.card - 2) < 1) {X : Finset P} (hX : 1 < X.card) : yT X < yUp G X := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hX
  have p1 : yB X ≤ p 1 := lo_le hp 1
  have p2 : p 1 ≤ yT X := le_hi hp 1
  have q1 : yB X ≤ q 1 := lo_le hq 1
  have q2 : q 1 ≤ yT X := le_hi hq 1
  unfold yUp
  split_ifs with h
  · have : yT X - yB X < (yT X - yB X) / ratY G (G.card - 2) := by
      rw [lt_div_iff₀ hr0]
      nlinarith
    linarith
  · have p3 : xL X ≤ p 0 := lo_le hp 0
    have p4 : p 0 ≤ xR X := le_hi hp 0
    have q3 : xL X ≤ q 0 := lo_le hq 0
    have q4 : q 0 ≤ xR X := le_hi hq 0
    have hne : p 0 ≠ q 0 := fun e => hpq (P_ext e (by linarith))
    unfold wd
    rcases lt_or_gt_of_ne hne with h' | h' <;> linarith

/-- A robot strictly above the others completes their heights only at the height `yUp`. -/
private theorem start_matched_height {G : Multiset P} (hr0 : 0 < ratY G (G.card - 2))
    {X : Finset P} (hX : 1 < X.card) (hc : X.card + 1 = G.card) {p : P}
    (hab : ∀ u ∈ X, u 1 < p 1) (hM : Matched G (insert p X)) : p 1 = yUp G X := by
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  have hpX : p ∉ X := fun h => lt_irrefl _ (hab p h)
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hX
  have hyT : yT (insert p X) = p 1 := ps_yT_above hab
  have hyB : yB (insert p X) = yB X := by
    obtain ⟨-, -, h⟩ := start_lo_insert p hXne 1
    rcases h with h | h
    · have h1 : lo 1 (insert p X) ≤ lo 1 X := (start_lo_insert p hXne 1).1
      have h2 := lo_le hu 1
      have h3 := hab u hu
      linarith
    · exact h
  have hlt : yB X < yT X := by
    have u1 : yB X ≤ u 1 := lo_le hu 1
    have u2 : u 1 ≤ yT X := le_hi hu 1
    have v1 : yB X ≤ v 1 := lo_le hv 1
    have v2 : v 1 ≤ yT X := le_hi hv 1
    have hne : u 1 ≠ v 1 := fun e =>
      huv (hM.1 _ (Finset.mem_insert_of_mem hu) _ (Finset.mem_insert_of_mem hv) e)
    rcases lt_or_gt_of_ne hne with h | h <;> linarith
  obtain ⟨w, hw, hwy⟩ := exists_hi hXne 1
  have hwT : w 1 = yT X := hwy
  have hrk : rk (insert p X) w = G.card - 2 := by
    unfold rk
    have : (insert p X).filter (fun q => q 1 < w 1) = X.erase w := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | hq, h⟩
        · exact absurd (hab w hw) (not_lt.mpr h.le)
        · exact ⟨fun e => by rw [e] at h; exact lt_irrefl _ h, hq⟩
      · rintro ⟨hne, hq⟩
        refine ⟨Or.inr hq, lt_of_le_of_ne (by rw [hwT]; exact le_hi hq 1) fun e => hne ?_⟩
        exact hM.1 _ (Finset.mem_insert_of_mem hq) _ (Finset.mem_insert_of_mem hw) e
    rw [this, Finset.card_erase_of_mem hw]
    omega
  have h := hM.2 w (Finset.mem_insert_of_mem hw)
  unfold tH at h
  rw [hrk, hyT, hyB, hwT] at h
  unfold yUp
  rw [ite_eq_left hlt]
  have : (yT X - yB X) / ratY G (G.card - 2) = p 1 - yB X := by
    rw [div_eq_iff hr0.ne']; linarith
  linarith

/-- The leg of `m` from the axis to `upPt`: `p` is the point at the fraction `t` of the leg. -/
theorem start_leg_up {G : Multiset P} (hr0 : 0 < ratY G (G.card - 2))
    (hr1 : ratY G (G.card - 2) < 1) {S : Finset P} (h3 : 3 ≤ S.card) (hc : S.card = G.card)
    (hs : ∀ u ∈ S, mir (ax S) u ∈ S) {m : P} (hm : IsBrk S m)
    (hB : ¬ Bsym (ax S) (S.erase m))
    (hMt : ∀ p : P, p 1 = m 1 → ¬ Matched G (insert p (S.erase m)))
    {e : ℝ} (he : e = 1 ∨ e = -1) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {p : P}
    (hp0 : p 0 = m 0 + t * (upPt G (S.erase m) e 0 - m 0))
    (hp1 : p 1 = m 1 + t * (upPt G (S.erase m) e 1 - m 1)) :
    p 0 ≠ m 0 ∧ p ∉ S.erase m ∧ kap (ax (insert p (S.erase m))) (insert p (S.erase m)) ≠ 0 ∧
      (t < 1 → ∀ x, destNF G (insert p (S.erase m)) x =
        if x = p then upPt G (S.erase m) e else x) := by
  have hXc : (S.erase m).card + 1 = S.card := Finset.card_erase_add_one hm.1
  have hX1 : 1 < (S.erase m).card := by omega
  have hXne : (S.erase m).Nonempty := Finset.card_pos.mp (by omega)
  have hbelow := start_above hs hm hB
  have hsX : ∀ u ∈ S.erase m, mir (ax S) u ∈ S.erase m := by
    intro u hu
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hu
    refine Finset.mem_erase.mpr ⟨fun h => h1 ?_, hs u h2⟩
    rw [← start_mir_mir (ax S) u, h, mir_of_on_axis hm.2.1]
  have hm0 := hm.2.1
  obtain ⟨a, ha⟩ : ∃ a, a = ax S := ⟨_, rfl⟩
  rw [← ha] at hsX hB hm0
  obtain ⟨X, hX⟩ : ∃ X, X = S.erase m := ⟨_, rfl⟩
  rw [← hX] at hXc hX1 hXne hbelow hsX hB hMt hp0 hp1 ⊢
  have hY := start_yUp hr0 hr1 hX1
  -- the middle axis of the others
  have hax : xL X + xR X = 2 * a := by
    obtain ⟨u, hu, hue⟩ := exists_lo hXne 0
    obtain ⟨v, hv, hve⟩ := exists_hi hXne 0
    have h1 : mir a u 0 ≤ hi 0 X := le_hi (hsX u hu) 0
    have h2 : lo 0 X ≤ mir a v 0 := lo_le (hsX v hv) 0
    rw [ps_mir0] at h1 h2
    show lo 0 X + hi 0 X = 2 * a
    linarith
  obtain ⟨w, hw, hwe⟩ := exists_hi hXne 1
  have hwT : w 1 = yT X := hwe
  have hwB : yB X ≤ w 1 := lo_le hw 1
  have hwm := hbelow w hw
  have hLR : xL X ≤ xR X := (lo_le hw 0 : xL X ≤ w 0).trans (le_hi hw 0)
  have hT1 : upPt G X e 1 = yUp G X := start_pt1 _ _
  rw [hT1] at hp1
  have habT : yT X < p 1 := by
    rw [hp1]
    have h1 : 0 ≤ (1 - t) * (m 1 - yT X) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 < t * (yUp G X - yT X) := mul_pos ht0 (by linarith)
    nlinarith
  have hab : ∀ u ∈ X, u 1 < p 1 := fun u hu => (le_hi hu 1 : u 1 ≤ yT X).trans_lt habT
  have hpX : p ∉ X := fun h => lt_irrefl _ (hab p h)
  have hEr : (insert p X).erase p = X := Finset.erase_insert hpX
  -- the abscissa of `p`
  have hpos : 0 < e * (p 0 - a) := by
    have h1 : 0 < t * (xR X - a + (yUp G X - yB X)) := mul_pos ht0 (by linarith)
    have h2 : xR X - a = a - xL X := by linarith
    rw [hp0, hm0]
    unfold upPt
    rw [start_pt0]
    rcases he with rfl | rfl
    · rw [ite_eq_left one_pos]; linarith
    · rw [ite_eq_right (by norm_num : ¬ (0 : ℝ) < -1)]; rw [h2] at h1; linarith
  have hside : 0 < e * (p 0 - ax (insert p X)) := by
    obtain ⟨l1, l2, l3⟩ := start_lo_insert p hXne 0
    obtain ⟨r1, r2, r3⟩ := start_hi_insert p hXne 0
    change xL (insert p X) ≤ xL X at l1
    change xL (insert p X) ≤ p 0 at l2
    change xL (insert p X) = p 0 ∨ xL (insert p X) = xL X at l3
    change xR X ≤ xR (insert p X) at r1
    change p 0 ≤ xR (insert p X) at r2
    change xR (insert p X) = p 0 ∨ xR (insert p X) = xR X at r3
    unfold ax
    rcases he with rfl | rfl
    · rcases r3 with h | h <;> linarith
    · rcases l3 with h | h <;> linarith
  have hpne : p 0 ≠ a := fun h => by rw [h, sub_self, mul_zero] at hpos; exact lt_irrefl _ hpos
  have hpne' : p 0 ≠ ax (insert p X) := fun h => by
    rw [← h, sub_self, mul_zero] at hside; exact lt_irrefl _ hside
  have hmir := ps_mir_notin hpne' hab
  refine ⟨by rw [hm0]; exact hpne, hpX, start_kap_ne (Finset.mem_insert_self _ _) hmir,
    fun hlt => ?_⟩
  have hM : ¬ Matched G (insert p X) := by
    intro h
    have h1 := start_matched_height hr0 hX1 (by omega) hab h
    have h2 : (1 - t) * (yUp G X - m 1) = 0 := by rw [hp1] at h1; linarith
    have h3 : yUp G X - m 1 = 0 :=
      (mul_eq_zero.mp h2).resolve_left (by linarith : 0 < 1 - t).ne'
    exact hMt p (by linarith) h
  have hA : ¬ ∃ T, IsAnchor G (insert p X) T := by
    rintro ⟨T, ⟨hT, htop⟩, -, hsd⟩
    have hTp : T = p := by
      by_contra hne
      have h1 := htop p (Finset.mem_insert_self _ _) (Ne.symm hne)
      exact lt_asymm h1 (hab T ((Finset.mem_insert.mp hT).resolve_left hne))
    subst hTp
    rw [hEr] at hsd
    have h1 : 0 < (1 - t) * (xR X - a + (m 1 - yB X)) :=
      mul_pos (by linarith) (by linarith)
    have h2 : xR X = 2 * a - xL X := by linarith
    rw [hm0] at hp0
    unfold upPt at hp0
    rw [start_pt0] at hp0
    rcases he with rfl | rfl
    · rw [ite_eq_left one_pos] at hp0
      rcases hsd with h | h
      · rw [hp0, hp1] at h; linarith
      · linarith
    · rw [ite_eq_right (by norm_num : ¬ (0 : ℝ) < -1)] at hp0
      rcases hsd with h | h
      · linarith
      · rw [hp0, hp1] at h; rw [h2] at h1; linarith
  have hQ : ¬ ∃ u, IsQ (insert p X) u := by
    rintro ⟨u, huS, hu0, hlt', hBu⟩
    by_cases hup : u = p
    · subst hup
      rw [hEr] at hlt' hBu
      obtain ⟨v, hv⟩ : (top X).Nonempty := Finset.card_pos.mp (by have := hBu.1; omega)
      obtain ⟨hv0, hvm⟩ := hBu.2 v hv
      have hvX := (Finset.mem_filter.mp hv).1
      have h1 := theta_le hvX hv0
      have r1 : v 0 ≤ xR X := le_hi hvX 0
      have r2 : mir (ax (insert u X)) v 0 ≤ xR X := le_hi hvm 0
      have l1 : xL X ≤ v 0 := lo_le hvX 0
      have l2 : xL X ≤ mir (ax (insert u X)) v 0 := lo_le hvm 0
      rw [ps_mir0] at r2 l2
      have h2 : |u 0 - ax (insert u X)| < |v 0 - ax (insert u X)| := by
        have := abs_pos.mpr (sub_ne_zero.mpr hv0)
        linarith
      have h3 : xL X < u 0 ∧ u 0 < xR X := by
        rcases abs_cases (v 0 - ax (insert u X)) with ⟨h, -⟩ | ⟨h, -⟩ <;>
          rw [h, abs_lt] at h2 <;> constructor <;> linarith [h2.1, h2.2]
      have h4 : xL (insert u X) = xL X := by
        rcases (start_lo_insert u hXne 0).2.2 with h | h
        · have h' : xL (insert u X) ≤ xL X := (start_lo_insert u hXne 0).1
          change xL (insert u X) = u 0 at h
          linarith [h3.1]
        · exact h
      have h5 : xR (insert u X) = xR X := by
        rcases (start_hi_insert u hXne 0).2.2 with h | h
        · have h' : xR X ≤ xR (insert u X) := (start_hi_insert u hXne 0).1
          change xR (insert u X) = u 0 at h
          linarith [h3.2]
        · exact h
      have h6 : ax (insert u X) = a := by unfold ax; rw [h4, h5, hax]; ring
      rw [h6] at hBu
      exact hB hBu
    · have hpE : p ∈ (insert p X).erase u :=
        Finset.mem_erase.mpr ⟨Ne.symm hup, Finset.mem_insert_self _ _⟩
      have h1 : ∀ x ∈ top ((insert p X).erase u), x = p := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        have h2 : p 1 ≤ yT ((insert p X).erase u) := le_hi hpE 1
        rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hx1) with h | h
        · exact h
        · have := hab x h; linarith
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < _ from hBu.1)
      exact hxy ((h1 x hx).trans (h1 y hy).symm)
  have hU : IsUp (insert p X) p := by
    refine ⟨ps_mem_top_above hab, hmir, fun v hv _ => ?_⟩
    rw [ps_top_above hab v hv]
  have hex : ∃ u, IsUp (insert p X) u := ⟨p, hU⟩
  have hch : choose hex = p := ps_top_above hab _ (choose_spec hex).1
  have hsd : axSide (insert p X) (p 0) = e := side_of_pos _ he hside
  refine start_dest hM ?_
  unfold pondMove
  rw [dite_eq_right hA, dite_eq_right hQ, dite_eq_left hex, hch, hsd, hEr]

/-! ## The first move in class 0 -/

/-- The target of the top robot when all robots are on the axis of the bottom robot, or when the top
robot is already on the side `σ`. -/
private theorem start_matched_target {F : Multiset P} {n : ℕ} {c : Fin n → P} {t b : Fin n}
    (h : IsMatch (nf F) c t b) (hn : (nf F).card = n) {σ : ℝ}
    (hσ : side (c b 0) (Finset.univ.image c) (c t 0) = σ)
    (hne : c t 0 ≠ c b 0 + σ * ratX (nf F) (n - 1) * (c t 1 - c b 1)) (i : Fin n) :
    ptgt F c i true = if i = t then
      pt (c b 0 + σ * ratX (nf F) (n - 1) * (c t 1 - c b 1)) (c t 1) else c i := by
  have hx : xPlace (nf F) (Finset.univ.image c) (c t) (c b) (n - 1) =
      c b 0 + σ * ratX (nf F) (n - 1) * (c t 1 - c b 1) := by unfold xPlace; rw [hσ]
  rw [ptgt_matched_true h hn i, hx, ite_eq_left hne]

private theorem start_side_axis {S : Finset P} {a : ℝ} (h : ∀ u ∈ S, u 0 = a) : side a S a = 1 := by
  have hk : kap a S = 0 := kap_eq_zero_iff.mpr fun u hu => by rw [mir_of_on_axis (h u hu)]; exact hu
  unfold side
  rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), ite_eq_left hk]

/-- A start in class 0 on one vertical line: the top robot alone moves, horizontally. -/
theorem start_matched {F : Multiset P} {n : ℕ} (hnd : F.Nodup) (hF : IsNF F (nf F)) (h3 : 3 ≤ n)
    (hn : F.card = n) {c : Fin n → P} {m b : Fin n} (h : IsMatch (nf F) c m b)
    (hv : ∀ i, c i 0 = c b 0) :
    (∀ i, i ≠ m → ∀ b, ptgt F c i b = c i) ∧ ∀ b, ptgt F c m b ≠ c m ∧
      pondGood (Function.update c m (ptgt F c m b)) ∧
      ∀ q ∈ segment ℝ (c m) (ptgt F c m b), q ≠ c m → q ≠ ptgt F c m b →
        pondGood (Function.update c m q) ∧
        ptgt F (Function.update c m q) m true = ptgt F c m b ∧
        ∀ i, i ≠ m → ptgt F (Function.update c m q) i true = c i := by
  have hG : (nf F).card = n := (card_of_isNF hF).trans hn
  have hR : 0 < ratX (nf F) (n - 1) := by
    have := ratX_top_pos hnd hF (by omega); rwa [hG] at this
  have hbm : b ≠ m := by
    rintro rfl
    have h1 := h.rk_top
    rw [h.rk_bot] at h1
    omega
  have hh : 0 < c m 1 - c b 1 := sub_pos.mpr (h.top b hbm)
  obtain ⟨D, hD⟩ : ∃ D, D = ratX (nf F) (n - 1) * (c m 1 - c b 1) := ⟨_, rfl⟩
  have hDpos : 0 < D := hD ▸ mul_pos hR hh
  have htrue : ∀ i, ptgt F c i true = if i = m then pt (c b 0 + 1 * D) (c m 1) else c i := by
    intro i
    have := start_matched_target h hG (σ := 1)
      (by rw [hv m]; exact start_side_axis fun u hu => by
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu; exact hv j)
      (by rw [hv m, mul_assoc, ← hD]; intro e; linarith) i
    rwa [mul_assoc, ← hD] at this
  have hfalse : ∀ i, ptgt F c i false =
      if i = m then pt (c b 0 + (-1) * D) (c m 1) else c i := by
    intro i
    have h' : IsMatch (nf F) (fun i => flipEast (c i)) m b := h.congr fun i => ps_fl1 _
    have h1 : ptgt F c i false = flipEast (ptgt F (fun i => flipEast (c i)) i true) := by
      show flipEast (pondDest F ((Finset.univ.image c).image flipEast) (flipEast (c i))) = _
      rw [Finset.image_image]; rfl
    have := start_matched_target h' hG (σ := 1)
      (by simp only [ps_fl0]; rw [hv m]; exact start_side_axis fun u hu => by
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu; rw [ps_fl0, hv j])
      (by simp only [ps_fl0, ps_fl1]; rw [hv m, mul_assoc, ← hD]; intro e; linarith) i
    simp only [ps_fl0, ps_fl1] at this
    rw [mul_assoc, ← hD] at this
    rw [h1, this]
    by_cases hi : i = m
    · rw [ite_eq_left hi, ite_eq_left hi]
      exact P_ext (by simp only [ps_fl0, start_pt0]; ring) (by simp only [ps_fl1, start_pt1])
    · rw [ite_eq_right hi, ite_eq_right hi, flipEast_flipEast]
  refine ⟨fun i hi s => ?_, fun s => ?_⟩
  · cases s
    · rw [hfalse, ite_eq_right hi]
    · rw [htrue, ite_eq_right hi]
  obtain ⟨e, he, hte⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ptgt F c m s = pt (c b 0 + e * D) (c m 1) := by
    cases s
    · exact ⟨-1, Or.inr rfl, by rw [hfalse, ite_eq_left rfl]⟩
    · exact ⟨1, Or.inl rfl, by rw [htrue, ite_eq_left rfl]⟩
  rw [hte]
  have heD : e * D ≠ 0 := mul_ne_zero (by rcases he with rfl | rfl <;> norm_num) hDpos.ne'
  -- moving the top robot horizontally keeps the heights
  have hup : ∀ q : P, q 1 = c m 1 → ∀ i, Function.update c m q i 1 = c i 1 := by
    intro q hq i
    by_cases hi : i = m
    · subst hi; rw [Function.update_self, hq]
    · rw [Function.update_of_ne hi]
  have hgood : ∀ q : P, q 1 = c m 1 → q 0 ≠ c b 0 → pondGood (Function.update c m q) := by
    intro q hq hq0
    refine good_of_ne (h.congr (hup q hq)).hy (i := m) (j := b) ?_
    rw [Function.update_self, Function.update_of_ne hbm]
    exact hq0
  refine ⟨fun h0 => heD ?_, hgood _ (start_pt1 _ _) ?_, fun q hq hq1 hq2 => ?_⟩
  · have := congrArg (fun z : P => z 0) h0
    simp only [start_pt0, hv m] at this
    linarith
  · rw [start_pt0]; intro h0; exact heD (by linarith)
  obtain ⟨r, hr0, hr1, hq0, hqy⟩ := ps_seg hq hq1 hq2
  rw [start_pt0, hv m] at hq0
  rw [start_pt1, sub_self, mul_zero, add_zero] at hqy
  have hq0' : q 0 - c b 0 = r * (e * D) := by rw [hq0]; ring
  have h' := h.congr (hup q hqy)
  have eb : Function.update c m q b = c b := Function.update_of_ne hbm _ _
  have em : Function.update c m q m = q := Function.update_self _ _ _
  have key := start_matched_target h' hG (σ := e)
    (by
      rw [eb, em]
      refine side_of_pos _ he ?_
      rw [hq0']
      have := mul_pos hr0 hDpos
      rcases he with rfl | rfl <;> linarith)
    (by
      rw [eb, em, hqy, mul_assoc, ← hD]
      intro h0
      have h1 : (1 - r) * (e * D) = 0 := by linarith
      exact (mul_ne_zero (by linarith : 0 < 1 - r).ne' heD) h1)
  rw [eb, em, hqy, mul_assoc, ← hD] at key
  refine ⟨hgood q hqy ?_, by rw [key, ite_eq_left rfl], fun i hi => ?_⟩
  · intro h0
    rw [h0, sub_self] at hq0'
    exact mul_ne_zero hr0.ne' heD hq0'.symm
  · rw [key, ite_eq_right hi, Function.update_of_ne hi]

/-! ## The obligation -/

/-- **Obligation 10** of the design: a mirror-symmetric start of an odd number of robots is a
symmetry break by one robot. -/
theorem startObl : StartObl := by
  intro F n hnd hF h3 hodd hn c hc hG
  have hk : kap (ax (Finset.univ.image c)) (Finset.univ.image c) = 0 := by
    by_contra h; exact hG ⟨hc, h⟩
  have hs := kap_eq_zero_iff.mp hk
  have hGn : (nf F).card = n := (card_of_isNF hF).trans hn
  by_cases hM : Matched (nf F) (Finset.univ.image c)
  · obtain ⟨m, b, h⟩ := exists_isMatch (by omega) hc hM
    have hax : ∀ i, c i 0 = ax (Finset.univ.image c) := fun i => start_axis_of_mir
      (hM.1 _ (hs _ (Finset.mem_image_of_mem c (Finset.mem_univ i))) _
        (Finset.mem_image_of_mem c (Finset.mem_univ i)) (ps_mir1 _ _))
    exact ⟨m, start_matched hnd hF h3 hn h fun i => (hax i).trans (hax b).symm⟩
  have hcard : (Finset.univ.image c).card = n := by
    rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]
  obtain ⟨m', hm⟩ := start_exists_brk (by rw [hcard]; exact hodd) hs
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hm.1
  -- a horizontal move of `m` does not lead to class 0
  have hMt : ∀ p : P, p 1 = c m 1 →
      ¬ Matched (nf F) (insert p ((Finset.univ.image c).erase (c m))) := by
    intro p hp h
    rw [← ps_img_update hc] at h
    have hi : Function.Injective (Function.update c m p) := by
      apply ps_inj_update hc
      intro hpE
      have hcardE := Finset.card_erase_add_one hm.1
      rw [ps_img_update hc, Finset.insert_eq_of_mem hpE] at h
      obtain ⟨hpm, hpS⟩ := Finset.mem_erase.mp hpE
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hpS
      have hjm : j ≠ m := fun e => hpm (by rw [← hj, e])
      -- `p` is a robot at the height of `m`, off the axis, so its mirror image has that height too
      have hp0 : p 0 ≠ ax (Finset.univ.image c) := fun h0 =>
        hpm (P_ext (h0.trans hm.2.1.symm) hp)
      have hmm : mir (ax (Finset.univ.image c)) p ∈ (Finset.univ.image c).erase (c m) := by
        refine Finset.mem_erase.mpr ⟨fun e => hp0 ?_, hs p hpS⟩
        have := congrArg (fun z : P => z 0) e
        simp only [ps_mir0, hm.2.1] at this
        linarith
      exact hp0 (start_axis_of_mir (h.1 _ hmm _ hpE (ps_mir1 _ _)))
    obtain ⟨t, b, hI⟩ := exists_isMatch (by omega) hi h
    refine hM (hI.congr (c' := c) fun i => ?_).matched
    by_cases him : i = m
    · subst him; rw [Function.update_self, hp]
    · rw [Function.update_of_ne him]
  -- the ratio of the second highest point of the normal form
  have hndG : (nf F).Nodup := by
    obtain ⟨⟨ρ, ⟨r, hr, hρ⟩, hG'⟩, -⟩ := hF
    rw [hG']
    refine hnd.map fun x y e => ?_
    have h1 := hρ x y
    rw [e, dist_self] at h1
    exact dist_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hr.ne')
  have f1 : fy (nf F) 0 < fy (nf F) ((nf F).card - 2) :=
    fy_strict_of_heights hndG hF.2.1 (by omega) (by omega)
  have f2 : fy (nf F) ((nf F).card - 2) < fy (nf F) ((nf F).card - 1) :=
    fy_strict_of_heights hndG hF.2.1 (by omega) (by omega)
  have hr0 : 0 < ratY (nf F) ((nf F).card - 2) := div_pos (by linarith) (by linarith)
  have hr1 : ratY (nf F) ((nf F).card - 2) < 1 := by
    unfold ratY; rw [div_lt_one (by linarith)]; linarith
  have hEne : ((Finset.univ.image c).erase (c m)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hm.1]; omega
  -- the rule on the start, for both East bits
  have hdT := start_dest hM (start_move (nf F) hk (by omega) hm)
  have hM' : ¬ Matched (nf F) ((Finset.univ.image c).image flipEast) := by
    rw [Finset.image_image]
    intro h
    obtain ⟨t, b, hI⟩ := exists_isMatch (by omega) (ps_fl_inj.comp hc) h
    exact hM (hI.congr (c' := c) fun i => (ps_fl1 _).symm).matched
  have hdF := start_dest hM' (start_move (nf F) (start_kap_fl hk)
    (by rw [Finset.card_image_of_injective _ ps_fl_inj]; omega) ((ps_IsBrk_fl _ _).mpr hm))
  have htrue : ∀ i, ptgt F c i true =
      if i = m then startT (nf F) (Finset.univ.image c) (c m) 1 else c i := by
    intro i
    show destNF (nf F) (Finset.univ.image c) (c i) = _
    rw [hdT]
    by_cases hi : i = m
    · rw [ite_eq_left hi, ite_eq_left (by rw [hi])]
    · rw [ite_eq_right hi, ite_eq_right fun h => hi (hc h)]
  have hfalse : ∀ i, ptgt F c i false =
      if i = m then startT (nf F) (Finset.univ.image c) (c m) (-1) else c i := by
    intro i
    show flipEast (destNF (nf F) ((Finset.univ.image c).image flipEast) (flipEast (c i))) = _
    rw [hdF]
    by_cases hi : i = m
    · rw [ite_eq_left hi, ite_eq_left (by rw [hi]), startT_flip _ hEne]
    · rw [ite_eq_right hi, ite_eq_right fun h => hi (hc (ps_fl_inj h)), flipEast_flipEast]
  refine ⟨m, fun i hi s => ?_, fun s => ?_⟩
  · cases s
    · rw [hfalse, ite_eq_right hi]
    · rw [htrue, ite_eq_right hi]
  obtain ⟨e, he, hte⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ptgt F c m s = startT (nf F) (Finset.univ.image c) (c m) e := by
    cases s
    · exact ⟨-1, Or.inr rfl, by rw [hfalse, ite_eq_left rfl]⟩
    · exact ⟨1, Or.inl rfl, by rw [htrue, ite_eq_left rfl]⟩
  rw [hte]
  obtain ⟨T, hT⟩ : ∃ T, T = startT (nf F) (Finset.univ.image c) (c m) e := ⟨_, rfl⟩
  have leg : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ p : P, p 0 = c m 0 + t * (T 0 - c m 0) →
      p 1 = c m 1 + t * (T 1 - c m 1) →
      p 0 ≠ c m 0 ∧ p ∉ (Finset.univ.image c).erase (c m) ∧
      kap (ax (insert p ((Finset.univ.image c).erase (c m))))
        (insert p ((Finset.univ.image c).erase (c m))) ≠ 0 ∧
      (t < 1 → ∀ x, destNF (nf F) (insert p ((Finset.univ.image c).erase (c m))) x =
        if x = p then T else x) := by
    intro t ht0 ht1 p hp0 hp1
    unfold startT at hT
    by_cases hB : Bsym (ax (Finset.univ.image c)) ((Finset.univ.image c).erase (c m))
    · rw [ite_eq_left hB] at hT
      rw [hT] at hp0 ⊢
      exact start_leg_leave (nf F) hm.1 hm.2.1 hB he ht0 ht1 hp0
    · rw [ite_eq_right hB] at hT
      rw [hT] at hp0 hp1 ⊢
      exact start_leg_up hr0 hr1 (by omega) (by omega) hs hm hB hMt he ht0 ht1 hp0 hp1
  rw [← hT]
  obtain ⟨g1, g2, g3, -⟩ := leg 1 one_pos le_rfl T (by ring) (by ring)
  refine ⟨fun h => g1 (by rw [h]), ⟨ps_inj_update hc m g2, by rw [ps_img_update hc]; exact g3⟩,
    fun q hq hq1 hq2 => ?_⟩
  obtain ⟨t, ht0, ht1, hq0, hqy⟩ := ps_seg hq hq1 hq2
  obtain ⟨-, k2, k3, k4⟩ := leg t ht0 ht1.le q hq0 hqy
  refine ⟨⟨ps_inj_update hc m k2, by rw [ps_img_update hc]; exact k3⟩, ?_, fun i hi => ?_⟩
  · show destNF (nf F) (Finset.univ.image (Function.update c m q)) (Function.update c m q m) = T
    rw [ps_img_update hc, Function.update_self, k4 ht1, ite_eq_left rfl]
  · show destNF (nf F) (Finset.univ.image (Function.update c m q)) (Function.update c m q i) = c i
    rw [ps_img_update hc, Function.update_of_ne hi, k4 ht1, ite_eq_right]
    exact fun h => k2 (h ▸ Finset.mem_erase.mpr
      ⟨fun h' => hi (hc h'), Finset.mem_image_of_mem c (Finset.mem_univ i)⟩)

end PondDesign

end MobilityMatters.Survey.PatternFormation.OneAxisAPF
