module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymBiWalkNextPrincipal
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymLockedTValid
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymLockedAngles
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleOccupiedSectorCount

@[expose] public section

/-!
# Five robots in ASYNC, Bi walker exception: the locked override of the finish set does not fire

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 73–75 | `fbwn_override` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The angles of the targets of five points symmetric about the diameter through `a`. -/
private theorem fbwo_targets {S : Finset P} (hn : S.card = 5) (hS : IsValid S)
    (hon : ∀ z ∈ S, OnSEC S z) {a b c d e : P} {θ : ℝ}
    (hshape : S = {a, b, c, d, e})
    (hb : cw (center S) a b = Real.pi / 2)
    (hc : cw (center S) a c = θ)
    (hd : cw (center S) a d = 2 * Real.pi - θ)
    (he : cw (center S) a e = 2 * Real.pi - Real.pi / 2)
    (hθ1 : Real.pi / 2 < θ) (hθ2 : θ < Real.pi) :
    (∀ z ∈ S, OnSEC S (target S z)) ∧
    cw (center S) a (target S b) = 2 * Real.pi / 5 ∧
    cw (center S) a (target S c) = 4 * Real.pi / 5 ∧
    cw (center S) a (target S d) = 6 * Real.pi / 5 ∧
    cw (center S) a (target S e) = 8 * Real.pi / 5 := by
  have hpi := Real.pi_pos
  have hr := ft_radius_pos hS
  have haS : a ∈ S := by rw [hshape]; simp
  have hbS : b ∈ S := by rw [hshape]; simp
  have hcS : c ∈ S := by rw [hshape]; simp
  have hdS : d ∈ S := by rw [hshape]; simp
  have heS : e ∈ S := by rw [hshape]; simp
  let v := a - center S
  have hv : v ≠ 0 := sub_ne_zero.2 (fc_sec_ne hr (hon a haS))
  have hs := axf_dot_ne hv
  have ha : reflect (center S) v a = a := axf_fix hs (by change cross v v = 0; unfold cross; ring)
  have hpair : ∀ {x y}, x ∈ S → y ∈ S → cw (center S) a x ≠ 0 →
      cw (center S) a y = 2 * Real.pi - cw (center S) a x →
      reflect (center S) v x = y := by
    intro x y hx hy hx0 hyang
    apply mlg_eq_of_cw (p := a)
    · rw [← dist_eq_norm, ← dist_eq_norm, fslv_reflect_dist hv]
      exact (hon x hx).trans (hon y hy).symm
    · have h := axf_cw hs (fc_sec_ne hr (hon a haS)) (fc_sec_ne hr (hon x hx))
      rwa [ha, fsas_swap hx0, ← hyang] at h
  have hbe := hpair hbS heS (by rw [hb]; linarith) (by rw [he, hb])
  have hcd := hpair hcS hdS (by rw [hc]; linarith) (by rw [hd, hc])
  have hdc : reflect (center S) v d = c := by rw [← hcd, axf_invol hs]
  have heb : reflect (center S) v e = b := by rw [← hbe, axf_invol hs]
  have hax : IsAxis S v := by
    refine ⟨hv, ?_⟩
    let R := reflect (center S) v
    change S.image R = S
    change R a = a at ha
    change R b = e at hbe
    change R c = d at hcd
    change R d = c at hdc
    change R e = b at heb
    rw [hshape]
    simp only [Finset.image_insert, Finset.image_singleton, ha, hbe, hcd, hdc, heb]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hshape' : S = {a, b, c, reflect (center S) v c, reflect (center S) v b} := by
    rwa [hcd, hbe]
  obtain ⟨-, h⟩ := fsl_axis_targets hn hS hon hax hshape' ha hb hc
    (by rw [hcd, hd]) (by rw [hbe, he]) (by linarith) hθ1 hθ1 hθ2
  simpa only [hcd, hbe] using h

/-- Three points at angles `0, θ, 2π - θ` with `π/2 < θ < π` determine the enclosing disk. -/
private theorem fbwo_disk {S : Finset P} {o a c d : P} {r θ : ℝ}
    (hr : 0 < r) (hon : ∀ z ∈ S, dist z o = r)
    (ha : a ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hcang : cw o a c = θ) (hdang : cw o a d = 2 * Real.pi - θ)
    (hθ1 : Real.pi / 2 < θ) (hθ2 : θ < Real.pi) :
    center S = o ∧ radius S = r ∧ ¬ IsHalfDisk S := by
  have hkey {u : P} (h : ∀ z ∈ S, cross u (z - o) ≤ 0) : u = 0 :=
    fslv_key hr (hon a ha) (hon c hc) (hon d hd) hcang hdang hθ1 hθ2 (h a ha) (h c hc) (h d hd)
  have hsed : IsSED S o r := (lcl_sed_iff hon).2 (by
    rintro ⟨v, hv⟩
    obtain ⟨u, hu⟩ : ∃ u : P, ∀ y, cross u y = -dot v y :=
      ⟨!₂[-v.ofLp 1, v.ofLp 0], fun y => by simp [cross, dot]; ring⟩
    have hu0 := hkey (fun z hz => by rw [hu]; linarith [hv z hz])
    have hzero : cross u (a - o) = 0 := by simp [hu0, cross]
    linarith [hu (a - o), hv a ha])
  obtain ⟨hcen, hrad⟩ := wg_center_of_isSED hsed
  refine ⟨hcen, hrad, ?_⟩
  rintro ⟨u, hu, h⟩
  exact hu (hkey (by simpa only [hcen] using h))

/-- In the tentative set, the robots at `π/2` and `3π/2` are exactly one analogy class. -/
private theorem fbwo_pair {T : Finset P} {a b c d e : P}
    (hcard : T.card = 5) (hC : ¬ IsCoRadial T)
    (hon : ∀ z ∈ T, z ≠ center T) (hT : T = {a, b, c, d, e})
    (hb : cw (center T) a b = Real.pi / 2)
    (hc : cw (center T) a c = 4 * Real.pi / 5)
    (hd : cw (center T) a d = 6 * Real.pi / 5)
    (he : cw (center T) a e = 2 * Real.pi - Real.pi / 2) :
    ({b, e} : Finset P) = analogyClass T b := by
  have hpi := Real.pi_pos
  have ha0 := fc_cw_self (center T) a
  have hmem : ∀ z ∈ T, z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e := by
    intro z hz
    simpa only [hT, Finset.mem_insert, Finset.mem_singleton] using hz
  have haT : a ∈ T := by rw [hT]; simp
  have hbT : b ∈ T := by rw [hT]; simp
  have hcT : c ∈ T := by rw [hT]; simp
  have hdT : d ∈ T := by rw [hT]; simp
  have heT : e ∈ T := by rw [hT]; simp
  have hn₁ : cwNext T a = b := by
    refine fslt_next hC haT hbT (by rw [ha0, hb]; linarith) ?_
    intro z hz h
    rcases hmem z hz with rfl | rfl | rfl | rfl | rfl <;>
      simp only [ha0, hb, hc, hd, he] at h ⊢ <;> linarith
  have hn₂ : cwNext T b = c := by
    refine fslt_next hC hbT hcT (by rw [hb, hc]; linarith) ?_
    intro z hz h
    rcases hmem z hz with rfl | rfl | rfl | rfl | rfl <;>
      simp only [ha0, hb, hc, hd, he] at h ⊢ <;> linarith
  have hn₃ : cwNext T c = d := by
    refine fslt_next hC hcT hdT (by rw [hc, hd]; linarith) ?_
    intro z hz h
    rcases hmem z hz with rfl | rfl | rfl | rfl | rfl <;>
      simp only [ha0, hb, hc, hd, he] at h ⊢ <;> linarith
  have hn₄ : cwNext T d = e := by
    refine fslt_next hC hdT heT (by rw [hd, he]; linarith) ?_
    intro z hz h
    rcases hmem z hz with rfl | rfl | rfl | rfl | rfl <;>
      simp only [ha0, hb, hc, hd, he] at h ⊢ <;> linarith
  have hn₅ : cwNext T e = a := by
    refine fsla_next_wrap hC haT heT (by rw [he]; linarith) ?_
    intro z hz
    rcases hmem z hz with rfl | rfl | rfl | rfl | rfl <;>
      simp only [ha0, hb, hc, hd, he] <;> linarith
  have hgap {x y : P} (hx : x ∈ T) (hy : y ∈ T)
      (hle : cw (center T) a x ≤ cw (center T) a y)
      (hgap : cw (center T) a y - cw (center T) a x ≤ Real.pi) :
      theta T x y = cw (center T) a y - cw (center T) a x := by
    rw [mlg_theta_eq_cw T (hon x hx) (hon y hy) (by rwa [mht_cw_ge hle]), mht_cw_ge hle]
  have h₁ : theta T a b = Real.pi / 2 := by
    rw [hgap haT hbT (by rw [ha0, hb]; linarith) (by rw [ha0, hb]; linarith), ha0, hb, sub_zero]
  have h₂ : theta T b c = 3 * Real.pi / 10 := by
    rw [hgap hbT hcT (by rw [hb, hc]; linarith) (by rw [hb, hc]; linarith), hb, hc]
    ring
  have h₃ : theta T c d = 2 * Real.pi / 5 := by
    rw [hgap hcT hdT (by rw [hc, hd]; linarith) (by rw [hc, hd]; linarith), hc, hd]
    ring
  have h₄ : theta T d e = 3 * Real.pi / 10 := by
    rw [hgap hdT heT (by rw [hd, he]; linarith) (by rw [hd, he]; linarith), hd, he]
    ring
  have h₅ : theta T e a = Real.pi / 2 := by
    have h := mht_cw_lt (c := center T) (e := a) (p := e) (q := a)
      (by rw [ha0, he]; linarith)
    rw [ha0, he] at h
    rw [mlg_theta_eq_cw T (hon e heT) (hon a haT) (by rw [h]; linarith), h]
    ring
  have hαa := fsla_alpha5 hcard hn₁ hn₂ hn₃ hn₄ hn₅
  have hαb := fsla_alpha5 hcard hn₂ hn₃ hn₄ hn₅ hn₁
  have hαc := fsla_alpha5 hcard hn₃ hn₄ hn₅ hn₁ hn₂
  have hαd := fsla_alpha5 hcard hn₄ hn₅ hn₁ hn₂ hn₃
  have hαe := fsla_alpha5 hcard hn₅ hn₁ hn₂ hn₃ hn₄
  rw [h₁, h₂, h₃, h₄, h₅] at hαa hαb hαc hαd hαe
  have hrev : (alphaSeq T b).reverse = alphaSeq T e := by rw [hαb, hαe]; rfl
  have hmu : mu T e = mu T b := by
    have hrev' := congrArg List.reverse hrev
    rw [List.reverse_reverse] at hrev'
    unfold mu betaSeq
    rw [hrev, ← hrev', min_comm]
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton, analogyClass, Finset.mem_filter]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨hbT, rfl⟩
    · exact ⟨heT, hmu⟩
  · rintro ⟨hz, hzmu⟩
    have h := osc_alpha_cases hzmu.symm
    rw [hrev] at h
    rcases hmem z hz with rfl | rfl | rfl | rfl | rfl
    · rw [hαa, hαb, hαe] at h
      rcases h with h | h <;> obtain ⟨h1, h2, _, _, _⟩ := fsla_list5.1 h <;> linarith
    · exact Or.inl rfl
    · rw [hαc, hαb, hαe] at h
      rcases h with h | h <;> obtain ⟨h1, _, _, _, _⟩ := fsla_list5.1 h <;> linarith
    · rw [hαd, hαb, hαe] at h
      rcases h with h | h <;> obtain ⟨h1, h2, _, _, _⟩ := fsla_list5.1 h <;> linarith
    · exact Or.inr rfl

theorem fbwn_override {A M : Finset P} (hn : A.card = 5) (hval : IsValid A)
    (hon : ∀ x ∈ A, OnSEC A x) (hcase : FiveBiWalkerCase A)
    (hM : M = (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) :
    ¬ (IsLocked (extPts M ∪ (fiveWalker A).image (target A)) ∧
        IsUnlocking (extPts M ∪ (fiveWalker A).image (target A))
          ((fiveWalker A).image (target A)) ∧
        FinishOverride M ((fiveWalker A).image (target A))) := by
  obtain ⟨a, b, e, c, d, θ, haA, hbA, heA, hcA, hdA, hmem, hb, hc, hd, he, hθ1, hθ2, hW⟩ :=
    fbwn_shape hn hval hon hcase
  have hpi := Real.pi_pos
  have hr := ft_radius_pos hval
  have ha0 := fc_cw_self (center A) a
  have hA : A = {a, b, c, d, e} := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hmem z, by rintro (rfl | rfl | rfl | rfl | rfl) <;> assumption⟩
  have hWeq : fiveWalker A = {c, d} := by
    ext z
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hW z
  have hWait := ft_waiting (S := A) hr hon ⟨rfl, rfl⟩
  have hnum : 1 < numClasses A := by
    have hAne : A.Nonempty := ⟨a, haA⟩
    have hpos : 0 < numClasses A := Finset.card_pos.2 (hAne.image _)
    by_contra h
    have hw := (hW c).2 (Or.inl rfl)
    rw [fiveWalker_none A hn hval hWait (by omega)] at hw
    exact Finset.notMem_empty _ hw
  have hMov := fiveWalker_movable A hn hval hWait hon hnum
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hExt, -⟩ := movable_class_radial_geometry hval hon hMov
  have hE : extPts M = {a, b, e} := by
    have hne : ∀ p ∈ ({a, b, e} : Finset P), p ∉ ({c, d} : Finset P) := by
      intro p hp hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with hp | hp | hp <;> rcases hq with hq | hq <;>
        have hh := congrArg (cw (center A) a) (hp.symm.trans hq) <;>
        simp only [ha0, hb, hc, hd, he] at hh <;> linarith
    rw [hM, hExt, hWeq]
    ext z
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hz, hnz⟩
      rcases hmem z hz with rfl | rfl | rfl | rfl | rfl <;> simp_all
    · intro hz
      exact ⟨by rw [hA]; simpa only [Finset.mem_insert, Finset.mem_singleton] using
        (show z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e from by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          tauto), hne z hz⟩
  obtain ⟨htsec, -, htc, htd, -⟩ := fbwo_targets hn hval hon hA hb hc hd he hθ1 hθ2
  set x := target A c with hx
  set y := target A d with hy
  change cw (center A) a x = 4 * Real.pi / 5 at htc
  change cw (center A) a y = 6 * Real.pi / 5 at htd
  set T := extPts M ∪ (fiveWalker A).image (target A)
  have hT : T = {a, b, x, y, e} := by
    change extPts M ∪ (fiveWalker A).image (target A) = _
    rw [hE, hWeq, Finset.image_insert, Finset.image_singleton, ← hx, ← hy]
    ext z
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have haT : a ∈ T := by rw [hT]; simp
  have hbT : b ∈ T := by rw [hT]; simp
  have hxT : x ∈ T := by rw [hT]; simp
  have hyT : y ∈ T := by rw [hT]; simp
  have heT : e ∈ T := by rw [hT]; simp
  have hmemT : ∀ z ∈ T, z = a ∨ z = b ∨ z = x ∨ z = y ∨ z = e := by
    intro z hz
    simpa only [hT, Finset.mem_insert, Finset.mem_singleton] using hz
  have honT : ∀ z ∈ T, OnSEC A z := by
    intro z hz
    rcases hmemT z hz with h | h | h | h | h <;> rw [h]
    · exact hon a haA
    · exact hon b hbA
    · exact htsec c hcA
    · exact htsec d hdA
    · exact hon e heA
  have hyang : cw (center A) a y = 2 * Real.pi - 4 * Real.pi / 5 := by rw [htd]; ring
  have hθlo : Real.pi / 2 < 4 * Real.pi / 5 := by linarith
  have hθhi : 4 * Real.pi / 5 < Real.pi := by linarith
  obtain ⟨hcen, hrad, hhalf⟩ := fbwo_disk hr honT haT hxT hyT htc hyang hθlo hθhi
  have hco := fc_noCoRad_onSEC honT
  have hcard : T.card = 5 := by
    rw [hT, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair]
    all_goals first
      | rfl
      | try simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        repeat' apply And.intro
        all_goals
          intro h
          have hh := congrArg (cw (center A) a) h
          simp only [ha0, hb, htc, htd, he] at hh
          linarith
  have honTT : ∀ z ∈ T, OnSEC T z := by
    intro z hz
    simpa only [OnSEC, hcen, hrad] using honT z hz
  have hvalT : IsValid T :=
    ⟨hcard.ge, hco, hhalf, Or.inr (ft_waiting hr honT ⟨hcen, hrad⟩)⟩
  have hB : cw (center T) a b = Real.pi / 2 := by rwa [hcen]
  have hX : cw (center T) a x = 4 * Real.pi / 5 := by rwa [hcen]
  have hY : cw (center T) a y = 6 * Real.pi / 5 := by rwa [hcen]
  have hE' : cw (center T) a e = 2 * Real.pi - Real.pi / 2 := by rwa [hcen]
  obtain ⟨-, htbT, -, -, hteT⟩ := fbwo_targets hcard hvalT honTT hT hB hX
    (by rw [hcen]; exact hyang) hE' hθlo hθhi
  rw [hcen] at htbT hteT
  have hrT : 0 < radius T := hrad.symm ▸ hr
  have hclass := fbwo_pair hcard hco (fun z hz => fc_sec_ne hrT (honTT z hz)) hT hB hX hY hE'
  set C : Finset P := {b, e} with hCdef
  have hnotC {z : P} (hzb : cw (center A) a z ≠ Real.pi / 2)
      (hze : cw (center A) a z ≠ 2 * Real.pi - Real.pi / 2) : z ∉ C := by
    simp only [hCdef, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact hzb hb
    · exact hze he
  have haD : a ∈ T \ C := Finset.mem_sdiff.2 ⟨haT, hnotC (by rw [ha0]; linarith)
    (by rw [ha0]; linarith)⟩
  have hxD : x ∈ T \ C := Finset.mem_sdiff.2 ⟨hxT, hnotC (by rw [htc]; linarith)
    (by rw [htc]; linarith)⟩
  have hyD : y ∈ T \ C := Finset.mem_sdiff.2 ⟨hyT, hnotC (by rw [htd]; linarith)
    (by rw [htd]; linarith)⟩
  obtain ⟨hcD, hrD, -⟩ := fbwo_disk hr (fun z hz => honT z (Finset.mem_sdiff.1 hz).1)
    haD hxD hyD htc hyang hθlo hθhi
  have hmov : IsMovable T C := ⟨⟨b, hbT, hclass⟩, fun h => (Finset.mem_sdiff.1 haD).2
    (h.symm ▸ haT), hcD.trans hcen.symm, hrD.trans hrad.symm⟩
  have hunsat : ¬ Satisfied T b := by
    unfold Satisfied
    rw [fsla_foot hrT (honTT b hbT)]
    intro h
    have hh := congrArg (cw (center A) a) h
    rw [hb, htbT] at hh
    linarith
  have hreachB : Reachable T b (target T b) := by
    unfold Reachable SameSector
    rw [hcen]
    right
    refine fsla_sector (a := a) (by rw [htbT, hb]; linarith) ?_
    intro z hz
    have hne := Finset.ne_of_mem_erase hz
    rcases hmemT z (Finset.mem_of_mem_erase hz) with rfl | rfl | rfl | rfl | rfl
    · right; rw [ha0, htbT]; linarith
    · exact absurd rfl hne
    · left; rw [htc, hb]; linarith
    · left; rw [htd, hb]; linarith
    · left; rw [he, hb]; linarith
  have hreachE : Reachable T e (target T e) := by
    unfold Reachable SameSector
    rw [hcen]
    left
    refine fsla_sector (a := a) (by rw [hteT, he]; linarith) ?_
    intro z hz
    have hne := Finset.ne_of_mem_erase hz
    rcases hmemT z (Finset.mem_of_mem_erase hz) with rfl | rfl | rfl | rfl | rfl
    · right; rw [ha0, he]; linarith
    · right; rw [hb, he]; linarith
    · right; rw [htc, he]; linarith
    · right; rw [htd, he]; linarith
    · exact absurd rfl hne
  have himp : IsImprovable T C := by
    refine ⟨hmov, ⟨b, by simp [hCdef], hunsat⟩, ?_⟩
    intro z hz
    simp only [hCdef, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hreachB
    · exact hreachE
  intro h
  exact h.1.2 ⟨C, himp⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
