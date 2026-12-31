module

public import MobilityMatters.Survey.Gathering.FcomSixAsyncModes

@[expose] public section

/-!
# NS-FCOM-6-color: the modes that depend on the start (HH, HS, Pre) and the gathering theorem

`proof/gathering-fcom-alg2.md` §2.  The start `u` (two distinct points) and the fixed units `s`
of the run are parameters: `kp i = κ(s i · |u₀ u₁|)` is the class robot `i` measures before anybody
moves, `dl i = kp i - kp (other i)` its offset (`dl 0 + dl 1 = 0`), `mid` the midpoint.
-/

namespace MobilityMatters.Survey.Gathering.FcomSixAsync

open Classical MobilityMatters MobilityMatters.Common
open MobilityMatters.Plane hiding other
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Variants.Gathering.TwoFcomRendezvous (other other_zero other_one other_other
  other_ne eq_or_eq_other)

/-! ## Geometry of the start -/

theorem midpoint_sub_right (p q : P) : Plane.midpoint p q - q = (1 / 2 : ℝ) • (p - q) := by
  simp only [Plane.midpoint]; module

theorem dist_midpoint_right (p q : P) : dist (Plane.midpoint p q) q = dist p q / 2 := by
  rw [dist_eq_norm, dist_eq_norm, midpoint_sub_right, norm_smul]
  norm_num; ring

theorem midpoint_comm' (p q : P) : Plane.midpoint p q = Plane.midpoint q p := by
  simp only [Plane.midpoint, add_comm]

section Geo

variable (u : Fin 2 → P) (s : Fin 2 → ℝ)

/-- The class robot `i` measures at the start. -/
noncomputable def kp (i : Fin 2) : ZMod 3 := kap (s i * dist (u i) (u (other i)))

/-- The offset of robot `i`. -/
noncomputable def dl (i : Fin 2) : ZMod 3 := kp u s i - kp u s (other i)

/-- The midpoint of the start. -/
noncomputable def mid : P := Plane.midpoint (u 0) (u 1)

theorem dl_other (i : Fin 2) : dl u s (other i) = - dl u s i := by
  simp only [dl, other_other]; ring

theorem dl_other_0 {i : Fin 2} (h : dl u s i = 0) : dl u s (other i) = 0 := by
  rw [dl_other, h, neg_zero]

theorem dl_other_1 {i : Fin 2} (h : dl u s i = 1) : dl u s (other i) = 2 := by
  rw [dl_other, h]; decide

theorem dl_other_2 {i : Fin 2} (h : dl u s i = 2) : dl u s (other i) = 1 := by
  rw [dl_other, h]; decide

theorem mid_eq (i : Fin 2) : Plane.midpoint (u i) (u (other i)) = mid u := by
  rcases fin_two' i with rfl | rfl
  · rfl
  · exact midpoint_comm' _ _

theorem dist_mid (i : Fin 2) : dist (mid u) (u (other i)) = dist (u i) (u (other i)) / 2 := by
  rw [← mid_eq u i, dist_midpoint_right]

variable {u}

theorem u_ne (hu : u 0 ≠ u 1) (i : Fin 2) : u i ≠ u (other i) := by
  rcases fin_two' i with rfl | rfl
  · exact hu
  · exact Ne.symm hu

theorem mid_ne (hu : u 0 ≠ u 1) (i : Fin 2) : mid u ≠ u (other i) := by
  intro h
  have h1 := dist_mid u i
  rw [h, dist_self] at h1
  have h2 : dist (u i) (u (other i)) ≠ 0 := dist_ne_zero.2 (u_ne hu i)
  apply h2; linarith

/-- The distance robot `i` measures on a snapshot of the start. -/
theorem kap_start {σ : ℝ} {cf : CF} {i : Fin 2} (h1 : (cf i).1 = u i)
    (h2 : (cf (other i)).1 = u (other i)) (hσ : σ = s i) : kap (gd σ cf i) = kp u s i := by
  simp only [gd, h1, h2, hσ, kp]

/-- The class robot `i` measures from the midpoint, the other robot at its start. -/
theorem kap_mid (hs : ∀ i, 0 < s i) (hu : u 0 ≠ u 1) {σ : ℝ} {cf : CF} {i : Fin 2}
    (h1 : (cf i).1 = mid u) (h2 : (cf (other i)).1 = u (other i)) (hσ : σ = s i) :
    kap (gd σ cf i) = kp u s i - 1 := by
  have hd : 0 < s i * dist (u i) (u (other i)) :=
    mul_pos (hs i) (dist_pos.2 (u_ne hu i))
  simp only [gd, h1, h2, hσ, dist_mid, kp]
  rw [show s i * (dist (u i) (u (other i)) / 2) = s i * dist (u i) (u (other i)) / 2 by ring]
  exact kap_half hd

/-- **At the midpoint, facing the other robot at its start with its phase colour, a robot of
offset `0` stays and shows `N`.** -/
theorem out_mid (hs : ∀ i, 0 < s i) (hu : u 0 ≠ u 1) {σ : ℝ} {cf : CF} {i : Fin 2}
    (hd : dl u s i = 0) (h1 : (cf i).1 = mid u) (h2 : (cf (other i)).1 = u (other i))
    (hc : (cf (other i)).2 = cC (kp u s (other i))) (hσ : σ = s i) (old : Fin 6) :
    gdest σ cf i = mid u ∧ gcol σ cf i old = cN := by
  have hne : (cf i).1 ≠ (cf (other i)).1 := by rw [h1, h2]; exact mid_ne hu i
  have hσ' : 0 < σ := hσ ▸ hs i
  have hk : kap (gd σ cf i) - kp u s (other i) = 2 := by
    rw [kap_mid s hs hu h1 h2 hσ]
    have : kp u s i - kp u s (other i) = 0 := hd
    calc kp u s i - 1 - kp u s (other i) = (kp u s i - kp u s (other i)) - 1 := by ring
      _ = 2 := by rw [this]; decide
  obtain ⟨-, -, h⟩ := gout_C hσ' hne hc old
  obtain ⟨hd', hc'⟩ := h hk
  exact ⟨hd'.trans h1, hc'⟩

theorem quiet_mid (hs : ∀ i, 0 < s i) (hu : u 0 ≠ u 1) {g : GS} {i : Fin 2}
    (hd : dl u s i = 0) (h1 : g.pos i = mid u) (h2 : g.pos (other i) = u (other i))
    (hc : g.col (other i) = cC (kp u s (other i))) : Quiet s i g := by
  unfold Quiet
  rw [(out_mid s hs hu (cf := cur g) hd h1 h2 hc rfl (g.col i)).1, h1]

end Geo

/-! ## HH: both robots go to the midpoint -/

section HHsec

variable (u : Fin 2 → P) (s : Fin 2 → ℝ)

/-- Robot `i` holds a snapshot that sends it to the midpoint showing `M`, at its start with its
phase colour. -/
def Pend (i : Fin 2) (g : GS) : Prop :=
  g.pos i = u i ∧ g.col i = cC (kp u s i) ∧
    ∃ σ cf, g.ph i = .looked σ cf ∧ gdest σ cf i = mid u ∧ gcol σ cf i (g.col i) = cM

/-- Robot `i` moves to `y` showing `M`. -/
def Mov (i : Fin 2) (y : P) (g : GS) : Prop := g.ph i = .moving y ∧ g.col i = cM

/-- Robot `i` is at the midpoint with null actions and quiet *Looks*. -/
def AtM (i : Fin 2) (g : GS) : Prop := AtNull i (mid u) g ∧ Quiet s i g

/-- **HH**: each robot is pending to the midpoint, moving to it, or at it. -/
def HH (g : GS) : Prop := ∀ i, Pend u s i g ∨ Mov i (mid u) g ∨ AtM u s i g

variable {u s}

theorem mov_congr {i : Fin 2} {y : P} {g g' : GS} (h : Mov i y g) (hc : g'.col i = g.col i)
    (hph : g'.ph i = g.ph i) : Mov i y g' := ⟨hph.trans h.1, hc.trans h.2⟩

theorem pend_congr {i : Fin 2} {g g' : GS} (h : Pend u s i g) (hp : g'.pos i = g.pos i)
    (hc : g'.col i = g.col i) (hph : g'.ph i = g.ph i) : Pend u s i g' := by
  obtain ⟨h1, h2, σ, cf, h3, h4, h5⟩ := h
  exact ⟨hp.trans h1, hc.trans h2, σ, cf, hph.trans h3, h4, hc ▸ h5⟩

/-- The robots' moves under HH, one event at a time. -/
theorem hh_step (hs : ∀ i, 0 < s i) (hu : u 0 ≠ u 1) (hd : ∀ i, dl u s i = 0) :
    ∀ g adv ev, GInv s g → AdvOk s adv → HH u s g →
      HH u s (gstep g adv ev) ∧ ∀ i, AtM u s i g → AtM u s i (gstep g adv ev) := by
  intro g adv ev hI hA hH
  -- the quiet *Looks* of a robot at the midpoint, after the step
  have hQ : ∀ i, AtM u s i g → AtNull i (mid u) (gstep g adv ev) →
      Quiet s i (gstep g adv ev) := by
    intro i hi hi'
    set g' := gstep g adv ev
    rcases hH (other i) with hp | hm | ha
    · -- the other robot is pending: its colour and place change only by its *Compute*
      by_cases hc : g'.col (other i) = g.col (other i) ∧ g'.pos (other i) = g.pos (other i)
      · exact quiet_mid s hs hu (hd i) hi'.1 (hc.2.trans hp.1) (hc.1.trans hp.2.1)
      · -- it computed: it shows `M`
        apply quiet_of_M
        obtain ⟨-, -, σ, cf, hl, -, hcM⟩ := hp
        rcases gstep_cases g adv ev with e | ⟨j, rfl, hj, e⟩ | ⟨j, σ', cf', rfl, hj, e⟩ |
          ⟨j, q, y, rfl, hj, hqs, e⟩ | ⟨j, y, rfl, hj, e⟩
        · exact absurd (by simp [g', e]) hc
        · exact absurd (by simp [g', e]) hc
        · by_cases hji : j = other i
          · subst hji
            rw [hl] at hj; simp only [GPh.looked.injEq] at hj; obtain ⟨rfl, rfl⟩ := hj
            simp [g', e, hcM]
          · exact absurd (by simp [g', e, Function.update_of_ne (Ne.symm hji)]) hc
        · by_cases hji : j = other i
          · subst hji; rw [hl] at hj; cases hj
          · exact absurd (by simp [g', e, Function.update_of_ne (Ne.symm hji)]) hc
        · by_cases hji : j = other i
          · subst hji; rw [hl] at hj; cases hj
          · exact absurd (by simp [g', e, Function.update_of_ne (Ne.symm hji)]) hc
    · -- the other robot moves showing `M`, or has just arrived at the midpoint
      rcases gstep_cases g adv ev with e | ⟨j, rfl, hj, e⟩ | ⟨j, σ', cf', rfl, hj, e⟩ |
        ⟨j, q, y, rfl, hj, hqs, e⟩ | ⟨j, y, rfl, hj, e⟩
      · exact quiet_of_M s (by simp [g', e, hm.2])
      · by_cases hji : j = other i
        · subst hji; rw [hm.1] at hj; cases hj
        · exact quiet_of_M s (by simp [g', e, hm.2])
      · by_cases hji : j = other i
        · subst hji; rw [hm.1] at hj; cases hj
        · exact quiet_of_M s (by simp [g', e, Function.update_of_ne (Ne.symm hji), hm.2])
      · exact quiet_of_M s (by simp [g', e, hm.2])
      · by_cases hji : j = other i
        · subst hji
          rw [hm.1] at hj; simp only [GPh.moving.injEq] at hj; subst hj
          apply quiet_of_same
          rw [hi'.1]; simp [g', e]
        · exact quiet_of_M s (by simp [g', e, hm.2])
    · -- both at the midpoint
      apply quiet_of_same
      rw [hi'.1, (atNull_step s hA ha.1 (fun _ => ha.2)).1]
  -- each robot
  have hAt : ∀ i, AtM u s i g → AtM u s i (gstep g adv ev) := fun i hi =>
    have h' := atNull_step s hA hi.1 (fun _ => hi.2)
    ⟨h', hQ i hi h'⟩
  refine ⟨fun i => ?_, hAt⟩
  rcases hH i with hp | hm | ha
  · rcases gstep_cases g adv ev with e | ⟨j, rfl, hj, e⟩ | ⟨j, σ', cf', rfl, hj, e⟩ |
      ⟨j, q, y, rfl, hj, hqs, e⟩ | ⟨j, y, rfl, hj, e⟩
    · rw [e]; exact Or.inl hp
    · by_cases hji : j = i
      · subst hji; obtain ⟨-, -, σ, cf, hl, -⟩ := hp; rw [hl] at hj; cases hj
      · rw [e]; exact Or.inl (pend_congr hp rfl rfl (by simp [Function.update_of_ne (Ne.symm hji)]))
    · by_cases hji : j = i
      · subst hji
        obtain ⟨-, -, σ, cf, hl, hdm, hcM⟩ := hp
        rw [hl] at hj; simp only [GPh.looked.injEq] at hj; obtain ⟨rfl, rfl⟩ := hj
        rw [e]; exact Or.inr (Or.inl ⟨by simp [hdm], by simp [hcM]⟩)
      · rw [e]
        exact Or.inl (pend_congr hp rfl (by simp [Function.update_of_ne (Ne.symm hji)])
          (by simp [Function.update_of_ne (Ne.symm hji)]))
    · by_cases hji : j = i
      · subst hji; obtain ⟨-, -, σ, cf, hl, -⟩ := hp; rw [hl] at hj; cases hj
      · rw [e]; exact Or.inl (pend_congr hp (by simp [Function.update_of_ne (Ne.symm hji)]) rfl rfl)
    · by_cases hji : j = i
      · subst hji; obtain ⟨-, -, σ, cf, hl, -⟩ := hp; rw [hl] at hj; cases hj
      · rw [e]
        exact Or.inl (pend_congr hp (by simp [Function.update_of_ne (Ne.symm hji)]) rfl
          (by simp [Function.update_of_ne (Ne.symm hji)]))
  · rcases gstep_cases g adv ev with e | ⟨j, rfl, hj, e⟩ | ⟨j, σ', cf', rfl, hj, e⟩ |
      ⟨j, q, y, rfl, hj, hqs, e⟩ | ⟨j, y, rfl, hj, e⟩
    · rw [e]; exact Or.inr (Or.inl hm)
    · by_cases hji : j = i
      · subst hji; rw [hm.1] at hj; cases hj
      · rw [e]; exact Or.inr (Or.inl (mov_congr hm rfl (by simp [Function.update_of_ne (Ne.symm hji)])))
    · by_cases hji : j = i
      · subst hji; rw [hm.1] at hj; cases hj
      · rw [e]
        exact Or.inr (Or.inl (mov_congr hm (by simp [Function.update_of_ne (Ne.symm hji)])
          (by simp [Function.update_of_ne (Ne.symm hji)])))
    · rw [e]; exact Or.inr (Or.inl hm)
    · by_cases hji : j = i
      · subst hji
        rw [hm.1] at hj; simp only [GPh.moving.injEq] at hj; subst hj
        have hat : AtNull j (mid u) (gstep g adv (.arrive j)) := by
          rw [e]; exact ⟨by simp, fun σ cf h => by simp at h, fun y h => by simp at h⟩
        refine Or.inr (Or.inr ⟨hat, ?_⟩)
        -- quiet at arrival: by the state of the other robot
        rcases hH (other j) with hp | hm' | ha
        · rw [e]
          exact quiet_mid s hs hu (hd j) (by simp) (by simpa using hp.1) (by simpa using hp.2.1)
        · rw [e]; exact quiet_of_M s (by simpa using hm'.2)
        · rw [e]; apply quiet_of_same; simp [ha.1.1]
      · rw [e]
        exact Or.inr (Or.inl (mov_congr hm rfl (by simp [Function.update_of_ne (Ne.symm hji)])))
  · exact Or.inr (Or.inr (hAt i ha))

/-- **HH ends gathered at the midpoint.** -/
theorem hh_reach (hs : ∀ i, 0 < s i) (hu : u 0 ≠ u 1) (hd : ∀ i, dl u s i = 0)
    (r : Run) (hF : r.Fair) (hR : RunOk s r) {t₀ : ℕ} (h : HH u s (gst r t₀)) :
    ReachG r t₀ := by
  have hstep := hh_step (u := u) (s := s) hs hu hd
  -- a robot that arrives in HH is at the midpoint
  have harr : ∀ (Q : GS → Prop), (∀ g adv ev, GInv s g → AdvOk s adv → HH u s g → Q g →
      Q (gstep g adv ev)) → ∀ i t₁, HH u s (gst r t₁) → Q (gst r t₁) →
      ∃ t ≥ t₁, HH u s (gst r t) ∧ Q (gst r t) ∧ AtM u s i (gst r t) := by
    intro Q hQ i t₁ h₁ hq₁
    exact exit_arrive s r hF hR i
      (M := fun g => HH u s g ∧ Q g)
      (L := fun g => HH u s g ∧ Q g ∧ AtM u s i g)
      (fun g adv ev hI hA ⟨hH, hq⟩ _ =>
        ⟨(hstep g adv ev hI hA hH).1, hQ g adv ev hI hA hH hq⟩)
      (fun g adv y hI hA ⟨hH, hq⟩ hy => by
        have hH' := (hstep g adv (.arrive i) hI hA hH).1
        refine ⟨hH', hQ g adv _ hI hA hH hq, ?_⟩
        have hidle := idle_after_arrive (adv := adv) hy
        rcases hH' i with ⟨-, -, σ, cf, hl, -⟩ | ⟨hm, -⟩ | ha
        · rw [hidle] at hl; cases hl
        · rw [hidle] at hm; cases hm
        · exact ha)
      ⟨h₁, hq₁⟩
  obtain ⟨t₁, ht₁, h₁, -, ha₀⟩ := harr (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) 0 t₀ h trivial
  obtain ⟨t₂, ht₂, -, ha₀', ha₁⟩ := harr (AtM u s 0)
    (fun g adv ev hI hA hH hq => (hstep g adv ev hI hA hH).2 0 hq) 1 t₁ h₁ ha₀
  refine ⟨t₂, by omega, mid u, fun i => ?_⟩
  rcases fin_two' i with rfl | rfl
  · exact ha₀'.1
  · exact ha₁.1

end HHsec

/-! ## HS: one robot goes to the midpoint, the other waits -/

/-- How one event changes a colour: only the robot's own *Compute* does. -/
theorem col_step (g : GS) (adv : PlaneAdv 2) (ev : Ev 2 P) (i : Fin 2) :
    (gstep g adv ev).col i = g.col i ∨
      ∃ σ cf, g.ph i = .looked σ cf ∧ ev = .compute i ∧
        (gstep g adv ev).col i = gcol σ cf i (g.col i) := by
  rcases gstep_cases g adv ev with e | ⟨j, rfl, hj, e⟩ | ⟨j, σ, cf, rfl, hj, e⟩ |
    ⟨j, q, y, rfl, hj, hqs, e⟩ | ⟨j, y, rfl, hj, e⟩ <;> rw [e]
  · exact Or.inl rfl
  · exact Or.inl rfl
  · by_cases hji : j = i
    · subst hji; exact Or.inr ⟨σ, cf, hj, rfl, by simp⟩
    · exact Or.inl (by simp [Function.update_of_ne (Ne.symm hji)])
  · exact Or.inl rfl
  · exact Or.inl rfl

section HSsec

variable (u : Fin 2 → P) (s : Fin 2 → ℝ)

/-- The waiting robot `w`: at its start with its phase colour, with null actions that keep its
colour. -/
def Wait (w : Fin 2) (g : GS) : Prop :=
  AtNull w (u w) g ∧ g.col w = cC (kp u s w) ∧
    ∀ σ cf, g.ph w = .looked σ cf → gcol σ cf w (g.col w) = cC (kp u s w)

/-- The robot `r` at the midpoint: null actions, showing `M` or `N`, every snapshot it holds
makes it show `N`. -/
def AtMN (r : Fin 2) (g : GS) : Prop :=
  AtNull r (mid u) g ∧ (g.col r = cM ∨ g.col r = cN) ∧
    ∀ σ cf, g.ph r = .looked σ cf → gcol σ cf r (g.col r) = cN

/-- **HS `r`**: `r` goes to (or is at) the midpoint, the other robot waits at its start; its
*Looks* are quiet until `r` shows `N`. -/
def HS (r : Fin 2) (g : GS) : Prop :=
  Wait u s (other r) g ∧ (g.col r ≠ cN → Quiet s (other r) g) ∧
    (Mov r (mid u) g ∨ AtMN u r g)

variable {u s}

theorem wait_congr {w : Fin 2} {g g' : GS} (h : Wait u s w g) (hp : g'.pos w = g.pos w)
    (hc : g'.col w = g.col w) (hph : g'.ph w = g.ph w) : Wait u s w g' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨atNull_congr h1 hp hph, hc.trans h2, fun σ cf hl => by rw [hc]; exact h3 σ cf (hph ▸ hl)⟩

theorem atMN_congr {r : Fin 2} {g g' : GS} (h : AtMN u r g) (hp : g'.pos r = g.pos r)
    (hc : g'.col r = g.col r) (hph : g'.ph r = g.ph r) : AtMN u r g' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨atNull_congr h1 hp hph, hc ▸ h2, fun σ cf hl => by rw [hc]; exact h3 σ cf (hph ▸ hl)⟩

/-- **The waiting robot sees `N`: it becomes the chaser.** -/
theorem hs_look_N (hs : ∀ i, 0 < s i) (hu : u 0 ≠ u 1) {r : Fin 2} (hd : dl u s r = 0)
    {g : GS} {adv : PlaneAdv 2} (hA : AdvOk s adv) (h : HS u s r g) (hN : g.col r = cN)
    (hidle : g.ph (other r) = .idle) :
    Chase s (other r) (mid u) (gstep g adv (.look (other r))) := by
  obtain ⟨⟨hw, hcw, -⟩, -, hr⟩ := h
  have hat : AtMN u r g := by
    rcases hr with ⟨-, hc⟩ | ha
    · rw [hc] at hN; exact absurd hN (by decide)
    · exact ha
  have hoo : other (other r) = r := other_other r
  have e : gstep g adv (.look (other r)) =
      { g with ph := Function.update g.ph (other r) (.looked ((adv.frames (other r)).scale) (cur g)) } := by
    simp [gstep, hidle]; rfl
  rw [e]
  have hne : (cur g (other r)).1 ≠ (cur g (other (other r))).1 := by
    simp only [cur, hoo, hw.1, hat.1.1]
    exact (mid_ne hu r).symm
  have hσ : 0 < (adv.frames (other r)).scale := (adv.frames (other r)).scale_pos
  have hcN : (cur g (other (other r))).2 = cN := by simp [cur, hoo, hN]
  refine ⟨?_, ?_, Or.inl ⟨(adv.frames (other r)).scale, cur g, by simp, ?_, ?_⟩⟩
  · rw [hoo]; exact atNull_congr hat.1 rfl (by simp [Function.update_of_ne (other_ne r).symm])
  · rw [hoo]
    exact quiet_mid s hs hu hd hat.1.1 (by simpa using hw.1) (by simpa using hcw)
  · rw [gdest_N hσ hne hcN]; simp [cur, hoo, hat.1.1]
  · simp only [upd_self_other, Function.update_self]
    exact gcol_N hσ hne hcN _

theorem hs_step (hs : ∀ i, 0 < s i) (hu : u 0 ≠ u 1) {r : Fin 2} (hd : dl u s r = 0) :
    Pres s (HS u s r) (Chase s (other r) (mid u)) := by
  intro g adv ev hI hA hH hnL
  obtain ⟨hW, hQw, hr⟩ := hH
  have hoo : other (other r) = r := other_other r
  have hro : r ≠ other r := (other_ne r).symm
  rcases gstep_cases g adv ev with e | ⟨j, rfl, hj, e⟩ | ⟨j, σ, cf, rfl, hj, e⟩ |
    ⟨j, q, y, rfl, hj, hqs, e⟩ | ⟨j, y, rfl, hj, e⟩
  · rw [e]; exact ⟨hW, hQw, hr⟩
  · -- a *Look*
    by_cases hjr : j = r
    · subst hjr
      rcases hr with hm | ha
      · rw [hm.1] at hj; cases hj
      · have hat' : AtNull j (mid u) (gstep g adv (.look j)) :=
          atNull_step s hA ha.1 (fun _ => quiet_mid s hs hu hd ha.1.1
            (by simpa using hW.1.1) (by simpa using hW.2.1))
        rw [e] at hat' ⊢
        refine ⟨wait_congr hW rfl rfl (by simp), fun hc => quiet_congr s (hQw hc) rfl
          (by rw [hoo]) (by rw [hoo]), Or.inr ⟨hat', ha.2.1, fun σ cf hl => ?_⟩⟩
        simp only [Function.update_self, GPh.looked.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        rw [hA j]
        exact (out_mid s hs hu hd (cf := cur g) ha.1.1 (by simpa [cur] using hW.1.1)
          (by simpa [cur] using hW.2.1) rfl _).2
    · have hjw : j = other r := other_eq_iff.1 hjr
      subst hjw
      by_cases hN : g.col r = cN
      · exact absurd (hs_look_N hs hu hd hA ⟨hW, hQw, hr⟩ hN hj) hnL
      · have hQ := hQw hN
        have hcM : g.col r = cM := by
          rcases hr with hm | ha
          · exact hm.2
          · rcases ha.2.1 with h | h
            · exact h
            · exact absurd h hN
        have hw' := atNull_step s (ev := .look (other r)) hA hW.1 (fun _ => hQ)
        rw [e] at hw' ⊢
        refine ⟨⟨hw', hW.2.1, fun σ cf hl => ?_⟩, fun _ => quiet_congr s hQ rfl (by rw [hoo])
          (by rw [hoo]), ?_⟩
        · simp only [Function.update_self, GPh.looked.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          exact gcol_eq_of_M _ _ _ (by simp [cur, hoo, hcM]) _ |>.trans hW.2.1
        · rcases hr with hm | ha
          · exact Or.inl (mov_congr hm rfl (by simp [Function.update_of_ne hro]))
          · exact Or.inr (atMN_congr ha rfl rfl (by simp [Function.update_of_ne hro]))
  · -- a *Compute*
    by_cases hjr : j = r
    · subst hjr
      rcases hr with hm | ha
      · rw [hm.1] at hj; cases hj
      · have hat' : AtNull j (mid u) (gstep g adv (.compute j)) :=
          atNull_step s hA ha.1 (fun h => by rw [h] at hj; cases hj)
        have hcN := ha.2.2 σ cf hj
        rw [e] at hat' ⊢
        refine ⟨wait_congr hW rfl (by simp) (by simp), fun hc => absurd (by simp [hcN]) hc,
          Or.inr ⟨hat', Or.inr (by simp [hcN]), fun σ' cf' hl => by simp at hl⟩⟩
    · have hjw : j = other r := other_eq_iff.1 hjr
      subst hjw
      have hw' := atNull_step s (ev := .compute (other r)) hA hW.1 (fun h => by rw [h] at hj; cases hj)
      have hcw := hW.2.2 σ cf hj
      rw [e] at hw' ⊢
      refine ⟨⟨hw', by simp [hcw], fun σ' cf' hl => by simp at hl⟩, fun hc => ?_, ?_⟩
      · have hc' : g.col r ≠ cN := by simpa [Function.update_of_ne hro] using hc
        exact quiet_congr s (hQw hc') rfl (by rw [hoo]) (by rw [hoo]; simp [Function.update_of_ne hro])
      · rcases hr with hm | ha
        · exact Or.inl (mov_congr hm (by simp [Function.update_of_ne hro])
            (by simp [Function.update_of_ne hro]))
        · exact Or.inr (atMN_congr ha rfl (by simp [Function.update_of_ne hro])
            (by simp [Function.update_of_ne hro]))
  · -- a progress
    by_cases hjr : j = r
    · subst hjr
      rcases hr with hm | ha
      · rw [e]
        refine ⟨wait_congr hW (by simp) rfl rfl, fun _ => quiet_of_M s (by rw [hoo]; exact hm.2),
          Or.inl hm⟩
      · have hat' : AtNull j (mid u) (gstep g adv (.progress j q)) :=
          atNull_step s hA ha.1 (fun h => by rw [h] at hj; cases hj)
        have hq : q = g.pos j := by
          have := ha.1.2.2 y hj; rw [ha.1.1, this] at hqs; rw [ha.1.1]; exact mem_segment_same hqs
        have hgg : ({ g with pos := Function.update g.pos j q } : GS) = g := by
          rw [hq, update_same_eq]
        rw [e, hgg]
        exact ⟨hW, hQw, Or.inr ha⟩
    · have hjw : j = other r := other_eq_iff.1 hjr
      subst hjw
      have hq : q = g.pos (other r) := by
        have := hW.1.2.2 y hj; rw [hW.1.1, this] at hqs; rw [hW.1.1]; exact mem_segment_same hqs
      have hgg : ({ g with pos := Function.update g.pos (other r) q } : GS) = g := by
        rw [hq, update_same_eq]
      rw [e, hgg]
      exact ⟨hW, hQw, hr⟩
  · -- an arrival
    by_cases hjr : j = r
    · subst hjr
      rcases hr with hm | ha
      · rw [hm.1] at hj; simp only [GPh.moving.injEq] at hj; subst hj
        rw [e]
        refine ⟨wait_congr hW (by simp) rfl (by simp), fun _ => quiet_of_M s (by rw [hoo]; exact hm.2),
          Or.inr ⟨⟨by simp, fun σ cf h => by simp at h, fun y h => by simp at h⟩,
            Or.inl hm.2, fun σ cf h => by simp at h⟩⟩
      · have hy := ha.1.2.2 y hj
        have hat' : AtNull j (mid u) (gstep g adv (.arrive j)) :=
          atNull_step s hA ha.1 (fun h => by rw [h] at hj; cases hj)
        rw [e] at hat' ⊢
        have hp : Function.update g.pos j y = g.pos := by rw [hy, ← ha.1.1, update_same_eq]
        refine ⟨wait_congr hW (by simp) rfl (by simp), fun hc => ?_,
          Or.inr ⟨hat', ha.2.1, fun σ cf h => by simp at h⟩⟩
        exact quiet_congr s (hQw hc) (by simp) (by rw [hoo]; simp [hy, ha.1.1]) (by rw [hoo])
    · have hjw : j = other r := other_eq_iff.1 hjr
      subst hjw
      have hy := hW.1.2.2 y hj
      have hw' := atNull_step s (ev := .arrive (other r)) hA hW.1 (fun h => by rw [h] at hj; cases hj)
      rw [e] at hw' ⊢
      refine ⟨⟨hw', hW.2.1, fun σ cf h => by simp at h⟩, fun hc => ?_, ?_⟩
      · exact quiet_congr s (hQw hc) (by simp [hy, hW.1.1]) (by rw [hoo]; simp) (by rw [hoo])
      · rcases hr with hm | ha
        · exact Or.inl (mov_congr hm rfl (by simp [Function.update_of_ne hro]))
        · exact Or.inr (atMN_congr ha (by simp [Function.update_of_ne hro]) rfl
            (by simp [Function.update_of_ne hro]))

/-- **HS ends gathered**: `r` shows `N` at its next *Compute*, then the waiting robot's next
*Look* makes it the chaser. -/
theorem hs_reach (hs : ∀ i, 0 < s i) (hu : u 0 ≠ u 1) {r : Fin 2} (hd : dl u s r = 0)
    (run : Run) (hF : run.Fair) (hR : RunOk s run) {t₀ : ℕ} (h : HS u s r (gst run t₀)) :
    ReachG run t₀ := by
  have hP := hs_step (u := u) (s := s) hs hu hd
  obtain ⟨t₁, ht₁, hL⟩ := exit_compute s run hF hR r
    (M := HS u s r) (L := fun g => Chase s (other r) (mid u) g ∨ (HS u s r g ∧ g.col r = cN))
    (fun g adv ev hI hA hH hnL => hP g adv ev hI hA hH (fun hc => hnL (Or.inl hc)))
    (fun g adv σ cf hI hA hH hl => by
      by_cases hc : Chase s (other r) (mid u) (gstep g adv (.compute r))
      · exact Or.inl hc
      · refine Or.inr ⟨hP g adv _ hI hA hH hc, ?_⟩
        have ha : AtMN u r g := by
          rcases hH.2.2 with hm | ha
          · rw [hm.1] at hl; cases hl
          · exact ha
        simp only [gstep, hl, Function.update_self]
        exact ha.2.2 σ cf hl)
    h
  rcases hL with hc | ⟨hH, hN⟩
  · exact reachG_of ht₁ (chase_reach s run hF hR hc)
  obtain ⟨t₂, ht₂, hc⟩ := exit_look s run hF hR (other r)
    (M := fun g => HS u s r g ∧ g.col r = cN) (L := Chase s (other r) (mid u))
    (fun g adv ev hI hA ⟨hH, hN⟩ hnL => by
      refine ⟨hP g adv ev hI hA hH hnL, ?_⟩
      rcases col_step g adv ev r with hc | ⟨σ, cf, hl, -, hc⟩
      · rw [hc, hN]
      · rw [hc]
        rcases hH.2.2 with hm | ha
        · rw [hm.1] at hl; cases hl
        · exact ha.2.2 σ cf hl)
    (fun g adv hI hA ⟨hH, hN⟩ hidle => hs_look_N hs hu hd hA hH hN hidle)
    ⟨hH, hN⟩
  exact reachG_of (le_trans ht₁ ht₂) (chase_reach s run hF hR hc)

end HSsec

/-! ## Pre: nobody has moved -/

section Presec

variable (u : Fin 2 → P) (s : Fin 2 → ℝ)

/-- The colours robot `i` may show before anybody moves. -/
def Allowed (i : Fin 2) (c : Fin 6) : Prop :=
  c = cI ∨ c = cC (kp u s i) ∨ (c = cN ∧ dl u s i = 2)

/-- The phase of robot `i` before anybody moves: waiting, a null move, or a snapshot of the start
in which the other robot shows an allowed colour (and, if it is not `I`, the other robot no longer
shows `I`). -/
def PrePh (i : Fin 2) (g : GS) : Prop :=
  g.ph i = .idle ∨ g.ph i = .moving (u i) ∨
    ∃ σ cf, g.ph i = .looked σ cf ∧ (cf (other i)).1 = u (other i) ∧
      Allowed u s (other i) (cf (other i)).2 ∧ ((cf (other i)).2 ≠ cI → g.col (other i) ≠ cI)

/-- **Pre**: both robots at their start, allowed colours, phases of `PrePh`. -/
def Pre (g : GS) : Prop := ∀ i, g.pos i = u i ∧ Allowed u s i (g.col i) ∧ PrePh u s i g

/-- The first guarded move has been computed. -/
def PreExit (g : GS) : Prop :=
  (∃ a, Chase s a (u (other a)) g) ∨ ((∀ i, dl u s i = 0) ∧ HH u s g) ∨
    (∃ r, dl u s r = 0 ∧ HS u s r g)

variable {u s}

theorem dl_all_zero {i : Fin 2} (h : dl u s i = 0) : ∀ k, dl u s k = 0 := by
  intro k
  rcases eq_or_eq_other i k with rfl | rfl
  · exact h
  · exact dl_other_0 u s h

/-- The outcome for robot `k` of a snapshot of the start in which robot `j = other k` shows an
allowed colour, when the action is not null: `j` has offset `2` only if it may show `N`. -/
theorem pre_other_null (hs : ∀ i, 0 < s i) (hu : u 0 ≠ u 1) {k : Fin 2} {σ : ℝ} {cf : CF}
    (h1 : (cf k).1 = u k) (h2 : (cf (other k)).1 = u (other k)) (hσ : σ = s k)
    (hal : Allowed u s (other k) (cf (other k)).2) (hdk : dl u s k = 2 ∨ (cf (other k)).2 = cI)
    (hnN : (cf (other k)).2 = cN → False) :
    gdest σ cf k = u k := by
  have hne : (cf k).1 ≠ (cf (other k)).1 := by rw [h1, h2]; exact u_ne hu k
  have hσ' : 0 < σ := hσ ▸ hs k
  rcases hal with hc | hc | ⟨hc, -⟩
  · rw [gdest_I hσ' hne hc, h1]
  · rcases hdk with hdk | hdk
    · obtain ⟨-, -, h⟩ := gout_C hσ' hne hc cI
      rw [(h (by rw [kap_start s h1 h2 hσ]; simpa [dl, other_other] using hdk)).1, h1]
    · rw [hdk] at hc; exact absurd hc.symm (cC_ne_cI _)
  · exact absurd hc hnN

/-- **The first move to the other robot is a chase.** -/
theorem chase_of_pre (hs : ∀ i, 0 < s i) (hu : u 0 ≠ u 1) {g g' : GS} {j : Fin 2}
    (hP : Pre u s g) (hI : GInv s g) (hd : dl u s j = 1)
    (hpos : g'.pos = g.pos) (hco : g'.col (other j) = g.col (other j))
    (hpho : g'.ph (other j) = g.ph (other j))
    (hmj : g'.ph j = .moving (u (other j))) (hcj : g'.col j = cM) :
    Chase s j (u (other j)) g' := by
  have hoo : other (other j) = j := other_other j
  obtain ⟨hpo, -, hph⟩ := hP (other j)
  refine ⟨⟨by rw [hpos]; exact hpo, fun σ cf hl => ?_, fun y hm => ?_⟩,
    quiet_of_M s (by rw [hoo]; exact hcj), Or.inr ⟨hmj, hcj⟩⟩
  · rw [hpho] at hl
    obtain ⟨hcf, hσ⟩ := hI _ σ cf hl
    rcases hph with h | h | ⟨σ', cf', h, h2, hal, -⟩
    · rw [h] at hl; cases hl
    · rw [h] at hl; cases hl
    · rw [h] at hl; simp only [GPh.looked.injEq] at hl; obtain ⟨rfl, rfl⟩ := hl
      rw [hoo] at h2 hal
      refine pre_other_null hs hu (by rw [hcf, hpo]) (by rw [hoo]; exact h2) hσ
        (by rw [hoo]; exact hal) ?_ ?_
      · rcases hal with hc | hc | ⟨hc, hd2⟩
        · exact Or.inr (by rw [hoo]; exact hc)
        · exact Or.inl (dl_other_1 u s hd)
        · rw [hd] at hd2; exact absurd hd2 (by decide)
      · intro hc; rw [hoo] at hc
        rcases hal with hc' | hc' | ⟨-, hd2⟩
        · rw [hc] at hc'; exact absurd hc' (by decide)
        · rw [hc] at hc'; exact absurd hc'.symm (cC_ne_cN _)
        · rw [hd] at hd2; exact absurd hd2 (by decide)
  · rw [hpho] at hm
    rcases hph with h | h | ⟨σ', cf', h, -⟩
    · rw [h] at hm; cases hm
    · rw [h] at hm; simp only [GPh.moving.injEq] at hm; exact hm.symm
    · rw [h] at hm; cases hm

/-- **The first midpoint move**: HH if the other robot holds a snapshot with `j`'s phase colour,
HS otherwise. -/
theorem hh_hs_of_pre (hs : ∀ i, 0 < s i) (hu : u 0 ≠ u 1) {g g' : GS} {j : Fin 2}
    (hP : Pre u s g) (hI : GInv s g) (hd : dl u s j = 0) (hco' : g.col (other j) ≠ cI)
    (hpos : g'.pos = g.pos) (hco : g'.col (other j) = g.col (other j))
    (hpho : g'.ph (other j) = g.ph (other j))
    (hmj : g'.ph j = .moving (mid u)) (hcj : g'.col j = cM) :
    HH u s g' ∨ HS u s j g' := by
  have hoo : other (other j) = j := other_other j
  have hdo : dl u s (other j) = 0 := dl_other_0 u s hd
  obtain ⟨hpo, halo, hph⟩ := hP (other j)
  have hcolo : g.col (other j) = cC (kp u s (other j)) := by
    rcases halo with h | h | ⟨-, h⟩
    · exact absurd h hco'
    · exact h
    · rw [hdo] at h; exact absurd h (by decide)
  have hσo := hs (other j)
  have hne : u (other j) ≠ u j := by have := u_ne hu (other j); rwa [hoo] at this
  rcases hph with h | h | ⟨σ, cf, h, h2, hal, -⟩
  · -- the other robot waits
    right
    refine ⟨⟨⟨by rw [hpos]; exact hpo, fun σ cf hl => ?_, fun y hm => ?_⟩, by rw [hco]; exact hcolo,
      fun σ cf hl => ?_⟩, fun _ => quiet_of_M s (by rw [hoo]; exact hcj), Or.inl ⟨hmj, hcj⟩⟩
    all_goals (rw [hpho, h] at *; first | cases hl | cases hm)
  · right
    refine ⟨⟨⟨by rw [hpos]; exact hpo, fun σ cf hl => ?_, fun y hm => ?_⟩, by rw [hco]; exact hcolo,
      fun σ cf hl => ?_⟩, fun _ => quiet_of_M s (by rw [hoo]; exact hcj), Or.inl ⟨hmj, hcj⟩⟩
    · rw [hpho, h] at hl; cases hl
    · rw [hpho, h] at hm; simp only [GPh.moving.injEq] at hm; exact hm.symm
    · rw [hpho, h] at hl; cases hl
  · obtain ⟨hcf, hσ⟩ := hI _ σ cf h
    rw [hoo] at h2 hal
    have h1 : (cf (other j)).1 = u (other j) := by rw [hcf, hpo]
    have h2' : (cf (other (other j))).1 = u (other (other j)) := by rw [hoo]; exact h2
    have hne' : (cf (other j)).1 ≠ (cf (other (other j))).1 := by rw [h1, h2', hoo]; exact hne
    have hσ' : 0 < σ := hσ ▸ hσo
    rcases hal with hc | hc | ⟨-, hd2⟩
    · -- it saw `I`: it waits
      have hc' : (cf (other (other j))).2 = cI := by rw [hoo]; exact hc
      right
      refine ⟨⟨⟨by rw [hpos]; exact hpo, fun σ' cf' hl => ?_, fun y hm => ?_⟩,
        by rw [hco]; exact hcolo, fun σ' cf' hl => ?_⟩,
        fun _ => quiet_of_M s (by rw [hoo]; exact hcj), Or.inl ⟨hmj, hcj⟩⟩
      · rw [hpho, h] at hl; simp only [GPh.looked.injEq] at hl; obtain ⟨rfl, rfl⟩ := hl
        rw [gdest_I hσ' hne' hc', h1]
      · rw [hpho, h] at hm; cases hm
      · rw [hpho, h] at hl; simp only [GPh.looked.injEq] at hl; obtain ⟨rfl, rfl⟩ := hl
        rw [gcol_I hσ' hne' hc', kap_start s h1 h2' hσ]
    · -- it saw `j`'s phase colour: offset 0, it goes to the midpoint too
      have hc' : (cf (other (other j))).2 = cC (kp u s (other (other j))) := by rw [hoo]; exact hc
      have hk : kap (gd σ cf (other j)) - kp u s (other (other j)) = 0 := by
        rw [kap_start s h1 h2' hσ]; exact hdo
      obtain ⟨h0, -, -⟩ := gout_C hσ' hne' hc' (g.col (other j))
      obtain ⟨hdm, hcm⟩ := h0 hk
      left
      intro i
      rcases eq_or_eq_other j i with rfl | rfl
      · exact Or.inr (Or.inl ⟨hmj, hcj⟩)
      · left
        refine ⟨by rw [hpos]; exact hpo, by rw [hco]; exact hcolo, σ, cf, by rw [hpho, h], ?_,
          by rw [hco]; exact hcm⟩
        have hm := mid_eq u (other j)
        rw [hoo] at hm
        rw [hdm, h1, h2', hoo]; exact hm
    · rw [hd] at hd2; exact absurd hd2 (by decide)

/-- **A *Compute* before anybody moves**: either the first guarded move, or the state stays in
Pre with a colour other than `I`, and then the robot saw `I` or has offset `2`. -/
theorem pre_compute (hs : ∀ i, 0 < s i) (hu : u 0 ≠ u 1) {g : GS} {adv : PlaneAdv 2} {j : Fin 2}
    {σ : ℝ} {cf : CF} (hP : Pre u s g) (hI : GInv s g) (hl : g.ph j = .looked σ cf) :
    PreExit u s (gstep g adv (.compute j)) ∨
      (Pre u s (gstep g adv (.compute j)) ∧ (gstep g adv (.compute j)).col j ≠ cI ∧
        ((cf (other j)).2 = cI ∨ dl u s j = 2)) := by
  have hoo : other (other j) = j := other_other j
  have hjo : j ≠ other j := (other_ne j).symm
  have e : gstep g adv (.compute j) =
      { g with col := Function.update g.col j (gcol σ cf j (g.col j))
               ph := Function.update g.ph j (.moving (gdest σ cf j)) } := by simp [gstep, hl]
  obtain ⟨hcf, hσ⟩ := hI j σ cf hl
  obtain ⟨hpj, -, hphj⟩ := hP j
  have hseen : (cf (other j)).1 = u (other j) ∧ Allowed u s (other j) (cf (other j)).2 ∧
      ((cf (other j)).2 ≠ cI → g.col (other j) ≠ cI) := by
    rcases hphj with h | h | ⟨σ', cf', h, h2, hal, hni⟩
    · rw [h] at hl; cases hl
    · rw [h] at hl; cases hl
    · rw [h] at hl; simp only [GPh.looked.injEq] at hl; obtain ⟨rfl, rfl⟩ := hl
      exact ⟨h2, hal, hni⟩
  obtain ⟨h2, hal, hni⟩ := hseen
  have h1 : (cf j).1 = u j := by rw [hcf, hpj]
  have hne : (cf j).1 ≠ (cf (other j)).1 := by rw [h1, h2]; exact u_ne hu j
  have hσ' : 0 < σ := hσ ▸ hs j
  have hk : kap (gd σ cf j) = kp u s j := kap_start s h1 h2 hσ
  -- the state stays in Pre when `j` makes a null move with a non-`I` colour it may show
  have hstay : ∀ c, gdest σ cf j = u j → gcol σ cf j (g.col j) = c → Allowed u s j c → c ≠ cI →
      Pre u s (gstep g adv (.compute j)) ∧ (gstep g adv (.compute j)).col j ≠ cI := by
    intro c hdj hcj hal' hnI
    rw [e]
    refine ⟨fun i => ?_, by simp [hcj, hnI]⟩
    by_cases hij : i = j
    · subst hij
      exact ⟨hpj, by simp [hcj, hal'], Or.inr (Or.inl (by simp [hdj]))⟩
    · obtain rfl : i = other j := other_eq_iff.1 hij
      obtain ⟨hpo, halo, hpho⟩ := hP (other j)
      refine ⟨hpo, by simpa [Function.update_of_ne hjo.symm] using halo, ?_⟩
      rcases hpho with h | h | ⟨σ'', cf'', h, h2'', hal'', -⟩
      · exact Or.inl (by simp [Function.update_of_ne hjo.symm, h])
      · exact Or.inr (Or.inl (by simp [Function.update_of_ne hjo.symm, h]))
      · refine Or.inr (Or.inr ⟨σ'', cf'', by simp [Function.update_of_ne hjo.symm, h], h2'', hal'',
          fun _ => ?_⟩)
        rw [hoo]; simp [hcj, hnI]
  have hpos' : (gstep g adv (.compute j)).pos = g.pos := by rw [e]
  have hco' : (gstep g adv (.compute j)).col (other j) = g.col (other j) := by
    rw [e]; simp [Function.update_of_ne hjo.symm]
  have hpho' : (gstep g adv (.compute j)).ph (other j) = g.ph (other j) := by
    rw [e]; simp [Function.update_of_ne hjo.symm]
  rcases hal with hc | hc | ⟨hc, hdo⟩
  · -- saw `I`
    right
    refine ⟨(hstay _ (by rw [gdest_I hσ' hne hc, h1]) (gcol_I hσ' hne hc _)
      (Or.inr (Or.inl (by rw [hk]))) (cC_ne_cI _)).1, (hstay _ (by rw [gdest_I hσ' hne hc, h1])
      (gcol_I hσ' hne hc _) (Or.inr (Or.inl (by rw [hk]))) (cC_ne_cI _)).2, Or.inl hc⟩
  · -- saw the phase colour: by the offset
    obtain ⟨H0, H1, H2⟩ := gout_C hσ' hne hc (g.col j)
    rw [hk] at H0 H1 H2
    rcases zmod3_cases (dl u s j) with hd | hd | hd
    · obtain ⟨hdm, hcm⟩ := H0 hd
      have hco'' : g.col (other j) ≠ cI := hni (by rw [hc]; exact cC_ne_cI _)
      left
      rcases hh_hs_of_pre hs hu hP hI hd hco'' hpos' hco' hpho'
        (by rw [e]; simp [hdm, h1, h2, mid_eq]) (by rw [e]; simp [hcm]) with hH | hS
      · exact Or.inr (Or.inl ⟨dl_all_zero hd, hH⟩)
      · exact Or.inr (Or.inr ⟨j, hd, hS⟩)
    · obtain ⟨hdm, hcm⟩ := H1 hd
      exact Or.inl (Or.inl ⟨j, chase_of_pre hs hu hP hI hd hpos' hco' hpho'
        (by rw [e]; simp [hdm, h2]) (by rw [e]; simp [hcm])⟩)
    · obtain ⟨hdm, hcm⟩ := H2 hd
      right
      obtain ⟨hp1, hp2⟩ := hstay cN (by rw [hdm, h1]) hcm (Or.inr (Or.inr ⟨rfl, hd⟩)) (by decide)
      exact ⟨hp1, hp2, Or.inr hd⟩
  · -- saw `N`: the other robot has offset 2, so `j` has offset 1
    have hd : dl u s j = 1 := by
      have := dl_other_2 u s hdo; rwa [hoo] at this
    left
    exact Or.inl ⟨j, chase_of_pre hs hu hP hI hd hpos' hco' hpho'
      (by rw [e]; simp [gdest_N hσ' hne hc, h2]) (by rw [e]; simp [gcol_N hσ' hne hc])⟩

/-- **Pre is preserved until the first guarded move.** -/
theorem pre_step (hs : ∀ i, 0 < s i) (hu : u 0 ≠ u 1) :
    ∀ g adv ev, GInv s g → AdvOk s adv → Pre u s g →
      Pre u s (gstep g adv ev) ∨ PreExit u s (gstep g adv ev) := by
  intro g adv ev hI hA hP
  rcases gstep_cases g adv ev with e | ⟨j, rfl, hj, e⟩ | ⟨j, σ, cf, rfl, hj, e⟩ |
    ⟨j, q, y, rfl, hj, hqs, e⟩ | ⟨j, y, rfl, hj, e⟩
  · rw [e]; exact Or.inl hP
  · left
    rw [e]
    have hjo : j ≠ other j := (other_ne j).symm
    intro i
    by_cases hij : i = j
    · subst hij
      obtain ⟨hp, hal, -⟩ := hP i
      obtain ⟨hpo, halo, -⟩ := hP (other i)
      exact ⟨hp, hal, Or.inr (Or.inr ⟨(adv.frames i).scale, cur g, by simp, by simp [cur, hpo],
        by simpa [cur] using halo, fun h => by simpa [cur] using h⟩)⟩
    · obtain rfl : i = other j := other_eq_iff.1 hij
      obtain ⟨hp, hal, hph⟩ := hP (other j)
      refine ⟨hp, hal, ?_⟩
      rcases hph with h | h | ⟨σ, cf, h, h2, hal', hni⟩
      · exact Or.inl (by simp [Function.update_of_ne hjo.symm, h])
      · exact Or.inr (Or.inl (by simp [Function.update_of_ne hjo.symm, h]))
      · exact Or.inr (Or.inr ⟨σ, cf, by simp [Function.update_of_ne hjo.symm, h], h2, hal', hni⟩)
  · rcases pre_compute (adv := adv) hs hu hP hI hj with h | ⟨h, -⟩
    · exact Or.inr h
    · exact Or.inl h
  · left
    obtain ⟨hp, -, hph⟩ := hP j
    have hy : y = u j := by
      rcases hph with h | h | ⟨σ, cf, h, -⟩
      · rw [h] at hj; cases hj
      · rw [h] at hj; simp only [GPh.moving.injEq] at hj; exact hj.symm
      · rw [h] at hj; cases hj
    have hq : q = g.pos j := by rw [hp, hy] at hqs; rw [hp]; exact mem_segment_same hqs
    rw [e, hq, update_same_eq]
    exact hP
  · left
    obtain ⟨hp, -, hph⟩ := hP j
    have hy : y = u j := by
      rcases hph with h | h | ⟨σ, cf, h, -⟩
      · rw [h] at hj; cases hj
      · rw [h] at hj; simp only [GPh.moving.injEq] at hj; exact hj.symm
      · rw [h] at hj; cases hj
    rw [e]
    have hjo : j ≠ other j := (other_ne j).symm
    intro i
    by_cases hij : i = j
    · subst hij
      exact ⟨by simp [hy], (hP i).2.1, Or.inl (by simp)⟩
    · obtain rfl : i = other j := other_eq_iff.1 hij
      obtain ⟨hp', hal, hph'⟩ := hP (other j)
      refine ⟨by simp [Function.update_of_ne hjo.symm, hp'], hal, ?_⟩
      rcases hph' with h | h | ⟨σ, cf, h, h2, hal', hni⟩
      · exact Or.inl (by simp [Function.update_of_ne hjo.symm, h])
      · exact Or.inr (Or.inl (by simp [Function.update_of_ne hjo.symm, h]))
      · exact Or.inr (Or.inr ⟨σ, cf, by simp [Function.update_of_ne hjo.symm, h], h2, hal', hni⟩)

end Presec

/-! ## Pre ends: the first guarded move -/

section Reach

variable {u : Fin 2 → P} {s : Fin 2 → ℝ}

theorem preExit_reach (hs : ∀ i, 0 < s i) (hu : u 0 ≠ u 1) (r : Run) (hF : r.Fair)
    (hR : RunOk s r) {t₀ : ℕ} (h : PreExit u s (gst r t₀)) : ReachG r t₀ := by
  rcases h with ⟨a, hc⟩ | ⟨hd, hH⟩ | ⟨rr, hd, hS⟩
  · exact chase_reach s r hF hR hc
  · exact hh_reach hs hu hd r hF hR hH
  · exact hs_reach hs hu hd r hF hR hS

/-- A colour other than `I` stays so in Pre. -/
theorem pre_col_ne_I (hs : ∀ i, 0 < s i) (hu : u 0 ≠ u 1) {g : GS} {adv : PlaneAdv 2}
    {ev : Ev 2 P} {k : Fin 2} (hI : GInv s g) (hP : Pre u s g) (hk : g.col k ≠ cI)
    (hn : ¬ PreExit u s (gstep g adv ev)) : (gstep g adv ev).col k ≠ cI := by
  rcases col_step g adv ev k with hc | ⟨σ, cf, hl, rfl, -⟩
  · rw [hc]; exact hk
  · rcases pre_compute (adv := adv) hs hu hP hI hl with h | ⟨-, h, -⟩
    · exact absurd h hn
    · exact h

/-- **Pre ends**: pick the robot `i` whose offset is not `2`; once the other robot shows a colour
other than `I`, the next *Look* and *Compute* of `i` is the first guarded move. -/
theorem pre_reach (hs : ∀ i, 0 < s i) (hu : u 0 ≠ u 1) (r : Run) (hF : r.Fair)
    (hR : RunOk s r) {t₀ : ℕ} (h : Pre u s (gst r t₀)) : ReachG r t₀ := by
  have hstep := pre_step (u := u) (s := s) hs hu
  -- the robot `i` with offset other than 2
  obtain ⟨i, hi⟩ : ∃ i, dl u s i ≠ 2 := by
    by_cases h0 : dl u s 0 = 2
    · refine ⟨1, ?_⟩
      have := dl_other_2 u s h0
      rw [other_zero] at this; rw [this]; decide
    · exact ⟨0, h0⟩
  have hPres : Pres s (Pre u s) (PreExit u s) := fun g adv ev hI hA hP hn =>
    (hstep g adv ev hI hA hP).resolve_right hn
  -- stage A: the other robot computes
  obtain ⟨t₁, ht₁, hA'⟩ := exit_compute s r hF hR (other i) (M := Pre u s)
    (L := fun g => PreExit u s g ∨ (Pre u s g ∧ g.col (other i) ≠ cI))
    (fun g adv ev hI hA hP hn => hPres g adv ev hI hA hP (fun h => hn (Or.inl h)))
    (fun g adv σ cf hI hA hP hl => by
      rcases pre_compute (adv := adv) hs hu hP hI hl with h | ⟨h1, h2, -⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2⟩)
    h
  rcases hA' with hx | ⟨hP₁, hc₁⟩
  · exact reachG_of ht₁ (preExit_reach hs hu r hF hR hx)
  -- stage B: robot `i` looks
  have hPresB : Pres s (fun g => Pre u s g ∧ g.col (other i) ≠ cI) (PreExit u s) :=
    fun g adv ev hI hA ⟨hP, hc⟩ hn =>
      ⟨hPres g adv ev hI hA hP hn, pre_col_ne_I hs hu hI hP hc hn⟩
  obtain ⟨t₂, ht₂, hB⟩ := exit_look s r hF hR i
    (M := fun g => Pre u s g ∧ g.col (other i) ≠ cI)
    (L := fun g => PreExit u s g ∨ (Pre u s g ∧ g.col (other i) ≠ cI ∧
      ∃ σ cf, g.ph i = .looked σ cf ∧ (cf (other i)).2 ≠ cI))
    (fun g adv ev hI hA hM hn => hPresB g adv ev hI hA hM (fun h => hn (Or.inl h)))
    (fun g adv hI hA ⟨hP, hc⟩ hidle => by
      by_cases hx : PreExit u s (gstep g adv (.look i))
      · exact Or.inl hx
      · refine Or.inr ⟨hPres g adv _ hI hA hP hx, by simpa [gstep, hidle] using hc,
          (adv.frames i).scale, cur g, by simp [gstep, hidle]; rfl, by simpa [cur] using hc⟩)
    ⟨hP₁, hc₁⟩
  rcases hB with hx | ⟨hP₂, hc₂, σ₂, cf₂, hl₂, hs₂⟩
  · exact reachG_of (le_trans ht₁ ht₂) (preExit_reach hs hu r hF hR hx)
  -- stage C: robot `i` computes on that snapshot
  have hcomp : ∀ g adv σ cf, GInv s g → Pre u s g → g.ph i = .looked σ cf → (cf (other i)).2 ≠ cI →
      PreExit u s (gstep g adv (.compute i)) := by
    intro g adv σ cf hI hP hl hne
    rcases pre_compute (adv := adv) hs hu hP hI hl with h | ⟨-, -, h | h⟩
    · exact h
    · exact absurd h hne
    · exact absurd h hi
  obtain ⟨t₃, ht₃, hC⟩ := exit_compute s r hF hR i
    (M := fun g => Pre u s g ∧ g.col (other i) ≠ cI ∧
      ∃ σ cf, g.ph i = .looked σ cf ∧ (cf (other i)).2 ≠ cI) (L := PreExit u s)
    (fun g adv ev hI hA ⟨hP, hc, σ, cf, hl, hne⟩ hn => by
      refine ⟨hPres g adv ev hI hA hP hn, pre_col_ne_I hs hu hI hP hc hn, σ, cf, ?_, hne⟩
      by_cases htr : GTrans g ev i
      · rcases htr with ⟨-, h2⟩ | ⟨rfl, -⟩ | ⟨-, y, h2⟩
        · rw [hl] at h2; cases h2
        · exact absurd (hcomp g adv σ cf hI hP hl hne) hn
        · rw [hl] at h2; cases h2
      · rw [ph_stable g adv ev i htr, hl])
    (fun g adv σ cf hI hA hM hl => by
      obtain ⟨hP, -, σ', cf', hl', hne⟩ := hM
      rw [hl] at hl'; simp only [GPh.looked.injEq] at hl'; obtain ⟨rfl, rfl⟩ := hl'
      exact hcomp g adv σ cf hI hP hl hne)
    ⟨hP₂, hc₂, σ₂, cf₂, hl₂, hs₂⟩
  exact reachG_of (le_trans ht₁ (le_trans ht₂ ht₃)) (preExit_reach hs hu r hF hR hC)

/-- **Every fair run from the designated start reaches a gathered state**: the robots start at
`u`, both showing `I`, both waiting, and the adversary keeps the units `s`. -/
theorem reach_G (hs : ∀ i, 0 < s i) (r : Run) (hF : r.Fair) (hR : RunOk s r)
    (h0 : gst r 0 = ⟨u, fun _ => cI, fun _ => .idle⟩) : ReachG r 0 := by
  by_cases hu : u 0 = u 1
  · refine ⟨0, le_rfl, u 0, fun i => ?_⟩
    rw [h0]
    refine ⟨?_, fun σ cf h => by simp at h, fun y h => by simp at h⟩
    rcases fin_two' i with rfl | rfl
    · rfl
    · exact hu.symm
  · apply pre_reach hs hu r hF hR
    rw [h0]
    intro i
    exact ⟨rfl, Or.inl rfl, Or.inl rfl⟩

/-- **NS-FCOM-6-color gathers**: in every fair event run from the designated start whose
adversary keeps a unit per robot, both robots are at one point from some time on. -/
theorem gathers (hs : ∀ i, 0 < s i) (r : Run) (hF : r.Fair) (hR : RunOk s r)
    (h0 : gst r 0 = ⟨u, fun _ => cI, fun _ => .idle⟩) :
    ∃ p T, ∀ t ≥ T, ∀ i, r.pos t i = p := by
  obtain ⟨T, -, p, hG⟩ := reach_G hs r hF hR h0
  exact ⟨p, T, fun t ht i => by rw [pos_eq]; exact (g_forever s r hR hG t ht i).1⟩

end Reach

end MobilityMatters.Survey.Gathering.FcomSixAsync
