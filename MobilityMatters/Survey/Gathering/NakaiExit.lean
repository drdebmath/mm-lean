module

public import MobilityMatters.Survey.Gathering.NakaiLineMain

@[expose] public section

/-!
# Nakai et al., three robots: from the triangle phase to the line phase (Lemma 14, colours)

`proof/gathering-lights-async.md` §8, step 2b.  At the first time the three robots are on one line
(the triangle-phase invariant `TInv` still holds there, two robots share a point: `tri_first_line`):

* every ElectOneLDS destination of an enabled robot is an occupied point (`tri_dest_occ`);
* hence every target is on a segment toward an occupied point, every held outcome either stays put
  with a colour allowed by the SIM mode, or (an S robot that will run ElectOneLDS) goes M toward an
  occupied point (`exit_facts`);
* hence everything is on the line through the (at most two) occupied points, and the coordinates
  satisfy the line invariant for a **dirty** `C1` (lights MS), `C2` (ME), `C3a` (ES), or `G` (one
  point) (`exit_line`).
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical MobilityMatters.Plane MobilityMatters.Survey.Gathering.EventAbs
open MobilityMatters.Assemble.PlaneEvents

set_option linter.unusedSectionVars false

/-- **The destinations of the enabled robots are occupied points** at a collinear time. -/
theorem tri_dest_occ {g : G3} {R : Rd} (hI : TInv g R) (hL : OnLine (cur g)) :
    ∀ i, En R i → ∃ k, electDest (baseS R) i = g.pos k := by
  by_cases hE : Equi (baseS R)
  · have hway : ∀ i, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
        g.pos i = R.p i + θ • (electDest (baseS R) i - R.p i) := by
      intro i
      by_cases hi : i ∈ R.X
      · obtain ⟨-, τ, hy⟩ := hI.ex i hi
        have h1 : R.y i ∈ segment ℝ (R.p i) (electDest (baseS R) i) := by
          rw [hy]; exact stopPoint_mem_segment _ _ _ _
        obtain ⟨θ, h0, h1', he⟩ := seg_param (segment_toward h1 (hI.pos_seg i hi))
        exact ⟨θ, h0, h1', he⟩
      · exact ⟨0, le_rfl, zero_le_one, by rw [hI.pos_out i hi]; simp⟩
    choose θ hθ0 hθ1 hθ using hway
    set c := centroid (baseS R) with hc
    have hdest : ∀ j, electDest (baseS R) j = c := fun j => by simp [electDest, hE, hc]
    set w : Fin 3 → P := fun j => R.p j - c with hw
    have hsum : w 2 = -(w 0) - w 1 := by
      simp only [hw, hc, centroid, baseS]; module
    have hpos : ∀ j, g.pos j = c + (1 - θ j) • w j := by
      intro j; rw [hθ j, hdest]; simp only [hw]; module
    have hbase : orient (R.p 0) (R.p 1) (R.p 2) = 3 * cross (w 0) (w 1) := by
      have := orient_rays c (w 0) (w 1) 1 1 1
      rw [← hsum] at this
      simp only [one_smul, hw, add_sub_cancel] at this
      rw [this]; ring
    have hK : cross (w 0) (w 1) ≠ 0 := by
      intro h0; apply hI.base; unfold OnLine; show orient (R.p 0) (R.p 1) (R.p 2) = 0
      rw [hbase, h0, mul_zero]
    have hnow : orient (g.pos 0) (g.pos 1) (g.pos 2) = 0 := hL
    rw [hpos 0, hpos 1, hpos 2, hsum, orient_rays] at hnow
    have hprod : (1 - θ 0) * (1 - θ 1) + (1 - θ 1) * (1 - θ 2) + (1 - θ 0) * (1 - θ 2) = 0 := by
      rcases mul_eq_zero.1 hnow with h | h
      · exact absurd h hK
      · exact h
    have hn : ∀ j, 0 ≤ 1 - θ j := fun j => by linarith [hθ1 j]
    have p01 := mul_nonneg (hn 0) (hn 1); have p12 := mul_nonneg (hn 1) (hn 2)
    have p02 := mul_nonneg (hn 0) (hn 2)
    have z01 : (1 - θ 0) * (1 - θ 1) = 0 := by linarith
    have hat : ∀ j, 1 - θ j = 0 → g.pos j = c := fun j h => by rw [hpos j, h, zero_smul, add_zero]
    intro i _
    rcases mul_eq_zero.1 z01 with h0 | h1
    · exact ⟨0, by rw [hdest, hat 0 h0]⟩
    · exact ⟨1, by rw [hdest, hat 1 h1]⟩
  · intro i hi
    obtain ⟨-, hdest, -⟩ := electDest_enabled (baseS R) hE hi
    have hki : pv (baseS R) i ≠ i := pv_ne _ i
    have hkX : pv (baseS R) i ∉ R.X := by
      intro h
      exact hki (enabled_unique (baseS R) hE (hI.ex _ h).1 hi)
    exact ⟨pv (baseS R) i, by rw [hdest, hI.pos_out _ hkX]; rfl⟩

/-- **The exit facts**: the SIM mode is not S, targets lead toward occupied points, and held
outcomes stay put with an allowed colour or (fresh S robots) go M toward an occupied point. -/
theorem exit_facts {g : G3} {R : Rd} (hI : TInv g R) (hL : OnLine (cur g)) :
    modeOf g.lt ≠ .S ∧
    (∀ i z, g.ph i = .moving z → z = g.pos i ∨ (g.lt i = cM ∧ ∃ k, z ∈ segment ℝ (g.pos i) (g.pos k))) ∧
    (∀ i τ b cf, g.ph i = .looked τ b cf → cf i = (g.pos i, g.lt i) ∧
      (((out4 cf i b).2 = g.pos i ∧ wOk (modeOf g.lt) (g.lt i) (out4 cf i b).1) ∨
        (g.lt i = cS ∧ modeOf g.lt = .MS ∧ (out4 cf i b).1 = cM ∧ ∃ k, (out4 cf i b).2 = g.pos k))) := by
  have hdest := tri_dest_occ hI hL
  have hnS : modeOf g.lt ≠ .S := by
    intro hS
    have hX := hI.x_S hS
    apply hI.base
    have : ∀ j, g.pos j = R.p j := fun j => hI.pos_out j (by rw [hX]; exact Set.notMem_empty j)
    unfold OnLine; show orient (R.p 0) (R.p 1) (R.p 2) = 0
    rw [← this 0, ← this 1, ← this 2]; exact hL
  refine ⟨hnS, fun i z hz => ?_, fun i τ b cf hlk => ?_⟩
  · rcases hI.mov i z hz with h | ⟨hi, rfl, hM⟩
    · exact Or.inl h
    · right; refine ⟨hM, ?_⟩
      obtain ⟨hen, τ, hy⟩ := hI.ex i hi
      obtain ⟨k, hk⟩ := hdest i hen
      refine ⟨k, ?_⟩
      have h1 : Wbtw ℝ (R.p i) (R.y i) (electDest (baseS R) i) := by
        rw [hy]; exact mem_segment_iff_wbtw.1 (stopPoint_mem_segment _ _ _ _)
      have h2 : Wbtw ℝ (R.p i) (g.pos i) (R.y i) := mem_segment_iff_wbtw.1 (hI.pos_seg i hi)
      rw [← hk]; exact mem_segment_iff_wbtw.2 (h1.trans_left_right h2)
  · obtain ⟨hown, hT, hFH⟩ := hI.snap i τ b cf hlk
    refine ⟨hown, ?_⟩
    rcases hFH with ⟨rfl, hS, hiX, hm⟩ | hH
    · have hMS : modeOf g.lt = .MS := by rcases hm with h | h; exact absurd h hnS; exact h
      rw [out4_tri hT, simTri_allS (fun j => rfl)]
      by_cases hen : electDest (baseS R) i ≠ (baseS R i).1
      · rw [if_pos hen]
        obtain ⟨k, hk⟩ := hdest i hen
        exact Or.inr ⟨hS, hMS, rfl, k, hk⟩
      · rw [if_neg hen]
        left
        refine ⟨by show R.p i = g.pos i; rw [hI.pos_out i hiX], ?_⟩
        rw [hMS, hS]; exact Or.inl ⟨rfl, Or.inl rfl⟩
    · left; exact ⟨by rw [hH.1, hown], hH.2⟩

/-! ## The coordinates at the exit -/

/-- **A dirty line state**: on two points `0 < D`, with the exit facts read on coordinates, the
line invariant holds for a dirty `C1` (lights MS), `C2` (ME) or `C3a` (ES). -/
theorem dirty_of_facts {s : S1} {D : ℝ} (hD : 0 < D) {j : Fin 3}
    (hx : ∀ i, s.x i = 0 ∨ s.x i = D) (h0 : s.x 0 = 0) (hj : s.x j = D)
    (hmv : ∀ i y, s.ph i = .mv y → y = s.x i ∨ (s.c i = cM ∧ ∃ k, y ∈ Set.uIcc (s.x i) (s.x k)))
    (hpd : ∀ i w d, s.ph i = .pend w d → (d = s.x i ∧ wOk (modeOf s.c) (s.c i) w) ∨
        (s.c i = cS ∧ modeOf s.c = .MS ∧ w = cM ∧ ∃ k, d = s.x k))
    (hph : phOk (modeOf s.c) s.c) (hnS : modeOf s.c ≠ .S) : ∃ r, LInv s r := by
  have hI : ∀ i, 0 ≤ s.x i ∧ s.x i ≤ D := fun i => by
    rcases hx i with h | h <;> rw [h] <;> constructor <;> linarith
  have hmvI : ∀ i, MvIn s i (fun y => 0 ≤ y ∧ y ≤ D) := by
    intro i y hy
    rcases hmv i y hy with h | ⟨-, k, hk⟩
    · rw [h]; exact hI i
    · exact uIcc_sub (hI i) (hI k) hk
  have hstat : ∀ i, s.c i ≠ cM → Stat s i := by
    intro i hc y hy
    rcases hmv i y hy with h | ⟨h, -⟩
    · exact h
    · exact absurd h hc
  have hD0 : (0 : ℝ) ≠ D := hD.ne
  cases hm : modeOf s.c with
  | S => exact absurd hm hnS
  | MS =>
    rw [hm] at hph hpd
    obtain ⟨hM, hS, hnE⟩ := hph
    refine ⟨.C1 0 D true, hD, hnE, hS, fun i _ => hx i, fun i hi => hstat i (by rw [hi]; decide),
      fun i hi w d hwd => ?_, hI, hmvI, fun i hi w d hwd => ?_, fun hall => ?_, fun h => absurd h (by decide)⟩
    · rcases hpd i w d hwd with ⟨hd, hw⟩ | ⟨-, -, hw, k, hk⟩
      · rcases hw with ⟨-, rfl | rfl⟩ | ⟨h1, -⟩
        · exact Or.inr (Or.inl ⟨rfl, hd⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inl hd⟩))
        · rw [hi] at h1; exact absurd h1 (by decide)
      · rw [hk]; exact Or.inr (Or.inr (Or.inr ⟨rfl, hw, Or.inr (hx k)⟩))
    · rcases hpd i w d hwd with ⟨hd, hw⟩ | ⟨h1, -⟩
      · rcases hw with ⟨h1, -⟩ | ⟨-, hw⟩
        · rw [hi] at h1; exact absurd h1 (by decide)
        · exact ⟨hw, hd⟩
      · rw [hi] at h1; exact absurd h1 (by decide)
    · obtain ⟨k, hk⟩ := hM; rw [hall k] at hk; exact absurd hk (by decide)
  | ME =>
    rw [hm] at hph hpd
    obtain ⟨hM, hnS'⟩ := hph
    refine ⟨.C2 0 D true, hD, hnS', hM, hI, hmvI, fun i hi => hstat i (by rw [hi]; decide),
      fun i hi w d hwd => ?_, fun i hi w d hwd => ?_, fun h => absurd h (by decide)⟩
    · rcases hpd i w d hwd with ⟨hd, hw⟩ | ⟨h1, -⟩
      · rcases hw with ⟨h1, -⟩ | ⟨-, hw⟩
        · rw [hi] at h1; exact absurd h1 (by decide)
        · exact ⟨hw, hd⟩
      · exact absurd h1 (hnS' i)
    · rcases hpd i w d hwd with ⟨hd, hw⟩ | ⟨h1, -⟩
      · rcases hw with ⟨-, rfl | rfl⟩ | ⟨h1, -⟩
        · exact Or.inl ⟨rfl, hd⟩
        · exact Or.inr (Or.inl ⟨rfl, hd⟩)
        · rw [hi] at h1; exact absurd h1 (by decide)
      · exact absurd h1 (hnS' i)
  | ES =>
    rw [hm] at hph hpd
    obtain ⟨hE, hnM⟩ := hph
    have htwo : (occ1 (cur1 s)).card = 2 := by
      have : occ1 (cur1 s) = {0, D} := occ1_eq (by
        intro z; simp only [Finset.mem_insert, Finset.mem_singleton, cur1_fst]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨0, h0⟩
          · exact ⟨j, hj⟩
        · rintro ⟨k, rfl⟩; exact hx k)
      rw [this, Finset.card_pair hD0]
    refine ⟨.C3a 0 D true, hD, hnM, hE, htwo, fun i => hstat i (hnM i), fun i w d hwd => ?_, hI,
      fun h => absurd h (by decide)⟩
    rcases hpd i w d hwd with ⟨hd, hw⟩ | ⟨-, h1, -⟩
    · rcases hw with ⟨h1, rfl | rfl⟩ | ⟨h1, rfl⟩
      · exact ⟨by decide, hd, fun h => by rw [h1] at h; exact absurd h (by decide)⟩
      · exact ⟨by decide, hd, fun _ => rfl⟩
      · exact ⟨by decide, hd, fun _ => rfl⟩
    · exact absurd h1 (by decide)

/-- If robot `i` is moving to `y` in the coordinate state `toS1 a u g`, then in `g` it is moving to
some point `z` with coordinate `y = prj a u z`. Used in `exit_line`. -/
theorem toS1_ph_mv {a u : P} {g : G3} {i : Fin 3} {y : ℝ} (h : (toS1 a u g).ph i = .mv y) :
    ∃ z, g.ph i = .moving z ∧ y = prj a u z := by
  cases hg : g.ph i with
  | idle => simp [toS1, hg] at h
  | looked τ b cf => simp [toS1, hg] at h
  | moving z => simp only [toS1, hg, Ph1.mv.injEq] at h; exact ⟨z, rfl, h.symm⟩

/-- If robot `i` holds the outcome (colour `w`, destination `d`) in the coordinate state
`toS1 a u g`, then in `g` it holds a snapshot `cf` (with some `τ` and `b`) whose outcome
`out4 cf i b` has colour `w` and a destination with coordinate `d`. Used in `exit_line`. -/
theorem toS1_ph_pend {a u : P} {g : G3} {i : Fin 3} {w : Fin 3} {d : ℝ}
    (h : (toS1 a u g).ph i = .pend w d) :
    ∃ τ b cf, g.ph i = .looked τ b cf ∧ w = (out4 cf i b).1 ∧ d = prj a u (out4 cf i b).2 := by
  cases hg : g.ph i with
  | idle => simp [toS1, hg] at h
  | moving z => simp [toS1, hg] at h
  | looked τ b cf =>
    simp only [toS1, hg, Ph1.pend.injEq] at h
    exact ⟨τ, b, cf, rfl, h.1.symm, h.2.symm⟩

/-- The base point `a` has coordinate `0` along `u`, for every vector `u` (no unit norm is needed).
Used in `exit_line`. -/
theorem prj_self (a u : P) : prj a u a = 0 := by simp [prj]

/-- **The exit into the line phase** (Lemma 14 for three robots): at the first collinear time,
everything is on one line and the coordinates satisfy the line invariant. -/
theorem exit_line {g : G3} {R : Rd} (hI : TInv g R) (hL : OnLine (cur g))
    (hab : ∃ a b, a ≠ b ∧ g.pos a = g.pos b) :
    ∃ a u : P, ‖u‖ = 1 ∧ OnL a u g ∧ ∃ r, LInv (toS1 a u g) r := by
  obtain ⟨hnS, hmv, hlk⟩ := exit_facts hI hL
  by_cases hall : ∀ i, g.pos i = g.pos 0
  · -- one point
    set a := g.pos 0 with ha
    set u : P := EuclideanSpace.single 0 1 with hu'
    have hu : ‖u‖ = 1 := by rw [hu', PiLp.norm_single]; simp
    have hon : ∀ p, p = a → OnLn a u p := fun p hp => ⟨0, by simp [emb, hp]⟩
    have hseg : ∀ i k z, z ∈ segment ℝ (g.pos i) (g.pos k) → z = a := by
      intro i k z hz; rw [hall i, hall k, segment_same] at hz; exact hz
    have hz : ∀ i z, g.ph i = .moving z → z = a := by
      intro i z hzz
      rcases hmv i z hzz with h | ⟨-, k, hk⟩
      · rw [h, hall i]
      · exact hseg i k z hk
    have hd : ∀ i τ b cf, g.ph i = .looked τ b cf → (out4 cf i b).2 = a := by
      intro i τ b cf h
      rcases (hlk i τ b cf h).2 with ⟨e, -⟩ | ⟨-, -, -, k, e⟩
      · rw [e, hall i]
      · rw [e, hall k]
    refine ⟨a, u, hu, ⟨fun i => hon _ (hall i), fun i z h => hon _ (hz i z h),
      fun i τ b cf h => ⟨(hlk i τ b cf h).1, hon _ (hd i τ b cf h)⟩⟩, .G 0, fun i => ⟨?_, ?_, ?_⟩⟩
    · show prj a u (g.pos i) = 0; rw [hall i]; exact prj_self _ _
    · intro y hy
      obtain ⟨z, hz', rfl⟩ := toS1_ph_mv hy
      rw [hz i z hz']; exact prj_self _ _
    · intro w d hwd
      obtain ⟨τ, b, cf, h, -, rfl⟩ := toS1_ph_pend hwd
      rw [hd i τ b cf h]; exact prj_self _ _
  · -- two points
    push_neg at hall
    obtain ⟨j, hj⟩ := hall
    obtain ⟨A, hA⟩ : ∃ A, g.pos 0 = A := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, g.pos j = B := ⟨_, rfl⟩
    rw [hA, hB] at hj
    have hBA : B - A ≠ 0 := sub_ne_zero.2 hj
    obtain ⟨D, hDdef⟩ : ∃ D, ‖B - A‖ = D := ⟨_, rfl⟩
    have hD : 0 < D := by rw [← hDdef]; exact norm_pos_iff.2 hBA
    obtain ⟨u, hu'⟩ : ∃ u : P, D⁻¹ • (B - A) = u := ⟨_, rfl⟩
    have hu : ‖u‖ = 1 := by
      rw [← hu', norm_smul, norm_inv, hDdef, Real.norm_eq_abs, abs_of_pos hD, inv_mul_cancel₀ hD.ne']
    have hembA : emb A u 0 = A := by simp [emb]
    have hembB : emb A u D = B := by
      rw [emb, ← hu', smul_smul, mul_inv_cancel₀ hD.ne', one_smul]; abel
    have hpA : prj A u A = 0 := prj_self A u
    have hpB : prj A u B = D := by have := prj_emb (a := A) hu D; rwa [hembB] at this
    obtain ⟨a', b', hab', hpab⟩ := hab
    have htwo : ∀ i, g.pos i = A ∨ g.pos i = B := by
      intro i
      by_contra hno
      push_neg at hno
      have h0j : (0 : Fin 3) ≠ j := by intro e; rw [← e, hA] at hB; exact hj hB.symm
      have hi0 : i ≠ 0 := by intro e; rw [e] at hno; exact hno.1 hA
      have hij : i ≠ j := by intro e; rw [e] at hno; exact hno.2 hB
      have hall3 : ∀ k, k = 0 ∨ k = j ∨ k = i := fun k => fin3_third h0j hi0 hij k
      have hdist : ∀ p q, p ≠ q → g.pos p ≠ g.pos q := by
        intro p q hpq
        rcases hall3 p with rfl | rfl | rfl <;> rcases hall3 q with rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hpq
          | (rw [hA, hB]; exact fun e => hj e.symm)
          | (rw [hA, hB]; exact fun e => hj e)
          | (rw [hA]; exact fun e => hno.1 e.symm)
          | (rw [hA]; exact fun e => hno.1 e)
          | (rw [hB]; exact fun e => hno.2 e.symm)
          | (rw [hB]; exact fun e => hno.2 e)
      exact hdist a' b' hab' hpab
    have posx : ∀ i, g.pos i = emb A u (prj A u (g.pos i)) ∧
        (prj A u (g.pos i) = 0 ∨ prj A u (g.pos i) = D) := by
      intro i
      rcases htwo i with h | h
      · rw [h, hpA, hembA]; exact ⟨rfl, Or.inl rfl⟩
      · rw [h, hpB, hembB]; exact ⟨rfl, Or.inr rfl⟩
    have hsegx : ∀ i k z, z ∈ segment ℝ (g.pos i) (g.pos k) →
        ∃ w ∈ Set.uIcc (prj A u (g.pos i)) (prj A u (g.pos k)), z = emb A u w := by
      intro i k z hz
      rw [(posx i).1, (posx k).1] at hz
      exact seg_emb hz
    have hOnL : OnL A u g := by
      refine ⟨fun i => ⟨_, (posx i).1⟩, fun i z hz => ?_, fun i τ b cf h => ⟨(hlk i τ b cf h).1, ?_⟩⟩
      · rcases hmv i z hz with e | ⟨-, k, hk⟩
        · rw [e]; exact ⟨_, (posx i).1⟩
        · obtain ⟨w, -, e⟩ := hsegx i k z hk; exact ⟨w, e⟩
      · rcases (hlk i τ b cf h).2 with ⟨e, -⟩ | ⟨-, -, -, k, e⟩
        · rw [e]; exact ⟨_, (posx i).1⟩
        · rw [e]; exact ⟨_, (posx k).1⟩
    refine ⟨A, u, hu, hOnL, ?_⟩
    apply dirty_of_facts hD (j := j) (fun i => (posx i).2)
      (show prj A u (g.pos 0) = 0 by rw [hA]; exact hpA)
      (show prj A u (g.pos j) = D by rw [hB]; exact hpB)
    · intro i y hy
      obtain ⟨z, hz, rfl⟩ := toS1_ph_mv hy
      rcases hmv i z hz with e | ⟨hM, k, hk⟩
      · left; rw [e]; rfl
      · right
        obtain ⟨w, hw, rfl⟩ := hsegx i k z hk
        exact ⟨hM, k, by rw [prj_emb hu]; exact hw⟩
    · intro i w d hwd
      obtain ⟨τ, b, cf, h, rfl, rfl⟩ := toS1_ph_pend hwd
      rcases (hlk i τ b cf h).2 with ⟨e, hw⟩ | ⟨h1, h2, h3, k, e⟩
      · left; rw [e]; exact ⟨rfl, hw⟩
      · right; rw [e]; exact ⟨h1, h2, h3, k, rfl⟩
    · exact hI.ph_ok
    · exact hnS

end MobilityMatters.Survey.Gathering.Nakai
