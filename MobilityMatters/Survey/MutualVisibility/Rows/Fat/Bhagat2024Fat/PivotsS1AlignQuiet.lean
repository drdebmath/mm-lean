module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Shared.DupAqLookCompute
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1AlignMono
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1UpLeft
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1UpRule
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1UpVmove

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): case S1, no quiet epoch before the pivots align (al_quiet)

Piece of hub task #3502 (`PivotsS1Align.align_s1`, case S1 of `ready_s1`, #3405), [Bhagat2024Fat]
§3.3, Lemmas 3.2-3.4 (pp. 88-89).  Common hypotheses: the S1 start of `ready_s1` (`i ≠ j` on the
topmost line `Y = start i 1`), its two ends `a ≠ b` (least and largest `x` on the topmost start
line), and a time `s₀` at which both ends show `horizontal move`, `horizontal alignment move` or
`pivot` and every other robot is `off`/`mid` at its start point.  "Ready" at `t`: two robots
`pivot` on one horizontal line, every other robot `off`/`mid` and more than 8 below.

**Statement** of `al_quiet`: let `[s, s₁)` be an epoch with `s₀ ≤ s` (every *Compute* after `s₁` uses
a *Look* at a time `≥ s₀`), `[s', u)` an epoch with `s₁ ≤ s'`, no time `≤ u` ready, and no robot of
the topmost start line changing its colour during `[s', u]`.  This is impossible.  Route (each robot
looks at some `a ≥ s'` and computes before `u`, `Bridge.compute_gRule`; the invariant
`PivotsS1Inv.inv_s1` may be imported): (1) if an inner robot of the line is `off`, take an `off`
robot `l` next to a marked one `n` (one exists: both ends have left the line, and a departed end's
nearest line-mate is marked, as `PivotsS1UpLeft.up_left`); `l` sees `n`
(`PivotsS1UpSight.up_sight`), every robot above `l` is an end (colour in `moverS1`), `TwoPiv` fails
(it would make the *Look* time ready), so branch 1 or 2 of `selectRule` changes its colour
(`PivotsS1UpRule.up_rule_off`).  (2) otherwise every inner robot of the line is `mid`; an end
showing `horizontal alignment move` turns `pivot`; a lower end showing `horizontal move` sees the
higher end (sibling `PivotsS1AlignSight.al_sight`): if it is `pivot` the lower one aligns, else the
higher one shows `horizontal move`, sees no higher mover, no `cand`/`vertical move` robot, and its
next line below holds no `off` robot, so it turns `pivot`; a lower `pivot` with a higher `pivot` is
demoted (`pivotRule`); two level ends not both `pivot`: the `horizontal move` one turns `pivot`
(its next seen line below is the topmost line, all `mid`, or it sees no `mid` robot).  Each case
changes a colour of the line before `u`, a contradiction.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemmas 3.2-3.4, case S1 (piece of #3502) | `al_quiet` | PROVED (hub task #3617; from the phase certificate, #6199, #6239) |

Status (hub task #3617): proved here, by the route above.  Before a ready time the invariant
`PivotsS1Inv.G` holds (`iv_all`), the ends stay in `{horizontal move, horizontal alignment move,
pivot}` from `s₀` and the end invariant `PivotsS1AlignMono.AJ` holds (`aj_step`, `am_end_compute`).
Case (1) as `PivotsS1UpQuiet` case (b) (pair of least gap), or, if no inner robot is `mid`,
`up_left` at `s'` for the end `a` gives a contradiction (an inner `off` robot is nearer to `a` than
`b`).  Case (2): a constant `horizontal alignment move` turns `pivot` (`am_outA`); otherwise both
ends keep their heights through `[s', u]` (pending moves of a `horizontal move`/`pivot` end are
horizontal, `AJ`), and the rule lemmas `aq_piv` (demotion), `aq_amove` (alignment) and `aq_hpiv`
(`hmoveRule` gives `pivot`) give a colour change; two level `pivot` ends make `s'` ready.
No `sorry` in the import chain.  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1AlignQuiet

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-! Helpers (hub task #3617). -/

/-- Helper: the *Look* of an idle robot is followed, before the end of its cycle, by a *Compute*
holding the snapshot of that *Look* (shared proof in `DupAqLookCompute.look_compute`). -/
theorem aq_look_compute {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) {a b : ℕ} {l : Fin n}
    (hev : r.ev a = .look l) (hidle : (r.state a).phase l = .idle) (hab : a ≤ b) {y : sys.Pos}
    (hy : (r.state b).phase l = .moving y) :
    ∃ c, a < c ∧ c < b ∧ r.ev c = .compute l ∧
      (r.state c).phase l = .looked (r.adv a) (r.state a).seen :=
  DupAqLookCompute.look_compute r hev hidle hab hy

/-- Helper: `flipX 1` is the identity (shared proof in `DupAqLookCompute.flip1`). -/
theorem aq_flip1 (x : P) : flipX 1 x = x := DupAqLookCompute.flip1 x

/-- Helper: the view reflected by `flipX 1` is the view. -/
theorem aq_img1 (O : Finset (P × Col)) : O.image (fun x : P × Col => (flipX 1 x.1, x.2)) = O := by
  simp [aq_flip1]

/-- Helper: a point strictly between two others is nearer to each of them (shared proof in
`DupAqLookCompute.betw`). -/
theorem aq_betw {x y z : ℝ} (h1 : min x y < z) (h2 : z < max x y) :
    |z - y| < |x - y| ∧ |x - z| < |x - y| := DupAqLookCompute.betw h1 h2

/-- Helper: the own entry is in the reflected view. -/
theorem aq_own {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (L : ℕ)
    (c : Fin k) (σ : ℝ) :
    (flipX σ (r.posAt L c), colAt r L c) ∈
      (gviewF (PivotsS1Inv.sn r L) c).image fun x : P × Col => (flipX σ x.1, x.2) :=
  Finset.mem_image.2 ⟨PivotsS1Inv.sn r L c,
    (Bridge.fb_mem_gviewF _ c _).2 ⟨c, Or.inl rfl, rfl⟩, rfl⟩

/-- Helper: a seen robot other than the own entry is the entry of another robot. -/
theorem aq_oth {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (L : ℕ)
    (c : Fin k) (σ : ℝ) {x : P × Col}
    (hx : x ∈ oth (flipX σ (r.posAt L c))
      ((gviewF (PivotsS1Inv.sn r L) c).image fun x : P × Col => (flipX σ x.1, x.2))) :
    ∃ m, m ≠ c ∧ x = (flipX σ (r.posAt L m), colAt r L m) := by
  have hx' := Finset.mem_filter.1 hx
  obtain ⟨m, -, rfl⟩ := PivotsS1Inv.iv_mem r L c σ hx'.1
  refine ⟨m, ?_, rfl⟩
  rintro rfl
  exact hx'.2 rfl

/-- Helper: a `pivot` strictly below the other `pivot`, which it sees, turns
`horizontal move` (`pivotRule` demotion). -/
theorem aq_piv {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (L : ℕ)
    (c e : Fin k) (hec : e ≠ c) (σ : ℝ)
    (hc : colAt r L c = cPivot) (he : colAt r L e = cPivot)
    (hlt : r.posAt L c 1 < r.posAt L e 1) (hsee : SeesFatBoundary (r.posAt L) c e)
    (hoth : ∀ m, m ≠ c → m ≠ e → colAt r L m = cOff ∨ colAt r L m = cMid) :
    (PivotsS1Inv.gR r L σ c).1 = cHmove := by
  classical
  have hxe := PivotsS1Inv.iv_in_view r L c e σ hec hsee
  have hxc := aq_own r L c σ
  have hP : pivs ((gviewF (PivotsS1Inv.sn r L) c).image fun x : P × Col => (flipX σ x.1, x.2)) =
      {(flipX σ (r.posAt L c), colAt r L c), (flipX σ (r.posAt L e), colAt r L e)} := by
    ext x
    simp only [pivs, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hxp⟩
      obtain ⟨m, -, rfl⟩ := PivotsS1Inv.iv_mem r L c σ hx
      by_cases hmc : m = c
      · left; rw [hmc]
      · by_cases hme : m = e
        · right; rw [hme]
        · exfalso
          rcases hoth m hmc hme with h | h <;> rw [h] at hxp <;> exact absurd hxp (by first | decide | (dsimp only; decide))
    · rintro (rfl | rfl)
      · exact ⟨hxc, by rw [hc]; dsimp only; decide⟩
      · exact ⟨hxe, by rw [he]; dsimp only; decide⟩
  have hne2 : (flipX σ (r.posAt L c), colAt r L c) ≠ (flipX σ (r.posAt L e), colAt r L e) := by
    intro h
    have h' := congrArg (fun x : P × Col => x.1 1) h
    simp only [EntryRule.er_fl1] at h'
    linarith
  have hmem : (flipX σ (r.posAt L e), colAt r L e) ∈
      pivs ((gviewF (PivotsS1Inv.sn r L) c).image fun x : P × Col => (flipX σ x.1, x.2)) := by
    rw [hP]; simp
  have hne : (pivs ((gviewF (PivotsS1Inv.sn r L) c).image
      fun x : P × Col => (flipX σ x.1, x.2))).Nonempty := ⟨_, hmem⟩
  have h1 : (pivs ((gviewF (PivotsS1Inv.sn r L) c).image
      fun x : P × Col => (flipX σ x.1, x.2))).card = 2 ∧
      (flipX σ (r.posAt L c)) 1 < pY ((gviewF (PivotsS1Inv.sn r L) c).image
        fun x : P × Col => (flipX σ x.1, x.2)) := by
    refine ⟨by rw [hP]; exact Finset.card_pair hne2, ?_⟩
    unfold pY
    rw [dif_pos hne]
    refine lt_of_lt_of_le ?_ (Finset.le_sup' (fun x : P × Col => x.1 1) hmem)
    simpa [EntryRule.er_fl1] using hlt
  have hb := PivotsS1Inv.iv_b_pivot (flipX σ (r.posAt L c))
    ((gviewF (PivotsS1Inv.sn r L) c).image fun x : P × Col => (flipX σ x.1, x.2))
  unfold pivotRule at hb
  rw [if_pos h1] at hb
  unfold PivotsS1Inv.gR
  rw [hc, PivotsS1Inv.iv_g1, hb]

/-- Helper: a `horizontal move` robot strictly below the other end, a `pivot` it sees, turns
`horizontal alignment move`. -/
theorem aq_amove {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (L : ℕ)
    (c e : Fin k) (hec : e ≠ c) (σ : ℝ)
    (hc : colAt r L c = cHmove) (he : colAt r L e = cPivot)
    (hlt : r.posAt L c 1 < r.posAt L e 1) (hsee : SeesFatBoundary (r.posAt L) c e)
    (hoth : ∀ m, m ≠ c → m ≠ e → colAt r L m = cOff ∨ colAt r L m = cMid) :
    (PivotsS1Inv.gR r L σ c).1 = cAmove := by
  classical
  have hxe := PivotsS1Inv.iv_in_view r L c e σ hec hsee
  have hM : ((oth (flipX σ (r.posAt L c)) ((gviewF (PivotsS1Inv.sn r L) c).image
      fun x : P × Col => (flipX σ x.1, x.2))).filter
        (fun x => x.2 ∈ moverS1 ∧ (flipX σ (r.posAt L c)) 1 < x.1 1)).Nonempty := by
    refine ⟨_, Finset.mem_filter.2 ⟨PivotsS1Inv.iv_mem_oth hxe ?_, by rw [he]; dsimp only; decide,
      by simpa [EntryRule.er_fl1] using hlt⟩⟩
    intro h
    have h' := congrArg (fun v : P => v 1) h
    simp only [EntryRule.er_fl1] at h'
    linarith
  have hall : ∀ x ∈ (oth (flipX σ (r.posAt L c)) ((gviewF (PivotsS1Inv.sn r L) c).image
      fun x : P × Col => (flipX σ x.1, x.2))).filter
        (fun x => x.2 ∈ moverS1 ∧ (flipX σ (r.posAt L c)) 1 < x.1 1), x.2 = cPivot := by
    intro x hx
    obtain ⟨hx1, hx2, -⟩ := Finset.mem_filter.1 hx
    obtain ⟨m, hmc, rfl⟩ := aq_oth r L c σ hx1
    by_cases hme : m = e
    · rw [hme]; exact he
    · rcases hoth m hmc hme with h | h <;> rw [h] at hx2 <;> exact absurd hx2 (by first | decide | (dsimp only; decide))
  have hb := PivotsS1Inv.iv_b_hmove (flipX σ (r.posAt L c))
    ((gviewF (PivotsS1Inv.sn r L) c).image fun x : P × Col => (flipX σ x.1, x.2))
  unfold hmoveRule at hb
  rw [dif_pos hM, if_pos hall] at hb
  unfold PivotsS1Inv.gR
  rw [hc, PivotsS1Inv.iv_g1, hb]

/-- Helper: a `horizontal move` robot not below the other end (a mover), with every other robot
`off`/`mid` on or below `Y`, a `mid` one exactly on `Y`, and no `off` robot on `Y`, turns
`pivot`. -/
theorem aq_hpiv {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (L : ℕ)
    (c e : Fin k) (σ : ℝ) (Y : ℝ)
    (hc : colAt r L c = cHmove) (heH : PivotsS1AlignMono.HAP (colAt r L e))
    (hge : r.posAt L e 1 ≤ r.posAt L c 1) (hY : Y < r.posAt L c 1)
    (hoth : ∀ m, m ≠ c → m ≠ e → (colAt r L m = cOff ∨ colAt r L m = cMid) ∧
      r.posAt L m 1 ≤ Y ∧ (colAt r L m = cMid → r.posAt L m 1 = Y) ∧
      (r.posAt L m 1 = Y → colAt r L m ≠ cOff)) :
    (PivotsS1Inv.gR r L σ c).1 = cPivot := by
  classical
  have hM : ¬ ((oth (flipX σ (r.posAt L c)) ((gviewF (PivotsS1Inv.sn r L) c).image
      fun x : P × Col => (flipX σ x.1, x.2))).filter
        (fun x => x.2 ∈ moverS1 ∧ (flipX σ (r.posAt L c)) 1 < x.1 1)).Nonempty := by
    rintro ⟨x, hx⟩
    obtain ⟨hx1, hx2, hx3⟩ := Finset.mem_filter.1 hx
    obtain ⟨m, hmc, rfl⟩ := aq_oth r L c σ hx1
    simp only [EntryRule.er_fl1] at hx3
    by_cases hme : m = e
    · rw [hme] at hx3; linarith
    · rcases (hoth m hmc hme).1 with h | h <;> rw [h] at hx2 <;> exact absurd hx2 (by first | decide | (dsimp only; decide))
  have hCV : ¬ ∃ x ∈ oth (flipX σ (r.posAt L c)) ((gviewF (PivotsS1Inv.sn r L) c).image
      fun x : P × Col => (flipX σ x.1, x.2)), x.2 = cCand ∨ x.2 = cVmove := by
    rintro ⟨x, hx1, hx2⟩
    obtain ⟨m, hmc, rfl⟩ := aq_oth r L c σ hx1
    by_cases hme : m = e
    · rw [hme] at hx2
      rcases heH with h | h | h <;> rw [h] at hx2 <;> rcases hx2 with h2 | h2 <;>
        exact absurd h2 (by first | decide | (dsimp only; decide))
    · rcases (hoth m hmc hme).1 with h | h <;> rw [h] at hx2 <;> rcases hx2 with h2 | h2 <;>
        exact absurd h2 (by first | decide | (dsimp only; decide))
  have h3 : ¬ ((∃ x ∈ oth (flipX σ (r.posAt L c)) ((gviewF (PivotsS1Inv.sn r L) c).image
      fun x : P × Col => (flipX σ x.1, x.2)), x.2 = cMid) ∧
      ∃ x ∈ hl2S (flipX σ (r.posAt L c)) ((gviewF (PivotsS1Inv.sn r L) c).image
        fun x : P × Col => (flipX σ x.1, x.2)), x.2 = cOff) := by
    rintro ⟨⟨x0, hx0, hx0c⟩, ⟨x, hx, hxc⟩⟩
    obtain ⟨m0, hm0c, rfl⟩ := aq_oth r L c σ hx0
    have hm0e : m0 ≠ e := by
      rintro rfl
      rcases heH with h | h | h <;> rw [h] at hx0c <;> exact absurd hx0c (by first | decide | (dsimp only; decide))
    have hy0 : r.posAt L m0 1 = Y := (hoth m0 hm0c hm0e).2.2.1 hx0c
    have hx0b : (flipX σ (r.posAt L m0), colAt r L m0) ∈ belowS (flipX σ (r.posAt L c))
        ((gviewF (PivotsS1Inv.sn r L) c).image fun x : P × Col => (flipX σ x.1, x.2)) :=
      Finset.mem_filter.2 ⟨hx0, by simp only [EntryRule.er_fl1]; linarith⟩
    have hbne : (belowS (flipX σ (r.posAt L c))
        ((gviewF (PivotsS1Inv.sn r L) c).image fun x : P × Col => (flipX σ x.1, x.2))).Nonempty :=
      ⟨_, hx0b⟩
    have hl2 : Y ≤ hl2Y (flipX σ (r.posAt L c))
        ((gviewF (PivotsS1Inv.sn r L) c).image fun x : P × Col => (flipX σ x.1, x.2)) := by
      unfold hl2Y
      rw [dif_pos hbne]
      refine le_trans ?_ (Finset.le_sup' (fun x : P × Col => x.1 1) hx0b)
      simp only [EntryRule.er_fl1, hy0, le_refl]
    obtain ⟨hxb, hxy⟩ := Finset.mem_filter.1 hx
    obtain ⟨m, hmc, rfl⟩ := aq_oth r L c σ (Finset.mem_filter.1 hxb).1
    by_cases hme : m = e
    · rw [hme] at hxc
      rcases heH with h | h | h <;> rw [h] at hxc <;> exact absurd hxc (by first | decide | (dsimp only; decide))
    · obtain ⟨-, hle, -, hoff⟩ := hoth m hmc hme
      simp only [EntryRule.er_fl1] at hxy
      exact hoff (by linarith) hxc
  have hb := PivotsS1Inv.iv_b_hmove (flipX σ (r.posAt L c))
    ((gviewF (PivotsS1Inv.sn r L) c).image fun x : P × Col => (flipX σ x.1, x.2))
  unfold hmoveRule at hb
  rw [dif_neg hM, if_neg hCV, if_neg h3] at hb
  unfold PivotsS1Inv.gR
  rw [hc, PivotsS1Inv.iv_g1, hb]

/-- **No quiet epoch**: after the first epoch from `s₀`, before a ready time, some robot of the
topmost start line changes its colour in every epoch. -/
theorem al_quiet (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i j : Fin k) (hij : i ≠ j) (hy : inst.start i 1 = inst.start j 1)
    (htop : ∀ l, inst.start l 1 ≤ inst.start i 1)
    (a b : Fin k) (hab : a ≠ b) (ha : inst.start a 1 = inst.start i 1)
    (hb : inst.start b 1 = inst.start i 1)
    (hend : ∀ l, inst.start l 1 = inst.start i 1 →
      inst.start a 0 ≤ inst.start l 0 ∧ inst.start l 0 ≤ inst.start b 0) :
    ∀ s₀, (colAt r s₀ a ∈ ({cHmove, cAmove, cPivot} : Finset Col) ∧
        colAt r s₀ b ∈ ({cHmove, cAmove, cPivot} : Finset Col) ∧
        ∀ l, l ≠ a → l ≠ b → (colAt r s₀ l = cOff ∨ colAt r s₀ l = cMid) ∧
          r.posAt s₀ l = inst.start l) →
      ∀ s s₁ s' u, s₀ ≤ s → r.EpochOn d.crashedᶜ s s₁ → s₁ ≤ s' → r.EpochOn d.crashedᶜ s' u →
      (∀ t' ≤ u, ¬ (∃ x y : Fin k, x ≠ y ∧ colAt r t' x = cPivot ∧ colAt r t' y = cPivot ∧
          r.posAt t' x 1 = r.posAt t' y 1 ∧
          ∀ l, l ≠ x → l ≠ y → (colAt r t' l = cOff ∨ colAt r t' l = cMid) ∧
            r.posAt t' l 1 + 8 < r.posAt t' x 1)) →
      (∀ τ, s' ≤ τ → τ ≤ u → ∀ l, inst.start l 1 = inst.start i 1 →
        colAt r τ l = colAt r s' l) →
      False := by
  classical
  intro s₀ hs₀ s s₁ s' u hss hep₁ hs₁ hep NR hcon
  have hcr : d.crashed = ∅ := by
    obtain ⟨-, -, ⟨hfin, hcard⟩, -, -⟩ := hadm
    have hc : d.crashed.ncard ≤ 0 := hcard
    exact (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hc)
  have hR : ∀ t ≤ u, ¬ PivotsS1Inv.Ready r t := fun t ht => NR t ht
  have hG : ∀ t ≤ u, PivotsS1Inv.G inst r (inst.start i 1) a b t := fun t ht =>
    PivotsS1Inv.iv_all k inst hk hinj hfat r d hadm i j hij hy htop a b hab ha hb hend t
      (fun t' h' => NR t' (by omega))
  have hJ : ∀ t ≤ u, ∀ c e, (c = a ∧ e = b) ∨ (c = b ∧ e = a) →
      PivotsS1AlignMono.AJ r t c e := by
    intro t
    induction t with
    | zero => intro _ c e _; exact PivotsS1AlignMono.aj_zero inst r d hadm c e
    | succ t ih =>
      intro ht c e hce
      exact PivotsS1AlignMono.aj_step inst r d hadm i htop a b hab ha hb t
        (fun L hL => hG L (by omega)) (fun L hL => hR L (by omega)) (ih (by omega)) c e hce
  have hH : ∀ t, s₀ ≤ t → t ≤ u →
      PivotsS1AlignMono.HAP (colAt r t a) ∧ PivotsS1AlignMono.HAP (colAt r t b) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; exact ⟨PivotsS1AlignMono.am_hap_mem hs₀.1,
        PivotsS1AlignMono.am_hap_mem hs₀.2.1⟩
    | succ t hst ih =>
      intro htT
      have ih' := ih (by omega)
      have step : ∀ c e, (c = a ∧ e = b) ∨ (c = b ∧ e = a) →
          PivotsS1AlignMono.HAP (colAt r t c) → PivotsS1AlignMono.HAP (colAt r (t + 1) c) := by
        intro c e hce hc
        rcases PivotsS1AlignMono.am_cases r t c with ⟨hc', -⟩ | ⟨-, hc', -⟩ |
            ⟨hev, a', cf, hph⟩ | ⟨-, -, -, -, -, hcc, -⟩ | ⟨-, -, -, -, hcc, -⟩
        · rw [(PivotsS1AlignMono.am_pc r hc').1]; exact hc
        · rw [(PivotsS1AlignMono.am_pc r hc').1]; exact hc
        · obtain ⟨-, -, _y, -, -, hA, hP, hHm⟩ := PivotsS1AlignMono.am_end_compute r d hadm i
            htop a b hab t (fun L hL => hG L (by omega)) (fun L hL => hR L (by omega)) c e hce
            hev a' cf hph
          rcases hc with h | h | h
          · rcases hHm h with ⟨hn, -⟩ | ⟨hn, -⟩
            · rcases hn with hn | hn
              · exact Or.inl hn
              · exact Or.inr (Or.inr hn)
            · exact Or.inr (Or.inl hn)
          · exact Or.inr (Or.inr (hA h).1)
          · rcases (hP h).2 with hn | ⟨hn, -⟩
            · exact Or.inr (Or.inr hn)
            · exact Or.inl hn
        · rw [hcc]; exact hc
        · rw [hcc]; exact hc
      exact ⟨step a b (Or.inl ⟨rfl, rfl⟩) ih'.1, step b a (Or.inr ⟨rfl, rfl⟩) ih'.2⟩
  have hsu : s' ≤ u := hep.1
  have hs0' : s₀ ≤ s' := le_trans hss (le_trans hep₁.1 hs₁)
  -- every robot of the topmost start line computes, in the epoch, on a snapshot of the epoch
  have hstep : ∀ l, inst.start l 1 = inst.start i 1 → ∃ L σ, s' ≤ L ∧ L ≤ u ∧
      (σ = 1 ∨ σ = -1) ∧ (PivotsS1Inv.gR r L σ l).1 = colAt r s' l := by
    intro l hlY
    have hl : l ∈ d.crashedᶜ := by simp [hcr]
    obtain ⟨a', b', hsa, hab', hbu, hLk, hC⟩ : ∃ a b, s' ≤ a ∧ a ≤ b ∧ b < u ∧
        r.Looks a l ∧ r.Completes b l := by
      rcases hep.2 l hl with ⟨t, -, hHt⟩ | h
      · exact absurd hHt.1 (by rw [show axes_fat.terminate = false from rfl]; decide)
      · exact h
    obtain ⟨y, hy'⟩ := hC.2
    obtain ⟨c, hac, hcb, hev, hph⟩ := aq_look_compute r hLk.1 hLk.2 hab' hy'
    obtain ⟨-, σ, hσ, hcol, -⟩ := Bridge.compute_gRule inst r d hadm c l _ _ hev hph
    refine ⟨a', σ, hsa, by omega, hσ, ?_⟩
    rw [← hcon (c + 1) (by omega) (by omega) l hlY]
    exact hcol.symm
  have hendY : ∀ c, c = a ∨ c = b → inst.start c 1 = inst.start i 1 := by
    rintro c (rfl | rfl)
    exacts [ha, hb]
  have hHAP : ∀ L, s' ≤ L → L ≤ u → ∀ c, c = a ∨ c = b →
      PivotsS1AlignMono.HAP (colAt r L c) := by
    intro L h1 h2 c hc
    rcases hc with rfl | rfl
    exacts [(hH L (by omega) h2).1, (hH L (by omega) h2).2]
  have hhigh : ∀ L, s' ≤ L → L ≤ u → ∀ c, c = a ∨ c = b →
      inst.start i 1 + 8 < r.posAt L c 1 :=
    fun L h1 h2 c hc => PivotsS1AlignMono.am_en_hap (hG L h2) c hc (hHAP L h1 h2 c hc)
  have hne : ∀ L, L ≤ u → ∀ m, m ≠ a → m ≠ b →
      (colAt r L m = cOff ∨ colAt r L m = cMid) ∧ r.posAt L m = inst.start m ∧
      (inst.start m 1 < inst.start i 1 → colAt r L m = cOff) := by
    intro L h m h1 h2
    obtain ⟨x1, x2, x3, -⟩ := (hG L h m).1 h1 h2
    exact ⟨x1, x2, x3⟩
  have hnotend : ∀ L, s' ≤ L → L ≤ u → ∀ m, (colAt r L m = cOff ∨ colAt r L m = cMid) →
      m ≠ a ∧ m ≠ b := by
    intro L h1 h2 m hm
    have hx : ∀ c, c = a ∨ c = b → c ≠ m := by
      intro c hc hcm
      subst hcm
      rcases hHAP L h1 h2 c hc with h | h | h <;> rcases hm with h' | h' <;> rw [h] at h' <;>
        exact absurd h' (by decide)
    exact ⟨fun h => hx a (Or.inl rfl) h.symm, fun h => hx b (Or.inr rfl) h.symm⟩
  by_cases hA : ∃ m, inst.start m 1 = inst.start i 1 ∧ colAt r s' m = cOff
  · obtain ⟨m0, hm0Y, hm0⟩ := hA
    obtain ⟨hm0a, hm0b⟩ := hnotend s' le_rfl hsu m0 (Or.inl hm0)
    by_cases hA1 : ∃ n, inst.start n 1 = inst.start i 1 ∧ colAt r s' n = cMid
    · -- (1) an `off` robot of the line next to a `mid` one
      obtain ⟨n1, hn1Y, hn1⟩ := hA1
      set PS := (Finset.univ : Finset (Fin k × Fin k)).filter (fun q =>
        inst.start q.1 1 = inst.start i 1 ∧ colAt r s' q.1 = cOff ∧
          inst.start q.2 1 = inst.start i 1 ∧ colAt r s' q.2 = cMid) with hPS
      have hPSne : PS.Nonempty :=
        ⟨(m0, n1), Finset.mem_filter.2 ⟨Finset.mem_univ _, hm0Y, hm0, hn1Y, hn1⟩⟩
      obtain ⟨q, hqm, hqmin⟩ :=
        PS.exists_min_image (fun q => |inst.start q.1 0 - inst.start q.2 0|) hPSne
      obtain ⟨-, hl0Y, hl0c, hn0Y, hn0c⟩ := Finset.mem_filter.1 hqm
      obtain ⟨l0, n0⟩ := q
      dsimp only at hl0Y hl0c hn0Y hn0c hqmin
      have hln : l0 ≠ n0 := by
        rintro rfl
        rw [hl0c] at hn0c
        exact absurd hn0c (by decide)
      obtain ⟨L, σ, hsL, hLu, hσ, hcol⟩ := hstep l0 hl0Y
      have hGL := hG L hLu
      obtain ⟨hl0a, hl0b⟩ := hnotend s' le_rfl hsu l0 (Or.inl hl0c)
      obtain ⟨hn0a, hn0b⟩ := hnotend s' le_rfl hsu n0 (Or.inr hn0c)
      have hpl : r.posAt L l0 = inst.start l0 := (hne L hLu l0 hl0a hl0b).2.1
      have hpn : r.posAt L n0 = inst.start n0 := (hne L hLu n0 hn0a hn0b).2.1
      have hcl : colAt r L l0 = cOff := (hcon L hsL hLu l0 hl0Y).trans hl0c
      have hcn : colAt r L n0 = cMid := (hcon L hsL hLu n0 hn0Y).trans hn0c
      have hpos : ∀ m, (m = a ∨ m = b) ∨ ((m ≠ a ∧ m ≠ b) ∧ r.posAt L m = inst.start m) := by
        intro m
        by_cases hm : m = a ∨ m = b
        · exact Or.inl hm
        · push Not at hm
          exact Or.inr ⟨hm, (hne L hLu m hm.1 hm.2).2.1⟩
      have hsees : SeesFatBoundary (r.posAt L) l0 n0 := by
        refine PivotsS1UpSight.up_sight (r.posAt L)
          (PhaseCertUseS1.sep_all_cert k inst hk hinj hfat r d hadm L) l0 n0 hln (inst.start i 1)
          (by rw [hpl, hl0Y]) (by rw [hpn, hn0Y]) (fun m hml hmn hmY => ?_) (fun m _ _ => ?_)
        · rintro ⟨h1, h2⟩
          rw [hpl, hpn] at h1 h2
          rcases hpos m with hm | ⟨⟨hma, hmb⟩, hp⟩
          · have := hhigh L hsL hLu m hm
            linarith
          · rw [hp] at hmY h1 h2
            obtain ⟨b1, b2⟩ := aq_betw h1 h2
            rcases (hne s' hsu m hma hmb).1 with hc | hc
            · have := hqmin (m, n0)
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmY, hc, hn0Y, hn0c⟩)
              dsimp only at this
              linarith
            · have := hqmin (l0, m)
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl0Y, hl0c, hmY, hc⟩)
              dsimp only at this
              linarith
        · rcases hpos m with hm | ⟨-, hp⟩
          · right
            have := hhigh L hsL hLu m hm
            linarith
          · left
            rw [hp]
            exact htop m
      have hT0 := PivotsS1Inv.iv_notTwo htop hGL (hR L hLu) l0 1
      rw [aq_img1] at hT0
      have habove : ∀ w ∈ gviewF (PivotsS1Inv.sn r L) l0, r.posAt L l0 1 < w.1 1 →
          w.2 ∈ moverS1 := by
        intro w hw hlt
        obtain ⟨e, -, rfl⟩ := (Bridge.fb_mem_gviewF _ l0 w).1 hw
        change r.posAt L l0 1 < r.posAt L e 1 at hlt
        show colAt r L e ∈ moverS1
        rw [hpl, hl0Y] at hlt
        rcases hpos e with he | ⟨-, hp⟩
        · rcases hHAP L hsL hLu e he with h | h | h <;> rw [h] <;> decide
        · rw [hp] at hlt
          have := htop e
          linarith
      have hlow : ∀ w ∈ gviewF (PivotsS1Inv.sn r L) l0, w.1 1 ≤ r.posAt L l0 1 →
          w.2 = cOff ∨ w.2 = cCand ∨ w.2 = cMid := by
        intro w hw hle
        obtain ⟨e, -, rfl⟩ := (Bridge.fb_mem_gviewF _ l0 w).1 hw
        change r.posAt L e 1 ≤ r.posAt L l0 1 at hle
        show colAt r L e = cOff ∨ colAt r L e = cCand ∨ colAt r L e = cMid
        rw [hpl, hl0Y] at hle
        rcases hpos e with he | ⟨⟨hea, heb⟩, -⟩
        · have := hhigh L hsL hLu e he
          linarith
        · rcases (hne L hLu e hea heb).1 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      have hline : ∃ w ∈ gviewF (PivotsS1Inv.sn r L) l0, w.1 ≠ r.posAt L l0 ∧
          w.1 1 = r.posAt L l0 1 ∧ (w.2 = cCand ∨ w.2 = cMid) := by
        refine ⟨PivotsS1Inv.sn r L n0, (Bridge.fb_mem_gviewF _ l0 _).2
          ⟨n0, Or.inr ⟨hln.symm, hsees⟩, rfl⟩, ?_, ?_, ?_⟩
        · show r.posAt L n0 ≠ r.posAt L l0
          rw [hpl, hpn]
          exact fun h => hln (hinj h).symm
        · show r.posAt L n0 1 = r.posAt L l0 1
          rw [hpl, hpn, hl0Y, hn0Y]
        · show colAt r L n0 = cCand ∨ colAt r L n0 = cMid
          exact Or.inr hcn
      have hne' := PivotsS1UpRule.up_rule_off σ hσ (r.posAt L l0)
        (gviewF (PivotsS1Inv.sn r L) l0) hT0 habove hlow (Or.inr hline)
      apply hne'
      have h2 : (PivotsS1Inv.gR r L σ l0).1 = cOff := hcol.trans hl0c
      unfold PivotsS1Inv.gR at h2
      rwa [hcl] at h2
    · -- (1') every inner robot of the line is `off`: a departed end's nearest line-mate
      push Not at hA1
      set SS := (Finset.univ : Finset (Fin k)).filter (fun n =>
        inst.start n 1 = inst.start i 1 ∧ n ≠ a) with hSS
      have hSSne : SS.Nonempty := ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb, hab.symm⟩⟩
      obtain ⟨n, hnm, hnmin⟩ :=
        SS.exists_min_image (fun n => |inst.start n 0 - inst.start a 0|) hSSne
      obtain ⟨-, hnY, hna⟩ := Finset.mem_filter.1 hnm
      have hcA : colAt r s' a ∉ ({cOff, cCand} : Finset Col) := by
        rcases hHAP s' le_rfl hsu a (Or.inl rfl) with h | h | h <;> rw [h] <;> decide
      have hnoff := PivotsS1UpLeft.up_left k inst hk hinj hfat r d hadm i j hij hy htop a b hab
        ha hb hend s' (fun t' h' => NR t' (by omega)) a (Or.inl rfl) hcA n hnY hna
        (fun m hmY hma => hnmin m (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmY, hma⟩))
      have hnb : n = b := by
        by_contra hnb
        rcases (hne s' hsu n hna hnb).1 with h | h
        · exact hnoff h
        · exact hA1 n hnY h
      have hmin := hnmin m0 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm0Y, hm0a⟩)
      rw [hnb] at hmin
      dsimp only at hmin
      obtain ⟨h1, h2⟩ := hend m0 hm0Y
      have h1' : inst.start a 0 < inst.start m0 0 := lt_of_le_of_ne h1
        (fun h => hm0a (hinj (PivotsS1Inv.iv_pt_eq h (ha.trans hm0Y.symm))).symm)
      have h2' : inst.start m0 0 < inst.start b 0 := lt_of_le_of_ne h2
        (fun h => hm0b (hinj (PivotsS1Inv.iv_pt_eq h (hm0Y.trans hb.symm))))
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hmin
      linarith
  · -- (2) every inner robot of the line is `mid`
    push Not at hA
    have hnA : ∀ c, c = a ∨ c = b → colAt r s' c ≠ cAmove := by
      intro c hc hA'
      obtain ⟨L, σ, hsL, hLu, hσ, hcol⟩ := hstep c (hendY c hc)
      have h1 := PivotsS1AlignMono.am_outA r L c σ hσ
        ((hcon L hsL hLu c (hendY c hc)).trans hA')
      rw [h1, hA'] at hcol
      exact absurd hcol (by first | decide | (dsimp only; decide))
    have hHP : ∀ L, s' ≤ L → L ≤ u → ∀ c, c = a ∨ c = b →
        colAt r L c = cHmove ∨ colAt r L c = cPivot := by
      intro L h1 h2 c hc
      rw [hcon L h1 h2 c (hendY c hc)]
      rcases hHAP s' le_rfl hsu c hc with h | h | h
      · exact Or.inl h
      · exact absurd h (hnA c hc)
      · exact Or.inr h
    have hfix : ∀ c e, (c = a ∧ e = b) ∨ (c = b ∧ e = a) → ∀ t, s' ≤ t → t ≤ u →
        r.posAt t c 1 = r.posAt s' c 1 := by
      intro c e hce t ht
      have hc : c = a ∨ c = b := by
        rcases hce with ⟨h, -⟩ | ⟨h, -⟩
        exacts [Or.inl h, Or.inr h]
      induction t, ht using Nat.le_induction with
      | base => intro _; rfl
      | succ t hst ih =>
        intro htu
        rw [← ih (by omega)]
        have hcol := hHP t hst (by omega) c hc
        rcases PivotsS1AlignMono.am_cases r t c with ⟨h1, -⟩ | ⟨-, h1, -⟩ |
            ⟨hev, a', cf, hph⟩ | ⟨y, q, hy', hq', hp, -, -⟩ | ⟨-, y, hy', hp, -, -⟩
        · exact (PivotsS1AlignMono.am_pc r h1).2
        · exact (PivotsS1AlignMono.am_pc r h1).2
        · rw [PivotsS1AlignMono.am_cpos r t c hev a' cf hph]
        · have hy1 := ((hJ t (by omega) c e hce).1 y hy').1 hcol
          rw [hp]
          exact PivotsS1AlignMono.am_seg_eq hq' hy1
        · have hy1 := ((hJ t (by omega) c e hce).1 y hy').1 hcol
          rw [hp]
          exact hy1
    have hothL : ∀ L, s' ≤ L → L ≤ u → ∀ c e, (c = a ∧ e = b) ∨ (c = b ∧ e = a) →
        ∀ m, m ≠ c → m ≠ e →
        (colAt r L m = cOff ∨ colAt r L m = cMid) ∧ r.posAt L m 1 ≤ inst.start i 1 ∧
        (colAt r L m = cMid → r.posAt L m 1 = inst.start i 1) ∧
        (r.posAt L m 1 = inst.start i 1 → colAt r L m ≠ cOff) := by
      intro L h1 h2 c e hce m hmc hme
      have hmab : m ≠ a ∧ m ≠ b := by
        rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨hmc, hme⟩, ⟨hme, hmc⟩]
      obtain ⟨hc1, hp, hlow⟩ := hne L h2 m hmab.1 hmab.2
      rw [hp]
      refine ⟨hc1, htop m, fun hm => ?_, fun hmY => ?_⟩
      · rcases lt_or_eq_of_le (htop m) with h | h
        · rw [hlow h] at hm
          exact absurd hm (by decide)
        · exact h
      · rw [hcon L h1 h2 m hmY]
        exact hA m hmY
    have hsee : ∀ L, s' ≤ L → L ≤ u → ∀ c e, (c = a ∧ e = b) ∨ (c = b ∧ e = a) →
        SeesFatBoundary (r.posAt L) c e := by
      intro L h1 h2 c e hce
      obtain ⟨hc, he⟩ : (c = a ∨ c = b) ∧ (e = a ∨ e = b) := by
        rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨Or.inl rfl, Or.inr rfl⟩, ⟨Or.inr rfl, Or.inl rfl⟩]
      have hec : c ≠ e := by
        rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hab, hab.symm]
      have h3 := hhigh L h1 h2 c hc
      have h4 := hhigh L h1 h2 e he
      exact PivotsS1AlignSight.al_sight (r.posAt L) c e hec (inst.start i 1) (by linarith)
        (by linarith) (fun m hmc hme => (hothL L h1 h2 c e hce m hmc hme).2.1)
    have hkey : ∀ c e, (c = a ∧ e = b) ∨ (c = b ∧ e = a) →
        (colAt r s' c = cHmove → r.posAt s' e 1 ≤ r.posAt s' c 1 → False) ∧
        (colAt r s' c = cHmove → colAt r s' e = cPivot → r.posAt s' c 1 < r.posAt s' e 1 →
          False) ∧
        (colAt r s' c = cPivot → colAt r s' e = cPivot → r.posAt s' c 1 < r.posAt s' e 1 →
          False) := by
      intro c e hce
      have hce' : (e = a ∧ c = b) ∨ (e = b ∧ c = a) := by
        rcases hce with ⟨h1, h2⟩ | ⟨h1, h2⟩
        exacts [Or.inr ⟨h2, h1⟩, Or.inl ⟨h2, h1⟩]
      obtain ⟨hc, he⟩ : (c = a ∨ c = b) ∧ (e = a ∨ e = b) := by
        rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨Or.inl rfl, Or.inr rfl⟩, ⟨Or.inr rfl, Or.inl rfl⟩]
      have hec : e ≠ c := by
        rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hab.symm, hab]
      obtain ⟨L, σ, hsL, hLu, -, hcol⟩ := hstep c (hendY c hc)
      have hpc := hfix c e hce L hsL hLu
      have hpe := hfix e c hce' L hsL hLu
      have hcc := hcon L hsL hLu c (hendY c hc)
      have hce2 := hcon L hsL hLu e (hendY e he)
      have hoff : ∀ m, m ≠ c → m ≠ e → colAt r L m = cOff ∨ colAt r L m = cMid :=
        fun m h1 h2 => (hothL L hsL hLu c e hce m h1 h2).1
      refine ⟨fun h1 h2 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_⟩
      · have h8 := hhigh L hsL hLu c hc
        have := aq_hpiv r L c e σ (inst.start i 1) (hcc.trans h1) (hHAP L hsL hLu e he)
          (by rw [hpc, hpe]; exact h2) (by linarith) (hothL L hsL hLu c e hce)
        rw [this, h1] at hcol
        exact absurd hcol (by decide)
      · have := aq_amove r L c e hec σ (hcc.trans h1) (hce2.trans h2)
          (by rw [hpc, hpe]; exact h3) (hsee L hsL hLu c e hce) hoff
        rw [this, h1] at hcol
        exact absurd hcol (by decide)
      · have := aq_piv r L c e hec σ (hcc.trans h1) (hce2.trans h2)
          (by rw [hpc, hpe]; exact h3) (hsee L hsL hLu c e hce) hoff
        rw [this, h1] at hcol
        exact absurd hcol (by decide)
    have kab := hkey a b (Or.inl ⟨rfl, rfl⟩)
    have kba := hkey b a (Or.inr ⟨rfl, rfl⟩)
    rcases hHP s' le_rfl hsu a (Or.inl rfl) with hca | hca <;>
      rcases hHP s' le_rfl hsu b (Or.inr rfl) with hcb | hcb
    · rcases le_total (r.posAt s' b 1) (r.posAt s' a 1) with h | h
      · exact kab.1 hca h
      · exact kba.1 hcb h
    · rcases le_or_gt (r.posAt s' b 1) (r.posAt s' a 1) with h | h
      · exact kab.1 hca h
      · exact kab.2.1 hca hcb h
    · rcases le_or_gt (r.posAt s' a 1) (r.posAt s' b 1) with h | h
      · exact kba.1 hcb h
      · exact kba.2.1 hcb hca h
    · rcases lt_trichotomy (r.posAt s' a 1) (r.posAt s' b 1) with h | h | h
      · exact kab.2.2 hca hcb h
      · refine NR s' hsu ⟨a, b, hab, hca, hcb, h, fun l hla hlb => ⟨(hne s' hsu l hla hlb).1, ?_⟩⟩
        have h1 := (hothL s' le_rfl hsu a b (Or.inl ⟨rfl, rfl⟩) l hla hlb).2.1
        have h2 := hhigh s' le_rfl hsu a (Or.inl rfl)
        linarith
      · exact kba.2.2 hcb hca h

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1AlignQuiet
