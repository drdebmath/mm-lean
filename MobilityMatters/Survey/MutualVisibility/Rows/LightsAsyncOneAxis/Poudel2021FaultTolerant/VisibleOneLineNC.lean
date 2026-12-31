module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SeenRayNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.FinalStartNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.RecordNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SameLineSettledNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.OneLineStepNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.OneLineConeNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.OneLineStaggerNC

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant] Lemmas 5.1-5.3, 5.7): all three on one start line (`poudelProgNC`)

Hub task #1793 (split from #1789).  Status: PROVED.

| source | Lean name | status |
|---|---|---|
| [Poudel2021FaultTolerant] Lemmas 5.1-5.3, 5.7 (f = 0), one start-height case | `visible_one_line` | PROVED |

One case of `ProgressVisibleNC.visible_of_halted`: once every robot has terminated, no robot `c`
lies on the open segment between two others `a`, `b`, when `a`, `c`, `b` on one start line.

Suggested route: robots of one line leave it only as endpoints, outward and downward (`GeometryNC.destNCσ_side`, `destNCσ_strip`, `SafetyNC.nc_side_left`/`nc_side_right`), so the left-to-right order of the line is kept and a later mover stays strictly above every earlier settled robot of the line (`SafetyNC.nc_strip`); the robot that turns `Final` without moving is alone at the lowest height.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.VisibleOneLineNC

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC

/-- The negation of a sign `ρ ∈ {1, -1}` is again a sign: `-ρ` is `1` when `ρ = -1` and `-1` when `ρ = 1`. -/
private theorem opposite_sign {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) : -ρ = 1 ∨ -ρ = -1 := by
  rcases hρ with rfl | rfl
  · exact Or.inr (by norm_num)
  · exact Or.inl (by norm_num)

/-- Two distinct robots `i ≠ j` whose start heights agree (`inst.start i 1 = inst.start j 1`) have distinct `ρ`-signed start abscissae, for either sign `ρ = 1 ∨ ρ = -1`: injectivity of `inst.start` forces the starts to differ, and they agree in height, so they differ in abscissa, hence in `ρ * · 0`. -/
private theorem signed_start_ne {k : ℕ} {inst : PlaneInstance k}
    (hinj : Function.Injective inst.start) {i j : Fin k} (hij : i ≠ j)
    (hy : inst.start i 1 = inst.start j 1) {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) :
    ρ * inst.start i 0 ≠ ρ * inst.start j 0 := by
  intro h
  apply hij
  apply hinj
  apply Geometry.g_ext _ hy
  rcases hρ with rfl | rfl <;> linarith

/-- If robot `i` has a decided move (`SafetyNC.NcRec r s σ i`) at time `s`, lies on the segment from `inst.start i` to its destination `SafetyNC.NcD r s σ i` at the later time `t` (`s ≤ t`), has moved (`r.posAt t i ≠ inst.start i`), and at `t` is no higher than robot `j` (`r.posAt t i 1 ≤ r.posAt t j 1`) whose start height equals `inst.start i 1` (`hy`), then `j` is still at its start at time `s`: `r.posAt s j = inst.start j`. -/
private theorem at_start_of_final_le {k : ℕ} (inst : PlaneInstance k)
    (r : RunNC k inst) (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d)
    (hstep : StepRule r) {s t : ℕ} (hst : s ≤ t) {σ : ℝ} {i j : Fin k}
    (hi : SafetyNC.NcRec r s σ i)
    (hq : r.posAt t i ∈ segment ℝ (inst.start i) (SafetyNC.NcD r s σ i))
    (hm : r.posAt t i ≠ inst.start i) (hy : inst.start j 1 = inst.start i 1)
    (hfinal : r.posAt t i 1 ≤ r.posAt t j 1) : r.posAt s j = inst.start j := by
  by_contra hne
  obtain ⟨u, -, τ, hr, hseg⟩ :=
    ((SafetyNC.nc_inv_all inst r d hadm hstep s) j).1.resolve_left hne
  have hlow := (SafetyNC.nc_strip r hr hseg hne).1
  have hlt := (SafetyNC.nc_strip r hi hq hm).2 j (hy ▸ hlow)
  have hmono := SafetyNC.nc_mono_le inst r d hadm hstep hst j
  linarith

/-- For a decided move `SafetyNC.NcRec r s σ i` of robot `i` at time `s`, if robot `j` at time `s` is at the start height of `i` (`r.posAt s j 1 = inst.start i 1`) and lies strictly to the `ρ`-side of `i`'s start (`ρ * inst.start i 0 < ρ * r.posAt s j 0`), then the move's side is opposite to `ρ`: `σ = -ρ`. -/
private theorem signed_side {k : ℕ} {inst : PlaneInstance k}
    (r : RunNC k inst) {s : ℕ} {σ ρ : ℝ} {i j : Fin k} (hi : SafetyNC.NcRec r s σ i)
    (hρ : ρ = 1 ∨ ρ = -1) (hy : r.posAt s j 1 = inst.start i 1)
    (hx : ρ * inst.start i 0 < ρ * r.posAt s j 0) : σ = -ρ := by
  rcases hρ with rfl | rfl
  · exact SafetyNC.nc_side_right r hi j hy (by linarith)
  · rw [neg_neg]
    exact SafetyNC.nc_side_left r hi j hy (by linarith)

/-- No snapshot of a decided move has robots on both `ρ`-sides of the moving robot's start: if `SafetyNC.NcRec r s σ i` holds at time `s` and robots `j` and `l` are both at `inst.start i`'s height at `s`, with `ρ * r.posAt s j 0 < ρ * inst.start i 0` and `ρ * inst.start i 0 < ρ * r.posAt s l 0`, the two sides forced by `signed_side` contradict each other. -/
private theorem no_snapshot_between {k : ℕ} {inst : PlaneInstance k}
    (r : RunNC k inst) {s : ℕ} {σ ρ : ℝ} {i j l : Fin k} (hi : SafetyNC.NcRec r s σ i)
    (hρ : ρ = 1 ∨ ρ = -1) (hj : r.posAt s j 1 = inst.start i 1)
    (hl : r.posAt s l 1 = inst.start i 1)
    (hxj : ρ * r.posAt s j 0 < ρ * inst.start i 0)
    (hxl : ρ * inst.start i 0 < ρ * r.posAt s l 0) : False := by
  have hleft := signed_side r hi (opposite_sign hρ) hj (by simpa only [neg_mul, neg_lt_neg_iff] using hxj)
  have hright := signed_side r hi hρ hl hxl
  rw [neg_neg] at hleft
  rcases hρ with rfl | rfl <;> linarith

/-- A decided move goes outward, away from a robot on the `ρ`-side: if `SafetyNC.NcRec r s σ i` holds, robot `j` at time `s` is at `inst.start i`'s height and strictly to the `ρ`-side (`ρ * inst.start i 0 < ρ * r.posAt s j 0`), and `i` at time `t` lies on the segment from `inst.start i` to `SafetyNC.NcD r s σ i`, then `ρ * r.posAt t i 0 ≤ ρ * inst.start i 0` — `i` is not past its start in the `ρ` direction. -/
private theorem signed_outward {k : ℕ} {inst : PlaneInstance k}
    (r : RunNC k inst) {s t : ℕ} {σ ρ : ℝ} {i j : Fin k} (hi : SafetyNC.NcRec r s σ i)
    (hq : r.posAt t i ∈ segment ℝ (inst.start i) (SafetyNC.NcD r s σ i))
    (hρ : ρ = 1 ∨ ρ = -1) (hy : r.posAt s j 1 = inst.start i 1)
    (hx : ρ * inst.start i 0 < ρ * r.posAt s j 0) :
    ρ * r.posAt t i 0 ≤ ρ * inst.start i 0 := by
  have hside := signed_side r hi hρ hy hx
  have h := GeometryNC.destNCσ_side σ hi.1 _ _ _ hq
  rw [hside] at h
  linarith only [h, mul_sub ρ (r.posAt t i 0) (inst.start i 0), neg_mul ρ
    (r.posAt t i 0 - inst.start i 0)]

/-- From a robot `i` still at its start at time `s` (`hi`), every other robot `j ≠ i` lies on a sight ray from `i` in the snapshot `SafetyNC.ncC r s`: there is a visible point `x` in `SafetySight.gview (SafetyNC.ncC r s) i`, different from `inst.start i`, and `α ≥ 1` with `r.posAt s j = inst.start i + α • (x.1 - inst.start i)`. Injectivity of `r.posAt s` (`hinjt`) makes the ray point distinct from `i`'s own start. -/
private theorem snapshot_ray {k : ℕ} {inst : PlaneInstance k}
    (r : RunNC k inst) (hinjt : ∀ s, Function.Injective (r.posAt s)) (s : ℕ)
    (i j : Fin k) (hij : j ≠ i) (hi : r.posAt s i = inst.start i) :
    ∃ x ∈ SafetySight.gview (SafetyNC.ncC r s) i, x.1 ≠ inst.start i ∧
      ∃ α : ℝ, 1 ≤ α ∧ r.posAt s j = inst.start i + α • (x.1 - inst.start i) := by
  obtain ⟨m, hmi, hsee, -, α, hα, heq⟩ := SeenRayNC.seen_ray (r.posAt s) (hinjt s) i j hij
  refine ⟨SafetyNC.ncC r s m, (SafetySight.mem_gview _ _ _).2 ⟨m, Or.inr ⟨hmi, hsee⟩, rfl⟩,
    ?_, α, hα, ?_⟩
  · change r.posAt s m ≠ inst.start i
    rw [← hi]
    exact fun h => hmi (hinjt s h)
  · change r.posAt s j = inst.start i + α • (r.posAt s m - inst.start i)
    rw [← hi]
    exact heq

/-- A robot `c` fixed between times `s` and `t` cannot end up strictly between two other fixed-or-moving robots `a` and `b`: if `b` has a decided move `SafetyNC.NcRec r s σ b`, has moved by time `t` onto the segment from `inst.start b` to `SafetyNC.NcD r s σ b`, and `a`, `c` have the same position at `s` and `t`, then `r.posAt t c ∉ openSegment ℝ (r.posAt t a) (r.posAt t b)`. -/
private theorem no_between_two_fixed {k : ℕ} {inst : PlaneInstance k}
    (r : RunNC k inst) (hinjt : ∀ s, Function.Injective (r.posAt s)) {s t : ℕ}
    {σ : ℝ} {a b c : Fin k} (hab : a ≠ b) (hcb : c ≠ b) (hca : c ≠ a)
    (hR : SafetyNC.NcRec r s σ b)
    (hqb : r.posAt t b ∈ segment ℝ (inst.start b) (SafetyNC.NcD r s σ b))
    (hmb : r.posAt t b ≠ inst.start b)
    (ha : r.posAt t a = r.posAt s a) (hc : r.posAt t c = r.posAt s c) :
    r.posAt t c ∉ openSegment ℝ (r.posAt t a) (r.posAt t b) := by
  intro h
  have hcone := GeometryNC.destNCσ_sees_all σ hR.1 (inst.start b)
    (SafetySight.gview (SafetyNC.ncC r s) b) {x | x = r.posAt s a ∨ x = r.posAt s c}
    (by
      rintro x (rfl | rfl)
      · exact snapshot_ray r hinjt s b a hab hR.2.2.2.2
      · exact snapshot_ray r hinjt s b c hcb hR.2.2.2.2)
    (r.posAt t b) hqb hmb (r.posAt s a) (Or.inl rfl) (r.posAt s c) (Or.inr rfl)
    (fun he => hca (hinjt s he))
  rw [ha, hc, openSegment_symm] at h
  exact hcone (openSegment_subset_segment ℝ _ _ h)

/-- In a run admitted by `hadm` following `StepRule r`, with no collisions at any time (`hsafe`) and every robot in colour `Program.cFinal` at time `t`, three distinct robots `a`, `c`, `b` whose starts share one height (`hac`, `hcb1`) and whose positions at `t` are height-ordered (`hAy`, `hBy`) have `c` not strictly between `a` and `b` at `t`: `r.posAt t c ∉ openSegment ℝ (r.posAt t a) (r.posAt t b)`. -/
private theorem no_between_ordered {k : ℕ} (inst : PlaneInstance k)
    (hinj : Function.Injective inst.start) (r : RunNC k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmittedNC inst r d) (hstep : StepRule r)
    (hsafe : ∀ n, NoCollisionOn Finset.univ (r.posAt n)) (t : ℕ)
    (hfin : ∀ i, colAt r t i = Program.cFinal) (a b c : Fin k)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hac : inst.start a 1 = inst.start c 1) (hcb1 : inst.start c 1 = inst.start b 1)
    (hAy : r.posAt t a 1 ≤ r.posAt t c 1) (hBy : r.posAt t c 1 ≤ r.posAt t b 1) :
    r.posAt t c ∉ openSegment ℝ (r.posAt t a) (r.posAt t b) := by
  intro hseg
  have hinjt (s : ℕ) : Function.Injective (r.posAt s) := by
    intro i j he
    by_contra hij
    exact hsafe s i (Finset.mem_univ _) j (Finset.mem_univ _) hij he
  have hab1 := hac.trans hcb1
  have moved {i j : Fin k} (hij : j ≠ i) (hy : inst.start i 1 = inst.start j 1) :
      r.posAt t i ≠ inst.start i := by
    intro he
    exact (ne_of_lt (FinalStartNC.final_at_start inst hinj r d hadm hstep t i (hfin i) he j hij)) hy
  have hma := moved hca hac
  have hmb := moved hcb hcb1.symm
  have hmc := moved hca.symm hac.symm
  have hrecord := RecordNC.moved_record inst r d hadm hstep
  obtain ⟨sa, hsa, σa, hra, hna, hqa⟩ := hrecord t a hma
  obtain ⟨sb, hsb, σb, hrb, hnb, hqb⟩ := hrecord t b hmb
  obtain ⟨sc, hsc, σc, hrc, hnc, hqc⟩ := hrecord t c hmc
  have hfinish := SameLineSettledNC.same_line_final inst hinj r d hadm hstep hsafe
    (SeenRayNC.seen_ray (k := k)) hrecord
  have hcaPos := at_start_of_final_le inst r d hadm hstep hsa.le hra hqa hma hac.symm hAy
  have hbaPos := at_start_of_final_le inst r d hadm hstep hsa.le hra hqa hma hab1.symm (hAy.trans hBy)
  have hbcPos := at_start_of_final_le inst r d hadm hstep hsc.le hrc hqc hmc hcb1.symm hBy
  have hcaX := signed_start_ne hinj hca hac.symm (Or.inl (rfl : (1 : ℝ) = 1))
  obtain ⟨ρ, hρ, hAC⟩ : ∃ ρ : ℝ, (ρ = 1 ∨ ρ = -1) ∧
      ρ * inst.start a 0 < ρ * inst.start c 0 := by
    rcases lt_or_gt_of_ne hcaX with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, h⟩
  have hAB : ρ * inst.start a 0 < ρ * inst.start b 0 := by
    rcases lt_or_gt_of_ne (signed_start_ne hinj hab hab1 hρ) with h | h
    · exact h
    · exact (no_snapshot_between r hra hρ (by rw [hbaPos, hab1])
        (by rw [hcaPos, hac]) (by rw [hbaPos]; exact h) (by rw [hcaPos]; exact hAC)).elim
  have hAx := signed_outward r hra hqa hρ (by rw [hcaPos, hac]) (by rw [hcaPos]; exact hAC)
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := SafetySight.openSegment_coord hseg
  have hx : ρ * r.posAt t c 0 = (1 - θ) * (ρ * r.posAt t a 0) + θ * (ρ * r.posAt t b 0) := by
    linear_combination ρ * hθ 0
  have hy := hθ 1
  have hCxBound (hCX : ρ * inst.start b 0 < ρ * inst.start c 0)
      (hcPos : r.posAt sb c = inst.start c) (hCout : ρ * inst.start c 0 ≤ ρ * r.posAt t c 0) :
      False := by
    have hBx := signed_outward r hrb hqb hρ
      (show r.posAt sb c 1 = inst.start b 1 by rw [hcPos, hcb1])
      (show ρ * inst.start b 0 < ρ * r.posAt sb c 0 by rw [hcPos]; exact hCX)
    have h1 : 0 < (1 - θ) * (ρ * r.posAt t c 0 - ρ * r.posAt t a 0) :=
      mul_pos (by linarith) (by linarith)
    have h2 : 0 < θ * (ρ * r.posAt t c 0 - ρ * r.posAt t b 0) :=
      mul_pos hθ0 (by linarith)
    nlinarith only [hx, h1, h2]
  have hCright (hCX : ρ * inst.start b 0 < ρ * inst.start c 0) :
      ρ * inst.start c 0 ≤ ρ * r.posAt t c 0 := by
    have h := signed_outward r hrc hqc (opposite_sign hρ)
      (show r.posAt sc b 1 = inst.start c 1 by rw [hbcPos, hcb1])
      (show -ρ * inst.start c 0 < -ρ * r.posAt sc b 0 by
        rw [hbcPos]; simpa only [neg_mul, neg_lt_neg_iff] using hCX)
    simpa only [neg_mul, neg_le_neg_iff] using h
  have fixed {s : ℕ} {i j : Fin k} (hst : s < t)
      (hoff : colAt r s i = Program.cOff)
      (hnb : ¬ Program.blocked (inst.start i) (SafetySight.gview (SafetyNC.ncC r s) i))
      (hy : inst.start i 1 = inst.start j 1) (hij : i ≠ j)
      (hne : r.posAt s j ≠ inst.start j) : r.posAt t j = r.posAt s j :=
    final_stays inst r d hadm hstep hst.le j (hfinish s i j hoff hnb hy hij hne)
  by_cases hcas : r.posAt sc a = inst.start a
  · have hCX : ρ * inst.start b 0 < ρ * inst.start c 0 := by
      rcases lt_or_gt_of_ne (signed_start_ne hinj hcb hcb1 hρ) with h | h
      · exact (no_snapshot_between r hrc hρ (by rw [hcas, hac]) (by rw [hbcPos, hcb1])
          (by rw [hcas]; exact hAC) (by rw [hbcPos]; exact h)).elim
      · exact h
    have hCout := hCright hCX
    have hcbs : r.posAt sb c ≠ inst.start c := fun h => hCxBound hCX h hCout
    have hcf := fixed hsb hrb.2.2.2.1 hnb hcb1.symm hcb.symm hcbs
    by_cases habs : r.posAt sb a = inst.start a
    · have hdropA := OneLineStepNC.drop_le_line r hra hqa b (by rw [hbaPos, hab1]) (by
        rw [hbaPos]
        exact fun h => (signed_start_ne hinj hab hab1 hρ) (by rw [h]))
      rw [hbaPos] at hdropA
      have hdropA' : 8 * (inst.start b 1 - r.posAt t a 1) ≤
          ρ * inst.start b 0 - ρ * inst.start a 0 := by
        rw [hab1] at hdropA
        rcases hρ with rfl | rfl
        · rw [abs_of_nonneg (by linarith)] at hdropA
          linarith
        · rw [abs_of_nonpos (by linarith)] at hdropA
          linarith
      have hClo := (SafetyNC.nc_strip r hrc hqc hmc).1
      have hdropB := OneLineStepNC.drop_le_south r hrb hqb c (by rw [← hcf, ← hcb1]; exact hClo)
      rw [← hcf] at hdropB
      have hlat := OneLineStepNC.lateral_le_drop σb hrb.1 hqb
      have hlat' : ρ * r.posAt t b 0 - ρ * inst.start b 0 ≤ inst.start b 1 - r.posAt t b 1 := by
        rcases hρ with rfl | rfl
        · linarith [le_abs_self (r.posAt t b 0 - inst.start b 0)]
        · linarith [neg_le_abs (r.posAt t b 0 - inst.start b 0)]
      have hBlt := (SafetyNC.nc_strip r hrb hqb hmb).1
      have hclt : r.posAt t c 1 < r.posAt t b 1 := by linarith
      have halt : r.posAt t a 1 < r.posAt t c 1 := by
        have hablt := hAy.trans_lt hclt
        have hprod := mul_pos hθ0 (sub_pos.2 hablt)
        nlinarith only [hy, hprod]
      exact OneLineStaggerNC.no_between_staggered hAx hAB hCX hCout hlat' hdropA'
        hdropB halt hclt hBlt hθ0 hθ1 hx hy
    · exact no_between_two_fixed r hinjt hab hcb hca hrb hqb hmb
        (fixed hsb hrb.2.2.2.1 hnb hab1.symm hab.symm habs) hcf hseg
  · have haf := fixed hsc hrc.2.2.2.1 hnc hac.symm hca hcas
    by_cases hcbs : r.posAt sb c = inst.start c
    · rcases lt_or_gt_of_ne (signed_start_ne hinj hcb hcb1 hρ) with hCX | hCX
      · have hCout := signed_outward r hrc hqc hρ
          (show r.posAt sc b 1 = inst.start c 1 by rw [hbcPos, hcb1])
          (show ρ * inst.start c 0 < ρ * r.posAt sc b 0 by rw [hbcPos]; exact hCX)
        have hBout : ρ * inst.start b 0 ≤ ρ * r.posAt t b 0 := by
          have h := signed_outward r hrb hqb (opposite_sign hρ)
            (show r.posAt sb c 1 = inst.start b 1 by rw [hcbs, hcb1])
            (show -ρ * inst.start b 0 < -ρ * r.posAt sb c 0 by
              rw [hcbs]; simpa only [neg_mul, neg_lt_neg_iff] using hCX)
          simpa only [neg_mul, neg_le_neg_iff] using h
        have hAlo : r.posAt sc a 1 < inst.start c 1 := by
          obtain ⟨s, -, σ, hR, -, hq⟩ := hrecord sc a hcas
          rw [← hac]
          exact (SafetyNC.nc_strip r hR hq hcas).1
        have hAray := snapshot_ray r hinjt sc c a hca.symm hrc.2.2.2.2
        have hBray := snapshot_ray r hinjt sc c b hcb.symm hrc.2.2.2.2
        rw [hbcPos] at hBray
        have h := OneLineConeNC.no_between_after_outward σc ρ hrc.1 hρ hAray hBray
          hcb1.symm hAlo hCX (by rw [← haf]; linarith) hqc hCout hBout
          (SafetyNC.nc_below inst r d hadm hstep t b)
        rw [haf] at hseg
        exact h hseg
      · exact hCxBound hCX hcbs (hCright hCX)
    · have hcf := fixed hsb hrb.2.2.2.1 hnb hcb1.symm hcb.symm hcbs
      have hscb : sc ≤ sb := by
        by_contra h
        exact hcbs (SafetyNC.nf_off_all inst r d hadm hstep sb c
          (SafetyNC.nf_off_before r hstep (by omega) hrc.2.2.2.1)).1
      have haB := final_stays inst r d hadm hstep hscb a
        (hfinish sc c a hrc.2.2.2.1 hnc hac.symm hca hcas)
      exact no_between_two_fixed r hinjt hab hcb hca hrb hqb hmb (haf.trans haB.symm) hcf hseg

/-- **Final visibility, one start-height case** (`poudelProgNC`). -/
theorem visible_one_line {k : ℕ} (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (r : RunNC k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmittedNC inst r d) (hstep : StepRule r)
    (hsafe : ∀ t, NoCollisionOn Finset.univ (r.posAt t)) (t : ℕ)
    (hall : ∀ i, ∃ t' < t, r.HaltsAt t' i) (a b c : Fin k) (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) (hac : inst.start a 1 = inst.start c 1)
    (hcb1 : inst.start c 1 = inst.start b 1) :
    r.posAt t c ∉ openSegment ℝ (r.posAt t a) (r.posAt t b) := by
  have _ := hk
  intro h
  have hfin (i : Fin k) : colAt r t i = Program.cFinal := by
    obtain ⟨u, hut, hhalt⟩ := hall i
    have hmono := colour_mono inst r d hadm hstep hut.le i
    rw [halts_final inst r d hadm hstep hhalt] at hmono
    exact pf_final_max hmono
  have ordered_heights {x y z : P} (hxy : x 1 ≤ y 1) (hz : z ∈ openSegment ℝ x y) :
      x 1 ≤ z 1 ∧ z 1 ≤ y 1 := by
    rcases hxy.lt_or_eq with hlt | heq
    · rw [openSegment_symm] at hz
      have ho := SafetySight.openSegment_coord_lt hz hlt
      exact ⟨ho.1.le, ho.2.le⟩
    · rw [SafetySight.openSegment_coord_eq hz heq, heq]
      exact ⟨le_rfl, le_rfl⟩
  rcases le_total (r.posAt t a 1) (r.posAt t b 1) with haby | hbay
  · obtain ⟨ha, hb⟩ := ordered_heights haby h
    exact no_between_ordered inst hinj r d hadm hstep hsafe t hfin a b c hab hca hcb
      hac hcb1 ha hb h
  · rw [openSegment_symm] at h
    obtain ⟨hb, ha⟩ := ordered_heights hbay h
    exact no_between_ordered inst hinj r d hadm hstep hsafe t hfin b a c hab.symm hcb hca
      hcb1.symm hac.symm hb ha h

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.VisibleOneLineNC
