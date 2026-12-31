module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertUseS2
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS2Vert
public import MobilityMatters.Survey.MutualVisibility.Shared.LdBHmove
public import MobilityMatters.Survey.MutualVisibility.Shared.P1BVmove

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): pivots ready, case S2, i's horizontal move, then pivot

Piece of hub task #3404 (`ready_s2`, S2 of #3395, plan of #924).
[Bhagat2024Fat] §3.3 horizontal move (p. 88).  **Statement** of `horizontal_i`: if at time `t1` robot `i`
(alone on the topmost start line) shows `cVmove`, is idle, lies more than 8 above every other start
line and every other robot is `off` at its start point, then within any 2 epochs from any `s ≥ t1`
there is a time `t ∈ [t1, T]` at which `i` shows `pivot` and the other facts still hold.  (Route:
`cVmove → (cHmove, hDest)` keeps the line; then `hmoveRule` sees no `moverS1` robot strictly above
and gives `pivot`; the other robots keep waiting as in `vertical_i`.)

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2-3.3, case S2 | `horizontal_i` | PROVED (hub task #3432; an `off` robot sees a robot above it by `PhaseCertUseS2.off_sees_above_cert`, from the phase certificate, #6200, #6239) |

Status (hub task #3432): `horizontal_i` PROVED here.  Route: (A) from time `0` the invariant of
`PivotsS2Vert` (`GoodL`, `GoodI`) holds up to the first arrival of `i`, so `i` showing `cVmove` while
idle at `t1` means that arrival happened at some `t' ≤ t1`; (B) the colours
`{hmove, amove, pivot, prefree, free, expansion, pemove, expanded}` (`sS`) are closed under the rule
(`sh_bRule_S`, using that a snapshot holds the robot's own current colour, `sh_snapcol`), so `i`
still in `cVmove` at `t1` has not left the stage `H1` (cVmove, high, not moving) and the others are
`off` at their start points holding only waiting snapshots (`GoodL3`); (C) from `t1`, `i` goes
`H1 → H2` (Compute: `(cHmove, hDest)`, same height, `sh_vmove_rule`) `→ H3` (arrival) `→ pivot`
(Compute of a `cHmove` snapshot in which every other robot is `off`: `sh_hmove_rule`), while every
other robot stays (`sh_stay_rule`: it sees a robot above, colours only off/vmove/hmove).  The first
epoch from `s` contains an arrival of `i`, which can only be `H2 → H3`; the second epoch contains
another arrival, impossible from `H3`, so `pivot` is reached before it.
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS2Horiz

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-! Helpers (hub task #3432). -/

/-- The colours a robot never leaves once it shows one of them. -/
def sS : Finset Col := {cHmove, cAmove, cPivot, cPrefree, cFree, cExpansion, cPemove, cExpanded}

theorem sh_mem (c : Col) (v : P) (h : c ∈ sS) : (c, v).1 ∈ sS := h

theorem sh_b_hmove (p : P) (O : Finset (P × Col)) : bRule p cHmove O = hmoveRule p O := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.b_hmove p O

theorem sh_b_vmove (p : P) (O : Finset (P × Col)) : bRule p cVmove O = (cHmove, hDest p O) := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.b_vmove p O

/-- The rule never leads from a colour of `sS` out of `sS`. -/
theorem sh_bRule_S (p : P) (col : Col) (O : Finset (P × Col)) (h : col ∈ sS) :
    (bRule p col O).1 ∈ sS := by
  simp only [sS, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [sh_b_hmove]
    unfold hmoveRule
    split_ifs <;> exact sh_mem _ _ (by decide)
  · unfold bRule
    rw [if_neg (show ¬ (cAmove = cOff ∨ cAmove = cMid) by decide),
      if_neg (show ¬ cAmove = cCand by decide), if_neg (show ¬ cAmove = cVmove by decide),
      if_neg (show ¬ cAmove = cHmove by decide), if_pos rfl]
    exact sh_mem _ _ (by decide)
  · unfold bRule
    rw [if_neg (show ¬ (cPivot = cOff ∨ cPivot = cMid) by decide),
      if_neg (show ¬ cPivot = cCand by decide), if_neg (show ¬ cPivot = cVmove by decide),
      if_neg (show ¬ cPivot = cHmove by decide), if_neg (show ¬ cPivot = cAmove by decide),
      if_pos rfl]
    unfold pivotRule
    split_ifs <;> exact sh_mem _ _ (by decide)
  · unfold bRule
    rw [if_neg (show ¬ (cPrefree = cOff ∨ cPrefree = cMid) by decide),
      if_neg (show ¬ cPrefree = cCand by decide), if_neg (show ¬ cPrefree = cVmove by decide),
      if_neg (show ¬ cPrefree = cHmove by decide), if_neg (show ¬ cPrefree = cAmove by decide),
      if_neg (show ¬ cPrefree = cPivot by decide), if_neg (show ¬ cPrefree = cFree by decide),
      if_pos rfl]
    unfold prefreeRule
    split_ifs <;> exact sh_mem _ _ (by decide)
  · unfold bRule
    rw [if_neg (show ¬ (cFree = cOff ∨ cFree = cMid) by decide),
      if_neg (show ¬ cFree = cCand by decide), if_neg (show ¬ cFree = cVmove by decide),
      if_neg (show ¬ cFree = cHmove by decide), if_neg (show ¬ cFree = cAmove by decide),
      if_neg (show ¬ cFree = cPivot by decide), if_pos rfl]
    unfold freeRule
    split_ifs <;> exact sh_mem _ _ (by decide)
  · unfold bRule
    rw [if_neg (show ¬ (cExpansion = cOff ∨ cExpansion = cMid) by decide),
      if_neg (show ¬ cExpansion = cCand by decide), if_neg (show ¬ cExpansion = cVmove by decide),
      if_neg (show ¬ cExpansion = cHmove by decide), if_neg (show ¬ cExpansion = cAmove by decide),
      if_neg (show ¬ cExpansion = cPivot by decide), if_neg (show ¬ cExpansion = cFree by decide),
      if_neg (show ¬ cExpansion = cPrefree by decide),
      if_pos rfl]
    unfold expRule
    split_ifs <;> exact sh_mem _ _ (by decide)
  · unfold bRule
    rw [if_neg (show ¬ (cPemove = cOff ∨ cPemove = cMid) by decide),
      if_neg (show ¬ cPemove = cCand by decide), if_neg (show ¬ cPemove = cVmove by decide),
      if_neg (show ¬ cPemove = cHmove by decide), if_neg (show ¬ cPemove = cAmove by decide),
      if_neg (show ¬ cPemove = cPivot by decide), if_neg (show ¬ cPemove = cFree by decide),
      if_neg (show ¬ cPemove = cPrefree by decide),
      if_neg (show ¬ cPemove = cExpansion by decide), if_pos rfl]
    exact sh_mem _ _ (by decide)
  · unfold bRule
    rw [if_neg (show ¬ (cExpanded = cOff ∨ cExpanded = cMid) by decide),
      if_neg (show ¬ cExpanded = cCand by decide), if_neg (show ¬ cExpanded = cVmove by decide),
      if_neg (show ¬ cExpanded = cHmove by decide), if_neg (show ¬ cExpanded = cAmove by decide),
      if_neg (show ¬ cExpanded = cPivot by decide), if_neg (show ¬ cExpanded = cFree by decide),
      if_neg (show ¬ cExpanded = cPrefree by decide),
      if_neg (show ¬ cExpanded = cExpansion by decide),
      if_neg (show ¬ cExpanded = cPemove by decide), if_pos rfl]
    unfold expandedRule
    split_ifs <;> exact sh_mem _ _ (by decide)

/-- A snapshot holds the robot's own current colour (a colour changes only at the *Compute*,
which ends the snapshot). -/
theorem sh_snapcol {n : ℕ} {sys : Common.System (Fin n)} {S : Type*}
    {alg : Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) (i : Fin n) :
    ∀ t a cf, (r.state t).phase i = .looked a cf → (cf i).2 = ((r.state t).conf i).1.2 := by
  intro t
  induction t with
  | zero =>
    intro a cf h
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    intro a cf h
    have hs : r.state (t + 1) = (r.state t).run alg paths (r.adv t) (r.ev t) := rfl
    rw [hs] at h ⊢
    rcases PivotsS2Vert.sv_cases (alg := alg) (paths := paths) (r.state t) (r.adv t) (r.ev t) i
      with ⟨hc, hp⟩ | ⟨-, hc, hp⟩ | ⟨hev, a0, cf0, hph, -⟩ | ⟨y, q, -, -, hc, hp⟩ |
        ⟨-, y, -, -, hp⟩
    · rw [hp] at h
      rw [hc]
      exact ih a cf h
    · rw [hp] at h
      cases h
      rw [hc] <;> rfl
    · rw [hev] at h
      rw [(Bridge.fb_compute (alg := alg) (paths := paths) (r.state t) (r.adv t) i a0 cf0
        hph).2] at h
      cases h
    · rw [hp] at h
      rw [hc]
      exact ih a cf h
    · rw [hp] at h
      cases h

theorem sh_gRule_fst (σ : ℝ) (p : P) (col : Col) (O : Finset (P × Col)) :
    (gRule σ p col O).1 = (bRule (flipX σ p) col (O.image (fun x => (flipX σ x.1, x.2)))).1 :=
  rfl

/-- Once robot `i` shows a colour of `sS`, it keeps showing one. -/
theorem sh_S_step {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (i : Fin k) (t : ℕ)
    (h : colAt r t i ∈ sS) : colAt r (t + 1) i ∈ sS := by
  have hc := PivotsS2Vert.sv_cases
    (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) i
  rw [← PivotsS2Vert.sv_step_state] at hc
  rcases hc with ⟨hc, -⟩ | ⟨-, hc, -⟩ | ⟨hev, a, cf, hph, -⟩ | ⟨_, _, _, _, hc, _⟩ |
      ⟨_, _, _, hc, _⟩
  · show ((r.state (t + 1)).conf i).1.2 ∈ sS
    rw [hc]; exact h
  · show ((r.state (t + 1)).conf i).1.2 ∈ sS
    rw [hc]; exact h
  · obtain ⟨-, σ, -, hcol', -⟩ := Bridge.compute_gRule inst r d hadm t i a cf hev hph
    have hcs : (cf i).2 ∈ sS := by
      rw [sh_snapcol r i t a cf hph]; exact h
    show ((r.state (t + 1)).conf i).1.2 ∈ sS
    rw [hcol', sh_gRule_fst]
    exact sh_bRule_S _ _ _ hcs
  · show ((r.state (t + 1)).conf i).1.2 ∈ sS
    rw [hc]; exact h
  · show ((r.state (t + 1)).conf i).1.2 ∈ sS
    rw [hc]; exact h

theorem sh_flip1 (σ : ℝ) (x : P) : flipX σ x 1 = x 1 := by simp [flipX]

theorem sh_hDest1 (p : P) (O : Finset (P × Col)) : hDest p O 1 = p 1 := by simp [hDest]

/-- The *Compute* of a `vertical move` robot: `horizontal move`, along its own line. -/
theorem sh_vmove_rule (σ : ℝ) (p : P) (O : Finset (P × Col)) :
    (gRule σ p cVmove O).1 = cHmove ∧ (gRule σ p cVmove O).2 1 = p 1 := by
  have hb := sh_b_vmove (flipX σ p) (O.image (fun x => (flipX σ x.1, x.2)))
  refine ⟨?_, ?_⟩
  · show (bRule (flipX σ p) cVmove (O.image (fun x => (flipX σ x.1, x.2)))).1 = cHmove
    rw [hb]
  · show flipX σ (bRule (flipX σ p) cVmove (O.image (fun x => (flipX σ x.1, x.2)))).2 1 = p 1
    rw [hb, sh_flip1]
    show hDest _ _ 1 = p 1
    rw [sh_hDest1, sh_flip1]

/-- A `horizontal move` robot that sees only `off` robots (besides its own point) turns `pivot`. -/
theorem sh_b_hmove_piv (p : P) (O : Finset (P × Col)) (h : ∀ x ∈ O, x.1 ≠ p → x.2 = cOff) :
    bRule p cHmove O = (cPivot, p) := by
  rw [sh_b_hmove]
  unfold hmoveRule
  have h1 : ¬ ((oth p O).filter (fun x => x.2 ∈ moverS1 ∧ p 1 < x.1 1)).Nonempty := by
    rintro ⟨x, hx⟩
    simp only [Finset.mem_filter, PivotsS2Vert.sv_mem_oth] at hx
    have h2 := hx.2.1
    rw [h x hx.1.1 hx.1.2] at h2
    exact absurd h2 (by decide)
  have h2 : ¬ ∃ x ∈ oth p O, x.2 = cCand ∨ x.2 = cVmove := by
    rintro ⟨x, hx, hc⟩
    rw [PivotsS2Vert.sv_mem_oth] at hx
    rw [h x hx.1 hx.2] at hc
    exact absurd hc (by decide)
  have h3 : ¬ ((∃ x ∈ oth p O, x.2 = cMid) ∧ ∃ x ∈ hl2S p O, x.2 = cOff) := by
    rintro ⟨⟨x, hx, hc⟩, -⟩
    rw [PivotsS2Vert.sv_mem_oth] at hx
    rw [h x hx.1 hx.2] at hc
    exact absurd hc (by decide)
  rw [dif_neg h1, if_neg h2, if_neg h3]

theorem sh_hmove_rule {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (h : ∀ x ∈ O, x.1 ≠ p → x.2 = cOff) : gRule σ p cHmove O = (cPivot, p) := by
  have h' : ∀ x ∈ O.image (fun x => (flipX σ x.1, x.2)), x.1 ≠ flipX σ p → x.2 = cOff := by
    intro x hx hne
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact h y hy (fun he => hne (by rw [he]))
  simp only [gRule, sh_b_hmove_piv _ _ h', Bridge.fb_flip_flip hσ]

/-- The colours shown before `i` turns `pivot`. -/
abbrev Tri (c : Col) : Prop := c = cOff ∨ c = cVmove ∨ c = cHmove

theorem sh_notTwo {O : Finset (P × Col)} (hc : ∀ x ∈ O, Tri x.2) : ¬ TwoPiv O := by
  rintro ⟨h2, -⟩
  have h : pivs O = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    intro x hx
    rcases hc x hx with h | h | h <;> rw [h] <;> decide
  rw [h] at h2
  simp at h2

/-- An `off` robot that sees a robot above it and only off / vmove / hmove colours stays. -/
theorem sh_bRule_stay (q : P) (O : Finset (P × Col)) (hab : (aboveS q O).Nonempty)
    (hc : ∀ x ∈ O, Tri x.2) : bRule q cOff O = (cOff, q) := by
  have hmem : ∀ x, x ∈ aboveS q O → x ∈ O := fun x hx => by
    simp only [aboveS, Finset.mem_filter, PivotsS2Vert.sv_mem_oth] at hx; exact hx.1.1
  unfold bRule offRule selectRule
  rw [if_pos (Or.inl rfl), if_neg (fun h => sh_notTwo hc h.1), if_neg (fun h => h rfl),
    if_neg (fun h => (Finset.nonempty_iff_ne_empty.1 hab) h.1)]
  rw [if_neg, if_neg]
  · rintro ⟨-, h2, -⟩
    obtain ⟨x, hx⟩ := hab
    have h3 := h2 x hx
    rcases hc x (hmem x hx) with h | h | h <;> rw [h] at h3 <;> exact absurd h3 (by decide)
  · rintro ⟨-, -, x, hx, h3⟩
    simp only [lineS, Finset.mem_filter, PivotsS2Vert.sv_mem_oth] at hx
    rcases hc x hx.1.1 with h | h | h <;> rw [h] at h3 <;> exact absurd h3 (by decide)

theorem sh_stay_rule {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (hab : (aboveS p O).Nonempty) (hc : ∀ x ∈ O, Tri x.2) :
    gRule σ p cOff O = (cOff, p) := by
  have hab' : (aboveS (flipX σ p) (O.image (fun x => (flipX σ x.1, x.2)))).Nonempty := by
    obtain ⟨x, hx⟩ := hab
    simp only [aboveS, Finset.mem_filter, PivotsS2Vert.sv_mem_oth] at hx
    refine ⟨(flipX σ x.1, x.2), ?_⟩
    simp only [aboveS, Finset.mem_filter, PivotsS2Vert.sv_mem_oth]
    exact ⟨⟨Finset.mem_image.2 ⟨x, hx.1.1, rfl⟩, fun h => hx.1.2 (PivotsS2Vert.sv_flip_inj hσ h)⟩,
      hx.2⟩
  have hc' : ∀ x ∈ O.image (fun x => (flipX σ x.1, x.2)), Tri x.2 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact hc y hy
  simp only [gRule, sh_bRule_stay _ _ hab' hc', Bridge.fb_flip_flip hσ]

theorem sh_seg1 {x y q : P} (hq : q ∈ segment ℝ x y) (h : y 1 = x 1) : q 1 = x 1 := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := hq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [h]
  linear_combination (x 1) * hab

/-- `x` lies more than `8` above every other start line. -/
abbrev High {k : ℕ} (inst : PlaneInstance k) (i : Fin k) (x : P) : Prop :=
  ∀ l, l ≠ i → inst.start l 1 + 8 < x 1

/-- The snapshot of a waiting `off` robot `l ≠ i`. -/
def SnapL3 {k : ℕ} (l : Fin k) (cf : Fin k → P × Col) : Prop :=
  (cf l).2 = cOff ∧ (aboveS (cf l).1 (gviewF cf l)).Nonempty ∧ ∀ j, Tri (cf j).2

/-- The other robots wait `off` at their start points. -/
def GoodL3 {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (i : Fin k)
    (t : ℕ) : Prop :=
  ∀ l, l ≠ i → colAt r t l = cOff ∧ r.posAt t l = inst.start l ∧
    ((r.state t).phase l = .idle ∨ (∃ a cf, (r.state t).phase l = .looked a cf ∧ SnapL3 l cf) ∨
      (r.state t).phase l = .moving (inst.start l))

/-- Stage 1 of `i`: `vertical move`, high, not moving. -/
def H1 {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (i : Fin k)
    (t : ℕ) : Prop :=
  colAt r t i = cVmove ∧ High inst i (r.posAt t i) ∧ ∀ y : P, (r.state t).phase i ≠ .moving y

/-- Stage 2 of `i`: `horizontal move`, moving along its line. -/
def H2 {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (i : Fin k)
    (t : ℕ) : Prop :=
  colAt r t i = cHmove ∧ ∃ y : P, (r.state t).phase i = .moving y ∧ y 1 = r.posAt t i 1 ∧
    High inst i y

/-- Stage 3 of `i`: `horizontal move`, arrived, at most a snapshot with every other robot `off`. -/
def H3 {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (i : Fin k)
    (t : ℕ) : Prop :=
  colAt r t i = cHmove ∧ High inst i (r.posAt t i) ∧
    ((r.state t).phase i = .idle ∨
      ∃ a cf, (r.state t).phase i = .looked a cf ∧ ∀ j, j ≠ i → (cf j).2 = cOff)

/-- What the theorem asks at time `t`. -/
def GoalH {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (i : Fin k)
    (t : ℕ) : Prop :=
  colAt r t i = cPivot ∧ (∀ l, l ≠ i → colAt r t l = cOff ∧ r.posAt t l = inst.start l) ∧
    High inst i (r.posAt t i)

theorem sh_H1_nc {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {i : Fin k}
    {t : ℕ} (h : H1 inst r i t) : ¬ r.Completes t i := by
  rintro ⟨-, y, hy⟩
  exact h.2.2 y hy

theorem sh_H3_nc {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {i : Fin k}
    {t : ℕ} (h : H3 inst r i t) : ¬ r.Completes t i := by
  rintro ⟨-, y, hy⟩
  rcases h with ⟨-, -, h | ⟨a, cf, h, -⟩⟩ <;> rw [h] at hy <;> cases hy

/-- The other robots keep waiting while every colour is off / vmove / hmove. -/
theorem sh_stepL (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (hi : ∀ j, j ≠ i → inst.start j 1 < inst.start i 1) (t : ℕ)
    (hL : GoodL3 inst r i t) (hcols : ∀ j, Tri (colAt r t j)) : GoodL3 inst r i (t + 1) := by
  intro l hl
  obtain ⟨hcol, hpos, hph⟩ := hL l hl
  have hc := PivotsS2Vert.sv_cases
    (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) l
  rw [← PivotsS2Vert.sv_step_state] at hc
  rcases hc with ⟨hc, hp⟩ | ⟨hidle, hc, hp⟩ | ⟨hev, a, cf, hph', hc⟩ | ⟨y, q, hy, hq, hc, hp⟩ |
      ⟨hev, y, hy, hc, hp⟩
  · refine ⟨?_, ?_, ?_⟩
    · show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; exact hcol
    · show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; exact hpos
    · rw [hp]; exact hph
  · refine ⟨?_, ?_, ?_⟩
    · show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; exact hcol
    · show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; exact hpos
    · right; left
      refine ⟨r.adv t, (r.state t).seen, hp, hcol, ?_, hcols⟩
      exact PhaseCertUseS2.off_sees_above_cert k inst hk hinj hfat r d hadm i hi t l hl hcol
  · obtain ⟨hposcf, σ, hσ, hcol', hph''⟩ :=
      Bridge.compute_gRule inst r d hadm t l a cf hev hph'
    have hsnap : SnapL3 l cf := by
      rcases hph with h | ⟨a0, cf0, h, hs⟩ | h <;> rw [h] at hph'
      · cases hph'
      · cases hph'; exact hs
      · cases hph'
    obtain ⟨hsl, hab, hcs⟩ := hsnap
    have hcv : ∀ x ∈ gviewF cf l, Tri x.2 := by
      intro x hx
      obtain ⟨j, -, rfl⟩ := (Bridge.fb_mem_gviewF cf l x).1 hx
      exact hcs j
    rw [hsl, sh_stay_rule hσ _ _ hab hcv] at hcol' hph''
    refine ⟨hcol', ?_, ?_⟩
    · show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; exact hpos
    · right; right
      rw [hph'', hposcf, hpos]
  · have hy' : y = inst.start l := by
      rcases hph with h | ⟨a0, cf0, h, hs⟩ | h <;> rw [h] at hy
      · cases hy
      · cases hy
      · cases hy; rfl
    subst hy'
    have hq' : q = inst.start l := by
      have hseg : ∀ z : P, z ∈ segment ℝ (inst.start l) (inst.start l) → z = inst.start l :=
        fun z hz => by rwa [segment_same] at hz
      have hp0 : ((r.state t).conf l).1.1 = inst.start l := hpos
      rw [hp0] at hq
      exact hseg q hq
    refine ⟨?_, ?_, ?_⟩
    · show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; exact hcol
    · show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; exact hq'
    · rw [hp]; exact hph
  · have hy' : y = inst.start l := by
      rcases hph with h | ⟨a0, cf0, h, hs⟩ | h <;> rw [h] at hy
      · cases hy
      · cases hy
      · cases hy; rfl
    refine ⟨?_, ?_, ?_⟩
    · show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; exact hcol
    · show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; exact hy'
    · left; exact hp

/-- Stage 1: `i` stays, or its *Compute* gives `horizontal move` along its line. -/
theorem sh_stepH1 (k : ℕ) (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (i : Fin k) (t : ℕ)
    (h : H1 inst r i t) : H1 inst r i (t + 1) ∨ H2 inst r i (t + 1) := by
  obtain ⟨hcol, hhigh, hnm⟩ := h
  have hc := PivotsS2Vert.sv_cases
    (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) i
  rw [← PivotsS2Vert.sv_step_state] at hc
  rcases hc with ⟨hc, hp⟩ | ⟨hidle, hc, hp⟩ | ⟨hev, a, cf, hph, hc⟩ | ⟨y, q, hy, hq, hc, hp⟩ |
      ⟨hev, y, hy, hc, hp⟩
  · left
    refine ⟨?_, ?_, ?_⟩
    · show ((r.state (t + 1)).conf i).1.2 = _
      rw [hc]; exact hcol
    · show High inst i ((r.state (t + 1)).conf i).1.1
      rw [hc]; exact hhigh
    · rw [hp]; exact hnm
  · left
    refine ⟨?_, ?_, ?_⟩
    · show ((r.state (t + 1)).conf i).1.2 = _
      rw [hc]; exact hcol
    · show High inst i ((r.state (t + 1)).conf i).1.1
      rw [hc]; exact hhigh
    · intro y
      rw [hp]
      intro h
      cases h
  · right
    obtain ⟨hposcf, σ, -, hcol', hph'⟩ := Bridge.compute_gRule inst r d hadm t i a cf hev hph
    have hsc : (cf i).2 = cVmove := (sh_snapcol r i t a cf hph).trans hcol
    rw [hsc] at hcol' hph'
    obtain ⟨hv1, hv2⟩ := sh_vmove_rule σ (cf i).1 (gviewF cf i)
    have hpos1 : r.posAt (t + 1) i = r.posAt t i := hc
    refine ⟨hcol'.trans hv1, _, hph', ?_, ?_⟩
    · rw [hv2, hposcf, hpos1]
    · intro l hl
      rw [hv2, hposcf]
      exact hhigh l hl
  · exact absurd hy (hnm y)
  · exact absurd hy (hnm y)

/-- Stage 2: `i` arrives (stage 3) or keeps moving along its line. -/
theorem sh_stepH2 (k : ℕ) (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (i : Fin k)
    (t : ℕ) (h : H2 inst r i t) :
    (r.Completes t i → H3 inst r i (t + 1)) ∧ (¬ r.Completes t i → H2 inst r i (t + 1)) := by
  obtain ⟨hcol, y, hy, hy1, hhigh⟩ := h
  have hc := PivotsS2Vert.sv_cases
    (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) i
  rw [← PivotsS2Vert.sv_step_state] at hc
  constructor
  · intro hC
    obtain ⟨hev, -⟩ := hC
    have hcol1 : colAt r (t + 1) i = colAt r t i := by
      rcases hc with ⟨hc, -⟩ | ⟨-, hc, -⟩ | ⟨hev', -⟩ | ⟨_, _, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩
      · show ((r.state (t + 1)).conf i).1.2 = _
        rw [hc]; rfl
      · show ((r.state (t + 1)).conf i).1.2 = _
        rw [hc]; rfl
      · rw [hev] at hev'; cases hev'
      · show ((r.state (t + 1)).conf i).1.2 = _
        rw [hc]; rfl
      · show ((r.state (t + 1)).conf i).1.2 = _
        rw [hc]; rfl
    have hpos : r.posAt (t + 1) i = y := by
      show ((r.state (t + 1)).conf i).1.1 = y
      rw [PivotsS2Vert.sv_step_state, hev]
      exact Assemble.PlaneEvents.EState.pos_arrive _ _ _ hy
    refine ⟨hcol1.trans hcol, ?_, Or.inl (Stmts.ep_idle_of_completes r ⟨hev, y, hy⟩)⟩
    rw [hpos]; exact hhigh
  · intro hnC
    rcases hc with ⟨hc, hp⟩ | ⟨hidle, -, -⟩ | ⟨-, a, cf, hph, -⟩ | ⟨y', q, hy', hq, hc, hp⟩ |
        ⟨hev, y', hy', -, -⟩
    · refine ⟨?_, y, ?_, ?_, hhigh⟩
      · show ((r.state (t + 1)).conf i).1.2 = _
        rw [hc]; exact hcol
      · rw [hp]; exact hy
      · have hp' : r.posAt (t + 1) i = r.posAt t i := by
          show ((r.state (t + 1)).conf i).1.1 = _
          rw [hc]; rfl
        rw [hp']; exact hy1
    · rw [hy] at hidle; cases hidle
    · rw [hy] at hph; cases hph
    · have hyy : y' = y := by
        rw [hy] at hy'
        cases hy'
        rfl
      rw [hyy] at hq
      have hq' : q ∈ segment ℝ (r.posAt t i) y := hq
      refine ⟨?_, y, ?_, ?_, hhigh⟩
      · show ((r.state (t + 1)).conf i).1.2 = _
        rw [hc]; exact hcol
      · rw [hp]; exact hy
      · have hp' : r.posAt (t + 1) i = q := by
          show ((r.state (t + 1)).conf i).1.1 = q
          rw [hc]
        rw [hp', sh_seg1 hq' hy1]
        exact hy1
    · exact absurd ⟨hev, y', hy'⟩ hnC

/-- Stage 3: `i` stays, or its *Compute* turns it `pivot` where it is. -/
theorem sh_stepH3 (k : ℕ) (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (i : Fin k) (t : ℕ)
    (hL : GoodL3 inst r i t) (h : H3 inst r i t) :
    H3 inst r i (t + 1) ∨ (colAt r (t + 1) i = cPivot ∧ High inst i (r.posAt (t + 1) i)) := by
  obtain ⟨hcol, hhigh, hph⟩ := h
  have hc := PivotsS2Vert.sv_cases
    (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) i
  rw [← PivotsS2Vert.sv_step_state] at hc
  rcases hc with ⟨hc, hp⟩ | ⟨hidle, hc, hp⟩ | ⟨hev, a, cf, hph', hc⟩ | ⟨y, q, hy, hq, hc, hp⟩ |
      ⟨hev, y, hy, hc, hp⟩
  · left
    refine ⟨?_, ?_, ?_⟩
    · show ((r.state (t + 1)).conf i).1.2 = _
      rw [hc]; exact hcol
    · show High inst i ((r.state (t + 1)).conf i).1.1
      rw [hc]; exact hhigh
    · rw [hp]; exact hph
  · left
    refine ⟨?_, ?_, Or.inr ⟨r.adv t, (r.state t).seen, hp, fun j hj => (hL j hj).1⟩⟩
    · show ((r.state (t + 1)).conf i).1.2 = _
      rw [hc]; exact hcol
    · show High inst i ((r.state (t + 1)).conf i).1.1
      rw [hc]; exact hhigh
  · right
    have hsnap : ∀ j, j ≠ i → (cf j).2 = cOff := by
      rcases hph with h | ⟨a0, cf0, h, hs⟩ <;> rw [h] at hph'
      · cases hph'
      · cases hph'; exact hs
    obtain ⟨-, σ, hσ, hcol', -⟩ := Bridge.compute_gRule inst r d hadm t i a cf hev hph'
    have hsc : (cf i).2 = cHmove := (sh_snapcol r i t a cf hph').trans hcol
    have hO : ∀ x ∈ gviewF cf i, x.1 ≠ (cf i).1 → x.2 = cOff := by
      intro x hx hne
      obtain ⟨j, -, rfl⟩ := (Bridge.fb_mem_gviewF cf i x).1 hx
      have hji : j ≠ i := fun h => hne (by rw [h])
      exact hsnap j hji
    rw [hsc, sh_hmove_rule hσ (cf i).1 (gviewF cf i) hO] at hcol'
    refine ⟨hcol', ?_⟩
    show High inst i ((r.state (t + 1)).conf i).1.1
    rw [hc]; exact hhigh
  · rcases hph with h | ⟨a0, cf0, h, -⟩ <;> rw [h] at hy <;> cases hy
  · rcases hph with h | ⟨a0, cf0, h, -⟩ <;> rw [h] at hy <;> cases hy

theorem sh_cols {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {i : Fin k}
    {t : ℕ} (hL : GoodL3 inst r i t)
    (h : H1 inst r i t ∨ H2 inst r i t ∨ H3 inst r i t) (j : Fin k) : Tri (colAt r t j) := by
  by_cases hj : j = i
  · subst hj
    rcases h with h | h | h
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1)
    · exact Or.inr (Or.inr h.1)
  · exact Or.inl (hL j hj).1

/-- One step of the stages, until `i` turns `pivot`. -/
theorem sh_stepInv (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (hi : ∀ j, j ≠ i → inst.start j 1 < inst.start i 1) (t : ℕ)
    (hL : GoodL3 inst r i t) (h : H1 inst r i t ∨ H2 inst r i t ∨ H3 inst r i t) :
    (GoodL3 inst r i (t + 1) ∧
        (H1 inst r i (t + 1) ∨ H2 inst r i (t + 1) ∨ H3 inst r i (t + 1))) ∨
      GoalH inst r i (t + 1) := by
  have hL' := sh_stepL k inst hk hinj hfat r d hadm i hi t hL (sh_cols hL h)
  rcases h with h | h | h
  · rcases sh_stepH1 k inst r d hadm i t h with h' | h'
    · exact Or.inl ⟨hL', Or.inl h'⟩
    · exact Or.inl ⟨hL', Or.inr (Or.inl h')⟩
  · by_cases hC : r.Completes t i
    · exact Or.inl ⟨hL', Or.inr (Or.inr ((sh_stepH2 k inst r i t h).1 hC))⟩
    · exact Or.inl ⟨hL', Or.inr (Or.inl ((sh_stepH2 k inst r i t h).2 hC))⟩
  · rcases sh_stepH3 k inst r d hadm i t hL h with h' | ⟨h1, h2⟩
    · exact Or.inl ⟨hL', Or.inr (Or.inr h')⟩
    · exact Or.inr ⟨h1, fun l hl => ⟨(hL' l hl).1, (hL' l hl).2.1⟩, h2⟩

/-- **i's horizontal move, then pivot** ([Bhagat2024Fat] §3.2-3.3, case S2). -/
theorem horizontal_i (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (hi : ∀ j, j ≠ i → inst.start j 1 < inst.start i 1)
    (t1 : ℕ) (h1 : colAt r t1 i = cVmove ∧ (r.state t1).phase i = .idle ∧
      (∀ l, l ≠ i → colAt r t1 l = cOff ∧ r.posAt t1 l = inst.start l) ∧
      ∀ l, l ≠ i → inst.start l 1 + 8 < r.posAt t1 i 1) :
    ∀ s T, t1 ≤ s → r.EpochsOn d.crashedᶜ 2 s T →
      ∃ t, t1 ≤ t ∧ t ≤ T ∧ colAt r t i = cPivot ∧
        (∀ l, l ≠ i → colAt r t l = cOff ∧ r.posAt t l = inst.start l) ∧
        ∀ l, l ≠ i → inst.start l 1 + 8 < r.posAt t i 1 := by
  intro s T hs hT
  have hcr : d.crashed = ∅ := by
    obtain ⟨-, -, ⟨hfin, hcard⟩, -, -⟩ := hadm
    have hc : d.crashed.ncard ≤ 0 := hcard
    exact (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hc)
  -- the history up to `i`'s first arrival (`PivotsS2Vert.sv_history`, which threads `PosI`
  -- through `sv_stepL` since the 22 Dec 2026 `prefree` edit of `Program.lean`)
  have key := PivotsS2Vert.sv_history k inst hk hinj hfat r d hadm i hi
  obtain ⟨hc1, hid1, -, -⟩ := h1
  -- (A) the first arrival of `i` happened at some `t' ≤ t1`
  obtain ⟨t', ht', hG, hLv⟩ : ∃ t' ≤ t1, PivotsS2Vert.GoalI inst r i t' ∧
      PivotsS2Vert.GoodL inst r i t' := by
    rcases key t1 with ⟨-, hI⟩ | h
    · exfalso
      rcases hI with ⟨h, -⟩ | ⟨-, y, h, -⟩
      · rw [hc1] at h; exact absurd h (by decide)
      · rw [hid1] at h; cases h
    · exact h
  have hL3' : GoodL3 inst r i t' := by
    intro l hl
    obtain ⟨a1, a2, a3⟩ := hLv l hl
    refine ⟨a1, a2, ?_⟩
    rcases a3 with h | ⟨a, cf, h, hs⟩ | h
    · exact Or.inl h
    · obtain ⟨hs1, hs2, hs3⟩ := hs
      exact Or.inr (Or.inl ⟨a, cf, h, hs1, hs2,
        fun j => (hs3 j).elim Or.inl (fun h => Or.inr (Or.inl h))⟩)
    · exact Or.inr (Or.inr h)
  have hH1' : H1 inst r i t' := ⟨hG.1, hG.2.2, fun y h => by rw [hG.2.1] at h; cases h⟩
  -- (B) `i` has not left stage 1 by `t1`
  have hmon : ∀ t, t' ≤ t → (GoodL3 inst r i t ∧ H1 inst r i t) ∨ colAt r t i ∈ sS := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact Or.inl ⟨hL3', hH1'⟩
    | succ t _ ih =>
      rcases ih with ⟨hL, hH⟩ | hS
      · rcases sh_stepInv k inst hk hinj hfat r d hadm i hi t hL (Or.inl hH) with
          ⟨hL', h | h | h⟩ | hG
        · exact Or.inl ⟨hL', h⟩
        · right; rw [h.1]; decide
        · right; rw [h.1]; decide
        · right; rw [hG.1]; decide
      · exact Or.inr (sh_S_step r d hadm i t hS)
  have hstart : GoodL3 inst r i t1 ∧ H1 inst r i t1 := by
    rcases hmon t1 ht' with h | h
    · exact h
    · rw [hc1] at h; exact absurd h (by decide)
  -- (C) the stages from `t1`
  have hQ1 : ∀ t, t1 ≤ t →
      (GoodL3 inst r i t ∧ (H1 inst r i t ∨ H2 inst r i t ∨ H3 inst r i t)) ∨
        ∃ u, t1 ≤ u ∧ u ≤ t ∧ GoalH inst r i u := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact Or.inl ⟨hstart.1, Or.inl hstart.2⟩
    | succ t ht ih =>
      rcases ih with ⟨hL, hH⟩ | ⟨u, hu1, hu2, hu⟩
      · rcases sh_stepInv k inst hk hinj hfat r d hadm i hi t hL hH with h | h
        · exact Or.inl h
        · exact Or.inr ⟨t + 1, by omega, le_rfl, h⟩
      · exact Or.inr ⟨u, hu1, by omega, hu⟩
  have hQ2 : ∀ b, t1 ≤ b → r.Completes b i → ∀ t, b + 1 ≤ t →
      (GoodL3 inst r i t ∧ H3 inst r i t) ∨ ∃ u, t1 ≤ u ∧ u ≤ t ∧ GoalH inst r i u := by
    intro b hb hC t ht
    induction t, ht using Nat.le_induction with
    | base =>
      rcases hQ1 b hb with ⟨hL, hH⟩ | ⟨u, hu1, hu2, hu⟩
      · rcases hH with h | h | h
        · exact absurd hC (sh_H1_nc h)
        · rcases sh_stepInv k inst hk hinj hfat r d hadm i hi b hL (Or.inr (Or.inl h)) with
            ⟨hL', -⟩ | hG
          · exact Or.inl ⟨hL', (sh_stepH2 k inst r i b h).1 hC⟩
          · exact Or.inr ⟨b + 1, by omega, le_rfl, hG⟩
        · exact absurd hC (sh_H3_nc h)
      · exact Or.inr ⟨u, hu1, by omega, hu⟩
    | succ t ht ih =>
      rcases ih with ⟨hL, hH⟩ | ⟨u, hu1, hu2, hu⟩
      · rcases sh_stepInv k inst hk hinj hfat r d hadm i hi t hL (Or.inr (Or.inr hH)) with
          ⟨hL', -⟩ | hG
        · rcases sh_stepH3 k inst r d hadm i t hL hH with h | h
          · exact Or.inl ⟨hL', h⟩
          · exact Or.inr ⟨t + 1, by omega, le_rfl, h.1,
              fun l hl => ⟨(hL' l hl).1, (hL' l hl).2.1⟩, h.2⟩
        · exact Or.inr ⟨t + 1, by omega, le_rfl, hG⟩
      · exact Or.inr ⟨u, hu1, by omega, hu⟩
  -- the two epochs: an arrival of `i` in each
  have hiC : i ∈ d.crashedᶜ := by simp [hcr]
  obtain ⟨u, ⟨-, hep1⟩, u', ⟨-, hep2⟩, hu'T⟩ := hT
  have hu'T' : u' ≤ T := hu'T
  obtain ⟨b, hsb, hbu, hCb⟩ : ∃ b, s ≤ b ∧ b < u ∧ r.Completes b i := by
    rcases hep1 i hiC with ⟨t, -, hH⟩ | ⟨a, b, hsa, hab, hb, -, hC⟩
    · exact absurd hH.1 (by rw [show axes_fat.terminate = false from rfl]; decide)
    · exact ⟨b, by omega, hb, hC⟩
  obtain ⟨b', hub', hb'u', hCb'⟩ : ∃ b', u ≤ b' ∧ b' < u' ∧ r.Completes b' i := by
    rcases hep2 i hiC with ⟨t, -, hH⟩ | ⟨a, b, hsa, hab, hb, -, hC⟩
    · exact absurd hH.1 (by rw [show axes_fat.terminate = false from rfl]; decide)
    · exact ⟨b, by omega, hb, hC⟩
  rcases hQ2 b (by omega) hCb b' (by omega) with ⟨-, hH3⟩ | ⟨v, hv1, hv2, hv⟩
  · exact absurd hCb' (sh_H3_nc hH3)
  · exact ⟨v, hv1, by omega, hv⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS2Horiz
