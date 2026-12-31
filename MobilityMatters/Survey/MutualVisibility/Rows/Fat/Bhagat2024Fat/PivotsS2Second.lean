module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertUseS2
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS2Select

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): pivots ready, case S2, second pivot's horizontal move, both pivots ready

Piece of hub task #3404 (`ready_s2`, S2 of #3395, plan of #924).
[Bhagat2024Fat] §3.3, Lemmas 3.2-3.4 (pp. 88-89).  **Statement** of `second_pivot`: if at time `t3` robot
`j ≠ i` shows `cVmove`, is idle on the line of `i`, `i` shows `pivot`, and every other robot is `off`
at its start point more than 8 below that line, then within any 2 epochs from any `s ≥ t3` there is a
time `t ∈ [t3, T]` at which two robots both show `pivot` on one horizontal line and every other robot
shows `off` or `mid` more than 8 below it.  (Route: `cVmove → (cHmove, hDest)` along the line away
from `i` (`hSide`, a pivot is seen); `hmoveRule` sees no `moverS1` robot strictly above and gives
`pivot`; `i` stays `pivot` until it sees two pivots; the others keep waiting.)

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2-3.3, case S2 | `second_pivot` | PROVED (hub task #3434; from the phase certificate, #6200, #6239) |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS2Second

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-! Status (hub task #3434): `second_pivot` PROVED here, from `PivotsS2Select` and, by the phase
certificate, `PhaseCertUseS2.off_sees_above_cert` and `PhaseCertUseS2.branch4_once_cert` (#6200).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2-3.3, case S2, second pivot's horizontal move | `second_pivot` | PROVED |

Route: (A)-(C) as in `PivotsS2Select.second_select`: from time `0` the invariant `BI` (with the
unique robot `b` of `branch4_once_cert`, `i` `pivot` at `Q`) holds from the time `u ≤ t3` at which `i`
turns `pivot`; it holds until `b` arrives on the line `Q 1` (`BAr`), and from then on the invariant
`JI` holds: `i` `pivot` at `Q` (`se_stepI`, no other pivot colour), every other robot `l ≠ i, b`
waiting `off` at its start (`sx_stepL`, branch 4 only for `b`), and `b` in one of the stages
`BAr → K2` (looked, `vertical move`) `→ K3` (`horizontal move`, moving on the line `Q 1`,
`sh_vmove_rule`) `→ K4` (arrived) `→ K5` (looked; every other robot `off` or a `pivot` on its line)
`→ DoneB` (`pivot`, `sx_hmove_rule`: no `moverS1` robot strictly above, no `cand`/`vmove`/`mid`).
So `j = b` and at `t3` the invariant `JI` holds.  The first epoch from `s` holds a completion of
`b`, which from `BAr`/`K2`/`K3` is its arrival in `K4`; the second epoch holds another completion,
impossible from `K4`/`K5`, so `DoneB` is reached before it.  At that time `i`, `b` both show `pivot`
on the line `Q 1` and every other robot is `off` at its start, more than 8 below.
Fidelity: no robot crashes and none halts (`axes_fat.terminate = false`), as in `PivotsS2Select`.
No `sorry` in the import chain.  Axioms: propext, Classical.choice, Quot.sound.
-/

/-- `b` has looked while showing `vertical move` on the line `Y`. -/
def K2 {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (b : Fin k) (Y : ℝ)
    (t : ℕ) : Prop :=
  colAt r t b = cVmove ∧ r.posAt t b 1 = Y ∧ ∃ a cf, (r.state t).phase b = .looked a cf

/-- `b` moves along the line `Y`, showing `horizontal move`. -/
def K3 {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (b : Fin k) (Y : ℝ)
    (t : ℕ) : Prop :=
  colAt r t b = cHmove ∧ r.posAt t b 1 = Y ∧ ∃ y : P, (r.state t).phase b = .moving y ∧ y 1 = Y

/-- `b` has arrived on the line `Y`, showing `horizontal move`. -/
def K4 {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (b : Fin k) (Y : ℝ)
    (t : ℕ) : Prop :=
  colAt r t b = cHmove ∧ r.posAt t b 1 = Y ∧ (r.state t).phase b = .idle

/-- The snapshot of `b` at its last *Look*: every other robot `off` or a `pivot` on the line `Y`. -/
def SnapH {k : ℕ} (b : Fin k) (Y : ℝ) (cf : Fin k → P × Col) : Prop :=
  ∀ m, m ≠ b → (cf m).2 = cOff ∨ ((cf m).2 = cPivot ∧ (cf m).1 1 = Y)

/-- `b` has looked while showing `horizontal move` on the line `Y`. -/
def K5 {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (b : Fin k) (Y : ℝ)
    (t : ℕ) : Prop :=
  colAt r t b = cHmove ∧ r.posAt t b 1 = Y ∧
    ∃ a cf, (r.state t).phase b = .looked a cf ∧ SnapH b Y cf

/-- `b` shows `pivot` on the line `Y`. -/
def DoneB {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (b : Fin k) (Y : ℝ)
    (t : ℕ) : Prop :=
  colAt r t b = cPivot ∧ r.posAt t b 1 = Y

/-- The stages of `b` before its arrival in `K4`. -/
def KLo {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (b : Fin k) (Y : ℝ)
    (t : ℕ) : Prop :=
  PivotsS2Select.BAr r b Y t ∨ K2 r b Y t ∨ K3 r b Y t

/-- The stages of `b` after its arrival in `K4`. -/
def KHi {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (b : Fin k) (Y : ℝ)
    (t : ℕ) : Prop :=
  K4 r b Y t ∨ K5 r b Y t

/-- `i` `pivot` at `Q` and every robot `l ≠ i, b` waiting `off` at its start. -/
def Rest {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (i b : Fin k) (Q : P)
    (t : ℕ) : Prop :=
  PivotsS2Select.IOk r i Q t ∧ ∀ l, l ≠ i → l ≠ b → PivotsS2Select.LOk inst r i l t

theorem sx_b_hmove (p : P) (O : Finset (P × Col))
    (h : ∀ x ∈ O, x.1 ≠ p → x.2 = cOff ∨ (x.2 = cPivot ∧ x.1 1 = p 1)) :
    bRule p cHmove O = (cPivot, p) := by
  rw [PivotsS2Select.sh_b_hmove]
  unfold hmoveRule
  have h1 : ¬ ((oth p O).filter (fun x => x.2 ∈ moverS1 ∧ p 1 < x.1 1)).Nonempty := by
    rintro ⟨x, hx⟩
    simp only [Finset.mem_filter, PivotsS2Vert.sv_mem_oth] at hx
    rcases h x hx.1.1 hx.1.2 with hc | ⟨-, hy⟩
    · have h2 := hx.2.1
      rw [hc] at h2
      exact absurd h2 (by decide)
    · have h2 := hx.2.2
      rw [hy] at h2
      exact lt_irrefl _ h2
  have h2 : ¬ ∃ x ∈ oth p O, x.2 = cCand ∨ x.2 = cVmove := by
    rintro ⟨x, hx, hc⟩
    rw [PivotsS2Vert.sv_mem_oth] at hx
    rcases h x hx.1 hx.2 with h' | ⟨h', -⟩ <;> rw [h'] at hc <;> exact absurd hc (by decide)
  have h3 : ¬ ((∃ x ∈ oth p O, x.2 = cMid) ∧ ∃ x ∈ hl2S p O, x.2 = cOff) := by
    rintro ⟨⟨x, hx, hc⟩, -⟩
    rw [PivotsS2Vert.sv_mem_oth] at hx
    rcases h x hx.1 hx.2 with h' | ⟨h', -⟩ <;> rw [h'] at hc <;> exact absurd hc (by decide)
  rw [dite_eq_right_of_eq_false (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
    ite_eq_right_of_eq_false _ _ (eq_false h3)]

/-- A `horizontal move` robot that sees only `off` robots and `pivot` robots on its own line turns
`pivot` where it is. -/
theorem sx_hmove_rule {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (h : ∀ x ∈ O, x.1 ≠ p → x.2 = cOff ∨ (x.2 = cPivot ∧ x.1 1 = p 1)) :
    gRule σ p cHmove O = (cPivot, p) := by
  have h' : ∀ x ∈ O.image (fun x => (flipX σ x.1, x.2)), x.1 ≠ flipX σ p →
      x.2 = cOff ∨ (x.2 = cPivot ∧ x.1 1 = flipX σ p 1) := by
    intro x hx hne
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rcases h y hy (fun he => hne (by rw [he])) with hc | ⟨hc, hy1⟩
    · exact Or.inl hc
    · refine Or.inr ⟨hc, ?_⟩
      show flipX σ y.1 1 = flipX σ p 1
      rw [PivotsS2Select.sh_flip1, PivotsS2Select.sh_flip1]
      exact hy1
  simp only [gRule, sx_b_hmove _ _ h', Bridge.fb_flip_flip hσ]

open PivotsS2Select in
/-- `b` arrived (`vertical move`, idle): it waits or looks. -/
theorem sx_K1 (k : ℕ) (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (b : Fin k)
    (Y : ℝ) (t : ℕ) (h : BAr r b Y t) : BAr r b Y (t + 1) ∨ K2 r b Y (t + 1) := by
  obtain ⟨hcol, hidle0, hy⟩ := h
  have hc := PivotsS2Vert.sv_cases
    (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) b
  rw [← PivotsS2Vert.sv_step_state] at hc
  rcases hc with ⟨hc, hp⟩ | ⟨-, hc, hp⟩ | ⟨-, a, cf, hph, -⟩ | ⟨y, q, hy', -, -, -⟩ |
      ⟨-, y, hy', -, -⟩
  · left
    refine ⟨?_, ?_, ?_⟩
    · show ((r.state (t + 1)).conf b).1.2 = _
      rw [hc]; exact hcol
    · rw [hp]; exact hidle0
    · rw [show r.posAt (t + 1) b = r.posAt t b from congrArg Prod.fst hc]; exact hy
  · right
    refine ⟨?_, ?_, r.adv t, (r.state t).seen, hp⟩
    · show ((r.state (t + 1)).conf b).1.2 = _
      rw [hc]; exact hcol
    · rw [show r.posAt (t + 1) b = r.posAt t b from congrArg Prod.fst hc]; exact hy
  · rw [hidle0] at hph; cases hph
  · rw [hidle0] at hy'; cases hy'
  · rw [hidle0] at hy'; cases hy'

open PivotsS2Select in
/-- `b` holding a `vertical move` snapshot: its *Compute* starts the horizontal move. -/
theorem sx_K2 (k : ℕ) (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (b : Fin k) (Y : ℝ)
    (t : ℕ) (h : K2 r b Y t) : K2 r b Y (t + 1) ∨ K3 r b Y (t + 1) := by
  obtain ⟨hcol, hy, a0, cf0, hph0⟩ := h
  have hc := PivotsS2Vert.sv_cases
    (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) b
  rw [← PivotsS2Vert.sv_step_state] at hc
  rcases hc with ⟨hc, hp⟩ | ⟨hidle, -, -⟩ | ⟨hev, a, cf, hph, hc⟩ | ⟨y, q, hy', -, -, -⟩ |
      ⟨-, y, hy', -, -⟩
  · left
    refine ⟨?_, ?_, a0, cf0, by rw [hp]; exact hph0⟩
    · show ((r.state (t + 1)).conf b).1.2 = _
      rw [hc]; exact hcol
    · rw [show r.posAt (t + 1) b = r.posAt t b from congrArg Prod.fst hc]; exact hy
  · rw [hph0] at hidle; cases hidle
  · right
    obtain ⟨hposcf, σ, -, hcol', hph'⟩ := Bridge.compute_gRule inst r d hadm t b a cf hev hph
    have hsc : (cf b).2 = cVmove := (sh_snapcol r b t a cf hph).trans hcol
    rw [hsc] at hcol' hph'
    obtain ⟨hv1, hv2⟩ := sh_vmove_rule σ (cf b).1 (gviewF cf b)
    have hpos1 : r.posAt (t + 1) b = r.posAt t b := hc
    refine ⟨hcol'.trans hv1, ?_, _, hph', ?_⟩
    · rw [hpos1]; exact hy
    · rw [hv2, hposcf]; exact hy
  · rw [hph0] at hy'; cases hy'
  · rw [hph0] at hy'; cases hy'

open PivotsS2Select in
/-- `b` moving along the line `Y`: it arrives (a completion) or keeps moving on the line. -/
theorem sx_K3 (k : ℕ) (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (b : Fin k)
    (Y : ℝ) (t : ℕ) (h : K3 r b Y t) :
    (r.Completes t b → K4 r b Y (t + 1)) ∧ (¬ r.Completes t b → K3 r b Y (t + 1)) := by
  obtain ⟨hcol, hpy, y, hy, hy1⟩ := h
  have hc := PivotsS2Vert.sv_cases
    (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) b
  rw [← PivotsS2Vert.sv_step_state] at hc
  constructor
  · intro hC
    obtain ⟨hev, -⟩ := hC
    have hcol1 : colAt r (t + 1) b = colAt r t b := by
      rcases hc with ⟨hc, -⟩ | ⟨-, hc, -⟩ | ⟨hev', -⟩ | ⟨_, _, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩
      · show ((r.state (t + 1)).conf b).1.2 = _
        rw [hc]; rfl
      · show ((r.state (t + 1)).conf b).1.2 = _
        rw [hc]; rfl
      · rw [hev] at hev'; cases hev'
      · show ((r.state (t + 1)).conf b).1.2 = _
        rw [hc]; rfl
      · show ((r.state (t + 1)).conf b).1.2 = _
        rw [hc]; rfl
    have hpos : r.posAt (t + 1) b = y := by
      show ((r.state (t + 1)).conf b).1.1 = y
      rw [PivotsS2Vert.sv_step_state, hev]
      exact Assemble.PlaneEvents.EState.pos_arrive _ _ _ hy
    refine ⟨hcol1.trans hcol, ?_, Stmts.ep_idle_of_completes r ⟨hev, y, hy⟩⟩
    rw [hpos]; exact hy1
  · intro hnC
    rcases hc with ⟨hc, hp⟩ | ⟨hidle, -, -⟩ | ⟨-, a, cf, hph, -⟩ | ⟨y', q, hy', hq, hc, hp⟩ |
        ⟨hev, y', hy', -, -⟩
    · refine ⟨?_, ?_, y, ?_, hy1⟩
      · show ((r.state (t + 1)).conf b).1.2 = _
        rw [hc]; exact hcol
      · rw [show r.posAt (t + 1) b = r.posAt t b from congrArg Prod.fst hc]; exact hpy
      · rw [hp]; exact hy
    · rw [hy] at hidle; cases hidle
    · rw [hy] at hph; cases hph
    · have hyy : y' = y := by
        rw [hy] at hy'
        cases hy'
        rfl
      rw [hyy] at hq
      have hq' : q ∈ segment ℝ (r.posAt t b) y := hq
      refine ⟨?_, ?_, y, ?_, hy1⟩
      · show ((r.state (t + 1)).conf b).1.2 = _
        rw [hc]; exact hcol
      · have hp' : r.posAt (t + 1) b = q := by
          show ((r.state (t + 1)).conf b).1.1 = q
          rw [hc]
        rw [hp', sh_seg1 hq' (hy1.trans hpy.symm)]
        exact hpy
      · rw [hp]; exact hy
    · exact absurd ⟨hev, y', hy'⟩ hnC

open PivotsS2Select in
/-- `b` arrived (`horizontal move`, idle): it waits or looks, seeing only `off` robots and the
`pivot` `i` on its line. -/
theorem sx_K4 (k : ℕ) (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (i b : Fin k)
    (Q : P) (t : ℕ) (hR : Rest inst r i b Q t) (h : K4 r b (Q 1) t) :
    K4 r b (Q 1) (t + 1) ∨ K5 r b (Q 1) (t + 1) := by
  obtain ⟨hI, hL⟩ := hR
  obtain ⟨hcol, hpy, hidle0⟩ := h
  have hc := PivotsS2Vert.sv_cases
    (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) b
  rw [← PivotsS2Vert.sv_step_state] at hc
  rcases hc with ⟨hc, hp⟩ | ⟨-, hc, hp⟩ | ⟨-, a, cf, hph, -⟩ | ⟨y, q, hy', -, -, -⟩ |
      ⟨-, y, hy', -, -⟩
  · left
    refine ⟨?_, ?_, by rw [hp]; exact hidle0⟩
    · show ((r.state (t + 1)).conf b).1.2 = _
      rw [hc]; exact hcol
    · rw [show r.posAt (t + 1) b = r.posAt t b from congrArg Prod.fst hc]; exact hpy
  · right
    refine ⟨?_, ?_, r.adv t, (r.state t).seen, hp, ?_⟩
    · show ((r.state (t + 1)).conf b).1.2 = _
      rw [hc]; exact hcol
    · rw [show r.posAt (t + 1) b = r.posAt t b from congrArg Prod.fst hc]; exact hpy
    · intro m hmb
      by_cases hmi : m = i
      · rw [hmi]
        right
        exact ⟨hI.1, by show r.posAt t i 1 = Q 1; rw [hI.2.1]⟩
      · left
        exact (hL m hmi hmb).1
  · rw [hidle0] at hph; cases hph
  · rw [hidle0] at hy'; cases hy'
  · rw [hidle0] at hy'; cases hy'

open PivotsS2Select in
/-- `b` holding its `horizontal move` snapshot: its *Compute* turns it `pivot` where it is. -/
theorem sx_K5 (k : ℕ) (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (b : Fin k) (Y : ℝ)
    (t : ℕ) (h : K5 r b Y t) : K5 r b Y (t + 1) ∨ DoneB r b Y (t + 1) := by
  obtain ⟨hcol, hpy, a0, cf0, hph0, hsn⟩ := h
  have hc := PivotsS2Vert.sv_cases
    (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) b
  rw [← PivotsS2Vert.sv_step_state] at hc
  rcases hc with ⟨hc, hp⟩ | ⟨hidle, -, -⟩ | ⟨hev, a, cf, hph, hc⟩ | ⟨y, q, hy', -, -, -⟩ |
      ⟨-, y, hy', -, -⟩
  · left
    refine ⟨?_, ?_, a0, cf0, by rw [hp]; exact hph0, hsn⟩
    · show ((r.state (t + 1)).conf b).1.2 = _
      rw [hc]; exact hcol
    · rw [show r.posAt (t + 1) b = r.posAt t b from congrArg Prod.fst hc]; exact hpy
  · rw [hph0] at hidle; cases hidle
  · right
    rw [hph0] at hph
    cases hph
    obtain ⟨hposcf, σ, hσ, hcol', -⟩ := Bridge.compute_gRule inst r d hadm t b a0 cf0 hev hph0
    have hsc : (cf0 b).2 = cHmove := (sh_snapcol r b t a0 cf0 hph0).trans hcol
    have hO : ∀ x ∈ gviewF cf0 b, x.1 ≠ r.posAt t b →
        x.2 = cOff ∨ (x.2 = cPivot ∧ x.1 1 = r.posAt t b 1) := by
      intro x hx hne
      obtain ⟨m, -, rfl⟩ := (Bridge.fb_mem_gviewF cf0 b x).1 hx
      have hmb : m ≠ b := fun h => hne (by rw [h, hposcf])
      rw [hpy]
      exact hsn m hmb
    rw [hsc, hposcf, sx_hmove_rule hσ (r.posAt t b) (gviewF cf0 b) hO] at hcol'
    have hpos1 : r.posAt (t + 1) b = r.posAt t b := hc
    exact ⟨hcol', by rw [hpos1]; exact hpy⟩
  · rw [hph0] at hy'; cases hy'
  · rw [hph0] at hy'; cases hy'

theorem sx_col {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {b : Fin k}
    {Y : ℝ} {t : ℕ} (h : KLo r b Y t ∨ KHi r b Y t) :
    colAt r t b = cVmove ∨ colAt r t b = cHmove := by
  rcases h with (h | h | h) | (h | h)
  · exact Or.inl h.1
  · exact Or.inl h.1
  · exact Or.inr h.1
  · exact Or.inr h.1
  · exact Or.inr h.1

theorem sx_hi_nc {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {b : Fin k}
    {Y : ℝ} {t : ℕ} (h : KHi r b Y t) : ¬ r.Completes t b := by
  rintro ⟨-, y, hy⟩
  rcases h with h | h
  · rw [h.2.2] at hy; cases hy
  · obtain ⟨-, -, a, cf, hph, -⟩ := h
    rw [hph] at hy; cases hy

/-- The stages before the arrival in `K4`: a completion of `b` is that arrival. -/
theorem sx_lo (k : ℕ) (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (b : Fin k) (Y : ℝ)
    (t : ℕ) (h : KLo r b Y t) :
    (¬ r.Completes t b → KLo r b Y (t + 1)) ∧ (r.Completes t b → KHi r b Y (t + 1)) := by
  rcases h with h | h | h
  · refine ⟨fun _ => ?_, fun hC => absurd hC ?_⟩
    · rcases sx_K1 k inst r b Y t h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · rintro ⟨-, y, hy⟩
      rw [h.2.1] at hy; cases hy
  · refine ⟨fun _ => ?_, fun hC => absurd hC ?_⟩
    · rcases sx_K2 k inst r d hadm b Y t h with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
    · rintro ⟨-, y, hy⟩
      obtain ⟨-, -, a, cf, hph⟩ := h
      rw [hph] at hy; cases hy
  · exact ⟨fun hn => Or.inr (Or.inr ((sx_K3 k inst r b Y t h).2 hn)),
      fun hC => Or.inl ((sx_K3 k inst r b Y t h).1 hC)⟩

/-- The stages after the arrival in `K4`: `b` stays in them or turns `pivot`. -/
theorem sx_hi (k : ℕ) (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (i b : Fin k) (Q : P)
    (t : ℕ) (hR : Rest inst r i b Q t) (h : KHi r b (Q 1) t) :
    KHi r b (Q 1) (t + 1) ∨ DoneB r b (Q 1) (t + 1) := by
  rcases h with h | h
  · rcases sx_K4 k inst r i b Q t hR h with h' | h'
    · exact Or.inl (Or.inl h')
    · exact Or.inl (Or.inr h')
  · rcases sx_K5 k inst r d hadm b (Q 1) t h with h' | h'
    · exact Or.inl (Or.inr h')
    · exact Or.inr h'

open PivotsS2Select in
/-- Step of a waiting robot `l ≠ i, b` while no robot shows `cand`/`mid` and `i` is the only pivot
colour: it keeps waiting (branch 4 is taken by `b` only). -/
theorem sx_stepL (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (hi : ∀ j, j ≠ i → inst.start j 1 < inst.start i 1) (b : Fin k)
    (hb4 : ∀ s l, l ≠ i → r.ev s = .look l → (r.state s).phase l = .idle →
      colAt r s l = cOff →
      EntryRule.Branch4 (r.posAt s l) (gviewF (fun j => (r.posAt s j, colAt r s j)) l) → l = b)
    (t : ℕ) (hcm : ∀ m, colAt r t m ≠ cCand ∧ colAt r t m ≠ cMid)
    (hpf : ∀ m, colAt r t m ∈ pivFam → m = i)
    (l : Fin k) (hl : l ≠ i) (hlb : l ≠ b) (hL : LOk inst r i l t) :
    LOk inst r i l (t + 1) := by
  obtain ⟨hcol, hpos, hph⟩ := hL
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
  · have hev : r.ev t = .look l := by
      obtain ⟨a, h1, h2, h3⟩ := Stmts.ep_looks_of_idle r hidle (t + 1) (by omega)
        (by rw [hp]; exact fun h => by cases h)
      have ha : a = t := by omega
      subst ha
      exact h3.1
    have hcol1 : colAt r (t + 1) l = cOff := by
      show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; exact hcol
    have hpos1 : r.posAt (t + 1) l = inst.start l := by
      show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; exact hpos
    have h4 : ¬ EntryRule.Branch4 (r.posAt t l)
        (gviewF (fun j => (r.posAt t j, colAt r t j)) l) :=
      fun h4 => hlb (hb4 t l hl hev hidle hcol h4)
    exact ⟨hcol1, hpos1, Or.inr (Or.inl ⟨r.adv t, (r.state t).seen, hp, hcol,
      PhaseCertUseS2.off_sees_above_cert k inst hk hinj hfat r d hadm i hi t l hl hcol, hcm, hpf, h4⟩)⟩
  · obtain ⟨hposcf, σ, hσ, hcol', hph''⟩ := Bridge.compute_gRule inst r d hadm t l a cf hev hph'
    have hsnap : SnapS i l cf := by
      rcases hph with h | ⟨a0, cf0, h, hs⟩ | h <;> rw [h] at hph'
      · cases hph'
      · cases hph'; exact hs
      · cases hph'
    obtain ⟨hsl, hab, hcm', hpf', hn⟩ := hsnap
    rw [hsl, se_stay hσ _ _ hab (se_view_cm hcm') (se_view_pv hpf') hn] at hcol' hph''
    refine ⟨hcol', ?_, Or.inr (Or.inr ?_)⟩
    · show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; exact hpos
    · rw [hph'', hposcf, hpos]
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
    refine ⟨?_, ?_, Or.inl hp⟩
    · show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; exact hcol
    · show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; exact hy'

open PivotsS2Select in
/-- Step of `i` and of the waiting robots while `b` shows `vertical move` or `horizontal move`. -/
theorem sx_stepO (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (hi : ∀ j, j ≠ i → inst.start j 1 < inst.start i 1) (b : Fin k)
    (hb4 : ∀ s l, l ≠ i → r.ev s = .look l → (r.state s).phase l = .idle →
      colAt r s l = cOff →
      EntryRule.Branch4 (r.posAt s l) (gviewF (fun j => (r.posAt s j, colAt r s j)) l) → l = b)
    (Q : P) (t : ℕ) (hR : Rest inst r i b Q t)
    (hbc : colAt r t b = cVmove ∨ colAt r t b = cHmove) : Rest inst r i b Q (t + 1) := by
  obtain ⟨hI, hL⟩ := hR
  have hcm : ∀ m, colAt r t m ≠ cCand ∧ colAt r t m ≠ cMid := by
    intro m
    by_cases hmi : m = i
    · rw [hmi, hI.1]; decide
    · by_cases hmb : m = b
      · rw [hmb]; rcases hbc with h | h <;> rw [h] <;> decide
      · rw [(hL m hmi hmb).1]; decide
  have hpf : ∀ m, colAt r t m ∈ pivFam → m = i := by
    intro m hm
    by_contra hmi
    by_cases hmb : m = b
    · rw [hmb] at hm
      rcases hbc with h | h <;> rw [h] at hm <;> exact absurd hm (by decide)
    · rw [(hL m hmi hmb).1] at hm; exact absurd hm (by decide)
  exact ⟨se_stepI k inst r d hadm i Q t hI hpf, fun l hl hlb =>
    sx_stepL k inst hk hinj hfat r d hadm i hi b hb4 t hcm hpf l hl hlb (hL l hl hlb)⟩

open PivotsS2Select in
/-- **The proof of `second_pivot`** (hub task #3434). -/
theorem sx_main (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (hi : ∀ j, j ≠ i → inst.start j 1 < inst.start i 1)
    (t3 : ℕ) (j : Fin k) (hji : j ≠ i)
    (h3 : colAt r t3 j = cVmove ∧ (r.state t3).phase j = .idle ∧
      r.posAt t3 j 1 = r.posAt t3 i 1 ∧ colAt r t3 i = cPivot ∧
      (∀ l, l ≠ i → l ≠ j → colAt r t3 l = cOff ∧ r.posAt t3 l = inst.start l) ∧
      ∀ l, l ≠ i → l ≠ j → inst.start l 1 + 8 < r.posAt t3 i 1) :
    ∀ s T, t3 ≤ s → r.EpochsOn d.crashedᶜ 2 s T →
      ∃ t, t3 ≤ t ∧ t ≤ T ∧ ∃ a b : Fin k, a ≠ b ∧ colAt r t a = cPivot ∧ colAt r t b = cPivot ∧
        r.posAt t a 1 = r.posAt t b 1 ∧
        ∀ l, l ≠ a → l ≠ b → (colAt r t l = cOff ∨ colAt r t l = cMid) ∧
          r.posAt t l 1 + 8 < r.posAt t a 1 := by
  intro s T hs hT
  obtain ⟨hj1, hj2, -, hpiv3, hoff3, hhigh3⟩ := h3
  have hcr : d.crashed = ∅ := by
    obtain ⟨-, -, ⟨hfin, hcard⟩, -, -⟩ := hadm
    have hc : d.crashed.ncard ≤ 0 := hcard
    exact (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hc)
  have key := PivotsS2Vert.sv_history k inst hk hinj hfat r d hadm i hi
  -- (A) the first arrival of `i` happened at some `t' ≤ t3`
  obtain ⟨t', ht', hG, hLv⟩ : ∃ t' ≤ t3, PivotsS2Vert.GoalI inst r i t' ∧
      PivotsS2Vert.GoodL inst r i t' := by
    rcases key t3 with ⟨-, hI⟩ | h
    · exfalso
      rcases hI with ⟨h, -⟩ | ⟨h, -⟩
      · rw [hpiv3] at h; exact absurd h (by decide)
      · rw [hpiv3] at h; exact absurd h (by decide)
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
  have hH1' : H1 inst r i t' :=
    ⟨hG.1, hG.2.2, fun y h => by rw [hG.2.1] at h; cases h⟩
  -- (B) the stages of `PivotsS2Horiz` up to the first time `u` at which `i` shows `pivot`
  have hmon : ∀ t, t' ≤ t → (GoodL3 inst r i t ∧
      (H1 inst r i t ∨ H2 inst r i t ∨ H3 inst r i t)) ∨
      ∃ u, t' ≤ u ∧ u ≤ t ∧ GoodL3 inst r i u ∧ IFirst inst r i u := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact Or.inl ⟨hL3', Or.inl hH1'⟩
    | succ t _ ih =>
      rcases ih with ⟨hL, hH⟩ | ⟨u, hu1, hu2, hu⟩
      · rcases se_stepInv k inst hk hinj hfat r d hadm i hi t hL hH with h | h
        · exact Or.inl h
        · exact Or.inr ⟨t + 1, by omega, le_rfl, h⟩
      · exact Or.inr ⟨u, hu1, by omega, hu⟩
  obtain ⟨u, -, hut3, hLu, hFu⟩ : ∃ u, t' ≤ u ∧ u ≤ t3 ∧ GoodL3 inst r i u ∧
      IFirst inst r i u := by
    rcases hmon t3 ht' with ⟨-, hH⟩ | h
    · exfalso
      rcases hH with h | h | h <;> rw [h.1] at hpiv3 <;> exact absurd hpiv3 (by decide)
    · exact h
  -- (C) the invariant from `u`, with the unique robot `b` of branch 4
  obtain ⟨b, hib, hb4⟩ := PhaseCertUseS2.branch4_once_cert k inst hk hinj hfat r d hadm i hi
  obtain ⟨Q, hBu, hnBu⟩ : ∃ Q, BI inst r i b Q u ∧ ¬ BAr r b (Q 1) u :=
    ⟨r.posAt u i, ⟨⟨hFu.1, rfl, Or.inr (Or.inr hFu.2.1)⟩, fun l hl _ => se_LOk_of hLu l hl,
      Or.inl (se_LOk_of hLu b hib)⟩, se_nAr_L (se_LOk_of hLu b hib)⟩
  have stepO := sx_stepO k inst hk hinj hfat r d hadm i hi b hb4 Q
  -- (D) the invariant runs on through the horizontal move of `b`
  have hfw : ∀ t, u ≤ t → (BI inst r i b Q t ∧ ¬ BAr r b (Q 1) t) ∨
      (Rest inst r i b Q t ∧ (KLo r b (Q 1) t ∨ KHi r b (Q 1) t)) ∨ colAt r t b ∈ sS := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact Or.inl ⟨hBu, hnBu⟩
    | succ t _ ih =>
      rcases ih with ⟨hB, hn⟩ | ⟨hR, hK⟩ | hS
      · have hB' := se_stepBI k inst hk hinj hfat r d hadm i hi b hib hb4 Q t hB hn
        by_cases hA : BAr r b (Q 1) (t + 1)
        · exact Or.inr (Or.inl ⟨⟨hB'.1, hB'.2.1⟩, Or.inl (Or.inl hA)⟩)
        · exact Or.inl ⟨hB', hA⟩
      · have hR' := stepO t hR (sx_col hK)
        rcases hK with hlo | hhi
        · by_cases hC : r.Completes t b
          · exact Or.inr (Or.inl ⟨hR', Or.inr ((sx_lo k inst r d hadm b (Q 1) t hlo).2 hC)⟩)
          · exact Or.inr (Or.inl ⟨hR', Or.inl ((sx_lo k inst r d hadm b (Q 1) t hlo).1 hC)⟩)
        · rcases sx_hi k inst r d hadm i b Q t hR hhi with h' | h'
          · exact Or.inr (Or.inl ⟨hR', Or.inr h'⟩)
          · right; right
            rw [h'.1]; decide
      · exact Or.inr (Or.inr (sh_S_step r d hadm b t hS))
  -- `j = b`, and at `t3` the invariant `Rest` holds with `b` in its stages
  have hjb : j = b := by
    by_contra hjb
    have hb3 := (hoff3 b hib (Ne.symm hjb)).1
    rcases hfw t3 hut3 with ⟨hB, -⟩ | ⟨hR, -⟩ | hS
    · have h' := (hB.2.1 j hji hjb).1
      rw [hj1] at h'; exact absurd h' (by decide)
    · have h' := (hR.2 j hji hjb).1
      rw [hj1] at h'; exact absurd h' (by decide)
    · rw [hb3] at hS; exact absurd hS (by decide)
  have hj1' : colAt r t3 b = cVmove := by rw [← hjb]; exact hj1
  have hj2' : (r.state t3).phase b = .idle := by rw [← hjb]; exact hj2
  have hhigh' : ∀ l, l ≠ i → l ≠ b → inst.start l 1 + 8 < r.posAt t3 i 1 :=
    fun l hl hlb => hhigh3 l hl (by rw [hjb]; exact hlb)
  have hJ3 : Rest inst r i b Q t3 ∧ (KLo r b (Q 1) t3 ∨ KHi r b (Q 1) t3) := by
    rcases hfw t3 hut3 with ⟨hB, hn⟩ | hJ | hS
    · exfalso
      rcases hB.2.2 with h | h | h | h
      · rw [h.1] at hj1'; exact absurd hj1' (by decide)
      · rw [h.1] at hj1'; exact absurd hj1' (by decide)
      · obtain ⟨-, y, hy, -⟩ := h
        rw [hj2'] at hy; cases hy
      · exact hn h
    · exact hJ
    · rw [hj1'] at hS; exact absurd hS (by decide)
  have hPQ : r.posAt t3 i = Q := hJ3.1.1.2.1
  have hgoal : ∀ v, t3 ≤ v → v ≤ T → Rest inst r i b Q v → DoneB r b (Q 1) v →
      ∃ t, t3 ≤ t ∧ t ≤ T ∧ ∃ a b : Fin k, a ≠ b ∧ colAt r t a = cPivot ∧
        colAt r t b = cPivot ∧ r.posAt t a 1 = r.posAt t b 1 ∧
        ∀ l, l ≠ a → l ≠ b → (colAt r t l = cOff ∨ colAt r t l = cMid) ∧
          r.posAt t l 1 + 8 < r.posAt t a 1 := by
    intro v hv1 hv2 hR hd
    obtain ⟨hI, hL⟩ := hR
    refine ⟨v, hv1, hv2, i, b, hib.symm, hI.1, hd.1, ?_,
      fun l hl hlb => ⟨Or.inl (hL l hl hlb).1, ?_⟩⟩
    · rw [hI.2.1, hd.2]
    · rw [(hL l hl hlb).2.1, hI.2.1, ← hPQ]
      exact hhigh' l hl hlb
  -- (E) forward from `t3`
  have F : ∀ t, t3 ≤ t → (Rest inst r i b Q t ∧ (KLo r b (Q 1) t ∨ KHi r b (Q 1) t)) ∨
      ∃ v, t3 ≤ v ∧ v ≤ t ∧ Rest inst r i b Q v ∧ DoneB r b (Q 1) v := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact Or.inl hJ3
    | succ t _ ih =>
      rcases ih with ⟨hR, hK⟩ | ⟨v, hv1, hv2, hv⟩
      · have hR' := stepO t hR (sx_col hK)
        rcases hK with hlo | hhi
        · by_cases hC : r.Completes t b
          · exact Or.inl ⟨hR', Or.inr ((sx_lo k inst r d hadm b (Q 1) t hlo).2 hC)⟩
          · exact Or.inl ⟨hR', Or.inl ((sx_lo k inst r d hadm b (Q 1) t hlo).1 hC)⟩
        · rcases sx_hi k inst r d hadm i b Q t hR hhi with h' | h'
          · exact Or.inl ⟨hR', Or.inr h'⟩
          · exact Or.inr ⟨t + 1, by omega, le_rfl, hR', h'⟩
      · exact Or.inr ⟨v, hv1, by omega, hv⟩
  have hhiF : ∀ t0, Rest inst r i b Q t0 → KHi r b (Q 1) t0 → ∀ c, t0 ≤ c →
      r.Completes c b → ∃ v, t0 ≤ v ∧ v ≤ c ∧ Rest inst r i b Q v ∧ DoneB r b (Q 1) v := by
    intro t0 hR0 hK0 c hc hC
    have F2 : ∀ t, t0 ≤ t → (Rest inst r i b Q t ∧ KHi r b (Q 1) t) ∨
        ∃ v, t0 ≤ v ∧ v ≤ t ∧ Rest inst r i b Q v ∧ DoneB r b (Q 1) v := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact Or.inl ⟨hR0, hK0⟩
      | succ t _ ih =>
        rcases ih with ⟨hR, hK⟩ | ⟨v, hv1, hv2, hv⟩
        · have hR' := stepO t hR (sx_col (Or.inr hK))
          rcases sx_hi k inst r d hadm i b Q t hR hK with h' | h'
          · exact Or.inl ⟨hR', h'⟩
          · exact Or.inr ⟨t + 1, by omega, le_rfl, hR', h'⟩
        · exact Or.inr ⟨v, hv1, by omega, hv⟩
    rcases F2 c hc with ⟨-, hK⟩ | h
    · exact absurd hC (sx_hi_nc hK)
    · exact h
  have hloF : ∀ t0, Rest inst r i b Q t0 → KLo r b (Q 1) t0 → ∀ c, t0 ≤ c →
      r.Completes c b → ∃ w, t0 ≤ w ∧ w ≤ c + 1 ∧ Rest inst r i b Q w ∧ KHi r b (Q 1) w := by
    intro t0 hR0 hK0 c hc hC
    have F3 : ∀ t, t0 ≤ t → (Rest inst r i b Q t ∧ KLo r b (Q 1) t) ∨
        ∃ w, t0 ≤ w ∧ w ≤ t ∧ Rest inst r i b Q w ∧ KHi r b (Q 1) w := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact Or.inl ⟨hR0, hK0⟩
      | succ t _ ih =>
        rcases ih with ⟨hR, hK⟩ | ⟨w, hw1, hw2, hw⟩
        · have hR' := stepO t hR (sx_col (Or.inl hK))
          by_cases hC' : r.Completes t b
          · exact Or.inr ⟨t + 1, by omega, le_rfl, hR',
              (sx_lo k inst r d hadm b (Q 1) t hK).2 hC'⟩
          · exact Or.inl ⟨hR', (sx_lo k inst r d hadm b (Q 1) t hK).1 hC'⟩
        · exact Or.inr ⟨w, hw1, by omega, hw⟩
    rcases F3 c hc with ⟨hR, hK⟩ | ⟨w, hw1, hw2, hw⟩
    · exact ⟨c + 1, by omega, le_rfl, stepO c hR (sx_col (Or.inl hK)),
        (sx_lo k inst r d hadm b (Q 1) c hK).2 hC⟩
    · exact ⟨w, hw1, by omega, hw⟩
  -- (F) the epochs
  have hall : ∀ m : Fin k, m ∈ d.crashedᶜ := by intro m; simp [hcr]
  have hcyc : ∀ x y, r.EpochOn d.crashedᶜ x y → ∀ m, ∃ a c, x ≤ a ∧ a ≤ c ∧ c < y ∧
      r.Looks a m ∧ r.Completes c m := by
    intro x y hep m
    rcases hep.2 m (hall m) with ⟨t, -, hH⟩ | ⟨a, c, hxa, hac, hcy, hLk, hC⟩
    · exact absurd hH.1 (by rw [show axes_fat.terminate = false from rfl]; decide)
    · exact ⟨a, c, hxa, hac, hcy, hLk, hC⟩
  obtain ⟨u1, hep1, u2, hep2, hu2T⟩ := hT
  have hsu1 : s ≤ u1 := hep1.1
  have hu12 : u1 ≤ u2 := hep2.1
  have hu2T' : u2 ≤ T := hu2T
  rcases F s hs with ⟨hR, hK⟩ | ⟨v, hv1, hv2, hv⟩
  swap
  · exact hgoal v hv1 (by omega) hv.1 hv.2
  obtain ⟨a1, c1, hsa, hac, hcu, -, hC1⟩ := hcyc s u1 hep1 b
  rcases hK with hlo | hhi
  · obtain ⟨w, hw1, hw2, hwR, hwK⟩ := hloF s hR hlo c1 (by omega) hC1
    obtain ⟨a2, c2, hua, hac2, hcu2, -, hC2⟩ := hcyc u1 u2 hep2 b
    obtain ⟨v, hv1, hv2, hv⟩ := hhiF w hwR hwK c2 (by omega) hC2
    exact hgoal v (by omega) (by omega) hv.1 hv.2
  · obtain ⟨v, hv1, hv2, hv⟩ := hhiF s hR hhi c1 (by omega) hC1
    exact hgoal v (by omega) (by omega) hv.1 hv.2

/-- **second pivot's horizontal move, both pivots ready** ([Bhagat2024Fat] §3.2-3.3, case S2). -/
theorem second_pivot (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (hi : ∀ j, j ≠ i → inst.start j 1 < inst.start i 1)
    (t3 : ℕ) (j : Fin k) (hji : j ≠ i)
    (h3 : colAt r t3 j = cVmove ∧ (r.state t3).phase j = .idle ∧
      r.posAt t3 j 1 = r.posAt t3 i 1 ∧ colAt r t3 i = cPivot ∧
      (∀ l, l ≠ i → l ≠ j → colAt r t3 l = cOff ∧ r.posAt t3 l = inst.start l) ∧
      ∀ l, l ≠ i → l ≠ j → inst.start l 1 + 8 < r.posAt t3 i 1) :
    ∀ s T, t3 ≤ s → r.EpochsOn d.crashedᶜ 2 s T →
      ∃ t, t3 ≤ t ∧ t ≤ T ∧ ∃ a b : Fin k, a ≠ b ∧ colAt r t a = cPivot ∧ colAt r t b = cPivot ∧
        r.posAt t a 1 = r.posAt t b 1 ∧
        ∀ l, l ≠ a → l ≠ b → (colAt r t l = cOff ∨ colAt r t l = cMid) ∧
          r.posAt t l 1 + 8 < r.posAt t a 1 := by
  exact sx_main k inst hk hinj hfat r d hadm i hi t3 j hji h3

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS2Second
