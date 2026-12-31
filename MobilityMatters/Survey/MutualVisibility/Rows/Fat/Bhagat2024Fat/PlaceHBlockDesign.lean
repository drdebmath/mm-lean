module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLiveEpoch
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertConsumers

/-!
# Placing (#924): the stages #3597-#3602 with `HBlock` on one side, and `place_step` from them (#6243)

Source: [Bhagat2024Fat] Lemmas 3.6-3.9 (§3.7, alignment process and dodging movements), program
`Program.bhagatProg` with deviations (viii)-(xiv). The present stubs carry two facts that may concern
*different* sides (free space on some side, an `off` robot on some half window);
`PhaseCertLiveEpoch.pivots_hold_fails` shows that this loses #3601. Here every stage carries
`HBlock` on one side `s = 1` or `s = -1`, at a quiet time (no colour of `movingS`, both pivots
`pivot`/`prefree`/`free`) at which no `off`/`mid` robot holds an aligning output (`NoAl`).

| stub | new form (Prop) | epochs old → new | status |
| --- | --- | --- | --- |
| #3597 `PlaceAlignSettle.settle` | `Settle` | 10 → 7 | PROVED (`settle`) |
| #3598 `PlaceAlignFree.free_step` | `FreeStep` | 3 → 3 (2 used) | PROVED (`free_step`) |
| #3599 `PlaceAlignGo.go_step` | `GoStep` | 4 → 7 | PROVED: `AlignSelDesign.goStep`; here `go_step` FROM `SelSight` |
| `PlaceAlign.align_step` | `AlignStep` | 17 → 17 | PROVED from the three (`align_step_of`) |
| #3600 `PlaceDodgeSettle.settle` | `DodgeSettle` | 8 → 8 (6 used) | PROVED (`dodge_settle`); no longer needed |
| #3601 `PlaceDodgePivots.pivots_hold` | `PhaseCertLiveEpoch.pivots_hold_hblock` | 2 → 1 | PROVED there |
| #3602 `PlaceDodgeGo.go_step` | `DodgeGo` | 4 → 4 (1 used) | PROVED (`dodge_go`) |
| `PlaceDodge.dodge_start` | `DodgeStart` | 14 → 5 | PROVED (`dodge_start`) |
| `PlaceMv.mv_finish` | `MvFinish` (unchanged) | 10 | copied as a Prop; PROVED: `PlaceMvSeesDesign.mvFinish` |
| `Place.place_step` | statement unchanged | 41 (32 used) | PROVED from the new forms (`place_step_of`), and from `SelSight` and `MvFinish` alone (`place_step`); without open premise: `AlignSelDesign.place_step` |

**Can #3597-#3599 deliver `HBlock` on a side `±1`?** Yes once a robot is on its way: `core` shows that
six epochs without a dodging robot land it, that no robot is selected after the first landing, and
that the highest waiting robot is then a landed one, in the middle of the half window of a side with
free space. What is left is that a robot gets on its way at all while a pivot is `free` (`GoStep`).

**`SelSight` is no longer needed** (#6387). Until 23 Dec 2026 `AlignSel` asked `¬ HBlock` on both sides, and the
robot to select (`Chosen`) did not align if it saw a robot on a half window and did not see that the arc
of that side is full; a run with 1029 robots stops there (numerical, #3599). `AlignSel` now reads the half
window of the target side and of the robot itself only. `sel_out_of` states what the chosen robot has to
see for this, and `go_cert_of` is the selection stage for any robot that aligns at every *Look*;
`AlignSelDesign` proves both premises. `SelSight`, `SeesFull` and the results from them (`sel_out`, `go_cert`,
`go_step`, `place_step`) keep their statements; `SelSight` itself is not proved.

Copies, not imports, because the import chain of `Arranged` contains open stubs: `FreeV`, `fullV`,
`placedN` (`PhaseCertLiveEpoch`) for `FreeAt`, `fullView`, `placed`; `PhaseCertificate.ReadyW` for
`Arranged.ArrangedReady`; `MvFinish` for `PlaceMv.mv_finish`; `ep_split`, `ep_le` for `Place.pl_ep_split`,
`pl_ep_le`; `placedN_mono` for `Arranged.placed_mono`. No stub is edited, no survey row is booked.
-/

@[expose] public section

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PlaceHBlockDesign

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrStepExpND
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeGeo
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeSel
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeStep
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeWindow
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLiveEpoch

/-! ### Definitions -/

/-- Robot `l` is on its way in the alignment process: it holds a snapshot whose rule outputs `align1`
or `align1 other`, or shows an aligning colour. -/
def Fl {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) (l : Fin k) : Prop :=
  (Om r t l ∧ ∃ c z, Held r t l c z ∧ AlC c) ∨ (AlC (colAt r t l) ∨ colAt r t l = cAlign2)

/-- Robot `l` has finished the alignment process: `off`/`mid`, after another colour since `T`. -/
def Ld {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (T t : ℕ) (l : Fin k) : Prop :=
  Om r t l ∧ ¬ Never r T t l

/-- `i` is the robot the alignment process has to select: on the highest waiting line, at `g`, or
nearest to `g` on its side with no robot at `g`, and its pivot is `free` or the other side of the line
holds no robot. -/
structure Chosen {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t : ℕ) (i : Fin k) : Prop where
  om : Om r t i
  top : ∀ w, colAt r t w ∈ waitingCol → r.posAt t w 1 ≤ r.posAt t i 1
  geo : r.posAt t i 0 = cxAt r x y t ∨
    ((∀ o, colAt r t o ∈ waitingCol → r.posAt t o 1 = r.posAt t i 1 → r.posAt t o 0 ≠ cxAt r x y t) ∧
      ∀ s : ℝ, (s = 1 ∨ s = -1) → 0 < s * (r.posAt t i 0 - cxAt r x y t) →
        (∀ o, colAt r t o ∈ waitingCol → r.posAt t o 1 = r.posAt t i 1 →
          0 < s * (r.posAt t o 0 - cxAt r x y t) →
          s * (r.posAt t i 0 - cxAt r x y t) ≤ s * (r.posAt t o 0 - cxAt r x y t)) ∧
        (FS r x y t s ∨ ∀ o, colAt r t o ∈ waitingCol → r.posAt t o 1 = r.posAt t i 1 →
          ¬ 0 < -s * (r.posAt t o 0 - cxAt r x y t)))

/-- Whenever robot `i` sees a robot `j` of its line in the half window of a side `s` (or is there
itself), it sees a `vertex` robot of side `s` less than `4` below the top of the circle. -/
def SeesFull {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t : ℕ) (i : Fin k) : Prop :=
  ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ j, (j = i ∨ SeesFatBoundary (r.posAt t) i j) →
    colAt r t j ∈ waitingCol → r.posAt t j 1 = r.posAt t i 1 →
    0 < s * (r.posAt t j 0 - cxAt r x y t) → s * (r.posAt t j 0 - cxAt r x y t) < radAt r x y t →
    ∃ v, SeesFatBoundary (r.posAt t) i v ∧ colAt r t v = cVertex ∧
      0 < s * (r.posAt t v 0 - cxAt r x y t) ∧ r.posAt t x 1 + radAt r x y t < r.posAt t v 1 + 4

section

variable {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {d : PlaneEventCrash r}
  {x y : Fin k} {T t : ℕ}

/-! ### The certificate at one step -/

/-- The four invariants that `Cert.win` supplies at a time `t` after `T`.
`h` is the certificate for pivots `x y` from time `T`, `hadm` admits the run `r` for
`bhagatProg` under crash data `d`, and `ht : T ≤ t`. The conclusion unpacks `h.win hadm ht`
into `AlInv`, `FreeInv`, `DodgeTop'` and `HeldIn` at `r x y T t`. -/
theorem win4 (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t) :
    AlInv r x y T t ∧ FreeInv r x y T t ∧ DodgeTop' r T t ∧ HeldIn r x y t :=
  have w := h.win hadm ht
  ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1⟩

/-- Repackages the certificate `h` at time `t` as the structure `Cx` for the same run `r`,
pivots `x y` and start time `T`. As in `win4`, `hadm` admits `r` for `bhagatProg` under
crash data `d` and `ht : T ≤ t`. The fields of `Cx` are filled from `h` itself (its
`A`, `W`, invariant and entry data, including the step to `t + 1`), from `hadm`, from
`ht`, from `h.free` at `t` and at `t + 1`, and from `win4 h hadm ht`. -/
theorem cxOf (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t) :
    Cx inst r d x y T t where
  ht := ht
  adm := hadm
  A := fun _ a _ => h.A a
  W := fun _ a _ => h.W a
  OS := (h.W (t := t + 1) (by omega)).2.2.2.2.2.2.2.2.1
  EE := (h.W (t := t + 1) (by omega)).1
  inv := h.1 t
  ent := h.2.1 (t + 1)
  F := h.free hadm ht
  F1 := h.free hadm (by omega)
  HI := (win4 h hadm ht).2.2.2

/-- `Act` at time `t`, relative to start time `T`, is exactly the disjunction of the two
local states: `Fl r t l` (robot `l` is on its way in the alignment process) or
`Ld r T t l` (robot `l` has finished it, i.e. shows `off`/`mid` at `t` and has not
stayed `off`/`mid` throughout `[T, t]`). This is a rearrangement of the three
disjuncts defining `Act`: the first two are `Fl`, the third is `Ld`. -/
theorem act_iff {l : Fin k} : Act r T t l ↔ Fl r t l ∨ Ld r T t l := by
  unfold Act Fl Ld; exact or_assoc.symm

/-- An acting robot excludes an expansion. -/
theorem act_pf (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t) {l : Fin k}
    (hl : Act r T t l) : PF r x y t := (win4 h hadm ht).1.2.1 ⟨l, hl⟩

/-- **A landed robot**: in the middle of the half window of a side with free space, above every robot
that never left `off`/`mid`, and not selecting itself again. -/
theorem ld_ka (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t) {l : Fin k}
    (hl : Ld r T t l) : ∃ (e : ℝ) (Q : P), (e = 1 ∨ e = -1) ∧ Low r x y T t e ∧
      Q 1 < r.posAt t l 1 ∧ 2 * (e * (r.posAt t l 0 - cxAt r x y t)) = radAt r x y t ∧
      (∀ c z, Held r t l c z → ¬ AlC c) ∧
      ∀ u, Never r T t u → r.posAt t u 1 ≤ Q 1 := by
  obtain ⟨⟨⟨q, hq, -⟩, -⟩, -⟩ := win4 h hadm ht
  obtain ⟨B, K | K⟩ := hq l (act_iff.2 (Or.inr hl))
  swap
  · exact absurd K (kb_landed hl.1 hl.2)
  rcases K.st with ⟨-, g, -⟩ | ⟨g, -⟩ | ⟨g, -⟩ | ⟨-, -, g1, g2, g3⟩
  · exact absurd g hl.2
  · exact absurd (Or.inl g) (om_not_al hl.1)
  · exact absurd (Or.inr g) (om_not_al hl.1)
  · exact ⟨_, _, K.he, K.low, g1, g2, g3, fun u hu => B.top u hu fun g => hl.2 (g ▸ hu)⟩

/-- A landed robot is not on its way: if `hl : Ld r T t l`, then `¬ Fl r t l`.
As elsewhere, `h` certifies pivots `x y` from `T`, `hadm` admits `r` for `bhagatProg`
under crash data `d`, and `ht : T ≤ t`. The landing geometry supplied by `ld_ka`
excludes every held snapshot with an aligning colour (`AlC`), and `hl.1` excludes
the displayed-colour cases of `Fl`. -/
theorem ld_not_fl (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t) {l : Fin k}
    (hl : Ld r T t l) : ¬ Fl r t l := by
  obtain ⟨-, -, -, -, -, -, g, -⟩ := ld_ka h hadm ht hl
  rintro (⟨-, c, z, h1, h2⟩ | h1)
  · exact g c z h1 h2
  · exact om_not_al hl.1 h1

/-! ### Views in run coordinates -/

/-- Free space of the view of `i`, in run coordinates (the frame does not matter). -/
theorem view_free (hA : ArrInvW r x y T t) (hW : Win r x y T t)
    (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y) (i : Fin k) {σ e : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (he : e = 1 ∨ e = -1) (hT : TwoPiv (flipO σ (viewAt r t i))) :
    FreeS (flipO σ (viewAt r t i)) (σ * e) ↔
      ∀ v, (v = i ∨ SeesFatBoundary (r.posAt t) i v) → colAt r t v = cVertex →
        0 < e * (r.posAt t v 0 - cxAt r x y t) →
        r.posAt t v 1 + 4 ≤ lpY r x T + radAt r x y t := by
  obtain ⟨hcx, hrad, hpY⟩ := vw hA hE i hσ hT
  have hR := r7 hA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hVH⟩ := hW
  constructor
  · intro hF v hsv hv hvs
    have harc : (flipX σ (r.posAt t v), colAt r t v) ∈ arcS (flipO σ (viewAt r t i)) (σ * e) := by
      refine Finset.mem_filter.2 ⟨mem_vw i v σ hsv, hv, ?_, ?_⟩
      · show 0 < σ * e * (flipX σ (r.posAt t v) 0 - _)
        rw [hcx, fl_side hσ]; exact hvs
      · show _ ≤ flipX σ (r.posAt t v) 1
        rw [flip_apply1, hpY]; linarith [(hVH.1 v (by rw [hv]; decide)).1]
    have htop : r.posAt t v 1 ≤ topY (flipO σ (viewAt r t i)) (σ * e) := by
      have hle := Finset.le_sup' (fun z : P × Col => z.1 1) harc
      dsimp only at hle
      rw [flip_apply1] at hle
      unfold topY; rw [dite_eq_left ⟨_, harc⟩]
      exact hle.trans (le_max_right _ _)
    have h4 := hF.2
    rw [hpY, hrad] at h4
    linarith
  · intro hL
    refine PhaseCertArrExp.gb_free _ (σ * e) (radAt r x y t - 4) (al_pm hσ he) (by linarith) ?_
      (by rw [hrad]; nlinarith) (by rw [hrad]; linarith)
    intro z hz
    obtain ⟨hz1, hz2, hz3, -⟩ := Finset.mem_filter.1 hz
    obtain ⟨j, hj, rfl⟩ := vw_sees i σ hz1
    rw [hcx, fl_side hσ] at hz3
    have := hL j hj hz2 hz3
    show flipX σ (r.posAt t j) 1 ≤ _
    rw [flip_apply1, hpY]; linarith

/-- A waiting robot with no robot strictly between its height and `L_p` sees both pivots. -/
theorem top_psight (h : Cert r x y T) (ht : T ≤ t) {i : Fin k} (hi : colAt r t i ∈ waitingCol)
    (hb : ∀ l, lpY r x T ≤ r.posAt t l 1 ∨ r.posAt t l 1 ≤ r.posAt t i 1) (σ : ℝ) :
    PSight r x y t σ (flipO σ (viewAt r t i)) := by
  have hA := h.A ht
  have h5 := wait5 hA hi
  obtain ⟨-, ⟨-, -, hyx, hyy, -⟩, -⟩ := hA.2
  refine vw_psight σ fun q hq => Or.inr (PhaseCertConsumers.sees_symm
    (top_sees (r.posAt t) (sep_of_inv r t (h.1 t)) q i (lpY r x T) 0 ?_ (by linarith)
      fun l _ _ => (hb l).imp id Or.inl))
  rcases hq with rfl | rfl <;> assumption

/-- A robot at the height of its secondary line that sees both pivots and is selected aligns. -/
theorem inter_al (p : P) (c : Col) (O : Finset (P × Col)) (hc : c = cOff ∨ c = cMid) (hT : TwoPiv O)
    (hl : p 1 < pY O) (hs : p 1 = secY O) (hb : ¬ BothPivot O) (hS : AlignSel p O)
    (hF : FreeS O (alignSide p O)) : AlC (bRule p c O).1 := by
  rw [al_bOff p c O hc]
  unfold offRule
  rw [ite_eq_left ⟨hT, hl⟩]
  unfold interRule
  rw [ite_eq_right (not_not.2 hs), ite_eq_right hb, ite_eq_left ⟨hS, hF⟩]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **The chosen robot is selected at its *Look***, whatever its frame, if it sees no `moving` robot, no
seen robot of its line is in the half window of a side whose pivot is `free` (`h1`), and it sees the top
of the arc of its own side if it is inside that half window (`h2`). -/
theorem sel_out_of (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t)
    {i : Fin k} (hC : Chosen r x y t i) (hnd : ∀ l, ¬ Dodger r t l) (hX : PF r x y t)
    (hnm : ∀ j, (j = i ∨ SeesFatBoundary (r.posAt t) i j) → colAt r t j ∉ movingS)
    (hfs : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ FS r x y t e)
    (h1 : ∀ s : ℝ, (s = 1 ∨ s = -1) → FS r x y t s → ∀ j, (j = i ∨ SeesFatBoundary (r.posAt t) i j) →
      colAt r t j ∈ waitingCol → r.posAt t j 1 = r.posAt t i 1 →
      ¬ (0 < s * (r.posAt t j 0 - cxAt r x y t) ∧ s * (r.posAt t j 0 - cxAt r x y t) < radAt r x y t))
    (h2 : ∀ s : ℝ, (s = 1 ∨ s = -1) → 0 < s * (r.posAt t i 0 - cxAt r x y t) →
      s * (r.posAt t i 0 - cxAt r x y t) < radAt r x y t →
      ∃ v, SeesFatBoundary (r.posAt t) i v ∧ colAt r t v = cVertex ∧
        0 < s * (r.posAt t v 0 - cxAt r x y t) ∧ r.posAt t x 1 + radAt r x y t < r.posAt t v 1 + 4)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    AlignSel (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) ∧
      FreeS (flipO σ (viewAt r t i)) (alignSide (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))) ∧
      AlC (gRule σ (r.posAt t i) (colAt r t i) (viewAt r t i)).1 := by
  have hA := h.A ht
  have hW := h.W ht
  have hE := h.only t
  have hcl := cls hA hW hX hnd
  have hiw : colAt r t i ∈ waitingCol := om_wait hC.om
  have hi5 := wait5 hA hiw
  have hS := top_psight h ht hiw (fun l => by
    rcases hcl l with ⟨-, g⟩ | ⟨-, g⟩ | g
    · exact Or.inl g.ge
    · exact Or.inl (by linarith)
    · exact Or.inr (hC.top l g)) σ
  obtain ⟨hT, hcx, hrad, hpY, hpv⟩ := ov_two hA hE hσ hS
  have hxY : r.posAt t x 1 = lpY r x T := by obtain ⟨-, ⟨-, -, hyx, -⟩, -⟩ := hA.2; exact hyx
  have hlow : flipX σ (r.posAt t i) 1 < pY (flipO σ (viewAt r t i)) := by
    rw [flip_apply1, hpY]; linarith
  have hwl : ∀ j, flipX σ (r.posAt t j) 1 < pY (flipO σ (viewAt r t i)) → colAt r t j ∈ waitingCol := by
    intro j hj
    rw [flip_apply1, hpY] at hj
    rcases hcl j with ⟨-, g⟩ | ⟨-, g⟩ | g
    · linarith
    · linarith
    · exact g
  have hmi : (flipX σ (r.posAt t i), colAt r t i) ∈ lowS (flipO σ (viewAt r t i)) :=
    Finset.mem_filter.2 ⟨mem_vw i i σ (Or.inl rfl), hlow⟩
  have hsec : flipX σ (r.posAt t i) 1 = secY (flipO σ (viewAt r t i)) := by
    unfold secY; rw [dite_eq_left ⟨_, hmi⟩]
    refine le_antisymm (Finset.le_sup' (fun z : P × Col => z.1 1) hmi) (Finset.sup'_le _ _ fun z hz => ?_)
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
    obtain ⟨j, -, rfl⟩ := vw_sees i σ hz1
    have := hC.top j (hwl j hz2)
    show flipX σ (r.posAt t j) 1 ≤ _
    rw [flip_apply1, flip_apply1]; exact this
  have hon : ∀ z ∈ onSec (flipO σ (viewAt r t i)), ∃ j, (j = i ∨ SeesFatBoundary (r.posAt t) i j) ∧
      z = (flipX σ (r.posAt t j), colAt r t j) ∧ colAt r t j ∈ waitingCol ∧
      r.posAt t j 1 = r.posAt t i 1 := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
    obtain ⟨hz3, hz4⟩ := Finset.mem_filter.1 hz1
    obtain ⟨j, hj, rfl⟩ := vw_sees i σ hz3
    refine ⟨j, hj, rfl, hwl j hz4, ?_⟩
    have : flipX σ (r.posAt t j) 1 = secY (flipO σ (viewAt r t i)) := hz2
    rw [← hsec, flip_apply1, flip_apply1] at this; exact this
  have hss := sq_sigma hσ
  have hcs : ∀ (a : ℝ) (j : Fin k), a * (flipX σ (r.posAt t j) 0 - cx (flipO σ (viewAt r t i))) =
      σ * a * (r.posAt t j 0 - cxAt r x y t) := by
    intro a j; rw [hcx, flip_apply0]; ring
  -- a `free` pivot is seen
  obtain ⟨e, he, hfe⟩ := hfs
  have hpc := pivCol_of_fs hA hE i hσ hT hfe
  have hfree : PivCol (flipO σ (viewAt r t i)) 1 cFree ∨ PivCol (flipO σ (viewAt r t i)) (-1) cFree := by
    rcases al_pm hσ he with g | g <;> rw [g] at hpc
    exacts [Or.inl hpc, Or.inr hpc]
  have hNB : ¬ BothPivot (flipO σ (viewAt r t i)) := by
    rintro ⟨b1, b2⟩
    have hb : PivCol (flipO σ (viewAt r t i)) (σ * e) cPivot := by
      rcases al_pm hσ he with g | g <;> rw [g]
      exacts [b1, b2]
    obtain ⟨z, hz, hz1, hz2⟩ := hb
    obtain ⟨w, hw, hw1, hw2⟩ := hpc
    rw [hpv] at hz hw
    have hsum : σ * e * (flipX σ (r.posAt t x) 0 - cx (flipO σ (viewAt r t i))) +
        σ * e * (flipX σ (r.posAt t y) 0 - cx (flipO σ (viewAt r t i))) = 0 := by
      rw [hcs, hcs]; unfold cxAt; ring
    have hne : cPivot ≠ cFree := by decide
    rcases Finset.mem_insert.1 hz with g | g <;> rcases Finset.mem_insert.1 hw with g' | g' <;>
      (try rw [Finset.mem_singleton] at g) <;> (try rw [Finset.mem_singleton] at g') <;>
      subst g <;> subst g' <;> dsimp only at hz1 hw1 hz2 hw2
    · exact hne (hz2.symm.trans hw2)
    · linarith
    · linarith
    · exact hne (hz2.symm.trans hw2)
  have ha1 := al_align_pm (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))
  have haF := fs_of_pivCol hA hE i hσ hT
    (als_free (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) hfree)
  have hFS : FreeS (flipO σ (viewAt r t i)) (alignSide (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))) := by
    have g := freeS_of hA hE i hσ (al_pm hσ ha1) hT
      (fs_free (h.free hadm ht) (al_pm hσ ha1) haF).2.2
    rw [← mul_assoc, hss, one_mul] at g; exact g
  suffices hsel : AlignSel (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) from
    ⟨hsel, hFS, inter_al _ _ _ hC.om hT hlow hsec hNB hsel hFS⟩
  refine ⟨fun z hz => ?_, hfree, ?_, ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := vw_sees i σ hz; exact hnm j hj
  · -- the half window of the target side
    rintro ⟨⟨z, hz⟩, -⟩
    obtain ⟨j, hj, rfl, hjw, hjy⟩ := hon z (Finset.mem_filter.1 hz).1
    rw [show alignSide (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) =
      σ * (σ * alignSide (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))) by
        rw [← mul_assoc, hss, one_mul]] at hz
    exact h1 _ (al_pm hσ ha1) haF j hj hjw hjy ((hwin_mem hA hE i hσ hT (al_pm hσ ha1) j).1 hz).2
  · -- the half window of the own side
    rintro ⟨g1, g2⟩
    by_cases h0 : r.posAt t i 0 = cxAt r x y t
    · have : flipX σ (r.posAt t i) 0 - cx (flipO σ (viewAt r t i)) = 0 := by
        rw [hcx, flip_apply0, h0, sub_self]
      rw [this] at g1
      simp [sgn] at g1
    obtain ⟨s, hs, hps⟩ := al_side h0
    have hsg : sgn (flipX σ (r.posAt t i) 0 - cx (flipO σ (viewAt r t i))) = σ * s := by
      rw [hcx, flip_apply0]; exact al_sgn hσ hs hps
    rw [hsg] at g1 g2
    have hin : s * (r.posAt t i 0 - cxAt r x y t) < radAt r x y t := by
      have e1 := al_pivX (flipO σ (viewAt r t i)) (al_pm hσ hs)
      have e2 := hcs (σ * s) i
      rw [← mul_assoc, hss, one_mul] at e2
      rw [hrad] at e1
      linarith
    obtain ⟨v, v1, v2, v3, v4⟩ := h2 s hs hps hin
    have := (view_free hA hW hE i hσ hs hT).1 g2 v (Or.inr v1) v2 v3
    rw [hxY] at v4; linarith
  by_cases h0 : r.posAt t i 0 = cxAt r x y t
  · left; rw [hcx, flip_apply0, h0]
  right
  obtain ⟨g1, g2⟩ := hC.geo.resolve_left h0
  obtain ⟨s, hs, hps⟩ := al_side h0
  obtain ⟨g3, g4⟩ := g2 s hs hps
  have hsg : sgn (flipX σ (r.posAt t i) 0 - cx (flipO σ (viewAt r t i))) = σ * s := by
    rw [hcx, flip_apply0]; exact al_sgn hσ hs hps
  have hσs : σ * (σ * s) = s := by rw [← mul_assoc, hss, one_mul]
  rw [hsg]
  refine ⟨Finset.eq_empty_iff_forall_notMem.2 fun z hz => ?_, fun z hz hzs => ?_, ?_⟩
  · obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
    obtain ⟨j, -, rfl, hjw, hjy⟩ := hon z hz1
    refine g1 j hjw hjy ?_
    have hz2 : flipX σ (r.posAt t j) 0 = cx (flipO σ (viewAt r t i)) := hz2
    rw [hcx, flip_apply0] at hz2
    exact mul_left_cancel₀ (by rcases hσ with rfl | rfl <;> norm_num) hz2
  · obtain ⟨j, -, rfl, hjw, hjy⟩ := hon z hz
    dsimp only at hzs ⊢
    rw [hcs, hσs] at hzs
    rw [hcs, hcs, hσs]; exact g3 j hjw hjy hzs
  · by_cases hfs' : FS r x y t s
    · left
      unfold alignSide
      rw [hsg, ite_eq_left ⟨by rcases al_pm hσ hs with g | g <;> rw [g] <;> norm_num,
        pivCol_of_fs hA hE i hσ hT hfs'⟩]
    · right
      intro z hz
      obtain ⟨j, -, rfl, hjw, hjy⟩ := hon z hz
      dsimp only
      rw [hcs]
      have : σ * alignSide (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) = -s := by
        rcases al_eq_or (al_pm hσ ha1) hs with g | g
        · exact absurd (g ▸ haF) hfs'
        · exact g
      rw [this]; exact g4.resolve_left hfs' j hjw hjy

/-- **The chosen robot aligns at its *Look***, whatever its frame, if it sees no `moving` robot and
`SeesFull` holds. -/
theorem sel_out (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t)
    {i : Fin k} (hC : Chosen r x y t i) (hnd : ∀ l, ¬ Dodger r t l) (hX : PF r x y t)
    (hnm : ∀ j, (j = i ∨ SeesFatBoundary (r.posAt t) i j) → colAt r t j ∉ movingS)
    (hfs : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ FS r x y t e) (hV : SeesFull r x y t i)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    AlC (gRule σ (r.posAt t i) (colAt r t i) (viewAt r t i)).1 := by
  refine (sel_out_of h hadm ht hC hnd hX hnm hfs (fun s hs hf j hj hjw hjy hg => ?_)
    (fun s hs g1 g2 => hV s hs i (Or.inl rfl) (om_wait hC.om) rfl g1 g2) hσ).2.2
  obtain ⟨v, -, v2, v3, v4⟩ := hV s hs j hj hjw hjy hg.1 hg.2
  have hxY : r.posAt t x 1 = lpY r x T := by obtain ⟨-, ⟨-, -, hyx, -⟩, -⟩ := (h.A ht).2; exact hyx
  have := (fs_free (h.free hadm ht) hs hf).2.2 v v2 v3
  linarith

/-- **Selection does not depend on the frame.** -/
theorem fresh_indep (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t)
    {i : Fin k} (hom : Om r t i) {c : Col} {z : P} (hf : Fresh r t i c z) (hal : AlC c) :
    ∀ c' z', Fresh r t i c' z' → AlC c' := by
  have hA := h.A ht
  have hW := h.W ht
  have hE := h.only t
  obtain ⟨e, S⟩ := h.selF hadm ht i hom c z hf hal
  obtain ⟨σ, hσ, hc, -⟩ := hf
  have hc' : c = (bRule (flipX σ (r.posAt t i)) (colAt r t i) (flipO σ (viewAt r t i))).1 := hc
  have hdf : (bRule (flipX σ (r.posAt t i)) (colAt r t i) (flipO σ (viewAt r t i))).1 ∈ dodgeFam := by
    rw [← hc']; rcases hal with rfl | rfl <;> decide
  obtain ⟨hT, hlow, hsec, hsel⟩ := al_off _ _ _ hom hdf
  have hAS : AlignSel (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) := by
    rcases hsel with ⟨-, g⟩ | ⟨g, -⟩
    · have hc2 : c = cMv1 := by rw [hc', g]
      rw [hc2] at hal; exact absurd hal (by unfold AlC; decide)
    · exact g
  obtain ⟨hNM, -, -, hB2, -⟩ := hAS
  have hxY : r.posAt t x 1 = lpY r x T := by obtain ⟨-, ⟨-, -, hyx, -⟩, -⟩ := hA.2; exact hyx
  have hC : Chosen r x y t i := by
    refine ⟨hom, S.top, ?_⟩
    by_cases h0 : r.posAt t i 0 = cxAt r x y t
    · exact Or.inl h0
    have h0' : r.posAt t i 0 - cxAt r x y t ≠ 0 := sub_ne_zero.2 h0
    refine Or.inr ⟨fun o _ hoy hox => ?_, fun s hs hps => ⟨fun o _ hoy hos => ?_, ?_⟩⟩
    · by_cases hoi : o = i
      · exact h0 (hoi ▸ hox)
      · exact ((S.s2 o hoi hoy).resolve_left h0').1 (sub_eq_zero.2 hox)
    · by_cases hoi : o = i
      · rw [hoi]
      · exact ((S.s2 o hoi hoy).resolve_left h0').2.1 s hs hps hos
    · rcases al_eq_or S.he hs with g | g
      · exact Or.inl (g ▸ S.fs)
      · right
        intro o _ hoy hos
        by_cases hoi : o = i
        · rw [hoi] at hos; linarith
        · rcases ((S.s2 o hoi hoy).resolve_left h0').2.2 with g' | g'
          · rw [g] at g'; linarith
          · rw [g] at g'; exact g' hos
  rintro c' z' ⟨σ', hσ', h1, -⟩
  rw [h1]
  refine (sel_out_of h hadm ht hC S.nd S.pf (fun j hj => hNM (flipX σ (r.posAt t j), colAt r t j)
    (mem_vw i j σ hj)) ⟨e, S.he, S.fs⟩ (fun s hs hf j _ _ hjy => ?_) (fun s hs g1 g2 => ?_) hσ').2.2
  · -- a side with a `free` pivot has free space, so `s0` and `s1` apply
    have hL := (fs_free (h.free hadm ht) hs hf).2.2
    by_cases hji : j = i
    · rw [hji]; exact S.s0 s hs hL
    · exact S.s1 j hji hjy s hs hL
  · -- otherwise the first view shows free space on the own side
    by_contra hno
    obtain ⟨hcx, hrad, -⟩ := vw hA hE i hσ hT
    have hsg : sgn (flipX σ (r.posAt t i) 0 - cx (flipO σ (viewAt r t i))) = σ * s := by
      rw [hcx, flip_apply0]; exact al_sgn hσ hs g1
    refine hB2 ⟨?_, ?_⟩ <;> rw [hsg]
    · have e1 := al_pivX (flipO σ (viewAt r t i)) (al_pm hσ hs)
      have e2 := fl_side hσ s (cxAt r x y t) (r.posAt t i)
      rw [← hcx] at e2
      rw [hrad] at e1
      linarith
    · refine (view_free hA hW hE i hσ hs hT).2 fun v hv hvc hvs => ?_
      by_contra hh
      rcases hv with rfl | hv
      · rcases hom with g | g <;> rw [hvc] at g <;> exact absurd g (by decide)
      · exact hno ⟨v, hv, hvc, hvs, by rw [hxY]; linarith⟩

/-- Held snapshots of an `off`/`mid` robot are of one kind: if `hom : Om r t l` and
`hh : Held r t l c z` with `hal : AlC c`, then every held snapshot `Held r t l c' z'`
of `l` at time `t` also has an aligning colour, `AlC c'`. The certificate `h` for
pivots `x y` from `T`, admission `hadm` and `ht : T ≤ t` are as in `win4`. -/
theorem held_indep (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t)
    {l : Fin k} (hom : Om r t l) {c : Col} {z : P} (hh : Held r t l c z) (hal : AlC c) :
    ∀ c' z', Held r t l c' z' → AlC c' := by
  obtain ⟨a, cf, σ, hph, hσ, h1, h2⟩ := hh
  obtain ⟨-, -, -, -, -, hAH, -⟩ := h.W ht
  obtain ⟨s, hs1, hs2, -, -, hcf, -⟩ := hAH.2 l a cf hph hom ⟨σ, hσ, by
    rw [← h1]; rcases hal with rfl | rfl <;> decide⟩
  have hcl : colAt r s l = colAt r t l := by
    have g := congrArg Prod.snd (si_looked r t l a cf hph).2
    rw [hcf] at g; exact g
  subst hcf
  have hf : Fresh r s l c z := ⟨σ, hσ, h1, h2⟩
  rintro c' z' ⟨a', cf', σ', hph', hσ', h1', h2'⟩
  rw [hph] at hph'; cases hph'
  exact fresh_indep h hadm hs1 (by unfold Om; rw [hcl]; exact hom) hf hal c' z' ⟨σ', hσ', h1', h2'⟩

/-! ### Landing: from a robot on its way to `HBlock` in six epochs -/

/-- An epoch count splits at an intermediate time: if `r.EpochsOn C (m + n) s t` holds for
the set `C` of robots, then for some time `u` the first `m` epochs run from `s` to `u`
and the remaining `n` epochs run from `u` to `t`. This is the version used here in
place of the corresponding statement in `Place`. -/
theorem ep_split (C : Set (Fin k)) : ∀ (m n s t : ℕ), r.EpochsOn C (m + n) s t →
    ∃ u, r.EpochsOn C m s u ∧ r.EpochsOn C n u t
  | 0, n, s, t, h => ⟨s, (le_refl s : s ≤ s), by simpa using h⟩
  | m + 1, n, s, t, h => by
    rw [Nat.add_right_comm] at h
    obtain ⟨u, hu, hr⟩ := h
    obtain ⟨v, h1, h2⟩ := ep_split C m n u t hr
    exact ⟨v, ⟨u, hu, h1⟩, h2⟩

/-- Epochs do not run backwards: if `r.EpochsOn C m s t` holds for the set `C` of robots,
then the start time `s` is at most the end time `t`. This is the version used here
in place of the corresponding statement in `Place`. -/
theorem ep_le (C : Set (Fin k)) : ∀ (m s t : ℕ), r.EpochsOn C m s t → s ≤ t
  | 0, _, _, h => h
  | m + 1, _, t, ⟨u, hu, hr⟩ => hu.1.trans (ep_le C m u t hr)

/-- The start of an epoch count may be moved earlier: if `hab : a ≤ b` and
`h : r.EpochsOn C m b U`, then `r.EpochsOn C m a U` for the same number `m` of epochs
on the same set `C` of robots, ending at the same time `U`. -/
theorem ep_left {C : Set (Fin k)} {m a b U : ℕ} (hab : a ≤ b) (h : r.EpochsOn C m b U) :
    r.EpochsOn C m a U := by
  cases m with
  | zero => exact hab.trans h
  | succ m => obtain ⟨u, h1, h2⟩ := h; exact ⟨u, epoch_left hab h1, h2⟩

/-- The robots without a dodging colour and without an expansion. -/
theorem clsm (h : Cert r x y T) (ht : T ≤ t) (hX : PF r x y t) (hnm : ∀ l, colAt r t l ∉ mvFam)
    (l : Fin k) : lpY r x T ≤ r.posAt t l 1 ∨ colAt r t l ∈ waitingCol := by
  obtain ⟨-, ⟨-, -, hyx, hyy, -⟩, ⟨hrf, -⟩, -⟩ := (h.A ht).2
  obtain ⟨hEE, -, -, -, -, -, -, -, -, -, -, -, -, hVH⟩ := h.W ht
  by_cases hl : l = x ∨ l = y
  · left; rcases hl with rfl | rfl
    exacts [hyx.ge, hyy.ge]
  · push Not at hl
    have hc : ∀ c : Col, c ∈ restFam → c ∉ mvFam → c ≠ cEmove → c = cVertex ∨ c ∈ waitingCol := by
      decide
    rcases hc _ (hrf l hl.1 hl.2) (hnm l) (fun g => (hEE l g).elim hX.1 hX.2) with g | g
    · left; linarith [(hVH.1 l (by rw [g]; decide)).1]
    · exact Or.inr g

/-- Landedness persists for one step, provided the next colour is not a dodging colour:
if `hl : Ld r T t l` and `hnm : colAt r (t + 1) l ∉ mvFam`, then `Ld r T (t + 1) l`.
The certificate `h` for pivots `x y` from `T`, admission `hadm` and `ht : T ≤ t`
are as in `win4`. -/
theorem ld_step (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t) {l : Fin k}
    (hnm : colAt r (t + 1) l ∉ mvFam) (hl : Ld r T t l) : Ld r T (t + 1) l := by
  have key : Om r (t + 1) l → Ld r T (t + 1) l := fun g => ⟨g, fun n => hl.2 (never_of n)⟩
  have k0 : ∀ c : Col, (c = cOff ∨ c = cMid) → c ∉ pivFam := by decide
  have hne : ¬ (l = x ∨ l = y) := fun g => k0 _ hl.1 (h.pv ht g)
  push Not at hne
  obtain ⟨-, -, ⟨hrf, -⟩, -⟩ := (h.A (t := t + 1) (by omega)).2
  have hr := hrf l hne.1 hne.2
  rcases rob_step inst r d hadm t l with ⟨-, h2, -⟩ | ⟨-, -, -, h2, -⟩ | ⟨-, c, z, hh, h2, -⟩ |
      ⟨-, _, -, -, h2, -⟩
  · exact key (by unfold Om; rw [h2]; exact hl.1)
  · exact key (by unfold Om; rw [h2]; exact hl.1)
  · obtain ⟨-, -, -, -, -, -, hna, -⟩ := ld_ka h hadm ht hl
    obtain ⟨σ, O, hc⟩ := held_src hh
    have h3 := al_off_out (flipX σ (r.posAt t l)) (colAt r t l) O hl.1
    rw [← hc] at h3
    have h4 := hna c z hh
    rw [h2] at hnm hr
    have k1 : ∀ c : Col, c ∈ ({cOff, cMid, cAlign1, cMv1, cAlign1o} : Finset Col) ∪ candFam ∪ pivFam →
        c ∈ restFam → c ∉ mvFam → ¬ AlC c → c = cOff ∨ c = cMid := by unfold AlC; decide
    exact key (by unfold Om; rw [h2]; exact k1 c h3 hr hnm h4)
  · exact key (by unfold Om; rw [h2]; exact hl.1)

/-- A robot that showed `cAlign2` at time `t` and shows `cOff` at a later time `u` has
landed by `u`: from `ht : T ≤ t`, `h2 : colAt r t l = cAlign2`, `hu : t ≤ u` and
`h1 : colAt r u l = cOff` the conclusion is `Ld r T u l`. The `cAlign2` colour at `t`
witnesses that `l` did not stay `off`/`mid` throughout `[T, u]`. -/
theorem al2_ld (ht : T ≤ t) {l : Fin k} (h2 : colAt r t l = cAlign2) {u : ℕ} (hu : t ≤ u)
    (h1 : colAt r u l = cOff) : Ld r T u l :=
  ⟨Or.inl h1, fun n => om_not_al (n t ht hu) (Or.inr h2)⟩

/-- The disjunction "showing `cAlign2` or landed" persists for one step, provided the
next colour is not a dodging colour: if `hl` is `colAt r t l = cAlign2` or
`Ld r T t l`, and `hnm : colAt r (t + 1) l ∉ mvFam`, then at time `t + 1` the colour
is `cAlign2` or `Ld r T (t + 1) l` holds. The certificate `h`, admission `hadm` and
`ht : T ≤ t` are as in `win4`. -/
theorem r3_step (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t) {l : Fin k}
    (hnm : colAt r (t + 1) l ∉ mvFam) (hl : colAt r t l = cAlign2 ∨ Ld r T t l) :
    colAt r (t + 1) l = cAlign2 ∨ Ld r T (t + 1) l := by
  rcases hl with hl | hl
  swap
  · exact Or.inr (ld_step h hadm ht hnm hl)
  rcases rob_step inst r d hadm t l with ⟨-, h2, -⟩ | ⟨-, -, -, h2, -⟩ | ⟨-, c, z, hh, h2, -⟩ |
      ⟨-, _, -, -, h2, -⟩
  · exact Or.inl (h2.trans hl)
  · exact Or.inl (h2.trans hl)
  · exact Or.inr (al2_ld ht hl (by omega) (h2.trans (held_al2 hh hl)))
  · exact Or.inl (h2.trans hl)

/-- The three-stage disjunction "aligning colour, `cAlign2`, or landed" persists for one
step, provided the next colour is not a dodging colour: if `hl` is one of
`AlC (colAt r t l)`, `colAt r t l = cAlign2` or `Ld r T t l`, and
`hnm : colAt r (t + 1) l ∉ mvFam`, then at time `t + 1` one of the corresponding
three alternatives holds. The certificate `h`, admission `hadm` and `ht : T ≤ t`
are as in `win4`. -/
theorem r2_step (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t) {l : Fin k}
    (hnm : colAt r (t + 1) l ∉ mvFam) (hl : AlC (colAt r t l) ∨ colAt r t l = cAlign2 ∨ Ld r T t l) :
    AlC (colAt r (t + 1) l) ∨ colAt r (t + 1) l = cAlign2 ∨ Ld r T (t + 1) l := by
  rcases hl with hl | hl
  swap
  · exact Or.inr (r3_step h hadm ht hnm hl)
  rcases rob_step inst r d hadm t l with ⟨-, h2, -⟩ | ⟨-, -, -, h2, -⟩ | ⟨-, c, z, hh, h2, -⟩ |
      ⟨-, _, -, -, h2, -⟩
  · exact Or.inl (by rw [h2]; exact hl)
  · exact Or.inl (by rw [h2]; exact hl)
  · rcases held_al hh hl with g | ⟨g, -⟩
    · exact Or.inr (Or.inl (h2.trans g))
    · exact Or.inl (by rw [h2, g]; exact hl)
  · exact Or.inl (by rw [h2]; exact hl)

/-- An acting robot stays acting for one step. Given the certificate `h` for pivots `x y` from time `T`, an admitted run (`hadm`, under crash data `d`), `ht : T ≤ t`, `hl : Act r T t l` for robot `l`, and `hnm : colAt r (t + 1) l ∉ mvFam` (so `l` does not take a dodging colour at `t + 1`), the conclusion is `Act r T (t + 1) l`: the held aligning snapshot, an aligning colour, or the landed `off`/`mid` state at `t` persists to `t + 1`. -/
theorem act_step (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t) {l : Fin k}
    (hnm : colAt r (t + 1) l ∉ mvFam) (hl : Act r T t l) : Act r T (t + 1) l := by
  have back : (AlC (colAt r (t + 1) l) ∨ colAt r (t + 1) l = cAlign2 ∨ Ld r T (t + 1) l) →
      Act r T (t + 1) l := by
    rintro (g | g | g)
    exacts [Or.inr (Or.inl (Or.inl g)), Or.inr (Or.inl (Or.inr g)), Or.inr (Or.inr g)]
  rcases hl with ⟨hom, c, z, hh, hal⟩ | (hl | hl) | hl
  · rcases rob_step inst r d hadm t l with ⟨-, h2, h3, -⟩ | ⟨-, -, -, -, -, -, -, h3⟩ |
      ⟨-, c', z', hh', h2, -⟩ | ⟨-, _, -, -, -, -, -, h3, -⟩
    · exact Or.inl ⟨by unfold Om; rw [h2]; exact hom, c, z, (h3 c z).2 hh, hal⟩
    · exact absurd hh (h3 c z)
    · exact back (Or.inl (by rw [h2]; exact held_indep h hadm ht hom hh hal c' z' hh'))
    · exact absurd hh (h3 c z)
  · exact back (r2_step h hadm ht hnm (Or.inl hl))
  · exact back (r2_step h hadm ht hnm (Or.inr (Or.inl hl)))
  · exact back (r2_step h hadm ht hnm (Or.inr (Or.inr hl)))

/-- An idle robot that shows `align1`/`align1 other` sees both pivots, so its *Look* outputs `align2`. -/
theorem look_al (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t) {l : Fin k}
    (hnm : ∀ j, colAt r t j ∉ mvFam) (hl : AlC (colAt r t l)) (hid : (r.state t).phase l = .idle)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 = cAlign2 := by
  have hX := act_pf h hadm ht (l := l) (Or.inr (Or.inl (Or.inl hl)))
  have hw := fun w => PhaseCertConsumers.wait_le d hadm ht h.1 (h.2.1 t) (fun _ a _ => h.W a)
    (fun _ a _ => h.A a) (l := l) (w := w) hl hid
  have hlw : colAt r t l ∈ waitingCol := by
    have k1 : ∀ c : Col, AlC c → c ∈ waitingCol := by unfold AlC; decide
    exact k1 _ hl
  obtain ⟨hT, -⟩ := ov_two (h.A ht) (h.only t) hσ (top_psight h ht hlw
    (fun j => (clsm h ht hX hnm j).imp id (hw j)) σ)
  show (bRule (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ (viewAt r t l))).1 = _
  rcases hl with g | g <;> rw [g] <;>
    simp (config := {decide := true}) only [bRule, ite_true, ite_false] <;>
    simp only [hT, ite_true]

/-- **Three epochs land every robot of the alignment process**, if no robot dodges. -/
theorem land3 (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) {a b U : ℕ} (ht : T ≤ a)
    (hep : r.EpochsOn d.crashedᶜ 3 a b) (hbU : b ≤ U)
    (hnm : ∀ v, a ≤ v → v ≤ U → ∀ l, colAt r v l ∉ mvFam) {l : Fin k} (hl : Act r T a l) :
    Ld r T b l := by
  obtain ⟨u1, e1, u2, e2, u3, e3, h3⟩ := hep
  have h3 : u3 ≤ b := h3
  have l1 := e1.1
  have l2 := e2.1
  have l3 := e3.1
  have s1 := mono_fwd (s := a) (U := U) (Q := fun v => Act r T v l)
    (fun v g1 g2 g => act_step h hadm (by omega) (hnm _ (by omega) g2 l) g)
  have s2 := mono_fwd (s := a) (U := U)
    (Q := fun v => AlC (colAt r v l) ∨ colAt r v l = cAlign2 ∨ Ld r T v l)
    (fun v g1 g2 g => r2_step h hadm (by omega) (hnm _ (by omega) g2 l) g)
  have s3 := mono_fwd (s := a) (U := U) (Q := fun v => colAt r v l = cAlign2 ∨ Ld r T v l)
    (fun v g1 g2 g => r3_step h hadm (by omega) (hnm _ (by omega) g2 l) g)
  have s4 := mono_fwd (s := a) (U := U) (Q := fun v => Ld r T v l)
    (fun v g1 g2 g => ld_step h hadm (by omega) (hnm _ (by omega) g2 l) g)
  obtain ⟨m, c, m1, m2, m3, -, m4, -, -⟩ := fresh_cycle hadm e1 l
  have g1 : AlC (colAt r m l) ∨ colAt r m l = cAlign2 ∨ Ld r T m l := by
    rcases s1 a m le_rfl m1 (by omega) hl with ⟨-, _, _, ⟨a', cf, _, hph, -⟩, -⟩ | (g | g) | g
    · rw [m4] at hph; cases hph
    · exact Or.inl g
    · exact Or.inr (Or.inl g)
    · exact Or.inr (Or.inr g)
  have g1 := s2 m u1 m1 (by omega) (by omega) g1
  obtain ⟨m, c, m1, m2, m3, -, m4, m5, m6⟩ := fresh_cycle hadm e2 l
  have g2 : colAt r u2 l = cAlign2 ∨ Ld r T u2 l := by
    rcases s2 u1 m l1 m1 (by omega) g1 with g | g
    · obtain ⟨σ, hσ, q1, -⟩ := compute_out hadm m5 m6
      rw [look_al h hadm (by omega) (hnm m (by omega) (by omega)) g m4 hσ] at q1
      exact s3 (c + 1) u2 (by omega) (by omega) (by omega) (Or.inl q1)
    · exact s3 m u2 (by omega) (by omega) (by omega) g
  obtain ⟨m, c, m1, m2, m3, -, m4, m5, m6⟩ := fresh_cycle hadm e3 l
  rcases s3 u2 m (by omega) m1 (by omega) g2 with g | g
  · obtain ⟨σ, hσ, q1, -⟩ := compute_out hadm m5 m6
    have q2 : (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 = cOff := by
      show (bRule _ (colAt r m l) _).1 = _
      rw [g, out_al2]
    exact s4 (c + 1) b (by omega) (by omega) hbU
      (al2_ld (by omega) g (by omega) (q1.trans q2))
  · exact s4 m b (by omega) (by omega) hbU g

/-- **No selection once a robot has landed.** -/
theorem no_sel (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t) {l i : Fin k}
    (hl : Ld r T t l) (hom : Om r t i) {c : Col} {z : P} (hf : Fresh r t i c z) : ¬ AlC c := by
  intro hal
  obtain ⟨e, S⟩ := h.selF hadm ht i hom c z hf hal
  by_cases hi : Never r T t i
  · obtain ⟨-, Q, -, -, g1, -, -, g2⟩ := ld_ka h hadm ht hl
    linarith [g2 i hi, S.top l (om_wait hl.1)]
  · obtain ⟨e', Q, he', g0, -, g1, -, -⟩ := ld_ka h hadm ht (l := i) ⟨hom, hi⟩
    have hR := r7 (h.A ht)
    exact S.s0 e' he' g0 ⟨by linarith, by linarith⟩

/-- **A landed robot and no robot on its way give `HBlock`**: the highest waiting robot has landed. -/
theorem landed_hb (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t)
    (hq : Quiet r x y t) {l : Fin k} (hl : Ld r T t l) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ HB r x y T t s := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun m => colAt r t m ∈ waitingCol)) (fun m => r.posAt t m 1)
    ⟨l, by simp [om_wait hl.1]⟩
  have hmw : colAt r t m ∈ waitingCol := (Finset.mem_filter.1 hm).2
  have htop : ∀ w, colAt r t w ∈ waitingCol → r.posAt t w 1 ≤ r.posAt t m 1 := fun w hw =>
    hmax w (by simp [hw])
  have hmn : ¬ Never r T t m := fun g => by
    obtain ⟨-, Q, -, -, g1, -, -, g2⟩ := ld_ka h hadm ht hl
    linarith [g2 m g, htop l (om_wait hl.1)]
  obtain ⟨e, Q, he, g0, -, g1, -, -⟩ := ld_ka h hadm ht (l := m) ⟨q_wait hq hmw, hmn⟩
  have hR := r7 (h.A ht)
  exact ⟨e, he, g0, m, hmw, htop, by linarith, by linarith⟩

/-- No robot on its way, no dodging colour, no expansion: a quiet time. -/
theorem quiet_of (h : Cert r x y T) (ht : T ≤ t) (hX : PF r x y t) (hnm : ∀ l, colAt r t l ∉ mvFam)
    (hnf : ∀ l, ¬ Fl r t l) : Quiet r x y t ∧ NoAl r t := by
  have hc : ∀ c : Col, c ∈ movingS → c ∉ mvFam → c = cEmove ∨ AlC c ∨ c = cAlign2 := by
    unfold AlC; decide
  refine ⟨⟨fun l hl => ?_, hX⟩, fun l hl c z hh hal => hnf l (Or.inl ⟨hl, c, z, hh, hal⟩)⟩
  rcases hc _ hl (hnm l) with g | g
  · exact ((h.W ht).1 l g).elim hX.1 hX.2
  · exact hnf l (Or.inr g)

/-- **The landing theorem.** From a robot on its way, six epochs without a dodging robot end quiet,
with no robot on its way and `HBlock`. -/
theorem core (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) {a U : ℕ} (ht : T ≤ a)
    (hep : r.EpochsOn d.crashedᶜ 6 a U) (hnm : ∀ v, a ≤ v → v ≤ U → ∀ l, colAt r v l ∉ mvFam)
    {l : Fin k} (hl : Fl r a l) :
    Quiet r x y U ∧ NoAl r U ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ HB r x y T U s := by
  obtain ⟨b, e1, e2⟩ := ep_split (r := r) d.crashedᶜ 3 3 a U hep
  have l1 := ep_le _ _ _ _ e1
  have l2 := ep_le _ _ _ _ e2
  have hb : Ld r T b l := land3 h hadm ht e1 l2 hnm (act_iff.2 (Or.inl hl))
  have hld : ∀ v, b ≤ v → v ≤ U → Ld r T v l := fun v g1 g2 =>
    mono_fwd (s := b) (U := U) (Q := fun v => Ld r T v l)
      (fun v g1 g2 g => ld_step h hadm (by omega) (hnm _ (by omega) g2 l) g) b v le_rfl g1 g2 hb
  have hback : ∀ i v, b ≤ v → v ≤ U → Act r T v i → Act r T b i := by
    intro i v hv
    induction v, hv using Nat.le_induction with
    | base => exact fun _ g => g
    | succ v hv ih =>
      intro hvU g
      rcases act_back (cxOf h hadm (t := v) (by omega)) g with g | ⟨-, hom, c, z, hf, hal⟩
      · exact ih (by omega) g
      · exact absurd hal (no_sel h hadm (by omega) (hld v hv (by omega)) hom hf)
  have hU := hld U l2 le_rfl
  have hnf : ∀ i, ¬ Fl r U i := fun i g => ld_not_fl h hadm (by omega)
    (land3 h hadm (by omega) e2 le_rfl (fun v g1 g2 => hnm v (by omega) g2)
      (hback i U l2 le_rfl (act_iff.2 (Or.inl g)))) g
  obtain ⟨q1, q2⟩ := quiet_of h (by omega) (act_pf h hadm (by omega) (act_iff.2 (Or.inr hU)))
    (hnm U (by omega) le_rfl) hnf
  exact ⟨q1, q2, landed_hb h hadm (by omega) q1 hU⟩

/-! ### Quiet runs before the next event -/

/-- At a quiet time no robot is on its way. `hq : Quiet r x y t` says no robot shows a colour of `movingS` and neither pivot shows an expansion colour, and `hN : NoAl r t` says no `off`/`mid` robot holds a snapshot whose rule outputs an aligning colour. Then `¬ Fl r t l` for every robot `l`: a held aligning output contradicts `hN`, and an aligning colour (`AlC`) or `cAlign2` is a colour of `movingS`, contradicting `hq`. -/
theorem not_fl_of (hq : Quiet r x y t) (hN : NoAl r t) (l : Fin k) : ¬ Fl r t l := by
  rintro (⟨h1, c, z, h2, h3⟩ | h1)
  · exact hN l h1 c z h2 h3
  · have k1 : ∀ c : Col, (AlC c ∨ c = cAlign2) → c ∈ movingS := by unfold AlC; decide
    exact hq.1 l (k1 _ h1)

/-- One quiet step while a side has free space, if no robot dodges or gets on its way. -/
theorem q_step (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t)
    (hq : Quiet r x y t) {e : ℝ} (he : e = 1 ∨ e = -1) (hL : Low r x y T t e)
    (hnm : ∀ l, colAt r (t + 1) l ∉ mvFam) (hnf : ∀ l, ¬ Fl r (t + 1) l) :
    Quiet r x y (t + 1) ∧ NoAl r (t + 1) := by
  refine quiet_of h (by omega) ?_ hnm hnf
  by_contra hn
  have hx1 : colAt r (t + 1) x ∈ expFam ∨ colAt r (t + 1) y ∈ expFam := by
    by_contra hn'; exact hn (not_or.1 hn')
  obtain ⟨-, hv⟩ := nd_entry_high inst r d hadm x y T t ht (fun _ a _ => h.A a)
    (fun _ a _ => h.W a) (fun u _ => h.only u) hx1 (fun g => g.elim hq.2.1 hq.2.2)
  obtain ⟨v, hv1, hv2, hv3⟩ := hv e he
  linarith [hL v hv1 hv2]

/-- Without `HBlock` and without a `free` pivot no robot gets on its way. -/
theorem nofl_step (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t)
    (hq : Quiet r x y t) (hN : NoAl r t) (hB : ∀ s : ℝ, (s = 1 ∨ s = -1) → ¬ HB r x y T t s)
    (hF : ∀ p, (p = x ∨ p = y) → colAt r t p ≠ cFree) (l : Fin k) : ¬ Fl r (t + 1) l := by
  intro hl
  rcases act_back (cxOf h hadm ht) (act_iff.2 (Or.inl hl)) with g | ⟨-, hom, c, z, hf, hal⟩
  · rcases act_iff.1 g with g | g
    · exact not_fl_of hq hN l g
    · obtain ⟨s, hs, g⟩ := landed_hb h hadm ht hq g; exact hB s hs g
  · obtain ⟨e, S⟩ := h.selF hadm ht l hom c z hf hal
    obtain ⟨p, hp, hc, -⟩ := S.fs
    exact hF p hp hc

/-- One pivot lies strictly on the `e` side of the centre. Given the certificate `h` for pivots `x y` from time `T`, `ht : T ≤ t`, and `he : e = 1 ∨ e = -1`, some pivot `p` with `p = x ∨ p = y` satisfies `0 < e * (r.posAt t p 0 - cxAt r x y t)`, i.e. `p` is strictly to the `e`-side of the midpoint `cxAt r x y t` of the pivots at time `t`. -/
theorem piv_side (h : Cert r x y T) (ht : T ≤ t) {e : ℝ} (he : e = 1 ∨ e = -1) :
    ∃ p, (p = x ∨ p = y) ∧ 0 < e * (r.posAt t p 0 - cxAt r x y t) := by
  by_contra! hn'
  have h1 := hn' x (Or.inl rfl)
  have h2 := hn' y (Or.inr rfl)
  apply piv_ne (h.A ht)
  unfold cxAt at h1 h2
  rcases he with rfl | rfl <;> linarith

/-- As `look_nohb`, for a pivot that shows `prefree`: its *Look* outputs `free`. -/
theorem look_pre (h : Cert r x y T) (ht : T ≤ t) (hq : Quiet r x y t)
    (hB : ∀ s : ℝ, (s = 1 ∨ s = -1) → ¬ HB r x y T t s) {p : Fin k} (hp : p = x ∨ p = y)
    (hc : colAt r t p = cPrefree) (hw : ∃ w, colAt r t w ∈ waitingCol) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hpe : 0 < e * (r.posAt t p 0 - cxAt r x y t)) (hL : Low r x y T t e) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    (gRule σ (r.posAt t p) (colAt r t p) (viewAt r t p)).1 = cFree := by
  have hA := h.A ht
  obtain ⟨hS, hTp⟩ := q_sight h ht hq p hp σ
  have hcl := q_Cls hA (h.W ht) hq
  obtain ⟨hT, hcx, -, hpY, hpv⟩ := ov_two hA (h.only t) hσ hS.toPSight
  have hsg : sgn (flipX σ (r.posAt t p) 0 - cx (flipO σ (viewAt r t p))) = σ * e := by
    rw [hcx, flip_apply0]; exact al_sgn hσ he hpe
  obtain ⟨w, hw⟩ := hw
  obtain ⟨u0, hu0, humax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun m => colAt r t m ∈ waitingCol)) (fun m => r.posAt t m 1)
    ⟨w, by simp [hw]⟩
  have hu0w : colAt r t u0 ∈ waitingCol := (Finset.mem_filter.1 hu0).2
  have hlow : (flipX σ (r.posAt t u0), colAt r t u0) ∈ lowS (flipO σ (viewAt r t p)) := by
    refine Finset.mem_filter.2 ⟨hTp u0 hu0w (fun m hm => humax m (by simp [hm])), ?_⟩
    show flipX σ (r.posAt t u0) 1 < _
    rw [flip_apply1, hpY]; linarith [wait5 hA hu0w]
  have hnb : ∀ a : ℝ, (a = 1 ∨ a = -1) → ¬ HBlock (flipO σ (viewAt r t p)) a := by
    intro a ha g
    have e1 : a = σ * (σ * a) := by rw [← mul_assoc, sq_sigma hσ, one_mul]
    rw [e1] at g
    exact hB _ (al_pm hσ ha) ((ov_hb h ht hcl hσ (al_pm hσ ha) hS hTp).1 g)
  have hOk : FreeOk (flipX σ (r.posAt t p)) (flipO σ (viewAt r t p)) := by
    refine ⟨fun z hz => ?_, ?_, hnb 1 (Or.inl rfl), hnb _ (Or.inr rfl), fun z hz => ?_⟩
    · obtain ⟨j, rfl⟩ := hS.sub z hz; exact hq.1 j
    · rw [hsg]; exact (ov_free hA (h.W ht) (h.only t) hσ he hS).2 hL
    · have key : ∀ c : Col, c ∉ expFam → c ≠ cExpansion ∧ c ≠ cPemove ∧ c ≠ cExpanded := by decide
      rw [hpv] at hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact key _ hq.2.1
      · rw [Finset.mem_singleton.1 hz]; exact key _ hq.2.2
  show (bRule (flipX σ (r.posAt t p)) (colAt r t p) (flipO σ (viewAt r t p))).1 = _
  rw [hc]
  simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  unfold prefreeRule
  rw [ite_eq_left ⟨hT, fun g => by rw [g] at hlow; exact absurd hlow (Finset.notMem_empty _), hOk⟩]

/-! ### The stages in the coordinates of the certificate -/

/-- **Free stage** (new #3598), two epochs: `HBlock` or a `free` pivot. -/
theorem free_cert (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) {a U : ℕ} (ht : T ≤ a)
    (hq : Quiet r x y a) (hN : NoAl r a) {e : ℝ} (he : e = 1 ∨ e = -1) (hL : Low r x y T a e)
    (hw : ∃ w, colAt r a w ∈ waitingCol) (hep : r.EpochsOn d.crashedᶜ 2 a U)
    (hnm : ∀ v, a ≤ v → v ≤ U → ∀ l, colAt r v l ∉ mvFam) :
    ∃ v, a ≤ v ∧ v ≤ U ∧ Quiet r x y v ∧ NoAl r v ∧ Low r x y T v e ∧
      ((∃ s : ℝ, (s = 1 ∨ s = -1) ∧ HB r x y T v s) ∨ ∃ p, (p = x ∨ p = y) ∧ colAt r v p = cFree) := by
  by_contra hcon
  have hno : ∀ v, a ≤ v → v ≤ U → Quiet r x y v → NoAl r v → Low r x y T v e →
      (∀ s : ℝ, (s = 1 ∨ s = -1) → ¬ HB r x y T v s) ∧
        ∀ p, (p = x ∨ p = y) → colAt r v p ≠ cFree := fun v g1 g2 g3 g4 g5 =>
    ⟨fun s hs g => hcon ⟨v, g1, g2, g3, g4, g5, Or.inl ⟨s, hs, g⟩⟩,
      fun p hp g => hcon ⟨v, g1, g2, g3, g4, g5, Or.inr ⟨p, hp, g⟩⟩⟩
  have hrun : ∀ u, a ≤ u → u ≤ U → (∀ v, a ≤ v → v ≤ u → Quiet r x y v) ∧ NoAl r u := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => intro _; exact ⟨fun v g1 g2 => (show v = a by omega) ▸ hq, hN⟩
    | succ u hu ih =>
      intro huU
      obtain ⟨g1, g2⟩ := ih (by omega)
      have g3 := (frz_low (frz h hadm ht u hu g1)).1.2 hL
      obtain ⟨g4, g5⟩ := hno u hu (by omega) (g1 u hu le_rfl) g2 g3
      obtain ⟨g6, g7⟩ := q_step h hadm (by omega) (g1 u hu le_rfl) he g3 (hnm _ (by omega) huU)
        (nofl_step h hadm (by omega) (g1 u hu le_rfl) g2 g4 g5)
      refine ⟨fun v c1 c2 => ?_, g7⟩
      rcases Nat.lt_or_eq_of_le c2 with c | rfl
      exacts [g1 v c1 (by omega), g6]
  obtain ⟨u1, e1, u2, e2, h2⟩ := hep
  have h2 : u2 ≤ U := h2
  have l1 := e1.1
  have l2 := e2.1
  obtain ⟨p, hp, hpe⟩ := piv_side h ht he
  obtain ⟨w, hw⟩ := hw
  have all : ∀ m, a ≤ m → m ≤ U → Quiet r x y m ∧ (∀ s : ℝ, (s = 1 ∨ s = -1) → ¬ HB r x y T m s) ∧
      colAt r m p ≠ cFree ∧ (∃ w, colAt r m w ∈ waitingCol) ∧
      0 < e * (r.posAt m p 0 - cxAt r x y m) ∧ Low r x y T m e := by
    intro m g1 g2
    obtain ⟨g3, g4⟩ := hrun m g1 g2
    have hfz := frz h hadm ht m g1 g3
    have g5 := (frz_low hfz).1.2 hL
    obtain ⟨g6, g7⟩ := hno m g1 g2 (g3 m g1 le_rfl) g4 g5
    have hcx : cxAt r x y m = cxAt r x y a := by unfold cxAt; rw [(hfz x).1, (hfz y).1]
    exact ⟨g3 m g1 le_rfl, g6, g7 p hp, ⟨w, (hfz w).2.1.2 hw⟩, by rw [(hfz p).1, hcx]; exact hpe, g5⟩
  -- a *Look* of `p` that shows `prefree` ends in `free`
  have hpre : ∀ m c, a ≤ m → m < c → c < U → r.ev c = .compute p →
      (r.state c).phase p = .looked (r.adv m) (r.state m).seen → colAt r m p = cPrefree → False := by
    intro m c g1 g2 g3 g4 g5 g6
    obtain ⟨σ, hσ, q1, -⟩ := compute_out hadm g4 g5
    obtain ⟨a1, a2, -, a4, a5, a6⟩ := all m g1 (by omega)
    rw [look_pre h (by omega) a1 a2 hp g6 a4 he a5 a6 hσ] at q1
    exact (all (c + 1) (by omega) (by omega)).2.2.1 q1
  have hcolp : ∀ m, a ≤ m → m ≤ U → colAt r m p = cPivot ∨ colAt r m p = cPrefree := by
    intro m g1 g2
    obtain ⟨a1, -, a3, -⟩ := all m g1 g2
    rcases pf_or (h.pv (show T ≤ m by omega) hp) with (g | g | g) | g
    · exact Or.inl g
    · exact Or.inr g
    · exact absurd g a3
    · rcases hp with rfl | rfl
      exacts [absurd g a1.2.1, absurd g a1.2.2]
  obtain ⟨m, c, m1, m2, m3, -, -, m5, m6⟩ := fresh_cycle hadm e1 p
  have hc1 : colAt r (c + 1) p = cPrefree := by
    rcases hcolp m m1 (by omega) with g | g
    · obtain ⟨σ, hσ, q1, -⟩ := compute_out hadm m5 m6
      obtain ⟨a1, a2, -, a4, a5, a6⟩ := all m m1 (by omega)
      rw [look_nohb h (by omega) a1 a2 hp g a4 he a5 a6 hσ] at q1; exact q1
    · exact (hpre m c m1 m2 (by omega) m5 m6 g).elim
  obtain ⟨_, -, -, hmv⟩ := compute_out hadm m5 m6
  have hstay : ∀ v, c + 1 ≤ v → v ≤ U → colAt r v p = cPrefree := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => intro _; exact hc1
    | succ v hv ih =>
      intro hvU
      by_cases hne : colAt r (v + 1) p = colAt r v p
      · rw [hne]; exact ih (by omega)
      obtain ⟨hev, a', cf, hph'⟩ := EntryLook.el_col (r.state v) (r.adv v) (r.ev v) p hne
      have hcv := congrArg Prod.snd (si_looked r v p a' cf hph').2
      obtain ⟨m', hm1, hm2, rfl⟩ := held_young (by omega) hmv hph'
      have hm' : colAt r m' p = cPrefree := (show colAt r m' p = colAt r v p from hcv).trans (ih (by omega))
      obtain ⟨σ, hσ, q1, -⟩ := compute_out (m := m') hadm hev hph'
      obtain ⟨a1, a2, -, a4, a5, a6⟩ := all m' (by omega) (by omega)
      rw [look_pre h (by omega) a1 a2 hp hm' a4 he a5 a6 hσ] at q1
      exact absurd q1 (all (v + 1) (by omega) (by omega)).2.2.1
  obtain ⟨m', c', n1, n2, n3, -, -, n5, n6⟩ := fresh_cycle hadm e2 p
  exact hpre m' c' (by omega) n2 (by omega) n5 n6 (hstay m' (by omega) (by omega))

/-- A `free` pivot stays `free` at a quiet time without `HBlock`. -/
theorem fs_keep (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t)
    (hq : Quiet r x y t) (hB : ∀ s : ℝ, (s = 1 ∨ s = -1) → ¬ HB r x y T t s)
    (hw : ∃ w, colAt r t w ∈ waitingCol) {e : ℝ} (hF : FS r x y t e) : FS r x y (t + 1) e := by
  obtain ⟨⟨-, -, hSt, -⟩, -⟩ := win4 h hadm ht
  refine fs_step (cxOf h hadm ht) hq.2 (fun p hp hc c z hh => ?_) hF
  by_contra hne
  rcases hSt p hp hc c z hh hne with g | ⟨u, e', g1, g2, g3, g4, g5, g6⟩
  · obtain ⟨w, hw⟩ := hw; exact g w hw
  by_cases hn : ∃ w, Ld r T t w
  · obtain ⟨w, hw⟩ := hn
    obtain ⟨s, hs, g⟩ := landed_hb h hadm ht hq hw; exact hB s hs g
  · refine hB e' g2 ⟨g3, u, om_wait g1, fun w hw => g6 w ?_, g4, g5⟩
    by_contra g; exact hn ⟨w, q_wait hq hw, g⟩

/-- **Selection stage**, seven epochs, from a chosen robot that aligns at every *Look* of the quiet
period (`hsel`). -/
theorem go_cert_of (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) {a U : ℕ} (ht : T ≤ a)
    (hq : Quiet r x y a) (hB : ∀ s : ℝ, (s = 1 ∨ s = -1) → ¬ HB r x y T a s)
    {e : ℝ} (he : e = 1 ∨ e = -1) (hF : FS r x y a e) {i : Fin k} (hC : Chosen r x y a i)
    (hsel : ∀ m, a ≤ m → Chosen r x y m i → (∀ l, ¬ Dodger r m l) → Quiet r x y m →
      (∃ e : ℝ, (e = 1 ∨ e = -1) ∧ FS r x y m e) → (∀ s : ℝ, (s = 1 ∨ s = -1) → ¬ HB r x y T m s) →
      r.posAt m = r.posAt a → (∀ l, colAt r m l ∈ waitingCol ↔ colAt r a l ∈ waitingCol) →
      (∀ l, colAt r a l = cVertex → colAt r m l = cVertex) → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
        AlC (gRule σ (r.posAt m i) (colAt r m i) (viewAt r m i)).1)
    (hep : r.EpochsOn d.crashedᶜ 7 a U)
    (hnm : ∀ v, a ≤ v → v ≤ U → ∀ l, colAt r v l ∉ mvFam) :
    Quiet r x y U ∧ NoAl r U ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ HB r x y T U s := by
  obtain ⟨u1, e1, e2⟩ := hep
  have l1 := e1.1
  have l2 := ep_le _ _ _ _ e2
  obtain ⟨m, c, m1, m2, m3, -, -, m5, m6⟩ := fresh_cycle hadm e1 i
  have fin : ∀ v l, a ≤ v → v ≤ u1 → Fl r v l →
      Quiet r x y U ∧ NoAl r U ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ HB r x y T U s := fun v l g1 g2 g =>
    core h hadm (by omega) (ep_left g2 e2) (fun w c1 c2 => hnm w (by omega) c2) g
  by_cases hfl : ∃ v l, a ≤ v ∧ v ≤ u1 ∧ Fl r v l
  · obtain ⟨v, l, g1, g2, g3⟩ := hfl; exact fin v l g1 g2 g3
  have hnf : ∀ v, a ≤ v → v ≤ u1 → ∀ l, ¬ Fl r v l := fun v g1 g2 l g => hfl ⟨v, l, g1, g2, g⟩
  have hrun : ∀ u, a ≤ u → u ≤ u1 → (∀ v, a ≤ v → v ≤ u → Quiet r x y v) ∧
      ∀ e', FS r x y a e' → FS r x y u e' := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => intro _; exact ⟨fun v g1 g2 => (show v = a by omega) ▸ hq, fun _ g => g⟩
    | succ u hu ih =>
      intro huU
      obtain ⟨g1, g2⟩ := ih (by omega)
      have hfz := frz h hadm ht u hu g1
      have g3 := (fs_free (h.free hadm (by omega)) he (g2 e hF)).2.2
      have g6 := (q_step h hadm (by omega) (g1 u hu le_rfl) he g3 (hnm _ (by omega) (by omega))
        (hnf _ (by omega) huU)).1
      refine ⟨fun v c1 c2 => ?_, fun e' g => fs_keep h hadm (by omega) (g1 u hu le_rfl)
        (fun s hs g => hB s hs ((frz_low hfz).2.1 g)) ⟨i, (hfz i).2.1.2 (om_wait hC.om)⟩ (g2 e' g)⟩
      rcases Nat.lt_or_eq_of_le c2 with c | rfl
      exacts [g1 v c1 (by omega), g6]
  obtain ⟨g1, g2⟩ := hrun m m1 (by omega)
  have hfz := frz h hadm ht m m1 g1
  have hqm := g1 m m1 le_rfl
  have hp : r.posAt m = r.posAt a := funext fun l => (hfz l).1
  have hcx : cxAt r x y m = cxAt r x y a := by unfold cxAt; rw [hp]
  have hwt : ∀ l, colAt r m l ∈ waitingCol ↔ colAt r a l ∈ waitingCol := fun l => (hfz l).2.1
  have hCm : Chosen r x y m i := by
    refine ⟨q_wait hqm ((hwt i).2 (om_wait hC.om)), fun w hw => ?_, ?_⟩
    · rw [hp]; exact hC.top w ((hwt w).1 hw)
    · rw [hp, hcx]
      refine hC.geo.imp id fun ⟨c1, c2⟩ => ⟨fun o ho => c1 o ((hwt o).1 ho), fun s hs hps => ?_⟩
      obtain ⟨c3, c4⟩ := c2 s hs hps
      exact ⟨fun o ho => c3 o ((hwt o).1 ho), c4.imp (g2 s) fun c5 o ho => c5 o ((hwt o).1 ho)⟩
  obtain ⟨f1, -, -⟩ := fs_free (h.free hadm (t := m) (by omega)) he (g2 e hF)
  obtain ⟨σ, hσ, q1, -⟩ := compute_out hadm m5 m6
  have q2 := hsel m m1 hCm f1 hqm ⟨e, he, g2 e hF⟩ (fun s hs g => hB s hs ((frz_low hfz).2.1 g)) hp hwt
    (fun l => (hfz l).2.2.2) σ hσ
  rw [← q1] at q2
  exact fin (c + 1) i (by omega) (by omega) (Or.inr (Or.inl q2))

/-- **Selection stage** (new #3599), seven epochs, from a chosen robot that sees the full sides. -/
theorem go_cert (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) {a U : ℕ} (ht : T ≤ a)
    (hq : Quiet r x y a) (hB : ∀ s : ℝ, (s = 1 ∨ s = -1) → ¬ HB r x y T a s)
    {e : ℝ} (he : e = 1 ∨ e = -1) (hF : FS r x y a e) {i : Fin k} (hC : Chosen r x y a i)
    (hV : SeesFull r x y a i) (hep : r.EpochsOn d.crashedᶜ 7 a U)
    (hnm : ∀ v, a ≤ v → v ≤ U → ∀ l, colAt r v l ∉ mvFam) :
    Quiet r x y U ∧ NoAl r U ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ HB r x y T U s := by
  refine go_cert_of h hadm ht hq hB he hF hC (fun m m1 hCm f1 hqm hfs _ hp hwt hvt σ hσ =>
    sel_out h hadm (by omega) hCm f1 hqm.2 (fun j _ => hqm.1 j) hfs ?_ hσ) hep hnm
  have hcx : cxAt r x y m = cxAt r x y a := by unfold cxAt; rw [hp]
  have hrd : radAt r x y m = radAt r x y a := by unfold radAt; rw [hp]
  intro s hs j hj hjw
  rw [hp, hcx, hrd]
  intro c1 c2 c3
  obtain ⟨v, v1, v2, v3⟩ := hV s hs j (by rw [← hp]; exact hj) ((hwt j).1 hjw) c1 c2 c3
  exact ⟨v, v1, hvt v v2, v3⟩

/-- **Dodging stage** (new #3602), one epoch: with both pivots `pivot` and `HBlock` on side `s`
throughout, the robot of the half window nearest to `v_s` dodges. -/
theorem dodge_cert (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) {a U : ℕ} (ht : T ≤ a)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (hep : r.EpochOn d.crashedᶜ a U)
    (hhold : ∀ v, a ≤ v → v ≤ U → Quiet r x y v ∧ (∀ p, (p = x ∨ p = y) → colAt r v p = cPivot) ∧
      HB r x y T v s) : ∃ v l, a ≤ v ∧ v ≤ U ∧ colAt r v l = cMv1 := by
  obtain ⟨-, -, -, m0, hm0, hm0t, hm1, hm2⟩ := hhold a le_rfl hep.1
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun j => colAt r a j ∈ waitingCol ∧ r.posAt a j 1 = r.posAt a m0 1 ∧
      0 < s * (r.posAt a j 0 - cxAt r x y a) ∧ s * (r.posAt a j 0 - cxAt r x y a) < radAt r x y a))
    (fun j => s * r.posAt a j 0) ⟨m0, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hm0, hm1, hm2⟩⟩
  obtain ⟨-, i1, i2, i3, i4⟩ := Finset.mem_filter.1 hi
  obtain ⟨m, c, m1, m2, m3, -, -, m5, m6⟩ := fresh_cycle hadm hep i
  have hfz := frz h hadm ht m m1 (fun v g1 g2 => (hhold v g1 (by omega)).1)
  obtain ⟨hq, hpc, hL, -⟩ := hhold m m1 (by omega)
  have hTm : T ≤ m := by omega
  have hA := h.A hTm
  have hE := h.only m
  have hp : r.posAt m = r.posAt a := funext fun l => (hfz l).1
  have hcx' : cxAt r x y m = cxAt r x y a := by unfold cxAt; rw [hp]
  have hrd' : radAt r x y m = radAt r x y a := by unfold radAt; rw [hp]
  have hwt : ∀ l, colAt r m l ∈ waitingCol ↔ colAt r a l ∈ waitingCol := fun l => (hfz l).2.1
  have hiw := (hwt i).2 i1
  have htop : ∀ w, colAt r m w ∈ waitingCol → r.posAt m w 1 ≤ r.posAt m i 1 := fun w hw => by
    rw [hp, i2]; exact hm0t w ((hwt w).1 hw)
  have hcl := q_Cls hA (h.W hTm) hq
  obtain ⟨σ, hσ, q1, -⟩ := compute_out hadm m5 m6
  refine ⟨c + 1, i, by omega, by omega, q1.trans ?_⟩
  obtain ⟨hT, hcx, hrad, hpY, hpv⟩ := ov_two hA hE hσ
    (top_psight h hTm hiw (fun l => (hcl l).imp id (htop l)) σ)
  have hlow : flipX σ (r.posAt m i) 1 < pY (flipO σ (viewAt r m i)) := by
    rw [flip_apply1, hpY]; linarith [wait5 hA hiw]
  have hmi : (flipX σ (r.posAt m i), colAt r m i) ∈ lowS (flipO σ (viewAt r m i)) :=
    Finset.mem_filter.2 ⟨mem_vw i i σ (Or.inl rfl), hlow⟩
  have hsec : flipX σ (r.posAt m i) 1 = secY (flipO σ (viewAt r m i)) := by
    unfold secY; rw [dite_eq_left ⟨_, hmi⟩]
    refine le_antisymm (Finset.le_sup' (fun z : P × Col => z.1 1) hmi) (Finset.sup'_le _ _ fun z hz => ?_)
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
    obtain ⟨j, -, rfl⟩ := vw_sees i σ hz1
    have hz2 : flipX σ (r.posAt m j) 1 < _ := hz2
    rw [flip_apply1, hpY] at hz2
    show flipX σ (r.posAt m j) 1 ≤ _
    rw [flip_apply1, flip_apply1]
    exact htop j ((hcl j).resolve_left (not_le.2 hz2))
  have hsg : sgn (flipX σ (r.posAt m i) 0 - cx (flipO σ (viewAt r m i))) = σ * s := by
    rw [hcx, flip_apply0]; exact al_sgn hσ hs (by rw [hp, hcx']; exact i3)
  have hss := sq_sigma hσ
  have hBP : ∀ e : ℝ, (e = 1 ∨ e = -1) → PivCol (flipO σ (viewAt r m i)) e cPivot := by
    intro e he
    obtain ⟨p, hp1, hp2⟩ := piv_side h hTm (al_pm hσ he)
    refine ⟨(flipX σ (r.posAt m p), colAt r m p), ?_, ?_, hpc p hp1⟩
    · rw [hpv]; rcases hp1 with rfl | rfl <;> simp
    · show 0 < e * (flipX σ (r.posAt m p) 0 - _)
      rw [hcx, flip_apply0]
      linarith [show e * (σ * r.posAt m p 0 - σ * cxAt r x y m) =
        σ * e * (r.posAt m p 0 - cxAt r x y m) by ring]
  have hih : (flipX σ (r.posAt m i), colAt r m i) ∈ hwin (flipO σ (viewAt r m i)) (σ * s) :=
    (hwin_mem hA hE i hσ hT hs i).2 ⟨Finset.mem_filter.2 ⟨hmi, hsec⟩, by rw [hp, hcx']; exact i3,
      by rw [hp, hcx', hrd']; exact i4⟩
  have hDS : DodgeSel (flipX σ (r.posAt m i)) (flipO σ (viewAt r m i)) := by
    unfold DodgeSel
    rw [hsg]
    refine ⟨by rcases al_pm hσ hs with g | g <;> rw [g] <;> norm_num,
      (Finset.mem_filter.1 hih).2.2, fun z hz => ?_, freeS_of hA hE i hσ hs hT hL, fun z hz hzm => ?_⟩
    · have hz0 := (Finset.mem_filter.1 hz).1
      obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz0
      obtain ⟨hz3, hz4⟩ := Finset.mem_filter.1 hz1
      obtain ⟨j, -, rfl⟩ := vw_sees i σ hz3
      obtain ⟨-, j3, j4⟩ := (hwin_mem hA hE i hσ hT hs j).1 hz
      have hz4 : flipX σ (r.posAt m j) 1 < _ := hz4
      rw [flip_apply1, hpY] at hz4
      have hz2 : flipX σ (r.posAt m j) 1 = _ := hz2
      rw [← hsec, flip_apply1, flip_apply1] at hz2
      have hjw := (hcl j).resolve_left (not_le.2 hz4)
      rw [hp] at hz2; rw [hp, hcx'] at j3; rw [hp, hcx', hrd'] at j4
      have := hmax j (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(hwt j).1 hjw, hz2.trans i2, j3, j4⟩)
      show σ * s * (flipX σ (r.posAt m j) 0 - flipX σ (r.posAt m i) 0) ≤ 0
      rw [flip_apply0, flip_apply0, hp]
      have e1 : σ * s * (σ * r.posAt a j 0 - σ * r.posAt a i 0) =
          (σ * σ) * (s * r.posAt a j 0 - s * r.posAt a i 0) := by ring
      rw [e1, hss]; linarith
    · obtain ⟨j, -, rfl⟩ := vw_sees i σ hz; exact absurd hzm (hq.1 j)
  show (bRule (flipX σ (r.posAt m i)) (colAt r m i) (flipO σ (viewAt r m i))).1 = _
  rw [al_bOff _ _ _ (q_wait hq hiw)]
  unfold offRule
  rw [ite_eq_left ⟨hT, hlow⟩]
  unfold interRule
  rw [ite_eq_right (not_not.2 hsec), ite_eq_left ⟨hBP 1 (Or.inl rfl), hBP _ (Or.inr rfl)⟩,
    ite_eq_left hDS]

/-- With fewer than `k - 2` placed robots a robot waits at a quiet time. -/
theorem wait_ex (h : Cert r x y T) (ht : T ≤ t) (hq : Quiet r x y t) (hlt : placedN r t < k - 2) :
    ∃ w, colAt r t w ∈ waitingCol := by
  by_contra! hn
  have hsub : (Finset.univ : Finset (Fin k)) ⊆ {x, y} ∪
      Finset.univ.filter (fun l => colAt r t l ∈ ({cVertex, cEmove} : Finset Col)) := by
    intro l _
    rcases q_cls (h.A ht) (h.W ht) hq l with ⟨g, -⟩ | ⟨g, -⟩ | g
    · exact Finset.mem_union_left _ (by simpa using g)
    · exact Finset.mem_union_right _ (by simp [g])
    · exact absurd (om_wait g) (hn l)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ({x, y} : Finset (Fin k))
    (Finset.univ.filter (fun l => colAt r t l ∈ ({cVertex, cEmove} : Finset Col)))
  have h3 : ({x, y} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
  rw [Finset.card_univ, Fintype.card_fin] at h1
  unfold placedN at hlt
  omega

/-- The number of placed robots is monotone in time. For an admitted run (`hadm`, under crash data `d`) and `hab : a ≤ b`, `placedN r a ≤ placedN r b`: `placedN` counts the robots showing `cVertex` or `cEmove` at the given time, and such a robot stays placed, so the count cannot decrease from `a` to `b`. -/
theorem placedN_mono (hadm : RunAdmitted bhagatProg inst r d) {a b : ℕ} (hab : a ≤ b) :
    placedN r a ≤ placedN r b := by
  refine Finset.card_le_card fun l hl => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  exact PhaseCertNoDead.v_stay inst r d hadm a l hl b hab

/-! ### Symmetry of the two pivots -/

/-- The centre `cxAt` is symmetric in the two pivots: `cxAt r y x t = cxAt r x y t`. The centre is the midpoint of the first coordinates of the two pivots at time `t`, which does not depend on their order. -/
theorem cx_symm : cxAt r y x t = cxAt r x y t := by unfold cxAt; ring
/-- The radius `radAt` is symmetric in the two pivots: `radAt r y x t = radAt r x y t`. The radius is half the absolute difference of the first coordinates of the two pivots at time `t`, and `|a - b| = |b - a|`. -/
theorem rad_symm : radAt r y x t = radAt r x y t := by unfold radAt; rw [abs_sub_comm]

/-- `Chosen` does not depend on the order of the pivots. If `ho : Ord x y a b`, i.e. `(a, b) = (x, y)` or `(a, b) = (y, x)`, and `hC : Chosen r a b t i` (robot `i` is `off`/`mid`, at the top of the waiting line, and at the centre line or nearest to it on its side, with no waiting robot on the opposite side of that line), then `Chosen r x y t i` for the same robot `i` and time `t`. In the swapped case only the centre `cxAt` changes, and `cx_symm` identifies the two centres. -/
theorem chosen_ord {a b : Fin k} (ho : Ord x y a b) {i : Fin k} (hC : Chosen r a b t i) :
    Chosen r x y t i := by
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hC
  · obtain ⟨h1, h2, h3⟩ := hC
    rw [cx_symm] at h3
    refine ⟨h1, h2, h3.imp id fun ⟨g1, g2⟩ => ⟨g1, fun s hs hp => ⟨(g2 s hs hp).1, ?_⟩⟩⟩
    refine (g2 s hs hp).2.imp (fun ⟨p, c1, c2, c3⟩ => ⟨p, c1.symm, c2, ?_⟩) id
    rw [cx_symm] at c3; exact c3

/-- `SeesFull` does not depend on the order of the pivots, provided the pivots have the same height. If `ho : Ord x y a b` and `hy : r.posAt t x 1 = r.posAt t y 1`, then `SeesFull r a b t i` implies `SeesFull r x y t i` for the same robot `i` and time `t`: every robot `i` sees in the half window of a side `s` is backed by a seen `vertex` robot of that side less than `4` below the top of the circle. The swapped case uses `cx_symm` and `rad_symm` for the centre and radius, and `hy` for the height `r.posAt t x 1` at which the top of the circle is measured. -/
theorem sees_ord {a b : Fin k} (ho : Ord x y a b) (hy : r.posAt t x 1 = r.posAt t y 1) {i : Fin k}
    (hV : SeesFull r a b t i) : SeesFull r x y t i := by
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hV
  · unfold SeesFull at hV
    simp only [cx_symm (x := b) (y := a), rad_symm (x := b) (y := a)] at hV
    unfold SeesFull; rw [hy]; exact hV

end

/-! ### The new forms -/

/-- **New #3597** (`PlaceAlignSettle.settle`), seven epochs: a robot dodges, or the configuration is
quiet, no robot holds an aligning output, and a side has free space. -/
def Settle : Prop :=
  ∀ (k : ℕ) (inst : PlaneInstance k), 3 ≤ k → Function.Injective inst.start → FatConfig inst.start →
    ∀ (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r), RunAdmitted bhagatProg inst r d →
    ∀ (a b : Fin k) (t₀ : ℕ), PhaseCertificate.ReadyW r a b t₀ → ∀ t₁, t₀ ≤ t₁ → FreeV r t₁ →
    ∀ u U, t₁ ≤ u → r.EpochsOn d.crashedᶜ 7 u U →
      ∃ t', t₁ ≤ t' ∧ t' ≤ U ∧ (Mv r t' ∨ (QuietAB r a b t' ∧ NoAl r t' ∧ FreeV r t'))

/-- **New #3598** (`PlaceAlignFree.free_step`), three epochs: a robot dodges, or `HBlock` holds on a
side at a quiet time, or a pivot shows `free` at a quiet time. -/
def FreeStep : Prop :=
  ∀ (k : ℕ) (inst : PlaneInstance k), 3 ≤ k → Function.Injective inst.start → FatConfig inst.start →
    ∀ (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r), RunAdmitted bhagatProg inst r d →
    ∀ (a b : Fin k) (t₀ : ℕ), PhaseCertificate.ReadyW r a b t₀ → ∀ t₁, t₀ ≤ t₁ → placedN r t₁ < k - 2 →
    FreeV r t₁ → QuietAB r a b t₁ → NoAl r t₁ →
    ∀ u U, t₁ ≤ u → r.EpochsOn d.crashedᶜ 3 u U →
      ∃ t', t₁ ≤ t' ∧ t' ≤ U ∧ (Mv r t' ∨
        (QuietAB r a b t' ∧ NoAl r t' ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ HBlock (fullV r t') s) ∨
        (QuietAB r a b t' ∧ NoAl r t' ∧ FreeV r t' ∧ (colAt r t' a = cFree ∨ colAt r t' b = cFree)))

/-- **New #3599** (`PlaceAlignGo.go_step`), seven epochs (the stub has four): a robot dodges, or
`HBlock` holds on a side at a quiet time. -/
def GoStep : Prop :=
  ∀ (k : ℕ) (inst : PlaneInstance k), 3 ≤ k → Function.Injective inst.start → FatConfig inst.start →
    ∀ (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r), RunAdmitted bhagatProg inst r d →
    ∀ (a b : Fin k) (t₀ : ℕ), PhaseCertificate.ReadyW r a b t₀ → ∀ t₁, t₀ ≤ t₁ → placedN r t₁ < k - 2 →
    FreeV r t₁ → QuietAB r a b t₁ → NoAl r t₁ → (colAt r t₁ a = cFree ∨ colAt r t₁ b = cFree) →
    ∀ u U, t₁ ≤ u → r.EpochsOn d.crashedᶜ 7 u U →
      ∃ t', t₁ ≤ t' ∧ t' ≤ U ∧ (Mv r t' ∨
        (QuietAB r a b t' ∧ NoAl r t' ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ HBlock (fullV r t') s))

/-- **New `align_step`** (`PlaceAlign`), 17 = 7 + 3 + 7 epochs. -/
def AlignStep : Prop :=
  ∀ (k : ℕ) (inst : PlaneInstance k), 3 ≤ k → Function.Injective inst.start → FatConfig inst.start →
    ∀ (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r), RunAdmitted bhagatProg inst r d →
    ∀ (a b : Fin k) (t₀ : ℕ), PhaseCertificate.ReadyW r a b t₀ → ∀ t₁, t₀ ≤ t₁ → placedN r t₁ < k - 2 →
    FreeV r t₁ → ∀ u U, t₁ ≤ u → r.EpochsOn d.crashedᶜ 17 u U →
      ∃ t', t₁ ≤ t' ∧ t' ≤ U ∧ (placedN r t₁ < placedN r t' ∨ Mv r t' ∨
        (QuietAB r a b t' ∧ NoAl r t' ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ HBlock (fullV r t') s))

/-- **New #3600** (`PlaceDodgeSettle.settle`), eight epochs: from `HBlock` on a side with no pivot in an
expansion colour. Not used by `place_step` below, whose `AlignStep` already ends quiet. -/
def DodgeSettle : Prop :=
  ∀ (k : ℕ) (inst : PlaneInstance k), 3 ≤ k → Function.Injective inst.start → FatConfig inst.start →
    ∀ (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r), RunAdmitted bhagatProg inst r d →
    ∀ (a b : Fin k) (t₀ : ℕ), PhaseCertificate.ReadyW r a b t₀ → ∀ t₁, t₀ ≤ t₁ →
    Wt (colAt r t₁ a) → Wt (colAt r t₁ b) →
    (∃ s : ℝ, (s = 1 ∨ s = -1) ∧ HBlock (fullV r t₁) s) →
    ∀ u U, t₁ ≤ u → r.EpochsOn d.crashedᶜ 8 u U →
      ∃ t', t₁ ≤ t' ∧ t' ≤ U ∧ (Mv r t' ∨
        (QuietAB r a b t' ∧ NoAl r t' ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ HBlock (fullV r t') s))

/-- **New #3602** (`PlaceDodgeGo.go_step`), four epochs: under the outcome of `pivots_hold_hblock` a
robot dodges. -/
def DodgeGo : Prop :=
  ∀ (k : ℕ) (inst : PlaneInstance k), 3 ≤ k → Function.Injective inst.start → FatConfig inst.start →
    ∀ (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r), RunAdmitted bhagatProg inst r d →
    ∀ (a b : Fin k) (t₀ : ℕ), PhaseCertificate.ReadyW r a b t₀ → ∀ t₁, t₀ ≤ t₁ → ∀ s : ℝ, (s = 1 ∨ s = -1) →
    (∀ t, t₁ ≤ t → (∀ t'', t₁ ≤ t'' → t'' ≤ t → ¬ Mv r t'') →
      (∀ l, colAt r t l ∉ movingS) ∧ colAt r t a = cPivot ∧ colAt r t b = cPivot ∧
        HBlock (fullV r t) s) →
    ∀ u U, t₁ ≤ u → r.EpochsOn d.crashedᶜ 4 u U → ∃ t', t₁ ≤ t' ∧ t' ≤ U ∧ Mv r t'

/-- **New `dodge_start`** (`PlaceDodge`), 5 = 1 + 4 epochs (the stub has 14). -/
def DodgeStart : Prop :=
  ∀ (k : ℕ) (inst : PlaneInstance k), 3 ≤ k → Function.Injective inst.start → FatConfig inst.start →
    ∀ (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r), RunAdmitted bhagatProg inst r d →
    ∀ (a b : Fin k) (t₀ : ℕ), PhaseCertificate.ReadyW r a b t₀ → ∀ t₁, t₀ ≤ t₁ → ∀ s : ℝ, (s = 1 ∨ s = -1) →
    HBlock (fullV r t₁) s → QuietAB r a b t₁ → NoAl r t₁ →
    ∀ u U, t₁ ≤ u → r.EpochsOn d.crashedᶜ 5 u U → ∃ t', t₁ ≤ t' ∧ t' ≤ U ∧ Mv r t'

/-- The statement of `PlaceMv.mv_finish`, unchanged (copied, not proved here; proved as
`PlaceMvSeesDesign.mvFinish`). -/
def MvFinish : Prop :=
  ∀ (k : ℕ) (inst : PlaneInstance k), 3 ≤ k → Function.Injective inst.start → FatConfig inst.start →
    ∀ (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r), RunAdmitted bhagatProg inst r d →
    ∀ (a b : Fin k), (∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b) →
    ∀ t₀, PhaseCertificate.ReadyW r a b t₀ → ∀ t₁, t₀ ≤ t₁ → ∀ l : Fin k,
    (colAt r t₁ l = cMv1 ∨ colAt r t₁ l = cMv2 ∨ colAt r t₁ l = cMv3 ∨ colAt r t₁ l = cMv4) →
    ∀ u U, t₁ ≤ u → r.EpochsOn d.crashedᶜ 10 u U →
      ∃ t', t₁ ≤ t' ∧ t' ≤ U ∧ placedN r t₁ < placedN r t'

/-- **A sight property, not proved and no longer needed** (`AlignSelDesign.goStep` proves `GoStep` without it). At a quiet time with a `free` pivot, no `HBlock` and a
robot still waiting, one of the robots the alignment process has to select (`Chosen`) sees a high
`vertex` robot on every side whose half window shows it a robot of its line (`SeesFull`). -/
def SelSight : Prop :=
  ∀ (k : ℕ) (inst : PlaneInstance k), 3 ≤ k → Function.Injective inst.start → FatConfig inst.start →
    ∀ (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r), RunAdmitted bhagatProg inst r d →
    ∀ (a b : Fin k) (t₀ : ℕ), PhaseCertificate.ReadyW r a b t₀ → ∀ t₁, t₀ ≤ t₁ → placedN r t₁ < k - 2 →
    FreeV r t₁ → QuietAB r a b t₁ → NoAl r t₁ → (colAt r t₁ a = cFree ∨ colAt r t₁ b = cFree) →
    (∀ s : ℝ, (s = 1 ∨ s = -1) → ¬ HBlock (fullV r t₁) s) →
    ∃ i, Chosen r a b t₁ i ∧ SeesFull r a b t₁ i

/-! ### Proofs of the new forms -/

/-- Either a robot dodges in the window, or no dodging colour appears in it. -/
theorem mv_or {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a U : ℕ) :
    (∃ t', a ≤ t' ∧ t' ≤ U ∧ Mv r t') ∨ ∀ v, a ≤ v → v ≤ U → ∀ l, colAt r v l ∉ mvFam := by
  by_cases h : ∃ t', a ≤ t' ∧ t' ≤ U ∧ Mv r t'
  · exact Or.inl h
  · push Not at h
    exact Or.inr fun v h1 h2 => mv_iff.1 (h v h1 h2)

/-- **#3597, new form: PROVED.** -/
theorem settle : Settle := by
  intro k inst hk hinj hfat r d hadm a b t₀ hR t₁ ht₁ hfree u U hu hep
  obtain ⟨x, y, T, hT, h, ho⟩ := live_cert k inst hk hinj hfat r d hadm a b t₀ hR.1
  have hT1 : T ≤ t₁ := by omega
  have hep' := ep_left hu hep
  have hle := ep_le _ _ _ _ hep'
  rcases mv_or r t₁ U with ⟨t', h1, h2, h3⟩ | hnm
  · exact ⟨t', h1, h2, Or.inl h3⟩
  by_cases hx : ExpT r x y t₁
  · obtain ⟨t', c, R, e, a1, a2, a3, -, a4, -, -, a5, -⟩ := expansion_ends h hadm hT1 hx hep'
    obtain ⟨v, rfl⟩ : ∃ v, t' = v + 1 := ⟨t' - 1, by omega⟩
    refine ⟨v + 1, by omega, a2, Or.inr ⟨ab_quiet h (by omega) ho a4, ?_, a5⟩⟩
    exact exit_noAl h hadm (by omega) (a3 v (by omega) (by omega)) (fun g => g.elim a4.2.1 a4.2.2)
  by_cases hf : ∃ l, Fl r t₁ l
  · obtain ⟨l, hl⟩ := hf
    obtain ⟨m, e1, e2⟩ := ep_split (r := r) d.crashedᶜ 6 1 t₁ U hep'
    have l1 := ep_le _ _ _ _ e1
    have l2 := ep_le _ _ _ _ e2
    obtain ⟨q1, q2, s, hs, q3⟩ := core h hadm hT1 e1 (fun v g1 g2 => hnm v g1 (by omega)) hl
    exact ⟨m, l1, l2, Or.inr ⟨ab_quiet h (by omega) ho q1, q2,
      (freeV_iff h (by omega)).2 ⟨s, hs, q3.1⟩⟩⟩
  · push Not at hf
    obtain ⟨q1, q2⟩ := quiet_of h hT1 (not_or.1 hx) (hnm t₁ le_rfl hle) hf
    exact ⟨t₁, le_rfl, hle, Or.inr ⟨ab_quiet h hT1 ho q1, q2, hfree⟩⟩

/-- **#3598, new form: PROVED** (two epochs suffice). -/
theorem free_step : FreeStep := by
  intro k inst hk hinj hfat r d hadm a b t₀ hR t₁ ht₁ hlt hfree hq hN u U hu hep
  obtain ⟨x, y, T, hT, h, ho⟩ := live_cert k inst hk hinj hfat r d hadm a b t₀ hR.1
  have hT1 : T ≤ t₁ := by omega
  have hep' := ep_left hu hep.pred
  rcases mv_or r t₁ U with ⟨t', h1, h2, h3⟩ | hnm
  · exact ⟨t', h1, h2, Or.inl h3⟩
  have hq' := quiet_ab ho hq
  obtain ⟨e, he, hL⟩ := (freeV_iff h hT1).1 hfree
  obtain ⟨v, g1, g2, g3, g4, g5, g6⟩ := free_cert h hadm hT1 hq' hN he hL (wait_ex h hT1 hq' hlt) hep' hnm
  have g7 := ab_quiet h (by omega) ho g3
  rcases g6 with ⟨s, hs, g⟩ | ⟨p, hp, g⟩
  · exact ⟨v, g1, g2, Or.inr (Or.inl ⟨g7, g4, s, hs, (hb_full h (by omega) g3 hs).2 g⟩)⟩
  · refine ⟨v, g1, g2, Or.inr (Or.inr ⟨g7, g4, (freeV_iff h (by omega)).2 ⟨e, he, g5⟩, ?_⟩)⟩
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp with rfl | rfl
    exacts [Or.inl g, Or.inr g, Or.inr g, Or.inl g]

/-- **#3599, new form: PROVED FROM `SelSight`.** -/
theorem go_step (hS : SelSight) : GoStep := by
  intro k inst hk hinj hfat r d hadm a b t₀ hR t₁ ht₁ hlt hfree hq hN hfp u U hu hep
  by_cases hB : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ HBlock (fullV r t₁) s
  · exact ⟨t₁, le_rfl, hu.trans (ep_le _ _ _ _ hep), Or.inr ⟨hq, hN, hB⟩⟩
  have hB' : ∀ s : ℝ, (s = 1 ∨ s = -1) → ¬ HBlock (fullV r t₁) s := fun s hs g => hB ⟨s, hs, g⟩
  obtain ⟨i, hC, hV⟩ := hS k inst hk hinj hfat r d hadm a b t₀ hR t₁ ht₁ hlt hfree hq hN hfp hB'
  obtain ⟨x, y, T, hT, h, ho⟩ := live_cert k inst hk hinj hfat r d hadm a b t₀ hR.1
  have hT1 : T ≤ t₁ := by omega
  rcases mv_or r t₁ U with ⟨t', h1, h2, h3⟩ | hnm
  · exact ⟨t', h1, h2, Or.inl h3⟩
  have hq' := quiet_ab ho hq
  have hy : r.posAt t₁ x 1 = r.posAt t₁ y 1 := by
    obtain ⟨-, ⟨-, -, h1, h2, -⟩, -⟩ := (h.A hT1).2; exact h1.trans h2.symm
  obtain ⟨p, hp, hpc⟩ : ∃ p, (p = x ∨ p = y) ∧ colAt r t₁ p = cFree := by
    rcases hfp with g | g
    exacts [⟨a, ho.pl, g⟩, ⟨b, ho.pr, g⟩]
  obtain ⟨e, he, hpe⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * (r.posAt t₁ p 0 - cxAt r x y t₁) := by
    refine al_side fun g => piv_ne (h.A hT1) ?_
    unfold cxAt at g
    rcases hp with rfl | rfl <;> linarith
  obtain ⟨q1, q2, s, hs, q3⟩ := go_cert h hadm hT1 hq'
    (fun s hs g => hB' s hs ((hb_full h hT1 hq' hs).2 g)) he ⟨p, hp, hpc, hpe⟩ (chosen_ord ho hC)
    (sees_ord ho hy hV) (ep_left hu hep) hnm
  have hle := hu.trans (ep_le _ _ _ _ hep)
  exact ⟨U, hle, le_rfl, Or.inr ⟨ab_quiet h (by omega) ho q1, q2, s, hs,
    (hb_full h (by omega) q1 hs).2 q3⟩⟩

/-- **#3600, new form: PROVED** (six epochs suffice). -/
theorem dodge_settle : DodgeSettle := by
  intro k inst hk hinj hfat r d hadm a b t₀ hR t₁ ht₁ ha hb hB u U hu hep
  obtain ⟨x, y, T, hT, h, ho⟩ := live_cert k inst hk hinj hfat r d hadm a b t₀ hR.1
  have hT1 : T ≤ t₁ := by omega
  have hep' := ep_left hu hep.pred.pred
  have hle := ep_le _ _ _ _ hep'
  rcases mv_or r t₁ U with ⟨t', h1, h2, h3⟩ | hnm
  · exact ⟨t', h1, h2, Or.inl h3⟩
  by_cases hf : ∃ l, Fl r t₁ l
  · obtain ⟨l, hl⟩ := hf
    obtain ⟨q1, q2, s, hs, q3⟩ := core h hadm hT1 hep' hnm hl
    exact ⟨U, hle, le_rfl, Or.inr ⟨ab_quiet h (by omega) ho q1, q2, s, hs,
      (hb_full h (by omega) q1 hs).2 q3⟩⟩
  · push Not at hf
    have k0 : ∀ c : Col, Wt c → c ∉ expFam := by unfold Wt; decide
    have hX : PF r x y t₁ := by
      rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨k0 _ ha, k0 _ hb⟩, ⟨k0 _ hb, k0 _ ha⟩]
    obtain ⟨q1, q2⟩ := quiet_of h hT1 hX (hnm t₁ le_rfl hle) hf
    exact ⟨t₁, le_rfl, hle, Or.inr ⟨ab_quiet h hT1 ho q1, q2, hB⟩⟩

/-- **#3602, new form: PROVED** (one epoch suffices). -/
theorem dodge_go : DodgeGo := by
  intro k inst hk hinj hfat r d hadm a b t₀ hR t₁ ht₁ s hs hhold u U hu hep
  obtain ⟨x, y, T, hT, h, ho⟩ := live_cert k inst hk hinj hfat r d hadm a b t₀ hR.1
  obtain ⟨u1, e1, e2⟩ := ep_left hu hep
  have l2 := ep_le _ _ _ _ e2
  by_contra hcon
  have hno : ∀ v, t₁ ≤ v → v ≤ u1 → ¬ Mv r v := fun v g1 g2 g => hcon ⟨v, g1, by omega, g⟩
  obtain ⟨v, l, g1, g2, g3⟩ := dodge_cert h hadm (a := t₁) (by omega) hs e1 (fun v g1 g2 => by
    obtain ⟨c1, c2, c3, c4⟩ := hhold v g1 (fun w c1 c2 => hno w c1 (by omega))
    have hq := quiet_ab ho ⟨c1, Or.inl c2, Or.inl c3⟩
    refine ⟨hq, fun p hp => ?_, (hb_full h (by omega) hq hs).1 c4⟩
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp with rfl | rfl <;> assumption)
  exact hno v g1 g2 ⟨l, Or.inl g3⟩

/-! ### The assembly -/

/-- `align_step` from its three stages. -/
theorem align_step_of (h1 : Settle) (h2 : FreeStep) (h3 : GoStep) : AlignStep := by
  intro k inst hk hinj hfat r d hadm a b t₀ hR t₁ ht₁ hlt hfree u U hu hep
  obtain ⟨u2, e12, e3⟩ := ep_split (r := r) d.crashedᶜ (7 + 3) 7 u U hep
  obtain ⟨u1, e1, e2⟩ := ep_split (r := r) d.crashedᶜ 7 3 u u2 e12
  have l1 := ep_le _ _ _ _ e1
  have l2 := ep_le _ _ _ _ e2
  have l3 := ep_le _ _ _ _ e3
  obtain ⟨v, a1, a2, a3 | ⟨a3, a4, a5⟩⟩ := h1 k inst hk hinj hfat r d hadm a b t₀ hR t₁ ht₁ hfree u u1 hu e1
  · exact ⟨v, a1, by omega, Or.inr (Or.inl a3)⟩
  have m1 := placedN_mono (r := r) hadm a1
  by_cases p1 : placedN r t₁ < placedN r v
  · exact ⟨v, a1, by omega, Or.inl p1⟩
  obtain ⟨w, b1, b2, b3 | b3 | ⟨b3, b4, b5, b6⟩⟩ := h2 k inst hk hinj hfat r d hadm a b t₀ hR v
    (by omega) (by omega) a5 a3 a4 u1 u2 a2 e2
  · exact ⟨w, by omega, by omega, Or.inr (Or.inl b3)⟩
  · exact ⟨w, by omega, by omega, Or.inr (Or.inr b3)⟩
  have m2 := placedN_mono (r := r) hadm b1
  by_cases p2 : placedN r t₁ < placedN r w
  · exact ⟨w, by omega, by omega, Or.inl p2⟩
  obtain ⟨z, c1, c2, c3⟩ := h3 k inst hk hinj hfat r d hadm a b t₀ hR w (by omega) (by omega) b5 b3
    b4 b6 u2 U b2 e3
  exact ⟨z, by omega, c2, Or.inr c3⟩

/-- `dodge_start` from `pivots_hold_hblock` and the last stage. -/
theorem dodge_start_of (h1 : DodgeGo) : DodgeStart := by
  intro k inst hk hinj hfat r d hadm a b t₀ hR t₁ ht₁ s hs hB hq hN u U hu hep
  obtain ⟨u1, e1, e2⟩ := ep_split (r := r) d.crashedᶜ 1 4 u U hep
  have l2 := ep_le _ _ _ _ e2
  obtain ⟨v, a1, a2, a3 | a3⟩ := pivots_hold_hblock k inst hk hinj hfat r d hadm a b t₀ hR.1 t₁ ht₁ s
    hs hB hq hN u u1 hu e1
  · exact ⟨v, a1, by omega, a3⟩
  obtain ⟨w, b1, b2, b3⟩ := h1 k inst hk hinj hfat r d hadm a b t₀ hR v (by omega) s hs a3 u1 U a2 e2
  exact ⟨w, by omega, b2, b3⟩

/-- **New `dodge_start`: PROVED.** -/
theorem dodge_start : DodgeStart := dodge_start_of dodge_go

/-- **`Place.place_step`, statement unchanged, from the new forms** (`Arranged.ArrangedReady`, `placed`,
`FreeAt` replaced by their copies `ReadyW`, `placedN`, `FreeV`). The stages use 17 + 5 + 10 = 32 of
the 41 epochs. -/
theorem place_step_of (h1 : AlignStep) (h2 : DodgeStart) (h3 : MvFinish)
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : PhaseCertificate.ReadyW r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (hlt : placedN r t < k - 2) (hfree : FreeV r t) :
    ∀ T, r.EpochsOn d.crashedᶜ 41 t T → ∃ t', t ≤ t' ∧ t' ≤ T ∧ placedN r t < placedN r t' := by
  intro U hep
  obtain ⟨u3, e123, e4⟩ := ep_split (r := r) d.crashedᶜ (17 + 5 + 10) 9 t U hep
  obtain ⟨u2, e12, e3⟩ := ep_split (r := r) d.crashedᶜ (17 + 5) 10 t u3 e123
  obtain ⟨u1, e1, e2⟩ := ep_split (r := r) d.crashedᶜ 17 5 t u2 e12
  have l2 := ep_le _ _ _ _ e2
  have l3 := ep_le _ _ _ _ e3
  have l4 := ep_le _ _ _ _ e4
  have fin : ∀ v, t ≤ v → v ≤ u2 → Mv r v → ∃ t', t ≤ t' ∧ t' ≤ U ∧ placedN r t < placedN r t' := by
    rintro v g1 g2 ⟨l, hl⟩
    obtain ⟨w, c1, c2, c3⟩ := h3 k inst hk hinj hfat r d hadm a b hU t₀ hR v (by omega) l hl u2 u3 g2 e3
    exact ⟨w, by omega, by omega, (placedN_mono (r := r) hadm g1).trans_lt c3⟩
  obtain ⟨v, a1, a2, a3 | a3 | ⟨a3, a4, s, hs, a5⟩⟩ := h1 k inst hk hinj hfat r d hadm a b t₀ hR t ht
    hlt hfree t u1 le_rfl e1
  · exact ⟨v, a1, by omega, a3⟩
  · exact fin v a1 (by omega) a3
  obtain ⟨w, b1, b2, b3⟩ := h2 k inst hk hinj hfat r d hadm a b t₀ hR v (by omega) s hs a5 a3 a4 u1 u2
    a2 e2
  exact fin w (by omega) b2 b3

/-- **`place_step` from `SelSight` and `MvFinish`**; superseded by `AlignSelDesign.place_step`, which has no such premise. -/
theorem place_step (hS : SelSight) (hM : MvFinish)
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : PhaseCertificate.ReadyW r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (hlt : placedN r t < k - 2) (hfree : FreeV r t) :
    ∀ T, r.EpochsOn d.crashedᶜ 41 t T → ∃ t', t ≤ t' ∧ t' ≤ T ∧ placedN r t < placedN r t' :=
  place_step_of (align_step_of settle free_step (go_step hS)) dodge_start hM k inst hk hinj hfat r d
    hadm a b hU t₀ hR t ht hlt hfree

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PlaceHBlockDesign
