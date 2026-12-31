module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArranged
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertNoDead

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): locked views and expansion progress in epochs (hub #6241)

Liveness facts for the arranged phase of `bhagatProg` ([Bhagat2024Fat] §3.4-3.5), for the open stubs
under #924.  Model, program and admitted runs are those of `Stmts`/`Program`; all statements are about
an arbitrary admitted run from a legal start, from any time at which the two pivots are ready
(`PReady`, the first clause of `Arranged.ArrangedReady`).  `Arranged` rests on open stubs, so it is not
imported; `fullV`, `FreeV`, `placedN`, `PReady` are copies of its `fullView`, `FreeAt`, `placed` and
`Pivots.PivotsReady`.  No survey row is claimed here.

| source | Lean name | status |
|---|---|---|
| #3601 `PlaceDodgePivots.pivots_hold`, as stated | `pivots_hold_fails` | its conclusion is REFUTED on every *stranded* run (free space on some side, no `HBlock`, nobody dodges or is placed); that a stranded run is reachable from a legal start is OPEN, so the stub itself is neither proved nor refuted |
| #3601, corrected hypotheses (`HBlock` on a side `s = ±1`, no held aligning output) | `pivots_hold_hblock` | PROVED, in 1 epoch |
| what the hold of #3601 forces (`HBlock` at `t'`) | `hold_needs_hb` | PROVED |
| (M1a) a pivot showing `pivot` with a held locked view excludes `FreeAt` | `no_old_locked_view`, `locked_not_free` | PROVED |
| (M1b) `expansion` with both pivots on the old circle excludes `FreeAt`, as stated | `free_of_emove` | NOT TRUE in general form: `FreeS` counts `vertex` robots only, so `FreeAt` holds when the arc robots of a side all show `expand moving` (reachability of that state not proved) |
| (M1b) corrected: and no robot shows `expand moving` | `exp_not_free` | PROVED |
| (M2) [Bhagat2024Fat] §3.5: an expansion ends within `7` epochs | `expansion_progress`, `expansion_ends` | PROVED |
| (M2) with a robot of the highest waiting line on a half window at the start: `HBlock` at the end | `expansion_ends_hb` | PROVED (while no pivot has started to move) |
| (auxiliary) free space and half windows of a full view against the configuration | `ov_free`, `ov_hwin`, `freeV_iff`, `hb_full` | PROVED |
| (auxiliary) an arc robot sees both pivots while other arc robots are on their way outward | `outer_sees`, `arc_sight` | PROVED |
| (auxiliary) the expansion invariant `AuxW` at every time, with a high arc robot on each side | `Cert.ctx`, `high_all` | PROVED |

## Proof routes

* *Hold.*  At a quiet time a pivot sees both pivots, every `vertex` robot and the highest waiting line
  (`q_sight`), so its view decides free space and `HBlock` of the configuration.  With `HBlock` every
  *Look* of a pivot outputs `pivot` (`look_hb`), no new robot aligns (`no_fresh_al`) and no expansion
  starts (`nd_entry_high`): the configuration is frozen (`hb_run`), and one epoch uses up the old
  snapshots.  Without `HBlock`, the pivot of a free side outputs `prefree` (`look_nohb`).
* *Expansion.*  Stage A, 2 epochs: the waiting pivot sees the `expansion` pivot and turns `prefree` to
  `pivot` to `expansion`.  Stage B, 2 epochs: every arc robot of the old circle sees both pivots and turns
  `expand moving`, then `vertex` on the doubled circle.  Stage C, 3 epochs: `pivot moving`, `expanded`,
  `pivot`.  At the end the arc robots lie below the top of the old circle, so both sides are free.

## Proposed restubs (a proposal only; no stub is edited here)

Write `HB s t` for `(s = 1 ∨ s = -1) ∧ HBlock (fullView r t) s`.
* #3601 `pivots_hold`: replace `hfree`, `hw` by `(s : ℝ) (hB : HB s t₁)`, add `(hal : NoAl r t₁)`; in the
  conclusion replace `FreeAt ∧ ∃ c s, ... ∈ hwin ...` by `HBlock (fullView r t) s` (both places).  This is
  `pivots_hold_hblock`.  Without `hal`, an `off` robot may still hold an old aligning output at `t₁`.
  `s = ±1` is needed since `FreeS O s` scales with `s`; the colour `off` is dropped since the robot may
  turn `mid`.
* #3602 `PlaceDodgeGo.go_step`: replace `hfree`, `hw` by `hB : HB s t₁`, and the same in `hhold`.
* #3600 `PlaceDodgeSettle.settle`: hypothesis `hB : HB s t₁`; quiet outcome: `∃ s', HB s' t'`, the quiet
  clause, and `NoAl r t'`.  Its expansion branch, before a pivot moves, is `expansion_ends_hb`; the other
  branches are open.
* `PlaceDodge.dodge_start`: replace `hfree c s hc hw` by `s` and `hB : HB s t₁`.  It cannot supply `HB`
  from its present hypotheses, which name a side for the robot and *some* side for the space.
* #3597-#3599 and `PlaceAlign.pa_lift`, `align_step`: replace the outcome
  `FreeAt r t' ∧ ∃ c s, ... ∈ hwin ...` by `∃ s, HB s t'`.  `Place.place_step` then only passes `HB` on; its
  statement does not change.  Whether #3597-#3599 hold with the new outcome is not proved here.
* #3630 `grow_step`: its second outcome `FreeAt` follows from `expansion_progress` (7 of its 16 epochs).
  The expansion branches of #3597 (10 epochs) and #3627 (24 epochs) can use the same theorem.

Import closure: `PhaseCertArranged`, `PhaseCertNoDead` and what they import (waived for importers of
`PhaseCertificate`, 22 Dec).  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLiveEpoch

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
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeWindow

/-! ### Definitions -/

/-- The whole configuration at `t` as a global view (`Arranged.fullView`, copied: `Arranged` rests on
open stubs). -/
noncomputable def fullV {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) :
    Finset (P × Col) := Finset.univ.image (fun l => (r.posAt t l, colAt r t l))

/-- `Arranged.FreeAt`, copied. -/
def FreeV {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) : Prop :=
  FreeS (fullV r t) 1 ∨ FreeS (fullV r t) (-1)

/-- The conclusion of `PhaseCertArranged.cert_window` for the pivots `x`, `y` and the first ready
time `T`, with the absence of dead states (`PhaseCertNoDead.no_dead_state`). -/
def Cert {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k) (T : ℕ) :
    Prop :=
  (∀ t, Inv r t) ∧ (∀ t, Entrants r {x, y} t) ∧ (∀ t, T ≤ t → Win r x y T t ∧ ArrInvW r x y T t) ∧
    ∀ t, T ≤ t → ¬ DeadState r x y t

/-- A quiet time: no colour of `movingS`, both pivots `pivot`, `prefree` or `free`. -/
def Quiet {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k) (t : ℕ) :
    Prop := (∀ l, colAt r t l ∉ movingS) ∧ PF r x y t

/-- No `off`/`mid` robot holds a snapshot whose rule outputs an aligning colour. -/
def NoAl {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) : Prop :=
  ∀ l, Om r t l → ∀ c z, Held r t l c z → ¬ AlC c

/-- A view (in a frame `σ`) that contains both pivots. -/
structure PSight {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t : ℕ) (σ : ℝ) (O : Finset (P × Col)) : Prop where
  sub : ∀ z ∈ O, ∃ j, z = (flipX σ (r.posAt t j), colAt r t j)
  piv : ∀ q, (q = x ∨ q = y) → (flipX σ (r.posAt t q), colAt r t q) ∈ O

/-- A view (in a frame `σ`) that contains both pivots and every `vertex` robot. -/
structure Sight {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t : ℕ) (σ : ℝ) (O : Finset (P × Col)) : Prop extends PSight r x y t σ O where
  vert : ∀ v, colAt r t v = cVertex → (flipX σ (r.posAt t v), colAt r t v) ∈ O

/-- The view contains the waiting robots of the highest waiting line. -/
def TopSight {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) (σ : ℝ)
    (O : Finset (P × Col)) : Prop :=
  ∀ m, colAt r t m ∈ waitingCol → (∀ w, colAt r t w ∈ waitingCol → r.posAt t w 1 ≤ r.posAt t m 1) →
    (flipX σ (r.posAt t m), colAt r t m) ∈ O

section

variable {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {d : PlaneEventCrash r}
  {x y : Fin k} {T t : ℕ}

/-! ### Views of the arranged configuration -/

/-- Only the pivots `x` and `y` show a colour of `pivFam` at time `t`. From `h : Cert r x y T`, the `Entrants` clause of `Cert` excludes every robot outside `{x, y}` from `candFam ∪ pivFam` at every time up to `t`; so `hl : colAt r t l ∈ pivFam` forces `l = x ∨ l = y`. No assumption on `t` relative to `T` is used. -/
theorem Cert.only (h : Cert r x y T) (t : ℕ) (l : Fin k) (hl : colAt r t l ∈ pivFam) :
    l = x ∨ l = y := by
  by_contra hn
  exact h.2.1 t t le_rfl l (by simpa using hn) (Finset.mem_union_right _ hl)

/-- The arranged-window invariant `ArrInvW r x y T t` holds at every time `t` from `T` on, given `h : Cert r x y T` and `ht : T ≤ t`. This is the second component of the third clause of `Cert`; the first component is `Win`, exposed by `Cert.W`. -/
theorem Cert.A (h : Cert r x y T) (ht : T ≤ t) : ArrInvW r x y T t := (h.2.2.1 t ht).2
/-- The window condition `Win r x y T t` holds at every time `t` from `T` on, given `h : Cert r x y T` and `ht : T ≤ t`. This is the first component of the third clause of `Cert`; the second component is `ArrInvW`, exposed by `Cert.A`. -/
theorem Cert.W (h : Cert r x y T) (ht : T ≤ t) : Win r x y T t := (h.2.2.1 t ht).1

/-- The invariants of the window (`PrefreeWindow.al_window_inv`) at every time from `T` on. -/
theorem Cert.win (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t) :
    AlInv r x y T t ∧ FreeInv r x y T t ∧ DodgeTop' r T t ∧ HeldIn r x y t ∧ NoHBFree r x y T t :=
  al_window_inv inst r d hadm x y T t (fun _ a _ => h.A a) (fun _ a _ => h.W a) (fun s _ => h.1 s)
    (h.2.1 t) t ht le_rfl

/-- The free-space invariant `FreeInv r x y T t` holds at every time `t` from `T` on, for an admitted run: `hadm : RunAdmitted bhagatProg inst r d` supplies admission, `h : Cert r x y T` supplies the certificate (through `Cert.A`, `Cert.W` and `Cert.win`), and `ht : T ≤ t` places `t` in the window. This is the `FreeInv` component of `Cert.win`. -/
theorem Cert.free (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t) :
    FreeInv r x y T t := (h.win hadm ht).2.1

/-- **What a selecting alignment *Look* shows** at every time of a certified run, before and after the
first aligner. -/
theorem Cert.selF (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t) (i : Fin k)
    (hom : Om r t i) (c : Col) (z : P) (hf : Fresh r t i c z) (hal : AlC c) :
    ∃ e, SelF r x y T t i e c z :=
  PrefreeWindow.selF (h.A ht) (h.W ht) (h.1 t) (h.only t) (h.free hadm ht) (h.win hadm ht).1
    (h.win hadm ht).2.2.2.2 i hom c z hf hal

/-- The pivots `x` and `y` have different first coordinates at time `t`. From `hA : ArrInvW r x y T t`, the gap clause of the invariant bounds the separation of the two pivot positions; equality of the first coordinates would make that gap zero, a contradiction. -/
theorem piv_ne (hA : ArrInvW r x y T t) : r.posAt t x 0 ≠ r.posAt t y 0 := by
  obtain ⟨-, ⟨-, -, -, -, -, hgap, -, -⟩, -⟩ := hA.2
  intro h; rw [h, sub_self, abs_zero] at hgap; linarith

/-- A `PSight` view `O` in frame `σ` sees exactly the two pivots. Given `hA : ArrInvW r x y T t`, `hE` (every robot showing a colour of `pivFam` is `x` or `y`) and `hσ : σ = 1 ∨ σ = -1`, the view is `TwoPiv`, its centre `cx O` is `σ * cxAt r x y t`, its radius `rad O` is `radAt r x y t`, its top line `pY O` is `lpY r x T`, and `pivs O` is exactly the two flipped pivot entries of `x` and `y`. -/
theorem ov_two (hA : ArrInvW r x y T t) (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {O : Finset (P × Col)} (hS : PSight r x y t σ O) :
    TwoPiv O ∧ cx O = σ * cxAt r x y t ∧ rad O = radAt r x y t ∧ pY O = lpY r x T ∧
      pivs O = {(flipX σ (r.posAt t x), colAt r t x), (flipX σ (r.posAt t y), colAt r t y)} := by
  have hne := piv_ne hA
  obtain ⟨-, ⟨hpx, hpy, hyx, hyy, -⟩, -⟩ := hA.2
  have hAB : pivs O = {(flipX σ (r.posAt t x), colAt r t x), (flipX σ (r.posAt t y), colAt r t y)} := by
    ext w
    constructor
    · intro hw
      obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
      obtain ⟨j, rfl⟩ := hS.sub w hw1
      rcases hE j hw2 with h | h <;> rw [h] <;> simp
    · intro hw
      rcases Finset.mem_insert.1 hw with h | h
      · rw [h]; exact Finset.mem_filter.2 ⟨hS.piv x (Or.inl rfl), hpx⟩
      · rw [Finset.mem_singleton.1 h]
        exact Finset.mem_filter.2 ⟨hS.piv y (Or.inr rfl), hpy⟩
  obtain ⟨h1, -, h3, h4, h5⟩ := PhaseCertArrExp.gb_pair O _ _ hAB (by
      show flipX σ (r.posAt t x) 0 ≠ flipX σ (r.posAt t y) 0
      rw [flip_apply0, flip_apply0]
      intro h; apply hne
      rcases hσ with rfl | rfl <;> linarith) (by
      show flipX σ (r.posAt t x) 1 = flipX σ (r.posAt t y) 1
      rw [flip_apply1, flip_apply1, hyx, hyy])
  refine ⟨h5, ?_, ?_, ?_, hAB⟩
  · rw [h3]
    show (flipX σ (r.posAt t x) 0 + flipX σ (r.posAt t y) 0) / 2 = _
    rw [flip_apply0, flip_apply0]; unfold cxAt; ring
  · rw [h4]
    show |flipX σ (r.posAt t x) 0 - flipX σ (r.posAt t y) 0| / 2 = _
    rw [flip_apply0, flip_apply0, PhaseCertNoDead.abs_flip hσ]; rfl
  · rw [h1]
    show flipX σ (r.posAt t x) 1 = _
    rw [flip_apply1, hyx]

/-- **Free space of a full view is free space of the configuration** (both directions). -/
theorem ov_free (hA : ArrInvW r x y T t) (hW : Win r x y T t)
    (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y) {σ e : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (he : e = 1 ∨ e = -1) {O : Finset (P × Col)} (hS : Sight r x y t σ O) :
    FreeS O (σ * e) ↔ Low r x y T t e := by
  obtain ⟨-, hcx, hrad, hpY, -⟩ := ov_two hA hE hσ hS.toPSight
  have hR := r7 hA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hVH⟩ := hW
  constructor
  · intro hF v hv hvs
    have harc : (flipX σ (r.posAt t v), colAt r t v) ∈ arcS O (σ * e) := by
      refine Finset.mem_filter.2 ⟨hS.vert v hv, hv, ?_, ?_⟩
      · show 0 < σ * e * (flipX σ (r.posAt t v) 0 - _)
        rw [hcx, fl_side hσ]; exact hvs
      · show _ ≤ flipX σ (r.posAt t v) 1
        rw [flip_apply1, hpY]; linarith [(hVH.1 v (by rw [hv]; decide)).1]
    have htop : r.posAt t v 1 ≤ topY O (σ * e) := by
      have hle := Finset.le_sup' (fun z : P × Col => z.1 1) harc
      dsimp only at hle
      rw [flip_apply1] at hle
      unfold topY; rw [dite_eq_left ⟨_, harc⟩]
      exact hle.trans (le_max_right _ _)
    have h4 := hF.2
    rw [hpY, hrad] at h4
    linarith
  · intro hL
    refine PhaseCertArrExp.gb_free O (σ * e) (radAt r x y t - 4) (al_pm hσ he) (by linarith) ?_
      (by rw [hrad]; nlinarith) (by rw [hrad]; linarith)
    intro z hz
    obtain ⟨hz1, hz2, hz3, -⟩ := Finset.mem_filter.1 hz
    obtain ⟨j, rfl⟩ := hS.sub z hz1
    rw [hcx, fl_side hσ] at hz3
    have := hL j hz2 hz3
    show flipX σ (r.posAt t j) 1 ≤ _
    rw [flip_apply1, hpY]; linarith

/-- The whole configuration is a full view. -/
theorem full_sight : Sight r x y t 1 (fullV r t) := by
  have h1 : ∀ p : P, flipX 1 p = p := fun p => al_ext (by rw [flip_apply0, one_mul]) (flip_apply1 _ _)
  have hm : ∀ j, (flipX 1 (r.posAt t j), colAt r t j) ∈ fullV r t := fun j => by
    rw [h1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  refine ⟨⟨fun z hz => ?_, fun q _ => hm q⟩, fun v _ => hm v⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
  exact ⟨j, by rw [h1]⟩

/-- The whole configuration `fullV r t` is a `TopSight` view in frame `1`: every robot `m` whose colour lies in `waitingCol` and whose second coordinate is maximal among waiting robots appears in `fullV r t`, since `flipX 1` is the identity and `fullV` contains every robot. -/
theorem full_top : TopSight r t 1 (fullV r t) := by
  have h1 : ∀ p : P, flipX 1 p = p := fun p => al_ext (by rw [flip_apply0, one_mul]) (flip_apply1 _ _)
  intro m _ _
  rw [h1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ m)

/-- `FreeAt` in run coordinates. -/
theorem freeV_iff (h : Cert r x y T) (ht : T ≤ t) :
    FreeV r t ↔ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ Low r x y T t e := by
  have key : ∀ e : ℝ, (e = 1 ∨ e = -1) → (FreeS (fullV r t) e ↔ Low r x y T t e) := by
    intro e he
    have := ov_free (h.A ht) (h.W ht) (h.only t) (Or.inl rfl) he (full_sight (x := x) (y := y))
    rwa [one_mul] at this
  constructor
  · rintro (hf | hf)
    · exact ⟨1, Or.inl rfl, (key 1 (Or.inl rfl)).1 hf⟩
    · exact ⟨-1, Or.inr rfl, (key _ (Or.inr rfl)).1 hf⟩
  · rintro ⟨e, he, hL⟩
    have := (key e he).2 hL
    rcases he with rfl | rfl
    · exact Or.inl this
    · exact Or.inr this

/-! ### Quiet configurations -/

/-- At a quiet time, every robot `l` is classified into one of three kinds. Given `hA : ArrInvW r x y T t`, `hW : Win r x y T t` and `hq : Quiet r x y t` (no colour of `movingS` is shown and both pivots are in `PF` state), then either `l` is a pivot `x` or `y`, sits on the line `lpY r x T`, and shows `cPivot`, `cPrefree` or `cFree`; or `l` shows `cVertex` and lies at least `3` above `lpY r x T`; or `l` is waiting, `Om r t l`. -/
theorem q_cls (hA : ArrInvW r x y T t) (hW : Win r x y T t) (hq : Quiet r x y t) (l : Fin k) :
    ((l = x ∨ l = y) ∧ r.posAt t l 1 = lpY r x T ∧
        (colAt r t l = cPivot ∨ colAt r t l = cPrefree ∨ colAt r t l = cFree)) ∨
      (colAt r t l = cVertex ∧ lpY r x T + 3 ≤ r.posAt t l 1) ∨ Om r t l := by
  obtain ⟨-, ⟨hpx, hpy, hyx, hyy, -⟩, ⟨hrf, -⟩, -⟩ := hA.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hVH⟩ := hW
  have h1 : ∀ c : Col, c ∈ pivFam → c ∉ expFam → c = cPivot ∨ c = cPrefree ∨ c = cFree := by decide
  have h2 : ∀ c : Col, c ∈ restFam → c ∉ movingS → c = cVertex ∨ (c = cOff ∨ c = cMid) := by decide
  by_cases hl : l = x ∨ l = y
  · left
    refine ⟨hl, ?_⟩
    rcases hl with rfl | rfl
    · exact ⟨hyx, h1 _ hpx hq.2.1⟩
    · exact ⟨hyy, h1 _ hpy hq.2.2⟩
  · right
    push Not at hl
    rcases h2 _ (hrf l hl.1 hl.2) (hq.1 l) with h | h
    · exact Or.inl ⟨h, (hVH.1 l (by rw [h]; decide)).1⟩
    · exact Or.inr h

/-- A robot showing a waiting colour at a quiet time is waiting (`Om r t l`). From `hq : Quiet r x y t` and `h : colAt r t l ∈ waitingCol`, the waiting colours split into those already giving `Om` and the moving colours of `movingS`, the latter excluded by the quiet hypothesis. -/
theorem q_wait (hq : Quiet r x y t) {l : Fin k} (h : colAt r t l ∈ waitingCol) : Om r t l := by
  rcases wait_cases _ h with h | h
  · exact h
  · exact absurd (hq.1 l) (not_not.2 (by rcases h with (h | h) | h <;> rw [h] <;> decide))

/-- Every robot is on or above `L_p`, or waiting. -/
def Cls {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x : Fin k) (T t : ℕ) : Prop :=
  ∀ l, lpY r x T ≤ r.posAt t l 1 ∨ colAt r t l ∈ waitingCol

/-- `Cls r x T t` holds at a quiet time: every robot is on or above the line `lpY r x T`, or shows a waiting colour. From `hA`, `hW` and `hq`, `q_cls` puts pivots on the line, `cVertex` robots at least `3` above it, and waiting robots in the waiting-colour case. -/
theorem q_Cls (hA : ArrInvW r x y T t) (hW : Win r x y T t) (hq : Quiet r x y t) : Cls r x T t := by
  intro l
  rcases q_cls hA hW hq l with ⟨-, h, -⟩ | ⟨-, h⟩ | h
  · exact Or.inl h.ge
  · exact Or.inl (by linarith)
  · exact Or.inr (om_wait h)

/-- The half windows of a full view. -/
theorem ov_hwin (hA : ArrInvW r x y T t) (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y)
    (hcl : Cls r x T t) {σ s : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : s = 1 ∨ s = -1)
    {O : Finset (P × Col)} (hS : Sight r x y t σ O) (hTp : TopSight r t σ O) :
    (hwin O (σ * s)).Nonempty ↔ ∃ m, colAt r t m ∈ waitingCol ∧
      (∀ w, colAt r t w ∈ waitingCol → r.posAt t w 1 ≤ r.posAt t m 1) ∧
      0 < s * (r.posAt t m 0 - cxAt r x y t) ∧
      s * (r.posAt t m 0 - cxAt r x y t) < radAt r x y t := by
  obtain ⟨-, hcx, hrad, hpY, -⟩ := ov_two hA hE hσ hS.toPSight
  have hlowinv : ∀ m, (flipX σ (r.posAt t m), colAt r t m) ∈ lowS O → colAt r t m ∈ waitingCol := by
    intro m hm
    have h := (Finset.mem_filter.1 hm).2
    change flipX σ (r.posAt t m) 1 < _ at h
    rw [flip_apply1, hpY] at h
    exact (hcl m).resolve_left (not_le.2 h)
  have hlow : ∀ m, colAt r t m ∈ waitingCol →
      (∀ w, colAt r t w ∈ waitingCol → r.posAt t w 1 ≤ r.posAt t m 1) →
      (flipX σ (r.posAt t m), colAt r t m) ∈ lowS O := by
    intro m hm hmy
    refine Finset.mem_filter.2 ⟨hTp m hm hmy, ?_⟩
    show flipX σ (r.posAt t m) 1 < _
    rw [flip_apply1, hpY]; linarith [wait5 hA hm]
  have hsecY : ∀ m, colAt r t m ∈ waitingCol →
      (∀ w, colAt r t w ∈ waitingCol → r.posAt t w 1 ≤ r.posAt t m 1) →
      secY O = r.posAt t m 1 := by
    intro m hm hmy
    unfold secY; rw [dite_eq_left ⟨_, hlow m hm hmy⟩]
    refine le_antisymm (Finset.sup'_le _ _ fun w hw => ?_) ?_
    · obtain ⟨j, rfl⟩ := hS.sub w (Finset.mem_filter.1 hw).1
      show flipX σ (r.posAt t j) 1 ≤ _
      rw [flip_apply1]; exact hmy j (hlowinv j hw)
    · have := Finset.le_sup' (fun w : P × Col => w.1 1) (hlow m hm hmy)
      dsimp only at this; rw [flip_apply1] at this; exact this
  have hpv := al_pivX O (al_pm hσ hs)
  have e1 := fun f => fl_side hσ s (cxAt r x y t) (r.posAt t f)
  rw [← hcx] at e1
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hz1, hz2, hz3⟩ := Finset.mem_filter.1 hz
    obtain ⟨hz4, hz5⟩ := Finset.mem_filter.1 hz1
    obtain ⟨j, rfl⟩ := hS.sub z (Finset.mem_filter.1 hz4).1
    have hjw := hlowinv j hz4
    obtain ⟨u0, hu0, humax⟩ := Finset.exists_max_image
      (Finset.univ.filter (fun m => colAt r t m ∈ waitingCol)) (fun m => r.posAt t m 1)
      ⟨j, by simp [hjw]⟩
    have hu0w : colAt r t u0 ∈ waitingCol := (Finset.mem_filter.1 hu0).2
    have hmax : ∀ m, colAt r t m ∈ waitingCol → r.posAt t m 1 ≤ r.posAt t u0 1 := fun m hm =>
      humax m (by simp [hm])
    have hjy : r.posAt t j 1 = r.posAt t u0 1 := by
      have : flipX σ (r.posAt t j) 1 = secY O := hz5
      rw [flip_apply1, hsecY u0 hu0w hmax] at this; exact this
    refine ⟨j, hjw, fun w hw => by rw [hjy]; exact hmax w hw, ?_, ?_⟩
    · rw [← e1 j]; exact hz2
    · have h3 : σ * s * (flipX σ (r.posAt t j) 0 - pivX O (σ * s)) < 0 := hz3
      rw [← e1 j, ← hrad, ← hpv]; linarith
  · rintro ⟨m, hm, hmy, h0, h1⟩
    refine ⟨_, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hlow m hm hmy, ?_⟩, ?_, ?_⟩⟩
    · show flipX σ (r.posAt t m) 1 = _
      rw [flip_apply1, hsecY m hm hmy]
    · show 0 < σ * s * (flipX σ (r.posAt t m) 0 - _)
      rw [e1 m]; exact h0
    · show σ * s * (flipX σ (r.posAt t m) 0 - _) < 0
      rw [← e1 m, ← hrad, ← hpv] at h1; linarith

/-- `HBlock` of a view and `HB` of the run agree, up to the frame and side signs. Given `h : Cert r x y T`, `ht : T ≤ t` and `hcl : Cls r x T t`, for `hσ : σ = 1 ∨ σ = -1`, `hs : s = 1 ∨ s = -1`, a `Sight` view `O` in frame `σ` and a `TopSight` view of the same frame, `HBlock O (σ * s) ↔ HB r x y T t s`: the `FreeS` half matches `Low` and the half-window half matches the highest-waiting-line clause of `HB`. -/
theorem ov_hb (h : Cert r x y T) (ht : T ≤ t) (hcl : Cls r x T t) {σ s : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hs : s = 1 ∨ s = -1) {O : Finset (P × Col)} (hS : Sight r x y t σ O)
    (hTp : TopSight r t σ O) : HBlock O (σ * s) ↔ HB r x y T t s := by
  unfold HBlock HB
  rw [ov_free (h.A ht) (h.W ht) (h.only t) hσ hs hS, ov_hwin (h.A ht) (h.only t) hcl hσ hs hS hTp]
  exact and_comm

/-- `HB` is `HBlock` of the whole configuration. -/
theorem hb_full (h : Cert r x y T) (ht : T ≤ t) (hq : Quiet r x y t) {s : ℝ}
    (hs : s = 1 ∨ s = -1) : HBlock (fullV r t) s ↔ HB r x y T t s := by
  have := ov_hb h ht (q_Cls (h.A ht) (h.W ht) hq) (Or.inl rfl) hs (full_sight (x := x) (y := y)) full_top
  rwa [one_mul] at this

/-- **A pivot sees both pivots, every `vertex` robot and the highest waiting line** when the `vertex`
robots are on the circle of the pivots and every other robot waits. -/
theorem g_sight (h : Cert r x y T) (ht : T ≤ t)
    (hcl : ∀ l, (l = x ∨ l = y) ∨ (colAt r t l = cVertex ∧ lpY r x T + 3 ≤ r.posAt t l 1) ∨ Om r t l)
    (hon : ∀ l, colAt r t l = cVertex →
      dist (r.posAt t l) !₂[cxAt r x y t, lpY r x T] = radAt r x y t) (p : Fin k)
    (hp : p = x ∨ p = y) (σ : ℝ) :
    Sight r x y t σ (flipO σ (viewAt r t p)) ∧ TopSight r t σ (flipO σ (viewAt r t p)) := by
  have hA := h.A ht
  have hsep := sep_of_inv r t (h.1 t)
  have hR := r7 hA
  obtain ⟨-, ⟨-, -, hyx, hyy, -⟩, -⟩ := id hA.2
  have hpos1 : ∀ q, q = x ∨ q = y → r.posAt t q 1 = lpY r x T := by
    rintro q (rfl | rfl) <;> assumption
  have hpd : ∀ q, q = x ∨ q = y → dist (r.posAt t q) !₂[cxAt r x y t, lpY r x T] = radAt r x y t := by
    intro q hq
    have hsq := pc_dist_sq (r.posAt t q) !₂[cxAt r x y t, lpY r x T]
    have h2 : (r.posAt t q 0 - cxAt r x y t) ^ 2 = radAt r x y t ^ 2 := by
      unfold cxAt radAt; rw [div_pow, sq_abs]; rcases hq with rfl | rfl <;> ring
    rw [al_v0, al_v1, hpos1 q hq, h2] at hsq
    have h3 : (0 : ℝ) ≤ dist (r.posAt t q) !₂[cxAt r x y t, lpY r x T] := dist_nonneg
    nlinarith
  have hon' : ∀ q, (q = x ∨ q = y ∨ colAt r t q = cVertex) →
      dist (r.posAt t q) !₂[cxAt r x y t, lpY r x T] = radAt r x y t ∧
        lpY r x T ≤ r.posAt t q 1 := by
    rintro q (h' | h' | h')
    · exact ⟨hpd q (Or.inl h'), (hpos1 q (Or.inl h')).ge⟩
    · exact ⟨hpd q (Or.inr h'), (hpos1 q (Or.inr h')).ge⟩
    · refine ⟨hon q h', ?_⟩
      obtain ⟨-, -, ⟨-, -, h3, -⟩, -⟩ := hA.2
      exact h3 q (by rw [h']; decide)
  have hsees : ∀ q, (q = x ∨ q = y ∨ colAt r t q = cVertex) → q = p ∨ SeesFatBoundary (r.posAt t) p q := by
    intro q hq
    by_cases hqp : q = p
    · exact Or.inl hqp
    refine Or.inr (chord_sees (r.posAt t) !₂[cxAt r x y t, lpY r x T] (radAt r x y t) hsep p q
      (Ne.symm hqp) (by linarith) ?_ ?_ fun l _ _ => ?_)
    · rw [al_v1]; exact hon' p (by tauto)
    · rw [al_v1]; exact hon' q hq
    rcases hcl l with h | ⟨h, -⟩ | h
    · exact Or.inl (hpd l h)
    · exact Or.inl (hon l h)
    · right; rw [al_v1]; linarith [wait5 hA (om_wait h)]
  refine ⟨⟨⟨fun z hz => ?_, fun q hq => mem_vw p q σ (hsees q (by tauto))⟩,
    fun v hv => mem_vw p v σ (hsees v (by tauto))⟩, fun m hm hmy => mem_vw p m σ (Or.inr ?_)⟩
  · obtain ⟨j, -, h⟩ := vw_sees p σ hz; exact ⟨j, h⟩
  · refine top_sees (r.posAt t) hsep p m _ (cxAt r x y t) (hpos1 p hp)
      (by linarith [wait5 hA hm]) fun l _ _ => ?_
    rcases hcl l with h | ⟨-, h⟩ | h
    · exact Or.inl (hpos1 l h).ge
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (hmy l (om_wait h)))

/-- The same at a quiet time. -/
theorem q_sight (h : Cert r x y T) (ht : T ≤ t) (hq : Quiet r x y t) (p : Fin k)
    (hp : p = x ∨ p = y) (σ : ℝ) :
    Sight r x y t σ (flipO σ (viewAt r t p)) ∧ TopSight r t σ (flipO σ (viewAt r t p)) := by
  have hA := h.A ht
  refine g_sight h ht (fun l => (q_cls hA (h.W ht) hq l).imp And.left id) ?_ p hp σ
  obtain ⟨-, ⟨hpx, hpy, -⟩, ⟨-, -, -, hS⟩, -⟩ := hA.2
  have hwc : ∀ c : Col, c ∈ pivFam → c ∉ expFam → c = cPivot ∨ c = cPrefree ∨ c = cFree := by decide
  exact hS (hwc _ hpx hq.2.1) (hwc _ hpy hq.2.2)

/-- The own height and side of a pivot in its view. -/
theorem q_own (hA : ArrInvW r x y T t) (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y)
    {p : Fin k} (hp : p = x ∨ p = y) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {O : Finset (P × Col)}
    (hS : PSight r x y t σ O) :
    ¬ flipX σ (r.posAt t p) 1 < pY O ∧ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      0 < e * (r.posAt t p 0 - cxAt r x y t) ∧ sgn (flipX σ (r.posAt t p) 0 - cx O) = σ * e := by
  obtain ⟨-, hcx, -, hpY, -⟩ := ov_two hA hE hσ hS
  have hne := piv_ne hA
  obtain ⟨-, ⟨-, -, hyx, hyy, -⟩, -⟩ := hA.2
  have hp0 : r.posAt t p 0 ≠ cxAt r x y t := by
    intro h; apply hne; unfold cxAt at h; rcases hp with rfl | rfl <;> linarith
  refine ⟨?_, ?_⟩
  · rw [flip_apply1, hpY]; rcases hp with rfl | rfl
    · rw [hyx]; exact lt_irrefl _
    · rw [hyy]; exact lt_irrefl _
  · obtain ⟨e, he, hpe⟩ := al_side hp0
    exact ⟨e, he, hpe, by rw [hcx, flip_apply0]; exact al_sgn hσ he hpe⟩

/-- **A *Look* of a waiting pivot at a quiet time with `HBlock` outputs `pivot`.** -/
theorem look_hb (h : Cert r x y T) (ht : T ≤ t) (hq : Quiet r x y t) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hB : HB r x y T t s) {p : Fin k} (hp : p = x ∨ p = y) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (gRule σ (r.posAt t p) (colAt r t p) (viewAt r t p)).1 = cPivot := by
  have hA := h.A ht
  obtain ⟨hS, hTp⟩ := q_sight h ht hq p hp σ
  have hcl := q_Cls hA (h.W ht) hq
  obtain ⟨hT, -⟩ := ov_two hA (h.only t) hσ hS.toPSight
  obtain ⟨hown, -⟩ := q_own hA (h.only t) hp hσ hS.toPSight
  have hHB := (ov_hb h ht hcl hσ hs hS hTp).2 hB
  have hF := hHB.2
  have hB2 : HBlock (flipO σ (viewAt r t p)) 1 ∨ HBlock (flipO σ (viewAt r t p)) (-1) := by
    rcases al_pm hσ hs with e | e <;> rw [e] at hHB
    exacts [Or.inl hHB, Or.inr hHB]
  have hF2 : ¬ (¬ FreeS (flipO σ (viewAt r t p)) 1 ∧ ¬ FreeS (flipO σ (viewAt r t p)) (-1)) := by
    rcases al_pm hσ hs with e | e <;> rw [e] at hF
    exacts [fun g => g.1 hF, fun g => g.2 hF]
  have hOk : ¬ FreeOk (flipX σ (r.posAt t p)) (flipO σ (viewAt r t p)) := fun g =>
    hB2.elim g.2.2.1 g.2.2.2.1
  have hal : ∀ z ∈ flipO σ (viewAt r t p), z.2 ≠ cAlign1 ∧ z.2 ≠ cAlign2 ∧ z.2 ≠ cAlign1o := by
    intro z hz
    obtain ⟨j, rfl⟩ := hS.sub z hz
    have h0 := hq.1 j
    refine ⟨fun g => ?_, fun g => ?_, fun g => ?_⟩ <;>
      (change colAt r t j = _ at g; rw [g] at h0; exact h0 (by decide))
  show (bRule (flipX σ (r.posAt t p)) (colAt r t p) (flipO σ (viewAt r t p))).1 = cPivot
  have hc : colAt r t p = cPivot ∨ colAt r t p = cPrefree ∨ colAt r t p = cFree := by
    rcases q_cls hA (h.W ht) hq p with ⟨-, -, g⟩ | ⟨g, -⟩ | g
    · exact g
    · obtain ⟨-, ⟨hpx, hpy, -⟩, -⟩ := hA.2
      have : colAt r t p ∈ pivFam := by rcases hp with rfl | rfl <;> assumption
      rw [g] at this; exact absurd this (by decide)
    · obtain ⟨-, ⟨hpx, hpy, -⟩, -⟩ := hA.2
      have : colAt r t p ∈ pivFam := by rcases hp with rfl | rfl <;> assumption
      rcases g with g | g <;> rw [g] at this <;> exact absurd this (by decide)
  rcases hc with e | e | e <;> rw [e] <;>
    simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  · unfold pivotRule
    rw [ite_eq_right (fun g => hown g.2)]
    split_ifs with _ g2
    · rfl
    · exact absurd g2.2 hF2
    · rfl
  · unfold prefreeRule
    rw [ite_eq_right (fun g => hOk g.2.2)]
  · unfold freeRule
    rw [ite_eq_left (Or.inr (Or.inr (Or.inr ⟨hB2, hal⟩)))]

/-- **A *Look* of a `pivot` at a quiet time without `HBlock`, whose own side has free space, outputs
`prefree`.** -/
theorem look_nohb (h : Cert r x y T) (ht : T ≤ t) (hq : Quiet r x y t)
    (hB : ∀ s : ℝ, (s = 1 ∨ s = -1) → ¬ HB r x y T t s) {p : Fin k} (hp : p = x ∨ p = y)
    (hc : colAt r t p = cPivot) (hw : ∃ w, colAt r t w ∈ waitingCol) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hpe : 0 < e * (r.posAt t p 0 - cxAt r x y t)) (hL : Low r x y T t e) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    (gRule σ (r.posAt t p) (colAt r t p) (viewAt r t p)).1 = cPrefree := by
  have hA := h.A ht
  obtain ⟨hS, hTp⟩ := q_sight h ht hq p hp σ
  have hcl := q_Cls hA (h.W ht) hq
  obtain ⟨hT, hcx, -, hpY, hpv⟩ := ov_two hA (h.only t) hσ hS.toPSight
  obtain ⟨hown, -⟩ := q_own hA (h.only t) hp hσ hS.toPSight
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
  unfold pivotRule
  rw [ite_eq_right (fun g => hown g.2), ite_eq_right, ite_eq_left hOk]
  rintro (g | g)
  · exact g hT
  · rw [g] at hlow; exact absurd hlow (Finset.notMem_empty _)

/-! ### Quiet periods are frozen -/

/-- One quiet step: no robot moves, waiting robots stay `off`/`mid`, `vertex` robots stay `vertex`. -/
theorem frz_step (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t)
    (hq : Quiet r x y t) (hq1 : Quiet r x y (t + 1)) (l : Fin k) :
    r.posAt (t + 1) l = r.posAt t l ∧ (colAt r (t + 1) l ∈ waitingCol ↔ colAt r t l ∈ waitingCol) ∧
      (colAt r (t + 1) l = cVertex ↔ colAt r t l = cVertex) := by
  have hp1 : ∀ c : Col, (c = cPivot ∨ c = cPrefree ∨ c = cFree) →
      c ∉ waitingCol ∧ c ≠ cVertex ∧ c ∈ PhaseCertNoDead.stillFam := by decide
  have hp2 : ∀ c : Col, (c = cOff ∨ c = cMid) → c ∈ waitingCol ∧ c ≠ cVertex := by decide
  have hA := h.A ht
  have hA1 := h.A (t := t + 1) (by omega)
  have hpiv : ∀ s, T ≤ s → (l = x ∨ l = y) → colAt r s l ∈ pivFam := by
    intro s hs hl
    obtain ⟨-, ⟨h1, h2, -⟩, -⟩ := (h.A hs).2
    rcases hl with rfl | rfl <;> assumption
  have hnp : ∀ c : Col, (c = cVertex ∨ c = cOff ∨ c = cMid) → c ∉ pivFam := by decide
  rcases q_cls hA (h.W ht) hq l with ⟨hl, -, hc⟩ | ⟨hc, -⟩ | hc
  · have hc1 : colAt r (t + 1) l = cPivot ∨ colAt r (t + 1) l = cPrefree ∨ colAt r (t + 1) l = cFree := by
      rcases q_cls hA1 (h.W (by omega)) hq1 l with ⟨-, -, g⟩ | ⟨g, -⟩ | g
      · exact g
      · exact absurd (hpiv _ (by omega) hl) (hnp _ (Or.inl g))
      · exact absurd (hpiv _ (by omega) hl) (hnp _ (Or.inr g))
    obtain ⟨a1, a2, a3⟩ := hp1 _ hc
    obtain ⟨b1, b2, -⟩ := hp1 _ hc1
    exact ⟨PhaseCertNoDead.still_pos r t l fun z hz =>
        PhaseCertNoDead.still_pending inst r d hadm t l z a3 hz,
      ⟨fun g => absurd g b1, fun g => absurd g a1⟩, ⟨fun g => absurd g b2, fun g => absurd g a2⟩⟩
  · have hc1 : colAt r (t + 1) l = cVertex := by
      have h1 := PhaseCertNoDead.v_stay inst r d hadm t l (by rw [hc]; decide) (t + 1) (by omega)
      have h2 := hq1.1 l
      revert h1 h2; generalize colAt r (t + 1) l = c; revert c; decide
    rw [hc, hc1]
    exact ⟨PhaseCertNoDead.still_pos r t l fun z hz =>
        PhaseCertNoDead.still_pending inst r d hadm t l z (by rw [hc]; decide) hz, Iff.rfl, Iff.rfl⟩
  · have hc1 : Om r (t + 1) l := by
      rcases q_cls hA1 (h.W (by omega)) hq1 l with ⟨hl, -, -⟩ | ⟨g, -⟩ | g
      · exact absurd (hpiv _ ht hl) (hnp _ (Or.inr hc))
      · exfalso
        obtain ⟨m, -, -, -, hcm, σ, -, hc'⟩ := EntryLook.entry_look inst r d hadm t l (by
          rw [g]; rcases hc with e | e <;> rw [e] <;> decide)
        rw [g] at hc'
        have := PhaseCertArrExp.ra_arc_src _ _ _ (Or.inl hc'.symm)
        rw [hcm] at this
        have k2 : ∀ c : Col, (c = cOff ∨ c = cMid) → ¬ (c = cVertex ∨ c = cEmove ∨ c = cMv4) := by
          decide
        exact k2 _ hc this
      · exact g
    obtain ⟨a1, a2⟩ := hp2 _ hc
    obtain ⟨b1, b2⟩ := hp2 _ hc1
    exact ⟨PhaseCertNoDead.still_pos r t l fun z hz => offmid_pending inst r d hadm t l z hc hz,
      ⟨fun _ => a1, fun _ => b1⟩, ⟨fun g => absurd g b2, fun g => absurd g a2⟩⟩

/-- `Low` and `HB` depend on the positions and the two colour classes only. -/
theorem frz_low {s u : ℕ} {e : ℝ}
    (hf : ∀ l, r.posAt u l = r.posAt s l ∧ (colAt r u l ∈ waitingCol ↔ colAt r s l ∈ waitingCol) ∧
      (colAt r u l = cVertex ↔ colAt r s l = cVertex)) :
    (Low r x y T u e ↔ Low r x y T s e) ∧ (HB r x y T u e ↔ HB r x y T s e) := by
  have hcx : cxAt r x y u = cxAt r x y s := by unfold cxAt; rw [(hf x).1, (hf y).1]
  have hrd : radAt r x y u = radAt r x y s := by unfold radAt; rw [(hf x).1, (hf y).1]
  have h1 : Low r x y T u e ↔ Low r x y T s e := by
    unfold Low
    refine forall_congr' fun v => ?_
    rw [(hf v).1, (hf v).2.2, hcx, hrd]
  refine ⟨h1, ?_⟩
  unfold HB
  rw [h1]
  refine and_congr Iff.rfl (exists_congr fun m => ?_)
  rw [(hf m).2.1, (hf m).1, hcx, hrd]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun w => ?_) Iff.rfl)
  rw [(hf w).2.1, (hf w).1]

/-- A quiet interval freezes the configuration, in the senses stated. Given `h : Cert r x y T`, `hadm : RunAdmitted bhagatProg inst r d` and `hs : T ≤ s`, for every `u ≥ s` at which `Quiet r x y v` holds at every `v` with `s ≤ v ≤ u`, every robot `l` has the same position at `u` as at `s`, and the same waiting-colour and `cVertex` status at `u` as at `s`. -/
theorem frz (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) {s : ℕ} (hs : T ≤ s) :
    ∀ u, s ≤ u → (∀ v, s ≤ v → v ≤ u → Quiet r x y v) → ∀ l,
      r.posAt u l = r.posAt s l ∧ (colAt r u l ∈ waitingCol ↔ colAt r s l ∈ waitingCol) ∧
        (colAt r u l = cVertex ↔ colAt r s l = cVertex) := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => intro _ l; exact ⟨rfl, Iff.rfl, Iff.rfl⟩
  | succ u hu ih =>
    intro hq l
    obtain ⟨a1, a2, a3⟩ := ih (fun v a b => hq v a (by omega)) l
    obtain ⟨b1, b2, b3⟩ := frz_step h hadm (by omega) (hq u hu (by omega)) (hq (u + 1) (by omega) le_rfl) l
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩

/-! ### Fresh cycles in an epoch -/

/-- If robot `i` is `.idle` at time `a` (`ha`), then for every `b` with `a ≤ b` at which `i` is `.moving z`, some event `c` strictly between `a` and `b` is a *Compute* of `i`: there is `c` with `a ≤ c`, `c < b` and `r.ev c = .compute i`. -/
theorem compute_between {i : Fin k} {a : ℕ} (ha : (r.state a).phase i = .idle) :
    ∀ b, a ≤ b → ∀ z, (r.state b).phase i = .moving z → ∃ c, a ≤ c ∧ c < b ∧ r.ev c = .compute i := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro z hz; rw [ha] at hz; cases hz
  | succ b hab ih =>
    intro z hz
    rcases si_cases (r.state b) (r.adv b) (r.ev b) i (r.state (b + 1)) rfl with
      ⟨-, hp1⟩ | ⟨-, -, -, hp1⟩ | ⟨he, -⟩ | ⟨y', q, -, hp0, -⟩ | ⟨y', -, -, -, hp1⟩
    · obtain ⟨c, h1, h2, h3⟩ := ih z (hp1.symm.trans hz); exact ⟨c, h1, by omega, h3⟩
    · rw [hp1] at hz; cases hz
    · exact ⟨b, hab, by omega, he⟩
    · obtain ⟨c, h1, h2, h3⟩ := ih y' hp0; exact ⟨c, h1, by omega, h3⟩
    · rw [hp1] at hz; cases hz

/-- **A fresh cycle of every robot in an epoch** of an admitted run: an idle *Look* `m` and its
*Compute* `c`, both in the epoch, with no other *Compute* between them. -/
theorem fresh_cycle (hadm : RunAdmitted bhagatProg inst r d) {a b : ℕ}
    (hep : r.EpochOn d.crashedᶜ a b) (i : Fin k) :
    ∃ m c, a ≤ m ∧ m < c ∧ c < b ∧ r.ev m = .look i ∧ (r.state m).phase i = .idle ∧
      r.ev c = .compute i ∧ (r.state c).phase i = .looked (r.adv m) (r.state m).seen := by
  have hcr : d.crashed = ∅ := by
    obtain ⟨-, -, ⟨hfin, hcard⟩, -, -⟩ := hadm
    exact (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hcard)
  have hall : i ∈ d.crashedᶜ := by simp [hcr]
  rcases hep.2 i hall with ⟨t', -, hH⟩ | ⟨m, a', hxm, hma, hay, hLk, hC⟩
  · exact absurd hH.1 (by rw [show axes_fat.terminate = false from rfl]; decide)
  obtain ⟨y', hy'⟩ := hC.2
  obtain ⟨c, hmc, hca, hcomp⟩ := compute_between hLk.2 a' hma y' hy'
  have hm_lt : m < c := by
    rcases Nat.eq_or_lt_of_le hmc with rfl | hlt
    · rw [hLk.1] at hcomp; cases hcomp
    · exact hlt
  have hex : ∃ c', m < c' ∧ c' < b ∧ r.ev c' = .compute i := ⟨c, hm_lt, by omega, hcomp⟩
  classical
  have hc₀ := Nat.find_spec hex
  refine ⟨m, Nat.find hex, hxm, hc₀.1, hc₀.2.1, hLk.1, hLk.2, hc₀.2.2, ?_⟩
  exact PhaseCertNoDead.hold r i m (Nat.find hex) hLk.1 hLk.2
    (fun v h1 h2 hv => Nat.find_min hex h2 ⟨h1, by omega, hv⟩) _ (by omega) le_rfl

/-- The *Compute* of a snapshot taken at `m` writes the output of the rule on the view at `m`. -/
theorem compute_out (hadm : RunAdmitted bhagatProg inst r d) {m c : ℕ} {i : Fin k} {a : PlaneAdv k}
    (hc : r.ev c = .compute i) (hph : (r.state c).phase i = .looked a (r.state m).seen) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      colAt r (c + 1) i = (gRule σ (r.posAt m i) (colAt r m i) (viewAt r m i)).1 ∧
      (r.state (c + 1)).phase i = .moving (gRule σ (r.posAt m i) (colAt r m i) (viewAt r m i)).2 := by
  obtain ⟨-, σ, hσ, h1, h2⟩ := Bridge.compute_gRule inst r d hadm c i a _ hc hph
  exact ⟨σ, hσ, h1, h2⟩

/-- After a *Compute* at `c`, every held snapshot is younger than `c`. -/
theorem held_young {c u : ℕ} {i : Fin k} (hcu : c < u) {z : P}
    (hm : (r.state (c + 1)).phase i = .moving z) {a : PlaneAdv k} {cf : Fin k → P × Col}
    (hph : (r.state u).phase i = .looked a cf) :
    ∃ s, c < s ∧ s < u ∧ cf = (r.state s).seen := by
  rcases snap_since r (c + 1) u hcu i a cf hph with ⟨s, h1, h2, -, -, h3, -⟩ | ⟨h1, -⟩
  · exact ⟨s, h1, h2, h3⟩
  · rw [hm] at h1; cases h1

/-! ### Target 1: `pivots_hold` (#3601) -/

/-- An aligning output needs a view without `HBlock`: contradiction at a quiet time with `HB`. -/
theorem no_fresh_al (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (hB : HB r x y T t s) {l : Fin k}
    (hl : Om r t l) {c : Col} {z : P} (hf : Fresh r t l c z) : ¬ AlC c := by
  intro hal
  obtain ⟨e, S⟩ := h.selF hadm ht l hl c z hf hal
  obtain ⟨hL, m, hm, hmy, h0, h1⟩ := hB
  by_cases hml : m = l
  · rw [hml] at h0 h1; exact S.s0 s hs hL ⟨h0, h1⟩
  · exact S.s1 m hml (le_antisymm (S.top m hm) (hmy l (om_wait hl))) s hs hL ⟨h0, h1⟩

/-- One step from a quiet time with `HB` and no held aligner, if no robot starts dodging. -/
theorem hb_step (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (hq : Quiet r x y t) (hB : HB r x y T t s) (hN : NoAl r t)
    (hnm : ∀ l, colAt r (t + 1) l ∉ mvFam) : Quiet r x y (t + 1) ∧ NoAl r (t + 1) := by
  have hA1 := h.A (t := t + 1) (by omega)
  have hpf : PF r x y (t + 1) := by
    by_contra hn
    have hx1 : colAt r (t + 1) x ∈ expFam ∨ colAt r (t + 1) y ∈ expFam := by
      by_contra hn'; exact hn (not_or.1 hn')
    obtain ⟨-, hv⟩ := nd_entry_high inst r d hadm x y T t ht (fun _ a _ => h.A a)
      (fun _ a _ => h.W a) (fun u _ => h.only u) hx1 (fun g => g.elim hq.2.1 hq.2.2)
    obtain ⟨v, hv1, hv2, hv3⟩ := hv s hs
    linarith [hB.1 v hv1 hv2]
  have hc : ∀ c : Col, c ∈ movingS → c ∉ mvFam → c ∉ pivFam ∧
      (c = cEmove ∨ AlC c ∨ c = cAlign2) := by unfold AlC; decide
  have hq1 : Quiet r x y (t + 1) := by
    refine ⟨fun l hl => ?_, hpf⟩
    obtain ⟨hnp, hc3⟩ := hc _ hl (hnm l)
    rcases hc3 with g | g
    · exact ((h.W (t := t + 1) (by omega)).1 l g).elim hpf.1 hpf.2
    · obtain ⟨-, ⟨hpx, hpy, -⟩, -⟩ := hA1.2
      rcases q_cls (h.A ht) (h.W ht) hq l with ⟨hl', -⟩ | ⟨hv, -⟩ | hom
      · rcases hl' with rfl | rfl
        · exact hnp hpx
        · exact hnp hpy
      · have h1 := PhaseCertNoDead.v_stay inst r d hadm t l (by rw [hv]; decide) (t + 1) (by omega)
        have k3 : ∀ c : Col, c ∈ PhaseCertNoDead.vFam → ¬ (AlC c ∨ c = cAlign2) := by
          unfold AlC; decide
        exact k3 _ h1 g
      · have k4 : ∀ c : Col, (c = cOff ∨ c = cMid) → ¬ (AlC c ∨ c = cAlign2) := by
          unfold AlC; decide
        rcases rob_step inst r d hadm t l with ⟨-, h2, -⟩ | ⟨-, -, -, h2, -⟩ | ⟨-, c, z, hh, h2, -⟩ |
            ⟨-, _, -, -, h2, -⟩
        · rw [h2] at g; exact k4 _ hom g
        · rw [h2] at g; exact k4 _ hom g
        · rw [h2] at g
          rcases g with g | g
          · exact hN l hom c z hh g
          · obtain ⟨σ, -, O, h3, -⟩ := held_iff_looked hh
            rw [g] at h3
            exact out_om _ _ _ hom h3.symm
        · rw [h2] at g; exact k4 _ hom g
  refine ⟨hq1, fun l hl c z hh => ?_⟩
  have hl0 : Om r t l := by
    have := (frz_step h hadm ht hq hq1 l).2.1.1 (om_wait hl)
    exact q_wait hq this
  rcases rob_step inst r d hadm t l with ⟨-, -, h3, -⟩ | ⟨-, -, -, -, h3, -⟩ |
      ⟨-, _, _, -, -, -, -, -, h3⟩ | ⟨-, _, -, -, -, -, -, -, h3⟩
  · exact hN l hl0 c z ((h3 c z).1 hh)
  · exact no_fresh_al h hadm ht hs hB hl0 ((h3 c z).1 hh)
  · exact absurd hh (h3 c z)
  · exact absurd hh (h3 c z)

/-- The frozen period: from a quiet time with `HB` and no held aligner, as long as no robot dodges. -/
theorem hb_run (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) {t₁ : ℕ} (ht : T ≤ t₁)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (hq : Quiet r x y t₁) (hB : HB r x y T t₁ s) (hN : NoAl r t₁) :
    ∀ u, t₁ ≤ u → (∀ v, t₁ ≤ v → v ≤ u → ∀ l, colAt r v l ∉ mvFam) →
      ∀ v, t₁ ≤ v → v ≤ u → Quiet r x y v ∧ NoAl r v ∧ HB r x y T v s := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => intro _ v h1 h2; obtain rfl : v = t₁ := by omega
            exact ⟨hq, hN, hB⟩
  | succ u hu ih =>
    intro hnm v h1 h2
    have ih' := ih (fun w a b => hnm w a (by omega))
    rcases Nat.lt_or_eq_of_le h2 with g | rfl
    · exact ih' v h1 (by omega)
    obtain ⟨q1, q2, q3⟩ := ih' u hu le_rfl
    obtain ⟨g1, g2⟩ := hb_step h hadm (by omega) hs q1 q3 q2 (hnm _ (by omega) le_rfl)
    exact ⟨g1, g2, (frz_low (frz_step h hadm (by omega) q1 g1)).2.2 q3⟩

/-- **The corrected `pivots_hold` (certificate form), in one epoch.** -/
theorem hold_of_hb (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) {t₁ u U : ℕ}
    (ht : T ≤ t₁) {s : ℝ} (hs : s = 1 ∨ s = -1) (hq : Quiet r x y t₁) (hB : HB r x y T t₁ s)
    (hN : NoAl r t₁) (hu : t₁ ≤ u) (hep : r.EpochOn d.crashedᶜ u U) :
    ∀ t, U ≤ t → (∀ v, t₁ ≤ v → v ≤ t → ∀ l, colAt r v l ∉ mvFam) →
      Quiet r x y t ∧ colAt r t x = cPivot ∧ colAt r t y = cPivot ∧ HB r x y T t s ∧
        ∀ l, r.posAt t l = r.posAt t₁ l := by
  intro t htU hnm
  have hU := hep.1
  have hrun := hb_run h hadm ht hs hq hB hN t (by omega) hnm
  obtain ⟨q1, -, q3⟩ := hrun t (by omega) le_rfl
  have key : ∀ p, (p = x ∨ p = y) → colAt r t p = cPivot := by
    intro p hp
    obtain ⟨m, c, hm, hmc, hcU, -, -, hcc, hph⟩ := fresh_cycle hadm hep p
    obtain ⟨σ, hσ, h1, h2⟩ := compute_out hadm hcc hph
    obtain ⟨g1, -, g3⟩ := hrun m (by omega) (by omega)
    rw [look_hb h (by omega) g1 hs g3 hp hσ] at h1
    have hall : ∀ v, c + 1 ≤ v → v ≤ t → colAt r v p = cPivot := by
      intro v hv
      induction v, hv using Nat.le_induction with
      | base => intro _; exact h1
      | succ v hv ih =>
        intro hvt
        by_cases hne : colAt r (v + 1) p = colAt r v p
        · rw [hne]; exact ih (by omega)
        obtain ⟨hev, a', cf, hph'⟩ := EntryLook.el_col (r.state v) (r.adv v) (r.ev v) p hne
        obtain ⟨m', hm1, hm2, rfl⟩ := held_young (by omega) h2 hph'
        obtain ⟨σ', hσ', h1', -⟩ := compute_out hadm hev hph'
        obtain ⟨g1', -, g3'⟩ := hrun m' (by omega) (by omega)
        rw [h1', look_hb h (by omega) g1' hs g3' hp hσ']
    exact hall t (by omega) le_rfl
  exact ⟨q1, key x (Or.inl rfl), key y (Or.inr rfl), q3, fun l =>
    (frz h hadm ht t (by omega) (fun v a b => (hrun v a b).1) l).1⟩

/-- **What the third outcome of the stub `pivots_hold` forces**: if during one epoch from `t'` both
pivots show `pivot`, no colour of `movingS` appears, and at `t'` a robot waits and `FreeAt` holds,
then the *same* side has free space and a robot on its half window (`HBlock`) at `t'`. -/
theorem hold_needs_hb (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) {t' U : ℕ}
    (ht : T ≤ t') (hep : r.EpochOn d.crashedᶜ t' U)
    (hhold : ∀ t, t' ≤ t → t ≤ U →
      (∀ l, colAt r t l ∉ movingS) ∧ colAt r t x = cPivot ∧ colAt r t y = cPivot)
    (hw : ∃ w, colAt r t' w ∈ waitingCol) (hf : FreeV r t') :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ HB r x y T t' s := by
  by_contra! hn
  have hq : ∀ v, t' ≤ v → v ≤ U → Quiet r x y v := fun v a b => by
    obtain ⟨h1, h2, h3⟩ := hhold v a b
    exact ⟨h1, by rw [h2]; decide, by rw [h3]; decide⟩
  obtain ⟨e, he, hL⟩ := (freeV_iff h ht).1 hf
  -- the pivot of the free side
  have hA := h.A ht
  obtain ⟨p, hp, hpe⟩ : ∃ p, (p = x ∨ p = y) ∧ 0 < e * (r.posAt t' p 0 - cxAt r x y t') := by
    have hne := piv_ne hA
    by_contra! hn'
    have h1 := hn' x (Or.inl rfl)
    have h2 := hn' y (Or.inr rfl)
    apply hne
    unfold cxAt at h1 h2
    rcases he with rfl | rfl <;> linarith
  obtain ⟨m, c, hm, hmc, hcU, -, -, hcc, hph⟩ := fresh_cycle hadm hep p
  obtain ⟨σ, hσ, h1, -⟩ := compute_out hadm hcc hph
  have hfz := frz h hadm ht m hm (fun v a b => hq v a (by omega))
  have hcp : ∀ v, t' ≤ v → v ≤ U → colAt r v p = cPivot := by
    intro v a b
    obtain ⟨-, h2, h3⟩ := hhold v a b
    rcases hp with rfl | rfl <;> assumption
  have hcx : cxAt r x y m = cxAt r x y t' := by unfold cxAt; rw [(hfz x).1, (hfz y).1]
  obtain ⟨w, hw⟩ := hw
  rw [look_nohb h (by omega) (hq m hm (by omega))
    (fun s hs g => hn s hs ((frz_low hfz).2.1 g)) hp (hcp m hm (by omega))
    ⟨w, (hfz w).2.1.2 hw⟩ he (by rw [(hfz p).1, hcx]; exact hpe) ((frz_low hfz).1.2 hL) hσ,
    hcp (c + 1) (by omega) (by omega)] at h1
  exact absurd h1 (by decide)

/-! ### Target 2 (M1): old locked views -/

/-- **(M1a)** A pivot that shows `pivot` and holds a locked view (no free space on either side in
the snapshot) excludes free space now. -/
theorem locked_not_free (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t)
    {p : Fin k} (hp : p = x ∨ p = y) (hc : colAt r t p = cPivot) {a : PlaneAdv k}
    {cf : Fin k → P × Col} (hph : (r.state t).phase p = .looked a cf) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hlk : LockedView (flipO σ (gviewF cf p))) : ¬ FreeV r t := by
  rw [freeV_iff h ht]
  rintro ⟨e, he, hL⟩
  have hcp : (cf p) = (r.posAt t p, colAt r t p) := (si_looked r t p a cf hph).2
  rcases snap_since r T t ht p a cf hph with ⟨m, hTm, hmt, hlook, hidle, rfl, hnc⟩ | ⟨hph0, -⟩
  swap
  · -- a snapshot held since the cut outputs `pivot`
    have hc0 : (cf p).2 = cPivot := by rw [hcp]; exact hc
    have h1 := (win_cutQuiet (h.W le_rfl) p a cf hph0 σ hσ).2 hc0
    have hmem : (flipX σ (cf p).1, cPivot) ∈ flipO σ (gviewF cf p) := by
      rw [← hc0]
      exact Finset.mem_image.2 ⟨cf p, (Bridge.fb_mem_gviewF _ _ _).2 ⟨p, Or.inl rfl, rfl⟩, rfl⟩
    have h2 := PhaseCertNoDead.locked_exp _ _ hmem hlk
    unfold gRule at h1
    rw [hc0] at h1
    change (bRule (flipX σ (cf p).1) cPivot (flipO σ (gviewF cf p))).1 = cPivot at h1
    rw [h2] at h1
    exact absurd h1 (by decide)
  -- the colours on `[m, t]`
  have hkeep : ∀ v, m ≤ v → v < t → r.ev v ≠ .compute p := by
    intro v h1 h2 he'
    rcases Nat.eq_or_lt_of_le h1 with rfl | g
    · rw [hlook] at he'; cases he'
    · exact hnc v g h2 he'
  have hcol : ∀ n v, v + n = t → m ≤ v → colAt r v p = cPivot := by
    intro n
    induction n with
    | zero => intro v h1 _; rw [show v = t by omega]; exact hc
    | succ n ih =>
      intro v h1 h2
      rw [← col_keep r v p (hkeep v h2 (by omega))]
      exact ih (v + 1) (by omega) (by omega)
  have hcolp : ∀ v, m ≤ v → v ≤ t → colAt r v p = cPivot := fun v h1 h2 =>
    hcol (t - v) v (by omega) h1
  have hAm := h.A hTm
  obtain ⟨hT, -, -, hf1, hf2⟩ := hlk
  change TwoPiv (flipO σ (viewAt r m p)) at hT
  obtain ⟨hcx, hrad, hpY⟩ := vw hAm (h.only m) p hσ hT
  have hnf : ¬ FreeS (flipO σ (viewAt r m p)) (σ * e) := by
    rcases al_pm hσ he with g | g <;> rw [g]
    exacts [hf1, hf2]
  obtain ⟨z, hz, hhigh⟩ := PhaseCertNoDead.locked_high _ _ (al_pm hσ he) (by rw [hrad]; exact r7 hAm) hnf
  obtain ⟨hz1, hz2, hz3, -⟩ := Finset.mem_filter.1 hz
  obtain ⟨l, -, rfl⟩ := vw_sees p σ hz1
  rw [hcx, fl_side hσ] at hz3
  have hlm : colAt r m l = cVertex := hz2
  have hh : lpY r x T + radAt r x y m - 4 < r.posAt m l 1 := by
    have : _ < flipX σ (r.posAt m l) 1 := hhigh
    rwa [flip_apply1, hpY, hrad] at this
  -- no `emove`, no `pemove` while `p` shows `pivot`
  obtain ⟨hne, hoth⟩ : (∀ v, m ≤ v → v ≤ t → ∀ l', colAt r v l' ≠ cEmove) ∧
      ∀ v, m ≤ v → v ≤ t → ∀ q, (q = x ∨ q = y) → colAt r v q ∈ PhaseCertNoDead.stillFam := by
    have nx : cPivot ≠ cExpansion := by decide
    refine ⟨fun v h1 h2 l' hle => ?_, fun v h1 h2 q hq => ?_⟩
    · obtain ⟨c0, R0, e0, -, -, -, -, -, hem, -⟩ := (h.A (t := v) (by omega)).2.2.2.2.2.1 ((h.W (t := v) (by omega)).1 l' hle)
      have g := hem l' hle
      have hpi := hcolp v h1 h2
      rcases hp with rfl | rfl
      · rw [g.1] at hpi; exact nx hpi.symm
      · rw [g.2.1] at hpi; exact nx hpi.symm
    · by_cases hqp : q = p
      · rw [hqp, hcolp v h1 h2]; decide
      have hAv := h.A (t := v) (by omega)
      have hpq : colAt r v q ∈ pivFam := by
        obtain ⟨-, ⟨g1, g2, -⟩, -⟩ := hAv.2
        rcases hq with rfl | rfl <;> assumption
      by_cases hpe : colAt r v q = cPemove
      · exfalso
        obtain ⟨c0, R0, e0, -, -, hpc, -⟩ := hAv.2.2.2.2.2.1 (by
          rcases hq with rfl | rfl
          · exact Or.inl (by rw [hpe]; decide)
          · exact Or.inr (by rw [hpe]; decide))
        obtain ⟨ep, hep⟩ : ∃ ep, (p = x ∧ q = y ∧ ep = e0) ∨ (p = y ∧ q = x ∧ ep = -e0) := by
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          · exact absurd rfl hqp
          · exact ⟨e0, Or.inl ⟨rfl, rfl, rfl⟩⟩
          · exact ⟨-e0, Or.inr ⟨rfl, rfl, rfl⟩⟩
          · exact absurd rfl hqp
        have key := (hpc p q ep hep).2.2.2.2.2 (Or.inl (hcolp v h1 h2))
        rcases key with ⟨-, g⟩ | ⟨-, g⟩ <;> rw [hpe] at g <;> exact absurd g (by decide)
      · revert hpq hpe; generalize colAt r v q = c; revert c; decide
  have hlv : ∀ v, m ≤ v → v ≤ t → colAt r v l = cVertex := by
    intro v h1 h2
    have g1 := PhaseCertNoDead.v_stay inst r d hadm m l (by rw [hlm]; decide) v h1
    have g2 := hne v h1 h2 l
    revert g1 g2; generalize colAt r v l = c; revert c; decide
  have hpos : ∀ q, (q = x ∨ q = y) → r.posAt t q = r.posAt m q := fun q hq =>
    PhaseCertNoDead.still_const inst r d hadm q m t hmt.le fun v h1 h2 => hoth v h1 h2.le q hq
  have hposl : r.posAt t l = r.posAt m l :=
    PhaseCertNoDead.still_const inst r d hadm l m t hmt.le fun v h1 h2 => by
      rw [hlv v h1 h2.le]; decide
  have hcx' : cxAt r x y t = cxAt r x y m := by
    unfold cxAt; rw [hpos x (Or.inl rfl), hpos y (Or.inr rfl)]
  have hrd' : radAt r x y t = radAt r x y m := by
    unfold radAt; rw [hpos x (Or.inl rfl), hpos y (Or.inr rfl)]
  have := hL l (hlv t hmt.le le_rfl) (by rw [hposl, hcx']; exact hz3)
  rw [hposl, hrd'] at this
  linarith

/-! ### Expansion: the invariant along a run -/

/-- A pivot shows an expansion colour. -/
abbrev ExpT {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t : ℕ) : Prop := colAt r t x ∈ expFam ∨ colAt r t y ∈ expFam

/-- `p`, `q` are the two pivots. -/
abbrev Ord (x y p q : Fin k) : Prop := (p = x ∧ q = y) ∨ (p = y ∧ q = x)

/-- A waiting pivot colour. -/
abbrev Wt (c : Col) : Prop := c = cPivot ∨ c = cPrefree ∨ c = cFree

/-- **High arc robots**: on each side of the centre `c` a placed robot is less than `4` below the top
of the circle of radius `R`. -/
def High {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x : Fin k) (T t : ℕ)
    (c R : ℝ) : Prop :=
  ∀ e : ℝ, (e = 1 ∨ e = -1) → ∃ v, colAt r t v ∈ PhaseCertNoDead.vFam ∧
    0 < e * (r.posAt t v 0 - c) ∧ lpY r x T + R < r.posAt t v 1 + 4

/-- The expansion step context at time `t` from the certificate: given `h : Cert r x y T`, admission `hadm` and `ht : T ≤ t`, the bundle `PhaseCertArrExp.StepCtx r x y T t` holds — `T ≤ t`, `HypAt` at every time in `[T, t]`, `NextAt` at `t + 1`, `Entrants r {x, y} (t + 1)`, and `Aux` at every time in `[T, t]`. It is assembled from `Cert.A` and `Cert.W` on the window, `Cert`'s `Inv` and `Entrants` clauses, and the `Aux` invariant propagated from `T` by `aux_init`/`aux_step`. -/
theorem Cert.ctx (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t) :
    PhaseCertArrExp.StepCtx r x y T t := by
  have hx : ∀ u, T ≤ u → ∀ v, T ≤ v → v ≤ u → PhaseCertArrExp.Aux r x y T v := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base =>
      intro v h1 h2
      obtain rfl : v = T := by omega
      exact PhaseCertArrExp.aux_init inst r d hadm x y v (h.A le_rfl).1
    | succ u hu ih =>
      intro v h1 h2
      rcases Nat.lt_or_eq_of_le h2 with g | rfl
      · exact ih v h1 (by omega)
      · obtain ⟨-, hP, hR, hD, -⟩ := (h.A (t := u + 1) (by omega)).2
        exact PhaseCertArrExp.aux_step inst r d hadm x y T u
          ⟨hu, fun w a _ => ⟨h.A a, h.W a, h.1 w⟩, ⟨hP, hR, hD, h.1 _⟩, h.2.1 _, ih⟩
  obtain ⟨-, hP, hR, hD, -⟩ := (h.A (t := t + 1) (by omega)).2
  exact ⟨ht, fun w a _ => ⟨h.A a, h.W a, h.1 w⟩, ⟨hP, hR, hD, h.1 _⟩, h.2.1 _, hx t ht⟩

/-- One step of one robot, at the level of colours. -/
theorem src (hadm : RunAdmitted bhagatProg inst r d) (v : ℕ) (l : Fin k) :
    colAt r (v + 1) l = colAt r v l ∨ (r.ev v = .compute l ∧ r.posAt (v + 1) l = r.posAt v l ∧
      ∃ (p : P) (O : Finset (P × Col)), colAt r (v + 1) l = (bRule p (colAt r v l) O).1) := by
  rcases PhaseCertArrExp.rstep inst r d hadm v l with ⟨-, h, -⟩ | ⟨-, -, -, h, -⟩ |
    ⟨he, a, cf, -, hp, -, hcl, σ, -, hcn, -⟩ | ⟨-, -, -, -, -, h, -⟩ | ⟨-, -, -, -, h, -⟩
  · exact Or.inl h
  · exact Or.inl h
  · refine Or.inr ⟨he, hp, flipX σ (cf l).1, flipO σ (gviewF cf l), ?_⟩
    rw [hcn, ← hcl]; rfl
  · exact Or.inl h
  · exact Or.inl h

/-- Both pivots on the old circle: the centre and the radius of the expansion are the present ones. -/
theorem exp_R {c R e : ℝ} (hX : PhaseCertArrExp.AuxW r x y T t c R e)
    (h1 : ∀ p q, Ord x y p q → colAt r t p = cExpansion ∨ (Wt (colAt r t p) ∧ colAt r t q = cExpansion)) :
    cxAt r x y t = c ∧ radAt r x y t = R := by
  obtain ⟨⟨hR, he, hP, -⟩, -⟩ := hX
  have key : ∀ p q ep, ((p = x ∧ q = y ∧ ep = e) ∨ (p = y ∧ q = x ∧ ep = -e)) →
      ep * (r.posAt t p 0 - c) = R := by
    intro p q ep hs
    obtain ⟨-, -, a1, -, -, a2⟩ := hP p q ep hs
    rcases h1 p q (PhaseCertArrExp.sel_pair hs) with g | ⟨g, g'⟩
    · exact (a1 g).1
    · rcases a2 g with ⟨g1, -⟩ | ⟨-, g1⟩
      · exact g1
      · rw [g'] at g1; exact absurd g1 (by decide)
  exact PhaseCertArrExp.hp_mid he (by linarith) (key x y e (Or.inl ⟨rfl, rfl, rfl⟩))
    (key y x (-e) (Or.inr ⟨rfl, rfl, rfl⟩))

/-- A colour in `pivFam` is either a waiting pivot colour, `Wt c` (`cPivot`, `cPrefree` or `cFree`), or an expansion colour, `c ∈ expFam`. -/
theorem pf_or {c : Col} (h : c ∈ pivFam) : Wt c ∨ c ∈ expFam := by revert h; revert c; decide

/-- Under `h : Cert r x y T`, at any `t` with `ht : T ≤ t` each pivot `p` (`hp : p = x ∨ p = y`) shows a pivot-family colour: `colAt r t p ∈ pivFam`, from the pivot clause of `ArrInvW` via `Cert.A`. -/
theorem Cert.pv (h : Cert r x y T) (ht : T ≤ t) {p : Fin k} (hp : p = x ∨ p = y) :
    colAt r t p ∈ pivFam := by
  obtain ⟨-, ⟨h1, h2, -⟩, -⟩ := (h.A ht).2
  rcases hp with rfl | rfl <;> assumption

/-- The two pivots of a certificate are distinct: `x ≠ y`, from `ArrInvW` at the first ready time `T` via `Cert.A`. -/
theorem Cert.ne (h : Cert r x y T) : x ≠ y := (h.A le_rfl).1.1.1

/-- The first component of an ordered pivot pair is one of the pivots: from `h : Ord x y p q`, `p = x ∨ p = y`. -/
theorem Ord.pl {p q : Fin k} (h : Ord x y p q) : p = x ∨ p = y := h.imp And.left And.left
/-- The second component of an ordered pivot pair is one of the pivots: from `h : Ord x y p q`, `q = x ∨ q = y`. -/
theorem Ord.pr {p q : Fin k} (h : Ord x y p q) : q = x ∨ q = y := h.elim (fun g => Or.inr g.2) (fun g => Or.inl g.2)
/-- `Ord` is symmetric in its two pivot arguments: from `h : Ord x y p q`, the swapped pair also satisfies `Ord x y q p`. -/
theorem Ord.s {p q : Fin k} (h : Ord x y p q) : Ord x y q p :=
  h.elim (fun g => Or.inr ⟨g.2, g.1⟩) (fun g => Or.inl ⟨g.2, g.1⟩)
/-- An ordered pair of distinct pivots has distinct components: from `h : Ord x y p q` and `hxy : x ≠ y`, `p ≠ q`, since `{p, q} = {x, y}`. -/
theorem Ord.ne {p q : Fin k} (h : Ord x y p q) (hxy : x ≠ y) : p ≠ q := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hxy, hxy.symm]
/-- Every pivot has a partner: from `hp : p = x ∨ p = y` there is a `q` with `Ord x y p q`, namely the other pivot. -/
theorem Ord.ex {p : Fin k} (hp : p = x ∨ p = y) : ∃ q, Ord x y p q :=
  hp.elim (fun g => ⟨y, Or.inl ⟨g, rfl⟩⟩) (fun g => ⟨x, Or.inr ⟨g, rfl⟩⟩)
/-- Pick the side sign for an ordered pivot pair: from `h : Ord x y p q` and a sign `e`, there is `ep` with either `p = x ∧ q = y ∧ ep = e` or `p = y ∧ q = x ∧ ep = -e` — `e` in the `(x, y)` order, `-e` in the swapped order. -/
theorem Ord.sel {p q : Fin k} (h : Ord x y p q) (e : ℝ) :
    ∃ ep, (p = x ∧ q = y ∧ ep = e) ∨ (p = y ∧ q = x ∧ ep = -e) :=
  h.elim (fun g => ⟨e, Or.inl ⟨g.1, g.2, rfl⟩⟩) (fun g => ⟨-e, Or.inr ⟨g.1, g.2, rfl⟩⟩)
/-- If the first pivot of an ordered pair shows an expansion colour, an expansion has started: from `h : Ord x y p q` and `hc : colAt r t p ∈ expFam`, `ExpT r x y t` (either `colAt r t x ∈ expFam` or `colAt r t y ∈ expFam`). -/
theorem ExpT.of {p q : Fin k} (h : Ord x y p q) (hc : colAt r t p ∈ expFam) : ExpT r x y t := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [Or.inl hc, Or.inr hc]

/-- The high arc robots at the entry of an expansion. -/
theorem high_entry (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t)
    (hn : ¬ ExpT r x y t) (hx : ExpT r x y (t + 1)) {c R e : ℝ}
    (hX : PhaseCertArrExp.AuxW r x y T (t + 1) c R e) : High r x T (t + 1) c R := by
  obtain ⟨⟨p0, hev⟩, hv⟩ := nd_entry_high inst r d hadm x y T t ht (fun _ a _ => h.A a)
    (fun _ a _ => h.W a) (fun u _ => h.only u) hx hn
  have hpos : ∀ l, r.posAt (t + 1) l = r.posAt t l := by
    intro l
    rcases PhaseCertArrExp.rstep inst r d hadm t l with ⟨g, -⟩ | ⟨g, -⟩ | ⟨-, _, _, -, g, -⟩ |
      ⟨_, _, g, -⟩ | ⟨_, g, -⟩
    · exact g
    · rw [hev] at g; cases g
    · exact g
    · rw [hev] at g; cases g
    · rw [hev] at g; cases g
  have hw : ∀ p, (p = x ∨ p = y) → Wt (colAt r t p) := fun p hp =>
    (pf_or (h.pv ht hp)).resolve_right fun g => hn (by
      rcases hp with rfl | rfl
      exacts [Or.inl g, Or.inr g])
  have k0 : ∀ c : Col, Wt c → c ∉ expFam := by unfold Wt; decide
  have hone : ∀ p q, Ord x y p q → colAt r (t + 1) p ∈ expFam →
      colAt r (t + 1) p = cExpansion ∧ Wt (colAt r (t + 1) q) := by
    intro p q ho hp
    have k1 : ∀ c : Col, c ∈ expFam → c = cExpansion ∨ c = cPemove ∨ c = cExpanded := by decide
    have k2 : ∀ c : Col, Wt c → c ≠ cExpansion ∧ c ≠ cPemove ∧ c ≠ cExpanded := by unfold Wt; decide
    obtain ⟨w1, w2, w3⟩ := k2 _ (hw p ho.pl)
    rcases src hadm t p with g | ⟨g, -, u, O, g'⟩
    · rw [g] at hp; exact absurd hp (k0 _ (hw p ho.pl))
    · refine ⟨?_, ?_⟩
      · rcases k1 _ hp with e' | e' | e'
        · exact e'
        · rw [g'] at e'; exact absurd (PhaseCertArrExp.ra_pemove_src _ _ _ e') w1
        · rw [g'] at e'
          exact ((PhaseCertArrExp.ra_expanded_src _ _ _ e').elim w2 w3).elim
      · rcases src hadm t q with g2 | ⟨g2, -⟩
        · rw [g2]; exact hw q ho.pr
        · rw [g] at g2; injection g2 with g2
          exact absurd g2 (ho.ne h.ne)
  have hcR := exp_R hX (by
    rcases hx with g | g
    · obtain ⟨g1, g2⟩ := hone x y (Or.inl ⟨rfl, rfl⟩) g
      rintro p q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [Or.inl g1, Or.inr ⟨g2, g1⟩]
    · obtain ⟨g1, g2⟩ := hone y x (Or.inr ⟨rfl, rfl⟩) g
      rintro p q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [Or.inr ⟨g2, g1⟩, Or.inl g1])
  have e1 : cxAt r x y t = c := by rw [← hcR.1]; unfold cxAt; rw [hpos, hpos]
  have e2 : radAt r x y t = R := by rw [← hcR.2]; unfold radAt; rw [hpos, hpos]
  intro s hs
  obtain ⟨v, v1, v2, v3⟩ := hv s hs
  refine ⟨v, PhaseCertNoDead.v_stay inst r d hadm t v (by rw [v1]; decide) _ (by omega), ?_, ?_⟩
  · rw [hpos, ← e1]; exact v2
  · rw [hpos, ← e2]; exact v3

/-- The high arc robots stay high and on their side during an expansion. -/
theorem high_keep (hadm : RunAdmitted bhagatProg inst r d) {c R e : ℝ}
    (hK : PhaseCertArrExp.KCtx r x y T t c R e) (hH : High r x T t c R) : High r x T (t + 1) c R := by
  obtain ⟨-, ⟨⟨-, -, -, -, -, hem, -⟩, -, -, hX3, -⟩, -, -⟩ := hK
  intro s hs
  obtain ⟨v, v1, v2, v3⟩ := hH s hs
  refine ⟨v, PhaseCertNoDead.v_stay inst r d hadm t v v1 _ (by omega), ?_⟩
  have kv : ∀ c : Col, c ∈ PhaseCertNoDead.vFam → c = cVertex ∨ c = cEmove := by decide
  rcases kv _ v1 with hc | hc
  · rw [PhaseCertNoDead.still_pos r t v fun z hz =>
      PhaseCertNoDead.still_pending inst r d hadm t v z (by rw [hc]; decide) hz]
    exact ⟨v2, v3⟩
  · have hz : ∀ z : P, (r.state t).phase v = .moving z → ∀ w ∈ segment ℝ (r.posAt t v) z,
        0 < s * (w 0 - c) ∧ w 1 = r.posAt t v 1 := by
      intro z hz w hw
      obtain ⟨-, -, -, -, hm, -⟩ := hem v hc
      obtain ⟨hz1, -⟩ := hm z hz
      obtain ⟨el, hel, h1, h2⟩ := hX3 v hc z hz
      obtain ⟨τ, τ0, τ1, hτ⟩ := PhaseCertArrExp.seg_coord hw
      have hse : s = el := by
        rcases hs with rfl | rfl <;> rcases hel with rfl | rfl <;> first | rfl | (exfalso; linarith)
      subst hse
      rw [hτ 0, hτ 1, hz1]
      exact ⟨by nlinarith, by ring⟩
    rcases PhaseCertArrExp.rstep inst r d hadm t v with ⟨g, -⟩ | ⟨-, -, g, -⟩ | ⟨-, _, _, -, g, -⟩ |
      ⟨z, _, -, g1, g2, -⟩ | ⟨z, -, g1, g2, -⟩
    · rw [g]; exact ⟨v2, v3⟩
    · rw [g]; exact ⟨v2, v3⟩
    · rw [g]; exact ⟨v2, v3⟩
    · obtain ⟨a1, a2⟩ := hz z g1 _ g2; rw [a2]; exact ⟨a1, v3⟩
    · obtain ⟨a1, a2⟩ := hz z g1 z (right_mem_segment ℝ _ _); rw [g2, a2]; exact ⟨a1, v3⟩

/-- **The expansion invariant with high arc robots at every time.** -/
theorem high_all (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) :
    ∀ t, T ≤ t → ExpT r x y t → ∃ c R e, PhaseCertArrExp.AuxW r x y T t c R e ∧ High r x T t c R := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro hx
    obtain ⟨⟨-, h1, h2, -⟩, -⟩ := (h.A le_rfl).1
    rcases hx with g | g
    · rw [h1] at g; exact absurd g (by decide)
    · rw [h2] at g; exact absurd g (by decide)
  | succ t ht ih =>
    intro hx
    by_cases hn : ExpT r x y t
    · obtain ⟨c, R, e, hX, hH⟩ := ih hn
      have hK : PhaseCertArrExp.KCtx r x y T t c R e := ⟨h.ctx hadm ht, hX, hn, hx⟩
      exact ⟨c, R, e, PhaseCertArrExp.exp_keep inst r d hadm x y T t c R e hK, high_keep hadm hK hH⟩
    · obtain ⟨c, R, e, hX⟩ := PhaseCertArrExp.exp_entry inst r d hadm x y T t (h.ctx hadm ht) hn hx
      exact ⟨c, R, e, hX, high_entry h hadm ht hn hx hX⟩

/-- **(M1b), corrected**: while a pivot shows `expansion`, no pivot has started to move (no
`pivot moving`, no `expanded`) and no robot shows `expand moving`, `FreeAt` is false. -/
theorem exp_not_free (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t)
    (hx : colAt r t x = cExpansion ∨ colAt r t y = cExpansion)
    (hn : ∀ p, (p = x ∨ p = y) → colAt r t p ≠ cPemove ∧ colAt r t p ≠ cExpanded)
    (hem : ∀ l, colAt r t l ≠ cEmove) : ¬ FreeV r t := by
  have k1 : ∀ c : Col, c ∈ pivFam → c ≠ cPemove ∧ c ≠ cExpanded → c = cExpansion ∨ Wt c := by
    unfold Wt; decide
  have hc : ∀ p, (p = x ∨ p = y) → colAt r t p = cExpansion ∨ Wt (colAt r t p) := fun p hp =>
    k1 _ (h.pv ht hp) (hn p hp)
  obtain ⟨c, R, e, hX, hH⟩ := high_all h hadm t ht (by
    rcases hx with g | g
    · exact Or.inl (by rw [g]; decide)
    · exact Or.inr (by rw [g]; decide))
  obtain ⟨hcx, hrd⟩ := exp_R hX (by
    have k2 : ¬ Wt cExpansion := by unfold Wt; decide
    rintro p q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rcases hc p (Or.inl rfl) with g | g
      · exact Or.inl g
      · exact Or.inr ⟨g, hx.resolve_left fun g' => k2 (g' ▸ g)⟩
    · rcases hc p (Or.inr rfl) with g | g
      · exact Or.inl g
      · exact Or.inr ⟨g, hx.resolve_right fun g' => k2 (g' ▸ g)⟩)
  rw [freeV_iff h ht]
  rintro ⟨s, hs, hL⟩
  obtain ⟨v, v1, v2, v3⟩ := hH s hs
  have hv : colAt r t v = cVertex := by
    have := hem v; revert v1 this; generalize colAt r t v = c; revert c; decide
  have := hL v hv (by rw [hcx]; exact v2)
  rw [hrd] at this; linarith

/-- **(M1b) as first stated fails while the arc robots move**: `FreeS` counts `vertex` robots only,
so if every arc robot of a side shows `expand moving`, `FreeAt` holds, also during an expansion. -/
theorem free_of_emove (h : Cert r x y T) (ht : T ≤ t) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hv : ∀ v, 0 < e * (r.posAt t v 0 - cxAt r x y t) → colAt r t v ≠ cVertex) : FreeV r t :=
  (freeV_iff h ht).2 ⟨e, he, fun v h1 h2 => absurd h1 (hv v h2)⟩

/-! ### Sight during an expansion -/

/-- The shifted chord of `Final.inner_chord_clear` also misses the discs centred *outside* the
circle. -/
theorem outer_chord_clear {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b e : V) (R θ : ℝ) (hR : 1 < R) (ha : ‖a‖ = R) (hb : ‖b‖ = R) (he : R ≤ ‖e‖) (hab : a ≠ b)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hae : 2 ≤ ‖a - e‖) (hbe : 2 ≤ ‖b - e‖) :
    1 < ‖(1 - R⁻¹) • ((1 - θ) • a + θ • b) - e‖ := by
  have hR0 : 0 < R := by linarith
  set α := 1 - R⁻¹ with hα
  have hαR : α * R = R - 1 := by rw [hα]; field_simp
  have hα0 : 0 < α := by
    have : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
    rw [hα]; linarith
  set w := (1 - θ) • a + θ • b with hw
  by_cases hend : θ = 0 ∨ θ = 1
  · -- an end of the chord
    obtain ⟨u, hu, huR, hue⟩ : ∃ u : V, w = u ∧ ‖u‖ = R ∧ 2 ≤ ‖u - e‖ := by
      rcases hend with rfl | rfl
      · exact ⟨a, by rw [hw]; simp, ha, hae⟩
      · exact ⟨b, by rw [hw]; simp, hb, hbe⟩
    rw [hu]
    have h1 := norm_sub_sq_real u e
    have h2 := norm_sub_sq_real (α • u) e
    rw [norm_smul, Real.norm_of_nonneg hα0.le, real_inner_smul_left, huR, hαR] at h2
    rw [huR] at h1
    have h3 : (4 : ℝ) ≤ ‖u - e‖ ^ 2 := by nlinarith
    have hα1 : α < 1 := by rw [hα]; have := inv_pos.2 hR0; linarith
    have h4 : R ^ 2 ≤ ‖e‖ ^ 2 := by nlinarith [norm_nonneg e]
    have h5 : 1 < ‖α • u - e‖ ^ 2 := by
      rw [h2]
      have h6 : 2 * (inner ℝ u e) ≤ R ^ 2 + ‖e‖ ^ 2 - 4 := by linarith
      have h7 := mul_le_mul_of_nonneg_left h6 hα0.le
      have h8 := mul_le_mul_of_nonneg_left h4 (by linarith : (0:ℝ) ≤ 1 - α)
      have h9 : α * R ^ 2 = (R - 1) * R := by rw [← hαR]; ring
      nlinarith
    nlinarith [norm_nonneg (α • u - e)]
  · push Not at hend
    have hθ0' : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hend.1)
    have hθ1' : θ < 1 := lt_of_le_of_ne hθ1 hend.2
    have hwR : ‖w‖ < R := by
      have h1 : ‖w‖ ^ 2 = R ^ 2 - θ * (1 - θ) * ‖a - b‖ ^ 2 := by
        have e1 := norm_sub_sq_real a b
        have e2 := norm_add_sq_real ((1 - θ) • a) (θ • b)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ0, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - θ),
          real_inner_smul_left, real_inner_smul_right, ha, hb] at e2
        rw [ha, hb] at e1
        rw [hw, e2, e1]; ring
      have h2 : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
      have h3 : 0 < θ * (1 - θ) * ‖a - b‖ ^ 2 := by
        have := mul_pos hθ0' (by linarith : 0 < 1 - θ)
        positivity
      nlinarith [norm_nonneg w]
    have h1 := norm_sub_norm_le e (α • w)
    rw [norm_smul, Real.norm_of_nonneg hα0.le, norm_sub_rev] at h1
    nlinarith

/-- `PrefreeInv.chord_sees` with obstacles *outside* the circle. -/
theorem outer_sees {n : ℕ} (c : Fin n → P) (O : P) (R : ℝ)
    (hfat : ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) (i j : Fin n) (hij : i ≠ j) (hR : 1 < R)
    (hi : dist (c i) O = R ∧ O 1 ≤ c i 1) (hj : dist (c j) O = R ∧ O 1 ≤ c j 1)
    (ho : ∀ l, l ≠ i → l ≠ j → R ≤ dist (c l) O ∨ c l 1 + 2 < O 1) : SeesFatBoundary c i j := by
  have hR0 : 0 < R := by linarith
  have hR' : ∀ m, dist (c m) O = R → ‖c m - O‖ = R := fun m h => by rw [← dist_eq_norm]; exact h
  have hd : ∀ m m', m ≠ m' → 2 ≤ ‖(c m - O) - (c m' - O)‖ := fun m m' h => by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]; exact hfat m m' h
  have hsph : ∀ m, dist (c m) O = R → c m + R⁻¹ • (O - c m) ∈ Metric.sphere (c m) 1 := fun m h => by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hR0.le), ← dist_eq_norm, dist_comm O (c m), h,
      inv_mul_cancel₀ hR0.ne']
  refine ⟨_, hsph i hi.1, _, hsph j hj.1, ?_⟩
  intro l hli hlj
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, hxl⟩
  rw [segment_eq_image] at hx
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hx
  rw [Metric.mem_closedBall] at hxl
  rcases ho l hli hlj with hl | hl
  · rw [dist_eq_norm] at hxl
    have hne : c i - O ≠ c j - O := by
      intro g
      have := hfat i j hij
      rw [sub_left_injective g, dist_self] at this; linarith
    have key := outer_chord_clear (c i - O) (c j - O) (c l - O) R θ hR (hR' i hi.1)
      (hR' j hj.1) (by rw [← dist_eq_norm]; exact hl) hne hθ0 hθ1 (hd i l (Ne.symm hli))
      (hd j l (Ne.symm hlj))
    have hid : (1 - θ) • (c i + R⁻¹ • (O - c i)) + θ • (c j + R⁻¹ • (O - c j)) - c l =
        (1 - R⁻¹) • ((1 - θ) • (c i - O) + θ • (c j - O)) - (c l - O) := by module
    rw [hid] at hxl
    linarith
  · have h1 := (pc_vertical hxl).1
    have h2 : ((1 - θ) • (c i + R⁻¹ • (O - c i)) + θ • (c j + R⁻¹ • (O - c j)) : P) 1 =
        O 1 + (1 - R⁻¹) * ((1 - θ) * (c i 1 - O 1) + θ * (c j 1 - O 1)) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    have h3 : 0 ≤ 1 - R⁻¹ := by
      have := inv_le_one_of_one_le₀ hR.le; linarith
    have h4 : 0 ≤ (1 - R⁻¹) * ((1 - θ) * (c i 1 - O 1) + θ * (c j 1 - O 1)) :=
      mul_nonneg h3 (add_nonneg (mul_nonneg (by linarith) (by linarith [hi.2]))
        (mul_nonneg hθ0 (by linarith [hj.2])))
    dsimp only at h1
    rw [h2] at h1
    linarith

/-- During an expansion: a pivot, a placed robot at least `3` above `L_p`, or `off`/`mid`. -/
theorem exp_cls (h : Cert r x y T) (ht : T ≤ t) (hx : ExpT r x y t) (l : Fin k) :
    (l = x ∨ l = y) ∨ (colAt r t l ∈ PhaseCertNoDead.vFam ∧ lpY r x T + 3 ≤ r.posAt t l 1) ∨
      Om r t l := by
  by_cases hl : l = x ∨ l = y
  · exact Or.inl hl
  right
  push Not at hl
  obtain ⟨-, -, ⟨hrf, -⟩, hD, -⟩ := (h.A ht).2
  have hnd : colAt r t l ∉ dodgeFam := by
    intro g
    obtain ⟨ha, hb⟩ := hD.2.2.2.2.2.2.2 ⟨l, g⟩
    have k0 : ∀ c : Col, Wt c → c ∉ expFam := by unfold Wt; decide
    exact hx.elim (k0 _ ha) (k0 _ hb)
  have k1 : ∀ c : Col, c ∈ restFam → c ∉ dodgeFam →
      c ∈ PhaseCertNoDead.vFam ∨ (c = cOff ∨ c = cMid) := by decide
  rcases k1 _ (hrf l hl.1 hl.2) hnd with g | g
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hVH⟩ := h.W ht
    exact Or.inl ⟨g, (hVH.1 l g).1⟩
  · exact Or.inr g

theorem vw_psight {i : Fin k} (σ : ℝ)
    (hs : ∀ q, (q = x ∨ q = y) → q = i ∨ SeesFatBoundary (r.posAt t) i q) :
    PSight r x y t σ (flipO σ (viewAt r t i)) :=
  ⟨fun z hz => by obtain ⟨j, -, g⟩ := vw_sees i σ hz; exact ⟨j, g⟩,
    fun q hq => mem_vw i q σ (hs q hq)⟩

/-- **The pivots see one another during an expansion**, along `L_p`. -/
theorem pq_sight (h : Cert r x y T) (ht : T ≤ t) (hx : ExpT r x y t) {p : Fin k}
    (hp : p = x ∨ p = y) (σ : ℝ) : PSight r x y t σ (flipO σ (viewAt r t p)) := by
  have hA := h.A ht
  obtain ⟨-, ⟨-, -, hyx, hyy, -⟩, -⟩ := id hA.2
  have hpos1 : ∀ q, q = x ∨ q = y → r.posAt t q 1 = lpY r x T := by
    rintro q (rfl | rfl) <;> assumption
  refine vw_psight σ fun q hq => ?_
  by_cases hqp : q = p
  · exact Or.inl hqp
  refine Or.inr (seesFatBoundary_of_openSegment (sep_of_inv r t (h.1 t) p q (Ne.symm hqp)) ?_)
  intro l hlp hlq
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro w ⟨hw, hwl⟩
  obtain ⟨τ, -, -, hτ⟩ := PhaseCertArrExp.seg_coord (openSegment_subset_segment ℝ _ _ hw)
  have hw1 : w 1 = lpY r x T := by rw [hτ 1, hpos1 p hp, hpos1 q hq]; ring
  rw [Metric.mem_closedBall] at hwl
  have hv := pc_vertical hwl
  rcases exp_cls h ht hx l with g | ⟨-, g⟩ | g
  · rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases g with rfl | rfl <;>
      first | exact hlp rfl | exact hlq rfl | exact hqp rfl
  · linarith [hv.1, hv.2]
  · linarith [hv.1, hv.2, wait5 hA (om_wait g)]

/-- **An arc robot on the old circle sees both pivots** while the other arc robots are on their way
outward and both pivots are on the old circle. -/
theorem arc_sight (h : Cert r x y T) (ht : T ≤ t) (hx : ExpT r x y t) {c R e : ℝ}
    (hX : PhaseCertArrExp.AuxW r x y T t c R e) (hcx : cxAt r x y t = c) (hrd : radAt r x y t = R)
    {l : Fin k} (hl : colAt r t l = cVertex)
    (hd : dist (r.posAt t l) !₂[c, lpY r x T] = R) (σ : ℝ) :
    PSight r x y t σ (flipO σ (viewAt r t l)) := by
  have hA := h.A ht
  obtain ⟨⟨hR, -, -, hV, -, hem, -⟩, -⟩ := hX
  obtain ⟨-, ⟨hpx, hpy, hyx, hyy, -⟩, -⟩ := id hA.2
  have hpos1 : ∀ q, q = x ∨ q = y → r.posAt t q 1 = lpY r x T := by
    rintro q (rfl | rfl) <;> assumption
  have hpd : ∀ q, q = x ∨ q = y → dist (r.posAt t q) !₂[c, lpY r x T] = R := by
    intro q hq
    have hsq := pc_dist_sq (r.posAt t q) !₂[c, lpY r x T]
    have h2 : (r.posAt t q 0 - c) ^ 2 = R ^ 2 := by
      rw [← hcx, ← hrd]
      unfold cxAt radAt; rw [div_pow, sq_abs]; rcases hq with rfl | rfl <;> ring
    rw [al_v0, al_v1, hpos1 q hq, h2] at hsq
    have h3 : (0 : ℝ) ≤ dist (r.posAt t q) !₂[c, lpY r x T] := dist_nonneg
    nlinarith
  refine vw_psight σ fun q hq => ?_
  have hlq : l ≠ q := by
    rintro rfl
    have : colAt r t l ∈ pivFam := by rcases hq with rfl | rfl <;> assumption
    rw [hl] at this; exact absurd this (by decide)
  refine Or.inr (outer_sees (r.posAt t) !₂[c, lpY r x T] R (sep_of_inv r t (h.1 t)) l q hlq
    (by linarith) ⟨hd, ?_⟩ ⟨hpd q hq, by rw [al_v1, hpos1 q hq]⟩ fun j _ _ => ?_)
  · rw [al_v1]
    obtain ⟨-, -, ⟨-, -, h3, -⟩, -⟩ := hA.2
    exact h3 l (by rw [hl]; decide)
  · rcases exp_cls h ht hx j with g | ⟨g, -⟩ | g
    · exact Or.inl (hpd j g).ge
    · left
      have kv : ∀ c : Col, c ∈ PhaseCertNoDead.vFam → c = cVertex ∨ c = cEmove := by decide
      rcases kv _ g with g | g
      · rcases hV j g with g' | g' <;> rw [g']; linarith
      · exact (hem j g).2.2.1
    · right; rw [al_v1]; linarith [wait5 hA (om_wait g)]

/-! ### Target 3 (M2): the expansion ends -/

/-- An expansion lasting on `[s, U]`, with fixed centre, radius and orientation. -/
structure ER {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (T : ℕ) (c R e : ℝ) (s U : ℕ) : Prop where
  le : T ≤ s
  ex : ∀ v, s ≤ v → v ≤ U → ExpT r x y v
  aux : ∀ v, s ≤ v → v ≤ U → PhaseCertArrExp.AuxW r x y T v c R e
  high : ∀ v, s ≤ v → v ≤ U → High r x T v c R

theorem er_of (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) {s U : ℕ} (hs : T ≤ s)
    (hsU : s ≤ U) (hx : ∀ v, s ≤ v → v ≤ U → ExpT r x y v) : ∃ c R e, ER r x y T c R e s U := by
  obtain ⟨c, R, e, hX, hH⟩ := high_all h hadm s hs (hx s le_rfl hsU)
  have key : ∀ v, s ≤ v → v ≤ U → PhaseCertArrExp.AuxW r x y T v c R e ∧ High r x T v c R := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => intro _; exact ⟨hX, hH⟩
    | succ v hv ih =>
      intro hvU
      obtain ⟨g1, g2⟩ := ih (by omega)
      have hK : PhaseCertArrExp.KCtx r x y T v c R e :=
        ⟨h.ctx hadm (by omega), g1, hx v hv (by omega), hx (v + 1) (by omega) hvU⟩
      exact ⟨PhaseCertArrExp.exp_keep inst r d hadm x y T v c R e hK, high_keep hadm hK g2⟩
  exact ⟨c, R, e, hs, hx, fun v a b => (key v a b).1, fun v a b => (key v a b).2⟩

variable {c R e : ℝ} {s U : ℕ}

theorem ER.K (E : ER r x y T c R e s U) (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d)
    {v : ℕ} (h1 : s ≤ v) (h2 : v + 1 ≤ U) : PhaseCertArrExp.KCtx r x y T v c R e :=
  ⟨h.ctx hadm (E.le.trans h1), E.aux v h1 (by omega), E.ex v h1 (by omega), E.ex _ (by omega) h2⟩

/-- The data of one pivot during an expansion. -/
theorem ER.pd (E : ER r x y T c R e s U) {v : ℕ} (h1 : s ≤ v) (h2 : v ≤ U) {p q : Fin k}
    (ho : Ord x y p q) : ∃ ep : ℝ, (∀ w, s ≤ w → w ≤ U →
      (colAt r w p = cExpansion → ep * (r.posAt w p 0 - c) = R) ∧
      (colAt r w p = cExpanded → ep * (r.posAt w p 0 - c) = 2 * R) ∧
      (Wt (colAt r w p) → (ep * (r.posAt w p 0 - c) = R ∧ colAt r w q = cExpansion) ∨
        (ep * (r.posAt w p 0 - c) = 2 * R ∧ colAt r w q = cExpanded))) ∧ 7 ≤ R := by
  obtain ⟨ep, hep⟩ := ho.sel e
  refine ⟨ep, fun w a b => ?_, (E.aux v h1 h2).1.1⟩
  obtain ⟨-, -, a1, -, a3, a4⟩ := (E.aux w a b).1.2.2.1 p q ep hep
  exact ⟨fun g => (a1 g).1, a3, a4⟩

/-- One pivot waits on the old circle, the other shows `expansion`. -/
def W0 {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (p q : Fin k) (v : ℕ) :
    Prop := Wt (colAt r v p) ∧ colAt r v q = cExpansion

/-- Every placed robot is a `vertex` on the doubled circle. -/
def D2 {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x : Fin k) (T : ℕ)
    (c R : ℝ) (v : ℕ) : Prop :=
  ∀ l, colAt r v l ∈ PhaseCertNoDead.vFam →
    colAt r v l = cVertex ∧ dist (r.posAt v l) !₂[c, lpY r x T] = 2 * R

theorem w0_back (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d)
    (E : ER r x y T c R e s U) {v : ℕ} (h1 : s ≤ v) (h2 : v + 1 ≤ U) {p q : Fin k}
    (ho : Ord x y p q) (hw : W0 r p q (v + 1)) : W0 r p q v := by
  obtain ⟨hp, hq⟩ := hw
  have hpq := ho.ne h.ne
  have k0 : ∀ c : Col, Wt c → c ∉ expFam := by unfold Wt; decide
  have hTv : T ≤ v := E.le.trans h1
  have hqv : colAt r v q = cExpansion := by
    rcases src hadm v q with g | ⟨g, -, u, O, g'⟩
    · rw [← g]; exact hq
    · rw [g'] at hq
      rcases PhaseCertArrExp.ra_exp_src _ _ _ hq with g2 | g2
      · exact g2
      · exfalso
        have hpv : Wt (colAt r v p) := by
          rcases src hadm v p with g3 | ⟨g3, -⟩
          · rw [← g3]; exact hp
          · rw [g] at g3; injection g3 with g3; exact absurd g3.symm hpq
        have := E.ex v h1 (by omega)
        rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact this.elim (k0 _ hpv) (by rw [g2]; decide)
        · exact this.elim (by rw [g2]; decide) (k0 _ hpv)
  refine ⟨?_, hqv⟩
  rcases src hadm v p with g | ⟨g, gp, u, O, g'⟩
  · rw [← g]; exact hp
  · rw [g'] at hp
    rcases PhaseCertArrExp.ra_pf_src _ _ _ hp (h.pv hTv ho.pl) with g2 | g2 | g2
    · exact Or.inl g2
    · exact Or.inr g2
    · exfalso
      obtain ⟨ep, a, hR⟩ := E.pd h1 (by omega) ho
      have a1 := (a v h1 (by omega)).2.1 g2
      rcases (a (v + 1) (by omega) h2).2.2 (by rw [g']; exact hp) with ⟨a2, -⟩ | ⟨-, a2⟩
      · rw [gp] at a2; linarith
      · rw [hq] at a2; exact absurd a2 (by decide)

/-- A *Look* of the pivot that still waits, while the other shows `expansion`. -/
theorem lookA (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d)
    (E : ER r x y T c R e s U) {v : ℕ} (h1 : s ≤ v) (h2 : v ≤ U) {p q : Fin k}
    (ho : Ord x y p q) (hw : W0 r p q v) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (colAt r v p = cPivot → (gRule σ (r.posAt v p) (colAt r v p) (viewAt r v p)).1 = cExpansion) ∧
      (gRule σ (r.posAt v p) (colAt r v p) (viewAt r v p)).1 ∈ ({cExpansion, cPivot} : Finset Col) := by
  have _ := hadm
  obtain ⟨hp, hq⟩ := hw
  have hTv : T ≤ v := E.le.trans h1
  have hA := h.A hTv
  have hW := h.W hTv
  have hx := E.ex v h1 h2
  have hX := E.aux v h1 h2
  have k0 : ¬ Wt cExpansion := by unfold Wt; decide
  obtain ⟨hcx, hrd⟩ := exp_R hX (by
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [Or.inr ⟨hp, hq⟩, Or.inl hq, Or.inl hq, Or.inr ⟨hp, hq⟩])
  have hnem : ∀ l, colAt r v l ≠ cEmove := by
    intro l hl
    obtain ⟨g1, g2, -⟩ := hX.1.2.2.2.2.2.1 l hl
    rcases ho.pl with rfl | rfl
    · rw [g1] at hp; exact k0 hp
    · rw [g2] at hp; exact k0 hp
  have hvv : ∀ l, colAt r v l ∈ PhaseCertNoDead.vFam → colAt r v l = cVertex := by
    intro l g; have := hnem l; revert g this; generalize colAt r v l = c; revert c; decide
  have hcl : ∀ l, (l = x ∨ l = y) ∨ (colAt r v l = cVertex ∧ lpY r x T + 3 ≤ r.posAt v l 1) ∨
      Om r v l := fun l => (exp_cls h hTv hx l).imp id (Or.imp (fun g => ⟨hvv l g.1, g.2⟩) id)
  have h8 : ∀ l, colAt r v l = cVertex → dist (r.posAt v l) !₂[c, lpY r x T] = R :=
    hX.2.2.2.2.2.2 p q ho hp hq
  obtain ⟨hS, hTp⟩ := g_sight h hTv hcl (by rw [hcx, hrd]; exact h8) p ho.pl σ
  obtain ⟨hT, -, -, hpY, -⟩ := ov_two hA (h.only v) hσ hS.toPSight
  obtain ⟨hown, -⟩ := q_own hA (h.only v) ho.pl hσ hS.toPSight
  -- no free space
  have hnL : ∀ a : ℝ, (a = 1 ∨ a = -1) → ¬ Low r x y T v a := by
    intro a ha hL
    obtain ⟨w, w1, w2, w3⟩ := E.high v h1 h2 a ha
    have := hL w (hvv w w1) (by rw [hcx]; exact w2)
    rw [hrd] at this; linarith
  have hnF : ∀ a : ℝ, (a = 1 ∨ a = -1) → ¬ FreeS (flipO σ (viewAt r v p)) a := by
    intro a ha g
    have e1 : a = σ * (σ * a) := by rw [← mul_assoc, sq_sigma hσ, one_mul]
    rw [e1] at g
    exact hnL _ (al_pm hσ ha) ((ov_free hA hW (h.only v) hσ (al_pm hσ ha) hS).1 g)
  -- the other pivot is seen
  have hqO : (flipX σ (r.posAt v q), colAt r v q) ∈ pivs (flipO σ (viewAt r v p)) :=
    Finset.mem_filter.2 ⟨hS.piv q ho.pr, h.pv hTv ho.pr⟩
  have hOk : ¬ FreeOk (flipX σ (r.posAt v p)) (flipO σ (viewAt r v p)) := fun g =>
    (g.2.2.2.2 _ hqO).1 hq
  -- a waiting robot is seen
  have hlow : lowS (flipO σ (viewAt r v p)) ≠ ∅ := by
    obtain ⟨w, hwt⟩ : ∃ w, colAt r v w ∈ waitingCol := by
      by_contra! hn
      refine h.2.2.2 v hTv ⟨?_, fun j j1 j2 => ?_⟩
      · rcases ho.pr with rfl | rfl
        exacts [Or.inl hq, Or.inr hq]
      · rcases hcl j with g | ⟨g, -⟩ | g
        · exact (g.elim j1 j2).elim
        · rw [g]; decide
        · exact absurd (om_wait g) (hn j)
    obtain ⟨u0, hu0, humax⟩ := Finset.exists_max_image
      (Finset.univ.filter (fun m => colAt r v m ∈ waitingCol)) (fun m => r.posAt v m 1)
      ⟨w, by simp [hwt]⟩
    have hu0w : colAt r v u0 ∈ waitingCol := (Finset.mem_filter.1 hu0).2
    have : (flipX σ (r.posAt v u0), colAt r v u0) ∈ lowS (flipO σ (viewAt r v p)) := by
      refine Finset.mem_filter.2 ⟨hTp u0 hu0w (fun m hm => humax m (by simp [hm])), ?_⟩
      show flipX σ (r.posAt v u0) 1 < _
      rw [flip_apply1, hpY]; linarith [wait5 hA hu0w]
    intro g; rw [g] at this; exact absurd this (Finset.notMem_empty _)
  have hnm : NoMoving (flipO σ (viewAt r v p)) := by
    intro z hz
    obtain ⟨j, rfl⟩ := hS.sub z hz
    show colAt r v j ∉ movingS
    have k1 : ∀ c : Col, c ∈ pivFam → c ∉ movingS := by decide
    rcases hcl j with g | ⟨g, -⟩ | g
    · exact k1 _ (h.pv hTv g)
    · rw [g]; decide
    · rcases g with g | g <;> rw [g] <;> decide
  have hpiv : (pivotRule (flipX σ (r.posAt v p)) (flipO σ (viewAt r v p))).1 = cExpansion := by
    unfold pivotRule
    rw [ite_eq_right (fun g => hown g.2), ite_eq_right (fun g => g.elim (fun g => g hT) hlow),
      ite_eq_right hOk, ite_eq_left ⟨hnm, hnF 1 (Or.inl rfl), hnF _ (Or.inr rfl)⟩]
  have hg : (gRule σ (r.posAt v p) (colAt r v p) (viewAt r v p)).1 =
      (bRule (flipX σ (r.posAt v p)) (colAt r v p) (flipO σ (viewAt r v p))).1 := rfl
  rw [hg]
  refine ⟨fun hc => ?_, ?_⟩
  · rw [hc]; simp (config := {decide := true}) only [bRule, ite_true, ite_false]; exact hpiv
  · have hnf : colAt r v p ≠ cFree := by
      have := (hW.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.1 : ExpNoFree r x y v) hx
      rcases ho.pl with rfl | rfl
      exacts [this.1, this.2]
    rcases hp with g | g | g
    · rw [g]; simp (config := {decide := true}) only [bRule, ite_true, ite_false]
      rw [hpiv]; decide
    · rw [g]; simp (config := {decide := true}) only [bRule, ite_true, ite_false]
      unfold prefreeRule; rw [ite_eq_right (fun g => hOk g.2.2)]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · exact absurd g hnf

/-- **Stage A (2 epochs)**: both pivots have left the waiting colours of the old circle. -/
theorem stageA (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d)
    (E : ER r x y T c R e s U) {u : ℕ} (h1 : r.EpochOn d.crashedᶜ s u)
    (h2 : r.EpochOn d.crashedᶜ u U) {p q : Fin k} (ho : Ord x y p q) : ¬ W0 r p q U := by
  intro hU
  have hsu := h1.1
  have huU := h2.1
  have hall : ∀ n v, v + n = U → s ≤ v → W0 r p q v := by
    intro n
    induction n with
    | zero => intro v g _; obtain rfl : v = U := by omega
              exact hU
    | succ n ih => intro v g g'; exact w0_back h hadm E g' (by omega) ho (ih (v + 1) (by omega) (by omega))
  have hw : ∀ v, s ≤ v → v ≤ U → W0 r p q v := fun v a b => hall (U - v) v (by omega) a
  have k0 : ¬ Wt cExpansion := by unfold Wt; decide
  -- an output computed inside the period
  have hout : ∀ m c' a', s ≤ m → m < c' → c' + 1 ≤ U → r.ev c' = .compute p →
      (r.state c').phase p = .looked a' (r.state m).seen → colAt r (c' + 1) p = cPivot ∧
        colAt r m p ≠ cPivot := by
    intro m c' a' g1 g2 g3 g4 g5
    obtain ⟨σ, hσ, g6, -⟩ := compute_out hadm g4 g5
    obtain ⟨g7, g8⟩ := lookA h hadm E g1 (by omega) ho (hw m g1 (by omega)) hσ
    have g9 := (hw (c' + 1) (by omega) g3).1
    rw [← g6] at g7 g8
    refine ⟨?_, fun g => ?_⟩
    · rcases Finset.mem_insert.1 g8 with g | g
      · rw [g] at g9; exact absurd g9 k0
      · exact Finset.mem_singleton.1 g
    · rw [g7 g] at g9; exact k0 g9
  obtain ⟨m1, c1, a1, a2, a3, -, -, a4, a5⟩ := fresh_cycle hadm h1 p
  obtain ⟨b1, -⟩ := hout m1 c1 _ a1 a2 (by omega) a4 a5
  obtain ⟨σ, -, -, hmv⟩ := compute_out hadm a4 a5
  have hpiv : ∀ v, c1 + 1 ≤ v → v ≤ U → colAt r v p = cPivot := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => intro _; exact b1
    | succ v hv ih =>
      intro hvU
      by_cases hne : colAt r (v + 1) p = colAt r v p
      · rw [hne]; exact ih (by omega)
      obtain ⟨hev, a', cf, hph⟩ := EntryLook.el_col (r.state v) (r.adv v) (r.ev v) p hne
      obtain ⟨m', g1, g2, rfl⟩ := held_young (by omega) hmv hph
      exact (hout m' v a' (by omega) g2 hvU hev hph).1
  obtain ⟨m2, c2, a6, a7, a8, -, -, a9, a10⟩ := fresh_cycle hadm h2 p
  exact (hout m2 c2 _ (by omega) a7 (by omega) a9 a10).2 (hpiv m2 (by omega) (by omega))

/-- Without waiting pivots on the old circle and before the arcs are finished, both pivots show
`expansion`. -/
theorem both_exp (h : Cert r x y T) (E : ER r x y T c R e s U) {v : ℕ} (h1 : s ≤ v) (h2 : v ≤ U)
    (hw : ∀ p q, Ord x y p q → ¬ W0 r p q v) (hD : ¬ D2 r x T c R v) {p : Fin k}
    (hp : p = x ∨ p = y) : colAt r v p = cExpansion := by
  obtain ⟨-, -, hP, -, h5, -⟩ := (E.aux v h1 h2).1
  have kv : ∀ c : Col, c ∈ PhaseCertNoDead.vFam → c = cVertex ∨ c = cEmove := by decide
  have hn5 : ¬ (e * (r.posAt v x 0 - c) = 2 * R ∨ -e * (r.posAt v y 0 - c) = 2 * R ∨
        colAt r v x = cPemove ∨ colAt r v y = cPemove) := by
    intro g
    obtain ⟨g1, g2⟩ := h5 g
    refine hD fun l hl => ?_
    have := (kv _ hl).resolve_right (g2 l)
    exact ⟨this, g1 l this⟩
  push Not at hn5
  obtain ⟨n1, n2, n3, n4⟩ := hn5
  obtain ⟨q, ho⟩ := Ord.ex hp
  obtain ⟨ep, hep⟩ := ho.sel e
  obtain ⟨-, -, -, -, a3, a4⟩ := hP p q ep hep
  have n5 : ep * (r.posAt v p 0 - c) ≠ 2 * R ∧ colAt r v p ≠ cPemove := by
    rcases hep with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
    exacts [⟨n1, n3⟩, ⟨n2, n4⟩]
  have k1 : ∀ c : Col, c ∈ pivFam → c = cExpansion ∨ c = cPemove ∨ c = cExpanded ∨ Wt c := by
    unfold Wt; decide
  rcases k1 _ (h.pv (E.le.trans h1) hp) with g | g | g | g
  · exact g
  · exact absurd g n5.2
  · exact absurd (a3 g) n5.1
  · rcases a4 g with ⟨-, g'⟩ | ⟨g', -⟩
    · exact absurd ⟨g, g'⟩ (hw p q ho)
    · exact absurd g' n5.1

theorem d2_fwd (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d)
    (E : ER r x y T c R e s U) {v : ℕ} (h1 : s ≤ v) (h2 : v + 1 ≤ U) (hD : D2 r x T c R v) :
    D2 r x T c R (v + 1) := by
  have kv : ∀ c : Col, c ∈ PhaseCertNoDead.vFam → c = cVertex ∨ c = cEmove := by decide
  obtain ⟨g1, g2⟩ := PhaseCertArrExp.k_vt inst r d hadm x y T v c R e (E.K h hadm h1 h2)
    (fun l hl => (hD l (by rw [hl]; decide)).2) (fun l hl => by
      have := (hD l (by rw [hl]; decide)).1; rw [hl] at this; exact absurd this (by decide))
  intro l hl
  have := (kv _ hl).resolve_right (g2 l)
  exact ⟨this, g1 l this⟩

theorem mono_fwd {Q : ℕ → Prop} (hs : ∀ v, s ≤ v → v + 1 ≤ U → Q v → Q (v + 1)) :
    ∀ a b, s ≤ a → a ≤ b → b ≤ U → Q a → Q b := by
  intro a b ha hab
  induction b, hab using Nat.le_induction with
  | base => exact fun _ g => g
  | succ b hb ih => intro g1 g2; exact hs b (by omega) g1 (ih (by omega) g2)

/-- A *Look* of an arc robot on the old circle, both pivots `expansion`, outputs `expand moving`. -/
theorem lookB (h : Cert r x y T) (E : ER r x y T c R e s U) {v : ℕ} (h1 : s ≤ v) (h2 : v ≤ U)
    (hb : ∀ p, (p = x ∨ p = y) → colAt r v p = cExpansion) {l : Fin k} (hl : colAt r v l = cVertex)
    (hd : dist (r.posAt v l) !₂[c, lpY r x T] = R) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (gRule σ (r.posAt v l) (colAt r v l) (viewAt r v l)).1 = cEmove := by
  have hTv : T ≤ v := E.le.trans h1
  have hX := E.aux v h1 h2
  obtain ⟨hcx, hrd⟩ := exp_R hX (fun p q ho => Or.inl (hb p ho.pl))
  have hS := arc_sight h hTv (E.ex v h1 h2) hX hcx hrd hl hd σ
  obtain ⟨hT, e1, e2, e3, e4⟩ := ov_two (h.A hTv) (h.only v) hσ hS
  show (bRule (flipX σ (r.posAt v l)) (colAt r v l) (flipO σ (viewAt r v l))).1 = cEmove
  rw [hl]
  simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  unfold vertexRule
  rw [ite_eq_left]
  refine ⟨hT, fun z hz => ?_, ?_⟩
  · rw [e4] at hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hb x (Or.inl rfl)
    · rw [Finset.mem_singleton.1 hz]; exact hb y (Or.inr rfl)
  · rw [e1, e2, e3, hcx, hrd, PhaseCertArrExp.hp_dist hσ, hd]
    linarith [hX.1.1]

/-- **Stage B (2 epochs)**: every placed robot is a `vertex` on the doubled circle. -/
theorem stageB (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d)
    (E : ER r x y T c R e s U) {u : ℕ} (h1 : r.EpochOn d.crashedᶜ s u)
    (h2 : r.EpochOn d.crashedᶜ u U)
    (hw : ∀ v, s ≤ v → v ≤ U → ∀ p q, Ord x y p q → ¬ W0 r p q v) : D2 r x T c R U := by
  by_contra hDU
  have hsu := h1.1
  have huU := h2.1
  have hD : ∀ v, s ≤ v → v ≤ U → ¬ D2 r x T c R v := fun v a b g =>
    hDU (mono_fwd (Q := D2 r x T c R) (fun w a b => d2_fwd h hadm E a b) v U a b le_rfl g)
  have hb : ∀ v, s ≤ v → v ≤ U → ∀ p, (p = x ∨ p = y) → colAt r v p = cExpansion :=
    fun v a b p hp => both_exp h E a b (hw v a b) (hD v a b) hp
  have hR7 : 7 ≤ R := (E.aux s le_rfl (by omega)).1.1
  have kv : ∀ c : Col, c ∈ PhaseCertNoDead.vFam → c = cVertex ∨ c = cEmove := by decide
  have hstay : ∀ l v w, v ≤ w → colAt r v l ∈ PhaseCertNoDead.vFam →
      colAt r w l ∈ PhaseCertNoDead.vFam := fun l v w a g =>
    PhaseCertNoDead.v_stay inst r d hadm v l g w a
  -- finished arc robots
  have qfwd : ∀ l v, s ≤ v → v + 1 ≤ U →
      (colAt r v l = cVertex ∧ dist (r.posAt v l) !₂[c, lpY r x T] = 2 * R) →
      (colAt r (v + 1) l = cVertex ∧ dist (r.posAt (v + 1) l) !₂[c, lpY r x T] = 2 * R) := by
    rintro l v a b ⟨g1, g2⟩
    have hK := E.K h hadm a b
    rcases kv _ (hstay l v (v + 1) (by omega) (by rw [g1]; decide)) with g | g
    · refine ⟨g, ?_⟩
      rw [(PhaseCertArrExp.k_vsrc inst r d hadm x y T v c R e hK l g).1]; exact g2
    · exfalso
      rcases PhaseCertArrExp.k_esrc inst r d hadm x y T v c R e hK l g with g3 |
        ⟨-, a', cf, g3, σ, hσ, g4, -⟩
      · rw [g1] at g3; exact absurd g3 (by decide)
      · have := (hK.2.1.2.2.1 l g1 a' cf g3 σ hσ g4).1
        rw [g2] at this; linarith
  -- started arc robots
  have pfwd : ∀ l v, s ≤ v → v + 1 ≤ U →
      (colAt r v l = cEmove ∨ (colAt r v l = cVertex ∧ dist (r.posAt v l) !₂[c, lpY r x T] = 2 * R)) →
      (colAt r (v + 1) l = cEmove ∨
        (colAt r (v + 1) l = cVertex ∧ dist (r.posAt (v + 1) l) !₂[c, lpY r x T] = 2 * R)) := by
    rintro l v a b (g | g)
    · have hK := E.K h hadm a b
      rcases kv _ (hstay l v (v + 1) (by omega) (by rw [g]; decide)) with g1 | g1
      · right
        refine ⟨g1, ?_⟩
        obtain ⟨g2, g3 | ⟨-, g3⟩⟩ := PhaseCertArrExp.k_vsrc inst r d hadm x y T v c R e hK l g1
        · rw [g] at g3; exact absurd g3 (by decide)
        · rw [g2]
          exact ((E.aux v a (by omega)).1.2.2.2.2.2.1 l g).2.2.2.2.2 g3
      · exact Or.inl g1
    · exact Or.inr (qfwd l v a b g)
  apply hDU
  intro l hl
  -- the robot was placed all along
  have hback : ∀ n v, v + n = U → s ≤ v → colAt r v l ∈ PhaseCertNoDead.vFam := by
    intro n
    induction n with
    | zero => intro v g _; obtain rfl : v = U := by omega
              exact hl
    | succ n ih =>
      intro v g g'
      have hv1 := ih (v + 1) (by omega) (by omega)
      rcases src hadm v l with g2 | ⟨-, -, p', O, g2⟩
      · rw [← g2]; exact hv1
      · rw [g2] at hv1
        rcases PhaseCertArrExp.ra_arc_src _ _ _ (kv _ hv1) with g3 | g3 | g3
        · rw [g3]; decide
        · rw [g3]; decide
        · exact absurd (by rw [g3]; decide)
            (PhaseCertArrExp.k_nododge inst r d hadm x y T v c R e (E.K h hadm g' (by omega)) l)
  have hvf : ∀ v, s ≤ v → v ≤ U → colAt r v l ∈ PhaseCertNoDead.vFam := fun v a b =>
    hback (U - v) v (by omega) a
  have hVd : ∀ v, s ≤ v → v ≤ U → colAt r v l = cVertex →
      dist (r.posAt v l) !₂[c, lpY r x T] = R ∨ dist (r.posAt v l) !₂[c, lpY r x T] = 2 * R :=
    fun v a b g => (E.aux v a b).1.2.2.2.1 l g
  have kne : cEmove ≠ cVertex := by decide
  -- after the first epoch it has started
  have hPu : colAt r u l = cEmove ∨
      (colAt r u l = cVertex ∧ dist (r.posAt u l) !₂[c, lpY r x T] = 2 * R) := by
    by_contra hn
    have hn' : ∀ v, s ≤ v → v ≤ u → ¬ (colAt r v l = cEmove ∨
        (colAt r v l = cVertex ∧ dist (r.posAt v l) !₂[c, lpY r x T] = 2 * R)) := fun v a b g =>
      hn (mono_fwd (Q := fun v => colAt r v l = cEmove ∨
        (colAt r v l = cVertex ∧ dist (r.posAt v l) !₂[c, lpY r x T] = 2 * R)) (pfwd l) v u a b huU g)
    obtain ⟨m, c1, a1, a2, a3, -, -, a4, a5⟩ := fresh_cycle hadm h1 l
    obtain ⟨σ, hσ, a6, -⟩ := compute_out hadm a4 a5
    have b1 := hn' m a1 (by omega)
    push Not at b1
    have b2 := (kv _ (hvf m a1 (by omega))).resolve_right b1.1
    rw [lookB h E a1 (by omega) (hb m a1 (by omega)) b2
      ((hVd m a1 (by omega) b2).resolve_right (b1.2 b2)) hσ] at a6
    exact hn' (c1 + 1) (by omega) (by omega) (Or.inl a6)
  -- after the second epoch it has finished
  by_contra hn
  have hn' : ∀ v, s ≤ v → v ≤ U →
      ¬ (colAt r v l = cVertex ∧ dist (r.posAt v l) !₂[c, lpY r x T] = 2 * R) := fun v a b g =>
    hn (mono_fwd (Q := fun v => colAt r v l = cVertex ∧ dist (r.posAt v l) !₂[c, lpY r x T] = 2 * R)
      (qfwd l) v U a b le_rfl g)
  have hem : ∀ v, u ≤ v → v ≤ U → colAt r v l = cEmove := fun v a b =>
    (mono_fwd (Q := fun v => colAt r v l = cEmove ∨
        (colAt r v l = cVertex ∧ dist (r.posAt v l) !₂[c, lpY r x T] = 2 * R)) (pfwd l) u v hsu a b
      hPu).resolve_right (hn' v (by omega) b)
  obtain ⟨m, c1, a1, a2, a3, -, -, a4, a5⟩ := fresh_cycle hadm h2 l
  obtain ⟨σ, hσ, a6, -⟩ := compute_out hadm a4 a5
  have a7 : (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 = cVertex := by
    rw [hem m a1 (by omega)]
    show (bRule (flipX σ (r.posAt m l)) cEmove (flipO σ (viewAt r m l))).1 = cVertex
    rw [PhaseCertArrExp.ra_emove_out]
  rw [a7, hem (c1 + 1) (by omega) (by omega)] at a6
  exact kne a6

/-- **An `expanded` pivot and a waiting pivot**: the waiting one shows `pivot`, and holds only views
with an `expanded` pivot. -/
theorem zinv (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) {p q : Fin k}
    (ho : Ord x y p q) : ∀ v, T ≤ v → colAt r v p = cExpanded → Wt (colAt r v q) →
      colAt r v q = cPivot ∧ ∀ a cf, (r.state v).phase q = .looked a cf →
        ∃ m, T ≤ m ∧ cf = (r.state m).seen ∧ colAt r m p = cExpanded := by
  intro v hv
  induction v, hv using Nat.le_induction with
  | base =>
    intro g
    obtain ⟨⟨-, h1, h2, -⟩, -⟩ := (h.A le_rfl).1
    rcases ho.pl with rfl | rfl
    · rw [h1] at g; exact absurd g (by decide)
    · rw [h2] at g; exact absurd g (by decide)
  | succ v hv ih =>
    intro hp hq
    have hpq := ho.ne h.ne
    have k3 : ¬ Wt cExpanded := by unfold Wt; decide
    -- `p` was `expanded`
    have hpv : colAt r v p = cExpanded := by
      rcases src hadm v p with g | ⟨g, -, u, O, g'⟩
      · rw [← g]; exact hp
      · rw [g'] at hp
        rcases PhaseCertArrExp.ra_expanded_src _ _ _ hp with g2 | g2
        · exfalso
          have hqv : Wt (colAt r v q) := by
            rcases src hadm v q with g3 | ⟨g3, -⟩
            · rw [← g3]; exact hq
            · rw [g] at g3; injection g3 with g3; exact absurd g3 hpq
          obtain ⟨c, R, e, hX, -⟩ := high_all h hadm v hv (ExpT.of ho (by rw [g2]; decide))
          obtain ⟨ep, hep⟩ := ho.s.sel e
          obtain ⟨-, -, -, -, -, a4⟩ := hX.1.2.2.1 q p ep hep
          rcases a4 hqv with ⟨-, a5⟩ | ⟨-, a5⟩ <;> rw [g2] at a5 <;> exact absurd a5 (by decide)
        · exact g2
    rcases PhaseCertArrExp.rstep inst r d hadm v q with ⟨-, g, g', -⟩ | ⟨-, -, -, g, g'⟩ |
      ⟨g, a, cf, g1, -, -, g2, σ, hσ, g3, g4, -⟩ | ⟨z, _, -, -, -, g, g'⟩ | ⟨z, -, -, -, g, g'⟩
    · rw [g] at hq ⊢; rw [g']; exact ih hpv hq
    · rw [g] at hq ⊢
      refine ⟨(ih hpv hq).1, fun a cf hh => ?_⟩
      rw [g'] at hh; cases hh
      exact ⟨v, hv, rfl, hpv⟩
    · refine ⟨?_, fun a cf hh => by rw [g4] at hh; cases hh⟩
      have hq' := hq
      rw [g3, g2] at hq'
      rcases PhaseCertArrExp.ra_pf_src _ _ _ hq' (h.pv hv ho.pr) with g5 | g5 | g5
      · -- a `pivot`: its view shows the `expanded` pivot
        obtain ⟨-, hh⟩ := ih hpv (Or.inl g5)
        obtain ⟨m, hm, rfl, hm2⟩ := hh a _ g1
        have hS := pq_sight h hm (ExpT.of ho (by rw [hm2]; decide)) ho.pr σ
        have hown := (q_own (h.A hm) (h.only m) ho.pr hσ hS).1
        have hOk : ¬ FreeOk (flipX σ (r.posAt m q)) (flipO σ (viewAt r m q)) := fun g =>
          (g.2.2.2.2 _ (Finset.mem_filter.2 ⟨hS.piv p ho.pl, h.pv hm ho.pl⟩)).2.2 hm2
        have hcm : colAt r m q = cPivot := g2.trans g5
        have e1 : colAt r (v + 1) q =
            (pivotRule (flipX σ (r.posAt m q)) (flipO σ (viewAt r m q))).1 := by
          rw [g3]
          show (bRule (flipX σ (r.posAt m q)) (colAt r m q) (flipO σ (viewAt r m q))).1 = _
          rw [hcm]; simp (config := {decide := true}) only [bRule, ite_true, ite_false]
        have k0 : ¬ Wt cExpansion := by unfold Wt; decide
        rw [e1] at hq ⊢
        unfold pivotRule at hq ⊢
        rw [ite_eq_right (fun g => hown g.2)] at hq ⊢
        rw [ite_eq_right hOk] at hq ⊢
        split_ifs at hq ⊢
        · rfl
        · exact absurd hq k0
        · rfl
      · have := (ih hpv (Or.inr g5)).1
        rcases g5 with g5 | g5 <;> rw [g5] at this <;> exact absurd this (by decide)
      · rw [g3, g2, g5]
        rcases (PhaseCertArrExp.ra_expanded_out (flipX σ (cf q).1) (flipO σ (gviewF cf q))).2 with g6 |
          ⟨g6, -⟩
        · rw [g5] at hq'
          exact absurd (g6 ▸ hq') k3
        · exact g6
    · rw [g] at hq ⊢
      exact ⟨(ih hpv hq).1, fun a cf hh => by rw [g'] at hh; cases hh⟩
    · rw [g] at hq ⊢
      exact ⟨(ih hpv hq).1, fun a cf hh => by rw [g'] at hh; cases hh⟩

/-- The two pivots are different points of a view. -/
theorem pt_ne (hA : ArrInvW r x y T t) {p q : Fin k} (ho : Ord x y p q) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : flipX σ (r.posAt t q) ≠ flipX σ (r.posAt t p) := by
  intro g
  have := congrArg (flipX σ) g
  rw [Bridge.fb_flip_flip hσ, Bridge.fb_flip_flip hσ] at this
  have h0 := piv_ne hA
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h0 (by rw [this])
  · exact h0 (by rw [this])

/-- **Stage C (3 epochs)**: once the arcs are finished, the expansion ends. -/
theorem stageC (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d)
    (E : ER r x y T c R e s U) {u₁ u₂ : ℕ} (h1 : r.EpochOn d.crashedᶜ s u₁)
    (h2 : r.EpochOn d.crashedᶜ u₁ u₂) (h3 : r.EpochOn d.crashedᶜ u₂ U)
    (hw : ∀ v, s ≤ v → v ≤ U → ∀ p q, Ord x y p q → ¬ W0 r p q v) (hD : D2 r x T c R s) : False := by
  have l1 := h1.1
  have l2 := h2.1
  have l3 := h3.1
  have hDv : ∀ v, s ≤ v → v ≤ U → D2 r x T c R v := fun v a b =>
    mono_fwd (Q := D2 r x T c R) (fun w a b => d2_fwd h hadm E a b) s v le_rfl a b hD
  -- (1) no return to `expansion`
  have f1 : ∀ p, (p = x ∨ p = y) → ∀ v, s ≤ v → v + 1 ≤ U → colAt r v p ≠ cExpansion →
      colAt r (v + 1) p ≠ cExpansion := by
    intro p hp v a b hn g
    obtain ⟨q, ho⟩ := Ord.ex hp
    rcases src hadm v p with g1 | ⟨-, g1, u, O, g2⟩
    · rw [g1] at g; exact hn g
    · have g' := g
      rw [g2] at g'
      have g3 := (PhaseCertArrExp.ra_exp_src _ _ _ g').resolve_left hn
      obtain ⟨ep, hpd, hR⟩ := E.pd a (by omega) ho
      have g4 := (hpd (v + 1) (by omega) b).1 g
      rcases (hpd v a (by omega)).2.2 (Or.inl g3) with ⟨-, g5⟩ | ⟨g5, -⟩
      · exact hw v a (by omega) p q ho ⟨Or.inl g3, g5⟩
      · rw [g1] at g4; linarith
  -- a fresh *Look* of an `expansion` pivot fires
  have o1 : ∀ p, (p = x ∨ p = y) → ∀ m, s ≤ m → m ≤ U → colAt r m p = cExpansion → ∀ σ : ℝ,
      (σ = 1 ∨ σ = -1) → (gRule σ (r.posAt m p) (colAt r m p) (viewAt r m p)).1 = cPemove := by
    intro p hp m a b hc σ hσ
    obtain ⟨q, ho⟩ := Ord.ex hp
    have hTm : T ≤ m := E.le.trans a
    have hS := pq_sight h hTm (E.ex m a b) hp σ
    obtain ⟨hT, e1, e2, e3, -⟩ := ov_two (h.A hTm) (h.only m) hσ hS
    have hqO : (flipX σ (r.posAt m q), colAt r m q) ∈ pivs (flipO σ (viewAt r m p)) :=
      Finset.mem_filter.2 ⟨hS.piv q ho.pr, h.pv hTm ho.pr⟩
    show (bRule (flipX σ (r.posAt m p)) (colAt r m p) (flipO σ (viewAt r m p))).1 = cPemove
    rw [hc]
    simp (config := {decide := true}) only [bRule, ite_true, ite_false]
    unfold expRule
    rw [ite_eq_left]
    have k1 : ∀ c : Col, c ∈ pivFam → c = cExpansion ∨ (c = cPemove ∨ c = cExpanded) ∨ Wt c := by
      unfold Wt; decide
    rcases k1 _ (h.pv hTm ho.pr) with g | g | g
    · right
      obtain ⟨hcx, hrd⟩ := exp_R (E.aux m a b) (fun p' q' ho' => Or.inl (by
        rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ho' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption))
      refine ⟨hT, fun z hz g' => ?_, fun z hz => ?_⟩
      · obtain ⟨j, rfl⟩ := hS.sub z hz
        have g2 : colAt r m j = cEmove := g'
        have := (hDv m a b j (by rw [g2]; decide)).1
        rw [g2] at this; exact absurd this (by decide)
      · obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
        obtain ⟨j, rfl⟩ := hS.sub z hz1
        have g2 : colAt r m j = cVertex := hz2
        have := (hDv m a b j (by rw [g2]; decide)).2
        rw [e1, e2, e3, hcx, hrd]
        show dist (flipX σ (r.posAt m j)) _ = _
        rw [PhaseCertArrExp.hp_dist hσ, this]
    · exact Or.inl ⟨_, hqO, pt_ne (h.A hTm) ho hσ, g⟩
    · exact absurd ⟨g, hc⟩ (hw m a b q p ho.s)
  have s1 : ∀ p, (p = x ∨ p = y) → ∀ v, u₁ ≤ v → v ≤ U → colAt r v p ≠ cExpansion := by
    intro p hp v a b
    refine mono_fwd (Q := fun v => colAt r v p ≠ cExpansion) (f1 p hp) u₁ v l1 a b ?_
    intro g
    have hall : ∀ w, s ≤ w → w ≤ u₁ → colAt r w p = cExpansion := fun w a' b' => by
      by_contra hn
      exact mono_fwd (Q := fun v => colAt r v p ≠ cExpansion) (f1 p hp) w u₁ a' b' (by omega) hn g
    obtain ⟨m, c1, a1, a2, a3, -, -, a4, a5⟩ := fresh_cycle hadm h1 p
    obtain ⟨σ, hσ, a6, -⟩ := compute_out hadm a4 a5
    rw [o1 p hp m a1 (by omega) (hall m a1 (by omega)) σ hσ, hall (c1 + 1) (by omega) (by omega)] at a6
    exact absurd a6 (by decide)
  -- (2) `pivot moving` ends
  have f2 : ∀ p, (p = x ∨ p = y) → ∀ v, u₁ ≤ v → v + 1 ≤ U → colAt r v p ≠ cPemove →
      colAt r (v + 1) p ≠ cPemove := by
    intro p hp v a b hn g
    rcases src hadm v p with g1 | ⟨-, g1, u, O, g2⟩
    · rw [g1] at g; exact hn g
    · rw [g2] at g
      exact s1 p hp v a (by omega) (PhaseCertArrExp.ra_pemove_src _ _ _ g)
  have s2 : ∀ p, (p = x ∨ p = y) → ∀ v, u₂ ≤ v → v ≤ U → colAt r v p ≠ cPemove := by
    intro p hp v a b
    refine mono_fwd (Q := fun v => colAt r v p ≠ cPemove) (f2 p hp) u₂ v l2 a b ?_
    intro g
    have hall : ∀ w, u₁ ≤ w → w ≤ u₂ → colAt r w p = cPemove := fun w a' b' => by
      by_contra hn
      exact mono_fwd (Q := fun v => colAt r v p ≠ cPemove) (f2 p hp) w u₂ a' b' (by omega) hn g
    obtain ⟨m, c1, a1, a2, a3, -, -, a4, a5⟩ := fresh_cycle hadm h2 p
    obtain ⟨σ, hσ, a6, -⟩ := compute_out hadm a4 a5
    have a7 : (gRule σ (r.posAt m p) (colAt r m p) (viewAt r m p)).1 = cExpanded := by
      rw [hall m a1 (by omega)]
      show (bRule (flipX σ (r.posAt m p)) cPemove (flipO σ (viewAt r m p))).1 = cExpanded
      rw [PhaseCertArrExp.ra_pemove_out]
    rw [a7, hall (c1 + 1) (by omega) (by omega)] at a6
    exact absurd a6 (by decide)
  -- (3) `expanded` ends
  have k4 : ∀ c : Col, c ∈ pivFam → c ≠ cExpansion → c ≠ cPemove → c = cExpanded ∨ Wt c := by
    unfold Wt; decide
  have k5 : ∀ c : Col, Wt c → c ≠ cExpanded := by unfold Wt; decide
  have s3 : ∀ p, (p = x ∨ p = y) → colAt r U p ≠ cExpanded := by
    intro p hp g
    obtain ⟨q, ho⟩ := Ord.ex hp
    have f3 : ∀ v, u₂ ≤ v → v + 1 ≤ U → colAt r v p ≠ cExpanded → colAt r (v + 1) p ≠ cExpanded := by
      intro v a b hn g
      rcases src hadm v p with g1 | ⟨-, -, u, O, g2⟩
      · rw [g1] at g; exact hn g
      · rw [g2] at g
        exact (PhaseCertArrExp.ra_expanded_src _ _ _ g).elim (s2 p hp v a (by omega)) hn
    have hall : ∀ w, u₂ ≤ w → w ≤ U → colAt r w p = cExpanded := fun w a' b' => by
      by_contra hn
      exact mono_fwd (Q := fun v => colAt r v p ≠ cExpanded) f3 w U a' b' le_rfl hn g
    obtain ⟨m, c1, a1, a2, a3, -, -, a4, a5⟩ := fresh_cycle hadm h3 p
    obtain ⟨σ, hσ, a6, -⟩ := compute_out hadm a4 a5
    have hTm : T ≤ m := E.le.trans (by omega)
    have hpm := hall m a1 (by omega)
    have hS := pq_sight h hTm (E.ex m (by omega) (by omega)) hp σ
    have hqO : (flipX σ (r.posAt m q), colAt r m q) ∈ pivs (flipO σ (viewAt r m p)) :=
      Finset.mem_filter.2 ⟨hS.piv q ho.pr, h.pv hTm ho.pr⟩
    have hqc : colAt r m q = cExpanded ∨ colAt r m q = cPivot :=
      (k4 _ (h.pv hTm ho.pr) (s1 q ho.pr m (by omega) (by omega)) (s2 q ho.pr m a1 (by omega))).imp id
        fun g => (zinv h hadm ho m hTm hpm g).1
    have a7 : (gRule σ (r.posAt m p) (colAt r m p) (viewAt r m p)).1 = cPivot := by
      show (bRule (flipX σ (r.posAt m p)) (colAt r m p) (flipO σ (viewAt r m p))).1 = cPivot
      rw [hpm]
      simp (config := {decide := true}) only [bRule, ite_true, ite_false]
      unfold expandedRule
      rw [ite_eq_left ⟨_, hqO, pt_ne (h.A hTm) ho hσ, hqc⟩]
    rw [a7, hall (c1 + 1) (by omega) (by omega)] at a6
    exact absurd a6 (by decide)
  have hend : ∀ p, (p = x ∨ p = y) → colAt r U p ∉ expFam := by
    intro p hp
    have g1 := s1 p hp U (by omega) le_rfl
    have g2 := s2 p hp U l3 le_rfl
    have g3 := s3 p hp
    revert g1 g2 g3; generalize colAt r U p = c; revert c; decide
  exact (E.ex U (by omega) le_rfl).elim (hend x (Or.inl rfl)) (hend y (Or.inr rfl))

/-- **An expansion does not last `7` epochs.** -/
theorem exp_lt_seven (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) {t u : ℕ}
    (ht : T ≤ t) (hep : r.EpochsOn d.crashedᶜ 7 t u) :
    ∃ t', t ≤ t' ∧ t' ≤ u ∧ ¬ ExpT r x y t' := by
  obtain ⟨u1, e1, u2, e2, u3, e3, u4, e4, u5, e5, u6, e6, u7, e7, h0⟩ := hep
  have h0 : u7 ≤ u := h0
  have l1 := e1.1; have l2 := e2.1; have l3 := e3.1; have l4 := e4.1
  have l5 := e5.1; have l6 := e6.1; have l7 := e7.1
  by_contra! hn
  obtain ⟨c, R, e, E⟩ := er_of h hadm ht (by omega : t ≤ u7) (fun v a b => hn v a (by omega))
  have sub : ∀ a b, t ≤ a → b ≤ u7 → ER r x y T c R e a b := fun a b ha hb =>
    ⟨E.le.trans ha, fun v g1 g2 => E.ex v (by omega) (by omega),
      fun v g1 g2 => E.aux v (by omega) (by omega), fun v g1 g2 => E.high v (by omega) (by omega)⟩
  have hw : ∀ v, u2 ≤ v → v ≤ u7 → ∀ p q, Ord x y p q → ¬ W0 r p q v := by
    intro v a b p q ho
    exact mono_fwd (s := t) (U := u7) (Q := fun v => ¬ W0 r p q v)
      (fun w a b g g' => g (w0_back h hadm E a b ho g')) u2 v (by omega) a b
      (stageA h hadm (sub t u2 le_rfl (by omega)) e1 e2 ho)
  have hD := stageB h hadm (sub u2 u4 (by omega) (by omega)) e3 e4 fun v a b => hw v a (by omega)
  exact stageC h hadm (sub u4 u7 (by omega) le_rfl) e5 e6 e7 (fun v a b => hw v (by omega) b) hD

/-- One step during an expansion keeps the waiting robots in place and the placed robots placed. -/
theorem exp_om_step (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t)
    (hx : ExpT r x y t) (l : Fin k) :
    (Om r t l → Om r (t + 1) l ∧ r.posAt (t + 1) l = r.posAt t l) ∧
      (colAt r (t + 1) l ∈ PhaseCertNoDead.vFam ↔ colAt r t l ∈ PhaseCertNoDead.vFam) := by
  have key : Om r t l → Om r (t + 1) l ∧ r.posAt (t + 1) l = r.posAt t l := by
    intro hom
    refine ⟨?_, PhaseCertNoDead.still_pos r t l fun z hz => offmid_pending inst r d hadm t l z hom hz⟩
    rcases PhaseCertArrExp.rstep inst r d hadm t l with ⟨-, g, -⟩ | ⟨-, -, -, g, -⟩ |
      ⟨-, a, cf, g1, -, -, g2, σ, hσ, g3, -⟩ | ⟨-, -, -, -, -, g, -⟩ | ⟨-, -, -, -, g, -⟩
    · unfold Om; rw [g]; exact hom
    · unfold Om; rw [g]; exact hom
    · have hnd := ((h.W ht).2.2.2.2.2.2.2.2.2.2.2.1 hx l).2 a cf g1 hom σ hσ
      rw [← g3] at hnd
      have hout : colAt r (t + 1) l ∈
          ({cOff, cMid, cAlign1, cMv1, cAlign1o} : Finset Col) ∪ candFam ∪ pivFam := by
        rw [g3, g2]; exact al_off_out _ _ _ hom
      have hl : l ≠ x ∧ l ≠ y := by
        have k1 : ∀ c : Col, (c = cOff ∨ c = cMid) → c ∉ pivFam := by decide
        exact ⟨fun g => k1 _ hom (h.pv ht (Or.inl g)), fun g => k1 _ hom (h.pv ht (Or.inr g))⟩
      have hent := h.2.1 (t + 1) (t + 1) le_rfl l (by simp [hl.1, hl.2])
      have k2 : ∀ c : Col, c ∈ ({cOff, cMid, cAlign1, cMv1, cAlign1o} : Finset Col) ∪ candFam ∪ pivFam →
          c ∉ candFam ∪ pivFam → c ∉ ({cAlign1, cMv1, cAlign1o} : Finset Col) → (c = cOff ∨ c = cMid) := by
        decide
      exact k2 _ hout hent hnd
    · unfold Om; rw [g]; exact hom
    · unfold Om; rw [g]; exact hom
  refine ⟨key, fun g => ?_, fun g => PhaseCertNoDead.v_stay inst r d hadm t l g _ (by omega)⟩
  have k1 : ∀ c : Col, c ∈ PhaseCertNoDead.vFam → c ∉ pivFam ∧ ¬ (c = cOff ∨ c = cMid) := by decide
  rcases exp_cls h ht hx l with g' | ⟨g', -⟩ | g'
  · exact absurd (h.pv (by omega) g') (k1 _ g).1
  · exact g'
  · exact absurd (key g').1 (k1 _ g).2

/-- **The state right after an expansion**: a quiet time with the doubled radius, and free space on
both sides. -/
theorem exp_exit (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t)
    (hX : PhaseCertArrExp.AuxW r x y T t c R e) (hx : ExpT r x y t) (hn : ¬ ExpT r x y (t + 1)) :
    Quiet r x y (t + 1) ∧ cxAt r x y (t + 1) = c ∧ radAt r x y (t + 1) = 2 * R ∧
      ∀ a : ℝ, (a = 1 ∨ a = -1) → Low r x y T (t + 1) a := by
  have hT1 : T ≤ t + 1 := by omega
  have hw1 : ∀ p, (p = x ∨ p = y) → Wt (colAt r (t + 1) p) := fun p hp =>
    (pf_or (h.pv hT1 hp)).resolve_right fun g => hn (by
      rcases hp with rfl | rfl
      exacts [Or.inl g, Or.inr g])
  have k0 : ∀ c : Col, Wt c → c ∉ expFam := by unfold Wt; decide
  -- the pivot that acts
  obtain ⟨p, q, ho, hp⟩ : ∃ p q, Ord x y p q ∧ colAt r t p ∈ expFam := by
    rcases hx with g | g
    exacts [⟨x, y, Or.inl ⟨rfl, rfl⟩, g⟩, ⟨y, x, Or.inr ⟨rfl, rfl⟩, g⟩]
  obtain ⟨hev, hp2, u, O, hout⟩ := (src hadm t p).resolve_left fun g => k0 _ (hw1 p ho.pl) (g ▸ hp)
  have hpx : colAt r t p = cExpanded := by
    have hw := hw1 p ho.pl
    rw [hout] at hw
    rcases PhaseCertArrExp.ra_pf_src _ _ _ hw (h.pv ht ho.pl) with g | g | g
    · exact absurd hp (k0 _ (Or.inl g))
    · exact absurd hp (k0 _ (Or.inr g))
    · exact g
  have hother : ∀ l, l ≠ p → r.posAt (t + 1) l = r.posAt t l ∧ colAt r (t + 1) l = colAt r t l := by
    intro l hl
    obtain ⟨g1, g2, -⟩ := PhaseCertArrExp.rstep_other inst r d hadm t l
      (by rw [hev]; intro g; cases g) (by rw [hev]; intro g; injection g with g; exact hl g.symm)
      (by intro z g; rw [hev] at g; cases g) (by rw [hev]; intro g; cases g)
    exact ⟨g1, g2⟩
  have hq2 := hother q (ho.ne h.ne).symm
  have hqw : Wt (colAt r t q) := by rw [← hq2.2]; exact hw1 q ho.pr
  obtain ⟨⟨hR, he, hP, hB⟩, -, -, -, -, hX6, -⟩ := hX
  obtain ⟨ep, hep⟩ := ho.sel e
  have f1 := (hP p q ep hep).2.2.2.2.1 hpx
  have f2 : -ep * (r.posAt t q 0 - c) = 2 * R := by
    have hsw : (q = x ∧ p = y ∧ -ep = e) ∨ (q = y ∧ p = x ∧ -ep = -e) := PhaseCertArrExp.sel_swap hep
    rcases (hP q p (-ep) hsw).2.2.2.2.2 hqw with ⟨-, g⟩ | ⟨g, -⟩
    · rw [hpx] at g; exact absurd g (by decide)
    · exact g
  have hep1 := PhaseCertArrExp.sel_ep he hep
  rw [← hp2] at f1
  rw [← hq2.1] at f2
  have hcr : cxAt r x y (t + 1) = c ∧ radAt r x y (t + 1) = 2 * R := by
    obtain ⟨g1, g2⟩ := PhaseCertArrExp.hp_mid hep1 (by linarith) f1 f2
    unfold cxAt radAt
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨g1, g2⟩
    · exact ⟨by rw [add_comm]; exact g1, by rw [abs_sub_comm]; exact g2⟩
  have hnE : ¬ ExpT r x y (t + 1) := hn
  have hQ : Quiet r x y (t + 1) := by
    refine ⟨fun l hl => ?_, not_or.1 hnE⟩
    have k1 : ∀ c : Col, c ∈ movingS → c ∉ pivFam ∧ ¬ (c = cOff ∨ c = cMid) ∧
        (c ∈ PhaseCertNoDead.vFam → c = cEmove) := by decide
    obtain ⟨g1, g2, g3⟩ := k1 _ hl
    rcases exp_cls h ht hx l with g | ⟨g, -⟩ | g
    · exact g1 (h.pv hT1 g)
    · exact hnE ((h.W hT1).1 l (g3 ((exp_om_step h hadm ht hx l).2.2 g)))
    · exact g2 ((exp_om_step h hadm ht hx l).1 g).1
  refine ⟨hQ, hcr.1, hcr.2, fun a _ v hv _ => ?_⟩
  have hvp : v ≠ p := by
    rintro rfl
    have := h.pv hT1 ho.pl
    rw [hv] at this; exact absurd this (by decide)
  obtain ⟨g1, g2⟩ := hother v hvp
  have := (hX6 v (by rw [← g2, hv]; decide)).1
  rw [hcr.2, g1]; linarith

/-- **(M2) Expansion progress.**  From any time `t ≥ T` at which a pivot shows an expansion colour,
within `7` epochs there is a first time `t'` at which no pivot does; `t'` is quiet, the radius has
doubled (`R` is the radius of the old circle), both sides have free space, no waiting robot has
moved, and exactly the same robots are placed. -/
theorem expansion_ends (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) {t u : ℕ}
    (ht : T ≤ t) (hx : ExpT r x y t) (hep : r.EpochsOn d.crashedᶜ 7 t u) :
    ∃ t' c R e, t < t' ∧ t' ≤ u ∧ (∀ v, t ≤ v → v < t' → ExpT r x y v) ∧
      PhaseCertArrExp.AuxW r x y T t c R e ∧ Quiet r x y t' ∧
      cxAt r x y t' = c ∧ radAt r x y t' = 2 * R ∧ FreeV r t' ∧
      (∀ a : ℝ, (a = 1 ∨ a = -1) → Low r x y T t' a) ∧
      (∀ l, Om r t l → Om r t' l ∧ r.posAt t' l = r.posAt t l) ∧
      ∀ l, colAt r t' l ∈ PhaseCertNoDead.vFam ↔ colAt r t l ∈ PhaseCertNoDead.vFam := by
  classical
  have hex : ∃ t', t ≤ t' ∧ ¬ ExpT r x y t' := by
    obtain ⟨t', a, -, b⟩ := exp_lt_seven h hadm ht hep; exact ⟨t', a, b⟩
  obtain ⟨t1, a1, a2, a3⟩ := exp_lt_seven h hadm ht hep
  obtain ⟨b1, b2⟩ := Nat.find_spec hex
  have bm : ∀ v, t ≤ v → v < Nat.find hex → ExpT r x y v := fun v g1 g2 => by
    by_contra hn; exact Nat.find_min hex g2 ⟨g1, hn⟩
  have bl : Nat.find hex ≤ t1 := Nat.find_min' hex ⟨a1, a3⟩
  generalize Nat.find hex = t' at b1 b2 bm bl
  obtain ⟨v, rfl⟩ : ∃ v, t' = v + 1 := by
    rcases t' with _ | v
    · exact absurd (by obtain rfl : t = 0 := by omega
                       exact hx) b2
    · exact ⟨v, rfl⟩
  have htv : t ≤ v := by
    rcases Nat.lt_or_ge v t with g | g
    · obtain rfl : t = v + 1 := by omega
      exact absurd hx b2
    · exact g
  obtain ⟨c, R, e, E⟩ := er_of h hadm ht htv (fun w g1 g2 => bm w g1 (by omega))
  obtain ⟨g1, g2, g3, g4⟩ := exp_exit h hadm (ht.trans htv) (E.aux v htv le_rfl) (E.ex v htv le_rfl) b2
  have hom : ∀ w, t ≤ w → w ≤ v + 1 → ∀ l, (Om r t l → Om r w l ∧ r.posAt w l = r.posAt t l) ∧
      (colAt r w l ∈ PhaseCertNoDead.vFam ↔ colAt r t l ∈ PhaseCertNoDead.vFam) := by
    intro w hw
    induction w, hw using Nat.le_induction with
    | base => intro _ l; exact ⟨fun g => ⟨g, rfl⟩, Iff.rfl⟩
    | succ w hw ih =>
      intro hwv l
      obtain ⟨i1, i2⟩ := ih (by omega) l
      obtain ⟨j1, j2⟩ := exp_om_step h hadm (ht.trans hw) (bm w hw (by omega)) l
      exact ⟨fun g => ⟨(j1 (i1 g).1).1, (j1 (i1 g).1).2.trans (i1 g).2⟩, j2.trans i2⟩
  exact ⟨v + 1, c, R, e, by omega, by omega, bm, E.aux t le_rfl htv, g1, g2, g3,
    (freeV_iff h (by omega)).2 ⟨1, Or.inl rfl, g4 1 (Or.inl rfl)⟩, g4,
    fun l => (hom (v + 1) (by omega) le_rfl l).1, fun l => (hom (v + 1) (by omega) le_rfl l).2⟩

/-- Right after an expansion no `off`/`mid` robot holds an aligning output. -/
theorem exit_noAl (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t)
    (hx : ExpT r x y t) (hn : ¬ ExpT r x y (t + 1)) : NoAl r (t + 1) := by
  intro l hl c z hh hal
  have hev : ∃ p, r.ev t = .compute p := by
    by_contra hne
    have hs : ∀ p, colAt r (t + 1) p = colAt r t p := fun p =>
      (src hadm t p).resolve_right fun g => hne ⟨p, g.1⟩
    apply hn; unfold ExpT; rw [hs, hs]; exact hx
  obtain ⟨p, hev⟩ := hev
  rcases rob_step inst r d hadm t l with ⟨-, h2, h3, -⟩ | ⟨g, -⟩ |
      ⟨-, _, _, -, -, -, -, -, h3⟩ | ⟨-, _, -, -, -, -, -, -, h3⟩
  · obtain ⟨a, cf, σ, g1, hσ, g2, -⟩ := (h3 c z).1 hh
    have hom : Om r t l := by unfold Om; rw [← h2]; exact hl
    have hnd := ((h.W ht).2.2.2.2.2.2.2.2.2.2.2.1 hx l).2 a cf g1 hom σ hσ
    rw [← g2] at hnd
    rcases hal with rfl | rfl <;> exact hnd (by decide)
  · rw [hev] at g; cases g
  · exact absurd hh (h3 c z)
  · exact absurd hh (h3 c z)

/-- An expansion that starts with a robot of the highest waiting line on a half window ends with
`HBlock` on that side and no held aligning output: the hypotheses of `pivots_hold_hblock`. -/
theorem expansion_ends_hb (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) {t u : ℕ}
    (ht : T ≤ t) (hx : ExpT r x y t)
    (hc : ∀ p q, Ord x y p q → colAt r t p = cExpansion ∨ (Wt (colAt r t p) ∧ colAt r t q = cExpansion))
    {s : ℝ} (hs : s = 1 ∨ s = -1) {m : Fin k} (hm : colAt r t m ∈ waitingCol)
    (hmy : ∀ w, colAt r t w ∈ waitingCol → r.posAt t w 1 ≤ r.posAt t m 1)
    (h0 : 0 < s * (r.posAt t m 0 - cxAt r x y t))
    (h1 : s * (r.posAt t m 0 - cxAt r x y t) < radAt r x y t)
    (hep : r.EpochsOn d.crashedᶜ 7 t u) :
    ∃ t', t < t' ∧ t' ≤ u ∧ Quiet r x y t' ∧ HBlock (fullV r t') s ∧ NoAl r t' := by
  obtain ⟨t', c, R, e, a1, a2, a9, hX, a3, a4, a5, -, a6, a7, a8⟩ := expansion_ends h hadm ht hx hep
  obtain ⟨e1, e2⟩ := exp_R hX hc
  have hback : ∀ l, colAt r t' l ∈ waitingCol → Om r t l := by
    intro l hl
    have k1 : ∀ c : Col, c ∈ waitingCol → c ∉ pivFam ∧ c ∉ PhaseCertNoDead.vFam := by decide
    rcases exp_cls h ht hx l with g | ⟨g, -⟩ | g
    · exact absurd (h.pv (by omega) g) (k1 _ hl).1
    · exact absurd ((a8 l).2 g) (k1 _ hl).2
    · exact g
  have hmO : Om r t m := by
    have k1 : ∀ c : Col, c ∈ waitingCol → c ∉ pivFam ∧ c ∉ PhaseCertNoDead.vFam := by decide
    rcases exp_cls h ht hx m with g | ⟨g, -⟩ | g
    · exact absurd (h.pv ht g) (k1 _ hm).1
    · exact absurd g (k1 _ hm).2
    · exact g
  have hal : NoAl r t' := by
    obtain ⟨v, rfl⟩ : ∃ v, t' = v + 1 := ⟨t' - 1, by omega⟩
    exact exit_noAl h hadm (by omega) (a9 v (by omega) (by omega)) (fun g => g.elim a3.2.1 a3.2.2)
  refine ⟨t', a1, a2, a3, (hb_full h (by omega) a3 hs).2 ⟨a6 s hs, m, om_wait (a7 m hmO).1, ?_, ?_, ?_⟩, hal⟩
  · intro w hw
    rw [(a7 m hmO).2, (a7 w (hback w hw)).2]
    exact hmy w (om_wait (hback w hw))
  · rw [(a7 m hmO).2, a4, ← e1]; exact h0
  · have hR := hX.1.1
    rw [e1, e2] at h1
    rw [(a7 m hmO).2, a4, a5]; linarith

/-! ### The results in the setting of the stubs -/

/-- `Arranged.placed`, copied. -/
noncomputable def placedN {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) :
    ℕ := (Finset.univ.filter (fun l => colAt r t l ∈ ({cVertex, cEmove} : Finset Col))).card

/-- The first clause of `Arranged.ArrangedReady` (`Pivots.PivotsReady`) at `t`. -/
def PReady {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k) (t : ℕ) :
    Prop :=
  a ≠ b ∧ colAt r t a = cPivot ∧ colAt r t b = cPivot ∧ r.posAt t a 1 = r.posAt t b 1 ∧
    ∀ l, l ≠ a → l ≠ b →
      (colAt r t l = cOff ∨ colAt r t l = cMid) ∧ r.posAt t l 1 + 8 < r.posAt t a 1

/-- A dodging colour. -/
def Mv {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) : Prop :=
  ∃ l, colAt r t l = cMv1 ∨ colAt r t l = cMv2 ∨ colAt r t l = cMv3 ∨ colAt r t l = cMv4

/-- The quiet condition `hq` of the stubs. -/
def QuietAB {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k) (t : ℕ) :
    Prop := (∀ l, colAt r t l ∉ movingS) ∧ Wt (colAt r t a) ∧ Wt (colAt r t b)

theorem mv_iff : ¬ Mv r t ↔ ∀ l, colAt r t l ∉ mvFam := by
  have k1 : ∀ c : Col, c ∈ mvFam ↔ (c = cMv1 ∨ c = cMv2 ∨ c = cMv3 ∨ c = cMv4) := by decide
  unfold Mv; push Not
  refine forall_congr' fun l => ?_
  rw [k1]; push Not; rfl

theorem epoch_left {C : Set (Fin k)} {a b u : ℕ} (hab : a ≤ b) (h : r.EpochOn C b u) :
    r.EpochOn C a u :=
  ⟨hab.trans h.1, fun i hi => (h.2 i hi).imp id
    fun ⟨m, c, h1, h2⟩ => ⟨m, c, hab.trans h1, h2⟩⟩

end

/-- **The certificate from any pivot-ready time.** -/
theorem live_cert (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ : ℕ) (hP : PReady r a b t₀) :
    ∃ x y T, T ≤ t₀ ∧ Cert r x y T ∧ Ord x y a b := by
  obtain ⟨hab, ha, hb, hy, hoth⟩ := hP
  have hr0 : ReadyS1 r t₀ := ⟨a, b, hab, ha, hb, hy, hoth⟩
  obtain ⟨x, y, T, -, -, hmin, hinv, hent, hwin⟩ :=
    PhaseCertArranged.cert_window k inst hk hinj hfat r d hadm ⟨t₀, hr0⟩
  have hT : T ≤ t₀ := not_lt.1 fun h => hmin t₀ h hr0
  have hmem : ∀ l, colAt r t₀ l = cPivot → l = x ∨ l = y := by
    intro l hl
    by_contra hn
    exact hent t₀ t₀ le_rfl l (by simpa using hn) (by rw [hl]; decide)
  refine ⟨x, y, T, hT, ⟨hinv, hent, hwin, fun t ht => ?_⟩, ?_⟩
  · exact PhaseCertNoDead.no_dead_state k inst hk hinj hfat r d hadm x y T t ht (fun s _ => hinv s)
      hmin (fun s g _ => (hwin s g).2) (fun s g _ => (hwin s g).1) (hent t)
  · rcases hmem a ha with rfl | rfl <;> rcases hmem b hb with rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hab

section

variable {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y a b : Fin k} {t : ℕ}

theorem quiet_ab (ho : Ord x y a b) : QuietAB r a b t → Quiet r x y t := by
  have k0 : ∀ c : Col, Wt c → c ∉ expFam := by unfold Wt; decide
  rintro ⟨h1, h2, h3⟩
  refine ⟨h1, ?_⟩
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨k0 _ h2, k0 _ h3⟩, ⟨k0 _ h3, k0 _ h2⟩]

theorem ab_quiet {T : ℕ} (h : Cert r x y T) (ht : T ≤ t) (ho : Ord x y a b) (hq : Quiet r x y t) :
    QuietAB r a b t := by
  have k1 : ∀ p, (p = x ∨ p = y) → Wt (colAt r t p) := fun p hp =>
    (pf_or (h.pv ht hp)).resolve_right (by rcases hp with rfl | rfl; exacts [hq.2.1, hq.2.2])
  exact ⟨hq.1, k1 a ho.pl, k1 b ho.pr⟩

end

/-- **Corrected `pivots_hold`** (#3601): with `HBlock` on one side `s = ±1` of the whole configuration
at the quiet time `t₁`, and no `off`/`mid` robot holding an aligning output, **one** epoch suffices:
a robot dodges, or from a time `t'` on, as long as no robot dodges, both pivots show `pivot`, no
robot shows a colour of `movingS`, and `HBlock` holds on the same side. -/
theorem pivots_hold_hblock (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ : ℕ) (hP : PReady r a b t₀)
    (t₁ : ℕ) (ht₁ : t₀ ≤ t₁) (s : ℝ) (hs : s = 1 ∨ s = -1) (hB : HBlock (fullV r t₁) s)
    (hq : QuietAB r a b t₁) (hal : NoAl r t₁) :
    ∀ u U, t₁ ≤ u → r.EpochsOn d.crashedᶜ 1 u U →
      ∃ t', t₁ ≤ t' ∧ t' ≤ U ∧ (Mv r t' ∨
        ∀ t, t' ≤ t → (∀ t'', t' ≤ t'' → t'' ≤ t → ¬ Mv r t'') →
          (∀ l, colAt r t l ∉ movingS) ∧ colAt r t a = cPivot ∧ colAt r t b = cPivot ∧
            HBlock (fullV r t) s) := by
  intro u U hu hep
  obtain ⟨u1, he, h0⟩ := hep
  have h0 : u1 ≤ U := h0
  have hu1 := he.1
  obtain ⟨x, y, T, hT, h, ho⟩ := live_cert k inst hk hinj hfat r d hadm a b t₀ hP
  by_cases hm : ∃ t', t₁ ≤ t' ∧ t' ≤ u1 ∧ Mv r t'
  · obtain ⟨t', g1, g2, g3⟩ := hm
    exact ⟨t', g1, by omega, Or.inl g3⟩
  push Not at hm
  refine ⟨u1, by omega, h0, Or.inr fun t ht hnm => ?_⟩
  have hq' := quiet_ab ho hq
  have hT1 : T ≤ t₁ := by omega
  obtain ⟨g1, g2, g3, g4, -⟩ := hold_of_hb h hadm hT1 hs hq' ((hb_full h hT1 hq' hs).1 hB) hal hu he t ht
    (fun v c1 c2 => mv_iff.1 (by
      rcases Nat.lt_or_ge v u1 with g | g
      · exact hm v c1 (by omega)
      · exact hnm v g c2))
  refine ⟨g1.1, ?_, ?_, (hb_full h (by omega) g1 hs).2 g4⟩
  · rcases ho.pl with rfl | rfl <;> assumption
  · rcases ho.pr with rfl | rfl <;> assumption

/-- **The conclusion of the stub `pivots_hold` fails on every stranded run** (#3601).  Suppose that
from `t₁` until one epoch after `W` no robot dodges and no robot is placed, and `HBlock` holds on
neither side.  Then there is no `t' ≤ W` as the stub claims (its conclusion is copied, with
`Arranged.fullView`, `FreeAt`, `placed` unfolded): its last outcome forces `HBlock` at `t'`
(`hold_needs_hb`), because the pivot of the free side takes a new *Look* and turns `prefree`. The
hypotheses of the stub do not exclude such a run: they ask for free space on *some* side and an
`off` robot on *some* half window.  That such a run is reachable from a legal start is NOT proved. -/
theorem pivots_hold_fails (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ : ℕ) (hP : PReady r a b t₀)
    (t₁ W U : ℕ) (ht₁ : t₀ ≤ t₁) (hW : r.EpochOn d.crashedᶜ W U)
    (hstr : ∀ v, t₁ ≤ v → v ≤ U → ¬ Mv r v ∧ placedN r v = placedN r t₁ ∧
      ∀ s : ℝ, (s = 1 ∨ s = -1) → ¬ HBlock (fullV r v) s) :
    ¬ ∃ t', t₁ ≤ t' ∧ t' ≤ W ∧ ((placedN r t₁ < placedN r t' ∨ Mv r t') ∨
      (FreeV r t' ∧ (∃ (c : Fin k) (s : ℝ), colAt r t' c = cOff ∧
          (r.posAt t' c, cOff) ∈ hwin (fullV r t') s) ∧ QuietAB r a b t' ∧
        (∀ t, t' ≤ t → (∀ t'', t' ≤ t'' → t'' ≤ t → placedN r t'' = placedN r t' ∧ ¬ Mv r t'') →
          (∀ l, colAt r t l ∉ movingS) ∧ colAt r t a = cPivot ∧ colAt r t b = cPivot ∧ FreeV r t ∧
            ∃ (c : Fin k) (s : ℝ), colAt r t c = cOff ∧
              (r.posAt t c, cOff) ∈ hwin (fullV r t) s))) := by
  rintro ⟨t', g1, g2, (g3 | g3) | ⟨g3, ⟨w, -, hw, -⟩, hq, hold⟩⟩
  · have hWU := hW.1
    rw [(hstr t' g1 (by omega)).2.1] at g3; exact lt_irrefl _ g3
  · have hWU := hW.1
    exact (hstr t' g1 (by omega)).1 g3
  have hWU := hW.1
  obtain ⟨x, y, T, hT, h, ho⟩ := live_cert k inst hk hinj hfat r d hadm a b t₀ hP
  have hTt : T ≤ t' := by omega
  have hh : ∀ t, t' ≤ t → t ≤ U →
      (∀ l, colAt r t l ∉ movingS) ∧ colAt r t x = cPivot ∧ colAt r t y = cPivot := by
    intro t c1 c2
    obtain ⟨e1, e2, e3, -⟩ := hold t c1 fun v c3 c4 =>
      ⟨by rw [(hstr v (by omega) (by omega)).2.1, (hstr t' g1 (by omega)).2.1],
        (hstr v (by omega) (by omega)).1⟩
    refine ⟨e1, ?_⟩
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨e2, e3⟩, ⟨e3, e2⟩]
  obtain ⟨s, hs, hB⟩ := hold_needs_hb h hadm hTt (epoch_left g2 hW) hh
    ⟨w, by rw [hw]; decide⟩ g3
  exact (hstr t' g1 (by omega)).2.2 s hs ((hb_full h hTt (quiet_ab ho hq) hs).2 hB)

/-- **(M2) in the setting of the stubs**: from a pivot with an expansion colour, within `7` epochs a
quiet time with free space on some side is reached, with the same number of placed robots and every
`off`/`mid` robot in its place.  This is the expansion branch of #3597, #3600, #3627 and #3630. -/
theorem expansion_progress (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ : ℕ) (hP : PReady r a b t₀)
    (t₁ : ℕ) (ht₁ : t₀ ≤ t₁) (hx : colAt r t₁ a ∈ expFam ∨ colAt r t₁ b ∈ expFam) :
    ∀ u U, t₁ ≤ u → r.EpochsOn d.crashedᶜ 7 u U →
      ∃ t', t₁ ≤ t' ∧ t' ≤ U ∧ FreeV r t' ∧ QuietAB r a b t' ∧ placedN r t' = placedN r t₁ ∧
        ∀ l, (colAt r t₁ l = cOff ∨ colAt r t₁ l = cMid) →
          (colAt r t' l = cOff ∨ colAt r t' l = cMid) ∧ r.posAt t' l = r.posAt t₁ l := by
  intro u U hu hep
  obtain ⟨x, y, T, hT, h, ho⟩ := live_cert k inst hk hinj hfat r d hadm a b t₀ hP
  have hx' : ExpT r x y t₁ := by
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hx, hx.symm]
  have hep' : r.EpochsOn d.crashedᶜ 7 t₁ U := by
    obtain ⟨u1, h1, h2⟩ := hep; exact ⟨u1, epoch_left hu h1, h2⟩
  obtain ⟨t', c, R, e, a1, a2, -, -, a3, -, -, a4, -, a5, a6⟩ :=
    expansion_ends h hadm (by omega) hx' hep'
  refine ⟨t', a1.le, a2, a4, ab_quiet h (by omega) ho a3, ?_, a5⟩
  unfold placedN
  exact congrArg Finset.card (Finset.filter_congr fun l _ => a6 l)

/-- **(M1) in the setting of the stubs**: no pivot shows `pivot` with a held locked view while
`FreeAt` holds. -/
theorem no_old_locked_view (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ : ℕ) (hP : PReady r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (p : Fin k) (hp : p = a ∨ p = b) (hc : colAt r t p = cPivot)
    (adv : PlaneAdv k) (cf : Fin k → P × Col) (hph : (r.state t).phase p = .looked adv cf) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hlk : LockedView (flipO σ (gviewF cf p))) : ¬ FreeV r t := by
  obtain ⟨x, y, T, hT, h, ho⟩ := live_cert k inst hk hinj hfat r d hadm a b t₀ hP
  exact locked_not_free h hadm (by omega) (by rcases hp with rfl | rfl; exacts [ho.pl, ho.pr])
    hc hph hσ hlk

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLiveEpoch
