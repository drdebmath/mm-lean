module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificate

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): the arranged phase from the phase certificate

Hub task #6198 (design prerequisite of #924).  `Arranged.arranged_holds` (#3416) and its pieces
`ArrangedStep*` start from an arbitrary time `t₀` with `ReadyAt r a b t₀`.  The phase certificate
(`PhaseCertificate.cert_run`, #3721) gives `ArrInvW` from the *first* ready time `T` of the run.

**The two cuts are related** (the question of the task: yes, no counterexample).  `ReadyAt` at `t₀`
gives `ReadyS1 r t₀`, so `T ≤ t₀` and the certificate is in its post-ready phase at `t₀`
(`phaseQ_post`).  By the entrant clause its two pivots are `a`, `b`, in some order (`arrInv_swap`).
`ArrInv` with base `T` gives `ArrInv` with base `t₀` (`arrInv_rebase`): the pivots have the same height
and sides at `T` and `t₀`; the snapshot clause holds from every base (`snap_since`); the one clause
that a later base makes stronger is the last one of `ExpPart` (robots `off`/`mid` *since the base*), and
it is vacuous, because such a robot has not moved since `t₀`, where it was more than `8` below `L_p`.
Only the first clause of `ReadyAt` (= `Pivots.PivotsReady`) is used.  The gap `14`, the snapshot
clause (a) and the pending-move clause (b) of `ReadyAt` / `Arranged.ArrangedReady`, and the global
`hU`, are not needed (`arrInv_of_pivots`).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.3-3.5 (first ready cut, one order of the pivots for the whole run) | `cert_window` | PROVED |
| (auxiliary) order of the pivots, change of the base time | `arrInv_swap`, `arrInv_rebase` | PROVED |
| [Bhagat2024Fat] §3.4-3.5, Lemmas 3.1, 3.6-3.15 (auxiliary invariant from any pivot cut / any `ReadyAt` time) | `arrInv_of_pivots`, `arrInv_of_ready` | PROVED |
| the same, statement of `Arranged.arranged_holds` (#3416) and `arranged_holds_of_ready` | `arranged_holds_cert` | PROVED |

## Stubs replaced (same statements; the migration itself is not done here)

| stub | replaced by |
|---|---|
| `ArrangedStepRest.step_rest_bounded`, `step_rest` (#3622) | `step_rest_cert` |
| `ArrangedStepDodge.step_dodge_bounded`, `step_dodge` (#3623) | `step_dodge_cert` |
| `ArrangedStepExp.step_exp_bounded`, `step_exp` (#3624) | `step_exp_cert` |
| `ArrangedStepLook.step_look_bounded`, `step_look` (#3626) | `step_look_cert` |
| `Arranged.arranged_holds`, `arranged_holds_of_ready` (#3416) | `arranged_holds_cert` (or `Arranged.ar_of_inv` of `arrInv_of_ready`) |
| induction over the four stubs in `ExpandPlacingAlign`, `ExpandPlacingAlignSees` | `arrInv_of_ready` |

`Arranged` can import this file: the certificate imports neither `Arranged` nor an `ArrangedStep*`
stub.  `arranged_holds_cert` therefore has `ArrangedAt`, `vertFam`, `ArrangedReady` unfolded.

## The liveness stubs (Final*, Place*, Expand*): which certificate clause gives the missing fact

Reading of the finding notes, NOT proofs: none of these stubs is proved here.  All `Win` clauses are
available at every `t ≥ T` by `cert_window`, with `lpY r x T = lpY r a t₀`.

| stub | fact named in its finding | in the certificate | still missing |
|---|---|---|---|
| #3634 `emove_exp` | an `emove` robot only while a pivot expands | `EmoveExp` (clause of `Win`) is the conclusion itself | nothing |
| #3635 `placing_free` | a `free` pivot with both arcs full | `FreeSide`: with a `free` pivot one side has every `vertex` robot `4` below the top; with `radAt ≥ 7` (`PivPart`) this is `FreeAt`, against `hnf` (paper argument) | the short lemma `FreeSide → FreeAt`; no epoch count |
| #3627 `FinalSettle.settle` | clause (H), dead state with every robot placed | `PhaseCertNoDead.no_dead_state`, premises from `cert_window`; it applies at every later time, since placed robots stay placed | liveness: a running `pivot moving`/`expanded` phase ends, `emove` turns `vertex`, within the epochs |
| #3597, #3600 `settle` | an `expansion` entered from an old view while `FreeAt` holds; the expansion ends | only its neighbours: `ExpNoDodge`, `ExpNoAlign`, `ExpNoFree`, `EmoveExp`, `ExpSight`; origin by `expansion_origin` | (M1) and (M2) below; for #3600 also that the `off` robot stays on the half window |
| #3598 `free_step` | dead state: `mid` robot on the half window of a full side | not a clause: rule (xiii) of `Program` (`HBlock`) removes this fixed point; `LandedLow` (`PrefreeInv`, by `PrefreeWindow.al_window`) keeps the side of a landed robot free | (M3) for the `off`/`mid` robots; old aligning views are dated by `AlignHist` (2) and `SelHist`, their use-up in one epoch is not proved |
| #3599 `go_step` | the same state with a `free` pivot | as #3598; `FreeInv` (no dodger while a pivot is `free`) | (M3) for the selecting robot, and the epoch count |
| #3601 `pivots_hold` | old `expansion` view; view against whole configuration | pivots: `PrefreeInv.vert_sight` (a pivot sees every `vertex` robot if nobody dodges and no pivot expands) | (M1), (M3); the statement itself is doubtful, see below |
| #3602 `go_step` | robot stranded on the half window of a full side | not a clause: rule (xiii); in that state a pivot now turns `prefree`, against `hhold` (paper argument) | (M3) for the nearest robot of the half window |
| #3630 `grow_step` | height of `vertex` robots at most `lpY + R0`; sight | height: clause `X6` of `PhaseCertArrExp.AuxW` (`vertex`/`emove` robots and their targets at most `lpY + R - 1`, `R` the radius before the expansion); it is proved at every time inside `arr_exp` (`aux_init`, `aux_step`) but is not a clause of `Win`; a pivot sees the arc: `ExpSight` (A), (B); no `free` pivot beside an expansion: `ExpNoFree` | a statement exporting `Aux` for the window; (M2); that a `vertex` robot sees both pivots while an `emove` robot is on its way (`PrefreeInv.chord_sees` covers one circle only) |
| #3773 `piv_sym` | the centre of the expansion is not determined by `ExpPart` | at one time it is: `wo_anchor_unique` (`PhaseCertArrStepWinOff`); from `t` to `t + 1` during an expansion the same centre and radius serve: `PhaseCertArrExp.exp_keep`; two arc robots: its clause `X4`; `ArrInv` and `Inv` at every time are now available | the export of `Aux` as for #3630, and the chain over successive expansions (at entry and exit the centre is `cxAt`; waiting pivots do not move) |

* (M1) *No old locked view with free space*: if a pivot holds a view with no free space on either side,
  or shows `expansion` with both pivots still at `R0`, then `FreeAt` is false.  No clause of `Win` or
  `ArrInv` says it.
* (M2) *Expansion progress*: a bound in epochs from the first `expansion` colour to both pivots waiting
  again.  The certificate has safety clauses only, no epoch bound.
* (M3) *Sight of `off`/`mid` robots*: at a selecting *Look* the robot sees both pivots, and `FreeS` in
  its view implies `FreeS` of the whole configuration on that side.

Doubt on #3601 (paper argument, not a Lean counterexample; reachability from a legal start not
checked): its hypothesis asks for free space on *some* side and an `off` robot on *some* half window.  If
the robot is on the full side and the other side is free with an empty half window, rule (xiii) turns
the pivot of the free side `prefree` before anybody dodges, so the pivots do not hold `pivot` as the
conclusion says, and no dodge starts within `2` epochs.  Proposed hypothesis: `HBlock (fullView r t₁) s`
(robot and free space on the same side), and the same in #3600 and #3602.

Import closure: `PhaseCertificate` (waived, 22 Dec) and this file.
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArranged

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- **The arranged window with one orientation.**  `PhaseCertificate.PostQ` chooses the first ready
time and the order of the two pivots anew at every `t`.  Here both are fixed for the whole run: on an
admitted run from a legal start that has a ready cut, there are pivots `x ≠ y` and the *first* ready
time `T` such that `Win` and `ArrInvW` hold at every `t ≥ T`; `Inv` and the entrant clause hold at
every time.  These are the premises of `PhaseCertNoDead.no_dead_state` and
`PrefreeWindow.al_window`. -/
theorem cert_window (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (hr : ∃ s, ReadyS1 r s) :
    ∃ (x y : Fin k) (T : ℕ), x ≠ y ∧ ReadyS1 r T ∧ (∀ s < T, ¬ ReadyS1 r s) ∧
      (∀ t, Inv r t) ∧ (∀ t, Entrants r {x, y} t) ∧
      ∀ t, T ≤ t → Win r x y T t ∧ ArrInvW r x y T t := by
  obtain ⟨A, B, Pre, hAB, hc⟩ := cert_run k inst hk hinj hfat r d hadm
  obtain ⟨s₀, hs₀⟩ := hr
  classical
  let T := Nat.find ⟨s₀, hs₀⟩
  have hT : ReadyS1 r T := Nat.find_spec (⟨s₀, hs₀⟩ : ∃ s, ReadyS1 r s)
  have hTm : ∀ s < T, ¬ ReadyS1 r s := fun s hs => Nat.find_min (⟨s₀, hs₀⟩ : ∃ s, ReadyS1 r s) hs
  -- on every prefix the window holds from `T` on, for one of the two orders
  have key : ∀ t, T ≤ t →
      (∀ s, T ≤ s → s ≤ t → Win r A B T s ∧ ArrInvW r A B T s) ∨
        ∀ s, T ≤ s → s ≤ t → Win r B A T s ∧ ArrInvW r B A T s := by
    intro t ht
    obtain ⟨x, y, T', hset, hT't, ⟨hmin, hwin⟩, harr⟩ := phaseQ_post (hc t).2 ⟨T, ht, hT⟩
    have hw : ReadyW r x y T' := (harr T' le_rfl hT't).1
    have hr' : ReadyS1 r T' := readyS1_of_readyW r x y T' hw
    have hTT : T' = T := by
      rcases lt_trichotomy T' T with h | h | h
      · exact absurd hr' (hTm _ h)
      · exact h
      · exact absurd hT (hmin _ h)
    subst hTT
    have hxy : x ≠ y := hw.1.1
    have hx : x = A ∨ x = B := by
      have : x ∈ ({A, B} : Finset (Fin k)) := by rw [← hset]; simp
      simpa using this
    have hy : y = A ∨ y = B := by
      have : y ∈ ({A, B} : Finset (Fin k)) := by rw [← hset]; simp
      simpa using this
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl fun s h1 h2 => ⟨hwin s h1 h2, harr s h1 h2⟩
    · exact Or.inr fun s h1 h2 => ⟨hwin s h1 h2, harr s h1 h2⟩
    · exact absurd rfl hxy
  by_cases hall : ∀ t, T ≤ t → Win r A B T t ∧ ArrInvW r A B T t
  · exact ⟨A, B, T, hAB, hT, hTm, fun t => (hc t).1, fun t => (hc t).2.1, hall⟩
  · push Not at hall
    obtain ⟨t₁, ht₁, hn⟩ := hall
    refine ⟨B, A, T, hAB.symm, hT, hTm, fun t => (hc t).1, fun t => ?_, fun t ht => ?_⟩
    · rw [Finset.pair_comm]; exact (hc t).2.1
    · rcases key (max t t₁) (le_trans ht (le_max_left _ _)) with h | h
      · have h1 := h t₁ ht₁ (le_max_right _ _)
        exact absurd h1.2 (hn h1.1)
      · exact h t ht (le_max_left _ _)

/-- `ArrInv` does not depend on the order of the pivots (they have one height at the cut). -/
theorem arrInv_swap {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {T t : ℕ} (hy : r.posAt T a 1 = r.posAt T b 1) (h : ArrInv r a b T t) :
    ArrInv r b a T t := by
  have hL : lpY r b T = lpY r a T := hy.symm
  have hC : cxAt r b a t = cxAt r a b t := by unfold cxAt; rw [add_comm]
  have hRd : radAt r b a t = radAt r a b t := by unfold radAt; rw [abs_sub_comm]
  obtain ⟨h0, ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩, ⟨q1, q2, q3, q4⟩,
    ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩, hE, hS, hK⟩ := h
  refine ⟨h0, ?_, ?_, ?_, ?_, hS, hK⟩
  · unfold PivPart
    rw [hL, abs_sub_comm]
    exact ⟨p2, p1, p4, p3, by nlinarith [p5], p6, p8, p7⟩
  · unfold RestPart
    rw [hL, hC, hRd]
    exact ⟨fun l h1 h2 => q1 l h2 h1, q2, q3, fun h1 h2 => q4 h2 h1⟩
  · unfold DodgePart DodgeLow
    rw [hL, hC, hRd]
    exact ⟨fun l hl => (d1 l hl).imp_right fun h => ⟨h.1, h.2.imp_right Or.symm⟩,
      d2, d3, d4, d5, d6, d7, fun h => (d8 h).symm⟩
  · intro hx
    obtain ⟨c, R, e, hR, he, e1, e2, e3, e4, e5⟩ := hE hx.symm
    rw [hL]
    refine ⟨c, R, -e, hR, ?_, ?_, e2, ?_, ?_, e5⟩
    · rcases he with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg _)
    · intro p q ep hs
      refine e1 p q ep ?_
      rcases hs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inr ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1, h2, h3.trans (neg_neg _)⟩
    · intro hs
      refine e3 ?_
      rw [neg_neg] at hs
      rcases hs with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
    · intro l hl
      obtain ⟨g1, g2, g3⟩ := e4 l hl
      exact ⟨g2, g1, g3⟩

/-- **Moving the base time.**  From the invariant with base `T` at `t₀` and at `t ≥ t₀ ≥ T`, the
invariant with base `t₀`, when at `t₀` every `off`/`mid` robot is more than `8` below the pivots.
Only the last clause of `ExpPart` ("`off`/`mid` since the base time") needs this: with the later base
it speaks of more robots, but such a robot has not moved since `t₀` (`OffStill`), so it is still more
than `8` below `L_p`. -/
theorem arrInv_rebase {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) {a b : Fin k} {T t₀ t : ℕ}
    (hT : T ≤ t₀) (ht : t₀ ≤ t)
    (hlow : ∀ l, (colAt r t₀ l = cOff ∨ colAt r t₀ l = cMid) → r.posAt t₀ l 1 + 8 < r.posAt t₀ a 1)
    (h₀ : ArrInv r a b T t₀) (h : ArrInv r a b T t) : ArrInv r a b t₀ t := by
  have hL : lpY r a t₀ = lpY r a T := h₀.2.1.2.2.1
  have hstill : OffStill r t₀ t := by
    clear h
    induction t, ht using Nat.le_induction with
    | base => intro l _; rfl
    | succ t ht ih => exact offStill_step inst r d hadm t₀ t ht ih
  have hside := h₀.2.1.2.2.2.2.1
  obtain ⟨-, ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩, hRest, hDodge, hE, -, hK⟩ := h
  refine ⟨ht, ?_, ?_, ?_, ?_, snap_since r t₀ t ht, ?_⟩
  · unfold PivPart
    rw [hL]
    refine ⟨p1, p2, p3, p4, ?_, p6, p7, p8⟩
    by_contra hn
    have h1 := mul_pos p5 hside
    have h2 : 0 ≤ (r.posAt T a 0 - r.posAt T b 0) ^ 2 := sq_nonneg _
    nlinarith [mul_nonneg h2 (neg_nonneg.2 (not_lt.1 hn))]
  · unfold RestPart at hRest ⊢
    rw [hL]; exact hRest
  · unfold DodgePart DodgeLow at hDodge ⊢
    rw [hL]; exact hDodge
  · intro hx
    obtain ⟨c, R, e, hR, he, e1, e2, e3, e4, e5⟩ := hE hx
    rw [hL]
    refine ⟨c, R, e, hR, he, e1, e2, e3, e4, fun l hl hy => ⟨(e5 l hl hy).1, fun hs => ?_⟩⟩
    exfalso
    have h1 := hlow l (hs t₀ le_rfl ht)
    rw [hstill l hs, ← hL] at hy
    exact absurd hy (not_le.2 h1)
  · intro s i hs
    exact hK s i (hT.trans hs)

/-- **The arranged invariant from any pivot cut** ([Bhagat2024Fat] §3.4-3.5, Lemmas 3.1, 3.6-3.15).
On an admitted run from a legal start, let `t₀` be *any* time at which `a ≠ b` show `pivot` on one
horizontal line and every other robot is `off`/`mid` and more than `8` below it (the statement of
`Pivots.PivotsReady`, the first clause of `ReadyAt`).  Then `ArrInv r a b t₀` holds from `t₀` on.
Neither the gap, nor the snapshot clause of `ReadyAt`, nor a global pivot uniqueness is needed: they
come from the certificate at its first ready cut `T ≤ t₀`. -/
theorem arrInv_of_pivots (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ : ℕ)
    (hP : a ≠ b ∧ colAt r t₀ a = cPivot ∧ colAt r t₀ b = cPivot ∧
      r.posAt t₀ a 1 = r.posAt t₀ b 1 ∧ ∀ l, l ≠ a → l ≠ b →
        (colAt r t₀ l = cOff ∨ colAt r t₀ l = cMid) ∧ r.posAt t₀ l 1 + 8 < r.posAt t₀ a 1) :
    ∀ t, t₀ ≤ t → ArrInv r a b t₀ t := by
  obtain ⟨hab, ha, hb, hy, hoth⟩ := hP
  have hr0 : ReadyS1 r t₀ := ⟨a, b, hab, ha, hb, hy, hoth⟩
  obtain ⟨x, y, T, -, -, hmin, -, hent, hwin⟩ :=
    cert_window k inst hk hinj hfat r d hadm ⟨t₀, hr0⟩
  have hT : T ≤ t₀ := not_lt.1 fun h => hmin t₀ h hr0
  have hmem : ∀ l, colAt r t₀ l = cPivot → l = x ∨ l = y := by
    intro l hl
    by_contra hn
    exact hent t₀ t₀ le_rfl l (by simpa using hn) (by rw [hl]; decide)
  have hinv : ∀ s, T ≤ s → ArrInv r a b T s := by
    intro s hs
    have hw := (hwin s hs).2
    rcases hmem a ha with rfl | rfl <;> rcases hmem b hb with rfl | rfl
    · exact absurd rfl hab
    · exact hw.2
    · exact arrInv_swap hw.1.1.2.2.2.1 hw.2
    · exact absurd rfl hab
  have hlow : ∀ l, (colAt r t₀ l = cOff ∨ colAt r t₀ l = cMid) →
      r.posAt t₀ l 1 + 8 < r.posAt t₀ a 1 := by
    intro l hl
    have hne : colAt r t₀ l ≠ cPivot := by rcases hl with h | h <;> rw [h] <;> decide
    exact (hoth l (fun e => hne (e ▸ ha)) (fun e => hne (e ▸ hb))).2
  exact fun t ht => arrInv_rebase inst r d hadm hT ht hlow (hinv t₀ hT) (hinv t (hT.trans ht))

/-- **The arranged invariant from an arbitrary `ReadyAt` time** (the induction of
`Arranged.arranged_holds_of_ready`, without the `ArrangedStep*` pieces). -/
theorem arrInv_of_ready (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ : ℕ) (hR : PhaseCertificate.ReadyW r a b t₀) :
    ∀ t, t₀ ≤ t → ArrInv r a b t₀ t :=
  arrInv_of_pivots k inst hk hinj hfat r d hadm a b t₀ hR.1

/-- **The statement of `Arranged.arranged_holds`**, with `ArrangedReady` read as `ReadyAt` and
`ArrangedAt`, `vertFam` unfolded (they are defined in `Arranged`, which is to import this file):
`Arranged.arranged_holds := arranged_holds_cert …` by definitional unfolding. -/
theorem arranged_holds_cert (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (_hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : PhaseCertificate.ReadyW r a b t₀) :
    ∀ t, t₀ ≤ t →
      t₀ ≤ t ∧ colAt r t a ∈ pivFam ∧ colAt r t b ∈ pivFam ∧
      r.posAt t a 1 = r.posAt t₀ a 1 ∧ r.posAt t b 1 = r.posAt t₀ a 1 ∧
      10 ≤ |r.posAt t a 0 - r.posAt t b 0| ∧
      (∀ l, l ≠ a → l ≠ b → colAt r t l ∉ pivFam) ∧
      (∀ l, (colAt r t l = cOff ∨ colAt r t l = cMid ∨ colAt r t l = cAlign1 ∨
          colAt r t l = cAlign2 ∨ colAt r t l = cAlign1o) → r.posAt t l 1 < r.posAt t₀ a 1) ∧
      (∀ l, colAt r t l ∈ ({cVertex, cEmove} : Finset Col) → r.posAt t₀ a 1 ≤ r.posAt t l 1) ∧
      ((colAt r t a = cPivot ∨ colAt r t a = cPrefree ∨ colAt r t a = cFree) →
        (colAt r t b = cPivot ∨ colAt r t b = cPrefree ∨ colAt r t b = cFree) →
        ∀ l, colAt r t l = cVertex →
          dist (r.posAt t l) !₂[(r.posAt t a 0 + r.posAt t b 0) / 2, r.posAt t₀ a 1] =
            |r.posAt t a 0 - r.posAt t b 0| / 2) := by
  intro t ht
  obtain ⟨h0, ⟨p1, p2, p3, p4, -, p6, -, -⟩, ⟨q1, q2, q3, q4⟩, -⟩ :=
    arrInv_of_ready k inst hk hinj hfat r d hadm a b t₀ hR t ht
  have hrest : ∀ c : Col, c ∈ restFam → c ∉ pivFam := by unfold restFam pivFam; decide
  exact ⟨h0, p1, p2, p3, p4, le_trans (by norm_num) p6,
    fun l h1 h2 => hrest _ (q1 l h1 h2), q2, q3, q4⟩

/-- **Replaces `ArrangedStepRest.step_rest_bounded`** (#3622), same statement. -/
theorem step_rest_cert (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ : ℕ) (hR : PhaseCertificate.ReadyW r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (_hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInv r a b t₀ s)
    (_hP : PivPart r a b t₀ (t + 1))
    (_hU' : ∀ s ≤ t + 1, ∀ l, colAt r s l ∈ pivFam → l = a ∨ l = b) :
    RestPart r a b t₀ (t + 1) :=
  (arrInv_of_ready k inst hk hinj hfat r d hadm a b t₀ hR (t + 1) (by omega)).2.2.1

/-- **Replaces `ArrangedStepDodge.step_dodge_bounded`** (#3623), same statement. -/
theorem step_dodge_cert (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ : ℕ) (hR : PhaseCertificate.ReadyW r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (_hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInv r a b t₀ s)
    (_hP : PivPart r a b t₀ (t + 1))
    (_hU' : ∀ s ≤ t + 1, ∀ l, colAt r s l ∈ pivFam → l = a ∨ l = b) :
    DodgePart r a b t₀ (t + 1) :=
  (arrInv_of_ready k inst hk hinj hfat r d hadm a b t₀ hR (t + 1) (by omega)).2.2.2.1

/-- **Replaces `ArrangedStepExp.step_exp_bounded`** (#3624), same statement. -/
theorem step_exp_cert (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ : ℕ) (hR : PhaseCertificate.ReadyW r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (_hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInv r a b t₀ s)
    (_hP : PivPart r a b t₀ (t + 1))
    (_hU' : ∀ s ≤ t + 1, ∀ l, colAt r s l ∈ pivFam → l = a ∨ l = b) :
    ExpPart r a b t₀ (t + 1) :=
  (arrInv_of_ready k inst hk hinj hfat r d hadm a b t₀ hR (t + 1) (by omega)).2.2.2.2.1

/-- **Replaces `ArrangedStepLook.step_look_bounded`** (#3626), same statement. -/
theorem step_look_cert (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ : ℕ) (hR : PhaseCertificate.ReadyW r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (_hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInv r a b t₀ s)
    (_hP : PivPart r a b t₀ (t + 1))
    (_hU' : ∀ s ≤ t + 1, ∀ l, colAt r s l ∈ pivFam → l = a ∨ l = b) :
    LookPart r t₀ (t + 1) :=
  (arrInv_of_ready k inst hk hinj hfat r d hadm a b t₀ hR (t + 1) (by omega)).2.2.2.2.2.2

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArranged
