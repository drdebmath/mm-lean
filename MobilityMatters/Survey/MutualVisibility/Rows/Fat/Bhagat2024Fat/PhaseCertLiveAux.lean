module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArranged

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): liveness facts from the phase certificate

Hub task #6240 (piece of #924).  `PhaseCertArranged.cert_window` gives `Win`, `ArrInvW`, `Inv` and the
entrant clause at every time from the first ready cut `T` on.  This file runs the auxiliary expansion
invariant `PhaseCertArrExp.Aux` (`aux_init`, `aux_step`), which `arr_exp` uses only inside its proof,
over the whole window, and keeps **one centre** for all expansions of the run:

* entry (`entry_centre`): the entering pivot shows `expansion`, so both pivots are at distance `R` from
  the anchor centre, which is then `cxAt`;
* during an expansion the witnesses are kept (`exp_keep`);
* exit (`exit_centre`): both pivots are at `2R` from the anchor centre, which is again `cxAt`;
* pivots showing `pivot`, `prefree` or `free` do not move (`stay_pos`).

`auxC_of_pivots` then moves this to any pivot cut `t₀` and any order of the pivots
(`wo_anchor_unique` identifies the witnesses of the two base times).

| source | Lean name | status |
|---|---|---|
| (auxiliary) `Aux` at every time from the first ready cut, one centre for the run | `aux_window` | PROVED |
| (auxiliary) the same from any pivot cut / `ReadyAt` time, in the order `a`, `b` | `auxC_of_pivots` | PROVED |
| [Bhagat2024Fat] §3.5: two robots on the arcs (`X4`), arc robots and their targets at least `1` below the top of the old circle (`X6`) during an expansion | `exp_two_arc`, `exp_arc_low` | PROVED |
| [Bhagat2024Fat] §3.5, Lemmas 3.11-3.12, statement of `ExpandRunEmove.emove_exp` (#3634) | `emove_exp_cert` | PROVED |
| [Bhagat2024Fat] §3.7: a `free` pivot and `FreeSide` give free space | `freeS_of_low`, `free_pivot_freeS` | PROVED |
| [Bhagat2024Fat] §3.7, Lemmas 3.7-3.9, statement of `ExpandPlacingFree.placing_free` (#3635) | `placing_free_cert` | PROVED (its hypotheses exclude each other: a `free` pivot implies `FreeAt`, so the 20 epochs are not used) |
| [Bhagat2024Fat] §3.4-3.5, statement of `ExpandPlacingAlignSym.piv_sym` (#3773) | `piv_sym_cert` | PROVED |

The three stubs are not edited.  `emove_exp` and `placing_free` are stated in `Arranged`
vocabulary; `Arranged` rests on open stubs, so here `ArrangedReady` is read as `ArrangedInv.ReadyAt`
and `vertFam`, `fullView`, `placed`, `FreeAt` are unfolded.  The statements agree by definitional
unfolding.  `hU` (pivot uniqueness), `hlt`, `hNE`, `hmv` and the epoch count are not needed.

Not covered: an epoch bound on a running expansion (M2), old locked views (M1), sight of `off`/`mid`
robots (M3); see the table in `PhaseCertArranged`.

Import closure: `PhaseCertArranged` (118 files, waived for #924) and this file.
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLiveAux

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrExp
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArranged

/-! ## Colour steps of a pivot -/

/-- A pivot colour outside `expFam` is `pivot`, `prefree` or `free`. -/
theorem wait_of {c : Col} (h : c ∈ pivFam) (hn : c ∉ expFam) :
    c = cPivot ∨ c = cPrefree ∨ c = cFree := by
  revert c; decide

/-- A pivot entering the expansion colours shows `expansion`. -/
theorem enter_col {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (s : ℕ) (p : Fin k)
    (h0 : colAt r s p ∉ expFam) (h1 : colAt r (s + 1) p ∈ expFam) :
    colAt r (s + 1) p = cExpansion := by
  have hE : ∀ c : Col, c ∈ expFam → c = cExpansion ∨ c = cPemove ∨ c = cExpanded := by decide
  rcases rstep inst r d hadm s p with ⟨-, hcc, -⟩ | ⟨-, -, -, hcc, -⟩ |
    ⟨-, a', cf, -, -, -, hcl, σ, -, hcn, -⟩ | ⟨-, -, -, -, -, hcc, -⟩ | ⟨-, -, -, -, hcc, -⟩
  · exact absurd (hcc ▸ h1) h0
  · exact absurd (hcc ▸ h1) h0
  · rcases hE _ h1 with h | h | h
    · exact h
    · rw [hcn, g_fst] at h
      have h' := ra_pemove_src _ _ _ h
      rw [hcl] at h'
      exact absurd (by rw [h']; decide) h0
    · rw [hcn, g_fst] at h
      have h' := ra_expanded_src _ _ _ h
      rw [hcl] at h'
      exact absurd (by rcases h' with h' | h' <;> rw [h'] <;> decide) h0
  · exact absurd (hcc ▸ h1) h0
  · exact absurd (hcc ▸ h1) h0

/-- A pivot outside the expansion colours after a step showed a waiting colour or `expanded`. -/
theorem leave_col {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (s : ℕ) (p : Fin k)
    (h0 : colAt r s p ∈ pivFam) (h1 : colAt r (s + 1) p ∈ pivFam)
    (h2 : colAt r (s + 1) p ∉ expFam) :
    (colAt r s p = cPivot ∨ colAt r s p = cPrefree ∨ colAt r s p = cFree) ∨
      colAt r s p = cExpanded := by
  have hw := wait_of h1 h2
  rcases rstep inst r d hadm s p with ⟨-, hcc, -⟩ | ⟨-, -, -, hcc, -⟩ |
    ⟨-, a', cf, -, -, -, hcl, σ, -, hcn, -⟩ | ⟨-, -, -, -, -, hcc, -⟩ | ⟨-, -, -, -, hcc, -⟩
  · rw [hcc] at hw; exact Or.inl hw
  · rw [hcc] at hw; exact Or.inl hw
  · rw [hcn, g_fst] at hw
    have h := ra_pf_src _ _ _ hw (by rw [hcl]; exact h0)
    rw [hcl] at h
    rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rw [hcc] at hw; exact Or.inl hw
  · rw [hcc] at hw; exact Or.inl hw

/-- Two pivots at the same distance on opposite sides of `c`: `c` is the midpoint. -/
theorem centre_of_eq {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {t : ℕ} {c D e : ℝ} (he : e = 1 ∨ e = -1)
    (h1 : e * (r.posAt t a 0 - c) = D) (h2 : -e * (r.posAt t b 0 - c) = D) :
    cxAt r a b t = c := by
  unfold cxAt
  rcases he with rfl | rfl <;> linarith

/-- **Entry**: at the first time of an expansion the anchor centre is `cxAt`. -/
theorem entry_centre {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (hn : ¬ (colAt r s a ∈ expFam ∨ colAt r s b ∈ expFam))
    (ha : colAt r (s + 1) a ∈ pivFam) (hb : colAt r (s + 1) b ∈ pivFam) {c R e : ℝ}
    (hB : ExpBody r a b t₀ (s + 1) c R e) : cxAt r a b (s + 1) = c := by
  have col : ∀ p, colAt r s p ∉ expFam → colAt r (s + 1) p ∈ pivFam →
      colAt r (s + 1) p = cExpansion ∨
        (colAt r (s + 1) p = cPivot ∨ colAt r (s + 1) p = cPrefree ∨ colAt r (s + 1) p = cFree) := by
    intro p h0 h1
    by_cases h : colAt r (s + 1) p ∈ expFam
    · exact Or.inl (enter_col inst r d hadm s p h0 h)
    · exact Or.inr (wait_of h1 h)
  have hca := col a (fun h => hn (Or.inl h)) ha
  have hcb := col b (fun h => hn (Or.inr h)) hb
  have nx : ∀ p, (colAt r (s + 1) p = cExpansion ∨
      (colAt r (s + 1) p = cPivot ∨ colAt r (s + 1) p = cPrefree ∨ colAt r (s + 1) p = cFree)) →
      colAt r (s + 1) p ≠ cExpanded := by
    intro p hp
    rcases hp with h | h | h | h <;> rw [h] <;> decide
  have at1 : ∀ p q : Fin k, ∀ ep : ℝ, ((p = a ∧ q = b ∧ ep = e) ∨ (p = b ∧ q = a ∧ ep = -e)) →
      (colAt r (s + 1) p = cExpansion ∨ (colAt r (s + 1) p = cPivot ∨
        colAt r (s + 1) p = cPrefree ∨ colAt r (s + 1) p = cFree)) →
      colAt r (s + 1) q ≠ cExpanded → ep * (r.posAt (s + 1) p 0 - c) = R := by
    intro p q ep hsel hp hq
    obtain ⟨-, -, g1, -, -, g2⟩ := hB.2.2.1 p q ep hsel
    rcases hp with h | h
    · exact (g1 h).1
    · rcases g2 h with h' | h'
      · exact h'.1
      · exact absurd h'.2 hq
  exact centre_of_eq hB.2.1 (at1 a b e (Or.inl ⟨rfl, rfl, rfl⟩) hca (nx b hcb))
    (at1 b a (-e) (Or.inr ⟨rfl, rfl, rfl⟩) hcb (nx a hca))

/-- **Exit**: when the last pivot leaves the expansion colours, `cxAt` is the anchor centre. -/
theorem exit_centre {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (hn : ¬ (colAt r (s + 1) a ∈ expFam ∨ colAt r (s + 1) b ∈ expFam))
    (ha0 : colAt r s a ∈ pivFam) (hb0 : colAt r s b ∈ pivFam)
    (ha : colAt r (s + 1) a ∈ pivFam) (hb : colAt r (s + 1) b ∈ pivFam) {c R e : ℝ}
    (hB : ExpBody r a b t₀ s c R e) : cxAt r a b (s + 1) = c := by
  have hca := leave_col inst r d hadm s a ha0 ha (fun h => hn (Or.inl h))
  have hcb := leave_col inst r d hadm s b hb0 hb (fun h => hn (Or.inr h))
  have ne : ∀ x : Col, ((x = cPivot ∨ x = cPrefree ∨ x = cFree) ∨ x = cExpanded) →
      x ≠ cExpansion ∧ x ∈ stayCol := by decide
  have at2 : ∀ p q : Fin k, ∀ ep : ℝ, ((p = a ∧ q = b ∧ ep = e) ∨ (p = b ∧ q = a ∧ ep = -e)) →
      ((colAt r s p = cPivot ∨ colAt r s p = cPrefree ∨ colAt r s p = cFree) ∨
        colAt r s p = cExpanded) → colAt r s q ≠ cExpansion →
      ep * (r.posAt (s + 1) p 0 - c) = 2 * R := by
    intro p q ep hsel hp hq
    rw [stay_pos inst r d hadm s p (ne _ hp).2]
    obtain ⟨-, -, -, -, g1, g2⟩ := hB.2.2.1 p q ep hsel
    rcases hp with h | h
    · rcases g2 h with h' | h'
      · exact absurd h'.2 hq
      · exact h'.1
    · exact g1 h
  exact centre_of_eq hB.2.1 (at2 a b e (Or.inl ⟨rfl, rfl, rfl⟩) hca (ne _ hcb).1)
    (at2 b a (-e) (Or.inr ⟨rfl, rfl, rfl⟩) hcb (ne _ hca).1)

/-! ## `Aux` with one centre -/

/-- **`Aux` with the centre `c` fixed**: `G2`; outside an expansion the centre of `S(t)` is `c`;
during an expansion all clauses `AuxW` hold with centre `c`. -/
def AuxC {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ t : ℕ) (c : ℝ) : Prop :=
  G2 r a b t ∧ (¬ (colAt r t a ∈ expFam ∨ colAt r t b ∈ expFam) → cxAt r a b t = c) ∧
    ((colAt r t a ∈ expFam ∨ colAt r t b ∈ expFam) → ∃ R e, AuxW r a b t₀ t c R e)

/-- `AuxC` contains `PhaseCertArrExp.Aux`. -/
theorem AuxC.aux {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {a b : Fin k}
    {t₀ t : ℕ} {c : ℝ} (h : AuxC r a b t₀ t c) : Aux r a b t₀ t :=
  ⟨h.1, fun hx => ⟨c, h.2.2 hx⟩⟩

/-- One step of `AuxC`. -/
theorem auxC_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (hC : StepCtx r a b t₀ s) {c : ℝ} (h : AuxC r a b t₀ s c) : AuxC r a b t₀ (s + 1) c := by
  have hP : PivPart r a b t₀ s := (hC.2.1 s hC.1 le_rfl).1.2.2.1
  have hP' : PivPart r a b t₀ (s + 1) := hC.2.2.1.1
  refine ⟨g2_step inst r d hadm a b t₀ s hC, fun hn' => ?_, fun hx' => ?_⟩
  · by_cases hn : colAt r s a ∈ expFam ∨ colAt r s b ∈ expFam
    · obtain ⟨R, e, hW⟩ := h.2.2 hn
      exact exit_centre inst r d hadm a b t₀ s hn' hP.1 hP.2.1 hP'.1 hP'.2.1 hW.1
    · have key : ∀ x : Col, x ∈ pivFam → x ∉ expFam → x ∈ stayCol := by decide
      rw [← h.2.1 hn]
      unfold cxAt
      rw [stay_pos inst r d hadm s a (key _ hP.1 fun h' => hn (Or.inl h')),
        stay_pos inst r d hadm s b (key _ hP.2.1 fun h' => hn (Or.inr h'))]
  · by_cases hn : colAt r s a ∈ expFam ∨ colAt r s b ∈ expFam
    · obtain ⟨R, e, hW⟩ := h.2.2 hn
      exact ⟨R, e, exp_keep inst r d hadm a b t₀ s c R e ⟨hC, hW, hn, hx'⟩⟩
    · obtain ⟨c', R, e, hW⟩ := exp_entry inst r d hadm a b t₀ s hC hn hx'
      have h1 := entry_centre inst r d hadm a b t₀ s hn hP'.1 hP'.2.1 hW.1
      have key : ∀ x : Col, x ∈ pivFam → x ∉ expFam → x ∈ stayCol := by decide
      have h2 : cxAt r a b (s + 1) = cxAt r a b s := by
        unfold cxAt
        rw [stay_pos inst r d hadm s a (key _ hP.1 fun h' => hn (Or.inl h')),
          stay_pos inst r d hadm s b (key _ hP.2.1 fun h' => hn (Or.inr h'))]
      have h3 : c' = c := by rw [← h1, h2, h.2.1 hn]
      rw [h3] at hW
      exact ⟨R, e, hW⟩

/-- **`Aux` at every time of the window, with one centre.**  On an admitted run from a legal start
that has a ready cut, `cert_window` with, at every `t ≥ T`, the auxiliary expansion invariant with
the centre `cxAt r x y T` of the first ready cut. -/
theorem aux_window (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (hr : ∃ s, ReadyS1 r s) :
    ∃ (x y : Fin k) (T : ℕ), x ≠ y ∧ ReadyS1 r T ∧ (∀ s < T, ¬ ReadyS1 r s) ∧
      (∀ t, Inv r t) ∧ (∀ t, Entrants r {x, y} t) ∧
      ∀ t, T ≤ t → Win r x y T t ∧ ArrInvW r x y T t ∧ AuxC r x y T t (cxAt r x y T) := by
  obtain ⟨x, y, T, hxy, hT, hmin, hinv, hent, hwin⟩ := cert_window k inst hk hinj hfat r d hadm hr
  have hw : ReadyW r x y T := (hwin T le_rfl).2.1
  have hall : ∀ t, T ≤ t → ∀ u, T ≤ u → u ≤ t → AuxC r x y T u (cxAt r x y T) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro u h1 h2
      rw [show u = T by omega]
      have hn : ¬ (colAt r T x ∈ expFam ∨ colAt r T y ∈ expFam) := by
        rw [hw.1.2.1, hw.1.2.2.1]; decide
      exact ⟨(aux_init inst r d hadm x y T hw).1, fun _ => rfl, fun h => absurd h hn⟩
    | succ t ht ih =>
      intro u h1 h2
      rcases Nat.lt_or_eq_of_le h2 with h | rfl
      · exact ih u h1 (by omega)
      · obtain ⟨-, -, hP, hR, hD, -⟩ := (hwin (t + 1) (by omega)).2
        exact auxC_step inst r d hadm x y T t
          ⟨ht, fun v hv _ => ⟨(hwin v hv).2, (hwin v hv).1, hinv v⟩, ⟨hP, hR, hD, hinv (t + 1)⟩,
            hent (t + 1), fun v hv hv' => (ih v hv hv').aux⟩ (ih t ht le_rfl)
  exact ⟨x, y, T, hxy, hT, hmin, hinv, hent,
    fun t ht => ⟨(hwin t ht).1, (hwin t ht).2, hall t ht t ht le_rfl⟩⟩

/-! ## Any pivot cut, any order of the pivots -/

/-- `AuxC` does not depend on the order of the pivots (they have one height at the cut). -/
theorem auxC_swap {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {T t : ℕ} {c : ℝ} (hy : r.posAt T a 1 = r.posAt T b 1) (h : AuxC r a b T t c) :
    AuxC r b a T t c := by
  have hL : lpY r b T = lpY r a T := hy.symm
  have hC : cxAt r b a t = cxAt r a b t := by unfold cxAt; rw [add_comm]
  obtain ⟨hG, hN, hX⟩ := h
  refine ⟨fun l hl a' cf hph σ hσ hf => (hG l hl a' cf hph σ hσ hf).symm,
    fun hn => hC.trans (hN fun h => hn h.symm), fun hx => ?_⟩
  obtain ⟨R, e, ⟨hR, he, e1, e2, e3, e4, e5⟩, x1, x2, x3, x4, x6, x8⟩ := hX hx.symm
  refine ⟨R, -e, ⟨hR, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, x3, x4, ?_, ?_⟩
  · rcases he with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)
  · rw [hL]
    intro p q ep hs
    refine e1 p q ep ?_
    rcases hs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, h3.trans (neg_neg _)⟩
  · rw [hL]; exact e2
  · rw [hL]
    intro hs
    refine e3 ?_
    rw [neg_neg] at hs
    rcases hs with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  · rw [hL]
    intro l hl
    obtain ⟨g1, g2, g3⟩ := e4 l hl
    exact ⟨g2, g1, g3⟩
  · rw [hL]; exact e5
  · unfold X1
    rw [hL]
    intro p ep hs
    refine x1 p ep ?_
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2.trans (neg_neg _)⟩
  · unfold X2; rw [hL]; exact x2
  · unfold X6; rw [hL]; exact x6
  · unfold X8
    rw [hL]
    exact fun p q hpq => x8 p q hpq.symm

/-- **`AuxC` with a later base time.**  Only the last clause of `ExpBody` depends on the base; it is
read from `ArrInv` with the new base, whose witnesses are the same by `wo_anchor_unique`. -/
theorem auxC_rebase {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {T t₀ t : ℕ} {c : ℝ} (hL : lpY r a t₀ = lpY r a T)
    (hI : ArrInv r a b t₀ t) (h : AuxC r a b T t c) : AuxC r a b t₀ t c := by
  obtain ⟨hG, hN, hX⟩ := h
  refine ⟨hG, hN, fun hx => ?_⟩
  obtain ⟨R, e, hB, x1, x2, x3, x4, x6, x8⟩ := hX hx
  obtain ⟨-, hP, -, -, hE, -⟩ := hI
  obtain ⟨c', R', e', hB'⟩ := (expPart_iff r a b t₀ t).1 hE hx
  have hA : ExpAnchor r a b t₀ t c R e := by
    refine ⟨hB.1, hB.2.1, ?_⟩
    rw [hL]; exact hB.2.2.1
  obtain ⟨rfl, rfl, rfl⟩ := PhaseCertArrStepWinOff.wo_anchor_unique hA
    ⟨hB'.1, hB'.2.1, hB'.2.2.1⟩ hP.1 hP.2.1
  refine ⟨R, e, hB', ?_, ?_, x3, x4, ?_, ?_⟩
  · unfold X1; rw [hL]; exact x1
  · unfold X2; rw [hL]; exact x2
  · unfold X6; rw [hL]; exact x6
  · unfold X8; rw [hL]; exact x8

/-- `FreeSide` does not depend on the order of the pivots, nor on the base time. -/
theorem freeSide_swap {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {T t : ℕ} (hy : r.posAt T a 1 = r.posAt T b 1) (h : FreeSide r a b T t) :
    FreeSide r b a T t := by
  have hL : lpY r b T = lpY r a T := hy.symm
  have hC : cxAt r b a t = cxAt r a b t := by unfold cxAt; rw [add_comm]
  have hRd : radAt r b a t = radAt r a b t := by unfold radAt; rw [abs_sub_comm]
  unfold FreeSide
  rw [hL, hC, hRd]
  intro hx
  refine h ?_
  rcases hx with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

/-- **The auxiliary invariant from any pivot cut** (statement (3) of #6240).  Let `t₀` be any time
at which `a ≠ b` show `pivot` on one horizontal line and every other robot is `off`/`mid` and more than
`8` below it (the first clause of `ReadyAt`).  Then at every `t ≥ t₀`: `AuxC` with the centre
`cxAt r a b t₀`, and the clauses `EmoveExp`, `ExpNoFree`, `FreeSide` and the entrant clause, all for
the order `a`, `b` and the base `t₀`. -/
theorem auxC_of_pivots (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ : ℕ)
    (hP : a ≠ b ∧ colAt r t₀ a = cPivot ∧ colAt r t₀ b = cPivot ∧
      r.posAt t₀ a 1 = r.posAt t₀ b 1 ∧ ∀ l, l ≠ a → l ≠ b →
        (colAt r t₀ l = cOff ∨ colAt r t₀ l = cMid) ∧ r.posAt t₀ l 1 + 8 < r.posAt t₀ a 1) :
    ∀ t, t₀ ≤ t → AuxC r a b t₀ t (cxAt r a b t₀) ∧ EmoveExp r a b t ∧ ExpNoFree r a b t ∧
      FreeSide r a b t₀ t ∧ Entrants r {a, b} t := by
  have hinvA := arrInv_of_pivots k inst hk hinj hfat r d hadm a b t₀ hP
  obtain ⟨hab, ha, hb, hy, hoth⟩ := hP
  have hr0 : ReadyS1 r t₀ := ⟨a, b, hab, ha, hb, hy, hoth⟩
  obtain ⟨x, y, T, -, -, hmin, -, hent, hwin⟩ :=
    aux_window k inst hk hinj hfat r d hadm ⟨t₀, hr0⟩
  have hT : T ≤ t₀ := not_lt.1 fun h => hmin t₀ h hr0
  have hmem : ∀ l, colAt r t₀ l = cPivot → l = x ∨ l = y := by
    intro l hl
    by_contra hn
    exact hent t₀ t₀ le_rfl l (by simpa using hn) (by rw [hl]; decide)
  -- the facts of the window in the order `a`, `b`, with base `T`
  have key : ∃ c, lpY r a t₀ = lpY r a T ∧ ∀ t, T ≤ t → AuxC r a b T t c ∧ EmoveExp r a b t ∧
      ExpNoFree r a b t ∧ FreeSide r a b T t ∧ Entrants r {a, b} t := by
    have hw := (hwin T le_rfl).2.1.1.1
    have hyT : r.posAt T x 1 = r.posAt T y 1 := hw.2.2.2.1
    have hP0 := (hwin t₀ hT).2.1.2.2.1
    have base : ∀ t, T ≤ t → AuxC r x y T t (cxAt r x y T) ∧ EmoveExp r x y t ∧
        ExpNoFree r x y t ∧ FreeSide r x y T t := by
      intro t ht
      obtain ⟨⟨w1, -, -, -, -, -, -, -, -, -, -, -, ⟨⟨-, w2, w3, -⟩, -⟩, -⟩, -, hA⟩ := hwin t ht
      exact ⟨hA, w1, w3, w2⟩
    rcases hmem a ha with rfl | rfl <;> rcases hmem b hb with rfl | rfl
    · exact absurd rfl hab
    · exact ⟨_, hP0.2.2.1, fun t ht => ⟨(base t ht).1, (base t ht).2.1, (base t ht).2.2.1,
        (base t ht).2.2.2, hent t⟩⟩
    · refine ⟨cxAt r b a T, hP0.2.2.2.1.trans hyT, fun t ht => ?_⟩
      obtain ⟨b1, b2, b3, b4⟩ := base t ht
      exact ⟨auxC_swap hyT b1, fun l hl => (b2 l hl).symm, fun hx => (b3 hx.symm).symm,
        freeSide_swap hyT b4, by rw [Finset.pair_comm]; exact hent t⟩
    · exact absurd rfl hab
  obtain ⟨c, hL, hkey⟩ := key
  have hn0 : ¬ (colAt r t₀ a ∈ expFam ∨ colAt r t₀ b ∈ expFam) := by
    rw [ha, hb]; decide
  have hc : cxAt r a b t₀ = c := (hkey t₀ hT).1.2.1 hn0
  intro t ht
  obtain ⟨k1, k2, k3, k4, k5⟩ := hkey t (hT.trans ht)
  rw [hc]
  refine ⟨auxC_rebase hL (hinvA t ht) k1, k2, k3, ?_, k5⟩
  unfold FreeSide
  rw [hL]
  exact k4

/-- **`X4` at every time**: during an expansion at least two robots are on the arcs. -/
theorem exp_two_arc {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {t₀ t : ℕ} {c : ℝ} (h : AuxC r a b t₀ t c)
    (hx : colAt r t a ∈ expFam ∨ colAt r t b ∈ expFam) :
    ∃ u v : Fin k, u ≠ v ∧ colAt r t u ∈ ({cVertex, cEmove} : Finset Col) ∧
      colAt r t v ∈ ({cVertex, cEmove} : Finset Col) := by
  obtain ⟨R, e, hW⟩ := h.2.2 hx
  exact hW.2.2.2.2.1

/-- **`X6` at every time**: during an expansion from the circle of centre `(c, L_p)` and radius `R`
(the anchor, unique by `wo_anchor_unique`), every robot of the arcs and its pending target are at
least `1` below the top `L_p + R` of the old circle. -/
theorem exp_arc_low {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {t₀ t : ℕ} {c : ℝ} (h : AuxC r a b t₀ t c)
    (hx : colAt r t a ∈ expFam ∨ colAt r t b ∈ expFam) :
    ∃ R e, ExpAnchor r a b t₀ t c R e ∧
      ∀ l, colAt r t l ∈ ({cVertex, cEmove} : Finset Col) →
        r.posAt t l 1 + 1 ≤ lpY r a t₀ + R ∧
          ∀ y : P, (r.state t).phase l = .moving y → y 1 + 1 ≤ lpY r a t₀ + R := by
  obtain ⟨R, e, hW⟩ := h.2.2 hx
  exact ⟨R, e, ⟨hW.1.1, hW.1.2.1, hW.1.2.2.1⟩, hW.2.2.2.2.2.1⟩

/-! ## (1) `emove_exp` -/

/-- **The statement of `ExpandRunEmove.emove_exp`** (#3634), `ArrangedReady` read as `ReadyAt`
([Bhagat2024Fat] Lemmas 3.11-3.12). -/
theorem emove_exp_cert
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (_hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : PhaseCertificate.ReadyW r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (l : Fin k) (hl : colAt r t l = cEmove) :
    colAt r t a ∈ ({cExpansion, cPemove, cExpanded} : Finset Col) ∨
      colAt r t b ∈ ({cExpansion, cPemove, cExpanded} : Finset Col) :=
  (auxC_of_pivots k inst hk hinj hfat r d hadm a b t₀ hR.1 t ht).2.1 l hl

/-! ## (2) `placing_free` -/

/-- **Low arc robots give free space**: two pivots on one line at distance at least `14`, no other
robot with a pivot colour, and every `vertex` robot of side `e` at least `4` below the top of `S(t)`:
FreeSpaceChecking (§3.7) succeeds on side `e` of the whole configuration. -/
theorem freeS_of_low {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {t : ℕ} (ha : colAt r t a ∈ pivFam) (hb : colAt r t b ∈ pivFam)
    (hent : Entrants r {a, b} t) (hy : r.posAt t a 1 = r.posAt t b 1)
    (hgap : 14 ≤ |r.posAt t a 0 - r.posAt t b 0|) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hlow : ∀ v, colAt r t v = cVertex → 0 < e * (r.posAt t v 0 - cxAt r a b t) →
      r.posAt t v 1 + 4 ≤ r.posAt t a 1 + radAt r a b t) :
    FreeS (Finset.univ.image (fun l => (r.posAt t l, colAt r t l))) e := by
  set O : Finset (P × Col) := Finset.univ.image (fun l => (r.posAt t l, colAt r t l)) with hO
  have hp : pivs O = {(r.posAt t a, colAt r t a), (r.posAt t b, colAt r t b)} := by
    ext z
    unfold pivs
    rw [Finset.mem_filter, hO, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨l, -, rfl⟩, hz⟩
      by_cases hl : l ∈ ({a, b} : Finset (Fin k))
      · rcases Finset.mem_insert.1 hl with rfl | hl
        · exact Or.inl rfl
        · rw [Finset.mem_singleton.1 hl]; exact Or.inr rfl
      · exact absurd (Finset.mem_union_right _ hz) (hent t le_rfl l hl)
    · rintro (rfl | rfl)
      · exact ⟨⟨a, Finset.mem_univ _, rfl⟩, ha⟩
      · exact ⟨⟨b, Finset.mem_univ _, rfl⟩, hb⟩
  have hne : r.posAt t a 0 ≠ r.posAt t b 0 := by
    intro h; rw [h, sub_self, abs_zero] at hgap; linarith
  obtain ⟨h1, -, h3, h4, -⟩ := gb_pair O _ _ hp hne hy
  have h1' : pY O = r.posAt t a 1 := h1
  have h3' : cx O = cxAt r a b t := h3
  have h4' : rad O = radAt r a b t := h4
  have h7 : 7 ≤ radAt r a b t := by unfold radAt; linarith
  refine gb_free O e (radAt r a b t - 4) he (by linarith) ?_ ?_ ?_
  · intro x hx
    unfold arcS at hx
    obtain ⟨hxO, hv, hs, -⟩ := Finset.mem_filter.1 hx
    rw [hO] at hxO
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hxO
    rw [h3'] at hs
    rw [h1']
    have := hlow l hv hs
    show r.posAt t l 1 ≤ _
    linarith
  · rw [h4']; nlinarith
  · rw [h4']; linarith

/-- **A `free` pivot has free space** ([Bhagat2024Fat] §3.7): from a pivot cut `t₀` on, while a
pivot shows `free`, FreeSpaceChecking succeeds on some side of the whole configuration. -/
theorem free_pivot_freeS (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ : ℕ) (hR : PhaseCertificate.ReadyW r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (hF : colAt r t a = cFree ∨ colAt r t b = cFree) :
    FreeS (Finset.univ.image (fun l => (r.posAt t l, colAt r t l))) 1 ∨
      FreeS (Finset.univ.image (fun l => (r.posAt t l, colAt r t l))) (-1) := by
  obtain ⟨-, -, -, hS, hent⟩ := auxC_of_pivots k inst hk hinj hfat r d hadm a b t₀ hR.1 t ht
  obtain ⟨-, ⟨p1, p2, p3, p4, -, p6, -⟩, -⟩ :=
    arrInv_of_ready k inst hk hinj hfat r d hadm a b t₀ hR t ht
  obtain ⟨e, he, hlow⟩ := hS (by
    rcases hF with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h))
  have h := freeS_of_low p1 p2 hent (p3.trans p4.symm) p6 he (by rw [p3]; exact hlow)
  rcases he with rfl | rfl
  · exact Or.inl h
  · exact Or.inr h

/-- **The statement of `ExpandPlacingFree.placing_free`** (#3635), with `ArrangedReady` read as
`ReadyAt` and `placed`, `FreeAt` unfolded ([Bhagat2024Fat] §3.7).  `hF` contradicts `hnf`
(`free_pivot_freeS`), so no epoch is used. -/
theorem placing_free_cert
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (_hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : PhaseCertificate.ReadyW r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t)
    (_hlt : (Finset.univ.filter
      (fun l => colAt r t l ∈ ({cVertex, cEmove} : Finset Col))).card < k - 2)
    (hnf : ¬ (FreeS (Finset.univ.image (fun l => (r.posAt t l, colAt r t l))) 1 ∨
      FreeS (Finset.univ.image (fun l => (r.posAt t l, colAt r t l))) (-1)))
    (_hNE : ¬ (colAt r t a ∈ ({cExpansion, cPemove, cExpanded} : Finset Col) ∨
      colAt r t b ∈ ({cExpansion, cPemove, cExpanded} : Finset Col) ∨ ∃ l, colAt r t l = cEmove))
    (_hmv : ∀ l, colAt r t l ∉ ({cMv1, cMv2, cMv3, cMv4} : Finset Col))
    (hF : colAt r t a = cFree ∨ colAt r t b = cFree) :
    ∀ T, r.EpochsOn d.crashedᶜ 20 t T →
      ∃ t', t ≤ t' ∧ t' ≤ T ∧
        ((Finset.univ.filter
            (fun l => colAt r t l ∈ ({cVertex, cEmove} : Finset Col))).card <
          (Finset.univ.filter
            (fun l => colAt r t' l ∈ ({cVertex, cEmove} : Finset Col))).card ∨
          (FreeS (Finset.univ.image (fun l => (r.posAt t' l, colAt r t' l))) 1 ∨
            FreeS (Finset.univ.image (fun l => (r.posAt t' l, colAt r t' l))) (-1))) :=
  fun _ _ => absurd (free_pivot_freeS k inst hk hinj hfat r d hadm a b t₀ hR t ht hF) hnf

/-! ## (4) `piv_sym` -/

/-- **The pivots stay on their sides of the fixed centre and never move inwards.**  `e` is the side
of `a`. -/
theorem piv_outward {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) {a b : Fin k} {t₀ t : ℕ}
    {c : ℝ} (hP : PivPart r a b t₀ t) (hA : AuxC r a b t₀ t c) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hside : 0 < e * (r.posAt t a 0 - r.posAt t b 0)) :
    e * (r.posAt t a 0 - c) ≤ e * (r.posAt (t + 1) a 0 - c) ∧
      (-e) * (r.posAt t b 0 - c) ≤ (-e) * (r.posAt (t + 1) b 0 - c) := by
  have key : ∀ x : Col, x ∈ pivFam → x ≠ cPemove → x ∈ stayCol := by decide
  have one : ∀ p q : Fin k, ∀ ep : ℝ, ((p = a ∧ q = b ∧ ep = e) ∨ (p = b ∧ q = a ∧ ep = -e)) →
      colAt r t p ∈ pivFam →
      ep * (r.posAt t p 0 - c) ≤ ep * (r.posAt (t + 1) p 0 - c) := by
    intro p q ep hsel hpf
    by_cases hc : colAt r t p = cPemove
    · have hx : colAt r t a ∈ expFam ∨ colAt r t b ∈ expFam := by
        have : colAt r t p ∈ expFam := by rw [hc]; decide
        rcases hsel with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at this
        · exact Or.inl this
        · exact Or.inr this
      obtain ⟨R, e', hW⟩ := hA.2.2 hx
      have hB := hW.1
      have hee : e' = e := by
        obtain ⟨g1, -⟩ := hB.2.2.1 a b e' (Or.inl ⟨rfl, rfl, rfl⟩)
        obtain ⟨g2, -⟩ := hB.2.2.1 b a (-e') (Or.inr ⟨rfl, rfl, rfl⟩)
        have h7 := hB.1
        rcases hB.2.1 with rfl | rfl <;> rcases he with rfl | rfl
        · rfl
        · exfalso; linarith
        · exfalso; linarith
        · rfl
      subst hee
      obtain ⟨-, h2, -, h4, -⟩ := hB.2.2.1 p q ep hsel
      have hep := sel_ep hB.2.1 hsel
      have hy0 : ∀ y : P, (r.state t).phase p = .moving y → ep * (y 0 - c) = 2 * R := by
        intro y hy
        rw [(h4 hc).1 y hy, v0]
        rcases hep with rfl | rfl <;> ring
      rcases rstep inst r d hadm t p with ⟨hpp, -⟩ | ⟨-, -, hpp, -⟩ | ⟨-, -, -, -, hpp, -⟩ |
        ⟨y, q', -, hph0, hon, -⟩ | ⟨y, -, hph0, hpp, -⟩
      · rw [hpp]
      · rw [hpp]
      · rw [hpp]
      · obtain ⟨τ, hτ0, -, hco⟩ := seg_coord hon
        rw [hco 0]
        have := mul_nonneg hτ0 (sub_nonneg.2 h2)
        have hτy : τ * (ep * (y 0 - c)) = τ * (2 * R) := by rw [hy0 y hph0]
        nlinarith
      · rw [hpp, hy0 y hph0]; exact h2
    · rw [stay_pos inst r d hadm t p (key _ hpf hc)]
  exact ⟨one a b e (Or.inl ⟨rfl, rfl, rfl⟩) hP.1, one b a (-e) (Or.inr ⟨rfl, rfl, rfl⟩) hP.2.1⟩

/-- **The statement of `ExpandPlacingAlignSym.piv_sym`** (#3773), verbatim: around
`cx0 = cxAt r a b t₀` the minimum half-span is non-decreasing over all successive expansions, and
whenever both pivots wait (or one is `free`) `cxAt` is `cx0` and `radAt` is that half-span
([Bhagat2024Fat] §3.4-3.5). -/
theorem piv_sym_cert
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (_hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : PhaseCertificate.ReadyW r a b t₀) :
    let cx0 := cxAt r a b t₀
    let e₀ : ℝ := if r.posAt t₀ b 0 < r.posAt t₀ a 0 then 1 else -1
    (∀ u, t₀ ≤ u →
      min (e₀ * (r.posAt u a 0 - cx0)) ((-e₀) * (r.posAt u b 0 - cx0)) ≤
      min (e₀ * (r.posAt (u + 1) a 0 - cx0)) ((-e₀) * (r.posAt (u + 1) b 0 - cx0))) ∧
    (∀ u, t₀ ≤ u →
      (((colAt r u a = cPivot ∨ colAt r u a = cPrefree ∨ colAt r u a = cFree) ∧
        (colAt r u b = cPivot ∨ colAt r u b = cPrefree ∨ colAt r u b = cFree)) ∨
        colAt r u a = cFree ∨ colAt r u b = cFree) →
      cxAt r a b u = cx0 ∧
      radAt r a b u = min (e₀ * (r.posAt u a 0 - cx0)) ((-e₀) * (r.posAt u b 0 - cx0))) := by
  intro cx0 e₀
  have hall := auxC_of_pivots k inst hk hinj hfat r d hadm a b t₀ hR.1
  have hinv := arrInv_of_ready k inst hk hinj hfat r d hadm a b t₀ hR
  have he : e₀ = 1 ∨ e₀ = -1 := by
    show (if r.posAt t₀ b 0 < r.posAt t₀ a 0 then (1 : ℝ) else -1) = 1 ∨
      (if r.posAt t₀ b 0 < r.posAt t₀ a 0 then (1 : ℝ) else -1) = -1
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hside : ∀ u, t₀ ≤ u → 0 < e₀ * (r.posAt u a 0 - r.posAt u b 0) := by
    intro u hu
    have h5 := (hinv u hu).2.1.2.2.2.2.1
    show 0 < (if r.posAt t₀ b 0 < r.posAt t₀ a 0 then (1 : ℝ) else -1) * _
    split_ifs with h
    · rw [one_mul]
      exact pos_of_mul_pos_left h5 (sub_pos.2 h).le
    · have h' : r.posAt t₀ a 0 - r.posAt t₀ b 0 ≤ 0 := by linarith [not_lt.1 h]
      by_contra hn
      have hn' : 0 ≤ r.posAt u a 0 - r.posAt u b 0 := by linarith
      exact absurd h5 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hn' h'))
  refine ⟨fun u hu => ?_, fun u hu hcol => ?_⟩
  · obtain ⟨h1, h2⟩ := piv_outward inst r d hadm (hinv u hu).2.1 (hall u hu).1 he (hside u hu)
    exact min_le_min h1 h2
  · obtain ⟨hA, -, hNF, -, -⟩ := hall u hu
    have hn : ¬ (colAt r u a ∈ expFam ∨ colAt r u b ∈ expFam) := by
      have nw : ∀ x : Col, (x = cPivot ∨ x = cPrefree ∨ x = cFree) → x ∉ expFam := by decide
      intro hx
      rcases hcol with ⟨h1, h2⟩ | h | h
      · rcases hx with h | h
        · exact nw _ h1 h
        · exact nw _ h2 h
      · exact (hNF hx).1 h
      · exact (hNF hx).2 h
    have hc : cxAt r a b u = cx0 := hA.2.1 hn
    refine ⟨hc, ?_⟩
    have hs := hside u hu
    have hrad : radAt r a b u = e₀ * (r.posAt u a 0 - r.posAt u b 0) / 2 := by
      unfold radAt
      congr 1
      rcases he with h | h <;> rw [h] at hs ⊢
      · rw [one_mul] at hs ⊢; exact abs_of_pos hs
      · rw [abs_of_neg (by linarith)]; ring
    have h1 : e₀ * (r.posAt u a 0 - cx0) = radAt r a b u := by
      rw [hrad, ← hc]; unfold cxAt; ring
    have h2 : (-e₀) * (r.posAt u b 0 - cx0) = radAt r a b u := by
      rw [hrad, ← hc]; unfold cxAt; ring
    rw [h1, h2, min_self]

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLiveAux
