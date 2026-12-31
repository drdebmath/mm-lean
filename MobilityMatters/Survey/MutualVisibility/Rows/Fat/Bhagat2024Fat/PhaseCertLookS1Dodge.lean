module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PrefreeWindow
public import MobilityMatters.Survey.MutualVisibility.Shared.DupNearSees

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertLookS1Dodge (piece of #3798)

**Proved here**, `dodge_post`: after the first S1 ready time, the dodge-*Look* clause (g)/(h) of #3628 ([Bhagat2024Fat] §3.5–3.6, Lemma 3.8), in prefix form.

Restub of 17 Dec (#3721, Program deviation (xi) and decisions 413/415, landed 17 Dec 12:4x): the dodge branch of `interRule` moves along `upDest'` (lean `upAngle'`, `UpAngleFeas`), and clause (h) gains a fifth disjunct (every point of the leg is more than `2` from the reservation point; W3721V, W3815b). Tools: `UpAngleFeas.upDest'_clause`, `upDest'_clause_far`, `upDest'_clear_high`, `dodge_lean_pos`, `cross_pair_diverges` (`align_dodge_no_pair` was removed by #6387: `AlignSelDesign.no_pair_fails` refutes it for views); the proved sibling `PhaseCertPostLookOff.dodge_clause` (#3987) handles the same clause case-free.

Restub of 18 Dec (W3721Z2, #3721): the statement text is unchanged. `ArrangedInv`/core interfaces as of 18 Dec (W3721Z2 rulings): `DodgeLow` box 2 is `8|z-cx| ≤ 5 rad + 10` (within `5rad/8 + 5/4`); `DodgePart` (1) aligned disjunct is `8|x-cx| ≤ 5 rad`; `DodgePart` (3) (align2 target and idle position) is `2|·-cx| ≤ rad` and `rad ≤ 8|·-cx| ≤ 5 rad`; the last `ExpPart` clause is `4|x-c0| ≤ 5 R0`, with `2|x-c0| ≤ R0` for robots off/mid on all of `[t₀, t]`; `AlignHist` carries SelHigh (at the selecting *Look* `s₀` of every align1/align2/align1o robot and of every held off/mid snapshot outputting align1/align1o, the robot is more than `8` below every pivot of `t₀`, and a held snapshot's robot has not moved since `s₀`). Relevance for W3815c (`ownscratch/lane8/w3815c/W.lean`): a former aligner within `8` of `L_p` is now also bounded by `8|x-cx| ≤ 5 rad` (DodgePart (1)) outside an expansion, so it is at least `3 rad/8 ≥ 21/8` horizontally inside the pivot vertical, not merely `0 < |x-cx| < rad` (`Landed`). Re-check W3815c against this bound first; if clause (h) still fails, post the trace and give up blocked.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.5–3.6, Lemma 3.8 (dodge Look, after the ready time) | `dodge_post` | PROVED |
| [Bhagat2024Fat] §3.4–3.6 (auxiliary; the selecting *Look* and the height of a selected robot) | `prov`, `alp`, `rise`, `mv2_hi` | PROVED |
| [Bhagat2024Fat] §3.5–3.6 (auxiliary; the other reservations below `L_p`) | `res_cases` | PROVED |
| [Bhagat2024Fat] §3.5–3.6 (auxiliary; the dodging robot never moved, or is a placed former aligner) | `never_clause`, `landed_clause` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1Dodge

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-! ### Window facts and the origin of a selected target -/

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- The facts of the certificate on the window `[t₀, t]`. -/
structure Wd {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (x y : Fin k) (t₀ t : ℕ) : Prop where
  adm : RunAdmitted bhagatProg inst r d
  A : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s
  W : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s
  inv : ∀ s ≤ t, Inv r s
  ent : Entrants r {x, y} t
  I : ∀ s, t₀ ≤ s → s ≤ t → AlInv r x y t₀ s ∧ FreeInv r x y t₀ s ∧ DodgeTop' r t₀ s ∧
    HeldIn r x y s ∧ PrefreeWindow.NoHBFree r x y t₀ s

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- Under the window certificate `H : Wd inst r d x y t₀ t`, at any `s ≤ t` the only
robots whose colour at `s` lies in `pivFam` are the two pivots `x` and `y`: if
`colAt r s l ∈ pivFam`, then `l = x ∨ l = y`. -/
theorem wd_E {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ}
    (H : Wd inst r d x y t₀ t) :
    ∀ s ≤ t, ∀ l, colAt r s l ∈ pivFam → l = x ∨ l = y := by
  intro s hs l hl
  by_contra hn
  exact H.ent s hs l (by simpa using hn) (Finset.mem_union_right _ hl)

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- The one-step certificate context at `s`: from `H : Wd inst r d x y t₀ t` with
`t₀ ≤ s` and `s + 1 ≤ t`, assemble `Cx inst r d x y t₀ s` from the admission, the
`ArrInvW`/`Win` facts on `[t₀, s + 1]`, `Inv r s`, the entrant bound `H.ent`,
`FreeInv` at `s` and at `s + 1`, and `HeldIn r x y s`. -/
theorem wd_cx {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ}
    (H : Wd inst r d x y t₀ t) {s : ℕ} (h0 : t₀ ≤ s) (h1 : s + 1 ≤ t) :
    Cx inst r d x y t₀ s :=
  ⟨h0, H.adm, fun u a b => H.A u a (by omega), fun u a b => H.W u a (by omega),
    (H.W (s + 1) (by omega) h1).2.2.2.2.2.2.2.2.1, (H.W (s + 1) (by omega) h1).1,
    H.inv s (by omega), fun u hu => H.ent u (by omega), (H.I s h0 (by omega)).2.1,
    (H.I (s + 1) (by omega) h1).2.1, (H.I s h0 (by omega)).2.2.2.1⟩

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- A robot that never left `off`/`mid` stands where it stood. -/
theorem never_pos {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ}
    (H : Wd inst r d x y t₀ t) {s : ℕ} (h0 : t₀ ≤ s) (h1 : s ≤ t) {u : Fin k}
    (h : Never r t₀ s u) : r.posAt s u = r.posAt t₀ u :=
  (H.W s h0 h1).2.2.2.2.2.2.2.2.1 u h

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- Robot `j` has the pending or reached target `z` of the colour `c`. -/
def Src {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    (s : ℕ) (j : Fin k) (c : Col) (z : P) : Prop :=
  (Om r s j ∧ Held r s j c z) ∨
    (colAt r s j = c ∧ (Mov r s j z ∨ ((∀ y, ¬ Mov r s j y) ∧ r.posAt s j = z)))

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- The selecting *Look* `m` of a target `z`. -/
structure Pr {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ s : ℕ) (j : Fin k) (c : Col) (z : P) (m : ℕ) : Prop where
  h0 : t₀ ≤ m
  h1 : m < s
  om : Om r m j
  fr : Fresh r m j c z
  seg : r.posAt s j ∈ segment ℝ (r.posAt m j) z
  cx : cxAt r x y s = cxAt r x y m
  rd : radAt r x y s = radAt r x y m
  lw : ∀ e : ℝ, Low r x y t₀ s e → Low r x y t₀ m e

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- If both pivots have the pivot colour at `t`, i.e.
`colAt r t x = cPivot ∧ colAt r t y = cPivot`, then `PF r x y t` holds. -/
theorem pf_cols {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t : ℕ} (h : colAt r t x = cPivot ∧ colAt r t y = cPivot) : PF r x y t := by
  unfold PF; rw [h.1, h.2]; exact ⟨by decide, by decide⟩

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- A robot carrying a target of an align or `cMv1` colour witnesses `PF` at `s`:
from `H : Wd inst r d x y t₀ t` with `t₀ ≤ s ≤ t`, if `AlC c ∨ c = cMv1` and
`Src (r := r) s j c z` (robot `j` has the pending or reached target `z` of colour
`c`), then `PF r x y s`. -/
theorem src_pf {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ}
    (H : Wd inst r d x y t₀ t) {s : ℕ} (h0 : t₀ ≤ s) (h1 : s ≤ t) {j : Fin k}
    {c : Col} {z : P} (hc : AlC c ∨ c = cMv1) (h : Src (r := r) s j c z) : PF r x y s := by
  have hdj : ∀ c : Col, c = cMv1 → c ∈ mvFam := by decide
  rcases hc with hc | hc
  · refine (H.I s h0 h1).1.2.1 ⟨j, ?_⟩
    rcases h with ⟨h2, h3⟩ | ⟨h2, -⟩
    · exact Or.inl ⟨h2, c, z, h3, hc⟩
    · exact Or.inr (Or.inl (Or.inl (by rw [h2]; exact hc)))
  · refine PrefreeWindow.dodger_pf (H.W s h0 h1) (l := j) (dodger_iff.2 ?_)
    rcases h with ⟨h2, h3⟩ | ⟨h2, -⟩
    · exact Or.inr ⟨h2, z, hc ▸ h3⟩
    · exact Or.inl (hdj _ (h2.trans hc))

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- Carry a selecting `Look` one step forward. From `H : Wd inst r d x y t₀ t`
with `t₀ ≤ s` and `s + 1 ≤ t`, `PF r x y s` and `PF r x y (s + 1)`,
`Pr r x y t₀ s j c z m` and `r.posAt (s + 1) j ∈ segment ℝ (r.posAt s j) z`,
conclude `Pr r x y t₀ (s + 1) j c z m` with the same `j`, `c`, `z` and selecting
time `m`: the position stays on the segment from `r.posAt m j` to `z`, and the
`cxAt` and `radAt` equalities and the `Low` implication are carried through `s + 1`. -/
theorem pr_carry {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ}
    (H : Wd inst r d x y t₀ t) {s : ℕ} (h0 : t₀ ≤ s) (h1 : s + 1 ≤ t)
    {j : Fin k} {c : Col} {z : P} {m : ℕ} (hX : PF r x y s) (hX' : PF r x y (s + 1))
    (h : Pr r x y t₀ s j c z m)
    (hs : r.posAt (s + 1) j ∈ segment ℝ (r.posAt s j) z) : Pr r x y t₀ (s + 1) j c z m := by
  have hC := wd_cx H h0 h1
  obtain ⟨-, f1, f2⟩ := PrefreeStep.frame hC hX
  exact ⟨h.h0, by have := h.h1; omega, h.om, h.fr,
    (convex_segment _ _).segment_subset h.seg (right_mem_segment ℝ _ _) hs,
    f1.trans h.cx, f2.trans h.rd, fun e he => h.lw e (PrefreeStep.low_bw hC hX hX' he)⟩

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- A freshly selected target witnesses `PF` at its selecting time: from
`H : Wd inst r d x y t₀ t` with `t₀ ≤ s ≤ t`, `Om r s j`, `AlC c ∨ c = cMv1`
and `Fresh r s j c z`, conclude `PF r x y s`. -/
theorem fresh_pf {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ}
    (H : Wd inst r d x y t₀ t) {s : ℕ} (h0 : t₀ ≤ s) (h1 : s ≤ t) {j : Fin k}
    {c : Col} {z : P} (hom : Om r s j) (hc : AlC c ∨ c = cMv1) (h : Fresh r s j c z) :
    PF r x y s := by
  rcases hc with hc | hc
  · obtain ⟨e, S⟩ := PrefreeWindow.selF (H.A s h0 h1) (H.W s h0 h1) (H.inv s h1) (wd_E H s h1)
      (H.I s h0 h1).2.1 (H.I s h0 h1).1 (H.I s h0 h1).2.2.2.2 j hom c z h hc
    exact S.pf
  · subst hc
    exact pf_cols (mv1F (H.A s h0 h1) (H.inv s h1) (wd_E H s h1) j hom z h).1

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- A held `align1`, `align1o` or `move1` output of a robot of that colour is a stay. -/
theorem held_back_src {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {s : ℕ}
    {j : Fin k} {c : Col} {z : P} (hc : AlC c ∨ c = cMv1) (h : Held r s j c z) :
    Src (r := r) s j c z := by
  obtain ⟨σ, hσ, O, e1, e2⟩ := held_iff_looked h
  have e1' : c = (bRule (flipX σ (r.posAt s j)) (colAt r s j) (flipO σ O)).1 := e1
  have e2' : z = flipX σ (bRule (flipX σ (r.posAt s j)) (colAt r s j) (flipO σ O)).2 := e2
  have hd : ∀ c : Col, (AlC c ∨ c = cMv1) → c ∈ dodgeFam := by unfold AlC; decide
  have hn2 : ∀ c : Col, (AlC c ∨ c = cMv1) → c ≠ cAlign2 ∧ c ≠ cMv2 ∧ c ≠ cMv3 ∧ c ≠ cMv4 := by
    unfold AlC; decide
  obtain ⟨n1, n2, n3, n4⟩ := hn2 c hc
  have hs := al_src _ _ _ (by rw [← e1']; exact hd c hc)
  have hst : bRule (flipX σ (r.posAt s j)) (colAt r s j) (flipO σ O) =
      (colAt r s j, flipX σ (r.posAt s j)) → Src (r := r) s j c z := by
    intro g
    rw [g] at e1' e2'
    refine Or.inr ⟨e1'.symm, Or.inr ⟨fun y hy => held_not_mov h hy, ?_⟩⟩
    rw [e2']; exact (Bridge.fb_flip_flip hσ _).symm
  rcases hs with g | g | g | g | g | g
  · exact Or.inl ⟨Or.inl g, h⟩
  · exact Or.inl ⟨Or.inr g, h⟩
  · rcases out_al (flipX σ (r.posAt s j)) (colAt r s j) g (flipO σ O) with ⟨-, h'⟩ | h'
    · rw [h'] at e1'; exact absurd e1' n1
    · exact hst h'
  · rcases al_mv1 (flipX σ (r.posAt s j)) (flipO σ O) with ⟨-, h'⟩ | h'
    · rw [g, h'] at e1'; exact absurd e1' n2
    · exact hst (by rw [g]; exact h')
  · rcases al_mv2 (flipX σ (r.posAt s j)) (flipO σ O) with ⟨-, h'⟩ | h'
    · rw [g, h'] at e1'; exact absurd e1' n3
    · rw [g, h'] at e1'; exact absurd e1' n2
  · rcases al_mv3 (flipX σ (r.posAt s j)) (flipO σ O) with ⟨-, h'⟩ | h'
    · rw [g, h'] at e1'; exact absurd e1' n4
    · rw [g, h'] at e1'; exact absurd e1' n3

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- **Origin**: every pending or reached `align1`, `align1o`, `move1` target was selected at a
*Look* of the window. -/
theorem prov {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ}
    (H : Wd inst r d x y t₀ t) : ∀ s, t₀ ≤ s → s ≤ t → ∀ j c z,
    (AlC c ∨ c = cMv1) → Src (r := r) s j c z → ∃ m, Pr r x y t₀ s j c z m := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro ht j c z hc h
    exfalso
    rcases h with ⟨hom, a, cf, σ, hph, hσ, h1, -⟩ | ⟨h1, -⟩
    · obtain ⟨-, -, -, -, -, hAH, -⟩ := H.W t₀ le_rfl ht
      obtain ⟨s, h2, h3, -⟩ := hAH.2 j a cf hph hom ⟨σ, hσ, by
        rw [← h1]; rcases hc with (rfl | rfl) | rfl <;> decide⟩
      omega
    · have hcol := readyW_cols (H.A t₀ le_rfl ht).1 j
      rw [h1] at hcol
      revert hcol hc; clear h1; unfold AlC; revert c; decide
  | succ s hs ih =>
    intro hst j c z hc h
    have hX' := src_pf H (by omega) hst hc h
    have ih := ih (by omega) j c z hc
    have go : Src (r := r) s j c z → r.posAt (s + 1) j ∈ segment ℝ (r.posAt s j) z →
        ∃ m, Pr r x y t₀ (s + 1) j c z m := by
      intro h1 h2
      obtain ⟨m, hm⟩ := ih h1
      exact ⟨m, pr_carry H hs hst (src_pf H hs (by omega) hc h1) hX' hm h2⟩
    rcases rob_step inst r d H.adm s j with ⟨h1, h2, h3, h4⟩ | ⟨-, -, h1, h2, h3, h4, h5, -⟩ |
        ⟨-, c', z', h1, h2, h3, h4, h5, h6⟩ | ⟨-, y', h1, h2, h3, h4, h5, h6, h7⟩
    · refine go ?_ (by rw [h1]; exact left_mem_segment ℝ _ _)
      rcases h with ⟨g1, g2⟩ | ⟨g1, g2⟩
      · exact Or.inl ⟨by unfold Om at g1 ⊢; rw [← h2]; exact g1, (h3 c z).1 g2⟩
      · refine Or.inr ⟨h2 ▸ g1, ?_⟩
        rcases g2 with g2 | ⟨g2, g3⟩
        · exact Or.inl ((h4 z).1 g2)
        · exact Or.inr ⟨fun y hy => g2 y ((h4 y).2 hy), h1 ▸ g3⟩
    · rcases h with ⟨g1, g2⟩ | ⟨g1, g2⟩
      · have hom : Om r s j := by unfold Om at g1 ⊢; rw [← h2]; exact g1
        have hf := (h3 c z).1 g2
        have hX := fresh_pf H hs (by omega) hom hc hf
        have hC := wd_cx H hs hst
        obtain ⟨-, f1, f2⟩ := PrefreeStep.frame hC hX
        exact ⟨s, hs, by omega, hom, hf, by rw [h1]; exact left_mem_segment ℝ _ _, f1, f2,
          fun e he => PrefreeStep.low_bw hC hX hX' he⟩
      · refine go (Or.inr ⟨h2 ▸ g1, ?_⟩) (by rw [h1]; exact left_mem_segment ℝ _ _)
        rcases g2 with g2 | ⟨-, g3⟩
        · exact absurd g2 (h4 z)
        · exact Or.inr ⟨h5, h1 ▸ g3⟩
    · rcases h with ⟨-, g2⟩ | ⟨g1, g2 | ⟨g2, -⟩⟩
      · exact absurd g2 (h6 c z)
      · obtain rfl := (h4 z).1 g2
        obtain rfl : c' = c := h2.symm.trans g1
        exact go (held_back_src hc h1) (by rw [h3]; exact left_mem_segment ℝ _ _)
      · exact absurd ((h4 z').2 rfl) (g2 z')
    · rcases h with ⟨-, g2⟩ | ⟨g1, g2 | ⟨g2, g3⟩⟩
      · exact absurd g2 (h7 c z)
      · obtain rfl := h4 z g2
        exact go (Or.inr ⟨h3 ▸ g1, Or.inl h1⟩) h2
      · obtain rfl : y' = z := (h5 g2).symm.trans g3
        exact go (Or.inr ⟨h3 ▸ g1, Or.inl h1⟩) h2

/-! ### Heights of selected robots -/

/-- Heights along a segment: if `w ∈ segment ℝ p z` and `p 1 ≤ z 1`, then the
second coordinate of `w` lies between those of `p` and `z`, i.e.
`p 1 ≤ w 1 ∧ w 1 ≤ z 1`. -/
theorem seg_h {p z w : P} (hw : w ∈ segment ℝ p z) (h : p 1 ≤ z 1) : p 1 ≤ w 1 ∧ w 1 ≤ z 1 := by
  obtain ⟨τ, h0, h1, h2⟩ := PrefreeInv.sg_seg hw
  rw [h2 1]; constructor <;> nlinarith

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- **The selecting *Look* of an aligner.** -/
theorem alp {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ}
    (H : Wd inst r d x y t₀ t) {s : ℕ} (h0 : t₀ ≤ s) (h1 : s ≤ t) {j : Fin k}
    {c : Col} {z : P} (hc : AlC c) (h : Src (r := r) s j c z) :
    ∃ m e, Pr r x y t₀ s j c z m ∧ SelF r x y t₀ m j e c z ∧ Never r t₀ m j ∧
      r.posAt m j = r.posAt t₀ j := by
  obtain ⟨m, hm⟩ := prov H s h0 h1 j c z (Or.inl hc) h
  have g0 := hm.h0
  have g1 := hm.h1
  obtain ⟨e, S⟩ := PrefreeWindow.selF (H.A m g0 (by omega)) (H.W m g0 (by omega))
    (H.inv m (by omega)) (wd_E H m (by omega)) (H.I m g0 (by omega)).2.1 (H.I m g0 (by omega)).1
    (H.I m g0 (by omega)).2.2.2.2 j hm.om c z hm.fr hc
  obtain ⟨⟨q, hq, -⟩, -⟩ := (H.I m g0 (by omega)).1
  have hn := PrefreeStep.sel_never g0 (H.A m g0 (by omega)) hm.om (fun ha => (hq j ha).2) S
  exact ⟨m, e, hm, S, hn, never_pos H g0 (by omega) hn⟩

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- Waiting colours persist backwards: in an admitted run, if `j` is in a
`waitingCol` colour at some `s ≥ m`, then it was already in a `waitingCol`
colour at `m`. -/
theorem wait_back {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} (hadm : RunAdmitted bhagatProg inst r d) {j : Fin k} (m : ℕ) :
    ∀ s, m ≤ s → colAt r s j ∈ waitingCol → colAt r m j ∈ waitingCol := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact id
  | succ s hs ih =>
    intro h
    apply ih
    rcases rob_step inst r d hadm s j with ⟨-, h2, -⟩ | ⟨-, -, -, h2, -⟩ | ⟨-, c', z', h1, h2, -⟩ |
        ⟨-, y', -, -, h2, -⟩
    · rw [← h2]; exact h
    · rw [← h2]; exact h
    · obtain ⟨σ, O, e⟩ := PrefreeStep.held_src h1
      rw [h2, e] at h
      exact src_wait _ _ _ h
    · rw [← h2]; exact h

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- **Height of a placed aligner**: `3` above its place at `t₀`, where it was a highest waiting
robot. -/
theorem rise {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ}
    (H : Wd inst r d x y t₀ t) : ∀ s, t₀ ≤ s → s ≤ t → ∀ j,
    (colAt r s j = cAlign2 ∨ (Om r s j ∧ ¬ Never r t₀ s j)) →
    ∃ m, t₀ ≤ m ∧ m < s ∧ (∀ u, colAt r m u ∈ waitingCol → r.posAt m u 1 ≤ r.posAt t₀ j 1) ∧
      (∀ z, Mov r s j z → z 1 = r.posAt t₀ j 1 + 3) ∧ r.posAt s j 1 = r.posAt t₀ j 1 + 3 := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro ht j h
    exfalso
    have hcol := readyW_cols (H.A t₀ le_rfl ht).1 j
    rcases h with h | ⟨h, h'⟩
    · rw [h] at hcol; revert hcol; decide
    · apply h'; intro s h1 h2
      obtain rfl : s = t₀ := by omega
      exact h
  | succ s hs ih =>
    intro hst j h
    have ih := ih (by omega) j
    rcases rob_step inst r d H.adm s j with ⟨h1, h2, h3, h4⟩ | ⟨-, -, h1, h2, h3, h4, h5, -⟩ |
        ⟨-, c', z', h1, h2, h3, h4, h5, h6⟩ | ⟨-, y', h1, h2, h3, h4, h5, h6, h7⟩
    · obtain ⟨m, a1, a2, a3, a4, a5⟩ := ih (by
        rcases h with h | ⟨h, h'⟩
        · exact Or.inl (h2 ▸ h)
        · exact Or.inr ⟨PrefreeStep.om_of h2 h, fun g => h' (PrefreeStep.never_succ g h)⟩)
      exact ⟨m, a1, by omega, a3, fun z hz => a4 z ((h4 z).1 hz), by rw [h1]; exact a5⟩
    · obtain ⟨m, a1, a2, a3, a4, a5⟩ := ih (by
        rcases h with h | ⟨h, h'⟩
        · exact Or.inl (h2 ▸ h)
        · exact Or.inr ⟨PrefreeStep.om_of h2 h, fun g => h' (PrefreeStep.never_succ g h)⟩)
      exact ⟨m, a1, by omega, a3, fun z hz => absurd hz (h4 z), by rw [h1]; exact a5⟩
    · obtain ⟨σ, hσ, O, e1, e2⟩ := held_iff_looked h1
      have e1' : c' = (bRule (flipX σ (r.posAt s j)) (colAt r s j) (flipO σ O)).1 := e1
      have e2' : z' = flipX σ (bRule (flipX σ (r.posAt s j)) (colAt r s j) (flipO σ O)).2 := e2
      have hstay : (colAt r s j = cAlign2 ∨ (Om r s j ∧ ¬ Never r t₀ s j)) → z' = r.posAt s j →
          ∃ m, t₀ ≤ m ∧ m < s + 1 ∧
            (∀ u, colAt r m u ∈ waitingCol → r.posAt m u 1 ≤ r.posAt t₀ j 1) ∧
            (∀ z, Mov r (s + 1) j z → z 1 = r.posAt t₀ j 1 + 3) ∧
            r.posAt (s + 1) j 1 = r.posAt t₀ j 1 + 3 := by
        intro g gz
        obtain ⟨m, a1, a2, a3, a4, a5⟩ := ih g
        exact ⟨m, a1, by omega, a3, fun z hz => by rw [(h4 z).1 hz, gz]; exact a5,
          by rw [h3]; exact a5⟩
      rcases h with h | ⟨h, h'⟩
      · have hc2 : c' = cAlign2 := h2.symm.trans h
        rw [hc2] at e1'
        have hw := src_wait _ _ _ (by rw [← e1']; decide)
        rcases wait_cases _ hw with g | g | g
        · exact absurd e1'.symm (out_om _ _ _ g)
        · rcases out_al (flipX σ (r.posAt s j)) (colAt r s j) g (flipO σ O) with ⟨-, h'⟩ | h'
          · obtain ⟨m, e, hm, S, -, hp⟩ := alp H hs (by omega) g
              (Or.inr ⟨rfl, Or.inr ⟨h5, rfl⟩⟩)
            have hz1 : z' 1 = r.posAt s j 1 := by
              rw [e2', h', flip_apply1, al_v1, flip_apply1]
            have hl := S.land.1
            rw [hp] at hl
            exact ⟨m, hm.h0, by have := hm.h1; omega, fun u hu => by rw [← hp]; exact S.top u hu,
              fun z hz => by rw [(h4 z).1 hz, hz1]; exact hl, by rw [h3]; exact hl⟩
          · rw [h'] at e1'; dsimp only at e1'; rw [← e1'] at g; exact absurd g (PrefreeStep.al2_not_al rfl)
        · rw [g, out_al2] at e1'; dsimp only at e1'; exact absurd e1' (by decide)
      · have hco : c' = cOff ∨ c' = cMid := by unfold Om at h; rw [h2] at h; exact h
        have hz : z' = r.posAt s j := by
          rw [e2]; exact offmid_grule_tgt hσ _ _ _ (by rw [← e1]; exact hco)
        have hw := src_wait _ _ _ (by rw [← e1']; exact om_wait hco)
        rcases wait_cases _ hw with g | g | g
        · exact hstay (Or.inr ⟨g, fun g' => h' (PrefreeStep.never_succ g' h)⟩) hz
        · exfalso
          rcases PrefreeStep.held_al h1 g with g' | ⟨g', -⟩
          · rw [g'] at hco; revert hco; decide
          · rw [← g'] at g; exact PrefreeStep.om_not_al hco (Or.inl g)
        · exact hstay (Or.inl g) hz
    · obtain ⟨m, a1, a2, a3, a4, a5⟩ := ih (by
        rcases h with h | ⟨h, h'⟩
        · exact Or.inl (h3 ▸ h)
        · exact Or.inr ⟨PrefreeStep.om_of h3 h, fun g => h' (PrefreeStep.never_succ g h)⟩)
      have hy := a4 y' h1
      have := seg_h h2 (by rw [hy, a5])
      exact ⟨m, a1, by omega, a3, fun z hz => by rw [h4 z hz]; exact hy, by linarith⟩

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- A waiting robot is never below its place at `t₀`. -/
theorem low_t0 {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ}
    (H : Wd inst r d x y t₀ t) {s : ℕ} (h0 : t₀ ≤ s) (h1 : s ≤ t) {j : Fin k}
    (hw : colAt r s j ∈ waitingCol) : r.posAt t₀ j 1 ≤ r.posAt s j 1 := by
  have hr : ∀ j, (colAt r s j = cAlign2 ∨ (Om r s j ∧ ¬ Never r t₀ s j)) →
      r.posAt t₀ j 1 ≤ r.posAt s j 1 := by
    intro j h
    obtain ⟨m, -, -, -, -, h⟩ := rise H s h0 h1 j h
    linarith
  rcases wait_cases _ hw with g | g | g
  · by_cases hn : Never r t₀ s j
    · rw [never_pos H h0 h1 hn]
    · exact hr j (Or.inr ⟨g, hn⟩)
  · have : ∃ z, Src (r := r) s j (colAt r s j) z := by
      by_cases hm : ∃ z, Mov r s j z
      · obtain ⟨z, hz⟩ := hm
        exact ⟨z, Or.inr ⟨rfl, Or.inl hz⟩⟩
      · push Not at hm
        exact ⟨_, Or.inr ⟨rfl, Or.inr ⟨hm, rfl⟩⟩⟩
    obtain ⟨z, hz⟩ := this
    obtain ⟨m, e, hm, S, -, hp⟩ := alp H h0 h1 g hz
    have hl := S.land.1
    have := (seg_h hm.seg (by linarith)).1
    rw [hp] at this; exact this
  · exact hr j (Or.inl g)

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- A held output of a robot that dodges was taken in the window. -/
theorem held_fresh {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ}
    (H : Wd inst r d x y t₀ t) : ∀ s, t₀ ≤ s → s ≤ t → ∀ j c z,
    colAt r s j ∈ mvFam → Held r s j c z →
    ∃ m, t₀ ≤ m ∧ m < s ∧ Fresh r m j c z ∧ r.posAt m j = r.posAt s j ∧
      colAt r m j = colAt r s j := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro ht j c z h
    exfalso
    have hcol := readyW_cols (H.A t₀ le_rfl ht).1 j
    revert h hcol; generalize colAt r t₀ j = c; revert c; decide
  | succ s hs ih =>
    intro hst j c z hm h
    rcases rob_step inst r d H.adm s j with ⟨h1, h2, h3, h4⟩ | ⟨-, -, h1, h2, h3, -⟩ |
        ⟨-, c', z', h1, h2, h3, h4, h5, h6⟩ | ⟨-, y', h1, h2, h3, h4, h5, h6, h7⟩
    · obtain ⟨m, a1, a2, a3, a4, a5⟩ := ih (by omega) j c z (h2 ▸ hm) ((h3 c z).1 h)
      exact ⟨m, a1, by omega, a3, by rw [h1]; exact a4, by rw [h2]; exact a5⟩
    · exact ⟨s, hs, by omega, (h3 c z).1 h, h1.symm, h2.symm⟩
    · exact absurd h (h6 c z)
    · exact absurd h (h7 c z)

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- **Height of a `move2` robot**: at least `3` above the waiting robots of a *Look* `m`. -/
theorem mv2_hi {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ}
    (H : Wd inst r d x y t₀ t) : ∀ s, t₀ ≤ s → s ≤ t → ∀ j,
    colAt r s j = cMv2 → ∃ m, t₀ ≤ m ∧ m < s ∧ ∃ h : ℝ, h + 5 < lpY r x t₀ ∧
      (∀ u, colAt r m u ∈ waitingCol → r.posAt m u 1 ≤ h) ∧ h + 3 ≤ r.posAt s j 1 := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro ht j h
    exfalso
    have hcol := readyW_cols (H.A t₀ le_rfl ht).1 j
    rw [h] at hcol; revert hcol; decide
  | succ s hs ih =>
    intro hst j h
    have ih := ih (by omega) j
    rcases rob_step inst r d H.adm s j with ⟨h1, h2, h3, h4⟩ | ⟨-, -, h1, h2, h3, h4, h5, -⟩ |
        ⟨-, c', z', h1, h2, h3, h4, h5, h6⟩ | ⟨-, y', h1, h2, h3, h4, h5, h6, h7⟩
    · obtain ⟨m, a1, a2, b, a3, a4, a5⟩ := ih (h2 ▸ h)
      exact ⟨m, a1, by omega, b, a3, a4, by rw [h1]; exact a5⟩
    · obtain ⟨m, a1, a2, b, a3, a4, a5⟩ := ih (h2 ▸ h)
      exact ⟨m, a1, by omega, b, a3, a4, by rw [h1]; exact a5⟩
    · have hc2 : c' = cMv2 := h2.symm.trans h
      obtain ⟨σ, O, e1⟩ := PrefreeStep.held_src h1
      rw [hc2] at e1
      rcases al_src _ _ _ (by rw [← e1]; decide) with g | g | g | g | g | g
      · rcases al_off _ _ _ (Or.inl g) (by rw [← e1]; decide) with ⟨-, -, -, ⟨-, g'⟩ | ⟨-, -, g' | g'⟩⟩ <;>
          (rw [g'] at e1; dsimp only at e1; exact absurd e1 (by decide))
      · rcases al_off _ _ _ (Or.inr g) (by rw [← e1]; decide) with ⟨-, -, -, ⟨-, g'⟩ | ⟨-, -, g' | g'⟩⟩ <;>
          (rw [g'] at e1; dsimp only at e1; exact absurd e1 (by decide))
      · rcases PrefreeStep.held_al h1 g with g' | ⟨g', -⟩
        · rw [hc2] at g'; exact absurd g' (by decide)
        · rw [← g', hc2] at g; exact absurd g (by decide)
      · obtain ⟨m, hm⟩ := prov H s hs (by omega) j cMv1 (r.posAt s j) (Or.inr rfl)
          (Or.inr ⟨g, Or.inr ⟨h5, rfl⟩⟩)
        have g0 := hm.h0
        have g1 := hm.h1
        obtain ⟨-, F2, e, -, -, -, F3, -⟩ := mv1F (H.A m g0 (by omega)) (H.inv m (by omega))
          (wd_E H m (by omega)) j hm.om _ hm.fr
        exact ⟨m, g0, by omega, r.posAt m j 1, wait5 (H.A m g0 (by omega)) (om_wait hm.om), F2,
          by rw [h3, F3]⟩
      · obtain ⟨m, a1, a2, b, a3, a4, a5⟩ := ih g
        exact ⟨m, a1, by omega, b, a3, a4, by rw [h3]; exact a5⟩
      · rw [g] at e1
        rcases al_mv3 (flipX σ (r.posAt s j)) O with ⟨-, h'⟩ | h' <;>
          (rw [h'] at e1; dsimp only at e1; exact absurd e1 (by decide))
    · have hc : colAt r s j = cMv2 := h3 ▸ h
      obtain ⟨m, a1, a2, b, a3, a4, a5⟩ := ih hc
      obtain ⟨-, -, -, hD, -⟩ := (H.A s hs (by omega)).2
      obtain ⟨e, -, -, hy, -⟩ := hD.2.2.2.2.1 j hc
      have hy1 : y' 1 = lpY r x t₀ + 1 := by rw [hy y' h1, al_v1]
      refine ⟨m, a1, by omega, b, a3, a4, ?_⟩
      obtain ⟨τ, g0, g1, g2⟩ := sg_seg h2
      rw [g2 1]; nlinarith

/-! ### The clause in global coordinates -/

/-- The five alternatives of the clause for a point `q` (in the frame of the robot). -/
def Gl (p : P) (O : Finset (P × Col)) (q : P) : Prop :=
  (upDest' p O (sgn (p 0 - cx O)) 3 0 - p 0) * (q 0 - p 0) +
      (upDest' p O (sgn (p 0 - cx O)) 3 1 - p 1) * (q 1 - p 1) ≤ 0 ∨
    6 < dist q p ∨
    sgn (p 0 - cx O) * (q 0 - p 0) < -2 ∨
    (sgn (p 0 - cx O) * (q 0 - p 0) ≤ -2 ∧
      0 < sgn (p 0 - cx O) * (upDest' p O (sgn (p 0 - cx O)) 3 0 - p 0)) ∨
    ∀ z ∈ segment ℝ p (upDest' p O (sgn (p 0 - cx O)) 3), 2 < dist z q

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- **Two robots less than `2 √3` apart see each other** (shared proof `Shared.ld_near_sees`). -/
theorem near_sees {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (i j : Fin k) (hij : i ≠ j) (hd : dist (c i) (c j) ^ 2 < 12) : SeesFatBoundary c i j :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_near_sees c hsep i j hij hd

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- **The dodge *Look*** of robot `i` at `t`, on the side `e`. -/
structure Lk {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ t : ℕ) (i : Fin k) (σ e : ℝ) : Prop where
  hσ : σ = 1 ∨ σ = -1
  he : e = 1 ∨ e = -1
  om : Om r t i
  hT : TwoPiv (flipO σ (viewAt r t i))
  low : flipX σ (r.posAt t i) 1 < pY (flipO σ (viewAt r t i))
  sec : flipX σ (r.posAt t i) 1 = secY (flipO σ (viewAt r t i))
  sel : DodgeSel (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))
  d0 : 0 < e * (r.posAt t i 0 - cxAt r x y t)
  d1 : e * (r.posAt t i 0 - cxAt r x y t) < radAt r x y t
  sg : sgn (flipX σ (r.posAt t i) 0 - cx (flipO σ (viewAt r t i))) = σ * e
  cx : cx (flipO σ (viewAt r t i)) = σ * cxAt r x y t
  sp : ∀ a b, a ≠ b → 2 ≤ dist (r.posAt t a) (r.posAt t b)

/-- Flipping the first coordinate by `σ = 1 ∨ σ = -1` preserves signed
horizontal differences up to the factor `σ`: for any `e`, `q` and `p`,
`σ * e * (flipX σ q 0 - flipX σ p 0) = e * (q 0 - p 0)`. -/
theorem fl_diff {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (q p : P) :
    σ * e * (flipX σ q 0 - flipX σ p 0) = e * (q 0 - p 0) := by
  rw [flip_apply0, flip_apply0]; linear_combination (e * (q 0 - p 0)) * sq_sigma hσ

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- The shifted dot product for a dodge *Look*: given `L : Lk r x y t₀ t i σ e`,
there is a weight `w` with `0 ≤ w < 5 / 4` such that for every `q : P`, the dot
product of the `upDest'` displacement from `flipX σ (r.posAt t i)` (in the
flipped view `flipO σ (viewAt r t i)`, on side `σ * e`, with rise `3`) with
`flipX σ q - flipX σ (r.posAt t i)` equals
`w * (e * (q 0 - r.posAt t i 0)) + 3 * (q 1 - r.posAt t i 1)`. -/
theorem lk_shift {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ t : ℕ} {i : Fin k} {σ e : ℝ} (L : Lk r x y t₀ t i σ e) :
    ∃ w : ℝ, 0 ≤ w ∧ w < 5 / 4 ∧
      (∀ q : P, (upDest' (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) (σ * e) 3 0 -
          flipX σ (r.posAt t i) 0) * (flipX σ q 0 - flipX σ (r.posAt t i) 0) +
        (upDest' (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) (σ * e) 3 1 -
          flipX σ (r.posAt t i) 1) * (flipX σ q 1 - flipX σ (r.posAt t i) 1) =
        w * (e * (q 0 - r.posAt t i 0)) + 3 * (q 1 - r.posAt t i 1)) := by
  obtain ⟨h1, h2⟩ := UpAngleFeas.upDest'_shift (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))
    (al_pm L.hσ L.he)
  refine ⟨_, h1, h2, fun q => ?_⟩
  have e1 := UpAngleFeas.upDest'_y (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) (σ * e)
    (show (0 : ℝ) < 3 by norm_num)
  have e2 := fl_diff L.hσ e q (r.posAt t i)
  have e3 := sq_sigma (al_pm L.hσ L.he)
  rw [e1, ← e2, flip_apply1, flip_apply1]
  linear_combination -((upDest' (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) (σ * e) 3 0 -
          flipX σ (r.posAt t i) 0) * (flipX σ q 0 - flipX σ (r.posAt t i) 0)) * e3

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- Clearance against a point not higher than the dodging robot: given
`L : Lk r x y t₀ t i σ e` and `q` with `q 1 ≤ r.posAt t i 1`, if either
`e * (q 0 - r.posAt t i 0) ≤ 0` or `e * (q 0 - r.posAt t i 0) ≤ 13 / 6 ∧ q 1 + 2 ≤ r.posAt t i 1`,
then `Gl (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) (flipX σ q)`. -/
theorem gl_dot {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ t : ℕ} {i : Fin k} {σ e : ℝ} (L : Lk r x y t₀ t i σ e) {q : P}
    (h1 : q 1 ≤ r.posAt t i 1)
    (h : e * (q 0 - r.posAt t i 0) ≤ 0 ∨
      (e * (q 0 - r.posAt t i 0) ≤ 13 / 6 ∧ q 1 + 2 ≤ r.posAt t i 1)) :
    Gl (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) (flipX σ q) := by
  obtain ⟨w, w0, w1, hw⟩ := lk_shift L
  left; rw [L.sg, hw]
  rcases h with h | ⟨h, h'⟩ <;> nlinarith

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- The far case of clearance: given `L : Lk r x y t₀ t i σ e` and `q` with
`q 1 ≤ r.posAt t i 1` and `13 / 6 ≤ dist q (r.posAt t i)`, then
`Gl (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) (flipX σ q)`. -/
theorem gl_far {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ t : ℕ} {i : Fin k} {σ e : ℝ} (L : Lk r x y t₀ t i σ e) {q : P}
    (h1 : q 1 ≤ r.posAt t i 1) (h : 13 / 6 ≤ dist q (r.posAt t i)) :
    Gl (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) (flipX σ q) := by
  have hg := UpAngleFeas.upDest'_clause_far (p := flipX σ (r.posAt t i)) (x := flipX σ q)
    (flipO σ (viewAt r t i)) (al_pm L.hσ L.he) (show (0 : ℝ) < 3 by norm_num)
    (by rw [flip_apply1, flip_apply1]; exact h1) (by rw [PhaseCertificate.flip_dist L.hσ]; exact h)
  unfold Gl; rw [L.sg]
  rcases hg with hg | hg
  · exact Or.inl hg
  · exact Or.inr (Or.inr (Or.inr (Or.inr hg)))

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- **The high case of clearance**: given `L : Lk r x y t₀ t i σ e` and `q` strictly
more than `6` above robot `i` at `t`, i.e. `r.posAt t i 1 + 6 < q 1`, then
`Gl (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) (flipX σ q)`. -/
theorem gl_high {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ t : ℕ} {i : Fin k} {σ e : ℝ} (L : Lk r x y t₀ t i σ e) {q : P}
    (h1 : r.posAt t i 1 + 6 < q 1) :
    Gl (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) (flipX σ q) := by
  right; left
  rw [PhaseCertificate.flip_dist L.hσ]
  linarith [al_dy q (r.posAt t i)]

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- **The out case of clearance**: given `L : Lk r x y t₀ t i σ e` and `q` with
`e * (q 0 - r.posAt t i 0) < -2`, i.e. `q` is more than `2` to the `-e` side of
robot `i` at `t` in the `e`-signed horizontal coordinate, then
`Gl (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) (flipX σ q)`. -/
theorem gl_out {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ t : ℕ} {i : Fin k} {σ e : ℝ} (L : Lk r x y t₀ t i σ e) {q : P}
    (h1 : e * (q 0 - r.posAt t i 0) < -2) :
    Gl (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) (flipX σ q) := by
  right; right; left
  rw [L.sg, fl_diff L.hσ]; exact h1

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- The position of another robot not higher than `i`. -/
theorem gl_pos {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ t : ℕ} {i : Fin k} {σ e : ℝ} (L : Lk r x y t₀ t i σ e) {j : Fin k} (hj : j ≠ i)
    (h1 : r.posAt t j 1 ≤ r.posAt t i 1) :
    Gl (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) (flipX σ (r.posAt t j)) := by
  by_cases hs : SeesFatBoundary (r.posAt t) i j
  · have hg := UpAngleFeas.upDest'_clause (al_pm L.hσ L.he) (show (0 : ℝ) < 3 by norm_num)
      (mem_vw i j σ (Or.inr hs))
      (by show flipX σ (r.posAt t j) 1 ≤ flipX σ (r.posAt t i) 1
          rw [flip_apply1, flip_apply1]; exact h1)
      (by rw [PhaseCertificate.flip_dist L.hσ]; exact L.sp j i hj)
    unfold Gl; rw [L.sg]
    rcases hg with hg | hg
    · exact Or.inl hg
    · exact Or.inr (Or.inr (Or.inr (Or.inr hg)))
  · refine gl_far L h1 ?_
    by_contra hlt
    push Not at hlt
    have h0 : (0 : ℝ) ≤ dist (r.posAt t j) (r.posAt t i) := dist_nonneg
    exact hs (near_sees _ L.sp i j hj.symm (by rw [dist_comm]; nlinarith))

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- Two level robots, one at `2` inwards of the other. -/
theorem lvl_dist {p q : P} {e : ℝ} (he : e = 1 ∨ e = -1) (h1 : q 1 = p 1)
    (h : e * (q 0 - p 0) = -2) : dist q p = 2 := by
  have h2 := al_hdist (a := p) (b := q) he h1.symm (by linarith)
  rw [dist_comm, h2]; linarith

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- A point behind a robot that touches `i` from its inner side. -/
theorem gl_touch {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ t : ℕ} {i : Fin k} {σ e : ℝ} (L : Lk r x y t₀ t i σ e) {j : Fin k} (hj : j ≠ i)
    (h1 : r.posAt t j 1 = r.posAt t i 1) (h2 : e * (r.posAt t j 0 - r.posAt t i 0) = -2)
    (h3 : e * (r.posAt t j 0 - cxAt r x y t) ≤ 0) {q : P} (h : e * (q 0 - r.posAt t i 0) ≤ -2) :
    Gl (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) (flipX σ q) := by
  have hd := lvl_dist L.he h1 h2
  have hs : SeesFatBoundary (r.posAt t) i j :=
    near_sees _ L.sp i j hj.symm (by rw [dist_comm, hd]; norm_num)
  have hm := mem_vw i j σ (Or.inr hs)
  have hd' : dist (flipX σ (r.posAt t j)) (flipX σ (r.posAt t i)) = 2 := by
    rw [PhaseCertificate.flip_dist L.hσ]; exact hd
  have ha := UpAngleFeas.dodge_lean_pos L.low L.sec (fun z hz hne => by
      obtain ⟨f, -, rfl⟩ := vw_sees i σ hz
      rw [PhaseCertificate.flip_dist L.hσ]
      exact L.sp f i (fun g => hne (by rw [g]))) L.sel hd'
    (by rw [L.sg, L.cx, fl_side L.hσ]; exact h3)
  rw [L.sg] at ha
  have hw := UpAngleFeas.upDest'_lean_pos (h := 3) (al_pm L.hσ L.he) (by norm_num)
    ⟨_, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hm, fun g => by
      have g' : flipX σ (r.posAt t j) = flipX σ (r.posAt t i) := g
      rw [g', dist_self] at hd'; norm_num at hd'⟩, hd'⟩, by
      show σ * e * (flipX σ (r.posAt t j) 0 - flipX σ (r.posAt t i) 0) ≤ 0
      rw [fl_diff L.hσ, h2]; norm_num⟩ ha
  right; right; right; left
  rw [L.sg, fl_diff L.hσ]
  exact ⟨h, hw⟩

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- **A dodging robot is outermost** among the level robots inside the window on its side. -/
theorem line_out {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ m : ℕ} (hA : ArrInvW r x y t₀ m) (hinv : Inv r m)
    (hE : ∀ l, colAt r m l ∈ pivFam → l = x ∨ l = y) (i : Fin k) (hom : Om r m i) {z : P}
    (hf : Fresh r m i cMv1 z) {u : Fin k} (hu : u ≠ i) (hy : r.posAt m u 1 = r.posAt m i 1) {e : ℝ}
    (he : e = 1 ∨ e = -1) (h0 : 0 < e * (r.posAt m i 0 - cxAt r x y m))
    (h1 : 0 < e * (r.posAt m u 0 - r.posAt m i 0))
    (h2 : e * (r.posAt m u 0 - cxAt r x y m) < radAt r x y m) : False := by
  obtain ⟨σ, hσ, hc, -⟩ := hf
  obtain ⟨hT, hlow, hsec, hD, -⟩ := mv1_sel _ _ _ hom hc.symm
  have hT : TwoPiv (flipO σ (viewAt r m i)) := hT
  obtain ⟨hcx, -, -⟩ := vw hA hE i hσ hT
  have h5 := wait5 hA (om_wait hom)
  have hno : ∀ l, r.posAt m l 1 ≤ r.posAt m i 1 ∨ r.posAt m i 1 + 2 < r.posAt m l 1 := by
    intro l
    by_cases hl : r.posAt m l 1 + 2 < lpY r x t₀
    · exact Or.inl (top_of hA hinv hE i hσ hT hsec l hl)
    · right; linarith
  obtain ⟨f, hfi, hsee, hfy, hf0, hf1⟩ := al_line (r.posAt m) (sep_of_inv r m hinv) i he hno u hu hy h1
  have hsg : sgn (flipX σ (r.posAt m i) 0 - cx (flipO σ (viewAt r m i))) = σ * e := by
    rw [hcx, flip_apply0]; exact al_sgn hσ he h0
  have hsecm : (flipX σ (r.posAt m f), colAt r m f) ∈ onSec (flipO σ (viewAt r m i)) := by
    have e1 : flipX σ (r.posAt m f) 1 = flipX σ (r.posAt m i) 1 := by
      rw [flip_apply1, flip_apply1, hfy]
    exact UpAngleFeas.mem_onSec hlow hsec (mem_vw i f σ (Or.inr hsee)) e1
  have hw := (hwin_mem hA hE i hσ hT he f).2 ⟨hsecm, by linarith, by linarith⟩
  have h3 := hD.2.2.1
  change ∀ x ∈ hwin (flipO σ (viewAt r m i))
    (sgn (flipX σ (r.posAt m i) 0 - cx (flipO σ (viewAt r m i)))), _ at h3
  have h4 := h3 _ (by rw [hsg]; exact hw)
  change sgn (flipX σ (r.posAt m i) 0 - cx (flipO σ (viewAt r m i))) *
    (flipX σ (r.posAt m f) 0 - flipX σ (r.posAt m i) 0) ≤ 0 at h4
  rw [hsg, fl_diff hσ] at h4
  linarith

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- Sideways shift of a selected aligner. -/
theorem al_fr {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {m : ℕ} (j : Fin k)
    (hom : Om r m j) {c : Col} {z : P} (hc : AlC c) (hf : Fresh r m j c z) :
    ∃ σ a : ℝ, (σ = 1 ∨ σ = -1) ∧ (a = 1 ∨ a = -1) ∧
      AlignSel (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j)) ∧
      TwoPiv (flipO σ (viewAt r m j)) ∧
      flipX σ (r.posAt m j) 1 < pY (flipO σ (viewAt r m j)) ∧
      flipX σ (r.posAt m j) 1 = secY (flipO σ (viewAt r m j)) ∧
      a = alignSide (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j)) ∧
      z = flipX σ (upDest (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j)) a 3) ∧
      0 ≤ σ * a * (z 0 - r.posAt m j 0) ∧ σ * a * (z 0 - r.posAt m j 0) < 5 / 4 := by
  obtain ⟨σ, hσ, h1, h2⟩ := hf
  have h1' : c = (bRule (flipX σ (r.posAt m j)) (colAt r m j) (flipO σ (viewAt r m j))).1 := h1
  have h2' : z = flipX σ (bRule (flipX σ (r.posAt m j)) (colAt r m j) (flipO σ (viewAt r m j))).2 := h2
  have hd : ∀ c : Col, AlC c → c ∈ dodgeFam ∧ c ≠ cMv1 := by unfold AlC; decide
  obtain ⟨hT, hl, hs, h⟩ := al_off _ _ _ hom (by rw [← h1']; exact (hd c hc).1)
  have ha := al_align_pm (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j))
  obtain ⟨u1, u2⟩ := al_up (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j)) _ ha
  have key : ∀ {w : P}, (bRule (flipX σ (r.posAt m j)) (colAt r m j) (flipO σ (viewAt r m j))).2 = w →
      z = flipX σ w := fun h => by rw [h2', h]
  obtain ⟨hA, hz⟩ : AlignSel (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j)) ∧
      z = flipX σ (upDest (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j))
        (alignSide (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j))) 3) := by
    rcases h with ⟨-, h⟩ | ⟨h3, -, h | h⟩
    · rw [h] at h1'; exact absurd h1' (hd c hc).2
    · exact ⟨h3, key (by rw [h])⟩
    · exact ⟨h3, key (by rw [h])⟩
  have hz' : flipX σ z = upDest (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j))
      (alignSide (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j))) 3 := by
    rw [hz]; exact Bridge.fb_flip_flip hσ _
  have e1 := fl_diff hσ (σ * alignSide (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j))) z (r.posAt m j)
  rw [← mul_assoc, sq_sigma hσ, one_mul, hz'] at e1
  exact ⟨σ, _, hσ, ha, hA, hT, hl, hs, rfl, hz, by rw [← e1]; exact u1, by rw [← e1]; exact u2⟩

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- **A selected aligner that crosses the centre leans strictly** away from a robot touching it
from behind. -/
theorem al_strict {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ m : ℕ} (hA : ArrInvW r x y t₀ m) (hinv : Inv r m)
    (hE : ∀ l, colAt r m l ∈ pivFam → l = x ∨ l = y) {j o : Fin k} (hom : Om r m j) {c : Col}
    {z : P} (hc : AlC c) (hf : Fresh r m j c z) {e : ℝ} (S : SelF r x y t₀ m j e c z)
    (hQ : 0 < -e * (r.posAt m j 0 - cxAt r x y m)) (ho : o ≠ j)
    (h1 : r.posAt m o 1 = r.posAt m j 1) (h2 : e * (r.posAt m o 0 - r.posAt m j 0) = -2) :
    0 < e * (z 0 - r.posAt m j 0) := by
  have hsep := sep_of_inv r m hinv
  obtain ⟨σ, a, hσ, ha, hAS, hT, hlow, hsec, hae, hz, -, -⟩ := al_fr j hom hc hf
  have hfs : FS r x y m (σ * a) :=
    fs_of_pivCol hA hE j hσ hT (by rw [hae]; exact als_free _ _ hAS.2.1)
  have hea : σ * a = e := by
    rcases al_eq_or (al_pm hσ ha) S.he with h | h
    · exact h
    · exfalso
      rcases S.s4 with g | g | ⟨-, g⟩
      · rw [g, sub_self, mul_zero] at hQ; exact lt_irrefl _ hQ
      · linarith
      · exact g (h ▸ hfs)
  have hσe : σ * e = a := by rw [← hea, ← mul_assoc, sq_sigma hσ, one_mul]
  have hd := lvl_dist S.he h1 h2
  have hs : SeesFatBoundary (r.posAt m) j o :=
    near_sees _ hsep j o ho.symm (by rw [dist_comm, hd]; norm_num)
  have hno : ∀ w ∈ awayLowS (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j)) (-a),
      w.1 1 < flipX σ (r.posAt m j) 1 := by
    intro w hw
    obtain ⟨hw1, hw2, hw3, hw4⟩ := UpAngleFeas.mem_low.1 hw
    refine lt_of_le_of_ne hw4 fun hw5 => ?_
    obtain ⟨f, -, rfl⟩ := vw_sees j σ hw1
    have hfj : f ≠ j := fun g => hw2 (by rw [g])
    have hfy : r.posAt m f 1 = r.posAt m j 1 := by
      have : flipX σ (r.posAt m f) 1 = flipX σ (r.posAt m j) 1 := hw5
      rwa [flip_apply1, flip_apply1] at this
    have hx : 0 ≤ e * (r.posAt m f 0 - r.posAt m j 0) := by
      have : -a * (flipX σ (r.posAt m f) 0 - flipX σ (r.posAt m j) 0) ≤ 0 := hw3
      rw [← fl_diff hσ, hσe]; linarith
    rcases S.s2 f hfj hfy with g | ⟨g0, g1, g2⟩
    · rw [g, mul_zero] at hQ; exact lt_irrefl _ hQ
    · have g3 : ¬ 0 < e * (r.posAt m f 0 - cxAt r x y m) := g2.resolve_left (by linarith)
      have hne : e ≠ 0 := by rcases S.he with h | h <;> rw [h] <;> norm_num
      have g4 := lt_of_le_of_ne (not_lt.1 g3) (mul_ne_zero hne g0)
      have g5 := g1 (-e) (by rcases S.he with h | h <;> rw [h] <;> norm_num) hQ (by linarith)
      have g6 : e * (r.posAt m f 0 - r.posAt m j 0) = 0 := le_antisymm (by linarith) hx
      have g7 := (mul_eq_zero.1 g6).resolve_left hne
      have := hsep f j hfj
      rw [al_ext (sub_eq_zero.1 g7) hfy, dist_self] at this
      norm_num at this
  have hang := UpAngleFeas.upAngle'_eq_upAngle hno
  have hup : upDest (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j)) a 3 =
      upDest' (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j)) a 3 := by
    unfold upDest upDest'; rw [hang]
  have hd' : dist (flipX σ (r.posAt m o)) (flipX σ (r.posAt m j)) = 2 := by
    rw [PhaseCertificate.flip_dist hσ]; exact hd
  have hw := UpAngleFeas.upDest'_lean_pos (h := 3) (O := flipO σ (viewAt r m j)) ha (by norm_num)
    ⟨_, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_vw j o σ (Or.inr hs), fun g => by
      have g' : flipX σ (r.posAt m o) = flipX σ (r.posAt m j) := g
      rw [g', dist_self] at hd'; norm_num at hd'⟩, hd'⟩, by
      show a * (flipX σ (r.posAt m o) 0 - flipX σ (r.posAt m j) 0) ≤ 0
      rw [← hσe, fl_diff hσ, h2]; norm_num⟩
    (UpAngleFeas.upAngle'_pos fun w hw h => absurd h (hno w hw).ne)
  rw [← hup, ← hσe] at hw
  have hz' : flipX σ z = upDest (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j)) (σ * e) 3 := by
    rw [hz, hσe]; exact Bridge.fb_flip_flip hσ _
  rw [← hz', fl_diff hσ] at hw
  exact hw

/-! ### The reservations of the other robots -/

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- The pending target of a robot: its position, a moving target, or a held output. -/
theorem tgt_cases {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ)
    (j : Fin k) : ((∀ y, ¬ Mov r t j y) ∧ tgt r t j = r.posAt t j) ∨ Mov r t j (tgt r t j) ∨
      ∃ c, Held r t j c (tgt r t j) := by
  cases h : (r.state t).phase j with
  | idle =>
    left
    refine ⟨fun y hy => ?_, by unfold tgt; rw [h]⟩
    unfold Mov at hy; rw [h] at hy; cases hy
  | moving y => right; left; unfold Mov tgt; rw [h]
  | looked a cf =>
    right; right
    obtain ⟨-, -, σ, hσ, e⟩ := tgt_looked inst r d hadm t j a cf h
    exact ⟨_, a, cf, σ, h, hσ, rfl, e⟩

/-- A lower bound on the second coordinate is preserved along a segment: if
`w ∈ segment ℝ p z`, `Y ≤ p 1` and `Y ≤ z 1`, then `Y ≤ w 1`. -/
theorem seg_ge {p z w : P} {Y : ℝ} (hw : w ∈ segment ℝ p z) (h : Y ≤ p 1) (h' : Y ≤ z 1) :
    Y ≤ w 1 := by
  obtain ⟨τ, h0, h1, h2⟩ := PrefreeInv.sg_seg hw
  rw [h2 1]; nlinarith

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- **The points of another reservation below the pivots**: a low position, a leg of a selected
robot, the leg of a dodging robot to the band, or a horizontal leg of an aligner. -/
theorem res_cases {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ}
    (H : Wd inst r d x y t₀ t) (ht : t₀ ≤ t) (j : Fin k) (q : P)
    (hq : q ∈ res r t j) (hY : q 1 < lpY r x t₀) :
    (q = r.posAt t j ∧ r.posAt t j 1 + 2 < lpY r x t₀) ∨
    (∃ c z, (AlC c ∨ c = cMv1) ∧ Src (r := r) t j c z ∧ q ∈ segment ℝ (r.posAt t j) z ∧
      r.posAt t j 1 + 2 < lpY r x t₀) ∨
    (∃ (e : ℝ) (z : P), (e = 1 ∨ e = -1) ∧ 0 < e * (r.posAt t j 0 - cxAt r x y t) ∧
      0 < e * (z 0 - cxAt r x y t) ∧ z 1 = lpY r x t₀ + 1 ∧ q ∈ segment ℝ (r.posAt t j) z ∧
      (colAt r t j = cMv2 ∨ (colAt r t j = cMv1 ∧ ∀ y, ¬ Mov r t j y))) ∨
    (∃ z, ((AlC (colAt r t j) ∧ Held r t j cAlign2 z) ∨ (colAt r t j = cAlign2 ∧ Mov r t j z)) ∧
      z 1 = r.posAt t j 1 ∧ z ∈ res r t j ∧ q ∈ segment ℝ (r.posAt t j) z ∧
      r.posAt t j 1 + 2 < lpY r x t₀) := by
  have hA := H.A t ht le_rfl
  have hW := H.W t ht le_rfl
  have hE := wd_E H t le_rfl
  obtain ⟨-, ⟨-, -, hx1, hy1, -, -, tx, ty⟩, ⟨hrf, -, hVE, -⟩,
    ⟨-, -, -, hM1, hM2, hM3, hM4, -⟩, -⟩ := id hA.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hHN, -, -, hVH, -⟩ := id hW
  have hq' : q ∈ segment ℝ (r.posAt t j) (tgt r t j) := hq
  have hbad : lpY r x t₀ ≤ r.posAt t j 1 → lpY r x t₀ ≤ tgt r t j 1 → False := fun h1 h2 => by
    have := seg_ge hq' h1 h2; linarith
  by_cases hjx : j = x
  · subst hjx; exact absurd hbad (by rw [hx1, tx]; simp)
  by_cases hjy : j = y
  · subst hjy; exact absurd hbad (by rw [hy1, ty]; simp)
  have hc := hrf j hjx hjy
  have hstay : tgt r t j = r.posAt t j → q = r.posAt t j := by
    intro h; rw [h, segment_same] at hq'; exact Set.mem_singleton_iff.1 hq'
  have hpY : ∀ m, t₀ ≤ m → m < t → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      TwoPiv (flipO σ (viewAt r m j)) → pY (flipO σ (viewAt r m j)) = lpY r x t₀ :=
    fun m h1 h2 σ hσ hT => (vw (H.A m h1 h2.le) (wd_E H m h2.le) j hσ hT).2.2
  have hcs : ∀ c : Col, c ∈ restFam → c ∈ waitingCol ∨ c = cMv1 ∨ c = cMv2 ∨ c = cMv3 ∨ c = cMv4 ∨
      c = cVertex ∨ c = cEmove := by decide
  have hT := tgt_cases (r := r) H.adm t j
  rcases hcs _ hc with g | g | g | g | g | g | g
  · -- waiting robots
    have h2 : r.posAt t j 1 + 2 < lpY r x t₀ := by linarith [wait5 hA g]
    rcases hT with ⟨-, e⟩ | hm | ⟨c, hh⟩
    · exact Or.inl ⟨hstay e, h2⟩
    · rcases wait_cases _ g with g | g | g
      · exact Or.inl ⟨hstay (offmid_pending inst r d H.adm t j _ g hm), h2⟩
      · exact Or.inr (Or.inl ⟨_, _, Or.inl g, Or.inr ⟨rfl, Or.inl hm⟩, hq', h2⟩)
      · obtain ⟨m, -, -, -, a4, a5⟩ := rise H t ht le_rfl j (Or.inl g)
        exact Or.inr (Or.inr (Or.inr ⟨_, Or.inr ⟨g, hm⟩, by rw [a4 _ hm, a5],
          right_mem_segment ℝ _ _, hq', h2⟩))
    · rcases wait_cases _ g with g | g | g
      · obtain ⟨σ, hσ, O, e1, e2⟩ := held_iff_looked hh
        have hn : c ∉ candFam ∪ pivFam := by
          obtain ⟨a, cf, σ', hph, hσ', e1', -⟩ := hh
          rw [e1']; exact hHN j a cf hph g σ' hσ'
        have ho := al_off_out (flipX σ (r.posAt t j)) (colAt r t j) (flipO σ O) g
        have e1' : c = (bRule (flipX σ (r.posAt t j)) (colAt r t j) (flipO σ O)).1 := e1
        rw [← e1'] at ho
        have hcc : ∀ c : Col, c ∈ ({cOff, cMid, cAlign1, cMv1, cAlign1o} : Finset Col) ∪ candFam ∪ pivFam →
            c ∉ candFam ∪ pivFam → (c = cOff ∨ c = cMid) ∨ (AlC c ∨ c = cMv1) := by
          unfold AlC; decide
        rcases hcc c ho hn with h | h
        · refine Or.inl ⟨hstay ?_, h2⟩
          rw [e2]; exact offmid_grule_tgt hσ _ _ _ (by rw [← e1]; exact h)
        · exact Or.inr (Or.inl ⟨c, _, h, Or.inl ⟨g, hh⟩, hq', h2⟩)
      · obtain ⟨σ, hσ, O, e1, e2⟩ := held_iff_looked hh
        rcases PrefreeStep.held_al hh g with h | ⟨-, h⟩
        · refine Or.inr (Or.inr (Or.inr ⟨_, Or.inl ⟨g, h ▸ hh⟩, ?_,
            right_mem_segment ℝ _ _, hq', h2⟩))
          have e1' : c = (bRule (flipX σ (r.posAt t j)) (colAt r t j) (flipO σ O)).1 := e1
          have e2' : tgt r t j =
            flipX σ (bRule (flipX σ (r.posAt t j)) (colAt r t j) (flipO σ O)).2 := e2
          rcases out_al (flipX σ (r.posAt t j)) (colAt r t j) g (flipO σ O) with ⟨-, h'⟩ | h'
          · rw [e2', h', flip_apply1, al_v1, flip_apply1]
          · rw [e2', h', Bridge.fb_flip_flip hσ]
        · exact Or.inl ⟨hstay h, h2⟩
      · obtain ⟨σ, hσ, O, e1, e2⟩ := held_iff_looked hh
        refine Or.inl ⟨hstay ?_, h2⟩
        rw [e2]; refine offmid_grule_tgt hσ _ _ _ (Or.inl ?_)
        rw [← e1]; exact PrefreeStep.held_al2 hh g
  · -- `move1`
    have h2 : r.posAt t j 1 + 2 < lpY r x t₀ := by
      rcases (hM1 j g).1.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
    have hmv : colAt r t j ∈ mvFam := by rw [g]; decide
    rcases hT with ⟨-, e⟩ | hm | ⟨c, hh⟩
    · exact Or.inl ⟨hstay e, h2⟩
    · exact Or.inr (Or.inl ⟨cMv1, _, Or.inr rfl, Or.inr ⟨g, Or.inl hm⟩, hq', h2⟩)
    · obtain ⟨m, m0, m1, ⟨σ, hσ, e1, e2⟩, m3, m4⟩ := held_fresh H t ht le_rfl j c _ hmv hh
      have e1' : c = (bRule (flipX σ (r.posAt m j)) (colAt r m j) (flipO σ (viewAt r m j))).1 := e1
      have e2' : tgt r t j =
        flipX σ (bRule (flipX σ (r.posAt m j)) (colAt r m j) (flipO σ (viewAt r m j))).2 := e2
      rw [m4, g] at e1' e2'
      rcases al_mv1 (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j)) with ⟨hT, h'⟩ | h'
      · obtain ⟨e, he, c1, -, c3⟩ := (H.I t ht le_rfl).1.2.2.2 j (Or.inl hmv)
        have hc2 : c = cMv2 := by rw [e1', h']
        have c4 := c3 c _ hh (by rw [hc2]; decide)
        rw [hc2] at c4; rw [g] at c1
        refine Or.inr (Or.inr (Or.inl ⟨e, _, he, (c1.1 (by decide) (by decide)).1,
          (c4.1 (by decide) (by decide)).1, ?_, hq', Or.inr ⟨g, fun y hy => held_not_mov hh hy⟩⟩))
        rw [e2', h', flip_apply1, al_v1, hpY m m0 m1 σ hσ hT]
      · refine Or.inl ⟨hstay ?_, h2⟩
        rw [e2', h', Bridge.fb_flip_flip hσ, m3]
  · -- `move2`
    have hmv : colAt r t j ∈ mvFam := by rw [g]; decide
    obtain ⟨e, he, p1, p2, p3⟩ := hM2 j g
    rcases hT with ⟨hn, e'⟩ | hm | ⟨c, hh⟩
    · have := p3 hn
      exact (hbad (by rw [this, al_v1]; linarith) (by rw [e', this, al_v1]; linarith)).elim
    · have h := p2 _ hm
      refine Or.inr (Or.inr (Or.inl ⟨e, _, he, p1, ?_, by rw [h, al_v1], hq', Or.inl g⟩))
      rw [h, al_v0]; nlinarith [sq_sigma he]
    · have hp := p3 (fun y hy => held_not_mov hh hy)
      have hpos : lpY r x t₀ ≤ r.posAt t j 1 := by rw [hp, al_v1]; linarith
      obtain ⟨m, m0, m1, ⟨σ, hσ, e1, e2⟩, m3, m4⟩ := held_fresh H t ht le_rfl j c _ hmv hh
      have e2' : tgt r t j =
        flipX σ (bRule (flipX σ (r.posAt m j)) (colAt r m j) (flipO σ (viewAt r m j))).2 := e2
      rw [m4, g] at e2'
      refine (hbad hpos ?_).elim
      rcases al_mv2 (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j)) with ⟨hT, h'⟩ | h'
      · rw [e2', h', flip_apply1, al_v1]
        have h1 := al_topY (flipO σ (viewAt r m j))
          (sgn (flipX σ (r.posAt m j) 0 - cx (flipO σ (viewAt r m j))))
        rw [hpY m m0 m1 σ hσ hT] at h1
        exact h1.trans (le_max_left _ _)
      · rw [e2', h', Bridge.fb_flip_flip hσ, m3]; exact hpos
  · -- `move3`
    have hmv : colAt r t j ∈ mvFam := by rw [g]; decide
    obtain ⟨hpos, -, p2⟩ := hM3 j g
    refine (hbad hpos ?_).elim
    rcases hT with ⟨hn, e'⟩ | hm | ⟨c, hh⟩
    · rw [e']; exact hpos
    · exact (p2 _ hm).1
    · obtain ⟨m, m0, m1, ⟨σ, hσ, e1, e2⟩, m3, m4⟩ := held_fresh H t ht le_rfl j c _ hmv hh
      have e2' : tgt r t j =
        flipX σ (bRule (flipX σ (r.posAt m j)) (colAt r m j) (flipO σ (viewAt r m j))).2 := e2
      rw [m4, g] at e2'
      rcases al_mv3 (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j)) with ⟨hT, h'⟩ | h'
      · rw [e2', h', flip_apply1, al_v1]
        have h1 := al_topY (flipO σ (viewAt r m j))
          (sgn (flipX σ (r.posAt m j) 0 - cx (flipO σ (viewAt r m j))))
        rw [hpY m m0 m1 σ hσ hT] at h1
        linarith
      · rw [e2', h', Bridge.fb_flip_flip hσ, m3]; exact hpos
  · -- `move4`
    obtain ⟨hpos, -, p2, -⟩ := hM4 j g
    refine (hbad hpos ?_).elim
    rcases hT with ⟨hn, e'⟩ | hm | ⟨c, hh⟩
    · rw [e']; exact hpos
    · exact (p2 _ hm).1
    · obtain ⟨σ, hσ, O, e1, e2⟩ := held_iff_looked hh
      have e2' : tgt r t j =
        flipX σ (bRule (flipX σ (r.posAt t j)) (colAt r t j) (flipO σ O)).2 := e2
      rw [e2', g, al_mv4, Bridge.fb_flip_flip hσ]; exact hpos
  · -- `vertex`
    obtain ⟨hpos, p2⟩ := hVH j (by rw [g]; decide)
    refine (hbad (by linarith) ?_).elim
    rcases hT with ⟨hn, e'⟩ | hm | ⟨c, hh⟩
    · rw [e']; linarith
    · linarith [p2 _ hm]
    · obtain ⟨σ, hσ, O, e1, e2⟩ := held_iff_looked hh
      have e2' : tgt r t j =
        flipX σ (bRule (flipX σ (r.posAt t j)) (colAt r t j) (flipO σ O)).2 := e2
      rw [e2', g, flip_apply1, al_vertex, flip_apply1]; linarith
  · -- `emove`
    obtain ⟨hpos, p2⟩ := hVH j (by rw [g]; decide)
    refine (hbad (by linarith) ?_).elim
    rcases hT with ⟨hn, e'⟩ | hm | ⟨c, hh⟩
    · rw [e']; linarith
    · linarith [p2 _ hm]
    · obtain ⟨σ, hσ, O, e1, e2⟩ := held_iff_looked hh
      have e2' : tgt r t j =
        flipX σ (bRule (flipX σ (r.posAt t j)) (colAt r t j) (flipO σ O)).2 := e2
      rw [e2', g, al_emove, Bridge.fb_flip_flip hσ]; linarith

/-! ### A robot that never left its place -/

/-- **Two level points at distance at least `2`**: given `e = 1 ∨ e = -1`,
`q 1 = p 1` (so `q` and `p` have the same second coordinate) and `2 ≤ dist q p`,
a non-positive signed horizontal offset `e * (q 0 - p 0) ≤ 0` forces
`e * (q 0 - p 0) ≤ -2`. -/
theorem lvl_two {p q : P} {e : ℝ} (he : e = 1 ∨ e = -1) (h1 : q 1 = p 1) (hd : 2 ≤ dist q p)
    (h : e * (q 0 - p 0) ≤ 0) : e * (q 0 - p 0) ≤ -2 := by
  have h2 := PrefreeGeo.al_hdist (a := p) (b := q) he h1.symm (by linarith)
  rw [dist_comm, h2] at hd; linarith

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- **Clearance for a robot that never moved**: under `H : Wd inst r d x y t₀ t`
with `t₀ ≤ t`, given `L : Lk r x y t₀ t i σ e`, a freshly selected `cMv1`
target, `hf : Fresh r t i cMv1 z₀`, `hN : Never r t₀ t i` (robot `i` never left
`off`/`mid` on `[t₀, t]`), a robot `j ≠ i`, and `q ∈ res r t j` below the
pivots, `hY : q 1 < lpY r x t₀`, then
`Gl (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) (flipX σ q)`. -/
theorem never_clause {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ}
    (H : Wd inst r d x y t₀ t) (ht : t₀ ≤ t) {i : Fin k} {σ e : ℝ}
    (L : Lk r x y t₀ t i σ e) {z₀ : P} (hf : Fresh r t i cMv1 z₀) (hN : Never r t₀ t i)
    {j : Fin k} (hj : j ≠ i) {q : P} (hq : q ∈ res r t j) (hY : q 1 < lpY r x t₀) :
    Gl (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) (flipX σ q) := by
  have hA := H.A t ht le_rfl
  have hE := wd_E H t le_rfl
  have htop : ∀ u, r.posAt t u 1 + 2 < lpY r x t₀ → r.posAt t u 1 ≤ r.posAt t i 1 := fun u hu =>
    top_of hA (H.inv t le_rfl) hE i L.hσ L.hT L.sec u hu
  have h8 := PrefreeWindow.never_low hA (H.W t ht le_rfl) hE hN ht
  have hNm : ∀ m, t₀ ≤ m → m < t → Never r t₀ m i := fun m h1 h2 s a b => hN s a (by omega)
  have hpm : ∀ m, t₀ ≤ m → m < t → r.posAt m i = r.posAt t i := fun m h1 h2 =>
    (never_pos H h1 h2.le (hNm m h1 h2)).trans (never_pos H ht le_rfl hN).symm
  have hwm : ∀ m, t₀ ≤ m → m < t → colAt r m i ∈ waitingCol := fun m h1 h2 =>
    om_wait (hN m h1 h2.le)
  have hinvm := fun m (h : m < t) => H.inv m h.le
  have hne : e ≠ 0 := by rcases L.he with h | h <;> rw [h] <;> norm_num
  rcases res_cases H ht j q hq hY with ⟨h1, h2⟩ | ⟨c, z, hc, hs, hqs, h2⟩ |
      ⟨e1, z, -, -, -, hz, hqs, h2⟩ | ⟨z, h1, -, -, -, h2⟩
  · rw [h1]; exact gl_pos L hj (htop j h2)
  · -- a selected leg: `j` still stands at its selection place `Q`, level with `i`
    obtain ⟨m, hm⟩ := prov H t ht le_rfl j c z hc hs
    have m0 := hm.h0
    have m1 := hm.h1
    have hAm := H.A m m0 m1.le
    have hEm := wd_E H m m1.le
    have hpi := hpm m m0 m1
    have key : z 1 = r.posAt m j 1 + 3 → r.posAt m i 1 ≤ r.posAt m j 1 →
        r.posAt t j = r.posAt m j ∧ r.posAt m j 1 = r.posAt t i 1 := by
      intro hz1 hle
      have g1 := (seg_h hm.seg (by linarith)).1
      have g2 := htop j h2
      rw [hpi] at hle
      obtain ⟨τ, -, -, g3⟩ := sg_seg hm.seg
      have g4 := g3 1
      rw [hz1] at g4
      have g5 : τ = 0 := by linarith
      refine ⟨al_ext ?_ ?_, by linarith⟩
      · rw [g3 0, g5]; ring
      · rw [g3 1, g5]; ring
    -- the end of the argument, from the place `Q` and the lean of the leg
    have fin : r.posAt t j = r.posAt m j → r.posAt m j 1 = r.posAt t i 1 →
        e * (r.posAt m j 0 - r.posAt t i 0) ≤ -2 → e * (z 0 - r.posAt m j 0) ≤ 0 →
        (0 < e * (r.posAt m j 0 - cxAt r x y t) →
          e * (r.posAt m j 0 - r.posAt t i 0) = -2 → e * (z 0 - r.posAt m j 0) < 0) →
        Gl (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) (flipX σ q) := by
      intro f1 f2 f3 f4 f5
      rw [f1] at hqs
      obtain ⟨τ, t0, -, t2⟩ := sg_seg hqs
      have t3 : e * (q 0 - r.posAt t i 0) = e * (r.posAt m j 0 - r.posAt t i 0) +
          τ * (e * (z 0 - r.posAt m j 0)) := by rw [t2 0]; ring
      have t4 := mul_nonneg t0 (neg_nonneg.2 f4)
      by_cases h : e * (q 0 - r.posAt t i 0) < -2
      · exact gl_out L h
      · have t5 : e * (r.posAt m j 0 - r.posAt t i 0) = -2 := by linarith
        by_cases hs : 0 < e * (r.posAt m j 0 - cxAt r x y t)
        · have t6 := f5 hs t5
          have t7 : τ = 0 := by
            by_contra hn
            have := mul_pos (lt_of_le_of_ne t0 (Ne.symm hn)) (neg_pos.2 t6)
            linarith
          have t8 : q 1 = r.posAt m j 1 := by rw [t2 1, t7]; ring
          exact gl_dot L (by linarith) (Or.inl (by linarith))
        · exact gl_touch L hj (by rw [f1]; exact f2) (by rw [f1]; exact t5)
            (by rw [f1]; exact not_lt.1 hs) (by linarith)
    have hsepm := sep_of_inv r m (hinvm m m1)
    rcases hc with hc | hc
    · -- an aligner
      obtain ⟨e', S⟩ := PrefreeWindow.selF hAm (H.W m m0 m1.le) (hinvm m m1) hEm (H.I m m0 m1.le).2.1
        (H.I m m0 m1.le).1 (H.I m m0 m1.le).2.2.2.2 j hm.om
        c z hm.fr hc
      obtain ⟨g1, g2⟩ := key S.land.1 (S.top i (hwm m m0 m1))
      have g3 : r.posAt m i 1 = r.posAt m j 1 := by rw [hpi, g2]
      have d0 := L.d0
      have d1 := L.d1
      rw [hm.cx, ← hpi] at d0 d1
      rw [hm.rd] at d1
      have g4 : e' = -e := by
        rcases al_eq_or S.he L.he with h | h
        · exact absurd ⟨d0, d1⟩ (S.s1 i hj.symm g3 e L.he (h ▸ S.low))
        · exact h
      have g5 : e * (r.posAt m j 0 - r.posAt t i 0) ≤ -2 := by
        rw [← hpi]
        refine lvl_two L.he g3.symm (hsepm j i hj) ?_
        rcases S.s2 i hj.symm g3 with h | ⟨-, h, -⟩
        · have : e * (r.posAt m j 0 - cxAt r x y m) = 0 := by rw [h, mul_zero]
          linarith
        · by_cases hp : 0 < e * (r.posAt m j 0 - cxAt r x y m)
          · linarith [h e L.he hp d0]
          · linarith
      have g6 := S.land.2.1
      rw [g4] at g6
      refine fin g1 g2 g5 (by linarith) fun f1 f2 => ?_
      have := al_strict hAm (hinvm m m1) hEm hm.om hc hm.fr S (o := i)
        (by rw [g4, neg_neg, ← hm.cx]; exact f1) hj.symm g3
        (by rw [g4, hpi]; linarith)
      rw [g4] at this
      linarith
    · -- a dodging robot
      subst hc
      obtain ⟨-, F2, e', he', F3, F4, F5, F6, -⟩ := mv1F hAm (hinvm m m1) hEm j hm.om z hm.fr
      obtain ⟨g1, g2⟩ := key F5 (F2 i (hwm m m0 m1))
      have g3 : r.posAt m i 1 = r.posAt m j 1 := by rw [hpi, g2]
      have d0 := L.d0
      have d1 := L.d1
      rcases al_eq_or he' L.he with h | h
      · exfalso
        subst h
        have hx0 : e' * (r.posAt m j 0 - r.posAt t i 0) ≠ 0 := by
          intro h
          have h' := sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hne)
          have := L.sp j i hj
          rw [al_ext (p := r.posAt t j) (q := r.posAt t i) (by rw [g1]; exact h')
            (by rw [g1]; exact g2), dist_self] at this
          norm_num at this
        rcases lt_or_gt_of_ne hx0 with h | h
        · refine line_out hAm (hinvm m m1) hEm j hm.om hm.fr hj.symm g3 he' F3 ?_ ?_
          · rw [hpi]; linarith
          · rw [hpi, ← hm.cx, ← hm.rd]; exact d1
        · refine line_out hA (H.inv t le_rfl) hE i L.om hf hj (by rw [g1]; exact g2) he' d0 ?_ ?_
          · rw [g1]; exact h
          · rw [g1, hm.cx, hm.rd]; exact F4
      · rw [h] at F3 F6
        rw [← hm.cx] at F3
        refine fin g1 g2 (lvl_two L.he g2 ?_ (by linarith)) (by linarith) fun f1 _ => by linarith
        rw [← g1]; exact L.sp j i hj
  · -- the leg to the band
    have hp : r.posAt t i 1 + 3 ≤ r.posAt t j 1 := by
      rcases h2 with h2 | ⟨h2, h3⟩
      · obtain ⟨m, m0, m1, h, -, a1, a2⟩ := mv2_hi H t ht le_rfl j h2
        have := a1 i (hwm m m0 m1)
        rw [hpm m m0 m1] at this; linarith
      · obtain ⟨m, hm⟩ := prov H t ht le_rfl j cMv1 _ (Or.inr rfl) (Or.inr ⟨h2, Or.inr ⟨h3, rfl⟩⟩)
        have m0 := hm.h0
        have m1 := hm.h1
        obtain ⟨-, F2, -, -, -, -, F5, -⟩ := mv1F (H.A m m0 m1.le) (hinvm m m1) (wd_E H m m1.le) j
          hm.om _ hm.fr
        have := F2 i (hwm m m0 m1)
        rw [hpm m m0 m1] at this; linarith
    have hp2 : lpY r x t₀ - 2 ≤ r.posAt t j 1 := by
      by_contra hn
      linarith [htop j (by linarith)]
    have := seg_ge hqs hp2 (by linarith)
    exact gl_high L (by linarith)
  · -- a placed aligner is higher than `i`
    exfalso
    have g := htop j h2
    rcases h1 with ⟨h1, h3⟩ | ⟨h1, -⟩
    · obtain ⟨m, e', hm, S, -, -⟩ := alp H ht le_rfl h1
        (Or.inr ⟨rfl, Or.inr ⟨fun y hy => held_not_mov h3 hy, rfl⟩⟩)
      have := S.top i (hwm m hm.h0 hm.h1)
      rw [hpm m hm.h0 hm.h1] at this
      linarith [S.land.1]
    · obtain ⟨m, m0, m1, a1, -, a2⟩ := rise H t ht le_rfl j (Or.inl h1)
      have := a1 i (hwm m m0 m1)
      rw [hpm m m0 m1] at this
      linarith

/-! ### A placed former aligner -/

open PrefreeSel PrefreeInv PrefreeGeo PhaseCertArrStepExpND in
/-- **Clearance for a placed former aligner**: under `H : Wd inst r d x y t₀ t`
with `t₀ ≤ t`, given `L : Lk r x y t₀ t i σ e` and `hN : ¬ Never r t₀ t i`
(robot `i` left `off`/`mid` at some time in `[t₀, t]`; it is a landed former
aligner), a robot
`j ≠ i`, and `q ∈ res r t j` below the pivots, `hY : q 1 < lpY r x t₀`, then
`Gl (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) (flipX σ q)`. -/
theorem landed_clause {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ}
    (H : Wd inst r d x y t₀ t) (ht : t₀ ≤ t) {i : Fin k} {σ e : ℝ}
    (L : Lk r x y t₀ t i σ e) (hN : ¬ Never r t₀ t i)
    {j : Fin k} (hj : j ≠ i) {q : P} (hq : q ∈ res r t j) (hY : q 1 < lpY r x t₀) :
    Gl (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) (flipX σ q) := by
  have hA := H.A t ht le_rfl
  have hE := wd_E H t le_rfl
  have hR := r7 hA
  have htop : ∀ u, r.posAt t u 1 + 2 < lpY r x t₀ → r.posAt t u 1 ≤ r.posAt t i 1 := fun u hu =>
    top_of hA (H.inv t le_rfl) hE i L.hσ L.hT L.sec u hu
  obtain ⟨⟨Q, hQ, hQ2⟩, -, -, hB⟩ := (H.I t ht le_rfl).1
  have hai : Act r t₀ t i := Or.inr (Or.inr ⟨L.om, hN⟩)
  have hKi := (hQ i hai).2.resolve_right (PrefreeWindow.kb_landed L.om hN)
  have hD := PrefreeWindow.ka_landed hA L.om hN hKi
  have hei : (Q i).1 = e := PrefreeStep.same_side hKi.he L.he (by linarith) L.d0
  rw [hei] at hD hKi
  obtain ⟨mi, i0, i1, i2, -, i3⟩ := rise H t ht le_rfl i (Or.inr ⟨L.om, hN⟩)
  have hee := sq_sigma L.he
  -- the side of another selected robot
  have hKj : Act r t₀ t j → KA r x y t₀ t j (Q j).2 (-e) := by
    intro ha
    rcases (hQ j ha).2 with h | h
    · have h1 := hQ2 i j hj.symm hai ha (hei.symm ▸ hKi) h
      rcases al_eq_or h.he L.he with g | g
      · exact absurd (hei.trans g.symm) h1
      · rw [g] at h; exact h
    · exact absurd hai (h.uq i hj.symm)
  -- a point on the other side
  have hout : ∀ {w : P}, e * (w 0 - cxAt r x y t) ≤ 5 / 4 → e * (w 0 - r.posAt t i 0) < -2 := by
    intro w hw; linarith
  rcases res_cases H ht j q hq hY with ⟨h1, h2⟩ | ⟨c, z, hc, hs, hqs, h2⟩ |
      ⟨e1, z, he1, h1, h3, -, hqs, h2⟩ | ⟨z, h1, hz1, hzr, hqs, h2⟩
  · rw [h1]; exact gl_pos L hj (htop j h2)
  · rcases hc with hc | rfl
    · -- an aligner
      obtain ⟨m, e', hm, S, -, hp⟩ := alp H ht le_rfl hc hs
      have m0 := hm.h0
      have m1 := hm.h1
      have hland : LandOK (Q j).2 (cxAt r x y t) (-e) c z := by
        rcases hs with ⟨s1, s2⟩ | ⟨s1, s2⟩
        · have K := hKj (Or.inl ⟨s1, c, z, s2, hc⟩)
          rcases K.st with ⟨-, -, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, -, h⟩
          · exact (h c z s2 hc).1
          · exact absurd (Or.inl h) (PrefreeStep.om_not_al s1)
          · exact absurd (Or.inr h) (PrefreeStep.om_not_al s1)
          · exact absurd hc (h c z s2)
        · subst s1
          have K := hKj (Or.inr (Or.inl (Or.inl hc)))
          rcases K.st with ⟨h, -⟩ | ⟨-, h, h', -⟩ | ⟨h, -⟩ | ⟨h, -⟩
          · exact absurd (Or.inl hc) (PrefreeStep.om_not_al h)
          · rcases s2 with s2 | ⟨s2, s3⟩
            · exact (h z s2).1
            · rw [← s3]; exact (h' s2).1
          · exact absurd hc (PrefreeStep.al2_not_al h)
          · exact absurd (Or.inl hc) (PrefreeStep.om_not_al h)
      -- the leg stays at or below the height of `i`
      have hw : colAt r t j ∈ waitingCol := by
        rcases hs with ⟨s1, -⟩ | ⟨s1, -⟩
        · exact om_wait s1
        · rw [s1]; exact al_wait (Or.inl hc)
      have hwi := wait_back H.adm mi t i1.le hw
      have a1 := (low_t0 H i0 i1.le hwi).trans (i2 j hwi)
      have hz1 := S.land.1
      rw [hp] at hz1
      have hqm : q ∈ segment ℝ (r.posAt m j) z :=
        (convex_segment _ _).segment_subset hm.seg (right_mem_segment ℝ _ _) hqs
      have hq1 : q 1 ≤ r.posAt t i 1 := by
        have := (seg_h hqm (by rw [hp]; linarith)).2
        linarith
      obtain ⟨τ, t0, t1, t2⟩ := sg_seg hqm
      obtain ⟨σ', a, hσ', ha, -, -, -, -, -, -, b1, b2⟩ := al_fr j hm.om hc hm.fr
      have hsh : -(5 / 4) < e * (z 0 - r.posAt m j 0) ∧ e * (z 0 - r.posAt m j 0) < 5 / 4 := by
        rcases al_eq_or L.he (al_pm hσ' ha) with g | g
        · rw [g]; constructor <;> linarith
        · rw [g]; constructor <;> linarith
      have eq1 : e * (q 0 - cxAt r x y t) =
          e * (z 0 - cxAt r x y t) - (1 - τ) * (e * (z 0 - r.posAt m j 0)) := by
        rw [t2 0]; ring
      rcases hland.2.2 with ⟨-, h⟩ | ⟨h0, h⟩
      · have hz0 : e * (z 0 - cxAt r x y t) ≤ 0 := by
          rcases h with h | h
          · rw [h, sub_self, mul_zero]
          · linarith
        refine gl_out L (hout ?_)
        rw [eq1]; nlinarith
      · have hz0 : 0 < e * (z 0 - cxAt r x y t) := by linarith
        have g4 : e' = -e := by
          rcases S.land.2.2 with ⟨g, -⟩ | ⟨-, g⟩
          · rw [h0] at g; exact absurd g (by decide)
          · rw [← hm.cx] at g
            rcases al_eq_or S.he L.he with g' | g'
            · rw [g'] at g; linarith
            · exact g'
        have g5 := S.land.2.1
        rw [g4] at g5
        have g6 := S.s0 e L.he (hm.lw e hKi.low)
        rw [← hm.cx, ← hm.rd] at g6
        have g7 : radAt r x y t ≤ e * (r.posAt m j 0 - cxAt r x y t) := by
          by_contra hn
          exact g6 ⟨by linarith, not_le.1 hn⟩
        refine gl_far L hq1 ?_
        have g8 : 9 / 4 ≤ e * (q 0 - r.posAt t i 0) := by
          have : e * (q 0 - r.posAt t i 0) = e * (r.posAt m j 0 - cxAt r x y t) +
              τ * (e * (z 0 - r.posAt m j 0)) - e * (r.posAt t i 0 - cxAt r x y t) := by
            rw [t2 0]; ring
          rw [this]; nlinarith
        have g9 := pc_abs_x q (r.posAt t i)
        have g10 : e * (q 0 - r.posAt t i 0) ≤ |q 0 - r.posAt t i 0| := by
          rcases L.he with h | h <;> rw [h]
          · rw [one_mul]; exact le_abs_self _
          · rw [neg_one_mul]; exact neg_le_abs _
        linarith
    · -- a dodging robot
      have hdj : Dodger r t j := by
        rcases hs with ⟨s1, s2⟩ | ⟨s1, -⟩
        · exact dodger_iff.2 (Or.inr ⟨s1, z, s2⟩)
        · exact Or.inl (by rw [s1]; decide)
      obtain ⟨e1, he1, c1, c2, c3⟩ := hB j hdj
      have hn3 : ∀ c : Col, (c = cOff ∨ c = cMid) ∨ c = cMv1 → c ≠ cMv3 ∧ c ≠ cMv4 := by decide
      have p1 : 0 < e1 * (r.posAt t j 0 - cxAt r x y t) := by
        obtain ⟨n1, n2⟩ := hn3 (colAt r t j) (by
          rcases hs with ⟨s1, -⟩ | ⟨s1, -⟩
          · exact Or.inl s1
          · exact Or.inr s1)
        exact (c1.1 n1 n2).1
      have p2 : 0 < e1 * (z 0 - cxAt r x y t) := by
        rcases hs with ⟨-, s2⟩ | ⟨s1, s2 | ⟨-, s2⟩⟩
        · exact ((c3 _ z s2 (by decide)).1 (by decide) (by decide)).1
        · have := c2 (by rw [s1]; decide) z s2
          rw [s1] at this
          exact (this.1 (by decide) (by decide)).1
        · rw [← s2]; exact p1
      have g := hKi.nd j hj hdj
      have g1 : e1 = -e := by
        rcases al_eq_or he1 L.he with h | h
        · rw [h] at p1; exact absurd p1 g
        · exact h
      rw [g1] at p1 p2
      obtain ⟨τ, t0, t1, t2⟩ := sg_seg hqs
      refine gl_out L (hout ?_)
      have : e * (q 0 - cxAt r x y t) = (1 - τ) * (e * (r.posAt t j 0 - cxAt r x y t)) +
          τ * (e * (z 0 - cxAt r x y t)) := by rw [t2 0]; ring
      rw [this]; nlinarith
  · -- the leg to the band
    have hdj : Dodger r t j := by
      rcases h2 with h2 | ⟨h2, -⟩ <;> exact Or.inl (by rw [h2]; decide)
    have g := hKi.nd j hj hdj
    have g1 : e1 = -e := by
      rcases al_eq_or he1 L.he with h | h
      · rw [h] at h1; exact absurd h1 g
      · exact h
    rw [g1] at h1 h3
    obtain ⟨τ, t0, t1, t2⟩ := sg_seg hqs
    refine gl_out L (hout ?_)
    have : e * (q 0 - cxAt r x y t) = (1 - τ) * (e * (r.posAt t j 0 - cxAt r x y t)) +
        τ * (e * (z 0 - cxAt r x y t)) := by rw [t2 0]; ring
    rw [this]; nlinarith
  · -- a horizontal leg
    have hz0 : 2 * (e * (z 0 - cxAt r x y t)) = -radAt r x y t := by
      rcases h1 with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · have K := hKj (Or.inr (Or.inl (Or.inl s1)))
        rcases K.st with ⟨h, -⟩ | ⟨-, -, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd (Or.inl s1) (PrefreeStep.om_not_al h)
        · linarith [(h _ z s2 rfl).1]
        · exact absurd s1 (PrefreeStep.al2_not_al h)
        · exact absurd (Or.inl s1) (PrefreeStep.om_not_al h)
      · have K := hKj (Or.inr (Or.inl (Or.inr s1)))
        rcases K.st with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h, -⟩ | ⟨h, -⟩
        · exact absurd (Or.inr s1) (PrefreeStep.om_not_al h)
        · exact absurd h (PrefreeStep.al2_not_al s1)
        · linarith [(h z s2).1]
        · exact absurd (Or.inr s1) (PrefreeStep.om_not_al h)
    have hle := htop j h2
    have hq1 : q 1 = r.posAt t j 1 := by
      obtain ⟨τ, -, -, t2⟩ := sg_seg hqs
      rw [t2 1, hz1]; ring
    by_cases hu : e * (q 0 - r.posAt t i 0) ≤ 0
    · exact gl_dot L (by linarith) (Or.inl hu)
    have hu := not_le.1 hu
    -- the leg passes below `i`
    have hzi : e * (z 0 - r.posAt t i 0) < 0 := by linarith
    have hne : e ≠ 0 := by rcases L.he with h | h <;> rw [h] <;> norm_num
    set a := e * (q 0 - r.posAt t i 0) with hadef
    set b := e * (z 0 - r.posAt t i 0) with hbdef
    have hab : 0 < a - b := by linarith
    have hX : q + (a / (a - b)) • (z - q) ∈ segment ℝ q z := by
      rw [segment_eq_image']
      exact ⟨a / (a - b), ⟨by positivity, by rw [div_le_one hab]; linarith⟩, rfl⟩
    have hX1 : (q + (a / (a - b)) • (z - q)) 1 = r.posAt t j 1 := by
      rw [al_par, hq1, hz1]; ring
    have hX0 : (q + (a / (a - b)) • (z - q)) 0 = r.posAt t i 0 := by
      rw [al_par]
      have h1 : e * (q 0 + a / (a - b) * (z 0 - q 0) - r.posAt t i 0) = 0 := by
        have h2 : e * (z 0 - q 0) = b - a := by rw [hadef, hbdef]; ring
        have h3 : e * (q 0 + a / (a - b) * (z 0 - q 0) - r.posAt t i 0) =
            a + a / (a - b) * (e * (z 0 - q 0)) := by rw [hadef]; ring
        rw [h3, h2]; field_simp; ring
      exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hne)
    have hXj : q + (a / (a - b)) • (z - q) ∈ segment ℝ (r.posAt t j) z :=
      (convex_segment _ _).segment_subset hqs (right_mem_segment ℝ _ _) hX
    have hXr : q + (a / (a - b)) • (z - q) ∈ res r t j :=
      (convex_segment _ _).segment_subset hq hzr hX
    have hd := (H.inv t le_rfl i j hj.symm _ (left_mem_segment ℝ _ _) _ hXr).1
    have hd2 := pc_sep_sq hd
    rw [hX0, hX1] at hd2
    have hh : r.posAt t j 1 + 2 ≤ r.posAt t i 1 := by nlinarith
    by_cases h13 : a ≤ 13 / 6
    · exact gl_dot L (by linarith) (Or.inr ⟨h13, by linarith⟩)
    · refine gl_far L (by linarith) ?_
      have g9 := pc_abs_x q (r.posAt t i)
      have g10 : e * (q 0 - r.posAt t i 0) ≤ |q 0 - r.posAt t i 0| := by
        rcases L.he with h | h <;> rw [h]
        · rw [one_mul]; exact le_abs_self _
        · rw [neg_one_mul]; exact neg_le_abs _
      linarith

/-- **Dodge-*Look* clause after the first ready time** (prefix form, case S1). -/
theorem dodge_post (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (Y : ℝ) (a b : Fin k) (hS : S1Config inst Y a b) (t : ℕ) (i : Fin k)
    (hcert : ∀ s ≤ t, Inv r s ∧ PhaseQ (G inst r Y a b) r a b s)
    (hpost : PostQ r a b t)
    (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle)
    (adv : PlaneAdv k) (cf : Fin k → P × Col) (hph : (r.state (t + 1)).phase i = .looked adv cf)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (hp : p = flipX σ (r.posAt t i))
    (hO : O = (gviewF cf i).image (fun x => (flipX σ x.1, x.2)))
    (hcol : colAt r t i = cOff ∨ colAt r t i = cMid)
    (htwo : TwoPiv O ∧ p 1 < pY O) (hsec : p 1 = secY O) (hboth : BothPivot O)
    (hsel : DodgeSel p O)
    (htgt : tgt r (t + 1) i = flipX σ (upDest' p O (sgn (p 0 - cx O)) 3)) :
    5 < pY O - secY O ∧
      ∀ j, j ≠ i → ∀ q ∈ res r (t + 1) j, (flipX σ q) 1 < pY O →
        (upDest' p O (sgn (p 0 - cx O)) 3 0 - p 0) * ((flipX σ q) 0 - p 0) +
            (upDest' p O (sgn (p 0 - cx O)) 3 1 - p 1) * ((flipX σ q) 1 - p 1) ≤ 0 ∨
          6 < dist (flipX σ q) p ∨
          sgn (p 0 - cx O) * ((flipX σ q) 0 - p 0) < -2 ∨
          (sgn (p 0 - cx O) * ((flipX σ q) 0 - p 0) ≤ -2 ∧
            0 < sgn (p 0 - cx O) * (upDest' p O (sgn (p 0 - cx O)) 3 0 - p 0)) ∨
          ∀ z ∈ segment ℝ p (upDest' p O (sgn (p 0 - cx O)) 3), 2 < dist z (flipX σ q) := by
  have _hk := hk
  have _hinj := hinj
  have _hfat := hfat
  have _hS := hS
  have _hboth := hboth
  have _htgt := htgt
  obtain ⟨x, y, t₀, hxy, ht0, ⟨-, hWin⟩, hH⟩ := hpost
  have hent : Entrants r {x, y} t := by rw [hxy]; exact (hcert t le_rfl).2.1
  have hinv : ∀ s ≤ t, Inv r s := fun s hs => (hcert s hs).1
  have H : Wd inst r d x y t₀ t := ⟨hadm, hH, hWin, hinv, hent,
    PrefreeWindow.al_window_inv inst r d hadm x y t₀ t hH hWin hinv hent⟩
  -- the held snapshot is the configuration at `t`
  have hcf : cf = (r.state t).seen := by
    rcases PrefreeGeo.dg_rstep inst r d hadm t i with ⟨-, -, h⟩ | ⟨-, -, -, -, h⟩ | ⟨h, -⟩ |
        ⟨_, _, h, -⟩ | ⟨_, h, -⟩
    · rw [h, hidle] at hph; cases hph
    · rw [h] at hph; cases hph; rfl
    all_goals rw [hev] at h; cases h
  subst hcf
  have hV : O = flipO σ (viewAt r t i) := hO
  subst hV hp
  have hA := hH t ht0 le_rfl
  have hE := wd_E H t le_rfl
  obtain ⟨hcx, -, hpY⟩ := PrefreeSel.vw hA hE i hσ htwo.1
  have hf : PrefreeSel.Fresh r t i cMv1 (flipX σ (upDest' (flipX σ (r.posAt t i))
      (flipO σ (viewAt r t i))
      (sgn (flipX σ (r.posAt t i) 0 - cx (flipO σ (viewAt r t i)))) 3)) := by
    have hb : bRule (flipX σ (r.posAt t i)) (colAt r t i) (flipO σ (viewAt r t i)) =
        (cMv1, upDest' (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))
          (sgn (flipX σ (r.posAt t i) 0 - cx (flipO σ (viewAt r t i)))) 3) := by
      rw [PrefreeGeo.al_bOff _ _ _ hcol]
      unfold offRule interRule
      rw [ite_eq_left htwo, ite_eq_right (not_not.2 hsec), ite_eq_left hboth, ite_eq_left hsel]
    exact ⟨σ, hσ, by rw [gRule_eq, hb], by rw [gRule_eq, hb]⟩
  obtain ⟨-, -, e, he, d0, d1, -⟩ := PrefreeSel.mv1F hA (hinv t le_rfl) hE i hcol _ hf
  have L : Lk r x y t₀ t i σ e := ⟨hσ, he, hcol, htwo.1, htwo.2, hsec, hsel, d0, d1,
    by rw [hcx, flip_apply0]; exact PrefreeGeo.al_sgn hσ he d0, hcx, sep_of_inv r t (hinv t le_rfl)⟩
  refine ⟨?_, fun j hj q hq hqY => ?_⟩
  · rw [← hsec, hpY, flip_apply1]
    linarith [PrefreeSel.wait5 hA (PrefreeSel.om_wait hcol)]
  · have hq' : q ∈ res r t j := (si_res_step r t j (by
      rintro ⟨h, -⟩
      rw [hev] at h; injection h with h; exact hj h.symm)).1 hq
    rw [flip_apply1, hpY] at hqY
    by_cases hN : PrefreeInv.Never r t₀ t i
    · exact never_clause H ht0 L hf hN hj hq' hqY
    · exact landed_clause H ht0 L hN hj hq' hqY

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1Dodge
