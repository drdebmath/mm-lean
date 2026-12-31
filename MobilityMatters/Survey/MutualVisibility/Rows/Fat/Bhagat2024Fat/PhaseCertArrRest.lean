module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertArrRest (piece of #3797)

[Bhagat2024Fat] §3.3–3.5, Lemma 3.1. Piece of #3797 (`arr_step : ArrStepObl r a b`, PhaseCertArrStep.lean). **To prove** `arr_rest`: on every admitted run from a legal start, for pivots x, y weakly ready at t₀ ≤ t (`ArrInvW r x y t₀ s` for every s ∈ [t₀, t]), `Inv` up to t+1 and the entrant clause `Entrants r {x, y} (t + 1)`, the clauses of the other robots `RestPart` holds at t + 1. Cases of the step: stale Looks (ReadyW clause (a): ready form, or quiet Compute via `pivot_quiet`/`select_quiet`), Compute, progress, arrive. Former #3622 (blocked: pivot uniqueness did not cover an off/mid Compute without a two-pivot view, which goes through `selectRule`); `hent` now excludes entry into candFam ∪ pivFam, and `select_quiet` gives the stale Compute of an off/mid robot. `hpiv` (the pivot clauses at t+1) is supplied by the sibling piece arr_piv. Import only PhaseCertificateCore (and Mathlib modules / small leaves), never PhaseCertificate, Safety, the Entrants*/Arranged* consumers or a sibling piece. Keep the stub statement exactly.

Proof (hub task #3808).  Only `ArrInv` at `t`, the `EmoveExp` clause of `Win` at `t`, `hent` and
`hpiv` are used.
* Clause 1 (colours): every colour outside `candFam ∪ pivFam` is in `restFam` (`ar_cover`).
* One step of one robot (`ar_one_step`): either the colour is kept and the robot stays or advances
  on the segment to its pending target, or it computes in place.
* Rule facts (all 19 colours): an output in `arFix = {off, mid, pivot, free, expanded, vertex}`
  keeps the robot at its point (`ar_fix_rule`), hence a moving robot of such a colour targets its
  own point (`ar_fix_pending`); an output in `waitingCol` comes from `waitingCol`
  (`ar_wait_src`); an output `vertex` comes from `move4`, `vertex` or `emove` (`ar_vert_src`).
* Clause 2: `off`/`mid` robots do not move; aligning robots stay below `L_p` by `DodgePart`.
* Clause 3: a new `vertex` stands where a `move4`/`vertex`/`emove` robot stood; a moving `emove`
  robot keeps its height (`ExpPart`, applicable by `EmoveExp`).
* Clause 4: pivots showing `pivot`/`free` at `t + 1` did not move (`ar_piv_still`). If a pivot
  was `expanded` at `t`, `ExpPart` puts both pivots at `2 R0` from `cx0`, so `S(t)` is the doubled
  circle on which every `vertex` lies, no robot is `emove`, and no robot dodges. Otherwise an old
  `vertex` uses clause 4 at `t`, a `move4` robot uses `DodgePart`, and `emove` is excluded by
  `EmoveExp`.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.3–3.5, Lemma 3.1 | `arr_rest` | PROVED |
| (rule level) fixed targets, sources of `waitingCol` and `vertex` outputs | `ar_fix_rule`, `ar_wait_src`, `ar_vert_src` | PROVED |
| (run level) one step of one robot, pending targets, still pivots, the step | `ar_one_step`, `ar_fix_pending`, `ar_piv_still`, `ar_rest_core` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrRest

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- The colours whose rule outputs never move the robot. -/
def arFix : Finset Col := {cOff, cMid, cPivot, cPrefree, cFree, cExpanded, cVertex}

/-- Every colour outside `candFam ∪ pivFam` is a colour of `restFam`. -/
theorem ar_cover : ∀ c : Col, c ∉ candFam ∪ pivFam → c ∈ restFam := by decide

/-- The colours of `waitingCol`. -/
theorem ar_wait_cases : ∀ c : Col, c ∈ waitingCol →
    c = cOff ∨ c = cMid ∨ c = cAlign1 ∨ c = cAlign2 ∨ c = cAlign1o := by decide

/-- A pivot colour outside `expFam` is `pivot` or `free`. -/
theorem ar_piv_cases : ∀ c : Col, c ∈ pivFam → c ∉ expFam → c = cPivot ∨ c = cPrefree ∨ c = cFree := by decide

/-- **An output of `arFix` keeps the robot at its point** (rule level, every colour). -/
theorem ar_fix_rule (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 ∈ arFix) : (bRule p col O).2 = p := by
  fin_cases col <;>
    simp (config := {decide := true}) only [bRule, mvRule, ite_true, ite_false] at h ⊢
  all_goals first
    | rfl
    | exact absurd h (by decide)
    | (unfold offRule at h ⊢
       split_ifs at h ⊢ <;> (try unfold selectRule at h ⊢) <;> (try unfold interRule at h ⊢) <;>
         (try split_ifs at h ⊢) <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold candRule at h ⊢; split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold hmoveRule at h ⊢; split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold pivotRule at h ⊢; split_ifs at h ⊢ <;> rfl)
    | (unfold prefreeRule at h ⊢; split_ifs at h ⊢ <;> rfl)
    | (unfold freeRule at h ⊢; split_ifs at h ⊢ <;> rfl)
    | (unfold expRule at h ⊢; split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold expandedRule at h ⊢; split_ifs at h ⊢ <;> rfl)
    | (unfold vertexRule at h ⊢; split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))

/-- The same in global coordinates. -/
theorem ar_fix_grule {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col) (O : Finset (P × Col))
    (h : (gRule σ p col O).1 ∈ arFix) : (gRule σ p col O).2 = p := by
  unfold gRule at h ⊢
  rw [ar_fix_rule _ _ _ h]
  exact Bridge.fb_flip_flip hσ p

/-- **An output of `waitingCol` comes from `waitingCol`** (rule level, every colour). -/
theorem ar_wait_src (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 ∈ waitingCol) : col ∈ waitingCol := by
  fin_cases col <;>
    simp (config := {decide := true}) only [bRule, mvRule, ite_true, ite_false] at h ⊢
  all_goals first
    | decide
    | exact absurd h (by decide)
    | (unfold candRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold hmoveRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold pivotRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold prefreeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold freeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expandedRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold vertexRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))

/-- **An output `vertex` comes from `move4`, `vertex` or `emove`** (rule level, every colour). -/
theorem ar_vert_src (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 = cVertex) : col = cMv4 ∨ col = cVertex ∨ col = cEmove := by
  fin_cases col <;>
    simp (config := {decide := true}) only [bRule, mvRule, ite_true, ite_false] at h ⊢
  all_goals first
    | decide
    | exact absurd h (by decide)
    | (unfold offRule at h; split_ifs at h <;> (try unfold selectRule at h) <;>
        (try unfold interRule at h) <;> (try unfold markCol at h) <;>
        (try split_ifs at h) <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold candRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold hmoveRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold pivotRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold prefreeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold freeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expandedRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))

/-- **Pending target of an `arFix` robot**: a moving robot showing a colour of `arFix` targets its
own point. -/
theorem ar_fix_pending {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) :
    ∀ t l (y : P), colAt r t l ∈ arFix → (r.state t).phase l = .moving y →
      y = r.posAt t l := by
  intro t
  induction t with
  | zero =>
    intro l y _ h
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    intro l y hc hph
    have hcol : colAt r (t + 1) l ≠ colAt r t l → r.ev t = .compute l := fun hne =>
      (EntryLook.el_col (r.state t) (r.adv t) (r.ev t) l hne).1
    rcases si_cases (r.state t) (r.adv t) (r.ev t) l (r.state (t + 1)) rfl with
      ⟨hc1, hp1⟩ | ⟨-, -, -, hp1⟩ | ⟨he, a, cf, hph0, hc1, hp1⟩ | ⟨y', q, he, hph0, hon, hc1, hp1⟩ |
        ⟨y', -, -, -, hp1⟩
    · have hpos : r.posAt (t + 1) l = r.posAt t l := by
        show ((r.state (t + 1)).conf l).1.1 = ((r.state t).conf l).1.1
        rw [hc1]
      have hcc : colAt r (t + 1) l = colAt r t l := by
        show ((r.state (t + 1)).conf l).1.2 = ((r.state t).conf l).1.2
        rw [hc1]
      rw [hpos]
      exact ih l y (hcc ▸ hc) (hp1 ▸ hph)
    · rw [hp1] at hph; cases hph
    · obtain ⟨hcf, σ, hσ, hcn, hpn⟩ := Bridge.compute_gRule inst r d hadm t l a cf he hph0
      have hpos : r.posAt (t + 1) l = r.posAt t l := hc1
      have hc' : (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ∈ arFix := by
        rw [← hcn]; exact hc
      rw [hpn] at hph
      cases hph
      rw [ar_fix_grule hσ _ _ _ hc', hcf, hpos]
    · have hcc : colAt r (t + 1) l = colAt r t l := by
        by_contra hne
        rw [hcol hne] at he
        cases he
      rw [hp1] at hph
      cases hph
      have hy := ih l y (hcc ▸ hc) hph0
      have hq : q ∈ segment ℝ (r.posAt t l) y := hon
      rw [← hy, segment_same] at hq
      have hpos : r.posAt (t + 1) l = q := hc1
      rw [hpos, Set.mem_singleton_iff.1 hq]
    · rw [hp1] at hph; cases hph

/-- **One step of one robot**: either it keeps its colour and stays or advances on the segment to
its pending target, or it computes in place (not moving) from its colour at `t`. -/
theorem ar_one_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (l : Fin k) :
    (colAt r (t + 1) l = colAt r t l ∧ (r.posAt (t + 1) l = r.posAt t l ∨
      ∃ y : P, (r.state t).phase l = .moving y ∧
        r.posAt (t + 1) l ∈ segment ℝ (r.posAt t l) y)) ∨
    (r.posAt (t + 1) l = r.posAt t l ∧ (∀ y : P, (r.state t).phase l ≠ .moving y) ∧
      ∃ (p : P) (O : Finset (P × Col)), colAt r (t + 1) l = (bRule p (colAt r t l) O).1) := by
  have hcol : colAt r (t + 1) l ≠ colAt r t l → r.ev t = .compute l := fun hne =>
    (EntryLook.el_col (r.state t) (r.adv t) (r.ev t) l hne).1
  rcases si_cases (r.state t) (r.adv t) (r.ev t) l (r.state (t + 1)) rfl with
    ⟨hc1, -⟩ | ⟨-, -, hc1, -⟩ | ⟨he, a, cf, hph0, hc1, -⟩ | ⟨y', q, he, hph0, hon, hc1, -⟩ |
      ⟨y', he, hph0, hc1, -⟩
  · left
    refine ⟨?_, Or.inl ?_⟩
    · show ((r.state (t + 1)).conf l).1.2 = ((r.state t).conf l).1.2
      rw [hc1]
    · show ((r.state (t + 1)).conf l).1.1 = ((r.state t).conf l).1.1
      rw [hc1]
  · left
    refine ⟨?_, Or.inl ?_⟩
    · show ((r.state (t + 1)).conf l).1.2 = ((r.state t).conf l).1.2
      rw [hc1]
    · show ((r.state (t + 1)).conf l).1.1 = ((r.state t).conf l).1.1
      rw [hc1]
  · right
    obtain ⟨-, σ, -, hcn, -⟩ := Bridge.compute_gRule inst r d hadm t l a cf he hph0
    have hcl : (cf l).2 = colAt r t l := congrArg Prod.snd (si_looked r t l a cf hph0).2
    refine ⟨hc1, ?_, flipX σ (cf l).1, flipO σ (gviewF cf l), ?_⟩
    · intro y hy; rw [hph0] at hy; cases hy
    · show ((r.state (t + 1)).conf l).1.2 = _
      rw [hcn, gRule_eq, hcl]
  · left
    have hcc : colAt r (t + 1) l = colAt r t l := by
      by_contra hne
      rw [hcol hne] at he
      cases he
    have hpos : r.posAt (t + 1) l = q := hc1
    refine ⟨hcc, Or.inr ⟨y', hph0, ?_⟩⟩
    rw [hpos]; exact hon
  · left
    have hcc : colAt r (t + 1) l = colAt r t l := by
      by_contra hne
      rw [hcol hne] at he
      cases he
    have hpos : r.posAt (t + 1) l = y' := hc1
    refine ⟨hcc, Or.inr ⟨y', hph0, ?_⟩⟩
    rw [hpos]; exact right_mem_segment ℝ _ _

/-- A robot keeping an `arFix` colour does not move. -/
theorem ar_fix_still {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (l : Fin k)
    (hc : colAt r t l ∈ arFix)
    (h : r.posAt (t + 1) l = r.posAt t l ∨ ∃ y : P, (r.state t).phase l = .moving y ∧
        r.posAt (t + 1) l ∈ segment ℝ (r.posAt t l) y) :
    r.posAt (t + 1) l = r.posAt t l := by
  rcases h with h | ⟨y, hph, hseg⟩
  · exact h
  · rw [ar_fix_pending inst r d hadm t l y hc hph, segment_same] at hseg
    exact Set.mem_singleton_iff.1 hseg

/-- A point of a segment between two points below `c` is below `c`. -/
theorem ar_seg_lt {p q z : P} {c : ℝ} (hp : p 1 < c) (hq : q 1 < c)
    (hz : z ∈ segment ℝ p q) : z 1 < c := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
  show u * p 1 + v * q 1 < c
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (p 1) (q 1)) hu
  have h2 := mul_le_mul_of_nonneg_left (le_max_right (p 1) (q 1)) hv
  have h3 : u * max (p 1) (q 1) + v * max (p 1) (q 1) = max (p 1) (q 1) := by
    rw [← add_mul, huv, one_mul]
  linarith [max_lt hp hq]

/-- A point of a segment between two points not below `c` is not below `c`. -/
theorem ar_seg_ge {p q z : P} {c : ℝ} (hp : c ≤ p 1) (hq : c ≤ q 1)
    (hz : z ∈ segment ℝ p q) : c ≤ z 1 := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
  show c ≤ u * p 1 + v * q 1
  have h1 := mul_le_mul_of_nonneg_left hp hu
  have h2 := mul_le_mul_of_nonneg_left hq hv
  have h3 : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
  linarith

/-- **A pivot showing `pivot`/`free` at `t + 1` did not move** and showed `pivot`, `free` or
`expanded` at `t`. -/
theorem ar_piv_still {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (p : Fin k)
    (hc : colAt r t p ∈ pivFam) (h1 : colAt r (t + 1) p = cPivot ∨ colAt r (t + 1) p = cPrefree ∨ colAt r (t + 1) p = cFree) :
    r.posAt (t + 1) p = r.posAt t p ∧
      (colAt r t p = cPivot ∨ (colAt r t p = cPrefree ∨ colAt r t p = cFree) ∨ colAt r t p = cExpanded) := by
  rcases ar_one_step inst r d hadm t p with ⟨hcc, hm⟩ | ⟨hpos, -, q, O, hcn⟩
  · have hf : colAt r t p ∈ arFix := by
      rw [← hcc]; rcases h1 with h | h | h <;> rw [h] <;> decide
    refine ⟨ar_fix_still inst r d hadm t p hf hm, ?_⟩
    rw [← hcc]
    rcases h1 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · refine ⟨hpos, ?_⟩
    by_cases hx : colAt r t p ∈ expFam
    · refine Or.inr (Or.inr (exp_exit q _ O hx ?_))
      rw [← hcn]; rcases h1 with h | h | h <;> rw [h] <;> decide
    · rcases ar_piv_cases _ hc hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

/-- **The clauses of the other robots at `t + 1`** from `ArrInv` and `EmoveExp` at `t`. -/
theorem ar_rest_core {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ t : ℕ)
    (hA : ArrInv r a b t₀ t) (hEE : EmoveExp r a b t) (hent : Entrants r {a, b} (t + 1)) :
    RestPart r a b t₀ (t + 1) := by
  obtain ⟨-, hP, hR, hD, hE, -, -⟩ := hA
  obtain ⟨hca, hcb, -, -, -, -, -, -⟩ := hP
  obtain ⟨-, hR2, hR3, hR4⟩ := hR
  obtain ⟨-, hD2, -, -, -, -, hD7, hD8⟩ := hD
  -- a new `vertex` stands where a `move4`/`vertex`/`emove` robot stood
  have hV : ∀ l, colAt r (t + 1) l = cVertex → r.posAt (t + 1) l = r.posAt t l ∧
      (colAt r t l = cMv4 ∨ colAt r t l = cVertex ∨ colAt r t l = cEmove) ∧
      (colAt r t l = cMv4 → ∀ y : P, (r.state t).phase l ≠ .moving y) := by
    intro l hl
    rcases ar_one_step inst r d hadm t l with ⟨hcc, hm⟩ | ⟨hpos, hnm, q, O, hcn⟩
    · have hv : colAt r t l = cVertex := hcc ▸ hl
      refine ⟨ar_fix_still inst r d hadm t l (by rw [hv]; decide) hm,
        Or.inr (Or.inl hv), fun h => ?_⟩
      rw [hv] at h; exact absurd h (by decide)
    · exact ⟨hpos, ar_vert_src q _ O (hcn ▸ hl), fun _ => hnm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- clause 1: colours
    intro l hla hlb
    have hn : l ∉ ({a, b} : Finset (Fin k)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hla, hlb⟩
    exact ar_cover _ (hent (t + 1) le_rfl l hn)
  · -- clause 2: waiting robots below `L_p`
    intro l hl
    have hW : colAt r (t + 1) l ∈ waitingCol := by
      rcases hl with h | h | h | h | h <;> rw [h] <;> decide
    rcases ar_one_step inst r d hadm t l with ⟨hcc, hm⟩ | ⟨hpos, -, q, O, hcn⟩
    · rw [hcc] at hW hl
      rcases ar_wait_cases _ hW with h | h | h | h | h
      · rw [ar_fix_still inst r d hadm t l (by rw [h]; decide) hm]; exact hR2 l hl
      · rw [ar_fix_still inst r d hadm t l (by rw [h]; decide) hm]; exact hR2 l hl
      all_goals
        obtain ⟨hy0, hy⟩ := hD2 l (by first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h))
        rcases hm with hm | ⟨y, hph, hseg⟩
        · rw [hm]; exact hR2 l hl
        · exact ar_seg_lt (by linarith) (by linarith [hy y hph]) hseg
    · rw [hpos]
      have hw : colAt r t l ∈ waitingCol := ar_wait_src q _ O (hcn ▸ hW)
      exact hR2 l (ar_wait_cases _ hw)
  · -- clause 3: arc robots not below `L_p`
    intro l hl
    have hl' : colAt r (t + 1) l = cVertex ∨ colAt r (t + 1) l = cEmove := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hl
    rcases hl' with hl' | hl'
    · obtain ⟨hpos, hc, -⟩ := hV l hl'
      rw [hpos]
      rcases hc with h | h | h
      · exact (hD7 l h).1
      · exact hR3 l (by rw [h]; decide)
      · exact hR3 l (by rw [h]; decide)
    · rcases ar_one_step inst r d hadm t l with ⟨hcc, hm⟩ | ⟨hpos, -, q, O, hcn⟩
      · have he : colAt r t l = cEmove := hcc ▸ hl'
        have h3 : lpY r a t₀ ≤ r.posAt t l 1 := hR3 l (by rw [he]; decide)
        rcases hm with hm | ⟨y, hph, hseg⟩
        · rw [hm]; exact h3
        · obtain ⟨cx0, R0, e, -, -, -, -, -, hem, -⟩ := hE (hEE l he)
          have hy : y 1 = r.posAt t l 1 := ((hem l he).2.2.2.2.1 y hph).1
          exact ar_seg_ge h3 (by rw [hy]; exact h3) hseg
      · rw [hpos]
        have hv : colAt r t l = cVertex := emove_src q _ O (hcn ▸ hl')
        exact hR3 l (by rw [hv]; decide)
  · -- clause 4: `vertex` robots on `S(t + 1)`
    intro hpa hpb l hl
    obtain ⟨hpa', hca'⟩ := ar_piv_still inst r d hadm t a hca hpa
    obtain ⟨hpb', hcb'⟩ := ar_piv_still inst r d hadm t b hcb hpb
    have hcx : cxAt r a b (t + 1) = cxAt r a b t := by unfold cxAt; rw [hpa', hpb']
    have hrad : radAt r a b (t + 1) = radAt r a b t := by unfold radAt; rw [hpa', hpb']
    obtain ⟨hlpos, hlc, hlm⟩ := hV l hl
    rw [hcx, hrad, hlpos]
    by_cases hX : colAt r t a ∈ expFam ∨ colAt r t b ∈ expFam
    · obtain ⟨cx0, R0, e, hR0, he, hpp, -, hc3, -, -⟩ := hE hX
      have hA2 : e * (r.posAt t a 0 - cx0) = 2 * R0 := by
        obtain ⟨-, -, -, -, hEd, hPF⟩ := hpp a b e (Or.inl ⟨rfl, rfl, rfl⟩)
        rcases hca' with h | h | h
        · rcases hPF (Or.inl h) with ⟨-, hq⟩ | ⟨h2, -⟩
          · exfalso
            rcases hcb' with h' | (h' | h') | h' <;> rw [h'] at hq <;> exact absurd hq (by decide)
          · exact h2
        · rcases hPF (Or.inr h) with ⟨-, hq⟩ | ⟨h2, -⟩
          · exfalso
            rcases hcb' with h' | (h' | h') | h' <;> rw [h'] at hq <;> exact absurd hq (by decide)
          · exact h2
        · exact hEd h
      have hB2 : -e * (r.posAt t b 0 - cx0) = 2 * R0 := by
        obtain ⟨-, -, -, -, hEd, hPF⟩ := hpp b a (-e) (Or.inr ⟨rfl, rfl, rfl⟩)
        rcases hcb' with h | h | h
        · rcases hPF (Or.inl h) with ⟨-, hq⟩ | ⟨h2, -⟩
          · exfalso
            rcases hca' with h' | (h' | h') | h' <;> rw [h'] at hq <;> exact absurd hq (by decide)
          · exact h2
        · rcases hPF (Or.inr h) with ⟨-, hq⟩ | ⟨h2, -⟩
          · exfalso
            rcases hca' with h' | (h' | h') | h' <;> rw [h'] at hq <;> exact absurd hq (by decide)
          · exact h2
        · exact hEd h
      have hcx0 : cxAt r a b t = cx0 := by
        unfold cxAt
        rcases he with rfl | rfl <;> linarith
      have hrad0 : radAt r a b t = 2 * R0 := by
        unfold radAt
        rcases he with rfl | rfl
        · rw [show r.posAt t a 0 - r.posAt t b 0 = 4 * R0 by linarith,
            abs_of_pos (by linarith)]
          ring
        · rw [show r.posAt t a 0 - r.posAt t b 0 = -(4 * R0) by linarith,
            abs_of_neg (by linarith)]
          ring
      have h3 := hc3 (Or.inl hA2)
      rw [hcx0, hrad0]
      rcases hlc with h | h | h
      · exfalso
        obtain ⟨hda, hdb⟩ := hD8 ⟨l, by rw [h]; decide⟩
        rcases hX with hx | hx
        · rcases hda with h' | h' | h' <;> rw [h'] at hx <;> exact absurd hx (by decide)
        · rcases hdb with h' | h' | h' <;> rw [h'] at hx <;> exact absurd hx (by decide)
      · exact h3.1 l h
      · exact absurd h (h3.2 l)
    · have hna : colAt r t a = cPivot ∨ colAt r t a = cPrefree ∨ colAt r t a = cFree := by
        rcases hca' with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (Or.inl (by rw [h]; decide)) hX
      have hnb : colAt r t b = cPivot ∨ colAt r t b = cPrefree ∨ colAt r t b = cFree := by
        rcases hcb' with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (Or.inr (by rw [h]; decide)) hX
      rcases hlc with h | h | h
      · exact (hD7 l h).2.2.2 (hlm h)
      · exact hR4 hna hnb l h
      · exact absurd (hEE l h) hX

/-- **#3797 piece**: the clauses of the other robots `RestPart` is kept by one step from a weak ready cut. -/
theorem arr_rest (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {x, y} (t + 1))
    (hpiv : PivPart r x y t₀ (t + 1)) :
    RestPart r x y t₀ (t + 1) := by
  have _hk := hk
  have _hinj := hinj
  have _hfat := hfat
  have _hinv := hinv
  have _hpiv := hpiv
  exact ar_rest_core inst r d hadm x y t₀ t (hH t ht le_rfl).2 (hWin t ht le_rfl).1 hent

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrRest
