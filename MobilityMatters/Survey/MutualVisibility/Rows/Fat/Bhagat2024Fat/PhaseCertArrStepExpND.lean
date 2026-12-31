module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertArrStepExpND (piece of #3797)

[Bhagat2024Fat] §3.4–3.5: a pivot enters `expansion` only at a `LockedView` (`expansion_guard`, `expansion_origin`): two pivots, no free space on either side, no moving robot seen. `exp_nd : ExpNoDodgeStepObl r a b` (PROVED): at t+1, if a pivot shows an expansion colour, no robot shows a colour of `dodgeFam` and no held off/mid snapshot outputs `align1`/`move1`. Only the windows on [t0,t] are available (no ArrInv at t+1). Fifth extension (16 Dec ruling (1)): hWin now also gives `FreeSide` (a free pivot, an aligner/dodger or a held align1/mv1 snapshot -> some side has all its vertices 4 below the top of S(t)), `ExpNoFree` (expansion -> no free pivot) and `CutQuiet r t0` (every snapshot held at the cut keeps its robot in place, a pivot snapshot outputs pivot: route the pivots' held snapshots there, gap 3). Case: expansion already at t (ExpNoDodge at t from Win, then one step: dodgeFam is entered only from an off/mid Compute whose snapshot output is align1/mv1, excluded by ExpNoDodge's held clause); entry at t (the locking pivot's Look m saw no moving robot and no free space: show via DodgeExcl, DodgeHeld, AlignHist, Landed and sees_up/sees_line that every aligner/dodger and every held align1/mv1 snapshot would have been seen or excluded).

## Proof

`NDClean r t` is the conclusion of `ExpNoDodge` at `t` without its premise. `nd_clean_step`
carries it over one step when no idle `off`/`mid` robot takes a fresh snapshot at `t` whose rule
outputs `align1`/`move1`. An `off`/`mid` robot enters `dodgeFam` only through `align1` (some seen
pivot `free`) or `move1` (both seen pivots `pivot`) (`nd_om_out`); every other colour stays out of
`dodgeFam` (`nd_rule`).

* **Expansion already at `t`.** `ExpNoDodge` at `t` (Win) gives `NDClean r t`. A fresh *Look* at
  `t` cannot output `align1`: only `x`, `y` show pivot colours (`Entrants`) and neither is `free`
  (`ExpNoFree`). It cannot output `move1`: that needs two seen robots showing `pivot`, hence both
  `x` and `y`, while one of them shows an expansion colour (`nd_fresh`).
* **Entry at `t`.** The event at `t` is the *Compute* of the entering pivot `p`, so no robot looks
  at `t`. Its snapshot was taken at a *Look* `m ∈ [t₀, t)` (`SnapPart`). A snapshot held since the
  cut outputs `pivot` (`CutQuiet`). `expansion_guard` gives `LockedView` at `m`. In that view the
  pivots are `x` and `y`, so the view's centre, radius and `L_p` are `cxAt`, `radAt` and `lpY`
  (`nd_view_piv`). With radius at least `7`, `¬ FreeS` on a side gives a seen `vertex` robot `v`
  on that side with `v.y + 4 > lpY + radAt` (`nd_notfree_high`). On `[m, t]`, `p` keeps `pivot`,
  no robot shows `emove` (`EmoveExp` and `ExpPart`), and `q` never shows `pivot moving`
  (`ExpPart`). The pivots and these `vertex` robots therefore keep their positions and colours
  (`nd_still`). At `t` both sides have such a high `vertex` robot, which contradicts `FreeSide`'s
  conclusion. So no robot shows a `dodgeFam` colour and no held snapshot outputs `align1`/`move1`
  at `t`, and the same holds at `t + 1`.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.4–3.5 | `exp_nd` | PROVED (from the window clauses on `[t₀, t]`, as `ExpNoDodgeStepObl` states) |
| §3.5, entry of an expansion: a high `vertex` robot on each side (no `FreeSide`) | `nd_entry_high` | PROVED |
| ruling (B) (19 Dec): no dodging robot and no held `move1` output during an expansion, without `FreeSide` (from `DodgeExcl`, `DodgeHeld`) | `exp_nd'` | PROVED (step of `ExpNoDodge'` from the windows on `[t₀, t]`; an alternative that nothing uses: `exp_step` uses `exp_nd`.  The remark that `FreeSide` in `Win` is not preserved after a stale `free` *Compute*, W3998G, refers to the program before the `prefree` edit of 22 Dec 2026; for the current program `FreeSide` is a clause of `Win` and its step is proved from `PrefreeInv.freeSide_of`) |
| [Bhagat2024Fat] §3.7 (FreeSpaceChecking) | `nd_notfree_high` | PROVED |
| [Bhagat2024Fat] §3.4 (rules) | `nd_om_out`, `nd_rule`, `nd_piv_exp`, `nd_vertex_out`, `nd_stat_rule_tgt` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrStepExpND

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- The conclusion of `ExpNoDodge` at `t`, without its premise. -/
def NDClean {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) : Prop :=
  ∀ l, colAt r t l ∉ dodgeFam ∧
    ∀ (a' : PlaneAdv k) (cf : Fin k → P × Col), (r.state t).phase l = .looked a' cf →
      (colAt r t l = cOff ∨ colAt r t l = cMid) → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
        (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ∉ ({cAlign1, cMv1, cAlign1o} : Finset Col)

/-- The colours whose rule outputs keep the robot in place. -/
def statFam : Finset Col := {cPivot, cPrefree, cFree, cExpansion, cExpanded, cVertex}

/-- An `off`/`mid` robot enters `dodgeFam` only by `move1` (both seen pivots `pivot`) or by
`align1` (a seen pivot `free`). -/
theorem nd_om_out (p : P) (c : Col) (O : Finset (P × Col)) (hc : c = cOff ∨ c = cMid) :
    (bRule p c O).1 ∉ dodgeFam ∨ ((bRule p c O).1 = cMv1 ∧ BothPivot O) ∨
      (((bRule p c O).1 = cAlign1 ∨ (bRule p c O).1 = cAlign1o) ∧
        (PivCol O 1 cFree ∨ PivCol O (-1) cFree)) := by
  have hb : bRule p c O = offRule p c O := by simp only [bRule, hc, ite_true]
  have hcd : c ∉ dodgeFam := by rcases hc with rfl | rfl <;> decide
  rw [hb]; unfold offRule
  split_ifs
  · unfold interRule
    split_ifs
    all_goals first
      | exact Or.inl hcd
      | exact Or.inr (Or.inl ⟨rfl, ‹BothPivot O›⟩)
      | exact Or.inr (Or.inr ⟨Or.inl rfl, ‹AlignSel p O ∧ FreeS O (alignSide p O)›.1.2.1⟩)
      | exact Or.inr (Or.inr ⟨Or.inr rfl, ‹AlignSel p O ∧ FreeS O (alignSide p O)›.1.2.1⟩)
  · left
    unfold selectRule markCol
    split_ifs <;> first | exact hcd | (dsimp only; decide)

/-- A colour outside `off`, `mid` and `dodgeFam` never outputs a colour of `dodgeFam`. -/
theorem nd_rule (p : P) (c : Col) (O : Finset (P × Col)) (h1 : c ≠ cOff) (h2 : c ≠ cMid)
    (h3 : c ∉ dodgeFam) : (bRule p c O).1 ∉ dodgeFam := by
  have hc : c = cCand ∨ c = cVmove ∨ c = cHmove ∨ c = cAmove ∨ c = cPivot ∨ c = cPrefree ∨ c = cFree ∨
      c = cExpansion ∨ c = cPemove ∨ c = cExpanded ∨ c = cVertex ∨ c = cEmove := by
    revert h1 h2 h3; revert c; decide
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  all_goals first
    | decide
    | (unfold candRule; split_ifs <;> (dsimp only; decide))
    | (unfold hmoveRule; split_ifs <;> (dsimp only; decide))
    | (unfold pivotRule; split_ifs <;> (dsimp only; decide))
    | (unfold prefreeRule; split_ifs <;> (dsimp only; decide))
    | (unfold freeRule; split_ifs <;> (dsimp only; decide))
    | (unfold expRule; split_ifs <;> (dsimp only; decide))
    | (unfold expandedRule; split_ifs <;> (dsimp only; decide))
    | (unfold vertexRule; split_ifs <;> (dsimp only; decide))

/-- A `pivot` or `free` robot enters `expFam` only by `expansion`. -/
theorem nd_piv_exp (p : P) (c : Col) (O : Finset (P × Col)) (hc : c = cPivot ∨ c = cPrefree ∨ c = cFree)
    (h : (bRule p c O).1 ∈ expFam) : (bRule p c O).1 = cExpansion := by
  rcases hc with rfl | rfl | rfl
  all_goals simp (config := {decide := true}) only [bRule, ite_true, ite_false] at h ⊢
  · unfold pivotRule at h ⊢
    split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide))
  · unfold prefreeRule at h ⊢
    split_ifs at h ⊢ <;> (dsimp only at h; exact absurd h (by decide))
  · unfold freeRule at h ⊢
    split_ifs at h ⊢ <;> (dsimp only at h; exact absurd h (by decide))

/-- A `vertex` robot outputs `vertex` or `emove`. -/
theorem nd_vertex_out (p : P) (O : Finset (P × Col)) :
    (bRule p cVertex O).1 = cVertex ∨ (bRule p cVertex O).1 = cEmove := by
  simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  unfold vertexRule
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Every rule output of a colour of `statFam` keeps the robot in place. -/
theorem nd_stat_rule_tgt (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 ∈ statFam) : (bRule p col O).2 = p := by
  fin_cases col
  all_goals
    simp (config := {decide := true}) only [bRule, cOff, cHmove,
      cPivot, cExpanded, cVertex, cAlign1, cAlign2,
      ite_true, ite_false] at h ⊢
  all_goals first
    | rfl
    | (exact absurd h (by decide))
    | (split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold offRule interRule selectRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold candRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold hmoveRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold pivotRule at h ⊢
       split_ifs at h ⊢ <;> rfl)
    | (unfold prefreeRule at h ⊢
       split_ifs at h ⊢ <;> rfl)
    | (unfold freeRule at h ⊢
       split_ifs at h ⊢ <;> rfl)
    | (unfold expRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold expandedRule at h ⊢
       split_ifs at h ⊢ <;> rfl)
    | (unfold vertexRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold mvRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))

/-- The same in global coordinates. -/
theorem nd_stat_grule_tgt {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col)
    (O : Finset (P × Col)) (h : (gRule σ p col O).1 ∈ statFam) : (gRule σ p col O).2 = p := by
  unfold gRule at h ⊢
  rw [nd_stat_rule_tgt _ _ _ h]
  exact Bridge.fb_flip_flip hσ p

/-- **Pending target of a `statFam` robot** (run level): its position. -/
theorem nd_stat_pending {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) :
    ∀ t l (y : P), colAt r t l ∈ statFam → (r.state t).phase l = .moving y → y = r.posAt t l := by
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
      have hc' : (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ∈ statFam := by
        rw [← hcn]; exact hc
      rw [hpn] at hph
      cases hph
      rw [nd_stat_grule_tgt hσ _ _ _ hc', hcf, hpos]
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

/-- A robot showing a colour of `statFam` does not move in one step. -/
theorem nd_still {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (u : ℕ) (j : Fin k)
    (hc : colAt r u j ∈ statFam) : r.posAt (u + 1) j = r.posAt u j := by
  rcases si_cases (r.state u) (r.adv u) (r.ev u) j (r.state (u + 1)) rfl with
      ⟨hc1, -⟩ | ⟨-, -, hc1, -⟩ | ⟨-, a, cf, -, hc1, -⟩ | ⟨y, q, -, hph0, hon, hc1, -⟩ |
        ⟨y, -, hph0, hc1, -⟩
  · show ((r.state (u + 1)).conf j).1.1 = ((r.state u).conf j).1.1
    rw [hc1]
  · show ((r.state (u + 1)).conf j).1.1 = ((r.state u).conf j).1.1
    rw [hc1]
  · exact hc1
  · have hy := nd_stat_pending inst r d hadm u j y hc hph0
    have hq : q ∈ segment ℝ (r.posAt u j) y := hon
    rw [hy, segment_same] at hq
    exact hc1.trans (Set.mem_singleton_iff.1 hq)
  · exact hc1.trans (nd_stat_pending inst r d hadm u j y hc hph0)

/-- A colour changes only by the rule. -/
theorem nd_col_out {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (u : ℕ) (j : Fin k) :
    colAt r (u + 1) j = colAt r u j ∨
      ∃ (p : P) (O : Finset (P × Col)), colAt r (u + 1) j = (bRule p (colAt r u j) O).1 := by
  by_cases h : colAt r (u + 1) j = colAt r u j
  · exact Or.inl h
  · obtain ⟨hcomp, a', cf, hph⟩ := EntryLook.el_col (r.state u) (r.adv u) (r.ev u) j h
    obtain ⟨-, σ, -, hout, -⟩ := Bridge.compute_gRule inst r d hadm u j a' cf hcomp hph
    have hcl : (cf j).2 = colAt r u j := congrArg Prod.snd (si_looked r u j a' cf hph).2
    refine Or.inr ⟨flipX σ (cf j).1, flipO σ (gviewF cf j), ?_⟩
    rw [← hcl]; exact hout

/-- **One step of `NDClean`**, when no fresh snapshot at `t` outputs `align1`/`move1`. -/
theorem nd_clean_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (hC : NDClean r t)
    (hL : ∀ l, r.ev t = .look l → (r.state t).phase l = .idle →
      (colAt r t l = cOff ∨ colAt r t l = cMid) → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
        (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 ∉ ({cAlign1, cMv1, cAlign1o} : Finset Col)) :
    NDClean r (t + 1) := by
  intro l
  obtain ⟨hd, hh⟩ := hC l
  constructor
  · by_cases hcc : colAt r (t + 1) l = colAt r t l
    · rw [hcc]; exact hd
    · obtain ⟨hcomp, a', cf, hph⟩ := EntryLook.el_col (r.state t) (r.adv t) (r.ev t) l hcc
      obtain ⟨-, σ, hσ, hout, -⟩ := Bridge.compute_gRule inst r d hadm t l a' cf hcomp hph
      have hcl : (cf l).2 = colAt r t l := congrArg Prod.snd (si_looked r t l a' cf hph).2
      have hout' : colAt r (t + 1) l =
          (bRule (flipX σ (cf l).1) (colAt r t l) (flipO σ (gviewF cf l))).1 := by
        rw [← hcl]; exact hout
      by_cases hom : colAt r t l = cOff ∨ colAt r t l = cMid
      · rcases nd_om_out (flipX σ (cf l).1) (colAt r t l) (flipO σ (gviewF cf l)) hom with
          h1 | ⟨h1, -⟩ | ⟨h1 | h1, -⟩
        · rw [hout']; exact h1
        · exfalso
          apply hh a' cf hph hom σ hσ
          show (bRule (flipX σ (cf l).1) (cf l).2 (flipO σ (gviewF cf l))).1 ∈ _
          rw [hcl, h1]; decide
        · exfalso
          apply hh a' cf hph hom σ hσ
          show (bRule (flipX σ (cf l).1) (cf l).2 (flipO σ (gviewF cf l))).1 ∈ _
          rw [hcl, h1]; decide
        · exfalso
          apply hh a' cf hph hom σ hσ
          show (bRule (flipX σ (cf l).1) (cf l).2 (flipO σ (gviewF cf l))).1 ∈ _
          rw [hcl, h1]; decide
      · rw [hout']
        exact nd_rule _ _ _ (fun h => hom (Or.inl h)) (fun h => hom (Or.inr h)) hd
  · intro a' cf hph hc σ hσ
    rcases EntryLook.el_step (r.state t) (r.adv t) (r.ev t) l a' cf hph with
      ⟨hph0, hcol⟩ | ⟨hev, hid, -, hcf, hconf⟩
    · have hcc : colAt r (t + 1) l = colAt r t l := hcol
      exact hh a' cf hph0 (hcc ▸ hc) σ hσ
    · have hcc : colAt r (t + 1) l = colAt r t l := congrArg (fun c => (c l).1.2) hconf
      subst hcf
      exact hL l hev hid (hcc ▸ hc) σ hσ

/-- The entries of a flipped view at `m`. -/
theorem nd_view_mem {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (m : ℕ)
    (p : Fin k) (σ : ℝ) (z : P × Col) (hz : z ∈ flipO σ (viewAt r m p)) :
    ∃ j, z = (flipX σ (r.posAt m j), colAt r m j) := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨j, -, rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).1 hw
  exact ⟨j, rfl⟩

/-- **A fresh snapshot during an expansion** outputs neither `align1` nor `move1`. -/
theorem nd_fresh {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (x y : Fin k) (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y)
    (hexp : colAt r t x ∈ expFam ∨ colAt r t y ∈ expFam)
    (hnf : colAt r t x ≠ cFree ∧ colAt r t y ≠ cFree) (l : Fin k)
    (hc : colAt r t l = cOff ∨ colAt r t l = cMid) (σ : ℝ) :
    (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 ∉ ({cAlign1, cMv1, cAlign1o} : Finset Col) := by
  show (bRule (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ (viewAt r t l))).1 ∉ _
  rcases nd_om_out (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ (viewAt r t l)) hc with
    h1 | ⟨-, hb⟩ | ⟨-, hf⟩
  · intro hm
    apply h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h <;> rw [h] <;> decide
  · exfalso
    obtain ⟨⟨z1, hz1, hs1, hc1⟩, ⟨z2, hz2, hs2, hc2⟩⟩ := hb
    obtain ⟨j1, rfl⟩ := nd_view_mem r t l σ z1 (Finset.mem_filter.1 hz1).1
    obtain ⟨j2, rfl⟩ := nd_view_mem r t l σ z2 (Finset.mem_filter.1 hz2).1
    have hc1' : colAt r t j1 = cPivot := hc1
    have hc2' : colAt r t j2 = cPivot := hc2
    have hne : j1 ≠ j2 := by
      rintro rfl
      linarith
    have p1 : colAt r t j1 ∈ pivFam := by rw [hc1']; decide
    have p2 : colAt r t j2 ∈ pivFam := by rw [hc2']; decide
    have hx : colAt r t x = cPivot ∧ colAt r t y = cPivot := by
      rcases hE j1 p1 with h1 | h1 <;> rcases hE j2 p2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [← h1, ← h2]; exact ⟨hc1', hc2'⟩
      · rw [← h1, ← h2]; exact ⟨hc2', hc1'⟩
      · exact absurd (h1.trans h2.symm) hne
    rcases hexp with h | h
    · rw [hx.1] at h; exact absurd h (by decide)
    · rw [hx.2] at h; exact absurd h (by decide)
  · exfalso
    rcases hf with ⟨z, hz, -, hzc⟩ | ⟨z, hz, -, hzc⟩ <;>
    · obtain ⟨j, rfl⟩ := nd_view_mem r t l σ z (Finset.mem_filter.1 hz).1
      have hj : colAt r t j = cFree := hzc
      rcases hE j (by rw [hj]; decide) with h | h
      · rw [h] at hj; exact hnf.1 hj
      · rw [h] at hj; exact hnf.2 hj

/-- **The two pivots in a two-pivot view** at `m`: the view's centre, radius and `L_p` are
those of `x` and `y`. -/
theorem nd_view_piv {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (m : ℕ)
    (p x y : Fin k) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hE : ∀ l, colAt r m l ∈ pivFam → l = x ∨ l = y) (hT : TwoPiv (flipO σ (viewAt r m p))) :
    cx (flipO σ (viewAt r m p)) = σ * ((r.posAt m x 0 + r.posAt m y 0) / 2) ∧
    rad (flipO σ (viewAt r m p)) = |r.posAt m x 0 - r.posAt m y 0| / 2 ∧
    (r.posAt m x 1 = r.posAt m y 1 → pY (flipO σ (viewAt r m p)) = r.posAt m x 1) := by
  have mem : ∀ z ∈ pivs (flipO σ (viewAt r m p)),
      z = (flipX σ (r.posAt m x), colAt r m x) ∨ z = (flipX σ (r.posAt m y), colAt r m y) := by
    intro z hz
    obtain ⟨hzO, hzc⟩ := Finset.mem_filter.1 hz
    obtain ⟨j, rfl⟩ := nd_view_mem r m p σ z hzO
    rcases hE j hzc with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have inx : (flipX σ (r.posAt m x), colAt r m x) ∈ pivs (flipO σ (viewAt r m p)) := by
    by_contra hn
    have hsub : pivs (flipO σ (viewAt r m p)) ⊆ {(flipX σ (r.posAt m y), colAt r m y)} := by
      intro z hz
      rcases mem z hz with rfl | rfl
      · exact absurd hz hn
      · exact Finset.mem_singleton_self _
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton, hT.1] at this
    norm_num at this
  have iny : (flipX σ (r.posAt m y), colAt r m y) ∈ pivs (flipO σ (viewAt r m p)) := by
    by_contra hn
    have hsub : pivs (flipO σ (viewAt r m p)) ⊆ {(flipX σ (r.posAt m x), colAt r m x)} := by
      intro z hz
      rcases mem z hz with rfl | rfl
      · exact Finset.mem_singleton_self _
      · exact absurd hz hn
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton, hT.1] at this
    norm_num at this
  have hne : (pivs (flipO σ (viewAt r m p))).Nonempty := ⟨_, inx⟩
  have hx0 : (flipX σ (r.posAt m x), colAt r m x).1 0 = σ * r.posAt m x 0 := flip_apply0 _ _
  have hy0 : (flipX σ (r.posAt m y), colAt r m y).1 0 = σ * r.posAt m y 0 := flip_apply0 _ _
  have hmin : pxMin (flipO σ (viewAt r m p)) = min (σ * r.posAt m x 0) (σ * r.posAt m y 0) := by
    unfold pxMin
    split_ifs
    apply le_antisymm
    · exact le_min (le_of_le_of_eq (Finset.inf'_le _ inx) hx0)
        (le_of_le_of_eq (Finset.inf'_le _ iny) hy0)
    · apply Finset.le_inf'
      intro z hz
      rcases mem z hz with rfl | rfl
      · rw [hx0]; exact min_le_left _ _
      · rw [hy0]; exact min_le_right _ _
  have hmax : pxMax (flipO σ (viewAt r m p)) = max (σ * r.posAt m x 0) (σ * r.posAt m y 0) := by
    unfold pxMax
    split_ifs
    apply le_antisymm
    · apply Finset.sup'_le
      intro z hz
      rcases mem z hz with rfl | rfl
      · rw [hx0]; exact le_max_left _ _
      · rw [hy0]; exact le_max_right _ _
    · exact max_le (le_of_eq_of_le hx0.symm (Finset.le_sup' (fun z : P × Col => z.1 0) inx))
        (le_of_eq_of_le hy0.symm (Finset.le_sup' (fun z : P × Col => z.1 0) iny))
  refine ⟨?_, ?_, ?_⟩
  · unfold cx; rw [hmin, hmax, min_add_max]; ring
  · unfold rad; rw [hmin, hmax]
    have hab : ∀ A B : ℝ, max A B - min A B = |A - B| := by
      intro A B
      rcases le_total A B with h | h
      · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
    rw [hab, ← mul_sub, abs_mul]
    rcases hσ with rfl | rfl <;> simp
  · intro hyy
    unfold pY
    split_ifs
    have hx1 : (flipX σ (r.posAt m x), colAt r m x).1 1 = r.posAt m x 1 := flip_apply1 _ _
    have hy1 : (flipX σ (r.posAt m y), colAt r m y).1 1 = r.posAt m x 1 := by
      rw [hyy]; exact flip_apply1 _ _
    apply le_antisymm
    · apply Finset.sup'_le
      intro z hz
      rcases mem z hz with rfl | rfl
      · exact le_of_eq hx1
      · exact le_of_eq hy1
    · exact le_of_eq_of_le hx1.symm (Finset.le_sup' (fun z : P × Col => z.1 1) inx)

/-- **No free space on a side** (§3.7, `FreeS`): with radius at least `7`, some seen `vertex`
robot of that side is less than `4` below the top of `S(t)`. -/
theorem nd_notfree_high (O : Finset (P × Col)) (s : ℝ) (hs : s = 1 ∨ s = -1) (hR : 7 ≤ rad O)
    (h : ¬ FreeS O s) :
    ∃ z ∈ O, z.2 = cVertex ∧ 0 < s * (z.1 0 - cx O) ∧ pY O + rad O < z.1 1 + 4 := by
  by_contra hn
  push Not at hn
  apply h
  have hT : pY O ≤ topY O s ∧ topY O s ≤ pY O + rad O - 4 := by
    unfold topY
    split_ifs with hA
    · refine ⟨le_max_left _ _, max_le (by linarith) ?_⟩
      apply Finset.sup'_le
      intro z hz
      obtain ⟨hzO, hzc, hzs, -⟩ := Finset.mem_filter.1 hz
      have := hn z hzO hzc hzs
      linarith
    · constructor <;> linarith
  have hss : s * s = 1 := sq_sigma hs
  have key : s * (arcX O s (topY O s) - cx O) =
      Real.sqrt (rad O ^ 2 - (topY O s - pY O) ^ 2) := by
    unfold arcX
    linear_combination (Real.sqrt (rad O ^ 2 - (topY O s - pY O) ^ 2)) * hss
  unfold FreeS
  constructor
  · rw [key]
    have h0 : 0 ≤ topY O s - pY O := by linarith [hT.1]
    have h1 : topY O s - pY O ≤ rad O - 4 := by linarith [hT.2]
    have h25 : (25 : ℝ) ≤ rad O ^ 2 - (topY O s - pY O) ^ 2 := by
      nlinarith [mul_le_mul h1 h1 h0 (by linarith)]
    calc (5 : ℝ) = Real.sqrt 25 := by
          rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ _ := Real.sqrt_le_sqrt h25
  · linarith [hT.2]

/-- Sign bookkeeping for a flipped side. -/
theorem nd_side {e σ A C : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : 0 < e * σ * (σ * A - σ * C)) :
    0 < e * (A - C) := by
  have key : e * σ * (σ * A - σ * C) = (σ * σ) * (e * (A - C)) := by ring
  rw [key, sq_sigma hσ, one_mul] at h
  exact h

/-- **Entry of an expansion at `t`** (§3.5): the event is the *Compute* of the entering pivot, and
each side of the centre line has a `vertex` robot less than `4` below the top of `S(t)`: the
locking view at the pivot's *Look* had free space on neither side, and its `vertex` robots and both
pivots stay in place up to `t`. No use of `FreeSide`. -/
theorem nd_entry_high {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (ht : t₀ ≤ t) (hA : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hW : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s)
    (hEnt' : ∀ s ≤ t + 1, ∀ l, colAt r s l ∈ pivFam → l = x ∨ l = y)
    (hexp1 : colAt r (t + 1) x ∈ expFam ∨ colAt r (t + 1) y ∈ expFam)
    (hcase : ¬ (colAt r t x ∈ expFam ∨ colAt r t y ∈ expFam)) :
    (∃ p, r.ev t = .compute p) ∧ ∀ e : ℝ, (e = 1 ∨ e = -1) → ∃ v, colAt r t v = cVertex ∧
      0 < e * (r.posAt t v 0 - cxAt r x y t) ∧
      lpY r x t₀ + radAt r x y t < r.posAt t v 1 + 4 := by
  have hCQ := win_cutQuiet (hW t ht le_rfl)
  obtain ⟨p, q, hpq, hp1⟩ : ∃ p q, ((p = x ∧ q = y) ∨ (p = y ∧ q = x)) ∧
      colAt r (t + 1) p ∈ expFam := by
    rcases hexp1 with h | h
    · exact ⟨x, y, Or.inl ⟨rfl, rfl⟩, h⟩
    · exact ⟨y, x, Or.inr ⟨rfl, rfl⟩, h⟩
  have hpq2 : ∀ Q : Fin k → Prop, Q x → Q y → Q p ∧ Q q := by
    intro Q h1 h2
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩
  have hpt : colAt r t p ∉ expFam :=
    (hpq2 (fun j => colAt r t j ∉ expFam) (not_or.1 hcase).1 (not_or.1 hcase).2).1
  have hpiv : ∀ u, t₀ ≤ u → u ≤ t → colAt r u x ∈ pivFam ∧ colAt r u y ∈ pivFam := by
    intro u h1 h2
    obtain ⟨-, ⟨h3, h4, -⟩, -⟩ := (hA u h1 h2).2
    exact ⟨h3, h4⟩
  have hne : colAt r (t + 1) p ≠ colAt r t p := fun h => hpt (h ▸ hp1)
  obtain ⟨hcomp, a', cf, hph⟩ := EntryLook.el_col (r.state t) (r.adv t) (r.ev t) p hne
  obtain ⟨-, σ, hσ, hout, -⟩ := Bridge.compute_gRule inst r d hadm t p a' cf hcomp hph
  have hout1 : (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).1 ∈ expFam := by
    rw [← hout]; exact hp1
  obtain ⟨-, -, -, -, -, hSnap, -⟩ := (hA t ht le_rfl).2
  rcases hSnap p a' cf hph with ⟨m, hm0, hmt, hlook, -, hcf, hnc⟩ | ⟨hph0, -⟩
  swap
  · -- a snapshot held since the cut outputs `pivot`
    exfalso
    have hc0 : (cf p).2 = colAt r t₀ p := congrArg Prod.snd (si_looked r t₀ p a' cf hph0).2
    have hpv0 : colAt r t₀ p = cPivot := by
      obtain ⟨⟨-, h1, h2, -⟩, -⟩ := (hA t₀ le_rfl ht).1
      exact (hpq2 (fun j => colAt r t₀ j = cPivot) h1 h2).1
    have h := (hCQ p a' cf hph0 σ hσ).2 (hc0.trans hpv0)
    rw [h] at hout1
    exact absurd hout1 (by decide)
  subst hcf
  -- the colour of `p` on `[m, t]`
  have hcolp : ∀ u, m ≤ u → u ≤ t → colAt r u p = colAt r m p := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => intro _; rfl
    | succ u hmu ih =>
      intro hut
      rw [col_keep r u p ?_, ih (by omega)]
      intro he
      rcases Nat.lt_or_eq_of_le hmu with h | h
      · exact hnc u h (by omega) he
      · rw [← h, hlook] at he; cases he
  have hct : colAt r t p = colAt r m p := hcolp t hmt.le le_rfl
  have h1' : colAt r m p ∈ pivFam := by
    rw [← hct]; exact (hpq2 (fun j => colAt r t j ∈ pivFam) (hpiv t ht le_rfl).1
      (hpiv t ht le_rfl).2).1
  have h2' : colAt r m p ∉ expFam := by rw [← hct]; exact hpt
  have hpf : colAt r m p = cPivot ∨ colAt r m p = cPrefree ∨ colAt r m p = cFree := by
    revert h1' h2'; generalize colAt r m p = c; revert c; decide
  have hout2 : (bRule (flipX σ (r.posAt m p)) (colAt r m p)
      (flipO σ (viewAt r m p))).1 ∈ expFam := hout1
  obtain ⟨hcm1, hT, -, -, hF1, hF2⟩ :=
    expansion_guard (flipX σ (r.posAt m p)) (colAt r m p) (flipO σ (viewAt r m p)) h1'
      (fun h => h2' (by rw [h]; decide)) (nd_piv_exp _ _ _ hpf hout2)
  have hpu : ∀ u, m ≤ u → u ≤ t → colAt r u p = cPivot :=
    fun u h1 h2 => (hcolp u h1 h2).trans hcm1
  -- no `emove` robot on `[m, t]`
  have noEm : ∀ u, m ≤ u → u ≤ t → ∀ l, colAt r u l ≠ cEmove := by
    intro u h1 h2 l hl
    obtain ⟨hEEu, -⟩ := hW u (by omega) h2
    obtain ⟨-, -, -, -, hExp, -⟩ := (hA u (by omega) h2).2
    obtain ⟨_c0, _R0, _e, -, -, -, -, -, hEm, -⟩ := hExp (hEEu l hl)
    have h3 := (hpq2 (fun j => colAt r u j = cExpansion) (hEm l hl).1 (hEm l hl).2.1).1
    rw [hpu u h1 h2] at h3
    exact absurd h3 (by decide)
  -- `q` keeps a colour of `statFam` on `[m, t]`
  have hqstat : ∀ u, m ≤ u → u ≤ t → colAt r u q ∈ statFam := by
    intro u h1 h2
    have hqp : colAt r u q ∈ pivFam :=
      (hpq2 (fun j => colAt r u j ∈ pivFam) (hpiv u (by omega) h2).1
        (hpiv u (by omega) h2).2).2
    have hqn : colAt r u q ≠ cPemove := by
      intro hq
      obtain ⟨-, -, -, -, hExp, -⟩ := (hA u (by omega) h2).2
      have hin : colAt r u x ∈ expFam ∨ colAt r u y ∈ expFam := by
        rcases hpq with ⟨-, h⟩ | ⟨-, h⟩
        · right; rw [← h, hq]; decide
        · left; rw [← h, hq]; decide
      obtain ⟨c0, R0, e, -, -, hpv, -⟩ := hExp hin
      obtain ⟨ep, hsel⟩ : ∃ ep, (p = x ∧ q = y ∧ ep = e) ∨ (p = y ∧ q = x ∧ ep = -e) := by
        rcases hpq with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact ⟨e, Or.inl ⟨h3, h4, rfl⟩⟩
        · exact ⟨-e, Or.inr ⟨h3, h4, rfl⟩⟩
      obtain ⟨-, -, -, -, -, hpf'⟩ := hpv p q ep hsel
      rcases hpf' (Or.inl (hpu u h1 h2)) with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [hq] at h <;>
        exact absurd h (by decide)
    revert hqp hqn; generalize colAt r u q = c; revert c; decide
  have hconst : ∀ j, (∀ u, m ≤ u → u < t → r.posAt (u + 1) j = r.posAt u j) →
      r.posAt t j = r.posAt m j := by
    intro j hj
    have : ∀ u, m ≤ u → u ≤ t → r.posAt u j = r.posAt m j := by
      intro u hu
      induction u, hu using Nat.le_induction with
      | base => intro _; rfl
      | succ u hmu ih => intro hut; rw [hj u hmu (by omega), ih (by omega)]
    exact this t hmt.le le_rfl
  have hpP : r.posAt t p = r.posAt m p := hconst p (fun u h1 h2 =>
    nd_still inst r d hadm u p (by rw [hpu u h1 h2.le]; decide))
  have hqP : r.posAt t q = r.posAt m q := hconst q (fun u h1 h2 =>
    nd_still inst r d hadm u q (hqstat u h1 h2.le))
  have hxP : r.posAt t x = r.posAt m x ∧ r.posAt t y = r.posAt m y := by
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact ⟨hpP, hqP⟩
    · rw [← h1, ← h2]; exact ⟨hqP, hpP⟩
  have hcxt : cxAt r x y t = cxAt r x y m := by unfold cxAt; rw [hxP.1, hxP.2]
  have hrt : radAt r x y t = radAt r x y m := by unfold radAt; rw [hxP.1, hxP.2]
  -- the `vertex` robots seen at `m` stay
  have hvert : ∀ j, colAt r m j = cVertex →
      colAt r t j = cVertex ∧ r.posAt t j = r.posAt m j := by
    intro j hj
    have hc : ∀ u, m ≤ u → u ≤ t → colAt r u j = cVertex := by
      intro u hu
      induction u, hu using Nat.le_induction with
      | base => intro _; exact hj
      | succ u hmu ih =>
        intro hut
        have hu := ih (by omega)
        rcases nd_col_out inst r d hadm u j with h | ⟨P', O', h⟩
        · rw [h, hu]
        · rw [hu] at h
          rcases nd_vertex_out P' O' with h' | h'
          · rw [h, h']
          · exact absurd (h.trans h') (noEm (u + 1) (by omega) hut j)
    exact ⟨hc t hmt.le le_rfl, hconst j (fun u h1 h2 =>
      nd_still inst r d hadm u j (by rw [hc u h1 h2.le]; decide))⟩
  -- the view at `m`
  obtain ⟨-, ⟨-, -, hyx, hyy, -, hgap, -, -⟩, -⟩ := (hA m hm0 (by omega)).2
  obtain ⟨hcxO, hradO, hpYO⟩ :=
    nd_view_piv r m p x y σ hσ (fun l hl => hEnt' m (by omega) l hl) hT
  have hpY : pY (flipO σ (viewAt r m p)) = lpY r x t₀ := (hpYO (hyx.trans hyy.symm)).trans hyx
  have hR7 : 7 ≤ rad (flipO σ (viewAt r m p)) := by rw [hradO]; linarith
  have hhigh : ∀ e : ℝ, (e = 1 ∨ e = -1) → ∃ v, colAt r t v = cVertex ∧
      0 < e * (r.posAt t v 0 - cxAt r x y t) ∧
      lpY r x t₀ + radAt r x y t < r.posAt t v 1 + 4 := by
    intro e he
    have hs : e * σ = 1 ∨ e * σ = -1 := by
      rcases he with rfl | rfl <;> rcases hσ with rfl | rfl <;> norm_num
    have hF : ¬ FreeS (flipO σ (viewAt r m p)) (e * σ) := by
      rcases hs with h | h <;> rw [h] <;> assumption
    obtain ⟨z, hz, hzc, hzx, hzy⟩ := nd_notfree_high _ _ hs hR7 hF
    obtain ⟨j, rfl⟩ := nd_view_mem r m p σ z hz
    have hjc : colAt r m j = cVertex := hzc
    obtain ⟨hv1, hv2⟩ := hvert j hjc
    refine ⟨j, hv1, ?_, ?_⟩
    · change 0 < e * σ * (flipX σ (r.posAt m j) 0 - cx (flipO σ (viewAt r m p))) at hzx
      rw [flip_apply0, hcxO] at hzx
      rw [hv2, hcxt]
      exact nd_side hσ hzx
    · change pY (flipO σ (viewAt r m p)) + rad (flipO σ (viewAt r m p)) <
        flipX σ (r.posAt m j) 1 + 4 at hzy
      rw [flip_apply1, hpY, hradO] at hzy
      rw [hv2, hrt]
      exact hzy
  exact ⟨⟨p, hcomp⟩, hhigh⟩

/-- **#3797 piece**: the successor `ExpNoDodge` (exp_nd). -/
theorem exp_nd (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) :
    ExpNoDodgeStepObl r a b := by
  intro x y t₀ t hxy ht hA hW _ hEnt _
  have hEnt' : ∀ s ≤ t + 1, ∀ l, colAt r s l ∈ pivFam → l = x ∨ l = y := by
    intro s hs l hl
    by_contra hn
    have hmem : l ∉ ({a, b} : Finset (Fin k)) := by
      rw [← hxy]; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hn
    exact hEnt s hs l hmem (Finset.mem_union_right _ hl)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hEND, ⟨⟨-, hFS, hENF, -⟩, -⟩, -⟩ :=
    hW t ht le_rfl
  intro hexp1
  suffices hC1 : NDClean r (t + 1) from hC1
  by_cases hcase : colAt r t x ∈ expFam ∨ colAt r t y ∈ expFam
  · -- an expansion colour already at `t`
    exact nd_clean_step inst r d hadm t (hEND hcase)
      (fun l _ _ hc σ _ => nd_fresh r t x y (hEnt' t (by omega)) hcase (hENF hcase) l hc σ)
  · -- entry at `t`
    obtain ⟨⟨p, hcomp⟩, hhigh⟩ := nd_entry_high inst r d hadm x y t₀ t ht hA hW hEnt' hexp1 hcase
    -- `FreeSide` at `t` then rules out every aligner, dodger and held align1/mv1 snapshot
    have hfs : ¬ (colAt r t x = cFree ∨ colAt r t y = cFree ∨
        (∃ l, colAt r t l = cAlign1 ∨ colAt r t l = cAlign2 ∨ colAt r t l = cAlign1o) ∨
        (∃ l, ∃ a' : PlaneAdv k, ∃ cf : Fin k → P × Col, (r.state t).phase l = .looked a' cf ∧
          (colAt r t l = cOff ∨ colAt r t l = cMid) ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
            (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ∈ ({cAlign1, cMv1, cAlign1o} : Finset Col)) ∨
        ∃ l, colAt r t l ∈ mvFam) := by
      intro hant
      obtain ⟨e, he, hv⟩ := hFS hant
      obtain ⟨v, hv1, hv2, hv3⟩ := hhigh e he
      have := hv v hv1 hv2
      linarith
    have hC : NDClean r t := by
      intro l
      refine ⟨fun hl => hfs ?_, fun a'' cf' hph' hc σ' hσ' hm => hfs ?_⟩
      · have : colAt r t l ∈ ({cAlign1, cAlign2, cAlign1o} : Finset Col) ∨ colAt r t l ∈ mvFam := by
          revert hl; generalize colAt r t l = c; revert c; decide
        rcases this with h | h
        · right; right; left
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          exact ⟨l, h⟩
        · right; right; right; right; exact ⟨l, h⟩
      · right; right; right; left; exact ⟨l, a'', cf', hph', hc, σ', hσ', hm⟩
    exact nd_clean_step inst r d hadm t hC (fun l hl => by rw [hcomp] at hl; cases hl)

/-- Sources of the dodging colours: a dodging colour, or an `off`/`mid` robot outputting `move1`. -/
theorem nd_mv_src (p : P) (c : Col) (O : Finset (P × Col)) (h : (bRule p c O).1 ∈ mvFam) :
    c ∈ mvFam ∨ ((c = cOff ∨ c = cMid) ∧ (bRule p c O).1 = cMv1) := by
  by_cases hc : c = cOff ∨ c = cMid
  · right
    refine ⟨hc, ?_⟩
    rcases nd_om_out p c O hc with h1 | ⟨h1, -⟩ | ⟨h1 | h1, -⟩
    · exact absurd (by revert h; generalize (bRule p c O).1 = q; revert q; decide) h1
    · exact h1
    · rw [h1] at h; exact absurd h (by decide)
    · rw [h1] at h; exact absurd h (by decide)
  · left
    by_contra hn
    by_cases hd : c ∈ dodgeFam
    · have hal : (c = cAlign1 ∨ c = cAlign1o) ∨ c = cAlign2 := by
        have key : ∀ c : Col, c ∈ dodgeFam → c ∉ mvFam →
            (c = cAlign1 ∨ c = cAlign1o) ∨ c = cAlign2 := by decide
        exact key c hd hn
      rcases hal with hal | rfl
      · have hb : (bRule p c O).1 = cAlign2 ∨ (bRule p c O).1 = c := by
          rcases hal with rfl | rfl <;>
            simp (config := {decide := true}) only [bRule, ite_true, ite_false, or_true, true_or] <;>
            split_ifs <;> simp
        rcases hb with hb | hb <;> rw [hb] at h
        · exact absurd h (by decide)
        · exact hn h
      · have hb : (bRule p cAlign2 O).1 = cOff := by
          simp (config := {decide := true}) only [bRule, ite_true, ite_false]
        rw [hb] at h; exact absurd h (by decide)
    · exact nd_rule p c O (fun e => hc (Or.inl e)) (fun e => hc (Or.inr e)) hd
        (by revert h; generalize (bRule p c O).1 = q; revert q; decide)

/-- **The successor `ExpNoDodge'`** (route (B)): from the windows on `[t₀, t]`, without `FreeSide`.
During an expansion a new `move1` output needs both pivots `pivot` in view (`nd_fresh`). At an
entry, `nd_entry_high` puts a high `vertex` robot on each side, which `DodgeExcl` refuses for a
dodging robot and `DodgeHeld` for a held `move1` output. -/
theorem exp_nd' {k : ℕ} (inst : PlaneInstance k)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ) (ht : t₀ ≤ t)
    (hA : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hW : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hEnt : Entrants r {x, y} (t + 1))
    (hEND : ExpNoDodge' r x y t) : ExpNoDodge' r x y (t + 1) := by
  have hEnt' : ∀ s ≤ t + 1, ∀ l, colAt r s l ∈ pivFam → l = x ∨ l = y := by
    intro s hs l hl
    by_contra hn
    exact hEnt s hs l (by simpa using hn) (Finset.mem_union_right _ hl)
  obtain ⟨-, -, -, hDE, -, -, -, -, -, -, -, -, ⟨⟨hDH, -, hENF, -⟩, -⟩, -⟩ := hW t ht le_rfl
  intro hexp1
  -- no dodger and no held `move1` output at `t`
  have hC : ∀ l, colAt r t l ∉ mvFam ∧
      ∀ (a' : PlaneAdv k) (cf : Fin k → P × Col), (r.state t).phase l = .looked a' cf →
        (colAt r t l = cOff ∨ colAt r t l = cMid) → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
          (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ≠ cMv1 := by
    by_cases hcase : colAt r t x ∈ expFam ∨ colAt r t y ∈ expFam
    · exact hEND hcase
    · obtain ⟨-, hhigh⟩ := nd_entry_high inst r d hadm x y t₀ t ht hA hW hEnt' hexp1 hcase
      intro l
      refine ⟨fun hl => ?_, fun a' cf hph hc σ hσ hm => ?_⟩
      · obtain ⟨e, he, -, -, hv⟩ := hDE l hl
        obtain ⟨v, hv1, hv2, hv3⟩ := hhigh e he
        linarith [hv v hv1 hv2]
      · obtain ⟨e, he, -, -, -, hv⟩ := hDH l a' cf hph hc ⟨σ, hσ, hm⟩
        obtain ⟨v, hv1, hv2, hv3⟩ := hhigh e he
        linarith [hv v hv1 hv2]
  -- no fresh `move1` output at `t`
  have hL : ∀ l, r.ev t = .look l → (colAt r t l = cOff ∨ colAt r t l = cMid) → ∀ σ : ℝ,
      (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 ≠ cMv1 := by
    intro l hev hc σ hm
    by_cases hcase : colAt r t x ∈ expFam ∨ colAt r t y ∈ expFam
    · exact nd_fresh r t x y (hEnt' t (by omega)) hcase (hENF hcase) l hc σ (by rw [hm]; decide)
    · obtain ⟨⟨p, hp⟩, -⟩ := nd_entry_high inst r d hadm x y t₀ t ht hA hW hEnt' hexp1 hcase
      rw [hp] at hev; cases hev
  intro l
  obtain ⟨hd, hh⟩ := hC l
  constructor
  · intro hm
    by_cases hcc : colAt r (t + 1) l = colAt r t l
    · exact hd (hcc ▸ hm)
    · obtain ⟨hcomp, a', cf, hph⟩ := EntryLook.el_col (r.state t) (r.adv t) (r.ev t) l hcc
      obtain ⟨-, σ, hσ, hout, -⟩ := Bridge.compute_gRule inst r d hadm t l a' cf hcomp hph
      have hcl : (cf l).2 = colAt r t l := congrArg Prod.snd (si_looked r t l a' cf hph).2
      have hout' : colAt r (t + 1) l =
          (bRule (flipX σ (cf l).1) (cf l).2 (flipO σ (gviewF cf l))).1 := hout
      rw [hout'] at hm
      rcases nd_mv_src _ _ _ hm with h | ⟨h, h1⟩ <;> rw [hcl] at h
      · exact hd h
      · exact hh a' cf hph h σ hσ h1
  · intro a' cf hph hc σ hσ
    rcases EntryLook.el_step (r.state t) (r.adv t) (r.ev t) l a' cf hph with
      ⟨hph0, hcol⟩ | ⟨hev, -, -, hcf, hconf⟩
    · have hcc : colAt r (t + 1) l = colAt r t l := hcol
      exact hh a' cf hph0 (hcc ▸ hc) σ hσ
    · have hcc : colAt r (t + 1) l = colAt r t l := congrArg (fun c => (c l).1.2) hconf
      subst hcf
      exact hL l hev (hcc ▸ hc) σ

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrStepExpND

