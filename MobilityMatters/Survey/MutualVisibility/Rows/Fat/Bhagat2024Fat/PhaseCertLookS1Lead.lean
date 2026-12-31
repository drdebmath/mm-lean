module

public import MobilityMatters.Survey.MutualVisibility.Shared.DupLdTb1Side
public import MobilityMatters.Survey.MutualVisibility.Shared.DupNearSees
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertNoEntryPreB4
public import MobilityMatters.Survey.MutualVisibility.Shared.LdBHmove
public import MobilityMatters.Survey.MutualVisibility.Shared.LdBCand
public import MobilityMatters.Survey.MutualVisibility.Shared.DupLdSeg
public import MobilityMatters.Survey.MutualVisibility.Shared.DupLdOffCases
public import MobilityMatters.Survey.MutualVisibility.Shared.DupLdNeTgt
public import MobilityMatters.Survey.MutualVisibility.Shared.HmGlob

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertLookS1Lead (piece of #3798)

**To prove** `look_lead_s1`: on every admitted run of case S1, an idle *Look* of a robot showing `cand`, `vertical move` or `horizontal move`, given the prefix certificate, keeps its new reservation separated from every other one ([Bhagat2024Fat] §3.2–3.3, Lemma 3.8).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.8 (case S1, leaders) | `look_lead_s1` | PROVED |
| Lemma 3.8, S1, `vertical move` / `horizontal move` end before the first ready time | `lead_sep` | PROVED |
| Lemma 3.8, S1, `cand` end before the first ready time | `look_cand_s1_pre`, `cand_sep` | PROVED |
| helper: two robots less than `2 √3` apart see each other | `ld_near_sees` | PROVED |
| helper: the inclined `vDest` is not ahead of a seen robot on its away side (angle `θ/4 ≤ θ`) | `ld_incl_le` | PROVED |
| helper: start gap `2`, the other end is at its start or strictly outward (history) | `ld_o_hist`, `ld_o_res` | PROVED |
| helper: a `cand` end never left its start | `ld_c_start` | PROVED |
| helper: the other end's reservation lies on its outward side | `ld_other_out` | PROVED |
| helper: a non-end's target is its position before the first ready time (shared: `Shared.ld_ne_tgt`) | `ld_ne_tgt` | PROVED |

Proof.  After the first ready time (`PostQ`) the pivots show `pivFam` and every other robot
`restFam` (`PivPart`, `RestPart`), so no robot shows one of the three colours.  Before it the S1
clause `G` holds on the prefix, the robot is an end `c` (side `e`, other end `o`), more than `8`
above `Y`; robots other than the ends sit at their starts with their targets there (`ld_ne_tgt`).
* `vertical move`: the new reservation is the horizontal segment to `hDest`, outward
  (`look_facts`, `g_end_dir`), strictly outward off its position; the other end's reservation is on
  its own outward side (`ld_other_out`: `XA` when moving, `g_end_dir` at the stale *Look* when
  holding a snapshot), and the start gap of the ends is at least `2`, so the gap is more than `2`.
* `horizontal move`: the robot moves only up to a higher seen `pivot` (`ld_hm_glob`), which is the
  other end, still (`pivot_target`), at least `14` aside (`XB` of `xi_all`).
* `cand` (`cand_sep`): the end has never left its start (`ld_c_start`: `vertical move` and `qFam`
  are closed under the rule).  It stays, or moves by `vDest` (`ld_geom`: a point of the move other
  than its start is more than `2` from a point not ahead, or more than `2` from the line of the move,
  or more than `2` aside on the side the move leaves).  Vertical `vDest`: the robots other than the
  ends are not above its line; the other end is at its start or more than `2` aside.  Inclined
  `vDest` (angle `α = θ/4 ≤ π/8` outward): robots behind it are clear; a robot on the outward side
  less than `2 √3` away is seen (`ld_near_sees`) and has depression at least `θ ≥ α`
  (`ld_incl_le`), so it is not ahead; a farther one is more than `2` from the line of the move
  (`cos² α ≥ 1/2`).  The other end: when the start gap is exactly `2` it is at its start or strictly
  outward (`ld_o_hist`: at its *Look* at its start it sees the touching `c`, so a `cand` moves
  strictly outward along the inclined direction and an `off` robot stays).

Imports: `PhaseCertificateCore`, `PhaseCertNoEntryPreB4`, `Shared.DupLdSeg`.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1Lead

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- The rule of an `off` robot without two seen pivots: it stays, or it moves by `vDest` (empty
view above and on its line), or the fourth branch holds. -/
theorem ld_off_cases (p : P) (O : Finset (P × Col)) (h2 : ¬ (TwoPiv O ∧ p 1 < pY O)) :
    (bRule p cOff O).2 = p ∨ (aboveS p O = ∅ ∧ lineS p O = ∅) ∨
    ((aboveS p O).card = 1 ∧ (∀ x ∈ aboveS p O, x.2 = cPivot) ∧ (pivs O).card = 1 ∧
      (∀ x ∈ O, x.2 ∉ candFam) ∧
      (∀ x ∈ lineS p O, |x.1 0 - aboveX p O| ≤ |p 0 - aboveX p O|)) :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_off_cases p O h2

/-- What the S1 clause says about an end `e`: not below `Y`, and at its start when not above. -/
theorem ld_end {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {s : ℕ} {e : Fin k} (h : EN inst r Y s e) (hY : inst.start e 1 = Y) :
    Y ≤ r.posAt s e 1 ∧ (r.posAt s e 1 ≤ Y → r.posAt s e = inst.start e) :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_end h hY

/-- The left end of the topmost start line (as in `PhaseCertNoEntryPreB4.pre_b4`). -/
theorem ld_exta {k : ℕ} {inst : PlaneInstance k} (hinj : Function.Injective inst.start)
    {Y : ℝ} {a b : Fin k} (hS : S1Config inst Y a b) : Ext inst Y (-1) a :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_exta hinj hS

/-- The right end of the topmost start line (as in `PhaseCertNoEntryPreB4.pre_b4`). -/
theorem ld_extb {k : ℕ} {inst : PlaneInstance k} (hinj : Function.Injective inst.start)
    {Y : ℝ} {a b : Fin k} (hS : S1Config inst Y a b) : Ext inst Y 1 b :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_extb hinj hS

/-- The nearest start line-mate on a side is seen (shared: `Shared.ld_tb1_side`). -/
theorem ld_tb1_side {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (m : ℕ)
    (l : Fin k) (Y : ℝ) (hc : ∀ j, r.posAt m j = inst.start j)
    (hlow : ∀ j, inst.start j 1 ≤ Y)
    (hsep : ∀ x y, x ≠ y → 2 ≤ dist (r.posAt m x) (r.posAt m y))
    (hlY : inst.start l 1 = Y) (e : ℝ) (he : e = 1 ∨ e = -1) (w : Fin k)
    (hwY : inst.start w 1 = Y) (hw : 0 < e * (inst.start w 0 - inst.start l 0)) :
    ∃ x ∈ lineS (r.posAt m l) (viewAt r m l), 0 < e * (x.1 0 - r.posAt m l 0) :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_tb1_side inst r m l Y hc hlow hsep hlY e he w hwY hw


/-- **A robot other than the ends keeps its target at its position** before the first ready time:
idle or moving to its start by `G`; holding a snapshot, its pending *Compute* stays (no two pivots
by `g_no_two`, no entering branch: `vDest` needs an empty view above and on its line, branch 4 is
refuted by `PhaseCertNoEntryPreB4.pre_b4`). -/
theorem ld_ne_tgt (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (Y : ℝ) (a b : Fin k) (hS : S1Config inst Y a b) (t : ℕ)
    (hcert : ∀ s ≤ t, Inv r s ∧ PhaseQ (G inst r Y a b) r a b s)
    (hG : ∀ s ≤ t, G inst r Y a b s) (hn : ∀ s ≤ t, ¬ ReadyS1 r s)
    (j : Fin k) (hja : j ≠ a) (hjb : j ≠ b) :
    tgt r t j = r.posAt t j :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_ne_tgt k inst hk hinj hfat r d hadm Y a b hS t hcert hG hn j hja hjb


/-! ## Helpers of this file -/

theorem ld_seg {p T z : P} (hz : z ∈ segment ℝ p T) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ z 0 = p 0 + θ * (T 0 - p 0) ∧ z 1 = p 1 + θ * (T 1 - p 1) ∧
      (z ≠ p → 0 < θ) :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_seg hz

theorem ld_far0 {z q : P} (h : 2 < |z 0 - q 0|) : 2 < dist z q :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_far0 h

theorem ld_far1 {z q : P} (h : 2 < |z 1 - q 1|) : 2 < dist z q :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_far1 h

/-- A *Look* of an idle robot `i` keeps `i` and `j` separated once every point of the new
reservation of `i` other than its position is more than `2` from the old reservation of `j`. -/
theorem ld_sep_of_clear {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (t : ℕ) (i j : Fin k) (hji : j ≠ i) (hev : r.ev t = .look i)
    (hidle : (r.state t).phase i = .idle) (hinv : Inv r t)
    (hcl : ∀ z ∈ res r (t + 1) i, z ≠ r.posAt t i → ∀ q ∈ res r t j, 2 < dist z q) :
    SepAt r (t + 1) i j :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_sep_of_clear r t i j hji hev hidle hinv hcl

/-- The new position and target of a robot after its idle *Look*. -/
theorem ld_new {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (i : Fin k)
    (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle) :
    r.posAt (t + 1) i = r.posAt t i ∧ (tgt r (t + 1) i = r.posAt t i ∨
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        tgt r (t + 1) i = (gRule σ (r.posAt t i) (colAt r t i) (viewAt r t i)).2) :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_new inst r d hadm t i hev hidle

theorem ld_b_hmove (p : P) (O : Finset (P × Col)) : bRule p cHmove O = hmoveRule p O := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.b_hmove p O

/-- `horizontal move` moves only towards a higher seen `pivot`. -/
theorem ld_hm_move (p : P) (O : Finset (P × Col)) (h : (hmoveRule p O).2 ≠ p) :
    ∃ x ∈ oth p O, x.2 = cPivot ∧ p 1 < x.1 1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_hm_move p O h

/-- The same in global coordinates. -/
theorem ld_hm_glob {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (V : Finset (P × Col))
    (h : (gRule σ p cHmove V).2 ≠ p) : ∃ x ∈ oth p V, x.2 = cPivot ∧ p 1 < x.1 1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.hm_glob hσ p V h

/-- `vertical move` keeps the height. -/
theorem ld_vm_y (σ : ℝ) (p : P) (V : Finset (P × Col)) : (gRule σ p cVmove V).2 1 = p 1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_vm_y σ p V

/-- **The other end moves away**: every point of the reservation of the other end `o` is not
on the side `e` of its position. -/
theorem ld_other_out {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (Y : ℝ)
    (htop : ∀ l, inst.start l 1 ≤ Y) (e : ℝ) (he : e = 1 ∨ e = -1) (c o : Fin k) (hco : c ≠ o)
    (hExc : Ext inst Y e c) (hExo : Ext inst Y (-e) o) (t : ℕ)
    (hinv : ∀ s ≤ t, Inv r s) (hG : ∀ s ≤ t, G inst r Y c o s) (hn : ∀ s ≤ t, ¬ ReadyS1 r s)
    (hX : ∀ s ≤ t, XA r e c s ∧ XB r e c o s ∧ XA r (-e) o s) :
    ∀ q ∈ res r t o, e * (q 0 - r.posAt t o 0) ≤ 0 := by
  have htgt : e * (tgt r t o 0 - r.posAt t o 0) ≤ 0 := by
    rcases hph : (r.state t).phase o with _ | ⟨a', cf'⟩ | y
    · unfold tgt; rw [hph]; simp
    · obtain ⟨m, hmt, hevm, hidm, -, hcfm, -, -⟩ :=
        snap_prefix r (fun _ => True) t o a' cf' (fun _ _ => trivial) hph
      obtain ⟨hp1, -, σ', hσ', htg⟩ := tgt_looked inst r d hadm t o a' cf' hph
      subst hcfm
      have hpm : r.posAt m o = r.posAt t o := hp1
      have htg' : tgt r t o = (gRule σ' (r.posAt m o) (colAt r m o) (viewAt r m o)).2 := htg
      obtain ⟨hXcm, -, hXom⟩ := hX m hmt.le
      have hExc' : Ext inst Y (-(-e)) c := by rw [neg_neg]; exact hExc
      have hXcm' : XA r (-(-e)) c m := by rw [neg_neg]; exact hXcm
      have he' : -e = 1 ∨ -e = -1 := by rcases he with rfl | rfl <;> norm_num
      obtain ⟨hin, hpY, hEC, hno, -, hw⟩ := look_facts inst r Y (-e) o c (Ne.symm hco) hExo hExc'
        htop m (g_swap (hG m hmt.le)) (hinv m hmt.le) (hn m hmt.le) hXom hXcm'
      have h := g_end_dir hσ' he' hEC hpY hin (hno σ') (hw hidm)
      rw [htg', ← hpm]
      rcases he with rfl | rfl <;> linarith
    · unfold tgt
      rw [hph]
      have h := (hX t le_rfl).2.2.2 y hph
      rcases he with rfl | rfl <;> linarith
  intro q hq
  obtain ⟨θ, hθ0, -, hq0, -, -⟩ := ld_seg hq
  have : e * (q 0 - r.posAt t o 0) = θ * (e * (tgt r t o 0 - r.posAt t o 0)) := by
    rw [hq0]; ring
  rw [this]
  exact mul_nonpos_of_nonneg_of_nonpos hθ0 htgt

/-- **Case S1, an end showing `vertical move` or `horizontal move`** at an idle *Look* before the
first ready time: its new reservation is separated from every other one. -/
theorem lead_sep {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (hfat : FatConfig inst.start) (Y : ℝ)
    (htop : ∀ l, inst.start l 1 ≤ Y) (e : ℝ) (he : e = 1 ∨ e = -1) (c o : Fin k) (hco : c ≠ o)
    (hExc : Ext inst Y e c) (hExo : Ext inst Y (-e) o) (t : ℕ)
    (hinv : ∀ s ≤ t, Inv r s) (hG : ∀ s ≤ t, G inst r Y c o s) (hn : ∀ s ≤ t, ¬ ReadyS1 r s)
    (hX : ∀ s ≤ t, XA r e c s ∧ XB r e c o s ∧ XA r (-e) o s)
    (hne : ∀ j, j ≠ c → j ≠ o → tgt r t j = r.posAt t j)
    (hev : r.ev t = .look c) (hidle : (r.state t).phase c = .idle)
    (hcol : colAt r t c = cVmove ∨ colAt r t c = cHmove) :
    ∀ j, j ≠ c → SepAt r (t + 1) c j := by
  classical
  have hGt := hG t le_rfl
  have hEN : EN inst r Y t c := (hGt c).2 (Or.inl rfl)
  have hhigh : Y + 8 < r.posAt t c 1 := by
    rcases hEN with ⟨hc', -⟩ | ⟨-, -, -, hm⟩ | ⟨-, h1, -⟩
    · rcases hcol with h | h <;> rw [h] at hc' <;> rcases hc' with h' | h' <;>
        exact absurd h' (by decide)
    · rcases hm with ⟨y, hy, -⟩ | ⟨-, h1⟩
      · rw [hidle] at hy; cases hy
      · exact h1
    · exact h1
  have hYc : inst.start c 1 = Y := hExc.1
  have hYo : inst.start o 1 = Y := hExo.1
  have hgap0 : 2 ≤ e * (inst.start c 0 - inst.start o 0) := by
    have h1 := hExc.2 o hYo (Ne.symm hco)
    have h2 := hfat c o hco
    have hd := pc_dist_sq (inst.start c) (inst.start o)
    rw [hYc, hYo, sub_self] at hd
    have h4 : 4 ≤ (inst.start c 0 - inst.start o 0) ^ 2 := by
      nlinarith [dist_nonneg (x := inst.start c) (y := inst.start o)]
    rcases he with rfl | rfl
    · nlinarith
    · nlinarith
  intro j hjc
  apply ld_sep_of_clear r t c j hjc hev hidle (hinv t le_rfl)
  intro z hz hzp q hq
  obtain ⟨hpos, htg⟩ := ld_new inst r d hadm t c hev hidle
  unfold res at hz
  rw [hpos] at hz
  rcases htg with htg | ⟨σ, hσ, htg⟩
  · rw [htg, segment_same] at hz
    exact absurd hz hzp
  rw [htg] at hz
  generalize hTdef : (gRule σ (r.posAt t c) (colAt r t c) (viewAt r t c)).2 = T at hz
  obtain ⟨θ, hθ0, -, hz0, hz1, hθ⟩ := ld_seg hz
  have hθp := hθ hzp
  have hTne : T ≠ r.posAt t c := by
    intro hTe
    apply hzp
    apply point_ext
    · rw [hz0, hTe]; ring
    · rw [hz1, hTe]; ring
  have hT1 : r.posAt t c 1 ≤ T 1 := by
    rcases hcol with h | h
    · rw [← hTdef, h, ld_vm_y]
    · rw [← hTdef, h]
      exact q_height σ _ _ _ (by decide)
  have hzy : r.posAt t c 1 ≤ z 1 := by
    rw [hz1]; nlinarith [mul_nonneg hθ0 (sub_nonneg.2 hT1)]
  by_cases hjo : j = o
  · rw [hjo] at hq
    rcases hcol with hv | hh
    · -- `vertical move`: outward horizontal move, the other end moves away
      obtain ⟨hXc, -, hXo⟩ := hX t le_rfl
      obtain ⟨hin, hpY, hEC, hno, -, hw⟩ := look_facts inst r Y e c o hco hExc hExo htop t hGt
        (hinv t le_rfl) (hn t le_rfl) hXc hXo
      have hdir : 0 ≤ e * (T 0 - r.posAt t c 0) := by
        rw [← hTdef]
        exact g_end_dir hσ he hEC hpY hin (hno σ) (hw hidle)
      have hTy : T 1 = r.posAt t c 1 := by rw [← hTdef, hv, ld_vm_y]
      have hT0 : 0 < e * (T 0 - r.posAt t c 0) := by
        rcases lt_or_eq_of_le hdir with h | h
        · exact h
        · exfalso
          apply hTne
          apply point_ext _ hTy
          rcases he with rfl | rfl <;> linarith
      have hzx : 0 < e * (z 0 - r.posAt t c 0) := by
        have : e * (z 0 - r.posAt t c 0) = θ * (e * (T 0 - r.posAt t c 0)) := by
          rw [hz0]; ring
        rw [this]
        exact mul_pos hθp hT0
      have hq0 := ld_other_out inst r d hadm Y htop e he c o hco hExc hExo t hinv hG hn hX q hq
      have hXc0 := hXc.1
      have hXo0 := hXo.1
      apply ld_far0
      have h1 := le_abs_self (z 0 - q 0)
      have h2 := neg_abs_le (z 0 - q 0)
      rcases he with rfl | rfl <;> linarith
    · -- `horizontal move`: vertical move under the other end, a `pivot` at least `14` aside
      have hmv : (gRule σ (r.posAt t c) cHmove (viewAt r t c)).2 ≠ r.posAt t c := by
        rw [← hh, hTdef]; exact hTne
      obtain ⟨x, hx, hxc, hxy⟩ := ld_hm_glob hσ _ _ hmv
      obtain ⟨w, hwc, rfl⟩ := oth_view hx
      change colAt r t w = cPivot at hxc
      change r.posAt t c 1 < r.posAt t w 1 at hxy
      have hwo : w = o := by
        by_contra hwo
        have h1 := g_unmoved hGt w hwc hwo
        have h2 := htop w
        rw [h1] at hxy
        linarith
      rw [hwo] at hxc
      unfold res at hq
      rw [pivot_target inst r d hadm t o hxc, segment_same, Set.mem_singleton_iff] at hq
      obtain ⟨-, hXB, -⟩ := hX t le_rfl
      obtain ⟨X, hX14, -, hst⟩ := hXB (Or.inl hh)
      have hcX : r.posAt t c 0 = X := hst (fun y hy => by rw [hidle] at hy; cases hy)
      have hT0 : T 0 = r.posAt t c 0 := by
        rw [← hTdef, hh]
        exact g_x_fixed hσ _ _ _ (Or.inl rfl)
      have hz0' : z 0 = r.posAt t c 0 := by rw [hz0, hT0]; ring
      apply ld_far0
      rw [hq, hz0', hcX]
      have h1 := le_abs_self (X - r.posAt t o 0)
      have h2 := neg_abs_le (X - r.posAt t o 0)
      rcases he with rfl | rfl <;> linarith
  · -- a robot other than the ends: at its start, not above `Y`
    have hNE := (hGt j).1 hjc hjo
    unfold res at hq
    rw [hne j hjc hjo, segment_same, Set.mem_singleton_iff] at hq
    apply ld_far1
    rw [hq, hNE.2.1]
    have := htop j
    rw [abs_of_pos (by linarith)]
    linarith

/-! ## The `cand` end -/

theorem ld_b_cand (p : P) (O : Finset (P × Col)) : bRule p cCand O = candRule p O := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.b_cand p O

theorem ld_cand_tgt (p : P) (O : Finset (P × Col)) :
    (candRule p O).2 = p ∨ (candRule p O).2 = vDest p O := by
  unfold candRule
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

open Classical in
theorem ld_vdest (p : P) (O : Finset (P × Col)) :
    ((¬ ∃ x ∈ lineS p O, dist x.1 p = 2) ∧
      vDest p O = !₂[p 0, p 1 + 8 * (⌈nearD p O⌉₊ : ℝ)]) ∨
    ((∃ x ∈ lineS p O, dist x.1 p = 2) ∧ vDest p O = inclPt p O
      (if ∃ x ∈ lineS p O, dist x.1 p = 2 ∧ p 0 < x.1 0 then 1 else -1)
      (8 * (⌈nearD p O⌉₊ : ℝ))) := by
  by_cases h : ∃ x ∈ lineS p O, dist x.1 p = 2
  · exact Or.inr ⟨h, by unfold vDest; rw [ite_eq_left h]⟩
  · exact Or.inl ⟨h, by unfold vDest; rw [ite_eq_right h]⟩

open Classical in
theorem ld_kappa {g : ℝ} (hg : g = 1 ∨ g = -1) {p : P} {O : Finset (P × Col)}
    (hside : ∀ x ∈ lineS p O, 0 < g * (x.1 0 - p 0)) (ht : ∃ x ∈ lineS p O, dist x.1 p = 2) :
    (if ∃ x ∈ lineS p O, dist x.1 p = 2 ∧ p 0 < x.1 0 then (1 : ℝ) else -1) = g := by
  rcases hg with rfl | rfl
  · obtain ⟨x, hx, hd⟩ := ht
    rw [ite_eq_left ⟨x, hx, hd, by have := hside x hx; linarith⟩]
  · rw [ite_eq_right]
    rintro ⟨x, hx, -, hlt⟩
    have := hside x hx
    linarith

theorem ld_v2 (a b : ℝ) : (!₂[a, b] : P) 0 = a ∧ (!₂[a, b] : P) 1 = b := by
  constructor <;> simp

theorem ld_inclPt (p : P) (O : Finset (P × Col)) (κ len : ℝ) :
    inclPt p O κ len 0 = p 0 - κ * len * Real.sin (inclAngle p O κ) ∧
    inclPt p O κ len 1 = p 1 + len * Real.cos (inclAngle p O κ) := by
  constructor <;> simp [inclPt]

theorem ld_nearD_pos (p : P) (O : Finset (P × Col)) : 0 < nearD p O := by
  unfold nearD
  split_ifs with h
  · obtain ⟨x, hx, hxe⟩ := Finset.exists_mem_eq_inf' h (fun x => dist x.1 p)
    rw [hxe]
    exact dist_pos.2 (Finset.mem_filter.1 hx).2
  · exact one_pos

theorem ld_incl_range (p : P) (O : Finset (P × Col)) (κ : ℝ) :
    0 ≤ inclAngle p O κ ∧ inclAngle p O κ ≤ Real.pi / 8 := by
  have key : ∀ x : ℝ, 0 ≤ Real.arccos (Real.sqrt x) / 4 ∧
      Real.arccos (Real.sqrt x) / 4 ≤ Real.pi / 8 := by
    intro x
    have h1 := Real.arccos_nonneg (Real.sqrt x)
    have h2 : Real.arccos (Real.sqrt x) ≤ Real.pi / 2 :=
      Real.arccos_le_pi_div_two.2 (Real.sqrt_nonneg _)
    constructor <;> linarith
  unfold inclAngle
  split_ifs with h
  · exact key _
  · constructor <;> linarith [Real.pi_pos]

/-- The angle lies in `[0, π/8]`: its sine is non-negative and its squared cosine at least `1/2`. -/
theorem ld_trig {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ Real.pi / 8) :
    0 ≤ Real.sin α ∧ 0 ≤ Real.cos α ∧ 1 / 2 ≤ Real.cos α ^ 2 ∧
      Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := by
  have hpi := Real.pi_pos
  have hc : Real.cos (Real.pi / 4) ≤ Real.cos α :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith)
  rw [Real.cos_pi_div_four] at hc
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith), by nlinarith, ?_,
    Real.sin_sq_add_cos_sq α⟩
  have h3 : 0 ≤ Real.sqrt 2 / 2 := by positivity
  nlinarith [mul_le_mul hc hc h3 (by linarith)]

theorem ld_incl_pos (p : P) (O : Finset (P × Col)) (κ : ℝ)
    (h : ∀ x ∈ awayS p O κ, x.1 1 < p 1) : 0 < inclAngle p O κ := by
  unfold inclAngle
  split_ifs with hne
  · have hs : (awayS p O κ).sup' hne (fun x => (x.1 1 - p 1) / dist x.1 p) < 0 := by
      rw [Finset.sup'_lt_iff]
      intro x hx
      have h1 := h x hx
      have hd : 0 < dist x.1 p := dist_pos.2 (fun he => by rw [he] at h1; exact lt_irrefl _ h1)
      exact div_neg_of_neg_of_pos (by linarith) hd
    have key : ∀ S : ℝ, S < 0 → 0 < Real.arccos (Real.sqrt (1 - S ^ 2)) / 4 := by
      intro S hS
      have h2 : Real.sqrt (1 - S ^ 2) < 1 := (Real.sqrt_lt' one_pos).2 (by nlinarith)
      have := Real.arccos_pos.2 h2
      linarith
    exact key _ hs
  · linarith [Real.pi_pos]

/-- **A seen robot on the side away from the touching line-mate is not ahead of the inclined
move**: the move makes the angle `θ / 4 ≤ θ` with North, `θ` the least depression. -/
theorem ld_incl_le (p : P) (O : Finset (P × Col)) (κ : ℝ) (x : P × Col)
    (hx : x ∈ awayS p O κ) (hall : ∀ y ∈ awayS p O κ, y.1 1 ≤ p 1) :
    Real.sin (inclAngle p O κ) * |x.1 0 - p 0| ≤ Real.cos (inclAngle p O κ) * (p 1 - x.1 1) := by
  have hne : (awayS p O κ).Nonempty := ⟨x, hx⟩
  have hxo : x.1 ≠ p := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).2
  have hd : 0 < dist x.1 p := dist_pos.2 hxo
  have hdd : dist x.1 p ^ 2 = (x.1 0 - p 0) ^ 2 + (x.1 1 - p 1) ^ 2 := pc_dist_sq x.1 p
  have hw1 : x.1 1 - p 1 ≤ 0 := by have := hall x hx; linarith
  have hvS : (x.1 1 - p 1) / dist x.1 p ≤
      (awayS p O κ).sup' hne (fun x => (x.1 1 - p 1) / dist x.1 p) :=
    Finset.le_sup' (fun x => (x.1 1 - p 1) / dist x.1 p) hx
  have hS0 : (awayS p O κ).sup' hne (fun x => (x.1 1 - p 1) / dist x.1 p) ≤ 0 := by
    apply Finset.sup'_le
    intro y hy
    exact div_nonpos_of_nonpos_of_nonneg (by have := hall y hy; linarith) dist_nonneg
  unfold inclAngle
  rw [dite_eq_left hne]
  generalize (awayS p O κ).sup' hne (fun x => (x.1 1 - p 1) / dist x.1 p) = S at hvS hS0
  set d := dist x.1 p with hdef
  set w0 := x.1 0 - p 0 with hw0
  set w1 := x.1 1 - p 1 with hw1d
  set v := w1 / d with hv
  set ρ := |w0| / d with hρ
  have hvd : v * d = w1 := by rw [hv]; field_simp
  have hρd : ρ * d = |w0| := by rw [hρ]; field_simp
  have hρ0 : 0 ≤ ρ := div_nonneg (abs_nonneg _) hd.le
  have hρv : ρ ^ 2 + v ^ 2 = 1 := by
    have h1 : (ρ ^ 2 + v ^ 2) * d ^ 2 = 1 * d ^ 2 := by
      have : (ρ ^ 2 + v ^ 2) * d ^ 2 = (ρ * d) ^ 2 + (v * d) ^ 2 := by ring
      rw [this, hρd, hvd, sq_abs, one_mul, hdd]
    exact mul_right_cancel₀ (by positivity) h1
  have hv0 : v ≤ 0 := div_nonpos_of_nonpos_of_nonneg hw1 hd.le
  have hρ1 : ρ ≤ 1 := by nlinarith
  have hsq : ρ ≤ Real.sqrt (1 - S ^ 2) := by
    have h1 : ρ ^ 2 ≤ 1 - S ^ 2 := by nlinarith
    calc ρ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq hρ0).symm
      _ ≤ Real.sqrt (1 - S ^ 2) := Real.sqrt_le_sqrt h1
  have hθ : Real.arccos (Real.sqrt (1 - S ^ 2)) ≤ Real.arccos ρ := Real.arccos_le_arccos hsq
  have hθ0 := Real.arccos_nonneg (Real.sqrt (1 - S ^ 2))
  generalize hδ : Real.arccos ρ = δ at hθ
  have hcosδ : Real.cos δ = ρ := by rw [← hδ]; exact Real.cos_arccos (by linarith) hρ1
  have hsinδ : Real.sin δ = -v := by
    rw [← hδ, Real.sin_arccos]
    have : 1 - ρ ^ 2 = (-v) ^ 2 := by nlinarith
    rw [this, Real.sqrt_sq (by linarith)]
  have hδ2 : δ ≤ Real.pi / 2 := by rw [← hδ]; exact Real.arccos_le_pi_div_two.2 hρ0
  generalize Real.arccos (Real.sqrt (1 - S ^ 2)) = θ at hθ hθ0
  have hs : 0 ≤ Real.sin (δ - θ / 4) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  rw [Real.sin_sub, hcosδ, hsinδ] at hs
  have h2 := mul_nonneg hs hd.le
  have e1 : (-v * Real.cos (θ / 4) - ρ * Real.sin (θ / 4)) * d =
      Real.cos (θ / 4) * (-(v * d)) - Real.sin (θ / 4) * (ρ * d) := by ring
  rw [e1, hvd, hρd] at h2
  linarith

/-- **Two robots less than `2 √3` apart see each other**: a third unit disc at distance at least
`2` from both cannot meet the open segment between their centres. -/
theorem ld_near_sees {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (i j : Fin k) (hij : i ≠ j) (hd : dist (c i) (c j) ^ 2 < 12) : SeesFatBoundary c i j :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_near_sees c hsep i j hij hd

theorem ld_sq_of_abs {x : ℝ} (h : 2 < |x|) : 4 < x ^ 2 := by
  have h1 := mul_lt_mul'' h h (by norm_num) (by norm_num)
  have h2 : |x| * |x| = x ^ 2 := by rw [abs_mul_abs_self, sq]
  linarith

theorem ld_abs_of_sq {x : ℝ} (h : 4 < x ^ 2) : 2 < |x| := by
  by_contra hc
  push Not at hc
  have h1 := mul_le_mul hc hc (abs_nonneg _) (by norm_num)
  have h2 : |x| * |x| = x ^ 2 := by rw [abs_mul_abs_self, sq]
  linarith

/-- **A move along a segment, geometry**: a point `z ≠ p` of the segment from `p` to
`T = p + L u` (`u` a unit vector, `L ≥ 0`) is more than `2` from a point `q` at distance at least
`2` from `p` that is not ahead of `p` along `u`, or more than `2` from the line of the move, or
more than `2` away horizontally on the side the move leaves. -/
theorem ld_geom {p T z q : P} {u0 u1 L : ℝ} (hu : u0 ^ 2 + u1 ^ 2 = 1) (hL : 0 ≤ L)
    (hT0 : T 0 = p 0 + L * u0) (hT1 : T 1 = p 1 + L * u1) (hz : z ∈ segment ℝ p T)
    (hzp : z ≠ p) (hpq : 2 ≤ dist p q)
    (hc : (q 0 - p 0) * u0 + (q 1 - p 1) * u1 ≤ 0 ∨
      2 < |(q 0 - p 0) * u1 - (q 1 - p 1) * u0| ∨ (u0 * (q 0 - p 0) ≤ 0 ∧ 2 < |q 0 - p 0|)) :
    2 < dist z q := by
  obtain ⟨θ, hθ0, -, hz0, hz1, hθ⟩ := ld_seg hz
  have hs0 : 0 ≤ θ * L := mul_nonneg hθ0 hL
  have hsne : θ * L ≠ 0 := by
    intro h0
    apply hzp
    apply point_ext
    · rw [hz0, hT0]; linear_combination u0 * h0
    · rw [hz1, hT1]; linear_combination u1 * h0
  have e0 : z 0 - q 0 = θ * L * u0 - (q 0 - p 0) := by rw [hz0, hT0]; ring
  have e1 : z 1 - q 1 = θ * L * u1 - (q 1 - p 1) := by rw [hz1, hT1]; ring
  have hpq4 := pc_sep_sq hpq
  have hD := pc_dist_sq z q
  have hs2 : 0 < (θ * L) ^ 2 := by positivity
  have hpq4' : 4 ≤ (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
    have e2 : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by ring
    linarith
  have h4 : 4 < (z 0 - q 0) ^ 2 + (z 1 - q 1) ^ 2 := by
    rw [e0, e1]
    rcases hc with hc | hc | ⟨hc1, hc2⟩
    · have hid : (θ * L * u0 - (q 0 - p 0)) ^ 2 + (θ * L * u1 - (q 1 - p 1)) ^ 2 =
          (θ * L) ^ 2 * (u0 ^ 2 + u1 ^ 2) +
            2 * (θ * L * (-((q 0 - p 0) * u0 + (q 1 - p 1) * u1))) +
            ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) := by ring
      rw [hid, hu, mul_one]
      have := mul_nonneg hs0 (neg_nonneg.2 hc)
      linarith
    · have hc4 := ld_sq_of_abs hc
      have hlag : ((θ * L * u0 - (q 0 - p 0)) ^ 2 + (θ * L * u1 - (q 1 - p 1)) ^ 2) *
          (u0 ^ 2 + u1 ^ 2) = ((q 0 - p 0) * u1 - (q 1 - p 1) * u0) ^ 2 +
            ((θ * L * u0 - (q 0 - p 0)) * u0 + (θ * L * u1 - (q 1 - p 1)) * u1) ^ 2 := by ring
      rw [hu, mul_one] at hlag
      have := sq_nonneg ((θ * L * u0 - (q 0 - p 0)) * u0 + (θ * L * u1 - (q 1 - p 1)) * u1)
      linarith
    · have hc4 := ld_sq_of_abs hc2
      have h5 : 0 ≤ θ * L * (-(u0 * (q 0 - p 0))) := mul_nonneg hs0 (by linarith)
      have hid : (θ * L * u0 - (q 0 - p 0)) ^ 2 =
          (θ * L * u0) ^ 2 + 2 * (θ * L * (-(u0 * (q 0 - p 0)))) + (q 0 - p 0) ^ 2 := by ring
      have := sq_nonneg (θ * L * u1 - (q 1 - p 1))
      have := sq_nonneg (θ * L * u0)
      linarith
  rw [← hD] at h4
  by_contra hle
  push Not at hle
  have := mul_le_mul hle hle dist_nonneg (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith

/-- The colours `vertical move` and `qFam`: closed under the rule. -/
def vFam : Finset Col := insert cVmove qFam

theorem ld_v_rule (p : P) (col : Col) (O : Finset (P × Col)) (h : col ∈ vFam) :
    (bRule p col O).1 ∈ vFam := by
  rcases Finset.mem_insert.1 h with h | h
  · subst h
    rw [vmove_out]
    show cHmove ∈ vFam
    unfold vFam qFam
    decide
  · exact Finset.mem_insert_of_mem (q_rule p col O h)

theorem ld_v_stay {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (s : ℕ) (i : Fin k)
    (h : colAt r s i ∈ vFam) : ∀ u, s ≤ u → colAt r u i ∈ vFam := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => exact h
  | succ u _ ih =>
    by_cases hne : colAt r (u + 1) i = colAt r u i
    · rw [hne]; exact ih
    · obtain ⟨m, -, -, -, hcm, σ, -, hc⟩ := EntryLook.entry_look inst r d hadm u i hne
      rw [hc]
      exact ld_v_rule _ _ _ (by rw [hcm]; exact ih)

/-- **A `cand` end has never left its start.** -/
theorem ld_c_start {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (Y : ℝ) (c o : Fin k)
    (t : ℕ) (hG : ∀ s ≤ t, G inst r Y c o s) (hcol : colAt r t c = cCand) :
    ∀ s ≤ t, r.posAt s c = inst.start c := by
  intro s hs
  have hnv : colAt r s c ∉ vFam := by
    intro hv
    have := ld_v_stay inst r d hadm s c hv t hs
    rw [hcol] at this
    revert this
    unfold vFam qFam
    decide
  rcases (hG s hs c).2 (Or.inl rfl) with ⟨-, hp, -⟩ | ⟨hv, -⟩ | ⟨hq, -⟩
  · exact hp
  · exfalso; apply hnv; rw [hv]; unfold vFam qFam; decide
  · exfalso; apply hnv
    rcases hq with h | h | h <;> rw [h] <;> unfold vFam qFam <;> decide

/-- Robots seen by an end `c'` at its start on its outward side are strictly below it. -/
theorem ld_g2 {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y e' : ℝ}
    {c' : Fin k} {m : ℕ} (hEx : Ext inst Y e' c') (htop : ∀ l, inst.start l 1 ≤ Y)
    (hpc : r.posAt m c' = inst.start c')
    (hoth : ∀ j, j ≠ c' → r.posAt m j = inst.start j ∨ e' * (r.posAt m j 0 - r.posAt m c' 0) < 0) :
    ∀ x ∈ oth (r.posAt m c') (viewAt r m c'), 0 ≤ e' * (x.1 0 - r.posAt m c' 0) →
      x.1 1 < r.posAt m c' 1 := by
  intro x hx hge
  obtain ⟨j, hjc, rfl⟩ := oth_view hx
  dsimp only at hge ⊢
  rcases hoth j hjc with hj | hj
  · rw [hj, hpc] at hge ⊢
    rw [hEx.1]
    rcases lt_or_eq_of_le (htop j) with h | h
    · exact h
    · have := hEx.2 j h hjc
      linarith
  · linarith

/-- The same in the robot's frame `σ`: line-mates on the side `-σ e'`, robots on the other side
(or on its vertical) strictly below. -/
theorem ld_flip_side {σ e' : ℝ} (hσ : σ = 1 ∨ σ = -1) {p : P} {V : Finset (P × Col)}
    (h2 : ∀ x ∈ oth p V, 0 ≤ e' * (x.1 0 - p 0) → x.1 1 < p 1) :
    (∀ x ∈ oth (flipX σ p) (flipO σ V), (-σ * e') * (x.1 0 - (flipX σ p) 0) ≤ 0 →
      x.1 1 < (flipX σ p) 1) ∧
    (∀ x ∈ lineS (flipX σ p) (flipO σ V), 0 < (-σ * e') * (x.1 0 - (flipX σ p) 0)) := by
  have hb : ∀ x ∈ oth (flipX σ p) (flipO σ V), (-σ * e') * (x.1 0 - (flipX σ p) 0) ≤ 0 →
      x.1 1 < (flipX σ p) 1 := by
    intro x hx hle
    obtain ⟨y, hy, rfl⟩ := oth_flip hσ hx
    dsimp only at hle ⊢
    rw [flip_apply0, flip_apply0] at hle
    rw [flip_apply1, flip_apply1]
    apply h2 y hy
    rcases hσ with rfl | rfl <;> linarith
  refine ⟨hb, fun x hx => ?_⟩
  obtain ⟨hxo, hxe⟩ := Finset.mem_filter.1 hx
  by_contra hc
  have := hb x hxo (not_lt.1 hc)
  rw [hxe] at this
  exact lt_irrefl _ this

/-- **Rule level**: a `cand` robot whose line-mates are all on the side `g`, one touching, and
whose robots on the other side are strictly below, stays or moves strictly to the side `-g`. -/
theorem ld_cand_away {g : ℝ} (hg : g = 1 ∨ g = -1) (p : P) (O : Finset (P × Col))
    (hside : ∀ x ∈ lineS p O, 0 < g * (x.1 0 - p 0)) (ht : ∃ x ∈ lineS p O, dist x.1 p = 2)
    (hbelow : ∀ x ∈ oth p O, g * (x.1 0 - p 0) ≤ 0 → x.1 1 < p 1) :
    (candRule p O).2 = p ∨ 0 < -g * ((candRule p O).2 0 - p 0) := by
  rcases ld_cand_tgt p O with h | h
  · exact Or.inl h
  right
  rw [h]
  rcases ld_vdest p O with ⟨hn, -⟩ | ⟨-, hv⟩
  · exact absurd ht hn
  rw [hv, ld_kappa hg hside ht, (ld_inclPt _ _ _ _).1]
  have hα := ld_incl_pos p O g (fun x hx => hbelow x (Finset.mem_filter.1 hx).1
    (Finset.mem_filter.1 hx).2)
  have hα1 := (ld_incl_range p O g).2
  have hs : 0 < Real.sin (inclAngle p O g) :=
    Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hL : 0 < 8 * (⌈nearD p O⌉₊ : ℝ) := by
    have := Nat.ceil_pos.2 (ld_nearD_pos p O)
    positivity
  have : -g * (p 0 - g * (8 * (⌈nearD p O⌉₊ : ℝ)) * Real.sin (inclAngle p O g) - p 0) =
      (g * g) * ((8 * (⌈nearD p O⌉₊ : ℝ)) * Real.sin (inclAngle p O g)) := by ring
  rw [this]
  have hgg : g * g = 1 := by rcases hg with rfl | rfl <;> norm_num
  rw [hgg, one_mul]
  exact mul_pos hL hs

/-- **The other end's *Look* at its start, start gap `2`**: its target is its start or strictly
outward (the touching `c` is seen, so a `cand` moves inclined away; an `off` robot stays). -/
theorem ld_o_look {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (Y e : ℝ) (he : e = 1 ∨ e = -1) (c o : Fin k) (hco : c ≠ o)
    (hExo : Ext inst Y (-e) o) (htop : ∀ l, inst.start l 1 ≤ Y) (hYc : inst.start c 1 = Y)
    (hgap : e * (inst.start c 0 - inst.start o 0) = 2) (m : ℕ)
    (hGm : G inst r Y c o m) (hinvm : Inv r m) (hnm : ¬ ReadyS1 r m)
    (hcm : r.posAt m c = inst.start c) (hidle : (r.state m).phase o = .idle)
    (hpo : r.posAt m o = inst.start o) :
    ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (gRule σ (r.posAt m o) (colAt r m o) (viewAt r m o)).2 = r.posAt m o ∨
      0 < e * (inst.start o 0 - (gRule σ (r.posAt m o) (colAt r m o) (viewAt r m o)).2 0) := by
  intro σ hσ
  have hsep := sep_of_inv r m hinvm
  have hYo : inst.start o 1 = Y := hExo.1
  have hall : ∀ j, r.posAt m j = inst.start j := by
    intro j
    by_cases hjc : j = c
    · rw [hjc]; exact hcm
    by_cases hjo : j = o
    · rw [hjo]; exact hpo
    exact g_unmoved hGm j hjc hjo
  have hcol : colAt r m o = cOff ∨ colAt r m o = cCand := by
    rcases (hGm o).2 (Or.inr rfl) with ⟨h, -⟩ | ⟨-, -, -, h⟩ | ⟨-, h, -⟩
    · exact h
    · rcases h with ⟨y, hy, -⟩ | ⟨-, h1⟩
      · rw [hidle] at hy; cases hy
      · rw [hpo, hYo] at h1; linarith
    · rw [hpo, hYo] at h; linarith
  have hd4 : dist (r.posAt m o) (r.posAt m c) ^ 2 = 4 := by
    rw [pc_dist_sq, hpo, hcm, hYo, hYc]
    rcases he with rfl | rfl <;> nlinarith
  have hd2 : dist (r.posAt m o) (r.posAt m c) = 2 := by
    have h0 := dist_nonneg (x := r.posAt m o) (y := r.posAt m c)
    nlinarith
  have hsees : SeesFatBoundary (r.posAt m) o c :=
    ld_near_sees (r.posAt m) hsep o c hco.symm (by rw [hd4]; norm_num)
  have hseen := view_oth r m o c hco hsees (hsep c o hco)
  have hg2 := ld_g2 (r := r) (m := m) hExo htop hpo (fun j _ => Or.inl (hall j))
  obtain ⟨hbelow, hside⟩ := ld_flip_side (e' := -e) hσ hg2
  have hx' := oth_flip' hσ hseen
  have hline : (flipX σ (r.posAt m c), colAt r m c) ∈
      lineS (flipX σ (r.posAt m o)) (flipO σ (viewAt r m o)) := by
    refine Finset.mem_filter.2 ⟨hx', ?_⟩
    dsimp only
    rw [flip_apply1, flip_apply1, hcm, hpo, hYo, hYc]
  have htouch : dist (flipX σ (r.posAt m c)) (flipX σ (r.posAt m o)) = 2 := by
    rw [flip_dist hσ, dist_comm]; exact hd2
  rcases hcol with hoff | hcand
  · rw [hoff, gRule_eq]
    have h2 : ¬ (TwoPiv (flipO σ (viewAt r m o)) ∧
        (flipX σ (r.posAt m o)) 1 < pY (flipO σ (viewAt r m o))) :=
      fun h => g_no_two hGm htop hnm o σ h.1
    rcases ld_off_cases _ _ h2 with h | ⟨-, hl⟩ | h4
    · left; rw [h, Bridge.fb_flip_flip hσ]
    · exfalso; rw [hl] at hline; exact Finset.notMem_empty _ hline
    · exfalso
      have hab : aboveS (flipX σ (r.posAt m o)) (flipO σ (viewAt r m o)) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨hxo, hxa⟩ := Finset.mem_filter.1 hx
        obtain ⟨y, hy, rfl⟩ := oth_flip hσ hxo
        obtain ⟨j, -, rfl⟩ := oth_view hy
        dsimp only at hxa
        rw [flip_apply1, flip_apply1, hall j, hpo, hYo] at hxa
        linarith [htop j]
      rw [hab] at h4
      simp at h4
  · rw [hcand, gRule_eq, ld_b_cand]
    have hg : -σ * -e = 1 ∨ -σ * -e = -1 := by
      rcases hσ with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num
    rcases ld_cand_away hg _ _ hside ⟨_, hline, htouch⟩ hbelow with h | h
    · left; rw [h, Bridge.fb_flip_flip hσ]
    · right
      generalize (candRule (flipX σ (r.posAt m o)) (flipO σ (viewAt r m o))).2 = T' at h ⊢
      rw [flip_apply0]
      rw [flip_apply0, hpo] at h
      rcases hσ with rfl | rfl <;> rcases he with rfl | rfl <;> linarith

theorem ld_seg_mono {e : ℝ} {P0 y q : P} (hX : 0 ≤ -e * (y 0 - P0 0)) (hq : q ∈ segment ℝ P0 y)
    (S : ℝ) : e * (S - P0 0) ≤ e * (S - q 0) := by
  obtain ⟨θ, hθ0, -, hq0, -, -⟩ := ld_seg hq
  have : e * (S - q 0) = e * (S - P0 0) + θ * (-e * (y 0 - P0 0)) := by rw [hq0]; ring
  rw [this]
  nlinarith [mul_nonneg hθ0 hX]

theorem ld_seg_out {e : ℝ} {S P0 y q : P} (hA : P0 = S ∨ 0 < e * (S 0 - P0 0))
    (hB : P0 = S → y = S ∨ 0 < e * (S 0 - y 0)) (hX : 0 ≤ -e * (y 0 - P0 0))
    (hq : q ∈ segment ℝ P0 y) : q = S ∨ 0 < e * (S 0 - q 0) := by
  rcases hA with rfl | hA
  · rcases hB rfl with rfl | hy
    · left; rw [segment_same] at hq; exact hq
    · by_cases hqS : q = P0
      · exact Or.inl hqS
      right
      obtain ⟨θ, -, -, hq0, -, hθ⟩ := ld_seg hq
      have hθp := hθ hqS
      have : e * (P0 0 - q 0) = θ * (e * (P0 0 - y 0)) := by rw [hq0]; ring
      rw [this]
      exact mul_pos hθp hy
  · right
    have := ld_seg_mono hX hq (S 0)
    linarith

/-- **History of the other end, start gap `2`**: it is at its start or strictly outward of it,
and while at its start its pending target is its start or strictly outward. -/
theorem ld_o_hist {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (Y e : ℝ)
    (he : e = 1 ∨ e = -1) (c o : Fin k) (hco : c ≠ o) (hExo : Ext inst Y (-e) o)
    (htop : ∀ l, inst.start l 1 ≤ Y) (hYc : inst.start c 1 = Y)
    (hgap : e * (inst.start c 0 - inst.start o 0) = 2) (t : ℕ)
    (hinv : ∀ s ≤ t, Inv r s) (hG : ∀ s ≤ t, G inst r Y c o s) (hn : ∀ s ≤ t, ¬ ReadyS1 r s)
    (hcs : ∀ s ≤ t, r.posAt s c = inst.start c) (hXo : ∀ s ≤ t, XA r (-e) o s) :
    ∀ s ≤ t, (r.posAt s o = inst.start o ∨ 0 < e * (inst.start o 0 - r.posAt s o 0)) ∧
      ∀ y : P, (r.state s).phase o = .moving y → r.posAt s o = inst.start o →
        (y = inst.start o ∨ 0 < e * (inst.start o 0 - y 0)) := by
  intro s
  induction s with
  | zero =>
    intro _
    have h0 : r.c₀ = PlaneInstance.initialConf axes_fat ((bhagatProg.run k).at inst.pattern) rfl
        inst := hadm.1
    have hp : r.posAt 0 o = inst.start o := by
      show (r.c₀ o).1.1 = inst.start o
      rw [h0]; rfl
    exact ⟨Or.inl hp, fun y h => by simp [Assemble.PlaneEvents.ERun.state] at h⟩
  | succ s ih =>
    intro hs
    obtain ⟨hA, hB⟩ := ih (by omega)
    have hXs := hXo s (by omega)
    rcases si_cases (r.state s) (r.adv s) (r.ev s) o (r.state (s + 1)) rfl with
        ⟨hc1, hp1⟩ | ⟨-, -, hc1, hp1⟩ | ⟨hev, a, cf, hph0, hc1, hp1⟩ |
          ⟨y, q, hev, hph0, hon, hc1, hp1⟩ | ⟨y, hev, hph0, hc1, hp1⟩
    · have e1 : r.posAt (s + 1) o = r.posAt s o := congrArg (fun x => x.1.1) hc1
      rw [e1]
      exact ⟨hA, fun y hy => hB y (by rw [← hp1]; exact hy)⟩
    · have e1 : r.posAt (s + 1) o = r.posAt s o := congrArg (fun x => x.1.1) hc1
      rw [e1]
      exact ⟨hA, fun y hy => by rw [hp1] at hy; cases hy⟩
    · have e1 : r.posAt (s + 1) o = r.posAt s o := hc1
      obtain ⟨hcfp, σ, hσ, -, hph1⟩ := Bridge.compute_gRule inst r d hadm s o a cf hev hph0
      obtain ⟨m, hms, -, hidm, -, rfl, -, -⟩ :=
        snap_prefix r (fun _ => True) s o a cf (fun _ _ => trivial) hph0
      have hp : r.posAt m o = r.posAt s o := hcfp
      have hph1' : (r.state (s + 1)).phase o =
          .moving (gRule σ (r.posAt m o) (colAt r m o) (viewAt r m o)).2 := hph1
      rw [e1]
      refine ⟨hA, fun y' hy' hpo => ?_⟩
      rw [hph1'] at hy'
      cases hy'
      have hpo' : r.posAt m o = inst.start o := hp.trans hpo
      rcases ld_o_look inst r Y e he c o hco hExo htop hYc hgap m (hG m (by omega))
          (hinv m (by omega)) (hn m (by omega)) (hcs m (by omega)) hidm hpo' σ hσ with h | h
      · left; rw [h, hpo']
      · right; exact h
    · change P at y
      have e1 : r.posAt (s + 1) o = q := hc1
      have hseg : q ∈ segment ℝ (r.posAt s o) y := hon
      have hq := ld_seg_out hA (hB y hph0) (hXs.2 y hph0) hseg
      rw [e1]
      refine ⟨hq, fun y' hy' hqo => ?_⟩
      rw [hp1] at hy'
      cases hy'
      rcases hA with hA | hA
      · exact hB y hph0 hA
      · exfalso
        have := ld_seg_mono (hXs.2 y hph0) hseg (inst.start o 0)
        rw [hqo] at this
        linarith
    · change P at y
      have e1 : r.posAt (s + 1) o = y := hc1
      have hq := ld_seg_out hA (hB y hph0) (hXs.2 y hph0) (right_mem_segment ℝ _ _)
      rw [e1]
      exact ⟨hq, fun y' hy' => by rw [hp1] at hy'; cases hy'⟩

/-- **The other end's reservation, start gap `2`**: every point is its start or strictly outward
of it. -/
theorem ld_o_res {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (Y e : ℝ)
    (he : e = 1 ∨ e = -1) (c o : Fin k) (hco : c ≠ o) (hExo : Ext inst Y (-e) o)
    (htop : ∀ l, inst.start l 1 ≤ Y) (hYc : inst.start c 1 = Y)
    (hgap : e * (inst.start c 0 - inst.start o 0) = 2) (t : ℕ)
    (hinv : ∀ s ≤ t, Inv r s) (hG : ∀ s ≤ t, G inst r Y c o s) (hn : ∀ s ≤ t, ¬ ReadyS1 r s)
    (hcs : ∀ s ≤ t, r.posAt s c = inst.start c) (hXo : ∀ s ≤ t, XA r (-e) o s)
    (htd : e * (tgt r t o 0 - r.posAt t o 0) ≤ 0) :
    ∀ q ∈ res r t o, q = inst.start o ∨ 0 < e * (inst.start o 0 - q 0) := by
  obtain ⟨hA, hB⟩ := ld_o_hist inst r d hadm Y e he c o hco hExo htop hYc hgap t hinv hG hn hcs
    hXo t le_rfl
  have hBt : r.posAt t o = inst.start o →
      tgt r t o = inst.start o ∨ 0 < e * (inst.start o 0 - tgt r t o 0) := by
    intro hpo
    rcases hph : (r.state t).phase o with _ | ⟨a', cf'⟩ | y
    · left
      have : tgt r t o = r.posAt t o := by unfold tgt; rw [hph]
      rw [this, hpo]
    · obtain ⟨m, hmt, -, hidm, -, hcfm, -, -⟩ :=
        snap_prefix r (fun _ => True) t o a' cf' (fun _ _ => trivial) hph
      obtain ⟨hp1, -, σ', hσ', htg⟩ := tgt_looked inst r d hadm t o a' cf' hph
      subst hcfm
      have hpm : r.posAt m o = r.posAt t o := hp1
      have htg' : tgt r t o = (gRule σ' (r.posAt m o) (colAt r m o) (viewAt r m o)).2 := htg
      rw [htg']
      rcases ld_o_look inst r Y e he c o hco hExo htop hYc hgap m (hG m hmt.le)
          (hinv m hmt.le) (hn m hmt.le) (hcs m hmt.le) hidm (hpm.trans hpo) σ' hσ' with h | h
      · left; rw [h, hpm, hpo]
      · right; exact h
    · have h1 : tgt r t o = y := by unfold tgt; rw [hph]
      rw [h1]
      exact hB y hph hpo
  intro q hq
  exact ld_seg_out hA hBt (by linarith) hq

theorem ld_vert_c {p q : P} (hq : q 1 ≤ p 1 ∨ 2 < |q 0 - p 0|) :
    (q 0 - p 0) * 0 + (q 1 - p 1) * 1 ≤ 0 ∨ 2 < |(q 0 - p 0) * 1 - (q 1 - p 1) * 0| ∨
      (0 * (q 0 - p 0) ≤ 0 ∧ 2 < |q 0 - p 0|) := by
  rcases hq with h | h
  · left; linarith
  · right; right; exact ⟨by simp, h⟩

/-- The other end against the inclined move: on the line of `p` and not on its outward side, or
more than `2` on the other side. -/
theorem ld_incl_o {p q : P} {e α : ℝ} (he : e = 1 ∨ e = -1) (hsin : 0 ≤ Real.sin α)
    (hq : (q 1 = p 1 ∧ e * (q 0 - p 0) ≤ 0) ∨ 2 < e * (p 0 - q 0)) :
    (q 0 - p 0) * (e * Real.sin α) + (q 1 - p 1) * Real.cos α ≤ 0 ∨
      2 < |(q 0 - p 0) * Real.cos α - (q 1 - p 1) * (e * Real.sin α)| ∨
      (e * Real.sin α * (q 0 - p 0) ≤ 0 ∧ 2 < |q 0 - p 0|) := by
  rcases hq with ⟨h1, h2⟩ | h
  · left
    have e1 : (q 0 - p 0) * (e * Real.sin α) + (q 1 - p 1) * Real.cos α =
        Real.sin α * (e * (q 0 - p 0)) := by rw [h1]; ring
    rw [e1]
    exact mul_nonpos_of_nonneg_of_nonpos hsin h2
  · right; right
    constructor
    · have e1 : e * Real.sin α * (q 0 - p 0) = -(Real.sin α * (e * (p 0 - q 0))) := by ring
      rw [e1]
      have := mul_nonneg hsin (by linarith : (0 : ℝ) ≤ e * (p 0 - q 0))
      linarith
    · have h1 := le_abs_self (q 0 - p 0)
      have h2 := neg_abs_le (q 0 - p 0)
      rcases he with rfl | rfl <;> linarith

/-- A robot not above `p` against the inclined move (angle `α ≤ π/8`): behind the move, or seen
(when near) and then not ahead, or far and then more than `2` from the line of the move. -/
theorem ld_incl_low {p q : P} {e α : ℝ} (he : e = 1 ∨ e = -1) (hsin : 0 ≤ Real.sin α)
    (hcos : 0 ≤ Real.cos α) (hcos2 : 1 / 2 ≤ Real.cos α ^ 2)
    (hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1) (hq1 : q 1 ≤ p 1)
    (hseen : 0 < e * (q 0 - p 0) → dist p q ^ 2 < 12 →
      Real.sin α * (e * (q 0 - p 0)) ≤ Real.cos α * (p 1 - q 1)) :
    (q 0 - p 0) * (e * Real.sin α) + (q 1 - p 1) * Real.cos α ≤ 0 ∨
      2 < |(q 0 - p 0) * Real.cos α - (q 1 - p 1) * (e * Real.sin α)| ∨
      (e * Real.sin α * (q 0 - p 0) ≤ 0 ∧ 2 < |q 0 - p 0|) := by
  have hinner : (q 0 - p 0) * (e * Real.sin α) + (q 1 - p 1) * Real.cos α =
      Real.sin α * (e * (q 0 - p 0)) + (q 1 - p 1) * Real.cos α := by ring
  have h1 : (q 1 - p 1) * Real.cos α ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hcos
  by_cases hA : e * (q 0 - p 0) ≤ 0
  · left
    rw [hinner]
    have := mul_nonpos_of_nonneg_of_nonpos hsin hA
    linarith
  push Not at hA
  by_cases hnear : dist p q ^ 2 < 12
  · left
    rw [hinner]
    have := hseen hA hnear
    linarith
  by_cases hin : (q 0 - p 0) * (e * Real.sin α) + (q 1 - p 1) * Real.cos α ≤ 0
  · exact Or.inl hin
  right; left
  push Not at hnear hin
  have hD : 12 ≤ (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
    have := pc_dist_sq p q
    have e1 : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by ring
    linarith
  have hlag : ((q 0 - p 0) * Real.cos α - (q 1 - p 1) * (e * Real.sin α)) ^ 2 +
      ((q 0 - p 0) * (e * Real.sin α) + (q 1 - p 1) * Real.cos α) ^ 2 =
      ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * ((e * Real.sin α) ^ 2 + Real.cos α ^ 2) := by ring
  have hes : (e * Real.sin α) ^ 2 = Real.sin α ^ 2 := by rcases he with rfl | rfl <;> ring
  rw [hes, hsc, mul_one] at hlag
  have hIle : (q 0 - p 0) * (e * Real.sin α) + (q 1 - p 1) * Real.cos α ≤
      Real.sin α * (e * (q 0 - p 0)) := by rw [hinner]; linarith
  have hA2 : (e * (q 0 - p 0)) ^ 2 = (q 0 - p 0) ^ 2 := by rcases he with rfl | rfl <;> ring
  have h2 := mul_le_mul hIle hIle hin.le (mul_nonneg hsin hA.le)
  have h3 : Real.sin α * (e * (q 0 - p 0)) * (Real.sin α * (e * (q 0 - p 0))) =
      Real.sin α ^ 2 * (q 0 - p 0) ^ 2 := by rw [← hA2]; ring
  have h4 : Real.sin α ^ 2 * (q 0 - p 0) ^ 2 ≤
      Real.sin α ^ 2 * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) :=
    mul_le_mul_of_nonneg_left (by have := sq_nonneg (q 1 - p 1); linarith) (sq_nonneg _)
  have h5 : ((q 0 - p 0) * (e * Real.sin α) + (q 1 - p 1) * Real.cos α) ^ 2 =
      ((q 0 - p 0) * (e * Real.sin α) + (q 1 - p 1) * Real.cos α) *
        ((q 0 - p 0) * (e * Real.sin α) + (q 1 - p 1) * Real.cos α) := sq _
  have h6 := mul_le_mul hD hcos2 (by norm_num) (by positivity)
  have h7 : ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * Real.cos α ^ 2 =
      ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) -
        Real.sin α ^ 2 * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) := by
    have : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by linarith
    rw [this]; ring
  apply ld_abs_of_sq
  linarith

/-- **Case S1, a `cand` end** `c` (side `e`, other end `o`) at an idle *Look* before the first
ready time: its new reservation is separated from every other one. -/
theorem cand_sep {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (hfat : FatConfig inst.start) (Y : ℝ)
    (htop : ∀ l, inst.start l 1 ≤ Y) (e : ℝ) (he : e = 1 ∨ e = -1) (c o : Fin k) (hco : c ≠ o)
    (hExc : Ext inst Y e c) (hExo : Ext inst Y (-e) o) (t : ℕ)
    (hinv : ∀ s ≤ t, Inv r s) (hG : ∀ s ≤ t, G inst r Y c o s) (hn : ∀ s ≤ t, ¬ ReadyS1 r s)
    (hX : ∀ s ≤ t, XA r e c s ∧ XB r e c o s ∧ XA r (-e) o s)
    (hne : ∀ j, j ≠ c → j ≠ o → tgt r t j = r.posAt t j)
    (hev : r.ev t = .look c) (hidle : (r.state t).phase c = .idle)
    (hcol : colAt r t c = cCand) :
    ∀ j, j ≠ c → SepAt r (t + 1) c j := by
  classical
  have hGt := hG t le_rfl
  have hYc : inst.start c 1 = Y := hExc.1
  have hYo : inst.start o 1 = Y := hExo.1
  have hgap0 : 2 ≤ e * (inst.start c 0 - inst.start o 0) := by
    have h1 := hExc.2 o hYo (Ne.symm hco)
    have h2 := hfat c o hco
    have hd := pc_dist_sq (inst.start c) (inst.start o)
    rw [hYc, hYo, sub_self] at hd
    have h4 : 4 ≤ (inst.start c 0 - inst.start o 0) ^ 2 := by
      nlinarith [dist_nonneg (x := inst.start c) (y := inst.start o)]
    rcases he with rfl | rfl
    · nlinarith
    · nlinarith
  have hcs := ld_c_start inst r d hadm Y c o t hG hcol
  have hpc : r.posAt t c = inst.start c := hcs t le_rfl
  have hp1 : r.posAt t c 1 = Y := by rw [hpc]; exact hYc
  have hsep := sep_of_inv r t (hinv t le_rfl)
  obtain ⟨-, -, hXo⟩ := hX t le_rfl
  have hoq : ∀ q ∈ res r t o, e * (q 0 - inst.start o 0) ≤ 0 := by
    intro q hq
    have h1 := ld_other_out inst r d hadm Y htop e he c o hco hExc hExo t hinv hG hn hX q hq
    have h2 := hXo.1
    rcases he with rfl | rfl <;> linarith
  -- the other end's reservation: its start, or more than `2` beyond `c`
  have hO : ∀ q ∈ res r t o, q = inst.start o ∨ 2 < e * (inst.start c 0 - q 0) := by
    intro q hq
    rcases lt_or_eq_of_le hgap0 with hlt | heq
    · right
      have := hoq q hq
      linarith
    · have htd : e * (tgt r t o 0 - r.posAt t o 0) ≤ 0 :=
        ld_other_out inst r d hadm Y htop e he c o hco hExc hExo t hinv hG hn hX _
          (right_mem_segment ℝ _ _)
      rcases ld_o_res inst r d hadm Y e he c o hco hExo htop hYc heq.symm t hinv hG hn hcs
          (fun s hs => (hX s hs).2.2) htd q hq with h | h
      · exact Or.inl h
      · right; linarith
  have hoth_c : ∀ l, l ≠ c →
      r.posAt t l = inst.start l ∨ e * (r.posAt t l 0 - r.posAt t c 0) < 0 := by
    intro l hl
    by_cases hlo : l = o
    · right
      rw [hlo, hpc]
      have := hXo.1
      rcases he with rfl | rfl <;> linarith
    · exact Or.inl (g_unmoved hGt l hl hlo)
  have hg2 := ld_g2 (r := r) (m := t) hExc htop hpc hoth_c
  intro j hjc
  apply ld_sep_of_clear r t c j hjc hev hidle (hinv t le_rfl)
  intro z hz hzp q hq
  have hpq : 2 ≤ dist (r.posAt t c) q := by
    have htgt0 : tgt r t c = r.posAt t c := by unfold tgt; rw [hidle]
    exact ((hinv t le_rfl) c j (Ne.symm hjc) (r.posAt t c)
      (by unfold res; rw [htgt0]; exact left_mem_segment ℝ _ _) q hq).1
  -- a robot other than the ends: at its start, not above `Y`
  have hqj : j ≠ o → q = r.posAt t j ∧ r.posAt t j = inst.start j ∧ q 1 ≤ Y := by
    intro hjo
    have hq' := hq
    unfold res at hq'
    rw [hne j hjc hjo, segment_same, Set.mem_singleton_iff] at hq'
    have hpj := g_unmoved hGt j hjc hjo
    refine ⟨hq', hpj, ?_⟩
    rw [hq', hpj]
    exact htop j
  obtain ⟨hpos, htg⟩ := ld_new inst r d hadm t c hev hidle
  unfold res at hz
  rw [hpos] at hz
  rcases htg with htg | ⟨σ, hσ, htg⟩
  · rw [htg, segment_same] at hz
    exact absurd hz hzp
  rw [htg, hcol, gRule_eq, ld_b_cand] at hz
  obtain ⟨hbelow, hside⟩ := ld_flip_side (e' := e) hσ hg2
  have hg : -σ * e = 1 ∨ -σ * e = -1 := by
    rcases hσ with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num
  have hL : (0 : ℝ) ≤ 8 * (⌈nearD (flipX σ (r.posAt t c)) (flipO σ (viewAt r t c))⌉₊ : ℝ) := by
    positivity
  rcases ld_cand_tgt (flipX σ (r.posAt t c)) (flipO σ (viewAt r t c)) with hst | hvd
  · rw [hst, Bridge.fb_flip_flip hσ, segment_same] at hz
    exact absurd hz hzp
  rw [hvd] at hz
  rcases ld_vdest (flipX σ (r.posAt t c)) (flipO σ (viewAt r t c)) with ⟨-, hv⟩ | ⟨ht, hv⟩
  · -- vertical `vDest`
    rw [hv] at hz
    generalize (8 * (⌈nearD (flipX σ (r.posAt t c)) (flipO σ (viewAt r t c))⌉₊ : ℝ)) = L
      at hz hL
    refine ld_geom (u0 := 0) (u1 := 1) (L := L) (by norm_num) hL ?_ ?_ hz hzp hpq ?_
    · rw [flip_apply0, (ld_v2 _ _).1, flip_apply0]
      rcases hσ with rfl | rfl <;> ring
    · rw [flip_apply1, (ld_v2 _ _).2, flip_apply1]
      ring
    · apply ld_vert_c
      by_cases hjo : j = o
      · rw [hjo] at hq
        rcases hO q hq with h | h
        · left; rw [h, hp1, hYo]
        · right
          rw [hpc]
          have h1 := le_abs_self (q 0 - inst.start c 0)
          have h2 := neg_abs_le (q 0 - inst.start c 0)
          rcases he with rfl | rfl <;> linarith
      · left; rw [hp1]; exact (hqj hjo).2.2
  · -- inclined `vDest`, away from the touching line-mate
    rw [hv, ld_kappa hg hside ht] at hz
    obtain ⟨hα0, hα1⟩ := ld_incl_range (flipX σ (r.posAt t c)) (flipO σ (viewAt r t c))
      (-σ * e)
    have hpt0 := (ld_inclPt (flipX σ (r.posAt t c)) (flipO σ (viewAt r t c)) (-σ * e)
      (8 * (⌈nearD (flipX σ (r.posAt t c)) (flipO σ (viewAt r t c))⌉₊ : ℝ))).1
    have hpt1 := (ld_inclPt (flipX σ (r.posAt t c)) (flipO σ (viewAt r t c)) (-σ * e)
      (8 * (⌈nearD (flipX σ (r.posAt t c)) (flipO σ (viewAt r t c))⌉₊ : ℝ))).2
    have hawayB : ∀ y ∈ awayS (flipX σ (r.posAt t c)) (flipO σ (viewAt r t c)) (-σ * e),
        y.1 1 ≤ (flipX σ (r.posAt t c)) 1 := fun y hy =>
      (hbelow y (Finset.mem_filter.1 hy).1 (Finset.mem_filter.1 hy).2).le
    -- the seen robots on the side away from the touching line-mate are not ahead
    have hseen : ∀ l, l ≠ c → 0 < e * (r.posAt t l 0 - r.posAt t c 0) →
        SeesFatBoundary (r.posAt t) c l →
        Real.sin (inclAngle (flipX σ (r.posAt t c)) (flipO σ (viewAt r t c)) (-σ * e)) *
            (e * (r.posAt t l 0 - r.posAt t c 0)) ≤
          Real.cos (inclAngle (flipX σ (r.posAt t c)) (flipO σ (viewAt r t c)) (-σ * e)) *
            (r.posAt t c 1 - r.posAt t l 1) := by
      intro l hlc hA hs
      have hx := oth_flip' hσ (view_oth r t c l hlc hs (hsep l c hlc))
      have haway : (flipX σ (r.posAt t l), colAt r t l) ∈
          awayS (flipX σ (r.posAt t c)) (flipO σ (viewAt r t c)) (-σ * e) := by
        refine Finset.mem_filter.2 ⟨hx, ?_⟩
        dsimp only
        rw [flip_apply0, flip_apply0]
        rcases hσ with rfl | rfl <;> rcases he with rfl | rfl <;> linarith
      have hle := ld_incl_le _ _ _ _ haway hawayB
      dsimp only at hle
      rw [flip_apply0, flip_apply0, flip_apply1, flip_apply1] at hle
      have habs : |σ * r.posAt t l 0 - σ * r.posAt t c 0| = e * (r.posAt t l 0 - r.posAt t c 0) := by
        rcases hσ with rfl | rfl <;> rcases he with rfl | rfl
        · rw [abs_of_pos (by linarith)]; ring
        · rw [abs_of_neg (by linarith)]; ring
        · rw [abs_of_neg (by linarith)]; ring
        · rw [abs_of_pos (by linarith)]; ring
      rw [habs] at hle
      exact hle
    generalize inclAngle (flipX σ (r.posAt t c)) (flipO σ (viewAt r t c)) (-σ * e) = α
      at hα0 hα1 hpt0 hpt1 hseen
    obtain ⟨hsin, hcos, hcos2, hsc⟩ := ld_trig hα0 hα1
    generalize (8 * (⌈nearD (flipX σ (r.posAt t c)) (flipO σ (viewAt r t c))⌉₊ : ℝ)) = L
      at hz hL hpt0 hpt1
    generalize hTd : inclPt (flipX σ (r.posAt t c)) (flipO σ (viewAt r t c)) (-σ * e) L = T'
      at hz hpt0 hpt1
    refine ld_geom (u0 := e * Real.sin α) (u1 := Real.cos α) (L := L)
      (by rcases he with rfl | rfl <;> nlinarith) hL ?_ ?_ hz hzp hpq ?_
    · rw [flip_apply0, hpt0, flip_apply0]
      rcases hσ with rfl | rfl <;> ring
    · rw [flip_apply1, hpt1, flip_apply1]
    · by_cases hjo : j = o
      · rw [hjo] at hq
        apply ld_incl_o he hsin
        rcases hO q hq with h | h
        · left
          rw [h, hp1, hYo, hpc]
          exact ⟨rfl, by linarith⟩
        · right; rw [hpc]; exact h
      · obtain ⟨hqe, -, hq1⟩ := hqj hjo
        apply ld_incl_low he hsin hcos hcos2 hsc (by rw [hp1]; exact hq1)
        intro hA hnear
        have hs := ld_near_sees (r.posAt t) hsep c j (Ne.symm hjc) (by rw [← hqe]; exact hnear)
        have h1 := hseen j hjc (by rw [← hqe]; exact hA) hs
        rw [← hqe] at h1
        exact h1

/-- **Case S1, a `cand` end** at an idle *Look* before the first ready time. -/
theorem look_cand_s1_pre (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (Y : ℝ) (a b : Fin k) (hS : S1Config inst Y a b) (t : ℕ) (i : Fin k)
    (hcert : ∀ s ≤ t, Inv r s ∧ PhaseQ (G inst r Y a b) r a b s)
    (hG : ∀ s ≤ t, G inst r Y a b s) (hn : ∀ s ≤ t, ¬ ReadyS1 r s)
    (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle)
    (hcol : colAt r t i = cCand) :
    ∀ j, j ≠ i → SepAt r (t + 1) i j := by
  have hinv : ∀ s ≤ t, Inv r s := fun s hs => (hcert s hs).1
  have hiab : i = a ∨ i = b := by
    by_contra h
    push Not at h
    have h1 := ((hG t le_rfl i).1 h.1 h.2).1
    rw [hcol] at h1
    rcases h1 with h'' | h'' <;> exact absurd h'' (by decide)
  have xi := xi_all inst r d hadm Y hS.1 a b hS.2.1 (ld_exta hinj hS) (ld_extb hinj hS) t
    (fun s hs => ⟨hinv s hs, hG s hs⟩) (fun s hs => hn s hs.le) t le_rfl
  have hne : ∀ l, l ≠ a → l ≠ b → tgt r t l = r.posAt t l := fun l hla hlb =>
    ld_ne_tgt k inst hk hinj hfat r d hadm Y a b hS t hcert hG hn l hla hlb
  rcases hiab with hia | hib
  · rw [hia] at hev hidle hcol ⊢
    refine cand_sep inst r d hadm hfat Y hS.1 (-1) (Or.inr rfl) a b hS.2.1 (ld_exta hinj hS)
      (by rw [neg_neg]; exact ld_extb hinj hS) t hinv hG hn ?_ hne hev hidle hcol
    intro s hs
    obtain ⟨⟨h1, h2⟩, h3, -⟩ := xi s hs
    exact ⟨h1, h2, by rw [neg_neg]; exact h3⟩
  · rw [hib] at hev hidle hcol ⊢
    refine cand_sep inst r d hadm hfat Y hS.1 1 (Or.inl rfl) b a (Ne.symm hS.2.1)
      (ld_extb hinj hS) (ld_exta hinj hS) t hinv (fun s hs => g_swap (hG s hs)) hn ?_
      (fun l h1 h2 => hne l h2 h1) hev hidle hcol
    intro s hs
    obtain ⟨⟨h3, -⟩, h1, h2⟩ := xi s hs
    exact ⟨h1, h2, h3⟩

/-- **Leader *Look*s of case S1** (`cand`, `vertical move`, `horizontal move`) are safe given the
prefix certificate. -/
theorem look_lead_s1 : LookSafeS1 (fun c => c = cCand ∨ c = cVmove ∨ c = cHmove) := by
  intro k inst hk hinj hfat r d hadm Y a b hS t i hcert hev hidle hC j hji
  have hC' : colAt r t i = cCand ∨ colAt r t i = cVmove ∨ colAt r t i = cHmove := hC
  have hinv : ∀ s ≤ t, Inv r s := fun s hs => (hcert s hs).1
  rcases (hcert t le_rfl).2.2 with ⟨hGt, hn⟩ | hpost
  swap
  · -- after the first ready time no robot shows these colours
    exfalso
    obtain ⟨x, y, t₀, -, ht₀, -, hW⟩ := hpost
    obtain ⟨-, hpiv, hrest, -⟩ := (hW t ht₀ le_rfl).2
    have hnp : colAt r t i ∉ pivFam := by
      rcases hC' with h | h | h <;> rw [h] <;> decide
    by_cases hix : i = x
    · rw [hix] at hnp; exact hnp hpiv.1
    by_cases hiy : i = y
    · rw [hiy] at hnp; exact hnp hpiv.2.1
    have h := hrest.1 i hix hiy
    rcases hC' with h' | h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)
  have hG : ∀ s ≤ t, G inst r Y a b s := by
    intro s hs
    rcases (hcert s hs).2.2 with ⟨h, -⟩ | ⟨x, y, t₀, -, ht₀, -, hW⟩
    · exact h
    · exact absurd (readyS1_of_readyW r x y t₀ (hW t₀ le_rfl ht₀).1) (hn t₀ (ht₀.trans hs))
  rcases hC' with hc | hc
  · exact look_cand_s1_pre k inst hk hinj hfat r d hadm Y a b hS t i hcert hG hn hev hidle hc j hji
  have hiab : i = a ∨ i = b := by
    by_contra h
    push Not at h
    have h1 := ((hGt i).1 h.1 h.2).1
    rcases hc with h' | h' <;> rw [h'] at h1 <;> rcases h1 with h'' | h'' <;>
      exact absurd h'' (by decide)
  have xi := xi_all inst r d hadm Y hS.1 a b hS.2.1 (ld_exta hinj hS) (ld_extb hinj hS) t
    (fun s hs => ⟨hinv s hs, hG s hs⟩) (fun s hs => hn s hs.le) t le_rfl
  have hne : ∀ l, l ≠ a → l ≠ b → tgt r t l = r.posAt t l := fun l hla hlb =>
    ld_ne_tgt k inst hk hinj hfat r d hadm Y a b hS t hcert hG hn l hla hlb
  rcases hiab with hia | hib
  · rw [hia] at hev hidle hc hji ⊢
    refine lead_sep inst r d hadm hfat Y hS.1 (-1) (Or.inr rfl) a b hS.2.1 (ld_exta hinj hS)
      (by rw [neg_neg]; exact ld_extb hinj hS) t hinv hG hn ?_ hne hev hidle hc j hji
    intro s hs
    obtain ⟨⟨h1, h2⟩, h3, -⟩ := xi s hs
    exact ⟨h1, h2, by rw [neg_neg]; exact h3⟩
  · rw [hib] at hev hidle hc hji ⊢
    refine lead_sep inst r d hadm hfat Y hS.1 1 (Or.inl rfl) b a (Ne.symm hS.2.1)
      (ld_extb hinj hS) (ld_exta hinj hS) t hinv (fun s hs => g_swap (hG s hs)) hn ?_
      (fun l h1 h2 => hne l h2 h1) hev hidle hc j hji
    intro s hs
    obtain ⟨⟨h3, -⟩, h1, h2⟩ := xi s hs
    exact ⟨h1, h2, h3⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1Lead

