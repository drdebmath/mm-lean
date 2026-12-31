module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2Step
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2Cut
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS2SeesAbove
public import MobilityMatters.Survey.MutualVisibility.Shared.EUsSeg
public import MobilityMatters.Survey.MutualVisibility.Shared.EUsTop
public import MobilityMatters.Survey.MutualVisibility.Shared.DupEUsEnd
public import MobilityMatters.Survey.MutualVisibility.Shared.DupEBetween
public import MobilityMatters.Survey.MutualVisibility.Shared.EUpSightCommon

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertS2NoEntPreWin (piece of #3818): case S2, in the window before `b` shows a leader colour, only `b` sees the branch-4 view

Piece of hub task #3818 (`PhaseCertS2NoEntPre.noent_pre`, case S2 before the first ready time).
Common hypotheses: an admitted run from a legal start of case S2 (`i` the unique robot of the
topmost start line), `b ≠ i` the robot with the first entering idle *Look* among the robots other
than `i` (`hfirst`), the certificate `Inv ∧ PhaseQ (S2Pre …)` and no ready time up to `m`.  At `m`
a robot `l ∉ {i, b}` takes an idle *Look* showing `off` and sees the branch-4 view of `selectRule`
(`EntryRule.Branch4`, in global coordinates); `b` took an idle *Look* at `m' ≤ m` showing `off` and
saw the branch-4 view too (its first entering *Look*).  The other cases of `noent_pre` (nothing
seen above, a seen `cand`/`mid` robot) are proved in `PhaseCertS2NoEntPre`, which also derives
these hypotheses.  The prefix invariant `PhaseCertS2Step.SQ` (`s2_q_all`, proved from `S2Pre`,
separation and `¬ ReadyS1`) is available: every robot shows `off`, `mid`, `cand`, `vertical move`,
`horizontal move`, `align move` or `pivot`; a robot of `qFam` is more than `8` above the start of
`i`; `i`, `b` showing `off`/`mid`/`cand` are at their starts; no robot other than `i` shows `cand`
or `mid`.  Old global-form pieces with the same geometry: #3519 (`b4_window`), #3637, #3638,
#3613, #3521, #3644, #3645, #3522.

**To prove** `b4_win`: if `b` has shown no colour of `candFam ∪ pivFam` up to `m` (`hW`), the two
branch-4 *Look*s contradict `l ≠ b`.  Route (#3519 in prefix form): the single robot seen above is a
`pivot`, hence `i` (only `i`, `b` show pivot colours; `b` is `off`), and `i` sits at one point `H`
from its first `pivot` on (pivotRule keeps it: no two-pivot view), more than `2` above every other
robot and, by `hDest` (`8|V|⌈farD + gap⌉` from a point seeing the whole second start line),
strictly on one side of the second start line; a robot below that line sees a robot of it above it
other than `i` (#3638), so `l` and `b` are on the second line; adjacent line-mates see each other
(`up_sight`, #3613), so both are its far end from `H 0`.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2 case S2, Lemma 3.1 (#3444 in prefix form) | `b4_win` | PROVED |
| [Bhagat2024Fat] §3.2 case S2, Lemma 3.1 (#3444 in prefix form) | `b4_win` | PROVED here (hub task #3850) |
| (helper, geometry) a robot more than `2` above all others sees every robot of the highest other line | `w_sees_line` | PROVED |
| (helper, geometry, #3638) a robot below another sees a robot above it other than a high robot `i` | `w_low_sees` | PROVED |
| (helper, rule) `hDest` is farther than every seen lower robot; the target is beyond all of them | `w_hd`, `w_far` | PROVED |
| (helper, geometry, copy of #3613 `up_sight`) adjacent robots of a horizontal line see each other | `w_up_sight` | PROVED |
| (helper) strict betweenness of absolute values on one side of `0` (copy of `B4Window.bw_between`) | `w_between` | PROVED |

Proof (hub task #3850).  On the prefix `S2Pre` holds (a `PostQ` would give a ready time), the
robots are separated (`sep_of_inv`) and `SQ` holds (`s2_q_all`); `b` is `off` at its start (`hW`,
`SQ`), the others are `off`/`mid` at their starts.  The single robot seen above in a branch-4 view
shows `pivot`, so it is `i`.  From the branch-4 *Look* of `b` at `m'` to `m`, `i` stays `pivot`
(`PhaseCertS2Cut.cut_piv`) at the point `H` (`pivot_target`, `si_pos_mem`).  `i` first showed
`horizontal move` at the *Compute* of an idle `vertical move` *Look* at `u` (`s2_low`); there it was
more than `8` above its start, so it saw every robot of the second start line (`w_sees_line`) and
its target `x` lies beyond all of them (`w_far`); the `x` is kept up to `m'`
(`cut_xw_all`, `cut_xw_final`).  A viewer below the second line sees an `off` robot above it
(`w_low_sees`, by moving `i` far down and noting that the sight segment stays below `i`), so `b`
and `l` are on the second line; each is its far end from `H 0` (`w_up_sight`, a copy of `PivotsS1UpSight.up_sight`, to the nearest farther
line-mate and the line clause of `Branch4`), hence `l = b`.  The hypotheses `hk`, `hfat`,
`hfirst`, `hev`, `hidle`, `hoff`, `hev'`, `hidle'`, `hoff'` of the fixed statement are not needed.
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2NoEntPreWin

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-! Copies of `PivotsS1UpSight.us_dsq`, `us_top`, `us_seg`, `us_end`, `up_sight` (hub task #3613),
kept local to stay within the import budget; the `us_top`, `us_seg` and `us_end` ones
apply `MutualVisibility/Shared`. -/

theorem w_us_dsq (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- The top point of a unit disc lies on its boundary. -/
theorem w_us_top (x : P) (Y : ℝ) (hx : x 1 = Y) : dist (!₂[x 0, Y + 1] : P) x = 1 := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.eus_top x Y hx

/-- Coordinates of a point of the horizontal segment at height `Y + 1`. -/
theorem w_us_seg (a b Y θ : ℝ) :
    (!₂[a, Y + 1] + θ • (!₂[b, Y + 1] - !₂[a, Y + 1]) : P) 0 = a + θ * (b - a) ∧
    (!₂[a, Y + 1] + θ • (!₂[b, Y + 1] - !₂[a, Y + 1]) : P) 1 = Y + 1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.eus_seg a b Y θ

/-- A point of the segment between `a` and `b` that is not strictly inside it is an end. -/
theorem w_us_end {a b θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hb : ¬ (min a b < a + θ * (b - a) ∧ a + θ * (b - a) < max a b)) :
    a + θ * (b - a) = a ∨ a + θ * (b - a) = b :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_e_us_end h0 h1 hb

/-- **Two adjacent robots of a horizontal line see each other.** -/
theorem w_up_sight {k : ℕ} (c : Fin k → P) (hsep : ∀ x y, x ≠ y → 2 ≤ dist (c x) (c y))
    (l n : Fin k) (_hln : l ≠ n) (Y : ℝ) (hl : c l 1 = Y) (hn : c n 1 = Y)
    (hbetw : ∀ m, m ≠ l → m ≠ n → c m 1 = Y →
      ¬ (min (c l 0) (c n 0) < c m 0 ∧ c m 0 < max (c l 0) (c n 0)))
    (hoff : ∀ m, m ≠ l → m ≠ n → c m 1 ≤ Y ∨ Y + 2 < c m 1) :
    SeesFatBoundary c l n :=
  MobilityMatters.Survey.MutualVisibility.Shared.eup_sight c hsep l n _hln Y hl hn hbetw hoff

/-- Thin application of `Shared.dup_e_between` (hub task #6618). -/
theorem w_between (u w z : ℝ) (huw : 0 < u * w) (huz : 0 < u * z) (hlt : |u| < |w|)
    (h1 : min u w < z) (h2 : z < max u w) : |u| < |z| ∧ |z| < |w| := by
  apply MobilityMatters.Survey.MutualVisibility.Shared.dup_e_between
  all_goals assumption

/-- **A high robot sees every robot of the highest other line** (plane geometry): if robot `d`
is more than `2` above the line `Y` and every other robot is not above `Y`, then `d` sees every
robot `l` on `Y` (segment between the top points). -/
theorem w_sees_line {k : ℕ} (c : Fin k → P) (hsep : ∀ x y, x ≠ y → 2 ≤ dist (c x) (c y))
    (d l : Fin k) (Y : ℝ) (hl : c l 1 = Y) (hd : Y + 2 < c d 1)
    (hoth : ∀ m, m ≠ d → c m 1 ≤ Y) : SeesFatBoundary c d l :=
  MobilityMatters.Survey.MutualVisibility.Shared.eup_sees_line c hsep d l Y hl hd hoth

/-- Thin application of `Shared.dup_e_low_sees` (hub task #6618). -/
theorem w_low_sees {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (i d e0 : Fin k) (he0i : e0 ≠ i) (hde0 : c d 1 < c e0 1) (Z : ℝ)
    (hZ : ∀ j, j ≠ i → c j 1 ≤ Z) (hi : Z + 2 < c i 1) :
    ∃ e, e ≠ d ∧ e ≠ i ∧ c d 1 < c e 1 ∧ SeesFatBoundary c d e := by
  apply MobilityMatters.Survey.MutualVisibility.Shared.dup_e_low_sees
  all_goals assumption

/-- Thin application of `Shared.dup_e_hd` (hub task #6618). -/
theorem w_hd (p : P) (O : Finset (P × Col)) (x : P × Col) (hx : x ∈ oth p O)
    (hb : x.1 1 < p 1) :
    |x.1 0 - p 0| < 8 * ((oth p O).card : ℝ) * (⌈farD p O + (p 1 - hl2Y p O)⌉₊ : ℝ) := by
  apply MobilityMatters.Survey.MutualVisibility.Shared.dup_e_hd
  all_goals assumption

/-- **The horizontal target of a `vertical move` robot is beyond every seen lower robot**
(rule level, global coordinates): two seen robots below it lie on the same side of the target. -/
theorem w_far {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (q₁ q₂ : P × Col) (h₁ : q₁ ∈ oth p O) (h₂ : q₂ ∈ oth p O)
    (hb₁ : q₁.1 1 < p 1) (hb₂ : q₂.1 1 < p 1) :
    0 < (q₁.1 0 - (gRule σ p cVmove O).2 0) * (q₂.1 0 - (gRule σ p cVmove O).2 0) :=
  MobilityMatters.Survey.MutualVisibility.Shared.eup_far hσ p O q₁ q₂ h₁ h₂ hb₁ hb₂

/-- Branch-4 *Look*s in the window: `l = b`, contradicting `l ≠ b`. -/
theorem b4_win
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1)
    (b : Fin k) (hbi : b ≠ i)
    (hfirst : ∀ m l, l ≠ i → r.ev m = .look l → (r.state m).phase l = .idle →
      colAt r m l ∉ candFam ∪ pivFam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 ∈ candFam ∪ pivFam →
      ∃ m' ≤ m, r.ev m' = .look b ∧ (r.state m').phase b = .idle ∧
        colAt r m' b ∉ candFam ∪ pivFam ∧ ∃ σ' : ℝ, (σ' = 1 ∨ σ' = -1) ∧
        (gRule σ' (r.posAt m' b) (colAt r m' b) (viewAt r m' b)).1 ∈ candFam ∪ pivFam)
    (m : ℕ) (hP : ∀ s ≤ m, Inv r s ∧ PhaseQ (S2Pre inst r i b) r i b s)
    (hnr : ∀ s ≤ m, ¬ ReadyS1 r s)
    (l : Fin k) (hli : l ≠ i) (hlb : l ≠ b) (hev : r.ev m = .look l)
    (hidle : (r.state m).phase l = .idle) (hoff : colAt r m l = cOff)
    (hB4 : EntryRule.Branch4 (r.posAt m l) (viewAt r m l))
    (m' : ℕ) (hm' : m' ≤ m) (hev' : r.ev m' = .look b) (hidle' : (r.state m').phase b = .idle)
    (hoff' : colAt r m' b = cOff) (hB4' : EntryRule.Branch4 (r.posAt m' b) (viewAt r m' b))

    (hW : ∀ s ≤ m, colAt r s b ∉ candFam ∪ pivFam) :
    False := by
  classical
  have hS2 : ∀ s ≤ m, S2Pre inst r i b s := by
    intro s hs
    rcases (hP s hs).2.2 with h | ⟨x, y, t₀, -, ht₀, -, hall⟩
    · exact h.1
    · exact absurd (readyS1_of_readyW r x y t₀ (hall t₀ le_rfl ht₀).1) (hnr t₀ (ht₀.trans hs))
  have hsep : ∀ s ≤ m, ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y) :=
    fun s hs => sep_of_inv r s (hP s hs).1
  have hQ := PhaseCertS2Step.s2_q_all inst r d hadm i b htop hbi m hS2 hsep hnr
  have hbst : ∀ s ≤ m, colAt r s b = cOff ∧ r.posAt s b = inst.start b := by
    intro s hs
    have h5 := (hQ s hs b).2.2.2.2.1 hbi
    have hc : colAt r s b = cOff := by
      rcases PhaseCertS2Step.s2_cases (hQ s hs b).1 with h | h | h | h | h | h | h
      · exact h
      · exact absurd h h5.2
      · exact absurd h h5.1
      all_goals exfalso; apply hW s hs; rw [h]; decide
    exact ⟨hc, ((hQ s hs b).2.2.2.1 (Or.inr rfl) (Or.inl hc)).1⟩
  have hoth : ∀ s ≤ m, ∀ j, j ≠ i → r.posAt s j = inst.start j ∧
      (colAt r s j = cOff ∨ colAt r s j = cMid) := by
    intro s hs j hj
    by_cases hjb : j = b
    · rw [hjb]; exact ⟨(hbst s hs).2, Or.inl (hbst s hs).1⟩
    · exact ⟨(hS2 s hs j hj hjb).2.1, (hS2 s hs j hj hjb).1⟩
  have hsQ : ∀ s < m, PhaseCertS2Step.SQ inst r i b s := fun s hs => hQ s hs.le
  have hS2' : ∀ s < m, S2Pre inst r i b s := fun s hs => hS2 s hs.le
  have hnr' : ∀ s < m, ¬ ReadyS1 r s := fun s hs => hnr s hs.le
  -- the single robot seen above in a branch-4 view is `i`, showing `pivot`
  have hAb : ∀ s ≤ m, ∀ v, v ≠ i → EntryRule.Branch4 (r.posAt s v) (viewAt r s v) →
      colAt r s i = cPivot ∧ aboveX (r.posAt s v) (viewAt r s v) = r.posAt s i 0 := by
    intro s hs v _hvi hB
    obtain ⟨hc1, hcp, -, -, -⟩ := hB
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hc1
    have hxm : x ∈ aboveS (r.posAt s v) (viewAt r s v) := by
      rw [hx]; exact Finset.mem_singleton_self x
    have hxc : x.2 = cPivot := hcp x hxm
    have hxv : x ∈ viewAt r s v := (Finset.mem_filter.1 (Finset.mem_filter.1 hxm).1).1
    obtain ⟨j, -, hj⟩ := (Bridge.fb_mem_gviewF _ v x).1 hxv
    have hj' : x = (r.posAt s j, colAt r s j) := hj.symm
    have hji : j = i := by
      by_contra hne
      have hcj : colAt r s j = cPivot := by rw [hj'] at hxc; exact hxc
      rcases (hoth s hs j hne).2 with h | h <;> rw [h] at hcj <;> exact absurd hcj (by decide)
    rw [hji] at hj'
    refine ⟨by rw [← hxc, hj'], ?_⟩
    rw [EntryRule.er_aboveX hx, hj']
  have hci' : colAt r m' i = cPivot := (hAb m' hm' b hbi hB4').1
  have hHi8 : inst.start i 1 + 8 < r.posAt m' i 1 :=
    ((hQ m' hm' i).2.1 (by rw [hci']; decide)).1
  have hH1 : ∀ j, j ≠ i → inst.start j 1 + 8 < r.posAt m' i 1 := fun j hj => by
    linarith [htop j hj]
  -- `i` keeps `pivot` and its position from `m'` to `m`
  have hpiv : ∀ s, m' ≤ s → s ≤ m → colAt r s i = cPivot := by
    intro s h1 h2
    exact PhaseCertS2Cut.cut_piv inst r d hadm i b htop hbi m hsQ hS2' hnr' m' hci' s h1 h2
      (fun h => hW s h2 (by rcases h with h | h | h <;> rw [h] <;> decide))
  have hpstay : ∀ s, m' ≤ s → s ≤ m → r.posAt s i = r.posAt m' i := by
    intro s h1
    induction s, h1 using Nat.le_induction with
    | base => intro _; rfl
    | succ n hn ih =>
      intro h2
      have hc := hpiv n hn (by omega)
      have hmem : r.posAt (n + 1) i ∈ segment ℝ (r.posAt n i) (tgt r n i) := si_pos_mem r n i
      rw [pivot_target inst r d hadm n i hc, segment_same] at hmem
      rw [Set.mem_singleton_iff.1 hmem, ih (by omega)]
  -- the second start line lies strictly on one side of `H`
  have hside : ∀ l1 l2, l1 ≠ i → l2 ≠ i → inst.start l2 1 = inst.start l1 1 →
      (∀ j, j ≠ i → inst.start j 1 ≤ inst.start l1 1) →
      0 < (inst.start l1 0 - r.posAt m' i 0) * (inst.start l2 0 - r.posAt m' i 0) := by
    intro l1 l2 hl1 hl2 hY htop2
    have hex : ∃ n, PhaseCertS2Cut.IsH (colAt r n i) ∧ n ≤ m' :=
      ⟨m', Or.inr (Or.inr hci'), le_rfl⟩
    obtain ⟨hn0H, hn0T⟩ := Nat.find_spec hex
    have hn0 : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0, col_zero inst r d hadm i] at hn0H
      rcases hn0H with h | h | h <;> exact absurd h (by decide)
    obtain ⟨u0, hu0⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hunH : ¬ PhaseCertS2Cut.IsH (colAt r u0 i) := fun h =>
      Nat.find_min hex (by omega : u0 < Nat.find hex) ⟨h, by omega⟩
    rw [hu0] at hn0H hn0T
    rcases PhaseCertS2Step.s2_ev inst r d hadm u0 i with ⟨hcol, -, -⟩ |
        ⟨u, σ, hu, -, hidl, hσ, hcm, -, hcol, hph⟩ | ⟨hcol, -⟩ | ⟨hcol, -⟩
    · rw [hcol] at hn0H; exact absurd hn0H hunH
    · have hum : u ≤ m := by omega
      have hT := PhaseCertS2Step.s2_notwo htop (hQ u hum) (hS2 u hum) (hnr u hum) i σ
      have hiv : colAt r u i = cVmove := by
        have hH := hn0H
        rw [hcol] at hH
        have low : colAt r u i = cOff ∨ colAt r u i = cMid ∨ colAt r u i = cCand → False := by
          intro hc
          rcases (PhaseCertS2Step.s2_low htop hbi (hQ u hum) (hS2 u hum) (hsep u hum) i σ hσ hT
            hc).1 with ⟨h1, -⟩ | ⟨h1, -⟩
          · rcases h1 with e | e | e <;> rw [e] at hH <;> rcases hH with h | h | h <;>
              exact absurd h (by decide)
          · rw [h1] at hH; rcases hH with h | h | h <;> exact absurd h (by decide)
        rcases PhaseCertS2Step.s2_cases (hQ u hum i).1 with hc | hc | hc | hc | hc | hc | hc
        · exact absurd (Or.inl hc) low
        · exact absurd (Or.inr (Or.inl hc)) low
        · exact absurd (Or.inr (Or.inr hc)) low
        · exact hc
        all_goals exact absurd (by rw [hcm, hc]; first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hunH
      rw [hiv] at hph
      have hXi : PhaseCertS2Cut.XW r i ((gRule σ (r.posAt u i) cVmove (viewAt r u i)).2 0)
          (u0 + 1) :=
        ⟨fun y hy => (by rw [hph] at hy; injection hy with e; rw [← e]),
          fun hn => absurd hph (hn _)⟩
      have hXm := PhaseCertS2Cut.cut_xw_all inst r d hadm i _ (u0 + 1) m'
        (fun w' h1 h2 => PhaseCertS2Cut.cut_closeH inst r d hadm i b htop m hsQ hS2' hnr' i
          (u0 + 1) hn0H w' h1 (by omega)) hXi m' (by omega) le_rfl
      rw [PhaseCertS2Cut.cut_xw_final inst r d hadm i _ m' hci' hXm]
      have hih : inst.start i 1 + 8 < r.posAt u i 1 :=
        ((hQ u hum i).2.2.1 hiv).2 (fun y hy => by rw [hidl] at hy; cases hy)
      have hsee : ∀ l0, l0 ≠ i → inst.start l0 1 = inst.start l1 1 →
          (r.posAt u l0, colAt r u l0) ∈ oth (r.posAt u i) (viewAt r u i) ∧
            r.posAt u l0 = inst.start l0 := by
        intro l0 hl0 hY0
        have hp0 := (hoth u hum l0 hl0).1
        refine ⟨view_oth r u i l0 hl0 ?_ (hsep u hum l0 i hl0), hp0⟩
        refine w_sees_line (r.posAt u) (hsep u hum) i l0 (inst.start l1 1)
          (by rw [hp0, hY0]) (by linarith [htop l1 hl1]) ?_
        intro j hj
        rw [(hoth u hum j hj).1]
        exact htop2 j hj
      obtain ⟨g1, e1⟩ := hsee l1 hl1 rfl
      obtain ⟨g2, e2⟩ := hsee l2 hl2 hY
      have hfar := w_far hσ (r.posAt u i) (viewAt r u i) _ _ g1 g2
        (by show r.posAt u l1 1 < r.posAt u i 1; rw [e1]; linarith [htop l1 hl1])
        (by show r.posAt u l2 1 < r.posAt u i 1; rw [e2]; linarith [htop l2 hl2])
      rw [← e1, ← e2]
      exact hfar
    · rw [hcol] at hn0H; exact absurd hn0H hunH
    · rw [hcol] at hn0H; exact absurd hn0H hunH
  -- a branch-4 viewer in the window is the far end of the second start line from `H`
  have key : ∀ s, m' ≤ s → s ≤ m → ∀ v, v ≠ i →
      EntryRule.Branch4 (r.posAt s v) (viewAt r s v) →
      (∀ j, j ≠ i → inst.start j 1 ≤ inst.start v 1) ∧
      ∀ a, a ≠ i → inst.start a 1 = inst.start v 1 →
        |inst.start a 0 - r.posAt m' i 0| ≤ |inst.start v 0 - r.posAt m' i 0| := by
    intro s h1 h2 v hvi hB
    have hpos : ∀ j, j ≠ i → r.posAt s j = inst.start j := fun j hj => (hoth s h2 j hj).1
    have hHi : r.posAt s i = r.posAt m' i := hpstay s h1 h2
    have hAX := (hAb s h2 v hvi hB).2
    rw [hHi] at hAX
    have hsp := hsep s h2
    have ltop : ∀ j, j ≠ i → inst.start j 1 ≤ inst.start v 1 := by
      intro e0 he0i
      by_contra hlt
      have hlt' := not_le.1 hlt
      obtain ⟨e, hev, hei, hup, hse⟩ := w_low_sees (r.posAt s) hsp i v e0 he0i
        (by rw [hpos v hvi, hpos e0 he0i]; exact hlt') (inst.start i 1)
        (fun j hj => by rw [hpos j hj]; exact (htop j hj).le)
        (by rw [hHi]; linarith)
      have hmem : (r.posAt s e, colAt r s e) ∈ aboveS (r.posAt s v) (viewAt r s v) :=
        PhaseCertS1Step.p1_mem_above
          ((Bridge.fb_mem_gviewF _ v _).2 ⟨e, Or.inr ⟨hev, hse⟩, rfl⟩) hup
      have h1 : colAt r s e = cPivot := hB.2.1 _ hmem
      rcases (hoth s h2 e hei).2 with h | h <;> rw [h] at h1 <;> exact absurd h1 (by decide)
    refine ⟨ltop, ?_⟩
    intro a hai hYa
    by_contra hlt
    have hva : |inst.start v 0 - r.posAt m' i 0| < |inst.start a 0 - r.posAt m' i 0| :=
      not_le.1 hlt
    set A : Finset (Fin k) := Finset.univ.filter (fun x => x ≠ i ∧
      inst.start x 1 = inst.start v 1 ∧
      |inst.start v 0 - r.posAt m' i 0| < |inst.start x 0 - r.posAt m' i 0|) with hAdef
    have hAne : A.Nonempty := ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hai, hYa, hva⟩⟩
    obtain ⟨a', haA, hamin⟩ :=
      Finset.exists_min_image A (fun x => |inst.start x 0 - r.posAt m' i 0|) hAne
    obtain ⟨-, hai', hYa', hva'⟩ := Finset.mem_filter.1 haA
    have hav : a' ≠ v := by
      intro h
      rw [h] at hva'
      exact lt_irrefl _ hva'
    have hprodA := hside v a' hvi hai' hYa' ltop
    have hsee : SeesFatBoundary (r.posAt s) v a' := by
      refine w_up_sight (r.posAt s) hsp v a' (Ne.symm hav) (r.posAt s v 1) rfl
        (by rw [hpos a' hai', hpos v hvi]; exact hYa') ?_ ?_
      · intro m0 hmv hma hmY hbtw
        have hmi : m0 ≠ i := by
          intro h
          rw [h, hHi, hpos v hvi] at hmY
          linarith [hH1 v hvi]
        rw [hpos m0 hmi, hpos v hvi] at hmY
        rw [hpos m0 hmi, hpos v hvi, hpos a' hai'] at hbtw
        have hprodM := hside v m0 hvi hmi hmY ltop
        have e1 := min_sub_sub_right (inst.start v 0) (inst.start a' 0) (r.posAt m' i 0)
        have e2 := max_sub_sub_right (inst.start v 0) (inst.start a' 0) (r.posAt m' i 0)
        obtain ⟨g1, g2⟩ := w_between _ _ _ hprodA hprodM hva'
          (by rw [e1]; linarith [hbtw.1]) (by rw [e2]; linarith [hbtw.2])
        have hmA : m0 ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, hmi, hmY, g1⟩
        have := hamin m0 hmA
        linarith
      · intro m0 _ _
        by_cases hmi : m0 = i
        · right
          rw [hmi, hHi, hpos v hvi]
          linarith [hH1 v hvi]
        · left
          rw [hpos m0 hmi, hpos v hvi]
          exact ltop m0 hmi
    have hmemL : (r.posAt s a', colAt r s a') ∈ lineS (r.posAt s v) (viewAt r s v) := by
      simp only [lineS, oth, Finset.mem_filter]
      refine ⟨⟨(Bridge.fb_mem_gviewF _ v _).2 ⟨a', Or.inr ⟨hav, hsee⟩, rfl⟩, ?_⟩, ?_⟩
      · intro h
        rw [hpos a' hai', hpos v hvi] at h
        exact hav (hinj h)
      · rw [hpos a' hai', hpos v hvi]
        exact hYa'
    have h3 := hB.2.2.2.2 _ hmemL
    rw [hAX] at h3
    dsimp only at h3
    rw [hpos a' hai', hpos v hvi] at h3
    linarith
  obtain ⟨hbtop, hbfar⟩ := key m' le_rfl hm' b hbi hB4'
  obtain ⟨hltop, hlfar⟩ := key m hm' le_rfl l hli hB4
  have hYbl : inst.start b 1 = inst.start l 1 := le_antisymm (hltop b hbi) (hbtop l hli)
  have g1 := hbfar l hli hYbl.symm
  have g2 := hlfar b hbi hYbl
  have hprod := hside l b hli hbi hYbl hltop
  apply hlb
  apply hinj
  have hx0 : inst.start l 0 = inst.start b 0 := by
    rcases abs_eq_abs.1 (le_antisymm g1 g2) with h' | h'
    · linarith
    · rw [h'] at hprod
      nlinarith [sq_nonneg (inst.start b 0 - r.posAt m' i 0)]
  ext idx
  fin_cases idx
  · exact hx0
  · exact hYbl.symm

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2NoEntPreWin
