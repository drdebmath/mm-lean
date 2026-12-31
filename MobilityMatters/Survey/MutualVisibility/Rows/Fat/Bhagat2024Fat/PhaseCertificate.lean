module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS1Step
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertNoEntry
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrStep
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLookS1
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): the prefix phase certificate, assembly (#3721)

Design prerequisite of hub task #924 (14 Dec 13:5x ruling: flat split).  The definitions and the
proved lemmas (joint prefix induction `cert_induction`, `PhaseQ`, `phase_step`, `cert_phase`,
the S1 gap `s1_gap`, the first ready cut, `cert_s1_of`, …) are in `PhaseCertificateCore`, in the
same namespace.  This file assembles the certificate from the six pieces, with no other
hypothesis than the run being admitted from a legal start (`3 ≤ k`, injective fat start):

* P1 #3795 `PhaseCertS1Step.g_step_s1` — `iv_step` with separation on the prefix (`hstep`);
* P2 #3796 `PhaseCertNoEntry.no_entry_s1` — `NoEntryObl`, pending pre-ready *Look*s included;
* P3 #3797 `PhaseCertArrStep.arr_step` — `ArrStepObl` (stale *Look*s, *Compute*, progress, arrival;
  since 15 Dec also the window clauses `Win`: `arr_inv_step` and `win_step`);
* P4 #3798 `PhaseCertLookS1.look_s1` — `hlook` as `LookSafeS1 (fun _ => True)` (run-indexed `Q`),
  with the prefix dodge-*Look* clause `off_dodge_ready_s1` (R4, #3628);
* P5 #3799 `PhaseCertS2.cert_s2_run` — case S2: `S2Pre` and the certificate, second pivot `b`
  existential (chosen by the run);
* P6 #3800 `PhaseCertNoDead.no_dead_state` — history clause (H): no dead state `D` in the
  arranged phase (#3627 gate).  P6 is not needed by the certificate itself and is not imported
  here; #3627 imports it next to this file.  The import closure of this file is 117 files, over the
  budget of 60 (waived by the coordinator, 22 Dec 2026).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2–3.5, case S1 | `cert_s1` | PROVED (pieces #3795–#3798, all without `sorry`) |
| [Bhagat2024Fat] §3.2, case S2 | `cert_s2` | PROVED (piece #3799, without `sorry`) |
| case split S1/S2 on the topmost start line; certificate on every run | `start_cases`, `cert_run` | PROVED |
| [Bhagat2024Fat] Theorem 1 "collision free", Lemmas 3.5, 3.8, 3.11 (statement of `Safety.safety`, #3398) | `safety_cert` | PROVED, from `cert_run` only |
| [Bhagat2024Fat] Lemma 3.1 (two entrants, over the whole run; gives #3403, #3407, #3408) | `entrants_cert` | PROVED |
| [Bhagat2024Fat] §3.2, one pivot while a `cand` robot exists (statement of #3689) | `cand_one_piv_cert` | PROVED |
| [Bhagat2024Fat] Lemma 3.1, case S1, no entering output outside the two ends at any idle *Look* (replaces #3526, #3528, #3529) | `no_entry_s1_cert` | PROVED |
| [Bhagat2024Fat] Lemma 3.1, case S1, no branch-1 view (statements of #3524, #3527) | `inner_no_branch1_cert`, `low_no_branch1_cert` | PROVED |
| [Bhagat2024Fat] §3.4, dodge-*Look* clause (statement of #3628, cases S1 and S2) | `dodge_ready_cert` | PROVED |

The last six rows are the local facts asked for by the consumers.  They need no hypothesis beyond the
admitted run (and, in case S1, the start configuration), and this file imports none of the consumers
(`Safety`, `Entrants*`, `Arranged*`), so each consumer can import it without a cycle.  The branch-2
stubs #3526, #3528, #3529 speak of the view alone; what their consumer needs is that no *entering
output* occurs, which is `no_entry_s1_cert`.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv

/-- **The certificate, case S1** ([Bhagat2024Fat] §3.2–3.5): on every admitted run from a legal
start whose topmost start line `Y` holds two or more robots, with ends `a`, `b`, `Inv` and the
phase certificate `PhaseQ (G inst r Y a b) r a b` hold at every time.  From the pieces P1–P4. -/
theorem cert_s1 (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (Y : ℝ) (a b : Fin k)
    (hS : S1Config inst Y a b) :
    ∀ t, Inv r t ∧ PhaseQ (G inst r Y a b) r a b t :=
  cert_s1_of inst hinj hfat r d hadm Y a b hS
    (fun t hG hnr hsep hno => PhaseCertS1Step.g_step_s1 k inst hk hinj hfat r d hadm Y a b hS t hG hnr
      hsep hno)
    (PhaseCertNoEntry.no_entry_s1 k inst hk hinj hfat r d hadm Y a b hS)
    (PhaseCertArrStep.arr_step k inst hk hinj hfat r d hadm a b)
    (fun t i h he hi j hj =>
      PhaseCertLookS1.look_s1 k inst hk hinj hfat r d hadm Y a b hS t i h he hi trivial j hj)

/-- **The certificate, case S2** ([Bhagat2024Fat] §3.2): a unique robot `i` on the topmost start
line; the second pivot `b` is chosen by the run.  Piece P5. -/
theorem cert_s2 (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (i : Fin k)
    (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1) :
    ∃ b, b ≠ i ∧ ∀ t, Inv r t ∧ PhaseQ (S2Pre inst r i b) r i b t :=
  PhaseCertS2.cert_s2_run k inst hk hinj hfat r d hadm i htop

/-- **The two start cases**: one robot alone on the topmost start line, or the two ends of that
line. -/
theorem start_cases {k : ℕ} (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) :
    (∃ i, ∀ l, l ≠ i → inst.start l 1 < inst.start i 1) ∨ ∃ Y a b, S1Config inst Y a b := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' hne (fun l => inst.start l 1)
  have htop : ∀ l, inst.start l 1 ≤ inst.start i 1 := by
    intro l
    have h := Finset.le_sup' (fun l => inst.start l 1) (Finset.mem_univ l)
    rw [hi] at h
    exact h
  by_cases hone : ∀ l, inst.start l 1 = inst.start i 1 → l = i
  · exact Or.inl ⟨i, fun l hl => lt_of_le_of_ne (htop l) (fun h => hl (hone l h))⟩
  · push Not at hone
    obtain ⟨j, hj, hji⟩ := hone
    have mem : ∀ l, inst.start l 1 = inst.start i 1 →
        l ∈ Finset.univ.filter (fun l => inst.start l 1 = inst.start i 1) := fun l h => by
      simp [h]
    obtain ⟨a, haL, ha⟩ := Finset.exists_min_image
      (Finset.univ.filter (fun l => inst.start l 1 = inst.start i 1)) (fun l => inst.start l 0)
      ⟨i, mem i rfl⟩
    obtain ⟨b, hbL, hb⟩ := Finset.exists_max_image
      (Finset.univ.filter (fun l => inst.start l 1 = inst.start i 1)) (fun l => inst.start l 0)
      ⟨i, mem i rfl⟩
    have hYa : inst.start a 1 = inst.start i 1 := (Finset.mem_filter.1 haL).2
    have hYb : inst.start b 1 = inst.start i 1 := (Finset.mem_filter.1 hbL).2
    have hab : a ≠ b := by
      intro e
      rw [← e] at hb
      have hxi : inst.start i 0 = inst.start a 0 :=
        le_antisymm (hb i (mem i rfl)) (ha i (mem i rfl))
      have hxj : inst.start j 0 = inst.start a 0 := le_antisymm (hb j (mem j hj)) (ha j (mem j hj))
      exact hji (hinj (point_ext (hxj.trans hxi.symm) hj))
    exact Or.inr ⟨inst.start i 1, a, b,
      htop, hab, hYa, hYb, fun l hl => ⟨ha l (mem l hl), hb l (mem l hl)⟩⟩

/-- **The certificate on every run** (unconditional: all pieces are proved): every admitted run from a
legal start of `bhagatProg` carries two identities `a ≠ b` (the ends of the topmost start line in
case S1, the topmost robot and the run-chosen second pivot in case S2) and a pre-ready clause
`Pre` such that `Inv` and `PhaseQ Pre r a b` hold at every
time: hence collision freedom at every step (`swept_of_cert`), the entrant clause in every phase
(`phaseQ_entrants`) and the arranged invariant from the first ready time on (`phaseQ_post`).  The statement gives `Pre` only
as an existential `ℕ → Prop`: the proof takes `G` (S1) or `S2Pre` (S2), but the statement does not
say so.  A consumer that needs the pre-ready clause uses `cert_s1` or `cert_s2`. -/
theorem cert_run (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) :
    ∃ (a b : Fin k) (Pre : ℕ → Prop), a ≠ b ∧ ∀ t, Inv r t ∧ PhaseQ Pre r a b t := by
  rcases start_cases inst hk hinj with ⟨i, htop⟩ | ⟨Y, a, b, hS⟩
  · obtain ⟨b, hbi, hb⟩ := cert_s2 k inst hk hinj hfat r d hadm i htop
    exact ⟨i, b, _, hbi.symm, hb⟩
  · exact ⟨a, b, _, hS.2.1, cert_s1 k inst hk hinj hfat r d hadm Y a b hS⟩

/-- **No collision** ([Bhagat2024Fat] Theorem 1, Lemmas 3.5, 3.8, 3.11): the statement of
`Safety.safety`, from the certificate alone. -/
theorem safety_cert : SafetyStmt bhagatProg := by
  intro k inst hk hinj hfat r d hadm t
  obtain ⟨a, b, Pre, -, h⟩ := cert_run k inst hk hinj hfat r d hadm
  exact swept_of_inv r t (h t).1

/-- **Two entrants over the whole run** ([Bhagat2024Fat] Lemma 3.1): only two robots ever show a
colour of `candFam ∪ pivFam`. -/
theorem entrants_cert (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) :
    ∃ a b : Fin k, a ≠ b ∧ ∀ t l, colAt r t l ∈ candFam ∪ pivFam → l = a ∨ l = b := by
  obtain ⟨a, b, Pre, hab, h⟩ := cert_run k inst hk hinj hfat r d hadm
  refine ⟨a, b, hab, fun t l hl => ?_⟩
  by_contra hn
  exact (h t).2.1 t le_rfl l (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hn) hl

/-- **At most one pivot while a `cand` robot exists** ([Bhagat2024Fat] §3.2): the statement of
#3689. -/
theorem cand_one_piv_cert (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (i : Fin k) (hcol : colAt r t i = cCand) :
    ∀ s ≤ t, ∀ l m : Fin k, colAt r s l ∈ pivFam → colAt r s m ∈ pivFam → l = m := by
  obtain ⟨a, b, Pre, -, h⟩ := cert_run k inst hk hinj hfat r d hadm
  exact cand_one_piv_of_entrants inst r d hadm t i hcol a b (h t).2.1

/-- **No entering output outside the two ends** ([Bhagat2024Fat] Lemma 3.1, case S1), at every idle
*Look* of the run. -/
theorem no_entry_s1_cert (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (Y : ℝ) (a b : Fin k)
    (hS : S1Config inst Y a b) (t : ℕ) : NoEntryRule r {a, b} t :=
  PhaseCertNoEntry.no_entry_s1 k inst hk hinj hfat r d hadm Y a b hS t
    (fun s _ => cert_s1 k inst hk hinj hfat r d hadm Y a b hS s)

theorem flip_one (p : P) : flipX 1 p = p :=
  point_ext (by rw [flip_apply0, one_mul]) (flip_apply1 1 p)

/-- **Branch 1 of the selection enters the leader colours** (rule level). -/
theorem branch1_enters (p : P) (O : Finset (P × Col)) (h1 : aboveS p O = ∅)
    (h2 : ∀ x ∈ O, x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid) (h3 : IsCorner p O) :
    (gRule 1 p cOff O).1 ∈ candFam ∪ pivFam := by
  have hO : O.image (fun x => (flipX 1 x.1, x.2)) = O := by
    simp only [flip_one, Prod.mk.eta, Finset.image_id']
  have hT : ¬ TwoPiv O := by
    rintro ⟨hc, -⟩
    have : pivs O = ∅ := Finset.filter_eq_empty_iff.2 (fun x hx hp => by
      rcases h2 x hx with h | h | h <;> rw [h] at hp <;> exact absurd hp (by decide))
    rw [this] at hc
    exact absurd hc (by decide)
  unfold gRule
  dsimp only
  rw [hO, flip_one, b_off_eq p cOff O (Or.inl rfl) hT]
  unfold selectRule
  rw [ite_eq_right (not_not.2 rfl), ite_eq_left ⟨h1, h2⟩]
  split_ifs
  · dsimp only; decide
  · dsimp only
    unfold markCol
    rw [ite_eq_left h3]
    decide

/-- **No branch-1 view outside the two ends** (case S1). -/
theorem no_branch1_cert (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (Y : ℝ) (a b : Fin k)
    (hS : S1Config inst Y a b) (s : ℕ) (l : Fin k) (hla : l ≠ a) (hlb : l ≠ b)
    (hev : r.ev s = .look l) (hidle : (r.state s).phase l = .idle) (hoff : colAt r s l = cOff) :
    ¬ (aboveS (r.posAt s l) (viewAt r s l) = ∅ ∧
      (∀ x ∈ viewAt r s l, x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid) ∧
      IsCorner (r.posAt s l) (viewAt r s l)) := by
  rintro ⟨h1, h2, h3⟩
  refine no_entry_s1_cert k inst hk hinj hfat r d hadm Y a b hS s s le_rfl l
    (by simp [hla, hlb]) hev hidle (by rw [hoff]; decide) 1 (Or.inl rfl) ?_
  rw [hoff]
  exact branch1_enters _ _ h1 h2 h3

/-- The S1 configuration from two robots `i ≠ j` on the topmost start line `start i 1`. -/
theorem s1Config_of_two {k : ℕ} (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (i j : Fin k) (hij : i ≠ j)
    (hy : inst.start i 1 = inst.start j 1) (htop : ∀ l, inst.start l 1 ≤ inst.start i 1) :
    ∃ a b, S1Config inst (inst.start i 1) a b := by
  rcases start_cases inst hk hinj with ⟨m, hm⟩ | ⟨Y, a, b, hS⟩
  · exfalso
    by_cases h : i = m
    · have := hm j (fun e => hij (h.trans e.symm)); rw [← h, hy] at this
      exact lt_irrefl _ this
    · exact absurd (hm i h) (not_lt.2 (htop m))
  · have e : Y = inst.start i 1 := le_antisymm (by rw [← hS.2.2.1]; exact htop a) (hS.1 i)
    exact ⟨a, b, e ▸ hS⟩

/-- **An inner robot of the topmost start line never sees branch 1** (the statement of #3524). -/
theorem inner_no_branch1_cert (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i j : Fin k) (hij : i ≠ j) (hy : inst.start i 1 = inst.start j 1)
    (htop : ∀ l, inst.start l 1 ≤ inst.start i 1)
    (s : ℕ) (l m₁ m₂ : Fin k) (hl : inst.start l 1 = inst.start i 1)
    (hm₁ : inst.start m₁ 1 = inst.start i 1) (hm₂ : inst.start m₂ 1 = inst.start i 1)
    (h₁ : inst.start m₁ 0 < inst.start l 0) (h₂ : inst.start l 0 < inst.start m₂ 0)
    (hev : r.ev s = .look l) (hidle : (r.state s).phase l = .idle)
    (hoff : colAt r s l = cOff) :
    ¬ (aboveS (r.posAt s l) (gviewF (fun j => (r.posAt s j, colAt r s j)) l) = ∅ ∧
      (∀ x ∈ gviewF (fun j => (r.posAt s j, colAt r s j)) l,
        x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid) ∧
      IsCorner (r.posAt s l) (gviewF (fun j => (r.posAt s j, colAt r s j)) l)) := by
  obtain ⟨a, b, hS⟩ := s1Config_of_two inst hk hinj i j hij hy htop
  have e1 := hS.2.2.2.2 m₁ hm₁
  have e2 := hS.2.2.2.2 m₂ hm₂
  have _hl := hl
  refine no_branch1_cert k inst hk hinj hfat r d hadm _ a b hS s l ?_ ?_ hev hidle hoff
  · rintro rfl; linarith [e1.1]
  · rintro rfl; linarith [e2.2]

/-- **A robot below the topmost start line never sees branch 1** (the statement of #3527). -/
theorem low_no_branch1_cert (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i j : Fin k) (hij : i ≠ j) (hy : inst.start i 1 = inst.start j 1)
    (htop : ∀ l, inst.start l 1 ≤ inst.start i 1)
    (s : ℕ) (l : Fin k) (hl : inst.start l 1 < inst.start i 1)
    (hev : r.ev s = .look l) (hidle : (r.state s).phase l = .idle)
    (hoff : colAt r s l = cOff) :
    ¬ (aboveS (r.posAt s l) (gviewF (fun j => (r.posAt s j, colAt r s j)) l) = ∅ ∧
      (∀ x ∈ gviewF (fun j => (r.posAt s j, colAt r s j)) l,
        x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid) ∧
      IsCorner (r.posAt s l) (gviewF (fun j => (r.posAt s j, colAt r s j)) l)) := by
  obtain ⟨a, b, hS⟩ := s1Config_of_two inst hk hinj i j hij hy htop
  refine no_branch1_cert k inst hk hinj hfat r d hadm _ a b hS s l ?_ ?_ hev hidle hoff
  · rintro rfl; linarith [hS.2.2.1]
  · rintro rfl; linarith [hS.2.2.2.1]

/-- **The dodge-*Look* clause on every run** ([Bhagat2024Fat] §3.4): the statement of #3628.  Case S1
is `off_dodge_ready_s1`; in case S2 a two-pivot view before the first ready time is refuted by
`s2_notwo`, and after it `dodge_clause` applies. -/
theorem dodge_ready_cert (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (i : Fin k) (hinv : ∀ s ≤ t, Inv r s)
    (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle)
    (a : PlaneAdv k) (cf : Fin k → P × Col) (hph : (r.state (t + 1)).phase i = .looked a cf)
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
  have _hinv := hinv
  rcases start_cases inst hk hinj with ⟨m, htop⟩ | ⟨Y, u, v, hS⟩
  · obtain ⟨b, hbm, hb⟩ := cert_s2 k inst hk hinj hfat r d hadm m htop
    rcases (hb t).2.2 with ⟨-, hnr⟩ | hpost
    · exfalso
      have hS2 := PhaseCertS2LookPre.lp_s2 r m b t (fun s _ => hb s) hnr
      have hQ := PhaseCertS2Step.s2_q_all inst r d hadm m b htop hbm t hS2
        (fun s _ => sep_of_inv r s (hb s).1) hnr
      apply PhaseCertS2Step.s2_notwo htop (hQ t le_rfl) (hS2 t le_rfl) (hnr t le_rfl) i σ
      have e := PhaseCertLookS1.look_snap r t i hev hidle a cf hph
      have h2 := htwo.1
      rw [hO, e] at h2
      exact h2
    · exact PhaseCertPostLookOff.dodge_clause k inst hk hinj hfat r d hadm m b t i
        (fun s _ => (hb s).1) (hb t).2.1 hpost hev hidle a cf hph σ hσ p O hp hO hcol htwo hsec
        hboth hsel htgt
  · exact PhaseCertLookS1.off_dodge_ready_s1 k inst hk hinj hfat r d hadm Y u v hS t i
      (fun s _ => cert_s1 k inst hk hinj hfat r d hadm Y u v hS s) hev hidle a cf hph σ hσ p O hp hO
      hcol htwo hsec hboth hsel htgt

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate
