module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificate

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): three consumers of the phase certificate (#6197)

Design task under #924 (certificate: #3721, `PhaseCertificate.cert_run`, `cert_s1`).  Three theorems
of the #924 tree were left untested against the certificate.  All three follow from it, with their
hypotheses and conclusions unchanged and without the open stubs they rested on.

| item | source | Lean name | status |
|---|---|---|---|
| (1) statement of `SafetyHmovePartner.hmove_partner` | [Bhagat2024Fat] §3.3 | `hmove_partner_cert` | PROVED |
| (1) the target of a `horizontal move` robot is the same in both frames | rule level | `hmove_frame` | PROVED |
| (2) statement of `PivotsS1UpMono.up_mono` | [Bhagat2024Fat] §3.2-3.3, case S1 | `up_mono_cert` | PROVED |
| (3) statement of `ExpandPlacingAlignSees.epas_arrInv` | [Bhagat2024Fat] §3.4-3.5 | `arrInv_cert` | PROVED |
| (3) statement of `ExpandPlacingAlignSees.align1_sees_pivs` | [Bhagat2024Fat] §3.4 | `align1_sees_pivs_cert` | PROVED |

NOT PROVED: nothing of items (1)-(3).  No survey row is stated or booked here.

* (1) `SafetyInv.Inv` at `t + 1` separates the new reservation `[p, T]` of the looking robot from
  every other one.  The adversary's frame at `t` may differ from the `σ` of the statement;
  `hmove_frame` removes the difference.  `leaders_h` and `side` are not needed.  The conclusion is
  `SafetyHmovePartner.VClear` written out (that file cannot be imported: it is to import this one).
* (2) No ready time up to `t` puts every `u ≤ t` in the pre-ready clause `G` of `cert_s1`, which gives
  (i), (ii) and the colours to which the rule classes of (iii) apply.
* (3) The certificate is anchored at the *first* ready time `s₀ ≤ t₀`, for the pair in some order.
  `arr_swap` exchanges the pivots, `arr_shift` moves the anchor to `t₀`.  For the sight,
  the clause `SelHist` of `Win` at the anchor `s₀` bounds every waiting robot by the height of an
  idle `align1` robot (`wait_le`); the symmetry hypothesis `hSym` is kept but not used.

The hypotheses `hinv`, `hj` (1), `hU` (3) and `hSym` (3) are kept for the exact statements; the proofs
do not use them.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertConsumers

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-! ## (1) The alignment move of a `horizontal move` robot -/

/-- The height of the target of `hmoveRule`, read from the set of higher pivots in view. -/
theorem hmove_height (z : P) (V F : Finset (P × Col))
    (hF : (oth z V).filter (fun x => x.2 ∈ moverS1 ∧ z 1 < x.1 1) = F) :
    (hmoveRule z V).2 1 = if h : F.Nonempty then
      (if ∀ x ∈ F, x.2 = cPivot then F.sup' h (fun x => x.1 1) else z 1) else z 1 := by
  subst hF
  unfold hmoveRule
  split_ifs <;> rfl

/-- The higher pivots in view, in a frame of sign `σ`. -/
theorem higher_flip {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col)) :
    (oth (flipX σ p) (flipO σ O)).filter (fun x => x.2 ∈ moverS1 ∧ (flipX σ p) 1 < x.1 1) =
      ((oth p O).filter (fun x => x.2 ∈ moverS1 ∧ p 1 < x.1 1)).image
        (fun x => (flipX σ x.1, x.2)) := by
  ext x
  simp only [oth, flipO, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨y, hy, rfl⟩, hne⟩, hm, hlt⟩
    exact ⟨y, ⟨⟨hy, fun e => hne (by rw [e])⟩, hm, hlt⟩, rfl⟩
  · rintro ⟨y, ⟨⟨hy, hne⟩, hm, hlt⟩, rfl⟩
    exact ⟨⟨⟨y, hy, rfl⟩, fun e => hne (flip_inj hσ e)⟩, hm, hlt⟩

/-- The height of the target of a `horizontal move` robot does not depend on the frame. -/
theorem hmove_target_height {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col)) :
    (gRule σ p cHmove O).2 1 = (hmoveRule p O).2 1 := by
  rw [gRule_eq, flip_apply1, PhaseCertS1Step.p1_b_hmove, hmove_height _ _ _ (higher_flip hσ p O),
    hmove_height p O _ rfl]
  simp only [Finset.image_nonempty, Finset.forall_mem_image, Finset.sup'_image]
  rfl

/-- **The target of a `horizontal move` robot is the same in both frames.** -/
theorem hmove_frame {σ σ' : ℝ} (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1) (p : P)
    (O : Finset (P × Col)) : (gRule σ p cHmove O).2 = (gRule σ' p cHmove O).2 :=
  point_ext (by rw [g_x_fixed hσ _ _ _ (Or.inl rfl), g_x_fixed hσ' _ _ _ (Or.inl rfl)])
    (by rw [hmove_target_height hσ, hmove_target_height hσ'])

/-- A point separated from a vertical segment `[p, T]` is clear of it (`VClear`). -/
theorem vclear_of_sep {p T q w : P} (h0 : T 0 = p 0) (hT : T ≠ p)
    (h : ∀ z ∈ segment ℝ p T, 2 ≤ dist z q ∧ ((z = p ∧ q = w) ∨ 2 < dist z q)) :
    q 1 ≤ p 1 ∨ 2 < |q 0 - p 0| ∨ (T 1 ≤ q 1 ∧ 2 < dist T q) := by
  by_cases h1 : q 1 ≤ p 1
  · exact Or.inl h1
  right
  push Not at h1
  by_cases h2 : T 1 ≤ q 1
  · exact Or.inr ⟨h2, (h T (right_mem_segment ℝ _ _)).2.resolve_left (fun e => hT e.1)⟩
  left
  push Not at h2
  have hpos : 0 < T 1 - p 1 := by linarith
  have hz : (!₂[p 0, q 1] : P) ∈ segment ℝ p T := by
    rw [segment_eq_image']
    refine ⟨(q 1 - p 1) / (T 1 - p 1), ⟨div_nonneg (by linarith) hpos.le,
      (div_le_one hpos).2 (by linarith)⟩, point_ext ?_ ?_⟩
    · simp [h0]
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ hpos.ne']
      simp
  have h3 := (h _ hz).2.resolve_left (fun e => by
    have := congrArg (fun v : P => v 1) e.1
    simp at this
    linarith)
  have h4 := pc_dist_sq (!₂[p 0, q 1] : P) q
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self] at h4
  by_contra h5
  have h6 := abs_le.1 (not_lt.1 h5)
  nlinarith [h6.1, h6.2]

/-- After an idle *Look* the robot holds the configuration of that time. -/
theorem looked_succ {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (i : Fin k) (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle) :
    (r.state (t + 1)).phase i = .looked (r.adv t) (r.state t).seen := by
  show ((r.state t).run _ _ (r.adv t) (r.ev t)).phase i = _
  rw [hev]; simp [Assemble.PlaneEvents.EState.run, hidle]

/-- **The alignment move clears the other pivot** ([Bhagat2024Fat] §3.3): the statement of
`SafetyHmovePartner.hmove_partner` (`VClear` written out), from the certificate. -/
theorem hmove_partner_cert (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (i : Fin k) (hinv : ∀ s ≤ t, Inv r s)
    (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle) (hcol : colAt r t i = cHmove)
    (j : Fin k) (hji : j ≠ i) (hj : ∃ s ≤ t, colAt r s j ∈ candFam ∪ pivFam)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hT : (gRule σ (r.posAt t i) cHmove (gviewF (r.state t).seen i)).2 ≠ r.posAt t i) :
    ∀ q ∈ res r t j,
      q 1 ≤ r.posAt t i 1 ∨ 2 < |q 0 - r.posAt t i 0| ∨
        ((gRule σ (r.posAt t i) cHmove (gviewF (r.state t).seen i)).2 1 ≤ q 1 ∧
          2 < dist (gRule σ (r.posAt t i) cHmove (gviewF (r.state t).seen i)).2 q) := by
  have _ := hinv
  have _ := hj
  obtain ⟨a, b, Pre, -, hC⟩ := cert_run k inst hk hinj hfat r d hadm
  have hS : SepAt r (t + 1) i j := (hC (t + 1)).1 i j hji.symm
  obtain ⟨e1, -, σ', hσ', htg⟩ := tgt_looked inst r d hadm (t + 1) i _ _
    (looked_succ r t i hev hidle)
  have hpi : r.posAt (t + 1) i = r.posAt t i := e1.symm
  have htg' : tgt r (t + 1) i =
      (gRule σ (r.posAt t i) cHmove (gviewF (r.state t).seen i)).2 := by
    rw [htg]
    show (gRule σ' (r.posAt t i) (colAt r t i) (gviewF (r.state t).seen i)).2 = _
    rw [hcol]
    exact hmove_frame hσ' hσ _ _
  have hrj : res r (t + 1) j = res r t j := by
    rcases si_cases (r.state t) (r.adv t) (r.ev t) j (r.state (t + 1)) rfl with
      ⟨h1, h2⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨_, _, he, -⟩ | ⟨_, he, -⟩
    · obtain ⟨g1, g2⟩ := si_tgt_congr r t j h1 h2
      unfold res; rw [g1, g2]
    · rw [hev] at he; injection he with he; exact absurd he.symm hji
    all_goals rw [hev] at he; cases he
  intro q hq
  refine vclear_of_sep (w := r.posAt (t + 1) j) (g_x_fixed hσ _ _ _ (Or.inl rfl)) hT
    (fun z hz => ?_)
  have h := hS z (by unfold res; rw [hpi, htg']; exact hz) q (by rw [hrj]; exact hq)
  rw [hpi] at h
  exact h

/-! ## (2) Monotone progress of the topmost line before the first ready time -/

/-- The progress classes `off` < `cand` < `vertical move` < the rest never go back from `c` to
`c'`. -/
def ClassMono (c c' : Col) : Prop :=
  (c ≠ cOff → c' ≠ cOff) ∧
    (c ∉ ({cOff, cCand} : Finset Col) → c' ∉ ({cOff, cCand} : Finset Col)) ∧
    (c ∉ ({cOff, cCand, cVmove} : Finset Col) → c' ∉ ({cOff, cCand, cVmove} : Finset Col))

/-- The rule keeps the classes from every colour of the pre-ready clause. -/
theorem class_rule (q : P) (c : Col) (O : Finset (P × Col)) (hc : c = cMid ∨ EndCol c) :
    ClassMono c (bRule q c O).1 := by
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : (bRule q cMid O).1 = cMid ∨ (bRule q cMid O).1 = cMv1 ∨ (bRule q cMid O).1 = cAlign1 ∨
        (bRule q cMid O).1 = cAlign1o := by
      have e : bRule q cMid O = offRule q cMid O := by
        unfold bRule; rw [ite_eq_left (Or.inr rfl)]
      rw [e]
      unfold offRule
      split_ifs
      · unfold interRule; split_ifs <;> simp
      · rw [PhaseCertS1Step.p1_sel_mid]; exact Or.inl rfl
    rcases h with h | h | h | h <;> rw [h] <;> unfold ClassMono <;> decide
  · exact ⟨fun h => absurd rfl h, fun h => absurd (by decide) h, fun h => absurd (by decide) h⟩
  · rw [PhaseCertS1Step.p1_b_cand]
    rcases PhaseCertS1Step.p1_cand q O with h | h <;> rw [h] <;> unfold ClassMono <;> dsimp only <;>
      decide
  · rw [PhaseCertS1Step.p1_b_vmove]; unfold ClassMono; dsimp only; decide
  · rw [PhaseCertS1Step.p1_b_hmove]
    rcases (PhaseCertS1Step.p1_hmove q O).1 with h | h | h <;> rw [h] <;> unfold ClassMono <;> decide
  · rw [PhaseCertS1Step.p1_b_amove]; unfold ClassMono; dsimp only; decide
  · have h : (pivotRule q O).1 = cHmove ∨ (pivotRule q O).1 = cPivot ∨
        (pivotRule q O).1 = cPrefree ∨ (pivotRule q O).1 = cExpansion := by
      unfold pivotRule; split_ifs <;> simp
    rw [PhaseCertS1Step.p1_b_pivot]
    rcases h with h | h | h | h <;> rw [h] <;> unfold ClassMono <;> decide

/-- **Invariant and monotone progress** of the topmost start line before a ready time
([Bhagat2024Fat] §3.2-3.3, case S1): the statement of `PivotsS1UpMono.up_mono`, from `cert_s1`. -/
theorem up_mono_cert (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i j : Fin k) (hij : i ≠ j) (hy : inst.start i 1 = inst.start j 1)
    (htop : ∀ l, inst.start l 1 ≤ inst.start i 1)
    (a b : Fin k) (hab : a ≠ b) (ha : inst.start a 1 = inst.start i 1)
    (hb : inst.start b 1 = inst.start i 1)
    (hend : ∀ l, inst.start l 1 = inst.start i 1 →
      inst.start a 0 ≤ inst.start l 0 ∧ inst.start l 0 ≤ inst.start b 0) :
    ∀ t, (∀ t' ≤ t, ¬ (∃ x y : Fin k, x ≠ y ∧ colAt r t' x = cPivot ∧ colAt r t' y = cPivot ∧
        r.posAt t' x 1 = r.posAt t' y 1 ∧
        ∀ l, l ≠ x → l ≠ y → (colAt r t' l = cOff ∨ colAt r t' l = cMid) ∧
          r.posAt t' l 1 + 8 < r.posAt t' x 1)) →
      (∀ l, l ≠ a → l ≠ b → (colAt r t l = cOff ∨ colAt r t l = cMid) ∧
        r.posAt t l = inst.start l) ∧
      (∀ c, (c = a ∨ c = b) →
        colAt r t c ∈ ({cOff, cCand, cVmove, cHmove, cAmove, cPivot} : Finset Col)) ∧
      (∀ s l, s ≤ t → inst.start l 1 = inst.start i 1 →
        (colAt r s l ≠ cOff → colAt r t l ≠ cOff) ∧
        (colAt r s l ∉ ({cOff, cCand} : Finset Col) →
          colAt r t l ∉ ({cOff, cCand} : Finset Col)) ∧
        (colAt r s l ∉ ({cOff, cCand, cVmove} : Finset Col) →
          colAt r t l ∉ ({cOff, cCand, cVmove} : Finset Col))) := by
  intro t ht
  have _ := hij
  have _ := hy
  have hG : ∀ u ≤ t, G inst r (inst.start i 1) a b u := by
    intro u hu
    rcases (cert_s1 k inst hk hinj hfat r d hadm _ a b ⟨htop, hab, ha, hb, hend⟩ u).2.2 with
      h | ⟨x, y, t₀, -, h0, -, hA⟩
    · exact h.1
    · exact absurd (readyS1_of_readyW r x y t₀ (hA t₀ le_rfl h0).1) (ht t₀ (by omega))
  have hEnd : ∀ u ≤ t, ∀ c, (c = a ∨ c = b) → EndCol (colAt r u c) := by
    intro u hu c hc
    rcases (hG u hu c).2 hc with ⟨h | h, -⟩ | ⟨h, -⟩ | ⟨h | h | h, -⟩ <;> unfold EndCol <;> simp [h]
  have hcls : ∀ u ≤ t, ∀ l, colAt r u l = cMid ∨ EndCol (colAt r u l) := by
    intro u hu l
    by_cases hl : l = a ∨ l = b
    · exact Or.inr (hEnd u hu l hl)
    · push Not at hl
      rcases ((hG u hu l).1 hl.1 hl.2).1 with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
  refine ⟨fun l hla hlb => ?_, fun c hc => ?_, fun s l hst _ => ?_⟩
  · have h := (hG t le_rfl l).1 hla hlb
    exact ⟨h.1, h.2.1⟩
  · rcases hEnd t le_rfl c hc with h | h | h | h | h | h <;> rw [h] <;> decide
  · show ClassMono (colAt r s l) (colAt r t l)
    induction t, hst using Nat.le_induction with
    | base => exact ⟨id, id, id⟩
    | succ v hv ih =>
      have h1 := ih (fun u hu => ht u (by omega)) (fun u hu => hG u (by omega))
        (fun u hu => hEnd u (by omega)) (fun u hu => hcls u (by omega))
      have h2 : ClassMono (colAt r v l) (colAt r (v + 1) l) := by
        by_cases hne : colAt r (v + 1) l = colAt r v l
        · rw [hne]; exact ⟨id, id, id⟩
        · obtain ⟨m, -, -, -, hm, σ, -, hnew⟩ := EntryLook.entry_look inst r d hadm v l hne
          rw [hnew, hm]
          exact class_rule _ _ _ (hcls v (by omega) l)
      exact ⟨fun x => h2.1 (h1.1 x), fun x => h2.2.1 (h1.2.1 x), fun x => h2.2.2 (h1.2.2 x)⟩

/-! ## (3) The arranged invariant at any ready time, and the sight of an `align1` robot -/

section

variable {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}

/-- The arranged invariant is symmetric in the two pivots. -/
theorem arr_swap {x y : Fin k} {s₀ u : ℕ} (hL : lpY r y s₀ = lpY r x s₀) (h : ArrInv r x y s₀ u) :
    ArrInv r y x s₀ u := by
  have hc : cxAt r y x u = cxAt r x y u := by unfold cxAt; ring
  have hr : radAt r y x u = radAt r x y u := by unfold radAt; rw [abs_sub_comm]
  have hD : DodgeLow r y x s₀ u = DodgeLow r x y s₀ u := by
    funext z; unfold DodgeLow; rw [hc, hr, hL]
  obtain ⟨h0, hP, hR, hG, hE, hS, hK⟩ := h
  refine ⟨h0, ?_, ?_, ?_, ?_, hS, hK⟩
  · obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hP
    refine ⟨p2, p1, by rw [hL]; exact p4, by rw [hL]; exact p3, ?_, by rw [abs_sub_comm]; exact p6,
      by rw [hL]; exact p8, by rw [hL]; exact p7⟩
    have e : (r.posAt u y 0 - r.posAt u x 0) * (r.posAt s₀ y 0 - r.posAt s₀ x 0) =
      (r.posAt u x 0 - r.posAt u y 0) * (r.posAt s₀ x 0 - r.posAt s₀ y 0) := by ring
    rw [e]; exact p5
  · obtain ⟨p1, p2, p3, p4⟩ := hR
    unfold RestPart
    rw [hc, hr, hL]
    exact ⟨fun l h1 h2 => p1 l h2 h1, p2, p3, fun h1 h2 => p4 h2 h1⟩
  · obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hG
    unfold DodgePart
    rw [hD, hc, hr, hL]
    exact ⟨fun l hl => (p1 l hl).imp id (fun q => ⟨q.1, q.2.imp id Or.symm⟩), p2, p3, p4, p5, p6, p7,
      fun hl => (p8 hl).symm⟩
  · unfold ExpPart
    rw [hL]
    intro hx
    obtain ⟨c, R, e, h7, he, hp, hv, h2, hm, ho⟩ := hE hx.symm
    refine ⟨c, R, -e, h7, ?_, fun p q ep hpq => hp p q ep ?_, hv, fun h3 => h2 ?_,
      fun l hl => ?_, ho⟩
    · rcases he with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg _)
    · rcases hpq with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
      · exact Or.inr ⟨a1, a2, a3⟩
      · exact Or.inl ⟨a1, a2, by rw [a3, neg_neg]⟩
    · rw [neg_neg] at h3
      rcases h3 with h3 | h3 | h3 | h3
      · exact Or.inr (Or.inl h3)
      · exact Or.inl h3
      · exact Or.inr (Or.inr (Or.inr h3))
      · exact Or.inr (Or.inr (Or.inl h3))
    · obtain ⟨q1, q2, q3⟩ := hm l hl
      exact ⟨q2, q1, q3⟩

/-- The arranged invariant anchored at `s₀` gives the one anchored at a later ready time `t₀`. -/
theorem arr_shift (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) {a b : Fin k}
    {s₀ t₀ u : ℕ} (h0 : s₀ ≤ t₀) (hu : t₀ ≤ u) (hR : PhaseCertificate.ReadyW r a b t₀)
    (hA0 : ArrInv r a b s₀ t₀) (h : ArrInv r a b s₀ u) : ArrInv r a b t₀ u := by
  have hL : lpY r a t₀ = lpY r a s₀ := hA0.2.1.2.2.1
  have hD : DodgeLow r a b t₀ u = DodgeLow r a b s₀ u := by
    funext z; unfold DodgeLow; rw [hL]
  have hOS : OffStill r t₀ u := by
    clear h hD
    induction u, hu using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ v hv ih => exact offStill_step inst r d hadm t₀ v hv ih
  obtain ⟨-, hP, hRe, hG, hE, -, hK⟩ := h
  refine ⟨hu, ?_, ?_, ?_, ?_, snap_since r t₀ u hu, fun s i hs => hK s i (by omega)⟩
  · obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hP
    have q5 := hA0.2.1.2.2.2.2.1
    unfold PivPart
    rw [hL]
    refine ⟨p1, p2, p3, p4, ?_, p6, p7, p8⟩
    by_contra hn
    have h1 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn)
      (mul_self_nonneg (r.posAt s₀ a 0 - r.posAt s₀ b 0))
    have h2 := mul_pos p5 q5
    linarith only [h1, h2, show
      (r.posAt u a 0 - r.posAt u b 0) * (r.posAt s₀ a 0 - r.posAt s₀ b 0) *
        ((r.posAt t₀ a 0 - r.posAt t₀ b 0) * (r.posAt s₀ a 0 - r.posAt s₀ b 0)) =
      (r.posAt u a 0 - r.posAt u b 0) * (r.posAt t₀ a 0 - r.posAt t₀ b 0) *
        ((r.posAt s₀ a 0 - r.posAt s₀ b 0) * (r.posAt s₀ a 0 - r.posAt s₀ b 0)) by ring]
  · unfold RestPart; rw [hL]; exact hRe
  · unfold DodgePart; rw [hD, hL]; exact hG
  · intro hx
    obtain ⟨c, R, e, h7, he, hp, hv, h2, hm, ho⟩ := hE hx
    rw [hL]
    refine ⟨c, R, e, h7, he, hp, hv, h2, hm, fun l hl hh => ⟨(ho l hl hh).1, fun hs => ?_⟩⟩
    exfalso
    have hc := hs t₀ le_rfl hu
    have hne : colAt r t₀ l ≠ cPivot := by rcases hc with h | h <;> rw [h] <;> decide
    have h8 := (hR.1.2.2.2.2 l (fun e => hne (e ▸ hR.1.2.1)) (fun e => hne (e ▸ hR.1.2.2.1))).2
    rw [hOS l hs, ← hL] at hh
    unfold lpY at hh
    linarith

/-- The certificate at a time after some ready time `t₀`: the first ready time `s₀ ≤ t₀` and the
clauses on `[s₀, u]`, for the two robots that show `pivot` at `t₀`, in some order. -/
theorem post_cert (hk : 3 ≤ k) (hinj : Function.Injective inst.start)
    (hfat : FatConfig inst.start) (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    {a b : Fin k} {t₀ u : ℕ} (hR : PhaseCertificate.ReadyW r a b t₀) (hu : t₀ ≤ u) :
    ∃ x y s₀, ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) ∧ s₀ ≤ t₀ ∧ (∀ s, Inv r s) ∧
      Entrants r {x, y} u ∧ (∀ s, s₀ ≤ s → s ≤ u → Win r x y s₀ s) ∧
      ∀ s, s₀ ≤ s → s ≤ u → ArrInvW r x y s₀ s := by
  obtain ⟨a', b', Pre, -, hC⟩ := cert_run k inst hk hinj hfat r d hadm
  have hT : ReadyS1 r t₀ := ⟨a, b, hR.1⟩
  obtain ⟨x, y, s₀, hxy, -, ⟨hfst, hW⟩, hA⟩ := phaseQ_post (hC u).2 ⟨t₀, hu, hT⟩
  have hEnt : Entrants r {x, y} u := by rw [hxy]; exact (hC u).2.1
  have hm : ∀ l, colAt r t₀ l = cPivot → l = x ∨ l = y := by
    intro l hl
    by_contra hn
    exact hEnt t₀ hu l (by simpa using hn) (by rw [hl]; decide)
  refine ⟨x, y, s₀, ?_, ?_, fun s => (hC s).1, hEnt, hW, hA⟩
  · have hab := hR.1.1
    rcases hm a hR.1.2.1 with h1 | h1 <;> rcases hm b hR.1.2.2.1 with h2 | h2
    · exact absurd (h1.trans h2.symm) hab
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hab
  · by_contra h
    exact hfst t₀ (by omega) hT

/-- A robot showing a waiting colour showed one at every earlier time. -/
theorem wait_back (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) {s v : ℕ}
    (hsv : s ≤ v) (w : Fin k) (h : colAt r v w ∈ waitingCol) : colAt r s w ∈ waitingCol := by
  induction v, hsv using Nat.le_induction with
  | base => exact h
  | succ v _ ih =>
    apply ih
    by_cases hne : colAt r (v + 1) w = colAt r v w
    · rwa [← hne]
    · obtain ⟨m, -, -, -, hm, σ, -, hnew⟩ := EntryLook.entry_look inst r d hadm v w hne
      rw [hnew, gRule_eq] at h
      rw [← hm]
      exact PrefreeSel.src_wait _ _ _ h

/-- The last executed selection before `n`. -/
theorem last_sel {w : Fin k} {s₀ : ℕ} (n : ℕ) (h : ∃ v, s₀ ≤ v ∧ v < n ∧ SelExec r w v) :
    ∃ v, SelRecE r s₀ n w v := by
  induction n with
  | zero => obtain ⟨v, -, h, -⟩ := h; omega
  | succ n ih =>
    obtain ⟨v, h1, h2, h3⟩ := h
    by_cases hn : SelExec r w n
    · exact ⟨n, by omega, by omega, hn, fun v' h h' => by omega⟩
    · have hvn : v ≠ n := by rintro rfl; exact hn h3
      obtain ⟨v', g1, g2, g3, g4⟩ := ih ⟨v, h1, by omega, h3⟩
      refine ⟨v', g1, by omega, g3, fun z hz hz' => ?_⟩
      by_cases hzn : z = n
      · rw [hzn]; exact hn
      · exact g4 z hz (by omega)

/-- **An executed selection** of `w` at `v`: `w` is still at its height of the first ready time, and at
the selecting *Look* `m` no waiting robot was higher. -/
theorem sel_at (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) {x y : Fin k}
    {s₀ T : ℕ} (hinv : ∀ s, Inv r s) (hEnt : Entrants r {x, y} T)
    (hW : ∀ s, s₀ ≤ s → s ≤ T → Win r x y s₀ s) (hA : ∀ s, s₀ ≤ s → s ≤ T → ArrInvW r x y s₀ s)
    {w : Fin k} {v : ℕ} (h0 : s₀ ≤ v) (hv : v < T) (hE : SelExec r w v) :
    r.posAt v w 1 = r.posAt s₀ w 1 ∧ ∃ m, s₀ ≤ m ∧ m < v ∧
      ∀ z, colAt r m z ∈ waitingCol → r.posAt m z 1 ≤ r.posAt v w 1 := by
  obtain ⟨hev, hom, hal⟩ := hE
  obtain ⟨a', cf, hph⟩ : ∃ a' cf, (r.state v).phase w = .looked a' cf := by
    rcases si_cases (r.state v) (r.adv v) (r.ev v) w (r.state (v + 1)) rfl with
      ⟨h1, -⟩ | ⟨he, -⟩ | ⟨-, a', cf, hph, -⟩ | ⟨_, _, he, -⟩ | ⟨_, he, -⟩
    · exfalso
      have h2 : colAt r (v + 1) w = colAt r v w := congrArg (fun x => x.1.2) h1
      rw [h2] at hal
      rcases hom with h | h <;> rw [h] at hal <;> exact absurd hal (by decide)
    · rw [hev] at he; cases he
    · exact ⟨a', cf, hph⟩
    all_goals rw [hev] at he; cases he
  obtain ⟨-, σ, hσ, hcol, -⟩ := Bridge.compute_gRule inst r d hadm v w a' cf hev hph
  have hout : (gRule σ (cf w).1 (cf w).2 (gviewF cf w)).1 = cAlign1 ∨
      (gRule σ (cf w).1 (cf w).2 (gviewF cf w)).1 = cAlign1o := by
    rw [← hcol]; exact hal
  obtain ⟨m, hm0, hmv, -, -, hcf, -, -, hS⟩ := (hW v h0 hv.le).2.2.2.2.2.1.2 w a' cf hph hom
    ⟨σ, hσ, by rcases hout with h | h <;> rw [h] <;> decide⟩
  have hpos := (hS ⟨σ, hσ, by rcases hout with h | h <;> rw [h] <;> decide⟩).1
  have hcm : colAt r m w = colAt r v w := by
    have h1 : cf w = ((r.state v).conf w).1 := (si_looked r v w a' cf hph).2
    rw [hcf] at h1
    exact congrArg Prod.snd h1
  have homm : colAt r m w = cOff ∨ colAt r m w = cMid := by rw [hcm]; exact hom
  have hEm : ∀ l, colAt r m l ∈ pivFam → l = x ∨ l = y := by
    intro l hl
    by_contra hn
    exact hEnt m (by omega) l (by simpa using hn) (Finset.mem_union_right _ hl)
  have hAm := hA m hm0 (by omega)
  obtain ⟨hI, hF, -, -, hNB⟩ := PrefreeWindow.al_window_inv inst r d hadm x y s₀ T hA hW
    (fun s _ => hinv s) hEnt m hm0 (by omega)
  obtain ⟨⟨q, hq, -⟩, -⟩ := id hI
  have hout' : (gRule σ (r.posAt m w) (colAt r m w) (viewAt r m w)).1 = cAlign1 ∨
      (gRule σ (r.posAt m w) (colAt r m w) (viewAt r m w)).1 = cAlign1o := by
    rw [hcf] at hout; exact hout
  obtain ⟨e, S⟩ := PrefreeWindow.selF hAm (hW m hm0 (by omega)) (hinv m) hEm hF hI hNB w homm _ _
    ⟨σ, hσ, rfl, rfl⟩ hout'
  have hN := PrefreeStep.sel_never hm0 hAm homm (fun h => (hq w h).2) S
  have hst : r.posAt m w = r.posAt s₀ w := (hW m hm0 (by omega)).2.2.2.2.2.2.2.2.1 w hN
  exact ⟨by rw [hpos, hst], m, hm0, hmv, fun z hz => by rw [hpos]; exact S.top z hz⟩

/-- **No waiting robot is higher than an idle `align1` robot.** -/
theorem wait_le (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) {x y : Fin k}
    {s₀ T : ℕ} (hT : s₀ ≤ T) (hinv : ∀ s, Inv r s) (hEnt : Entrants r {x, y} T)
    (hW : ∀ s, s₀ ≤ s → s ≤ T → Win r x y s₀ s) (hA : ∀ s, s₀ ≤ s → s ≤ T → ArrInvW r x y s₀ s)
    {l w : Fin k} (hl : colAt r T l = cAlign1 ∨ colAt r T l = cAlign1o)
    (hidle : (r.state T).phase l = .idle) (hw : colAt r T w ∈ waitingCol) :
    r.posAt T w 1 ≤ r.posAt T l 1 := by
  have hlw : colAt r T l ∈ waitingCol := by rcases hl with h | h <;> rw [h] <;> decide
  obtain ⟨c1, c2, -, c4⟩ := win_selHist (hW T hT le_rfl)
  obtain ⟨v, hv⟩ := c2 l (hl.imp id Or.inl)
  have hpl := (c1 l v hlw hv).2.2.2 (Or.inl (fun z hz => by rw [hidle] at hz; cases hz))
  by_cases hwl : w = l
  · rw [hwl]
  by_cases hr : ∃ v', SelRecE r s₀ T w v'
  · obtain ⟨v', hv'⟩ := hr
    have h1 := (c1 w v' hw hv').2.1
    have h2 := (sel_at d hadm hinv hEnt hW hA hv'.1 hv'.2.1 hv'.2.2.1).1
    obtain ⟨-, m, hm0, hmv, htop⟩ := sel_at d hadm hinv hEnt hW hA hv.1 hv.2.1 hv.2.2.1
    have hmT : m ≤ T := by have := hv.2.1; omega
    have hwm := wait_back d hadm hmT w hw
    have h3 := htop w hwm
    have h4 : r.posAt s₀ w 1 ≤ r.posAt m w 1 := by
      by_cases hN : ∀ s, s₀ ≤ s → s ≤ m → colAt r s w = cOff ∨ colAt r s w = cMid
      · rw [(hW m hm0 hmT).2.2.2.2.2.2.2.2.1 w hN]
      · push Not at hN
        obtain ⟨s, hs0, hsm, hn1, hn2⟩ := hN
        have hws := wait_back d hadm hsm w hwm
        have hcs : colAt r s w = cAlign1 ∨ colAt r s w = cAlign1o ∨ colAt r s w = cAlign2 := by
          simp only [waitingCol, Finset.mem_insert, Finset.mem_singleton] at hws
          tauto
        obtain ⟨p, hp⟩ := (win_selHist (hW s hs0 (by omega))).2.1 w hcs
        obtain ⟨p', hp'⟩ := last_sel m ⟨p, hp.1, by have := hp.2.1; omega, hp.2.2.1⟩
        have g1 := ((win_selHist (hW m hm0 hmT)).1 w p' hwm hp').1
        have g2 := (sel_at d hadm hinv hEnt hW hA hp'.1 (by have := hp'.2.1; omega) hp'.2.2.1).1
        rw [← g2]; exact g1
    linarith
  · have h1 := c4 w l hwl hw (fun v' h => hr ⟨v', h⟩) hlw _ (Or.inl ⟨v, hv, rfl⟩)
    linarith

/-- Boundary sight is symmetric. -/
theorem sees_symm {n : ℕ} {c : Fin n → P} {i j : Fin n} (h : SeesFatBoundary c i j) :
    SeesFatBoundary c j i := by
  obtain ⟨p, hp, q, hq, h⟩ := h
  exact ⟨q, hq, p, hp, fun l h1 h2 => by rw [segment_symm]; exact h l h2 h1⟩

end

/-- **The arranged invariant at every ready time** ([Bhagat2024Fat] §3.4-3.5): the statement of
`ExpandPlacingAlignSees.epas_arrInv`, from the certificate. -/
theorem arrInv_cert
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : PhaseCertificate.ReadyW r a b t₀) :
    ∀ u, t₀ ≤ u → ArrInv r a b t₀ u := by
  intro u hu
  have _ := hU
  obtain ⟨x, y, s₀, hxy, h0, -, -, -, hA⟩ := post_cert hk hinj hfat d hadm hR hu
  have key : ∀ s, s₀ ≤ s → s ≤ u → ArrInv r a b s₀ s := by
    intro s h1 h2
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hA s h1 h2).2
    · exact arr_swap (hA s h1 h2).1.1.2.2.2.1.symm (hA s h1 h2).2
  exact arr_shift d hadm h0 hu hR (key t₀ h0 hu) (key u (by omega) le_rfl)

/-- **An idle `align1` robot sees both pivots** ([Bhagat2024Fat] §3.4): the statement of
`ExpandPlacingAlignSees.align1_sees_pivs`, from the certificate. -/
theorem align1_sees_pivs_cert
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : PhaseCertificate.ReadyW r a b t₀)
    (hSym :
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
        radAt r a b u = min (e₀ * (r.posAt u a 0 - cx0)) ((-e₀) * (r.posAt u b 0 - cx0))))
    (u : ℕ) (hu : t₀ ≤ u)
    (ha : colAt r u a = cPivot ∨ colAt r u a = cPrefree ∨ colAt r u a = cFree)
    (hb : colAt r u b = cPivot ∨ colAt r u b = cPrefree ∨ colAt r u b = cFree)
    (hnomv : ∀ j, colAt r u j ∉ ({cMv1, cMv2, cMv3, cMv4, cEmove} : Finset Col))
    (l : Fin k) (hl : colAt r u l = cAlign1 ∨ colAt r u l = cAlign1o) (hidle : (r.state u).phase l = .idle) :
    SeesFatBoundary (r.posAt u) l a ∧ SeesFatBoundary (r.posAt u) l b := by
  have _ := hSym
  have _ := ha
  have _ := hb
  have hAr := arrInv_cert k inst hk hinj hfat r d hadm a b hU t₀ hR u hu
  obtain ⟨x, y, s₀, -, h0, hinv, hEnt, hW, hA⟩ := post_cert hk hinj hfat d hadm hR hu
  obtain ⟨-, ⟨-, -, hya, hyb, -⟩, ⟨hrf, -, hvh, -⟩, ⟨-, hal, -⟩, -⟩ := hAr
  have hly : r.posAt u l 1 + 5 < lpY r a t₀ := (hal l (hl.imp id Or.inr)).1
  have hsplit : ∀ c : Col, c ∈ restFam → c ∉ ({cMv1, cMv2, cMv3, cMv4, cEmove} : Finset Col) →
      c = cVertex ∨ c ∈ waitingCol := by decide
  have hband : ∀ j, lpY r a t₀ ≤ r.posAt u j 1 ∨ r.posAt u j 1 ≤ r.posAt u l 1 := by
    intro j
    by_cases hja : j = a
    · rw [hja]; exact Or.inl hya.ge
    by_cases hjb : j = b
    · rw [hjb]; exact Or.inl hyb.ge
    rcases hsplit _ (hrf j hja hjb) (hnomv j) with h | h
    · exact Or.inl (hvh j (by rw [h]; decide))
    · exact Or.inr (wait_le d hadm (h0.trans hu) hinv hEnt hW hA hl hidle h)
  have hsee : ∀ p, r.posAt u p 1 = lpY r a t₀ → SeesFatBoundary (r.posAt u) l p := fun p hp =>
    sees_symm (PrefreeInv.top_sees (r.posAt u) (sep_of_inv r u (hinv u)) p l (lpY r a t₀) 0 hp
      (by linarith) (fun j _ _ => (hband j).imp id Or.inl))
  exact ⟨hsee a hya, hsee b hyb⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertConsumers
