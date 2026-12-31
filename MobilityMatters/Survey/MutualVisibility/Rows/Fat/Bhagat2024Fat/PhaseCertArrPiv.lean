module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Shared.DupSpRuleFix
public import MobilityMatters.Survey.MutualVisibility.Shared.DupSpGruleFix

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertArrPiv (piece of #3797)

[Bhagat2024Fat] §3.3–3.5, Lemma 3.1. Piece of #3797 (`arr_step : ArrStepObl r a b`, PhaseCertArrStep.lean). **To prove** `arr_piv`: on every admitted run from a legal start, for pivots x, y weakly ready at t₀ ≤ t (`ArrInvW r x y t₀ s` for every s ∈ [t₀, t]), `Inv` up to t+1 and the entrant clause `Entrants r {x, y} (t + 1)`, the pivot clauses `PivPart` holds at t + 1. Cases of the step: stale Looks (ReadyW clause (a): ready form, or quiet Compute via `pivot_quiet`/`select_quiet`), Compute, progress, arrive. Adapt `ArrangedStepPiv.step_piv_bounded` (proved, ArrangedStepPiv.lean:247; the helpers `ap_*` below are the proofs, and `ArrangedStepPiv`'s `sp_*` are thin applications of them, do not import that file): `ReadyAt → ReadyW` changes only the stale-Look branch (l. 293 uses ReadyAt clause (a)); the second disjunct of ReadyW clause (a) is a quiet Compute (target = own position, pivot colour kept), which keeps the pivot clauses directly. The bounded uniqueness `hU'` comes from `hent` (a robot outside {x,y} shows no colour of pivFam up to t+1). Import only PhaseCertificateCore (and Mathlib modules / small leaves), never PhaseCertificate, Safety, the Entrants*/Arranged* consumers or a sibling piece. Keep the stub statement exactly.

Proof (hub task #3807).  `arr_piv_core` is `ArrangedStepPiv.step_piv_bounded` with `hR : ReadyW`
instead of `ReadyAt`; the helpers `ap_*` have the statements of `ArrangedStepPiv.sp_*` (`ap_rule_fix`, `ap_no_hmove` apply the shared `DupSpRuleFix`; `ap_grule_fix`, `ap_rule_col`, `ap_grule_col` the shared `DupSpGruleFix`; the others, including `ap_seg`, `ap_rule_y` and `ap_grule_y`, are proved here) (that file
imports `PhaseCertificate`, which this piece must not import).  Only the colour step changes
(`ap_good`): a held snapshot taken after `t₀` sees pivot colours only on `L_p` (as before, with the
uniqueness `hU'` derived from `hent`); a snapshot held at `t₀` is either in the ready form of
`ReadyW` clause (a) (same view bound) or in its quiet form, where the output colour is `pivot`
directly.  Positions, targets, sides and gap are unchanged from `step_piv_bounded`.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.3–3.5, Lemma 3.1 | `arr_piv` | PROVED |
| (rule level) pivot colours keep the height, stay in `pivFam`, move only by `expRule` (as `sp_*`; `ap_rule_fix` applies `DupSpRuleFix`, `ap_rule_col` applies `DupSpGruleFix`) | `ap_rule_y`, `ap_rule_col`, `ap_stay_rule`, `ap_rule_fix` | PROVED |
| (run level) pending targets, targets at `t`, one step from a weak ready cut | `ap_pend`, `ap_tgt_cases`, `arr_piv_core` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrPiv

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- The pivot colours whose rule outputs never move the robot. The same set as `ArrangedStepPiv.stayFam`, kept as its own definition; the `sp_*` wrappers convert between the two definitionally. -/
def apStayFam : Finset Col := {cPivot, cPrefree, cFree, cExpansion, cExpanded}

/-- From a colour of `qFam`, an output colour of `apStayFam` keeps the robot at `p`. -/
theorem ap_stay_rule (p : P) (col : Col) (O : Finset (P × Col))
    (hc : col ∈ PhaseCertificate.qFam) (h : (bRule p col O).1 ∈ apStayFam) :
    (bRule p col O).2 = p := by
  have key : ∀ c : Col, c ∈ PhaseCertificate.qFam → c = cHmove ∨ c = cAmove ∨ c = cPivot ∨
      c = cPrefree ∨ c = cFree ∨ c = cExpansion ∨ c = cPemove ∨ c = cExpanded := by decide
  have hc' := key col hc
  rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide := true}) only [bRule, ite_true, ite_false] at h ⊢
  all_goals first
    | rfl
    | (exact absurd h (by decide))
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

/-- The same in global coordinates. -/
theorem ap_stay_grule {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col) (O : Finset (P × Col))
    (hc : col ∈ PhaseCertificate.qFam) (h : (gRule σ p col O).1 ∈ apStayFam) :
    (gRule σ p col O).2 = p := by
  unfold gRule at h ⊢
  rw [ap_stay_rule _ _ _ hc h]
  exact Bridge.fb_flip_flip hσ p

/-- The rules of `pivot`, `free`, `pivot moving` and `expanded` keep the robot at `p`. -/
theorem ap_rule_fix (p : P) (col : Col) (O : Finset (P × Col))
    (hc : col = cPivot ∨ col = cPrefree ∨ col = cFree ∨ col = cPemove ∨ col = cExpanded) :
    (bRule p col O).2 = p :=
  DupSpRuleFix.rule_fix p col O hc

/-- The same in global coordinates. -/
theorem ap_grule_fix {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col) (O : Finset (P × Col))
    (hc : col = cPivot ∨ col = cPrefree ∨ col = cFree ∨ col = cPemove ∨ col = cExpanded) :
    (gRule σ p col O).2 = p :=
  DupSpGruleFix.grule_fix hσ p col O hc

/-- The rule of a pivot colour keeps the height of the robot. -/
theorem ap_rule_y (p : P) (col : Col) (O : Finset (P × Col)) (hc : col ∈ pivFam) :
    (bRule p col O).2 1 = p 1 := by
  have key : ∀ c : Col, c ∈ pivFam → c = cPivot ∨ c = cPrefree ∨ c = cFree ∨ c = cExpansion ∨ c = cPemove ∨
      c = cExpanded := by decide
  have hc' := key col hc
  rcases hc' with h | h' | h | h | h | h
  · rw [ap_rule_fix p col O (Or.inl h)]
  · rw [ap_rule_fix p col O (Or.inr (Or.inl h'))]
  · rw [ap_rule_fix p col O (Or.inr (Or.inr (Or.inl h)))]
  · subst h
    simp (config := {decide := true}) only [bRule, ite_true, ite_false]
    unfold expRule
    split_ifs <;> rfl
  · rw [ap_rule_fix p col O (Or.inr (Or.inr (Or.inr (Or.inl h))))]
  · rw [ap_rule_fix p col O (Or.inr (Or.inr (Or.inr (Or.inr h))))]

/-- The same in global coordinates. -/
theorem ap_grule_y (σ : ℝ) (p : P) (col : Col) (O : Finset (P × Col)) (hc : col ∈ pivFam) :
    (gRule σ p col O).2 1 = p 1 := by
  show (bRule (flipX σ p) col (O.image (fun x => (flipX σ x.1, x.2)))).2 1 = p 1
  rw [ap_rule_y _ _ _ hc]
  rfl
/-- No seen pivot above the own point excludes the `horizontal move` branch of `pivotRule`. -/
theorem ap_no_hmove (p : P) (O : Finset (P × Col))
    (hO : ∀ x ∈ O, x.2 ∈ pivFam → x.1 1 ≤ p 1) : ¬ ((pivs O).card = 2 ∧ p 1 < pY O) :=
  DupSpRuleFix.no_hmove p O hO

/-- With no seen pivot above the own point, the rule of a pivot colour outputs a pivot colour. -/
theorem ap_rule_col (p : P) (col : Col) (O : Finset (P × Col)) (hc : col ∈ pivFam)
    (hO : ∀ x ∈ O, x.2 ∈ pivFam → x.1 1 ≤ p 1) : (bRule p col O).1 ∈ pivFam :=
  DupSpGruleFix.rule_col p col O hc hO

/-- The same in global coordinates. -/
theorem ap_grule_col (σ : ℝ) (p : P) (col : Col) (O : Finset (P × Col)) (hc : col ∈ pivFam)
    (hO : ∀ x ∈ O, x.2 ∈ pivFam → x.1 1 ≤ p 1) : (gRule σ p col O).1 ∈ pivFam :=
  DupSpGruleFix.grule_col σ p col O hc hO

/-- The coordinates of a point of a segment. -/
theorem ap_seg {x y z : P} (h : z ∈ segment ℝ x y) (i : Fin 2) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v = 1 ∧ z i = u * x i + v * y i := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := h
  exact ⟨u, v, hu, hv, huv, rfl⟩
/-- **Pending targets of a pivot after `t₀`**: a moving robot that showed `pivot` at `t₀`
(not moving away then) and shows a colour of `apStayFam` targets its own position. -/
theorem ap_pend {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t₀ : ℕ) (l : Fin k)
    (h0 : colAt r t₀ l = cPivot)
    (hm0 : ∀ y, (r.state t₀).phase l = .moving y → y = r.posAt t₀ l) :
    ∀ u, t₀ ≤ u → ∀ y : P, colAt r u l ∈ apStayFam → (r.state u).phase l = .moving y →
      y = r.posAt u l := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => intro y _ h; exact hm0 y h
  | succ t ht ih =>
    intro y hc hph
    have hq : colAt r t l ∈ PhaseCertificate.qFam :=
      PhaseCertificate.q_stay inst r d hadm t₀ l (by rw [h0]; decide) t ht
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
      exact ih y (hcc ▸ hc) (hp1 ▸ hph)
    · rw [hp1] at hph; cases hph
    · obtain ⟨hcf, σ, hσ, hcn, hpn⟩ := Bridge.compute_gRule inst r d hadm t l a cf he hph0
      have hpos : r.posAt (t + 1) l = r.posAt t l := hc1
      have hcl : (cf l).2 = colAt r t l := congrArg Prod.snd (si_looked r t l a cf hph0).2
      have hc' : (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ∈ apStayFam := by
        rw [← hcn]; exact hc
      rw [hpn] at hph
      cases hph
      rw [ap_stay_grule hσ _ _ _ (by rw [hcl]; exact hq) hc', hcf, hpos]
    · have hcc : colAt r (t + 1) l = colAt r t l := by
        by_contra hne
        rw [hcol hne] at he
        cases he
      rw [hp1] at hph
      cases hph
      have hy := ih y (hcc ▸ hc) hph0
      have hq : q ∈ segment ℝ (r.posAt t l) y := hon
      rw [← hy, segment_same] at hq
      have hpos : r.posAt (t + 1) l = q := hc1
      rw [hpos, Set.mem_singleton_iff.1 hq]
    · rw [hp1] at hph; cases hph

/-- **The target of a pivot at `u ≥ t₀`**: its position, unless it shows `expansion` or is a
moving `pivot moving` robot. -/
theorem ap_tgt_cases {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t₀ : ℕ) (l : Fin k)
    (h0 : colAt r t₀ l = cPivot)
    (hm0 : ∀ y, (r.state t₀).phase l = .moving y → y = r.posAt t₀ l)
    (u : ℕ) (hu : t₀ ≤ u) (hcp : colAt r u l ∈ pivFam) :
    tgt r u l = r.posAt u l ∨ colAt r u l = cExpansion ∨
      (colAt r u l = cPemove ∧ ∃ y : P, (r.state u).phase l = .moving y) := by
  by_cases hE : colAt r u l = cExpansion
  · exact Or.inr (Or.inl hE)
  cases hph : (r.state u).phase l with
  | idle => left; simp [tgt, hph]
  | moving y =>
    by_cases hP : colAt r u l = cPemove
    · exact Or.inr (Or.inr ⟨hP, y, rfl⟩)
    · left
      have key : ∀ c : Col, c ∈ pivFam → ¬ c = cExpansion → ¬ c = cPemove → c ∈ apStayFam := by
        decide
      have hs : colAt r u l ∈ apStayFam := key _ hcp hE hP
      simpa [tgt, hph] using ap_pend inst r d hadm t₀ l h0 hm0 u hu y hs hph
  | looked a cf =>
    left
    obtain ⟨hp, hcol, σ, hσ, ht⟩ := tgt_looked inst r d hadm u l a cf hph
    have hfix : (cf l).2 = cPivot ∨ (cf l).2 = cPrefree ∨ (cf l).2 = cFree ∨ (cf l).2 = cPemove ∨
        (cf l).2 = cExpanded := by
      have key : ∀ c : Col, c ∈ pivFam → ¬ c = cExpansion →
          c = cPivot ∨ c = cPrefree ∨ c = cFree ∨ c = cPemove ∨ c = cExpanded := by decide
      rw [hcol]; exact key _ hcp hE
    rw [ht, ap_grule_fix hσ _ _ _ hfix, hp]

/-- **The pivot clauses are kept by one step from a weak ready cut** (`step_piv_bounded` with
`ReadyW` in place of `ReadyAt`). -/
theorem arr_piv_core {k : ℕ} (inst : PlaneInstance k)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k)
    (t₀ : ℕ) (hR : ReadyW r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInv r a b t₀ s)
    (hU' : ∀ s ≤ t + 1, ∀ l, colAt r s l ∈ pivFam → l = a ∨ l = b) :
    PivPart r a b t₀ (t + 1) := by
  obtain ⟨-, hP, -, -, hE, hS, -⟩ := hH t ht le_rfl
  obtain ⟨hca, hcb, hya, hyb, hside, hgap, hta, htb⟩ := hP
  have h0 : ∀ p, (p = a ∨ p = b) → colAt r t₀ p = cPivot := by
    intro p hp; rcases hp with rfl | rfl
    exacts [hR.1.2.1, hR.1.2.2.1]
  have hm0 : ∀ p, (p = a ∨ p = b) → ∀ y, (r.state t₀).phase p = .moving y →
      y = r.posAt t₀ p := fun p hp => hR.2.2.2 p hp
  have hcp : ∀ p, (p = a ∨ p = b) → colAt r t p ∈ pivFam := by
    intro p hp; rcases hp with rfl | rfl
    exacts [hca, hcb]
  have hpy : ∀ p, (p = a ∨ p = b) → r.posAt t p 1 = lpY r a t₀ := by
    intro p hp; rcases hp with h | h <;> rw [h]
    exacts [hya, hyb]
  have htg : ∀ p, (p = a ∨ p = b) → tgt r t p 1 = lpY r a t₀ := by
    intro p hp; rcases hp with h | h <;> rw [h]
    exacts [hta, htb]
  have hseg : ∀ p, r.posAt (t + 1) p ∈ segment ℝ (r.posAt t p) (tgt r t p) :=
    fun p => si_pos_mem r t p
  -- the Compute of a pivot on its held snapshot outputs a pivot colour
  have hgood : ∀ p, (p = a ∨ p = b) → ∀ a' (cf : Fin k → P × Col),
      (r.state t).phase p = .looked a' cf → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).1 ∈ pivFam := by
    intro p hp a' cf hph σ hσ
    have hcl : (cf p).2 = colAt r t p := congrArg Prod.snd (si_looked r t p a' cf hph).2
    have hown : (cf p).1 1 = lpY r a t₀ := by
      rw [(si_looked r t p a' cf hph).2]; exact hpy p hp
    have hcp' : (cf p).2 ∈ pivFam := by rw [hcl]; exact hcp p hp
    rcases hS p a' cf hph with ⟨s, hs0, hst, -, -, hcf, -⟩ | ⟨hph0, -⟩
    · refine ap_grule_col σ _ _ _ hcp' ?_
      intro x hx hxc
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      rw [hown]
      subst hcf
      have hsj : colAt r s j ∈ pivFam := hxc
      have hPs : PivPart r a b t₀ s := (hH s hs0 (by omega)).2.1
      rcases hU' s (by omega) j hsj with h | h
      · rw [h]; exact hPs.2.2.1.le
      · rw [h]; exact hPs.2.2.2.1.le
    · rcases hR.2.2.1 p a' cf hph0 with ⟨-, -, hya0, hyb0, -, hoth⟩ | hq
      · refine ap_grule_col σ _ _ _ hcp' ?_
        intro x hx hxc
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
        rw [hown]
        by_cases hja : j = a
        · rw [hja]; exact hya0.le
        by_cases hjb : j = b
        · rw [hjb]; exact hyb0.le
        rcases hoth j hja hjb with h | h <;> rw [h] at hxc <;> exact absurd hxc (by decide)
      · rw [(hq σ hσ).2.1 hp]; decide
  -- colours at `t + 1`
  have hcolN : ∀ p, (p = a ∨ p = b) → colAt r (t + 1) p ∈ pivFam := by
    intro p hp
    by_cases hne : colAt r (t + 1) p = colAt r t p
    · rw [hne]; exact hcp p hp
    · obtain ⟨he, a', cf, hph⟩ := EntryLook.el_col (r.state t) (r.adv t) (r.ev t) p hne
      obtain ⟨-, σ, hσ, hcn, -⟩ := Bridge.compute_gRule inst r d hadm t p a' cf he hph
      show ((r.state (t + 1)).conf p).1.2 ∈ pivFam
      rw [hcn]
      exact hgood p hp a' cf hph σ hσ
  -- positions at `t + 1` on `L_p`
  have hYn : ∀ p, (p = a ∨ p = b) → r.posAt (t + 1) p 1 = lpY r a t₀ := by
    intro p hp
    obtain ⟨u, v, -, -, huv, hz⟩ := ap_seg (hseg p) 1
    rw [hz, hpy p hp, htg p hp]
    linear_combination (lpY r a t₀) * huv
  -- targets at `t + 1` on `L_p`
  have hTn : ∀ p, (p = a ∨ p = b) → tgt r (t + 1) p 1 = lpY r a t₀ := by
    intro p hp
    cases hph : (r.state (t + 1)).phase p with
    | idle =>
      have h1 : tgt r (t + 1) p = r.posAt (t + 1) p := by simp [tgt, hph]
      rw [h1]; exact hYn p hp
    | looked a' cf =>
      obtain ⟨hp1, hcol, σ, -, ht'⟩ := tgt_looked inst r d hadm (t + 1) p a' cf hph
      rw [ht', ap_grule_y σ _ _ _ (by rw [hcol]; exact hcolN p hp), hp1]
      exact hYn p hp
    | moving y =>
      have hty : tgt r (t + 1) p = y := by simp only [tgt, hph]; rfl
      rw [hty]
      rcases si_cases (r.state t) (r.adv t) (r.ev t) p (r.state (t + 1)) rfl with
        ⟨-, hp1⟩ | ⟨-, -, -, hp1⟩ | ⟨he, a', cf, hph0, -, -⟩ | ⟨y', q, -, hph0, -, -, hp1⟩ |
          ⟨y', -, -, -, hp1⟩
      · rw [hp1] at hph
        simpa [tgt, hph] using htg p hp
      · rw [hp1] at hph; cases hph
      · obtain ⟨hcf, σ, -, -, hpn⟩ := Bridge.compute_gRule inst r d hadm t p a' cf he hph0
        have hcl : (cf p).2 = colAt r t p := congrArg Prod.snd (si_looked r t p a' cf hph0).2
        rw [hpn] at hph
        cases hph
        rw [ap_grule_y σ _ _ _ (by rw [hcl]; exact hcp p hp), hcf]
        exact hpy p hp
      · rw [hp1] at hph
        cases hph
        simpa [tgt, hph0] using htg p hp
      · rw [hp1] at hph; cases hph
  -- targets at `t`
  have htc : ∀ p, (p = a ∨ p = b) → (tgt r t p = r.posAt t p ∨ colAt r t p = cExpansion ∨
      (colAt r t p = cPemove ∧ ∃ y : P, (r.state t).phase p = .moving y)) := fun p hp =>
    ap_tgt_cases inst r d hadm t₀ p (h0 p hp) (hm0 p hp) t ht (hcp p hp)
  -- sides and gap at `t + 1`
  have hSG : 0 < (r.posAt (t + 1) a 0 - r.posAt (t + 1) b 0) * (r.posAt t₀ a 0 - r.posAt t₀ b 0) ∧
      14 ≤ |r.posAt (t + 1) a 0 - r.posAt (t + 1) b 0| := by
    by_cases hEx : colAt r t a ∈ expFam ∨ colAt r t b ∈ expFam
    · obtain ⟨cx0, R0, e, hR0, he, hpp, -⟩ := hE hEx
      have hB : ∀ p q : Fin k, ∀ ep : ℝ, ((p = a ∧ q = b ∧ ep = e) ∨ (p = b ∧ q = a ∧ ep = -e)) →
          R0 ≤ ep * (r.posAt t p 0 - cx0) ∧ R0 ≤ ep * (r.posAt (t + 1) p 0 - cx0) := by
        intro p q ep hpq
        have hp : p = a ∨ p = b := by
          rcases hpq with ⟨h, -⟩ | ⟨h, -⟩
          exacts [Or.inl h, Or.inr h]
        have hep : ep = 1 ∨ ep = -1 := by
          rcases hpq with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] <;> rcases he with h' | h' <;>
            rw [h'] <;> norm_num
        obtain ⟨h1, h2, hX, hPm, -, -⟩ := hpp p q ep hpq
        have hT : R0 ≤ ep * (tgt r t p 0 - cx0) := by
          rcases htc p hp with h | h | ⟨h, y, hy⟩
          · rw [h]; exact h1
          · rcases (hX h).2 with h' | h'
            · rw [h']
            · rw [h']; linarith
          · have hty : tgt r t p = y := by simp only [tgt, hy]
            have hy' := (hPm h).1 y hy
            have hy0 : y 0 = cx0 + ep * (2 * R0) := by rw [hy']; rfl
            rw [hty, hy0]
            have h3 : ep * (cx0 + ep * (2 * R0) - cx0) = 2 * R0 := by
              rcases hep with h4 | h4 <;> rw [h4] <;> ring
            rw [h3]; linarith
        obtain ⟨u, v, hu, hv, huv, hz⟩ := ap_seg (hseg p) 0
        refine ⟨h1, ?_⟩
        have h5 : ep * (r.posAt (t + 1) p 0 - cx0) =
            u * (ep * (r.posAt t p 0 - cx0)) + v * (ep * (tgt r t p 0 - cx0)) := by
          rw [hz]; linear_combination (ep * cx0) * huv
        have e1 : R0 = u * R0 + v * R0 := by linear_combination (-R0) * huv
        rw [h5]
        linarith [mul_le_mul_of_nonneg_left h1 hu, mul_le_mul_of_nonneg_left hT hv]
      obtain ⟨ha1, ha3⟩ := hB a b e (Or.inl ⟨rfl, rfl, rfl⟩)
      obtain ⟨hb1, hb3⟩ := hB b a (-e) (Or.inr ⟨rfl, rfl, rfl⟩)
      rcases he with h | h <;> subst h
      · have hDt : 0 < r.posAt t a 0 - r.posAt t b 0 := by linarith
        have hD0 : 0 < r.posAt t₀ a 0 - r.posAt t₀ b 0 := by
          by_contra hc; push Not at hc; nlinarith
        refine ⟨mul_pos (by linarith) hD0, ?_⟩
        rw [abs_of_pos (by linarith)]; linarith
      · have hDt : r.posAt t a 0 - r.posAt t b 0 < 0 := by linarith
        have hD0 : r.posAt t₀ a 0 - r.posAt t₀ b 0 < 0 := by
          by_contra hc; push Not at hc; nlinarith
        refine ⟨mul_pos_of_neg_of_neg (by linarith) hD0, ?_⟩
        rw [abs_of_neg (by linarith)]; linarith
    · have hfix : ∀ p, (p = a ∨ p = b) → colAt r t p ∉ expFam →
          r.posAt (t + 1) p = r.posAt t p := by
        intro p hp hn
        have hT : tgt r t p = r.posAt t p := by
          rcases htc p hp with h | h | ⟨h, -⟩
          · exact h
          · exact (hn (by rw [h]; decide)).elim
          · exact (hn (by rw [h]; decide)).elim
        have h1 := hseg p
        rw [hT, segment_same] at h1
        exact h1
      rw [hfix a (Or.inl rfl) (fun h => hEx (Or.inl h)),
        hfix b (Or.inr rfl) (fun h => hEx (Or.inr h))]
      exact ⟨hside, hgap⟩
  exact ⟨hcolN a (Or.inl rfl), hcolN b (Or.inr rfl), hYn a (Or.inl rfl), hYn b (Or.inr rfl),
    hSG.1, hSG.2, hTn a (Or.inl rfl), hTn b (Or.inr rfl)⟩

/-- **#3797 piece**: the pivot clauses `PivPart` is kept by one step from a weak ready cut. -/
theorem arr_piv (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {x, y} (t + 1)) :
    PivPart r x y t₀ (t + 1) := by
  have _hk := hk
  have _hinj := hinj
  have _hfat := hfat
  have _hinv := hinv
  refine arr_piv_core inst r d hadm x y t₀ (hH t₀ le_rfl ht).1 t ht
    (fun s h1 h2 => (hH s h1 h2).2) ?_
  intro s hs l hl
  by_contra hne
  have hn : l ∉ ({x, y} : Finset (Fin k)) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hne
  exact hent s hs l hn (Finset.mem_union_right _ hl)

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrPiv
