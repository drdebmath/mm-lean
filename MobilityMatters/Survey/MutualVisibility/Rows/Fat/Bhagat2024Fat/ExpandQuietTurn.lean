module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Arranged
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PlaceHBlockDesign

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): from a quiet configuration a pivot turns `expansion` within 4 epochs (S4)

Piece of hub task #3504 (`ExpandQuiet.expand_quiet`, [Bhagat2024Fat] §3.5, Lemmas 3.10-3.14,
pp. 92-93).  `expand_quiet` (20 epochs) is proved from two stages: `ExpandQuietTurn.turn_step`
(4 epochs) and `ExpandQuietGrow.grow_step` (16 epochs).  `turn_step`: at `t` both pivots show
`pivot` or `prefree`, no robot shows a colour of `movingS`, FreeSpaceChecking fails on both sides and
some robot is not placed; within 4 epochs one more robot is placed, or `FreeAt` holds, or a pivot
shows `expansion`, `pivot expand moving` or `expanded`.

Proof, from the phase certificate (`PhaseCertLiveEpoch.live_cert`).  Suppose none of the outcomes
occurs.  A dodging robot, a robot on its way in the alignment process and a `free` pivot each imply
free space on some side at the same time (`free_of_active`), so none of them exists in the window
(this covers stale snapshots taken before `t`), and every time of the window is quiet.  A *Look* of a
pivot at such a time turns `pivot` into `expansion` (`pivotRule`, branch 4) and `prefree` into
`pivot` (`prefreeRule`, deviation (xii)) (`look_locked`).  Hence after one epoch a pivot shows
`pivot`, and in the second epoch it turns `expansion` (`turn_cert`): 2 of the 4 epochs are used.
The hypotheses `hU`, `hnf` and `hq` are not needed.  The import closure is over 60 files, as is
that of `Arranged`, which the statement imports.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.10 (the pivots start an expansion) | `turn_step` | PROVED |
| [Bhagat2024Fat] §3.4, §3.7 (an active robot has free space) | `free_of_active` | PROVED |
| [Bhagat2024Fat] Lemma 3.10 (one *Look* of a pivot) | `look_locked` | PROVED |
| [Bhagat2024Fat] Lemma 3.10 (two epochs) | `turn_cert` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ExpandQuietTurn

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Arranged

open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrStepExpND
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeInv
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeGeo
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeSel
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeStep
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeWindow
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLiveEpoch
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PlaceHBlockDesign in
/-- **A dodging robot, a robot on its way in the alignment process, or a `free` pivot has free space**
on some side of `S(t)`, at the same time ([Bhagat2024Fat] §3.4, §3.7).  Dodging: `DodgeExcl`;
aligning: the invariant `AlInv` (`KA.low`, or `KB.fr` with `FreeInv`); `free` pivot: `FreeInv`. -/
theorem free_of_active {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {T t : ℕ} (h : Cert r x y T)
    (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t)
    (ha : (∃ l, colAt r t l ∈ mvFam) ∨ (∃ l, Fl r t l) ∨ ∃ p, (p = x ∨ p = y) ∧ colAt r t p = cFree) :
    FreeAt r t := by
  have hfs : ∀ e : ℝ, (e = 1 ∨ e = -1) → ∀ p, (p = x ∨ p = y) → colAt r t p = cFree →
      0 < e * (r.posAt t p 0 - cxAt r x y t) → Low r x y T t e := by
    intro e he p hp hc hpe v hv hve
    refine ((h.free hadm ht) p hp (Or.inl hc)).2.2 v hv ?_
    have hm := mul_pos hve hpe
    have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
    calc (0 : ℝ) < e * (r.posAt t v 0 - cxAt r x y t) * (e * (r.posAt t p 0 - cxAt r x y t)) := hm
      _ = (e * e) * ((r.posAt t v 0 - cxAt r x y t) * (r.posAt t p 0 - cxAt r x y t)) := by ring
      _ = _ := by rw [he2, one_mul]
  refine (freeV_iff h ht).2 ?_
  rcases ha with ⟨l, hl⟩ | ⟨l, hl⟩ | ⟨p, hp, hc⟩
  · obtain ⟨e, he, -, -, hlow⟩ := (h.W ht).2.2.2.1 l hl
    exact ⟨e, he, hlow⟩
  · obtain ⟨⟨q, hq, -⟩, -⟩ := (win4 h hadm ht).1
    rcases (hq l (act_iff.2 (Or.inl hl))).2 with K | K
    · exact ⟨_, K.he, K.low⟩
    · obtain ⟨e, he, p, hp, hc, hpe⟩ := K.fr
      exact ⟨e, he, hfs e he p hp hc hpe⟩
  · obtain ⟨-, e, he, hpe, -⟩ := q_own (h.A ht) (h.only t) hp (Or.inl rfl)
      (full_sight (r := r) (x := x) (y := y) (t := t)).toPSight
    exact ⟨e, he, hfs e he p hp hc hpe⟩

open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrStepExpND
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeInv
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeGeo
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeSel
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeStep
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeWindow
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLiveEpoch
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PlaceHBlockDesign in
/-- **A *Look* of a pivot at a quiet time without free space** ([Bhagat2024Fat] Lemma 3.10), some
robot not placed: `pivot` turns `expansion` (`pivotRule`, branch 4), `prefree` turns `pivot`. -/
theorem look_locked {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {x y : Fin k} {T t : ℕ} (h : Cert r x y T)
    (ht : T ≤ t) (hq : Quiet r x y t) (hnf : ¬ FreeAt r t) (hw : ∃ w, colAt r t w ∈ waitingCol)
    {p : Fin k} (hp : p = x ∨ p = y) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (colAt r t p = cPivot → (gRule σ (r.posAt t p) (colAt r t p) (viewAt r t p)).1 = cExpansion) ∧
      (colAt r t p = cPrefree → (gRule σ (r.posAt t p) (colAt r t p) (viewAt r t p)).1 = cPivot) := by
  have hA := h.A ht
  obtain ⟨hS, hTp⟩ := q_sight h ht hq p hp σ
  obtain ⟨hT, -, -, hpY, -⟩ := ov_two hA (h.only t) hσ hS.toPSight
  obtain ⟨hown, e, he, -, hsg⟩ := q_own hA (h.only t) hp hσ hS.toPSight
  obtain ⟨w, hw⟩ := hw
  obtain ⟨u0, hu0, humax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun m => colAt r t m ∈ waitingCol)) (fun m => r.posAt t m 1)
    ⟨w, by simp [hw]⟩
  have hu0w : colAt r t u0 ∈ waitingCol := (Finset.mem_filter.1 hu0).2
  have hlow : (flipX σ (r.posAt t u0), colAt r t u0) ∈ lowS (flipO σ (viewAt r t p)) := by
    refine Finset.mem_filter.2 ⟨hTp u0 hu0w (fun m hm => humax m (by simp [hm])), ?_⟩
    show flipX σ (r.posAt t u0) 1 < _
    rw [flip_apply1, hpY]; linarith [wait5 hA hu0w]
  have hF : ∀ s : ℝ, (s = 1 ∨ s = -1) → ¬ FreeS (flipO σ (viewAt r t p)) (σ * s) := fun s hs g =>
    hnf ((freeV_iff h ht).2 ⟨s, hs, (ov_free hA (h.W ht) (h.only t) hσ hs hS).1 g⟩)
  have hF' : ∀ s : ℝ, (s = 1 ∨ s = -1) → ¬ FreeS (flipO σ (viewAt r t p)) s := by
    intro s hs g
    refine hF (σ * s) (al_pm hσ hs) ?_
    rwa [← mul_assoc, sq_sigma hσ, one_mul]
  have hOk : ¬ FreeOk (flipX σ (r.posAt t p)) (flipO σ (viewAt r t p)) := fun g => by
    have g2 := g.2.1
    rw [hsg] at g2
    exact hF e he g2
  have hnm : NoMoving (flipO σ (viewAt r t p)) := by
    intro z hz
    obtain ⟨j, rfl⟩ := hS.sub z hz
    exact hq.1 j
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · show (bRule (flipX σ (r.posAt t p)) (colAt r t p) (flipO σ (viewAt r t p))).1 = _
    rw [hc]
    simp (config := {decide := true}) only [bRule, ite_true, ite_false]
    unfold pivotRule
    rw [ite_eq_right (fun g => hown g.2), ite_eq_right, ite_eq_right hOk,
      ite_eq_left ⟨hnm, hF' 1 (Or.inl rfl), hF' _ (Or.inr rfl)⟩]
    rintro (g | g)
    · exact g hT
    · rw [g] at hlow; exact absurd hlow (Finset.notMem_empty _)
  · show (bRule (flipX σ (r.posAt t p)) (colAt r t p) (flipO σ (viewAt r t p))).1 = _
    rw [hc]
    simp (config := {decide := true}) only [bRule, ite_true, ite_false]
    unfold prefreeRule
    rw [ite_eq_right (fun g => hOk g.2.2)]

open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrStepExpND
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeInv
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeGeo
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeSel
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeStep
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeWindow
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLiveEpoch
  MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PlaceHBlockDesign in
/-- **Two epochs without free space and without an expansion colour are impossible** while a robot is
not placed ([Bhagat2024Fat] Lemma 3.10), in the coordinates of the phase certificate. -/
theorem turn_cert {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {T t : ℕ} (h : Cert r x y T)
    (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t) {U : ℕ}
    (hep : r.EpochsOn d.crashedᶜ 2 t U) (hpl : ∀ v, t ≤ v → v ≤ U → placed r v < k - 2)
    (hnf : ∀ v, t ≤ v → v ≤ U → ¬ FreeAt r v) (hne : ∀ v, t ≤ v → v ≤ U → PF r x y v) : False := by
  obtain ⟨u1, e1, u2, e2, h2⟩ := hep
  have h2 : u2 ≤ U := h2
  have l1 := e1.1
  have l2 := e2.1
  have hquiet : ∀ v, t ≤ v → v ≤ U → Quiet r x y v := fun v g1 g2 =>
    (quiet_of h (ht.trans g1) (hne v g1 g2)
      (fun l hl => hnf v g1 g2 (free_of_active h hadm (ht.trans g1) (Or.inl ⟨l, hl⟩)))
      (fun l hl => hnf v g1 g2 (free_of_active h hadm (ht.trans g1) (Or.inr (Or.inl ⟨l, hl⟩))))).1
  have hcol : ∀ v, t ≤ v → v ≤ U → colAt r v x = cPivot ∨ colAt r v x = cPrefree := by
    intro v g1 g2
    rcases pf_or (h.pv (ht.trans g1) (Or.inl rfl)) with (g | g | g) | g
    · exact Or.inl g
    · exact Or.inr g
    · exact absurd (free_of_active h hadm (ht.trans g1) (Or.inr (Or.inr ⟨x, Or.inl rfl, g⟩)))
        (hnf v g1 g2)
    · exact absurd g (hne v g1 g2).1
  -- the *Compute* of a snapshot taken in the window
  have hout : ∀ m c, t ≤ m → m < c → c < U → r.ev c = .compute x → ∀ a',
      (r.state c).phase x = .looked a' (r.state m).seen →
      colAt r m x = cPrefree ∧ colAt r (c + 1) x = cPivot := by
    intro m c g1 g2 g3 g4 a' g5
    obtain ⟨σ, hσ, q1, -⟩ := compute_out hadm g4 g5
    have hqm := hquiet m g1 (by omega)
    obtain ⟨k1, k2⟩ := look_locked h (ht.trans g1) hqm (hnf m g1 (by omega))
      (wait_ex h (ht.trans g1) hqm (hpl m g1 (by omega))) (Or.inl rfl) hσ
    rcases hcol m g1 (by omega) with g | g
    · rw [k1 g] at q1
      exact absurd (by rw [q1]; decide) (hne (c + 1) (by omega) (by omega)).1
    · exact ⟨g, q1.trans (k2 g)⟩
  obtain ⟨m, c, m1, m2, m3, -, -, m5, m6⟩ := fresh_cycle hadm e1 x
  obtain ⟨-, hc1⟩ := hout m c m1 m2 (by omega) m5 _ m6
  obtain ⟨_, -, -, hmv⟩ := compute_out hadm m5 m6
  have hstay : ∀ v, c + 1 ≤ v → v ≤ U → colAt r v x = cPivot := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => intro _; exact hc1
    | succ v hv ih =>
      intro hvU
      by_cases hneq : colAt r (v + 1) x = colAt r v x
      · rw [hneq]; exact ih (by omega)
      obtain ⟨hev, a', cf, hph'⟩ := EntryLook.el_col (r.state v) (r.adv v) (r.ev v) x hneq
      obtain ⟨m', hm1, hm2, rfl⟩ := held_young (by omega) hmv hph'
      exact (hout m' v (by omega) hm2 (by omega) hev a' hph').2
  obtain ⟨m', c', n1, n2, n3, -, -, n5, n6⟩ := fresh_cycle hadm e2 x
  have g := (hout m' c' (by omega) n2 (by omega) n5 _ n6).1
  rw [hstay m' (by omega) (by omega)] at g
  exact absurd g (by decide)

/-- **A quiet configuration without free space starts an expansion within 4 epochs**
([Bhagat2024Fat] Lemma 3.10). -/
theorem turn_step
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : Arranged.ArrangedReady r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (hlt : placed r t < k - 2) (hnf : ¬ FreeAt r t)
    (hq : (colAt r t a = cPivot ∨ colAt r t a = cPrefree) ∧
      (colAt r t b = cPivot ∨ colAt r t b = cPrefree) ∧ ∀ l, colAt r t l ∉ movingS) :
    ∀ T, r.EpochsOn d.crashedᶜ 4 t T →
      ∃ t', t ≤ t' ∧ t' ≤ T ∧ (placed r t < placed r t' ∨ FreeAt r t' ∨
        colAt r t' a ∈ ({cExpansion, cPemove, cExpanded} : Finset Col) ∨
        colAt r t' b ∈ ({cExpansion, cPemove, cExpanded} : Finset Col)) := by
  intro U hep
  by_contra hno
  push Not at hno
  obtain ⟨x, y, T, hT, h, ho⟩ :=
    PhaseCertLiveEpoch.live_cert k inst hk hinj hfat r d hadm a b t₀ hR.1
  have h2 : ∃ u, r.EpochsOn d.crashedᶜ 2 t u ∧ r.EpochsOn d.crashedᶜ 2 u U :=
    PlaceHBlockDesign.ep_split (r := r) d.crashedᶜ 2 2 t U hep
  obtain ⟨u, e1, e2⟩ := h2
  have l2 := PlaceHBlockDesign.ep_le _ _ _ _ e2
  refine turn_cert h hadm (hT.trans ht) e1
    (fun v g1 g2 => lt_of_le_of_lt (hno v g1 (g2.trans l2)).1 hlt)
    (fun v g1 g2 => (hno v g1 (g2.trans l2)).2.1) (fun v g1 g2 => ?_)
  obtain ⟨-, -, ka, kb⟩ := hno v g1 (g2.trans l2)
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨ka, kb⟩, ⟨kb, ka⟩]

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ExpandQuietTurn
