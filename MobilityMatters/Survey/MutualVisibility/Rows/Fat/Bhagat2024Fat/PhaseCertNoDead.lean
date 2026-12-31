module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertNoDead (piece of #3721)

[Bhagat2024Fat] §3.5 (expansion), history clause (H) of the 13 Dec 01:2x ruling, gate of #3627.
**To prove** `no_dead_state`: on an admitted run from a legal start, with pivots `a`, `b` weakly
ready at the first ready time `t₀ ≤ t`, `ArrInvW` on `[t₀, t]`, `Inv` up to `t` and the entrant
clause up to `t`, the dead state `D` (`DeadState`: a pivot shows `expansion` while every other
robot shows `vertex` or `expand moving`) does not occur at `t`.  The core reduces it to a first
dodge: `expansion_dodge_witness` gives, in `D`, the initiating locked *Look* `m ≥ t₀` of the
pivot, its *Compute* `s`, and a robot `j` seen in `lowS` at `m` that shows `cMv1` at some `u`
with `m < u < s` (its premise `single`, no two-pivot view before `t₀`, may be replaced by
`ReadyW` clause (a) at `t₀`, which makes every *Compute* of a snapshot older than `t₀` either
ready-form or quiet).  Remaining: no robot of `lowS` starts dodging while a locked *Look* of a
pivot is pending (a dodge needs free space in its own view, and the pivot's locked view shows
none; free space appears only through a placement or a finished expansion).  If (H) is false,
post the minimal admitted trace and give up as blocked.

Proof (this file).  `expansion_origin` gives the locked *Look* `m` of the pivot `i`.
* `m < t₀`: the snapshot is still held at `t₀` (`hold`).  If it is quiet, the rule on a locked
  view outputs `expansion`, not `pivot` (`locked_exp`).  If it is ready-form, the other pivot has
  not changed its `x` since `m` (`q_xfix`: before `t₀` no robot shows `vertex`, `no_v`, so no
  pivot rule moves horizontally), so the view has radius at least `7` and no `vertex` robot;
  `view_high` then gives a seen `vertex` robot, a contradiction.
* `t₀ ≤ m`: as in `expansion_dodge_witness`, a robot `j` shows `cMv1` at some `u ∈ (m, s)`.
  `DodgeExcl` at `u` gives its side `e`: every `vertex` robot on side `e` is at least `4` below
  the top of the circle.  The locked view has no free space on side `σ e`, so it shows a `vertex`
  robot `l` on that side more than `rad − 4` above `L_p` (`view_high`).  On `[m, u]` the pivot `i`
  shows `pivot`, no robot shows `emove` (`EmoveExp` and `ExpPart`), the other pivot shows no
  `pemove`, and `l` stays `vertex`; all three keep their positions (`still_const`), so the centre
  and radius are those of the view: contradiction.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.5, history clause (H), #3627 | `no_dead_state` | PROVED (from the stated premises `Inv`, `ArrInvW`, `Win` on `[t₀, t]` and `Entrants`) |
| rule: `pivot`/`free`/`expansion`/`expanded`/`vertex` outputs do not move | `still_rule_tgt`, `still_pending` | PROVED |
| rule: a locked view makes a `pivot` output `expansion` | `locked_exp` | PROVED |
| geometry: no free space on a side of radius `≥ 7` means a high `vertex` robot | `locked_high`, `view_high` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertNoDead

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- The colours whose rule outputs never move the robot. -/
def stillFam : Finset Col := {cPivot, cPrefree, cFree, cExpansion, cExpanded, cVertex}

/-- An output colour of `stillFam` comes with the own position as target. -/
theorem still_rule_tgt (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 ∈ stillFam) : (bRule p col O).2 = p := by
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

theorem still_grule_tgt {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col) (O : Finset (P × Col))
    (h : (gRule σ p col O).1 ∈ stillFam) : (gRule σ p col O).2 = p := by
  unfold gRule at h ⊢
  rw [still_rule_tgt _ _ _ h]
  exact Bridge.fb_flip_flip hσ p

/-- A moving robot showing a colour of `stillFam` targets its current position. -/
theorem still_pending {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) :
    ∀ t l (y : P), colAt r t l ∈ stillFam → (r.state t).phase l = .moving y →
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
      have hc' : (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ∈ stillFam := by
        rw [← hcn]; exact hc
      rw [hpn] at hph
      cases hph
      rw [still_grule_tgt hσ _ _ _ hc', hcf, hpos]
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

/-- A robot whose pending target (if moving) is its position does not move in one step. -/
theorem still_pos {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (v : ℕ)
    (l : Fin k) (h : ∀ y : P, (r.state v).phase l = .moving y → y = r.posAt v l) :
    r.posAt (v + 1) l = r.posAt v l := by
  rcases si_cases (r.state v) (r.adv v) (r.ev v) l (r.state (v + 1)) rfl with
      ⟨hc1, -⟩ | ⟨-, -, hc1, -⟩ | ⟨-, a, cf, -, hc1, -⟩ | ⟨y', q, -, hph0, hon, hc1, -⟩ |
        ⟨y', -, hph0, hc1, -⟩
  · exact congrArg (fun x => x.1.1) hc1
  · exact congrArg (fun x => x.1.1) hc1
  · exact hc1
  · have hy := h y' hph0
    have hq : q ∈ segment ℝ (r.posAt v l) y' := hon
    rw [hy, segment_same] at hq
    have hpos : r.posAt (v + 1) l = q := hc1
    rw [hpos, Set.mem_singleton_iff.1 hq]
  · have e : r.posAt (v + 1) l = y' := hc1
    rw [e]; exact h y' hph0

/-- A robot showing colours of `stillFam` on `[m, u)` keeps its position. -/
theorem still_const {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (l : Fin k) (m u : ℕ)
    (hmu : m ≤ u) (h : ∀ v, m ≤ v → v < u → colAt r v l ∈ stillFam) :
    r.posAt u l = r.posAt m l := by
  induction u, hmu using Nat.le_induction with
  | base => rfl
  | succ u hu ih =>
    rw [still_pos r u l (fun y hy => still_pending inst r d hadm u l y (h u hu (by omega)) hy),
      ih (fun v a b => h v a (by omega))]

/-- The arc colours. -/
def vFam : Finset Col := {cVertex, cEmove}

theorem v_rule (p : P) (col : Col) (O : Finset (P × Col)) (h : col ∈ vFam) :
    (bRule p col O).1 ∈ vFam := by
  have hc : col = cVertex ∨ col = cEmove := by revert h; revert col; decide
  rcases hc with rfl | rfl
  all_goals simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  all_goals first
    | decide
    | (unfold vertexRule; split_ifs <;> (dsimp only; decide))

/-- A robot showing an arc colour keeps one. -/
theorem v_stay {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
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
      exact v_rule _ _ _ (by rw [hcm]; exact ih)

/-- Before a weak cut no robot shows an arc colour. -/
theorem no_v {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) {a b : Fin k} {t₀ : ℕ}
    (hw : ReadyW r a b t₀) : ∀ v ≤ t₀, ∀ l, colAt r v l ∉ vFam := by
  intro v hv l h
  have h' := v_stay inst r d hadm v l h t₀ hv
  rcases readyW_cols hw l with e | e | e <;> rw [e] at h' <;> exact absurd h' (by decide)

theorem verts_empty {O : Finset (P × Col)} (h : ∀ x ∈ O, x.2 ≠ cVertex) : verts O = ∅ := by
  unfold verts
  exact Finset.filter_eq_empty_iff.mpr (by intro x hx; exact h x hx)

theorem vcX_empty (p : P) {O : Finset (P × Col)} (h : verts O = ∅) : vcX p O = p 0 := by
  unfold vcX
  split_ifs with hh
  · exfalso
    obtain ⟨X, -, hu⟩ := hh
    have h1 := hu (X + 1) (by simp [h])
    linarith
  · rfl

theorem vRad_empty (p : P) {O : Finset (P × Col)} (h : verts O = ∅) : vRad p O = 0 := by
  unfold vRad
  split_ifs with hh
  · rw [h] at hh; simp at hh
  · rfl

/-- Without `vertex` robots in view, no rule of `qFam` changes the `x` of the robot. -/
theorem qx_rule (p : P) (col : Col) (O : Finset (P × Col)) (hc : col ∈ qFam)
    (hv : ∀ x ∈ O, x.2 ≠ cVertex) : (bRule p col O).2 0 = p 0 := by
  have he : col = cHmove ∨ col = cAmove ∨ col = cPivot ∨ col = cPrefree ∨ col = cFree ∨ col = cExpansion ∨
      col = cPemove ∨ col = cExpanded := by revert hc; revert col; decide
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  all_goals first
    | rfl
    | (unfold pivotRule; split_ifs <;> rfl)
    | (unfold prefreeRule; split_ifs <;> rfl)
    | (unfold freeRule; split_ifs <;> rfl)
    | (unfold expandedRule; split_ifs <;> rfl)
    | (unfold hmoveRule; split_ifs <;> simp)
    | (unfold expRule; split_ifs <;>
        simp [vcX_empty p (verts_empty hv), vRad_empty p (verts_empty hv)])

theorem qx_grule {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col) (O : Finset (P × Col))
    (hc : col ∈ qFam) (hv : ∀ x ∈ O, x.2 ≠ cVertex) : (gRule σ p col O).2 0 = p 0 := by
  have hv' : ∀ x ∈ O.image (fun x => (flipX σ x.1, x.2)), x.2 ≠ cVertex := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hv y hy
  unfold gRule
  dsimp only
  rw [flip_apply0, qx_rule _ _ _ hc hv', flip_apply0, ← mul_assoc, sq_sigma hσ, one_mul]

/-- **A pivot keeps its `x` before the cut**: from `m` on, while no robot shows `vertex`. -/
theorem q_xfix {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (o : Fin k) (m T : ℕ)
    (hq : colAt r m o ∈ qFam) (hpend : ∀ y : P, (r.state m).phase o = .moving y → y = r.posAt m o)
    (hnov : ∀ v, v < T → ∀ l, colAt r v l ≠ cVertex) :
    ∀ v, m ≤ v → v ≤ T → r.posAt v o 0 = r.posAt m o 0 ∧
      ∀ y : P, (r.state v).phase o = .moving y → y 0 = r.posAt m o 0 := by
  intro v hv
  induction v, hv using Nat.le_induction with
  | base => intro _; exact ⟨rfl, fun y hy => by rw [hpend y hy]⟩
  | succ v hv ih =>
    intro hvT
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rcases si_cases (r.state v) (r.adv v) (r.ev v) o (r.state (v + 1)) rfl with
      ⟨hc1, hp1⟩ | ⟨-, -, hc1, hp1⟩ | ⟨he, a', cf, hph0, hc1, hp1⟩ | ⟨y', z, -, hph0, hon, hc1, hp1⟩ |
        ⟨y', -, hph0, hc1, hp1⟩
    · have e : r.posAt (v + 1) o = r.posAt v o := congrArg (fun x => x.1.1) hc1
      exact ⟨by rw [e]; exact ih1, fun y hy => ih2 y (hp1.symm.trans hy)⟩
    · have e : r.posAt (v + 1) o = r.posAt v o := congrArg (fun x => x.1.1) hc1
      exact ⟨by rw [e]; exact ih1, fun y hy => by rw [hp1] at hy; cases hy⟩
    · have e : r.posAt (v + 1) o = r.posAt v o := hc1
      obtain ⟨hcf, σ, hσ, -, hpn⟩ := Bridge.compute_gRule inst r d hadm v o a' cf he hph0
      refine ⟨by rw [e]; exact ih1, fun y hy => ?_⟩
      rw [hpn] at hy
      cases hy
      have hcol : (cf o).2 = colAt r v o := congrArg Prod.snd (si_looked r v o a' cf hph0).2
      obtain ⟨m', hm', -, -, -, hcf', -, -⟩ :=
        snap_prefix r (fun _ => True) v o a' cf (fun _ _ => trivial) hph0
      have hv' : ∀ x ∈ gviewF cf o, x.2 ≠ cVertex := by
        intro x hx
        obtain ⟨j, -, rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).mp hx
        rw [hcf']
        exact hnov m' (by omega) j
      rw [qx_grule hσ _ _ _ (by rw [hcol]; exact q_stay inst r d hadm m o hq v hv) hv', hcf, ih1]
    · have e : r.posAt (v + 1) o = z := hc1
      have hseg : z ∈ segment ℝ (r.posAt v o) y' := hon
      have hy0 := ih2 y' hph0
      refine ⟨?_, fun y hy => by rw [hp1] at hy; cases hy; exact hy0⟩
      rw [e]
      obtain ⟨α, β, hα, hβ, hs, rfl⟩ := hseg
      change P at y'
      change α * r.posAt v o 0 + β * y' 0 = _
      rw [ih1, hy0, ← add_mul, hs, one_mul]
    · have e : r.posAt (v + 1) o = y' := hc1
      exact ⟨by rw [e]; exact ih2 y' hph0, fun y hy => by rw [hp1] at hy; cases hy⟩

/-- A snapshot taken at `m` is held until the next *Compute* of its owner. -/
theorem hold {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (i : Fin k)
    (m s : ℕ) (hl : r.ev m = .look i) (hi : (r.state m).phase i = .idle)
    (hn : ∀ v, m < v → v < s → r.ev v ≠ .compute i) :
    ∀ v, m + 1 ≤ v → v ≤ s → (r.state v).phase i = .looked (r.adv m) (r.state m).seen := by
  intro v hv
  induction v, hv using Nat.le_induction with
  | base =>
    intro _
    show ((r.state m).run _ _ (r.adv m) (r.ev m)).phase i = _
    rw [hl]
    simp [Assemble.PlaneEvents.EState.run, hi]
  | succ v hv ih =>
    intro hvs
    have ih' := ih (by omega)
    rcases si_cases (r.state v) (r.adv v) (r.ev v) i (r.state (v + 1)) rfl with
      ⟨-, hp1⟩ | ⟨-, hi', -, -⟩ | ⟨he, -⟩ | ⟨y', -, -, hph0, -⟩ | ⟨y', -, hph0, -⟩
    · rw [hp1]; exact ih'
    · rw [ih'] at hi'; cases hi'
    · exact absurd he (hn v (by omega) (by omega))
    · rw [ih'] at hph0; cases hph0
    · rw [ih'] at hph0; cases hph0

/-- A `pivot` with a locked view outputs `expansion`. -/
theorem locked_exp (p : P) (O : Finset (P × Col)) (hp : (p, cPivot) ∈ O) (h : LockedView O) :
    (bRule p cPivot O).1 = cExpansion := by
  obtain ⟨⟨hc, hy⟩, hlow, hnm, hf1, hf2⟩ := h
  have hpiv : (p, cPivot) ∈ pivs O := Finset.mem_filter.2 ⟨hp, show cPivot ∈ pivFam by decide⟩
  have hne : (pivs O).Nonempty := ⟨_, hpiv⟩
  have hge : pY O ≤ p 1 := by
    rw [← hy]
    unfold pyMin
    rw [dite_eq_left hne]
    exact Finset.inf'_le (fun x : P × Col => x.1 1) hpiv
  have hfree : ¬ FreeS O (sgn (p 0 - cx O)) := by
    unfold sgn
    split_ifs
    · exact hf1
    · exact hf2
    · intro h
      have h1 := h.1
      rw [zero_mul] at h1
      norm_num at h1
  simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  unfold pivotRule
  rw [ite_eq_right (fun h => absurd h.2 (not_lt.2 hge)),
    ite_eq_right (fun h => h.elim (fun h' => h' ⟨hc, hy⟩) (fun h' => hlow.ne_empty h')),
    ite_eq_right (fun h => hfree h.2.1), ite_eq_left ⟨hnm, hf1, hf2⟩]

/-- Values of the pivot data of a view with exactly two pivots. -/
theorem two_vals {O : Finset (P × Col)} {U W : P × Col} (h : pivs O = {U, W}) :
    pxMin O = min (U.1 0) (W.1 0) ∧ pxMax O = max (U.1 0) (W.1 0) ∧
      pY O = max (U.1 1) (W.1 1) := by
  have hne : (pivs O).Nonempty := by rw [h]; exact Finset.insert_nonempty _ _
  have hU : U ∈ pivs O := by rw [h]; simp
  have hW : W ∈ pivs O := by rw [h]; simp
  have hmem : ∀ x ∈ pivs O, x = U ∨ x = W := by
    intro x hx; rw [h] at hx; simpa using hx
  refine ⟨?_, ?_, ?_⟩
  · unfold pxMin
    rw [dite_eq_left hne]
    apply le_antisymm
    · exact le_min (Finset.inf'_le (fun x : P × Col => x.1 0) hU)
        (Finset.inf'_le (fun x : P × Col => x.1 0) hW)
    · apply Finset.le_inf' hne
      intro x hx
      rcases hmem x hx with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
  · unfold pxMax
    rw [dite_eq_left hne]
    apply le_antisymm
    · apply Finset.sup'_le hne
      intro x hx
      rcases hmem x hx with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (Finset.le_sup' (fun x : P × Col => x.1 0) hU)
        (Finset.le_sup' (fun x : P × Col => x.1 0) hW)
  · unfold pY
    rw [dite_eq_left hne]
    apply le_antisymm
    · apply Finset.sup'_le hne
      intro x hx
      rcases hmem x hx with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (Finset.le_sup' (fun x : P × Col => x.1 1) hU)
        (Finset.le_sup' (fun x : P × Col => x.1 1) hW)

theorem rad_ge {O : Finset (P × Col)} {U W : P × Col} (h : pivs O = {U, W}) :
    |U.1 0 - W.1 0| ≤ 2 * rad O ∧ 2 * cx O = U.1 0 + W.1 0 := by
  obtain ⟨h1, h2, -⟩ := two_vals h
  unfold rad cx
  rw [h1, h2]
  constructor
  · rw [abs_sub_le_iff]
    constructor <;> linarith [min_le_left (U.1 0) (W.1 0), min_le_right (U.1 0) (W.1 0),
      le_max_left (U.1 0) (W.1 0), le_max_right (U.1 0) (W.1 0)]
  · linarith [min_add_max (U.1 0) (W.1 0)]

theorem abs_flip {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (x y : ℝ) : |σ * x - σ * y| = |x - y| := by
  rcases hσ with rfl | rfl
  · simp
  · rw [show -1 * x - -1 * y = -(x - y) by ring, abs_neg]

/-- **No free space on a side** of radius at least `7` means a `vertex` robot of that arc more
than `rad - 4` above `L_p` (the first clause of `FreeS` holds below that height). -/
theorem locked_high (O : Finset (P × Col)) (s : ℝ) (hs : s = 1 ∨ s = -1) (hr : 7 ≤ rad O)
    (h : ¬ FreeS O s) : ∃ x ∈ arcS O s, pY O + rad O - 4 < x.1 1 := by
  by_contra! hn
  apply h
  have htop : pY O ≤ topY O s ∧ topY O s ≤ pY O + rad O - 4 := by
    unfold topY
    split_ifs with hne
    · exact ⟨le_max_left _ _, max_le (by linarith) (Finset.sup'_le _ _ hn)⟩
    · exact ⟨le_rfl, by linarith⟩
  obtain ⟨h1, h2⟩ := htop
  refine ⟨?_, by linarith⟩
  unfold arcX
  have hss : s * (cx O + s * Real.sqrt (rad O ^ 2 - (topY O s - pY O) ^ 2) - cx O) =
      Real.sqrt (rad O ^ 2 - (topY O s - pY O) ^ 2) := by
    rcases hs with rfl | rfl <;> ring
  rw [hss]
  have hd0 : 0 ≤ topY O s - pY O := by linarith
  have hd1 : topY O s - pY O ≤ rad O - 4 := by linarith
  have hsq : 25 ≤ rad O ^ 2 - (topY O s - pY O) ^ 2 := by
    nlinarith [mul_le_mul hd1 hd1 hd0 (by linarith : (0:ℝ) ≤ rad O - 4)]
  calc (5:ℝ) = Real.sqrt 25 := by
        rw [show (25:ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ _ := Real.sqrt_le_sqrt hsq

/-- The same for a view with two pivots `U`, `W` at distance at least `14`. -/
theorem view_high {O : Finset (P × Col)} {U W : P × Col} (h : pivs O = {U, W})
    (hgap : 14 ≤ |U.1 0 - W.1 0|) {s : ℝ} (hs : s = 1 ∨ s = -1) (hf : ¬ FreeS O s) :
    ∃ x ∈ O, x.2 = cVertex ∧ 0 < s * (2 * x.1 0 - (U.1 0 + W.1 0)) ∧
      pY O + |U.1 0 - W.1 0| / 2 - 4 < x.1 1 := by
  obtain ⟨hr, hcx⟩ := rad_ge h
  obtain ⟨x, hx, hhigh⟩ := locked_high O s hs (by linarith) hf
  obtain ⟨hxO, hxv, hside, -⟩ := Finset.mem_filter.mp hx
  refine ⟨x, hxO, hxv, ?_, by linarith⟩
  have e2 : s * (2 * x.1 0 - (U.1 0 + W.1 0)) = 2 * (s * (x.1 0 - cx O)) := by
    rw [← hcx]; ring
  rw [e2]; linarith

/-- The pivots of a view at `m` when only `a`, `b` show a pivot colour. -/
theorem piv_view {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (m : ℕ)
    (i a b : Fin k) (σ : ℝ) (honly : ∀ l, colAt r m l ∈ pivFam → l = a ∨ l = b)
    (hc : (pivs ((viewAt r m i).image (fun x => (flipX σ x.1, x.2)))).card = 2) :
    pivs ((viewAt r m i).image (fun x => (flipX σ x.1, x.2))) =
      {(flipX σ (r.posAt m a), colAt r m a), (flipX σ (r.posAt m b), colAt r m b)} := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨ho, hp⟩ := Finset.mem_filter.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨j, -, rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).mp hv
    rcases honly j hp with h | h <;> rw [h] <;> simp
  · rw [hc]; exact (Finset.card_insert_le _ _).trans (by simp)

/-- **P6**: no dead state in the arranged phase. -/
theorem no_dead_state (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (t₀ t : ℕ) (ht : t₀ ≤ t) (hinv : ∀ s ≤ t, Inv r s)
    (hfirst : ∀ s < t₀, ¬ ReadyS1 r s) (hW : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r a b t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r a b t₀ s)
    (hent : Entrants r {a, b} t) : ¬ DeadState r a b t := by
  rintro ⟨hexp, hall⟩
  have hw0 : ReadyW r a b t₀ := (hW t₀ le_rfl ht).1
  have honly : ∀ v ≤ t, ∀ l, colAt r v l ∈ pivFam → l = a ∨ l = b := by
    intro v hv l hl'
    by_contra hn
    exact hent v hv l (by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hn)
      (Finset.mem_union_right _ hl')
  obtain ⟨i, o, hio, hex⟩ : ∃ i o : Fin k, ((i = a ∧ o = b) ∨ (i = b ∧ o = a)) ∧
      colAt r t i = cExpansion := by
    rcases hexp with h | h
    · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, h⟩
    · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, h⟩
  have hi : i = a ∨ i = b := hio.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hc0 : colAt r t₀ i = cPivot := by
    rcases hi with h | h <;> rw [h]
    exacts [hw0.1.2.1, hw0.1.2.2.1]
  have hp : ∀ u, t₀ ≤ u → u ≤ t → colAt r u i ∈ pivFam := by
    intro u hu hut
    rcases hi with h | h <;> rw [h]
    exacts [(hW u hu hut).2.2.1.1, (hW u hu hut).2.2.1.2.1]
  obtain ⟨m, s, σ, hms, hs0, hst, hl, hidle, hcs, hnc, hcm, hσ, guard, cont⟩ :=
    expansion_origin inst r d hadm i t₀ t ht hc0 hp hex
  have hci : ∀ v, m ≤ v → v ≤ s → colAt r v i = cPivot := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => intro _; exact hcm
    | succ v hv ih =>
      intro hvs
      have hne : r.ev v ≠ .compute i := by
        intro he
        rcases Nat.eq_or_lt_of_le hv with h | hlt
        · rw [← h, hl] at he; cases he
        · exact hnc v hlt (by omega) he
      rw [col_keep r v i hne]
      exact ih (by omega)
  have hpv := piv_view r m i a b σ (honly m (by omega)) guard.1.1
  have hU : |(flipX σ (r.posAt m a), colAt r m a).1 0 - (flipX σ (r.posAt m b), colAt r m b).1 0|
      = |r.posAt m a 0 - r.posAt m b 0| := by
    show |flipX σ (r.posAt m a) 0 - flipX σ (r.posAt m b) 0| = _
    rw [flip_apply0, flip_apply0, abs_flip hσ]
  by_cases hmt : m < t₀
  · -- the locked snapshot is older than the cut: it is still held at `t₀`
    have hph := hold r i m s hl hidle hnc t₀ hmt hs0
    rcases hw0.2.2.1 i (r.adv m) _ hph with hA | hB
    · obtain ⟨hca, hcb, -, -, hown, -⟩ := hA
      have hca' : colAt r m a = cPivot := hca
      have hcb' : colAt r m b = cPivot := hcb
      have hnov : ∀ v, v ≤ t₀ → ∀ l, colAt r v l ≠ cVertex := fun v hv l he =>
        no_v inst r d hadm hw0 v hv l (by rw [he]; decide)
      have hx : ∀ l, (l = a ∨ l = b) → r.posAt m l 0 = r.posAt t₀ l 0 := by
        intro l hl'
        by_cases hli : l = i
        · rw [hli]; exact congrArg (fun z : P => z 0) (hown hi)
        · have hcl : colAt r m l = cPivot := by
            rcases hl' with h | h <;> rw [h]
            exacts [hca', hcb']
          exact ((q_xfix inst r d hadm l m t₀ (by rw [hcl]; decide)
            (fun y hy => piv_pending inst r d hadm m l y hcl hy)
            (fun v hv l' => hnov v hv.le l') t₀ hmt.le le_rfl).1).symm
      have hgap : 14 ≤ |r.posAt m a 0 - r.posAt m b 0| := by
        rw [hx a (Or.inl rfl), hx b (Or.inr rfl)]; exact hw0.2.1
      obtain ⟨x, hxO, hxv, -, -⟩ :=
        view_high hpv (by rw [hU]; exact hgap) (Or.inl rfl) guard.2.2.2.1
      obtain ⟨v0, hv0, rfl⟩ := Finset.mem_image.mp hxO
      obtain ⟨j, -, rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).mp hv0
      exact hnov m hmt.le j hxv
    · have hq := (hB σ hσ).2.1 hi
      have hown : (flipX σ (r.posAt m i), cPivot) ∈
          (viewAt r m i).image (fun x => (flipX σ x.1, x.2)) := by
        rw [← hcm]
        exact Finset.mem_image.2 ⟨(r.posAt m i, colAt r m i),
          (Bridge.fb_mem_gviewF _ _ _).2 ⟨i, Or.inl rfl, rfl⟩, rfl⟩
      have hle := locked_exp _ _ hown guard
      unfold gRule at hq
      change (bRule (flipX σ (r.posAt m i)) (colAt r m i)
        ((viewAt r m i).image (fun x => (flipX σ x.1, x.2)))).1 = cPivot at hq
      rw [hcm, hle] at hq
      exact absurd hq (by decide)
  · -- the locked Look is in the arranged phase
    have hmt' : t₀ ≤ m := Nat.le_of_not_lt hmt
    have hprefix : ∀ u, t₀ ≤ u → u ≤ t → ArrInv r a b t₀ u := fun u h1 h2 => (hW u h1 h2).2
    obtain ⟨j, ja, jb, hj, -⟩ := locked_waiter (hprefix m hmt' (by omega)) i σ guard
    have hd : ∃ u, m < u ∧ u ≤ t ∧ colAt r u j = cMv1 := by
      by_contra! hn
      have hw := waiting_until_dodge inst r d hadm j m t (by omega) hj
        (fun v hv hvt => (hprefix v (by omega) hvt).2.2.1.1 j ja jb) hn
      have dis : ∀ c, c ∈ waitingCol → c ∉ ({cVertex,cEmove} : Finset Col) := by decide
      exact dis _ hw (hall j ja jb)
    obtain ⟨u, hu, hut, mv⟩ := hd
    have before (v : ℕ) (sv : s < v) (vt : v ≤ t) (c : colAt r v j = cMv1) : False := by
      obtain ⟨_,_,_,_,_,_,_,excl⟩ := (hprefix v (by omega) vt).2.2.2.1
      have both := excl ⟨j, by rw [c]; decide⟩
      have col : colAt r v i = cPivot ∨ colAt r v i = cPrefree ∨ colAt r v i = cFree :=
        hi.elim (fun e => e.symm ▸ both.1) (fun e => e.symm ▸ both.2)
      rw [cont v sv vt] at col
      exact absurd col (by decide)
    have us : u < s := by
      rcases lt_trichotomy u s with h | h | h
      · exact h
      · subst u
        apply False.elim
        apply before (s+1) (by omega) (by omega)
        by_contra hne
        have diff : colAt r (s+1) j ≠ colAt r s j := by rw [mv]; exact hne
        have ej := (EntryLook.el_col (r.state s) (r.adv s) (r.ev s) j diff).1
        rw [hcs] at ej
        cases ej
        exact hi.elim ja jb
      · exact (before u h hut mv).elim
    -- the side of the dodging robot and the high vertex of the locked view on that side
    obtain ⟨e, he, -, -, hvb⟩ := (hWin u (by omega) hut).2.2.2.1 j (by rw [mv]; decide)
    have hse : σ * e = 1 ∨ σ * e = -1 := by
      rcases hσ with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num
    have hnf : ¬ FreeS ((viewAt r m i).image (fun x => (flipX σ x.1, x.2))) (σ * e) := by
      rcases hse with h | h <;> rw [h]
      exacts [guard.2.2.2.1, guard.2.2.2.2]
    have pivm := (hW m hmt' (by omega)).2.2.1
    obtain ⟨x, hxO, hxv, hside, hhigh⟩ :=
      view_high hpv (by rw [hU]; exact pivm.2.2.2.2.2.1) hse hnf
    have e1 : pY ((viewAt r m i).image (fun x => (flipX σ x.1, x.2))) = lpY r a t₀ := by
      rw [(two_vals hpv).2.2]
      show max (flipX σ (r.posAt m a) 1) (flipX σ (r.posAt m b) 1) = _
      rw [flip_apply1, flip_apply1, pivm.2.2.1, pivm.2.2.2.1, max_self]
    rw [hU, e1] at hhigh
    obtain ⟨v0, hv0, rfl⟩ := Finset.mem_image.mp hxO
    obtain ⟨l, -, rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).mp hv0
    have hlm : colAt r m l = cVertex := hxv
    have hh : lpY r a t₀ + |r.posAt m a 0 - r.posAt m b 0| / 2 - 4 < r.posAt m l 1 := hhigh
    have hsd : 0 < e * (r.posAt m l 0 - cxAt r a b m) := by
      have h1 : 0 < σ * e * (2 * flipX σ (r.posAt m l) 0 -
          (flipX σ (r.posAt m a) 0 + flipX σ (r.posAt m b) 0)) := hside
      rw [flip_apply0, flip_apply0, flip_apply0] at h1
      have h2 : σ * e * (2 * (σ * r.posAt m l 0) - (σ * r.posAt m a 0 + σ * r.posAt m b 0)) =
          (σ * σ) * (2 * (e * (r.posAt m l 0 - cxAt r a b m))) := by
        unfold cxAt; ring
      rw [h2, sq_sigma hσ] at h1
      linarith
    -- stability on `[m, u]`
    have noem : ∀ v, m ≤ v → v ≤ s → ∀ l', colAt r v l' ≠ cEmove := by
      intro v hv hvs l' hle
      have hvt : v ≤ t := by omega
      obtain ⟨cx0, R0, e0, -, -, -, -, -, hem, -⟩ :=
        (hW v (by omega) hvt).2.2.2.2.2.1 ((hWin v (by omega) hvt).1 l' hle)
      have h2 := hem l' hle
      have hpi := hci v hv hvs
      rcases hi with h | h
      · rw [h, h2.1] at hpi; exact absurd hpi (by decide)
      · rw [h, h2.2.1] at hpi; exact absurd hpi (by decide)
    have hlv : ∀ v, m ≤ v → v ≤ u → colAt r v l = cVertex := by
      intro v hv
      induction v, hv using Nat.le_induction with
      | base => intro _; exact hlm
      | succ v hv ih =>
        intro hvu
        have h1 := v_stay inst r d hadm v l (by rw [ih (by omega)]; decide) (v + 1) (by omega)
        have h2 := noem (v + 1) (by omega) (by omega) l
        revert h1 h2
        generalize colAt r (v + 1) l = c
        revert c
        decide
    have hoc : ∀ v, m ≤ v → v ≤ s → colAt r v o ∈ stillFam := by
      intro v hv hvs
      have hvt : v ≤ t := by omega
      have hpo : colAt r v o ∈ pivFam := by
        rcases hio with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
        exacts [(hW v (by omega) hvt).2.2.1.2.1, (hW v (by omega) hvt).2.2.1.1]
      by_cases hpe : colAt r v o = cPemove
      · exfalso
        have hcond : colAt r v a ∈ expFam ∨ colAt r v b ∈ expFam := by
          rcases hio with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at hpe
          · exact Or.inr (by rw [hpe]; decide)
          · exact Or.inl (by rw [hpe]; decide)
        obtain ⟨cx0, R0, e', -, -, hpc, -⟩ := (hW v (by omega) hvt).2.2.2.2.2.1 hcond
        have hep : ∃ ep, (i = a ∧ o = b ∧ ep = e') ∨ (i = b ∧ o = a ∧ ep = -e') := by
          rcases hio with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨e', Or.inl ⟨h1, h2, rfl⟩⟩
          · exact ⟨-e', Or.inr ⟨h1, h2, rfl⟩⟩
        obtain ⟨ep, hep⟩ := hep
        have key := (hpc i o ep hep).2.2.2.2.2 (Or.inl (hci v hv hvs))
        rcases key with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [hpe] at h <;> exact absurd h (by decide)
      · revert hpo hpe
        generalize colAt r v o = c
        revert c
        decide
    have hposi : r.posAt u i = r.posAt m i :=
      still_const inst r d hadm i m u hu.le (fun v hv hvu => by rw [hci v hv (by omega)]; decide)
    have hposo : r.posAt u o = r.posAt m o :=
      still_const inst r d hadm o m u hu.le (fun v hv hvu => hoc v hv (by omega))
    have hposl : r.posAt u l = r.posAt m l :=
      still_const inst r d hadm l m u hu.le (fun v hv hvu => by rw [hlv v hv hvu.le]; decide)
    have hpa : r.posAt u a = r.posAt m a := by
      rcases hio with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1]; exact hposi
      · rw [← h2]; exact hposo
    have hpb : r.posAt u b = r.posAt m b := by
      rcases hio with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h2]; exact hposo
      · rw [← h1]; exact hposi
    have hvb' := hvb l (hlv u hu.le le_rfl)
      (by unfold cxAt at hsd ⊢; rw [hposl, hpa, hpb]; exact hsd)
    unfold radAt at hvb'
    rw [hposl, hpa, hpb] at hvb'
    linarith

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertNoDead
