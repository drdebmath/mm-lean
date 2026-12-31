module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrExp
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrDodge
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertPostLookMv

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertArrStepWinVert (piece of #3797)

[Bhagat2024Fat] §3.4–3.5 (placing on S(t), expansion). **To prove** `win_vert`: (1) `EmoveEntryObl r x y t` (a stale `vertex` Compute that fires `emove` happens only while a pivot shows an expansion colour: `ra_vertex_out` needs `∀ x ∈ pivs O, x.2 = cExpansion` in the snapshot; carry this from the Look to t+1 with the pivots' colours, cf. `exp_exit`); (2) `VertexLow`, (3) `VertexHigh`, (4) `VertexRows` at t+1: arc robots come from `move4` (target u_k on S(t) at topY+3 with FreeS) or from `emove` (horizontal move to the doubled circle at the same height); use MvSide, VertexLow/High/Rows at t, DodgeExcl, ExpPart.

Proof (imports of `PhaseCertArrExp`, `PhaseCertArrDodge`, `PhaseCertPostLookMv` granted by the
coordinator ruling of 16 Dec on #3996).  The auxiliary expansion invariant `PhaseCertArrExp.Aux`
is rebuilt on `[t₀, t]` by the induction of `arr_exp` (`wv_aux`).  (1) Its clause `G2` at `t`:
a held `vertex` snapshot that fires `emove` comes with both pivots showing `expansion`, and the
pivots do not change at that *Compute*.  (2)–(4) One step, robot by robot (`rstep`): the only
pivot that moves shows `expand moving` (`wv_cases`); then every `vertex` robot is on the doubled
circle below the top of the old one, hence more than `R` from its centre, while the centre line
stays within `R` of it, so no side changes (`wv_pkgA`, `wv_transfer`), and the radius grows
(`wv_rad`).  An `emove` robot moves horizontally and outward with both pivots at `expansion`
(`cxAt` is the centre, `wv_emove`).  A `move4 → vertex` *Compute* keeps the point
(`VertexRows` at `t`, clause 2; `DodgeExcl`).  The new `move4` target of a `move3` *Compute* is
`u_k` at the height `T + 3` of the top `T` of its side (`wv_mv4`, from `pm_snap`, `pm_h3`,
`pm_view`, `pm_top_many`, `pm_top_le`).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.4–3.5 | `win_vert` | PROVED (from the stub hypotheses) |
| (auxiliary) | `wv_aux`, `wv_cases`, `wv_pkgA`, `wv_rad`, `wv_emove`, `wv_mv4`, `wv_entry`, `wv_low`, `wv_high`, `wv_rows1`, `wv_rows2`, `wv_rows` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrStepWinVert

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-! ## Real helpers -/

theorem wv_lo {A B L τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hA : L ≤ A) (hB : L ≤ B) :
    L ≤ (1 - τ) * A + τ * B := by
  nlinarith [mul_le_mul_of_nonneg_left hA (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hB h0]

theorem wv_hi {A B U τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hA : A ≤ U) (hB : B ≤ U) :
    (1 - τ) * A + τ * B ≤ U := by
  nlinarith [mul_le_mul_of_nonneg_left hA (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hB h0]

theorem wv_pos {A B τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hA : 0 < A) (hB : 0 < B) :
    0 < (1 - τ) * A + τ * B :=
  lt_of_lt_of_le (lt_min hA hB) (wv_lo h0 h1 (min_le_left A B) (min_le_right A B))

open PhaseCertArrExp in
theorem wv_x {p z w : P} (hw : w ∈ segment ℝ p z) (ep c : ℝ) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧
      ep * (w 0 - c) = (1 - τ) * (ep * (p 0 - c)) + τ * (ep * (z 0 - c)) ∧
      w 1 = (1 - τ) * p 1 + τ * z 1 := by
  obtain ⟨τ, h0, h1, hw⟩ := seg_coord hw
  exact ⟨τ, h0, h1, by rw [hw 0]; ring, by rw [hw 1]; ring⟩

/-- A point of the doubled circle below the top of the old one is more than `R` off the centre. -/
theorem wv_far {u0 u1 c Y R : ℝ} (hR : 7 ≤ R)
    (hd : (u0 - c) ^ 2 + (u1 - Y) ^ 2 = (2 * R) ^ 2) (hlo : Y ≤ u1) (hhi : u1 + 1 ≤ Y + R) :
    R < |u0 - c| := by
  by_contra h
  obtain ⟨h1, h2⟩ := abs_le.1 (not_lt.1 h)
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ R - (u0 - c)) (by linarith : (0:ℝ) ≤ R + (u0 - c)),
    mul_nonneg (by linarith : (0:ℝ) ≤ u1 - Y) (by linarith : (0:ℝ) ≤ R - 1 - (u1 - Y)),
    mul_nonneg (by linarith : (0:ℝ) ≤ R - 1) (by linarith : (0:ℝ) ≤ R - 1 - (u1 - Y)),
    sq_nonneg R]

/-- Two points far from `c` are on one side of `d` iff on one side of `d'`, both near `c`. -/
theorem wv_transfer {u v d d' c R : ℝ} (hu : R < |u - c|) (hv : R < |v - c|)
    (hd : |d - c| ≤ R) (hd' : |d' - c| ≤ R) (h : 0 < (u - d') * (v - d')) :
    0 < (u - d) * (v - d) := by
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  obtain ⟨e1, e2⟩ := abs_le.1 hd'
  rcases lt_abs.1 hu with hu | hu <;> rcases lt_abs.1 hv with hv | hv
  · exact mul_pos (by linarith) (by linarith)
  · exfalso
    have := mul_neg_of_pos_of_neg (show 0 < u - d' by linarith) (show v - d' < 0 by linarith)
    linarith
  · exfalso
    have := mul_neg_of_neg_of_pos (show u - d' < 0 by linarith) (show 0 < v - d' by linarith)
    linarith
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

theorem wv_side {el a b c w : ℝ} (he : el = 1 ∨ el = -1) (ha : 0 < el * (a - c))
    (hb : 0 < el * (b - c)) (h : 0 < (a - c) * w) : 0 < (b - c) * w := by
  rcases he with rfl | rfl
  · have hw : 0 < w := pos_of_mul_pos_right h (by linarith)
    exact mul_pos (by linarith) hw
  · have hw : w < 0 := by nlinarith
    exact mul_pos_of_neg_of_neg (by linarith) hw

theorem wv_sideP {e u v d : ℝ} (he : e = 1 ∨ e = -1) (hu : 0 < e * (u - d))
    (h : 0 < (u - d) * (v - d)) : 0 < e * (v - d) := by
  rcases he with rfl | rfl
  · have := pos_of_mul_pos_right h (by linarith)
    linarith
  · nlinarith

/-- The moving pivot of an expansion: the radius grows, the centre line stays near `c`. -/
theorem wv_geo {ep c R A B A' : ℝ} (hep : ep = 1 ∨ ep = -1) (hR : 0 < R) (hA : R ≤ ep * (A - c))
    (hA2 : ep * (A - c) ≤ 2 * R) (hB : R ≤ -ep * (B - c)) (hB2 : -ep * (B - c) ≤ 2 * R)
    (hA' : ep * (A - c) ≤ ep * (A' - c)) (hA'2 : ep * (A' - c) ≤ 2 * R) :
    |A - B| ≤ |A' - B| ∧ |(A + B) / 2 - c| ≤ R ∧ |(A' + B) / 2 - c| ≤ R := by
  rcases hep with rfl | rfl
  · refine ⟨?_, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
  · refine ⟨?_, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith

/-! ## Rule level -/

theorem wv_stay_col : ∀ c : Col, c ∈ pivFam → c ≠ cPemove → c ∈ PhaseCertArrExp.stayCol := by
  decide

open PhaseCertArrExp in
/-- An output `vertex`/`emove` comes from `vertex`, `emove` or `move4`, at the same height. -/
theorem wv_g_vtgt {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col) (O : Finset (P × Col))
    (h : (gRule σ p col O).1 ∈ ({cVertex, cEmove} : Finset Col)) :
    (col = cVertex ∨ col = cEmove ∨ col = cMv4) ∧ (gRule σ p col O).2 1 = p 1 := by
  rcases Finset.mem_insert.1 h with h | h
  · refine ⟨?_, by rw [ra_vertex_gtgt hσ _ _ _ h]⟩
    rw [g_fst] at h
    exact PhaseCertPostLookMv.pm_vertex_src _ _ _ h
  · have h' := Finset.mem_singleton.1 h
    rw [g_fst] at h'
    have hc := emove_src _ _ _ h'
    subst hc
    refine ⟨Or.inl rfl, ?_⟩
    rw [g_snd, flip_apply1]
    rcases ra_vertex_out (flipX σ p) (flipO σ O) with ⟨h1, -⟩ | ⟨-, -, -, -, h5⟩
    · rw [h1] at h'; exact absurd h' (by decide)
    · rw [h5, PhaseCertArrDodge.dg_v1, flip_apply1]

open PhaseCertArrDodge in
/-- Only `move3` outputs `move4`. -/
theorem wv_g_mv4 {σ : ℝ} (p : P) (col : Col) (O : Finset (P × Col))
    (h : (gRule σ p col O).1 = cMv4) : col = cMv3 := by
  rw [PhaseCertArrExp.g_fst] at h
  rcases dg_src _ col _ (by rw [h]; decide) with hc | hc | hc | hc | hc | hc
  · have := PhaseCertLookS1Vertex.vx_off_out (flipX σ p) col (flipO σ O) (Or.inl hc)
    rw [h] at this
    exact absurd this (by decide)
  · have := PhaseCertLookS1Vertex.vx_off_out (flipX σ p) col (flipO σ O) (Or.inr hc)
    rw [h] at this
    exact absurd this (by decide)
  · rcases dg_al1 (flipX σ p) col hc (flipO σ O) with ⟨-, hb⟩ | hb <;> rw [hb] at h <;>
      dsimp only at h <;> rcases hc with e | e <;> subst e <;> exact absurd h (by decide)
  · subst hc
    rcases dg_mv1 (flipX σ p) (flipO σ O) with ⟨-, hb⟩ | hb <;> rw [hb] at h <;>
      dsimp only at h <;> exact absurd h (by decide)
  · subst hc
    rcases dg_mv2 (flipX σ p) (flipO σ O) with ⟨-, hb⟩ | hb <;> rw [hb] at h <;>
      dsimp only at h <;> exact absurd h (by decide)
  · exact hc

/-! ## The window -/

open PhaseCertArrDodge in
theorem wv_W {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} (hadm : RunAdmitted bhagatProg inst r d) {x y : Fin k} {t₀ t : ℕ}
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hent : Entrants r {x, y} (t + 1))
    (hX : ExpNoDodge r x y (t + 1)) (hA : ArrInv r x y t₀ (t + 1)) :
    DgW inst r d x y t₀ t := by
  refine ⟨hadm, hH, hWin, hent, fun s h0 hs hex => ?_⟩
  rcases Nat.lt_or_eq_of_le hs with h | rfl
  · obtain ⟨-, -, -, -, hD, -⟩ := hH s h0 (by omega)
    exact hD.2.2.2.2.2.2.2 hex
  · obtain ⟨l, hl⟩ := hex
    exact dg_pf_of hA.2.1 fun hx => (hX hx l).1 hl

open PhaseCertArrExp in
/-- The auxiliary expansion invariant on `[t₀, t]` (the induction of `arr_exp`). -/
theorem wv_aux {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (ht : t₀ ≤ t) (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {x, y} (t + 1)) : ∀ u, t₀ ≤ u → u ≤ t → Aux r x y t₀ u := by
  have hHyp : ∀ u, t₀ ≤ u → u ≤ t → HypAt r x y t₀ u := fun u h1 h2 =>
    ⟨hH u h1 h2, hWin u h1 h2, hinv u (by omega)⟩
  have hA : ∀ u, t₀ ≤ u → u ≤ t → ∀ v, t₀ ≤ v → v ≤ u → Aux r x y t₀ v := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base =>
      intro _ v h1 h2
      rw [show v = t₀ by omega]
      exact aux_init inst r d hadm x y t₀ (hH t₀ le_rfl ht).1
    | succ u hu ih =>
      intro hut v h1 h2
      rcases Nat.lt_or_eq_of_le h2 with h | rfl
      · exact ih (by omega) v h1 (by omega)
      · obtain ⟨-, -, hP, hR, hD, -⟩ := hH (u + 1) (by omega) hut
        exact aux_step inst r d hadm x y t₀ u ⟨hu, fun w h1 h2 => hHyp w h1 (by omega),
          ⟨hP, hR, hD, hinv (u + 1) (by omega)⟩, fun s hs => hent s (by omega), ih (by omega)⟩
  exact fun u h1 h2 => hA u h1 h2 u h1 le_rfl

open PhaseCertArrExp PhaseCertArrDodge in
/-- **Which pivot moves**: none, or one showing `expand moving` (progress or arrival). -/
theorem wv_cases {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (ht : t₀ ≤ t) :
    (r.posAt (t + 1) x = r.posAt t x ∧ r.posAt (t + 1) y = r.posAt t y) ∨
    ∃ p, (p = x ∨ p = y) ∧ colAt r t p = cPemove ∧ colAt r (t + 1) p = cPemove ∧
      Acts r t p ∧ ∃ z, (r.state t).phase p = .moving z ∧
        r.posAt (t + 1) p ∈ segment ℝ (r.posAt t p) z := by
  have hP := dg_piv W t ht le_rfl
  have key : ∀ p, colAt r t p ∈ pivFam → r.posAt (t + 1) p = r.posAt t p ∨
      (colAt r t p = cPemove ∧ colAt r (t + 1) p = cPemove ∧ Acts r t p ∧
        ∃ z, (r.state t).phase p = .moving z ∧
          r.posAt (t + 1) p ∈ segment ℝ (r.posAt t p) z) := by
    intro p hp
    by_cases hne : colAt r t p = cPemove
    · rcases rstep inst r d W.adm t p with ⟨hpp, -⟩ | ⟨-, -, hpp, -⟩ | ⟨-, a, cf, -, hpp, -⟩ |
        ⟨z, q, he, hph, hon, hcc, -⟩ | ⟨z, he, hph, hpp, hcc, -⟩
      · exact Or.inl hpp
      · exact Or.inl hpp
      · exact Or.inl hpp
      · exact Or.inr ⟨hne, hcc.trans hne, Or.inr (Or.inr (Or.inl ⟨q, he⟩)), z, hph, hon⟩
      · exact Or.inr ⟨hne, hcc.trans hne, Or.inr (Or.inr (Or.inr he)), z, hph, by
          rw [hpp]; exact right_mem_segment ℝ _ _⟩
    · exact Or.inl (stay_pos inst r d W.adm t p (wv_stay_col _ hp hne))
  rcases key x hP.1 with hx | hx
  · rcases key y hP.2.1 with hy | hy
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨y, Or.inr rfl, hy⟩
  · exact Or.inr ⟨x, Or.inl rfl, hx⟩

theorem wv_cxrad {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    {x y p q : Fin k} (h : (p = x ∧ q = y) ∨ (p = y ∧ q = x)) (s : ℕ) :
    cxAt r x y s = (r.posAt s p 0 + r.posAt s q 0) / 2 ∧
      radAt r x y s = |r.posAt s p 0 - r.posAt s q 0| / 2 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · refine ⟨by unfold cxAt; ring, by unfold radAt; rw [abs_sub_comm]⟩

open PhaseCertArrExp PhaseCertArrDodge in
/-- **A moving pivot** (`expand moving`): every `vertex` robot is more than `R` off the centre
`c` of the expansion, no robot shows `emove`, the centre line stays within `R` of `c` and the
radius does not shrink. -/
theorem wv_pkgA {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (hAux : Aux r x y t₀ t) (p : Fin k) (hp : p = x ∨ p = y) (hpe : colAt r t p = cPemove)
    (hact : Acts r t p) (z : P) (hz : (r.state t).phase p = .moving z)
    (hseg : r.posAt (t + 1) p ∈ segment ℝ (r.posAt t p) z) :
    ∃ c R : ℝ, (∀ l, colAt r t l = cVertex → R < |r.posAt t l 0 - c|) ∧
      (∀ l, colAt r t l ≠ cEmove) ∧ |cxAt r x y t - c| ≤ R ∧
      |cxAt r x y (t + 1) - c| ≤ R ∧ radAt r x y t ≤ radAt r x y (t + 1) := by
  have hxy : x ≠ y := (W.arr t₀ le_rfl ht).1.1.1
  have hexp : colAt r t x ∈ expFam ∨ colAt r t y ∈ expFam := by
    rcases hp with h | h <;> rw [h] at hpe
    · exact Or.inl (by rw [hpe]; decide)
    · exact Or.inr (by rw [hpe]; decide)
  obtain ⟨c, R, e, hB, -, -, -, -, hX6, -⟩ := hAux.2 hexp
  obtain ⟨hR, he, hpv, -, h3, -, -⟩ := hB
  have h3' := h3 (by
    rcases hp with h | h <;> rw [h] at hpe
    · exact Or.inr (Or.inr (Or.inl hpe))
    · exact Or.inr (Or.inr (Or.inr hpe)))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hVH⟩ := W.win t ht le_rfl
  obtain ⟨q, ep, hsel⟩ : ∃ q ep, (p = x ∧ q = y ∧ ep = e) ∨ (p = y ∧ q = x ∧ ep = -e) := by
    rcases hp with h | h
    · exact ⟨y, e, Or.inl ⟨h, rfl, rfl⟩⟩
    · exact ⟨x, -e, Or.inr ⟨h, rfl, rfl⟩⟩
  have hep := sel_ep he hsel
  have hpq : p ≠ q := pq_ne hxy (sel_pair hsel)
  obtain ⟨g1, g2, -, g4, -⟩ := hpv p q ep hsel
  obtain ⟨k1, k2, -⟩ := hpv q p (-ep) (sel_swap hsel)
  have hzv := (g4 hpe).1 z hz
  have hq := (unch_of inst r d W.adm t hact q (Ne.symm hpq)).1
  have hee := sq_sigma hep
  have hz0 : ep * (z 0 - c) = 2 * R := by
    rw [hzv, v0]; linear_combination (2 * R) * hee
  obtain ⟨τ, τ0, τ1, hw0, -⟩ := wv_x hseg ep c
  have hA' : ep * (r.posAt t p 0 - c) ≤ ep * (r.posAt (t + 1) p 0 - c) := by
    rw [hw0, hz0]; exact wv_lo τ0 τ1 le_rfl g2
  have hA'2 : ep * (r.posAt (t + 1) p 0 - c) ≤ 2 * R := by
    rw [hw0, hz0]; exact wv_hi τ0 τ1 g2 le_rfl
  obtain ⟨G1, G2, G3⟩ := wv_geo hep (by linarith) g1 g2 k1 k2 hA' hA'2
  obtain ⟨c0, r0⟩ := wv_cxrad r (sel_pair hsel) t
  obtain ⟨c1, r1⟩ := wv_cxrad r (sel_pair hsel) (t + 1)
  rw [hq] at c1 r1
  refine ⟨c, R, fun l hl => ?_, h3'.2, by rw [c0]; exact G2, by rw [c1]; exact G3,
    by rw [r0, r1]; linarith⟩
  have hd := h3'.1 l hl
  have hd2 : (r.posAt t l 0 - c) ^ 2 + (r.posAt t l 1 - lpY r x t₀) ^ 2 = (2 * R) ^ 2 := by
    rw [← hp_dsq, hd]
  have hh := (hX6 l (by rw [hl]; decide)).1
  have hl3 := (hVH.1 l (by rw [hl]; decide)).1
  exact wv_far hR hd2 (by linarith) hh

open PhaseCertArrDodge in
/-- The radius does not shrink. -/
theorem wv_rad {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (hAux : PhaseCertArrExp.Aux r x y t₀ t) : radAt r x y t ≤ radAt r x y (t + 1) := by
  rcases wv_cases W ht with ⟨hx, hy⟩ | ⟨p, hp, hpe, -, hact, z, hz, hseg⟩
  · exact (dg_cx r x y hx hy).2.symm.le
  · obtain ⟨c, R, -, -, -, -, h⟩ := wv_pkgA W ht hAux p hp hpe hact z hz hseg
    exact h

open PhaseCertArrExp PhaseCertArrDodge in
/-- **An `emove` robot**: `cxAt` is the centre `c` of the expansion, and the robot moves
horizontally and outward. -/
theorem wv_emove {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (hAux : Aux r x y t₀ t) (l : Fin k) (hl : colAt r t l = cEmove) :
    ∃ c, cxAt r x y t = c ∧ ∀ z : P, (r.state t).phase l = .moving z →
      z 1 = r.posAt t l 1 ∧ ∃ el : ℝ, (el = 1 ∨ el = -1) ∧ 0 < el * (r.posAt t l 0 - c) ∧
        el * (r.posAt t l 0 - c) ≤ el * (z 0 - c) := by
  obtain ⟨hEm, -⟩ := W.win t ht le_rfl
  obtain ⟨c, R, e, hB, -, -, hX3, -⟩ := hAux.2 (hEm l hl)
  obtain ⟨-, he, hpv, -, -, h4, -⟩ := hB
  obtain ⟨hx, hy, -, -, h5, -⟩ := h4 l hl
  have g1 := ((hpv x y e (Or.inl ⟨rfl, rfl, rfl⟩)).2.2.1 hx).1
  have g2 := ((hpv y x (-e) (Or.inr ⟨rfl, rfl, rfl⟩)).2.2.1 hy).1
  refine ⟨c, ?_, fun z hz => ⟨(h5 z hz).1, hX3 l hl z hz⟩⟩
  unfold cxAt
  rcases he with rfl | rfl <;> linarith

open PhaseCertArrExp PhaseCertArrDodge PhaseCertPostLookMv in
/-- **The new `move4` target** of a `move3` *Compute* on side `e`: `u_k` at height `T + 3`, where
`T` is the top of side `e` (every `vertex` robot of side `e` is at most `T`), the robot stands at
height `max T (L_p + 1)` (dev. xiv) and `T` is at least `4` below the top of `S(t)`. -/
theorem wv_mv4 {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (l : Fin k) (hc : colAt r t l = cMv3) (a : PlaneAdv k) (cf : Fin k → P × Col)
    (hph : (r.state t).phase l = .looked a cf) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hout : (gRule σ (r.posAt t l) cMv3 (gviewF cf l)).1 = cMv4) (e : ℝ) (he : e = 1 ∨ e = -1)
    (hie : 0 < e * (r.posAt t l 0 - cxAt r x y t)) :
    ∃ T, PmTop r x y t₀ t e T ∧ T ≤ lpY r x t₀ + radAt r x y t - 4 ∧
      (gRule σ (r.posAt t l) cMv3 (gviewF cf l)).2 1 = T + 3 ∧
      r.posAt t l 1 = max T (lpY r x t₀ + 1) := by
  obtain ⟨m, m0, ms, hid, hcf, hcon⟩ := pm_snap W t ht le_rfl l a cf hph (by rw [hc]; decide)
  obtain ⟨n1, n2, n3, n4⟩ := hcon m le_rfl ms.le
  have hcm : colAt r m l = cMv3 := n1.trans hc
  have hXm : 0 < e * (r.posAt m l 0 - cxAt r x y m) := by rw [n2, n3]; exact hie
  obtain ⟨T, hT, -, hT3⟩ := pm_h3 W m m0 (by omega) l e he hcm hXm
  have hpos := hT3 fun z hz => by rw [hid] at hz; cases hz
  have hO : gviewF cf l = viewAt r m l := by rw [hcf]; rfl
  have hTt : PmTop r x y t₀ t e T := pm_top_many W l e he m m0 T hT t ms.le le_rfl
    fun u hu hus => by
      obtain ⟨u1, u2, u3, -⟩ := hcon u hu hus
      rw [u1, u2, u3, hc]
      exact ⟨by decide, hie⟩
  have hle := pm_top_le W t ht le_rfl l e he (by rw [hc]; decide) hie T hTt
  rw [hO] at hout ⊢
  rw [g_fst] at hout
  rcases dg_mv3 (flipX σ (r.posAt t l)) (flipO σ (viewAt r m l)) with ⟨hT2, hb⟩ | hb
  · obtain ⟨-, h2, -, h4⟩ := pm_view W m m0 (by omega) l e he (by rw [hcm]; decide) hXm T hT
      (Or.inr hpos) σ hσ hT2
    have hsg : sgn (flipX σ (r.posAt t l) 0 - cx (flipO σ (viewAt r m l))) = σ * e := by
      rw [flip_apply0, h2, n3]; exact dg_sgn hσ he hie
    refine ⟨T, hTt, hle, ?_, ?_⟩
    · rw [g_snd, hb]
      dsimp only
      rw [hsg, flip_apply1, dg_v1, h4]
    · rw [← n2]; exact hpos.2
  · rw [hb] at hout
    dsimp only at hout
    exact absurd hout (by decide)

/-! ## The four clauses -/

open PhaseCertArrExp PhaseCertArrDodge in
/-- (1) `EmoveEntryObl`, from clause `G2` of `Aux` at `t`. -/
theorem wv_entry {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t)
    (hAux : Aux r x y t₀ t) : EmoveEntryObl r x y t := by
  intro l hl hl'
  rcases rstep inst r d W.adm t l with ⟨-, hcc, -⟩ | ⟨-, -, -, hcc, -⟩ |
    ⟨he, a, cf, hph0, -, -, -, σ, hσ, hcn, -⟩ | ⟨z, q, -, -, -, hcc, -⟩ | ⟨z, -, -, -, hcc, -⟩
  · rw [hcc, hl] at hl'; exact absurd hl' (by decide)
  · rw [hcc, hl] at hl'; exact absurd hl' (by decide)
  · obtain ⟨hx, -⟩ := hAux.1 l hl a cf hph0 σ hσ (hcn.symm.trans hl')
    have hxl : x ≠ l := fun h => by rw [h, hl] at hx; exact absurd hx (by decide)
    have := (unch_of inst r d W.adm t (i := l) (Or.inr (Or.inl he)) x hxl).2.1
    left; rw [this, hx]; decide
  · rw [hcc, hl] at hl'; exact absurd hl' (by decide)
  · rw [hcc, hl] at hl'; exact absurd hl' (by decide)

open PhaseCertArrExp PhaseCertArrDodge in
/-- (3) `VertexHigh` at `t + 1`. -/
theorem wv_high {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (ht : t₀ ≤ t) :
    VertexHigh r x y t₀ (t + 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨-, -, hMS, -, -⟩, hVH⟩ := W.win t ht le_rfl
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · rcases rstep inst r d W.adm t l with ⟨hp, hcc, hph, -⟩ | ⟨-, -, hp, hcc, hph⟩ |
      ⟨-, a, cf, hph0, hp, hcf1, hcf2, σ, hσ, hcn, hpn, -⟩ | ⟨z, q, -, hph0, hon, hcc, hph⟩ |
      ⟨z, -, hph0, hp, hcc, hph⟩
    · rw [hp, hph]; exact hVH.1 l (hcc ▸ hl)
    · rw [hp, hph]; exact ⟨(hVH.1 l (hcc ▸ hl)).1, fun z hz => by cases hz⟩
    · rw [hcf1, hcf2] at hcn hpn
      obtain ⟨hsrc, hy⟩ := wv_g_vtgt hσ _ _ _ (by rw [← hcn]; exact hl)
      have hlo : lpY r x t₀ + 3 ≤ r.posAt t l 1 := by
        rcases hsrc with h | h | h
        · exact (hVH.1 l (by rw [h]; decide)).1
        · exact (hVH.1 l (by rw [h]; decide)).1
        · exact (hVH.2 l h).2 fun z hz => by rw [hph0] at hz; cases hz
      rw [hp, hpn]
      exact ⟨hlo, fun z hz => by cases hz; rw [hy]; exact hlo⟩
    · obtain ⟨g1, g2⟩ := hVH.1 l (hcc ▸ hl)
      rw [hph]
      exact ⟨dg_seg_ge g1 (g2 z hph0) hon, fun z' hz' => by cases hz'; exact g2 z hph0⟩
    · obtain ⟨-, g2⟩ := hVH.1 l (hcc ▸ hl)
      rw [hp, hph]
      exact ⟨g2 z hph0, fun z' hz' => by cases hz'⟩
  · rcases rstep inst r d W.adm t l with ⟨hp, hcc, hph, -⟩ | ⟨-, hid, hp, hcc, hph⟩ |
      ⟨-, a, cf, hph0, hp, hcf1, hcf2, σ, hσ, hcn, hpn, -⟩ | ⟨z, q, -, hph0, hon, hcc, hph⟩ |
      ⟨z, -, hph0, hp, hcc, hph⟩
    · rw [hp, hph]; exact hVH.2 l (hcc ▸ hl)
    · obtain ⟨-, g2⟩ := hVH.2 l (hcc ▸ hl)
      rw [hp, hph]
      exact ⟨fun z hz => (by cases hz), fun _ => g2 fun z hz => by rw [hid] at hz; cases hz⟩
    · rw [hcf1, hcf2] at hcn hpn
      have hsrc := wv_g_mv4 _ _ _ (hcn.symm.trans hl)
      obtain ⟨e, he, hie, -⟩ := hMS l (by rw [hsrc]; decide)
      rw [hsrc] at hcn hpn
      obtain ⟨T, hT, -, hT3, -⟩ :=
        wv_mv4 W ht l hsrc a cf hph0 σ hσ (hcn.symm.trans hl) e he hie
      rw [hpn]
      exact ⟨fun z hz => by cases hz; rw [hT3]; linarith [hT.1], fun hn => absurd rfl (hn _)⟩
    · obtain ⟨g1, -⟩ := hVH.2 l (hcc ▸ hl)
      rw [hph]
      exact ⟨fun z' hz' => by cases hz'; exact g1 z hph0, fun hn => absurd rfl (hn _)⟩
    · obtain ⟨g1, -⟩ := hVH.2 l (hcc ▸ hl)
      rw [hp, hph]
      exact ⟨fun z' hz' => (by cases hz'), fun _ => g1 z hph0⟩

open PhaseCertArrExp PhaseCertArrDodge in
/-- (2) `VertexLow` at `t + 1`. -/
theorem wv_low {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (hAux : Aux r x y t₀ t) : VertexLow r x y t₀ (t + 1) := by
  obtain ⟨-, -, -, -, -, -, -, hVL, -, -, -, -, ⟨-, -, hMS, -, -⟩, -⟩ := W.win t ht le_rfl
  have hrad := wv_rad W ht hAux
  intro l hl
  suffices h : r.posAt (t + 1) l 1 + 1 ≤ lpY r x t₀ + radAt r x y t ∧
      ∀ z : P, (r.state (t + 1)).phase l = .moving z → z 1 + 1 ≤ lpY r x t₀ + radAt r x y t from
    ⟨by linarith [h.1], fun z hz => by linarith [h.2 z hz]⟩
  rcases rstep inst r d W.adm t l with ⟨hp, hcc, hph, -⟩ | ⟨-, -, hp, hcc, hph⟩ |
    ⟨-, a, cf, hph0, hp, hcf1, hcf2, σ, hσ, hcn, hpn, -⟩ | ⟨z, q, -, hph0, hon, hcc, hph⟩ |
    ⟨z, -, hph0, hp, hcc, hph⟩
  · rw [hp, hph]; exact hVL l (hcc ▸ hl)
  · rw [hp, hph]; exact ⟨(hVL l (hcc ▸ hl)).1, fun z hz => by cases hz⟩
  · rw [hcf1, hcf2] at hcn hpn
    rw [hp, hpn]
    by_cases hm : colAt r (t + 1) l = cMv4
    · have hsrc := wv_g_mv4 _ _ _ (hcn.symm.trans hm)
      obtain ⟨e, he, hie, -⟩ := hMS l (by rw [hsrc]; decide)
      rw [hsrc] at hcn ⊢
      obtain ⟨T, -, hle, hT3, hT⟩ :=
        wv_mv4 W ht l hsrc a cf hph0 σ hσ (hcn.symm.trans hm) e he hie
      have hR7 := dg_rad W t ht le_rfl
      have hTm : r.posAt t l 1 ≤ lpY r x t₀ + radAt r x y t - 4 := by
        rw [hT]; exact max_le hle (by linarith)
      exact ⟨by linarith, fun z hz => by cases hz; rw [hT3]; linarith⟩
    · have hl2 : colAt r (t + 1) l ∈ ({cVertex, cEmove} : Finset Col) := by
        rcases Finset.mem_insert.1 hl with h | h
        · rw [h]; decide
        · rcases Finset.mem_insert.1 h with h | h
          · rw [h]; decide
          · exact absurd (Finset.mem_singleton.1 h) hm
      obtain ⟨hsrc, hy⟩ := wv_g_vtgt hσ _ _ _ (by rw [← hcn]; exact hl2)
      have hlo := (hVL l (by rcases hsrc with h | h | h <;> rw [h] <;> decide)).1
      exact ⟨hlo, fun z hz => by cases hz; rw [hy]; exact hlo⟩
  · obtain ⟨g1, g2⟩ := hVL l (hcc ▸ hl)
    have g3 := g2 z hph0
    obtain ⟨τ, τ0, τ1, -, hw1⟩ := wv_x hon 0 0
    have := wv_hi τ0 τ1 (show r.posAt t l 1 ≤ lpY r x t₀ + radAt r x y t - 1 by linarith)
      (show z 1 ≤ lpY r x t₀ + radAt r x y t - 1 by linarith)
    rw [hph]
    exact ⟨by rw [hw1]; linarith, fun z' hz' => by cases hz'; exact g3⟩
  · obtain ⟨-, g2⟩ := hVL l (hcc ▸ hl)
    rw [hp, hph]
    exact ⟨g2 z hph0, fun z' hz' => by cases hz'⟩

open PhaseCertArrExp PhaseCertArrDodge in
/-- (4) clause 1 of `VertexRows` at `t + 1`, no pivot moving, robot `m` not acting. -/
theorem wv_rows1 {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (hAux : Aux r x y t₀ t) (hcx : cxAt r x y (t + 1) = cxAt r x y t) (l m : Fin k)
    (hlm : l ≠ m) (hma : ¬ Acts r t m)
    (hl : colAt r (t + 1) l ∈ ({cVertex, cEmove} : Finset Col))
    (hm : colAt r (t + 1) m ∈ ({cVertex, cEmove} : Finset Col))
    (hprod : 0 < (r.posAt (t + 1) l 0 - cxAt r x y (t + 1)) *
      (r.posAt (t + 1) m 0 - cxAt r x y (t + 1))) :
    3 ≤ |r.posAt (t + 1) l 1 - r.posAt (t + 1) m 1| := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨-, -, -, -, hVR⟩, -⟩ := W.win t ht le_rfl
  obtain ⟨hmp, hmc, -, -⟩ := unch inst r d W.adm t m hma
  rw [hmc] at hm
  rw [hcx, hmp] at hprod
  rw [hmp]
  rcases rstep inst r d W.adm t l with ⟨hp, hcc, -⟩ | ⟨-, -, hp, hcc, -⟩ |
    ⟨-, a, cf, hph0, hp, hcf1, hcf2, σ, hσ, hcn, -⟩ | ⟨z, q, -, hph0, hon, hcc, -⟩ |
    ⟨z, -, hph0, hp, hcc, -⟩
  · rw [hp] at hprod ⊢; exact hVR.1 l m hlm (hcc ▸ hl) hm hprod
  · rw [hp] at hprod ⊢; exact hVR.1 l m hlm (hcc ▸ hl) hm hprod
  · rw [hp] at hprod ⊢
    rw [hcf1, hcf2] at hcn
    obtain ⟨hsrc, -⟩ := wv_g_vtgt hσ _ _ _ (by rw [← hcn]; exact hl)
    rcases hsrc with h | h | h
    · exact hVR.1 l m hlm (by rw [h]; decide) hm hprod
    · exact hVR.1 l m hlm (by rw [h]; decide) hm hprod
    · exact (hVR.2 l m h hm hprod).2 fun z hz => by rw [hph0] at hz; cases hz
  · have hlc : colAt r t l ∈ ({cVertex, cEmove} : Finset Col) := hcc ▸ hl
    rcases Finset.mem_insert.1 hlc with hv | hv
    · rw [stay_pos inst r d W.adm t l (by rw [hv]; decide)] at hprod ⊢
      exact hVR.1 l m hlm hlc hm hprod
    · obtain ⟨c, hc, hzc⟩ := wv_emove W ht hAux l (Finset.mem_singleton.1 hv)
      obtain ⟨hz1, el, hel, h1, h2⟩ := hzc z hph0
      obtain ⟨τ, τ0, τ1, hw0, hw1⟩ := wv_x hon el c
      have hpos : 0 < el * (r.posAt (t + 1) l 0 - c) := by
        rw [hw0]; exact wv_pos τ0 τ1 h1 (by linarith)
      have hy : r.posAt (t + 1) l 1 = r.posAt t l 1 := by rw [hw1, hz1]; ring
      rw [hc] at hprod
      have hprod' := wv_side hel hpos h1 hprod
      rw [hy]
      exact hVR.1 l m hlm hlc hm (by rw [hc]; exact hprod')
  · have hlc : colAt r t l ∈ ({cVertex, cEmove} : Finset Col) := hcc ▸ hl
    rcases Finset.mem_insert.1 hlc with hv | hv
    · rw [stay_pos inst r d W.adm t l (by rw [hv]; decide)] at hprod ⊢
      exact hVR.1 l m hlm hlc hm hprod
    · obtain ⟨c, hc, hzc⟩ := wv_emove W ht hAux l (Finset.mem_singleton.1 hv)
      obtain ⟨hz1, el, hel, h1, h2⟩ := hzc z hph0
      rw [hp] at hprod ⊢
      rw [hc] at hprod
      have hprod' := wv_side hel (by linarith : 0 < el * (z 0 - c)) h1 hprod
      rw [hz1]
      exact hVR.1 l m hlm hlc hm (by rw [hc]; exact hprod')

open PhaseCertArrExp PhaseCertArrDodge PhaseCertPostLookMv in
/-- (4) clause 2 of `VertexRows` at `t + 1`, no pivot moving. -/
theorem wv_rows2 {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (hcx : cxAt r x y (t + 1) = cxAt r x y t) (l m : Fin k)
    (hl : colAt r (t + 1) l = cMv4)
    (hm' : colAt r (t + 1) m ∈ ({cVertex, cEmove} : Finset Col))
    (hprod : 0 < (r.posAt (t + 1) l 0 - cxAt r x y (t + 1)) *
      (r.posAt (t + 1) m 0 - cxAt r x y (t + 1))) :
    (∀ z : P, (r.state (t + 1)).phase l = .moving z →
        3 ≤ |z 1 - r.posAt (t + 1) m 1|) ∧
      ((∀ z : P, (r.state (t + 1)).phase l ≠ .moving z) →
        3 ≤ |r.posAt (t + 1) l 1 - r.posAt (t + 1) m 1|) := by
  obtain ⟨hEm, -, -, hDE, -, -, -, -, -, -, -, hND, ⟨-, -, hMS, -, hVR⟩, -⟩ := W.win t ht le_rfl
  obtain ⟨-, -, -, -, hD, -⟩ := W.arr t ht le_rfl
  have hD8 := hD.2.2.2.2.2.2.2
  have hlm : l ≠ m := fun h => by rw [h] at hl; rw [hl] at hm'; exact absurd hm' (by decide)
  rw [hcx] at hprod
  by_cases hma : Acts r t m
  · obtain ⟨hlp, hlc, hlph, -⟩ := unch_of inst r d W.adm t hma l hlm
    rw [hlc] at hl
    rw [hlp] at hprod ⊢
    rw [hlph]
    rcases rstep inst r d W.adm t m with ⟨hp, hcc, -⟩ | ⟨-, -, hp, hcc, -⟩ |
      ⟨-, a, cf, -, hp, hcf1, hcf2, σ, hσ, hcn, -⟩ | ⟨z, q, -, -, -, hcc, -⟩ |
      ⟨z, -, -, -, hcc, -⟩
    · rw [hp] at hprod ⊢; exact hVR.2 l m hl (hcc ▸ hm') hprod
    · rw [hp] at hprod ⊢; exact hVR.2 l m hl (hcc ▸ hm') hprod
    · rw [hp] at hprod ⊢
      rw [hcf1, hcf2] at hcn
      obtain ⟨hsrc, -⟩ := wv_g_vtgt hσ _ _ _ (by rw [← hcn]; exact hm')
      rcases hsrc with h | h | h
      · exact hVR.2 l m hl (by rw [h]; decide) hprod
      · exact hVR.2 l m hl (by rw [h]; decide) hprod
      · exfalso
        obtain ⟨e, he, h1, h2, -⟩ := hDE l (by rw [hl]; decide)
        exact h2 m (Ne.symm hlm) (by rw [h]; decide) (wv_sideP he h1 hprod)
    · have hmc : colAt r t m ∈ ({cVertex, cEmove} : Finset Col) := hcc ▸ hm'
      rcases Finset.mem_insert.1 hmc with hv | hv
      · rw [stay_pos inst r d W.adm t m (by rw [hv]; decide)] at hprod ⊢
        exact hVR.2 l m hl hmc hprod
      · exact absurd (show colAt r t l ∈ dodgeFam by rw [hl]; decide)
          (hND (hEm m (Finset.mem_singleton.1 hv)) l).1
    · have hmc : colAt r t m ∈ ({cVertex, cEmove} : Finset Col) := hcc ▸ hm'
      rcases Finset.mem_insert.1 hmc with hv | hv
      · rw [stay_pos inst r d W.adm t m (by rw [hv]; decide)] at hprod ⊢
        exact hVR.2 l m hl hmc hprod
      · exact absurd (show colAt r t l ∈ dodgeFam by rw [hl]; decide)
          (hND (hEm m (Finset.mem_singleton.1 hv)) l).1
  · obtain ⟨hmp, hmc, -, -⟩ := unch inst r d W.adm t m hma
    rw [hmc] at hm'
    rw [hmp] at hprod ⊢
    rcases rstep inst r d W.adm t l with ⟨hp, hcc, hph, -⟩ | ⟨-, hid, hp, hcc, hph⟩ |
      ⟨-, a, cf, hph0, hp, hcf1, hcf2, σ, hσ, hcn, hpn, -⟩ | ⟨z, q, -, hph0, hon, hcc, hph⟩ |
      ⟨z, -, hph0, hp, hcc, hph⟩
    · rw [hp] at hprod ⊢; rw [hph]; exact hVR.2 l m (hcc ▸ hl) hm' hprod
    · rw [hp] at hprod ⊢; rw [hph]
      have g := (hVR.2 l m (hcc ▸ hl) hm' hprod).2 fun z hz => by rw [hid] at hz; cases hz
      exact ⟨fun z hz => (by cases hz), fun _ => g⟩
    · rw [hp] at hprod ⊢
      rw [hcf1, hcf2] at hcn hpn
      have hsrc := wv_g_mv4 _ _ _ (hcn.symm.trans hl)
      obtain ⟨e, he, hie, -⟩ := hMS l (by rw [hsrc]; decide)
      rw [hsrc] at hcn hpn
      obtain ⟨T, hT, -, hT3, -⟩ :=
        wv_mv4 W ht l hsrc a cf hph0 σ hσ (hcn.symm.trans hl) e he hie
      have hmv : colAt r t m = cVertex := by
        rcases Finset.mem_insert.1 hm' with h | h
        · exact h
        · exact absurd (hEm m (Finset.mem_singleton.1 h))
            (dg_pf_not (hD8 ⟨l, by rw [hsrc]; decide⟩))
      have hmT := hT.2.1 m hmv (wv_sideP he hie hprod)
      rw [hpn]
      refine ⟨fun z hz => ?_, fun hn => absurd rfl (hn _)⟩
      cases hz
      rw [hT3]
      exact le_trans (by linarith) (le_abs_self _)
    · have hcl : colAt r t l = cMv4 := hcc ▸ hl
      obtain ⟨e, he, h1, h2⟩ := hMS l (by rw [hcl]; decide)
      have h3 := h2 z hph0
      obtain ⟨τ, τ0, τ1, hw0, -⟩ := wv_x hon e (cxAt r x y t)
      have hpos : 0 < e * (r.posAt (t + 1) l 0 - cxAt r x y t) := by
        rw [hw0]; exact wv_pos τ0 τ1 h1 h3
      have hprod' := wv_side he hpos h1 hprod
      rw [hph]
      exact ⟨fun z' hz' => by cases hz'; exact (hVR.2 l m hcl hm' hprod').1 z hph0,
        fun hn => absurd rfl (hn _)⟩
    · have hcl : colAt r t l = cMv4 := hcc ▸ hl
      obtain ⟨e, he, h1, h2⟩ := hMS l (by rw [hcl]; decide)
      rw [hp] at hprod ⊢
      have hprod' := wv_side he (h2 z hph0) h1 hprod
      rw [hph]
      exact ⟨fun z' hz' => (by cases hz'), fun _ => (hVR.2 l m hcl hm' hprod').1 z hph0⟩

open PhaseCertArrExp PhaseCertArrDodge in
/-- (4) `VertexRows` at `t + 1`. -/
theorem wv_rows {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (hAux : Aux r x y t₀ t) (hX : ExpNoDodge r x y (t + 1)) : VertexRows r x y (t + 1) := by
  rcases wv_cases W ht with ⟨hx, hy⟩ | ⟨p, hp, hpe, hpe', hact, z, hz, hseg⟩
  · have hcx := (dg_cx r x y hx hy).1
    refine ⟨fun l m hlm hl hm hprod => ?_,
      fun l m hl hm hprod => wv_rows2 W ht hcx l m hl hm hprod⟩
    by_cases hma : Acts r t m
    · have hla : ¬ Acts r t l := fun h => hlm (acts_unique h hma)
      rw [abs_sub_comm]
      exact wv_rows1 W ht hAux hcx m l (Ne.symm hlm) hla hm hl (by rw [mul_comm]; exact hprod)
    · exact wv_rows1 W ht hAux hcx l m hlm hma hl hm hprod
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨-, -, -, -, hVR⟩, -⟩ := W.win t ht le_rfl
    obtain ⟨c, R, hfar, hnoE, hc0, hc1, -⟩ := wv_pkgA W ht hAux p hp hpe hact z hz hseg
    have hexp1 : colAt r (t + 1) x ∈ expFam ∨ colAt r (t + 1) y ∈ expFam := by
      rcases hp with h | h <;> rw [h] at hpe'
      · exact Or.inl (by rw [hpe']; decide)
      · exact Or.inr (by rw [hpe']; decide)
    have hnd := hX hexp1
    have hnp : ∀ l, colAt r (t + 1) l ∈ ({cVertex, cEmove} : Finset Col) →
        l ≠ p ∧ r.posAt (t + 1) l = r.posAt t l ∧ colAt r t l = cVertex ∧
          colAt r (t + 1) l = colAt r t l := by
      intro l hl
      have hlp : l ≠ p := fun h => by rw [h, hpe'] at hl; exact absurd hl (by decide)
      obtain ⟨g1, g2, -, -⟩ := unch_of inst r d W.adm t hact l hlp
      refine ⟨hlp, g1, ?_, g2⟩
      rw [g2] at hl
      rcases Finset.mem_insert.1 hl with h | h
      · exact h
      · exact absurd (Finset.mem_singleton.1 h) (hnoE l)
    refine ⟨fun l m hlm hl hm hprod => ?_, fun l m hl hm hprod => ?_⟩
    · obtain ⟨-, g1, g3, g2⟩ := hnp l hl
      obtain ⟨-, k1, k3, k2⟩ := hnp m hm
      rw [g1, k1] at hprod ⊢
      have hprod' := wv_transfer (hfar l g3) (hfar m k3) hc0 hc1 hprod
      exact hVR.1 l m hlm (by rw [g3]; decide) (by rw [k3]; decide) hprod'
    · exfalso
      exact (hnd l).1 (by rw [hl]; decide)

/-- **#3797 piece**: `Win` clauses EmoveEntry, VertexLow, VertexHigh, VertexRows at the successor (win_vert). -/
theorem win_vert (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k)
    (x y : Fin k) (t₀ t : ℕ) (hxy : ({x, y} : Finset (Fin k)) = {a, b}) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {a, b} (t + 1)) (hno : NoEntryRule r {a, b} t)
    (hX : ExpNoDodge r x y (t + 1)) (hA : ArrInv r x y t₀ (t + 1)) :
    EmoveEntryObl r x y t ∧ VertexLow r x y t₀ (t + 1) ∧ VertexHigh r x y t₀ (t + 1) ∧
      VertexRows r x y (t + 1) := by
  have _hk := hk
  have _hinj := hinj
  have _hfat := hfat
  have _hno := hno
  have hent' : Entrants r {x, y} (t + 1) := by rw [hxy]; exact hent
  have W := wv_W hadm hH hWin hent' hX hA
  have hAux := wv_aux inst r d hadm x y t₀ t ht hH hWin hinv hent' t ht le_rfl
  exact ⟨wv_entry W hAux, wv_low W ht hAux, wv_high W ht, wv_rows W ht hAux hX⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrStepWinVert
