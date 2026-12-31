module

public import MobilityMatters.Survey.MutualVisibility.Shared.DupOuterSight
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1UpMono
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1UpSight

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): case S1, an end leaves the topmost line only after its nearest line-mate is marked (up_left)

Piece of hub task #3501 (`PivotsS1Up.corners_up`, case S1 of `ready_s1`, #3405), [Bhagat2024Fat]
§3.2 case S1 and §3.3 (pp. 87-89).  Common hypotheses (where present): the S1 start of `ready_s1`
(`i ≠ j` on the topmost line `Y = start i 1`) and its two ends `a ≠ b` (least and largest `x` on the
topmost start line).  "No ready time up to `u`": no time `≤ u` has two robots `pivot` on one
horizontal line with every other robot `off`/`mid` and more than 8 below.
**Statement** of `up_left`: before a ready time, if an end `c` shows a colour other than `off`/`cand`
(it has selected its vertical move), then the robot of the topmost start line nearest to `c` (other
than `c`) is not `off`.  Route: an end gets `vertical move` only from `cand` through `candRule`
(branch 1 of `selectRule` with an empty line is excluded because the end sees its nearest line-mate,
sibling `PivotsS1UpSight.up_sight`), and `candRule` needs every seen robot of its line marked; the
nearest line-mate is seen (`up_sight`) and a mark is kept (`PivotsS1UpMono.up_mono`).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2-3.3, case S1 (piece of #3501) | `up_left` | PROVED (hub task #3610; from the phase certificate, #6199, #6239) |
| outward vertical move of an end (helper) | `ul_xo_all`, `ul_rule_out`, `ul_gdest`, `ul_vdest` | PROVED |
| sight along the top tangent, flying robots allowed outside the gap (helper) | `ul_sight` | PROVED |

Proof (hub task #3610).  Induction on `t`.  If `c` already showed a colour outside `{off, cand}` at
`t`, the induction hypothesis and `up_mono` give the claim.  Otherwise the colour changed at a
*Compute* of `c`, from the snapshot of its *Look* at `s < t` (`EntryLook.el_inv`,
`Bridge.compute_gRule`).  If `n` was not `off` at `s`, `up_mono` keeps it.  If `n` was `off` at
`s`: `c` and `n` are at their start points (`inv_s1`'s invariant `G`), `c` sees `n` (`ul_sight`),
so the seen line holds the `off` robot `n`; then `candRule` keeps `cand` (`ul_cand`) and
`selectRule` at a corner with a non-empty line and no branch-4 view
(`PhaseCertUseS1.no_branch4_end_cert`) gives `off` or `cand` (`ul_sel_mark`), a contradiction.
`up_sight` itself does not apply here: the other end may be in flight on its vertical move at a
height in `(Y, Y + 2]`.  The extra invariant `XO` (`ul_xo_all`) records that such a robot is on the
outer side of its start (`vDest` moves away from the seen line-mates, `ul_vdest`), so it stays at
least 2 to the side of the gap between `c` and `n`, which `ul_sight` allows.
No `sorry` in the import chain.  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1UpLeft

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-! Helpers (hub task #3610). -/

/-- A point on the outer side of the start of an end: left of `a`'s start for `a`, right of `b`'s
start for `b`. -/
def Out {k : ℕ} (inst : PlaneInstance k) (a b m : Fin k) (z : P) : Prop :=
  (m = a → z 0 ≤ inst.start a 0) ∧ (m = b → inst.start b 0 ≤ z 0)

/-- An end in its vertical move travels on the outer side of its start. -/
def XO {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t : ℕ) : Prop :=
  ∀ m, (m = a ∨ m = b) → colAt r t m = cVmove → ∀ y : P, (r.state t).phase m = .moving y →
    Out inst a b m y ∧ Out inst a b m (r.posAt t m)

theorem ul_seg_out {k : ℕ} {inst : PlaneInstance k} {a b m : Fin k} {x y q : P}
    (h : q ∈ segment ℝ x y) (hx : Out inst a b m x) (hy : Out inst a b m y) :
    Out inst a b m q := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := h
  have e : (u • x + v • y) 0 = u * x 0 + v * y 0 := by simp
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · rw [e]
    have h1 := mul_le_mul_of_nonneg_left (hx.1 hm) hu
    have h2 := mul_le_mul_of_nonneg_left (hy.1 hm) hv
    have h3 : u * inst.start a 0 + v * inst.start a 0 = inst.start a 0 := by
      rw [← add_mul, huv, one_mul]
    linarith
  · rw [e]
    have h1 := mul_le_mul_of_nonneg_left (hx.2 hm) hu
    have h2 := mul_le_mul_of_nonneg_left (hy.2 hm) hv
    have h3 : u * inst.start b 0 + v * inst.start b 0 = inst.start b 0 := by
      rw [← add_mul, huv, one_mul]
    linarith

theorem ul_acos (x : ℝ) : Real.arccos x / 4 ≤ Real.pi := by
  have := Real.arccos_le_pi x
  have := Real.arccos_nonneg x
  linarith

theorem ul_sin (p : P) (O : Finset (P × Col)) (κ : ℝ) : 0 ≤ Real.sin (inclAngle p O κ) := by
  have hpi := Real.pi_pos
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · unfold inclAngle
    split_ifs
    · exact div_nonneg (Real.arccos_nonneg _) (by norm_num)
    · positivity
  · unfold inclAngle
    split_ifs
    · exact ul_acos _
    · linarith

/-- The vertical move goes away from the seen line-mates (never towards them). -/
theorem ul_vdest (q : P) (O : Finset (P × Col)) (κ : ℝ) (hκ : κ = 1 ∨ κ = -1)
    (hl : ∀ x ∈ lineS q O, κ * (x.1 0 - q 0) ≤ 0) : 0 ≤ κ * (vDest q O 0 - q 0) := by
  have hlen : (0 : ℝ) ≤ 8 * (⌈nearD q O⌉₊ : ℝ) := by positivity
  have e : ∀ κ' len : ℝ, inclPt q O κ' len 0 =
      q 0 - κ' * len * Real.sin (inclAngle q O κ') := by
    intro κ' len
    simp [inclPt]
  unfold vDest
  split_ifs with h1 h2
  · obtain ⟨x, hx, -, hlt⟩ := h2
    have hx' := hl x hx
    rw [e]
    rcases hκ with rfl | rfl
    · nlinarith
    · nlinarith [mul_nonneg hlen (ul_sin q O 1)]
  · rw [e]
    rcases hκ with rfl | rfl
    · nlinarith [mul_nonneg hlen (ul_sin q O (-1))]
    · exfalso
      obtain ⟨x, hx, hd⟩ := h1
      have hx' := hl x hx
      have hle : ¬ q 0 < x.1 0 := fun hlt => h2 ⟨x, hx, hd, hlt⟩
      have hxm := Finset.mem_filter.1 hx
      have hxo := Finset.mem_filter.1 hxm.1
      apply hxo.2
      exact PivotsS1Inv.iv_pt_eq (by linarith [not_lt.1 hle]) hxm.2
  · simp

/-- A vertical move chosen by `selectRule` from `off` goes to `vDest` or straight up. -/
theorem ul_sel (q : P) (O : Finset (P × Col)) (h : (selectRule q cOff O).1 = cVmove) :
    (selectRule q cOff O).2 = vDest q O ∨ (selectRule q cOff O).2 = !₂[q 0, aboveY q O] := by
  unfold selectRule markCol at h ⊢
  split_ifs at h ⊢ <;> first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | exact absurd h (by dsimp only; decide)

/-- At a corner seeing a robot of its line, with no branch-4 view, an `off` robot stays `off`
or marks itself `cand`. -/
theorem ul_sel_mark (q : P) (O : Finset (P × Col)) (hc : IsCorner q O)
    (hne : (lineS q O).Nonempty) (hb4 : ¬ EntryRule.Branch4 q O) :
    (selectRule q cOff O).1 = cOff ∨ (selectRule q cOff O).1 = cCand := by
  unfold EntryRule.Branch4 at hb4
  unfold selectRule markCol
  split_ifs <;> first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | exact absurd rfl ‹cOff ≠ cOff›
    | exact absurd ‹lineS q O = ∅› (Finset.nonempty_iff_ne_empty.1 hne)

/-- A `cand` robot seeing an `off` robot of its line stays `cand`. -/
theorem ul_cand (q : P) (O : Finset (P × Col)) (h : ∃ x ∈ lineS q O, x.2 = cOff) :
    candRule q O = (cCand, q) := by
  unfold candRule
  split_ifs with hall
  · obtain ⟨x, hx, hxo⟩ := h
    rcases hall x hx with h' | h' <;> rw [hxo] at h' <;> exact absurd h' (by decide)
  · rfl

/-- `up_sight` with robots allowed at heights `(Y, Y + 2]` when they are at least 2 to the side
of the gap. -/
theorem ul_sight {k : ℕ} (c : Fin k → P) (hsep : ∀ x y, x ≠ y → 2 ≤ dist (c x) (c y))
    (l n : Fin k) (_hln : l ≠ n) (Y : ℝ) (hl : c l 1 = Y) (hn : c n 1 = Y)
    (hbetw : ∀ m, m ≠ l → m ≠ n → c m 1 = Y →
      ¬ (min (c l 0) (c n 0) < c m 0 ∧ c m 0 < max (c l 0) (c n 0)))
    (hoff : ∀ m, m ≠ l → m ≠ n → c m 1 ≤ Y ∨ Y + 2 < c m 1 ∨
      max (c l 0) (c n 0) + 2 ≤ c m 0 ∨ c m 0 + 2 ≤ min (c l 0) (c n 0)) :
    SeesFatBoundary c l n :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupOuterSight.dup_outer_sight c hsep l n _hln Y hl hn hbetw hoff

/-- Two separated points of one horizontal line are at least 2 apart in `x`. -/
theorem ul_gap {x y : P} (hsep : 2 ≤ dist x y) (h1 : x 1 = y 1) (h0 : x 0 ≤ y 0) :
    x 0 + 2 ≤ y 0 :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupOuterSight.dup_start_gap hsep h1 h0

/-- The seen robots of an end's line, while it is at its start, lie between the ends' starts. -/
theorem ul_key {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {i a b : Fin k} {s : ℕ}
    (hend : ∀ l, inst.start l 1 = inst.start i 1 →
      inst.start a 0 ≤ inst.start l 0 ∧ inst.start l 0 ≤ inst.start b 0)
    (hG : PivotsS1Inv.G inst r (inst.start i 1) a b s) {c : Fin k}
    (hpc : r.posAt s c = inst.start c) (hY : inst.start c 1 = inst.start i 1) :
    ∀ x ∈ lineS (r.posAt s c) (gviewF (PivotsS1Inv.sn r s) c),
      inst.start a 0 ≤ x.1 0 ∧ x.1 0 ≤ inst.start b 0 := by
  intro x hx
  have hx1 := Finset.mem_filter.1 hx
  have hx0 := (Finset.mem_filter.1 hx1.1).1
  obtain ⟨e, -, rfl⟩ := (Bridge.fb_mem_gviewF (PivotsS1Inv.sn r s) c x).1 hx0
  have hy1 : r.posAt s e 1 = r.posAt s c 1 := hx1.2
  rw [hpc, hY] at hy1
  have he : r.posAt s e = inst.start e := PivotsS1Inv.iv_at_Y hG e hy1.le
  have hey : inst.start e 1 = inst.start i 1 := by rw [← he]; exact hy1
  show inst.start a 0 ≤ r.posAt s e 0 ∧ r.posAt s e 0 ≤ inst.start b 0
  rw [he]
  exact hend e hey

/-- The destination of a vertical move chosen from `off`/`cand` lies on the side `κ` away from
the seen line-mates, in global coordinates. -/
theorem ul_gdest (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col) (O : Finset (P × Col))
    (κ : ℝ) (hκ : κ = 1 ∨ κ = -1) (hcol : col = cOff ∨ col = cCand)
    (hT : ¬ TwoPiv (O.image fun x : P × Col => (flipX σ x.1, x.2)))
    (hv : (gRule σ p col O).1 = cVmove)
    (hl : ∀ x ∈ lineS p O, κ * (x.1 0 - p 0) ≤ 0) :
    0 ≤ κ * ((gRule σ p col O).2 0 - p 0) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hκ' : κ * σ = 1 ∨ κ * σ = -1 := by
    rcases hκ with rfl | rfl <;> rcases hσ with rfl | rfl <;> norm_num
  have hline : ∀ x ∈ lineS (flipX σ p) (O.image fun x : P × Col => (flipX σ x.1, x.2)),
      κ * σ * (x.1 0 - (flipX σ p) 0) ≤ 0 := by
    rw [EntryRule.er_line hσ]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    show κ * σ * (flipX σ y.1 0 - flipX σ p 0) ≤ 0
    rw [EntryRule.er_fl0, EntryRule.er_fl0]
    have e : κ * σ * (σ * y.1 0 - σ * p 0) = κ * (y.1 0 - p 0) := by
      linear_combination (κ * (y.1 0 - p 0)) * hσ2
    rw [e]
    exact hl y hy
  have hB : (bRule (flipX σ p) col (O.image fun x : P × Col => (flipX σ x.1, x.2))).2 =
        vDest (flipX σ p) (O.image fun x : P × Col => (flipX σ x.1, x.2)) ∨
      (bRule (flipX σ p) col (O.image fun x : P × Col => (flipX σ x.1, x.2))).2 =
        !₂[(flipX σ p) 0,
          aboveY (flipX σ p) (O.image fun x : P × Col => (flipX σ x.1, x.2))] := by
    rw [PivotsS1Inv.iv_g1] at hv
    rcases hcol with rfl | rfl
    · rw [PivotsS1Inv.iv_b_off _ _ _ (Or.inl rfl) hT] at hv ⊢
      exact ul_sel _ _ hv
    · rw [PivotsS1Inv.iv_b_cand] at hv ⊢
      rcases PivotsS1Inv.iv_cand (flipX σ p)
          (O.image fun x : P × Col => (flipX σ x.1, x.2)) with h | h
      · rw [h]; exact Or.inl rfl
      · rw [h] at hv; exact absurd hv (by dsimp only; decide)
  have hD : 0 ≤ κ * σ * ((bRule (flipX σ p) col
      (O.image fun x : P × Col => (flipX σ x.1, x.2))).2 0 - (flipX σ p) 0) := by
    rcases hB with h | h
    · rw [h]; exact ul_vdest _ _ _ hκ' hline
    · rw [h]; simp
  have e2 : (gRule σ p col O).2 0 = σ * (bRule (flipX σ p) col
      (O.image fun x : P × Col => (flipX σ x.1, x.2))).2 0 := by
    show flipX σ (bRule (flipX σ p) col
      (O.image fun x : P × Col => (flipX σ x.1, x.2))).2 0 = _
    exact EntryRule.er_fl0 _ _
  rw [EntryRule.er_fl0] at hD
  rw [e2]
  have e3 : ∀ B : ℝ, κ * (σ * B - p 0) = κ * σ * (B - σ * p 0) := fun B => by
    linear_combination (κ * p 0) * hσ2
  rw [e3]
  exact hD

/-- **The vertical move of an end** at a *Look* before a ready time starts at its start point
and goes to the outer side. -/
theorem ul_rule_out (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (htop : ∀ l, inst.start l 1 ≤ inst.start i 1)
    (a b : Fin k) (hab : a ≠ b) (ha : inst.start a 1 = inst.start i 1)
    (hb : inst.start b 1 = inst.start i 1)
    (hend : ∀ l, inst.start l 1 = inst.start i 1 →
      inst.start a 0 ≤ inst.start l 0 ∧ inst.start l 0 ≤ inst.start b 0)
    (s : ℕ) (hG : PivotsS1Inv.G inst r (inst.start i 1) a b s)
    (hnr : ¬ PivotsS1Inv.Ready r s)
    (c : Fin k) (hcab : c = a ∨ c = b) (hidle : (r.state s).phase c = .idle)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hv : (PivotsS1Inv.gR r s σ c).1 = cVmove) :
    r.posAt s c = inst.start c ∧ Out inst a b c (PivotsS1Inv.gR r s σ c).2 := by
  have hY : inst.start c 1 = inst.start i 1 := by
    rcases hcab with rfl | rfl
    · exact ha
    · exact hb
  have hpc : r.posAt s c = inst.start c := by
    rcases PivotsS1Inv.iv_rule_en k inst hk hinj hfat r d hadm i htop a b hab ha hb hend s hG hnr
        c hcab hidle σ hσ with ⟨r1, -, -⟩ | ⟨-, r2, -⟩ | ⟨r1, -, -⟩
    · rw [hv] at r1
      rcases r1 with h | h <;> exact absurd h (by decide)
    · exact r2
    · rw [hv] at r1
      rcases r1 with h | h | h <;> exact absurd h (by decide)
  have hcs : colAt r s c = cOff ∨ colAt r s c = cCand := by
    rcases (hG c).2 hcab with ⟨h, -, -⟩ | ⟨-, -, -, hmv⟩ | ⟨-, h8, -⟩
    · exact h
    · exfalso
      rcases hmv with ⟨y, hph, -⟩ | ⟨-, h8⟩
      · rw [hidle] at hph; cases hph
      · rw [hpc, hY] at h8; linarith
    · exfalso
      rw [hpc, hY] at h8
      linarith
  have hT := PivotsS1Inv.iv_notTwo htop hG hnr c σ
  have key := ul_key hend hG hpc hY
  refine ⟨hpc, fun hca => ?_, fun hcb => ?_⟩
  · have hc0 : inst.start c 0 = inst.start a 0 := by rw [hca]
    have hD : 0 ≤ -1 * ((PivotsS1Inv.gR r s σ c).2 0 - r.posAt s c 0) :=
      ul_gdest σ hσ (r.posAt s c) (colAt r s c) (gviewF (PivotsS1Inv.sn r s) c) (-1)
        (Or.inr rfl) hcs hT hv (fun x hx => by
          have := (key x hx).1
          rw [hpc]
          linarith)
    rw [hpc] at hD
    linarith
  · have hc0 : inst.start c 0 = inst.start b 0 := by rw [hcb]
    have hD : 0 ≤ 1 * ((PivotsS1Inv.gR r s σ c).2 0 - r.posAt s c 0) :=
      ul_gdest σ hσ (r.posAt s c) (colAt r s c) (gviewF (PivotsS1Inv.sn r s) c) 1
        (Or.inl rfl) hcs hT hv (fun x hx => by
          have := (key x hx).2
          rw [hpc]
          linarith)
    rw [hpc] at hD
    linarith

/-- **Invariant `XO`** before a ready time: an end in its vertical move is on the outer side. -/
theorem ul_xo_all (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i j : Fin k) (hij : i ≠ j) (hy : inst.start i 1 = inst.start j 1)
    (htop : ∀ l, inst.start l 1 ≤ inst.start i 1)
    (a b : Fin k) (hab : a ≠ b) (ha : inst.start a 1 = inst.start i 1)
    (hb : inst.start b 1 = inst.start i 1)
    (hend : ∀ l, inst.start l 1 = inst.start i 1 →
      inst.start a 0 ≤ inst.start l 0 ∧ inst.start l 0 ≤ inst.start b 0) :
    ∀ t, (∀ t' ≤ t, ¬ PivotsS1Inv.Ready r t') → XO inst r a b t := by
  intro t
  induction t with
  | zero =>
    intro _ m _ _ y h
    exfalso
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    intro hnr m hm hcol y hph
    have hX := ih (fun t' h => hnr t' (by omega)) m hm
    have hG : ∀ s ≤ t, PivotsS1Inv.G inst r (inst.start i 1) a b s := fun s hs =>
      PivotsS1Inv.iv_all k inst hk hinj hfat r d hadm i j hij hy htop a b hab ha hb hend s
        (fun t' h => hnr t' (by omega))
    have hc := PivotsS1Inv.iv_cases
      (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
      (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
      (r.state t) (r.adv t) (r.ev t) m
    rw [← PivotsS1Inv.iv_step_state] at hc
    rcases hc with ⟨hc, hp⟩ | ⟨-, -, hp⟩ | ⟨hev, a', cf, hph', hc⟩ | ⟨y', q, hy', hq, hc, hp⟩ |
        ⟨-, y', -, -, hp⟩
    · have hcol' : colAt r (t + 1) m = colAt r t m := by
        show ((r.state (t + 1)).conf m).1.2 = _
        rw [hc]; try rfl
      have hpos : r.posAt (t + 1) m = r.posAt t m := by
        show ((r.state (t + 1)).conf m).1.1 = _
        rw [hc]; try rfl
      rw [hp] at hph
      rw [hcol'] at hcol
      rw [hpos]
      exact hX hcol y hph
    · rw [hp] at hph; cases hph
    · obtain ⟨hposcf, σ, hσ, hcol'', hph''⟩ :=
        Bridge.compute_gRule inst r d hadm t m a' cf hev hph'
      obtain ⟨s, hst, hevs, hidles, -, hcf, -⟩ := EntryLook.el_inv r t m a' cf hph'
      subst hcf
      have hc1 : colAt r (t + 1) m = (PivotsS1Inv.gR r s σ m).1 := hcol''
      have hpos : r.posAt (t + 1) m = r.posAt s m := by
        show ((r.state (t + 1)).conf m).1.1 = _
        rw [hc]
        exact hposcf.symm
      have hph2 : (r.state (t + 1)).phase m = .moving (PivotsS1Inv.gR r s σ m).2 := hph''
      rw [hc1] at hcol
      obtain ⟨hps, hout⟩ := ul_rule_out k inst hk hinj hfat r d hadm i htop a b hab ha hb hend s
        (hG s hst.le) (hnr s (by omega)) m hm hidles σ hσ hcol
      rw [hph2] at hph
      injection hph with e
      rw [← e, hpos, hps]
      exact ⟨hout, fun h => le_of_eq (by rw [h]), fun h => le_of_eq (by rw [h])⟩
    · have hcol' : colAt r (t + 1) m = colAt r t m := by
        show ((r.state (t + 1)).conf m).1.2 = _
        rw [hc]; try rfl
      have hpos : r.posAt (t + 1) m = q := by
        show ((r.state (t + 1)).conf m).1.1 = _
        rw [hc]; try rfl
      have hq' : q ∈ segment ℝ (r.posAt t m) y' := hq
      rw [hp, hy'] at hph
      injection hph with e
      rw [hcol'] at hcol
      obtain ⟨h1, h2⟩ := hX hcol y' hy'
      rw [← e, hpos]
      exact ⟨h1, ul_seg_out hq' h2 h1⟩
    · rw [hp] at hph; cases hph

/-- **The nearest line-mate of a departed end is marked.** -/
theorem up_left (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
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
      ∀ c, (c = a ∨ c = b) → colAt r t c ∉ ({cOff, cCand} : Finset Col) →
        ∀ n, inst.start n 1 = inst.start i 1 → n ≠ c →
          (∀ m, inst.start m 1 = inst.start i 1 → m ≠ c →
            |inst.start n 0 - inst.start c 0| ≤ |inst.start m 0 - inst.start c 0|) →
          colAt r t n ≠ cOff := by
  have h0 : r.c₀ = PlaneInstance.initialConf axes_fat ((bhagatProg.run k).at inst.pattern) rfl
      inst := hadm.1
  have hp0 : ∀ l, r.posAt 0 l = inst.start l := fun l => by
    show (r.c₀ l).1.1 = inst.start l
    rw [h0]; rfl
  have hsep0 : ∀ x y, x ≠ y → 2 ≤ dist (inst.start x) (inst.start y) := fun x y hxy => by
    have := PhaseCertUseS1.sep_all_cert k inst hk hinj hfat r d hadm 0 x y hxy
    rwa [hp0, hp0] at this
  intro t
  induction t with
  | zero =>
    intro _ c _ hcol n _ _ _
    exfalso
    have hc0 : colAt r 0 c = cOff := by
      show (r.c₀ c).1.2 = cOff
      rw [h0]; rfl
    rw [hc0] at hcol
    exact hcol (by decide)
  | succ t ih =>
    intro hnr c hcab hcol n hn hnc hnear
    have hG : ∀ s ≤ t + 1, PivotsS1Inv.G inst r (inst.start i 1) a b s := fun s hs =>
      PivotsS1Inv.iv_all k inst hk hinj hfat r d hadm i j hij hy htop a b hab ha hb hend s
        (fun t' h => hnr t' (by omega))
    have hmono := (PivotsS1UpMono.up_mono k inst hk hinj hfat r d hadm i j hij hy htop a b hab
      ha hb hend (t + 1) hnr).2.2
    by_cases hprev : colAt r t c ∈ ({cOff, cCand} : Finset Col)
    swap
    · exact (hmono t n (by omega) hn).1
        (ih (fun t' h => hnr t' (by omega)) c hcab hprev n hn hnc hnear)
    have hc := PivotsS1Inv.iv_cases
      (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
      (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
      (r.state t) (r.adv t) (r.ev t) c
    rw [← PivotsS1Inv.iv_step_state] at hc
    rcases hc with ⟨hc, -⟩ | ⟨-, hc, -⟩ | ⟨hev, a', cf, hph', -⟩ | ⟨y', q, -, -, hc, -⟩ |
        ⟨-, y', -, hc, -⟩
    · exfalso
      apply hcol
      have e : colAt r (t + 1) c = colAt r t c := by
        show ((r.state (t + 1)).conf c).1.2 = _
        rw [hc]; try rfl
      rw [e]; exact hprev
    · exfalso
      apply hcol
      have e : colAt r (t + 1) c = colAt r t c := by
        show ((r.state (t + 1)).conf c).1.2 = _
        rw [hc]; try rfl
      rw [e]; exact hprev
    · obtain ⟨-, σ, hσ, hcol'', -⟩ := Bridge.compute_gRule inst r d hadm t c a' cf hev hph'
      obtain ⟨s, hst, hevs, hidles, -, hcf, hcolst⟩ := EntryLook.el_inv r t c a' cf hph'
      subst hcf
      have hc1 : colAt r (t + 1) c = (PivotsS1Inv.gR r s σ c).1 := hcol''
      have hcs : colAt r s c ∈ ({cOff, cCand} : Finset Col) := by
        have e : colAt r t c = colAt r s c := hcolst
        rw [← e]; exact hprev
      by_cases hns : colAt r s n = cOff
      swap
      · exact (hmono s n (by omega) hn).1 hns
      exfalso
      have hGs := hG s (by omega)
      have hnrs : ¬ PivotsS1Inv.Ready r s := hnr s (by omega)
      have hsep := PhaseCertUseS1.sep_all_cert k inst hk hinj hfat r d hadm s
      have hX := ul_xo_all k inst hk hinj hfat r d hadm i j hij hy htop a b hab ha hb hend s
        (fun t' h => hnr t' (by omega))
      have hY : inst.start c 1 = inst.start i 1 := by
        rcases hcab with rfl | rfl
        · exact ha
        · exact hb
      have hpc : r.posAt s c = inst.start c := by
        rcases (hGs c).2 hcab with ⟨-, hp, -⟩ | ⟨h2, -⟩ | ⟨h3, -⟩
        · exact hp
        · rw [h2] at hcs; exact absurd hcs (by decide)
        · rcases h3 with h | h | h <;> rw [h] at hcs <;> exact absurd hcs (by decide)
      have hpn : r.posAt s n = inst.start n := by
        by_cases hnab : n = a ∨ n = b
        · rcases (hGs n).2 hnab with ⟨-, hp, -⟩ | ⟨h2, -⟩ | ⟨h3, -⟩
          · exact hp
          · rw [h2] at hns; exact absurd hns (by decide)
          · rcases h3 with h | h | h <;> rw [h] at hns <;> exact absurd hns (by decide)
        · obtain ⟨h1, h2⟩ := not_or.1 hnab
          exact ((hGs n).1 h1 h2).2.1
      have hse : SeesFatBoundary (r.posAt s) c n := by
        refine ul_sight (r.posAt s) hsep c n (Ne.symm hnc) (inst.start i 1)
          (by rw [hpc, hY]) (by rw [hpn, hn]) ?_ ?_
        · intro m hmc hmn hmY
          have hm := PivotsS1Inv.iv_at_Y hGs m hmY.le
          have hmY' : inst.start m 1 = inst.start i 1 := by rw [← hm]; exact hmY
          have hle := hnear m hmY' hmc
          rw [hm, hpc, hpn]
          rintro ⟨h1, h2⟩
          rcases le_total (inst.start c 0) (inst.start n 0) with h | h
          · rw [min_eq_left h] at h1
            rw [max_eq_right h] at h2
            rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2 h1.le)] at hle
            linarith
          · rw [min_eq_right h] at h1
            rw [max_eq_left h] at h2
            rw [abs_of_nonpos (sub_nonpos.2 h), abs_of_nonpos (sub_nonpos.2 h2.le)] at hle
            linarith
        · intro m hmc hmn
          by_cases hmab : m = a ∨ m = b
          · rcases (hGs m).2 hmab with ⟨-, hp, -⟩ | ⟨hc2, -, -, hmv⟩ | ⟨-, h8, -⟩
            · left; rw [hp]; exact htop m
            · rcases hmv with ⟨y, hph, -⟩ | ⟨-, h8⟩
              · have hout := (hX m hmab hc2 y hph).2
                right; right
                rw [hpc, hpn]
                rcases hcab with hca | hcb <;> rcases hmab with hma | hmb
                · exact absurd (hma.trans hca.symm) hmc
                · left
                  have hnb : n ≠ b := fun h => hmn (hmb.trans h.symm)
                  have e1 : inst.start c 0 + 2 ≤ inst.start b 0 := by
                    rw [hca]
                    exact ul_gap (hsep0 a b hab) (ha.trans hb.symm) (hend a ha).2
                  have e2 : inst.start n 0 + 2 ≤ inst.start b 0 :=
                    ul_gap (hsep0 n b hnb) (hn.trans hb.symm) (hend n hn).2
                  have e3 := hout.2 hmb
                  have := max_le (show inst.start c 0 ≤ r.posAt s m 0 - 2 by linarith)
                    (show inst.start n 0 ≤ r.posAt s m 0 - 2 by linarith)
                  linarith
                · right
                  have hna : a ≠ n := fun h => hmn (hma.trans h)
                  have e1 : inst.start a 0 + 2 ≤ inst.start c 0 := by
                    rw [hcb]
                    exact ul_gap (hsep0 a b hab) (ha.trans hb.symm) (hend a ha).2
                  have e2 : inst.start a 0 + 2 ≤ inst.start n 0 :=
                    ul_gap (hsep0 a n hna) (ha.trans hn.symm) (hend n hn).1
                  have e3 := hout.1 hma
                  exact le_min (by linarith) (by linarith)
                · exact absurd (hmb.trans hcb.symm) hmc
              · right; left; linarith
            · right; left; linarith
          · obtain ⟨h1, h2⟩ := not_or.1 hmab
            left
            rw [((hGs m).1 h1 h2).2.1]
            exact htop m
      have hfl : flipX σ (r.posAt s n) ≠ flipX σ (r.posAt s c) := fun h => by
        have h2 := hsep n c hnc
        rw [PivotsS1Inv.iv_flip_inj hσ h, dist_self] at h2
        norm_num at h2
      have hin := PivotsS1Inv.iv_in_view r s c n σ hnc hse
      have hline : (flipX σ (r.posAt s n), colAt r s n) ∈ lineS (flipX σ (r.posAt s c))
          ((gviewF (PivotsS1Inv.sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2)) := by
        refine Finset.mem_filter.2 ⟨PivotsS1Inv.iv_mem_oth hin hfl, ?_⟩
        show flipX σ (r.posAt s n) 1 = flipX σ (r.posAt s c) 1
        rw [EntryRule.er_fl1, EntryRule.er_fl1, hpn, hpc, hn, hY]
      have hT := PivotsS1Inv.iv_notTwo htop hGs hnrs c σ
      apply hcol
      rw [hc1]
      show (bRule (flipX σ (r.posAt s c)) (colAt r s c)
        ((gviewF (PivotsS1Inv.sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2))).1 ∈ _
      rcases Finset.mem_insert.1 hcs with hco | hcc
      · rw [hco, PivotsS1Inv.iv_b_off _ _ _ (Or.inl rfl) hT]
        have key := ul_key hend hGs hpc hY
        have hcor0 : IsCorner (r.posAt s c) (gviewF (PivotsS1Inv.sn r s) c) := by
          rcases hcab with hca | hcb
          · rintro ⟨⟨x, hx, hxl⟩, -⟩
            have := (key x hx).1
            rw [hpc, hca] at hxl
            linarith
          · rintro ⟨-, ⟨x, hx, hxr⟩⟩
            have := (key x hx).2
            rw [hpc, hcb] at hxr
            linarith
        have hcor := PivotsS1Inv.iv_corner_flip hσ _ _ hcor0
        have hb4 : ¬ EntryRule.Branch4 (flipX σ (r.posAt s c))
            ((gviewF (PivotsS1Inv.sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2)) :=
          fun hb4 => PhaseCertUseS1.no_branch4_end_cert k inst hk hinj hfat r d hadm i j hij hy
            htop a b hab ha hb hend s c hcab hco (EntryRule.er_branch4 hσ _ _ hb4)
        rcases ul_sel_mark _ _ hcor ⟨_, hline⟩ hb4 with h | h <;> rw [h] <;> decide
      · rw [Finset.mem_singleton.1 hcc, PivotsS1Inv.iv_b_cand, ul_cand _ _ ⟨_, hline, hns⟩]
        dsimp only
        decide
    · exfalso
      apply hcol
      have e : colAt r (t + 1) c = colAt r t c := by
        show ((r.state (t + 1)).conf c).1.2 = _
        rw [hc]; try rfl
      rw [e]; exact hprev
    · exfalso
      apply hcol
      have e : colAt r (t + 1) c = colAt r t c := by
        show ((r.state (t + 1)).conf c).1.2 = _
        rw [hc]; try rfl
      rw [e]; exact hprev

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1UpLeft
