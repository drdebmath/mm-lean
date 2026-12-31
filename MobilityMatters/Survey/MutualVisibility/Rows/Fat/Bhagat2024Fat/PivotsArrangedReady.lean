module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Arranged
public import MobilityMatters.Assemble.Plane.ComposeFacts

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): the ready time of the arranged phase

Hub task #6242 (part of #924).  `Pivots.pivots_ready` gives a time with `Pivots.PivotsReady`;
`Count.count_all` and `FinalRun.final_sight` asked for `ArrangedInv.ReadyAt` (the definition of `Arranged.ArrangedReady` until
22 Dec 2026; it is now `PhaseCertificate.ReadyW`), which adds the gap `14`, clause (a) "no stale *Look*" and clause (b) "no pending pivot move".

**The requested statement `pivots_arranged_ready` is false, for every epoch bound**
(`not_pivots_arranged_ready`), because of clause (a) alone.  Counterexample, three robots:
`a = (-2, 0)`, `b = (2, 0)`, `l = (1, -4)` (case S1).  `a` and `b` are marked, rise to height `32` and
move to `x = -1170`, `1170` together.  `a` turns `pivot`, looks while `b` still shows `horizontal move`
and holds this snapshot; `b` turns `pivot` (time `24`, pivots ready); `l` looks, sees two pivots and
starts its dodge (time `27`); only then `a` computes.  Before `24` there is at most one pivot, at `24`-`26` the
snapshot of `a` is stale, and from `27` on `l` never shows `off` or `mid` again.  After the 30 events
listed in `preL` the robots do full cycles in turn, so the run is fair and admitted.

**What holds instead**: `pivots_arranged_ready_weak`, with the same bound `4 k + 20`, where clause (a) is
the one of `PhaseCertificate.ReadyW` (#3721): a held snapshot is of the ready form, or its *Compute*
moves nobody and keeps `pivot`, resp. `off`/`mid`.  The arranged phase needs `PivotsReady` only
(`arranged_holds_of_pivots`); the gap and (b) follow from it (`gap_pending_of_pivotsReady`).
The constants `65 k + 64` of `ProgressStmt bhagatProg 65 64` need no change.

| source | Lean name | status |
|---|---|---|
| (hub task #6242) `pivots_ready` with `ArrangedInv.ReadyAt` | `not_pivots_arranged_ready`, `arrangedReady_never` | REFUTED (any bound) |
| (ruling on #3416) clause (a), no stale *Look* | `NoStaleLook`, `noStaleLook_never` | DEFINED / REFUTED (at every ready time of the run) |
| (ruling on #3416) clause (f′), gap at least `14`, and clause (b) | `gap_pending_of_pivotsReady` | PROVED (at every ready time) |
| [Bhagat2024Fat] Lemmas 3.1, 3.2, 3.4 (pivots ready, clause (a) weakened) | `pivots_arranged_ready_weak` | PROVED (bound `4 k + 20`) |
| [Bhagat2024Fat] §3.4-3.5 (arranged configuration from `PivotsReady`) | `arranged_holds_of_pivots` | PROVED |

This is no error of [Bhagat2024Fat]: clause (a) is a condition of this formalisation, not of the paper.
No survey row is booked.  Import closure over 60: waived (imports the phase certificate).
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsArrangedReady

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- Points are equal when their coordinates are. -/
theorem pt_eq (a b c d : ℝ) : ((!₂[a, b] : P) = !₂[c, d]) ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun (congrArg WithLp.ofLp h) 0,
      by simpa using congrFun (congrArg WithLp.ofLp h) 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- The distance of two points in coordinates. -/
theorem pt_dist (a b c d : ℝ) :
    dist (!₂[a, b] : P) !₂[c, d] = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- The view of a top robot at `(ε h, y)` with its partner at `(-ε h, y)` and the low robot. -/
noncomputable def vw (ε u h y : ℝ) (c c' : Col) : Finset (P × Col) :=
  {(!₂[ε * h, y], c), (!₂[-(ε * h), y], c'), (!₂[u, -4], cOff)}

/-- The other robots of the view. -/
theorem vw_oth {ε u h y : ℝ} {c c' : Col} (hε : ε = 1 ∨ ε = -1) (hh : 0 < h) (hy : 0 ≤ y) :
    oth !₂[ε * h, y] (vw ε u h y c c') = {(!₂[-(ε * h), y], c'), (!₂[u, -4], cOff)} := by
  have h1 : ¬ (-(ε * h) = ε * h) := by rcases hε with rfl | rfl <;> intro h <;> linarith
  have h2 : ¬ ((-4 : ℝ) = y) := by intro h; linarith
  simp [oth, vw, Finset.filter_insert, Finset.filter_singleton, h1, h2]

/-- The robots on the own line of the view: the partner. -/
theorem vw_line {ε u h y : ℝ} {c c' : Col} (hε : ε = 1 ∨ ε = -1) (hh : 0 < h) (hy : 0 ≤ y) :
    lineS !₂[ε * h, y] (vw ε u h y c c') = {(!₂[-(ε * h), y], c')} := by
  have h2 : ¬ ((-4 : ℝ) = y) := by intro h; linarith
  rw [lineS, vw_oth hε hh hy]
  simp [Finset.filter_insert, Finset.filter_singleton, h2]

/-- Nobody is above a top robot. -/
theorem vw_above {ε u h y : ℝ} {c c' : Col} (hε : ε = 1 ∨ ε = -1) (hh : 0 < h) (hy : 0 ≤ y) :
    aboveS !₂[ε * h, y] (vw ε u h y c c') = ∅ := by
  have h2 : ¬ (y < -4) := by linarith
  rw [aboveS, vw_oth hε hh hy]
  simp [Finset.filter_insert, Finset.filter_singleton, h2]

/-- The low robot is below a top robot. -/
theorem vw_below {ε u h y : ℝ} {c c' : Col} (hε : ε = 1 ∨ ε = -1) (hh : 0 < h) (hy : 0 ≤ y) :
    belowS !₂[ε * h, y] (vw ε u h y c c') = {(!₂[u, -4], cOff)} := by
  have h2 : (-4 : ℝ) < y := by linarith
  rw [belowS, vw_oth hε hh hy]
  simp [Finset.filter_insert, Finset.filter_singleton, h2]

/-- `off` at the start: marked `cand`. -/
theorem rule_off {ε u : ℝ} (hε : ε = 1 ∨ ε = -1) :
    bRule !₂[ε * 2, 0] cOff (vw ε u 2 0 cOff cOff) = (cCand, !₂[ε * 2, 0]) := by
  have hp : pivs (vw ε u 2 0 cOff cOff) = ∅ := by
    simp (config := {decide := true}) [pivs, vw, Finset.filter_insert, Finset.filter_singleton]
  have h2 : ¬ TwoPiv (vw ε u 2 0 cOff cOff) := by
    intro h; have := h.1; rw [hp] at this; simp at this
  have hl := vw_line (u := u) (c := cOff) (c' := cOff) hε (by norm_num : (0 : ℝ) < 2) le_rfl
  have ha := vw_above (u := u) (c := cOff) (c' := cOff) hε (by norm_num : (0 : ℝ) < 2) le_rfl
  have hc : IsCorner !₂[ε * 2, 0] (vw ε u 2 0 cOff cOff) := by
    rw [IsCorner, hl]
    rintro ⟨⟨x, hx, h3⟩, z, hz, h4⟩
    rw [Finset.mem_singleton] at hx hz
    subst hx; subst hz
    exact absurd h3 (not_lt.2 h4.le)
  have hall : ∀ x ∈ vw ε u 2 0 cOff cOff, x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid := by
    simp [vw]
  have hb : bRule !₂[ε * 2, 0] cOff (vw ε u 2 0 cOff cOff)
      = selectRule !₂[ε * 2, 0] cOff (vw ε u 2 0 cOff cOff) := by
    unfold bRule offRule
    rw [ite_eq_left (Or.inl rfl), ite_eq_right (fun h => h2 h.1)]
  rw [hb, selectRule, ite_eq_right (fun h => h rfl), ite_eq_left ⟨ha, hall⟩,
    ite_eq_right (by rw [hl]; exact Finset.singleton_ne_empty _), markCol, ite_eq_left hc]

/-- `cand`, the partner `cand`: up by `32`. -/
theorem rule_cand {ε u : ℝ} (hε : ε = 1 ∨ ε = -1) :
    bRule !₂[ε * 2, 0] cCand (vw ε u 2 0 cCand cCand) = (cVmove, !₂[ε * 2, 32]) := by
  have hl := vw_line (u := u) (c := cCand) (c' := cCand) hε (by norm_num : (0 : ℝ) < 2) le_rfl
  have ho := vw_oth (u := u) (c := cCand) (c' := cCand) hε (by norm_num : (0 : ℝ) < 2) le_rfl
  have hd : dist (!₂[-(ε * 2), 0] : P) !₂[ε * 2, 0] = 4 := by
    rw [pt_dist, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
    rcases hε with rfl | rfl <;> norm_num
  have hd' : 4 ≤ dist (!₂[u, -4] : P) !₂[ε * 2, 0] := by
    rw [pt_dist]; apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (u - ε * 2)]
  have hn : nearD !₂[ε * 2, 0] (vw ε u 2 0 cCand cCand) = 4 := by
    unfold nearD
    rw [dite_eq_left (by rw [ho]; simp)]
    apply le_antisymm
    · refine (Finset.inf'_le _ (b := (!₂[-(ε * 2), 0], cCand)) (by rw [ho]; simp)).trans hd.le
    · apply Finset.le_inf'
      intro x hx
      rw [ho] at hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hd.ge
      · rw [Finset.mem_singleton] at hx; subst hx; exact hd'
  have hv : vDest !₂[ε * 2, 0] (vw ε u 2 0 cCand cCand) = !₂[ε * 2, 32] := by
    have hnt : ¬ ∃ x ∈ lineS !₂[ε * 2, 0] (vw ε u 2 0 cCand cCand), dist x.1 !₂[ε * 2, 0] = 2 := by
      rw [hl]; rintro ⟨x, hx, h⟩
      rw [Finset.mem_singleton] at hx; subst hx
      rw [hd] at h; norm_num at h
    unfold vDest
    rw [ite_eq_right hnt, hn]
    have : ⌈(4 : ℝ)⌉₊ = 4 := by exact_mod_cast Nat.ceil_natCast (R := ℝ) 4
    rw [this, pt_eq]; norm_num
  have hb : bRule !₂[ε * 2, 0] cCand (vw ε u 2 0 cCand cCand)
      = candRule !₂[ε * 2, 0] (vw ε u 2 0 cCand cCand) := by
    simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  rw [hb, candRule, ite_eq_left (by rw [hl]; simp), hv]

/-- `vertical move`, the partner too: outward by `1168`. -/
theorem rule_vmove {ε u : ℝ} (hε : ε = 1 ∨ ε = -1) (hu : u = 1 ∨ u = -1) :
    bRule !₂[ε * 2, 32] cVmove (vw ε u 2 32 cVmove cVmove) = (cHmove, !₂[ε * 1170, 32]) := by
  have h32 : (0 : ℝ) ≤ 32 := by norm_num
  have ho := vw_oth (u := u) (c := cVmove) (c' := cVmove) hε (by norm_num : (0 : ℝ) < 2) h32
  have hbl := vw_below (u := u) (c := cVmove) (c' := cVmove) hε (by norm_num : (0 : ℝ) < 2) h32
  have hy : hl2Y !₂[ε * 2, 32] (vw ε u 2 32 cVmove cVmove) = -4 := by
    unfold hl2Y; simp only [hbl]; simp
  have hcard : (oth !₂[ε * 2, 32] (vw ε u 2 32 cVmove cVmove)).card = 2 := by
    rw [ho, Finset.card_pair]
    simp (config := {decide := true})
  have hf1 : 36 < farD !₂[ε * 2, 32] (vw ε u 2 32 cVmove cVmove) := by
    unfold farD
    rw [dite_eq_left (by rw [ho]; simp)]
    refine lt_of_lt_of_le ?_ (Finset.le_sup' _ (b := (!₂[u, -4], cOff)) (by rw [ho]; simp))
    show 36 < dist (!₂[u, -4] : P) !₂[ε * 2, 32]
    rw [pt_dist]; apply Real.lt_sqrt_of_sq_lt
    rcases hε with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num
  have hf2 : farD !₂[ε * 2, 32] (vw ε u 2 32 cVmove cVmove) ≤ 37 := by
    unfold farD
    rw [dite_eq_left (by rw [ho]; simp)]
    apply Finset.sup'_le
    intro x hx
    rw [ho] at hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · show dist (!₂[-(ε * 2), 32] : P) !₂[ε * 2, 32] ≤ 37
      rw [pt_dist]; apply Real.sqrt_le_iff.2
      rcases hε with rfl | rfl <;> norm_num
    · rw [Finset.mem_singleton] at hx; subst hx
      show dist (!₂[u, -4] : P) !₂[ε * 2, 32] ≤ 37
      rw [pt_dist]; apply Real.sqrt_le_iff.2
      rcases hε with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num
  have hceil : ⌈farD !₂[ε * 2, 32] (vw ε u 2 32 cVmove cVmove) + ((!₂[ε * 2, 32] : P) 1 -
      hl2Y !₂[ε * 2, 32] (vw ε u 2 32 cVmove cVmove))⌉₊ = 73 := by
    rw [hy, Nat.ceil_eq_iff (by norm_num)]
    have : (!₂[ε * 2, 32] : P) 1 = 32 := by simp
    rw [this]; push_cast
    constructor <;> linarith
  have hcd : candS !₂[ε * 2, 32] (vw ε u 2 32 cVmove cVmove) = {(!₂[-(ε * 2), 32], cVmove)} := by
    rw [candS, ho]
    simp (config := {decide := true}) [Finset.filter_insert, Finset.filter_singleton]
  have hs : hSide !₂[ε * 2, 32] (vw ε u 2 32 cVmove cVmove) = ε := by
    unfold hSide
    simp only [hcd, Finset.singleton_nonempty, ite_true, Finset.mem_singleton, exists_eq_left]
    rcases hε with rfl | rfl <;> norm_num
  have hb : bRule !₂[ε * 2, 32] cVmove (vw ε u 2 32 cVmove cVmove)
      = (cHmove, hDest !₂[ε * 2, 32] (vw ε u 2 32 cVmove cVmove)) := by
    simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  rw [hb, hDest, hs, hcard, hceil]
  refine Prod.ext rfl ((pt_eq _ _ _ _).2 ⟨?_, by simp⟩)
  simp; ring

/-- `horizontal move`, the partner level with it and `horizontal move` or `pivot`: `pivot`. -/
theorem rule_hmove {ε u : ℝ} {c' : Col} (hε : ε = 1 ∨ ε = -1) (hc : c' = cHmove ∨ c' = cPivot) :
    bRule !₂[ε * 1170, 32] cHmove (vw ε u 1170 32 cHmove c') = (cPivot, !₂[ε * 1170, 32]) := by
  have h32 : (0 : ℝ) ≤ 32 := by norm_num
  have ho := vw_oth (u := u) (c := cHmove) (c' := c') hε (by norm_num : (0 : ℝ) < 1170) h32
  have hb : bRule !₂[ε * 1170, 32] cHmove (vw ε u 1170 32 cHmove c')
      = hmoveRule !₂[ε * 1170, 32] (vw ε u 1170 32 cHmove c') := by
    simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  have h1 : ¬ ((oth !₂[ε * 1170, 32] (vw ε u 1170 32 cHmove c')).filter
      (fun x => x.2 ∈ moverS1 ∧ (!₂[ε * 1170, 32] : P) 1 < x.1 1)).Nonempty := by
    rw [ho]; rintro ⟨x, hx⟩
    obtain ⟨hx, -, h⟩ := Finset.mem_filter.1 hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · simp at h
    · rw [Finset.mem_singleton] at hx; subst hx; norm_num at h
  have h2 : ¬ ∃ x ∈ oth !₂[ε * 1170, 32] (vw ε u 1170 32 cHmove c'), x.2 = cCand ∨ x.2 = cVmove := by
    rw [ho]; rcases hc with rfl | rfl <;> simp (config := {decide := true})
  have h3 : ¬ ∃ x ∈ oth !₂[ε * 1170, 32] (vw ε u 1170 32 cHmove c'), x.2 = cMid := by
    rw [ho]; rcases hc with rfl | rfl <;> simp (config := {decide := true})
  rw [hb, hmoveRule, dite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h => h3 h.1)]

/-- The low robot sees both pivots: it starts the dodge. -/
theorem rule_low {u : ℝ} (hu : u = 1 ∨ u = -1) :
    (bRule !₂[u, -4] cOff {(!₂[-1170, 32], cPivot), (!₂[1170, 32], cPivot), (!₂[u, -4], cOff)}).1
      = cMv1 := by
  set O : Finset (P × Col) := {(!₂[-1170, 32], cPivot), (!₂[1170, 32], cPivot), (!₂[u, -4], cOff)}
    with hO
  have hp : pivs O = {(!₂[-1170, 32], cPivot), (!₂[1170, 32], cPivot)} := by
    simp (config := {decide := true}) [pivs, hO, Finset.filter_insert, Finset.filter_singleton]
  have hmin : pxMin O = -1170 := by unfold pxMin; simp only [hp]; norm_num
  have hmax : pxMax O = 1170 := by unfold pxMax; simp only [hp]; norm_num
  have hymin : pyMin O = 32 := by unfold pyMin; simp only [hp]; norm_num
  have hY : pY O = 32 := by unfold pY; simp only [hp]; norm_num
  have hcx : cx O = 0 := by unfold cx; rw [hmin, hmax]; norm_num
  have hrad : rad O = 1170 := by unfold rad; rw [hmin, hmax]; norm_num
  have h2 : TwoPiv O := by
    refine ⟨?_, by rw [hymin, hY]⟩
    rw [hp, Finset.card_pair]
    intro h; have := (pt_eq _ _ _ _).1 (Prod.ext_iff.1 h).1; norm_num at this
  have hlow : lowS O = {(!₂[u, -4], cOff)} := by
    unfold lowS; rw [hY, hO]
    simp only [Finset.filter_insert, Finset.filter_singleton]; norm_num
  have hsec : secY O = -4 := by unfold secY; simp only [hlow]; simp
  have hbp : BothPivot O := by
    refine ⟨⟨(!₂[1170, 32], cPivot), by rw [hp]; simp, by rw [hcx]; norm_num, rfl⟩,
      ⟨(!₂[-1170, 32], cPivot), by rw [hp]; simp, by rw [hcx]; norm_num, rfl⟩⟩
  have hsg : sgn ((!₂[u, -4] : P) 0 - cx O) = u := by
    rw [hcx]; rcases hu with rfl | rfl <;> norm_num [sgn]
  have harc : ∀ s, arcS O s = ∅ := by
    intro s; unfold arcS
    apply Finset.filter_eq_empty_iff.2
    rintro x hx ⟨h, -⟩
    rw [hO] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> dsimp only at h <;> exact absurd h (by decide)
  have htop : ∀ s, topY O s = 32 := by
    intro s; unfold topY; simp [harc s, hY]
  have hfree : FreeS O u := by
    unfold FreeS arcX
    rw [htop, hcx, hrad, hY]
    have : Real.sqrt ((1170 : ℝ) ^ 2 - (32 - 32) ^ 2) = 1170 := by
      rw [sub_self]; norm_num
    rw [this]
    rcases hu with rfl | rfl <;> norm_num
  have hsel : DodgeSel !₂[u, -4] O := by
    unfold DodgeSel
    rw [hsg]
    refine ⟨by rcases hu with rfl | rfl <;> norm_num, ?_, ?_, hfree, ?_⟩
    · unfold pivX; rw [hmin, hmax]
      rcases hu with rfl | rfl <;> norm_num
    · intro x hx
      have hx' : x ∈ lowS O := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
      rw [hlow, Finset.mem_singleton] at hx'
      subst hx'; simp
    · intro x hx h
      rw [hO] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> dsimp only at h <;> exact absurd h (by decide)
  have hb : bRule !₂[u, -4] cOff O = interRule !₂[u, -4] cOff O := by
    unfold bRule offRule
    rw [ite_eq_left (Or.inl rfl), ite_eq_left ⟨h2, by rw [hY]; norm_num⟩]
  rw [hb, interRule, ite_eq_right (by rw [hsec]; simp), ite_eq_left hbp, ite_eq_left hsel]

/-- The colours of a robot that started its dodge. -/
def goneFam : Finset Col := {cMv1, cMv2, cMv3, cMv4, cVertex, cEmove}

/-- The rule keeps these colours. -/
theorem gone_rule (p : P) (col : Col) (O : Finset (P × Col)) (h : col ∈ goneFam) :
    (bRule p col O).1 ∈ goneFam := by
  simp only [goneFam, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [bRule, mvRule, vertexRule, ite_true, ite_false] <;>
    split_ifs <;> simp [goneFam]



/-! ## Sight -/

/-- Three robots: `i` sees `j` when the third disc is farther than `1` from their line, whose normal
vector is `(α, β)`. -/
theorem sees_sep (c : Fin 3 → P) (i j : Fin 3) (α β : ℝ) (hd : 2 ≤ dist (c i) (c j))
    (h0 : α * (c j 0 - c i 0) + β * (c j 1 - c i 1) = 0)
    (hm : ∀ m, m ≠ i → m ≠ j →
      α ^ 2 + β ^ 2 < (α * (c m 0 - c i 0) + β * (c m 1 - c i 1)) ^ 2) :
    SeesFatBoundary c i j := by
  refine seesFatBoundary_of_openSegment hd fun m hmi hmj => ?_
  apply Set.eq_empty_iff_forall_notMem.2
  rintro z ⟨⟨a, b, -, -, hab, rfl⟩, hz⟩
  rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two,
    Real.sqrt_le_iff, one_pow] at hz
  replace hz := hz.2
  simp only [Real.dist_eq, sq_abs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hz
  have h1 := hm m hmi hmj
  obtain rfl : a = 1 - b := by linarith
  set u := (1 - b) * c i 0 + b * c j 0 - c m 0 with hu
  set v := (1 - b) * c i 1 + b * c j 1 - c m 1 with hv
  have h2 : α * (c m 0 - c i 0) + β * (c m 1 - c i 1) = -(α * u + β * v) := by
    rw [hu, hv]; linear_combination b * h0
  rw [h2] at h1
  nlinarith [sq_nonneg (α * v - β * u), sq_nonneg α, sq_nonneg β,
    mul_nonneg (add_nonneg (sq_nonneg α) (sq_nonneg β)) (sub_nonneg.2 hz)]

/-- The positions and colours: `a = (-h, y)`, `b = (h, y)`, the low robot at `(1, -4)`. -/
noncomputable abbrev cfg (h y : ℝ) (c0 c1 c2 : Col) : Fin 3 → P × Col :=
  ![(!₂[-h, y], c0), (!₂[h, y], c1), (!₂[1, -4], c2)]

/-- In the three configurations of the run all robots see each other. -/
theorem cfg_sees {h y : ℝ} (hhy : (h = 2 ∧ y = 0) ∨ (h = 2 ∧ y = 32) ∨ (h = 1170 ∧ y = 32))
    (c0 c1 c2 : Col) (i j : Fin 3) (hij : j ≠ i) :
    SeesFatBoundary (fun l => (cfg h y c0 c1 c2 l).1) i j := by
  have hd : 2 ≤ dist (cfg h y c0 c1 c2 i).1 (cfg h y c0 c1 c2 j).1 := by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp only [cfg, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
         rw [pt_dist]; apply Real.le_sqrt_of_sq_le
         rcases hhy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num)
  refine sees_sep _ i j ((cfg h y c0 c1 c2 j).1 1 - (cfg h y c0 c1 c2 i).1 1)
    (-((cfg h y c0 c1 c2 j).1 0 - (cfg h y c0 c1 c2 i).1 0)) hd (by ring) ?_
  intro m hmi hmj
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (fin_cases m <;> first
        | exact absurd rfl hmi
        | exact absurd rfl hmj
        | (rcases hhy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [cfg] <;> norm_num))

/-- The view of every robot is the whole configuration. -/
theorem cfg_view {h y : ℝ} (hhy : (h = 2 ∧ y = 0) ∨ (h = 2 ∧ y = 32) ∨ (h = 1170 ∧ y = 32))
    (c0 c1 c2 : Col) (i : Fin 3) :
    gviewF (cfg h y c0 c1 c2) i =
      {(!₂[-h, y], c0), (!₂[h, y], c1), (!₂[1, -4], c2)} := by
  ext x
  rw [Bridge.fb_mem_gviewF]
  constructor
  · rintro ⟨j, -, rfl⟩
    fin_cases j <;> simp [cfg]
  · intro hx
    have key : ∀ j, j = i ∨ (j ≠ i ∧ SeesFatBoundary (fun l => (cfg h y c0 c1 c2 l).1) i j) :=
      fun j => (em (j = i)).imp_right fun hj => ⟨hj, cfg_sees hhy c0 c1 c2 i j hj⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, key 0, rfl⟩
    · exact ⟨1, key 1, rfl⟩
    · exact ⟨2, key 2, rfl⟩

/-- The reflection of a point in coordinates. -/
theorem flip_pt (σ x y : ℝ) : flipX σ !₂[x, y] = !₂[σ * x, y] := by simp [flipX]

/-- The rule of `a`, in global coordinates. -/
theorem grule_a {h y : ℝ} (hhy : (h = 2 ∧ y = 0) ∨ (h = 2 ∧ y = 32) ∨ (h = 1170 ∧ y = 32))
    {c0 c1 c' : Col} {h' y' : ℝ}
    (hr : ∀ ε u : ℝ, (ε = 1 ∨ ε = -1) → (u = 1 ∨ u = -1) →
      bRule !₂[ε * h, y] c0 (vw ε u h y c0 c1) = (c', !₂[ε * h', y']))
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    gRule σ (cfg h y c0 c1 cOff 0).1 (cfg h y c0 c1 cOff 0).2 (gviewF (cfg h y c0 c1 cOff) 0)
      = (c', !₂[-h', y']) := by
  have hO : (gviewF (cfg h y c0 c1 cOff) 0).image (fun x => (flipX σ x.1, x.2))
      = vw (-σ) σ h y c0 c1 := by
    rw [cfg_view hhy]
    simp [Finset.image_insert, flip_pt, vw]
  have hp : flipX σ (cfg h y c0 c1 cOff 0).1 = !₂[-σ * h, y] := by
    show flipX σ !₂[-h, y] = _
    rw [flip_pt, pt_eq]; exact ⟨by ring, rfl⟩
  have h1 := hr (-σ) σ (by rcases hσ with rfl | rfl <;> simp) hσ
  unfold gRule
  rw [hO, hp]
  show ((bRule !₂[-σ * h, y] c0 _).1, flipX σ (bRule !₂[-σ * h, y] c0 _).2) = _
  rw [h1]
  refine Prod.ext rfl ?_
  show flipX σ !₂[-σ * h', y'] = _
  rw [flip_pt, pt_eq]
  exact ⟨by rcases hσ with rfl | rfl <;> ring, rfl⟩

/-- The rule of `b`, in global coordinates. -/
theorem grule_b {h y : ℝ} (hhy : (h = 2 ∧ y = 0) ∨ (h = 2 ∧ y = 32) ∨ (h = 1170 ∧ y = 32))
    {c0 c1 c' : Col} {h' y' : ℝ}
    (hr : ∀ ε u : ℝ, (ε = 1 ∨ ε = -1) → (u = 1 ∨ u = -1) →
      bRule !₂[ε * h, y] c1 (vw ε u h y c1 c0) = (c', !₂[ε * h', y']))
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    gRule σ (cfg h y c0 c1 cOff 1).1 (cfg h y c0 c1 cOff 1).2 (gviewF (cfg h y c0 c1 cOff) 1)
      = (c', !₂[h', y']) := by
  have hO : (gviewF (cfg h y c0 c1 cOff) 1).image (fun x => (flipX σ x.1, x.2))
      = vw σ σ h y c1 c0 := by
    rw [cfg_view hhy, Finset.insert_comm]
    simp [Finset.image_insert, flip_pt, vw]
  have h1 := hr σ σ hσ hσ
  unfold gRule
  rw [hO]
  show ((bRule (flipX σ !₂[h, y]) c1 _).1, flipX σ (bRule (flipX σ !₂[h, y]) c1 _).2) = _
  rw [flip_pt, h1]
  refine Prod.ext rfl ?_
  show flipX σ !₂[σ * h', y'] = _
  rw [flip_pt, pt_eq]
  exact ⟨by rcases hσ with rfl | rfl <;> ring, rfl⟩

/-- The low robot, seeing both pivots, starts the dodge. -/
theorem grule_low (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (gRule σ (cfg 1170 32 cPivot cPivot cOff 2).1 (cfg 1170 32 cPivot cPivot cOff 2).2
      (gviewF (cfg 1170 32 cPivot cPivot cOff) 2)).1 = cMv1 := by
  have hO : (gviewF (cfg 1170 32 cPivot cPivot cOff) 2).image (fun x => (flipX σ x.1, x.2))
      = {(!₂[-1170, 32], cPivot), (!₂[1170, 32], cPivot), (!₂[σ, -4], cOff)} := by
    rw [cfg_view (Or.inr (Or.inr ⟨rfl, rfl⟩))]
    simp only [Finset.image_insert, Finset.image_singleton, flip_pt]
    rcases hσ with rfl | rfl
    · norm_num
    · rw [Finset.insert_comm]; norm_num
  unfold gRule
  rw [hO]
  show (bRule (flipX σ !₂[1, -4]) cOff _).1 = _
  rw [flip_pt, mul_one]
  exact rule_low hσ

/-! ## The run -/

/-- The first 30 events: `a = 0`, `b = 1` select, rise and move apart together; `a` turns `pivot` and
looks again while `b` still shows `horizontal move`; `b` turns `pivot`; the low robot `2` looks and
computes; only then `a` computes. -/
def preL : List (Assemble.PlaneEvents.Ev 3 P) :=
  [.look 0, .look 1, .compute 0, .compute 1, .arrive 0, .arrive 1,
   .look 0, .look 1, .compute 0, .compute 1, .arrive 0, .arrive 1,
   .look 0, .look 1, .compute 0, .compute 1, .arrive 0, .arrive 1,
   .look 0, .compute 0, .arrive 0, .look 0, .look 1, .compute 1, .arrive 1,
   .look 2, .compute 2, .arrive 2, .compute 0, .arrive 0]

/-- The events: `preL`, then full cycles in turn. -/
def evs (t : ℕ) : Assemble.PlaneEvents.Ev 3 P :=
  if t < 30 then preL.getD t .idle
  else if t % 3 = 0 then .look ⟨t / 3 % 3, Nat.mod_lt _ (by norm_num)⟩
  else if t % 3 = 1 then .compute ⟨t / 3 % 3, Nat.mod_lt _ (by norm_num)⟩
  else .arrive ⟨t / 3 % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The start: `(-2, 0)`, `(2, 0)`, `(1, -4)`. -/
noncomputable def inst0 : PlaneInstance 3 := ⟨fun i => (cfg 2 0 cOff cOff cOff i).1, 0⟩

/-- The run. -/
noncomputable def run0 : Stmts.Run bhagatProg 3 inst0 where
  c₀ := PlaneInstance.initialConf axes_fat ((bhagatProg.run 3).at inst0.pattern) rfl inst0
  ev := evs
  adv := fun _ => Compose.compassAdv 3

/-- No robot crashes. -/
noncomputable def crash0 : PlaneEventCrash run0 :=
  ⟨∅, fun _ => 0, fun _ h => (Set.notMem_empty _ h).elim⟩

/-- The start is legal: no two discs overlap. -/
theorem inst0_fat : FatConfig inst0.start := by
  intro i j hij
  show 2 ≤ dist (cfg 2 0 cOff cOff cOff i).1 (cfg 2 0 cOff cOff cOff j).1
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (simp only [cfg, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
       rw [pt_dist]; apply Real.le_sqrt_of_sq_le; norm_num)

/-- The start positions are distinct. -/
theorem inst0_inj : Function.Injective inst0.start := inst0_fat.injective

section Engine
variable {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
  {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}

/-- *Look*, *Compute*, *Arrive* of one robot in a row complete a cycle from every phase. -/
theorem lca_completes (r : Assemble.PlaneEvents.ERun sys alg paths) (t : ℕ) (i : Fin n)
    (h0 : r.ev t = .look i) (h1 : r.ev (t + 1) = .compute i) (h2 : r.ev (t + 2) = .arrive i) :
    r.Completes (t + 2) i := by
  refine ⟨h2, ?_⟩
  have e1 : r.state (t + 1) = (r.state t).run alg paths (r.adv t) (.look i) := by rw [← h0]; rfl
  have e2 : r.state (t + 2) = (r.state (t + 1)).run alg paths (r.adv (t + 1)) (.compute i) := by
    rw [← h1]; rfl
  have k1 : (r.state (t + 1)).phase i ≠ .idle := by
    rw [e1]
    rcases h : (r.state t).phase i with _ | ⟨a, cf⟩ | y <;>
      simp [Assemble.PlaneEvents.EState.run, h]
  rw [e2]
  rcases h : (r.state (t + 1)).phase i with _ | ⟨a, cf⟩ | y
  · exact absurd h k1
  · simp [Assemble.PlaneEvents.EState.run, h]
  · simp [Assemble.PlaneEvents.EState.run, h]

/-- The state after a *Look* of a waiting robot. -/
theorem eng_look (r : Assemble.PlaneEvents.ERun sys alg paths) (t : ℕ) (i : Fin n)
    (he : r.ev t = .look i) (hp : (r.state t).phase i = .idle) :
    (r.state (t + 1)).conf = (r.state t).conf ∧ (r.state (t + 1)).phase =
      Function.update (r.state t).phase i (.looked (r.adv t) (r.state t).seen) := by
  have e1 : r.state (t + 1) = (r.state t).run alg paths (r.adv t) (.look i) := by rw [← he]; rfl
  rw [e1]; simp [Assemble.PlaneEvents.EState.run, hp]

/-- What a *Compute* keeps. -/
theorem eng_compute (r : Assemble.PlaneEvents.ERun sys alg paths) (t : ℕ) (i : Fin n)
    (he : r.ev t = .compute i) {a : sys.Adv} {cf : Fin n → sys.Pos × sys.Light}
    (hp : (r.state t).phase i = .looked a cf) :
    ((r.state (t + 1)).conf i).1.1 = ((r.state t).conf i).1.1 ∧
      ∀ j, j ≠ i → (r.state (t + 1)).conf j = (r.state t).conf j ∧
        (r.state (t + 1)).phase j = (r.state t).phase j := by
  have e1 : r.state (t + 1) = (r.state t).run alg paths (r.adv t) (.compute i) := by
    rw [← he]; rfl
  rw [e1]
  simp only [Assemble.PlaneEvents.EState.run, hp]
  exact ⟨congrArg (fun z => z.1.1) (Function.update_self i _ (r.state t).conf),
    fun j hj => ⟨Function.update_of_ne hj _ (r.state t).conf, Function.update_of_ne hj _ _⟩⟩

/-- The state after the end of a *Move*. -/
theorem eng_arrive (r : Assemble.PlaneEvents.ERun sys alg paths) (t : ℕ) (i : Fin n)
    (he : r.ev t = .arrive i) {q : sys.Pos} (hp : (r.state t).phase i = .moving q) :
    ((r.state (t + 1)).conf i).1 = (q, ((r.state t).conf i).1.2) ∧
      (∀ j, j ≠ i → (r.state (t + 1)).conf j = (r.state t).conf j) ∧
      (r.state (t + 1)).phase = Function.update (r.state t).phase i .idle := by
  have e1 : r.state (t + 1) = (r.state t).run alg paths (r.adv t) (.arrive i) := by
    rw [← he]; rfl
  rw [e1]
  simp only [Assemble.PlaneEvents.EState.run, hp]
  exact ⟨congrArg Prod.fst (Function.update_self i _ (r.state t).conf),
    fun j hj => Function.update_of_ne hj _ (r.state t).conf, trivial⟩

end Engine

/-- Every robot completes infinitely many cycles. -/
theorem run0_fair (i : Fin 3) (T : ℕ) : ∃ t ≥ T, run0.Completes t i := by
  have hi := i.isLt
  refine ⟨3 * (3 * (T + 10) + i) + 2, by omega, lca_completes run0 _ i ?_ ?_ ?_⟩
  · show evs _ = _
    have h1 : ¬ 3 * (3 * (T + 10) + (i : ℕ)) < 30 := by omega
    have h2 : 3 * (3 * (T + 10) + (i : ℕ)) % 3 = 0 := by omega
    rw [evs, ite_eq_right h1, ite_eq_left h2]
    congr 1; ext; show _ / 3 % 3 = (i : ℕ); omega
  · show evs _ = _
    have h1 : ¬ 3 * (3 * (T + 10) + (i : ℕ)) + 1 < 30 := by omega
    have h2 : ¬ (3 * (3 * (T + 10) + (i : ℕ)) + 1) % 3 = 0 := by omega
    have h3 : (3 * (3 * (T + 10) + (i : ℕ)) + 1) % 3 = 1 := by omega
    rw [evs, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
    congr 1; ext; show _ / 3 % 3 = (i : ℕ); omega
  · show evs _ = _
    have h1 : ¬ 3 * (3 * (T + 10) + (i : ℕ)) + 2 < 30 := by omega
    have h2 : ¬ (3 * (3 * (T + 10) + (i : ℕ)) + 2) % 3 = 0 := by omega
    have h3 : ¬ (3 * (3 * (T + 10) + (i : ℕ)) + 2) % 3 = 1 := by omega
    rw [evs, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    congr 1; ext; show _ / 3 % 3 = (i : ℕ); omega

/-- The run is admitted. -/
theorem run0_admitted : RunAdmitted bhagatProg inst0 run0 crash0 := by
  refine ⟨rfl, ⟨?_, ?_⟩, ?_, fun i _ _ T => run0_fair i T, ?_⟩
  · intro t i
    exact Compose.framesOf_compassFrame_mem .oneAxis
  · intro t i; rfl
  · show AtMostFaulty _ (∅ : Set (Fin 3))
    simp [AtMostFaulty]
  · intro i t h
    exact absurd ⟨t, h⟩ (PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) run0 i)

/-- The phases of the run. -/
abbrev Ph := Assemble.PlaneEvents.Phase
  (PlaneAlgo.system axes_fat ((bhagatProg.run 3).at inst0.pattern))

/-- The state at `t`: positions and colours `X`, phases `φ`. -/
def St (t : ℕ) (X : Fin 3 → P × Col) (φ : Fin 3 → Ph) : Prop :=
  (∀ i, ((run0.state t).conf i).1 = X i) ∧ (run0.state t).phase = φ

/-- The phase after a *Look* at the configuration `X`. -/
noncomputable def lk (X : Fin 3 → P × Col) : Ph := .looked (Compose.compassAdv 3) X
/-- The phase of a robot moving to `q`. -/
def mv (q : P) : Ph := .moving q
/-- The waiting phase. -/
def wt : Ph := .idle

/-- One *Look* on `St`. -/
theorem st_look {t : ℕ} {X : Fin 3 → P × Col} {φ φ' : Fin 3 → Ph} (h : St t X φ) (i : Fin 3)
    (he : evs t = .look i) (hi : φ i = wt) (h' : Function.update φ i (lk X) = φ') :
    St (t + 1) X φ' := by
  obtain ⟨h1, h2⟩ := eng_look run0 t i he ((congrFun h.2 i).trans hi)
  have hs : (run0.state t).seen = X := funext h.1
  refine ⟨fun j => (congrArg Prod.fst (congrFun h1 j)).trans (h.1 j), ?_⟩
  rw [h2, hs, h.2]; exact h'

/-- One *Compute* on `St`, for either sign of the frame. -/
theorem st_compute {t : ℕ} {X X' cf : Fin 3 → P × Col} {φ φ' : Fin 3 → Ph} (h : St t X φ)
    (i : Fin 3) {c : Col} {q : P}
    (he : evs t = .compute i) (hi : φ i = lk cf)
    (hr : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → gRule σ (cf i).1 (cf i).2 (gviewF cf i) = (c, q))
    (hX : Function.update X i ((X i).1, c) = X') (h' : Function.update φ i (mv q) = φ') :
    St (t + 1) X' φ' := by
  have hp : (run0.state t).phase i = .looked (Compose.compassAdv 3) cf := (congrFun h.2 i).trans hi
  obtain ⟨-, σ, hσ, hc, hq⟩ := Bridge.compute_gRule inst0 run0 crash0 run0_admitted t i _ cf he hp
  obtain ⟨k1, k2⟩ := eng_compute run0 t i he hp
  rw [hr σ hσ] at hc hq
  subst hX; subst h'
  refine ⟨fun j => ?_, funext fun j => ?_⟩
  · by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      have k3 := congrArg Prod.fst (h.1 j)
      exact Prod.ext (k1.trans k3) hc
    · rw [Function.update_of_ne hj]
      exact (congrArg Prod.fst (k2 j hj).1).trans (h.1 j)
  · by_cases hj : j = i
    · subst hj
      rw [Function.update_self]; exact hq
    · rw [Function.update_of_ne hj]
      exact (k2 j hj).2.trans (congrFun h.2 j)

/-- One end of a *Move* on `St`. -/
theorem st_arrive {t : ℕ} {X X' : Fin 3 → P × Col} {φ φ' : Fin 3 → Ph} (h : St t X φ)
    (i : Fin 3) {q : P} (he : evs t = .arrive i) (hi : φ i = mv q)
    (hX : Function.update X i (q, (X i).2) = X') (h' : Function.update φ i wt = φ') :
    St (t + 1) X' φ' := by
  obtain ⟨k1, k2, k3⟩ := eng_arrive run0 t i he (q := q) ((congrFun h.2 i).trans hi)
  subst hX; subst h'
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      rw [Function.update_self, ← h.1 j]; exact k1
    · rw [Function.update_of_ne hj]
      exact (congrArg Prod.fst (k2 j hj)).trans (h.1 j)
  · rw [k3, h.2]; rfl

/-- Update of the first entry. -/
theorem up0 {α : Type*} (a b c x : α) : Function.update ![a, b, c] 0 x = ![x, b, c] := by
  funext i; fin_cases i <;> rfl
/-- Update of the second entry. -/
theorem up1 {α : Type*} (a b c x : α) : Function.update ![a, b, c] 1 x = ![a, x, c] := by
  funext i; fin_cases i <;> rfl
/-- Update of the third entry. -/
theorem up2 {α : Type*} (a b c x : α) : Function.update ![a, b, c] 2 x = ![a, b, x] := by
  funext i; fin_cases i <;> rfl

/-- The colours of `St`. -/
theorem st_col {t : ℕ} {X : Fin 3 → P × Col} {φ : Fin 3 → Ph} (h : St t X φ) (i : Fin 3) :
    colAt run0 t i = (X i).2 := congrArg Prod.snd (h.1 i)

/-- Before the ready time: `b` does not show `pivot`, the low robot shows `off`. -/
def Early (t : ℕ) : Prop := colAt run0 t 1 ≠ cPivot ∧ colAt run0 t 2 = cOff

/-- `Early` read from `St`. -/
theorem st_early {t : ℕ} {X : Fin 3 → P × Col} {φ : Fin 3 → Ph} (h : St t X φ)
    (h1 : (X 1).2 ≠ cPivot) (h2 : (X 2).2 = cOff) : Early t :=
  ⟨by rw [st_col h]; exact h1, by rw [st_col h]; exact h2⟩

/-- One common cycle of `a` and `b`. -/
theorem st_round {t : ℕ} {h y h' y' : ℝ} {c c' : Col}
    (hhy : (h = 2 ∧ y = 0) ∨ (h = 2 ∧ y = 32) ∨ (h = 1170 ∧ y = 32))
    (hr : ∀ ε u : ℝ, (ε = 1 ∨ ε = -1) → (u = 1 ∨ u = -1) →
      bRule !₂[ε * h, y] c (vw ε u h y c c) = (c', !₂[ε * h', y']))
    (hc : c ≠ cPivot) (hc' : c' ≠ cPivot)
    (e0 : evs t = .look 0) (e1 : evs (t + 1) = .look 1) (e2 : evs (t + 2) = .compute 0)
    (e3 : evs (t + 3) = .compute 1) (e4 : evs (t + 4) = .arrive 0) (e5 : evs (t + 5) = .arrive 1)
    (h0 : St t (cfg h y c c cOff) ![wt, wt, wt]) :
    St (t + 6) (cfg h' y' c' c' cOff) ![wt, wt, wt] ∧ ∀ s, t ≤ s → s < t + 6 → Early s := by
  have h1 := st_look h0 0 e0 rfl (up0 _ _ _ _)
  have h2 := st_look h1 1 e1 rfl (up1 _ _ _ _)
  have h3 := st_compute h2 0 e2 rfl (grule_a hhy hr) (up0 _ _ _ _) (up0 _ _ _ _)
  have h4 := st_compute h3 1 e3 rfl (grule_b hhy hr) (up1 _ _ _ _) (up1 _ _ _ _)
  have h5 := st_arrive h4 0 e4 rfl (up0 _ _ _ _) (up0 _ _ _ _)
  have h6 := st_arrive h5 1 e5 rfl (up1 _ _ _ _) (up1 _ _ _ _)
  refine ⟨h6, fun s hs hs' => ?_⟩
  obtain rfl | rfl | rfl | rfl | rfl | rfl :
    s = t ∨ s = t + 1 ∨ s = t + 2 ∨ s = t + 3 ∨ s = t + 4 ∨ s = t + 5 := by omega
  · exact st_early h0 hc rfl
  · exact st_early h1 hc rfl
  · exact st_early h2 hc rfl
  · exact st_early h3 hc rfl
  · exact st_early h4 hc' rfl
  · exact st_early h5 hc' rfl

/-- The snapshot `a` holds: `b` still shows `horizontal move`. -/
noncomputable abbrev old : Fin 3 → P × Col := cfg 1170 32 cPivot cHmove cOff

/-- **The prefix of the run**: until `23` the robot `b` is no pivot; at `24`, `25`, `26` both `a`, `b`
show `pivot` and `a` holds the old snapshot; from `27` on the low robot is in its dodge. -/
theorem prefix_facts :
    (∀ s < 24, Early s) ∧
    (∀ s, 24 ≤ s → s < 27 → colAt run0 s 2 = cOff ∧ (run0.state s).phase 0 = lk old) ∧
    St 24 (cfg 1170 32 cPivot cPivot cOff) ![lk old, mv !₂[1170, 32], wt] ∧
    colAt run0 27 2 = cMv1 := by
  have h0 : St 0 (cfg 2 0 cOff cOff cOff) ![wt, wt, wt] := by
    refine ⟨fun i => ?_, funext fun i => by fin_cases i <;> rfl⟩
    fin_cases i <;> rfl
  obtain ⟨h6, b1⟩ := st_round (Or.inl ⟨rfl, rfl⟩) (fun ε u hε _ => rule_off hε)
    (by decide) (by decide) rfl rfl rfl rfl rfl rfl h0
  obtain ⟨h12, b2⟩ := st_round (Or.inl ⟨rfl, rfl⟩) (fun ε u hε _ => rule_cand hε)
    (by decide) (by decide) rfl rfl rfl rfl rfl rfl h6
  obtain ⟨h18, b3⟩ := st_round (Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun ε u hε hu => rule_vmove hε hu)
    (by decide) (by decide) rfl rfl rfl rfl rfl rfl h12
  have hh : ((1170 : ℝ) = 2 ∧ (32 : ℝ) = 0) ∨ ((1170 : ℝ) = 2 ∧ (32 : ℝ) = 32) ∨
    ((1170 : ℝ) = 1170 ∧ (32 : ℝ) = 32) := Or.inr (Or.inr ⟨rfl, rfl⟩)
  have h19 := st_look h18 0 rfl rfl (up0 _ _ _ _)
  have h20 := st_compute h19 0 rfl rfl
    (grule_a hh (fun ε u hε _ => rule_hmove hε (Or.inl rfl))) (up0 _ _ _ _) (up0 _ _ _ _)
  have h21 := st_arrive h20 0 rfl rfl (up0 _ _ _ _) (up0 _ _ _ _)
  have h22 := st_look h21 0 rfl rfl (up0 _ _ _ _)
  have h23 := st_look h22 1 rfl rfl (up1 _ _ _ _)
  have h24 := st_compute h23 1 rfl rfl
    (grule_b hh (fun ε u hε _ => rule_hmove hε (Or.inr rfl))) (up1 _ _ _ _) (up1 _ _ _ _)
  have h25 := st_arrive h24 1 rfl rfl (up1 _ _ _ _) (up1 _ _ _ _)
  have h26 := st_look h25 2 rfl rfl (up2 _ _ _ _)
  refine ⟨fun s hs => ?_, fun s h1 h2 => ?_, h24, ?_⟩
  · by_cases s6 : s < 6
    · exact b1 s (by omega) (by omega)
    by_cases s12 : s < 12
    · exact b2 s (by omega) (by omega)
    by_cases s18 : s < 18
    · exact b3 s (by omega) (by omega)
    obtain rfl | rfl | rfl | rfl | rfl | rfl :
      s = 18 ∨ s = 19 ∨ s = 20 ∨ s = 21 ∨ s = 22 ∨ s = 23 := by omega
    · exact st_early h18 (by decide) rfl
    · exact st_early h19 (by decide) rfl
    · exact st_early h20 (by decide) rfl
    · exact st_early h21 (by decide) rfl
    · exact st_early h22 (by decide) rfl
    · exact st_early h23 (by decide) rfl
  · obtain rfl | rfl | rfl : s = 24 ∨ s = 25 ∨ s = 26 := by omega
    · exact ⟨st_col h24 2, congrFun h24.2 0⟩
    · exact ⟨st_col h25 2, congrFun h25.2 0⟩
    · exact ⟨st_col h26 2, congrFun h26.2 0⟩
  · obtain ⟨-, σ, hσ, hc, -⟩ := Bridge.compute_gRule inst0 run0 crash0 run0_admitted 26 2 _ _ rfl
      (congrFun h26.2 2)
    exact hc.trans (grule_low σ hσ)

/-- On every admitted run a robot that started its dodge never shows `off` or `mid` again. -/
theorem gone_step {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (l : Fin k) {t₀ : ℕ}
    (h : colAt r t₀ l ∈ goneFam) : ∀ t, t₀ ≤ t → colAt r t l ∈ goneFam := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih =>
    rcases Arranged.ar_col_step
        (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
        (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
        (r.state t) (r.adv t) (r.ev t) l with hc | ⟨hev, a, cf, hl⟩
    · show ((r.state (t + 1)).conf l).1.2 ∈ goneFam
      exact hc ▸ ih
    · obtain ⟨-, σ, -, hcol, -⟩ := Bridge.compute_gRule inst r d hadm t l a cf hev hl
      have hs : (cf l).2 = colAt r t l := Arranged.ar_snap r t l a cf hl
      show ((r.state (t + 1)).conf l).1.2 ∈ goneFam
      rw [hcol, gRule, hs]
      exact gone_rule _ _ _ ih

/-- **No stale *Look*** (clause (a) of `ArrangedInv.ReadyAt`, ruling on #3416): every held snapshot
shows `a`, `b` with `pivot` on `L_p` and the others `off` or `mid`. -/
def NoStaleLook {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ : ℕ) : Prop :=
  ∀ l (a' : PlaneAdv k) (cf : Fin k → P × Col), (r.state t₀).phase l = .looked a' cf →
      (cf a).2 = cPivot ∧ (cf b).2 = cPivot ∧ (cf a).1 1 = r.posAt t₀ a 1 ∧
        (cf b).1 1 = r.posAt t₀ a 1 ∧ ((l = a ∨ l = b) → (cf l).1 = r.posAt t₀ l) ∧
        ∀ m, m ≠ a → m ≠ b → (cf m).2 = cOff ∨ (cf m).2 = cMid

/-- **At no time of the run are the pivots ready without a stale *Look***, for no pair. -/
theorem run0_never (a b : Fin 3) (t : ℕ) :
    ¬ (Pivots.PivotsReady (run0.posAt t) (colAt run0 t) a b ∧ NoStaleLook run0 a b t) := by
  rintro ⟨⟨hab, ha, hb, -, hoth⟩, hsnap⟩
  obtain ⟨p1, p2, -, p4⟩ := prefix_facts
  by_cases h1 : t < 24
  · obtain ⟨e1, e2⟩ := p1 t h1
    have e3 : colAt run0 t 2 ≠ cPivot := by rw [e2]; decide
    fin_cases a <;> fin_cases b <;> first
      | exact hab rfl
      | exact e1 ha
      | exact e1 hb
      | exact e3 ha
      | exact e3 hb
  by_cases h2 : t < 27
  · obtain ⟨e2, e4⟩ := p2 t (by omega) h2
    have e3 : colAt run0 t 2 ≠ cPivot := by rw [e2]; decide
    obtain ⟨q1, q2, -⟩ := hsnap 0 _ _ e4
    have e5 : (old 1).2 ≠ cPivot := by decide
    fin_cases a <;> fin_cases b <;> first
      | exact hab rfl
      | exact e5 q1
      | exact e5 q2
      | exact e3 ha
      | exact e3 hb
  · have hg := gone_step run0 crash0 run0_admitted 2 (t₀ := 27) (by rw [p4]; decide) t (by omega)
    by_cases h2a : (2 : Fin 3) = a
    · rw [h2a, ha] at hg; exact absurd hg (by decide)
    by_cases h2b : (2 : Fin 3) = b
    · rw [h2b, hb] at hg; exact absurd hg (by decide)
    rcases (hoth 2 h2a h2b).1 with h | h <;> rw [h] at hg <;> exact absurd hg (by decide)

/-- At time `24` the pivots of the run are ready: only clause (a) fails. -/
theorem run0_ready : Pivots.PivotsReady (run0.posAt 24) (colAt run0 24) 0 1 := by
  obtain ⟨-, -, h, -⟩ := prefix_facts
  have hp : ∀ i, run0.posAt 24 i = (cfg 1170 32 cPivot cPivot cOff i).1 :=
    fun i => congrArg Prod.fst (h.1 i)
  refine ⟨by decide, st_col h 0, st_col h 1, by rw [hp, hp]; simp [cfg], fun l h0 h1 => ?_⟩
  obtain rfl : l = 2 := by fin_cases l <;> first | rfl | exact absurd rfl h0 | exact absurd rfl h1
  refine ⟨Or.inl (st_col h 2), ?_⟩
  rw [hp, hp]; simp [cfg]; norm_num

/-- **Refutation of clause (a)**: an admitted run of three robots from a legal start in which the
pivots are ready at some time, and at no time ready without a stale *Look*. -/
theorem noStaleLook_never :
    ∃ (inst : PlaneInstance 3) (r : Stmts.Run bhagatProg 3 inst) (d : PlaneEventCrash r),
      Function.Injective inst.start ∧ FatConfig inst.start ∧ RunAdmitted bhagatProg inst r d ∧
      (∃ a b t, Pivots.PivotsReady (r.posAt t) (colAt r t) a b) ∧
      ∀ a b t, ¬ (Pivots.PivotsReady (r.posAt t) (colAt r t) a b ∧ NoStaleLook r a b t) :=
  ⟨inst0, run0, crash0, inst0_inj, inst0_fat, run0_admitted, ⟨0, 1, 24, run0_ready⟩, run0_never⟩

/-- `ArrangedInv.ReadyAt` holds at no time of the run, for no pair. -/
theorem arrangedReady_never (a b : Fin 3) (t : ℕ) : ¬ ArrangedInv.ReadyAt run0 a b t :=
  fun h => run0_never a b t ⟨h.1, h.2.2.1⟩

/-- **The requested statement `pivots_arranged_ready` is false, for every epoch bound `N k`.** -/
theorem not_pivots_arranged_ready (N : ℕ → ℕ) :
    ¬ ∀ (k : ℕ) (inst : PlaneInstance k), 3 ≤ k → Function.Injective inst.start →
      FatConfig inst.start → ∀ (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r),
      RunAdmitted bhagatProg inst r d →
      ∃ a b : Fin k, a ≠ b ∧ (∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b) ∧
        ∀ T, r.EpochsOn d.crashedᶜ (N k) 0 T → ∃ t ≤ T, ArrangedInv.ReadyAt r a b t := by
  intro H
  obtain ⟨a, b, -, -, h⟩ := H 3 inst0 le_rfl inst0_inj inst0_fat run0 crash0 run0_admitted
  obtain ⟨T, hT⟩ := epochs_exist 3 _ _ run0 crash0 run0_admitted (N 3)
  obtain ⟨t, -, ht⟩ := h T hT
  exact arrangedReady_never a b t ht

/-! ## What holds instead -/

/-- **Gap and pending moves at every ready time**: on an admitted run, `PivotsReady` alone gives the
gap `14` and clause (b) of `ArrangedInv.ReadyAt`. -/
theorem gap_pending_of_pivotsReady (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t : ℕ)
    (hP : Pivots.PivotsReady (r.posAt t) (colAt r t) a b) :
    14 ≤ |r.posAt t a 0 - r.posAt t b 0| ∧
    ∀ l, (l = a ∨ l = b) → ∀ y, (r.state t).phase l = .moving y → y = r.posAt t l :=
  ⟨(PhaseCertArranged.arrInv_of_pivots k inst hk hinj hfat r d hadm a b t hP t le_rfl).2.1.2.2.2.2.2.1,
    PhaseCertificate.ready_pending inst r d hadm t a b hP.2.1 hP.2.2.1⟩

/-- **The arranged configuration from `PivotsReady` alone**: `Arranged.arranged_holds` without the
gap and the clauses (a), (b). -/
theorem arranged_holds_of_pivots (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ : ℕ)
    (hP : Pivots.PivotsReady (r.posAt t₀) (colAt r t₀) a b) :
    ∀ t, t₀ ≤ t → Arranged.ArrangedAt r a b t₀ t := fun t ht =>
  Arranged.ar_of_inv r a b t₀ t
    (PhaseCertArranged.arrInv_of_pivots k inst hk hinj hfat r d hadm a b t₀ hP t ht)

/-- `ReadyW` does not depend on the order of the pivots. -/
theorem readyW_swap {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {t : ℕ} (h : PhaseCertificate.ReadyW r a b t) :
    PhaseCertificate.ReadyW r b a t := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8⟩ := h
  refine ⟨⟨h1.symm, h3, h2, h4.symm, fun l hl hl' => h4 ▸ h5 l hl' hl⟩, by rwa [abs_sub_comm],
    fun l a' cf hl => ?_, fun l hl => h8 l hl.symm⟩
  rcases h7 l a' cf hl with ⟨g1, g2, g3, g4, g5, g6⟩ | g
  · exact Or.inl ⟨g2, g1, h4 ▸ g4, h4 ▸ g3, fun e => g5 e.symm, fun m hm hm' => g6 m hm' hm⟩
  · exact Or.inr fun σ hσ => ⟨(g σ hσ).1, fun e => (g σ hσ).2.1 e.symm,
      fun e e' => (g σ hσ).2.2 e' e⟩

/-- **Pivots ready for the arranged phase** ([Bhagat2024Fat] Lemmas 3.1, 3.2, 3.4):
`Pivots.pivots_ready` with `ReadyW`, i.e. `ArrangedInv.ReadyAt` with clause (a) weakened to: a held
snapshot is of the ready form, or its *Compute* moves nobody and keeps `pivot`, resp. `off`/`mid`.
Same bound `4 k + 20`. -/
theorem pivots_arranged_ready_weak (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) :
    ∃ a b : Fin k, a ≠ b ∧ (∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b) ∧
      ∀ T, r.EpochsOn d.crashedᶜ (4 * k + 20) 0 T →
        ∃ t ≤ T, PhaseCertificate.ReadyW r a b t := by
  obtain ⟨a, b, hab, hU, h⟩ := Pivots.pivots_ready k inst hk hinj hfat r d hadm
  refine ⟨a, b, hab, hU, fun T hT => ?_⟩
  obtain ⟨t, htT, hP⟩ := h T hT
  have hr : PhaseCertificate.ReadyS1 r t := ⟨a, b, hP⟩
  obtain ⟨x, y, T₀, hxy, -, hmin, -, -, hwin⟩ :=
    PhaseCertArranged.cert_window k inst hk hinj hfat r d hadm ⟨t, hr⟩
  have hle : T₀ ≤ t := not_lt.1 fun h => hmin t h hr
  have hW : PhaseCertificate.ReadyW r x y T₀ := (hwin T₀ le_rfl).2.1
  refine ⟨T₀, hle.trans htT, ?_⟩
  have mx := hU T₀ x (by rw [hW.1.2.1]; exact Pivots.cPivot_mem)
  have my := hU T₀ y (by rw [hW.1.2.2.1]; exact Pivots.cPivot_mem)
  rcases mx with rfl | rfl <;> rcases my with rfl | rfl
  · exact absurd rfl hxy
  · exact hW
  · exact readyW_swap hW
  · exact absurd rfl hxy

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsArrangedReady

