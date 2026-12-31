module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertArrExp (piece of #3797)

[Bhagat2024Fat] §3.3–3.5, Lemma 3.1. Piece of #3797 (`arr_step : ArrStepObl r a b`, PhaseCertArrStep.lean). **To prove** `arr_exp`: on every admitted run from a legal start, for pivots x, y weakly ready at t₀ ≤ t (`ArrInvW r x y t₀ s` for every s ∈ [t₀, t]), `Inv` up to t+1 and the entrant clause `Entrants r {x, y} (t + 1)`, the expansion clause `ExpPart` holds at t + 1. Cases of the step: stale Looks (ReadyW clause (a): ready form, or quiet Compute via `pivot_quiet`/`select_quiet`), Compute, progress, arrive. Former #3624 under the ReadyW migration; core lemmas `expansion_guard`, `expansion_origin`, `locked_waiter` may help. The hypotheses on t+1 are supplied by the sibling pieces. Import only PhaseCertificateCore (and Mathlib modules / small leaves), never PhaseCertificate, Safety, the Entrants*/Arranged* consumers or a sibling piece. Keep the stub statement exactly.

Proof route: an auxiliary invariant `Aux` (the expansion body `ExpBody` with fixed witnesses
`cx0`, `R0`, `e`, plus side clauses `X1` (held `pivot moving` snapshots), `X2` (held firing
`vertex` snapshots), `X3` (outward `expand moving`), `X4` (two arc robots), `X6` (arc robots
below the top of the old circle, from `VertexLow`), `X8` (waiting pivot: vertices on the old
circle) and `G2`) is proved by induction from the cut `t₀` (`aux_init`, `aux_step`): entry into
the expansion colours (`exp_entry`, from `LockedView`, `ExpSight`, `Spacing`, `VertexLow`) and the
keep step (`exp_keep`, one lemma per clause, case split on the event at `s`: *Look*, *Compute*,
progress, arrival of the one robot it names). `ExpPart` at `t + 1` is the body of `Aux`.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.3–3.5, Lemma 3.1 | `arr_exp` | PROVED (from the stub hypotheses: `ArrInvW` and `Win` on `[t₀, t]`, `Inv`, `Entrants`, `PivPart`/`RestPart`/`DodgePart` at `t + 1`) |
| (auxiliary) | `Aux`, `aux_init`, `aux_step`, `exp_entry`, `exp_keep`, `no_reentry`, `no_back` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrExp

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-! Rule-level transition lemmas (all colours of `bRule`). -/

/-- Output of `bRule` from colour `cVertex` at position `p` over observed set `O`: either the colour stays `cVertex` and the target is `p`, or the colour becomes `cEmove` when `TwoPiv O` holds, every entry of `pivs O` has colour `cExpansion`, and `dist p !₂[cx O, pY O] ≠ 2 * rad O`; in the latter case the target is the point at the same second coordinate `p 1` whose first coordinate is `cx O + sgn (p 0 - cx O) * Real.sqrt (4 * rad O ^ 2 - (p 1 - pY O) ^ 2)`. -/
theorem ra_vertex_out (p : P) (O : Finset (P × Col)) :
    ((bRule p cVertex O).1 = cVertex ∧ (bRule p cVertex O).2 = p) ∨
    ((bRule p cVertex O).1 = cEmove ∧ TwoPiv O ∧ (∀ x ∈ pivs O, x.2 = cExpansion) ∧
      dist p !₂[cx O, pY O] ≠ 2 * rad O ∧
      (bRule p cVertex O).2 = !₂[cx O + sgn (p 0 - cx O) *
        Real.sqrt (4 * rad O ^ 2 - (p 1 - pY O) ^ 2), p 1]) := by
  simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  unfold vertexRule
  split_ifs with h
  · exact Or.inr ⟨rfl, h.1, h.2.1, h.2.2, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

/-- Output of `bRule` from colour `cEmove` at position `p` over observed set `O` is always `(cVertex, p)`: the colour becomes `cVertex` and the target stays `p`, for every `O`. -/
theorem ra_emove_out (p : P) (O : Finset (P × Col)) : bRule p cEmove O = (cVertex, p) := by
  simp (config := {decide := true}) only [bRule, ite_true, ite_false]

/-- Output of `bRule` from colour `cPemove` at position `p` over observed set `O` is always `(cExpanded, p)`: the colour becomes `cExpanded` and the target stays `p`, for every `O`. -/
theorem ra_pemove_out (p : P) (O : Finset (P × Col)) : bRule p cPemove O = (cExpanded, p) := by
  simp (config := {decide := true}) only [bRule, ite_true, ite_false]

/-- Output of `bRule` from colour `cExpanded` at position `p` over observed set `O` always has target `p`. The colour stays `cExpanded`, or becomes `cPivot` when `pivs O` contains an entry `x` with `x.1 ≠ p` and `x.2 = cExpanded` or `x.2 = cPivot`. -/
theorem ra_expanded_out (p : P) (O : Finset (P × Col)) :
    (bRule p cExpanded O).2 = p ∧ ((bRule p cExpanded O).1 = cExpanded ∨
      ((bRule p cExpanded O).1 = cPivot ∧
        ∃ x ∈ pivs O, x.1 ≠ p ∧ (x.2 = cExpanded ∨ x.2 = cPivot))) := by
  simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  unfold expandedRule
  split_ifs with h
  · exact ⟨rfl, Or.inr ⟨rfl, h⟩⟩
  · exact ⟨rfl, Or.inl rfl⟩

/-- Output of `bRule` from colour `cExpansion` at position `p` over observed set `O`: either the colour stays `cExpansion` and the target is `p`, or the colour becomes `cPemove` with target `!₂[vcX p O + sgn (p 0 - vcX p O) * vRad p O, p 1]`. The `cPemove` case requires either an entry `x ∈ pivs O` with `x.1 ≠ p` and `x.2 = cPemove` or `x.2 = cExpanded`, or `TwoPiv O`, no entry of `O` having colour `cEmove`, and every entry `x ∈ verts O` satisfying `dist x.1 !₂[cx O, pY O] = 2 * rad O`. -/
theorem ra_exp_out (p : P) (O : Finset (P × Col)) :
    bRule p cExpansion O = (cExpansion, p) ∨
    ((bRule p cExpansion O).1 = cPemove ∧
      ((∃ x ∈ pivs O, x.1 ≠ p ∧ (x.2 = cPemove ∨ x.2 = cExpanded)) ∨
        (TwoPiv O ∧ (∀ x ∈ O, x.2 ≠ cEmove) ∧
          ∀ x ∈ verts O, dist x.1 !₂[cx O, pY O] = 2 * rad O)) ∧
      (bRule p cExpansion O).2 = !₂[vcX p O + sgn (p 0 - vcX p O) * vRad p O, p 1]) := by
  simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  unfold expRule
  split_ifs with h
  · exact Or.inr ⟨rfl, h, rfl⟩
  · exact Or.inl rfl

/-- Output of `bRule` from colour `cFree` at position `p` over observed set `O` has colour `cPivot` or `cFree` and target `p`, for every `O`. -/
theorem ra_free_out (p : P) (O : Finset (P × Col)) :
    ((bRule p cFree O).1 = cPivot ∨ (bRule p cFree O).1 = cFree) ∧ (bRule p cFree O).2 = p := by
  simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  unfold freeRule
  split_ifs
  · exact ⟨Or.inl rfl, rfl⟩
  · exact ⟨Or.inr rfl, rfl⟩

/-- Sources of the arc colours. -/
theorem ra_arc_src (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 = cVertex ∨ (bRule p col O).1 = cEmove) :
    col = cVertex ∨ col = cEmove ∨ col = cMv4 := by
  by_contra hc
  fin_cases col <;> simp (config := {decide := true}) only [bRule, ite_true, ite_false] at h hc
  all_goals first
    | exact hc rfl
    | exact absurd h (by decide)
    | (unfold offRule at h; split_ifs at h <;> (try unfold selectRule at h) <;>
        (try unfold interRule at h) <;> (try unfold markCol at h) <;>
        (try split_ifs at h) <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold candRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold hmoveRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold pivotRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold prefreeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold freeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expandedRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold vertexRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold mvRule at h; split_ifs at h <;> (try dsimp only at h) <;>
        first | exact absurd h (by decide) | (rename_i hh; exact absurd hh (by decide)))
    | (split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))

/-- Sources of `off`/`mid`. -/
theorem ra_offmid_src (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 = cOff ∨ (bRule p col O).1 = cMid) :
    col = cOff ∨ col = cMid ∨ col = cAlign2 := by
  by_contra hc
  fin_cases col <;> simp (config := {decide := true}) only [bRule, ite_true, ite_false] at h hc
  all_goals first
    | exact hc rfl
    | exact absurd h (by decide)
    | (unfold offRule at h; split_ifs at h <;> (try unfold selectRule at h) <;>
        (try unfold interRule at h) <;> (try unfold markCol at h) <;>
        (try split_ifs at h) <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold candRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold hmoveRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold pivotRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold prefreeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold freeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expandedRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold vertexRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold mvRule at h; split_ifs at h <;> (try dsimp only at h) <;>
        first | exact absurd h (by decide) | (rename_i hh; exact absurd hh (by decide)))
    | (split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))

/-- Source restriction for output colour `cPemove`: if `p`, `col` and `O` satisfy `(bRule p col O).1 = cPemove`, then the input colour `col` is `cExpansion`. -/
theorem ra_pemove_src (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 = cPemove) : col = cExpansion := by
  by_contra hc
  fin_cases col <;> simp (config := {decide := true}) only [bRule, ite_true, ite_false] at h hc
  all_goals first
    | exact hc rfl
    | exact absurd h (by decide)
    | (unfold offRule at h; split_ifs at h <;> (try unfold selectRule at h) <;>
        (try unfold interRule at h) <;> (try unfold markCol at h) <;>
        (try split_ifs at h) <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold candRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold hmoveRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold pivotRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold prefreeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold freeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expandedRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold vertexRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold mvRule at h; split_ifs at h <;> (try dsimp only at h) <;>
        first | exact absurd h (by decide) | (rename_i hh; exact absurd hh (by decide)))
    | (split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))

/-- Source restriction for output colour `cExpanded`: if `p`, `col` and `O` satisfy `(bRule p col O).1 = cExpanded`, then the input colour `col` is `cPemove` or `cExpanded`. -/
theorem ra_expanded_src (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 = cExpanded) : col = cPemove ∨ col = cExpanded := by
  by_contra hc
  fin_cases col <;> simp (config := {decide := true}) only [bRule, ite_true, ite_false] at h hc
  all_goals first
    | exact hc rfl
    | exact absurd h (by decide)
    | (unfold offRule at h; split_ifs at h <;> (try unfold selectRule at h) <;>
        (try unfold interRule at h) <;> (try unfold markCol at h) <;>
        (try split_ifs at h) <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold candRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold hmoveRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold pivotRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold prefreeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold freeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expandedRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold vertexRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold mvRule at h; split_ifs at h <;> (try dsimp only at h) <;>
        first | exact absurd h (by decide) | (rename_i hh; exact absurd hh (by decide)))
    | (split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))

/-- Source restriction for output colour `cExpansion`: if `p`, `col` and `O` satisfy `(bRule p col O).1 = cExpansion`, then the input colour `col` is `cExpansion` or `cPivot`. -/
theorem ra_exp_src (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 = cExpansion) : col = cExpansion ∨ col = cPivot := by
  by_contra hc
  fin_cases col <;> simp (config := {decide := true}) only [bRule, ite_true, ite_false] at h hc
  all_goals first
    | exact hc rfl
    | exact absurd h (by decide)
    | (unfold offRule at h; split_ifs at h <;> (try unfold selectRule at h) <;>
        (try unfold interRule at h) <;> (try unfold markCol at h) <;>
        (try split_ifs at h) <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold candRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold hmoveRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold pivotRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold prefreeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold freeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expandedRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold vertexRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold mvRule at h; split_ifs at h <;> (try dsimp only at h) <;>
        first | exact absurd h (by decide) | (rename_i hh; exact absurd hh (by decide)))
    | (split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))

/-- An output `vertex` keeps the robot in place. -/
theorem ra_vertex_tgt (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 = cVertex) : (bRule p col O).2 = p := by
  fin_cases col
  all_goals
    simp (config := {decide := true}) only [bRule, ite_true, ite_false] at h ⊢
  all_goals first
    | rfl
    | (exact absurd h (by decide))
    | (unfold offRule interRule selectRule markCol at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold candRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold hmoveRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold pivotRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold prefreeRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold freeRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold expRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold expandedRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold vertexRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold mvRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))

/-- From a colour of `qFam`, the target keeps the `x` when no `vertex` robot is seen. -/
theorem ra_q_x (p : P) (col : Col) (O : Finset (P × Col)) (hc : col ∈ qFam)
    (hv : ∀ x ∈ O, x.2 ≠ cVertex) : (bRule p col O).2 0 = p 0 := by
  have key : ∀ c : Col, c ∈ qFam → c = cHmove ∨ c = cAmove ∨ c = cPivot ∨
      c = cPrefree ∨ c = cFree ∨ c = cExpansion ∨ c = cPemove ∨ c = cExpanded := by decide
  have hve : verts O = ∅ := by
    unfold verts
    rw [Finset.filter_eq_empty_iff]
    intro x hx
    exact hv x hx
  have hrad : vRad p O = 0 := by
    unfold vRad
    rw [hve]
    simp
  have hcx : vcX p O = p 0 := by
    unfold vcX
    rw [dif_neg]
    rintro ⟨X, -, hX⟩
    have h1 := hX (X + 1) (by rw [hve]; simp)
    linarith
  rcases key col hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  all_goals first
    | rfl
    | (unfold hmoveRule; split_ifs <;> simp)
    | (unfold pivotRule; split_ifs <;> rfl)
    | (unfold prefreeRule; split_ifs <;> rfl)
    | (unfold freeRule; split_ifs <;> rfl)
    | (unfold expandedRule; split_ifs <;> rfl)
    | (unfold expRule; split_ifs
       · rw [hrad, hcx]; simp
       · rfl)

/-! Pure geometry of views. -/

/-- The centre of `S*` is the unique equidistant point when two seen `vertex` robots have
different `x`, and then `vRad` is the common distance. -/
theorem gb_vc (p : P) (O : Finset (P × Col)) (X D : ℝ)
    (hall : ∀ x ∈ verts O, dist x.1 !₂[X, p 1] = D)
    (u v : P × Col) (hu : u ∈ verts O) (hv : v ∈ verts O) (huv : u.1 0 ≠ v.1 0) :
    vcX p O = X ∧ vRad p O = D := by
  have hd : ∀ (x : P) (Y : ℝ), dist x !₂[Y, p 1] ^ 2 = (x 0 - Y) ^ 2 + (x 1 - p 1) ^ 2 := by
    intro x Y; rw [pc_dist_sq]; simp
  have hX : ∀ x ∈ verts O, ∀ z ∈ verts O, dist x.1 !₂[X, p 1] = dist z.1 !₂[X, p 1] := by
    intro x hx z hz; rw [hall x hx, hall z hz]
  have hEx : ∃! X : ℝ, ∀ x ∈ verts O, ∀ z ∈ verts O,
      dist x.1 !₂[X, p 1] = dist z.1 !₂[X, p 1] := by
    refine ⟨X, hX, fun Y hY => ?_⟩
    have e1 := hY u hu v hv
    have e2 := hX u hu v hv
    have f1 : dist u.1 !₂[Y, p 1] ^ 2 = dist v.1 !₂[Y, p 1] ^ 2 := by rw [e1]
    have f2 : dist u.1 !₂[X, p 1] ^ 2 = dist v.1 !₂[X, p 1] ^ 2 := by rw [e2]
    rw [hd, hd] at f1 f2
    have hm : (u.1 0 - v.1 0) * (Y - X) = 0 := by nlinarith
    rcases mul_eq_zero.mp hm with h | h
    · exact absurd (sub_eq_zero.mp h) huv
    · linarith
  have hvc : vcX p O = X := by
    unfold vcX; rw [dif_pos hEx]; exact hEx.unique (Classical.choose_spec hEx.exists) hX
  refine ⟨hvc, ?_⟩
  have hn : (verts O).Nonempty := ⟨u, hu⟩
  unfold vRad; rw [dif_pos hn, hvc]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun x hx => (hall x hx).le
  · rw [← hall u hu]; exact Finset.le_sup' (fun x : P × Col => dist x.1 !₂[X, p 1]) hu

/-- Two pivots on one line. -/
theorem gb_pair (O : Finset (P × Col)) (A B : P × Col) (hAB : pivs O = {A, B})
    (hne : A.1 0 ≠ B.1 0) (hY : A.1 1 = B.1 1) :
    pY O = A.1 1 ∧ pyMin O = A.1 1 ∧ cx O = (A.1 0 + B.1 0) / 2 ∧
      rad O = |A.1 0 - B.1 0| / 2 ∧ TwoPiv O := by
  have hn : (pivs O).Nonempty := by rw [hAB]; simp
  have hsup : ∀ f : P × Col → ℝ, (pivs O).sup' hn f = max (f A) (f B) := by
    intro f
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun x hx => by
        rw [hAB] at hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact le_max_left _ _
        · rw [Finset.mem_singleton.mp hx]; exact le_max_right _ _
    · exact max_le (Finset.le_sup' f (by rw [hAB]; simp)) (Finset.le_sup' f (by rw [hAB]; simp))
  have hinf : ∀ f : P × Col → ℝ, (pivs O).inf' hn f = min (f A) (f B) := by
    intro f
    apply le_antisymm
    · exact le_min (Finset.inf'_le f (by rw [hAB]; simp)) (Finset.inf'_le f (by rw [hAB]; simp))
    · exact Finset.le_inf' _ _ fun x hx => by
        rw [hAB] at hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact min_le_left _ _
        · rw [Finset.mem_singleton.mp hx]; exact min_le_right _ _
  have h1 : pY O = A.1 1 := by
    unfold pY; rw [dif_pos hn, hsup]; simp [hY]
  have h2 : pyMin O = A.1 1 := by
    unfold pyMin; rw [dif_pos hn, hinf]; simp [hY]
  have h3 : pxMin O = min (A.1 0) (B.1 0) := by unfold pxMin; rw [dif_pos hn, hinf]
  have h4 : pxMax O = max (A.1 0) (B.1 0) := by unfold pxMax; rw [dif_pos hn, hsup]
  have hAB' : A ≠ B := fun h => hne (by rw [h])
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · unfold cx; rw [h3, h4, min_add_max]
  · unfold rad; rw [h3, h4, max_sub_min_eq_abs, abs_sub_comm]
  · refine ⟨?_, by rw [h1, h2]⟩
    rw [hAB, Finset.card_pair hAB']

/-- **Free space** when the arc robots are low and the radius is large. -/
theorem gb_free (O : Finset (P × Col)) (s H : ℝ) (hs : s = 1 ∨ s = -1) (hH0 : 0 ≤ H)
    (hlow : ∀ x ∈ arcS O s, x.1 1 ≤ pY O + H)
    (h1 : 25 + H ^ 2 ≤ rad O ^ 2) (h2 : H + 4 ≤ rad O) : FreeS O s := by
  have ht1 : pY O ≤ topY O s := by
    unfold topY; split_ifs
    · exact le_max_left _ _
    · exact le_refl _
  have ht2 : topY O s ≤ pY O + H := by
    unfold topY; split_ifs with h
    · exact max_le (by linarith) (Finset.sup'_le _ _ fun x hx => hlow x hx)
    · linarith
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have harc : s * (arcX O s (topY O s) - cx O)
      = Real.sqrt (rad O ^ 2 - (topY O s - pY O) ^ 2) := by
    unfold arcX
    have : s * (cx O + s * Real.sqrt (rad O ^ 2 - (topY O s - pY O) ^ 2) - cx O)
        = (s * s) * Real.sqrt (rad O ^ 2 - (topY O s - pY O) ^ 2) := by ring
    rw [this, hss, one_mul]
  refine ⟨?_, by linarith⟩
  rw [harc, Real.le_sqrt (by norm_num)]
  have : (topY O s - pY O) ^ 2 ≤ H ^ 2 := by
    apply pow_le_pow_left₀ (by linarith); linarith
  all_goals nlinarith

/-- Free space on an empty arc. -/
theorem gb_free_empty (O : Finset (P × Col)) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (he : arcS O s = ∅) (h : 5 ≤ rad O) : FreeS O s := by
  apply gb_free O s 0 hs le_rfl
  · intro x hx; rw [he] at hx; simp at hx
  · nlinarith
  · linarith

/-- `sgn` of a nonzero number is `±1`, and `sgn` commutes with a sign. -/
theorem gb_sgn_pos {z : ℝ} (h : 0 < z) : sgn z = 1 := by
  unfold sgn; rw [if_pos h]

/-- For a real number `z` with hypothesis `h : z < 0`, `sgn z = -1`. -/
theorem gb_sgn_neg {z : ℝ} (h : z < 0) : sgn z = -1 := by
  unfold sgn; rw [if_neg (by linarith), if_pos h]

/-- For `σ` satisfying `hσ : σ = 1 ∨ σ = -1` and any real number `z`, `σ * sgn (σ * z) = sgn z`: multiplying the sign by the same sign `σ` restores `sgn z`. -/
theorem gb_sgn_mul {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (z : ℝ) : σ * sgn (σ * z) = sgn z := by
  rcases hσ with rfl | rfl
  · simp
  · unfold sgn
    split_ifs <;> first | (exfalso; linarith) | norm_num

/-! ## Run-level helpers -/

/-- **One step of one robot**: unchanged, *Look*, *Compute*, progress or arrival. -/
theorem rstep {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (s : ℕ) (l : Fin k) :
    (r.posAt (s + 1) l = r.posAt s l ∧ colAt r (s + 1) l = colAt r s l ∧
        (r.state (s + 1)).phase l = (r.state s).phase l ∧
        (r.state (s + 1)).conf l = (r.state s).conf l) ∨
    (r.ev s = .look l ∧ (r.state s).phase l = .idle ∧ r.posAt (s + 1) l = r.posAt s l ∧
        colAt r (s + 1) l = colAt r s l ∧
        (r.state (s + 1)).phase l = .looked (r.adv s) (r.state s).seen) ∨
    (r.ev s = .compute l ∧ ∃ (a : PlaneAdv k) (cf : Fin k → P × Col),
        (r.state s).phase l = .looked a cf ∧
        r.posAt (s + 1) l = r.posAt s l ∧ (cf l).1 = r.posAt s l ∧ (cf l).2 = colAt r s l ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          colAt r (s + 1) l = (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ∧
          (r.state (s + 1)).phase l = .moving (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).2 ∧
          tgt r s l = (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).2) ∨
    (∃ (y : P) (q : P), r.ev s = .progress l q ∧ (r.state s).phase l = .moving y ∧
        r.posAt (s + 1) l ∈ segment ℝ (r.posAt s l) y ∧ colAt r (s + 1) l = colAt r s l ∧
        (r.state (s + 1)).phase l = .moving y) ∨
    (∃ y : P, r.ev s = .arrive l ∧ (r.state s).phase l = .moving y ∧ r.posAt (s + 1) l = y ∧
        colAt r (s + 1) l = colAt r s l ∧ (r.state (s + 1)).phase l = .idle) := by
  have hcol : colAt r (s + 1) l ≠ colAt r s l → r.ev s = .compute l := fun hne =>
    (EntryLook.el_col (r.state s) (r.adv s) (r.ev s) l hne).1
  rcases si_cases (r.state s) (r.adv s) (r.ev s) l (r.state (s + 1)) rfl with
    ⟨hc1, hp1⟩ | ⟨he, hph0, hc1, hp1⟩ | ⟨he, a, cf, hph0, hc1, hp1⟩ |
      ⟨y, q, he, hph0, hon, hc1, hp1⟩ | ⟨y, he, hph0, hc1, hp1⟩
  · left
    refine ⟨?_, ?_, hp1, hc1⟩
    · show ((r.state (s + 1)).conf l).1.1 = ((r.state s).conf l).1.1
      rw [hc1]
    · show ((r.state (s + 1)).conf l).1.2 = ((r.state s).conf l).1.2
      rw [hc1]
  · right; left
    refine ⟨he, hph0, ?_, ?_, hp1⟩
    · show ((r.state (s + 1)).conf l).1.1 = ((r.state s).conf l).1.1
      rw [hc1]
    · show ((r.state (s + 1)).conf l).1.2 = ((r.state s).conf l).1.2
      rw [hc1]
  · right; right; left
    obtain ⟨hcf, σ, hσ, hcn, hpn⟩ := Bridge.compute_gRule inst r d hadm s l a cf he hph0
    have hcl : (cf l).2 = colAt r s l := congrArg Prod.snd (si_looked r s l a cf hph0).2
    have htg : (r.state (s + 1)).phase l = .moving (tgt r s l) := by
      rw [hp1]; unfold tgt; rw [hph0]
    rw [hpn] at htg
    refine ⟨he, a, cf, hph0, hc1, hcf, hcl, σ, hσ, hcn, hpn, ?_⟩
    injection htg with h
    exact h.symm
  · right; right; right; left
    have hcc : colAt r (s + 1) l = colAt r s l := by
      by_contra hne
      rw [hcol hne] at he
      cases he
    have hq : r.posAt (s + 1) l = q := hc1
    exact ⟨y, q, he, hph0, by rw [hq]; exact hon, hcc, hp1⟩
  · right; right; right; right
    have hcc : colAt r (s + 1) l = colAt r s l := by
      by_contra hne
      rw [hcol hne] at he
      cases he
    exact ⟨y, he, hph0, hc1, hcc, hp1⟩

/-- A robot not named by the event is unchanged. -/
theorem rstep_other {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (s : ℕ) (l : Fin k)
    (h1 : r.ev s ≠ .look l) (h2 : r.ev s ≠ .compute l) (h3 : ∀ q, r.ev s ≠ .progress l q)
    (h4 : r.ev s ≠ .arrive l) :
    r.posAt (s + 1) l = r.posAt s l ∧ colAt r (s + 1) l = colAt r s l ∧
      (r.state (s + 1)).phase l = (r.state s).phase l ∧
      (r.state (s + 1)).conf l = (r.state s).conf l := by
  rcases rstep inst r d hadm s l with h | ⟨he, -⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
  · exact h
  · exact absurd he h1
  · exact absurd he h2
  · exact absurd he (h3 q)
  · exact absurd he h4

/-- The target of an unchanged robot is unchanged. -/
theorem tgt_unch {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (s : ℕ)
    (l : Fin k) (hph : (r.state (s + 1)).phase l = (r.state s).phase l)
    (hcf : (r.state (s + 1)).conf l = (r.state s).conf l) :
    tgt r (s + 1) l = tgt r s l :=
  (si_tgt_congr r s l hcf hph).2

/-- First component of `gRule σ p col O` equals the first component of `bRule (flipX σ p) col (flipO σ O)`: the sign `σ` flips the position and the observed set before applying `bRule`, and only the colour component is taken. -/
theorem g_fst (σ : ℝ) (p : P) (col : Col) (O : Finset (P × Col)) :
    (gRule σ p col O).1 = (bRule (flipX σ p) col (flipO σ O)).1 := by
  rw [gRule_eq]

theorem g_snd (σ : ℝ) (p : P) (col : Col) (O : Finset (P × Col)) :
    (gRule σ p col O).2 = flipX σ (bRule (flipX σ p) col (flipO σ O)).2 := by
  rw [gRule_eq]

/-- An output `vertex` keeps the robot in place (global coordinates). -/
theorem ra_vertex_gtgt {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col) (O : Finset (P × Col))
    (h : (gRule σ p col O).1 = cVertex) : (gRule σ p col O).2 = p := by
  unfold gRule at h ⊢
  rw [ra_vertex_tgt _ _ _ h]
  exact Bridge.fb_flip_flip hσ p

/-- **Pending target of a `vertex` robot**: its position. -/
theorem vertex_pending {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) :
    ∀ t l (y : P), colAt r t l = cVertex → (r.state t).phase l = .moving y → y = r.posAt t l := by
  intro t
  induction t with
  | zero =>
    intro l y _ h
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    intro l y hc hph
    rcases rstep inst r d hadm t l with ⟨hp, hcc, hp1, -⟩ | ⟨-, -, -, -, hp1⟩ |
      ⟨-, a, cf, -, hp, hcf, -, σ, hσ, hcn, hpn, -⟩ | ⟨y', q, -, hph0, hon, hcc, hp1⟩ |
        ⟨y', -, -, -, -, hp1⟩
    · rw [hp]; exact ih l y (hcc ▸ hc) (hp1 ▸ hph)
    · rw [hp1] at hph; cases hph
    · rw [hpn] at hph; cases hph
      rw [ra_vertex_gtgt hσ _ _ _ (hcn ▸ hc), hcf, hp]
    · rw [hp1] at hph; cases hph
      have hy := ih l y (hcc ▸ hc) hph0
      rw [← hy, segment_same] at hon
      rw [Set.mem_singleton_iff.1 hon]
    · rw [hp1] at hph; cases hph

/-- The arc colours are closed under one step. -/
theorem arc_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (s : ℕ) (l : Fin k)
    (h : colAt r s l ∈ ({cVertex, cEmove} : Finset Col)) :
    colAt r (s + 1) l ∈ ({cVertex, cEmove} : Finset Col) := by
  rcases rstep inst r d hadm s l with ⟨-, hcc, -, -⟩ | ⟨-, -, -, hcc, -⟩ |
    ⟨-, a, cf, -, -, -, hcl, σ, hσ, hcn, -⟩ | ⟨-, -, -, -, -, hcc, -⟩ | ⟨-, -, -, -, hcc, -⟩
  · rwa [hcc]
  · rwa [hcc]
  · rw [hcn, g_fst, hcl]
    rcases Finset.mem_insert.1 h with h' | h'
    · rw [h']
      rcases ra_vertex_out (flipX σ (cf l).1) (flipO σ (gviewF cf l))
        with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> decide
    · rw [Finset.mem_singleton.1 h', ra_emove_out]; exact Finset.mem_insert_self _ _
  · rwa [hcc]
  · rwa [hcc]

theorem arc_stay {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (s : ℕ) (l : Fin k)
    (h : colAt r s l ∈ ({cVertex, cEmove} : Finset Col)) :
    ∀ u, s ≤ u → colAt r u l ∈ ({cVertex, cEmove} : Finset Col) := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => exact h
  | succ u _ ih => exact arc_step inst r d hadm u l ih

/-! ## Views -/

theorem flipO_mem_view {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (m : ℕ) (i j : Fin k) (σ : ℝ) (hj : j = i ∨ (j ≠ i ∧ SeesFatBoundary (r.posAt m) i j)) :
    (flipX σ (r.posAt m j), colAt r m j) ∈ flipO σ (viewAt r m i) :=
  Finset.mem_image_of_mem (fun x : P × Col => (flipX σ x.1, x.2))
    ((Bridge.fb_mem_gviewF _ _ _).2 ⟨j, hj, rfl⟩)

theorem flipO_view_cases {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {m : ℕ} {i : Fin k} {σ : ℝ} {x : P × Col} (hx : x ∈ flipO σ (viewAt r m i)) :
    ∃ j, (j = i ∨ (j ≠ i ∧ SeesFatBoundary (r.posAt m) i j)) ∧
      x = (flipX σ (r.posAt m j), colAt r m j) := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨j, hj, rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).1 hz
  exact ⟨j, hj, rfl⟩

/-- Under the entrant clause, a seen pivot colour belongs to `a` or `b`. -/
theorem view_piv {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {N m : ℕ} (hm : m ≤ N) (hent : Entrants r {a, b} N) {i : Fin k} {σ : ℝ}
    {x : P × Col} (hx : x ∈ pivs (flipO σ (viewAt r m i))) :
    x = (flipX σ (r.posAt m a), colAt r m a) ∨ x = (flipX σ (r.posAt m b), colAt r m b) := by
  obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
  obtain ⟨j, -, rfl⟩ := flipO_view_cases hx1
  by_cases hja : j = a
  · left; rw [hja]
  by_cases hjb : j = b
  · right; rw [hjb]
  exfalso
  have hn : j ∉ ({a, b} : Finset (Fin k)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hja, hjb⟩
  exact hent m hm j hn (Finset.mem_union_right _ hx2)

/-- **Two seen pivots** are `a` and `b`: the centre, radius and line of the view. -/
theorem view_two {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {N m : ℕ} (hm : m ≤ N) (hent : Entrants r {a, b} N) {i : Fin k} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hcard : (pivs (flipO σ (viewAt r m i))).card = 2)
    (hx : r.posAt m a 0 ≠ r.posAt m b 0) (hy : r.posAt m a 1 = r.posAt m b 1) :
    pivs (flipO σ (viewAt r m i)) = {(flipX σ (r.posAt m a), colAt r m a),
      (flipX σ (r.posAt m b), colAt r m b)} ∧
    pY (flipO σ (viewAt r m i)) = r.posAt m a 1 ∧
    cx (flipO σ (viewAt r m i)) = σ * ((r.posAt m a 0 + r.posAt m b 0) / 2) ∧
    rad (flipO σ (viewAt r m i)) = |r.posAt m a 0 - r.posAt m b 0| / 2 ∧
    TwoPiv (flipO σ (viewAt r m i)) := by
  set A : P × Col := (flipX σ (r.posAt m a), colAt r m a)
  set B : P × Col := (flipX σ (r.posAt m b), colAt r m b)
  have hsub : pivs (flipO σ (viewAt r m i)) ⊆ {A, B} := by
    intro x hx'
    rcases view_piv hm hent hx' with h | h <;> rw [h] <;> simp [A, B]
  have hAB : A ≠ B := by
    intro h
    apply hx
    have h0 := congrArg (fun z : P × Col => z.1 0) h
    simp only [A, B, flip_apply0] at h0
    rcases hσ with rfl | rfl <;> linarith
  have hcAB : ({A, B} : Finset (P × Col)).card = 2 := Finset.card_pair hAB
  have heq : pivs (flipO σ (viewAt r m i)) = {A, B} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcAB])
  have hx' : A.1 0 ≠ B.1 0 := by
    simp only [A, B, flip_apply0]
    intro h; apply hx
    rcases hσ with rfl | rfl <;> linarith
  have hy' : A.1 1 = B.1 1 := by simp only [A, B, flip_apply1]; exact hy
  obtain ⟨h1, -, h3, h4, h5⟩ := gb_pair _ A B heq hx' hy'
  refine ⟨heq, ?_, ?_, ?_, h5⟩
  · rw [h1]; simp only [A, flip_apply1]
  · rw [h3]; simp only [A, B, flip_apply0]; ring
  · rw [h4]; simp only [A, B, flip_apply0]
    rw [← mul_sub, abs_mul]
    rcases hσ with rfl | rfl <;> norm_num

/-- A snapshot is the configuration at its *Look*. -/
theorem seen_eq {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (m : ℕ) :
    (r.state m).seen = fun j => (r.posAt m j, colAt r m j) := rfl

theorem gview_seen {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (m : ℕ)
    (i : Fin k) : gviewF (r.state m).seen i = viewAt r m i := rfl

-- RUNLEVEL

/-- The body of `ExpPart` for given witnesses. -/
def ExpBody {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ t : ℕ) (cx0 R0 e : ℝ) : Prop :=
  7 ≤ R0 ∧ (e = 1 ∨ e = -1) ∧
    (∀ p q : Fin k, ∀ ep : ℝ, ((p = a ∧ q = b ∧ ep = e) ∨ (p = b ∧ q = a ∧ ep = -e)) →
      R0 ≤ ep * (r.posAt t p 0 - cx0) ∧ ep * (r.posAt t p 0 - cx0) ≤ 2 * R0 ∧
      (colAt r t p = cExpansion → ep * (r.posAt t p 0 - cx0) = R0 ∧
        (ep * (tgt r t p 0 - cx0) = R0 ∨ ep * (tgt r t p 0 - cx0) = 2 * R0)) ∧
      (colAt r t p = cPemove →
        (∀ y : P, (r.state t).phase p = .moving y → y = !₂[cx0 + ep * (2 * R0), lpY r a t₀]) ∧
        ((∀ y : P, (r.state t).phase p ≠ .moving y) → ep * (r.posAt t p 0 - cx0) = 2 * R0)) ∧
      (colAt r t p = cExpanded → ep * (r.posAt t p 0 - cx0) = 2 * R0) ∧
      ((colAt r t p = cPivot ∨ colAt r t p = cPrefree ∨ colAt r t p = cFree) →
        (ep * (r.posAt t p 0 - cx0) = R0 ∧ colAt r t q = cExpansion) ∨
          (ep * (r.posAt t p 0 - cx0) = 2 * R0 ∧ colAt r t q = cExpanded))) ∧
    (∀ l, colAt r t l = cVertex →
      dist (r.posAt t l) !₂[cx0, lpY r a t₀] = R0 ∨
        dist (r.posAt t l) !₂[cx0, lpY r a t₀] = 2 * R0) ∧
    ((e * (r.posAt t a 0 - cx0) = 2 * R0 ∨ -e * (r.posAt t b 0 - cx0) = 2 * R0 ∨
        colAt r t a = cPemove ∨ colAt r t b = cPemove) →
      (∀ l, colAt r t l = cVertex → dist (r.posAt t l) !₂[cx0, lpY r a t₀] = 2 * R0) ∧
        ∀ l, colAt r t l ≠ cEmove) ∧
    (∀ l, colAt r t l = cEmove →
      colAt r t a = cExpansion ∧ colAt r t b = cExpansion ∧
        R0 ≤ dist (r.posAt t l) !₂[cx0, lpY r a t₀] ∧
        dist (r.posAt t l) !₂[cx0, lpY r a t₀] ≤ 2 * R0 ∧
        (∀ y : P, (r.state t).phase l = .moving y →
          y 1 = r.posAt t l 1 ∧ dist y !₂[cx0, lpY r a t₀] = 2 * R0) ∧
        ((∀ y : P, (r.state t).phase l ≠ .moving y) →
          dist (r.posAt t l) !₂[cx0, lpY r a t₀] = 2 * R0)) ∧
    (∀ l, (colAt r t l = cOff ∨ colAt r t l = cMid) → lpY r a t₀ ≤ r.posAt t l 1 + 8 →
      4 * |r.posAt t l 0 - cx0| ≤ 5 * R0 ∧
        ((∀ s, t₀ ≤ s → s ≤ t → colAt r s l = cOff ∨ colAt r s l = cMid) →
          2 * |r.posAt t l 0 - cx0| ≤ R0))

theorem expPart_iff {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (t₀ t : ℕ) :
    ExpPart r a b t₀ t ↔ ((colAt r t a ∈ expFam ∨ colAt r t b ∈ expFam) →
      ∃ cx0 R0 e, ExpBody r a b t₀ t cx0 R0 e) := Iff.rfl

/-- (X1) A held snapshot of an `expansion` pivot that fires `pivot moving` targets `S*`, and then
every `vertex` robot is on `S*` and no robot shows `expand moving`. -/
def X1 {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ s : ℕ) (c R e : ℝ) : Prop :=
  ∀ p : Fin k, ∀ ep : ℝ, ((p = a ∧ ep = e) ∨ (p = b ∧ ep = -e)) → colAt r s p = cExpansion →
    ∀ (a' : PlaneAdv k) (cf : Fin k → P × Col), (r.state s).phase p = .looked a' cf →
    ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).1 = cPemove →
      (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).2 = !₂[c + ep * (2 * R), lpY r a t₀] ∧
      (∀ l, colAt r s l = cVertex → dist (r.posAt s l) !₂[c, lpY r a t₀] = 2 * R) ∧
      ∀ l, colAt r s l ≠ cEmove

/-- (X2) A held snapshot of a `vertex` robot that fires `expand moving`: the robot is on the old
circle, off the centre line, and its target is on the doubled circle further out. -/
def X2 {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a : Fin k)
    (t₀ s : ℕ) (c R : ℝ) : Prop :=
  ∀ l, colAt r s l = cVertex →
    ∀ (a' : PlaneAdv k) (cf : Fin k → P × Col), (r.state s).phase l = .looked a' cf →
    ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cEmove →
      dist (r.posAt s l) !₂[c, lpY r a t₀] = R ∧
      (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).2 1 = r.posAt s l 1 ∧
      dist (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).2 !₂[c, lpY r a t₀] = 2 * R ∧
      ∃ el : ℝ, (el = 1 ∨ el = -1) ∧ 0 < el * (r.posAt s l 0 - c) ∧
        el * (r.posAt s l 0 - c) ≤ el * ((gRule σ (cf l).1 (cf l).2 (gviewF cf l)).2 0 - c)

/-- (X3) A moving `expand moving` robot moves outward on its side. -/
def X3 {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (s : ℕ) (c : ℝ) :
    Prop :=
  ∀ l, colAt r s l = cEmove → ∀ y : P, (r.state s).phase l = .moving y →
    ∃ el : ℝ, (el = 1 ∨ el = -1) ∧ 0 < el * (r.posAt s l 0 - c) ∧
      el * (r.posAt s l 0 - c) ≤ el * (y 0 - c)

/-- (X4) Two robots on the arcs. -/
def X4 {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (s : ℕ) : Prop :=
  ∃ u v : Fin k, u ≠ v ∧ colAt r s u ∈ ({cVertex, cEmove} : Finset Col) ∧
    colAt r s v ∈ ({cVertex, cEmove} : Finset Col)

/-- (X6) The arc robots are more than `1` below the top of the old circle. -/
def X6 {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a : Fin k)
    (t₀ s : ℕ) (R : ℝ) : Prop :=
  ∀ l, colAt r s l ∈ ({cVertex, cEmove} : Finset Col) →
    r.posAt s l 1 + 1 ≤ lpY r a t₀ + R ∧
      ∀ y : P, (r.state s).phase l = .moving y → y 1 + 1 ≤ lpY r a t₀ + R

/-- (X8) While one pivot waits (`pivot`/`free`) and the other shows `expansion`, every `vertex`
robot is on the old circle. -/
def X8 {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ s : ℕ) (c R : ℝ) : Prop :=
  ∀ p q : Fin k, ((p = a ∧ q = b) ∨ (p = b ∧ q = a)) →
    (colAt r s p = cPivot ∨ colAt r s p = cPrefree ∨ colAt r s p = cFree) → colAt r s q = cExpansion →
    ∀ l, colAt r s l = cVertex → dist (r.posAt s l) !₂[c, lpY r a t₀] = R

/-- (G2) A `vertex` robot holding a snapshot that fires `expand moving` sees, and there are, two
`expansion` pivots. -/
def G2 {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (s : ℕ) : Prop :=
  ∀ l, colAt r s l = cVertex →
    ∀ (a' : PlaneAdv k) (cf : Fin k → P × Col), (r.state s).phase l = .looked a' cf →
    ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cEmove →
      colAt r s a = cExpansion ∧ colAt r s b = cExpansion

/-- The strengthened expansion clause with fixed witnesses. -/
def AuxW {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ s : ℕ) (c R e : ℝ) : Prop :=
  ExpBody r a b t₀ s c R e ∧ X1 r a b t₀ s c R e ∧ X2 r a t₀ s c R ∧ X3 r s c ∧ X4 r s ∧
    X6 r a t₀ s R ∧ X8 r a b t₀ s c R

/-- **The auxiliary expansion invariant** at `s`. -/
def Aux {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ s : ℕ) : Prop :=
  G2 r a b s ∧ ((colAt r s a ∈ expFam ∨ colAt r s b ∈ expFam) → ∃ c R e, AuxW r a b t₀ s c R e)

/-- The hypotheses available at a time `s ≤ t`. -/
def HypAt {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ s : ℕ) : Prop :=
  ArrInvW r a b t₀ s ∧ Win r a b t₀ s ∧ Inv r s

/-- The hypotheses available at a time `s + 1 ≤ t + 1`. -/
def NextAt {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ s : ℕ) : Prop :=
  PivPart r a b t₀ s ∧ RestPart r a b t₀ s ∧ DodgePart r a b t₀ s ∧ Inv r s

/-- Global version of `ra_q_x`. -/
theorem q_gx {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col) (O : Finset (P × Col))
    (hc : col ∈ qFam) (hv : ∀ x ∈ O, x.2 ≠ cVertex) : (gRule σ p col O).2 0 = p 0 := by
  have hv' : ∀ x ∈ flipO σ O, x.2 ≠ cVertex := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    exact hv z hz
  rw [g_snd, flip_apply0, ra_q_x _ _ _ hc hv', flip_apply0, ← mul_assoc]
  rcases hσ with rfl | rfl <;> norm_num

/-- Before a weak cut no robot shows `vertex`. -/
theorem nv_before {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ : ℕ)
    (hw : ReadyW r a b t₀) : ∀ u ≤ t₀, ∀ l, colAt r u l ≠ cVertex := by
  intro u hu l hv
  have h := arc_stay inst r d hadm u l (by rw [hv]; decide) t₀ hu
  rcases readyW_cols hw l with h' | h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)

/-- **Before the cut a pivot does not move sideways**: no robot shows `vertex` before `t₀`, so
every pivot rule keeps the `x` of the robot (an expansion target is the robot's own point). -/
theorem ps_static {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ : ℕ)
    (hw : ReadyW r a b t₀) (m : ℕ) (hm : m ≤ t₀) (Q : Fin k) (hQ : colAt r m Q = cPivot) :
    r.posAt t₀ Q 0 = r.posAt m Q 0 := by
  have hnv := nv_before inst r d hadm a b t₀ hw
  have hq := q_stay inst r d hadm m Q (by rw [hQ]; decide)
  have key : ∀ u, m ≤ u → u ≤ t₀ → r.posAt u Q 0 = r.posAt m Q 0 ∧
      ∀ y : P, (r.state u).phase Q = .moving y → y 0 = r.posAt m Q 0 := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base =>
      intro _
      exact ⟨rfl, fun y hy => by rw [piv_pending inst r d hadm m Q y hQ hy]⟩
    | succ u hmu ih =>
      intro hu1
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rcases rstep inst r d hadm u Q with ⟨hp, -, hp1, -⟩ | ⟨-, -, hp, -, hp1⟩ |
        ⟨-, a', cf, hph0, hp, hcf, hcl, σ, hσ, -, hpn, -⟩ | ⟨y, q, -, hph0, hon, -, hp1⟩ |
          ⟨y, -, hph0, hp, -, hp1⟩
      · rw [hp, hp1]; exact ⟨ih1, ih2⟩
      · rw [hp, hp1]; exact ⟨ih1, fun y hy => by cases hy⟩
      · refine ⟨by rw [hp]; exact ih1, fun y hy => ?_⟩
        rw [hpn] at hy; cases hy
        obtain ⟨m', hm', -, -, -, hcf', -, -⟩ :=
          snap_prefix r (fun _ => True) u Q a' cf (fun _ _ => trivial) hph0
        have hv : ∀ x ∈ gviewF cf Q, x.2 ≠ cVertex := by
          intro x hx
          unfold gviewF at hx
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
          rw [hcf']
          exact hnv m' (by omega) j
        rw [q_gx hσ _ _ _ (by rw [hcl]; exact hq u hmu) hv, hcf, ih1]
      · have hy0 := ih2 y hph0
        refine ⟨?_, fun y' hy' => ?_⟩
        · obtain ⟨α, β, hα, hβ, hαβ, hx⟩ := hon
          rw [← hx]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [ih1, hy0, ← add_mul, hαβ, one_mul]
        · rw [hp1] at hy'; cases hy'; exact hy0
      · rw [hp, hp1]; exact ⟨ih2 y hph0, fun y hy => by cases hy⟩
  exact (key t₀ hm le_rfl).1

/-- **A snapshot held at the cut never starts an expansion.** -/
theorem ex0 {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ : ℕ)
    (hw : ReadyW r a b t₀) (hent : Entrants r {a, b} t₀) (i : Fin k) (hi : i = a ∨ i = b)
    (a' : PlaneAdv k) (cf : Fin k → P × Col) (hph : (r.state t₀).phase i = .looked a' cf)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (gRule σ (cf i).1 (cf i).2 (gviewF cf i)).1 ≠ cExpansion := by
  rcases hw.2.2.1 i a' cf hph with ⟨hca, hcb, hya, hyb, -, hoth⟩ | hq
  · intro hE
    obtain ⟨m, hmt, -, -, -, hcf, -, -⟩ :=
      snap_prefix r (fun _ => True) t₀ i a' cf (fun _ _ => trivial) hph
    have hci : (cf i).2 = cPivot := by rcases hi with rfl | rfl <;> assumption
    rw [g_fst, hci] at hE
    obtain ⟨-, hL⟩ := expansion_guard _ _ _ (by decide) (by decide) hE
    have hgv : gviewF cf i = viewAt r m i := by rw [hcf]; rfl
    rw [hgv] at hL
    have hma : colAt r m a = cPivot := by rw [hcf] at hca; exact hca
    have hmb : colAt r m b = cPivot := by rw [hcf] at hcb; exact hcb
    have hy : r.posAt m a 1 = r.posAt m b 1 := by
      rw [hcf] at hya hyb; exact hya.trans hyb.symm
    have hxa := ps_static inst r d hadm a b t₀ hw m hmt.le a hma
    have hxb := ps_static inst r d hadm a b t₀ hw m hmt.le b hmb
    have hgap : 14 ≤ |r.posAt m a 0 - r.posAt m b 0| := by rw [← hxa, ← hxb]; exact hw.2.1
    have hne : r.posAt m a 0 ≠ r.posAt m b 0 := by
      intro h; rw [h, sub_self, abs_zero] at hgap; linarith
    obtain ⟨-, -, -, hrad, -⟩ := view_two hmt.le hent hσ hL.1.1 hne hy
    have he : arcS (flipO σ (viewAt r m i)) 1 = ∅ := by
      unfold arcS
      rw [Finset.filter_eq_empty_iff]
      rintro x hx ⟨hv, -⟩
      obtain ⟨j, -, rfl⟩ := flipO_view_cases hx
      exact nv_before inst r d hadm a b t₀ hw m hmt.le j hv
    exact hL.2.2.2.1 (gb_free_empty _ 1 (Or.inl rfl) he (by rw [hrad]; linarith))
  · rw [((hq σ hσ).2.1 hi)]; decide

theorem hp_flipC (σ c y : ℝ) : flipX σ !₂[c, y] = !₂[σ * c, y] := by
  apply point_ext <;> simp [flip_apply0, flip_apply1]

theorem hp_dist {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (u : P) (c y : ℝ) :
    dist (flipX σ u) !₂[σ * c, y] = dist u !₂[c, y] := by
  rw [← hp_flipC, flip_dist hσ]

theorem hp_dsq (u : P) (c y : ℝ) : dist u !₂[c, y] ^ 2 = (u 0 - c) ^ 2 + (u 1 - y) ^ 2 := by
  rw [pc_dist_sq]; simp

theorem hp_dsq2 (x1 y1 x2 y2 : ℝ) :
    dist (!₂[x1, y1] : P) !₂[x2, y2] ^ 2 = (x1 - x2) ^ 2 + (y1 - y2) ^ 2 := by
  rw [pc_dist_sq]; simp

theorem hp_sq {d D : ℝ} (hd : 0 ≤ d) (hD : 0 ≤ D) (h : d ^ 2 = D ^ 2) : d = D := by
  have hm : (d - D) * (d + D) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hm with h' | h'
  · linarith
  · linarith

theorem hp_mid {x y c R e : ℝ} (he : e = 1 ∨ e = -1) (hR : 0 < R) (h1 : e * (x - c) = R)
    (h2 : -e * (y - c) = R) : (x + y) / 2 = c ∧ |x - y| / 2 = R := by
  rcases he with rfl | rfl
  · have h : x - y = 2 * R := by linarith
    rw [h, abs_of_pos (by linarith)]; constructor <;> linarith
  · have h : x - y = -(2 * R) := by linarith
    rw [h, abs_neg, abs_of_pos (by linarith)]; constructor <;> linarith

theorem hp_unflip {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (c z S y : ℝ) :
    flipX σ !₂[σ * c + sgn (σ * z - σ * c) * S, y] = !₂[c + sgn (z - c) * S, y] := by
  have hs := gb_sgn_mul hσ (z - c)
  have hss := sq_sigma hσ
  rw [show σ * z - σ * c = σ * (z - c) by ring]
  apply point_ext
  · simp only [flip_apply0]; simp
    linear_combination c * hss + S * hs
  · simp [flip_apply1]

/-- At the *Look* of a `vertex` robot that fires `expand moving`, both pivots show `expansion`. -/
theorem h2v_cols {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {t₀ N s : ℕ} (hs : s ≤ N) (hent : Entrants r {a, b} N)
    (hpiv : PivPart r a b t₀ s) (l : Fin k) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hfire : (gRule σ (r.posAt s l) cVertex (viewAt r s l)).1 = cEmove) :
    colAt r s a = cExpansion ∧ colAt r s b = cExpansion := by
  unfold PivPart at hpiv
  obtain ⟨-, -, hya, hyb, -, hgap, -, -⟩ := hpiv
  rw [g_fst] at hfire
  rcases ra_vertex_out (flipX σ (r.posAt s l)) (flipO σ (viewAt r s l)) with
    ⟨h1, -⟩ | ⟨-, htwo, hall, -, -⟩
  · rw [h1] at hfire; exact absurd hfire (by decide)
  have hx : r.posAt s a 0 ≠ r.posAt s b 0 := by
    intro h; rw [h, sub_self, abs_zero] at hgap; norm_num at hgap
  obtain ⟨heq, -⟩ := view_two hs hent hσ htwo.1 hx (hya.trans hyb.symm)
  exact ⟨hall (flipX σ (r.posAt s a), colAt r s a) (by rw [heq]; simp),
    hall (flipX σ (r.posAt s b), colAt r s b) (by rw [heq]; simp)⟩

/-- **The *Look* of a firing `vertex` robot** during an expansion. -/
theorem h2v {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {t₀ N s : ℕ} (hs : s ≤ N) (hent : Entrants r {a, b} N) (c R e : ℝ)
    (hB : ExpBody r a b t₀ s c R e) (hX6 : X6 r a t₀ s R)
    (hpiv : PivPart r a b t₀ s) (hrest : RestPart r a b t₀ s)
    (l : Fin k) (hl : colAt r s l = cVertex) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hfire : (gRule σ (r.posAt s l) cVertex (viewAt r s l)).1 = cEmove) :
    dist (r.posAt s l) !₂[c, lpY r a t₀] = R ∧
      (gRule σ (r.posAt s l) cVertex (viewAt r s l)).2 1 = r.posAt s l 1 ∧
      dist (gRule σ (r.posAt s l) cVertex (viewAt r s l)).2 !₂[c, lpY r a t₀] = 2 * R ∧
      ∃ el : ℝ, (el = 1 ∨ el = -1) ∧ 0 < el * (r.posAt s l 0 - c) ∧
        el * (r.posAt s l 0 - c) ≤
          el * ((gRule σ (r.posAt s l) cVertex (viewAt r s l)).2 0 - c) := by
  obtain ⟨hca, hcb⟩ := h2v_cols hs hent hpiv l σ hσ hfire
  unfold ExpBody at hB
  unfold PivPart at hpiv
  unfold RestPart at hrest
  unfold X6 at hX6
  obtain ⟨hR7, he, hcl, hvert, -, -, -⟩ := hB
  obtain ⟨-, -, hya, hyb, -, hgap, -, -⟩ := hpiv
  have hA := ((hcl a b e (Or.inl ⟨rfl, rfl, rfl⟩)).2.2.1 hca).1
  have hBb := ((hcl b a (-e) (Or.inr ⟨rfl, rfl, rfl⟩)).2.2.1 hcb).1
  obtain ⟨hmid, hrad'⟩ := hp_mid he (by linarith) hA hBb
  have hx : r.posAt s a 0 ≠ r.posAt s b 0 := by
    intro h; rw [h, sub_self, abs_zero] at hgap; norm_num at hgap
  rw [g_fst] at hfire
  rcases ra_vertex_out (flipX σ (r.posAt s l)) (flipO σ (viewAt r s l)) with
    ⟨h1, -⟩ | ⟨-, htwo, -, hguard, htgt⟩
  · rw [h1] at hfire; exact absurd hfire (by decide)
  obtain ⟨-, hpY, hcx, hrad, -⟩ := view_two hs hent hσ htwo.1 hx (hya.trans hyb.symm)
  rw [hpY, hcx, hrad, hmid, hrad', hya, hp_dist hσ] at hguard
  rw [hpY, hcx, hrad, hmid, hrad', hya, flip_apply0, flip_apply1] at htgt
  have hd1 : dist (r.posAt s l) !₂[c, lpY r a t₀] = R := by
    rcases hvert l hl with h | h
    · exact h
    · exact absurd h hguard
  have hh0 : lpY r a t₀ ≤ r.posAt s l 1 := hrest.2.2.1 l (by rw [hl]; simp)
  have hh1 : r.posAt s l 1 + 1 ≤ lpY r a t₀ + R := (hX6 l (by rw [hl]; simp)).1
  have hT : (gRule σ (r.posAt s l) cVertex (viewAt r s l)).2 =
      !₂[c + sgn (r.posAt s l 0 - c) *
        Real.sqrt (4 * R ^ 2 - (r.posAt s l 1 - lpY r a t₀) ^ 2), r.posAt s l 1] := by
    rw [g_snd, htgt, hp_unflip hσ]
  have hsq : (r.posAt s l 0 - c) ^ 2 + (r.posAt s l 1 - lpY r a t₀) ^ 2 = R ^ 2 := by
    rw [← hp_dsq, hd1]
  have hhh : (r.posAt s l 1 - lpY r a t₀) * (r.posAt s l 1 - lpY r a t₀) ≤ (R - 1) * (R - 1) :=
    mul_self_le_mul_self (by linarith) (by linarith)
  have hz : 0 < (r.posAt s l 0 - c) ^ 2 := by nlinarith
  have h4 : 0 ≤ 4 * R ^ 2 - (r.posAt s l 1 - lpY r a t₀) ^ 2 := by nlinarith
  set S := Real.sqrt (4 * R ^ 2 - (r.posAt s l 1 - lpY r a t₀) ^ 2) with hSdef
  have hS : S ^ 2 = 4 * R ^ 2 - (r.posAt s l 1 - lpY r a t₀) ^ 2 := Real.sq_sqrt h4
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hsg : sgn (r.posAt s l 0 - c) = 1 ∨ sgn (r.posAt s l 0 - c) = -1 := by
    rcases lt_trichotomy (r.posAt s l 0 - c) 0 with h | h | h
    · exact Or.inr (gb_sgn_neg h)
    · rw [h] at hz; norm_num at hz
    · exact Or.inl (gb_sgn_pos h)
  have hsg2 : sgn (r.posAt s l 0 - c) ^ 2 = 1 := by rcases hsg with h | h <;> rw [h] <;> norm_num
  refine ⟨hd1, by rw [hT]; simp, ?_, ?_⟩
  · rw [hT]
    apply hp_sq dist_nonneg (by linarith)
    rw [hp_dsq2]
    linear_combination S ^ 2 * hsg2 + hS
  · refine ⟨sgn (r.posAt s l 0 - c), hsg, ?_, ?_⟩
    · rcases lt_trichotomy (r.posAt s l 0 - c) 0 with h | h | h
      · rw [gb_sgn_neg h]; linarith
      · rw [h] at hz; norm_num at hz
      · rw [gb_sgn_pos h]; linarith
    · rw [hT]
      have e0 : (!₂[c + sgn (r.posAt s l 0 - c) * S, r.posAt s l 1] : P) 0 =
          c + sgn (r.posAt s l 0 - c) * S := by simp
      rw [e0]
      have hzS : |r.posAt s l 0 - c| ≤ S := by
        by_contra hcon
        push_neg at hcon
        have := mul_lt_mul'' hcon hcon hS0 hS0
        have h2 : |r.posAt s l 0 - c| * |r.posAt s l 0 - c| = (r.posAt s l 0 - c) ^ 2 := by
          rw [← sq, sq_abs]
        nlinarith
      rcases lt_trichotomy (r.posAt s l 0 - c) 0 with h | h | h
      · rw [gb_sgn_neg h]; rw [abs_of_neg h] at hzS; linarith
      · rw [h] at hz; norm_num at hz
      · rw [gb_sgn_pos h]; rw [abs_of_pos h] at hzS; linarith

/-- **The *Look* of an `expansion` pivot that fires `pivot moving`**: its target is on `S*`, every
`vertex` robot is on `S*`, and no robot shows `expand moving`.  (16 Dec, #3721 sixth ruling: uses
`ExpSight` in its decision form (A) for `q` in `pivot`/`free`/`expansion` and its finished-arc
sight (B) for the two vertices that fix the target.) -/
theorem h2p {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {t₀ N s : ℕ} (hab : a ≠ b) (hs : s ≤ N) (hent : Entrants r {a, b} N)
    (c R e : ℝ) (hB : ExpBody r a b t₀ s c R e) (hX4 : X4 r s) (hX8 : X8 r a b t₀ s c R)
    (hpiv : PivPart r a b t₀ s) (hrest : RestPart r a b t₀ s) (hinv : Inv r s)
    (hsight : ExpSight r a b s)
    (p : Fin k) (ep : ℝ) (hp : (p = a ∧ ep = e) ∨ (p = b ∧ ep = -e))
    (hlook : r.ev s = .look p) (hidle : (r.state s).phase p = .idle)
    (hcol : colAt r s p = cExpansion) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hfire : (gRule σ (r.posAt s p) cExpansion (viewAt r s p)).1 = cPemove) :
    (gRule σ (r.posAt s p) cExpansion (viewAt r s p)).2 = !₂[c + ep * (2 * R), lpY r a t₀] ∧
      (∀ l, colAt r s l = cVertex → dist (r.posAt s l) !₂[c, lpY r a t₀] = 2 * R) ∧
      ∀ l, colAt r s l ≠ cEmove := by
  unfold ExpBody at hB
  unfold PivPart at hpiv
  unfold RestPart at hrest
  unfold X4 at hX4
  unfold X8 at hX8
  obtain ⟨hR7, he, hcl, -, hc3, hc4, -⟩ := hB
  obtain ⟨hpa, hpb, hya, hyb, -, hgap, -, -⟩ := hpiv
  have hx : r.posAt s a 0 ≠ r.posAt s b 0 := by
    intro h; rw [h, sub_self, abs_zero] at hgap; norm_num at hgap
  have hyab := hya.trans hyb.symm
  obtain ⟨q, hpq, hqp⟩ : ∃ q : Fin k, ((p = a ∧ q = b ∧ ep = e) ∨ (p = b ∧ q = a ∧ ep = -e)) ∧
      ((q = a ∧ p = b ∧ -ep = e) ∨ (q = b ∧ p = a ∧ -ep = -e)) := by
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨b, Or.inl ⟨h1, rfl, h2⟩, Or.inr ⟨rfl, h1, by rw [h2]⟩⟩
    · exact ⟨a, Or.inr ⟨h1, rfl, h2⟩, Or.inl ⟨rfl, h1, by rw [h2, neg_neg]⟩⟩
  have hpab : p = a ∨ p = b := by rcases hp with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hep : ep = 1 ∨ ep = -1 := by
    rcases hp with ⟨-, h⟩ | ⟨-, h⟩ <;> rcases he with he | he <;> rw [h, he] <;> norm_num
  have hpy : r.posAt s p 1 = lpY r a t₀ := by rcases hpab with h | h <;> rw [h]; exacts [hya, hyb]
  have hqcol : colAt r s q ∈ pivFam := by
    rcases hpq with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h]; exacts [hpb, hpa]
  have hP := hcl p q ep hpq
  have hQ := hcl q p (-ep) hqp
  have hPR : ep * (r.posAt s p 0 - c) = R := (hP.2.2.1 hcol).1
  have hc3' : (-ep * (r.posAt s q 0 - c) = 2 * R ∨ colAt r s q = cPemove) →
      (∀ l, colAt r s l = cVertex → dist (r.posAt s l) !₂[c, lpY r a t₀] = 2 * R) ∧
        ∀ l, colAt r s l ≠ cEmove := by
    intro h; apply hc3
    rcases hqp with ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩
    · rw [h1, h3] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    · rw [h1, h3] at h
      rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
  have hpq' : (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
    rcases hpq with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  obtain ⟨hsA, hsB⟩ := hsight p q hpq' hlook hidle hcol
  have hseen1 : ∀ l, l ≠ p → SeesFatBoundary (r.posAt s) p l →
      (flipX σ (r.posAt s l), colAt r s l) ∈ flipO σ (viewAt r s p) := fun l hl h =>
    flipO_mem_view r s p l σ (Or.inr ⟨hl, h⟩)
  have hcr : -ep * (r.posAt s q 0 - c) = R → cxAt r a b s = c ∧ radAt r a b s = R := by
    intro hq
    have hab' : e * (r.posAt s a 0 - c) = R ∧ -e * (r.posAt s b 0 - c) = R := by
      rcases hpq with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rw [h1, h3] at hPR; rw [h2, h3] at hq; exact ⟨hPR, hq⟩
      · rw [h1, h3] at hPR; rw [h2, h3, neg_neg] at hq; exact ⟨hq, hPR⟩
    unfold cxAt radAt
    exact hp_mid he (by linarith) hab'.1 hab'.2
  have hview : -ep * (r.posAt s q 0 - c) = R → TwoPiv (flipO σ (viewAt r s p)) →
      cx (flipO σ (viewAt r s p)) = σ * c ∧ rad (flipO σ (viewAt r s p)) = R ∧
        pY (flipO σ (viewAt r s p)) = lpY r a t₀ := by
    intro hq htwo
    obtain ⟨-, hpY, hcx, hrad, -⟩ := view_two hs hent hσ htwo.1 hx hyab
    have hab' : e * (r.posAt s a 0 - c) = R ∧ -e * (r.posAt s b 0 - c) = R := by
      rcases hpq with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rw [h1, h3] at hPR; rw [h2, h3] at hq; exact ⟨hPR, hq⟩
      · rw [h1, h3] at hPR; rw [h2, h3, neg_neg] at hq; exact ⟨hq, hPR⟩
    obtain ⟨hm, hr⟩ := hp_mid he (by linarith) hab'.1 hab'.2
    exact ⟨by rw [hcx, hm], by rw [hrad, hr], by rw [hpY, hya]⟩
  have hpre : -ep * (r.posAt s q 0 - c) = R → TwoPiv (flipO σ (viewAt r s p)) →
      (∀ x ∈ flipO σ (viewAt r s p), x.2 ≠ cEmove) →
      (∀ x ∈ verts (flipO σ (viewAt r s p)), dist x.1 !₂[cx (flipO σ (viewAt r s p)),
        pY (flipO σ (viewAt r s p))] = 2 * rad (flipO σ (viewAt r s p))) →
      ∀ l, l ≠ p → colAt r s l ∈ ({cVertex, cEmove} : Finset Col) →
        SeesFatBoundary (r.posAt s) p l →
        colAt r s l = cVertex ∧
          dist (r.posAt s l) !₂[cxAt r a b s, r.posAt s p 1] = 2 * radAt r a b s := by
    intro hq htwo hnoE hall l hl hc hsee
    obtain ⟨hcx, hrad, hpY⟩ := hview hq htwo
    obtain ⟨e1, e2⟩ := hcr hq
    have hm := hseen1 l hl hsee
    have hv : colAt r s l = cVertex := by
      rcases Finset.mem_insert.1 hc with h | h
      · exact h
      · exact absurd (Finset.mem_singleton.1 h) (hnoE (flipX σ (r.posAt s l), colAt r s l) hm)
    refine ⟨hv, ?_⟩
    have h1 := hall _ (Finset.mem_filter.2 ⟨hm, hv⟩)
    dsimp only at h1
    rw [hcx, hrad, hpY, hp_dist hσ] at h1
    rw [e1, e2, hpy]
    exact h1
  have hother : ∀ x ∈ pivs (flipO σ (viewAt r s p)), x.1 ≠ flipX σ (r.posAt s p) →
      x.2 = colAt r s q := by
    intro x hx hne
    rcases view_piv hs hent hx with rfl | rfl
    · rcases hpq with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
      · exact (hne (by rw [h1])).elim
      · rw [h2]
    · rcases hpq with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
      · rw [h2]
      · exact (hne (by rw [h1])).elim
  have hnp : ∀ w, colAt r s w = cVertex ∨ colAt r s w = cEmove → w ≠ p := fun w hw h => by
    rw [h, hcol] at hw; rcases hw with hw | hw <;> exact absurd hw (by decide)
  rw [g_fst] at hfire
  rcases ra_exp_out (flipX σ (r.posAt s p)) (flipO σ (viewAt r s p)) with h1 | ⟨-, hcond, htgt⟩
  · rw [h1] at hfire; dsimp only at hfire; exact absurd hfire (by decide)
  have hgood : (∀ l, colAt r s l = cVertex → dist (r.posAt s l) !₂[c, lpY r a t₀] = 2 * R) ∧
      ∀ l, colAt r s l ≠ cEmove := by
    have hq' : colAt r s q = cPivot ∨ (colAt r s q = cPrefree ∨ colAt r s q = cFree) ∨ colAt r s q = cExpansion ∨
        colAt r s q = cPemove ∨ colAt r s q = cExpanded := by
      simpa [pivFam, or_assoc] using hqcol
    have hii : (colAt r s q = cPivot ∨ colAt r s q = cPrefree ∨ colAt r s q = cFree) → False := by
      intro hq
      have hqR : -ep * (r.posAt s q 0 - c) = R := by
        rcases hQ.2.2.2.2.2 hq with h | h
        · exact h.1
        · rw [hcol] at h; exact absurd h.2 (by decide)
      have hX8' : ∀ l, colAt r s l = cVertex → dist (r.posAt s l) !₂[c, lpY r a t₀] = R := by
        refine hX8 q p ?_ hq hcol
        rcases hqp with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
      obtain ⟨u, v, -, hu, -⟩ := hX4
      have hucol : colAt r s u = cVertex := by
        rcases Finset.mem_insert.1 hu with h | h
        · exact h
        · have hh := hc4 u (Finset.mem_singleton.1 h)
          have hqE : colAt r s q = cExpansion := by
            rcases hpq with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ <;> rw [h2]
            exacts [hh.2.1, hh.1]
          rcases hq with hq | hq | hq <;> rw [hq] at hqE <;> exact absurd hqE (by decide)
      rcases hcond with ⟨x, hx, hxne, hxc⟩ | ⟨htwo, hnoE, hall⟩
      · rw [hother x hx hxne] at hxc
        rcases hq with hq | hq | hq <;> rw [hq] at hxc <;> rcases hxc with h | h <;>
          exact absurd h (by decide)
      · have hqS : colAt r s q ∈ ({cPivot, cPrefree, cFree, cExpansion} : Finset Col) := by
          rcases hq with hq | hq | hq <;> rw [hq] <;> decide
        have hA := hsA hqS (hpre hqR htwo hnoE hall) u (hnp u (Or.inl hucol))
          (by rw [hucol]; simp)
        obtain ⟨e1, e2⟩ := hcr hqR
        have h1 := hA.2
        rw [e1, e2, hpy] at h1
        have h2 := hX8' u hucol
        linarith
    rcases hq' with hq | hq | hq | hq | hq
    · exact (hii (Or.inl hq)).elim
    · exact (hii (Or.inr hq)).elim
    · have hqR := (hQ.2.2.1 hq).1
      rcases hcond with ⟨x, hx, hxne, hxc⟩ | ⟨htwo, hnoE, hall⟩
      · rw [hother x hx hxne, hq] at hxc
        rcases hxc with h | h <;> exact absurd h (by decide)
      have hqS : colAt r s q ∈ ({cPivot, cPrefree, cFree, cExpansion} : Finset Col) := by rw [hq]; decide
      have hA := hsA hqS (hpre hqR htwo hnoE hall)
      obtain ⟨e1, e2⟩ := hcr hqR
      refine ⟨fun l hl => ?_, fun l hl => ?_⟩
      · have h1 := (hA l (hnp l (Or.inl hl)) (by rw [hl]; simp)).2
        rwa [e1, e2, hpy] at h1
      · have h1 := (hA l (hnp l (Or.inr hl)) (by rw [hl]; simp)).1
        rw [hl] at h1
        exact absurd h1 (by decide)
    · exact hc3' (Or.inr hq)
    · exact hc3' (Or.inl (hQ.2.2.2.2.1 hq))
  obtain ⟨hgv, hgE⟩ := hgood
  refine ⟨?_, hgv, hgE⟩
  obtain ⟨u, v, huv, hu, hv⟩ := hX4
  have hvx : ∀ w, colAt r s w ∈ ({cVertex, cEmove} : Finset Col) → colAt r s w = cVertex := by
    intro w hw; rcases Finset.mem_insert.1 hw with h | h
    · exact h
    · exact absurd (Finset.mem_singleton.1 h) (hgE w)
  have hsee : ∀ w, w ≠ p → colAt r s w ∈ ({cVertex, cEmove} : Finset Col) →
      SeesFatBoundary (r.posAt s) p w := by
    refine hsB c R ep hR7 hep hPR hQ.1 hQ.2.1 ?_
    intro l _ hc
    refine ⟨hvx l hc, ?_⟩
    rw [hpy]
    exact hgv l (hvx l hc)
  have hmem : ∀ w, colAt r s w = cVertex →
      (flipX σ (r.posAt s w), colAt r s w) ∈ verts (flipO σ (viewAt r s p)) := fun w hw =>
    Finset.mem_filter.2 ⟨hseen1 w (hnp w (Or.inl hw))
      (hsee w (hnp w (Or.inl hw)) (by rw [hw]; simp)), hw⟩
  have hall : ∀ x ∈ verts (flipO σ (viewAt r s p)),
      dist x.1 !₂[σ * c, flipX σ (r.posAt s p) 1] = 2 * R := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    obtain ⟨j, -, rfl⟩ := flipO_view_cases hx1
    rw [flip_apply1, hpy]; dsimp only; rw [hp_dist hσ]; exact hgv j hx2
  have hux := hvx u hu
  have hvx' := hvx v hv
  have hne0 : (flipX σ (r.posAt s u), colAt r s u).1 0 ≠
      (flipX σ (r.posAt s v), colAt r s v).1 0 := by
    dsimp only; rw [flip_apply0, flip_apply0]
    intro h0
    have h0' : r.posAt s u 0 = r.posAt s v 0 := by rcases hσ with rfl | rfl <;> linarith
    have su := hp_dsq (r.posAt s u) c (lpY r a t₀)
    have sv := hp_dsq (r.posAt s v) c (lpY r a t₀)
    rw [hgv u hux, h0'] at su
    rw [hgv v hvx'] at sv
    have yu := hrest.2.2.1 u hu
    have yv := hrest.2.2.1 v hv
    have h1 : r.posAt s u 1 - lpY r a t₀ = r.posAt s v 1 - lpY r a t₀ :=
      hp_sq (by linarith) (by linarith) (by linarith)
    have hsep := sep_of_inv r s hinv u v huv
    rw [point_ext h0' (by linarith), dist_self] at hsep
    norm_num at hsep
  obtain ⟨hvc, hvr⟩ := gb_vc (flipX σ (r.posAt s p)) (flipO σ (viewAt r s p)) (σ * c) (2 * R)
    hall _ _ (hmem u hux) (hmem v hvx') hne0
  have hsg : sgn (r.posAt s p 0 - c) = ep := by
    rcases hep with h | h <;> rw [h] at hPR ⊢
    · exact gb_sgn_pos (by linarith)
    · exact gb_sgn_neg (by linarith)
  rw [g_snd, htgt, hvc, hvr, flip_apply0, flip_apply1, hp_unflip hσ, hsg, hpy]

/-- The rule at a *Look* reads the current configuration. -/
theorem look_rule_eq {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (s : ℕ)
    (l : Fin k) (col : Col) (h : colAt r s l = col) (σ : ℝ) :
    gRule σ ((r.state s).seen l).1 ((r.state s).seen l).2 (gviewF (r.state s).seen l) =
      gRule σ (r.posAt s l) col (viewAt r s l) := by
  rw [← h]; rfl

/-- The colour of a pivot after one step, when it shows `expansion`: `expansion`, or it computed
`pivot moving` on its held snapshot. -/
theorem exp_next {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (s : ℕ) (p : Fin k)
    (hc : colAt r s p = cExpansion) :
    colAt r (s + 1) p = cExpansion ∨
      (r.ev s = .compute p ∧ ∃ (a' : PlaneAdv k) (cf : Fin k → P × Col),
        (r.state s).phase p = .looked a' cf ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).1 = cPemove ∧
          colAt r (s + 1) p = cPemove) := by
  rcases rstep inst r d hadm s p with ⟨-, hcc, -, -⟩ | ⟨-, -, -, hcc, -⟩ |
    ⟨he, a', cf, hph, -, -, hcl, σ, hσ, hcn, -, -⟩ | ⟨-, -, -, -, -, hcc, -⟩ | ⟨-, -, -, -, hcc, -⟩
  · left; rw [hcc, hc]
  · left; rw [hcc, hc]
  · rcases ra_exp_out (flipX σ (cf p).1) (flipO σ (gviewF cf p)) with h | ⟨h, -⟩
    · left; rw [hcn, g_fst, hcl, hc, h]
    · right
      have h' : (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).1 = cPemove := by
        rw [g_fst, hcl, hc, h]
      exact ⟨he, a', cf, hph, σ, hσ, h', by rw [hcn, h']⟩
  · left; rw [hcc, hc]
  · left; rw [hcc, hc]

/-- Initialization at the weak cut. -/
theorem aux_init {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ : ℕ)
    (hw : ReadyW r a b t₀) : Aux r a b t₀ t₀ := by
  have _hd := hadm
  refine ⟨?_, ?_⟩
  · intro l hl
    rcases readyW_cols hw l with h | h | h <;> rw [hl] at h <;> exact absurd h (by decide)
  · rintro (h | h)
    · rw [hw.1.2.1] at h; exact absurd h (by decide)
    · rw [hw.1.2.2.1] at h; exact absurd h (by decide)

/-- The common context of the step lemmas. -/
def StepCtx {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ s : ℕ) : Prop :=
  t₀ ≤ s ∧ (∀ u, t₀ ≤ u → u ≤ s → HypAt r a b t₀ u) ∧ NextAt r a b t₀ (s + 1) ∧
    Entrants r {a, b} (s + 1) ∧ (∀ u, t₀ ≤ u → u ≤ s → Aux r a b t₀ u)

theorem g2_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (hC : StepCtx r a b t₀ s) : G2 r a b (s + 1) := by
  obtain ⟨hs0, hHyp, hNext, hent, hA⟩ := hC
  obtain ⟨⟨hw, hArr⟩, -, -⟩ := hHyp s hs0 le_rfl
  have hpiv : PivPart r a b t₀ s := hArr.2.1
  intro l hl a' cf hph σ hσ hfire
  rcases rstep inst r d hadm s l with ⟨-, hcc, hp1, -⟩ | ⟨he, hidle, -, hcc, hp1⟩ |
    ⟨-, a1, cf1, -, -, -, -, σ1, -, -, hp1, -⟩ | ⟨y, q, -, -, -, -, hp1⟩ | ⟨y, -, -, -, -, hp1⟩
  · -- held snapshot: both pivots showed `expansion` and keep it
    rw [hp1] at hph
    have hl0 : colAt r s l = cVertex := by rw [← hcc]; exact hl
    obtain ⟨ha, hb⟩ := (hA s hs0 le_rfl).1 l hl0 a' cf hph σ hσ hfire
    obtain ⟨c, R, e, hB, hX1, hX2, -⟩ := (hA s hs0 le_rfl).2 (Or.inl (by rw [ha]; decide))
    have hdl := (hX2 l hl0 a' cf hph σ hσ hfire).1
    have keep : ∀ p : Fin k, ∀ ep : ℝ, ((p = a ∧ ep = e) ∨ (p = b ∧ ep = -e)) →
        colAt r s p = cExpansion → colAt r (s + 1) p = cExpansion := by
      intro p ep hp hcp
      rcases exp_next inst r d hadm s p hcp with h | ⟨-, a'', cf', hph', σ', hσ', hf', -⟩
      · exact h
      · exfalso
        have h2 := (hX1 p ep hp hcp a'' cf' hph' σ' hσ' hf').2.1 l hl0
        rw [hdl] at h2
        linarith [hB.1]
    exact ⟨keep a e (Or.inl ⟨rfl, rfl⟩) ha, keep b (-e) (Or.inr ⟨rfl, rfl⟩) hb⟩
  · -- the *Look* of `l` at `s`
    rw [hp1] at hph
    injection hph with _ hcf
    subst hcf
    have hl0 : colAt r s l = cVertex := by rw [← hcc]; exact hl
    rw [look_rule_eq r s l cVertex hl0 σ] at hfire
    obtain ⟨ha, hb⟩ := h2v_cols (N := s + 1) (by omega) hent hpiv l σ hσ hfire
    have hla : l ≠ a := by intro h; rw [h, ha] at hl0; exact absurd hl0 (by decide)
    have hlb : l ≠ b := by intro h; rw [h, hb] at hl0; exact absurd hl0 (by decide)
    have unch : ∀ p, p ≠ l → colAt r (s + 1) p = colAt r s p := by
      intro p hp
      refine (rstep_other inst r d hadm s p ?_ ?_ ?_ ?_).2.1
      · rw [he]; intro h; injection h with h; exact hp h.symm
      · rw [he]; intro h; cases h
      · intro q; rw [he]; intro h; cases h
      · rw [he]; intro h; cases h
    exact ⟨by rw [unch a (Ne.symm hla), ha], by rw [unch b (Ne.symm hlb), hb]⟩
  · rw [hp1] at hph; cases hph
  · rw [hp1] at hph; cases hph
  · rw [hp1] at hph; cases hph

/-- `exp_entry` for the entering pivot `p` (the other one is `q`). -/
theorem exp_entry_of {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (hC : StepCtx r a b t₀ s) (hn : ¬ (colAt r s a ∈ expFam ∨ colAt r s b ∈ expFam))
    (p : Fin k) (hpab : p = a ∨ p = b) (hpx : colAt r (s + 1) p ∈ expFam) :
    ∃ c R e, AuxW r a b t₀ (s + 1) c R e := by
  obtain ⟨hs0, hHyp, -, hent, hA⟩ := hC
  obtain ⟨⟨hw, -, hpiv, hrest, hdodge, -, -, -⟩, hWin, -⟩ := hHyp s hs0 le_rfl
  obtain ⟨hEE, -, -, -, -, -, -, hVL, -⟩ := hWin
  obtain ⟨hpa, hpb, -, -, -, hgap, -, -⟩ := hpiv
  have key : ∀ c : Col, c ∈ pivFam → c ∉ expFam → c = cPivot ∨ c = cPrefree ∨ c = cFree := by decide
  have key2 : ∀ c : Col, c ∈ ({cVertex, cEmove} : Finset Col) →
      c ∈ ({cVertex, cEmove, cMv4} : Finset Col) := by decide
  have hexpE : ∀ c : Col, c ∈ expFam → c = cExpansion ∨ c = cPemove ∨ c = cExpanded := by
    decide
  have hwt : ∀ x, (x = a ∨ x = b) → colAt r s x = cPivot ∨ colAt r s x = cPrefree ∨ colAt r s x = cFree := by
    intro x hx
    rcases hx with rfl | rfl
    · exact key _ hpa (fun h => hn (Or.inl h))
    · exact key _ hpb (fun h => hn (Or.inr h))
  have hpwt := hwt p hpab
  have hpne : colAt r s p ∉ expFam := by
    rcases hpwt with h | h | h <;> rw [h] <;> decide
  rcases rstep inst r d hadm s p with ⟨-, hcc, -, -⟩ | ⟨-, -, -, hcc, -⟩ |
    ⟨hev, a', cf, hph, hpos, -, hcl, σ, hσ, hcn, hpn, -⟩ | ⟨-, -, -, -, -, hcc, -⟩ |
      ⟨-, -, -, -, hcc, -⟩
  · rw [hcc] at hpx; exact absurd hpx hpne
  · rw [hcc] at hpx; exact absurd hpx hpne
  swap
  · rw [hcc] at hpx; exact absurd hpx hpne
  swap
  · rw [hcc] at hpx; exact absurd hpx hpne
  rw [hcn, g_fst, hcl] at hpx
  obtain ⟨hsp, hfr⟩ : colAt r s p = cPivot ∧
      (bRule (flipX σ (cf p).1) (colAt r s p) (flipO σ (gviewF cf p))).1 = cExpansion := by
    rcases hexpE _ hpx with h | h | h
    · rcases ra_exp_src _ _ _ h with h' | h'
      · rcases hpwt with h'' | h'' | h'' <;> rw [h''] at h' <;> exact absurd h' (by decide)
      · exact ⟨h', h⟩
    · have h' := ra_pemove_src _ _ _ h
      rcases hpwt with h'' | h'' | h'' <;> rw [h''] at h' <;> exact absurd h' (by decide)
    · rcases ra_expanded_src _ _ _ h with h' | h' <;>
        rcases hpwt with h'' | h'' | h'' <;> rw [h''] at h' <;> exact absurd h' (by decide)
  have hcolp : colAt r (s + 1) p = cExpansion := by rw [hcn, g_fst, hcl]; exact hfr
  have hfire : (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).1 = cExpansion := by
    rw [g_fst, hcl]; exact hfr
  have hunch : ∀ l, l ≠ p → r.posAt (s + 1) l = r.posAt s l ∧
      colAt r (s + 1) l = colAt r s l ∧ (r.state (s + 1)).phase l = (r.state s).phase l := by
    intro l hl
    obtain ⟨h1, h2, h3, -⟩ := rstep_other inst r d hadm s l
      (by rw [hev]; intro h; cases h)
      (by rw [hev]; intro h; injection h with h; exact hl h.symm)
      (fun q' => by rw [hev]; intro h; cases h) (by rw [hev]; intro h; cases h)
    exact ⟨h1, h2, h3⟩
  have hposall : ∀ l, r.posAt (s + 1) l = r.posAt s l := by
    intro l
    by_cases hl : l = p
    · rw [hl]; exact hpos
    · exact (hunch l hl).1
  have htg : tgt r (s + 1) p = r.posAt (s + 1) p := by
    have hy := exp_pending inst r d hadm (s + 1) p _ hcolp hpn
    unfold tgt; rw [hpn]; exact hy
  have hxab : r.posAt s a 0 ≠ r.posAt s b 0 := by
    intro h; rw [h, sub_self, abs_zero] at hgap; norm_num at hgap
  obtain ⟨e, he, hea, heb⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      e * (r.posAt s a 0 - cxAt r a b s) = radAt r a b s ∧
      -e * (r.posAt s b 0 - cxAt r a b s) = radAt r a b s := by
    unfold cxAt radAt
    rcases lt_or_gt_of_ne hxab with h | h
    · refine ⟨-1, Or.inr rfl, ?_, ?_⟩ <;> rw [abs_of_neg (sub_neg.2 h)] <;> ring
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩ <;> rw [abs_of_pos (sub_pos.2 h)] <;> ring
  have hR7 : 7 ≤ radAt r a b s := by unfold radAt; linarith
  have hvR : ∀ l, colAt r (s + 1) l = cVertex →
      dist (r.posAt (s + 1) l) !₂[cxAt r a b s, lpY r a t₀] = radAt r a b s := by
    intro l hl
    have hlp : l ≠ p := by intro h; rw [h, hcolp] at hl; exact absurd hl (by decide)
    rw [(hunch l hlp).2.1] at hl
    rw [hposall]
    exact hrest.2.2.2 (hwt a (Or.inl rfl)) (hwt b (Or.inr rfl)) l hl
  have hnotPE : ∀ x, (x = a ∨ x = b) →
      colAt r (s + 1) x ≠ cPemove ∧ colAt r (s + 1) x ≠ cExpanded := by
    intro x hx
    by_cases hxp : x = p
    · rw [hxp, hcolp]; decide
    · rw [(hunch x hxp).2.1]; rcases hwt x hx with h | h | h <;> rw [h] <;> decide
  have hnoE : ∀ l, colAt r (s + 1) l ≠ cEmove := by
    intro l hl
    by_cases hlp : l = p
    · rw [hlp, hcolp] at hl; exact absurd hl (by decide)
    · rw [(hunch l hlp).2.1] at hl; exact hn (hEE l hl)
  have hX4 : X4 r (s + 1) := by
    rcases snap_since r t₀ s hs0 p a' cf hph with ⟨m, hm0, hms, -, -, hcf, -⟩ | ⟨h0, -⟩
    swap
    · exact (ex0 inst r d hadm a b t₀ hw (fun v hv => hent v (by omega)) p hpab a' cf h0 σ hσ
        hfire).elim
    subst hcf
    rw [hsp] at hfr
    have hL : LockedView (flipO σ (viewAt r m p)) :=
      (expansion_guard _ _ _ (by decide) (by decide) hfr).2
    obtain ⟨-, -, hyam, hybm, -, hgapm, -, -⟩ := (hHyp m hm0 hms.le).1.2.2.1
    have hxm : r.posAt m a 0 ≠ r.posAt m b 0 := by
      intro h; rw [h, sub_self, abs_zero] at hgapm; norm_num at hgapm
    obtain ⟨-, -, -, hradm, -⟩ :=
      view_two (N := s + 1) (by omega) hent hσ hL.1.1 hxm (hyam.trans hybm.symm)
    have hrad5 : 5 ≤ rad (flipO σ (viewAt r m p)) := by rw [hradm]; linarith
    have hne1 : (arcS (flipO σ (viewAt r m p)) 1).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      exact hL.2.2.2.1 (gb_free_empty _ 1 (Or.inl rfl) h hrad5)
    have hne2 : (arcS (flipO σ (viewAt r m p)) (-1)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      exact hL.2.2.2.2 (gb_free_empty _ (-1) (Or.inr rfl) h hrad5)
    obtain ⟨x1, hx1⟩ := hne1
    obtain ⟨x2, hx2⟩ := hne2
    obtain ⟨hx1O, hv1, hs1, -⟩ := Finset.mem_filter.1 hx1
    obtain ⟨hx2O, hv2, hs2, -⟩ := Finset.mem_filter.1 hx2
    obtain ⟨j1, -, rfl⟩ := flipO_view_cases hx1O
    obtain ⟨j2, -, rfl⟩ := flipO_view_cases hx2O
    refine ⟨j1, j2, ?_, arc_stay inst r d hadm m j1 ?_ (s + 1) (by omega),
      arc_stay inst r d hadm m j2 ?_ (s + 1) (by omega)⟩
    · intro h
      rw [h] at hs1
      dsimp only at hs1 hs2
      linarith
    · rw [show colAt r m j1 = cVertex from hv1]; decide
    · rw [show colAt r m j2 = cVertex from hv2]; decide
  refine ⟨cxAt r a b s, radAt r a b s, e,
    ⟨hR7, he, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, hX4, ?_, ?_⟩
  · -- the pivots
    intro p' q' ep' hsel'
    have hR1 : ep' * (r.posAt (s + 1) p' 0 - cxAt r a b s) = radAt r a b s := by
      rw [hposall]
      rcases hsel' with ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩ <;> rw [h1, h3]
      exacts [hea, heb]
    have hp'ab : p' = a ∨ p' = b := by rcases hsel' with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp [h1]
    refine ⟨hR1.ge, by rw [hR1]; linarith, ?_⟩
    by_cases hp'p : p' = p
    · rw [hp'p] at hR1 ⊢
      refine ⟨fun _ => ⟨hR1, Or.inl (by rw [htg]; exact hR1)⟩, fun h => ?_, fun h => ?_,
        fun h => ?_⟩
      · rw [hcolp] at h; exact absurd h (by decide)
      · rw [hcolp] at h; exact absurd h (by decide)
      · rcases h with h | h <;> rw [hcolp] at h <;> exact absurd h (by decide)
    · have hcc := (hunch p' hp'p).2.1
      have hw' := hwt p' hp'ab
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun _ => Or.inl ⟨hR1, ?_⟩⟩
      · rw [hcc] at h; rcases hw' with h' | h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)
      · rw [hcc] at h; rcases hw' with h' | h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)
      · rw [hcc] at h; rcases hw' with h' | h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)
      · rcases hsel' with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> rcases hpab with h3 | h3
        · exact absurd (h1.trans h3.symm) hp'p
        · rw [h2, ← h3]; exact hcolp
        · rw [h2, ← h3]; exact hcolp
        · exact absurd (h1.trans h3.symm) hp'p
  · -- vertex robots
    intro l hl
    exact Or.inl (hvR l hl)
  · -- no doubling yet
    intro h
    exfalso
    rcases h with h | h | h | h
    · rw [hposall] at h; linarith
    · rw [hposall] at h; linarith
    · exact (hnotPE a (Or.inl rfl)).1 h
    · exact (hnotPE b (Or.inr rfl)).1 h
  · intro l hl
    exact absurd hl (hnoE l)
  · -- aligned robots
    intro l hl hy
    have hlp : l ≠ p := by
      intro h; rw [h, hcolp] at hl; rcases hl with h | h <;> exact absurd h (by decide)
    obtain ⟨h1, h2, -⟩ := hunch l hlp
    rw [h2] at hl
    rw [h1] at hy ⊢
    refine ⟨?_, fun hnl => ?_⟩
    · rcases hdodge.1 l hl with h | ⟨-, h | h | h⟩
      · linarith
      · linarith [abs_nonneg (r.posAt s l 0 - cxAt r a b s)]
      · exact absurd (Or.inl h) hn
      · exact absurd (Or.inr h) hn
    · exfalso
      have hla : l ≠ a := by
        rintro rfl; rcases hl with h | h <;> rw [h] at hpa <;> exact absurd hpa (by decide)
      have hlb : l ≠ b := by
        rintro rfl; rcases hl with h | h <;> rw [h] at hpb <;> exact absurd hpb (by decide)
      have hOS := (hHyp s hs0 le_rfl).2.1.2.2.2.2.2.2.2.2.1
      have hst := hOS l (fun u hu1 hu2 => hnl u hu1 (by omega))
      have hl0 := (hw.1.2.2.2.2 l hla hlb).2
      unfold lpY at hy
      rw [hst] at hy
      linarith
  · -- X1
    intro p' ep' hp' hc' a'' cf'' hph'' σ' hσ' hf'
    exfalso
    by_cases hp'p : p' = p
    · rw [hp'p, hpn] at hph''; cases hph''
    · have hp'ab : p' = a ∨ p' = b := by rcases hp' with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
      rw [(hunch p' hp'p).2.1] at hc'
      rcases hwt p' hp'ab with h | h | h <;> rw [h] at hc' <;> exact absurd hc' (by decide)
  · -- X2
    intro l hl a'' cf'' hph'' σ' hσ' hf'
    exfalso
    have hlp : l ≠ p := by intro h; rw [h, hcolp] at hl; exact absurd hl (by decide)
    obtain ⟨-, h2, h3⟩ := hunch l hlp
    rw [h2] at hl
    rw [h3] at hph''
    have := ((hA s hs0 le_rfl).1 l hl a'' cf'' hph'' σ' hσ' hf').1
    exact hn (Or.inl (by rw [this]; decide))
  · -- X3
    intro l hl
    exact absurd hl (hnoE l)
  · -- X6
    intro l hl
    have hlp : l ≠ p := by intro h; rw [h, hcolp] at hl; exact absurd hl (by decide)
    obtain ⟨h1, h2, h3⟩ := hunch l hlp
    rw [h2] at hl
    rw [h1, h3]
    exact hVL l (key2 _ hl)
  · -- X8
    intro p' q' _ _ _ l hl
    exact hvR l hl

theorem exp_entry {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (hC : StepCtx r a b t₀ s) (hn : ¬ (colAt r s a ∈ expFam ∨ colAt r s b ∈ expFam))
    (hx : colAt r (s + 1) a ∈ expFam ∨ colAt r (s + 1) b ∈ expFam) :
    ∃ c R e, AuxW r a b t₀ (s + 1) c R e := by
  rcases hx with h | h
  · exact exp_entry_of inst r d hadm a b t₀ s hC hn a (Or.inl rfl) h
  · exact exp_entry_of inst r d hadm a b t₀ s hC hn b (Or.inr rfl) h

/-- `StepCtx` at an earlier time. -/
theorem stepctx_mono {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {t₀ s : ℕ} (hC : StepCtx r a b t₀ s) (u : ℕ) (h1 : t₀ ≤ u) (h2 : u ≤ s) :
    StepCtx r a b t₀ u := by
  obtain ⟨-, hHyp, hNext, hent, hA⟩ := hC
  refine ⟨h1, fun w hw1 hw2 => hHyp w hw1 (by omega), ?_, fun v hv => hent v (by omega),
    fun w hw1 hw2 => hA w hw1 (by omega)⟩
  rcases Nat.lt_or_eq_of_le h2 with h | rfl
  · obtain ⟨⟨-, -, hP, hR, hD, -⟩, -, hI⟩ := hHyp (u + 1) (by omega) (by omega)
    exact ⟨hP, hR, hD, hI⟩
  · exact hNext

/-- (H3) **No re-entry after the doubling**: a `pivot` does not start a new expansion while the
other pivot shows `expanded`. -/
theorem no_reentry {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (hC : StepCtx r a b t₀ s) (p q : Fin k) (hpq : (p = a ∧ q = b) ∨ (p = b ∧ q = a))
    (hp : colAt r s p = cPivot) (hq : colAt r s q = cExpanded) :
    colAt r (s + 1) p ≠ cExpansion := by
  obtain ⟨hs0, hHyp, -, hent, hA⟩ := hC
  have hw : ReadyW r a b t₀ := (hHyp t₀ le_rfl hs0).1.1
  have hpab : p = a ∨ p = b := by rcases hpq with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hqab : q = a ∨ q = b := by rcases hpq with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  have hsel : ∀ e : ℝ, ∃ ep : ℝ, ((p = a ∧ q = b ∧ ep = e) ∨ (p = b ∧ q = a ∧ ep = -e)) ∧
      ((q = a ∧ p = b ∧ -ep = e) ∨ (q = b ∧ p = a ∧ -ep = -e)) := by
    intro e; rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨e, Or.inl ⟨h1, h2, rfl⟩, Or.inr ⟨h2, h1, rfl⟩⟩
    · exact ⟨-e, Or.inr ⟨h1, h2, rfl⟩, Or.inl ⟨h2, h1, neg_neg e⟩⟩
  have hqexp : ∀ u, colAt r u q ∈ expFam → colAt r u a ∈ expFam ∨ colAt r u b ∈ expFam := by
    intro u hu
    rcases hqab with h | h
    · left; rw [← h]; exact hu
    · right; rw [← h]; exact hu
  intro hE
  rcases rstep inst r d hadm s p with ⟨-, hcc, -, -⟩ | ⟨-, -, -, hcc, -⟩ |
    ⟨-, a', cf, hph, -, -, hcl, σ, hσ, hcn, -, -⟩ | ⟨-, -, -, -, -, hcc, -⟩ | ⟨-, -, -, -, hcc, -⟩
  · rw [hcc, hp] at hE; exact absurd hE (by decide)
  · rw [hcc, hp] at hE; exact absurd hE (by decide)
  swap
  · rw [hcc, hp] at hE; exact absurd hE (by decide)
  swap
  · rw [hcc, hp] at hE; exact absurd hE (by decide)
  have hfire : (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).1 = cExpansion := hcn ▸ hE
  rcases snap_since r t₀ s hs0 p a' cf hph with ⟨m, hm0, hms, hlk, -, hcf, hnc⟩ | ⟨h0, -⟩
  swap
  · exact ex0 inst r d hadm a b t₀ hw (fun v hv => hent v (by omega)) p hpab a' cf h0 σ hσ hfire
  subst hcf
  have hpm : colAt r m p = cPivot := by rw [← hp]; exact hcl
  rw [g_fst, hcl, hp] at hfire
  have hL : LockedView (flipO σ (viewAt r m p)) :=
    (expansion_guard _ _ _ (by decide) (by decide) hfire).2
  have hpc : ∀ v, m ≤ v → v ≤ s → colAt r v p = cPivot := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => intro _; exact hpm
    | succ v hmv ih =>
      intro hv1
      refine (col_keep r v p ?_).trans (ih (by omega))
      rcases Nat.lt_or_eq_of_le hmv with h | rfl
      · exact hnc v h (by omega)
      · rw [hlk]; intro h; cases h
  have hqc : ∀ j, j ≤ s - m → colAt r (s - j) q = cExpanded := by
    intro j
    induction j with
    | zero => intro _; simpa using hq
    | succ j ih =>
      intro hj
      have hu := ih (by omega)
      obtain ⟨u, hu_eq⟩ : ∃ u, u = s - (j + 1) := ⟨_, rfl⟩
      rw [← hu_eq]
      rw [show s - j = u + 1 by omega] at hu
      have hu0 : t₀ ≤ u := by omega
      have hus : u ≤ s := by omega
      have hpu := hpc u (by omega) hus
      by_contra hne
      have hne' : colAt r (u + 1) q ≠ colAt r u q := by rw [hu]; exact Ne.symm hne
      obtain ⟨m', -, -, -, hcm, σ', -, out⟩ := EntryLook.entry_look inst r d hadm u q hne'
      rw [out, gRule_eq] at hu
      rcases ra_expanded_src _ _ _ hu with h | h
      · rw [hcm] at h
        obtain ⟨c, R, e, ⟨-, -, hcl', -⟩, -⟩ :=
          (hA u hu0 hus).2 (hqexp u (by rw [h]; decide))
        obtain ⟨ep, hP, -⟩ := hsel e
        rcases (hcl' p q ep hP).2.2.2.2.2 (Or.inl hpu) with h' | h' <;> rw [h] at h' <;>
          exact absurd h'.2 (by decide)
      · exact hne (by rw [← hcm]; exact h)
  have hqm : colAt r m q = cExpanded := by
    have := hqc (s - m) le_rfl
    rwa [show s - (s - m) = m by omega] at this
  obtain ⟨c, R, e, ⟨hR7, he, hcl', -⟩, -, -, -, -, hX6, -⟩ :=
    (hA m hm0 hms.le).2 (hqexp m (by rw [hqm]; decide))
  obtain ⟨ep, hP, hQ⟩ := hsel e
  have hep : ep = 1 ∨ ep = -1 := by
    rcases hP with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rcases he with he | he <;> rw [h, he] <;> norm_num
  have hpR : ep * (r.posAt m p 0 - c) = 2 * R := by
    rcases (hcl' p q ep hP).2.2.2.2.2 (Or.inl hpm) with h' | h'
    · rw [hqm] at h'; exact absurd h'.2 (by decide)
    · exact h'.1
  have hqR : -ep * (r.posAt m q 0 - c) = 2 * R := (hcl' q p (-ep) hQ).2.2.2.2.1 hqm
  obtain ⟨-, hrad'⟩ := hp_mid hep (by linarith) hpR hqR
  obtain ⟨-, -, hya, hyb, -, hgap, -, -⟩ := (hHyp m hm0 hms.le).1.2.2.1
  have hx : r.posAt m a 0 ≠ r.posAt m b 0 := by
    intro h; rw [h, sub_self, abs_zero] at hgap; norm_num at hgap
  obtain ⟨-, hpY, -, hrad, -⟩ :=
    view_two (N := s + 1) (by omega) hent hσ hL.1.1 hx (hya.trans hyb.symm)
  have hrad2 : rad (flipO σ (viewAt r m p)) = 2 * R := by
    rw [hrad, ← hrad']
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, abs_sub_comm]
  have hfree : FreeS (flipO σ (viewAt r m p)) 1 := by
    apply gb_free _ 1 (R - 1) (Or.inl rfl) (by linarith)
    · intro x hx
      obtain ⟨hxO, hv, -, -⟩ := Finset.mem_filter.1 hx
      obtain ⟨j, -, rfl⟩ := flipO_view_cases hxO
      have h6 := (hX6 j (by rw [show colAt r m j = cVertex from hv]; decide)).1
      rw [flip_apply1, hpY, hya]
      linarith
    · rw [hrad2]; nlinarith
    · rw [hrad2]; linarith
  exact hL.2.2.2.1 hfree

/-! ## The keep step: helpers -/

/-- Robot `j` is named by the event at `s`. -/
def Acts {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (s : ℕ)
    (j : Fin k) : Prop :=
  r.ev s = .look j ∨ r.ev s = .compute j ∨ (∃ q, r.ev s = .progress j q) ∨ r.ev s = .arrive j

theorem acts_unique {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {s : ℕ}
    {i j : Fin k} (hi : Acts r s i) (hj : Acts r s j) : i = j := by
  rcases hi with h | h | ⟨q, h⟩ | h <;> rcases hj with h' | h' | ⟨q', h'⟩ | h' <;>
    rw [h] at h' <;> cases h' <;> rfl

theorem unch {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (s : ℕ) (j : Fin k)
    (h : ¬ Acts r s j) :
    r.posAt (s + 1) j = r.posAt s j ∧ colAt r (s + 1) j = colAt r s j ∧
      (r.state (s + 1)).phase j = (r.state s).phase j ∧
      (r.state (s + 1)).conf j = (r.state s).conf j :=
  rstep_other inst r d hadm s j (fun e => h (Or.inl e)) (fun e => h (Or.inr (Or.inl e)))
    (fun q e => h (Or.inr (Or.inr (Or.inl ⟨q, e⟩)))) (fun e => h (Or.inr (Or.inr (Or.inr e))))

theorem unch_of {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (s : ℕ) {i : Fin k}
    (hi : Acts r s i) (j : Fin k) (hj : j ≠ i) :
    r.posAt (s + 1) j = r.posAt s j ∧ colAt r (s + 1) j = colAt r s j ∧
      (r.state (s + 1)).phase j = (r.state s).phase j ∧
      (r.state (s + 1)).conf j = (r.state s).conf j :=
  unch inst r d hadm s j (fun h => hj (acts_unique h hi))

/-- The colours whose every rule output keeps the robot in place. -/
def stayCol : Finset Col := {cPivot, cPrefree, cFree, cExpansion, cExpanded, cVertex, cOff, cMid}

theorem ra_free_tgt (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 = cFree) : (bRule p col O).2 = p := by
  fin_cases col
  all_goals
    simp (config := {decide := true}) only [bRule, ite_true, ite_false] at h ⊢
  all_goals first
    | rfl
    | (exact absurd h (by decide))
    | (unfold offRule interRule selectRule markCol at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold candRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold hmoveRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold pivotRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold prefreeRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold freeRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold expRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold expandedRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold vertexRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold mvRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))

/-- Only a `pivot` outputs `prefree`, in place. -/
theorem ra_pre_tgt (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 = cPrefree) : (bRule p col O).2 = p := by
  fin_cases col
  all_goals
    simp (config := {decide := true}) only [bRule, ite_true, ite_false] at h ⊢
  all_goals first
    | rfl
    | (exact absurd h (by decide))
    | (unfold offRule interRule selectRule markCol at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold candRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold hmoveRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold pivotRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold prefreeRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold freeRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold expRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold expandedRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold vertexRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold mvRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))

theorem ra_expd_tgt (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 = cExpanded) : (bRule p col O).2 = p := by
  fin_cases col
  all_goals
    simp (config := {decide := true}) only [bRule, ite_true, ite_false] at h ⊢
  all_goals first
    | rfl
    | (exact absurd h (by decide))
    | (unfold offRule interRule selectRule markCol at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold candRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold hmoveRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold pivotRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold prefreeRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold freeRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold expRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold expandedRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold vertexRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold mvRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))

theorem ra_stay_tgt (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 ∈ stayCol) : (bRule p col O).2 = p := by
  have key : ∀ c : Col, c ∈ stayCol → c = cPivot ∨ c = cPrefree ∨ c = cFree ∨ c = cExpansion ∨
      c = cExpanded ∨ c = cVertex ∨ c = cOff ∨ c = cMid := by decide
  rcases key _ h with h' | h' | h' | h' | h' | h' | h' | h'
  · exact piv_rule_tgt p col O h'
  · exact ra_pre_tgt p col O h'
  · exact ra_free_tgt p col O h'
  · exact exp_rule_tgt p col O h'
  · exact ra_expd_tgt p col O h'
  · exact ra_vertex_tgt p col O h'
  · exact offmid_rule_tgt p col O (Or.inl h')
  · exact offmid_rule_tgt p col O (Or.inr h')

theorem ra_stay_gtgt {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col) (O : Finset (P × Col))
    (h : (gRule σ p col O).1 ∈ stayCol) : (gRule σ p col O).2 = p := by
  unfold gRule at h ⊢
  rw [ra_stay_tgt _ _ _ h]
  exact Bridge.fb_flip_flip hσ p

/-- **Pending target of a robot of a staying colour**: its position. -/
theorem pend_stay {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) :
    ∀ t l (y : P), colAt r t l ∈ stayCol → (r.state t).phase l = .moving y →
      y = r.posAt t l := by
  intro t
  induction t with
  | zero =>
    intro l y _ h
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    intro l y hc hph
    rcases rstep inst r d hadm t l with ⟨hp, hcc, hp1, -⟩ | ⟨-, -, -, -, hp1⟩ |
      ⟨-, a, cf, -, hp, hcf, -, σ, hσ, hcn, hpn, -⟩ | ⟨y', q, -, hph0, hon, hcc, hp1⟩ |
        ⟨y', -, -, -, -, hp1⟩
    · rw [hp]; exact ih l y (hcc ▸ hc) (hp1 ▸ hph)
    · rw [hp1] at hph; cases hph
    · rw [hpn] at hph; cases hph
      rw [ra_stay_gtgt hσ _ _ _ (hcn ▸ hc), hcf, hp]
    · rw [hp1] at hph; cases hph
      have hy := ih l y (hcc ▸ hc) hph0
      rw [← hy, segment_same] at hon
      rw [Set.mem_singleton_iff.1 hon]
    · rw [hp1] at hph; cases hph

/-- A robot of a staying colour keeps its position over one step. -/
theorem stay_pos {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (s : ℕ) (l : Fin k)
    (h : colAt r s l ∈ stayCol) : r.posAt (s + 1) l = r.posAt s l := by
  rcases rstep inst r d hadm s l with ⟨hp, -⟩ | ⟨-, -, hp, -⟩ | ⟨-, -, -, -, hp, -⟩ |
    ⟨y, q, -, hph0, hon, -⟩ | ⟨y, -, hph0, hp, -⟩
  · exact hp
  · exact hp
  · exact hp
  · have hy := pend_stay inst r d hadm s l y h hph0
    rw [hy, segment_same] at hon
    exact Set.mem_singleton_iff.1 hon
  · rw [hp]; exact pend_stay inst r d hadm s l y h hph0

theorem seg_coord {p z w : P} (hw : w ∈ segment ℝ p z) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ ∀ i, w i = p i + τ * (z i - p i) := by
  obtain ⟨τ, ⟨h0, h1⟩, rfl⟩ := pc_segment_parameter p z w hw
  exact ⟨τ, h0, h1, fun i => by simp [smul_eq_mul]⟩

theorem v0 (x y : ℝ) : (!₂[x, y] : P) 0 = x := by simp

theorem kk_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hc
  push_neg at hc
  nlinarith

theorem col_const {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (p : Fin k) (m : ℕ) : ∀ s, m ≤ s → (∀ v, m ≤ v → v < s → r.ev v ≠ .compute p) →
      colAt r s p = colAt r m p := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => intro _; rfl
  | succ s hms ih =>
    intro h
    rw [col_keep r s p (h s hms (by omega))]
    exact ih (fun v h1 h2 => h v h1 (by omega))

theorem ra_pf_src (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 = cPivot ∨ (bRule p col O).1 = cPrefree ∨ (bRule p col O).1 = cFree)
    (hc : col ∈ pivFam) : col = cPivot ∨ (col = cPrefree ∨ col = cFree) ∨ col = cExpanded := by
  have key : ∀ c : Col, c ∈ pivFam → c = cPivot ∨ c = cPrefree ∨ c = cFree ∨ c = cExpansion ∨
      c = cPemove ∨ c = cExpanded := by decide
  rcases key col hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (Or.inl rfl))
  · exact Or.inr (Or.inl (Or.inr rfl))
  · exfalso
    rcases ra_exp_out p O with h' | ⟨h', -⟩ <;> rw [h'] at h <;> (try dsimp only at h) <;>
      rcases h with h | h | h <;> exact absurd h (by decide)
  · exfalso
    rw [ra_pemove_out] at h
    dsimp only at h
    rcases h with h | h | h <;> exact absurd h (by decide)
  · exact Or.inr (Or.inr rfl)

theorem pq_ne {k : ℕ} {a b p q : Fin k} (hab : a ≠ b)
    (hpq : (p = a ∧ q = b) ∨ (p = b ∧ q = a)) : p ≠ q := by
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · exact Ne.symm hab

theorem pq_swap {k : ℕ} {a b p q : Fin k} (hpq : (p = a ∧ q = b) ∨ (p = b ∧ q = a)) :
    (q = a ∧ p = b) ∨ (q = b ∧ p = a) := by
  rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

theorem sel_pair {k : ℕ} {a b p q : Fin k} {e ep : ℝ}
    (h : (p = a ∧ q = b ∧ ep = e) ∨ (p = b ∧ q = a ∧ ep = -e)) :
    (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
  rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

theorem sel_one {k : ℕ} {a b p q : Fin k} {e ep : ℝ}
    (h : (p = a ∧ q = b ∧ ep = e) ∨ (p = b ∧ q = a ∧ ep = -e)) :
    (p = a ∧ ep = e) ∨ (p = b ∧ ep = -e) := by
  rcases h with ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩
  · exact Or.inl ⟨h1, h3⟩
  · exact Or.inr ⟨h1, h3⟩

theorem sel_swap {k : ℕ} {a b p q : Fin k} {e ep : ℝ}
    (h : (p = a ∧ q = b ∧ ep = e) ∨ (p = b ∧ q = a ∧ ep = -e)) :
    (q = a ∧ p = b ∧ -ep = e) ∨ (q = b ∧ p = a ∧ -ep = -e) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inr ⟨h2, h1, by rw [h3]⟩
  · exact Or.inl ⟨h2, h1, by rw [h3, neg_neg]⟩

theorem sel_ep {k : ℕ} {a b p q : Fin k} {e ep : ℝ} (he : e = 1 ∨ e = -1)
    (h : (p = a ∧ q = b ∧ ep = e) ∨ (p = b ∧ q = a ∧ ep = -e)) : ep = 1 ∨ ep = -1 := by
  rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact he
  · rcases he with rfl | rfl
    · right; norm_num
    · left; norm_num

/-- The context of the keep step. -/
def KCtx {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ s : ℕ) (c R e : ℝ) : Prop :=
  StepCtx r a b t₀ s ∧ AuxW r a b t₀ s c R e ∧ (colAt r s a ∈ expFam ∨ colAt r s b ∈ expFam) ∧
    (colAt r (s + 1) a ∈ expFam ∨ colAt r (s + 1) b ∈ expFam)

/-- During the keep step no robot aligns or dodges (`DodgePart`: dodging needs waiting pivots). -/
theorem k_nododge {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (c R e : ℝ) (hK : KCtx r a b t₀ s c R e) : ∀ j, colAt r s j ∉ dodgeFam := by
  intro j hj
  have hD := (hK.1.2.1 s hK.1.1 le_rfl).1.2.2.2.2.1
  obtain ⟨ha, hb⟩ := hD.2.2.2.2.2.2.2 ⟨j, hj⟩
  have key : ∀ x : Col, (x = cPivot ∨ x = cPrefree ∨ x = cFree) → x ∉ expFam := by decide
  rcases hK.2.2.1 with h | h
  · exact key _ ha h
  · exact key _ hb h

theorem k_pf0 {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {t₀ s : ℕ} {c R e : ℝ} (hK : KCtx r a b t₀ s c R e) (p q : Fin k)
    (hpq : (p = a ∧ q = b) ∨ (p = b ∧ q = a))
    (hp : colAt r s p = cPivot ∨ colAt r s p = cPrefree ∨ colAt r s p = cFree)
    (hq : colAt r s q = cPivot ∨ colAt r s q = cPrefree ∨ colAt r s q = cFree) : False := by
  have key : ∀ x : Col, (x = cPivot ∨ x = cPrefree ∨ x = cFree) → x ∉ expFam := by decide
  have hx := hK.2.2.1
  rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2] at hx <;> rcases hx with h | h
  · exact key _ hp h
  · exact key _ hq h
  · exact key _ hq h
  · exact key _ hp h

theorem k_pf1 {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {t₀ s : ℕ} {c R e : ℝ} (hK : KCtx r a b t₀ s c R e) (p q : Fin k)
    (hpq : (p = a ∧ q = b) ∨ (p = b ∧ q = a))
    (hp : colAt r (s + 1) p = cPivot ∨ colAt r (s + 1) p = cPrefree ∨ colAt r (s + 1) p = cFree)
    (hq : colAt r (s + 1) q = cPivot ∨ colAt r (s + 1) q = cPrefree ∨ colAt r (s + 1) q = cFree) : False := by
  have key : ∀ x : Col, (x = cPivot ∨ x = cPrefree ∨ x = cFree) → x ∉ expFam := by decide
  have hx := hK.2.2.2
  rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2] at hx <;> rcases hx with h | h
  · exact key _ hp h
  · exact key _ hq h
  · exact key _ hq h
  · exact key _ hp h

/-- A waiting pivot and an `expansion` partner: the partner does not fire `pivot moving`. -/
theorem k_nowait {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {t₀ s : ℕ} {c R e : ℝ} (hK : KCtx r a b t₀ s c R e) (p q : Fin k) (eq : ℝ)
    (hq : (q = a ∧ eq = e) ∨ (q = b ∧ eq = -e)) (hpq : (p = a ∧ q = b) ∨ (p = b ∧ q = a))
    (hp : colAt r s p = cPivot ∨ colAt r s p = cPrefree ∨ colAt r s p = cFree) (hqe : colAt r s q = cExpansion)
    (a' : PlaneAdv k) (cf : Fin k → P × Col) (hph : (r.state s).phase q = .looked a' cf)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hf : (gRule σ (cf q).1 (cf q).2 (gviewF cf q)).1 = cPemove) : False := by
  obtain ⟨-, ⟨hB, hX1, -, -, hX4, -, hX8⟩, -, -⟩ := hK
  obtain ⟨-, hV, hN⟩ := hX1 q eq hq hqe a' cf hph σ hσ hf
  obtain ⟨u, v, -, hu, -⟩ := hX4
  have hu' : colAt r s u = cVertex := by
    rcases Finset.mem_insert.1 hu with h | h
    · exact h
    · exact absurd (Finset.mem_singleton.1 h) (hN u)
  have h8 := hX8 p q hpq hp hqe u hu'
  rw [hV u hu'] at h8
  linarith [hB.1]

/-- (H5) An `expanded` pivot turning `pivot`/`free` sees no `expansion` or `pivot moving`
partner: the partner shows `pivot`, `free` or `expanded`. -/
theorem no_back {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (c R e : ℝ) (hK : KCtx r a b t₀ s c R e) (p q : Fin k)
    (hpq : (p = a ∧ q = b) ∨ (p = b ∧ q = a))
    (hp : colAt r s p = cExpanded)
    (hp1 : colAt r (s + 1) p = cPivot ∨ colAt r (s + 1) p = cPrefree ∨ colAt r (s + 1) p = cFree) :
    colAt r s q = cPivot ∨ (colAt r s q = cPrefree ∨ colAt r s q = cFree) ∨ colAt r s q = cExpanded := by
  obtain ⟨hC, -⟩ := hK
  have hC' := hC
  obtain ⟨hs0, hHyp, -, hent, -⟩ := hC
  have hw : ReadyW r a b t₀ := (hHyp t₀ le_rfl hs0).1.1
  have hpab : p = a ∨ p = b := by rcases hpq with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hpq' := pq_swap hpq
  rcases rstep inst r d hadm s p with ⟨-, hcc, -, -⟩ | ⟨-, -, -, hcc, -⟩ |
    ⟨-, a', cf, hph, -, -, hcl, σ, hσ, hcn, -, -⟩ | ⟨-, -, -, -, -, hcc, -⟩ | ⟨-, -, -, -, hcc, -⟩
  · rw [hcc, hp] at hp1; rcases hp1 with h | h | h <;> exact absurd h (by decide)
  · rw [hcc, hp] at hp1; rcases hp1 with h | h | h <;> exact absurd h (by decide)
  swap
  · rw [hcc, hp] at hp1; rcases hp1 with h | h | h <;> exact absurd h (by decide)
  swap
  · rw [hcc, hp] at hp1; rcases hp1 with h | h | h <;> exact absurd h (by decide)
  have hfire : (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).1 = cPivot ∨
      (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).1 = cPrefree ∨
      (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).1 = cFree := hcn ▸ hp1
  rcases snap_since r t₀ s hs0 p a' cf hph with ⟨m, hm0, hms, hlk, -, hcf, hnc⟩ | ⟨-, hnc0⟩
  swap
  · exfalso
    have hc0 : colAt r t₀ p = cPivot := by
      rcases hpab with h | h <;> rw [h]
      · exact hw.1.2.1
      · exact hw.1.2.2.1
    have h := col_const r p t₀ s hs0 (fun v h1 h2 => hnc0 v h1 h2)
    rw [hp, hc0] at h
    exact absurd h (by decide)
  subst hcf
  have hpc : ∀ u, m ≤ u → u ≤ s → colAt r u p = cExpanded := by
    intro u h1 h2
    have h := col_const r p m u h1 (fun v hv1 hv2 => by
      rcases Nat.lt_or_eq_of_le hv1 with h | rfl
      · exact hnc v h (by omega)
      · rw [hlk]; intro h; cases h)
    have h' := col_const r p m s hms.le (fun v hv1 hv2 => by
      rcases Nat.lt_or_eq_of_le hv1 with h | rfl
      · exact hnc v h hv2
      · rw [hlk]; intro h; cases h)
    rw [h, ← h', hp]
  rw [look_rule_eq r m p cExpanded (hpc m le_rfl hms.le) σ, g_fst] at hfire
  obtain ⟨-, hout⟩ := ra_expanded_out (flipX σ (r.posAt m p)) (flipO σ (viewAt r m p))
  rcases hout with h | ⟨-, x, hx, hxne, hxc⟩
  · rw [h] at hfire; rcases hfire with h' | h' | h' <;> exact absurd h' (by decide)
  have hxpq : x = (flipX σ (r.posAt m p), colAt r m p) ∨
      x = (flipX σ (r.posAt m q), colAt r m q) := by
    rcases view_piv (N := s + 1) (by omega) hent hx with h | h <;>
      rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr h
    · exact Or.inl h
  have hqm : colAt r m q = cExpanded ∨ colAt r m q = cPivot := by
    rcases hxpq with h | h
    · exact absurd (by rw [h] : x.1 = flipX σ (r.posAt m p)) hxne
    · rw [h] at hxc; exact hxc
  have hq3 : ∀ x : Col, x = cPivot ∨ (x = cPrefree ∨ x = cFree) ∨ x = cExpanded →
      x ≠ cExpansion ∧ x ≠ cPemove := by decide
  have hpf : ∀ x : Col, x ∈ pivFam → x ≠ cExpansion → x ≠ cPemove →
      x = cPivot ∨ (x = cPrefree ∨ x = cFree) ∨ x = cExpanded := by decide
  have hind : ∀ u, m ≤ u → u ≤ s →
      colAt r u q = cPivot ∨ (colAt r u q = cPrefree ∨ colAt r u q = cFree) ∨ colAt r u q = cExpanded := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => intro _; exact hqm.elim (fun h => Or.inr (Or.inr h)) (fun h => Or.inl h)
    | succ u hmu ih =>
      intro hus
      have ihu := ih (by omega)
      have hpu := hpc u hmu (by omega)
      have hmem : colAt r (u + 1) q ∈ pivFam := by
        obtain ⟨⟨-, -, hP, -⟩, -, -⟩ := hHyp (u + 1) (by omega) hus
        rcases hpq with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2]
        · exact hP.2.1
        · exact hP.1
      apply hpf _ hmem
      · intro hE
        have hE' := hE
        have hne : colAt r (u + 1) q ≠ colAt r u q := by
          rw [hE]; intro h; exact (hq3 _ ihu).1 h.symm
        obtain ⟨m', -, -, -, hcm, σ', -, out⟩ := EntryLook.entry_look inst r d hadm u q hne
        rw [out, gRule_eq] at hE
        rcases ra_exp_src _ _ _ hE with h | h
        · exact (hq3 _ ihu).1 (hcm ▸ h)
        · exact no_reentry inst r d hadm a b t₀ u (stepctx_mono hC' u (by omega) (by omega))
            q p hpq' (hcm ▸ h) hpu hE'
      · intro hE
        have hne : colAt r (u + 1) q ≠ colAt r u q := by
          rw [hE]; intro h; exact (hq3 _ ihu).2 h.symm
        obtain ⟨m', -, -, -, hcm, σ', -, out⟩ := EntryLook.entry_look inst r d hadm u q hne
        rw [out, gRule_eq] at hE
        exact (hq3 _ ihu).1 (hcm ▸ ra_pemove_src _ _ _ hE)
  exact hind s hms.le le_rfl

/-- Sources of a `vertex` robot after one step. -/
theorem k_vsrc {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (c R e : ℝ) (hK : KCtx r a b t₀ s c R e) (l : Fin k) (hl : colAt r (s + 1) l = cVertex) :
    r.posAt (s + 1) l = r.posAt s l ∧ (colAt r s l = cVertex ∨
      (colAt r s l = cEmove ∧ ∀ y : P, (r.state s).phase l ≠ .moving y)) := by
  have hnd := k_nododge inst r d hadm a b t₀ s c R e hK l
  rcases rstep inst r d hadm s l with ⟨hp, hcc, -⟩ | ⟨-, -, hp, hcc, -⟩ |
    ⟨-, a', cf, hph, hp, -, hcl, σ, hσ, hcn, -⟩ | ⟨y, q, -, hph0, hon, hcc, -⟩ |
      ⟨y, -, hph0, hp, hcc, -⟩
  · exact ⟨hp, Or.inl (hcc ▸ hl)⟩
  · exact ⟨hp, Or.inl (hcc ▸ hl)⟩
  · have hout : (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cVertex := hcn ▸ hl
    rw [g_fst] at hout
    have hsrc := ra_arc_src _ _ _ (Or.inl hout)
    rw [hcl] at hsrc
    refine ⟨hp, ?_⟩
    rcases hsrc with h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, fun y hy => by rw [hph] at hy; cases hy⟩
    · exact absurd (show colAt r s l ∈ dodgeFam by rw [h]; decide) hnd
  · have hc0 : colAt r s l = cVertex := hcc ▸ hl
    have hy := pend_stay inst r d hadm s l y (by rw [hc0]; decide) hph0
    rw [hy, segment_same] at hon
    exact ⟨Set.mem_singleton_iff.1 hon, Or.inl hc0⟩
  · have hc0 : colAt r s l = cVertex := hcc ▸ hl
    exact ⟨by rw [hp]; exact pend_stay inst r d hadm s l y (by rw [hc0]; decide) hph0,
      Or.inl hc0⟩

/-- Sources of an `expand moving` robot after one step. -/
theorem k_esrc {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (c R e : ℝ) (hK : KCtx r a b t₀ s c R e) (l : Fin k) (hl : colAt r (s + 1) l = cEmove) :
    colAt r s l = cEmove ∨ (colAt r s l = cVertex ∧ ∃ (a' : PlaneAdv k) (cf : Fin k → P × Col),
      (r.state s).phase l = .looked a' cf ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cEmove ∧
        r.ev s = .compute l ∧ r.posAt (s + 1) l = r.posAt s l ∧ (cf l).1 = r.posAt s l ∧
        (r.state (s + 1)).phase l = .moving (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).2) := by
  have hnd := k_nododge inst r d hadm a b t₀ s c R e hK l
  rcases rstep inst r d hadm s l with ⟨-, hcc, -⟩ | ⟨-, -, -, hcc, -⟩ |
    ⟨he, a', cf, hph, hp, hcf, hcl, σ, hσ, hcn, hpn, -⟩ | ⟨-, -, -, -, -, hcc, -⟩ |
      ⟨-, -, -, -, hcc, -⟩
  · exact Or.inl (hcc ▸ hl)
  · exact Or.inl (hcc ▸ hl)
  · have hout : (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cEmove := hcn ▸ hl
    have hout' := hout
    rw [g_fst] at hout'
    have hsrc := ra_arc_src _ _ _ (Or.inr hout')
    rw [hcl] at hsrc
    rcases hsrc with h | h | h
    · exact Or.inr ⟨h, a', cf, hph, σ, hσ, hout, he, hp, hcf, hpn⟩
    · exact Or.inl h
    · exact absurd (show colAt r s l ∈ dodgeFam by rw [h]; decide) hnd
  · exact Or.inl (hcc ▸ hl)
  · exact Or.inl (hcc ▸ hl)

/-- Every `vertex` robot on `S*` and no `expand moving` robot: kept by one step. -/
theorem k_vt {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (c R e : ℝ) (hK : KCtx r a b t₀ s c R e)
    (hV : ∀ l, colAt r s l = cVertex → dist (r.posAt s l) !₂[c, lpY r a t₀] = 2 * R)
    (hN : ∀ l, colAt r s l ≠ cEmove) :
    (∀ l, colAt r (s + 1) l = cVertex →
      dist (r.posAt (s + 1) l) !₂[c, lpY r a t₀] = 2 * R) ∧
      ∀ l, colAt r (s + 1) l ≠ cEmove := by
  constructor
  · intro l hl
    obtain ⟨hp, h | ⟨h, -⟩⟩ := k_vsrc inst r d hadm a b t₀ s c R e hK l hl
    · rw [hp]; exact hV l h
    · exact absurd h (hN l)
  · intro l hl
    rcases k_esrc inst r d hadm a b t₀ s c R e hK l hl with h | ⟨h, a', cf, hph, σ, hσ, hf, -⟩
    · exact hN l h
    · have h2 := (hK.2.1.2.2.1 l h a' cf hph σ hσ hf).1
      rw [hV l h] at h2
      linarith [hK.2.1.1.1]

/-- A pivot at `2 R0` or showing `pivot moving` after the step was so before, or it computed
`pivot moving` on a snapshot, which places every `vertex` robot on `S*`. -/
theorem k_pc {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (c R e : ℝ) (hK : KCtx r a b t₀ s c R e) (p : Fin k) (ep : ℝ)
    (hp : (p = a ∧ ep = e) ∨ (p = b ∧ ep = -e))
    (h : ep * (r.posAt (s + 1) p 0 - c) = 2 * R ∨ colAt r (s + 1) p = cPemove) :
    (ep * (r.posAt s p 0 - c) = 2 * R ∨ colAt r s p = cPemove) ∨
      ((∀ l, colAt r s l = cVertex → dist (r.posAt s l) !₂[c, lpY r a t₀] = 2 * R) ∧
        ∀ l, colAt r s l ≠ cEmove) := by
  have hX1 := hK.2.1.2.1
  have hP0 := (hK.1.2.1 s hK.1.1 le_rfl).1.2.2.1
  have hpf : colAt r s p ∈ pivFam := by
    rcases hp with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h']
    · exact hP0.1
    · exact hP0.2.1
  have key : ∀ x : Col, x ∈ pivFam → x ≠ cPemove → x ∈ stayCol := by decide
  rcases rstep inst r d hadm s p with ⟨hpp, hcc, -⟩ | ⟨-, -, hpp, hcc, -⟩ |
    ⟨-, a', cf, hph, hpp, -, hcl, σ, hσ, hcn, -⟩ | ⟨y, q, -, hph0, hon, hcc, -⟩ |
      ⟨y, -, hph0, hpp, hcc, -⟩
  · left; rw [hpp, hcc] at h; exact h
  · left; rw [hpp, hcc] at h; exact h
  · rcases h with h | h
    · left; left; rw [hpp] at h; exact h
    · by_cases hc : colAt r s p = cPemove
      · exact Or.inl (Or.inr hc)
      · right
        have hout : (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).1 = cPemove := hcn ▸ h
        have hout' := hout
        rw [g_fst] at hout'
        have hce : colAt r s p = cExpansion := by rw [← hcl]; exact ra_pemove_src _ _ _ hout'
        obtain ⟨-, h2, h3⟩ := hX1 p ep hp hce a' cf hph σ hσ hout
        exact ⟨h2, h3⟩
  · by_cases hc : colAt r s p = cPemove
    · exact Or.inl (Or.inr hc)
    · left
      have hy := pend_stay inst r d hadm s p y (key _ hpf hc) hph0
      rw [hy, segment_same] at hon
      rw [Set.mem_singleton_iff.1 hon, hcc] at h
      exact h
  · by_cases hc : colAt r s p = cPemove
    · exact Or.inl (Or.inr hc)
    · left
      rw [hpp, pend_stay inst r d hadm s p y (key _ hpf hc) hph0, hcc] at h
      exact h

theorem kb1_pos {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (c R e : ℝ) (hK : KCtx r a b t₀ s c R e) (p q : Fin k) (ep : ℝ)
    (hsel : (p = a ∧ q = b ∧ ep = e) ∨ (p = b ∧ q = a ∧ ep = -e)) :
    R ≤ ep * (r.posAt (s + 1) p 0 - c) ∧ ep * (r.posAt (s + 1) p 0 - c) ≤ 2 * R := by
  have hB := hK.2.1.1
  obtain ⟨h1, h2, -, h4, -⟩ := hB.2.2.1 p q ep hsel
  have hep := sel_ep hB.2.1 hsel
  have hP0 := (hK.1.2.1 s hK.1.1 le_rfl).1.2.2.1
  have hpf : colAt r s p ∈ pivFam := by
    rcases sel_one hsel with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h']
    · exact hP0.1
    · exact hP0.2.1
  have key : ∀ x : Col, x ∈ pivFam → x ≠ cPemove → x ∈ stayCol := by decide
  rcases rstep inst r d hadm s p with ⟨hpp, -⟩ | ⟨-, -, hpp, -⟩ | ⟨-, -, -, -, hpp, -⟩ |
    ⟨y, q', -, hph0, hon, hcc, -⟩ | ⟨y, -, hph0, hpp, hcc, -⟩
  · rw [hpp]; exact ⟨h1, h2⟩
  · rw [hpp]; exact ⟨h1, h2⟩
  · rw [hpp]; exact ⟨h1, h2⟩
  · by_cases hc : colAt r s p = cPemove
    · have hy := (h4 hc).1 y hph0
      obtain ⟨τ, hτ0, hτ1, hco⟩ := seg_coord hon
      have hy0 : ep * (y 0 - c) = 2 * R := by
        rw [hy, v0]; rcases hep with rfl | rfl <;> ring
      have hτy : τ * (ep * (y 0 - c)) = τ * (2 * R) := by rw [hy0]
      rw [hco 0]
      constructor
      · nlinarith [mul_nonneg hτ0 (sub_nonneg.2 h2)]
      · nlinarith [mul_nonneg (sub_nonneg.2 hτ1) (sub_nonneg.2 h2)]
    · have hy := pend_stay inst r d hadm s p y (key _ hpf hc) hph0
      rw [hy, segment_same] at hon
      rw [Set.mem_singleton_iff.1 hon]; exact ⟨h1, h2⟩
  · by_cases hc : colAt r s p = cPemove
    · have hy := (h4 hc).1 y hph0
      rw [hpp, hy, v0]
      rcases hep with rfl | rfl <;> constructor <;> linarith [hB.1]
    · rw [hpp, pend_stay inst r d hadm s p y (key _ hpf hc) hph0]; exact ⟨h1, h2⟩

theorem kb1_exp {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (c R e : ℝ) (hK : KCtx r a b t₀ s c R e) (p q : Fin k) (ep : ℝ)
    (hsel : (p = a ∧ q = b ∧ ep = e) ∨ (p = b ∧ q = a ∧ ep = -e))
    (hc : colAt r (s + 1) p = cExpansion) :
    ep * (r.posAt (s + 1) p 0 - c) = R ∧
      (ep * (tgt r (s + 1) p 0 - c) = R ∨ ep * (tgt r (s + 1) p 0 - c) = 2 * R) := by
  have hK' := hK
  obtain ⟨⟨hs0, hHyp, -, hent, -⟩, ⟨hB, -, -, -, hX4, -, hX8⟩, -, -⟩ := hK
  obtain ⟨⟨hw, -, hP0, hR0, -⟩, hWin, hI0⟩ := hHyp s hs0 le_rfl
  obtain ⟨-, -, h3, -, -, h6⟩ := hB.2.2.1 p q ep hsel
  have hep := sel_ep hB.2.1 hsel
  rcases rstep inst r d hadm s p with ⟨hpp, hcc, hph1, hcf1⟩ | ⟨he, hidle, hpp, hcc, hph1⟩ |
    ⟨-, a', cf, -, hpp, hcf, hcl, σ, hσ, hcn, hpn, -⟩ | ⟨y, q', -, hph0, hon, hcc, hph1⟩ |
      ⟨y, -, hph0, hpp, hcc, hph1⟩
  · rw [hpp, tgt_unch r s p hph1 hcf1]; exact h3 (hcc ▸ hc)
  · have hc0 : colAt r s p = cExpansion := hcc ▸ hc
    refine ⟨by rw [hpp]; exact (h3 hc0).1, ?_⟩
    obtain ⟨-, -, σ, hσ, htg⟩ :=
      tgt_looked inst r d hadm (s + 1) p (r.adv s) (r.state s).seen hph1
    rw [htg, look_rule_eq r s p cExpansion hc0 σ]
    rcases ra_exp_out (flipX σ (r.posAt s p)) (flipO σ (viewAt r s p)) with h | ⟨h, -⟩
    · left
      rw [exp_grule_tgt hσ (r.posAt s p) cExpansion (viewAt r s p) (by rw [g_fst, h])]
      exact (h3 hc0).1
    · right
      have hf : (gRule σ (r.posAt s p) cExpansion (viewAt r s p)).1 = cPemove := by
        rw [g_fst, h]
      rw [(h2p (N := s + 1) hw.1.1 (by omega) hent c R e hB hX4 hX8 hP0 hR0 hI0 hWin.2.1 p ep
        (sel_one hsel) he hidle hc0 σ hσ hf).1, v0]
      rcases hep with rfl | rfl <;> ring
  · have hout : (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).1 = cExpansion := hcn ▸ hc
    have hout' := hout
    rw [g_fst] at hout'
    have hR : ep * (r.posAt s p 0 - c) = R := by
      rcases ra_exp_src _ _ _ hout' with h | h <;> rw [hcl] at h
      · exact (h3 h).1
      · rcases h6 (Or.inl h) with h' | ⟨-, h'⟩
        · exact h'.1
        · exact absurd hc (no_reentry inst r d hadm a b t₀ s hK'.1 p q (sel_pair hsel) h h')
    have htg : tgt r (s + 1) p = (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).2 := by
      unfold tgt; rw [hpn]
    rw [hpp, htg, exp_grule_tgt hσ _ _ _ hout, hcf]
    exact ⟨hR, Or.inl hR⟩
  · have hc0 : colAt r s p = cExpansion := hcc ▸ hc
    have hy := exp_pending inst r d hadm s p y hc0 hph0
    have htg : tgt r (s + 1) p = y := by unfold tgt; rw [hph1]
    rw [hy, segment_same] at hon
    rw [Set.mem_singleton_iff.1 hon, htg, hy]
    exact ⟨(h3 hc0).1, Or.inl (h3 hc0).1⟩
  · have hc0 : colAt r s p = cExpansion := hcc ▸ hc
    have hy := exp_pending inst r d hadm s p y hc0 hph0
    have htg : tgt r (s + 1) p = r.posAt (s + 1) p := by unfold tgt; rw [hph1]
    rw [htg, hpp, hy]
    exact ⟨(h3 hc0).1, Or.inl (h3 hc0).1⟩

theorem kb1_pem {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (c R e : ℝ) (hK : KCtx r a b t₀ s c R e) (p q : Fin k) (ep : ℝ)
    (hsel : (p = a ∧ q = b ∧ ep = e) ∨ (p = b ∧ q = a ∧ ep = -e))
    (hc : colAt r (s + 1) p = cPemove) :
    (∀ y : P, (r.state (s + 1)).phase p = .moving y → y = !₂[c + ep * (2 * R), lpY r a t₀]) ∧
      ((∀ y : P, (r.state (s + 1)).phase p ≠ .moving y) →
        ep * (r.posAt (s + 1) p 0 - c) = 2 * R) := by
  have hB := hK.2.1.1
  have hX1 := hK.2.1.2.1
  obtain ⟨-, -, -, h4, -, -⟩ := hB.2.2.1 p q ep hsel
  have hep := sel_ep hB.2.1 hsel
  rcases rstep inst r d hadm s p with ⟨hpp, hcc, hph1, -⟩ | ⟨-, hidle, hpp, hcc, hph1⟩ |
    ⟨-, a', cf, hph, -, -, hcl, σ, hσ, hcn, hpn, -⟩ | ⟨y, q', -, hph0, -, hcc, hph1⟩ |
      ⟨y, -, hph0, hpp, hcc, hph1⟩
  · rw [hpp, hph1]; exact h4 (hcc ▸ hc)
  · have hc0 : colAt r s p = cPemove := hcc ▸ hc
    have hnm : ∀ y : P, (r.state s).phase p ≠ .moving y := by
      intro y hy; rw [hidle] at hy; cases hy
    rw [hpp, hph1]
    exact ⟨fun y hy => (by cases hy), fun _ => (h4 hc0).2 hnm⟩
  · have hout : (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).1 = cPemove := hcn ▸ hc
    have hout' := hout
    rw [g_fst] at hout'
    have hce : colAt r s p = cExpansion := by rw [← hcl]; exact ra_pemove_src _ _ _ hout'
    have h1 := (hX1 p ep (sel_one hsel) hce a' cf hph σ hσ hout).1
    rw [hpn]
    exact ⟨fun y hy => by cases hy; exact h1, fun h' => absurd rfl (h' _)⟩
  · have hc0 : colAt r s p = cPemove := hcc ▸ hc
    rw [hph1]
    exact ⟨fun y' hy' => by cases hy'; exact (h4 hc0).1 y hph0, fun h' => absurd rfl (h' _)⟩
  · have hc0 : colAt r s p = cPemove := hcc ▸ hc
    have hy := (h4 hc0).1 y hph0
    rw [hph1, hpp, hy, v0]
    exact ⟨fun y' hy' => (by cases hy'), fun _ => by rcases hep with rfl | rfl <;> ring⟩

theorem kb1_expd {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (c R e : ℝ) (hK : KCtx r a b t₀ s c R e) (p q : Fin k) (ep : ℝ)
    (hsel : (p = a ∧ q = b ∧ ep = e) ∨ (p = b ∧ q = a ∧ ep = -e))
    (hc : colAt r (s + 1) p = cExpanded) : ep * (r.posAt (s + 1) p 0 - c) = 2 * R := by
  have hB := hK.2.1.1
  obtain ⟨-, -, -, h4, h5, -⟩ := hB.2.2.1 p q ep hsel
  rcases rstep inst r d hadm s p with ⟨hpp, hcc, -⟩ | ⟨-, -, hpp, hcc, -⟩ |
    ⟨-, a', cf, hph, hpp, -, hcl, σ, -, hcn, -⟩ | ⟨-, -, -, -, -, hcc, -⟩ | ⟨-, -, -, -, hcc, -⟩
  · rw [hpp]; exact h5 (hcc ▸ hc)
  · rw [hpp]; exact h5 (hcc ▸ hc)
  · rw [hpp]
    have hout : (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).1 = cExpanded := hcn ▸ hc
    rw [g_fst] at hout
    rcases ra_expanded_src _ _ _ hout with h | h <;> rw [hcl] at h
    · exact (h4 h).2 (fun y hy => by rw [hph] at hy; cases hy)
    · exact h5 h
  · have hc0 : colAt r s p = cExpanded := hcc ▸ hc
    rw [stay_pos inst r d hadm s p (by rw [hc0]; decide)]; exact h5 hc0
  · have hc0 : colAt r s p = cExpanded := hcc ▸ hc
    rw [stay_pos inst r d hadm s p (by rw [hc0]; decide)]; exact h5 hc0

theorem kb1_pf {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (c R e : ℝ) (hK : KCtx r a b t₀ s c R e) (p q : Fin k) (ep : ℝ)
    (hsel : (p = a ∧ q = b ∧ ep = e) ∨ (p = b ∧ q = a ∧ ep = -e))
    (hc : colAt r (s + 1) p = cPivot ∨ colAt r (s + 1) p = cPrefree ∨ colAt r (s + 1) p = cFree) :
    (ep * (r.posAt (s + 1) p 0 - c) = R ∧ colAt r (s + 1) q = cExpansion) ∨
      (ep * (r.posAt (s + 1) p 0 - c) = 2 * R ∧ colAt r (s + 1) q = cExpanded) := by
  have hK' := hK
  obtain ⟨⟨hs0, hHyp, -⟩, ⟨hB, -⟩, -, -⟩ := hK
  obtain ⟨⟨hw, -, hP0, -⟩, -, -⟩ := hHyp s hs0 le_rfl
  obtain ⟨-, -, -, -, h5, h6⟩ := hB.2.2.1 p q ep hsel
  have hpq := sel_pair hsel
  have hne : q ≠ p := (pq_ne hw.1.1 hpq).symm
  have hpf : colAt r s p ∈ pivFam := by
    rcases hpq with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h']
    · exact hP0.1
    · exact hP0.2.1
  by_cases hA : Acts r s p
  · obtain ⟨-, hqc, -⟩ := unch_of inst r d hadm s hA q hne
    rw [hqc]
    rcases rstep inst r d hadm s p with ⟨hpp, hcc, -⟩ | ⟨-, -, hpp, hcc, -⟩ |
      ⟨-, a', cf, -, hpp, -, hcl, σ, -, hcn, -⟩ | ⟨-, -, -, -, -, hcc, -⟩ |
        ⟨-, -, -, -, hcc, -⟩
    · rw [hpp]; exact h6 (hcc ▸ hc)
    · rw [hpp]; exact h6 (hcc ▸ hc)
    · rw [hpp]
      have hout : (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).1 = cPivot ∨
          (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).1 = cPrefree ∨
          (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).1 = cFree := hcn ▸ hc
      rw [g_fst] at hout
      have hsrc := ra_pf_src _ _ _ hout (by rw [hcl]; exact hpf)
      rw [hcl] at hsrc
      rcases hsrc with h | h | h
      · exact h6 (Or.inl h)
      · exact h6 (Or.inr h)
      · rcases no_back inst r d hadm a b t₀ s c R e hK' p q hpq h hc with h' | h' | h'
        · exact (k_pf1 hK' p q hpq hc (Or.inl (by rw [hqc]; exact h'))).elim
        · exact (k_pf1 hK' p q hpq hc (Or.inr (by rw [hqc]; exact h'))).elim
        · exact Or.inr ⟨h5 h, h'⟩
    · have hc0 : colAt r s p = cPivot ∨ colAt r s p = cPrefree ∨ colAt r s p = cFree := hcc ▸ hc
      rw [stay_pos inst r d hadm s p (by rcases hc0 with h | h | h <;> rw [h] <;> decide)]
      exact h6 hc0
    · have hc0 : colAt r s p = cPivot ∨ colAt r s p = cPrefree ∨ colAt r s p = cFree := hcc ▸ hc
      rw [stay_pos inst r d hadm s p (by rcases hc0 with h | h | h <;> rw [h] <;> decide)]
      exact h6 hc0
  · obtain ⟨hpp, hpc, -⟩ := unch inst r d hadm s p hA
    rw [hpp]
    have hc0 : colAt r s p = cPivot ∨ colAt r s p = cPrefree ∨ colAt r s p = cFree := hpc ▸ hc
    rcases h6 hc0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; refine ⟨h1, ?_⟩
      rcases exp_next inst r d hadm s q h2 with h' | ⟨-, a', cf, hph, σ, hσ, hf, -⟩
      · exact h'
      · exact (k_nowait hK' p q (-ep) (sel_one (sel_swap hsel)) hpq hc0 h2 a' cf hph σ hσ
          hf).elim
    · right; refine ⟨h1, ?_⟩
      by_contra hq1
      rcases rstep inst r d hadm s q with ⟨-, hcc, -⟩ | ⟨-, -, -, hcc, -⟩ |
        ⟨-, a', cf, -, -, -, hcl, σ, -, hcn, -⟩ | ⟨-, -, -, -, -, hcc, -⟩ | ⟨-, -, -, -, hcc, -⟩
      · exact hq1 (by rw [hcc]; exact h2)
      · exact hq1 (by rw [hcc]; exact h2)
      · have hout := hcn
        rw [g_fst, hcl, h2] at hout
        rcases (ra_expanded_out (flipX σ (cf q).1) (flipO σ (gviewF cf q))).2 with
          h' | ⟨h', -⟩
        · rw [h'] at hout; exact hq1 hout
        · rw [h'] at hout
          exact k_pf1 hK' p q hpq hc (Or.inl hout)
      · exact hq1 (by rw [hcc]; exact h2)
      · exact hq1 (by rw [hcc]; exact h2)

theorem k_b1 {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (c R e : ℝ) (hK : KCtx r a b t₀ s c R e) :
    ∀ p q : Fin k, ∀ ep : ℝ, ((p = a ∧ q = b ∧ ep = e) ∨ (p = b ∧ q = a ∧ ep = -e)) →
      R ≤ ep * (r.posAt (s + 1) p 0 - c) ∧ ep * (r.posAt (s + 1) p 0 - c) ≤ 2 * R ∧
      (colAt r (s + 1) p = cExpansion → ep * (r.posAt (s + 1) p 0 - c) = R ∧
        (ep * (tgt r (s + 1) p 0 - c) = R ∨ ep * (tgt r (s + 1) p 0 - c) = 2 * R)) ∧
      (colAt r (s + 1) p = cPemove →
        (∀ y : P, (r.state (s + 1)).phase p = .moving y → y = !₂[c + ep * (2 * R), lpY r a t₀]) ∧
        ((∀ y : P, (r.state (s + 1)).phase p ≠ .moving y) →
          ep * (r.posAt (s + 1) p 0 - c) = 2 * R)) ∧
      (colAt r (s + 1) p = cExpanded → ep * (r.posAt (s + 1) p 0 - c) = 2 * R) ∧
      ((colAt r (s + 1) p = cPivot ∨ colAt r (s + 1) p = cPrefree ∨ colAt r (s + 1) p = cFree) →
        (ep * (r.posAt (s + 1) p 0 - c) = R ∧ colAt r (s + 1) q = cExpansion) ∨
          (ep * (r.posAt (s + 1) p 0 - c) = 2 * R ∧ colAt r (s + 1) q = cExpanded)) := by
  intro p q ep hsel
  obtain ⟨h1, h2⟩ := kb1_pos inst r d hadm a b t₀ s c R e hK p q ep hsel
  exact ⟨h1, h2, kb1_exp inst r d hadm a b t₀ s c R e hK p q ep hsel,
    kb1_pem inst r d hadm a b t₀ s c R e hK p q ep hsel,
    kb1_expd inst r d hadm a b t₀ s c R e hK p q ep hsel,
    kb1_pf inst r d hadm a b t₀ s c R e hK p q ep hsel⟩

theorem k_b2 {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (c R e : ℝ) (hK : KCtx r a b t₀ s c R e) :
    ∀ l, colAt r (s + 1) l = cVertex →
      dist (r.posAt (s + 1) l) !₂[c, lpY r a t₀] = R ∨
        dist (r.posAt (s + 1) l) !₂[c, lpY r a t₀] = 2 * R := by
  have hB := hK.2.1.1
  intro l hl
  obtain ⟨hp, h | ⟨h, hnm⟩⟩ := k_vsrc inst r d hadm a b t₀ s c R e hK l hl
  · rw [hp]; exact hB.2.2.2.1 l h
  · rw [hp]; right; exact (hB.2.2.2.2.2.1 l h).2.2.2.2.2 hnm

theorem k_b3 {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (c R e : ℝ) (hK : KCtx r a b t₀ s c R e) :
    (e * (r.posAt (s + 1) a 0 - c) = 2 * R ∨ -e * (r.posAt (s + 1) b 0 - c) = 2 * R ∨
        colAt r (s + 1) a = cPemove ∨ colAt r (s + 1) b = cPemove) →
      (∀ l, colAt r (s + 1) l = cVertex → dist (r.posAt (s + 1) l) !₂[c, lpY r a t₀] = 2 * R) ∧
        ∀ l, colAt r (s + 1) l ≠ cEmove := by
  have hB3 := hK.2.1.1.2.2.2.2.1
  intro hcond
  have ha := k_pc inst r d hadm a b t₀ s c R e hK a e (Or.inl ⟨rfl, rfl⟩)
  have hb := k_pc inst r d hadm a b t₀ s c R e hK b (-e) (Or.inr ⟨rfl, rfl⟩)
  have hVN : (∀ l, colAt r s l = cVertex → dist (r.posAt s l) !₂[c, lpY r a t₀] = 2 * R) ∧
      ∀ l, colAt r s l ≠ cEmove := by
    rcases hcond with h | h | h | h
    · rcases ha (Or.inl h) with h' | h'
      · rcases h' with h' | h'
        · exact hB3 (Or.inl h')
        · exact hB3 (Or.inr (Or.inr (Or.inl h')))
      · exact h'
    · rcases hb (Or.inl h) with h' | h'
      · rcases h' with h' | h'
        · exact hB3 (Or.inr (Or.inl h'))
        · exact hB3 (Or.inr (Or.inr (Or.inr h')))
      · exact h'
    · rcases ha (Or.inr h) with h' | h'
      · rcases h' with h' | h'
        · exact hB3 (Or.inl h')
        · exact hB3 (Or.inr (Or.inr (Or.inl h')))
      · exact h'
    · rcases hb (Or.inr h) with h' | h'
      · rcases h' with h' | h'
        · exact hB3 (Or.inr (Or.inl h'))
        · exact hB3 (Or.inr (Or.inr (Or.inr h')))
      · exact h'
  exact k_vt inst r d hadm a b t₀ s c R e hK hVN.1 hVN.2

theorem k_b4 {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (c R e : ℝ) (hK : KCtx r a b t₀ s c R e) :
    ∀ l, colAt r (s + 1) l = cEmove →
      colAt r (s + 1) a = cExpansion ∧ colAt r (s + 1) b = cExpansion ∧
        R ≤ dist (r.posAt (s + 1) l) !₂[c, lpY r a t₀] ∧
        dist (r.posAt (s + 1) l) !₂[c, lpY r a t₀] ≤ 2 * R ∧
        (∀ y : P, (r.state (s + 1)).phase l = .moving y →
          y 1 = r.posAt (s + 1) l 1 ∧ dist y !₂[c, lpY r a t₀] = 2 * R) ∧
        ((∀ y : P, (r.state (s + 1)).phase l ≠ .moving y) →
          dist (r.posAt (s + 1) l) !₂[c, lpY r a t₀] = 2 * R) := by
  have hK' := hK
  obtain ⟨⟨hs0, -, -, -, hA⟩, ⟨hB, hX1, hX2, hX3, -, -, -⟩, -, -⟩ := hK
  have hG2 : G2 r a b s := (hA s hs0 le_rfl).1
  have hR0 : (0 : ℝ) ≤ R := by linarith [hB.1]
  intro l hl
  rcases k_esrc inst r d hadm a b t₀ s c R e hK' l hl with
    h | ⟨h, a', cf, hph, σ, hσ, hf, he, hp, -, hpn⟩
  · obtain ⟨ha, hb, hd1, hd2, hmv, hnm⟩ := hB.2.2.2.2.2.1 l h
    have keep : ∀ p : Fin k, ∀ ep : ℝ, ((p = a ∧ ep = e) ∨ (p = b ∧ ep = -e)) →
        colAt r s p = cExpansion → colAt r (s + 1) p = cExpansion := by
      intro p ep hsel hcp
      rcases exp_next inst r d hadm s p hcp with h' | ⟨-, a'', cf', hph', σ', hσ', hf', -⟩
      · exact h'
      · exact absurd h ((hX1 p ep hsel hcp a'' cf' hph' σ' hσ' hf').2.2 l)
    refine ⟨keep a e (Or.inl ⟨rfl, rfl⟩) ha, keep b (-e) (Or.inr ⟨rfl, rfl⟩) hb, ?_⟩
    rcases rstep inst r d hadm s l with ⟨hpp, -, hp1, -⟩ | ⟨-, hidle, hpp, -, hp1⟩ |
      ⟨-, a', cf, -, -, -, hcl, σ, -, hcn, -⟩ | ⟨y, q, -, hph0, hon, -, hp1⟩ |
        ⟨y, -, hph0, hpp, -, hp1⟩
    · rw [hpp, hp1]; exact ⟨hd1, hd2, hmv, hnm⟩
    · have hnm' : ∀ y : P, (r.state s).phase l ≠ .moving y := by
        intro y hy; rw [hidle] at hy; cases hy
      have h2 := hnm hnm'
      rw [hpp, hp1]
      refine ⟨by rw [h2]; linarith, le_of_eq h2, fun y hy => (by cases hy), fun _ => h2⟩
    · exfalso
      have hout : colAt r (s + 1) l =
          (bRule (flipX σ (cf l).1) cEmove (flipO σ (gviewF cf l))).1 := by
        rw [hcn, g_fst, hcl, h]
      rw [ra_emove_out, hl] at hout
      have h' : cEmove = cVertex := hout
      exact absurd h' (by decide)
    · obtain ⟨hy1, hy2⟩ := hmv y hph0
      obtain ⟨el, hel, h0, h1⟩ := hX3 l h y hph0
      obtain ⟨τ, hτ0, hτ1, hco⟩ := seg_coord hon
      have hel2 : el ^ 2 = 1 := by rcases hel with rfl | rfl <;> norm_num
      have hp1' : r.posAt (s + 1) l 1 = r.posAt s l 1 := by rw [hco 1, hy1]; ring
      have hXl : el * (r.posAt s l 0 - c) ≤ el * (r.posAt (s + 1) l 0 - c) := by
        rw [hco 0]; nlinarith [mul_nonneg hτ0 (sub_nonneg.2 h1)]
      have hXu : el * (r.posAt (s + 1) l 0 - c) ≤ el * (y 0 - c) := by
        rw [hco 0]; nlinarith [mul_nonneg (sub_nonneg.2 hτ1) (sub_nonneg.2 h1)]
      have sq0 : ∀ z : ℝ, z ^ 2 = (el * z) ^ 2 := fun z => by rw [mul_pow, hel2, one_mul]
      have e1 : (r.posAt s l 0 - c) ^ 2 ≤ (r.posAt (s + 1) l 0 - c) ^ 2 := by
        rw [sq0 (r.posAt s l 0 - c), sq0 (r.posAt (s + 1) l 0 - c)]
        nlinarith [mul_nonneg (sub_nonneg.2 hXl)
          (by linarith : (0 : ℝ) ≤ el * (r.posAt s l 0 - c) + el * (r.posAt (s + 1) l 0 - c))]
      have e2 : (r.posAt (s + 1) l 0 - c) ^ 2 ≤ (y 0 - c) ^ 2 := by
        rw [sq0 (r.posAt (s + 1) l 0 - c), sq0 (y 0 - c)]
        nlinarith [mul_nonneg (sub_nonneg.2 hXu)
          (by linarith : (0 : ℝ) ≤ el * (r.posAt (s + 1) l 0 - c) + el * (y 0 - c))]
      have dpos := hp_dsq (r.posAt s l) c (lpY r a t₀)
      have dpos' := hp_dsq (r.posAt (s + 1) l) c (lpY r a t₀)
      have dy := hp_dsq y c (lpY r a t₀)
      rw [hp1'] at dpos'
      rw [hy1, hy2] at dy
      refine ⟨kk_le dist_nonneg ?_, kk_le (by linarith) ?_, fun y' hy' => ?_,
        fun h' => absurd hp1 (h' y)⟩
      · nlinarith [mul_le_mul hd1 hd1 hR0 dist_nonneg]
      · nlinarith
      · rw [hp1] at hy'; cases hy'; exact ⟨hy1.trans hp1'.symm, hy2⟩
    · obtain ⟨-, hy2⟩ := hmv y hph0
      rw [hpp, hp1]
      refine ⟨by rw [hy2]; linarith, le_of_eq hy2, fun y' hy' => (by cases hy'), fun _ => hy2⟩
  · obtain ⟨ha, hb⟩ := hG2 l h a' cf hph σ hσ hf
    obtain ⟨hd, hy1, hd2, -⟩ := hX2 l h a' cf hph σ hσ hf
    have hAc : Acts r s l := Or.inr (Or.inl he)
    have hla : a ≠ l := by intro h'; rw [h', h] at ha; exact absurd ha (by decide)
    have hlb : b ≠ l := by intro h'; rw [h', h] at hb; exact absurd hb (by decide)
    refine ⟨by rw [(unch_of inst r d hadm s hAc a hla).2.1, ha],
      by rw [(unch_of inst r d hadm s hAc b hlb).2.1, hb], ?_⟩
    rw [hp, hpn]
    refine ⟨le_of_eq hd.symm, by rw [hd]; linarith, fun y hy => ?_, fun h' => absurd rfl (h' _)⟩
    cases hy
    exact ⟨hy1, hd2⟩

theorem k_b5 {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (c R e : ℝ) (hK : KCtx r a b t₀ s c R e) :
    ∀ l, (colAt r (s + 1) l = cOff ∨ colAt r (s + 1) l = cMid) →
      lpY r a t₀ ≤ r.posAt (s + 1) l 1 + 8 →
      4 * |r.posAt (s + 1) l 0 - c| ≤ 5 * R ∧
        ((∀ s', t₀ ≤ s' → s' ≤ s + 1 → colAt r s' l = cOff ∨ colAt r s' l = cMid) →
          2 * |r.posAt (s + 1) l 0 - c| ≤ R) := by
  have hB := hK.2.1.1
  intro l hl hy
  have hnd := k_nododge inst r d hadm a b t₀ s c R e hK l
  have hc0 : colAt r s l = cOff ∨ colAt r s l = cMid := by
    rcases rstep inst r d hadm s l with ⟨-, hcc, -⟩ | ⟨-, -, -, hcc, -⟩ |
      ⟨-, a', cf, -, -, -, hcl, σ, -, hcn, -⟩ | ⟨-, -, -, -, -, hcc, -⟩ | ⟨-, -, -, -, hcc, -⟩
    · exact hcc ▸ hl
    · exact hcc ▸ hl
    · have hout : (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cOff ∨
          (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cMid := hcn ▸ hl
      rw [g_fst] at hout
      rcases ra_offmid_src _ _ _ hout with h | h | h <;> rw [hcl] at h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (show colAt r s l ∈ dodgeFam by rw [h]; decide) hnd
    · exact hcc ▸ hl
    · exact hcc ▸ hl
  have hp := stay_pos inst r d hadm s l (by rcases hc0 with h | h <;> rw [h] <;> decide)
  rw [hp] at hy ⊢
  obtain ⟨g1, g2⟩ := hB.2.2.2.2.2.2 l hc0 hy
  exact ⟨g1, fun hnl => g2 fun u hu1 hu2 => hnl u hu1 (by omega)⟩

theorem k_x1 {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (c R e : ℝ) (hK : KCtx r a b t₀ s c R e) : X1 r a b t₀ (s + 1) c R e := by
  have hK' := hK
  obtain ⟨⟨hs0, hHyp, -, hent, -⟩, ⟨hB, hX1, -, -, hX4, -, hX8⟩, -, -⟩ := hK
  obtain ⟨⟨hw, -, hP0, hR0, -⟩, hWin, hI0⟩ := hHyp s hs0 le_rfl
  intro p ep hp hcol a' cf hph σ hσ hf
  rcases rstep inst r d hadm s p with ⟨-, hcc, hp1, -⟩ | ⟨he, hidle, -, hcc, hp1⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, hp1, _⟩ | ⟨_, _, _, _, _, _, hp1⟩ | ⟨_, _, _, _, _, hp1⟩
  · obtain ⟨h1, h2, h3⟩ := hX1 p ep hp (hcc ▸ hcol) a' cf (hp1 ▸ hph) σ hσ hf
    obtain ⟨h4, h5⟩ := k_vt inst r d hadm a b t₀ s c R e hK' h2 h3
    exact ⟨h1, h4, h5⟩
  · rw [hp1] at hph
    injection hph with _ hcf
    subst hcf
    have hc0 : colAt r s p = cExpansion := hcc ▸ hcol
    rw [look_rule_eq r s p cExpansion hc0 σ] at hf ⊢
    obtain ⟨h1, h2, h3⟩ := h2p (N := s + 1) hw.1.1 (by omega) hent c R e hB hX4 hX8 hP0 hR0
      hI0 hWin.2.1 p ep hp he hidle hc0 σ hσ hf
    obtain ⟨h4, h5⟩ := k_vt inst r d hadm a b t₀ s c R e hK' h2 h3
    exact ⟨h1, h4, h5⟩
  · rw [hp1] at hph; cases hph
  · rw [hp1] at hph; cases hph
  · rw [hp1] at hph; cases hph

theorem k_x2 {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (c R e : ℝ) (hK : KCtx r a b t₀ s c R e) : X2 r a t₀ (s + 1) c R := by
  obtain ⟨⟨hs0, hHyp, -, hent, -⟩, ⟨hB, -, hX2, -, -, hX6, -⟩, -, -⟩ := hK
  obtain ⟨⟨-, -, hP0, hR0, -⟩, -, -⟩ := hHyp s hs0 le_rfl
  intro l hl a' cf hph σ hσ hf
  rcases rstep inst r d hadm s l with ⟨hp, hcc, hp1, -⟩ | ⟨-, -, hp, hcc, hp1⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, hp1, _⟩ | ⟨_, _, _, _, _, _, hp1⟩ | ⟨_, _, _, _, _, hp1⟩
  · rw [hp]; exact hX2 l (hcc ▸ hl) a' cf (hp1 ▸ hph) σ hσ hf
  · rw [hp1] at hph
    injection hph with _ hcf
    subst hcf
    have hl0 : colAt r s l = cVertex := hcc ▸ hl
    rw [look_rule_eq r s l cVertex hl0 σ] at hf ⊢
    rw [hp]
    exact h2v (N := s + 1) (by omega) hent c R e hB hX6 hP0 hR0 l hl0 σ hσ hf
  · rw [hp1] at hph; cases hph
  · rw [hp1] at hph; cases hph
  · rw [hp1] at hph; cases hph

theorem k_x3 {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (c R e : ℝ) (hK : KCtx r a b t₀ s c R e) : X3 r (s + 1) c := by
  have hX2 := hK.2.1.2.2.1
  have hX3 := hK.2.1.2.2.2.1
  intro l hl y hy
  rcases k_esrc inst r d hadm a b t₀ s c R e hK l hl with
    h | ⟨h, a', cf, hph, σ, hσ, hf, -, hp, -, hpn⟩
  · rcases rstep inst r d hadm s l with ⟨hp, -, hp1, -⟩ | ⟨-, -, -, -, hp1⟩ |
      ⟨-, a', cf, -, -, -, hcl, σ, -, hcn, -⟩ | ⟨y', q, -, hph0, hon, -, hp1⟩ |
        ⟨y', -, -, -, -, hp1⟩
    · rw [hp]; exact hX3 l h y (hp1 ▸ hy)
    · rw [hp1] at hy; cases hy
    · exfalso
      have hout : colAt r (s + 1) l =
          (bRule (flipX σ (cf l).1) cEmove (flipO σ (gviewF cf l))).1 := by
        rw [hcn, g_fst, hcl, h]
      rw [ra_emove_out, hl] at hout
      have h' : cEmove = cVertex := hout
      exact absurd h' (by decide)
    · rw [hp1] at hy; cases hy
      obtain ⟨el, hel, h0, h1⟩ := hX3 l h y hph0
      obtain ⟨τ, hτ0, hτ1, hco⟩ := seg_coord hon
      refine ⟨el, hel, ?_, ?_⟩ <;> rw [hco 0]
      · nlinarith [mul_nonneg hτ0 (sub_nonneg.2 h1)]
      · nlinarith [mul_nonneg (sub_nonneg.2 hτ1) (sub_nonneg.2 h1)]
    · rw [hp1] at hy; cases hy
  · rw [hpn] at hy; cases hy
    obtain ⟨-, -, -, el, hel, h0, h1⟩ := hX2 l h a' cf hph σ hσ hf
    rw [hp]; exact ⟨el, hel, h0, h1⟩

theorem k_x4 {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (c R e : ℝ) (hK : KCtx r a b t₀ s c R e) : X4 r (s + 1) := by
  obtain ⟨u, v, huv, hu, hv⟩ := hK.2.1.2.2.2.2.1
  exact ⟨u, v, huv, arc_step inst r d hadm s u hu, arc_step inst r d hadm s v hv⟩

theorem k_x6 {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (c R e : ℝ) (hK : KCtx r a b t₀ s c R e) : X6 r a t₀ (s + 1) R := by
  have hX2 := hK.2.1.2.2.1
  have hX6 := hK.2.1.2.2.2.2.2.1
  intro l hl
  have hnd := k_nododge inst r d hadm a b t₀ s c R e hK l
  rcases rstep inst r d hadm s l with ⟨hp, hcc, hp1, -⟩ | ⟨-, -, hp, hcc, hp1⟩ |
    ⟨-, a', cf, hph, hp, hcf, hcl, σ, hσ, hcn, hpn, -⟩ | ⟨y, q, -, hph0, hon, hcc, hp1⟩ |
      ⟨y, -, hph0, hp, hcc, hp1⟩
  · rw [hp, hp1]; exact hX6 l (hcc ▸ hl)
  · obtain ⟨h1, -⟩ := hX6 l (hcc ▸ hl)
    refine ⟨by rw [hp]; exact h1, fun y hy => ?_⟩
    rw [hp1] at hy; cases hy
  · have hg : (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cVertex ∨
        (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cEmove := by
      have h' := hcn ▸ hl
      simpa only [Finset.mem_insert, Finset.mem_singleton] using h'
    have hb := hg
    rw [g_fst] at hb
    have hc0 : colAt r s l ∈ ({cVertex, cEmove} : Finset Col) := by
      rcases ra_arc_src _ _ _ hb with h | h | h <;> rw [hcl] at h
      · rw [h]; decide
      · rw [h]; decide
      · exact absurd (show colAt r s l ∈ dodgeFam by rw [h]; decide) hnd
    obtain ⟨h1, -⟩ := hX6 l hc0
    refine ⟨by rw [hp]; exact h1, fun y hy => ?_⟩
    rw [hpn] at hy; cases hy
    rcases hg with hv | hv
    · rw [ra_stay_gtgt hσ _ _ _ (by rw [hv]; decide), hcf]; exact h1
    · have hbv : (bRule (flipX σ (cf l).1) (cf l).2 (flipO σ (gviewF cf l))).1 = cEmove := by
        rw [← g_fst]; exact hv
      have hcv : colAt r s l = cVertex := by rw [← hcl]; exact emove_src _ _ _ hbv
      rw [(hX2 l hcv a' cf hph σ hσ hv).2.1]; exact h1
  · have hc0 : colAt r s l ∈ ({cVertex, cEmove} : Finset Col) := hcc ▸ hl
    obtain ⟨h1, h2⟩ := hX6 l hc0
    have hy2 := h2 y hph0
    obtain ⟨τ, hτ0, hτ1, hco⟩ := seg_coord hon
    refine ⟨?_, fun y' hy' => ?_⟩
    · rw [hco 1]
      nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hτ1),
        mul_le_mul_of_nonneg_left hy2 hτ0]
    · rw [hp1] at hy'; cases hy'; exact hy2
  · have hc0 : colAt r s l ∈ ({cVertex, cEmove} : Finset Col) := hcc ▸ hl
    obtain ⟨-, h2⟩ := hX6 l hc0
    refine ⟨by rw [hp]; exact h2 y hph0, fun y' hy' => ?_⟩
    rw [hp1] at hy'; cases hy'

theorem k_x8 {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (c R e : ℝ) (hK : KCtx r a b t₀ s c R e) : X8 r a b t₀ (s + 1) c R := by
  have hK' := hK
  obtain ⟨⟨hs0, hHyp, -, -, -⟩, ⟨hB, -, -, -, -, -, hX8⟩, -, -⟩ := hK
  obtain ⟨⟨hw, -, hP0, -⟩, -, -⟩ := hHyp s hs0 le_rfl
  intro p q hpq hp hq l hl
  have hne : p ≠ q := pq_ne hw.1.1 hpq
  have hpf : colAt r s p ∈ pivFam := by
    rcases hpq with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h']
    · exact hP0.1
    · exact hP0.2.1
  have hq0 : colAt r s q = cExpansion := by
    rcases rstep inst r d hadm s q with ⟨-, hcc, -⟩ | ⟨-, -, -, hcc, -⟩ |
      ⟨he, a', cf, -, -, -, hcl, σ, -, hcn, -⟩ | ⟨-, -, -, -, -, hcc, -⟩ | ⟨-, -, -, -, hcc, -⟩
    · exact hcc ▸ hq
    · exact hcc ▸ hq
    · have hout : (gRule σ (cf q).1 (cf q).2 (gviewF cf q)).1 = cExpansion := hcn ▸ hq
      rw [g_fst] at hout
      rcases ra_exp_src _ _ _ hout with h | h <;> rw [hcl] at h
      · exact h
      · exfalso
        have hpc := (unch_of inst r d hadm s (Or.inr (Or.inl he)) p hne).2.1
        exact k_pf0 hK' p q hpq (hpc ▸ hp) (Or.inl h)
    · exact hcc ▸ hq
    · exact hcc ▸ hq
  have hp0 : colAt r s p = cPivot ∨ colAt r s p = cPrefree ∨ colAt r s p = cFree := by
    rcases rstep inst r d hadm s p with ⟨-, hcc, -⟩ | ⟨-, -, -, hcc, -⟩ |
      ⟨-, a', cf, -, -, -, hcl, σ, -, hcn, -⟩ | ⟨-, -, -, -, -, hcc, -⟩ | ⟨-, -, -, -, hcc, -⟩
    · exact hcc ▸ hp
    · exact hcc ▸ hp
    · have hout : (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).1 = cPivot ∨
          (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).1 = cPrefree ∨
          (gRule σ (cf p).1 (cf p).2 (gviewF cf p)).1 = cFree := hcn ▸ hp
      rw [g_fst] at hout
      have hsrc := ra_pf_src _ _ _ hout (by rw [hcl]; exact hpf)
      rw [hcl] at hsrc
      rcases hsrc with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        rcases no_back inst r d hadm a b t₀ s c R e hK' p q hpq h hp with h' | (h' | h') | h' <;>
          rw [hq0] at h' <;> exact absurd h' (by decide)
    · exact hcc ▸ hp
    · exact hcc ▸ hp
  have hVR := hX8 p q hpq hp0 hq0
  obtain ⟨hpos, h | ⟨h, -⟩⟩ := k_vsrc inst r d hadm a b t₀ s c R e hK' l hl
  · rw [hpos]; exact hVR l h
  · exfalso
    obtain ⟨ha, hb, -⟩ := hB.2.2.2.2.2.1 l h
    rcases hpq with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] at hp0
    · rw [ha] at hp0; rcases hp0 with h' | h' | h' <;> exact absurd h' (by decide)
    · rw [hb] at hp0; rcases hp0 with h' | h' | h' <;> exact absurd h' (by decide)

theorem exp_keep {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (c R e : ℝ) (hK : KCtx r a b t₀ s c R e) : AuxW r a b t₀ (s + 1) c R e := by
  have hB := hK.2.1.1
  exact ⟨⟨hB.1, hB.2.1, k_b1 inst r d hadm a b t₀ s c R e hK,
    k_b2 inst r d hadm a b t₀ s c R e hK, k_b3 inst r d hadm a b t₀ s c R e hK,
    k_b4 inst r d hadm a b t₀ s c R e hK, k_b5 inst r d hadm a b t₀ s c R e hK⟩,
    k_x1 inst r d hadm a b t₀ s c R e hK, k_x2 inst r d hadm a b t₀ s c R e hK,
    k_x3 inst r d hadm a b t₀ s c R e hK, k_x4 inst r d hadm a b t₀ s c R e hK,
    k_x6 inst r d hadm a b t₀ s c R e hK, k_x8 inst r d hadm a b t₀ s c R e hK⟩

theorem aux_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ s : ℕ)
    (hC : StepCtx r a b t₀ s) : Aux r a b t₀ (s + 1) := by
  refine ⟨g2_step inst r d hadm a b t₀ s hC, fun hx => ?_⟩
  by_cases hn : colAt r s a ∈ expFam ∨ colAt r s b ∈ expFam
  · obtain ⟨c, R, e, hW⟩ := (hC.2.2.2.2 s hC.1 le_rfl).2 hn
    exact ⟨c, R, e, exp_keep inst r d hadm a b t₀ s c R e ⟨hC, hW, hn, hx⟩⟩
  · exact exp_entry inst r d hadm a b t₀ s hC hn hx

/-- **#3797 piece**: the expansion clause `ExpPart` is kept by one step from a weak ready cut. -/
theorem arr_exp (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {x, y} (t + 1))
    (hpiv : PivPart r x y t₀ (t + 1))
    (hrest : RestPart r x y t₀ (t + 1))
    (hdodge : DodgePart r x y t₀ (t + 1)) :
    ExpPart r x y t₀ (t + 1) := by
  have _hk := hk
  have _hinj := hinj
  have _hfat := hfat
  have hHyp : ∀ u, t₀ ≤ u → u ≤ t → HypAt r x y t₀ u := fun u h1 h2 =>
    ⟨hH u h1 h2, hWin u h1 h2, hinv u (by omega)⟩
  have hNext : ∀ u, t₀ ≤ u → u ≤ t → NextAt r x y t₀ (u + 1) := by
    intro u h1 h2
    rcases Nat.lt_or_eq_of_le h2 with h | rfl
    · obtain ⟨-, hP, hR, hD, -⟩ := (hH (u + 1) (by omega) (by omega)).2
      exact ⟨hP, hR, hD, hinv (u + 1) (by omega)⟩
    · exact ⟨hpiv, hrest, hdodge, hinv (u + 1) le_rfl⟩
  have hEnt : ∀ u ≤ t, Entrants r {x, y} (u + 1) := fun u hu s hs => hent s (by omega)
  have hA : ∀ u, t₀ ≤ u → u ≤ t + 1 → ∀ v, t₀ ≤ v → v ≤ u → Aux r x y t₀ v := by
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
      · exact aux_step inst r d hadm x y t₀ u ⟨hu, fun w h1 h2 => hHyp w h1 (by omega),
          hNext u hu (by omega), hEnt u (by omega), ih (by omega)⟩
  intro hx
  obtain ⟨c, R, e, hW⟩ := (hA (t + 1) (by omega) le_rfl (t + 1) (by omega) le_rfl).2 hx
  exact ⟨c, R, e, hW.1⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrExp
