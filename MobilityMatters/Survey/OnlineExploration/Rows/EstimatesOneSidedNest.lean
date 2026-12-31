module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesOneSided
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesRowLengths

@[expose] public section

/-!
# Online exploration, variant `estimates`: ratio `2 - 1/10000` at `ϑ = 2` on rows with one-sided cuts, nested to any depth, of any length, at growth `9/5`

Hub task #7598 (continues #7595, `EstimatesOneSided`, and #7592, `EstimatesRowLengths`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  What is shown is that more families of graphs cannot prove it at `ϑ = 2`.

## Results

A cut is *one-sided* if, on one side at least, all its links are at one port (`MissKind.into`, `out`, `one`).

1. **Item (1) in full** (`oneSidedNest_tree`, `oneSidedNest_levels`): a box is a row of any number of boxes, or a single link; the inner cuts are one-sided, in any order; the cuts beside a row weigh at least `9/5` of its own cuts.  The boxes of a row may have different
   lengths, depths and weights.  `EstimatesGrowth.growthRule` has ratio at most `2 - 1/10000`.  Neither the constant nor the growth depends on a length or on the depth (`EstimatesOneSided.oneSided_levels` needed growth `11/2 (m + 1)` for lengths `≤ m`).
   `oneSidedNest_exists`: all lengths and all patterns occur side by side, at every depth.
2. **A small part of item (2)** (`OneSidedNest.old`, `oneSidedNest_open`): a part of such a row may also be a part of `EstimatesRowLengths` (full cuts, three links, pairs) whose round trips cost at most `β` times its closed offline tours.  This holds for rows of at least `50`
   cuts if two closed tours save at most `2/5` of a cut at each of their parts, and `rowLengthsGain o t (L i) (g i) ≥ 0` for each part.  The ratio is then at most `2 - 1/(1.5 · 10^11)`, by `fullCutsRule` (`oneSidedNest_mixed`).
3. **No family of these instances, or of those of `EstimatesRowLengths`, `EstimatesFullCuts` and `EstimatesOneSided`, proves row E2 at `ϑ = 2`** (`oneSidedNest_no_family`).  `OneSidedNestAll` contains all of them, but as a union: this is not the one common invariant that
   item (3) asks for.

**Not reached.**  Item (2): one-sided and other inner cuts in the *same* row, and open rows inside one-sided ones at growth `9/5`.  By hand: the round trip through an open row of `N` cuts is bounded by `N o` above twice the least links, and its closed offline tours by `N o` less what
two closed tours save at the parts.  At growth `9/5` a single link may save nearly `o`, and then the two bounds do not give a ratio below `2`.  One would need a robot that also makes two closed tours, one from each port, at a good ratio.  No instance of `oneSidedNest_open` is
constructed here.

## Why it works

*Articulation nodes.*  A one-sided cut has all its links at one port on one side.  Every walk passes that port, so a row whose inner cuts are one-sided is a chain of blocks with one common node each, and a block has at most one part and two cuts.

*The invariant is a ratio, not a number* (`OneSidedNestPart`).  `Y` and `C` are the offline bounds for walks and for closed tours; the robot walks for at most `β Y` and makes a round trip for at most `β C`.  In a chain of blocks `Y` and `C` both add up, offline and online
(`OneSidedNestGood.series`), so nothing is lost with the length.  A part that hangs at one port is passed by a closed tour, for which `β C` is just what is needed (`OneSidedNestGood.close`).  The only numbers kept are `Y + κ ≤ C ≤ Y + u` with `u ≤ 9 κ`, which add up too, and the loss
`g` of two closed tours, which does not grow.

*There and back* (`oneSidedNest_insert`).  A closed plan can be put into another plan at the first visit of a node, and the result is still online.  So a round trip through two blocks costs the sum of the two round trips.  `OneSidedRun.turn` went over each cut there and back and
passed parts twice; this was the reason for the growth there.

*One block.*  If two links lead from a node to a part with a door `p` (`OneSidedNestGood.fan`), the robot looks at the link `x` to `p`.  If `x + 2 u ≤ 199/100 o`, it enters at `p` and makes a round trip; otherwise it walks from the other port.  In the second case `x` or `κ ≥ u / 9` is
large enough to pay for the dearer link.  With two links on both sides (`OneSidedNestGood.both`) it enters over the cheaper link and walks.

*Offline* `closed_row` is not used: its state `more` lets a tour leave a hanging part at the wrong port for three least links, while `C - Y` may be far larger.  The passages are counted in each block instead (`oneSidedNest_use`, `oneSidedNest_half`).

## Program, not a Lean proof

Exact integers, minimax over all words of labelled cuts, links `o, 3/2 o, 2 o`, offline all states of `closedWalk` and `closedRound` with `C = D = κ`; the number is twice the offline cost minus the robot's cost, per cut.  One-sided inner cuts, `5` cuts, for `L = κ = o`;
`L = o, κ = 3/10 o`; `L = 23/20 o, κ = 3/10 o`; `L = o, κ = 0`: way through `0.60, 0.44, 0.38, 0.20` times `o` (the last is a total of `o` for each length tried), there and back `2.0, 1.68, 1.56, 1.2`.  Words with at least one full cut, `4` cuts: way through a total of `o` in all four cases
(worst: only full cuts, in the first three), there and back `1.75, 1.65, 1.61, 1.5` times `o` per cut.

## Status

| source | Lean | status |
|---|---|---|
| (none) a closed plan inside another plan, costs add up | `oneSidedNest_insert` | PROVED (hypotheses: two plans, the second closed at a node that the first one visits) |
| (none) the passages of a tour, split at one common node | `oneSidedNest_half`, `oneSidedNest_cost_union` | PROVED (hypotheses: `ClosedUse`; no passages between the pieces but at that node) |
| (none) two parts with one common node; a part that hangs at one port | `OneSidedNestGood.series`, `OneSidedNestGood.close` | PROVED (hypotheses: `OneSidedNestGood` with the same `g`, no other links between the parts) |
| (none) a node with links to both ports of a part, and a second one | `OneSidedNestGood.fan`, `OneSidedNestGood.both` | PROVED (hypotheses: `OneSidedNestGood` with `g ≤ 5/4 o`, links in `[o, 201/100 o]`, `199/100 ≤ β ≤ 2`, new loss `≥ 201/100 o`) |
| (none) a row with one-sided inner cuts is a part, for any length | `OneSidedNestLayout.good` | PROVED (hypotheses: `OneSidedNestLayout`, the parts are `OneSidedNestGood` with `g = 5/4 H i`, `199/100 ≤ β ≤ 2`) |
| (none) nested rows; ratio at most `2 - 1/10000` | `OneSidedNest.good`, `oneSidedNest_nested` | PROVED (hypothesis: `OneSidedNest`, or an instance that is `OneSidedNestNested growthRatio`) |
| (none) item (1): trees of rows, and levels, at growth `9/5` | `oneSidedNest_box`, `oneSidedNest_tree`, `oneSidedNest_levels` | PROVED (hypotheses: `OneSidedNestTree`; or `o 0 ≥ 9/5`, `o (n + 1) ≥ 9/5 o n`, `OneSidedNestLevels`; lower ends in `[o, 1001/1000 o]`, upper ends twice the lower ones) |
| (none) item (1): the instances exist | `oneSidedNest_exists` | PROVED (hypotheses: the growth as above, `M ≥ 1`, all lengths `≥ 1`, `OneSidedNestPattern` for every row) |
| (none) item (2), a part: rows of `EstimatesRowLengths` as parts; ratio at most `2 - 1/(1.5 · 10^11)` | `oneSidedNest_old`, `oneSidedNest_mixed` | PROVED (CONDITIONAL: `L ≤ β κ` for each such part) |
| (none) item (2), a part: open rows that fulfil this condition | `oneSidedNest_open` | PROVED (hypotheses: `ThreeLayout`, parts `RowLengthsNest`, `t ≤ 201/100 o`, `N ≥ 50`, `-d ≤ κ i` with `0 ≤ d ≤ 2/5 o`, `rowLengthsGain ≥ 0`, `fullCutsRatio ≤ β`) |
| (none) no family of these instances proves row E2 at `ϑ = 2` | `oneSidedNest_all`, `oneSidedNest_no_family` | PROVED (no hypothesis but the lower bound itself) |
| (none) item (2) in full: all six kinds in one row, any depth, growth `9/5`; item (3): one invariant for all | none | NOT STATED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesOneSidedNest

open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesModes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesChords
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLooks
open MobilityMatters.Survey.OnlineExploration.EstimatesGames
open MobilityMatters.Survey.OnlineExploration.EstimatesNested
open MobilityMatters.Survey.OnlineExploration.EstimatesGrowth
open MobilityMatters.Survey.OnlineExploration.EstimatesFirstLinks
open MobilityMatters.Survey.OnlineExploration.EstimatesMixedCuts
open MobilityMatters.Survey.OnlineExploration.EstimatesMiddleParts
open MobilityMatters.Survey.OnlineExploration.EstimatesMissingLinks
open MobilityMatters.Survey.OnlineExploration.EstimatesThreeRow
open MobilityMatters.Survey.OnlineExploration.EstimatesClosedTours
open MobilityMatters.Survey.OnlineExploration.EstimatesPortPlans
open MobilityMatters.Survey.OnlineExploration.EstimatesFullCuts
open MobilityMatters.Survey.OnlineExploration.EstimatesRowLengths
open MobilityMatters.Survey.OnlineExploration.EstimatesOneSided

/-! ## A closed plan inside another plan -/

section Insert

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {Kn : (Sym2 V → ℝ) → Prop} {a b c h : V} {U U₁ U₂ : Finset V} {C C₁ C₂ : (Sym2 V → ℝ) → ℝ}

/-- The walk `l` with the closed walk `T` put in at the first visit of `h`. -/
def oneSidedNestIns [DecidableEq V] (h : V) (T : List V) : List V → List V
  | [] => []
  | x :: l => if x = h then T.dropLast ++ x :: l else x :: oneSidedNestIns h T l

theorem oneSidedNest_ins_eq [DecidableEq V] {T : List V} : ∀ {A : List V} (X : List V), h ∉ A → oneSidedNestIns h T (A ++ h :: X) = A ++ (T.dropLast ++ h :: X)
  | [], X, _ => by simp [oneSidedNestIns]
  | x :: A, X, hA => by
    rw [List.mem_cons, not_or] at hA
    simp only [List.cons_append, oneSidedNestIns, ite_eq_right (Ne.symm hA.1), oneSidedNest_ins_eq X hA.2]

theorem oneSidedNest_ins_prefix [DecidableEq V] {T : List V} : ∀ {q l : List V}, q <+: l → h ∉ q → q <+: oneSidedNestIns h T l
  | [], _, _, _ => List.nil_prefix
  | x :: q, l, hq, hn => by
    obtain ⟨r, rfl⟩ := hq
    rw [List.mem_cons, not_or] at hn
    simp only [List.cons_append, oneSidedNestIns, ite_eq_right (Ne.symm hn.1)]
    exact (List.prefix_cons_inj x).2 (oneSidedNest_ins_prefix (List.prefix_append q r) hn.2)

/-- **A closed plan put into another plan** at the first visit of the node `h`: still an online plan, and the costs add up.  So there and back through two parts with the common node `h` costs the sum of the two round trips. -/
theorem oneSidedNest_insert (P : GrowthPlan G B Kn a b U₁ C₁) (Q : GrowthPlan G B Kn h h U₂ C₂) (hh : h ∈ U₁) (hU : ∀ v ∈ U, v ∈ U₁ ∨ v ∈ U₂) (hC : ∀ w, Kn w → C₁ w + C₂ w ≤ C w) :
    GrowthPlan G B Kn a b U C := by
  classical
  obtain ⟨W, w1, w2⟩ := P
  obtain ⟨T, t1, t2⟩ := Q
  have tl : ∀ w, T w = (T w).dropLast ++ [h] := fun w => by
    obtain ⟨A, hA⟩ := List.getLast?_eq_some_iff.1 (t2 w).1.last
    rw [hA]; simp
  have split : ∀ {q : List V}, h ∈ q → ∃ A X, q = A ++ h :: X ∧ h ∉ A := fun hq => List.eq_append_cons_of_mem hq
  have ins : ∀ {A : List V} (w) (X : List V), h ∉ A → oneSidedNestIns h (T w) (A ++ h :: X) = A ++ (T w ++ X) := fun w X hA => by
    rw [oneSidedNest_ins_eq X hA]; conv_rhs => rw [tl w]
    simp
  refine ⟨fun w => oneSidedNestIns h (T w) (W w), ?_, fun w => ?_⟩
  · -- the plan is online
    have key : ∀ w w' q, h ∈ q → q <+: W w → q <+: W w' → T w ≠ T w' → ∃ p e, p <+: oneSidedNestIns h (T w) (W w) ∧ p <+: oneSidedNestIns h (T w') (W w') ∧ (∃ x ∈ p, x ∈ e) ∧ w e ≠ w' e := by
      intro w w' q hq h1 h2 hT
      obtain ⟨A, X, rfl, hA⟩ := split hq
      obtain ⟨r, h1⟩ := h1
      obtain ⟨r', h2⟩ := h2
      obtain ⟨p, e, e1, e2, ⟨x, hx, hxe⟩, e3⟩ := (t1 w w').resolve_left hT
      have f1 : oneSidedNestIns h (T w) (W w) = A ++ (T w ++ (X ++ r)) := by rw [← h1, ← ins w _ hA]; simp
      have f2 : oneSidedNestIns h (T w') (W w') = A ++ (T w' ++ (X ++ r')) := by rw [← h2, ← ins w' _ hA]; simp
      refine ⟨A ++ p, e, ?_, ?_, ⟨x, List.mem_append_right _ hx, hxe⟩, e3⟩
      · rw [f1]; exact (List.prefix_append_right_inj _).2 (e1.trans (List.prefix_append _ _))
      · rw [f2]; exact (List.prefix_append_right_inj _).2 (e2.trans (List.prefix_append _ _))
    intro w w'
    by_cases hT : T w = T w'
    · rcases w1 w w' with e | ⟨q, e, h1, h2, ⟨x, hx, hxe⟩, h3⟩
      · left; simp only [hT, e]
      · right
        by_cases hq : h ∈ q
        · obtain ⟨A, X, rfl, hA⟩ := split hq
          obtain ⟨r, h1⟩ := h1
          obtain ⟨r', h2⟩ := h2
          have f1 : oneSidedNestIns h (T w) (W w) = A ++ (T w ++ X) ++ r := by rw [← h1, show A ++ h :: X ++ r = A ++ h :: (X ++ r) by simp, ins w _ hA]; simp
          have f2 : oneSidedNestIns h (T w') (W w') = A ++ (T w ++ X) ++ r' := by rw [← h2, show A ++ h :: X ++ r' = A ++ h :: (X ++ r') by simp, ins w' _ hA, hT]; simp
          refine ⟨A ++ (T w ++ X), e, ⟨r, f1.symm⟩, ⟨r', f2.symm⟩, ⟨x, ?_, hxe⟩, h3⟩
          have ht : h ∈ T w := List.mem_of_getLast? (t2 w).1.last
          simp only [List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with hx | rfl | hx
          exacts [Or.inl hx, Or.inr (Or.inl ht), Or.inr (Or.inr hx)]
        · exact ⟨q, e, oneSidedNest_ins_prefix h1 hq, oneSidedNest_ins_prefix h2 hq, ⟨x, hx, hxe⟩, h3⟩
    · right
      rcases w1 w w' with e | ⟨q, e, h1, h2, ⟨x, hx, hxe⟩, h3⟩
      · exact key w w' (W w) ((w2 w).2.1 h hh) List.prefix_rfl (e ▸ List.prefix_rfl) hT
      · by_cases hq : h ∈ q
        · exact key w w' q hq h1 h2 hT
        · exact ⟨q, e, oneSidedNest_ins_prefix h1 hq, oneSidedNest_ins_prefix h2 hq, ⟨x, hx, hxe⟩, h3⟩
  · obtain ⟨A, X, e, hA⟩ := split ((w2 w).2.1 h hh)
    have hW := (w2 w).1
    have hWc := (w2 w).2.2
    have hWU := (w2 w).2.1
    rw [e] at hW hWc hWU
    have c := (modes_chain_mid A X h).1 hW.chain
    have l1 : LooksWay G B a h (A ++ [h]) := ⟨by rw [← hW.head]; exact modes_head_mid A [] X h, by simp, c.1, fun v hv => hW.sub v (by simp only [List.mem_append, List.mem_cons] at hv ⊢; tauto)⟩
    have l2 : LooksWay G B h b (h :: X) := ⟨rfl, by rw [← hW.last, modes_last_mid], c.2, fun v hv => hW.sub v (List.mem_append_right _ hv)⟩
    have l3 := (t2 w).1.glue l2
    have l4 := l1.glue l3
    have e' : oneSidedNestIns h (T w) (W w) = (A ++ [h]).dropLast ++ ((T w).dropLast ++ h :: X) := by rw [e, oneSidedNest_ins_eq X hA]; simp
    refine ⟨by beta_reduce; rw [e']; exact l4, fun v hv => ?_, fun hw => ?_⟩
    · beta_reduce; rw [e', looks_glue_mem l1.last l3.head, looks_glue_mem (t2 w).1.last l2.head]
      rcases hU v hv with hv | hv
      · have := hWU v hv
        simp only [List.mem_append, List.mem_cons] at this ⊢; tauto
      · exact Or.inr (Or.inl ((t2 w).2.1 v hv))
    · beta_reduce; rw [e', looks_glue_weight w l1.last l3.head, looks_glue_weight w (t2 w).1.last l2.head]
      have := hWc hw
      rw [modes_append_weight] at this
      linarith [(t2 w).2.2 hw, hC w hw]

/-- Two plans one after the other. -/
theorem oneSidedNest_then (P : GrowthPlan G B Kn a b U₁ C₁) (Q : GrowthPlan G B Kn b c U₂ C₂) (hU : ∀ v ∈ U, v ∈ U₁ ∨ v ∈ U₂) (hC : ∀ w, Kn w → C₁ w + C₂ w ≤ C w) : GrowthPlan G B Kn a c U C :=
  P.seq (fun _ => Q.mono (fun _ h => h.1) subset_rfl fun w hw => by linarith [hC w hw.1]) hU

/-- Over one link. -/
theorem oneSidedNest_cross [DecidableEq V] (hab : BranchLink G B a b) : GrowthPlan G B Kn a b {a, b} fun w => w s(a, b) :=
  (growth_stay (Kn := Kn) (U := {a}) (C := fun _ => 0) hab.2.1 (by simp) fun _ _ => le_rfl).seq (U₂ := {b})
    (fun _ => growth_cross hab fun _ => growth_stay hab.2.2 (by simp) fun w _ => by simp) fun v hv => by simpa using hv

end Insert

/-! ## Offline: what the passages leave in a piece of a part -/

section Offline

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S T R : Finset V} {p q a b c h : V} {μ : Sym2 V → ℕ} {w : Sym2 V → ℝ}

omit [DecidableEq V] in
theorem oneSidedNest_deg (hT : T ⊆ R) {v : V} (h : ∀ y ∈ R, y ∉ T → μ s(v, y) = 0) : closedDeg R μ v = closedDeg T μ v :=
  (Finset.sum_subset hT h).symm

/-- **What is left in a piece `T`** whose ports `p`, `q` are the only nodes with links to the rest, and which holds no other port of `R`. -/
theorem oneSidedNest_use (U : ClosedUse G R a b μ) (hT : T ⊆ R) (ho : ∀ x ∈ T, x ≠ p → x ≠ q → ∀ y ∈ R, y ∉ T → μ s(x, y) = 0) (ha : a ∈ T → a = p ∨ a = q) (hb : b ∈ T → b = p ∨ b = q) :
    ClosedUse G T p q μ := by
  refine ⟨fun x hx y hy => U.link x (hT hx) y (hT hy), fun v hv h1 h2 => ?_, fun W hW hne hO => ?_⟩
  · rw [← oneSidedNest_deg hT (ho v hv h1 h2)]
    exact U.even v (hT hv) (fun e => (ha (e ▸ hv)).elim (fun h => h1 (e.trans h)) fun h => h2 (e.trans h)) fun e => (hb (e ▸ hv)).elim (fun h => h1 (e.trans h)) fun h => h2 (e.trans h)
  · by_contra hn
    rw [not_or] at hn
    have : ClosedOff μ R W := fun x hx y hy hyn => by
      by_cases hyT : y ∈ T
      · exact hO x hx y hyT hyn
      · exact ho x (hW hx) (fun e => hn.1 (e ▸ hx)) (fun e => hn.2 (e ▸ hx)) y hy hyT
    rcases U.cov W (hW.trans hT) hne this with h | h
    · rcases ha (hW h) with e | e
      exacts [hn.1 (e ▸ h), hn.2 (e ▸ h)]
    · rcases hb (hW h) with e | e
      exacts [hn.1 (e ▸ h), hn.2 (e ▸ h)]

theorem oneSidedNest_join_swap (J : ClosedJoin S p q μ) (hp : p ∈ S) : ClosedJoin S q p μ := fun U hU hO hq => by
  by_contra hn
  exact (Finset.mem_sdiff.1 (J _ Finset.sdiff_subset hO.compl (Finset.mem_sdiff.2 ⟨hp, hn⟩))).2 hq

omit [DecidableEq V] in
theorem oneSidedNest_use_swap (U : ClosedUse G S p q μ) : ClosedUse G S q p μ := ⟨U.link, fun v hv h1 h2 => U.even v hv h2 h1, fun W hW hne hO => (U.cov W hW hne hO).symm⟩

theorem oneSidedNest_ports (U : ClosedUse G S p q μ) (hp : p ∈ S) (hq : q ∈ S) : Even (closedDeg S μ p) ↔ Even (closedDeg S μ q) := by
  by_cases e : p = q
  · rw [e]
  · exact U.ports hp hq e

omit [DecidableEq V] in
theorem oneSidedNest_loop (U : ClosedUse G S p q μ) {x : V} (hx : x ∈ S) : μ s(x, x) = 0 := by_contra fun c => G.loopless.irrefl x (U.link x hx x hx c)

/-- The weight of the passages, with one more node. -/
theorem oneSidedNest_cost_insert (hc : c ∉ S) (h0 : μ s(c, c) = 0) : closedCost (insert c S) μ w = closedCost S μ w + ∑ y ∈ S, (μ s(c, y) : ℝ) * w s(c, y) := by
  unfold closedCost
  rw [Finset.sum_insert hc, Finset.sum_insert hc]
  simp only [Finset.sum_insert hc, Finset.sum_add_distrib, h0, Nat.cast_zero, zero_mul, zero_add]
  rw [Finset.sum_congr rfl fun y (_ : y ∈ S) => show (μ s(y, c) : ℝ) * w s(y, c) = (μ s(c, y) : ℝ) * w s(c, y) by rw [Sym2.eq_swap]]
  ring

theorem oneSidedNest_sum_ports {M : Type} [AddCommMonoid M] {f : V → M} (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) (h0 : ∀ y ∈ S, y ≠ p → y ≠ q → f y = 0) : ∑ y ∈ S, f y = f p + f q := by
  rw [← Finset.sum_pair hne]
  refine (Finset.sum_subset (fun y hy => ?_) fun y hy hn => ?_).symm
  · rcases Finset.mem_insert.1 hy with rfl | hy
    exacts [hp, Finset.mem_singleton.1 hy ▸ hq]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact h0 y hy hn.1 hn.2

/-- **The weight of the passages of two pieces with one common node.** -/
theorem oneSidedNest_cost_union (hS : h ∈ S) (hT : h ∈ T) (hi : ∀ v ∈ S, v ∈ T → v = h) (h0 : μ s(h, h) = 0) (ho : ∀ x ∈ S, ∀ y ∈ T, x ≠ h → y ≠ h → μ s(x, y) = 0) :
    closedCost (S ∪ T) μ w = closedCost S μ w + closedCost T μ w := by
  obtain ⟨T', hT', rfl⟩ : ∃ T', h ∉ T' ∧ T = insert h T' := ⟨T.erase h, by simp, (Finset.insert_erase hT).symm⟩
  have hd : Disjoint S T' := Finset.disjoint_left.2 fun v h1 h2 => hT' (hi v h1 (Finset.mem_insert_of_mem h2) ▸ h2)
  have e : S ∪ insert h T' = S ∪ T' := by rw [Finset.union_insert, Finset.insert_eq_self.2 (Finset.mem_union_left _ hS)]
  rw [e, oneSidedNest_cost_insert hT' h0]
  unfold closedCost
  rw [Finset.sum_union hd]
  simp only [Finset.sum_union hd, Finset.sum_add_distrib]
  have e1 : ∑ x ∈ S, ∑ y ∈ T', (μ s(x, y) : ℝ) * w s(x, y) = ∑ y ∈ T', (μ s(h, y) : ℝ) * w s(h, y) :=
    Finset.sum_eq_single_of_mem h hS fun x hx hne => Finset.sum_eq_zero fun y hy => by rw [ho x hx y (Finset.mem_insert_of_mem hy) hne fun e => hT' (e ▸ hy)]; simp
  have e2 : ∑ x ∈ T', ∑ y ∈ S, (μ s(x, y) : ℝ) * w s(x, y) = ∑ y ∈ T', (μ s(h, y) : ℝ) * w s(h, y) := by
    rw [Finset.sum_comm, ← e1]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [Sym2.eq_swap]
  rw [e1, e2]; ring

end Offline
/-! ## Parts whose walks and closed tours both have a ratio below `2` -/

section Parts

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {β : ℝ} {S T B R : Finset V} {p q a b c e h v : V} {κ u g g' o H : ℝ} {Y C : (Sym2 V → ℝ) → ℝ}
  {μ : Sym2 V → ℕ} {w : Sym2 V → ℝ}

/-- **A part**, online and offline.  `Y` bounds the offline walks from port to port and `C` the closed offline tours; the robot walks through for at most `β Y`, and makes a round trip for at most `β C`.  Two closed tours, one from each port, cost at
least `Y - g`; and `C` lies between `Y + κ` and `Y + u`, where `u ≤ 9 κ`.  No number counts the parts inside. -/
structure OneSidedNestPart (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (β : ℝ) (S : Finset V) (p q : V) (κ u g : ℝ) (Y C : (Sym2 V → ℝ) → ℝ) : Prop where
  thru : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) p q S fun w => β * Y w
  back : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) q p S fun w => β * Y w
  loop : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) p p S fun w => β * C w
  pool : ∀ B, S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) q q S fun w => β * C w
  off : ClosedPart G lo hi S p q Y C fun w => Y w - g
  gap : ∀ w, GrowthOk G S lo hi w → Y w + κ ≤ C w ∧ C w ≤ Y w + u
  num : 0 ≤ κ ∧ u ≤ 9 * κ ∧ 0 ≤ g

/-- A part whose two closed tours cost at least `Y - g`, whatever its other numbers are. -/
def OneSidedNestGood (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (β : ℝ) (S : Finset V) (p q : V) (g : ℝ) : Prop := ∃ κ u Y C, OneSidedNestPart G lo hi β S p q κ u g Y C

omit [DecidableEq V] in
theorem oneSidedNest_ok (h : S ⊆ B) (hw : GrowthOk G B lo hi w) : GrowthOk G S lo hi w := fun x y hxy => hw x y ⟨hxy.1, h hxy.2.1, h hxy.2.2⟩

omit [DecidableEq V] in
/-- What a part costs offline, from the passages: at least `Y` if they join the ports or are odd at a port, at least `C` if they join the ports and are even there. -/
theorem OneSidedNestPart.low (P : OneSidedNestPart G lo hi β S p q κ u g Y C) (hw : GrowthOk G S lo hi w) (U : ClosedUse G S p q μ) :
    (ClosedJoin S p q μ → Y w ≤ closedCost S μ w) ∧ (Odd (closedDeg S μ p) → Y w ≤ closedCost S μ w) ∧ (ClosedJoin S p q μ → Even (closedDeg S μ p) → C w ≤ closedCost S μ w) ∧
      Y w - g ≤ closedCost S μ w := by
  have o := P.off.walk w hw μ U
  have h1 := (P.gap w hw).1
  have h2 := P.num
  refine ⟨fun J => ?_, o, fun J E => P.off.round w hw μ U E J, ?_⟩
  · rcases Nat.even_or_odd (closedDeg S μ p) with E | O
    · linarith [P.off.round w hw μ U E J]
    · exact o O
  · rcases Nat.even_or_odd (closedDeg S μ p) with E | O
    · exact P.off.split w hw μ U E
    · linarith [o O]

omit [DecidableEq V] in
theorem OneSidedNestGood.mem (P : OneSidedNestGood G lo hi β S p q g) : p ∈ S ∧ q ∈ S := by
  obtain ⟨κ, u, Y, C, P⟩ := P
  exact ⟨P.off.memp, P.off.memq⟩

omit [DecidableEq V] in
theorem OneSidedNestGood.mono (P : OneSidedNestGood G lo hi β S p q g) (h : g ≤ g') : OneSidedNestGood G lo hi β S p q g' := by
  obtain ⟨κ, u, Y, C, P⟩ := P
  have F := P.off
  exact ⟨κ, u, Y, C, P.thru, P.back, P.loop, P.pool, ⟨F.memp, F.memq, F.walk, F.round, fun w hw μ U E => by linarith [F.split w hw μ U E]⟩, P.gap, P.num.1, P.num.2.1, P.num.2.2.trans h⟩

/-- The part read from the other end. -/
theorem OneSidedNestGood.flip (P : OneSidedNestGood G lo hi β S p q g) : OneSidedNestGood G lo hi β S q p g := by
  obtain ⟨κ, u, Y, C, P⟩ := P
  have F := P.off
  have ev : ∀ {μ}, ClosedUse G S q p μ → (Even (closedDeg S μ p) ↔ Even (closedDeg S μ q)) := fun U => oneSidedNest_ports (oneSidedNest_use_swap U) F.memp F.memq
  refine ⟨κ, u, Y, C, P.back, P.thru, P.pool, P.loop, ⟨F.memq, F.memp, fun w hw μ U E => F.walk w hw μ (oneSidedNest_use_swap U) ?_, fun w hw μ U E J => F.round w hw μ (oneSidedNest_use_swap U) ((ev U).2 E) (oneSidedNest_join_swap J F.memq),
    fun w hw μ U E => F.split w hw μ (oneSidedNest_use_swap U) ((ev U).2 E)⟩, P.gap, P.num⟩
  rw [← Nat.not_even_iff_odd] at E ⊢
  exact fun h => E ((ev U).1 h)

/-- **A part that hangs at one port**: the robot enters and leaves at `p`. -/
theorem OneSidedNestGood.close (P : OneSidedNestGood G lo hi β S p q g) : OneSidedNestGood G lo hi β S p p g := by
  obtain ⟨κ, u, Y, C, P⟩ := P
  have F := P.off
  have key : ∀ w, GrowthOk G S lo hi w → ∀ μ, ClosedUse G S p p μ → C w ≤ closedCost S μ w := fun w hw μ U => by
    refine F.round w hw μ ⟨U.link, fun v hv h1 _ => U.even v hv h1 h1, fun W hW hne hO => Or.inl ((U.cov W hW hne hO).elim id id)⟩ (U.port F.memp) fun W hW hO hp => ?_
    by_contra hn
    exact (Finset.mem_sdiff.1 ((U.cov _ Finset.sdiff_subset ⟨q, Finset.mem_sdiff.2 ⟨F.memq, hn⟩⟩ hO.compl).elim id id)).2 hp
  exact ⟨0, 0, C, C, P.loop, P.loop, P.loop, P.loop, ⟨F.memp, F.memp, fun w hw μ U _ => key w hw μ U, fun w hw μ U _ _ => key w hw μ U, fun w hw μ U _ => by linarith [key w hw μ U, P.num.2.2]⟩,
    fun w _ => by constructor <;> linarith, le_rfl, by norm_num, P.num.2.2⟩

omit [DecidableEq V] in
/-- A single node. -/
theorem oneSidedNest_node (v : V) (hg : 0 ≤ g) : OneSidedNestGood G lo hi β {v} v v g := by
  have st : ∀ B, {v} ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) v v {v} fun _ => β * 0 := fun B hB => growth_stay (hB (Finset.mem_singleton_self v)) (by simp) fun _ _ => by simp
  have F := closed_node (G := G) (lo := lo) (hi := hi) v
  exact ⟨0, 0, fun _ => 0, fun _ => 0, st, st, st, st, ⟨F.memp, F.memq, F.walk, F.round, fun w hw μ U E => by linarith [F.split w hw μ U E]⟩, fun _ _ => by constructor <;> norm_num, le_rfl, by norm_num, hg⟩

/-- A single link. -/
theorem oneSidedNest_link (hab : G.Adj a b) (o0 : 0 < o) (h1 : o ≤ lo s(a, b)) (h2 : hi s(a, b) ≤ 201 / 100 * o) (hg : 201 / 100 * o ≤ g) (β1 : 199 / 100 ≤ β) : OneSidedNestGood G lo hi β {a, b} a b g := by
  have ma : a ∈ ({a, b} : Finset V) := by simp
  have mb : b ∈ ({a, b} : Finset V) := by simp
  have lim : ∀ {B}, {a, b} ⊆ B → ∀ {w}, GrowthOk G B lo hi w → o ≤ w s(a, b) ∧ w s(a, b) ≤ 201 / 100 * o := fun hB w hw => by
    have := hw a b ⟨hab, hB ma, hB mb⟩; exact ⟨h1.trans this.1, this.2.trans h2⟩
  have cost : ∀ {μ}, ClosedUse G {a, b} a b μ → closedCost {a, b} μ = (fun w => (μ s(a, b) : ℝ) * w s(a, b)) ∧ closedDeg {a, b} μ a = μ s(a, b) := fun {μ} U => by
    have e1 := oneSidedNest_loop U ma
    have e2 := oneSidedNest_loop U mb
    refine ⟨funext fun w => ?_, ?_⟩
    · unfold closedCost
      rw [Finset.sum_pair hab.ne, Finset.sum_pair hab.ne, Finset.sum_pair hab.ne, e1, e2, Sym2.eq_swap (a := b)]
      push_cast; ring
    · unfold closedDeg
      rw [Finset.sum_pair hab.ne, e1, zero_add]
  have go : ∀ B, {a, b} ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) a b {a, b} fun w => w s(a, b) := fun B hB => oneSidedNest_cross ⟨hab, hB ma, hB mb⟩
  have ho : ∀ B, {a, b} ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) b a {a, b} fun w => w s(a, b) := fun B hB => by
    have := oneSidedNest_cross (Kn := GrowthOk G B lo hi) (looks_symm (⟨hab, hB ma, hB mb⟩ : BranchLink G B a b))
    rwa [Finset.pair_comm, Sym2.eq_swap] at this
  refine ⟨o, 201 / 100 * o, fun w => w s(a, b), fun w => 2 * w s(a, b), fun B hB => (go B hB).mono (fun _ h => h) subset_rfl fun w hw => ?_, fun B hB => (ho B hB).mono (fun _ h => h) subset_rfl fun w hw => ?_,
    fun B hB => oneSidedNest_then (go B hB) (ho B hB) (fun _ h => Or.inl h) fun w hw => ?_, fun B hB => oneSidedNest_then (ho B hB) (go B hB) (fun _ h => Or.inl h) fun w hw => ?_,
    ⟨ma, mb, fun w hw μ U E => ?_, fun w hw μ U E J => ?_, fun w hw μ U E => ?_⟩, fun w hw => ?_, o0.le, by linarith, by linarith⟩
  · nlinarith [(lim hB hw).1]
  · nlinarith [(lim hB hw).1]
  · nlinarith [(lim hB hw).1]
  · nlinarith [(lim hB hw).1]
  · obtain ⟨e1, e2⟩ := cost U
    rw [e2] at E
    have : (1 : ℝ) ≤ μ s(a, b) := by exact_mod_cast E.pos
    rw [e1]; nlinarith [(lim subset_rfl hw).1]
  · obtain ⟨e1, e2⟩ := cost U
    rw [e2] at E
    have h0 : μ s(a, b) ≠ 0 := fun h0 => by
      have := J {a} (by simp) (fun x hx y hy hn => by
        rw [Finset.mem_singleton] at hx hn
        subst hx
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact absurd rfl hn
        · rw [Finset.mem_singleton.1 hy]; exact h0) (Finset.mem_singleton_self a)
      exact hab.ne (Finset.mem_singleton.1 this).symm
    have : (2 : ℝ) ≤ μ s(a, b) := by
      obtain ⟨k, hk⟩ := E
      exact_mod_cast (by omega : 2 ≤ μ s(a, b))
    rw [e1]; nlinarith [(lim subset_rfl hw).1]
  · obtain ⟨e1, -⟩ := cost U
    rw [e1]
    have := lim subset_rfl hw
    have : 0 ≤ (μ s(a, b) : ℝ) * w s(a, b) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    beta_reduce; linarith
  · have := lim subset_rfl hw
    constructor <;> linarith

/-! ### Two parts with one common node -/

/-- What is closed in one piece and leaves out the common node is closed in both. -/
theorem oneSidedNest_lift (hO : ∀ x ∈ S, ∀ y ∈ T, x ≠ h → y ≠ h → μ s(x, y) = 0) (hhS : h ∈ S) (hW : R ⊆ S) (hc : ClosedOff μ S R) (hn : h ∉ R) : ClosedOff μ (S ∪ T) R := fun x hx y hy hyn => by
  by_cases hyS : y ∈ S
  · exact hc x hx y hyS hyn
  · exact hO x (hW hx) y ((Finset.mem_union.1 hy).resolve_left hyS) (fun e => hn (e ▸ hx)) fun e => hyS (e ▸ hhS)

theorem oneSidedNest_half (hhS : h ∈ S) (haS : a ∈ S) (hbT : b ∈ T) (hi : ∀ v ∈ S, v ∈ T → v = h) (hO : ∀ x ∈ S, ∀ y ∈ T, x ≠ h → y ≠ h → μ s(x, y) = 0) (U : ClosedUse G (S ∪ T) a b μ) :
    ClosedUse G S a h μ ∧ (ClosedJoin (S ∪ T) a b μ → ClosedJoin S a h μ) ∧ (Even (closedDeg (S ∪ T) μ a) → Even (closedDeg S μ a)) := by
  have far : ∀ x ∈ S, x ≠ h → ∀ y ∈ S ∪ T, y ∉ S → μ s(x, y) = 0 := fun x hx hne y hy hyn => hO x hx y ((Finset.mem_union.1 hy).resolve_left hyn) hne fun e => hyn (e ▸ hhS)
  have U1 : ClosedUse G S a h μ := oneSidedNest_use U Finset.subset_union_left (fun x hx _ h2 => far x hx h2) (fun _ => Or.inl rfl) fun hb => Or.inr (hi b hb hbT)
  refine ⟨U1, fun J W hW hc ha => ?_, fun E => ?_⟩
  · by_contra hn
    have := J W (hW.trans Finset.subset_union_left) (oneSidedNest_lift hO hhS hW hc hn) ha
    exact hn (hi b (hW this) hbT ▸ this)
  · by_cases e : a = h
    · subst e; exact U1.port haS
    · rwa [oneSidedNest_deg Finset.subset_union_left (far a haS e)] at E

/-- **Two parts one after the other**, with one common node `h` and no other links between them: the costs of walks add up, and so do those of closed tours, offline and online.  The loss `g` of two closed tours does not grow. -/
theorem OneSidedNestGood.series (P : OneSidedNestGood G lo hi β S a h g) (Q : OneSidedNestGood G lo hi β T h b g) (hi' : ∀ v ∈ S, v ∈ T → v = h) (ho : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y → x = h ∨ y = h) :
    OneSidedNestGood G lo hi β (S ∪ T) a b g := by
  obtain ⟨κ₁, u₁, Y₁, C₁, P⟩ := P
  obtain ⟨κ₂, u₂, Y₂, C₂, Q⟩ := Q
  have s1 : S ⊆ S ∪ T := Finset.subset_union_left
  have s2 : T ⊆ S ∪ T := Finset.subset_union_right
  have cov : ∀ v ∈ S ∪ T, v ∈ S ∨ v ∈ T := fun v => Finset.mem_union.1
  have cov' : ∀ v ∈ S ∪ T, v ∈ T ∨ v ∈ S := fun v hv => (cov v hv).symm
  have i2 : ∀ v ∈ T, v ∈ S → v = h := fun v h1 h2 => hi' v h2 h1
  have key : ∀ {w μ}, GrowthOk G (S ∪ T) lo hi w → ClosedUse G (S ∪ T) a b μ → closedCost (S ∪ T) μ w = closedCost S μ w + closedCost T μ w ∧ GrowthOk G S lo hi w ∧ GrowthOk G T lo hi w ∧
      (ClosedUse G S a h μ ∧ (ClosedJoin (S ∪ T) a b μ → ClosedJoin S a h μ) ∧ (Even (closedDeg (S ∪ T) μ a) → Even (closedDeg S μ a))) ∧
      (ClosedUse G T h b μ ∧ (ClosedJoin (S ∪ T) a b μ → ClosedJoin T h b μ) ∧ (Even (closedDeg (S ∪ T) μ a) → Even (closedDeg T μ h))) ∧
      (ClosedJoin S a h μ ∨ ClosedJoin T h b μ) := fun {w μ} hw U => by
    have hO : ∀ x ∈ S, ∀ y ∈ T, x ≠ h → y ≠ h → μ s(x, y) = 0 := fun x hx y hy h1 h2 => by_contra fun c => (ho x hx y hy (U.link x (s1 hx) y (s2 hy) c)).elim h1 h2
    have hO' : ∀ x ∈ T, ∀ y ∈ S, x ≠ h → y ≠ h → μ s(x, y) = 0 := fun x hx y hy h1 h2 => by rw [Sym2.eq_swap]; exact hO y hy x hx h2 h1
    have A := oneSidedNest_half P.off.memq P.off.memp Q.off.memq hi' hO U
    have U' := oneSidedNest_use_swap U
    have pt := oneSidedNest_ports U (s1 P.off.memp) (s2 Q.off.memq)
    have jo := fun J : ClosedJoin (S ∪ T) a b μ => oneSidedNest_join_swap J (s1 P.off.memp)
    have e : S ∪ T = T ∪ S := Finset.union_comm _ _
    rw [e] at U' pt jo
    have B := oneSidedNest_half Q.off.memp Q.off.memq P.off.memp i2 hO' U'
    have UT := oneSidedNest_use_swap B.1
    refine ⟨oneSidedNest_cost_union P.off.memq Q.off.memp hi' (oneSidedNest_loop U (s1 P.off.memq)) hO, oneSidedNest_ok s1 hw, oneSidedNest_ok s2 hw, A,
      ⟨UT, fun J => oneSidedNest_join_swap (B.2.1 (jo (e ▸ J))) Q.off.memq, fun E => (oneSidedNest_ports UT Q.off.memp Q.off.memq).2 (B.2.2 (pt.1 (e ▸ E)))⟩, ?_⟩
    by_contra hn
    rw [not_or] at hn
    have n2 : ¬ ClosedJoin T b h μ := fun J => hn.2 (oneSidedNest_join_swap J Q.off.memq)
    have n1 := hn.1
    unfold ClosedJoin at n1 n2
    push Not at n1 n2
    obtain ⟨W, w1, w2, w3, w4⟩ := n1
    obtain ⟨X, x1, x2, x3, x4⟩ := n2
    have l1 := oneSidedNest_lift hO P.off.memq w1 w2 w4
    have l2 := oneSidedNest_lift hO' Q.off.memp x1 x2 x4
    rw [← e] at l2
    have := U.cov ((S ∪ T) \ W ∩ ((S ∪ T) \ X)) (Finset.inter_subset_left.trans Finset.sdiff_subset) ⟨h, by simp [w4, x4, P.off.memq]⟩ (l1.compl.inter l2.compl)
    simp only [Finset.mem_inter, Finset.mem_sdiff] at this
    tauto
  refine ⟨κ₁ + κ₂, u₁ + u₂, fun w => Y₁ w + Y₂ w, fun w => C₁ w + C₂ w,
    fun B hB => oneSidedNest_then (P.thru B (s1.trans hB)) (Q.thru B (s2.trans hB)) cov fun w _ => by linarith, fun B hB => oneSidedNest_then (Q.back B (s2.trans hB)) (P.back B (s1.trans hB)) cov' fun w _ => by linarith,
    fun B hB => oneSidedNest_insert (P.loop B (s1.trans hB)) (Q.loop B (s2.trans hB)) P.off.memq cov fun w _ => by linarith,
    fun B hB => oneSidedNest_insert (Q.pool B (s2.trans hB)) (P.pool B (s1.trans hB)) Q.off.memp cov' fun w _ => by linarith,
    ⟨s1 P.off.memp, s2 Q.off.memq, fun w hw μ U E => ?_, fun w hw μ U E J => ?_, fun w hw μ U E => ?_⟩, fun w hw => ?_, ?_⟩
  · obtain ⟨e, w1, w2, ⟨U1, J1, -⟩, ⟨U2, J2, -⟩, -⟩ := key hw U
    have J := U.join_of_odd E
    rw [e]; exact add_le_add ((P.low w1 U1).1 (J1 J)) ((Q.low w2 U2).1 (J2 J))
  · obtain ⟨e, w1, w2, ⟨U1, J1, E1⟩, ⟨U2, J2, E2⟩, -⟩ := key hw U
    rw [e]; exact add_le_add ((P.low w1 U1).2.2.1 (J1 J) (E1 E)) ((Q.low w2 U2).2.2.1 (J2 J) (E2 E))
  · obtain ⟨e, w1, w2, ⟨U1, -, -⟩, ⟨U2, -, -⟩, J⟩ := key hw U
    rw [e]
    rcases J with J | J
    · linarith [(P.low w1 U1).1 J, (Q.low w2 U2).2.2.2]
    · linarith [(P.low w1 U1).2.2.2, (Q.low w2 U2).1 J]
  · have h1 := P.gap w (oneSidedNest_ok s1 hw)
    have h2 := Q.gap w (oneSidedNest_ok s2 hw)
    constructor <;> linarith
  · have h1 := P.num
    have h2 := Q.num
    exact ⟨by linarith, by linarith, h1.2.2⟩

/-! ### A cut in front of a part -/

/-- If only the port `p` has passages to the rest, the passages inside join the ports. -/
theorem oneSidedNest_free (U : ClosedUse G R a b μ) (hS : S ⊆ R) (hq : q ∈ S) (ha : a ∈ S → a = p) (hb : b ∈ S → b = p) (h0 : ∀ x ∈ S, x ≠ p → ∀ y ∈ R, y ∉ S → μ s(x, y) = 0) : ClosedJoin S p q μ := fun W hW hc hp => by
  by_contra hn
  have : ClosedOff μ R (S \ W) := fun x hx y hy hyn => by
    by_cases hyS : y ∈ S
    · exact hc.compl x hx y hyS hyn
    · exact h0 x (Finset.mem_sdiff.1 hx).1 (fun e => (Finset.mem_sdiff.1 hx).2 (e ▸ hp)) y hy hyS
  rcases U.cov _ (Finset.sdiff_subset.trans hS) ⟨q, Finset.mem_sdiff.2 ⟨hq, hn⟩⟩ this with h | h
  · exact (Finset.mem_sdiff.1 h).2 (ha (Finset.mem_sdiff.1 h).1 ▸ hp)
  · exact (Finset.mem_sdiff.1 h).2 (hb (Finset.mem_sdiff.1 h).1 ▸ hp)

/-- `n` passages over a link of weight `x`. -/
theorem oneSidedNest_pass {n m : ℕ} {x : ℝ} (h : n ≤ m) (hx : 0 ≤ x) : (n : ℝ) * x ≤ m * x := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hx

/-- **A node `c` with links to both ports of a part that is left at the port `p`** (a one-sided cut on one side, two links on the other).  The robot at `c` sees the link `x` to `p`: if it is cheap and the round trip is not much dearer than the walk
(`x + 2 u ≤ 199/100 o`), it enters at `p` and makes a round trip; otherwise it enters at the other port and walks.  From `p` to `c` it decides in the same way. -/
theorem OneSidedNestGood.fan (P : OneSidedNestGood G lo hi β S p q g) (hc : c ∉ S) (hne : p ≠ q) (hcp : G.Adj c p) (hcq : G.Adj c q) (ho : ∀ y ∈ S, G.Adj c y → y = p ∨ y = q) (o0 : 0 < o) (hg : g ≤ 5 / 4 * o)
    (lim : ∀ y, y = p ∨ y = q → o ≤ lo s(c, y) ∧ hi s(c, y) ≤ 201 / 100 * o) (β1 : 199 / 100 ≤ β) (β2 : β ≤ 2) (hg' : 201 / 100 * o ≤ g') : OneSidedNestGood G lo hi β (insert c S) c p g' := by
  obtain ⟨κ, u, Y, C, P⟩ := P
  have hp := P.off.memp
  have hq := P.off.memq
  have sS : S ⊆ insert c S := Finset.subset_insert c S
  have mc : c ∈ insert c S := Finset.mem_insert_self c S
  have bd : ∀ {B}, insert c S ⊆ B → ∀ {w}, GrowthOk G B lo hi w → (o ≤ w s(c, p) ∧ w s(c, p) ≤ 201 / 100 * o) ∧ (o ≤ w s(c, q) ∧ w s(c, q) ≤ 201 / 100 * o) ∧ Y w + κ ≤ C w ∧ C w ≤ Y w + u := fun hB w hw => by
    have h1 := hw c p ⟨hcp, hB mc, hB (sS hp)⟩
    have h2 := hw c q ⟨hcq, hB mc, hB (sS hq)⟩
    have l1 := lim p (Or.inl rfl)
    have l2 := lim q (Or.inr rfl)
    exact ⟨⟨l1.1.trans h1.1, h1.2.trans l1.2⟩, ⟨l2.1.trans h2.1, h2.2.trans l2.2⟩, P.gap w (oneSidedNest_ok (sS.trans hB) hw)⟩
  obtain ⟨k0, k1, g0⟩ := P.num
  -- the two ways in
  have near : ∀ {w}, (o ≤ w s(c, p) ∧ w s(c, p) ≤ 201 / 100 * o) ∧ (o ≤ w s(c, q) ∧ w s(c, q) ≤ 201 / 100 * o) ∧ Y w + κ ≤ C w ∧ C w ≤ Y w + u → w s(c, p) + 2 * u ≤ 199 / 100 * o →
      w s(c, p) + β * C w ≤ β * min (w s(c, p) + C w) (w s(c, q) + Y w) := fun {w} hw hx => by
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := hw
    have m1 := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ w s(c, p))
    have m2 := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ w s(c, q))
    have m3 := mul_le_mul_of_nonneg_left a6 (by linarith : 0 ≤ β)
    have m4 := mul_le_mul_of_nonneg_right β2 (by linarith : 0 ≤ u)
    rcases min_choice (w s(c, p) + C w) (w s(c, q) + Y w) with e | e <;> rw [e] <;> linarith
  have far : ∀ {w}, (o ≤ w s(c, p) ∧ w s(c, p) ≤ 201 / 100 * o) ∧ (o ≤ w s(c, q) ∧ w s(c, q) ≤ 201 / 100 * o) ∧ Y w + κ ≤ C w ∧ C w ≤ Y w + u → 199 / 100 * o < w s(c, p) + 2 * u →
      w s(c, q) + β * Y w ≤ β * min (w s(c, p) + C w) (w s(c, q) + Y w) := fun {w} hw hx => by
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := hw
    have m1 := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ w s(c, p) + κ)
    have m2 := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ w s(c, q))
    have m3 := mul_le_mul_of_nonneg_left a5 (by linarith : 0 ≤ β)
    rcases min_choice (w s(c, p) + C w) (w s(c, q) + Y w) with e | e <;> rw [e] <;> linarith
  have round : ∀ {w}, (o ≤ w s(c, p) ∧ w s(c, p) ≤ 201 / 100 * o) ∧ (o ≤ w s(c, q) ∧ w s(c, q) ≤ 201 / 100 * o) ∧ Y w + κ ≤ C w ∧ C w ≤ Y w + u →
      w s(c, p) + w s(c, q) + β * Y w ≤ β * min (2 * w s(c, p) + C w) (min (2 * w s(c, q) + Y w) (w s(c, p) + w s(c, q) + Y w)) := fun {w} hw => by
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := hw
    have m1 := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ w s(c, p))
    have m2 := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ w s(c, q))
    have m3 := mul_le_mul_of_nonneg_left (by linarith : Y w ≤ C w) (by linarith : 0 ≤ β)
    rcases min_choice (2 * w s(c, p) + C w) (min (2 * w s(c, q) + Y w) (w s(c, p) + w s(c, q) + Y w)) with e | e <;> rw [e]
    · linarith
    · rcases min_choice (2 * w s(c, q) + Y w) (w s(c, p) + w s(c, q) + Y w) with e | e <;> rw [e] <;> linarith
  -- the links
  have go : ∀ {B Kn y}, insert c S ⊆ B → (y = p ∨ y = q) → GrowthPlan G B Kn c y {c, y} fun w => w s(c, y) := fun {B Kn y} hB hy => by
    rcases hy with rfl | rfl
    exacts [oneSidedNest_cross ⟨hcp, hB mc, hB (sS hp)⟩, oneSidedNest_cross ⟨hcq, hB mc, hB (sS hq)⟩]
  have hom : ∀ {B Kn y}, insert c S ⊆ B → (y = p ∨ y = q) → GrowthPlan G B Kn y c {c, y} fun w => w s(c, y) := fun {B Kn y} hB hy => by
    have : BranchLink G B y c := by
      rcases hy with rfl | rfl
      exacts [⟨hcp.symm, hB (sS hp), hB mc⟩, ⟨hcq.symm, hB (sS hq), hB mc⟩]
    have := oneSidedNest_cross (Kn := Kn) this
    rwa [Finset.pair_comm, Sym2.eq_swap] at this
  have cv : ∀ {y v}, v ∈ insert c S → v ∈ ({c, y} : Finset V) ∨ v ∈ S := fun hv => (Finset.mem_insert.1 hv).imp (fun h => by simp [h]) id
  have low : ∀ {w μ}, GrowthOk G (insert c S) lo hi w → ClosedUse G (insert c S) c p μ → ∃ m n i j : ℕ, closedDeg (insert c S) μ c = m + n ∧ Even (closedDeg S μ p + m) = Even (closedDeg (insert c S) μ p) ∧ Even (j + n) ∧
      closedDeg S μ p = i ∧ (Even i ↔ Even j) ∧ closedCost (insert c S) μ w = closedCost S μ w + (m * w s(c, p) + n * w s(c, q)) ∧ ClosedUse G S p q μ ∧ (n = 0 → ClosedJoin S p q μ) ∧
      (ClosedJoin (insert c S) c p μ → m + n ≠ 0 ∧ (m = 0 → ClosedJoin S p q μ)) := fun {w μ} hw U => by
    have l0 : μ s(c, c) = 0 := oneSidedNest_loop U mc
    have z : ∀ y ∈ S, y ≠ p → y ≠ q → μ s(c, y) = 0 := fun y hy h1 h2 => by_contra fun k => (ho y hy (U.link c mc y (sS hy) k)).elim h1 h2
    have out : ∀ {y}, y ∈ insert c S → y ∉ S → y = c := fun hy hn => (Finset.mem_insert.1 hy).resolve_right hn
    have US : ClosedUse G S p q μ := oneSidedNest_use U sS (fun x hx h1 h2 y hy hn => by rw [out hy hn, Sym2.eq_swap]; exact z x hx h1 h2) (fun h => absurd h hc) fun _ => Or.inl rfl
    have dg : ∀ v, closedDeg (insert c S) μ v = μ s(c, v) + closedDeg S μ v := fun v => by unfold closedDeg; rw [Finset.sum_insert hc, Sym2.eq_swap]
    refine ⟨μ s(c, p), μ s(c, q), _, closedDeg S μ q, ?_, by rw [dg, add_comm], ?_, rfl, oneSidedNest_ports US hp hq, ?_, US, fun hn => ?_, fun J => ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
    · rw [dg, l0, zero_add]
      exact oneSidedNest_sum_ports hp hq hne z
    · have := U.even q (sS hq) (fun e => hc (e ▸ hq)) hne.symm
      rwa [dg, add_comm] at this
    · rw [oneSidedNest_cost_insert hc l0, oneSidedNest_sum_ports hp hq hne fun y hy h1 h2 => by rw [z y hy h1 h2]; simp]
    · exact oneSidedNest_free U sS hq (fun h => absurd h hc) (fun _ => rfl) fun x hx h1 y hy hyn => by
        rw [out hy hyn, Sym2.eq_swap]
        by_cases h2 : x = q
        · rw [h2]; exact hn
        · exact z x hx h1 h2
    · have := J {c} (by simp) (fun x hx y hy hn => by
        rw [Finset.mem_singleton] at hx hn
        subst hx
        have hy := (Finset.mem_insert.1 hy).resolve_left hn
        by_cases h1 : y = p
        · rw [h1]; omega
        by_cases h2 : y = q
        · rw [h2]; omega
        exact z y hy h1 h2) (Finset.mem_singleton_self c)
      exact hc ((Finset.mem_singleton.1 this) ▸ hp)
    · -- only `q` is linked to `c`
      intro W hW hO hpW
      by_contra hn
      have := oneSidedNest_join_swap J mc W (hW.trans sS) (fun x hx y hy hyn => by
        by_cases hyS : y ∈ S
        · exact hO x hx y hyS hyn
        · rw [out hy hyS, Sym2.eq_swap]
          by_cases h1 : x = p
          · rw [h1]; exact h0
          · exact z x (hW hx) h1 fun h2 => hn (h2 ▸ hx)) hpW
      exact hc (hW this)
  refine ⟨o, 201 / 100 * o, fun w => min (w s(c, p) + C w) (w s(c, q) + Y w), fun w => min (2 * w s(c, p) + C w) (min (2 * w s(c, q) + Y w) (w s(c, p) + w s(c, q) + Y w)),
    fun B hB => ?_, fun B hB => ?_, fun B hB => ?_, fun B hB => ?_, ⟨mc, sS hp, fun w hw μ U E => ?_, fun w hw μ U E J => ?_, fun w hw μ U E => ?_⟩, fun w hw => ?_, o0.le, by linarith, by linarith⟩
  · have PB := fun Kn (hK : ∀ w, Kn w → GrowthOk G B lo hi w) => ((P.loop B (sS.trans hB)).mono (Kn' := Kn) hK subset_rfl fun _ _ => le_rfl)
    have PW := fun Kn (hK : ∀ w, Kn w → GrowthOk G B lo hi w) => ((P.back B (sS.trans hB)).mono (Kn' := Kn) hK subset_rfl fun _ _ => le_rfl)
    refine growth_look (hB mc) fun ν => ?_
    by_cases hx : ν s(c, p) + 2 * u ≤ 199 / 100 * o
    · refine oneSidedNest_then (go hB (Or.inl rfl)) (PB _ fun _ h => h.1) (fun v => cv) fun w hw => ?_
      rw [← hw.2 _ (Sym2.mem_mk_left c p)] at hx
      exact near (bd hB hw.1) hx
    · refine oneSidedNest_then (go hB (Or.inr rfl)) (PW _ fun _ h => h.1) (fun v => cv) fun w hw => ?_
      rw [← hw.2 _ (Sym2.mem_mk_left c p)] at hx
      exact far (bd hB hw.1) (not_le.1 hx)
  · have PB := fun Kn (hK : ∀ w, Kn w → GrowthOk G B lo hi w) => ((P.loop B (sS.trans hB)).mono (Kn' := Kn) hK subset_rfl fun _ _ => le_rfl)
    have PW := fun Kn (hK : ∀ w, Kn w → GrowthOk G B lo hi w) => ((P.thru B (sS.trans hB)).mono (Kn' := Kn) hK subset_rfl fun _ _ => le_rfl)
    refine growth_look (hB (sS hp)) fun ν => ?_
    by_cases hx : ν s(c, p) + 2 * u ≤ 199 / 100 * o
    · refine oneSidedNest_then (PB _ fun _ h => h.1) (hom hB (Or.inl rfl)) (fun v hv => (cv hv).symm) fun w hw => ?_
      rw [← hw.2 _ (Sym2.mem_mk_right c p)] at hx
      linarith [near (bd hB hw.1) hx]
    · refine oneSidedNest_then (PW _ fun _ h => h.1) (hom hB (Or.inr rfl)) (fun v hv => (cv hv).symm) fun w hw => ?_
      rw [← hw.2 _ (Sym2.mem_mk_right c p)] at hx
      linarith [far (bd hB hw.1) (not_le.1 hx)]
  · have r1 := oneSidedNest_then (U := insert c S) (P.back B (sS.trans hB)) (hom hB (Or.inl rfl)) (fun v hv => (cv hv).symm) fun w _ => le_rfl
    exact oneSidedNest_then (go hB (Or.inr rfl)) r1 (fun v hv => Or.inr hv) fun w hw => by linarith [round (bd hB hw)]
  · have r1 := oneSidedNest_then (U := insert c S) (P.thru B (sS.trans hB)) (hom hB (Or.inr rfl)) (fun v hv => (cv hv).symm) fun w _ => le_rfl
    exact oneSidedNest_then r1 (go hB (Or.inl rfl)) (fun v hv => Or.inl hv) fun w hw => by linarith [round (bd hB hw)]
  · obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := bd subset_rfl hw
    obtain ⟨m, n, i, j, d1, -, d3, d4, d5, d6, US, d7, -⟩ := low hw U
    have L := P.low (oneSidedNest_ok sS hw) US
    rw [d1] at E
    rw [d6]
    rw [d4] at L
    rw [← Nat.not_even_iff_odd] at E L
    by_cases hn : n = 0
    · have hm : 1 ≤ m := by rw [Nat.even_iff] at E; omega
      have := oneSidedNest_pass hm (by linarith : 0 ≤ w s(c, p))
      subst hn
      have hi : Even i := by simp only [Nat.even_iff] at *; omega
      have := L.2.2.1 (d7 rfl) hi
      refine (min_le_left _ _).trans ?_
      push_cast at *; linarith
    · refine (min_le_right _ _).trans ?_
      have x0 : 0 ≤ (m : ℝ) * w s(c, p) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      by_cases hi : Even i
      · have h1 : 1 ≤ m := by simp only [Nat.even_iff] at *; omega
        have h2 : 2 ≤ n := by simp only [Nat.even_iff] at *; omega
        have := oneSidedNest_pass h1 (by linarith : 0 ≤ w s(c, p))
        have := oneSidedNest_pass h2 (by linarith : 0 ≤ w s(c, q))
        push_cast at *; linarith [L.2.2.2]
      · have := oneSidedNest_pass (Nat.one_le_iff_ne_zero.2 hn) (by linarith : 0 ≤ w s(c, q))
        push_cast at *; linarith [L.2.1 hi]
  · obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := bd subset_rfl hw
    obtain ⟨m, n, i, j, d1, -, d3, d4, d5, d6, US, d7, d8⟩ := low hw U
    obtain ⟨d8, d9⟩ := d8 J
    have L := P.low (oneSidedNest_ok sS hw) US
    rw [d1] at E
    rw [d6]
    rw [d4] at L
    rw [← Nat.not_even_iff_odd] at L
    by_cases hn : n = 0
    · subst hn
      have hm : 2 ≤ m := by rw [Nat.even_iff] at E; omega
      have := oneSidedNest_pass hm (by linarith : 0 ≤ w s(c, p))
      have hi : Even i := by simp only [Nat.even_iff] at *; omega
      have := L.2.2.1 (d7 rfl) hi
      refine (min_le_left _ _).trans ?_
      push_cast at *; linarith
    · refine (min_le_right _ _).trans ?_
      by_cases hm : m = 0
      · subst hm
        have h2 : 2 ≤ n := by rw [Nat.even_iff] at E; omega
        have := oneSidedNest_pass h2 (by linarith : 0 ≤ w s(c, q))
        have := L.1 (d9 rfl)
        refine (min_le_left _ _).trans ?_
        push_cast at *; linarith
      · refine (min_le_right _ _).trans ?_
        by_cases hi : Even i
        · have h1 : 2 ≤ m := by simp only [Nat.even_iff] at *; omega
          have h2 : 2 ≤ n := by simp only [Nat.even_iff] at *; omega
          have := oneSidedNest_pass h1 (by linarith : 0 ≤ w s(c, p))
          have := oneSidedNest_pass h2 (by linarith : 0 ≤ w s(c, q))
          push_cast at *; linarith [L.2.2.2]
        · have := oneSidedNest_pass (Nat.one_le_iff_ne_zero.2 hn) (by linarith : 0 ≤ w s(c, q))
          have := oneSidedNest_pass (Nat.one_le_iff_ne_zero.2 hm) (by linarith : 0 ≤ w s(c, p))
          push_cast at *; linarith [L.2.1 hi]
  · obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := bd subset_rfl hw
    obtain ⟨m, n, i, j, d1, -, d3, d4, d5, d6, US, d7, -⟩ := low hw U
    have L := P.low (oneSidedNest_ok sS hw) US
    rw [d1] at E
    rw [d6]
    rw [d4] at L
    rw [← Nat.not_even_iff_odd] at L
    have x0 : 0 ≤ (m : ℝ) * w s(c, p) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have n1 := min_le_left (w s(c, p) + C w) (w s(c, q) + Y w)
    have n2 := min_le_right (w s(c, p) + C w) (w s(c, q) + Y w)
    by_cases hn : n = 0
    · subst hn
      have hi : Even i := by simp only [Nat.even_iff] at *; omega
      have := L.2.2.1 (d7 rfl) hi
      push_cast at *; linarith
    · by_cases hi : Even i
      · have h2 : 2 ≤ n := by simp only [Nat.even_iff] at *; omega
        have := oneSidedNest_pass h2 (by linarith : 0 ≤ w s(c, q))
        push_cast at *; linarith [L.2.2.2]
      · have := oneSidedNest_pass (Nat.one_le_iff_ne_zero.2 hn) (by linarith : 0 ≤ w s(c, q))
        push_cast at *; linarith [L.2.1 hi]
  · obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := bd subset_rfl hw
    have n1 := min_le_left (w s(c, p) + C w) (w s(c, q) + Y w)
    have n2 := min_le_right (w s(c, p) + C w) (w s(c, q) + Y w)
    constructor
    · refine le_min ?_ (le_min ?_ ?_) <;> linarith
    · rcases min_choice (w s(c, p) + C w) (w s(c, q) + Y w) with e | e <;> rw [e]
      · linarith [min_le_left (2 * w s(c, p) + C w) (min (2 * w s(c, q) + Y w) (w s(c, p) + w s(c, q) + Y w))]
      · linarith [(min_le_right (2 * w s(c, p) + C w) (min (2 * w s(c, q) + Y w) (w s(c, p) + w s(c, q) + Y w))).trans (min_le_right _ _)]

/-- **A part between two nodes `c` and `e` that both have links to both ports** (a full cut, or two one-sided cuts that open towards the part).  The robot enters over the cheaper link, walks, and leaves at the other port; on a round trip it comes back
over both links of the far cut.  Both cuts have the lower end `o`. -/
theorem OneSidedNestGood.both (P : OneSidedNestGood G lo hi β S p q g) (hc : c ∉ S) (he : e ∉ S) (hce : c ≠ e) (hn : ¬ G.Adj c e) (hne : p ≠ q) (hcS : ∀ y, y = p ∨ y = q → G.Adj c y ∧ G.Adj e y)
    (ho : ∀ y ∈ S, (G.Adj c y ∨ G.Adj e y) → y = p ∨ y = q) (o0 : 0 < o) (hg : g ≤ 5 / 4 * o)
    (lim : ∀ y, y = p ∨ y = q → (o ≤ lo s(c, y) ∧ hi s(c, y) ≤ 201 / 100 * o) ∧ o ≤ lo s(e, y) ∧ hi s(e, y) ≤ 201 / 100 * o) (β1 : 199 / 100 ≤ β) (β2 : β ≤ 2) (hg' : 201 / 100 * o ≤ g') :
    OneSidedNestGood G lo hi β (insert c (insert e S)) c e g' := by
  obtain ⟨κ, u, Y, C, P⟩ := P
  have hp := P.off.memp
  have hq := P.off.memq
  have sS : S ⊆ insert c (insert e S) := (Finset.subset_insert e S).trans (Finset.subset_insert c _)
  have mc : c ∈ insert c (insert e S) := Finset.mem_insert_self c _
  have me : e ∈ insert c (insert e S) := Finset.mem_insert_of_mem (Finset.mem_insert_self e S)
  obtain ⟨k0, k1, g0⟩ := P.num
  have pS : ∀ {y}, y = p ∨ y = q → y ∈ S := fun h => by rcases h with rfl | rfl <;> assumption
  have bd : ∀ {B}, insert c (insert e S) ⊆ B → ∀ {w}, GrowthOk G B lo hi w → ∀ y, y = p ∨ y = q → (o ≤ w s(c, y) ∧ w s(c, y) ≤ 201 / 100 * o) ∧ (o ≤ w s(e, y) ∧ w s(e, y) ≤ 201 / 100 * o) := fun hB w hw y hy => by
    have h1 := hw c y ⟨(hcS y hy).1, hB mc, hB (sS (pS hy))⟩
    have h2 := hw e y ⟨(hcS y hy).2, hB me, hB (sS (pS hy))⟩
    obtain ⟨⟨l1, l2⟩, l3, l4⟩ := lim y hy
    exact ⟨⟨l1.trans h1.1, h1.2.trans l2⟩, l3.trans h2.1, h2.2.trans l4⟩
  -- online, from either end
  have on : ∀ B, insert c (insert e S) ⊆ B → ∀ c' e', (c' = c ∧ e' = e) ∨ (c' = e ∧ e' = c) →
      GrowthPlan G B (GrowthOk G B lo hi) c' e' (insert c (insert e S)) (fun w => β * (Y w + min (w s(c', p)) (w s(c', q)) + min (w s(e', p)) (w s(e', q)))) ∧
      GrowthPlan G B (GrowthOk G B lo hi) c' c' (insert c (insert e S)) (fun w => β * (Y w + 2 * min (w s(c', p)) (w s(c', q)) + 2 * min (w s(e', p)) (w s(e', q)) - g)) := by
    intro B hB c' e' hh
    have mc' : c' ∈ B := by rcases hh with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hB (by assumption)
    have me' : e' ∈ B := by rcases hh with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact hB (by assumption)
    have lk : ∀ y, y = p ∨ y = q → BranchLink G B c' y ∧ BranchLink G B e' y := fun y hy => by
      rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨⟨(hcS y hy).1, mc', hB (sS (pS hy))⟩, ⟨(hcS y hy).2, me', hB (sS (pS hy))⟩⟩, ⟨⟨(hcS y hy).2, mc', hB (sS (pS hy))⟩, ⟨(hcS y hy).1, me', hB (sS (pS hy))⟩⟩]
    have bd' : ∀ {w}, GrowthOk G B lo hi w → ∀ y, y = p ∨ y = q → (o ≤ w s(c', y) ∧ w s(c', y) ≤ 201 / 100 * o) ∧ (o ≤ w s(e', y) ∧ w s(e', y) ≤ 201 / 100 * o) := fun hw y hy => by
      rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [bd hB hw y hy, (bd hB hw y hy).symm]
    have cv : ∀ v ∈ insert c (insert e S), v = c' ∨ v = e' ∨ v ∈ S := fun v hv => by
      simp only [Finset.mem_insert] at hv
      rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    have back : ∀ {Kn x y}, BranchLink G B x y → GrowthPlan G B Kn y x {x, y} fun w => w s(x, y) := fun {Kn x y} h => by
      have := oneSidedNest_cross (Kn := Kn) (looks_symm h)
      rwa [Finset.pair_comm, Sym2.eq_swap] at this
    have ways : ∀ Kn : (Sym2 V → ℝ) → Prop, (∀ w, Kn w → GrowthOk G B lo hi w) → ∀ a a', (a = p ∧ a' = q) ∨ (a = q ∧ a' = p) →
        GrowthPlan G B Kn c' e' (insert c (insert e S)) (fun w => w s(c', a) + β * Y w + w s(e', a')) ∧ GrowthPlan G B Kn e' c' ∅ fun w => w s(e', a) + w s(c', a) := by
      intro Kn hK a a' ha
      have pa : a = p ∨ a = q := ha.imp And.left And.left
      have pa' : a' = p ∨ a' = q := (ha.imp And.right And.right).symm
      have wk : GrowthPlan G B Kn a a' S fun w => β * Y w := by
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [(P.thru B (sS.trans hB)).mono hK subset_rfl fun _ _ => le_rfl, (P.back B (sS.trans hB)).mono hK subset_rfl fun _ _ => le_rfl]
      have s1 := oneSidedNest_then (U := insert e' S) wk (back (lk a' pa').2) (fun v hv => (Finset.mem_insert.1 hv).symm.imp id fun h => by simp [h]) fun w _ => le_rfl
      exact ⟨oneSidedNest_then (oneSidedNest_cross (lk a pa).1) s1 (fun v hv => by
        rcases cv v hv with h | h | h
        exacts [Or.inl (by simp [h]), Or.inr (by simp [h]), Or.inr (by simp [h])]) fun w _ => by linarith,
        oneSidedNest_then (oneSidedNest_cross (lk a pa).2) (back (lk a pa).1) (by simp) fun w _ => le_rfl⟩
    have pick : ∀ ν : Sym2 V → ℝ, ∃ a a', ((a = p ∧ a' = q) ∨ (a = q ∧ a' = p)) ∧ ν s(c', a) = min (ν s(c', p)) (ν s(c', q)) := fun ν => by
      rcases min_choice (ν s(c', p)) (ν s(c', q)) with h | h
      exacts [⟨p, q, Or.inl ⟨rfl, rfl⟩, h.symm⟩, ⟨q, p, Or.inr ⟨rfl, rfl⟩, h.symm⟩]
    have num : ∀ {w ν : Sym2 V → ℝ} {a a'}, GrowthOk G B lo hi w → (∀ f, c' ∈ f → w f = ν f) → ((a = p ∧ a' = q) ∨ (a = q ∧ a' = p)) → ν s(c', a) = min (ν s(c', p)) (ν s(c', q)) →
        w s(c', a) = min (w s(c', p)) (w s(c', q)) ∧ o ≤ min (w s(c', p)) (w s(c', q)) ∧ o ≤ min (w s(e', p)) (w s(e', q)) ∧ w s(e', a') ≤ 201 / 100 * o ∧
          w s(e', a) + w s(e', a') ≤ min (w s(e', p)) (w s(e', q)) + 201 / 100 * o := fun {w ν a a'} hw hν ha hm => by
      have b1 := bd' hw p (Or.inl rfl)
      have b2 := bd' hw q (Or.inr rfl)
      refine ⟨by rw [hν _ (Sym2.mem_mk_left _ _), hν _ (Sym2.mem_mk_left _ _), hν _ (Sym2.mem_mk_left _ _)]; exact hm, le_min b1.1.1 b2.1.1, le_min b1.2.1 b2.2.1, ?_, ?_⟩
      · rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [b2.2.2, b1.2.2]
      · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> rcases min_choice (w s(e', p)) (w s(e', q)) with h | h <;> rw [h] <;> linarith
    constructor
    · refine growth_look mc' fun ν => ?_
      obtain ⟨a, a', ha, hm⟩ := pick ν
      refine (ways _ (fun _ h => h.1) a a' ha).1.mono (fun _ h => h) subset_rfl fun w hw => ?_
      obtain ⟨n1, n2, n3, n4, -⟩ := num hw.1 hw.2 ha hm
      have m1 := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ min (w s(c', p)) (w s(c', q)))
      have m2 := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ min (w s(e', p)) (w s(e', q)))
      rw [n1]; linarith
    · refine growth_look mc' fun ν => ?_
      obtain ⟨a, a', ha, hm⟩ := pick ν
      obtain ⟨w1, w2⟩ := ways (fun w => GrowthOk G B lo hi w ∧ ∀ f, c' ∈ f → w f = ν f) (fun _ h => h.1) a a' ha
      refine oneSidedNest_then w1 w2 (fun v hv => Or.inl hv) fun w hw => ?_
      obtain ⟨n1, n2, n3, -, n5⟩ := num hw.1 hw.2 ha hm
      have m1 := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ min (w s(c', p)) (w s(c', q)))
      have m2 := mul_le_mul_of_nonneg_right β1 (by linarith : 0 ≤ min (w s(e', p)) (w s(e', q)))
      have m3 := mul_le_mul_of_nonneg_right β2 g0
      rw [n1]; linarith
  -- offline
  have low : ∀ {w μ}, GrowthOk G (insert c (insert e S)) lo hi w → ClosedUse G (insert c (insert e S)) c e μ → ∃ m n i : ℕ, closedDeg (insert c (insert e S)) μ c = m ∧ (Even m ↔ Even n) ∧ closedDeg S μ p = i ∧
      ClosedUse G S p q μ ∧ closedCost S μ w + (m * min (w s(c, p)) (w s(c, q)) + n * min (w s(e, p)) (w s(e, q))) ≤ closedCost (insert c (insert e S)) μ w ∧ m + n ≠ 0 ∧
      (m + n ≤ 2 → Odd i ∨ ClosedJoin S p q μ) ∧ (ClosedJoin (insert c (insert e S)) c e μ → m ≠ 0 ∧ n ≠ 0) := fun {w μ} hw U => by
    have l0 : ∀ {x}, x ∈ insert c (insert e S) → μ s(x, x) = 0 := fun h => oneSidedNest_loop U h
    have ce : μ s(c, e) = 0 := by_contra fun k => hn (U.link c mc e me k)
    have ec : μ s(e, c) = 0 := by rw [Sym2.eq_swap]; exact ce
    have hc' : c ∉ insert e S := by simp [hce, hc]
    have z : ∀ y ∈ S, y ≠ p → y ≠ q → μ s(c, y) = 0 ∧ μ s(e, y) = 0 := fun y hy h1 h2 =>
      ⟨by_contra fun k => (ho y hy (Or.inl (U.link c mc y (sS hy) k))).elim h1 h2, by_contra fun k => (ho y hy (Or.inr (U.link e me y (sS hy) k))).elim h1 h2⟩
    have out : ∀ {y}, y ∈ insert c (insert e S) → y ∉ S → y = c ∨ y = e := fun hy hn => by simp only [Finset.mem_insert] at hy; tauto
    have US : ClosedUse G S p q μ := oneSidedNest_use U sS (fun x hx h1 h2 y hy hn => by
      rw [Sym2.eq_swap]
      rcases out hy hn with rfl | rfl
      exacts [(z x hx h1 h2).1, (z x hx h1 h2).2]) (fun h => absurd h hc) fun h => absurd h he
    have dg : ∀ v, closedDeg (insert c (insert e S)) μ v = μ s(c, v) + (μ s(e, v) + closedDeg S μ v) := fun v => by unfold closedDeg; rw [Finset.sum_insert hc', Finset.sum_insert he, Sym2.eq_swap, Sym2.eq_swap (a := v) (b := e)]
    have dc : closedDeg S μ c = μ s(c, p) + μ s(c, q) := oneSidedNest_sum_ports hp hq hne fun y hy h1 h2 => (z y hy h1 h2).1
    have de : closedDeg S μ e = μ s(e, p) + μ s(e, q) := oneSidedNest_sum_ports hp hq hne fun y hy h1 h2 => (z y hy h1 h2).2
    have ep := U.even p (sS hp) (fun h => hc (h ▸ hp)) fun h => he (h ▸ hp)
    have eq := U.even q (sS hq) (fun h => hc (h ▸ hq)) fun h => he (h ▸ hq)
    rw [dg] at ep eq
    have pp := oneSidedNest_ports US hp hq
    have free : ∀ {x y}, ((x = p ∧ y = q) ∨ (x = q ∧ y = p)) → μ s(c, y) = 0 → μ s(e, y) = 0 → ClosedJoin S x y μ := fun {x y} hxy h1 h2 => by
      refine oneSidedNest_free U sS (by rcases hxy with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption) (fun h => absurd h hc) (fun h => absurd h he) fun v hv hvx s hs hsn => ?_
      rw [Sym2.eq_swap]
      have : μ s(c, v) = 0 ∧ μ s(e, v) = 0 := by
        by_cases hy : v = y
        · rw [hy]; exact ⟨h1, h2⟩
        · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [z v hv hvx hy, z v hv hy hvx]
      rcases out hs hsn with rfl | rfl
      exacts [this.1, this.2]
    -- a node without passages is alone
    have alone : ∀ {x x'}, ((x = c ∧ x' = e) ∨ (x = e ∧ x' = c)) → μ s(x, p) + μ s(x, q) = 0 → ¬ ClosedJoin (insert c (insert e S)) x x' μ := fun {x x'} hx h0 J => by
      have mx : x ∈ insert c (insert e S) := by rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
      have := J {x} (by simpa using mx) (fun v hv y hy hyn => by
        rw [Finset.mem_singleton] at hv hyn
        subst hv
        by_cases hyS : y ∈ S
        · by_cases h1 : y = p
          · rw [h1]; omega
          by_cases h2 : y = q
          · rw [h2]; omega
          rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
          exacts [(z y hyS h1 h2).1, (z y hyS h1 h2).2]
        · rcases out hy hyS with rfl | rfl <;> rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
          exacts [absurd rfl hyn, ec, ce, absurd rfl hyn]) (Finset.mem_singleton_self x)
      rw [Finset.mem_singleton] at this
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hce this.symm, hce this]
    refine ⟨μ s(c, p) + μ s(c, q), μ s(e, p) + μ s(e, q), _, by rw [dg, l0 mc, ec, dc]; omega, ?_, rfl, US, ?_, fun h0 => ?_, fun h2 => ?_, fun J => ⟨fun h0 => alone (Or.inl ⟨rfl, rfl⟩) h0 J, fun h0 => alone (Or.inr ⟨rfl, rfl⟩) h0 (oneSidedNest_join_swap J mc)⟩⟩
    · simp only [Nat.even_iff] at *; omega
    · rw [oneSidedNest_cost_insert hc' (l0 mc), oneSidedNest_cost_insert he (l0 me), Finset.sum_insert he, ce, oneSidedNest_sum_ports hp hq hne fun y hy h1 h2 => by rw [(z y hy h1 h2).2]; simp,
        oneSidedNest_sum_ports hp hq hne fun y hy h1 h2 => by rw [(z y hy h1 h2).1]; simp]
      have e1 := mul_le_mul_of_nonneg_left (min_le_left (w s(c, p)) (w s(c, q))) (Nat.cast_nonneg (α := ℝ) (μ s(c, p)))
      have e2 := mul_le_mul_of_nonneg_left (min_le_right (w s(c, p)) (w s(c, q))) (Nat.cast_nonneg (α := ℝ) (μ s(c, q)))
      have e3 := mul_le_mul_of_nonneg_left (min_le_left (w s(e, p)) (w s(e, q))) (Nat.cast_nonneg (α := ℝ) (μ s(e, p)))
      have e4 := mul_le_mul_of_nonneg_left (min_le_right (w s(e, p)) (w s(e, q))) (Nat.cast_nonneg (α := ℝ) (μ s(e, q)))
      push_cast; linarith
    · have := U.cov S sS ⟨p, hp⟩ fun x hx y hy hyn => by
        rw [Sym2.eq_swap]
        have : μ s(c, x) = 0 ∧ μ s(e, x) = 0 := by
          by_cases h1 : x = p
          · rw [h1]; omega
          by_cases h2 : x = q
          · rw [h2]; omega
          exact z x hx h1 h2
        rcases out hy hyn with rfl | rfl
        exacts [this.1, this.2]
      exact this.elim hc he
    · by_cases h3 : μ s(c, q) = 0 ∧ μ s(e, q) = 0
      · exact Or.inr (free (Or.inl ⟨rfl, rfl⟩) h3.1 h3.2)
      by_cases h4 : μ s(c, p) = 0 ∧ μ s(e, p) = 0
      · exact Or.inr (oneSidedNest_join_swap (free (Or.inr ⟨rfl, rfl⟩) h4.1 h4.2) hq)
      · left
        rw [← Nat.not_even_iff_odd]
        simp only [Nat.even_iff] at *; omega
  have lo2 : ∀ {w}, GrowthOk G (insert c (insert e S)) lo hi w → (o ≤ min (w s(c, p)) (w s(c, q)) ∧ min (w s(c, p)) (w s(c, q)) ≤ 201 / 100 * o) ∧ (o ≤ min (w s(e, p)) (w s(e, q)) ∧ min (w s(e, p)) (w s(e, q)) ≤ 201 / 100 * o) :=
    fun {w} hw => by
      have b1 := bd subset_rfl hw p (Or.inl rfl)
      have b2 := bd subset_rfl hw q (Or.inr rfl)
      exact ⟨⟨le_min b1.1.1 b2.1.1, (min_le_left _ _).trans b1.1.2⟩, le_min b1.2.1 b2.2.1, (min_le_left _ _).trans b1.2.2⟩
  refine ⟨2 * o - g, 201 / 50 * o - g, fun w => Y w + min (w s(c, p)) (w s(c, q)) + min (w s(e, p)) (w s(e, q)), fun w => Y w + 2 * min (w s(c, p)) (w s(c, q)) + 2 * min (w s(e, p)) (w s(e, q)) - g,
    fun B hB => (on B hB c e (Or.inl ⟨rfl, rfl⟩)).1, fun B hB => (on B hB e c (Or.inr ⟨rfl, rfl⟩)).1.mono (fun _ h => h) subset_rfl fun w _ => le_of_eq (by ring),
    fun B hB => (on B hB c e (Or.inl ⟨rfl, rfl⟩)).2, fun B hB => (on B hB e c (Or.inr ⟨rfl, rfl⟩)).2.mono (fun _ h => h) subset_rfl fun w _ => le_of_eq (by ring),
    ⟨mc, me, fun w hw μ U E => ?_, fun w hw μ U E J => ?_, fun w hw μ U E => ?_⟩, fun w hw => ?_, by linarith, by linarith, by linarith⟩
  · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := lo2 hw
    obtain ⟨m, n, i, d1, d2, d3, US, d4, d5, d6, -⟩ := low hw U
    have L := P.low (oneSidedNest_ok sS hw) US
    rw [d1] at E
    rw [d3] at L
    rw [← Nat.not_even_iff_odd] at E
    have h1 : 1 ≤ m := by rw [Nat.even_iff] at E; omega
    have h2 : 1 ≤ n := by simp only [Nat.even_iff] at *; omega
    have x1 := oneSidedNest_pass h1 (by linarith : 0 ≤ min (w s(c, p)) (w s(c, q)))
    have x2 := oneSidedNest_pass h2 (by linarith : 0 ≤ min (w s(e, p)) (w s(e, q)))
    by_cases h : m + n ≤ 2
    · have : Y w ≤ closedCost S μ w := (d6 h).elim L.2.1 L.1
      push_cast at x1 x2; linarith
    · by_cases h3 : 3 ≤ m
      · have := oneSidedNest_pass h3 (by linarith : 0 ≤ min (w s(c, p)) (w s(c, q)))
        push_cast at *; linarith [L.2.2.2]
      · have h3 : 3 ≤ n := by simp only [Nat.even_iff] at *; omega
        have := oneSidedNest_pass h3 (by linarith : 0 ≤ min (w s(e, p)) (w s(e, q)))
        push_cast at *; linarith [L.2.2.2]
  · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := lo2 hw
    obtain ⟨m, n, i, d1, d2, d3, US, d4, d5, -, d6⟩ := low hw U
    have L := P.low (oneSidedNest_ok sS hw) US
    rw [d1] at E
    obtain ⟨n1, n2⟩ := d6 J
    have h1 : 2 ≤ m := by rw [Nat.even_iff] at E; omega
    have h2 : 2 ≤ n := by simp only [Nat.even_iff] at *; omega
    have x1 := oneSidedNest_pass h1 (by linarith : 0 ≤ min (w s(c, p)) (w s(c, q)))
    have x2 := oneSidedNest_pass h2 (by linarith : 0 ≤ min (w s(e, p)) (w s(e, q)))
    push_cast at x1 x2; linarith [L.2.2.2]
  · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := lo2 hw
    obtain ⟨m, n, i, d1, d2, d3, US, d4, d5, d6, -⟩ := low hw U
    have L := P.low (oneSidedNest_ok sS hw) US
    rw [d1] at E
    rw [d3] at L
    have z1 : 0 ≤ (m : ℝ) * min (w s(c, p)) (w s(c, q)) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have z2 : 0 ≤ (n : ℝ) * min (w s(e, p)) (w s(e, q)) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    by_cases h : m + n ≤ 2
    · have : Y w ≤ closedCost S μ w := (d6 h).elim L.2.1 L.1
      by_cases h3 : 2 ≤ m
      · have := oneSidedNest_pass h3 (by linarith : 0 ≤ min (w s(c, p)) (w s(c, q)))
        push_cast at *; linarith
      · have h3 : 2 ≤ n := by simp only [Nat.even_iff] at *; omega
        have := oneSidedNest_pass h3 (by linarith : 0 ≤ min (w s(e, p)) (w s(e, q)))
        push_cast at *; linarith
    · have x1 := mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg (α := ℝ) m)
      have x2 := mul_le_mul_of_nonneg_left a3 (Nat.cast_nonneg (α := ℝ) n)
      have h4 : 4 ≤ m + n := by simp only [Nat.even_iff] at *; omega
      have := oneSidedNest_pass h4 o0.le
      push_cast at *; linarith [L.2.2.2]
  · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := lo2 hw
    constructor <;> linarith

end Parts

/-! ## Rows whose inner cuts are one-sided -/

section Row

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {β o g H' : ℝ} {N i : ℕ} {S : ℕ → Finset V} {T : Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {k : ℕ → MissKind} {κ : MissKind} {a b c h x y : V}

/-- **The layout of a row whose inner cuts are one-sided**, in any order: `MissFrame` with one lower end `o` for all cuts, upper ends up to `201/100 o`, and two ports at every inner part.  The first and the last cut have a single port on one side.
`MissFrame` asks that the numbers `H i` of the parts are at most `o` and that `9/5 o ≤ H'`: this is the growth. -/
structure OneSidedNestLayout (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (H : ℕ → ℝ) (o : ℝ) (k : ℕ → MissKind) (H' : ℝ) : Prop where
  frame : MissFrame G lo N S p q H (fun _ => o) k H'
  high : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ 201 / 100 * o
  kind : ∀ i, 0 < i → i + 1 < N → k i = .into ∨ k i = .out ∨ k i = .one
  two : ∀ i, 0 < i → i < N → p i ≠ q i

omit [DecidableEq V] in
/-- Every cut has a link. -/
theorem oneSidedNest_some (hc : MissCut G p q i κ) : ∃ x y, (x = p i ∨ x = q i) ∧ (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj x y := by
  cases κ with
  | full => exact ⟨_, _, Or.inl rfl, Or.inl rfl, hc _ _ (Or.inl rfl) (Or.inl rfl)⟩
  | pair => obtain ⟨a, a', b, b', h1, h2, h3, -⟩ := hc; exact ⟨a, b, h1.left, h2.left, h3⟩
  | into => obtain ⟨b, b', h1, h2⟩ := hc; exact ⟨_, b, Or.inl rfl, h1.left, (h2 _ (Or.inl rfl)).1⟩
  | out => obtain ⟨c, c', h1, h2⟩ := hc; exact ⟨c, _, h1.left, Or.inl rfl, (h2 _ (Or.inl rfl)).1⟩
  | one => obtain ⟨c, c', b, b', h1, h2, h3, -⟩ := hc; exact ⟨c, b, h1.left, h2.left, h3⟩
  | three => obtain ⟨a, a', b, b', h1, h2, h3, -⟩ := hc; exact ⟨a, b, h1.left, h2.left, h3⟩

omit [DecidableEq V] in
/-- **A one-sided cut from the part before it**: either only one port of the part has links (a door), or all links lead to one port `h` of the next part.  At the last cut the next part has one port only. -/
theorem oneSidedNest_shape (hc : MissCut G p q i κ) (hκ : (κ = .into ∨ κ = .out ∨ κ = .one) ∨ p (i + 1) = q (i + 1)) :
    (∃ c c', GrowthPair p q i c c' ∧ (∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj c y) ∧ ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → ¬ G.Adj c' y) ∨
      ∃ h, (h = p (i + 1) ∨ h = q (i + 1)) ∧ (∀ x, (x = p i ∨ x = q i) → G.Adj x h) ∧ ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → y = h := by
  have same : p (i + 1) = q (i + 1) → ∀ {b b'}, GrowthPair p q (i + 1) b b' → b = b' := fun e {b b'} h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [e, e.symm]
  cases κ with
  | full =>
    have e := hκ.resolve_left (by simp)
    refine Or.inr ⟨_, Or.inl rfl, fun x hx => hc x _ hx (Or.inl rfl), fun x y _ hy _ => hy.elim id fun h => h.trans e.symm⟩
  | pair =>
    obtain ⟨a, a', b, b', -, h2, h3, -, h5, -⟩ := hc
    exact absurd (same (hκ.resolve_left (by simp)) h2 ▸ h3) h5
  | into =>
    obtain ⟨b, b', h1, h2⟩ := hc
    refine Or.inr ⟨b, h1.left, fun x hx => (h2 x hx).1, fun x y hx hy hxy => (miss_port h1 hy).resolve_right fun e => (h2 x hx).2 (e ▸ hxy)⟩
  | out =>
    obtain ⟨c, c', h1, h2⟩ := hc
    exact Or.inl ⟨c, c', h1, ⟨_, Or.inl rfl, (h2 _ (Or.inl rfl)).1⟩, fun y hy => (h2 y hy).2⟩
  | one =>
    obtain ⟨c, c', b, b', h1, h2, h3, -, h5, h6⟩ := hc
    exact Or.inl ⟨c, c', h1, ⟨b, h2.left, h3⟩, fun y hy => by rcases miss_port h2 hy with rfl | rfl <;> assumption⟩
  | three =>
    obtain ⟨a, a', b, b', -, h2, -, -, h5, h6⟩ := hc
    exact absurd (same (hκ.resolve_left (by simp)) h2 ▸ h5) h6

/-- **One more link in front of a part.** -/
theorem OneSidedNestGood.hang (P : OneSidedNestGood G lo hi β T h b g) (hc : c ∉ T) (hch : G.Adj c h) (ho : ∀ y ∈ T, G.Adj c y → y = h) (o0 : 0 < o) (h1 : o ≤ lo s(c, h)) (h2 : hi s(c, h) ≤ 201 / 100 * o) (hg : 201 / 100 * o ≤ g)
    (β1 : 199 / 100 ≤ β) : OneSidedNestGood G lo hi β (insert c T) c b g := by
  have := (oneSidedNest_link hch o0 h1 h2 hg β1).series P (fun v hv hvT => by
    rcases Finset.mem_insert.1 hv with rfl | hv
    exacts [absurd hvT hc, Finset.mem_singleton.1 hv]) fun x hx y hy hxy => by
      rcases Finset.mem_insert.1 hx with rfl | hx
      exacts [Or.inr (ho y hy hxy), Or.inl (Finset.mem_singleton.1 hx)]
  rwa [show ({c, h} : Finset V) ∪ T = insert c T by
    ext v; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hv => hv.elim (fun hv => hv.imp id fun e : v = h => e ▸ P.mem.1) Or.inr, fun hv => hv.imp Or.inl id⟩] at this

/-- **A row whose inner cuts are one-sided is a part**, for any number of parts.  The new loss is `5/4 H'`, whatever the length is. -/
theorem OneSidedNestLayout.good (X : OneSidedNestLayout G lo hi N S p q H o k H') (P : ∀ i ≤ N, OneSidedNestGood G lo hi β (S i) (p i) (q i) (5 / 4 * H i)) (β1 : 199 / 100 ≤ β) (β2 : β ≤ 2) :
    OneSidedNestGood G lo hi β (growthNodes N S) (p 0) (p N) (5 / 4 * H') := by
  have F := X.frame
  have o0 : 0 < o := F.pos 0 F.some
  have cap : 9 / 5 * o ≤ H' := F.cap 0 F.some
  have big : 201 / 100 * o ≤ 5 / 4 * H' := by linarith
  have hH : ∀ i ≤ N, H i ≤ o := fun i hi => by
    rcases Nat.lt_or_ge i N with h | h
    · exact (F.heavy i h).1
    · have := F.some
      have := (F.heavy (N - 1) (by omega)).2
      rwa [show N - 1 + 1 = i by omega] at this
  have P' : ∀ i ≤ N, ∀ {a a'}, GrowthPair p q i a a' → OneSidedNestGood G lo hi β (S i) a a' (5 / 4 * H i) := fun i hi a a' h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [P i hi, (P i hi).flip]
  have up : ∀ i ≤ N, 5 / 4 * H i ≤ 5 / 4 * H' := fun i hi => by linarith [hH i hi]
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Finset V, ∀ i v, v ∈ T i ↔ ∃ j, i ≤ j ∧ j ≤ N ∧ v ∈ S j := ⟨fun i => (Finset.Icc i N).biUnion S, fun i v => by simp [and_assoc]⟩
  have port : ∀ {i x}, i ≤ N → (x = p i ∨ x = q i) → x ∈ S i := fun hi hx => by
    rcases hx with rfl | rfl
    exacts [(P _ hi).mem.1, (P _ hi).mem.2]
  have split : ∀ i < N, T i = S i ∪ T (i + 1) := fun i hi => by
    ext v
    rw [Finset.mem_union, hT, hT]
    constructor
    · rintro ⟨j, h1, h2, h3⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h
      exacts [Or.inl h3, Or.inr ⟨j, h, h2, h3⟩]
    · rintro (h | ⟨j, h1, h2, h3⟩)
      exacts [⟨i, le_rfl, hi.le, h⟩, ⟨j, by omega, h2, h3⟩]
  have last : T N = S N := by
    ext v; rw [hT]
    exact ⟨fun ⟨j, h1, h2, h3⟩ => by obtain rfl : j = N := by omega
                                     exact h3, fun h => ⟨N, le_rfl, le_rfl, h⟩⟩
  have disj : ∀ {i v}, i < N → v ∈ S i → v ∉ T (i + 1) := fun {i v} hi hv hn => by
    obtain ⟨j, h1, h2, h3⟩ := (hT _ _).1 hn
    exact Finset.disjoint_left.1 (F.apart i hi.le j h2 (by omega)) hv h3
  have edge : ∀ {i x y}, x ∈ S i → y ∈ T (i + 1) → G.Adj x y → (x = p i ∨ x = q i) ∧ (y = p (i + 1) ∨ y = q (i + 1)) := fun {i x y} hx hy hxy => by
    obtain ⟨j, h1, h2, h3⟩ := (hT _ _).1 hy
    obtain ⟨rfl, h4, h5⟩ := F.only i j (by omega) h2 x hx y h3 hxy
    exact ⟨h4, h5⟩
  have bnd : ∀ {i x y}, i < N → (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → o ≤ lo s(x, y) ∧ hi s(x, y) ≤ 201 / 100 * o := fun hi hx hy h => ⟨F.low _ hi _ _ hx hy h, X.high _ hi _ _ hx hy h⟩
  let A : ℕ → Prop := fun i => ∀ b, (b = p i ∨ b = q i) → OneSidedNestGood G lo hi β (T i) b (p N) (5 / 4 * H')
  let B : ℕ → Prop := fun i => ∀ c, c ∉ T i → (∀ y, (y = p i ∨ y = q i) → G.Adj c y ∧ o ≤ lo s(c, y) ∧ hi s(c, y) ≤ 201 / 100 * o) → (∀ y ∈ T i, G.Adj c y → y = p i ∨ y = q i) →
    OneSidedNestGood G lo hi β (insert c (T i)) c (p N) (5 / 4 * H')
  -- from a node with links to the next part to the end
  have cont : ∀ i < N, A (i + 1) → B (i + 1) → ∀ c, (c = p i ∨ c = q i) → (∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj c y) → OneSidedNestGood G lo hi β (insert c (T (i + 1))) c (p N) (5 / 4 * H') := by
    intro i hi hA hB c hc ⟨h, hh, hch⟩
    have cS := port hi.le hc
    have cT := disj hi cS
    by_cases all : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj c y
    · exact hB c cT (fun y hy => ⟨all y hy, bnd hi hc hy (all y hy)⟩) fun y hy hcy => (edge cS hy hcy).2
    · refine (hA h hh).hang cT hch (fun y hy hcy => ?_) o0 (bnd hi hc hh hch).1 (bnd hi hc hh hch).2 big β1
      by_contra hne
      refine all fun z hz => ?_
      have hy' := (edge cS hy hcy).2
      have : z = y ∨ z = h := by rcases hz with rfl | rfl <;> rcases hy' with rfl | rfl <;> rcases hh with rfl | rfl <;> simp_all
      rcases this with rfl | rfl <;> assumption
  -- a piece in front of a door
  have door : ∀ i < N, ∀ {R : Finset V} {a c c'}, OneSidedNestGood G lo hi β R a c (5 / 4 * H') → S i ⊆ R → (∀ v ∈ R, v ∉ S i → v ∉ T i ∧ ∀ y ∈ T i, G.Adj v y → y = p i ∨ y = q i) → GrowthPair p q i c c' →
      (∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → ¬ G.Adj c' y) → OneSidedNestGood G lo hi β (insert c (T (i + 1))) c (p N) (5 / 4 * H') → OneSidedNestGood G lo hi β (R ∪ T i) a (p N) (5 / 4 * H') := by
    intro i hi R a c c' hR hs hout hcc no hc
    have cS := port hi.le hcc.left
    have sub : ∀ {y}, y ∈ T (i + 1) → y ∈ T i := fun hy => by rw [split i hi]; exact Finset.mem_union_right _ hy
    have := hR.series hc (fun v hv hvT => ?_) fun x hx y hy hxy => ?_
    · rwa [show R ∪ insert c (T (i + 1)) = R ∪ T i by
        ext v; rw [split i hi]; simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (h | rfl | h)
          exacts [Or.inl h, Or.inl (hs cS), Or.inr (Or.inr h)]
        · rintro (h | h | h)
          exacts [Or.inl h, Or.inl (hs h), Or.inr (Or.inr h)]] at this
    · rcases Finset.mem_insert.1 hvT with h | h
      · exact h
      · by_cases hvS : v ∈ S i
        · exact absurd h (disj hi hvS)
        · exact absurd (sub h) (hout v hv hvS).1
    · rcases Finset.mem_insert.1 hy with h | h
      · exact Or.inr h
      · by_cases hxS : x ∈ S i
        · obtain ⟨e1, e2⟩ := edge hxS h hxy
          exact Or.inl ((miss_port hcc e1).resolve_right fun e => no y e2 (e ▸ hxy))
        · exact absurd h (disj hi (port hi.le ((hout x hx hxS).2 y (sub h) hxy)))
  -- a piece that ends at the one port `h` of the next part
  have hub : ∀ i < N, ∀ {R : Finset V} {a h}, OneSidedNestGood G lo hi β R a h (5 / 4 * H') → S i ⊆ R → h ∈ T (i + 1) → (∀ v ∈ R, v ∉ S i → v ≠ h → v ∉ T i ∧ ∀ y ∈ T i, G.Adj v y → y = p i ∨ y = q i) →
      (∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → y = h) → OneSidedNestGood G lo hi β (T (i + 1)) h (p N) (5 / 4 * H') → OneSidedNestGood G lo hi β (R ∪ T i) a (p N) (5 / 4 * H') := by
    intro i hi R a h hR hs hhT hout all hc
    have sub : ∀ {y}, y ∈ T (i + 1) → y ∈ T i := fun hy => by rw [split i hi]; exact Finset.mem_union_right _ hy
    have := hR.series hc (fun v hv hvT => ?_) fun x hx y hy hxy => ?_
    · rwa [show R ∪ T (i + 1) = R ∪ T i by
        rw [split i hi, ← Finset.union_assoc, Finset.union_eq_left.2 hs]] at this
    · by_contra hne
      by_cases hvS : v ∈ S i
      · exact disj hi hvS hvT
      · exact (hout v hv hvS hne).1 (sub hvT)
    · by_cases hxh : x = h
      · exact Or.inl hxh
      · by_cases hxS : x ∈ S i
        · obtain ⟨e1, e2⟩ := edge hxS hy hxy
          exact Or.inr (all x y e1 e2 hxy)
        · exact absurd hy (disj hi (port hi.le ((hout x hx hxS hxh).2 y (sub hy) hxy)))
  have main : ∀ d i, i + d = N → 0 < i → A i ∧ B i := by
    intro d
    induction d with
    | zero =>
      intro i hd _
      obtain rfl : i = N := by omega
      have e := F.last
      have one : ∀ {b}, (b = p i ∨ b = q i) → b = p i := fun h => h.elim id fun h => h.trans e.symm
      have PN : OneSidedNestGood G lo hi β (T i) (p i) (p i) (5 / 4 * H') := by
        have := (P i le_rfl).mono (up i le_rfl)
        rw [← e] at this
        rwa [last]
      exact ⟨fun b hb => one hb ▸ PN, fun c hc h1 h2 => PN.hang hc (h1 _ (Or.inl rfl)).1 (fun y hy h => one (h2 y hy h)) o0 (h1 _ (Or.inl rfl)).2.1 (h1 _ (Or.inl rfl)).2.2 big β1⟩
    | succ d ih =>
      intro i hd i0
      have hiN : i < N := by omega
      obtain ⟨hA, hB⟩ := ih (i + 1) (by omega) (by omega)
      have hne := X.two i i0 hiN
      have ne : ∀ {a a'}, GrowthPair p q i a a' → a ≠ a' := fun h => by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hne, hne.symm]
      have hsub : S i ⊆ T i := by rw [split i hiN]; exact Finset.subset_union_left
      have Hi : 5 / 4 * H i ≤ 5 / 4 * o := by linarith [hH i hiN.le]
      have shape := oneSidedNest_shape (F.cut i hiN) (by
        rcases Nat.lt_or_ge (i + 1) N with h | h
        · exact Or.inl (X.kind i i0 h)
        · right
          have : i + 1 = N := by omega
          rw [this]; exact F.last)
      have uni : ∀ {c}, insert c (S i) ∪ T i = insert c (T i) := fun {c} => by rw [Finset.insert_union, Finset.union_eq_right.2 hsub]
      rcases shape with ⟨c, c', hcc, hy, no⟩ | ⟨h, hh, all, onl⟩
      · have K := cont i hiN hA hB c hcc.left hy
        refine ⟨fun b hb => ?_, fun c₀ h0 h1 h2 => ?_⟩
        · have R : OneSidedNestGood G lo hi β (S i) b c (5 / 4 * H') := by
            rcases miss_port hcc hb with rfl | rfl
            exacts [(P' i hiN.le hcc).close.mono (up i hiN.le), (P' i hiN.le (miss_swap hcc)).mono (up i hiN.le)]
          have := door i hiN R subset_rfl (fun v h1 h2 => absurd h1 h2) hcc no K
          rwa [Finset.union_eq_right.2 hsub] at this
        · have R := (P' i hiN.le hcc).fan (c := c₀) (fun h => h0 (hsub h)) (ne hcc) (h1 _ hcc.left).1 (h1 _ hcc.right).1 (fun y hy h => miss_port hcc (h2 y (hsub hy) h)) o0 Hi (fun y hy => (h1 y (by
            rcases hy with rfl | rfl
            exacts [hcc.left, hcc.right])).2) β1 β2 big
          have := door i hiN R (Finset.subset_insert _ _) (fun v hv hn => by
            obtain rfl := (Finset.mem_insert.1 hv).resolve_right hn
            exact ⟨h0, h2⟩) hcc no K
          rwa [uni] at this
      · have hhT : h ∈ T (i + 1) := (hT _ _).2 ⟨i + 1, le_rfl, hiN, port hiN hh⟩
        have hhS : h ∉ S i := fun h => disj hiN h hhT
        have hbd : ∀ y, (y = p i ∨ y = q i) → o ≤ lo s(h, y) ∧ hi s(h, y) ≤ 201 / 100 * o := fun y hy => by
          rw [Sym2.eq_swap]; exact bnd hiN hy hh (all y hy)
        refine ⟨fun b hb => ?_, fun c₀ h0 h1 h2 => ?_⟩
        · obtain ⟨b', hbb⟩ := oneSided_other hb
          have R := (P' i hiN.le hbb).fan (c := h) hhS (ne hbb) (all _ hbb.left).symm (all _ hbb.right).symm (fun y hy hyh => miss_port hbb (edge hy hhT hyh.symm).1) o0 Hi (fun y hy => hbd y (by
            rcases hy with rfl | rfl
            exacts [hbb.left, hbb.right])) β1 β2 big
          have := hub i hiN R.flip (Finset.subset_insert _ _) hhT (fun v hv hn hne => absurd ((Finset.mem_insert.1 hv).resolve_right hn) hne) onl (hA h hh)
          rwa [uni, Finset.insert_eq_self.2 (by rw [split i hiN]; exact Finset.mem_union_right _ hhT)] at this
        · have mh : h ∈ T i := by rw [split i hiN]; exact Finset.mem_union_right _ hhT
          have R := (P i hiN.le).both (c := c₀) (e := h) (fun h => h0 (hsub h)) hhS (fun e => h0 (e ▸ mh)) (fun hch => hhS (port hiN.le (h2 h mh hch))) hne (fun y hy => ⟨(h1 y hy).1, (all y hy).symm⟩)
            (fun y hy hyh => hyh.elim (h2 y (hsub hy)) fun hyh => (edge hy hhT hyh.symm).1) o0 Hi (fun y hy => ⟨(h1 y hy).2, hbd y hy⟩) β1 β2 big
          have := hub i hiN R ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)) hhT (fun v hv hn hne => by
            obtain rfl : v = c₀ := by simp only [Finset.mem_insert] at hv; tauto
            exact ⟨h0, h2⟩) onl (hA h hh)
          rwa [show insert c₀ (insert h (S i)) ∪ T i = insert c₀ (T i) by rw [Finset.insert_union, uni, Finset.insert_eq_self.2 mh]] at this
  -- the first part has one port only
  have N0 := F.some
  obtain ⟨hA, hB⟩ := main (N - 1) 1 (by omega) one_pos
  obtain ⟨x, y, hx, hy, hxy⟩ := oneSidedNest_some (F.cut 0 N0)
  have e0 := F.first
  have one : ∀ {x}, (x = p 0 ∨ x = q 0) → x = p 0 := fun h => h.elim id fun h => h.trans e0.symm
  have K := cont 0 N0 hA hB (p 0) (Or.inl rfl) ⟨y, hy, one hx ▸ hxy⟩
  have P0 := (P 0 N0.le).mono (up 0 N0.le)
  rw [← e0] at P0
  have R := P0.series K (fun v hv hvT => (Finset.mem_insert.1 hvT).resolve_right (disj N0 hv)) fun x hx y hy hxy => by
    rcases Finset.mem_insert.1 hy with h | h
    exacts [Or.inr h, Or.inl (one (edge hx h hxy).1)]
  rwa [show S 0 ∪ insert (p 0) (T 1) = growthNodes N S by
    ext v
    simp only [Finset.mem_union, Finset.mem_insert, hT, growthNodes, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro (h | rfl | ⟨j, -, h2, h3⟩)
      exacts [⟨0, by omega, h⟩, ⟨0, by omega, P0.mem.1⟩, ⟨j, by omega, h3⟩]
    · rintro ⟨j, h1, h2⟩
      rcases Nat.eq_zero_or_pos j with rfl | h
      exacts [Or.inl h2, Or.inr (Or.inr ⟨j, h, by omega, h2⟩)]] at R

end Row

/-! ## Nested rows -/

section Nest

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {β H : ℝ} {S : Finset V} {p q : V}

/-- **Rows with one-sided inner cuts, nested to any depth.**  A part is a single node, or a row (`OneSidedNestLayout`) of any number of parts; it may be read from its other end.  A single link is a row with one cut.  With `β ≥ 2 - 1/(1.5 · 10^11)` a part may
also be one of `EstimatesRowLengths`, if its round trips cost at most `β` times the closed offline tours (`L ≤ β κ`).  `H` is what a cut beside the part weighs at least. -/
inductive OneSidedNest (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (β : ℝ) : Finset V → V → V → ℝ → Prop
  | node (v : V) {H : ℝ} (hH : 0 ≤ H) : OneSidedNest G lo hi β {v} v v H
  | old {S : Finset V} {p q : V} {A L g κ H₀ H : ℝ} {Y : (Sym2 V → ℝ) → ℝ} (h : RowLengthsNest G lo hi S p q A L g κ H₀ Y) (hβ : fullCutsRatio ≤ β) (hL : L ≤ β * κ) (hH : 0 ≤ H) : OneSidedNest G lo hi β S p q H
  | flip {S : Finset V} {p q : V} {H : ℝ} (h : OneSidedNest G lo hi β S p q H) : OneSidedNest G lo hi β S q p H
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : OneSidedNestLayout G lo hi N S p q H o k H') (h : ∀ i, i ≤ N → OneSidedNest G lo hi β (S i) (p i) (q i) (H i)) :
      OneSidedNest G lo hi β (growthNodes N S) (p 0) (p N) H'

/-- A part of `EstimatesRowLengths` whose round trips are cheap against the closed offline tours. -/
theorem oneSidedNest_old {A L g κ H₀ : ℝ} {Y : (Sym2 V → ℝ) → ℝ} (h : RowLengthsNest G lo hi S p q A L g κ H₀ Y) (hβ : fullCutsRatio ≤ β) (β2 : β ≤ 2) (hL : L ≤ β * κ) (hH : 0 ≤ H) : OneSidedNestGood G lo hi β S p q (5 / 4 * H) := by
  have P := h.part
  have R := fun B hB => P.run B hB
  have F := P.off
  have L0 := (R S subset_rfl).posL
  have A0 := (R S subset_rfl).posA
  unfold fullCutsRatio at hβ
  have κ0 : 0 ≤ κ := by
    by_contra hn
    have := mul_neg_of_pos_of_neg (by linarith : 0 < β) (not_le.1 hn)
    linarith
  have two : ∀ {w}, GrowthOk G S lo hi w → (2 - β) * Y w ≤ A / 5000 := fun {w} hw => by
    have h1 := P.two w hw
    rcases le_total 0 (Y w) with h | h
    · have := mul_le_mul_of_nonneg_right (by linarith : 2 - β ≤ 1 / 150000000000) h
      linarith
    · have := mul_nonneg_of_nonpos_of_nonpos (by linarith : β - 2 ≤ 0) h
      linarith
  have thr : ∀ B, S ⊆ B → ∀ w, GrowthOk G B lo hi w → growthThru A (threeW g) Y w ≤ β * Y w := fun B hB w hw => by
    rw [threeRow_thru]
    have := (R S subset_rfl).posW
    unfold threeW at this
    linarith [two (oneSidedNest_ok hB hw)]
  have rnd : ∀ B, S ⊆ B → ∀ w, GrowthOk G B lo hi w → 2 * Y w - A / 5000 + L ≤ β * (Y w + κ) := fun B hB w hw => by linarith [two (oneSidedNest_ok hB hw)]
  have low : ∀ {w μ}, GrowthOk G S lo hi w → ClosedUse G S p q μ → Even (closedDeg S μ p) → Y w + κ ≤ closedCost S μ w := fun hw U E => F.split _ hw _ U E
  exact ⟨κ, κ, Y, fun w => Y w + κ, fun B hB => (R B hB).thru.mono (fun _ h => h) subset_rfl (thr B hB), fun B hB => (R B hB).back.mono (fun _ h => h) subset_rfl (thr B hB),
    fun B hB => (R B hB).loop.mono (fun _ h => h) subset_rfl (rnd B hB), fun B hB => (R B hB).pool.mono (fun _ h => h) subset_rfl (rnd B hB),
    ⟨F.memp, F.memq, F.walk, fun w hw μ U E _ => low hw U E, fun w hw μ U E => by linarith [low hw U E]⟩, fun w _ => ⟨le_rfl, le_rfl⟩, κ0, by linarith, by linarith⟩

/-- **Nested rows are parts**, whatever the lengths and the depth are. -/
theorem OneSidedNest.good (h : OneSidedNest G lo hi β S p q H) (β1 : 199 / 100 ≤ β) (β2 : β ≤ 2) : OneSidedNestGood G lo hi β S p q (5 / 4 * H) := by
  induction h with
  | node v hH => exact oneSidedNest_node v (by linarith)
  | old h hβ hL hH => exact oneSidedNest_old h hβ β2 hL hH
  | flip _ ih => exact ih.flip
  | row X _ ih => exact X.good ih β1 β2

/-- **A plan for nested rows**, from one end to the other, with ratio `β`. -/
theorem OneSidedNestGood.plan {g : ℝ} (h : OneSidedNestGood G lo hi β S p q g) (β0 : 0 ≤ β) : ∃ T, ModesPlan G (GrowthOk G S lo hi) S p q β T := by
  obtain ⟨κ, u, Y, C, P⟩ := h
  obtain ⟨T, t1, t2⟩ := P.thru S subset_rfl
  refine ⟨T, t1, fun w => (t2 w).1.tour (t2 w).2.1, fun w hw Q hQ => ((t2 w).2.2 hw).trans (mul_le_mul_of_nonneg_left ?_ β0)⟩
  by_cases hpq : p = q
  · subst hpq
    exact (le_trans (by linarith [P.num.1]) (P.gap w hw).1).trans (closed_round_le P.off hw hQ)
  · exact closed_walk_le P.off hpq hw hQ

end Nest

section Rule

variable {I : Instance} {β : ℝ}

theorem oneSidedNest_ratio : 199 / 100 ≤ growthRatio ∧ growthRatio ≤ 2 ∧ 199 / 100 ≤ fullCutsRatio ∧ fullCutsRatio ≤ 2 := by
  unfold growthRatio fullCutsRatio; norm_num

/-- The graph with its announced intervals consists of nested rows of this file from `s` to `t`. -/
def OneSidedNestNested (β : ℝ) (K : Known) : Prop := ∃ H, OneSidedNest K.G K.lo K.hi β Finset.univ K.s K.t H

theorem oneSidedNest_global {K : Known} (h : OneSidedNestNested β K) (β1 : 199 / 100 ≤ β) (β2 : β ≤ 2) : ∃ T, ModesGlobal K β T := by
  obtain ⟨H, h⟩ := h
  obtain ⟨T, hT⟩ := (h.good β1 β2).plan (by linarith)
  have hR : BranchLink K.G Finset.univ = K.G.Adj := by
    funext a b; simp [BranchLink]
  have hM : ∀ T, IsTour K T ↔ ModesTour K.G Finset.univ K.s K.t T := fun T =>
    ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩, fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
  exact ⟨T, hT.online, fun w => (hM _).2 (hT.tour w), fun w hw P hP => hT.cost w (fun a b hab => hw _ hab.1) P ((hM P).1 hP)⟩

/-- **Rows with one-sided inner cuts, nested to any depth**: `growthRule` has ratio at most `2 - 1/10000`, for all true weights, all lengths and all depths. -/
theorem oneSidedNest_nested (h : OneSidedNestNested growthRatio I.known) : ratio growthRule I ≤ 2 - 1 / 10000 :=
  ((growthRule_of_plan I).2.2 (oneSidedNest_global h oneSidedNest_ratio.1 oneSidedNest_ratio.2.1)).trans (min_le_right _ _)

/-- **The same with parts of `EstimatesRowLengths` inside** (full, three-link and two-link cuts), if `L ≤ β κ` for each of them: `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`. -/
theorem oneSidedNest_mixed (h : OneSidedNestNested fullCutsRatio I.known) : ratio fullCutsRule I ≤ 2 - 1 / 150000000000 :=
  ((fullCutsRule_of_plan I).2.2 (oneSidedNest_global h oneSidedNest_ratio.2.2.1 oneSidedNest_ratio.2.2.2)).trans (min_le_right _ _)

/-- **The instances of this file, of `EstimatesRowLengths`, of `EstimatesFullCuts` and of `EstimatesOneSided`, all together.** -/
def OneSidedNestAll (K : Known) : Prop := OneSidedNestNested growthRatio K ∨ OneSidedNestNested fullCutsRatio K ∨ RowLengthsNested K ∨ FullCutsNested K ∨ OneSidedTree K

/-- One rule for all of them. -/
theorem oneSidedNest_all (h : OneSidedNestAll I.known) : ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have old : (∃ T, ModesGlobal I.known growthRatio T) → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := fun h =>
    ((fullCutsRule_of_plan I).2.2 (fullCuts_global_mono fullCuts_ratio_bounds.2.2 h)).trans (min_le_right _ _)
  rcases h with h | h | h | h | h | h | ⟨C, hC, h⟩
  exacts [old (oneSidedNest_global h oneSidedNest_ratio.1 oneSidedNest_ratio.2.1), oneSidedNest_mixed h, rowLengths_nested h, fullCuts_nested h, old (oneSided_global h), old (fullCuts_old_global (Or.inr h)), old (oneSided_layout_plan hC h)]

/-- **No family of these instances proves row E2 at `ϑ = 2`**: a bound that some of them force on every strategy is at most `2 - 1/(1.5 · 10^11)`. -/
theorem oneSidedNest_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, OneSidedNestAll I.known ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, h1, h2⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h2.trans (oneSidedNest_all h1)

end Rule

/-! ## The instances exist -/

section Copy

variable {V V' : Type} [DecidableEq V] [DecidableEq V'] {β : ℝ}

theorem OneSidedNest.mem {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S : Finset V} {p q : V} {H : ℝ} (h : OneSidedNest G lo hi β S p q H) : p ∈ S ∧ q ∈ S := by
  induction h with
  | node v => simp
  | old h => exact ⟨h.part.off.memp, h.part.off.memq⟩
  | flip _ ih => exact ih.symm
  | @row N S p q H o k H' X h ih => exact ⟨growth_sub (Nat.zero_le N) S (ih 0 (Nat.zero_le N)).1, growth_sub le_rfl S (ih N le_rfl).1⟩

omit [DecidableEq V] in
/-- The layout as one of `EstimatesOneSided`, with parts that cost nothing. -/
theorem OneSidedNestLayout.old {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o : ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : OneSidedNestLayout G lo hi N S p q H o k H') :
    OneSidedLayout G lo hi N S p q (fun _ => 0) (fun _ => 0) H (fun _ => o) (fun _ => 201 / 100 * o) k H' := by
  have o0 : 0 < o := X.frame.pos 0 X.frame.some
  exact ⟨X.frame, fun _ _ => ⟨by linarith, by linarith⟩, X.high, fun _ _ => Or.inl (by linarith), fun _ _ => Or.inl (by linarith)⟩

/-- A copy of nested rows inside another graph. -/
theorem OneSidedNest.copy (f : V ↪ V') {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} {S : Finset V} {p q : V} {H : ℝ} (h : OneSidedNest G lo hi β S p q H) :
    (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → OneSidedNest G' lo' hi' β (S.map f) (f p) (f q) H := by
  induction h with
  | node v hH => intro _; rw [Finset.map_singleton]; exact .node _ hH
  | old h hβ hL hH =>
    intro hf
    obtain ⟨A', Y', h'⟩ := h.copy f hf
    exact .old h' hβ hL hH
  | flip _ ih => exact fun hf => .flip (ih hf)
  | @row N S p q H o k H' X h ih =>
    intro hf
    have Z := X.old.copy f (fun i hi => (h i hi).mem) hf
    rw [firstLinks_nodes_map]
    exact OneSidedNest.row (p := fun i => f (p i)) (q := fun i => f (q i)) ⟨Z.frame, Z.high, X.kind, fun i h0 h1 e => X.two i h0 h1 (f.injective e)⟩
      fun i hi => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)

end Copy

/-- **A good box** beside cuts of weight `o`: nested rows of this file, all intervals are `[ℓ, u]` with `0 < ℓ ≤ u ≤ 2 ℓ`, and two ports. -/
def OneSidedNestBox (β : ℝ) (X : GrowthBox) (o : ℝ) : Prop :=
  @OneSidedNest X.V X.dec X.G X.lo X.hi β (@Finset.univ X.V X.fin) (X.port false) (X.port true) o ∧
    (∀ a b, X.G.Adj a b → 0 < X.lo s(a, b) ∧ X.lo s(a, b) ≤ X.hi s(a, b) ∧ X.hi s(a, b) ≤ 2 * X.lo s(a, b)) ∧ X.port false ≠ X.port true

/-- **The kinds of the cuts** in a row of `M` boxes: the inner cuts are one-sided, in any order.  The first and the last cut may also be full (there one part is a single node). -/
def OneSidedNestPattern (M : ℕ) (κ : ℕ → MissKind) : Prop := ∀ i ≤ M, (κ i = .full ∧ (i = 0 ∨ i = M)) ∨ (κ i = .into ∧ i < M) ∨ (κ i = .out ∧ 1 ≤ i) ∨ (κ i = .one ∧ 1 ≤ i ∧ i < M)

theorem OneSidedNestPattern.old {M : ℕ} {κ : ℕ → MissKind} (h : OneSidedNestPattern M κ) : OneSidedPattern M κ := fun i hi => by
  rcases h i hi with h | h | h | h
  exacts [Or.inl h.1, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h.2))]

section Boxes

variable {M : ℕ} {X : Fin M → GrowthBox} {β : ℝ}

/-- **A row of good boxes is good**, for every pattern and every length, if the next cuts weigh at least `9/5` as much. -/
theorem oneSidedNest_box {o o' : ℝ} (h : ∀ j, OneSidedNestBox β (X j) o) (h0 : 0 < o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ 1001 / 1000) {κ : ℕ → MissKind} (hκ : OneSidedNestPattern M κ)
    (ho : 9 / 5 * o ≤ o') : OneSidedNestBox β (missBox X o c κ) o' := by
  have co : ∀ e, o ≤ c e * o ∧ c e * o ≤ 1001 / 1000 * o := fun e => ⟨le_mul_of_one_le_left h0.le (hc e).1, mul_le_mul_of_nonneg_right (hc e).2 h0.le⟩
  refine ⟨?_, fun u v huv => ?_, fun h => by cases h⟩
  swap
  · show 0 < mixedGlue (fun j => (X j).lo) (fun e => c e * o) s(u, v) ∧ mixedGlue (fun j => (X j).lo) (fun e => c e * o) s(u, v) ≤ mixedGlue (fun j => (X j).hi) (fun e => 2 * (c e * o)) s(u, v) ∧
      mixedGlue (fun j => (X j).hi) (fun e => 2 * (c e * o)) s(u, v) ≤ 2 * mixedGlue (fun j => (X j).lo) (fun e => c e * o) s(u, v)
    rcases miss_adj_sub (show missAdj X κ u v from huv) with ⟨j, x, y, rfl, rfl, hxy⟩ | ⟨-, -, hh⟩
    · rw [mixedGlue_in, mixedGlue_in]; exact (h j).2.1 x y hxy
    · have ne : growthPos u ≠ growthPos v := by omega
      rw [mixedGlue_out _ _ ne, mixedGlue_out _ _ ne]
      have := (co s(u, v)).1
      exact ⟨by linarith, by linarith, le_rfl⟩
  let fR : Fintype (GrowthSum X) := (missBox X o c κ).fin
  let dR : DecidableEq (GrowthSum X) := (missBox X o c κ).dec
  let G : SimpleGraph (GrowthSum X) := (missBox X o c κ).G
  let l : Sym2 (GrowthSum X) → ℝ := mixedGlue (fun j => (X j).lo) fun e => c e * o
  let u' : Sym2 (GrowthSum X) → ℝ := mixedGlue (fun j => (X j).hi) fun e => 2 * (c e * o)
  let S : ℕ → Finset (GrowthSum X) := fun i => Finset.univ.filter fun u : GrowthSum X => growthPos (X := X) u = i
  have hS : ∀ i u, u ∈ S i ↔ growthPos u = i := fun i u => by simp [S]
  have parts : ∀ i ≤ M + 1, OneSidedNest G l u' β (S i) (firstDoor X false i) (firstDoor X true i) o := fun i hi => by
    rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
    · have e : S 0 = {Sum.inl false} := by
        ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]
      rw [e]; exact .node _ h0.le
    · have e : S (M + 1) = {Sum.inl true} := by
        ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]; exact fun h => absurd h (Nat.ne_of_lt j.isLt)
      rw [e, firstLinks_door_last, firstLinks_door_last]; exact .node _ h0.le
    · let fj := (X j).fin
      let dj := (X j).dec
      let f : (X j).V ↪ GrowthSum X := ⟨fun x => Sum.inr ⟨j, x⟩, fun x y h => by simpa using h⟩
      have hz := (h j).1.copy f (G' := G) (lo' := l) (hi' := u') fun x _ y _ => by
        refine ⟨⟨fun hh => ?_, fun hh => Or.inl ⟨j, x, y, rfl, rfl, hh⟩⟩, fun _ => ⟨mixedGlue_in _ _ j x y, mixedGlue_in _ _ j x y⟩⟩
        rcases miss_adj_sub (show missAdj X κ _ _ from hh) with ⟨j', x', y', e1, e2, e3⟩ | ⟨-, -, e3⟩
        · have e1 : (⟨j, x⟩ : Σ j, (X j).V) = ⟨j', x'⟩ := Sum.inr.inj e1
          have e2 : (⟨j, y⟩ : Σ j, (X j).V) = ⟨j', y'⟩ := Sum.inr.inj e2
          cases e1; cases e2; exact e3
        · have : growthPos (f x) = growthPos (f y) := rfl
          omega
      have e : S (j + 1) = Finset.univ.map f := by
        ext u
        simp only [hS, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · rcases u with (_ | _) | ⟨j', x⟩ <;> intro hu
          · exact absurd hu (by simp [growthPos])
          · exact absurd hu (by have := j.isLt; simp only [growthPos]; omega)
          · obtain rfl : j' = j := Fin.ext (by simpa [growthPos] using hu)
            exact ⟨x, rfl⟩
        · rintro ⟨x, rfl⟩; rfl
      rw [e, firstLinks_door_box, firstLinks_door_box]; exact hz
  have base := (firstLinks_box_layout h0 (H := fun _ => o) (fun _ _ => le_rfl) (fun i _ => hS i) (g := (growthRow X o).G) (l := (growthRow X o).lo) (u' := (growthRow X o).hi)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) fun _ _ => rfl).base
  have pos : ∀ {i x y}, i < M + 1 → (x = firstDoor X false i ∨ x = firstDoor X true i) → (y = firstDoor X false (i + 1) ∨ y = firstDoor X true (i + 1)) → growthPos x ≠ growthPos y := fun {i x y} hi hx hy => by
    have px : growthPos x = i := by rcases hx with rfl | rfl <;> exact (firstLinks_door_pos _ hi.le).1
    have py : growthPos y = i + 1 := by rcases hy with rfl | rfl <;> exact (firstLinks_door_pos _ hi).1
    omega
  have K : OneSidedNestLayout G l u' (M + 1) S (firstDoor X false) (firstDoor X true) (fun _ => o) o κ o' := by
    refine ⟨⟨base.some, base.first, base.last, fun _ _ => h0, fun i hi => miss_box_cut_of hκ.old (fun j => (h j).2.2) (fun _ _ => Iff.rfl) (Nat.le_of_lt_succ hi),
      fun i hi x y hx hy _ => ?_, base.apart, fun i j hij hj x hx y hy hxy => base.only i j hij hj x hx y hy (miss_adj_sub hxy), base.heavy, fun _ _ => ho⟩,
      fun i hi x y hx hy _ => ?_, fun i i0 i1 => ?_, fun i i0 i1 e => ?_⟩
    · rw [show l s(x, y) = c s(x, y) * o from mixedGlue_out _ _ (pos hi hx hy)]
      exact (co _).1
    · rw [show u' s(x, y) = 2 * (c s(x, y) * o) from mixedGlue_out _ _ (pos hi hx hy)]
      linarith [(co s(x, y)).2]
    · rcases hκ i (by omega) with h | h | h | h
      exacts [by omega, Or.inl h.1, Or.inr (Or.inl h.1), Or.inr (Or.inr h.1)]
    · exact absurd (miss_door_inj (fun j => (h j).2.2) i0 (by omega) e) (by simp)
  have := OneSidedNest.row K parts
  rwa [firstLinks_box_nodes fun i _ => hS i, firstLinks_door_zero, firstLinks_door_last] at this

end Boxes

theorem OneSidedNestBox.flip {β : ℝ} {X : GrowthBox} {o : ℝ} (h : OneSidedNestBox β X o) : OneSidedNestBox β (oneSidedFlip X) o := by
  let _ : DecidableEq (oneSidedFlip X).V := X.dec
  let _ : Fintype (oneSidedFlip X).V := X.fin
  exact ⟨OneSidedNest.flip h.1, h.2.1, h.2.2.symm⟩

/-- A copy of a good box is an instance of this file. -/
theorem OneSidedNestBox.chain {β : ℝ} {X : GrowthBox} {o : ℝ} (h : OneSidedNestBox β X o) {m : ℕ} (e : X.V ≃ Fin m) {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ}
    (h1 : ∀ a b, G.Adj (e a) (e b) ↔ X.G.Adj a b) (h2 : ∀ a b, lo s(e a, e b) = X.lo s(a, b) ∧ hi s(e a, e b) = X.hi s(a, b)) :
    OneSidedNest G lo hi β Finset.univ (e (X.port false)) (e (X.port true)) o := by
  let fX := X.fin
  let dX := X.dec
  simpa using h.1.copy e.toEmbedding (G' := G) (lo' := lo) (hi' := hi) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩

/-! ### Trees of rows, and levels -/

/-- **Trees of rows with one-sided inner cuts.**  `OneSidedNestTree o' X`: the box `X` may stand beside cuts of weight `o'`.  A box is a row of any number `M` of boxes (`M = 0`: a single link), which may have different lengths, depths and weights; its cuts
have the weight `o` with `9/5 o ≤ o'`, and any `OneSidedNestPattern`.  Every link has a lower end of its own in `[o, 1001/1000 o]`, and twice that as upper end.  A box may be read from its other end. -/
inductive OneSidedNestTree : ℝ → GrowthBox → Prop
  | flip {o : ℝ} {X : GrowthBox} (h : OneSidedNestTree o X) : OneSidedNestTree o (oneSidedFlip X)
  | row {M : ℕ} {X : Fin M → GrowthBox} {o o' : ℝ} (h0 : 0 < o) (h : ∀ j, OneSidedNestTree o (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ 1001 / 1000) {κ : ℕ → MissKind} (hκ : OneSidedNestPattern M κ)
      (ho : 9 / 5 * o ≤ o') : OneSidedNestTree o' (missBox X o c κ)

theorem OneSidedNestTree.good {β o : ℝ} {X : GrowthBox} (h : OneSidedNestTree o X) : OneSidedNestBox β X o := by
  induction h with
  | flip _ ih => exact ih.flip
  | row h0 _ hc hκ ho ih => exact oneSidedNest_box ih h0 hc hκ ho

/-- **Item (1)**: rows with one-sided inner cuts, nested to any depth, of any lengths, with growth at least `9/5`.  The box is an instance of the model with `ϑ = 2`, and `growthRule` has ratio at most `2 - 1/10000` on it for all true weights. -/
theorem oneSidedNest_tree {o : ℝ} {X : GrowthBox} (h : OneSidedNestTree o X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio growthRule I ≤ 2 - 1 / 10000 := by
  have hX := h.good (β := growthRatio)
  have link : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b) := by
    clear hX
    induction h with
    | flip _ ih => exact ih
    | row => exact rowLengths_link _ _ _
  refine ⟨miss_known_of hX.2.1 hX.2.2 (fun e _ _ _ h1 h3 _ => ((hX.chain e h1 h3).good oneSidedNest_ratio.1 oneSidedNest_ratio.2.1).plan (by linarith [oneSidedNest_ratio.1])) link, fun I hI => oneSidedNest_nested ⟨o, ?_⟩⟩
  obtain ⟨e, h1, h2, h3, h4⟩ := hI
  rw [h3, h4]
  exact hX.chain e h1 h2

/-- **Levels.**  Level `0` is a single link `[1, 2]`.  A box of level `n + 1` is a row of any number `M ≥ 1` of boxes of level `n`, which may differ, with cuts of weight `o n`; each row has its own length and its own pattern. -/
inductive OneSidedNestLevels (o : ℕ → ℝ) : ℕ → GrowthBox → Prop
  | zero : OneSidedNestLevels o 0 oneSidedBase
  | flip {n : ℕ} {X : GrowthBox} (h : OneSidedNestLevels o n X) : OneSidedNestLevels o n (oneSidedFlip X)
  | succ {n M : ℕ} (hM : 1 ≤ M) {X : Fin M → GrowthBox} (h : ∀ j, OneSidedNestLevels o n (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ 1001 / 1000) {κ : ℕ → MissKind} (hκ : OneSidedNestPattern M κ) :
      OneSidedNestLevels o (n + 1) (missBox X (o n) c κ)

section Levels

variable {o : ℕ → ℝ} {n : ℕ} {X : GrowthBox}

theorem OneSidedNestLevels.tree (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (h : OneSidedNestLevels o n X) : OneSidedNestTree (o n) X := by
  induction h with
  | zero => exact .row one_pos (fun j => j.elim0) (fun _ => by norm_num) (fun i hi => Or.inl ⟨rfl, Or.inl (Nat.le_zero.1 hi)⟩) (by linarith)
  | flip _ ih => exact .flip ih
  | @succ n _ _ _ _ _ hc _ hκ ih => exact .row (rowLengths_pos h0 h1 n) ih hc hκ (h1 n)

/-- Each of these levels is one of `EstimatesOneSided`, for some bound `m` on the lengths; there the growth had to be at least `11/2 (m + 1)`. -/
theorem OneSidedNestLevels.old (h : OneSidedNestLevels o n X) : ∃ m, OneSidedLevels m o n X := by
  have mono : ∀ {m m' n X}, m ≤ m' → OneSidedLevels m o n X → OneSidedLevels m' o n X := fun hm h => by
    induction h with
    | zero => exact .zero
    | flip _ ih => exact .flip ih
    | succ h1 hM _ hc hκ ih => exact .succ h1 (hM.trans hm) ih hc hκ
  induction h with
  | zero => exact ⟨0, .zero⟩
  | flip _ ih => exact ih.imp fun _ h => .flip h
  | @succ n M hM X _ c hc κ hκ ih =>
    choose m hm using ih
    exact ⟨max M (Finset.univ.sup m), .succ hM (le_max_left _ _) (fun j => mono ((Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)) (hm j)) hc hκ.old⟩

/-- **Item (1), levels**: any depth, rows of any lengths, one-sided inner cuts in any order, any growth `≥ 9/5`.  Each box of level `n` is an instance with `ϑ = 2` and at least `n + 2` nodes, on which `growthRule` has ratio at most `2 - 1/10000` for all true weights. -/
theorem oneSidedNest_levels (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (h : OneSidedNestLevels o n X) : MixedSolved n X := by
  obtain ⟨⟨K, h2, h3⟩, h4⟩ := oneSidedNest_tree (h.tree h0 h1)
  refine ⟨⟨K, h2, h3, ?_⟩, h4⟩
  obtain ⟨e, -⟩ := h2
  obtain ⟨m, hm⟩ := h.old
  have := oneSidedLevels_card hm
  rwa [Nat.card_congr e, Nat.card_fin] at this

/-- **All lengths and all patterns occur side by side, at every depth**: for any lengths `ℓ 0, …, ℓ (M - 1) ≥ 1`, any pattern `r j` in row `j` and any pattern `κ` of the cuts between the rows, there is a box of level `n + 2` with these rows as its boxes.  It is
solved, and its cuts have the kinds `κ`. -/
theorem oneSidedNest_exists (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (n : ℕ) {M : ℕ} (hM : 1 ≤ M) (ℓ : Fin M → ℕ) (hℓ : ∀ j, 1 ≤ ℓ j) (r : Fin M → ℕ → MissKind) (hr : ∀ j, OneSidedNestPattern (ℓ j) (r j))
    {κ : ℕ → MissKind} (hκ : OneSidedNestPattern M κ) :
    ∃ Y : ∀ j, Fin (ℓ j) → GrowthBox, (∀ j i, OneSidedNestLevels o n (Y j i)) ∧ MixedSolved (n + 2) (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) (r j)) (o (n + 1)) (fun _ => 1) κ) ∧
      ∀ i ≤ M, MissCut (missBox (fun j => missBox (Y j) (o n) (fun _ => 1) (r j)) (o (n + 1)) (fun _ => 1) κ).G (firstDoor _ false) (firstDoor _ true) i (κ i) := by
  have one : ∀ {α : Type} (_ : α), (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1001 / 1000 := fun _ => by norm_num
  have ex : ∀ n, ∃ X, OneSidedNestLevels o n X := fun n => by
    induction n with
    | zero => exact ⟨_, .zero⟩
    | succ n ih =>
      obtain ⟨X, hX⟩ := ih
      exact ⟨_, .succ le_rfl (X := fun _ : Fin 1 => X) (fun _ => hX) (c := fun _ => 1) one (κ := fun _ => .full) fun i hi => Or.inl ⟨rfl, by omega⟩⟩
  obtain ⟨X, hX⟩ := ex n
  have low : ∀ j, OneSidedNestLevels o (n + 1) (missBox (fun _ : Fin (ℓ j) => X) (o n) (fun _ => 1) (r j)) := fun j => .succ (hℓ j) (fun _ => hX) one (hr j)
  exact ⟨fun _ _ => X, fun _ _ => hX, oneSidedNest_levels h0 h1 (.succ hM low one hκ), fun i hi => miss_box_cut_of hκ.old (fun j => ((low j).tree h0 h1).good (β := 2).2.2) (fun _ _ => Iff.rfl) hi⟩

end Levels

/-! ## Rows with full, three-link and two-link cuts inside rows with one-sided cuts -/

section Open

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {β : ℝ}

/-- **Part of item (2)**: a row of at least `50` cuts of the kinds of `EstimatesRowLengths` (full, three links, pairs, in any order) may be a part of the rows of this file, if two closed tours save at most `2/5 o` at each of its parts (`-d ≤ κ i`, `d ≤ 2/5 o`).
The parts of `EstimatesRowLengths` save at most the least weight of the cuts beside them, so this holds if that is at most `2/5 o`: a constant, whatever the lengths are. -/
theorem oneSidedNest_open {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g κ H : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {o t : ℝ} {k : ℕ → MissKind} {H' d : ℝ}
    (X : ThreeLayout G lo hi N S p q H (fun _ => o) (fun _ => t) k H') (h : ∀ i, i ≤ N → RowLengthsNest G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) (H i) (Y i)) (up : t ≤ 201 / 100 * o) (hN : 50 ≤ N)
    (d0 : 0 ≤ d) (hd : d ≤ 2 / 5 * o) (hκ : ∀ i ≤ N, -d ≤ κ i) (hg : ∀ i ≤ N, 0 ≤ rowLengthsGain o t (L i) (g i)) (hβ : fullCutsRatio ≤ β) : OneSidedNest G lo hi β (growthNodes N S) (p 0) (p N) H' := by
  have F := X.frame
  have o0 : 0 < o := F.pos 0 F.some
  have cap : 9 / 5 * o ≤ H' := F.cap 0 F.some
  have t0 : 2 * o ≤ t := (X.up 0 F.some).1
  have n0 : (50 : ℝ) ≤ N := by exact_mod_cast hN
  have No : 50 * o ≤ N * o := mul_le_mul_of_nonneg_right n0 o0.le
  have Nd : (N : ℝ) * d ≤ 2 / 5 * (N * o) := by have := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) N); linarith
  have Nt : (N : ℝ) * (t - o) ≤ 101 / 100 * (N * o) := by have := mul_le_mul_of_nonneg_left (by linarith : t - o ≤ 101 / 100 * o) (Nat.cast_nonneg (α := ℝ) N); linarith
  have Nt0 : 0 ≤ (N : ℝ) * (t - o) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have bonus : 0 ≤ (∑ j ∈ Finset.range N, fullCutsBonus (k j)) * o := mul_nonneg (Finset.sum_nonneg fun j _ => fullCuts_bonus_nonneg _) o0.le
  have loss : ∑ j ∈ Finset.range (N + 1), max 0 (-κ j) ≤ (N + 1) * d := by
    have := Finset.sum_le_card_nsmul (Finset.range (N + 1)) (fun j => max 0 (-κ j)) d fun j hj => max_le d0 (by linarith [hκ j (by have := Finset.mem_range.1 hj; omega)])
    rw [Finset.card_range, nsmul_eq_mul] at this
    exact_mod_cast this
  have R := RowLengthsNest.light (g' := 0) (κ' := N * o - (N + 1) * d - 4 * o) (L' := N * (t - o) + N * o / 50000000000) X h up le_rfl
    (Finset.sum_nonneg fun j hj => hg j (Finset.mem_range.1 hj).le) (Finset.sum_nonneg fun j hj => hg (j + 1) (Finset.mem_range.1 hj)) (by linarith) (by linarith) (by linarith) (Or.inr (by linarith))
  refine .old R hβ ?_ (by linarith)
  unfold fullCutsRatio at hβ
  have := mul_le_mul_of_nonneg_right (by linarith : 199 / 100 ≤ β) (by linarith : 0 ≤ N * o - (N + 1) * d - 4 * o)
  linarith

end Open

end MobilityMatters.Survey.OnlineExploration.EstimatesOneSidedNest
