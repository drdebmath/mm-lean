module

public import MobilityMatters.Formalization.Bound.OnlineExploration.Cycles
public import MobilityMatters.Survey.OnlineExploration.CycleWalks
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# Online exploration, variant `cycles`: the ratio of a deterministic agent is `(1 + √3)/2`

The four rows of the variant "Weighted cycles" over the model `model_cycles`: a deterministic agent
on a weighted cycle revealed on visiting, cost `ALG/OPT` on the cycles with `OPT > 0`.

## The upper bound ([Baligacs2026Randomization] Section 5, pp. 15-16)

* `heavy` is HeavyTest (Definition 5, p. 6) in single steps along edges: it starts with the lighter
  edge and keeps its direction of travel, except at a newly visited node where the rule `Turn` holds:
  turn back iff `b > √3·a + d`, and at the last node iff `a ≤ d`.
* `Inv` is the invariant at newly visited nodes: `C - a ≤ (√3 - 1)·d` (Lemma 15 for `α = √3`), and,
  for an edge heavier than all the others together, a bound on the cost for each place it can be in.
* `CycleWalks.tour_lower` (shared file `CycleWalks.lean`): a tour crosses every edge, or crosses all
  edges but one at least twice.  This is the half of Fact 1 of [Miyazaki2009Restricted], p. 1621,
  that the upper bound needs.
* `heavy_competitive`: `heavy` explores every weighted cycle and `ALG ≤ (1 + √3)/2 · OPT`.

## The lower bound ([Miyazaki2009Restricted] Theorem 1, pp. 1621-1622)

* `run_congr`: two cycles that agree at the nodes visited so far give the same run.
* `adversary`: the first two edges have weight `1`, and so have the edges ahead, up to node `m`; the
  edge after node `m` has weight `√3·m`.  The unseen weights depend on where the agent first goes to
  the other side: before node `m` (`gA`), at node `m` (`gC`), or not before the heavy edge (`gB`).

## Declared deviations

* `heavy` is not the definition `heavyTest` of `Assemble/OnlineExploration/WeightedCycles.lean`.  The
  rule at a new node before the last one is the same.  On the way back, `heavyTest` chooses again at
  every node the neighbour on a shortest explored path with the least label, so an edge of weight `0`
  may be crossed back and forth; `heavy` chooses the direction once.  No theorem about `heavyTest` is
  claimed here.
* [Miyazaki2009Restricted] proves its Theorem 2 with the algorithm DIST (p. 1622), which is not
  formalised.  The row asks for some algorithm with this ratio, and `heavy` is one.
* The adversary uses a fixed number `m + 3` of nodes: the paper's smaller cycles are filled up with
  edges of weight `0`, and its weight `μ < 1` is `0`.  The model allows weights `≥ 0`, as the paper
  does (p. 1621).

## Table

| Source | Lean name | Status |
|---|---|---|
| [Miyazaki2009Restricted] Theorem 2, p. 1623 (the ratio, not the algorithm DIST) | `obligation_Miyazaki2009Restricted_cycles_0` | PROVED |
| [Baligacs2026Randomization] Theorem 1, p. 3; Corollary 14, p. 15 | `heavy_competitive`, `obligation_Baligacs2026Randomization_cycles_1` | PROVED |
| [Miyazaki2009Restricted] Theorem 1, p. 1621 | `adversary`, `obligation_lb_Miyazaki2009Restricted_cycles_0` | PROVED |
| survey row: the ratio is optimal | `obligation_optimal_time_cycles` | PROVED |
| [Miyazaki2009Restricted] algorithm DIST, p. 1622 | none | NOT STATED |
| [Baligacs2026Randomization] Theorem 13 for general `α`, `β`, p. 15 | none | NOT STATED |
-/

namespace MobilityMatters.Survey.OnlineExploration.Rows.Cycles

open MobilityMatters.Formalization
open MobilityMatters.Assemble.OnlineExploration.WeightedCycles
open MobilityMatters.Survey.OnlineExploration.Common
open MobilityMatters.Survey.OnlineExploration.VisitingModels
open MobilityMatters.Survey.OnlineExploration.CycleWalks
open SimpleGraph
open Classical

/-! ## The algorithm -/

/-- **The rule of HeavyTest** at a newly visited node: with `a = behind toStart`,
`a + d = behind toNew` and `b` the weight of the edge ahead, turn back iff `b > √3·a + d`; at the last
node, turn back iff `a ≤ d`. -/
def Turn (v : View) : Prop :=
  if chain v v.cur v.prev (toNew v) = v.cur then 2 * behind v (toStart v) ≤ behind v (toNew v)
  else (Real.sqrt 3 - 1) * behind v (toStart v) + behind v (toNew v) <
    v.wt v.cur (other v v.cur v.prev)

/-- **HeavyTest, one edge at a time**: start with the lighter edge; keep the direction of travel,
except at a newly visited node where `Turn` holds. -/
noncomputable def heavy : Algorithm where
  next v :=
    if v.walk.length ≤ 1 then v.lighter
    else if v.cur ∉ v.walk.dropLast ∧ Turn v then some v.prev
    else some (other v v.cur v.prev)

section Ring

open Fin.NatCast Fin.CommRing

variable {m : ℕ} {w : Sym2 (Fin (m + 3)) → ℝ} {s c : Fin (m + 3)} {label : Fin (m + 3) → ℕ}
  {hinj : Function.Injective label} {hw : ∀ e, 0 ≤ w e}

section Facts

set_option linter.unusedSectionVars false

variable {q t : ℕ} {h : List (Fin (m + 3))} (H : St s c q t h)

include H

/-- The rule at the last node. -/
theorem St.turn_last (hq : t = q + 2) : Turn ((cyc label hinj w hw s).view h) ↔
    2 * S w s c (q + 1) ≤ S w s c (m + 3) := by
  have h2 := H.le
  unfold Turn
  rw [ite_eq_left, H.toStart, H.toNew, H.behind_start, H.behind_new, show t - 1 = q + 1 by omega]
  · constructor <;> intro h <;> linarith
  · rw [H.toNew, H.chain _ le_rfl, H.cur, bpos' s c (by omega) (by omega)]
    congr 2; omega

/-- The rule at the other nodes. -/
theorem St.turn_mid (hq : q + 2 < t) : Turn ((cyc label hinj w hw s).view h) ↔
    Real.sqrt 3 * S w s c (q + 1) + (S w s c (m + 3) - S w s c (t - 1)) < f w s c (q + 1) := by
  have h2 := H.le
  unfold Turn
  rw [ite_eq_right, H.toStart, H.toNew, H.behind_start, H.behind_new, H.ahead, H.cur]
  · rw [wt_view w label hinj hw H.hc h _ H.mem_cur]
    constructor <;> intro h <;> linarith
  · rw [H.toNew, H.chain _ le_rfl, H.cur, bpos' s c (by omega) (by omega)]
    intro h3
    have := pos_inj' H.hc (by omega) (by omega) (by omega) (hinj h3)
    omega

/-- At a state `H : St s c q t h` (the agent has just visited a new node at position `q + 1` in direction `c`), if the turn rule `hT : Turn ((cyc label hinj w hw s).view h)` holds, then `heavy` steps back: its next node is the label of the position one step further in direction `-c`, namely `label (pos s (-c) (m + 3 - (q + 1) + 1))`. The `H` hypothesis supplies that the current node is new and the walk is longer than one step, so the turn branch of `heavy.next` is taken. -/
theorem St.next_turn (hT : Turn ((cyc label hinj w hw s).view h)) :
    heavy.next ((cyc label hinj w hw s).view h) =
      some (label (pos s (-c) (m + 3 - (q + 1) + 1))) := by
  have h1 := H.lt
  have h2 := H.le
  simp only [heavy]
  rw [ite_eq_right H.long, ite_eq_left ⟨H.new, hT⟩, H.prev, bpos s c (by omega) (by omega)]; rfl

/-- At a state `H : St s c q t h` (the agent has just visited a new node at position `q + 1` in direction `c`), if the turn rule fails, `hT : ¬ Turn ((cyc label hinj w hw s).view h)`, then `heavy` continues ahead: its next node is the label of the next position in direction `c`, namely `label (pos s c (q + 1 + 1))`. The `H` hypothesis supplies that the walk is longer than one step, so the non-turn branch of `heavy.next` is taken. -/
theorem St.next_ahead (hT : ¬ Turn ((cyc label hinj w hw s).view h)) :
    heavy.next ((cyc label hinj w hw s).view h) = some (label (pos s c (q + 1 + 1))) := by
  simp only [heavy]
  rw [ite_eq_right H.long, ite_eq_right (fun h => hT h.2), H.ahead]

end Facts

/-! ## Marching in one direction -/

/-- **The march**: after the first step the agent keeps its direction through visited nodes. -/
theorem march {k i J : ℕ} {h : List (Fin (m + 3))} {d : Fin (m + 3)} (hd : d = 1 ∨ d = -1)
    (hrun : run heavy (cyc label hinj w hw s) k = h) (hh : ∃ l, h = s :: l)
    (hl : h.getLastD s = pos s d i)
    (hnext : heavy.next ((cyc label hinj w hw s).view h) = some (label (pos s d (i + 1))))
    (hold : ∀ x, 1 ≤ x → x < J → pos s d (i + x) ∈ h)
    (hnd : ∀ x < J, pos s d (i + x) ≠ s ∨ ∃ v, v ∉ h) :
    ∀ x ≤ J, run heavy (cyc label hinj w hw s) (k + x) = h ++ way s d i x := by
  intro x
  induction x with
  | zero => intro _; simpa [way] using hrun
  | succ x ih =>
    intro hx
    have hr := ih (by omega)
    have hnD : ¬ Done (cyc label hinj w hw s) (h ++ way s d i x) :=
      way_not_done hl hold hnd x (by omega)
    have hN : heavy.next ((cyc label hinj w hw s).view (h ++ way s d i x)) =
        some (label (pos s d (i + x + 1))) := by
      cases x with
      | zero => simpa [way] using hnext
      | succ x =>
        obtain ⟨h1, h2, h3⟩ := way_view (w := w) (hw := hw) (hinj := hinj) hd hh hl
          (hold (x + 1) (by omega) (by omega))
        simp only [heavy]
        rw [ite_eq_right h1, ite_eq_right (fun h => h.1 h2)]
        exact congrArg some h3
    have e : run heavy (cyc label hinj w hw s) (k + (x + 1)) = move (cyc label hinj w hw s)
        (heavy.next ((cyc label hinj w hw s).view (run heavy (cyc label hinj w hw s) (k + x))))
        (run heavy (cyc label hinj w hw s) (k + x)) := rfl
    rw [e, hr, hN, way_succ, ← List.append_assoc]
    refine move_some (I := cyc label hinj w hw s) hnD ?_
    show (cycleGraph (m + 3)).Adj ((h ++ way s d i x).getLastD s) _
    rw [way_last hl]
    exact adj_pos hd (i + x)

/-! ## The analysis of HeavyTest -/

/-- The bound on the cost `C` so far ([Baligacs2026Randomization] Lemma 15), and where an edge `z`
heavier than all the others together can be. -/
def Inv (w : Sym2 (Fin (m + 3)) → ℝ) (s c : Fin (m + 3)) (q t : ℕ) (C : ℝ) : Prop :=
  C ≤ S w s c (q + 1) + (Real.sqrt 3 - 1) * (S w s c (m + 3) - S w s c (t - 1)) ∧
  ∀ z < m + 3, S w s c (m + 3) < 2 * f w s c z →
    (q + 1 ≤ z ∧ z < t - 1) ∨
    (z = t - 1 ∧ C - S w s c (q + 1) ≤ (Real.sqrt 3 - 1) * (S w s c (m + 3) - f w s c z) +
      2 * (S w s c (m + 3) - S w s c t)) ∨
    (z < q + 1 ∧ C - S w s c (q + 1) + S w s c (m + 3) ≤
      (Real.sqrt 3 + 1) * (S w s c (m + 3) - f w s c z))

/-- The run finishes, with a cost bounded by the two lower bounds on the optimum. -/
def Good (label : Fin (m + 3) → ℕ) (hinj : Function.Injective label)
    (w : Sym2 (Fin (m + 3)) → ℝ) (hw : ∀ e, 0 ≤ w e) (s c : Fin (m + 3)) : Prop :=
  ∃ K, Done (cyc label hinj w hw s) (run heavy (cyc label hinj w hw s) K) ∧
    walkWeight w (run heavy (cyc label hinj w hw s) K) ≤
      (1 + Real.sqrt 3) / 2 * S w s c (m + 3) ∧
    ∀ z < m + 3, S w s c (m + 3) < 2 * f w s c z →
      walkWeight w (run heavy (cyc label hinj w hw s) K) ≤
        (Real.sqrt 3 + 1) * (S w s c (m + 3) - f w s c z)

/-- `Good` is symmetric in the direction: if `h : Good label hinj w hw s (-c)`, i.e. `heavy` starting from `s` in direction `-c` finishes with the two cost bounds in the definition of `Good`, then the same holds in direction `c`. The finishing time and the total-cost bound are unchanged (the two directions traverse the same cycle, `S_total`); only the bound for a heavy edge `z` is reindexed, replacing `z` by `m + 2 - z` and using `f_neg` to translate edge weights between directions. -/
theorem Good.of_neg (h : Good label hinj w hw s (-c)) : Good label hinj w hw s c := by
  obtain ⟨K, h1, h2, h3⟩ := h
  rw [S_total] at h2 h3
  refine ⟨K, h1, h2, fun z hz hh => ?_⟩
  have h4 := h3 (m + 2 - z) (by omega)
  rw [f_neg w s c (by omega), show m + 2 - (m + 2 - z) = z by omega] at h4
  exact h4 hh

/-- Basic facts about `√3` used throughout the analysis: `1 < Real.sqrt 3`, `Real.sqrt 3 < 2`, and `Real.sqrt 3 * Real.sqrt 3 = 3`. No hypotheses; the first two follow from the defining characterisations of `Real.sqrt`, the third from `Real.mul_self_sqrt`. -/
theorem sqrt3_facts : 1 < Real.sqrt 3 ∧ Real.sqrt 3 < 2 ∧ Real.sqrt 3 * Real.sqrt 3 = 3 := by
  refine ⟨?_, ?_, Real.mul_self_sqrt (by norm_num)⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- The base case of the induction on the unexplored gap: if `H : St s c q (q + 2) h` says the agent has just visited a new node at position `q + 1` in direction `c` and the next unvisited position is `q + 2` (so `t - 1 = q + 1`), `hrun` says the run of `heavy` on `cyc label hinj w hw s` reaches `h` at step `k`, and `hI : Inv w s c q (q + 2) (walkWeight w h)` gives the cost bound so far together with the placement bounds for a heavy edge, then `Good label hinj w hw s c` holds: the run finishes and meets both cost bounds in `Good`. The proof marches back or ahead from `h` according as `Turn` holds at `h` (`St.turn_last`). -/
theorem good_of_last {k : ℕ} {q : ℕ} {h : List (Fin (m + 3))} (H : St s c q (q + 2) h)
    (hrun : run heavy (cyc label hinj w hw s) k = h) (hI : Inv w s c q (q + 2) (walkWeight w h)) :
    Good label hinj w hw s c := by
  obtain ⟨r1, r2, r3⟩ := sqrt3_facts
  obtain ⟨hC, hz⟩ := hI
  have hle := H.le
  have hall : ∀ v, v ∈ h := by
    intro v
    obtain ⟨j, hj, rfl⟩ := exists_pos (s := s) H.hc v
    rw [H.vis j hj.le]; omega
  obtain ⟨l, hhl⟩ := H.head
  have hlast := H.last
  have ha0 := S_mono w s c hw (Nat.zero_le (q + 1))
  have haL := S_mono w s c hw (show q + 1 ≤ m + 3 by omega)
  rw [S_zero] at ha0
  have hq2 : q + 2 - 1 = q + 1 := by omega
  rw [hq2] at hC hz
  have hS2 : S w s c (q + 2) = S w s c (q + 1) + f w s c (q + 1) := S_succ w s c (q + 1)
  by_cases hT : Turn ((cyc label hinj w hw s).view h)
  · have hT' := (St.turn_last H rfl).1 hT
    have hlast' : h.getLastD s = pos s (-c) (m + 3 - (q + 1)) := by
      rw [hlast]
      have := bpos s c (show q + 1 ≤ m + 3 by omega) (Nat.zero_le _)
      simpa using this.symm
    have hm := march (J := q + 1) (neg_dir H.hc) hrun H.head hlast' (St.next_turn H hT)
      (fun x _ hx => H.old x (by omega))
      (fun x hx => Or.inl (by
        rw [bpos s c (by omega) hx.le]
        exact pos_ne_start H.hc (by omega) (by omega))) (q + 1) le_rfl
    have hw' := ww_way (w := w) l (by rw [← hhl]; exact hlast') (q + 1)
    rw [← hhl] at hw'
    have hb := back_sum w s c (show q + 1 ≤ m + 3 by omega) 0
    rw [S_zero, add_zero, add_zero] at hb
    rw [hb] at hw'
    refine ⟨k + (q + 1), ?_, ?_, ?_⟩
    · rw [hm]
      refine ⟨?_, fun v => List.mem_append_left _ (hall v)⟩
      show (h ++ way s (-c) (m + 3 - (q + 1)) (q + 1)).getLastD s = s
      rw [way_last hlast', bpos s c (by omega) le_rfl, Nat.sub_self, pos_zero]
    · rw [hm, hw']
      nlinarith [mul_nonneg (show 0 ≤ 3 - Real.sqrt 3 by linarith)
        (show 0 ≤ S w s c (m + 3) - 2 * S w s c (q + 1) by linarith)]
    · intro z hzn hzh
      rw [hm, hw']
      rcases hz z hzn hzh with h1 | ⟨rfl, h1⟩ | ⟨-, h1⟩
      · omega
      · rw [hS2] at h1; nlinarith
      · linarith
  · have hT' : S w s c (m + 3) < 2 * S w s c (q + 1) := by
      by_contra h1; exact hT ((St.turn_last H rfl).2 (not_lt.1 h1))
    have hm := march (J := m + 3 - (q + 1)) H.hc hrun H.head hlast (St.next_ahead H hT)
      (fun x _ _ => hall _)
      (fun x hx => Or.inl (pos_ne_start H.hc (by omega) (by omega))) (m + 3 - (q + 1)) le_rfl
    have hw' := ww_way (w := w) l (by rw [← hhl]; exact hlast) (m + 3 - (q + 1))
    rw [← hhl, sum_shift, show q + 1 + (m + 3 - (q + 1)) = m + 3 by omega] at hw'
    refine ⟨k + (m + 3 - (q + 1)), ?_, ?_, ?_⟩
    · rw [hm]
      refine ⟨?_, fun v => List.mem_append_left _ (hall v)⟩
      show (h ++ way s c (q + 1) (m + 3 - (q + 1))).getLastD s = s
      rw [way_last hlast, show q + 1 + (m + 3 - (q + 1)) = m + 3 by omega, tour_done_last]
    · rw [hm, hw']
      nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 3 - 1 by linarith)
        (show 0 ≤ 2 * S w s c (q + 1) - S w s c (m + 3) by linarith)]
    · intro z hzn hzh
      rw [hm, hw']
      rcases hz z hzn hzh with h1 | ⟨rfl, h1⟩ | ⟨-, h1⟩
      · omega
      · rw [hS2] at h1; nlinarith
      · linarith

/-- Induction on the gap `g` between the visited stretches: for every `g`, direction `c`, step `k`, positions `q` and `t` and walk `h`, if `t = q + 2 + g`, `H : St s c q t h` (the agent has just visited a new node at position `q + 1` in direction `c`, with unvisited positions starting at `t`), `hrun` says the run of `heavy` on `cyc label hinj w hw s` reaches `h` at step `k`, and `hI : Inv w s c q t (walkWeight w h)` gives the cost bound so far and the placement bounds for a heavy edge, then `Good label hinj w hw s c` holds. The case `g = 0` is `good_of_last`; for `g + 1` the proof takes one step or marches back according as `Turn` holds (`St.turn_mid`, `St.next_turn`, `St.next_ahead`), advances the state with `H.next`, and applies the induction hypothesis. -/
theorem good_of_state : ∀ (g : ℕ) (c : Fin (m + 3)) (k q t : ℕ) (h : List (Fin (m + 3))),
    t = q + 2 + g → St s c q t h → run heavy (cyc label hinj w hw s) k = h →
    Inv w s c q t (walkWeight w h) → Good label hinj w hw s c := by
  intro g
  induction g with
  | zero =>
    rintro c k q t h rfl H hrun hI
    exact good_of_last H hrun hI
  | succ g ih =>
    intro c k q t h ht H hrun hI
    obtain ⟨r1, r2, r3⟩ := sqrt3_facts
    obtain ⟨hC, hz⟩ := hI
    have hle := H.le
    obtain ⟨l, hhl⟩ := H.head
    have hlast := H.last
    have ha0 := S_mono w s c hw (Nat.zero_le (q + 1))
    rw [S_zero] at ha0
    have hS2 : S w s c (q + 2) = S w s c (q + 1) + f w s c (q + 1) := S_succ w s c (q + 1)
    have hSt := S_mono w s c hw (show q + 2 ≤ t - 1 by omega)
    have hSn := S_mono w s c hw (show t - 1 ≤ m + 3 by omega)
    have hb0 : 0 ≤ f w s c (q + 1) := hw _
    by_cases hT : Turn ((cyc label hinj w hw s).view h)
    · have hT' := (St.turn_mid H (by omega)).1 hT
      have hlast' : h.getLastD s = pos s (-c) (m + 3 - (q + 1)) := by
        rw [hlast]
        have := bpos s c (show q + 1 ≤ m + 3 by omega) (Nat.zero_le _)
        simpa using this.symm
      have hm := march (J := q + 1 + (m + 4 - t)) (neg_dir H.hc) hrun H.head hlast'
        (St.next_turn H hT) (fun x _ hx => H.old x hx)
        (fun x hx => Or.inr ⟨pos s c (t - 1), by rw [H.vis _ (by omega)]; omega⟩)
        (q + 1 + (m + 4 - t)) le_rfl
      have hw' := ww_way (w := w) l (by rw [← hhl]; exact hlast') (q + 1 + (m + 4 - t))
      rw [← hhl, back_sum w s c (show q + 1 ≤ m + 3 by omega), S_neg w s c (by omega),
        show m + 3 - (m + 4 - t) = t - 1 by omega] at hw'
      apply Good.of_neg
      refine ih (-c) _ (m + 3 - t) (m + 2 - q) _ (by omega) ?_ hm ?_
      · refine H.next (l := h ++ way s (-c) (m + 3 - (q + 1)) (q + 1 + (m + 3 - t)))
          (neg_dir H.hc) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
        · rw [show q + 1 + (m + 4 - t) = q + 1 + (m + 3 - t) + 1 by omega, way_succ,
            List.append_assoc]
          congr 3
          rw [show m + 3 - (q + 1) + (q + 1 + (m + 3 - t)) + 1 = m + 3 - t + 1 + (m + 3) by omega,
            pos_per]
        · rw [hhl]; exact ⟨_, rfl⟩
        · rw [way_last hlast', show m + 3 - (q + 1) + (q + 1 + (m + 3 - t)) = m + 3 - t + (m + 3) by
            omega, pos_per]
        · intro v
          rw [List.mem_append]
          refine ⟨?_, Or.inl⟩
          rintro (h1 | h1)
          · exact h1
          · obtain ⟨y, hy, rfl⟩ := mem_way.1 h1
            rw [show m + 3 - (q + 1) + 1 + y = m + 3 - (q + 1) + (1 + y) by omega]
            exact H.old _ (by omega)
        · intro j hj
          rw [pos_neg s c hj, H.vis _ (by omega)]; omega
      · rw [hw']
        have e1 : S w s (-c) (m + 3 - t + 1) = S w s c (m + 3) - S w s c (t - 1) := by
          rw [S_neg w s c (by omega), show m + 3 - (m + 3 - t + 1) = t - 1 by omega]
        have e2 : S w s (-c) (m + 2 - q - 1) = S w s c (m + 3) - S w s c (q + 2) := by
          rw [S_neg w s c (by omega), show m + 3 - (m + 2 - q - 1) = q + 2 by omega]
        have e3 : S w s (-c) (m + 2 - q) = S w s c (m + 3) - S w s c (q + 1) := by
          rw [S_neg w s c (by omega), show m + 3 - (m + 2 - q) = q + 1 by omega]
        unfold Inv
        rw [e1, e2, e3, S_total]
        refine ⟨?_, ?_⟩
        · rw [hS2]
          nlinarith [mul_pos (show 0 < Real.sqrt 3 - 1 by linarith) (sub_pos.2 hT')]
        · intro z' hz' hh
          obtain ⟨z, hzz, hzn⟩ : ∃ z, z' = m + 2 - z ∧ z < m + 3 := ⟨m + 2 - z', by omega, by omega⟩
          subst hzz
          rw [f_neg w s c hz', show m + 2 - (m + 2 - z) = z by omega] at hh ⊢
          rcases hz z hzn hh with ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
          · rcases Nat.eq_or_lt_of_le h1 with h3 | h3
            · subst h3
              right; left
              refine ⟨by omega, ?_⟩
              nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 3 - 1 by linarith)
                (show 0 ≤ S w s c (t - 1) - f w s c (q + 1) by linarith)]
            · left; omega
          · exfalso
            have h3 := S_mono w s c hw (show t - 1 + 1 ≤ m + 3 by omega)
            rw [S_succ, ← h1] at h3
            rw [← h1] at hT' hSt
            nlinarith [mul_nonneg (Real.sqrt_nonneg 3) ha0]
          · exfalso
            have h3 := f_le_S (s := s) (c := c) hw h1
            nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 3 - 1 by linarith) ha0]
    · have hT' : f w s c (q + 1) ≤ Real.sqrt 3 * S w s c (q + 1) +
          (S w s c (m + 3) - S w s c (t - 1)) := by
        by_contra h1; exact hT ((St.turn_mid H (by omega)).2 (not_le.1 h1))
      have hm := march (J := 1) H.hc hrun H.head hlast (St.next_ahead H hT)
        (fun x _ _ => by omega)
        (fun x hx => Or.inr ⟨pos s c (t - 1), by rw [H.vis _ (by omega)]; omega⟩) 1 le_rfl
      have hw' := ww_way (w := w) l (by rw [← hhl]; exact hlast) 1
      rw [← hhl, Finset.sum_range_one, add_zero] at hw'
      refine ih c _ (q + 1) t _ (by omega) ?_ hm ?_
      · refine H.next (l := h) H.hc (by omega) (by omega) ?_ H.head hlast (fun _ => Iff.rfl) ?_
        · simp [way]
        · intro j hj; exact H.vis j hj
      · rw [hw']
        unfold Inv
        rw [show q + 1 + 1 = q + 2 from rfl, hS2]
        refine ⟨by linarith, ?_⟩
        intro z hzn hh
        rcases hz z hzn hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases Nat.eq_or_lt_of_le h1 with h3 | h3
          · subst h3
            right; right
            refine ⟨by omega, ?_⟩
            nlinarith [mul_nonneg (Real.sqrt_nonneg 3)
              (show 0 ≤ S w s c (t - 1) - f w s c (q + 1) - S w s c (q + 1) by linarith)]
          · left; omega
        · right; left
          exact ⟨h1, by linarith⟩
        · right; right
          exact ⟨by omega, by linarith⟩

variable (label hinj w hw s)

/-- The first step: the lighter edge at the start. -/
theorem heavy_first : ∃ c : Fin (m + 3), (c = 1 ∨ c = -1) ∧
    run heavy (cyc label hinj w hw s) 1 = [s, pos s c 1] ∧ f w s c 0 ≤ f w s c (m + 2) := by
  obtain ⟨c, hc, hv, hpick, hf⟩ := lighter_first w s label hinj hw
  refine ⟨c, hc, ?_, hf⟩
  have hn : heavy.next ((cyc label hinj w hw s).view [s]) = some (label (pos s c 1)) := by
    simp only [heavy]
    rw [ite_eq_left (by simp [Instance.view])]
    exact hpick
  have e : run heavy (cyc label hinj w hw s) 1 =
      move (cyc label hinj w hw s) (heavy.next ((cyc label hinj w hw s).view [s])) [s] := rfl
  rw [e, hn]
  exact move_some (I := cyc label hinj w hw s) (h := [s]) not_done_start hv

/-- Some direction works from every start: there exists `c : Fin (m + 3)` with `c = 1 ∨ c = -1` such that `Good label hinj w hw s c`. The direction is the lighter first edge (`heavy_first`); the initial state after one step satisfies `St` and `Inv` (the first edge is no heavier than the last one), and `good_of_state` with `g = m + 1` finishes the run and gives the cost bounds. -/
theorem heavy_good : ∃ c : Fin (m + 3), (c = 1 ∨ c = -1) ∧ Good label hinj w hw s c := by
  obtain ⟨c, hc, hrun, hf⟩ := heavy_first w s label hinj hw
  obtain ⟨r1, r2, r3⟩ := sqrt3_facts
  refine ⟨c, hc, good_of_state (m + 1) c 1 0 (m + 3) _ (by omega) ?_ hrun ?_⟩
  · refine ⟨hc, by omega, le_rfl, ⟨[], rfl, by simp [pos_zero], ?_⟩, ?_⟩
    · rw [List.mem_singleton]; exact pos_ne_start hc (by omega) (by omega)
    · intro j hj
      rw [List.mem_cons, List.mem_singleton]
      constructor
      · rintro (h | h)
        · by_contra h2
          exact pos_ne_start hc (by omega) (by omega) h
        · have := pos_inj' hc (by omega) (by omega) hj h; omega
      · intro h
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = m + 3) with rfl | rfl | rfl
        · left; exact pos_zero s c
        · right; rfl
        · left; exact tour_done_last s c
  · have h1 : S w s c (0 + 1) = f w s c 0 := by rw [S_succ, S_zero, zero_add]
    have h2 : walkWeight w [s, pos s c 1] = f w s c 0 := by
      simp [walkWeight, f, pos_zero]
    have h3 : S w s c (m + 3) = S w s c (m + 2) + f w s c (m + 2) := S_succ w s c (m + 2)
    have h4 := f_le_S (s := s) (c := c) hw (show 0 < m + 2 by omega)
    have h5 : 0 ≤ f w s c (m + 2) := hw _
    unfold Inv
    rw [h1, h2, show m + 3 - 1 = m + 2 from rfl]
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 3 - 1 by linarith) h5]
    · intro z hz hh
      rcases (by omega : z = 0 ∨ (0 + 1 ≤ z ∧ z < m + 2) ∨ z = m + 2) with rfl | h | rfl
      · exfalso; linarith
      · exact Or.inl h
      · right; left
        refine ⟨rfl, ?_⟩
        have : 0 ≤ S w s c (m + 3) - f w s c (m + 2) := by
          have := S_mono w s c hw (Nat.zero_le (m + 2)); rw [S_zero] at this; linarith
        nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 3 - 1 by linarith) this]

end Ring

/-! ## The upper bound -/

/-- For any algorithm `A` and instance `I`, if the run of `A` on `I` has finished by step `k`, `hk : Done I (run A I k)`, then the travelled cost `travelled A I` equals the weight of that walk, `walkWeight I.w (run A I k)`. The finishing hypothesis makes `Explores A I` hold, so `travelled` unfolds to the weight of the first finished run, which is the run at step `k` by `run_eq_find`. -/
theorem travelled_eq {A : Algorithm} {I : Instance} {k : ℕ} (hk : Done I (run A I k)) :
    travelled A I = walkWeight I.w (run A I k) := by
  have hE : Explores A I := ⟨k, hk⟩
  unfold travelled
  rw [dite_eq_left hE, run_eq_find hE hk]

/-- **HeavyTest explores every weighted cycle, with a cost of at most `(1 + √3)/2` times the
optimum.** -/
theorem heavy_competitive (I : Instance) (hI : IsCycle I) :
    Explores heavy I ∧ travelled heavy I ≤ (1 + Real.sqrt 3) / 2 * opt I := by
  obtain ⟨n, G, hconn, label, hinj, w, hw, s⟩ := I
  obtain ⟨hn, hG⟩ := hI
  simp only at hn hG
  subst hG
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨c, hc, K, hD, h1, h2⟩ := heavy_good w s label hinj hw
  change Explores heavy (cyc label hinj w hw s) ∧ travelled heavy (cyc label hinj w hw s) ≤
    (1 + Real.sqrt 3) / 2 * opt (cyc label hinj w hw s)
  refine ⟨⟨K, hD⟩, ?_⟩
  obtain ⟨r1, r2, r3⟩ := sqrt3_facts
  have hρ : 0 < (1 + Real.sqrt 3) / 2 := by linarith
  rw [travelled_eq hD, ← div_le_iff₀' hρ]
  obtain ⟨P0, hP0⟩ := exists_tour (cyc label hinj w hw s)
  refine le_csInf ⟨_, P0, hP0, rfl⟩ ?_
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨l, rfl, hl⟩ := tour_cons_form hP
  rw [div_le_iff₀' hρ]
  change walkWeight w _ ≤ _ * walkWeight w (s :: l)
  rcases tour_lower w hw hc l hl hP.2.2.1 hP.2.2.2 with h | ⟨z, hz, h⟩
  · exact h1.trans (mul_le_mul_of_nonneg_left h hρ.le)
  · by_cases hh : S w s c (m + 3) < 2 * f w s c z
    · refine (h2 z hz hh).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left h hρ.le]
    · exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hρ.le)

/-- The upper bound, in the model. -/
theorem upper : RClaim model_cycles .finite .finite .finite
    (RBound.atMost ((1 + Real.sqrt 3) / 2)) := by
  refine ⟨heavy, trivial, trivial, trivial, ?_, ⟨triangle, admitted_unitCycle 0⟩, ?_⟩
  · intro I
    show familyCost IsCycle heavy I ≤ _
    by_cases h : Adm IsCycle I
    · rw [familyCost_le_iff h]
      exact (heavy_competitive I h.1).2
    · have h0 : familyCost IsCycle heavy I = 0 := by simp [familyCost, h]
      rw [h0]; positivity
  · intro I h
    exact (heavy_competitive I h.1).1

/-! ## Runs of an arbitrary algorithm -/

/-- One step of any algorithm `A` on any instance `I` either leaves the walk unchanged or appends one adjacent node: `run A I (k + 1) = run A I k`, or there is a node `v` adjacent in `I.G` to the last node of `run A I k` with `run A I (k + 1) = run A I k ++ [v]`. This is the definition of `run` in terms of `move`, splitting on whether the walk is done, whether `A.next` answers `some`, and whether the named node is adjacent. -/
theorem run_step (A : Algorithm) (I : Instance) (k : ℕ) :
    run A I (k + 1) = run A I k ∨
      ∃ v, I.G.Adj ((run A I k).getLastD I.s) v ∧ run A I (k + 1) = run A I k ++ [v] := by
  have e : run A I (k + 1) = move I (A.next (I.view (run A I k))) (run A I k) := rfl
  rw [e]
  unfold move
  split_ifs with h
  · exact Or.inl rfl
  · split
    · split_ifs with h2
      · exact Or.inr ⟨_, h2, rfl⟩
      · exact Or.inl rfl
    · exact Or.inl rfl

/-- Every run of an algorithm `A` on an instance `I` starts at the start node `I.s` and is a chain in the graph: for every `k` there is a list `l` with `run A I k = I.s :: l` and `(I.s :: l).IsChain I.G.Adj`. By induction on `k` using `run_step`: a stationary step keeps the chain, and appending an adjacent node extends it. -/
theorem run_form (A : Algorithm) (I : Instance) (k : ℕ) :
    ∃ l, run A I k = I.s :: l ∧ (I.s :: l).IsChain I.G.Adj := by
  induction k with
  | zero => exact ⟨[], rfl, List.isChain_singleton _⟩
  | succ k ih =>
    obtain ⟨l, h1, h2⟩ := ih
    rcases run_step A I k with h | ⟨v, hv, h⟩
    · exact ⟨l, h.trans h1, h2⟩
    · refine ⟨l ++ [v], by rw [h, h1]; rfl, ?_⟩
      rw [chain_app]
      rw [h1, List.getLastD_cons] at hv
      exact ⟨h2, by simpa using hv⟩

/-- Later runs extend earlier runs: for any algorithm `A`, instance `I` and steps `k` and `j`, there is a list `e` with `run A I (k + j) = run A I k ++ e`. By induction on `j` using `run_step` at step `k + j`: a stationary step keeps the same `e`, and an appended node is added to `e`. -/
theorem run_ext (A : Algorithm) (I : Instance) (k j : ℕ) :
    ∃ e, run A I (k + j) = run A I k ++ e := by
  induction j with
  | zero => exact ⟨[], by simp⟩
  | succ j ih =>
    obtain ⟨e, he⟩ := ih
    rcases run_step A I (k + j) with h | ⟨v, -, h⟩
    · exact ⟨e, h.trans he⟩
    · exact ⟨e ++ [v], by rw [← List.append_assoc, ← he]; exact h⟩

/-- The rest of a successful run after step `k`, and the cost split at step `k`. -/
theorem finish {A : Algorithm} {I : Instance} (hE : Explores A I) {k : ℕ} {l : List (Fin I.n)}
    (hk : run A I k = I.s :: l) :
    ∃ e, (l.getLastD I.s :: e).IsChain I.G.Adj ∧ e.getLastD (l.getLastD I.s) = I.s ∧
      (∀ v, v ∈ I.s :: l ∨ v ∈ e) ∧
      travelled A I = walkWeight I.w (I.s :: l) + walkWeight I.w (l.getLastD I.s :: e) := by
  obtain ⟨K, hK⟩ := hE
  have hD : Done I (run A I (k + K)) := by
    rw [Nat.add_comm, run_add_of_done hK]; exact hK
  obtain ⟨e, he⟩ := run_ext A I k K
  obtain ⟨l', h1, h2⟩ := run_form A I (k + K)
  rw [he, hk, List.cons_append] at h1
  rw [← h1, chain_app] at h2
  have hT := travelled_eq hD
  rw [he, hk, List.cons_append] at hD hT
  refine ⟨e, h2.2, ?_, ?_, ?_⟩
  · have := hD.1
    rw [List.getLastD_cons] at this
    clear hT hD h2 h1 he hk
    induction l using List.reverseRecOn with
    | nil => simpa using this
    | append_singleton l x _ =>
      rw [List.getLastD_concat]
      induction e using List.reverseRecOn with
      | nil => simpa using this
      | append_singleton e y _ =>
        rw [List.getLastD_concat]; rwa [← List.append_assoc, List.getLastD_concat] at this
  · intro v
    have := hD.2 v
    rw [← List.cons_append, List.mem_append] at this
    exact this
  · rw [hT, ww_app]

section Lower

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Fin.NatCast Fin.CommRing

variable {m : ℕ} {s c : Fin (m + 3)} {label : Fin (m + 3) → ℕ} {hinj : Function.Injective label}
  {w : Sym2 (Fin (m + 3)) → ℝ} {hw : ∀ e, 0 ≤ w e}

/-- The view of a walk depends only on the weights of edges incident to visited nodes: if `w'` is another weight function with `hw' : ∀ e, 0 ≤ w' e`, and `H` says `w s(u, v) = w' s(u, v)` whenever `u ∈ h` and `u` and `v` are adjacent in the cycle graph on `m + 3` nodes, then `(cyc label hinj w' hw' s).view h = (cyc label hinj w hw s).view h`. The walks are the same and the known-edge tables agree exactly on the edges the hypothesis covers. -/
theorem view_congr {w' : Sym2 (Fin (m + 3)) → ℝ} {hw' : ∀ e, 0 ≤ w' e} {h : List (Fin (m + 3))}
    (H : ∀ u ∈ h, ∀ v, (cycleGraph (m + 3)).Adj u v → w s(u, v) = w' s(u, v)) :
    (cyc label hinj w' hw' s).view h = (cyc label hinj w hw s).view h := by
  have hk : ((cyc label hinj w' hw' s).view h).known = ((cyc label hinj w hw s).view h).known := by
    funext a b
    simp only [Instance.view]
    refine congrArg _ (funext fun u => congrArg _ (funext fun v => ?_))
    by_cases hc : (u ∈ h ∨ v ∈ h) ∧ (cycleGraph (m + 3)).Adj u v
    · refine (ite_eq_left hc).trans (Eq.trans ?_ (ite_eq_left hc).symm)
      rcases hc.1 with h1 | h1
      · exact congrArg some (H u h1 v hc.2).symm
      · refine congrArg some ?_
        show w' s(u, v) = w s(u, v)
        rw [Sym2.eq_swap, H v h1 u hc.2.symm]
    · exact (ite_eq_right hc).trans (ite_eq_right hc).symm
  have e : ∀ v v' : View, v.walk = v'.walk → v.known = v'.known → v = v' := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h1 h2; cases h1; cases h2; rfl
  exact e _ _ rfl hk

/-- The one-step move on a cycle does not depend on the edge weights: for any `w'` with `hw' : ∀ e, 0 ≤ w' e`, any answer `o : Option ℕ` and any walk `h`, `move` on `cyc label hinj w' hw' s` equals `move` on `cyc label hinj w hw s`. Both instances have the same graph, start node and node naming, and `move` branches only on whether `h` is done and whether the named node is adjacent to the last node of `h`. -/
theorem move_congr {w' : Sym2 (Fin (m + 3)) → ℝ} {hw' : ∀ e, 0 ≤ w' e} (o : Option ℕ)
    (h : List (Fin (m + 3))) :
    move (cyc label hinj w' hw' s) o h = move (cyc label hinj w hw s) o h := by
  unfold move
  by_cases hD : Done (cyc label hinj w hw s) h
  · exact (ite_eq_left hD).trans (ite_eq_left hD).symm
  · refine (ite_eq_right hD).trans (Eq.trans ?_ (ite_eq_right hD).symm)
    have hn : (cyc label hinj w' hw' s).node = (cyc label hinj w hw s).node := rfl
    rw [hn]
    cases o.bind (cyc label hinj w hw s).node with
    | none => rfl
    | some v =>
      by_cases hv : (cycleGraph (m + 3)).Adj (h.getLastD s) v
      · exact (ite_eq_left hv).trans (ite_eq_left hv).symm
      · exact (ite_eq_right hv).trans (ite_eq_right hv).symm

/-- **Two cycles that agree at the nodes visited so far give the same run.** -/
theorem run_congr (A : Algorithm) {w' : Sym2 (Fin (m + 3)) → ℝ} {hw' : ∀ e, 0 ≤ w' e} (T : ℕ)
    (H : ∀ k < T, ∀ u ∈ run A (cyc label hinj w hw s) k, ∀ v, (cycleGraph (m + 3)).Adj u v →
      w s(u, v) = w' s(u, v)) :
    ∀ k ≤ T, run A (cyc label hinj w' hw' s) k = run A (cyc label hinj w hw s) k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have e : run A (cyc label hinj w' hw' s) (k + 1) = move (cyc label hinj w' hw' s)
      (A.next ((cyc label hinj w' hw' s).view (run A (cyc label hinj w' hw' s) k)))
      (run A (cyc label hinj w' hw' s) k) := rfl
    rw [e, h1, view_congr (hw := hw) (H k (by omega))]
    exact move_congr _ _

/-- A function of the positions is respected by every edge if it is respected position by
position. -/
theorem lip_of (hc : c = 1 ∨ c = -1) (F : ℕ → ℝ) {a b : Fin (m + 3)}
    (hab : (cycleGraph (m + 3)).Adj a b)
    (h1 : ∀ j < m + 2, (pos s c (j + 1) = a ∨ pos s c (j + 1) = b) → |F j - F (j + 1)| ≤ f w s c j)
    (h2 : (pos s c (m + 2) = a ∨ pos s c (m + 2) = b) → |F (m + 2) - F 0| ≤ f w s c (m + 2)) :
    |onPos s c F a - onPos s c F b| ≤ w s(a, b) := by
  have key : ∀ j < m + 3, (pos s c j = a ∨ pos s c j = b) →
      (pos s c (j + 1) = a ∨ pos s c (j + 1) = b) →
      |onPos s c F (pos s c j) - onPos s c F (pos s c (j + 1))| ≤ f w s c j := by
    intro j hj h3 h4
    rw [onPos_pos hc F hj]
    rcases Nat.lt_or_ge j (m + 2) with h | h
    · rw [onPos_pos hc F (by omega)]; exact h1 j h h4
    · obtain rfl : j = m + 2 := by omega
      rw [onPos_last hc F]; exact h2 h3
  obtain ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := adj_form (s := s) hc hab
  · exact key j hj (Or.inl rfl) (Or.inr rfl)
  · rw [abs_sub_comm, Sym2.eq_swap]; exact key j hj (Or.inr rfl) (Or.inl rfl)

/-- `0` at the start and `1` elsewhere. -/
def off (j : ℕ) : ℝ := if j = 0 then 0 else 1

/-- The function `off` (0 at index 0 and 1 at every other index) is Lipschitz with respect to the edge weights along direction `c` from `s`: assuming `hw : ∀ e, 0 ≤ w e`, `hc : c = 1 ∨ c = -1`, and the two edges at the start have weight 1, namely `h0 : f w s c 0 = 1` and `h2 : f w s c (m + 2) = 1`, every edge `hab : (cycleGraph (m + 3)).Adj a b` satisfies `|onPos s c off a - onPos s c off b| ≤ w s(a, b)`. -/
theorem off_lip (hw : ∀ e, 0 ≤ w e) (hc : c = 1 ∨ c = -1) (h0 : f w s c 0 = 1) (h2 : f w s c (m + 2) = 1)
    {a b : Fin (m + 3)} (hab : (cycleGraph (m + 3)).Adj a b) :
    |onPos s c off a - onPos s c off b| ≤ w s(a, b) := by
  apply lip_of hc off hab
  · intro j _ _
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [h0]; simp [off]
    · have : 0 ≤ f w s c j := hw _
      simpa [off, hj.ne'] using this
  · intro _; rw [h2]; simp [off]

/-- A cycle whose two edges at the start have weight `1` is admitted. -/
theorem adm_of_one (hc : c = 1 ∨ c = -1) (h0 : f w s c 0 = 1) (h2 : f w s c (m + 2) = 1) :
    Adm IsCycle (cyc label hinj w hw s) := by
  refine ⟨isCycle_cycInst _ _ _ _ _ _ _, ?_⟩
  obtain ⟨P0, hP0⟩ := exists_tour (cyc label hinj w hw s)
  have h : (2 : ℝ) ≤ opt (cyc label hinj w hw s) := by
    refine le_csInf ⟨_, P0, hP0, rfl⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨l, rfl, hl⟩ := tour_cons_form hP
    have h3 := lip_closed (w := w) (onPos s c off) s l hl
      (hP.2.2.1.imp fun a b hab => off_lip hw hc h0 h2 hab) (pos s c 0) (pos s c 1)
      (hP.2.2.2 _) (hP.2.2.2 _)
    rw [onPos_pos hc _ (by omega), onPos_pos hc _ (by omega)] at h3
    simp only [off] at h3
    norm_num at h3
    exact h3
  linarith

/-- **The first move does not depend on the weights beyond the two edges at the start.** -/
theorem first_move (A : Algorithm) (hsol : ∀ I, Adm IsCycle I → Explores A I)
    (label : Fin (m + 3) → ℕ) (hinj : Function.Injective label) (s : Fin (m + 3)) :
    ∃ c : Fin (m + 3), (c = 1 ∨ c = -1) ∧ ∀ (w : Sym2 (Fin (m + 3)) → ℝ) (hw : ∀ e, 0 ≤ w e),
      f w s c 0 = 1 → f w s c (m + 2) = 1 → run A (cyc label hinj w hw s) 1 = [s, pos s c 1] := by
  set U := cyc label hinj (fun _ => 1) (fun _ => zero_le_one) s with hU
  have hE : Explores A U := hsol _ (adm_of_one (c := 1) (Or.inl rfl) rfl rfl)
  have h1 : ∃ v, (cycleGraph (m + 3)).Adj s v ∧ run A U 1 = [s, v] := by
    rcases run_step A U 0 with h | ⟨v, hv, h⟩
    · exfalso
      have hall : ∀ k, run A U k = [s] := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          have e : run A U (k + 1) = move U (A.next (U.view (run A U k))) (run A U k) := rfl
          rw [e, ih]; exact h
      obtain ⟨k, hk⟩ := hE
      rw [hall k] at hk
      exact pos_ne_start (c := (1 : Fin (m + 3))) (Or.inl rfl) (by omega) (by omega : 1 < m + 3)
        (List.mem_singleton.1 (hk.2 (pos s 1 1)))
    · exact ⟨v, hv, h⟩
  obtain ⟨v, hv, hrun⟩ := h1
  obtain ⟨c, hc, hvp⟩ : ∃ c : Fin (m + 3), (c = 1 ∨ c = -1) ∧ v = pos s c 1 := by
    rcases ring_adj.1 hv with rfl | rfl
    · exact ⟨-1, Or.inr rfl, by simp [pos, sub_eq_add_neg]⟩
    · exact ⟨1, Or.inl rfl, by simp [pos]⟩
  refine ⟨c, hc, fun w hw h0 h2 => ?_⟩
  rw [← hvp, ← hrun]
  refine run_congr A 1 ?_ 1 le_rfl
  intro k hk u hu v' hv'
  obtain rfl : k = 0 := by omega
  have hus : u = s := List.mem_singleton.1 hu
  rw [hus] at hv' ⊢
  show (1 : ℝ) = _
  rcases (ring_adj_c hc).1 hv' with h | h
  · rw [← h0]; unfold f; rw [pos_succ, pos_zero, h]
  · rw [← h2]; unfold f
    have e : pos s c (m + 2 + 1) = s := tour_done_last s c
    have e' : pos s c (m + 2) = s - c := by
      rw [pos_succ] at e; exact eq_sub_of_add_eq e
    rw [e, e', h, Sym2.eq_swap]

/-! ## Tours -/

/-- Go out and back along direction `c` from `s`: for any `J` and starting index `i`, there is a list `l` such that `pos s c i :: l` is a chain in `cycleGraph (m + 3)`, ends at `pos s c i`, visits every `pos s c (i + x)` for `x ≤ J`, and has weight `2 * ∑ x ∈ Finset.range J, f w s c (i + x)`, i.e. each of the `J` forward edges is traversed once out and once back. The hypothesis is `hc : c = 1 ∨ c = -1`. -/
theorem out_back (hc : c = 1 ∨ c = -1) : ∀ J i : ℕ, ∃ l, l.getLastD (pos s c i) = pos s c i ∧
    (pos s c i :: l).IsChain (cycleGraph (m + 3)).Adj ∧
    (∀ x ≤ J, pos s c (i + x) ∈ pos s c i :: l) ∧
    walkWeight w (pos s c i :: l) = 2 * ∑ x ∈ Finset.range J, f w s c (i + x)
  | 0, i => ⟨[], rfl, List.isChain_singleton _, fun x hx => by
      obtain rfl : x = 0 := by omega
      simp, by simp [walkWeight]⟩
  | J + 1, i => by
    obtain ⟨l, h1, h2, h3, h4⟩ := out_back hc J (i + 1)
    refine ⟨pos s c (i + 1) :: (l ++ [pos s c i]), ?_, ?_, ?_, ?_⟩
    · rw [← List.cons_append, List.getLastD_concat]
    · rw [List.isChain_cons_cons, chain_app, h1]
      exact ⟨adj_pos hc i, h2, by simpa using (adj_pos (s := s) hc i).symm⟩
    · intro x hx
      rcases Nat.eq_zero_or_pos x with rfl | h
      · simp
      · have := h3 (x - 1) (by omega)
        rw [show i + 1 + (x - 1) = i + x by omega] at this
        rw [← List.cons_append]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ this)
    · have h5 := ww_app (w := w) (pos s c (i + 1)) l [pos s c i]
      rw [h1, h4] at h5
      have h6 : ∑ x ∈ Finset.range J, f w s c (i + 1 + x) =
          ∑ x ∈ Finset.range J, f w s c (i + (x + 1)) :=
        Finset.sum_congr rfl fun x _ => by rw [show i + 1 + x = i + (x + 1) by omega]
      rw [Finset.sum_range_succ', ← h6, add_zero]
      simp only [walkWeight] at h5 ⊢
      rw [h5, Sym2.eq_swap (a := pos s c (i + 1))]
      unfold f; ring

/-- Any closed covering walk bounds the optimum from above: if `h1 : l.getLastD s = s`, `h2 : (s :: l).IsChain (cycleGraph (m + 3)).Adj` and `h3 : ∀ v, v ∈ s :: l`, then `opt (cyc label hinj w hw s) ≤ walkWeight w (s :: l)`, since `s :: l` is an admitted tour for the instance. -/
theorem opt_le_of {l : List (Fin (m + 3))} (h1 : l.getLastD s = s)
    (h2 : (s :: l).IsChain (cycleGraph (m + 3)).Adj) (h3 : ∀ v, v ∈ s :: l) :
    opt (cyc label hinj w hw s) ≤ walkWeight w (s :: l) := by
  refine csInf_le ⟨0, by rintro _ ⟨Q, -, rfl⟩; exact walkWeight_nonneg hw Q⟩ ⟨s :: l, ⟨rfl, ?_, h2, h3⟩, rfl⟩
  rw [List.getLast?_cons, ← List.getLastD_eq_getLast?, h1]

/-- The optimum is at most twice the weight of all edges but one. -/
theorem opt_le_skip (hc : c = 1 ∨ c = -1) {z : ℕ} (hz : z < m + 3) :
    opt (cyc label hinj w hw s) ≤ 2 * (S w s c (m + 3) - f w s c z) := by
  obtain ⟨l1, a1, a2, a3, a4⟩ := out_back (w := w) (s := s) hc z 0
  obtain ⟨l2, b1, b2, b3, b4⟩ := out_back (w := w) (s := s) (neg_dir hc) (m + 2 - z) 0
  rw [pos_zero] at a1 a2 a3 a4 b1 b2 b3 b4
  have h := opt_le_of (label := label) (hinj := hinj) (hw := hw) (s := s) (l := l1 ++ l2) (by
      induction l2 using List.reverseRecOn with
      | nil => simpa using a1
      | append_singleton l x _ =>
        rw [← List.append_assoc, List.getLastD_concat]; rwa [List.getLastD_concat] at b1)
    (by rw [chain_app, a1]; exact ⟨a2, b2⟩) (by
      intro v
      obtain ⟨j, hj, rfl⟩ := exists_pos (s := s) hc v
      rw [← List.cons_append, List.mem_append]
      rcases Nat.lt_or_ge z j with h | h
      · have := b3 (m + 3 - j) (by omega)
        rw [zero_add, pos_neg s c (by omega), show m + 3 - (m + 3 - j) = j by omega] at this
        rcases List.mem_cons.1 this with h1 | h1
        · exact Or.inl (by rw [h1]; exact List.mem_cons_self)
        · exact Or.inr h1
      · have := a3 j h
        rw [zero_add] at this; exact Or.inl this)
  rw [ww_app, a1, a4, b4, sum_shift, sum_shift, zero_add, zero_add, S_zero, S_zero,
    S_neg w s c (by omega), show m + 3 - (m + 2 - z) = z + 1 by omega, S_succ w s c z] at h
  linarith

/-- The optimum is at most the weight of all edges. -/
theorem opt_le_total (hc : c = 1 ∨ c = -1) :
    opt (cyc label hinj w hw s) ≤ S w s c (m + 3) := by
  have h1 := ww_way (w := w) (s := s) (d := c) (i := 0) [] (by simp [pos_zero]) (m + 3)
  have h2 : [s] ++ way s c 0 (m + 3) = tour s c (m + 3) := by
    rw [tour_cons]; simp [way, Nat.add_comm]
  have h3 := tour_isChain (s := s) hc (m + 3)
  have h4 := tour_covers (s := s) hc
  have h5 := way_last (s := s) (d := c) (i := 0) (h := [s]) (by simp [pos_zero]) (m + 3)
  rw [← h2] at h3 h4
  rw [zero_add, tour_done_last, List.cons_append, List.getLastD_cons] at h5
  have h := opt_le_of (label := label) (hinj := hinj) (hw := hw) (s := s) h5 h3 h4
  refine h.trans (le_of_eq ?_)
  rw [sum_shift, zero_add, S_zero] at h1
  refine Eq.trans h1 ?_
  simp [walkWeight]

/-! ## Cycles from a list of weights -/

/-- The weights `g 0, …, g (m + 2)` in direction `c` from `s`. -/
noncomputable def prof (s c : Fin (m + 3)) (g : ℕ → ℝ) (e : Sym2 (Fin (m + 3))) : ℝ :=
  if h : ∃ j, j < m + 3 ∧ e = s(pos s c j, pos s c (j + 1)) then g (Nat.find h) else 0

/-- A profile built from a nonnegative list of edge weights is nonnegative: if `hg : ∀ j, 0 ≤ g j`, then `0 ≤ prof s c g e` for every edge `e`, since `prof` returns either `g` at the index of the corresponding edge along direction `c` from `s` or `0`. -/
theorem prof_nonneg {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j) (e : Sym2 (Fin (m + 3))) :
    0 ≤ prof s c g e := by
  unfold prof; split_ifs
  · exact hg _
  · exact le_rfl

/-- Reading back the edge weight at index `j` from a profile built from `g` recovers `g j`: assuming `hc : c = 1 ∨ c = -1` and `hj : j < m + 3`, `f (prof s c g) s c j = g j`, where `f w s c j` is the weight of the edge from `pos s c j` to `pos s c (j + 1)`. -/
theorem f_prof (hc : c = 1 ∨ c = -1) (g : ℕ → ℝ) {j : ℕ} (hj : j < m + 3) :
    f (prof s c g) s c j = g j := by
  have h : ∃ i, i < m + 3 ∧ s(pos s c j, pos s c (j + 1)) = s(pos s c i, pos s c (i + 1)) :=
    ⟨j, hj, rfl⟩
  unfold f prof
  rw [dite_eq_left h]
  have h1 := Nat.find_spec h
  rw [← edge_inj hc hj h1.1 h1.2]

/-- The cumulative weight along direction `c` from `s` in the profile built from `g` is the partial sum of `g`: assuming `hc : c = 1 ∨ c = -1` and `hj : j ≤ m + 3`, `S (prof s c g) s c j = ∑ i ∈ Finset.range j, g i`. -/
theorem S_prof (hc : c = 1 ∨ c = -1) (g : ℕ → ℝ) {j : ℕ} (hj : j ≤ m + 3) :
    S (prof s c g) s c j = ∑ i ∈ Finset.range j, g i :=
  Finset.sum_congr rfl fun i hi => f_prof hc g (by have := Finset.mem_range.1 hi; omega)

/-- Two profiles that agree at the edges `0, …, t` and at the last edge agree at the positions
`0, …, t`. -/
theorem prof_agree (hc : c = 1 ∨ c = -1) {g g' : ℕ → ℝ} {t : ℕ} (ht : t ≤ m)
    (h1 : ∀ i ≤ t, g i = g' i) (h2 : g (m + 2) = g' (m + 2)) {j : ℕ} (hj : j ≤ t)
    {v : Fin (m + 3)} (hv : (cycleGraph (m + 3)).Adj (pos s c j) v) :
    prof s c g s(pos s c j, v) = prof s c g' s(pos s c j, v) := by
  have key : ∀ i < m + 3, (i ≤ t ∨ i = m + 2) → prof s c g s(pos s c i, pos s c (i + 1)) =
      prof s c g' s(pos s c i, pos s c (i + 1)) := by
    intro i hi h
    have e1 := f_prof (s := s) hc g hi
    have e2 := f_prof (s := s) hc g' hi
    unfold f at e1 e2
    rw [e1, e2]
    rcases h with h | rfl
    · exact h1 i h
    · exact h2
  obtain ⟨i, hi, ⟨h3, rfl⟩ | ⟨rfl, h3⟩⟩ := adj_form (s := s) hc hv
  · rw [h3]
    have := pos_inj hc (by omega) hi h3
    exact key i hi (Or.inl (by omega))
  · rw [h3, Sym2.eq_swap]
    apply key i hi
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · right
      by_contra h4
      rw [pos_zero] at h3
      exact pos_ne_start hc (by omega) (by omega) h3.symm
    · left
      have := pos_inj' hc h0 (by omega) (by omega) h3.symm
      omega

/-- The agent leaves at node `m` over the heavy edge: the last edge is free. -/
noncomputable def gB (m j : ℕ) : ℝ :=
  if j < m then 1 else if j = m then Real.sqrt 3 * m else if j = m + 1 then 0 else 1

/-- The agent turns back at node `m`: the last edge is heavier than all the others together. -/
noncomputable def gC (m j : ℕ) : ℝ :=
  if j < m then 1 else if j = m then Real.sqrt 3 * m
  else if j = m + 1 then Real.sqrt 3 * m + m + 1 else 1

/-- The agent turns back at node `t < m`: the edge behind the first node of the other side has
weight `t`, and the unvisited nodes are joined by edges of weight `0`. -/
noncomputable def gA (m t j : ℕ) : ℝ :=
  if j ≤ t then 1 else if j ≤ m then 0 else if j = m + 1 then (t : ℝ) else 1

/-- The profile `gB m` is nonnegative at every index `j`: its values are `1`, `Real.sqrt 3 * m` or `0`. -/
theorem gB_nonneg (m j : ℕ) : 0 ≤ gB m j := by unfold gB; split_ifs <;> positivity
/-- The profile `gC m` is nonnegative at every index `j`: its values are `1`, `Real.sqrt 3 * m` or `Real.sqrt 3 * m + m + 1`. -/
theorem gC_nonneg (m j : ℕ) : 0 ≤ gC m j := by unfold gC; split_ifs <;> positivity
/-- The profile `gA m t` is nonnegative at every index `j`: its values are `1`, `0` or the nonnegative cast `(t : ℝ)`. -/
theorem gA_nonneg (m t j : ℕ) : 0 ≤ gA m t j := by unfold gA; split_ifs <;> positivity

/-- The total weight of the profile `gB m` over all `m + 3` indices is `m + Real.sqrt 3 * m + 1`: the first `m` entries are `1`, entry `m` is `Real.sqrt 3 * m`, entry `m + 1` is `0`, and entry `m + 2` is `1`. -/
theorem sum_gB : ∑ i ∈ Finset.range (m + 3), gB m i = m + Real.sqrt 3 * m + 1 := by
  have h : ∑ i ∈ Finset.range m, gB m i = m := by
    rw [Finset.sum_congr rfl fun i hi => (by
      unfold gB; rw [ite_eq_left (Finset.mem_range.1 hi)] : gB m i = 1)]; simp
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, h]
  simp [gB]

/-- The total weight of the profile `gC m` over all `m + 3` indices is `m + Real.sqrt 3 * m + (Real.sqrt 3 * m + m + 1) + 1`: the first `m` entries are `1`, entry `m` is `Real.sqrt 3 * m`, entry `m + 1` is `Real.sqrt 3 * m + m + 1`, and entry `m + 2` is `1`. -/
theorem sum_gC : ∑ i ∈ Finset.range (m + 3), gC m i =
    m + Real.sqrt 3 * m + (Real.sqrt 3 * m + m + 1) + 1 := by
  have h : ∑ i ∈ Finset.range m, gC m i = m := by
    rw [Finset.sum_congr rfl fun i hi => (by
      unfold gC; rw [ite_eq_left (Finset.mem_range.1 hi)] : gC m i = 1)]; simp
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, h]
  simp [gC]

theorem sum_gA {t : ℕ} (ht : t < m) : ∑ i ∈ Finset.range (m + 3), gA m t i = 2 * t + 2 := by
  have h : ∀ j ≤ m + 1, ∑ i ∈ Finset.range j, gA m t i = if j ≤ t + 1 then (j : ℝ) else t + 1 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [Finset.sum_range_succ, ih (by omega)]
      unfold gA
      rcases lt_trichotomy j (t + 1) with h | h | h
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; push_cast; ring
      · subst h
        rw [ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; push_cast; ring
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; ring
  rw [Finset.sum_range_succ, Finset.sum_range_succ, h _ le_rfl, ite_eq_right (by omega)]
  unfold gA
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  ring

/-! ## The adversary -/

/-- **The adversary of [Miyazaki2009Restricted] Theorem 1**, on the cycle with `m + 3` nodes: a
cycle whose optimum is at most `U` and on which the algorithm pays `(1 + √3)/2 · U`, up to an
additive constant that is negligible for large `m`. -/
theorem adversary (hm : 1 ≤ m) (A : Algorithm) (hsol : ∀ I, Adm IsCycle I → Explores A I) :
    ∃ (I : Instance) (U : ℝ), Adm IsCycle I ∧ opt I ≤ U ∧ 0 ≤ U ∧
      ((1 + Real.sqrt 3) / 2 * U ≤ travelled A I ∨
        (2 * m ≤ U ∧ (1 + Real.sqrt 3) / 2 * U - 2 ≤ travelled A I)) := by
  obtain ⟨r1, r2, r3⟩ := sqrt3_facts
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx0 : 0 ≤ Real.sqrt 3 * m := by positivity
  set s : Fin (m + 3) := ⟨0, by omega⟩
  obtain ⟨c, hc, hfirst⟩ := first_move (m := m) A hsol Fin.val Fin.val_injective s
  -- the three kinds of cycles
  let J : (g : ℕ → ℝ) → (∀ j, 0 ≤ g j) → Instance := fun g hg =>
    cyc Fin.val Fin.val_injective (prof s c g) (prof_nonneg hg) s
  have hJ : ∀ g hg, g 0 = 1 → g (m + 2) = 1 → Adm IsCycle (J g hg) := fun g hg h0 h2 =>
    adm_of_one hc (by rw [f_prof hc g (by omega), h0]) (by rw [f_prof hc g (by omega), h2])
  have hB0 : gB m 0 = 1 := by unfold gB; rw [ite_eq_left (by omega)]
  have hB2 : gB m (m + 2) = 1 := by simp [gB]
  have hBadm := hJ (gB m) (gB_nonneg m) hB0 hB2
  set IB := J (gB m) (gB_nonneg m) with hIB
  have hBE := hsol IB hBadm
  have hrun1 : run A IB 1 = [s, pos s c 1] := hfirst _ _
    (by rw [f_prof hc _ (by omega), hB0]) (by rw [f_prof hc _ (by omega), hB2])
  -- the first visit of one of the last two nodes
  have hex : ∃ k, pos s c (m + 1) ∈ run A IB k ∨ pos s c (m + 2) ∈ run A IB k := by
    obtain ⟨K, hK⟩ := hBE; exact ⟨K, Or.inl (hK.2 _)⟩
  obtain ⟨T, hT, hmin⟩ : ∃ T, (pos s c (m + 1) ∈ run A IB T ∨ pos s c (m + 2) ∈ run A IB T) ∧
      ∀ k < T, ¬ (pos s c (m + 1) ∈ run A IB k ∨ pos s c (m + 2) ∈ run A IB k) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hn1 : ∀ j, 1 < j → j < m + 3 → pos s c j ∉ [s, pos s c 1] := by
    intro j h1 h2 h
    rcases List.mem_cons.1 h with h | h
    · exact pos_ne_start hc (by omega) h2 h
    · have := pos_inj hc h2 (by omega) (List.mem_singleton.1 h); omega
  have hT2 : 2 ≤ T := by
    by_contra h
    rcases (by omega : T = 0 ∨ T = 1) with rfl | rfl
    · have e : run A IB 0 = [s] := rfl
      rw [e] at hT
      rcases hT with h | h
      · exact pos_ne_start hc (by omega) (by omega) (List.mem_singleton.1 h)
      · exact pos_ne_start hc (by omega) (by omega) (List.mem_singleton.1 h)
    · rw [hrun1] at hT
      rcases hT with h | h
      · exact hn1 _ (by omega) (by omega) h
      · exact hn1 _ (by omega) (by omega) h
  obtain ⟨T, rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  have hnot := hmin T (by omega)
  push Not at hnot
  obtain ⟨l, hl, hlch⟩ := run_form A IB T
  have hsl : IB.s = s := rfl
  obtain ⟨y, hy, hstep⟩ : ∃ y, IB.G.Adj ((run A IB T).getLastD IB.s) y ∧
      run A IB (T + 1) = run A IB T ++ [y] := by
    rcases run_step A IB T with h | h
    · rw [h] at hT; exact absurd hT (hmin T (by omega))
    · exact h
  have hyw : y = pos s c (m + 1) ∨ y = pos s c (m + 2) := by
    rw [hstep, List.mem_append, List.mem_append] at hT
    rcases hT with (h | h) | (h | h)
    · exact absurd h hnot.1
    · exact Or.inl (List.mem_singleton.1 h).symm
    · exact absurd h hnot.2
    · exact Or.inr (List.mem_singleton.1 h).symm
  have hrunT : run A IB (T + 1) = s :: (l ++ [y]) := by rw [hstep, hl]; rfl
  have hchT : (s :: (l ++ [y])).IsChain (cycleGraph (m + 3)).Adj := by
    obtain ⟨l', h1, h2⟩ := run_form A IB (T + 1)
    rw [hrunT] at h1; rw [show s :: (l ++ [y]) = IB.s :: l' from h1]; exact h2
  have hlastT : (l ++ [y]).getLastD s = y := List.getLastD_concat ..
  have hp0 : ∀ F : ℕ → ℝ, onPos s c F s = F 0 := fun F => by
    have := onPos_pos (s := s) hc F (show 0 < m + 3 by omega)
    rwa [pos_zero] at this
  rcases hyw with rfl | rfl
  · -- the agent crosses the heavy edge
    obtain ⟨e, e1, e2, -, e4⟩ := finish hBE hrunT
    change (List.getLastD _ s :: e).IsChain (cycleGraph (m + 3)).Adj at e1
    change e.getLastD (List.getLastD _ s) = s at e2
    change _ = walkWeight (prof s c (gB m)) (s :: _) +
      walkWeight (prof s c (gB m)) (List.getLastD _ s :: e) at e4
    rw [hlastT] at e1 e2 e4
    refine ⟨IB, 2 * (m + 1), hBadm, ?_, by positivity, Or.inr ⟨by linarith, ?_⟩⟩
    · have h := opt_le_skip (s := s) (label := Fin.val) (hinj := Fin.val_injective)
        (hw := prof_nonneg (s := s) (c := c) (gB_nonneg m)) hc (show m < m + 3 by omega)
      rw [S_prof hc _ le_rfl, sum_gB, f_prof hc _ (by omega)] at h
      have h' : gB m m = Real.sqrt 3 * m := by simp [gB]
      rw [h'] at h
      exact h.trans (by linarith)
    · set F : ℕ → ℝ := fun j => if j ≤ m then (j : ℝ) else m + Real.sqrt 3 * m with hF
      have hv : pos s c (m + 2) ∉ s :: (l ++ [pos s c (m + 1)]) := by
        rw [← List.cons_append, List.mem_append]
        rintro (h | h)
        · exact hnot.2 (by rw [hl]; exact h)
        · have := pos_inj hc (by omega) (by omega) (List.mem_singleton.1 h); omega
      have h1 := lip1 (w := prof s c (gB m)) (onPos s c F) s (l ++ [pos s c (m + 1)])
        (chain_of_mem _ hchT (by
          intro a ha b hb hab
          apply lip_of hc F hab
          · intro j hj hjab
            rw [f_prof hc _ (by omega)]
            rcases (by omega : j < m ∨ j = m ∨ j = m + 1) with h | rfl | rfl
            · simp only [hF, gB]
              rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h]; push_cast
              rw [abs_le]; constructor <;> linarith
            · simp only [hF, gB, ite_true]
              rw [ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_right (by omega), abs_le]
              constructor <;> linarith
            · exfalso
              rcases hjab with h | h
              · exact hv (by rw [show m + 2 = m + 1 + 1 from rfl, h]; exact ha)
              · exact hv (by rw [show m + 2 = m + 1 + 1 from rfl, h]; exact hb)
          · intro h
            exfalso
            rcases h with h | h
            · exact hv (h ▸ ha)
            · exact hv (h ▸ hb))) (pos s c (m + 1)) (by simp)
      rw [hlastT, hp0, onPos_pos hc F (by omega), sub_self, abs_zero, add_zero] at h1
      have h2 := lip1 (w := prof s c (gB m)) (onPos s c off) (pos s c (m + 1)) e
        (e1.imp fun a b hab => off_lip (prof_nonneg (gB_nonneg m)) hc
          (by rw [f_prof hc _ (by omega), hB0]) (by rw [f_prof hc _ (by omega), hB2]) hab)
        (pos s c (m + 1)) List.mem_cons_self
      rw [e2, hp0, onPos_pos hc off (by omega), sub_self, abs_zero, zero_add] at h2
      have h3 : F 0 - F (m + 1) = -(m + Real.sqrt 3 * m) := by simp [hF]
      have h4 : off (m + 1) - off 0 = 1 := by simp [off]
      rw [h3, abs_neg, abs_of_nonneg (by linarith)] at h1
      rw [h4, abs_one] at h2
      rw [e4]; nlinarith
  · -- the agent turns back at node `t`
    set t := Nat.findGreatest (fun j => pos s c j ∈ run A IB T) m with htdef
    have htm : t ≤ m := Nat.findGreatest_le m
    have hsub : ∀ k ≤ T, ∀ v ∈ run A IB k, v ∈ run A IB T := by
      intro k hk v hv
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      obtain ⟨e, he⟩ := run_ext A IB k j
      rw [he]; exact List.mem_append_left _ hv
    have hp1 : pos s c 1 ∈ run A IB T := hsub 1 (by omega) _ (by rw [hrun1]; simp)
    have ht1 : 1 ≤ t := Nat.le_findGreatest hm hp1
    have htmem : pos s c t ∈ run A IB T :=
      Nat.findGreatest_spec (P := fun j => pos s c j ∈ run A IB T) hm hp1
    have hle : ∀ v ∈ run A IB T, ∃ j ≤ t, v = pos s c j := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := exists_pos (s := s) hc v
      refine ⟨j, Nat.le_findGreatest ?_ hv, rfl⟩
      by_contra h
      rcases (by omega : j = m + 1 ∨ j = m + 2) with rfl | rfl
      · exact hnot.1 hv
      · exact hnot.2 hv
    have ht1R : (1 : ℝ) ≤ t := by exact_mod_cast ht1
    have hwn : pos s c (m + 1) ∉ s :: (l ++ [pos s c (m + 2)]) := by
      rw [← List.cons_append, List.mem_append]
      rintro (h | h)
      · exact hnot.1 (by rw [hl]; exact h)
      · have := pos_inj hc (by omega) (by omega) (List.mem_singleton.1 h); omega
    have htmem' : pos s c t ∈ s :: (l ++ [pos s c (m + 2)]) := by
      rw [← List.cons_append]; rw [hl] at htmem; exact List.mem_append_left _ htmem
    -- the cost on a cycle that agrees with the first one on the visited part
    have main : ∀ (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) (F F' : ℕ → ℝ), (∀ i ≤ t, gB m i = g i) →
        g (m + 2) = 1 →
        (∀ j < m + 2, |F j - F (j + 1)| ≤ g j) → |F (m + 2) - F 0| ≤ g (m + 2) →
        (∀ j < m + 2, |F' j - F' (j + 1)| ≤ g j) → |F' (m + 2) - F' 0| ≤ g (m + 2) →
        Adm IsCycle (J g hg) ∧ |F 0 - F t| + |F t - F (m + 2)| +
          (|F' (m + 2) - F' (m + 1)| + |F' (m + 1) - F' 0|) ≤ travelled A (J g hg) := by
      intro g hg F F' a1 a2 b1 b2 c1 c2
      have hadm := hJ g hg (by rw [← a1 0 (by omega), hB0]) a2
      refine ⟨hadm, ?_⟩
      have hr : run A (J g hg) (T + 1) = run A IB (T + 1) := by
        refine run_congr A (T + 1) ?_ (T + 1) le_rfl
        intro k hk u hu v hv
        obtain ⟨j, hj, rfl⟩ := hle u (hsub k (by omega) u hu)
        exact prof_agree hc htm a1 (by rw [hB2, a2]) hj hv
      rw [hrunT] at hr
      obtain ⟨e, e1, e2, e3, e4⟩ := finish (hsol _ hadm) hr
      change (List.getLastD _ s :: e).IsChain (cycleGraph (m + 3)).Adj at e1
      change e.getLastD (List.getLastD _ s) = s at e2
      change ∀ v, v ∈ s :: (l ++ [pos s c (m + 2)]) ∨ v ∈ e at e3
      change _ = walkWeight (prof s c g) (s :: _) +
        walkWeight (prof s c g) (List.getLastD _ s :: e) at e4
      rw [hlastT] at e1 e2 e4
      have hlip : ∀ G : ℕ → ℝ, (∀ j < m + 2, |G j - G (j + 1)| ≤ g j) →
          |G (m + 2) - G 0| ≤ g (m + 2) → ∀ a b, (cycleGraph (m + 3)).Adj a b →
          |onPos s c G a - onPos s c G b| ≤ prof s c g s(a, b) := by
        intro G g1 g2 a b hab
        apply lip_of hc G hab
        · intro j hj _; rw [f_prof hc _ (by omega)]; exact g1 j hj
        · intro _; rw [f_prof hc _ (by omega)]; exact g2
      have h1 := lip1 (w := prof s c g) (onPos s c F) s (l ++ [pos s c (m + 2)])
        (hchT.imp (hlip F b1 b2)) _ htmem'
      have h2 := lip1 (w := prof s c g) (onPos s c F') (pos s c (m + 2)) e
        (e1.imp (hlip F' c1 c2)) (pos s c (m + 1))
        (List.mem_cons_of_mem _ ((e3 _).resolve_left hwn))
      rw [hlastT, hp0, onPos_pos hc F (by omega), onPos_pos hc F (by omega)] at h1
      rw [e2, hp0, onPos_pos hc F' (by omega), onPos_pos hc F' (by omega)] at h2
      rw [e4]; linarith
    rcases Nat.lt_or_ge t m with htlt | htge
    · -- before node `m`
      set F : ℕ → ℝ := fun j => if j ≤ t then (j : ℝ) else if j ≤ m + 1 then t - 1 else -1 with hF
      set F' : ℕ → ℝ := fun j => if j ≤ t then (j : ℝ) else if j ≤ m + 1 then t + 1 else 1 with hF'
      obtain ⟨hadm, hcost⟩ := main (gA m t) (gA_nonneg m t) F F'
        (by intro i hi; unfold gA gB; rw [ite_eq_left (by omega), ite_eq_left hi])
        (by unfold gA; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
        (by
          intro j hj
          rcases (by omega : j < t ∨ j = t ∨ (t < j ∧ j ≤ m) ∨ j = m + 1) with h | rfl | h | rfl
          · simp only [hF, gA, ite_true]
            (try split_ifs) <;> first
              | (exfalso; omega)
              | (push_cast; rw [abs_le]; constructor <;> linarith)
          · simp only [hF, gA, ite_true]
            (try split_ifs) <;> first
              | (exfalso; omega)
              | (push_cast; rw [abs_le]; constructor <;> linarith)
          · simp only [hF, gA, ite_true]
            (try split_ifs) <;> first
              | (exfalso; omega)
              | (push_cast; rw [abs_le]; constructor <;> linarith)
          · simp only [hF, gA, ite_true]
            (try split_ifs) <;> first
              | (exfalso; omega)
              | (push_cast; rw [abs_le]; constructor <;> linarith))
        (by
          simp only [hF, gA, ite_true]
          (try split_ifs) <;> first
            | (exfalso; omega)
            | (push_cast; rw [abs_le]; constructor <;> linarith))
        (by
          intro j hj
          rcases (by omega : j < t ∨ j = t ∨ (t < j ∧ j ≤ m) ∨ j = m + 1) with h | rfl | h | rfl
          · simp only [hF', gA, ite_true]
            (try split_ifs) <;> first
              | (exfalso; omega)
              | (push_cast; rw [abs_le]; constructor <;> linarith)
          · simp only [hF', gA, ite_true]
            (try split_ifs) <;> first
              | (exfalso; omega)
              | (push_cast; rw [abs_le]; constructor <;> linarith)
          · simp only [hF', gA, ite_true]
            (try split_ifs) <;> first
              | (exfalso; omega)
              | (push_cast; rw [abs_le]; constructor <;> linarith)
          · simp only [hF', gA, ite_true]
            (try split_ifs) <;> first
              | (exfalso; omega)
              | (push_cast; rw [abs_le]; constructor <;> linarith))
        (by
          simp only [hF', gA, ite_true]
          (try split_ifs) <;> first
            | (exfalso; omega)
            | (push_cast; rw [abs_le]; constructor <;> linarith))
      refine ⟨_, 2 * t + 2, hadm, ?_, by positivity, Or.inl ?_⟩
      · have h := opt_le_total (s := s) (label := Fin.val) (hinj := Fin.val_injective)
          (hw := prof_nonneg (s := s) (c := c) (gA_nonneg m t)) hc
        rw [S_prof hc _ le_rfl, sum_gA htlt] at h
        exact h
      · have v0 : F 0 = 0 := by simp [hF]
        have v1 : F t = t := by simp [hF]
        have v2 : F (m + 2) = -1 := by
          simp only [hF]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have u0 : F' 0 = 0 := by simp [hF']
        have u1 : F' (m + 1) = t + 1 := by
          simp only [hF']; rw [ite_eq_right (by omega), ite_eq_left le_rfl]
        have u2 : F' (m + 2) = 1 := by
          simp only [hF']; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [v0, v1, v2, u0, u1, u2] at hcost
        have k1 := neg_le_abs ((0 : ℝ) - t)
        have k2 := le_abs_self ((t : ℝ) - -1)
        have k3 := neg_le_abs ((1 : ℝ) - (t + 1))
        have k4 := le_abs_self ((t : ℝ) + 1 - 0)
        nlinarith
    · -- at node `m`
      have htm' : t = m := le_antisymm htm htge
      rw [htm'] at main
      set F : ℕ → ℝ := fun j => if j ≤ m then (j : ℝ) else if j = m + 1 then (m : ℝ) else -1 with hF
      set F' : ℕ → ℝ := fun j => if j ≤ m then 1 + (j : ℝ) else if j = m + 1 then
        Real.sqrt 3 * m + m + 1 else 0 with hF'
      have hC2 : gC m (m + 2) = 1 := by simp [gC]
      obtain ⟨hadm, hcost⟩ := main (gC m) (gC_nonneg m) F F'
        (by
          intro i hi; unfold gC gB
          rcases Nat.lt_or_ge i m with h | h
          · rw [ite_eq_left h, ite_eq_left h]
          · have him : i = m := by omega
            rw [him]; simp)
        hC2
        (by
          intro j hj
          rcases (by omega : j < m ∨ j = m ∨ j = m + 1) with h | rfl | rfl
          · simp only [hF, gC, ite_true]
            (try split_ifs) <;> first
              | (exfalso; omega)
              | (push_cast; rw [abs_le]; constructor <;> linarith)
          · simp only [hF, gC, ite_true]
            (try split_ifs) <;> first
              | (exfalso; omega)
              | (push_cast; rw [abs_le]; constructor <;> linarith)
          · simp only [hF, gC, ite_true]
            (try split_ifs) <;> first
              | (exfalso; omega)
              | (push_cast; rw [abs_le]; constructor <;> linarith))
        (by
          rw [hC2]; simp only [hF]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; norm_num)
        (by
          intro j hj
          rcases (by omega : j < m ∨ j = m ∨ j = m + 1) with h | rfl | rfl
          · simp only [hF', gC, ite_true]
            (try split_ifs) <;> first
              | (exfalso; omega)
              | (push_cast; rw [abs_le]; constructor <;> linarith)
          · simp only [hF', gC, ite_true]
            (try split_ifs) <;> first
              | (exfalso; omega)
              | (push_cast; rw [abs_le]; constructor <;> linarith)
          · simp only [hF', gC, ite_true]
            (try split_ifs) <;> first
              | (exfalso; omega)
              | (push_cast; rw [abs_le]; constructor <;> linarith))
        (by
          rw [hC2]; simp only [hF']
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; norm_num)
      refine ⟨_, 2 * (m + Real.sqrt 3 * m + 1), hadm, ?_, by positivity,
        Or.inr ⟨by linarith, ?_⟩⟩
      · have h := opt_le_skip (s := s) (label := Fin.val) (hinj := Fin.val_injective)
          (hw := prof_nonneg (s := s) (c := c) (gC_nonneg m)) hc (show m + 1 < m + 3 by omega)
        rw [S_prof hc _ le_rfl, sum_gC, f_prof hc _ (by omega)] at h
        have h' : gC m (m + 1) = Real.sqrt 3 * m + m + 1 := by simp [gC]
        rw [h'] at h
        exact h.trans (by linarith)
      · have v0 : F 0 = 0 := by simp [hF]
        have v1 : F m = m := by simp [hF]
        have v2 : F (m + 2) = -1 := by simp [hF]
        have u0 : F' 0 = 1 := by simp [hF']
        have u1 : F' (m + 1) = Real.sqrt 3 * m + m + 1 := by simp [hF']
        have u2 : F' (m + 2) = 0 := by simp [hF']
        rw [v0, v1, v2, u0, u1, u2] at hcost
        have k1 := neg_le_abs ((0 : ℝ) - m)
        have k2 := le_abs_self ((m : ℝ) - -1)
        have k3 := neg_le_abs ((0 : ℝ) - (Real.sqrt 3 * m + m + 1))
        have k4 := le_abs_self (Real.sqrt 3 * m + m + 1 - 1)
        have k5 : (1 + Real.sqrt 3) / 2 * (2 * (m + Real.sqrt 3 * m + 1)) =
            m + 2 * (Real.sqrt 3 * m) + Real.sqrt 3 * Real.sqrt 3 * m + 1 + Real.sqrt 3 := by ring
        rw [k5, r3]
        linarith

end Lower

/-- The lower bound, in the model. -/
theorem lower : RNeeds model_cycles ((1 + Real.sqrt 3) / 2) := by
  intro A hsol ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  obtain ⟨I, U, hadm, h1, h0, h2⟩ := adversary (m := N + 1) (by omega) A hsol
  refine ⟨I, ?_⟩
  refine le_of_le_of_eq ?_ (familyCost_of_adm hadm A).symm
  unfold ratio
  rw [le_div_iff₀ hadm.2]
  rcases le_or_gt ((1 + Real.sqrt 3) / 2 - ε) 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h hadm.2.le).trans (travelled_nonneg A I)
  · refine (mul_le_mul_of_nonneg_left h1 h.le).trans ?_
    rcases h2 with h2 | ⟨h3, h2⟩
    · nlinarith [mul_nonneg hε.le h0]
    · have h4 : 1 < ε * N := by rwa [div_lt_iff₀' hε] at hN
      push_cast at h3
      nlinarith [mul_le_mul_of_nonneg_left h3 hε.le]

/-! ## The rows -/

/-- **[Miyazaki2009Restricted] Theorem 2**: some deterministic algorithm explores every weighted
cycle with ratio at most `(1 + √3)/2`. -/
theorem obligation_Miyazaki2009Restricted_cycles_0 :
    Claims.online_exploration.obligation_Miyazaki2009Restricted_cycles_0_at_model := upper

/-- **[Baligacs2026Randomization] Theorem 1**: the same bound, by the rule of HeavyTest. -/
theorem obligation_Baligacs2026Randomization_cycles_1 :
    Claims.online_exploration.obligation_Baligacs2026Randomization_cycles_1_at_model := upper

/-- **[Miyazaki2009Restricted] Theorem 1**: no deterministic algorithm has a ratio below
`(1 + √3)/2`. -/
theorem obligation_lb_Miyazaki2009Restricted_cycles_0 :
    Claims.online_exploration.obligation_lb_Miyazaki2009Restricted_cycles_0_at_model := lower

/-- **The ratio `(1 + √3)/2` is optimal.** -/
theorem obligation_optimal_time_cycles :
    Claims.online_exploration.obligation_optimal_time_cycles_at_model := ⟨upper, lower⟩

end MobilityMatters.Survey.OnlineExploration.Rows.Cycles
