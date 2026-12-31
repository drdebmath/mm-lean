module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesThreeRow

@[expose] public section

/-!
# Online exploration, variant `estimates`: an offline bound for tours that charges changes of ports and second passages

Hub task #7575 (continues #7573, `EstimatesThreeRow`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  This file is about the **offline** side only: it has no new strategy and no new competitive ratio.

## Results

The older files bound every offline walk by `missLow`: what the parts cost, plus the **least** link of each cut.  Here a part has three numbers (`ClosedPart`): `X` for a walk from port to port, `C` for a round trip,
and `D` for two round trips, one from each port, that together visit all nodes.

1. **A row of parts is a part** (`closed_row`): any number of parts, any kinds of cuts (`MissFrame`: also one-sided ones), all true weights in the intervals.  Its three numbers `closedWalk`, `closedRound`, `closedSplit` are the least costs
   over all states of the cuts (`ClosedCross`): passed once from port `x` to port `y`; passed twice; passed more often (then three or four least links are paid and the parities at the ports are kept).  A part pays `X` if the
   tour changes ports in it, `C` if the tour comes back to the same port, `D` if the part is passed as two pieces.  The result is a part again, so this holds at any depth.
2. **Tours** (`closed_walk_le`, `closed_round_le`): every walk from end to end that visits all nodes costs at least `X`, every closed one at least `C`.
3. **The older parts are parts here** (`closed_old`, `closed_three`), with `Z`, `Z` and `Z - H`.
4. **Never weaker** (`closed_ge_low`): `closedWalk` and `closedRound` are at least `missLow`, `closedSplit` at least `missLow - H'`.  A round trip pays all least links **twice** (`closed_round_ge`), and a row of `N` cuts with lower ends in
   `[o, o₁]` has round trips that cost `N o - 4 o₁` more than the bound for a walk (`closed_gap_row`), whatever its parts are.  So a long row keeps this gap at every depth.
5. **Strictly stronger on every word of three-link cuts** (`closed_word`, `closed_open_ends`): for some true weights in the intervals, `closedWalk` is at least `missLow + (N / 2) min κ o`, where `κ` is the gap of the parts `1, 3, 5, …`.  The word is
   arbitrary, not only periodic; full cuts and pairs are allowed too, and one-sided cuts if some port of each such part has links on both sides.
6. **An explicit graph** (`closed_example`): `N ≥ 2` cuts, any word `M` of three-link cuts for the inner cuts (the first and the last cut are full cuts to single nodes), inner parts that are paths of four nodes.  For some weights every tour costs at least `N / 2` more than `missLow`; there are tours (`closedEx_tour`).

## Why it works

A tour is replaced by the number of its passages over each link (`closedCount`, `closed_tour`).  Then (`ClosedUse`) every node but the ends has an even number of passages, and every set of nodes without a port is left by some
passage.  Both facts pass from a row to its parts (`ClosedRun.part`), all cuts are passed equally often modulo `2` (`ClosedRun.parity`), and the state of each cut (`closed_desc`) tells which of `X`, `C`, `D` a part pays.
`C` may be used if the ports are joined inside the part; they are, except at one place at most, where the row falls apart (`ClosedRun.off_bad`, `ClosedRun.same`).

## Which cuts this bound is enough for: a program, not a Lean proof

The model of #7568 and #7573 (`words.cpp`: links `1` or `2`, a round trip through a part costs `1` more than a walk, online and offline, `48` cuts, reserve at most `10`), now with all `15` link sets of a cut; a missing link of a three-link cut
costs offline the other three.  Counted are the periodic words on which an adversary keeps **both** bounds (way through; there and back) at once.

| words | least links only | with changes of ports |
|---|---|---|
| length `1`, all link sets (`15`) | `10` | `0` |
| length `2`, all link sets (`225`) | `80` | `0` |
| length `3`, all link sets (`3375`) | `640` | `0` |
| length `4`, three-link and one-sided cuts with two links (`4096`) | not run | `0` |
| length `4`, all link sets, every seventh word (`7233`) | not run | `0` |

So, as far as this model goes, the bound of this file is enough for long three-link rows **and** for one-sided cuts next to each other, to pairs and to heavier cuts.

## What stays open

A strategy that uses this bound: items (2) and (3) of the task.  The plans of `EstimatesThreeRow` compare each cut with its least link.  Against `closedWalk` a plan must also know at which port the cheapest offline walk stands, that is, carry the
difference of the two costs `closedStep … (one _ false)` and `closedStep … (one _ true)` from cut to cut.

## Status

| source | Lean | status |
|---|---|---|
| [Gehnen2025Graph] Def. 1 p. 3: a tour as passages of links | `closed_tour` | PROVED (hypothesis: `ModesTour`, a walk along links from `p` to `q` that visits exactly the nodes of `S`) |
| (none) item (1): the offline bound of a row of any length, for walks from end to end, closed walks and two closed walks | `closed_row`, `ClosedRun.bound` | PROVED (hypotheses: `MissFrame`, and every part is a `ClosedPart`) |
| (none) item (1): every offline walk costs at least that | `closed_walk_le`, `closed_round_le` | PROVED (hypotheses: `ClosedPart`, weights in the intervals; for `closed_walk_le` also two different ends) |
| (none) single nodes and the parts of the older files | `closed_node`, `closed_old`, `closed_three` | PROVED (hypotheses: `GrowthOff` and `MixedLocal`, or `ThreePart`; lower ends `≥ 0`; `0 ≤ H`) |
| (none) never below the least links | `closed_walk_ge`, `closed_even_ge`, `closed_ge_low` | PROVED (hypotheses: `MissFrame`, the parts cost at least `Z`, `Z` and `Z - H`) |
| (none) closed tours pay each cut twice; the gap of a long row | `closed_even_twice`, `closed_round_ge`, `closed_gap_row` | PROVED (hypotheses: `MissFrame`, `D ≥ Z` for the parts; for the gap `o ≤ ω ≤ o₁` and gaps `≥ 0` of the parts; it is positive only if `N o > 4 o₁`) |
| (none) changing ports costs `min κ δ` at every second part | `closed_walk_gain` | PROVED (hypotheses: the gap `κ` and two ports at the parts `1, 3, …`; the links at one port of these parts weigh `δ ≤ 2 ω` more than the least links) |
| (none) item (1): strictly stronger on every word | `closed_word`, `closed_open_ends` | PROVED (hypotheses: the same gap; cut links have lower end `ω ≥ o` and upper end `≥ 2 ω`; one port of these parts has links on both sides, which holds for full, pair and three-link cuts) |
| (none) item (1): a Lean example for every word of three-link cuts | `closed_example`, `closedEx_tour` | PROVED (hypothesis: `N ≥ 2`) |
| (none) item (2): ratio at most `2 - c` for three-link cuts in rows of any length at the critical growth | none | NOT STATED |
| (none) item (3): the same for one-sided cuts next to each other, to a pair, or to a heavier cut | none | NOT STATED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesClosedTours

open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesModes
open MobilityMatters.Survey.OnlineExploration.EstimatesGrowth
open MobilityMatters.Survey.OnlineExploration.EstimatesFirstLinks
open MobilityMatters.Survey.OnlineExploration.EstimatesMixedCuts
open MobilityMatters.Survey.OnlineExploration.EstimatesMissingLinks
open MobilityMatters.Survey.OnlineExploration.EstimatesThreeRow

/-! ## A tour as numbers of passages -/

section Count

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S R A B : Finset V} {p q : V} {μ : Sym2 V → ℕ} {w : Sym2 V → ℝ}

/-- The passages between two sets of nodes. -/
def closedBetween (μ : Sym2 V → ℕ) (A B : Finset V) : ℕ := ∑ x ∈ A, ∑ y ∈ B, μ s(x, y)

/-- The passages at the node `v` over links inside `S`. -/
def closedDeg (S : Finset V) (μ : Sym2 V → ℕ) (v : V) : ℕ := ∑ y ∈ S, μ s(v, y)

/-- The weight of all passages inside `S`. -/
noncomputable def closedCost (S : Finset V) (μ : Sym2 V → ℕ) (w : Sym2 V → ℝ) : ℝ := (∑ x ∈ S, ∑ y ∈ S, (μ s(x, y) : ℝ) * w s(x, y)) / 2

/-- No passage leads from `A` to the rest of `R`. -/
def ClosedOff (μ : Sym2 V → ℕ) (R A : Finset V) : Prop := ∀ x ∈ A, ∀ y ∈ R, y ∉ A → μ s(x, y) = 0

omit [DecidableEq V] in
theorem ClosedOff.anti {μ' : Sym2 V → ℕ} (h : ClosedOff μ R A) (hμ : ∀ e, μ' e ≤ μ e) : ClosedOff μ' R A := fun x hx y hy hn => Nat.le_zero.1 ((hμ _).trans (h x hx y hy hn).le)

theorem ClosedOff.compl (h : ClosedOff μ R A) : ClosedOff μ R (R \ A) := fun x hx y hy hn => by
  rw [Finset.mem_sdiff] at hx hn
  rw [Sym2.eq_swap]
  exact h y (by_contra fun c => hn ⟨hy, c⟩) x hx.1 hx.2

theorem ClosedOff.inter (h : ClosedOff μ R A) (h' : ClosedOff μ R B) : ClosedOff μ R (A ∩ B) := fun x hx y hy hn => by
  rw [Finset.mem_inter] at hx hn
  by_cases c : y ∈ A
  exacts [h' x hx.2 y hy fun d => hn ⟨c, d⟩, h x hx.1 y hy c]

/-- **What a tour leaves in a part** with the ports `p` and `q`: passages over links; an even number at every node that is no port; and every node is reached from a port. -/
structure ClosedUse (G : SimpleGraph V) (S : Finset V) (p q : V) (μ : Sym2 V → ℕ) : Prop where
  link : ∀ x ∈ S, ∀ y ∈ S, μ s(x, y) ≠ 0 → G.Adj x y
  even : ∀ v ∈ S, v ≠ p → v ≠ q → Even (closedDeg S μ v)
  cov : ∀ U ⊆ S, U.Nonempty → ClosedOff μ S U → p ∈ U ∨ q ∈ U

/-- The two ports are joined by passages inside the part. -/
def ClosedJoin (S : Finset V) (p q : V) (μ : Sym2 V → ℕ) : Prop := ∀ U ⊆ S, ClosedOff μ S U → p ∈ U → q ∈ U

theorem closed_even_sum (S : Finset V) (f : V → V → ℕ) (h : ∀ x y, f x y = f y x) (h0 : ∀ x ∈ S, f x x = 0) : Even (∑ x ∈ S, ∑ y ∈ S, f x y) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have e : ∑ x ∈ insert a S, ∑ y ∈ insert a S, f x y = ∑ x ∈ S, ∑ y ∈ S, f x y + 2 * ∑ y ∈ S, f a y := by
      rw [Finset.sum_insert ha]
      simp only [Finset.sum_insert ha, Finset.sum_add_distrib]
      rw [h0 a (Finset.mem_insert_self _ _), Finset.sum_congr rfl fun x _ => h x a]; ring
    rw [e]
    exact (ih fun x hx => h0 x (Finset.mem_insert_of_mem hx)).add (even_two_mul _)

theorem ClosedUse.inside (U : ClosedUse G S p q μ) (h : A ⊆ S) : Even (closedBetween μ A A) :=
  closed_even_sum A (fun x y => μ s(x, y)) (fun x y => by rw [Sym2.eq_swap]) fun x hx => by_contra fun c => G.loopless.irrefl x (U.link x (h hx) x (h hx) c)

theorem closed_split (h : A ⊆ R) : ∑ v ∈ A, closedDeg R μ v = closedBetween μ A A + closedBetween μ A (R \ A) := by
  unfold closedDeg closedBetween
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [add_comm, Finset.sum_sdiff h]

theorem closed_parity_one {f : V → ℕ} (hp : p ∈ A) (h : ∀ v ∈ A, v ≠ p → Even (f v)) : Even (∑ v ∈ A, f v) ↔ Even (f p) := by
  rw [← Finset.add_sum_erase A f hp, Nat.even_add]
  have : Even (∑ v ∈ A.erase p, f v) := Finset.even_sum _ fun v hv => h v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
  simp [this]

theorem closed_parity_two {f : V → ℕ} (hp : p ∈ A) (hq : q ∈ A) (hne : p ≠ q) (h : ∀ v ∈ A, v ≠ p → v ≠ q → Even (f v)) : Even (∑ v ∈ A, f v) ↔ (Even (f p) ↔ Even (f q)) := by
  rw [← Finset.add_sum_erase A f hp, Nat.even_add]
  rw [closed_parity_one (p := q) (Finset.mem_erase.2 ⟨hne.symm, hq⟩) fun v hv hn => h v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv) hn]

/-- Both ports have an even number of passages, or none has. -/
theorem ClosedUse.ports (U : ClosedUse G S p q μ) (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) : Even (closedDeg S μ p) ↔ Even (closedDeg S μ q) :=
  (closed_parity_two hp hq hne U.even).1 (U.inside subset_rfl)

theorem ClosedUse.port (U : ClosedUse G S p p μ) (hp : p ∈ S) : Even (closedDeg S μ p) :=
  (closed_parity_one hp fun v hv h => U.even v hv h h).1 (U.inside subset_rfl)

/-- A walk from port to port joins the ports. -/
theorem ClosedUse.join_of_odd (U : ClosedUse G S p q μ) (h : Odd (closedDeg S μ p)) : ClosedJoin S p q μ := fun A hA hO hp => by
  by_contra hn
  have h1 := closed_split (μ := μ) hA
  have h2 : closedBetween μ A (S \ A) = 0 := Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => hO x hx y (Finset.mem_sdiff.1 hy).1 (Finset.mem_sdiff.1 hy).2
  have h3 := U.inside hA
  rw [h2, add_zero] at h1
  rw [← h1, closed_parity_one hp fun v hv hne => U.even v (hA hv) hne fun e => hn (e ▸ hv)] at h3
  exact (Nat.not_even_iff_odd.2 h) h3

/-! ### The passages of a walk -/

/-- How often a walk passes a link. -/
def closedCount : List V → Sym2 V → ℕ
  | a :: b :: l => fun e => (if e = s(a, b) then 1 else 0) + closedCount (b :: l) e
  | _ => fun _ => 0

theorem closed_step_deg {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (v : V) :
    ∑ y ∈ S, (if s(v, y) = s(a, b) then 1 else 0 : ℕ) = (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  by_cases h1 : v = a
  · subst h1
    have : ∀ y, (s(v, y) = s(v, b)) = (y = b) := fun y => by simp only [Sym2.eq_iff, true_and, eq_iff_iff]; exact or_iff_left fun h => hab h.1
    simp [this, hab, hb]
  · by_cases h2 : v = b
    · subst h2
      have : ∀ y, (s(v, y) = s(a, v)) = (y = a) := fun y => by rw [Sym2.eq_swap (a := a)]; simp only [Sym2.eq_iff, true_and, eq_iff_iff]; exact or_iff_left fun h => h1 h.1
      simp [this, h1, ha]
    · have : ∀ y, ¬ (s(v, y) = s(a, b)) := fun y e => by
        rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, -⟩
        exacts [h1 h, h2 h]
      simp [this, h1, h2]

theorem closed_count_link : ∀ l : List V, l.IsChain (BranchLink G S) → ∀ x y, closedCount l s(x, y) ≠ 0 → G.Adj x y
  | [], _, x, y, h => absurd rfl h
  | [a], _, x, y, h => absurd rfl h
  | a :: b :: l, hc, x, y, h => by
    rw [List.isChain_cons_cons] at hc
    by_cases e : s(x, y) = s(a, b)
    · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hc.1.1, hc.1.1.symm]
    · exact closed_count_link (b :: l) hc.2 x y (by simpa [closedCount, e] using h)

theorem closed_count_off : ∀ (l : List V) (a : V), (a :: l).IsChain (BranchLink G S) → ClosedOff (closedCount (a :: l)) S A → a ∈ A → ∀ v ∈ a :: l, v ∈ A
  | [], a, _, _, ha, v, hv => by rw [List.mem_singleton.1 hv]; exact ha
  | b :: l, a, hc, hO, ha, v, hv => by
    rw [List.isChain_cons_cons] at hc
    have hb : b ∈ A := by
      by_contra hn
      have := hO a ha b hc.1.2.2 hn
      simp [closedCount] at this
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ha
    · exact closed_count_off l b hc.2 (hO.anti fun e => by simp only [closedCount]; omega) hb v hv

theorem closed_count_deg : ∀ (l : List V) (a : V), (a :: l).IsChain (BranchLink G S) → ∀ v,
    Even (closedDeg S (closedCount (a :: l)) v + (if v = a then 1 else 0) + (if v = (a :: l).getLast (List.cons_ne_nil _ _) then 1 else 0))
  | [], a, _, v => by
    simp only [closedDeg, closedCount, Finset.sum_const_zero, List.getLast_singleton, zero_add]; exact ⟨_, rfl⟩
  | b :: l, a, hc, v => by
    rw [List.isChain_cons_cons] at hc
    have ih := closed_count_deg l b hc.2 v
    rw [List.getLast_cons (List.cons_ne_nil _ _)]
    have e : closedDeg S (closedCount (a :: b :: l)) v = ((if v = a then 1 else 0) + (if v = b then 1 else 0)) + closedDeg S (closedCount (b :: l)) v := by
      unfold closedDeg
      rw [← closed_step_deg hc.1.2.1 hc.1.2.2 hc.1.1.ne v, ← Finset.sum_add_distrib]
      rfl
    rw [e]
    rw [Nat.even_iff] at ih ⊢
    omega

theorem closed_count_cost (w : Sym2 V → ℝ) : ∀ l : List V, l.IsChain (BranchLink G S) → closedCost S (closedCount l) w = walkWeight w l
  | [], _ => by simp [closedCost, closedCount, walkWeight]
  | [a], _ => by simp [closedCost, closedCount, walkWeight]
  | a :: b :: l, hc => by
    rw [List.isChain_cons_cons] at hc
    have ih := closed_count_cost w (b :: l) hc.2
    have e : ∑ x ∈ S, ∑ y ∈ S, ((if s(x, y) = s(a, b) then 1 else 0 : ℕ) : ℝ) * w s(x, y) = 2 * w s(a, b) := by
      have e1 : ∀ x ∈ S, ∑ y ∈ S, ((if s(x, y) = s(a, b) then 1 else 0 : ℕ) : ℝ) * w s(x, y) = (((if x = a then 1 else 0) + (if x = b then 1 else 0) : ℕ) : ℝ) * w s(a, b) := fun x _ => by
        rw [← closed_step_deg hc.1.2.1 hc.1.2.2 hc.1.1.ne x, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs with h
        · rw [h]
        · simp
      rw [Finset.sum_congr rfl e1, ← Finset.sum_mul]
      congr 1
      push_cast
      rw [Finset.sum_add_distrib]
      simp [hc.1.2.1, hc.1.2.2]; norm_num
    have e2 : closedCost S (closedCount (a :: b :: l)) w = (∑ x ∈ S, ∑ y ∈ S, ((if s(x, y) = s(a, b) then 1 else 0 : ℕ) : ℝ) * w s(x, y)) / 2 + closedCost S (closedCount (b :: l)) w := by
      unfold closedCost
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by simp only [closedCount]; push_cast; ring
    rw [e2, e, ih]
    simp only [walkWeight]; ring

/-- **A tour, counted**: it leaves passages as in `ClosedUse`, its ends are joined, and its weight is that of the passages. -/
theorem closed_tour {P : List V} (hP : ModesTour G S p q P) :
    ClosedUse G S p q (closedCount P) ∧ ClosedJoin S p q (closedCount P) ∧ closedCost S (closedCount P) w = walkWeight w P ∧ (p ≠ q → Odd (closedDeg S (closedCount P) p)) := by
  obtain ⟨l, rfl⟩ : ∃ l, P = p :: l := by
    match P, hP.head with
    | x :: l, h => exact ⟨l, by rw [Option.some.inj h]⟩
  have hl : (p :: l).getLast (List.cons_ne_nil _ _) = q := Option.some.inj ((List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)).symm.trans hP.last)
  have hd := closed_count_deg l p hP.chain
  rw [hl] at hd
  have key : ∀ U ⊆ S, ClosedOff (closedCount (p :: l)) S U → p ∈ U → S ⊆ U := fun U _ hO hp v hv => closed_count_off l p hP.chain hO hp v ((hP.mem v).2 hv)
  refine ⟨⟨fun x _ y _ => closed_count_link _ hP.chain x y, fun v hv h1 h2 => by simpa [h1, h2] using hd v, fun U hU hne hO => ?_⟩, fun U hU hO hp => ?_, closed_count_cost w _ hP.chain, fun hne => ?_⟩
  · by_contra hn
    rw [not_or] at hn
    obtain ⟨v, hv⟩ := hne
    exact (Finset.mem_sdiff.1 (key _ Finset.sdiff_subset hO.compl (Finset.mem_sdiff.2 ⟨(hP.mem p).1 (by simp), hn.1⟩) (hU hv))).2 hv
  · exact key U hU hO hp ((hP.mem q).1 (hl ▸ List.getLast_mem _))
  · have := hd p
    simp only [ite_true, ite_eq_right hne, add_zero] at this
    rw [Nat.even_add_one, Nat.not_even_iff_odd] at this
    exact this

end Count

/-! ## How a cut is passed, and the least cost of a row -/

/-- **The state of a cut**: not passed; passed once, from port `x` to port `y`; passed twice; or passed more often, where only the parities at the ports `q` on both sides are kept.  `true` stands for the port `q`. -/
inductive ClosedCross
  | zero | one (x y : Bool) | two (x y x' y' : Bool) | more (a b : Bool)
  deriving DecidableEq, Fintype

namespace ClosedCross

/-- The parity of the passages at the port `q` before the cut. -/
def tail : ClosedCross → Bool
  | .zero => false | .one x _ => x | .two x _ x' _ => x ^^ x' | .more a _ => a

/-- The parity of the passages at the port `q` behind the cut. -/
def head : ClosedCross → Bool
  | .zero => false | .one _ y => y | .two _ y _ y' => y ^^ y' | .more _ b => b

/-- All passages use one port before the cut. -/
def tailSolo : ClosedCross → Bool
  | .zero => true | .one _ _ => true | .two x _ x' _ => x == x' | .more _ _ => false

/-- All passages use one port behind the cut. -/
def headSolo : ClosedCross → Bool
  | .zero => true | .one _ _ => true | .two _ y _ y' => y == y' | .more _ _ => false

/-- The states with an odd number of passages (`b = true`) or an even number. -/
def fits (b : Bool) : ClosedCross → Bool
  | .zero => !b | .one _ _ => b | .two _ _ _ _ => !b | .more _ _ => true

end ClosedCross

/-- The states of the given parity. -/
def closedStates (b : Bool) : Finset ClosedCross := Finset.univ.filter fun σ => σ.fits b = true

theorem closed_mem {b : Bool} {σ : ClosedCross} : σ ∈ closedStates b ↔ σ.fits b = true := by simp [closedStates]

theorem closed_nonempty (b : Bool) : (closedStates b).Nonempty := ⟨.more false false, closed_mem.2 rfl⟩

/-- The least cost of the parts and cuts before part `n`, when the last of these cuts is in the state `σ`.  `P i σ σ'` is the cost of part `i` between two cuts, `K i σ` that of cut `i`. -/
noncomputable def closedStep (b : Bool) (P : ℕ → ClosedCross → ClosedCross → ℝ) (K : ℕ → ClosedCross → ℝ) : ℕ → ClosedCross → ℝ
  | 0, _ => 0
  | n + 1, σ => (closedStates b).inf' (closed_nonempty b) (fun ρ => closedStep b P K n ρ + P n ρ σ) + K n σ

/-- **The least cost of a row** over all states of its cuts. -/
noncomputable def closedLeast (b : Bool) (P : ℕ → ClosedCross → ClosedCross → ℝ) (K : ℕ → ClosedCross → ℝ) (N : ℕ) : ℝ :=
  (closedStates b).inf' (closed_nonempty b) fun ρ => closedStep b P K N ρ + P N ρ .zero

/-- The cost of one choice of states: `c (i + 1)` is the state of cut `i`. -/
noncomputable def closedSum (P : ℕ → ClosedCross → ClosedCross → ℝ) (K : ℕ → ClosedCross → ℝ) (c : ℕ → ClosedCross) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (P i (c i) (c (i + 1)) + K i (c (i + 1)))

section Least

variable {b : Bool} {P : ℕ → ClosedCross → ClosedCross → ℝ} {K : ℕ → ClosedCross → ℝ} {N : ℕ}

theorem closed_step_le {c : ℕ → ClosedCross} : ∀ n, (∀ i ≤ n, c i ∈ closedStates b) → closedStep b P K n (c n) ≤ closedSum P K c n
  | 0, _ => by simp [closedStep, closedSum]
  | n + 1, h => by
    have ih := closed_step_le n fun i hi => h i (by omega)
    have := Finset.inf'_le (fun ρ => closedStep b P K n ρ + P n ρ (c (n + 1))) (h n (by omega))
    unfold closedSum at *
    rw [Finset.sum_range_succ]
    simp only [closedStep] at *
    linarith

/-- No choice of states costs less than `closedLeast`. -/
theorem closed_least_le {c : ℕ → ClosedCross} (h : ∀ i ≤ N, c i ∈ closedStates b) : closedLeast b P K N ≤ closedSum P K c N + P N (c N) .zero :=
  (Finset.inf'_le _ (h N le_rfl)).trans (add_le_add_left (closed_step_le N h) _)

theorem closed_step_eq : ∀ n, ∀ σ ∈ closedStates b, ∃ c : ℕ → ClosedCross, (∀ i, c i ∈ closedStates b) ∧ c n = σ ∧ closedStep b P K n σ = closedSum P K c n
  | 0, σ, hσ => ⟨fun _ => σ, fun _ => hσ, rfl, by simp [closedStep, closedSum]⟩
  | n + 1, σ, hσ => by
    obtain ⟨ρ, hρ, e⟩ := Finset.exists_mem_eq_inf' (closed_nonempty b) fun ρ => closedStep b P K n ρ + P n ρ σ
    obtain ⟨c, h1, h2, h3⟩ := closed_step_eq n ρ hρ
    refine ⟨Function.update c (n + 1) σ, fun i => ?_, by simp, ?_⟩
    · by_cases hi : i = n + 1
      · subst hi; simpa using hσ
      · rw [Function.update_of_ne hi]; exact h1 i
    · have e2 : ∑ i ∈ Finset.range n, (P i (Function.update c (n + 1) σ i) (Function.update c (n + 1) σ (i + 1)) + K i (Function.update c (n + 1) σ (i + 1))) = closedSum P K c n :=
        Finset.sum_congr rfl fun i hi => by
          have := Finset.mem_range.1 hi
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      simp only [closedStep]
      rw [e, h3]
      conv_rhs => rw [closedSum, Finset.sum_range_succ, e2]
      rw [Function.update_of_ne (by omega : n ≠ n + 1), Function.update_self, h2]; ring

/-- Some choice of states costs exactly `closedLeast`. -/
theorem closed_least_eq : ∃ c : ℕ → ClosedCross, (∀ i, c i ∈ closedStates b) ∧ closedLeast b P K N = closedSum P K c N + P N (c N) .zero := by
  obtain ⟨ρ, hρ, e⟩ := Finset.exists_mem_eq_inf' (closed_nonempty b) fun ρ => closedStep b P K N ρ + P N ρ .zero
  obtain ⟨c, h1, h2, h3⟩ := closed_step_eq (P := P) (K := K) N ρ hρ
  exact ⟨c, h1, by unfold closedLeast; rw [e, h3, h2]⟩

end Least

/-! ## A row -/

section Row

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H ω : ℕ → ℝ} {k : ℕ → MissKind} {H' : ℝ}
  {X C D : ℕ → (Sym2 V → ℝ) → ℝ} {μ : Sym2 V → ℕ} {w : Sym2 V → ℝ} {i j l : ℕ}

/-- **What a part costs offline**, in three numbers: `X` for passages that lead from port to port, `C` for a round trip, `D` for two round trips, one from each port, that together visit all nodes. -/
structure ClosedPart (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (X C D : (Sym2 V → ℝ) → ℝ) : Prop where
  memp : p ∈ S
  memq : q ∈ S
  walk : ∀ w, GrowthOk G S lo hi w → ∀ μ, ClosedUse G S p q μ → Odd (closedDeg S μ p) → X w ≤ closedCost S μ w
  round : ∀ w, GrowthOk G S lo hi w → ∀ μ, ClosedUse G S p q μ → Even (closedDeg S μ p) → ClosedJoin S p q μ → C w ≤ closedCost S μ w
  split : ∀ w, GrowthOk G S lo hi w → ∀ μ, ClosedUse G S p q μ → Even (closedDeg S μ p) → D w ≤ closedCost S μ w

/-- The port named by `b`: `q` for `true`, `p` for `false`. -/
def closedPort (p q : ℕ → V) (i : ℕ) (b : Bool) : V := if b then q i else p i

/-- The weight of the link from port `x` to port `y` in cut `i`; a missing link counts four passages of the least link `m`. -/
noncomputable def closedLink (G : SimpleGraph V) (p q : ℕ → V) (m : ℝ) (w : Sym2 V → ℝ) (i : ℕ) (x y : Bool) : ℝ :=
  missWeight G (4 * m) w s(closedPort p q i x, closedPort p q (i + 1) y)

/-- **The cost of cut `i`**: the links that are passed; `3` or `4` least links `m` if it is passed more than twice; nothing if it is the one cut `j` that may be left out. -/
noncomputable def closedCut (G : SimpleGraph V) (p q : ℕ → V) (b : Bool) (j : ℕ) (m : ℝ) (w : Sym2 V → ℝ) (i : ℕ) : ClosedCross → ℝ
  | .zero => if i = j then 0 else 4 * m
  | .one x y => closedLink G p q m w i x y
  | .two x y x' y' => closedLink G p q m w i x y + closedLink G p q m w i x' y'
  | .more _ _ => if b then 3 * m else 4 * m

/-- **The cost of a part** between two cuts.  `same`: the part has one port.  An odd number of passages at `q`: a walk from port to port.  Otherwise a round trip, if on each side only one port is used and
the part is not the one (`cut`) at which the row may fall apart; or two round trips. -/
noncomputable def closedPay (same cut : Prop) [Decidable same] [Decidable cut] (x c d : ℝ) (σ σ' : ClosedCross) : ℝ :=
  if same then c else if (σ.head ^^ σ'.tail) = true then x else if (σ.headSolo && σ'.tailSolo) = true ∧ ¬ cut then c else d

/-- **The offline cost of a row**, for an odd (`b = true`) or even number of passages through each cut.  Cut `j` may be left out (`j = N`: none); at part `l` the row may fall apart (`l = 0`: at none). -/
noncomputable def closedRow (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (H' : ℝ) (ω : ℕ → ℝ) (X C D : ℕ → (Sym2 V → ℝ) → ℝ) (b : Bool) (j l : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  closedLeast b (fun i => closedPay (p i = q i) (i = l) (X i w) (C i w) (D i w)) (fun i => closedCut G p q b j (missCut G p q H' ω i w) w i) N

/-- A walk from end to end of a row. -/
noncomputable def closedWalk (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (H' : ℝ) (ω : ℕ → ℝ) (X C D : ℕ → (Sym2 V → ℝ) → ℝ) (w : Sym2 V → ℝ) : ℝ := closedRow G N p q H' ω X C D true N 0 w

/-- A round trip through a row. -/
noncomputable def closedRound (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (H' : ℝ) (ω : ℕ → ℝ) (X C D : ℕ → (Sym2 V → ℝ) → ℝ) (w : Sym2 V → ℝ) : ℝ := closedRow G N p q H' ω X C D false N 0 w

/-- Two round trips, one from each end of a row: they leave out one cut, or part at one part. -/
noncomputable def closedSplit (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (H' : ℝ) (ω : ℕ → ℝ) (X C D : ℕ → (Sym2 V → ℝ) → ℝ) (w : Sym2 V → ℝ) : ℝ :=
  min ((Finset.range (N + 1)).inf' Finset.nonempty_range_add_one fun j => closedRow G N p q H' ω X C D false j 0 w)
    ((Finset.range (N + 1)).inf' Finset.nonempty_range_add_one fun l => closedRow G N p q H' ω X C D false N l w)

/-! ### Counting the passages of one cut -/

omit [DecidableEq V] in
theorem closed_port {x : V} (h : x = p i ∨ x = q i) : ∃ b, closedPort p q i b = x ∧ (p i ≠ q i → (b = true ↔ q i = x)) := by
  classical
  refine ⟨decide (q i = x), ?_, fun _ => by simp⟩
  unfold closedPort
  by_cases c : q i = x
  · simp [c]
  · simpa [c] using (h.resolve_right fun e => c e.symm).symm

theorem closed_pull {A B : Finset V} {f : V → V → ℕ} {n : ℕ} (h : ∑ x ∈ A, ∑ y ∈ B, f x y = n + 1) :
    ∃ a ∈ A, ∃ b ∈ B, f a b ≠ 0 ∧ ∃ g : V → V → ℕ, (∀ x y, f x y = (if x = a ∧ y = b then 1 else 0) + g x y) ∧ ∑ x ∈ A, ∑ y ∈ B, g x y = n := by
  obtain ⟨a, ha, h1⟩ : ∃ a ∈ A, ∑ y ∈ B, f a y ≠ 0 := by
    by_contra c; push Not at c
    rw [Finset.sum_eq_zero c] at h; omega
  obtain ⟨b, hb, h2⟩ : ∃ b ∈ B, f a b ≠ 0 := by
    by_contra c; push Not at c
    exact h1 (Finset.sum_eq_zero c)
  have e : ∀ x y, f x y = (if x = a ∧ y = b then 1 else 0) + (f x y - if x = a ∧ y = b then 1 else 0) := fun x y => by
    split_ifs with c
    · obtain ⟨rfl, rfl⟩ := c; omega
    · omega
  refine ⟨a, ha, b, hb, h2, fun x y => f x y - if x = a ∧ y = b then 1 else 0, e, ?_⟩
  have e2 : ∑ x ∈ A, ∑ y ∈ B, f x y = 1 + ∑ x ∈ A, ∑ y ∈ B, (f x y - if x = a ∧ y = b then 1 else 0) := by
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => e x y]
    simp only [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single_of_mem a ha fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [hx], Finset.sum_eq_single_of_mem b hb fun y _ hy => by simp [hy]]
    simp
  exact Nat.add_left_cancel (e2.symm.trans (h.trans (add_comm _ _)))

theorem closed_xor {s t : Bool} {P Q : Prop} [Decidable P] [Decidable Q] (h1 : s = true ↔ P) (h2 : t = true ↔ Q) : (s ^^ t) = true ↔ Odd ((if P then 1 else 0) + if Q then 1 else 0 : ℕ) := by
  by_cases P <;> by_cases Q <;> cases s <;> cases t <;> simp_all

/-- The passages from the node `v` over the cut behind part `i`. -/
def closedOut (S : ℕ → Finset V) (μ : Sym2 V → ℕ) (i : ℕ) (v : V) : ℕ := ∑ y ∈ S (i + 1), μ s(v, y)

/-- The passages from the node `v` over the cut behind part `i`, seen from the other side. -/
def closedInn (S : ℕ → Finset V) (μ : Sym2 V → ℕ) (i : ℕ) (v : V) : ℕ := ∑ x ∈ S i, μ s(x, v)

/-- The weight of the passages of cut `i`. -/
noncomputable def closedOver (S : ℕ → Finset V) (μ : Sym2 V → ℕ) (w : Sym2 V → ℝ) (i : ℕ) : ℝ := ∑ x ∈ S i, ∑ y ∈ S (i + 1), (μ s(x, y) : ℝ) * w s(x, y)

/-- The state `σ` describes the passages of cut `i`. -/
structure ClosedDesc (G : SimpleGraph V) (S : ℕ → Finset V) (p q : ℕ → V) (μ : Sym2 V → ℕ) (w : Sym2 V → ℝ) (b : Bool) (j : ℕ) (m : ℝ) (i : ℕ) (σ : ClosedCross) : Prop where
  mem : σ ∈ closedStates b
  cost : closedCut G p q b j m w i σ ≤ closedOver S μ w i
  tail : p i ≠ q i → (σ.tail = true ↔ Odd (closedOut S μ i (q i)))
  head : p (i + 1) ≠ q (i + 1) → (σ.head = true ↔ Odd (closedInn S μ i (q (i + 1))))
  tailSolo : p i ≠ q i → σ.tailSolo = true → closedOut S μ i (p i) = 0 ∨ closedOut S μ i (q i) = 0
  headSolo : p (i + 1) ≠ q (i + 1) → σ.headSolo = true → closedInn S μ i (p (i + 1)) = 0 ∨ closedInn S μ i (q (i + 1)) = 0

/-- **Every cut has a state.** -/
theorem closed_desc {b : Bool} {m : ℝ} (hm0 : 0 ≤ m) (hp : p i ∈ S i ∧ q i ∈ S i) (hp' : p (i + 1) ∈ S (i + 1) ∧ q (i + 1) ∈ S (i + 1))
    (hl : ∀ x ∈ S i, ∀ y ∈ S (i + 1), μ s(x, y) ≠ 0 → G.Adj x y ∧ (x = p i ∨ x = q i) ∧ (y = p (i + 1) ∨ y = q (i + 1)) ∧ m ≤ w s(x, y))
    (hb : Odd (closedBetween μ (S i) (S (i + 1))) ↔ b = true) (hz : closedBetween μ (S i) (S (i + 1)) = 0 → i = j) : ∃ σ, ClosedDesc G S p q μ w b j m i σ := by
  have inner : ∀ {a c : V}, c ∈ S (i + 1) → ∀ x, ∑ y ∈ S (i + 1), (if x = a ∧ y = c then 1 else 0 : ℕ) = if x = a then 1 else 0 := fun {a c} hc x => by
    by_cases h : x = a <;> simp [h, hc]
  have outer : ∀ {a c : V}, a ∈ S i → ∀ y, ∑ x ∈ S i, (if x = a ∧ y = c then 1 else 0 : ℕ) = if y = c then 1 else 0 := fun {a c} ha y => by
    by_cases h : y = c <;> simp [h, ha]
  have wt : ∀ {a c : V}, a ∈ S i → c ∈ S (i + 1) → ∑ x ∈ S i, ∑ y ∈ S (i + 1), ((if x = a ∧ y = c then 1 else 0 : ℕ) : ℝ) * w s(x, y) = w s(a, c) := fun {a c} ha hc => by
    rw [Finset.sum_eq_single_of_mem a ha fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [hx], Finset.sum_eq_single_of_mem c hc fun y _ hy => by simp [hy]]
    simp
  have cost : ∀ n : ℕ, n ≤ closedBetween μ (S i) (S (i + 1)) → n * m ≤ closedOver S μ w i := fun n hn => by
    have h1 : (closedBetween μ (S i) (S (i + 1)) : ℝ) * m ≤ closedOver S μ w i := by
      unfold closedBetween closedOver
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x hx => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun y hy => ?_
      by_cases h : μ s(x, y) = 0
      · simp [h]
      · exact mul_le_mul_of_nonneg_left (hl x hx y hy h).2.2.2 (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hm0).trans h1
  have dec : ∀ n : ℕ, (decide (Odd n) = true ↔ Odd n) := fun n => decide_eq_true_iff
  match hn : closedBetween μ (S i) (S (i + 1)) with
  | 0 =>
    have z : ∀ x ∈ S i, ∀ y ∈ S (i + 1), μ s(x, y) = 0 := fun x hx y hy => Finset.sum_eq_zero_iff.1 (Finset.sum_eq_zero_iff.1 hn x hx) y hy
    have z1 : ∀ x ∈ S i, closedOut S μ i x = 0 := fun x hx => Finset.sum_eq_zero fun y hy => z x hx y hy
    have z2 : ∀ y ∈ S (i + 1), closedInn S μ i y = 0 := fun y hy => Finset.sum_eq_zero fun x hx => z x hx y hy
    rw [hn] at hb
    refine ⟨.zero, closed_mem.2 ?_, ?_, fun _ => ?_, fun _ => ?_, fun _ _ => Or.inl (z1 _ hp.1), fun _ _ => Or.inl (z2 _ hp'.1)⟩
    · cases b
      · rfl
      · exact absurd (hb.2 rfl) (by decide)
    · simp only [closedCut, ite_eq_left (hz hn)]
      simpa using cost 0 (Nat.zero_le _)
    · rw [z1 _ hp.2]; simp [ClosedCross.tail]
    · rw [z2 _ hp'.2]; simp [ClosedCross.head]
  | 1 =>
    obtain ⟨a, ha, c, hc, h0, g, hg, hs⟩ := closed_pull (f := fun x y => μ s(x, y)) hn
    have z : ∀ x ∈ S i, ∀ y ∈ S (i + 1), g x y = 0 := fun x hx y hy => Finset.sum_eq_zero_iff.1 (Finset.sum_eq_zero_iff.1 hs x hx) y hy
    have z1 : ∀ x ∈ S i, closedOut S μ i x = if x = a then 1 else 0 := fun x hx => by
      rw [← inner hc x]; exact Finset.sum_congr rfl fun y hy => by rw [hg, z x hx y hy, add_zero]
    have z2 : ∀ y ∈ S (i + 1), closedInn S μ i y = if y = c then 1 else 0 := fun y hy => by
      rw [← outer ha y]; exact Finset.sum_congr rfl fun x hx => by rw [hg, z x hx y hy, add_zero]
    obtain ⟨adj, ka, kc, -⟩ := hl a ha c hc h0
    obtain ⟨u, u1, u2⟩ := closed_port ka
    obtain ⟨v, v1, v2⟩ := closed_port kc
    rw [hn] at hb
    refine ⟨.one u v, closed_mem.2 (hb.1 (by decide)), ?_, fun h => ?_, fun h => ?_, fun h _ => ?_, fun h _ => ?_⟩
    · simp only [closedCut, closedLink, u1, v1, missWeight_adj adj]
      refine le_of_eq ((wt ha hc).symm.trans ?_)
      exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by rw [hg, z x hx y hy, add_zero]
    · rw [z1 _ hp.2]
      simp only [ClosedCross.tail, u2 h]
      split_ifs with c <;> simp [c]
    · rw [z2 _ hp'.2]
      simp only [ClosedCross.head, v2 h]
      split_ifs with c <;> simp [c]
    · rw [z1 _ hp.1, z1 _ hp.2]
      by_cases e : p i = a
      · right; rw [ite_eq_right fun e' => h (e.trans e'.symm)]
      · left; rw [ite_eq_right e]
    · rw [z2 _ hp'.1, z2 _ hp'.2]
      by_cases e : p (i + 1) = c
      · right; rw [ite_eq_right fun e' => h (e.trans e'.symm)]
      · left; rw [ite_eq_right e]
  | 2 =>
    obtain ⟨a, ha, c, hc, h0, g, hg, hs⟩ := closed_pull (f := fun x y => μ s(x, y)) hn
    obtain ⟨a', ha', c', hc', h0', g', hg', hs'⟩ := closed_pull (f := g) hs
    have z : ∀ x ∈ S i, ∀ y ∈ S (i + 1), g' x y = 0 := fun x hx y hy => Finset.sum_eq_zero_iff.1 (Finset.sum_eq_zero_iff.1 hs' x hx) y hy
    have e : ∀ x ∈ S i, ∀ y ∈ S (i + 1), μ s(x, y) = (if x = a ∧ y = c then 1 else 0) + if x = a' ∧ y = c' then 1 else 0 := fun x hx y hy => by
      rw [hg, hg', z x hx y hy, add_zero]
    have z1 : ∀ x ∈ S i, closedOut S μ i x = (if x = a then 1 else 0) + if x = a' then 1 else 0 := fun x hx => by
      rw [← inner hc x, ← inner hc' x, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y hy => e x hx y hy
    have z2 : ∀ y ∈ S (i + 1), closedInn S μ i y = (if y = c then 1 else 0) + if y = c' then 1 else 0 := fun y hy => by
      rw [← outer ha y, ← outer ha' y, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x hx => e x hx y hy
    obtain ⟨adj, ka, kc, -⟩ := hl a ha c hc h0
    obtain ⟨adj', ka', kc', -⟩ := hl a' ha' c' hc' (by rw [hg]; omega)
    obtain ⟨u, u1, u2⟩ := closed_port ka
    obtain ⟨v, v1, v2⟩ := closed_port kc
    obtain ⟨u', u1', u2'⟩ := closed_port ka'
    obtain ⟨v', v1', v2'⟩ := closed_port kc'
    rw [hn] at hb
    refine ⟨.two u v u' v', closed_mem.2 ?_, ?_, fun h => ?_, fun h => ?_, fun h hs => ?_, fun h hs => ?_⟩
    · cases b
      · rfl
      · exact absurd (hb.2 rfl) (by decide)
    · simp only [closedCut, closedLink, u1, v1, u1', v1', missWeight_adj adj, missWeight_adj adj']
      rw [← wt ha hc, ← wt ha' hc', ← Finset.sum_add_distrib]
      refine le_of_eq (Finset.sum_congr rfl fun x hx => ?_)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y hy => by rw [e x hx y hy]; push_cast; ring
    · rw [z1 _ hp.2]; exact closed_xor (u2 h) (u2' h)
    · rw [z2 _ hp'.2]; exact closed_xor (v2 h) (v2' h)
    · have : a = a' := by rw [← u1, ← u1', show u = u' by simpa [ClosedCross.tailSolo] using hs]
      subst this
      rw [z1 _ hp.1, z1 _ hp.2]
      by_cases e : p i = a
      · right; simp [show q i ≠ a from fun e' => h (e.trans e'.symm)]
      · left; simp [e]
    · have : c = c' := by rw [← v1, ← v1', show v = v' by simpa [ClosedCross.headSolo] using hs]
      subst this
      rw [z2 _ hp'.1, z2 _ hp'.2]
      by_cases e : p (i + 1) = c
      · right; simp [show q (i + 1) ≠ c from fun e' => h (e.trans e'.symm)]
      · left; simp [e]
  | n + 3 =>
    refine ⟨.more (decide (Odd (closedOut S μ i (q i)))) (decide (Odd (closedInn S μ i (q (i + 1))))), closed_mem.2 rfl, ?_, fun _ => dec _, fun _ => dec _, fun _ h => by simp [ClosedCross.tailSolo] at h,
      fun _ h => by simp [ClosedCross.headSolo] at h⟩
    simp only [closedCut]
    split_ifs with c
    · exact cost 3 (by omega)
    · refine cost 4 ?_
      have : ¬ Odd (closedBetween μ (S i) (S (i + 1))) := fun h => c (hb.1 h)
      rw [Nat.not_odd_iff_even, Nat.even_iff] at this
      omega
/-! ### The passages of a row -/

/-- A row and the passages of a tour in it. -/
structure ClosedRun (G : SimpleGraph V) (lo : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (H ω : ℕ → ℝ) (k : ℕ → MissKind) (H' : ℝ) (μ : Sym2 V → ℕ) : Prop where
  frame : MissFrame G lo N S p q H ω k H'
  mem : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i
  use : ClosedUse G (growthNodes N S) (p 0) (p N) μ

/-- Part `i` may fall apart: before it and behind it only one port is used, and inside it the ports are not joined. -/
def ClosedBad (S : ℕ → Finset V) (p q : ℕ → V) (μ : Sym2 V → ℕ) (i : ℕ) : Prop :=
  p (i + 1) ≠ q (i + 1) ∧ (closedInn S μ i (p (i + 1)) = 0 ∨ closedInn S μ i (q (i + 1)) = 0) ∧ (closedOut S μ (i + 1) (p (i + 1)) = 0 ∨ closedOut S μ (i + 1) (q (i + 1)) = 0) ∧
    ¬ ClosedJoin (S (i + 1)) (p (i + 1)) (q (i + 1)) μ

omit [DecidableEq V] in
theorem closed_nodes [DecidableEq V] {v : V} : v ∈ growthNodes N S ↔ ∃ i ≤ N, v ∈ S i := by
  simp only [growthNodes, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff]

namespace ClosedRun

variable (R : ClosedRun G lo N S p q H ω k H' μ)

include R

theorem uniq {a b : ℕ} {v : V} (ha : a ≤ N) (hb : b ≤ N) (h1 : v ∈ S a) (h2 : v ∈ S b) : a = b := by
  by_contra hne
  exact Finset.disjoint_left.1 (R.frame.apart a ha b hb hne) h1 h2

theorem pre {a : ℕ} {v : V} (ha : a ≤ N) (hj : j ≤ N) (h : v ∈ S a) : v ∈ growthNodes j S ↔ a ≤ j := by
  rw [closed_nodes]
  exact ⟨fun ⟨b, hb, h'⟩ => (R.uniq ha (hb.trans hj) h h') ▸ hb, fun h' => ⟨a, h', h⟩⟩

omit [DecidableEq V] R in
theorem sub_pre [DecidableEq V] (hj : j ≤ N) : growthNodes j S ⊆ growthNodes N S := fun v hv => by
  obtain ⟨a, ha, h⟩ := closed_nodes.1 hv
  exact closed_nodes.2 ⟨a, ha.trans hj, h⟩

theorem start : p 0 ∈ growthNodes j S := closed_nodes.2 ⟨0, Nat.zero_le _, (R.mem 0 (Nat.zero_le _)).1⟩

theorem stop (hj : j < N) : p N ∉ growthNodes j S := fun h => by
  have := (R.pre le_rfl hj.le (R.mem N le_rfl).1).1 h
  omega

theorem link {a b : ℕ} {x y : V} (hab : a < b) (hb : b ≤ N) (hx : x ∈ S a) (hy : y ∈ S b) (h : μ s(x, y) ≠ 0) :
    b = a + 1 ∧ G.Adj x y ∧ (x = p a ∨ x = q a) ∧ (y = p b ∨ y = q b) := by
  have h1 := R.use.link x (closed_nodes.2 ⟨a, hab.le.trans hb, hx⟩) y (closed_nodes.2 ⟨b, hb, hy⟩) h
  obtain ⟨h2, h3, h4⟩ := R.frame.only a b hab hb x hx y hy h1
  exact ⟨h2, h1, h3, h4⟩

theorem far {a b : ℕ} {x y : V} (ha : a ≤ N) (hb : b ≤ N) (hx : x ∈ S a) (hy : y ∈ S b) (h1 : a ≠ b) (h2 : b ≠ a + 1) (h3 : a ≠ b + 1) : μ s(x, y) = 0 := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h1 with c | c
  · exact h2 (R.link c hb hx hy h).1
  · rw [Sym2.eq_swap] at h; exact h3 (R.link c ha hy hx h).1

theorem stay (hi : i ≤ N) {v y : V} (hv : v ∈ S i) (h1 : v ≠ p i) (h2 : v ≠ q i) (hy : y ∈ growthNodes N S) (hn : y ∉ S i) : μ s(v, y) = 0 := by
  obtain ⟨b, hb, hy⟩ := closed_nodes.1 hy
  by_contra h
  rcases lt_trichotomy i b with c | rfl | c
  · exact (R.link c hb hv hy h).2.2.1.elim h1 h2
  · exact hn hy
  · rw [Sym2.eq_swap] at h; exact (R.link c hi hy hv h).2.2.2.elim h1 h2

/-- **What a tour leaves in one part.** -/
theorem part (hi : i ≤ N) : ClosedUse G (S i) (p i) (q i) μ := by
  have sub := growth_sub hi S
  refine ⟨fun x hx y hy => R.use.link x (sub hx) y (sub hy), fun v hv h1 h2 => ?_, fun U hU hne hO => ?_⟩
  · have e : closedDeg (S i) μ v = closedDeg (growthNodes N S) μ v := Finset.sum_subset sub fun y hy hn => R.stay hi hv h1 h2 hy hn
    rw [e]
    refine R.use.even v (sub hv) (fun e => ?_) fun e => ?_
    · subst e
      obtain rfl := R.uniq hi (Nat.zero_le _) hv (R.mem 0 (Nat.zero_le _)).1
      exact h1 rfl
    · subst e
      obtain rfl := R.uniq hi le_rfl hv (R.mem N le_rfl).1
      exact h1 rfl
  · by_contra hn
    rw [not_or] at hn
    rcases R.use.cov U (hU.trans sub) hne fun x hx y hy hy' => by
      by_cases c : y ∈ S i
      · exact hO x hx y c hy'
      · exact R.stay hi (hU hx) (fun e => hn.1 (e ▸ hx)) (fun e => hn.2 (e ▸ hx)) hy c with h | h
    · obtain rfl := R.uniq hi (Nat.zero_le _) (hU h) (R.mem 0 (Nat.zero_le _)).1
      exact hn.1 h
    · obtain rfl := R.uniq hi le_rfl (hU h) (R.mem N le_rfl).1
      exact hn.1 h

/-- Every cut is passed as often, modulo `2`, as the first node. -/
theorem parity (hi : i < N) : Even (closedBetween μ (S i) (S (i + 1))) ↔ Even (closedDeg (growthNodes N S) μ (p 0)) := by
  have sub := sub_pre (S := S) hi.le
  have e : closedBetween μ (growthNodes i S) (growthNodes N S \ growthNodes i S) = closedBetween μ (S i) (S (i + 1)) := by
    unfold closedBetween
    have h1 : ∑ x ∈ S i, ∑ y ∈ growthNodes N S \ growthNodes i S, μ s(x, y) = ∑ x ∈ growthNodes i S, ∑ y ∈ growthNodes N S \ growthNodes i S, μ s(x, y) := by
      refine Finset.sum_subset (growth_sub le_rfl S) fun x hx hn => Finset.sum_eq_zero fun y hy => ?_
      obtain ⟨a, ha, hx⟩ := closed_nodes.1 hx
      obtain ⟨hy, hy'⟩ := Finset.mem_sdiff.1 hy
      obtain ⟨b, hb, hy⟩ := closed_nodes.1 hy
      rw [R.pre hb hi.le hy] at hy'
      have : a ≠ i := fun e => hn (e ▸ hx)
      exact R.far (by omega) hb hx hy (by omega) (by omega) (by omega)
    rw [← h1]
    refine Finset.sum_congr rfl fun x hx => (Finset.sum_subset (fun y hy => Finset.mem_sdiff.2 ⟨growth_sub hi S hy, ?_⟩) fun y hy hn => ?_).symm
    · rw [R.pre hi hi.le hy]; omega
    · obtain ⟨hy, hy'⟩ := Finset.mem_sdiff.1 hy
      obtain ⟨b, hb, hy⟩ := closed_nodes.1 hy
      rw [R.pre hb hi.le hy] at hy'
      have : b ≠ i + 1 := fun e => hn (by rw [e] at hy; exact hy)
      exact R.far hi.le hb hx hy (by omega) (by omega) (by omega)
  have h1 := closed_split (μ := μ) sub
  rw [e] at h1
  have h2 := closed_parity_one (f := closedDeg (growthNodes N S) μ) (R.start) fun v hv hne => R.use.even v (sub hv) hne fun e => R.stop hi (e ▸ hv)
  rw [← h2, h1, Nat.even_add]
  simp [R.use.inside sub]

theorem sum_nodes {M : Type} [AddCommMonoid M] (f : V → M) : ∑ y ∈ growthNodes N S, f y = ∑ a ∈ Finset.range (N + 1), ∑ y ∈ S a, f y :=
  Finset.sum_biUnion fun a ha b hb hab => R.frame.apart a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)) b (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)) hab

/-- The passages at a node of an inner part: inside the part, over the cut before it, and over the cut behind it. -/
theorem deg (hi : i + 1 < N) {v : V} (hv : v ∈ S (i + 1)) : closedDeg (growthNodes N S) μ v = closedDeg (S (i + 1)) μ v + closedInn S μ i v + closedOut S μ (i + 1) v := by
  unfold closedDeg closedInn closedOut
  rw [R.sum_nodes, ← Finset.sum_subset (s₁ := {i, i + 1, i + 2}) (fun a ha => by simp only [Finset.mem_insert, Finset.mem_singleton] at ha; exact Finset.mem_range.2 (by omega)) fun a ha hn => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have := Finset.mem_range.1 ha
    exact Finset.sum_eq_zero fun y hy => R.far hi.le (by omega) hv hy (by omega) (by omega) (by omega)]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton, Finset.sum_congr rfl fun x (_ : x ∈ S i) => by rw [Sym2.eq_swap (a := v)]]
  ring

/-- The parity at the port `q` of an inner part. -/
theorem even_q (hi : i + 1 < N) : Even (closedDeg (S (i + 1)) μ (q (i + 1)) + closedInn S μ i (q (i + 1)) + closedOut S μ (i + 1) (q (i + 1))) := by
  have hq := (R.mem (i + 1) hi.le).2
  rw [← R.deg hi hq]
  refine R.use.even _ (growth_sub hi.le S hq) (fun e => ?_) fun e => ?_
  · have := R.uniq hi.le (Nat.zero_le _) (e ▸ hq) (R.mem 0 (Nat.zero_le _)).1; omega
  · have := R.uniq hi.le le_rfl (e ▸ hq) (R.mem N le_rfl).1; omega

/-- **The weight of a tour**: that of its passages in the parts and in the cuts. -/
theorem weight (w : Sym2 V → ℝ) : closedCost (growthNodes N S) μ w = ∑ a ∈ Finset.range (N + 1), closedCost (S a) μ w + ∑ a ∈ Finset.range N, closedOver S μ w a := by
  have tri : ∀ (B : ℕ → ℕ → ℝ) (n : ℕ), n ≤ N → (∀ a b, B a b = B b a) → (∀ a b, a + 1 < b → b ≤ N → B a b = 0) →
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), B a b = ∑ a ∈ Finset.range (n + 1), B a a + 2 * ∑ a ∈ Finset.range n, B a (a + 1) := by
    intro B n hn h1 h2
    induction n with
    | zero => simp
    | succ n ih =>
      have e1 : ∑ a ∈ Finset.range (n + 1), B a (n + 1) = B n (n + 1) := by
        refine Finset.sum_eq_single_of_mem n (by simp) fun a ha hne => h2 a _ ?_ hn
        have := Finset.mem_range.1 ha; omega
      have e2 : ∑ a ∈ Finset.range (n + 1), B (n + 1) a = B n (n + 1) := by rw [← e1]; exact Finset.sum_congr rfl fun a _ => h1 _ _
      rw [Finset.sum_range_succ, Finset.sum_congr rfl fun a (_ : a ∈ Finset.range (n + 1)) => Finset.sum_range_succ (fun b => B a b) (n + 1), Finset.sum_add_distrib, ih (by omega),
        Finset.sum_range_succ (fun b => B (n + 1) b), e1, e2, Finset.sum_range_succ (fun a => B a a) (n + 1), Finset.sum_range_succ (fun a => B a (a + 1)) n]
      ring
  have e : ∑ x ∈ growthNodes N S, ∑ y ∈ growthNodes N S, (μ s(x, y) : ℝ) * w s(x, y) =
      ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1), ∑ x ∈ S a, ∑ y ∈ S b, (μ s(x, y) : ℝ) * w s(x, y) := by
    rw [R.sum_nodes]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact (Finset.sum_congr rfl fun x _ => R.sum_nodes fun y => (μ s(x, y) : ℝ) * w s(x, y)).trans Finset.sum_comm
  unfold closedCost closedOver
  rw [e, tri _ N le_rfl (fun a b => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [Sym2.eq_swap])
    fun a b hab hb => Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => by rw [R.far (by omega) hb hx hy (by omega) (by omega) (by omega)]; simp, ← Finset.sum_div]
  ring

/-! ### Where a row falls apart -/

/-- Two sets that no passage leaves, one inside the other, do not differ if the first node is in both and the last in none. -/
theorem same {A B : Finset V} (hB : B ⊆ growthNodes N S) (h1 : ClosedOff μ (growthNodes N S) A) (h2 : ClosedOff μ (growthNodes N S) B) (hp : p 0 ∈ A) (hN : p N ∉ B)
    {v : V} (hv : v ∈ B) (hv' : v ∉ A) : False := by
  rcases R.use.cov (B ∩ (growthNodes N S \ A)) (Finset.inter_subset_left.trans hB) ⟨v, Finset.mem_inter.2 ⟨hv, Finset.mem_sdiff.2 ⟨hB hv, hv'⟩⟩⟩ (h2.inter h1.compl) with h | h
  · exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 h).2).2 hp
  · exact hN (Finset.mem_inter.1 h).1

theorem off_cut (hi : i < N) (h : closedBetween μ (S i) (S (i + 1)) = 0) : ClosedOff μ (growthNodes N S) (growthNodes i S) := fun x hx y hy hn => by
  obtain ⟨a, ha, hxa⟩ := closed_nodes.1 hx
  obtain ⟨b, hb, hy⟩ := closed_nodes.1 hy
  rw [R.pre hb hi.le hy] at hn
  by_contra c
  obtain ⟨e, -⟩ := R.link (by omega : a < b) hb hxa hy c
  obtain rfl : a = i := by omega
  subst e
  exact c (Finset.sum_eq_zero_iff.1 (Finset.sum_eq_zero_iff.1 h x hxa) y hy)

/-- If a part falls apart, some set that no passage leaves ends inside it. -/
theorem off_bad (hi : i + 1 < N) (h : ClosedBad S p q μ i) :
    ∃ A, ClosedOff μ (growthNodes N S) A ∧ growthNodes i S ⊆ A ∧ A ⊆ growthNodes (i + 1) S ∧ (∃ v ∈ S (i + 1), v ∈ A) ∧ ∃ v ∈ S (i + 1), v ∉ A := by
  obtain ⟨hne, hl, hr, hj⟩ := h
  have hN := hi.le
  obtain ⟨hp, hq⟩ := R.mem (i + 1) hN
  -- a set `U` around each port that no passage inside the part leaves
  obtain ⟨U, hU, hO, h1, h2⟩ : ∃ U ⊆ S (i + 1), ClosedOff μ (S (i + 1)) U ∧ p (i + 1) ∈ U ∧ q (i + 1) ∉ U := by
    unfold ClosedJoin at hj; push Not at hj
    obtain ⟨U, a, b, c, d⟩ := hj
    exact ⟨U, a, b, c, d⟩
  have none_in : ∀ {v}, closedInn S μ i v = 0 → ∀ x ∈ S i, μ s(x, v) = 0 := fun h x hx => Finset.sum_eq_zero_iff.1 h x hx
  have none_out : ∀ {v}, closedOut S μ (i + 1) v = 0 → ∀ y ∈ S (i + 1 + 1), μ s(v, y) = 0 := fun h y hy => Finset.sum_eq_zero_iff.1 h y hy
  -- no part of a row hangs on a port without passages
  have alone : ∀ W ⊆ S (i + 1), ClosedOff μ (S (i + 1)) W → ∀ r r', (r = p (i + 1) ∧ r' = q (i + 1)) ∨ (r = q (i + 1) ∧ r' = p (i + 1)) → r ∈ W → r' ∉ W →
      closedInn S μ i r = 0 → closedOut S μ (i + 1) r = 0 → False := by
    intro W hW hW' r r' hrr hr hr' z1 z2
    have cl : ClosedOff μ (growthNodes N S) W := fun x hx y hy hn => by
      by_cases c : y ∈ S (i + 1)
      · exact hW' x hx y c hn
      by_cases e : x = r
      · subst e
        obtain ⟨b, hb, hy⟩ := closed_nodes.1 hy
        by_cases b1 : b = i
        · subst b1; rw [Sym2.eq_swap]; exact none_in z1 y hy
        by_cases b2 : b = i + 1 + 1
        · subst b2; exact none_out z2 y hy
        · exact R.far hN hb (hW hx) hy (fun e => c (e ▸ hy)) (by omega) (by omega)
      · have e' : x ≠ r' := fun e => hr' (e ▸ hx)
        refine R.stay hN (hW hx) ?_ ?_ hy c <;> rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    rcases R.use.cov W (hW.trans (growth_sub hN S)) ⟨r, hr⟩ cl with h | h
    · have := R.uniq hN (Nat.zero_le _) (hW h) (R.mem 0 (Nat.zero_le _)).1; omega
    · have := R.uniq hN le_rfl (hW h) (R.mem N le_rfl).1; omega
  -- the part of the row up to the set `W` that holds the port `r'` reached from the left
  have cut : ∀ W ⊆ S (i + 1), ClosedOff μ (S (i + 1)) W → ∀ r r', (r = p (i + 1) ∧ r' = q (i + 1)) ∨ (r = q (i + 1) ∧ r' = p (i + 1)) → r' ∈ W → r ∉ W → r ∈ S (i + 1) →
      closedInn S μ i r = 0 → closedOut S μ (i + 1) r' = 0 → ∃ A, ClosedOff μ (growthNodes N S) A ∧ growthNodes i S ⊆ A ∧ A ⊆ growthNodes (i + 1) S ∧ (∃ v ∈ S (i + 1), v ∈ A) ∧ ∃ v ∈ S (i + 1), v ∉ A := by
    intro W hW hW' r r' hrr hr' hr hrS z1 z2
    have out : ∀ {v}, v ∈ S (i + 1) → v ∉ growthNodes i S := fun hv c => by have := (R.pre hN (by omega) hv).1 c; omega
    refine ⟨growthNodes i S ∪ W, fun x hx y hy hn => ?_, Finset.subset_union_left, Finset.union_subset (sub_pre (Nat.le_succ i)) (hW.trans (growth_sub le_rfl S)),
      ⟨r', hW hr', Finset.mem_union_right _ hr'⟩, r, hrS, fun c => (Finset.mem_union.1 c).elim (out hrS) hr⟩
    rw [Finset.mem_union, not_or] at hn
    obtain ⟨b, hb, hy⟩ := closed_nodes.1 hy
    rw [R.pre hb (by omega) hy] at hn
    by_contra c
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨a, ha, hxa⟩ := closed_nodes.1 hx
      obtain ⟨e, -, -, hy'⟩ := R.link (by omega : a < b) hb hxa hy c
      obtain rfl : a = i := by omega
      subst e
      have : y = r := by
        rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy' with rfl | rfl <;> first | rfl | exact absurd hr' hn.2
      subst this
      exact c (none_in z1 x hxa)
    · by_cases b1 : b = i + 1
      · subst b1; exact c (hW' x hx y hy hn.2)
      · obtain ⟨e, -, hx', -⟩ := R.link (by omega : i + 1 < b) hb (hW hx) hy c
        subst e
        have : x = r' := by
          rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hx' with rfl | rfl <;> first | rfl | exact absurd hx hr
        subst this
        exact c (none_out z2 y hy)
  have hc := hO.compl
  have m1 : q (i + 1) ∈ S (i + 1) \ U := Finset.mem_sdiff.2 ⟨hq, h2⟩
  have m2 : p (i + 1) ∉ S (i + 1) \ U := fun c => (Finset.mem_sdiff.1 c).2 h1
  rcases hl with hl | hl <;> rcases hr with hr | hr
  · exact (alone U hU hO _ _ (Or.inl ⟨rfl, rfl⟩) h1 h2 hl hr).elim
  · exact cut _ Finset.sdiff_subset hc _ _ (Or.inl ⟨rfl, rfl⟩) m1 m2 hp hl hr
  · exact cut U hU hO _ _ (Or.inr ⟨rfl, rfl⟩) h1 h2 hq hl hr
  · exact (alone _ Finset.sdiff_subset hc _ _ (Or.inr ⟨rfl, rfl⟩) m1 m2 hl hr).elim

end ClosedRun
/-! ### A row is a part -/

/-- A cut counts at least `ω`. -/
theorem closed_miss_ge (F : MissFrame G lo N S p q H ω k H') (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hw : GrowthOk G (growthNodes N S) lo hi w) (hi' : i < N) : ω i ≤ missCut G p q H' ω i w := by
  have h0 := F.pos i hi'
  have hc := F.cap i hi'
  have one : ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → ω i ≤ missWeight G (2 * ω i) w s(x, y) := fun x y hx hy => by
    by_cases h : G.Adj x y
    · rw [missWeight_adj h]
      refine (F.low i hi' x y hx hy h).trans (hw x y ⟨h, growth_sub hi'.le S ?_, growth_sub hi' S ?_⟩).1
      · rcases hx with rfl | rfl
        exacts [(hm i hi'.le).1, (hm i hi'.le).2]
      · rcases hy with rfl | rfl
        exacts [(hm _ hi').1, (hm _ hi').2]
    · rw [missWeight_not h]; linarith
  unfold missCut firstCut growthCut mixedCap
  exact le_min (le_min (le_min (one _ _ (Or.inl rfl) (Or.inl rfl)) (one _ _ (Or.inl rfl) (Or.inr rfl))) (le_min (one _ _ (Or.inr rfl) (Or.inl rfl)) (one _ _ (Or.inr rfl) (Or.inr rfl))))
    (le_min (by linarith) (by linarith))

omit [DecidableEq V] in
/-- A cut counts at most each of its links. -/
theorem closed_miss_le {x y : V} (hx : x = p i ∨ x = q i) (hy : y = p (i + 1) ∨ y = q (i + 1)) (h : G.Adj x y) : missCut G p q H' ω i w ≤ w s(x, y) := by
  rw [← missWeight_adj (m := 2 * ω i) (w := w) h]
  unfold missCut firstCut growthCut
  refine (min_le_left _ _).trans ?_
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  exacts [(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)]

omit [DecidableEq V] in
theorem closed_miss_cap : missCut G p q H' ω i w ≤ H' := (min_le_right _ _).trans (min_le_left _ _)

theorem closed_xor_even {a b c : ℕ} {s t : Bool} (h : Even (a + b + c)) (h1 : s = true ↔ Odd b) (h2 : t = true ↔ Odd c) : (s ^^ t) = true ↔ Odd a := by
  rw [Nat.even_iff] at h
  rw [Nat.odd_iff] at *
  cases s <;> cases t <;> simp at * <;> omega

/-- **A tour costs at least the least cost over all states of the cuts**, if `j` is the only cut that is left out and `l` the only part at which the row falls apart. -/
theorem ClosedRun.bound (R : ClosedRun G lo N S p q H ω k H' μ) (h : ∀ i ≤ N, ClosedPart G lo hi (S i) (p i) (q i) (X i) (C i) (D i)) (hw : GrowthOk G (growthNodes N S) lo hi w) {b : Bool}
    (hb : Odd (closedDeg (growthNodes N S) μ (p 0)) ↔ b = true) (hz : ∀ i < N, closedBetween μ (S i) (S (i + 1)) = 0 → i = j) (hbad : ∀ i, i + 1 < N → ClosedBad S p q μ i → i + 1 = l) :
    closedRow G N p q H' ω X C D b j l w ≤ closedCost (growthNodes N S) μ w := by
  have F := R.frame
  have ex : ∀ i, ∃ σ, i < N → ClosedDesc G S p q μ w b j (missCut G p q H' ω i w) i σ := fun i => by
    by_cases hi' : i < N
    · obtain ⟨σ, hσ⟩ := closed_desc (G := G) (b := b) (j := j) (w := w) (μ := μ) (m := missCut G p q H' ω i w) ((F.pos i hi').le.trans (closed_miss_ge F R.mem hw hi')) (R.mem i hi'.le) (R.mem (i + 1) hi')
        (fun x hx y hy hne => by
          obtain ⟨-, a, b, c⟩ := R.link (Nat.lt_succ_self i) hi' hx hy hne
          exact ⟨a, b, c, closed_miss_le b c a⟩)
        (by rw [← hb, ← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, R.parity hi']) (hz i hi')
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨.zero, fun h => absurd h hi'⟩
  choose σ hσ using ex
  let c : ℕ → ClosedCross := fun i => if i = 0 then .more false false else σ (i - 1)
  have c1 : ∀ i, c (i + 1) = σ i := fun i => by simp [c]
  have memc : ∀ i ≤ N, c i ∈ closedStates b := fun i hi' => by
    rcases i with _ | i
    · exact closed_mem.2 rfl
    · rw [c1]; exact (hσ i (by omega)).mem
  refine (closed_least_le memc).trans ?_
  have ok : ∀ i ≤ N, GrowthOk G (S i) lo hi w := fun i hi' a b hab => hw a b ⟨hab.1, growth_sub hi' S hab.2.1, growth_sub hi' S hab.2.2⟩
  have pay : ∀ i ≤ N, ∀ σ', (i < N → σ' = σ i) → closedPay (p i = q i) (i = l) (X i w) (C i w) (D i w) (c i) σ' ≤ closedCost (S i) μ w := fun i hi' σ' hs => by
    have U := R.part hi'
    unfold closedPay
    split_ifs with h1 h2 h3
    · rw [← h1] at U
      exact (h i hi').round w (ok i hi') μ (R.part hi') (U.port (R.mem i hi').1) fun A _ _ hA => h1 ▸ hA
    all_goals
      obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by
        have : i ≠ 0 := fun e => h1 (by rw [e]; exact F.first)
        omega⟩
      have hN : n + 1 < N := lt_of_le_of_ne hi' fun e => h1 (by rw [e]; exact F.last)
      rw [hs hN] at *
      rw [c1] at *
      have dn := hσ n (by omega)
      have dn' := hσ (n + 1) hN
      have par := R.even_q hN
      have por := U.ports (R.mem _ hi').1 (R.mem _ hi').2 h1
      have od := closed_xor_even par (dn.head h1) (dn'.tail h1)
    · refine (h _ hi').walk w (ok _ hi') μ U ?_
      rw [← Nat.not_even_iff_odd, por, Nat.not_even_iff_odd]
      exact od.1 h2
    · have ev : Even (closedDeg (S (n + 1)) μ (p (n + 1))) := by
        rw [por, ← Nat.not_odd_iff_even]
        exact fun h => h2 (od.2 h)
      refine (h _ hi').round w (ok _ hi') μ U ev (by_contra fun hj => h3.2 (hbad n hN ⟨h1, dn.headSolo h1 ?_, dn'.tailSolo h1 ?_, hj⟩))
      · exact (Bool.and_eq_true_iff.1 h3.1).1
      · exact (Bool.and_eq_true_iff.1 h3.1).2
    · have ev : Even (closedDeg (S (n + 1)) μ (p (n + 1))) := by
        rw [por, ← Nat.not_odd_iff_even]
        exact fun h => h2 (od.2 h)
      exact (h _ hi').split w (ok _ hi') μ U ev
  rw [R.weight w, Finset.sum_range_succ, closedSum, Finset.sum_add_distrib]
  have s1 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => pay i (Finset.mem_range.1 hi').le (c (i + 1)) fun _ => c1 i
  have s2 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => (hσ i (Finset.mem_range.1 hi')).cost
  have s3 := pay N le_rfl .zero fun h => absurd h (lt_irrefl _)
  simp only [c1] at s1 ⊢
  linarith

/-- If the ends are joined, no cut is left out and the row falls apart nowhere. -/
theorem ClosedRun.whole (R : ClosedRun G lo N S p q H ω k H' μ) (J : ClosedJoin (growthNodes N S) (p 0) (p N) μ) :
    (∀ i < N, closedBetween μ (S i) (S (i + 1)) ≠ 0) ∧ ∀ i, i + 1 < N → ¬ ClosedBad S p q μ i :=
  ⟨fun _ hi' h => R.stop hi' (J _ (ClosedRun.sub_pre hi'.le) (R.off_cut hi' h) R.start), fun i hi' h => by
    obtain ⟨A, a1, a2, a3, -⟩ := R.off_bad hi' h
    exact R.stop hi' (a3 (J A (a3.trans (ClosedRun.sub_pre hi'.le)) a1 (a2 R.start)))⟩

theorem ClosedRun.mono (R : ClosedRun G lo N S p q H ω k H' μ) {a b : ℕ} (hab : a < b) (hb : b ≤ N) : growthNodes a S ⊆ growthNodes b S ∧ p b ∈ growthNodes b S ∧ p b ∉ growthNodes a S :=
  ⟨fun v hv => by obtain ⟨c, hc, h⟩ := closed_nodes.1 hv; exact closed_nodes.2 ⟨c, by omega, h⟩, closed_nodes.2 ⟨b, le_rfl, (R.mem b hb).1⟩, fun h => by
    have := (R.pre hb (by omega) (R.mem b hb).1).1 h; omega⟩

/-- **A row of parts is a part**: for any number of parts, any kinds of cuts and all weights in the intervals, with `closedWalk`, `closedRound` and `closedSplit`. -/
theorem closed_row (F : MissFrame G lo N S p q H ω k H') (h : ∀ i ≤ N, ClosedPart G lo hi (S i) (p i) (q i) (X i) (C i) (D i)) :
    ClosedPart G lo hi (growthNodes N S) (p 0) (p N) (closedWalk G N p q H' ω X C D) (closedRound G N p q H' ω X C D) (closedSplit G N p q H' ω X C D) := by
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi' => ⟨(h i hi').memp, (h i hi').memq⟩
  have hN := closed_nodes.2 ⟨N, le_rfl, (hm N le_rfl).1⟩
  refine ⟨closed_nodes.2 ⟨0, Nat.zero_le _, (hm 0 (Nat.zero_le _)).1⟩, hN, fun w hw μ U ho => ?_, fun w hw μ U he J => ?_, fun w hw μ U he => ?_⟩
  · have R : ClosedRun G lo N S p q H ω k H' μ := ⟨F, hm, U⟩
    obtain ⟨a, b⟩ := R.whole (U.join_of_odd ho)
    exact R.bound h hw (by simp [ho]) (fun i hi' h => absurd h (a i hi')) fun i hi' h => absurd h (b i hi')
  · have R : ClosedRun G lo N S p q H ω k H' μ := ⟨F, hm, U⟩
    obtain ⟨a, b⟩ := R.whole J
    exact R.bound h hw (by simp [he]) (fun i hi' h => absurd h (a i hi')) fun i hi' h => absurd h (b i hi')
  · have R : ClosedRun G lo N S p q H ω k H' μ := ⟨F, hm, U⟩
    have hb : Odd (closedDeg (growthNodes N S) μ (p 0)) ↔ false = true := by simp [he]
    -- a cut that is left out and a part at which the row falls apart exclude each other
    have two : ∀ i j, i + 1 < N → j < N → ClosedBad S p q μ i → closedBetween μ (S j) (S (j + 1)) = 0 → False := fun i j hi' hj hB hZ => by
      obtain ⟨A, a1, a2, a3, ⟨v, v1, v2⟩, u, u1, u2⟩ := R.off_bad hi' hB
      have hO := R.off_cut hj hZ
      by_cases c : j < i + 1
      · exact R.same (a3.trans (ClosedRun.sub_pre hi'.le)) hO a1 R.start (fun h => R.stop hi' (a3 h)) v2 fun h => by have := (R.pre hi'.le hj.le v1).1 h; omega
      · exact R.same (ClosedRun.sub_pre hj.le) a1 hO (a2 R.start) (R.stop hj) ((R.pre hi'.le hj.le u1).2 (by omega)) u2
    have cuts : ∀ i j, i < j → j < N → closedBetween μ (S i) (S (i + 1)) = 0 → closedBetween μ (S j) (S (j + 1)) = 0 → False := fun i j hij hj h1 h2 => by
      obtain ⟨-, c2, c3⟩ := R.mono hij hj.le
      exact R.same (ClosedRun.sub_pre hj.le) (R.off_cut (hij.trans hj) h1) (R.off_cut hj h2) R.start (R.stop hj) c2 c3
    have bads : ∀ i j, i < j → j + 1 < N → ClosedBad S p q μ i → ClosedBad S p q μ j → False := fun i j hij hj h1 h2 => by
      obtain ⟨A, a1, a2, a3, -⟩ := R.off_bad (by omega) h1
      obtain ⟨A', b1, -, b3, ⟨v, v1, v2⟩, -⟩ := R.off_bad hj h2
      exact R.same (b3.trans (ClosedRun.sub_pre hj.le)) a1 b1 (a2 R.start) (fun h => R.stop hj (b3 h)) v2 fun h => by have := (R.pre hj.le (by omega) v1).1 (a3 h); omega
    by_cases c : ∃ j < N, closedBetween μ (S j) (S (j + 1)) = 0
    · obtain ⟨j, hj, hZ⟩ := c
      refine ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_range.2 (by omega : j < N + 1)))).trans (R.bound h hw hb (fun i hi' h' => ?_) fun i hi' h' => (two i j hi' hj h' hZ).elim)
      rcases lt_trichotomy i j with t | t | t
      exacts [(cuts i j t hj h' hZ).elim, t, (cuts j i t hi' hZ h').elim]
    · have hz : ∀ i < N, closedBetween μ (S i) (S (i + 1)) = 0 → i = N := fun i hi' h' => absurd ⟨i, hi', h'⟩ c
      by_cases d : ∃ l, l + 1 < N ∧ ClosedBad S p q μ l
      · obtain ⟨l, hl, hB⟩ := d
        refine ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.2 (by omega : l + 1 < N + 1)))).trans (R.bound h hw hb hz fun i hi' h' => ?_)
        rcases lt_trichotomy i l with t | t | t
        exacts [(bads i l t hl h' hB).elim, by rw [t], (bads l i t hi' hB h').elim]
      · exact ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.2 (Nat.succ_pos N)))).trans (R.bound h hw hb hz fun i hi' h' => absurd ⟨i, hi', h'⟩ d)

/-! ### Every part of the older files is one -/

omit [DecidableEq V] in
/-- A single node costs nothing. -/
theorem closed_node (v : V) : ClosedPart G lo hi {v} v v (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  have z : ∀ (μ : Sym2 V → ℕ) (w : Sym2 V → ℝ), ClosedUse G {v} v v μ → 0 ≤ closedCost {v} μ w := fun μ w U => by
    have : μ s(v, v) = 0 := by_contra fun c => G.loopless.irrefl v (U.link v (by simp) v (by simp) c)
    simp [closedCost, this]
  exact ⟨by simp, by simp, fun w _ μ U _ => z μ w U, fun w _ μ U _ _ => z μ w U, fun w _ μ U _ => z μ w U⟩

/-- **A tree of first visits**, built from the passages: from `p` on along passages, and from `q` at the price `h` if the ports need not be joined (`E`). -/
theorem closed_tree {T : Finset V} {a b : V} {E : Prop} {h : ℝ} (U : ClosedUse G T a b μ) (ha : a ∈ T) (hb : b ∈ T) (J : ¬ E → ClosedJoin T a b μ) (h0 : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → 0 ≤ w s(x, y))
    (hh : 0 ≤ h) (hw : w s(b, b) = h) : ∀ n, n + 1 ≤ T.card → ∃ A ⊆ T, a ∈ A ∧ A.card = n + 1 ∧ ∃ (r : V → ℕ) (u : V → V), Set.InjOn r A ∧ (∀ v ∈ A, r a ≤ r v ∧ r v ≤ n) ∧
      (∀ v ∈ A, v ≠ a → (u v ∈ A ∧ μ s(u v, v) ≠ 0 ∧ r (u v) < r v) ∨ (E ∧ v = b ∧ u v = b)) ∧ ∑ v ∈ A.erase a, w s(u v, v) ≤ closedCost A μ w + if b ∈ A then h else 0
  | 0, _ => ⟨{a}, by simpa using ha, by simp, by simp, fun _ => 0, id, by simp, by simp, fun v hv hne => absurd (Finset.mem_singleton.1 hv) hne, by
      have : μ s(a, a) = 0 := by_contra fun c => G.loopless.irrefl a (U.link a ha a ha c)
      have : closedCost {a} μ w = 0 := by simp [closedCost, this]
      rw [this]; simp only [Finset.erase_singleton, Finset.sum_empty, zero_add]; split_ifs <;> simp [hh]⟩
  | n + 1, hn => by
    obtain ⟨A, hA, haA, hc, r, u, r1, r2, r3, r4⟩ := closed_tree U ha hb J h0 hh hw n (by omega)
    -- what a new node `x` with the predecessor `y` changes
    have grow : ∀ x ∈ T, x ∉ A → ∀ y, ((y ∈ A ∧ μ s(y, x) ≠ 0) ∨ (E ∧ x = b ∧ y = b)) → w s(y, x) + (if b ∈ A then h else 0) ≤ closedCost (insert x A) μ w - closedCost A μ w + (if b ∈ insert x A then h else 0) →
        ∃ A ⊆ T, a ∈ A ∧ A.card = n + 1 + 1 ∧ ∃ (r : V → ℕ) (u : V → V), Set.InjOn r A ∧ (∀ v ∈ A, r a ≤ r v ∧ r v ≤ n + 1) ∧
          (∀ v ∈ A, v ≠ a → (u v ∈ A ∧ μ s(u v, v) ≠ 0 ∧ r (u v) < r v) ∨ (E ∧ v = b ∧ u v = b)) ∧ ∑ v ∈ A.erase a, w s(u v, v) ≤ closedCost A μ w + if b ∈ A then h else 0 := by
      intro x hx hxA y hy hle
      have ne : ∀ {v}, v ∈ A → v ≠ x := fun hv e => hxA (e ▸ hv)
      have ra : ∀ {v}, v ∈ A → Function.update r x (n + 1) v = r v := fun hv => Function.update_of_ne (ne hv) _ _
      have ua : ∀ {v}, v ∈ A → Function.update u x y v = u v := fun hv => Function.update_of_ne (ne hv) _ _
      refine ⟨insert x A, Finset.insert_subset hx hA, Finset.mem_insert_of_mem haA, by rw [Finset.card_insert_of_notMem hxA, hc], Function.update r x (n + 1), Function.update u x y, ?_, ?_, ?_, ?_⟩
      · intro v hv v' hv' e
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hv) with rfl | k <;> rcases Finset.mem_insert.1 (Finset.mem_coe.1 hv') with rfl | k'
        · rfl
        · rw [Function.update_self, ra k'] at e; have := (r2 _ k').2; omega
        · rw [Function.update_self, ra k] at e; have := (r2 _ k).2; omega
        · rw [ra k, ra k'] at e; exact r1 k k' e
      · intro v hv
        rw [ra haA]
        rcases Finset.mem_insert.1 hv with rfl | hv
        · rw [Function.update_self]; have := (r2 a haA).2; omega
        · rw [ra hv]; have := r2 v hv; omega
      · intro v hv hne
        rcases Finset.mem_insert.1 hv with rfl | hv
        · rw [Function.update_self, Function.update_self]
          refine hy.imp (fun ⟨h1, h2⟩ => ⟨Finset.mem_insert_of_mem h1, h2, ?_⟩) id
          rw [ra h1]; have := (r2 y h1).2; omega
        · rw [ua hv, ra hv]
          refine (r3 v hv hne).imp (fun ⟨h1, h2, h3⟩ => ⟨Finset.mem_insert_of_mem h1, h2, ?_⟩) id
          rw [ra h1]; exact h3
      · rw [Finset.erase_insert_of_ne (ne haA).symm, Finset.sum_insert fun c => hxA (Finset.mem_of_mem_erase c), Function.update_self,
          Finset.sum_congr rfl fun v hv => by rw [ua (Finset.mem_of_mem_erase hv)]]
        linarith
    have pos : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ (μ s(x, y) : ℝ) * w s(x, y) := fun x hx y hy => by
      by_cases c : μ s(x, y) = 0
      · simp [c]
      · exact mul_nonneg (Nat.cast_nonneg _) (h0 x hx y hy (U.link x hx y hy c))
    have ins : ∀ x ∈ T, x ∉ A → closedCost (insert x A) μ w - closedCost A μ w = ∑ y ∈ A, (μ s(y, x) : ℝ) * w s(y, x) := fun x hx hxA => by
      have z : μ s(x, x) = 0 := by_contra fun c => G.loopless.irrefl x (U.link x hx x hx c)
      unfold closedCost
      rw [Finset.sum_insert hxA, Finset.sum_insert hxA, z]
      simp only [Finset.sum_insert hxA, Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun y (_ : y ∈ A) => by rw [Sym2.eq_swap (a := x)]]
      push_cast; ring
    obtain ⟨x₀, x1, x2⟩ : ∃ x ∈ T, x ∉ A := by
      by_contra c; push Not at c
      have := Finset.card_le_card (show T ⊆ A from c); omega
    by_cases c : ClosedOff μ T A
    · -- `A` is one of two pieces: go on at the port `b`
      have hbA : b ∉ A := fun hb' => by
        rcases U.cov (T \ A) Finset.sdiff_subset ⟨x₀, Finset.mem_sdiff.2 ⟨x1, x2⟩⟩ c.compl with d | d
        exacts [(Finset.mem_sdiff.1 d).2 haA, (Finset.mem_sdiff.1 d).2 hb']
      have hE : E := by_contra fun hE => hbA (J hE A hA c haA)
      refine grow b hb hbA b (Or.inr ⟨hE, rfl, rfl⟩) ?_
      rw [ins b hb hbA, ite_eq_right hbA, ite_eq_left (Finset.mem_insert_self _ _), hw]
      have := Finset.sum_nonneg fun y (hy : y ∈ A) => pos y (hA hy) b hb
      linarith
    · unfold ClosedOff at c; push Not at c
      obtain ⟨y, hy, x, hx, hxA, hne⟩ := c
      refine grow x hx hxA y (Or.inl ⟨hy, hne⟩) ?_
      rw [ins x hx hxA]
      have h1 := Finset.single_le_sum (f := fun y => (μ s(y, x) : ℝ) * w s(y, x)) (fun y hy => pos y (hA hy) x hx) hy
      have h2 : w s(y, x) ≤ (μ s(y, x) : ℝ) * w s(y, x) :=
        le_mul_of_one_le_left (h0 y (hA hy) x hx (U.link y (hA hy) x hx hne)) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne)
      have h3 : (if b ∈ A then h else 0) ≤ if b ∈ insert x A then h else 0 := by
        by_cases e : b ∈ A
        · simp [e]
        · rw [ite_eq_right e]; split_ifs <;> simp [hh]
      linarith

/-- **Every part with an offline bound of the older files is a part here**: `Z` for a walk and for a round trip, and `Z - H` for two round trips. -/
theorem closed_old {T : Finset V} {a b : V} {h : ℝ} {Z : (Sym2 V → ℝ) → ℝ} (O : GrowthOff G T lo hi T a b h Z) (hZ : MixedLocal G T Z) (ha : a ∈ T) (hb : b ∈ T)
    (h0 : ∀ x y, BranchLink G T x y → 0 ≤ lo s(x, y)) (hh : 0 ≤ h) : ClosedPart G lo hi T a b Z Z fun w => Z w - h := by
  have key : ∀ w, GrowthOk G T lo hi w → ∀ μ, ClosedUse G T a b μ → ∀ (E : Prop) (e : ℝ), (¬ E → ClosedJoin T a b μ) → 0 ≤ e → (E → h ≤ e) → Z w ≤ closedCost T μ w + e := by
    intro w hw μ U E e J he hE
    let w' : Sym2 V → ℝ := fun x => if x = s(b, b) then e else w x
    have same : ∀ {x y}, x ≠ y → w' s(x, y) = w s(x, y) := fun {x y} hne => ite_eq_right fun c => hne (by
      rcases Sym2.eq_iff.1 c with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h1.trans h2.symm)
    have ok : GrowthOk G T lo hi w' := fun x y hxy => by rw [same hxy.1.ne]; exact hw x y hxy
    obtain ⟨A, hA, -, hc, r, u, r1, r2, r3, r4⟩ := closed_tree (w := w') U ha hb J (fun x hx y hy hxy => (h0 x y ⟨hxy, hx, hy⟩).trans (ok x y ⟨hxy, hx, hy⟩).1) he (ite_eq_left rfl) (T.card - 1)
      (by have := Finset.card_pos.2 ⟨a, ha⟩; omega)
    obtain rfl : A = T := Finset.eq_of_subset_of_card_le hA (by omega)
    have k1 := O w' ok r u a r1 ha (fun v hv => (r2 v hv).1) fun v hv hne => (r3 v hv hne).imp (fun ⟨h1, h2, h3⟩ => ⟨h1, U.link _ h1 v hv h2, h3⟩) fun ⟨h1, h2, h3⟩ => ⟨Or.inr h2, by
      rw [h3, h2]; exact (hE h1).trans (ite_eq_left rfl).ge⟩
    have k2 : closedCost A μ w' = closedCost A μ w := by
      unfold closedCost
      congr 1
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      by_cases c : μ s(x, y) = 0
      · simp [c]
      · rw [same (U.link x hx y hy c).ne]
    rw [hZ w w' fun x _ y _ hxy => (same hxy.ne).symm]
    rw [k2, ite_eq_left hb] at r4
    exact k1.trans r4
  refine ⟨ha, hb, fun w hw μ U ho => ?_, fun w hw μ U _ J => ?_, fun w hw μ U _ => ?_⟩
  · simpa using key w hw μ U False 0 (fun _ => U.join_of_odd ho) le_rfl False.elim
  · simpa using key w hw μ U False 0 (fun _ => J) le_rfl False.elim
  · have := key w hw μ U True h (fun c => absurd trivial c) hh fun _ => le_rfl
    linarith

/-! ### Tours -/

/-- **Every offline walk from port to port costs at least `X`.** -/
theorem closed_walk_le {T : Finset V} {a b : V} {x c d : (Sym2 V → ℝ) → ℝ} (h : ClosedPart G lo hi T a b x c d) (hab : a ≠ b) (hw : GrowthOk G T lo hi w) {P : List V} (hP : ModesTour G T a b P) :
    x w ≤ walkWeight w P := by
  obtain ⟨h1, -, h3, h4⟩ := closed_tour (w := w) hP
  exact h3 ▸ h.walk w hw _ h1 (h4 hab)

/-- **Every closed offline tour costs at least `C`.** -/
theorem closed_round_le {T : Finset V} {a b : V} {x c d : (Sym2 V → ℝ) → ℝ} (h : ClosedPart G lo hi T a b x c d) (hw : GrowthOk G T lo hi w) {P : List V} (hP : ModesTour G T a a P) :
    c w ≤ walkWeight w P := by
  obtain ⟨h1, -, h3, -⟩ := closed_tour (w := w) hP
  obtain ⟨l, rfl⟩ : ∃ l, P = a :: l := by
    match P, hP.head with
    | x :: l, h => exact ⟨l, by rw [Option.some.inj h]⟩
  refine h3 ▸ h.round w hw _ ⟨h1.link, fun v hv e _ => h1.even v hv e e, fun U hU hne hO => Or.inl ((h1.cov U hU hne hO).elim id id)⟩ (h1.port h.memp) fun U _ hO ha => ?_
  exact closed_count_off l a hP.chain hO ha b ((hP.mem b).2 h.memq)
/-! ## The new bound against the least links -/

section Compare

variable {z : ℕ → ℝ} {b : Bool} {δ κ : ℝ}

omit [DecidableEq V] in
/-- A link of a cut costs at least the least link. -/
theorem closed_link_ge {x y : Bool} (h0 : 0 ≤ missCut G p q H' ω i w) : missCut G p q H' ω i w ≤ closedLink G p q (missCut G p q H' ω i w) w i x y := by
  unfold closedLink closedPort
  by_cases h : G.Adj (if x then q i else p i) (if y then q (i + 1) else p (i + 1))
  · rw [missWeight_adj h]
    exact closed_miss_le (by cases x <;> simp) (by cases y <;> simp) h
  · rw [missWeight_not h]; linarith

/-- The states are those of a cut that is passed once, or more than twice. -/
theorem closed_odd_state {σ : ClosedCross} (h : σ ∈ closedStates true) : (∃ x y, σ = .one x y) ∨ ∃ x y, σ = .more x y := by
  rw [closed_mem] at h
  cases σ
  · cases h
  · exact Or.inl ⟨_, _, rfl⟩
  · cases h
  · exact Or.inr ⟨_, _, rfl⟩

omit [DecidableEq V] in
theorem closed_pay_ge {same cut : Prop} [Decidable same] [Decidable cut] {x c d z e : ℝ} {σ σ' : ClosedCross} (hx : z ≤ x) (hc : z ≤ c) (hd : ¬ same → ¬ ((σ.headSolo && σ'.tailSolo) = true ∧ ¬ cut) → z - e ≤ d) (he : 0 ≤ e) :
    z - e ≤ closedPay same cut x c d σ σ' := by
  unfold closedPay
  split_ifs with h1 h2 h3
  · linarith
  · linarith
  · linarith
  · exact hd h1 h3

/-- **A walk from end to end: never below the least links.**  `z i` is any number that part `i` costs in one walk or in one round trip; two round trips may cost `H i` less, as in the older files. -/
theorem closed_walk_ge (F : MissFrame G lo N S p q H ω k H') (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hw : GrowthOk G (growthNodes N S) lo hi w)
    (h : ∀ i ≤ N, z i ≤ X i w ∧ z i ≤ C i w ∧ z i - H i ≤ D i w) :
    ∑ i ∈ Finset.range (N + 1), z i + ∑ i ∈ Finset.range N, missCut G p q H' ω i w ≤ closedWalk G N p q H' ω X C D w := by
  obtain ⟨c, hc, e⟩ := closed_least_eq (b := true) (P := fun i => closedPay (p i = q i) (i = 0) (X i w) (C i w) (D i w)) (K := fun i => closedCut G p q true N (missCut G p q H' ω i w) w i) (N := N)
  have m0 : ∀ i < N, 0 < ω i ∧ ω i ≤ missCut G p q H' ω i w := fun i hi' => ⟨F.pos i hi', closed_miss_ge F hm hw hi'⟩
  -- a cut that is passed more than twice pays for the parts on both sides
  let s : ℕ → ℝ := fun n => if n = 0 then 0 else if (c n).headSolo then 0 else ω (n - 1)
  have cs : ∀ i, (c i).headSolo = (c i).tailSolo := fun i => by rcases closed_odd_state (hc i) with ⟨x, y, e⟩ | ⟨x, y, e⟩ <;> rw [e] <;> rfl
  have s0 : ∀ n ≤ N, 0 ≤ s n := fun n hn => by
    simp only [s]; split_ifs
    exacts [le_rfl, le_rfl, (m0 (n - 1) (by omega)).1.le]
  have K : ∀ i < N, missCut G p q H' ω i w + 2 * s (i + 1) ≤ closedCut G p q true N (missCut G p q H' ω i w) w i (c (i + 1)) := fun i hi' => by
    obtain ⟨h1, h2⟩ := m0 i hi'
    rcases closed_odd_state (hc (i + 1)) with ⟨x, y, e⟩ | ⟨x, y, e⟩
    · simp only [s, e, ClosedCross.headSolo, closedCut, Nat.add_sub_cancel]
      have := closed_link_ge (x := x) (y := y) (h1.le.trans h2)
      simpa using this
    · simp only [s, e, ClosedCross.headSolo, closedCut, Nat.add_sub_cancel]
      simp; linarith
  have P : ∀ i ≤ N, ∀ σ' t, 0 ≤ t → (σ'.tailSolo = false → i < N → ω i ≤ t) → z i - (s i + t) ≤ closedPay (p i = q i) (i = 0) (X i w) (C i w) (D i w) (c i) σ' := fun i hi' σ' t t0 ht => by
    obtain ⟨h1, h2, h3⟩ := h i hi'
    refine closed_pay_ge h1 h2 (fun k1 k2 => ?_) (add_nonneg (s0 i hi') t0)
    have i0 : i ≠ 0 := fun e => k1 (by rw [e]; exact F.first)
    have iN : i < N := lt_of_le_of_ne hi' fun e => k1 (by rw [e]; exact F.last)
    by_cases u : (c i).headSolo = true
    · have : σ'.tailSolo = false := by
        by_contra v
        exact k2 ⟨by rw [u, (Bool.not_eq_false _).mp v]; rfl, i0⟩
      have := ht this iN
      have := (F.heavy i iN).1
      have := s0 i hi'
      linarith
    · have : s i = ω (i - 1) := by simp only [s]; rw [ite_eq_right i0, ite_eq_right u]
      have := (F.heavy (i - 1) (by omega)).2
      rw [show i - 1 + 1 = i by omega] at this
      linarith
  have pre : ∀ n ≤ N, ∑ i ∈ Finset.range n, (z i + missCut G p q H' ω i w) + s n ≤ closedSum (fun i => closedPay (p i = q i) (i = 0) (X i w) (C i w) (D i w)) (fun i => closedCut G p q true N (missCut G p q H' ω i w) w i) c n := by
    intro n hn
    induction n with
    | zero => simp [closedSum, s]
    | succ n ih =>
      have h1 := ih (by omega)
      have h2 := K n (by omega)
      have h3 := P n (by omega) (c (n + 1)) (s (n + 1)) (s0 _ hn) fun u _ => by
        rw [← cs] at u
        simp only [s, Nat.add_sub_cancel]; simp [u]
      unfold closedSum at *
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  have h1 := pre N le_rfl
  have h2 := P N le_rfl .zero 0 le_rfl fun u _ => by cases u
  unfold closedWalk closedRow
  rw [e, Finset.sum_range_succ]
  rw [Finset.sum_add_distrib] at h1
  linarith

/-- **An even number of passages: never below the least links**, up to the cut `j` that is left out. -/
theorem closed_even_ge (F : MissFrame G lo N S p q H ω k H') (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hw : GrowthOk G (growthNodes N S) lo hi w)
    (h : ∀ i ≤ N, z i ≤ X i w ∧ z i ≤ C i w ∧ z i - H i ≤ D i w) (j l : ℕ) :
    ∑ i ∈ Finset.range (N + 1), z i + ∑ i ∈ Finset.range N, missCut G p q H' ω i w - (if j < N then missCut G p q H' ω j w else 0) ≤ closedRow G N p q H' ω X C D false j l w := by
  obtain ⟨c, hc, e⟩ := closed_least_eq (b := false) (P := fun i => closedPay (p i = q i) (i = l) (X i w) (C i w) (D i w)) (K := fun i => closedCut G p q false j (missCut G p q H' ω i w) w i) (N := N)
  have m0 : ∀ i < N, 0 < ω i ∧ ω i ≤ missCut G p q H' ω i w := fun i hi' => ⟨F.pos i hi', closed_miss_ge F hm hw hi'⟩
  have K : ∀ i < N, (if i = j then 0 else missCut G p q H' ω i w + ω i) ≤ closedCut G p q false j (missCut G p q H' ω i w) w i (c (i + 1)) := fun i hi' => by
    obtain ⟨h1, h2⟩ := m0 i hi'
    have lk : ∀ x y, missCut G p q H' ω i w ≤ closedLink G p q (missCut G p q H' ω i w) w i x y := fun x y => closed_link_ge (h1.le.trans h2)
    have := hc (i + 1)
    rw [closed_mem] at this
    cases u : c (i + 1) with
    | zero => simp only [closedCut]; split_ifs <;> linarith
    | one x y => rw [u] at this; cases this
    | two x y x' y' => have := lk x y; have := lk x' y'; simp only [closedCut]; split_ifs <;> linarith
    | more x y => simp only [closedCut]; split_ifs <;> linarith
  have P : ∀ i ≤ N, ∀ σ' t, 0 ≤ t → (i ≠ 0 → i < N → H i ≤ t) → z i - t ≤ closedPay (p i = q i) (i = l) (X i w) (C i w) (D i w) (c i) σ' := fun i hi' σ' t t0 ht => by
    obtain ⟨h1, h2, h3⟩ := h i hi'
    refine closed_pay_ge h1 h2 (fun k1 _ => ?_) t0
    have := ht (fun e => k1 (by rw [e]; exact F.first)) (lt_of_le_of_ne hi' fun e => k1 (by rw [e]; exact F.last))
    linarith
  -- what the cuts before part `n` leave for it
  let s : ℕ → ℝ := fun n => if n ≤ j then (if n = 0 then 0 else ω (n - 1)) else - missCut G p q H' ω j w
  have pre : ∀ n ≤ N, ∑ i ∈ Finset.range n, (z i + missCut G p q H' ω i w) + s n ≤ closedSum (fun i => closedPay (p i = q i) (i = l) (X i w) (C i w) (D i w)) (fun i => closedCut G p q false j (missCut G p q H' ω i w) w i) c n := by
    intro n hn
    induction n with
    | zero => simp [closedSum, s]
    | succ n ih =>
      have h1 := ih (by omega)
      have h2 := K n (by omega)
      obtain ⟨o1, o2⟩ := m0 n (by omega)
      unfold closedSum at *
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rcases le_or_gt n j with nj | nj
      · have h3 := P n (by omega) (c (n + 1)) (s n) (by
          simp only [s, ite_eq_left nj]; split_ifs with u
          exacts [le_rfl, (m0 (n - 1) (by omega)).1.le]) fun u _ => by
            simp only [s, ite_eq_left nj, ite_eq_right u]
            have := (F.heavy (n - 1) (by omega)).2
            rwa [show n - 1 + 1 = n by omega] at this
        by_cases u : n = j
        · subst u
          rw [ite_eq_left rfl] at h2
          have : s (n + 1) = - missCut G p q H' ω n w := by simp [s]
          linarith
        · rw [ite_eq_right u] at h2
          have : s (n + 1) = ω n := by simp only [s]; rw [ite_eq_left (by omega : n + 1 ≤ j)]; simp
          linarith
      · have h3 := P n (by omega) (c (n + 1)) (ω n) o1.le fun _ hn' => (F.heavy n hn').1
        rw [ite_eq_right (by omega : ¬ n = j)] at h2
        have e1 : s (n + 1) = - missCut G p q H' ω j w := by simp only [s]; rw [ite_eq_right (by omega)]
        have e2 : s n = - missCut G p q H' ω j w := by simp only [s]; rw [ite_eq_right (by omega)]
        linarith
  have h1 := pre N le_rfl
  have h2 := P N le_rfl .zero 0 le_rfl fun _ u => absurd u (lt_irrefl _)
  have h3 : - (if j < N then missCut G p q H' ω j w else 0) ≤ s N := by
    have n0 := F.some
    by_cases u : j < N
    · rw [ite_eq_left u]; simp only [s]; rw [ite_eq_right (by omega)]
    · rw [ite_eq_right u]; simp only [s]; rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      have := (m0 (N - 1) (by omega)).1; linarith
  unfold closedRow
  rw [e, Finset.sum_range_succ]
  rw [Finset.sum_add_distrib] at h1
  linarith

/-- **An even number of passages pays every cut twice**, but for the cut `j` that is left out: here two round trips through a part must cost at least `z i`. -/
theorem closed_even_twice (F : MissFrame G lo N S p q H ω k H') (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hw : GrowthOk G (growthNodes N S) lo hi w)
    (h : ∀ i ≤ N, z i ≤ X i w ∧ z i ≤ C i w ∧ z i ≤ D i w) (j l : ℕ) :
    ∑ i ∈ Finset.range (N + 1), z i + 2 * ∑ i ∈ Finset.range N, missCut G p q H' ω i w - (if j < N then 2 * missCut G p q H' ω j w else 0) ≤ closedRow G N p q H' ω X C D false j l w := by
  obtain ⟨c, hc, e⟩ := closed_least_eq (b := false) (P := fun i => closedPay (p i = q i) (i = l) (X i w) (C i w) (D i w)) (K := fun i => closedCut G p q false j (missCut G p q H' ω i w) w i) (N := N)
  have m0 : ∀ i < N, 0 ≤ missCut G p q H' ω i w := fun i hi' => (F.pos i hi').le.trans (closed_miss_ge F hm hw hi')
  have K : ∀ i < N, 2 * missCut G p q H' ω i w - (if i = j then 2 * missCut G p q H' ω j w else 0) ≤ closedCut G p q false j (missCut G p q H' ω i w) w i (c (i + 1)) := fun i hi' => by
    have h1 := m0 i hi'
    have lk : ∀ x y, missCut G p q H' ω i w ≤ closedLink G p q (missCut G p q H' ω i w) w i x y := fun x y => closed_link_ge h1
    have := hc (i + 1)
    rw [closed_mem] at this
    by_cases ij : i = j
    · subst ij
      cases u : c (i + 1) with
      | zero => simp [closedCut]
      | one x y => rw [u] at this; cases this
      | two x y x' y' => have := lk x y; have := lk x' y'; simp only [closedCut, ite_true]; linarith
      | more x y => simp only [closedCut, ite_true]; simp; linarith
    · rw [ite_eq_right ij]
      cases u : c (i + 1) with
      | zero => simp only [closedCut, ite_eq_right ij]; linarith
      | one x y => rw [u] at this; cases this
      | two x y x' y' => have := lk x y; have := lk x' y'; simp only [closedCut]; linarith
      | more x y => simp only [closedCut]; simp; linarith
  have P : ∀ i ≤ N, ∀ σ', z i ≤ closedPay (p i = q i) (i = l) (X i w) (C i w) (D i w) (c i) σ' := fun i hi' σ' => by
    obtain ⟨h1, h2, h3⟩ := h i hi'
    simpa using closed_pay_ge (e := 0) h1 h2 (fun _ _ => by simpa using h3) le_rfl
  have s1 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => P i (Finset.mem_range.1 hi').le (c (i + 1))
  have s2 := Finset.sum_le_sum fun i (hi' : i ∈ Finset.range N) => K i (Finset.mem_range.1 hi')
  have s3 := P N le_rfl .zero
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' (Finset.range N) j] at s2
  simp only [Finset.mem_range] at s2
  unfold closedRow
  rw [e, closedSum, Finset.sum_add_distrib, Finset.sum_range_succ]
  linarith

/-- **Closed tours**: a round trip through a row costs all least links once more than the older bound, and two round trips cost them once more but for two links of one cut. -/
theorem closed_round_ge (F : MissFrame G lo N S p q H ω k H') (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hw : GrowthOk G (growthNodes N S) lo hi w)
    (h : ∀ i ≤ N, z i ≤ X i w ∧ z i ≤ C i w ∧ z i ≤ D i w) {M : ℝ} (hM : ∀ i < N, missCut G p q H' ω i w ≤ M) :
    ∑ i ∈ Finset.range (N + 1), z i + 2 * ∑ i ∈ Finset.range N, missCut G p q H' ω i w ≤ closedRound G N p q H' ω X C D w ∧
      ∑ i ∈ Finset.range (N + 1), z i + 2 * ∑ i ∈ Finset.range N, missCut G p q H' ω i w - 2 * M ≤ closedSplit G N p q H' ω X C D w := by
  have key := closed_even_twice (X := X) (C := C) (D := D) F hm hw h
  have M0 : 0 ≤ M := (F.pos 0 F.some).le.trans ((closed_miss_ge F hm hw F.some).trans (hM 0 F.some))
  refine ⟨by unfold closedRound; simpa using key N 0, le_min (Finset.le_inf' _ _ fun j _ => le_trans ?_ (key j 0)) (Finset.le_inf' _ _ fun l _ => le_trans ?_ (key N l))⟩
  · split_ifs with u
    · have := hM j u; linarith
    · linarith
  · simp; exact M0

/-- **The three numbers of a row against the least-link bound `missLow`** of the older files: never below it for a walk and for a round trip, and at most `H'` below it for two round trips. -/
theorem closed_ge_low {Z : ℕ → (Sym2 V → ℝ) → ℝ} (F : MissFrame G lo N S p q H ω k H') (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hw : GrowthOk G (growthNodes N S) lo hi w)
    (h : ∀ i ≤ N, Z i w ≤ X i w ∧ Z i w ≤ C i w ∧ Z i w - H i ≤ D i w) :
    missLow G N p q H' ω Z w ≤ closedWalk G N p q H' ω X C D w ∧ missLow G N p q H' ω Z w ≤ closedRound G N p q H' ω X C D w ∧ missLow G N p q H' ω Z w - H' ≤ closedSplit G N p q H' ω X C D w := by
  have key := closed_even_ge (X := X) (C := C) (D := D) (z := fun i => Z i w) F hm hw h
  have H0 : 0 ≤ H' := by have := F.pos 0 F.some; have := F.cap 0 F.some; linarith
  refine ⟨closed_walk_ge (z := fun i => Z i w) F hm hw h, by unfold closedRound; simpa [missLow] using key N 0, le_min (Finset.le_inf' _ _ fun j _ => le_trans ?_ (key j 0)) (Finset.le_inf' _ _ fun l _ => le_trans ?_ (key N l))⟩
  · unfold missLow
    split_ifs with u
    · have := closed_miss_cap (G := G) (p := p) (q := q) (ω := ω) (H' := H') (w := w) (i := j); linarith
    · linarith
  · unfold missLow; simp; exact H0

omit [DecidableEq V] in
/-- Sums whose terms gain `r` in every pair. -/
theorem closed_pairs {f g : ℕ → ℝ} {r : ℝ} {n : ℕ} (h : ∀ t, 2 * t < n → f (2 * t) ≤ g (2 * t)) (h' : ∀ t, 2 * t + 1 < n → f (2 * t) + f (2 * t + 1) + r ≤ g (2 * t) + g (2 * t + 1)) :
    ∑ i ∈ Finset.range n, f i + (n / 2 : ℕ) * r ≤ ∑ i ∈ Finset.range n, g i := by
  have pre : ∀ t, 2 * t ≤ n → ∑ i ∈ Finset.range (2 * t), f i + t * r ≤ ∑ i ∈ Finset.range (2 * t), g i := fun t ht => by
    induction t with
    | zero => simp
    | succ t ih =>
      have := ih (by omega)
      have := h' t (by omega)
      rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      push_cast
      linarith
  rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
  · rw [show 2 * t / 2 = t by omega]; exact pre t le_rfl
  · rw [show (2 * t + 1) / 2 = t by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    have := pre t (by omega)
    have := h t (by omega)
    linarith

/-- **Changing ports costs.**  Let every second part `1, 3, 5, …` cost at least `κ` more in a round trip than in a walk, and let the links at its port `q` weigh `δ` more than the least links of their cuts.  A walk from end to
end enters and leaves such a part at `p`, and makes a round trip in it, or it passes a link at `q`: each time it costs `min κ δ` more than the least-link bound. -/
theorem closed_walk_gain (F : MissFrame G lo N S p q H ω k H') (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hw : GrowthOk G (growthNodes N S) lo hi w)
    (h : ∀ i ≤ N, z i ≤ X i w ∧ z i ≤ C i w ∧ z i ≤ D i w) (hκ : ∀ t, 2 * t + 1 < N → z (2 * t + 1) + κ ≤ C (2 * t + 1) w ∧ z (2 * t + 1) + κ ≤ D (2 * t + 1) w)
    (hne : ∀ t, 2 * t + 1 < N → p (2 * t + 1) ≠ q (2 * t + 1)) (hδ : ∀ i < N, δ ≤ 2 * ω i)
    (h1 : ∀ t, 2 * t + 1 < N → ∀ x, (x = p (2 * t) ∨ x = q (2 * t)) → G.Adj x (q (2 * t + 1)) → missCut G p q H' ω (2 * t) w + δ ≤ w s(x, q (2 * t + 1)))
    (h2 : ∀ t, 2 * t + 1 < N → ∀ y, (y = p (2 * t + 1 + 1) ∨ y = q (2 * t + 1 + 1)) → G.Adj (q (2 * t + 1)) y → missCut G p q H' ω (2 * t + 1) w + δ ≤ w s(q (2 * t + 1), y)) :
    ∑ i ∈ Finset.range (N + 1), z i + ∑ i ∈ Finset.range N, missCut G p q H' ω i w + (N / 2 : ℕ) * min κ δ ≤ closedWalk G N p q H' ω X C D w := by
  obtain ⟨c, hc, e⟩ := closed_least_eq (b := true) (P := fun i => closedPay (p i = q i) (i = 0) (X i w) (C i w) (D i w)) (K := fun i => closedCut G p q true N (missCut G p q H' ω i w) w i) (N := N)
  have m0 : ∀ i < N, 0 < ω i ∧ ω i ≤ missCut G p q H' ω i w := fun i hi' => ⟨F.pos i hi', closed_miss_ge F hm hw hi'⟩
  have K : ∀ i < N, missCut G p q H' ω i w ≤ closedCut G p q true N (missCut G p q H' ω i w) w i (c (i + 1)) := fun i hi' => by
    obtain ⟨o1, o2⟩ := m0 i hi'
    rcases closed_odd_state (hc (i + 1)) with ⟨x, y, e⟩ | ⟨x, y, e⟩
    · rw [e]; exact closed_link_ge (o1.le.trans o2)
    · rw [e]; simp only [closedCut, ite_true]; linarith
  have P : ∀ i ≤ N, ∀ σ', z i ≤ closedPay (p i = q i) (i = 0) (X i w) (C i w) (D i w) (c i) σ' := fun i hi' σ' => by
    obtain ⟨h1, h2, h3⟩ := h i hi'
    simpa using closed_pay_ge (e := 0) h1 h2 (fun _ _ => by simpa using h3) le_rfl
  have two : ∀ t, 2 * t + 1 < N → z (2 * t + 1) + missCut G p q H' ω (2 * t) w + missCut G p q H' ω (2 * t + 1) w + min κ δ ≤
      closedCut G p q true N (missCut G p q H' ω (2 * t) w) w (2 * t) (c (2 * t + 1)) + (fun i => closedPay (p i = q i) (i = 0) (X i w) (C i w) (D i w)) (2 * t + 1) (c (2 * t + 1)) (c (2 * t + 1 + 1)) +
        closedCut G p q true N (missCut G p q H' ω (2 * t + 1) w) w (2 * t + 1) (c (2 * t + 1 + 1)) := by
    intro t ht
    have k1 := K (2 * t) (by omega)
    have k2 := K (2 * t + 1) ht
    have k3 := P (2 * t + 1) ht.le (c (2 * t + 1 + 1))
    have n1 := min_le_left κ δ
    have n2 := min_le_right κ δ
    obtain ⟨c1, c2⟩ := hκ t ht
    by_cases par : ((c (2 * t + 1)).head ^^ (c (2 * t + 1 + 1)).tail) = true
    · have : (c (2 * t + 1)).head = true ∨ (c (2 * t + 1 + 1)).tail = true := by
        cases u : (c (2 * t + 1)).head
        · rw [u] at par; right; simpa using par
        · exact Or.inl rfl
      rcases this with u | u
      · have : missCut G p q H' ω (2 * t) w + δ ≤ closedCut G p q true N (missCut G p q H' ω (2 * t) w) w (2 * t) (c (2 * t + 1)) := by
          obtain ⟨o1, o2⟩ := m0 (2 * t) (by omega)
          rcases closed_odd_state (hc (2 * t + 1)) with ⟨x, y, e⟩ | ⟨x, y, e⟩
          · rw [e] at u ⊢
            obtain rfl : y = true := u
            simp only [closedCut, closedLink]
            by_cases a : G.Adj (closedPort p q (2 * t) x) (closedPort p q (2 * t + 1) true)
            · rw [missWeight_adj a]; exact h1 t ht _ (by cases x <;> simp [closedPort]) a
            · rw [missWeight_not a]; have := hδ (2 * t) (by omega); linarith
          · rw [e]; simp only [closedCut, ite_true]; have := hδ (2 * t) (by omega); linarith
        linarith
      · have : missCut G p q H' ω (2 * t + 1) w + δ ≤ closedCut G p q true N (missCut G p q H' ω (2 * t + 1) w) w (2 * t + 1) (c (2 * t + 1 + 1)) := by
          obtain ⟨o1, o2⟩ := m0 (2 * t + 1) ht
          rcases closed_odd_state (hc (2 * t + 1 + 1)) with ⟨x, y, e⟩ | ⟨x, y, e⟩
          · rw [e] at u ⊢
            obtain rfl : x = true := u
            simp only [closedCut, closedLink]
            by_cases a : G.Adj (closedPort p q (2 * t + 1) true) (closedPort p q (2 * t + 1 + 1) y)
            · rw [missWeight_adj a]; exact h2 t ht _ (by cases y <;> simp [closedPort]) a
            · rw [missWeight_not a]; have := hδ (2 * t + 1) ht; linarith
          · rw [e]; simp only [closedCut, ite_true]; have := hδ (2 * t + 1) ht; linarith
        linarith
    · have : z (2 * t + 1) + κ ≤ (fun i => closedPay (p i = q i) (i = 0) (X i w) (C i w) (D i w)) (2 * t + 1) (c (2 * t + 1)) (c (2 * t + 1 + 1)) := by
        beta_reduce
        unfold closedPay
        rw [ite_eq_right (hne t ht), ite_eq_right par]
        split_ifs <;> assumption
      linarith
  have fin := closed_pairs (n := N) (r := min κ δ) (f := fun i => z i + missCut G p q H' ω i w)
    (g := fun i => closedPay (p i = q i) (i = 0) (X i w) (C i w) (D i w) (c i) (c (i + 1)) + closedCut G p q true N (missCut G p q H' ω i w) w i (c (i + 1)))
    (fun t ht => add_le_add (P (2 * t) ht.le (c (2 * t + 1))) (K (2 * t) ht)) fun t ht => by
      have k2 := two t ht
      have k3 := P (2 * t) (by omega) (c (2 * t + 1))
      beta_reduce at k2 ⊢
      linarith
  have last := P N le_rfl .zero
  unfold closedWalk closedRow
  rw [e, Finset.sum_range_succ, closedSum]
  rw [Finset.sum_add_distrib] at fin
  linarith

end Compare
/-! ## Every word of three-link cuts, any depth -/

section Words

/-- **Rows of the older files are parts here**, with `Z`, `Z` and `Z - H`. -/
theorem closed_three {T : Finset V} {a b : V} {A L g h : ℝ} {Z : (Sym2 V → ℝ) → ℝ} (P : ThreePart G lo hi T a b A L g h Z) (h0 : ∀ x y, BranchLink G T x y → 0 ≤ lo s(x, y)) (hh : 0 ≤ h) :
    ClosedPart G lo hi T a b Z Z fun w => Z w - h := by
  obtain ⟨R, O, -, l⟩ := P.main
  exact closed_old O l (R T subset_rfl).memp (R T subset_rfl).memq h0 hh

/-- **A part in which a round trip, and two round trips, cost `κ` more than the bound `Z` for a walk.** -/
def ClosedGap (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (T : Finset V) (a b : V) (Z : (Sym2 V → ℝ) → ℝ) (κ : ℝ) : Prop :=
  ∃ X C D : (Sym2 V → ℝ) → ℝ, ClosedPart G lo hi T a b X C D ∧ ∀ w, GrowthOk G T lo hi w → Z w ≤ X w ∧ Z w + κ ≤ C w ∧ Z w + κ ≤ D w

/-- **The gap grows with the row**: a row of `N` cuts with lower ends in `[o, o₁]` has the gap `N o - 4 o₁`, whatever the gaps `κ i ≥ 0` of its parts are.  So long rows keep a gap at every depth. -/
theorem closed_gap_row {Z : ℕ → (Sym2 V → ℝ) → ℝ} {κ : ℕ → ℝ} {o o₁ : ℝ} (F : MissFrame G lo N S p q H ω k H') (h : ∀ i ≤ N, ClosedGap G lo hi (S i) (p i) (q i) (Z i) (κ i)) (hκ : ∀ i ≤ N, 0 ≤ κ i)
    (ho : ∀ i < N, o ≤ ω i ∧ ω i ≤ o₁) : ClosedGap G lo hi (growthNodes N S) (p 0) (p N) (missLow G N p q H' ω Z) (N * o - 4 * o₁) := by
  have ex : ∀ i, ∃ XCD : ((Sym2 V → ℝ) → ℝ) × ((Sym2 V → ℝ) → ℝ) × ((Sym2 V → ℝ) → ℝ), i ≤ N → ClosedPart G lo hi (S i) (p i) (q i) XCD.1 XCD.2.1 XCD.2.2 ∧
      ∀ w, GrowthOk G (S i) lo hi w → Z i w ≤ XCD.1 w ∧ Z i w + κ i ≤ XCD.2.1 w ∧ Z i w + κ i ≤ XCD.2.2 w := fun i => by
    by_cases hi' : i ≤ N
    · obtain ⟨X, C, D, h1, h2⟩ := h i hi'
      exact ⟨(X, C, D), fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(Z i, Z i, Z i), fun c => absurd c hi'⟩
  choose T hT using ex
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi' => ⟨(hT i hi').1.memp, (hT i hi').1.memq⟩
  refine ⟨_, _, _, closed_row F fun i hi' => (hT i hi').1, fun w hw => ?_⟩
  have low : ∀ i ≤ N, Z i w ≤ (T i).1 w ∧ Z i w ≤ (T i).2.1 w ∧ Z i w ≤ (T i).2.2 w := fun i hi' => by
    obtain ⟨a, b, c⟩ := (hT i hi').2 w fun a b hab => hw a b ⟨hab.1, growth_sub hi' S hab.2.1, growth_sub hi' S hab.2.2⟩
    have := hκ i hi'
    exact ⟨a, by linarith, by linarith⟩
  have m1 : ∀ i < N, missCut G p q H' ω i w ≤ 2 * o₁ := fun i hi' => by
    have : missCut G p q H' ω i w ≤ 2 * ω i := (min_le_right _ _).trans (min_le_right _ _)
    linarith [(ho i hi').2]
  have m2 : N * o ≤ ∑ i ∈ Finset.range N, missCut G p q H' ω i w := by
    have := Finset.card_nsmul_le_sum (Finset.range N) (fun i => missCut G p q H' ω i w) o fun i hi' => (ho i (Finset.mem_range.1 hi')).1.trans (closed_miss_ge F hm hw (Finset.mem_range.1 hi'))
    simpa using this
  have o1 : 0 ≤ o₁ := (F.pos 0 F.some).le.trans (ho 0 F.some).2
  obtain ⟨r1, r2⟩ := closed_round_ge (X := fun i => (T i).1) (C := fun i => (T i).2.1) (D := fun i => (T i).2.2) (z := fun i => Z i w) F hm hw low m1
  have F0 : MissFrame G lo N S p q (fun _ => 0) ω k H' := ⟨F.some, F.first, F.last, F.pos, F.cut, F.low, F.apart, F.only, fun i hi' => ⟨(F.pos i hi').le, (F.pos i hi').le⟩, F.cap⟩
  refine ⟨closed_walk_ge (z := fun i => Z i w) F0 hm hw fun i hi' => ⟨(low i hi').1, (low i hi').2.1, by simpa using (low i hi').2.2⟩, ?_, ?_⟩
  · unfold missLow; linarith
  · unfold missLow; linarith

/-- **On every word of cuts the new bound is strictly above the least-link bound.**  A row of `N` cuts, with parts that have a gap `κ` at the places `1, 3, 5, …` and two different ports there.  All links of the cuts may weigh
from `ω i` to `2 ω i` or more, with `ω i ≥ o`, and the port `p` of each such part has links on both sides.  Then for some true weights in the intervals every walk from end to end costs at least `(N / 2) min κ o` more than the bound
`missLow` of the older files, which counts the least link of each cut. -/
theorem closed_word {Z : ℕ → (Sym2 V → ℝ) → ℝ} {κ o : ℝ} (F : MissFrame G lo N S p q H ω k H') (h : ∀ i ≤ N, ClosedPart G lo hi (S i) (p i) (q i) (X i) (C i) (D i))
    (hZ : ∀ i ≤ N, ∀ w, GrowthOk G (S i) lo hi w → Z i w ≤ X i w ∧ Z i w ≤ C i w ∧ Z i w ≤ D i w)
    (hκ : ∀ t, 2 * t + 1 < N → ∀ w, GrowthOk G (S (2 * t + 1)) lo hi w → Z (2 * t + 1) w + κ ≤ C (2 * t + 1) w ∧ Z (2 * t + 1) w + κ ≤ D (2 * t + 1) w)
    (hne : ∀ t, 2 * t + 1 < N → p (2 * t + 1) ≠ q (2 * t + 1)) (hlo : ∀ a b, BranchLink G (growthNodes N S) a b → lo s(a, b) ≤ hi s(a, b)) (ho : ∀ i < N, o ≤ ω i)
    (hcut : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → lo s(x, y) = ω i ∧ 2 * ω i ≤ hi s(x, y))
    (h1 : ∀ t, 2 * t + 1 < N → ∃ x, (x = p (2 * t) ∨ x = q (2 * t)) ∧ G.Adj x (p (2 * t + 1))) (h2 : ∀ t, 2 * t + 1 < N → ∃ y, (y = p (2 * t + 1 + 1) ∨ y = q (2 * t + 1 + 1)) ∧ G.Adj (p (2 * t + 1)) y) :
    ∃ w, GrowthOk G (growthNodes N S) lo hi w ∧ missLow G N p q H' ω Z w + (N / 2 : ℕ) * min κ o ≤ closedWalk G N p q H' ω X C D w := by
  classical
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi' => ⟨(h i hi').memp, (h i hi').memq⟩
  have uniq : ∀ {a b : ℕ} {v : V}, a ≤ N → b ≤ N → v ∈ S a → v ∈ S b → a = b := fun {a b v} ha hb h1 h2 => by
    by_contra hne
    exact Finset.disjoint_left.1 (F.apart a ha b hb hne) h1 h2
  have port : ∀ {i x}, i ≤ N → (x = p i ∨ x = q i) → x ∈ S i := fun hi' hx => by
    rcases hx with rfl | rfl
    exacts [(hm _ hi').1, (hm _ hi').2]
  -- the links at the ports `q` are dear, all others are cheap
  let dear : Sym2 V → Prop := fun e => ∃ t, 2 * t + 1 < N ∧ ∃ y, y ∉ S (2 * t + 1) ∧ e = s(q (2 * t + 1), y)
  let w : Sym2 V → ℝ := fun e => if dear e then hi e else lo e
  have hw : GrowthOk G (growthNodes N S) lo hi w := fun a b hab => by
    have := hlo a b hab
    simp only [w]; split_ifs
    exacts [⟨this, le_rfl⟩, ⟨le_rfl, this⟩]
  have ok : ∀ i ≤ N, GrowthOk G (S i) lo hi w := fun i hi' a b hab => hw a b ⟨hab.1, growth_sub hi' S hab.2.1, growth_sub hi' S hab.2.2⟩
  -- a link from another part to the port `p` of an odd part is cheap
  have cheap : ∀ t, 2 * t + 1 < N → ∀ s ≤ N, s % 2 = 0 → ∀ x ∈ S s, w s(x, p (2 * t + 1)) = lo s(x, p (2 * t + 1)) := fun t ht s hs h2 x hx => by
    refine ite_eq_right fun ⟨t', ht', y, hy, e⟩ => ?_
    rcases Sym2.eq_iff.1 e with ⟨e1, -⟩ | ⟨-, e2⟩
    · have := uniq hs ht'.le hx (e1 ▸ (hm _ ht'.le).2); omega
    · have := uniq ht.le ht'.le (hm _ ht.le).1 (e2 ▸ (hm _ ht'.le).2)
      obtain rfl : t = t' := by omega
      exact hne t ht e2
  have ap : ∀ {a b : ℕ} {v : V}, a ≤ N → b ≤ N → a ≠ b → v ∈ S a → v ∉ S b := fun ha hb hab hv hv' => hab (uniq ha hb hv hv')
  have key := closed_walk_gain (X := X) (C := C) (D := D) (z := fun i => Z i w) (κ := κ) (δ := o) F hm hw (fun i hi' => hZ i hi' w (ok i hi')) (fun t ht => hκ t ht w (ok _ ht.le)) hne
    (fun i hi' => by linarith [ho i hi', F.pos i hi']) (fun t ht x hx hxq => ?_) fun t ht y hy hqy => ?_
  · exact ⟨w, hw, key⟩
  · obtain ⟨x', hx', ha⟩ := h1 t ht
    have e1 := closed_miss_le (H' := H') (ω := ω) (w := w) hx' (Or.inl rfl) ha
    rw [cheap t ht (2 * t) (by omega) (by omega) x' (port (by omega) hx'), (hcut (2 * t) (by omega) x' _ hx' (Or.inl rfl) ha).1] at e1
    have e2 : w s(x, q (2 * t + 1)) = hi s(x, q (2 * t + 1)) := ite_eq_left ⟨t, ht, x, ap (by omega) ht.le (by omega) (port (i := 2 * t) (by omega) hx), Sym2.eq_swap⟩
    rw [e2]
    linarith [(hcut (2 * t) (by omega) x _ hx (Or.inr rfl) hxq).2, ho (2 * t) (by omega)]
  · obtain ⟨y', hy', ha⟩ := h2 t ht
    have e1 := closed_miss_le (H' := H') (ω := ω) (w := w) (Or.inl rfl) hy' ha
    rw [Sym2.eq_swap, cheap t ht (2 * t + 1 + 1) (by omega) (by omega) y' (port (by omega) hy'), Sym2.eq_swap, (hcut (2 * t + 1) ht _ y' (Or.inl rfl) hy' ha).1] at e1
    have e2 : w s(q (2 * t + 1), y) = hi s(q (2 * t + 1), y) := ite_eq_left ⟨t, ht, y, ap (by omega) ht.le (by omega) (port (i := 2 * t + 1 + 1) (by omega) hy), rfl⟩
    rw [e2]
    linarith [(hcut (2 * t + 1) ht _ y (Or.inr rfl) hy hqy).2, ho (2 * t + 1) ht]

omit [DecidableEq V] in
/-- A cut with four links, a pair, or three links has a link at every port on both sides. -/
theorem closed_open_ends {κ : MissKind} (h : MissCut G p q i κ) (hκ : ThreeOpen κ) :
    (∀ x, (x = p i ∨ x = q i) → ∃ y, (y = p (i + 1) ∨ y = q (i + 1)) ∧ G.Adj x y) ∧ ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → ∃ x, (x = p i ∨ x = q i) ∧ G.Adj x y := by
  rcases hκ with rfl | rfl | rfl
  · exact ⟨fun x hx => ⟨_, Or.inl rfl, h x _ hx (Or.inl rfl)⟩, fun y hy => ⟨_, Or.inl rfl, h _ y (Or.inl rfl) hy⟩⟩
  · obtain ⟨a, a', b, b', h1, h2, h3, h4, -⟩ := h
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · rcases miss_port h1 hx with rfl | rfl
      exacts [⟨b, h2.left, h3⟩, ⟨b', h2.right, h4⟩]
    · rcases miss_port h2 hy with rfl | rfl
      exacts [⟨a, h1.left, h3⟩, ⟨a', h1.right, h4⟩]
  · obtain ⟨a, a', b, b', h1, h2, h3, h4, h5, -⟩ := h
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · rcases miss_port h1 hx with rfl | rfl
      exacts [⟨b, h2.left, h3⟩, ⟨b, h2.left, h5⟩]
    · rcases miss_port h2 hy with rfl | rfl
      exacts [⟨a, h1.left, h3⟩, ⟨a, h1.left, h4⟩]

end Words

end Row

/-! ## An explicit graph for every word of three-link cuts -/

section Example

/-- The number of the port named by `b` in a path of four nodes. -/
def closedBit (b : Bool) : Fin 4 := if b then 3 else 0

/-- Part `i` of the example: a single node at both ends, and a path of four nodes in between. -/
def closedExS (N i : ℕ) : Finset (ℕ × Fin 4) := if i = 0 ∨ i = N then {(i, 0)} else (Finset.univ : Finset (Fin 4)).image fun j => (i, j)

/-- The first port of part `i`. -/
def closedExP (i : ℕ) : ℕ × Fin 4 := (i, 0)

/-- The last port of part `i`. -/
def closedExQ (N i : ℕ) : ℕ × Fin 4 := (i, if i = 0 ∨ i = N then 0 else 3)

/-- The links of the example, read forwards: the paths, and all links between the ports of neighbouring parts, but for the one that the word `M` names for each inner cut. -/
def closedExR (N : ℕ) (M : ℕ → Bool × Bool) (u v : ℕ × Fin 4) : Prop :=
  (u.1 = v.1 ∧ u.2.val + 1 = v.2.val) ∨
    (v.1 = u.1 + 1 ∧ (u.2 = 0 ∨ u.2 = 3) ∧ (v.2 = 0 ∨ v.2 = 3) ∧ ¬ (0 < u.1 ∧ v.1 < N ∧ u.2 = closedBit (M u.1).1 ∧ v.2 = closedBit (M u.1).2))

/-- **The graph of the example**: `N` cuts, the inner ones with exactly three links; the word `M` says which link is missing in each of them. -/
def closedExG (N : ℕ) (M : ℕ → Bool × Bool) : SimpleGraph (ℕ × Fin 4) := SimpleGraph.fromRel (closedExR N M)

/-- Upper ends: `1` inside the paths and `2` in the cuts.  All lower ends are `1`. -/
noncomputable def closedExHi (e : Sym2 (ℕ × Fin 4)) : ℝ := by
  classical exact if ∃ a b : ℕ × Fin 4, e = s(a, b) ∧ a.1 = b.1 then 1 else 2

variable {N : ℕ} {M : ℕ → Bool × Bool} {i : ℕ}

theorem closedEx_mem {v : ℕ × Fin 4} : v ∈ closedExS N i ↔ v.1 = i ∧ (i = 0 ∨ i = N → v.2 = 0) := by
  obtain ⟨a, j⟩ := v
  unfold closedExS
  split_ifs with h
  · simp [h]
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq, exists_eq_right, h, false_implies, and_true]
    exact eq_comm

theorem closedEx_adj {u v : ℕ × Fin 4} : (closedExG N M).Adj u v ↔ closedExR N M u v ∨ closedExR N M v u := by
  unfold closedExG
  rw [SimpleGraph.fromRel_adj]
  refine and_iff_right_of_imp fun h e => ?_
  subst e
  unfold closedExR at h
  omega

theorem closedEx_next {u v : ℕ × Fin 4} (h : u.1 < v.1) : (closedExG N M).Adj u v ↔
    v.1 = u.1 + 1 ∧ (u.2 = 0 ∨ u.2 = 3) ∧ (v.2 = 0 ∨ v.2 = 3) ∧ ¬ (0 < u.1 ∧ v.1 < N ∧ u.2 = closedBit (M u.1).1 ∧ v.2 = closedBit (M u.1).2) := by
  rw [closedEx_adj]
  unfold closedExR
  constructor
  · rintro ((h' | h') | (h' | h'))
    · omega
    · exact h'
    · omega
    · omega
  · exact fun h' => Or.inl (Or.inr h')

theorem closedEx_port {v : ℕ × Fin 4} (h : v = closedExP i ∨ v = closedExQ N i) : v.1 = i ∧ (v.2 = 0 ∨ v.2 = 3) ∧ (i = 0 ∨ i = N → v.2 = 0) := by
  rcases h with rfl | rfl
  · simp [closedExP]
  · unfold closedExQ; split_ifs with c <;> simp [c]

theorem closedEx_port' {v : ℕ × Fin 4} (h : v ∈ closedExS N v.1) (h' : v.2 = 0 ∨ v.2 = 3) : v = closedExP v.1 ∨ v = closedExQ N v.1 := by
  have := (closedEx_mem.1 h).2
  obtain ⟨a, j⟩ := v
  simp only [closedExP, closedExQ] at *
  by_cases c : a = 0 ∨ a = N
  · left; rw [this c]
  · rcases h' with rfl | rfl
    · left; rfl
    · right; simp [c]

/-- The path of four nodes as a row of single nodes. -/
theorem closedEx_path (N : ℕ) (M : ℕ → Bool × Bool) (i : ℕ) :
    MissFrame (closedExG N M) (fun _ => 1) 3 (fun j => {((i, Fin.ofNat 4 j) : ℕ × Fin 4)}) (fun j => (i, Fin.ofNat 4 j)) (fun j => (i, Fin.ofNat 4 j)) (fun _ => 0) (fun _ => 1) (fun _ => .full) 2 where
  some := by omega
  first := rfl
  last := rfl
  pos _ _ := one_pos
  cut j hj x y hx hy := by
    simp only [or_self] at hx hy
    subst hx hy
    rw [closedEx_adj]
    left; left
    simp only [Fin.ofNat, true_and]
    omega
  low _ _ _ _ _ _ _ := le_rfl
  apart a ha b hb hab := by
    simp only [Finset.disjoint_singleton, ne_eq, Prod.mk.injEq, true_and, Fin.ofNat, Fin.mk.injEq]
    omega
  only a b hab hb x hx y hy h := by
    rw [Finset.mem_singleton] at hx hy
    subst hx hy
    rw [closedEx_adj] at h
    simp only [closedExR, Fin.ofNat] at h
    refine ⟨?_, Or.inl rfl, Or.inl rfl⟩
    omega
  heavy _ _ := ⟨zero_le_one, zero_le_one⟩
  cap _ _ := by norm_num

/-- **A part of the example**: a walk costs at least `3`, a round trip `6`, and two round trips `4`. -/
theorem closedEx_part (h0 : 0 < i) (hN : i < N) :
    ∃ X C D, ClosedPart (closedExG N M) (fun _ => 1) closedExHi (closedExS N i) (closedExP i) (closedExQ N i) X C D ∧
      ∀ w, GrowthOk (closedExG N M) (closedExS N i) (fun _ => 1) closedExHi w → 3 ≤ X w ∧ 6 ≤ C w ∧ 4 ≤ D w := by
  have F := closedEx_path N M i
  have hm : ∀ j ≤ 3, ((i, Fin.ofNat 4 j) : ℕ × Fin 4) ∈ ({((i, Fin.ofNat 4 j) : ℕ × Fin 4)} : Finset (ℕ × Fin 4)) ∧ ((i, Fin.ofNat 4 j) : ℕ × Fin 4) ∈ ({((i, Fin.ofNat 4 j) : ℕ × Fin 4)} : Finset (ℕ × Fin 4)) := fun j _ => by simp
  have P := closed_row (hi := closedExHi) F fun j _ => closed_node _
  have e1 : growthNodes 3 (fun j => {((i, Fin.ofNat 4 j) : ℕ × Fin 4)}) = closedExS N i := by
    ext ⟨a, j⟩
    rw [closedEx_mem, closed_nodes]
    simp only [Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨n, -, rfl, -⟩; exact ⟨rfl, fun c => by omega⟩
    · rintro ⟨rfl, -⟩; exact ⟨j.val, by omega, rfl, by ext; simp only [Fin.ofNat]; omega⟩
  have e2 : closedExQ N i = ((i, Fin.ofNat 4 3) : ℕ × Fin 4) := by simp [closedExQ, h0.ne', hN.ne]
  rw [e1] at P
  refine ⟨_, _, _, by rw [e2]; exact P, fun w hw => ?_⟩
  rw [← e1] at hw
  have up : ∀ j < 3, missCut (closedExG N M) (fun j => ((i, Fin.ofNat 4 j) : ℕ × Fin 4)) (fun j => (i, Fin.ofNat 4 j)) 2 (fun _ => 1) j w ≤ 1 := fun j hj => by
    have ad := F.cut j hj _ _ (Or.inl rfl) (Or.inl rfl)
    refine (closed_miss_le (Or.inl rfl) (Or.inl rfl) ad).trans ((hw _ _ ⟨ad, closed_nodes.2 ⟨j, hj.le, (hm j hj.le).1⟩, closed_nodes.2 ⟨j + 1, hj, (hm (j + 1) hj).1⟩⟩).2.trans (le_of_eq ?_))
    exact ite_eq_left ⟨_, _, rfl, rfl⟩
  have lo1 : (3 : ℝ) ≤ ∑ j ∈ Finset.range 3, missCut (closedExG N M) (fun j => ((i, Fin.ofNat 4 j) : ℕ × Fin 4)) (fun j => (i, Fin.ofNat 4 j)) 2 (fun _ => 1) j w := by
    have := Finset.card_nsmul_le_sum (Finset.range 3) (fun j => missCut (closedExG N M) (fun j => ((i, Fin.ofNat 4 j) : ℕ × Fin 4)) (fun j => (i, Fin.ofNat 4 j)) 2 (fun _ => 1) j w) 1
      fun j hj => closed_miss_ge F hm hw (Finset.mem_range.1 hj)
    simpa using this
  have r1 := closed_walk_ge (X := fun _ _ => 0) (C := fun _ _ => 0) (D := fun _ _ => 0) (z := fun _ => 0) F hm hw fun j _ => by simp
  obtain ⟨r2, r3⟩ := closed_round_ge (X := fun _ _ => 0) (C := fun _ _ => 0) (D := fun _ _ => 0) (z := fun _ => 0) F hm hw (fun j _ => by simp) up
  simp only [Finset.sum_const_zero, zero_add] at r1 r2 r3
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **The row of the example**, with exactly three links in every inner cut. -/
theorem closedEx_frame (hN : 0 < N) :
    MissFrame (closedExG N M) (fun _ => 1) N (closedExS N) closedExP (closedExQ N) (fun _ => 0) (fun _ => 1) (fun i => if 0 < i ∧ i + 1 < N then .three else .full) 2 where
  some := hN
  first := by simp [closedExP, closedExQ]
  last := by simp [closedExP, closedExQ]
  pos _ _ := one_pos
  cut i hi := by
    split_ifs with h
    · have pr : ∀ j, 0 < j → j < N → ∀ b, GrowthPair closedExP (closedExQ N) j (j, closedBit !b) (j, closedBit b) := fun j h1 h2 b => by
        have : ¬ (j = 0 ∨ j = N) := by omega
        cases b
        · right; simp [closedExP, closedExQ, closedBit, this]
        · left; simp [closedExP, closedExQ, closedBit, this]
      have z : ∀ b, closedBit b = 0 ∨ closedBit b = 3 := fun b => by cases b <;> simp [closedBit]
      have ne : ∀ b, closedBit (!b) ≠ closedBit b := fun b => by cases b <;> decide
      refine ⟨_, _, _, _, pr i h.1 hi (M i).1, pr (i + 1) (by omega) h.2 (M i).2, ?_, ?_, ?_, ?_⟩
      · exact (closedEx_next (Nat.lt_succ_self i)).2 ⟨rfl, z _, z _, fun c => ne _ c.2.2.1⟩
      · exact (closedEx_next (Nat.lt_succ_self i)).2 ⟨rfl, z _, z _, fun c => ne _ c.2.2.1⟩
      · exact (closedEx_next (Nat.lt_succ_self i)).2 ⟨rfl, z _, z _, fun c => ne _ c.2.2.2⟩
      · exact fun c => ((closedEx_next (Nat.lt_succ_self i)).1 c).2.2.2 ⟨h.1, h.2, rfl, rfl⟩
    · intro x y hx hy
      obtain ⟨a1, a2, -⟩ := closedEx_port hx
      obtain ⟨b1, b2, -⟩ := closedEx_port hy
      exact (closedEx_next (by omega)).2 ⟨by omega, a2, b2, fun c => h ⟨by omega, by omega⟩⟩
  low _ _ _ _ _ _ _ := le_rfl
  apart a _ b _ hab := Finset.disjoint_left.2 fun v h1 h2 => hab ((closedEx_mem.1 h1).1.symm.trans (closedEx_mem.1 h2).1)
  only a b hab hb x hx y hy h := by
    have h1 := (closedEx_mem.1 hx).1
    have h2 := (closedEx_mem.1 hy).1
    subst h1 h2
    obtain ⟨c1, c2, c3, -⟩ := (closedEx_next hab).1 h
    exact ⟨c1, closedEx_port' hx c2, closedEx_port' hy c3⟩
  heavy _ _ := ⟨zero_le_one, zero_le_one⟩
  cap _ _ := by norm_num

/-- One part of the example is passed from any port to some port, and all its nodes are visited. -/
theorem closedEx_sweep (hi : i < N) {x : ℕ × Fin 4} (hx : x = closedExP i ∨ x = closedExQ N i) :
    ∃ x', (x' = closedExP i ∨ x' = closedExQ N i) ∧ ∃ L : List (ℕ × Fin 4), L.head? = some x ∧ L.getLast? = some x' ∧ L.IsChain (BranchLink (closedExG N M) (growthNodes N (closedExS N))) ∧ ∀ v, v ∈ L ↔ v ∈ closedExS N i := by
  by_cases h : i = 0 ∨ i = N
  · have e : closedExQ N i = closedExP i := by simp [closedExQ, closedExP, h]
    rw [e, or_self] at hx
    exact ⟨x, Or.inl hx, [x], rfl, rfl, List.isChain_singleton _, fun v => by rw [hx, closedExS, ite_eq_left h]; simp [closedExP]⟩
  · have e : closedExQ N i = (i, 3) := by simp [closedExQ, h]
    have ln : ∀ a b : Fin 4, (a.val + 1 = b.val ∨ b.val + 1 = a.val) → BranchLink (closedExG N M) (growthNodes N (closedExS N)) (i, a) (i, b) := fun a b hab =>
      ⟨closedEx_adj.2 (hab.imp (fun h => Or.inl ⟨rfl, h⟩) fun h => Or.inl ⟨rfl, h⟩), closed_nodes.2 ⟨i, hi.le, closedEx_mem.2 ⟨rfl, fun c => absurd c h⟩⟩, closed_nodes.2 ⟨i, hi.le, closedEx_mem.2 ⟨rfl, fun c => absurd c h⟩⟩⟩
    have all : ∀ v : ℕ × Fin 4, (v = (i, 0) ∨ v = (i, 1) ∨ v = (i, 2) ∨ v = (i, 3)) ↔ v ∈ closedExS N i := fun ⟨a, j⟩ => by
      rw [closedEx_mem]
      simp only [Prod.mk.injEq, h, false_implies, and_true]
      constructor
      · rintro (h | h | h | h) <;> exact h.1
      · rintro rfl
        fin_cases j <;> simp
    rw [e] at hx ⊢
    rcases hx with rfl | rfl
    · refine ⟨(i, 3), Or.inr rfl, [(i, 0), (i, 1), (i, 2), (i, 3)], rfl, rfl, ?_, fun v => by rw [← all]; simp⟩
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨ln 0 1 (by decide), ln 1 2 (by decide), ln 2 3 (by decide)⟩
    · refine ⟨(i, 0), Or.inl rfl, [(i, 3), (i, 2), (i, 1), (i, 0)], rfl, rfl, ?_, fun v => by rw [← all]; simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto⟩
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨ln 3 2 (by decide), ln 2 1 (by decide), ln 1 0 (by decide)⟩

/-- **The example has tours.** -/
theorem closedEx_tour (hN : 0 < N) (M : ℕ → Bool × Bool) : ∃ P, ModesTour (closedExG N M) (growthNodes N (closedExS N)) (closedExP 0) (closedExP N) P := by
  have F := closedEx_frame (M := M) hN
  have key : ∀ d i, i + d = N → ∀ x, (x = closedExP i ∨ x = closedExQ N i) → ∃ P : List (ℕ × Fin 4), P.head? = some x ∧ P.getLast? = some (closedExP N) ∧
      P.IsChain (BranchLink (closedExG N M) (growthNodes N (closedExS N))) ∧ ∀ v, v ∈ P ↔ ∃ j, i ≤ j ∧ j ≤ N ∧ v ∈ closedExS N j := by
    intro d
    induction d with
    | zero =>
      intro i hi x hx
      obtain rfl : i = N := by omega
      have e : closedExQ i i = closedExP i := by simp [closedExQ, closedExP]
      rw [e, or_self] at hx
      subst hx
      refine ⟨[closedExP i], rfl, rfl, List.isChain_singleton _, fun v => ⟨fun h => ⟨i, le_rfl, le_rfl, by rw [closedExS, ite_eq_left (Or.inr rfl)]; simpa [closedExP] using h⟩, fun ⟨j, h1, h2, h3⟩ => ?_⟩⟩
      obtain rfl : j = i := by omega
      rw [closedExS, ite_eq_left (Or.inr rfl)] at h3
      simpa [closedExP] using h3
    | succ d ih =>
      intro i hi x hx
      have iN : i < N := by omega
      obtain ⟨x', hx', L, l1, l2, l3, l4⟩ := closedEx_sweep (M := M) iN hx
      obtain ⟨y, hy, ad⟩ := (closed_open_ends (F.cut i iN) (by split_ifs <;> simp [ThreeOpen])).1 x' hx'
      obtain ⟨P, p1, p2, p3, p4⟩ := ih (i + 1) (by omega) y hy
      have mem : ∀ {j v}, j ≤ N → (v = closedExP j ∨ v = closedExQ N j) → v ∈ growthNodes N (closedExS N) := fun {j v} hj hv => by
        obtain ⟨a, -, c⟩ := closedEx_port hv
        exact closed_nodes.2 ⟨j, hj, closedEx_mem.2 ⟨a, c⟩⟩
      refine ⟨L ++ P, by rw [List.head?_append, l1]; rfl, by rw [List.getLast?_append, p2]; rfl, List.isChain_append.2 ⟨l3, p3, fun a ha b hb => ?_⟩, fun v => ?_⟩
      · rw [l2] at ha; rw [p1] at hb
        obtain rfl := Option.some.inj ha
        obtain rfl := Option.some.inj hb
        exact ⟨ad, mem iN.le hx', mem iN hy⟩
      · rw [List.mem_append, l4, p4]
        constructor
        · rintro (h | ⟨j, h1, h2, h3⟩)
          exacts [⟨i, le_rfl, iN.le, h⟩, ⟨j, by omega, h2, h3⟩]
        · rintro ⟨j, h1, h2, h3⟩
          rcases Nat.eq_or_lt_of_le h1 with rfl | h
          exacts [Or.inl h3, Or.inr ⟨j, h, h2, h3⟩]
  obtain ⟨P, p1, p2, p3, p4⟩ := key N 0 (by omega) _ (Or.inl rfl)
  exact ⟨P, p1, p2, p3, fun v => by rw [p4, closed_nodes]; simp⟩

/-- What the parts of the example count in the least-link bound: `3` for each path. -/
noncomputable def closedExZ (N i : ℕ) (_ : Sym2 (ℕ × Fin 4) → ℝ) : ℝ := if 0 < i ∧ i < N then 3 else 0

/-- **For every word of three-link cuts, of every length, the bound for tours is strictly above the least-link bound.**  The graph has `N ≥ 2` cuts; the word `M` says which link is missing in each inner cut; the links of the cuts have
the interval `[1, 2]`, all others `[1, 1]`.  For some true weights every walk from end to end that visits all nodes weighs at least `N / 2` more than the bound `missLow` of the older files. -/
theorem closed_example (hN : 2 ≤ N) (M : ℕ → Bool × Bool) :
    ∃ w, GrowthOk (closedExG N M) (growthNodes N (closedExS N)) (fun _ => 1) closedExHi w ∧
      (∃ P, ModesTour (closedExG N M) (growthNodes N (closedExS N)) (closedExP 0) (closedExP N) P) ∧
      ∀ P, ModesTour (closedExG N M) (growthNodes N (closedExS N)) (closedExP 0) (closedExP N) P →
        missLow (closedExG N M) N closedExP (closedExQ N) 2 (fun _ => 1) (closedExZ N) w + (N / 2 : ℕ) ≤ walkWeight w P := by
  have F := closedEx_frame (M := M) (by omega : 0 < N)
  have ex : ∀ i, ∃ T : ((Sym2 (ℕ × Fin 4) → ℝ) → ℝ) × ((Sym2 (ℕ × Fin 4) → ℝ) → ℝ) × ((Sym2 (ℕ × Fin 4) → ℝ) → ℝ), i ≤ N →
      ClosedPart (closedExG N M) (fun _ => 1) closedExHi (closedExS N i) (closedExP i) (closedExQ N i) T.1 T.2.1 T.2.2 ∧
        ∀ w, GrowthOk (closedExG N M) (closedExS N i) (fun _ => 1) closedExHi w → closedExZ N i w ≤ T.1 w ∧ closedExZ N i w ≤ T.2.1 w ∧ closedExZ N i w ≤ T.2.2 w ∧
          (0 < i ∧ i < N → closedExZ N i w + 1 ≤ T.2.1 w ∧ closedExZ N i w + 1 ≤ T.2.2 w) := fun i => by
    by_cases c : 0 < i ∧ i < N
    · obtain ⟨X, C, D, h1, h2⟩ := closedEx_part (M := M) c.1 c.2
      refine ⟨(X, C, D), fun _ => ⟨h1, fun w hw => ?_⟩⟩
      obtain ⟨a, b, d⟩ := h2 w hw
      simp only [closedExZ, ite_eq_left c]
      exact ⟨a, by linarith, by linarith, fun _ => ⟨by linarith, by linarith⟩⟩
    · refine ⟨(fun _ => 0, fun _ => 0, fun _ => 0), fun hi => ?_⟩
      have e : i = 0 ∨ i = N := by omega
      have e1 : closedExS N i = {closedExP i} := ite_eq_left e
      have e2 : closedExQ N i = closedExP i := by simp [closedExQ, closedExP, e]
      rw [e1, e2]
      exact ⟨closed_node _, fun w _ => by simp [closedExZ, c]⟩
  choose T hT using ex
  have kind : ∀ i < N, ThreeOpen (if 0 < i ∧ i + 1 < N then MissKind.three else .full) := fun i _ => by split_ifs <;> simp [ThreeOpen]
  have nq : ∀ i, 0 < i → i < N → closedExP i ≠ closedExQ N i := fun i h1 h2 => by simp [closedExP, closedExQ, h1.ne', h2.ne]
  have cutHi : ∀ i, ∀ x y : ℕ × Fin 4, x.1 = i → y.1 = i + 1 → closedExHi s(x, y) = 2 := fun i x y hx hy => ite_eq_right fun ⟨a, b, e, h⟩ => by
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  obtain ⟨w, hw, h⟩ := closed_word (o := 1) (κ := 1) (Z := closedExZ N) F (fun i hi => (hT i hi).1) (fun i hi w hw => by obtain ⟨a, b, c, -⟩ := (hT i hi).2 w hw; exact ⟨a, b, c⟩)
    (fun t ht w hw => ((hT _ ht.le).2 w hw).2.2.2 ⟨by omega, ht⟩) (fun t ht => nq _ (by omega) ht) (fun a b _ => by unfold closedExHi; split_ifs <;> norm_num) (fun _ _ => le_rfl)
    (fun i _ x y hx hy _ => ⟨rfl, by rw [cutHi i x y (closedEx_port hx).1 (closedEx_port hy).1]; norm_num⟩)
    (fun t ht => (closed_open_ends (F.cut (2 * t) (by omega)) (kind _ (by omega))).2 _ (Or.inl rfl)) fun t ht => (closed_open_ends (F.cut (2 * t + 1) ht) (kind _ ht)).1 _ (Or.inl rfl)
  refine ⟨w, hw, closedEx_tour (by omega) M, fun P hP => ?_⟩
  have := closed_walk_le (closed_row F fun i hi => (hT i hi).1) (by simp [closedExP]; omega) hw hP
  simp only [min_self, mul_one] at h
  exact h.trans this

end Example

end MobilityMatters.Survey.OnlineExploration.EstimatesClosedTours
