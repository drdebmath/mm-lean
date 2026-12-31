module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesLanes

@[expose] public section

/-!
# Online exploration, variant `estimates`: cells with a hidden exit, in chains

Hub task #7438, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `3/2 < ϑ < 15/4`.  This file raises the bound for ALL
algorithms from `301/200` to `1507/1000` for `17/10 ≤ ϑ < 7/4`, and proves a general step from a finite cell to such a bound.

## The family

*The cell with a hidden exit* (`exitGame`, `exitCell`).  Two ports `0`, `5` and four inner nodes close to each other.  Each
inner node has its own edges to the two ports.  From the entry port the robot sees the edges to that port; an edge to the other
port is seen only at its inner node or at the other port.  So one early look does not show which way out is cheap
(`EstimatesLanes` proves that such a look beats the lane instance).

*The chain* (`chain_cell`, `grow`).  Copies of a cell stand in a chain between two new ports, with the links and the
adversary of `EstimatesLower`: of the links between two neighbours, those at the first visited end node weigh `ω`, the
others `(1 + σ) ω`.  The chain is the cell of the next level.  A finite game pays for its start and its end; in a long
chain these costs vanish.

## The argument

`Cell σ R c ω`: every covering set of excursions pays `R` times some offline walk between the ports, plus `c`, plus `σ ω`,
where the robot gets `σ ω` for each end of an excursion that is not at its first port (`away`).

* *One level* (`level_cost`).  Such an end is a dear crossing of the cut that the component owns, or a crossing of its other
  cut, and the first entry is not counted (`owner_ends`, `away_le`).  Each cut has one owner and no component owns both its
  cuts, so the ends in all components are at most (dear crossings) + (crossings) `- K` (`count_sum`).  This needs only
  `σ ≤ 1`; the step of `EstimatesLower` needs `σ ≤ 1/2`.
* *Growth* (`grow`).  The next links weigh `K (1 - σ)/σ · ω`.  If `c + (1 + σ - R) σ / (2 σ - 1) · ω > 0`, then after enough
  levels `c ≥ 0`, and the ratio is at least `R` (`cell_instance`, `ratio_ge_of_cell`).
* *The finite check* (`closed_pays`, `exit_pay`).  A move from port to port inside the cell costs at most `σ ω`.  So all
  excursions together are one closed walk (`join_excursions`), and it is enough to bound closed walks.  This is a
  `Compact` game on seven nodes whose robot starts with a paid amount (`checkFrom`, `walk_pays`); the kernel goes through
  all 720 orders.  The cell exchanges its ports (`turn`), so one game serves both entries.

## Numerical values (not used in the proofs)

The largest `R` found for chains of cells with `n` nodes, by a local search over the weights with an exact minimax over
the orders; the port edge weighs at most `σ ω`.  They are values found, NOT upper limits.  A cell with two nodes gives `3/2` at each of these `θ`.

| `θ` | `n = 5` | `n = 6` | `n = 7` | proved before (`EstimatesMiddle.bound`) |
|---|---|---|---|---|
| `8/5` | 1.5000 | 1.5000 | not run | `3/2` |
| `33/20` | 1.5000 | 1.5000 | not run | `3/2` |
| `17/10` | 1.5037 | 1.5074 | 1.5074 | `301/200 = 1.505` |
| `9/5` | 1.5053 | 1.5107 | not run | `38/25 = 1.52` |
| `2` | 1.5108 | 1.5505 | 1.5460 | `21/13 = 1.615…` |

So the family does not exceed the known bound at `θ = 8/5` and at `θ = 2`, and it does at `θ = 17/10`.  (The value for
`n = 7` at `θ = 2` is below that for `n = 6`: the search there had not converged.)

## Status

| source | Lean | status |
|---|---|---|
| (none) a chain of cells is a cell | `chain_cell` | PROVED (hypotheses: `0 < σ`, `σ ≤ 1`, `0 < ω`, `0 ≤ R`) |
| (none) a cell gives a bound for all algorithms and all `θ ≥ 1 + σ` | `ratio_ge_of_cell` | PROVED (hypotheses: `1/2 < σ < 1`, `0 ≤ R`, `0 < ω`, a `Cell σ R c ω`, `0 < c + (1 + σ - R) σ / (2 σ - 1) ω`; the algorithm explores every instance; `1 + σ ≤ θ`) |
| (none) the cell with a hidden exit, `σ = 7/10`, `R = 1507/1000` | `exitCell` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7, the smaller bound `1507/1000` for `ϑ ≥ 17/10` | `ratio_ge_exit` | PROVED (hypotheses: the algorithm explores every instance; `17/10 ≤ θ`) |
| (none) that bound on `model_estimates`, else the one of `EstimatesLanes` | `needsAt_exitBound`, `lanesBound_le_exitBound` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `3/2 < ϑ < 15/4` |
| an algorithm that beats all chains of cells with a hidden exit | none | NOT STATED: neither found nor excluded |

## What is not covered

* A bound above `3/2` for `3/2 < ϑ < 17/10`: no cell found.
* `ratio_ge_of_cell` for `σ = 1` (`θ = 2`): there the next links would weigh `0`, and one level is all there is.
* Cells with more than two ports, graphs of cells that are not chains, and randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesExit

open MobilityMatters.Formalization
open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.EstimatesLower
open MobilityMatters.Survey.OnlineExploration.EstimatesLowerTwo (Game)
open MobilityMatters.Survey.OnlineExploration.EstimatesMiddle (Compact)

/-! ## Cells -/

section away

variable {V : Type}

open Classical in
/-- How many ends of the excursion `E` are not at the port `h`. -/
noncomputable def miss (h : Option V) (E : List V) : ℕ :=
  (if E.head? = h then 0 else 1) + (if E.getLast? = h then 0 else 1)

/-- How many ends of the excursions are not at the port at which the first one starts. -/
noncomputable def away (Es : List (List V)) : ℕ := (Es.map (miss Es.flatten.head?)).sum

/-- An excursion has two ends. -/
theorem miss_le (h : Option V) (E : List V) : miss h E ≤ 2 := by
  unfold miss; split_ifs <;> omega

/-- The first end of the first excursion is not counted. -/
theorem away_lt {Es : List (List V)} (h : ∀ E ∈ Es, E ≠ []) (hne : Es ≠ []) : away Es + 1 ≤ 2 * Es.length := by
  match Es, hne with
  | E :: Fs, _ =>
    have h1 : (E :: Fs).flatten.head? = E.head? := by
      rw [List.flatten_cons, List.head?_append_of_ne_nil _ (h E (by simp))]
    have h2 : miss E.head? E ≤ 1 := by
      unfold miss; rw [ite_eq_left rfl]; split_ifs <;> omega
    have h3 : ∀ (k : Option V) (Gs : List (List V)), (Gs.map (miss k)).sum ≤ 2 * Gs.length := by
      intro k Gs
      induction Gs with
      | nil => simp
      | cons a l ih => have := miss_le k a; simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    have h4 := h3 E.head? Fs
    unfold away
    rw [h1, List.map_cons, List.sum_cons, List.length_cons]
    omega

end away

/-- **A cell**: a component with an adversary (`Gadget`; its own bounds are not used) in which every covering set of
excursions pays at least `R` times some offline walk between the ports, plus `c`, plus `σ ω`, where the robot is given
`σ ω` for each end of an excursion that is not at its first port.  So one excursion that ends at the other port pays
`c + R · (offline)`, one that returns pays `σ ω` more, and leaving at one port to come back at the other costs `σ ω`. -/
structure Cell (σ R c ω : ℝ) where
  p : ℝ
  G : Gadget σ (-(σ * ω)) p ω
  pay : ∀ Es, Valid G.Adj G.port Es → (∀ v, v ∈ Es.flatten) →
    ∃ P, P.head? = some (G.port false) ∧ P.getLast? = some (G.port true) ∧ P.IsChain G.Adj ∧ (∀ v, v ∈ P) ∧
      c + σ * ω + R * stepSum (G.W Es.flatten) P ≤ esum (G.W Es.flatten) Es + σ * ω * away Es

/-! ## Ends of excursions and crossings -/

/-- The values `g` at the first nodes of the excursions, counted at the steps that enter. -/
theorem enter_sum {α β : Type} (q : α → Option β) (g : β → ℕ) : ∀ l : List α,
    stepSum (fun a b => if q a = none then (q b).elim 0 g else 0) l + (l.head?.bind q).elim 0 g =
      ((parts q l).map (fun E => E.head?.elim 0 g)).sum
  | [] => rfl
  | [a] => by
    cases h : q a with
    | none => rw [parts_none h]; simp [stepSum, parts, h]
    | some x => rw [parts_single h]; simp [stepSum, h]
  | a :: b :: l => by
    have ih := enter_sum q g (b :: l)
    simp only [stepSum, List.head?_cons, Option.bind_some] at ih ⊢
    cases h : q a with
    | none => rw [parts_none h, ← ih]; simp [add_comm]
    | some x =>
      cases hb : q b with
      | none =>
        rw [parts_some_none h hb, List.map_cons, List.sum_cons, ← ih]; simp [hb, add_comm]
      | some y =>
        obtain ⟨E, Es, e1, e2⟩ := parts_some_some h hb l
        rw [e1, hb] at ih
        rw [e2]
        simp only [List.map_cons, List.sum_cons, List.head?_cons, Option.elim_some, reduceCtorEq, ite_false] at ih ⊢
        omega

/-- The values `g` at the last nodes of the excursions, counted at the steps that leave. -/
theorem leave_sum {α β : Type} (q : α → Option β) (g : β → ℕ) : ∀ l : List α,
    stepSum (fun a b => if q b = none then (q a).elim 0 g else 0) l + (l.getLast?.bind q).elim 0 g =
      ((parts q l).map (fun E => E.getLast?.elim 0 g)).sum
  | [] => rfl
  | [a] => by
    cases h : q a with
    | none => rw [parts_none h]; simp [stepSum, parts, h]
    | some x => rw [parts_single h]; simp [stepSum, h]
  | a :: b :: l => by
    have ih := leave_sum q g (b :: l)
    simp only [stepSum, List.getLast?_cons_cons] at ih ⊢
    cases h : q a with
    | none => rw [parts_none h, ← ih]; simp
    | some x =>
      cases hb : q b with
      | none =>
        rw [parts_some_none h hb, List.map_cons, List.sum_cons, ← ih]; simp [add_assoc]
      | some y =>
        obtain ⟨E, Es, e1, e2⟩ := parts_some_some h hb l
        rw [e1] at ih
        rw [e2]
        simp only [List.map_cons, List.sum_cons, List.getLast?_cons_cons, reduceCtorEq, ite_false] at ih ⊢
        linarith

/-- A sum of natural numbers is monotone. -/
theorem esum_le_nat {α : Type} {f g : α → α → ℕ} (Es : List (List α))
    (h : ∀ E ∈ Es, ∀ x y, Step E x y → f x y ≤ g x y) : esum f Es ≤ esum g Es := by
  have hs : ∀ (f : α → α → ℕ) (l : List α), ((stepSum f l : ℕ) : ℝ) = stepSum (fun a b => (f a b : ℝ)) l := by
    intro f l
    induction l with
    | nil => simp [stepSum]
    | cons a l ih => cases l with
      | nil => simp [stepSum]
      | cons b l => simp only [stepSum, Nat.cast_add] at ih ⊢; rw [ih]
  have cast : ∀ (f : α → α → ℕ) (Es : List (List α)), ((esum f Es : ℕ) : ℝ) = esum (fun a b => (f a b : ℝ)) Es := by
    intro f Es
    induction Es with
    | nil => simp [esum]
    | cons E Es ih => rw [esum_cons, esum_cons, Nat.cast_add, ih, hs]
  refine Nat.cast_le (α := ℝ).1 ?_
  rw [cast, cast]
  exact esum_le Es (fun E hE x y hs => Nat.cast_le.2 (h E hE x y hs))

section count

variable {V : Type} {K : ℕ} {Adj : V → V → Prop} {port : Bool → V} {Es : List (List (Bool ⊕ (Fin K × V)))}

/-- What a step pays for an end of an excursion into component `j`. -/
def endAt (j : ℕ) (g : V → ℕ) (u v : Bool ⊕ (Fin K × V)) : ℕ :=
  (if comp j u = none then (comp j v).elim 0 g else 0) + (if comp j v = none then (comp j u).elim 0 g else 0)

/-- The ends of the excursions into component `j` are the steps that enter or leave it. -/
theorem subs_ends (hV : Valid (SAdj Adj port) Sum.inl Es) (j : ℕ) (g : V → ℕ) :
    ((subs j Es).map (fun F => F.head?.elim 0 g + F.getLast?.elim 0 g)).sum = esum (endAt j g) Es := by
  induction Es with
  | nil => rfl
  | cons E Es ih =>
    have ih := ih (fun F hF => hV F (by simp [hF]))
    obtain ⟨-, -, ⟨b, hb⟩, b', hb'⟩ := hV E (by simp)
    have h1 := enter_sum (comp j) g E
    have h2 := leave_sum (comp j) g E
    rw [hb] at h1
    rw [hb'] at h2
    unfold subs at ih ⊢
    rw [esum_cons, ← ih, List.flatMap_cons, List.map_append, List.sum_append, List.sum_map_add, ← h1, ← h2]
    unfold endAt
    rw [stepSum_add]
    simp [comp]

open Classical in
/-- The number of crossings of the cut `l` over dear links. -/
noncomputable def dear (port : Bool → V) (l : ℕ) (Es : List (List (Bool ⊕ (Fin K × V)))) : ℕ :=
  esum (fun u v => if cross l u v ∧ ¬ (owner port Es.flatten l = some u ∨ owner port Es.flatten l = some v)
    then 1 else 0) Es

/-- The owner of the cut `l` stands at position `i`. -/
def Own (port : Bool → V) (Es : List (List (Bool ⊕ (Fin K × V)))) (l i : ℕ) : Prop :=
  ∃ w, owner port Es.flatten l = some w ∧ pos w = i

/-- **A component that owns the cut `l`**: an end of an excursion at its second port is a dear crossing of `l`, or a
crossing of its other cut `l'`; the first entry is a crossing of `l'` that is not counted. -/
theorem owner_ends (hV : Valid (SAdj Adj port) Sum.inl Es) {j l l' : ℕ}
    (hl : (l = j ∧ l' = j + 1) ∨ (l = j + 1 ∧ l' = j)) (ho : Own port Es l (j + 1)) (hj : j < K) {x₀ : V}
    (hx₀ : (subs j Es).flatten.head? = some x₀) {g : V → ℕ} (hg0 : g x₀ = 0) (hg : ∀ y, g y ≤ 1) :
    esum (endAt j g) Es + 1 ≤ dear port l Es + cnt l' Es := by
  classical
  obtain ⟨w, ho, hw⟩ := ho
  obtain ⟨x, hwx⟩ : ∃ x, comp j w = some x := Option.ne_none_iff_exists'.1 (fun h => (comp_eq_none hj).1 h hw)
  obtain ⟨hhead, z, ⟨F, hF, hsF⟩, hz, hzc, -⟩ := owner_spec hV (by omega : l = j ∨ l = j + 1) ho hwx
  obtain rfl : x = x₀ := by
    rw [subs_flatten, hhead] at hx₀; exact Option.some.inj hx₀
  have hadjF := hsF.rel (hV F hF).2.1
  have q2 : cross l' z w ∧ w = w := by
    refine ⟨?_, rfl⟩
    have p1 := (hadjF.port_of_ne (by rw [hw]; exact hz)).1
    have p2 := hadjF.pos
    have p3 : ¬ (pos z = l ∨ pos z = l + 1) := fun h => hzc ⟨p1, h⟩
    unfold cross; omega
  have k2 : 1 ≤ esum (fun a b => if cross l' a b ∧ b = w then 1 else 0) Es := by
    refine le_trans (le_of_eq ?_) (le_esum _ hF hsF)
    exact (ite_eq_left q2).symm
  have key : esum (fun a b => endAt j g a b + if cross l' a b ∧ b = w then 1 else 0) Es ≤
      esum (fun a b => (if cross l a b ∧ ¬ (owner port Es.flatten l = some a ∨ owner port Es.flatten l = some b)
        then 1 else 0) + if cross l' a b then 1 else 0) Es := by
    refine esum_le_nat Es (fun E hE u v hs => ?_)
    have h3 := (hs.rel (hV E hE).2.1).pos
    rcases hu : comp j u with _ | a <;> rcases hv : comp j v with _ | b
    · have hvw : v ≠ w := by rintro rfl; rw [hwx] at hv; simp at hv
      simp [endAt, hu, hv, hvw]
    · have p1 := (comp_eq_none hj).1 hu
      have p2 := comp_pos hv
      have p3 : endAt j g u v = g b := by simp [endAt, hu, hv]
      have p4 := hg b
      rw [p3]
      have huw : owner port Es.flatten l ≠ some u := by
        rw [ho]; intro h; exact p1 ((Option.some.inj h) ▸ hw)
      by_cases hb : b = x
      · subst hb
        rw [hg0, zero_add]
        split_ifs <;> simp_all
      · have hvw : v ≠ w := by rintro rfl; rw [hwx] at hv; exact hb (Option.some.inj hv).symm
        have hvo : owner port Es.flatten l ≠ some v := by rw [ho]; intro h; exact hvw (Option.some.inj h).symm
        have : cross l u v ∨ cross l' u v := by unfold cross; omega
        rcases this with h | h
        · simp only [h, huw, hvo, hvw, and_false, ite_false, or_self, not_false_eq_true, and_self, ite_true]; omega
        · simp only [h, hvw, and_false, ite_false, ite_true]; omega
    · have hvw : v ≠ w := by rintro rfl; rw [hwx] at hv; simp at hv
      have p1 := (comp_eq_none hj).1 hv
      have p2 := comp_pos hu
      have p3 : endAt j g u v = g a := by simp [endAt, hu, hv]
      have p4 := hg a
      rw [p3]
      have hvo : owner port Es.flatten l ≠ some v := by rw [ho]; intro h; exact hvw (Option.some.inj h).symm
      by_cases ha : a = x
      · subst ha; simp [hg0, hvw]
      · have huw : u ≠ w := by rintro rfl; rw [hwx] at hu; exact ha (Option.some.inj hu).symm
        have huo : owner port Es.flatten l ≠ some u := by rw [ho]; intro h; exact huw (Option.some.inj h).symm
        have : cross l u v ∨ cross l' u v := by unfold cross; omega
        rcases this with h | h
        · simp only [h, huo, hvo, hvw, and_false, ite_false, or_self, not_false_eq_true, and_self, ite_true]; omega
        · simp only [h, hvw, and_false, ite_false, ite_true]; omega
    · have p1 := comp_pos hu
      have p2 := comp_pos hv
      have : ¬ cross l' u v := by unfold cross; omega
      simp [endAt, hu, hv, this]
  rw [esum_add, esum_add] at key
  unfold dear cnt
  omega

open Classical in
/-- The ends of excursions of one component, charged to its two cuts. -/
theorem away_le (hV : Valid (SAdj Adj port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) {j : ℕ} (hj : j < K) :
    (away (subs j Es) : ℤ) ≤ (if Own port Es j (j + 1) then (dear port j Es : ℤ) else cnt j Es - 1) +
      (if Own port Es (j + 1) (j + 1) then (dear port (j + 1) Es : ℤ) else cnt (j + 1) Es - 1) +
      if Own port Es j (j + 1) ∨ Own port Es (j + 1) (j + 1) then 0 else 1 := by
  have hV' := subs_valid hV j
  have hmem := subs_cover hC hj (port false)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, (subs j Es).flatten.head? = some x₀ := by
    cases h : (subs j Es).flatten with
    | nil => rw [h] at hmem; simp at hmem
    | cons a l => exact ⟨a, rfl⟩
  have huniq : ¬ (Own port Es j (j + 1) ∧ Own port Es (j + 1) (j + 1)) := by
    rintro ⟨⟨w, ho, hw⟩, w', ho', hw'⟩
    obtain ⟨x, hx⟩ : ∃ x, comp j w = some x := Option.ne_none_iff_exists'.1 (fun h => (comp_eq_none hj).1 h hw)
    obtain ⟨x', hx'⟩ : ∃ x, comp j w' = some x := Option.ne_none_iff_exists'.1 (fun h => (comp_eq_none hj).1 h hw')
    exact owner_unique hV ho hx ho' hx'
  have hends : away (subs j Es) = esum (endAt j (fun y => if y = x₀ then 0 else 1)) Es := by
    rw [← subs_ends hV]
    unfold away
    rw [hx₀]
    congr 1
    refine List.map_congr_left (fun F hF => ?_)
    obtain ⟨-, -, ⟨b, hb⟩, b', hb'⟩ := hV' F hF
    unfold miss
    rw [hb, hb']
    simp
  by_cases h1 : Own port Es j (j + 1)
  · have h2 : ¬ Own port Es (j + 1) (j + 1) := fun h => huniq ⟨h1, h⟩
    have := owner_ends hV (Or.inl ⟨rfl, rfl⟩) h1 hj hx₀ (g := fun y => if y = x₀ then 0 else 1) (by simp)
      (fun y => by split_ifs <;> omega)
    rw [← hends] at this
    simp only [h1, h2, ite_true, ite_false, true_or]
    omega
  · by_cases h2 : Own port Es (j + 1) (j + 1)
    · have := owner_ends hV (Or.inr ⟨rfl, rfl⟩) h2 hj hx₀ (g := fun y => if y = x₀ then 0 else 1) (by simp)
        (fun y => by split_ifs <;> omega)
      rw [← hends] at this
      simp only [h1, h2, ite_true, ite_false, or_true]
      omega
    · have h3 := cnt_add hV hj
      have h4 := away_lt (Es := subs j Es) (fun E hE => (hV' E hE).1) (by rintro h; rw [h] at hmem; simp at hmem)
      simp only [h1, h2, ite_false, or_self]
      omega

end count

open Classical in
/-- **The count of one level.**  Every cut has its owner on one side; no component owns both its cuts. -/
theorem count_sum {K : ℕ} (N D Y : ℕ → ℤ) (A B : ℕ → Prop) (hD : ∀ l, 0 ≤ D l) (hN : ∀ l, 0 ≤ N l)
    (hAB : ∀ l, l ≤ K → (A l ↔ ¬ B l)) (hu : ∀ j, j < K → ¬ (A j ∧ B (j + 1)))
    (h : ∀ j, j < K → Y j ≤ (if A j then D j else N j - 1) + (if B (j + 1) then D (j + 1) else N (j + 1) - 1) +
      if A j ∨ B (j + 1) then 0 else 1) :
    ∑ j ∈ Finset.range K, Y j ≤ ∑ l ∈ Finset.range (K + 1), (D l + N l) - K := by
  have key : ∀ k, k ≤ K → ∑ j ∈ Finset.range k, Y j ≤
      ∑ l ∈ Finset.range k, (D l + N l) - k + if B k then D k else N k := by
    intro k
    induction k with
    | zero => intro _; simp only [Finset.range_zero, Finset.sum_empty]; have := hD 0; have := hN 0; split_ifs <;> simpa
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := h k (by omega)
      have h3 := hAB k (by omega)
      have h4 := hu k (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      push_cast
      by_cases hB : B k
      · have hA : ¬ A k := fun hA => h3.1 hA hB
        by_cases hB' : B (k + 1)
        · simp only [hA, hB, hB', ite_true, ite_false, or_true] at h1 h2 ⊢; linarith
        · simp only [hA, hB, hB', ite_true, ite_false, or_self] at h1 h2 ⊢; linarith
      · have hA : A k := h3.2 hB
        have hB' : ¬ B (k + 1) := fun hB' => h4 ⟨hA, hB'⟩
        simp only [hA, hB, hB', ite_true, ite_false, true_or] at h1 h2 ⊢; linarith
  have h1 := key K le_rfl
  rw [Finset.sum_range_succ]
  have h2 := hD K
  have h3 := hN K
  split_ifs at h1 <;> linarith
/-! ## One more level -/

section level

variable {σ a p ω : ℝ} (G : Gadget σ a p ω) {K : ℕ} {Es : List (List (Bool ⊕ (Fin K × G.V)))}

/-- What the walk pays on the cut `l`: `ω` per crossing, and `σ ω` more per dear one. -/
theorem cutW_eq (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (l : ℕ) :
    cutW G Es l = ω * cnt l Es + σ * ω * dear G.port l Es := by
  classical
  unfold cnt dear cutW
  rw [← esum_ite, ← esum_ite, ← esum_add]
  refine esum_congr Es (fun E hE u v hs => ?_)
  by_cases hx : cross l u v
  · have h1 := (hs.rel (hV E hE).2.1).pos
    have h2 := hx
    unfold cross at h2
    have h3 : min (pos u) (pos v) = l := by omega
    rw [ite_eq_left hx, ite_eq_left hx, SW_of_ne G _ (cross_ne G hx)]
    unfold linkW
    rw [h3]
    by_cases ho : owner G.port Es.flatten l = some u ∨ owner G.port Es.flatten l = some v
    · rw [ite_eq_left ho, ite_eq_right (fun h => h.2 ho), add_zero]
    · rw [ite_eq_right ho, ite_eq_left ⟨hx, ho⟩]; ring
  · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right (fun h => hx h.1), add_zero]

/-- The owner of a cut stands on one of its two sides. -/
theorem own_side (hC : ∀ v, v ∈ Es.flatten) {l : ℕ} (hl : l ≤ K) :
    Own G.port Es l (l + 1) ↔ ¬ Own G.port Es l l := by
  classical
  obtain ⟨b1, b2⟩ := stand_pos (K := K) G.port (fun _ => false) (show l ≤ K + 1 by omega)
  obtain ⟨w, hw⟩ : ∃ w, owner G.port Es.flatten l = some w :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hC (stand K G.port (fun _ => false) l),
      decide_eq_true (⟨b2, Or.inl b1⟩ : atCut G.port l _)⟩)
  have hwc : atCut G.port l w := by simpa using List.find?_some hw
  constructor
  · rintro ⟨u, hu, h1⟩ ⟨u', hu', h2⟩
    rw [hu] at hu'
    obtain rfl := Option.some.inj hu'
    omega
  · intro h
    rcases hwc.2 with h1 | h1
    · exact absurd ⟨w, hw, h1⟩ h
    · exact ⟨w, hw, h1⟩

/-- If all excursions start and end at the same port, every cut is crossed an even number of times. -/
theorem cnt_even (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (h0 : away Es = 0) (l : ℕ) : cnt l Es % 2 = 0 := by
  classical
  have h1 : ∀ E ∈ Es, E.head? = E.getLast? := by
    intro E hE
    unfold away at h0
    have := List.sum_eq_zero_iff.1 h0 _ (List.mem_map_of_mem hE)
    unfold miss at this
    have h2 : E.head? = Es.flatten.head? := by by_contra h; rw [ite_eq_right h] at this; omega
    have h3 : E.getLast? = Es.flatten.head? := by by_contra h; rw [ite_eq_right h] at this; omega
    rw [h2, h3]
  have h2 : ∀ Fs : List (List (Bool ⊕ (Fin K × G.V))), (∀ E ∈ Fs, E ∈ Es) → cnt l Fs % 2 = 0 := by
    intro Fs
    induction Fs with
    | nil => intro _; rfl
    | cons E Fs ih =>
      intro h
      have hE := h E (by simp)
      have ih := ih (fun F hF => h F (by simp [hF]))
      obtain ⟨-, -, ⟨b, hb⟩, -⟩ := hV E hE
      have p1 := parity_changes (fun u : Bool ⊕ (Fin K × G.V) => pos u ≤ l) E _ _ hb (h1 E hE ▸ hb)
      simp only [ite_true] at p1
      have p2 : cnt l (E :: Fs) = stepSum (fun a b : Bool ⊕ (Fin K × G.V) =>
          if (pos a ≤ l ∧ ¬ pos b ≤ l) ∨ (pos b ≤ l ∧ ¬ pos a ≤ l) then 1 else 0) E + cnt l Fs := by
        unfold cnt; rw [esum_cons]; rfl
      omega
  exact h2 Es (fun _ h => h)

/-- **What a level pays**, when component `j` pays `c + σ ω + R w j - σ ω (away ends)`. -/
theorem level_cost {R c : ℝ} (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hω : 0 < ω) (w : ℕ → ℝ)
    (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten)
    (hpay : ∀ j, j < K → c + σ * ω + R * w j ≤ inside G Es j + σ * ω * away (subs j Es)) :
    K * (c + (1 + σ) * ω) + K * (1 - σ) * ω + R * ∑ j ∈ Finset.range K, w j ≤
      esum (SW G Es.flatten) Es + K * (1 - σ) * ω * away Es := by
  classical
  have hσω : 0 ≤ σ * ω := mul_nonneg hσ hω.le
  have hτω : 0 ≤ (1 - σ) * ω := mul_nonneg (by linarith) hω.le
  have s1 := count_sum (K := K) (fun l => (cnt l Es : ℤ)) (fun l => (dear G.port l Es : ℤ))
    (fun j => (away (subs j Es) : ℤ)) (fun l => Own G.port Es l (l + 1)) (fun l => Own G.port Es l l)
    (fun _ => Int.natCast_nonneg _) (fun _ => Int.natCast_nonneg _) (fun l hl => own_side G hC hl) (by
      rintro j hj ⟨⟨w, ho, hw⟩, w', ho', hw'⟩
      obtain ⟨x, hx⟩ : ∃ x, comp j w = some x := Option.ne_none_iff_exists'.1 (fun h => (comp_eq_none hj).1 h hw)
      obtain ⟨x', hx'⟩ : ∃ x, comp j w' = some x := Option.ne_none_iff_exists'.1 (fun h => (comp_eq_none hj).1 h hw')
      exact owner_unique hV ho hx ho' hx')
    (fun j hj => away_le hV hC hj)
  have s2 : ∑ j ∈ Finset.range K, (away (subs j Es) : ℝ) ≤
      ∑ l ∈ Finset.range (K + 1), (dear G.port l Es : ℝ) + ∑ l ∈ Finset.range (K + 1), (cnt l Es : ℝ) - K := by
    rw [← Finset.sum_add_distrib]
    exact_mod_cast s1
  have s3 := Finset.sum_le_sum (fun j (hj : j ∈ Finset.range K) => hpay j (Finset.mem_range.1 hj))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at s3
  have s4 : ∑ l ∈ Finset.range (K + 1), cutW G Es l = ω * ∑ l ∈ Finset.range (K + 1), (cnt l Es : ℝ) +
      σ * ω * ∑ l ∈ Finset.range (K + 1), (dear G.port l Es : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l _ => cutW_eq G hV l)
  rw [cost_split G hV, s4]
  have s5 := mul_le_mul_of_nonneg_left s2 hσω
  have hz : ∀ l l', l < l' → l' ≤ K → ¬ (cnt l Es = 0 ∧ cnt l' Es = 0) :=
    fun l l' hll hl' hz => cnt_zero hV hC (G.port false) hl' hll hz.1 hz.2
  have s6 : (2 : ℝ) * K ≤ ∑ l ∈ Finset.range (K + 1), (cnt l Es : ℝ) + K * away Es := by
    by_cases h0 : away Es = 0
    · have := even_sum (K := K) (fun l => cnt l Es) (fun l _ => cnt_even G hV h0 l) hz
      have : (2 : ℝ) * K ≤ ∑ l ∈ Finset.range (K + 1), (cnt l Es : ℝ) := by exact_mod_cast this
      rw [h0]; simpa using this
    · have := even_sum (K := K) (fun l => 2 * cnt l Es) (fun l _ => by omega) (fun l l' h1 h2 h => hz l l' h1 h2 (by omega))
      rw [← Finset.mul_sum] at this
      have : K ≤ ∑ l ∈ Finset.range (K + 1), cnt l Es := by omega
      have t1 : (K : ℝ) ≤ ∑ l ∈ Finset.range (K + 1), (cnt l Es : ℝ) := by exact_mod_cast this
      have t2 : (1 : ℝ) ≤ away Es := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      have t3 : (K : ℝ) * 1 ≤ K * away Es := mul_le_mul_of_nonneg_left t2 (Nat.cast_nonneg _)
      linarith
  have s7 := mul_le_mul_of_nonneg_left s6 hτω
  nlinarith

/-- A walk through the whole level from walks through the components, with a weight for each. -/
theorem walk_level {V : Type} {Adj : V → V → Prop} {port : Bool → V}
    (f : Bool ⊕ (Fin K × V) → Bool ⊕ (Fin K × V) → ℝ) (c : ℕ → ℝ) (ω : ℝ) (d : ℕ → Bool) (T : ℕ → List V)
    (hT : ∀ (j : ℕ) (hj : j < K), (T j).head? = some (port (d j)) ∧
      (T j).getLast? = some (port (!d j)) ∧ (T j).IsChain Adj ∧ (∀ v, v ∈ T j) ∧
        stepSum f ((T j).map (fun x => Sum.inr (⟨j, hj⟩, x))) ≤ c j)
    (hf : ∀ k, k ≤ K → f (stand K port (fun j => !d j) k) (stand K port d (k + 1)) ≤ ω) :
    ∃ P, P.head? = some (Sum.inl false) ∧ P.getLast? = some (Sum.inl true) ∧
      P.IsChain (SAdj Adj port) ∧ (∀ v, v ∈ P) ∧ stepSum f P ≤ ∑ j ∈ Finset.range K, c j + (K + 1) * ω := by
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := join_walks f (SAdj Adj port)
    (fun k => if k = 0 ∨ K < k then 0 else c (k - 1)) ω (EstimatesLower.segment K T) (stand K port d)
    (stand K port (fun j => !d j)) (K + 1) (by
      intro k hk
      cases k with
      | zero => exact ⟨rfl, rfl, by simp [EstimatesLower.segment], by simp [EstimatesLower.segment, stepSum]⟩
      | succ j =>
        by_cases hj : j < K
        · obtain ⟨t1, t2, t3, -, t5⟩ := hT j hj
          simp only [EstimatesLower.segment, stand, hj, dite_true]
          refine ⟨by rw [List.head?_map, t1]; rfl, by rw [List.getLast?_map, t2]; rfl, ?_, ?_⟩
          · rw [List.isChain_map]
            exact t3.imp (fun x y h => Or.inl ⟨_, x, y, rfl, rfl, h⟩)
          · rw [ite_eq_right (by omega)]; exact t5
        · simp only [EstimatesLower.segment, stand, hj, dite_false]
          refine ⟨rfl, rfl, by simp, ?_⟩
          rw [ite_eq_left (by omega)]; simp [stepSum]) (by
      intro k hk
      obtain ⟨a1, a2⟩ := stand_pos (K := K) port (fun j => !d j) (show k ≤ K + 1 by omega)
      obtain ⟨b1, b2⟩ := stand_pos (K := K) port d (show k + 1 ≤ K + 1 by omega)
      exact ⟨Or.inr ⟨a2, b2, Or.inl (by omega)⟩, hf k (by omega)⟩)
  refine ⟨P, p1, ?_, p3, ?_, p5.trans (le_of_eq ?_)⟩
  · rw [p2]; simp [stand]
  · rintro ((_ | _) | ⟨i, x⟩)
    · exact p4 0 (by omega) _ (by simp [EstimatesLower.segment])
    · exact p4 (K + 1) le_rfl _ (by simp [EstimatesLower.segment])
    · refine p4 (i.val + 1) (by omega) _ ?_
      simp only [EstimatesLower.segment, i.2, dite_true]
      exact List.mem_map.2 ⟨x, (hT i.val i.2).2.2.2.1 x, rfl⟩
  · rw [Finset.sum_range_succ, Finset.sum_range_succ', ite_eq_left (Or.inl rfl),
      ite_eq_left (Or.inr (Nat.lt_succ_self K)), Finset.sum_congr rfl
        (fun j hj => ite_eq_right (by have := Finset.mem_range.1 hj; omega))]
    simp

/-- **The offline tour of the level uses cheap links only**, and in each component a given walk `P` between the ports, in
one of the two directions. -/
theorem tour_level (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) (P : ℕ → List G.V)
    (hP : ∀ j, j < K → (P j).head? = some (G.port false) ∧ (P j).getLast? = some (G.port true) ∧
      (P j).IsChain G.Adj ∧ ∀ v, v ∈ P j) :
    ∃ Q, Q.head? = some (Sum.inl false) ∧ Q.getLast? = some (Sum.inl true) ∧
      Q.IsChain (SAdj G.Adj G.port) ∧ (∀ v, v ∈ Q) ∧ stepSum (SW G Es.flatten) Q ≤
        ∑ j ∈ Finset.range K, stepSum (G.W (subs j Es).flatten) (P j) + (K + 1) * ω := by
  classical
  choose d hd1 hd2 using choose_ports G hV
  refine walk_level (SW G Es.flatten) (fun j => stepSum (G.W (subs j Es).flatten) (P j)) ω d
    (fun j => if d j then (P j).reverse else P j) (fun j hj => ?_) (fun k hk => ?_)
  · obtain ⟨t1, t2, t3, t4⟩ := hP j hj
    have hw : ∀ T : List G.V, stepSum (SW G Es.flatten) (T.map (fun x => Sum.inr (⟨j, hj⟩, x))) =
        stepSum (G.W (subs j Es).flatten) T := by
      intro T
      rw [stepSum_map, subs_flatten]
      refine stepSum_congr _ (fun x y _ => ?_)
      simp [SW, glue, pos]
    rw [hw]
    cases d j with
    | false => exact ⟨t1, t2, t3, t4, le_rfl⟩
    | true =>
      refine ⟨by simp only [ite_true, List.head?_reverse]; exact t2,
        by simp only [ite_true, List.getLast?_reverse]; exact t1, ?_, fun v => ?_, ?_⟩
      · simp only [ite_true, List.isChain_reverse]
        exact t3.imp (fun x y h => G.adj_symm x y h)
      · simpa using t4 v
      · simp only [ite_true]
        rw [stepSum_reverse _ (G.W_symm _)]
  · obtain ⟨a1, a2⟩ := stand_pos (K := K) G.port (fun j => !d j) (show k ≤ K + 1 by omega)
    obtain ⟨b1, b2⟩ := stand_pos (K := K) G.port d (show k + 1 ≤ K + 1 by omega)
    rw [SW_of_ne G _ (by omega)]
    unfold linkW
    rw [ite_eq_left]
    rw [a1, b1, min_eq_left (Nat.le_succ k)]
    -- the owner of the cut
    obtain ⟨w, hw⟩ : ∃ w, owner G.port Es.flatten k = some w :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hC (stand K G.port d (k + 1)),
        decide_eq_true (⟨b2, Or.inr b1⟩ : atCut G.port k _)⟩)
    have hwc : atCut G.port k w := by simpa using List.find?_some hw
    rw [hw]
    rcases w with b | ⟨i, x⟩
    · cases b with
      | false =>
        have : k = 0 := by have := hwc.2; simp only [pos] at this; omega
        subst this; exact Or.inl rfl
      | true =>
        have : k = K := by have := hwc.2; simp only [pos] at this; omega
        subst this; right; simp [stand]
    · obtain ⟨⟨b, rfl⟩, h⟩ := hwc
      have hi := i.2
      rcases h with h | h
      · left
        simp only [pos] at h
        subst h
        have := hd2 i.val hi b hw
        simp [stand, hi, this]
      · right
        simp only [pos] at h
        obtain rfl : i.val = k := by omega
        have := hd1 i.val hi b hw
        simp [stand, hi, this]


/-- The weights of a level are positive. -/
theorem SW_pos (h0 : 0 ≤ σ) (hω : 0 < ω) (h : List (Bool ⊕ (Fin K × G.V))) (u v : Bool ⊕ (Fin K × G.V)) :
    0 < SW G h u v := by
  unfold SW glue
  split_ifs
  · rcases u with b | ⟨i, x⟩ <;> rcases v with b' | ⟨j, y⟩ <;>
      first | exact hω | exact (G.lo_pos _ _).trans_le (G.lo_le _ _ _)
  · exact hω.trans_le (linkW_ge G h0 hω h u v)

end level

/-- **The chain of `K` copies** of a component between two new ports, for any `σ ≥ 0` and any weight `ω'` of the next
links (`levelGadget` of `EstimatesLower` needs `σ ≤ 1/2`).  Its bounds `any` and `closed` say nothing. -/
noncomputable def chainGadget {σ a p ω : ℝ} (h0 : 0 ≤ σ) (hω : 0 < ω) {ω' : ℝ} (hω' : 0 ≤ ω')
    (G : Gadget σ a p ω) (K : ℕ) :
    Gadget σ (-(σ * ω')) (K * p + (K + 1) * ω) ω' where
  V := Bool ⊕ (Fin K × G.V)
  fin := by have := G.fin; infer_instance
  Adj := SAdj G.Adj G.port
  adj_symm := by
    rintro u v (⟨i, x, y, rfl, rfl, h⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨i, y, x, rfl, rfl, G.adj_symm x y h⟩
    · exact Or.inr ⟨h2, h1, h3.symm⟩
  adj_irrefl := by
    rintro u (⟨i, x, y, rfl, h, h'⟩ | ⟨-, -, h⟩)
    · simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at h
      subst h; exact G.adj_irrefl _ h'
    · omega
  port := Sum.inl
  port_ne := by simp
  conn := by
    obtain ⟨P, h1, h2, h3, h4⟩ := G.conn
    obtain ⟨Q, q1, q2, q3, q4, -⟩ := level_walk (K := K) (Adj := G.Adj) (port := G.port)
      (fun _ _ => 0) 0 0 (fun _ => false) (fun _ => P)
      (fun j _ => ⟨h1, h2, h3, h4, (stepSum_zero _).le⟩) (fun _ _ => le_rfl)
    exact ⟨Q, q1, q2, q3, q4⟩
  lo := glue (fun _ => G.lo) (fun _ _ => ω) ω
  lo_symm := glue_symm (fun _ => G.lo_symm) (fun _ _ => rfl)
  lo_pos u v := by
    unfold glue
    split_ifs
    · rcases u with b | ⟨i, x⟩ <;> rcases v with b' | ⟨j, y⟩ <;>
        first | exact hω | exact G.lo_pos _ _
    · exact hω
  W := SW G
  W_symm h := glue_symm (fun _ => G.W_symm _) (linkW_symm σ ω G.port h)
  lo_le h := glue_le (fun _ => G.lo_le _) (linkW_ge G h0 hω h) le_rfl
  le_hi h u v := by
    rw [← glue_mul]
    refine glue_le (fun _ => G.le_hi _) (fun u v => ?_) (by nlinarith) u v
    unfold linkW
    split_ifs
    · nlinarith
    · exact le_rfl
  stable h v x y hxy hm := by
    classical
    rcases hxy with ⟨i, x, y, rfl, rfl, h'⟩ | ⟨p1, p2, p3⟩
    · have key : ∀ h' : List (Bool ⊕ (Fin K × G.V)), SW G h' (Sum.inr (i, x)) (Sum.inr (i, y)) =
          G.W (h'.filterMap (comp i.val)) x y := fun h' => ite_eq_left rfl
      rw [key, key, List.filterMap_append]
      have hm' : x ∈ h.filterMap (comp i.val) ∨ y ∈ h.filterMap (comp i.val) := by
        rcases hm with hm | hm
        · exact Or.inl (List.mem_filterMap.2 ⟨_, hm, by simp [comp]⟩)
        · exact Or.inr (List.mem_filterMap.2 ⟨_, hm, by simp [comp]⟩)
      cases hv : comp i.val v with
      | none => rw [List.filterMap_cons_none hv]; simp
      | some z =>
        rw [List.filterMap_cons_some hv]
        exact G.stable _ z x y h' hm'
    · have hne : pos x ≠ pos y := by omega
      rw [SW_of_ne G _ hne, SW_of_ne G _ hne]
      have : owner G.port (h ++ [v]) (min (pos x) (pos y)) =
          owner G.port h (min (pos x) (pos y)) := by
        unfold owner
        rw [List.find?_append]
        have : (h.find? (fun v => decide (atCut G.port (min (pos x) (pos y)) v))).isSome := by
          rw [List.find?_isSome]
          rcases hm with hm | hm
          · exact ⟨x, hm, decide_eq_true (⟨p1, by omega⟩ : atCut G.port _ x)⟩
          · exact ⟨y, hm, decide_eq_true (⟨p2, by omega⟩ : atCut G.port _ y)⟩
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 this
        rw [hz]; rfl
      unfold linkW
      rw [this]
  any Es _ _ := (neg_nonpos.2 (mul_nonneg h0 hω')).trans (esum_nonneg (fun x y => (SW_pos G h0 hω _ x y).le) Es)
  closed E _ _ _ := by
    rw [neg_add_cancel]; exact stepSum_nonneg (fun x y => (SW_pos G h0 hω _ x y).le) E
  tour _ hV hC := level_tour G hV hC

/-- **The chain of `K` copies of a cell is a cell.** -/
theorem chain_cell {σ R c ω : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 1) (hω : 0 < ω) (hR : 0 ≤ R) (X : Cell σ R c ω) (K : ℕ) :
    Nonempty (Cell σ R (K * (c + (1 + σ) * ω) - R * ((K + 1) * ω)) (K * ((1 - σ) / σ) * ω)) := by
  obtain ⟨p, G, hpay⟩ := X
  have hω' : 0 ≤ K * ((1 - σ) / σ) * ω := by
    have : 0 ≤ (1 - σ) / σ := div_nonneg (by linarith) h0.le
    positivity
  have e1 : σ * (K * ((1 - σ) / σ) * ω) = K * (1 - σ) * ω := by field_simp
  refine ⟨⟨_, chainGadget h0.le hω hω' G K, fun (Es : List (List (Bool ⊕ (Fin K × G.V)))) hV hC => ?_⟩⟩
  have hV : Valid (SAdj G.Adj G.port) Sum.inl Es := hV
  have h2 : ∀ j, ∃ P : List G.V, j < K → (P.head? = some (G.port false) ∧ P.getLast? = some (G.port true) ∧
      P.IsChain G.Adj ∧ ∀ v, v ∈ P) ∧ c + σ * ω + R * stepSum (G.W (subs j Es).flatten) P ≤
        esum (G.W (subs j Es).flatten) (subs j Es) + σ * ω * away (subs j Es) := by
    intro j
    by_cases hj : j < K
    · obtain ⟨P, a1, a2, a3, a4, a5⟩ := hpay _ (subs_valid hV j) (subs_cover hC hj)
      exact ⟨P, fun _ => ⟨⟨a1, a2, a3, a4⟩, a5⟩⟩
    · exact ⟨[], fun h => absurd h hj⟩
  choose P hP using h2
  obtain ⟨Q, q1, q2, q3, q4, q5⟩ := tour_level G hV hC P (fun j hj => (hP j hj).1)
  refine ⟨Q, q1, q2, q3, q4, ?_⟩
  have h3 := level_cost G h0.le h1 hω (fun j => stepSum (G.W (subs j Es).flatten) (P j)) hV hC (fun j hj => (hP j hj).2)
  have h4 := mul_le_mul_of_nonneg_left q5 hR
  have e2 : σ * (K * ((1 - σ) / σ) * ω) * away Es = K * (1 - σ) * ω * away Es := by rw [e1]
  have h5 : K * (c + (1 + σ) * ω) - R * ((K + 1) * ω) + σ * (K * ((1 - σ) / σ) * ω) + R * stepSum (SW G Es.flatten) Q ≤
      esum (SW G Es.flatten) Es + σ * (K * ((1 - σ) / σ) * ω) * away Es := by
    rw [e2, e1]; linarith
  exact h5

/-- **A cell with `c ≥ 0` defeats every algorithm**: the ratio is at least `R` on one instance, for any `θ ≥ 1 + σ`. -/
theorem cell_instance (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) {σ R c ω θ : ℝ}
    (h0 : 0 ≤ σ) (hθ : 1 + σ ≤ θ) (hR : 0 ≤ R) (hc : 0 ≤ c) (X : Cell σ R c ω) :
    ∃ I : Instance, I.known.vartheta = θ ∧ R ≤ ratio A I := by
  classical
  obtain ⟨p, G, hpay⟩ := X
  have := G.fin
  let e : G.V ≃ Fin (Fintype.card G.V) := Fintype.equivFin G.V
  let H : SimpleGraph (Fin (Fintype.card G.V)) :=
    { Adj := fun x y => G.Adj (e.symm x) (e.symm y)
      symm := ⟨fun x y h => G.adj_symm _ _ h⟩
      loopless := ⟨fun x h => G.adj_irrefl _ h⟩ }
  have hAdj : ∀ x y, H.Adj x y ↔ G.Adj (e.symm x) (e.symm y) := fun _ _ => Iff.rfl
  have hmapChain : ∀ P : List G.V, P.IsChain G.Adj → (P.map e).IsChain H.Adj := by
    intro P hP
    rw [List.isChain_map]
    exact hP.imp (fun x y h => by rw [hAdj]; simpa using h)
  obtain ⟨P0, c1, c2, c3, c4⟩ := G.conn
  obtain ⟨x0, y0, P1, rfl⟩ : ∃ x y l, P0 = x :: y :: l := by
    match P0, c1, c2 with
    | [], h, _ => simp at h
    | [x], h, h' =>
      simp at h h'
      exact absurd (h.symm.trans h') G.port_ne
    | x :: y :: l, _, _ => exact ⟨x, y, l, rfl⟩
  have hxy : G.Adj x0 y0 := (List.isChain_cons_cons.1 c3).1
  have hconn : H.Connected := by
    have hr : ∀ v, H.Reachable (e x0) v := fun v =>
      reachable_of_chain ((y0 :: P1).map e) (e x0) (hmapChain _ c3) v
        (List.mem_map.2 ⟨e.symm v, c4 _, by simp⟩)
    have : Nonempty (Fin (Fintype.card G.V)) := ⟨e x0⟩
    exact ⟨fun u v => (hr u).symm.trans (hr v)⟩
  let lo : Sym2 (Fin (Fintype.card G.V)) → ℝ :=
    Sym2.lift ⟨fun x y => G.lo (e.symm x) (e.symm y), fun x y => G.lo_symm _ _⟩
  have hlo : ∀ x y, lo s(x, y) = G.lo (e.symm x) (e.symm y) := fun _ _ => rfl
  have hlopos : ∀ q, 0 < lo q := by
    intro q
    induction q with
    | h x y => rw [hlo]; exact G.lo_pos _ _
  let K : Known :=
    { n := Fintype.card G.V
      G := H
      connected := hconn
      lo := lo
      hi := fun q => θ * lo q
      lo_pos := fun q _ => hlopos q
      lo_le_hi := fun q _ => by nlinarith [hlopos q]
      s := e (G.port false)
      t := e (G.port true)
      s_ne_t := fun h => G.port_ne (e.injective h) }
  have hvar : K.vartheta = θ := by
    have : Nonempty K.G.edgeSet :=
      ⟨⟨s(e x0, e y0), by
        show H.Adj (e x0) (e y0)
        rw [hAdj]; simpa using hxy⟩⟩
    have hc : ∀ q : K.G.edgeSet, K.hi q / K.lo q = θ := fun q =>
      mul_div_cancel_right₀ θ (hlopos q).ne'
    simp only [Known.vartheta, hc, ciSup_const]
  let W : List (Fin K.n) → Sym2 (Fin K.n) → ℝ := fun h =>
    Sym2.lift ⟨fun x y => G.W (h.map e.symm) (e.symm x) (e.symm y), fun x y => G.W_symm _ _ _⟩
  have hW : ∀ h x y, W h s(x, y) = G.W (h.map e.symm) (e.symm x) (e.symm y) := fun _ _ _ => rfl
  let pol : List (Fin K.n) → Sym2 (Fin K.n) → ℝ := fun h q => if q ∈ K.G.edgeSet then W h q else 1
  have hpol : ∀ h x y, K.G.Adj x y →
      pol h s(x, y) = G.W (h.map e.symm) (e.symm x) (e.symm y) := fun h x y hxy => ite_eq_left hxy
  have hmem : ∀ h, ∀ q ∈ K.G.edgeSet, K.lo q ≤ pol h q ∧ pol h q ≤ K.hi q := by
    intro h q hq
    induction q with
    | h x y =>
      rw [hpol h x y hq]
      refine ⟨G.lo_le _ _ _, (G.le_hi _ _ _).trans ?_⟩
      exact mul_le_mul_of_nonneg_right hθ (G.lo_pos _ _).le
  have hst : ∀ h v q, (∃ x ∈ h, x ∈ q) → pol (h ++ [v]) q = pol h q := by
    intro h v q hq
    induction q with
    | h x y =>
      by_cases hadj : K.G.Adj x y
      · rw [hpol _ x y hadj, hpol _ x y hadj, List.map_append]
        refine G.stable _ _ _ _ hadj ?_
        obtain ⟨z, hz, hzq⟩ := hq
        rcases Sym2.mem_iff.1 hzq with rfl | rfl
        · exact Or.inl (List.mem_map_of_mem hz)
        · exact Or.inr (List.mem_map_of_mem hz)
      · have : ¬ s(x, y) ∈ K.G.edgeSet := hadj
        simp only [pol, this, ite_false]
  obtain ⟨h, ⟨d1, d2⟩, d3, d4, d5⟩ := adaptive_instance A K pol hmem hst hsol
  -- the walk as one excursion
  have hE1 : Valid G.Adj G.port [h.map e.symm] := by
    intro E hE
    obtain rfl := List.mem_singleton.1 hE
    refine ⟨?_, ?_, ⟨false, ?_⟩, true, ?_⟩
    · intro hn
      have : h = [] := by simpa using hn
      rw [this] at d3; simp at d3
    · rw [List.isChain_map]; exact d4
    · rw [List.head?_map, d3]; simp [K]
    · rw [List.getLast?_map]
      cases hl : h.getLast? with
      | none =>
        have : h = [] := by simpa using hl
        rw [this] at d3; simp at d3
      | some z =>
        rw [List.getLastD_eq_getLast?, hl] at d1
        have d1 : z = e (G.port true) := d1
        simp [d1]
  have hE2 : ∀ v, v ∈ [h.map e.symm].flatten := by
    intro v
    rw [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact List.mem_map.2 ⟨e v, d2 (e v), by simp⟩
  have hflat : [h.map e.symm].flatten = h.map e.symm := by simp
  have hcost : ∀ l : List (Fin K.n), l.IsChain K.G.Adj →
      walkWeight (pol h) l = stepSum (G.W (h.map e.symm)) (l.map e.symm) := by
    intro l hl
    rw [← stepSum_eq_walkWeight, stepSum_map]
    exact stepSum_congr l (fun x y hs => hpol h x y (hs.rel hl))
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := hpay _ hE1 hE2
  rw [hflat, esum_cons, esum_nil, add_zero] at p5
  have haway : away [h.map e.symm] = 1 := by
    obtain ⟨-, -, -, -⟩ := hE1 _ (List.mem_singleton.2 rfl)
    have q1 : (h.map e.symm).head? = some (G.port false) := by rw [List.head?_map, d3]; simp [K]
    have q2 : (h.map e.symm).getLast? = some (G.port true) := by
      cases hl : h.getLast? with
      | none =>
        have : h = [] := by simpa using hl
        rw [this] at d3; simp at d3
      | some z =>
        rw [List.getLastD_eq_getLast?, hl] at d1
        have d1 : z = e (G.port true) := d1
        simp [hl, d1]
    have q3 : G.port true ≠ G.port false := fun h => G.port_ne h.symm
    unfold away
    rw [hflat, List.map_singleton, List.sum_singleton, miss, q1, q2]
    simp [q3]
  rw [haway, Nat.cast_one, mul_one] at p5
  have hopos : 0 < opt ⟨K, pol h, hmem h⟩ := by
    have : Nonempty (Fin K.n) := ⟨K.s⟩
    obtain ⟨⟨u, v⟩, hmin⟩ := Finite.exists_min
      (fun q : Fin K.n × Fin K.n => lo s(q.1, q.2))
    refine (hlopos s(u, v)).trans_le (le_csInf ⟨_, K.tour, K.tour_spec, rfl⟩ ?_)
    rintro _ ⟨Q, ⟨q1, q2, q3, -⟩, rfl⟩
    match Q, q1, q2, q3 with
    | [], q1, _, _ => simp at q1
    | [x], q1, q2, _ =>
      simp at q1 q2
      exact absurd (q1.symm.trans q2) K.s_ne_t
    | x :: y :: l, _, _, q3 =>
      have q4 := List.isChain_cons_cons.1 q3
      have r1 : lo s(x, y) ≤ pol h s(x, y) := (hmem h _ q4.1).1
      have r2 : 0 ≤ walkWeight (pol h) (y :: l) := by
        rw [hcost _ q4.2]
        exact stepSum_nonneg (fun x y => (G.lo_pos x y).le.trans (G.lo_le _ x y)) _
      have r3 := hmin (x, y)
      show lo s(u, v) ≤ pol h s(x, y) + walkWeight (pol h) (y :: l)
      simp only at r3
      linarith
  have hople : opt ⟨K, pol h, hmem h⟩ ≤ stepSum (G.W (h.map e.symm)) P := by
    have hP := hmapChain P p3
    have htour : IsTour K (P.map e) := by
      refine ⟨?_, ?_, hP, ?_⟩
      · rw [List.head?_map, p1]; rfl
      · rw [List.getLast?_map, p2]; rfl
      · intro v
        have hv : e (e.symm v) = v := by simp
        exact hv ▸ List.mem_map_of_mem (f := e) (p4 (e.symm v))
    refine (csInf_le ⟨0, ?_⟩ ⟨P.map e, htour, rfl⟩ :
      opt ⟨K, pol h, hmem h⟩ ≤ walkWeight (pol h) (P.map e)).trans ?_
    · rintro _ ⟨Q, ⟨-, -, q3, -⟩, rfl⟩
      show 0 ≤ walkWeight (pol h) Q
      rw [hcost Q q3]
      exact stepSum_nonneg (fun x y => (G.lo_pos x y).le.trans (G.lo_le _ x y)) _
    · rw [hcost _ hP]
      simp [Function.comp_def]
  refine ⟨⟨K, pol h, hmem h⟩, hvar, ?_⟩
  unfold ratio
  rw [le_div_iff₀ hopos, d5, hcost h d4]
  have := mul_le_mul_of_nonneg_left hople hR
  linarith

/-- **Growth**: if `c + κ ω > 0` with `κ = (1 + σ - R) σ / (2 σ - 1)`, enough levels with long enough chains give a cell
with `c ≥ 0`. -/
theorem grow {σ R c ω : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ < 1) (hR : 0 ≤ R) (hω : 0 < ω) (X : Cell σ R c ω)
    (hΦ : 0 < c + (1 + σ - R) * σ / (2 * σ - 1) * ω) : ∃ c' ω' : ℝ, 0 ≤ c' ∧ Nonempty (Cell σ R c' ω') := by
  have h0 : 0 < σ := by linarith
  have h2 : 0 < 2 * σ - 1 := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (1 + σ - R) * σ / (2 * σ - 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (1 - σ) / σ := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; exact div_pos (by linarith) h0
  have hg2 : 1 - g = (2 * σ - 1) / σ := by rw [hg]; field_simp; ring
  have hg1 : 0 < 1 - g := by rw [hg2]; positivity
  have hκg : κ * (1 - g) = 1 + σ - R := by
    rw [hκ, hg2, div_mul_div_comm, div_eq_iff (mul_pos h2 h0).ne']; ring
  rw [← hκ] at hΦ
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = c + κ * ω := ⟨_, rfl⟩
  rw [← hφ] at hΦ
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * (R * ω / (1 - g)) / φ)
  have hE0 : 0 ≤ R * ω / (1 - g) := by positivity
  have hK0 : (0 : ℝ) < K := lt_of_le_of_lt (by positivity) hK
  obtain ⟨E, hE⟩ : ∃ E, E = R * ω / (1 - g) / K := ⟨_, rfl⟩
  have hE1 : E ≤ φ / 2 := by
    rw [hE, div_le_iff₀ hK0]
    rw [div_lt_iff₀ hΦ] at hK
    linarith
  have hE2 : E * (1 - g) * K = R * ω := by rw [hE]; field_simp
  have key : ∀ n : ℕ, ∃ d : ℝ, Nonempty (Cell σ R d ((K * g) ^ n * ω)) ∧
      K ^ n * (φ - E * (1 - g ^ n)) ≤ d + κ * ((K * g) ^ n * ω) := by
    intro n
    induction n with
    | zero => exact ⟨c, by simpa using ⟨X⟩, by simp [hφ]⟩
    | succ n ih =>
      obtain ⟨d, ⟨Y⟩, hd⟩ := ih
      have hω' : 0 < (K * g) ^ n * ω := by positivity
      have Z := chain_cell h0 hσ1.le hω' hR Y K
      have e1 : K * ((1 - σ) / σ) * ((K * g) ^ n * ω) = (K * g) ^ (n + 1) * ω := by rw [← hg]; ring
      rw [e1] at Z
      refine ⟨_, Z, ?_⟩
      have e2 : K * (d + (1 + σ) * ((K * g) ^ n * ω)) - R * ((K + 1) * ((K * g) ^ n * ω)) + κ * ((K * g) ^ (n + 1) * ω) =
          K * (d + κ * ((K * g) ^ n * ω)) - R * ((K * g) ^ n * ω) := by
        linear_combination (-(K * ((K * g) ^ n * ω))) * hκg
      have e3 : (K : ℝ) ^ (n + 1) * (φ - E * (1 - g ^ (n + 1))) =
          K * (K ^ n * (φ - E * (1 - g ^ n))) - R * ((K * g) ^ n * ω) := by
        rw [mul_pow]
        linear_combination (-(K ^ n * g ^ n)) * hE2
      rw [e2, e3]
      have := mul_le_mul_of_nonneg_left hd hK0.le
      linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < φ / 2 / (|κ| * ω + 1) by positivity) (show g < 1 by linarith)
  obtain ⟨d, hY, hd⟩ := key n
  refine ⟨d, _, ?_, hY⟩
  rw [lt_div_iff₀ (by positivity)] at hn
  have hgn : 0 < g ^ n := by positivity
  have hKn : (0 : ℝ) < K ^ n := by positivity
  have t1 : κ * (g ^ n * ω) ≤ φ / 2 := by
    have : κ * (g ^ n * ω) ≤ |κ| * (g ^ n * ω) := mul_le_mul_of_nonneg_right (le_abs_self κ) (by positivity)
    nlinarith
  have t2 : E * (1 - g ^ n) ≤ φ / 2 := by
    have : 0 ≤ E := by rw [hE]; positivity
    nlinarith
  have t3 : 0 ≤ (K : ℝ) ^ n * (φ - E * (1 - g ^ n) - κ * (g ^ n * ω)) := mul_nonneg hKn.le (by linarith)
  have t4 : κ * ((K * g) ^ n * ω) = K ^ n * (κ * (g ^ n * ω)) := by rw [mul_pow]; ring
  rw [t4] at hd
  linarith

/-- **A cell gives a lower bound for all algorithms.**  If `c + (1 + σ - R) σ / (2 σ - 1) · ω > 0`, then for every
`θ ≥ 1 + σ` every algorithm that explores all instances has ratio at least `R` on an instance with `ϑ = θ`. -/
theorem ratio_ge_of_cell {σ R c ω : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ < 1) (hR : 0 ≤ R) (hω : 0 < ω) (X : Cell σ R c ω)
    (hΦ : 0 < c + (1 + σ - R) * σ / (2 * σ - 1) * ω) (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ)
    (hθ : 1 + σ ≤ θ) : ∃ I : Instance, I.known.vartheta = θ ∧ R ≤ ratio A I := by
  obtain ⟨c', ω', hc, ⟨Y⟩⟩ := grow hσ hσ1 hR hω X hΦ
  exact cell_instance A hsol (by linarith) hθ hR hc Y

/-! ## A game with a head start -/

section game

variable {C : Compact}

/-- `Compact.check` with a head start: the robot has already paid `a` when it starts at the node `0`. -/
def checkFrom (C : Compact) (P Q a : ℕ) : Bool :=
  EstimatesMiddle.force (EstimatesMiddle.pack C.lo) fun L => EstimatesMiddle.force (EstimatesMiddle.pack C.hi) fun H =>
  EstimatesMiddle.force (Nat.div (Nat.sub (Nat.pow 4294967296 C.n) 1) 4294967295) fun J =>
  EstimatesMiddle.force (Nat.mul 2147483648 J) fun K =>
  ((List.range C.n).all fun x => (List.range C.n).all fun y =>
    Nat.beq (EstimatesMiddle.get L (Nat.add (Nat.mul x C.n) y)) (C.low x y) &&
    Nat.beq (EstimatesMiddle.get H (Nat.add (Nat.mul x C.n) y)) (C.high x y)) &&
  EstimatesMiddle.force (Compact.rnk (List.range C.n) 0 C.s) fun r =>
  EstimatesMiddle.force (C.mask (EstimatesMiddle.rem C.s (List.range C.n)).length r) fun m =>
  EstimatesMiddle.force (Compact.start J C.s) fun d =>
  C.scan ⟨L, H, J, K⟩ P Q C.n [⟨C.s, m, d⟩] (EstimatesMiddle.rem C.s (List.range C.n)) r a

/-- **Soundness of the check with a head start.** -/
theorem wins_of_check {p q P Q a : ℕ} (hV : C.Valid p q) (hs : C.s.val = 0) (ha : a < 4294967296)
    (hc : checkFrom C P Q a = true) : ∃ g₀, Compact.Wins C P Q [C.s.val] g₀ ∧ g₀ C.s = a := by
  unfold checkFrom at hc
  simp only [EstimatesMiddle.force_eq] at hc
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hc
  have hP : Compact.Packed C ⟨EstimatesMiddle.pack C.lo, EstimatesMiddle.pack C.hi,
      Nat.div (Nat.sub (Nat.pow 4294967296 C.n) 1) 4294967295, Nat.mul 2147483648
        (Nat.div (Nat.sub (Nat.pow 4294967296 C.n) 1) 4294967295)⟩ := by
    intro x hx y hy
    have h3 := List.all_eq_true.1 (List.all_eq_true.1 h1 x (List.mem_range.2 hx)) y (List.mem_range.2 hy)
    obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.1 h3
    exact ⟨Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5⟩
  have hw := Compact.wins_of_scan (P := P) (Q := Q) hV hP C.n _ _ _ _ ?_ ?_ ?_ ?_ ?_ h2
  · refine ⟨_, hw, ?_⟩
    rw [hs]
    exact Nat.mod_eq_of_lt ha
  · refine ⟨fun y hy hys _ => Compact.ew_eq hP _ C.s _ _ y C.s.isLt hy ?_, trivial⟩
    have := Compact.hit_new (C := C) C.s y [] (List.range C.n) 0 (by simp) (by simp)
    simpa [Compact.ps, Compact.after] using this.symm
  · simp [Compact.ps]
  · simp [Compact.ps]
  · intro x; rw [EstimatesMiddle.mem_rem, List.mem_range]; simp [Compact.ps]
  · simp [Compact.ps, Compact.after]

/-- **Invariant** (`Compact.wins_walk` with a head start `a`): after every walk some table `g` that still wins bounds the
paid weight at the robot's node from below. -/
theorem walk_from {p q P Q a : ℕ} {g₀ : ℕ → ℕ} (hV : C.Valid p q)
    (hc : Compact.Wins C P Q [C.s.val] g₀) (h0 : g₀ C.s = a) (h : List (Fin C.n)) :
    h.head? = some C.s → h.IsChain (· ≠ ·) →
    ∃ g, Compact.Wins C P Q (Game.ord h) g ∧ ∃ u, h.getLast? = some u ∧
      ((g u.val : ℕ) : ℝ) ≤ walkWeight (Compact.pol hV h) h + a := by
  induction h using List.reverseRecOn with
  | nil => intro h; simp at h
  | append_singleton h v ih =>
    intro hs hch
    rcases List.eq_nil_or_concat h with rfl | ⟨h', z, hz⟩
    · obtain rfl : v = C.s := by simpa using hs
      refine ⟨g₀, by simpa [Game.ord, Game.push] using hc, C.s, by simp, ?_⟩
      rw [h0]; simp [walkWeight]
    · have hne : h ≠ [] := by rw [hz]; simp
      have hs' : h.head? = some C.s := by
        rw [List.head?_append_of_ne_nil _ hne] at hs; exact hs
      rw [List.isChain_append] at hch
      obtain ⟨g, hf, u, hu, hg⟩ := ih hs' hch.1
      have huv : u ≠ v := hch.2.2 u (by simp [hu]) v (by simp)
      have huh : u ∈ h := List.mem_of_getLast? hu
      have huo : u.val ∈ Game.ord h := (Game.mem_ord _ _).2 huh
      have hw : walkWeight (Compact.pol hV (h ++ [v])) (h ++ [v]) =
          walkWeight (Compact.pol hV h) h + (C.wt (Game.ord h) u v : ℝ) := by
        rw [Game.walkWeight_concat _ v h u hu, Compact.pol_stable hV h v _ ⟨u, huh, by simp⟩, Compact.pol_mk]
        congr 1
        exact Game.walkWeight_congr h fun e he => Compact.pol_stable hV h v e he
      by_cases hv : v.val ∈ Game.ord h
      · refine ⟨g, ?_, v, by simp, ?_⟩
        · rw [Game.ord_append, Game.push, ite_eq_left hv]; exact hf
        · have h4 := hf.closed _ huo _ hv fun h => huv (Fin.ext h)
          have h5 : ((g v.val : ℕ) : ℝ) ≤ (g u.val : ℕ) + (C.wt (Game.ord h) u v : ℕ) := by
            exact_mod_cast h4
          rw [hw]; linarith
      · cases hf with
        | leaf _ hall => exact absurd (hall v.val v.isLt) hv
        | node _ _ g' h1 h2 =>
          refine ⟨g' v, ?_, v, by simp, ?_⟩
          · rw [Game.ord_append, Game.push, ite_eq_right hv]; exact h2 _ v.isLt hv
          · have h5 : ((g' v.val v.val : ℕ) : ℝ) ≤
                (g u.val : ℕ) + (C.wt (Game.ord h) u v : ℕ) := by
              exact_mod_cast h1 _ v.isLt hv _ huo
            rw [hw]; linarith

/-- The same walk without staying steps: same ends, same order of first visits, same weight. -/
theorem collapse (h : List (Fin C.n)) : h ≠ [] → ∃ h' : List (Fin C.n), h'.head? = h.head? ∧ h'.getLast? = h.getLast? ∧
    h'.IsChain (· ≠ ·) ∧ Game.ord h' = Game.ord h ∧
      ∀ f : Fin C.n → Fin C.n → ℝ, (∀ x, f x x = 0) → stepSum f h' = stepSum f h := by
  induction h using List.reverseRecOn with
  | nil => intro h; exact absurd rfl h
  | append_singleton h v ih =>
    intro _
    rcases List.eq_nil_or_concat h with rfl | ⟨h₁, u, hu⟩
    · exact ⟨[v], rfl, rfl, by simp, rfl, fun _ _ => rfl⟩
    · have hne : h ≠ [] := by rw [hu]; simp
      have hl : h.getLast? = some u := by rw [hu]; simp
      obtain ⟨h', a1, a2, a3, a4, a5⟩ := ih hne
      have hne' : h' ≠ [] := by rintro rfl; rw [hl] at a2; simp at a2
      have hst : ∀ f : Fin C.n → Fin C.n → ℝ, stepSum f (h ++ [v]) = stepSum f h + f u v := fun f => by
        rw [stepSum_append f (y := v) (B := [v]) rfl h hl]; simp [stepSum]
      by_cases huv : u = v
      · subst huv
        refine ⟨h', ?_, by rw [a2, hl]; simp, a3, ?_, fun f hf => ?_⟩
        · rw [a1, List.head?_append_of_ne_nil _ hne]
        · rw [a4, Game.ord_append, Game.push, ite_eq_left ((Game.mem_ord _ _).2 (List.mem_of_getLast? hl))]
        · rw [a5 f hf, hst, hf, add_zero]
      · refine ⟨h' ++ [v], ?_, by simp, ?_, ?_, fun f hf => ?_⟩
        · rw [List.head?_append_of_ne_nil _ hne', List.head?_append_of_ne_nil _ hne, a1]
        · rw [List.isChain_append]
          refine ⟨a3, by simp, fun x hx y hy => ?_⟩
          rw [a2, hl] at hx
          simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
          subst hx; subst hy; exact huv
        · rw [Game.ord_append, Game.ord_append, a4]
        · rw [stepSum_append f (y := v) (B := [v]) rfl h' (a2.trans hl), hst, a5 f hf]; simp [stepSum]

/-- **What a won game says about a walk**, staying steps allowed: a walk from `s` to `t` through all nodes pays, with the
head start, `P / Q` times the weight of one of the listed offline walks. -/
theorem walk_pays {p q P Q a : ℕ} {g₀ : ℕ → ℕ} (hV : C.Valid p q) (hc : Compact.Wins C P Q [C.s.val] g₀)
    (h0 : g₀ C.s = a) (h : List (Fin C.n)) (h1 : h.head? = some C.s) (h2 : h.getLast? = some C.t) (h3 : ∀ v, v ∈ h) :
    ∃ T ∈ C.tours, (P : ℝ) * stepSum (fun x y : Fin C.n => (C.wt (Game.ord h) x y : ℝ)) T ≤
      Q * (stepSum (fun x y : Fin C.n => if x = y then 0 else (C.wt (Game.ord h) x y : ℝ)) h + a) := by
  obtain ⟨h', a1, a2, a3, a4, a5⟩ := collapse h (by rintro rfl; simp at h1)
  obtain ⟨g, hf, u, hu, hg⟩ := walk_from hV hc h0 h' (a1.trans h1) a3
  obtain rfl : u = C.t := by rw [a2, h2] at hu; exact (Option.some.inj hu).symm
  have e1 : ∀ l : List (Fin C.n), walkWeight (Compact.pol hV h') l =
      stepSum (fun x y : Fin C.n => (C.wt (Game.ord h) x y : ℝ)) l := fun l => by
    rw [← stepSum_eq_walkWeight]
    exact stepSum_congr l (fun x y _ => by rw [Compact.pol_mk, a4])
  have e2 : stepSum (fun x y : Fin C.n => (C.wt (Game.ord h) x y : ℝ)) h' =
      stepSum (fun x y : Fin C.n => if x = y then 0 else (C.wt (Game.ord h) x y : ℝ)) h := by
    rw [← a5 _ (fun x => by simp)]
    exact stepSum_congr h' (fun x y hs => (ite_eq_right (hs.rel a3)).symm)
  rw [e1, e2] at hg
  cases hf with
  | leaf _ _ T hT hle =>
    refine ⟨T, hT, ?_⟩
    rw [← e1, Compact.cost_eq, a4]
    rw [a4] at hle
    have hle' : (P : ℝ) * Compact.cost (C.wt (Game.ord h)) (T.map Fin.val) ≤ Q * (g C.t.val : ℕ) := by exact_mod_cast hle
    exact hle'.trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _))
  | node _ hex =>
    obtain ⟨x, hx, hxo⟩ := hex
    rw [a4] at hxo
    exact absurd ((Game.mem_ord ⟨x, hx⟩ h).2 (h3 ⟨x, hx⟩)) hxo

end game

/-- **Excursions joined to one closed walk.**  A move between the two ports costs at most `J`, so the joined walk, closed at
its first port `x₀`, costs at most `J` more for each end of an excursion that is not at `x₀`. -/
theorem join_excursions {V : Type} {Adj : V → V → Prop} {port : Bool → V} {f : V → V → ℝ} {J : ℝ} (hJ : 0 ≤ J)
    (hf : ∀ x, f x x = 0) (hp : ∀ a b, f (port a) (port b) ≤ J) (b₀ : Bool) : ∀ (Es : List (List V)) (b : Bool),
    Valid Adj port Es → stepSum f (port b :: (Es.flatten ++ [port b₀])) ≤
      esum f Es + J * ((Es.map (miss (some (port b₀)))).sum : ℕ) + (open Classical in if port b = port b₀ then 0 else J)
  | [], b, _ => by
    classical
    have h1 : stepSum f [port b, port b₀] = f (port b) (port b₀) := by simp [stepSum]
    simp only [List.flatten_nil, List.nil_append, h1, esum_nil, List.map_nil, List.sum_nil, Nat.cast_zero, mul_zero, zero_add]
    split_ifs with h
    · rw [h, hf]
    · exact hp _ _
  | E :: Es, b, hV => by
    classical
    obtain ⟨hne, -, ⟨a, ha⟩, a', ha'⟩ := hV E (by simp)
    have ih := join_excursions hJ hf hp b₀ Es a' (fun F hF => hV F (by simp [hF]))
    obtain ⟨r, hr⟩ : ∃ r, (Es.flatten ++ [port b₀]).head? = some r := by
      cases h : Es.flatten ++ [port b₀] with
      | nil => simp at h
      | cons r l => exact ⟨r, rfl⟩
    have h1 : stepSum f (E ++ (Es.flatten ++ [port b₀])) = stepSum f E + stepSum f (port a' :: (Es.flatten ++ [port b₀])) := by
      rw [stepSum_append f hr E ha']
      congr 1
      rcases h : Es.flatten ++ [port b₀] with _ | ⟨r', l⟩
      · simp at h
      · rw [h] at hr; simp only [List.head?_cons, Option.some.injEq] at hr; subst hr; rfl
    have h2 : stepSum f (port b :: (E ++ (Es.flatten ++ [port b₀]))) =
        f (port b) (port a) + stepSum f (E ++ (Es.flatten ++ [port b₀])) := by
      cases E with
      | nil => exact absurd rfl hne
      | cons e E => simp only [List.head?_cons, Option.some.injEq] at ha; subst ha; rfl
    have h3 : f (port b) (port a) ≤ (if port b = port b₀ then 0 else J) + if port a = port b₀ then 0 else J := by
      have := hp b a
      split_ifs with q1 q2 q2
      · rw [q1, q2, hf]; simp
      all_goals linarith
    have h4 : J * (miss (some (port b₀)) E : ℕ) = (if port a = port b₀ then 0 else J) + if port a' = port b₀ then 0 else J := by
      unfold miss
      rw [ha, ha']
      simp only [Option.some.injEq]
      split_ifs <;> push_cast <;> ring
    rw [List.flatten_cons, List.append_assoc, h2, h1, esum_cons, List.map_cons, List.sum_cons, Nat.cast_add, mul_add, h4]
    linarith

/-! ## The cell with a hidden exit -/

/-- The offline walks used in the cell, from its first port `0` to its second port `5`. -/
def walks : List (List (Fin 6)) := [[0, 3, 1, 4, 2, 3, 5], [0, 3, 1, 2, 4, 5], [0, 3, 2, 4, 1, 5], [0, 3, 1, 4, 2, 5],
  [0, 3, 1, 3, 2, 4, 5]]

/-- **The cell with a hidden exit, as a game on seven nodes** at `θ = 17/10`.  The nodes `0` and `5` are the ports of the
cell, `1, …, 4` its inner nodes; node `6` stands next to port `0` and only serves to say that the robot returns there. -/
def exitGame : Compact where
  n := 7
  s := 0
  t := 6
  lo := [0, 10000, 10000, 6140, 6140, 9750, 10,
    10000, 0, 520, 435, 435, 10000, 200000,
    10000, 520, 0, 435, 435, 10000, 200000,
    6140, 435, 435, 0, 730, 6140, 200000,
    6140, 435, 435, 730, 0, 6140, 200000,
    9750, 10000, 10000, 6140, 6140, 0, 16580,
    10, 200000, 200000, 200000, 200000, 16580, 0]
  hi := [0, 17000, 17000, 10438, 10438, 16570, 10,
    17000, 0, 884, 435, 435, 17000, 200000,
    17000, 884, 0, 435, 435, 17000, 200000,
    10438, 435, 435, 0, 1241, 10438, 200000,
    10438, 435, 435, 1241, 0, 10438, 200000,
    16570, 17000, 17000, 10438, 10438, 0, 16580,
    10, 200000, 200000, 200000, 200000, 16580, 0]
  tab := []
  tours := walks.map fun P => P.map Fin.castSucc ++ [6]
  off := [0, 517, 157, 37, 7, 1, 0, 0]
  msk := EstimatesMiddle.digits [0x10000002000000208101440c10200000000000060040800064008200308100000610200000a206081034,
    0x100001400810000000000088100004800000880018408000000000001000000200000020810184080000000,
    0x810064008218408001840800000000000000000000000000000000004000c008100000000000881000100000,
    0x8000000000000000000010000000000000000000010408000000000000000000000000c00,
    0x1000000000000000000001040800000000000000000000004000040000208100000000,
    0x100000000000012000010100000000000022000010000000400004000020810000000000000000000000080,
    0x8000000000000000000000000022040400002000000000000000000000000004408000000000000001,
    0x2204020000100000000000000000000000000440800000000000000000800000000000000,
    0x0,
    0x22040200001000000000022040090000880000000040000400002081000000040000410002081000000000,
    0x4000000,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x104000000000000000000000000000000,
    0x10000009000400000440010000000000000000]
  pick := EstimatesMiddle.digits [0x10001000000010001000000000000000000000000000000000000000000010001,
    0x0,
    0x0,
    0x0,
    0x0,
    0x400010000000200020000000100020000000000000000000000000000000000000000,
    0x10002000000020002000000030001000000000000000000040001000000030003000000010002,
    0x1000100000001000100000001000100000000,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x10100000000000000000000000000000000000000000000000000000000,
    0x101030301020101020201020000000000000000000000000000000000000000000000000000000000000000,
    0x10101010101010202020301]

/-- The game is valid for the interval ratio `17/10`. -/
theorem exitGame_valid : exitGame.Valid 17 10 := by decide +kernel

/-- The adversary wins the game: ratio `1507/1000` with the head start `16390`. -/
theorem exitGame_check : checkFrom exitGame 1507 1000 16390 = true := by decide +kernel

/-- The ports of the cell. -/
def door : Bool → Fin 6
  | false => 0
  | true => 5

/-- The cell exchanges its ports. -/
def turn : Fin 6 → Fin 6
  | 0 => 5
  | 5 => 0
  | x => x

/-- The node of the game for a node of the cell, when the robot enters at the port `door b`. -/
def node (b : Bool) (x : Fin 6) : Fin exitGame.n := Fin.castSucc (if b then turn x else x)

/-- A node of the cell as a node of the game. -/
def inner : Fin 6 → Fin exitGame.n := Fin.castSucc

/-- The robot enters at the node `s` of the game. -/
theorem node_door (b : Bool) : node b (door b) = exitGame.s := by cases b <;> rfl

/-- Different nodes of the cell are different nodes of the game. -/
theorem node_inj (b : Bool) : ∀ x y, node b x = node b y → x = y := by cases b <;> decide

/-- The node `t` of the game is not in the cell. -/
theorem node_t (b : Bool) : ∀ x, node b x ≠ exitGame.t := by cases b <;> decide

/-- All other nodes of the game are in the cell. -/
theorem node_surj (b : Bool) : ∀ v, v ≠ exitGame.t → ∃ x, node b x = v := by cases b <;> decide

/-- The cheap weights of the cell. -/
def cheap (x y : Fin 6) : ℕ := if x = y then 1 else exitGame.low x.val y.val

/-- The dear weights of the cell. -/
def top (x y : Fin 6) : ℕ := if x = y then 1 else exitGame.high x.val y.val

/-- The exchange of the ports keeps the announced intervals. -/
theorem node_low (b : Bool) : ∀ x y : Fin 6, x ≠ y → exitGame.low (node b x) (node b y) = cheap x y ∧
    exitGame.high (node b x) (node b y) = top x y := by cases b <;> decide +kernel

/-- The intervals of the cell are symmetric, positive and of ratio at most `17/10`. -/
theorem cheap_facts : ∀ x y : Fin 6, cheap x y = cheap y x ∧ 0 < cheap x y ∧ cheap x y ≤ top x y ∧
    10 * top x y ≤ 17 * cheap x y := by decide +kernel

/-- A move from port to port costs at most `16570`. -/
theorem top_door : ∀ a b : Bool, top (door a) (door b) ≤ 16570 := by decide +kernel

/-- The offline walks go from port `0` to port `5` through the whole cell. -/
theorem walks_spec : ∀ P ∈ walks, P.head? = some 0 ∧ P.getLast? = some 5 ∧ P.IsChain (· ≠ ·) ∧ ∀ v, v ∈ P := by
  decide +kernel

/-- The two edges from the ports to the node `t` of the game. -/
theorem exit_low : exitGame.low 5 6 = 16580 ∧ exitGame.high 0 6 = 10 := by decide +kernel

/-- A weight of the game lies between its cheap and its dear value. -/
theorem wt_between (C : Compact) (o : List ℕ) (x y : ℕ) (h : C.low x y ≤ C.high x y) :
    C.low x y ≤ C.wt o x y ∧ C.wt o x y ≤ C.high x y := by
  unfold Compact.wt
  cases C.hit (List.range C.n) 0 o x y
  · exact ⟨le_rfl, h⟩
  · exact ⟨h, le_rfl⟩

/-- The port at which the walk `h` in the cell starts. -/
def side (h : List (Fin 6)) : Bool := decide (h.head? = some 5)

/-- **The adversary in the cell**: the answers of the game, for the port at which the robot enters. -/
def exitW (h : List (Fin 6)) (x y : Fin 6) : ℕ :=
  if x = y then 1 else exitGame.wt (Game.ord (h.map (node (side h)))) (node (side h) x) (node (side h) y)

/-- The adversary stays in the announced intervals. -/
theorem exitW_between (h : List (Fin 6)) (x y : Fin 6) : cheap x y ≤ exitW h x y ∧ exitW h x y ≤ top x y := by
  unfold exitW
  by_cases hxy : x = y
  · simp [hxy, cheap, top]
  · rw [ite_eq_right hxy]
    obtain ⟨h1, h2⟩ := node_low (side h) x y hxy
    have h3 := (cheap_facts x y).2.2.1
    rw [← h1, ← h2] at h3 ⊢
    exact wt_between _ _ _ _ h3

/-- The weights in the cell are symmetric. -/
theorem exitW_symm (h : List (Fin 6)) (x y : Fin 6) : exitW h x y = exitW h y x := by
  unfold exitW
  by_cases hxy : x = y
  · simp [hxy]
  · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy)]
    exact Compact.wt_symm exitGame_valid _ _ _

/-- Revealed weights do not change. -/
theorem exitW_stable (h : List (Fin 6)) (v x y : Fin 6) (hm : x ∈ h ∨ y ∈ h) : exitW (h ++ [v]) x y = exitW h x y := by
  have hne : h ≠ [] := by rintro rfl; simp at hm
  have hs : side (h ++ [v]) = side h := by unfold side; rw [List.head?_append_of_ne_nil _ hne]
  unfold exitW
  rw [hs]
  by_cases hxy : x = y
  · simp [hxy]
  · rw [ite_eq_right hxy, ite_eq_right hxy, List.map_append, List.map_singleton, Game.ord_append, Game.push]
    split_ifs
    · rfl
    · refine Compact.wt_append _ _ _ _ ?_
      rcases hm with hm | hm
      · exact Or.inl ((Game.mem_ord _ _).2 (List.mem_map_of_mem hm))
      · exact Or.inr ((Game.mem_ord _ _).2 (List.mem_map_of_mem hm))

/-- The port `door b` first. -/
theorem side_eq {h : List (Fin 6)} {b : Bool} (hb : h.head? = some (door b)) : side h = b := by
  unfold side; rw [hb]; cases b <;> decide

/-- **What the robot pays in the cell**: a closed walk from the port `door b` through the whole cell, staying steps allowed,
pays with the head start `1507 / 1000` times a walk between the ports. -/
theorem closed_pays {F : List (Fin 6)} {b : Bool} (hb : F.head? = some (door b)) (hC : ∀ v, v ∈ F) :
    ∃ P : List (Fin 6), P.head? = some 0 ∧ P.getLast? = some 5 ∧ P.IsChain (· ≠ ·) ∧ (∀ v, v ∈ P) ∧
      (1507 : ℝ) * (stepSum (fun x y => (exitW F x y : ℝ)) P + 16580) ≤
        1000 * (stepSum (fun x y => if x = y then 0 else (exitW F x y : ℝ)) (door b :: (F ++ [door b])) + 10 + 16390) := by
  obtain ⟨g₀, hw, h0⟩ := wins_of_check exitGame_valid rfl (by norm_num) exitGame_check
  have hsd := side_eq hb
  obtain ⟨L, hL⟩ : ∃ L, L = (door b :: (F ++ [door b])).map (node b) := ⟨_, rfl⟩
  have hLh : L.head? = some exitGame.s := by rw [hL, List.map_cons, node_door]; rfl
  have hLl : L.getLast? = some exitGame.s := by
    rw [hL, List.getLast?_map, ← List.cons_append, List.getLast?_append]; simp [node_door]
  have hordL : Game.ord L = Game.ord (F.map (node b)) := by
    obtain ⟨F', rfl⟩ : ∃ F', F = door b :: F' := by
      cases F with
      | nil => simp at hb
      | cons a F' => simp only [List.head?_cons, Option.some.injEq] at hb; exact ⟨F', by rw [hb]⟩
    rw [hL, ← List.cons_append, List.map_append, List.map_singleton, Game.ord_append, Game.push, ite_eq_left]
    · simp [Game.ord, Game.push]
    · exact (Game.mem_ord _ _).2 (by simp)
  have hLn : exitGame.t.val ∉ Game.ord L := by
    rw [Game.mem_ord, hL]
    intro h
    obtain ⟨x, -, hx⟩ := List.mem_map.1 h
    exact node_t b x hx
  have hwt : ∀ x y : Fin 6, x ≠ y → (exitGame.wt (Game.ord (L ++ [exitGame.t])) (node b x) (node b y)) = exitW F x y := by
    intro x y hxy
    unfold exitW
    rw [ite_eq_right hxy, hsd, Game.ord_append, Game.push, ite_eq_right hLn, hordL]
    exact Compact.wt_append _ _ _ _ (Or.inl ((Game.mem_ord _ _).2 (List.mem_map_of_mem (hC x))))
  obtain ⟨T, hT, hle⟩ := walk_pays exitGame_valid hw h0 (L ++ [exitGame.t])
    (by rw [List.head?_append, hLh]; rfl) (by simp) (fun v => by
      by_cases hv : v = exitGame.t
      · simp [hv]
      · obtain ⟨x, rfl⟩ := node_surj b v hv
        exact List.mem_append_left _ (by rw [hL]; exact List.mem_map_of_mem (by simp [hC x])))
  -- the robot's walk
  have hcost : stepSum (fun x y : Fin exitGame.n => if x = y then 0 else (exitGame.wt (Game.ord (L ++ [exitGame.t])) x y : ℝ))
      (L ++ [exitGame.t]) ≤ stepSum (fun x y => if x = y then 0 else (exitW F x y : ℝ)) (door b :: (F ++ [door b])) + 10 := by
    rw [stepSum_append _ (y := exitGame.t) (B := [exitGame.t]) rfl L hLl]
    refine add_le_add (le_of_eq ?_) ?_
    · conv_lhs => rw [hL, stepSum_map]
      rw [← hL]
      refine stepSum_congr _ (fun x y _ => ?_)
      by_cases hxy : x = y
      · simp [hxy]
      · rw [ite_eq_right hxy, ite_eq_right (fun h => hxy (node_inj b _ _ h)), hwt x y hxy]
    · have h1 := (wt_between exitGame (Game.ord (L ++ [exitGame.t])) 0 6 (by decide +kernel)).2
      rw [exit_low.2] at h1
      have h2 : ((exitGame.wt (Game.ord (L ++ [exitGame.t])) 0 6 : ℕ) : ℝ) ≤ 10 := by exact_mod_cast h1
      have h3 : exitGame.s ≠ exitGame.t := by decide
      simp only [stepSum, add_zero, h3, ite_false]
      exact h2
  -- the offline walk
  obtain ⟨P, hP, hPT⟩ := List.mem_map.1 hT
  obtain rfl : T = P.map inner ++ [exitGame.t] := hPT.symm
  obtain ⟨p1, p2, p3, p4⟩ := walks_spec P hP
  have hflip : ∃ P' : List (Fin 6), P'.head? = some 0 ∧ P'.getLast? = some 5 ∧ P'.IsChain (· ≠ ·) ∧ (∀ v, v ∈ P') ∧
      stepSum (fun x y => (exitW F x y : ℝ)) P' =
        stepSum (fun x y : Fin exitGame.n => (exitGame.wt (Game.ord (L ++ [exitGame.t])) x y : ℝ)) (P.map inner) := by
    have hdir : ∀ Q : List (Fin 6), Q.IsChain (· ≠ ·) → Q.map (node b) = P.map inner →
        stepSum (fun x y => (exitW F x y : ℝ)) Q = stepSum (fun x y : Fin exitGame.n =>
          (exitGame.wt (Game.ord (L ++ [exitGame.t])) x y : ℝ)) (P.map inner) := by
      intro Q hQ hm
      rw [← hm, stepSum_map]
      exact stepSum_congr Q (fun x y hs => by rw [hwt x y (hs.rel hQ)])
    cases b with
    | false => exact ⟨P, p1, p2, p3, p4, hdir P p3 rfl⟩
    | true =>
      have htt : ∀ x, turn (turn x) = x := by decide
      have hc : (P.map turn).IsChain (· ≠ ·) := by
        rw [List.isChain_map]
        exact p3.imp (fun x y h h' => h (by rw [← htt x, h', htt y]))
      refine ⟨(P.map turn).reverse, ?_, ?_, ?_, fun v => ?_, ?_⟩
      · rw [List.head?_reverse, List.getLast?_map, p2]; rfl
      · rw [List.getLast?_reverse, List.head?_map, p1]; rfl
      · rw [List.isChain_reverse]; exact hc.imp (fun x y h => Ne.symm h)
      · rw [List.mem_reverse]; exact List.mem_map.2 ⟨turn v, p4 _, htt v⟩
      · rw [stepSum_reverse _ (fun x y => by rw [exitW_symm])]
        refine hdir _ hc ?_
        rw [List.map_map]
        refine List.map_congr_left (fun x _ => ?_)
        show inner (if true then turn (turn x) else turn x) = _
        rw [ite_eq_left rfl, htt]
  obtain ⟨P', q1, q2, q3, q4, q5⟩ := hflip
  refine ⟨P', q1, q2, q3, q4, ?_⟩
  have hoff : stepSum (fun x y => (exitW F x y : ℝ)) P' + 16580 ≤ stepSum (fun x y : Fin exitGame.n =>
      (exitGame.wt (Game.ord (L ++ [exitGame.t])) x y : ℝ)) (P.map inner ++ [exitGame.t]) := by
    have hl : (P.map inner).getLast? = some (inner 5) := by
      rw [List.getLast?_map, p2]; rfl
    rw [stepSum_append _ (y := exitGame.t) (B := [exitGame.t]) rfl _ hl, q5]
    have h1 := (wt_between exitGame (Game.ord (L ++ [exitGame.t])) 5 6 (by decide +kernel)).1
    rw [exit_low.1] at h1
    have h2 : (16580 : ℝ) ≤ ((exitGame.wt (Game.ord (L ++ [exitGame.t])) 5 6 : ℕ) : ℝ) := by exact_mod_cast h1
    simp only [stepSum, add_zero]
    exact add_le_add le_rfl h2
  have hle : (1507 : ℝ) * stepSum (fun x y : Fin exitGame.n => (exitGame.wt (Game.ord (L ++ [exitGame.t])) x y : ℝ))
      (P.map inner ++ [exitGame.t]) ≤ 1000 * (stepSum (fun x y : Fin exitGame.n => if x = y then 0 else
        (exitGame.wt (Game.ord (L ++ [exitGame.t])) x y : ℝ)) (L ++ [exitGame.t]) + 16390) := by exact_mod_cast hle
  linarith

/-- The component of the cell. -/
noncomputable def exitGadget : Gadget (7 / 10) (-(7 / 10 * (16570 / (7 / 10))))
    (17 / 10 * stepSum (fun x y => (cheap x y : ℝ)) [0, 1, 2, 3, 4, 5]) (16570 / (7 / 10)) where
  V := Fin 6
  fin := inferInstance
  Adj x y := x ≠ y
  adj_symm _ _ h := h.symm
  adj_irrefl _ h := h rfl
  port := door
  port_ne := by decide
  conn := ⟨[0, 1, 2, 3, 4, 5], rfl, rfl, by decide, by decide⟩
  lo x y := cheap x y
  lo_symm x y := by rw [(cheap_facts x y).1]
  lo_pos x y := Nat.cast_pos.2 (cheap_facts x y).2.1
  W h x y := exitW h x y
  W_symm h x y := by rw [exitW_symm]
  lo_le h x y := Nat.cast_le.2 (exitW_between h x y).1
  le_hi h x y := by
    have h1 : 10 * exitW h x y ≤ 17 * cheap x y :=
      (Nat.mul_le_mul_left 10 (exitW_between h x y).2).trans (cheap_facts x y).2.2.2
    have h2 : (10 : ℝ) * exitW h x y ≤ 17 * cheap x y := by exact_mod_cast h1
    linarith
  stable h v x y _ hm := by rw [exitW_stable h v x y hm]
  any Es _ _ := (by norm_num : -(7 / 10 * (16570 / (7 / 10)) : ℝ) ≤ 0).trans (esum_nonneg (fun _ _ => Nat.cast_nonneg _) Es)
  closed E _ _ _ := by rw [neg_add_cancel]; exact stepSum_nonneg (fun _ _ => Nat.cast_nonneg _) E
  tour Es _ _ := by
    refine ⟨[0, 1, 2, 3, 4, 5], rfl, rfl, by decide, by decide, ?_⟩
    simp only [stepSum]
    have key : ∀ x y : Fin 6, (exitW Es.flatten x y : ℝ) ≤ 17 / 10 * cheap x y := fun x y => by
      have h1 : 10 * exitW Es.flatten x y ≤ 17 * cheap x y :=
        (Nat.mul_le_mul_left 10 (exitW_between _ x y).2).trans (cheap_facts x y).2.2.2
      have h2 : (10 : ℝ) * exitW Es.flatten x y ≤ 17 * cheap x y := by exact_mod_cast h1
      linarith
    have := key 0 1; have := key 1 2; have := key 2 3; have := key 3 4; have := key 4 5
    linarith

/-- **What the robot pays in the cell** for any covering set of excursions. -/
theorem exit_pay (Es : List (List (Fin 6))) (hV : Valid (fun x y : Fin 6 => x ≠ y) door Es) (hC : ∀ v, v ∈ Es.flatten) :
    ∃ P : List (Fin 6), P.head? = some (door false) ∧ P.getLast? = some (door true) ∧ P.IsChain (fun x y => x ≠ y) ∧
      (∀ v, v ∈ P) ∧ (1507 / 1000 * 16580 - 16400 - 16570 : ℝ) + 7 / 10 * (16570 / (7 / 10)) +
        1507 / 1000 * stepSum (fun x y => (exitW Es.flatten x y : ℝ)) P ≤
          esum (fun x y => (exitW Es.flatten x y : ℝ)) Es + 7 / 10 * (16570 / (7 / 10)) * away Es := by
  obtain ⟨b, hb⟩ : ∃ b, Es.flatten.head? = some (door b) := by
    cases Es with
    | nil => exact absurd (hC 0) (by simp)
    | cons E Es =>
      obtain ⟨hne, -, ⟨b, hb⟩, -⟩ := hV E (by simp)
      exact ⟨b, by rw [List.flatten_cons, List.head?_append_of_ne_nil _ hne, hb]⟩
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := closed_pays hb hC
  refine ⟨P, p1, p2, p3, p4, ?_⟩
  have h1 := join_excursions (f := fun x y => if x = y then 0 else (exitW Es.flatten x y : ℝ)) (J := 16570)
    (by norm_num) (fun x => by simp) (fun a b => by
      split_ifs
      · norm_num
      · exact_mod_cast (exitW_between _ _ _).2.trans (top_door a b)) b Es b hV
  rw [ite_eq_left rfl, add_zero] at h1
  have h2 : esum (fun x y => if x = y then 0 else (exitW Es.flatten x y : ℝ)) Es =
      esum (fun x y => (exitW Es.flatten x y : ℝ)) Es :=
    esum_congr Es (fun E hE x y hs => ite_eq_right (hs.rel (hV E hE).2.1))
  have h3 : (Es.map (miss (some (door b)))).sum = away Es := by unfold away; rw [hb]
  rw [h2, h3] at h1
  have e : (7 / 10 * (16570 / (7 / 10)) : ℝ) = 16570 := by norm_num
  rw [e]
  linarith

/-- **The cell with a hidden exit** has ratio `1507 / 1000` with `c = 1507/1000 · 16580 - 16400 - 16570`; a move from port
to port costs at most `σ ω = 16570`. -/
noncomputable def exitCell : Cell (7 / 10) (1507 / 1000) (1507 / 1000 * 16580 - 16400 - 16570) (16570 / (7 / 10)) where
  p := _
  G := exitGadget
  pay := exit_pay

/-! ## The bound -/

/-- **Ratio `1507 / 1000` for every `θ ≥ 17/10`**, against all algorithms. -/
theorem ratio_ge_exit (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 17 / 10 ≤ θ) :
    ∃ I : Instance, I.known.vartheta = θ ∧ (1507 / 1000 : ℝ) ≤ ratio A I :=
  ratio_ge_of_cell (by norm_num) (by norm_num) (by norm_num) (by norm_num) exitCell (by norm_num) A hsol θ
    (by linarith)

/-- `EstimatesLanes.lanesBound`, raised to `1507/1000` for `17/10 ≤ θ < 7/4`. -/
noncomputable def exitBound (θ : ℝ) : ℝ :=
  if 17 / 10 ≤ θ ∧ θ < 7 / 4 then 1507 / 1000 else EstimatesLanes.lanesBound θ

/-- `exitBound` is nowhere below `EstimatesLanes.lanesBound` and `EstimatesMiddle.bound`, and above both for
`17/10 ≤ θ < 7/4`. -/
theorem lanesBound_le_exitBound (θ : ℝ) : EstimatesLanes.lanesBound θ ≤ exitBound θ ∧ EstimatesMiddle.bound θ ≤ exitBound θ ∧
    (17 / 10 ≤ θ → θ < 7 / 4 → EstimatesLanes.lanesBound θ < exitBound θ ∧ EstimatesMiddle.bound θ < exitBound θ) := by
  have key : 17 / 10 ≤ θ → θ < 7 / 4 → EstimatesLanes.lanesBound θ < exitBound θ ∧ EstimatesMiddle.bound θ < exitBound θ := by
    intro h1 h2
    have e1 : exitBound θ = 1507 / 1000 := ite_eq_left ⟨h1, h2⟩
    have e2 : EstimatesMiddle.bound θ = 301 / 200 := by
      unfold EstimatesMiddle.bound
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h1]
    have e3 : EstimatesLanes.lanesBound θ = 301 / 200 := by
      unfold EstimatesLanes.lanesBound
      rw [ite_eq_right (fun h => by linarith [h.1]), e2]
    rw [e1, e2, e3]; norm_num
  have h0 : EstimatesLanes.lanesBound θ ≤ exitBound θ := by
    by_cases h : 17 / 10 ≤ θ ∧ θ < 7 / 4
    · exact (key h.1 h.2).1.le
    · exact (ite_eq_right h : exitBound θ = _).ge
  exact ⟨h0, (EstimatesLanes.bound_le_lanesBound θ).1.trans h0, key⟩

/-- **The lower bound `exitBound ϑ` on `model_estimates`**, for every `ϑ ≥ 1`.  It is weaker than row E2 for
`3/2 < ϑ < 15/4`. -/
theorem needsAt_exitBound :
    RNeedsAt model_estimates.toModel model_estimates.q
      (fun w => (1 : ℝ) ≤ model_estimates.q w) (fun w => exitBound (model_estimates.q w)) := by
  intro alg hsol w₀ hw₀ hw ε hε
  by_cases h : 17 / 10 ≤ model_estimates.q w₀ ∧ model_estimates.q w₀ < 7 / 4
  · obtain ⟨I, h1, h2⟩ := ratio_ge_exit alg (fun I => hsol I trivial) _ h.1
    have e : exitBound (model_estimates.q w₀) = 1507 / 1000 := ite_eq_left h
    exact ⟨I, trivial, h1, by simp only [e]; exact (sub_le_self _ hε.le).trans h2⟩
  · obtain ⟨w, a1, a2, a3⟩ := EstimatesLanes.needsAt_lanesBound alg hsol w₀ hw₀ hw ε hε
    have e : exitBound (model_estimates.q w₀) = EstimatesLanes.lanesBound (model_estimates.q w₀) := ite_eq_right h
    exact ⟨w, a1, a2, by simp only [e]; exact a3⟩

end MobilityMatters.Survey.OnlineExploration.EstimatesExit
