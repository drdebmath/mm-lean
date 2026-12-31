module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesLower
public import Mathlib.Data.Fintype.Lattice

@[expose] public section

/-!
# Online exploration, variant `estimates`: repeating one cell in a chain does not reach ratio `2`

Hub task #7384, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`).

**Row E2 is not proved here, and not refuted.**  It stays open for `3/2 < ϑ < 15/4` (`EstimatesMiddle.lean`).  This file
shows what one kind of construction cannot do.

## The class

The graph is the chain of the paper (p. 7) and of `EstimatesLower.lean`: `s`, then `K` copies of one cell with two ports, then
`t`; all ports of consecutive positions are joined by links.  `Cell` is a cell with its own adversary (`U E`: the weights in
the cell after the walk `E` in it).  `Chain C K θ x` is an adaptive adversary on the chain such that

* every link weighs between `x` and `θ x`; the answer may depend on the whole walk, not only on the cell;
* a cell that the robot enters for the first time and explores without leaving answers as `U`.  Nothing is asked for a robot
  that leaves a cell and comes back, so the adversary may change its policy in a cell that was skipped.

## The result

`p` bounds from below the offline cost of a cell, `a` is what the robot pays to cover it and stop at some port, `b` what it
pays to cover it and then stand at a port that it chooses after it has seen the cell and its links.  If
`(τ - 1) a + (θ - τ) b < τ (θ - 1) p` with `1 < τ ≤ θ`, then there is one `ρ < τ`, for all `K` and `x`, such that some
covering walk pays at most `ρ` times any offline tour.  For `τ = 2` the condition is `a + (θ - 2) b < 2 (θ - 1) p`.
For `τ = θ`, so for `θ = 2` and `τ = 2`, it is `a < θ p`, and `b` plays no role: **if the robot
has a ratio `r < 2` in the cell (`HasRatio`), no chain of its copies forces more than one `ρ < 2`.**

*The robot* covers the cells in order.  If `x` is small it leaves a cell where it stands, and pays at most `θ x`; if `x`
is large it goes to the port of the cheapest link first.  *The offline tour* crosses every cut; a second excursion into a
cell costs two more crossings, one of which is charged to the cell (`tour_ge`).

| source | Lean | status |
|---|---|---|
| (none; criterion of the notes of #7384, sharpened to one `ρ` for all chains) | `chain_criterion` | PROVED (hypotheses: `1 < τ ≤ θ`, `0 < p`, the inequality, `0 < x`, `Costs C x a b p`) |
| (none) for `τ = 2 ≤ θ` | `chain_criterion_two` | PROVED (the same hypotheses) |
| (none) a cell of ratio `r < θ` gives chains of ratio at most `ρ < θ` | `repeat_cell` | PROVED (hypotheses: `1 < θ`, `r < θ`, `0 < p₀`, `0 < x`, `HasRatio C x r p₀`) |
| (none) the same for a bound that the adversary forces | `forces_le` | PROVED (the same hypotheses) |
| (none) the hypotheses hold for the cell of the paper, one edge, with links from `1` on | `edgeCell_hasRatio`, `flat` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `3/2 < ϑ < 15/4` |

## What is not covered

* The statements are about an adversary and a walk against it, as in the proofs of `EstimatesLower`, not about an
  `Algorithm` of the model that is good on all instances of the graph.
* The offline cost of a cell (`Offline`) allows several excursions, each further one at the price of a link `x`.
  A cell that is cheaper offline by such excursions has a smaller `p`.
* A nested construction repeats at every depth another cell, whose ratio `r < 2` may be larger, and no bound on `ρ` that is
  uniform in the cell is proved.  So growth with the depth is not excluded; in this class, growth with the number of
  copies of one cell to the ratio `θ` is (`repeat_cell`); for `θ > 2` the ratio `2` is excluded only under the inequality
  of `chain_criterion_two`.
* Adversaries whose answers in a freshly entered cell depend on what happened before it was entered.
* Cells with more than two ports, and graphs that are not chains.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesGrowing

open MobilityMatters.Survey.OnlineExploration.EstimatesLower

/-! ## Cells -/

/-- **A cell with its adversary**: a finite connected graph with two ports; `U E x y` is the weight of `x y` after the
walk `E` in the cell.  A weight is fixed when an end node is visited, and weights are bounded by `M`. -/
structure Cell where
  V : Type
  fin : Finite V
  Adj : V → V → Prop
  port : Bool → V
  conn : ∀ u b, ∃ F, (u :: F).IsChain Adj ∧ (u :: F).getLast? = some (port b)
  U : List V → V → V → ℝ
  stable : ∀ E v x y, Adj x y → x ∈ E ∨ y ∈ E → U (E ++ [v]) x y = U E x y
  M : ℝ
  le_M : ∀ E x y, Adj x y → U E x y ≤ M

/-- `E` is a walk in the cell from the port `c` to `z` that visits every node. -/
structure Cover (C : Cell) (E : List C.V) (c : Bool) (z : C.V) : Prop where
  head : E.head? = some (C.port c)
  last : E.getLast? = some z
  chain : E.IsChain C.Adj
  all : ∀ v, v ∈ E

/-- **`P` bounds the offline cost of the cell** under the weights `f`: any excursions between the ports that cover the cell pay
at least `P`, if every excursion after the first one costs `x` more. -/
def Offline (C : Cell) (x : ℝ) (f : C.V → C.V → ℝ) (P : ℝ) : Prop :=
  ∀ Fs, Valid C.Adj C.port Fs → (∀ v, v ∈ Fs.flatten) → P ≤ esum f Fs + x * ((Fs.length : ℝ) - 1)

/-- **What the robot needs in a cell** to keep the ratio `ρ`: it covers the cell and can pay `θ x` for a link; or it covers
the cell and then reaches any port so cheaply that it can pay for the cheapest link. -/
def Passes (C : Cell) (θ x ρ : ℝ) : Prop := ∀ c,
  (∃ E b P, Cover C E c (C.port b) ∧ Offline C x (C.U E) P ∧ stepSum (C.U E) E + θ * x ≤ ρ * (P + x)) ∨
  ∃ E, (∃ z, Cover C E c z) ∧ ∀ b, ∃ F P, Cover C (E ++ F) c (C.port b) ∧
    Offline C x (C.U (E ++ F)) P ∧ stepSum (C.U (E ++ F)) (E ++ F) ≤ ρ * P + (ρ - 1) * x

theorem Offline.congr {C : Cell} {x P : ℝ} {f g : C.V → C.V → ℝ} (h : Offline C x f P)
    (hfg : ∀ a b, C.Adj a b → f a b = g a b) : Offline C x g P := by
  intro Fs hF hc
  have h1 := h Fs hF hc
  rwa [esum_congr Fs (g := g) (fun E hE a b hs => hfg a b (hs.rel (hF E hE).2.1))] at h1

/-- Weights in the cell do not change once an end node is visited. -/
theorem Cell.stable' (C : Cell) (E F : List C.V) {x y : C.V} (h : C.Adj x y) (hm : x ∈ E ∨ y ∈ E) :
    C.U (E ++ F) x y = C.U E x y := by
  induction F using List.reverseRecOn with
  | nil => simp
  | append_singleton F v ih =>
    rw [← List.append_assoc, C.stable _ _ _ _ h (by rcases hm with m | m <;> simp [m]), ih]

theorem step_mem {α : Type} {l : List α} {x y : α} (h : Step l x y) : x ∈ l ∧ y ∈ l :=
  ⟨List.IsInfix.subset h (by simp), List.IsInfix.subset h (by simp)⟩

/-! ## The chain -/

section chain
variable {C : Cell} {K : ℕ} {θ x ρ : ℝ}

/-- **An adversary on the chain** `s`, `K` copies of the cell `C`, `t` (see the head of the file). -/
structure Chain (C : Cell) (K : ℕ) (θ x : ℝ) where
  W : List (Bool ⊕ (Fin K × C.V)) → Bool ⊕ (Fin K × C.V) → Bool ⊕ (Fin K × C.V) → ℝ
  symm : ∀ h a b, W h a b = W h b a
  stable : ∀ h v a b, SAdj C.Adj C.port a b → a ∈ h ∨ b ∈ h → W (h ++ [v]) a b = W h a b
  link : ∀ h a b, SAdj C.Adj C.port a b → pos a ≠ pos b → x ≤ W h a b ∧ W h a b ≤ θ * x
  cell : ∀ h (j : Fin K) E, (∀ v ∈ h, pos v ≠ j.val + 1) → ∀ a b, C.Adj a b → a ∈ E ∨ b ∈ E →
    W (h ++ E.map fun v => Sum.inr (j, v)) (Sum.inr (j, a)) (Sum.inr (j, b)) = C.U E a b

/-- A walk along edges of the chain from `s` to `t` that visits every node. -/
structure Tour (C : Cell) (K : ℕ) (T : List (Bool ⊕ (Fin K × C.V))) : Prop where
  head : T.head? = some (Sum.inl false)
  last : T.getLast? = some (Sum.inl true)
  chain : T.IsChain (SAdj C.Adj C.port)
  all : ∀ v, v ∈ T

theorem Chain.stable' (S : Chain C K θ x) (h l : List (Bool ⊕ (Fin K × C.V)))
    {a b : Bool ⊕ (Fin K × C.V)} (hab : SAdj C.Adj C.port a b) (hm : a ∈ h ∨ b ∈ h) :
    S.W (h ++ l) a b = S.W h a b := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l v ih =>
    rw [← List.append_assoc, S.stable _ _ _ _ hab (by rcases hm with m | m <;> simp [m]), ih]

/-- The port `c` of the position `l + 1`. -/
def nxt (K : ℕ) {V : Type} (port : Bool → V) (l : ℕ) (c : Bool) : Bool ⊕ (Fin K × V) :=
  if h : l < K then Sum.inr (⟨l, h⟩, port c) else Sum.inl true

theorem nxt_pos {V : Type} {port : Bool → V} {l : ℕ} (hl : l ≤ K) (c : Bool) :
    pos (nxt K port l c) = l + 1 := by
  unfold nxt
  split_ifs with h
  · rfl
  · simp only [pos]; omega

theorem nxt_port {V : Type} (port : Bool → V) (l : ℕ) (c : Bool) : isPort port (nxt K port l c) := by
  unfold nxt
  split_ifs with h
  · exact ⟨c, rfl⟩
  · trivial

theorem eq_nxt {V : Type} {port : Bool → V} {l : ℕ} {v : Bool ⊕ (Fin K × V)} (hv : isPort port v)
    (hp : pos v = l + 1) : ∃ c, v = nxt K port l c := by
  rcases v with (_ | _) | ⟨i, y⟩
  · simp [pos] at hp
  · refine ⟨true, ?_⟩
    simp only [pos] at hp
    unfold nxt
    rw [dite_eq_right (by omega)]
  · obtain ⟨b, rfl⟩ := hv
    simp only [pos] at hp
    have hi : i.val = l := by omega
    subst hi
    refine ⟨b, ?_⟩
    unfold nxt
    rw [dite_eq_left i.isLt]

/-! ### The offline side -/

/-- The crossings of the cuts and the excursions into the cells. -/
theorem sum_cnt {Es : List (List (Bool ⊕ (Fin K × C.V)))} (hV : Valid (SAdj C.Adj C.port) Sum.inl Es) :
    ∀ n ≤ K, 2 * ∑ j ∈ Finset.range n, (subs j Es).length + cnt 0 Es + cnt n Es =
      2 * ∑ l ∈ Finset.range (n + 1), cnt l Es
  | 0, _ => by simp; omega
  | n + 1, hn => by
    have ih := sum_cnt hV n (by omega)
    have h := cnt_add hV (j := n) (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ (n := n + 1)]
    omega

/-- **An offline tour pays for every cell and for every cut.** -/
theorem tour_ge (hx : 0 ≤ x) {w : Bool ⊕ (Fin K × C.V) → Bool ⊕ (Fin K × C.V) → ℝ}
    {T : List (Bool ⊕ (Fin K × C.V))} (hT : Tour C K T) {P y : ℕ → ℝ}
    (hP : ∀ j (hj : j < K), Offline C x (fun a b => w (Sum.inr (⟨j, hj⟩, a)) (Sum.inr (⟨j, hj⟩, b))) (P j))
    (hy : ∀ l ≤ K, ∀ u v, SAdj C.Adj C.port u v → cross l u v → y l ≤ w u v)
    (hxy : ∀ l ≤ K, x ≤ y l) :
    ∑ j ∈ Finset.range K, P j + ∑ l ∈ Finset.range (K + 1), y l ≤ stepSum w T := by
  classical
  have hV : Valid (SAdj C.Adj C.port) Sum.inl [T] := by
    intro E hE
    rw [List.mem_singleton] at hE
    subst hE
    exact ⟨by rintro rfl; simpa using hT.head, hT.chain, ⟨false, hT.head⟩, true, hT.last⟩
  have hC : ∀ v, v ∈ [T].flatten := fun v => by simpa using hT.all v
  let inn : ℕ → Bool ⊕ (Fin K × C.V) → Bool ⊕ (Fin K × C.V) → ℝ :=
    fun j u v => if pos u = j + 1 ∧ pos v = j + 1 then w u v else 0
  let cut : ℕ → Bool ⊕ (Fin K × C.V) → Bool ⊕ (Fin K × C.V) → ℝ :=
    fun l u v => if cross l u v then w u v else 0
  have e0 : stepSum w T = ∑ j ∈ Finset.range K, esum (inn j) [T] +
      ∑ l ∈ Finset.range (K + 1), esum (cut l) [T] := by
    have h1 : esum w [T] = stepSum w T := by simp [esum]
    rw [← h1, ← esum_sum, ← esum_sum, ← esum_add]
    refine esum_congr [T] fun E hE u v hs => ?_
    rcases hs.rel (hV E hE).2.1 with ⟨i, a, b, rfl, rfl, -⟩ | ⟨-, -, h⟩
    · have k1 : ∑ j ∈ Finset.range K, inn j (Sum.inr (i, a)) (Sum.inr (i, b)) =
          w (Sum.inr (i, a)) (Sum.inr (i, b)) := by
        rw [Finset.sum_eq_single i.val]
        · exact ite_eq_left ⟨rfl, rfl⟩
        · intro j _ hj
          exact ite_eq_right (by simp only [pos]; omega)
        · intro hi
          exact absurd (Finset.mem_range.2 i.isLt) hi
      have k2 : ∑ l ∈ Finset.range (K + 1), cut l (Sum.inr (i, a)) (Sum.inr (i, b)) = 0 :=
        Finset.sum_eq_zero fun l _ => ite_eq_right (by simp only [cross, pos]; omega)
      rw [k1, k2, add_zero]
    · have k1 : ∑ j ∈ Finset.range K, inn j u v = 0 :=
        Finset.sum_eq_zero fun l _ => ite_eq_right (by omega)
      have k2 : ∑ l ∈ Finset.range (K + 1), cut l u v = w u v := by
        rw [Finset.sum_eq_single (min (pos u) (pos v))]
        · exact ite_eq_left (by simp only [cross]; omega)
        · intro l _ hl
          exact ite_eq_right (by simp only [cross]; omega)
        · intro hi
          have p1 := pos_le u
          have p2 := pos_le v
          exact absurd (Finset.mem_range.2 (by omega)) hi
      rw [k1, k2, zero_add]
  have hB : ∀ j ∈ Finset.range K, P j ≤ esum (inn j) [T] + x * (((subs j [T]).length : ℝ) - 1) := by
    intro j hj
    have hj := Finset.mem_range.1 hj
    have h1 := hP j hj (subs j [T]) (subs_valid hV j) (subs_cover hC hj)
    rwa [← subs_esum j _ (F := inn j) (by
      intro a b u v ha hb
      obtain ⟨_, rfl⟩ := comp_eq_some.1 ha
      obtain ⟨_, rfl⟩ := comp_eq_some.1 hb
      exact ite_eq_left ⟨rfl, rfl⟩) (by
      intro a b h
      rw [comp_eq_none hj, comp_eq_none hj] at h
      exact ite_eq_right (by omega))] at h1
  have hc : ∀ l ≤ K, 1 ≤ cnt l [T] := by
    intro l hl
    have h3 : cnt l [T] = stepSum (fun a b : Bool ⊕ (Fin K × C.V) =>
        if (pos a ≤ l ∧ ¬ pos b ≤ l) ∨ (pos b ≤ l ∧ ¬ pos a ≤ l) then 1 else 0) T := by
      unfold cnt
      rw [esum_cons, esum_nil, add_zero]
      rfl
    have h2 : cnt l [T] % 2 = if (pos (Sum.inl false : Bool ⊕ (Fin K × C.V)) ≤ l ↔
        pos (Sum.inl true : Bool ⊕ (Fin K × C.V)) ≤ l) then 0 else 1 := by
      rw [h3]
      exact parity_changes (fun u : Bool ⊕ (Fin K × C.V) => pos u ≤ l) T _ _ hT.head hT.last
    rw [ite_eq_right (by simp only [pos]; omega)] at h2
    omega
  have hL : ∀ l ∈ Finset.range (K + 1), y l + x * ((cnt l [T] : ℝ) - 1) ≤ esum (cut l) [T] := by
    intro l hl
    have hl : l ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have h1 : esum (fun u v => if cross l u v then y l else 0) [T] ≤ esum (cut l) [T] := by
      refine esum_le [T] fun E hE u v hs => ?_
      by_cases h : cross l u v
      · simp only [cut, h, ite_true]
        exact hy l hl u v (hs.rel (hV E hE).2.1) h
      · simp only [cut, h, ite_false]
        exact le_rfl
    rw [esum_ite] at h1
    have h2 : (1 : ℝ) ≤ cnt l [T] := by exact_mod_cast hc l hl
    have h3 := hxy l hl
    have h4 : y l * (cnt l [T] : ℝ) ≤ esum (cut l) [T] := h1
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h2)]
  have hD : ∑ j ∈ Finset.range K, (subs j [T]).length + 1 ≤ ∑ l ∈ Finset.range (K + 1), cnt l [T] := by
    have h1 := sum_cnt hV K le_rfl
    have h2 := hc 0 (Nat.zero_le _)
    have h3 := hc K le_rfl
    omega
  have hD' : ∑ j ∈ Finset.range K, ((subs j [T]).length : ℝ) + 1 ≤
      ∑ l ∈ Finset.range (K + 1), (cnt l [T] : ℝ) := by exact_mod_cast hD
  have s1 := Finset.sum_le_sum hB
  have s2 := Finset.sum_le_sum hL
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] at s1 s2
  push_cast at s2
  have s3 := mul_le_mul_of_nonneg_left hD' hx
  rw [e0]
  nlinarith [s1, s2, s3]

/-! ### The robot -/

/-- The robot has covered the positions up to `n` and is about to enter the position `n + 1` at the port `c`. -/
structure Inv (S : Chain C K θ x) (ρ : ℝ) (n : ℕ) (h : List (Bool ⊕ (Fin K × C.V))) (c : Bool)
    (P y : ℕ → ℝ) : Prop where
  head : h.head? = some (Sum.inl false)
  chain : h.IsChain (SAdj C.Adj C.port)
  le : ∀ v ∈ h, pos v ≤ n
  mem : ∀ v, pos v ≤ n → v ∈ h
  last : ∃ u, h.getLast? = some u ∧ SAdj C.Adj C.port u (nxt K C.port n c) ∧
    stepSum (S.W h) h + S.W h u (nxt K C.port n c) ≤
      ρ * (∑ j ∈ Finset.range n, P j + ∑ l ∈ Finset.range (n + 1), y l)
  cellP : ∀ j (hj : j < K), j < n →
    Offline C x (fun a b => S.W h (Sum.inr (⟨j, hj⟩, a)) (Sum.inr (⟨j, hj⟩, b))) (P j)
  cut : ∀ l ≤ n, ∀ u v, SAdj C.Adj C.port u v → pos u = l → pos v = l + 1 → y l ≤ S.W h u v
  x_le : ∀ l ≤ n, x ≤ y l

theorem exists_min (f : Bool → Bool → ℝ) : ∃ b c, ∀ b' c', f b c ≤ f b' c' := by
  obtain ⟨⟨b, c⟩, h⟩ := Finite.exists_min (fun q : Bool × Bool => f q.1 q.2)
  exact ⟨b, c, fun b' c' => h (b', c')⟩

theorem sum_update (f : ℕ → ℝ) (n : ℕ) (r : ℝ) :
    ∑ j ∈ Finset.range (n + 1), Function.update f n r j = ∑ j ∈ Finset.range n, f j + r := by
  rw [Finset.sum_range_succ, Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj => Function.update_of_ne ?_ _ _
  have := Finset.mem_range.1 hj
  omega

theorem inv_zero (S : Chain C K θ x) (hx : 0 < x) (hρ : 1 ≤ ρ) : ∃ h c P y, Inv S ρ 0 h c P y := by
  have hadj : ∀ c, SAdj C.Adj C.port (Sum.inl false) (nxt K C.port 0 c) := fun c =>
    Or.inr ⟨trivial, nxt_port _ _ _, Or.inl (by rw [nxt_pos (Nat.zero_le _)]; rfl)⟩
  obtain ⟨-, c, hc⟩ := exists_min fun _ c => S.W [Sum.inl false] (Sum.inl false) (nxt K C.port 0 c)
  have hz : ∀ v : Bool ⊕ (Fin K × C.V), pos v ≤ 0 → v = Sum.inl false := by
    rintro ((_ | _) | ⟨i, y⟩) h
    · rfl
    · simp [pos] at h
    · simp [pos] at h
  have hxc : x ≤ S.W [Sum.inl false] (Sum.inl false) (nxt K C.port 0 c) :=
    (S.link _ _ _ (hadj c) (by rw [nxt_pos (Nat.zero_le _)]; simp [pos])).1
  refine ⟨[Sum.inl false], c, fun _ => 0, fun _ => S.W [Sum.inl false] (Sum.inl false) (nxt K C.port 0 c),
    rfl, by simp, ?_, ?_, ⟨Sum.inl false, rfl, hadj c, ?_⟩, fun j _ hj => absurd hj (Nat.not_lt_zero _), ?_,
    fun _ _ => hxc⟩
  · intro v hv
    rw [List.mem_singleton] at hv
    subst hv
    exact le_rfl
  · intro v hv
    rw [hz v hv]
    exact List.mem_singleton.2 rfl
  · simp only [stepSum, Finset.range_zero, Finset.sum_empty, zero_add, Finset.sum_range_one]
    nlinarith
  · intro l hl u v huv hu hv
    obtain rfl := hz u (by omega)
    obtain ⟨c', rfl⟩ := eq_nxt (huv.port_of_ne (by omega)).2 (l := 0) (by omega)
    exact hc true c'

/-- One more cell, covered by the walk `E`. -/
theorem Inv.extend {S : Chain C K θ x} {n : ℕ} {h : List (Bool ⊕ (Fin K × C.V))} {c : Bool} {P y : ℕ → ℝ}
    (I : Inv S ρ n h c P y) (hn : n < K) {E : List C.V} {b c' : Bool} {Pn yn : ℝ}
    (hE : Cover C E c (C.port b)) (hoff : Offline C x (C.U E) Pn)
    (hcut : ∀ b' d, yn ≤ S.W (h ++ E.map fun v => Sum.inr (⟨n, hn⟩, v)) (nxt K C.port n b')
      (nxt K C.port (n + 1) d))
    (hcost : stepSum (C.U E) E + S.W (h ++ E.map fun v => Sum.inr (⟨n, hn⟩, v)) (nxt K C.port n b)
      (nxt K C.port (n + 1) c') ≤ ρ * (Pn + yn)) (hxn : x ≤ yn) :
    Inv S ρ (n + 1) (h ++ E.map fun v => Sum.inr (⟨n, hn⟩, v)) c' (Function.update P n Pn)
      (Function.update y (n + 1) yn) := by
  obtain ⟨u, hu, huv, hsum⟩ := I.last
  have hg : ∀ b, nxt K C.port n b = Sum.inr (⟨n, hn⟩, C.port b) := fun b => by
    unfold nxt; rw [dite_eq_left hn]
  have hold : ∀ a b, SAdj C.Adj C.port a b → a ∈ h ∨ b ∈ h →
      S.W (h ++ E.map fun v => Sum.inr (⟨n, hn⟩, v)) a b = S.W h a b := fun a b hab hm =>
    S.stable' h _ hab hm
  have hin : ∀ a b, C.Adj a b → S.W (h ++ E.map fun v => Sum.inr (⟨n, hn⟩, v))
      (Sum.inr (⟨n, hn⟩, a)) (Sum.inr (⟨n, hn⟩, b)) = C.U E a b := fun a b hab =>
    S.cell h ⟨n, hn⟩ E (fun v hv => by have := I.le v hv; show pos v ≠ n + 1; omega) a b hab
      (Or.inl (hE.all a))
  have hhead : (E.map fun v => (Sum.inr (⟨n, hn⟩, v) : Bool ⊕ (Fin K × C.V))).head? =
      some (nxt K C.port n c) := by
    rw [List.head?_map, hE.head, hg]; rfl
  have hlast : (E.map fun v => (Sum.inr (⟨n, hn⟩, v) : Bool ⊕ (Fin K × C.V))).getLast? =
      some (nxt K C.port n b) := by
    rw [List.getLast?_map, hE.last, hg]; rfl
  refine ⟨?_, ?_, ?_, ?_, ⟨nxt K C.port n b, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [List.head?_append, I.head]; rfl
  · refine List.isChain_append.2 ⟨I.chain, ?_, ?_⟩
    · exact (List.isChain_map _).2 (hE.chain.imp fun a b hab => Or.inl ⟨_, _, _, rfl, rfl, hab⟩)
    · intro a ha b hb
      rw [hu] at ha
      rw [hhead] at hb
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hb
      exact huv
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · have := I.le v hv
      omega
    · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hv
      exact le_rfl
  · intro v hv
    rw [List.mem_append]
    by_cases h1 : pos v ≤ n
    · exact Or.inl (I.mem v h1)
    · right
      rcases v with (_ | _) | ⟨i, z⟩
      · simp [pos] at h1
      · simp only [pos] at hv; omega
      · simp only [pos] at hv h1
        have hi : i = ⟨n, hn⟩ := Fin.ext (by show i.val = n; omega)
        subst hi
        exact List.mem_map.2 ⟨z, hE.all z, rfl⟩
  · rw [List.getLast?_append, hlast]; rfl
  · exact Or.inr ⟨nxt_port _ _ _, nxt_port _ _ _,
      Or.inl (by rw [nxt_pos hn.le, nxt_pos (Nat.succ_le_of_lt hn)])⟩
  · have k1 : stepSum (S.W (h ++ E.map fun v => Sum.inr (⟨n, hn⟩, v))) h = stepSum (S.W h) h :=
      stepSum_congr h fun a b hs => hold a b (hs.rel I.chain) (Or.inl (step_mem hs).1)
    have k2 := hold u _ huv (Or.inl (List.mem_of_getLast? hu))
    have k3 : stepSum (S.W (h ++ E.map fun v => Sum.inr (⟨n, hn⟩, v)))
        (E.map fun v => Sum.inr (⟨n, hn⟩, v)) = stepSum (C.U E) E := by
      rw [stepSum_map]
      exact stepSum_congr E fun a b hs => hin a b (hs.rel hE.chain)
    rw [stepSum_append _ hhead h hu, k1, k2, k3, sum_update, sum_update]
    nlinarith [hsum, hcost]
  · intro j hj hjn
    by_cases h1 : j < n
    · rw [Function.update_of_ne (by omega)]
      refine (I.cellP j hj h1).congr fun a b hab => (hold _ _ (Or.inl ⟨_, _, _, rfl, rfl, hab⟩)
        (Or.inl (I.mem _ ?_))).symm
      show j + 1 ≤ n
      omega
    · obtain rfl : j = n := by omega
      rw [Function.update_self]
      exact hoff.congr fun a b hab => (hin a b hab).symm
  · intro l hl p q hpq hp hq
    by_cases h1 : l ≤ n
    · rw [Function.update_of_ne (by omega), hold p q hpq (Or.inl (I.mem p (by omega)))]
      exact I.cut l h1 p q hpq hp hq
    · obtain rfl : l = n + 1 := by omega
      rw [Function.update_self]
      have hpt := hpq.port_of_ne (by omega)
      obtain ⟨b', rfl⟩ := eq_nxt hpt.1 hp
      obtain ⟨d, rfl⟩ := eq_nxt hpt.2 hq
      exact hcut b' d
  · intro l hl
    by_cases h1 : l ≤ n
    · rw [Function.update_of_ne (by omega)]; exact I.x_le l h1
    · obtain rfl : l = n + 1 := by omega
      rw [Function.update_self]; exact hxn

theorem inv_succ {S : Chain C K θ x} (hρ : 1 ≤ ρ) (hC : Passes C θ x ρ) {n : ℕ} (hn : n < K)
    {h : List (Bool ⊕ (Fin K × C.V))} {c : Bool} {P y : ℕ → ℝ} (I : Inv S ρ n h c P y) :
    ∃ h c P y, Inv S ρ (n + 1) h c P y := by
  have hadj : ∀ b d, SAdj C.Adj C.port (nxt K C.port n b) (nxt K C.port (n + 1) d) := fun b d =>
    Or.inr ⟨nxt_port _ _ _, nxt_port _ _ _,
      Or.inl (by rw [nxt_pos hn.le, nxt_pos (Nat.succ_le_of_lt hn)])⟩
  have hne : ∀ b d, pos (nxt K C.port n b) ≠ pos (nxt K C.port (n + 1) d) := fun b d => by
    rw [nxt_pos hn.le, nxt_pos (Nat.succ_le_of_lt hn)]; omega
  rcases hC c with ⟨E, b, Pn, hE, hoff, hcost⟩ | ⟨E, ⟨z, hE⟩, hb⟩
  · obtain ⟨b0, d0, hmin⟩ := exists_min fun b' d =>
      S.W (h ++ E.map fun v => Sum.inr (⟨n, hn⟩, v)) (nxt K C.port n b') (nxt K C.port (n + 1) d)
    have hxn := (S.link (h ++ E.map fun v => Sum.inr (⟨n, hn⟩, v)) _ _ (hadj b0 d0) (hne b0 d0)).1
    have hl := (S.link (h ++ E.map fun v => Sum.inr (⟨n, hn⟩, v)) _ _ (hadj b d0) (hne b d0)).2
    refine ⟨_, _, _, _, I.extend hn (c' := d0) hE hoff hmin ?_ hxn⟩
    nlinarith [mul_le_mul_of_nonneg_left hxn (by linarith : (0 : ℝ) ≤ ρ)]
  · obtain ⟨b0, d0, hmin⟩ := exists_min fun b' d =>
      S.W (h ++ E.map fun v => Sum.inr (⟨n, hn⟩, v)) (nxt K C.port n b') (nxt K C.port (n + 1) d)
    have hxn := (S.link (h ++ E.map fun v => Sum.inr (⟨n, hn⟩, v)) _ _ (hadj b0 d0) (hne b0 d0)).1
    obtain ⟨F, Pn, hEF, hoff, hcost⟩ := hb b0
    have hs : ∀ b' d, S.W (h ++ (E ++ F).map fun v => Sum.inr (⟨n, hn⟩, v)) (nxt K C.port n b')
        (nxt K C.port (n + 1) d) = S.W (h ++ E.map fun v => Sum.inr (⟨n, hn⟩, v)) (nxt K C.port n b')
          (nxt K C.port (n + 1) d) := by
      intro b' d
      rw [List.map_append, ← List.append_assoc]
      refine S.stable' _ _ (hadj b' d) (Or.inl (List.mem_append_right _ ?_))
      unfold nxt
      rw [dite_eq_left hn]
      exact List.mem_map.2 ⟨_, hE.all _, rfl⟩
    refine ⟨_, _, _, _, I.extend hn (c' := d0) hEF hoff (fun b' d => by rw [hs]; exact hmin b' d) ?_ hxn⟩
    rw [hs]
    nlinarith [mul_le_mul_of_nonneg_left hxn (by linarith : (0 : ℝ) ≤ ρ - 1)]

/-- **The robot keeps the ratio of the cell on every chain.** -/
theorem chain_walk (hx : 0 < x) (hρ : 1 ≤ ρ) (hC : Passes C θ x ρ) (S : Chain C K θ x) :
    ∃ h, Tour C K h ∧ ∀ T, Tour C K T → stepSum (S.W h) h ≤ ρ * stepSum (S.W h) T := by
  have key : ∀ n ≤ K, ∃ h c P y, Inv S ρ n h c P y := by
    intro n
    induction n with
    | zero => exact fun _ => inv_zero S hx hρ
    | succ n ih =>
      intro hn
      obtain ⟨h, c, P, y, I⟩ := ih (by omega)
      exact inv_succ hρ hC (by omega) I
  obtain ⟨h, c, P, y, I⟩ := key K le_rfl
  obtain ⟨u, hu, huv, hsum⟩ := I.last
  have ht : nxt K C.port K c = Sum.inl true := by unfold nxt; rw [dite_eq_right (lt_irrefl K)]
  rw [ht] at huv hsum
  have hold : ∀ a b, SAdj C.Adj C.port a b → a ∈ h ∨ b ∈ h →
      S.W (h ++ [Sum.inl true]) a b = S.W h a b := fun a b hab hm => S.stable' h _ hab hm
  have hcost : stepSum (S.W (h ++ [Sum.inl true])) (h ++ [Sum.inl true]) ≤
      ρ * (∑ j ∈ Finset.range K, P j + ∑ l ∈ Finset.range (K + 1), y l) := by
    rw [stepSum_append _ (y := Sum.inl true) rfl h hu, hold u _ huv (Or.inl (List.mem_of_getLast? hu)),
      stepSum_congr h fun a b hs => hold a b (hs.rel I.chain) (Or.inl (step_mem hs).1)]
    simpa [stepSum] using hsum
  refine ⟨h ++ [Sum.inl true], ⟨?_, by simp, ?_, ?_⟩, fun T hT => hcost.trans ?_⟩
  · rw [List.head?_append, I.head]; rfl
  · refine List.isChain_append.2 ⟨I.chain, by simp, ?_⟩
    intro a ha b hb
    rw [hu] at ha
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj hb
    exact huv
  · intro v
    rw [List.mem_append]
    by_cases h1 : pos v ≤ K
    · exact Or.inl (I.mem v h1)
    · right
      rcases v with (_ | _) | ⟨i, z⟩
      · simp [pos] at h1
      · exact List.mem_singleton.2 rfl
      · simp only [pos] at h1; omega
  · refine mul_le_mul_of_nonneg_left (tour_ge hx.le hT ?_ ?_ I.x_le) (by linarith)
    · intro j hj
      refine (I.cellP j hj hj).congr fun a b hab => (hold _ _ (Or.inl ⟨_, _, _, rfl, rfl, hab⟩)
        (Or.inl (I.mem _ ?_))).symm
      show j + 1 ≤ K
      omega
    · intro l hl p q hpq hc
      have h1 := hpq.pos
      unfold cross at hc
      rcases (by omega : (pos p = l ∧ pos q = l + 1) ∨ (pos q = l ∧ pos p = l + 1)) with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [hold p q hpq (Or.inl (I.mem p (by omega)))]
        exact I.cut l hl p q hpq h2 h3
      · have hqp : SAdj C.Adj C.port q p := by
          have := hpq.port_of_ne (by omega)
          exact Or.inr ⟨this.2, this.1, by omega⟩
        rw [hold p q hpq (Or.inr (I.mem q (by omega))), S.symm]
        exact I.cut l hl q p hqp h2 h3

end chain

/-! ## The criterion -/

/-- **The arithmetic**: under the criterion, for every link weight one of the two ways to leave a cell keeps a
ratio below `τ`, with one gap `ε` for all link weights. -/
theorem gap {θ τ a b p : ℝ} (hτ : 1 < τ) (hθ : τ ≤ θ) (hp : 0 < p)
    (hg : (τ - 1) * a + (θ - τ) * b < τ * (θ - 1) * p) :
    ∃ ε > 0, ε ≤ (τ - 1) / 2 ∧ ∀ x > 0, a + θ * x ≤ (τ - ε) * (p + x) ∨
      b ≤ (τ - ε) * p + (τ - ε - 1) * x := by
  have hn : 0 < τ - 1 := by linarith
  have hd : 0 ≤ θ - τ := by linarith
  have hm : 0 < θ - 1 := by linarith
  have hX0 : 0 ≤ 2 * |b| / (τ - 1) := div_nonneg (by positivity) hn.le
  obtain ⟨X, hX⟩ : ∃ X, X = 2 * |b| / (τ - 1) + p := ⟨_, rfl⟩
  have hXp : 0 < X := by rw [hX]; linarith
  have hD : 0 < (θ - 1) * (p + X) := mul_pos hm (by linarith)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min ((τ - 1) / 2)
    ((τ * (θ - 1) * p - ((τ - 1) * a + (θ - τ) * b)) / ((θ - 1) * (p + X))) := ⟨_, rfl⟩
  have h0 : 0 < ε := by
    rw [hε]; exact lt_min (by linarith) (div_pos (by linarith) hD)
  have h1 : ε ≤ (τ - 1) / 2 := by rw [hε]; exact min_le_left _ _
  have h2 : ε * ((θ - 1) * (p + X)) ≤ τ * (θ - 1) * p - ((τ - 1) * a + (θ - τ) * b) := by
    rw [← le_div_iff₀ hD, hε]; exact min_le_right _ _
  refine ⟨ε, h0, h1, fun x hx => ?_⟩
  rcases le_total X x with hxX | hxX
  · right
    have k1 : (τ - 1) / 2 * X = |b| + (τ - 1) / 2 * p := by
      have : (τ - 1) * (2 * |b| / (τ - 1)) = 2 * |b| := mul_div_cancel₀ _ hn.ne'
      rw [hX]; linarith
    have k2 : (τ - 1) / 2 * X ≤ (τ - ε - 1) * x :=
      mul_le_mul (by linarith) hxX hXp.le (by linarith)
    have k3 : 0 ≤ (τ - ε) * p := mul_nonneg (by linarith) hp.le
    have k4 : 0 ≤ (τ - 1) / 2 * p := mul_nonneg (by linarith) hp.le
    have k5 := le_abs_self b
    linarith
  · by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    have k1 := mul_lt_mul_of_pos_left hcon.1 hn
    have k2 := mul_le_mul_of_nonneg_left hcon.2.le hd
    have k3 : ε * ((θ - 1) * (p + x)) ≤ ε * ((θ - 1) * (p + X)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hm.le) h0.le
    nlinarith [k1, k2, k3, h2]

/-- **The costs of a cell** with links of lower weight `x`: offline at least `p`; the robot covers the cell from either port
for `a`, or for `b` if it stops at a port that it chooses after the cover. -/
structure Costs (C : Cell) (x a b p : ℝ) : Prop where
  offline : ∀ E c d, Cover C E c (C.port d) → Offline C x (C.U E) p
  stop : ∀ c, ∃ E d, Cover C E c (C.port d) ∧ stepSum (C.U E) E ≤ a
  choose : ∀ c, ∃ E, (∃ z, Cover C E c z) ∧ ∀ d, ∃ F, Cover C (E ++ F) c (C.port d) ∧
    stepSum (C.U (E ++ F)) (E ++ F) ≤ b

/-- **The criterion**: if `(τ - 1) a + (θ - τ) b < τ (θ - 1) p`, one `ρ < τ` works for all chains of the cell: some covering
walk pays at most `ρ` times any tour, whatever the adversary does with the links. -/
theorem chain_criterion (C : Cell) {θ τ a b p : ℝ} (hτ : 1 < τ) (hθ : τ ≤ θ) (hp : 0 < p)
    (hg : (τ - 1) * a + (θ - τ) * b < τ * (θ - 1) * p) :
    ∃ ρ, 1 ≤ ρ ∧ ρ < τ ∧ ∀ x > 0, Costs C x a b p → ∀ (K : ℕ) (S : Chain C K θ x),
      ∃ h, Tour C K h ∧ ∀ T, Tour C K T → stepSum (S.W h) h ≤ ρ * stepSum (S.W h) T := by
  obtain ⟨ε, h0, h1, h2⟩ := gap hτ hθ hp hg
  refine ⟨τ - ε, by linarith, by linarith, fun x hx hc K S =>
    chain_walk hx (by linarith) (fun c => ?_) S⟩
  rcases h2 x hx with h | h
  · obtain ⟨E, d, hE, ha⟩ := hc.stop c
    exact Or.inl ⟨E, d, p, hE, hc.offline E c d hE, by linarith⟩
  · obtain ⟨E, hE, hF⟩ := hc.choose c
    refine Or.inr ⟨E, hE, fun d => ?_⟩
    obtain ⟨F, hEF, hb⟩ := hF d
    exact ⟨F, p, hEF, hc.offline _ c d hEF, by linarith⟩

/-- **The criterion for ratio `2`**: `a + (θ - 2) b < 2 (θ - 1) p` keeps all chains below one `ρ < 2`. -/
theorem chain_criterion_two (C : Cell) {θ a b p : ℝ} (hθ : 2 ≤ θ) (hp : 0 < p)
    (hg : a + (θ - 2) * b < 2 * (θ - 1) * p) :
    ∃ ρ, 1 ≤ ρ ∧ ρ < 2 ∧ ∀ x > 0, Costs C x a b p → ∀ (K : ℕ) (S : Chain C K θ x),
      ∃ h, Tour C K h ∧ ∀ T, Tour C K T → stepSum (S.W h) h ≤ ρ * stepSum (S.W h) T :=
  chain_criterion C one_lt_two hθ hp (by linarith)

/-! ## A cell with a ratio below `θ` -/

/-- **The robot has the ratio `r` in the cell**: from either port it covers the cell and stops at a port for at most `r` times
the offline cost `P` of the cell under the weights that it met; `P` is at least `p₀`. -/
def HasRatio (C : Cell) (x r p₀ : ℝ) : Prop := ∀ c, ∃ E d P, Cover C E c (C.port d) ∧
  Offline C x (C.U E) P ∧ p₀ ≤ P ∧ stepSum (C.U E) E ≤ r * P

theorem stepSum_join {α : Type} (f : α → α → ℝ) (u : α) (F : List α) :
    ∀ E : List α, stepSum f (E ++ u :: F) = stepSum f (E ++ [u]) + stepSum f (u :: F)
  | [] => by simp [stepSum]
  | [a] => by simp [stepSum]
  | a :: b :: E => by
    have := stepSum_join f u F (b :: E)
    simp only [List.cons_append, stepSum] at this ⊢
    rw [this, add_assoc]

theorem stepSum_le_length {α : Type} {R : α → α → Prop} {f : α → α → ℝ} {m : ℝ}
    (h : ∀ x y, R x y → f x y ≤ m) : ∀ (F : List α) (u : α), (u :: F).IsChain R →
      stepSum f (u :: F) ≤ m * F.length
  | [], u, _ => by simp [stepSum]
  | v :: F, u, hc => by
    rw [List.isChain_cons_cons] at hc
    have h1 := h u v hc.1
    have h2 := stepSum_le_length h F v hc.2
    simp only [stepSum, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- In a cell, the way from any node to any port has a bounded cost. -/
theorem exists_back (C : Cell) : ∃ B, 0 ≤ B ∧ ∀ u d, ∃ F, (u :: F).IsChain C.Adj ∧
    (u :: F).getLast? = some (C.port d) ∧ ∀ E, stepSum (C.U E) (u :: F) ≤ B := by
  have := C.fin
  have : Nonempty (C.V × Bool) := ⟨(C.port false, false)⟩
  choose F h1 h2 using C.conn
  obtain ⟨q, hq⟩ := Finite.exists_max fun q : C.V × Bool => (F q.1 q.2).length
  refine ⟨|C.M| * (F q.1 q.2).length, by positivity, fun u d => ⟨F u d, h1 u d, h2 u d, fun E => ?_⟩⟩
  refine (stepSum_le_length (fun a b hab => (C.le_M E a b hab).trans (le_abs_self _)) _ _ (h1 u d)).trans ?_
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hq (u, d)) (abs_nonneg _)

/-- **Repeating a cell does not help** (`θ = 2`: a cell of ratio `r < 2` gives only chains of ratio at most `ρ < 2`): `ρ`
depends on the cell, `θ`, `r` and `p₀`, not on the number of copies, the link weight or the adversary's answers for the
links. -/
theorem repeat_cell (C : Cell) {θ r p₀ : ℝ} (hθ : 1 < θ) (hr : r < θ) (hp : 0 < p₀) :
    ∃ ρ, 1 ≤ ρ ∧ ρ < θ ∧ ∀ x > 0, HasRatio C x r p₀ → ∀ (K : ℕ) (S : Chain C K θ x),
      ∃ h, Tour C K h ∧ ∀ T, Tour C K T → stepSum (S.W h) h ≤ ρ * stepSum (S.W h) T := by
  obtain ⟨B, hB0, hB⟩ := exists_back C
  obtain ⟨ε, h0, h1, h2⟩ := gap (θ := θ) (τ := θ) (a := r) (b := r + B / p₀) (p := 1) hθ le_rfl one_pos (by
    have := mul_lt_mul_of_pos_left hr (by linarith : (0 : ℝ) < θ - 1)
    linarith)
  refine ⟨θ - ε, by linarith, by linarith, fun x hx hc K S =>
    chain_walk hx (by linarith) (fun c => ?_) S⟩
  obtain ⟨E, d, P, hE, hoff, hP, hcost⟩ := hc c
  have hP0 : 0 < P := hp.trans_le hP
  have hxP : P * (x / P) = x := mul_div_cancel₀ _ hP0.ne'
  rcases h2 (x / P) (div_pos hx hP0) with h | h
  · refine Or.inl ⟨E, d, P, hE, hoff, ?_⟩
    have k := mul_le_mul_of_nonneg_left h hP0.le
    have e1 : P * (r + θ * (x / P)) = r * P + θ * (P * (x / P)) := by ring
    have e2 : P * ((θ - ε) * (1 + x / P)) = (θ - ε) * (P + P * (x / P)) := by ring
    rw [e1, e2, hxP] at k
    linarith
  · refine Or.inr ⟨E, ⟨_, hE⟩, fun d' => ?_⟩
    obtain ⟨F, f1, f2, f3⟩ := hB (C.port d) d'
    obtain ⟨E0, hE0⟩ := List.getLast?_eq_some_iff.1 hE.last
    have hj : E ++ F = E0 ++ C.port d :: F := by rw [hE0]; simp
    have hU : ∀ a b, C.Adj a b → C.U E a b = C.U (E ++ F) a b := fun a b hab =>
      (C.stable' E F hab (Or.inl (hE.all a))).symm
    refine ⟨F, P, ⟨?_, ?_, ?_, fun v => List.mem_append_left _ (hE.all v)⟩, hoff.congr hU, ?_⟩
    · rw [List.head?_append, hE.head]; rfl
    · rw [hj, List.getLast?_append, f2]; rfl
    · rw [hj]
      exact List.isChain_split.2 ⟨hE0 ▸ hE.chain, f1⟩
    · have k := mul_le_mul_of_nonneg_left h hP0.le
      have e1 : P * (r + B / p₀) = r * P + P * (B / p₀) := by ring
      have e2 : P * ((θ - ε) * 1 + (θ - ε - 1) * (x / P)) =
          (θ - ε) * P + (θ - ε - 1) * (P * (x / P)) := by ring
      rw [e1, e2, hxP] at k
      have k2 : B ≤ P * (B / p₀) := by
        have := mul_le_mul_of_nonneg_right hP (div_nonneg hB0 hp.le)
        rwa [mul_div_cancel₀ _ hp.ne'] at this
      have k3 : stepSum (C.U (E ++ F)) E = stepSum (C.U E) E :=
        stepSum_congr E fun a b hs => (hU a b (hs.rel hE.chain)).symm
      have k4 : stepSum (C.U (E ++ F)) (E ++ F) =
          stepSum (C.U (E ++ F)) E + stepSum (C.U (E ++ F)) (C.port d :: F) := by
        have := stepSum_join (C.U (E ++ F)) (C.port d) F E0
        rwa [← hj, ← hE0] at this
      have k5 := f3 (E ++ F)
      rw [k4, k3]
      linarith

/-- **The adversary forces the ratio `R`**: against every covering walk it has a tour that is `R` times cheaper, under
the weights after the walk.  This is how the lower bounds of `EstimatesLower` are proved. -/
def Forces {C : Cell} {K : ℕ} {θ x : ℝ} (S : Chain C K θ x) (R : ℝ) : Prop :=
  ∀ h, Tour C K h → ∃ T, Tour C K T ∧ 0 < stepSum (S.W h) T ∧ R * stepSum (S.W h) T ≤ stepSum (S.W h) h

/-- **No adversary on a chain of copies of the cell forces more than `ρ < θ`**, if the robot has a ratio `r < θ` in the
cell. -/
theorem forces_le (C : Cell) {θ r p₀ : ℝ} (hθ : 1 < θ) (hr : r < θ) (hp : 0 < p₀) :
    ∃ ρ < θ, ∀ x > 0, HasRatio C x r p₀ → ∀ (K : ℕ) (S : Chain C K θ x) (R : ℝ), Forces S R → R ≤ ρ := by
  obtain ⟨ρ, -, h1, h2⟩ := repeat_cell C hθ hr hp
  refine ⟨ρ, h1, fun x hx hc K S R hR => ?_⟩
  obtain ⟨h, hh, hall⟩ := h2 x hx hc K S
  obtain ⟨T, hT, hpos, hle⟩ := hR h hh
  exact le_of_mul_le_mul_right (hle.trans (hall T hT)) hpos

/-! ## The hypotheses can be met -/

/-- The cell of the paper at depth `0`: one edge of weight `1` between the two ports. -/
def edgeCell : Cell where
  V := Bool
  fin := inferInstance
  Adj a b := a ≠ b
  port b := b
  conn u b := by
    by_cases h : u = b
    · exact ⟨[], by simp, by simp [h]⟩
    · exact ⟨[b], by simpa using h, by simp⟩
  U _ _ _ := 1
  stable _ _ _ _ _ _ := rfl
  M := 1
  le_M _ _ _ _ := le_rfl

/-- Excursions that visit both ends of one edge pay at least `1`: they use the edge, or there are two of them. -/
theorem edge_offline {x : ℝ} (hx : 1 ≤ x) : ∀ Fs : List (List Bool), (∀ v, v ∈ Fs.flatten) →
    1 ≤ esum (fun _ _ => (1 : ℝ)) Fs + x * ((Fs.length : ℝ) - 1)
  | [], hc => absurd (hc true) (by simp)
  | [[]], hc => absurd (hc true) (by simp)
  | [[a]], hc => absurd (hc !a) (by cases a <;> simp)
  | [a :: b :: l], _ => by
    have h1 : 0 ≤ stepSum (fun _ _ : Bool => (1 : ℝ)) (b :: l) :=
      stepSum_nonneg (fun _ _ => zero_le_one) _
    simp only [esum_cons, esum_nil, stepSum, List.length_singleton, Nat.cast_one, sub_self, mul_zero,
      add_zero]
    linarith
  | E :: F :: Es, _ => by
    have h1 : 0 ≤ esum (fun _ _ : Bool => (1 : ℝ)) (E :: F :: Es) :=
      esum_nonneg (fun _ _ => zero_le_one) _
    have h2 : (0 : ℝ) ≤ Es.length := Nat.cast_nonneg _
    have h3 : x * (((E :: F :: Es).length : ℝ) - 1) = x + x * Es.length := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    have h4 : 0 ≤ x * Es.length := mul_nonneg (by linarith) h2
    rw [h3]
    linarith

/-- The robot has the ratio `1` in one edge, if links weigh at least `1`. -/
theorem edgeCell_hasRatio {x : ℝ} (hx : 1 ≤ x) : HasRatio edgeCell x 1 1 := by
  intro c
  refine ⟨[c, !c], !c, 1, ⟨rfl, rfl, ?_, ?_⟩, ?_, le_rfl, ?_⟩
  · show List.IsChain (fun a b : Bool => a ≠ b) [c, !c]
    cases c <;> simp
  · show ∀ v : Bool, v ∈ [c, !c]
    cases c <;> decide
  · exact fun Fs _ hc => edge_offline hx Fs hc
  · show stepSum (fun _ _ : Bool => (1 : ℝ)) [c, !c] ≤ 1 * 1
    simp [stepSum]

/-- An adversary of the class on every chain of edges: all links weigh `x`. -/
def flat (K : ℕ) {θ x : ℝ} (hθ : 1 ≤ θ) (hx : 0 ≤ x) : Chain edgeCell K θ x where
  W _ a b := if pos a = pos b then 1 else x
  symm _ a b := by simp only [eq_comm]
  stable _ _ _ _ _ _ := rfl
  link _ a b _ h := by
    rw [ite_eq_right h]
    exact ⟨le_rfl, by nlinarith⟩
  cell _ _ _ _ _ _ _ _ := ite_eq_left rfl

end MobilityMatters.Survey.OnlineExploration.EstimatesGrowing

#print axioms MobilityMatters.Survey.OnlineExploration.EstimatesGrowing.chain_criterion
#print axioms MobilityMatters.Survey.OnlineExploration.EstimatesGrowing.repeat_cell
#print axioms MobilityMatters.Survey.OnlineExploration.EstimatesGrowing.forces_le
