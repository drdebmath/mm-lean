module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesExit

@[expose] public section

/-!
# Online exploration, variant `estimates`: levels whose adversary has memory, and the bound `ϑ` for `ϑ ≤ √13 - 2`

Hub task #7445, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Row E2 is proved here for `1 ≤ ϑ ≤ √13 - 2 = 1.6055…`** (before: `ϑ ≤ 3/2`), so also at `ϑ = 8/5`.  It stays open for
`√13 - 2 < ϑ < 15/4`.  For `√13 - 2 < ϑ < 2` the bound for ALL algorithms rises to `√13 - 2`.

## The level

The graph is the chain of `EstimatesLower`: `K` components between two new ports.  What is not a chain any more is the
adversary: in the earlier files the links of a cut depend on that cut only; here they depend on the whole walk.
A component *owns* a cut if its first visited port is the first visited end node of the cut; it is *unpaid* until the
robot has paid `a + σ ω` for it, inside or on dear links of its cut (`pay`, `unpaid`).

* As long as fewer than `m` cuts are unpaid, the rule is that of `EstimatesLower`: the links at the owner weigh `ω`, the
  others `(1 + σ) ω`.
* From the first moment with `m` unpaid cuts, every cut of which no end node was visited belongs to a *fixed path*
  (`onPath`, `PathLink`): only the link from the port `true` of one component to the port `false` of the next weighs `ω`.

## The argument

* *From port to port* (`level_any`).  All cuts are crossed an odd number of times.  A component that owns a cut and whose
  other cut is crossed once pays `σ ω` more (`owner_pays`).  A cut on the fixed path may cost only `ω`.  But an unpaid
  component is one that the robot left and has to visit again: all unpaid cuts but two have different cuts that are crossed
  three times (`unpaid_le`, `unpaid_zone`).  With `σ K + 3 ≤ 2 m` this pays for the whole fixed path, and the walk costs
  at least `K (a + (1 + σ) ω)`, as in `EstimatesLower`.
* *Round trips* (`level_loop`).  All cuts are crossed at least twice, but for one.  The components seen before the first
  moment pay `σ ω` more, but for about `m` of them.  A component between two cuts of the path pays `σ ω` more, or the robot
  leaves the path at one of the two cuts, which costs `σ ω` for at most two components (`path_pays`).  Together this is
  `σ (K - m - 5)/2 · ω` more than `K (a + 2 ω)`.
* *Growth.*  If `σ (5 + m) ≤ K (2 - 3 σ)`, a round trip costs `σ K ω` more than a walk from port to port, so the next links can
  weigh `K ω` (in the chains of `EstimatesExit` only `K (1 - σ)/σ · ω`).  Both conditions on `m` can be met for large `K`
  exactly if `σ² + 6 σ < 4`, so `σ < √13 - 3`.  Then every level adds the same amounts as in `EstimatesLower`, and the ratio
  tends to `1 + σ`.

`LoopPays` says that a component pays `σ ω` more for every family of excursions that together form a round trip (`Loop`);
`Gadget.closed` of `EstimatesLower` says this for one excursion only.

## Status

| source | Lean | status |
|---|---|---|
| (none) one more level with memory | `memGadget`, `level_any`, `level_loop`, `level_tour` | PROVED (hypotheses: `0 ≤ σ ≤ 1`, `0 < ω`, `LoopPays G`, `0 < K`, `0 < m`, `σ K + 3 ≤ 2 m`, `σ (5 + m) ≤ K (2 - 3 σ)`) |
| (none) the recursive instance | `exists_levels` | PROVED (hypotheses: `0 ≤ σ ≤ 1`, `0 < K`, `0 < m`, the two conditions on `m`) |
| [Gehnen2025Graph] Thm 3 p. 7 with `min(ϑ, √13 - 2)` for `min(ϑ, 2)` | `ratio_ge_levels` | PROVED (hypotheses: the algorithm explores every instance; `1 ≤ θ`; `0 < ε`) |
| the same at `ϑ = 8/5`: ratio `8/5` | `ratio_ge_eight_fifths` | PROVED (hypotheses: the algorithm explores every instance; `0 < ε`) |
| [Gehnen2025Graph] Thm 3 p. 7 for `ϑ ≤ √13 - 2`, on `model_estimates` | `needsAt_of_le_levels` | PROVED (hypotheses: `1 ≤ ϑ`, and the restriction `ϑ ≤ √13 - 2`) |
| (none) the best bound so far, for all `ϑ ≥ 1` | `needsAt_levelsBound`, `exitBound_le_levelsBound` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `√13 - 2 < ϑ < 15/4` |

## What is not covered

* The bound `min(ϑ, 2)` for `√13 - 2 < ϑ < 15/4`.  With this rule a round trip gains too little there: on the fixed path the
  robot goes back over one dear link for every two components.
* Levels whose graph is not a chain, and an algorithm that beats all chains of cells: NOT STATED.  For `ϑ ≤ √13 - 2` no
  algorithm has a ratio below `ϑ` on all instances.
* Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesLevels

open MobilityMatters.Formalization
open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.EstimatesLower
open MobilityMatters.Survey.OnlineExploration.EstimatesExit (dear Own endAt subs_ends owner_ends own_side cutW_eq)

/-! ## Walks and their beginnings -/

section lists

variable {α : Type}

/-- The end nodes of a step are in the list. -/
theorem step_both {l : List α} {x y : α} (h : Step l x y) : x ∈ l ∧ y ∈ l :=
  ⟨List.IsInfix.subset h (by simp), List.IsInfix.subset h (by simp)⟩

/-- A step of a beginning is a step of the whole. -/
theorem step_left {g r : List α} {x y : α} (h : Step g x y) : Step (g ++ r) x y :=
  List.IsInfix.trans h (List.prefix_append g r).isInfix

/-- A sum over a list, split at an element. -/
theorem stepSum_split {M : Type} [AddCommMonoid M] (F : α → α → M) (z : α) (r : List α) : ∀ g : List α,
    stepSum F (g ++ z :: r) = stepSum F (g ++ [z]) + stepSum F (z :: r)
  | [] => by simp [stepSum]
  | [a] => by simp [stepSum]
  | a :: b :: g => by
    have := stepSum_split F z r (b :: g)
    simp only [List.cons_append, stepSum] at this ⊢
    rw [this, add_assoc]

/-- A sum of nonnegative terms over a beginning is at most the whole sum. -/
theorem stepSum_prefix_le {F : α → α → ℝ} (hF : ∀ x y, 0 ≤ F x y) (r : List α) : ∀ g : List α,
    stepSum F g ≤ stepSum F (g ++ r)
  | [] => stepSum_nonneg hF _
  | [a] => stepSum_nonneg hF _
  | a :: b :: g => by
    have := stepSum_prefix_le hF r (b :: g)
    simp only [List.cons_append, stepSum] at this ⊢
    linarith

/-- The same for natural numbers. -/
theorem stepSum_prefix_le_nat {F : α → α → ℕ} (r : List α) : ∀ g : List α, stepSum F g ≤ stepSum F (g ++ r)
  | [] => Nat.zero_le _
  | [a] => Nat.zero_le _
  | a :: b :: g => by
    have := stepSum_prefix_le_nat (F := F) r (b :: g)
    simp only [List.cons_append, stepSum] at this ⊢
    omega

/-- The sum over a list of walks is the sum over their concatenation, if nothing is paid between two walks. -/
theorem flat_sum {M : Type} [AddCommMonoid M] (F : α → α → M) : ∀ Es : List (List α), (∀ E ∈ Es, E ≠ []) →
    Es.IsChain (fun E E' => ∀ u v, E.getLast? = some u → E'.head? = some v → F u v = 0) →
      stepSum F Es.flatten = esum F Es
  | [], _, _ => rfl
  | [E], _, _ => by simp [esum]
  | E :: E' :: Es, hne, hc => by
    have ih := flat_sum F (E' :: Es) (fun G hG => hne G (List.mem_cons_of_mem _ hG)) (List.isChain_cons_cons.1 hc).2
    have h1 := (List.isChain_cons_cons.1 hc).1
    rcases List.eq_nil_or_concat E with rfl | ⟨A, u, rfl⟩
    · exact absurd rfl (hne _ (by simp))
    cases hE' : E' with
    | nil => exact absurd hE' (hne _ (by simp))
    | cons v B =>
      subst hE'
      have h0 := h1 u v (by simp) rfl
      rw [esum_cons, ← ih, List.flatten_cons]
      simp only [List.concat_eq_append, List.flatten_cons, List.append_assoc, List.cons_append, List.nil_append]
      rw [stepSum_split]
      congr 1
      simp only [stepSum, h0, zero_add]

end lists

/-- **Excursions that form a round trip**: each starts where the last one ended, and the last one ends where the first
one started. -/
def Loop {V : Type} (Es : List (List V)) : Prop :=
  Es.IsChain (fun E F => E.getLast? = F.head?) ∧ Es.head?.bind List.head? = Es.getLast?.bind List.getLast?

/-- The component also pays `σ ω` more for every round trip, not only for a single excursion. -/
def LoopPays {σ a p ω : ℝ} (G : Gadget σ a p ω) : Prop :=
  ∀ Es, Valid G.Adj G.port Es → (∀ v, v ∈ Es.flatten) → Loop Es → a + σ * ω ≤ esum (G.W Es.flatten) Es

/-! ## What is known after a beginning of the walk -/

section flat

variable {σ a p ω : ℝ} (G : Gadget σ a p ω) {K : ℕ}

/-- A step of the concatenated excursions: an edge, or a change from one excursion to the next. -/
def Flat {V : Type} (Adj : V → V → Prop) (port : Bool → V) (u v : Bool ⊕ (Fin K × V)) : Prop :=
  SAdj Adj port u v ∨ ∃ b b', u = Sum.inl b ∧ v = Sum.inl b'

open Classical in
/-- Crossings of the cut `l` in the beginning `g` of the walk. -/
noncomputable def fcnt (l : ℕ) (g : List (Bool ⊕ (Fin K × G.V))) : ℕ :=
  stepSum (fun u v => if SAdj G.Adj G.port u v ∧ cross l u v then 1 else 0) g

open Classical in
/-- Dear crossings of the cut `l` in the beginning `g`, for the rule of `EstimatesLower`. -/
noncomputable def fdear (l : ℕ) (g : List (Bool ⊕ (Fin K × G.V))) : ℕ :=
  stepSum (fun u v => if SAdj G.Adj G.port u v ∧ cross l u v ∧
    ¬ (owner G.port g l = some u ∨ owner G.port g l = some v) then 1 else 0) g

/-- The weight of a step inside component `j`, after `g`. -/
noncomputable def compW (j : ℕ) (g : List (Bool ⊕ (Fin K × G.V))) (u v : Bool ⊕ (Fin K × G.V)) : ℝ :=
  match comp j u, comp j v with
  | some x, some y => G.W (g.filterMap (comp j)) x y
  | _, _ => 0

/-- What was paid for component `j` so far: inside it, and `σ ω` for each dear crossing of the cut `l`. -/
noncomputable def pay (l j : ℕ) (g : List (Bool ⊕ (Fin K × G.V))) : ℝ :=
  stepSum (compW G j g) g + σ * ω * fdear G l g

open Classical in
/-- **The cuts with an unpaid owner**: a component owns the cut and has not yet paid `a + σ ω`. -/
noncomputable def unpaid (g : List (Bool ⊕ (Fin K × G.V))) : Finset ℕ :=
  (Finset.range (K + 1)).filter (fun l => ∃ w j, owner G.port g l = some w ∧ pos w = j + 1 ∧ j < K ∧
    pay G l j g < a + σ * ω)

variable {G}

/-- The two new ports are not joined. -/
theorem sadj_inl {V : Type} {Adj : V → V → Prop} {port : Bool → V} (hK : 0 < K) (b b' : Bool) :
    ¬ SAdj (K := K) Adj port (Sum.inl b) (Sum.inl b') := by
  rintro (⟨i, x, y, h, -⟩ | ⟨-, -, h⟩)
  · simp at h
  · cases b <;> cases b' <;> simp only [pos] at h <;> omega

/-- The owner of a cut does not change. -/
theorem owner_append {V : Type} {port : Bool → V} {g : List (Bool ⊕ (Fin K × V))} {l : ℕ}
    {w : Bool ⊕ (Fin K × V)} (h : owner port g l = some w) (r) : owner port (g ++ r) l = some w := by
  unfold owner at h ⊢
  rw [List.find?_append, h]; rfl

/-- A cut has no owner as long as no end node of it was visited. -/
theorem owner_none {V : Type} {port : Bool → V} {g : List (Bool ⊕ (Fin K × V))} {l : ℕ} :
    owner port g l = none ↔ ∀ v ∈ g, ¬ atCut port l v := by
  unfold owner; simp

/-- The owner is a visited end node of the cut. -/
theorem owner_some {V : Type} {port : Bool → V} {g : List (Bool ⊕ (Fin K × V))} {l : ℕ}
    {w : Bool ⊕ (Fin K × V)} (h : owner port g l = some w) : w ∈ g ∧ atCut port l w := by
  unfold owner at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- Weights stay once an end node is visited. -/
theorem W_append {h : List G.V} {x y : G.V} (hxy : G.Adj x y) (hm : x ∈ h ∨ y ∈ h) (r : List G.V) :
    G.W (h ++ r) x y = G.W h x y := by
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton r v ih =>
    rw [← List.append_assoc, G.stable _ _ _ _ hxy (by rcases hm with m | m <;> simp [m]), ih]

/-- A step inside a component is an edge of it. -/
theorem flat_adj {V : Type} {Adj : V → V → Prop} {port : Bool → V} {j : ℕ} {u v : Bool ⊕ (Fin K × V)}
    (h : Flat Adj port u v) {x y : V} (hx : comp j u = some x) (hy : comp j v = some y) : Adj x y := by
  have p1 := comp_pos hx
  have p2 := comp_pos hy
  obtain ⟨_, e1⟩ := comp_eq_some.1 hx
  obtain ⟨_, e2⟩ := comp_eq_some.1 hy
  rcases h with (⟨i, x', y', rfl, rfl, h⟩ | ⟨-, -, h⟩) | ⟨b, b', rfl, rfl⟩
  · simp only [Sum.inr.injEq, Prod.mk.injEq] at e1 e2
    rw [← e1.2, ← e2.2]; exact h
  · omega
  · simp at e1

/-- The weights inside a component do not change for the steps that were made. -/
theorem compW_append {g : List (Bool ⊕ (Fin K × G.V))} (hg : g.IsChain (Flat G.Adj G.port)) (j : ℕ) (r)
    {u v : Bool ⊕ (Fin K × G.V)} (hs : Step g u v) : compW G j (g ++ r) u v = compW G j g u v := by
  unfold compW
  cases hu : comp j u with
  | none => rfl
  | some x =>
    cases hv : comp j v with
    | none => rfl
    | some y =>
      simp only
      rw [List.filterMap_append]
      exact W_append (flat_adj (hs.rel hg) hu hv) (Or.inl (List.mem_filterMap.2 ⟨u, (step_both hs).1, hu⟩)) _

/-- Weights are nonnegative. -/
theorem compW_nonneg (j : ℕ) (g : List (Bool ⊕ (Fin K × G.V))) (u v) : 0 ≤ compW G j g u v := by
  unfold compW
  split
  · exact (G.lo_pos _ _).le.trans (G.lo_le _ _ _)
  · exact le_rfl

/-- What was paid does not decrease. -/
theorem pay_mono (h0 : 0 ≤ σ) (hω : 0 < ω) {g r : List (Bool ⊕ (Fin K × G.V))}
    (hg : g.IsChain (Flat G.Adj G.port)) {l j : ℕ} {w} (ho : owner G.port g l = some w) :
    pay G l j g ≤ pay G l j (g ++ r) := by
  unfold pay
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · rw [stepSum_congr g (fun u v hs => (compW_append hg j r hs).symm)]
    exact stepSum_prefix_le (compW_nonneg j _) r g
  · rw [Nat.cast_le]
    unfold fdear
    rw [owner_append ho r, ho]
    exact stepSum_prefix_le_nat r g

/-- A visited node adds at most two unpaid cuts. -/
theorem unpaid_step (h0 : 0 ≤ σ) (hω : 0 < ω) {g : List (Bool ⊕ (Fin K × G.V))}
    (hg : g.IsChain (Flat G.Adj G.port)) (v) : (unpaid G (g ++ [v])).card ≤ (unpaid G g).card + 2 := by
  classical
  have : unpaid G (g ++ [v]) ⊆ unpaid G g ∪ {pos v - 1, pos v} := by
    intro l hl
    unfold unpaid at hl
    obtain ⟨hl, w, j, ho, hw, hj, hp⟩ := Finset.mem_filter.1 hl
    cases hc : owner G.port g l with
    | some w' =>
      have := owner_append hc [v]
      rw [ho] at this
      obtain rfl := Option.some.inj this
      exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hl, w, j, hc, hw, hj, (pay_mono h0 hω hg hc).trans_lt hp⟩)
    | none =>
      obtain ⟨h1, h2⟩ := owner_some ho
      have h3 := owner_none.1 hc
      have : w = v := by
        rcases List.mem_append.1 h1 with h | h
        · exact absurd h2 (h3 w h)
        · simpa using h
      subst this
      have := h2.2
      refine Finset.mem_union_right _ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
  refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
  exact Nat.add_le_add_left (Finset.card_le_two) _

variable (G) in
/-- **The cut `l` belongs to the fixed path**: `m` cuts were unpaid before an end node of `l` was visited. -/
def onPath (m l : ℕ) (h : List (Bool ⊕ (Fin K × G.V))) : Prop :=
  ∃ g, g <+: h ∧ m ≤ (unpaid G g).card ∧ ∀ v ∈ g, ¬ atCut G.port l v

/-- The first moment at which `m` cuts are unpaid. -/
theorem first_unpaid (h0 : 0 ≤ σ) (hω : 0 < ω) {m : ℕ} (hm : 0 < m) {h : List (Bool ⊕ (Fin K × G.V))}
    (hh : h.IsChain (Flat G.Adj G.port)) (hex : ∃ g, g <+: h ∧ m ≤ (unpaid G g).card) :
    ∃ g, g <+: h ∧ g ≠ [] ∧ m ≤ (unpaid G g).card ∧ (unpaid G g).card ≤ m + 2 ∧
      ∀ l, onPath G m l h ↔ ∀ v ∈ g, ¬ atCut G.port l v := by
  classical
  have hex' : ∃ n, m ≤ (unpaid G (h.take n)).card := by
    obtain ⟨g, hg, h1⟩ := hex
    exact ⟨g.length, by rw [← List.prefix_iff_eq_take.1 hg]; exact h1⟩
  have hnil : (unpaid G ([] : List (Bool ⊕ (Fin K × G.V)))).card = 0 := by
    rw [Finset.card_eq_zero]
    unfold unpaid
    refine Finset.filter_eq_empty_iff.2 (fun l _ => ?_)
    rintro ⟨w, j, ho, -⟩
    simp [owner] at ho
  obtain ⟨n, hn, hmin⟩ : ∃ n, m ≤ (unpaid G (h.take n)).card ∧ ∀ k, k < n → ¬ m ≤ (unpaid G (h.take k)).card :=
    ⟨Nat.find hex', Nat.find_spec hex', fun k hk => Nat.find_min hex' hk⟩
  have hn0 : h.take n ≠ [] := by
    intro h1; rw [h1, hnil] at hn; omega
  refine ⟨h.take n, List.take_prefix n h, hn0, hn, ?_, fun l => ⟨?_, fun h1 => ⟨_, List.take_prefix n h, hn, h1⟩⟩⟩
  · cases n with
    | zero => simp at hn0
    | succ k =>
      have h1 := hmin k (Nat.lt_succ_self k)
      by_cases hk : k < h.length
      · have h2 := unpaid_step h0 hω (hh.prefix (List.take_prefix k h)) h[k]
        rw [List.take_succ_eq_append_getElem hk]
        omega
      · rw [List.take_of_length_le (by omega)] at hn h1
        exact absurd hn h1
  · rintro ⟨g, hg, h1, h2⟩ v hv
    have h3 := List.prefix_iff_eq_take.1 hg
    have h4 : n ≤ g.length := by
      by_contra h4
      exact hmin _ (not_le.1 h4) (by rw [← h3]; exact h1)
    refine h2 v ?_
    rw [h3]
    exact (List.take_prefix_take_left (l := h) h4).subset hv

/-- The type of a cut is fixed when its first end node is visited. -/
theorem onPath_append {m l : ℕ} {h : List (Bool ⊕ (Fin K × G.V))} {x} (hx : x ∈ h) (hc : atCut G.port l x) (r) :
    onPath G m l (h ++ r) ↔ onPath G m l h := by
  constructor
  · rintro ⟨g, hg, h1, h2⟩
    rcases List.prefix_or_prefix_of_prefix hg (List.prefix_append h r) with h3 | h3
    · exact ⟨g, h3, h1, h2⟩
    · exact absurd hc (h2 x (h3.subset hx))
  · rintro ⟨g, hg, h1, h2⟩
    exact ⟨g, hg.trans (List.prefix_append h r), h1, h2⟩

/-- The concatenated excursions. -/
theorem flat_chain {Es : List (List (Bool ⊕ (Fin K × G.V)))} (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) :
    Es.flatten.IsChain (Flat G.Adj G.port) := by
  rw [List.isChain_flatten (fun h => (hV _ h).1 rfl)]
  refine ⟨fun E hE => (hV E hE).2.1.imp (fun _ _ h => Or.inl h), ?_⟩
  refine List.Pairwise.isChain (List.pairwise_of_forall_mem_list (fun E hE F hF => ?_))
  obtain ⟨-, -, -, b, hb⟩ := hV E hE
  obtain ⟨-, -, ⟨b', hb'⟩, -⟩ := hV F hF
  intro x hx y hy
  rw [hb] at hx; rw [hb'] at hy
  exact Or.inr ⟨b, b', (Option.some.inj hx).symm, (Option.some.inj hy).symm⟩

/-- A sum that vanishes between the two new ports. -/
theorem flat_esum {M : Type} [AddCommMonoid M] {F : Bool ⊕ (Fin K × G.V) → Bool ⊕ (Fin K × G.V) → M}
    (hF : ∀ b b', F (Sum.inl b) (Sum.inl b') = 0) {Es : List (List (Bool ⊕ (Fin K × G.V)))}
    (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) : stepSum F Es.flatten = esum F Es := by
  refine flat_sum F Es (fun E hE => (hV E hE).1) ?_
  refine List.Pairwise.isChain (List.pairwise_of_forall_mem_list (fun E hE E' hE' => ?_))
  obtain ⟨-, -, -, b, hb⟩ := hV E hE
  obtain ⟨-, -, ⟨b', hb'⟩, -⟩ := hV E' hE'
  intro u v hu hv
  rw [hb] at hu; rw [hb'] at hv
  rw [← Option.some.inj hu, ← Option.some.inj hv]; exact hF b b'

variable {Es : List (List (Bool ⊕ (Fin K × G.V)))}

/-- At the end, the crossings are those of `EstimatesLower`. -/
theorem fcnt_flat (hK : 0 < K) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (l : ℕ) :
    fcnt G l Es.flatten = cnt l Es := by
  classical
  unfold fcnt cnt
  rw [flat_esum (fun b b' => ite_eq_right (fun h => sadj_inl hK b b' h.1)) hV]
  refine esum_congr Es (fun E hE u v hs => ?_)
  have := hs.rel (hV E hE).2.1
  simp [this]

/-- At the end, the payment is what the walk pays inside the component and on dear links of its cut. -/
theorem pay_flat (hK : 0 < K) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (l j : ℕ) :
    pay G l j Es.flatten = inside G Es j + σ * ω * dear G.port l Es := by
  classical
  unfold pay
  congr 1
  · rw [flat_esum (fun b b' => rfl) hV]
    unfold inside
    rw [subs_flatten]
    refine subs_esum j _ ?_ ?_ Es
    · intro a b x y ha hb; simp only [compW, ha, hb]
    · rintro a b (h | h)
      · simp only [compW, h]
      · simp only [compW, h]; split <;> simp_all
  · congr 2
    unfold fdear dear
    rw [flat_esum (fun b b' => ite_eq_right (fun h => sadj_inl hK b b' h.1)) hV]
    refine esum_congr Es (fun E hE u v hs => ?_)
    have := hs.rel (hV E hE).2.1
    simp [this]

/-! ## Zones between two cuts -/

/-- The end nodes of the two new ports lie outside every zone. -/
theorem inl_out {V : Type} {e e' : ℕ} (he' : e' ≤ K) (b : Bool) :
    ¬ (e < pos (Sum.inl b : Bool ⊕ (Fin K × V)) ∧ pos (Sum.inl b : Bool ⊕ (Fin K × V)) ≤ e') := by
  cases b <;> simp only [pos] <;> omega

/-- The walk enters or leaves the zone between two cuts exactly when it crosses one of them. -/
theorem zone_sum (hK : 0 < K) {e e' : ℕ} (he : e < e') (he' : e' ≤ K) {g : List (Bool ⊕ (Fin K × G.V))}
    (hg : g.IsChain (Flat G.Adj G.port)) :
    stepSum (fun u v => if ((e < pos u ∧ pos u ≤ e') ∧ ¬ (e < pos v ∧ pos v ≤ e')) ∨
      ((e < pos v ∧ pos v ≤ e') ∧ ¬ (e < pos u ∧ pos u ≤ e')) then 1 else 0) g = fcnt G e g + fcnt G e' g := by
  classical
  unfold fcnt
  rw [← stepSum_add]
  refine stepSum_congr g (fun u v hs => ?_)
  rcases hs.rel hg with h | ⟨b, b', rfl, rfl⟩
  · have h1 := h.pos
    simp only [h, true_and, cross]
    split_ifs <;> omega
  · have h1 := inl_out (V := G.V) (e := e) he' b
    have h2 := inl_out (V := G.V) (e := e) he' b'
    have h3 := sadj_inl (Adj := G.Adj) (port := G.port) hK b b'
    simp only [h1, h2, h3, false_and, or_self, ite_false, add_zero]

/-- Between two cuts that were not crossed no node was visited. -/
theorem zone_empty (hK : 0 < K) {e e' : ℕ} (he : e < e') (he' : e' ≤ K) {g : List (Bool ⊕ (Fin K × G.V))}
    (hg : g.IsChain (Flat G.Adj G.port)) {b : Bool} (hb : g.head? = some (Sum.inl b))
    (h1 : fcnt G e g = 0) (h2 : fcnt G e' g = 0) : ∀ v ∈ g, ¬ (e < pos v ∧ pos v ≤ e') := by
  intro v hv
  have h3 := zone_sum hK he he' hg
  rw [h1, h2] at h3
  have := side_const (fun u : Bool ⊕ (Fin K × G.V) => e < pos u ∧ pos u ≤ e') g _ hb h3 v hv
  rw [this]; exact inl_out he' b

/-- If each of two cuts is crossed once, and that was before `g` ended, the walk does not come back between them. -/
theorem zone_left (hK : 0 < K) {e e' : ℕ} (he : e < e') (he' : e' ≤ K) {g r : List (Bool ⊕ (Fin K × G.V))}
    {z : Bool ⊕ (Fin K × G.V)} (hg : (g ++ z :: r).IsChain (Flat G.Adj G.port)) {b : Bool}
    (hb : (g ++ [z]).head? = some (Sum.inl b)) (h1 : fcnt G e (g ++ [z]) = 1) (h2 : fcnt G e' (g ++ [z]) = 1)
    (h3 : fcnt G e (g ++ z :: r) = 1) (h4 : fcnt G e' (g ++ z :: r) = 1) :
    ∀ v ∈ z :: r, ¬ (e < pos v ∧ pos v ≤ e') := by
  have hg' : (g ++ [z]).IsChain (Flat G.Adj G.port) := hg.prefix ⟨r, by simp⟩
  have k1 := zone_sum hK he he' hg'
  have k2 := zone_sum hK he he' hg
  rw [h1, h2] at k1
  rw [h3, h4, stepSum_split, k1] at k2
  have k3 := parity_changes (fun u : Bool ⊕ (Fin K × G.V) => e < pos u ∧ pos u ≤ e') (g ++ [z]) _ z hb (by simp)
  rw [k1] at k3
  have hz : ¬ (e < pos z ∧ pos z ≤ e') := by
    intro hz
    rw [ite_eq_right (fun h => inl_out he' b (h.2 hz))] at k3
    omega
  intro v hv
  have := side_const (fun u : Bool ⊕ (Fin K × G.V) => e < pos u ∧ pos u ≤ e') (z :: r) z rfl (by omega) v hv
  rw [this]; exact hz

/-! ## Components that own a cut -/

/-- Component `j` owns the cut `l`, and `e` is its other cut. -/
def Owns {V : Type} (port : Bool → V) (g : List (Bool ⊕ (Fin K × V))) (l j e : ℕ) : Prop :=
  ∃ w, owner port g l = some w ∧ pos w = j + 1 ∧ j < K ∧ ((l = j ∧ e = j + 1) ∨ (l = j + 1 ∧ e = j))

/-- Ownership is kept. -/
theorem Owns.append {V : Type} {port : Bool → V} {g : List (Bool ⊕ (Fin K × V))} {l j e : ℕ}
    (h : Owns port g l j e) (r) : Owns port (g ++ r) l j e := by
  obtain ⟨w, h1, h2⟩ := h
  exact ⟨w, owner_append h1 r, h2⟩

/-- An owner in a component gives the component and its other cut. -/
theorem owns_of {V : Type} {port : Bool → V} {g : List (Bool ⊕ (Fin K × V))} {l j : ℕ} {w}
    (h : owner port g l = some w) (hw : pos w = j + 1) (hj : j < K) : ∃ e, Owns port g l j e := by
  have := (owner_some h).2.2
  rcases this with h1 | h1
  · exact ⟨j, w, h, hw, hj, Or.inr ⟨by omega, rfl⟩⟩
  · exact ⟨j + 1, w, h, hw, hj, Or.inl ⟨by omega, rfl⟩⟩

/-- The component and its other cut are determined by the cut. -/
theorem Owns.unique {V : Type} {port : Bool → V} {g : List (Bool ⊕ (Fin K × V))} {l j e j' e' : ℕ}
    (h : Owns port g l j e) (h' : Owns port g l j' e') : j = j' ∧ e = e' := by
  obtain ⟨w, h1, h2, h3, h4⟩ := h
  obtain ⟨w', h1', h2', h3', h4'⟩ := h'
  rw [h1] at h1'
  obtain rfl := Option.some.inj h1'
  omega

/-- No component owns both its cuts. -/
theorem no_both (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) {j : ℕ} (hj : j < K) (h : Own G.port Es j (j + 1))
    (h' : Own G.port Es (j + 1) (j + 1)) : False := by
  obtain ⟨w, ho, hw⟩ := h
  obtain ⟨w', ho', hw'⟩ := h'
  obtain ⟨x, hx⟩ : ∃ x, comp j w = some x := Option.ne_none_iff_exists'.1 (fun h => (comp_eq_none hj).1 h hw)
  obtain ⟨x', hx'⟩ : ∃ x, comp j w' = some x := Option.ne_none_iff_exists'.1 (fun h => (comp_eq_none hj).1 h hw')
  exact owner_unique hV ho hx ho' hx'

/-- A component owns at most one cut. -/
theorem owns_inj (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) {l l' j e e' : ℕ}
    (h : Owns G.port Es.flatten l j e) (h' : Owns G.port Es.flatten l' j e') : l = l' := by
  obtain ⟨w, h1, h2, h3, h4⟩ := h
  obtain ⟨w', h1', h2', h3', h4'⟩ := h'
  rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h4' with ⟨h5, rfl⟩ | ⟨h5, rfl⟩
  · exact h5.symm
  · subst h5; exact (no_both hV h3 ⟨w, h1, h2⟩ ⟨w', h1', h2'⟩).elim
  · subst h5; exact (no_both hV h3 ⟨w', h1', h2'⟩ ⟨w, h1, h2⟩).elim
  · exact h5.symm

/-- Two owners do not have the same other cut. -/
theorem entry_inj (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) {l l' j j' e : ℕ}
    (h : Owns G.port Es.flatten l j e) (h' : Owns G.port Es.flatten l' j' e) : l = l' := by
  have key : ∀ j, j + 1 < K → Own G.port Es j (j + 1) → Own G.port Es (j + 2) (j + 2) → False := by
    intro j hj h1 h2
    by_cases h3 : Own G.port Es (j + 1) (j + 1)
    · exact no_both hV (by omega) h1 h3
    · exact no_both hV hj ((own_side G hC (by omega)).2 h3) h2
  obtain ⟨w, h1, h2, h3, h4⟩ := h
  obtain ⟨w', h1', h2', h3', h4'⟩ := h'
  rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h4' with ⟨rfl, h5⟩ | ⟨rfl, h5⟩
  · omega
  · subst h5; exact (key l (by omega) ⟨w, h1, h2⟩ ⟨w', h1', h2'⟩).elim
  · subst h5; exact (key l' (by omega) ⟨w', h1', h2'⟩ ⟨w, h1, h2⟩).elim
  · omega

/-- A component that owns a cut was entered through its other cut. -/
theorem entry_crossed {g : List (Bool ⊕ (Fin K × G.V))} (hg : g.IsChain (Flat G.Adj G.port)) {b : Bool}
    (hb : g.head? = some (Sum.inl b)) {l j e : ℕ} (h : Owns G.port g l j e) : 1 ≤ fcnt G e g := by
  classical
  obtain ⟨w, h1, h2, h3, h4⟩ := h
  obtain ⟨hw, -⟩ := owner_some h1
  obtain ⟨v, hv⟩ : ∃ v, g.find? (fun v => decide (pos v = j + 1)) = some v :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨w, hw, by simpa using h2⟩)
  obtain ⟨hpv, A, B, hAB, hA⟩ := List.find?_eq_some_iff_append.1 hv
  have hpv : pos v = j + 1 := by simpa using hpv
  have hA : ∀ a ∈ A, pos a ≠ j + 1 := fun a ha => by simpa using hA a ha
  obtain ⟨z, hzA, E, hE, hs⟩ := pred_step (Q := fun v : Bool ⊕ (Fin K × G.V) => pos v = j + 1) [g] (by
    intro E hE y hy
    obtain rfl : E = g := by simpa using hE
    rw [hb] at hy
    obtain rfl := Option.some.inj hy
    cases b <;> simp only [pos] <;> omega) A v B (by simpa using hAB) hpv
  rw [(by simpa using hE : E = g)] at hs
  have hz := hA z hzA
  have hadj : SAdj G.Adj G.port z v := by
    rcases hs.rel hg with h | ⟨b, b', rfl, rfl⟩
    · exact h
    · exfalso; cases b' <;> simp only [pos] at hpv <;> omega
  have hport := hadj.port_of_ne (by rw [hpv]; exact hz)
  have hpos := hadj.pos
  have hnl : ¬ atCut G.port l z := by
    intro hc
    have : ∃ y, A.find? (fun v => decide (atCut G.port l v)) = some y :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨z, hzA, by simpa using hc⟩)
    obtain ⟨y, hy⟩ := this
    unfold owner at h1
    rw [hAB, List.find?_append, hy] at h1
    obtain rfl := Option.some.inj h1
    exact hA y (List.mem_of_find?_eq_some hy) h2
  have hnl' : ¬ (pos z = l ∨ pos z = l + 1) := fun h => hnl ⟨hport.1, h⟩
  have hc : cross e z v := by unfold cross; omega
  refine le_trans (le_of_eq ?_) (le_stepSum _ g hs)
  exact (ite_eq_left ⟨hadj, hc⟩).symm

/-- If the walk is not in component `j` from the last node of `g` on, the payment for `j` is final. -/
theorem pay_final {g r : List (Bool ⊕ (Fin K × G.V))} {z : Bool ⊕ (Fin K × G.V)}
    {l j e : ℕ} (h : Owns G.port (g ++ [z]) l j e)
    (hr : ∀ v ∈ z :: r, pos v ≠ j + 1) : pay G l j (g ++ z :: r) = pay G l j (g ++ [z]) := by
  classical
  obtain ⟨w, h1, h2, h3, h4⟩ := h
  have e0 : g ++ z :: r = (g ++ [z]) ++ r := by simp
  have ho : owner G.port (g ++ z :: r) l = some w := by rw [e0]; exact owner_append h1 r
  have hn : ∀ v ∈ z :: r, comp j v = none := fun v hv => (comp_eq_none h3).2 (hr v hv)
  have hf : (g ++ z :: r).filterMap (comp j) = (g ++ [z]).filterMap (comp j) := by
    rw [e0, List.filterMap_append, List.filterMap_eq_nil_iff.2 (fun v hv => hn v (List.mem_cons_of_mem _ hv)),
      List.append_nil]
  have hW : compW G j (g ++ z :: r) = compW G j (g ++ [z]) := by
    funext u v; unfold compW; rw [hf]
  unfold pay
  congr 1
  · rw [hW, stepSum_split]
    have : stepSum (compW G j (g ++ [z])) (z :: r) = 0 := by
      rw [← stepSum_zero (M := ℝ) (z :: r)]
      refine stepSum_congr _ (fun u v hs => ?_)
      simp only [compW, hn u (step_both hs).1]
    rw [this, add_zero]
  · congr 2
    unfold fdear
    rw [ho, h1, stepSum_split]
    refine Nat.add_eq_left.2 ?_
    refine (stepSum_congr (g := fun _ _ => 0) _ (fun u v hs => ite_eq_right ?_)).trans (stepSum_zero _)
    rintro ⟨h5, h6, -⟩
    have k1 := hr u (step_both hs).1
    have k2 := hr v (step_both hs).2
    have k3 := h5.pos
    unfold cross at h6
    omega

/-- A component whose other cut is crossed only once pays `σ ω` more, inside or on dear links of its cut. -/
theorem owner_pays (h0 : 0 ≤ σ) (hω : 0 < ω) (hL : LoopPays G) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es)
    (hC : ∀ v, v ∈ Es.flatten) {l j e : ℕ} (h : Owns G.port Es.flatten l j e) (he : cnt e Es = 1) :
    a + σ * ω ≤ inside G Es j + σ * ω * dear G.port l Es := by
  classical
  obtain ⟨w, h1, h2, h3, h4⟩ := h
  have hV' := subs_valid hV j
  have hσω : 0 ≤ σ * ω := by positivity
  rcases Nat.eq_zero_or_pos (dear G.port l Es) with hd | hd
  · have hmem := subs_cover hC h3 (G.port false)
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, (subs j Es).flatten.head? = some x₀ := by
      cases h : (subs j Es).flatten with
      | nil => rw [h] at hmem; simp at hmem
      | cons a l => exact ⟨a, rfl⟩
    have h5 := owner_ends hV h4 ⟨w, h1, h2⟩ h3 hx₀ (g := fun y => if y = x₀ then 0 else 1) (by simp)
      (fun y => by split_ifs <;> omega)
    rw [hd, he] at h5
    have h6 : esum (endAt j (fun y => if y = x₀ then 0 else 1)) Es = 0 := by omega
    rw [← subs_ends hV] at h6
    have h7 : ∀ F ∈ subs j Es, F.head? = some x₀ ∧ F.getLast? = some x₀ := by
      intro F hF
      have := List.sum_eq_zero_iff.1 h6 _ (List.mem_map_of_mem hF)
      obtain ⟨-, -, ⟨b, hb⟩, b', hb'⟩ := hV' F hF
      rw [hb, hb'] at this ⊢
      simp only [Option.elim_some, Nat.add_eq_zero_iff, ite_eq_left_iff, one_ne_zero, imp_false, not_not] at this
      rw [this.1, this.2]; exact ⟨rfl, rfl⟩
    have h8 : Loop (subs j Es) := by
      constructor
      · exact List.Pairwise.isChain (List.pairwise_of_forall_mem_list
          (fun E hE F hF => by rw [(h7 E hE).2, (h7 F hF).1]))
      · cases hs : subs j Es with
        | nil => rfl
        | cons F Fs =>
          rw [hs] at h7
          have k := h7 _ (List.getLast_mem (List.cons_ne_nil F Fs))
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil F Fs)]
          simp only [List.head?_cons, Option.bind_some]
          rw [(h7 F (by simp)).1, k.2]
    have := hL _ hV' (subs_cover hC h3) h8
    rw [hd]
    simpa [inside] using this
  · have h5 := inside_ge G hV hC h3
    have h6 : (1 : ℝ) ≤ dear G.port l Es := by exact_mod_cast hd
    nlinarith

/-- **An unpaid component whose other cut is crossed once** excludes a second such cut on its other side: the walk would
have left the component for ever, and would have paid. -/
theorem unpaid_zone (h0 : 0 ≤ σ) (hω : 0 < ω) (hL : LoopPays G) (hK : 0 < K)
    (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) {g : List (Bool ⊕ (Fin K × G.V))}
    (hg : g <+: Es.flatten) (hne : g ≠ []) {l j e e' : ℕ} (h : Owns G.port g l j e)
    (hp : pay G l j g < a + σ * ω) (he : cnt e Es = 1) (he' : cnt e' Es = 1) (hc : 1 ≤ fcnt G e' g)
    (hz : (e < j + 1 ∧ j + 1 ≤ e' ∧ e' ≤ K) ∨ (e' < j + 1 ∧ j + 1 ≤ e ∧ e ≤ K)) : False := by
  have hch := flat_chain hV
  obtain ⟨r, hr⟩ := hg
  rcases List.eq_nil_or_concat g with rfl | ⟨g', z, rfl⟩
  · exact hne rfl
  rw [List.concat_eq_append] at *
  have hr' : g' ++ z :: r = Es.flatten := by rw [← hr]; simp
  rw [← hr'] at hch
  have hg' : (g' ++ [z]).IsChain (Flat G.Adj G.port) := hch.prefix ⟨r, by simp⟩
  obtain ⟨b, hb⟩ : ∃ b, (g' ++ [z]).head? = some (Sum.inl b) := by
    cases hE : Es with
    | nil => rw [hE] at hr'; simp at hr'
    | cons E Fs =>
      obtain ⟨h1, -, ⟨b, hb⟩, -⟩ := hV E (by rw [hE]; simp)
      refine ⟨b, ?_⟩
      have h2 : Es.flatten.head? = some (Sum.inl b) := by
        rw [hE, List.flatten_cons, List.head?_append_of_ne_nil _ h1, hb]
      rw [← h2, ← hr]; exact (List.head?_append_of_ne_nil _ (by simp)).symm
  have mono : ∀ e, fcnt G e (g' ++ [z]) ≤ fcnt G e (g' ++ z :: r) := by
    intro e
    have : g' ++ z :: r = (g' ++ [z]) ++ r := by simp
    rw [this]; exact stepSum_prefix_le_nat r _
  have f1 := fcnt_flat hK hV e
  have f2 := fcnt_flat hK hV e'
  rw [← hr', he] at f1
  rw [← hr', he'] at f2
  have m1 := mono e
  have m2 := mono e'
  have c1 := entry_crossed hg' hb h
  have hout : ∀ v ∈ z :: r, pos v ≠ j + 1 := by
    rcases hz with ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩
    · intro v hv h3
      exact zone_left hK (by omega : e < e') z3 hch hb (by omega) (by omega) f1 f2 v hv ⟨by omega, by omega⟩
    · intro v hv h3
      exact zone_left hK (by omega : e' < e) z3 hch hb (by omega) (by omega) f2 f1 v hv ⟨by omega, by omega⟩
  have k1 := pay_final h hout
  have h' : Owns G.port Es.flatten l j e := by rw [← hr]; exact h.append r
  have k2 := owner_pays h0 hω hL hV hC h' he
  rw [← pay_flat hK hV, ← hr', k1] at k2
  linarith

/-! ## Round trips in a component on the fixed path -/

/-- The visits of a walk to a component `q` that is entered and left, on each side `φ`, only at the port `π` of that
side: each visit starts where the last one ended. -/
theorem link_parts {α β : Type} (q : α → Option β) (φ : α → Bool) (π : Bool → β) (R : α → α → Prop)
    (h1 : ∀ u v, R u v → q u = none → q v = none → φ u = φ v)
    (h2 : ∀ u v y, R u v → q u = none → q v = some y → y = π (φ u))
    (h3 : ∀ u v x, R u v → q u = some x → q v = none → x = π (φ v)) : ∀ l : List α, l.IsChain R →
      (parts q l).IsChain (fun E F => E.getLast? = F.head?) ∧
      (∀ a, l.head? = some a → q a = none → ∀ E, (parts q l).head? = some E → E.head? = some (π (φ a))) ∧
      (∀ z, l.getLast? = some z → q z = none → ∀ E, (parts q l).getLast? = some E → E.getLast? = some (π (φ z))) ∧
      (∀ a z, l.head? = some a → l.getLast? = some z → q a = none → parts q l = [] → φ a = φ z)
  | [], _ => by simp [parts]
  | [a], _ => by
    cases h : q a with
    | none =>
      rw [parts_none h]
      refine ⟨by simp [parts], by simp [parts], by simp [parts], ?_⟩
      intro a' z ha hz _ _
      simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at ha hz
      rw [← ha, ← hz]
    | some x =>
      rw [parts_single h]
      refine ⟨by simp, ?_, ?_, by simp⟩
      · intro a' ha h'
        simp only [List.head?_cons, Option.some.injEq] at ha
        rw [← ha, h] at h'; simp at h'
      · intro a' ha h'
        simp only [List.getLast?_singleton, Option.some.injEq] at ha
        rw [← ha, h] at h'; simp at h'
  | a :: b :: l, hc => by
    obtain ⟨hab, hc'⟩ := List.isChain_cons_cons.1 hc
    obtain ⟨i1, i2, i3, i4⟩ := link_parts q φ π R h1 h2 h3 (b :: l) hc'
    have hlast : ∀ z, (a :: b :: l).getLast? = some z ↔ (b :: l).getLast? = some z := fun z => by
      rw [List.getLast?_cons_cons]
    cases h : q a with
    | none =>
      rw [parts_none h]
      refine ⟨i1, ?_, fun z hz => i3 z ((hlast z).1 hz), ?_⟩
      · intro a' ha _ E hE
        simp only [List.head?_cons, Option.some.injEq] at ha
        subst ha
        cases hb : q b with
        | none => rw [h1 a b hab h hb]; exact i2 b rfl hb E hE
        | some y =>
          obtain ⟨F, Fs, e1⟩ := parts_head hb l
          rw [e1] at hE
          simp only [List.head?_cons, Option.some.injEq] at hE
          rw [← hE, ← h2 a b y hab h hb]; rfl
      · intro a' z ha hz _ hE
        simp only [List.head?_cons, Option.some.injEq] at ha
        subst ha
        cases hb : q b with
        | none => rw [h1 a b hab h hb]; exact i4 b z rfl ((hlast z).1 hz) hb hE
        | some y =>
          obtain ⟨F, Fs, e1⟩ := parts_head hb l
          rw [e1] at hE; simp at hE
    | some x =>
      cases hb : q b with
      | none =>
        rw [parts_some_none h hb]
        have hx := h3 a b x hab h hb
        refine ⟨?_, ?_, ?_, by simp⟩
        · rw [List.isChain_cons]
          refine ⟨fun F hF => ?_, i1⟩
          rw [i2 b rfl hb F hF, hx]; rfl
        · intro a' ha h'
          simp only [List.head?_cons, Option.some.injEq] at ha
          rw [← ha, h] at h'; simp at h'
        · intro z hz hz' E hE
          have hz := (hlast z).1 hz
          cases hp : parts q (b :: l) with
          | nil =>
            rw [hp] at hE
            simp only [List.getLast?_singleton, Option.some.injEq] at hE
            rw [← hE, hx, i4 b z rfl hz hb hp]; rfl
          | cons F Fs =>
            refine i3 z hz hz' E ?_
            rw [hp] at hE ⊢
            simpa using hE
      | some y =>
        obtain ⟨E, Es, e1, e2⟩ := parts_some_some h hb l
        rw [e1] at i1 i3
        rw [e2]
        refine ⟨?_, ?_, ?_, by simp⟩
        · rw [List.isChain_cons] at i1 ⊢
          refine ⟨fun F hF => ?_, i1.2⟩
          rw [← i1.1 F hF, List.getLast?_cons_cons]
        · intro a' ha h'
          simp only [List.head?_cons, Option.some.injEq] at ha
          rw [← ha, h] at h'; simp at h'
        · intro z hz hz' F hF
          have i3 := i3 z ((hlast z).1 hz) hz'
          cases Es with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hF i3
            rw [← hF, List.getLast?_cons_cons]; exact i3 _ rfl
          | cons G' Gs => exact i3 F (by simpa using hF)

/-- The visits of two walks, if the first one ends outside. -/
theorem parts_append {α β : Type} (q : α → Option β) (F : List α) : ∀ E : List α,
    (∀ z, E.getLast? = some z → q z = none) → parts q (E ++ F) = parts q E ++ parts q F
  | [], _ => rfl
  | [a], h => by
    have ha := h a rfl
    rw [parts_none ha, List.singleton_append, parts_none ha]; simp [parts]
  | a :: b :: E, h => by
    have ih := parts_append q F (b :: E) (fun z hz => h z (by rw [List.getLast?_cons_cons]; exact hz))
    simp only [List.cons_append] at ih ⊢
    cases ha : q a with
    | none => rw [parts_none ha, parts_none ha, ih]
    | some x =>
      cases hb : q b with
      | none => rw [parts_some_none ha hb, parts_some_none ha hb, ih]; rfl
      | some y =>
        obtain ⟨E1, Es1, e1, e2⟩ := parts_some_some ha hb E
        obtain ⟨E2, Es2, e3, e4⟩ := parts_some_some ha hb (E ++ F)
        rw [e3, e1] at ih
        simp only [List.cons_append, List.cons.injEq, true_and] at ih
        rw [e4, e2, ih.1, ih.2]; rfl

/-- The excursions into a component are the visits of the concatenated walk. -/
theorem subs_eq_parts (j : ℕ) : ∀ Es : List (List (Bool ⊕ (Fin K × G.V))),
    Valid (SAdj G.Adj G.port) Sum.inl Es → subs j Es = parts (comp j) Es.flatten
  | [], _ => rfl
  | E :: Es, hV => by
    have ih := subs_eq_parts j Es (fun F hF => hV F (List.mem_cons_of_mem _ hF))
    obtain ⟨-, -, -, b, hb⟩ := hV E (by simp)
    unfold subs at ih ⊢
    rw [List.flatMap_cons, ih, List.flatten_cons, parts_append]
    intro z hz
    rw [hb] at hz
    rw [← Option.some.inj hz]; rfl

/-- The links of the fixed path: from the port `true` of one component to the port `false` of the next. -/
def PathLink {V : Type} (port : Bool → V) (u v : Bool ⊕ (Fin K × V)) : Prop :=
  ∃ l, (u = stand K port (fun _ => true) l ∧ v = stand K port (fun _ => false) (l + 1)) ∨
    (v = stand K port (fun _ => true) l ∧ u = stand K port (fun _ => false) (l + 1))

open Classical in
/-- The crossings of the cut `l` that do not use the fixed path. -/
noncomputable def offPath {V : Type} (port : Bool → V) (l : ℕ) (Es : List (List (Bool ⊕ (Fin K × V)))) : ℕ :=
  esum (fun u v => if cross l u v ∧ ¬ PathLink port u v then 1 else 0) Es

/-- At a crossing of the cut `l` the fixed path has the port `true` on the left and `false` on the right. -/
theorem pathLink_ports {V : Type} {port : Bool → V} {l : ℕ} (hl : l ≤ K) {u v : Bool ⊕ (Fin K × V)}
    (h : PathLink port u v) (hu : pos u = l) (hv : pos v = l + 1) :
    u = stand K port (fun _ => true) l ∧ v = stand K port (fun _ => false) (l + 1) := by
  have hle := pos_le (K := K) u
  have hle' := pos_le (K := K) v
  have hp : ∀ (d : ℕ → Bool) (k : ℕ), pos (stand K port d k) = min k (K + 1) := by
    intro d k
    rcases Nat.lt_or_ge (K + 1) k with hk | hk
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      have : ¬ i < K := by omega
      simp only [stand, this, dite_false, pos]; omega
    · rw [(stand_pos port d hk).1]; omega
  obtain ⟨m, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · have e1 := hp (fun _ => true) m
    have e2 := hp (fun _ => false) (m + 1)
    rw [← h1, hu] at e1
    rw [← h2, hv] at e2
    obtain rfl : m = l := by omega
    exact ⟨h1, h2⟩
  · have e1 := hp (fun _ => true) m
    have e2 := hp (fun _ => false) (m + 1)
    rw [← h1, hv] at e1
    rw [← h2, hu] at e2
    omega

/-- **A component between two cuts of the fixed path** pays `σ ω` more in a round trip, unless the walk leaves the path at
one of the two cuts. -/
theorem path_pays (hL : LoopPays G) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es)
    (hC : ∀ v, v ∈ Es.flatten) (hl : Loop Es) {j : ℕ} (hj : j < K) (h1 : offPath G.port j Es = 0)
    (h2 : offPath G.port (j + 1) Es = 0) : a + σ * ω ≤ inside G Es j := by
  classical
  refine hL _ (subs_valid hV j) (subs_cover hC hj) ?_
  -- all steps of the walk
  let R : Bool ⊕ (Fin K × G.V) → Bool ⊕ (Fin K × G.V) → Prop := fun u v => (∃ b, u = Sum.inl b ∧ v = Sum.inl b) ∨
    (SAdj G.Adj G.port u v ∧ (cross j u v → PathLink G.port u v) ∧ (cross (j + 1) u v → PathLink G.port u v))
  have hzero : ∀ l, offPath G.port l Es = 0 → ∀ E ∈ Es, ∀ u v, Step E u v → cross l u v → PathLink G.port u v := by
    intro l h E hE u v hs hc
    by_contra hn
    have := le_esum (fun u v => if cross l u v ∧ ¬ PathLink G.port u v then 1 else 0) hE hs
    unfold offPath at h
    rw [h, ite_eq_left ⟨hc, hn⟩] at this
    omega
  have chain_of : ∀ (P : Bool ⊕ (Fin K × G.V) → Bool ⊕ (Fin K × G.V) → Prop) (E : List (Bool ⊕ (Fin K × G.V))),
      (∀ u v, Step E u v → P u v) → E.IsChain P := by
    intro P E
    induction E with
    | nil => intro _; exact List.IsChain.nil
    | cons x E ih =>
      intro h
      cases E with
      | nil => exact List.IsChain.singleton x
      | cons y E =>
        exact List.isChain_cons_cons.2 ⟨h x y (step_cons_cons.2 (Or.inl ⟨rfl, rfl⟩)),
          ih (fun u v hs => h u v (step_cons_cons.2 (Or.inr hs)))⟩
  have hR : Es.flatten.IsChain R := by
    rw [List.isChain_flatten (fun h => (hV _ h).1 rfl)]
    refine ⟨fun E hE => chain_of R E (fun u v hs => Or.inr ⟨hs.rel (hV E hE).2.1,
      hzero j h1 E hE u v hs, hzero (j + 1) h2 E hE u v hs⟩), ?_⟩
    refine (hl.1).imp_of_mem_imp ?_
    intro E F hE hF h x hx y hy
    obtain ⟨-, -, -, b, hb⟩ := hV E hE
    rw [← h] at hy
    rw [hb] at hx hy
    exact Or.inl ⟨b, (Option.some.inj hx).symm, (Option.some.inj hy).symm⟩
  let φ : Bool ⊕ (Fin K × G.V) → Bool := fun u => decide (j + 1 < pos u)
  have hstand : ∀ (b : Bool) (u : Bool ⊕ (Fin K × G.V)) (x : G.V), comp j u = some x →
      u = stand K G.port (fun _ => b) (j + 1) → x = G.port b := by
    intro b u x hx hu
    obtain ⟨_, e⟩ := comp_eq_some.1 hx
    simp only [stand, hj, dite_true] at hu
    rw [e] at hu
    simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hu
    exact hu
  have symm : ∀ u v, PathLink G.port u v → PathLink (K := K) G.port v u := fun u v ⟨l, h⟩ => ⟨l, h.symm⟩
  -- a step between the component and its outside
  have hstep : ∀ u v x, (SAdj G.Adj G.port u v ∨ SAdj G.Adj G.port v u) → (cross j u v → PathLink G.port u v) →
      (cross (j + 1) u v → PathLink G.port u v) → comp j u = some x → comp j v = none → x = G.port (φ v) := by
    intro u v x hs c1 c2 hu hv
    have p1 := comp_pos hu
    have p2 := (comp_eq_none hj).1 hv
    have p3 : pos u = pos v ∨ pos u + 1 = pos v ∨ pos v + 1 = pos u := by
      rcases hs with hs | hs <;> have := hs.pos <;> omega
    rcases Nat.lt_or_ge (j + 1) (pos v) with h | h
    · have := pathLink_ports (by omega : j + 1 ≤ K) (c2 (by unfold cross; omega)) p1 (by omega)
      have e : φ v = true := decide_eq_true h
      rw [e]; exact hstand true u x hu this.1
    · have := pathLink_ports (by omega : j ≤ K) (symm _ _ (c1 (by unfold cross; omega))) (by omega) p1
      have e : φ v = false := decide_eq_false (by omega)
      rw [e]; exact hstand false u x hu this.2
  have cs : ∀ l (u v : Bool ⊕ (Fin K × G.V)), cross l v u → cross l u v := by
    intro l u v h; unfold cross at h ⊢; omega
  obtain ⟨g1, g2, g3, -⟩ := link_parts (comp j) φ G.port R (by
      rintro u v (⟨b, rfl, rfl⟩ | ⟨hs, -, -⟩) hu hv
      · rfl
      · have p1 := (comp_eq_none hj).1 hu
        have p2 := (comp_eq_none hj).1 hv
        have p3 := hs.pos
        show decide _ = decide _
        rw [decide_eq_decide]; omega) (by
      rintro u v y (⟨b, rfl, rfl⟩ | ⟨hs, c1, c2⟩) hu hv
      · simp [comp] at hv
      · exact hstep v u y (Or.inr hs) (fun h => symm _ _ (c1 (cs _ _ _ h))) (fun h => symm _ _ (c2 (cs _ _ _ h))) hv hu) (by
      rintro u v x (⟨b, rfl, rfl⟩ | ⟨hs, c1, c2⟩) hu hv
      · simp [comp] at hu
      · exact hstep u v x (Or.inl hs) c1 c2 hu hv) Es.flatten hR
  rw [← subs_eq_parts j Es hV] at g1 g2 g3
  refine ⟨g1, ?_⟩
  -- the ends
  have hne : Es ≠ [] := by
    rintro rfl; exact absurd (hC (Sum.inl false)) (by simp)
  have hsne : subs j Es ≠ [] := by
    intro h; have := subs_cover hC hj (G.port false); rw [h] at this; simp at this
  obtain ⟨-, -, ⟨b, hb⟩, -⟩ := hV _ (List.head_mem hne)
  obtain ⟨n1, -, -, b', hb'⟩ := hV _ (List.getLast_mem hne)
  have hbb : b = b' := by
    have := hl.2
    rw [List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne] at this
    simp only [Option.bind_some] at this
    rw [hb, hb'] at this
    simpa using this
  have f1 : Es.flatten.head? = some (Sum.inl b) := by
    cases Es with
    | nil => exact absurd rfl hne
    | cons E Fs =>
      rw [List.flatten_cons, List.head?_append_of_ne_nil _ (hV E (by simp)).1]; exact hb
  have f2 : Es.flatten.getLast? = some (Sum.inl b') := by
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    rw [List.flatten_append, List.flatten_singleton, List.getLast?_append_of_ne_nil _ n1]; exact hb'
  rw [List.head?_eq_some_head hsne, List.getLast?_eq_some_getLast hsne]
  simp only [Option.bind_some]
  rw [g2 _ f1 rfl _ (List.head?_eq_some_head hsne), g3 _ f2 rfl _ (List.getLast?_eq_some_getLast hsne), hbb]

/-! ## The weights and the cost -/

variable (G) in
open Classical in
/-- **The links of the new level**: on the fixed path only the links of the path are cheap; before, the rule of
`EstimatesLower`. -/
noncomputable def memLink (m : ℕ) (h : List (Bool ⊕ (Fin K × G.V))) (u v : Bool ⊕ (Fin K × G.V)) : ℝ :=
  if onPath G m (min (pos u) (pos v)) h then (if PathLink G.port u v then ω else (1 + σ) * ω)
  else linkW σ ω G.port h u v

variable (G) in
/-- The true weights of the new level after the walk `h`. -/
noncomputable def memW (m : ℕ) (h : List (Bool ⊕ (Fin K × G.V))) : Bool ⊕ (Fin K × G.V) → Bool ⊕ (Fin K × G.V) → ℝ :=
  glue (fun j => G.W (h.filterMap (comp j))) (memLink G m h) ω

variable (G) in
open Classical in
/-- The dear crossings of the cut `l`. -/
noncomputable def costly (m l : ℕ) (Es : List (List (Bool ⊕ (Fin K × G.V)))) : ℕ :=
  if onPath G m l Es.flatten then offPath G.port l Es else dear G.port l Es

/-- The weight of an edge, split into components and cuts. -/
theorem glue_split {V : Type} {Adj : V → V → Prop} {port : Bool → V} (g : ℕ → V → V → ℝ)
    (f : Bool ⊕ (Fin K × V) → Bool ⊕ (Fin K × V) → ℝ) (ω : ℝ) {u v : Bool ⊕ (Fin K × V)} (huv : SAdj Adj port u v) :
    glue g f ω u v = (∑ j ∈ Finset.range K, match comp j u, comp j v with
        | some x, some y => g j x y
        | _, _ => 0) + ∑ l ∈ Finset.range (K + 1), if cross l u v then f u v else 0 := by
  by_cases hp : pos u = pos v
  · rcases huv with ⟨i, x, y, rfl, rfl, -⟩ | ⟨-, -, h⟩
    · rw [Finset.sum_eq_single i.val, Finset.sum_eq_zero, add_zero]
      · simp [comp, glue, pos]
      · intro l _
        rw [ite_eq_right (by simp [cross, pos])]
      · intro j _ hj
        simp [comp, Ne.symm hj]
      · intro h; exact absurd (Finset.mem_range.2 i.2) h
    · omega
  · have hg : glue g f ω u v = f u v := by unfold glue; rw [ite_eq_right hp]
    rw [hg, Finset.sum_eq_zero, zero_add, Finset.sum_eq_single (min (pos u) (pos v))]
    · have := huv.pos
      rw [ite_eq_left]; unfold cross; omega
    · intro l _ hl
      have := huv.pos
      rw [ite_eq_right]; unfold cross; omega
    · intro h
      have h1 := pos_le u
      have h2 := pos_le v
      exact absurd (Finset.mem_range.2 (by omega)) h
    · intro j _
      cases hu : comp j u with
      | none => rfl
      | some x =>
        cases hv : comp j v with
        | none => rfl
        | some y => exact absurd ((comp_pos hu).trans (comp_pos hv).symm) hp

/-- The cost: inside the components, `ω` per crossing of a cut, and `σ ω` more per dear crossing. -/
theorem cost_eq (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (m : ℕ) :
    esum (memW G m Es.flatten) Es = ∑ j ∈ Finset.range K, inside G Es j +
      ∑ l ∈ Finset.range (K + 1), (ω * cnt l Es + σ * ω * costly G m l Es) := by
  classical
  unfold memW
  rw [esum_congr Es (fun E hE u v hs => glue_split _ _ ω (hs.rel (hV E hE).2.1)), esum_add, esum_sum, esum_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold inside
    rw [subs_flatten]
    refine subs_esum j _ ?_ ?_ Es
    · intro a b x y ha hb; simp only [ha, hb]
    · rintro a b (h | h)
      · simp only [h]
      · simp only [h]; split <;> simp_all
  · refine Finset.sum_congr rfl (fun l _ => ?_)
    by_cases hD : onPath G m l Es.flatten
    · have e : costly G m l Es = offPath G.port l Es := ite_eq_left hD
      rw [e]
      unfold cnt offPath
      rw [← esum_ite, ← esum_ite, ← esum_add]
      refine esum_congr Es (fun E hE u v hs => ?_)
      by_cases hx : cross l u v
      · have h1 := (hs.rel (hV E hE).2.1).pos
        have h2 := hx
        unfold cross at h2
        have h3 : min (pos u) (pos v) = l := by omega
        rw [ite_eq_left hx, ite_eq_left hx]
        unfold memLink
        rw [h3, ite_eq_left hD]
        by_cases ho : PathLink G.port u v
        · rw [ite_eq_left ho, ite_eq_right (fun h => h.2 ho), add_zero]
        · rw [ite_eq_right ho, ite_eq_left ⟨hx, ho⟩]; ring
      · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right (fun h => hx h.1), add_zero]
    · have e : costly G m l Es = dear G.port l Es := ite_eq_right hD
      rw [e, ← cutW_eq G hV]
      unfold cutW
      refine esum_congr Es (fun E hE u v hs => ?_)
      by_cases hx : cross l u v
      · have h1 := (hs.rel (hV E hE).2.1).pos
        have h2 := hx
        unfold cross at h2
        have h3 : min (pos u) (pos v) = l := by omega
        rw [ite_eq_left hx, ite_eq_left hx, SW_of_ne G _ (cross_ne G hx)]
        unfold memLink
        rw [h3, ite_eq_right hD]
      · rw [ite_eq_right hx, ite_eq_right hx]

/-! ## Counting -/

/-- The component and the other cut, as functions of the cut. -/
theorem owner_maps {V : Type} (port : Bool → V) (h : List (Bool ⊕ (Fin K × V))) :
    ∃ J E : ℕ → ℕ, ∀ l j e, Owns port h l j e → J l = j ∧ E l = e := by
  classical
  refine ⟨fun l => if h' : ∃ j e, Owns port h l j e then h'.choose else 0,
    fun l => if h' : ∃ j e, Owns port h l j e then h'.choose_spec.choose else 0, fun l j e hl => ?_⟩
  have h' : ∃ j e, Owns port h l j e := ⟨j, e, hl⟩
  simp only [h', dite_true]
  exact h'.choose_spec.choose_spec.unique hl

/-- Sums over disjoint sets of components. -/
theorem charge {X : ℕ → ℝ} {S Q : Finset ℕ} {J : ℕ → ℕ} (hX : ∀ j ∈ Finset.range K, a ≤ X j)
    (hJ : Set.InjOn J S) (hJK : ∀ l ∈ S, J l ∈ Finset.range K) (hQ : Q ⊆ Finset.range K) (hd : ∀ l ∈ S, J l ∉ Q) :
    K * a + ∑ l ∈ S, (X (J l) - a) + ∑ j ∈ Q, (X j - a) ≤ ∑ j ∈ Finset.range K, X j := by
  classical
  have h1 : Disjoint (S.image J) Q := by
    rw [Finset.disjoint_left]
    intro j hj
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hj
    exact hd l hl
  have h2 : S.image J ∪ Q ⊆ Finset.range K := by
    refine Finset.union_subset (fun j hj => ?_) hQ
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hj
    exact hJK l hl
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => X j - a) h2
    (fun j hj _ => sub_nonneg.2 (hX j hj))
  rw [Finset.sum_union h1, Finset.sum_image hJ, Finset.sum_sub_distrib (s := Finset.range K)] at h3
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
  linarith

/-- **What is paid above `a` per component**: `σ ω` for each paying owner, and half of it for each component on the fixed
path. -/
theorem gain (h0 : 0 ≤ σ) (hω : 0 < ω) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) {m : ℕ}
    (S Q : Finset ℕ)
    (hS : ∀ l ∈ S, l ≤ K ∧ ¬ onPath G m l Es.flatten ∧ ∃ j e, Owns G.port Es.flatten l j e ∧
      a + σ * ω ≤ inside G Es j + σ * ω * dear G.port l Es)
    (hQ : ∀ j ∈ Q, j < K ∧ onPath G m j Es.flatten ∧ onPath G m (j + 1) Es.flatten ∧
      a + σ * ω ≤ inside G Es j + σ * ω * (offPath G.port j Es + offPath G.port (j + 1) Es)) :
    K * a + σ * ω * (S.card + Q.card / 2) ≤ ∑ j ∈ Finset.range K, inside G Es j +
      ∑ l ∈ Finset.range (K + 1), σ * ω * costly G m l Es := by
  classical
  obtain ⟨J, E, hJE⟩ := owner_maps G.port Es.flatten
  have hq : 0 ≤ σ * ω := by positivity
  have hS' : ∀ l ∈ S, ∃ e, Owns G.port Es.flatten l (J l) e ∧
      a + σ * ω ≤ inside G Es (J l) + σ * ω * dear G.port l Es := by
    intro l hl
    obtain ⟨-, -, j, e, h1, h2⟩ := hS l hl
    rw [(hJE l j e h1).1]; exact ⟨e, h1, h2⟩
  have i1 := charge (a := a) (K := K) (X := inside G Es) (S := S) (Q := Q) (J := J)
    (fun j hj => inside_ge G hV hC (Finset.mem_range.1 hj)) (by
      intro l hl l' hl' h
      obtain ⟨e, h1, -⟩ := hS' l hl
      obtain ⟨e', h2, -⟩ := hS' l' hl'
      have h : J l = J l' := h
      rw [h] at h1
      exact owns_inj hV h1 h2) (by
      intro l hl
      obtain ⟨e, ⟨w, -, -, h, -⟩, -⟩ := hS' l hl
      exact Finset.mem_range.2 h) (fun j hj => Finset.mem_range.2 (hQ j hj).1) (by
      intro l hl hj
      obtain ⟨e, ⟨w, -, -, -, h⟩, -⟩ := hS' l hl
      obtain ⟨-, h1, h2, -⟩ := hQ _ hj
      have h3 := (hS l hl).2.1
      rcases h with ⟨h, -⟩ | ⟨h, -⟩
      · rw [← h] at h1; exact h3 h1
      · rw [← h] at h2; exact h3 h2)
  let D := (Finset.range (K + 1)).filter (fun l => onPath G m l Es.flatten)
  have hSD : Disjoint S D := Finset.disjoint_left.2 (fun l hl h => (hS l hl).2.1 (Finset.mem_filter.1 h).2)
  have i2 : ∑ l ∈ S, σ * ω * (dear G.port l Es : ℝ) + ∑ l ∈ D, σ * ω * (offPath G.port l Es : ℝ) ≤
      ∑ l ∈ Finset.range (K + 1), σ * ω * (costly G m l Es : ℝ) := by
    have e1 : ∑ l ∈ S, σ * ω * (dear G.port l Es : ℝ) = ∑ l ∈ S, σ * ω * (costly G m l Es : ℝ) :=
      Finset.sum_congr rfl (fun l hl => by unfold costly; rw [ite_eq_right (hS l hl).2.1])
    have e2 : ∑ l ∈ D, σ * ω * (offPath G.port l Es : ℝ) = ∑ l ∈ D, σ * ω * (costly G m l Es : ℝ) :=
      Finset.sum_congr rfl (fun l hl => by unfold costly; rw [ite_eq_left (Finset.mem_filter.1 hl).2])
    rw [e1, e2, ← Finset.sum_union hSD]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset (fun l hl => ?_) (Finset.filter_subset _ _))
      (fun l _ _ => by positivity)
    have := (hS l hl).1
    exact Finset.mem_range.2 (by omega)
  have i3 : ∑ _l ∈ S, σ * ω ≤ ∑ l ∈ S, ((inside G Es (J l) - a) + σ * ω * (dear G.port l Es : ℝ)) :=
    Finset.sum_le_sum (fun l hl => by obtain ⟨e, -, h⟩ := hS' l hl; linarith)
  have i4 : ∑ _j ∈ Q, σ * ω ≤ ∑ j ∈ Q, ((inside G Es j - a) + (σ * ω * (offPath G.port j Es : ℝ) +
      σ * ω * (offPath G.port (j + 1) Es : ℝ))) :=
    Finset.sum_le_sum (fun j hj => by have := (hQ j hj).2.2.2; linarith)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at i3
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_add_distrib] at i4
  have i5 : ∑ j ∈ Q, σ * ω * (offPath G.port j Es : ℝ) ≤ ∑ l ∈ D, σ * ω * (offPath G.port l Es : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun l _ _ => by positivity)
    have := hQ j hj
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), this.2.1⟩
  have i6 : ∑ j ∈ Q, σ * ω * (offPath G.port (j + 1) Es : ℝ) ≤ ∑ l ∈ D, σ * ω * (offPath G.port l Es : ℝ) := by
    rw [← Finset.sum_image (f := fun l => σ * ω * (offPath G.port l Es : ℝ)) (g := fun j => j + 1)
      (fun x _ y _ h => Nat.succ_injective h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) (fun l _ _ => by positivity)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hl
    have := hQ j hj
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), this.2.2.1⟩
  have i7 : 0 ≤ ∑ j ∈ Q, (inside G Es j - a) :=
    Finset.sum_nonneg (fun j hj => sub_nonneg.2 (inside_ge G hV hC (hQ j hj).1))
  linarith

variable (Es) in
/-- The cuts that are crossed at least three times. -/
def thrice : Finset ℕ := (Finset.range (K + 1)).filter (fun l => 3 ≤ cnt l Es)

/-- Among cuts with owners, the other cut is crossed once for all but as many as there are cuts crossed three times. -/
theorem card_once (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten)
    (hodd : ∀ l, l ≤ K → cnt l Es % 2 = 1) {E : ℕ → ℕ} (B : Finset ℕ)
    (hB : ∀ l ∈ B, ∃ j, Owns G.port Es.flatten l j (E l)) :
    B.card ≤ (B.filter (fun l => cnt (E l) Es = 1)).card + (thrice Es).card := by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := B) (fun l => cnt (E l) Es = 1)]
  refine Nat.add_le_add_left (Finset.card_le_card_of_injOn E (fun l hl => ?_) (fun l hl l' hl' h => ?_)) _
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl
    obtain ⟨j, w, -, -, h3, h4⟩ := hB l h1
    have h5 : E l ≤ K := by omega
    have := hodd _ h5
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩
  · obtain ⟨j, h1⟩ := hB l (Finset.mem_filter.1 hl).1
    obtain ⟨j', h2⟩ := hB l' (Finset.mem_filter.1 hl').1
    have h : E l = E l' := h
    rw [h] at h1
    exact entry_inj hV hC h1 h2

/-- An unpaid cut has an owner in a component. -/
theorem unpaid_owns {g : List (Bool ⊕ (Fin K × G.V))} {l : ℕ} (hl : l ∈ unpaid G g) :
    ∃ j e, Owns G.port g l j e ∧ pay G l j g < a + σ * ω := by
  classical
  unfold unpaid at hl
  obtain ⟨-, w, j, h1, h2, h3, h4⟩ := Finset.mem_filter.1 hl
  obtain ⟨e, he⟩ := owns_of h1 h2 h3
  exact ⟨j, e, he, h4⟩

/-- **Every unpaid cut but two costs a cut that is crossed three times**, if the walk ends at the other port. -/
theorem unpaid_le (h0 : 0 ≤ σ) (hω : 0 < ω) (hL : LoopPays G) (hK : 0 < K)
    (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) (hodd : ∀ l, l ≤ K → cnt l Es % 2 = 1)
    {g : List (Bool ⊕ (Fin K × G.V))} (hg : g <+: Es.flatten) (hne : g ≠ []) :
    (unpaid G g).card ≤ (thrice Es).card + 2 := by
  classical
  obtain ⟨J, E, hJE⟩ := owner_maps G.port Es.flatten
  have hU : ∀ l ∈ unpaid G g, Owns G.port g l (J l) (E l) ∧ pay G l (J l) g < a + σ * ω := by
    intro l hl
    obtain ⟨j, e, h1, h2⟩ := unpaid_owns hl
    obtain ⟨r, hr⟩ := hg
    have h3 := h1.append r
    rw [hr] at h3
    obtain ⟨h4, h5⟩ := hJE l j e h3
    rw [h4, h5]; exact ⟨h1, h2⟩
  have hU' : ∀ l ∈ unpaid G g, ∃ j, Owns G.port Es.flatten l j (E l) := by
    intro l hl
    obtain ⟨r, hr⟩ := hg
    have h3 := (hU l hl).1.append r
    rw [hr] at h3
    exact ⟨_, h3⟩
  have h1 := card_once hV hC hodd (unpaid G g) hU'
  -- the beginning of the walk
  obtain ⟨b, hb⟩ : ∃ b, g.head? = some (Sum.inl b) := by
    cases hE : Es with
    | nil => rw [hE] at hC; exact absurd (hC (Sum.inl false)) (by simp)
    | cons E Fs =>
      obtain ⟨h1, -, ⟨b, hb⟩, -⟩ := hV E (by rw [hE]; simp)
      refine ⟨b, ?_⟩
      have h2 : Es.flatten.head? = some (Sum.inl b) := by
        rw [hE, List.flatten_cons, List.head?_append_of_ne_nil _ h1, hb]
      obtain ⟨r, hr⟩ := hg
      rw [← h2, ← hr]; exact (List.head?_append_of_ne_nil _ hne).symm
  have hgc : g.IsChain (Flat G.Adj G.port) := (flat_chain hV).prefix hg
  have hc : ∀ l ∈ unpaid G g, 1 ≤ fcnt G (E l) g := fun l hl => entry_crossed hgc hb (hU l hl).1
  have key : ∀ l ∈ unpaid G g, ∀ l' ∈ unpaid G g, cnt (E l) Es = 1 → cnt (E l') Es = 1 →
      ((E l < J l + 1 ∧ J l + 1 ≤ E l' ∧ E l' ≤ K) ∨ (E l' < J l + 1 ∧ J l + 1 ≤ E l ∧ E l ≤ K)) → False :=
    fun l hl l' hl' h h' hz =>
      unpaid_zone h0 hω hL hK hV hC hg hne (hU l hl).1 (hU l hl).2 h h' (hc l' hl') hz
  let A := (unpaid G g).filter (fun l => cnt (E l) Es = 1)
  have hA : A.card ≤ 2 := by
    rw [← Finset.card_filter_add_card_filter_not (s := A) (fun l => l = J l + 1)]
    have c1 : (A.filter (fun l => l = J l + 1)).card ≤ 1 := by
      rw [Finset.card_le_one]
      have hlt : ∀ l ∈ A.filter (fun l => l = J l + 1), ∀ l' ∈ A.filter (fun l => l = J l + 1), ¬ l < l' := by
        intro l hl l' hl' hlt
        obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hl
        obtain ⟨h4, h5⟩ := Finset.mem_filter.1 h2
        obtain ⟨h2', h3'⟩ := Finset.mem_filter.1 hl'
        obtain ⟨h4', h5'⟩ := Finset.mem_filter.1 h2'
        obtain ⟨⟨w, -, -, k1, k2⟩, -⟩ := hU l h4
        obtain ⟨⟨w', -, -, k1', k2'⟩, -⟩ := hU l' h4'
        exact key l h4 l' h4' h5 h5' (Or.inl (by omega))
      intro l hl l' hl'
      have := hlt l hl l' hl'
      have := hlt l' hl' l hl
      omega
    have c2 : (A.filter (fun l => ¬ l = J l + 1)).card ≤ 1 := by
      rw [Finset.card_le_one]
      have hlt : ∀ l ∈ A.filter (fun l => ¬ l = J l + 1), ∀ l' ∈ A.filter (fun l => ¬ l = J l + 1), ¬ l < l' := by
        intro l hl l' hl' hlt
        obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hl
        obtain ⟨h4, h5⟩ := Finset.mem_filter.1 h2
        obtain ⟨h2', h3'⟩ := Finset.mem_filter.1 hl'
        obtain ⟨h4', h5'⟩ := Finset.mem_filter.1 h2'
        obtain ⟨⟨w, -, -, k1, k2⟩, -⟩ := hU l h4
        obtain ⟨⟨w', -, -, k1', k2'⟩, -⟩ := hU l' h4'
        exact key l' h4' l h4 h5' h5 (Or.inr (by omega))
      intro l hl l' hl'
      have := hlt l hl l' hl'
      have := hlt l' hl' l hl
      omega
    omega
  have : (A.card : ℕ) = ((unpaid G g).filter (fun l => cnt (E l) Es = 1)).card := rfl
  omega

/-- All cuts but the first and the last one have an owner in a component. -/
theorem inner_owns (hC : ∀ v, v ∈ Es.flatten) {l : ℕ} (h1 : 1 ≤ l) (h2 : l < K) :
    ∃ j e, Owns G.port Es.flatten l j e := by
  have h3 := own_side G hC (K := K) (l := l) (by omega)
  by_cases h : Own G.port Es l l
  · obtain ⟨w, ho, hw⟩ := h
    obtain ⟨e, he⟩ := owns_of (j := l - 1) ho (by omega) (by omega)
    exact ⟨_, e, he⟩
  · obtain ⟨w, ho, hw⟩ := h3.2 h
    obtain ⟨e, he⟩ := owns_of (j := l) ho (by omega) (by omega)
    exact ⟨_, e, he⟩

/-! ## The two bounds of the new level -/

/-- **Every covering set of excursions** pays `a + (1 + σ) ω` per component. -/
theorem level_any (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (hω : 0 < ω) (hL : LoopPays G) (hK : 0 < K) {m : ℕ} (hm : 0 < m)
    (hmK : σ * K + 3 ≤ 2 * m) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) :
    K * (a + (1 + σ) * ω) ≤ esum (memW G m Es.flatten) Es := by
  classical
  have hq : 0 ≤ σ * ω := by positivity
  rw [cost_eq hV, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcast : ∑ l ∈ Finset.range (K + 1), (cnt l Es : ℝ) = ((∑ l ∈ Finset.range (K + 1), cnt l Es : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hcast]
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨N, hN⟩ := cnt_parity hV
  rcases Nat.mod_two_eq_zero_or_one N with hN2 | hN2
  · have h2 := even_sum (K := K) (fun l => cnt l Es) (fun l hl => by rw [hN l hl, hN2])
      (fun l l' hl hl' h => cnt_zero hV hC (G.port false) hl' hl h.1 h.2)
    have h2 : (2 * K : ℝ) ≤ ((∑ l ∈ Finset.range (K + 1), cnt l Es : ℕ) : ℝ) := by exact_mod_cast h2
    have h3 := gain h0 hω hV hC (m := m) ∅ ∅ (by simp) (by simp)
    simp only [Finset.card_empty, Nat.cast_zero, zero_div, add_zero, mul_zero] at h3
    have h4 := mul_le_mul_of_nonneg_left h2 hω.le
    have h5 : 0 ≤ (1 - σ) * (ω * K) := by
      have : 0 ≤ 1 - σ := by linarith
      positivity
    nlinarith
  · have hodd : ∀ l, l ≤ K → cnt l Es % 2 = 1 := fun l hl => by rw [hN l hl, hN2]
    -- the number of crossings
    have h2 : (K + 1) + 2 * (thrice Es).card ≤ ∑ l ∈ Finset.range (K + 1), cnt l Es := by
      have : ∑ l ∈ Finset.range (K + 1), (1 + if 3 ≤ cnt l Es then 2 else 0) ≤ ∑ l ∈ Finset.range (K + 1), cnt l Es := by
        refine Finset.sum_le_sum (fun l hl => ?_)
        have := hodd l (by have := Finset.mem_range.1 hl; omega)
        split_ifs <;> omega
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.card_range] at this
      simp only [smul_eq_mul, mul_one] at this
      unfold thrice
      omega
    have h2 : ((K : ℝ) + 1) + 2 * (thrice Es).card ≤ ((∑ l ∈ Finset.range (K + 1), cnt l Es : ℕ) : ℝ) := by
      exact_mod_cast h2
    have h4 := mul_le_mul_of_nonneg_left h2 hω.le
    obtain ⟨J, E, hJE⟩ := owner_maps G.port Es.flatten
    -- a set of owners
    have main : ∀ B : Finset ℕ, (∀ l ∈ B, l ≤ K ∧ ¬ onPath G m l Es.flatten ∧ ∃ j e, Owns G.port Es.flatten l j e) →
        K * a + σ * ω * (B.card - (thrice Es).card) ≤ ∑ j ∈ Finset.range K, inside G Es j +
          ∑ l ∈ Finset.range (K + 1), σ * ω * costly G m l Es := by
      intro B hB
      have hB' : ∀ l ∈ B, ∃ j, Owns G.port Es.flatten l j (E l) := by
        intro l hl
        obtain ⟨-, -, j, e, h⟩ := hB l hl
        rw [(hJE l j e h).2]; exact ⟨j, h⟩
      have k1 := card_once hV hC hodd B hB'
      have k2 := gain h0 hω hV hC (m := m) (B.filter (fun l => cnt (E l) Es = 1)) ∅ (by
        intro l hl
        obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hl
        obtain ⟨j, hj⟩ := hB' l h5
        exact ⟨(hB l h5).1, (hB l h5).2.1, j, _, hj, owner_pays h0 hω hL hV hC hj h6⟩) (by simp)
      have k1 : (B.card : ℝ) ≤ (B.filter (fun l => cnt (E l) Es = 1)).card + (thrice Es).card := by exact_mod_cast k1
      have k3 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.2 k1) hq
      simp only [Finset.card_empty, Nat.cast_zero, zero_div, add_zero] at k2
      linarith
    by_cases hex : ∃ g, g <+: Es.flatten ∧ m ≤ (unpaid G g).card
    · obtain ⟨g, g1, g2, g3, -, g5⟩ := first_unpaid h0 hω hm (flat_chain hV) hex
      have k1 := main (unpaid G g) (by
        intro l hl
        obtain ⟨j, e, h5, -⟩ := unpaid_owns hl
        refine ⟨by unfold unpaid at hl; have := Finset.mem_range.1 (Finset.mem_filter.1 hl).1; omega, fun h => ?_, j, e, ?_⟩
        · obtain ⟨w, h6, -⟩ := h5
          obtain ⟨h7, h8⟩ := owner_some h6
          exact (g5 l).1 h w h7 h8
        · obtain ⟨r, hr⟩ := g1
          rw [← hr]; exact h5.append r)
      have k2 := unpaid_le h0 hω hL hK hV hC hodd g1 g2
      have k2 : ((unpaid G g).card : ℝ) ≤ (thrice Es).card + 2 := by exact_mod_cast k2
      have g3 : (m : ℝ) ≤ (unpaid G g).card := by exact_mod_cast g3
      -- `2 T + σ (U - T) ≥ 2 m - 4 + 2 σ ≥ σ K - 1`
      have k3 : σ * K - 1 ≤ 2 * ((thrice Es).card : ℝ) + σ * ((unpaid G g).card - (thrice Es).card) := by
        nlinarith [mul_le_mul_of_nonneg_left k2 (by linarith : (0 : ℝ) ≤ 2 - σ)]
      have k4 := mul_le_mul_of_nonneg_left k3 hω.le
      nlinarith
    · have hD : ∀ l, ¬ onPath G m l Es.flatten := fun l ⟨g, h5, h6, _⟩ => hex ⟨g, h5, h6⟩
      have k1 := main (Finset.Ico 1 K) (by
        intro l hl
        obtain ⟨h5, h6⟩ := Finset.mem_Ico.1 hl
        exact ⟨by omega, hD l, inner_owns hC h5 h6⟩)
      rw [Nat.card_Ico, Nat.cast_sub hK, Nat.cast_one] at k1
      have k5 : (0 : ℝ) ≤ (thrice Es).card := Nat.cast_nonneg _
      have k6 : 0 ≤ ω * ((2 - σ) * (thrice Es).card + (1 - σ)) := by
        have : 0 ≤ 1 - σ := by linarith
        have : 0 ≤ 2 - σ := by linarith
        positivity
      nlinarith

/-- A round trip crosses every cut an even number of times. -/
theorem loop_even (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) (hl : Loop Es) (l : ℕ) :
    cnt l Es % 2 = 0 := by
  classical
  have hne : Es ≠ [] := by
    rintro rfl; exact absurd (hC (Sum.inl false)) (by simp)
  have e1 : cnt l Es = stepSum (fun u v : Bool ⊕ (Fin K × G.V) => if (pos u ≤ l ∧ ¬ pos v ≤ l) ∨
      (pos v ≤ l ∧ ¬ pos u ≤ l) then 1 else 0) Es.flatten := by
    rw [flat_sum _ Es (fun E hE => (hV E hE).1)]
    · rfl
    · refine hl.1.imp ?_
      intro E F h u v hu hv
      rw [← h, hu] at hv
      obtain rfl := Option.some.inj hv
      simp
  have f1 : Es.flatten.head? = Es.head?.bind List.head? := by
    cases Es with
    | nil => rfl
    | cons E Fs => rw [List.flatten_cons, List.head?_append_of_ne_nil _ (hV E (by simp)).1]; rfl
  have f2 : Es.flatten.getLast? = Es.getLast?.bind List.getLast? := by
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    rw [List.flatten_append, List.flatten_singleton,
      List.getLast?_append_of_ne_nil _ (hV _ (List.getLast_mem hne)).1, List.getLast?_eq_some_getLast hne]
    rfl
  obtain ⟨x, hx⟩ : ∃ x, Es.flatten.head? = some x := by
    cases h : Es.flatten with
    | nil => have := hC (Sum.inl false); rw [h] at this; simp at this
    | cons x _ => exact ⟨x, rfl⟩
  have hx' : Es.flatten.getLast? = some x := by rw [f2, ← hl.2, ← f1, hx]
  rw [e1, parity_changes (fun u : Bool ⊕ (Fin K × G.V) => pos u ≤ l) _ x x hx hx']
  simp

/-- **A round trip pays `σ K ω` more.** -/
theorem level_loop (h0 : 0 ≤ σ) (hω : 0 < ω) (hL : LoopPays G) (hK : 0 < K) {m : ℕ} (hm : 0 < m)
    (hmK : σ * (5 + m) ≤ K * (2 - 3 * σ)) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten)
    (hl : Loop Es) : K * (a + (1 + σ) * ω) + σ * (K * ω) ≤ esum (memW G m Es.flatten) Es := by
  classical
  have hq : 0 ≤ σ * ω := by positivity
  rw [cost_eq hV, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcast : ∑ l ∈ Finset.range (K + 1), (cnt l Es : ℝ) = ((∑ l ∈ Finset.range (K + 1), cnt l Es : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hcast]
  have h2 := even_sum (K := K) (fun l => cnt l Es) (fun l _ => loop_even hV hC hl l)
    (fun l l' hl hl' h => cnt_zero hV hC (G.port false) hl' hl h.1 h.2)
  have h2 : (2 * K : ℝ) ≤ ((∑ l ∈ Finset.range (K + 1), cnt l Es : ℕ) : ℝ) := by exact_mod_cast h2
  have h4 := mul_le_mul_of_nonneg_left h2 hω.le
  suffices H : K * a + σ * ω * (((K : ℝ) - 5 - m) / 2) ≤ ∑ j ∈ Finset.range K, inside G Es j +
      ∑ l ∈ Finset.range (K + 1), σ * ω * costly G m l Es by
    have h5 := mul_le_mul_of_nonneg_left hmK hω.le
    nlinarith
  by_cases hex : ∃ g, g <+: Es.flatten ∧ m ≤ (unpaid G g).card
  · obtain ⟨g, g1, g2, -, g4, g5⟩ := first_unpaid h0 hω hm (flat_chain hV) hex
    have hgc : g.IsChain (Flat G.Adj G.port) := (flat_chain hV).prefix g1
    let D := (Finset.range (K + 1)).filter (fun l => onPath G m l Es.flatten)
    let S := (Finset.Ico 1 K \ D) \ unpaid G g
    let Q := D.filter (fun l => l < K ∧ l + 1 ∈ D)
    have hSc : K ≤ S.card + D.card + m + 3 := by
      have k1 := Finset.le_card_sdiff D (Finset.Ico 1 K)
      have k2 := Finset.le_card_sdiff (unpaid G g) (Finset.Ico 1 K \ D)
      rw [Nat.card_Ico] at k1
      show K ≤ ((Finset.Ico 1 K \ D) \ unpaid G g).card + D.card + m + 3
      omega
    -- no visited node between two untouched cuts
    obtain ⟨b, hb⟩ : ∃ b, g.head? = some (Sum.inl b) := by
      cases hE : Es with
      | nil => rw [hE] at hC; exact absurd (hC (Sum.inl false)) (by simp)
      | cons E Fs =>
        obtain ⟨h1, -, ⟨b, hb⟩, -⟩ := hV E (by rw [hE]; simp)
        refine ⟨b, ?_⟩
        have h2 : Es.flatten.head? = some (Sum.inl b) := by
          rw [hE, List.flatten_cons, List.head?_append_of_ne_nil _ h1, hb]
        obtain ⟨r, hr⟩ := g1
        rw [← h2, ← hr]; exact (List.head?_append_of_ne_nil _ g2).symm
    have hun : ∀ l, onPath G m l Es.flatten → fcnt G l g = 0 := by
      intro l hl
      unfold fcnt
      refine (stepSum_congr (g := fun _ _ => 0) _ (fun u v hs => ite_eq_right ?_)).trans (stepSum_zero _)
      rintro ⟨h5, h6⟩
      have h7 := h5.port_of_ne (cross_ne G h6)
      have h8 := h5.pos
      have h9 := (g5 l).1 hl u (step_both hs).1
      refine h9 ⟨h7.1, ?_⟩
      unfold cross at h6; omega
    have hQc : D.card ≤ Q.card + 2 := by
      have k1 : D.card = Q.card + (D.filter (fun l => ¬ (l < K ∧ l + 1 ∈ D))).card :=
        (Finset.card_filter_add_card_filter_not (s := D) (fun l => l < K ∧ l + 1 ∈ D)).symm
      have k2 : D.filter (fun l => ¬ (l < K ∧ l + 1 ∈ D)) ⊆ D.filter (fun l => l < K ∧ l + 1 ∉ D) ∪ {K} := by
        intro l hl
        obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hl
        have h7 := Finset.mem_range.1 (Finset.mem_filter.1 h5).1
        by_cases h8 : l < K
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h5, h8, fun h => h6 ⟨h8, h⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_singleton.2 (by omega))
      have k3 : (D.filter (fun l => l < K ∧ l + 1 ∉ D)).card ≤ 1 := by
        rw [Finset.card_le_one]
        have hlt : ∀ l ∈ D.filter (fun l => l < K ∧ l + 1 ∉ D), ∀ l' ∈ D.filter (fun l => l < K ∧ l + 1 ∉ D),
            ¬ l < l' := by
          intro l hl l' hl' hlt
          obtain ⟨h5, h6, h7⟩ := Finset.mem_filter.1 hl
          obtain ⟨h5', h6', -⟩ := Finset.mem_filter.1 hl'
          have d1 := (Finset.mem_filter.1 h5).2
          have d2 := (Finset.mem_filter.1 h5').2
          have d3 : ¬ onPath G m (l + 1) Es.flatten :=
            fun h => h7 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩)
          rw [g5] at d3
          push Not at d3
          obtain ⟨v, hv, hv1, hv2⟩ := d3
          have d4 : pos v = l + 2 := by
            rcases hv2 with h | h
            · exact absurd ⟨hv1, Or.inr h⟩ ((g5 l).1 d1 v hv)
            · omega
          have d5 : l' ≠ l + 1 := by rintro rfl; exact h7 h5'
          exact zone_empty hK hlt h6'.le hgc hb (hun l d1) (hun l' d2) v hv ⟨by omega, by omega⟩
        intro l hl l' hl'
        have := hlt l hl l' hl'
        have := hlt l' hl' l hl
        omega
      have k4 := (Finset.card_le_card k2).trans (Finset.card_union_le _ _)
      rw [Finset.card_singleton] at k4
      omega
    have k := gain h0 hω hV hC (m := m) S Q (by
      intro l hl
      obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 hl
      obtain ⟨h5, h7⟩ := Finset.mem_sdiff.1 h5
      obtain ⟨h8, h9⟩ := Finset.mem_Ico.1 h5
      have h10 : ¬ onPath G m l Es.flatten := fun h => h7 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩)
      obtain ⟨j, e, h11⟩ := inner_owns hC h8 h9
      refine ⟨by omega, h10, j, e, h11, ?_⟩
      obtain ⟨w, hw⟩ : ∃ w, owner G.port g l = some w := by
        refine Option.ne_none_iff_exists'.1 (fun h => h10 ?_)
        exact (g5 l).2 (owner_none.1 h)
      obtain ⟨w', k1, k2, k3, -⟩ := h11
      obtain ⟨r, hr⟩ := g1
      have k4 := owner_append hw r
      rw [hr, k1] at k4
      obtain rfl := Option.some.inj k4
      have k5 : ¬ pay G l j g < a + σ * ω := fun h => h6 (by
        unfold unpaid
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), w', j, hw, k2, k3, h⟩)
      have k6 := pay_mono h0 hω (r := r) (j := j) hgc hw
      rw [hr, pay_flat hK hV] at k6
      linarith) (by
      intro j hj
      obtain ⟨h5, h6, h7⟩ := Finset.mem_filter.1 hj
      refine ⟨h6, (Finset.mem_filter.1 h5).2, (Finset.mem_filter.1 h7).2, ?_⟩
      by_cases h8 : offPath G.port j Es = 0 ∧ offPath G.port (j + 1) Es = 0
      · have := path_pays hL hV hC hl h6 h8.1 h8.2
        rw [h8.1, h8.2]; simpa using this
      · have h9 : 1 ≤ offPath G.port j Es + offPath G.port (j + 1) Es := by omega
        have h9 : (1 : ℝ) ≤ (offPath G.port j Es : ℝ) + offPath G.port (j + 1) Es := by exact_mod_cast h9
        have := inside_ge G hV hC h6
        nlinarith)
    refine le_trans ?_ k
    have hSc : (K : ℝ) ≤ S.card + D.card + m + 3 := by exact_mod_cast hSc
    have hQc : (D.card : ℝ) ≤ Q.card + 2 := by exact_mod_cast hQc
    have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left (by linarith : ((K : ℝ) - 5 - m) / 2 ≤ S.card + Q.card / 2) hq
    linarith
  · have hD : ∀ l, ¬ onPath G m l Es.flatten := fun l ⟨g, h5, h6, _⟩ => hex ⟨g, h5, h6⟩
    have hU : (unpaid G Es.flatten).card < m := not_le.1 (fun h => hex ⟨_, List.prefix_refl _, h⟩)
    let S := Finset.Ico 1 K \ unpaid G Es.flatten
    have hSc : K ≤ S.card + m + 1 := by
      have k1 := Finset.le_card_sdiff (unpaid G Es.flatten) (Finset.Ico 1 K)
      rw [Nat.card_Ico] at k1
      show K ≤ (Finset.Ico 1 K \ unpaid G Es.flatten).card + m + 1
      omega
    have k := gain h0 hω hV hC (m := m) S ∅ (by
      intro l hl
      obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 hl
      obtain ⟨h8, h9⟩ := Finset.mem_Ico.1 h5
      obtain ⟨j, e, h11⟩ := inner_owns hC h8 h9
      refine ⟨by omega, hD l, j, e, h11, ?_⟩
      obtain ⟨w, k1, k2, k3, -⟩ := h11
      rw [← pay_flat hK hV]
      refine not_lt.1 (fun h => h6 ?_)
      unfold unpaid
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), w, j, k1, k2, k3, h⟩) (by simp)
    refine le_trans ?_ k
    have hSc : (K : ℝ) ≤ S.card + m + 1 := by exact_mod_cast hSc
    have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left (by simp; linarith : ((K : ℝ) - 5 - m) / 2 ≤
      S.card + ((∅ : Finset ℕ).card : ℝ) / 2) hq
    linarith

/-! ## The offline tour -/

/-- **The offline tour of the new level uses cheap links only.** -/
theorem level_tour (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) (m : ℕ) :
    ∃ P, P.head? = some (Sum.inl false) ∧ P.getLast? = some (Sum.inl true) ∧
      P.IsChain (SAdj G.Adj G.port) ∧ (∀ v, v ∈ P) ∧
        stepSum (memW G m Es.flatten) P ≤ K * p + (K + 1) * ω := by
  classical
  -- a component does not own a cut whose neighbour was fixed earlier
  have hmix : ∀ j l l' w, (l = j ∧ l' = j + 1) ∨ (l = j + 1 ∧ l' = j) → onPath G m l Es.flatten →
      ¬ onPath G m l' Es.flatten → owner G.port Es.flatten l' = some w → pos w = j + 1 → False := by
    rintro j l l' w hl ⟨g, h1, h2, h3⟩ h4 h5 h6
    cases h7 : owner G.port g l' with
    | none => exact h4 ⟨g, h1, h2, owner_none.1 h7⟩
    | some w' =>
      obtain ⟨r, hr⟩ := h1
      have h8 := owner_append h7 r
      rw [hr, h5] at h8
      obtain rfl := Option.some.inj h8
      obtain ⟨h9, h10⟩ := owner_some h7
      exact h3 w h9 ⟨h10.1, by omega⟩
  have hd : ∀ j, ∃ d : Bool,
      (∀ (h : j < K) b, ¬ onPath G m j Es.flatten →
        owner G.port Es.flatten j = some (Sum.inr (⟨j, h⟩, G.port b)) → d = b) ∧
      (∀ (h : j < K) b, ¬ onPath G m (j + 1) Es.flatten →
        owner G.port Es.flatten (j + 1) = some (Sum.inr (⟨j, h⟩, G.port b)) → (!d) = b) ∧
      ((onPath G m j Es.flatten ∨ onPath G m (j + 1) Es.flatten) → d = false) := by
    intro j
    by_cases h : onPath G m j Es.flatten ∨ onPath G m (j + 1) Es.flatten
    · refine ⟨false, fun hj b h1 h2 => ?_, fun hj b h1 h2 => ?_, fun _ => rfl⟩
      · exact (hmix j (j + 1) j _ (Or.inr ⟨rfl, rfl⟩) (h.resolve_left h1) h1 h2 rfl).elim
      · exact (hmix j j (j + 1) _ (Or.inl ⟨rfl, rfl⟩) (h.resolve_right h1) h1 h2 rfl).elim
    · obtain ⟨d, d1, d2⟩ := choose_ports G hV j
      exact ⟨d, fun hj b _ => d1 hj b, fun hj b _ => d2 hj b, fun h' => (h h').elim⟩
  choose d hd1 hd2 hd3 using hd
  have hT : ∀ j, ∃ P : List G.V, j < K → P.head? = some (G.port (d j)) ∧
      P.getLast? = some (G.port (!d j)) ∧ P.IsChain G.Adj ∧ (∀ v, v ∈ P) ∧
        stepSum (G.W (Es.flatten.filterMap (comp j))) P ≤ p := by
    intro j
    by_cases hj : j < K
    · obtain ⟨P, hP⟩ := tour_dir G (subs_valid hV j) (subs_cover hC hj) (d j)
      rw [subs_flatten] at hP
      exact ⟨P, fun _ => hP⟩
    · exact ⟨[], fun h => absurd h hj⟩
  choose T hT using hT
  refine level_walk (memW G m Es.flatten) p ω d T (fun j hj => ?_) (fun k hk => ?_)
  · obtain ⟨t1, t2, t3, t4, t5⟩ := hT j hj
    refine ⟨t1, t2, t3, t4, ?_⟩
    rw [stepSum_map]
    refine le_trans (le_of_eq (stepSum_congr _ (fun x y _ => ?_))) t5
    simp [memW, glue, pos]
  · obtain ⟨a1, a2⟩ := stand_pos (K := K) G.port (fun j => !d j) (show k ≤ K + 1 by omega)
    obtain ⟨b1, b2⟩ := stand_pos (K := K) G.port d (show k + 1 ≤ K + 1 by omega)
    have hne : pos (stand K G.port (fun j => !d j) k) ≠ pos (stand K G.port d (k + 1)) := by omega
    have e : memW G m Es.flatten (stand K G.port (fun j => !d j) k) (stand K G.port d (k + 1)) =
        memLink G m Es.flatten (stand K G.port (fun j => !d j) k) (stand K G.port d (k + 1)) := by
      unfold memW glue; rw [ite_eq_right hne]
    rw [e]
    unfold memLink
    rw [a1, b1, min_eq_left (Nat.le_succ k)]
    by_cases hD : onPath G m k Es.flatten
    · rw [ite_eq_left hD, ite_eq_left]
      refine ⟨k, Or.inl ⟨?_, ?_⟩⟩
      · cases k with
        | zero => rfl
        | succ i => simp only [stand, hd3 i (Or.inr hD)]; rfl
      · simp only [stand, hd3 k (Or.inl hD)]
    rw [ite_eq_right hD]
    unfold linkW
    rw [ite_eq_left]
    rw [a1, b1, min_eq_left (Nat.le_succ k)]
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
        have := hd2 i.val hi b hD hw
        simp [stand, hi, this]
      · right
        simp only [pos] at h
        obtain rfl : i.val = k := by omega
        have := hd1 i.val hi b hD hw
        simp [stand, hi, this]

end flat

/-! ## The new level and the recursion -/

/-- **One more level with memory**: a chain of `K` components between two new ports; once `m` cuts are unpaid, the cuts not
yet seen become a fixed path. -/
noncomputable def memGadget {σ a p ω : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (hω : 0 < ω) (G : Gadget σ a p ω)
    (hL : LoopPays G) {K m : ℕ} (hK : 0 < K) (hm : 0 < m) (hm1 : σ * K + 3 ≤ 2 * m)
    (hm2 : σ * (5 + m) ≤ K * (2 - 3 * σ)) :
    Gadget σ (K * (a + (1 + σ) * ω)) (K * p + (K + 1) * ω) (K * ω) where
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
  W := memW G m
  W_symm h := glue_symm (fun _ => G.W_symm _) (fun u v => by
    have e : PathLink G.port u v ↔ PathLink G.port v u :=
      ⟨fun ⟨l, h⟩ => ⟨l, h.symm⟩, fun ⟨l, h⟩ => ⟨l, h.symm⟩⟩
    unfold memLink
    rw [min_comm (pos u) (pos v), linkW_symm σ ω G.port h u v]
    by_cases hp : PathLink G.port u v
    · rw [ite_eq_left (c := PathLink G.port u v) hp, ite_eq_left (c := PathLink G.port v u) (e.1 hp)]
    · rw [ite_eq_right (c := PathLink G.port u v) hp,
        ite_eq_right (c := PathLink G.port v u) (fun h => hp (e.2 h))])
  lo_le h := glue_le (fun _ => G.lo_le _) (fun u v => by
    unfold memLink
    split_ifs
    · exact le_rfl
    · nlinarith
    · exact linkW_ge G h0 hω h u v) le_rfl
  le_hi h u v := by
    rw [← glue_mul]
    refine glue_le (fun _ => G.le_hi _) (fun u v => ?_) (by nlinarith) u v
    unfold memLink linkW
    split_ifs <;> nlinarith
  stable h v x y hxy hm := by
    classical
    rcases hxy with ⟨i, x, y, rfl, rfl, h'⟩ | ⟨p1, p2, p3⟩
    · have key : ∀ h' : List (Bool ⊕ (Fin K × G.V)), memW G m h' (Sum.inr (i, x)) (Sum.inr (i, y)) =
          G.W (h'.filterMap (comp i.val)) x y := fun h' => ite_eq_left rfl
      rw [key, key, List.filterMap_append]
      refine W_append h' ?_ _
      rcases hm with hm | hm
      · exact Or.inl (List.mem_filterMap.2 ⟨_, hm, by simp [comp]⟩)
      · exact Or.inr (List.mem_filterMap.2 ⟨_, hm, by simp [comp]⟩)
    · have hne : pos x ≠ pos y := by omega
      obtain ⟨z, hz, hzc⟩ : ∃ z ∈ h, atCut G.port (min (pos x) (pos y)) z := by
        rcases hm with hm | hm
        · exact ⟨x, hm, p1, by omega⟩
        · exact ⟨y, hm, p2, by omega⟩
      have key : ∀ h' : List (Bool ⊕ (Fin K × G.V)), memW G m h' x y = memLink G m h' x y := by
        intro h'; unfold memW glue; rw [ite_eq_right hne]
      have ho : owner G.port (h ++ [v]) (min (pos x) (pos y)) = owner G.port h (min (pos x) (pos y)) := by
        cases hc : owner G.port h (min (pos x) (pos y)) with
        | none => exact absurd hzc (owner_none.1 hc z hz)
        | some w => exact owner_append hc [v]
      rw [key, key]
      unfold memLink linkW
      rw [ho]
      simp only [onPath_append hz hzc [v]]
  any _ hV hC := level_any h0 h1 hω hL hK hm hm1 hV hC
  closed E hV hC hE := by
    have := level_loop (Es := [E]) h0 hω hL hK hm hm2 hV (by simpa using hC) ⟨by simp, by simpa using hE⟩
    rw [List.flatten_singleton] at this
    simpa only [esum_cons, esum_nil, add_zero] using this
  tour _ hV hC := level_tour hV hC m

/-- **Depth `0`**: one edge of weight `1`; a round trip pays `2`. -/
theorem exists_base {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : ∃ G : Gadget σ 0 1 1, LoopPays G := by
  have key : ∀ Es : List (List Bool), Valid (fun x y => x ≠ y) id Es → (∀ v, v ∈ Es.flatten) → Loop Es →
      0 + σ * 1 ≤ esum (fun _ _ => (1 : ℝ)) Es := by
    intro Es hV hC hl
    by_contra hn
    have hstep : ∀ E ∈ Es, ∀ x y l, E ≠ x :: y :: l := by
      rintro E hE x y l rfl
      obtain ⟨A, B, rfl⟩ := List.append_of_mem hE
      have k1 := esum_nonneg (f := fun _ _ : Bool => (1 : ℝ)) (fun _ _ => zero_le_one) A
      have k2 := esum_nonneg (f := fun _ _ : Bool => (1 : ℝ)) (fun _ _ => zero_le_one) B
      have k3 := stepSum_nonneg (f := fun _ _ : Bool => (1 : ℝ)) (fun _ _ => zero_le_one) (y :: l)
      rw [esum_append, esum_cons] at hn
      simp only [stepSum] at hn
      linarith
    -- every excursion stays at one node, and all at the same
    have hone : ∀ E ∈ Es, ∃ x, E = [x] := by
      intro E hE
      match E, (hV E hE).1, hstep E hE with
      | [x], _, _ => exact ⟨x, rfl⟩
      | x :: y :: l, _, h => exact absurd rfl (h x y l)
    have hall : ∀ Fs : List (List Bool), (∀ E ∈ Fs, ∃ x, E = [x]) →
        Fs.IsChain (fun E F => E.getLast? = F.head?) → ∀ x, Fs.head? = some [x] → ∀ v ∈ Fs.flatten, v = x := by
      intro Fs
      induction Fs with
      | nil => intro _ _ x hx; simp at hx
      | cons E Fs ih =>
        intro h h' x hx v hv
        simp only [List.head?_cons, Option.some.injEq] at hx
        subst hx
        rw [List.flatten_cons, List.mem_append] at hv
        rcases hv with hv | hv
        · simpa using hv
        · cases Fs with
          | nil => simp at hv
          | cons F Gs =>
            obtain ⟨y, rfl⟩ := h F (by simp)
            obtain ⟨k1, k2⟩ := List.isChain_cons_cons.1 h'
            have : x = y := by simpa using k1
            subst this
            exact ih (fun E hE => h E (List.mem_cons_of_mem _ hE)) k2 x rfl v hv
    cases hE : Es with
    | nil => rw [hE] at hC; exact absurd (hC true) (by simp)
    | cons E Fs =>
      obtain ⟨x, hx⟩ := hone E (by rw [hE]; simp)
      have := hall Es hone hl.1 x (by rw [hE, hx]; rfl)
      have h2 := this true (hC true)
      have h3 := this false (hC false)
      exact absurd (h2.trans h3.symm) (by decide)
  refine ⟨{
    V := Bool
    fin := inferInstance
    Adj := fun x y => x ≠ y
    adj_symm := fun _ _ h => h.symm
    adj_irrefl := fun _ h => h rfl
    port := id
    port_ne := by decide
    conn := ⟨[false, true], rfl, rfl, by simp, by decide⟩
    lo := fun _ _ => 1
    lo_symm := fun _ _ => rfl
    lo_pos := fun _ _ => one_pos
    W := fun _ _ _ => 1
    W_symm := fun _ _ _ => rfl
    lo_le := fun _ _ _ => le_rfl
    le_hi := fun _ _ _ => by linarith
    stable := fun _ _ _ _ _ _ => rfl
    any := fun Es _ _ => esum_nonneg (fun _ _ => zero_le_one) Es
    closed := fun E hV hC hE => (key [E] hV (by simpa using hC) ⟨by simp, by simpa using hE⟩).trans (by simp [esum])
    tour := fun _ _ _ => ⟨[false, true], rfl, rfl, by simp, by decide, by simp [stepSum]⟩ }, key⟩

/-- **The recursive instance** of depth `n` with chains of `K` components, all levels with memory. -/
theorem exists_levels {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) {K m : ℕ} (hK : 0 < K) (hm : 0 < m)
    (hm1 : σ * K + 3 ≤ 2 * m) (hm2 : σ * (5 + m) ≤ K * (2 - 3 * σ)) : ∀ n : ℕ, ∃ a p ω : ℝ,
      a = n * (1 + σ) * K ^ n ∧ p = K ^ n * (1 + n * ((K + 1) / K)) ∧ ω = K ^ n ∧
        ∃ G : Gadget σ a p ω, LoopPays G
  | 0 => ⟨0, 1, 1, by simp, by simp, by simp, exists_base h0 h1⟩
  | n + 1 => by
    obtain ⟨a, p, ω, ha, hp, hw, G, hG⟩ := exists_levels h0 h1 hK hm hm1 hm2 n
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have hω : 0 < ω := by rw [hw]; positivity
    refine ⟨_, _, _, ?_, ?_, ?_, memGadget h0 h1 hω G hG hK hm hm1 hm2, fun Es hV hC hl =>
      level_loop h0 hω hG hK hm hm2 hV hC hl⟩
    · rw [ha, hw]; push_cast; ring
    · rw [hp, hw]; push_cast; field_simp; ring
    · rw [hw]; ring

/-! ## The bound for all algorithms -/

/-- **The lower bound `min(θ, √13 - 2)`**: for every algorithm that explores all instances, every `θ ≥ 1` and every
`ε > 0`, some instance with `ϑ = θ` has ratio at least `min(θ, √13 - 2) - ε`. -/
theorem ratio_ge_levels (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (hθ : 1 ≤ θ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ I : Instance, I.known.vartheta = θ ∧ min θ (√13 - 2) - ε ≤ ratio A I := by
  have s1 : √13 * √13 = 13 := Real.mul_self_sqrt (by norm_num)
  have s0 : 0 ≤ √13 := Real.sqrt_nonneg _
  have s2 : √13 < 4 := by nlinarith
  have s3 : 3 < √13 := by nlinarith
  set τ := min θ (√13 - 2) with hτ
  have t1 : 1 ≤ τ := le_min hθ (by linarith)
  have t2 : τ ≤ √13 - 2 := min_le_right _ _
  have t3 : τ ≤ θ := min_le_left _ _
  -- a slightly smaller `σ`
  obtain ⟨σ, h0, h1, h2, h3⟩ : ∃ σ : ℝ, 0 ≤ σ ∧ σ < √13 - 3 ∧ 1 + σ ≤ θ ∧ τ - ε / 2 ≤ 1 + σ := by
    refine ⟨max 0 (τ - 1 - ε / 2), le_max_left _ _, max_lt (by linarith) (by linarith), ?_, ?_⟩
    · have : max 0 (τ - 1 - ε / 2) ≤ θ - 1 := max_le (by linarith) (by linarith)
      linarith
    · have := le_max_right 0 (τ - 1 - ε / 2); linarith
  have h4 : σ < 1 := by linarith
  have hδ : 0 < 4 - 6 * σ - σ ^ 2 := by nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max (15 / (4 - 6 * σ - σ ^ 2)) (8 / ε))
  have n1 := (le_max_left _ _).trans_lt hN
  have n2 := (le_max_right _ _).trans_lt hN
  rw [div_lt_iff₀ hδ] at n1
  rw [div_lt_iff₀ hε] at n2
  have hN0 : (0 : ℝ) < N := by
    by_contra h
    have : (N : ℝ) * ε ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hε.le
    linarith
  have hN0' : 0 < N := by exact_mod_cast hN0
  -- the threshold
  have hpos : 0 < (σ * N + 3) / 2 := by positivity
  have m1 := Nat.le_ceil ((σ * N + 3) / 2)
  have m2 := Nat.ceil_lt_add_one hpos.le
  have m3 : 0 < ⌈(σ * N + 3) / 2⌉₊ := Nat.ceil_pos.2 hpos
  obtain ⟨a, p, ω, ha, hp, -, G, -⟩ := exists_levels h0 h4.le hN0' m3 (by linarith) (by nlinarith) N
  obtain ⟨I, i1, i2, i3, i4⟩ := gadget_instance A hsol (θ := θ) h0 h2 G
  refine ⟨I, i1, ?_⟩
  unfold ratio
  rw [le_div_iff₀ i3]
  have hpow : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have e1 : (N : ℝ) ^ N * (1 + N * ((N + 1) / N)) = (N : ℝ) ^ N * (N + 2) := by
    field_simp; ring
  rw [hp, e1] at i4
  rw [ha] at i2
  rcases le_total (τ - ε) 0 with hc | hc
  · refine (mul_nonpos_of_nonpos_of_nonneg hc i3.le).trans (le_trans ?_ i2)
    positivity
  · refine (mul_le_mul_of_nonneg_left i4 hc).trans (le_trans ?_ i2)
    have key : (τ - ε) * (N + 2) ≤ N * (1 + σ) := by nlinarith
    calc (τ - ε) * ((N : ℝ) ^ N * (N + 2)) = (N : ℝ) ^ N * ((τ - ε) * (N + 2)) := by ring
      _ ≤ (N : ℝ) ^ N * (N * (1 + σ)) := mul_le_mul_of_nonneg_left key hpow.le
      _ = _ := by ring

/-- `8/5` is below the end of the range. -/
theorem eight_fifths_lt : (8 / 5 : ℝ) < √13 - 2 := by
  have : (18 / 5 : ℝ) < √13 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

/-- **At `θ = 8/5` no algorithm has a ratio below `8/5`.** -/
theorem ratio_ge_eight_fifths (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (ε : ℝ) (hε : 0 < ε) :
    ∃ I : Instance, I.known.vartheta = 8 / 5 ∧ 8 / 5 - ε ≤ ratio A I := by
  have := ratio_ge_levels A hsol (8 / 5) (by norm_num) ε hε
  rwa [min_eq_left eight_fifths_lt.le] at this

/-! ## Over the survey's model -/

/-- **[Gehnen2025Graph] Theorem 3 for `ϑ ≤ √13 - 2 = 1.6055…`**: the bound `min(ϑ, 2) = ϑ` of row E2 holds at every
instance with `1 ≤ ϑ ≤ √13 - 2`. -/
theorem needsAt_of_le_levels :
    RNeedsAt model_estimates.toModel model_estimates.q
      (fun w => (1 : ℝ) ≤ model_estimates.q w ∧ model_estimates.q w ≤ √13 - 2)
      (fun w => min (model_estimates.q w) 2) := by
  intro alg hsol w₀ _ hw ε hε
  obtain ⟨I, h1, h2⟩ := ratio_ge_levels alg (fun I => hsol I trivial) (model_estimates.q w₀) hw.1 ε hε
  have h3 : √13 < 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨I, trivial, h1, le_trans (le_of_eq ?_) h2⟩
  show min (model_estimates.q w₀) 2 - ε = min (model_estimates.q w₀) (√13 - 2) - ε
  rw [min_eq_left hw.2, min_eq_left (hw.2.trans (by linarith))]

/-- The best bound proved so far: `min(θ, √13 - 2)`, or `EstimatesExit.exitBound` where that is larger. -/
noncomputable def levelsBound (θ : ℝ) : ℝ := max (min θ (√13 - 2)) (EstimatesExit.exitBound θ)

/-- `levelsBound` is nowhere below `EstimatesExit.exitBound`, and above it for `3/2 < θ < 2`. -/
theorem exitBound_le_levelsBound (θ : ℝ) : EstimatesExit.exitBound θ ≤ levelsBound θ ∧
    (3 / 2 < θ → θ < 2 → EstimatesExit.exitBound θ < levelsBound θ) := by
  refine ⟨le_max_right _ _, fun h1 h2 => lt_of_lt_of_le ?_ (le_max_left _ _)⟩
  have h3 := eight_fifths_lt
  have e1 : EstimatesLanes.lanesBound θ = EstimatesMiddle.bound θ := by
    unfold EstimatesLanes.lanesBound
    exact ite_eq_right (fun h => by linarith [h.1])
  have e2 : EstimatesMiddle.bound θ = if 7 / 4 ≤ θ then 38 / 25 else if 17 / 10 ≤ θ then 301 / 200 else min θ (3 / 2) := by
    unfold EstimatesMiddle.bound
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith)]
  unfold EstimatesExit.exitBound
  rw [e1, e2, lt_min_iff]
  have h4 := min_le_right θ (3 / 2)
  split_ifs <;> constructor <;> linarith

/-- **The lower bound `levelsBound ϑ` on `model_estimates`**, for every `ϑ ≥ 1`.  It is weaker than row E2 for
`√13 - 2 < ϑ < 15/4`. -/
theorem needsAt_levelsBound :
    RNeedsAt model_estimates.toModel model_estimates.q
      (fun w => (1 : ℝ) ≤ model_estimates.q w) (fun w => levelsBound (model_estimates.q w)) := by
  intro alg hsol w₀ hw₀ hw ε hε
  rcases le_total (EstimatesExit.exitBound (model_estimates.q w₀)) (min (model_estimates.q w₀) (√13 - 2)) with h | h
  · obtain ⟨I, h1, h2⟩ := ratio_ge_levels alg (fun I => hsol I trivial) (model_estimates.q w₀) hw ε hε
    have e : levelsBound (model_estimates.q w₀) = min (model_estimates.q w₀) (√13 - 2) := max_eq_left h
    exact ⟨I, trivial, h1, by simp only [e]; exact h2⟩
  · obtain ⟨w, a1, a2, a3⟩ := EstimatesExit.needsAt_exitBound alg hsol w₀ hw₀ hw ε hε
    have e : levelsBound (model_estimates.q w₀) = EstimatesExit.exitBound (model_estimates.q w₀) := max_eq_right h
    exact ⟨w, a1, a2, by simp only [e]; exact a3⟩

end MobilityMatters.Survey.OnlineExploration.EstimatesLevels
