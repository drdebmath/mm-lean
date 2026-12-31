module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFree

@[expose] public section

/-!
# Online exploration, variant `estimates`: components with two targets, a bound above `√3` for every `ϑ > 2 √3 - 1`

Hub task #7482, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Result.**  For every `ϑ` with `2 √3 - 1 ≤ ϑ < 3`, no algorithm has a ratio below `(8 + 2 ϑ)/(5 + ϑ)` (`ratio_ge_targets`).  So no
algorithm has ratio `√3` for any `ϑ > 2 √3 - 1 = 2.464…` (`ratio_gt_sqrt_three_targets`); before, this was known for `ϑ ≥ 129/50`
only (`EstimatesFree`).  The bound is `26/15` at `ϑ = 5/2` (was `√3`) and tends to `7/4` at `ϑ = 3`.  It is above the earlier best
bound `EstimatesFree.freeBound` for `2 √3 - 1 < ϑ < 13/5` (`freeBound_le_targetsBound`); from `13/5` on the finite games of
`EstimatesFree` are better, except just below `27/10`, where the two bounds differ by less than `1/1000` (paper calculation, not in Lean).  **Row E2 is not proved here**: it stays open for `5/3 < ϑ < 15/4`.

## The idea

The graph is the two-port chain of `EstimatesLower`, with `K` components and links `ω` or `(1 + σ) ω`, `σ = ϑ - 1`.  In
`EstimatesShort` all components have the same two prices: `b` from port to port and `b + s ω` for a round trip.  Here the adversary
has two *modes* for the same component (`TargetsDuo`: same nodes, links and lower estimates, so the robot sees no difference before
its first visit).  With `M = σ/2` and `x = M - s`:

| mode | from port to port | round trip |
|---|---|---|
| `true` | `b` | `b + M ω` |
| `false` | `b + x ω` | `b + s ω` |

A level for mode `true` plays its free components in mode `false`, a level for mode `false` plays them in mode `true`; fixed components
are always in mode `true`.  The shares of free components are `s/(2 + x)` and `M/2` (`targetsShare` is twice the share).

## The argument

* *Any fixing rule* (`targets_rule_any`, `targets_rule_loop`, `targets_rule_tour`, `targets_rule_stable`).  These lemmas hold for
  every rule `R j h` ("component `j` is fixed after the walk `h`").  Both levels are instances.
* *One dear link pays for two components.*  No component claims more than `M ω = σ ω/2` for a dear link next to it, so the two
  components at a cut can share it.  `EstimatesShort.short_shares` and `short_core` are not needed.
* *The rule* (`targetsRev`).  A component that is not free is fixed when its first link is seen, if `w` times the number of components
  fixed so far, plus `5`, is at most `2 - w` times the number of unpaid cuts.  The rule uses only the past of the walk.  It must count
  the fixed components, not all components seen as in `EstimatesShort`: otherwise a robot that first pays and later stops paying gains.
* *From port to port* (`targets_budget`, `targets_any`).  Unpaid cuts are crossed three times, which pays for the fixed components.
* *Round trips* (`targets_count`, `targets_round`, `targets_loop`).  Before the last component that is neither free nor fixed there
  are few unpaid cuts; behind it all components but the free ones are fixed.  So the mean gain is that of the shares, up to `7 ω`.
* *Growth.*  The two levels close up if `s (3 + M) < 2 + M` and `2 s - 1 < (1 - M/2) M`.  The second follows from the first for
  `√3 - 1 ≤ M ≤ 1`.  The ratio tends to `1 + s`, that is to `(5 + 2 M)/(3 + M) = (8 + 2 ϑ)/(5 + ϑ)`.

## Status

| source | Lean | status |
|---|---|---|
| (none) a level for any fixing rule, port to port | `targets_rule_any` | PROVED (hypotheses: `0 ≤ σ`, `0 < ω`, `0 ≤ x ≤ T ≤ 1`, the prices of the two modes, `0 < K`, the budget `hbud`, which `targets_budget` proves for the rule used here) |
| (none) a level for any fixing rule, round trips | `targets_rule_loop` | PROVED (hypotheses: `0 < ω`, `0 ≤ M`, `2 M ≤ σ`, `0 < K`, gains `y` with `hy`, which `targets_round` proves for the rule used here) |
| (none) the two levels | `targets_any`, `targets_loop`, `targetsLevel` | PROVED (hypotheses: `0 < ω`, `TargetsFit σ x s M K`) |
| (none) the recursive instance | `exists_targetsLevel` | PROVED (hypothesis: `TargetsFit σ x s M K`) |
| (none) from the levels to a ratio `1 + s` | `ratio_ge_of_targets` | PROVED (hypotheses: the algorithm explores every instance; `0 ≤ x ≤ s`, `x + s = M ≤ 1`, `x (2 + x) ≤ s²`, `s²/(2 + x) < 1 - s`, `2 s - 1 < (1 - M/2) M`, `1 + 2 M ≤ θ`, `0 < ε`) |
| [Gehnen2025Graph] Thm 3 p. 7 with `(8 + 2 ϑ)/(5 + ϑ)` for `min(ϑ, 2)` | `ratio_ge_targets` | PROVED (hypotheses: the algorithm explores every instance; `2 √3 - 1 ≤ θ < 3`; `0 < ε`) |
| the same at `ϑ = 5/2`: ratio `26/15` | `ratio_ge_targets_five_halves` | PROVED (hypotheses: the algorithm explores every instance; `0 < ε`) |
| (none) a ratio above `√3` is forced | `ratio_gt_sqrt_three_targets` | PROVED (hypotheses: the algorithm explores every instance; `2 √3 - 1 < θ`) |
| (none) the best bound so far on `model_estimates`, for all `ϑ ≥ 1` | `needsAt_targetsBound`, `freeBound_le_targetsBound` | PROVED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 15/4` |
| (none) more than two modes give no more | none | NOT STATED: numerical hint only (hub notes of #7482) |

## What is not covered

* The bound `min(ϑ, 2)` for `5/3 < ϑ < 15/4`, and a bound above `√3` for `ϑ ≤ 2 √3 - 1`.
* A robot strategy that meets these bounds on a class of two-port chains (item (3) of the brief; not needed, since the bound
  above `√3` holds).
* Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesTargets

open MobilityMatters.Formalization
open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.EstimatesLower
open MobilityMatters.Survey.OnlineExploration.EstimatesExit (dear chainGadget)
open MobilityMatters.Survey.OnlineExploration.EstimatesLevels
open MobilityMatters.Survey.OnlineExploration.EstimatesReturn
open MobilityMatters.Survey.OnlineExploration.EstimatesWide
open MobilityMatters.Survey.OnlineExploration.EstimatesShort
open MobilityMatters.Survey.OnlineExploration.EstimatesFree (freeBound needsAt_freeBound shortBound_le_freeBound
  ratio_gt_sqrt_three)

/-! ## One component for two targets -/

/-- **A component that can be played for two targets.**  Nodes, links and lower estimates are the same for both modes
`m`, so the robot cannot tell them apart before its first visit; the true weights `W m` differ.  In mode `m` every covering set of
walks between the ports pays `fl m`, and a round trip pays `lp m`. -/
structure TargetsDuo (σ p ω : ℝ) (fl lp : Bool → ℝ) where
  V : Type
  fin : Fintype V
  Adj : V → V → Prop
  adj_symm : ∀ x y, Adj x y → Adj y x
  adj_irrefl : ∀ x, ¬ Adj x x
  port : Bool → V
  port_ne : port false ≠ port true
  conn : ∃ P : List V, P.head? = some (port false) ∧ P.getLast? = some (port true) ∧ P.IsChain Adj ∧
    ∀ v, v ∈ P
  lo : V → V → ℝ
  lo_symm : ∀ x y, lo x y = lo y x
  lo_pos : ∀ x y, 0 < lo x y
  W : Bool → List V → V → V → ℝ
  W_symm : ∀ m h x y, W m h x y = W m h y x
  lo_le : ∀ m h x y, lo x y ≤ W m h x y
  le_hi : ∀ m h x y, W m h x y ≤ (1 + σ) * lo x y
  stable : ∀ m h v x y, Adj x y → x ∈ h ∨ y ∈ h → W m (h ++ [v]) x y = W m h x y
  gap : ∀ m, lp m - σ * ω ≤ fl m
  floor : ∀ m Es, Valid Adj port Es → (∀ v, v ∈ Es.flatten) → fl m ≤ esum (W m Es.flatten) Es
  loop : ∀ m Es, Valid Adj port Es → (∀ v, v ∈ Es.flatten) → Loop Es → lp m ≤ esum (W m Es.flatten) Es
  tour : ∀ m Es, Valid Adj port Es → (∀ v, v ∈ Es.flatten) →
    ∃ P, P.head? = some (port false) ∧ P.getLast? = some (port true) ∧ P.IsChain Adj ∧
      (∀ v, v ∈ P) ∧ stepSum (W m Es.flatten) P ≤ p

/-- The component played in mode `m`. -/
@[reducible] def TargetsDuo.g {σ p ω : ℝ} {fl lp : Bool → ℝ} (D : TargetsDuo σ p ω fl lp) (m : Bool) :
    Gadget σ (lp m - σ * ω) p ω where
  V := D.V
  fin := D.fin
  Adj := D.Adj
  adj_symm := D.adj_symm
  adj_irrefl := D.adj_irrefl
  port := D.port
  port_ne := D.port_ne
  conn := D.conn
  lo := D.lo
  lo_symm := D.lo_symm
  lo_pos := D.lo_pos
  W := D.W m
  W_symm := D.W_symm m
  lo_le := D.lo_le m
  le_hi := D.le_hi m
  stable := D.stable m
  any := fun Es hV hC => (D.gap m).trans (D.floor m Es hV hC)
  closed := fun E hV hC hE => by
    have := D.loop m [E] hV (by simpa using hC) ⟨by simp, by simpa using hE⟩
    rw [List.flatten_singleton] at this
    simp only [esum_cons, esum_nil, add_zero] at this
    linarith
  tour := D.tour m

section level

variable {σ p ω : ℝ} {fl lp : Bool → ℝ} (D : TargetsDuo σ p ω fl lp) {K : ℕ}

theorem targets_loopPays (m : Bool) : LoopPays (D.g m) := fun Es hV hC hl => by
  have := D.loop m Es hV hC hl
  linarith

theorem targets_wideFloor (m : Bool) : WideFloor (D.g m) (fl m) := fun Es hV hC => D.floor m Es hV hC

/-- What the walks pay inside component `j` if it is played in mode `m`. -/
noncomputable def targetsCost (m : Bool) (Es : List (List (Bool ⊕ (Fin K × D.V)))) (j : ℕ) : ℝ := inside (D.g m) Es j

/-! ## The level for any fixing rule

`R j h` says that component `j` is fixed after the walk `h`.  Fixed components are played in mode `true`, all others in
mode `f`. -/

variable (f : Bool) (R : ℕ → List (Bool ⊕ (Fin K × D.V)) → Prop)

open Classical in
/-- The mode of component `j`. -/
noncomputable def targetsMode (j : ℕ) (h : List (Bool ⊕ (Fin K × D.V))) : Bool := if R j h then true else f

/-- **The cheap links of the cut `l`** for the rule `R`, as in `EstimatesShort.ShortCheap`. -/
def TargetsCheap (l : ℕ) (h : List (Bool ⊕ (Fin K × D.V))) (u v : Bool ⊕ (Fin K × D.V)) : Prop :=
  ((owner D.port h l = some u ∨ owner D.port h l = some v) ∨
    ∃ i w, R i h ∧ owner D.port h l = some w ∧ pos w = i + 1) ∧
  ∀ j (hj : j < K), R j h →
    (l = j → u = Sum.inr (⟨j, hj⟩, D.port false) ∨ v = Sum.inr (⟨j, hj⟩, D.port false)) ∧
    (l = j + 1 → u = Sum.inr (⟨j, hj⟩, D.port true) ∨ v = Sum.inr (⟨j, hj⟩, D.port true))

open Classical in
/-- The weights of the links. -/
noncomputable def targetsLink (h : List (Bool ⊕ (Fin K × D.V))) (u v : Bool ⊕ (Fin K × D.V)) : ℝ :=
  if TargetsCheap D R (min (pos u) (pos v)) h u v then ω else (1 + σ) * ω

/-- The true weights of the new level after the walk `h`. -/
noncomputable def targetsRuleW (h : List (Bool ⊕ (Fin K × D.V))) : Bool ⊕ (Fin K × D.V) → Bool ⊕ (Fin K × D.V) → ℝ :=
  glue (fun j => D.W (targetsMode D f R j h) (h.filterMap (comp j))) (targetsLink D R h) ω

/-- The dear crossings of the cut `l`. -/
noncomputable def targetsDear (l : ℕ) (Es : List (List (Bool ⊕ (Fin K × D.V)))) : ℕ :=
  tally (D.g f) (fun u v => ¬ TargetsCheap D R l Es.flatten u v) l Es.flatten

/-- What the walks pay inside component `j`, in the mode the rule gives it. -/
noncomputable def targetsIn (Es : List (List (Bool ⊕ (Fin K × D.V)))) (j : ℕ) : ℝ :=
  targetsCost D (targetsMode D f R j Es.flatten) Es j

variable {D f R} {Es : List (List (Bool ⊕ (Fin K × D.V)))}

theorem targetsIn_fixed {j : ℕ} (h : R j Es.flatten) : targetsIn D f R Es j = targetsCost D true Es j := by
  unfold targetsIn targetsMode; rw [ite_eq_left h]

theorem targetsIn_free {j : ℕ} (h : ¬ R j Es.flatten) : targetsIn D f R Es j = targetsCost D f Es j := by
  unfold targetsIn targetsMode; rw [ite_eq_right h]

theorem targets_floor (hV : Valid (SAdj D.Adj D.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) (m : Bool) {j : ℕ}
    (hj : j < K) : fl m ≤ targetsCost D m Es j :=
  wide_inside (G := D.g m) (targets_wideFloor D m) hV hC hj

/-- The cost: inside the components, `ω` per crossing of a cut, and `σ ω` more per dear crossing. -/
theorem targets_rule_cost (hK : 0 < K) (hV : Valid (SAdj D.Adj D.port) Sum.inl Es) :
    esum (targetsRuleW D f R Es.flatten) Es = ∑ j ∈ Finset.range K, targetsIn D f R Es j +
      ∑ l ∈ Finset.range (K + 1), (ω * cnt l Es + σ * ω * targetsDear D f R l Es) := by
  classical
  unfold targetsRuleW
  rw [esum_congr Es (fun E hE u v hs => glue_split _ _ ω (hs.rel (hV E hE).2.1)), esum_add, esum_sum, esum_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold targetsIn targetsCost inside
    rw [subs_flatten]
    refine subs_esum j _ ?_ ?_ Es
    · intro a b x y ha hb; simp only [ha, hb]
    · rintro a b (h | h)
      · simp only [h]
      · simp only [h]; split <;> simp_all
  · refine Finset.sum_congr rfl (fun l _ => ?_)
    have e := tally_flat (G := D.g f) hK hV (fun u v => ¬ TargetsCheap D R l Es.flatten u v) l
    unfold targetsDear
    rw [← e]
    unfold cnt
    rw [← esum_ite, ← esum_ite, ← esum_add]
    refine esum_congr Es (fun E hE u v hs => ?_)
    by_cases hx : cross l u v
    · have h1 := (hs.rel (hV E hE).2.1).pos
      have h2 := hx
      unfold cross at h2
      have h3 : min (pos u) (pos v) = l := by omega
      rw [ite_eq_left hx, ite_eq_left hx]
      unfold targetsLink
      rw [h3]
      by_cases ho : TargetsCheap D R l Es.flatten u v
      · rw [ite_eq_left ho, ite_eq_right (fun h => h.2 ho), add_zero]
      · rw [ite_eq_right ho, ite_eq_left ⟨hx, ho⟩]; ring
    · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right (fun h => hx h.1), add_zero]

/-- A crossing away from the owner is dear, if the owner is not in a fixed component. -/
theorem targets_rule_dear_le (hK : 0 < K) (hV : Valid (SAdj D.Adj D.port) Sum.inl Es) {l j e : ℕ}
    (ho : Owns D.port Es.flatten l j e) (hj : ¬ R j Es.flatten) : dear D.port l Es ≤ targetsDear D f R l Es := by
  classical
  unfold dear targetsDear
  rw [tally_flat (G := D.g f) hK hV]
  refine tally_le (G := D.g f) (fun u v _ _ hn => ?_)
  rintro ⟨h1 | ⟨i, w, h1, h2, h3⟩, -⟩
  · exact hn h1
  · obtain ⟨w', k1, k2, -⟩ := ho
    rw [k1] at h2
    obtain rfl := Option.some.inj h2
    obtain rfl : i = j := by omega
    exact hj h1

open Classical in
/-- **Every covering set of excursions**, for any rule that keeps the budget `hbud`: components that are not fixed have the
floor `b + x ω` and the round trip `b + T ω`. -/
theorem targets_rule_any {b x T : ℝ} (h0 : 0 ≤ σ) (hω : 0 < ω) (hx : 0 ≤ x) (hxT : x ≤ T) (hT : T ≤ 1) (hb : fl true = b)
    (hf : fl f = b + x * ω) (hlp : lp f = b + T * ω) (hK : 0 < K)
    (hV : Valid (SAdj D.Adj D.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten)
    (hbud : (∀ l, l ≤ K → cnt l Es % 2 = 1) →
      T * (((Finset.range K).filter (fun j => R j Es.flatten)).card : ℝ) ≤ (2 - (T - x)) * ((thrice (G := D.g f) Es).card : ℝ)) :
    K * (b + (1 + T) * ω) ≤ esum (targetsRuleW D f R Es.flatten) Es := by
  have hq' : 0 ≤ σ * ω := by positivity
  have hxω : 0 ≤ x * ω := by positivity
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  rw [targets_rule_cost hK hV, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcast : ∑ l ∈ Finset.range (K + 1), (cnt l Es : ℝ) = ((∑ l ∈ Finset.range (K + 1), cnt l Es : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hcast]
  -- the floor of each component
  let w : ℕ → ℝ := fun j => if R j Es.flatten then b else b + x * ω
  have hw : ∀ j < K, w j ≤ targetsIn D f R Es j := by
    intro j hj
    show (if _ then _ else _) ≤ _
    split_ifs with h
    · rw [targetsIn_fixed h, ← hb]; exact targets_floor hV hC true hj
    · rw [targetsIn_free h, ← hf]; exact targets_floor hV hC f hj
  let F := (Finset.range K).filter (fun j => R j Es.flatten)
  have hsw : ∑ j ∈ Finset.range K, w j = K * (b + x * ω) - x * ω * F.card := by
    have e : ∀ j ∈ Finset.range K, w j = (b + x * ω) - x * ω * (if R j Es.flatten then 1 else 0) := by
      intro j _
      show (if _ then _ else _) = _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_boole]
  have hD : ∀ S : Finset ℕ, S ⊆ Finset.range (K + 1) → ∑ l ∈ S, σ * ω * (targetsDear D f R l Es : ℝ) ≤
      ∑ l ∈ Finset.range (K + 1), σ * ω * (targetsDear D f R l Es : ℝ) := fun S hS =>
    Finset.sum_le_sum_of_subset_of_nonneg hS (fun l _ _ => by positivity)
  obtain ⟨N, hN⟩ := cnt_parity hV
  rcases Nat.mod_two_eq_zero_or_one N with hN2 | hN2
  · have h2 := even_sum (K := K) (fun l => cnt l Es) (fun l hl => by rw [hN l hl, hN2])
      (fun l l' hl hl' h => cnt_zero hV hC (D.port false) hl' hl h.1 h.2)
    have h2 : (2 * K : ℝ) ≤ ((∑ l ∈ Finset.range (K + 1), cnt l Es : ℕ) : ℝ) := by exact_mod_cast h2
    have h3 : K * b ≤ ∑ j ∈ Finset.range K, targetsIn D f R Es j := by
      have : ∑ _j ∈ Finset.range K, b ≤ ∑ j ∈ Finset.range K, targetsIn D f R Es j :=
        Finset.sum_le_sum (fun j hj => le_trans (by show b ≤ (if _ then _ else _); split_ifs <;> linarith)
          (hw j (Finset.mem_range.1 hj)))
      rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    have h4 := mul_le_mul_of_nonneg_left h2 hω.le
    have h6 := hD ∅ (Finset.empty_subset _)
    rw [Finset.sum_empty] at h6
    have h5 : 0 ≤ (1 - T) * (ω * K) := mul_nonneg (by linarith) (by positivity)
    nlinarith
  · have hodd : ∀ l, l ≤ K → cnt l Es % 2 = 1 := fun l hl => by rw [hN l hl, hN2]
    have hbud : T * (F.card : ℝ) ≤ (2 - (T - x)) * ((thrice (G := D.g f) Es).card : ℝ) := hbud hodd
    have h2 : (K + 1) + 2 * (thrice (G := D.g f) Es).card ≤ ∑ l ∈ Finset.range (K + 1), cnt l Es := by
      have : ∑ l ∈ Finset.range (K + 1), (1 + if 3 ≤ cnt l Es then 2 else 0) ≤ ∑ l ∈ Finset.range (K + 1), cnt l Es := by
        refine Finset.sum_le_sum (fun l hl => ?_)
        have := hodd l (by have := Finset.mem_range.1 hl; omega)
        split_ifs <;> omega
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.card_range] at this
      simp only [smul_eq_mul, mul_one] at this
      unfold thrice
      omega
    have h2 : ((K : ℝ) + 1) + 2 * (thrice (G := D.g f) Es).card ≤ ((∑ l ∈ Finset.range (K + 1), cnt l Es : ℕ) : ℝ) := by
      exact_mod_cast h2
    have h4 := mul_le_mul_of_nonneg_left h2 hω.le
    obtain ⟨J, E, hJE⟩ := owner_maps D.port Es.flatten
    have hOw : ∀ l ∈ Finset.Ico 1 K, Owns D.port Es.flatten l (J l) (E l) := by
      intro l hl
      obtain ⟨h5, h6⟩ := Finset.mem_Ico.1 hl
      obtain ⟨j, e, h7⟩ := inner_owns (G := D.g f) hC h5 h6
      rw [(hJE l j e h7).1, (hJE l j e h7).2]; exact h7
    have hinj : ∀ l ∈ Finset.Ico 1 K, ∀ l' ∈ Finset.Ico 1 K, J l = J l' → l = l' := by
      intro l hl l' hl' h
      have k3 := hOw l hl
      have k4 := hOw l' hl'
      rw [h] at k3
      exact owns_inj (G := D.g f) hV k3 k4
    let B := (Finset.Ico 1 K).filter (fun l => ¬ R (J l) Es.flatten)
    have hB : K ≤ B.card + F.card + 1 := by
      have k1 : ((Finset.Ico 1 K).filter (fun l => R (J l) Es.flatten)).card ≤ F.card := by
        refine Finset.card_le_card_of_injOn J (fun l hl => ?_) (fun l hl l' hl' h => ?_)
        · obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hl
          obtain ⟨w, -, -, h7, -⟩ := hOw l h5
          exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h7, h6⟩
        · exact hinj l (Finset.mem_filter.1 hl).1 l' (Finset.mem_filter.1 hl').1 h
      have k2 := Finset.card_filter_add_card_filter_not (s := Finset.Ico 1 K) (fun l => R (J l) Es.flatten)
      rw [Nat.card_Ico] at k2
      show K ≤ ((Finset.Ico 1 K).filter (fun l => ¬ R (J l) Es.flatten)).card + F.card + 1
      omega
    let S := B.filter (fun l => cnt (E l) Es = 1)
    have k1 : B.card ≤ S.card + (thrice (G := D.g f) Es).card :=
      card_once (G := D.g f) hV hC hodd B (fun l hl => ⟨_, hOw l (Finset.mem_filter.1 hl).1⟩)
    have hS : ∀ l ∈ S, l ∈ Finset.Ico 1 K ∧ ¬ R (J l) Es.flatten ∧ cnt (E l) Es = 1 := by
      intro l hl
      obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hl
      obtain ⟨h7, h8⟩ := Finset.mem_filter.1 h5
      exact ⟨h7, h8, h6⟩
    -- the owners that are not fixed and whose other cut is crossed once pay
    have k2 := charge (a := 0) (K := K) (X := fun j => targetsIn D f R Es j - w j) (S := S) (Q := ∅) (J := J)
      (fun j hj => sub_nonneg.2 (hw j (Finset.mem_range.1 hj)))
      (fun l hl l' hl' h => hinj l (hS l hl).1 l' (hS l' hl').1 h) (by
        intro l hl
        obtain ⟨w, -, -, h, -⟩ := hOw l (hS l hl).1
        exact Finset.mem_range.2 h) (by simp) (by simp)
    simp only [Finset.sum_empty, add_zero, mul_zero, zero_add, sub_zero] at k2
    have k2' : ∑ j ∈ Finset.range K, (targetsIn D f R Es j - w j) =
        ∑ j ∈ Finset.range K, targetsIn D f R Es j - ∑ j ∈ Finset.range K, w j := Finset.sum_sub_distrib _ _
    rw [k2', hsw] at k2
    have k3 : ∑ _l ∈ S, (T - x) * ω ≤ ∑ l ∈ S, ((targetsIn D f R Es (J l) - w (J l)) + σ * ω * (targetsDear D f R l Es : ℝ)) := by
      refine Finset.sum_le_sum (fun l hl => ?_)
      obtain ⟨h7, h8, h6⟩ := hS l hl
      have h10 := owner_pays (G := D.g f) h0 hω (targets_loopPays D f) hV hC (hOw l h7) h6
      have h11 : (dear D.port l Es : ℝ) ≤ targetsDear D f R l Es := by exact_mod_cast targets_rule_dear_le hK hV (hOw l h7) h8
      have h12 := mul_le_mul_of_nonneg_left h11 hq'
      have h13 : targetsIn D f R Es (J l) = inside (D.g f) Es (J l) := targetsIn_free h8
      have h14 : w (J l) = b + x * ω := ite_eq_right h8
      rw [h13, h14]
      have h10 : lp f - σ * ω + σ * ω ≤ inside (D.g f) Es (J l) + σ * ω * dear D.port l Es := h10
      linarith
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at k3
    have k4 := hD S (fun l hl => by have := Finset.mem_Ico.1 (hS l hl).1; exact Finset.mem_range.2 (by omega))
    have k5 : (K : ℝ) ≤ S.card + (thrice (G := D.g f) Es).card + F.card + 1 := by
      exact_mod_cast (by omega : K ≤ S.card + (thrice (G := D.g f) Es).card + F.card + 1)
    have k6 := mul_le_mul_of_nonneg_left k5 (show 0 ≤ (T - x) * ω from mul_nonneg (by linarith) hω.le)
    have k7 := mul_le_mul_of_nonneg_left hbud hω.le
    have k8 : 0 ≤ (1 - (T - x)) * ω := mul_nonneg (by linarith) hω.le
    nlinarith

/-- **A fixed component** returns inside, or one of its two cuts has a dear crossing. -/
theorem targets_rule_fixed_pays (hV : Valid (SAdj D.Adj D.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten)
    (hl : Loop Es) {j : ℕ} (hj : j < K) (hF : R j Es.flatten) :
    lp true ≤ targetsIn D f R Es j ∨ 1 ≤ targetsDear D f R j Es ∨ 1 ≤ targetsDear D f R (j + 1) Es := by
  by_cases h3 : 1 ≤ targetsDear D f R j Es
  · exact Or.inr (Or.inl h3)
  by_cases h4 : 1 ≤ targetsDear D f R (j + 1) Es
  · exact Or.inr (Or.inr h4)
  refine Or.inl ?_
  have := door_pays (G := D.g true) (targets_loopPays D true) hV hC hl hj (fun u v hs h1 h2 => ?_)
    (fun u v hs h1 h2 => ?_)
  · rw [targetsIn_fixed hF]
    have : lp true - σ * ω + σ * ω ≤ targetsCost D true Es j := this
    linarith
  · by_contra hn
    exact h3 (tally_pos (G := D.g f) (P := fun u v => ¬ TargetsCheap D R j Es.flatten u v) hs h1 h2
      (fun h => hn ((h.2 j hj hF).1 rfl)))
  · by_contra hn
    exact h4 (tally_pos (G := D.g f) (P := fun u v => ¬ TargetsCheap D R (j + 1) Es.flatten u v) hs h1 h2
      (fun h => hn ((h.2 j hj hF).2 rfl)))

/-- **Round trips, for any rule.**  No component claims more than `M ≤ σ/2` for a dear link, so each dear link can pay both
of its components. -/
theorem targets_rule_loop {b M : ℝ} (hω : 0 < ω) (hM : 2 * M ≤ σ) (hK : 0 < K)
    (hV : Valid (SAdj D.Adj D.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) (hl : Loop Es) {y : ℕ → ℝ}
    (hM0 : 0 ≤ M) (hy : ∀ j < K, y j * ω ≤ targetsIn D f R Es j - b +
      M * ω * ((targetsDear D f R j Es : ℝ) + targetsDear D f R (j + 1) Es)) :
    K * (b + 2 * ω) + ω * ∑ j ∈ Finset.range K, y j ≤ esum (targetsRuleW D f R Es.flatten) Es := by
  rw [targets_rule_cost hK hV, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := Finset.sum_le_sum (fun j hj => hy j (Finset.mem_range.1 hj))
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul] at h1
  have h2 := Finset.sum_range_succ (fun l => (targetsDear D f R l Es : ℝ)) K
  have h3 := Finset.sum_range_succ' (fun l => (targetsDear D f R l Es : ℝ)) K
  have h4 : (0 : ℝ) ≤ targetsDear D f R K Es := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ targetsDear D f R 0 Es := Nat.cast_nonneg _
  have h6 : ((K : ℝ) + 1) * 2 ≤ ∑ l ∈ Finset.range (K + 1), (cnt l Es : ℝ) := by
    have : ∑ _l ∈ Finset.range (K + 1), (2 : ℝ) ≤ ∑ l ∈ Finset.range (K + 1), (cnt l Es : ℝ) :=
      Finset.sum_le_sum (fun l hl' => by
        exact_mod_cast loop_two (G := D.g f) hK hV hC hl (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl')))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    push_cast at this; exact this
  set S := ∑ l ∈ Finset.range (K + 1), (targetsDear D f R l Es : ℝ)
  have h7 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have h8 := mul_le_mul_of_nonneg_left (show ∑ j ∈ Finset.range K, (targetsDear D f R j Es : ℝ) +
    ∑ j ∈ Finset.range K, (targetsDear D f R (j + 1) Es : ℝ) ≤ 2 * S by linarith) (show 0 ≤ M * ω by positivity)
  have h9 := mul_le_mul_of_nonneg_right hM (show 0 ≤ ω * S by positivity)
  have h10 := mul_le_mul_of_nonneg_left h6 hω.le
  nlinarith

/-- **The offline tour of the new level uses cheap links only.** -/
theorem targets_rule_tour (hV : Valid (SAdj D.Adj D.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) :
    ∃ P, P.head? = some (Sum.inl false) ∧ P.getLast? = some (Sum.inl true) ∧
      P.IsChain (SAdj D.Adj D.port) ∧ (∀ v, v ∈ P) ∧
        stepSum (targetsRuleW D f R Es.flatten) P ≤ K * p + (K + 1) * ω := by
  classical
  have hd : ∀ j, ∃ d : Bool, (R j Es.flatten → d = false) ∧ (¬ R j Es.flatten →
      (∀ (h : j < K) b, owner D.port Es.flatten j = some (Sum.inr (⟨j, h⟩, D.port b)) → d = b) ∧
      (∀ (h : j < K) b, owner D.port Es.flatten (j + 1) = some (Sum.inr (⟨j, h⟩, D.port b)) → (!d) = b)) := by
    intro j
    by_cases h : R j Es.flatten
    · exact ⟨false, fun _ => rfl, fun h' => (h' h).elim⟩
    · obtain ⟨d, d1, d2⟩ := choose_ports (D.g f) hV j
      exact ⟨d, fun h' => (h h').elim, fun _ => ⟨d1, d2⟩⟩
  choose d hd1 hd2 using hd
  have hT : ∀ j, ∃ P : List D.V, j < K → P.head? = some (D.port (d j)) ∧
      P.getLast? = some (D.port (!d j)) ∧ P.IsChain D.Adj ∧ (∀ v, v ∈ P) ∧
        stepSum (D.W (targetsMode D f R j Es.flatten) (Es.flatten.filterMap (comp j))) P ≤ p := by
    intro j
    by_cases hj : j < K
    · obtain ⟨P, hP⟩ := tour_dir (D.g (targetsMode D f R j Es.flatten)) (subs_valid hV j) (subs_cover hC hj) (d j)
      rw [subs_flatten] at hP
      exact ⟨P, fun _ => hP⟩
    · exact ⟨[], fun h => absurd h hj⟩
  choose T hT using hT
  refine level_walk (targetsRuleW D f R Es.flatten) p ω d T (fun j hj => ?_) (fun k hk => ?_)
  · obtain ⟨t1, t2, t3, t4, t5⟩ := hT j hj
    refine ⟨t1, t2, t3, t4, ?_⟩
    rw [stepSum_map]
    refine le_trans (le_of_eq (stepSum_congr _ (fun x y _ => ?_))) t5
    simp [targetsRuleW, glue, pos]
  · obtain ⟨a1, a2⟩ := stand_pos (K := K) D.port (fun j => !d j) (show k ≤ K + 1 by omega)
    obtain ⟨b1, b2⟩ := stand_pos (K := K) D.port d (show k + 1 ≤ K + 1 by omega)
    have hne : pos (stand K D.port (fun j => !d j) k) ≠ pos (stand K D.port d (k + 1)) := by omega
    have e : targetsRuleW D f R Es.flatten (stand K D.port (fun j => !d j) k) (stand K D.port d (k + 1)) =
        targetsLink D R Es.flatten (stand K D.port (fun j => !d j) k) (stand K D.port d (k + 1)) := by
      unfold targetsRuleW glue; rw [ite_eq_right hne]
    rw [e]
    unfold targetsLink
    rw [a1, b1, min_eq_left (Nat.le_succ k), ite_eq_left]
    constructor
    · obtain ⟨w, hw⟩ : ∃ w, owner D.port Es.flatten k = some w :=
        Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hC (stand K D.port d (k + 1)),
          decide_eq_true (⟨b2, Or.inr b1⟩ : atCut D.port k _)⟩)
      by_cases hF : ∃ i, R i Es.flatten ∧ pos w = i + 1
      · obtain ⟨i, h1, h2⟩ := hF
        exact Or.inr ⟨i, w, h1, hw, h2⟩
      left
      have hwc : atCut D.port k w := (owner_some hw).2
      have hnF : ∀ i, pos w = i + 1 → ¬ R i Es.flatten := fun i hi hFi => hF ⟨i, hFi, hi⟩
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
        have hd3 := hd2 i.val (hnF i.val rfl)
        rcases h with h | h
        · left
          simp only [pos] at h
          subst h
          have := hd3.2 hi b hw
          simp [stand, hi, this]
        · right
          simp only [pos] at h
          obtain rfl : i.val = k := by omega
          have := hd3.1 hi b hw
          simp [stand, hi, this]
    · intro j hj hF
      have hdF := hd1 j hF
      refine ⟨?_, ?_⟩
      · rintro rfl
        right; simp [stand, hj, hdF]
      · rintro rfl
        left; simp [stand, hj, hdF]

/-- The weights are symmetric. -/
theorem targets_rule_symm (h : List (Bool ⊕ (Fin K × D.V))) (u v) : targetsRuleW D f R h u v = targetsRuleW D f R h v u := by
  refine glue_symm (fun _ => D.W_symm _ _) (fun u v => ?_) u v
  have e : ∀ l u v, TargetsCheap D R l h u v → TargetsCheap D R l h v u := fun l u v c =>
    ⟨c.1.imp Or.symm id, fun j hj hF => ⟨fun h => ((c.2 j hj hF).1 h).symm, fun h => ((c.2 j hj hF).2 h).symm⟩⟩
  unfold targetsLink
  rw [min_comm (pos u) (pos v)]
  by_cases hp : TargetsCheap D R (min (pos v) (pos u)) h u v
  · rw [ite_eq_left hp, ite_eq_left (e _ _ _ hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun c => hp (e _ _ _ c))]

/-- **The weights at a visited node do not change any more**, if the rule decides on a component before any of its nodes and
any end node of its links was visited. -/
theorem targets_rule_stable (hR : ∀ j h v x, x ∈ h → Touch D.port j x ∨ pos x = j + 1 → (R j (h ++ [v]) ↔ R j h))
    (h : List (Bool ⊕ (Fin K × D.V))) (v x y) (hxy : SAdj D.Adj D.port x y) (hm : x ∈ h ∨ y ∈ h) :
    targetsRuleW D f R (h ++ [v]) x y = targetsRuleW D f R h x y := by
  classical
  rcases hxy with ⟨i, x, y, rfl, rfl, h'⟩ | ⟨p1, p2, p3⟩
  · have key : ∀ h' : List (Bool ⊕ (Fin K × D.V)), targetsRuleW D f R h' (Sum.inr (i, x)) (Sum.inr (i, y)) =
        D.W (targetsMode D f R i.val h') (h'.filterMap (comp i.val)) x y := fun h' => ite_eq_left rfl
    have e : targetsMode D f R i.val (h ++ [v]) = targetsMode D f R i.val h := by
      unfold targetsMode
      rcases hm with hm | hm
      · exact if_congr (hR i.val h v _ hm (Or.inr rfl)) rfl rfl
      · exact if_congr (hR i.val h v _ hm (Or.inr rfl)) rfl rfl
    rw [key, key, e, List.filterMap_append]
    refine W_append (G := D.g (targetsMode D f R i.val h)) h' ?_ _
    rcases hm with hm | hm
    · exact Or.inl (List.mem_filterMap.2 ⟨_, hm, by simp [comp]⟩)
    · exact Or.inr (List.mem_filterMap.2 ⟨_, hm, by simp [comp]⟩)
  · have hne : pos x ≠ pos y := by omega
    obtain ⟨z, hz, hzc⟩ : ∃ z ∈ h, atCut D.port (min (pos x) (pos y)) z := by
      rcases hm with hm | hm
      · exact ⟨x, hm, p1, by omega⟩
      · exact ⟨y, hm, p2, by omega⟩
    have key : ∀ h' : List (Bool ⊕ (Fin K × D.V)), targetsRuleW D f R h' x y = targetsLink D R h' x y := by
      intro h'; unfold targetsRuleW glue; rw [ite_eq_right hne]
    have ho : owner D.port (h ++ [v]) (min (pos x) (pos y)) = owner D.port h (min (pos x) (pos y)) := by
      cases hc : owner D.port h (min (pos x) (pos y)) with
      | none => exact absurd hzc (owner_none.1 hc z hz)
      | some w => exact owner_append hc [v]
    rw [key, key]
    obtain ⟨l, hl⟩ : ∃ l, l = min (pos x) (pos y) := ⟨_, rfl⟩
    rw [← hl] at hzc ho
    have hfx : ∀ j, l = j ∨ l = j + 1 → (R j (h ++ [v]) ↔ R j h) := by
      rintro j (rfl | rfl)
      · exact hR _ h v z hz (Or.inl (Or.inl hzc))
      · exact hR _ h v z hz (Or.inl (Or.inr hzc))
    have hiff : TargetsCheap D R l (h ++ [v]) x y ↔ TargetsCheap D R l h x y := by
      unfold TargetsCheap
      rw [ho]
      refine and_congr (or_congr Iff.rfl ?_) ?_
      · refine exists_congr (fun i => exists_congr (fun w => ?_))
        constructor
        · rintro ⟨k1, k2, k3⟩
          have := (owner_some k2).2.2
          exact ⟨(hfx i (by omega)).1 k1, k2, k3⟩
        · rintro ⟨k1, k2, k3⟩
          have := (owner_some k2).2.2
          exact ⟨(hfx i (by omega)).2 k1, k2, k3⟩
      · refine forall_congr' (fun j => forall_congr' (fun hj => ?_))
        constructor
        · intro c f
          exact ⟨fun e => (c ((hfx j (Or.inl e)).2 f)).1 e, fun e => (c ((hfx j (Or.inr e)).2 f)).2 e⟩
        · intro c f
          exact ⟨fun e => (c ((hfx j (Or.inl e)).1 f)).1 e, fun e => (c ((hfx j (Or.inr e)).1 f)).2 e⟩
    unfold targetsLink
    rw [← hl]
    by_cases hp : TargetsCheap D R l h x y
    · rw [ite_eq_left hp, ite_eq_left (hiff.2 hp)]
    · rw [ite_eq_right hp, ite_eq_right (fun c => hp (hiff.1 c))]

/-- The weights are at least the lower estimates. -/
theorem targets_rule_lo_le (h0 : 0 ≤ σ) (hω : 0 < ω) (h : List (Bool ⊕ (Fin K × D.V))) (u v) :
    glue (fun _ => D.lo) (fun _ _ => ω) ω u v ≤ targetsRuleW D f R h u v := by
  unfold targetsRuleW
  refine glue_le (fun _ => D.lo_le _ _) (fun u v => ?_) le_rfl u v
  unfold targetsLink
  split_ifs
  · exact le_rfl
  · nlinarith

/-- The weights are at most `1 + σ` times the lower estimates. -/
theorem targets_rule_le_hi (h0 : 0 ≤ σ) (hω : 0 < ω) (h : List (Bool ⊕ (Fin K × D.V))) (u v) :
    targetsRuleW D f R h u v ≤ (1 + σ) * glue (fun _ => D.lo) (fun _ _ => ω) ω u v := by
  unfold targetsRuleW
  rw [← glue_mul]
  refine glue_le (fun _ => D.le_hi _ _) (fun u v => ?_) (by nlinarith) u v
  unfold targetsLink
  split_ifs <;> nlinarith

/-! ## The rule: count the fixed components -/

variable (D f) in
open Classical in
/-- The components fixed along a walk, last node first.  A component is decided on when its first link is seen, before any of its
nodes is visited.  It is fixed if it is not free and the budget allows it: `w` times the number of components fixed so far,
plus `5`, is at most `2 - w` times the number of unpaid cuts. -/
noncomputable def targetsRev (w : ℝ) : List (Bool ⊕ (Fin K × D.V)) → Finset ℕ
  | [] => ∅
  | v :: r => targetsRev w r ∪ (Finset.range K).filter (fun j => ¬ ShortFree w j ∧ Touch D.port j v ∧
      (∀ u ∈ r, ¬ Touch D.port j u ∧ pos u ≠ j + 1) ∧
        w * ((targetsRev w r).card : ℝ) + 5 ≤ (2 - w) * ((unpaid (D.g f) r.reverse).card : ℝ))

variable (D f) in
/-- **The component `j` is fixed** after the walk `h`. -/
def TargetsFixed (w : ℝ) (j : ℕ) (h : List (Bool ⊕ (Fin K × D.V))) : Prop := j ∈ targetsRev D f w h.reverse

theorem targetsFixed_append {w : ℝ} {j : ℕ} {h : List (Bool ⊕ (Fin K × D.V))} {v} :
    TargetsFixed D f w j (h ++ [v]) ↔ TargetsFixed D f w j h ∨ (j < K ∧ ¬ ShortFree w j ∧ Touch D.port j v ∧
      (∀ u ∈ h, ¬ Touch D.port j u ∧ pos u ≠ j + 1) ∧
        w * ((targetsRev D f w h.reverse).card : ℝ) + 5 ≤ (2 - w) * ((unpaid (D.g f) h).card : ℝ)) := by
  classical
  unfold TargetsFixed
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, targetsRev, Finset.mem_union,
    Finset.mem_filter, Finset.mem_range, List.reverse_reverse]
  simp only [List.mem_reverse]

theorem targetsFixed_mono {w : ℝ} {j : ℕ} {g h : List (Bool ⊕ (Fin K × D.V))} (hg : g <+: h)
    (hF : TargetsFixed D f w j g) : TargetsFixed D f w j h := by
  obtain ⟨r, rfl⟩ := hg
  induction r using List.reverseRecOn with
  | nil => simpa using hF
  | append_singleton r v ih => rw [← List.append_assoc]; exact targetsFixed_append.2 (Or.inl ih)

/-- A fixed component is not free, and an end node of one of its links was visited. -/
theorem targetsFixed_prop {w : ℝ} {j : ℕ} {h : List (Bool ⊕ (Fin K × D.V))} (hF : TargetsFixed D f w j h) :
    j < K ∧ ¬ ShortFree w j ∧ ∃ u ∈ h, Touch D.port j u := by
  induction h using List.reverseRecOn with
  | nil => simp [TargetsFixed, targetsRev] at hF
  | append_singleton h v ih =>
    rcases targetsFixed_append.1 hF with h1 | ⟨h1, h2, h3, -⟩
    · obtain ⟨a, b, u, hu, c⟩ := ih h1
      exact ⟨a, b, u, List.mem_append_left _ hu, c⟩
    · exact ⟨h1, h2, v, by simp, h3⟩

/-- The rule decides once. -/
theorem targetsFixed_stable (w : ℝ) (j : ℕ) (h : List (Bool ⊕ (Fin K × D.V))) (v x) (hx : x ∈ h)
    (ht : Touch D.port j x ∨ pos x = j + 1) : TargetsFixed D f w j (h ++ [v]) ↔ TargetsFixed D f w j h := by
  rw [targetsFixed_append]
  refine or_iff_left ?_
  rintro ⟨-, -, -, h4, -⟩
  exact ht.elim (h4 x hx).1 (h4 x hx).2

/-- **The budget**: few components are fixed, measured by the unpaid cuts at some moment. -/
theorem targets_fixed_card {w : ℝ} (h0 : 0 ≤ w) (h : List (Bool ⊕ (Fin K × D.V))) :
    targetsRev D f w h.reverse = ∅ ∨ ∃ g, g <+: h ∧
      w * ((targetsRev D f w h.reverse).card : ℝ) + 5 ≤ (2 - w) * ((unpaid (D.g f) g).card : ℝ) + 3 * w := by
  classical
  induction h using List.reverseRecOn with
  | nil => exact Or.inl (by simp [targetsRev])
  | append_singleton h v ih =>
    by_cases hn : ∃ j, j ∈ targetsRev D f w (h ++ [v]).reverse ∧ j ∉ targetsRev D f w h.reverse
    · obtain ⟨j, h1, h2⟩ := hn
      have h1 := (targetsFixed_append.1 (show TargetsFixed D f w j (h ++ [v]) from h1)).resolve_left h2
      refine Or.inr ⟨h, List.prefix_append _ _, ?_⟩
      have hsub : targetsRev D f w (h ++ [v]).reverse ⊆
          targetsRev D f w h.reverse ∪ {pos v, pos v - 1, pos v - 2} := by
        intro i hi
        rcases targetsFixed_append.1 (show TargetsFixed D f w i (h ++ [v]) from hi) with h3 | ⟨-, -, h3, -⟩
        · exact Finset.mem_union_left _ h3
        · refine Finset.mem_union_right _ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases h3 with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
      have k := (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_le_three) _))
      have k : ((targetsRev D f w (h ++ [v]).reverse).card : ℝ) ≤ (targetsRev D f w h.reverse).card + 3 := by
        exact_mod_cast k
      have := mul_le_mul_of_nonneg_left k h0
      linarith [h1.2.2.2.2]
    · push Not at hn
      have e : targetsRev D f w (h ++ [v]).reverse = targetsRev D f w h.reverse := by
        refine Finset.Subset.antisymm hn (fun j hj => ?_)
        exact targetsFixed_append.2 (Or.inl (show TargetsFixed D f w j h from hj))
      rw [e]
      exact ih.imp id (fun ⟨g, g1, g2⟩ => ⟨g, g1.trans (List.prefix_append _ _), g2⟩)

open Classical in
/-- **From port to port the rule keeps its budget**: cuts left unpaid are crossed three times. -/
theorem targets_budget {w : ℝ} (hσ : 0 ≤ σ) (hω : 0 < ω) (h0 : 0 ≤ w) (h1 : w ≤ 1) (hK : 0 < K)
    (hV : Valid (SAdj D.Adj D.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten)
    (hodd : ∀ l, l ≤ K → cnt l Es % 2 = 1) :
    w * (((Finset.range K).filter (fun j => TargetsFixed D f w j Es.flatten)).card : ℝ) ≤
      (2 - w) * ((thrice (G := D.g f) Es).card : ℝ) := by
  have t0 : (0 : ℝ) ≤ (thrice (G := D.g f) Es).card := Nat.cast_nonneg _
  have e : (Finset.range K).filter (fun j => TargetsFixed D f w j Es.flatten) = targetsRev D f w Es.flatten.reverse := by
    ext j
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨(targetsFixed_prop (show TargetsFixed D f w j Es.flatten from h)).1, h⟩⟩
  rw [e]
  rcases targets_fixed_card (D := D) (f := f) h0 Es.flatten with h | ⟨g, g1, g2⟩
  · rw [h, Finset.card_empty, Nat.cast_zero, mul_zero]
    exact mul_nonneg (by linarith) t0
  · have hne : g ≠ [] := by
      rintro rfl
      have : (unpaid (D.g f) ([] : List (Bool ⊕ (Fin K × D.V)))).card = 0 := by
        rw [Finset.card_eq_zero]
        unfold unpaid
        refine Finset.filter_eq_empty_iff.2 (fun l _ => ?_)
        rintro ⟨w, j, ho, -⟩
        simp [owner] at ho
      rw [this, Nat.cast_zero, mul_zero] at g2
      have : 0 ≤ w * ((targetsRev D f w Es.flatten.reverse).card : ℝ) := by positivity
      linarith
    have k : ((unpaid (D.g f) g).card : ℝ) ≤ (thrice (G := D.g f) Es).card + 2 := by
      exact_mod_cast unpaid_le (G := D.g f) hσ hω (targets_loopPays D f) hK hV hC hodd g1 hne
    have := mul_le_mul_of_nonneg_left k (by linarith : (0 : ℝ) ≤ 2 - w)
    linarith

end level

/-! ## Counting the gains of a round trip -/

open Classical in
/-- **The mean gain.**  Before `j₀` the components in `U` were left unpaid, and there are few of them compared with the fixed ones
in `F`; behind `j₀` all components but the free ones gain `M`. -/
theorem targets_count {w M x : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (hx : x ≤ M) (hM : M - x ≤ 1) {K : ℕ} {d : Bool} {j₀ : ℕ}
    (hj : j₀ < K) {y : ℕ → ℝ} {F U : ℕ → Prop} (y0 : ∀ j, x ≤ y j) (y1 : ∀ j, F j → M ≤ y j)
    (y2 : ∀ j, Before d j j₀ → ¬ F j → ¬ U j → w / 2 * x + (1 - w / 2) * M ≤ y j)
    (y3 : ∀ j < K, ¬ Before d j j₀ → j ≠ j₀ → ¬ ShortFree w j → M ≤ y j)
    (hU : (2 - w) * ((((Finset.range K).filter (fun j => Before d j j₀)).filter (fun j => ¬ F j ∧ U j)).card : ℝ) ≤
      w * ((((Finset.range K).filter (fun j => Before d j j₀)).filter F).card : ℝ) + 7) :
    K * (w / 2 * x + (1 - w / 2) * M) - 7 ≤ ∑ j ∈ Finset.range K, y j := by
  set Y := w / 2 * x + (1 - w / 2) * M with hY
  have e1 : M - Y = w / 2 * (M - x) := by rw [hY]; ring
  have e2 : Y - x = (1 - w / 2) * (M - x) := by rw [hY]; ring
  have hMx : 0 ≤ M - x := by linarith
  have p1 : 0 ≤ M - Y := by rw [e1]; positivity
  have p2 : 0 ≤ Y - x := by rw [e2]; exact mul_nonneg (by linarith) hMx
  set B := (Finset.range K).filter (fun j => Before d j j₀) with hB
  set B' := (Finset.range K).filter (fun j => ¬ Before d j j₀) with hB'
  have c0 : (B.card : ℝ) + B'.card = K := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range K) (fun j => Before d j j₀)
    rw [Finset.card_range] at this
    exact_mod_cast this
  -- before `j₀`
  have s1 : Y * B.card + (M - Y) * (B.filter F).card - (Y - x) * (B.filter (fun j => ¬ F j ∧ U j)).card ≤
      ∑ j ∈ B, y j := by
    have : ∑ j ∈ B, (Y + (M - Y) * (if F j then 1 else 0) - (Y - x) * (if ¬ F j ∧ U j then 1 else 0)) ≤ ∑ j ∈ B, y j := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hb := (Finset.mem_filter.1 hj).2
      by_cases hF : F j
      · rw [ite_eq_left hF, ite_eq_right (fun h => h.1 hF)]; linarith [y1 j hF]
      · by_cases hu : U j
        · rw [ite_eq_right hF, ite_eq_left ⟨hF, hu⟩]; linarith [y0 j]
        · rw [ite_eq_right hF, ite_eq_right (fun h => hu h.2)]; linarith [y2 j hb hF hu]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole] at this
    linarith
  -- behind `j₀`
  have s2 : M * B'.card - (M - x) * ∑ j ∈ B', shortFr w j - (M - x) ≤ ∑ j ∈ B', y j := by
    have : ∑ j ∈ B', (M - (M - x) * shortFr w j - (if j = j₀ then M - x else 0)) ≤ ∑ j ∈ B', y j := by
      refine Finset.sum_le_sum (fun j hj' => ?_)
      obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hj'
      have k1 := Finset.mem_range.1 k1
      by_cases e : j = j₀
      · rw [ite_eq_left e]
        rcases shortFr_cases w j with ⟨-, e'⟩ | ⟨-, e'⟩ <;> rw [e'] <;> linarith [y0 j]
      · rw [ite_eq_right e]
        rcases shortFr_cases w j with ⟨-, e'⟩ | ⟨h, e'⟩
        · rw [e']; linarith [y0 j]
        · rw [e']; linarith [y3 j k1 k2 e h]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_ite_eq' B' j₀ (fun _ => M - x)] at this
    split_ifs at this <;> linarith
  have s3 : ∑ j ∈ B, shortFr w j + ∑ j ∈ B', shortFr w j = ∑ j ∈ Finset.range K, shortFr w j :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have s4 : ∑ j ∈ B, y j + ∑ j ∈ B', y j = ∑ j ∈ Finset.range K, y j := Finset.sum_filter_add_sum_filter_not _ _ _
  have s5 := short_free_le h0 h1 K
  have s6 : w * (B.card : ℝ) - 3 ≤ 2 * ∑ j ∈ B, shortFr w j := short_free_side h0 h1 d hj
  have s7 : 2 * ∑ j ∈ B', shortFr w j ≤ w * B'.card + 4 := by
    have : w * ((K : ℝ) + 1) = w * B.card + w * B'.card + w := by rw [← c0]; ring
    linarith
  have s8 := mul_le_mul_of_nonneg_left s7 hMx
  have s9 := mul_le_mul_of_nonneg_left hU hMx
  rw [← s4, ← c0]
  rw [e1, e2] at s1
  have s10 : M * (B'.card : ℝ) = Y * B'.card + w / 2 * (M - x) * B'.card := by
    have : M = Y + w / 2 * (M - x) := by linarith
    calc M * (B'.card : ℝ) = (Y + w / 2 * (M - x)) * B'.card := by rw [← this]
      _ = _ := by ring
  nlinarith

/-- The mean gain if all components but the free ones are fixed. -/
theorem targets_count_all {w M x : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (hx : x ≤ M) (hM : M - x ≤ 1) {K : ℕ} {y : ℕ → ℝ}
    (y0 : ∀ j, x ≤ y j) (y1 : ∀ j < K, ¬ ShortFree w j → M ≤ y j) :
    K * (w / 2 * x + (1 - w / 2) * M) - 7 ≤ ∑ j ∈ Finset.range K, y j := by
  have : ∑ j ∈ Finset.range K, (M - (M - x) * shortFr w j) ≤ ∑ j ∈ Finset.range K, y j := by
    refine Finset.sum_le_sum (fun j hj => ?_)
    rcases shortFr_cases w j with ⟨-, e'⟩ | ⟨h, e'⟩
    · rw [e']; linarith [y0 j]
    · rw [e']; linarith [y1 j (Finset.mem_range.1 hj) h]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.card_range] at this
  have hMx : 0 ≤ M - x := by linarith
  have k := mul_le_mul_of_nonneg_left (short_free_le h0 h1 K) hMx
  have k2 := mul_le_mul_of_nonneg_left h1 hMx
  nlinarith

section level

variable {σ p ω : ℝ} {fl lp : Bool → ℝ} {D : TargetsDuo σ p ω fl lp} {K : ℕ} {f : Bool}
  {Es : List (List (Bool ⊕ (Fin K × D.V)))}

/-- **What a round trip pays** under the rule: the mean of `x` for the free and `M` for the fixed components, but for `7 ω`. -/
theorem targets_round {w b x T M : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (hω : 0 < ω) (hx0 : 0 ≤ x) (hxM : x ≤ M)
    (hM1 : M ≤ 1) (hMσ : 2 * M ≤ σ) (hTM : T - x ≤ M) (hY : w / 2 * x + (1 - w / 2) * M ≤ T)
    (hb : fl true = b) (hb' : lp true = b + M * ω) (hf : fl f = b + x * ω) (hf' : lp f = b + T * ω) (hK : 0 < K)
    (hV : Valid (SAdj D.Adj D.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) (hl : Loop Es) :
    K * (b + 2 * ω) + ω * (K * (w / 2 * x + (1 - w / 2) * M) - 7) ≤
      esum (targetsRuleW D f (TargetsFixed D f w) Es.flatten) Es := by
  classical
  have hM0 : 0 ≤ M := hx0.trans hxM
  have hσ : 0 ≤ σ := by linarith
  have hσω : 0 ≤ σ * ω := by positivity
  have hMω : 0 ≤ M * ω := by positivity
  have hxT : x ≤ T := by
    refine le_trans ?_ hY
    have := mul_nonneg (show 0 ≤ 1 - w / 2 by linarith) (show 0 ≤ M - x by linarith)
    nlinarith
  let R := TargetsFixed D f w (K := K)
  let δ : ℕ → ℝ := fun l => (targetsDear D f R l Es : ℝ)
  have hδ0 : ∀ l, 0 ≤ δ l := fun l => Nat.cast_nonneg _
  have hδ1 : ∀ l, 1 ≤ targetsDear D f R l Es → M * ω ≤ M * ω * δ l := fun l h => by
    have : (1 : ℝ) ≤ δ l := Nat.one_le_cast.2 h
    nlinarith
  have hδ2 : ∀ l, 0 ≤ M * ω * δ l := fun l => mul_nonneg hMω (hδ0 l)
  -- a fixed component gains `M`
  have gF : ∀ j < K, R j Es.flatten → M * ω ≤ targetsIn D f R Es j - b + M * ω * (δ j + δ (j + 1)) := by
    intro j hj hF
    have k0 : b ≤ targetsIn D f R Es j := by rw [targetsIn_fixed hF, ← hb]; exact targets_floor hV hC true hj
    have k1 := hδ2 j
    have k2 := hδ2 (j + 1)
    rcases targets_rule_fixed_pays (f := f) hV hC hl hj hF with h | h | h
    · rw [hb'] at h; linarith
    · linarith [hδ1 _ h]
    · linarith [hδ1 _ h]
  -- any other component gains `x`
  have gx : ∀ j < K, ¬ R j Es.flatten → x * ω ≤ targetsIn D f R Es j - b + M * ω * (δ j + δ (j + 1)) := by
    intro j hj hF
    have k0 : b + x * ω ≤ targetsIn D f R Es j := by rw [targetsIn_free hF, ← hf]; exact targets_floor hV hC f hj
    linarith [hδ2 j, hδ2 (j + 1)]
  suffices H : ∃ y : ℕ → ℝ, (∀ j < K, y j * ω ≤ targetsIn D f R Es j - b + M * ω * (δ j + δ (j + 1))) ∧
      K * (w / 2 * x + (1 - w / 2) * M) - 7 ≤ ∑ j ∈ Finset.range K, y j by
    obtain ⟨y, hy, hs⟩ := H
    refine le_trans ?_ (targets_rule_loop (D := D) (f := f) (R := R) hω hMσ hK hV hC hl hM0 hy)
    have := mul_le_mul_of_nonneg_left hs hω.le
    linarith
  let N := (Finset.range K).filter (fun j => ¬ ShortFree w j ∧ ¬ R j Es.flatten)
  rcases N.eq_empty_or_nonempty with hN | hN
  · refine ⟨fun j => if R j Es.flatten then M else x, fun j hj => ?_, ?_⟩
    · show (if _ then _ else _) * ω ≤ _
      split_ifs with h
      · exact gF j hj h
      · exact gx j hj h
    · refine targets_count_all h0 h1 hxM (by linarith) (fun j => ?_) (fun j hj hn => ?_)
      · show x ≤ (if _ then _ else _)
        split_ifs <;> linarith
      · have : R j Es.flatten := by
          by_contra h
          have : j ∈ N := Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hn, h⟩
          rw [hN] at this; simp at this
        show M ≤ (if _ then _ else _)
        rw [ite_eq_left this]
  obtain ⟨d, hb0, -⟩ := loop_ends (G := D.g f) hV hC hl
  -- the last component that is neither free nor fixed
  obtain ⟨j₀, hj₀, hlast⟩ : ∃ j₀ ∈ N, ∀ j ∈ N, ¬ Before d j₀ j := by
    cases d
    · obtain ⟨m, hm, h⟩ := Finset.exists_max_image N id hN
      exact ⟨m, hm, fun j hj => not_lt.2 (h j hj)⟩
    · obtain ⟨m, hm, h⟩ := Finset.exists_min_image N id hN
      exact ⟨m, hm, fun j hj => not_lt.2 (h j hj)⟩
  obtain ⟨hjK, hfr₀, hfx₀⟩ := Finset.mem_filter.1 hj₀
  have hjK := Finset.mem_range.1 hjK
  obtain ⟨g, v, hd⟩ := decided_exists (port := D.port) (j := j₀) (h := Es.flatten)
    ⟨Sum.inr (⟨j₀, hjK⟩, D.port false), hC _, Or.inl ⟨⟨false, rfl⟩, Or.inr rfl⟩⟩
  obtain ⟨d1, d2, d3⟩ := id hd
  have hg : g <+: Es.flatten := (List.prefix_append g [v]).trans d1
  have hgc := (con_chain (G := D.g f) hV hl).prefix hg
  obtain ⟨r, hr⟩ := id hg
  have hhead : ∀ x, g.head? = some x → x = Sum.inl d := by
    intro x hx
    have hb0 := hb0
    rw [← hr] at hb0
    cases g with
    | nil => simp at hx
    | cons y g =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hx hb0
      rw [← hx, hb0]
  -- the nodes of `g` are before `j₀`
  have hside : ∀ u ∈ g, if d then j₀ + 1 < pos u else pos u ≤ j₀ := by
    intro u hu
    cases d
    · exact side_all hjK.le g hgc hhead (fun u hu h => d2 u hu (Or.inl h)) u hu
    · exact side_all (show j₀ + 1 ≤ K from hjK) g hgc hhead (fun u hu h => d2 u hu (Or.inr h)) u hu
  have hun : (2 - w) * ((unpaid (D.g f) g).card : ℝ) < w * ((targetsRev D f w g.reverse).card : ℝ) + 5 := by
    by_contra h
    refine hfx₀ (targetsFixed_mono d1 (targetsFixed_append.2 (Or.inr ⟨hjK, hfr₀, d3, fun u hu => ⟨d2 u hu, ?_⟩, not_lt.1 h⟩)))
    have := hside u hu
    cases d
    · have this : pos u ≤ j₀ := this
      omega
    · have this : j₀ + 1 < pos u := this
      omega
  let U : ℕ → Prop := fun j => shortOut d j = shortIn d j₀ ∨ shortOut d j ∈ unpaid (D.g f) g
  -- a component that was paid for gains `T`
  have gT : ∀ j < K, ¬ R j Es.flatten → Before d j j₀ → ¬ U j →
      T * ω ≤ targetsIn D f R Es j - b + M * ω * (δ j + δ (j + 1)) := by
    intro j hj hF z hu
    have hu : ¬ (shortOut d j = shortIn d j₀ ∨ shortOut d j ∈ unpaid (D.g f) g) := hu
    push Not at hu
    obtain ⟨hn1, z2⟩ := hu
    have z1 : Before d (shortOut d j) (shortIn d j₀) := by
      cases d
      · have z : j < j₀ := z
        have hn1 : j + 1 ≠ j₀ := hn1
        show j + 1 < j₀
        omega
      · have z : j₀ < j := z
        have hn1 : j ≠ j₀ + 1 := hn1
        show j₀ + 1 < j
        omega
    have hoK : shortOut d j ≤ K := by unfold shortOut; split_ifs <;> omega
    have ho : Owns D.port g (shortOut d j) j (shortIn d j) := short_owns (G := D.g f) hV hl hb0 hd hj z1
    have hp : lp f - σ * ω + σ * ω ≤ pay (D.g f) (shortOut d j) j g := short_paid (G := D.g f) ho hoK z2
    obtain ⟨w', k1, -⟩ := id ho
    have k2 := pay_mono (G := D.g f) hσ hω (r := r) (j := j) ((flat_chain (G := D.g f) hV).prefix hg) k1
    rw [hr, pay_flat (G := D.g f) hK hV] at k2
    have k3 := ho.append r
    rw [hr] at k3
    have k4 : (dear D.port (shortOut d j) Es : ℝ) ≤ δ (shortOut d j) :=
      Nat.cast_le.2 (targets_rule_dear_le (f := f) hK hV k3 hF)
    have k5 := mul_le_mul_of_nonneg_left k4 hσω
    have k6 : targetsIn D f R Es j = inside (D.g f) Es j := targetsIn_free hF
    have k7 : b + x * ω ≤ targetsIn D f R Es j := by rw [targetsIn_free hF, ← hf]; exact targets_floor hV hC f hj
    have k8 : lp f ≤ targetsIn D f R Es j + σ * ω * δ (shortOut d j) := by
      rw [k6]
      have k2 : pay (D.g f) (shortOut d j) j g ≤
        inside (D.g f) Es j + σ * ω * dear D.port (shortOut d j) Es := k2
      linarith
    have k9 : M * ω * δ (shortOut d j) ≤ M * ω * (δ j + δ (j + 1)) := by
      have a1 := hδ2 j
      have a2 := hδ2 (j + 1)
      unfold shortOut
      split_ifs <;> linarith
    rcases Nat.eq_zero_or_pos (targetsDear D f R (shortOut d j) Es) with e | e
    · have e : δ (shortOut d j) = 0 := by show ((targetsDear D f R (shortOut d j) Es : ℕ) : ℝ) = 0; rw [e]; simp
      rw [e, mul_zero, add_zero, hf'] at k8
      linarith [hδ2 j, hδ2 (j + 1)]
    · have := hδ1 _ e
      have := mul_le_mul_of_nonneg_right hTM hω.le
      linarith
  refine ⟨fun j => if R j Es.flatten then M else if Before d j j₀ ∧ ¬ U j then T else x, fun j hj => ?_, ?_⟩
  · show (if _ then _ else _) * ω ≤ _
    split_ifs with h h'
    · exact gF j hj h
    · exact gT j hj h h'.1 h'.2
    · exact gx j hj h
  refine targets_count (F := fun j => R j Es.flatten) (U := U) h0 h1 hxM (by linarith) (d := d) hjK (fun j => ?_)
    (fun j h => ?_) (fun j z h h' => ?_) (fun j hj z e h => ?_) ?_
  · show x ≤ (if _ then _ else _)
    split_ifs <;> linarith
  · show M ≤ (if _ then _ else _)
    rw [ite_eq_left h]
  · show _ ≤ (if _ then _ else _)
    rw [ite_eq_right h, ite_eq_left ⟨z, h'⟩]; exact hY
  · have : R j Es.flatten := by
      by_contra hn
      have k1 := hlast j (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, h, hn⟩)
      cases d
      · have k1 : ¬ j₀ < j := k1
        have z : ¬ j < j₀ := z
        omega
      · have k1 : ¬ j < j₀ := k1
        have z : ¬ j₀ < j := z
        omega
    show M ≤ (if _ then _ else _)
    rw [ite_eq_left this]
  · set B := (Finset.range K).filter (fun j => Before d j j₀) with hBdef
    have c2 : ((targetsRev D f w g.reverse).card : ℝ) ≤ (B.filter (fun j => R j Es.flatten)).card := by
      refine Nat.cast_le.2 (Finset.card_le_card (fun j hj => ?_))
      have hj : TargetsFixed D f w j g := hj
      obtain ⟨k1, -, u, k3, k4⟩ := targetsFixed_prop hj
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_range.2 k1, ?_⟩, targetsFixed_mono hg hj⟩
      have hp : isPort D.port u := k4.elim (fun h => h.1) (fun h => h.1)
      have hpos : pos u = j ∨ pos u = j + 1 ∨ pos u = j + 2 := by
        rcases k4 with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
      have hn1 : ¬ (pos u = j₀ ∨ pos u = j₀ + 1) := fun h => d2 u k3 (Or.inl ⟨hp, h⟩)
      have hn2 : ¬ (pos u = j₀ + 1 ∨ pos u = j₀ + 1 + 1) := fun h => d2 u k3 (Or.inr ⟨hp, h⟩)
      have k5 := hside u k3
      cases d
      · have k5 : pos u ≤ j₀ := k5
        show j < j₀
        omega
      · have k5 : j₀ + 1 < pos u := k5
        show j₀ < j
        omega
    have c3 : ((B.filter (fun j => ¬ R j Es.flatten ∧ U j)).card : ℝ) ≤ (unpaid (D.g f) g).card + 1 := by
      have k1 : (B.filter (fun j => ¬ R j Es.flatten ∧ U j)).card ≤ (insert (shortIn d j₀) (unpaid (D.g f) g)).card := by
        refine Finset.card_le_card_of_injOn (shortOut d) (fun j hj => ?_) (fun x _ y _ h => ?_)
        · exact Finset.mem_insert.2 (Finset.mem_filter.1 hj).2.2
        · cases d
          · exact Nat.succ_injective h
          · exact h
      exact_mod_cast k1.trans (Finset.card_insert_le _ _)
    have c4 := mul_le_mul_of_nonneg_left c3 (show 0 ≤ 2 - w by linarith)
    have c5 := mul_le_mul_of_nonneg_left c2 h0
    have c6 : (2 - w) * ((B.filter (fun j => ¬ R j Es.flatten ∧ U j)).card : ℝ) ≤
        w * ((B.filter (fun j => R j Es.flatten)).card : ℝ) + 7 := by linarith
    convert c6

end level

/-! ## Two levels at a time -/

/-- The floors of the two modes: `b` in mode `true`, `b + x ω` in mode `false`. -/
noncomputable def targetsFl (b x ω : ℝ) (m : Bool) : ℝ := if m then b else b + x * ω

/-- The prices of a round trip: `b + M ω` in mode `true`, `b + s ω` in mode `false`. -/
noncomputable def targetsLp (b M s ω : ℝ) (m : Bool) : ℝ := if m then b + M * ω else b + s * ω

/-- Twice the share of free components: `2 s/(2 + x)` for the level in mode `true`, `M` for the one in mode `false`. -/
noncomputable def targetsShare (M x s : ℝ) (m : Bool) : ℝ := if m then 2 * (s / (2 + x)) else M

section duo

variable {σ p ω b x s M : ℝ} (D : TargetsDuo σ p ω (targetsFl b x ω) (targetsLp b M s ω)) {K : ℕ}

/-- The two levels on the same chain: in mode `m` the free components are played in mode `!m`, the fixed ones in mode `true`. -/
noncomputable def targetsW (m : Bool) (h : List (Bool ⊕ (Fin K × D.V))) : Bool ⊕ (Fin K × D.V) → Bool ⊕ (Fin K × D.V) → ℝ :=
  targetsRuleW D (!m) (TargetsFixed D (!m) (targetsShare M x s m)) h

variable {D} {Es : List (List (Bool ⊕ (Fin K × D.V)))}

/-- The numbers `x, s, M` fit together and `K` is large. -/
structure TargetsFit (σ x s M : ℝ) (K : ℕ) : Prop where
  x0 : 0 ≤ x
  xs : x ≤ s
  sum : x + s = M
  M1 : M ≤ 1
  Mσ : 2 * M ≤ σ
  sq : x * (2 + x) ≤ s * s
  K0 : 0 < K
  loopP : 7 + K * (M + s - 1) ≤ K * (M - s / (2 + x) * s)
  loopQ : 7 + K * (2 * s - 1) ≤ K * ((1 - M / 2) * M)

theorem TargetsFit.share (F : TargetsFit σ x s M K) (m : Bool) :
    0 ≤ targetsShare M x s m ∧ targetsShare M x s m ≤ 1 := by
  obtain ⟨x0, xs, sum, M1, -, -, -, -, -⟩ := F
  have h2 : 0 < 2 + x := by linarith
  cases m
  · show 0 ≤ M ∧ M ≤ 1
    exact ⟨by linarith, M1⟩
  · show 0 ≤ 2 * (s / (2 + x)) ∧ 2 * (s / (2 + x)) ≤ 1
    have hs : 0 ≤ s := by linarith
    refine ⟨by positivity, ?_⟩
    have : s / (2 + x) ≤ 1 / 2 := (div_le_iff₀ h2).2 (by linarith)
    linarith

/-- From port to port. -/
theorem targets_any (F : TargetsFit σ x s M K) (hω : 0 < ω) (m : Bool) (hV : Valid (SAdj D.Adj D.port) Sum.inl Es)
    (hC : ∀ v, v ∈ Es.flatten) :
    targetsFl (K * (b + (1 + s) * ω)) x (K * ω) m ≤ esum (targetsW D m Es.flatten) Es := by
  classical
  obtain ⟨w0, w1⟩ := F.share m
  obtain ⟨x0, xs, sum, M1, Mσ, sq, K0, -, -⟩ := F
  have hσ : 0 ≤ σ := by linarith
  have key : ∀ {T y t : ℝ}, t * (2 - targetsShare M x s m) = (2 - (T - y)) * targetsShare M x s m → t = T → T - y ≤ 2 →
      (∀ l, l ≤ K → cnt l Es % 2 = 1) →
      T * (((Finset.range K).filter (fun j => TargetsFixed D (!m) (targetsShare M x s m) j Es.flatten)).card : ℝ) ≤
        (2 - (T - y)) * ((thrice (G := D.g (!m)) Es).card : ℝ) := by
    intro T y t h1 h2 h3 hodd
    subst h2
    have k := mul_le_mul_of_nonneg_left (targets_budget (D := D) (f := !m) hσ hω w0 w1 K0 hV hC hodd)
      (show 0 ≤ 2 - (t - y) by linarith)
    refine le_of_mul_le_mul_left ?_ (show 0 < 2 - targetsShare M x s m by linarith)
    have h4 := congrArg (fun z => z * (((Finset.range K).filter
      (fun j => TargetsFixed D (!m) (targetsShare M x s m) j Es.flatten)).card : ℝ)) h1
    linarith
  cases m
  · have := targets_rule_any (D := D) (f := true) (R := TargetsFixed D true (targetsShare M x s false)) (b := b) (x := 0) (T := M) hσ hω
      le_rfl (by linarith) M1 rfl (show b = b + 0 * ω by ring) rfl K0 hV hC
      (key (T := M) (y := 0) (t := M) (by show M * (2 - M) = (2 - (M - 0)) * M; ring) rfl (by linarith))
    refine le_trans (le_of_eq ?_) this
    show K * (b + (1 + s) * ω) + x * (K * ω) = _
    rw [← sum]; ring
  · have h2 : 2 + x ≠ 0 := by linarith
    have := targets_rule_any (D := D) (f := false) (R := TargetsFixed D false (targetsShare M x s true)) (b := b) (x := x) (T := s) hσ hω
      x0 xs (by linarith) rfl rfl rfl K0 hV hC
      (key (T := s) (y := x) (t := s) (by
        show s * (2 - 2 * (s / (2 + x))) = (2 - (s - x)) * (2 * (s / (2 + x)))
        field_simp; ring) rfl (by linarith))
    exact this

/-- Round trips. -/
theorem targets_loop (F : TargetsFit σ x s M K) (hω : 0 < ω) (m : Bool) (hV : Valid (SAdj D.Adj D.port) Sum.inl Es)
    (hC : ∀ v, v ∈ Es.flatten) (hl : Loop Es) :
    targetsLp (K * (b + (1 + s) * ω)) M s (K * ω) m ≤ esum (targetsW D m Es.flatten) Es := by
  obtain ⟨w0, w1⟩ := F.share m
  obtain ⟨x0, xs, sum, M1, Mσ, sq, K0, hP, hQ⟩ := F
  have h2 : 0 < 2 + x := by linarith
  cases m
  · have := targets_round (D := D) (f := true) (w := targetsShare M x s false) (b := b) (x := 0) (T := M) (M := M) w0 w1 hω
      le_rfl (by linarith) M1 Mσ (by linarith) (by show M / 2 * 0 + (1 - M / 2) * M ≤ M; nlinarith) rfl rfl
      (show b = b + 0 * ω by ring) rfl K0 hV hC hl
    refine le_trans ?_ this
    show K * (b + (1 + s) * ω) + s * (K * ω) ≤ K * (b + 2 * ω) + ω * (K * (M / 2 * 0 + (1 - M / 2) * M) - 7)
    have := mul_le_mul_of_nonneg_left hQ hω.le
    linarith
  · have e : 2 * (s / (2 + x)) / 2 * x + (1 - 2 * (s / (2 + x)) / 2) * M = M - s / (2 + x) * s := by
      rw [← sum]; ring
    have := targets_round (D := D) (f := false) (w := targetsShare M x s true) (b := b) (x := x) (T := s) (M := M) w0 w1 hω
      x0 (by linarith) M1 Mσ (by linarith) (by
        show 2 * (s / (2 + x)) / 2 * x + (1 - 2 * (s / (2 + x)) / 2) * M ≤ s
        rw [e]
        have : x ≤ s / (2 + x) * s := by
          rw [div_mul_eq_mul_div, le_div_iff₀ h2]; exact sq
        linarith) rfl rfl rfl rfl K0 hV hC hl
    refine le_trans ?_ this
    show K * (b + (1 + s) * ω) + M * (K * ω) ≤
      K * (b + 2 * ω) + ω * (K * (2 * (s / (2 + x)) / 2 * x + (1 - 2 * (s / (2 + x)) / 2) * M) - 7)
    rw [e]
    have := mul_le_mul_of_nonneg_left hP hω.le
    linarith

/-- **One more level, for both targets.** -/
noncomputable def targetsLevel (F : TargetsFit σ x s M K) (hω : 0 < ω)
    (D : TargetsDuo σ p ω (targetsFl b x ω) (targetsLp b M s ω)) :
    TargetsDuo σ (K * p + (K + 1) * ω) (K * ω) (targetsFl (K * (b + (1 + s) * ω)) x (K * ω))
      (targetsLp (K * (b + (1 + s) * ω)) M s (K * ω)) :=
  have h0 : 0 ≤ σ := by linarith [F.x0, F.xs, F.sum, F.Mσ]
  { V := Bool ⊕ (Fin K × D.V)
    fin := by have := D.fin; infer_instance
    Adj := SAdj D.Adj D.port
    adj_symm := (chainGadget h0 hω hω.le (D.g true) K).adj_symm
    adj_irrefl := (chainGadget h0 hω hω.le (D.g true) K).adj_irrefl
    port := Sum.inl
    port_ne := by simp
    conn := (chainGadget h0 hω hω.le (D.g true) K).conn
    lo := glue (fun _ => D.lo) (fun _ _ => ω) ω
    lo_symm := (chainGadget h0 hω hω.le (D.g true) K).lo_symm
    lo_pos := (chainGadget h0 hω hω.le (D.g true) K).lo_pos
    W := fun m => targetsW D m
    W_symm := fun _ h => targets_rule_symm h
    lo_le := fun _ => targets_rule_lo_le h0 hω
    le_hi := fun _ => targets_rule_le_hi h0 hω
    stable := fun _ => targets_rule_stable (targetsFixed_stable _)
    gap := fun m => by
      obtain ⟨x0, xs, sum, M1, Mσ, sq, K0, hP, hQ⟩ := F
      have k : 0 ≤ (K : ℝ) * ω := by positivity
      cases m
      · show K * (b + (1 + s) * ω) + s * (K * ω) - σ * (K * ω) ≤ K * (b + (1 + s) * ω) + x * (K * ω)
        have := mul_nonneg (show 0 ≤ x + σ - s by linarith) k
        linarith
      · show K * (b + (1 + s) * ω) + M * (K * ω) - σ * (K * ω) ≤ K * (b + (1 + s) * ω)
        have := mul_nonneg (show 0 ≤ σ - M by linarith) k
        linarith
    floor := fun m _ hV hC => targets_any F hω m hV hC
    loop := fun m _ hV hC hl => targets_loop F hω m hV hC hl
    tour := fun _ _ hV hC => targets_rule_tour hV hC }

end duo

/-- The component of depth `0`.  With the floor `-1` both modes may have the same weights. -/
theorem targets_base {σ x s M : ℝ} {K : ℕ} (F : TargetsFit σ x s M K) :
    Nonempty (TargetsDuo σ 1 1 (targetsFl (-1) x 1) (targetsLp (-1) M s 1)) := by
  obtain ⟨x0, xs, sum, M1, Mσ, sq, K0, hP, hQ⟩ := F
  obtain ⟨G, hL, hF⟩ := short_base (σ := σ) (s := 0) le_rfl zero_le_one (by linarith)
  exact ⟨{
    V := G.V
    fin := G.fin
    Adj := G.Adj
    adj_symm := G.adj_symm
    adj_irrefl := G.adj_irrefl
    port := G.port
    port_ne := G.port_ne
    conn := G.conn
    lo := G.lo
    lo_symm := G.lo_symm
    lo_pos := G.lo_pos
    W := fun _ => G.W
    W_symm := fun _ => G.W_symm
    lo_le := fun _ => G.lo_le
    le_hi := fun _ => G.le_hi
    stable := fun _ => G.stable
    gap := fun m => by unfold targetsFl targetsLp; split_ifs <;> linarith
    floor := fun m Es hV hC => le_trans (by unfold targetsFl; split_ifs <;> linarith) (hF Es hV hC)
    loop := fun m Es hV hC _ => le_trans (by unfold targetsLp; split_ifs <;> linarith) (hF Es hV hC)
    tour := fun _ => G.tour }⟩

/-- **The recursive instance** of depth `n`: the robot pays `(1 + s) K ^ n` per level, the offline tour about `K ^ n`. -/
theorem exists_targetsLevel {σ x s M : ℝ} {K : ℕ} (F : TargetsFit σ x s M K) : ∀ n : ℕ, ∃ b p ω : ℝ,
      b = K ^ n * (n * (1 + s) - 1) ∧ p = K ^ n * (1 + n * ((K + 1) / K)) ∧ ω = K ^ n ∧
        Nonempty (TargetsDuo σ p ω (targetsFl b x ω) (targetsLp b M s ω))
  | 0 => ⟨-1, 1, 1, by simp, by simp, by simp, targets_base F⟩
  | n + 1 => by
    obtain ⟨b, p, ω, hb, hp, hw, ⟨D⟩⟩ := exists_targetsLevel F n
    have hK' : (0 : ℝ) < K := by exact_mod_cast F.K0
    have hω : 0 < ω := by rw [hw]; positivity
    refine ⟨_, _, _, ?_, ?_, ?_, ⟨targetsLevel F hω D⟩⟩
    · rw [hb, hw]; push_cast; ring
    · rw [hp, hw]; push_cast; field_simp; ring
    · rw [hw]; ring

/-! ## The bound for all algorithms -/

/-- **From the two levels to a bound**, for numbers `x, s, M` that satisfy the inequalities strictly. -/
theorem ratio_ge_of_targets (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) {x s M θ : ℝ} (x0 : 0 ≤ x) (xs : x ≤ s)
    (sum : x + s = M) (M1 : M ≤ 1) (sq : x * (2 + x) ≤ s * s) (hP : s / (2 + x) * s < 1 - s)
    (hQ : 2 * s - 1 < (1 - M / 2) * M) (hθ : 1 + 2 * M ≤ θ) (ε : ℝ) (hε : 0 < ε) :
    ∃ I : Instance, I.known.vartheta = θ ∧ 1 + s - ε ≤ ratio A I := by
  have h0 : 0 ≤ 2 * M := by linarith
  have δ1 : 0 < 1 - s - s / (2 + x) * s := by linarith
  have δ2 : 0 < (1 - M / 2) * M - (2 * s - 1) := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max (7 / (1 - s - s / (2 + x) * s)) (7 / ((1 - M / 2) * M - (2 * s - 1)))) (5 / ε))
  have n1 := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hN
  have n2 := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hN
  have n3 := (le_max_right _ _).trans_lt hN
  rw [div_lt_iff₀ δ1] at n1
  rw [div_lt_iff₀ δ2] at n2
  have hN0 : (0 : ℝ) < N := (by positivity : (0 : ℝ) < 5 / ε).trans n3
  rw [div_lt_iff₀ hε] at n3
  have hN0' : 0 < N := by exact_mod_cast hN0
  have F : TargetsFit (2 * M) x s M N := ⟨x0, xs, sum, M1, le_rfl, sq, hN0', by linarith, by linarith⟩
  obtain ⟨b, p, ω, hb, hp, -, ⟨D⟩⟩ := exists_targetsLevel F N
  have hfl := D.floor true
  -- the component in mode `true`, with its floor for `a`
  let G : Gadget (2 * M) b p 0 := {
    V := D.V
    fin := D.fin
    Adj := D.Adj
    adj_symm := D.adj_symm
    adj_irrefl := D.adj_irrefl
    port := D.port
    port_ne := D.port_ne
    conn := D.conn
    lo := D.lo
    lo_symm := D.lo_symm
    lo_pos := D.lo_pos
    W := D.W true
    W_symm := D.W_symm true
    lo_le := D.lo_le true
    le_hi := D.le_hi true
    stable := D.stable true
    any := hfl
    closed := fun E hV hC _ => by
      have : b ≤ _ := hfl [E] hV (by simpa using hC)
      simpa [esum_cons, esum_nil] using this
    tour := D.tour true }
  obtain ⟨I, i1, i2, i3, i4⟩ := gadget_instance A hsol (θ := θ) h0 hθ G
  refine ⟨I, i1, ?_⟩
  unfold ratio
  rw [le_div_iff₀ i3]
  have hpow : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have e1 : (N : ℝ) ^ N * (1 + N * ((N + 1) / N)) = (N : ℝ) ^ N * (N + 2) := by
    field_simp; ring
  rw [hp, e1] at i4
  rw [hb] at i2
  have s1 : s ≤ 1 := by linarith
  rcases le_total (1 + s - ε) 0 with hc | hc
  · refine (mul_nonpos_of_nonpos_of_nonneg hc i3.le).trans (le_trans (mul_nonneg hpow.le ?_) i2)
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN0'
    nlinarith
  · refine (mul_le_mul_of_nonneg_left i4 hc).trans (le_trans ?_ i2)
    have key : (1 + s - ε) * (N + 2) ≤ N * (1 + s) - 1 := by nlinarith
    calc (1 + s - ε) * ((N : ℝ) ^ N * (N + 2)) = (N : ℝ) ^ N * ((1 + s - ε) * (N + 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left key hpow.le

/-- The new bound, `(8 + 2 θ)/(5 + θ)`. -/
noncomputable def targetsRoot (θ : ℝ) : ℝ := (8 + 2 * θ) / (5 + θ)

/-- **The lower bound `(8 + 2 θ)/(5 + θ)`**: for every algorithm that explores all instances, every `θ` with `2 √3 - 1 ≤ θ < 3`
and every `ε > 0`, some instance with `ϑ = θ` has at least this ratio, up to `ε`. -/
theorem ratio_ge_targets (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ) (h1 : 2 * √3 - 1 ≤ θ) (h2 : θ < 3)
    (ε : ℝ) (hε : 0 < ε) : ∃ I : Instance, I.known.vartheta = θ ∧ targetsRoot θ - ε ≤ ratio A I := by
  have r1 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have r2 : (17 / 10 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  obtain ⟨M, hM⟩ : ∃ M, M = (θ - 1) / 2 := ⟨_, rfl⟩
  have m0 : √3 - 1 ≤ M := by linarith
  have m1 : M < 1 := by linarith
  have m2 : 0 ≤ M * M + 2 * M - 2 := by nlinarith
  have m3 : 0 < M := by linarith
  -- the largest `s`, and a smaller one that still fits
  obtain ⟨S, hS⟩ : ∃ S, S = (2 + M) / (3 + M) := ⟨_, rfl⟩
  have S1 : S * (3 + M) = 2 + M := by rw [hS]; field_simp
  obtain ⟨L, hL⟩ : ∃ L, L = M * (M + 2) / (2 * (M + 1)) := ⟨_, rfl⟩
  have L1 : L * (2 * (M + 1)) = M * (M + 2) := by rw [hL]; field_simp
  have hLS : L < S := by
    rw [hL, hS, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (show 0 < 1 - M by linarith) (show 0 < M + 2 by linarith),
      mul_pos (mul_pos (show 0 < 1 - M by linarith) (show 0 < M + 2 by linarith)) (show 0 < M + 2 by linarith)]
  obtain ⟨s, k1, k2, k3⟩ : ∃ s, L ≤ s ∧ s < S ∧ S - ε / 2 ≤ s :=
    ⟨max L (S - ε / 2), le_max_left _ _, max_lt hLS (by linarith), le_max_right _ _⟩
  have S2 : S ≤ M := by rw [hS, div_le_iff₀ (by positivity)]; nlinarith
  have L2 : M / 2 ≤ L := by rw [hL, le_div_iff₀ (by positivity)]; nlinarith
  have s0 : 0 < s := by linarith
  have a1 : s * (3 + M) < 2 + M := by rw [← S1]; exact mul_lt_mul_of_pos_right k2 (by positivity)
  have a2 : M * (M + 2) ≤ s * (2 * (M + 1)) := by rw [← L1]; exact mul_le_mul_of_nonneg_right k1 (by positivity)
  have hx : 0 < 2 + (M - s) := by linarith
  have hQ : 2 * s - 1 < (1 - M / 2) * M := by
    have : 2 * S - 1 ≤ (1 - M / 2) * M := by
      have e : 2 * S - 1 = (1 + M) / (3 + M) := by rw [hS]; field_simp; ring
      rw [e, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ 1 - M by linarith) m2]
    linarith
  obtain ⟨I, i1, i2⟩ := ratio_ge_of_targets A hsol (x := M - s) (s := s) (M := M) (θ := θ) (by linarith) (by linarith)
    (by ring) m1.le (by nlinarith) (by rw [div_mul_eq_mul_div, div_lt_iff₀ hx]; nlinarith) hQ (by linarith) (ε / 2)
    (by linarith)
  refine ⟨I, i1, le_trans ?_ i2⟩
  have e : targetsRoot θ = 1 + S := by
    have : θ = 2 * M + 1 := by linarith
    unfold targetsRoot
    rw [hS, this]
    field_simp; ring
  rw [e]; linarith

/-- `(8 + 2 θ)/(5 + θ)` is above `√3` exactly from `2 √3 - 1` on. -/
theorem sqrt_three_lt_targetsRoot {θ : ℝ} (h : 2 * √3 - 1 < θ) : √3 < targetsRoot θ := by
  have r1 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have r2 : (17 / 10 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have r3 : √3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold targetsRoot
  rw [lt_div_iff₀ (by linarith)]
  nlinarith

/-- **More than `√3` for every algorithm and every `θ > 2 √3 - 1 = 2.464…`.** -/
theorem ratio_gt_sqrt_three_targets (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (θ : ℝ)
    (hθ : 2 * √3 - 1 < θ) : ∃ I : Instance, I.known.vartheta = θ ∧ √3 < ratio A I := by
  rcases lt_or_ge θ 3 with h | h
  · have h1 := sqrt_three_lt_targetsRoot hθ
    obtain ⟨I, i1, i2⟩ := ratio_ge_targets A hsol θ hθ.le h ((targetsRoot θ - √3) / 2) (by linarith)
    exact ⟨I, i1, by linarith⟩
  · exact ratio_gt_sqrt_three A hsol θ (by linarith)

/-- At `θ = 5/2` the bound is `26/15 = 1.7333…`. -/
theorem ratio_ge_targets_five_halves (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) (ε : ℝ) (hε : 0 < ε) :
    ∃ I : Instance, I.known.vartheta = 5 / 2 ∧ 26 / 15 - ε ≤ ratio A I := by
  have r3 : √3 < 7 / 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  obtain ⟨I, h1, h2⟩ := ratio_ge_targets A hsol (5 / 2) (by linarith) (by norm_num) ε hε
  refine ⟨I, h1, le_trans (le_of_eq ?_) h2⟩
  unfold targetsRoot; norm_num

/-! ## Over the survey's model -/

/-- The best bound proved so far: for `2 √3 - 1 ≤ θ < 3` the larger one of `targetsRoot` and `EstimatesFree.freeBound`, else
`freeBound`. -/
noncomputable def targetsBound (θ : ℝ) : ℝ :=
  if 2 * √3 - 1 ≤ θ ∧ θ < 3 then max (targetsRoot θ) (freeBound θ) else freeBound θ

/-- `targetsBound` is nowhere below `EstimatesFree.freeBound`; for `2 √3 - 1 < θ < 13/5` it is above it, and above `√3`. -/
theorem freeBound_le_targetsBound (θ : ℝ) : freeBound θ ≤ targetsBound θ ∧
    (2 * √3 - 1 < θ → θ < 13 / 5 → freeBound θ < targetsBound θ ∧ √3 < targetsBound θ) := by
  constructor
  · unfold targetsBound
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  intro h1 h2
  have k1 := sqrt_three_lt_targetsRoot h1
  have e : targetsBound θ = max (targetsRoot θ) (freeBound θ) := ite_eq_left ⟨h1.le, by linarith⟩
  have k2 : freeBound θ < targetsRoot θ := by
    unfold freeBound
    split_ifs with h
    · have e2 : EstimatesFree.freeStep θ = 26 / 15 := by
        unfold EstimatesFree.freeStep
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
      rw [e2]
      unfold targetsRoot
      rw [lt_div_iff₀ (by linarith [h.1])]
      linarith [h.1]
    · refine lt_of_le_of_lt ?_ k1
      rcases le_or_gt (5 / 2) θ with h3 | h3
      · exact EstimatesFree.free_shortBound_le h3 (by linarith)
      · have r2 : (17 / 10 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
        have k3 := short_returnBound_le h3
        have k4 : wideBound θ ≤ √3 := by
          unfold wideBound
          split_ifs
          · exact max_le (min_le_right _ _) (by linarith)
          · linarith
        unfold shortBound
        split_ifs
        · exact max_le (min_le_right _ _) k4
        · exact k4
  rw [e]
  exact ⟨k2.trans_le (le_max_left _ _), k1.trans_le (le_max_left _ _)⟩

/-- **The lower bound `targetsBound ϑ` on `model_estimates`**, for every `ϑ ≥ 1`.  It is weaker than row E2 for
`5/3 < ϑ < 15/4`. -/
theorem needsAt_targetsBound :
    RNeedsAt model_estimates.toModel model_estimates.q
      (fun w => (1 : ℝ) ≤ model_estimates.q w) (fun w => targetsBound (model_estimates.q w)) := by
  intro alg hsol w₀ hw₀ hw ε hε
  by_cases h : (2 * √3 - 1 ≤ model_estimates.q w₀ ∧ model_estimates.q w₀ < 3) ∧
      freeBound (model_estimates.q w₀) ≤ targetsRoot (model_estimates.q w₀)
  · obtain ⟨I, h1, h2⟩ := ratio_ge_targets alg (fun I => hsol I trivial) (model_estimates.q w₀) h.1.1 h.1.2 ε hε
    have e : targetsBound (model_estimates.q w₀) = targetsRoot (model_estimates.q w₀) := by
      unfold targetsBound; rw [ite_eq_left h.1, max_eq_left h.2]
    exact ⟨I, trivial, h1, by simp only [e]; exact h2⟩
  · obtain ⟨w, a1, a2, a3⟩ := needsAt_freeBound alg hsol w₀ hw₀ hw ε hε
    have e : targetsBound (model_estimates.q w₀) = freeBound (model_estimates.q w₀) := by
      unfold targetsBound
      split_ifs with h2
      · exact max_eq_right (le_of_not_ge (fun h3 => h ⟨h2, h3⟩))
      · rfl
    exact ⟨w, a1, a2, by simp only [e]; exact a3⟩

end MobilityMatters.Survey.OnlineExploration.EstimatesTargets
