module

public import MobilityMatters.Survey.OnlineExploration.Rows.Estimates
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesComplete

@[expose] public section

/-!
# Online exploration, variant `estimates`: a rule with ratio below `min(ϑ, 2)` on complete graphs with small local spread

Hub task #7496, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  This file gives a robot
strategy that stays below `min(ϑ, 2)` on an infinite class of instances, not on all instances.

**Result.**  One rule, `lowTheta`, explores every instance with ratio at most `ϑ`, and does better on complete graphs:

| class (complete graphs only) | condition on the announced intervals | ratio |
|---|---|---|
| band, `LowThetaBand K Λ`, `Λ ≤ 3` | all in one band `[m, Λ m]` | `(1 + Λ)/2`, for every `n` |
| spread, `LowThetaSpread K Λ` | any two links **at the same node** differ by at most the factor `Λ` | `(1 + Λ)/2 + Λ/(2 (n - 1))` |

So the ratio is below `min(ϑ, 2)` if `Λ < min(3, 2 ϑ - 1)`, on the spread class for all large `n`.  At `ϑ = 2` this is `Λ < 3`.  With one
interval for all links (`Λ = ϑ`) it is `(1 + ϑ)/2` for all `ϑ ≤ 3`; `EstimatesComplete` (Corollary 8) has this for `ϑ < 2`.

## Which instances are missing

* Every graph that is not complete.
* For `ϑ ≥ 3` the condition `Λ < 2 ϑ - 1` is weaker than `Λ < 3`, so `Λ < 3` binds; the two classes with `Λ < 3` are not empty, and `lowTheta_band_lt` and `lowTheta_spread_lt` still give a ratio below `min(ϑ, 2) = 2`.  The classes are not empty for `ϑ ≥ 3`.
* Complete graphs with a node at which two links can differ by the factor `min(3, 2 ϑ - 1)` or more.
* In the spread class but in no band: small `n` (`lowTheta_hard` gives the number).

On these only the ratio `ϑ` is proved for this rule.  The class cannot be enlarged to all instances where the bound of row E2 is known,
that is for `ϑ ≤ 5/3` and for `ϑ ≥ 941/251`.  The known lower bounds use what the class excludes: missing links and links of very
different scale at one node, or few nodes (the finite games).

## The argument

The robot goes to the cheapest unvisited node other than `t`, and to `t` at the end (`EstimatesComplete.adaptive`).  Let `c z` be what
it pays when it leaves `z`.

* *A link pays for both ends.*  Let `a, b` be a link of weight `w`, with `a` visited first.  Then `c a ≤ w`, since `b` was still
  unvisited, and `c b ≤ Λ w`, since both links are at `b`.  So `c a + c b ≤ (1 + Λ) w`.
* *The charging lemma* (`lowTheta_charge`).  An offline walk visits every node, and a visit has a link before and a link after it.
  Summing over the walk, twice the robot's cost is at most `(1 + Λ)` times the offline walk, plus `c s`, since the visit of `s` at the
  start has only one link.  The offline walk may repeat nodes, and no triangle inequality is needed; the proof of Theorem 6 (p. 11)
  shortens the walk to a path, which needs `ϑ < 2`.
* *The start.*  On the spread class `c s` is at most `Λ` times any link `v, u` with `v ≠ t`, since `c s ≤ w(s, v) ≤ Λ w(v, u)`;
  so it costs `Λ/(2 (n - 1))`.  On the band class the
  lemma is applied to the payments above `m`; then either the first move of the offline walk covers `c s`, or that walk visits
  `t` twice and has one move more, which covers it for `Λ ≤ 3`.
* *One rule for all instances.*  Whether an instance is in a class can be read from the announced intervals.  If they do not
  promise a bound of at most `ϑ`, the rule follows the walk of Theorem 5 (p. 9).

The bound `(1 + Λ)/2` is best possible for `Λ = ϑ ≤ 2`: this is Theorem 10 (p. 12), proved in `EstimatesComplete`.  For other `Λ`
this is not known here.

## Numerical test (not used in the proofs)

Worst ratio found for the nearest-node rule by a local search over the weights (four CPU-minutes per class):

| `n` | `Λ = 3/2`: band, spread | `Λ = 2`: band, spread | `Λ = 2.9`: band, spread |
|---|---|---|---|
| `4` | 1.167, 1.167 | 1.333, 1.333 | 1.700, 1.700 |
| `5` | 1.250, 1.250 | 1.500, 1.500 | 1.950, 1.950 |
| `6` | 1.200, 1.214 | 1.400, 1.444 | 1.792, 1.875 |
| `7` | 1.250, 1.250 | 1.498, 1.500 | 1.950, 1.948 |

So `(1 + Λ)/2` is reached by this rule for `n = 5`, also for `Λ > 2`.  No value above `(1 + Λ)/2` was found on the spread class; the
term `Λ/(2 (n - 1))` may not be needed.  These are values found, not upper limits.

## Status

| source | Lean | status |
|---|---|---|
| (none) the charging lemma | `lowTheta_charge`, `lowTheta_charge_all` | PROVED (hypotheses: payments of the two ends of a link at most its price; for the second also payments `≥ 0` and a walk through all nodes) |
| (none) the nearest-node rule on the spread class | `lowTheta_spread_ratio` | PROVED (hypothesis: `LowThetaSpread`) |
| (none) the nearest-node rule on the band class | `lowTheta_band_ratio` | PROVED (hypotheses: `LowThetaBand`, `Λ ≤ 3`) |
| [Gehnen2025Graph] Thm 5 p. 9 (ratio `ϑ`), for the rule `lowTheta` | `lowTheta_solves`, `lowTheta_ratio_le_vartheta` | PROVED (no hypothesis: every instance) |
| (none) ratio below `min(ϑ, 2)` on the band class | `lowTheta_band_lt` | PROVED (hypotheses: `LowThetaBand`, `Λ < 3`, `Λ < 2 ϑ - 1`) |
| (none) ratio below `min(ϑ, 2)` on the spread class, for all large `n` | `lowTheta_spread_lt` | PROVED (hypotheses: `LowThetaSpread`, `Λ < 3`, `Λ < 2 θ - 1`, `n ≥ N`) |
| [Gehnen2025Graph] Cor. 8 p. 11, ratio `(1 + ϑ)/2`, for `ϑ ≤ 3` | `lowTheta_uniform` | PROVED (hypotheses: complete, one interval, `ϑ ≤ 3`) |
| (none) members with two scales, in no band of factor below `θ ρ²` | `lowThetaKnown`, `lowTheta_two_scales` | PROVED (hypotheses: `1 < θ < 3`; `n ≥ 4`, `n ≥ N`) |
| (none) where the instances on complete graphs are on which this rule fails | `lowTheta_hard` | PROVED (hypotheses: complete graph, `Λ < 3`, `Λ < 2 ϑ - 1`, ratio of the rule at least `min(ϑ, 2)`) |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* Item (1) of the brief on ALL instances: no strategy below `min(ϑ, 2)` for them, for any `ϑ`.
* Items (2) and (3) of the brief, new lower bounds: not attempted.
* Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta

open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesComplete

/-! ## The charging lemma -/

section Charge

variable {V : Type}

/-- The weight of a walk for the link weights `A + B * w e`. -/
theorem lowTheta_walkWeight_affine (w : Sym2 V → ℝ) (A B : ℝ) : ∀ (l : List V) (x : V),
    walkWeight (fun e => A + B * w e) (x :: l) = A * l.length + B * walkWeight w (x :: l)
  | [], x => by simp [walkWeight]
  | y :: l, x => by
    have := lowTheta_walkWeight_affine w A B l y
    simp only [walkWeight, List.length_cons] at this ⊢
    rw [this]
    push_cast
    ring

/-- **The charging lemma.**  If the payments of the two ends of every link are together at most the price `f` of the link, then
twice the payments along a walk are at most the price of the walk and the payments of its first and its last node. -/
theorem lowTheta_charge {c : V → ℝ} {f : Sym2 V → ℝ} {R : V → V → Prop}
    (h : ∀ a b, R a b → c a + c b ≤ f s(a, b)) (y : V) : ∀ (l : List V) (x : V),
    (x :: l).getLast? = some y → (x :: l).IsChain R →
      2 * ((x :: l).map c).sum ≤ c x + c y + walkWeight f (x :: l)
  | [], x, hy, _ => by
    obtain rfl : x = y := by simpa using hy
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, walkWeight]
    linarith
  | b :: l, x, hy, hc => by
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at hy
    have h1 := lowTheta_charge h y l b hy hc.2
    have h2 := h x b hc.1
    rw [List.map_cons, List.sum_cons]
    simp only [walkWeight]
    linarith

/-- Nonnegative payments: the sum over the nodes of a list is at most the sum over its places. -/
theorem lowTheta_sum_le [DecidableEq V] {c : V → ℝ} (h0 : ∀ v, 0 ≤ c v) :
    ∀ l : List V, ∑ v ∈ l.toFinset, c v ≤ (l.map c).sum
  | [] => by simp
  | a :: l => by
    have h1 := lowTheta_sum_le h0 l
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      linarith [h0 a]
    · rw [Finset.sum_insert ha]
      linarith

/-- The charging lemma for a walk through all nodes. -/
theorem lowTheta_charge_all [Fintype V] {c : V → ℝ} {f : Sym2 V → ℝ} {R : V → V → Prop}
    (h0 : ∀ v, 0 ≤ c v) (h : ∀ a b, R a b → c a + c b ≤ f s(a, b)) {l : List V} {x y : V}
    (hy : (x :: l).getLast? = some y) (hc : (x :: l).IsChain R) (hall : ∀ v, v ∈ x :: l) :
    2 * ∑ v, c v ≤ c x + c y + walkWeight f (x :: l) := by
  classical
  have h1 := lowTheta_charge h y l x hy hc
  have h2 := lowTheta_sum_le h0 (x :: l)
  rw [Finset.eq_univ_iff_forall.2 (fun v => List.mem_toFinset.2 (hall v))] at h2
  linarith

end Charge

/-! ## The payments of the nearest-node rule -/

/-- **The payments of the nearest-node rule** on a complete graph: `c z` is what the robot pays when it leaves `z`.  Of two
nodes other than `t`, the one visited first pays at most the link between them. -/
theorem lowTheta_payments (I : Instance) (hG : I.known.G = ⊤) :
    ∃ c : Fin I.known.n → ℝ, travelled adaptive I = ∑ z, c z ∧ c I.known.t = 0 ∧
      (∀ z, z ≠ I.known.t → ∃ y, y ≠ z ∧ c z = I.w s(z, y)) ∧
      (∀ a b, a ≠ I.known.t → b ≠ I.known.t → a ≠ b → c a ≤ I.w s(a, b) ∨ c b ≤ I.w s(a, b)) ∧
      ∀ z, z ≠ I.known.s → z ≠ I.known.t → c I.known.s ≤ I.w s(I.known.s, z) := by
  classical
  obtain ⟨H, hH, ⟨hlast, hall⟩, htr⟩ := adaptive_travelled I hG
  obtain ⟨l, rfl⟩ : ∃ l, H = I.known.s :: l := by
    have := hH.head
    cases H with
    | nil => simp at this
    | cons a l => exact ⟨l, by simpa using this⟩
  have hlast' : (I.known.s :: l).getLast? = some I.known.t := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)] at hlast
    rw [List.getLast?_eq_some_getLast (by simp)]
    exact congrArg some hlast
  obtain ⟨α, r, a1, a2, a3, a4, a5⟩ := order_and_payments (d := I.w) l I.known.s hH.nodup hlast' (by
    intro l₁ a b l₂ h z hz hzt
    have hnd := hH.nodup
    rw [h] at hnd
    have hnd2 := List.nodup_append.1 hnd
    have hab := List.nodup_cons.1 hnd2.2.1
    have hb := List.nodup_cons.1 hab.2
    exact hH.greedy l₁ a b l₂ h z (fun hz' => hnd2.2.2 z hz' z (by simp [hz]) rfl)
      (fun h => hab.1 (by simp [← h, hz])) (fun h => hb.1 (h ▸ hz)) hzt)
  rw [Finset.eq_univ_iff_forall.2 (fun v => List.mem_toFinset.2 (hall v))] at a1
  refine ⟨fun z => if z = I.known.t then 0 else α z, ?_, by simp, ?_, ?_, ?_⟩
  · rw [htr, a1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ I.known.t)]
    simp only [ite_true, zero_add]
    exact Finset.sum_congr rfl (fun z hz => (ite_eq_right (Finset.ne_of_mem_erase hz)).symm)
  · intro z hz
    simp only [ite_eq_right hz]
    exact a2 z (hall z) hz
  · intro a b ha hb hab
    simp only [ite_eq_right ha, ite_eq_right hb]
    rcases lt_or_gt_of_ne (a4 a (hall a) b (hall b) hab) with h | h
    · exact Or.inl (a3 a (hall a) b (hall b) ha hb hab h)
    · right
      have := a3 b (hall b) a (hall a) hb ha hab.symm h
      rwa [Sym2.eq_swap] at this
  · intro z hzs hzt
    simp only [ite_eq_right I.known.s_ne_t]
    refine a3 _ (hall _) z (hall z) I.known.s_ne_t hzt hzs.symm (a5 z ?_)
    rcases List.mem_cons.1 (hall z) with h | h
    · exact absurd h hzs
    · exact h

/-! ## The two classes of instances -/

/-- **The band class**: a complete graph on which all announced intervals lie in one band `[m, Λ m]`. -/
def LowThetaBand (K : Known) (Λ : ℝ) : Prop :=
  K.G = ⊤ ∧ ∃ m : ℝ, 0 < m ∧ ∀ a b, a ≠ b → m ≤ K.lo s(a, b) ∧ K.hi s(a, b) ≤ Λ * m

/-- **The spread class**: a complete graph on which the announced intervals of any two links at the same node differ by at most
the factor `Λ`.  Links without a common node may differ by more. -/
def LowThetaSpread (K : Known) (Λ : ℝ) : Prop :=
  K.G = ⊤ ∧ ∀ v a b, v ≠ a → v ≠ b → K.hi s(v, a) ≤ Λ * K.lo s(v, b)

/-- Every pair of distinct nodes of a complete graph is a link. -/
theorem lowTheta_edge {K : Known} (hG : K.G = ⊤) {a b : Fin K.n} (h : a ≠ b) : s(a, b) ∈ K.G.edgeSet := by
  rw [hG]; simpa using h

/-- A band of factor `Λ` has spread `Λ` at every node. -/
theorem LowThetaBand.spread {K : Known} {Λ : ℝ} (h : LowThetaBand K Λ) : LowThetaSpread K Λ := by
  obtain ⟨hG, m, hm, hb⟩ := h
  refine ⟨hG, fun v a b hva hvb => ?_⟩
  have h1 := (hb v a hva).2
  have h2 := (hb v b hvb).1
  have h3 := K.lo_pos _ (lowTheta_edge hG hva)
  have h4 := K.lo_le_hi _ (lowTheta_edge hG hva)
  have h5 : 0 ≤ Λ := by
    by_contra h
    push Not at h
    nlinarith
  exact h1.trans (mul_le_mul_of_nonneg_left h2 h5)

/-- The factor of a spread is at least `1`. -/
theorem LowThetaSpread.one_le {K : Known} {Λ : ℝ} (h : LowThetaSpread K Λ) : 1 ≤ Λ := by
  have h1 := h.2 K.s K.t K.t K.s_ne_t K.s_ne_t
  have h2 := K.lo_pos _ (lowTheta_edge h.1 K.s_ne_t)
  have h3 := K.lo_le_hi _ (lowTheta_edge h.1 K.s_ne_t)
  by_contra hc
  push Not at hc
  nlinarith

/-- There are at least two nodes, since `s ≠ t`. -/
theorem lowTheta_two_le (K : Known) : 2 ≤ K.n := by
  have h1 := K.s.isLt
  have h2 := K.t.isLt
  have h3 : K.s.val ≠ K.t.val := fun h => K.s_ne_t (Fin.ext h)
  omega

/-- A bound against every offline walk is a bound on the competitive ratio. -/
theorem lowTheta_ratio_of_tours {A : Algorithm} {I : Instance} {β : ℝ} (hβ : 0 < β)
    (h : ∀ P, IsTour I.known P → travelled A I ≤ β * walkWeight I.w P) : ratio A I ≤ β := by
  have h0 : 0 ≤ opt I := by
    refine Real.sInf_nonneg ?_
    rintro _ ⟨P, hP, rfl⟩
    exact walkWeight_nonneg (fun x y h => (weight_pos I x y h).le) P hP.2.2.1
  have h1 : travelled A I / β ≤ opt I := by
    refine le_csInf (tours_nonempty I) ?_
    rintro _ ⟨P, hP, rfl⟩
    rw [div_le_iff₀ hβ]
    linarith [h P hP]
  rw [div_le_iff₀ hβ] at h1
  exact div_le_of_le_mul₀ h0 hβ.le (by linarith)

/-- An offline walk is `s` followed by a list that ends at `t`, with at least `n - 1` moves. -/
theorem lowTheta_tour_cons {K : Known} {P : List (Fin K.n)} (hP : IsTour K P) :
    ∃ l, P = K.s :: l ∧ K.n ≤ l.length + 1 := by
  classical
  obtain ⟨hs, -, -, hall⟩ := hP
  cases P with
  | nil => simp at hs
  | cons a l =>
    obtain rfl : a = K.s := by simpa using hs
    refine ⟨l, rfl, ?_⟩
    have h := List.toFinset_card_le (K.s :: l)
    rw [Finset.eq_univ_iff_forall.2 (fun v => List.mem_toFinset.2 (hall v))] at h
    simpa using h

/-- **The nearest-node rule on the spread class**: ratio at most `(1 + Λ)/2 + Λ/(2 (n - 1))`. -/
theorem lowTheta_spread_ratio (I : Instance) {Λ : ℝ} (h : LowThetaSpread I.known Λ) :
    ratio adaptive I ≤ (1 + Λ) / 2 + Λ / (2 * ((I.known.n : ℝ) - 1)) := by
  have hΛ := h.one_le
  obtain ⟨hG, hsp⟩ := h
  have hn : (2 : ℝ) ≤ I.known.n := by exact_mod_cast lowTheta_two_le I.known
  have hN : 0 < (I.known.n : ℝ) - 1 := by linarith
  -- two links at one node
  have hw : ∀ v a b, v ≠ a → v ≠ b → I.w s(v, a) ≤ Λ * I.w s(v, b) := fun v a b ha hb =>
    ((I.w_mem _ (lowTheta_edge hG ha)).2.trans (hsp v a b ha hb)).trans
      (mul_le_mul_of_nonneg_left (I.w_mem _ (lowTheta_edge hG hb)).1 (by linarith))
  have hpos : ∀ a b, a ≠ b → 0 < I.w s(a, b) := fun a b hab =>
    weight_pos I a b (by rw [hG]; simpa using hab)
  obtain ⟨c, c1, c2, c3, c4, c5⟩ := lowTheta_payments I hG
  have hc0 : ∀ z, 0 ≤ c z := by
    intro z
    by_cases hz : z = I.known.t
    · rw [hz, c2]
    · obtain ⟨y, hy, e⟩ := c3 z hz
      rw [e]; exact (hpos z y hy.symm).le
  -- a payment is at most `Λ` times any link at the node
  have hcl : ∀ a b, a ≠ b → c a ≤ Λ * I.w s(a, b) := by
    intro a b hab
    by_cases ha : a = I.known.t
    · rw [ha, c2, ← ha]; exact mul_nonneg (by linarith) (hpos a b hab).le
    · obtain ⟨y, hy, e⟩ := c3 a ha
      rw [e]; exact hw a y b hy.symm hab
  have hpair : ∀ a b, I.known.G.Adj a b → c a + c b ≤ 0 + (1 + Λ) * I.w s(a, b) := by
    intro a b hadj
    have hab := hadj.ne
    have h1 := hcl a b hab
    have h2 := hcl b a hab.symm
    rw [Sym2.eq_swap] at h2
    have h3 := hpos a b hab
    by_cases ha : a = I.known.t
    · rw [ha, c2, ← ha]; linarith
    by_cases hb : b = I.known.t
    · have : c b = 0 := by rw [hb, c2]
      linarith
    rcases c4 a b ha hb hab with h | h <;> linarith
  -- the payment at `s` against any link
  have hs' : ∀ a b, a ≠ I.known.t → a ≠ b → c I.known.s ≤ Λ * I.w s(a, b) := by
    intro a b ha hab
    by_cases hsa : a = I.known.s
    · rw [← hsa]; exact hcl a b hab
    · have h1 := c5 a hsa ha
      have h2 := hw a I.known.s b hsa hab
      rw [Sym2.eq_swap] at h2
      exact h1.trans h2
  have hs : ∀ a b, I.known.G.Adj a b → c I.known.s / Λ ≤ I.w s(a, b) := by
    intro a b hadj
    rw [div_le_iff₀ (by linarith), mul_comm]
    by_cases ha : a = I.known.t
    · have := hs' b a (fun h => hadj.ne (ha.trans h.symm)) hadj.ne.symm
      rwa [Sym2.eq_swap] at this
    · exact hs' a b ha hadj.ne
  refine lowTheta_ratio_of_tours (by positivity) (fun P hP => ?_)
  obtain ⟨l, rfl, hl⟩ := lowTheta_tour_cons hP
  obtain ⟨-, ht, hc, hall⟩ := hP
  have k1 := lowTheta_charge_all (f := fun e => 0 + (1 + Λ) * I.w e) hc0 hpair ht hc hall
  rw [lowTheta_walkWeight_affine, ← c1, c2] at k1
  have k2 := length_le_walkWeight hs _ (by simp) hc
  have hl' : (I.known.n : ℝ) ≤ l.length + 1 := by exact_mod_cast hl
  have k3 : c I.known.s / Λ * ((I.known.n : ℝ) - 1) ≤ walkWeight I.w (I.known.s :: l) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (hc0 _) (by positivity))) k2
    simp only [List.length_cons]; push_cast; linarith
  have k4 : c I.known.s ≤ Λ / ((I.known.n : ℝ) - 1) * walkWeight I.w (I.known.s :: l) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hN]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at k3
    linarith
  have e : Λ / (2 * ((I.known.n : ℝ) - 1)) = Λ / ((I.known.n : ℝ) - 1) / 2 := by
    field_simp
  rw [e]
  linarith

/-- **The nearest-node rule on the band class**: ratio at most `(1 + Λ)/2` for every number of nodes, if `Λ ≤ 3`. -/
theorem lowTheta_band_ratio (I : Instance) {Λ : ℝ} (hΛ3 : Λ ≤ 3) (h : LowThetaBand I.known Λ) :
    ratio adaptive I ≤ (1 + Λ) / 2 := by
  classical
  have hΛ := h.spread.one_le
  obtain ⟨hG, m, hm, hb⟩ := h
  have hw : ∀ a b, a ≠ b → m ≤ I.w s(a, b) ∧ I.w s(a, b) ≤ Λ * m := fun a b hab =>
    ⟨(hb a b hab).1.trans (I.w_mem _ (lowTheta_edge hG hab)).1,
      (I.w_mem _ (lowTheta_edge hG hab)).2.trans (hb a b hab).2⟩
  obtain ⟨c, c1, c2, c3, c4, c5⟩ := lowTheta_payments I hG
  have hcb : ∀ z, z ≠ I.known.t → m ≤ c z ∧ c z ≤ Λ * m := by
    intro z hz
    obtain ⟨y, hy, e⟩ := c3 z hz
    rw [e]; exact hw z y hy.symm
  -- the payments above the least weight
  let x : Fin I.known.n → ℝ := fun z => c z - m + if z = I.known.t then m else 0
  have xt : x I.known.t = 0 := by simp [x, c2]
  have xn : ∀ z, z ≠ I.known.t → x z = c z - m := fun z hz => by simp [x, hz]
  have x0 : ∀ z, 0 ≤ x z := by
    intro z
    by_cases hz : z = I.known.t
    · rw [hz, xt]
    · rw [xn z hz]; linarith [(hcb z hz).1]
  have xsum : ∑ z, x z = ∑ z, c z - I.known.n * m + m := by
    simp [x, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hpair : ∀ a b, I.known.G.Adj a b → x a + x b ≤ (Λ - 2) * m + 1 * I.w s(a, b) := by
    intro a b hadj
    have hab := hadj.ne
    have h3 := (hw a b hab).1
    by_cases ha : a = I.known.t
    · have hb' : b ≠ I.known.t := fun h => hab (ha.trans h.symm)
      have : x a = 0 := by rw [ha, xt]
      rw [this, xn b hb']; linarith [(hcb b hb').2]
    by_cases hb' : b = I.known.t
    · have : x b = 0 := by rw [hb', xt]
      rw [this, xn a ha]; linarith [(hcb a ha).2]
    rw [xn a ha, xn b hb']
    rcases c4 a b ha hb' hab with h | h <;> linarith [(hcb a ha).2, (hcb b hb').2]
  have hst := I.known.s_ne_t
  have hxs := xn _ hst
  refine lowTheta_ratio_of_tours (by linarith) (fun P hP => ?_)
  obtain ⟨l, rfl, hl⟩ := lowTheta_tour_cons hP
  obtain ⟨-, ht, hc, hall⟩ := hP
  have k1 := lowTheta_charge_all (f := fun e => (Λ - 2) * m + 1 * I.w e) x0 hpair ht hc hall
  rw [lowTheta_walkWeight_affine, xsum, ← c1, xt, hxs] at k1
  have hl' : (I.known.n : ℝ) ≤ l.length + 1 := by exact_mod_cast hl
  have hlow : ∀ a b, I.known.G.Adj a b → m ≤ I.w s(a, b) := fun a b h => (hw a b h.ne).1
  cases l with
  | nil => exact absurd (by simpa using ht) hst
  | cons p l =>
    rw [List.isChain_cons_cons] at hc
    have k2 := length_le_walkWeight hlow (p :: l) (by simp) hc.2
    have hWe : walkWeight I.w (I.known.s :: p :: l) = I.w s(I.known.s, p) + walkWeight I.w (p :: l) := rfl
    simp only [List.length_cons] at k1 k2 hl'
    push_cast at k1 k2 hl'
    have hsp := (hw _ _ hc.1.ne).1
    rw [hWe] at k1 ⊢
    generalize walkWeight I.w (p :: l) = W at *
    have hnm : (I.known.n : ℝ) * m ≤ ((l.length : ℝ) + 1 + 1) * m := mul_le_mul_of_nonneg_right hl' hm.le
    -- the first move of the offline walk pays for `s`, or that walk visits `t` twice
    by_cases hfirst : c I.known.s ≤ I.w s(I.known.s, p)
    · nlinarith [mul_nonneg (sub_nonneg.2 hΛ) (by linarith : 0 ≤ I.w s(I.known.s, p) + W - ((l.length : ℝ) + 1) * m)]
    · have hpt : p = I.known.t := by
        by_contra hp
        exact hfirst (c5 p hc.1.ne.symm hp)
      have hlt : I.known.t ∈ l := by
        cases l with
        | nil =>
          exfalso
          obtain ⟨y, hy, e⟩ := c3 _ hst
          have hy' : y = p := by
            have := hall y
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            exact this.resolve_left hy
          exact hfirst (by rw [e, hy'])
        | cons q l =>
          rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at ht
          exact List.mem_of_getLast? ht
      have hn2 : I.known.n ≤ l.length + 1 := by
        have h1 := List.toFinset_card_le (I.known.s :: l)
        rw [Finset.eq_univ_iff_forall.2 (fun v => List.mem_toFinset.2 (by
          rcases List.mem_cons.1 (hall v) with h | h
          · simp [h]
          · rcases List.mem_cons.1 h with h | h
            · rw [h, hpt]; exact List.mem_cons_of_mem _ hlt
            · exact List.mem_cons_of_mem _ h))] at h1
        simpa using h1
      have hn3 : (I.known.n : ℝ) * m ≤ ((l.length : ℝ) + 1) * m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn2) hm.le
      have h5 := (hcb _ hst).2
      nlinarith [mul_nonneg (sub_nonneg.2 hΛ) (by linarith : 0 ≤ I.w s(I.known.s, p) + W - ((l.length : ℝ) + 1) * m),
        mul_nonneg (sub_nonneg.2 hΛ3) hm.le]

/-! ## One rule for all instances -/

/-- `β` is a bound that the known data guarantee for the nearest-node rule: by the band class or by the spread class. -/
def LowThetaBound (K : Known) (β : ℝ) : Prop :=
  (∃ Λ : ℝ, Λ ≤ 3 ∧ LowThetaBand K Λ ∧ β = (1 + Λ) / 2) ∨
    ∃ Λ : ℝ, LowThetaSpread K Λ ∧ β = (1 + Λ) / 2 + Λ / (2 * ((K.n : ℝ) - 1))

/-- The nearest-node rule keeps every bound of `LowThetaBound`. -/
theorem LowThetaBound.adaptive_le {I : Instance} {β : ℝ} (h : LowThetaBound I.known β) :
    ratio adaptive I ≤ β := by
  rcases h with ⟨Λ, h3, hb, rfl⟩ | ⟨Λ, hs, rfl⟩
  · exact lowTheta_band_ratio I h3 hb
  · exact lowTheta_spread_ratio I hs

/-- A bound of `LowThetaBound` is only claimed on complete graphs. -/
theorem LowThetaBound.complete {K : Known} {β : ℝ} (h : LowThetaBound K β) : K.G = ⊤ := by
  rcases h with ⟨_, _, hb, _⟩ | ⟨_, hs, _⟩
  · exact hb.1
  · exact hs.1

open Classical in
/-- **The rule**: if the known data guarantee a bound of at most `ϑ` for the nearest-node rule (`LowThetaBound`), use that rule;
otherwise follow the walk of [Gehnen2025Graph], Theorem 5. -/
noncomputable def lowTheta : Algorithm where
  next K v := if ∃ β ≤ K.vartheta, LowThetaBound K β then adaptive.next K v else followShortest.next K v

/-- Two algorithms with the same choices on the known data of an instance walk alike on it. -/
theorem lowTheta_run_eq {A B : Algorithm} {I : Instance} (h : ∀ v, A.next I.known v = B.next I.known v) :
    run A I = run B I := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [run]
    rw [ih, h]

/-- Algorithms that walk alike explore alike and have the same ratio. -/
theorem lowTheta_same {A B : Algorithm} {I : Instance} (h : run A I = run B I) :
    (Solves A I ↔ Solves B I) ∧ ratio A I = ratio B I := by
  refine ⟨by unfold Solves; rw [h], ?_⟩
  have h1 : travelled A I = travelled B I := by unfold travelled; rw [h]
  unfold ratio
  rw [h1]

/-- On every instance the rule is the nearest-node rule with a bound at most `ϑ`, or the walk of Theorem 5. -/
theorem lowTheta_cases (I : Instance) :
    ((∃ β ≤ I.known.vartheta, LowThetaBound I.known β) ∧ run lowTheta I = run adaptive I) ∨
      ((¬ ∃ β ≤ I.known.vartheta, LowThetaBound I.known β) ∧ run lowTheta I = run followShortest I) := by
  by_cases h : ∃ β ≤ I.known.vartheta, LowThetaBound I.known β
  · exact Or.inl ⟨h, lowTheta_run_eq (fun v => by simp only [lowTheta]; exact ite_eq_left h)⟩
  · exact Or.inr ⟨h, lowTheta_run_eq (fun v => by simp only [lowTheta]; exact ite_eq_right h)⟩

/-- **The rule explores every instance**, complete or not. -/
theorem lowTheta_solves (I : Instance) : Solves lowTheta I := by
  rcases lowTheta_cases I with ⟨⟨β, -, hβ⟩, h⟩ | ⟨-, h⟩
  · exact (lowTheta_same h).1.2 (adaptive_solves I hβ.complete)
  · exact (lowTheta_same h).1.2 (followShortest_solves I)

/-- **The rule has ratio at most `ϑ` on every instance**, as the walk of Theorem 5. -/
theorem lowTheta_ratio_le_vartheta (I : Instance) : ratio lowTheta I ≤ I.known.vartheta := by
  rcases lowTheta_cases I with ⟨⟨β, hle, hβ⟩, h⟩ | ⟨-, h⟩
  · rw [(lowTheta_same h).2]; exact hβ.adaptive_le.trans hle
  · rw [(lowTheta_same h).2]; exact followShortest_ratio_le I

/-- The rule keeps every bound that the known data guarantee. -/
theorem lowTheta_ratio_le {I : Instance} {β : ℝ} (hβ : LowThetaBound I.known β) : ratio lowTheta I ≤ β := by
  rcases lowTheta_cases I with ⟨-, h⟩ | ⟨h0, -⟩
  · rw [(lowTheta_same h).2]; exact hβ.adaptive_le
  · refine (lowTheta_ratio_le_vartheta I).trans (le_of_lt ?_)
    by_contra hc
    exact h0 ⟨β, not_lt.1 hc, hβ⟩

/-- **Below `min(ϑ, 2)` on the band class**, for every number of nodes: if all intervals lie in one band `[m, Λ m]` with
`Λ < 3` and `Λ < 2 ϑ - 1`, the ratio is at most `(1 + Λ)/2 < min(ϑ, 2)`. -/
theorem lowTheta_band_lt (I : Instance) {Λ : ℝ} (h : LowThetaBand I.known Λ) (h3 : Λ < 3)
    (hθ : Λ < 2 * I.known.vartheta - 1) :
    ratio lowTheta I ≤ (1 + Λ) / 2 ∧ (1 + Λ) / 2 < min I.known.vartheta 2 :=
  ⟨lowTheta_ratio_le (Or.inl ⟨Λ, h3.le, h, rfl⟩), lt_min (by linarith) (by linarith)⟩

/-- **Below `min(ϑ, 2)` on the spread class**, from some number of nodes on: for `Λ < 3` and `Λ < 2 θ - 1` there are a bound
`β < min(θ, 2)` and a number `N` such that the ratio is at most `β` on every instance of the class with `ϑ = θ` and at least
`N` nodes. -/
theorem lowTheta_spread_lt {θ Λ : ℝ} (h3 : Λ < 3) (hθ : Λ < 2 * θ - 1) :
    ∃ β < min θ 2, ∃ N : ℕ, ∀ I : Instance, I.known.vartheta = θ → N ≤ I.known.n →
      LowThetaSpread I.known Λ → ratio lowTheta I ≤ β := by
  have hlt : (1 + Λ) / 2 < min θ 2 := lt_min (by linarith) (by linarith)
  obtain ⟨β, h1, h2⟩ := exists_between hlt
  obtain ⟨N, hN⟩ := exists_nat_gt (Λ / (2 * (β - (1 + Λ) / 2)) + 1)
  refine ⟨β, h2, N, fun I _ hn hs => (lowTheta_ratio_le (Or.inr ⟨Λ, hs, rfl⟩)).trans ?_⟩
  have hd : 0 < 2 * (β - (1 + Λ) / 2) := by linarith
  have hn' : (N : ℝ) ≤ I.known.n := by exact_mod_cast hn
  have h4 : Λ / (2 * (β - (1 + Λ) / 2)) < (I.known.n : ℝ) - 1 := by linarith
  have h5 : (2 : ℝ) ≤ I.known.n := by exact_mod_cast lowTheta_two_le I.known
  rw [div_lt_iff₀ hd] at h4
  have h6 : Λ / (2 * ((I.known.n : ℝ) - 1)) ≤ β - (1 + Λ) / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- **Complete graphs with one interval**: ratio at most `(1 + ϑ)/2` for every `ϑ ≤ 3`.  `EstimatesComplete.adaptive_ratio_le`
needs `ϑ < 2`. -/
theorem lowTheta_uniform (I : Instance) (hU : I.known.UniformComplete) (h3 : I.known.vartheta ≤ 3) :
    ratio lowTheta I ≤ (1 + I.known.vartheta) / 2 := by
  obtain ⟨hG, ℓ, θ, hu⟩ := hU
  have he := lowTheta_edge hG I.known.s_ne_t
  have hv : I.known.vartheta = θ := I.known.vartheta_of_uniform hu he
  refine lowTheta_ratio_le (Or.inl ⟨_, h3, ⟨hG, ℓ, (hu _ he).1 ▸ I.known.lo_pos _ he, fun a b hab => ?_⟩, rfl⟩)
  have := hu _ (lowTheta_edge hG hab)
  rw [hv]
  exact ⟨this.1.ge, this.2.le⟩

/-! ## Members of the spread class that are in no small band -/

/-- The scale of a node: `1` in the first half, `ρ` in the second half. -/
noncomputable def lowThetaScale (n : ℕ) (ρ : ℝ) (x : Fin n) : ℝ := if 2 * x.val < n then 1 else ρ

/-- The lower end `g x * g y` of the link `x, y`, for the scales `g`. -/
noncomputable def lowThetaLo (n : ℕ) (ρ : ℝ) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun x y => lowThetaScale n ρ x * lowThetaScale n ρ y, fun _ _ => mul_comm _ _⟩

/-- A scale is between `1` and `ρ`. -/
theorem lowThetaScale_mem {n : ℕ} {ρ : ℝ} (hρ : 1 ≤ ρ) (x : Fin n) :
    1 ≤ lowThetaScale n ρ x ∧ lowThetaScale n ρ x ≤ ρ := by
  unfold lowThetaScale
  split_ifs
  · exact ⟨le_rfl, hρ⟩
  · exact ⟨hρ, le_rfl⟩

/-- Every lower end is positive. -/
theorem lowThetaLo_pos {n : ℕ} {ρ : ℝ} (hρ : 1 ≤ ρ) (e : Sym2 (Fin n)) : 0 < lowThetaLo n ρ e := by
  induction e using Sym2.ind with
  | _ x y =>
    have h1 := (lowThetaScale_mem hρ x).1
    have h2 := (lowThetaScale_mem hρ y).1
    exact mul_pos (by linarith) (by linarith)

/-- **Two scales**: the complete graph on `n` nodes with intervals `[g x g y, θ g x g y]`, where `g` is `1` on the first half of
the nodes and `ρ` on the second half. -/
noncomputable def lowThetaKnown (n : ℕ) (hn : 2 ≤ n) (θ ρ : ℝ) (hθ : 1 ≤ θ) (hρ : 1 ≤ ρ) : Known where
  n := n
  G := ⊤
  connected := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact SimpleGraph.connected_top
  lo := lowThetaLo n ρ
  hi := fun e => θ * lowThetaLo n ρ e
  lo_pos := fun e _ => lowThetaLo_pos hρ e
  lo_le_hi := fun e _ => le_mul_of_one_le_left (lowThetaLo_pos hρ e).le hθ
  s := ⟨0, by omega⟩
  t := ⟨n - 1, by omega⟩
  s_ne_t := by
    intro h
    have := congrArg Fin.val h
    simp only at this
    omega

/-- Its ratio `ϑ` is `θ`. -/
theorem lowThetaKnown_vartheta (n : ℕ) (hn : 2 ≤ n) (θ ρ : ℝ) (hθ : 1 ≤ θ) (hρ : 1 ≤ ρ) :
    (lowThetaKnown n hn θ ρ hθ hρ).vartheta = θ := by
  have : Nonempty (lowThetaKnown n hn θ ρ hθ hρ).G.edgeSet :=
    ⟨⟨_, lowTheta_edge (K := lowThetaKnown n hn θ ρ hθ hρ) rfl (lowThetaKnown n hn θ ρ hθ hρ).s_ne_t⟩⟩
  have hc : ∀ e : (lowThetaKnown n hn θ ρ hθ hρ).G.edgeSet,
      (lowThetaKnown n hn θ ρ hθ hρ).hi e / (lowThetaKnown n hn θ ρ hθ hρ).lo e = θ := fun e =>
    mul_div_cancel_right₀ θ (lowThetaLo_pos hρ e.1).ne'
  simp only [Known.vartheta, hc, ciSup_const]

/-- It is in the spread class with factor `θ ρ`. -/
theorem lowThetaKnown_spread (n : ℕ) (hn : 2 ≤ n) (θ ρ : ℝ) (hθ : 1 ≤ θ) (hρ : 1 ≤ ρ) :
    LowThetaSpread (lowThetaKnown n hn θ ρ hθ hρ) (θ * ρ) := by
  refine ⟨rfl, fun v a b _ _ => ?_⟩
  show θ * (lowThetaScale n ρ v * lowThetaScale n ρ a) ≤ θ * ρ * (lowThetaScale n ρ v * lowThetaScale n ρ b)
  have h1 : 1 ≤ lowThetaScale n ρ v := (lowThetaScale_mem hρ v).1
  have h2 : lowThetaScale n ρ a ≤ ρ := (lowThetaScale_mem hρ a).2
  have h3 : 1 ≤ lowThetaScale n ρ b := (lowThetaScale_mem hρ b).1
  have h4 : lowThetaScale n ρ a ≤ ρ * lowThetaScale n ρ b := by nlinarith
  calc θ * (lowThetaScale n ρ v * lowThetaScale n ρ a)
      ≤ θ * (lowThetaScale n ρ v * (ρ * lowThetaScale n ρ b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by linarith)) (by linarith)
    _ = θ * ρ * (lowThetaScale n ρ v * lowThetaScale n ρ b) := by ring

/-- With at least four nodes, no band of factor below `θ ρ²` holds all its intervals. -/
theorem lowThetaKnown_band (n : ℕ) (hn : 4 ≤ n) (θ ρ : ℝ) (hθ : 1 ≤ θ) (hρ : 1 ≤ ρ) {Λ : ℝ}
    (h : LowThetaBand (lowThetaKnown n (by omega) θ ρ hθ hρ) Λ) : θ * ρ ^ 2 ≤ Λ := by
  obtain ⟨-, m, hm, hb⟩ := h
  have h1 := (hb (⟨0, by omega⟩ : Fin n) (⟨1, by omega⟩ : Fin n) (fun h => absurd (congrArg Fin.val h) (by show ¬ 0 = 1; omega))).1
  have h2 := (hb (⟨n - 1, by omega⟩ : Fin n) (⟨n - 2, by omega⟩ : Fin n)
    (fun h => absurd (congrArg Fin.val h) (by show ¬ n - 1 = n - 2; omega))).2
  have e1 : lowThetaScale n ρ ⟨0, by omega⟩ = 1 := ite_eq_left (by simp only; omega)
  have e2 : lowThetaScale n ρ ⟨1, by omega⟩ = 1 := ite_eq_left (by simp only; omega)
  have e3 : lowThetaScale n ρ ⟨n - 1, by omega⟩ = ρ := ite_eq_right (by simp only; omega)
  have e4 : lowThetaScale n ρ ⟨n - 2, by omega⟩ = ρ := ite_eq_right (by simp only; omega)
  change m ≤ lowThetaScale n ρ _ * lowThetaScale n ρ _ at h1
  change θ * (lowThetaScale n ρ _ * lowThetaScale n ρ _) ≤ Λ * m at h2
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  have h5 : 0 < θ * (ρ * ρ) := by positivity
  have h6 : 0 < Λ := by
    by_contra hc
    push Not at hc
    nlinarith
  nlinarith

/-- **The gain is not empty**: for every `θ` with `1 < θ < 3` there are a scale `ρ > 1`, a bound `β < min(θ, 2)` and a number `N`
such that the rule has ratio at most `β` on the graph with two scales, for every `n ≥ N` and all weights in the intervals.
These instances have more than one interval, and no band of factor below `θ ρ²` holds them. -/
theorem lowTheta_two_scales {θ : ℝ} (h1 : 1 < θ) (h3 : θ < 3) :
    ∃ ρ : ℝ, ∃ hρ : 1 < ρ, ∃ β < min θ 2, ∃ N : ℕ, ∀ (n : ℕ) (hn : 4 ≤ n), N ≤ n → ∀ I : Instance,
      I.known = lowThetaKnown n (by omega) θ ρ h1.le hρ.le →
        I.known.vartheta = θ ∧ ratio lowTheta I ≤ β ∧ ∀ Λ, LowThetaBand I.known Λ → θ * ρ ^ 2 ≤ Λ := by
  have h0 : 0 < θ := by linarith
  have hlt : 1 < min 3 (2 * θ - 1) / θ := by
    rw [lt_div_iff₀ h0, one_mul]
    exact lt_min h3 (by linarith)
  obtain ⟨ρ, hρ, hρ2⟩ := exists_between hlt
  rw [lt_div_iff₀ h0, mul_comm] at hρ2
  obtain ⟨β, hβ, N, hN⟩ := lowTheta_spread_lt (hρ2.trans_le (min_le_left _ _)) (hρ2.trans_le (min_le_right _ _))
  refine ⟨ρ, hρ, β, hβ, N, fun n hn hNn I hI => ?_⟩
  have hv : I.known.vartheta = θ := by rw [hI]; exact lowThetaKnown_vartheta _ _ _ _ _ _
  refine ⟨hv, hN I hv (by rw [hI]; exact hNn) (by rw [hI]; exact lowThetaKnown_spread _ _ _ _ _ _), fun Λ hΛ => ?_⟩
  rw [hI] at hΛ
  exact lowThetaKnown_band n hn θ ρ h1.le hρ.le hΛ

/-- **Where hard instances are**: if the rule has ratio at least `min(ϑ, 2)` on an instance with a complete graph and
`Λ < min(3, 2 ϑ - 1)`, then some two links at one node differ by more than the factor `Λ`, or the graph has at most
`1 + Λ/(2 min(ϑ, 2) - 1 - Λ)` nodes. -/
theorem lowTheta_hard (I : Instance) (hG : I.known.G = ⊤) {Λ : ℝ} (h3 : Λ < 3)
    (hθ : Λ < 2 * I.known.vartheta - 1) (h : min I.known.vartheta 2 ≤ ratio lowTheta I) :
    (∃ v a b, v ≠ a ∧ v ≠ b ∧ Λ * I.known.lo s(v, b) < I.known.hi s(v, a)) ∨
      (I.known.n : ℝ) ≤ 1 + Λ / (2 * min I.known.vartheta 2 - 1 - Λ) := by
  by_cases hs : LowThetaSpread I.known Λ
  · right
    have h1 := h.trans (lowTheta_ratio_le (Or.inr ⟨Λ, hs, rfl⟩))
    have hlt : (1 + Λ) / 2 < min I.known.vartheta 2 := lt_min (by linarith) (by linarith)
    generalize min I.known.vartheta 2 = q at *
    have hn : (2 : ℝ) ≤ I.known.n := by exact_mod_cast lowTheta_two_le I.known
    have h2 : q - (1 + Λ) / 2 ≤ Λ / (2 * ((I.known.n : ℝ) - 1)) := by linarith
    rw [le_div_iff₀ (by linarith)] at h2
    have h4 : (I.known.n : ℝ) - 1 ≤ Λ / (2 * q - 1 - Λ) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    linarith
  · left
    by_contra hc
    push Not at hc
    exact hs ⟨hG, fun v a b ha hb => hc v a b ha hb⟩

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta
