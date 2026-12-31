module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesShort

@[expose] public section

/-!
# Online exploration, variant `estimates`: components that owe a debt, and the prices of their ports

Hub task #7517, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Row E2 is not proved here, and no better bound is proved.**  It stays open for `5/3 < ϑ < 941/251`.  This file proves the
components that a finite game with components as nodes needs.  The game itself is missing.

## The idea

In the chains of `EstimatesShort` and `EstimatesTargets` every level has the ratio of the final bound.  Here a level may have a
smaller ratio `1 + s` than the target `1 + S`, and gets a dearer round trip for it.  A component has *debt* `D` (`PortsDebt`) if its
floor misses `1 + S` times its offline tour by at most `D` times its return price `L`.  A last level that is not a chain may then
win back more than `D L` per component.  Without debt a component gives the ratio `1 + S` (`ratio_ge_of_ports`).

* *One level* (`ports_step`).  With the gain `g = (s + t (1 - s))/2` of `EstimatesShort.short_gain`, long chains turn debt `D` into every
  debt above `(D s + S - s)/(1 - s + g)`.
* *The limit* (`ports_debt`).  This map contracts, so every debt above `(S - s)/(1 - 2 s + g)` is reached, from a single edge.  For `ϑ ≥ 2`
  and `s = t = 1/2` this is `(8 S - 4)/3` (`ports_debt_half`).  The half theorems only give debts above `(8 S - 4)/3`: for `S ≥ 7/8` that threshold is at least `1`, so they do not by themselves give a debt `D ≤ 1`.  `PortsDebt`, `PortsPairDebt` and `PortsEvenDebt` are monotone in `D` (`ports_mono`), so a larger `D` is a weaker statement, not the same one.
* *The full price for every even family* (`ports_full`, `ports_even_debt`).  Call a family of excursions even if an even number of
  them changes the port.  For `2 s ≤ σ` every even family that explores a chain level pays the return price of a round trip: a
  visit `p → p` and later a visit `q → q` (`ports_two_sides`), two passes `p → q`, and all others.  The proof needs no order of the
  walk: all but a share `s/2` of the components (and `20` more) are fixed or have paid (`ports_payers`), and a dear crossing is worth
  `σ ω ≥ 2 s ω`, enough for the two components at its cut.  A fixed component whose doors are kept is visited by a round trip or
  passed twice, except at the one place where the walk turns (`ports_two`, `ports_turn_unique`).  So the property that one level
  needs is the price of round trips and double passes (`PortsPair`), and the next level has it again.  For `σ < 2 s` the
  same proof gives the gain `r (1 - s/2)` with `r = σ/2`, which is `s (2 s - σ)/4` less than `g` at `t = σ - s`.
* *Other prices.*  `LoopPays` speaks about excursions that form a round trip.  In a larger graph the robot can also leave at one port and
  come back at the other.  An even family pays two links per component for every `σ` (`ports_even`), and `k` passes pay `k` links per cut
  (`ports_passes`).  Above the floor `K (b + (1 + s) ω)` this is `(1 - s) K ω` and `(k - 1 - s) K ω`, for a return price of about `(1 - s + g) K ω`.

## Numerical search (not used in the proofs; about 30 CPU-minutes, local, so NOT upper limits)

Complete graphs with five nodes, two of the three inner ones replaced by components with two ports; the adversary answers at the first visit
of a port.  `D` is the debt.  "Known" is the best bound proved before.

| `ϑ` | price of the component | `D` | ratio found | known |
|---|---|---|---|---|
| `2` | one component, `k` passes pay `(k - 1) L`, no pass pays `L` | `0.35` | `1.624` (no component: `1.600`) | `1.697` |
| `2` | the same | `0.525` | `1.600` | `1.697` |
| `5/2` | two components, the same price | `0.6` | `1.7438` | `1.7333` |
| `13/5` | the same | `0.635` | `1.7565` | `1.74` |
| `13/5` | paths of known links (this price is right for them) | `0.74` | `1.7370` | `1.74` |
| `269/100` | paths of known links | `0.7445` | `1.7446` | `1.74` |
| `13/5` | chain level with `s = 1/5`, prices of this file | `0.683` | `1.7307` | `1.74` |
| `13/5` | chain level with `s = 2/5`, prices of this file | `0.65` | `1.7216` | `1.74` |
| `3` | one component, `k` passes pay `(k - 1) L` | `0.854` | `1.750` (no component: `1.750`) | `1.865` |

In the rows "prices of this file" these are `ports_even` and `ports_passes`; the search was made before `ports_full` was proved.
The two rows above the known bound at `5/2` and `13/5` use a price that is proved for chain components only for no pass and for two passes
(`ports_even_debt`); for `k ≥ 3` passes `(k - 1) L` is NOT proved.  They also use a debt a little below the one that `ports_debt` gives for
that ratio.  So they are a lead, not a bound.

## Status

| source | Lean | status |
|---|---|---|
| (none) the whole return price of a level | `ports_loop` | PROVED (hypotheses: `0 < ω`, `LoopPays G`, `WideFloor G b`, `a + σ ω = b + s ω`, `0 ≤ t ≤ s ≤ 1`, `s + t ≤ σ`, `0 < K`) |
| (none) prices of even families and of `k` passes | `ports_even`, `ports_passes` | PROVED (hypotheses: `WideFloor G b`, `0 ≤ σ`, `0 < ω`, `0 < K`; cut `0` is crossed an even number of times; every cut is crossed at least `k` times) |
| (none) the full return price for every even family, also `p → p` then `q → q` | `ports_full`, `ports_two_sides` | PROVED (hypotheses: `WideFloor G b`, `PortsPair G b (s ω)`, `a + σ ω = b + s ω`, `0 ≤ s ≤ 1`, `0 < ω`, `0 < K`; for the first `0 ≤ r ≤ s`, `2 r ≤ σ`, cut `0` is crossed an even number of times; for the second `2 s ≤ σ`, `t ≤ s`) |
| (none) every debt above the limit, at the full price for even families | `ports_even_step`, `ports_even_debt`, `ports_even_debt_half` | PROVED (hypotheses: `0 < s ≤ 1`, `s ≤ σ`, `0 ≤ r ≤ s`, `2 r ≤ σ`, `2 s - 1 < r (1 - s/2)`, `S - s < D (1 - 2 s + r (1 - s/2))`; for the step a component with `PortsPairDebt` and `D s + S - s < D' (1 - s + r (1 - s/2))`; for the last `1 ≤ σ`, `(8 S - 4)/3 < D`) |
| (none) the debt after one level | `ports_step` | PROVED (hypotheses: `0 < s ≤ 1`, `0 ≤ t ≤ s`, `s + t ≤ σ`, `2 s - 1 < g`, `D s + S - s < D' (1 - s + g)`, a component with debt `D`) |
| (none) every debt above the limit | `ports_debt`, `ports_debt_half` | PROVED (hypotheses: those on `s`, `t`, `σ`, and `S - s < D (1 - 2 s + g)`; for the second `1 ≤ σ`, `(8 S - 4)/3 < D`) |
| (none) no debt gives a ratio | `ratio_ge_of_ports` | PROVED (hypotheses: the algorithm explores every instance; `0 ≤ σ`, `0 ≤ 1 + S`, `1 + σ ≤ θ`, a component with debt `0`) |
| (none) a finite game with such components, items (1) and (2) of the brief | none | NOT STATED: numerical search only |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* A bound above the known ones for some `ϑ`, and a class of components that provably gives none.
* The transfer from a finite game with such components to all algorithms, and a certificate for such a game.
* The price `(k - 1) L` for `k ≥ 3` passes (`ports_passes` gives less; for even `k` the price `L` is proved).
* The exact price of an even family for `σ < 2 s`: whether it is below the price of a round trip is not decided here.
* Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesPorts

open MobilityMatters.Formalization
open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.EstimatesLower
open MobilityMatters.Survey.OnlineExploration.EstimatesLevels
open MobilityMatters.Survey.OnlineExploration.EstimatesReturn
open MobilityMatters.Survey.OnlineExploration.EstimatesWide
open MobilityMatters.Survey.OnlineExploration.EstimatesShort

/-! ## The prices of a component -/

/-- A round trip through the component costs at least `L` more than the floor `b`. -/
def PortsLoop {σ a p ω : ℝ} (G : Gadget σ a p ω) (b L : ℝ) : Prop :=
  ∀ Es, Valid G.Adj G.port Es → (∀ v, v ∈ Es.flatten) → Loop Es → b + L ≤ esum (G.W Es.flatten) Es

/-- **A component with debt `D`**: some component has a floor `b`, an offline tour of cost at most `p` and a return price
`L > 0` such that the floor misses `1 + S` times the offline tour by at most `D L`. -/
def PortsDebt (σ S D : ℝ) : Prop :=
  ∃ a p ω : ℝ, ∃ G : Gadget σ a p ω, ∃ b L : ℝ, 0 < L ∧ WideFloor G b ∧ PortsLoop G b L ∧ (1 + S) * p ≤ b + D * L

/-- A larger debt is easier. -/
theorem ports_mono {σ S D D' : ℝ} (h : PortsDebt σ S D) (hD : D ≤ D') : PortsDebt σ S D' := by
  obtain ⟨a, p, ω, G, b, L, hL, hF, hl, hd⟩ := h
  exact ⟨a, p, ω, G, b, L, hL, hF, hl, hd.trans (by nlinarith)⟩

/-- The same component with other numbers for its payments. -/
def portsLabel {σ a p ω b L : ℝ} (G : Gadget σ a p ω) (hF : WideFloor G b) (hl : PortsLoop G b L) (a' ω' : ℝ)
    (h1 : a' ≤ b) (h2 : a' + σ * ω' ≤ b + L) : Gadget σ a' p ω' where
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
  W := G.W
  W_symm := G.W_symm
  lo_le := G.lo_le
  le_hi := G.le_hi
  stable := G.stable
  any := fun Es hV hC => h1.trans (hF Es hV hC)
  closed := fun E hV hC hE => h2.trans (by
    have := hl [E] hV (by simpa using hC) ⟨by simp, by simpa using hE⟩
    simpa [esum_cons, esum_nil] using this)
  tour := G.tour

/-! ## One level, with all its prices -/

section level

variable {σ a p ω b s t : ℝ} {G : Gadget σ a p ω} {K : ℕ} {Es : List (List (Bool ⊕ (Fin K × G.V)))}

/-- **Repeated passes**: if every cut is crossed at least `k` times, the walk pays `k` links per cut above the floors. -/
theorem ports_passes (hF : WideFloor G b) (h0 : 0 ≤ σ) (hω : 0 < ω) (hK : 0 < K)
    (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) {k : ℕ} (hk : ∀ l ≤ K, k ≤ cnt l Es) :
    K * b + (K + 1) * (k * ω) ≤ esum (shortW G s Es.flatten) Es := by
  rw [short_cost hK hV]
  have h1 : ∑ _j ∈ Finset.range K, b ≤ ∑ j ∈ Finset.range K, inside G Es j :=
    Finset.sum_le_sum (fun j hj => wide_inside hF hV hC (Finset.mem_range.1 hj))
  have h2 : ∑ _l ∈ Finset.range (K + 1), k * ω ≤
      ∑ l ∈ Finset.range (K + 1), (ω * cnt l Es + σ * ω * shortDear G s l Es) := by
    refine Finset.sum_le_sum (fun l hl => ?_)
    have h3 : (k : ℝ) ≤ cnt l Es := by exact_mod_cast hk l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
    have h4 : 0 ≤ σ * ω * (shortDear G s l Es : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 hω.le]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1 h2
  push_cast at h2
  linarith

/-- **Every even family**: if one cut is crossed an even number of times, the walk pays two links per component above the
floors, also if its excursions do not form a round trip. -/
theorem ports_even (hF : WideFloor G b) (h0 : 0 ≤ σ) (hω : 0 < ω) (hK : 0 < K)
    (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) (he : cnt 0 Es % 2 = 0) :
    K * (b + 2 * ω) ≤ esum (shortW G s Es.flatten) Es := by
  obtain ⟨N, hN⟩ := cnt_parity hV
  have hN2 : N % 2 = 0 := by rw [← hN 0 (Nat.zero_le _), he]
  have h2 := even_sum (K := K) (fun l => cnt l Es) (fun l hl => by rw [hN l hl, hN2])
    (fun l l' hl hl' h => cnt_zero hV hC (G.port false) hl' hl h.1 h.2)
  have h2 : (2 * K : ℝ) ≤ ((∑ l ∈ Finset.range (K + 1), cnt l Es : ℕ) : ℝ) := by exact_mod_cast h2
  rw [short_cost hK hV, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ _j ∈ Finset.range K, b ≤ ∑ j ∈ Finset.range K, inside G Es j :=
    Finset.sum_le_sum (fun j hj => wide_inside hF hV hC (Finset.mem_range.1 hj))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have h3 : 0 ≤ ∑ l ∈ Finset.range (K + 1), σ * ω * (shortDear G s l Es : ℝ) :=
    Finset.sum_nonneg (fun l _ => by positivity)
  push_cast at h2
  nlinarith [mul_le_mul_of_nonneg_left h2 hω.le]

/-- **The whole return price of a level** (`short_loop` keeps only the part `s K ω` of it). -/
theorem ports_loop (hF : WideFloor G b) (hs0 : 0 ≤ s) (h1 : s ≤ 1) (ht0 : 0 ≤ t) (hts : t ≤ s) (hst : s + t ≤ σ)
    (hs : a + σ * ω = b + s * ω) (hω : 0 < ω) (hL : LoopPays G) (hK : 0 < K)
    (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) (hl : Loop Es) :
    K * (b + (1 + s) * ω) + (K * (1 - s + (s + t * (1 - s)) / 2) - 11) * ω ≤ esum (shortW G s Es.flatten) Es := by
  have k := short_gain hF hs0 h1 ht0 hts hst hs hω hL hK hV hC hl
  have e1 : ∑ j ∈ Finset.range K, (inside G Es j - b) = ∑ j ∈ Finset.range K, inside G Es j - K * b := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e2 : ∑ l ∈ Finset.range (K + 1), (ω * cnt l Es + σ * ω * shortDear G s l Es) =
      ∑ l ∈ Finset.range (K + 1), (σ * ω * shortDear G s l Es + ω * ((cnt l Es : ℝ) - 2)) + (K + 1) * (2 * ω) := by
    have : ∑ _l ∈ Finset.range (K + 1), 2 * ω = (K + 1) * (2 * ω) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    rw [← this, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  rw [short_cost hK hV, e2]
  rw [e1] at k
  nlinarith

end level

/-! ## The debt after one level, and its limit -/

/-- **One level**: components with debt `D` give components with every debt `D'` such that
`D s + (S - s) < D' (1 - s + (s + t (1 - s))/2)`. -/
theorem ports_step {σ S D D' s t : ℝ} (hs0 : 0 < s) (h1 : s ≤ 1) (ht0 : 0 ≤ t) (hts : t ≤ s) (hst : s + t ≤ σ)
    (hgap : 2 * s - 1 < (s + t * (1 - s)) / 2) (hD : D * s + (S - s) < D' * (1 - s + (s + t * (1 - s)) / 2))
    (h : PortsDebt σ S D) : PortsDebt σ S D' := by
  obtain ⟨a, p, w, G₀, b, L, hL, hF, hl, hd⟩ := h
  obtain ⟨g, hg⟩ : ∃ g, g = (s + t * (1 - s)) / 2 := ⟨_, rfl⟩
  obtain ⟨ω, hω'⟩ : ∃ ω, ω = L / s := ⟨_, rfl⟩
  have hω : 0 < ω := by rw [hω']; positivity
  have hLω : L = s * ω := by rw [hω']; field_simp
  have hsσ : s ≤ σ := by linarith
  have hle : s * ω ≤ σ * ω := mul_le_mul_of_nonneg_right hsσ hω.le
  let G := portsLabel G₀ hF hl (b + s * ω - σ * ω) ω (by linarith) (by linarith)
  have hF' : WideFloor G b := hF
  have hL' : LoopPays G := fun Es hV hC hE => le_trans (by linarith) (hl Es hV hC hE)
  have hs : (b + s * ω - σ * ω) + σ * ω = b + s * ω := by ring
  rw [← hg] at hgap hD
  have hδ : 0 < g - (2 * s - 1) := by linarith
  have hη : 0 < D' * (1 - s + g) - (D * s + (S - s)) := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (max (11 / (g - (2 * s - 1)))
    ((1 + |S| + 11 * |D'|) / (D' * (1 - s + g) - (D * s + (S - s)))))
  have k1 := (le_max_left _ _).trans_lt hK
  have k2 := (le_max_right _ _).trans_lt hK
  have hK0 : (0 : ℝ) < K := (by positivity : (0 : ℝ) < 11 / (g - (2 * s - 1))).trans k1
  rw [div_lt_iff₀ hδ] at k1
  rw [div_lt_iff₀ hη] at k2
  have hKn : 0 < K := by exact_mod_cast hK0
  have hk : K * (2 * s - 1) + 11 ≤ K * ((s + t * (1 - s)) / 2) := by rw [← hg]; linarith
  have hKs : 0 ≤ K * s := by positivity
  refine ⟨_, _, _, shortGadget hω G hL' hF' hs hs0.le h1 ht0 hts hst hKn hk, K * (b + (1 + s) * ω),
    (K * (1 - s + g) - 11) * ω, mul_pos (by nlinarith) hω,
    fun Es hV hC => short_any hF' (by linarith) hs0.le h1 hs hω hL' hKn hV hC, fun Es hV hC hE => ?_, ?_⟩
  · rw [hg]; exact ports_loop hF' hs0.le h1 ht0 hts hst hs hω hL' hKn hV hC hE
  · have e1 : K * ((1 + S) * p) ≤ K * (b + D * (s * ω)) := by
      rw [← hLω]; exact mul_le_mul_of_nonneg_left hd hK0.le
    have e2 : 1 + S + 11 * D' ≤ K * (D' * (1 - s + g) - (D * s + (S - s))) := by
      have := le_abs_self S
      have := le_abs_self D'
      linarith
    have e3 := mul_le_mul_of_nonneg_right e2 hω.le
    nlinarith

/-- The component of depth `0`. -/
theorem ports_base {σ S s : ℝ} (hs0 : 0 < s) (h1 : s ≤ 1) (hsσ : s ≤ σ) : PortsDebt σ S ((1 + S) / s) := by
  obtain ⟨G, hL, hF⟩ := short_base hs0.le h1 hsσ
  refine ⟨_, _, _, G, 0, s, hs0, hF, fun Es hV hC hE => le_trans (by linarith) (hL Es hV hC hE), ?_⟩
  have : (1 + S) / s * s = 1 + S := by field_simp
  linarith

/-- **The limit of the levels**: if a level turns a debt `D` into every `D'` with `D s + (S - s) < D' (1 - s + g)`, then from
any first debt it reaches some debt from which one more level gives `D`, for every `D` with `S - s < D (1 - 2 s + g)`. -/
theorem ports_limit {P : ℝ → Prop} {S D D₀ s g : ℝ} (h0 : P D₀) (hs0 : 0 < s) (h1 : s ≤ 1) (hgap : 2 * s - 1 < g)
    (step : ∀ D D', D * s + (S - s) < D' * (1 - s + g) → P D → P D') (hD : S - s < D * (1 - 2 * s + g)) :
    ∃ D₁, D₁ * s + (S - s) < D * (1 - s + g) ∧ P D₁ := by
  have hc : 0 < 1 - s + g := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = s / (1 - s + g) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one hc]; linarith
  have hρc : ρ * (1 - s + g) = s := by rw [hρ]; field_simp
  obtain ⟨x, hx⟩ : ∃ x, x = |D₀ - D| := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact abs_nonneg _
  have key : ∀ n : ℕ, ∃ D₁, D₁ ≤ D + x * ρ ^ n ∧ P D₁ := by
    intro n
    induction n with
    | zero =>
      refine ⟨D₀, ?_, h0⟩
      have := le_abs_self (D₀ - D)
      rw [pow_zero, mul_one, hx]; linarith
    | succ n ih =>
      obtain ⟨D₁, k1, k2⟩ := ih
      refine ⟨_, le_rfl, step D₁ _ ?_ k2⟩
      have e : (D + x * ρ ^ (n + 1)) * (1 - s + g) = D * (1 - s + g) + x * ρ ^ n * s := by
        calc _ = D * (1 - s + g) + x * ρ ^ n * (ρ * (1 - s + g)) := by ring
          _ = _ := by rw [hρc]
      have := mul_le_mul_of_nonneg_right k1 hs0.le
      rw [e]
      linarith
  have hη : 0 < D * (1 - 2 * s + g) - (S - s) := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < (D * (1 - 2 * s + g) - (S - s)) / (x + 1) by positivity) hρ1
  rw [lt_div_iff₀ (by linarith)] at hn
  obtain ⟨D₁, k1, k2⟩ := key n
  refine ⟨D₁, ?_, k2⟩
  have hp : 0 ≤ ρ ^ n := pow_nonneg hρ0 n
  have h2 : x * ρ ^ n * s ≤ ρ ^ n * (x + 1) := by
    have : x * ρ ^ n * s ≤ x * ρ ^ n * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have := mul_le_mul_of_nonneg_right k1 hs0.le
  linarith

/-- **The debt of chain components.**  Let `g = (s + t (1 - s))/2` be the gain of a level with ratio `1 + s`.  For every
`S` there are components with each debt `D` such that `S - s < D (1 - 2 s + g)`. -/
theorem ports_debt {σ S D s t : ℝ} (hs0 : 0 < s) (h1 : s ≤ 1) (ht0 : 0 ≤ t) (hts : t ≤ s) (hst : s + t ≤ σ)
    (hgap : 2 * s - 1 < (s + t * (1 - s)) / 2) (hD : S - s < D * (1 - 2 * s + (s + t * (1 - s)) / 2)) :
    PortsDebt σ S D := by
  obtain ⟨D₁, hD₁, h⟩ := ports_limit (P := PortsDebt σ S) (ports_base hs0 h1 (by linarith)) hs0 h1 hgap
    (fun _ _ hd h => ports_step hs0 h1 ht0 hts hst hgap hd h) hD
  exact ports_step hs0 h1 ht0 hts hst hgap hD₁ h

/-- The level with `s = t = 1/2`: for `ϑ ≥ 2` the debt per return price can be every number above `(8 S - 4)/3`. -/
theorem ports_debt_half {σ S D : ℝ} (hσ : 1 ≤ σ) (hD : (8 * S - 4) / 3 < D) : PortsDebt σ S D :=
  ports_debt (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num) le_rfl (by linarith) (by norm_num)
    (by linarith)

/-! ## Components without debt give a bound for all algorithms -/

/-- **From debt `0` to a ratio**: for every algorithm that explores all instances and every `θ ≥ 1 + σ`. -/
theorem ratio_ge_of_ports (A : Algorithm) (hsol : ∀ I : Instance, Solves A I) {σ S θ : ℝ} (h0 : 0 ≤ σ) (hS : 0 ≤ 1 + S)
    (hθ : 1 + σ ≤ θ) (h : PortsDebt σ S 0) : ∃ I : Instance, I.known.vartheta = θ ∧ 1 + S ≤ ratio A I := by
  obtain ⟨a, p, ω, G, b, L, hL, hF, hl, hd⟩ := h
  obtain ⟨I, i1, i2, i3, i4⟩ := gadget_instance A hsol (θ := θ) h0 hθ
    (portsLabel G hF hl b 0 le_rfl (by linarith))
  refine ⟨I, i1, ?_⟩
  unfold ratio
  rw [le_div_iff₀ i3]
  linarith [mul_le_mul_of_nonneg_left i4 hS]

/-! ## Families of visits: which ones pay the return price -/

/-- Two excursions with the same first node and the same last node: the component is passed twice in the same direction. -/
def PortsTwice {V : Type} (Es : List (List V)) : Prop :=
  ∃ E F, Es = [E, F] ∧ E.head? = F.head? ∧ E.getLast? = F.getLast?

/-- Round trips and double passes cost at least `L` more than the floor `b`. -/
def PortsPair {σ a p ω : ℝ} (G : Gadget σ a p ω) (b L : ℝ) : Prop :=
  ∀ Es, Valid G.Adj G.port Es → (∀ v, v ∈ Es.flatten) → (Loop Es ∨ PortsTwice Es) → b + L ≤ esum (G.W Es.flatten) Es

open Classical in
/-- An even number of the excursions goes from one port to the other. -/
def PortsEvenFamily {V : Type} (Es : List (List V)) : Prop :=
  (Es.countP (fun E => decide (E.head? ≠ E.getLast?))) % 2 = 0

/-- **The full price for every even family**: covering excursions of which an even number changes the port cost at least `L` more
than the floor `b`, in whatever order and at whatever ports the others start. -/
def PortsEven {σ a p ω : ℝ} (G : Gadget σ a p ω) (b L : ℝ) : Prop :=
  ∀ Es, Valid G.Adj G.port Es → (∀ v, v ∈ Es.flatten) → PortsEvenFamily Es → b + L ≤ esum (G.W Es.flatten) Es

theorem PortsPair.loop {σ a p ω b L : ℝ} {G : Gadget σ a p ω} (h : PortsPair G b L) : PortsLoop G b L :=
  fun Es hV hC hl => h Es hV hC (Or.inl hl)

section visits

variable {σ a p ω b : ℝ} {G : Gadget σ a p ω} {K : ℕ} {Es : List (List (Bool ⊕ (Fin K × G.V)))}

variable (G) in
/-- All links that `E` uses at the component `j` end at its port `false` on the left and at its port `true` on the right. -/
def PortsDoors (j : ℕ) (hj : j < K) (E : List (Bool ⊕ (Fin K × G.V))) : Prop :=
  (∀ u v, Step E u v → SAdj G.Adj G.port u v → cross j u v →
    u = Sum.inr (⟨j, hj⟩, G.port false) ∨ v = Sum.inr (⟨j, hj⟩, G.port false)) ∧
  (∀ u v, Step E u v → SAdj G.Adj G.port u v → cross (j + 1) u v →
    u = Sum.inr (⟨j, hj⟩, G.port true) ∨ v = Sum.inr (⟨j, hj⟩, G.port true))

theorem ports_cnt_cons (l : ℕ) (E) (Es : List (List (Bool ⊕ (Fin K × G.V)))) :
    cnt l (E :: Es) = cnt l [E] + cnt l Es := by
  unfold cnt; rw [esum_cons, esum_cons, esum_nil, add_zero]

theorem ports_subs_cons (j : ℕ) (E) (Es : List (List (Bool ⊕ (Fin K × G.V)))) :
    subs j (E :: Es) = subs j [E] ++ subs j Es := by
  simp [subs]

theorem ports_cnt_mem {l : ℕ} {E} (hE : E ∈ Es) : cnt l [E] ≤ cnt l Es := by
  induction Es with
  | nil => simp at hE
  | cons F Es ih =>
    rw [ports_cnt_cons l F Es]
    rcases List.mem_cons.1 hE with rfl | h
    · omega
    · have := ih h; omega

theorem ports_valid_one (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) {E} (hE : E ∈ Es) :
    Valid (SAdj G.Adj G.port) Sum.inl [E] := fun F hF => by
  obtain rfl : F = E := by simpa using hF
  exact hV _ hE

theorem ports_valid_tail {E} (hV : Valid (SAdj G.Adj G.port) Sum.inl (E :: Es)) :
    Valid (SAdj G.Adj G.port) Sum.inl Es := fun F hF => hV F (List.mem_cons_of_mem _ hF)

/-- The parity of the crossings of one excursion. -/
theorem ports_parity {E : List (Bool ⊕ (Fin K × G.V))} {b b' : Bool} (h : E.head? = some (Sum.inl b))
    (h' : E.getLast? = some (Sum.inl b')) {l : ℕ} (hl : l ≤ K) : cnt l [E] % 2 = if b = b' then 0 else 1 := by
  have h2 := parity_changes (fun u : Bool ⊕ (Fin K × G.V) => pos u ≤ l) E _ _ h h'
  unfold cnt
  rw [esum_cons, esum_nil, add_zero]
  refine (Eq.trans ?_ h2).trans ?_
  · rfl
  · cases b <;> cases b' <;> simp [pos, hl]

/-- No crossing, no visit. -/
theorem ports_no_visit (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) {j : ℕ} (hj : j < K) (h : cnt j Es = 0)
    (h' : cnt (j + 1) Es = 0) : subs j Es = [] := by
  have := cnt_add hV hj
  exact List.length_eq_zero_iff.1 (by omega)

/-- **The visits of one excursion** to a component whose doors are kept: each starts where the one before it ended, the first
at the port on the side of the start, the last at the port on the side of the end. -/
theorem ports_visits {E : List (Bool ⊕ (Fin K × G.V))} (hV : Valid (SAdj G.Adj G.port) Sum.inl [E]) {j : ℕ} (hj : j < K)
    (hd : PortsDoors G j hj E) {b b' : Bool} (hb : E.head? = some (Sum.inl b)) (hb' : E.getLast? = some (Sum.inl b')) :
    (subs j [E]).IsChain (fun E F => E.getLast? = F.head?) ∧
      (∀ F, (subs j [E]).head? = some F → F.head? = some (G.port b)) ∧
      (∀ F, (subs j [E]).getLast? = some F → F.getLast? = some (G.port b')) := by
  classical
  obtain ⟨h1, h2⟩ := hd
  let R : Bool ⊕ (Fin K × G.V) → Bool ⊕ (Fin K × G.V) → Prop := fun u v => SAdj G.Adj G.port u v ∧
      (cross j u v → u = Sum.inr (⟨j, hj⟩, G.port false) ∨ v = Sum.inr (⟨j, hj⟩, G.port false)) ∧
      (cross (j + 1) u v → u = Sum.inr (⟨j, hj⟩, G.port true) ∨ v = Sum.inr (⟨j, hj⟩, G.port true))
  have hR : E.IsChain R := chain_of_step _ (fun u v hs => by
    have h := hs.rel (hV E (by simp)).2.1
    exact ⟨h, h1 u v hs h, h2 u v hs h⟩)
  let φ : Bool ⊕ (Fin K × G.V) → Bool := fun u => decide (j + 1 < pos u)
  have hstep : ∀ u v x, (pos u = pos v ∨ pos u + 1 = pos v ∨ pos v + 1 = pos u) →
      (cross j u v → u = Sum.inr (⟨j, hj⟩, G.port false) ∨ v = Sum.inr (⟨j, hj⟩, G.port false)) →
      (cross (j + 1) u v → u = Sum.inr (⟨j, hj⟩, G.port true) ∨ v = Sum.inr (⟨j, hj⟩, G.port true)) →
      comp j u = some x → comp j v = none → x = G.port (φ v) := by
    intro u v x p3 c1 c2 hu hv
    have p1 := comp_pos hu
    have p2 := (comp_eq_none hj).1 hv
    obtain ⟨_, e⟩ := comp_eq_some.1 hu
    have key : ∀ b, (u = Sum.inr (⟨j, hj⟩, G.port b) ∨ v = Sum.inr (⟨j, hj⟩, G.port b)) → x = G.port b := by
      rintro b (h | h)
      · rw [e] at h
        simpa using h
      · rw [h] at p2; exact absurd rfl p2
    rcases Nat.lt_or_ge (j + 1) (pos v) with h | h
    · have e : φ v = true := decide_eq_true h
      rw [e]; exact key true (c2 (by unfold cross; omega))
    · have e : φ v = false := decide_eq_false (by omega)
      rw [e]; exact key false (c1 (by unfold cross; omega))
  have cs : ∀ l (u v : Bool ⊕ (Fin K × G.V)), cross l v u → cross l u v := by
    intro l u v h; unfold cross at h ⊢; omega
  have hφ : ∀ c : Bool, φ (Sum.inl c) = c := by
    intro c; cases c
    · exact decide_eq_false (by simp [pos])
    · exact decide_eq_true (by simp only [pos]; omega)
  obtain ⟨g1, g2, g3, -⟩ := link_parts (comp j) φ G.port R (by
      rintro u v ⟨hs, -, -⟩ hu hv
      have p1 := (comp_eq_none hj).1 hu
      have p2 := (comp_eq_none hj).1 hv
      have p3 := hs.pos
      show decide _ = decide _
      rw [decide_eq_decide]; omega) (by
      rintro u v y ⟨hs, c1, c2⟩ hu hv
      exact hstep v u y (by have := hs.pos; omega) (fun h => (c1 (cs _ _ _ h)).symm)
          (fun h => (c2 (cs _ _ _ h)).symm) hv hu) (by
      rintro u v x ⟨hs, c1, c2⟩ hu hv
      exact hstep u v x (by have := hs.pos; omega) c1 c2 hu hv) E hR
  have e : subs j [E] = parts (comp j) E := by simp [subs]
  rw [e]
  refine ⟨g1, fun F hF => ?_, fun F hF => ?_⟩
  · rw [g2 _ hb rfl F hF, hφ]
  · rw [g3 _ hb' rfl F hF, hφ]

/-- Excursions that cross both cuts of a component once pass it once. -/
theorem ports_once {j : ℕ} (hj : j < K) : ∀ Es : List (List (Bool ⊕ (Fin K × G.V))),
    Valid (SAdj G.Adj G.port) Sum.inl Es → (∀ E ∈ Es, PortsDoors G j hj E) → cnt j Es = 1 → cnt (j + 1) Es = 1 →
      ∃ v c, subs j Es = [v] ∧ v.head? = some (G.port c) ∧ v.getLast? = some (G.port !c)
  | [], _, _, h, _ => by simp [cnt, esum] at h
  | E :: Es, hV, hD, h1, h2 => by
    have v1 := ports_valid_one hV (E := E) (by simp)
    have v2 := ports_valid_tail hV
    obtain ⟨-, -, ⟨c, hc⟩, c', hc'⟩ := hV E (by simp)
    have p1 := ports_parity hc hc' (l := j) (by omega)
    have p2 := ports_parity hc hc' (l := j + 1) (by omega)
    rw [ports_cnt_cons] at h1 h2
    rw [ports_subs_cons]
    by_cases hcc : c = c'
    · rw [ite_eq_left hcc] at p1 p2
      obtain ⟨v, d, e, k⟩ := ports_once hj Es v2 (fun F hF => hD F (List.mem_cons_of_mem _ hF)) (by omega) (by omega)
      exact ⟨v, d, by rw [ports_no_visit v1 hj (by omega) (by omega), e]; rfl, k⟩
    · rw [ite_eq_right hcc] at p1 p2
      have k0 := cnt_add v1 hj
      obtain ⟨v, hv⟩ := List.length_eq_one_iff.1 (show (subs j [E]).length = 1 by omega)
      obtain ⟨-, k2, k3⟩ := ports_visits v1 hj (hD E (by simp)) hc hc'
      rw [hv] at k2 k3
      have : c' = !c := (by decide : ∀ c c' : Bool, ¬ c = c' → c' = !c) c c' hcc
      refine ⟨v, c, by rw [ports_no_visit v2 hj (by omega) (by omega), hv]; rfl, k2 v rfl, ?_⟩
      rw [← this]; exact k3 v rfl

/-- The walk turns at the component `j`: no excursion crosses both its cuts, and one crosses the left one. -/
def PortsTurn (j : ℕ) (Es : List (List (Bool ⊕ (Fin K × G.V)))) : Prop :=
  (∃ E ∈ Es, cnt j [E] ≠ 0 ∧ cnt (j + 1) [E] = 0) ∧ ∀ E ∈ Es, cnt j [E] = 0 ∨ cnt (j + 1) [E] = 0

theorem ports_some_cross {l : ℕ} : ∀ Es : List (List (Bool ⊕ (Fin K × G.V))), cnt l Es ≠ 0 → ∃ E ∈ Es, cnt l [E] ≠ 0
  | [], h => absurd rfl h
  | E :: Es, h => by
    rw [ports_cnt_cons l E Es] at h
    by_cases h0 : cnt l [E] = 0
    · obtain ⟨F, hF, h'⟩ := ports_some_cross (l := l) Es (by omega)
      exact ⟨F, by simp [hF], h'⟩
    · exact ⟨E, by simp, h0⟩

/-- **A component with both cuts crossed twice** is visited by a round trip or passed twice, or the walk turns there. -/
theorem ports_two {j : ℕ} (hj : j < K) : ∀ Es : List (List (Bool ⊕ (Fin K × G.V))),
    Valid (SAdj G.Adj G.port) Sum.inl Es → (∀ E ∈ Es, PortsDoors G j hj E) → cnt j Es = 2 → cnt (j + 1) Es = 2 →
      Loop (subs j Es) ∨ PortsTwice (subs j Es) ∨ PortsTurn j Es
  | [], _, _, h, _ => by simp [cnt, esum] at h
  | E :: Es, hV, hD, h1, h2 => by
    have v1 := ports_valid_one hV (E := E) (by simp)
    have v2 := ports_valid_tail hV
    have hD' := fun F hF => hD F (List.mem_cons_of_mem E hF)
    obtain ⟨-, -, ⟨c, hc⟩, c', hc'⟩ := hV E (by simp)
    have p1 := ports_parity hc hc' (l := j) (by omega)
    have p2 := ports_parity hc hc' (l := j + 1) (by omega)
    have k0 := cnt_add v1 hj
    obtain ⟨k1, k2, k3⟩ := ports_visits v1 hj (hD E (by simp)) hc hc'
    rw [ports_cnt_cons] at h1 h2
    rw [ports_subs_cons]
    by_cases hcc : c = c'
    · rw [ite_eq_left hcc] at p1 p2
      by_cases a1 : cnt j [E] = 0 <;> by_cases a2 : cnt (j + 1) [E] = 0
      · rw [ports_no_visit v1 hj a1 a2, List.nil_append]
        rcases ports_two hj Es v2 hD' (by omega) (by omega) with h | h | ⟨⟨F, f1, f2⟩, f3⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · refine Or.inr (Or.inr ⟨⟨F, by simp [f1], f2⟩, fun F' hF' => ?_⟩)
          rcases List.mem_cons.1 hF' with rfl | h
          · exact Or.inl a1
          · exact f3 _ h
      · refine Or.inr (Or.inr ⟨?_, fun F' hF' => ?_⟩)
        · obtain ⟨F, f1, f2⟩ := ports_some_cross (l := j) Es (by omega)
          have := ports_cnt_mem (l := j + 1) f1
          exact ⟨F, by simp [f1], f2, by omega⟩
        · rcases List.mem_cons.1 hF' with rfl | h
          · exact Or.inl a1
          · have := ports_cnt_mem (l := j + 1) h; exact Or.inr (by omega)
      · refine Or.inr (Or.inr ⟨⟨E, by simp, a1, a2⟩, fun F' hF' => ?_⟩)
        rcases List.mem_cons.1 hF' with rfl | h
        · exact Or.inr a2
        · have := ports_cnt_mem (l := j) h; exact Or.inl (by omega)
      · rw [ports_no_visit v2 hj (by omega) (by omega), List.append_nil]
        obtain ⟨v, w, hv⟩ := List.length_eq_two.1 (show (subs j [E]).length = 2 by omega)
        refine Or.inl ⟨k1, ?_⟩
        rw [hv] at k2 k3 ⊢
        show v.head? = w.getLast?
        rw [k2 v rfl, k3 w rfl, hcc]
    · rw [ite_eq_right hcc] at p1 p2
      obtain ⟨v, hv⟩ := List.length_eq_one_iff.1 (show (subs j [E]).length = 1 by omega)
      obtain ⟨w, d, hw, w1, w2⟩ := ports_once hj Es v2 hD' (by omega) (by omega)
      rw [hv] at k2 k3 ⊢
      rw [hw]
      have k2 := k2 v rfl
      have k3 := k3 v rfl
      have e : c' = !c := (by decide : ∀ c c' : Bool, ¬ c = c' → c' = !c) c c' hcc
      rw [e] at k3
      by_cases hd : d = c
      · subst hd
        exact Or.inr (Or.inl ⟨v, w, rfl, by rw [k2, w1], by rw [k3, w2]⟩)
      · have e' : d = !c := (by decide : ∀ c d : Bool, ¬ d = c → d = !c) c d hd
        subst e'
        refine Or.inl ⟨?_, ?_⟩
        · show List.IsChain _ [v, w]
          rw [List.isChain_cons_cons]
          exact ⟨by rw [k3, w1], List.IsChain.singleton _⟩
        · show v.head? = w.getLast?
          rw [k2, w2, Bool.not_not]

/-- An excursion that turns behind the cut `j` crosses all cuts before it. -/
theorem ports_order {E : List (Bool ⊕ (Fin K × G.V))} (hV : Valid (SAdj G.Adj G.port) Sum.inl [E]) {j : ℕ} (hj : j < K)
    (h1 : cnt j [E] ≠ 0) (h2 : cnt (j + 1) [E] = 0) {l : ℕ} (hl : l ≤ j) : cnt l [E] ≠ 0 := by
  intro h0
  obtain ⟨-, -, ⟨c, hc⟩, -⟩ := hV E (by simp)
  have e : ∀ m, cnt m [E] = stepSum (fun u v : Bool ⊕ (Fin K × G.V) => if (pos u ≤ m ∧ ¬ pos v ≤ m) ∨
      (pos v ≤ m ∧ ¬ pos u ≤ m) then 1 else 0) E := by
    intro m; unfold cnt; rw [esum_cons, esum_nil, add_zero]; rfl
  have s1 := side_const (fun u : Bool ⊕ (Fin K × G.V) => pos u ≤ l) E _ hc (by rw [← e]; exact h0)
  have s2 := side_const (fun u : Bool ⊕ (Fin K × G.V) => pos u ≤ j + 1) E _ hc (by rw [← e]; exact h2)
  refine h1 ?_
  rw [e]
  refine (stepSum_congr (g := fun _ _ => 0) E (fun u v hs => ite_eq_right ?_)).trans (stepSum_zero (M := ℕ) E)
  have m1 : u ∈ E := hs.subset (by simp)
  have m2 : v ∈ E := hs.subset (by simp)
  have a1 := s1 u m1
  have a2 := s1 v m2
  have a3 := s2 u m1
  have a4 := s2 v m2
  have q0 : pos (Sum.inl false : Bool ⊕ (Fin K × G.V)) = 0 := rfl
  have q1 : pos (Sum.inl true : Bool ⊕ (Fin K × G.V)) = K + 1 := rfl
  cases c
  · rw [q0] at a1 a2 a3 a4; omega
  · rw [q1] at a1 a2 a3 a4; omega

/-- The walk turns at one component at most. -/
theorem ports_turn_unique (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) {i j : ℕ} (hj : j < K) (hij : i < j)
    (hi : PortsTurn i Es) (h : PortsTurn j Es) : False := by
  obtain ⟨⟨E, hE, h1, h2⟩, -⟩ := h
  have v := ports_valid_one hV hE
  rcases hi.2 E hE with h | h
  · exact ports_order v hj h1 h2 (by omega) h
  · exact ports_order v hj h1 h2 (by omega) h

/-! ## What a walk has seen, and how many components have paid -/

/-- **The gap**: a beginning of the walk that did not see the cuts `l₁ ≤ l₂` stays outside of them. -/
theorem ports_gap {l₁ l₂ : ℕ} (h12 : l₁ ≤ l₂) (hK : l₂ ≤ K) : ∀ g : List (Bool ⊕ (Fin K × G.V)),
    g.IsChain (Flat G.Adj G.port) → (∀ x, g.head? = some x → pos x ≤ l₁ ∨ l₂ < pos x) →
      (∀ u ∈ g, ¬ atCut G.port l₁ u) → (∀ u ∈ g, ¬ atCut G.port l₂ u) → ∀ u ∈ g, pos u ≤ l₁ ∨ l₂ < pos u
  | [], _, _, _, _ => by simp
  | [x], _, h, _, _ => by
    intro u hu
    obtain rfl : u = x := by simpa using hu
    exact h u rfl
  | x :: y :: g, hc, h, n1, n2 => by
    obtain ⟨c1, c2⟩ := List.isChain_cons_cons.1 hc
    have hx := h x rfl
    have m1 := n1 x (by simp)
    have m2 := n2 x (by simp)
    have hy : pos y ≤ l₁ ∨ l₂ < pos y := by
      rcases c1 with c1 | ⟨b, b', rfl, rfl⟩
      · by_cases he : pos x = pos y
        · rw [← he]; exact hx
        · have hp := (c1.port_of_ne he).1
          have h3 := c1.pos
          have m1 : ¬ (pos x = l₁ ∨ pos x = l₁ + 1) := fun h => m1 ⟨hp, h⟩
          have m2 : ¬ (pos x = l₂ ∨ pos x = l₂ + 1) := fun h => m2 ⟨hp, h⟩
          omega
      · cases b' <;> simp only [pos] <;> omega
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hx
    · exact ports_gap h12 hK (y :: g) c2 (fun z hz => by
        obtain rfl : y = z := by simpa using hz
        exact hy) (fun u hu => n1 u (List.mem_cons_of_mem _ hu)) (fun u hu => n2 u (List.mem_cons_of_mem _ hu)) u hu

/-- **What a beginning of the walk has seen**: all cuts but those from `l₁` to `l₂`, and no component between these. -/
theorem ports_seen {g : List (Bool ⊕ (Fin K × G.V))} (hg : g.IsChain (Flat G.Adj G.port))
    (hh : ∀ x, g.head? = some x → ∃ b, x = Sum.inl b) : ∃ l₁ l₂, l₁ ≤ l₂ ∧ l₂ ≤ K ∧
      (∀ l ≤ K, l < l₁ ∨ l₂ < l → ∃ u ∈ g, atCut G.port l u) ∧
      ∀ j, l₁ ≤ j → j < l₂ → ∀ u ∈ g, ¬ Touch G.port j u := by
  classical
  let U := (Finset.range (K + 1)).filter (fun l => ∀ u ∈ g, ¬ atCut G.port l u)
  have mU : ∀ l ≤ K, l ∉ U → ∃ u ∈ g, atCut G.port l u := by
    intro l hl h
    by_contra hn
    push Not at hn
    exact h (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hn⟩)
  rcases U.eq_empty_or_nonempty with h | h
  · exact ⟨0, 0, le_rfl, Nat.zero_le _, fun l hl _ => mU l hl (by rw [h]; simp), fun j _ hj => absurd hj (by omega)⟩
  · obtain ⟨a1, a2⟩ := Finset.mem_filter.1 (U.min'_mem h)
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 (U.max'_mem h)
    have b1 := Finset.mem_range.1 b1
    have h12 := U.min'_le _ (U.max'_mem h)
    refine ⟨U.min' h, U.max' h, h12, by omega, fun l hl hd => mU l hl (fun hm => ?_), fun j j1 j2 u hu ht => ?_⟩
    · have := U.min'_le _ hm
      have := U.le_max' _ hm
      omega
    · have k := ports_gap h12 (by omega) g hg (fun x hx => by
        obtain ⟨b, rfl⟩ := hh x hx
        cases b <;> simp only [pos] <;> omega) a2 b2 u hu
      have n1 := a2 u hu
      have n2 := b2 u hu
      obtain ⟨hp, hq⟩ : isPort G.port u ∧ (pos u = j ∨ pos u = j + 1 ∨ pos u = j + 2) := by
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1, by omega⟩
        · exact ⟨h1, by omega⟩
      have n1 : ¬ (pos u = U.min' h ∨ pos u = U.min' h + 1) := fun h => n1 ⟨hp, h⟩
      have n2 : ¬ (pos u = U.max' h ∨ pos u = U.max' h + 1) := fun h => n2 ⟨hp, h⟩
      omega

open Classical in
/-- Among the components outside of `[l₁, l₂)` a share `s/2` is free. -/
theorem ports_free_share {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {l₁ l₂ : ℕ} (h12 : l₁ ≤ l₂) (hK : l₂ ≤ K) :
    s * ((l₁ + (K - l₂) : ℕ) : ℝ) ≤
      2 * (((Finset.range K).filter (fun j => ShortFree s j ∧ (j < l₁ ∨ l₂ ≤ j))).card : ℝ) + 5 := by
  have k1 := short_free_ge h0 h1 l₁
  have k2 := short_free_le h0 h1 l₂
  have k3 := short_free_ge h0 h1 K
  have e : ∀ S : Finset ℕ, ∑ j ∈ S, shortFr s j = ((S.filter (fun j => ShortFree s j)).card : ℝ) := by
    intro S; unfold shortFr; rw [Finset.sum_boole]
  have hs : (Finset.range l₁).filter (fun j => ShortFree s j) ∪
      ((Finset.range K).filter (fun j => ShortFree s j) \ (Finset.range l₂).filter (fun j => ShortFree s j)) ⊆
        (Finset.range K).filter (fun j => ShortFree s j ∧ (j < l₁ ∨ l₂ ≤ j)) := by
    intro j hj
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, not_and] at hj ⊢
    rcases hj with ⟨a, b⟩ | ⟨⟨a, b⟩, c⟩
    · exact ⟨by omega, b, Or.inl a⟩
    · exact ⟨a, b, Or.inr (by by_contra hn; exact c (by omega) b)⟩
  have hd : Disjoint ((Finset.range l₁).filter (fun j => ShortFree s j))
      ((Finset.range K).filter (fun j => ShortFree s j) \ (Finset.range l₂).filter (fun j => ShortFree s j)) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, not_and] at hj hj'
    exact hj'.2 (by omega) hj.2
  have c1 := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd] at c1
  have c2 := Finset.le_card_sdiff ((Finset.range l₂).filter (fun j => ShortFree s j))
    ((Finset.range K).filter (fun j => ShortFree s j))
  rw [e] at k1 k2 k3
  have c3 : (((Finset.range l₁).filter (fun j => ShortFree s j)).card : ℝ) +
      ((Finset.range K).filter (fun j => ShortFree s j)).card ≤
        ((Finset.range K).filter (fun j => ShortFree s j ∧ (j < l₁ ∨ l₂ ≤ j))).card +
          ((Finset.range l₂).filter (fun j => ShortFree s j)).card := by
    exact_mod_cast (by omega)
  push_cast [Nat.cast_sub hK]
  nlinarith

/-- **How many components have paid**: the fixed components, and those that have paid `s ω` inside or on a dear link when the
last component was decided that is neither free nor fixed, are all but a share `s/2` and `20` more. -/
theorem ports_payers {s : ℝ} (h0 : 0 ≤ σ) (hs0 : 0 ≤ s) (h1 : s ≤ 1) (hs : a + σ * ω = b + s * ω) (hω : 0 < ω) (hK : 0 < K)
    (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) : ∃ M : Finset ℕ, M ⊆ Finset.range K ∧
      (∀ j ∈ M, ShortFixed G s j Es.flatten ∨ ∃ l, (l = j ∨ l = j + 1) ∧
        b + s * ω ≤ inside G Es j + σ * ω * shortDear G s l Es) ∧
      K * (1 - s / 2) - 20 ≤ (M.card : ℝ) := by
  classical
  let F := (Finset.range K).filter (fun j => ShortFixed G s j Es.flatten)
  let N := (Finset.range K).filter (fun j => ¬ ShortFree s j ∧ ¬ ShortFixed G s j Es.flatten)
  let R := (Finset.range K).filter (fun j => ShortFree s j)
  have hR : (R.card : ℝ) ≤ s * (K + 1) / 2 := by
    have k := short_free_le hs0 h1 K
    have : ∑ j ∈ Finset.range K, shortFr s j = (R.card : ℝ) := by unfold shortFr; rw [Finset.sum_boole]
    rw [this] at k; linarith
  have hall : K ≤ F.card + N.card + R.card := by
    have : Finset.range K ⊆ F ∪ N ∪ R := by
      intro j hj
      by_cases f : ShortFree s j
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hj, f⟩)
      · refine Finset.mem_union_left _ ?_
        by_cases f' : ShortFixed G s j Es.flatten
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj, f'⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hj, f, f'⟩)
    have := (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rwa [Finset.card_range] at this
  have hall : (K : ℝ) ≤ F.card + N.card + R.card := by exact_mod_cast hall
  rcases N.eq_empty_or_nonempty with hN | hN
  · refine ⟨F, Finset.filter_subset _ _, fun j hj => Or.inl (Finset.mem_filter.1 hj).2, ?_⟩
    rw [hN, Finset.card_empty, Nat.cast_zero] at hall
    linarith
  -- the last decision on a component that is neither free nor fixed
  have hdec : ∀ j ∈ N, ∃ g v, Decided G.port j Es.flatten g v := fun j hj =>
    decided_exists ⟨Sum.inr (⟨j, Finset.mem_range.1 (Finset.mem_filter.1 hj).1⟩, G.port false), hC _,
      Or.inl ⟨⟨false, rfl⟩, Or.inr rfl⟩⟩
  choose! gg vv hd using hdec
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image N (fun j => (gg j).length) hN
  obtain ⟨d1, d2, d3⟩ := hd m hm
  obtain ⟨g, hgdef⟩ : ∃ g, g = gg m := ⟨_, rfl⟩
  have hun : (2 - s) * ((unpaid G g).card : ℝ) < s * ((shortSeen s G.port g).card : ℝ) + 5 := by
    by_contra h
    obtain ⟨n1, n2, n3⟩ := Finset.mem_filter.1 hm
    rw [hgdef] at h
    exact n3 ⟨n2, Finset.mem_range.1 n1, _, _, ⟨d1, d2, d3⟩, not_lt.1 h⟩
  have hNs : N ⊆ (N ∩ shortSeen s G.port g) ∪ {pos (vv m), pos (vv m) - 1, pos (vv m) - 2} := by
    intro j hj
    obtain ⟨e1, e2, e3⟩ := hd j hj
    obtain ⟨o2, o1, -⟩ := Finset.mem_filter.1 hj
    have hlen := hmax j hj
    rcases Nat.lt_or_ge (gg j).length (gg m).length with hlt | hge
    · refine Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hj, Finset.mem_filter.2 ⟨o2, o1, vv j, ?_, e3⟩⟩)
      have := List.prefix_of_prefix_length_le e1 ((List.prefix_append _ _).trans d1) (by simp; omega)
      rw [hgdef]
      exact this.subset (by simp)
    · have h5 : gg j ++ [vv j] = gg m ++ [vv m] :=
        (List.prefix_of_prefix_length_le e1 d1 (by simp; omega)).eq_of_length (by simp; omega)
      have h6 : vv j = vv m := by simpa using (List.append_inj' h5 rfl).2
      rw [h6] at e3
      refine Finset.mem_union_right _ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases e3 with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hNc : N.card ≤ (N ∩ shortSeen s G.port g).card + 3 :=
    (Finset.card_le_card hNs).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_three _))
  have hg : g <+: Es.flatten := by rw [hgdef]; exact (List.prefix_append _ _).trans d1
  have hgc := (flat_chain hV).prefix hg
  obtain ⟨r, hr⟩ := id hg
  have hhead : ∀ x, g.head? = some x → ∃ c, x = Sum.inl c := by
    intro x hx
    have hx' : Es.flatten.head? = some x := by
      rw [← hr]
      cases g with
      | nil => simp at hx
      | cons y g => simpa using hx
    cases hE : Es with
    | nil => rw [hE] at hx'; simp at hx'
    | cons E Fs =>
      obtain ⟨n0, -, ⟨c, hc⟩, -⟩ := hV E (by rw [hE]; simp)
      rw [hE, List.flatten_cons, List.head?_append_of_ne_nil _ n0, hc] at hx'
      exact ⟨c, (Option.some.inj hx').symm⟩
  obtain ⟨l₁, l₂, h12, h2K, c1, c2⟩ := ports_seen hgc hhead
  -- the components of which a link was seen
  have hT : ∀ j < K, (∃ u ∈ g, Touch G.port j u) ↔ (j < l₁ ∨ l₂ ≤ j) := by
    intro j hj
    constructor
    · rintro ⟨u, hu, ht⟩
      by_contra hn
      exact c2 j (by omega) (by omega) u hu ht
    · rintro (h | h)
      · obtain ⟨u, hu, ht⟩ := c1 j (by omega) (Or.inl h)
        exact ⟨u, hu, Or.inl ht⟩
      · obtain ⟨u, hu, ht⟩ := c1 (j + 1) (by omega) (Or.inr (by omega))
        exact ⟨u, hu, Or.inr ht⟩
  let T := (Finset.range K).filter (fun j => j < l₁ ∨ l₂ ≤ j)
  let Rf := (Finset.range K).filter (fun j => ShortFree s j ∧ (j < l₁ ∨ l₂ ≤ j))
  have hTc : T.card ≤ l₁ + (K - l₂) := by
    have : T ⊆ Finset.range l₁ ∪ Finset.Ico l₂ K := by
      intro j hj
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hj
      have h3 := Finset.mem_range.1 h3
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_range, Nat.card_Ico]
  have hshare := ports_free_share (s := s) hs0 h1 h12 h2K
  have hsplit : (shortSeen s G.port g).card + Rf.card ≤ T.card := by
    rw [← Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]
      intro j hj hj'
      exact (Finset.mem_filter.1 hj).2.1 (Finset.mem_filter.1 hj').2.1)]
    refine Finset.card_le_card (fun j hj => ?_)
    rcases Finset.mem_union.1 hj with h | h
    · obtain ⟨h3, -, h4⟩ := Finset.mem_filter.1 h
      exact Finset.mem_filter.2 ⟨h3, (hT j (Finset.mem_range.1 h3)).1 h4⟩
    · obtain ⟨h3, -, h4⟩ := Finset.mem_filter.1 h
      exact Finset.mem_filter.2 ⟨h3, h4⟩
  -- the cuts that a component owns
  obtain ⟨J, E', hJE⟩ := owner_maps G.port g
  let O := (Finset.Ico 1 K).filter (fun l => l < l₁ ∨ l₂ < l)
  have hO : ∀ l ∈ O, Owns G.port g l (J l) (E' l) := by
    intro l hl
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hl
    obtain ⟨h5, h6⟩ := Finset.mem_Ico.1 h3
    obtain ⟨u, hu, ht⟩ := c1 l (by omega) h4
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (fun h => (owner_none (port := G.port)).1 h u hu ht)
    have h7 := (owner_some hw).2.2
    obtain ⟨e, he⟩ := owns_of (j := pos w - 1) hw (by omega) (by omega)
    rw [(hJE l _ e he).1, (hJE l _ e he).2]; exact he
  have hinj : Set.InjOn J O := by
    intro l hl l' hl' h
    have k3 := (hO l hl).append r
    have k4 := (hO l' hl').append r
    rw [hr] at k3 k4
    rw [h] at k3
    exact owns_inj hV k3 k4
  have hOc : l₁ + (K - l₂) ≤ O.card + 2 := by
    have : Finset.range l₁ ∪ Finset.Ioc l₂ K ⊆ O ∪ {0, K} := by
      intro l hl
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc] at hl
      by_cases h3 : l = 0 ∨ l = K
      · exact Finset.mem_union_right _ (by simpa using h3)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 (by omega), by omega⟩)
    have h4 := (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_le_two _))
    rw [Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]
      intro l hl hl'
      have := Finset.mem_range.1 hl
      have := Finset.mem_Ioc.1 hl'
      omega), Finset.card_range, Nat.card_Ioc] at h4
    exact h4
  let O' := O.image J
  have hO' : O'.card = O.card := Finset.card_image_of_injOn hinj
  have hO'T : O' ⊆ T := by
    intro j hj
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨w, h3, h4, h5, h6⟩ := hO l hl
    obtain ⟨h7, h8⟩ := owner_some h3
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 h5, (hT _ h5).1 ⟨w, h7, ?_⟩⟩
    rcases h6 with ⟨h, -⟩ | ⟨h, -⟩
    · left; rw [← h]; exact h8
    · right; rw [← h]; exact h8
  let P := ((O.filter (fun l => l ∉ unpaid G g)).image J).filter (fun j => ¬ ShortFixed G s j Es.flatten)
  -- every component seen that is not fixed has paid, or is unpaid, or owns no cut
  have hcov : Rf ∪ (N ∩ shortSeen s G.port g) ⊆ P ∪ (unpaid G g).image J ∪ (T \ O') := by
    intro j hj
    obtain ⟨h3, h4⟩ : j ∈ T ∧ ¬ ShortFixed G s j Es.flatten := by
      rcases Finset.mem_union.1 hj with h | h
      · obtain ⟨h5, h6, h7⟩ := Finset.mem_filter.1 h
        exact ⟨Finset.mem_filter.2 ⟨h5, h7⟩, fun h => h.1 h6⟩
      · obtain ⟨h5, h6⟩ := Finset.mem_inter.1 h
        obtain ⟨h7, -, h8⟩ := Finset.mem_filter.1 h6
        exact ⟨Finset.mem_filter.2 ⟨h7, (hT j (Finset.mem_range.1 h7)).1 h8⟩, (Finset.mem_filter.1 h5).2.2⟩
    by_cases h5 : j ∈ O'
    · refine Finset.mem_union_left _ ?_
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h5
      by_cases h6 : l ∈ unpaid G g
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h6)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2
          ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hl, h6⟩), h4⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨h3, h5⟩)
  have hcard : Rf.card + (N ∩ shortSeen s G.port g).card ≤ P.card + (unpaid G g).card + 2 := by
    have k1 := Finset.card_le_card hcov
    rw [Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]
      intro j hj hj'
      exact (Finset.mem_filter.1 (Finset.mem_inter.1 hj').1).2.1 (Finset.mem_filter.1 hj).2.1)] at k1
    have k2 := Finset.card_union_le (P ∪ (unpaid G g).image J) (T \ O')
    have k3 := Finset.card_union_le P ((unpaid G g).image J)
    have k4 := Finset.card_image_le (s := unpaid G g) (f := J)
    have k5 := Finset.card_sdiff_of_subset hO'T
    omega
  have hFP : Disjoint F P := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    exact (Finset.mem_filter.1 hj').2 (Finset.mem_filter.1 hj).2
  refine ⟨F ∪ P, ?_, fun j hj => ?_, ?_⟩
  · refine Finset.union_subset (Finset.filter_subset _ _) (fun j hj => ?_)
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hj).1
    exact Finset.mem_range.2 (hO l (Finset.mem_filter.1 hl).1).choose_spec.2.2.1
  · rcases Finset.mem_union.1 hj with h | h
    · exact Or.inl (Finset.mem_filter.1 h).2
    · right
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h3
      obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hl
      have ho := hO l h5
      have hlK : l ≤ K := by have := Finset.mem_Ico.1 (Finset.mem_filter.1 h5).1; omega
      have hp := short_paid ho hlK h6
      obtain ⟨w, k1, -, -, k0⟩ := id ho
      have k2 := pay_mono h0 hω (r := r) (j := J l) hgc k1
      rw [hr, pay_flat hK hV] at k2
      have k3 := ho.append r
      rw [hr] at k3
      have k4 : (EstimatesExit.dear G.port l Es : ℝ) ≤ shortDear G s l Es := by exact_mod_cast short_dear_le hK hV k3 h4
      have := mul_le_mul_of_nonneg_left k4 (by positivity : 0 ≤ σ * ω)
      exact ⟨l, by omega, by linarith⟩
  · rw [Finset.card_union_of_disjoint hFP]
    have r1 : (Rf.card : ℝ) + (N ∩ shortSeen s G.port g).card ≤ P.card + (unpaid G g).card + 2 := by exact_mod_cast hcard
    have r2 : (N.card : ℝ) ≤ (N ∩ shortSeen s G.port g).card + 3 := by exact_mod_cast hNc
    have r3 : ((shortSeen s G.port g).card : ℝ) + Rf.card ≤ ((l₁ + (K - l₂) : ℕ) : ℝ) := by
      exact_mod_cast hsplit.trans hTc
    have r4 : s * ((l₁ + (K - l₂) : ℕ) : ℝ) ≤ 2 * (Rf.card : ℝ) + 5 := hshare
    have r5 := mul_le_mul_of_nonneg_left r3 hs0
    have r6 : (2 - s) * ((unpaid G g).card : ℝ) < (2 - s) * (Rf.card + 10) := by nlinarith
    have r7 := lt_of_mul_lt_mul_left r6 (by linarith)
    push_cast
    linarith

/-! ## The price of an even family -/

/-- **A fixed component pays**: inside, on a dear link, by a cut that is crossed four times; or a cut next to it is never
crossed, or the walk turns there. -/
theorem ports_fixed_pays {s : ℝ} (hP : PortsPair G b (s * ω)) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es)
    (hC : ∀ v, v ∈ Es.flatten) (hev : ∀ l ≤ K, cnt l Es % 2 = 0) {j : ℕ} (hF : ShortFixed G s j Es.flatten) :
    b + s * ω ≤ inside G Es j ∨ (∃ l, (l = j ∨ l = j + 1) ∧ (1 ≤ shortDear G s l Es ∨ 4 ≤ cnt l Es ∨ cnt l Es = 0)) ∨
      PortsTurn j Es := by
  have hj := hF.2.1
  by_cases h : ∃ l, (l = j ∨ l = j + 1) ∧ (1 ≤ shortDear G s l Es ∨ 4 ≤ cnt l Es ∨ cnt l Es = 0)
  · exact Or.inr (Or.inl h)
  push Not at h
  obtain ⟨a1, a2, a3⟩ := h j (Or.inl rfl)
  obtain ⟨b1, b2, b3⟩ := h (j + 1) (Or.inr rfl)
  have e1 := hev j (by omega)
  have e2 := hev (j + 1) (by omega)
  have hD : ∀ E ∈ Es, PortsDoors G j hj E := by
    intro E hE
    have hs : ∀ {u v}, Step E u v → Step Es.flatten u v := fun hs => by
      obtain ⟨A, B, e⟩ := List.append_of_mem hE
      exact List.IsInfix.trans hs ⟨A.flatten, B.flatten, by rw [e]; simp⟩
    refine ⟨fun u v hs' h1 h2 => ?_, fun u v hs' h1 h2 => ?_⟩
    · by_contra hn
      have := tally_pos (P := fun u v => ¬ ShortCheap G s j Es.flatten u v) (hs hs') h1 h2
        (fun h => hn ((h.2 j hj hF).1 rfl))
      unfold shortDear at a1; omega
    · by_contra hn
      have := tally_pos (P := fun u v => ¬ ShortCheap G s (j + 1) Es.flatten u v) (hs hs') h1 h2
        (fun h => hn ((h.2 j hj hF).2 rfl))
      unfold shortDear at b1; omega
  rcases ports_two hj Es hV hD (by omega) (by omega) with h | h | h
  · exact Or.inl (hP _ (subs_valid hV j) (subs_cover hC hj) (Or.inl h))
  · exact Or.inl (hP _ (subs_valid hV j) (subs_cover hC hj) (Or.inr h))
  · exact Or.inr (Or.inr h)

/-- **The full return price for every even family.**  If a round trip and a double pass through a component pay `s ω`, then
every covering set of excursions that crosses the cut `0` an even number of times pays `r (1 - s/2) ω` per component above the two
links per cut, for `r ≤ s` and `2 r ≤ σ`.  The excursions need not form a round trip. -/
theorem ports_full {s r : ℝ} (hF : WideFloor G b) (hs0 : 0 ≤ s) (h1 : s ≤ 1) (hr0 : 0 ≤ r) (hrs : r ≤ s) (hrσ : 2 * r ≤ σ)
    (hs : a + σ * ω = b + s * ω) (hω : 0 < ω) (hP : PortsPair G b (s * ω)) (hK : 0 < K)
    (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (hC : ∀ v, v ∈ Es.flatten) (he : cnt 0 Es % 2 = 0) :
    K * (b + (1 + s) * ω) + (K * (1 - s + r * (1 - s / 2)) - 25) * ω ≤ esum (shortW G s Es.flatten) Es := by
  classical
  have h0 : 0 ≤ σ := by linarith
  have hr1 : r ≤ 1 := hrs.trans h1
  obtain ⟨n, hn⟩ := cnt_parity hV
  have hev : ∀ l ≤ K, cnt l Es % 2 = 0 := fun l hl => by rw [hn l hl, ← hn 0 (Nat.zero_le _), he]
  obtain ⟨M, hM, hpay, hcard⟩ := ports_payers h0 hs0 h1 hs hω hK hV hC
  -- the exceptions: three components at most
  let Z := (Finset.range (K + 1)).filter (fun l => cnt l Es = 0)
  have hZ : Z.card ≤ 1 := by
    refine Finset.card_le_one.2 (fun l hl l' hl' => ?_)
    obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hl
    obtain ⟨y1, y2⟩ := Finset.mem_filter.1 hl'
    have x1 := Finset.mem_range.1 x1
    have y1 := Finset.mem_range.1 y1
    rcases Nat.lt_trichotomy l l' with h | h | h
    · exact (cnt_zero hV hC (G.port false) (by omega) h x2 y2).elim
    · exact h
    · exact (cnt_zero hV hC (G.port false) (by omega) h y2 x2).elim
  let Q := (Finset.range K).filter (fun j => PortsTurn j Es)
  have hQ : Q.card ≤ 1 := by
    refine Finset.card_le_one.2 (fun i hi j hj => ?_)
    obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hi
    obtain ⟨y1, y2⟩ := Finset.mem_filter.1 hj
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact (ports_turn_unique hV (Finset.mem_range.1 y1) h x2 y2).elim
    · exact h
    · exact (ports_turn_unique hV (Finset.mem_range.1 x1) h y2 x2).elim
  let X := Q ∪ (Z ∪ Z.image (fun l => l - 1))
  have hX : X.card ≤ 3 := by
    have k1 := Finset.card_union_le Q (Z ∪ Z.image (fun l => l - 1))
    have k2 := Finset.card_union_le Z (Z.image (fun l => l - 1))
    have k3 := Finset.card_image_le (s := Z) (f := fun l => l - 1)
    show (Q ∪ (Z ∪ Z.image (fun l => l - 1))).card ≤ 3
    omega
  let d : ℕ → ℝ := fun l => shortDear G s l Es + if 4 ≤ cnt l Es then 1 else 0
  have hd0 : ∀ l, 0 ≤ d l := fun l => by
    show (0 : ℝ) ≤ shortDear G s l Es + if 4 ≤ cnt l Es then 1 else 0
    split_ifs <;> positivity
  have hrω : 0 ≤ r * ω := by positivity
  have hrsω : r * ω ≤ s * ω := mul_le_mul_of_nonneg_right hrs hω.le
  have hA : ∀ j < K, 0 ≤ inside G Es j - b := fun j hj => sub_nonneg.2 (wide_inside hF hV hC hj)
  have hdear : ∀ l, 1 ≤ shortDear G s l Es ∨ 4 ≤ cnt l Es → 1 ≤ d l := by
    intro l h
    show (1 : ℝ) ≤ shortDear G s l Es + if 4 ≤ cnt l Es then 1 else 0
    rcases h with h | h
    · have : (1 : ℝ) ≤ shortDear G s l Es := by exact_mod_cast h
      split_ifs <;> linarith
    · rw [ite_eq_left h]
      have : (0 : ℝ) ≤ shortDear G s l Es := Nat.cast_nonneg _
      linarith
  have hone : ∀ j < K, ∀ l, (l = j ∨ l = j + 1) → 1 ≤ d l →
      r * ω ≤ inside G Es j - b + r * ω * (d j + d (j + 1)) := by
    intro j hj l hl h
    have k1 := hA j hj
    have k2 : 1 ≤ d j + d (j + 1) := by
      have := hd0 j
      have := hd0 (j + 1)
      rcases hl with rfl | rfl <;> linarith
    nlinarith [mul_le_mul_of_nonneg_left k2 hrω]
  have hmain : ∀ j ∈ M \ X, r * ω ≤ inside G Es j - b + r * ω * (d j + d (j + 1)) := by
    intro j hj
    obtain ⟨j1, j2⟩ := Finset.mem_sdiff.1 hj
    have hjK := Finset.mem_range.1 (hM j1)
    have hin : b + s * ω ≤ inside G Es j → r * ω ≤ inside G Es j - b + r * ω * (d j + d (j + 1)) := by
      intro h
      have := mul_nonneg hrω (add_nonneg (hd0 j) (hd0 (j + 1)))
      linarith
    rcases hpay j j1 with f | ⟨l, hl, h⟩
    · rcases ports_fixed_pays hP hV hC hev f with h | ⟨l, hl, h | h | h⟩ | h
      · exact hin h
      · exact hone j hjK l hl (hdear l (Or.inl h))
      · exact hone j hjK l hl (hdear l (Or.inr h))
      · refine absurd (Finset.mem_union_right _ ?_) j2
        have hlZ : l ∈ Z := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩
        rcases hl with rfl | rfl
        · exact Finset.mem_union_left _ hlZ
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hlZ, by simp⟩)
      · exact absurd (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hM j1, h⟩)) j2
    · rcases Nat.eq_zero_or_pos (shortDear G s l Es) with z | z
      · rw [z, Nat.cast_zero, mul_zero, add_zero] at h
        exact hin h
      · exact hone j hjK l hl (hdear l (Or.inl z))
  have s1 : ((M \ X).card : ℝ) * (r * ω) ≤ ∑ j ∈ Finset.range K, (inside G Es j - b + r * ω * (d j + d (j + 1))) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum hmain).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.sdiff_subset.trans hM) (fun j hj _ => ?_))
    exact add_nonneg (hA j (Finset.mem_range.1 hj)) (mul_nonneg hrω (add_nonneg (hd0 j) (hd0 (j + 1))))
  have s2 : ∑ j ∈ Finset.range K, (d j + d (j + 1)) ≤ 2 * ∑ l ∈ Finset.range (K + 1), d l := by
    rw [Finset.sum_add_distrib]
    have := Finset.sum_range_succ d K
    have := Finset.sum_range_succ' d K
    linarith [hd0 K, hd0 0]
  have s3 : 2 * (r * ω) * ∑ l ∈ Finset.range (K + 1), d l ≤
      ∑ l ∈ Finset.range (K + 1), (ω * cnt l Es + σ * ω * shortDear G s l Es) - 2 * ω * K := by
    have k1 : ∑ l ∈ Finset.range (K + 1), (2 * (r * ω) * d l + 2 * ω) ≤
        ∑ l ∈ Finset.range (K + 1), (ω * cnt l Es + σ * ω * shortDear G s l Es + if cnt l Es = 0 then 2 * ω else 0) := by
      refine Finset.sum_le_sum (fun l hl => ?_)
      have e := hev l (by have := Finset.mem_range.1 hl; omega)
      have k2 : 2 * (r * ω) * (shortDear G s l Es : ℝ) ≤ σ * ω * shortDear G s l Es :=
        mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
      show 2 * (r * ω) * ((shortDear G s l Es : ℝ) + if 4 ≤ cnt l Es then 1 else 0) + 2 * ω ≤ _
      by_cases c4 : 4 ≤ cnt l Es
      · rw [ite_eq_left c4, ite_eq_right (by omega)]
        have c4 : (4 : ℝ) ≤ cnt l Es := by exact_mod_cast c4
        nlinarith [mul_le_mul_of_nonneg_left c4 hω.le, mul_le_mul_of_nonneg_right hr1 hω.le]
      · rw [ite_eq_right c4]
        by_cases c0 : cnt l Es = 0
        · rw [ite_eq_left c0, c0, Nat.cast_zero]; linarith
        · rw [ite_eq_right c0]
          have c2 : (2 : ℝ) ≤ cnt l Es := by exact_mod_cast (by omega : 2 ≤ cnt l Es)
          nlinarith [mul_le_mul_of_nonneg_left c2 hω.le]
    have k3 : ∑ l ∈ Finset.range (K + 1), (if cnt l Es = 0 then 2 * ω else 0) ≤ 2 * ω := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have : (Z.card : ℝ) ≤ 1 := by exact_mod_cast hZ
      show (Z.card : ℝ) * (2 * ω) ≤ 2 * ω
      nlinarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_add_distrib (g := fun l => if cnt l Es = 0 then 2 * ω else 0)] at k1
    push_cast at k1
    linarith
  have s4 : (M.card : ℝ) - 3 ≤ (M \ X).card := by
    have k1 := Finset.le_card_sdiff X M
    have : (M.card : ℝ) ≤ (M \ X).card + 3 := by exact_mod_cast (by omega)
    linarith
  have s5 := mul_le_mul_of_nonneg_right (show K * (1 - s / 2) - 23 ≤ ((M \ X).card : ℝ) by linarith) hrω
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at s1
  have s6 := mul_le_mul_of_nonneg_left s2 hrω
  have s7 := mul_le_mul_of_nonneg_right hr1 hω.le
  rw [short_cost hK hV]
  linarith

/-- **The lemma asked for** (hub task #7517): a visit from the new port `c` back to `c`, and later one from the other new port
back to it, which explore the level together, pay the price of a round trip as in `ports_loop`, if `2 s ≤ σ` (only the constant
is `25` instead of `11`). -/
theorem ports_two_sides {s t : ℝ} (hF : WideFloor G b) (hs0 : 0 ≤ s) (h1 : s ≤ 1) (hts : t ≤ s) (hsσ : 2 * s ≤ σ)
    (hs : a + σ * ω = b + s * ω) (hω : 0 < ω) (hP : PortsPair G b (s * ω)) (hK : 0 < K)
    {E F : List (Bool ⊕ (Fin K × G.V))} (hV : Valid (SAdj G.Adj G.port) Sum.inl [E, F]) (hC : ∀ v, v ∈ [E, F].flatten)
    {c : Bool} (hE : E.head? = some (Sum.inl c)) (hE' : E.getLast? = some (Sum.inl c))
    (hF' : F.head? = some (Sum.inl !c)) (hF'' : F.getLast? = some (Sum.inl !c)) :
    K * (b + (1 + s) * ω) + (K * (1 - s + (s + t * (1 - s)) / 2) - 25) * ω ≤ esum (shortW G s [E, F].flatten) [E, F] := by
  have k := ports_full hF hs0 h1 hs0 le_rfl hsσ hs hω hP hK hV hC (by
    rw [ports_cnt_cons 0 E [F]]
    have p1 := ports_parity hE hE' (Nat.zero_le K)
    have p2 := ports_parity hF' hF'' (Nat.zero_le K)
    rw [ite_eq_left rfl] at p1 p2
    omega)
  refine le_trans ?_ k
  have e1 : (s + t * (1 - s)) / 2 ≤ s * (1 - s / 2) := by nlinarith
  have e2 := mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
  have e3 := mul_le_mul_of_nonneg_right e2 hω.le
  linarith

/-- The crossings of a cut are even exactly for the even families. -/
theorem ports_cnt_even {l : ℕ} (hl : l ≤ K) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (h : PortsEvenFamily Es) :
    cnt l Es % 2 = 0 := by
  classical
  have key : ∀ Es : List (List (Bool ⊕ (Fin K × G.V))), Valid (SAdj G.Adj G.port) Sum.inl Es →
      cnt l Es % 2 = (Es.countP (fun E => decide (E.head? ≠ E.getLast?))) % 2 := by
    intro Es
    induction Es with
    | nil => intro _; rfl
    | cons E Es ih =>
      intro hV
      have k1 := ih (ports_valid_tail hV)
      obtain ⟨-, -, ⟨c, hc⟩, c', hc'⟩ := hV E (by simp)
      have k2 := ports_parity hc hc' hl
      rw [ports_cnt_cons l E Es, List.countP_cons, hc, hc']
      by_cases h : c = c'
      · rw [ite_eq_left h] at k2
        subst h
        have : decide ((some (Sum.inl c) : Option (Bool ⊕ (Fin K × G.V))) ≠ some (Sum.inl c)) = false := by simp
        rw [this, ite_eq_right Bool.false_ne_true]
        omega
      · rw [ite_eq_right h] at k2
        have : decide ((some (Sum.inl c) : Option (Bool ⊕ (Fin K × G.V))) ≠ some (Sum.inl c')) = true := by
          simpa using h
        rw [this, ite_eq_left rfl]
        omega
  rw [key Es hV]
  unfold PortsEvenFamily at h
  convert h

/-- A double pass crosses every cut an even number of times. -/
theorem ports_twice_even {l : ℕ} (hl : l ≤ K) (hV : Valid (SAdj G.Adj G.port) Sum.inl Es) (h : PortsTwice Es) :
    cnt l Es % 2 = 0 := by
  obtain ⟨E, F, rfl, e1, e2⟩ := h
  obtain ⟨-, -, ⟨c, hc⟩, c', hc'⟩ := hV E (by simp)
  have p1 := ports_parity hc hc' hl
  have p2 := ports_parity (e1 ▸ hc) (e2 ▸ hc') hl
  rw [ports_cnt_cons l E [F]]
  split_ifs at p1 p2 <;> omega

end visits

/-! ## The debt of components at the full price -/

/-- **Debt at the full price**: as `PortsDebt`, but the return price `L` is also paid by every even family. -/
def PortsEvenDebt (σ S D : ℝ) : Prop :=
  ∃ a p ω : ℝ, ∃ G : Gadget σ a p ω, ∃ b L : ℝ, 0 < L ∧ WideFloor G b ∧ PortsPair G b L ∧ PortsEven G b L ∧
    (1 + S) * p ≤ b + D * L

/-- The same with the price for round trips and double passes only.  This is what one more level needs. -/
def PortsPairDebt (σ S D : ℝ) : Prop :=
  ∃ a p ω : ℝ, ∃ G : Gadget σ a p ω, ∃ b L : ℝ, 0 < L ∧ WideFloor G b ∧ PortsPair G b L ∧ (1 + S) * p ≤ b + D * L

theorem PortsEvenDebt.pair {σ S D : ℝ} (h : PortsEvenDebt σ S D) : PortsPairDebt σ S D := by
  obtain ⟨a, p, ω, G, b, L, hL, hF, hP, -, hd⟩ := h
  exact ⟨a, p, ω, G, b, L, hL, hF, hP, hd⟩

theorem PortsPairDebt.debt {σ S D : ℝ} (h : PortsPairDebt σ S D) : PortsDebt σ S D := by
  obtain ⟨a, p, ω, G, b, L, hL, hF, hP, hd⟩ := h
  exact ⟨a, p, ω, G, b, L, hL, hF, hP.loop, hd⟩

/-- **One level at the full price**: `ports_step` with the gain `r (1 - s/2)`. -/
theorem ports_even_step {σ S D D' s r : ℝ} (hs0 : 0 < s) (h1 : s ≤ 1) (hsσ : s ≤ σ) (hr0 : 0 ≤ r) (hrs : r ≤ s)
    (hrσ : 2 * r ≤ σ) (hgap : 2 * s - 1 < r * (1 - s / 2)) (hD : D * s + (S - s) < D' * (1 - s + r * (1 - s / 2)))
    (h : PortsPairDebt σ S D) : PortsEvenDebt σ S D' := by
  obtain ⟨a, p, w, G₀, b, L, hL, hF, hP, hd⟩ := h
  obtain ⟨g, hg⟩ : ∃ g, g = r * (1 - s / 2) := ⟨_, rfl⟩
  -- a value of `t` for the level itself
  obtain ⟨t, ht0, hts, hst, htg⟩ : ∃ t, 0 ≤ t ∧ t ≤ s ∧ s + t ≤ σ ∧ g ≤ (s + t * (1 - s)) / 2 := by
    rcases le_total (2 * s) σ with h | h
    · exact ⟨s, hs0.le, le_rfl, by linarith, by rw [hg]; nlinarith⟩
    · refine ⟨σ - s, by linarith, by linarith, by linarith, ?_⟩
      rw [hg]
      nlinarith [mul_nonneg (by linarith : 0 ≤ σ - 2 * r) (by linarith : 0 ≤ 1 - s),
        mul_nonneg hs0.le (by linarith : 0 ≤ s - r)]
  obtain ⟨ω, hω'⟩ : ∃ ω, ω = L / s := ⟨_, rfl⟩
  have hω : 0 < ω := by rw [hω']; positivity
  have hLω : L = s * ω := by rw [hω']; field_simp
  have hle : s * ω ≤ σ * ω := mul_le_mul_of_nonneg_right hsσ hω.le
  let G := portsLabel G₀ hF hP.loop (b + s * ω - σ * ω) ω (by linarith) (by linarith)
  have hF' : WideFloor G b := hF
  have hP' : PortsPair G b (s * ω) := fun Es hV hC hE =>
    le_trans (by linarith) (hP Es hV hC hE)
  have hL' : LoopPays G := fun Es hV hC hE => le_trans (by linarith) (hP.loop Es hV hC hE)
  have hs : (b + s * ω - σ * ω) + σ * ω = b + s * ω := by ring
  rw [← hg] at hgap hD
  have hδ : 0 < g - (2 * s - 1) := by linarith
  have hη : 0 < D' * (1 - s + g) - (D * s + (S - s)) := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (max (25 / (g - (2 * s - 1)))
    ((1 + |S| + 25 * |D'|) / (D' * (1 - s + g) - (D * s + (S - s)))))
  have k1 := (le_max_left _ _).trans_lt hK
  have k2 := (le_max_right _ _).trans_lt hK
  have hK0 : (0 : ℝ) < K := (by positivity : (0 : ℝ) < 25 / (g - (2 * s - 1))).trans k1
  rw [div_lt_iff₀ hδ] at k1
  rw [div_lt_iff₀ hη] at k2
  have hKn : 0 < K := by exact_mod_cast hK0
  have hk : K * (2 * s - 1) + 11 ≤ K * ((s + t * (1 - s)) / 2) := by
    have := mul_le_mul_of_nonneg_left htg hK0.le
    linarith
  have hKs : 0 ≤ K * s := by positivity
  have hfull : ∀ Es : List (List (Bool ⊕ (Fin K × G.V))), Valid (SAdj G.Adj G.port) Sum.inl Es →
      (∀ v, v ∈ Es.flatten) → cnt 0 Es % 2 = 0 →
        K * (b + (1 + s) * ω) + (K * (1 - s + g) - 25) * ω ≤ esum (shortW G s Es.flatten) Es :=
    fun Es hV hC he => by rw [hg]; exact ports_full hF' hs0.le h1 hr0 hrs hrσ hs hω hP' hKn hV hC he
  refine ⟨_, _, _, shortGadget hω G hL' hF' hs hs0.le h1 ht0 hts hst hKn hk, K * (b + (1 + s) * ω),
    (K * (1 - s + g) - 25) * ω, mul_pos (by nlinarith) hω,
    fun Es hV hC => short_any hF' (by linarith) hs0.le h1 hs hω hL' hKn hV hC, fun Es hV hC hE => ?_,
    fun Es hV hC hE => hfull Es hV hC (ports_cnt_even (Nat.zero_le _) hV hE), ?_⟩
  · refine hfull Es hV hC ?_
    rcases hE with hl | hl
    · exact loop_even hV hC hl 0
    · exact ports_twice_even (Nat.zero_le _) hV hl
  · have e1 : K * ((1 + S) * p) ≤ K * (b + D * (s * ω)) := by
      rw [← hLω]; exact mul_le_mul_of_nonneg_left hd hK0.le
    have e2 : 1 + S + 25 * D' ≤ K * (D' * (1 - s + g) - (D * s + (S - s))) := by
      have := le_abs_self S
      have := le_abs_self D'
      linarith
    have e3 := mul_le_mul_of_nonneg_right e2 hω.le
    nlinarith

/-- A chain of excursions that all stay at one node stays at the first node. -/
theorem ports_stay {V : Type} : ∀ Es : List (List V), Es.IsChain (fun E F => E.getLast? = F.head?) →
    (∀ E ∈ Es, ∃ x, E = [x]) → ∀ v ∈ Es.flatten, Es.head?.bind List.head? = some v
  | [], _, _, _, hv => by simp at hv
  | E :: Es, hc, h, v, hv => by
    obtain ⟨x, rfl⟩ := h E (by simp)
    rcases List.mem_append.1 (by simpa using hv : v ∈ [x] ++ Es.flatten) with hv | hv
    · obtain rfl : v = x := by simpa using hv
      rfl
    · cases Es with
      | nil => simp at hv
      | cons F Es =>
        obtain ⟨c1, c2⟩ := List.isChain_cons_cons.1 hc
        have k := ports_stay (F :: Es) c2 (fun E hE => h E (List.mem_cons_of_mem _ hE)) v hv
        simp only [List.head?_cons, Option.bind_some] at k ⊢
        rw [← k, ← c1]; rfl

/-- **The single edge**: a round trip and a double pass pay `s`. -/
theorem ports_pair_base {σ S s : ℝ} (hs0 : 0 < s) (h1 : s ≤ 1) (hsσ : s ≤ σ) : PortsPairDebt σ S ((1 + S) / s) := by
  have hone : ∀ x y : Bool, (0 : ℝ) ≤ (fun _ _ => (1 : ℝ)) x y := fun _ _ => zero_le_one
  have key : ∀ Es : List (List Bool), Valid (fun x y => x ≠ y) id Es → (∀ v, v ∈ Es.flatten) →
      (Loop Es ∨ PortsTwice Es) → 0 + s ≤ esum (fun _ _ => (1 : ℝ)) Es := by
    intro Es hV hC h
    by_contra hn
    have hstay : ∀ E ∈ Es, ∃ x, E = [x] := by
      intro E hE
      match E, (hV E hE).1, hE with
      | [x], _, _ => exact ⟨x, rfl⟩
      | x :: y :: l, _, hE =>
        exfalso
        obtain ⟨A, B, rfl⟩ := List.append_of_mem hE
        have k1 := esum_nonneg hone A
        have k2 := esum_nonneg hone B
        have k3 := stepSum_nonneg hone (y :: l)
        rw [esum_append, esum_cons] at hn
        simp only [stepSum] at hn k1 k2 k3
        linarith
    have hc : Es.IsChain (fun E F => E.getLast? = F.head?) := by
      rcases h with h | ⟨E, F, rfl, e1, -⟩
      · exact h.1
      · obtain ⟨x, rfl⟩ := hstay E (by simp)
        exact List.isChain_cons_cons.2 ⟨e1, List.IsChain.singleton _⟩
    have a1 := ports_stay Es hc hstay true (hC true)
    have a2 := ports_stay Es hc hstay false (hC false)
    rw [a1] at a2
    exact absurd a2 (by simp)
  have h0 : ∀ Es : List (List Bool), 0 ≤ esum (fun _ _ => (1 : ℝ)) Es := esum_nonneg hone
  refine ⟨s - σ, 1, 1, {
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
    any := fun Es _ _ => (sub_nonpos.2 hsσ).trans (h0 Es)
    closed := fun E hV hC hE => by
      have := key [E] hV (by simpa using hC) (Or.inl ⟨by simp, by simpa using hE⟩)
      rw [esum_cons, esum_nil, add_zero] at this
      linarith
    tour := fun _ _ _ => ⟨[false, true], rfl, rfl, by simp, by decide, by simp [stepSum]⟩ },
    0, s, hs0, fun Es _ _ => h0 Es, key, ?_⟩
  have : (1 + S) / s * s = 1 + S := by field_simp
  linarith

/-- **The debt at the full price.**  Let `r ≤ s` and `2 r ≤ σ`.  For every `S` there are components with each debt `D` such that
`S - s < D (1 - 2 s + r (1 - s/2))`, whose return price is paid by EVERY even family of excursions. -/
theorem ports_even_debt {σ S D s r : ℝ} (hs0 : 0 < s) (h1 : s ≤ 1) (hsσ : s ≤ σ) (hr0 : 0 ≤ r) (hrs : r ≤ s)
    (hrσ : 2 * r ≤ σ) (hgap : 2 * s - 1 < r * (1 - s / 2)) (hD : S - s < D * (1 - 2 * s + r * (1 - s / 2))) :
    PortsEvenDebt σ S D := by
  obtain ⟨D₁, hD₁, h⟩ := ports_limit (P := PortsPairDebt σ S) (ports_pair_base hs0 h1 hsσ) hs0 h1 hgap
    (fun _ _ hd h => (ports_even_step hs0 h1 hsσ hr0 hrs hrσ hgap hd h).pair) hD
  exact ports_even_step hs0 h1 hsσ hr0 hrs hrσ hgap hD₁ h

/-- For `ϑ ≥ 2` every debt above `(8 S - 4)/3` is reached at the full price: the same limit as in `ports_debt_half`. -/
theorem ports_even_debt_half {σ S D : ℝ} (hσ : 1 ≤ σ) (hD : (8 * S - 4) / 3 < D) : PortsEvenDebt σ S D :=
  ports_even_debt (s := 1 / 2) (r := 1 / 2) (by norm_num) (by norm_num) (by linarith) (by norm_num) le_rfl (by linarith)
    (by norm_num) (by linarith)

end MobilityMatters.Survey.OnlineExploration.EstimatesPorts
