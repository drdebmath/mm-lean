module

public import MobilityMatters.Assemble.GraphAgents.NodeLabelledView
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# CarefulWalk, and the rendezvous schedule on the integer line

Parts L4 and L5 of the proof of [Bourreau2026Optimal] Corollary 1.2 (contract of #6842, approved
24 Dec 2026).  Pages are those of arXiv 2505.04564v2.  The file is about walks on the integers with node
labels; no engine and no model occurs in it.

**CarefulWalk.**  `careful l x` replaces each round of a walk `x` by four rounds, so that two agents
that would cross inside an edge meet on a node instead.

**The schedule.**  `pos κ S χ l` is Algorithm 5 as a walk in the agent's own coordinates (start `0`, first
step to `1`).  An agent on the line has a frame `e` (`IsFrame`: a shift or a reflection); its node is
`linePos κ S χ l e t = e (pos κ S χ (l ∘ e) t)`, `t` rounds after its wake-up.  In global round `t` an agent
woken in round `a` is at `linePos … (t - a)`: before round `a` it stands on its start and can be met
(section 2.2, p.9).

**The interface of Lemma 3.5** is the explicit hypothesis `ColouredRuling κ S χ`.  Nothing here proves
that such `κ`, `S`, `χ` exist; that is #6856.  Every theorem with this hypothesis is conditional on it.
Lemma 3.5 also states a packing property; the schedule does not use it, so it is not asked for.

**A constant of the source is corrected.**  Lemma 4.5 (p.20) states a meeting by `T_{α,L} + 7L`, and its
proof ends with `T_{α,L} + 6L`.  ZWalk(8R) starts in round `T_{α,L} + 5L` and lasts `32R ≤ 2L` rounds, so the
argument gives `T_{α,L} + 7L` if the agent that wakes first has the larger radius
(`met_of_radius_lt` with `a = 0`), and `T_{α,L} + 7L + τ ≤ T_{α,L} + 8L` in the symmetric case.  The theorem
`met_of_radius_ne` therefore says `8L`.  This corrects the proof; it is not claimed that a run needing
more than `7L` exists.  The bound `O(L)`, and Theorem 1.1, are unaffected.

## Sources and status

| Source ([Bourreau2026Optimal]) | Lean name | Status |
|---|---|---|
| Algorithm 1 p.10, `care(A)` | `careful` | DEFINED |
| Theorem 3.1 p.10-11 (`T` rounds become `4T`) | `careful_meets`, `careful_meets_of` | PROVED |
| Proposition 3.2 p.12, (1) and (2) | `swap_meets`, `scan_meets` | PROVED |
| Lemma 3.5 p.14-15 | `ColouredRuling` | HYPOTHESIS (#6856), not proved here |
| Algorithms 4, 5, 6 p.16-17 | `zwalk`, `phasePos`, `searchPos`, `pos` | DEFINED |
| Proposition 4.1 p.18 | `phaseStart_eq`, `pos_phase` | PROVED ((1) holds by definition: the clock of an agent starts at its wake-up) |
| Proposition 4.2 p.19, (1) and (2) | `pos_early`, `pos_sweep` | PROVED |
| Lemma 4.3 p.19 | `met_of_delay`, `met_of_long_delay` | PROVED |
| Lemma 4.4 p.20 | `rad_ge` | PROVED |
| Lemma 4.5 p.20 | `met_of_radius_ne` | PROVED with `8L` in place of `7L` (see above) |
| Lemma 4.6 p.21 | `met_of_same_node` | PROVED |
| Lemma 4.7 p.21 | `met_of_ne_node` | PROVED (CONDITIONAL: `ColouredRuling`) |
| Theorem 1.1 p.3, p.21-22, crossings count | `line_meet_or_cross` | PROVED (CONDITIONAL: `ColouredRuling`) |
| Theorem 1.1, meetings on a node only | `line_rendezvous` | PROVED (CONDITIONAL: `ColouredRuling`) |
| section 2.2 p.9: a move depends only on what the agent has read | `pos_online`, `careful_online` | PROVED (CONDITIONAL: `ColouredRuling`) |
| Corollary 1.2 p.3 (rings), the survey row | none | NOT STATED here (#6858, #6859) |

In `line_rendezvous` the bound holds for every node `u` within distance `D` of a start, hence for the
one with the smallest label, `ℓ_min`.  `log*` is read as `logStar1` (at least 1).
-/

namespace MobilityMatters.Survey.Rendezvous.NodeLabels.LineSchedule

open MobilityMatters.Assemble.GraphAgents.NodeLabelledView

noncomputable section

/-! ## Meeting, crossing, and CarefulWalk -/

/-- In round `t` the two walks are on one node, or they have just exchanged their nodes (a
simultaneous edge-crossing in round `t`). -/
def MeetOrCross {V : Type*} (x y : ℕ → V) (t : ℕ) : Prop :=
  x t = y t ∨ ∃ s, t = s + 1 ∧ x t = y s ∧ y t = x s

/-- Meeting or crossing does not depend on the order of the two walks. -/
theorem MeetOrCross.symm {V : Type*} {x y : ℕ → V} {t : ℕ} (h : MeetOrCross x y t) :
    MeetOrCross y x t := by
  rcases h with h | ⟨s, hs, h1, h2⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨s, hs, h2, h1⟩

/-- **`care(A)`** ([Bourreau2026Optimal] Algorithm 1 p.10 and the paragraph after it): each round
of the walk `x` becomes four rounds.  From `u = x i` to `v = x (i+1)` the walk is at `u, u, v`, then
at `v` if the label of `v` is larger and back at `u` otherwise, and then at `v`.  A stay (`u = v`)
becomes a stay of four rounds. -/
def careful {V : Type*} (l : V → ℕ) (x : ℕ → V) (t : ℕ) : V :=
  if t % 4 ≤ 1 then x (t / 4)
  else if t % 4 = 2 then x (t / 4 + 1)
  else if l (x (t / 4)) < l (x (t / 4 + 1)) then x (t / 4 + 1) else x (t / 4)

section Careful

variable {V : Type*} (l : V → ℕ) (x y : ℕ → V)

/-- In round `4i` the careful walk is where the walk is in round `i`. -/
theorem careful_zero (i : ℕ) : careful l x (4 * i) = x i := by
  unfold careful
  rw [ite_eq_left (by omega), show 4 * i / 4 = i by omega]

/-- In round `4i + 1` the careful walk still waits (line 1 of Algorithm 1). -/
theorem careful_one (i : ℕ) : careful l x (4 * i + 1) = x i := by
  unfold careful
  rw [ite_eq_left (by omega), show (4 * i + 1) / 4 = i by omega]

/-- In round `4i + 2` the careful walk is on the next node (line 2 of Algorithm 1). -/
theorem careful_two (i : ℕ) : careful l x (4 * i + 2) = x (i + 1) := by
  unfold careful
  rw [ite_eq_right (by omega), ite_eq_left (by omega), show (4 * i + 2) / 4 = i by omega]

/-- In round `4i + 3` the careful walk is on the node with the larger label (lines 3-6). -/
theorem careful_three (i : ℕ) : careful l x (4 * i + 3) =
    if l (x i) < l (x (i + 1)) then x (i + 1) else x i := by
  unfold careful
  rw [ite_eq_right (by omega), ite_eq_right (by omega), show (4 * i + 3) / 4 = i by omega]

/-- One meeting or crossing of the walks under the delay `⌈τ/4⌉` gives a meeting of the careful walks
under the delay `τ`, at most four times as late (the case analysis of Theorem 3.1, p.11). -/
theorem careful_meets_of (hl : Function.Injective l) (τ t : ℕ)
    (h : MeetOrCross x (fun t => y (t - (τ + 3) / 4)) t) :
    ∃ s ≤ 4 * t, careful l x s = careful l y (s - τ) := by
  obtain ⟨q, hq⟩ : ∃ q, q = (τ + 3) / 4 := ⟨_, rfl⟩
  rw [← hq] at h
  have y0 : careful l y 0 = y 0 := careful_zero l y 0
  rcases h with h | ⟨n, rfl, h1, h2⟩
  · simp only at h
    by_cases htq : t < q
    · refine ⟨4 * t, le_rfl, ?_⟩
      rw [careful_zero, show 4 * t - τ = 0 by omega, y0, h, show t - q = 0 by omega]
    · obtain ⟨i, hi⟩ : ∃ i, i = t - q := ⟨_, rfl⟩
      rw [← hi] at h
      obtain h0 | h0 | h0 | h0 : 4 * q = τ ∨ 4 * q = τ + 1 ∨ 4 * q = τ + 2 ∨ 4 * q = τ + 3 := by omega
      · exact ⟨4 * t, le_rfl, by rw [careful_zero, show 4 * t - τ = 4 * i by omega, careful_zero, h]⟩
      · exact ⟨4 * t, le_rfl, by
          rw [careful_zero, show 4 * t - τ = 4 * i + 1 by omega, careful_one, h]⟩
      · obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
        exact ⟨4 * m + 2, by omega, by
          rw [careful_two, show 4 * m + 2 - τ = 4 * i by omega, careful_zero, h]⟩
      · obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
        exact ⟨4 * m + 2, by omega, by
          rw [careful_two, show 4 * m + 2 - τ = 4 * i + 1 by omega, careful_one, h]⟩
  · simp only at h1 h2
    by_cases hnq : n < q
    · refine ⟨4 * n, by omega, ?_⟩
      rw [careful_zero, show 4 * n - τ = 0 by omega, y0, ← h2, show n + 1 - q = 0 by omega]
    · obtain ⟨i, hi⟩ : ∃ i, i = n - q := ⟨_, rfl⟩
      rw [← hi] at h1
      rw [show n + 1 - q = i + 1 by omega] at h2
      have hx3 := careful_three l x n
      have hy3 := careful_three l y i
      have hy4 := careful_zero l y (i + 1)
      rw [h1, ← h2] at hx3
      obtain ⟨r, hr, hr3⟩ : ∃ r, 4 * q = τ + r ∧ r ≤ 3 := ⟨4 * q - τ, by omega, by omega⟩
      rcases lt_trichotomy (l (y i)) (l (y (i + 1))) with hlt | heq | hgt
      · -- `x` goes down, `y` goes up
        rw [ite_eq_right (by omega)] at hx3
        rw [ite_eq_left hlt] at hy3
        obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        · exact ⟨4 * n + 3, by omega, by rw [hx3, show 4 * n + 3 - τ = 4 * i + 3 by omega, hy3]⟩
        · exact ⟨4 * n + 1, by omega, by
            rw [careful_one, show 4 * n + 1 - τ = 4 * i + 2 by omega, careful_two, h2]⟩
        · exact ⟨4 * n, by omega, by
            rw [careful_zero, show 4 * n - τ = 4 * i + 2 by omega, careful_two, h2]⟩
        · exact ⟨4 * n, by omega, by rw [careful_zero, show 4 * n - τ = 4 * i + 3 by omega, hy3, h2]⟩
      · -- both stand still
        have e := hl heq
        refine ⟨4 * n, by omega, ?_⟩
        rw [careful_zero, ← h2]
        rw [← e, ite_self] at hy3
        obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        · rw [show 4 * n - τ = 4 * i by omega, careful_zero, e]
        · rw [show 4 * n - τ = 4 * i + 1 by omega, careful_one, e]
        · rw [show 4 * n - τ = 4 * i + 2 by omega, careful_two]
        · rw [show 4 * n - τ = 4 * i + 3 by omega, hy3, e]
      · -- `x` goes up, `y` goes down
        rw [ite_eq_left hgt] at hx3
        rw [ite_eq_right (by omega)] at hy3
        obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        · exact ⟨4 * n + 3, by omega, by rw [hx3, show 4 * n + 3 - τ = 4 * i + 3 by omega, hy3]⟩
        · exact ⟨4 * n + 2, by omega, by
            rw [careful_two, show 4 * n + 2 - τ = 4 * i + 3 by omega, hy3, h1]⟩
        · exact ⟨4 * n, by omega, by
            rw [careful_zero, show 4 * n - τ = 4 * i + 2 by omega, careful_two, h2]⟩
        · exact ⟨4 * n + 1, by omega, by
            rw [careful_one, show 4 * n + 1 - τ = 4 * (i + 1) by omega, hy4, h2]⟩

/-- **[Bourreau2026Optimal] Theorem 3.1 (p.10-11).**  `x` and `y` are the two walks, each on the own
clock of its agent, `a` and `b` the wake-up rounds; the earlier agent wakes in round `0`, and an agent
that is asleep stands on its start.  If for every delay they meet or cross within `T` rounds, then
for every delay the careful walks meet within `4T` rounds, on a node.  Any node set `V` with
different labels. -/
theorem careful_meets (hl : Function.Injective l) (T : ℕ)
    (h : ∀ a b : ℕ, a = 0 ∨ b = 0 → ∃ t ≤ T, MeetOrCross (fun t => x (t - a)) (fun t => y (t - b)) t)
    (a b : ℕ) (hab : a = 0 ∨ b = 0) :
    ∃ t ≤ 4 * T, careful l x (t - a) = careful l y (t - b) := by
  rcases hab with rfl | rfl
  · obtain ⟨t, ht, hm⟩ := h 0 ((b + 3) / 4) (Or.inl rfl)
    obtain ⟨s, hs, hs'⟩ := careful_meets_of l x y hl b t hm
    exact ⟨s, by omega, hs'⟩
  · obtain ⟨t, ht, hm⟩ := h ((a + 3) / 4) 0 (Or.inr rfl)
    obtain ⟨s, hs, hs'⟩ := careful_meets_of l y x hl a t hm.symm
    exact ⟨s, by omega, hs'.symm⟩

end Careful

/-! ## Walks on the integers that cannot pass each other (Proposition 3.2) -/

/-- The walk moves by at most one node in each round. -/
def UnitStep (P : ℕ → ℤ) : Prop := ∀ t, |P (t + 1) - P t| ≤ 1

/-- A walk that starts after a delay still moves by at most one node in each round. -/
theorem UnitStep.delay {P : ℕ → ℤ} (h : UnitStep P) (a : ℕ) : UnitStep (fun t => P (t - a)) := by
  intro t
  by_cases hta : a ≤ t
  · simpa [show t + 1 - a = t - a + 1 by omega] using h (t - a)
  · simp [show t + 1 - a = 0 by omega, show t - a = 0 by omega]

/-- **Proposition 3.2 (1), p.12**: if `P` is not right of `Q` in round `t0` and not left of it `n`
rounds later, the walks meet or cross in between. -/
theorem swap_meets {P Q : ℕ → ℤ} (hP : UnitStep P) (hQ : UnitStep Q) (t0 : ℕ) (h0 : P t0 ≤ Q t0) :
    ∀ n, Q (t0 + n) ≤ P (t0 + n) → ∃ t, t0 ≤ t ∧ t ≤ t0 + n ∧ MeetOrCross P Q t := by
  intro n
  induction n with
  | zero => exact fun h => ⟨t0, le_rfl, le_rfl, Or.inl (le_antisymm h0 h)⟩
  | succ n ih =>
    intro h
    by_cases hn : Q (t0 + n) ≤ P (t0 + n)
    · obtain ⟨t, h1, h2, h3⟩ := ih hn
      exact ⟨t, h1, by omega, h3⟩
    · refine ⟨t0 + n + 1, by omega, by omega, ?_⟩
      have p := abs_le.1 (hP (t0 + n))
      have q := abs_le.1 (hQ (t0 + n))
      rw [← add_assoc] at h
      by_cases he : P (t0 + n + 1) = Q (t0 + n + 1)
      · exact Or.inl he
      · exact Or.inr ⟨t0 + n, rfl, by omega, by omega⟩

/-- **Proposition 3.2 (2), p.12**: if `P` visits every node of an interval between the rounds `t0` and
`t1` while `Q` stays inside that interval, the walks meet or cross between these rounds. -/
theorem scan_meets {P Q : ℕ → ℤ} (hP : UnitStep P) (hQ : UnitStep Q) (t0 t1 : ℕ) (c K : ℤ)
    (hK : 0 ≤ K) (hscan : ∀ z, |z - c| ≤ K → ∃ t, t0 ≤ t ∧ t ≤ t1 ∧ P t = z)
    (hstay : ∀ t, t0 ≤ t → t ≤ t1 → |Q t - c| ≤ K) :
    ∃ t, t0 ≤ t ∧ t ≤ t1 ∧ MeetOrCross P Q t := by
  obtain ⟨u, hu0, hu1, hu⟩ := hscan (c - K) (by rw [abs_le]; omega)
  obtain ⟨v, hv0, hv1, hv⟩ := hscan (c + K) (by rw [abs_le]; omega)
  have qu := abs_le.1 (hstay u hu0 hu1)
  have qv := abs_le.1 (hstay v hv0 hv1)
  rcases le_total u v with huv | huv
  · obtain ⟨t, h1, h2, h3⟩ := swap_meets hP hQ u (by omega) (v - u)
      (by rw [show u + (v - u) = v by omega]; omega)
    exact ⟨t, by omega, by omega, h3⟩
  · obtain ⟨t, h1, h2, h3⟩ := swap_meets hQ hP v (by omega) (u - v)
      (by rw [show v + (u - v) = u by omega]; omega)
    exact ⟨t, by omega, by omega, h3.symm⟩

/-! ## The interface of Lemma 3.5 -/

/-- **What the schedule uses of [Bourreau2026Optimal] Lemma 3.5 (p.14-15).**  For a radius `R` and a
labelling `l` of the integer line, `S R l` is the set computed by ES-ColPathRulingSet and `χ R l` its
colouring; `κ` is the constant `κ₃` of Algorithm 5.
`cover`: every node has a member within distance `R - 1`.  `colour_lt`, `colour_ne`: the colours are
among 17, and members within distance `9R - 1` have different colours.  `mem_local`, `colour_local`: the
output of a node `u` (the members within distance `R - 1` and their colours, item 2) is a function of
the labels within distance `κ R log* l(u)` of `u` (item 1), and the same function after a shift or a
reflection `e`.  The packing property is not used by the schedule, so it is not asked for. -/
structure ColouredRuling (κ : ℕ) (S : ℕ → (ℤ → ℕ) → Set ℤ) (χ : ℕ → (ℤ → ℕ) → ℤ → ℕ) : Prop where
  cover : ∀ (R : ℕ) (l : ℤ → ℕ), 0 < R → Function.Injective l →
    ∀ u : ℤ, ∃ s ∈ S R l, |s - u| ≤ (R : ℤ) - 1
  colour_lt : ∀ (R : ℕ) (l : ℤ → ℕ), 0 < R → Function.Injective l → ∀ s ∈ S R l, χ R l s < 17
  colour_ne : ∀ (R : ℕ) (l : ℤ → ℕ), 0 < R → Function.Injective l →
    ∀ s ∈ S R l, ∀ s' ∈ S R l, s ≠ s' → |s - s'| ≤ 9 * (R : ℤ) - 1 → χ R l s ≠ χ R l s'
  mem_local : ∀ (R : ℕ) (l l' : ℤ → ℕ), 0 < R → Function.Injective l → Function.Injective l' →
    ∀ e : ℤ ≃ ℤ, (∀ x y, |e x - e y| = |x - y|) → ∀ u : ℤ,
    (∀ x, |x - u| ≤ ((κ * R * logStar1 (l u) : ℕ) : ℤ) → l' (e x) = l x) →
    ∀ s, |s - u| ≤ (R : ℤ) - 1 → (e s ∈ S R l' ↔ s ∈ S R l)
  colour_local : ∀ (R : ℕ) (l l' : ℤ → ℕ), 0 < R → Function.Injective l → Function.Injective l' →
    ∀ e : ℤ ≃ ℤ, (∀ x y, |e x - e y| = |x - y|) → ∀ u : ℤ,
    (∀ x, |x - u| ≤ ((κ * R * logStar1 (l u) : ℕ) : ℤ) → l' (e x) = l x) →
    ∀ s, |s - u| ≤ (R : ℤ) - 1 → s ∈ S R l → χ R l' (e s) = χ R l s

/-! ## The walk of one phase, for a given radius, node and colour -/

/-- **ZWalk(K)** (Algorithm 4, p.16): `K` steps forward, `2K` back, `K` forward; at the start after
round `4K`.  (The same walk as `RingUpper.exc`, whose file has an import closure of 101 files.) -/
def zwalk (K u : ℕ) : ℤ :=
  if u ≤ K then (u : ℤ) else if u ≤ 3 * K then 2 * (K : ℤ) - u
  else if u ≤ 4 * K then (u : ℤ) - 4 * K else 0

/-- Slot `j` of SearchingWalk is a ZWalk: slot `0` always (line 3), the slots `2i+1`, `2i+2` for
`i < 5` if the bit `i` of the colour is `1` (lines 4-8). -/
def slotOn (c j : ℕ) : Bool := decide (j = 0) || (decide (j ≤ 10) && c.testBit ((j - 1) / 2))

/-- Displacement from the ruling-set node, `w` rounds after the start of line 3 of Algorithm 6:
slots of `32R` rounds, each a ZWalk(8R) or a stay. -/
def slots (R c w : ℕ) : ℤ := if slotOn c (w / (32 * R)) then zwalk (8 * R) (w % (32 * R)) else 0

/-- The node at distance `w` from `0` on the side of `r`. -/
def toward (r : ℤ) (w : ℕ) : ℤ := if 0 ≤ r then (w : ℤ) else -(w : ℤ)

/-- **SearchingWalk(R, L, r, c)** (Algorithm 6, p.17), `24L` rounds: go to `r`, wait until round `L`,
the eleven slots, wait, and go back so as to be at `0` in round `24L`. -/
def searchPos (L R : ℕ) (r : ℤ) (c w : ℕ) : ℤ :=
  if w ≤ r.natAbs then toward r w
  else if w ≤ L then r
  else if w ≤ 24 * L - r.natAbs then r + slots R c (w - L)
  else toward r (24 * L - w)

/-- One iteration of the loop of Algorithm 5 (p.17): ZWalk(L), then SearchingWalk.  `R = 0`, `r = 0`
stands for the source's `R* = ⊥`; the search is then a wait of `24L` rounds (line 11). -/
def phasePos (L R : ℕ) (r : ℤ) (c s : ℕ) : ℤ :=
  if s ≤ 4 * L then zwalk L s else searchPos L R r c (s - 4 * L)

/-- ZWalk starts at displacement `0`. -/
theorem zwalk_zero (K : ℕ) : zwalk K 0 = 0 := by simp [zwalk]

/-- ZWalk(K) stays within distance `K`. -/
theorem zwalk_bound (K u : ℕ) : -(K : ℤ) ≤ zwalk K u ∧ zwalk K u ≤ K := by
  unfold zwalk; split_ifs <;> omega

/-- ZWalk moves by at most one node in each round. -/
theorem zwalk_step (K u : ℕ) : -1 ≤ zwalk K (u + 1) - zwalk K u ∧ zwalk K (u + 1) - zwalk K u ≤ 1 := by
  unfold zwalk; split_ifs <;> omega

/-- ZWalk(K) visits every node within distance `K`, by round `3K`. -/
theorem zwalk_cover (K : ℕ) (z : ℤ) (hz : |z| ≤ K) : ∃ u ≤ 3 * K, zwalk K u = z := by
  rw [abs_le] at hz
  refine ⟨(2 * (K : ℤ) - z).toNat, by omega, ?_⟩
  unfold zwalk; split_ifs <;> omega

/-- Round `u` of slot `j`. -/
theorem slots_eval {R : ℕ} (c j u : ℕ) (hu : u < 32 * R) :
    slots R c (32 * R * j + u) = if slotOn c j then zwalk (8 * R) u else 0 := by
  unfold slots
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, Nat.mul_add_mod, Nat.mod_eq_of_lt hu, add_zero]

/-- With radius `0` all slots are stays. -/
theorem slots_radius_zero (c w : ℕ) : slots 0 c w = 0 := by
  have h := zwalk_bound (8 * 0) (w % (32 * 0))
  unfold slots; split_ifs <;> omega

/-- The slots start on the ruling-set node. -/
theorem slots_zero (R c : ℕ) : slots R c 0 = 0 := by simp [slots, zwalk_zero]

/-- In the slots the agent stays within `8R` of its ruling-set node. -/
theorem slots_bound (R c w : ℕ) : -(8 * R : ℤ) ≤ slots R c w ∧ slots R c w ≤ 8 * R := by
  have h := zwalk_bound (8 * R) (w % (32 * R))
  unfold slots; push_cast at h; split_ifs <;> omega

/-- In the slots the agent moves by at most one node in each round. -/
theorem slots_step (R c w : ℕ) :
    -1 ≤ slots R c (w + 1) - slots R c w ∧ slots R c (w + 1) - slots R c w ≤ 1 := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [slots_radius_zero]
  · have hw := Nat.div_add_mod w (32 * R)
    have hu := Nat.mod_lt w (show 32 * R > 0 by omega)
    generalize w / (32 * R) = j at hw
    generalize w % (32 * R) = u at hw hu
    subst hw
    rw [slots_eval c j u hu]
    by_cases h : u + 1 < 32 * R
    · rw [add_assoc, slots_eval c j (u + 1) h]
      have := zwalk_step (8 * R) u
      split_ifs <;> omega
    · rw [show 32 * R * j + u + 1 = 32 * R * (j + 1) + 0 by rw [Nat.mul_succ]; omega,
        slots_eval c (j + 1) 0 (by omega), zwalk_zero]
      have : zwalk (8 * R) u = -1 := by unfold zwalk; split_ifs <;> omega
      split_ifs <;> omega

/-- After the eleven slots the agent is on the ruling-set node. -/
theorem slots_end (R c w : ℕ) (hw : 352 * R ≤ w) : slots R c w = 0 := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · exact slots_radius_zero c w
  · have h : 11 ≤ w / (32 * R) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have : slotOn c (w / (32 * R)) = false := by simp [slotOn]; omega
    simp [slots, this]

section Phase

variable {L R : ℕ} {r : ℤ} (c : ℕ) (hL : 16 * R ≤ L) (hr : r.natAbs ≤ 2 * R - 1)
include hL hr

omit hL hr in
/-- An iteration starts at the start node. -/
theorem phasePos_start : phasePos L R r c 0 = 0 := by simp [phasePos, zwalk_zero]

/-- An iteration ends at the start node, after `28L` rounds (Proposition 4.1). -/
theorem phasePos_end : phasePos L R r c (28 * L) = 0 := by
  unfold phasePos searchPos toward zwalk
  have := slots_end R c (28 * L - 4 * L - L)
  split_ifs <;> omega

/-- In an iteration the agent moves by at most one node in each round. -/
theorem phasePos_step (s : ℕ) (hs : s < 28 * L) :
    -1 ≤ phasePos L R r c (s + 1) - phasePos L R r c s ∧
      phasePos L R r c (s + 1) - phasePos L R r c s ≤ 1 := by
  have hz := zwalk_step L s
  have he := slots_end R c
  have h0 := slots_zero R c
  unfold phasePos
  by_cases h1 : s + 1 ≤ 4 * L
  · rw [ite_eq_left h1, ite_eq_left (by omega)]; exact hz
  rw [ite_eq_right h1]
  by_cases h2 : s = 4 * L
  · subst h2
    have : zwalk L (4 * L) = 0 := by unfold zwalk; split_ifs <;> omega
    rw [ite_eq_left le_rfl, this, show 4 * L + 1 - 4 * L = 1 by omega]
    have := slots_step R c 0
    unfold searchPos toward
    split_ifs <;> omega
  rw [ite_eq_right (by omega)]
  obtain ⟨w, rfl⟩ : ∃ w, s = 4 * L + w := ⟨s - 4 * L, by omega⟩
  rw [show 4 * L + w + 1 - 4 * L = w + 1 by omega, show 4 * L + w - 4 * L = w by omega]
  unfold searchPos toward
  by_cases h3 : w < L
  · split_ifs <;> omega
  · have a := slots_step R c (w - L)
    have b := he (w - L)
    rw [show w - L + 1 = w + 1 - L by omega] at a
    by_cases h4 : w = L
    · rw [show w - L = 0 by omega] at a
      split_ifs <;> omega
    · split_ifs <;> omega

/-- In the searching phase the agent stays within `(2R - 1) + 8R` of its start. -/
theorem phasePos_search (s : ℕ) (h1 : 4 * L ≤ s) (h2 : s ≤ 28 * L) :
    -(10 * R : ℤ) ≤ phasePos L R r c s ∧ phasePos L R r c s ≤ 10 * R := by
  have a := slots_bound R c (s - 4 * L - L)
  unfold phasePos searchPos toward zwalk
  split_ifs <;> omega

/-- In the iteration with `L` the agent stays within distance `L` of its start. -/
theorem phasePos_bound (s : ℕ) (h2 : s ≤ 28 * L) :
    -(L : ℤ) ≤ phasePos L R r c s ∧ phasePos L R r c s ≤ L := by
  by_cases h1 : 4 * L ≤ s
  · have := phasePos_search c hL hr s h1 h2
    omega
  · have := zwalk_bound L s
    unfold phasePos
    rw [ite_eq_left (by omega)]; exact this

/-- The wait on the ruling-set node (line 2 of Algorithm 6). -/
theorem phasePos_wait (s : ℕ) (h1 : 4 * L + 2 * R ≤ s) (h2 : s ≤ 5 * L) : phasePos L R r c s = r := by
  unfold phasePos searchPos toward zwalk
  split_ifs <;> omega

/-- The slots, seen in the clock of the phase. -/
theorem phasePos_slots (w : ℕ) (h2 : w ≤ 22 * L) : phasePos L R r c (5 * L + w) = r + slots R c w := by
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · obtain rfl : R = 0 := by omega
    obtain rfl : w = 0 := by omega
    simp [phasePos, zwalk_zero, slots_zero]; omega
  have h0 := slots_zero R c
  unfold phasePos searchPos
  rw [ite_eq_right (by omega), show 5 * L + w - 4 * L = L + w by omega, show L + w - L = w by omega]
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · rw [h0]
    unfold toward
    split_ifs <;> omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

end Phase

/-! ## Decisions of the agent, in its own coordinates -/

/-- `u` is a node of `S_R` (line 4 of Algorithm 5): it is within distance `R` of the start, and its
`κ R log* l(u)`-neighbourhood lies in the explored part `[-L, L]`. -/
def Known (κ : ℕ) (l : ℤ → ℕ) (L R : ℕ) (u : ℤ) : Prop :=
  |u| ≤ R ∧ |u| + ((κ * R * logStar1 (l u) : ℕ) : ℤ) ≤ L

/-- `R = 4^j` is allowed on line 5 of Algorithm 5: `R ≤ L/16` and `S_R` is not empty. -/
def Level (κ : ℕ) (l : ℤ → ℕ) (L j : ℕ) : Prop := 16 * 4 ^ j ≤ L ∧ ∃ u, Known κ l L (4 ^ j) u

open Classical in
/-- `R*` (line 6 of Algorithm 5), the largest allowed power of four; `0` for the source's `⊥`. -/
def radius (κ : ℕ) (l : ℤ → ℕ) (L : ℕ) : ℕ :=
  if ∃ j, Level κ l L j then 4 ^ Nat.findGreatest (Level κ l L) L else 0

/-- The members of the ruling set that occur in the output of a node of `S_R` (line 7). -/
def Seen (κ : ℕ) (S : ℕ → (ℤ → ℕ) → Set ℤ) (l : ℤ → ℕ) (L R : ℕ) (s : ℤ) : Prop :=
  s ∈ S R l ∧ ∃ u, Known κ l L R u ∧ |s - u| ≤ (R : ℤ) - 1

/-- `s` is a seen member closest to the start, ties broken by labels (line 8). -/
def Nearest (κ : ℕ) (S : ℕ → (ℤ → ℕ) → Set ℤ) (l : ℤ → ℕ) (L R : ℕ) (s : ℤ) : Prop :=
  Seen κ S l L R s ∧ ∀ s', Seen κ S l L R s' → |s| < |s'| ∨ (|s| = |s'| ∧ l s ≤ l s')

open Classical in
/-- The node `r` of line 8 of Algorithm 5 (`0`, the start, if there is none). -/
def target (κ : ℕ) (S : ℕ → (ℤ → ℕ) → Set ℤ) (l : ℤ → ℕ) (L R : ℕ) : ℤ :=
  if ∃ s, Nearest κ S l L R s then Classical.epsilon (Nearest κ S l L R) else 0

/-- The colour `χ(r)` of line 9 of Algorithm 5. -/
def colour (κ : ℕ) (S : ℕ → (ℤ → ℕ) → Set ℤ) (χ : ℕ → (ℤ → ℕ) → ℤ → ℕ) (l : ℤ → ℕ) (L R : ℕ) : ℕ :=
  if R = 0 then 0 else χ R l (target κ S l L R)

/-- `R*` is `0` or an allowed power of four. -/
theorem radius_cases (κ : ℕ) (l : ℤ → ℕ) (L : ℕ) :
    radius κ l L = 0 ∨ ∃ j, radius κ l L = 4 ^ j ∧ Level κ l L j := by
  classical
  unfold radius
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    have : j ≤ L := by
      have := Nat.lt_pow_self (n := j) (show 1 < 4 by omega)
      have := hj.1
      omega
    exact Or.inr ⟨_, rfl, Nat.findGreatest_spec this hj⟩
  · exact Or.inl rfl

/-- `R* ≤ L/16`. -/
theorem radius_le (κ : ℕ) (l : ℤ → ℕ) (L : ℕ) : 16 * radius κ l L ≤ L := by
  rcases radius_cases κ l L with h | ⟨j, h, hj⟩
  · omega
  · rw [h]; exact hj.1

/-- `R*` is at least every allowed power of four. -/
theorem le_radius {κ : ℕ} {l : ℤ → ℕ} {L j : ℕ} (hj : Level κ l L j) : 4 ^ j ≤ radius κ l L := by
  classical
  have : j ≤ L := by
    have := Nat.lt_pow_self (n := j) (show 1 < 4 by omega)
    have := hj.1
    omega
  unfold radius
  rw [ite_eq_left ⟨j, hj⟩]
  exact Nat.pow_le_pow_right (by omega) (Nat.le_findGreatest this hj)

/-- Different radii differ by a factor of at least four (section 4.4.1, p.20). -/
theorem radius_gap {κ : ℕ} {l l' : ℤ → ℕ} {L : ℕ} (h : radius κ l' L < radius κ l L) :
    4 * radius κ l' L ≤ radius κ l L := by
  rcases radius_cases κ l' L with h' | ⟨j', h', -⟩
  · omega
  rcases radius_cases κ l L with h1 | ⟨j, h1, -⟩
  · omega
  rw [h', h1] at h ⊢
  have : j' + 1 ≤ j := (Nat.pow_lt_pow_iff_right (by omega)).1 h
  calc 4 * 4 ^ j' = 4 ^ (j' + 1) := by ring
    _ ≤ 4 ^ j := Nat.pow_le_pow_right (by omega) this

/-- A seen member of the ruling set is within `2R - 1` of the start (section 4.4, p.19). -/
theorem Seen.bound {κ : ℕ} {S : ℕ → (ℤ → ℕ) → Set ℤ} {l : ℤ → ℕ} {L R : ℕ} {s : ℤ}
    (h : Seen κ S l L R s) : 0 < R ∧ s.natAbs ≤ 2 * R - 1 := by
  obtain ⟨-, u, ⟨h1, -⟩, h2⟩ := h
  rw [abs_le] at h1 h2
  omega

/-- If something is seen, line 8 has a node to choose. -/
theorem exists_nearest {κ : ℕ} {S : ℕ → (ℤ → ℕ) → Set ℤ} {l : ℤ → ℕ} {L R : ℕ}
    (h : ∃ s, Seen κ S l L R s) : ∃ s, Nearest κ S l L R s := by
  classical
  -- first the least distance, then the least label at that distance
  have hd : ∃ d, ∃ s, Seen κ S l L R s ∧ s.natAbs = d := h.imp' Int.natAbs fun s hs => ⟨s, hs, rfl⟩
  have hm : ∃ m, ∃ s, (Seen κ S l L R s ∧ s.natAbs = Nat.find hd) ∧ l s = m := by
    obtain ⟨s, hs⟩ := Nat.find_spec hd
    exact ⟨l s, s, hs, rfl⟩
  obtain ⟨s, ⟨hs, hsd⟩, hsm⟩ := Nat.find_spec hm
  refine ⟨s, hs, fun s' hs' => ?_⟩
  have h1 := Nat.find_min' hd ⟨s', hs', rfl⟩
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  by_cases he : s'.natAbs = Nat.find hd
  · have h2 := Nat.find_min' hm ⟨s', ⟨hs', he⟩, rfl⟩
    exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl (by omega)

/-- The chosen node is a nearest seen member, if one is seen. -/
theorem target_spec {κ : ℕ} {S : ℕ → (ℤ → ℕ) → Set ℤ} {l : ℤ → ℕ} {L R : ℕ}
    (h : ∃ s, Seen κ S l L R s) : Nearest κ S l L R (target κ S l L R) := by
  have h' := exists_nearest h
  unfold target
  rw [ite_eq_left h']
  exact Classical.epsilon_spec h'

/-- The chosen node is within `2R - 1` of the start. -/
theorem target_bound (κ : ℕ) (S : ℕ → (ℤ → ℕ) → Set ℤ) (l : ℤ → ℕ) (L R : ℕ) :
    (target κ S l L R).natAbs ≤ 2 * R - 1 := by
  by_cases h : ∃ s, Seen κ S l L R s
  · exact (target_spec h).1.bound.2
  · have : ¬ ∃ s, Nearest κ S l L R s := fun ⟨s, hs⟩ => h ⟨s, hs.1⟩
    simp [target, this]

/-! ## The walk of the agent -/

/-- The round in which the iteration with `L = 2^k` starts, on the agent's clock (`T_{α,L}`). -/
def phaseStart : ℕ → ℕ
  | 0 => 0
  | k + 1 => phaseStart k + 28 * 2 ^ k

/-- **Proposition 4.1 (2), p.18**: `T_{α,L} = 28 (L - 1)`. -/
theorem phaseStart_eq (k : ℕ) : phaseStart k = 28 * (2 ^ k - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := Nat.one_le_two_pow (n := k)
    rw [phaseStart, ih, pow_succ]; omega

/-- The iteration in which round `t` lies. -/
def phaseIdx (t : ℕ) : ℕ := Nat.log 2 (t / 28 + 1)

/-- The iteration `k` consists of the `28 · 2^k` rounds from `phaseStart k`. -/
theorem phaseIdx_eq (k s : ℕ) (hs : s < 28 * 2 ^ k) : phaseIdx (phaseStart k + s) = k := by
  have := Nat.one_le_two_pow (n := k)
  unfold phaseIdx
  rw [phaseStart_eq]
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · omega
  · rw [pow_succ]; omega

/-- Every round lies in an iteration. -/
theorem exists_phase (t : ℕ) : ∃ k s, s < 28 * 2 ^ k ∧ t = phaseStart k + s := by
  have h1 := Nat.pow_log_le_self 2 (show t / 28 + 1 ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (show 1 < 2 by omega) (t / 28 + 1)
  rw [pow_succ] at h2
  refine ⟨Nat.log 2 (t / 28 + 1), t - phaseStart (Nat.log 2 (t / 28 + 1)), ?_, ?_⟩ <;>
    rw [phaseStart_eq] <;> omega

/-- **Algorithm 5 (p.17)** as a walk in the agent's own coordinates: its start is `0`, its first step
goes to `1`, and `l` is the labelling read in these coordinates.  `pos κ S χ l t` is its node `t` rounds
after its wake-up. -/
def pos (κ : ℕ) (S : ℕ → (ℤ → ℕ) → Set ℤ) (χ : ℕ → (ℤ → ℕ) → ℤ → ℕ) (l : ℤ → ℕ) (t : ℕ) : ℤ :=
  let L := 2 ^ phaseIdx t
  let R := radius κ l L
  phasePos L R (target κ S l L R) (colour κ S χ l L R) (t - phaseStart (phaseIdx t))

section Pos

variable (κ : ℕ) (S : ℕ → (ℤ → ℕ) → Set ℤ) (χ : ℕ → (ℤ → ℕ) → ℤ → ℕ) (l : ℤ → ℕ)

/-- The walk inside the iteration `k`, both ends included. -/
theorem pos_phase (k s : ℕ) (hs : s ≤ 28 * 2 ^ k) :
    pos κ S χ l (phaseStart k + s) = phasePos (2 ^ k) (radius κ l (2 ^ k))
      (target κ S l (2 ^ k) (radius κ l (2 ^ k))) (colour κ S χ l (2 ^ k) (radius κ l (2 ^ k))) s := by
  rcases Nat.lt_or_eq_of_le hs with h | rfl
  · unfold pos
    simp only [phaseIdx_eq k s h, Nat.add_sub_cancel_left]
  · rw [phasePos_end _ (radius_le κ l _) (target_bound κ S l _ _)]
    have h := phaseIdx_eq (k + 1) 0 (by positivity)
    rw [show phaseStart k + 28 * 2 ^ k = phaseStart (k + 1) + 0 from rfl]
    unfold pos
    simp only [h, Nat.add_sub_cancel_left]
    exact phasePos_start _

/-- On waking up the agent is on its start. -/
theorem pos_zero : pos κ S χ l 0 = 0 := by
  have h := pos_phase κ S χ l 0 0 (by omega)
  rw [phasePos_start _] at h
  exact h

/-- The agent moves by at most one node in each round. -/
theorem pos_unitStep : UnitStep (pos κ S χ l) := by
  intro t
  obtain ⟨k, s, hs, rfl⟩ := exists_phase t
  rw [add_assoc, pos_phase κ S χ l k (s + 1) hs, pos_phase κ S χ l k s hs.le, abs_le]
  exact phasePos_step _ (radius_le κ l _) (target_bound κ S l _ _) s hs

/-- After `t` rounds the agent is within distance `t` of its start. -/
theorem pos_abs_le (t : ℕ) : |pos κ S χ l t| ≤ t := by
  induction t with
  | zero => simp [pos_zero]
  | succ t ih =>
    have := abs_le.1 (pos_unitStep κ S χ l t)
    rw [abs_le] at ih ⊢
    push_cast; omega

/-- **Proposition 4.2 (1), p.19**: until round `T_{α,L} + L/2` the agent stays within `L/2`. -/
theorem pos_early (k t : ℕ) (ht : 2 * t ≤ 2 * phaseStart k + 2 ^ k) :
    2 * |pos κ S χ l t| ≤ 2 ^ k := by
  obtain ⟨j, s, hs, rfl⟩ := exists_phase t
  by_cases hjk : j < k
  · have h1 := phasePos_bound (colour κ S χ l (2 ^ j) (radius κ l (2 ^ j))) (radius_le κ l (2 ^ j))
      (target_bound κ S l (2 ^ j) _) s hs.le
    rw [← pos_phase κ S χ l j s hs.le, ← abs_le] at h1
    have h2 : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hjk
    have h3 : ((2 ^ (j + 1) : ℕ) : ℤ) ≤ (2 ^ k : ℕ) := by exact_mod_cast h2
    rw [pow_succ] at h3
    push_cast at h1 h3
    linarith
  · have h2 : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 := Nat.one_le_two_pow (n := k)
    rw [phaseStart_eq, phaseStart_eq] at ht
    have hkj : 2 ^ j = 2 ^ k := by
      by_contra hne
      have : k + 1 ≤ j := by
        rcases Nat.lt_or_ge k j with h | h
        · exact h
        · exact absurd (by rw [show j = k by omega]) hne
      have := Nat.pow_le_pow_right (show 0 < 2 by omega) this
      rw [pow_succ] at this
      omega
    rw [pos_phase κ S χ l j s hs.le, phasePos, ite_eq_left (by omega), zwalk, ite_eq_left (by omega)]
    have : ((2 * s : ℕ) : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 * s ≤ 2 ^ k)
    rw [abs_of_nonneg (by omega)]
    push_cast at this; exact this

/-- **Proposition 4.2 (2), p.19**: between the rounds `T_{α,L}` and `T_{α,L} + 3L` the agent visits
every node within distance `L`. -/
theorem pos_sweep (k : ℕ) (z : ℤ) (hz : |z| ≤ (2 ^ k : ℕ)) :
    ∃ s ≤ 3 * 2 ^ k, pos κ S χ l (phaseStart k + s) = z := by
  obtain ⟨u, hu, hz⟩ := zwalk_cover (2 ^ k) z hz
  exact ⟨u, hu, by rw [pos_phase κ S χ l k u (by omega), phasePos, ite_eq_left (by omega), hz]⟩

end Pos

/-! ## The agent uses only labels it has read -/

section Local

variable {κ : ℕ} {S : ℕ → (ℤ → ℕ) → Set ℤ} {χ : ℕ → (ℤ → ℕ) → ℤ → ℕ}

/-- `S_R` depends only on the labels within distance `L`. -/
theorem known_congr {l l' : ℤ → ℕ} {L : ℕ} (h : ∀ x, |x| ≤ (L : ℤ) → l x = l' x) (R : ℕ) :
    Known κ l L R = Known κ l' L R := by
  funext u
  by_cases hu : |u| ≤ (L : ℤ)
  · simp only [Known, h u hu]
  · apply propext
    constructor <;> (rintro ⟨-, h2⟩; exact absurd (by omega) hu)

/-- `R*` depends only on the labels within distance `L`. -/
theorem radius_congr {l l' : ℤ → ℕ} {L : ℕ} (h : ∀ x, |x| ≤ (L : ℤ) → l x = l' x) :
    radius κ l L = radius κ l' L := by
  have : Level κ l L = Level κ l' L := by funext j; simp only [Level, known_congr h]
  unfold radius
  rw [this]

variable (H : ColouredRuling κ S χ)
include H

/-- The seen members depend only on the labels within distance `L`. -/
theorem seen_congr {l l' : ℤ → ℕ} (hl : Function.Injective l) (hl' : Function.Injective l') {L : ℕ}
    (h : ∀ x, |x| ≤ (L : ℤ) → l x = l' x) (R : ℕ) : Seen κ S l L R = Seen κ S l' L R := by
  funext s
  apply propext
  unfold Seen
  rw [← known_congr h]
  have key : ∀ u, Known κ l L R u → |s - u| ≤ (R : ℤ) - 1 → (s ∈ S R l' ↔ s ∈ S R l) := by
    intro u hu hs
    have hR : 0 < R := by have := abs_nonneg (s - u); omega
    refine H.mem_local R l l' hR hl hl' (Equiv.refl ℤ) (fun _ _ => rfl) u (fun x hx => ?_) s hs
    refine (h x ?_).symm
    have := hu.2
    have := abs_add_le (x - u) u
    rw [sub_add_cancel] at this
    omega
  constructor
  · rintro ⟨h1, u, h2, h3⟩; exact ⟨(key u h2 h3).2 h1, u, h2, h3⟩
  · rintro ⟨h1, u, h2, h3⟩; exact ⟨(key u h2 h3).1 h1, u, h2, h3⟩

/-- The chosen node depends only on the labels within distance `L`. -/
theorem target_congr {l l' : ℤ → ℕ} (hl : Function.Injective l) (hl' : Function.Injective l') {L R : ℕ}
    (hR : 16 * R ≤ L) (h : ∀ x, |x| ≤ (L : ℤ) → l x = l' x) :
    target κ S l L R = target κ S l' L R := by
  have hs := seen_congr H hl hl' h R
  have hlab : ∀ s, Seen κ S l' L R s → l s = l' s := by
    intro s hs
    have := hs.bound
    exact h s (by rw [Int.abs_eq_natAbs]; omega)
  have : Nearest κ S l L R = Nearest κ S l' L R := by
    funext s
    apply propext
    unfold Nearest
    rw [hs]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun s' h' => by rw [← hlab s h1, ← hlab s' h']; exact h2 s' h'⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun s' h' => by rw [hlab s h1, hlab s' h']; exact h2 s' h'⟩
  unfold target
  rw [this]

/-- The colour of the chosen node depends only on the labels within distance `L`. -/
theorem colour_congr {l l' : ℤ → ℕ} (hl : Function.Injective l) (hl' : Function.Injective l') {L R : ℕ}
    (hR : 16 * R ≤ L) (h : ∀ x, |x| ≤ (L : ℤ) → l x = l' x) (hseen : ∃ s, Seen κ S l L R s) :
    colour κ S χ l L R = colour κ S χ l' L R := by
  unfold colour
  rw [← target_congr H hl hl' hR h]
  split_ifs with h0
  · rfl
  obtain ⟨⟨h1, u, hu, h2⟩, -⟩ := target_spec hseen
  refine (H.colour_local R l l' (by omega) hl hl' (Equiv.refl ℤ) (fun _ _ => rfl) u (fun x hx => ?_)
    _ h2 h1).symm
  refine (h x ?_).symm
  have := hu.2
  have := abs_add_le (x - u) u
  rw [sub_add_cancel] at this
  omega

/-- With a positive `R*` a member of the ruling set is seen: `S_{R*}` is not empty, and its nodes are
covered. -/
theorem seen_of_radius_pos {l : ℤ → ℕ} (hl : Function.Injective l) {L : ℕ} (hR : 0 < radius κ l L) :
    ∃ s, Seen κ S l L (radius κ l L) s := by
  rcases radius_cases κ l L with h | ⟨j, h, -, u, hu⟩
  · omega
  · obtain ⟨s, hs, hsu⟩ := H.cover (radius κ l L) l hR hl u
    exact ⟨s, hs, u, h ▸ hu, hsu⟩

/-- In the iteration `k` the walk depends only on the labels within distance `2^k` of the start. -/
theorem pos_local {l l' : ℤ → ℕ} (hl : Function.Injective l) (hl' : Function.Injective l') (k s : ℕ)
    (hs : s ≤ 28 * 2 ^ k) (h : ∀ x, |x| ≤ ((2 ^ k : ℕ) : ℤ) → l x = l' x) :
    pos κ S χ l (phaseStart k + s) = pos κ S χ l' (phaseStart k + s) := by
  rw [pos_phase κ S χ l k s hs, pos_phase κ S χ l' k s hs, ← radius_congr h,
    ← target_congr H hl hl' (radius_le κ l _) h]
  congr 1
  rcases Nat.eq_zero_or_pos (radius κ l (2 ^ k)) with h0 | h0
  · simp [colour, h0]
  · exact colour_congr H hl hl' (radius_le κ l _) h (seen_of_radius_pos H hl h0)

/-- **The walk is an algorithm**: the next node is a function of the labels already read.  (Two
labellings with the same labels on the nodes visited until round `t` give the same node in round
`t + 1`.) -/
theorem pos_online {l l' : ℤ → ℕ} (hl : Function.Injective l) (hl' : Function.Injective l') (t : ℕ)
    (h : ∀ s ≤ t, l (pos κ S χ l s) = l' (pos κ S χ l s)) :
    pos κ S χ l (t + 1) = pos κ S χ l' (t + 1) := by
  obtain ⟨k, s, hs, he⟩ := exists_phase (t + 1)
  rw [he]
  by_cases h4 : s ≤ 4 * 2 ^ k
  · rw [pos_phase κ S χ l k s hs.le, pos_phase κ S χ l' k s hs.le, phasePos, phasePos, ite_eq_left h4,
      ite_eq_left h4]
  · refine pos_local H hl hl' k s hs.le fun x hx => ?_
    obtain ⟨u, hu, hx⟩ := pos_sweep κ S χ l k x hx
    have := h (phaseStart k + u) (by omega)
    rwa [hx] at this

/-- **The careful walk is an algorithm**: its next node is a function of the labels already read. -/
theorem careful_online {l l' : ℤ → ℕ} (hl : Function.Injective l) (hl' : Function.Injective l') (t : ℕ)
    (h : ∀ s ≤ t, l (careful l (pos κ S χ l) s) = l' (careful l (pos κ S χ l) s)) :
    careful l (pos κ S χ l) (t + 1) = careful l' (pos κ S χ l') (t + 1) := by
  have hlab : ∀ i, 4 * i ≤ t → l (pos κ S χ l i) = l' (pos κ S χ l i) := by
    intro i hi
    have := h (4 * i) hi
    rwa [careful_zero] at this
  have hpos : ∀ i, 4 * i ≤ t + 4 → pos κ S χ l i = pos κ S χ l' i := by
    intro i hi
    rcases i with _ | i
    · rw [pos_zero, pos_zero]
    · exact pos_online H hl hl' i fun s hs => hlab s (by omega)
  obtain ⟨i, j, hj, he⟩ : ∃ i j, j < 4 ∧ t + 1 = 4 * i + j :=
    ⟨(t + 1) / 4, (t + 1) % 4, by omega, by omega⟩
  rw [he]
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · rw [add_zero, careful_zero, careful_zero, hpos i (by omega)]
  · rw [careful_one, careful_one, hpos i (by omega)]
  · rw [careful_two, careful_two, hpos (i + 1) (by omega)]
  · have h2 := h (4 * i + 2) (by omega)
    rw [careful_two] at h2
    rw [careful_three, careful_three, ← hpos i (by omega), ← hpos (i + 1) (by omega),
      ← hlab i (by omega), ← h2]

end Local

/-! ## Two agents on one line -/

/-- A **frame**: the agent's own coordinates, put on the line.  `e 0` is its start and `e 1` the node of
its first step.  Every shift and every reflection is a frame; the agents share no orientation. -/
def IsFrame (e : ℤ ≃ ℤ) : Prop := ∀ x y, |e x - e y| = |x - y|

/-- The node of an agent with the frame `e` on the line labelled by `l`, `t` rounds after its
wake-up. -/
def linePos (κ : ℕ) (S : ℕ → (ℤ → ℕ) → Set ℤ) (χ : ℕ → (ℤ → ℕ) → ℤ → ℕ) (l : ℤ → ℕ) (e : ℤ ≃ ℤ)
    (t : ℕ) : ℤ := e (pos κ S χ (l ∘ e) t)

/-- The careful walk may be computed in the agent's coordinates. -/
theorem careful_linePos (κ : ℕ) (S : ℕ → (ℤ → ℕ) → Set ℤ) (χ : ℕ → (ℤ → ℕ) → ℤ → ℕ) (l : ℤ → ℕ)
    (e : ℤ ≃ ℤ) (t : ℕ) : careful l (linePos κ S χ l e) t =
      e (careful (l ∘ e) (pos κ S χ (l ∘ e)) t) := by
  unfold careful linePos
  simp only [Function.comp_apply]
  split_ifs <;> rfl

section TwoAgents

variable {κ : ℕ} {S : ℕ → (ℤ → ℕ) → Set ℤ} {χ : ℕ → (ℤ → ℕ) → ℤ → ℕ} {l : ℤ → ℕ}

/-- The radius `R_{α,L}` of the agent with the frame `e`, for `L = 2^k`. -/
def rad (κ : ℕ) (l : ℤ → ℕ) (e : ℤ ≃ ℤ) (k : ℕ) : ℕ := radius κ (l ∘ e) (2 ^ k)

/-- The node `r_{α,L}` of the agent with the frame `e`, for `L = 2^k`, on the line. -/
def node (κ : ℕ) (S : ℕ → (ℤ → ℕ) → Set ℤ) (l : ℤ → ℕ) (e : ℤ ≃ ℤ) (k : ℕ) : ℤ :=
  e (target κ S (l ∘ e) (2 ^ k) (rad κ l e k))

/-- The colour `c_{α,L}` of the agent with the frame `e`, for `L = 2^k`. -/
def col (κ : ℕ) (S : ℕ → (ℤ → ℕ) → Set ℤ) (χ : ℕ → (ℤ → ℕ) → ℤ → ℕ) (l : ℤ → ℕ) (e : ℤ ≃ ℤ)
    (k : ℕ) : ℕ := colour κ S χ (l ∘ e) (2 ^ k) (rad κ l e k)

/-- The agents of the frames `e`, `f`, woken in the rounds `a`, `b`, are on one node in round `t` or
cross in round `t`. -/
def Met (κ : ℕ) (S : ℕ → (ℤ → ℕ) → Set ℤ) (χ : ℕ → (ℤ → ℕ) → ℤ → ℕ) (l : ℤ → ℕ) (e f : ℤ ≃ ℤ)
    (a b t : ℕ) : Prop :=
  MeetOrCross (fun t => linePos κ S χ l e (t - a)) (fun t => linePos κ S χ l f (t - b)) t

/-- `R_{α,L} ≤ L/16`. -/
theorem rad_le (κ : ℕ) (l : ℤ → ℕ) (e : ℤ ≃ ℤ) (k : ℕ) : 16 * rad κ l e k ≤ 2 ^ k := radius_le _ _ _

section Frame

variable {e : ℤ ≃ ℤ} (he : IsFrame e)
include he

/-- On the line the agent moves by at most one node in each round. -/
theorem linePos_unitStep : UnitStep (linePos κ S χ l e) := by
  intro t
  unfold linePos
  rw [he]
  exact pos_unitStep κ S χ _ t

/-- `r_{α,L}` is within `2 R_{α,L} - 1` of the start. -/
theorem node_dist (k : ℕ) : |node κ S l e k - e 0| ≤ ((2 * rad κ l e k - 1 : ℕ) : ℤ) := by
  unfold node
  rw [he, sub_zero, Int.abs_eq_natAbs]
  exact_mod_cast target_bound κ S (l ∘ e) (2 ^ k) _

/-- In the searching phase the agent stays within `10 R_{α,L}` of its start. -/
theorem linePos_search (k s : ℕ) (h1 : 4 * 2 ^ k ≤ s) (h2 : s ≤ 28 * 2 ^ k) :
    |linePos κ S χ l e (phaseStart k + s) - e 0| ≤ 10 * rad κ l e k := by
  unfold linePos
  rw [he, sub_zero, pos_phase _ _ _ _ k s h2, abs_le]
  exact phasePos_search _ (radius_le _ _ _) (target_bound _ _ _ _ _) s h1 h2

omit he in
/-- From round `T + 4L + 2R` to `T + 5L` the agent waits on `r_{α,L}`. -/
theorem linePos_wait (k s : ℕ) (h1 : 4 * 2 ^ k + 2 * rad κ l e k ≤ s) (h2 : s ≤ 5 * 2 ^ k) :
    linePos κ S χ l e (phaseStart k + s) = node κ S l e k := by
  unfold linePos node
  rw [pos_phase _ _ _ _ k s (by omega)]
  exact congrArg e (phasePos_wait _ (radius_le _ _ _) (target_bound _ _ _ _ _) s h1 h2)

/-- In a slot with a ZWalk(8R) the agent visits every node within `8R` of its ruling-set node. -/
theorem linePos_scan (k j : ℕ) (hj : j ≤ 10) (hon : slotOn (col κ S χ l e k) j = true)
    (hR : 0 < rad κ l e k) (z : ℤ) (hz : |z - node κ S l e k| ≤ 8 * rad κ l e k) :
    ∃ u ≤ 32 * rad κ l e k,
      linePos κ S χ l e (phaseStart k + (5 * 2 ^ k + (32 * rad κ l e k * j + u))) = z := by
  have hL := rad_le κ l e k
  have hz' : |e.symm z - target κ S (l ∘ e) (2 ^ k) (rad κ l e k)| ≤ ((8 * rad κ l e k : ℕ) : ℤ) := by
    rw [← he, e.apply_symm_apply]; push_cast; exact hz
  obtain ⟨u, hu, hu'⟩ := zwalk_cover _ _ hz'
  have hm : 32 * rad κ l e k * j ≤ 32 * rad κ l e k * 10 := Nat.mul_le_mul_left _ hj
  refine ⟨u, by omega, ?_⟩
  unfold linePos
  rw [pos_phase _ _ _ _ k _ (by omega)]
  have h := phasePos_slots (col κ S χ l e k) hL (target_bound κ S (l ∘ e) (2 ^ k) (rad κ l e k))
    (32 * rad κ l e k * j + u) (by omega)
  rw [slots_eval _ j u (by omega), ite_eq_left hon, hu'] at h
  refine (congrArg e h).trans ?_
  rw [add_sub_cancel, e.apply_symm_apply]

omit he in
/-- While it processes a bit `0` of its colour, the agent stays on its ruling-set node. -/
theorem linePos_idle (k i s : ℕ) (hi : i ≤ 4) (hbit : (col κ S χ l e k).testBit i = false)
    (hR : 0 < rad κ l e k) (h1 : 32 * rad κ l e k * (2 * i + 1) ≤ s)
    (h2 : s ≤ 32 * rad κ l e k * (2 * i + 3)) :
    linePos κ S χ l e (phaseStart k + (5 * 2 ^ k + s)) = node κ S l e k := by
  have hL := rad_le κ l e k
  have hm : 32 * rad κ l e k * (2 * i + 3) ≤ 32 * rad κ l e k * 11 :=
    Nat.mul_le_mul_left _ (by omega)
  have key : slots (rad κ l e k) (col κ S χ l e k) s = 0 := by
    have hs := Nat.div_add_mod s (32 * rad κ l e k)
    have hu := Nat.mod_lt s (show 32 * rad κ l e k > 0 by omega)
    generalize s / (32 * rad κ l e k) = j at hs
    generalize s % (32 * rad κ l e k) = u at hs hu
    subst hs
    rw [slots_eval _ j u hu]
    have hj1 : 2 * i + 1 ≤ j := by
      by_contra hc
      have := Nat.mul_le_mul_left (32 * rad κ l e k) (show j + 1 ≤ 2 * i + 1 by omega)
      rw [Nat.mul_succ] at this
      omega
    have hj2 : j ≤ 2 * i + 3 := by
      by_contra hc
      have := Nat.mul_le_mul_left (32 * rad κ l e k) (show 2 * i + 3 + 1 ≤ j by omega)
      rw [Nat.mul_succ] at this
      omega
    rcases Nat.lt_or_eq_of_le hj2 with hj | rfl
    · have : (j - 1) / 2 = i := by omega
      have : slotOn (col κ S χ l e k) j = false := by simp [slotOn, this, hbit]; omega
      simp [this]
    · have : u = 0 := by omega
      subst this
      simp [zwalk_zero]
  unfold linePos node
  rw [pos_phase _ _ _ _ k _ (by omega)]
  have h := phasePos_slots (col κ S χ l e k) hL (target_bound κ S (l ∘ e) (2 ^ k) (rad κ l e k))
    s (by omega)
  rw [key, add_zero] at h
  exact congrArg e h

/-- The node of an agent is a member of the ruling set of the line, and its colour is the colour on
the line: the output does not depend on the frame. -/
theorem node_spec (H : ColouredRuling κ S χ) (hl : Function.Injective l) (k : ℕ)
    (hR : 0 < rad κ l e k) :
    node κ S l e k ∈ S (rad κ l e k) l ∧
      col κ S χ l e k = χ (rad κ l e k) l (node κ S l e k) := by
  have hle : Function.Injective (l ∘ e) := hl.comp e.injective
  obtain ⟨⟨h1, u, hu, h2⟩, -⟩ := target_spec (seen_of_radius_pos H hle hR)
  refine ⟨(H.mem_local _ (l ∘ e) l hR hle hl e he u (fun _ _ => rfl) _ h2).2 h1, ?_⟩
  unfold col colour
  rw [ite_eq_right (by omega)]
  exact (H.colour_local _ (l ∘ e) l hR hle hl e he u (fun _ _ => rfl) _ h2 h1).symm

/-- **[Bourreau2026Optimal] Lemma 4.4 (p.20)**, for one agent and any node `u` within `2D` of its
start (the source takes the node of label `ℓ_min`): if `L ≥ 8 κ D log* l(u) + 128 D` then
`R_{α,L} ≥ 2D`. -/
theorem rad_ge (D k : ℕ) (hD : 0 < D) (u : ℤ) (hu : |u - e 0| ≤ 2 * D)
    (hL : 8 * κ * D * logStar1 (l u) + 128 * D ≤ 2 ^ k) : 2 * D ≤ rad κ l e k := by
  obtain ⟨j, hj1, hj2⟩ : ∃ j, 2 * D ≤ 4 ^ j ∧ 4 ^ j < 8 * D := by
    refine ⟨Nat.clog 4 (2 * D), Nat.le_pow_clog (by omega) _, ?_⟩
    have h1 := Nat.pow_pred_clog_lt_self (show 1 < 4 by omega) (show 1 < 2 * D by omega)
    have h2 := Nat.clog_pos (show 1 < 4 by omega) (show 1 < 2 * D by omega)
    obtain ⟨m, hm⟩ : ∃ m, Nat.clog 4 (2 * D) = m + 1 := ⟨Nat.clog 4 (2 * D) - 1, by omega⟩
    rw [hm, Nat.pred_succ] at h1
    rw [hm, pow_succ]; omega
  refine hj1.trans (le_radius ⟨by omega, e.symm u, ?_⟩)
  have h0 : |e.symm u| = |u - e 0| := by
    rw [← sub_zero (e.symm u), ← he, e.apply_symm_apply]
  have h1 : κ * 4 ^ j * logStar1 (l u) ≤ κ * (8 * D) * logStar1 (l u) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj2.le)
  have h2 : κ * (8 * D) * logStar1 (l u) = 8 * κ * D * logStar1 (l u) := by ring
  unfold Known
  rw [h0, Function.comp_apply, e.apply_symm_apply]
  constructor
  · have : ((2 * D : ℕ) : ℤ) ≤ ((4 ^ j : ℕ) : ℤ) := by exact_mod_cast hj1
    push_cast at this ⊢; omega
  · have : ((κ * 4 ^ j * logStar1 (l u) + 2 * D : ℕ) : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := by
      exact_mod_cast (by omega : κ * 4 ^ j * logStar1 (l u) + 2 * D ≤ 2 ^ k)
    rw [Nat.cast_add] at this
    omega

end Frame

variable {e f : ℤ ≃ ℤ}

/-- The order of the two agents does not matter. -/
theorem Met.symm {a b t : ℕ} (h : Met κ S χ l e f a b t) : Met κ S χ l f e b a t :=
  MeetOrCross.symm h

/-- Agents with one start node meet in round `0`. -/
theorem met_of_same_start (h : e 0 = f 0) (a b : ℕ) : Met κ S χ l e f a b 0 := by
  left
  simp [linePos, pos_zero, h]

variable (he : IsFrame e) (hf : IsFrame f)
include he hf

/-- **[Bourreau2026Optimal] Lemma 4.3 (p.19)**, for one iteration: `L = 2^k ≥ 2D` and a delay
`b ≥ 5L/2` of the second agent give a meeting or crossing by round `T_{α,L} + 3L`. -/
theorem met_of_delay (D k b : ℕ) (hD : |e 0 - f 0| ≤ D) (hk : 2 * D ≤ 2 ^ k)
    (hb : 5 * 2 ^ k ≤ 2 * b) : ∃ t ≤ phaseStart k + 3 * 2 ^ k, Met κ S χ l e f 0 b t := by
  refine Exists.elim (scan_meets ((linePos_unitStep (κ := κ) (S := S) (χ := χ) (l := l) he).delay 0)
    ((linePos_unitStep (κ := κ) (S := S) (χ := χ) (l := l) hf).delay b) (phaseStart k)
    (phaseStart k + 3 * 2 ^ k) (e 0) ((2 ^ k : ℕ) : ℤ) (by positivity) ?_ ?_) ?_
  · intro z hz
    have hz' : |e.symm z| ≤ ((2 ^ k : ℕ) : ℤ) := by
      rw [← sub_zero (e.symm z), ← he, e.apply_symm_apply]; exact hz
    obtain ⟨s, hs, hz⟩ := pos_sweep κ S χ (l ∘ e) k _ hz'
    refine ⟨phaseStart k + s, by omega, by omega, ?_⟩
    simp only [Nat.sub_zero, linePos, hz, e.apply_symm_apply]
  · intro t _ ht
    have h1 := pos_early κ S χ (l ∘ f) k (t - b) (by omega)
    have h2 : |linePos κ S χ l f (t - b) - f 0| = |pos κ S χ (l ∘ f) (t - b)| := by
      unfold linePos; rw [hf, sub_zero]
    have h3 : ((2 * D : ℕ) : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hk
    rw [← h2] at h1
    push_cast at h3 ⊢
    simp only [abs_le] at *
    have h4 : |linePos κ S χ l f (t - b) - f 0| ≤ (2 ^ k : ℤ) - D := by linarith
    rw [abs_le] at h4
    constructor <;> linarith [h4.1, h4.2, hD.1, hD.2]
  · rintro t ⟨-, h2, h3⟩
    exact ⟨t, h2, h3⟩

/-- **Lemma 4.3 (p.19)**: a delay of at least `10D` gives a meeting or crossing within `124 D`
rounds. -/
theorem met_of_long_delay (D b : ℕ) (hD0 : 0 < D) (hD : |e 0 - f 0| ≤ D) (hb : 10 * D ≤ b) :
    ∃ t ≤ 124 * D, Met κ S χ l e f 0 b t := by
  obtain ⟨k, hk1, hk2⟩ : ∃ k, 2 * D ≤ 2 ^ k ∧ 2 ^ k < 4 * D := by
    refine ⟨Nat.clog 2 (2 * D), Nat.le_pow_clog (by omega) _, ?_⟩
    have h1 := Nat.pow_pred_clog_lt_self (show 1 < 2 by omega) (show 1 < 2 * D by omega)
    have h2 := Nat.clog_pos (show 1 < 2 by omega) (show 1 < 2 * D by omega)
    obtain ⟨m, hm⟩ : ∃ m, Nat.clog 2 (2 * D) = m + 1 := ⟨Nat.clog 2 (2 * D) - 1, by omega⟩
    rw [hm, Nat.pred_succ] at h1
    rw [hm, pow_succ]; omega
  obtain ⟨t, ht, h⟩ := met_of_delay (κ := κ) (S := S) (χ := χ) (l := l) he hf D k b hD hk1 (by omega)
  refine ⟨t, ?_, h⟩
  rw [phaseStart_eq] at ht
  omega

/-- **The scan of Lemma 4.5 (p.20)**: the agent with the frame `e` has the larger radius, at least `D`,
and the wake-up rounds `a`, `b` are at most `10D`.  It finds the other agent during its first ZWalk(8R),
which ends at most `7L` rounds after its own start `a + T_L` of the iteration. -/
theorem met_of_radius_lt (D k a b : ℕ) (hD : |e 0 - f 0| ≤ D) (ha : a ≤ 10 * D)
    (hb : b ≤ 10 * D) (hR : D ≤ rad κ l e k) (hlt : rad κ l f k < rad κ l e k) :
    ∃ t ≤ a + phaseStart k + 7 * 2 ^ k, Met κ S χ l e f a b t := by
  have hgap : 4 * rad κ l f k ≤ rad κ l e k := radius_gap hlt
  have hL := rad_le κ l e k
  have hnode := node_dist (κ := κ) (S := S) (l := l) he k
  refine Exists.elim (scan_meets ((linePos_unitStep (κ := κ) (S := S) (χ := χ) (l := l) he).delay a)
    ((linePos_unitStep (κ := κ) (S := S) (χ := χ) (l := l) hf).delay b) (a + phaseStart k + 5 * 2 ^ k)
    (a + phaseStart k + 5 * 2 ^ k + 32 * rad κ l e k) (node κ S l e k) (8 * rad κ l e k)
    (by positivity) ?_ ?_) ?_
  · intro z hz
    obtain ⟨u, hu, hz⟩ := linePos_scan (χ := χ) he k 0 (by omega) (by simp [slotOn]) (by omega) z hz
    refine ⟨a + phaseStart k + 5 * 2 ^ k + u, by omega, by omega, ?_⟩
    rw [← hz]
    exact congrArg _ (by omega)
  · intro t ht0 ht1
    have h := linePos_search (κ := κ) (S := S) (χ := χ) (l := l) hf k (t - b - phaseStart k)
      (by omega) (by omega)
    rw [show phaseStart k + (t - b - phaseStart k) = t - b by omega] at h
    rw [abs_le] at h hD hnode ⊢
    omega
  · rintro t ⟨-, h2, h3⟩
    exact ⟨t, by omega, h3⟩

/-- **[Bourreau2026Optimal] Lemma 4.5 (p.20), with the constant corrected**: if the radii differ and
the larger one is at least `D`, the agents meet or cross by round `T_{α,L} + 8L`.  The source states
`T_{α,L} + 7L` and its text says `T_{α,L} + 6L`.  But ZWalk(8R) lasts `32R ≤ 2L` rounds, so the first
case ends at `T_{α,L} + 7L`, and the symmetric case adds the delay `τ ≤ 10D ≤ L`. -/
theorem met_of_radius_ne (D k b : ℕ) (hD0 : 0 < D) (hD : |e 0 - f 0| ≤ D)
    (hR : D ≤ max (rad κ l e k) (rad κ l f k)) (hne : rad κ l e k ≠ rad κ l f k) :
    ∃ t ≤ phaseStart k + 8 * 2 ^ k, Met κ S χ l e f 0 b t := by
  have hLe := rad_le κ l e k
  have hLf := rad_le κ l f k
  rcases Nat.lt_or_ge (10 * D) b with hb | hb
  · obtain ⟨t, ht, h⟩ := met_of_long_delay (κ := κ) (S := S) (χ := χ) (l := l) he hf D b hD0 hD hb.le
    exact ⟨t, by omega, h⟩
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨t, ht, hm⟩ := met_of_radius_lt (S := S) (χ := χ) hf he D k b 0
      (by rwa [abs_sub_comm]) hb (by omega) (by omega) h
    exact ⟨t, by omega, hm.symm⟩
  · obtain ⟨t, ht, hm⟩ := met_of_radius_lt (S := S) (χ := χ) he hf D k 0 b hD (by omega) hb
      (by omega) h
    exact ⟨t, by omega, hm⟩

/-- **[Bourreau2026Optimal] Lemma 4.6 (p.21)**: equal radii, at least `D`, and the same ruling-set node
give a meeting or crossing by round `T_{α,L} + 5L`. -/
theorem met_of_same_node (D k b : ℕ) (hD0 : 0 < D) (hD : |e 0 - f 0| ≤ D) (hR : D ≤ rad κ l e k)
    (heq : rad κ l e k = rad κ l f k) (hnode : node κ S l e k = node κ S l f k) :
    ∃ t ≤ phaseStart k + 5 * 2 ^ k, Met κ S χ l e f 0 b t := by
  have hLe := rad_le κ l e k
  rcases Nat.lt_or_ge (10 * D) b with hb | hb
  · obtain ⟨t, ht, h⟩ := met_of_long_delay (κ := κ) (S := S) (χ := χ) (l := l) he hf D b hD0 hD hb.le
    have h1 := phaseStart_eq k
    exact ⟨t, by omega, h⟩
  refine ⟨phaseStart k + (4 * 2 ^ k + 12 * rad κ l e k), by omega, Or.inl ?_⟩
  have h1 := linePos_wait (S := S) (χ := χ) (e := e) (l := l) (κ := κ) k (4 * 2 ^ k + 12 * rad κ l e k)
    (by omega) (by omega)
  have h2 := linePos_wait (S := S) (χ := χ) (e := f) (l := l) (κ := κ) k
    (4 * 2 ^ k + 12 * rad κ l e k - b) (by omega) (by omega)
  simp only [Nat.sub_zero]
  rw [h1, hnode, ← h2]
  exact congrArg _ (by omega)

omit he hf in
/-- Different colours below 32 differ in one of the first five bits. -/
theorem exists_bit {c c' : ℕ} (hc : c < 32) (hc' : c' < 32) (hne : c ≠ c') :
    ∃ i ≤ 4, c.testBit i ≠ c'.testBit i := by
  by_contra h
  push Not at h
  refine hne (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases hi : i ≤ 4
  · exact h i hi
  · have : 32 ≤ 2 ^ i := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 5 ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-- **The scan of Lemma 4.7 (p.21)**: at bit `i` the agent with the frame `e` has a `1` and the other
one a `0`; the first of the two ZWalks is used if `e` wakes later, the second one if it wakes first. -/
theorem met_of_bit (D k a b i : ℕ) (hab : a = 0 ∨ b = 0) (ha : a ≤ 10 * D)
    (hb : b ≤ 10 * D) (hD0 : 0 < D) (hD : |e 0 - f 0| ≤ D) (hR : D ≤ rad κ l e k)
    (heq : rad κ l e k = rad κ l f k) (hi : i ≤ 4) (h1 : (col κ S χ l e k).testBit i = true)
    (h0 : (col κ S χ l f k).testBit i = false) :
    ∃ t ≤ phaseStart k + 28 * 2 ^ k, Met κ S χ l e f a b t := by
  have hL := rad_le κ l e k
  have hn1 := node_dist (κ := κ) (S := S) (l := l) he k
  have hn2 := node_dist (κ := κ) (S := S) (l := l) hf k
  -- the slot of `e` that lies inside the waiting time of `f`
  obtain ⟨j, hj, hj1, hj2⟩ : ∃ j, (j = 2 * i + 1 ∨ j = 2 * i + 2) ∧
      32 * rad κ l e k * (2 * i + 1) + b ≤ a + 32 * rad κ l e k * j ∧
      a + 32 * rad κ l e k * j + 32 * rad κ l e k ≤ 32 * rad κ l e k * (2 * i + 3) + b := by
    have e1 : 32 * rad κ l e k * (2 * i + 2) = 32 * rad κ l e k * (2 * i + 1) + 32 * rad κ l e k :=
      Nat.mul_succ _ _
    have e2 : 32 * rad κ l e k * (2 * i + 3) = 32 * rad κ l e k * (2 * i + 2) + 32 * rad κ l e k :=
      Nat.mul_succ _ _
    rcases hab with rfl | rfl
    · exact ⟨2 * i + 2, Or.inr rfl, by omega, by omega⟩
    · exact ⟨2 * i + 1, Or.inl rfl, by omega, by omega⟩
  have hon : slotOn (col κ S χ l e k) j = true := by
    have : (j - 1) / 2 = i := by omega
    simp [slotOn, this, h1]; omega
  have hm : 32 * rad κ l e k * j ≤ 32 * rad κ l e k * 10 := Nat.mul_le_mul_left _ (by omega)
  refine Exists.elim (scan_meets ((linePos_unitStep (κ := κ) (S := S) (χ := χ) (l := l) he).delay a)
    ((linePos_unitStep (κ := κ) (S := S) (χ := χ) (l := l) hf).delay b)
    (a + phaseStart k + 5 * 2 ^ k + 32 * rad κ l e k * j)
    (a + phaseStart k + 5 * 2 ^ k + 32 * rad κ l e k * j + 32 * rad κ l e k) (node κ S l e k)
    (8 * rad κ l e k) (by positivity) ?_ ?_) ?_
  · intro z hz
    obtain ⟨u, hu, hz⟩ := linePos_scan (χ := χ) he k j (by omega) hon (by omega) z hz
    refine ⟨a + phaseStart k + 5 * 2 ^ k + 32 * rad κ l e k * j + u, by omega, by omega, ?_⟩
    rw [← hz]
    exact congrArg _ (by omega)
  · intro t ht0 ht1
    have h := linePos_idle (κ := κ) (S := S) (χ := χ) (l := l) (e := f) k i
      (t - b - phaseStart k - 5 * 2 ^ k) hi h0 (by omega) (by rw [← heq]; omega) (by rw [← heq]; omega)
    rw [show phaseStart k + (5 * 2 ^ k + (t - b - phaseStart k - 5 * 2 ^ k)) = t - b by omega] at h
    simp only [h]
    rw [← heq] at hn2
    rw [abs_le] at hD hn1 hn2 ⊢
    omega
  · rintro t ⟨-, h2, h3⟩
    exact ⟨t, by omega, h3⟩

/-- **[Bourreau2026Optimal] Lemma 4.7 (p.21)**: equal radii, at least `D`, and different ruling-set
nodes give a meeting or crossing by round `T_{α,L} + 28L`. -/
theorem met_of_ne_node (H : ColouredRuling κ S χ) (hl : Function.Injective l) (D k b : ℕ) (hD0 : 0 < D)
    (hD : |e 0 - f 0| ≤ D) (hR : D ≤ rad κ l e k) (heq : rad κ l e k = rad κ l f k)
    (hnode : node κ S l e k ≠ node κ S l f k) :
    ∃ t ≤ phaseStart k + 28 * 2 ^ k, Met κ S χ l e f 0 b t := by
  have hLe := rad_le κ l e k
  rcases Nat.lt_or_ge (10 * D) b with hb | hb
  · obtain ⟨t, ht, h⟩ := met_of_long_delay (κ := κ) (S := S) (χ := χ) (l := l) he hf D b hD0 hD hb.le
    exact ⟨t, by omega, h⟩
  obtain ⟨m1, c1⟩ := node_spec he H hl k (by omega)
  obtain ⟨m2, c2⟩ := node_spec hf H hl k (by omega)
  have hn1 := node_dist (κ := κ) (S := S) (l := l) he k
  have hn2 := node_dist (κ := κ) (S := S) (l := l) hf k
  rw [← heq] at m2 c2 hn2
  have hdist : |node κ S l e k - node κ S l f k| ≤ 9 * (rad κ l e k : ℤ) - 1 := by
    rw [abs_le] at hD hn1 hn2 ⊢
    omega
  have hcol := H.colour_ne _ l (by omega) hl _ m1 _ m2 hnode hdist
  have l1 := H.colour_lt _ l (by omega) hl _ m1
  have l2 := H.colour_lt _ l (by omega) hl _ m2
  rw [← c1, ← c2] at hcol
  rw [← c1] at l1
  rw [← c2] at l2
  obtain ⟨i, hi, hbit⟩ := exists_bit (by omega) (by omega) hcol
  cases h1 : (col κ S χ l e k).testBit i
  · have h2 : (col κ S χ l f k).testBit i = true := by
      cases h2 : (col κ S χ l f k).testBit i
      · exact absurd (h1.trans h2.symm) hbit
      · rfl
    obtain ⟨t, ht, h⟩ := met_of_bit hf he D k b 0 i (Or.inr rfl) hb (by omega) hD0
      (by rwa [abs_sub_comm]) (by omega) heq.symm hi h2 h1
    exact ⟨t, ht, h.symm⟩
  · have h2 : (col κ S χ l f k).testBit i = false := by
      cases h2 : (col κ S χ l f k).testBit i
      · rfl
      · exact absurd (h1.trans h2.symm) hbit
    exact met_of_bit he hf D k 0 b i (Or.inl rfl) (by omega) hb hD0 hD hR heq hi h1 h2

/-- One iteration with both radii at least `D` is enough (section 4.5, p.22). -/
theorem met_of_radii (H : ColouredRuling κ S χ) (hl : Function.Injective l) (D k b : ℕ) (hD0 : 0 < D)
    (hD : |e 0 - f 0| ≤ D) (hRe : D ≤ rad κ l e k) (hRf : D ≤ rad κ l f k) :
    ∃ t ≤ phaseStart k + 28 * 2 ^ k, Met κ S χ l e f 0 b t := by
  by_cases heq : rad κ l e k = rad κ l f k
  · by_cases hn : node κ S l e k = node κ S l f k
    · obtain ⟨t, ht, h⟩ := met_of_same_node (χ := χ) he hf D k b hD0 hD hRe heq hn
      exact ⟨t, by omega, h⟩
    · exact met_of_ne_node he hf H hl D k b hD0 hD hRe heq hn
  · obtain ⟨t, ht, h⟩ := met_of_radius_ne (S := S) (χ := χ) he hf D k b hD0 hD (by omega) heq
    exact ⟨t, by omega, h⟩

/-- **[Bourreau2026Optimal] Theorem 1.1 (p.3, proof p.21-22) where crossings count**, over the interface
of Lemma 3.5.  `D` is the distance of the starts and `u` any node within `D` of a start; with `u` the
node of label `ℓ_min` this is the source's bound `O(D log* ℓ_min)`. -/
theorem line_meet_or_cross (H : ColouredRuling κ S χ) (hl : Function.Injective l) (D : ℕ)
    (hD : |e 0 - f 0| = D) (u : ℤ) (hu : |u - e 0| ≤ D ∨ |u - f 0| ≤ D) (a b : ℕ)
    (hab : a = 0 ∨ b = 0) :
    ∃ t ≤ 112 * (8 * κ + 128) * (D * logStar1 (l u)), Met κ S χ l e f a b t := by
  rcases Nat.eq_zero_or_pos D with rfl | hD0
  · refine ⟨0, Nat.zero_le _, met_of_same_start ?_ a b⟩
    have := abs_eq_zero.1 (hD.trans Nat.cast_zero)
    omega
  have hue : |u - e 0| ≤ 2 * D := by
    have := hD.le
    rcases hu with hu | hu <;> rw [abs_le] at * <;> omega
  have huf : |u - f 0| ≤ 2 * D := by
    have := hD.le
    rcases hu with hu | hu <;> rw [abs_le] at * <;> omega
  obtain ⟨M, hM⟩ : ∃ M, M = 8 * κ * D * logStar1 (l u) + 128 * D := ⟨_, rfl⟩
  have hMle : M ≤ (8 * κ + 128) * (D * logStar1 (l u)) := by
    have : D * 1 ≤ D * logStar1 (l u) := Nat.mul_le_mul_left _ (one_le_logStar1 _)
    calc M ≤ 8 * κ * D * logStar1 (l u) + 128 * (D * logStar1 (l u)) := by omega
      _ = _ := by ring
  obtain ⟨k, hk1, hk2⟩ : ∃ k, M ≤ 2 ^ k ∧ 2 ^ k < 2 * M := by
    refine ⟨Nat.clog 2 M, Nat.le_pow_clog (by omega) _, ?_⟩
    have h1 := Nat.pow_pred_clog_lt_self (show 1 < 2 by omega) (show 1 < M by omega)
    have h2 := Nat.clog_pos (show 1 < 2 by omega) (show 1 < M by omega)
    obtain ⟨m, hm⟩ : ∃ m, Nat.clog 2 M = m + 1 := ⟨Nat.clog 2 M - 1, by omega⟩
    rw [hm, Nat.pred_succ] at h1
    rw [hm, pow_succ]; omega
  have hRe := rad_ge (κ := κ) (l := l) he D k hD0 u hue (by omega)
  have hRf := rad_ge (κ := κ) (l := l) hf D k hD0 u huf (by omega)
  have hend : phaseStart k + 28 * 2 ^ k ≤ 112 * (8 * κ + 128) * (D * logStar1 (l u)) := by
    have := phaseStart_eq k
    rw [mul_assoc]
    omega
  rcases hab with rfl | rfl
  · obtain ⟨t, ht, h⟩ := met_of_radii he hf H hl D k b hD0 hD.le (by omega) (by omega)
    exact ⟨t, ht.trans hend, h⟩
  · obtain ⟨t, ht, h⟩ := met_of_radii hf he H hl D k a hD0 (by rw [abs_sub_comm]; exact hD.le)
      (by omega) (by omega)
    exact ⟨t, ht.trans hend, h.symm⟩

/-- **[Bourreau2026Optimal] Theorem 1.1 (p.3) on the integer line**, over the interface of Lemma 3.5:
`care` of Algorithm 5 brings the agents to one node, for every injective labelling, every pair of
starts and orientations and every delay, within `O(D log* l(u))` rounds from the earlier wake-up, for
every node `u` within distance `D` of a start.  Crossings do not count here. -/
theorem line_rendezvous (H : ColouredRuling κ S χ) (hl : Function.Injective l) (D : ℕ)
    (hD : |e 0 - f 0| = D) (u : ℤ) (hu : |u - e 0| ≤ D ∨ |u - f 0| ≤ D) (a b : ℕ)
    (hab : a = 0 ∨ b = 0) :
    ∃ t ≤ 448 * (8 * κ + 128) * (D * logStar1 (l u)),
      careful l (linePos κ S χ l e) (t - a) = careful l (linePos κ S χ l f) (t - b) := by
  obtain ⟨t, ht, h⟩ := careful_meets l (linePos κ S χ l e) (linePos κ S χ l f) hl _
    (fun a b hab => line_meet_or_cross he hf H hl D hD u hu a b hab) a b hab
  exact ⟨t, ht.trans (le_of_eq (by ring)), h⟩

end TwoAgents

/-- The careful walk moves by at most one node in each round. -/
theorem careful_unitStep (l : ℤ → ℕ) {x : ℕ → ℤ} (hx : UnitStep x) : UnitStep (careful l x) := by
  intro t
  obtain ⟨i, j, hj, rfl⟩ : ∃ i j, j < 4 ∧ t = 4 * i + j := ⟨t / 4, t % 4, by omega, by omega⟩
  have h := abs_le.1 (hx i)
  rw [abs_le]
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · rw [add_zero, careful_zero, careful_one]; omega
  · rw [careful_one, careful_two]; omega
  · rw [careful_two, careful_three]; split_ifs <;> omega
  · rw [show 4 * i + 3 + 1 = 4 * (i + 1) by omega, careful_zero, careful_three]; split_ifs <;> omega

end

end MobilityMatters.Survey.Rendezvous.NodeLabels.LineSchedule
