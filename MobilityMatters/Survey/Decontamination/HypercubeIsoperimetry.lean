module

public import MobilityMatters.Survey.Decontamination.HypercubeModel
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Decontamination of the hypercube: the lower bound on the team

Hub task #6906.  Source: [Flocchini2008Hypercubes], Theorem 1, p. 169: "To solve the connected
monotone search problem, `Ω(n/√log n)` agents are required".

**Own proof by a vertex-boundary inequality; the source cites pathwidth and node search.**  At the
first round of the synchronous run with at least `n/2` clean nodes, at most `n/2 + k` nodes are
clean, since a round cleans at most `k` nodes.  Every clean node with a contaminated neighbour is
occupied.  By `hBoundary_ge` there are at least `μ(1-μ) n/√(d+1)` such nodes, where `μ` is the
clean fraction.

| source | Lean name | status |
|---|---|---|
| Theorem 1, p. 169, row `obligation_lb_Flocchini2008Hypercubes_hypercube_0` | `lb_hypercube_0` | PROVED, for every class `programs`, with the constant `11` |
| the explicit bound on the team | `search_team_ge` | PROVED (own statement) |
| a vertex-boundary inequality of the hypercube | `hBoundary_ge` | PROVED (own statement; not Harper's exact theorem) |
| the pathwidth of the hypercube, cited by the source | none | NOT STATED |

The proof uses neither `Monotone` nor `CleanConnected`, so the bound also holds without them.
Solving and failing teams both exist: `exists_solver_of_team` in `HypercubeSweep.lean` gives one
program that solves every instance with a team of at least `2 (n/√log n) + 2`.
-/

namespace MobilityMatters.Survey.Decontamination.Models

open MobilityMatters MobilityMatters.Formalization MobilityMatters.Survey.Decontamination
open MobilityMatters.Schedule MobilityMatters.Assemble.GraphAgents

section Isoperimetry
open Finset
/-- Inner vertex boundary: the nodes of `S` with a neighbour outside `S`. -/
def hBoundary {d : ℕ} (S : Finset (Fin d → Bool)) : Finset (Fin d → Bool) :=
  S.filter fun x => ∃ i, Function.update x i (!x i) ∉ S

/-- The half of `S` with first bit `b`. -/
def hSlice {d : ℕ} (S : Finset (Fin (d+1) → Bool)) (b : Bool) : Finset (Fin d → Bool) :=
  univ.filter fun x => (Fin.cons b x : Fin (d+1) → Bool) ∈ S

theorem card_slices {d : ℕ} (S : Finset (Fin (d+1) → Bool)) :
    S.card = (hSlice S false).card + (hSlice S true).card := by
  classical
  have e := Fin.consEquiv (fun _ : Fin (d+1) => Bool)
  have h : ∀ b, (hSlice S b).card = (S.filter fun x => x 0 = b).card := by
    intro b
    refine card_bij (fun x _ => (Fin.cons b x : Fin (d+1) → Bool)) ?_ ?_ ?_
    · intro x hx; simpa [hSlice] using hx
    · intro x _ y _ hxy; exact (Fin.cons_injective2 hxy).2
    · intro y hy
      obtain ⟨hy, h0⟩ := mem_filter.1 hy
      refine ⟨Fin.tail y, ?_, ?_⟩
      · simp only [hSlice, mem_filter, mem_univ, true_and]; rw [← h0, Fin.cons_self_tail]; exact hy
      · rw [← h0]; exact Fin.cons_self_tail y
  rw [h, h, ← card_union_of_disjoint]
  · congr 1; ext x; cases hx : x 0 <;> simp [hx]
  · rw [disjoint_filter]; intro x _ h1 h2; simp [h1] at h2

theorem hBoundary_slice {d : ℕ} (S : Finset (Fin (d+1) → Bool)) (b : Bool) :
    hBoundary (hSlice S b) ∪ (hSlice S b \ hSlice S (!b)) ⊆ hSlice (hBoundary S) b := by
  intro x hx
  simp only [mem_union, mem_sdiff, hBoundary, hSlice, mem_filter, mem_univ, true_and] at hx ⊢
  rcases hx with ⟨h, i, hi⟩ | ⟨h, h'⟩
  · refine ⟨h, i.succ, ?_⟩
    rw [Fin.cons_succ, ← Fin.cons_update]; exact hi
  · refine ⟨h, 0, ?_⟩
    rw [Fin.cons_zero, Fin.update_cons_zero]; exact h'

/-- The two-point step. -/
theorem two_point {a b c c' A B : ℝ} (ha0 : 0 ≤ b) (hab : b ≤ a) (ha1 : a ≤ 1)
    (hc : 0 ≤ c) (hc' : c' ≤ c * (1 - c ^ 2 / 4))
    (hA : c * (a * (1 - a)) ≤ A) (hA' : a - b ≤ A) (hB : c * (b * (1 - b)) ≤ B) :
    c' * ((a + b) / 2 * (1 - (a + b) / 2)) ≤ (A + B) / 2 := by
  set g := (a + b) / 2 * (1 - (a + b) / 2) with hg
  have g0 : 0 ≤ g := by apply mul_nonneg <;> linarith
  have g1 : g ≤ 1 / 4 := by nlinarith [sq_nonneg ((a + b) / 2 - 1 / 2)]
  have hcg : c' * g ≤ c * (1 - c ^ 2 / 4) * g := mul_le_mul_of_nonneg_right hc' g0
  have hB0 : 0 ≤ B := le_trans (mul_nonneg hc (mul_nonneg ha0 (by linarith))) hB
  set δ := (a - b) / 2 with hδ
  by_cases h : c * g ≤ δ
  · have : 0 ≤ c * c ^ 2 * g := by positivity
    nlinarith
  · push Not at h
    have d0 : 0 ≤ δ := by simp only [hδ]; linarith
    have e : a * (1 - a) + b * (1 - b) = 2 * (g - δ ^ 2) := by simp only [hg, hδ]; ring
    have h1 : c * (g - δ ^ 2) ≤ (A + B) / 2 := by
      have : c * (a * (1 - a)) + c * (b * (1 - b)) = 2 * (c * (g - δ ^ 2)) := by
        rw [← mul_add, e]; ring
      linarith
    have h2 : δ ^ 2 ≤ c ^ 2 * g / 4 := by
      have : δ ^ 2 ≤ (c * g) ^ 2 := pow_le_pow_left₀ d0 h.le 2
      have h3 : (c * g) ^ 2 ≤ c ^ 2 * g / 4 := by
        have := mul_le_mul_of_nonneg_left g1 (mul_nonneg (sq_nonneg c) g0)
        nlinarith
      linarith
    have := mul_le_mul_of_nonneg_left h2 hc
    nlinarith

theorem coef_step (d : ℕ) : 1 / √((d + 1 : ℕ) + 1 : ℝ) ≤
    1 / √((d : ℝ) + 1) * (1 - (1 / √((d : ℝ) + 1)) ^ 2 / 4) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : (0 : ℝ) < d + 1 := by linarith
  have h2 : (0 : ℝ) < (d + 1 : ℕ) + 1 := by push_cast; linarith
  rw [div_pow, one_pow, Real.sq_sqrt h1.le]
  have hp : (0 : ℝ) ≤ 1 - 1 / ((d : ℝ) + 1) / 4 := by
    have : 1 / ((d : ℝ) + 1) ≤ 1 := by rw [div_le_one h1]; linarith
    linarith
  rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / √((d + 1 : ℕ) + 1 : ℝ)),
    ← abs_of_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 1 / √((d : ℝ) + 1)) hp)]
  apply sq_le_sq.1
  rw [mul_pow, div_pow, div_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
  push_cast
  rw [one_pow, div_le_iff₀ (by linarith)]
  field_simp
  nlinarith [mul_nonneg hd hd, mul_nonneg hd (mul_nonneg hd hd)]

/-- **Vertex isoperimetry of the hypercube**, by induction on the dimension. -/
theorem hBoundary_ge : ∀ {d : ℕ} (S : Finset (Fin d → Bool)),
    1 / √((d : ℝ) + 1) * ((S.card / 2 ^ d : ℝ) * (1 - S.card / 2 ^ d)) ≤ (hBoundary S).card / 2 ^ d
  | 0, S => by
    have h : S.card ≤ 1 := by simpa using card_le_univ S
    have : (S.card : ℝ) = 0 ∨ (S.card : ℝ) = 1 := by
      interval_cases S.card <;> simp
    rcases this with h | h <;> simp [h]
  | d + 1, S => by
    have key : ∀ b, (hSlice S (!b)).card ≤ (hSlice S b).card →
        1 / √((d + 1 : ℕ) + 1 : ℝ) *
          ((S.card / 2 ^ (d + 1) : ℝ) * (1 - S.card / 2 ^ (d + 1))) ≤
          (hBoundary S).card / 2 ^ (d + 1) := by
      intro b hb
      have p : (0 : ℝ) < 2 ^ d := by positivity
      have s1 : S.card = (hSlice S b).card + (hSlice S (!b)).card := by
        rw [card_slices S]; cases b <;> simp [add_comm]
      have s2 : (hBoundary S).card =
          (hSlice (hBoundary S) b).card + (hSlice (hBoundary S) (!b)).card := by
        rw [card_slices (hBoundary S)]; cases b <;> simp [add_comm]
      have c1 : (hBoundary (hSlice S b)).card ≤ (hSlice (hBoundary S) b).card :=
        card_le_card (subset_union_left.trans (hBoundary_slice S b))
      have c2 : (hSlice S b).card ≤ (hSlice (hBoundary S) b).card + (hSlice S (!b)).card := by
        have h1 := card_le_card (subset_union_right.trans (hBoundary_slice S b))
        have h2 := le_card_sdiff (hSlice S (!b)) (hSlice S b)
        omega
      have c3 : (hBoundary (hSlice S (!b))).card ≤ (hSlice (hBoundary S) (!b)).card :=
        card_le_card (subset_union_left.trans (hBoundary_slice S (!b)))
      have u : (hSlice S b).card ≤ 2 ^ d := by simpa using card_le_univ (hSlice S b)
      have := two_point (a := (hSlice S b).card / 2 ^ d) (b := (hSlice S (!b)).card / 2 ^ d)
        (A := (hSlice (hBoundary S) b).card / 2 ^ d) (B := (hSlice (hBoundary S) (!b)).card / 2 ^ d)
        (by positivity) (by gcongr) (by rw [div_le_one p]; exact_mod_cast u)
        (by positivity) (coef_step d)
        ((hBoundary_ge (hSlice S b)).trans (by gcongr))
        (by rw [← sub_div]; gcongr; rw [sub_le_iff_le_add]; exact_mod_cast c2)
        ((hBoundary_ge (hSlice S (!b))).trans (by gcongr))
      have e1 : (S.card : ℝ) / 2 ^ (d + 1) =
          ((hSlice S b).card / 2 ^ d + (hSlice S (!b)).card / 2 ^ d) / 2 := by
        rw [s1]; push_cast; field_simp; ring
      have e2 : ((hBoundary S).card : ℝ) / 2 ^ (d + 1) =
          ((hSlice (hBoundary S) b).card / 2 ^ d +
            (hSlice (hBoundary S) (!b)).card / 2 ^ d) / 2 := by
        rw [s2]; push_cast; field_simp; ring
      rw [e1, e2]; exact this
    rcases le_total (hSlice S true).card (hSlice S false).card with h | h
    · exact key false (by simpa using h)
    · exact key true (by simpa using h)


end Isoperimetry

open Classical in
/-- **The search bound**: a team that solves the instance has at least `(3/16) n / √(d+1)` agents,
or at least `n/4`.  No monotonicity or connectedness is used. -/
theorem search_team_ge (A : HAlgo) (w : HWorld) (h : HSolves A w) :
    (2 : ℝ) ^ w.d ≤ 4 * w.k ∨ 3 / 16 * (2 : ℝ) ^ w.d / √((w.d : ℝ) + 1) ≤ w.k := by
  let σ : RoundSchedule (Fin w.k) := fun _ => Set.univ
  have hσ : σ.Fair := fun a t => ⟨t, le_rfl, trivial⟩
  let S : ℕ → Finset (HNode w.d) := fun t => Finset.univ.filter fun x => x ∉ hCont A w σ t
  let O : ℕ → Finset (HNode w.d) := fun t => Finset.univ.image fun a => (hRun A w σ t a).1
  have hO : ∀ t, (O t).card ≤ w.k := fun t => Finset.card_image_le.trans (by simp)
  have hmem : ∀ t x, x ∈ O t ↔ x ∈ Set.range fun a => (hRun A w σ t a).1 := fun t x => by simp [O]
  obtain ⟨T, hT⟩ := ((goal_iff _ _).1 (h σ hσ).1).2.2
  have hT' : hCont A w σ T = ∅ := hT
  have hex : ∃ t, 2 ^ w.d ≤ 2 * (S t).card := ⟨T, by simp [S, hT']⟩
  have hlow : 2 ^ w.d ≤ 2 * (S (Nat.find hex)).card := Nat.find_spec hex
  set t := Nat.find hex with ht
  have hup : 2 * (S t).card ≤ 2 ^ w.d + 2 * w.k := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · have : (S t).card ≤ w.k := by
        refine le_trans (Finset.card_le_card fun x hx => ?_) (hO 0)
        rw [hmem]; rw [h0] at hx; simpa [S, hCont] using hx
      have := Nat.zero_le (2 ^ w.d)
      omega
    · have hm := Nat.find_min hex (m := t - 1) (by omega)
      have : (S t).card ≤ (S (t - 1)).card + (O t).card := by
        refine le_trans (Finset.card_le_card fun x hx => ?_) (Finset.card_union_le _ _)
        by_cases hx' : x ∈ hCont A w σ (t - 1)
        · refine Finset.mem_union_right _ ((hmem t x).2 ?_)
          have := new_clean_occ A w σ (t - 1) x hx'
          rw [Nat.sub_add_cancel h0] at this
          exact this (by simpa [S] using hx)
        · exact Finset.mem_union_left _ (by simpa [S] using hx')
      have := hO t
      omega
  have hB : (hBoundary (S t)).card ≤ w.k := by
    refine le_trans (Finset.card_le_card fun x hx => ?_) (hO t)
    simp only [hBoundary, S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
    obtain ⟨hx, i, hi⟩ := hx
    exact (hmem t x).2 (boundary_occ A w σ t x hx i hi)
  by_cases hk : (2 : ℝ) ^ w.d ≤ 4 * w.k
  · exact Or.inl hk
  right
  push Not at hk
  have p : (0 : ℝ) < 2 ^ w.d := by positivity
  have hlow' : (2 : ℝ) ^ w.d ≤ 2 * (S t).card := by exact_mod_cast hlow
  have hup' : 2 * ((S t).card : ℝ) ≤ 2 ^ w.d + 2 * w.k := by exact_mod_cast hup
  have hB' : ((hBoundary (S t)).card : ℝ) ≤ w.k := by exact_mod_cast hB
  have iso := hBoundary_ge (S t)
  set μ : ℝ := (S t).card / 2 ^ w.d with hμ
  have m1 : 1 / 2 ≤ μ := by rw [hμ, le_div_iff₀ p]; linarith
  have m2 : μ ≤ 3 / 4 := by rw [hμ, div_le_iff₀ p]; linarith
  have m3 : 3 / 16 ≤ μ * (1 - μ) := by nlinarith
  have q : 0 ≤ 1 / √((w.d : ℝ) + 1) := by positivity
  have i2 := (mul_le_mul_of_nonneg_left m3 q).trans iso
  rw [le_div_iff₀ p] at i2
  calc 3 / 16 * (2 : ℝ) ^ w.d / √((w.d : ℝ) + 1)
      = 1 / √((w.d : ℝ) + 1) * (3 / 16) * 2 ^ w.d := by ring
    _ ≤ _ := i2
    _ ≤ _ := hB'

theorem sqrt_succ_le (d : ℕ) (hd : 0 < d) : √((d : ℝ) + 1) ≤ 2 * Nat.sqrt d := by
  apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 := Nat.succ_le_succ_sqrt d
  have h2 : 1 ≤ Nat.sqrt d := Nat.sqrt_pos.2 hd
  have : d + 1 ≤ (2 * Nat.sqrt d) ^ 2 := by
    have : d.succ ≤ (Nat.sqrt d + 1) * (Nat.sqrt d + 1) := h1
    nlinarith
  exact_mod_cast this

/-- **The lower row, for every class of programs.** -/
theorem lb_hypercube_0 (programs : model_hypercube.Algo → Prop) :
    Claims.decontamination.obligation_lb_Flocchini2008Hypercubes_hypercube_0
      model_hypercube model_hypercube_assumptions programs := by
  refine ⟨11, by omega, fun alg w _ hlt hsol => ?_⟩
  have hsol' : HSolves alg.1 w := hsol
  have hlt' : 11 * w.k < 2 ^ w.d / Nat.sqrt (Nat.log2 (2 ^ w.d)) := hlt
  rw [Nat.log2_two_pow] at hlt'
  rcases Nat.eq_zero_or_pos w.d with h0 | h0
  · simp [h0] at hlt'
  have s1 : 0 < Nat.sqrt w.d := Nat.sqrt_pos.2 h0
  rcases search_team_ge alg.1 w hsol' with h | h
  · have h' : 2 ^ w.d ≤ 4 * w.k := by exact_mod_cast h
    have := Nat.div_le_self (2 ^ w.d) (Nat.sqrt w.d)
    omega
  · have hp : (0 : ℝ) < √((w.d : ℝ) + 1) := by positivity
    rw [div_le_iff₀ hp] at h
    have h2 := mul_le_mul_of_nonneg_left (sqrt_succ_le w.d h0) (Nat.cast_nonneg (α := ℝ) w.k)
    have h3 : (3 : ℝ) * 2 ^ w.d ≤ 32 * (w.k * Nat.sqrt w.d) := by linarith
    have h4 : 3 * 2 ^ w.d ≤ 32 * (w.k * Nat.sqrt w.d) := by exact_mod_cast h3
    have h5 := (Nat.le_div_iff_mul_le s1).1 hlt'.le
    have h6 : 0 < 2 ^ w.d := by positivity
    nlinarith

end MobilityMatters.Survey.Decontamination.Models
