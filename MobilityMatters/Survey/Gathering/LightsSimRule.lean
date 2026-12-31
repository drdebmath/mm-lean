module

public import MobilityMatters.Survey.Gathering.ThreeColourContraction
public import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

/-!
# The three-colour rule gathers under unfair SSYNC, for every team

`proof/gathering-lights-async.md`, §3.  The rule `R` of the library's three-colour witness
(`ThreeColourPhases.globalRule`), read for `n` robots on the global configuration, the colour
supports including the robot itself:

* a C robot exists: C robots stay; the others keep their colour and go to the centre of the
  C points;
* no C, no B: become B;  no C, no A: become A and go to the centre of the occupied points;
* A and B, no C: B robots stay; an A robot at the centre of the B points becomes C, any other A
  robot goes there.

**Unfair SSYNC** ([Nakai2021Asynchronous] §2.3): in every round the adversary activates a
nonempty set of *enabled* robots (robots whose rule changes their colour or position), every
activated robot sees the same configuration, and every move may be cut (`stopPoint … 1`).  The
theorem `unfair_gathers`: every such run is gathered from some round on.  The potential is
lexicographic: (0, `Σ_{non-C} ⌈dist⌉` to the C point), (1, `Σ_A ⌈dist⌉` to the centre of the B
points), (2, `2⌈diam⌉ + [all A]`).
-/

namespace MobilityMatters.Survey.Gathering.LightsSim

open Classical MobilityMatters.Plane
open MobilityMatters.Variants.Gathering.ThreeColourWitness
open MobilityMatters.Survey.Gathering.ThreeColourGeometry

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-- A global configuration of `n` robots: position and colour (A = 0, B = 1, C = 2). -/
abbrev Cfg (n : ℕ) := Fin n → P × Fin 3

def cA : Fin 3 := 0
def cB : Fin 3 := 1
def cC : Fin 3 := 2

/-- The points occupied by robots of colour `k`. -/
noncomputable def supp (c : Cfg n) (k : Fin 3) : Finset P :=
  (Finset.univ.filter fun i => (c i).2 = k).image fun i => (c i).1

/-- The occupied points. -/
noncomputable def occ (c : Cfg n) : Finset P := Finset.univ.image fun i => (c i).1

/-- **The rule** (new colour, destination; global coordinates). -/
noncomputable def rule (c : Cfg n) (i : Fin n) : Fin 3 × P :=
  if (supp c cC).Nonempty then
    (if (c i).2 = cC then ((c i).2, (c i).1) else ((c i).2, centre (supp c cC)))
  else if supp c cB = ∅ then (cB, (c i).1)
  else if supp c cA = ∅ then (cA, centre (occ c))
  else if (c i).2 = cB then (cB, (c i).1)
  else if (c i).1 = centre (supp c cB) then (cC, (c i).1)
  else (cA, centre (supp c cB))

/-- Robot `i` is **enabled**: the rule changes its colour or its position. -/
def En (c : Cfg n) (i : Fin n) : Prop := rule c i ≠ ((c i).2, (c i).1)

/-- **One unfair-SSYNC round**: the robots of `X` apply the rule, their moves cut by `τ`. -/
noncomputable def step (c : Cfg n) (X : Set (Fin n)) (τ : Fin n → ℝ) : Cfg n := fun i =>
  if i ∈ X then (stopPoint (c i).1 (rule c i).2 (τ i) 1, (rule c i).1) else c i

/-- All robots on one point. -/
def Gathered (c : Cfg n) : Prop := ∀ i j, (c i).1 = (c j).1

/-- The C robots share one point. -/
def Good (c : Cfg n) : Prop := ∀ i j, (c i).2 = cC → (c j).2 = cC → (c i).1 = (c j).1

/-! ## Supports -/

theorem mem_supp {c : Cfg n} {k : Fin 3} {x : P} :
    x ∈ supp c k ↔ ∃ i, (c i).2 = k ∧ (c i).1 = x := by
  simp [supp]

theorem supp_nonempty {c : Cfg n} {k : Fin 3} : (supp c k).Nonempty ↔ ∃ i, (c i).2 = k := by
  constructor
  · rintro ⟨x, hx⟩; obtain ⟨i, hi, -⟩ := mem_supp.1 hx; exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩; exact ⟨_, mem_supp.2 ⟨i, hi, rfl⟩⟩

theorem supp_empty {c : Cfg n} {k : Fin 3} : supp c k = ∅ ↔ ∀ i, (c i).2 ≠ k := by
  rw [← Finset.not_nonempty_iff_eq_empty, supp_nonempty]; push_neg; rfl

theorem fin3_cases (k : Fin 3) : k = cA ∨ k = cB ∨ k = cC := by
  fin_cases k <;> simp [cA, cB, cC]

theorem cA_ne_cB : cA ≠ cB := by decide
theorem cA_ne_cC : cA ≠ cC := by decide
theorem cB_ne_cC : cB ≠ cC := by decide

/-- With a single C point `g`, the centre of the C points is `g`. -/
theorem centre_supp_C {c : Cfg n} (hG : Good c) {i : Fin n} (hi : (c i).2 = cC) :
    centre (supp c cC) = (c i).1 := by
  have : supp c cC = {(c i).1} := by
    ext x
    simp only [mem_supp, Finset.mem_singleton]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hG j i hj hi
    · rintro rfl; exact ⟨i, hi, rfl⟩
  rw [this, centre_singleton]

/-! ## The rule, branch by branch -/

theorem rule_C_C {c : Cfg n} {i : Fin n} (hC : ∃ j, (c j).2 = cC) (hi : (c i).2 = cC) :
    rule c i = ((c i).2, (c i).1) := by
  simp [rule, supp_nonempty.2 hC, hi]

theorem rule_C_other {c : Cfg n} {i : Fin n} (hC : ∃ j, (c j).2 = cC) (hi : (c i).2 ≠ cC) :
    rule c i = ((c i).2, centre (supp c cC)) := by
  simp [rule, supp_nonempty.2 hC, hi]

theorem rule_allA {c : Cfg n} (hA : ∀ j, (c j).2 = cA) (i : Fin n) :
    rule c i = (cB, (c i).1) := by
  have hC : ¬ (supp c cC).Nonempty := by
    rw [supp_nonempty]; rintro ⟨j, hj⟩; rw [hA j] at hj; exact cA_ne_cC hj
  have hB : supp c cB = ∅ := supp_empty.2 fun j h => cA_ne_cB ((hA j).symm.trans h)
  simp [rule, hC, hB]

theorem rule_allB {c : Cfg n} (hB : ∀ j, (c j).2 = cB) (hn : 0 < n) (i : Fin n) :
    rule c i = (cA, centre (occ c)) := by
  have hC : ¬ (supp c cC).Nonempty := by
    rw [supp_nonempty]; rintro ⟨j, hj⟩; rw [hB j] at hj; exact cB_ne_cC hj
  have hB' : supp c cB ≠ ∅ := by
    rw [Ne, supp_empty]; push_neg; exact ⟨⟨0, hn⟩, hB _⟩
  have hA : supp c cA = ∅ := supp_empty.2 fun j h => cA_ne_cB (h.symm.trans (hB j))
  simp [rule, hC, hB', hA]

/-- The mixed phase: both A and B, no C. -/
def Mixed (c : Cfg n) : Prop :=
  (∃ j, (c j).2 = cA) ∧ (∃ j, (c j).2 = cB) ∧ ∀ j, (c j).2 ≠ cC

theorem rule_mixed {c : Cfg n} (hM : Mixed c) (i : Fin n) :
    rule c i = if (c i).2 = cB then (cB, (c i).1)
      else if (c i).1 = centre (supp c cB) then (cC, (c i).1)
      else (cA, centre (supp c cB)) := by
  obtain ⟨hA, hB, hC⟩ := hM
  have hC' : ¬ (supp c cC).Nonempty := by rw [supp_nonempty]; rintro ⟨j, hj⟩; exact hC j hj
  have hB' : supp c cB ≠ ∅ := by rw [Ne, supp_empty]; push_neg; exact hB
  have hA' : supp c cA ≠ ∅ := by rw [Ne, supp_empty]; push_neg; exact hA
  simp only [rule, hC', hB', hA', if_false]

/-! ## Moves -/

theorem dist_stopPoint_le (p g : P) (τ : ℝ) :
    dist (stopPoint p g τ 1) g ≤ max (dist p g - 1) 0 := by
  have hseg := stopPoint_mem_segment p g τ 1
  have hsum := dist_add_dist_of_mem_segment hseg
  rcases stopPoint_reaches_or_far p g τ 1 with h | h
  · rw [h, dist_self]; exact le_max_right _ _
  · exact le_max_of_le_left (by linarith)

theorem ceil_drop {d d' : ℝ} (hd : 0 < d) (h : d' ≤ max (d - 1) 0) (h0 : 0 ≤ d') :
    ⌈d'⌉₊ < ⌈d⌉₊ := by
  have hpos : 0 < ⌈d⌉₊ := Nat.ceil_pos.2 hd
  rcases le_total (d - 1) 0 with h1 | h1
  · rw [max_eq_right h1] at h
    have : d' = 0 := le_antisymm h h0
    rw [this, Nat.ceil_zero]; exact hpos
  · rw [max_eq_left h1] at h
    have h2 : ⌈d'⌉₊ ≤ ⌈d - 1⌉₊ := Nat.ceil_mono h
    rw [Nat.ceil_sub_one] at h2
    omega

theorem ceil_drop_le {d d' : ℝ} (h : d' ≤ max (d - 1) 0) : ⌈d'⌉₊ ≤ ⌈d⌉₊ := by
  rcases le_total (d - 1) 0 with h1 | h1
  · rw [max_eq_right h1] at h
    rw [Nat.ceil_eq_zero.2 h]; exact Nat.zero_le _
  · rw [max_eq_left h1] at h
    exact Nat.ceil_mono (by linarith)

theorem stopPoint_self' (p : P) (τ : ℝ) : stopPoint p p τ 1 = p :=
  stopPoint_eq_target_of_dist_le one_pos (by simp)

/-! ## The invariant `Good` -/

theorem step_of_not_mem {c : Cfg n} {X : Set (Fin n)} {τ : Fin n → ℝ} {i : Fin n} (hi : i ∉ X) :
    step c X τ i = c i := by simp [step, hi]

theorem step_of_mem {c : Cfg n} {X : Set (Fin n)} {τ : Fin n → ℝ} {i : Fin n} (hi : i ∈ X) :
    step c X τ i = (stopPoint (c i).1 (rule c i).2 (τ i) 1, (rule c i).1) := by simp [step, hi]

theorem step_col_C_phase {c : Cfg n} (hC : ∃ j, (c j).2 = cC) (X : Set (Fin n)) (τ : Fin n → ℝ)
    (i : Fin n) : (step c X τ i).2 = (c i).2 := by
  by_cases hi : i ∈ X
  · rw [step_of_mem hi]
    by_cases hc : (c i).2 = cC
    · rw [rule_C_C hC hc]
    · rw [rule_C_other hC hc]
  · rw [step_of_not_mem hi]

theorem good_step {c : Cfg n} (hG : Good c) (X : Set (Fin n)) (τ : Fin n → ℝ) :
    Good (step c X τ) := by
  by_cases hC : ∃ j, (c j).2 = cC
  · -- C phase: the C robots keep their colour and place
    have hcol := step_col_C_phase hC X τ
    have hpos : ∀ i, (c i).2 = cC → (step c X τ i).1 = (c i).1 := by
      intro i hi
      by_cases hx : i ∈ X
      · rw [step_of_mem hx, rule_C_C hC hi]; exact stopPoint_self' _ _
      · rw [step_of_not_mem hx]
    intro i j hi hj
    rw [hcol] at hi hj
    rw [hpos i hi, hpos j hj]; exact hG i j hi hj
  · push_neg at hC
    -- a new C robot is an A robot at the centre of the B points, staying there
    have key : ∀ i, (step c X τ i).2 = cC → (step c X τ i).1 = centre (supp c cB) := by
      intro i hi
      by_cases hx : i ∈ X
      · rw [step_of_mem hx] at hi ⊢
        simp only [rule, show ¬ (supp c cC).Nonempty from by
          rw [supp_nonempty]; rintro ⟨j, hj⟩; exact hC j hj, if_false] at hi ⊢
        split_ifs at hi ⊢ with h1 h2 h3 h4 <;> simp_all [cA, cB, cC, stopPoint_self']
      · rw [step_of_not_mem hx] at hi; exact absurd hi (hC i)
    intro i j hi hj
    rw [key i hi, key j hj]

/-! ## Gathered configurations are closed -/

theorem rule_dest_gathered {c : Cfg n} (hg : Gathered c) (hG : Good c) (i : Fin n) :
    (rule c i).2 = (c i).1 := by
  have hcen : ∀ k, (supp c k).Nonempty → centre (supp c k) = (c i).1 := by
    intro k hk
    have : supp c k = {(c i).1} := by
      ext x; simp only [mem_supp, Finset.mem_singleton]
      constructor
      · rintro ⟨j, -, rfl⟩; exact hg j i
      · rintro rfl; obtain ⟨j, hj⟩ := supp_nonempty.1 hk; exact ⟨j, hj, hg j i⟩
    rw [this, centre_singleton]
  have hocc : centre (occ c) = (c i).1 := by
    have : occ c = {(c i).1} := by
      ext x; simp only [occ, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨j, rfl⟩; exact hg j i
      · rintro rfl; exact ⟨i, rfl⟩
    rw [this, centre_singleton]
  unfold rule
  split_ifs with h1 h2 h3 h4 h5 h6
  · rfl
  · exact hcen _ h1
  · rfl
  · exact hocc
  · rfl
  · rfl
  · exact hcen _ (by rw [Finset.nonempty_iff_ne_empty]; exact h3)

theorem step_pos_of_gathered {c : Cfg n} (hg : Gathered c) (hG : Good c) (X : Set (Fin n))
    (τ : Fin n → ℝ) (i : Fin n) : (step c X τ i).1 = (c i).1 := by
  by_cases hx : i ∈ X
  · rw [step_of_mem hx, rule_dest_gathered hg hG]; exact stopPoint_self' _ _
  · rw [step_of_not_mem hx]

theorem gathered_step {c : Cfg n} (hg : Gathered c) (hG : Good c) (X : Set (Fin n))
    (τ : Fin n → ℝ) : Gathered (step c X τ) := by
  have hp : ∀ i, (step c X τ i).1 = (c i).1 := by
    intro i
    by_cases hx : i ∈ X
    · rw [step_of_mem hx, rule_dest_gathered hg hG]; exact stopPoint_self' _ _
    · rw [step_of_not_mem hx]
  intro i j; rw [hp, hp]; exact hg i j

/-! ## The potential -/

theorem diamN_exists (c : Cfg n) : ∃ N : ℕ, ∀ i j, dist (c i).1 (c j).1 ≤ N := by
  have h : ∀ i j, ∃ N : ℕ, dist (c i).1 (c j).1 ≤ (N : ℝ) := fun i j => by
    obtain ⟨N, hN⟩ := exists_nat_gt (dist (c i).1 (c j).1); exact ⟨N, hN.le⟩
  choose N hN using h
  refine ⟨Finset.univ.sup (fun i => Finset.univ.sup (N i)), fun i j => (hN i j).trans ?_⟩
  exact_mod_cast (Finset.le_sup (f := N i) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun i => Finset.univ.sup (N i)) (Finset.mem_univ i))

/-- The least natural bound on the pairwise distances. -/
noncomputable def diamN (c : Cfg n) : ℕ := Nat.find (diamN_exists c)

theorem diamN_spec (c : Cfg n) (i j : Fin n) : dist (c i).1 (c j).1 ≤ diamN c :=
  Nat.find_spec (diamN_exists c) i j

theorem diamN_le {c : Cfg n} {N : ℕ} (h : ∀ i j, dist (c i).1 (c j).1 ≤ N) : diamN c ≤ N :=
  Nat.find_min' (diamN_exists c) h

theorem diamN_pos {c : Cfg n} (h : ¬ Gathered c) : 0 < diamN c := by
  by_contra h0
  push_neg at h0
  apply h
  intro i j
  have := diamN_spec c i j
  rw [Nat.le_zero.1 h0] at this
  exact dist_le_zero.1 (by simpa using this)

/-- The rank and the value of the potential. -/
noncomputable def pot (c : Cfg n) : ℕ ×ₗ ℕ :=
  if hC : ∃ j, (c j).2 = cC then
    toLex (0, ∑ i ∈ Finset.univ.filter (fun i => (c i).2 ≠ cC),
      ⌈dist (c i).1 (c (Classical.choose hC)).1⌉₊)
  else if Mixed c then
    toLex (1, ∑ i ∈ Finset.univ.filter (fun i => (c i).2 = cA),
      ⌈dist (c i).1 (centre (supp c cB))⌉₊)
  else toLex (2, 2 * diamN c + if ∀ j, (c j).2 = cA then 1 else 0)

/-- Without C and not mixed, the colours are all A or all B. -/
theorem lexR {a b b' : ℕ} (h : b < b') : toLex (a, b) < toLex (a, b') :=
  Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, h⟩)

theorem lexL {a a' b b' : ℕ} (h : a < a') : toLex (a, b) < toLex (a', b') :=
  Prod.Lex.toLex_lt_toLex.2 (Or.inl h)

theorem homog {c : Cfg n} (hC : ¬ ∃ j, (c j).2 = cC) (hM : ¬ Mixed c) :
    (∀ j, (c j).2 = cA) ∨ (∀ j, (c j).2 = cB) := by
  push_neg at hC
  by_contra h
  push_neg at h
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  apply hM
  refine ⟨⟨b, ?_⟩, ⟨a, ?_⟩, hC⟩
  · rcases fin3_cases (c b).2 with h | h | h
    · exact h
    · exact absurd h hb
    · exact absurd h (hC b)
  · rcases fin3_cases (c a).2 with h | h | h
    · exact absurd h ha
    · exact h
    · exact absurd h (hC a)

theorem sum_drop {s : Finset (Fin n)} {f g : Fin n → ℕ} (hle : ∀ i ∈ s, g i ≤ f i)
    {i₀ : Fin n} (hi₀ : i₀ ∈ s) (hlt : g i₀ < f i₀) : ∑ i ∈ s, g i < ∑ i ∈ s, f i :=
  Finset.sum_lt_sum hle ⟨i₀, hi₀, hlt⟩

/-- **The potential drops in every round that is not at a gathered configuration.** -/
theorem pot_drop {c : Cfg n} (hn : 0 < n) (hG : Good c) (hng : ¬ Gathered c) {X : Set (Fin n)}
    (hX : X.Nonempty) (hXe : ∀ i ∈ X, En c i) (τ : Fin n → ℝ) :
    pot (step c X τ) < pot c := by
  set c' := step c X τ with hc'
  by_cases hC : ∃ j, (c j).2 = cC
  · -- C phase
    obtain ⟨g₀, hg₀⟩ := id hC
    have hcol : ∀ i, (c' i).2 = (c i).2 := step_col_C_phase ⟨g₀, hg₀⟩ X τ
    have hC' : ∃ j, (c' j).2 = cC := ⟨g₀, by rw [hcol]; exact hg₀⟩
    have hgpt : ∀ j, (c j).2 = cC → (c j).1 = (c g₀).1 := fun j hj => hG j g₀ hj hg₀
    have hcen : centre (supp c cC) = (c g₀).1 := centre_supp_C hG hg₀
    have hpC : ∀ j, (c j).2 = cC → (c' j).1 = (c j).1 := by
      intro j hj
      by_cases hx : j ∈ X
      · rw [hc', step_of_mem hx, rule_C_C ⟨g₀, hg₀⟩ hj]; exact stopPoint_self' _ _
      · rw [hc', step_of_not_mem hx]
    have hch : (c' (Classical.choose hC')).1 = (c g₀).1 := by
      have h1 := Classical.choose_spec hC'
      rw [hcol] at h1
      rw [hpC _ h1, hgpt _ h1]
    have hch0 : (c (Classical.choose hC)).1 = (c g₀).1 := hgpt _ (Classical.choose_spec hC)
    unfold pot
    rw [dif_pos hC', dif_pos hC]
    apply lexR
    rw [hch, hch0]
    simp_rw [hcol]
    obtain ⟨x, hx⟩ := hX
    have hxe := hXe x hx
    have hxC : (c x).2 ≠ cC := by
      intro h; apply hxe; exact rule_C_C ⟨g₀, hg₀⟩ h
    have hd : ∀ i, (c i).2 ≠ cC → i ∈ X →
        dist (c' i).1 (c g₀).1 ≤ max (dist (c i).1 (c g₀).1 - 1) 0 := by
      intro i hi hx
      rw [hc', step_of_mem hx, rule_C_other ⟨g₀, hg₀⟩ hi, hcen]
      exact dist_stopPoint_le _ _ _
    have hpos : 0 < dist (c x).1 (c g₀).1 := by
      rw [dist_pos]; intro h; apply hxe
      rw [rule_C_other ⟨g₀, hg₀⟩ hxC, hcen, h]
    refine sum_drop (fun i hi => ?_) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxC⟩)
      (ceil_drop hpos (hd x hxC hx) dist_nonneg)
    have hi' := (Finset.mem_filter.1 hi).2
    by_cases hxi : i ∈ X
    · exact (ceil_drop_le (hd i hi' hxi))
    · rw [hc', step_of_not_mem hxi]
  · by_cases hM : Mixed c
    · -- mixed phase
      have hr := rule_mixed hM
      obtain ⟨x, hx⟩ := hX
      have hxe := hXe x hx
      have hxA : (c x).2 = cA := by
        rcases fin3_cases (c x).2 with h | h | h
        · exact h
        · exfalso; apply hxe; rw [hr, if_pos h, h]
        · exact absurd ⟨x, h⟩ hC
      by_cases hnew : ∃ i ∈ X, (c i).2 = cA ∧ (c i).1 = centre (supp c cB)
      · -- a C robot appears: rank 0
        obtain ⟨i, hi, hiA, hic⟩ := hnew
        have hC' : ∃ j, (c' j).2 = cC := ⟨i, by
          rw [hc', step_of_mem hi, hr, if_neg (by rw [hiA]; exact cA_ne_cB), if_pos hic]⟩
        unfold pot
        rw [dif_pos hC', dif_neg hC, if_pos hM]
        exact lexL (by norm_num)
      · push_neg at hnew
        -- still mixed, the A robots closer to the centre of the B points
        have hcolB : ∀ j, (c' j).2 = cB ↔ (c j).2 = cB := by
          intro j
          by_cases hj : j ∈ X
          · rw [hc', step_of_mem hj, hr]
            by_cases hb : (c j).2 = cB
            · simp [hb]
            · have hjA : (c j).2 = cA := by
                rcases fin3_cases (c j).2 with h | h | h
                · exact h
                · exact absurd h hb
                · exact absurd ⟨j, h⟩ hC
              rw [if_neg hb, if_neg (hnew j hj hjA)]; simp [hb, cA_ne_cB]
          · rw [hc', step_of_not_mem hj]
        have hcolA : ∀ j, (c' j).2 = (c j).2 := by
          intro j
          by_cases hj : j ∈ X
          · rw [hc', step_of_mem hj, hr]
            by_cases hb : (c j).2 = cB
            · simp [hb]
            · have hjA : (c j).2 = cA := by
                rcases fin3_cases (c j).2 with h | h | h
                · exact h
                · exact absurd h hb
                · exact absurd ⟨j, h⟩ hC
              rw [if_neg hb, if_neg (hnew j hj hjA)]; simp [hjA]
          · rw [hc', step_of_not_mem hj]
        have hposB : ∀ j, (c j).2 = cB → (c' j).1 = (c j).1 := by
          intro j hb
          by_cases hj : j ∈ X
          · rw [hc', step_of_mem hj, hr, if_pos hb]; exact stopPoint_self' _ _
          · rw [hc', step_of_not_mem hj]
        have hsuppB : supp c' cB = supp c cB := by
          ext y; simp only [mem_supp]
          constructor
          · rintro ⟨j, hj, rfl⟩; rw [hcolA] at hj; exact ⟨j, hj, (hposB j hj).symm⟩
          · rintro ⟨j, hj, rfl⟩; exact ⟨j, by rw [hcolA]; exact hj, hposB j hj⟩
        have hC' : ¬ ∃ j, (c' j).2 = cC := by
          rintro ⟨j, hj⟩; rw [hcolA] at hj; exact hC ⟨j, hj⟩
        have hM' : Mixed c' := by
          obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hc⟩ := hM
          exact ⟨⟨a, by rw [hcolA]; exact ha⟩, ⟨b, by rw [hcolA]; exact hb⟩,
            fun j => by rw [hcolA]; exact hc j⟩
        unfold pot
        rw [dif_neg hC', dif_neg hC, if_pos hM', if_pos hM]
        apply lexR
        simp_rw [hcolA, hsuppB]
        have hd : ∀ i, (c i).2 = cA → i ∈ X →
            dist (c' i).1 (centre (supp c cB)) ≤ max (dist (c i).1 (centre (supp c cB)) - 1) 0 := by
          intro i hi hx
          rw [hc', step_of_mem hx, hr, if_neg (by rw [hi]; exact cA_ne_cB), if_neg (hnew i hx hi)]
          exact dist_stopPoint_le _ _ _
        have hpos : 0 < dist (c x).1 (centre (supp c cB)) := by
          rw [dist_pos]; exact hnew x hx hxA
        refine sum_drop (fun i hi => ?_) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxA⟩)
          (ceil_drop hpos (hd x hxA hx) dist_nonneg)
        have hi' := (Finset.mem_filter.1 hi).2
        by_cases hxi : i ∈ X
        · exact ceil_drop_le (hd i hi' hxi)
        · rw [hc', step_of_not_mem hxi]
    · -- homogeneous
      rcases homog hC hM with hA | hB
      · -- all A: the activated robots turn B
        have hcol : ∀ j, (c' j).2 = if j ∈ X then cB else cA := by
          intro j
          by_cases hj : j ∈ X
          · rw [hc', step_of_mem hj, rule_allA hA, if_pos hj]
          · rw [hc', step_of_not_mem hj, if_neg hj, hA]
        have hpos : ∀ j, (c' j).1 = (c j).1 := by
          intro j
          by_cases hj : j ∈ X
          · rw [hc', step_of_mem hj, rule_allA hA]; exact stopPoint_self' _ _
          · rw [hc', step_of_not_mem hj]
        have hC' : ¬ ∃ j, (c' j).2 = cC := by
          rintro ⟨j, hj⟩; rw [hcol] at hj; split_ifs at hj <;> simp [cA, cB, cC] at hj
        unfold pot
        rw [dif_neg hC', dif_neg hC, if_neg hM, if_pos hA]
        by_cases hall : ∀ j, j ∈ X
        · have hB' : ∀ j, (c' j).2 = cB := fun j => by rw [hcol, if_pos (hall j)]
          have hM' : ¬ Mixed c' := by
            rintro ⟨⟨a, ha⟩, -, -⟩; rw [hB'] at ha; exact cA_ne_cB ha.symm
          have hnA : ¬ ∀ j, (c' j).2 = cA := by
            intro h; have := h ⟨0, hn⟩; rw [hB'] at this; exact cA_ne_cB this.symm
          rw [if_neg hM', if_neg hnA]
          have hdiam : diamN c' = diamN c := by
            unfold diamN; congr 1; funext N; simp only [hpos]
          rw [hdiam]
          apply lexR; omega
        · push_neg at hall
          obtain ⟨y, hy⟩ := hall
          obtain ⟨x, hx⟩ := hX
          have hM' : Mixed c' := ⟨⟨y, by rw [hcol, if_neg hy]⟩, ⟨x, by rw [hcol, if_pos hx]⟩,
            fun j h => hC' ⟨j, h⟩⟩
          rw [if_pos hM']
          exact lexL (by norm_num)
      · -- all B: the activated robots turn A and go to the centre
        have hcol : ∀ j, (c' j).2 = if j ∈ X then cA else cB := by
          intro j
          by_cases hj : j ∈ X
          · rw [hc', step_of_mem hj, rule_allB hB hn, if_pos hj]
          · rw [hc', step_of_not_mem hj, if_neg hj, hB]
        have hC' : ¬ ∃ j, (c' j).2 = cC := by
          rintro ⟨j, hj⟩; rw [hcol] at hj; split_ifs at hj <;> simp [cA, cB, cC] at hj
        have hnA : ¬ ∀ j, (c j).2 = cA := by
          intro h; have := h ⟨0, hn⟩; rw [hB] at this; exact cA_ne_cB this.symm
        unfold pot
        rw [dif_neg hC', dif_neg hC, if_neg hM, if_neg hnA]
        by_cases hall : ∀ j, j ∈ X
        · have hA' : ∀ j, (c' j).2 = cA := fun j => by rw [hcol, if_pos (hall j)]
          have hM' : ¬ Mixed c' := by
            rintro ⟨-, ⟨b, hb⟩, -⟩; rw [hA'] at hb; exact cA_ne_cB hb
          rw [if_neg hM', if_pos hA']
          -- contraction: every pair closer by one
          have hN := diamN_pos hng
          have hcon : ∀ i j, dist (c' i).1 (c' j).1 ≤ (diamN c - 1 : ℕ) := by
            intro i j
            rw [hc', step_of_mem (hall i), step_of_mem (hall j), rule_allB hB hn,
              rule_allB hB hn]
            have hocc : (occ c).Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hn⟩)⟩
            let H := convexHull ℝ (occ c : Set P)
            have hmem : ∀ k, (c k).1 ∈ H := fun k =>
              subset_convexHull ℝ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
            have hb : ∀ x ∈ H, ∀ y ∈ H, dist x y ≤ (diamN c : ℝ) := by
              intro x hx y hy
              obtain ⟨x', hx', y', hy', hxy⟩ := convexHull_exists_dist_ge2 hx hy
              obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx'
              obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy'
              exact hxy.trans (diamN_spec c a b)
            have h := stopPoint_common_target_contraction (convex_convexHull ℝ _)
              (hmem i) (hmem j) (centre_mem_hull hocc) (Nat.cast_nonneg _) one_pos hb
              (τ i) (τ j)
            rw [max_eq_left (by have : (1 : ℝ) ≤ diamN c := by exact_mod_cast hN
                                linarith)] at h
            rw [Nat.cast_sub (by omega)]; simpa using h
          have := diamN_le hcon
          apply lexR; omega
        · push_neg at hall
          obtain ⟨y, hy⟩ := hall
          obtain ⟨x, hx⟩ := hX
          have hM' : Mixed c' := ⟨⟨x, by rw [hcol, if_pos hx]⟩, ⟨y, by rw [hcol, if_neg hy]⟩,
            fun j h => hC' ⟨j, h⟩⟩
          rw [if_pos hM']
          exact lexL (by norm_num)

/-- **Not gathered: some robot is enabled.** -/
theorem enabled_of_not_gathered {c : Cfg n} (hn : 0 < n) (hG : Good c) (hng : ¬ Gathered c) :
    ∃ i, En c i := by
  by_contra h
  push_neg at h
  have hE : ∀ i, rule c i = ((c i).2, (c i).1) := fun i => by
    have := h i; unfold En at this; push_neg at this; exact this
  apply hng
  by_cases hC : ∃ j, (c j).2 = cC
  · obtain ⟨g, hg⟩ := hC
    have hall : ∀ i, (c i).1 = (c g).1 := by
      intro i
      by_cases hi : (c i).2 = cC
      · exact hG i g hi hg
      · have := hE i
        rw [rule_C_other ⟨g, hg⟩ hi, centre_supp_C hG hg] at this
        exact (congrArg Prod.snd this).symm
    intro i j; rw [hall i, hall j]
  · by_cases hM : Mixed c
    · exfalso
      obtain ⟨⟨a, ha⟩, -, -⟩ := id hM
      have := hE a
      rw [rule_mixed hM] at this
      rw [if_neg (by rw [ha]; exact cA_ne_cB)] at this
      split_ifs at this with h1
      · have := congrArg Prod.fst this; simp only at this; rw [ha] at this; exact cA_ne_cC this.symm
      · have := congrArg Prod.fst this; simp only at this
        exact absurd (congrArg Prod.snd (hE a)) (by
          rw [rule_mixed hM, if_neg (by rw [ha]; exact cA_ne_cB), if_neg h1]; exact Ne.symm h1)
    · exfalso
      rcases homog hC hM with hA | hB
      · have := congrArg Prod.fst (hE ⟨0, hn⟩)
        rw [rule_allA hA] at this; simp only at this; rw [hA] at this; exact cA_ne_cB this.symm
      · have := congrArg Prod.fst (hE ⟨0, hn⟩)
        rw [rule_allB hB hn] at this; simp only at this; rw [hB] at this; exact cA_ne_cB this

/-- **An unfair-SSYNC run of the rule**: every round either activates a nonempty set of enabled
robots, or (no robot being enabled) changes nothing. -/
def UnfairRun (c : ℕ → Cfg n) : Prop :=
  ∀ j, ((∀ i, ¬ En (c j) i) ∧ c (j + 1) = c j) ∨
    ∃ X : Set (Fin n), ∃ τ : Fin n → ℝ, X.Nonempty ∧ (∀ i ∈ X, En (c j) i) ∧
      c (j + 1) = step (c j) X τ

theorem good_run {c : ℕ → Cfg n} (h : UnfairRun c) (h0 : Good (c 0)) : ∀ j, Good (c j) := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    rcases h j with ⟨-, h'⟩ | ⟨X, τ, -, -, h'⟩
    · rw [h']; exact ih
    · rw [h']; exact good_step ih X τ

/-- **The rule gathers under unfair SSYNC**: from a configuration whose C robots share a point,
every unfair-SSYNC run is gathered from some round on (rounds that change nothing included). -/
theorem unfair_gathers (hn : 0 < n) {c : ℕ → Cfg n} (h : UnfairRun c) (h0 : Good (c 0)) :
    ∃ J, ∀ j ≥ J, Gathered (c j) := by
  have hG := good_run h h0
  -- some round is gathered
  have hex : ∃ J, Gathered (c J) := by
    by_contra hno
    push_neg at hno
    have hdec : ∀ j, pot (c (j + 1)) < pot (c j) := by
      intro j
      rcases h j with ⟨hne, -⟩ | ⟨X, τ, hX, hXe, h'⟩
      · obtain ⟨i, hi⟩ := enabled_of_not_gathered hn (hG j) (hno j); exact absurd hi (hne i)
      · rw [h']; exact pot_drop hn (hG j) (hno j) hX hXe τ
    obtain ⟨j, hj⟩ := @WellFounded.not_rel_apply_succ _ (· < ·) (wellFounded_lt (α := ℕ ×ₗ ℕ))
      (fun j => pot (c j))
    exact hj (hdec j)
  obtain ⟨J, hJ⟩ := hex
  refine ⟨J, fun j hj => ?_⟩
  induction j, hj using Nat.le_induction with
  | base => exact hJ
  | succ j _ ih =>
    rcases h j with ⟨-, h'⟩ | ⟨X, τ, -, -, h'⟩
    · rw [h']; exact ih
    · rw [h']; exact gathered_step ih (hG j) X τ

end MobilityMatters.Survey.Gathering.LightsSim
