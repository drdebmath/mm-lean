module

public import MobilityMatters.Assemble.GraphAgents.NodeLabelledView
public import MobilityMatters.Survey.Rendezvous.NodeLabels.LocalColouring
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The coloured ruling sets of the labelled line (rendezvous/node-labels-paths, L3)

Source: [Bourreau2026Optimal] (arXiv 2505.04564v2), section 3.2, p. 12-14 (Definition 3.3,
Algorithm 2, Lemma 3.4) and section 3.3, p. 14-16 (Algorithm 3, Lemma 3.5), over Lemma 2.1, p. 10.
This is part L3 of the contract of hub task #6842; it does not import the model.

The line is `ℤ`; a labelling is an injective `ℓ : ℤ → ℕ`.  `log*` is `logStar1 = max 1 log*`.
A rule reads the whole labelling; that it is local is a theorem: `Same ε u u' ρ ℓ ℓ'` says that
`ℓ` around `u` and `ℓ'` around `u'` agree up to distance `ρ`, read in direction `ε = 1` (shift) or
`ε = -1` (reflection), and then the outputs at `u` and `u'` are equal.  This one statement is the
round bound of the LOCAL model (radius = rounds) and the invariance under shift and reflection.

| source | Lean name | status |
|---|---|---|
| Lemma 2.1, p. 10, the colouring half with equal lists, on `G^r[U]` | `ColourRule`, `colourRule` | hypothesis of the lemmas below; PROVED here from `LocalColouring.lean` (#6855) |
| Definition 3.3, p. 12 | `IsRulingSet` | DEFINED |
| Lemma 3.4, p. 13 (a `U`-limited `(R, R-1)`-ruling set within `O(R log* n)`) | `path_ruling_set` | PROVED from `ColourRule 40` (which holds: `colourRule`), for the variant of Algorithm 2 below |
| Lemma 3.5, items 1 and 3, p. 14-15 | `ruling_colours`, `ColouredRuling` | PROVED from `ColourRule 40` (which holds: `colourRule`), for the variant of Algorithm 3 below |
| Lemma 3.5 without the hypothesis | `exists_colouredRuling` | PROVED |
| Lemma 3.5, item 2 (`u` knows the members near it) | `ColouredRuling.known` | PROVED for any `ColouredRuling` |

The sets `S_T` of item 3 appear as the field `cover`: the member that covers `u` has `log*` of its
label at most that of `u`, so it has decided no later than `u`.  The sets after each class are
`stage`, with `stage_spec`.

## A gap in the source, and the algorithm used here

The proof of Lemma 3.5 (p. 16) reaches `T_i ≤ max(O(R i), T_{i-1}) + O(R i)` and concludes
`T_i ∈ O(R i)`.  This recurrence only gives `O(R i²)`: the added `O(R i)` is paid by every class.
It is the time of the list colouring of the new nodes (line 11 of Algorithm 3), which starts only
after class `i - 1` has ended, because the new nodes depend on the earlier classes.
The statement of the lemma is true and is what is proved here, by a changed algorithm:

* class `i` computes its centres (a ruling set of `V_i` with packing `p`, `p ≤ R ≤ 2p`) and a
  colouring of them with 41 colours, distinct within distance `9R + 2p`.  This costs `O(R i)` and
  does not wait for the earlier classes;
* then, for each of the 41 colours, twice: every centre of this colour adds the node of `V_i` of
  largest label within distance `p - 1` that is still at distance at least `R` from the current
  set, with a colour not used within distance `9R - 1` (`slot`).  Nodes added in one slot are more
  than `9R` apart, so they do not conflict.  This costs `O(R)`.

So `T_i ≤ max(O(R i), T_{i-1}) + O(R)`, which gives `O(R i)` (`stage_same`).
The same extension replaces the maximal independent sets and the six greedy rounds of Algorithm 2
(`dbl` doubles the packing distance from 1; the last step goes to `R`), so only the colouring half
of Lemma 2.1 is needed.  The 17 colours are those of the source: at most 16 members lie within
distance `9R - 1` of a node (`packed_card`, `exists_free`).
-/

namespace MobilityMatters.Survey.Rendezvous.NodeLabels

open MobilityMatters.Assemble.GraphAgents.NodeLabelledView

/-! ### Two labelled lines that agree around a node -/

/-- The isometry of the line that sends `u` to `u'`, with direction `ε = 1` (a shift) or
`ε = -1` (a reflection). -/
def mir (ε u u' v : ℤ) : ℤ := u' + ε * (v - u)

/-- `f` around `u` equals `g` around `u'`, up to distance `ρ`, read in direction `ε`. -/
def Same {β : Type*} (ε u u' : ℤ) (ρ : ℕ) (f g : ℤ → β) : Prop :=
  ∀ v : ℤ, (v - u).natAbs ≤ ρ → f v = g (mir ε u u' v)

theorem mir_self (ε u u' : ℤ) : mir ε u u' u = u' := by simp [mir]

theorem mir_mir (ε u u' v w : ℤ) : mir ε v (mir ε u u' v) w = mir ε u u' w := by
  unfold mir; ring

theorem mir_inv {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (u u' v : ℤ) :
    mir ε u u' (mir ε u' u v) = v := by
  unfold mir; rcases hε with rfl | rfl <;> ring

theorem mir_dist {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (u u' v w : ℤ) :
    (mir ε u u' v - mir ε u u' w).natAbs = (v - w).natAbs := by
  unfold mir; rcases hε with rfl | rfl <;> omega

theorem mir_dist_self {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (u u' v : ℤ) :
    (mir ε u u' v - u').natAbs = (v - u).natAbs := by
  unfold mir; rcases hε with rfl | rfl <;> omega

section Same
variable {β : Type*} {ε u u' : ℤ} {ρ ρ' : ℕ} {f g : ℤ → β}

theorem Same.mono (h : Same ε u u' ρ f g) (hρ : ρ' ≤ ρ) : Same ε u u' ρ' f g :=
  fun v hv => h v (hv.trans hρ)

theorem Same.center (h : Same ε u u' ρ f g) : f u = g u' := by
  have := h u (by simp)
  rwa [mir_self] at this

/-- Agreement around a node gives agreement around the nodes near it. -/
theorem Same.shift (h : Same ε u u' ρ f g) {v : ℤ} (hv : (v - u).natAbs + ρ' ≤ ρ) :
    Same ε v (mir ε u u' v) ρ' f g := by
  intro w hw
  rw [mir_mir]
  exact h w (by omega)

/-- Agreement read from the other line. -/
theorem Same.symm (hε : ε = 1 ∨ ε = -1) (h : Same ε u u' ρ f g) : Same ε u' u ρ g f := by
  intro v hv
  rw [h (mir ε u' u v) (by rwa [mir_dist_self hε]), mir_inv hε]

end Same

/-! ### The interface of Lemma 2.1 -/

/-- The inputs of Lemma 2.1 on the power graph `G^r[U]` of the labelled line: distinct labels,
labels at most `n` on `U`, and at most `Δ` other nodes of `U` within distance `r` of a node of
`U`. -/
def Adm (Δ r n : ℕ) (ℓ : ℤ → ℕ) (U : Set ℤ) : Prop :=
  Function.Injective ℓ ∧ (∀ u ∈ U, ℓ u ≤ n) ∧
    ∀ u ∈ U, {v | v ∈ U ∧ v ≠ u ∧ (v - u).natAbs ≤ r}.encard ≤ Δ

/-- What is used of [Bourreau2026Optimal] Lemma 2.1, p. 10 (the colouring half, all lists equal to
`[Δ + 1]`): for every `r` and `n` one rule colours `G^r[U]` properly with `Δ + 1` colours, and the
colour of `u` is a function of the labels and of `U` within line distance `κ r log* n` of `u`
(`κ log* n` rounds on `G^r`), the same function on every line and in both directions. -/
def ColourRule (Δ : ℕ) : Prop :=
  ∃ κ : ℕ, ∀ r n : ℕ, ∃ col : (ℤ → ℕ) → Set ℤ → ℤ → Fin (Δ + 1),
    (∀ ℓ U, Adm Δ r n ℓ U → ∀ u ∈ U, ∀ v ∈ U, u ≠ v → (u - v).natAbs ≤ r →
      col ℓ U u ≠ col ℓ U v) ∧
    ∀ ℓ U ℓ' U' ε u u', Adm Δ r n ℓ U → Adm Δ r n ℓ' U' → (ε = 1 ∨ ε = -1) → u ∈ U →
      Same ε u u' (κ * r * logStar1 n) ℓ ℓ' →
      Same ε u u' (κ * r * logStar1 n) (fun v => v ∈ U) (fun v => v ∈ U') →
      col ℓ U u = col ℓ' U' u'

/-! ### Ruling sets and packed sets -/

/-- `S` is a `U`-limited `(α, β)`-ruling set of the line ([Bourreau2026Optimal] Definition 3.3,
p. 12). -/
structure IsRulingSet (U S : Set ℤ) (α β : ℕ) : Prop where
  sub : S ⊆ U
  pack : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → α ≤ (u - v).natAbs
  cover : ∀ u ∈ U, ∃ v ∈ S, (u - v).natAbs ≤ β

/-- A set of nodes pairwise at distance at least `R` has at most `m` members on each side of `v`
within distance `r < (m + 1) R`, if they are also at distance at least `R` from `v`. -/
theorem packed_card {S : Set ℤ} {v : ℤ} {R r m : ℕ} (hR : 1 ≤ R)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → R ≤ (a - b).natAbs)
    (hv : ∀ a ∈ S, a ≠ v → R ≤ (a - v).natAbs) (hr : r < (m + 1) * R) :
    {s | s ∈ S ∧ s ≠ v ∧ (s - v).natAbs ≤ r}.encard ≤ (2 * m : ℕ) := by
  have hcard : ((Finset.univ ×ˢ Finset.Icc 1 m : Finset (Bool × ℕ)) : Set (Bool × ℕ)).encard
      = (2 * m : ℕ) := by
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_product]
    simp
  rw [← hcard]
  refine Set.encard_le_encard_of_injOn (f := fun s => (decide (v < s), (s - v).natAbs / R)) ?_ ?_
  · rintro s ⟨hs, hne, hle⟩
    have h1 : 0 < (s - v).natAbs / R := Nat.div_pos (hv s hs hne) hR
    have h2 : (s - v).natAbs / R < m + 1 := (Nat.div_lt_iff_lt_mul hR).2 (by omega)
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ, true_and,
      Finset.coe_Icc, Set.mem_Icc]
    omega
  · rintro a ⟨ha, hna, -⟩ b ⟨hb, hnb, -⟩ hab
    simp only [Prod.mk.injEq, decide_eq_decide] at hab
    obtain ⟨hs, hq⟩ := hab
    by_contra hne
    have h := hS a ha b hb hne
    have e1 := Nat.div_add_mod (a - v).natAbs R
    have e2 := Nat.div_add_mod (b - v).natAbs R
    have l1 := Nat.mod_lt (a - v).natAbs hR
    have l2 := Nat.mod_lt (b - v).natAbs hR
    rw [hq] at e1
    generalize R * ((b - v).natAbs / R) = q at e1 e2
    by_cases hva : v < a
    · have := hs.1 hva
      omega
    · have : ¬ v < b := fun h => hva (hs.2 h)
      omega

/-! ### One slot: the centres of one colour each add a node

`A : ℤ → Option (Fin 17)` is the current coloured set (`none`: not a member), `ψ` a coloured set
of centres. -/

/-- `v` belongs to `U` and no member of the current set is at distance less than `R`. -/
def Cand (U : Set ℤ) (R : ℕ) (A : ℤ → Option (Fin 17)) (v : ℤ) : Prop :=
  v ∈ U ∧ ∀ s, A s ≠ none → R ≤ (s - v).natAbs

/-- `v` is the candidate of largest label within distance `p - 1` of a centre of colour `c`. -/
def Pick {q : ℕ} (ℓ : ℤ → ℕ) (U : Set ℤ) (ψ : ℤ → Option (Fin q)) (R p : ℕ) (c : Fin q)
    (A : ℤ → Option (Fin 17)) (v : ℤ) : Prop :=
  Cand U R A v ∧ ∃ x, ψ x = some c ∧ (v - x).natAbs < p ∧
    ∀ w, (w - x).natAbs < p → Cand U R A w → ℓ w ≤ ℓ v

/-- The colours of the members within distance `9R - 1` of `v`. -/
def used (R : ℕ) (A : ℤ → Option (Fin 17)) (v : ℤ) : Set (Fin 17) :=
  {c | ∃ s, (s - v).natAbs ≤ 9 * R - 1 ∧ A s = some c}

open Classical in
/-- A colour outside a set of colours (colour 0 if there is none). -/
noncomputable def newCol (X : Set (Fin 17)) : Fin 17 :=
  if h : ∃ c, c ∉ X then h.choose else 0

open Classical in
/-- The slot of colour `c`: every picked node joins with a colour that is free around it. -/
noncomputable def slot {q : ℕ} (ℓ : ℤ → ℕ) (U : Set ℤ) (ψ : ℤ → Option (Fin q)) (R p : ℕ)
    (c : Fin q) (A : ℤ → Option (Fin 17)) : ℤ → Option (Fin 17) :=
  fun v => if Pick ℓ U ψ R p c A v then some (newCol (used R A v)) else A v

/-- Members are at distance at least `R`, and members within distance `9R - 1` have distinct
colours. -/
structure Good (R : ℕ) (A : ℤ → Option (Fin 17)) : Prop where
  pack : ∀ u v, u ≠ v → A u ≠ none → A v ≠ none → R ≤ (u - v).natAbs
  col : ∀ u v, u ≠ v → A u ≠ none → (u - v).natAbs ≤ 9 * R - 1 → A u ≠ A v

theorem newCol_notMem {X : Set (Fin 17)} (h : ∃ c, c ∉ X) : newCol X ∉ X := by
  unfold newCol
  rw [dite_eq_left h]
  exact h.choose_spec

/-- At most 16 members lie within distance `9R - 1` of a candidate, so one of 17 colours is free. -/
theorem exists_free {U : Set ℤ} {R : ℕ} {A : ℤ → Option (Fin 17)} {v : ℤ} (hR : 1 ≤ R)
    (hA : Good R A) (hv : Cand U R A v) : ∃ c, c ∉ used R A v := by
  by_contra hcon
  push Not at hcon
  have hc := packed_card (S := {s | A s ≠ none}) (v := v) (R := R) (r := 9 * R - 1) (m := 8) hR
    (fun a ha b hb hab => hA.pack a b hab ha hb) (fun a ha _ => hv.2 a ha) (by omega)
  have hsub : (some '' (Set.univ : Set (Fin 17))) ⊆
      A '' {s | s ∈ {s | A s ≠ none} ∧ s ≠ v ∧ (s - v).natAbs ≤ 9 * R - 1} := by
    rintro _ ⟨c, -, rfl⟩
    obtain ⟨s, hs, hsc⟩ := hcon c
    have hne : A s ≠ none := by rw [hsc]; simp
    refine ⟨s, ⟨hne, ?_, hs⟩, hsc⟩
    rintro rfl
    have := hv.2 s hne
    simp at this
    omega
  have h1 := (Set.encard_le_encard hsub).trans ((Set.encard_image_le _ _).trans hc)
  rw [(Option.some_injective _).encard_image, Set.encard_univ] at h1
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h1
  have := ENat.natCast_le_natCast.1 h1
  omega

section Slot
variable {q : ℕ} {ℓ : ℤ → ℕ} {U : Set ℤ} {ψ : ℤ → Option (Fin q)} {R p : ℕ} {c : Fin q}
  {A : ℤ → Option (Fin 17)}

theorem Cand.none (hR : 1 ≤ R) {v : ℤ} (h : Cand U R A v) : A v = none := by
  by_contra hne
  have := h.2 v hne
  simp at this
  omega

theorem slot_of_some (hR : 1 ≤ R) {v : ℤ} (h : A v ≠ none) : slot ℓ U ψ R p c A v = A v := by
  unfold slot
  rw [ite_eq_right fun hp => h (hp.1.none hR)]

theorem slot_dom {v : ℤ} (h : slot ℓ U ψ R p c A v ≠ none) : A v ≠ none ∨ v ∈ U := by
  unfold slot at h
  split_ifs at h with hp
  · exact .inr hp.1.1
  · exact .inl h

/-- Two nodes picked in one slot have different centres of one colour, so they are far apart. -/
theorem pick_far (hℓ : Function.Injective ℓ)
    (hψ : ∀ a b, a ≠ b → ψ a ≠ none → ψ a = ψ b → 9 * R + 2 * p < (a - b).natAbs)
    {u v : ℤ} (huv : u ≠ v) (hu : Pick ℓ U ψ R p c A u) (hv : Pick ℓ U ψ R p c A v) :
    9 * R < (u - v).natAbs := by
  obtain ⟨cu, x, hx, hxu, hmu⟩ := hu
  obtain ⟨cv, y, hy, hyv, hmv⟩ := hv
  by_cases hxy : x = y
  · subst hxy
    exact absurd (hℓ (le_antisymm (hmv u hxu cu) (hmu v hyv cv))) huv
  · have := hψ x y hxy (by rw [hx]; simp) (by rw [hx, hy])
    omega

theorem slot_good (hR : 1 ≤ R) (hℓ : Function.Injective ℓ)
    (hψ : ∀ a b, a ≠ b → ψ a ≠ none → ψ a = ψ b → 9 * R + 2 * p < (a - b).natAbs)
    (hA : Good R A) : Good R (slot ℓ U ψ R p c A) := by
  constructor
  · intro u v huv hu hv
    by_cases pu : Pick ℓ U ψ R p c A u <;> by_cases pv : Pick ℓ U ψ R p c A v
    · have := pick_far hℓ hψ huv pu pv
      omega
    · rw [slot, ite_eq_right pv] at hv
      have := pu.1.2 v hv
      omega
    · rw [slot, ite_eq_right pu] at hu
      exact pv.1.2 u hu
    · rw [slot, ite_eq_right pu] at hu
      rw [slot, ite_eq_right pv] at hv
      exact hA.pack u v huv hu hv
  · intro u v huv hu hd
    by_cases pu : Pick ℓ U ψ R p c A u <;> by_cases pv : Pick ℓ U ψ R p c A v
    · have := pick_far hℓ hψ huv pu pv
      omega
    · simp only [slot, ite_eq_left pu, ite_eq_right pv]
      intro h
      exact newCol_notMem (exists_free hR hA pu.1) ⟨v, by omega, h.symm⟩
    · simp only [slot, ite_eq_right pu, ite_eq_left pv]
      intro h
      exact newCol_notMem (exists_free hR hA pv.1) ⟨u, hd, h⟩
    · simp only [slot, ite_eq_right pu, ite_eq_right pv] at hu ⊢
      exact hA.col u v huv hu hd

/-- If a candidate is near a centre of colour `c`, the slot of `c` adds a candidate near it. -/
theorem slot_adds {x u : ℤ} (hx : ψ x = some c) (hu : (u - x).natAbs < p) (hc : Cand U R A u) :
    ∃ v, (v - x).natAbs < p ∧ Cand U R A v ∧ slot ℓ U ψ R p c A v ≠ none := by
  have hfin : {v | (v - x).natAbs < p ∧ Cand U R A v}.Finite :=
    (Set.finite_Icc (x - p) (x + p)).subset fun v hv => by
      have := hv.1
      simp only [Set.mem_Icc]
      omega
  obtain ⟨v, hv, hmax⟩ := Set.exists_max_image _ ℓ hfin ⟨u, hu, hc⟩
  refine ⟨v, hv.1, hv.2, ?_⟩
  have : Pick ℓ U ψ R p c A v := ⟨hv.2, x, hx, hv.1, fun w hw hcw => hmax w ⟨hw, hcw⟩⟩
  simp [slot, ite_eq_left this]

/-- After two slots of colour `c`, no candidate is left near a centre of colour `c`: three nodes
within distance `p - 1 < R` of one centre cannot be pairwise at distance at least `R`. -/
theorem slot_twice (hR : 1 ≤ R) (hp : p ≤ R) {x u : ℤ} (hx : ψ x = some c)
    (hu : (u - x).natAbs < p) (huU : u ∈ U) :
    ∃ s, slot ℓ U ψ R p c (slot ℓ U ψ R p c A) s ≠ none ∧ (s - u).natAbs < R := by
  by_contra hcon
  push Not at hcon
  have keep : ∀ (B : ℤ → Option (Fin 17)) s, B s ≠ none → slot ℓ U ψ R p c B s ≠ none :=
    fun B s hs => by rwa [slot_of_some hR hs]
  obtain ⟨v, hv, -, hv'⟩ := slot_adds (ℓ := ℓ) (A := A) hx hu
    ⟨huU, fun s hs => hcon s (keep _ s (keep _ s hs))⟩
  obtain ⟨w, hw, hcw, hw'⟩ := slot_adds (ℓ := ℓ) (A := slot ℓ U ψ R p c A) hx hu
    ⟨huU, fun s hs => hcon s (keep _ s hs)⟩
  have h1 := hcw.2 v hv'
  have h2 := hcon v (keep _ v hv')
  have h3 := hcon w hw'
  omega

end Slot

/-! ### A slot is local -/

section SlotLocal
variable {q : ℕ} {ℓ ℓ' : ℤ → ℕ} {U U' : Set ℤ} {ψ ψ' : ℤ → Option (Fin q)} {R p : ℕ} {c : Fin q}
  {A A' : ℤ → Option (Fin 17)} {ε u u' : ℤ}

theorem used_sub (hε : ε = 1 ∨ ε = -1) (hA : Same ε u u' (9 * R) A A') :
    used R A u ⊆ used R A' u' := by
  rintro c ⟨s, hs, hc⟩
  exact ⟨mir ε u u' s, by rwa [mir_dist_self hε], by rw [← hA s (by omega), hc]⟩

theorem cand_same (hε : ε = 1 ∨ ε = -1) {ρ : ℕ}
    (hU : Same ε u u' ρ (fun v => v ∈ U) (fun v => v ∈ U')) (hA : Same ε u u' ρ A A')
    {v : ℤ} (hv : (v - u).natAbs + R ≤ ρ) (h : Cand U R A v) : Cand U' R A' (mir ε u u' v) := by
  refine ⟨(hU v (by omega)).mp h.1, fun s hs => ?_⟩
  by_contra hlt
  have e := mir_inv hε u u' s
  have d1 := mir_dist hε u u' (mir ε u' u s) v
  have d2 := mir_dist_self hε u u' (mir ε u' u s)
  have d3 := mir_dist_self hε u u' v
  rw [e] at d1 d2
  have := h.2 (mir ε u' u s) (by rw [hA _ (by omega), e]; exact hs)
  omega

theorem pick_same (hε : ε = 1 ∨ ε = -1) (hp : p ≤ R) (hℓ : Same ε u u' (9 * R) ℓ ℓ')
    (hU : Same ε u u' (9 * R) (fun v => v ∈ U) (fun v => v ∈ U'))
    (hψ : Same ε u u' (9 * R) ψ ψ') (hA : Same ε u u' (9 * R) A A')
    (h : Pick ℓ U ψ R p c A u) : Pick ℓ' U' ψ' R p c A' u' := by
  obtain ⟨hc, x, hx, hxu, hm⟩ := h
  have hc' := cand_same hε hU hA (by simp; omega) hc
  rw [mir_self] at hc'
  have dx := mir_dist_self hε u u' x
  refine ⟨hc', mir ε u u' x, by rw [← hψ x (by omega), hx], by omega, fun w hw hcw => ?_⟩
  have e := mir_inv hε u u' w
  have d1 := mir_dist hε u u' (mir ε u' u w) x
  have d2 := mir_dist_self hε u' u w
  rw [e] at d1
  have hcw' := cand_same hε (hU.symm hε) (hA.symm hε) (v := w) (by omega) hcw
  have := hm _ (by omega) hcw'
  rwa [hℓ _ (by omega), e, hℓ.center] at this

theorem slot_same (hε : ε = 1 ∨ ε = -1) (hp : p ≤ R) {ρ : ℕ}
    (hℓ : Same ε u u' (ρ + 9 * R) ℓ ℓ')
    (hU : Same ε u u' (ρ + 9 * R) (fun v => v ∈ U) (fun v => v ∈ U'))
    (hψ : Same ε u u' (ρ + 9 * R) ψ ψ') (hA : Same ε u u' (ρ + 9 * R) A A') :
    Same ε u u' ρ (slot ℓ U ψ R p c A) (slot ℓ' U' ψ' R p c A') := by
  intro v hv
  have sℓ := hℓ.shift (v := v) (ρ' := 9 * R) (by omega)
  have sU := hU.shift (v := v) (ρ' := 9 * R) (by omega)
  have sψ := hψ.shift (v := v) (ρ' := 9 * R) (by omega)
  have sA := hA.shift (v := v) (ρ' := 9 * R) (by omega)
  have hP : Pick ℓ U ψ R p c A v ↔ Pick ℓ' U' ψ' R p c A' (mir ε u u' v) :=
    ⟨pick_same hε hp sℓ sU sψ sA,
      pick_same hε hp (sℓ.symm hε) (sU.symm hε) (sψ.symm hε) (sA.symm hε)⟩
  have hX : used R A v = used R A' (mir ε u u' v) :=
    (used_sub hε sA).antisymm (used_sub hε (sA.symm hε))
  unfold slot
  rw [hX, sA.center]
  by_cases h : Pick ℓ U ψ R p c A v
  · rw [ite_eq_left h, ite_eq_left (hP.1 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hP.2 h')]

end SlotLocal

/-! ### All slots -/

/-- Two slots for every colour of the list, one colour after the other. -/
noncomputable def slots {q : ℕ} (ℓ : ℤ → ℕ) (U : Set ℤ) (ψ : ℤ → Option (Fin q)) (R p : ℕ) :
    List (Fin q) → (ℤ → Option (Fin 17)) → ℤ → Option (Fin 17)
  | [], A => A
  | c :: l, A => slots ℓ U ψ R p l (slot ℓ U ψ R p c (slot ℓ U ψ R p c A))

/-- What an extension `B` of the coloured set `A` by nodes of `U` must satisfy. -/
structure Extends (U : Set ℤ) (R : ℕ) (A B : ℤ → Option (Fin 17)) : Prop where
  good : Good R B
  keep : ∀ u, A u ≠ none → B u = A u
  dom : ∀ u, B u ≠ none → A u ≠ none ∨ u ∈ U

theorem slots_spec {q : ℕ} {ℓ : ℤ → ℕ} {U : Set ℤ} {ψ : ℤ → Option (Fin q)} {R p : ℕ}
    (hR : 1 ≤ R) (hp : p ≤ R) (hℓ : Function.Injective ℓ)
    (hψ : ∀ a b, a ≠ b → ψ a ≠ none → ψ a = ψ b → 9 * R + 2 * p < (a - b).natAbs)
    (l : List (Fin q)) : ∀ A : ℤ → Option (Fin 17), Good R A →
      Extends U R A (slots ℓ U ψ R p l A) ∧
      ∀ c ∈ l, ∀ x, ψ x = some c → ∀ u ∈ U, (u - x).natAbs < p →
        ∃ s, slots ℓ U ψ R p l A s ≠ none ∧ (s - u).natAbs < R := by
  induction l with
  | nil => exact fun A hA => ⟨⟨hA, fun _ _ => rfl, fun _ h => .inl h⟩, by simp⟩
  | cons c l ih =>
    intro A hA
    have g1 := slot_good (U := U) (c := c) hR hℓ hψ hA
    obtain ⟨e, hcov⟩ := ih _ (slot_good (U := U) (c := c) hR hℓ hψ g1)
    refine ⟨⟨e.good, fun u hu => ?_, fun u hu => ?_⟩, fun d hd x hx u hu hux => ?_⟩
    · have h1 : slot ℓ U ψ R p c A u = A u := slot_of_some hR hu
      have h2 : slot ℓ U ψ R p c (slot ℓ U ψ R p c A) u = A u := by
        rw [slot_of_some hR (by rwa [h1]), h1]
      exact (e.keep u (by rwa [h2])).trans h2
    · rcases e.dom u hu with h | h
      · rcases slot_dom h with h | h
        · exact slot_dom h
        · exact .inr h
      · exact .inr h
    · rcases List.mem_cons.1 hd with rfl | hd
      · obtain ⟨s, hs, hsu⟩ := slot_twice (ℓ := ℓ) (A := A) hR hp hx hux hu
        exact ⟨s, by rw [slots, e.keep s hs]; exact hs, hsu⟩
      · exact hcov d hd x hx u hu hux

theorem slots_same {q : ℕ} {ℓ ℓ' : ℤ → ℕ} {U U' : Set ℤ} {ψ ψ' : ℤ → Option (Fin q)} {R p : ℕ}
    {ε u u' : ℤ} (hε : ε = 1 ∨ ε = -1) (hp : p ≤ R) {ρ : ℕ} (l : List (Fin q)) :
    ∀ A A' : ℤ → Option (Fin 17), Same ε u u' (ρ + l.length * (18 * R)) ℓ ℓ' →
      Same ε u u' (ρ + l.length * (18 * R)) (fun v => v ∈ U) (fun v => v ∈ U') →
      Same ε u u' (ρ + l.length * (18 * R)) ψ ψ' →
      Same ε u u' (ρ + l.length * (18 * R)) A A' →
      Same ε u u' ρ (slots ℓ U ψ R p l A) (slots ℓ' U' ψ' R p l A') := by
  induction l with
  | nil => intro A A' _ _ _ hA; simpa [slots] using hA
  | cons c l ih =>
    intro A A' hℓ hU hψ hA
    have e : ρ + (c :: l).length * (18 * R) = ρ + l.length * (18 * R) + 9 * R + 9 * R := by
      rw [List.length_cons]; ring
    rw [e] at hℓ hU hψ hA
    have m1 : ρ + l.length * (18 * R) + 9 * R ≤ ρ + l.length * (18 * R) + 9 * R + 9 * R := by omega
    have m2 : ρ + l.length * (18 * R) ≤ ρ + l.length * (18 * R) + 9 * R + 9 * R := by omega
    exact ih _ _ (hℓ.mono m2) (hU.mono m2) (hψ.mono m2)
      (slot_same hε hp (hℓ.mono m1) (hU.mono m1) (hψ.mono m1) (slot_same hε hp hℓ hU hψ hA))

/-! ### Extending along a coarser ruling set -/

/-- A family of colouring rules as in `ColourRule 40`, with its constant. -/
structure IsRule (κ : ℕ) (col : ℕ → ℕ → (ℤ → ℕ) → Set ℤ → ℤ → Fin 41) : Prop where
  proper : ∀ r n ℓ U, Adm 40 r n ℓ U → ∀ u ∈ U, ∀ v ∈ U, u ≠ v → (u - v).natAbs ≤ r →
    col r n ℓ U u ≠ col r n ℓ U v
  loc : ∀ r n ℓ U ℓ' U' ε u u', Adm 40 r n ℓ U → Adm 40 r n ℓ' U' → (ε = 1 ∨ ε = -1) → u ∈ U →
    Same ε u u' (κ * r * logStar1 n) ℓ ℓ' →
    Same ε u u' (κ * r * logStar1 n) (fun v => v ∈ U) (fun v => v ∈ U') →
    col r n ℓ U u = col r n ℓ' U' u'

theorem ColourRule.exists_rule (h : ColourRule 40) : ∃ κ col, IsRule κ col := by
  obtain ⟨κ, h⟩ := h
  choose col h1 h2 using h
  exact ⟨κ, col, ⟨h1, h2⟩⟩

open Classical in
/-- The centres `C` with their colours; `none` outside `C`. -/
noncomputable def centres (f : (ℤ → ℕ) → Set ℤ → ℤ → Fin 41) (ℓ : ℤ → ℕ) (C : Set ℤ) :
    ℤ → Option (Fin 41) := fun v => if v ∈ C then some (f ℓ C v) else none

/-- Extend the coloured set `A` by nodes of `U`, with the centres `C`: colour `G^(9R+2p)[C]`, then
run two slots for each of the 41 colours. -/
noncomputable def grow (col : ℕ → ℕ → (ℤ → ℕ) → Set ℤ → ℤ → Fin 41) (n R p : ℕ) (ℓ : ℤ → ℕ)
    (U C : Set ℤ) (A : ℤ → Option (Fin 17)) : ℤ → Option (Fin 17) :=
  slots ℓ U (centres (col (9 * R + 2 * p) n) ℓ C) R p (List.finRange 41) A

section Grow
variable {κ : ℕ} {col : ℕ → ℕ → (ℤ → ℕ) → Set ℤ → ℤ → Fin 41} {n R p : ℕ}

/-- `G^(9R+2p)[C]` has degree at most 40 when `C` has packing `p` and `R ≤ 2p`. -/
theorem adm_of_ruling {ℓ : ℤ → ℕ} {U C : Set ℤ} (hp1 : 1 ≤ p) (hRp : R ≤ 2 * p)
    (hℓ : Function.Injective ℓ) (hn : ∀ u ∈ U, ℓ u ≤ n) (hC : IsRulingSet U C p (p - 1)) :
    Adm 40 (9 * R + 2 * p) n ℓ C :=
  ⟨hℓ, fun u hu => hn u (hC.sub hu), fun u hu =>
    packed_card (m := 20) hp1 hC.pack (fun a ha hne => hC.pack a ha u hu hne) (by omega)⟩

theorem grow_spec (hc : IsRule κ col) {ℓ : ℤ → ℕ} {U C : Set ℤ} {A : ℤ → Option (Fin 17)}
    (hp1 : 1 ≤ p) (hpR : p ≤ R) (hRp : R ≤ 2 * p) (hℓ : Function.Injective ℓ)
    (hn : ∀ u ∈ U, ℓ u ≤ n) (hC : IsRulingSet U C p (p - 1)) (hA : Good R A) :
    Extends U R A (grow col n R p ℓ U C A) ∧
      ∀ u ∈ U, ∃ s, grow col n R p ℓ U C A s ≠ none ∧ (s - u).natAbs < R := by
  have hadm := adm_of_ruling (R := R) hp1 hRp hℓ hn hC
  have hψ : ∀ a b, a ≠ b → centres (col (9 * R + 2 * p) n) ℓ C a ≠ none →
      centres (col (9 * R + 2 * p) n) ℓ C a = centres (col (9 * R + 2 * p) n) ℓ C b →
      9 * R + 2 * p < (a - b).natAbs := by
    intro a b hab ha h
    by_contra hle
    unfold centres at ha h
    by_cases haC : a ∈ C
    · by_cases hbC : b ∈ C
      · rw [ite_eq_left haC, ite_eq_left hbC] at h
        exact hc.proper _ _ _ _ hadm a haC b hbC hab (by omega) (Option.some_injective _ h)
      · rw [ite_eq_left haC, ite_eq_right hbC] at h
        exact absurd h (by simp)
    · exact ha (ite_eq_right haC)
  obtain ⟨h1, h2⟩ := slots_spec (U := U) (by omega) hpR hℓ hψ (List.finRange 41) A hA
  refine ⟨h1, fun u hu => ?_⟩
  obtain ⟨x, hx, hux⟩ := hC.cover u hu
  exact h2 _ (List.mem_finRange (col (9 * R + 2 * p) n ℓ C x)) x (by simp [centres, hx]) u hu
    (by omega)

theorem grow_same (hc : IsRule κ col) {ℓ ℓ' : ℤ → ℕ} {U U' C C' : Set ℤ}
    {A A' : ℤ → Option (Fin 17)} {ε u u' : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hp1 : 1 ≤ p) (hpR : p ≤ R) (hRp : R ≤ 2 * p)
    (hℓ : Function.Injective ℓ) (hn : ∀ u ∈ U, ℓ u ≤ n) (hC : IsRulingSet U C p (p - 1))
    (hℓ' : Function.Injective ℓ') (hn' : ∀ u ∈ U', ℓ' u ≤ n) (hC' : IsRulingSet U' C' p (p - 1))
    {ρ : ℕ} (sℓ : Same ε u u' (ρ + 738 * R + κ * (9 * R + 2 * p) * logStar1 n) ℓ ℓ')
    (sC : Same ε u u' (ρ + 738 * R + κ * (9 * R + 2 * p) * logStar1 n)
      (fun v => v ∈ C) (fun v => v ∈ C'))
    (sU : Same ε u u' (ρ + 738 * R) (fun v => v ∈ U) (fun v => v ∈ U'))
    (sA : Same ε u u' (ρ + 738 * R) A A') :
    Same ε u u' ρ (grow col n R p ℓ U C A) (grow col n R p ℓ' U' C' A') := by
  have hadm := adm_of_ruling (R := R) hp1 hRp hℓ hn hC
  have hadm' := adm_of_ruling (R := R) hp1 hRp hℓ' hn' hC'
  have sψ : Same ε u u' (ρ + 738 * R) (centres (col (9 * R + 2 * p) n) ℓ C)
      (centres (col (9 * R + 2 * p) n) ℓ' C') := by
    intro v hv
    have tC := sC.shift (v := v) (ρ' := κ * (9 * R + 2 * p) * logStar1 n) (by omega)
    have tℓ := sℓ.shift (v := v) (ρ' := κ * (9 * R + 2 * p) * logStar1 n) (by omega)
    have hv' : (v ∈ C) = (mir ε u u' v ∈ C') := tC.center
    unfold centres
    by_cases h : v ∈ C
    · rw [ite_eq_left h, ite_eq_left (hv' ▸ h), hc.loc _ _ _ _ _ _ _ _ _ hadm hadm' hε h tℓ tC]
    · rw [ite_eq_right h, ite_eq_right (hv' ▸ h)]
  have e : ρ + (List.finRange 41).length * (18 * R) = ρ + 738 * R := by
    rw [List.length_finRange]; ring
  refine slots_same hε hpR _ _ _ ?_ ?_ ?_ ?_ <;> rw [e]
  · exact sℓ.mono (by omega)
  · exact sU
  · exact sψ
  · exact sA

end Grow

/-! ### Lemma 3.4: ruling sets by doubling the distance -/

theorem good_none (R : ℕ) : Good R (fun _ => none) :=
  ⟨fun _ _ _ h => absurd rfl h, fun _ _ _ h => absurd rfl h⟩

/-- The members of a coloured set that extends the empty one and covers `U`. -/
theorem ruling_of_extends {U : Set ℤ} {R : ℕ} {B : ℤ → Option (Fin 17)}
    (h : Extends U R (fun _ => none) B) (hc : ∀ u ∈ U, ∃ s, B s ≠ none ∧ (s - u).natAbs < R) :
    IsRulingSet U {v | B v ≠ none} R (R - 1) where
  sub := fun u hu => (h.dom u hu).resolve_left fun h => h rfl
  pack := fun u hu v hv huv => h.good.pack u v huv hu hv
  cover := fun u hu => by
    obtain ⟨s, hs, hd⟩ := hc u hu
    exact ⟨s, hs, by omega⟩

/-- Ruling sets of `U` with packing `2^j`: start from `U` and double the distance `j` times. -/
noncomputable def dbl (col : ℕ → ℕ → (ℤ → ℕ) → Set ℤ → ℤ → Fin 41) (n : ℕ) (ℓ : ℤ → ℕ)
    (U : Set ℤ) : ℕ → Set ℤ
  | 0 => U
  | j + 1 => {v | grow col n (2 * 2 ^ j) (2 ^ j) ℓ U (dbl col n ℓ U j) (fun _ => none) v ≠ none}

section Dbl
variable {κ : ℕ} {col : ℕ → ℕ → (ℤ → ℕ) → Set ℤ → ℤ → Fin 41} {n : ℕ}

theorem dbl_spec (hc : IsRule κ col) {ℓ : ℤ → ℕ} {U : Set ℤ} (hℓ : Function.Injective ℓ)
    (hn : ∀ u ∈ U, ℓ u ≤ n) (j : ℕ) : IsRulingSet U (dbl col n ℓ U j) (2 ^ j) (2 ^ j - 1) := by
  induction j with
  | zero =>
    exact ⟨fun _ h => h, fun _ _ _ _ h => by simp only [pow_zero]; omega,
      fun u hu => ⟨u, hu, by simp⟩⟩
  | succ j ih =>
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    obtain ⟨a, b⟩ := grow_spec (R := 2 * 2 ^ j) hc h1 (by omega) le_rfl hℓ hn ih (good_none _)
    rw [pow_succ, mul_comm]
    exact ruling_of_extends a b

theorem dbl_same (hc : IsRule κ col) {ℓ ℓ' : ℤ → ℕ} {U U' : Set ℤ} {ε u u' : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hℓ : Function.Injective ℓ) (hn : ∀ u ∈ U, ℓ u ≤ n)
    (hℓ' : Function.Injective ℓ') (hn' : ∀ u ∈ U', ℓ' u ≤ n) (j : ℕ) : ∀ ρ : ℕ,
    Same ε u u' (ρ + (20 * κ * logStar1 n + 738) * (2 * 2 ^ j)) ℓ ℓ' →
    Same ε u u' (ρ + (20 * κ * logStar1 n + 738) * (2 * 2 ^ j))
      (fun v => v ∈ U) (fun v => v ∈ U') →
    Same ε u u' ρ (fun v => v ∈ dbl col n ℓ U j) (fun v => v ∈ dbl col n ℓ' U' j) := by
  induction j with
  | zero => exact fun ρ _ hU => hU.mono (by omega)
  | succ j ih =>
    intro ρ sℓ sU
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have e1 : κ * (9 * (2 * 2 ^ j) + 2 * 2 ^ j) * logStar1 n = 20 * (κ * logStar1 n * 2 ^ j) := by
      ring
    have e2 : (20 * κ * logStar1 n + 738) * (2 * 2 ^ j)
        = 40 * (κ * logStar1 n * 2 ^ j) + 1476 * 2 ^ j := by ring
    have e3 : (20 * κ * logStar1 n + 738) * (2 * 2 ^ (j + 1))
        = 80 * (κ * logStar1 n * 2 ^ j) + 2952 * 2 ^ j := by ring
    rw [e3] at sℓ sU
    have key := grow_same (R := 2 * 2 ^ j) (p := 2 ^ j) (ρ := ρ) hc hε h1 (by omega) le_rfl
      hℓ hn (dbl_spec hc hℓ hn j) hℓ' hn' (dbl_spec hc hℓ' hn' j)
      (A := fun _ => none) (A' := fun _ => none)
      (sℓ.mono (by rw [e1]; omega))
      (ih _ (sℓ.mono (by rw [e1, e2]; omega)) (sU.mono (by rw [e1, e2]; omega)))
      (sU.mono (by omega)) (fun _ _ => rfl)
    intro v hv
    have := key v hv
    simp only [dbl, Set.mem_ofPred_eq, this]

end Dbl

/-- The last doubling exponent: `2^e ≤ R < 2^(e+1)`. -/
theorem log_bounds {R : ℕ} (hR : 1 ≤ R) : 2 ^ Nat.log 2 R ≤ R ∧ R ≤ 2 * 2 ^ Nat.log 2 R := by
  refine ⟨Nat.pow_log_le_self 2 (by omega), ?_⟩
  have := Nat.lt_pow_succ_log_self (b := 2) (by omega) R
  rw [pow_succ] at this
  omega

/-- **[Bourreau2026Optimal] Lemma 3.4, p. 13**, over Lemma 2.1: with one constant `k`, for every
`R ≥ 1` and `n` there is a rule that computes a `U`-limited `(R, R - 1)`-ruling set of the labelled
line for every set `U` of nodes with labels at most `n`, and whether `u` belongs to it depends only
on the labels and on `U` within distance `k R log* n` of `u`. -/
theorem path_ruling_set (h : ColourRule 40) : ∃ k : ℕ, ∀ R n : ℕ, 1 ≤ R →
    ∃ S : (ℤ → ℕ) → Set ℤ → Set ℤ,
      (∀ ℓ U, Function.Injective ℓ → (∀ u ∈ U, ℓ u ≤ n) → IsRulingSet U (S ℓ U) R (R - 1)) ∧
      ∀ ℓ U ℓ' U' ε u u', Function.Injective ℓ → (∀ u ∈ U, ℓ u ≤ n) →
        Function.Injective ℓ' → (∀ u ∈ U', ℓ' u ≤ n) → (ε = 1 ∨ ε = -1) →
        Same ε u u' (k * R * logStar1 n) ℓ ℓ' →
        Same ε u u' (k * R * logStar1 n) (fun v => v ∈ U) (fun v => v ∈ U') →
        (u ∈ S ℓ U ↔ u' ∈ S ℓ' U') := by
  obtain ⟨κ, col, hc⟩ := h.exists_rule
  refine ⟨60 * κ + 2214, fun R n hR => ?_⟩
  obtain ⟨b1, b2⟩ := log_bounds hR
  have b0 : 1 ≤ 2 ^ Nat.log 2 R := Nat.one_le_two_pow
  refine ⟨fun ℓ U => {v | grow col n R (2 ^ Nat.log 2 R) ℓ U (dbl col n ℓ U (Nat.log 2 R))
    (fun _ => none) v ≠ none}, fun ℓ U hℓ hn => ?_, ?_⟩
  · obtain ⟨a, b⟩ := grow_spec hc b0 b1 b2 hℓ hn (dbl_spec hc hℓ hn _) (good_none _)
    exact ruling_of_extends a b
  · intro ℓ U ℓ' U' ε u u' hℓ hn hℓ' hn' hε sℓ sU
    generalize hP : 2 ^ Nat.log 2 R = P at *
    have hL := one_le_logStar1 n
    have r1 : κ * (9 * R + 2 * P) * logStar1 n ≤ 11 * (κ * logStar1 n * R) := by
      calc κ * (9 * R + 2 * P) * logStar1 n ≤ κ * (11 * R) * logStar1 n := by gcongr; omega
        _ = _ := by ring
    have r2 : (20 * κ * logStar1 n + 738) * (2 * P) ≤ 40 * (κ * logStar1 n * R) + 1476 * R := by
      calc (20 * κ * logStar1 n + 738) * (2 * P) ≤ (20 * κ * logStar1 n + 738) * (2 * R) := by
            gcongr
        _ = _ := by ring
    have r3 : 60 * (κ * logStar1 n * R) + 2214 * R ≤ (60 * κ + 2214) * R * logStar1 n := by
      calc 60 * (κ * logStar1 n * R) + 2214 * R
          ≤ 60 * (κ * logStar1 n * R) + 2214 * R * logStar1 n := by
            have := Nat.le_mul_of_pos_right (2214 * R) hL
            omega
        _ = _ := by ring
    have sD := dbl_same hc hε hℓ hn hℓ' hn' (Nat.log 2 R)
      (0 + 738 * R + κ * (9 * R + 2 * P) * logStar1 n)
      (sℓ.mono (by rw [hP]; omega)) (sU.mono (by rw [hP]; omega))
    have d1 := dbl_spec hc hℓ hn (Nat.log 2 R)
    have d2 := dbl_spec hc hℓ' hn' (Nat.log 2 R)
    rw [hP] at d1 d2
    have key := grow_same hc hε b0 b1 b2 hℓ hn d1 hℓ' hn' d2 (ρ := 0)
      (A := fun _ => none) (A' := fun _ => none)
      (sℓ.mono (by omega)) sD (sU.mono (by omega)) (fun _ _ => rfl)
    simp only [Set.mem_ofPred_eq, key.center]

/-! ### Classes of labels by `log*` -/

/-- The largest number with `log* ≤ i`. -/
def tow : ℕ → ℕ
  | 0 => 1
  | i + 1 => 2 ^ (tow i + 1) - 1

theorem logStar_le_iff (i : ℕ) : ∀ m : ℕ, logStar m ≤ i ↔ m ≤ tow i := by
  induction i with
  | zero =>
    intro m
    by_cases h : m ≤ 1
    · simp [logStar_of_le_one h, tow, h]
    · have := one_le_logStar (n := m) (by omega)
      simp only [tow]
      omega
  | succ i ih =>
    intro m
    have hpos : 2 ≤ 2 ^ (tow i + 1) := by
      rw [pow_succ]
      have : 1 ≤ 2 ^ tow i := Nat.one_le_two_pow
      omega
    by_cases h : m ≤ 1
    · simp only [logStar_of_le_one h, tow]
      omega
    · rw [logStar_of_one_lt (by omega), Nat.add_le_add_iff_right, ih, ← Nat.lt_succ_iff,
        Nat.log_lt_iff_lt_pow (by omega) (by omega)]
      simp only [tow]
      omega

theorem logStar1_tow (i : ℕ) : logStar1 (tow (i + 1)) ≤ i + 1 :=
  max_le (by omega) ((logStar_le_iff _ _).2 le_rfl)

/-- The class `V_i` of the nodes whose label has `log* = i`. -/
def cls (ℓ : ℤ → ℕ) (i : ℕ) : Set ℤ := {v | logStar1 (ℓ v) = i}

theorem cls_le {ℓ : ℤ → ℕ} {i : ℕ} : ∀ u ∈ cls ℓ i, ℓ u ≤ tow i := fun _ hu =>
  (logStar_le_iff _ _).1 ((logStar_le_logStar1 _).trans (le_of_eq hu))

/-! ### Lemma 3.5: class after class -/

/-- The coloured set after the classes `1, …, i`: class `i + 1` computes its own centres, without
waiting, and then extends the current set. -/
noncomputable def stage (col : ℕ → ℕ → (ℤ → ℕ) → Set ℤ → ℤ → Fin 41) (R : ℕ) (ℓ : ℤ → ℕ) :
    ℕ → ℤ → Option (Fin 17)
  | 0 => fun _ => none
  | i + 1 => grow col (tow (i + 1)) R (2 ^ Nat.log 2 R) ℓ (cls ℓ (i + 1))
      (dbl col (tow (i + 1)) ℓ (cls ℓ (i + 1)) (Nat.log 2 R)) (stage col R ℓ i)

section Stage
variable {κ : ℕ} {col : ℕ → ℕ → (ℤ → ℕ) → Set ℤ → ℤ → Fin 41} {R : ℕ}

theorem stage_spec (hc : IsRule κ col) (hR : 1 ≤ R) {ℓ : ℤ → ℕ} (hℓ : Function.Injective ℓ)
    (i : ℕ) : Good R (stage col R ℓ i) ∧
      (∀ u, stage col R ℓ i u ≠ none → logStar1 (ℓ u) ≤ i) ∧
      ∀ u, logStar1 (ℓ u) ≤ i → ∃ s, stage col R ℓ i s ≠ none ∧ (s - u).natAbs < R := by
  obtain ⟨b1, b2⟩ := log_bounds hR
  induction i with
  | zero =>
    refine ⟨good_none R, fun _ h => absurd rfl h, fun u h => ?_⟩
    have := one_le_logStar1 (ℓ u)
    omega
  | succ i ih =>
    obtain ⟨g, d, c⟩ := ih
    obtain ⟨e, c'⟩ := grow_spec hc Nat.one_le_two_pow b1 b2 hℓ cls_le (dbl_spec hc hℓ cls_le _) g
    refine ⟨e.good, fun u hu => ?_, fun u hu => ?_⟩
    · rcases e.dom u hu with h | h
      · exact (d u h).trans (Nat.le_succ i)
      · exact le_of_eq h
    · rcases Nat.lt_or_ge i (logStar1 (ℓ u)) with h | h
      · exact c' u (show logStar1 (ℓ u) = i + 1 by omega)
      · obtain ⟨s, hs, hsu⟩ := c u h
        exact ⟨s, by rw [stage, e.keep s hs]; exact hs, hsu⟩

/-- A node keeps the output it has after its own class. -/
theorem stage_stable (hc : IsRule κ col) (hR : 1 ≤ R) {ℓ : ℤ → ℕ} (hℓ : Function.Injective ℓ)
    {u : ℤ} {i : ℕ} (hi : logStar1 (ℓ u) ≤ i) :
    stage col R ℓ i u = stage col R ℓ (logStar1 (ℓ u)) u := by
  obtain ⟨b1, b2⟩ := log_bounds hR
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    rw [← ih]
    obtain ⟨e, -⟩ := grow_spec hc Nat.one_le_two_pow b1 b2 hℓ cls_le
      (dbl_spec hc hℓ cls_le _) (stage_spec hc hR hℓ i).1
    by_cases h : stage col R ℓ i u = none
    · rw [h]
      by_contra hne
      rcases e.dom u hne with h' | h'
      · exact h' h
      · have : logStar1 (ℓ u) = i + 1 := h'
        omega
    · exact e.keep u h

/-- After class `i` the output depends on the labels within distance `O(R i)`: the centres of class
`i` cost `O(R i)` in parallel, and each class adds only `O(R)` after the previous one. -/
theorem stage_same (hc : IsRule κ col) (hR : 1 ≤ R) {ℓ ℓ' : ℤ → ℕ} {ε u u' : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hℓ : Function.Injective ℓ) (hℓ' : Function.Injective ℓ') (i : ℕ) :
    ∀ ρ : ℕ, Same ε u u' (ρ + (60 * κ + 2214) * R * i) ℓ ℓ' →
      Same ε u u' ρ (stage col R ℓ i) (stage col R ℓ' i) := by
  obtain ⟨b1, b2⟩ := log_bounds hR
  have b0 : 1 ≤ 2 ^ Nat.log 2 R := Nat.one_le_two_pow
  induction i with
  | zero => exact fun ρ _ _ _ => rfl
  | succ i ih =>
    intro ρ sℓ
    have d1 := dbl_spec hc hℓ (cls_le (i := i + 1)) (Nat.log 2 R)
    have d2 := dbl_spec hc hℓ' (cls_le (i := i + 1)) (Nat.log 2 R)
    have sV : Same ε u u' (ρ + (60 * κ + 2214) * R * (i + 1)) (fun v => v ∈ cls ℓ (i + 1))
        (fun v => v ∈ cls ℓ' (i + 1)) := fun v hv => by
      simp only [cls, Set.mem_ofPred_eq, sℓ v hv]
    have hL := logStar1_tow i
    have r1 : κ * (9 * R + 2 * 2 ^ Nat.log 2 R) * logStar1 (tow (i + 1))
        ≤ 11 * (κ * R * (i + 1)) := by
      calc κ * (9 * R + 2 * 2 ^ Nat.log 2 R) * logStar1 (tow (i + 1))
          ≤ κ * (11 * R) * (i + 1) := by gcongr; omega
        _ = _ := by ring
    have r2 : (20 * κ * logStar1 (tow (i + 1)) + 738) * (2 * 2 ^ Nat.log 2 R)
        ≤ 40 * (κ * R * (i + 1)) + 1476 * R := by
      calc (20 * κ * logStar1 (tow (i + 1)) + 738) * (2 * 2 ^ Nat.log 2 R)
          ≤ (20 * κ * (i + 1) + 738) * (2 * R) := by gcongr
        _ = _ := by ring
    have r3 : (60 * κ + 2214) * R * (i + 1) = 60 * (κ * R * (i + 1)) + 2214 * (R * i) + 2214 * R := by
      ring
    have r4 : (60 * κ + 2214) * R * (i + 1) = (60 * κ + 2214) * R * i + 60 * (κ * R) + 2214 * R := by
      ring
    refine grow_same hc hε b0 b1 b2 hℓ cls_le d1 hℓ' cls_le d2 (sℓ.mono (by omega)) ?_
      (sV.mono (by omega)) (ih _ (sℓ.mono (by omega)))
    exact dbl_same hc hε hℓ cls_le hℓ' cls_le (Nat.log 2 R) _ (sℓ.mono (by omega))
      (sV.mono (by omega))

end Stage

/-- The guarantee of [Bourreau2026Optimal] Lemma 3.5, p. 14-15, for a rule `out` that gives every
node of a labelled line `none` (not in `S`) or `some c` (in `S`, with colour `c`). -/
structure ColouredRuling (k R : ℕ) (out : (ℤ → ℕ) → ℤ → Option (Fin 17)) : Prop where
  /-- Packing `R`. -/
  pack : ∀ ℓ, Function.Injective ℓ → ∀ u v, u ≠ v → out ℓ u ≠ none → out ℓ v ≠ none →
    R ≤ (u - v).natAbs
  /-- Covering `R - 1`, by a member that has decided no later than `u`. -/
  cover : ∀ ℓ, Function.Injective ℓ → ∀ u, ∃ s, out ℓ s ≠ none ∧ (s - u).natAbs ≤ R - 1 ∧
    logStar1 (ℓ s) ≤ logStar1 (ℓ u)
  /-- Members within distance `9R - 1` have distinct colours. -/
  colour : ∀ ℓ, Function.Injective ℓ → ∀ u v, u ≠ v → out ℓ u ≠ none →
    (u - v).natAbs ≤ 9 * R - 1 → out ℓ u ≠ out ℓ v
  /-- The output at `u` depends only on the labels within distance `k R log* ℓ(u)`; it is the same
  after a shift (`ε = 1`) or a reflection (`ε = -1`) of the line. -/
  loc : ∀ ℓ ℓ', Function.Injective ℓ → Function.Injective ℓ' → ∀ ε u u' : ℤ,
    (ε = 1 ∨ ε = -1) → Same ε u u' (k * R * logStar1 (ℓ u)) ℓ ℓ' → out ℓ u = out ℓ' u'

/-- **[Bourreau2026Optimal] Lemma 3.5, p. 14-15**, over Lemma 2.1: one constant `k`, and for every
`R ≥ 1` a coloured ruling set of the labelled line with 17 colours. -/
theorem ruling_colours (h : ColourRule 40) :
    ∃ k : ℕ, ∀ R : ℕ, 1 ≤ R → ∃ out, ColouredRuling k R out := by
  obtain ⟨κ, col, hc⟩ := h.exists_rule
  refine ⟨60 * κ + 2214, fun R hR => ⟨fun ℓ u => stage col R ℓ (logStar1 (ℓ u)) u, ?_, ?_, ?_, ?_⟩⟩
  · intro ℓ hℓ u v huv hu hv
    rw [← stage_stable hc hR hℓ (le_max_left _ (logStar1 (ℓ v)))] at hu
    rw [← stage_stable hc hR hℓ (le_max_right (logStar1 (ℓ u)) _)] at hv
    exact (stage_spec hc hR hℓ _).1.pack u v huv hu hv
  · intro ℓ hℓ u
    obtain ⟨-, d, c⟩ := stage_spec hc hR hℓ (logStar1 (ℓ u))
    obtain ⟨s, hs, hsu⟩ := c u le_rfl
    exact ⟨s, by rwa [← stage_stable hc hR hℓ (d s hs)], by omega, d s hs⟩
  · intro ℓ hℓ u v huv hu hd
    rw [← stage_stable hc hR hℓ (le_max_left _ (logStar1 (ℓ v)))] at hu ⊢
    rw [← stage_stable hc hR hℓ (le_max_right (logStar1 (ℓ u)) _)]
    exact (stage_spec hc hR hℓ _).1.col u v huv hu hd
  · intro ℓ ℓ' hℓ hℓ' ε u u' hε hs
    have := stage_same hc hR hε hℓ hℓ' (logStar1 (ℓ u)) 0 (hs.mono (by omega))
    simp only [this.center, ← hs.center]

/-- Lemma 3.5, item 2: from the labels within distance `(k + 1) R log* ℓ(u)`, a node `u` knows the
output of every node within distance `R - 1` that has decided no later than `u`; by `cover` one of
them is in `S`. -/
theorem ColouredRuling.known {k R : ℕ} {out : (ℤ → ℕ) → ℤ → Option (Fin 17)}
    (h : ColouredRuling k R out) {ℓ ℓ' : ℤ → ℕ} (hℓ : Function.Injective ℓ)
    (hℓ' : Function.Injective ℓ') {ε u u' : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hs : Same ε u u' ((k + 1) * R * logStar1 (ℓ u)) ℓ ℓ') {s : ℤ}
    (hsu : (s - u).natAbs ≤ R - 1) (hsl : logStar1 (ℓ s) ≤ logStar1 (ℓ u)) :
    out ℓ s = out ℓ' (mir ε u u' s) := by
  refine h.loc ℓ ℓ' hℓ hℓ' ε s _ hε (hs.shift ?_)
  have h1 : k * R * logStar1 (ℓ s) ≤ k * R * logStar1 (ℓ u) := by gcongr
  have h2 : R ≤ R * logStar1 (ℓ u) := Nat.le_mul_of_pos_right _ (one_le_logStar1 _)
  have h3 : (k + 1) * R * logStar1 (ℓ u) = k * R * logStar1 (ℓ u) + R * logStar1 (ℓ u) := by ring
  omega

/-! ### The hypothesis holds (task #6855) -/

/-- The colouring half of Lemma 2.1 on the labelled line, from the list colouring of
`LocalColouring.lean` with all lists equal to `{0, …, Δ}`. -/
theorem colourRule (Δ : ℕ) : ColourRule Δ := by
  refine ⟨LocalColouring.localConst Δ, fun r n => ⟨fun ℓ U v => Fin.ofNat (Δ + 1)
    (LocalColouring.listColour Δ (LocalColouring.linePower r U) ℓ
      (fun _ => Finset.range (Δ + 1)) v), ?_, ?_⟩⟩
  · intro ℓ U h u hu v hv huv hd
    have hdeg : ∀ x, ((LocalColouring.linePower r U).neighborSet x).encard ≤ Δ := by
      intro x
      by_cases hx : x ∈ U
      · refine (Set.encard_le_encard fun y hy => ?_).trans (h.2.2 x hx)
        obtain ⟨-, hy, hne, hd⟩ := hy
        exact ⟨hy, hne.symm, by rw [Int.abs_eq_natAbs] at hd; omega⟩
      · have : (LocalColouring.linePower r U).neighborSet x = ∅ :=
          Set.eq_empty_of_forall_notMem fun y hy => hx hy.1
        rw [this]
        simp
    have hlt : ∀ x, ((LocalColouring.linePower r U).neighborSet x).encard <
        ((Finset.range (Δ + 1)).card : ℕ∞) := fun x => (hdeg x).trans_lt (by
      rw [Finset.card_range]
      exact_mod_cast Nat.lt_succ_self Δ)
    have hne := LocalColouring.listColour_ne hdeg (fun _ _ ha e => ha.2.2.1 (h.1 e)) hlt
      (show (LocalColouring.linePower r U).Adj u v from
        ⟨hu, hv, huv, by rw [Int.abs_eq_natAbs]; omega⟩)
    have hm : ∀ x, LocalColouring.listColour Δ (LocalColouring.linePower r U) ℓ
        (fun _ => Finset.range (Δ + 1)) x < Δ + 1 := fun x =>
      Finset.mem_range.1 (LocalColouring.listColour_mem (ψ := fun _ => Finset.range (Δ + 1)) (hlt x))
    intro heq
    have := congrArg Fin.val heq
    simp only [Fin.ofNat, Nat.mod_eq_of_lt (hm _)] at this
    exact hne this
  · intro ℓ U ℓ' U' ε u u' h _ hε hu sℓ sU
    let e : ℤ ≃ ℤ := ⟨mir ε u u', mir ε u' u, mir_inv hε u' u, mir_inv hε u u'⟩
    have he : ∀ x y, |e x - e y| = |x - y| := fun x y => by
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      exact congrArg Nat.cast (mir_dist hε u u' x y)
    have hb : ∀ x, |x - u| ≤ r * (LocalColouring.localConst Δ * logStar1 (ℓ u) : ℕ) →
        (x - u).natAbs ≤ LocalColouring.localConst Δ * r * logStar1 n := by
      intro x hx
      rw [Int.abs_eq_natAbs] at hx
      have h1 : (x - u).natAbs ≤ r * (LocalColouring.localConst Δ * logStar1 (ℓ u)) := by
        exact_mod_cast hx
      calc _ ≤ r * (LocalColouring.localConst Δ * logStar1 n) :=
            h1.trans (by gcongr; exact logStar1_mono (h.2.1 u hu))
        _ = _ := by ring
    have key := LocalColouring.listColour_line Δ e (v := u) he
      (ψ := fun _ => Finset.range (Δ + 1)) (ψ' := fun _ => Finset.range (Δ + 1))
      (fun x hx => (sℓ x (hb x hx)).symm) (fun x hx _ => iff_of_eq (sU x (hb x hx)).symm)
      (fun _ _ _ => rfl)
    have hu' : e u = u' := mir_self ε u u'
    rw [hu'] at key
    simp only [key]

/-- Lemma 3.5 without hypothesis: `ruling_colours` with the colouring of `LocalColouring.lean`. -/
theorem exists_colouredRuling : ∃ k : ℕ, ∀ R : ℕ, 1 ≤ R → ∃ out, ColouredRuling k R out :=
  ruling_colours (colourRule 40)

end MobilityMatters.Survey.Rendezvous.NodeLabels
