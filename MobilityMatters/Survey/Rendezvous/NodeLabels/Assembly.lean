module

public import MobilityMatters.Survey.Rendezvous.NodeLabels.RulingColours
public import MobilityMatters.Survey.Rendezvous.NodeLabels.LineSchedule
public import MobilityMatters.Survey.Rendezvous.NodeLabels.RingReduction
public import MobilityMatters.Formalization.Bound.Rendezvous.NodeLabelsPaths

@[expose] public section

/-!
# Rendezvous on rings with labelled nodes: Corollary 1.2 of [Bourreau2026Optimal] (hub task #6859)

Assembly of the parts L1 to L6 of the contract of hub task #6842 at `model_node_labels_paths`: the
rule for coloured ruling sets (#6855, #6856), the schedule on the integer line (#6857) and the ring
reduction (#6858) give `bourreauUpper`, and with it the generated row 1.  Source:
[Bourreau2026Optimal] (arXiv 2505.04564v2).

| source | Lean name | status |
|---|---|---|
| [Bourreau2026Optimal] Lemma 3.5, p. 14-15, in the form the schedule uses | `exists_scheduleRuling` | PROVED, for a changed algorithm (below) |
| Theorem 1.1, p. 3 (integer line, radius `D` for `ℓ_min`) | `lineRendezvous_of_ruling` with `exists_scheduleRuling` | PROVED, as a lemma on walks; no row on the infinite line is claimed |
| Corollary 1.2, p. 3 (proof: section 5, p. 22), on rings | `bourreauUpper_holds` | PROVED |
| row 1, `obligation_Bourreau2026Optimal_node_labels_paths_1` (with the bound of Corollary 1.2 since 27 Dec 2026) | `obligation_Bourreau2026Optimal_node_labels_paths_1` | PROVED |
| Corollary 1.2 on finite paths | none | NOT FORMALISED (the model has rings only) |
| row 0, `obligation_Miller2025Fast_node_labels_paths_0` ([Miller2025Fast] Theorem 5.31, p. 62) | none here | PROVED in `ArvNoD.lean` |
| row 2, `obligation_Miller2025Fast_node_labels_paths_2` (known `d`) | none | NOT STATED at this model |

**Remark on row 0.**  `millerUpper_of_bourreauUpper` (model file) turns `bourreauUpper_holds` into the
bound `millerUpper`.  The algorithm behind it is Bourreau's, not Miller and Pelc's `Arv-noD`, so this is
no proof of their theorem, and row 0 is not claimed here.

## The step between #6856 and #6857

The two accepted files have different interfaces for Lemma 3.5, and the first does not give the second:

* `NodeLabels.ColouredRuling` (#6856): a node `u` knows, from the labels within `O(R log* ℓ(u))`, the
  output of the nodes `s` within distance `R - 1` with `log* ℓ(s) ≤ log* ℓ(u)`
  (`ColouredRuling.known`).  This is item 2 of the lemma for the members present when `u` commits.
* `LineSchedule.ColouredRuling` (#6857): `u` knows the output of EVERY node within distance `R - 1`
  (`mem_local`, `colour_local`).  So no node of a later class may join within distance `R - 1` of `u`
  after `u` has decided.  The source does not state this, and its Algorithm 3 does not ensure it as
  written: it covers only the nodes of the class itself, so a node of a later class next to `u` can
  still be uncovered and join (argued by hand, not in Lean).  The source's schedule needs only the members
  known to the simulated nodes (line 8 of Algorithm 5, p. 17), so this is a difference between the two
  Lean files, not a gap in the source.

Here the stronger property is proved, for a rule changed once more (section 2).  Class `i` computes its
centres as before, an `(R, R - 1)`-ruling set of the nodes with `log* ℓ = i` (`path_ruling_set`), now
coloured with 27 colours, distinct within distance `13R`.  Then every centre adds nodes until all nodes
within distance `R - 1` of class `i`, of whatever label, have a member within distance `R - 1`
(`near`, `layer_covers`); four slots per colour are enough (`rep_covers`).  A covered node can never
join, so the output around a decided node is final (`layer_stable`).  The time stays `O(R i)`
(`layer_same`), and the number of colours of the ruling set stays 17.

The proof of `lineRendezvous_of_ruling` is the one announced in the notes of #6858.
-/

namespace MobilityMatters.Survey.Rendezvous.NodeLabels.Assembly

open MobilityMatters.Assemble.GraphAgents.NodeLabelledView
open MobilityMatters.Formalization
open MobilityMatters.Survey.Rendezvous.Models

/-! ## 1. Slots with a wider reach

`slot` of `RulingColours.lean` with centres that reach `p - 1 < 2R` instead of `p - 1 < R`. -/

section Wide
variable {q : ℕ} {ℓ ℓ' : ℤ → ℕ} {U U' : Set ℤ} {ψ ψ' : ℤ → Option (Fin q)} {R p : ℕ} {c : Fin q}
  {A A' : ℤ → Option (Fin 17)} {ε u u' : ℤ}

/-- `pick_same` for a reach `p ≤ 2R`. -/
theorem pick_same_wide (hε : ε = 1 ∨ ε = -1) (hp : p ≤ 2 * R) (hℓ : Same ε u u' (9 * R) ℓ ℓ')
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

/-- `slot_same` for a reach `p ≤ 2R`: a slot reads up to distance `9R`. -/
theorem slot_same_wide (hε : ε = 1 ∨ ε = -1) (hp : p ≤ 2 * R) {ρ : ℕ}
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
    ⟨pick_same_wide hε hp sℓ sU sψ sA,
      pick_same_wide hε hp (sℓ.symm hε) (sU.symm hε) (sψ.symm hε) (sA.symm hε)⟩
  have hX : used R A v = used R A' (mir ε u u' v) :=
    (used_sub hε sA).antisymm (used_sub hε (sA.symm hε))
  unfold slot
  rw [hX, sA.center]
  by_cases h : Pick ℓ U ψ R p c A v
  · rw [ite_eq_left h, ite_eq_left (hP.1 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hP.2 h')]

end Wide

/-- `m` slots of one colour, one after the other. -/
noncomputable def rep {q : ℕ} (ℓ : ℤ → ℕ) (U : Set ℤ) (ψ : ℤ → Option (Fin q)) (R : ℕ) (c : Fin q) :
    ℕ → (ℤ → Option (Fin 17)) → ℤ → Option (Fin 17)
  | 0, A => A
  | m + 1, A => slot ℓ U ψ R (2 * R) c (rep ℓ U ψ R c m A)

/-- Four slots for every colour of the list, one colour after the other. -/
noncomputable def sweep {q : ℕ} (ℓ : ℤ → ℕ) (U : Set ℤ) (ψ : ℤ → Option (Fin q)) (R : ℕ) :
    List (Fin q) → (ℤ → Option (Fin 17)) → ℤ → Option (Fin 17)
  | [], A => A
  | c :: l, A => sweep ℓ U ψ R l (rep ℓ U ψ R c 4 A)

section Sweep
variable {q : ℕ} {ℓ : ℤ → ℕ} {U : Set ℤ} {ψ : ℤ → Option (Fin q)} {R : ℕ}

theorem rep_spec (hR : 1 ≤ R) (hℓ : Function.Injective ℓ)
    (hψ : ∀ a b, a ≠ b → ψ a ≠ none → ψ a = ψ b → 9 * R + 2 * (2 * R) < (a - b).natAbs)
    {A : ℤ → Option (Fin 17)} (hA : Good R A) (c : Fin q) (m : ℕ) :
    Good R (rep ℓ U ψ R c m A) ∧ ∀ v, A v ≠ none → rep ℓ U ψ R c m A v = A v := by
  induction m with
  | zero => exact ⟨hA, fun _ _ => rfl⟩
  | succ m ih =>
    refine ⟨slot_good hR hℓ hψ ih.1, fun v hv => ?_⟩
    have h := ih.2 v hv
    exact (slot_of_some hR (by rwa [h])).trans h

/-- As long as `u` is not covered, every slot adds one more member near the centre `x`. -/
theorem rep_count (hR : 1 ≤ R) {A : ℤ → Option (Fin 17)} {c : Fin q} {x u : ℤ} (hx : ψ x = some c)
    (hu : (u - x).natAbs < 2 * R) (huU : u ∈ U) (m : ℕ) :
    (∃ s, rep ℓ U ψ R c m A s ≠ none ∧ (s - u).natAbs < R) ∨
      ∃ F : Finset ℤ, F.card = m ∧ (∀ v ∈ F, rep ℓ U ψ R c m A v ≠ none ∧ (v - x).natAbs < 2 * R) ∧
        ∀ v ∈ F, ∀ w ∈ F, v ≠ w → R ≤ (v - w).natAbs := by
  induction m with
  | zero => exact .inr ⟨∅, rfl, by simp, by simp⟩
  | succ m ih =>
    have keep : ∀ s, rep ℓ U ψ R c m A s ≠ none → rep ℓ U ψ R c (m + 1) A s ≠ none :=
      fun s hs => by rw [rep, slot_of_some hR hs]; exact hs
    rcases ih with ⟨s, hs, hsu⟩ | ⟨F, hF, hF1, hF2⟩
    · exact .inl ⟨s, keep s hs, hsu⟩
    · by_cases hcov : ∃ s, rep ℓ U ψ R c m A s ≠ none ∧ (s - u).natAbs < R
      · obtain ⟨s, hs, hsu⟩ := hcov
        exact .inl ⟨s, keep s hs, hsu⟩
      push Not at hcov
      obtain ⟨v, hv, hcv, hv'⟩ := slot_adds (ℓ := ℓ) hx hu (⟨huU, hcov⟩ : Cand U R _ u)
      have hfar : ∀ w ∈ F, R ≤ (w - v).natAbs := fun w hw => hcv.2 w (hF1 w hw).1
      have hvF : v ∉ F := fun h => by have := hfar v h; simp at this; omega
      refine .inr ⟨insert v F, by rw [Finset.card_insert_of_notMem hvF, hF], ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact ⟨hv', hv⟩
        · exact ⟨keep w (hF1 w hw).1, (hF1 w hw).2⟩
      · intro a ha b hb hab
        rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
        · exact absurd rfl hab
        · have := hfar b hb'; omega
        · exact hfar a ha'
        · exact hF2 a ha' b hb' hab

/-- Fewer than five nodes within distance `2R - 1` of `x` are pairwise at distance at least `R`. -/
theorem card_le_four (hR : 1 ≤ R) {x : ℤ} {F : Finset ℤ} (h1 : ∀ v ∈ F, (v - x).natAbs < 2 * R)
    (h2 : ∀ v ∈ F, ∀ w ∈ F, v ≠ w → R ≤ (v - w).natAbs) : F.card ≤ 4 := by
  rw [← Finset.card_range 4]
  refine Finset.card_le_card_of_injOn (fun v => (v - x + 2 * R).toNat / R) ?_ ?_
  · intro v hv
    have := h1 v hv
    simp only [Finset.coe_range, Set.mem_Iio]
    exact (Nat.div_lt_iff_lt_mul hR).2 (by omega)
  · intro a ha b hb hab
    by_contra hne
    have ha1 := h1 a ha
    have hb1 := h1 b hb
    have h := h2 a ha b hb hne
    have e1 := Nat.div_add_mod (a - x + 2 * R).toNat R
    have e2 := Nat.div_add_mod (b - x + 2 * R).toNat R
    have l1 := Nat.mod_lt (a - x + 2 * R).toNat hR
    have l2 := Nat.mod_lt (b - x + 2 * R).toNat hR
    simp only at hab
    rw [hab] at e1
    generalize R * ((b - x + 2 * R).toNat / R) = z at e1 e2
    omega

/-- After four slots of colour `c` every node of `U` within distance `2R - 1` of a centre of colour
`c` is covered. -/
theorem rep_covers (hR : 1 ≤ R) {A : ℤ → Option (Fin 17)} {c : Fin q} {x u : ℤ} (hx : ψ x = some c)
    (hu : (u - x).natAbs < 2 * R) (huU : u ∈ U) :
    ∃ s, rep ℓ U ψ R c 4 A s ≠ none ∧ (s - u).natAbs < R := by
  rcases rep_count (ℓ := ℓ) (A := A) hR hx hu huU 4 with h | ⟨F, hF, hF1, hF2⟩
  · exact h
  by_contra hcon
  push Not at hcon
  have hfar : ∀ w ∈ F, R ≤ (w - u).natAbs := fun w hw => hcon w (hF1 w hw).1
  have huF : u ∉ F := fun h => by have := hfar u h; simp at this; omega
  have := card_le_four hR (x := x) (F := insert u F)
    (fun v hv => by
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hu
      · exact (hF1 v hv).2)
    (fun a ha b hb hab => by
      rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact absurd rfl hab
      · have := hfar b hb'; omega
      · exact hfar a ha'
      · exact hF2 a ha' b hb' hab)
  rw [Finset.card_insert_of_notMem huF, hF] at this
  omega

theorem sweep_spec (hR : 1 ≤ R) (hℓ : Function.Injective ℓ)
    (hψ : ∀ a b, a ≠ b → ψ a ≠ none → ψ a = ψ b → 9 * R + 2 * (2 * R) < (a - b).natAbs)
    (l : List (Fin q)) : ∀ A : ℤ → Option (Fin 17), Good R A →
      Good R (sweep ℓ U ψ R l A) ∧ (∀ v, A v ≠ none → sweep ℓ U ψ R l A v = A v) ∧
      ∀ c ∈ l, ∀ x, ψ x = some c → ∀ u ∈ U, (u - x).natAbs < 2 * R →
        ∃ s, sweep ℓ U ψ R l A s ≠ none ∧ (s - u).natAbs < R := by
  induction l with
  | nil => exact fun A hA => ⟨hA, fun _ _ => rfl, by simp⟩
  | cons c l ih =>
    intro A hA
    obtain ⟨g, k⟩ := rep_spec (U := U) hR hℓ hψ hA c 4
    obtain ⟨g', k', cov⟩ := ih _ g
    refine ⟨g', fun v hv => ?_, fun d hd x hx u hu hux => ?_⟩
    · have := k v hv
      exact (k' v (by rwa [this])).trans this
    · rcases List.mem_cons.1 hd with rfl | hd
      · obtain ⟨s, hs, hsu⟩ := rep_covers (ℓ := ℓ) (A := A) hR hx hux hu
        exact ⟨s, by rw [sweep, k' s hs]; exact hs, hsu⟩
      · exact cov d hd x hx u hu hux

end Sweep

section SweepLocal
variable {q : ℕ} {ℓ ℓ' : ℤ → ℕ} {U U' : Set ℤ} {ψ ψ' : ℤ → Option (Fin q)} {R : ℕ} {ε u u' : ℤ}

theorem rep_same (hε : ε = 1 ∨ ε = -1) {A A' : ℤ → Option (Fin 17)} (c : Fin q) (m : ℕ) :
    ∀ ρ, Same ε u u' (ρ + m * (9 * R)) ℓ ℓ' →
      Same ε u u' (ρ + m * (9 * R)) (fun v => v ∈ U) (fun v => v ∈ U') →
      Same ε u u' (ρ + m * (9 * R)) ψ ψ' → Same ε u u' (ρ + m * (9 * R)) A A' →
      Same ε u u' ρ (rep ℓ U ψ R c m A) (rep ℓ' U' ψ' R c m A') := by
  induction m with
  | zero => intro ρ _ _ _ hA; simpa [rep] using hA
  | succ m ih =>
    intro ρ hℓ hU hψ hA
    have e : ρ + (m + 1) * (9 * R) = ρ + 9 * R + m * (9 * R) := by ring
    rw [e] at hℓ hU hψ hA
    have h : ρ + 9 * R ≤ ρ + 9 * R + m * (9 * R) := Nat.le_add_right _ _
    exact slot_same_wide hε le_rfl (hℓ.mono h) (hU.mono h) (hψ.mono h) (ih _ hℓ hU hψ hA)

theorem sweep_same (hε : ε = 1 ∨ ε = -1) {ρ : ℕ} (l : List (Fin q)) :
    ∀ A A' : ℤ → Option (Fin 17), Same ε u u' (ρ + l.length * (36 * R)) ℓ ℓ' →
      Same ε u u' (ρ + l.length * (36 * R)) (fun v => v ∈ U) (fun v => v ∈ U') →
      Same ε u u' (ρ + l.length * (36 * R)) ψ ψ' → Same ε u u' (ρ + l.length * (36 * R)) A A' →
      Same ε u u' ρ (sweep ℓ U ψ R l A) (sweep ℓ' U' ψ' R l A') := by
  induction l with
  | nil => intro A A' _ _ _ hA; simpa [sweep] using hA
  | cons c l ih =>
    intro A A' hℓ hU hψ hA
    have e : ρ + (c :: l).length * (36 * R) = ρ + l.length * (36 * R) + 4 * (9 * R) := by
      rw [List.length_cons]; ring
    rw [e] at hℓ hU hψ hA
    have h : ρ + l.length * (36 * R) ≤ ρ + l.length * (36 * R) + 4 * (9 * R) := Nat.le_add_right _ _
    exact ih _ _ (hℓ.mono h) (hU.mono h) (hψ.mono h) (rep_same hε c 4 _ hℓ hU hψ hA)

end SweepLocal

/-! ## 2. The rule: class `i` covers everything within distance `R - 1` of its nodes -/

/-- The two subroutines for a fixed `R`, with their constants: `C n ℓ V` is an `(R, R - 1)`-ruling set
of a set `V` of nodes with labels at most `n` (Lemma 3.4), and `col n ℓ V` colours the nodes of `V`,
distinct within distance `13R` (Lemma 2.1). -/
structure Sub (k₀ κ R : ℕ) (C : ℕ → (ℤ → ℕ) → Set ℤ → Set ℤ)
    (col : ℕ → (ℤ → ℕ) → Set ℤ → ℤ → Fin 27) : Prop where
  ruling : ∀ n ℓ V, Function.Injective ℓ → (∀ u ∈ V, ℓ u ≤ n) → IsRulingSet V (C n ℓ V) R (R - 1)
  ruling_loc : ∀ n ℓ V ℓ' V' ε u u', Function.Injective ℓ → (∀ u ∈ V, ℓ u ≤ n) →
    Function.Injective ℓ' → (∀ u ∈ V', ℓ' u ≤ n) → (ε = 1 ∨ ε = -1) →
    Same ε u u' (k₀ * R * logStar1 n) ℓ ℓ' →
    Same ε u u' (k₀ * R * logStar1 n) (fun v => v ∈ V) (fun v => v ∈ V') →
    (u ∈ C n ℓ V ↔ u' ∈ C n ℓ' V')
  proper : ∀ n ℓ V, Adm 26 (13 * R) n ℓ V → ∀ u ∈ V, ∀ v ∈ V, u ≠ v → (u - v).natAbs ≤ 13 * R →
    col n ℓ V u ≠ col n ℓ V v
  col_loc : ∀ n ℓ V ℓ' V' ε u u', Adm 26 (13 * R) n ℓ V → Adm 26 (13 * R) n ℓ' V' →
    (ε = 1 ∨ ε = -1) → u ∈ V → Same ε u u' (κ * (13 * R) * logStar1 n) ℓ ℓ' →
    Same ε u u' (κ * (13 * R) * logStar1 n) (fun v => v ∈ V) (fun v => v ∈ V') →
    col n ℓ V u = col n ℓ' V' u'

/-- The subroutines exist, with constants that do not depend on `R`. -/
theorem exists_sub : ∃ k₀ κ : ℕ, ∀ R : ℕ, 1 ≤ R → ∃ C col, Sub k₀ κ R C col := by
  obtain ⟨k₀, h⟩ := path_ruling_set (colourRule 40)
  obtain ⟨κ, h'⟩ := colourRule 26
  refine ⟨k₀, κ, fun R hR => ?_⟩
  choose C h1 h2 using fun n => h R n hR
  choose col h3 h4 using fun n => h' (13 * R) n
  exact ⟨C, col, ⟨h1, h2, h3, h4⟩⟩

/-- The nodes within distance `R - 1` of class `i`. -/
def near (R : ℕ) (ℓ : ℤ → ℕ) (i : ℕ) : Set ℤ := {w | ∃ u ∈ cls ℓ i, (w - u).natAbs ≤ R - 1}

open Classical in
/-- The centres of class `i` with their colours. -/
noncomputable def ctr (C : ℕ → (ℤ → ℕ) → Set ℤ → Set ℤ) (col : ℕ → (ℤ → ℕ) → Set ℤ → ℤ → Fin 27)
    (ℓ : ℤ → ℕ) (i : ℕ) : ℤ → Option (Fin 27) := fun v =>
  if v ∈ C (tow i) ℓ (cls ℓ i) then some (col (tow i) ℓ (C (tow i) ℓ (cls ℓ i)) v) else none

/-- The coloured set after the classes `1, …, i`. -/
noncomputable def layer (C : ℕ → (ℤ → ℕ) → Set ℤ → Set ℤ) (col : ℕ → (ℤ → ℕ) → Set ℤ → ℤ → Fin 27)
    (R : ℕ) (ℓ : ℤ → ℕ) : ℕ → ℤ → Option (Fin 17)
  | 0 => fun _ => none
  | i + 1 => sweep ℓ (near R ℓ (i + 1)) (ctr C col ℓ (i + 1)) R (List.finRange 27) (layer C col R ℓ i)

section Layer
variable {k₀ κ R : ℕ} {C : ℕ → (ℤ → ℕ) → Set ℤ → Set ℤ} {col : ℕ → (ℤ → ℕ) → Set ℤ → ℤ → Fin 27}

theorem Sub.adm (H : Sub k₀ κ R C col) (hR : 1 ≤ R) {ℓ : ℤ → ℕ} (hℓ : Function.Injective ℓ) (i : ℕ) :
    Adm 26 (13 * R) (tow i) ℓ (C (tow i) ℓ (cls ℓ i)) := by
  have hC := H.ruling (tow i) ℓ (cls ℓ i) hℓ cls_le
  exact ⟨hℓ, fun u hu => cls_le u (hC.sub hu), fun u hu =>
    packed_card (m := 13) hR hC.pack (fun a ha hne => hC.pack a ha u hu hne) (by omega)⟩

theorem ctr_far (H : Sub k₀ κ R C col) (hR : 1 ≤ R) {ℓ : ℤ → ℕ} (hℓ : Function.Injective ℓ) (i : ℕ)
    (a b : ℤ) (hab : a ≠ b) (ha : ctr C col ℓ i a ≠ none) (h : ctr C col ℓ i a = ctr C col ℓ i b) :
    9 * R + 2 * (2 * R) < (a - b).natAbs := by
  by_contra hle
  unfold ctr at ha h
  by_cases haC : a ∈ C (tow i) ℓ (cls ℓ i)
  · by_cases hbC : b ∈ C (tow i) ℓ (cls ℓ i)
    · rw [ite_eq_left haC, ite_eq_left hbC] at h
      exact H.proper _ _ _ (H.adm hR hℓ i) a haC b hbC hab (by omega) (Option.some_injective _ h)
    · rw [ite_eq_left haC, ite_eq_right hbC] at h
      exact absurd h (by simp)
  · exact ha (ite_eq_right haC)

theorem layer_step (H : Sub k₀ κ R C col) (hR : 1 ≤ R) {ℓ : ℤ → ℕ} (hℓ : Function.Injective ℓ) (i : ℕ)
    (g : Good R (layer C col R ℓ i)) : Good R (layer C col R ℓ (i + 1)) ∧
      (∀ v, layer C col R ℓ i v ≠ none → layer C col R ℓ (i + 1) v = layer C col R ℓ i v) ∧
      ∀ w ∈ near R ℓ (i + 1), ∃ s, layer C col R ℓ (i + 1) s ≠ none ∧ (s - w).natAbs < R := by
  obtain ⟨g', k, cov⟩ := sweep_spec (U := near R ℓ (i + 1)) hR hℓ (ctr_far H hR hℓ (i + 1))
    (List.finRange 27) _ g
  refine ⟨g', k, fun w hw => ?_⟩
  obtain ⟨u, hu, hwu⟩ := id hw
  obtain ⟨x, hx, hux⟩ := (H.ruling (tow (i + 1)) ℓ (cls ℓ (i + 1)) hℓ cls_le).cover u hu
  exact cov _ (List.mem_finRange (col (tow (i + 1)) ℓ (C (tow (i + 1)) ℓ (cls ℓ (i + 1))) x)) x
    (ite_eq_left hx) w hw (by omega)

theorem layer_good (H : Sub k₀ κ R C col) (hR : 1 ≤ R) {ℓ : ℤ → ℕ} (hℓ : Function.Injective ℓ)
    (i : ℕ) : Good R (layer C col R ℓ i) := by
  induction i with
  | zero => exact good_none R
  | succ i ih => exact (layer_step H hR hℓ i ih).1

/-- Members stay, with their colours. -/
theorem layer_keep (H : Sub k₀ κ R C col) (hR : 1 ≤ R) {ℓ : ℤ → ℕ} (hℓ : Function.Injective ℓ)
    {i j : ℕ} (hij : i ≤ j) {v : ℤ} (hv : layer C col R ℓ i v ≠ none) :
    layer C col R ℓ j v = layer C col R ℓ i v := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih => exact ((layer_step H hR hℓ j (layer_good H hR hℓ j)).2.1 v (by rwa [ih])).trans ih

/-- After class `log* ℓ(u)` every node within distance `R - 1` of `u` is covered. -/
theorem layer_covers (H : Sub k₀ κ R C col) (hR : 1 ≤ R) {ℓ : ℤ → ℕ} (hℓ : Function.Injective ℓ)
    {u w : ℤ} (hw : (w - u).natAbs ≤ R - 1) :
    ∃ s, layer C col R ℓ (logStar1 (ℓ u)) s ≠ none ∧ (s - w).natAbs < R := by
  obtain ⟨i, hi⟩ : ∃ i, logStar1 (ℓ u) = i + 1 :=
    ⟨logStar1 (ℓ u) - 1, by have := one_le_logStar1 (ℓ u); omega⟩
  rw [hi]
  exact (layer_step H hR hℓ i (layer_good H hR hℓ i)).2.2 w ⟨u, hi, hw⟩

/-- **No node joins later within distance `R - 1` of a node that has decided.** -/
theorem layer_stable (H : Sub k₀ κ R C col) (hR : 1 ≤ R) {ℓ : ℤ → ℕ} (hℓ : Function.Injective ℓ)
    {u w : ℤ} (hw : (w - u).natAbs ≤ R - 1) {j : ℕ} (hj : logStar1 (ℓ u) ≤ j) :
    layer C col R ℓ j w = layer C col R ℓ (logStar1 (ℓ u)) w := by
  by_cases h : layer C col R ℓ (logStar1 (ℓ u)) w = none
  · rw [h]
    by_contra hne
    obtain ⟨s, hs, hsw⟩ := layer_covers H hR hℓ hw
    have hs' : layer C col R ℓ j s ≠ none := by rwa [layer_keep H hR hℓ hj hs]
    have hne' : s ≠ w := by rintro rfl; exact hs h
    have := (layer_good H hR hℓ j).pack s w hne' hs' hne
    omega
  · exact layer_keep H hR hℓ hj h

/-- After class `i` the output depends on the labels within distance `O(R i)`. -/
theorem layer_same (H : Sub k₀ κ R C col) (hR : 1 ≤ R) {ℓ ℓ' : ℤ → ℕ} {ε u u' : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hℓ : Function.Injective ℓ) (hℓ' : Function.Injective ℓ') (i : ℕ) :
    ∀ ρ : ℕ, Same ε u u' (ρ + (13 * κ + k₀ + 973) * R * i) ℓ ℓ' →
      Same ε u u' ρ (layer C col R ℓ i) (layer C col R ℓ' i) := by
  induction i with
  | zero => exact fun ρ _ _ _ => rfl
  | succ i ih =>
    intro ρ sℓ
    have hL := logStar1_tow i
    have r1 : κ * (13 * R) * logStar1 (tow (i + 1)) ≤ 13 * (κ * R * (i + 1)) := by
      calc κ * (13 * R) * logStar1 (tow (i + 1)) ≤ κ * (13 * R) * (i + 1) := by gcongr
        _ = _ := by ring
    have r2 : k₀ * R * logStar1 (tow (i + 1)) ≤ k₀ * R * (i + 1) := by gcongr
    have r3 : (13 * κ + k₀ + 973) * R * (i + 1)
        = 13 * (κ * R * (i + 1)) + k₀ * R * (i + 1) + 973 * (R * i) + 973 * R := by ring
    have r4 : (13 * κ + k₀ + 973) * R * (i + 1)
        = (13 * κ + k₀ + 973) * R * i + 13 * (κ * R) + k₀ * R + 973 * R := by ring
    have sV : Same ε u u' (ρ + (13 * κ + k₀ + 973) * R * (i + 1)) (fun v => v ∈ cls ℓ (i + 1))
        (fun v => v ∈ cls ℓ' (i + 1)) := fun v hv => by
      simp only [cls, Set.mem_ofPred_eq, sℓ v hv]
    have sC : Same ε u u' (ρ + 972 * R + κ * (13 * R) * logStar1 (tow (i + 1)))
        (fun v => v ∈ C (tow (i + 1)) ℓ (cls ℓ (i + 1)))
        (fun v => v ∈ C (tow (i + 1)) ℓ' (cls ℓ' (i + 1))) := fun v hv =>
      propext (H.ruling_loc _ _ _ _ _ ε v _ hℓ cls_le hℓ' cls_le hε
        (sℓ.shift (by omega)) (sV.shift (by omega)))
    have sψ : Same ε u u' (ρ + 972 * R) (ctr C col ℓ (i + 1)) (ctr C col ℓ' (i + 1)) := by
      intro v hv
      have tC := sC.shift (v := v) (ρ' := κ * (13 * R) * logStar1 (tow (i + 1))) (by omega)
      have tℓ := sℓ.shift (v := v) (ρ' := κ * (13 * R) * logStar1 (tow (i + 1))) (by omega)
      have hv' : (v ∈ C (tow (i + 1)) ℓ (cls ℓ (i + 1)))
          = (mir ε u u' v ∈ C (tow (i + 1)) ℓ' (cls ℓ' (i + 1))) := tC.center
      unfold ctr
      by_cases h : v ∈ C (tow (i + 1)) ℓ (cls ℓ (i + 1))
      · rw [ite_eq_left h, ite_eq_left (hv' ▸ h),
          H.col_loc _ _ _ _ _ ε v _ (H.adm hR hℓ _) (H.adm hR hℓ' _) hε h tℓ tC]
      · rw [ite_eq_right h, ite_eq_right (hv' ▸ h)]
    have sub : ∀ {f g : ℤ → ℕ} {a b : ℤ}, Same ε a b (ρ + 973 * R) (fun v => v ∈ cls f (i + 1))
        (fun v => v ∈ cls g (i + 1)) → ∀ v, (v - a).natAbs ≤ ρ + 972 * R →
        v ∈ near R f (i + 1) → mir ε a b v ∈ near R g (i + 1) := by
      rintro f g a b h v hv ⟨x, hx, hxv⟩
      refine ⟨mir ε a b x, (h x (by omega)).mp hx, by rwa [mir_dist hε]⟩
    have sW : Same ε u u' (ρ + 972 * R) (fun v => v ∈ near R ℓ (i + 1))
        (fun v => v ∈ near R ℓ' (i + 1)) := by
      intro v hv
      have sV' := sV.mono (ρ' := ρ + 973 * R) (by omega)
      refine propext ⟨sub sV' v hv, fun h => ?_⟩
      have := sub (sV'.symm hε) (mir ε u u' v) (by rwa [mir_dist_self hε]) h
      rwa [mir_inv hε] at this
    have e : ρ + (List.finRange 27).length * (36 * R) = ρ + 972 * R := by
      rw [List.length_finRange]; ring
    refine sweep_same hε _ _ _ ?_ ?_ ?_ ?_ <;> rw [e]
    · exact sℓ.mono (by omega)
    · exact sW
    · exact sψ
    · exact ih _ (sℓ.mono (by omega))

/-- The output of the rule at `v`: the state of `v` after its own class. -/
noncomputable def out (C : ℕ → (ℤ → ℕ) → Set ℤ → Set ℤ) (col : ℕ → (ℤ → ℕ) → Set ℤ → ℤ → Fin 27)
    (R : ℕ) (ℓ : ℤ → ℕ) (v : ℤ) : Option (Fin 17) := layer C col R ℓ (logStar1 (ℓ v)) v

theorem out_eq (H : Sub k₀ κ R C col) (hR : 1 ≤ R) {ℓ : ℤ → ℕ} (hℓ : Function.Injective ℓ) {v : ℤ}
    {j : ℕ} (hj : logStar1 (ℓ v) ≤ j) : out C col R ℓ v = layer C col R ℓ j v :=
  (layer_stable H hR hℓ (by simp) hj).symm

/-- A node `u` knows the final output of every node within distance `R - 1` after its own class. -/
theorem out_near (H : Sub k₀ κ R C col) (hR : 1 ≤ R) {ℓ : ℤ → ℕ} (hℓ : Function.Injective ℓ)
    {u s : ℤ} (hs : (s - u).natAbs ≤ R - 1) :
    out C col R ℓ s = layer C col R ℓ (logStar1 (ℓ u)) s :=
  (out_eq H hR hℓ (le_max_right (logStar1 (ℓ u)) _)).trans
    (layer_stable H hR hℓ hs (le_max_left _ _))

theorem out_cover (H : Sub k₀ κ R C col) (hR : 1 ≤ R) {ℓ : ℤ → ℕ} (hℓ : Function.Injective ℓ)
    (u : ℤ) : ∃ s, out C col R ℓ s ≠ none ∧ (s - u).natAbs ≤ R - 1 := by
  obtain ⟨s, hs, hsu⟩ := layer_covers H hR hℓ (u := u) (w := u) (by simp)
  have h : (s - u).natAbs ≤ R - 1 := by omega
  exact ⟨s, by rwa [out_near H hR hℓ h], h⟩

theorem out_colour (H : Sub k₀ κ R C col) (hR : 1 ≤ R) {ℓ : ℤ → ℕ} (hℓ : Function.Injective ℓ)
    {u v : ℤ} (huv : u ≠ v) (hu : out C col R ℓ u ≠ none) (hd : (u - v).natAbs ≤ 9 * R - 1) :
    out C col R ℓ u ≠ out C col R ℓ v := by
  rw [out_eq H hR hℓ (le_max_left _ (logStar1 (ℓ v)))] at hu ⊢
  rw [out_eq H hR hℓ (le_max_right (logStar1 (ℓ u)) _)]
  exact (layer_good H hR hℓ _).col u v huv hu hd

/-- The output at every node `s` within distance `R - 1` of `u`, whatever its label, depends only on
the labels within distance `O(R log* ℓ(u))` of `u`. -/
theorem out_local (H : Sub k₀ κ R C col) (hR : 1 ≤ R) {ℓ ℓ' : ℤ → ℕ} (hℓ : Function.Injective ℓ)
    (hℓ' : Function.Injective ℓ') {ε u u' : ℤ} (hε : ε = 1 ∨ ε = -1)
    (h : Same ε u u' ((13 * κ + k₀ + 974) * R * logStar1 (ℓ u)) ℓ ℓ') {s : ℤ}
    (hs : (s - u).natAbs ≤ R - 1) : out C col R ℓ' (mir ε u u' s) = out C col R ℓ s := by
  have hs' : (mir ε u u' s - u').natAbs ≤ R - 1 := by rwa [mir_dist_self hε]
  rw [out_near H hR hℓ hs, out_near H hR hℓ' hs', ← h.center]
  have h2 : R ≤ R * logStar1 (ℓ u) := Nat.le_mul_of_pos_right _ (one_le_logStar1 _)
  have h3 : (13 * κ + k₀ + 974) * R * logStar1 (ℓ u)
      = (13 * κ + k₀ + 973) * R * logStar1 (ℓ u) + R * logStar1 (ℓ u) := by ring
  exact (layer_same H hR hε hℓ hℓ' (logStar1 (ℓ u)) R (h.mono (by omega)) s (by omega)).symm

end Layer

/-! ## 3. The interface of the schedule holds -/

/-- An isometry of the integer line is a shift or a reflection. -/
theorem isometry_eq_mir {e : ℤ → ℤ} (he : ∀ x y, |e x - e y| = |x - y|) (u : ℤ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ x, e x = mir ε u (e u) x := by
  have h1 := he (u + 1) u
  rw [add_sub_cancel_left, abs_one, Int.abs_eq_natAbs] at h1
  rcases (by omega : e (u + 1) = e u + 1 ∨ e (u + 1) = e u - 1) with h | h
  · refine ⟨1, .inl rfl, fun x => ?_⟩
    have a := he x u
    have b := he x (u + 1)
    rw [h] at b
    simp only [Int.abs_eq_natAbs] at a b
    unfold mir; omega
  · refine ⟨-1, .inr rfl, fun x => ?_⟩
    have a := he x u
    have b := he x (u + 1)
    rw [h] at b
    simp only [Int.abs_eq_natAbs] at a b
    unfold mir; omega

/-- **[Bourreau2026Optimal] Lemma 3.5, p. 14-15, in the form the schedule uses.** -/
theorem exists_scheduleRuling : ∃ κ S χ, LineSchedule.ColouredRuling κ S χ := by
  obtain ⟨k₀, κ, h⟩ := exists_sub
  have h' : ∀ R : ℕ, ∃ C col, 1 ≤ R → Sub k₀ κ R C col := fun R => by
    by_cases hR : 1 ≤ R
    · obtain ⟨C, col, H⟩ := h R hR
      exact ⟨C, col, fun _ => H⟩
    · exact ⟨fun _ _ _ => ∅, fun _ _ _ _ => 0, fun h => absurd h hR⟩
  choose C col H using h'
  have key : ∀ (R : ℕ) (l l' : ℤ → ℕ), 0 < R → Function.Injective l → Function.Injective l' →
      ∀ e : ℤ ≃ ℤ, (∀ x y, |e x - e y| = |x - y|) → ∀ u : ℤ,
      (∀ x, |x - u| ≤ (((13 * κ + k₀ + 974) * R * logStar1 (l u) : ℕ) : ℤ) → l' (e x) = l x) →
      ∀ s, |s - u| ≤ (R : ℤ) - 1 → out (C R) (col R) R l' (e s) = out (C R) (col R) R l s := by
    intro R l l' hR hl hl' e he u hag s hs
    obtain ⟨ε, hε, hmir⟩ := isometry_eq_mir he u
    rw [Int.abs_eq_natAbs] at hs
    rw [hmir s]
    refine out_local (H R hR) hR hl hl' hε (fun x hx => ?_) (by omega)
    rw [← hmir x]
    exact (hag x (by rw [Int.abs_eq_natAbs]; exact_mod_cast hx)).symm
  refine ⟨13 * κ + k₀ + 974, fun R l => {v | out (C R) (col R) R l v ≠ none},
    fun R l v => ((out (C R) (col R) R l v).getD 0).val, ?_, ?_, ?_, ?_, ?_⟩
  · intro R l hR hl u
    obtain ⟨s, hs, hsu⟩ := out_cover (H R hR) hR hl u
    exact ⟨s, hs, by rw [Int.abs_eq_natAbs]; omega⟩
  · exact fun R l _ _ s _ => ((out (C R) (col R) R l s).getD 0).isLt
  · intro R l hR hl s hs s' hs' hne hd heq
    rw [Int.abs_eq_natAbs] at hd
    refine out_colour (H R hR) hR hl hne hs (by omega) ?_
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hs
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hs'
    simp only [ha, hb, Option.getD_some] at heq
    rw [ha, hb, Fin.ext heq]
  · intro R l l' hR hl hl' e he u hag s hs
    simp only [Set.mem_ofPred_eq, key R l l' hR hl hl' e he u hag s hs]
  · intro R l l' hR hl hl' e he u hag s hs _
    simp only [key R l l' hR hl hl' e he u hag s hs]

/-! ## 4. The line result, in the form the ring reduction uses -/

section Line
open LineSchedule

/-- The frame of an agent that starts at `s` with forward direction `ε`. -/
def frame (s ε : ℤ) (hε : ε = 1 ∨ ε = -1) : ℤ ≃ ℤ where
  toFun x := s + ε * x
  invFun y := ε * (y - s)
  left_inv x := by rcases hε with rfl | rfl <;> ring
  right_inv x := by rcases hε with rfl | rfl <;> ring

theorem frame_isFrame (s ε : ℤ) (hε : ε = 1 ∨ ε = -1) : IsFrame (frame s ε hε) := by
  intro x y
  show |s + ε * x - (s + ε * y)| = _
  rcases hε with rfl | rfl
  · congr 1; ring
  · rw [show s + -1 * x - (s + -1 * y) = -(x - y) by ring, abs_neg]

/-- **[Bourreau2026Optimal] Theorem 1.1, p. 3, on the integer line**, as the hypothesis
`LineRendezvous` of the ring reduction, for `care` of Algorithm 5. -/
theorem lineRendezvous_of_ruling {κ : ℕ} {S : ℕ → (ℤ → ℕ) → Set ℤ} {χ : ℕ → (ℤ → ℕ) → ℤ → ℕ}
    (H : LineSchedule.ColouredRuling κ S χ) :
    RingReduction.LineRendezvous (fun l => careful l (pos κ S χ l)) (448 * (8 * κ + 128)) 248 where
  zero l _ := (careful_zero l _ 0).trans (pos_zero κ S χ l)
  step l _ := careful_unitStep l (pos_unitStep κ S χ l)
  causal l l' hl hl' t h := (careful_online H hl hl' t h).symm
  explore l _ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨0, by omega, by simp⟩
    have h1 := Nat.lt_pow_succ_log_self (show 1 < 2 by omega) m
    have h2 := Nat.pow_log_le_self 2 (show m ≠ 0 by omega)
    obtain ⟨s, hs, hz⟩ := pos_sweep κ S χ l (Nat.log 2 m + 1) m (by
      rw [Nat.abs_cast]; exact_mod_cast h1.le)
    rw [phaseStart_eq] at hz
    rw [pow_succ] at hs hz
    refine ⟨4 * (28 * (2 ^ Nat.log 2 m * 2 - 1) + s), by omega, ?_⟩
    simp only [careful_zero]
    rw [hz, Nat.abs_cast]
  meet l hl a b ε ε' hε hε' τ j hj := by
    have e0 : (frame a ε hε) 0 = a := by show a + ε * 0 = a; ring
    have f0 : (frame b ε' hε') 0 = b := by show b + ε' * 0 = b; ring
    obtain ⟨t, ht, h⟩ := line_rendezvous (frame_isFrame a ε hε) (frame_isFrame b ε' hε') H hl
      (a - b).natAbs (by rw [e0, f0, Int.abs_eq_natAbs]) j
      (by rw [e0, f0, ← Int.abs_eq_natAbs]; exact hj) 0 τ (Or.inl rfl)
    refine ⟨t, ht, ?_⟩
    rw [careful_linePos, careful_linePos] at h
    exact h

end Line

/-! ## 5. Corollary 1.2 on rings, and row 1 -/

/-- **[Bourreau2026Optimal] Corollary 1.2, p. 3, on rings**: one algorithm meets on every ring, under
every delay, within `O(min(n, d log* σ_min))` rounds from the earlier wake-up. -/
theorem bourreauUpper_holds : bourreauUpper := by
  obtain ⟨κ, S, χ, H⟩ := exists_scheduleRuling
  obtain ⟨c, hc⟩ := RingReduction.ring_meets (lineRendezvous_of_ruling H)
  refine ⟨RingReduction.ringAlgo fun l => LineSchedule.careful l (LineSchedule.pos κ S χ l),
    trivial, trivial, trivial, ⟨⟨c, fun w => ?_⟩, fun w _ => ⟨_, hc w⟩⟩,
    ⟨triWorld, trivial⟩, fun w _ => ?_⟩
  · classical
    show nlTime _ w.1 ≤ _
    unfold nlTime
    rw [dite_eq_left ⟨_, hc w⟩]
    exact Nat.find_min' _ (hc w)
  · intro wake hwake
    obtain ⟨t, -, ht⟩ := hc w wake hwake
    exact ⟨t, ht⟩

/-- **Survey row 1 of `rendezvous/node-labels-paths`**, from `bourreauUpper_holds`. -/
theorem obligation_Bourreau2026Optimal_node_labels_paths_1 :
    Claims.rendezvous.obligation_Bourreau2026Optimal_node_labels_paths_1_at_model :=
  generated_of_bourreau bourreauUpper_holds

end MobilityMatters.Survey.Rendezvous.NodeLabels.Assembly
