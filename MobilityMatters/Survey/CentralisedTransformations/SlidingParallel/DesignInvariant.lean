module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.DesignRoute
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.DesignSchedule

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: the rule keeps its invariant

Hub task #7014: obligation O2 (`InvKept`) of the design for `compact_skyline` (CompactDesign.lean, hub
task #7004). **This is a statement about our own schedule, not the printed one** of
[Michail2019Transformation] Theorem 19 (p. 32). The invariant `Inv` says: the number of modules is kept,
the shape is connected, the line is in the shape and not parked, and every other module is left of the
anchor column or above the anchor in it (field `side`).

| Source | Lean name | Status |
|---|---|---|
| O2 of hub task #7004 (own; cf. [Michail2019Transformation] Thm 19 p. 32) | `invKept` : `InvKept` | PROVED (no hypothesis beyond the run `IsRun` inside `InvKept`) |
| one round keeps the invariant (own) | `Inv.round` | PROVED (hypotheses: `Inv` before the round, a `Round`) |
| a parked walk stops before the line (own) | `park_inside` | PROVED (hypotheses: `Inv`, a movable module, its `Route`, `Stops`) |
| a plug never ends right of the anchor column or below the line (own) | `plug_inside` | PROVED (hypotheses: `Inv`, `PlugAt`) |
| a diagonal contact of a connected shape separates its two empty cells (own) | `Contact.pot` | PROVED (hypothesis: the two modules are in a connected part `T` of the shape) |
| nested contacts never return to an earlier region (own) | `chain_separated` | PROVED (hypotheses: a connected shape, a chain of contacts as in `Nested`) |
| the contour does not come back to an outer cell (own) | `Track.no_return` | PROVED (hypothesis: a contour track `Track` before the goal cell) |
| Theorem 19 itself, and the obligations O3, O5, O7, O8 | none | NOT STATED here (O6 is false as stated: `not_chargeLinear`, DesignCharge.lean) |

**The two cases that were in doubt, both for the field `side`.**

* *Plug.* `PlugWalk` itself does not say where the plug ends, but the shape does. The path of modules
  between the two modules of the contact, closed across the contact, separates the inner cell from the cell
  in front. It can be taken without the plugging module, which starts next to the inner region, so the
  whole walk stays on the inner side. The scan starts in the outer region, and nested contacts lead away
  from it. All cells right of the anchor column or below the line are in the outer region.
* *Park.* A route can pass cells below the anchor, around the end of an arm of the shape. It does not
  stop there. Such a cell fills no diagonal contact, and the later part of the route is
  separated from the arrival by a path of modules to the anchor. The same holds right of the anchor column.

Proof: the only planar tool is an integer potential (`CrossPot`), the signed number of crossings of a
half-line with a path of modules. It is built by induction on the path and used through two local rules.
Cardinality and connectedness follow from the last legal move (`LegalMv.land`). `RouteLegal` is used
through `isWalk_of_route` (DesignRoute.lean).

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign

open MobilityMatters.Assemble.Matter.Centralised.Parallel
open MobilityMatters.Problems (unit4 rot90)

/-! ## A discrete Jordan argument: the crossing potential of a path of modules -/

/-- `g` counts the signed crossings of the half-line to the right of a cell (half a cell higher) with a
path of modules of `T` from `u` to `v`. Only these two local rules are used: `g` does not change between
horizontal neighbours unless the path runs between them, and between vertical neighbours it changes only
by the ends of the path. -/
structure CrossPot (T : Set Cell) (u v : Cell) (g : ℤ → ℤ → ℤ) : Prop where
  horiz : ∀ a b, ((a + 1, b) ∉ T ∨ (a + 1, b + 1) ∉ T) → g a b = g (a + 1) b
  vert : ∀ a b, (a, b + 1) ∉ T → g a (b + 1) = g a b +
    (if u.2 = b + 1 ∧ a < u.1 then 1 else 0) - (if v.2 = b + 1 ∧ a < v.1 then 1 else 0)

/-- Two modules of a connected shape have a crossing potential. -/
theorem exists_crossPot {T : Set Cell} (hT : ConnectedShape T) {u v : Cell} (hu : u ∈ T)
    (hv : v ∈ T) : ∃ g, CrossPot T u v g := by
  obtain ⟨p⟩ := (show (inducedGrid T).Connected from hT).preconnected ⟨u, hu⟩ ⟨v, hv⟩
  have key : ∀ (y z : T), (inducedGrid T).Walk y z → ∃ g, CrossPot T y.1 z.1 g := by
    intro y z p
    induction p with
    | nil => exact ⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ _ => by omega⟩
    | @cons y y' z h p ih =>
      obtain ⟨g, hg⟩ := ih
      have hadj := rv_adj_cases (show grid.Adj y.1 y'.1 from h)
      have ne : ∀ a b : ℤ, (a, b) ∉ T → ¬ (y.1.1 = a ∧ y.1.2 = b) ∧ ¬ (y'.1.1 = a ∧ y'.1.2 = b) := by
        intro a b hab
        exact ⟨fun h => hab (by rw [← h.1, ← h.2]; exact y.2),
          fun h => hab (by rw [← h.1, ← h.2]; exact y'.2)⟩
      refine ⟨fun a b => g a b + if y'.1.2 = y.1.2 + 1 ∧ b = y.1.2 ∧ a < y.1.1 then 1 else
        if y'.1.2 = y.1.2 - 1 ∧ b = y'.1.2 ∧ a < y.1.1 then -1 else 0, ?_, ?_⟩
      · intro a b hab
        have e := hg.horiz a b hab
        rcases hab with h1 | h1 <;> have n := ne _ _ h1 <;> split_ifs <;> omega
      · intro a b hab
        have e := hg.vert a b hab
        have n := ne _ _ hab
        generalize (if z.1.2 = b + 1 ∧ a < z.1.1 then (1 : ℤ) else 0) = k at e ⊢
        split_ifs at e ⊢ <;> omega
  exact key _ _ p

/-! ## Regions of empty cells and diagonal contacts -/

/-- One step between empty cells that share a side. -/
def Link (T : Set Cell) (z z' : Cell) : Prop := grid.Adj z z' ∧ z ∉ T ∧ z' ∉ T

/-- `z'` can be reached from `z` through empty cells. -/
def Reach (T : Set Cell) : Cell → Cell → Prop := Relation.ReflTransGen (Link T)

theorem Reach.symm {T : Set Cell} {z z' : Cell} (h : Reach T z z') : Reach T z' z :=
  haveI : Std.Symm (Link T) := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  Relation.ReflTransGen.stdSymm.symm _ _ h

theorem Reach.mono {S T : Set Cell} (hTS : T ⊆ S) {z z' : Cell} (h : Reach S z z') : Reach T z z' :=
  Relation.ReflTransGen.mono (r := Link S) (p := Link T)
    (fun _ _ h => ⟨h.1, fun m => h.2.1 (hTS m), fun m => h.2.2 (hTS m)⟩) _ _ h

/-- A function that no step between empty cells changes is constant on regions. -/
theorem Reach.const {T : Set Cell} {G : Cell → ℤ} (hG : ∀ z z', Link T z z' → G z = G z')
    {z z' : Cell} (h : Reach T z z') : G z = G z' := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (hG _ _ h)

/-- The region of an empty cell is the set of cells reached from it. -/
theorem mem_region_iff {S : Set Cell} {w z : Cell} (hw : w ∉ S) :
    z ∈ region S w ↔ Reach S w z := by
  constructor
  · rintro ⟨A, hA, hd, hwA, hzA⟩
    obtain ⟨p⟩ := (show (inducedGrid A).Connected from hA).preconnected ⟨w, hwA⟩ ⟨z, hzA⟩
    have hn : ∀ q ∈ A, q ∉ S := fun q hq hqS => Set.disjoint_left.1 hd hq hqS
    have key : ∀ (y y' : A), (inducedGrid A).Walk y y' → Reach S y.1 y'.1 := by
      intro y y' p
      induction p with
      | nil => exact Relation.ReflTransGen.refl
      | @cons y y' _ h _ ih =>
        exact Relation.ReflTransGen.head
          ⟨(show grid.Adj y.1 y'.1 from h), hn _ y.2, hn _ y'.2⟩ ih
    exact key _ _ p
  · intro h
    induction h with
    | refl =>
      exact ⟨{w}, connected_single w, Set.disjoint_left.2 (by rintro _ rfl; exact hw), rfl, rfl⟩
    | @tail y z _ h ih =>
      obtain ⟨A, hA, hd, hwA, hyA⟩ := ih
      refine ⟨A ∪ {z}, gs_connected_union hA (by rintro _ rfl; exact ⟨y, hyA, h.1⟩), ?_,
        Or.inl hwA, Or.inr rfl⟩
      rw [Set.disjoint_left]
      rintro q (hq | rfl)
      · exact Set.disjoint_left.1 hd hq
      · exact h.2.2

/-- A diagonal contact in coordinates: a square of two by two cells with lower left cell `(α, β)`. -/
theorem Contact.coord {S : Set Cell} {p x x' w : Cell} (h : Contact S p x x' w) :
    ∃ α β : ℤ, (p.1 = α ∨ p.1 = α + 1) ∧ (p.2 = β ∨ p.2 = β + 1) ∧ w.1 = 2 * α + 1 - p.1 ∧
      w.2 = 2 * β + 1 - p.2 ∧ ((x.1 = p.1 ∧ x.2 = w.2 ∧ x'.1 = w.1 ∧ x'.2 = p.2) ∨
        (x.1 = w.1 ∧ x.2 = p.2 ∧ x'.1 = p.1 ∧ x'.2 = w.2)) := by
  obtain ⟨-, -, -, -, d, hd, m, hm, rfl, rfl, rfl⟩ := h
  have h1 := rv_unit_cases hd
  have h2 := rv_perp hm
  simp only [Prod.fst_add, Prod.snd_add]
  refine ⟨min p.1 (p.1 + d.1 + m.1), min p.2 (p.2 + d.2 + m.2), ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **A diagonal contact separates.** If the two modules of a contact are joined by modules of `T`, some
function takes different values on its two empty cells, is constant on the regions of empty cells of `T`,
and does not change across any other contact. -/
theorem Contact.pot {S T : Set Cell} {p x x' w : Cell} (h : Contact S p x x' w) (hTS : T ⊆ S)
    (hT : ConnectedShape T) (hx : x ∈ T) (hx' : x' ∈ T) :
    ∃ G : Cell → ℤ, G p ≠ G w ∧ (∀ z z', Link T z z' → G z = G z') ∧
      ∀ q y y' v, Contact S q y y' v → ¬ (q = p ∧ v = w) → ¬ (q = w ∧ v = p) → G q = G v := by
  obtain ⟨g, hg⟩ := exists_crossPot hT hx hx'
  obtain ⟨α, β, c1, c2, c3, c4, c5⟩ := h.coord
  have hp : p ∉ T := fun m => h.1 (hTS m)
  have hw : w ∉ T := fun m => h.2.2.2.1 (hTS m)
  have ne : ∀ a b : ℤ, (a, b) ∉ T → ¬ (x.1 = a ∧ x.2 = b) ∧ ¬ (x'.1 = a ∧ x'.2 = b) := by
    intro a b hab
    exact ⟨fun h => hab (by rw [← h.1, ← h.2]; exact hx),
      fun h => hab (by rw [← h.1, ← h.2]; exact hx')⟩
  set G : ℤ → ℤ → ℤ := fun a b => g a b +
    if b = β ∧ a ≤ α then (if x'.2 < x.2 then 1 else -1) else 0 with hG
  have V : ∀ a b, (a, b + 1) ∉ T → G a (b + 1) = G a b := by
    intro a b hab
    have e := hg.vert a b hab
    have n := ne _ _ hab
    simp only [hG]
    split_ifs at e ⊢ <;> omega
  have H : ∀ a b, ((a + 1, b) ∉ T ∨ (a + 1, b + 1) ∉ T) → ¬ (a = α ∧ b = β) →
      G a b = G (a + 1) b := by
    intro a b hab hn
    have e := hg.horiz a b hab
    simp only [hG]
    split_ifs <;> omega
  have J : ((α + 1, β) ∉ T ∨ (α + 1, β + 1) ∉ T) → G α β ≠ G (α + 1) β := by
    intro hab
    have e := hg.horiz α β hab
    have a1 : True ∧ α ≤ α := ⟨trivial, le_rfl⟩
    have a2 : ¬ (True ∧ α + 1 ≤ α) := by omega
    simp only [hG]
    rw [ite_eq_left a1, ite_eq_right a2]
    split_ifs <;> omega
  -- the two diagonals of a square of empty cells
  have D1 : ∀ a b, (a + 1, b + 1) ∉ T → ¬ (a = α ∧ b = β) → G a b = G (a + 1) (b + 1) :=
    fun a b h1 hn => (H a b (Or.inr h1) hn).trans (V _ _ h1).symm
  have D2 : ∀ a b, (a + 1, b) ∉ T → (a, b + 1) ∉ T → ¬ (a = α ∧ b = β) →
      G (a + 1) b = G a (b + 1) :=
    fun a b h1 h2 hn => (H a b (Or.inl h1) hn).symm.trans (V _ _ h2).symm
  refine ⟨fun z => G z.1 z.2, ?_, ?_, ?_⟩
  · obtain ⟨p1, p2⟩ := p
    obtain ⟨w1, w2⟩ := w
    simp only at c1 c2 c3 c4 ⊢
    rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl
    · obtain rfl : w1 = p1 + 1 := by omega
      obtain rfl : w2 = p2 + 1 := by omega
      rw [V _ _ hw]; exact J (Or.inr hw)
    · obtain rfl : w1 = p1 + 1 := by omega
      obtain rfl : w2 = β := by omega
      rw [V _ _ hp]; exact J (Or.inl hw)
    · obtain rfl : w1 = α := by omega
      obtain rfl : w2 = p2 + 1 := by omega
      rw [V _ _ hw]; exact (J (Or.inl hp)).symm
    · obtain rfl : w1 = α := by omega
      obtain rfl : w2 = β := by omega
      rw [V _ _ hp]; exact (J (Or.inr hp)).symm
  · rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨hadj, h1, h2⟩
    have n1 := ne _ _ h1
    have n2 := ne _ _ h2
    have hc := rv_adj_cases hadj
    simp only at hc ⊢
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h3, rfl⟩ | ⟨rfl, h3⟩
    · exact H _ _ (Or.inl h2) (by omega)
    · exact (V _ _ h2).symm
    · obtain rfl : a = a' + 1 := by omega
      exact (H _ _ (Or.inl h1) (by omega)).symm
    · obtain rfl : b = b' + 1 := by omega
      exact V _ _ h1
  · intro q y y' v hq n1 n2
    have hqT : q ∉ T := fun m => hq.1 (hTS m)
    have hvT : v ∉ T := fun m => hq.2.2.2.1 (hTS m)
    obtain ⟨a, b, k1, k2, k3, k4, -⟩ := hq.coord
    obtain ⟨q1, q2⟩ := q
    obtain ⟨v1, v2⟩ := v
    have m1 := ne _ _ hqT
    have m2 := ne _ _ hvT
    simp only [Prod.ext_iff] at n1 n2 k1 k2 k3 k4 ⊢
    have hsq : ¬ (a = α ∧ b = β) := by
      rintro ⟨rfl, rfl⟩
      have h1 : q1 = p.1 ∨ q1 = w.1 := by clear n1 n2 m1 m2 c5; omega
      have h2 : q2 = p.2 ∨ q2 = w.2 := by clear n1 n2 m1 m2 c5; omega
      have h3 : v1 = p.1 + w.1 - q1 := by clear n1 n2 m1 m2 c5; omega
      have h4 : v2 = p.2 + w.2 - q2 := by clear n1 n2 m1 m2 c5; omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact n1 ⟨⟨h1, h2⟩, by rw [h3, h1]; ring, by rw [h4, h2]; ring⟩
      · rcases c5 with c | c
        · exact m1.1 ⟨c.1.trans h1.symm, c.2.1.trans h2.symm⟩
        · exact m1.2 ⟨c.2.2.1.trans h1.symm, c.2.2.2.trans h2.symm⟩
      · rcases c5 with c | c
        · exact m1.2 ⟨c.2.2.1.trans h1.symm, c.2.2.2.trans h2.symm⟩
        · exact m1.1 ⟨c.1.trans h1.symm, c.2.1.trans h2.symm⟩
      · exact n2 ⟨⟨h1, h2⟩, by rw [h3, h1]; ring, by rw [h4, h2]; ring⟩
    rcases k1 with rfl | rfl <;> rcases k2 with rfl | rfl
    · obtain rfl : v1 = q1 + 1 := by omega
      obtain rfl : v2 = q2 + 1 := by omega
      exact D1 _ _ hvT hsq
    · obtain rfl : v1 = q1 + 1 := by omega
      obtain rfl : v2 = b := by omega
      exact (D2 _ _ hvT hqT hsq).symm
    · obtain rfl : v1 = a := by omega
      obtain rfl : v2 = q2 + 1 := by omega
      exact D2 _ _ hqT hvT hsq
    · obtain rfl : v1 = a := by omega
      obtain rfl : v2 = b := by omega
      exact (D1 _ _ hqT hsq).symm

/-! ## Nested contacts lead away from the outer region -/

/-- The contacts examined by the rule, as a sequence. -/
theorem Nested.chain {r : Cell} {X : Cfg} {p₀ x₀ x₀' w₀ p x x' w : Cell}
    (h : Nested r X p₀ x₀ x₀' w₀ p x x' w) (h0 : Contact X.S p₀ x₀ x₀' w₀) :
    ∃ (n : ℕ) (P U V W : ℕ → Cell), P 0 = p₀ ∧ P n = p ∧ U n = x ∧ V n = x' ∧ W n = w ∧
      (∀ i ≤ n, Contact X.S (P i) (U i) (V i) (W i)) ∧
      ∀ i < n, P (i + 1) ∈ region X.S (W i) ∧ W (i + 1) ∉ region X.S (W i) ∧
        W (i + 1) ∉ region X.S (P i) := by
  induction h with
  | base =>
    exact ⟨0, fun _ => p₀, fun _ => x₀, fun _ => x₀', fun _ => w₀, rfl, rfl, rfl, rfl, rfl,
      fun _ _ => h0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @step p x x' w p₁ x₁ x₁' w₁ _ _ hc h1 h2 h3 ih =>
    obtain ⟨n, P, U, V, W, e0, rfl, rfl, rfl, rfl, hC, hR⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n then P i else p₁, fun i => if i ≤ n then U i else x₁,
      fun i => if i ≤ n then V i else x₁', fun i => if i ≤ n then W i else w₁,
      by simpa using e0, by simp, by simp, by simp, by simp, ?_, ?_⟩
    · intro i hi
      by_cases hin : i ≤ n
      · simpa only [ite_eq_left hin] using hC i hin
      · simpa only [ite_eq_right hin] using hc
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
      · have hl : i + 1 ≤ n := hlt
        simpa only [ite_eq_left hl, ite_eq_left hlt.le] using hR i hlt
      · have hl : ¬ i + 1 ≤ i := by omega
        simpa only [ite_eq_right hl, le_refl, ite_true] using And.intro h1 (And.intro h2 h3)

/-- **Nested contacts never return.** In a connected shape the inner cell of a later contact is not in
the region in front of an earlier one. -/
theorem chain_separated {S : Set Cell} (hS : ConnectedShape S) {n : ℕ} {P U V W : ℕ → Cell}
    (hC : ∀ i ≤ n, Contact S (P i) (U i) (V i) (W i))
    (hR : ∀ i < n, P (i + 1) ∈ region S (W i) ∧ W (i + 1) ∉ region S (W i) ∧
      W (i + 1) ∉ region S (P i)) :
    ∀ k i j, j = i + k → j ≤ n → ¬ Reach S (P i) (W j) := by
  have hW : ∀ i ≤ n, W i ∉ S := fun i hi => (hC i hi).2.2.2.1
  have hP : ∀ i ≤ n, P i ∉ S := fun i hi => (hC i hi).1
  have hnext : ∀ i < n, Reach S (W i) (P (i + 1)) := fun i hi =>
    (mem_region_iff (hW i hi.le)).1 (hR i hi).1
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i j hj hjn hreach
    obtain ⟨G, hne, hlink, hother⟩ := (hC j hjn).pot subset_rfl hS (hC j hjn).2.1 (hC j hjn).2.2.1
    have key : ∀ m, i ≤ m → m ≤ j → G (P m) = G (P i) := by
      intro m him
      induction m, him using Nat.le_induction with
      | base => exact fun _ => rfl
      | succ m him ihm =>
        intro hmj
        rw [← (hnext m (by omega)).const hlink, ← ihm (by omega)]
        refine (hother _ _ _ _ (hC m (by omega)) ?_ ?_).symm
        · rintro ⟨-, h2⟩
          exact ih (j - (m + 1)) (by omega) (m + 1) j (by omega) hjn
            (h2 ▸ (hnext m (by omega)).symm)
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_or_ge i m with hlt | hge
          · exact ih (j - m) (by omega) m j (by omega) hjn (h1 ▸ Relation.ReflTransGen.refl)
          · obtain rfl : m = i := by omega
            rcases Nat.lt_or_ge (m + 1) j with hlt | hge'
            · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
              refine ih (l - (m + 1)) (by omega) (m + 1) l (by omega) (by omega) ?_
              have h3 := hnext l (by omega)
              rw [← h2] at h3
              exact (hnext m (by omega)).symm.trans h3.symm
            · obtain rfl : j = m + 1 := by omega
              exact (hR m (by omega)).2.2
                ((mem_region_iff (hP m (by omega))).2 (h1 ▸ Relation.ReflTransGen.refl))
    exact hne ((key j (by omega) le_rfl).trans (hreach.const hlink))

/-! ## The cells right of the anchor column and below the line -/

/-- The field `side` in coordinates: a cell left of the anchor column or above the anchor in it. -/
def Inside (r p : Cell) : Prop := p.1 < r.1 ∨ (p.1 = r.1 ∧ r.2 < p.2)

/-- What a walk sees of a configuration: a connected shape that holds the line, every other module on
the inner side. -/
structure Frame (T : Set Cell) (r : Cell) (L : ℕ) : Prop where
  conn : ConnectedShape T
  sd : ∀ a b : ℤ, (a, b) ∈ T → (b = r.2 ∧ r.1 ≤ a ∧ a ≤ r.1 + L) ∨ a < r.1 ∨ (a = r.1 ∧ r.2 < b)
  ln : ∀ a b : ℤ, (a, b) ∉ T → ¬ (b = r.2 ∧ r.1 ≤ a ∧ a ≤ r.1 + L)

/-- The outer cells: right of the anchor column or below the anchor, and not in the line. -/
def Outer (r : Cell) (L : ℕ) (p : Cell) : Prop :=
  ¬ Inside r p ∧ ¬ (p.2 = r.2 ∧ r.1 ≤ p.1 ∧ p.1 ≤ r.1 + L)

theorem Frame.outer {T : Set Cell} {r : Cell} {L : ℕ} (h : Frame T r L) {p : Cell}
    (hp : Outer r L p) : p ∉ T := by
  intro hm
  have := h.sd p.1 p.2 hm
  unfold Outer Inside at hp
  omega

/-- All outer cells are joined to the goal cell by outer cells. -/
theorem outer_const {r : Cell} {L : ℕ} {G : ℤ → ℤ → ℤ}
    (hh : ∀ a b, Outer r L (a, b) → Outer r L (a + 1, b) → G a b = G (a + 1) b)
    (hv : ∀ a b, Outer r L (a, b) → Outer r L (a, b + 1) → G a b = G a (b + 1))
    {a b : ℤ} (h : Outer r L (a, b)) : G a b = G (r.1 + L + 1) r.2 := by
  simp only [Outer, Inside] at hh hv h
  have right : ∀ (n : ℕ) (a b : ℤ), (∀ k : ℕ, k ≤ n → Outer r L (a + k, b)) →
      G a b = G (a + n) b := by
    intro n
    induction n with
    | zero => intro a b _; simp
    | succ n ih =>
      intro a b hk
      rw [ih a b fun k hk' => hk k (by omega)]
      have h1 := hk n (by omega)
      have h2 := hk (n + 1) le_rfl
      simp only [Outer, Inside] at h1 h2
      push_cast at h2 ⊢
      rw [← add_assoc]
      exact hh _ _ (by omega) (by omega)
  have up : ∀ (n : ℕ) (a b : ℤ), r.1 + L < a → G a b = G a (b + n) := by
    intro n
    induction n with
    | zero => intro a b _; simp
    | succ n ih =>
      intro a b ha
      rw [ih a b ha]
      push_cast
      rw [← add_assoc]
      exact hv _ _ (by omega) (by omega)
  have e1 := right (L + 2) a b fun k _ => by simp only [Outer, Inside]; omega
  have e2 : G (a + (L + 2 : ℕ)) b = G (a + (L + 2 : ℕ)) r.2 := by
    rcases le_total b r.2 with h1 | h1
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h1)
      rw [up n _ b (by push_cast; omega)]
      congr 1; omega
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h1)
      rw [up n _ r.2 (by push_cast; omega)]
      congr 1; omega
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a + (L + 2 : ℕ) - (r.1 + L + 1) by
    push_cast; omega)
  have e3 := right n (r.1 + L + 1) r.2 fun k _ => by simp only [Outer, Inside]; omega
  rw [e1, e2, e3]
  congr 1; omega

/-! ## Legal moves -/

/-- A walk of one legal move goes through empty cells. -/
theorem LegalMv.reach {R : Set Cell} {a b d : Cell} (h : LegalMv R a b d) : Reach R a b := by
  obtain ⟨hd, ⟨w, hw, hb⟩, -, hdis⟩ := h
  have ha : a ∉ R := Set.disjoint_left.1 hdis (Or.inl rfl)
  have hbR : b ∉ R := Set.disjoint_left.1 hdis (Or.inr (Or.inl rfl))
  have hwu := rv_w_unit hd hw
  rcases hb with rfl | rfl
  · exact Relation.ReflTransGen.single ⟨⟨w, hwu, rfl⟩, ha, hbR⟩
  · have hc : a + d + w - d ∉ R :=
      Set.disjoint_left.1 hdis (Or.inr (Or.inr ⟨not_adj_rot hd hw, rfl⟩))
    exact (Relation.ReflTransGen.single ⟨⟨w, hwu, by abel⟩, ha, hc⟩).tail
      ⟨⟨d, hd, by abel⟩, hc, hbR⟩

/-- A legal move ends in an empty cell beside a resting module. -/
theorem LegalMv.land {R : Set Cell} {a b d : Cell} (h : LegalMv R a b d) :
    b ∉ R ∧ ∃ y ∈ R, grid.Adj y b := by
  obtain ⟨hd, ⟨w, hw, hb⟩, hs, hdis⟩ := h
  refine ⟨Set.disjoint_left.1 hdis (Or.inr (Or.inl rfl)), ?_⟩
  have hwu := rv_w_unit hd hw
  rcases hb with rfl | rfl
  · exact ⟨a + w + d, hs (Or.inr ⟨⟨w, hwu, rfl⟩, rfl⟩), ⟨-d, neg_unit4 hd, by abel⟩⟩
  · exact ⟨a + d, hs (Or.inl rfl), ⟨w, hwu, rfl⟩⟩

/-! ## A plug stays inside -/

/-- The scan starts in the goal cell and moves through empty cells. -/
theorem reach_bwd {S : Set Cell} {s : Cell × Cell} (h : OnContour S s) :
    Reach S s.1 (bwd S s).1 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hu := neg_unit4 (rv_rot90_unit4 h2)
  unfold CompactDesign.bwd
  split_ifs with ha hb
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨⟨_, hu, sub_eq_add_neg _ _⟩, h1, ha⟩
  · exact (Relation.ReflTransGen.single ⟨⟨_, hu, sub_eq_add_neg _ _⟩, h1, ha⟩).tail
      ⟨⟨_, h2, rfl⟩, ha, hb⟩

theorem reach_up {S : Set Cell} {s : Cell × Cell} (h : OnContour S s) (k : ℕ) :
    Reach S s.1 ((bwd S)^[k] s).1 := by
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (reach_bwd (OnContour.iterate (fun _ => OnContour.bwd) h k))

/-- The shape without a module that may leave is a frame. -/
theorem Inv.frame {n : ℕ} {r : Cell} {X : Cfg} (h : Inv n r X) {x : Cell} (hx : Movable r X x) :
    Frame (X.S \ {x}) r X.L := by
  refine ⟨hx.2.2.2, fun a b hab => ?_, fun a b hab hl => ?_⟩
  · by_cases hl : ((a, b) : Cell) ∈ lineC r X.L
    · exact Or.inl hl
    · exact Or.inr (h.side _ ⟨hab.1, hl⟩)
  · exact hab ⟨h.line hl, fun e => hx.2.1 (by rw [← e]; exact hl)⟩

/-- **A plug ends on the inner side**: left of the anchor column or above the anchor. -/
theorem plug_inside {n : ℕ} {r : Cell} {X : Cfg} (h : Inv n r X) {k : ℕ} {a : Act}
    (hp : PlugAt r X k a) : Inside r (a.c a.len) := by
  obtain ⟨-, -, p, x, x', w, p₁, x₁, x₁', w₁, hpk, -, -, hcon, hnest, hch⟩ := hp
  obtain ⟨⟨hlen, hmov, hax, hax', ⟨z, hz, haz⟩, -, hwalk⟩, -⟩ := hch
  obtain ⟨m, P, U, V, W, e0, rfl, rfl, rfl, rfl, hC, hR⟩ := hnest.chain hcon
  have hF := h.frame hmov
  set T := X.S \ {a.c 0} with hTdef
  have hTS : T ⊆ X.S := Set.sdiff_subset
  have hsep := chain_separated h.conn hC hR
  have hCm := hC m le_rfl
  obtain ⟨G, hne, hlink, hother⟩ := hCm.pot hTS hmov.2.2.2 ⟨hCm.2.1, fun e => hax e.symm⟩
    ⟨hCm.2.2.1, fun e => hax' e.symm⟩
  by_contra hin
  -- the end of the walk is in the region of the inner cell
  have hw1 : G (W m) = G (a.c 0) := by
    have h1 := ((mem_region_iff hCm.2.2.2.1).1 hz).mono hTS
    have hzS : z ∉ X.S := by
      obtain ⟨A, -, hd, -, hzA⟩ := hz
      exact Set.disjoint_left.1 hd hzA
    rw [h1.const hlink]
    exact hlink _ _ ⟨haz.symm, fun m => hzS m.1, fun m => m.2 rfl⟩
  have hw2 : ∀ j ≤ a.len, G (a.c 0) = G (a.c j) := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih => exact fun hj => (ih (by omega)).trans ((hwalk j hj).reach.const hlink)
  -- an outer cell is in the region of the goal cell
  have hend : a.c a.len ∉ T := by
    have := (hwalk (a.len - 1) (by omega)).land.1
    rwa [Nat.sub_add_cancel hlen] at this
  have hout : Outer r X.L (a.c a.len) := ⟨hin, hF.ln _ _ hend⟩
  have hw3 : G (a.c a.len) = G (goalCell r X.L) :=
    outer_const (G := fun a b => G (a, b))
      (fun a b h1 h2 => hlink _ _ ⟨⟨(1, 0), by simp [unit4], by simp⟩, hF.outer h1, hF.outer h2⟩)
      (fun a b h1 h2 => hlink _ _ ⟨⟨(0, 1), by simp [unit4], by simp⟩, hF.outer h1, hF.outer h2⟩)
      hout
  -- the scan reaches the first contact from the goal cell
  obtain ⟨hg1, hg2, -⟩ := h.goal_facts
  have hw4 : G (goalCell r X.L) = G (P 0) := by
    rw [e0, hpk]
    have h0 : OnContour X.S (goalCell r X.L, ((-1, 0) : Cell)) := ⟨hg1, by simp [unit4], hg2⟩
    exact ((reach_up h0 k).mono hTS).const hlink
  -- the earlier contacts do not cross the path between the modules of the last one
  have hw5 : ∀ i ≤ m, G (P 0) = G (P i) := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      have hnext : Reach X.S (W i) (P (i + 1)) :=
        (mem_region_iff (hC i (by omega)).2.2.2.1).1 (hR i hi).1
      rw [ih (by omega), ← (hnext.mono hTS).const hlink]
      refine hother _ _ _ _ (hC i (by omega)) ?_ ?_
      · rintro ⟨-, h2⟩
        exact hsep (m - (i + 1)) (i + 1) m (by omega) le_rfl (h2 ▸ hnext.symm)
      · rintro ⟨h1, -⟩
        exact hsep (m - i) i m (by omega) le_rfl (h1 ▸ Relation.ReflTransGen.refl)
  exact hne (((hw1.trans (hw2 _ le_rfl)).trans (hw3.trans (hw4.trans (hw5 m le_rfl)))).symm)

/-! ## The clockwise contour in coordinates -/

/-- One clockwise step of the contour in coordinates: a turn, a sliding, or a rotation about the
support. -/
theorem step_num {T : Set Cell} {s : Cell × Cell} (h : OnContour T s) :
    ((s.2.1 = 1 ∧ s.2.2 = 0) ∨ (s.2.1 = 0 ∧ s.2.2 = 1) ∨ (s.2.1 = -1 ∧ s.2.2 = 0) ∨
      (s.2.1 = 0 ∧ s.2.2 = -1)) ∧ (s.1.1, s.1.2) ∉ T ∧ (s.1.1 + s.2.1, s.1.2 + s.2.2) ∈ T ∧
    (((s.1.1 - s.2.2, s.1.2 + s.2.1) ∈ T ∧ (fwd T s).1.1 = s.1.1 ∧ (fwd T s).1.2 = s.1.2 ∧
        (fwd T s).2.1 = -s.2.2 ∧ (fwd T s).2.2 = s.2.1) ∨
      ((s.1.1 - s.2.2, s.1.2 + s.2.1) ∉ T ∧ (s.1.1 - s.2.2 + s.2.1, s.1.2 + s.2.1 + s.2.2) ∈ T ∧
        (fwd T s).1.1 = s.1.1 - s.2.2 ∧ (fwd T s).1.2 = s.1.2 + s.2.1 ∧
        (fwd T s).2.1 = s.2.1 ∧ (fwd T s).2.2 = s.2.2) ∨
      ((s.1.1 - s.2.2, s.1.2 + s.2.1) ∉ T ∧ (s.1.1 - s.2.2 + s.2.1, s.1.2 + s.2.1 + s.2.2) ∉ T ∧
        (fwd T s).1.1 = s.1.1 - s.2.2 + s.2.1 ∧ (fwd T s).1.2 = s.1.2 + s.2.1 + s.2.2 ∧
        (fwd T s).2.1 = s.2.2 ∧ (fwd T s).2.2 = -s.2.1)) := by
  obtain ⟨⟨a, b⟩, ⟨d1, d2⟩⟩ := s
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨rv_unit_cases h2, h1, h3, ?_⟩
  have e1 : ((a, b) : Cell) + rot90 (d1, d2) = (a - d2, b + d1) := by
    simp [rot90, sub_eq_add_neg]
  have e2 : ((a, b) : Cell) + rot90 (d1, d2) + (d1, d2) = (a - d2 + d1, b + d1 + d2) := by
    rw [e1]; rfl
  unfold CompactDesign.fwd
  simp only [e1, Prod.mk_add_mk]
  split_ifs with ha hb
  · exact Or.inl ⟨ha, rfl, rfl, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨ha, hb, rfl, rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨ha, hb, rfl, rfl, by simp [rot90], by simp [rot90]⟩)

/-- The cells swept by a contour step that changes the cell: start, end, and the corner of a
rotation, which is empty. -/
theorem swept_num {T : Set Cell} {s : Cell × Cell} (h : OnContour T s) {q : Cell}
    (hq : q ∈ mvSwept s.1 (fwd T s).1 s.2) (hne : (fwd T s).1 ≠ s.1) :
    q = s.1 ∨ q = (fwd T s).1 ∨ (q.1 = s.1.1 - s.2.2 ∧ q.2 = s.1.2 + s.2.1 ∧
      (fwd T s).1.1 = q.1 + s.2.1 ∧ (fwd T s).1.2 = q.2 + s.2.2) := by
  rcases hq with rfl | rfl | ⟨hn, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · obtain ⟨hd, -, -, h1 | h1 | h1⟩ := step_num h
    · exact absurd (Prod.ext h1.2.1 h1.2.2.1) hne
    · refine absurd ⟨rot90 s.2, rv_rot90_unit4 h.2.1, Prod.ext ?_ ?_⟩ hn
      · rw [h1.2.2.1]; simp [rot90, sub_eq_add_neg]
      · rw [h1.2.2.2.1]; simp [rot90]
    · refine Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩) <;>
        simp only [Prod.fst_sub, Prod.snd_sub] <;> omega

/-- A **contour track**: the clockwise contour of a frame from an inner cell to its first visit of the
goal cell. -/
structure Track (T : Set Cell) (r : Cell) (L : ℕ) (σ : ℕ → Cell × Cell) (M : ℕ) : Prop where
  frame : Frame T r L
  on : ∀ i, OnContour T (σ i)
  next : ∀ i, σ (i + 1) = fwd T (σ i)
  first : Inside r (σ 0).1
  before : ∀ i < M, (σ i).1 ≠ goalCell r L

namespace Track

variable {T : Set Cell} {r : Cell} {L : ℕ} {σ : ℕ → Cell × Cell} {M : ℕ}

theorem ne_goal (h : Track T r L σ M) {i : ℕ} (hi : i < M) :
    ¬ ((σ i).1.1 = r.1 + L + 1 ∧ (σ i).1.2 = r.2) := fun e => h.before i hi (Prod.ext e.1 e.2)

/-- Before the goal cell, the contour does not visit the cells just below the line. -/
theorem not_below (h : Track T r L σ M) : ∀ i ≤ M,
    ¬ ((σ i).1.2 = r.2 - 1 ∧ r.1 ≤ (σ i).1.1) := by
  intro i
  induction i with
  | zero => intro _; have := h.first; unfold Inside at this; omega
  | succ i ih =>
    intro hi
    have h0 := ih (by omega)
    have hg := h.ne_goal (show i < M by omega)
    obtain ⟨hd, h1, h2, h3⟩ := step_num (h.on i)
    rw [← h.next] at h3
    have k1 := h.frame.ln _ _ h1
    have k2 := h.frame.sd _ _ h2
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h3', h4⟩ | ⟨h3, h3', h4⟩
    · omega
    · have k3 := h.frame.ln _ _ h3
      have k4 := h.frame.sd _ _ h3'
      omega
    · have k3 := h.frame.ln _ _ h3
      omega

/-- A set `Z` of cells that no contour step leaves before the goal cell holds the track from the time it
holds one of its cells. -/
theorem stays (h : Track T r L σ M) {Z : Cell → Prop}
    (hZ : ∀ s, OnContour T s → ¬ (s.1.1 = r.1 + L + 1 ∧ s.1.2 = r.2) → Z s.1 → Z (fwd T s).1)
    {t : ℕ} (ht : Z (σ t).1) : ∀ t', t ≤ t' → t' ≤ M → Z (σ t').1 := by
  intro t' htt
  induction t', htt using Nat.le_induction with
  | base => exact fun _ => ht
  | succ m _ ih =>
    intro hm
    rw [h.next]
    exact hZ _ (h.on m) (h.ne_goal (by omega)) (ih (by omega))

/-- The potential of a wall: a path of modules from `(κ, y)` to the anchor, closed by the vertical line
between the columns `κ` and `κ + 1`. It changes only across this line, between the rows of its ends. -/
theorem exists_wall (h : Track T r L σ M) {κ y lo hi s : ℤ} (hu : (κ, y) ∈ T)
    (hκ : r.1 = κ ∨ r.1 = κ + 1)
    (hs : (r.2 < y ∧ lo = r.2 ∧ hi = y ∧ s = 1) ∨ (y < r.2 ∧ lo = y ∧ hi = r.2 ∧ s = -1)) :
    ∃ G : ℤ → ℤ → ℤ, (∀ a b, (a, b + 1) ∉ T → G a (b + 1) = G a b) ∧
      ∀ a b, (a + 1, b) ∉ T → (a = κ ∧ lo ≤ b ∧ b < hi ∧ G a b = G (a + 1) b + s) ∨
        (¬ (a = κ ∧ lo ≤ b ∧ b < hi) ∧ G a b = G (a + 1) b) := by
  have hr : (r.1, r.2) ∈ T := by
    by_contra hn
    exact h.frame.ln _ _ hn ⟨rfl, le_rfl, by omega⟩
  obtain ⟨g, hg⟩ := exists_crossPot h.frame.conn hu hr
  refine ⟨fun a b => g a b + if a ≤ κ ∧ lo ≤ b ∧ b < hi then s else 0, ?_, ?_⟩
  · intro a b hab
    have e := hg.vert a b hab
    have n1 : ¬ (κ = a ∧ y = b + 1) := fun h => hab (by rw [← h.1, ← h.2]; exact hu)
    have n2 : ¬ (r.1 = a ∧ r.2 = b + 1) := fun h => hab (by rw [← h.1, ← h.2]; exact hr)
    dsimp only at e ⊢
    split_ifs at e ⊢ <;> omega
  · intro a b hab
    have e := hg.horiz a b (Or.inl hab)
    dsimp only
    split_ifs <;> omega

/-- The potential along a unit step between empty cells, in the form used below. -/
theorem wall_step {G : ℤ → ℤ → ℤ} {κ lo hi s : ℤ}
    (hv : ∀ a b, (a, b + 1) ∉ T → G a (b + 1) = G a b)
    (hh : ∀ a b, (a + 1, b) ∉ T → (a = κ ∧ lo ≤ b ∧ b < hi ∧ G a b = G (a + 1) b + s) ∨
        (¬ (a = κ ∧ lo ≤ b ∧ b < hi) ∧ G a b = G (a + 1) b))
    {a b a' b' : ℤ} (h1 : (a, b) ∉ T) (h2 : (a', b') ∉ T)
    (hd : (a' = a + 1 ∧ b' = b) ∨ (a' = a ∧ b' = b + 1) ∨ (a' = a - 1 ∧ b' = b) ∨
      (a' = a ∧ b' = b - 1)) :
    (a = κ ∧ a' = κ + 1 ∧ lo ≤ b ∧ b < hi ∧ G a b = G a' b' + s) ∨
    (a' = κ ∧ a = κ + 1 ∧ lo ≤ b ∧ b < hi ∧ G a' b' = G a b + s) ∨
    (¬ (((a = κ ∧ a' = κ + 1) ∨ (a' = κ ∧ a = κ + 1)) ∧ lo ≤ b ∧ b < hi) ∧ G a' b' = G a b) := by
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h3, rfl⟩ | ⟨rfl, h3⟩
  · have := hh _ _ h2; omega
  · have := hv _ _ h2; omega
  · obtain rfl : a = a' + 1 := by omega
    have := hh _ _ h1; omega
  · obtain rfl : b = b' + 1 := by omega
    have := hv _ _ h1; omega

/-- The two unit steps of a rotation: across the direction of the support, then along it. -/
theorem unit_steps (a b : ℤ) {d1 d2 : ℤ}
    (h : (d1 = 1 ∧ d2 = 0) ∨ (d1 = 0 ∧ d2 = 1) ∨ (d1 = -1 ∧ d2 = 0) ∨ (d1 = 0 ∧ d2 = -1)) :
    ((a - d2 = a + 1 ∧ b + d1 = b) ∨ (a - d2 = a ∧ b + d1 = b + 1) ∨
      (a - d2 = a - 1 ∧ b + d1 = b) ∨ (a - d2 = a ∧ b + d1 = b - 1)) ∧
    ((a - d2 + d1 = a - d2 + 1 ∧ b + d1 + d2 = b + d1) ∨
      (a - d2 + d1 = a - d2 ∧ b + d1 + d2 = b + d1 + 1) ∨
      (a - d2 + d1 = a - d2 - 1 ∧ b + d1 + d2 = b + d1) ∨
      (a - d2 + d1 = a - d2 ∧ b + d1 + d2 = b + d1 - 1)) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> omega

/-- On the upper side of the line the contour goes right, to the goal cell. -/
theorem line_zone (F : Frame T r L) {β : ℤ} (hβ : r.1 < β) (hβL : β ≤ r.1 + L)
    (s : Cell × Cell) (hs : OnContour T s) (hsg : ¬ (s.1.1 = r.1 + L + 1 ∧ s.1.2 = r.2))
    (hZ : (s.1.2 = r.2 + 1 ∧ β ≤ s.1.1) ∨ (s.1.1 = r.1 + L + 1 ∧ s.1.2 = r.2)) :
    (((fwd T s).1.2 = r.2 + 1 ∧ β ≤ (fwd T s).1.1) ∨
      ((fwd T s).1.1 = r.1 + L + 1 ∧ (fwd T s).1.2 = r.2)) ∧
      ((fwd T s).1 ≠ s.1 → ((s.1.2 + s.2.1) = r.2 + 1 ∧ β ≤ (s.1.1 - s.2.2)) ∨
      (s.1.1 - s.2.2 = r.1 + L + 1 ∧ s.1.2 + s.2.1 = r.2)) := by
  obtain ⟨e1, e2, e3, e4⟩ := step_num hs
  have p1 := F.ln _ _ e2
  have p2 := F.sd _ _ e3
  rcases e4 with ⟨-, e5, e6, -⟩ | ⟨e4, e4', e5, e6, -⟩ | ⟨e4, e4', e5, e6, -⟩
  · exact ⟨by rw [e5, e6]; exact hZ, fun hn => absurd (Prod.ext e5 e6) hn⟩
  · have p3 := F.ln _ _ e4
    have p4 := F.sd _ _ e4'
    rw [e5, e6]
    refine ⟨?_, fun _ => ?_⟩ <;> rcases e1 with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      omega
  · have p3 := F.ln _ _ e4
    have p4 := F.ln _ _ e4'
    rw [e5, e6]
    refine ⟨?_, fun _ => ?_⟩ <;> rcases e1 with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      omega

set_option maxHeartbeats 1000000 in
/-- From a cell right of the anchor column the contour stays, before the goal cell, below this cell or in
the part of the inner side that the wall cuts off. -/
theorem right_zone (F : Frame T r L)
    {G : ℤ → ℤ → ℤ} {K y : ℤ}
    (hv : ∀ a b, (a, b + 1) ∉ T → G a (b + 1) = G a b)
    (hK : ∀ a b, ¬ (a < r.1 ∨ (a = r.1 ∧ r.2 < b)) ∧ ¬ (b = r.2 ∧ r.1 ≤ a ∧ a ≤ r.1 + L) →
      G a b = K)
    (hh : ∀ a b, (a + 1, b) ∉ T → (a = r.1 ∧ r.2 ≤ b ∧ b < y ∧ G a b = G (a + 1) b + 1) ∨
        (¬ (a = r.1 ∧ r.2 ≤ b ∧ b < y) ∧ G a b = G (a + 1) b))
    (s : Cell × Cell) (hs : OnContour T s) (hsg : ¬ (s.1.1 = r.1 + L + 1 ∧ s.1.2 = r.2))
    (hZ : (s.1.1 ≤ r.1 ∧ G s.1.1 s.1.2 = K + 1) ∨
      (r.1 < s.1.1 ∧ r.2 < s.1.2 ∧ s.1.2 ≤ y) ∨ (s.1.1 = r.1 + L + 1 ∧ s.1.2 = r.2)) :
    (((fwd T s).1.1 ≤ r.1 ∧ G (fwd T s).1.1 (fwd T s).1.2 = K + 1) ∨
      (r.1 < (fwd T s).1.1 ∧ r.2 < (fwd T s).1.2 ∧ (fwd T s).1.2 ≤ y) ∨
      ((fwd T s).1.1 = r.1 + L + 1 ∧ (fwd T s).1.2 = r.2)) ∧
      ((fwd T s).1 ≠ s.1 →
        ((s.1.1 - s.2.2) ≤ r.1 ∧ G (s.1.1 - s.2.2) (s.1.2 + s.2.1) = K + 1) ∨
      (r.1 < (s.1.1 - s.2.2) ∧ r.2 < (s.1.2 + s.2.1) ∧ (s.1.2 + s.2.1) ≤ y) ∨
      (s.1.1 - s.2.2 = r.1 + L + 1 ∧ s.1.2 + s.2.1 = r.2)) := by
  obtain ⟨e1, e2, e3, e4⟩ := step_num hs
  obtain ⟨u1, u2⟩ := unit_steps s.1.1 s.1.2 e1
  have p1 := F.ln _ _ e2
  have p2 := F.sd _ _ e3
  have o1 : G s.1.1 s.1.2 = K ∨ s.1.1 < r.1 ∨ (s.1.1 = r.1 ∧ r.2 < s.1.2) := by
    by_contra hn
    exact hn (Or.inl (hK _ _ ⟨fun hi => hn (Or.inr hi), p1⟩))
  rcases e4 with ⟨-, e5, e6, -⟩ | ⟨e4, e4', e5, e6, -⟩ | ⟨e4, e4', e5, e6, -⟩
  · exact ⟨by rw [e5, e6]; exact hZ, fun hn => absurd (Prod.ext e5 e6) hn⟩
  · have p3 := F.ln _ _ e4
    have p4 := F.sd _ _ e4'
    have w1 := wall_step hv hh e2 e4 u1
    have o2 : G (s.1.1 - s.2.2) (s.1.2 + s.2.1) = K ∨ s.1.1 - s.2.2 < r.1 ∨
        (s.1.1 - s.2.2 = r.1 ∧ r.2 < s.1.2 + s.2.1) := by
      by_contra hn
      exact hn (Or.inl (hK _ _ ⟨fun hi => hn (Or.inr hi), p3⟩))
    rw [e5, e6]
    clear hv hh hK e2 e3 e4 e4' hs u1 u2
    have c1 : ((s.1.1 - s.2.2) ≤ r.1 ∧ G (s.1.1 - s.2.2) (s.1.2 + s.2.1) = K + 1) ∨
      (r.1 < (s.1.1 - s.2.2) ∧ r.2 < (s.1.2 + s.2.1) ∧ (s.1.2 + s.2.1) ≤ y) ∨
      (s.1.1 - s.2.2 = r.1 + L + 1 ∧ s.1.2 + s.2.1 = r.2) := by
      rcases hZ with hZ | hZ | hZ <;>
        rcases w1 with w1 | w1 | w1 <;>
        rcases e1 with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
    exact ⟨c1, fun _ => c1⟩
  · have p3 := F.ln _ _ e4
    have p4 := F.ln _ _ e4'
    have w1 := wall_step hv hh e2 e4 u1
    have o2 : G (s.1.1 - s.2.2) (s.1.2 + s.2.1) = K ∨ s.1.1 - s.2.2 < r.1 ∨
        (s.1.1 - s.2.2 = r.1 ∧ r.2 < s.1.2 + s.2.1) := by
      by_contra hn
      exact hn (Or.inl (hK _ _ ⟨fun hi => hn (Or.inr hi), p3⟩))
    have w2 := wall_step hv hh e4 e4' u2
    have o3 : G (s.1.1 - s.2.2 + s.2.1) (s.1.2 + s.2.1 + s.2.2) = K ∨
        s.1.1 - s.2.2 + s.2.1 < r.1 ∨ (s.1.1 - s.2.2 + s.2.1 = r.1 ∧ r.2 < s.1.2 + s.2.1 + s.2.2) := by
      by_contra hn
      exact hn (Or.inl (hK _ _ ⟨fun hi => hn (Or.inr hi), p4⟩))
    rw [e5, e6]
    clear hv hh hK e2 e3 e4 e4' hs u1 u2
    have c1 : ((s.1.1 - s.2.2) ≤ r.1 ∧ G (s.1.1 - s.2.2) (s.1.2 + s.2.1) = K + 1) ∨
      (r.1 < (s.1.1 - s.2.2) ∧ r.2 < (s.1.2 + s.2.1) ∧ (s.1.2 + s.2.1) ≤ y) ∨
      (s.1.1 - s.2.2 = r.1 + L + 1 ∧ s.1.2 + s.2.1 = r.2) := by
      clear w2 o3 p4
      rcases hZ with hZ | hZ | hZ <;>
        rcases w1 with w1 | w1 | w1 <;>
        rcases e1 with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
    refine ⟨?_, fun _ => c1⟩
    clear w1 o1
    rcases c1 with c1 | c1 | c1 <;> rcases w2 with w2 | w2 | w2 <;>
      rcases e1 with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega

set_option maxHeartbeats 1000000 in
/-- From a cell below the anchor the contour does not go back, before the goal cell, into the bay between
the anchor and this cell. -/
theorem below_zone (F : Frame T r L)
    {G : ℤ → ℤ → ℤ} {K y : ℤ}
    (hv : ∀ a b, (a, b + 1) ∉ T → G a (b + 1) = G a b)
    (hK : ∀ a b, ¬ (a < r.1 ∨ (a = r.1 ∧ r.2 < b)) ∧ ¬ (b = r.2 ∧ r.1 ≤ a ∧ a ≤ r.1 + L) →
      G a b = K)
    (hu : ((r.1 - 1, y) : Cell) ∈ T)
    (hh : ∀ a b, (a + 1, b) ∉ T → (a = r.1 - 1 ∧ y ≤ b ∧ b < r.2 ∧ G a b = G (a + 1) b + (-1)) ∨
        (¬ (a = r.1 - 1 ∧ y ≤ b ∧ b < r.2) ∧ G a b = G (a + 1) b))
    (s : Cell × Cell) (hs : OnContour T s) (hsg : ¬ (s.1.1 = r.1 + L + 1 ∧ s.1.2 = r.2))
    (hZ : ¬ (((s.1.1 < r.1 ∨ (s.1.1 = r.1 ∧ r.2 < s.1.2)) ∧
      G s.1.1 s.1.2 = K - 1) ∨ (r.1 ≤ s.1.1 ∧ y < s.1.2 ∧ s.1.2 < r.2))) :
    (¬ ((((fwd T s).1.1 < r.1 ∨ ((fwd T s).1.1 = r.1 ∧ r.2 < (fwd T s).1.2)) ∧
      G (fwd T s).1.1 (fwd T s).1.2 = K - 1) ∨
      (r.1 ≤ (fwd T s).1.1 ∧ y < (fwd T s).1.2 ∧ (fwd T s).1.2 < r.2))) ∧
      ((fwd T s).1 ≠ s.1 →
        ¬ ((((s.1.1 - s.2.2) < r.1 ∨ ((s.1.1 - s.2.2) = r.1 ∧ r.2 < (s.1.2 + s.2.1))) ∧
      G (s.1.1 - s.2.2) (s.1.2 + s.2.1) = K - 1) ∨
      (r.1 ≤ (s.1.1 - s.2.2) ∧ y < (s.1.2 + s.2.1) ∧ (s.1.2 + s.2.1) < r.2))) := by
  obtain ⟨e1, e2, e3, e4⟩ := step_num hs
  obtain ⟨u1, u2⟩ := unit_steps s.1.1 s.1.2 e1
  have p1 := F.ln _ _ e2
  have p2 := F.sd _ _ e3
  have o1 : G s.1.1 s.1.2 = K ∨ s.1.1 < r.1 ∨ (s.1.1 = r.1 ∧ r.2 < s.1.2) := by
    by_contra hn
    exact hn (Or.inl (hK _ _ ⟨fun hi => hn (Or.inr hi), p1⟩))
  rcases e4 with ⟨-, e5, e6, -⟩ | ⟨e4, e4', e5, e6, -⟩ | ⟨e4, e4', e5, e6, -⟩
  · exact ⟨by rw [e5, e6]; exact hZ, fun hn => absurd (Prod.ext e5 e6) hn⟩
  · have p3 := F.ln _ _ e4
    have p4 := F.sd _ _ e4'
    have w1 := wall_step hv hh e2 e4 u1
    have o2 : G (s.1.1 - s.2.2) (s.1.2 + s.2.1) = K ∨ s.1.1 - s.2.2 < r.1 ∨
        (s.1.1 - s.2.2 = r.1 ∧ r.2 < s.1.2 + s.2.1) := by
      by_contra hn
      exact hn (Or.inl (hK _ _ ⟨fun hi => hn (Or.inr hi), p3⟩))
    have b1 : ¬ (s.1.1 - s.2.2 = r.1 - 1 ∧ s.1.2 + s.2.1 = y) :=
      fun e => e4 (by rw [e.1, e.2]; exact hu)
    rw [e5, e6]
    clear hv hh hK e2 e3 e4 e4' hs u1 u2 hu
    have c1 : ¬ ((((s.1.1 - s.2.2) < r.1 ∨ ((s.1.1 - s.2.2) = r.1 ∧ r.2 < (s.1.2 + s.2.1))) ∧
      G (s.1.1 - s.2.2) (s.1.2 + s.2.1) = K - 1) ∨
      (r.1 ≤ (s.1.1 - s.2.2) ∧ y < (s.1.2 + s.2.1) ∧ (s.1.2 + s.2.1) < r.2)) := by
      obtain ⟨hZ1, hZ2⟩ := not_or.1 hZ
      clear hZ
      rintro (⟨g1, g2⟩ | g1) <;>
        rcases w1 with w1 | w1 | w1 <;>
        rcases e1 with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
    exact ⟨c1, fun _ => c1⟩
  · have p3 := F.ln _ _ e4
    have p4 := F.ln _ _ e4'
    have w1 := wall_step hv hh e2 e4 u1
    have o2 : G (s.1.1 - s.2.2) (s.1.2 + s.2.1) = K ∨ s.1.1 - s.2.2 < r.1 ∨
        (s.1.1 - s.2.2 = r.1 ∧ r.2 < s.1.2 + s.2.1) := by
      by_contra hn
      exact hn (Or.inl (hK _ _ ⟨fun hi => hn (Or.inr hi), p3⟩))
    have w2 := wall_step hv hh e4 e4' u2
    have o3 : G (s.1.1 - s.2.2 + s.2.1) (s.1.2 + s.2.1 + s.2.2) = K ∨
        s.1.1 - s.2.2 + s.2.1 < r.1 ∨ (s.1.1 - s.2.2 + s.2.1 = r.1 ∧ r.2 < s.1.2 + s.2.1 + s.2.2) := by
      by_contra hn
      exact hn (Or.inl (hK _ _ ⟨fun hi => hn (Or.inr hi), p4⟩))
    have b1 : ¬ (s.1.1 - s.2.2 = r.1 - 1 ∧ s.1.2 + s.2.1 = y) :=
      fun e => e4 (by rw [e.1, e.2]; exact hu)
    have b2 : ¬ (s.1.1 - s.2.2 + s.2.1 = r.1 - 1 ∧ s.1.2 + s.2.1 + s.2.2 = y) :=
      fun e => e4' (by rw [e.1, e.2]; exact hu)
    rw [e5, e6]
    clear hv hh hK e2 e3 e4 e4' hs u1 u2 hu
    have c1 : ¬ ((((s.1.1 - s.2.2) < r.1 ∨ ((s.1.1 - s.2.2) = r.1 ∧ r.2 < (s.1.2 + s.2.1))) ∧
      G (s.1.1 - s.2.2) (s.1.2 + s.2.1) = K - 1) ∨
      (r.1 ≤ (s.1.1 - s.2.2) ∧ y < (s.1.2 + s.2.1) ∧ (s.1.2 + s.2.1) < r.2)) := by
      clear w2 o3 p4
      obtain ⟨hZ1, hZ2⟩ := not_or.1 hZ
      clear hZ
      rintro (⟨g1, g2⟩ | g1) <;>
        rcases w1 with w1 | w1 | w1 <;>
        rcases e1 with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
    refine ⟨?_, fun _ => c1⟩
    clear w1 o1
    obtain ⟨hZ1, hZ2⟩ := not_or.1 hZ
    obtain ⟨hc1, hc2⟩ := not_or.1 c1
    clear hZ c1
    rintro (⟨g1, g2⟩ | g1) <;> rcases w2 with w2 | w2 | w2 <;>
      rcases e1 with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega

/-- A set of cells that no unit step of the contour leaves: enough for `stays` and for the swept
corners. `Z` is given on the corner and the end of each step. -/
theorem swept_in (h : Track T r L σ M) {Z : Cell → Prop}
    (hZ : ∀ s, OnContour T s → ¬ (s.1.1 = r.1 + L + 1 ∧ s.1.2 = r.2) → Z s.1 → Z (fwd T s).1 ∧
      ((fwd T s).1 ≠ s.1 → Z (s.1.1 - s.2.2, s.1.2 + s.2.1)))
    {t t' : ℕ} (ht : Z (σ t).1) (htt : t ≤ t') (hM : t' < M) (hne : (σ (t' + 1)).1 ≠ (σ t').1)
    {q : Cell} (hq : q ∈ mvSwept (σ t').1 (σ (t' + 1)).1 (σ t').2) : Z q := by
  have h1 := h.stays (fun s a b c => (hZ s a b c).1) ht t' htt hM.le
  have h2 := hZ _ (h.on t') (h.ne_goal hM) h1
  rw [h.next] at hq hne
  rcases swept_num (h.on t') hq hne with rfl | rfl | h3
  · exact h1
  · exact h2.1
  · have := h2.2 hne
    rwa [show q = ((σ t').1.1 - (σ t').2.2, (σ t').1.2 + (σ t').2.1) from Prod.ext h3.1 h3.2.1]

/-- **The contour does not come back to an outer cell.** If the track arrives at time `t + 1 < M` in a
cell `b` that is not on the inner side, no later move before the goal cell that neither starts nor ends in
`b` sweeps a cell swept by the arrival. -/
theorem no_return (h : Track T r L σ M) {t t' : ℕ} (ht : t + 1 < M) (htt : t + 1 ≤ t')
    (hM : t' < M) (hb : ¬ Inside r (σ (t + 1)).1) (hne : (σ (t + 1)).1 ≠ (σ t).1)
    (hne' : (σ (t' + 1)).1 ≠ (σ t').1) (n1 : (σ t').1 ≠ (σ (t + 1)).1)
    (n2 : (σ (t' + 1)).1 ≠ (σ (t + 1)).1) {q : Cell}
    (hq : q ∈ mvSwept (σ t).1 (σ (t + 1)).1 (σ t).2)
    (hq' : q ∈ mvSwept (σ t').1 (σ (t' + 1)).1 (σ t').2) : False := by
  have F := h.frame
  have hbel := h.not_below (t + 1) ht.le
  have hg := h.ne_goal ht
  have hg0 := h.ne_goal (show t < M by omega)
  obtain ⟨hd, hbT, hsup, -⟩ := step_num (h.on (t + 1))
  have kb := F.ln _ _ hbT
  have ks := F.sd _ _ hsup
  unfold Inside at hb
  have cases3 : ((σ (t + 1)).2.1 = -1 ∧ (σ (t + 1)).2.2 = 0 ∧
        (((σ (t + 1)).1.1 = r.1 + 1 ∧ r.2 < (σ (t + 1)).1.2) ∨
          ((σ (t + 1)).1.1 = r.1 ∧ (σ (t + 1)).1.2 ≤ r.2 - 2))) ∨
      ((σ (t + 1)).2.1 = 0 ∧ (σ (t + 1)).2.2 = -1 ∧ (σ (t + 1)).1.2 = r.2 + 1 ∧
        r.1 < (σ (t + 1)).1.1 ∧ (σ (t + 1)).1.1 ≤ r.1 + L) := by omega
  -- on the line the later moves start on the line
  have hline : (σ (t + 1)).2.1 = 0 → (σ t').1.2 = r.2 + 1 := by
    intro h0
    have c : (σ (t + 1)).1.2 = r.2 + 1 ∧ r.1 < (σ (t + 1)).1.1 ∧
        (σ (t + 1)).1.1 ≤ r.1 + L := by omega
    have := h.stays (Z := fun z => (z.2 = r.2 + 1 ∧ (σ (t + 1)).1.1 ≤ z.1) ∨
        (z.1 = r.1 + L + 1 ∧ z.2 = r.2)) (fun s hs hsg hZ => (line_zone F c.2.1 c.2.2 s hs hsg hZ).1)
      (t := t + 1) (Or.inl ⟨c.1, le_rfl⟩) t' htt hM.le
    have := h.ne_goal hM
    omega
  -- the later move does not sweep the cell `b`
  have hqb : q ≠ (σ (t + 1)).1 := by
    rintro rfl
    have hqj := hq'
    rw [h.next t'] at hqj
    have hqj := swept_num (h.on t') hqj (by rw [← h.next]; exact hne')
    rw [← h.next] at hqj
    rcases hqj with e | e | e
    · exact n1 e.symm
    · exact n2 e.symm
    · obtain ⟨hdj, haj, hpj, -⟩ := step_num (h.on t')
      have k1 := F.ln _ _ haj
      have k2 := F.sd _ _ hpj
      have k3 := h.not_below t' hM.le
      have hbj : ((σ (t' + 1)).1.1, (σ (t' + 1)).1.2) ∉ T := (h.on (t' + 1)).1
      have k4 := F.ln _ _ hbj
      -- a module left of `b` is not the end or the start of the later move
      have k5 : (σ (t + 1)).2.1 = -1 →
          ¬ ((σ (t' + 1)).1.1 = (σ (t + 1)).1.1 - 1 ∧ (σ (t' + 1)).1.2 = (σ (t + 1)).1.2) ∧
          ¬ ((σ t').1.1 = (σ (t + 1)).1.1 - 1 ∧ (σ t').1.2 = (σ (t + 1)).1.2) := by
        intro hl
        have e0 : (σ (t + 1)).2.2 = 0 := by omega
        rw [hl, e0, add_zero, ← sub_eq_add_neg] at hsup
        exact ⟨fun e => hbj (by rw [e.1, e.2]; exact hsup),
          fun e => haj (by rw [e.1, e.2]; exact hsup)⟩
      clear hq hq' n1 n2 hne hne' hb hsup hbT hbj haj hpj
      rcases hdj with hd' | hd' | hd' | hd' <;> rcases cases3 with c | c <;> omega
  -- the arrival in coordinates
  obtain ⟨hdi, hai, hpi, hmv⟩ := step_num (h.on t)
  rw [← h.next] at hmv
  have hmv' : ¬ ((σ (t + 1)).1.1 = (σ t).1.1 ∧ (σ (t + 1)).1.2 = (σ t).1.2) :=
    fun e => hne (Prod.ext e.1 e.2)
  have hqi := hq
  rw [h.next] at hqi
  have hqi := swept_num (h.on t) hqi (by rw [← h.next]; exact hne)
  rw [← h.next] at hqi
  have kai := F.ln _ _ hai
  have hqi : (q.1 = (σ t).1.1 ∧ q.2 = (σ t).1.2) ∨ (q.1 = (σ t).1.1 - (σ t).2.2 ∧
      q.2 = (σ t).1.2 + (σ t).2.1 ∧ (σ (t + 1)).1.1 = q.1 + (σ t).2.1 ∧
      (σ (t + 1)).1.2 = q.2 + (σ t).2.2) := by
    rcases hqi with e | e | e
    · exact Or.inl ⟨by rw [e], by rw [e]⟩
    · exact absurd e hqb
    · exact Or.inr e
  have hqT : (q.1, q.2) ∉ T := by
    rcases hqi with e | e
    · rw [e.1, e.2]; exact hai
    · rw [e.1, e.2.1]
      rcases hmv with m | m | m
      · exact absurd ⟨m.2.1, m.2.2.1⟩ hmv'
      · exact m.1
      · exact m.1
  rcases cases3 with ⟨l1, l2, hAB⟩ | ⟨l1, l2, l3, l4, l5⟩
  · -- the module left of `b`
    rw [l1, l2, add_zero, ← sub_eq_add_neg] at hsup
    -- the arrival comes from above
    have hqpos : q.2 = (σ (t + 1)).1.2 + 1 ∧
        (q.1 = (σ (t + 1)).1.1 ∨ q.1 = (σ (t + 1)).1.1 - 1) := by omega
    rcases hAB with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · -- right of the anchor column
      obtain ⟨G, hv, hh⟩ := h.exists_wall (κ := r.1) (y := (σ (t + 1)).1.2) (lo := r.2)
        (hi := (σ (t + 1)).1.2) (s := 1) (by rw [a1, add_sub_cancel_right] at hsup; exact hsup)
        (Or.inl rfl) (Or.inl ⟨a2, rfl, rfl, rfl⟩)
      have hK : ∀ a b, Outer r L (a, b) → G a b = G (r.1 + L + 1) r.2 := by
        intro a b hab
        refine outer_const (fun a b h1 h2 => ?_) (fun a b _ h2 => (hv a b (F.outer h2)).symm) hab
        have := hh a b (F.outer h2)
        simp only [Outer, Inside] at h1 h2
        omega
      generalize G (r.1 + L + 1) r.2 = K at hK
      simp only [Outer, Inside] at hK
      have hZq := h.swept_in (Z := fun z => (z.1 ≤ r.1 ∧ G z.1 z.2 = K + 1) ∨
          (r.1 < z.1 ∧ r.2 < z.2 ∧ z.2 ≤ (σ (t + 1)).1.2) ∨ (z.1 = r.1 + L + 1 ∧ z.2 = r.2))
        (fun s hs hsg hZ => right_zone F hv hK hh s hs hsg hZ)
        (t := t + 1) (Or.inr (Or.inl ⟨by omega, a2, le_rfl⟩)) htt hM hne' hq'
      -- the cells swept by the arrival are beyond the wall
      have o1 := hK q.1 q.2
      have hup : ((σ (t + 1)).1.1, (σ (t + 1)).1.2 + 1) ∉ T :=
        F.outer ⟨by simp only [Inside]; omega, by dsimp only; omega⟩
      have o2 := hK _ _ (show ¬ ((σ (t + 1)).1.1 < r.1 ∨ (σ (t + 1)).1.1 = r.1 ∧
        r.2 < (σ (t + 1)).1.2 + 1) ∧ ¬ ((σ (t + 1)).1.2 + 1 = r.2 ∧ r.1 ≤ (σ (t + 1)).1.1 ∧
          (σ (t + 1)).1.1 ≤ r.1 + L) by omega)
      rcases hqpos with ⟨q2, q1 | q1⟩
      · omega
      · have w := wall_step hv hh hqT hup (by omega)
        omega
    · -- below the anchor
      obtain ⟨G, hv, hh⟩ := h.exists_wall (κ := r.1 - 1) (y := (σ (t + 1)).1.2)
        (lo := (σ (t + 1)).1.2) (hi := r.2) (s := -1) (by rw [a1] at hsup; exact hsup)
        (Or.inr (by omega)) (Or.inr ⟨by omega, rfl, rfl, rfl⟩)
      have hK : ∀ a b, Outer r L (a, b) → G a b = G (r.1 + L + 1) r.2 := by
        intro a b hab
        refine outer_const (fun a b h1 h2 => ?_) (fun a b _ h2 => (hv a b (F.outer h2)).symm) hab
        have := hh a b (F.outer h2)
        simp only [Outer, Inside] at h1 h2
        omega
      generalize G (r.1 + L + 1) r.2 = K at hK
      simp only [Outer, Inside] at hK
      have hbl : ((r.1 - 1, (σ (t + 1)).1.2) : Cell) ∈ T := by rw [a1] at hsup; exact hsup
      have hZq := h.swept_in (Z := fun z => ¬ (((z.1 < r.1 ∨ (z.1 = r.1 ∧ r.2 < z.2)) ∧
          G z.1 z.2 = K - 1) ∨ (r.1 ≤ z.1 ∧ (σ (t + 1)).1.2 < z.2 ∧ z.2 < r.2)))
        (fun s hs hsg hZ => below_zone F hv hK hbl hh s hs hsg hZ)
        (t := t + 1) (by omega) htt hM hne' hq'
      have hup : ((σ (t + 1)).1.1, (σ (t + 1)).1.2 + 1) ∉ T :=
        F.outer ⟨by simp only [Inside]; omega, by dsimp only; omega⟩
      have o2 := hK _ _ (show ¬ ((σ (t + 1)).1.1 < r.1 ∨ (σ (t + 1)).1.1 = r.1 ∧
        r.2 < (σ (t + 1)).1.2 + 1) ∧ ¬ ((σ (t + 1)).1.2 + 1 = r.2 ∧ r.1 ≤ (σ (t + 1)).1.1 ∧
          (σ (t + 1)).1.1 ≤ r.1 + L) by omega)
      rcases hqpos with ⟨q2, q1 | q1⟩
      · omega
      · have w := wall_step hv hh hqT hup (by omega)
        omega
  · -- on the line
    have hZq := h.swept_in (Z := fun z => (z.2 = r.2 + 1 ∧ (σ (t + 1)).1.1 ≤ z.1) ∨
        (z.1 = r.1 + L + 1 ∧ z.2 = r.2))
      (fun s hs hsg hZ => line_zone F l4 l5 s hs hsg hZ)
      (t := t + 1) (Or.inl ⟨l3, le_rfl⟩) htt hM hne' hq'
    omega

end Track

/-! ## A parked walk stops on the inner side -/

/-- **A walk that stops, stops before the line**: the cell where it is parked is left of the anchor
column or above the anchor. -/
theorem park_inside {n : ℕ} {r : Cell} {X : Cfg} (h : Inv n r X) {k len i : ℕ} {x : Cell}
    {c d : ℕ → Cell} (hx : Movable r X x) (hr : Route r X (up r X k) x len c d)
    (hst : Stops r X x len c d i) : Inside r (c (i + 1)) := by
  obtain ⟨hg1, hg2, -⟩ := h.goal_facts
  obtain ⟨b, u, M, σ, e, -, hb, -, hσ0, hσx, hσ, hM, hMlt, -, -, he, hstep⟩ := hr
  have h0 : OnContour X.S (goalCell r X.L, ((-1, 0) : Cell)) := ⟨hg1, by simp [unit4], hg2⟩
  have h1 : OnContour X.S (up r X k) := OnContour.iterate (fun _ => OnContour.bwd) h0 k
  have h2 : OnContour X.S ((fwd X.S)^[b] (up r X k)) :=
    OnContour.iterate (fun _ => OnContour.fwd) h1 b
  have h3 : OnContour (X.S \ {x}) ((fwd X.S)^[b] (up r X k)) :=
    ⟨fun h => h2.1 h.1, h2.2.1, h2.2.2, hb⟩
  have hall : ∀ i, OnContour (X.S \ {x}) (σ i) := by
    intro i
    induction i with
    | zero => rw [hσ0]; exact OnContour.iterate (fun _ => OnContour.bwd) h3 u
    | succ i ih => rw [hσ]; exact ih.fwd
  have hT : Track (X.S \ {x}) r X.L σ M :=
    ⟨h.frame hx, hall, hσ, by rw [hσx]; exact h.side _ ⟨hx.1, hx.2.1⟩, hMlt⟩
  have F := hT.frame
  -- the route leaves every cell before the goal cell, in the order of the contour
  have hlt : ∀ j < len, e j < M := by
    intro j hj
    refine lt_of_le_of_ne (he j hj.le).1 fun hjM => ?_
    have h4 := (hstep j hj).1
    obtain ⟨h5, h6, -⟩ := he (j + 1) hj
    have h7 := hT.not_below _ h5
    rw [h6, h4, hjM, hσ] at h7
    obtain ⟨m1, -, m2, m3⟩ := step_num (hall M)
    have g1 : (σ M).1.1 = r.1 + X.L + 1 := by rw [hM]; rfl
    have g2 : (σ M).1.2 = r.2 := by rw [hM]; rfl
    have k2 := F.sd _ _ m2
    rcases m3 with m | m | m
    · have k3 := F.sd _ _ m.1
      omega
    · omega
    · omega
  have hmono : ∀ j < len, e j + 1 ≤ e (j + 1) := by
    intro j hj
    by_contra hn
    exact (he (j + 1) hj).2.2 (e j + 1) (by omega) (hlt j hj) (hstep j hj).1.symm
  have hmono' : ∀ m j, m < j → j ≤ len → e m < e j := by
    intro m j hmj
    induction j, hmj using Nat.le_induction with
    | base => exact fun hj => hmono m hj
    | succ j _ ih => exact fun hj => (ih (by omega)).trans (hmono j hj)
  have hdist : ∀ m j, m < j → j ≤ len → c j ≠ c m := by
    intro m j hmj hj
    rw [← (he j hj).2.1]
    exact (he m (by omega)).2.2 _ (hmono' m j hmj hj) (he j hj).1
  obtain ⟨hilen, hcl⟩ := hst
  have hi1 : e i + 1 < M := (hmono i (by omega)).trans_lt (hlt (i + 1) hilen)
  have hci : (σ (e i)).1 = c i := (he i (by omega)).2.1
  obtain ⟨hci1, hdi⟩ := hstep i (by omega)
  by_contra hin
  rcases hcl with ⟨j, hij, hj, ⟨q, hq, hq'⟩, -⟩ | ⟨v, hv, v1, v2, v3, -⟩
  · -- the route crosses its own track later
    have hcj : (σ (e j)).1 = c j := (he j hj.le).2.1
    obtain ⟨hcj1, hdj⟩ := hstep j hj
    rw [hci1, hdi, ← hci] at hq
    rw [hcj1, hdj, ← hcj] at hq'
    refine hT.no_return hi1 ((hmono i (by omega)).trans (hmono' (i + 1) j (by omega) hj.le).le)
      (hlt j hj) (by rw [← hci1]; exact hin) ?_ ?_ ?_ ?_ hq hq'
    · rw [← hci1, hci]; exact hdist i (i + 1) (by omega) (by omega)
    · rw [← hcj1, hcj]; exact hdist j (j + 1) (by omega) (by omega)
    · rw [← hci1, hcj]; exact hdist (i + 1) j (by omega) hj.le
    · rw [← hci1, ← hcj1]; exact hdist (i + 1) (j + 1) (by omega) (by omega)
  · -- a cell beside the line fills no diagonal contact
    have hbT : c (i + 1) ∉ X.S \ {x} := by rw [hci1]; exact (hall _).1
    have k0 := F.ln _ _ hbT
    have k1 := F.sd _ _ v1
    have k2 := F.sd _ _ v2
    have k3 := F.ln _ _ v3
    have k4 := hT.not_below _ hi1.le
    rw [← hci1] at k4
    have k5 := rv_unit_cases hv
    unfold Inside at hin
    simp only [rot90, Prod.fst_add, Prod.snd_add] at k1 k2 k3
    omega

/-! ## The invariant -/

/-- A module that may leave and is put down beside another one: the number of modules and the connected
shape are kept. -/
theorem Inv.put {n : ℕ} {r : Cell} {X : Cfg} (h : Inv n r X) {x e : Cell} (hx : Movable r X x)
    (he : e ∉ X.S \ {x}) (hy : ∃ y ∈ X.S \ {x}, grid.Adj y e) :
    (insert e (X.S \ {x})).Finite ∧ (insert e (X.S \ {x})).ncard = n ∧
      ConnectedShape (insert e (X.S \ {x})) := by
  have hf : (X.S \ {x}).Finite := h.fin.subset Set.sdiff_subset
  refine ⟨hf.insert e, ?_, ?_⟩
  · rw [Set.ncard_insert_of_notMem he hf, Set.ncard_sdiff_singleton_add_one hx.1 h.fin, h.card]
  · rw [Set.insert_eq, Set.union_comm]
    refine gs_connected_union hx.2.2.2 ?_
    rintro _ rfl
    exact hy

/-- A round that parks its module on the inner side keeps the invariant. -/
theorem Inv.parkAt {n : ℕ} {r : Cell} {X : Cfg} (h : Inv n r X) {x e : Cell} (hx : Movable r X x)
    (he : e ∉ X.S \ {x}) (hy : ∃ y ∈ X.S \ {x}, grid.Adj y e) (hin : Inside r e) :
    Inv n r ⟨insert e (X.S \ {x}), insert e X.Q, X.L⟩ := by
  obtain ⟨h1, h2, h3⟩ := h.put hx he hy
  have hel : e ∉ lineC r X.L := by
    rintro ⟨l1, l2, -⟩
    unfold Inside at hin
    omega
  refine ⟨h1, h2, h3, fun p hp => ?_, ?_, ?_⟩
  · exact Or.inr ⟨h.line hp, fun e => hx.2.1 (by rw [← e]; exact hp)⟩
  · rintro p (rfl | hp)
    · exact ⟨Or.inl rfl, hel⟩
    · have := h.parked hp
      exact ⟨Or.inr ⟨this.1, fun e => hx.2.2.1 (by rw [← e]; exact hp)⟩, this.2⟩
  · rintro p ⟨rfl | hp, hl⟩
    · exact hin
    · exact h.side p ⟨hp.1, hl⟩

/-- **One round keeps the invariant.** -/
theorem Inv.round {n : ℕ} {r : Cell} {X Y : Cfg} {a : Act} (h : Inv n r X) (hr : Round r X a Y) :
    Inv n r Y := by
  cases hr with
  | release k c d _ _ =>
    exact ⟨h.fin, h.card, h.conn, h.line, fun p hp => h.parked hp.1, h.side⟩
  | go k len c d _ _ hmov _ hrt _ =>
    obtain ⟨hg, ht, -⟩ := h.goal_facts
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hc0, hcl, _⟩ := hrt
    rw [hc0, hcl]
    generalize sup (up r X k) = x at hmov
    have F := h.frame hmov
    have htip : goalCell r X.L + (-1, 0) ∈ lineC r X.L := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [goalCell, Prod.fst_add, Prod.snd_add] <;> omega
    obtain ⟨h1, h2, h3⟩ := h.put hmov (e := goalCell r X.L) (fun m => hg m.1)
      ⟨goalCell r X.L + (-1, 0), ⟨ht, fun e => hmov.2.1 (by rw [← e]; exact htip)⟩,
        ⟨(1, 0), by simp [unit4], by ext <;> simp⟩⟩
    refine ⟨h1, h2, h3, fun p hp => ?_, fun p hp => ?_, ?_⟩
    · obtain ⟨l1, l2, l3⟩ := hp
      push_cast at l3
      by_cases hl : p.1 ≤ r.1 + X.L
      · have hpl : p ∈ lineC r X.L := ⟨l1, l2, hl⟩
        exact Or.inr ⟨h.line hpl, fun e => hmov.2.1 (by rw [← e]; exact hpl)⟩
      · exact Or.inl (Prod.ext (by simp only [goalCell]; omega) l1)
    · have hp' := h.parked hp
      refine ⟨Or.inr ⟨hp'.1, fun e => hmov.2.2.1 (by rw [← e]; exact hp)⟩, ?_⟩
      rintro ⟨l1, l2, -⟩
      have := h.side p hp'
      omega
    · rintro p ⟨rfl | hp, hl⟩
      · exact absurd ⟨rfl, by simp only [goalCell]; omega,
          by simp only [goalCell]; push_cast; omega⟩ hl
      · refine h.side p ⟨hp.1, fun hl' => hl ⟨hl'.1, hl'.2.1, ?_⟩⟩
        have := hl'.2.2
        push_cast
        omega
  | park k len i c d _ _ hmov hrt hst _ =>
    obtain ⟨hg, ht, hn⟩ := h.goal_facts
    have hw := isWalk_of_route hg ht hn hrt i (Nat.lt_of_succ_lt hst.1)
    have hin := park_inside h hmov hrt hst
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hc0, _⟩ := hrt
    rw [hc0] at hw ⊢
    exact h.parkAt hmov hw.land.1 hw.land.2 hin
  | plug k len c d _ _ _ hpl =>
    have hin := plug_inside h hpl
    obtain ⟨-, -, _, _, _, _, _, _, _, _, -, -, -, -, -, ⟨hlen, hmov, -, -, -, -, hw⟩, -⟩ := hpl
    have hl := (hw (len - 1) (Nat.sub_lt hlen Nat.one_pos)).land
    have e : len - 1 + 1 = len := Nat.sub_add_cancel hlen
    simp only [e] at hl
    exact h.parkAt hmov hl.1 hl.2 hin

/-- The invariant holds at the start. -/
theorem Inv.start {F : Set Cell} {r : Cell} (hc : ConnectedShape F) (hf : F.Finite)
    (hr : Anchor F r) : Inv F.ncard r ⟨F, ∅, 0⟩ := by
  refine ⟨hf, rfl, hc, ?_, fun p hp => absurd hp (Set.notMem_empty p), ?_⟩
  · rintro p ⟨h1, h2, h3⟩
    have : p = r := Prod.ext (by push_cast at h3; omega) h1
    rw [this]; exact hr.1
  · rintro p ⟨hp, hl⟩
    rcases hr.2 p hp with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, lt_of_le_of_ne h2 fun e => hl ⟨e.symm, h1.ge, ?_⟩⟩
      push_cast; omega

/-- **O2 of hub task #7004**: the rule keeps its invariant. -/
theorem invKept : InvKept := by
  intro F r N X a hrun
  have key : ∀ m ≤ N, Inv F.ncard r (X m) := by
    intro m
    induction m with
    | zero => intro _; rw [hrun.init]; exact Inv.start hrun.conn hrun.fin hrun.anchor
    | succ m ih => exact fun hm => (ih (by omega)).round (hrun.round m hm)
  exact key N le_rfl

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign
