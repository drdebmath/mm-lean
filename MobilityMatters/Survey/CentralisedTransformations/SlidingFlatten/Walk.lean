module

public import MobilityMatters.Survey.CentralisedTransformations.Goal
public import Mathlib.Tactic

@[expose] public section

/-!
# Centralised transformations, sliding: a module walks around a connected shape

[Michail2019Transformation] §5, Lemma 11 (p. 28): a module placed on the cell-perimeter of a
connected shape `A` walks the whole perimeter by rotations and slidings (rule: stay put at a
concave corner, slide along a straight wall, rotate around a convex corner).  Here: a module at an
empty cell `p` next to `A` reaches every empty cell `q` next to `A` that lies in the same
4-connected component of the complement of `A` (witnessed by a grid walk avoiding `A`), in at most
`8 |A| + 8` moves, `A` fixed; the proof gives the stronger bound `T + 1 ≤ 4 |A|` (a route without
repeated cells injects into the pairs (module of `A`, direction), `walkBoundRoute`).  Proof: a
discrete crossing potential (`walkCrossingPotential`) shows that the cells reachable from `p` cannot
be separated from `q` along `w`.  Subtask of hub task 1000 (`SlidingFlatten.flatten`).

| Source | Lean name | Status |
|---|---|---|
| [Michail2019Transformation] Lemma 11 (p. 28), with the `O(|A|)` length of the walk | `boundary_walk` | PROVED (discrete crossing-potential argument; the proof gives `T + 1 ≤ 4 |A|`, stated as `T ≤ 8 |A| + 8`) |
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingFlatten

/-- A cell `x` is on the boundary of `A` when `x ∉ A` and `x` is grid-adjacent (`grid.Adj x a`) to some cell `a ∈ A`. -/
def walkBoundaryCell (A : Set Cell) (x : Cell) : Prop :=
  x ∉ A ∧ ∃ a ∈ A, grid.Adj x a

/-- A boundary route of length `T` from `p` to `q`: `f 0 = p`, `f T = q`, every `f t` with `t ≤ T` satisfies `walkBoundaryCell A`, and each step `f t → f (t + 1)` for `t < T` is a `Problems.RotationOrSlidingMove` against the shape `insert (f t) A`. -/
def walkBoundaryRoute (A : Set Cell) (p q : Cell) (T : ℕ) (f : ℕ → Cell) : Prop :=
  f 0 = p ∧ f T = q ∧ (∀ t ≤ T, walkBoundaryCell A (f t)) ∧
    ∀ t < T, Problems.RotationOrSlidingMove (insert (f t) A) (f t) (f (t + 1))

/-- `R` is closed under boundary moves: if `R p` holds, `q` is a boundary cell of `A` (`walkBoundaryCell A q`), and `Problems.RotationOrSlidingMove (insert p A) p q`, then `R q` holds. -/
def walkBoundaryClosed (A : Set Cell) (R : Cell → Prop) : Prop :=
  ∀ {p q : Cell}, R p → walkBoundaryCell A q →
    Problems.RotationOrSlidingMove (insert p A) p q → R q

/-- Given a boundary route `hx` from `p` to `x`, a boundary cell `hy` at `y`, and a move `hm` from `x` to `y` against `insert x A`, extend the route by one step to a boundary route from `p` to `y`. -/
private theorem walkAppendMove {A : Set Cell} {p x y : Cell}
    (hx : ∃ T f, walkBoundaryRoute A p x T f) (hy : walkBoundaryCell A y)
    (hm : Problems.RotationOrSlidingMove (insert x A) x y) :
    ∃ T f, walkBoundaryRoute A p y T f := by
  obtain ⟨T, f, h0, hT, hb, hs⟩ := hx
  let g : ℕ → Cell := fun t => if t ≤ T then f t else y
  refine ⟨T + 1, g, ?_, ?_, ?_, ?_⟩
  · simpa [g] using h0
  · simp [g]
  · intro t ht
    by_cases h : t ≤ T
    · simpa only [g, if_pos h] using hb t h
    · simpa only [g, if_neg h] using hy
  · intro t ht
    by_cases h : t < T
    · have h₁ : t ≤ T := by omega
      have h₂ : t + 1 ≤ T := by omega
      simpa only [g, if_pos h₁, if_pos h₂] using hs t h
    · have he : t = T := by omega
      subst t
      simpa [g, hT] using hm

/-- If `hf` is a boundary route from `p` to `q` of length `T` and `f i = f j` for `i < j ≤ T`, delete the loop from `f i` to `f j` to obtain a boundary route from `p` to `q` of length `T - (j - i)`. -/
private theorem walkEraseLoop {A : Set Cell} {p q : Cell} {T i j : ℕ} {f : ℕ → Cell}
    (hf : walkBoundaryRoute A p q T f) (hij : i < j) (hj : j ≤ T) (he : f i = f j) :
    ∃ g, walkBoundaryRoute A p q (T - (j - i)) g := by
  obtain ⟨h0, hT, hb, hs⟩ := hf
  let g : ℕ → Cell := fun t => f (if t ≤ i then t else t + (j - i))
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · simpa [g] using h0
  · change f (if T - (j - i) ≤ i then T - (j - i) else T - (j - i) + (j - i)) = q
    by_cases hn : T - (j - i) ≤ i
    · have hni : T - (j - i) = i := by omega
      have hjT : j = T := by omega
      rw [if_pos hn, hni, he, hjT]
      exact hT
    · have hnt : T - (j - i) + (j - i) = T := by omega
      rw [if_neg hn, hnt]
      exact hT
  · intro t ht
    by_cases hi : t ≤ i
    · simpa only [g, if_pos hi] using hb t (by omega)
    · simpa only [g, if_neg hi] using hb (t + (j - i)) (by omega)
  · intro t ht
    by_cases hi : t < i
    · have h₁ : t ≤ i := by omega
      have h₂ : t + 1 ≤ i := by omega
      simpa only [g, if_pos h₁, if_pos h₂] using hs t (by omega)
    · by_cases hti : t = i
      · subst t
        have h₁ : ¬ i + 1 ≤ i := by omega
        have h₂ : i + 1 + (j - i) = j + 1 := by omega
        simpa only [g, if_pos (le_refl i), if_neg h₁, h₂, he] using
          hs j (by omega)
      · have h₁ : ¬ t ≤ i := by omega
        have h₂ : ¬ t + 1 ≤ i := by omega
        have h₃ : t + 1 + (j - i) = t + (j - i) + 1 := by omega
        simpa only [g, if_neg h₁, if_neg h₂, h₃] using
          hs (t + (j - i)) (by omega)

/-- The `i`-th unit direction: `i = 0` gives `(1, 0)`, `i = 1` gives `(0, 1)`, `i = 2` gives `(-1, 0)`, and `i = 3` gives `(0, -1)`. -/
def walkUnitDirection (i : Fin 4) : Cell :=
  if i.val = 0 then (1, 0)
  else if i.val = 1 then (0, 1)
  else if i.val = 2 then (-1, 0)
  else (0, -1)

/-- Every `u ∈ Problems.unit4` is one of the four unit directions: there is `i : Fin 4` with `walkUnitDirection i = u`. -/
private theorem walkUnitDirection_complete {u : Cell} (hu : u ∈ Problems.unit4) :
    ∃ i : Fin 4, walkUnitDirection i = u := by
  rcases unit4_cases hu with h | h | h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩
  · exact ⟨2, h.symm⟩
  · exact ⟨3, h.symm⟩

/-- If `A` is finite (`hfin`) and some boundary route from `p` to `q` exists (`hr`), then there is a boundary route from `p` to `q` of length `T ≤ 8 * A.ncard + 8` (the proof uses a shortest route and bounds it more sharply). -/
private theorem walkBoundRoute {A : Set Cell} (hfin : A.Finite) {p q : Cell}
    (hr : ∃ T f, walkBoundaryRoute A p q T f) :
    ∃ T ≤ 8 * A.ncard + 8, ∃ f, walkBoundaryRoute A p q T f := by
  classical
  let T := Nat.find hr
  have hT : ∃ f, walkBoundaryRoute A p q T f := Nat.find_spec hr
  obtain ⟨f, hf⟩ := hT
  have hdistinct (i j : Fin (T + 1)) (hij : i.val < j.val) : f i.val ≠ f j.val := by
    intro he
    have hj : j.val ≤ T := by
      have := j.isLt
      omega
    have hm : T ≤ T - (j.val - i.val) := Nat.find_min' hr (walkEraseLoop hf hij hj he)
    omega
  have hf_inj : Function.Injective (fun i : Fin (T + 1) => f i.val) := by
    intro i j he
    apply Fin.ext
    by_cases hi : i.val < j.val
    · exact (hdistinct i j hi he).elim
    by_cases hj : j.val < i.val
    · exact (hdistinct j i hj he.symm).elim
    omega
  have hcode : ∀ i : Fin (T + 1), ∃ a : ↥(hfin.toFinset), ∃ d : Fin 4,
      f i.val = a.val + walkUnitDirection d := by
    intro i
    have hi : i.val ≤ T := by
      have := i.isLt
      omega
    obtain ⟨_, a, ha, hadj⟩ := hf.2.2.1 i.val hi
    obtain ⟨u, hu, he⟩ := hadj
    obtain ⟨d, hd⟩ := walkUnitDirection_complete (neg_unit4 hu)
    refine ⟨⟨a, by simpa using ha⟩, d, ?_⟩
    change f i.val = a + walkUnitDirection d
    rw [hd, he] <;> abel
  choose a d henc using hcode
  let enc : Fin (T + 1) → ↥(hfin.toFinset) × Fin 4 := fun i => (a i, d i)
  have henc_inj : Function.Injective enc := by
    intro i j he
    change (a i, d i) = (a j, d j) at he
    have ha : a i = a j := congrArg Prod.fst he
    have hd : d i = d j := congrArg Prod.snd he
    apply hf_inj
    change f i.val = f j.val
    rw [henc i, henc j, ha, hd]
  have hcard : T + 1 ≤ hfin.toFinset.card * 4 := by
    simpa only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe] using
      Fintype.card_le_of_injective enc henc_inj
  have hc : A.ncard = hfin.toFinset.card := by
    exact Set.ncard_eq_toFinset_card A hfin
  exact ⟨T, by omega, f, hf⟩

/-- For `u ∈ Problems.unit4` and `v ∈ {Problems.rot90 u, -Problems.rot90 u}`, both directions are nonzero and perpendicular: `u ≠ 0`, `v ≠ 0`, `u + v ≠ 0`, `v ∈ Problems.unit4`, `u ∈ {Problems.rot90 v, -Problems.rot90 v}`, and each of `u` and `-u` lies in `{Problems.rot90 (-v), -Problems.rot90 (-v)}`. -/
private theorem walkQuarterFacts {u v : Cell} (hu : u ∈ Problems.unit4)
    (hv : v ∈ ({Problems.rot90 u, -Problems.rot90 u} : Set Cell)) :
    u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧ v ∈ Problems.unit4 ∧
      u ∈ ({Problems.rot90 v, -Problems.rot90 v} : Set Cell) ∧
      u ∈ ({Problems.rot90 (-v), -Problems.rot90 (-v)} : Set Cell) ∧
      -u ∈ ({Problems.rot90 (-v), -Problems.rot90 (-v)} : Set Cell) := by
  rcases unit4_cases hu with h | h | h | h <;> subst u <;>
    rcases mem_rot90 hv with h | h <;> subst v <;>
    norm_num [Problems.unit4, Problems.rot90, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.ext_iff]

/-- A cell `x` with `x ∉ A` and `x ≠ p` is not in `insert p A`. -/
private theorem walkEmptyAfterInsert {A : Set Cell} {p x : Cell}
    (hx : x ∉ A) (hne : x ≠ p) : x ∉ insert p A := by
  simp [Set.mem_insert_iff, hx, hne]

/-- If `R` is boundary-closed (`hR`), `u ∈ Problems.unit4`, `v ∈ {Problems.rot90 u, -Problems.rot90 u}`, `e ∉ A`, `e + u ∈ A`, `e + v ∉ A` and `e + v + u ∈ A`, then `R e ↔ R (e + v)`: sliding sideways along the wall preserves `R`. -/
private theorem walkSlideReach {A : Set Cell} {R : Cell → Prop}
    (hR : walkBoundaryClosed A R) (e u v : Cell) (hu : u ∈ Problems.unit4)
    (hv : v ∈ ({Problems.rot90 u, -Problems.rot90 u} : Set Cell))
    (he : e ∉ A) (hp : e + u ∈ A) (hn : e + v ∉ A) (hh : e + v + u ∈ A) :
    R e ↔ R (e + v) := by
  obtain ⟨_, hv0, _, hv4, hpv, hpv', _⟩ := walkQuarterFacts hu hv
  have hne : e + v ≠ e := by
    intro h
    exact hv0 (add_left_cancel (h.trans (add_zero e).symm))
  have hback : e + v + -v = e := by abel
  have hb₁ : walkBoundaryCell A e := ⟨he, e + u, hp, u, hu, rfl⟩
  have hb₂ : walkBoundaryCell A (e + v) := ⟨hn, e + v + u, hh, u, hu, rfl⟩
  constructor
  · intro hr
    refine hR hr hb₂ (Or.inr ?_)
    exact ⟨by simp, v, hv4, u, hpv, Set.mem_insert_iff.mpr (Or.inr hp),
      Set.mem_insert_iff.mpr (Or.inr hh), rfl, walkEmptyAfterInsert hn hne⟩
  · intro hr
    refine hR hr hb₁ (Or.inr ?_)
    refine ⟨by simp, -v, neg_unit4 hv4, u, hpv',
      Set.mem_insert_iff.mpr (Or.inr hh), ?_, hback.symm,
      walkEmptyAfterInsert he hne.symm⟩
    rw [hback]
    exact Set.mem_insert_iff.mpr (Or.inr hp)

/-- If `R` is boundary-closed (`hR`), `u ∈ Problems.unit4`, `v ∈ {Problems.rot90 u, -Problems.rot90 u}`, `e ∉ A`, `e + u ∈ A`, `e + v ∉ A` and `e + u + v ∉ A`, then `R e ↔ R (e + u + v)`: turning around the convex corner preserves `R`. -/
private theorem walkTurnReach {A : Set Cell} {R : Cell → Prop}
    (hR : walkBoundaryClosed A R) (e u v : Cell) (hu : u ∈ Problems.unit4)
    (hv : v ∈ ({Problems.rot90 u, -Problems.rot90 u} : Set Cell))
    (he : e ∉ A) (hp : e + u ∈ A) (hs : e + v ∉ A) (hd : e + u + v ∉ A) :
    R e ↔ R (e + u + v) := by
  obtain ⟨hu0, hv0, huv0, hv4, _, _, hperp⟩ := walkQuarterFacts hu hv
  have hn₁ : e + v ≠ e := by
    intro h
    exact hv0 (add_left_cancel (h.trans (add_zero e).symm))
  have hn₂ : e + u + v ≠ e := by
    intro h
    have h' : e + (u + v) = e + 0 := by simpa only [add_assoc, add_zero] using h
    exact huv0 (add_left_cancel h')
  have hn₃ : e + v ≠ e + u + v := by
    intro h
    have h' : e = e + u := add_right_cancel h
    exact hu0 (add_left_cancel (h'.symm.trans (add_zero e).symm))
  have hpivot : e + u + v + -v = e + u := by abel
  have hsweep : e + u + v + -u = e + v := by abel
  have htarget : e + u + v + -v + -u = e := by abel
  have hb₁ : walkBoundaryCell A e := ⟨he, e + u, hp, u, hu, rfl⟩
  have hb₂ : walkBoundaryCell A (e + u + v) :=
    ⟨hd, e + u, hp, -v, neg_unit4 hv4, hpivot.symm⟩
  constructor
  · intro hr
    refine hR hr hb₂ (Or.inl ?_)
    exact ⟨by simp, u, hu, v, hv, Set.mem_insert_iff.mpr (Or.inr hp),
      walkEmptyAfterInsert hs hn₁, rfl, walkEmptyAfterInsert hd hn₂⟩
  · intro hr
    refine hR hr hb₁ (Or.inl ?_)
    refine ⟨by simp, -v, neg_unit4 hv4, -u, hperp, ?_, ?_, htarget.symm,
      walkEmptyAfterInsert he hn₂.symm⟩
    · rw [hpivot]
      exact Set.mem_insert_iff.mpr (Or.inr hp)
    · rw [hsweep]
      exact walkEmptyAfterInsert hs hn₃

private theorem walkCornerMoves {A : Set Cell} {R : Cell → Prop}
    (hR : walkBoundaryClosed A R) (e s z r u v : Cell) (hu : u ∈ Problems.unit4)
    (hv : v ∈ ({Problems.rot90 u, -Problems.rot90 u} : Set Cell))
    (hs : e + u = s) (hz : e + v = z) (hr : e + u + v = r) :
    (e ∉ A → s ∈ A → z ∉ A → r ∉ A → (R e ↔ R r)) ∧
    (e ∉ A → s ∈ A → z ∉ A → r ∈ A → (R e ↔ R z)) ∧
    (e ∉ A → s ∉ A → z ∈ A → r ∈ A → (R e ↔ R s)) := by
  subst s
  subst z
  subst r
  refine ⟨walkTurnReach hR e u v hu hv, ?_, ?_⟩
  · intro he hp hn hh
    exact walkSlideReach hR e u v hu hv he hp hn (by
      simpa only [add_right_comm e u v] using hh)
  · intro he hn hp hh
    obtain ⟨_, _, _, hv4, hpv, _, _⟩ := walkQuarterFacts hu hv
    exact walkSlideReach hR e v u hv4 hpv he hp hn hh

/-- A signed crossing of the boundary at an empty cell in `R`. -/
noncomputable def walkCrossing (A : Set Cell) (R : Cell → Prop) (x y : Cell) : ℤ := by
  classical
  exact if x ∈ A then
    if y ∈ A then 0 else if R y then 1 else 0
  else if y ∈ A then
    if R x then -1 else 0
  else 0

private theorem walkCrossing_reverse (A : Set Cell) (R : Cell → Prop) (x y : Cell) :
    walkCrossing A R x y = -walkCrossing A R y x := by
  classical
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
    by_cases hrx : R x <;> by_cases hry : R y <;>
    norm_num [walkCrossing, hx, hy, hrx, hry]

/-- The signed crossings sum to zero around every elementary square. -/
private theorem walkSquareBalance {A : Set Cell} {R : Cell → Prop}
    (hR : walkBoundaryClosed A R) (x y : ℤ) :
    walkCrossing A R (x, y) (x + 1, y) + walkCrossing A R (x + 1, y) (x + 1, y + 1) =
    walkCrossing A R (x, y) (x, y + 1) + walkCrossing A R (x, y + 1) (x + 1, y + 1) := by
  classical
  let a : Cell := (x, y)
  let b : Cell := (x + 1, y)
  let c : Cell := (x, y + 1)
  let d : Cell := (x + 1, y + 1)
  change walkCrossing A R a b + walkCrossing A R b d =
    walkCrossing A R a c + walkCrossing A R c d
  have ma := walkCornerMoves hR a b c d (1, 0) (0, 1)
    (by simp [Problems.unit4])
    (by norm_num [Problems.rot90, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff])
    (by apply Prod.ext <;> simp [a, b] <;> omega)
    (by apply Prod.ext <;> simp [a, c] <;> omega)
    (by apply Prod.ext <;> simp [a, d] <;> omega)
  have mb := walkCornerMoves hR b a d c (-1, 0) (0, 1)
    (by simp [Problems.unit4])
    (by norm_num [Problems.rot90, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff])
    (by apply Prod.ext <;> simp [a, b] <;> omega)
    (by apply Prod.ext <;> simp [b, d] <;> omega)
    (by apply Prod.ext <;> simp [b, c] <;> omega)
  have mc := walkCornerMoves hR c d a b (1, 0) (0, -1)
    (by simp [Problems.unit4])
    (by norm_num [Problems.rot90, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff])
    (by apply Prod.ext <;> simp [c, d] <;> omega)
    (by apply Prod.ext <;> simp [a, c] <;> omega)
    (by apply Prod.ext <;> simp [b, c] <;> omega)
  have md := walkCornerMoves hR d c b a (-1, 0) (0, -1)
    (by simp [Problems.unit4])
    (by norm_num [Problems.rot90, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff])
    (by apply Prod.ext <;> simp [c, d] <;> omega)
    (by apply Prod.ext <;> simp [b, d] <;> omega)
    (by apply Prod.ext <;> simp [a, d] <;> omega)
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;>
    by_cases hc : c ∈ A <;> by_cases hd : d ∈ A <;>
    simp [walkCrossing, ha, hb, hc, hd]
  all_goals
    first
    | have heq := ma.1 ha hb hc hd
    | have heq := mb.1 hb ha hd hc
    | have heq := mc.1 hc hd ha hb
    | have heq := md.1 hd hc hb ha
    | have heq := ma.2.1 ha hb hc hd
    | have heq := mb.2.1 hb ha hd hc
    | have heq := ma.2.2 ha hb hc hd
    | have heq := mc.2.2 hc hd ha hb
    | skip
  all_goals try simp only [heq]
  all_goals (try split_ifs) <;> omega

def walkPartialSum (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => walkPartialSum g n + g n

def walkAntiderivative (g : ℤ → ℤ) : ℤ → ℤ
  | .ofNat n => walkPartialSum (fun j => g (Int.ofNat j)) n
  | .negSucc n => -(walkPartialSum (fun j => g (Int.negSucc j)) (n + 1))

private theorem walkNegSucc_add_one (n : ℕ) :
    Int.negSucc (n + 1) + 1 = Int.negSucc n := by
  change -((n + 1 + 1 : ℕ) : ℤ) + 1 = -((n + 1 : ℕ) : ℤ)
  omega

private theorem walkAntiderivative_zero (g : ℤ → ℤ) : walkAntiderivative g 0 = 0 := rfl

private theorem walkAntiderivative_step (g : ℤ → ℤ) (i : ℤ) :
    walkAntiderivative g (i + 1) = walkAntiderivative g i + g i := by
  cases i with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change (0 : ℤ) = -(0 + g (Int.negSucc 0)) + g (Int.negSucc 0)
      omega
    | succ n =>
      rw [walkNegSucc_add_one n]
      change -(walkPartialSum (fun j => g (Int.negSucc j)) (n + 1)) =
        -(walkPartialSum (fun j => g (Int.negSucc j)) (n + 1) +
          g (Int.negSucc (n + 1))) + g (Int.negSucc (n + 1))
      omega

private theorem walkIntInduction (Q : ℤ → Prop) (h0 : Q 0)
    (hup : ∀ i, Q i → Q (i + 1)) (hdown : ∀ i, Q (i + 1) → Q i) (i : ℤ) : Q i := by
  cases i with
  | ofNat n =>
    induction n with
    | zero => exact h0
    | succ n ih => exact hup (Int.ofNat n) ih
  | negSucc n =>
    induction n with
    | zero => exact hdown (Int.negSucc 0) h0
    | succ n ih =>
      apply hdown (Int.negSucc (n + 1))
      simpa only [walkNegSucc_add_one] using ih

/-- Integrate first along row zero, then along the destination column. -/
private theorem walkCrossingPotential {A : Set Cell} {R : Cell → Prop}
    (hR : walkBoundaryClosed A R) :
    ∃ P : Cell → ℤ, ∀ a b, grid.Adj a b → P b - P a = walkCrossing A R a b := by
  let H : ℤ → ℤ → ℤ := fun x y => walkCrossing A R (x, y) (x + 1, y)
  let V : ℤ → ℤ → ℤ := fun x y => walkCrossing A R (x, y) (x, y + 1)
  let P : Cell → ℤ := fun a =>
    walkAntiderivative (fun i => H i 0) a.1 + walkAntiderivative (V a.1) a.2
  have hv (x y : ℤ) : P (x, y + 1) - P (x, y) = V x y := by
    change walkAntiderivative (fun i => H i 0) x + walkAntiderivative (V x) (y + 1) -
      (walkAntiderivative (fun i => H i 0) x + walkAntiderivative (V x) y) = V x y
    rw [walkAntiderivative_step]
    omega
  have hh (x y : ℤ) : P (x + 1, y) - P (x, y) = H x y := by
    refine walkIntInduction (fun j => P (x + 1, j) - P (x, j) = H x j) ?_ ?_ ?_ y
    · change walkAntiderivative (fun i => H i 0) (x + 1) + walkAntiderivative (V (x + 1)) 0 -
        (walkAntiderivative (fun i => H i 0) x + walkAntiderivative (V x) 0) = H x 0
      simp only [walkAntiderivative_zero, add_zero, walkAntiderivative_step] <;> omega
    all_goals
      intro j hj
      have hl := hv x j
      have hr := hv (x + 1) j
      have hs : H x j + V (x + 1) j = V x j + H x (j + 1) := walkSquareBalance hR x j
      omega
  refine ⟨P, ?_⟩
  rintro ⟨x, y⟩ b ⟨u, hu, rfl⟩
  rcases unit4_cases hu with h | h | h | h <;> subst u
  · change P (x + 1, y + 0) - P (x, y) = walkCrossing A R (x, y) (x + 1, y + 0)
    simpa only [add_zero] using hh x y
  · change P (x + 0, y + 1) - P (x, y) = walkCrossing A R (x, y) (x + 0, y + 1)
    simpa only [add_zero] using hv x y
  · change P (x + (-1), y + 0) - P (x, y) =
      walkCrossing A R (x, y) (x + (-1), y + 0)
    have hx : x + (-1) + 1 = x := by omega
    have he : P (x + (-1) + 1, y) - P (x + (-1), y) =
        walkCrossing A R (x + (-1), y) (x + (-1) + 1, y) := hh (x + (-1)) y
    rw [hx] at he
    simp only [add_zero]
    rw [walkCrossing_reverse A R (x, y) (x + (-1), y)]
    omega
  · change P (x + 0, y + (-1)) - P (x, y) =
      walkCrossing A R (x, y) (x + 0, y + (-1))
    have hy : y + (-1) + 1 = y := by omega
    have he : P (x, y + (-1) + 1) - P (x, y + (-1)) =
        walkCrossing A R (x, y + (-1)) (x, y + (-1) + 1) := hv x (y + (-1))
    rw [hy] at he
    simp only [add_zero]
    rw [walkCrossing_reverse A R (x, y) (x, y + (-1))]
    omega

private theorem walkSupportEnds {α : Type*} {G : SimpleGraph α} {x y : α}
    (w : G.Walk x y) : x ∈ w.support ∧ y ∈ w.support := by
  induction w with
  | nil => simp [SimpleGraph.Walk.support]
  | cons h tail ih => simp [SimpleGraph.Walk.support, ih.2]

private theorem walkPotentialConstant {α : Type*} {G : SimpleGraph α} {x y : α}
    (w : G.Walk x y) (P : α → ℤ) (Q : α → Prop)
    (hstep : ∀ {a b}, G.Adj a b → Q a → Q b → P a = P b)
    (hw : ∀ a ∈ w.support, Q a) : P x = P y := by
  induction w with
  | nil => rfl
  | cons hab tail ih =>
    have ht : ∀ z ∈ tail.support, Q z := by
      intro z hz
      exact hw z (by simp [SimpleGraph.Walk.support, hz])
    exact (hstep hab (hw _ (by simp [SimpleGraph.Walk.support]))
      (ht _ (walkSupportEnds tail).1)).trans (ih ht)

/-- **[Michail2019Transformation], Lemma 11**: the module at `p` walks around the fixed connected
shape `A` to any empty cell `q` next to `A` in the same component of the complement, one rotation
or sliding per step, in at most `8 |A| + 8` moves. -/
theorem boundary_walk (A : Set Cell) (hA : ConnectedShape A) (hfin : A.Finite)
    (p q : Cell) (hpA : ∃ a ∈ A, grid.Adj p a) (hqA : ∃ a ∈ A, grid.Adj q a)
    (w : grid.Walk p q) (hw : ∀ x ∈ w.support, x ∉ A) :
    ∃ T ≤ 8 * A.ncard + 8, ∃ f : ℕ → Cell, f 0 = p ∧ f T = q ∧
      ∀ t < T, Problems.RotationOrSlidingMove (insert (f t) A) (f t) (f (t + 1)) := by
  classical
  obtain ⟨a, ha, hpa⟩ := hpA
  obtain ⟨b, hb, hqb⟩ := hqA
  have hp := hw p (walkSupportEnds w).1
  have hq := hw q (walkSupportEnds w).2
  let R : Cell → Prop := fun x => ∃ T f, walkBoundaryRoute A p x T f
  have hrp : R p := by
    refine ⟨0, fun _ => p, rfl, rfl, fun _ _ => ⟨hp, a, ha, hpa⟩, ?_⟩
    intro t ht
    omega
  have hR : walkBoundaryClosed A R := by
    intro x y hx hy hm
    exact walkAppendMove hx hy hm
  obtain ⟨P, hP⟩ := walkCrossingPotential hR
  have hpq : P p = P q := by
    refine walkPotentialConstant w P (fun x => x ∉ A) ?_ hw
    intro x y hxy hx hy
    have he : P y - P x = 0 := by simpa [walkCrossing, hx, hy] using hP x y hxy
    omega
  have hconn : (inducedGrid A).Connected := hA
  obtain ⟨wa⟩ := hconn.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  have hab : P a = P b := by
    refine walkPotentialConstant wa (fun x : A => P x.val) (fun _ => True) ?_
      (fun _ _ => True.intro)
    intro x y hxy _ _
    have he : P y.val - P x.val = 0 := by
      simpa [walkCrossing, x.property, y.property] using
        hP x.val y.val (show grid.Adj x.val y.val from hxy)
    change P x.val = P y.val
    omega
  have hpa' : P a - P p = -1 := by simpa [walkCrossing, hp, ha, hrp] using hP p a hpa
  have hrq : R q := by
    by_contra hn
    have hqb' : P b - P q = 0 := by simpa [walkCrossing, hq, hb, hn] using hP q b hqb
    omega
  obtain ⟨T, hT, f, h0, hfT, _, hs⟩ := walkBoundRoute hfin hrq
  exact ⟨T, hT, f, h0, hfT, hs⟩

end MobilityMatters.Survey.CentralisedTransformations.SlidingFlatten
