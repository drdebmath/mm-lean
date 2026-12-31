module

public import MobilityMatters.Survey.ExplorationLuminous.GeneratedRingAsyncStop

@[expose] public section

/-!
# One colour: no terminating ring exploration under SSYNC, for every team (`OneColourGap`)

The model is that of `Papers/Ooshita2022Ring.lean`: `k` robots on the ring `C_n` see, with
`φ = 1`, the multisets of colours on their own node and on the two neighbouring nodes (towers
allowed); with one colour these are the exact numbers of robots.  Rule tables are well-defined
(`WellDefined`); a start is any configuration, chosen by the algorithm on each ring; the
scheduler is fair SSYNC (`Execution`); success is `ExploresTerminating`.

> **`one_colour_unvisited`**: for every well-defined one-colour rule table and every start
> on a ring `C_n` with `n ≥ (k + 1)(4k + 3)`, some fair SSYNC execution never visits some node.
>
> **`oneColourGap_ssync`**, **`oneColourGap`**: the gap `OneColourGapSSYNC` (and so
> `OneColourGap`) of `GeneratedRingAsyncStop.lean` holds for every team;
> **`optimal_colours_async_stop`**: the colour complexity of terminating exploration under
> ASYNC is two (the row `optimal_colours_ring_async_stop`).

## The proof (human version: `proof/ring-async-stop-general-proof.md`)

The scheduler moves **whole towers, one node at a time** (the *tower scheduler*): it activates
all the robots of one node, and sends them the same way when the rule is `← ∨ →`.  With one
colour all the robots of a node see the same view, so a tower never splits: a node empties
when its robots leave, and a move either lands on an empty node or merges two towers.

Call the occupied nodes *towers* and the distance from a tower to the next tower clockwise its
*gap*.  The potential `Om` counts `2` for every gap `1` and `1` for every gap `2`.

1. A rule moves a tower into an empty node only **away** from an adjacent tower: a tower with
   both neighbours empty has a symmetric view, so its rule is `none`, `stay` or `← ∨ →`
   (`WellDefined`).  Such a move turns gaps `(1, g)` into `(2, g - 1)`; `Om` does not grow, and
   it drops by one when `g ≥ 4` (`om_rule`).  A merge lowers `Om` by two (`om_merge`).
2. For `← ∨ →` the scheduler merges when a neighbour is occupied.  An isolated tower with gaps
   `(2, 2)` is moved either way, `Om` does not change (`om_squeeze`).  Otherwise it has a gap of
   at least `3`; the scheduler moves it into that gap and, at the next step, back (a
   *shuttle*), so the configuration is restored.
3. Fix a node `z` and the radius `ρ = B + Om` with `B ≥ 2`.  If no tower lies within `ρ` of `z`,
   the same holds after every step (`inv_rule`, `inv_merge`, `inv_squeeze`): a tower can come
   one node closer to `z` only by a rule move into a gap of at least `4`, which lowers `Om`, and
   so `ρ`, by one.  So `z` is never visited.
4. A start puts at most `k` towers on the ring, so on `C_n` with `n ≥ (k+1)(4k+3)` some window
   of `4k + 3` consecutive nodes is empty (`exists_clear`); its middle node is at distance at
   least `2k + 2 ≥ 2 + Om` from every tower, since `Om ≤ 2k` (`om_le`).

Robot `i` is activated every `k` main steps, so the execution is fair.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace MobilityMatters.Survey.ExplorationLuminous.OneColourGeneral

open MobilityMatters.Papers.Ooshita2022Ring

/-! ## 1. Occupancy and the potential -/

section Potential

variable {n : ℕ} [NeZero n] {k : ℕ}

/-- Node `y` holds a robot. -/
def ob (c : Config (ZMod n) (Fin 1) k) (y : ZMod n) : Bool := decide (∃ i, (c i).1 = y)

lemma ob_iff (c : Config (ZMod n) (Fin 1) k) (y : ZMod n) : ob c y = true ↔ ∃ i, (c i).1 = y := by
  simp [ob]

/-- The term of the potential at a tower `p` whose next two nodes are `q`, `r`: `2` if the gap
is `1`, `1` if it is `2`, `0` otherwise. -/
def gB (p q r : Bool) : ℕ := if p then (if q then 2 else if r then 1 else 0) else 0

/-- The term of the potential at node `y`. -/
def gt (c : Config (ZMod n) (Fin 1) k) (y : ZMod n) : ℕ := gB (ob c y) (ob c (y + 1)) (ob c (y + 2))

/-- **The potential**: `2` per gap `1`, `1` per gap `2`. -/
def Om (c : Config (ZMod n) (Fin 1) k) : ℕ := ∑ y, gt c y

lemma gB_le (p q r : Bool) : gB p q r ≤ if p then 2 else 0 := by
  cases p <;> cases q <;> cases r <;> simp [gB]

/-- The potential is at most twice the number of robots. -/
lemma om_le (c : Config (ZMod n) (Fin 1) k) : Om c ≤ 2 * k := by
  unfold Om gt
  calc ∑ y, gB (ob c y) (ob c (y + 1)) (ob c (y + 2))
      ≤ ∑ y : ZMod n, (if ob c y then 2 else 0) := Finset.sum_le_sum fun y _ => gB_le _ _ _
    _ = 2 * (Finset.univ.filter fun y => ob c y = true).card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * k := by
        apply Nat.mul_le_mul_left
        have hsub : (Finset.univ.filter fun y => ob c y = true) ⊆
            Finset.univ.image fun i => (c i).1 := by
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ob_iff] at hy
          obtain ⟨i, hi⟩ := hy
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

end Potential

/-! ## 2. Distinct nodes on a ring of at least six nodes -/

section Distinct

variable {n : ℕ}

lemma d1 (hn : 6 ≤ n) (x : ZMod n) : x + 1 ≠ x := by
  intro h; exact (smalls hn).1 (by linear_combination h)
lemma d2 (hn : 6 ≤ n) (x : ZMod n) : x + 2 ≠ x := by
  intro h; exact (smalls hn).2.1 (by linear_combination h)
lemma d3 (hn : 6 ≤ n) (x : ZMod n) : x + 3 ≠ x := by
  intro h; exact (smalls hn).2.2.1 (by linear_combination h)
lemma d4 (hn : 6 ≤ n) (x : ZMod n) : x + 4 ≠ x := by
  intro h; exact (smalls hn).2.2.2.1 (by linear_combination h)
lemma d5 (hn : 6 ≤ n) (x : ZMod n) : x + 5 ≠ x := by
  intro h; exact (smalls hn).2.2.2.2 (by linear_combination h)

/-- Two nodes `x + i`, `x + j` with `0 < |i - j| < 6` are distinct. -/
lemma dist_ne (hn : 6 ≤ n) (x : ZMod n) (i j : ℤ) (h0 : i ≠ j) (h6 : |i - j| < 6) :
    x + (i : ZMod n) ≠ x + (j : ZMod n) := by
  intro h
  have hij : ((i - j : ℤ) : ZMod n) = 0 := by push_cast; linear_combination h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hij
  have hlt : (i - j).natAbs < n := by
    have : (i - j).natAbs < 6 := by
      have := abs_lt.mp h6; omega
    omega
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hij (by simpa using hlt)
  exact h0 (by omega)

end Distinct

/-! ## 3. Moving a whole tower -/

section Move

variable {n : ℕ} [NeZero n] {k : ℕ}

/-- All the robots of node `x` go to node `y`. -/
def mv (c : Config (ZMod n) (Fin 1) k) (x y : ZMod n) : Config (ZMod n) (Fin 1) k :=
  fun i => if (c i).1 = x then (y, (c i).2) else c i

lemma ob_mv (c : Config (ZMod n) (Fin 1) k) (x y w : ZMod n) (hx : ob c x = true) :
    ob (mv c x y) w = ((ob c w && decide (w ≠ x)) || decide (w = y)) := by
  rw [ob_iff] at hx
  obtain ⟨i0, hi0⟩ := hx
  apply Bool.eq_iff_iff.mpr
  simp only [ob_iff, mv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : (c i).1 = x
    · simp only [h, ite_true] at hi; exact Or.inr hi.symm
    · simp only [h, ite_false] at hi; exact Or.inl ⟨⟨i, hi⟩, fun hw => h (hi.trans hw)⟩
  · rintro (⟨⟨i, hi⟩, hw⟩ | hw)
    · refine ⟨i, ?_⟩
      have h : ¬ (c i).1 = x := fun h => hw (hi ▸ h)
      simp only [h, ite_false]
      exact hi
    · exact ⟨i0, by simp only [hi0, ite_true, hw]⟩

/-- **The local change of the potential**: if only nodes `a` and `a + 1` change occupancy, only
the terms at `a - 2, …, a + 1` change. -/
lemma om_local (hn : 6 ≤ n) (c c' : Config (ZMod n) (Fin 1) k) (a : ZMod n)
    (hfix : ∀ w, w ≠ a → w ≠ a + 1 → ob c' w = ob c w) :
    Om c' + (gt c (a - 2) + gt c (a - 1) + gt c a + gt c (a + 1)) =
      Om c + (gt c' (a - 2) + gt c' (a - 1) + gt c' a + gt c' (a + 1)) := by
  set S : Finset (ZMod n) := {a - 2, a - 1, a, a + 1} with hS
  have hout : ∀ w ∉ S, gt c' w = gt c w := by
    intro w hw
    simp only [hS, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    obtain ⟨h1, h2, h3, h4⟩ := hw
    unfold gt
    rw [hfix w h3 h4, hfix (w + 1) (fun h => h2 (by linear_combination h))
        (fun h => h3 (by linear_combination h)),
      hfix (w + 2) (fun h => h1 (by linear_combination h))
        (fun h => h2 (by linear_combination h))]
  have hsum : ∀ f : ZMod n → ℕ, ∑ y ∈ S, f y = f (a - 2) + f (a - 1) + f a + f (a + 1) := by
    intro f
    have e1 : a - 2 ≠ a - 1 := fun h => d1 hn (a - 2) (by linear_combination -h)
    have e2 : a - 2 ≠ a := fun h => d2 hn (a - 2) (by linear_combination -h)
    have e3 : a - 2 ≠ a + 1 := fun h => d3 hn (a - 2) (by linear_combination -h)
    have e4 : a - 1 ≠ a := fun h => d1 hn (a - 1) (by linear_combination -h)
    have e5 : a - 1 ≠ a + 1 := fun h => d2 hn (a - 1) (by linear_combination -h)
    have e6 : a ≠ a + 1 := fun h => d1 hn a (by linear_combination -h)
    rw [hS, Finset.sum_insert (by simp [e1, e2, e3]), Finset.sum_insert (by simp [e4, e5]),
      Finset.sum_insert (by simp [e6]), Finset.sum_singleton]
    ring
  have h1 := Finset.sum_add_sum_compl S (gt c)
  have h2 := Finset.sum_add_sum_compl S (gt c')
  have h3 : ∑ y ∈ Sᶜ, gt c' y = ∑ y ∈ Sᶜ, gt c y :=
    Finset.sum_congr rfl fun w hw => hout w (Finset.mem_compl.mp hw)
  unfold Om
  rw [← h1, ← h2, h3, hsum, hsum]
  ring

/-- The four changed terms, in terms of the occupancy of `a - 2, …, a + 3`. -/
lemma sum4 (c : Config (ZMod n) (Fin 1) k) (a : ZMod n) :
    gt c (a - 2) + gt c (a - 1) + gt c a + gt c (a + 1) =
      gB (ob c (a - 2)) (ob c (a - 1)) (ob c a) + gB (ob c (a - 1)) (ob c a) (ob c (a + 1)) +
      gB (ob c a) (ob c (a + 1)) (ob c (a + 2)) + gB (ob c (a + 1)) (ob c (a + 2)) (ob c (a + 3)) := by
  unfold gt
  have e1 : a - 2 + 1 = a - 1 := by ring
  have e2 : a - 2 + 2 = a := by ring
  have e3 : a - 1 + 1 = a := by ring
  have e4 : a - 1 + 2 = a + 1 := by ring
  have e5 : a + 1 + 1 = a + 2 := by ring
  have e6 : a + 1 + 2 = a + 3 := by ring
  rw [e1, e2, e3, e4, e5, e6]


/-- Moving the tower of `x` one node clockwise: the exact change of the potential. -/
lemma om_right (hn : 6 ≤ n) (c : Config (ZMod n) (Fin 1) k) (x : ZMod n) (hx : ob c x = true) :
    Om (mv c x (x + 1)) +
      (gB (ob c (x - 2)) (ob c (x - 1)) true + gB (ob c (x - 1)) true (ob c (x + 1)) +
        gB true (ob c (x + 1)) (ob c (x + 2)) + gB (ob c (x + 1)) (ob c (x + 2)) (ob c (x + 3))) =
    Om c + (gB (ob c (x - 2)) (ob c (x - 1)) false + gB (ob c (x - 1)) false true +
        gB false true (ob c (x + 2)) + gB true (ob c (x + 2)) (ob c (x + 3))) := by
  have hl := om_local hn c (mv c x (x + 1)) x fun w h1 h2 => by
    rw [ob_mv c x (x + 1) w hx]; simp [h1, h2]
  rw [sum4, sum4, hx] at hl
  have hm : ∀ w, w ≠ x → w ≠ x + 1 → ob (mv c x (x + 1)) w = ob c w := fun w h1 h2 => by
    rw [ob_mv c x (x + 1) w hx]; simp [h1, h2]
  have e1 : x - 2 ≠ x := fun h => d2 hn (x - 2) (by linear_combination -h)
  have e2 : x - 2 ≠ x + 1 := fun h => d3 hn (x - 2) (by linear_combination -h)
  have e3 : x - 1 ≠ x := fun h => d1 hn (x - 1) (by linear_combination -h)
  have e4 : x - 1 ≠ x + 1 := fun h => d2 hn (x - 1) (by linear_combination -h)
  have e5 : x + 2 ≠ x := d2 hn x
  have e6 : x + 2 ≠ x + 1 := fun h => d1 hn (x + 1) (by linear_combination h)
  have e7 : x + 3 ≠ x := d3 hn x
  have e8 : x + 3 ≠ x + 1 := fun h => d2 hn (x + 1) (by linear_combination h)
  have hx0 : ob (mv c x (x + 1)) x = false := by
    rw [ob_mv c x (x + 1) x hx]; simp [(d1 hn x).symm]
  have hx1 : ob (mv c x (x + 1)) (x + 1) = true := by
    rw [ob_mv c x (x + 1) (x + 1) hx]; simp
  rw [hm _ e1 e2, hm _ e3 e4, hm _ e5 e6, hm _ e7 e8, hx0, hx1] at hl
  linarith

/-- Moving the tower of `x` one node counterclockwise: the exact change of the potential. -/
lemma om_left (hn : 6 ≤ n) (c : Config (ZMod n) (Fin 1) k) (x : ZMod n) (hx : ob c x = true) :
    Om (mv c x (x - 1)) +
      (gB (ob c (x - 3)) (ob c (x - 2)) (ob c (x - 1)) + gB (ob c (x - 2)) (ob c (x - 1)) true +
        gB (ob c (x - 1)) true (ob c (x + 1)) + gB true (ob c (x + 1)) (ob c (x + 2))) =
    Om c + (gB (ob c (x - 3)) (ob c (x - 2)) true + gB (ob c (x - 2)) true false +
        gB true false (ob c (x + 1)) + gB false (ob c (x + 1)) (ob c (x + 2))) := by
  have hl := om_local hn c (mv c x (x - 1)) (x - 1) fun w h1 h2 => by
    have h2' : w ≠ x := fun h => h2 (by rw [h]; ring)
    rw [ob_mv c x (x - 1) w hx]; simp [h1, h2']
  rw [sum4, sum4] at hl
  have r1 : x - 1 - 2 = x - 3 := by ring
  have r2 : x - 1 - 1 = x - 2 := by ring
  have r3 : x - 1 + 1 = x := by ring
  have r4 : x - 1 + 2 = x + 1 := by ring
  have r5 : x - 1 + 3 = x + 2 := by ring
  rw [r1, r2, r3, r4, r5, hx] at hl
  have hm : ∀ w, w ≠ x → w ≠ x - 1 → ob (mv c x (x - 1)) w = ob c w := fun w h1 h2 => by
    rw [ob_mv c x (x - 1) w hx]; simp [h1, h2]
  have e1 : x - 3 ≠ x := fun h => d3 hn (x - 3) (by linear_combination -h)
  have e2 : x - 3 ≠ x - 1 := fun h => d2 hn (x - 3) (by linear_combination -h)
  have e3 : x - 2 ≠ x := fun h => d2 hn (x - 2) (by linear_combination -h)
  have e4 : x - 2 ≠ x - 1 := fun h => d1 hn (x - 2) (by linear_combination -h)
  have e5 : x + 1 ≠ x := d1 hn x
  have e6 : x + 1 ≠ x - 1 := fun h => d2 hn (x - 1) (by linear_combination h)
  have e7 : x + 2 ≠ x := d2 hn x
  have e8 : x + 2 ≠ x - 1 := fun h => d3 hn (x - 1) (by linear_combination h)
  have hx0 : ob (mv c x (x - 1)) x = false := by
    have : x ≠ x - 1 := fun h => d1 hn (x - 1) (by linear_combination h)
    rw [ob_mv c x (x - 1) x hx]; simp [this]
  have hx1 : ob (mv c x (x - 1)) (x - 1) = true := by
    rw [ob_mv c x (x - 1) (x - 1) hx]; simp
  rw [hm _ e1 e2, hm _ e3 e4, hm _ e5 e6, hm _ e7 e8, hx0, hx1] at hl
  linarith

/-- The direction of a move: `x + δ` with `δ = ±1`. -/
def Dir (δ : ℤ) : Prop := δ = 1 ∨ δ = -1

/-- **A merge** lowers the potential by at least two. -/
lemma om_merge (hn : 6 ≤ n) (c : Config (ZMod n) (Fin 1) k) (x : ZMod n) {δ : ℤ} (hδ : Dir δ)
    (hx : ob c x = true) (hy : ob c (x + δ) = true) : Om (mv c x (x + δ)) + 2 ≤ Om c := by
  rcases hδ with rfl | rfl
  · have h := om_right hn c x hx
    simp only [Int.cast_one] at hy ⊢
    rw [hy] at h
    have key : ∀ p q r s : Bool, gB p q false + gB q false true + gB false true r + gB true r s + 2
        ≤ gB p q true + gB q true true + gB true true r + gB true r s := by decide
    have := key (ob c (x - 2)) (ob c (x - 1)) (ob c (x + 2)) (ob c (x + 3))
    omega
  · have h := om_left hn c x hx
    have e : x + ((-1 : ℤ) : ZMod n) = x - 1 := by push_cast; ring
    rw [e] at hy ⊢
    rw [hy] at h
    have key : ∀ p q r s : Bool, gB p q true + gB q true false + gB true false r + gB false r s + 2
        ≤ gB p q true + gB q true true + gB true true r + gB true r s := by decide
    have := key (ob c (x - 3)) (ob c (x - 2)) (ob c (x + 1)) (ob c (x + 2))
    omega

/-- **A rule move** into an empty node, away from an occupied neighbour: the potential does not
grow, and it drops when the gap entered is at least four. -/
lemma om_rule (hn : 6 ≤ n) (c : Config (ZMod n) (Fin 1) k) (x : ZMod n) {δ : ℤ} (hδ : Dir δ)
    (hx : ob c x = true) (hy : ob c (x + δ) = false) (hb : ob c (x - δ) = true) :
    Om (mv c x (x + δ)) ≤ Om c ∧
      (ob c (x + 2 * δ) = false → ob c (x + 3 * δ) = false → Om (mv c x (x + δ)) + 1 ≤ Om c) := by
  rcases hδ with rfl | rfl
  · have h := om_right hn c x hx
    simp only [Int.cast_one, mul_one] at hy hb ⊢
    rw [hy, hb] at h
    have k1 : ∀ p r s : Bool, gB p true false + gB true false true + gB false true r + gB true r s
        ≤ gB p true true + gB true true false + gB true false r + gB false r s := by decide
    have k2 : ∀ p : Bool, gB p true false + gB true false true + gB false true false +
        gB true false false + 1 ≤ gB p true true + gB true true false + gB true false false +
        gB false false false := by decide
    refine ⟨?_, fun h2 h3 => ?_⟩
    · have := k1 (ob c (x - 2)) (ob c (x + 2)) (ob c (x + 3)); omega
    · rw [h2, h3] at h; have := k2 (ob c (x - 2)); omega
  · have h := om_left hn c x hx
    have e1 : x + ((-1 : ℤ) : ZMod n) = x - 1 := by push_cast; ring
    have e2 : x - ((-1 : ℤ) : ZMod n) = x + 1 := by push_cast; ring
    have e3 : x + 2 * ((-1 : ℤ) : ZMod n) = x - 2 := by push_cast; ring
    have e4 : x + 3 * ((-1 : ℤ) : ZMod n) = x - 3 := by push_cast; ring
    rw [e1] at hy ⊢; rw [e2] at hb; rw [e3, e4]
    rw [hy, hb] at h
    have k1 : ∀ p q s : Bool, gB p q true + gB q true false + gB true false true + gB false true s
        ≤ gB p q false + gB q false true + gB false true true + gB true true s := by decide
    have k2 : ∀ s : Bool, gB false false true + gB false true false + gB true false true +
        gB false true s + 1 ≤ gB false false false + gB false false true + gB false true true +
        gB true true s := by decide
    refine ⟨?_, fun h2 h3 => ?_⟩
    · have := k1 (ob c (x - 3)) (ob c (x - 2)) (ob c (x + 2)); omega
    · rw [h2, h3] at h; have := k2 (ob c (x + 2)); omega

/-- **A squeezed isolated tower** (gaps `2` and `2`) moved either way: the potential does not
grow. -/
lemma om_squeeze (hn : 6 ≤ n) (c : Config (ZMod n) (Fin 1) k) (x : ZMod n) {δ : ℤ} (hδ : Dir δ)
    (hx : ob c x = true) (h1 : ob c (x + 1) = false) (h2 : ob c (x - 1) = false)
    (h3 : ob c (x + 2) = true) (h4 : ob c (x - 2) = true) : Om (mv c x (x + δ)) ≤ Om c := by
  rcases hδ with rfl | rfl
  · have h := om_right hn c x hx
    simp only [Int.cast_one]
    rw [h1, h2, h3, h4] at h
    have key : ∀ s : Bool, gB true false false + gB false false true + gB false true true +
        gB true true s ≤ gB true false true + gB false true false + gB true false true +
        gB false true s := by decide
    have := key (ob c (x + 3)); omega
  · have h := om_left hn c x hx
    have e1 : x + ((-1 : ℤ) : ZMod n) = x - 1 := by push_cast; ring
    rw [e1]
    rw [h1, h2, h3, h4] at h
    have key : ∀ p : Bool, gB p true true + gB true true false + gB true false false +
        gB false false true ≤ gB p true false + gB true false true + gB false true false +
        gB true false true := by decide
    have := key (ob c (x - 3)); omega

end Move

/-! ## 4. The invariant: no tower near a fixed node `z` -/

section Inv

variable {n : ℕ} [NeZero n] {k : ℕ}

/-- No tower within distance `< R` of `z`. -/
def Clear (c : Config (ZMod n) (Fin 1) k) (z : ZMod n) (R : ℤ) : Prop :=
  ∀ j : ℤ, -R < j → j < R → ob c (z + j) = false

/-- **The invariant**: no tower within distance `< B + Om c` of `z`. -/
def Inv (B : ℤ) (z : ZMod n) (c : Config (ZMod n) (Fin 1) k) : Prop := Clear c z (B + Om c)

lemma node_eq {z x : ZMod n} {j δ : ℤ} (h : z + (j : ZMod n) = x + (δ : ZMod n)) (e : ℤ) :
    x + ((e : ℤ) : ZMod n) = z + ((j - δ + e : ℤ) : ZMod n) := by
  push_cast; linear_combination -h

lemma inv_merge (hn : 6 ≤ n) {B : ℤ} {z : ZMod n} {c : Config (ZMod n) (Fin 1) k} {x y : ZMod n}
    {δ : ℤ} (hδ : Dir δ) (hy : y = x + δ) (hI : Inv B z c) (hx : ob c x = true)
    (hyo : ob c y = true) : Inv B z (mv c x y) := by
  subst hy
  have hom := om_merge hn c x hδ hx hyo
  intro j h1 h2
  have hc := hI j (by omega) (by omega)
  rw [ob_mv c x _ _ hx, hc]
  simp only [Bool.false_and, Bool.false_or, decide_eq_false_iff_not]
  intro h; rw [h] at hc; rw [hc] at hyo; exact absurd hyo (by simp)

lemma inv_rule (hn : 6 ≤ n) {B : ℤ} (hB : 2 ≤ B) {z : ZMod n} {c : Config (ZMod n) (Fin 1) k}
    {x y : ZMod n} {δ : ℤ} (hδ : Dir δ) (hy : y = x + δ) (hI : Inv B z c) (hx : ob c x = true)
    (hye : ob c y = false) (hb : ob c (x - δ) = true) : Inv B z (mv c x y) := by
  subst hy
  obtain ⟨hle, hlt⟩ := om_rule hn c x hδ hx hye hb
  have hle' : (Om (mv c x (x + δ)) : ℤ) ≤ Om c := by exact_mod_cast hle
  have hO : (0 : ℤ) ≤ Om c := by positivity
  intro j h1 h2
  have hc := hI j (by omega) (by omega)
  rw [ob_mv c x _ _ hx, hc]
  simp only [Bool.false_and, Bool.false_or, decide_eq_false_iff_not]
  intro h
  have hxz : x = z + ((j - δ : ℤ) : ZMod n) := by push_cast; linear_combination -h
  have hx' := hI (j - δ)
  rw [← hxz, hx] at hx'
  have hout : ¬ (-(B + Om c) < j - δ ∧ j - δ < B + Om c) := fun ⟨a, b⟩ =>
    absurd (hx' a b) (by simp)
  by_cases hs : ob c (x + 2 * δ) = false ∧ ob c (x + 3 * δ) = false
  · have := hlt hs.1 hs.2
    have h' : (Om (mv c x (x + δ)) : ℤ) + 1 ≤ Om c := by exact_mod_cast this
    rcases hδ with rfl | rfl <;> omega
  · have e2 : x + 2 * (δ : ZMod n) = z + ((j - δ + 2 * δ : ℤ) : ZMod n) := by
      rw [← node_eq h (2 * δ)]; push_cast; ring
    have e3 : x + 3 * (δ : ZMod n) = z + ((j - δ + 3 * δ : ℤ) : ZMod n) := by
      rw [← node_eq h (3 * δ)]; push_cast; ring
    apply hs
    rw [e2, e3]
    rcases hδ with rfl | rfl
    · exact ⟨hI _ (by omega) (by omega), hI _ (by omega) (by omega)⟩
    · exact ⟨hI _ (by omega) (by omega), hI _ (by omega) (by omega)⟩

lemma inv_squeeze (hn : 6 ≤ n) {B : ℤ} (hB : 2 ≤ B) {z : ZMod n} {c : Config (ZMod n) (Fin 1) k}
    {x y : ZMod n} {δ : ℤ} (hδ : Dir δ) (hy : y = x + δ) (hI : Inv B z c) (hx : ob c x = true)
    (h1 : ob c (x + 1) = false) (h2 : ob c (x - 1) = false)
    (h3 : ob c (x + 2) = true) (h4 : ob c (x - 2) = true) : Inv B z (mv c x y) := by
  subst hy
  have hle := om_squeeze hn c x hδ hx h1 h2 h3 h4
  have hle' : (Om (mv c x (x + δ)) : ℤ) ≤ Om c := by exact_mod_cast hle
  have hO : (0 : ℤ) ≤ Om c := by positivity
  intro j g1 g2
  have hc := hI j (by omega) (by omega)
  rw [ob_mv c x _ _ hx, hc]
  simp only [Bool.false_and, Bool.false_or, decide_eq_false_iff_not]
  intro h
  have hxz : x = z + ((j - δ : ℤ) : ZMod n) := by push_cast; linear_combination -h
  have hx' := hI (j - δ)
  rw [← hxz, hx] at hx'
  have e2 : x + ((2 * δ : ℤ) : ZMod n) = z + ((j - δ + 2 * δ : ℤ) : ZMod n) := node_eq h (2 * δ)
  have hfar := hI (j - δ + 2 * δ)
  rw [← e2] at hfar
  rcases hδ with rfl | rfl
  · have e : x + (((2 : ℤ) * 1 : ℤ) : ZMod n) = x + 2 := by push_cast; ring
    rw [e, h3] at hfar
    by_cases hj : 0 ≤ j
    · exact absurd (hx' (by omega) (by omega)) (by simp)
    · exact absurd (hfar (by omega) (by omega)) (by simp)
  · have e : x + (((2 : ℤ) * -1 : ℤ) : ZMod n) = x - 2 := by push_cast; ring
    rw [e, h4] at hfar
    by_cases hj : j ≤ 0
    · exact absurd (hx' (by omega) (by omega)) (by simp)
    · exact absurd (hfar (by omega) (by omega)) (by simp)

/-- The intermediate configuration of a shuttle does not occupy `z`. -/
lemma shuttle_clear {B : ℤ} (hB : 2 ≤ B) {z : ZMod n} {c : Config (ZMod n) (Fin 1) k}
    {x : ZMod n} {δ : ℤ} (hδ : Dir δ) (hI : Inv B z c) (hx : ob c x = true) :
    ob (mv c x (x + δ)) z = false := by
  have hO : (0 : ℤ) ≤ Om c := by positivity
  have hz := hI 0 (by omega) (by omega)
  simp only [Int.cast_zero, add_zero] at hz
  rw [ob_mv c x _ _ hx, hz]
  simp only [Bool.false_and, Bool.false_or, decide_eq_false_iff_not]
  intro h
  have := hI (-δ) (by rcases hδ with rfl | rfl <;> omega) (by rcases hδ with rfl | rfl <;> omega)
  rw [h] at this
  push_cast at this
  rw [add_neg_cancel_right, hx] at this
  exact absurd this (by simp)

lemma inv_clear {B : ℤ} (hB : 2 ≤ B) {z : ZMod n} {c : Config (ZMod n) (Fin 1) k}
    (hI : Inv B z c) : ob c z = false := by
  have hO : (0 : ℤ) ≤ Om c := by positivity
  have hz := hI 0 (by omega) (by omega)
  simpa using hz

end Inv

/-! ## 5. The robots: a whole tower moves together -/

section Robots

variable {n : ℕ} [NeZero n] {k : ℕ} {A : Algo (Fin 1)}

/-- The robots of node `x`. -/
def atNode (c : Config (ZMod n) (Fin 1) k) (x : ZMod n) : Fin k → Bool :=
  fun j => decide ((c j).1 = x)

/-- Robot `i` alone. -/
def single (i : Fin k) : Fin k → Bool := fun j => decide (j = i)

lemma newPos_col (c : Config (ZMod n) (Fin 1) k) (i : Fin k) (s : ℤ) :
    (newPos A c i s).2 = (c i).2 := Subsingleton.elim _ _

lemma newPos_same {c : Config (ZMod n) (Fin 1) k} {i j : Fin k} (h : (c j).1 = (c i).1) (s : ℤ) :
    newPos A c j s = newPos A c i s :=
  newPos_congr (Prod.ext h (Subsingleton.elim _ _)) s

/-- Activating a whole node whose robots all go to `y`. -/
lemma step_atNode {c : Config (ZMod n) (Fin 1) k} {x y : ZMod n} {s : ℤ}
    (h : ∀ j, (c j).1 = x → (newPos A c j s).1 = y) :
    stepS A c (atNode c x) (fun _ => s) = mv c x y := by
  funext j
  unfold stepS atNode mv
  by_cases hj : (c j).1 = x
  · simp only [hj, decide_true, ite_true]
    exact Prod.ext (h j hj) (newPos_col c j s)
  · simp [hj]

/-- Activating a robot that does not move. -/
lemma step_idle {c : Config (ZMod n) (Fin 1) k} {i : Fin k} {s : ℤ}
    (h : (newPos A c i s).1 = (c i).1) : stepS A c (single i) (fun _ => s) = c := by
  funext j
  unfold stepS single
  by_cases hj : j = i
  · subst hj
    simp only [decide_true, ite_true]
    exact Prod.ext h (newPos_col c j s)
  · simp [hj]

/-- If the two choices of the scheduler give different nodes, the rule is `← ∨ →`. -/
lemma either_form {c : Config (ZMod n) (Fin 1) k} {i : Fin k}
    (h : (newPos A c i 1).1 ≠ (newPos A c i (-1)).1) (s : ℤ) :
    (newPos A c i s).1 = if s = 1 then (c i).1 + 1 else (c i).1 - 1 := by
  unfold newPos at h ⊢
  rcases hact : act A c i with _ | ⟨⟨col, mv⟩, o⟩
  · rw [hact] at h; exact absurd rfl h
  · rw [hact] at h
    cases mv
    · exact absurd rfl h
    · exact absurd rfl h
    · exact absurd rfl h
    · rfl

/-- A tower whose rule does not depend on the scheduler and moves it has an occupied
neighbour: an isolated tower has a symmetric view. -/
lemma det_not_isolated (hA : WellDefined A) (hn : 3 ≤ n) {c : Config (ZMod n) (Fin 1) k}
    {i : Fin k} (hq : (newPos A c i 1).1 = (newPos A c i (-1)).1)
    (hx : (newPos A c i 1).1 ≠ (c i).1) :
    ob c ((c i).1 + 1) = true ∨ ob c ((c i).1 - 1) = true := by
  by_contra hne
  simp only [not_or, Bool.not_eq_true] at hne
  have hiso : ∀ j, (c j).1 ≠ (c i).1 + 1 ∧ (c j).1 ≠ (c i).1 - 1 := by
    intro j
    constructor
    · intro h; have := (ob_iff c _).mpr ⟨j, h⟩; rw [hne.1] at this; exact absurd this (by simp)
    · intro h; have := (ob_iff c _).mpr ⟨j, h⟩; rw [hne.2] at this; exact absurd this (by simp)
  have h1 := newPos_isolated hA.respectsSymmetry hiso 1
  have h2 := newPos_isolated hA.respectsSymmetry hiso (-1)
  simp only [ite_true] at h1
  simp only [show (-1 : ℤ) ≠ 1 by norm_num, ite_false] at h2
  rcases h1 with h1 | h1
  · exact hx h1
  rcases h2 with h2 | h2
  · exact hx (hq.trans h2)
  · apply zmod_two_ne_zero hn
    have := h1.symm.trans (hq.trans h2)
    linear_combination this

lemma occ_zero_of_ob {c : Config (ZMod n) (Fin 1) k} {y : ZMod n} (h : ob c y = false) :
    occ c y = 0 :=
  occ_eq_zero fun j hj => by
    have := (ob_iff c y).mpr ⟨j, hj⟩; rw [h] at this; exact absurd this (by simp)

lemma occ_mv_target {c : Config (ZMod n) (Fin 1) k} {x y : ZMod n} (hy : ob c y = false) :
    occ (mv c x y) y = occ c x := by
  unfold occ
  apply Finset.sum_congr rfl
  intro j _
  unfold mv
  by_cases hj : (c j).1 = x
  · simp [hj]
  · have hne : (c j).1 ≠ y := fun h' => by
      have := (ob_iff c y).mpr ⟨j, h'⟩; rw [hy] at this; exact absurd this (by simp)
    simp [hj, hne]

lemma ob_dir {c : Config (ZMod n) (Fin 1) k} {x : ZMod n} {δ : ℤ} (hδ : Dir δ)
    (h1 : ob c (x + 1) = false) (h2 : ob c (x - 1) = false) : ob c (x + δ) = false := by
  rcases hδ with rfl | rfl
  · simpa using h1
  · have e : x + ((-1 : ℤ) : ZMod n) = x - 1 := by push_cast; ring
    rw [e]; exact h2

/-- After the first half of a shuttle the moved robots see what they saw before. -/
lemma view_shuttle (hn : 6 ≤ n) {c : Config (ZMod n) (Fin 1) k} {x : ZMod n} {δ : ℤ} (hδ : Dir δ)
    (hx : ob c x = true) (h1 : ob c (x + 1) = false) (h2 : ob c (x - 1) = false)
    (h3 : ob c (x + 2 * δ) = false) {j : Fin k} (hj : (c j).1 = x) (o : Orient) :
    view (mv c x (x + δ)) j o = view c j o := by
  have hj' : mv c x (x + δ) j = (x + δ, (c j).2) := by simp [mv, hj]
  have hy := ob_dir hδ h1 h2
  have hxx : ob (mv c x (x + δ)) x = false := by
    rw [ob_mv c x _ x hx]
    have : x ≠ x + δ := by
      rcases hδ with rfl | rfl
      · simpa using (d1 hn x).symm
      · intro h; apply d1 hn (x - 1)
        have e : x + ((-1 : ℤ) : ZMod n) = x - 1 := by push_cast; ring
        rw [e] at h; linear_combination h
    simp [this]
  have hx2 : ob (mv c x (x + δ)) (x + 2 * δ) = false := by
    rw [ob_mv c x _ _ hx, h3]
    have : x + 2 * (δ : ZMod n) ≠ x + δ := by
      rcases hδ with rfl | rfl
      · intro h; apply d1 hn x; push_cast at h; linear_combination h
      · intro h; apply d1 hn (x - 2); push_cast at h; linear_combination -h
    simp [this]
  have hl : occ (mv c x (x + δ)) (x + δ - 1) = 0 ∧ occ (mv c x (x + δ)) (x + δ + 1) = 0 := by
    rcases hδ with rfl | rfl
    · refine ⟨occ_zero_of_ob ?_, occ_zero_of_ob ?_⟩
      · simpa using hxx
      · have e : x + ((1 : ℤ) : ZMod n) + 1 = x + 2 * ((1 : ℤ) : ZMod n) := by push_cast; ring
        rw [e]; exact hx2
    · refine ⟨occ_zero_of_ob ?_, occ_zero_of_ob ?_⟩
      · have e : x + ((-1 : ℤ) : ZMod n) - 1 = x + 2 * ((-1 : ℤ) : ZMod n) := by push_cast; ring
        rw [e]; exact hx2
      · have e : x + ((-1 : ℤ) : ZMod n) + 1 = x := by push_cast; ring
        rw [e]; exact hxx
  have hc1 := occ_zero_of_ob h1
  have hc2 := occ_zero_of_ob h2
  unfold view
  rw [hj', hj]
  cases o <;> simp only [leftNode, rightNode, hl.1, hl.2, hc1, hc2, occ_mv_target hy]

/-- Translating a robot together with everything it sees translates its move. -/
lemma newPos_shift {c c' : Config (ZMod n) (Fin 1) k} {i j : Fin k}
    (hv : ∀ o, view c' j o = view c i o) (s : ℤ) :
    (newPos A c' j s).1 = (newPos A c i s).1 + ((c' j).1 - (c i).1) := by
  have ha : act A c' j = act A c i := by unfold act; rw [hv .fwd, hv .bwd]
  unfold newPos
  rw [ha]
  rcases act A c i with _ | ⟨⟨col, mv⟩, o⟩
  · simp
  · cases mv <;> cases o <;> simp only [target, leftNode, rightNode] <;> (try split_ifs) <;> ring

/-- **The shuttle**: the tower comes back, and the configuration is restored. -/
lemma shuttle_back (hn : 6 ≤ n) {c : Config (ZMod n) (Fin 1) k} {x : ZMod n} {δ : ℤ} (hδ : Dir δ)
    (hx : ob c x = true) (h1 : ob c (x + 1) = false) (h2 : ob c (x - 1) = false)
    (h3 : ob c (x + 2 * δ) = false)
    (hE : ∀ j, (c j).1 = x → ∀ s, (newPos A c j s).1 = if s = 1 then x + 1 else x - 1) :
    stepS A (mv c x (x + δ)) (atNode (mv c x (x + δ)) (x + δ)) (fun _ => -δ) = c := by
  have hy := ob_dir hδ h1 h2
  have hnot : ∀ j, (c j).1 ≠ x + δ := fun j h' => by
    have := (ob_iff c _).mpr ⟨j, h'⟩; rw [hy] at this; exact absurd this (by simp)
  rw [step_atNode (y := x)]
  · funext j
    unfold mv
    by_cases hj : (c j).1 = x
    · simp only [hj, ite_true]; exact Prod.ext hj.symm rfl
    · simp [hj, hnot j]
  · intro j hj
    have hjx : (c j).1 = x := by
      by_contra hne
      have : mv c x (x + δ) j = c j := by simp [mv, hne]
      rw [this] at hj; exact hnot j hj
    have hsh := newPos_shift (A := A) (c' := mv c x (x + δ)) (c := c) (i := j) (j := j)
      (view_shuttle hn hδ hx h1 h2 h3 hjx) (-δ)
    rw [hsh, hE j hjx (-δ), hj, hjx]
    rcases hδ with rfl | rfl
    · simp only [show (-(1 : ℤ)) ≠ 1 by norm_num, ite_false]; push_cast; ring
    · simp only [neg_neg, ite_true]; push_cast; ring

end Robots

/-! ## 6. The tower scheduler -/

section Run

variable {n : ℕ} [NeZero n] {k : ℕ}

/-- The state of the scheduler: the configuration, a pending return move (node, direction),
and the number of main steps so far. -/
structure St (n k : ℕ) where
  c : Config (ZMod n) (Fin 1) k
  ph : Option (ZMod n × ℤ)
  m : ℕ

/-- The robot served by main step `m`. -/
def rob (hk : 0 < k) (m : ℕ) : Fin k := ⟨m % k, Nat.mod_lt _ hk⟩

/-- **A main step**: activation, direction, pending return.  Robot `i = m mod k` is served;
`x` is its node. -/
def mainDec (A : Algo (Fin 1)) (hk : 0 < k) (c : Config (ZMod n) (Fin 1) k) (m : ℕ) :
    (Fin k → Bool) × ℤ × Option (ZMod n × ℤ) :=
  let i := rob hk m
  let x := (c i).1
  if (newPos A c i 1).1 ≠ (newPos A c i (-1)).1 then
    if ob c (x + 1) then (atNode c x, 1, none)
    else if ob c (x - 1) then (atNode c x, -1, none)
    else if ob c (x + 2) && ob c (x - 2) then (atNode c x, 1, none)
    else if !ob c (x + 2) then (atNode c x, 1, some (x + 1, -1))
    else (atNode c x, -1, some (x - 1, 1))
  else if (newPos A c i 1).1 = x then (single i, 1, none)
  else (atNode c x, 1, none)

/-- The decision of the scheduler in a state. -/
def dec (A : Algo (Fin 1)) (hk : 0 < k) (s : St n k) : (Fin k → Bool) × ℤ × Option (ZMod n × ℤ) :=
  match s.ph with
  | some (y, d) => (atNode s.c y, if d = 1 then 1 else -1, none)
  | none => mainDec A hk s.c s.m

/-- The next state. -/
def nxt (A : Algo (Fin 1)) (hk : 0 < k) (s : St n k) : St n k :=
  ⟨stepS A s.c (dec A hk s).1 (fun _ => (dec A hk s).2.1), (dec A hk s).2.2,
    match s.ph with
    | some _ => s.m
    | none => s.m + 1⟩

/-- The run of the scheduler. -/
def run (A : Algo (Fin 1)) (hk : 0 < k) (s0 : St n k) : ℕ → St n k
  | 0 => s0
  | t + 1 => nxt A hk (run A hk s0 t)

/-- The invariant of the run. -/
def Good (A : Algo (Fin 1)) (B : ℤ) (z : ZMod n) (s : St n k) : Prop :=
  match s.ph with
  | none => Inv B z s.c
  | some (y, d) => ∃ c0 : Config (ZMod n) (Fin 1) k, ∃ x : ZMod n, ∃ δ : ℤ, Dir δ ∧
      y = x + δ ∧ d = -δ ∧ Inv B z c0 ∧ ob c0 x = true ∧ ob c0 (x + 1) = false ∧
      ob c0 (x - 1) = false ∧ ob c0 (x + 2 * δ) = false ∧ s.c = mv c0 x (x + δ) ∧
      (∀ j, (c0 j).1 = x → ∀ s, (newPos A c0 j s).1 = if s = 1 then x + 1 else x - 1)

variable {A : Algo (Fin 1)}

lemma rob_at (hk : 0 < k) (c : Config (ZMod n) (Fin 1) k) (m : ℕ) :
    ob c (c (rob hk m)).1 = true := (ob_iff c _).mpr ⟨_, rfl⟩

lemma cast1 (x : ZMod n) : x + ((1 : ℤ) : ZMod n) = x + 1 := by push_cast; ring
lemma castm1 (x : ZMod n) : x + ((-1 : ℤ) : ZMod n) = x - 1 := by push_cast; ring

/-- The main step keeps the invariant. -/
lemma main_good (hA : WellDefined A) (hn : 6 ≤ n) {B : ℤ} (hB : 2 ≤ B) {z : ZMod n} (hk : 0 < k)
    {c : Config (ZMod n) (Fin 1) k} (hI : Inv B z c) (m : ℕ) :
    Good A B z (⟨stepS A c (mainDec A hk c m).1 (fun _ => (mainDec A hk c m).2.1),
      (mainDec A hk c m).2.2, m + 1⟩ : St n k) := by
  set i := rob hk m with hi
  set x := (c i).1 with hxdef
  have hx : ob c x = true := rob_at hk c m
  have hδ1 : Dir (1 : ℤ) := Or.inl rfl
  have hδm : Dir (-1 : ℤ) := Or.inr rfl
  unfold mainDec
  simp only [← hi, ← hxdef]
  by_cases hq : (newPos A c i 1).1 ≠ (newPos A c i (-1)).1
  · have hE : ∀ j, (c j).1 = x → ∀ s, (newPos A c j s).1 = if s = 1 then x + 1 else x - 1 :=
      fun j hj s => by rw [newPos_same hj s]; exact either_form hq s
    have hR : ∀ j, (c j).1 = x → (newPos A c j 1).1 = x + 1 := fun j hj => by
      rw [hE j hj]; simp
    have hL : ∀ j, (c j).1 = x → (newPos A c j (-1)).1 = x - 1 := fun j hj => by
      rw [hE j hj]; simp
    rw [ite_eq_left hq]
    by_cases h1 : ob c (x + 1) = true
    · simp only [h1, ite_true]
      show Inv B z _
      rw [step_atNode hR]
      exact inv_merge hn hδ1 (cast1 x).symm hI hx h1
    simp only [Bool.not_eq_true] at h1
    simp only [h1, Bool.false_eq_true, ite_false]
    by_cases h2 : ob c (x - 1) = true
    · simp only [h2, ite_true]
      show Inv B z _
      rw [step_atNode hL]
      exact inv_merge hn hδm (castm1 x).symm hI hx h2
    simp only [Bool.not_eq_true] at h2
    simp only [h2, Bool.false_eq_true, ite_false]
    by_cases h34 : (ob c (x + 2) && ob c (x - 2)) = true
    · simp only [h34, ite_true]
      show Inv B z _
      rw [step_atNode hR]
      simp only [Bool.and_eq_true] at h34
      exact inv_squeeze hn hB hδ1 (cast1 x).symm hI hx h1 h2 h34.1 h34.2
    simp only [Bool.not_eq_true] at h34
    simp only [h34, Bool.false_eq_true, ite_false]
    by_cases h3 : ob c (x + 2) = false
    · simp only [h3, Bool.not_false, ite_true]
      refine ⟨c, x, 1, hδ1, (cast1 x).symm, rfl, hI, hx, h1, h2, ?_, ?_, hE⟩
      · simpa using h3
      · rw [step_atNode hR, cast1]
    · simp only [Bool.not_eq_false] at h3
      simp only [h3, Bool.not_true, Bool.false_eq_true, ite_false]
      have h4 : ob c (x - 2) = false := by simpa [h3] using h34
      refine ⟨c, x, -1, hδm, (castm1 x).symm, by norm_num, hI, hx, h1, h2, ?_, ?_, hE⟩
      · have e : x + 2 * ((-1 : ℤ) : ZMod n) = x - 2 := by push_cast; ring
        rw [e]; exact h4
      · rw [step_atNode hL, castm1]
  · rw [ite_eq_right hq]
    simp only [ne_eq, not_not] at hq
    by_cases hstay : (newPos A c i 1).1 = x
    · rw [ite_eq_left hstay]
      show Inv B z _
      rw [step_idle hstay]; exact hI
    · rw [ite_eq_right hstay]
      show Inv B z _
      have hall : ∀ j, (c j).1 = x → (newPos A c j 1).1 = (newPos A c i 1).1 :=
        fun j hj => by rw [newPos_same hj]
      rw [step_atNode hall]
      have hnb := det_not_isolated hA (by omega) hq hstay
      rcases newPos_mem (A := A) c i (s := 1) with h | h | h
      · exact absurd h hstay
      · rw [h]
        by_cases hy : ob c (x + 1) = true
        · exact inv_merge hn hδ1 (cast1 x).symm hI hx hy
        · simp only [Bool.not_eq_true] at hy
          have hb : ob c (x - 1) = true := by
            rcases hnb with h' | h'
            · rw [← hxdef] at h'; rw [hy] at h'; exact absurd h' (by simp)
            · exact h'
          exact inv_rule hn hB hδ1 (cast1 x).symm hI hx hy (by simpa using hb)
      · rw [h]
        by_cases hy : ob c (x - 1) = true
        · exact inv_merge hn hδm (castm1 x).symm hI hx hy
        · simp only [Bool.not_eq_true] at hy
          have hb : ob c (x + 1) = true := by
            rcases hnb with h' | h'
            · exact h'
            · rw [← hxdef] at h'; rw [hy] at h'; exact absurd h' (by simp)
          refine inv_rule hn hB hδm (castm1 x).symm hI hx hy ?_
          have e : x - ((-1 : ℤ) : ZMod n) = x + 1 := by push_cast; ring
          rw [e]; exact hb

/-- Every step keeps the invariant. -/
lemma good_nxt (hA : WellDefined A) (hn : 6 ≤ n) {B : ℤ} (hB : 2 ≤ B) {z : ZMod n} (hk : 0 < k)
    {s : St n k} (hG : Good A B z s) : Good A B z (nxt A hk s) := by
  rcases s with ⟨c, ph, m⟩
  rcases ph with _ | ⟨y, d⟩
  · exact main_good hA hn hB hk hG m
  · obtain ⟨c0, x, δ, hδ, rfl, rfl, hI, hx, h1, h2, h3, rfl, hE⟩ := hG
    show Inv B z (stepS A (mv c0 x (x + δ)) (atNode (mv c0 x (x + δ)) (x + δ))
      (fun _ => if -δ = 1 then 1 else -1))
    have hd : (if -δ = 1 then (1 : ℤ) else -1) = -δ := by rcases hδ with rfl | rfl <;> norm_num
    rw [hd, shuttle_back hn hδ hx h1 h2 h3 hE]
    exact hI

lemma good_run (hA : WellDefined A) (hn : 6 ≤ n) {B : ℤ} (hB : 2 ≤ B) {z : ZMod n} (hk : 0 < k)
    {s0 : St n k} (h0 : Good A B z s0) : ∀ t, Good A B z (run A hk s0 t)
  | 0 => h0
  | t + 1 => good_nxt hA hn hB hk (good_run hA hn hB hk h0 t)

lemma good_clear {B : ℤ} (hB : 2 ≤ B) {z : ZMod n} {s : St n k} (hG : Good A B z s) :
    ob s.c z = false := by
  rcases s with ⟨c, ph, m⟩
  rcases ph with _ | ⟨y, d⟩
  · exact inv_clear hB hG
  · obtain ⟨c0, x, δ, hδ, rfl, rfl, hI, hx, -, -, -, rfl, -⟩ := hG
    exact shuttle_clear hB hδ hI hx

lemma good_nonempty (hk : 0 < k) {B : ℤ} {z : ZMod n} {s : St n k} (hG : Good A B z s) :
    ∃ i, (dec A hk s).1 i = true := by
  rcases s with ⟨c, ph, m⟩
  rcases ph with _ | ⟨y, d⟩
  · refine ⟨rob hk m, ?_⟩
    show (mainDec A hk c m).1 (rob hk m) = true
    unfold mainDec
    dsimp only
    split_ifs <;> simp [atNode, single]
  · obtain ⟨c0, x, δ, hδ, rfl, rfl, hI, hx, -, -, -, rfl, -⟩ := hG
    have : ob (mv c0 x (x + δ)) (x + δ) = true := by rw [ob_mv c0 x _ _ hx]; simp
    obtain ⟨j, hj⟩ := (ob_iff _ _).mp this
    exact ⟨j, by simp [dec, atNode, hj]⟩

lemma dec_dir (hk : 0 < k) (s : St n k) : (dec A hk s).2.1 = 1 ∨ (dec A hk s).2.1 = -1 := by
  rcases s with ⟨c, ph, m⟩
  rcases ph with _ | ⟨y, d⟩
  · show (mainDec A hk c m).2.1 = 1 ∨ (mainDec A hk c m).2.1 = -1
    unfold mainDec
    dsimp only
    split_ifs <;> simp
  · show (if d = 1 then (1 : ℤ) else -1) = 1 ∨ (if d = 1 then (1 : ℤ) else -1) = -1
    split_ifs <;> simp

lemma main_soon (hk : 0 < k) (s0 : St n k) (t : ℕ) :
    ∃ t' ≥ t, (run A hk s0 t').m = (run A hk s0 t).m ∧ (run A hk s0 t').ph = none := by
  rcases h : (run A hk s0 t).ph with _ | ⟨y, d⟩
  · exact ⟨t, le_refl t, rfl, h⟩
  · refine ⟨t + 1, by omega, ?_, ?_⟩
    · show (nxt A hk (run A hk s0 t)).m = _
      unfold nxt; rw [h]
    · show (nxt A hk (run A hk s0 t)).ph = none
      unfold nxt dec; rw [h]

lemma reach (hk : 0 < k) (s0 : St n k) :
    ∀ d t, ∃ t' ≥ t, (run A hk s0 t').m = (run A hk s0 t).m + d ∧ (run A hk s0 t').ph = none
  | 0, t => by simpa using main_soon hk s0 t
  | d + 1, t => by
    obtain ⟨t1, ht1, hm1, hp1⟩ := main_soon (A := A) hk s0 t
    have hm2 : (run A hk s0 (t1 + 1)).m = (run A hk s0 t).m + 1 := by
      show (nxt A hk (run A hk s0 t1)).m = _
      unfold nxt; rw [hp1, hm1]
    obtain ⟨t2, ht2, hm3, hp3⟩ := reach hk s0 d (t1 + 1)
    exact ⟨t2, by omega, by rw [hm3, hm2]; ring, hp3⟩

lemma fair_run (hk : 0 < k) (s0 : St n k) (i : Fin k) (t : ℕ) :
    ∃ t' ≥ t, (dec A hk (run A hk s0 t')).1 i = true := by
  set M := k * (run A hk s0 t).m + i.val
  have hM : (run A hk s0 t).m ≤ M := by
    have : (run A hk s0 t).m ≤ k * (run A hk s0 t).m := Nat.le_mul_of_pos_left _ hk
    omega
  obtain ⟨t', ht', hm, hp⟩ := reach (A := A) hk s0 (M - (run A hk s0 t).m) t
  refine ⟨t', ht', ?_⟩
  have hm' : (run A hk s0 t').m = M := by rw [hm]; omega
  have hrob : rob hk (run A hk s0 t').m = i := by
    apply Fin.ext
    simp only [rob, hm', M, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  rcases hs : run A hk s0 t' with ⟨c, ph, m⟩
  rw [hs] at hp hrob
  simp only at hp hrob
  subst hp
  show (mainDec A hk c m).1 i = true
  rw [← hrob]
  unfold mainDec
  dsimp only
  split_ifs <;> simp [atNode, single]

end Run

/-! ## 7. An empty window, and the theorems -/

section Main

variable {n : ℕ} {k : ℕ}

/-- **An empty window**: on a ring of at least `(k + 1)(4k + 3)` nodes, some node has no robot
within distance `2k + 1`. -/
lemma exists_clear [NeZero n] (hn : (k + 1) * (4 * k + 3) ≤ n) (c : Config (ZMod n) (Fin 1) k) :
    ∃ z : ZMod n, Clear c z (2 * k + 2) := by
  by_contra hno
  have hall : ∀ i : Fin (k + 1), ∃ j : ℤ, ∃ r : Fin k, -(2 * (k : ℤ) + 2) < j ∧ j < 2 * k + 2 ∧
      (c r).1 = (((i.val * (4 * k + 3) : ℕ) : ℤ) : ZMod n) + (j : ZMod n) := by
    intro i
    have h : ¬ Clear c ((((i.val * (4 * k + 3) : ℕ) : ℤ) : ZMod n)) (2 * k + 2) :=
      fun hc => hno ⟨_, hc⟩
    unfold Clear at h
    push Not at h
    obtain ⟨j, h1, h2, h3⟩ := h
    obtain ⟨r, hr⟩ := (ob_iff c _).mp (by rwa [ne_eq, Bool.not_eq_false] at h3)
    exact ⟨j, r, h1, h2, hr⟩
  choose J R hJ1 hJ2 hJ3 using hall
  have hinj : Function.Injective R := by
    intro a b hab
    have h := (hJ3 a).symm.trans ((congrArg (fun r => (c r).1) hab).trans (hJ3 b))
    set D : ℤ := ((a.val * (4 * k + 3) : ℕ) : ℤ) + J a - (((b.val * (4 * k + 3) : ℕ) : ℤ) + J b)
      with hD
    have hD0 : ((D : ℤ) : ZMod n) = 0 := by
      rw [hD]; push_cast; push_cast at h; linear_combination h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hD0
    have ha := a.isLt
    have hb := b.isLt
    have hlt : D.natAbs < n := by
      have e : D = ((a.val : ℤ) - b.val) * (4 * k + 3) + (J a - J b) := by rw [hD]; push_cast; ring
      have hu1 : -(k : ℤ) ≤ (a.val : ℤ) - b.val := by omega
      have hu2 : (a.val : ℤ) - b.val ≤ k := by omega
      have hP : (0 : ℤ) < 4 * k + 3 := by positivity
      have h1 : -((k : ℤ) * (4 * k + 3)) ≤ ((a.val : ℤ) - b.val) * (4 * k + 3) := by nlinarith
      have h2 : ((a.val : ℤ) - b.val) * (4 * k + 3) ≤ (k : ℤ) * (4 * k + 3) := by nlinarith
      have hn' : ((k : ℤ) + 1) * (4 * k + 3) ≤ n := by exact_mod_cast hn
      have := hJ1 a; have := hJ2 a; have := hJ1 b; have := hJ2 b
      have hlo : -(n : ℤ) < D := by rw [e]; nlinarith
      have hhi : D < n := by rw [e]; nlinarith
      omega
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hD0 (by simpa using hlt)
    have e : ((a.val : ℤ) - b.val) * (4 * k + 3) = J b - J a := by
      have : D = ((a.val : ℤ) - b.val) * (4 * k + 3) + (J a - J b) := by rw [hD]; push_cast; ring
      omega
    have hP : (0 : ℤ) < 4 * k + 3 := by positivity
    have := hJ1 a; have := hJ2 a; have := hJ1 b; have := hJ2 b
    apply Fin.ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · have hu : (a.val : ℤ) - b.val ≤ -1 := by omega
      have : ((a.val : ℤ) - b.val) * (4 * k + 3) ≤ -(4 * k + 3) := by nlinarith
      omega
    · have hu : (1 : ℤ) ≤ (a.val : ℤ) - b.val := by omega
      have : (4 * k + 3 : ℤ) ≤ ((a.val : ℤ) - b.val) * (4 * k + 3) := by nlinarith
      omega
  have := Fintype.card_le_of_injective R hinj
  simp at this

variable {A : Algo (Fin 1)}

/-- **The main theorem.**  For every well-defined one-colour rule table for `k ≥ 1` robots
(towers allowed) and every start on a ring of at least `(k + 1)(4k + 3)` nodes, the tower
scheduler gives a fair SSYNC execution that never visits some node. -/
theorem one_colour_unvisited (hA : WellDefined A) (hk : 0 < k) (hn : (k + 1) * (4 * k + 3) ≤ n)
    (c₀ : Config (ZMod n) (Fin 1) k) : ∃ e : Execution A c₀, ∃ z : ZMod n, ∀ t i, (e.conf t i).1 ≠ z := by
  have hn6 : 6 ≤ n := by nlinarith
  have : NeZero n := ⟨by omega⟩
  obtain ⟨z, hz⟩ := exists_clear hn c₀
  set B : ℤ := 2 * k + 2 - Om c₀ with hBdef
  have hB : 2 ≤ B := by
    have := om_le c₀
    have : (Om c₀ : ℤ) ≤ 2 * k := by exact_mod_cast this
    omega
  have hI0 : Inv B z c₀ := by
    unfold Inv; rw [hBdef]; simpa using hz
  let s0 : St n k := ⟨c₀, none, 0⟩
  have hG : ∀ t, Good A B z (run A hk s0 t) := good_run hA hn6 hB hk hI0
  refine ⟨{ conf := fun t => (run A hk s0 t).c
            active := fun t => (dec A hk (run A hk s0 t)).1
            dir := fun t _ => (dec A hk (run A hk s0 t)).2.1
            start := rfl
            step := fun t => rfl
            dir_range := fun t _ => dec_dir hk _
            nonempty := fun t => good_nonempty hk (hG t)
            fair := fun i t => fair_run hk s0 i t }, z, ?_⟩
  intro t i h
  have hc := good_clear hB (hG t)
  have := (ob_iff _ _).mpr ⟨i, h⟩
  rw [hc] at this
  exact absurd this (by simp)

/-- No one-colour rule table explores every ring and terminates under SSYNC, whatever start it
designates on each ring (the ring `C_n` with `n = (k + 1)(4k + 3)` fails). -/
theorem one_colour_fail (hA : WellDefined A) (hk : 0 < k)
    (start : ∀ n, Config (ZMod n) (Fin 1) k) :
    ¬ ∀ n, 3 ≤ n → SolvesSSYNC A (start n) ExploresTerminating := by
  intro hall
  have h3 : 3 ≤ (k + 1) * (4 * k + 3) := by nlinarith
  obtain ⟨e, z, hz⟩ := one_colour_unvisited hA hk le_rfl (start ((k + 1) * (4 * k + 3)))
  exact not_terminating_of_unvisited hz (hall _ h3 e)

end Main

open MobilityMatters.Assemble.LuminousRing
open MobilityMatters.Assemble.LuminousRingAsync
open MobilityMatters.Survey.ExplorationLuminous.GeneratedRingAsyncStop
open MobilityMatters.Survey.ExplorationLuminous.Models

/-- **`OneColourGapSSYNC` holds**: no one-colour algorithm, with any team, explores every ring
and terminates under SSYNC. -/
theorem oneColourGap_ssync : OneColourGapSSYNC := by
  rintro ⟨c, k, hk0, A, hA, st⟩ hc _
  simp only at hc
  subst hc
  exact one_colour_fail hA hk0 st

/-- **`OneColourGap` holds** (an ASYNC solution is an SSYNC one). -/
theorem oneColourGap : OneColourGap := oneColourGap_of_ssync oneColourGap_ssync

/-- **The colour complexity of terminating ring exploration under ASYNC is two**
(`φ = 1`): the row `optimal_colours_ring_async_stop`. -/
theorem optimal_colours_async_stop :
    Claims.exploration_luminous.obligation_optimal_colours_ring_async_stop
      model_ring_async_stop model_ring_async_stop_assumptions :=
  optimal_colours_async_stop_of_gap oneColourGap

#print axioms one_colour_unvisited
#print axioms one_colour_fail
#print axioms oneColourGap_ssync
#print axioms oneColourGap
#print axioms optimal_colours_async_stop

end MobilityMatters.Survey.ExplorationLuminous.OneColourGeneral
