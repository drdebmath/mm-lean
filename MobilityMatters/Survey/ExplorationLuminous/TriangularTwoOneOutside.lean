module

public import MobilityMatters.Survey.ExplorationLuminous.TriangularTwoOneGame

@[expose] public section

/-!
# Two robots, one colour, `φ = 1`: runs outside the invariant

Stub of hub task #904.  Outside `Inv` both robots are on nodes of depth at least two, so the
round is fixed by the rules: a frozen or swapping pair, a tower or lone robots stepping down, or
a pair that separates (and then steps down).  A run either reaches `Inv` or is eventually
confined to two nodes.  Proof idea: the sum of the depths drops at every round in which a lone
robot or a tower steps down, rises by at most one in a separating pair round, which is followed
by lone rounds; otherwise the pair is frozen or swaps.  Simulated first
(`ownscratch/lane8/game6.py`: every cycle outside `Inv` uses at most two nodes).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.TriangularTwoOne

open MobilityMatters.Graphs

variable {a b : ℕ}

/-! ## Status (hub task #3358, part of #904: [Das2025Triangular] Theorem 3.2, p. 251)

| source | Lean name | status |
|---|---|---|
| abstract game of #904 (no paper statement): a run outside `Inv` reaches `Inv` or stays on two nodes | `outside_run` | PROVED |
| a separating pair round: distance ≥ 2, depth sum rises by ≤ 1 | `outside_sep` | PROVED |
| outside `Inv` the round is determined | `outside_astep_det` | PROVED |
| one or two rounds: frozen, swap, or the depth sum drops | `outside_step_cases` | PROVED |

The argument: outside `Inv` both depths are at least two, so every clause of `RMove` is
deterministic.  A tower or lone robots stepping down lower the depth sum by two; a separating
pair (`some k`, `k ≠ 0`) raises it by at most one (`outside_sep_core`, the two robots move by
opposite vectors) and leaves the robots at distance two or three, so the next round is frozen or
lowers it by two.  The sum is a natural number, so some round is frozen (`none`, `lone = false`,
`tower = false`) or a swap (`some 0`), and from then on the run repeats on two nodes.
-/

/-- **Depth bounds every side distance.** If `m ≤ depth p`, the node `p` (column `p.1`, height
`p.2`) lies at least `m` from each of the four sides of the `a × b` grid: `m ≤ p.1`,
`m + p.1 + 1 ≤ a` (that is, `m ≤ a - 1 - p.1`), `m ≤ p.2` and `m + p.2 + 1 ≤ b`.  The two upper
bounds are stated additively, so they carry `p.1 < a`, `p.2 < b` and avoid truncated
subtraction.  Used with `m = depth p` (and with `m = depth x + 1` for a node `x'` whose depth
is one more) to feed `omega` in `outside_sep_core`. -/
theorem outside_depth_ge {p : Fin a × Fin b} {m : ℕ} (h : m ≤ depth p) :
    m ≤ p.1.val ∧ m + p.1.val + 1 ≤ a ∧ m ≤ p.2.val ∧ m + p.2.val + 1 ≤ b := by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  unfold depth at h
  omega

/-- **The depth is attained at one side.** `depth p` is the minimum of the four side distances,
so it equals one of them: the column `p.1`, the distance `a - 1 - p.1` to the far column
(written `depth p + p.1 + 1 = a`), the height `p.2`, or `b - 1 - p.2` (written
`depth p + p.2 + 1 = b`).  With `outside_depth_ge` this gives `omega` the exact value of the
depth in `outside_sep_core`. -/
theorem outside_depth_eq (p : Fin a × Fin b) :
    depth p = p.1.val ∨ depth p + p.1.val + 1 = a ∨ depth p = p.2.val ∨
      depth p + p.2.val + 1 = b := by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  unfold depth
  omega

/-- **A separating pair cannot both climb** (core of `outside_sep`).  Let `x`, `y` be adjacent
nodes (hexagonal norm of `triAxial y - triAxial x` equal to one) and `1 ≤ n ≤ 5`.  If, in axial
coordinates, `x'` is `x` moved by the direction to `y` rotated `n` times by 60 degrees, and `y'`
is `y` moved by the direction to `x` rotated `n` times (the two robots move by opposite vectors,
the `PairMove (some k)` rule with `k = n ≠ 0` applied to both robots), then it is impossible
that both depths rise by one: `depth x' = depth x + 1` and `depth y' = depth y + 1` give
`False`.  No depth hypothesis on `x`, `y` is needed.  Proof: by `outside_depth_ge` and
`outside_depth_eq` for the four nodes, the six possible unit directions (`hexNorm_eq_one_iff`)
and the five values of `n`, each case closed by `omega`.  With `depth_le_of_adj` it yields the
bound `depth x' + depth y' ≤ depth x + depth y + 1` of `outside_sep`. -/
theorem outside_sep_core (n : ℕ) (hn1 : 1 ≤ n) (hn5 : n ≤ 5) {x y x' y' : Fin a × Fin b}
    (hadj : hexNorm (triAxial y - triAxial x) = 1)
    (hx : triAxial x' = triAxial x + triRot^[n] (triAxial y - triAxial x))
    (hy : triAxial y' = triAxial y + triRot^[n] (triAxial x - triAxial y))
    (hx' : depth x' = depth x + 1) (hy' : depth y' = depth y + 1) : False := by
  obtain ⟨h1, h2, h3, h4⟩ := outside_depth_ge (le_of_eq hx'.symm)
  obtain ⟨h5, h6, h7, h8⟩ := outside_depth_ge (le_of_eq hy'.symm)
  have e1 := outside_depth_eq x
  have e2 := outside_depth_eq y
  have g1 := outside_depth_ge (le_refl (depth x))
  have g2 := outside_depth_ge (le_refl (depth y))
  have hd := (hexNorm_eq_one_iff _).1 hadj
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff, triAxial, Prod.fst_sub,
    Prod.snd_sub] at hd
  obtain rfl | rfl | rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  all_goals
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, triRot, triAxial,
      Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hx hy
    omega

/-- The rotation keeps the hexagonal norm. -/
theorem outside_hexNorm_rot (v : ℤ × ℤ) : hexNorm (triRot v) = hexNorm v := by
  obtain ⟨p, q⟩ := v
  simp only [hexNorm, triRot]
  omega

/-- Any number `n` of 60-degree rotations keeps the hexagonal norm (induction on `n` from
`outside_hexNorm_rot`).  In `outside_sep` it shows that the moves of a separating pair round
go to neighbours (`(triGraph a b).Adj x x'` and `(triGraph a b).Adj y y'`). -/
theorem outside_hexNorm_iter (n : ℕ) (v : ℤ × ℤ) : hexNorm (triRot^[n] v) = hexNorm v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, outside_hexNorm_rot]

/-- **After a separating pair round the two robots are at hexagonal distance at least two.**
Pure lattice fact over `ℤ × ℤ`: for `1 ≤ n ≤ 5`, a unit vector `Y - X`, `X' = X + triRot^[n] (Y - X)`
and `Y' = Y + triRot^[n] (X - Y)`, one has `2 ≤ hexNorm (Y' - X')`.  So after the round the
robots are on distinct, non-adjacent nodes, and the next round applies the lone rule
(used in `outside_step_cases`). -/
theorem outside_gap (n : ℕ) (hn1 : 1 ≤ n) (hn5 : n ≤ 5) (X Y X' Y' : ℤ × ℤ)
    (hd : hexNorm (Y - X) = 1)
    (hx : X' = X + triRot^[n] (Y - X)) (hy : Y' = Y + triRot^[n] (X - Y)) :
    2 ≤ hexNorm (Y' - X') := by
  subst hx hy
  obtain ⟨x1, x2⟩ := X
  obtain ⟨y1, y2⟩ := Y
  obtain rfl | rfl | rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  all_goals
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, triRot, hexNorm,
      Prod.mk_sub_mk, Prod.mk_add_mk] at hd ⊢
    omega

/-- **A separating pair round** (rule `some k`, `k ≠ 0`): the robots end at distance at least
two, and the sum of their depths rises by at most one. -/
theorem outside_sep {x y x' y' : Fin a × Fin b} (k : Fin 6) (hk : k ≠ 0)
    (hadj : (triGraph a b).Adj x y)
    (hx : triAxial x' = triAxial x + triRot^[k.val] (triAxial y - triAxial x))
    (hy : triAxial y' = triAxial y + triRot^[k.val] (triAxial x - triAxial y)) :
    2 ≤ hexNorm (triAxial y' - triAxial x') ∧ depth x' + depth y' ≤ depth x + depth y + 1 := by
  have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
  have hk1 : 1 ≤ k.val := by omega
  have hk5 : k.val ≤ 5 := Nat.le_of_lt_succ k.isLt
  have h' : hexNorm (triAxial y - triAxial x) = 1 := hadj
  refine ⟨outside_gap k.val hk1 hk5 _ _ _ _ h' hx hy, ?_⟩
  have ax' : (triGraph a b).Adj x x' := by
    show hexNorm (triAxial x' - triAxial x) = 1
    rw [sub_eq_iff_eq_add'.2 hx, outside_hexNorm_iter]
    exact h'
  have ay' : (triGraph a b).Adj y y' := by
    show hexNorm (triAxial y' - triAxial y) = 1
    rw [sub_eq_iff_eq_add'.2 hy, outside_hexNorm_iter]
    exact hadj.symm
  have l1 := depth_le_of_adj ax'
  have l2 := depth_le_of_adj ay'
  by_contra hlt
  exact outside_sep_core k.val hk1 hk5 h' hx hy (by omega) (by omega)

/-- Outside `Inv` both robots have depth at least two. -/
theorem outside_depth_two {p : (Fin a × Fin b) × (Fin a × Fin b)} (hp : ¬ Inv p) :
    2 ≤ depth p.1 ∧ 2 ≤ depth p.2 := by
  have h : ¬ min (depth p.1) (depth p.2) ≤ 1 := fun h => hp (Or.inl h)
  omega

/-- **On a node of positive depth the move of a robot is determined.**  If `1 ≤ depth x`, any two
moves `RMove R x y x1` and `RMove R x y x2` of the robot at `x` (partner at `y`) agree: the
tower, pair and lone clauses of `RMove` each fix the target (`down x`, `x`, or a target fixed
by its axial coordinates, `triAxial_injective`); only the border clause (depth zero) is
nondeterministic. -/
theorem outside_rmove_det {R : Rules} {x y x1 x2 : Fin a × Fin b} (hd : 1 ≤ depth x)
    (h1 : RMove R x y x1) (h2 : RMove R x y x2) : x1 = x2 := by
  by_cases hxy : x = y
  · rw [h1.2.1 hd hxy, h2.2.1 hd hxy]
  by_cases ha : (triGraph a b).Adj x y
  · have e1 := h1.2.2.1 hd ha
    have e2 := h2.2.2.1 hd ha
    cases hp : R.pair with
    | none =>
      rw [hp] at e1 e2
      change x1 = x at e1
      change x2 = x at e2
      rw [e1, e2]
    | some k =>
      rw [hp] at e1 e2
      change triAxial x1 = _ at e1
      change triAxial x2 = _ at e2
      exact triAxial_injective a b (e1.trans e2.symm)
  · rw [h1.2.2.2 hd hxy ha, h2.2.2.2 hd hxy ha]

/-- **Outside `Inv` the round is determined.**  If both robots are on nodes of positive depth
(`1 ≤ depth p.1`, `1 ≤ depth p.2`; outside `Inv` both depths are at least two by
`outside_depth_two`), then two abstract rounds `AStep R p q` and `AStep R p q'` from the same
positions give the same positions `q = q'` (`outside_rmove_det` for each robot). -/
theorem outside_astep_det {R : Rules} {p q q' : (Fin a × Fin b) × (Fin a × Fin b)}
    (h1 : 1 ≤ depth p.1) (h2 : 1 ≤ depth p.2) (hq : AStep R p q) (hq' : AStep R p q') :
    q = q' :=
  Prod.ext (outside_rmove_det h1 hq.1 hq'.1) (outside_rmove_det h2 hq.2 hq'.2)

/-- **One or two rounds outside `Inv`**: for rounds `(x, y) → q → r` with neither `(x, y)` nor
`q` in `Inv`, either the first round is frozen (`q = (x, y)`: tower or lone rule off, or pair
rule `none`), or a swap (`q = (y, x)`: pair rule `some 0`), or the depth sum drops by at least
two in the first round (a tower or lone robots step down), or, after a separating pair round
(`some k`, `k ≠ 0`, `outside_sep`), the second round is frozen (`r = q`) or lowers the depth
sum by two, so `r` has depth sum at least one below that of `(x, y)`. -/
theorem outside_step_cases (R : Rules) {x y : Fin a × Fin b}
    {q r : (Fin a × Fin b) × (Fin a × Fin b)}
    (hpq : AStep R (x, y) q) (hqr : AStep R q r) (hp : ¬ Inv (x, y)) (hq : ¬ Inv q) :
    q = (x, y) ∨ q = (y, x) ∨ depth q.1 + depth q.2 + 2 ≤ depth x + depth y ∨ r = q ∨
      depth r.1 + depth r.2 + 1 ≤ depth x + depth y := by
  obtain ⟨hx2, hy2⟩ : 2 ≤ depth x ∧ 2 ≤ depth y := outside_depth_two hp
  obtain ⟨hq1, hq2⟩ := outside_depth_two hq
  have hx1 : 1 ≤ depth x := by omega
  have hy1 : 1 ≤ depth y := by omega
  obtain ⟨hA, hB⟩ := hpq
  change RMove R x y q.1 at hA
  change RMove R y x q.2 at hB
  by_cases hxy : x = y
  · subst hxy
    have e1 := hA.2.1 hx1 rfl
    have e2 := hB.2.1 hx1 rfl
    cases ht : R.tower
    · left
      simp only [ht, Bool.false_eq_true, ↓reduceIte] at e1 e2
      exact Prod.ext e1 e2
    · right; right; left
      simp only [ht, ↓reduceIte] at e1 e2
      rw [e1, e2]
      have := (down_spec x hx1).2
      omega
  by_cases ha : (triGraph a b).Adj x y
  · have e1 := hA.2.2.1 hx1 ha
    have e2 := hB.2.2.1 hy1 ha.symm
    cases hpr : R.pair with
    | none =>
      rw [hpr] at e1 e2
      change q.1 = x at e1
      change q.2 = y at e2
      exact Or.inl (Prod.ext e1 e2)
    | some k =>
      rw [hpr] at e1 e2
      change triAxial q.1 = triAxial x + triRot^[k.val] (triAxial y - triAxial x) at e1
      change triAxial q.2 = triAxial y + triRot^[k.val] (triAxial x - triAxial y) at e2
      by_cases hk : k = 0
      · subst hk
        right; left
        refine Prod.ext (triAxial_injective a b ?_) (triAxial_injective a b ?_)
        · rw [e1]; simp
        · rw [e2]; simp
      · obtain ⟨hgap, -⟩ := outside_sep k hk ha e1 e2
        have hD := (outside_sep k hk ha e1 e2).2
        have hne : q.1 ≠ q.2 := by
          intro h
          rw [h, sub_self] at hgap
          simp [hexNorm] at hgap
        have hna : ¬ (triGraph a b).Adj q.1 q.2 := by
          intro h
          have h' : hexNorm (triAxial q.2 - triAxial q.1) = 1 := h
          omega
        obtain ⟨hC, hE⟩ := hqr
        have f1 := hC.2.2.2 (by omega) hne hna
        have f2 := hE.2.2.2 (by omega) (Ne.symm hne) (fun h => hna h.symm)
        cases hl : R.lone
        · right; right; right; left
          simp only [hl, Bool.false_eq_true, ↓reduceIte] at f1 f2
          exact Prod.ext f1 f2
        · right; right; right; right
          simp only [hl, ↓reduceIte] at f1 f2
          rw [f1, f2]
          have := (down_spec q.1 (by omega)).2
          have := (down_spec q.2 (by omega)).2
          omega
  · have f1 := hA.2.2.2 hx1 hxy ha
    have f2 := hB.2.2.2 hy1 (Ne.symm hxy) (fun h => ha h.symm)
    cases hl : R.lone
    · left
      simp only [hl, Bool.false_eq_true, ↓reduceIte] at f1 f2
      exact Prod.ext f1 f2
    · right; right; left
      simp only [hl, ↓reduceIte] at f1 f2
      rw [f1, f2]
      have := (down_spec x hx1).2
      have := (down_spec y hy1).2
      omega

/-- **Descent**: a run that never meets `Inv` has a frozen or a swapping round.  Stated for
every bound `n` on the depth sum at a round `t` (strong induction on `n`, one step by
`outside_step_cases`): some round `T` has `s (T + 1) = s T` or `s (T + 1) = (s T).swap`. -/
theorem outside_reach (R : Rules) (s : ℕ → (Fin a × Fin b) × (Fin a × Fin b))
    (hs : ∀ t, AStep R (s t) (s (t + 1))) (hn : ∀ t, ¬ Inv (s t)) :
    ∀ n t, depth (s t).1 + depth (s t).2 ≤ n →
      ∃ T, s (T + 1) = s T ∨ s (T + 1) = (s T).swap := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht
    rcases outside_step_cases R (x := (s t).1) (y := (s t).2) (hs t) (hs (t + 1)) (hn t)
        (hn (t + 1)) with h | h | h | h | h
    · exact ⟨t, Or.inl h⟩
    · exact ⟨t, Or.inr h⟩
    · exact ih _ (by omega) (t + 1) le_rfl
    · exact ⟨t + 1, Or.inl h⟩
    · exact ih _ (by omega) (t + 1 + 1) le_rfl

/-- A frozen or swapping round outside `Inv` repeats forever. -/
theorem outside_stuck (R : Rules) (s : ℕ → (Fin a × Fin b) × (Fin a × Fin b))
    (hs : ∀ t, AStep R (s t) (s (t + 1))) (hn : ∀ t, ¬ Inv (s t)) (T : ℕ)
    (σ : (Fin a × Fin b) × (Fin a × Fin b) → (Fin a × Fin b) × (Fin a × Fin b))
    (hσ : σ = id ∨ σ = Prod.swap) (h0 : s (T + 1) = σ (s T)) :
    ∀ m, s (T + m + 1) = σ (s (T + m)) := by
  have hequi : ∀ p q, AStep R p q → AStep R (σ p) (σ q) := by
    rcases hσ with rfl | rfl
    · exact fun p q h => h
    · exact fun p q h => ⟨h.2, h.1⟩
  intro m
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    have d := outside_depth_two (hn (T + m + 1))
    have h1 := hequi _ _ (hs (T + m))
    rw [← ih] at h1
    have h2 : AStep R (s (T + m + 1)) (s (T + m + 1 + 1)) := hs (T + m + 1)
    rw [show T + (m + 1) = T + m + 1 by omega]
    exact outside_astep_det (by omega) (by omega) h2 h1

/-- **Outside the invariant**: a run of abstract rounds reaches `Inv`, or from some round on both
robots stay on two nodes `u`, `v`. -/
theorem outside_run (R : Rules) (s : ℕ → (Fin a × Fin b) × (Fin a × Fin b))
    (hs : ∀ t, AStep R (s t) (s (t + 1))) :
    (∃ t, Inv (s t)) ∨
      ∃ T, ∃ u v : Fin a × Fin b, ∀ t, T ≤ t →
        ((s t).1 = u ∨ (s t).1 = v) ∧ ((s t).2 = u ∨ (s t).2 = v) := by
  by_cases hI : ∃ t, Inv (s t)
  · exact Or.inl hI
  right
  have hn : ∀ t, ¬ Inv (s t) := not_exists.1 hI
  obtain ⟨T, hT⟩ := outside_reach R s hs hn _ 0 le_rfl
  obtain ⟨σ, hσ, h0⟩ : ∃ σ : (Fin a × Fin b) × (Fin a × Fin b) → (Fin a × Fin b) × (Fin a × Fin b),
      (σ = id ∨ σ = Prod.swap) ∧ s (T + 1) = σ (s T) := by
    rcases hT with h | h
    · exact ⟨id, Or.inl rfl, h⟩
    · exact ⟨Prod.swap, Or.inr rfl, h⟩
  have hstep := outside_stuck R s hs hn T σ hσ h0
  have hpos : ∀ m, s (T + m) = s T ∨ s (T + m) = (s T).swap := by
    intro m
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [show T + (m + 1) = T + m + 1 by omega, hstep m]
      rcases hσ with rfl | rfl <;> rcases ih with h | h <;> rw [h] <;> simp
  refine ⟨T, (s T).1, (s T).2, fun t ht => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  rcases hpos m with h | h <;> rw [h] <;> simp

end MobilityMatters.Survey.ExplorationLuminous.TriangularTwoOne
