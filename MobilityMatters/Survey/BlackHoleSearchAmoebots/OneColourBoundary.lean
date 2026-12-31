module
public import MobilityMatters.Survey.BlackHoleSearchAmoebots.OneColourAlone
@[expose] public section
/-!
# One colour and the proximity goal: no rule with at most one enabled particle is a solver

Hub task #7499 (continues #7492, `OneColourAlone.lean`). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with its
declared restrictions (three particles, no Δ start), rotations fixed for the run. Source: [DiLuna2026Proximity],
arXiv 2611.12170v1; pages are PDF pages. The source gives the particles a common chirality only (p. 3) and a fair
asynchronous scheduler (p. 4), so the adversary chooses the three rotations and the order of the looks and moves.

`OneEnabled rule` (`OneColourSchedules.lean`): in every region, for all rotations and in every configuration on three
different nodes with at most one expanded particle, at most one particle is about to move. The rules may use the compass, the
isolated particle may move, and nothing else is asked at the boundary.

| Source | Lean name | Status |
|---|---|---|
| Corollary 2, second half (p. 6): 3 particles, 1 colour, proximity goal; row `obligation_lb_DiLuna2026Proximity_proximity_1` | `cor2_three_one` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| Corollary 2, second half, **only for the rules with at most one enabled particle**, (1) and (2) of the task | `oneColourBoundary_fails` | PROVED: for every output rule some admitted instance is not solved for the proximity goal. Hypothesis: `OneEnabled rule`. The instance is not named: the proof uses that the rule solves all of them |
| not in the source: a solver enables two particles in some configuration | `oneColourBoundary_two_enabled` | PROVED. Hypothesis: `hsol`, the rule solves every admitted instance. No instance if Corollary 2 holds |
| not in the source, (3) of the task: a table with a boundary part that solves one world | - | NOT FORMALISED; not needed for (2), since no table survives |
| not in the source: rules that enable two or three particles in some configuration | - | NOT FORMALISED; open |
| not in the source: "at most one enabled particle" only in the configurations that are reached | - | NOT FORMALISED; another task (#7493) |

**No survey row is proved here.** Theorems about solvers have no instance if Corollary 2 holds:
`oneColourBoundary_two_enabled` and the lemmas with `hsol` or `Mvs`, which are used inside proofs by contradiction. By
`oneColourBoundary_fails` no rule satisfies `OneEnabled` together with `hsol`, so `enters`, `no_lanes`, `no_lane_table` and
`no_solver` have no instance at all. `oneColourBoundary_fails` does not have `hsol`; a rule that never moves satisfies its
hypothesis.

## The proof

By `oneColourAlone_left` a solver has one of the 8 mover choices `left8`. One argument is used for all of them.

1. **The table** (`ckl`, `ckl_sound`). A rule with a given mover choice is a table: shape and rotation of the mover give one of
   at most four moves. A tree of cases (`Tl`) refutes the table by a tree of `OneColourAlone.lean` (for example because its
   motion rises), or finds equal rotations `κ` for which the motion in the plane has three lanes (`Lanes`): in lane `s` the same
   shape comes back after `q s ≤ 12` moves, one node further in the direction `vd s`, and every motion gets into one of the
   lanes within `12` moves. The three directions differ by 120°. The 8 trees are checked by `decide +kernel`.
2. **The area** is the triangle `tA` with `60000001` nodes on each side, without a black hole. The start is a straight line at
   `(15000000, 15000000)`. A solver enters `(20000000, 20000000)` or `(25000000, 25000000)` (`enters`).
3. **Near a side** (`short_stay`). A group that is near one side and leaves it was near it for less than `106875` moves: two
   times at the same distance with the same shape would make the motion repeat along the side for ever.
4. **Back from the node that is entered** (`back`, `all_turn`). The lane in which it is reached does not belong to the start, so
   it comes from a side, where the group turned out of the lane before it, and so on. So the group turns at all three
   sides (`Turns`).
5. **On from the start** (`cross`, `closes`). A turn is the same everywhere along a side, away from the corners. So the group
   goes from lane to lane, and a lane at the distance `a` from the next side is followed by one at the distance `N - a - E s`,
   with `N = 60000000` and a constant `E s`. After six lanes the group is where it was. None of these lanes comes near the
   two nodes of step 2, which is a contradiction (`no_lanes`).

`OneEnabled` is used at the boundary too: the motion from a configuration is unique, and a particle that does not see both
fellows stays (`sees_both`), because the fellow that it does not see could be about to move.

## What the search says (a guide, not proved in Lean)

`ownscratch/lane5/t7499`.

* **12 mover choices with an isolated mover survive in the plane, not 13**: there are 15, and `021`, `201`, `221` have no table;
  their trees in `OneColourAlone.lean` use only leaves of the plane, so this half is proved there. The other 12 have tables
  by the enumeration of #7492.
* Every plane table of the 8 choices that does not rise has exactly three lanes for equal rotations, with periods 3, 4 or 5.
* Areas without a hole, one table for all areas: up to 10 nodes a table exists (for `121` no answer with 10); up to 12, 16 and
  19 nodes there was no answer in 15 to 40 seconds each. Triangles with a table of `020` fixed: a table exists for side 5, and
  there was no answer for sides 6 to 18. One side alone, or with a corner, gives no contradiction.
* No separate run with a hole was made. After a particle has died the other two do not see it and stay for ever, so the hole
  adds only the condition that a node is entered next to a fellow; the runs have this condition for every node.
* A pair does not walk along a side while the third particle is far away; the remark on this in `OneColourAlone.lean` is
  not right, by the stay rule above.

## What is left

Corollary 2 for three particles is left for the rules that enable at least two particles in some configuration. Import
closure: 62 files (the task allows 74).
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots
open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
namespace OneColourBoundary
open Fresh OneColourFixedOpp OneColourProximity OneColourSide OneColourSchedules OneColourPhased OneColourAlone
open OneColourFixed (Hex)

variable {rule : View 1 → Option (Fin 1) × Silbot.Action}

/-! ## Equal views, and the particle that does not see both fellows -/

section Views
variable {H H' : Node → Prop} [DecidablePred H] [DecidablePred H']

theorem bat_some {c : Cf} (hi : Function.Injective fun i => (c i).head) {x : Node} {j : Fin 3}
    (h : (c j).head = x) : (full (emb c)).at x = some j := by
  cases ha : (full (emb c)).at x with
  | none =>
    exfalso
    have := List.find?_eq_none.1 ha j (by fin_cases j <;> simp)
    exact this (by simp [full, emb, h])
  | some l =>
    have := List.find?_some ha
    have : (c l).head = x := by
      simp [full, emb] at this
      exact of_decide_eq_true this
    exact congrArg some (hi (this.trans h.symm))

theorem bcell_eq {c c' : Cf} (hi : Function.Injective fun i => (c i).head)
    (hi' : Function.Injective fun i => (c' i).head) {u u' x x' : Node} (o : LocalOrientation) (h0 : x = u ↔ x' = u')
    (h1 : ∀ j, x ≠ u → (c j).head = x → (c j).tail = none ∧ ∃ j', c' j' = ⟨x', none⟩)
    (h2 : ∀ j, x ≠ u → (c' j).head = x' → ∃ j', (c j').head = x) :
    pcell (emb c) u o x = pcell (emb c') u' o x' := by
  unfold pcell
  by_cases hx : x = u
  · rw [ite_eq_left hx, ite_eq_left (h0.1 hx)]
  · rw [ite_eq_right hx, ite_eq_right fun h => hx (h0.2 h)]
    by_cases he : ∃ j, (c j).head = x
    · obtain ⟨j, hj⟩ := he
      obtain ⟨t, j', hj'⟩ := h1 j hx hj
      rw [bat_some hi hj, bat_some hi' (show (c' j').head = x' by rw [hj'])]
      have e1 : ((full (emb c)).shape j).tail = none := t
      have e2 : ((full (emb c')).shape j').tail = none := by
        show (c' j').tail = none
        rw [hj']
      dsimp only
      rw [e1, e2]
    · rw [at_none fun j S hS e => he ⟨j, by cases hS; exact e⟩,
        at_none fun j S hS e => he (h2 j hx (by cases hS; exact e))]

theorem bview_eq {c c' : Cf} (hi : Function.Injective fun i => (c i).head)
    (hi' : Function.Injective fun i => (c' i).head) {i i' : Fin 3} (k : ZMod 6)
    (ht : (c i).tail = none) (ht' : (c' i').tail = none)
    (hH : ∀ y, Hex 2 y → (H ((c i).head + y) ↔ H' ((c' i').head + y)))
    (h1 : ∀ y, Hex 2 y → ∀ j, y ≠ 0 → (c j).head = (c i).head + y →
      (c j).tail = none ∧ ∃ j', c' j' = ⟨(c' i').head + y, none⟩)
    (h2 : ∀ y, Hex 2 y → ∀ j, y ≠ 0 → (c' j).head = (c' i').head + y → ∃ j', (c j').head = (c i).head + y) :
    rview H (emb c) i ⟨k, false⟩ = rview H' (emb c') i' ⟨k, false⟩ := by
  have key : ∀ y, Hex 2 y → rcell H (emb c) (c i).head ⟨k, false⟩ ((c i).head + y) =
      rcell H' (emb c') (c' i').head ⟨k, false⟩ ((c' i').head + y) := by
    intro y hy
    unfold rcell
    by_cases hx : H ((c i).head + y)
    · rw [ite_eq_right (not_not.2 hx), ite_eq_right (not_not.2 ((hH y hy).1 hx))]
      have e : ∀ v : Node, v + y ≠ v → y ≠ 0 := fun v h h0 => h (by rw [h0, add_zero])
      exact bcell_eq hi hi' _ (by simp) (fun j hn hj => h1 y hy j (e _ hn) hj) fun j hn hj => h2 y hy j (e _ hn) hj
    · rw [ite_eq_left hx, ite_eq_left fun h => hx ((hH y hy).2 h)]
  have e : ((full (emb c)).shape i).head = (c i).head := rfl
  have e' : ((full (emb c')).shape i').head = (c' i').head := rfl
  have t : ((full (emb c)).shape i).tail = none := ht
  have t' : ((full (emb c')).shape i').tail = none := ht'
  unfold rview
  simp only [e, e', t, t', add_assoc, Option.bind_none, View.mk.injEq, and_true]
  exact ⟨funext fun d => key _ (by have := hex_dir ((⟨k, false⟩ : LocalOrientation).toGlobal d); simp only [Hex] at *; omega),
    funext fun d => funext fun e => key _ (hex_plus (hex_dir _) (hex_dir _))⟩

theorem brd_eq {K : Fin 3 → ZMod 6} {u : Fin 3 → Node} {i : Fin 3} : rd rule K H u i =
    clip H (aim (u i) (K i) (rule (rview H (emb (con u)) i ⟨K i, false⟩)).2) := by
  unfold rd rdec; rw [ite_eq_left (show (con u i).tail = none from rfl)]; rfl

/-- **A particle that does not see both fellows stays, in every region and also at the boundary**: the fellow that it does not
see could be expanded, far away. -/
theorem sees_both (ho : OneEnabled rule) {K : Fin 3 → ZMod 6} {u : Fin 3 → Node} (hs : Safe H u) {i : Fin 3}
    (h : rd rule K H u i ≠ .stay) (j : Fin 3) : Hex 2 (u j - u i) := by
  by_contra hj
  have hij : i ≠ j := fun e => hj (by rw [e, sub_self]; decide)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ l, (u l).1 + 10 ≤ m := ⟨|(u 0).1| + |(u 1).1| + |(u 2).1| + 10, fun l => by
    have h0 := abs_nonneg (u 0).1
    have h1 := abs_nonneg (u 1).1
    have h2 := abs_nonneg (u 2).1
    have g0 := le_abs_self (u 0).1
    have g1 := le_abs_self (u 1).1
    have g2 := le_abs_self (u 2).1
    fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega⟩
  have d0 : dirVec 0 = ((1, 0) : Node) := by decide
  let P : Node → Prop := fun x => H x ∨ x = (m, 0) ∨ x = (m + 1, 0)
  let c : Cf := Function.update (con u) j ⟨(m, 0), some (m + 1, 0)⟩
  have cj : c j = ⟨(m, 0), some (m + 1, 0)⟩ := Function.update_self _ _ _
  have cl : ∀ l, l ≠ j → c l = ⟨u l, none⟩ := fun l hl => Function.update_of_ne hl _ _
  have ne : ∀ l, u l ≠ (m, 0) := fun l e => by have := hm l; rw [e] at this; simp only at this; omega
  have inj : Function.Injective fun l => (c l).head := by
    intro a b hab
    dsimp only at hab
    by_cases ha : a = j <;> by_cases hb : b = j
    · rw [ha, hb]
    · rw [ha, cj, cl b hb] at hab; exact absurd hab.symm (ne b)
    · rw [hb, cj, cl a ha] at hab; exact absurd hab (ne a)
    · rw [cl a ha, cl b hb] at hab; exact hs.1 hab
  have ci := cl i hij
  have hv : rview H (emb (con u)) i ⟨K i, false⟩ = rview P (emb c) i ⟨K i, false⟩ := by
    refine bview_eq (c := con u) hs.1 inj (K i) rfl (by rw [ci]) (fun y hy => ?_) (fun y hy l h0 hl => ⟨rfl, l, ?_⟩)
      fun y hy l h0 hl => ⟨l, ?_⟩
    · rw [ci]
      refine ⟨Or.inl, fun h => h.resolve_right ?_⟩
      have := hm i
      rintro (h | h) <;> have h := congrArg Prod.fst h <;> simp only [Prod.fst_add, Hex] at * <;> omega
    · have hl : u l = u i + y := hl
      have : l ≠ j := fun e => hj (by rw [← e, hl, add_sub_cancel_left]; exact hy)
      rw [cl l this, ci, hl]
    · have : l ≠ j := fun e => by
        rw [e, cj, ci] at hl
        have h := congrArg Prod.fst hl
        have := hm i
        simp only [Prod.fst_add, Hex] at *; omega
      rw [cl l this, ci] at hl; exact hl
  have pi : Pend rule K P c i := by
    refine Or.inr ?_
    rw [brd_eq, hv] at h
    unfold rdec
    rw [ite_eq_left (by rw [ci]), ci]
    revert h
    generalize (rule (rview P (emb c) i ⟨K i, false⟩)).2 = a
    cases a with
    | stay => exact id
    | expand d =>
      simp only [aim, clip]
      intro h
      split_ifs at h with hH
      · rw [ite_eq_left (show P _ from Or.inl hH)]; simp
      · exact absurd rfl h
  have pj : Pend rule K P c j := Or.inl (by rw [cj]; simp)
  refine hij (ho P K c inj (fun l => ?_) (fun l => ?_) (fun l w hw => ?_) (fun a b ha hb => ?_) i j pi pj)
  · by_cases hl : l = j
    · rw [hl, cj]; exact Or.inr (Or.inl rfl)
    · rw [cl l hl]; exact Or.inl (hs.2 l)
  · by_cases hl : l = j
    · rw [hl, cj]; intro w hw; cases hw
      exact ⟨0, by rw [d0]; simp⟩
    · rw [cl l hl]; intro w hw; cases hw
  · by_cases hl : l = j
    · rw [hl, cj] at hw; cases hw; exact Or.inr (Or.inr rfl)
    · rw [cl l hl] at hw; cases hw
  · have : ∀ a, (c a).tail ≠ none → a = j := fun a ha => by
      by_contra hl; exact ha (by rw [cl a hl])
    rw [this a ha, this b hb]

/-- **The next configuration depends on the region only within two hops of the particles.** All rotations are equal. -/
theorem bloc_go {κ : ZMod 6} {p : Fin 3 → Fin 3} (hp : p ∈ perms) {δ : Node} {u u' v : Fin 3 → Node}
    (hv : ∀ i, v i = u (p i) + δ) (hu : Function.Injective u)
    (hH : ∀ i y, Hex 2 y → (H (u i + y) ↔ H' (u i + y + δ))) (h : Go rule (fun _ => κ) H u u') :
    ∃ v', Go rule (fun _ => κ) H' v v' ∧ ∀ i, v' i = u' (p i) + δ := by
  obtain ⟨i0, w, h1, h2, rfl⟩ := h
  obtain ⟨i, rfl⟩ := perm_onto p hp i0
  have hvi : Function.Injective v := fun a b hab => by
    rw [hv, hv] at hab; exact perm_inj p hp _ _ (hu (add_right_cancel hab))
  have ex : rview H (emb (con u)) (p i) ⟨κ, false⟩ = rview H' (emb (con v)) i ⟨κ, false⟩ := by
    refine bview_eq (c := con u) (c' := con v) hu hvi κ rfl rfl (fun y hy => ?_) (fun y hy l h0 hl => ⟨rfl, ?_⟩)
      fun y hy l h0 hl => ⟨p l, ?_⟩
    · show H (u (p i) + y) ↔ H' (v i + y)
      rw [hH _ y hy, hv, add_right_comm]
    · obtain ⟨l', rfl⟩ := perm_onto p hp l
      have hl : u (p l') = u (p i) + y := hl
      refine ⟨l', ?_⟩
      show (⟨v l', none⟩ : Silbot.Shape) = ⟨v i + y, none⟩
      rw [hv, hl, hv, add_right_comm]
    · have hl : v l = v i + y := hl
      rw [hv, hv, add_right_comm] at hl
      exact add_right_cancel hl
  rw [brd_eq, ex] at h1
  refine ⟨Function.update v i (w + δ), ⟨i, w + δ, ?_, fun l hl => ?_, rfl⟩, fun l => ?_⟩
  · rw [brd_eq]
    revert h1
    generalize (rule (rview H' (emb (con v)) i ⟨κ, false⟩)).2 = a
    cases a with
    | stay => intro h; cases h
    | expand d =>
      simp only [aim, clip]
      intro h
      split_ifs at h with hx
      cases h
      have hd := hex_dir ((⟨κ, false⟩ : LocalOrientation).toGlobal d)
      have := (hH (p i) _ (by simp only [Hex] at *; omega)).1 hx
      rw [hv, add_right_comm, ite_eq_left this]
  · rw [hv] at hl; exact h2 _ (add_right_cancel hl)
  · by_cases hl : l = i
    · subst hl; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hl, Function.update_of_ne fun e => hl (perm_inj p hp _ _ e), hv]

theorem bloc (ho : OneEnabled rule) {κ : ZMod 6} {p : Fin 3 → Fin 3} (hp : p ∈ perms) {δ : Node} {u v : Fin 3 → Node}
    (hv : ∀ i, v i = u (p i) + δ) (hu : Safe H u) (hw : Safe H' v)
    (hH : ∀ i y, Hex 2 y → (H (u i + y) ↔ H' (u i + y + δ))) (i : Fin 3) :
    nxt rule (fun _ => κ) H' v i = nxt rule (fun _ => κ) H u (p i) + δ := by
  rcases nxt_cases (rule := rule) (K := fun _ => κ) (H := H) u with g | ⟨g, e⟩
  · obtain ⟨v', g1, g2⟩ := bloc_go hp hv hu.1 hH g
    rw [nxt_go ho hw g1, g2]
  · rw [e]
    rcases nxt_cases (rule := rule) (K := fun _ => κ) (H := H') v with g' | ⟨-, e'⟩
    · exfalso
      obtain ⟨q, hq, hpq⟩ := perm_inv p hp
      obtain ⟨u', g1, -⟩ := bloc_go (H := H') (H' := H) (v := u) (δ := -δ) hq (fun i => by rw [hv, hpq]; abel) hw.1
        (fun i y hy => by rw [hv, show u (p i) + δ + y = u (p i) + y + δ by abel, ← hH _ y hy]; abel_nf) g'
      exact g ⟨u', g1⟩
    · rw [e', hv]

theorem bsq_add {K : Fin 3 → ZMod 6} (u : Fin 3 → Node) (m : ℕ) : ∀ n, sq' rule K H u (m + n) =
    sq' rule K H (sq' rule K H u m) n
  | 0 => rfl
  | n + 1 => by rw [← add_assoc]; exact congrArg _ (bsq_add u m n)

theorem bloc_it (ho : OneEnabled rule) {κ : ZMod 6} {p : Fin 3 → Fin 3} (hp : p ∈ perms) {δ : Node} {u v : Fin 3 → Node}
    (hv : ∀ i, v i = u (p i) + δ) (hu : Safe H u) (hw : Safe H' v) : ∀ (n : ℕ),
    (∀ m < n, ∀ i y, Hex 2 y → (H (sq' rule (fun _ => κ) H u m i + y) ↔ H' (sq' rule (fun _ => κ) H u m i + y + δ))) →
    ∀ i, sq' rule (fun _ => κ) H' v n i = sq' rule (fun _ => κ) H u n (p i) + δ
  | 0, _ => hv
  | n + 1, h => bloc ho hp (bloc_it ho hp hv hu hw n fun m hm => h m (by omega)) (sq_safe hu n) (sq_safe hw n) (h n (by omega))

/-- One particle moves, by one node. -/
theorem bstep {K : Fin 3 → ZMod 6} (u : Fin 3 → Node) (i : Fin 3) : Hex 1 (nxt rule K H u i - u i) := by
  rcases nxt_cases (rule := rule) (K := K) (H := H) u with ⟨l, w, h1, -, h3⟩ | ⟨-, e⟩
  · rw [h3]
    by_cases hl : i = l
    · subst hl; rw [Function.update_self]
      obtain ⟨-, d, rfl⟩ := rd_spec h1
      rw [add_sub_cancel_left]; exact hex_dir d
    · rw [Function.update_of_ne hl, sub_self]; decide
  · rw [e, sub_self]; decide

theorem bsteps {K : Fin 3 → ZMod 6} (u : Fin 3 → Node) (i : Fin 3) (m : ℕ) : ∀ n : ℕ,
    Hex n (sq' rule K H u (m + n) i - sq' rule K H u m i)
  | 0 => by rw [add_zero, sub_self]; decide
  | n + 1 => by
    have h1 := bsteps (K := K) u i m n
    have h2 : Hex 1 (sq' rule K H u (m + n + 1) i - sq' rule K H u (m + n) i) := bstep _ i
    rw [← add_assoc, Nat.cast_add, Nat.cast_one]
    simp only [Hex, Prod.fst_sub, Prod.snd_sub] at *; omega

/-- **Two particles that do not see each other stay for ever**, and the third one stays near them. -/
theorem bapart (ho : OneEnabled rule) {K : Fin 3 → ZMod 6} {u : Fin 3 → Node} (hs : Safe H u) {i j : Fin 3}
    (hf : ¬ Hex 2 (u j - u i)) (n : ℕ) : sq' rule K H u n i = u i ∧ sq' rule K H u n j = u j ∧
      ∀ l, l ≠ i → l ≠ j → sq' rule K H u n l = u l ∨ Hex 3 (sq' rule K H u n l - u i) := by
  induction n with
  | zero => exact ⟨rfl, rfl, fun _ _ _ => Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    rcases nxt_cases (rule := rule) (K := K) (H := H) (sq' rule K H u n) with ⟨m, w, h1, h2, h3⟩ | ⟨-, e⟩
    · have hsee := sees_both ho (sq_safe hs n) (i := m) (K := K) (by rw [h1]; simp)
      have mi : m ≠ i := fun e => hf (by have := hsee j; rwa [e, i1, i2] at this)
      have mj : m ≠ j := fun e => hf (by
        have := hsee i; rw [e, i1, i2] at this; simp only [Hex, Prod.fst_sub, Prod.snd_sub] at *; omega)
      show nxt rule K H (sq' rule K H u n) i = _ ∧ nxt rule K H (sq' rule K H u n) j = _ ∧
        ∀ l, l ≠ i → l ≠ j → nxt rule K H (sq' rule K H u n) l = _ ∨ Hex 3 (nxt rule K H (sq' rule K H u n) l - _)
      rw [h3]
      refine ⟨by rw [Function.update_of_ne mi.symm, i1], by rw [Function.update_of_ne mj.symm, i2], fun l li lj => ?_⟩
      by_cases hl : l = m
      · subst hl; right
        rw [Function.update_self]
        obtain ⟨-, d, rfl⟩ := rd_spec h1
        have a := hsee i
        rw [i1] at a
        have b := hex_dir d
        simp only [Hex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega
      · rw [Function.update_of_ne hl]; exact i3 l li lj
    · show nxt rule K H (sq' rule K H u n) i = _ ∧ nxt rule K H (sq' rule K H u n) j = _ ∧
        ∀ l, l ≠ i → l ≠ j → nxt rule K H (sq' rule K H u n) l = _ ∨ Hex 3 (nxt rule K H (sq' rule K H u n) l - _)
      rw [e]; exact ⟨i1, i2, i3⟩

/-- A group at rest stays at rest. -/
theorem brest {K : Fin 3 → ZMod 6} {u : Fin 3 → Node} (h : nxt rule K H u = u) : ∀ n, sq' rule K H u n = u
  | 0 => rfl
  | n + 1 => by show nxt rule K H (sq' rule K H u n) = u; rw [brest h n, h]

end Views

/-! ## The triangle -/

/-- The distances of a node from the three sides of the triangle; their sum is `60000000`. -/
def al : Fin 3 → Node → ℤ
  | 0, x => x.1
  | 1, x => x.2
  | 2, x => 60000000 - x.1 - x.2

/-- The linear part of `al`. -/
def dl : Fin 3 → Node → ℤ
  | 0, x => x.1
  | 1, x => x.2
  | 2, x => -x.1 - x.2

/-- The three directions of the lanes: `vd s` leads to the side `s`, away from the side `s + 2`, and parallel to `s + 1`. -/
def vd : Fin 3 → Node
  | 0 => (-1, 0)
  | 1 => (1, -1)
  | 2 => (0, 1)

/-- The triangle with `60000001` nodes on each side. -/
def tA : Area := ⟨0, 60000000, 0, 60000000, 0, 60000000⟩

theorem tg_iff {x : Node} : tA.Has x ↔ ∀ s, 0 ≤ al s x := by
  constructor
  · intro h s
    simp only [Area.Has, tA] at h
    fin_cases s <;> simp only [al] <;> omega
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [al] at h0 h1 h2
    simp only [Area.Has, tA]; omega

theorem al_add (s : Fin 3) (x y : Node) : al s (x + y) = al s x + dl s y := by
  fin_cases s <;> (simp only [al, dl, Prod.fst_add, Prod.snd_add]; try ring)

theorem dl_add (s : Fin 3) (x y : Node) : dl s (x + y) = dl s x + dl s y := by
  fin_cases s <;> (simp only [dl, Prod.fst_add, Prod.snd_add]; try ring)

theorem al_sub (s : Fin 3) (x y : Node) : dl s (x - y) = al s x - al s y := by
  fin_cases s <;> (simp only [al, dl, Prod.fst_sub, Prod.snd_sub]; try ring)

theorem al_sum (s : Fin 3) (x : Node) : al s x + al (s + 1) x + al (s + 2) x = 60000000 := by
  fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd, zero_add, al] <;> ring

theorem dl_vd : ∀ s, dl s (vd s) = -1 ∧ dl (s + 1) (vd s) = 0 ∧ dl (s + 2) (vd s) = 1 := by decide

theorem dl_hex {n : ℤ} {y : Node} (h : Hex n y) (s : Fin 3) : -n ≤ dl s y ∧ dl s y ≤ n := by
  simp only [Hex] at h
  fin_cases s <;> simp only [dl] <;> omega

theorem al_hex {n : ℤ} {x y : Node} (h : Hex n (x - y)) (s : Fin 3) : al s y - n ≤ al s x ∧ al s x ≤ al s y + n := by
  have := dl_hex h s
  rw [al_sub] at this; omega

theorem al_ext {s : Fin 3} {x y : Node} (h : al s x = al s y) (h' : al (s + 1) x = al (s + 1) y) : x = y := by
  refine Prod.ext ?_ ?_ <;> fin_cases s <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd, zero_add, al] at h h' <;> omega

theorem al_ex (s : Fin 3) (a b : ℤ) : ∃ x : Node, al s x = a ∧ al (s + 1) x = b := by
  fin_cases s
  · exact ⟨(a, b), rfl, rfl⟩
  · exact ⟨(60000000 - a - b, a), rfl, by show 60000000 - (60000000 - a - b) - a = b; ring⟩
  · exact ⟨(b, 60000000 - a - b), by show 60000000 - b - (60000000 - a - b) = a; ring, rfl⟩

theorem three : ∀ s r : Fin 3, r = s ∨ r = s + 1 ∨ r = s + 2 := by decide
theorem f3 : ∀ s : Fin 3, s + 1 + 1 = s + 2 ∧ s + 1 + 2 = s ∧ s + 2 + 1 = s ∧ s + 2 + 2 = s + 1 := by decide

/-- All pairs are within two hops. -/
def Cl (u : Fin 3 → Node) : Prop := ∀ i j, Hex 2 (u i - u j)

/-- Particle `0` has distance at least `4` from the three sides. -/
def Dp (u : Fin 3 → Node) : Prop := ∀ s, 4 ≤ al s (u 0)

theorem al_two {u : Fin 3 → Node} (h : Cl u) (i : Fin 3) {y : Node} (hy : Hex 2 y) (s : Fin 3) :
    al s (u 0) - 4 ≤ al s (u i + y) ∧ al s (u i + y) ≤ al s (u 0) + 4 := by
  have h1 := al_hex (h i 0) s
  have h2 := dl_hex hy s
  rw [al_add]; omega

theorem Dp.has {u : Fin 3 → Node} (hd : Dp u) (h : Cl u) (i : Fin 3) {y : Node} (hy : Hex 2 y) : tA.Has (u i + y) :=
  tg_iff.2 fun s => by have := al_two h i hy s; have := hd s; omega

/-- Away from the two other sides a translation along the side `s` does not change what the group sees. -/
theorem slide {u : Fin 3 → Node} (h : Cl u) {s : Fin 3} {δ : Node} (h0 : dl s δ = 0) (a1 : 4 ≤ al (s + 1) (u 0))
    (a2 : 4 ≤ al (s + 2) (u 0)) (b1 : 4 ≤ al (s + 1) (u 0 + δ)) (b2 : 4 ≤ al (s + 2) (u 0 + δ)) (i : Fin 3) (y : Node)
    (hy : Hex 2 y) : tA.Has (u i + y) ↔ tA.Has (u i + y + δ) := by
  have k := al_two h i hy
  have k0 := al_add s (u i + y) δ
  have k1 := al_add (s + 1) (u i + y) δ
  have k2 := al_add (s + 2) (u i + y) δ
  rw [al_add] at b1 b2
  have e1 := k (s + 1)
  have e2 := k (s + 2)
  rw [tg_iff, tg_iff]
  constructor <;> intro hh r <;> have h1 := hh s <;> rcases three s r with rfl | rfl | rfl <;> omega

/-! ### First and last times -/

theorem last_of {P : ℕ → Prop} {n : ℕ} (h : ∃ m ≤ n, P m) : ∃ m ≤ n, P m ∧ ∀ k, m < k → k ≤ n → ¬ P k := by
  classical
  obtain ⟨m, hm, hp⟩ := h
  exact ⟨Nat.findGreatest P n, Nat.findGreatest_le n, Nat.findGreatest_spec hm hp, fun k h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2⟩

theorem first_of {P : ℕ → Prop} {a b : ℕ} (hab : a ≤ b) (h : P b) : ∃ m, a ≤ m ∧ m ≤ b ∧ P m ∧ ∀ k, a ≤ k → k < m → ¬ P k := by
  classical
  have hx : ∃ m, a ≤ m ∧ P m := ⟨b, hab, h⟩
  exact ⟨Nat.find hx, (Nat.find_spec hx).1, Nat.find_min' hx ⟨hab, h⟩, (Nat.find_spec hx).2, fun k h1 h2 h3 =>
    Nat.find_min hx h2 ⟨h1, h3⟩⟩

/-! ## The three lanes -/

/-- The configuration `u` is the shape `b`, moved by `p`, with the particles in some order. -/
def At (b : Fin 3 → Node) (p : Node) (u : Fin 3 → Node) : Prop := ∃ π ∈ perms, ∀ j, u j = b (π j) + p

/-- **The motion in the plane has three lanes**: for the equal rotations `κ` a group with the shape `bs s` is again in this
shape after `q s` moves, one node further in direction `vd s`; and a group that moves on through calm configurations gets
into one of these shapes within `12` moves. -/
structure Lanes (rule : View 1 → Option (Fin 1) × Silbot.Action) (κ : ZMod 6) (bs : Fin 3 → Fin 3 → Node) (q : Fin 3 → ℕ) :
    Prop where
  near : ∀ s i, Hex 2 (bs s i)
  inj : ∀ s, Function.Injective (bs s)
  pos : ∀ s, 0 < q s
  le : ∀ s, q s ≤ 12
  cyc : ∀ s, At (bs s) (vd s) (sq' rule (fun _ => κ) Un (bs s) (q s))
  hit : ∀ w : ℕ → Fin 3 → Node, (∀ i < 12, Go rule (fun _ => κ) Un (w i) (w (i + 1))) →
    (∀ i ≤ 12, Function.Injective (w i) ∧ Calm (w i)) → ∃ i ≤ 12, ∃ s p, At (bs s) p (w i)

theorem At.inj {b u : Fin 3 → Node} {p : Node} (h : At b p u) (hb : Function.Injective b) : Function.Injective u := by
  obtain ⟨π, hπ, h⟩ := h
  exact fun i j hij => perm_inj π hπ _ _ (hb (add_right_cancel (by rwa [h, h] at hij)))

theorem At.hex {b u : Fin 3 → Node} {p : Node} (h : At b p u) (hb : ∀ i, Hex 2 (b i)) (i : Fin 3) : Hex 2 (u i - p) := by
  obtain ⟨π, hπ, h⟩ := h
  rw [h, add_sub_cancel_right]; exact hb _

section Lane
variable {κ : ZMod 6} {bs : Fin 3 → Fin 3 → Node} {q : Fin 3 → ℕ}

/-- The motion in the triangle. -/
noncomputable abbrev Sq (rule : View 1 → Option (Fin 1) × Silbot.Action) (κ : ZMod 6) (u : Fin 3 → Node) (n : ℕ) :
    Fin 3 → Node := sq' rule (fun _ => κ) tA.Has u n

theorem sq_split (u : Fin 3 → Node) (m n : ℕ) : Sq rule κ u (m + n) = Sq rule κ (Sq rule κ u m) n := bsq_add u m n

/-- Away from the boundary the motion is that in the plane. -/
theorem follow (ho : OneEnabled rule) {π : Fin 3 → Fin 3} (hπ : π ∈ perms) {δ : Node} {u v : Fin 3 → Node}
    (hv : ∀ i, v i = u (π i) + δ) (hu : Function.Injective u) (hs : Safe tA.Has v) : ∀ n : ℕ,
    (∀ m < n, ∀ i y, Hex 2 y → tA.Has (Sq rule κ v m i + y)) →
    ∀ i, Sq rule κ v n i = sq' rule (fun _ => κ) Un u n (π i) + δ
  | 0, _ => hv
  | n + 1, h => by
    have ih := follow ho hπ hv hu hs n fun m hm => h m (by omega)
    refine bloc ho hπ ih (sq_safe ⟨hu, fun _ => trivial⟩ n) (sq_safe hs n) fun i y hy => ⟨fun _ => ?_, fun _ => trivial⟩
    obtain ⟨l, rfl⟩ := perm_onto π hπ i
    rw [add_right_comm, ← ih]; exact h n (by omega) l y hy

theorem At.cyc (L : Lanes rule κ bs q) (ho : OneEnabled rule) {s : Fin 3} {p : Node} {v : Fin 3 → Node}
    (h : At (bs s) p v) (hs : Safe tA.Has v) (hd : ∀ m < q s, ∀ i y, Hex 2 y → tA.Has (Sq rule κ v m i + y)) :
    At (bs s) (vd s + p) (Sq rule κ v (q s)) := by
  obtain ⟨π, hπ, h⟩ := h
  obtain ⟨π', hπ', h'⟩ := L.cyc s
  exact ⟨_, perm_comp π' hπ' π hπ, fun j => by rw [follow ho hπ h (L.inj s) hs _ hd, h', add_assoc]⟩

/-- After `t` periods the group is `t` nodes further. -/
theorem At.lane (L : Lanes rule κ bs q) (ho : OneEnabled rule) {s : Fin 3} {p : Node} {v : Fin 3 → Node}
    (h : At (bs s) p v) (hs : Safe tA.Has v) : ∀ t : ℕ,
    (∀ m < q s * t, ∀ i y, Hex 2 y → tA.Has (Sq rule κ v m i + y)) → ∃ p', At (bs s) p' (Sq rule κ v (q s * t)) ∧
      al s p' = al s p - t ∧ al (s + 1) p' = al (s + 1) p ∧ al (s + 2) p' = al (s + 2) p + t
  | 0, _ => ⟨p, h, by simp, rfl, by simp⟩
  | t + 1, hd => by
    obtain ⟨p', h1, h2, h3, h4⟩ := At.lane L ho h hs t fun m hm => hd m (by rw [Nat.mul_succ]; omega)
    have h5 := h1.cyc L ho (sq_safe hs _) fun m hm i y hy => by
      rw [← sq_split]; exact hd _ (by rw [Nat.mul_succ]; omega) i y hy
    obtain ⟨d1, d2, d3⟩ := dl_vd s
    refine ⟨vd s + p', by rw [Nat.mul_succ, sq_split]; exact h5, ?_, ?_, ?_⟩ <;>
      rw [add_comm (vd s) p', al_add] <;> push_cast <;> omega

/-- From `x` to `y` one goes `t` nodes in direction `vd s`, with an error of at most `c`. -/
def Nr (s : Fin 3) (t c : ℤ) (x y : Node) : Prop :=
  (al s x - t - c ≤ al s y ∧ al s y ≤ al s x - t + c) ∧ (al (s + 1) x - c ≤ al (s + 1) y ∧ al (s + 1) y ≤ al (s + 1) x + c) ∧
    al (s + 2) x + t - c ≤ al (s + 2) y ∧ al (s + 2) y ≤ al (s + 2) x + t + c

/-- **Away from the boundary the group walks in a lane.** -/
theorem line (L : Lanes rule κ bs q) (ho : OneEnabled rule) {u : Fin 3 → Node} (hs : Safe tA.Has u) {m e : ℕ} (hme : m ≤ e)
    (go : ∀ n, m ≤ n → n < e → Go rule (fun _ => κ) tA.Has (Sq rule κ u n) (Sq rule κ u (n + 1)))
    (cl : ∀ n, m ≤ n → n ≤ e → Cl (Sq rule κ u n)) (dp : ∀ n, m ≤ n → n ≤ e → Dp (Sq rule κ u n))
    (cm : ∀ n, m ≤ n → n ≤ e → Calm (Sq rule κ u n)) :
    ∃ s, ∃ τ : ℕ → ℕ, Monotone τ ∧ (∀ n, m ≤ n → n ≤ e → Nr s (τ n) 40 (Sq rule κ u m 0) (Sq rule κ u n 0)) ∧
      (m + 12 ≤ e → ∃ i ≤ 12, ∃ p, At (bs s) p (Sq rule κ u (m + i))) := by
  have near : ∀ n k : ℕ, k ≤ 12 → ∀ r, al r (Sq rule κ u n 0) - 12 ≤ al r (Sq rule κ u (n + k) 0) ∧
      al r (Sq rule κ u (n + k) 0) ≤ al r (Sq rule κ u n 0) + 12 := fun n k hk r => by
    have := al_hex (bsteps (rule := rule) (K := fun _ => κ) (H := tA.Has) u 0 n k) r
    unfold Sq; omega
  by_cases h12 : m + 12 ≤ e
  · obtain ⟨i, hi, s, p, hp⟩ := L.hit (fun i => Sq rule κ u (m + i)) (fun i hi => by
        obtain ⟨v', g1, g2⟩ := bloc_go (H' := Un) (p := ![0, 1, 2]) (δ := 0) (v := Sq rule κ u (m + i)) (by decide)
          (fun i => by rw [add_zero]; congr 1; fin_cases i <;> rfl) (sq_safe hs _).1
          (fun j y hy => ⟨fun _ => trivial, fun _ => (dp _ (by omega) (by omega)).has (cl _ (by omega) (by omega)) j hy⟩)
          (go (m + i) (by omega) (by omega))
        have : v' = Sq rule κ u (m + i + 1) := funext fun i => by rw [g2, add_zero]; congr 1; fin_cases i <;> rfl
        rw [this] at g1; exact g1) fun i hi => ⟨(sq_safe hs _).1, cm _ (by omega) (by omega)⟩
    refine ⟨s, fun n => (n - (m + i)) / q s, fun a b hab => Nat.div_le_div_right (by omega), fun n h1 h2 => ?_,
      fun _ => ⟨i, hi, p, hp⟩⟩
    by_cases hn : n < m + i
    · obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
      have e0 : (m + k - (m + i)) / q s = 0 := by rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_div]
      have k0 := near m k (by omega) s
      have k1 := near m k (by omega) (s + 1)
      have k2 := near m k (by omega) (s + 2)
      simp only [e0, Nr]; push_cast; omega
    · have hdm := Nat.div_add_mod (n - (m + i)) (q s)
      have hlt := Nat.mod_lt (n - (m + i)) (L.pos s)
      have hq := L.le s
      dsimp only
      generalize (n - (m + i)) / q s = t at *
      generalize (n - (m + i)) % q s = f at *
      obtain ⟨p', a1, a2, a3, a4⟩ := hp.lane L ho (sq_safe hs _) t fun l hl j y hy => by
        have := (dp (m + i + l) (by omega) (by omega)).has (cl _ (by omega) (by omega)) j hy
        rwa [sq_split] at this
      have a1 : At (bs s) p' (Sq rule κ u (m + i + q s * t)) := by rwa [sq_split]
      have hn' : n = m + i + q s * t + f := by omega
      have b0 := near m i hi
      have b1 := near (m + i + q s * t) f (by omega)
      rw [← hn'] at b1
      have b2 := al_hex (hp.hex (L.near s) 0)
      have b3 := al_hex (a1.hex (L.near s) 0)
      have c0 := b0 s; have c1 := b0 (s + 1); have c2 := b0 (s + 2)
      have d0 := b1 s; have d1 := b1 (s + 1); have d2 := b1 (s + 2)
      have e0 := b2 s; have e1 := b2 (s + 1); have e2 := b2 (s + 2)
      have g0 := b3 s; have g1 := b3 (s + 1); have g2 := b3 (s + 2)
      unfold Nr; omega
  · refine ⟨0, fun _ => 0, fun _ _ _ => le_rfl, fun n h1 h2 => ?_, fun h => absurd h h12⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
    have k0 := near m k (by omega) 0
    have k1 := near m k (by omega) (0 + 1)
    have k2 := near m k (by omega) (0 + 2)
    have z : (((fun _ => 0 : ℕ → ℕ) (m + k) : ℕ) : ℤ) = 0 := rfl
    unfold Nr
    rw [z]; omega

/-- **A group that is near one side and goes away from it was near it only for a short time.** Otherwise it would come back to
the same configuration, moved along the side, and so repeat its motion for ever. -/
theorem short_stay (ho : OneEnabled rule) {u : Fin 3 → Node} (hs : Safe tA.Has u) {s : Fin 3} {a b : ℕ}
    (cl : ∀ n, a ≤ n → n ≤ b → Cl (Sq rule κ u n)) (low : ∀ n, a ≤ n → n ≤ b → al s (Sq rule κ u n 0) < 170)
    (g1 : ∀ n, a ≤ n → n ≤ b → 4 ≤ al (s + 1) (Sq rule κ u n 0)) (g2 : ∀ n, a ≤ n → n ≤ b → 4 ≤ al (s + 2) (Sq rule κ u n 0))
    (hend : 170 ≤ al s (Sq rule κ u (b + 1) 0)) : b < a + 106875 := by
  by_contra hlong
  have fin : ∀ x y, a ≤ x → x < y → y ≤ b → al s (Sq rule κ u x 0) = al s (Sq rule κ u y 0) →
      Sq rule κ u x 1 - Sq rule κ u x 0 = Sq rule κ u y 1 - Sq rule κ u y 0 →
      Sq rule κ u x 2 - Sq rule κ u x 0 = Sq rule κ u y 2 - Sq rule κ u y 0 → False := by
    intro x y hx hxy hy e0 e1 e2
    have key : ∀ k, y + k ≤ b + 1 → ∀ i, Sq rule κ u (y + k) i = Sq rule κ u (x + k) (![0, 1, 2] i) +
        (Sq rule κ u y 0 - Sq rule κ u x 0) := by
      intro k
      induction k with
      | zero =>
        intro _ i
        fin_cases i
        · show Sq rule κ u y 0 = Sq rule κ u x 0 + _; abel
        · show Sq rule κ u y 1 = Sq rule κ u x 1 + _
          rw [eq_add_of_sub_eq e1.symm]; abel
        · show Sq rule κ u y 2 = Sq rule κ u x 2 + _
          rw [eq_add_of_sub_eq e2.symm]; abel
      | succ k ih =>
        intro hk
        have ih := ih (by omega)
        have h0 := ih 0
        have h0 : Sq rule κ u (x + k) 0 + (Sq rule κ u y 0 - Sq rule κ u x 0) = Sq rule κ u (y + k) 0 := h0.symm
        refine bloc ho (by decide) ih (sq_safe hs _) (sq_safe hs _) ?_
        refine slide (cl (x + k) (by omega) (by omega)) (s := s) (by rw [al_sub]; omega) (g1 (x + k) (by omega) (by omega))
          (g2 (x + k) (by omega) (by omega)) ?_ ?_ <;> rw [h0]
        · exact g1 (y + k) (by omega) (by omega)
        · exact g2 (y + k) (by omega) (by omega)
    have h1 : Sq rule κ u (y + (b + 1 - y)) 0 = Sq rule κ u (x + (b + 1 - y)) 0 + _ := key (b + 1 - y) (by omega) 0
    have h2 := congrArg (al s) h1
    rw [al_add, al_sub, show y + (b + 1 - y) = b + 1 by omega] at h2
    have := low (x + (b + 1 - y)) (by omega) (by omega)
    omega
  let I : Finset ℤ := Finset.Icc (-2) 2
  let f : ℕ → ℤ × Node × Node := fun n => (al s (Sq rule κ u n 0), Sq rule κ u n 1 - Sq rule κ u n 0,
    Sq rule κ u n 2 - Sq rule κ u n 0)
  have mem : ∀ v : Node, Hex 2 v → v ∈ I ×ˢ I := fun v h => by
    simp only [Hex] at h
    exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 h.1, Finset.mem_Icc.2 h.2.1⟩
  have hI : I.card = 5 := by simp only [I, Int.card_Icc]; rfl
  obtain ⟨J, hJ, hJ'⟩ : ∃ J : Finset ℤ, J.card = 170 ∧ ∀ z : ℤ, 0 ≤ z → z ≤ 169 → z ∈ J :=
    ⟨Finset.Icc 0 169, by rw [Int.card_Icc]; rfl, fun z h h' => Finset.mem_Icc.2 ⟨h, h'⟩⟩
  have hcard : (J ×ˢ (I ×ˢ I) ×ˢ (I ×ˢ I)).card < (Finset.Icc a b).card := by
    rw [Finset.card_product, Finset.card_product, Finset.card_product, hI, hJ, Nat.card_Icc]; omega
  obtain ⟨x, hx, y, hy, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := f) fun n hn => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
    have h0 := tg_iff.1 ((sq_safe (rule := rule) (K := fun _ => κ) hs n).2 0) s
    have h3 := low n h1 h2
    exact Finset.mem_product.2 ⟨hJ' _ h0 (by show al s (Sq rule κ u n 0) ≤ _; omega),
      Finset.mem_product.2 ⟨mem _ (cl n h1 h2 1 0), mem _ (cl n h1 h2 2 0)⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hx
  obtain ⟨h3, h4⟩ := Finset.mem_Icc.1 hy
  have e0 := congrArg Prod.fst he
  have e1 := congrArg (fun z => z.2.1) he
  have e2 := congrArg (fun z => z.2.2) he
  rcases lt_or_gt_of_ne hne with h | h
  · exact fin x y h1 h h4 e0 e1 e2
  · exact fin y x h3 h h2 e0.symm e1.symm e2.symm

/-! ## The way back from a node that is entered -/

/-- A run in the triangle until time `e`: the group moves, all pairs see each other, away from the boundary it is calm, and
the start is far from the sides. -/
structure Run (rule : View 1 → Option (Fin 1) × Silbot.Action) (κ : ZMod 6) (u : Fin 3 → Node) (e : ℕ) : Prop where
  safe : Safe tA.Has u
  far : ∀ s, 10000000 ≤ al s (u 0)
  go : ∀ n < e, Go rule (fun _ => κ) tA.Has (Sq rule κ u n) (Sq rule κ u (n + 1))
  cl : ∀ n ≤ e, Cl (Sq rule κ u n)
  cm : ∀ n ≤ e, Dp (Sq rule κ u n) → Calm (Sq rule κ u n)

/-- **The group turns at the side `s`**: it comes in the lane to `s`, and after at most `107000` moves it is in the lane that
leads away from `s`. -/
def Turns (rule : View 1 → Option (Fin 1) × Silbot.Action) (κ : ZMod 6) (bs : Fin 3 → Fin 3 → Node) (s : Fin 3) : Prop :=
  ∃ (k : ℕ) (p p' : Node), 0 < k ∧ k ≤ 107000 ∧ At (bs (s + 1)) p' (Sq rule κ (fun i => bs s i + p) k) ∧
    (100 ≤ al s p ∧ al s p ≤ 250) ∧ (100 ≤ al s p' ∧ al s p' ≤ 250) ∧ 110000 ≤ al (s + 1) p ∧ 110000 ≤ al (s + 2) p

theorem at_comp {b u v : Fin 3 → Node} {p : Node} (h : At b p u) (h' : ∃ π ∈ perms, ∀ j, v j = u (π j)) : At b p v := by
  obtain ⟨π, hπ, h⟩ := h
  obtain ⟨π', hπ', h'⟩ := h'
  exact ⟨_, perm_comp π hπ π' hπ', fun j => by rw [h', h]⟩

/-- The motion does not depend on the order of the particles. -/
theorem sq_perm (ho : OneEnabled rule) {u v : Fin 3 → Node} (hu : Safe tA.Has u) (hv : Safe tA.Has v) {π : Fin 3 → Fin 3}
    (hπ : π ∈ perms) (h : ∀ j, v j = u (π j)) (n : ℕ) (j : Fin 3) : Sq rule κ v n j = Sq rule κ u n (π j) := by
  have := bloc_it (H := tA.Has) (H' := tA.Has) ho hπ (δ := 0) (κ := κ) (fun i => by rw [h, add_zero]) hu hv n
    (fun _ _ _ _ _ => by rw [add_zero]) j
  rwa [add_zero] at this

theorem At.symm {b u : Fin 3 → Node} {p : Node} (h : At b p u) : ∃ π ∈ perms, ∀ j, b j + p = u (π j) := by
  obtain ⟨π, hπ, h⟩ := h
  obtain ⟨π', hπ', h'⟩ := perm_inv π hπ
  exact ⟨π', hπ', fun j => by rw [h, h']⟩

theorem At.safe {b u : Fin 3 → Node} {p : Node} (h : At b p u) (hu : Safe tA.Has u) : Safe tA.Has fun i => b i + p := by
  obtain ⟨π, hπ, h⟩ := h.symm
  exact ⟨fun i j hij => perm_inj π hπ _ _ (hu.1 (by dsimp only at hij; rwa [h, h] at hij)), fun i => by
    show tA.Has (b i + p)
    rw [h]; exact hu.2 _⟩

/-- The lane is determined by the side from which the group comes, or to which it goes. -/
theorem lane_to {s r : Fin 3} {t c : ℤ} {x y : Node} (h : Nr s t c x y) (ht : 0 ≤ t) (hc : c ≤ 90)
    (hd : al r y + 100 ≤ al r x) : s = r := by
  unfold Nr at h
  rcases three s r with rfl | rfl | rfl
  · rfl
  · omega
  · omega

theorem lane_from {s r : Fin 3} {t c : ℤ} {x y : Node} (h : Nr s t c x y) (ht : 0 ≤ t) (hc : c ≤ 90)
    (hd : al r x + 100 ≤ al r y) : s = r + 1 := by
  unfold Nr at h
  rcases three s r with rfl | rfl | rfl
  · omega
  · omega
  · exact (f3 s).2.2.1.symm

/-- **One step back.** At time `n` the group is away from the boundary, and stays so until `e'`. It is in a lane from a side
`s₀`. If this lane is far from the corners and does not belong to the start, then the group came to the side `s₀` in the lane to
`s₀`, from time `n2` to `e2`, and turned there. -/
theorem back (L : Lanes rule κ bs q) (ho : OneEnabled rule) {u : Fin 3 → Node} {e : ℕ} (R : Run rule κ u e) {n e' : ℕ}
    (hn : n ≤ e') (he : e' ≤ e) (hd : ∀ m, n ≤ m → m ≤ e' → Dp (Sq rule κ u m)) (h1 : ∀ r, 100 ≤ al r (Sq rule κ u n 0)) :
    ∃ (s₀ : Fin 3) (t : ℕ), Nr (s₀ + 1) t 80 (Sq rule κ u n 0) (Sq rule κ u e' 0) ∧
      (1000000 ≤ al (s₀ + 2) (Sq rule κ u n 0) → al (s₀ + 2) (Sq rule κ u n 0) ≤ 59000000 → 400 ≤ al s₀ (Sq rule κ u n 0) →
        (∀ r, al r (u 0) + 1000 ≤ al (s₀ + 2) (Sq rule κ u n 0) ∨ al (s₀ + 2) (Sq rule κ u n 0) + 1000 ≤ al r (u 0)) →
        Turns rule κ bs s₀ ∧ ∃ n2 e2, n2 ≤ e2 ∧ e2 ≤ n ∧ (∀ m, n2 ≤ m → m ≤ e2 → Dp (Sq rule κ u m)) ∧
          al s₀ (Sq rule κ u n2 0) = 170 ∧ al s₀ (Sq rule κ u e2 0) ≤ 10 ∧
          al (s₀ + 2) (Sq rule κ u n 0) - 107100 ≤ al (s₀ + 2) (Sq rule κ u n2 0) ∧
          al (s₀ + 2) (Sq rule κ u n2 0) ≤ al (s₀ + 2) (Sq rule κ u n 0) + 107100) := by
  have near : ∀ a b : ℕ, a ≤ b → ∀ r, al r (Sq rule κ u a 0) - (b - a : ℕ) ≤ al r (Sq rule κ u b 0) ∧
      al r (Sq rule κ u b 0) ≤ al r (Sq rule κ u a 0) + (b - a : ℕ) := fun a b hab r => by
    have := al_hex (bsteps (rule := rule) (K := fun _ => κ) (H := tA.Has) u 0 a (b - a)) r
    rwa [show a + (b - a) = b by omega] at this
  have ln : ∀ a b, a ≤ b → b ≤ e → (∀ m, a ≤ m → m ≤ b → Dp (Sq rule κ u m)) → _ := fun a b hab hb hd =>
    line L ho R.safe hab (fun n _ h => R.go n (by omega)) (fun n _ h => R.cl n (by omega)) hd
      fun n h h' => R.cm n (by omega) (hd n h h')
  have prev : ∀ s : Fin 3, ∃ s₀, s = s₀ + 1 := by decide
  have h00 : Sq rule κ u 0 = u := rfl
  by_cases hA : ∃ m ≤ n, ¬ Dp (Sq rule κ u m)
  · obtain ⟨m0, m1, m2, m3⟩ := last_of hA
    clear hA
    have hm0 : m0 < n := lt_of_le_of_ne m1 fun h => m2 (h ▸ hd n le_rfl hn)
    have deep : ∀ m, m0 + 1 ≤ m → m ≤ e' → Dp (Sq rule κ u m) := fun m a b => by
      by_cases hm : m ≤ n
      · exact not_not.1 (m3 m (by omega) hm)
      · exact hd m (by omega) b
    obtain ⟨s, τ, τm, l1, -⟩ := ln (m0 + 1) e' (by omega) he deep
    obtain ⟨s₀, rfl⟩ := prev s
    obtain ⟨f1, f2, f3', f4⟩ := f3 s₀
    have τ1 := τm hn
    have ln1 := l1 n (by omega) hn
    have ln2 := l1 e' (by omega) le_rfl
    unfold Nr at ln1 ln2
    rw [f1, f2] at ln1 ln2
    refine ⟨s₀, τ e' - τ n, by unfold Nr; rw [f1, f2]; push_cast [τ1]; omega, fun k1 k2 k3 k4 => ?_⟩
    have st := near m0 (m0 + 1) (by omega)
    rw [show m0 + 1 - m0 = 1 by omega] at st
    have q0 := h1 s₀; have q1 := h1 (s₀ + 1); have q2 := h1 (s₀ + 2)
    have st0 := st s₀; have st1 := st (s₀ + 1); have st2 := st (s₀ + 2)
    have sn := al_sum s₀ (Sq rule κ u n 0)
    have s0 := al_sum s₀ (Sq rule κ u m0 0)
    have touch : al s₀ (Sq rule κ u m0 0) ≤ 3 := by
      by_contra hc
      refine m2 fun r => ?_
      rcases three s₀ r with rfl | rfl | rfl <;> push_cast at * <;> omega
    push_cast at st0 st1 st2
    -- the last time when the group is not near the side
    obtain ⟨i1, a1, a2, a3⟩ := last_of (n := m0) (P := fun m => 170 ≤ al s₀ (Sq rule κ u m 0) ∨
      al (s₀ + 1) (Sq rule κ u m 0) < 1000 ∨ al (s₀ + 2) (Sq rule κ u m 0) < 1000) ⟨0, by omega, Or.inl (by
        rw [h00]; have := R.far s₀; omega)⟩
    -- the first time when it is away again
    obtain ⟨i2, b1, b2, b3, b4⟩ := first_of (a := m0) (b := n) (P := fun m => 170 ≤ al s₀ (Sq rule κ u m 0)) (by omega)
      (by omega)
    have hi1 : i1 < m0 := lt_of_le_of_ne a1 fun h => by subst h; omega
    have hi2 : m0 < i2 := lt_of_le_of_ne b1 fun h => by subst h; omega
    have mid : ∀ m, i1 < m → m < i2 → al s₀ (Sq rule κ u m 0) < 170 ∧ 1000 ≤ al (s₀ + 1) (Sq rule κ u m 0) ∧
        1000 ≤ al (s₀ + 2) (Sq rule κ u m 0) := fun m c1 c2 => by
      by_cases hm : m ≤ m0
      · have := a3 m c1 hm; omega
      · have c3 := b4 m (by omega) c2
        have c4 := l1 m (by omega) (by omega)
        have c5 := al_sum s₀ (Sq rule κ u m 0)
        unfold Nr at c4
        rw [f1, f2] at c4
        omega
    have short := short_stay (κ := κ) ho R.safe (s := s₀) (a := i1 + 1) (b := i2 - 1) (fun m _ _ => R.cl m (by omega))
      (fun m c1 c2 => (mid m (by omega) (by omega)).1) (fun m c1 c2 => by have := (mid m (by omega) (by omega)).2.1; omega)
      (fun m c1 c2 => by have := (mid m (by omega) (by omega)).2.2; omega) (by rw [show i2 - 1 + 1 = i2 by omega]; exact b3)
    have v0 := near i1 m0 a1 s₀; have v1 := near i1 m0 a1 (s₀ + 1); have v2 := near i1 m0 a1 (s₀ + 2)
    have w0 := near i1 (i1 + 1) (by omega) s₀
    have w1 := (mid (i1 + 1) (by omega) (by omega)).1
    have x1 : al s₀ (Sq rule κ u i1 0) = 170 := by omega
    -- the way to the side
    obtain ⟨m4, c1, c2, c3, c4⟩ := first_of (a := i1) (b := m0) (P := fun m => ¬ Dp (Sq rule κ u m)) a1 m2
    have hm4 : i1 < m4 := lt_of_le_of_ne c1 fun h => by
      subst h
      refine c3 fun r => ?_
      rcases three s₀ r with rfl | rfl | rfl <;> omega
    have x2 : al s₀ (Sq rule κ u m4 0) ≤ 3 := by
      by_contra hc
      refine c3 fun r => ?_
      have := mid m4 hm4 (by omega)
      rcases three s₀ r with rfl | rfl | rfl <;> omega
    have w2 := near (m4 - 1) m4 (by omega) s₀
    have w3 := near i1 (m4 - 1) (by omega) s₀
    have deep2 : ∀ m, i1 ≤ m → m ≤ m4 - 1 → Dp (Sq rule κ u m) := fun m d1 d2 => not_not.1 (c4 m d1 (by omega))
    have e15 : al s₀ (Sq rule κ u (m4 - 1) 0) + 100 ≤ al s₀ (Sq rule κ u i1 0) := by omega
    have e12 : i1 + 12 ≤ m4 - 1 := by omega
    obtain ⟨s2, τ2, -, d1, d2⟩ := ln i1 (m4 - 1) (by omega) (by omega) deep2
    have d2 := d2 e12
    have hs2 : s2 = s₀ := lane_to (d1 (m4 - 1) (by omega) le_rfl) (Int.natCast_nonneg _) (by norm_num) e15
    subst hs2
    obtain ⟨i, hi, p, hp⟩ := d2
    clear d2
    -- the way from the side
    have w4 := near i2 n b2 s2
    have w5 := near (i2 - 1) i2 (by omega) s2
    have w6 := (mid (i2 - 1) (by omega) (by omega)).1
    have e13 : i2 + 12 ≤ n := by omega
    have e14 : al s2 (Sq rule κ u i2 0) + 100 ≤ al s2 (Sq rule κ u n 0) := by omega
    obtain ⟨s3, τ3, -, g1, g2⟩ := ln i2 n (by omega) (by omega) fun m d1 d2 => deep m (by omega) (by omega)
    have g2 := g2 e13
    have hs3 : s3 = s2 + 1 := lane_from (g1 n b2 le_rfl) (Int.natCast_nonneg _) (by norm_num) e14
    subst hs3
    obtain ⟨i', hi', p', hp'⟩ := g2
    clear g2
    have y0 := al_hex (hp.hex (L.near s2) 0)
    have y1 := al_hex (hp'.hex (L.near (s2 + 1)) 0)
    have z0 := near i1 (i1 + i) (by omega)
    have z1 := near i2 (i2 + i') (by omega)
    have y00 := y0 s2; have y01 := y0 (s2 + 1); have y02 := y0 (s2 + 2)
    have z00 := z0 s2; have z01 := z0 (s2 + 1); have z02 := z0 (s2 + 2)
    have y10 := y1 s2; have z10 := z1 s2
    refine ⟨⟨i2 + i' - (i1 + i), p, p', by omega, by omega, ?_, by omega, by omega, by omega, by omega⟩,
      i1, m4 - 1, by omega, by omega, deep2, x1, by omega, by omega, by omega⟩
    refine at_comp hp' ?_
    obtain ⟨π, hπ, h⟩ := hp.symm
    refine ⟨π, hπ, fun j => ?_⟩
    rw [sq_perm ho (sq_safe R.safe _) (hp.safe (sq_safe R.safe _)) hπ h, ← sq_split]
    rw [show i1 + i + (i2 + i' - (i1 + i)) = i2 + i' by omega]
  · push Not at hA
    obtain ⟨s, τ, τm, l1, -⟩ := ln 0 e' (by omega) he fun m _ a => by
      by_cases hm : m ≤ n
      · exact hA m hm
      · exact hd m (by omega) a
    obtain ⟨s₀, rfl⟩ := prev s
    obtain ⟨f1, f2, -, -⟩ := f3 s₀
    have τ1 := τm hn
    have ln1 := l1 n (by omega) hn
    have ln2 := l1 e' (by omega) le_rfl
    unfold Nr at ln1 ln2
    rw [f1, f2] at ln1 ln2
    refine ⟨s₀, τ e' - τ n, by unfold Nr; rw [f1, f2]; push_cast [τ1]; omega, fun k1 k2 k3 k4 => ?_⟩
    have := k4 (s₀ + 2)
    rw [h00] at ln1
    omega

/-- **If a node far from the corners and from the lanes of the start is entered, the group turns at all three sides.** -/
theorem all_turn (L : Lanes rule κ bs q) (ho : OneEnabled rule) {u : Fin 3 → Node} {e : ℕ} (R : Run rule κ u e)
    (h1 : ∀ r, 9000000 ≤ al r (Sq rule κ u e 0)) (h2 : ∀ r r', al r (u 0) + 500000 ≤ al r' (Sq rule κ u e 0) ∨
      al r' (Sq rule κ u e 0) + 500000 ≤ al r (u 0)) (h3 : ∀ r r', al r (u 0) + 1000000 ≤ 60000000 - al r' (Sq rule κ u e 0) ∨
      60000000 - al r' (Sq rule κ u e 0) + 1000000 ≤ al r (u 0)) (s : Fin 3) : Turns rule κ bs s := by
  obtain ⟨a, t, -, a2⟩ := back L ho R (n := e) (e' := e) le_rfl le_rfl
    (fun m x y r => by obtain rfl := le_antisymm x y; have := h1 r; omega) fun r => by have := h1 r; omega
  obtain ⟨f1, f2, f3', f4⟩ := f3 a
  have g0 := h1 a; have g1 := h1 (a + 1); have g2 := h1 (a + 2)
  have s0 := al_sum a (Sq rule κ u e 0)
  obtain ⟨T0, n2, e2, b1, b2, b3, b4, b5, b6, b7⟩ := a2 (by omega) (by omega) (by omega) fun r => by have := h2 r (a + 2); omega
  have s1 := al_sum a (Sq rule κ u n2 0)
  obtain ⟨a', t', c1, c2⟩ := back L ho R b1 (by omega) b3 fun r => by rcases three a r with rfl | rfl | rfl <;> omega
  have ha : a' + 1 = a := lane_to c1 (Int.natCast_nonneg _) (by norm_num) (by omega)
  have ha' : a' = a + 2 := by rw [← ha, (f3 a').2.1]
  subst ha'
  rw [f4] at c2
  obtain ⟨T1, n3, e3, d1, d2, d3, d4, d5, d6, d7⟩ := c2 (by omega) (by omega) (by omega) fun r => by
    have := h3 r (a + 2); omega
  have s2 := al_sum a (Sq rule κ u n3 0)
  obtain ⟨a', t', k1, k2⟩ := back L ho R d1 (by omega) d3 fun r => by rcases three a r with rfl | rfl | rfl <;> omega
  have ha : a' + 1 = a + 2 := lane_to k1 (Int.natCast_nonneg _) (by norm_num) (by omega)
  have ha' : a' = a + 1 := by
    have : ∀ x y : Fin 3, x + 1 = y + 2 → x = y + 1 := by decide
    exact this _ _ ha
  subst ha'
  rw [f2] at k2
  obtain ⟨T2, -⟩ := k2 (by omega) (by omega) (by omega) fun r => by have := h2 r (a + 2); omega
  rcases three a s with rfl | rfl | rfl
  · exact T0
  · exact T2
  · exact T1

/-! ## The way on: six lanes that close -/

/-- Nobody is at one of the two nodes that are to be missed. -/
def Av (u : Fin 3 → Node) : Prop := ∀ i, u i ≠ (20000000, 20000000) ∧ u i ≠ (25000000, 25000000)

theorem av_of {u : Fin 3 → Node} (s : Fin 3) (h : ∀ i, al s (u i) < 9000000 ∨
    (11000000 < al s (u i) ∧ al s (u i) < 19000000) ∨ 26000000 < al s (u i)) : Av u := by
  refine fun i => ⟨fun e => ?_, fun e => ?_⟩ <;> have := h i <;> rw [e] at this <;> fin_cases s <;>
    simp only [al] at this <;> omega

/-- After at least `b` moves the group is in the configuration `v`, up to the order of the particles, and until then nobody is
at the two nodes. -/
def Rch (rule : View 1 → Option (Fin 1) × Silbot.Action) (κ : ZMod 6) (b : ℕ) (u v : Fin 3 → Node) : Prop :=
  ∃ k, b ≤ k ∧ (∃ π ∈ perms, ∀ j, Sq rule κ u k j = v (π j)) ∧ ∀ m ≤ k, Av (Sq rule κ u m)

theorem Rch.after (ho : OneEnabled rule) {b : ℕ} {u v : Fin 3 → Node} (hu : Safe tA.Has u) (hv : Safe tA.Has v)
    (h : Rch rule κ b u v) : ∃ k, b ≤ k ∧ (∀ m ≤ k, Av (Sq rule κ u m)) ∧ ∃ π ∈ perms, ∀ n j,
      Sq rule κ u (k + n) j = Sq rule κ v n (π j) := by
  obtain ⟨k, h1, ⟨π, hπ, h2⟩, h3⟩ := h
  exact ⟨k, h1, h3, π, hπ, fun n j => by rw [sq_split, sq_perm ho hv (sq_safe hu _) hπ h2]⟩

theorem Rch.trans (ho : OneEnabled rule) {a b : ℕ} {u v w : Fin 3 → Node} (hu : Safe tA.Has u) (hv : Safe tA.Has v)
    (h : Rch rule κ a u v) (h' : Rch rule κ b v w) : Rch rule κ (a + b) u w := by
  obtain ⟨k, h1, h2, π, hπ, h3⟩ := h.after ho hu hv
  obtain ⟨k', g1, ⟨π', hπ', g2⟩, g3⟩ := h'
  refine ⟨k + k', by omega, ⟨_, perm_comp π' hπ' π hπ, fun j => by rw [h3, g2]⟩, fun m hm => ?_⟩
  by_cases hk : m ≤ k
  · exact h2 m hk
  · obtain ⟨n, rfl⟩ : ∃ n, m = k + n := ⟨m - k, by omega⟩
    exact fun i => by rw [h3]; exact g3 n (by omega) _

theorem Rch.always (ho : OneEnabled rule) {b : ℕ} {u v : Fin 3 → Node} (hu : Safe tA.Has u) (hv : Safe tA.Has v)
    (h : Rch rule κ b u v) (h' : ∀ n, Av (Sq rule κ v n)) (n : ℕ) : Av (Sq rule κ u n) := by
  obtain ⟨k, -, h2, π, -, h3⟩ := h.after ho hu hv
  by_cases hk : n ≤ k
  · exact h2 n hk
  · obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
    exact fun i => by rw [h3]; exact h' m _

/-- A group that comes back to its configuration repeats its motion for ever. -/
theorem Rch.loop (ho : OneEnabled rule) {u : Fin 3 → Node} (hu : Safe tA.Has u) (h : Rch rule κ 1 u u) (n : ℕ) :
    Av (Sq rule κ u n) := by
  obtain ⟨k, h1, h2, π, -, h3⟩ := h.after ho hu hu
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hk : n ≤ k
    · exact h2 n hk
    · obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
      exact fun i => by rw [h3]; exact ih m (by omega) _

/-- The shape of the lane `s` at the node `p`. -/
def bT (bs : Fin 3 → Fin 3 → Node) (s : Fin 3) (p : Node) : Fin 3 → Node := fun i => bs s i + p

theorem bT_al (L : Lanes rule κ bs q) (s : Fin 3) (p : Node) (n : ℕ) (i r : Fin 3) :
    al r p - n - 2 ≤ al r (Sq rule κ (bT bs s p) n i) ∧ al r (Sq rule κ (bT bs s p) n i) ≤ al r p + n + 2 := by
  have h1 := al_hex (bsteps (rule := rule) (K := fun _ => κ) (H := tA.Has) (bT bs s p) i 0 n) r
  have h2 : al r (sq' rule (fun _ => κ) tA.Has (bT bs s p) 0 i) = al r p + dl r (bs s i) := by
    show al r (bs s i + p) = _
    rw [add_comm, al_add]
  have h3 := dl_hex (L.near s i) r
  rw [zero_add] at h1
  unfold Sq; omega

theorem bT_safe (L : Lanes rule κ bs q) (s : Fin 3) {p : Node} (h : ∀ r, 100 ≤ al r p) : Safe tA.Has (bT bs s p) :=
  ⟨fun _ _ e => L.inj s (add_right_cancel e), fun i => tg_iff.2 fun r => by
    have h1 : al r (bT bs s p i) = al r p + dl r (bs s i) := by
      show al r (bs s i + p) = _
      rw [add_comm, al_add]
    have := dl_hex (L.near s i) r
    have := h r
    omega⟩

/-- The lanes that are used are near these distances from the sides. -/
def Mid (z : ℤ) : Prop := (14000000 ≤ z ∧ z ≤ 16000000) ∨ (29000000 ≤ z ∧ z ≤ 31000000) ∨ (44000000 ≤ z ∧ z ≤ 46000000)

theorem lane_one (L : Lanes rule κ bs q) (ho : OneEnabled rule) (s : Fin 3) {p : Node} (h : ∀ r, 100 ≤ al r p)
    (hm : Mid (al (s + 1) p)) : Rch rule κ 0 (bT bs s p) (bT bs s (vd s + p)) := by
  have hq := L.le s
  have h1 : At (bs s) p (bT bs s p) := ⟨![0, 1, 2], by decide, fun j => by fin_cases j <;> rfl⟩
  obtain ⟨π, hπ, h2⟩ := h1.cyc L ho (bT_safe L s h) fun m hm i y hy => tg_iff.2 fun r => by
    have a1 := bT_al L s p m i r
    have a2 := dl_hex hy r
    have a3 := h r
    rw [al_add]; omega
  refine ⟨q s, Nat.zero_le _, ⟨π, hπ, h2⟩, fun m hm' => av_of (s + 1) fun i => ?_⟩
  have := bT_al L s p m i (s + 1)
  unfold Mid at hm; omega

theorem lane_rch (L : Lanes rule κ bs q) (ho : OneEnabled rule) (s : Fin 3) (t : ℕ) : ∀ {p p' : Node},
    (∀ r, 100 ≤ al r p) → Mid (al (s + 1) p) → al s p' = al s p - t → al (s + 1) p' = al (s + 1) p → 100 ≤ al s p' →
    Rch rule κ 0 (bT bs s p) (bT bs s p') := by
  induction t with
  | zero =>
    intro p p' h hm h1 h2 h3
    obtain rfl : p' = p := al_ext (s := s) (by simpa using h1) h2
    exact ⟨0, le_rfl, ⟨![0, 1, 2], by decide, fun j => by fin_cases j <;> rfl⟩, fun m hm' => av_of (s + 1) fun i => by
      have := bT_al (rule := rule) L s p' m i (s + 1)
      unfold Mid at hm; omega⟩
  | succ t ih =>
    intro p p' h hm h1 h2 h3
    obtain ⟨d1, d2, d3⟩ := dl_vd s
    have e1 : al s (vd s + p) = al s p - 1 := by rw [add_comm (vd s) p, al_add]; omega
    have e2 : al (s + 1) (vd s + p) = al (s + 1) p := by rw [add_comm (vd s) p, al_add]; omega
    have e3 : al (s + 2) (vd s + p) = al (s + 2) p + 1 := by rw [add_comm (vd s) p, al_add]; omega
    push_cast at h1
    have h' : ∀ r, 100 ≤ al r (vd s + p) := fun r => by
      have := h r
      rcases three s r with rfl | rfl | rfl <;> omega
    exact (lane_one L ho s h hm).trans ho (bT_safe L s h) (bT_safe L s h')
      (ih h' (by rw [e2]; exact hm) (by omega) (by omega) h3)

/-- **From lane to lane.** The group turns at the side `s` in the same way wherever it comes, away from the corners. -/
theorem cross (L : Lanes rule κ bs q) (ho : OneEnabled rule) (hT : ∀ s, Turns rule κ bs s) : ∃ h E : Fin 3 → ℤ,
    (∀ s, 100 ≤ h s ∧ h s ≤ 250) ∧ (∀ s, -110000 ≤ E s ∧ E s ≤ 110000) ∧ ∀ (s : Fin 3) (p p' : Node), al s p = h s →
      Mid (al (s + 1) p) → al (s + 1) p' = h (s + 1) → al (s + 2) p' = 60000000 - al (s + 1) p - E s →
      Mid (al (s + 2) p') → Rch rule κ 1 (bT bs s p) (bT bs (s + 1) p') := by
  choose k a b h0 hk hat ha hb ha1 ha2 using hT
  have mv : ∀ s r, al r (a s) - 107004 ≤ al r (b s) ∧ al r (b s) ≤ al r (a s) + 107004 := fun s r => by
    have h1 := al_hex ((hat s).hex (L.near (s + 1)) 0) r
    have h2 := bT_al (rule := rule) (κ := κ) L s (a s) (k s) 0 r
    unfold bT at h2
    have := hk s
    omega
  refine ⟨fun s => al s (a s), fun s => al s (a s) - al (s + 2) (b s) + al (s + 2) (a s), ha, fun s => ?_,
    fun s p p' g1 g2 g3 g4 g5 => ?_⟩
  · have := mv s (s + 2)
    have := ha s
    dsimp only; omega
  dsimp only at g1 g3 g4
  have hs1 := al_sum s p
  have hs2 := al_sum s (a s)
  have hs3 := al_sum s (b s)
  have hs4 := al_sum s p'
  have m0 := mv s s; have m1 := mv s (s + 1); have m2 := mv s (s + 2)
  have r0 := ha s; have r1 := ha (s + 1); have r2 := ha1 s; have r3 := ha2 s; have r4 := hb s
  have hks := hk s
  have big : ∀ r, 100 ≤ al r p := fun r => by
    unfold Mid at g2
    rcases three s r with rfl | rfl | rfl <;> omega
  have big' : ∀ r, 100 ≤ al r (a s) := fun r => by rcases three s r with rfl | rfl | rfl <;> omega
  have eb : ∀ r, al r (b s + (p - a s)) = al r (b s) + al r p - al r (a s) := fun r => by rw [al_add, al_sub]; ring
  have b0 := eb s; have b1 := eb (s + 1); have b2 := eb (s + 2)
  have key : Rch rule κ 1 (bT bs s p) (bT bs (s + 1) (b s + (p - a s))) := by
    obtain ⟨π, hπ, h1⟩ := hat s
    refine ⟨k s, h0 s, ⟨π, hπ, fun j => ?_⟩, fun m hm => av_of s fun i => ?_⟩
    · have := bloc_it (H := tA.Has) (H' := tA.Has) (κ := κ) ho (p := ![0, 1, 2]) (by decide) (δ := p - a s)
        (u := bT bs s (a s)) (v := bT bs s p) (fun i => by
          have : (![0, 1, 2] : Fin 3 → Fin 3) i = i := by fin_cases i <;> rfl
          rw [this]; unfold bT; abel) (bT_safe L s big') (bT_safe L s big) (k s) (fun m hm i y hy => by
          have c1 := bT_al L s (a s) m i (s + 1)
          have c2 := bT_al L s (a s) m i (s + 2)
          have d1 := dl_hex hy (s + 1)
          have d2 := dl_hex hy (s + 2)
          have e : ∀ r, al r (Sq rule κ (bT bs s (a s)) m i + y + (p - a s)) =
            al r (Sq rule κ (bT bs s (a s)) m i) + dl r y + al r p - al r (a s) := fun r => by
              rw [al_add, al_add, al_sub]; ring
          have e' : ∀ r, al r (Sq rule κ (bT bs s (a s)) m i + y) =
            al r (Sq rule κ (bT bs s (a s)) m i) + dl r y := fun r => al_add _ _ _
          unfold Mid at g2
          rw [tg_iff, tg_iff]
          constructor <;> intro hh r <;> have h1 := hh s <;> rw [e, e'] at * <;>
            rcases three s r with rfl | rfl | rfl <;> omega) j
      have e : (![0, 1, 2] : Fin 3 → Fin 3) j = j := by fin_cases j <;> rfl
      rw [e] at this
      have h1 : sq' rule (fun _ => κ) tA.Has (bT bs s (a s)) (k s) j = _ := h1 j
      rw [h1] at this
      refine this.trans ?_
      unfold bT; abel
    · have := bT_al L s p m i s
      omega
  obtain ⟨f1, f2, -, -⟩ := f3 s
  have big2 : ∀ r, 100 ≤ al r (b s + (p - a s)) := fun r => by
    unfold Mid at g2 g5
    rcases three s r with rfl | rfl | rfl <;> omega
  have := lane_rch L ho (s + 1) (al (s + 1) (b s + (p - a s)) - al (s + 1) p').toNat (p := b s + (p - a s)) (p' := p') big2
    (by rw [f1, show al (s + 2) (b s + (p - a s)) = al (s + 2) p' by omega]; exact g5)
    (by unfold Mid at g2; omega) (by rw [f1]; omega) (by omega)
  exact key.trans ho (bT_safe L s big) (bT_safe L (s + 1) big2) this

/-- **The motion closes**: after two rounds of three lanes the group is where it was. -/
theorem closes (L : Lanes rule κ bs q) (ho : OneEnabled rule) (hT : ∀ s, Turns rule κ bs s) (s : Fin 3) {p : Node}
    (h : ∀ r, 1000 ≤ al r p) (hm : (14999000 ≤ al (s + 1) p ∧ al (s + 1) p ≤ 15001000) ∨
      (29999000 ≤ al (s + 1) p ∧ al (s + 1) p ≤ 30001000)) (n : ℕ) : Av (Sq rule κ (bT bs s p) n) := by
  obtain ⟨g, E, hg, hE, hc⟩ := cross L ho hT
  obtain ⟨f1, f2, f3', f4⟩ := f3 s
  have g0 := hg s; have g1 := hg (s + 1); have g2 := hg (s + 2)
  have E0 := hE s; have E1 := hE (s + 1); have E2 := hE (s + 2)
  have safe : ∀ r {x : Node}, 100 ≤ al r x → 100 ≤ al (r + 1) x → 100 ≤ 60000000 - al r x - al (r + 1) x →
      Safe tA.Has (bT bs r x) := fun r x h1 h2 h3 => bT_safe L r fun r' => by
    have := al_sum r x
    rcases three r r' with rfl | rfl | rfl <;> omega
  have round : ∀ x y : Node, al s x = g s → al s y = g s →
      (13900000 ≤ al (s + 1) x ∧ al (s + 1) x ≤ 46100000) →
      Mid (al (s + 1) x) → Mid (60000000 - al (s + 1) x - E s) → Mid (al (s + 1) x + E s - E (s + 1)) →
      al (s + 1) y = 60000000 - al (s + 1) x - (E s - E (s + 1) + E (s + 2)) → Mid (al (s + 1) y) →
      Rch rule κ 1 (bT bs s x) (bT bs s y) := by
    intro x y x1 y1 x2 m0 m1 m2 y2 m3
    obtain ⟨x', a1, a2⟩ := al_ex (s + 1) (g (s + 1)) (60000000 - al (s + 1) x - E s)
    obtain ⟨x'', b1, b2⟩ := al_ex (s + 2) (g (s + 2)) (al (s + 1) x + E s - E (s + 1))
    have c1 := hc s x x' x1 m0 a1 (by rw [← f1]; exact a2) (by rw [← f1, a2]; exact m1)
    have c2 := hc (s + 1) x' x'' a1 (by rw [a2]; exact m1) (by rw [f1]; exact b1)
      (by rw [f2, a2]; rw [f3'] at b2; omega) (by rw [f2]; rw [f3'] at b2; rw [b2]; exact m2)
    have c3 := hc (s + 2) x'' y b1 (by rw [b2]; exact m2) (by rw [f3']; exact y1)
      (by rw [f4, b2]; omega) (by rw [f4]; exact m3)
    rw [f1] at c2
    rw [f3'] at c3
    have s0 := safe s (x := x) (by omega) (by omega) (by omega)
    have s1 := safe (s + 1) (x := x') (by omega) (by omega) (by omega)
    have s2 := safe (s + 2) (x := x'') (by omega) (by rw [b2]; omega) (by rw [b2]; omega)
    obtain ⟨k, z1, z2, z3⟩ := (c1.trans ho s0 s1 c2).trans ho s0 s2 c3
    exact ⟨k, by omega, z2, z3⟩
  obtain ⟨x, x1, x2⟩ := al_ex s (g s) (al (s + 1) p)
  obtain ⟨y, y1, y2⟩ := al_ex s (g s) (60000000 - al (s + 1) x - (E s - E (s + 1) + E (s + 2)))
  have sx := safe s (x := x) (by omega) (by omega) (by omega)
  have sy := safe s (x := y) (by omega) (by omega) (by omega)
  have r1 := round x y x1 y1 (by omega) (by unfold Mid; omega) (by unfold Mid; omega) (by unfold Mid; omega) y2
    (by unfold Mid; omega)
  have r2 := round y x y1 x1 (by omega) (by unfold Mid; omega) (by unfold Mid; omega) (by unfold Mid; omega) (by omega)
    (by unfold Mid; omega)
  obtain ⟨k, z1, z2, z3⟩ := r1.trans ho sx sy r2
  have lp := lane_rch L ho s (al s p - al s x).toNat (p := p) (p' := x) (fun r => by have := h r; omega)
    (by unfold Mid; omega) (by have := h s; omega) x2 (by omega)
  exact lp.always ho (bT_safe L s fun r => by have := h r; omega) sx
    (Rch.loop ho sx ⟨k, by omega, z2, z3⟩) n

end Lane

/-! ## A rule with three lanes is no solver -/

theorem side_three {T : Area} (P : Node → Prop) [DecidablePred P] (x y z : Node) (h1 : T.Has x) (h2 : T.Has y)
    (h3 : T.Has z) (k1 : P x) (k2 : P y) (k3 : P z) (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) : SideOK (T.nodes.filter P) :=
  Or.inr (Finset.two_lt_card_iff.2 ⟨x, y, z, Finset.mem_filter.2 ⟨Area.mem_nodes.2 h1, k1⟩,
    Finset.mem_filter.2 ⟨Area.mem_nodes.2 h2, k2⟩, Finset.mem_filter.2 ⟨Area.mem_nodes.2 h3, k3⟩, a, b, c⟩)

theorem side_one {T : Area} (P : Node → Prop) [DecidablePred P] (x : Node) (h1 : T.Has x) (h2 : P x)
    (h3 : ∀ y, T.Has y → P y → y = x) : SideOK (T.nodes.filter P) :=
  Or.inl (Finset.card_eq_one.2 ⟨x, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨Area.mem_nodes.2 h1, h2⟩,
    fun y hy => h3 y (Area.mem_nodes.1 (Finset.mem_filter.1 hy).1) (Finset.mem_filter.1 hy).2⟩⟩)

theorem tA_proper : tA.Proper := by
  refine ⟨⟨by simp only [tA]; omega, by simp only [tA]; omega, by simp only [tA]; omega⟩,
    ⟨side_three _ (0, 0) (0, 1) (0, 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, side_one _ (60000000, 0) ?_ ?_ ?_⟩,
    ⟨side_three _ (0, 0) (1, 0) (2, 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, side_one _ (0, 60000000) ?_ ?_ ?_⟩,
    side_one _ (0, 0) ?_ ?_ ?_,
    side_three _ (0, 60000000) (1, 59999999) (2, 59999998) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
  first
    | (simp only [Area.Has, tA]; omega)
    | (simp only [ne_eq, Prod.mk.injEq]; omega)
    | (simp only [tA]; done)
    | (simp only [tA]; omega)
    | (rintro ⟨x, y⟩ h1 h2
       simp only [Area.Has, tA] at h1 h2
       refine Prod.ext ?_ ?_ <;> dsimp only <;> omega)

theorem tA_box {x : Node} (h : tA.Has x) : Box 60000000 x := by
  simp only [Area.Has, tA] at h
  simp only [Box]; omega

section Solver
variable {out : View 1 → Finset (List (ZMod 6))}

/-- **A solver enters one of two nodes of the triangle that are far from each other**, as in the rhombus (`visits`). -/
theorem enters (ho : OneEnabled rule) (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    {K : Fin 3 → ZMod 6} {s : Fin 3 → Node} (hst : Start s) (hs : ∀ i, tA.Has (s i)) {b b' : Node} (hb : tA.Has b)
    (hb' : tA.Has b') (hf : ¬ Box 4 (b - b')) : ∃ n i, sq' rule K tA.Has s n i = b ∨ sq' rule K tA.Has s n i = b' := by
  by_contra hno
  have hsafe : Safe tA.Has s := ⟨hst.distinct, hs⟩
  have rest : ∀ x, tA.Has x → (∀ n i, sq' rule K tA.Has s n i ≠ x) → ∃ t, ∀ u ≥ t,
      Box 2 (x - (rflow rule K tA.Has (con s) u 0).head) := by
    intro x hx hne
    have hne' : ∀ t i, (rflow rule K tA.Has (con s) t i).head ≠ x := fun t i => by
      obtain ⟨n, h⟩ := seq_cover (K := K) ho hsafe t
      rw [h.head]; exact hne n i
    obtain ⟨t, h1, h2⟩ := solved_run (K := K) (hsol ⟨tA, x, s⟩ ⟨tA_proper, hx, hs, fun i => hne 0 i, hst.distinct,
      hst.connected, hst.not_delta⟩) rr rr_fair
    have hr : ∀ T, sq rule tA K x rr (emb (con s)) T = emb (rflow rule K tA.Has (con s) T) := fun T =>
      run_region (N := 60000000) (T := T) (fun _ _ => Iff.rfl) (fun u _ i => by
        obtain ⟨n, h⟩ := seq_cover (K := K) ho hsafe u
        have := (sq_safe (rule := rule) (K := K) hsafe n).2 i
        rw [h.head]; exact tA_box this) (fun u _ i => hne' _ i) T le_rfl
    refine ⟨t, fun u hu => ?_⟩
    have h3 := h2 0 (rflow rule K tA.Has (con s) u 0) (by
      have := h1 u hu
      change sq rule tA K x rr (emb (con s)) u = sq rule tA K x rr (emb (con s)) t at this
      change sq rule tA K x rr (emb (con s)) t 0 = _
      rw [← this, hr]; rfl)
    obtain ⟨-, d, h | ⟨e, h⟩⟩ := h3
    · have := box_dir d
      change x = _ at h
      rw [h, add_sub_cancel_left]; exact this.mono (by norm_num)
    · change x = _ at h
      rw [h, add_assoc, add_sub_cancel_left]; exact (box_dir d).add e
  obtain ⟨t, h1⟩ := rest b hb fun n i e => hno ⟨n, i, Or.inl e⟩
  obtain ⟨t', h2⟩ := rest b' hb' fun n i e => hno ⟨n, i, Or.inr e⟩
  have a1 := h1 (max t t') (le_max_left _ _)
  have a2 := h2 (max t t') (le_max_right _ _)
  refine hf ?_
  simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega

/-- The straight start with its end at `(15000000, 15000000)`. -/
def s15 : Fin 3 → Node := fun i => sh .L i + (15000000, 15000000)

theorem s15_start : Start s15 := by
  have h1 : ∀ i j d, sh .L i = sh .L j + dirVec d → s15 i = s15 j + dirVec d := fun i j d h => by
    unfold s15; rw [h, add_right_comm]
  have h2 : ∀ i j d, s15 i = s15 j + dirVec d → sh .L i = sh .L j + dirVec d := fun i j d h => by
    unfold s15 at h; rw [add_right_comm] at h; exact add_right_cancel h
  refine start_mid (fun i j h => sh_inj .L (add_right_cancel h)) ⟨3, h1 0 1 3 (by decide)⟩ ⟨0, h1 2 1 0 (by decide)⟩ ?_
  rintro ⟨d, h⟩
  exact absurd ⟨d, h2 2 0 d h⟩ (by decide : ¬ ∃ d, sh .L 2 = sh .L 0 + dirVec d)

theorem s15_al (r : Fin 3) : al r (s15 0) = 14999998 ∨ al r (s15 0) = 15000000 ∨ al r (s15 0) = 30000002 := by
  have : s15 0 = (14999998, 15000000) := by unfold s15 sh; norm_num
  rw [this]
  fin_cases r <;> simp [al]

/-- **A rule with three lanes is no solver.** -/
theorem no_lanes {κ : ZMod 6} {bs : Fin 3 → Fin 3 → Node} {q : Fin 3 → ℕ} (L : Lanes rule κ bs q) (ho : OneEnabled rule)
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) : False := by
  have cl0 : Cl s15 := by
    have : ∀ i j, Hex 2 (sh .L i - sh .L j) := by decide
    intro i j
    unfold s15; rw [add_sub_add_right_eq_sub]; exact this i j
  have has0 : ∀ i, tA.Has (s15 i) := fun i => tg_iff.2 fun r => by
    have h1 := al_hex (cl0 i 0) r
    have h2 := s15_al r
    omega
  have hs : Safe tA.Has s15 := ⟨s15_start.distinct, has0⟩
  obtain ⟨b, hb, n0, i0, hn0⟩ : ∃ b : Node, (b = (20000000, 20000000) ∨ b = (25000000, 25000000)) ∧
      ∃ n i, Sq rule κ s15 n i = b := by
    obtain ⟨n, i, h | h⟩ := enters ho hsol (K := fun _ => κ) s15_start has0 (b := (20000000, 20000000))
      (b' := (25000000, 25000000)) (by simp only [Area.Has, tA]; omega) (by simp only [Area.Has, tA]; omega)
      (by simp only [Box, Prod.fst_sub, Prod.snd_sub]; omega)
    · exact ⟨_, Or.inl rfl, n, i, h⟩
    · exact ⟨_, Or.inr rfl, n, i, h⟩
  have hbal : ∀ r, al r b = 20000000 ∨ al r b = 25000000 ∨ al r b = 10000000 := fun r => by
    rcases hb with rfl | rfl <;> fin_cases r <;> simp [al]
  -- the first time when the node is entered
  obtain ⟨n1, -, -, ⟨i1, h1⟩, h2⟩ := first_of (P := fun n => ∃ i, Sq rule κ s15 n i = b) (Nat.zero_le n0) ⟨i0, hn0⟩
  have h2 : ∀ n < n1, ∀ i, Sq rule κ s15 n i ≠ b := fun n hn i h => h2 n (Nat.zero_le _) hn ⟨i, h⟩
  have moves : ∀ n < n1, Go rule (fun _ => κ) tA.Has (Sq rule κ s15 n) (Sq rule κ s15 (n + 1)) := fun n hn => by
    rcases nxt_cases (rule := rule) (K := fun _ => κ) (H := tA.Has) (Sq rule κ s15 n) with g | ⟨-, g⟩
    · exact g
    · exfalso
      have := brest g (n1 - n)
      rw [← bsq_add, show n + (n1 - n) = n1 by omega] at this
      exact h2 n hn i1 (by rw [← h1]; exact (congrFun this i1).symm)
  -- the last time when all are far from it
  obtain ⟨e, e1, e2, e3⟩ := last_of (n := n1) (P := fun n => ∀ i, ¬ Hex 100 (Sq rule κ s15 n i - b)) ⟨0, Nat.zero_le _, fun i h => by
    have a1 := al_hex h 0
    have a2 : al 0 (Sq rule κ s15 0 i) ≤ al 0 (s15 0) + 2 := (al_hex (cl0 i 0) 0).2
    have a3 := s15_al 0
    have a4 : al 0 (s15 0) = 14999998 := by show (sh .L 0 + ((15000000, 15000000) : Node)).1 = _; unfold sh; norm_num
    have a5 : al 0 b = 20000000 ∨ al 0 b = 25000000 := by rcases hb with rfl | rfl <;> simp [al]
    omega⟩
  have hen : e < n1 := lt_of_le_of_ne e1 fun h => e2 i1 (by rw [h, h1, sub_self]; decide)
  have cl : ∀ n ≤ e, Cl (Sq rule κ s15 n) := fun n hn i j => by
    by_contra hf
    have ha := fun k => bapart ho (K := fun _ => κ) (sq_safe (rule := rule) (K := fun _ => κ) hs n) (i := j) (j := i) hf k
    obtain ⟨a1, a2, -⟩ := ha (e - n)
    obtain ⟨b1, b2, b3⟩ := ha (n1 - n)
    rw [← bsq_add, show n + (e - n) = e by omega] at a1 a2
    rw [← bsq_add, show n + (n1 - n) = n1 by omega] at b1 b2 b3
    have z : Hex 100 (b - b) := by rw [sub_self]; decide
    by_cases c1 : i1 = j
    · refine e2 j ?_
      have : Sq rule κ s15 e j = b := by rw [← h1, c1]; exact a1.trans b1.symm
      rw [this]; exact z
    by_cases c2 : i1 = i
    · refine e2 i ?_
      have : Sq rule κ s15 e i = b := by rw [← h1, c2]; exact a2.trans b2.symm
      rw [this]; exact z
    rcases b3 i1 c1 c2 with g | g
    · exact h2 n (by omega) i1 (by rw [← h1]; exact g.symm)
    · refine e2 j ?_
      have h1 : sq' rule (fun _ => κ) tA.Has s15 n1 i1 = b := h1
      rw [h1, ← a1] at g
      show Hex 100 (sq' rule (fun _ => κ) tA.Has s15 e j - b)
      simp only [Hex, Prod.fst_sub, Prod.snd_sub] at g ⊢; omega
  have R : Run rule κ s15 e := by
    refine ⟨hs, fun r => ?_, fun n hn => moves n (by omega), cl, fun n hn hd => ⟨?_, fun ht => ?_⟩⟩
    · have := s15_al r; omega
    · rintro ⟨i, j, -, h⟩
      exact h (cl n hn j i)
    · obtain ⟨v', ⟨i, w, g1, -⟩, -⟩ := bloc_go (H' := Un) (p := ![0, 1, 2]) (δ := 0) (v := Sq rule κ s15 n) (by decide)
        (fun i => by rw [add_zero]; congr 1; fin_cases i <;> rfl) (sq_safe hs _).1
        (fun j y hy => ⟨fun _ => trivial, fun _ => hd.has (cl _ hn) j hy⟩) (moves n (by omega))
      have g2 := rdec_dc (rule := rule) (fun _ => κ) (Sq rule κ s15 n) i
      rw [tri_none ho (sq_safe hs _).1 ht] at g2
      unfold rd at g1
      rw [g2] at g1; cases g1
  have near : ∀ r, al r b - 110 ≤ al r (Sq rule κ s15 e 0) ∧ al r (Sq rule κ s15 e 0) ≤ al r b + 110 := fun r => by
    have g := e3 (e + 1) (by omega) (by omega)
    push Not at g
    obtain ⟨i, g⟩ := g
    have g1 := al_hex g r
    have g2 := al_hex (bsteps (rule := rule) (K := fun _ => κ) (H := tA.Has) s15 i e 1) r
    have g3 := al_hex (cl e le_rfl i 0) r
    unfold Sq at *
    push_cast at g2; omega
  have hT := all_turn L ho R (fun r => by have := near r; have := hbal r; omega)
    (fun r r' => by have := near r'; have := hbal r'; have := s15_al r; omega)
    (fun r r' => by have := near r'; have := hbal r'; have := s15_al r; omega)
  have h0e : ∀ n i r, al r (s15 0) - n - 2 ≤ al r (Sq rule κ s15 n i) ∧ al r (Sq rule κ s15 n i) ≤ al r (s15 0) + n + 2 :=
    fun n i r => by
      have g1 := al_hex (bsteps (rule := rule) (K := fun _ => κ) (H := tA.Has) s15 i 0 n) r
      have g2 : _ ∧ al r (sq' rule (fun _ => κ) tA.Has s15 0 i) ≤ _ := al_hex (cl0 i 0) r
      have g3 : al r (s15 0) - 2 ≤ al r (sq' rule (fun _ => κ) tA.Has s15 0 i) := (al_hex (cl0 i 0) r).1
      rw [zero_add] at g1
      unfold Sq; omega
  have a4 : al 0 (s15 0) = 14999998 := by show (sh .L 0 + ((15000000, 15000000) : Node)).1 = _; unfold sh; norm_num
  have a5 : al 0 b = 20000000 ∨ al 0 b = 25000000 := by rcases hb with rfl | rfl <;> simp [al]
  have he12 : 12 ≤ e := by
    have := h0e e 0 0
    have := near 0
    omega
  obtain ⟨s, τ, -, -, g⟩ := line L ho hs (Nat.zero_le 12) (fun n _ h => R.go n (by omega)) (fun n _ h => cl n (by omega))
    (fun n _ h r => by have := h0e n 0 r; have := s15_al r; omega)
    fun n _ h => R.cm n (by omega) fun r => by have := h0e n 0 r; have := s15_al r; omega
  obtain ⟨i, hi, p, hp⟩ := g (by omega)
  rw [zero_add] at hp
  have pal : ∀ r, al r (s15 0) - 20 ≤ al r p ∧ al r p ≤ al r (s15 0) + 20 := fun r => by
    have g1 := al_hex (hp.hex (L.near s) 0) r
    have g2 := h0e i 0 r
    omega
  have hin : i ≤ n1 := by omega
  obtain ⟨π, hπ, g⟩ := hp.symm
  have g' : Safe tA.Has (bT bs s p) := hp.safe (sq_safe hs _)
  have av := closes L ho hT s (p := p) (fun r => by have := pal r; have := s15_al r; omega)
    (by have := pal (s + 1); have := s15_al (s + 1); omega) (n1 - i)
  obtain ⟨j, rfl⟩ := perm_onto π hπ i1
  have h5 := sq_perm (κ := κ) ho (sq_safe hs i) g' hπ g (n1 - i) j
  rw [← sq_split, show i + (n1 - i) = n1 by omega, h1] at h5
  rcases hb with rfl | rfl
  · exact (av j).1 h5
  · exact (av j).2 h5

end Solver

/-! ## The tables whose motion does not rise have three lanes -/

section Table
variable {M : Sh → Fin 3} {κ : ZMod 6}

/-- From shape `σ`, turned by `r`, every way of moving on leads within `f` moves to one of the shapes in `b`. All rotations are
`-c`; an entry `7` of the table is open. -/
def hitb (M : Sh → Fin 3) (tab : ℕ → ℕ) (c : ℕ) (b : Sh → ℕ → Bool) : ℕ → Sh → ℕ → Bool
  | 0, σ, r => b σ r
  | f + 1, σ, r => b σ r || match mv2 σ (M σ) (lk tab σ ((r + c) % 6)) with
    | some m => hitb M tab c b f m.s ((r + m.dr) % 6)
    | none => [0, 1, 2, 3].all fun v => match mv2 σ (M σ) v with
      | none => true
      | some m => hitb M tab c b f m.s ((r + m.dr) % 6)

/-- After `n` moves the shape `σ`, turned by `r`, is back, moved by `v`. -/
def cycb (M : Sh → Fin 3) (tab : ℕ → ℕ) (c : ℕ) (σ : Sh) (r n : ℕ) (v : Node) : Bool :=
  match go M tab n ⟨σ, r, (r + c) % 6, (r + c) % 6, (r + c) % 6, 0, 0⟩ with
  | none => false
  | some S => (decide (S.s = σ) && Nat.beq S.r r) && (decide (S.x = v.1) && decide (S.y = v.2))

/-- **A case tree for the choices that are left**: `p t`: the table is refuted by the tree `t` of `OneColourAlone.lean`; `d` is
the branching `b` of that file; `h c σ₀ r₀ n₀ …`: for the rotations `-c` the table has the three lanes with these shapes,
rotations and periods. -/
inductive Tl
  | p (t : Ct)
  | d (q n : ℕ) (t0 t1 t2 t3 : Tl)
  | h (c : ℕ) (σ0 : Sh) (r0 n0 : ℕ) (σ1 : Sh) (r1 n1 : ℕ) (σ2 : Sh) (r2 n2 : ℕ)

/-- The check of such a tree. -/
def ckl (M : Sh → Fin 3) : Tl → (ℕ → ℕ) → Bool
  | .p t, tab => ck M t tab
  | .d q n t0 t1 t2 t3, tab => stq q fun S0 => match go M tab n S0 with
    | none => false
    | some S =>
      (((mv2 S.s (M S.s) 0).isNone || ckl M t0 (st1 tab (en S.s (pk (M S.s) S.k0 S.k1 S.k2)) 0)) &&
      ((mv2 S.s (M S.s) 1).isNone || ckl M t1 (st1 tab (en S.s (pk (M S.s) S.k0 S.k1 S.k2)) 1))) &&
      (((mv2 S.s (M S.s) 2).isNone || ckl M t2 (st1 tab (en S.s (pk (M S.s) S.k0 S.k1 S.k2)) 2)) &&
      ((mv2 S.s (M S.s) 3).isNone || ckl M t3 (st1 tab (en S.s (pk (M S.s) S.k0 S.k1 S.k2)) 3)))
  | .h c σ0 r0 n0 σ1 r1 n1 σ2 r2 n2, tab =>
    (((Nat.blt r0 6 && Nat.blt r1 6) && (Nat.blt r2 6 && (Nat.blt 0 n0 && Nat.blt 0 n1))) &&
      ((Nat.blt 0 n2 && Nat.blt n0 13) && (Nat.blt n1 13 && Nat.blt n2 13))) &&
    ((cycb M tab c σ0 r0 n0 (-1, 0) && (cycb M tab c σ1 r1 n1 (1, -1) && cycb M tab c σ2 r2 n2 (0, 1))) &&
    [Sh.A, Sh.C, Sh.L, Sh.B].all fun σ => [0, 1, 2, 3, 4, 5].all fun r => hitb M tab c (fun σ r =>
      (decide (σ = σ0) && Nat.beq r r0) || ((decide (σ = σ1) && Nat.beq r r1) || (decide (σ = σ2) && Nat.beq r r2))) 12 σ r)

theorem mv2_free {σ : Sh} {j : Fin 3} {v : ℕ} {m : Mo} (h : mv2 σ j v = some m) (l : Fin 3) :
    sh σ l ≠ sh σ j + dirVec (m.e : ZMod 6) := by
  have hv := mv2_lt h
  revert l
  interval_cases v <;> cases σ <;> fin_cases j <;>
    first
      | (cases h; done)
      | (obtain rfl := Option.some.inj h; decide)

/-- A move that the rule gives is carried out. -/
theorem cor_go {K : Fin 3 → ZMod 6} {S : St} {u : Fin 3 → Node} (h : Cor K 0 S u) {v : ℕ} {m : Mo}
    (h1 : mv2 S.s (M S.s) v = some m)
    (h2 : rel rule S.s (M S.s) ((pk (M S.s) S.k0 S.k1 S.k2 : ℕ) : ZMod 6) = some (m.e : ZMod 6)) :
    ∃ u', Go rule K Un u u' ∧ Cor K 0 (nx m S id) u' := by
  obtain ⟨g1, g2, p, hp, g3⟩ := h
  have hdc := dc_pl (rule := rule) (K := K) hp (fun j => (g3 j).1) (j := M S.s)
    (ρ := ((pk (M S.s) S.k0 S.k1 S.k2 : ℕ) : ZMod 6)) (by rw [(g3 _).2, sub_zero])
  rw [h2] at hdc
  have fr := mv2_free h1
  generalize M S.s = j at *
  have hdc : dc rule K u (p j) = some ((S.r : ZMod 6) + m.e) := hdc
  have tgt : u (p j) + dirVec ((S.r : ZMod 6) + m.e) =
      ((S.x, S.y) : Node) + R (S.r : ZMod 6) (sh S.s j + dirVec (m.e : ZMod 6)) := by
    rw [(g3 j).1, R_add, R_dir]; unfold pl; rw [add_assoc]
  refine ⟨Function.update u (p j) (u (p j) + dirVec ((S.r : ZMod 6) + m.e)), ⟨p j, _, ?_, fun l hl => ?_, rfl⟩, ?_⟩
  · unfold rd; rw [rdec_dc, hdc]
  · obtain ⟨l, rfl⟩ := perm_onto p hp l
    rw [tgt, (g3 l).1] at hl
    unfold pl at hl
    exact fr l ((R_inj _).1 (add_left_cancel hl))
  · have hnew : ∀ l, Function.update u (p j) (u (p j) + dirVec ((S.r : ZMod 6) + m.e)) (p l) =
        pl (S.x, S.y) (S.r : ZMod 6) (upd (sh S.s) j (m.e : ZMod 6)) l := by
      intro l
      by_cases hl : l = j
      · subst hl
        rw [Function.update_self, tgt]; unfold pl upd; rw [Function.update_self]
      · rw [Function.update_of_ne fun e => hl (perm_inj p hp _ _ e), (g3 l).1]
        unfold pl upd; rw [Function.update_of_ne hl]
    obtain ⟨hi, hg⟩ := mv2_next h1
    have lt : ∀ a : ℕ, a % 6 < 6 := fun a => Nat.mod_lt _ (by decide)
    have hpk : ∀ l, pk l (nx m S id).k0 (nx m S id).k1 (nx m S id).k2 = (pk (m.i l) S.k0 S.k1 S.k2 + m.dr) % 6 := by
      intro l
      unfold nx
      simp only [fz_eq, id]
      fin_cases l <;> rfl
    have hr : (nx m S id).r = (S.r + m.dr) % 6 := by unfold nx; simp only [fz_eq, id]
    have hs : (nx m S id).s = m.s := by unfold nx; simp only [fz_eq, id]
    have hxy : (((nx m S id).x, (nx m S id).y) : Node) = (S.x, S.y) + R (S.r : ZMod 6) (m.dx, m.dy) := by
      rw [← ro_eq g1]; unfold nx; simp only [fz_eq, id]; rfl
    refine ⟨by rw [hr]; exact lt _, fun l => by rw [hpk]; exact lt _, _, perm_comp p hp m.i hi, fun l => ⟨?_, ?_⟩⟩
    · rw [hnew, hxy, hr, hs, ZMod.natCast_mod, Nat.cast_add]
      unfold pl
      rw [← hg l, R_add, R_mul, add_assoc]
    · rw [(g3 (m.i l)).2, hpk, hr, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add]; ring

theorem cor_inj {K : Fin 3 → ZMod 6} {S : St} {u : Fin 3 → Node} (h : Cor K 0 S u) : Function.Injective u := by
  obtain ⟨-, -, p, hp, g⟩ := h
  intro a b hab
  obtain ⟨a, rfl⟩ := perm_onto p hp a
  obtain ⟨b, rfl⟩ := perm_onto p hp b
  rw [(g a).1, (g b).1] at hab
  exact congrArg p (sh_inj _ ((R_inj _).1 (add_left_cancel hab)))

/-- The motion in the plane follows the table. -/
theorem go_un (ho : OneEnabled rule) {K : Fin 3 → ZMod 6} {tab : ℕ → ℕ} (ht : Fits rule M tab) : ∀ (n : ℕ) {S S' : St}
    {u : Fin 3 → Node}, Cor K 0 S u → go M tab n S = some S' → Cor K 0 S' (sq' rule K Un u n)
  | 0, S, S', u, h, e => by cases e; exact h
  | n + 1, S, S', u, h, e => by
    unfold go at e
    cases hm : mv2 S.s (M S.s) (lk tab S.s (pk (M S.s) S.k0 S.k1 S.k2)) with
    | none => rw [hm] at e; cases e
    | some m =>
      rw [hm] at e
      dsimp only at e
      rw [nx_eq] at e
      obtain ⟨u', g1, g2⟩ := cor_go (rule := rule) h hm (ht _ _ (h.2.1 _) _ hm)
      have := go_un ho ht n g2 e
      rw [show n + 1 = 1 + n by omega, bsq_add]
      have e1 : sq' rule K Un u 1 = u' := nxt_go ho ⟨cor_inj h, fun _ => trivial⟩ g1
      rw [e1]; exact this

/-- For equal rotations the numbers `k0`, `k1`, `k2` are determined by the rotation of the shape. -/
theorem cor_pk {c : ℕ} {S : St} {u : Fin 3 → Node} (h : Cor (fun _ => -(c : ZMod 6)) 0 S u) (j : Fin 3) :
    pk j S.k0 S.k1 S.k2 = (S.r + c) % 6 := by
  obtain ⟨-, h2, p, -, h3⟩ := h
  have h4 := (h3 j).2
  rw [sub_zero] at h4
  have h5 : ((pk j S.k0 S.k1 S.k2 : ℕ) : ZMod 6) = ((S.r + c : ℕ) : ZMod 6) := by
    rw [Nat.cast_add]
    have := congrArg (fun z => (S.r : ZMod 6) - z) h4
    simp only [sub_neg_eq_add, sub_sub_cancel] at this
    exact this.symm
  have h6 := (ZMod.natCast_eq_natCast_iff' _ _ 6).1 h5
  rwa [Nat.mod_eq_of_lt (h2 j)] at h6

/-- Every calm configuration is one of the four shapes, also for the equal rotations `-c`. -/
theorem cor_ex (c : ℕ) {u : Fin 3 → Node} (hu : Function.Injective u) (hc : Calm u) :
    ∃ S, Cor (fun _ => -(c : ZMod 6)) 0 S u := by
  obtain ⟨S, h1, -, p, hp, h3⟩ := shape_ex hu hc
  have lt : (S.r + c) % 6 < 6 := Nat.mod_lt _ (by decide)
  have hk : ∀ j : Fin 3, pk j ((S.r + c) % 6) ((S.r + c) % 6) ((S.r + c) % 6) = (S.r + c) % 6 := fun j => by
    fin_cases j <;> rfl
  refine ⟨⟨S.s, S.r, (S.r + c) % 6, (S.r + c) % 6, (S.r + c) % 6, S.x, S.y⟩, h1, fun j => by rw [hk]; exact lt, p, hp,
    fun j => ⟨(h3 j).1, ?_⟩⟩
  dsimp only
  rw [hk, ZMod.natCast_mod, Nat.cast_add]; ring

theorem hit_ok (hM : Mvs rule M) {tab : ℕ → ℕ} (ht : Fits rule M tab) {c : ℕ} {b : Sh → ℕ → Bool} : ∀ (f : ℕ)
    {w : ℕ → Fin 3 → Node} {S : St}, Cor (fun _ => -(c : ZMod 6)) 0 S (w 0) → hitb M tab c b f S.s S.r = true →
    (∀ i < f, Go rule (fun _ => -(c : ZMod 6)) Un (w i) (w (i + 1))) → (∀ i ≤ f, Calm (w i)) →
    ∃ i ≤ f, ∃ S', Cor (fun _ => -(c : ZMod 6)) 0 S' (w i) ∧ b S'.s S'.r = true
  | 0, w, S, h, hb, _, _ => ⟨0, le_rfl, S, h, hb⟩
  | f + 1, w, S, h, hb, hg, hc => by
    unfold hitb at hb
    rw [Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · exact ⟨0, Nat.zero_le _, S, h, hb⟩
    obtain ⟨i, z, g1, g2, g3⟩ := hg 0 (Nat.succ_pos f)
    unfold rd at g1
    rw [rdec_dc] at g1
    cases hd : dc rule (fun _ => -(c : ZMod 6)) (w 0) i with
    | none => rw [hd] at g1; cases g1
    | some d =>
      rw [hd] at g1; cases g1
      obtain ⟨v, m, a1, a2, a3, -⟩ := cor_move hM h hd g2 (by rw [← g3]; exact hc 1 (by omega))
      rw [← g3] at a3
      have hr : (nx m S id).r = (S.r + m.dr) % 6 := by unfold nx; simp only [fz_eq, id]
      have hs : (nx m S id).s = m.s := by unfold nx; simp only [fz_eq, id]
      have hh : hitb M tab c b f m.s ((S.r + m.dr) % 6) = true := by
        rw [← cor_pk h (M S.s)] at hb
        cases hm : mv2 S.s (M S.s) (lk tab S.s (pk (M S.s) S.k0 S.k1 S.k2)) with
        | some m' =>
          rw [hm] at hb
          rw [(fits_eq ht (h.2.1 _) a1 a2 hm).2]; exact hb
        | none =>
          rw [hm] at hb
          have hv := mv2_lt a1
          have := List.all_eq_true.1 hb v (by interval_cases v <;> simp)
          rw [a1] at this; exact this
      obtain ⟨i, hi, S', b1, b2⟩ := hit_ok hM ht f (w := fun i => w (i + 1)) (S := nx m S id) a3 (by rw [hr, hs]; exact hh)
        (fun i hi => hg (i + 1) (by omega)) fun i hi => hc (i + 1) (by omega)
      exact ⟨i + 1, by omega, S', b1, b2⟩

/-- The shape `σ`, turned by `r`. -/
def shr (σ : Sh) (r : ℕ) : Fin 3 → Node := fun i => R (r : ZMod 6) (sh σ i)

theorem cor_at {K : Fin 3 → ZMod 6} {S : St} {u : Fin 3 → Node} (h : Cor K 0 S u) : At (shr S.s S.r) (S.x, S.y) u := by
  obtain ⟨-, -, p, hp, h3⟩ := h
  obtain ⟨g, hg, hgi⟩ := perm_inv p hp
  refine ⟨g, hg, fun j => ?_⟩
  have := (h3 (g j)).1
  rw [hgi] at this
  rw [this]; unfold pl shr; rw [add_comm]

theorem cyc_ok (ho : OneEnabled rule) {tab : ℕ → ℕ} (ht : Fits rule M tab) {c : ℕ} {σ : Sh} {r n : ℕ} {v : Node}
    (hr : r < 6) (h : cycb M tab c σ r n v = true) :
    At (shr σ r) v (sq' rule (fun _ => -(c : ZMod 6)) Un (shr σ r) n) := by
  have lt : (r + c) % 6 < 6 := Nat.mod_lt _ (by decide)
  have hk : ∀ j : Fin 3, pk j ((r + c) % 6) ((r + c) % 6) ((r + c) % 6) = (r + c) % 6 := fun j => by
    fin_cases j <;> rfl
  have h0 : Cor (fun _ => -(c : ZMod 6)) 0 ⟨σ, r, (r + c) % 6, (r + c) % 6, (r + c) % 6, 0, 0⟩ (shr σ r) := by
    refine ⟨hr, fun j => by rw [hk]; exact lt, ![0, 1, 2], by decide, fun j => ⟨?_, ?_⟩⟩
    · have e : (![0, 1, 2] : Fin 3 → Fin 3) j = j := by fin_cases j <;> rfl
      rw [e]; unfold pl shr; exact (zero_add _).symm
    · dsimp only
      rw [hk, ZMod.natCast_mod, Nat.cast_add]; ring
  unfold cycb at h
  cases hg : go M tab n ⟨σ, r, (r + c) % 6, (r + c) % 6, (r + c) % 6, 0, 0⟩ with
  | none => rw [hg] at h; cases h
  | some S =>
    rw [hg] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have := cor_at (go_un ho ht n h0 hg)
    rw [h1, Nat.eq_of_beq_eq_true h2, h3, h4] at this
    exact this

/-- **The check is sound**: a rule with this mover choice, which solves every instance, has three lanes for some equal
rotations. -/
theorem ckl_sound (hM : Mvs rule M) : ∀ (t : Tl) (tab : ℕ → ℕ), Fits rule M tab → ckl M t tab = true →
    ∃ κ bs q, Lanes rule κ bs q
  | .p t, tab, ht, h => (ck_sound hM t tab ht h).elim
  | .d q n t0 t1 t2 t3, tab, ht, h => by
    obtain ⟨S0, e, K, w, hw, h0⟩ := start_ex hM q
    unfold ckl at h
    rw [e] at h
    cases h1 : go M tab n S0 with
    | none => rw [h1] at h; cases h
    | some S =>
      rw [h1] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨g0, g1⟩, g2, g3⟩ := h
      have c1 := go_ok hM hw ht n h0 h1
      obtain ⟨v, m, a1, a2, -⟩ := walk_move hM hw c1
      have hset := ht.set hM.line (c1.2.1 (M S.s)) a1 a2
      have hu : ∃ m', mv2 S.s (M S.s) (if S.s = .L ∧ 3 ≤ pk (M S.s) S.k0 S.k1 S.k2 then flip4 v else v) = some m' := by
        split_ifs with hc
        · rw [hc.1, hM.line, mv2_line] at a1 ⊢
          obtain ⟨m', h, -⟩ := opt_flip a1
          exact ⟨m', h⟩
        · exact ⟨m, a1⟩
      generalize (if S.s = .L ∧ 3 ≤ pk (M S.s) S.k0 S.k1 S.k2 then flip4 v else v) = u at hset hu
      obtain ⟨m', hu⟩ := hu
      have := mv2_lt hu
      interval_cases u
      · exact g0.elim (fun g => by rw [g] at hu; cases hu) (ckl_sound hM t0 _ hset)
      · exact g1.elim (fun g => by rw [g] at hu; cases hu) (ckl_sound hM t1 _ hset)
      · exact g2.elim (fun g => by rw [g] at hu; cases hu) (ckl_sound hM t2 _ hset)
      · exact g3.elim (fun g => by rw [g] at hu; cases hu) (ckl_sound hM t3 _ hset)
  | .h c σ0 r0 n0 σ1 r1 n1 σ2 r2 n2, tab, ht, h => by
    unfold ckl at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨a0, a1⟩, a2, a3, a4⟩, ⟨a5, a6⟩, a7, a8⟩, ⟨b0, b1, b2⟩, hh⟩ := h
    have a0 : r0 < 6 := Nat.le_of_ble_eq_true a0
    have a1 : r1 < 6 := Nat.le_of_ble_eq_true a1
    have a2 : r2 < 6 := Nat.le_of_ble_eq_true a2
    have a3 : 0 < n0 := Nat.le_of_ble_eq_true a3
    have a4 : 0 < n1 := Nat.le_of_ble_eq_true a4
    have a5 : 0 < n2 := Nat.le_of_ble_eq_true a5
    have a6 : n0 < 13 := Nat.le_of_ble_eq_true a6
    have a7 : n1 < 13 := Nat.le_of_ble_eq_true a7
    have a8 : n2 < 13 := Nat.le_of_ble_eq_true a8
    have hx : ∀ σ i, Hex 2 (sh σ i) := by intro σ; cases σ <;> decide
    refine ⟨-(c : ZMod 6), ![shr σ0 r0, shr σ1 r1, shr σ2 r2], ![n0, n1, n2], ⟨fun s i => ?_, fun s => ?_, fun s => ?_,
      fun s => ?_, fun s => ?_, fun w hg hc => ?_⟩⟩
    · fin_cases s <;> exact R_hex (hx _ i) _
    · fin_cases s <;> exact fun a b hab => sh_inj _ ((R_inj _).1 hab)
    · fin_cases s
      · exact a3
      · exact a4
      · exact a5
    · fin_cases s
      · exact Nat.le_of_lt_succ a6
      · exact Nat.le_of_lt_succ a7
      · exact Nat.le_of_lt_succ a8
    · fin_cases s
      · exact cyc_ok hM.one ht a0 b0
      · exact cyc_ok hM.one ht a1 b1
      · exact cyc_ok hM.one ht a2 b2
    · obtain ⟨S, hS⟩ := cor_ex c (hc 0 (by omega)).1 (hc 0 (by omega)).2
      have hr := hS.1
      obtain ⟨i, hi, S', g1, g2⟩ := hit_ok hM ht 12 hS
        (List.all_eq_true.1 (List.all_eq_true.1 hh S.s (sh_all _)) S.r (by
          generalize S.r = r at hr
          interval_cases r <;> simp)) hg fun i hi => (hc i hi).2
      have g3 := cor_at g1
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at g2
      rcases g2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, Nat.eq_of_beq_eq_true e2] at g3
      · exact ⟨i, hi, 0, _, g3⟩
      · exact ⟨i, hi, 1, _, g3⟩
      · exact ⟨i, hi, 2, _, g3⟩

end Table

/-! ## The case trees

The trees were found by a program outside Lean; `ckl` checks them. `u…` and `v…` are parts that occur several times. -/

namespace Trees
open Ct Tl

def u0 : Ct := (b 35 1 (l 84 0 3) z z z)
def u1 : Ct := (b 14 1 (l 210 0 3) z z z)
def v2 : Tl := (p (b 28 1 (l 42 0 3) z z z))
def v3 : Tl := (h 0 .C 5 3 .C 1 3 .C 3 3)
def v4 : Tl := (p (b 7 1 (l 168 0 3) z z z))
def v5 : Tl := (p (b 0 1 (l 0 0 3) z z z))
def v6 : Tl := (h 1 .C 5 3 .C 1 3 .C 3 3)
def v7 : Tl := (p (b 0 1 (l 126 0 3) z z z))

/-- The case tree for the movers 020 of the shapes `A`, `C`, `B`. -/
def t020 : Tl :=
  (d 216 0 (d 252 0 (d 288 0 (d 324 0 (d 360 0 (d 396 0 (d 0 0 (d 18 1 (d 19 1 (d 20 1 (d 0 1 (d 22 1 (d 23 1 (d 6 0 (p (b 12
  0 (r (-5) 5 [0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 13, 8, 12, 22, 12, 0, 0, 7, 6, 11, 6, 4, 6, 11]) u0 (r 5 10 [0, 0, 0, 0, 0, 0, 0,
  0, 8, 13, 8, 0, 22, 12, 0, 0, 7, 12, 11, 6, 4, 6, 11, 6]) u1)) v2 (d 12 0 v3 (p u0) (p (r 10 5 [0, 0, 0, 0, 0, 0, 0, 8, 13,
  8, 0, 0, 12, 0, 0, 7, 12, 22, 6, 4, 6, 11, 6, 11])) (p u1)) v4) (p (g 23 1)) (p z) (p z)) (p (g 22 1)) (p z) (p z)) (p (g 0
  1)) (p z) (p z)) (p (g 20 1)) (p z) (p z)) (p (g 19 1)) (p z) (p z)) (p (g 18 1)) (p z) (p z)) v5 (d 0 1 (d 1 1 (d 2 1 (d 3
  1 (d 4 1 (d 5 1 (d 6 0 (d 12 0 (p (r (-10) (-5) [0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 8, 13, 7, 12, 22, 12, 0, 0, 11, 6, 11, 6, 4,
  6])) (p u0) v6 (p u1)) v2 (p (b 12 0 (r (-5) (-10) [0, 0, 0, 0, 0, 0, 13, 8, 0, 0, 0, 8, 0, 7, 12, 22, 12, 0, 6, 11, 6, 11,
  6, 4]) u0 (r 5 (-5) [0, 0, 0, 0, 0, 0, 8, 13, 8, 0, 0, 0, 0, 0, 7, 12, 22, 12, 4, 6, 11, 6, 11, 6]) u1)) v4) (p (g 5 1)) (p
  z) (p z)) (p (g 4 1)) (p z) (p z)) (p (g 3 1)) (p z) (p z)) (p (g 2 1)) (p z) (p z)) (p (g 1 1)) (p z) (p z)) (p (g 0 1)) (p
  z) (p z)) v7) (p z) (p z) (p z)) (p z) (p z) (p z)) (p z) (p z) (p z)) (p z) (p z) (p z)) (p z) (p z) (p z)) (p z) (p z) (p
  z))

def v8 : Tl := (h 1 .A 1 3 .A 3 3 .A 5 3)
def v9 : Tl := (h 0 .A 1 3 .A 3 3 .A 5 3)

/-- The case tree for the movers 202 of the shapes `A`, `C`, `B`. -/
def t202 : Tl :=
  (d 216 0 (d 217 0 (d 218 0 (d 219 0 (d 220 0 (d 221 0 (d 0 0 v7 (d 0 1 (d 1 1 (d 2 1 (d 3 1 (d 4 1 (d 5 1 (d 6 0 v4 (p (b 12
  0 u1 (r (-10) (-5) [8, 13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 12, 22, 12, 4, 6, 11, 6, 11, 6]) u0 (r (-5) 5 [13, 8, 0,
  0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 12, 22, 12, 7, 6, 11, 6, 11, 6, 4]))) v2 (d 12 0 (p u1) v8 (p u0) (p (r 5 10 [8, 0, 0, 0,
  8, 13, 0, 0, 0, 0, 0, 0, 0, 12, 22, 12, 7, 0, 11, 6, 11, 6, 4, 6])))) (p (g 5 1)) (p z) (p z)) (p (g 4 1)) (p z) (p z)) (p
  (g 3 1)) (p z) (p z)) (p (g 2 1)) (p z) (p z)) (p (g 1 1)) (p z) (p z)) (p (g 0 1)) (p z) (p z)) v5 (d 18 1 (d 19 1 (d 20 1
  (d 0 1 (d 22 1 (d 23 1 (d 6 0 v4 (d 12 0 (p u1) (p (r (-5) (-10) [0, 8, 13, 8, 0, 0, 0, 0, 0, 0, 0, 0, 12, 7, 0, 0, 12, 22,
  6, 4, 6, 11, 6, 11])) (p u0) v9) v2 (p (b 12 0 u1 (r 5 (-5) [0, 0, 8, 13, 8, 0, 0, 0, 0, 0, 0, 0, 22, 12, 7, 0, 0, 12, 11,
  6, 4, 6, 11, 6]) u0 (r 10 5 [0, 0, 0, 8, 13, 8, 0, 0, 0, 0, 0, 0, 12, 22, 12, 7, 0, 0, 6, 11, 6, 4, 6, 11])))) (p (g 23 1))
  (p z) (p z)) (p (g 22 1)) (p z) (p z)) (p (g 0 1)) (p z) (p z)) (p (g 20 1)) (p z) (p z)) (p (g 19 1)) (p z) (p z)) (p (g 18
  1)) (p z) (p z))) (p z) (p z) (p z)) (p z) (p z) (p z)) (p z) (p z) (p z)) (p z) (p z) (p z)) (p z) (p z) (p z)) (p z) (p z)
  (p z))

def v10 : Tl :=
  (d 0 0 (d 18 1 (d 19 1 (d 20 1 (d 0 1 (d 22 1 (d 23 1 (d 6 0 (p (b 12 0 (r (-5) 5 [0, 0, 0, 0, 0, 0, 0, 6, 11, 8, 19, 19,
  12, 28, 23, 0, 1, 11, 6, 17, 17, 4, 10, 15]) (b 12 1 (r (-5) 5 [0, 0, 29, 0, 0, 0, 0, 6, 11, 8, 19, 20, 12, 28, 23, 0, 1,
  12, 6, 17, 17, 4, 10, 16]) (l 12 0 2) z z) (r 5 10 [0, 0, 0, 0, 0, 0, 6, 11, 8, 19, 19, 0, 28, 23, 0, 1, 11, 12, 17, 17, 4,
  10, 15, 6]) (b 12 1 (r 5 10 [0, 0, 0, 0, 0, 3, 6, 11, 9, 19, 19, 0, 28, 23, 1, 1, 11, 12, 17, 17, 5, 10, 15, 6]) (l 30 0 2)
  z z))) (p (b 6 1 (b 12 0 (r (-5) 5 [0, 24, 0, 0, 0, 0, 0, 6, 11, 8, 20, 19, 12, 28, 23, 0, 2, 11, 6, 17, 17, 4, 11, 15]) (b
  12 1 (r (-5) 5 [0, 24, 29, 0, 0, 0, 0, 6, 11, 8, 20, 20, 12, 28, 23, 0, 2, 12, 6, 17, 17, 4, 11, 16]) (l 12 0 2) z z) (r 5
  10 [0, 29, 0, 0, 0, 0, 6, 11, 8, 19, 20, 0, 28, 23, 0, 1, 12, 12, 17, 17, 4, 10, 16, 6]) (b 12 1 (r 5 10 [0, 29, 0, 0, 0, 3,
  6, 11, 9, 19, 20, 0, 28, 23, 1, 1, 12, 12, 17, 17, 5, 10, 16, 6]) (l 30 0 2) z z)) (l 6 0 2) z z)) (d 12 0 v3 (d 12 1 (h 0
  .A 2 4 .C 1 3 .C 3 3) (p (l 12 0 2)) (p z) (p z)) (p (r 10 5 [0, 0, 0, 0, 0, 0, 11, 8, 19, 19, 0, 6, 23, 0, 1, 11, 12, 28,
  17, 4, 10, 15, 6, 17])) (p (b 12 1 (r 10 5 [0, 0, 0, 0, 0, 24, 11, 8, 20, 19, 0, 6, 23, 0, 2, 11, 12, 28, 17, 4, 11, 15, 6,
  17]) (l 30 0 2) z z))) (d 6 1 (d 12 0 (h 0 .C 5 3 .A 4 4 .C 3 3) (d 12 1 (h 0 .A 2 4 .A 4 4 .C 3 3) (p (l 12 0 2)) (p z) (p
  z)) (p (r 10 5 [0, 0, 0, 0, 3, 0, 11, 9, 19, 19, 0, 6, 23, 1, 1, 11, 12, 28, 17, 5, 10, 15, 6, 17])) (p (b 12 1 (r 10 5 [0,
  0, 0, 0, 3, 24, 11, 9, 20, 19, 0, 6, 23, 1, 2, 11, 12, 28, 17, 5, 11, 15, 6, 17]) (l 30 0 2) z z))) (p (l 24 0 2)) (p z) (p
  z))) (p (g 23 1)) (p z) (p z)) (p (g 22 1)) (p z) (p z)) (p (g 0 1)) (p z) (p z)) (p (g 20 1)) (p z) (p z)) (p (g 19 1)) (p
  z) (p z)) (p (g 18 1)) (p z) (p z)) (d 0 1 (d 18 2 (d 19 2 (d 20 2 (d 0 2 (d 22 2 (d 23 2 (d 6 0 (p (b 12 0 (r (-5) 5 [3, 0,
  0, 0, 0, 0, 0, 6, 11, 9, 19, 19, 12, 28, 23, 1, 1, 11, 6, 17, 17, 5, 10, 15]) (b 12 1 (r (-5) 5 [3, 0, 29, 0, 0, 0, 0, 6,
  11, 9, 19, 20, 12, 28, 23, 1, 1, 12, 6, 17, 17, 5, 10, 16]) (l 12 0 2) z z) (r 5 10 [24, 0, 0, 0, 0, 0, 6, 11, 8, 20, 19, 0,
  28, 23, 0, 2, 11, 12, 17, 17, 4, 11, 15, 6]) (b 12 1 (r 5 10 [24, 0, 0, 0, 0, 3, 6, 11, 9, 20, 19, 0, 28, 23, 1, 2, 11, 12,
  17, 17, 5, 11, 15, 6]) (l 30 0 2) z z))) (p (b 6 1 (b 12 0 (r (-5) 5 [3, 24, 0, 0, 0, 0, 0, 6, 11, 9, 20, 19, 12, 28, 23, 1,
  2, 11, 6, 17, 17, 5, 11, 15]) (b 12 1 (r (-5) 5 [3, 24, 29, 0, 0, 0, 0, 6, 11, 9, 20, 20, 12, 28, 23, 1, 2, 12, 6, 17, 17,
  5, 11, 16]) (l 12 0 2) z z) (r 5 10 [24, 29, 0, 0, 0, 0, 6, 11, 8, 20, 20, 0, 28, 23, 0, 2, 12, 12, 17, 17, 4, 11, 16, 6])
  (b 12 1 (r 5 10 [24, 29, 0, 0, 0, 3, 6, 11, 9, 20, 20, 0, 28, 23, 1, 2, 12, 12, 17, 17, 5, 11, 16, 6]) (l 30 0 2) z z)) (l 6
  0 2) z z)) (d 12 0 (h 0 .C 5 3 .C 1 3 .A 0 4) (d 12 1 (h 0 .A 2 4 .C 1 3 .A 0 4) (p (l 12 0 2)) (p z) (p z)) (p (r 10 5 [29,
  0, 0, 0, 0, 0, 11, 8, 19, 20, 0, 6, 23, 0, 1, 12, 12, 28, 17, 4, 10, 16, 6, 17])) (p (b 12 1 (r 10 5 [29, 0, 0, 0, 0, 24,
  11, 8, 20, 20, 0, 6, 23, 0, 2, 12, 12, 28, 17, 4, 11, 16, 6, 17]) (l 30 0 2) z z))) (d 6 1 (d 12 0 (h 0 .C 5 3 .A 4 4 .A 0
  4) (d 12 1 (h 0 .A 2 4 .A 4 4 .A 0 4) (p (l 12 0 2)) (p z) (p z)) (p (r 10 5 [29, 0, 0, 0, 3, 0, 11, 9, 19, 20, 0, 6, 23, 1,
  1, 12, 12, 28, 17, 5, 10, 16, 6, 17])) (p (b 12 1 (r 10 5 [29, 0, 0, 0, 3, 24, 11, 9, 20, 20, 0, 6, 23, 1, 2, 12, 12, 28,
  17, 5, 11, 16, 6, 17]) (l 30 0 2) z z))) (p (l 24 0 2)) (p z) (p z))) (p (g 23 2)) (p z) (p z)) (p (g 22 2)) (p z) (p z)) (p
  (g 0 2)) (p z) (p z)) (p (g 20 2)) (p z) (p z)) (p (g 19 2)) (p z) (p z)) (p (g 18 2)) (p z) (p z)) (p (l 0 0 2)) (p z) (p
  z)) (d 0 1 (d 1 1 (d 2 1 (d 3 1 (d 4 1 (d 5 1 (d 6 0 (d 12 0 (p (r (-10) (-5) [0, 0, 0, 0, 0, 0, 19, 0, 6, 11, 8, 19, 11,
  12, 28, 23, 0, 1, 15, 6, 17, 17, 4, 10])) (p (b 12 1 (r (-10) (-5) [0, 0, 24, 0, 0, 0, 19, 0, 6, 11, 8, 20, 11, 12, 28, 23,
  0, 2, 15, 6, 17, 17, 4, 11]) (l 12 0 2) z z)) v6 (d 12 1 (h 1 .C 5 3 .A 4 4 .C 3 3) (p (l 30 0 2)) (p z) (p z))) (d 6 1 (d
  12 0 (p (r (-10) (-5) [0, 3, 0, 0, 0, 0, 19, 0, 6, 11, 9, 19, 11, 12, 28, 23, 1, 1, 15, 6, 17, 17, 5, 10])) (p (b 12 1 (r
  (-10) (-5) [0, 3, 24, 0, 0, 0, 19, 0, 6, 11, 9, 20, 11, 12, 28, 23, 1, 2, 15, 6, 17, 17, 5, 11]) (l 12 0 2) z z)) (h 1 .C 5
  3 .C 1 3 .A 0 4) (d 12 1 (h 1 .C 5 3 .A 4 4 .A 0 4) (p (l 30 0 2)) (p z) (p z))) (p (l 6 0 2)) (p z) (p z)) (p (b 12 0 (r
  (-5) (-10) [0, 0, 0, 0, 0, 0, 19, 19, 0, 6, 11, 8, 1, 11, 12, 28, 23, 0, 10, 15, 6, 17, 17, 4]) (b 12 1 (r (-5) (-10) [0, 0,
  3, 0, 0, 0, 19, 19, 0, 6, 11, 9, 1, 11, 12, 28, 23, 1, 10, 15, 6, 17, 17, 5]) (l 12 0 2) z z) (r 5 (-5) [0, 0, 0, 0, 0, 0,
  8, 19, 19, 0, 6, 11, 0, 1, 11, 12, 28, 23, 4, 10, 15, 6, 17, 17]) (b 12 1 (r 5 (-5) [0, 0, 0, 0, 0, 29, 8, 19, 20, 0, 6, 11,
  0, 1, 12, 12, 28, 23, 4, 10, 16, 6, 17, 17]) (l 30 0 2) z z))) (p (b 6 1 (b 12 0 (r (-5) (-10) [0, 0, 0, 0, 29, 0, 19, 20,
  0, 6, 11, 8, 1, 12, 12, 28, 23, 0, 10, 16, 6, 17, 17, 4]) (b 12 1 (r (-5) (-10) [0, 0, 3, 0, 29, 0, 19, 20, 0, 6, 11, 9, 1,
  12, 12, 28, 23, 1, 10, 16, 6, 17, 17, 5]) (l 12 0 2) z z) (r 5 (-5) [0, 0, 0, 0, 24, 0, 8, 20, 19, 0, 6, 11, 0, 2, 11, 12,
  28, 23, 4, 11, 15, 6, 17, 17]) (b 12 1 (r 5 (-5) [0, 0, 0, 0, 24, 29, 8, 20, 20, 0, 6, 11, 0, 2, 12, 12, 28, 23, 4, 11, 16,
  6, 17, 17]) (l 30 0 2) z z)) (l 24 0 2) z z))) (p (g 5 1)) (p z) (p z)) (p (g 4 1)) (p z) (p z)) (p (g 3 1)) (p z) (p z)) (p
  (g 2 1)) (p z) (p z)) (p (g 1 1)) (p z) (p z)) (p (g 0 1)) (p z) (p z)) (d 0 1 (d 0 2 (d 1 2 (d 2 2 (d 3 2 (d 4 2 (d 5 2 (d
  6 0 (d 12 0 (p (r (-10) (-5) [0, 0, 0, 29, 0, 0, 20, 0, 6, 11, 8, 19, 12, 12, 28, 23, 0, 1, 16, 6, 17, 17, 4, 10])) (p (b 12
  1 (r (-10) (-5) [0, 0, 24, 29, 0, 0, 20, 0, 6, 11, 8, 20, 12, 12, 28, 23, 0, 2, 16, 6, 17, 17, 4, 11]) (l 12 0 2) z z)) (h 1
  .A 2 4 .C 1 3 .C 3 3) (d 12 1 (h 1 .A 2 4 .A 4 4 .C 3 3) (p (l 30 0 2)) (p z) (p z))) (d 6 1 (d 12 0 (p (r (-10) (-5) [0, 3,
  0, 29, 0, 0, 20, 0, 6, 11, 9, 19, 12, 12, 28, 23, 1, 1, 16, 6, 17, 17, 5, 10])) (p (b 12 1 (r (-10) (-5) [0, 3, 24, 29, 0,
  0, 20, 0, 6, 11, 9, 20, 12, 12, 28, 23, 1, 2, 16, 6, 17, 17, 5, 11]) (l 12 0 2) z z)) (h 1 .A 2 4 .C 1 3 .A 0 4) (d 12 1 (h
  1 .A 2 4 .A 4 4 .A 0 4) (p (l 30 0 2)) (p z) (p z))) (p (l 6 0 2)) (p z) (p z)) (p (b 12 0 (r (-5) (-10) [0, 0, 0, 24, 0, 0,
  20, 19, 0, 6, 11, 8, 2, 11, 12, 28, 23, 0, 11, 15, 6, 17, 17, 4]) (b 12 1 (r (-5) (-10) [0, 0, 3, 24, 0, 0, 20, 19, 0, 6,
  11, 9, 2, 11, 12, 28, 23, 1, 11, 15, 6, 17, 17, 5]) (l 12 0 2) z z) (r 5 (-5) [0, 0, 0, 3, 0, 0, 9, 19, 19, 0, 6, 11, 1, 1,
  11, 12, 28, 23, 5, 10, 15, 6, 17, 17]) (b 12 1 (r 5 (-5) [0, 0, 0, 3, 0, 29, 9, 19, 20, 0, 6, 11, 1, 1, 12, 12, 28, 23, 5,
  10, 16, 6, 17, 17]) (l 30 0 2) z z))) (p (b 6 1 (b 12 0 (r (-5) (-10) [0, 0, 0, 24, 29, 0, 20, 20, 0, 6, 11, 8, 2, 12, 12,
  28, 23, 0, 11, 16, 6, 17, 17, 4]) (b 12 1 (r (-5) (-10) [0, 0, 3, 24, 29, 0, 20, 20, 0, 6, 11, 9, 2, 12, 12, 28, 23, 1, 11,
  16, 6, 17, 17, 5]) (l 12 0 2) z z) (r 5 (-5) [0, 0, 0, 3, 24, 0, 9, 20, 19, 0, 6, 11, 1, 2, 11, 12, 28, 23, 5, 11, 15, 6,
  17, 17]) (b 12 1 (r 5 (-5) [0, 0, 0, 3, 24, 29, 9, 20, 20, 0, 6, 11, 1, 2, 12, 12, 28, 23, 5, 11, 16, 6, 17, 17]) (l 30 0 2)
  z z)) (l 24 0 2) z z))) (p (g 5 2)) (p z) (p z)) (p (g 4 2)) (p z) (p z)) (p (g 3 2)) (p z) (p z)) (p (g 2 2)) (p z) (p z))
  (p (g 1 2)) (p z) (p z)) (p (g 0 2)) (p z) (p z)) (p (l 18 0 2)) (p z) (p z)))

/-- The case tree for the movers 120 of the shapes `A`, `C`, `B`. -/
def t120 : Tl :=
  (d 216 0 (d 252 0 (d 288 0 (d 324 0 (d 360 0 (d 396 0 v10 (p z) (p z) (p z)) (p z) (p z) (p z)) (p z) (p z) (p z)) (p z) (p
  z) (p z)) (p z) (p z) (p z)) (p z) (p z) (p z))

def v11 : Tl := (h 1 .A 1 4 .A 3 4 .A 5 4)
def v12 : Tl := (h 0 .A 1 4 .A 3 4 .A 5 4)
def v13 : Tl :=
  (d 0 0 (d 0 1 (d 0 2 (d 1 2 (d 2 2 (d 3 2 (d 4 2 (d 5 2 (d 6 0 (p (b 6 1 (b 12 0 (b 12 1 (r (-10) (-5) [20, 20, 9, 11, 6, 0,
  0, 0, 0, 29, 24, 3, 12, 2, 1, 23, 28, 12, 5, 17, 17, 6, 16, 11]) (l 30 0 2) z z) (r (-10) (-5) [20, 20, 8, 11, 6, 0, 0, 0,
  0, 29, 24, 0, 12, 2, 0, 23, 28, 12, 4, 17, 17, 6, 16, 11]) (b 12 1 (r (-5) 5 [20, 9, 11, 6, 0, 20, 0, 0, 29, 24, 3, 0, 2, 1,
  23, 28, 12, 12, 17, 17, 6, 16, 11, 5]) (l 12 0 2) z z) (r (-5) 5 [20, 9, 11, 6, 0, 19, 0, 0, 0, 24, 3, 0, 2, 1, 23, 28, 12,
  11, 17, 17, 6, 15, 11, 5])) (l 24 0 2) z z)) (p (b 12 0 (b 12 1 (r (-10) (-5) [20, 19, 9, 11, 6, 0, 0, 0, 0, 29, 0, 3, 12,
  1, 1, 23, 28, 12, 5, 17, 17, 6, 16, 10]) (l 30 0 2) z z) (r (-10) (-5) [20, 19, 8, 11, 6, 0, 0, 0, 0, 29, 0, 0, 12, 1, 0,
  23, 28, 12, 4, 17, 17, 6, 16, 10]) (b 12 1 (r (-5) 5 [20, 8, 11, 6, 0, 20, 0, 0, 29, 24, 0, 0, 2, 0, 23, 28, 12, 12, 17, 17,
  6, 16, 11, 4]) (l 12 0 2) z z) (r (-5) 5 [20, 8, 11, 6, 0, 19, 0, 0, 0, 24, 0, 0, 2, 0, 23, 28, 12, 11, 17, 17, 6, 15, 11,
  4]))) (d 6 1 (d 12 0 (d 12 1 v11 (p (l 30 0 2)) (p z) (p z)) (h 1 .A 1 3 .A 3 4 .A 5 4) (p (b 12 1 (r 5 10 [9, 11, 6, 0, 20,
  20, 0, 29, 24, 3, 0, 0, 1, 23, 28, 12, 12, 2, 17, 6, 16, 11, 5, 17]) (l 12 0 2) z z)) (p (r 5 10 [9, 11, 6, 0, 20, 19, 0,
  29, 0, 3, 0, 0, 1, 23, 28, 12, 12, 1, 17, 6, 16, 10, 5, 17]))) (p (l 6 0 2)) (p z) (p z)) (d 12 0 (d 12 1 (h 1 .A 1 4 .A 3 3
  .A 5 4) (p (l 30 0 2)) (p z) (p z)) (h 1 .A 1 3 .A 3 3 .A 5 4) (p (b 12 1 (r 5 10 [9, 11, 6, 0, 19, 20, 0, 0, 24, 3, 0, 0,
  1, 23, 28, 12, 11, 2, 17, 6, 15, 11, 5, 17]) (l 12 0 2) z z)) (p (r 5 10 [9, 11, 6, 0, 19, 19, 0, 0, 0, 3, 0, 0, 1, 23, 28,
  12, 11, 1, 17, 6, 15, 10, 5, 17])))) (p (g 5 2)) (p z) (p z)) (p (g 4 2)) (p z) (p z)) (p (g 3 2)) (p z) (p z)) (p (g 2 2))
  (p z) (p z)) (p (g 1 2)) (p z) (p z)) (p (g 0 2)) (p z) (p z)) (p (l 18 0 2)) (p z) (p z)) (d 0 1 (d 1 1 (d 2 1 (d 3 1 (d 4
  1 (d 5 1 (d 6 0 (p (b 6 1 (b 12 0 (b 12 1 (r (-10) (-5) [19, 20, 9, 11, 6, 0, 0, 0, 0, 0, 24, 3, 11, 2, 1, 23, 28, 12, 5,
  17, 17, 6, 15, 11]) (l 30 0 2) z z) (r (-10) (-5) [19, 20, 8, 11, 6, 0, 0, 0, 0, 0, 24, 0, 11, 2, 0, 23, 28, 12, 4, 17, 17,
  6, 15, 11]) (b 12 1 (r (-5) 5 [19, 9, 11, 6, 0, 20, 0, 0, 29, 0, 3, 0, 1, 1, 23, 28, 12, 12, 17, 17, 6, 16, 10, 5]) (l 12 0
  2) z z) (r (-5) 5 [19, 9, 11, 6, 0, 19, 0, 0, 0, 0, 3, 0, 1, 1, 23, 28, 12, 11, 17, 17, 6, 15, 10, 5])) (l 24 0 2) z z)) (p
  (b 12 0 (b 12 1 (r (-10) (-5) [19, 19, 9, 11, 6, 0, 0, 0, 0, 0, 0, 3, 11, 1, 1, 23, 28, 12, 5, 17, 17, 6, 15, 10]) (l 30 0
  2) z z) (r (-10) (-5) [19, 19, 8, 11, 6, 0, 0, 0, 0, 0, 0, 0, 11, 1, 0, 23, 28, 12, 4, 17, 17, 6, 15, 10]) (b 12 1 (r (-5) 5
  [19, 8, 11, 6, 0, 20, 0, 0, 29, 0, 0, 0, 1, 0, 23, 28, 12, 12, 17, 17, 6, 16, 10, 4]) (l 12 0 2) z z) (r (-5) 5 [19, 8, 11,
  6, 0, 19, 0, 0, 0, 0, 0, 0, 1, 0, 23, 28, 12, 11, 17, 17, 6, 15, 10, 4]))) (d 6 1 (d 12 0 (d 12 1 (h 1 .A 1 4 .A 3 4 .A 5 3)
  (p (l 30 0 2)) (p z) (p z)) (h 1 .A 1 3 .A 3 4 .A 5 3) (p (b 12 1 (r 5 10 [8, 11, 6, 0, 20, 20, 0, 29, 24, 0, 0, 0, 0, 23,
  28, 12, 12, 2, 17, 6, 16, 11, 4, 17]) (l 12 0 2) z z)) (p (r 5 10 [8, 11, 6, 0, 20, 19, 0, 29, 0, 0, 0, 0, 0, 23, 28, 12,
  12, 1, 17, 6, 16, 10, 4, 17]))) (p (l 6 0 2)) (p z) (p z)) (d 12 0 (d 12 1 (h 1 .A 1 4 .A 3 3 .A 5 3) (p (l 30 0 2)) (p z)
  (p z)) v8 (p (b 12 1 (r 5 10 [8, 11, 6, 0, 19, 20, 0, 0, 24, 0, 0, 0, 0, 23, 28, 12, 11, 2, 17, 6, 15, 11, 4, 17]) (l 12 0
  2) z z)) (p (r 5 10 [8, 11, 6, 0, 19, 19, 0, 0, 0, 0, 0, 0, 0, 23, 28, 12, 11, 1, 17, 6, 15, 10, 4, 17])))) (p (g 5 1)) (p
  z) (p z)) (p (g 4 1)) (p z) (p z)) (p (g 3 1)) (p z) (p z)) (p (g 2 1)) (p z) (p z)) (p (g 1 1)) (p z) (p z)) (p (g 0 1)) (p
  z) (p z)) (d 0 1 (d 18 2 (d 19 2 (d 20 2 (d 0 2 (d 22 2 (d 23 2 (d 6 0 (d 6 1 (d 12 0 (p (b 12 1 (r (-5) (-10) [0, 20, 20,
  9, 11, 6, 3, 0, 0, 0, 29, 24, 12, 12, 2, 1, 23, 28, 11, 5, 17, 17, 6, 16]) (l 30 0 2) z z)) (p (r (-5) (-10) [0, 20, 19, 9,
  11, 6, 3, 0, 0, 0, 29, 0, 12, 12, 1, 1, 23, 28, 10, 5, 17, 17, 6, 16])) (d 12 1 v12 (p (l 12 0 2)) (p z) (p z)) (h 0 .A 1 4
  .A 3 4 .A 5 3)) (p (l 24 0 2)) (p z) (p z)) (d 12 0 (p (b 12 1 (r (-5) (-10) [0, 19, 20, 9, 11, 6, 3, 0, 0, 0, 0, 24, 12,
  11, 2, 1, 23, 28, 11, 5, 17, 17, 6, 15]) (l 30 0 2) z z)) (p (r (-5) (-10) [0, 19, 19, 9, 11, 6, 3, 0, 0, 0, 0, 0, 12, 11,
  1, 1, 23, 28, 10, 5, 17, 17, 6, 15])) (d 12 1 (h 0 .A 1 3 .A 3 4 .A 5 4) (p (l 12 0 2)) (p z) (p z)) (h 0 .A 1 3 .A 3 4 .A 5
  3)) (p (b 6 1 (b 12 0 (b 12 1 (r 5 (-5) [6, 0, 20, 20, 9, 11, 24, 3, 0, 0, 0, 29, 28, 12, 12, 2, 1, 23, 16, 11, 5, 17, 17,
  6]) (l 30 0 2) z z) (r 5 (-5) [6, 0, 19, 20, 9, 11, 24, 3, 0, 0, 0, 0, 28, 12, 11, 2, 1, 23, 15, 11, 5, 17, 17, 6]) (b 12 1
  (r 10 5 [11, 6, 0, 20, 20, 9, 29, 24, 3, 0, 0, 0, 23, 28, 12, 12, 2, 1, 6, 16, 11, 5, 17, 17]) (l 12 0 2) z z) (r 10 5 [11,
  6, 0, 20, 20, 8, 29, 24, 0, 0, 0, 0, 23, 28, 12, 12, 2, 0, 6, 16, 11, 4, 17, 17])) (l 6 0 2) z z)) (p (b 12 0 (b 12 1 (r 5
  (-5) [6, 0, 20, 20, 8, 11, 24, 0, 0, 0, 0, 29, 28, 12, 12, 2, 0, 23, 16, 11, 4, 17, 17, 6]) (l 30 0 2) z z) (r 5 (-5) [6, 0,
  19, 20, 8, 11, 24, 0, 0, 0, 0, 0, 28, 12, 11, 2, 0, 23, 15, 11, 4, 17, 17, 6]) (b 12 1 (r 10 5 [11, 6, 0, 20, 19, 9, 29, 0,
  3, 0, 0, 0, 23, 28, 12, 12, 1, 1, 6, 16, 10, 5, 17, 17]) (l 12 0 2) z z) (r 10 5 [11, 6, 0, 20, 19, 8, 29, 0, 0, 0, 0, 0,
  23, 28, 12, 12, 1, 0, 6, 16, 10, 4, 17, 17])))) (p (g 23 2)) (p z) (p z)) (p (g 22 2)) (p z) (p z)) (p (g 0 2)) (p z) (p z))
  (p (g 20 2)) (p z) (p z)) (p (g 19 2)) (p z) (p z)) (p (g 18 2)) (p z) (p z)) (p (l 0 0 2)) (p z) (p z)) (d 18 1 (d 19 1 (d
  20 1 (d 0 1 (d 22 1 (d 23 1 (d 6 0 (d 6 1 (d 12 0 (p (b 12 1 (r (-5) (-10) [0, 20, 20, 8, 11, 6, 0, 0, 0, 0, 29, 24, 12, 12,
  2, 0, 23, 28, 11, 4, 17, 17, 6, 16]) (l 30 0 2) z z)) (p (r (-5) (-10) [0, 20, 19, 8, 11, 6, 0, 0, 0, 0, 29, 0, 12, 12, 1,
  0, 23, 28, 10, 4, 17, 17, 6, 16])) (d 12 1 (h 0 .A 1 4 .A 3 3 .A 5 4) (p (l 12 0 2)) (p z) (p z)) (h 0 .A 1 4 .A 3 3 .A 5
  3)) (p (l 24 0 2)) (p z) (p z)) (d 12 0 (p (b 12 1 (r (-5) (-10) [0, 19, 20, 8, 11, 6, 0, 0, 0, 0, 0, 24, 12, 11, 2, 0, 23,
  28, 11, 4, 17, 17, 6, 15]) (l 30 0 2) z z)) (p (r (-5) (-10) [0, 19, 19, 8, 11, 6, 0, 0, 0, 0, 0, 0, 12, 11, 1, 0, 23, 28,
  10, 4, 17, 17, 6, 15])) (d 12 1 (h 0 .A 1 3 .A 3 3 .A 5 4) (p (l 12 0 2)) (p z) (p z)) v9) (p (b 6 1 (b 12 0 (b 12 1 (r 5
  (-5) [6, 0, 20, 19, 9, 11, 0, 3, 0, 0, 0, 29, 28, 12, 12, 1, 1, 23, 16, 10, 5, 17, 17, 6]) (l 30 0 2) z z) (r 5 (-5) [6, 0,
  19, 19, 9, 11, 0, 3, 0, 0, 0, 0, 28, 12, 11, 1, 1, 23, 15, 10, 5, 17, 17, 6]) (b 12 1 (r 10 5 [11, 6, 0, 19, 20, 9, 0, 24,
  3, 0, 0, 0, 23, 28, 12, 11, 2, 1, 6, 15, 11, 5, 17, 17]) (l 12 0 2) z z) (r 10 5 [11, 6, 0, 19, 20, 8, 0, 24, 0, 0, 0, 0,
  23, 28, 12, 11, 2, 0, 6, 15, 11, 4, 17, 17])) (l 6 0 2) z z)) (p (b 12 0 (b 12 1 (r 5 (-5) [6, 0, 20, 19, 8, 11, 0, 0, 0, 0,
  0, 29, 28, 12, 12, 1, 0, 23, 16, 10, 4, 17, 17, 6]) (l 30 0 2) z z) (r 5 (-5) [6, 0, 19, 19, 8, 11, 0, 0, 0, 0, 0, 0, 28,
  12, 11, 1, 0, 23, 15, 10, 4, 17, 17, 6]) (b 12 1 (r 10 5 [11, 6, 0, 19, 19, 9, 0, 0, 3, 0, 0, 0, 23, 28, 12, 11, 1, 1, 6,
  15, 10, 5, 17, 17]) (l 12 0 2) z z) (r 10 5 [11, 6, 0, 19, 19, 8, 0, 0, 0, 0, 0, 0, 23, 28, 12, 11, 1, 0, 6, 15, 10, 4, 17,
  17])))) (p (g 23 1)) (p z) (p z)) (p (g 22 1)) (p z) (p z)) (p (g 0 1)) (p z) (p z)) (p (g 20 1)) (p z) (p z)) (p (g 19 1))
  (p z) (p z)) (p (g 18 1)) (p z) (p z)))

/-- The case tree for the movers 212 of the shapes `A`, `C`, `B`. -/
def t212 : Tl :=
  (d 216 0 (d 217 0 (d 218 0 (d 219 0 (d 220 0 (d 221 0 v13 (p z) (p z) (p z)) (p z) (p z) (p z)) (p z) (p z) (p z)) (p z) (p
  z) (p z)) (p z) (p z) (p z)) (p z) (p z) (p z))

def v14 : Tl :=
  (d 0 0 (d 18 1 (d 19 1 (d 20 1 (d 0 1 (d 22 1 (d 23 1 (d 6 0 (p (b 12 0 (r (-5) 5 [0, 0, 0, 0, 0, 0, 11, 6, 0, 19, 19, 8,
  23, 28, 12, 11, 1, 0, 17, 17, 6, 15, 10, 4]) (r 0 5 [0, 0, 14, 0, 0, 0, 6, 15, 0, 22, 23, 6, 26, 27, 2, 14, 15, 8, 20, 21,
  1, 18, 19, 7]) (r 5 10 [0, 0, 0, 0, 0, 0, 6, 0, 19, 19, 8, 11, 28, 12, 11, 1, 0, 23, 17, 6, 15, 10, 4, 17]) (r 0 5 [0, 0, 0,
  0, 0, 4, 6, 1, 0, 14, 9, 6, 18, 13, 2, 6, 1, 8, 12, 7, 1, 10, 5, 7]))) (p (b 6 1 (b 7 1 (b 8 1 (b 9 1 (b 10 1 (b 11 1 (b 12
  0 (r (-5) 5 [0, 18, 0, 0, 0, 0, 0, 0, 0, 8, 0, 8, 12, 22, 12, 0, 0, 10, 6, 11, 6, 4, 0, 14]) (r 0 5 [0, 13, 21, 0, 0, 0, 0,
  0, 0, 29, 0, 0, 33, 12, 2, 21, 0, 15, 27, 6, 1, 25, 0, 14]) (r 5 5 [0, 8, 0, 0, 0, 0, 0, 0, 16, 8, 0, 0, 12, 2, 8, 0, 2, 20,
  6, 1, 12, 4, 1, 14]) (r 0 5 [0, 13, 0, 0, 0, 11, 0, 0, 0, 8, 0, 0, 12, 12, 2, 3, 0, 15, 6, 6, 1, 7, 0, 14])) (g 11 1) z z)
  (g 10 1) z z) (g 9 1) z z) (g 8 1) z z) (g 7 1) z z) (g 6 1) z z)) (d 12 0 v3 (p (r 10 5 [0, 0, 34, 0, 0, 0, 0, 25, 0, 42,
  11, 6, 46, 17, 0, 34, 23, 28, 40, 21, 0, 38, 17, 17])) (p (r 10 5 [0, 0, 0, 0, 0, 0, 0, 19, 19, 8, 11, 6, 12, 11, 1, 0, 23,
  28, 6, 15, 10, 4, 17, 17])) (p (r 10 5 [0, 0, 0, 0, 0, 24, 0, 43, 0, 12, 35, 6, 12, 35, 0, 16, 47, 28, 6, 39, 0, 20, 41,
  17]))) (p (b 24 1 (b 25 1 (b 26 1 (b 6 1 (b 28 1 (b 29 1 (b 12 0 (r (-5) 5 [0, 0, 0, 0, 28, 0, 0, 0, 0, 8, 0, 36, 12, 22,
  40, 0, 0, 28, 6, 11, 34, 4, 0, 32]) (r 0 5 [0, 0, 21, 0, 13, 0, 0, 0, 0, 29, 0, 0, 33, 12, 15, 21, 0, 2, 27, 6, 14, 25, 0,
  1]) (r 5 5 [0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 0, 0, 12, 2, 0, 0, 2, 12, 6, 1, 4, 4, 1, 6]) (r 0 5 [0, 0, 0, 0, 13, 11, 0, 0, 0,
  8, 0, 0, 12, 12, 15, 3, 0, 2, 6, 6, 14, 7, 0, 1])) (g 29 1) z z) (g 28 1) z z) (g 6 1) z z) (g 26 1) z z) (g 25 1) z z) (g
  24 1) z z))) (p (g 23 1)) (p z) (p z)) (p (g 22 1)) (p z) (p z)) (p (g 0 1)) (p z) (p z)) (p (g 20 1)) (p z) (p z)) (p (g 19
  1)) (p z) (p z)) (p (g 18 1)) (p z) (p z)) (p (b 0 1 (b 1 1 (b 2 1 (b 3 1 (b 4 1 (b 5 1 (b 6 0 (b 24 1 (b 25 1 (b 26 1 (b 6
  1 (b 28 1 (b 29 1 (b 12 0 (r (-5) 5 [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 8, 12, 22, 12, 0, 0, 0, 6, 11, 6, 0, 4, 4]) (r 0 5
  [16, 0, 8, 0, 0, 0, 0, 0, 0, 0, 8, 0, 20, 12, 2, 0, 8, 2, 14, 6, 1, 0, 12, 1]) (r 5 10 [18, 0, 0, 0, 0, 0, 0, 0, 8, 0, 8, 0,
  22, 12, 0, 0, 10, 12, 11, 6, 4, 0, 14, 6]) (r 0 5 [8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 12, 12, 2, 0, 0, 2, 6, 6, 1, 0, 4,
  1])) (g 29 1) z z) (g 28 1) z z) (g 6 1) z z) (g 26 1) z z) (g 25 1) z z) (g 24 1) z z) (b 12 0 (r (-5) 5 [15, 24, 0, 6, 11,
  6, 0, 0, 0, 0, 0, 19, 12, 28, 23, 0, 0, 16, 6, 17, 17, 2, 6, 20]) (r (-5) 5 [32, 24, 29, 6, 11, 6, 0, 0, 0, 0, 0, 0, 41, 28,
  23, 0, 14, 16, 35, 17, 17, 2, 23, 20]) (r 5 (-5) [23, 51, 6, 55, 0, 0, 0, 0, 59, 0, 0, 0, 0, 37, 51, 12, 45, 63, 2, 46, 55,
  6, 34, 57]) (r 0 5 [9, 19, 1, 6, 6, 17, 0, 0, 0, 0, 0, 0, 13, 18, 8, 9, 1, 21, 7, 12, 7, 13, 5, 20])) (b 6 1 (b 7 1 (b 8 1
  (b 9 1 (b 10 1 (b 11 1 (b 12 0 (r (-5) (-10) [28, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 8, 0, 28, 12, 22, 40, 0, 0, 32, 6, 11, 34,
  4]) (r 5 0 [21, 0, 13, 0, 0, 0, 0, 29, 0, 0, 0, 0, 15, 21, 0, 2, 33, 12, 14, 25, 0, 1, 27, 6]) (r 5 0 [8, 0, 0, 0, 0, 0, 0,
  16, 8, 0, 0, 0, 2, 8, 0, 2, 20, 12, 1, 12, 4, 1, 14, 6]) (r 5 0 [21, 0, 0, 0, 0, 13, 0, 29, 0, 0, 0, 0, 2, 21, 0, 15, 33,
  12, 1, 25, 0, 14, 27, 6])) (g 11 1) z z) (g 10 1) z z) (g 9 1) z z) (g 8 1) z z) (g 7 1) z z) (g 6 1) z z) (b 12 0 (r (-5) 5
  [38, 0, 0, 6, 34, 6, 0, 0, 0, 0, 0, 42, 12, 28, 46, 0, 20, 34, 6, 17, 40, 2, 29, 38]) (l 0 0 9) (r 5 0 [14, 6, 6, 15, 22, 0,
  0, 0, 14, 0, 0, 0, 8, 7, 14, 2, 26, 18, 7, 11, 18, 1, 20, 12]) (r 0 5 [9, 0, 1, 6, 19, 17, 0, 0, 0, 0, 0, 0, 13, 18, 21, 9,
  1, 2, 7, 12, 20, 13, 5, 1]))) (g 5 1) z z) (g 4 1) z z) (g 3 1) z z) (g 2 1) z z) (g 1 1) z z) (g 0 1) z z)) (d 0 1 (d 1 1
  (d 2 1 (d 3 1 (d 4 1 (d 5 1 (d 6 0 (d 12 0 (p (r (-10) (-5) [0, 0, 0, 0, 0, 0, 8, 11, 6, 0, 19, 19, 0, 23, 28, 12, 11, 1, 4,
  17, 17, 6, 15, 10])) (p (r (-10) (-5) [0, 0, 24, 0, 0, 0, 12, 35, 6, 0, 43, 0, 16, 47, 28, 12, 35, 0, 20, 41, 17, 6, 39,
  0])) v6 (p (r (-10) (-5) [0, 0, 0, 0, 0, 34, 42, 11, 6, 0, 25, 0, 34, 23, 28, 46, 17, 0, 38, 17, 17, 40, 21, 0]))) (p (b 6 1
  (b 7 1 (b 8 1 (b 9 1 (b 10 1 (b 11 1 (b 12 0 (r (-5) (-5) [0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 8, 0, 2, 12, 12, 2, 0, 4, 1, 6,
  6, 1, 4]) (r 0 (-5) [0, 13, 11, 0, 0, 0, 8, 0, 0, 0, 0, 0, 3, 0, 2, 12, 12, 15, 7, 0, 1, 6, 6, 14]) (r 5 (-5) [0, 28, 0, 0,
  0, 0, 8, 0, 36, 0, 0, 0, 0, 0, 28, 12, 22, 40, 4, 0, 32, 6, 11, 34]) (r 0 (-5) [0, 13, 0, 0, 0, 21, 29, 0, 0, 0, 0, 0, 21,
  0, 2, 33, 12, 15, 25, 0, 1, 27, 6, 14])) (g 11 1) z z) (g 10 1) z z) (g 9 1) z z) (g 8 1) z z) (g 7 1) z z) (g 6 1) z z)) (p
  (b 12 0 (r (-5) (-10) [0, 0, 0, 0, 0, 0, 19, 8, 11, 6, 0, 19, 1, 0, 23, 28, 12, 11, 10, 4, 17, 17, 6, 15]) (r 0 (-5) [0, 0,
  4, 0, 0, 0, 14, 9, 6, 6, 1, 0, 6, 1, 8, 18, 13, 2, 10, 5, 7, 12, 7, 1]) (r 5 (-5) [0, 0, 0, 0, 0, 0, 19, 19, 8, 11, 6, 0,
  11, 1, 0, 23, 28, 12, 15, 10, 4, 17, 17, 6]) (r 0 (-5) [0, 0, 0, 0, 0, 14, 22, 23, 6, 6, 15, 0, 14, 15, 8, 26, 27, 2, 18,
  19, 7, 20, 21, 1]))) (p (b 24 1 (b 25 1 (b 26 1 (b 6 1 (b 28 1 (b 29 1 (b 12 0 (r (-5) (-5) [0, 0, 0, 0, 8, 0, 8, 0, 0, 0,
  0, 16, 0, 2, 20, 12, 2, 8, 4, 1, 14, 6, 1, 12]) (r 0 (-5) [0, 0, 11, 0, 13, 0, 8, 0, 0, 0, 0, 0, 3, 0, 15, 12, 12, 2, 7, 0,
  14, 6, 6, 1]) (r 5 (-5) [0, 0, 0, 0, 18, 0, 8, 0, 8, 0, 0, 0, 0, 0, 10, 12, 22, 12, 4, 0, 14, 6, 11, 6]) (r 0 (-5) [0, 0, 0,
  0, 13, 21, 29, 0, 0, 0, 0, 0, 21, 0, 15, 33, 12, 2, 25, 0, 14, 27, 6, 1])) (g 29 1) z z) (g 28 1) z z) (g 6 1) z z) (g 26 1)
  z z) (g 25 1) z z) (g 24 1) z z))) (p (g 5 1)) (p z) (p z)) (p (g 4 1)) (p z) (p z)) (p (g 3 1)) (p z) (p z)) (p (g 2 1)) (p
  z) (p z)) (p (g 1 1)) (p z) (p z)) (p (g 0 1)) (p z) (p z)) (p (b 18 1 (b 19 1 (b 20 1 (b 0 1 (b 22 1 (b 23 1 (b 6 0 (b 24 1
  (b 25 1 (b 26 1 (b 6 1 (b 28 1 (b 29 1 (b 12 0 (r (-5) 5 [0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 36, 8, 12, 45, 12, 0, 18, 0, 6, 34,
  6, 0, 27, 4]) (r 0 5 [0, 0, 8, 26, 0, 0, 0, 0, 0, 0, 34, 0, 20, 38, 2, 0, 26, 2, 14, 32, 1, 0, 30, 1]) (r 5 10 [0, 0, 0, 28,
  0, 0, 0, 0, 8, 0, 36, 0, 22, 40, 0, 0, 28, 12, 11, 34, 4, 0, 32, 6]) (r 0 5 [0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 26, 0, 12, 30,
  2, 0, 18, 2, 6, 24, 1, 0, 22, 1])) (g 29 1) z z) (g 28 1) z z) (g 6 1) z z) (g 26 1) z z) (g 25 1) z z) (g 24 1) z z) (b 12
  0 (r (-5) 5 [25, 41, 0, 23, 11, 6, 0, 0, 0, 0, 0, 29, 12, 45, 23, 0, 7, 33, 6, 34, 17, 2, 16, 37]) (r 0 (-5) [6, 19, 17, 9,
  0, 1, 0, 0, 0, 0, 0, 0, 9, 1, 2, 13, 18, 21, 13, 5, 1, 7, 12, 20]) (r 5 (-5) [6, 34, 6, 38, 0, 0, 0, 0, 42, 0, 0, 0, 0, 20,
  34, 12, 28, 46, 2, 29, 38, 6, 17, 40]) (l 6 0 9)) (b 6 1 (b 7 1 (b 8 1 (b 9 1 (b 10 1 (b 11 1 (b 12 0 (r (-5) (-10) [0, 0,
  0, 18, 0, 0, 0, 8, 0, 0, 0, 8, 0, 10, 12, 22, 12, 0, 0, 14, 6, 11, 6, 4]) (r 5 0 [0, 0, 13, 11, 0, 0, 0, 8, 0, 0, 0, 0, 15,
  3, 0, 2, 12, 12, 14, 7, 0, 1, 6, 6]) (r 5 0 [0, 0, 0, 0, 0, 0, 0, 8, 8, 0, 0, 0, 2, 0, 0, 2, 12, 12, 1, 4, 4, 1, 6, 6]) (r 5
  0 [0, 0, 0, 11, 0, 13, 0, 8, 0, 0, 0, 0, 2, 3, 0, 15, 12, 12, 1, 7, 0, 14, 6, 6])) (g 11 1) z z) (g 10 1) z z) (g 9 1) z z)
  (g 8 1) z z) (g 7 1) z z) (g 6 1) z z) (b 12 0 (r (-5) 5 [55, 0, 0, 23, 51, 6, 0, 0, 0, 0, 0, 59, 12, 45, 63, 0, 37, 51, 6,
  34, 57, 2, 46, 55]) (r 5 0 [1, 6, 19, 17, 9, 0, 0, 0, 0, 0, 0, 0, 21, 9, 1, 2, 13, 18, 20, 13, 5, 1, 7, 12]) (r 5 0 [1, 6,
  6, 15, 9, 0, 0, 0, 14, 0, 0, 0, 8, 7, 6, 2, 13, 18, 7, 11, 10, 1, 7, 12]) (r 5 0 [1, 6, 6, 17, 9, 19, 0, 0, 0, 0, 0, 0, 8,
  9, 1, 21, 13, 18, 7, 13, 5, 20, 7, 12]))) (g 23 1) z z) (g 22 1) z z) (g 0 1) z z) (g 20 1) z z) (g 19 1) z z) (g 18 1) z
  z)))

/-- The case tree for the movers 220 of the shapes `A`, `C`, `B`. -/
def t220 : Tl :=
  (d 216 0 (d 252 0 (d 288 0 (d 324 0 (d 360 0 (d 396 0 v14 (p z) (p z) (p z)) (p z) (p z) (p z)) (p z) (p z) (p z)) (p z) (p
  z) (p z)) (p z) (p z) (p z)) (p z) (p z) (p z))

def v15 : Tl :=
  (d 0 0 (p (b 18 1 (b 19 1 (b 20 1 (b 0 1 (b 22 1 (b 23 1 (b 6 0 (b 12 0 (r 0 5 [0, 0, 0, 0, 0, 0, 6, 1, 0, 9, 17, 19, 9, 21,
  18, 13, 2, 1, 12, 7, 1, 5, 13, 20]) (r 5 (-5) [0, 0, 59, 0, 0, 0, 0, 55, 6, 51, 23, 0, 45, 12, 51, 37, 0, 63, 55, 46, 2, 57,
  34, 6]) (r 0 5 [0, 0, 0, 0, 0, 0, 6, 1, 19, 9, 17, 6, 9, 8, 18, 13, 21, 1, 12, 7, 20, 5, 13, 7]) (r 0 5 [0, 0, 0, 0, 0, 14,
  6, 1, 0, 9, 15, 6, 7, 8, 18, 13, 2, 6, 12, 7, 1, 10, 11, 7])) (b 6 1 (b 7 1 (b 8 1 (b 9 1 (b 10 1 (b 11 1 (b 12 0 (r (-5) 5
  [0, 8, 0, 0, 0, 0, 0, 0, 0, 18, 0, 8, 0, 0, 12, 22, 12, 10, 6, 11, 6, 14, 0, 4]) (r (-5) (-5) [0, 8, 16, 0, 0, 0, 0, 0, 0,
  8, 0, 0, 2, 0, 8, 2, 12, 20, 12, 1, 6, 14, 1, 4]) (r (-5) 5 [0, 26, 0, 0, 0, 0, 0, 0, 18, 18, 0, 0, 0, 18, 12, 22, 30, 10,
  6, 11, 24, 14, 0, 22]) (r (-5) 5 [0, 8, 0, 0, 0, 8, 0, 0, 0, 18, 0, 0, 0, 0, 12, 22, 12, 10, 6, 11, 6, 14, 0, 4])) (g 11 1)
  z z) (g 10 1) z z) (g 9 1) z z) (g 8 1) z z) (g 7 1) z z) (g 6 1) z z) (b 12 0 (l 6 0 9) (r 5 (-5) [0, 0, 42, 0, 0, 0, 0,
  38, 6, 34, 6, 0, 28, 12, 34, 20, 0, 46, 38, 29, 2, 40, 17, 6]) (r 5 0 [0, 0, 0, 0, 0, 0, 0, 9, 17, 19, 6, 1, 18, 13, 2, 1,
  9, 21, 1, 5, 13, 20, 12, 7]) (r 0 5 [0, 0, 0, 0, 0, 14, 6, 14, 0, 22, 15, 6, 7, 8, 18, 26, 2, 14, 12, 20, 1, 18, 11, 7])) (b
  24 1 (b 25 1 (b 26 1 (b 6 1 (b 28 1 (b 29 1 (b 12 0 (r 5 0 [0, 0, 0, 0, 29, 0, 0, 0, 0, 13, 0, 21, 12, 33, 2, 0, 21, 15, 1,
  0, 25, 14, 6, 27]) (r 5 (-5) [0, 0, 36, 0, 8, 0, 0, 0, 0, 28, 0, 0, 22, 12, 28, 0, 0, 40, 32, 0, 4, 34, 11, 6]) (r 5 0 [0,
  0, 0, 0, 8, 0, 0, 0, 11, 13, 0, 0, 12, 12, 2, 0, 3, 15, 1, 0, 7, 14, 6, 6]) (r 5 5 [0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0, 2,
  12, 12, 2, 0, 0, 6, 1, 4, 4, 1, 6])) (g 29 1) z z) (g 28 1) z z) (g 6 1) z z) (g 26 1) z z) (g 25 1) z z) (g 24 1) z z)) (g
  23 1) z z) (g 22 1) z z) (g 0 1) z z) (g 20 1) z z) (g 19 1) z z) (g 18 1) z z)) (d 0 1 (d 1 1 (d 2 1 (d 3 1 (d 4 1 (d 5 1
  (d 6 0 (p (b 24 1 (b 25 1 (b 26 1 (b 6 1 (b 28 1 (b 29 1 (b 12 0 (r 0 5 [8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 13, 3, 15, 12,
  12, 2, 0, 6, 6, 1, 0, 7, 14]) (r (-10) (-5) [8, 0, 8, 0, 0, 0, 0, 0, 0, 0, 18, 0, 10, 0, 0, 12, 22, 12, 4, 6, 11, 6, 14, 0])
  (r 0 5 [8, 0, 0, 0, 0, 0, 0, 0, 13, 0, 11, 0, 3, 2, 12, 12, 15, 0, 6, 6, 14, 0, 7, 1]) (r 0 5 [8, 0, 0, 0, 0, 8, 0, 0, 0, 0,
  0, 0, 0, 2, 12, 12, 2, 0, 6, 6, 1, 4, 4, 1])) (g 29 1) z z) (g 28 1) z z) (g 6 1) z z) (g 26 1) z z) (g 25 1) z z) (g 24 1)
  z z)) (p (b 12 0 (r (-5) 5 [19, 19, 0, 6, 11, 6, 0, 0, 0, 0, 0, 8, 1, 11, 12, 28, 23, 0, 6, 17, 17, 2, 10, 15]) (r (-10)
  (-5) [8, 19, 19, 0, 6, 11, 0, 0, 0, 0, 0, 0, 0, 1, 11, 12, 28, 23, 15, 6, 17, 17, 4, 10]) (r (-5) 5 [37, 26, 0, 24, 11, 6,
  0, 0, 18, 0, 0, 0, 19, 18, 12, 46, 30, 0, 6, 35, 24, 2, 28, 22]) (r (-5) 5 [19, 19, 0, 6, 11, 8, 0, 0, 0, 0, 0, 0, 1, 11,
  12, 28, 23, 0, 6, 17, 17, 4, 10, 15]))) (p (b 6 1 (b 7 1 (b 8 1 (b 9 1 (b 10 1 (b 11 1 (b 12 0 (r 0 5 [29, 0, 0, 0, 0, 0, 0,
  21, 0, 0, 0, 13, 21, 15, 12, 33, 2, 0, 6, 27, 1, 0, 25, 14]) (r (-10) (-5) [36, 0, 8, 0, 0, 0, 0, 28, 0, 0, 0, 0, 28, 0, 0,
  40, 22, 12, 4, 34, 11, 6, 32, 0]) (r 0 5 [29, 0, 0, 0, 0, 0, 0, 21, 13, 0, 0, 0, 21, 2, 12, 33, 15, 0, 6, 27, 14, 0, 25, 1])
  (r 0 5 [16, 0, 0, 0, 0, 8, 0, 8, 0, 0, 0, 0, 8, 2, 12, 20, 2, 0, 6, 14, 1, 4, 12, 1])) (g 11 1) z z) (g 10 1) z z) (g 9 1) z
  z) (g 8 1) z z) (g 7 1) z z) (g 6 1) z z)) (d 12 0 (p (r 5 10 [25, 0, 6, 11, 42, 0, 0, 0, 0, 0, 0, 34, 17, 46, 28, 23, 34,
  0, 17, 17, 38, 0, 21, 40])) v8 (p (r 5 10 [43, 0, 6, 35, 12, 0, 0, 0, 24, 0, 0, 0, 35, 12, 28, 47, 16, 0, 17, 41, 20, 0, 39,
  6])) (p (r 5 10 [19, 0, 6, 11, 8, 19, 0, 0, 0, 0, 0, 0, 11, 12, 28, 23, 0, 1, 17, 17, 4, 10, 15, 6])))) (p (g 5 1)) (p z) (p
  z)) (p (g 4 1)) (p z) (p z)) (p (g 3 1)) (p z) (p z)) (p (g 2 1)) (p z) (p z)) (p (g 1 1)) (p z) (p z)) (p (g 0 1)) (p z) (p
  z)) (p (b 0 1 (b 1 1 (b 2 1 (b 3 1 (b 4 1 (b 5 1 (b 6 0 (b 12 0 (r (-5) 5 [0, 0, 0, 0, 0, 0, 34, 6, 0, 0, 25, 42, 7, 34, 46,
  28, 12, 0, 40, 17, 6, 0, 16, 38]) (r 0 (-5) [0, 0, 14, 0, 0, 0, 22, 15, 6, 6, 14, 0, 26, 2, 14, 7, 8, 18, 18, 11, 7, 12, 20,
  1]) (l 0 0 9) (r (-5) 5 [0, 0, 0, 0, 0, 42, 34, 6, 0, 0, 38, 6, 20, 0, 46, 28, 12, 34, 40, 17, 6, 38, 29, 2])) (b 6 1 (b 7 1
  (b 8 1 (b 9 1 (b 10 1 (b 11 1 (b 12 0 (r (-5) 5 [0, 24, 0, 0, 0, 0, 28, 0, 0, 0, 0, 36, 0, 28, 40, 22, 12, 0, 34, 11, 6, 0,
  0, 32]) (r (-5) (-5) [0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 12, 12, 4, 1, 6, 6, 1, 4]) (r (-5) 5 [0, 54, 0, 0, 0,
  0, 28, 0, 46, 0, 0, 0, 0, 46, 40, 22, 58, 0, 34, 11, 52, 0, 0, 50]) (r (-5) 5 [0, 8, 0, 0, 0, 36, 28, 0, 0, 0, 0, 0, 0, 0,
  40, 22, 12, 28, 34, 11, 6, 32, 0, 4])) (g 11 1) z z) (g 10 1) z z) (g 9 1) z z) (g 8 1) z z) (g 7 1) z z) (g 6 1) z z) (b 12
  0 (r 0 (-5) [0, 0, 0, 0, 0, 0, 9, 17, 6, 6, 1, 19, 13, 21, 1, 9, 8, 18, 5, 13, 7, 12, 7, 20]) (r 0 (-5) [0, 0, 14, 0, 0, 0,
  9, 15, 6, 6, 1, 0, 13, 2, 6, 7, 8, 18, 10, 11, 7, 12, 7, 1]) (r 5 0 [0, 0, 0, 0, 0, 0, 19, 9, 17, 6, 6, 1, 18, 13, 21, 1, 9,
  8, 20, 5, 13, 7, 12, 7]) (r (-5) 5 [0, 0, 0, 0, 0, 59, 51, 23, 0, 0, 55, 6, 37, 0, 63, 45, 12, 51, 57, 34, 6, 55, 46, 2]))
  (b 24 1 (b 25 1 (b 26 1 (b 6 1 (b 28 1 (b 29 1 (b 12 0 (r 5 0 [0, 0, 0, 0, 29, 0, 13, 0, 0, 0, 0, 21, 12, 33, 15, 0, 21, 2,
  14, 0, 25, 1, 6, 27]) (r 5 (-5) [0, 0, 8, 0, 8, 0, 18, 0, 0, 0, 0, 0, 22, 12, 10, 0, 0, 12, 14, 0, 4, 6, 11, 6]) (r 5 0 [0,
  0, 0, 0, 8, 0, 13, 0, 11, 0, 0, 0, 12, 12, 15, 0, 3, 2, 14, 0, 7, 1, 6, 6]) (r 5 5 [0, 0, 0, 0, 8, 16, 8, 0, 0, 0, 0, 0, 2,
  12, 20, 2, 0, 8, 14, 1, 4, 12, 1, 6])) (g 29 1) z z) (g 28 1) z z) (g 6 1) z z) (g 26 1) z z) (g 25 1) z z) (g 24 1) z z))
  (g 5 1) z z) (g 4 1) z z) (g 3 1) z z) (g 2 1) z z) (g 1 1) z z) (g 0 1) z z)) (d 18 1 (d 19 1 (d 20 1 (d 0 1 (d 22 1 (d 23
  1 (d 6 0 (p (b 24 1 (b 25 1 (b 26 1 (b 6 1 (b 28 1 (b 29 1 (b 12 0 (r 5 0 [0, 0, 0, 34, 0, 0, 0, 0, 0, 0, 26, 8, 38, 20, 2,
  26, 0, 2, 1, 30, 0, 1, 32, 14]) (r 0 (-5) [0, 0, 8, 16, 0, 0, 0, 0, 0, 0, 8, 0, 20, 2, 0, 8, 2, 12, 4, 12, 1, 6, 14, 1]) (r
  5 0 [0, 0, 0, 26, 0, 0, 0, 0, 0, 0, 18, 0, 30, 12, 2, 18, 0, 2, 1, 22, 0, 1, 24, 6]) (r 10 5 [0, 0, 0, 36, 0, 8, 0, 0, 0, 0,
  28, 0, 40, 22, 12, 28, 0, 0, 6, 32, 0, 4, 34, 11])) (g 29 1) z z) (g 28 1) z z) (g 6 1) z z) (g 26 1) z z) (g 25 1) z z) (g
  24 1) z z)) (d 12 0 (p (r (-5) (-10) [35, 12, 0, 43, 0, 6, 0, 0, 0, 0, 0, 24, 47, 16, 0, 35, 12, 28, 0, 39, 6, 17, 41, 20]))
  (p (r (-5) (-10) [11, 8, 19, 19, 0, 6, 0, 0, 0, 0, 0, 0, 23, 0, 1, 11, 12, 28, 10, 15, 6, 17, 17, 4])) (p (r (-5) (-10) [11,
  42, 0, 25, 0, 6, 0, 0, 34, 0, 0, 0, 23, 34, 0, 17, 46, 28, 0, 21, 40, 17, 17, 38])) v9) (p (b 6 1 (b 7 1 (b 8 1 (b 9 1 (b 10
  1 (b 11 1 (b 12 0 (r 5 0 [0, 0, 0, 8, 0, 0, 0, 16, 0, 0, 0, 8, 12, 20, 2, 8, 0, 2, 1, 12, 0, 1, 6, 14]) (r 0 (-5) [0, 0, 8,
  8, 0, 0, 0, 0, 0, 0, 0, 0, 12, 2, 0, 0, 2, 12, 4, 4, 1, 6, 6, 1]) (r 5 0 [0, 0, 0, 8, 0, 0, 0, 8, 0, 0, 0, 0, 12, 12, 2, 0,
  0, 2, 1, 4, 0, 1, 6, 6]) (r 10 5 [0, 0, 0, 8, 0, 8, 0, 18, 0, 0, 0, 0, 12, 22, 12, 10, 0, 0, 6, 14, 0, 4, 6, 11])) (g 11 1)
  z z) (g 10 1) z z) (g 9 1) z z) (g 8 1) z z) (g 7 1) z z) (g 6 1) z z)) (p (b 12 0 (r 5 0 [15, 6, 6, 23, 22, 0, 0, 0, 0, 0,
  0, 14, 27, 26, 8, 15, 14, 2, 7, 19, 18, 1, 21, 20]) (r 5 (-5) [6, 11, 8, 19, 19, 0, 0, 0, 0, 0, 0, 0, 28, 23, 0, 1, 11, 12,
  4, 10, 15, 6, 17, 17]) (r 5 0 [1, 6, 6, 9, 14, 0, 0, 0, 4, 0, 0, 0, 13, 18, 8, 1, 6, 2, 7, 5, 10, 1, 7, 12]) (r 10 5 [0, 6,
  11, 8, 19, 19, 0, 0, 0, 0, 0, 0, 12, 28, 23, 0, 1, 11, 17, 4, 10, 15, 6, 17])))) (p (g 23 1)) (p z) (p z)) (p (g 22 1)) (p
  z) (p z)) (p (g 0 1)) (p z) (p z)) (p (g 20 1)) (p z) (p z)) (p (g 19 1)) (p z) (p z)) (p (g 18 1)) (p z) (p z)))

/-- The case tree for the movers 222 of the shapes `A`, `C`, `B`. -/
def t222 : Tl :=
  (d 216 0 (d 217 0 (d 218 0 (d 219 0 (d 220 0 (d 221 0 v15 (p z) (p z) (p z)) (p z) (p z) (p z)) (p z) (p z) (p z)) (p z) (p
  z) (p z)) (p z) (p z) (p z)) (p z) (p z) (p z))

def u16 : Ct := (r (-5) 5 [0, 0, 17, 8, 0, 0, 0, 0, 0, 6, 0, 8, 0, 0, 0, 0, 0, 6, 6, 11, 6, 2, 2, 4])
def u17 : Ct := (b 408 1 (l 302 0 6) (b 12 0 u16 u16 (l 215 0 7) (l 30 0 2)) z z)
def u18 : Ct := (r 5 10 [0, 0, 10, 0, 0, 2, 0, 0, 8, 0, 2, 0, 0, 0, 1, 0, 6, 0, 11, 6, 4, 2, 2, 6])
def u19 : Ct := (b 12 0 (l 86 0 7) (l 12 0 2) u18 u18)
def u20 : Ct := (r (-5) 5 [0, 0, 17, 8, 0, 0, 0, 0, 0, 6, 0, 9, 0, 0, 13, 0, 0, 6, 6, 11, 6, 2, 2, 5])
def u21 : Ct := (r 5 10 [0, 0, 11, 0, 0, 2, 0, 0, 9, 0, 2, 0, 0, 0, 2, 0, 6, 13, 11, 6, 5, 2, 2, 6])
def u22 : Ct := (r (-5) 5 [0, 0, 17, 8, 0, 0, 0, 0, 0, 6, 0, 8, 0, 6, 0, 0, 0, 6, 6, 11, 6, 2, 2, 4])
def u23 : Ct := (r 5 10 [0, 12, 10, 0, 0, 2, 0, 0, 8, 0, 3, 0, 0, 0, 1, 0, 6, 0, 11, 6, 4, 2, 2, 6])
def v24 : Tl :=
  (p (b 240 0 (l 222 0 2) (b 378 1 (l 223 0 4) (b 6 0 (b 228 0 (b 246 0 (l 228 0 2) (b 414 1 (l 230 0 4) (b 12 0 (r (-5) 5 [0,
  0, 0, 8, 0, 0, 0, 0, 0, 6, 0, 2, 0, 6, 0, 0, 0, 6, 6, 11, 6, 2, 2, 2]) (b 12 1 (r (-5) 5 [0, 0, 12, 8, 0, 0, 0, 0, 0, 6, 0,
  3, 0, 6, 0, 0, 0, 6, 6, 11, 6, 2, 2, 2]) (l 12 0 2) z z) (l 210 0 5) (l 30 0 2)) z z) (l 285 0 6) z) (b 246 0 (b 300 1 (l
  251 0 4) (b 12 0 (l 84 0 5) (l 12 0 2) (r 5 10 [0, 0, 9, 0, 0, 0, 0, 0, 7, 0, 2, 0, 0, 0, 0, 0, 6, 11, 11, 6, 3, 2, 2, 6])
  (b 12 1 (r 5 10 [0, 0, 8, 0, 0, 0, 0, 0, 6, 0, 2, 0, 0, 0, 0, 0, 6, 0, 11, 6, 2, 2, 2, 6]) (l 30 0 2) z z)) z z) (b 264 1 (b
  300 1 u17 (b 408 1 u19 (b 12 0 u20 (l 12 0 2) u21 (l 30 0 2)) z z) z z) (b 300 1 (b 408 1 (l 302 0 6) (b 12 0 u22 u22 (l 215
  0 7) (l 30 0 2)) z z) (b 408 1 u19 (b 12 0 (r (-5) 5 [0, 0, 17, 8, 0, 0, 0, 0, 0, 6, 0, 9, 0, 6, 13, 0, 0, 6, 6, 11, 6, 2,
  2, 5]) (l 12 0 2) u21 (l 30 0 2)) z z) z z) z z) (l 285 0 6) z) (l 372 0 6) z) (b 6 1 (b 228 0 (b 246 0 (l 228 0 2) (b 414 1
  (l 230 0 4) (b 12 0 (r (-5) 5 [0, 0, 0, 8, 0, 0, 0, 0, 0, 6, 0, 2, 0, 0, 0, 0, 0, 6, 6, 11, 6, 2, 2, 2]) (b 12 1 (r (-5) 5
  [0, 0, 12, 8, 0, 0, 0, 0, 0, 6, 0, 3, 0, 0, 0, 0, 0, 6, 6, 11, 6, 2, 2, 2]) (l 12 0 2) z z) (l 210 0 5) (l 30 0 2)) z z) (l
  285 0 6) z) (b 246 0 (b 300 1 (l 251 0 4) (b 12 0 (l 84 0 5) (l 12 0 2) (r 5 10 [0, 12, 9, 0, 0, 0, 0, 0, 7, 0, 3, 0, 0, 0,
  0, 0, 6, 11, 11, 6, 3, 2, 2, 6]) (b 12 1 (r 5 10 [0, 12, 8, 0, 0, 0, 0, 0, 6, 0, 3, 0, 0, 0, 0, 0, 6, 0, 11, 6, 2, 2, 2, 6])
  (l 30 0 2) z z)) z z) (b 300 1 u17 (b 408 1 (b 12 0 (l 86 0 7) (l 12 0 2) u23 u23) (b 12 0 u20 (l 12 0 2) (r 5 10 [0, 12,
  11, 0, 0, 2, 0, 0, 9, 0, 3, 0, 0, 0, 2, 0, 6, 13, 11, 6, 5, 2, 2, 6]) (l 30 0 2)) z z) z z) (l 285 0 6) z) (l 372 0 6) z) (l
  6 0 2) z z) (l 168 0 5) (l 24 0 2)) z z) (l 242 0 6) z))
def v25 : Tl := (h 0 .A 5 4 .A 1 4 .A 3 4)
def v26 : Tl := (h 0 .A 5 4 .A 1 5 .A 3 4)
def v27 : Tl := (d 6 0 (p (l 42 0 5)) (p (l 6 0 2)) v25 (d 6 1 v26 (p (l 24 0 2)) (p z) (p z)))
def u28 : Ct := (r (-5) 5 [0, 17, 0, 8, 0, 0, 0, 0, 0, 6, 13, 2, 0, 0, 0, 0, 0, 6, 6, 11, 6, 2, 4, 2])
def v29 : Tl := (p (b 366 1 (l 259 0 6) (b 6 0 u28 u28 (l 172 0 7) (l 24 0 2)) z z))
def v30 : Tl := (d 6 0 (p (l 43 0 7)) (p (l 6 0 2)) v25 v26)
def v31 : Tl := (p (r (-5) 5 [0, 17, 0, 8, 1, 0, 0, 0, 0, 6, 14, 2, 0, 23, 0, 0, 0, 6, 6, 11, 6, 2, 5, 2]))
def v32 : Tl := (d 366 1 v30 (d 6 0 v31 (p (l 6 0 2)) v25 (p (l 24 0 2))) (p z) (p z))
def v33 : Tl := (h 0 .A 2 5 .A 1 4 .A 3 4)
def v34 : Tl := (h 0 .A 2 5 .A 1 5 .A 3 4)
def v35 : Tl := (d 6 0 (p (l 42 0 5)) (p (l 6 0 2)) v33 (d 6 1 v34 (p (l 24 0 2)) (p z) (p z)))
def u36 : Ct := (r (-5) 5 [0, 17, 12, 8, 0, 0, 0, 0, 0, 6, 13, 3, 0, 0, 0, 0, 0, 6, 6, 11, 6, 2, 4, 2])
def v37 : Tl := (p (b 366 1 (l 259 0 6) (b 6 0 u36 u36 (l 172 0 7) (l 24 0 2)) z z))
def v38 : Tl := (d 6 0 (p (l 43 0 7)) (p (l 6 0 2)) v33 v34)
def v39 : Tl := (p (r (-5) 5 [0, 17, 12, 8, 1, 0, 0, 0, 0, 6, 14, 3, 0, 23, 0, 0, 0, 6, 6, 11, 6, 2, 5, 2]))
def u40 : Ct :=
  (b 12 0 (l 84 0 5) (l 12 0 2) (r 10 5 [0, 9, 0, 0, 0, 0, 0, 7, 0, 2, 0, 0, 0, 0, 0, 6, 11, 6, 6, 3, 2, 2, 6, 11]) (b 12 1 (r
  10 5 [0, 9, 0, 0, 0, 0, 0, 7, 0, 2, 0, 0, 0, 0, 0, 6, 11, 0, 6, 3, 2, 2, 6, 11]) (l 30 0 2) z z))
def v41 : Tl := (d 12 0 v25 v33 (p (l 215 0 7)) (p (l 30 0 2)))
def u42 : Ct := (r 10 5 [0, 8, 0, 0, 0, 17, 0, 6, 13, 2, 0, 0, 0, 0, 0, 6, 0, 0, 6, 2, 4, 2, 6, 11])
def v43 : Tl := (p (b 12 0 (l 86 0 7) (l 12 0 2) u42 u42))
def v44 : Tl := (p (r 10 5 [0, 8, 1, 0, 0, 17, 0, 6, 14, 2, 0, 0, 0, 0, 0, 6, 0, 23, 6, 2, 5, 2, 6, 11]))
def u45 : Ct := (r 10 5 [0, 9, 0, 0, 0, 17, 0, 7, 13, 2, 0, 0, 0, 0, 0, 6, 11, 0, 6, 3, 4, 2, 6, 11])
def v46 : Tl :=
  (d 366 1 (d 402 1 v43 (d 12 0 v25 (p (l 12 0 2)) v44 (p (l 30 0 2))) (p z) (p z)) (d 402 1 (p (b 12 0 (l 86 0 7) (l 12 0 2)
  u45 u45)) (d 12 0 v25 (p (l 12 0 2)) (p (r 10 5 [0, 9, 1, 0, 0, 17, 0, 7, 14, 2, 0, 0, 0, 0, 0, 6, 11, 23, 6, 3, 5, 2, 6,
  11])) (p (l 30 0 2))) (p z) (p z)) (p z) (p z))
def u47 : Ct :=
  (b 12 0 (l 84 0 5) (l 12 0 2) (r 10 5 [0, 8, 0, 0, 0, 0, 0, 6, 0, 2, 0, 0, 0, 0, 0, 6, 0, 6, 6, 2, 2, 2, 6, 11]) (b 12 1 (r
  10 5 [0, 8, 0, 0, 0, 0, 0, 6, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 6, 2, 2, 2, 6, 11]) (l 30 0 2) z z))
def v48 : Tl := (d 12 0 v26 v34 (p (l 215 0 7)) (p (l 30 0 2)))
def v49 : Tl := (d 402 1 v43 (d 12 0 v26 (p (l 12 0 2)) v44 (p (l 30 0 2))) (p z) (p z))
def u50 : Ct := (r 5 10 [0, 17, 9, 0, 0, 0, 0, 0, 7, 0, 8, 0, 0, 0, 0, 0, 6, 11, 11, 6, 3, 2, 4, 6])
def u51 : Ct := (b 366 1 (l 259 0 6) (b 6 0 u50 u50 (l 172 0 7) (l 24 0 2)) z z)
def u52 : Ct := (r 10 5 [0, 10, 0, 0, 2, 0, 0, 8, 0, 2, 0, 0, 0, 1, 0, 6, 0, 6, 6, 4, 2, 2, 6, 11])
def u53 : Ct := (b 6 0 (l 43 0 7) (l 6 0 2) u52 u52)
def u54 : Ct := (r 5 10 [0, 17, 9, 0, 0, 0, 0, 0, 7, 0, 9, 0, 0, 13, 0, 0, 6, 11, 11, 6, 3, 2, 5, 6])
def u55 : Ct := (r 10 5 [0, 11, 0, 0, 2, 0, 0, 9, 0, 2, 0, 0, 0, 2, 0, 6, 13, 6, 6, 5, 2, 2, 6, 11])
def u56 : Ct := (r 5 10 [0, 17, 8, 0, 0, 0, 0, 0, 6, 0, 8, 0, 0, 0, 0, 0, 6, 0, 11, 6, 2, 2, 4, 6])
def u57 : Ct := (b 366 1 (l 259 0 6) (b 6 0 u56 u56 (l 172 0 7) (l 24 0 2)) z z)
def u58 : Ct := (r 10 5 [0, 10, 0, 0, 2, 0, 0, 8, 0, 2, 0, 0, 0, 1, 0, 6, 0, 0, 6, 4, 2, 2, 6, 11])
def u59 : Ct := (b 6 0 (l 43 0 7) (l 6 0 2) u58 u58)
def u60 : Ct := (r 5 10 [0, 17, 8, 0, 0, 0, 0, 0, 6, 0, 9, 0, 0, 13, 0, 0, 6, 0, 11, 6, 2, 2, 5, 6])
def u61 : Ct := (r 10 5 [0, 11, 0, 0, 2, 0, 0, 9, 0, 2, 0, 0, 0, 2, 0, 6, 13, 0, 6, 5, 2, 2, 6, 11])
def u62 : Ct := (r (-5) 5 [0, 17, 17, 8, 0, 0, 0, 0, 0, 6, 13, 8, 0, 0, 0, 0, 0, 6, 6, 11, 6, 2, 4, 4])
def u63 : Ct := (r 5 10 [0, 17, 10, 0, 0, 2, 0, 0, 8, 0, 8, 0, 0, 0, 1, 0, 6, 0, 11, 6, 4, 2, 4, 6])
def u64 : Ct :=
  (b 294 1 (b 402 1 (l 302 0 6) (b 12 0 u62 u62 (l 215 0 7) (l 30 0 2)) z z) (b 402 1 (b 12 0 (l 86 0 7) (l 12 0 2) u63 u63)
  (b 12 0 (r (-5) 5 [0, 17, 17, 8, 0, 0, 0, 0, 0, 6, 13, 9, 0, 0, 13, 0, 0, 6, 6, 11, 6, 2, 4, 5]) (l 12 0 2) (r 5 10 [0, 17,
  11, 0, 0, 2, 0, 0, 9, 0, 8, 0, 0, 0, 2, 0, 6, 13, 11, 6, 5, 2, 4, 6]) (l 30 0 2)) z z) z z)
def v65 : Tl := (p (b 366 1 (l 259 0 6) (b 6 0 u64 u64 (l 172 0 7) (l 24 0 2)) z z))
def v66 : Tl := (p (r (-5) 5 [0, 17, 17, 8, 1, 0, 0, 0, 0, 6, 14, 8, 0, 23, 0, 0, 0, 6, 6, 11, 6, 2, 5, 4]))
def u67 : Ct := (r 10 5 [0, 10, 0, 0, 2, 17, 0, 8, 13, 2, 0, 0, 0, 1, 0, 6, 0, 0, 6, 4, 4, 2, 6, 11])
def v68 : Tl := (p (b 12 0 (l 86 0 7) (l 12 0 2) u67 u67))
def v69 : Tl := (p (r 10 5 [0, 10, 1, 0, 2, 17, 0, 8, 14, 2, 0, 0, 0, 1, 0, 6, 0, 23, 6, 4, 5, 2, 6, 11]))
def v70 : Tl :=
  (d 6 0 (p (l 43 0 7)) (p (l 6 0 2)) (d 402 1 v68 (d 12 0 v25 (p (l 12 0 2)) v69 (p (l 30 0 2))) (p z) (p z)) (d 402 1 v68 (d
  12 0 v26 (p (l 12 0 2)) v69 (p (l 30 0 2))) (p z) (p z)))
def u71 : Ct := (r 5 10 [0, 17, 10, 0, 0, 2, 0, 0, 8, 0, 9, 0, 0, 13, 1, 0, 6, 0, 11, 6, 4, 2, 5, 6])
def v72 : Tl :=
  (p (b 402 1 (b 12 0 (l 86 0 7) (l 12 0 2) u71 u71) (b 12 0 (r (-5) 5 [0, 17, 17, 8, 1, 0, 0, 0, 0, 6, 14, 9, 0, 23, 13, 0,
  0, 6, 6, 11, 6, 2, 5, 5]) (l 12 0 2) (r 5 10 [0, 17, 11, 0, 0, 2, 0, 0, 9, 0, 9, 0, 0, 13, 2, 0, 6, 13, 11, 6, 5, 2, 5, 6])
  (l 30 0 2)) z z))
def u73 : Ct := (r 10 5 [0, 11, 0, 0, 2, 17, 0, 9, 13, 2, 0, 0, 0, 2, 0, 6, 13, 0, 6, 5, 4, 2, 6, 11])
def v74 : Tl :=
  (d 402 1 (p (b 12 0 (l 86 0 7) (l 12 0 2) u73 u73)) (d 12 0 v25 (p (l 12 0 2)) (p (r 10 5 [0, 11, 1, 0, 2, 17, 0, 9, 14, 2,
  0, 0, 0, 2, 0, 6, 13, 23, 6, 5, 5, 2, 6, 11])) (p (l 30 0 2))) (p z) (p z))
def v75 : Tl := (h 0 .A 5 4 .A 1 4 .A 0 5)
def v76 : Tl := (h 0 .A 5 4 .A 1 5 .A 0 5)
def v77 : Tl := (d 6 0 (p (l 42 0 5)) (p (l 6 0 2)) v75 (d 6 1 v76 (p (l 24 0 2)) (p z) (p z)))
def v78 : Tl := (d 6 0 (p (l 43 0 7)) (p (l 6 0 2)) v75 v76)
def v79 : Tl := (d 366 1 v78 (d 6 0 v31 (p (l 6 0 2)) v75 (p (l 24 0 2))) (p z) (p z))
def v80 : Tl := (h 0 .A 2 5 .A 1 4 .A 0 5)
def v81 : Tl := (h 0 .A 2 5 .A 1 5 .A 0 5)
def v82 : Tl := (d 6 0 (p (l 42 0 5)) (p (l 6 0 2)) v80 (d 6 1 v81 (p (l 24 0 2)) (p z) (p z)))
def v83 : Tl := (d 6 0 (p (l 43 0 7)) (p (l 6 0 2)) v80 v81)
def v84 : Tl := (d 12 0 v75 v80 (p (l 215 0 7)) (p (l 30 0 2)))
def u85 : Ct := (r 10 5 [12, 8, 0, 0, 0, 17, 0, 6, 13, 3, 0, 0, 0, 0, 0, 6, 0, 0, 6, 2, 4, 2, 6, 11])
def v86 : Tl := (p (b 12 0 (l 86 0 7) (l 12 0 2) u85 u85))
def v87 : Tl := (p (r 10 5 [12, 8, 1, 0, 0, 17, 0, 6, 14, 3, 0, 0, 0, 0, 0, 6, 0, 23, 6, 2, 5, 2, 6, 11]))
def u88 : Ct := (r 10 5 [12, 9, 0, 0, 0, 17, 0, 7, 13, 3, 0, 0, 0, 0, 0, 6, 11, 0, 6, 3, 4, 2, 6, 11])
def v89 : Tl := (d 12 0 v76 v81 (p (l 215 0 7)) (p (l 30 0 2)))
def u90 : Ct := (r 10 5 [12, 10, 0, 0, 2, 0, 0, 8, 0, 3, 0, 0, 0, 1, 0, 6, 0, 6, 6, 4, 2, 2, 6, 11])
def u91 : Ct := (r 10 5 [12, 10, 0, 0, 2, 0, 0, 8, 0, 3, 0, 0, 0, 1, 0, 6, 0, 0, 6, 4, 2, 2, 6, 11])
def u92 : Ct := (r 10 5 [12, 10, 0, 0, 2, 17, 0, 8, 13, 3, 0, 0, 0, 1, 0, 6, 0, 0, 6, 4, 4, 2, 6, 11])
def v93 : Tl := (p (b 12 0 (l 86 0 7) (l 12 0 2) u92 u92))
def v94 : Tl := (p (r 10 5 [12, 10, 1, 0, 2, 17, 0, 8, 14, 3, 0, 0, 0, 1, 0, 6, 0, 23, 6, 4, 5, 2, 6, 11]))
def u95 : Ct := (r 10 5 [12, 11, 0, 0, 2, 17, 0, 9, 13, 3, 0, 0, 0, 2, 0, 6, 13, 0, 6, 5, 4, 2, 6, 11])
def v96 : Tl :=
  (d 228 0 (d 246 0 (p (l 228 0 2)) (d 402 1 (p (l 230 0 4)) (d 12 0 (d 240 0 (d 258 1 (p (l 244 0 4)) v77 (p z) (p z)) (d 258
  1 v29 (d 294 1 v79 v79 (p z) (p z)) (p z) (p z)) (p (l 242 0 6)) (p z)) (d 12 1 (d 240 0 (d 258 1 (p (l 244 0 4)) v82 (p z)
  (p z)) (d 258 1 v37 (d 366 1 v83 (d 6 0 v39 (p (l 6 0 2)) v80 (p (l 24 0 2))) (p z) (p z)) (p z) (p z)) (p (l 242 0 6)) (p
  z)) (p (l 12 0 2)) (p z) (p z)) (p (l 210 0 5)) (p (l 30 0 2))) (p z) (p z)) (p (l 285 0 6)) (p z)) (d 240 0 (d 258 1 (p (l
  244 0 4)) (d 6 0 (p (l 42 0 5)) (p (l 6 0 2)) (d 246 0 (p (b 294 1 (l 251 0 4) (b 12 0 (l 84 0 5) (l 12 0 2) (r 10 5 [12, 9,
  0, 0, 0, 0, 0, 7, 0, 3, 0, 0, 0, 0, 0, 6, 11, 6, 6, 3, 2, 2, 6, 11]) (b 12 1 (r 10 5 [12, 9, 0, 0, 0, 0, 0, 7, 0, 3, 0, 0,
  0, 0, 0, 6, 11, 0, 6, 3, 2, 2, 6, 11]) (l 30 0 2) z z)) z z)) (d 294 1 (d 402 1 (p (l 302 0 6)) v84 (p z) (p z)) (d 366 1 (d
  402 1 v86 (d 12 0 v75 (p (l 12 0 2)) v87 (p (l 30 0 2))) (p z) (p z)) (d 402 1 (p (b 12 0 (l 86 0 7) (l 12 0 2) u88 u88)) (d
  12 0 v75 (p (l 12 0 2)) (p (r 10 5 [12, 9, 1, 0, 0, 17, 0, 7, 14, 3, 0, 0, 0, 0, 0, 6, 11, 23, 6, 3, 5, 2, 6, 11])) (p (l 30
  0 2))) (p z) (p z)) (p z) (p z)) (p z) (p z)) (p (l 285 0 6)) (p z)) (d 6 1 (d 246 0 (p (b 294 1 (l 251 0 4) (b 12 0 (l 84 0
  5) (l 12 0 2) (r 10 5 [12, 8, 0, 0, 0, 0, 0, 6, 0, 3, 0, 0, 0, 0, 0, 6, 0, 6, 6, 2, 2, 2, 6, 11]) (b 12 1 (r 10 5 [12, 8, 0,
  0, 0, 0, 0, 6, 0, 3, 0, 0, 0, 0, 0, 6, 0, 0, 6, 2, 2, 2, 6, 11]) (l 30 0 2) z z)) z z)) (d 294 1 (d 402 1 (p (l 302 0 6))
  v89 (p z) (p z)) (d 402 1 v86 (d 12 0 v76 (p (l 12 0 2)) v87 (p (l 30 0 2))) (p z) (p z)) (p z) (p z)) (p (l 285 0 6)) (p
  z)) (p (l 24 0 2)) (p z) (p z))) (p z) (p z)) (d 246 0 (p (b 294 1 (l 251 0 4) (b 12 0 (l 84 0 5) (l 12 0 2) (b 258 1 u51 (b
  366 1 (b 6 0 (l 43 0 7) (l 6 0 2) u90 u90) (b 6 0 u54 (l 6 0 2) (r 10 5 [12, 11, 0, 0, 2, 0, 0, 9, 0, 3, 0, 0, 0, 2, 0, 6,
  13, 6, 6, 5, 2, 2, 6, 11]) (l 24 0 2)) z z) z z) (b 12 1 (b 258 1 u57 (b 366 1 (b 6 0 (l 43 0 7) (l 6 0 2) u91 u91) (b 6 0
  u60 (l 6 0 2) (r 10 5 [12, 11, 0, 0, 2, 0, 0, 9, 0, 3, 0, 0, 0, 2, 0, 6, 13, 0, 6, 5, 2, 2, 6, 11]) (l 24 0 2)) z z) z z) (l
  30 0 2) z z)) z z)) (d 258 1 v65 (d 294 1 (d 402 1 (p (l 302 0 6)) (d 12 0 (d 366 1 v78 (d 6 0 v66 (p (l 6 0 2)) v75 (p (l
  24 0 2))) (p z) (p z)) (d 366 1 v83 (d 6 0 v66 (p (l 6 0 2)) v80 (p (l 24 0 2))) (p z) (p z)) (p (l 215 0 7)) (p (l 30 0
  2))) (p z) (p z)) (d 366 1 (d 6 0 (p (l 43 0 7)) (p (l 6 0 2)) (d 402 1 v93 (d 12 0 v75 (p (l 12 0 2)) v94 (p (l 30 0 2)))
  (p z) (p z)) (d 402 1 v93 (d 12 0 v76 (p (l 12 0 2)) v94 (p (l 30 0 2))) (p z) (p z))) (d 6 0 v72 (p (l 6 0 2)) (d 402 1 (p
  (b 12 0 (l 86 0 7) (l 12 0 2) u95 u95)) (d 12 0 v75 (p (l 12 0 2)) (p (r 10 5 [12, 11, 1, 0, 2, 17, 0, 9, 14, 3, 0, 0, 0, 2,
  0, 6, 13, 23, 6, 5, 5, 2, 6, 11])) (p (l 30 0 2))) (p z) (p z)) (p (l 24 0 2))) (p z) (p z)) (p z) (p z)) (p z) (p z)) (p (l
  285 0 6)) (p z)) (p (l 242 0 6)) (p z)) (p (l 372 0 6)) (p z))
def u97 : Ct :=
  (b 246 0 (l 228 0 2) (b 414 1 (l 230 0 4) (b 12 0 (r (-5) 5 [0, 0, 0, 9, 0, 0, 0, 0, 0, 7, 0, 2, 11, 0, 0, 0, 0, 6, 6, 11,
  6, 3, 2, 2]) (b 12 1 (r (-5) 5 [0, 0, 12, 9, 0, 0, 0, 0, 0, 7, 0, 3, 11, 0, 0, 0, 0, 6, 6, 11, 6, 3, 2, 2]) (l 12 0 2) z z)
  (l 210 0 5) (l 30 0 2)) z z) (l 285 0 6) z)
def u98 : Ct :=
  (b 12 0 (l 84 0 5) (l 12 0 2) (r 5 10 [0, 0, 9, 0, 0, 0, 0, 0, 7, 0, 2, 0, 6, 0, 0, 0, 6, 11, 11, 6, 3, 2, 2, 6]) (b 12 1 (r
  5 10 [0, 0, 8, 0, 0, 0, 0, 0, 6, 0, 2, 0, 6, 0, 0, 0, 6, 0, 11, 6, 2, 2, 2, 6]) (l 30 0 2) z z))
def u99 : Ct := (r (-5) 5 [0, 0, 17, 9, 0, 0, 0, 0, 0, 7, 0, 8, 11, 0, 0, 0, 0, 6, 6, 11, 6, 3, 2, 4])
def u100 : Ct := (b 408 1 (l 302 0 6) (b 12 0 u99 u99 (l 215 0 7) (l 30 0 2)) z z)
def u101 : Ct := (r 5 10 [0, 0, 10, 0, 0, 2, 0, 0, 8, 0, 2, 0, 6, 0, 1, 0, 6, 0, 11, 6, 4, 2, 2, 6])
def u102 : Ct := (b 12 0 (l 86 0 7) (l 12 0 2) u101 u101)
def u103 : Ct := (r (-5) 5 [0, 0, 17, 9, 0, 0, 0, 0, 0, 7, 0, 9, 11, 0, 13, 0, 0, 6, 6, 11, 6, 3, 2, 5])
def u104 : Ct := (r 5 10 [0, 0, 11, 0, 0, 2, 0, 0, 9, 0, 2, 0, 6, 0, 2, 0, 6, 13, 11, 6, 5, 2, 2, 6])
def u105 : Ct := (r 5 10 [0, 12, 10, 0, 0, 2, 0, 0, 8, 0, 3, 0, 6, 0, 1, 0, 6, 0, 11, 6, 4, 2, 2, 6])
def u106 : Ct := (r (-5) 5 [0, 17, 17, 9, 0, 0, 0, 0, 0, 7, 13, 8, 11, 0, 0, 0, 0, 6, 6, 11, 6, 3, 4, 4])
def u107 : Ct := (r 5 10 [0, 17, 10, 0, 0, 2, 0, 0, 8, 0, 8, 0, 6, 0, 1, 0, 6, 0, 11, 6, 4, 2, 4, 6])
def u108 : Ct :=
  (b 228 0 (b 246 0 (l 228 0 2) (b 402 1 (l 230 0 4) (b 12 0 (r (-5) 5 [0, 17, 0, 9, 0, 0, 0, 0, 0, 7, 13, 2, 11, 0, 0, 0, 0,
  6, 6, 11, 6, 3, 4, 2]) (b 12 1 (r (-5) 5 [0, 17, 12, 9, 0, 0, 0, 0, 0, 7, 13, 3, 11, 0, 0, 0, 0, 6, 6, 11, 6, 3, 4, 2]) (l
  12 0 2) z z) (l 210 0 5) (l 30 0 2)) z z) (l 285 0 6) z) (b 246 0 (b 294 1 (l 251 0 4) (b 12 0 (l 84 0 5) (l 12 0 2) (r 5 10
  [0, 17, 9, 0, 0, 0, 0, 0, 7, 0, 8, 0, 6, 0, 0, 0, 6, 11, 11, 6, 3, 2, 4, 6]) (b 12 1 (r 5 10 [0, 17, 8, 0, 0, 0, 0, 0, 6, 0,
  8, 0, 6, 0, 0, 0, 6, 0, 11, 6, 2, 2, 4, 6]) (l 30 0 2) z z)) z z) (b 294 1 (b 402 1 (l 302 0 6) (b 12 0 u106 u106 (l 215 0
  7) (l 30 0 2)) z z) (b 402 1 (b 12 0 (l 86 0 7) (l 12 0 2) u107 u107) (b 12 0 (r (-5) 5 [0, 17, 17, 9, 0, 0, 0, 0, 0, 7, 13,
  9, 11, 0, 13, 0, 0, 6, 6, 11, 6, 3, 4, 5]) (l 12 0 2) (r 5 10 [0, 17, 11, 0, 0, 2, 0, 0, 9, 0, 8, 0, 6, 0, 2, 0, 6, 13, 11,
  6, 5, 2, 4, 6]) (l 30 0 2)) z z) z z) (l 285 0 6) z) (l 372 0 6) z)
def u109 : Ct := (r (-5) 5 [0, 0, 0, 9, 0, 0, 0, 0, 0, 7, 0, 2, 11, 6, 0, 0, 0, 6, 6, 11, 6, 3, 2, 2])
def u110 : Ct := (r (-5) 5 [0, 0, 17, 9, 0, 0, 0, 0, 0, 7, 0, 8, 11, 6, 0, 0, 0, 6, 6, 11, 6, 3, 2, 4])
def v111 : Tl :=
  (d 240 0 v27 (d 366 1 v30 (d 6 0 (p (r (-5) 5 [0, 17, 0, 9, 1, 0, 0, 0, 0, 7, 14, 2, 11, 23, 0, 0, 0, 6, 6, 11, 6, 3, 5,
  2])) (p (l 6 0 2)) v25 (p (l 24 0 2))) (p z) (p z)) (p (l 242 0 6)) (p z))
def v112 : Tl := (p (r (-5) 5 [0, 17, 17, 9, 1, 0, 0, 0, 0, 7, 14, 8, 11, 23, 0, 0, 0, 6, 6, 11, 6, 3, 5, 4]))
def u113 : Ct := (r 5 10 [0, 17, 10, 0, 0, 2, 0, 0, 8, 0, 9, 0, 6, 13, 1, 0, 6, 0, 11, 6, 4, 2, 5, 6])
def v114 : Tl :=
  (d 306 1 (d 306 2 (d 342 1 (p (l 216 0 4)) (d 0 0 (d 19 1 (d 20 1 (d 0 1 (d 22 1 (d 23 1 (d 222 0 (p (b 240 0 (l 222 0 2) (b
  378 1 (l 223 0 4) (b 6 0 (b 228 0 (b 246 0 (l 228 0 2) (b 414 1 (l 230 0 4) (b 12 0 u109 (r (-5) 5 [0, 0, 12, 9, 0, 0, 0, 0,
  0, 7, 0, 3, 11, 6, 0, 0, 0, 6, 6, 11, 6, 3, 2, 2]) (l 210 0 5) (l 30 0 2)) z z) (l 285 0 6) z) (b 246 0 (l 251 0 4) (b 408 1
  (l 302 0 6) (b 12 0 u110 u110 (l 215 0 7) (l 30 0 2)) z z) (l 285 0 6) z) (l 372 0 6) z) (l 6 0 2) (l 168 0 5) (l 24 0 2)) z
  z) (l 242 0 6) z)) (d 228 0 (d 246 0 (p (l 228 0 2)) (d 402 1 (p (l 230 0 4)) (d 12 0 v111 (d 240 0 v35 (d 366 1 v38 (d 6 0
  (p (r (-5) 5 [0, 17, 12, 9, 1, 0, 0, 0, 0, 7, 14, 3, 11, 23, 0, 0, 0, 6, 6, 11, 6, 3, 5, 2])) (p (l 6 0 2)) v33 (p (l 24 0
  2))) (p z) (p z)) (p (l 242 0 6)) (p z)) (p (l 210 0 5)) (p (l 30 0 2))) (p z) (p z)) (p (l 285 0 6)) (p z)) (d 246 0 (p (l
  251 0 4)) (d 402 1 (p (l 302 0 6)) (d 12 0 (d 240 0 v27 (d 366 1 v30 (d 6 0 v112 (p (l 6 0 2)) v25 (p (l 24 0 2))) (p z) (p
  z)) (p (l 242 0 6)) (p z)) (d 240 0 v35 (d 366 1 v38 (d 6 0 v112 (p (l 6 0 2)) v33 (p (l 24 0 2))) (p z) (p z)) (p (l 242 0
  6)) (p z)) (p (l 215 0 7)) (p (l 30 0 2))) (p z) (p z)) (p (l 285 0 6)) (p z)) (p (l 372 0 6)) (p z)) (p (l 335 0 6)) (p z))
  (p (g 23 1)) (p z) (p z)) (p (g 22 1)) (p z) (p z)) (p (g 0 1)) (p z) (p z)) (p (g 20 1)) (p z) (p z)) (p (g 19 1)) (p z) (p
  z)) (p (l 0 0 2)) (p (l 126 0 5)) (p (l 18 0 2))) (p z) (p z)) (p (g 306 2)) (p z) (p z)) (d 342 1 (p (b 342 2 (l 216 0 4)
  (g 342 2) z z)) (d 0 0 (d 18 1 (d 19 1 (d 20 1 (d 0 1 (d 22 1 (d 23 1 (d 222 0 (p (b 240 0 (l 222 0 2) (b 378 1 (l 223 0 4)
  (b 6 0 (b 228 0 (b 246 0 (l 228 0 2) (b 414 1 (l 230 0 4) (b 12 0 u109 (l 12 0 2) (l 210 0 5) (l 30 0 2)) z z) (l 285 0 6)
  z) (b 246 0 u98 (b 408 1 u102 (b 12 0 (r (-5) 5 [0, 0, 17, 9, 0, 0, 0, 0, 0, 7, 0, 9, 11, 6, 13, 0, 0, 6, 6, 11, 6, 3, 2,
  5]) (l 12 0 2) u104 (l 30 0 2)) z z) (l 285 0 6) z) (l 372 0 6) z) (l 6 0 2) (l 168 0 5) (l 24 0 2)) z z) (l 242 0 6) z)) (d
  228 0 (d 246 0 (p (l 228 0 2)) (d 402 1 (p (l 230 0 4)) (d 12 0 v111 (p (l 12 0 2)) (p (l 210 0 5)) (p (l 30 0 2))) (p z) (p
  z)) (p (l 285 0 6)) (p z)) (d 240 0 (d 6 0 (p (l 42 0 5)) (p (l 6 0 2)) (d 246 0 (p u40) v46 (p (l 285 0 6)) (p z)) (d 6 1
  (d 246 0 (p u47) v49 (p (l 285 0 6)) (p z)) (p (l 24 0 2)) (p z) (p z))) (d 246 0 (p (b 12 0 (l 84 0 5) (l 12 0 2) (b 366 1
  u53 (b 6 0 (r 5 10 [0, 17, 9, 0, 0, 0, 0, 0, 7, 0, 9, 0, 6, 13, 0, 0, 6, 11, 11, 6, 3, 2, 5, 6]) (l 6 0 2) u55 (l 24 0 2)) z
  z) (b 12 1 (b 366 1 u59 (b 6 0 (r 5 10 [0, 17, 8, 0, 0, 0, 0, 0, 6, 0, 9, 0, 6, 13, 0, 0, 6, 0, 11, 6, 2, 2, 5, 6]) (l 6 0
  2) u61 (l 24 0 2)) z z) (l 30 0 2) z z))) (d 366 1 v70 (d 6 0 (p (b 402 1 (b 12 0 (l 86 0 7) (l 12 0 2) u113 u113) (b 12 0
  (r (-5) 5 [0, 17, 17, 9, 1, 0, 0, 0, 0, 7, 14, 9, 11, 23, 13, 0, 0, 6, 6, 11, 6, 3, 5, 5]) (l 12 0 2) (r 5 10 [0, 17, 11, 0,
  0, 2, 0, 0, 9, 0, 9, 0, 6, 13, 2, 0, 6, 13, 11, 6, 5, 2, 5, 6]) (l 30 0 2)) z z)) (p (l 6 0 2)) v74 (p (l 24 0 2))) (p z) (p
  z)) (p (l 285 0 6)) (p z)) (p (l 242 0 6)) (p z)) (p (l 372 0 6)) (p z)) (p (l 335 0 6)) (p z)) (p (g 23 1)) (p z) (p z)) (p
  (g 22 1)) (p z) (p z)) (p (g 0 1)) (p z) (p z)) (p (g 20 1)) (p z) (p z)) (p (g 19 1)) (p z) (p z)) (p (g 18 1)) (p z) (p
  z)) (p (l 0 0 2)) (p (b 0 1 (l 126 0 5) (g 0 1) z z)) (p (l 18 0 2))) (p z) (p z)) (p z) (p z))
def v115 : Tl :=
  (d 234 1 (d 234 2 (d 342 1 (p (l 216 0 4)) (d 0 0 (d 19 1 (d 20 1 (d 0 1 (d 22 1 (d 23 1 (d 222 0 v24 (d 228 0 (d 246 0 (p
  (l 228 0 2)) (d 402 1 (p (l 230 0 4)) (d 12 0 (d 240 0 (d 258 1 (p (l 244 0 4)) v27 (p z) (p z)) (d 258 1 v29 (d 294 1 v32
  v32 (p z) (p z)) (p z) (p z)) (p (l 242 0 6)) (p z)) (d 12 1 (d 240 0 (d 258 1 (p (l 244 0 4)) v35 (p z) (p z)) (d 258 1 v37
  (d 366 1 v38 (d 6 0 v39 (p (l 6 0 2)) v33 (p (l 24 0 2))) (p z) (p z)) (p z) (p z)) (p (l 242 0 6)) (p z)) (p (l 12 0 2)) (p
  z) (p z)) (p (l 210 0 5)) (p (l 30 0 2))) (p z) (p z)) (p (l 285 0 6)) (p z)) (d 240 0 (d 258 1 (p (l 244 0 4)) (d 6 0 (p (l
  42 0 5)) (p (l 6 0 2)) (d 246 0 (p (b 294 1 (l 251 0 4) u40 z z)) (d 294 1 (d 402 1 (p (l 302 0 6)) v41 (p z) (p z)) v46 (p
  z) (p z)) (p (l 285 0 6)) (p z)) (d 6 1 (d 246 0 (p (b 294 1 (l 251 0 4) u47 z z)) (d 294 1 (d 402 1 (p (l 302 0 6)) v48 (p
  z) (p z)) v49 (p z) (p z)) (p (l 285 0 6)) (p z)) (p (l 24 0 2)) (p z) (p z))) (p z) (p z)) (d 246 0 (p (b 294 1 (l 251 0 4)
  (b 12 0 (l 84 0 5) (l 12 0 2) (b 258 1 u51 (b 366 1 u53 (b 6 0 u54 (l 6 0 2) u55 (l 24 0 2)) z z) z z) (b 12 1 (b 258 1 u57
  (b 366 1 u59 (b 6 0 u60 (l 6 0 2) u61 (l 24 0 2)) z z) z z) (l 30 0 2) z z)) z z)) (d 258 1 v65 (d 294 1 (d 402 1 (p (l 302
  0 6)) (d 12 0 (d 366 1 v30 (d 6 0 v66 (p (l 6 0 2)) v25 (p (l 24 0 2))) (p z) (p z)) (d 366 1 v38 (d 6 0 v66 (p (l 6 0 2))
  v33 (p (l 24 0 2))) (p z) (p z)) (p (l 215 0 7)) (p (l 30 0 2))) (p z) (p z)) (d 366 1 v70 (d 6 0 v72 (p (l 6 0 2)) v74 (p
  (l 24 0 2))) (p z) (p z)) (p z) (p z)) (p z) (p z)) (p (l 285 0 6)) (p z)) (p (l 242 0 6)) (p z)) (p (l 372 0 6)) (p z)) (p
  (l 335 0 6)) (p z)) (p (g 23 1)) (p z) (p z)) (p (g 22 1)) (p z) (p z)) (p (g 0 1)) (p z) (p z)) (p (g 20 1)) (p z) (p z))
  (p (g 19 1)) (p z) (p z)) (d 19 2 (d 20 2 (d 0 2 (d 22 2 (d 23 2 (d 222 0 v24 v96 (p (l 335 0 6)) (p z)) (p (g 23 2)) (p z)
  (p z)) (p (g 22 2)) (p z) (p z)) (p (g 0 2)) (p z) (p z)) (p (g 20 2)) (p z) (p z)) (p (g 19 2)) (p z) (p z)) (p (l 126 0
  5)) (p (l 18 0 2))) (p z) (p z)) (p (g 234 2)) (p z) (p z)) (d 270 1 (p (b 270 2 (b 342 1 (l 216 0 4) (b 0 0 (b 19 1 (b 20 1
  (b 0 1 (b 22 1 (b 23 1 (b 222 0 (b 240 0 (l 222 0 2) (b 378 1 (l 223 0 4) (b 6 0 (b 228 0 u97 (b 246 0 (b 300 1 (l 251 0 4)
  u98 z z) (b 300 1 u100 (b 408 1 u102 (b 12 0 u103 (l 12 0 2) u104 (l 30 0 2)) z z) z z) (l 285 0 6) z) (l 372 0 6) z) (b 228
  0 u97 (b 246 0 (b 300 1 (l 251 0 4) (b 12 0 (l 84 0 5) (l 12 0 2) (r 5 10 [0, 12, 9, 0, 0, 0, 0, 0, 7, 0, 3, 0, 6, 0, 0, 0,
  6, 11, 11, 6, 3, 2, 2, 6]) (b 12 1 (r 5 10 [0, 12, 8, 0, 0, 0, 0, 0, 6, 0, 3, 0, 6, 0, 0, 0, 6, 0, 11, 6, 2, 2, 2, 6]) (l 30
  0 2) z z)) z z) (b 300 1 u100 (b 408 1 (b 12 0 (l 86 0 7) (l 12 0 2) u105 u105) (b 12 0 u103 (l 12 0 2) (r 5 10 [0, 12, 11,
  0, 0, 2, 0, 0, 9, 0, 3, 0, 6, 0, 2, 0, 6, 13, 11, 6, 5, 2, 2, 6]) (l 30 0 2)) z z) z z) (l 285 0 6) z) (l 372 0 6) z) (l 168
  0 5) (l 24 0 2)) z z) (l 242 0 6) z) (b 240 0 (l 244 0 4) (b 366 1 (l 259 0 6) (b 6 0 u108 u108 (l 172 0 7) (l 24 0 2)) z z)
  (l 242 0 6) z) (l 335 0 6) z) (g 23 1) z z) (g 22 1) z z) (g 0 1) z z) (g 20 1) z z) (g 19 1) z z) (l 0 0 2) (l 126 0 5) (l
  18 0 2)) z z) (g 270 2) z z)) v114 (p z) (p z)) (p z) (p z))
def v116 : Tl := (p (b 414 1 (l 415 0 6) (g 414 1) z z))
def u117 : Ct := (r (-5) 5 [2, 0, 17, 10, 0, 0, 0, 0, 0, 8, 0, 8, 0, 0, 0, 1, 0, 6, 6, 11, 6, 4, 2, 4])
def u118 : Ct := (b 396 1 (l 302 0 6) (b 12 0 u117 u117 (l 215 0 7) (l 30 0 2)) z z)
def u119 : Ct := (r 5 10 [17, 0, 10, 0, 0, 2, 0, 0, 8, 13, 2, 0, 0, 0, 1, 0, 6, 0, 11, 6, 4, 4, 2, 6])
def u120 : Ct := (b 12 0 (l 86 0 7) (l 12 0 2) u119 u119)
def u121 : Ct := (r (-5) 5 [2, 0, 17, 10, 0, 0, 0, 0, 0, 8, 0, 9, 0, 0, 13, 1, 0, 6, 6, 11, 6, 4, 2, 5])
def u122 : Ct := (r 5 10 [17, 0, 11, 0, 0, 2, 0, 0, 9, 13, 2, 0, 0, 0, 2, 0, 6, 13, 11, 6, 5, 4, 2, 6])
def u123 : Ct := (r (-5) 5 [2, 0, 17, 10, 0, 0, 0, 0, 0, 8, 0, 8, 0, 6, 0, 1, 0, 6, 6, 11, 6, 4, 2, 4])
def u124 : Ct := (r 5 10 [17, 12, 10, 0, 0, 2, 0, 0, 8, 13, 3, 0, 0, 0, 1, 0, 6, 0, 11, 6, 4, 4, 2, 6])
def v125 : Tl :=
  (p (b 240 0 (l 222 0 2) (b 360 1 (l 223 0 4) (b 6 0 (b 228 0 (b 246 0 (l 228 0 2) (b 396 1 (l 230 0 4) (b 12 0 (r (-5) 5 [2,
  0, 0, 10, 0, 0, 0, 0, 0, 8, 0, 2, 0, 6, 0, 1, 0, 6, 6, 11, 6, 4, 2, 2]) (b 12 1 (r (-5) 5 [2, 0, 12, 10, 0, 0, 0, 0, 0, 8,
  0, 3, 0, 6, 0, 1, 0, 6, 6, 11, 6, 4, 2, 2]) (l 12 0 2) z z) (l 210 0 5) (l 30 0 2)) z z) (l 285 0 6) z) (b 246 0 (b 288 1 (l
  251 0 4) (b 12 0 (l 84 0 5) (l 12 0 2) (r 5 10 [17, 0, 9, 0, 0, 0, 0, 0, 7, 13, 2, 0, 0, 0, 0, 0, 6, 11, 11, 6, 3, 4, 2, 6])
  (b 12 1 (r 5 10 [17, 0, 8, 0, 0, 0, 0, 0, 6, 13, 2, 0, 0, 0, 0, 0, 6, 0, 11, 6, 2, 4, 2, 6]) (l 30 0 2) z z)) z z) (b 252 1
  (b 288 1 u118 (b 396 1 u120 (b 12 0 u121 (l 12 0 2) u122 (l 30 0 2)) z z) z z) (b 288 1 (b 396 1 (l 302 0 6) (b 12 0 u123
  u123 (l 215 0 7) (l 30 0 2)) z z) (b 396 1 u120 (b 12 0 (r (-5) 5 [2, 0, 17, 10, 0, 0, 0, 0, 0, 8, 0, 9, 0, 6, 13, 1, 0, 6,
  6, 11, 6, 4, 2, 5]) (l 12 0 2) u122 (l 30 0 2)) z z) z z) z z) (l 285 0 6) z) (l 372 0 6) z) (b 6 1 (b 228 0 (b 246 0 (l 228
  0 2) (b 396 1 (l 230 0 4) (b 12 0 (r (-5) 5 [2, 0, 0, 10, 0, 0, 0, 0, 0, 8, 0, 2, 0, 0, 0, 1, 0, 6, 6, 11, 6, 4, 2, 2]) (b
  12 1 (r (-5) 5 [2, 0, 12, 10, 0, 0, 0, 0, 0, 8, 0, 3, 0, 0, 0, 1, 0, 6, 6, 11, 6, 4, 2, 2]) (l 12 0 2) z z) (l 210 0 5) (l
  30 0 2)) z z) (l 285 0 6) z) (b 246 0 (b 288 1 (l 251 0 4) (b 12 0 (l 84 0 5) (l 12 0 2) (r 5 10 [17, 12, 9, 0, 0, 0, 0, 0,
  7, 13, 3, 0, 0, 0, 0, 0, 6, 11, 11, 6, 3, 4, 2, 6]) (b 12 1 (r 5 10 [17, 12, 8, 0, 0, 0, 0, 0, 6, 13, 3, 0, 0, 0, 0, 0, 6,
  0, 11, 6, 2, 4, 2, 6]) (l 30 0 2) z z)) z z) (b 288 1 u118 (b 396 1 (b 12 0 (l 86 0 7) (l 12 0 2) u124 u124) (b 12 0 u121 (l
  12 0 2) (r 5 10 [17, 12, 11, 0, 0, 2, 0, 0, 9, 13, 3, 0, 0, 0, 2, 0, 6, 13, 11, 6, 5, 4, 2, 6]) (l 30 0 2)) z z) z z) (l 285
  0 6) z) (l 372 0 6) z) (l 6 0 2) z z) (l 168 0 5) (l 24 0 2)) z z) (l 242 0 6) z))
def u126 : Ct := (r (-5) 5 [2, 17, 0, 10, 0, 0, 0, 0, 0, 8, 13, 2, 0, 0, 0, 1, 0, 6, 6, 11, 6, 4, 4, 2])
def v127 : Tl := (p (b 360 1 (l 259 0 6) (b 6 0 u126 u126 (l 172 0 7) (l 24 0 2)) z z))
def v128 : Tl := (p (r (-5) 5 [2, 17, 0, 10, 1, 0, 0, 0, 0, 8, 14, 2, 0, 23, 0, 1, 0, 6, 6, 11, 6, 4, 5, 2]))
def v129 : Tl := (d 360 1 v30 (d 6 0 v128 (p (l 6 0 2)) v25 (p (l 24 0 2))) (p z) (p z))
def u130 : Ct := (r (-5) 5 [2, 17, 12, 10, 0, 0, 0, 0, 0, 8, 13, 3, 0, 0, 0, 1, 0, 6, 6, 11, 6, 4, 4, 2])
def v131 : Tl := (p (b 360 1 (l 259 0 6) (b 6 0 u130 u130 (l 172 0 7) (l 24 0 2)) z z))
def v132 : Tl := (p (r (-5) 5 [2, 17, 12, 10, 1, 0, 0, 0, 0, 8, 14, 3, 0, 23, 0, 1, 0, 6, 6, 11, 6, 4, 5, 2]))
def v133 : Tl :=
  (p (b 288 1 (l 251 0 4) (b 12 0 (l 84 0 5) (l 12 0 2) (r 10 5 [17, 9, 0, 0, 0, 0, 0, 7, 0, 8, 0, 0, 0, 0, 0, 6, 11, 6, 6, 3,
  2, 4, 6, 11]) (b 12 1 (r 10 5 [17, 9, 0, 0, 0, 0, 0, 7, 0, 8, 0, 0, 0, 0, 0, 6, 11, 0, 6, 3, 2, 4, 6, 11]) (l 30 0 2) z z))
  z z))
def u134 : Ct := (r 10 5 [17, 8, 0, 0, 0, 17, 0, 6, 13, 8, 0, 0, 0, 0, 0, 6, 0, 0, 6, 2, 4, 4, 6, 11])
def v135 : Tl := (p (b 12 0 (l 86 0 7) (l 12 0 2) u134 u134))
def v136 : Tl := (p (r 10 5 [17, 8, 1, 0, 0, 17, 0, 6, 14, 8, 0, 0, 0, 0, 0, 6, 0, 23, 6, 2, 5, 4, 6, 11]))
def u137 : Ct := (r 10 5 [17, 9, 0, 0, 0, 17, 0, 7, 13, 8, 0, 0, 0, 0, 0, 6, 11, 0, 6, 3, 4, 4, 6, 11])
def v138 : Tl := (p (b 12 0 (l 86 0 7) (l 12 0 2) u137 u137))
def v139 : Tl := (p (r 10 5 [17, 9, 1, 0, 0, 17, 0, 7, 14, 8, 0, 0, 0, 0, 0, 6, 11, 23, 6, 3, 5, 4, 6, 11]))
def v140 : Tl :=
  (p (b 288 1 (l 251 0 4) (b 12 0 (l 84 0 5) (l 12 0 2) (r 10 5 [17, 8, 0, 0, 0, 0, 0, 6, 0, 8, 0, 0, 0, 0, 0, 6, 0, 6, 6, 2,
  2, 4, 6, 11]) (b 12 1 (r 10 5 [17, 8, 0, 0, 0, 0, 0, 6, 0, 8, 0, 0, 0, 0, 0, 6, 0, 0, 6, 2, 2, 4, 6, 11]) (l 30 0 2) z z)) z
  z))
def u141 : Ct := (r 5 10 [17, 17, 9, 0, 0, 0, 0, 0, 7, 13, 8, 0, 0, 0, 0, 0, 6, 11, 11, 6, 3, 4, 4, 6])
def u142 : Ct := (r 10 5 [17, 10, 0, 0, 2, 0, 0, 8, 0, 8, 0, 0, 0, 1, 0, 6, 0, 6, 6, 4, 2, 4, 6, 11])
def u143 : Ct := (r 5 10 [17, 17, 8, 0, 0, 0, 0, 0, 6, 13, 8, 0, 0, 0, 0, 0, 6, 0, 11, 6, 2, 4, 4, 6])
def u144 : Ct := (r 10 5 [17, 10, 0, 0, 2, 0, 0, 8, 0, 8, 0, 0, 0, 1, 0, 6, 0, 0, 6, 4, 2, 4, 6, 11])
def v145 : Tl :=
  (p (b 288 1 (l 251 0 4) (b 12 0 (l 84 0 5) (l 12 0 2) (b 252 1 (b 360 1 (l 259 0 6) (b 6 0 u141 u141 (l 172 0 7) (l 24 0 2))
  z z) (b 360 1 (b 6 0 (l 43 0 7) (l 6 0 2) u142 u142) (b 6 0 (r 5 10 [17, 17, 9, 0, 0, 0, 0, 0, 7, 13, 9, 0, 0, 13, 0, 0, 6,
  11, 11, 6, 3, 4, 5, 6]) (l 6 0 2) (r 10 5 [17, 11, 0, 0, 2, 0, 0, 9, 0, 8, 0, 0, 0, 2, 0, 6, 13, 6, 6, 5, 2, 4, 6, 11]) (l
  24 0 2)) z z) z z) (b 12 1 (b 252 1 (b 360 1 (l 259 0 6) (b 6 0 u143 u143 (l 172 0 7) (l 24 0 2)) z z) (b 360 1 (b 6 0 (l 43
  0 7) (l 6 0 2) u144 u144) (b 6 0 (r 5 10 [17, 17, 8, 0, 0, 0, 0, 0, 6, 13, 9, 0, 0, 13, 0, 0, 6, 0, 11, 6, 2, 4, 5, 6]) (l 6
  0 2) (r 10 5 [17, 11, 0, 0, 2, 0, 0, 9, 0, 8, 0, 0, 0, 2, 0, 6, 13, 0, 6, 5, 2, 4, 6, 11]) (l 24 0 2)) z z) z z) (l 30 0 2)
  z z)) z z))
def u146 : Ct := (r (-5) 5 [2, 17, 17, 10, 0, 0, 0, 0, 0, 8, 13, 8, 0, 0, 0, 1, 0, 6, 6, 11, 6, 4, 4, 4])
def u147 : Ct := (r 5 10 [17, 17, 10, 0, 0, 2, 0, 0, 8, 13, 8, 0, 0, 0, 1, 0, 6, 0, 11, 6, 4, 4, 4, 6])
def u148 : Ct :=
  (b 288 1 (b 396 1 (l 302 0 6) (b 12 0 u146 u146 (l 215 0 7) (l 30 0 2)) z z) (b 396 1 (b 12 0 (l 86 0 7) (l 12 0 2) u147
  u147) (b 12 0 (r (-5) 5 [2, 17, 17, 10, 0, 0, 0, 0, 0, 8, 13, 9, 0, 0, 13, 1, 0, 6, 6, 11, 6, 4, 4, 5]) (l 12 0 2) (r 5 10
  [17, 17, 11, 0, 0, 2, 0, 0, 9, 13, 8, 0, 0, 0, 2, 0, 6, 13, 11, 6, 5, 4, 4, 6]) (l 30 0 2)) z z) z z)
def v149 : Tl := (p (b 360 1 (l 259 0 6) (b 6 0 u148 u148 (l 172 0 7) (l 24 0 2)) z z))
def v150 : Tl := (p (r (-5) 5 [2, 17, 17, 10, 1, 0, 0, 0, 0, 8, 14, 8, 0, 23, 0, 1, 0, 6, 6, 11, 6, 4, 5, 4]))
def u151 : Ct := (r 10 5 [17, 10, 0, 0, 2, 17, 0, 8, 13, 8, 0, 0, 0, 1, 0, 6, 0, 0, 6, 4, 4, 4, 6, 11])
def v152 : Tl := (p (b 12 0 (l 86 0 7) (l 12 0 2) u151 u151))
def v153 : Tl := (p (r 10 5 [17, 10, 1, 0, 2, 17, 0, 8, 14, 8, 0, 0, 0, 1, 0, 6, 0, 23, 6, 4, 5, 4, 6, 11]))
def u154 : Ct := (r 5 10 [17, 17, 10, 0, 0, 2, 0, 0, 8, 13, 9, 0, 0, 13, 1, 0, 6, 0, 11, 6, 4, 4, 5, 6])
def v155 : Tl :=
  (p (b 396 1 (b 12 0 (l 86 0 7) (l 12 0 2) u154 u154) (b 12 0 (r (-5) 5 [2, 17, 17, 10, 1, 0, 0, 0, 0, 8, 14, 9, 0, 23, 13,
  1, 0, 6, 6, 11, 6, 4, 5, 5]) (l 12 0 2) (r 5 10 [17, 17, 11, 0, 0, 2, 0, 0, 9, 13, 9, 0, 0, 13, 2, 0, 6, 13, 11, 6, 5, 4, 5,
  6]) (l 30 0 2)) z z))
def u156 : Ct := (r 10 5 [17, 11, 0, 0, 2, 17, 0, 9, 13, 8, 0, 0, 0, 2, 0, 6, 13, 0, 6, 5, 4, 4, 6, 11])
def v157 : Tl := (p (b 12 0 (l 86 0 7) (l 12 0 2) u156 u156))
def v158 : Tl := (p (r 10 5 [17, 11, 1, 0, 2, 17, 0, 9, 14, 8, 0, 0, 0, 2, 0, 6, 13, 23, 6, 5, 5, 4, 6, 11]))
def v159 : Tl := (d 360 1 v78 (d 6 0 v128 (p (l 6 0 2)) v75 (p (l 24 0 2))) (p z) (p z))
def v160 : Tl :=
  (d 0 0 (d 19 1 (d 20 1 (d 22 1 (d 23 1 (d 222 0 v125 (d 228 0 (d 246 0 (p (l 228 0 2)) (d 396 1 (p (l 230 0 4)) (d 12 0 (d
  240 0 (d 252 1 (p (l 244 0 4)) v27 (p z) (p z)) (d 252 1 v127 (d 288 1 v129 v129 (p z) (p z)) (p z) (p z)) (p (l 242 0 6))
  (p z)) (d 12 1 (d 240 0 (d 252 1 (p (l 244 0 4)) v35 (p z) (p z)) (d 252 1 v131 (d 360 1 v38 (d 6 0 v132 (p (l 6 0 2)) v33
  (p (l 24 0 2))) (p z) (p z)) (p z) (p z)) (p (l 242 0 6)) (p z)) (p (l 12 0 2)) (p z) (p z)) (p (l 210 0 5)) (p (l 30 0 2)))
  (p z) (p z)) (p (l 285 0 6)) (p z)) (d 240 0 (d 252 1 (p (l 244 0 4)) (d 6 0 (p (l 42 0 5)) (p (l 6 0 2)) (d 246 0 v133 (d
  288 1 (d 396 1 (p (l 302 0 6)) v41 (p z) (p z)) (d 360 1 (d 396 1 v135 (d 12 0 v25 (p (l 12 0 2)) v136 (p (l 30 0 2))) (p z)
  (p z)) (d 396 1 v138 (d 12 0 v25 (p (l 12 0 2)) v139 (p (l 30 0 2))) (p z) (p z)) (p z) (p z)) (p z) (p z)) (p (l 285 0 6))
  (p z)) (d 6 1 (d 246 0 v140 (d 288 1 (d 396 1 (p (l 302 0 6)) v48 (p z) (p z)) (d 396 1 v135 (d 12 0 v26 (p (l 12 0 2)) v136
  (p (l 30 0 2))) (p z) (p z)) (p z) (p z)) (p (l 285 0 6)) (p z)) (p (l 24 0 2)) (p z) (p z))) (p z) (p z)) (d 246 0 v145 (d
  252 1 v149 (d 288 1 (d 396 1 (p (l 302 0 6)) (d 12 0 (d 360 1 v30 (d 6 0 v150 (p (l 6 0 2)) v25 (p (l 24 0 2))) (p z) (p z))
  (d 360 1 v38 (d 6 0 v150 (p (l 6 0 2)) v33 (p (l 24 0 2))) (p z) (p z)) (p (l 215 0 7)) (p (l 30 0 2))) (p z) (p z)) (d 360
  1 (d 6 0 (p (l 43 0 7)) (p (l 6 0 2)) (d 396 1 v152 (d 12 0 v25 (p (l 12 0 2)) v153 (p (l 30 0 2))) (p z) (p z)) (d 396 1
  v152 (d 12 0 v26 (p (l 12 0 2)) v153 (p (l 30 0 2))) (p z) (p z))) (d 6 0 v155 (p (l 6 0 2)) (d 396 1 v157 (d 12 0 v25 (p (l
  12 0 2)) v158 (p (l 30 0 2))) (p z) (p z)) (p (l 24 0 2))) (p z) (p z)) (p z) (p z)) (p z) (p z)) (p (l 285 0 6)) (p z)) (p
  (l 242 0 6)) (p z)) (p (l 372 0 6)) (p z)) (p (l 335 0 6)) (p z)) (p (g 23 1)) (p z) (p z)) (p (g 22 1)) (p z) (p z)) (p (g
  20 1)) (p z) (p z)) (p (g 19 1)) (p z) (p z)) (d 19 2 (d 20 2 (d 22 2 (d 23 2 (d 222 0 v125 (d 228 0 (d 246 0 (p (l 228 0
  2)) (d 396 1 (p (l 230 0 4)) (d 12 0 (d 240 0 (d 252 1 (p (l 244 0 4)) v77 (p z) (p z)) (d 252 1 v127 (d 288 1 v159 v159 (p
  z) (p z)) (p z) (p z)) (p (l 242 0 6)) (p z)) (d 12 1 (d 240 0 (d 252 1 (p (l 244 0 4)) v82 (p z) (p z)) (d 252 1 v131 (d
  360 1 v83 (d 6 0 v132 (p (l 6 0 2)) v80 (p (l 24 0 2))) (p z) (p z)) (p z) (p z)) (p (l 242 0 6)) (p z)) (p (l 12 0 2)) (p
  z) (p z)) (p (l 210 0 5)) (p (l 30 0 2))) (p z) (p z)) (p (l 285 0 6)) (p z)) (d 240 0 (d 252 1 (p (l 244 0 4)) (d 6 0 (p (l
  42 0 5)) (p (l 6 0 2)) (d 246 0 v133 (d 288 1 (d 396 1 (p (l 302 0 6)) v84 (p z) (p z)) (d 360 1 (d 396 1 v135 (d 12 0 v75
  (p (l 12 0 2)) v136 (p (l 30 0 2))) (p z) (p z)) (d 396 1 v138 (d 12 0 v75 (p (l 12 0 2)) v139 (p (l 30 0 2))) (p z) (p z))
  (p z) (p z)) (p z) (p z)) (p (l 285 0 6)) (p z)) (d 6 1 (d 246 0 v140 (d 288 1 (d 396 1 (p (l 302 0 6)) v89 (p z) (p z)) (d
  396 1 v135 (d 12 0 v76 (p (l 12 0 2)) v136 (p (l 30 0 2))) (p z) (p z)) (p z) (p z)) (p (l 285 0 6)) (p z)) (p (l 24 0 2))
  (p z) (p z))) (p z) (p z)) (d 246 0 v145 (d 252 1 v149 (d 288 1 (d 396 1 (p (l 302 0 6)) (d 12 0 (d 360 1 v78 (d 6 0 v150 (p
  (l 6 0 2)) v75 (p (l 24 0 2))) (p z) (p z)) (d 360 1 v83 (d 6 0 v150 (p (l 6 0 2)) v80 (p (l 24 0 2))) (p z) (p z)) (p (l
  215 0 7)) (p (l 30 0 2))) (p z) (p z)) (d 360 1 (d 6 0 (p (l 43 0 7)) (p (l 6 0 2)) (d 396 1 v152 (d 12 0 v75 (p (l 12 0 2))
  v153 (p (l 30 0 2))) (p z) (p z)) (d 396 1 v152 (d 12 0 v76 (p (l 12 0 2)) v153 (p (l 30 0 2))) (p z) (p z))) (d 6 0 v155 (p
  (l 6 0 2)) (d 396 1 v157 (d 12 0 v75 (p (l 12 0 2)) v158 (p (l 30 0 2))) (p z) (p z)) (p (l 24 0 2))) (p z) (p z)) (p z) (p
  z)) (p z) (p z)) (p (l 285 0 6)) (p z)) (p (l 242 0 6)) (p z)) (p (l 372 0 6)) (p z)) (p (l 335 0 6)) (p z)) (p (g 23 2)) (p
  z) (p z)) (p (g 22 2)) (p z) (p z)) (p (g 20 2)) (p z) (p z)) (p (g 19 2)) (p z) (p z)) (p (l 129 0 7)) (p (l 18 0 2)))
def v161 : Tl := (h 1 .A 5 4 .A 1 4 .A 3 4)
def v162 : Tl := (h 1 .A 2 5 .A 1 4 .A 3 4)
def v163 : Tl := (d 0 0 (p (l 0 0 5)) (p (l 0 0 2)) v161 (d 0 1 v162 (p (l 18 0 2)) (p z) (p z)))
def v164 : Tl := (d 0 0 (p (l 0 0 7)) (p (l 0 0 2)) v161 v162)
def u165 : Ct := (r 5 10 [17, 0, 9, 1, 0, 0, 0, 0, 7, 14, 2, 0, 23, 0, 0, 0, 6, 11, 11, 6, 3, 5, 2, 6])
def v166 : Tl := (h 1 .A 5 4 .A 1 4 .A 0 5)
def v167 : Tl := (h 1 .A 2 5 .A 1 4 .A 0 5)
def v168 : Tl := (d 0 0 (p (l 0 0 5)) (p (l 0 0 2)) v166 (d 0 1 v167 (p (l 18 0 2)) (p z) (p z)))
def v169 : Tl := (d 0 0 (p (l 0 0 7)) (p (l 0 0 2)) v166 v167)
def v170 : Tl := (p (r 5 10 [17, 17, 9, 1, 0, 0, 0, 0, 7, 14, 8, 0, 23, 0, 0, 0, 6, 11, 11, 6, 3, 5, 4, 6]))
def v171 : Tl := (h 1 .A 5 4 .A 1 5 .A 3 4)
def v172 : Tl := (h 1 .A 2 5 .A 1 5 .A 3 4)
def v173 : Tl := (d 0 0 (p (l 0 0 5)) (p (l 0 0 2)) v171 (d 0 1 v172 (p (l 18 0 2)) (p z) (p z)))
def v174 : Tl := (d 0 0 (p (l 0 0 7)) (p (l 0 0 2)) v171 v172)
def u175 : Ct := (r 5 10 [17, 0, 8, 1, 0, 0, 0, 0, 6, 14, 2, 0, 23, 0, 0, 0, 6, 0, 11, 6, 2, 5, 2, 6])
def v176 : Tl := (h 1 .A 5 4 .A 1 5 .A 0 5)
def v177 : Tl := (h 1 .A 2 5 .A 1 5 .A 0 5)
def v178 : Tl := (d 0 0 (p (l 0 0 5)) (p (l 0 0 2)) v176 (d 0 1 v177 (p (l 18 0 2)) (p z) (p z)))
def v179 : Tl := (d 0 0 (p (l 0 0 7)) (p (l 0 0 2)) v176 v177)
def v180 : Tl := (p (r 5 10 [17, 17, 8, 1, 0, 0, 0, 0, 6, 14, 8, 0, 23, 0, 0, 0, 6, 0, 11, 6, 2, 5, 4, 6]))
def u181 : Ct := (b 372 1 (l 372 0 6) (g 372 1) z z)
def u182 : Ct := (b 330 1 (l 335 0 6) (g 330 1) z z)
def v183 : Tl :=
  (p (b 396 1 (l 230 0 4) (b 12 0 (r (-10) (-5) [0, 0, 0, 0, 8, 0, 2, 0, 0, 0, 6, 0, 6, 0, 6, 0, 0, 0, 2, 6, 11, 6, 2, 2]) (b
  12 1 (r (-10) (-5) [0, 0, 0, 0, 8, 0, 2, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 2, 6, 11, 6, 2, 2]) (l 12 0 2) z z) (l 210 0 5) (l
  30 0 2)) z z))
def u184 : Ct := (r (-10) (-5) [0, 0, 17, 0, 8, 0, 2, 0, 0, 0, 6, 13, 6, 0, 0, 0, 0, 0, 2, 6, 11, 6, 2, 4])
def v185 : Tl := (p (b 396 1 (l 302 0 6) (b 12 0 u184 u184 (l 215 0 7) (l 30 0 2)) z z))
def v186 : Tl := (d 12 0 (p (l 86 0 7)) (p (l 12 0 2)) v161 v171)
def v187 : Tl := (p (r (-10) (-5) [0, 0, 17, 0, 8, 1, 2, 0, 0, 0, 6, 14, 6, 0, 23, 0, 0, 0, 2, 6, 11, 6, 2, 5]))
def v188 : Tl := (d 396 1 v186 (d 12 0 v187 (p (l 12 0 2)) v161 (p (l 30 0 2))) (p z) (p z))
def v189 : Tl := (d 12 0 (p (l 86 0 7)) (p (l 12 0 2)) v166 v176)
def v190 : Tl := (d 396 1 v189 (d 12 0 v187 (p (l 12 0 2)) v166 (p (l 30 0 2))) (p z) (p z))
def v191 : Tl :=
  (p (b 396 1 (l 230 0 4) (b 12 0 (r (-10) (-5) [0, 2, 0, 0, 10, 0, 2, 0, 0, 0, 8, 0, 6, 0, 6, 0, 1, 0, 2, 6, 11, 6, 4, 2]) (b
  12 1 (r (-10) (-5) [0, 2, 0, 0, 10, 0, 2, 0, 0, 0, 8, 0, 6, 0, 0, 0, 1, 0, 2, 6, 11, 6, 4, 2]) (l 12 0 2) z z) (l 210 0 5)
  (l 30 0 2)) z z))
def u192 : Ct := (r (-10) (-5) [0, 2, 17, 0, 10, 0, 2, 0, 0, 0, 8, 13, 6, 0, 0, 0, 1, 0, 2, 6, 11, 6, 4, 4])
def v193 : Tl := (p (b 396 1 (l 302 0 6) (b 12 0 u192 u192 (l 215 0 7) (l 30 0 2)) z z))
def v194 : Tl := (p (r (-10) (-5) [0, 2, 17, 0, 10, 1, 2, 0, 0, 0, 8, 14, 6, 0, 23, 0, 1, 0, 2, 6, 11, 6, 4, 5]))
def v195 : Tl := (d 396 1 v186 (d 12 0 v194 (p (l 12 0 2)) v161 (p (l 30 0 2))) (p z) (p z))
def v196 : Tl := (d 396 1 v189 (d 12 0 v194 (p (l 12 0 2)) v166 (p (l 30 0 2))) (p z) (p z))
def v197 : Tl :=
  (p (b 396 1 (l 230 0 4) (b 12 0 (r (-10) (-5) [0, 0, 0, 12, 8, 0, 3, 0, 0, 0, 6, 0, 6, 0, 6, 0, 0, 0, 2, 6, 11, 6, 2, 2]) (b
  12 1 (r (-10) (-5) [0, 0, 0, 12, 8, 0, 3, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 2, 6, 11, 6, 2, 2]) (l 12 0 2) z z) (l 210 0 5)
  (l 30 0 2)) z z))
def u198 : Ct := (r (-10) (-5) [0, 0, 17, 12, 8, 0, 3, 0, 0, 0, 6, 13, 6, 0, 0, 0, 0, 0, 2, 6, 11, 6, 2, 4])
def v199 : Tl := (p (b 396 1 (l 302 0 6) (b 12 0 u198 u198 (l 215 0 7) (l 30 0 2)) z z))
def v200 : Tl := (d 12 0 (p (l 86 0 7)) (p (l 12 0 2)) v162 v172)
def v201 : Tl := (p (r (-10) (-5) [0, 0, 17, 12, 8, 1, 3, 0, 0, 0, 6, 14, 6, 0, 23, 0, 0, 0, 2, 6, 11, 6, 2, 5]))
def v202 : Tl := (d 12 0 (p (l 86 0 7)) (p (l 12 0 2)) v167 v177)
def v203 : Tl :=
  (p (b 396 1 (l 230 0 4) (b 12 0 (r (-10) (-5) [0, 2, 0, 12, 10, 0, 3, 0, 0, 0, 8, 0, 6, 0, 6, 0, 1, 0, 2, 6, 11, 6, 4, 2])
  (b 12 1 (r (-10) (-5) [0, 2, 0, 12, 10, 0, 3, 0, 0, 0, 8, 0, 6, 0, 0, 0, 1, 0, 2, 6, 11, 6, 4, 2]) (l 12 0 2) z z) (l 210 0
  5) (l 30 0 2)) z z))
def u204 : Ct := (r (-10) (-5) [0, 2, 17, 12, 10, 0, 3, 0, 0, 0, 8, 13, 6, 0, 0, 0, 1, 0, 2, 6, 11, 6, 4, 4])
def v205 : Tl := (p (b 396 1 (l 302 0 6) (b 12 0 u204 u204 (l 215 0 7) (l 30 0 2)) z z))
def v206 : Tl := (p (r (-10) (-5) [0, 2, 17, 12, 10, 1, 3, 0, 0, 0, 8, 14, 6, 0, 23, 0, 1, 0, 2, 6, 11, 6, 4, 5]))
def u207 : Ct := (r (-10) (-5) [0, 0, 0, 17, 8, 0, 8, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 4, 6, 11, 6, 2, 2])
def u208 : Ct := (b 0 0 (l 0 0 7) (l 0 0 2) u207 u207)
def u209 : Ct := (r (-5) 5 [2, 0, 0, 11, 0, 0, 0, 0, 0, 9, 0, 2, 13, 0, 0, 2, 0, 6, 6, 11, 6, 5, 2, 2])
def u210 : Ct := (r (-10) (-5) [0, 0, 0, 17, 8, 0, 9, 0, 0, 0, 6, 0, 6, 0, 0, 13, 0, 0, 5, 6, 11, 6, 2, 2])
def u211 : Ct := (r (-10) (-5) [0, 0, 0, 17, 8, 0, 8, 0, 0, 0, 6, 0, 6, 0, 6, 0, 0, 0, 4, 6, 11, 6, 2, 2])
def u212 : Ct :=
  (b 288 1 (b 324 1 u208 (b 0 0 u209 (l 0 0 2) u210 (l 18 0 2)) z z) (b 324 1 (b 0 0 (l 0 0 7) (l 0 0 2) u211 u211) (b 0 0
  u209 (l 0 0 2) (r (-10) (-5) [0, 0, 0, 17, 8, 0, 9, 0, 0, 0, 6, 0, 6, 0, 6, 13, 0, 0, 5, 6, 11, 6, 2, 2]) (l 18 0 2)) z z) z
  z)
def u213 : Ct := (r (-10) (-5) [0, 2, 0, 17, 10, 0, 8, 0, 0, 0, 8, 0, 6, 0, 0, 0, 1, 0, 4, 6, 11, 6, 4, 2])
def u214 : Ct := (b 0 0 (l 0 0 7) (l 0 0 2) u213 u213)
def u215 : Ct := (r (-5) 5 [2, 17, 0, 11, 0, 0, 0, 0, 0, 9, 13, 2, 13, 0, 0, 2, 0, 6, 6, 11, 6, 5, 4, 2])
def u216 : Ct := (r (-10) (-5) [0, 2, 0, 17, 10, 0, 9, 0, 0, 0, 8, 0, 6, 0, 0, 13, 1, 0, 5, 6, 11, 6, 4, 2])
def u217 : Ct := (r (-10) (-5) [0, 2, 0, 17, 10, 0, 8, 0, 0, 0, 8, 0, 6, 0, 6, 0, 1, 0, 4, 6, 11, 6, 4, 2])
def u218 : Ct :=
  (b 288 1 (b 324 1 u214 (b 0 0 u215 (l 0 0 2) u216 (l 18 0 2)) z z) (b 324 1 (b 0 0 (l 0 0 7) (l 0 0 2) u217 u217) (b 0 0
  u215 (l 0 0 2) (r (-10) (-5) [0, 2, 0, 17, 10, 0, 9, 0, 0, 0, 8, 0, 6, 0, 6, 13, 1, 0, 5, 6, 11, 6, 4, 2]) (l 18 0 2)) z z)
  z z)
def u219 : Ct :=
  (b 324 1 u208 (b 0 0 (r (-5) 5 [2, 0, 12, 11, 0, 0, 0, 0, 0, 9, 0, 3, 13, 0, 0, 2, 0, 6, 6, 11, 6, 5, 2, 2]) (l 0 0 2) u210
  (l 18 0 2)) z z)
def u220 : Ct :=
  (b 324 1 u214 (b 0 0 (r (-5) 5 [2, 17, 12, 11, 0, 0, 0, 0, 0, 9, 13, 3, 13, 0, 0, 2, 0, 6, 6, 11, 6, 5, 4, 2]) (l 0 0 2)
  u216 (l 18 0 2)) z z)
def u221 : Ct := (r (-10) (-5) [0, 0, 17, 17, 8, 0, 8, 0, 0, 0, 6, 13, 6, 0, 0, 0, 0, 0, 4, 6, 11, 6, 2, 4])
def u222 : Ct :=
  (b 324 1 (b 0 0 (l 0 0 7) (l 0 0 2) u221 u221) (b 0 0 (r (-5) 5 [2, 0, 17, 11, 0, 0, 0, 0, 0, 9, 0, 8, 13, 0, 0, 2, 0, 6, 6,
  11, 6, 5, 2, 4]) (l 0 0 2) (r (-10) (-5) [0, 0, 17, 17, 8, 0, 9, 0, 0, 0, 6, 13, 6, 0, 0, 13, 0, 0, 5, 6, 11, 6, 2, 4]) (l
  18 0 2)) z z)
def v223 : Tl := (p (b 396 1 (l 302 0 6) (b 12 0 u222 u222 (l 215 0 7) (l 30 0 2)) z z))
def v224 : Tl := (p (r (-10) (-5) [0, 0, 17, 17, 8, 1, 8, 0, 0, 0, 6, 14, 6, 0, 23, 0, 0, 0, 4, 6, 11, 6, 2, 5]))
def u225 : Ct := (r 5 10 [17, 0, 10, 1, 0, 2, 0, 0, 8, 14, 2, 0, 23, 0, 1, 0, 6, 0, 11, 6, 4, 5, 2, 6])
def u226 : Ct := (b 12 0 (l 86 0 7) (l 12 0 2) u225 u225)
def u227 : Ct := (r (-5) 5 [2, 0, 17, 11, 0, 0, 0, 0, 0, 9, 0, 9, 13, 0, 13, 2, 0, 6, 6, 11, 6, 5, 2, 5])
def u228 : Ct := (r 5 10 [17, 0, 11, 1, 0, 2, 0, 0, 9, 14, 2, 0, 23, 0, 2, 0, 6, 13, 11, 6, 5, 5, 2, 6])
def v229 : Tl := (p (r (-10) (-5) [0, 0, 17, 17, 8, 1, 9, 0, 0, 0, 6, 14, 6, 0, 23, 13, 0, 0, 5, 6, 11, 6, 2, 5]))
def u230 : Ct := (r 5 10 [17, 12, 10, 1, 0, 2, 0, 0, 8, 14, 3, 0, 23, 0, 1, 0, 6, 0, 11, 6, 4, 5, 2, 6])
def u231 : Ct := (r (-10) (-5) [0, 2, 17, 17, 10, 0, 8, 0, 0, 0, 8, 13, 6, 0, 0, 0, 1, 0, 4, 6, 11, 6, 4, 4])
def u232 : Ct :=
  (b 324 1 (b 0 0 (l 0 0 7) (l 0 0 2) u231 u231) (b 0 0 (r (-5) 5 [2, 17, 17, 11, 0, 0, 0, 0, 0, 9, 13, 8, 13, 0, 0, 2, 0, 6,
  6, 11, 6, 5, 4, 4]) (l 0 0 2) (r (-10) (-5) [0, 2, 17, 17, 10, 0, 9, 0, 0, 0, 8, 13, 6, 0, 0, 13, 1, 0, 5, 6, 11, 6, 4, 4])
  (l 18 0 2)) z z)
def v233 : Tl := (p (b 396 1 (l 302 0 6) (b 12 0 u232 u232 (l 215 0 7) (l 30 0 2)) z z))
def v234 : Tl := (p (r (-10) (-5) [0, 2, 17, 17, 10, 1, 8, 0, 0, 0, 8, 14, 6, 0, 23, 0, 1, 0, 4, 6, 11, 6, 4, 5]))
def u235 : Ct := (r 5 10 [17, 17, 10, 1, 0, 2, 0, 0, 8, 14, 8, 0, 23, 0, 1, 0, 6, 0, 11, 6, 4, 5, 4, 6])
def v236 : Tl :=
  (p (b 396 1 (b 12 0 (l 86 0 7) (l 12 0 2) u235 u235) (b 12 0 (r (-5) 5 [2, 17, 17, 11, 0, 0, 0, 0, 0, 9, 13, 9, 13, 0, 13,
  2, 0, 6, 6, 11, 6, 5, 4, 5]) (l 12 0 2) (r 5 10 [17, 17, 11, 1, 0, 2, 0, 0, 9, 14, 8, 0, 23, 0, 2, 0, 6, 13, 11, 6, 5, 5, 4,
  6]) (l 30 0 2)) z z))
def v237 : Tl := (p (r (-10) (-5) [0, 2, 17, 17, 10, 1, 9, 0, 0, 0, 8, 14, 6, 0, 23, 13, 1, 0, 5, 6, 11, 6, 4, 5]))
def v238 : Tl :=
  (d 228 0 (p (b 396 1 (l 230 0 4) (b 12 0 (b 34 1 (b 35 1 (b 222 0 (b 360 1 (l 223 0 4) (b 6 0 u212 u212 (l 168 0 5) (l 24 0
  2)) z z) (b 360 1 (l 259 0 6) (b 6 0 u218 u218 (l 172 0 7) (l 24 0 2)) z z) (l 335 0 6) z) (g 35 1) z z) (g 34 1) z z) (b 12
  1 (b 34 2 (b 35 2 (b 222 0 (b 360 1 (l 223 0 4) (b 6 0 u219 u219 (l 168 0 5) (l 24 0 2)) z z) (b 360 1 (l 259 0 6) (b 6 0
  u220 u220 (l 172 0 7) (l 24 0 2)) z z) (l 335 0 6) z) (g 35 2) z z) (g 34 2) z z) (l 12 0 2) z z) (l 210 0 5) (l 30 0 2)) z
  z)) (d 264 2 (d 222 0 (d 360 1 (p (l 223 0 4)) (d 6 0 (d 28 1 (d 288 1 v223 (d 324 1 (d 0 0 (p (l 0 0 7)) (p (l 0 0 2)) (d
  396 1 v186 (d 12 0 v224 (p (l 12 0 2)) v161 (p (l 30 0 2))) (p z) (p z)) (d 396 1 v200 (d 12 0 v224 (p (l 12 0 2)) v162 (p
  (l 30 0 2))) (p z) (p z))) (d 0 0 (p (b 396 1 u226 (b 12 0 u227 (l 12 0 2) u228 (l 30 0 2)) z z)) (p (l 0 0 2)) (d 396 1
  v186 (d 12 0 v229 (p (l 12 0 2)) v161 (p (l 30 0 2))) (p z) (p z)) (p (l 18 0 2))) (p z) (p z)) (p z) (p z)) (p (g 28 1)) (p
  z) (p z)) (d 28 2 (d 288 1 v223 (d 324 1 (d 0 0 (p (l 0 0 7)) (p (l 0 0 2)) (d 396 1 v189 (d 12 0 v224 (p (l 12 0 2)) v166
  (p (l 30 0 2))) (p z) (p z)) (d 396 1 v202 (d 12 0 v224 (p (l 12 0 2)) v167 (p (l 30 0 2))) (p z) (p z))) (d 0 0 (p (b 396 1
  (b 12 0 (l 86 0 7) (l 12 0 2) u230 u230) (b 12 0 u227 (l 12 0 2) (r 5 10 [17, 12, 11, 1, 0, 2, 0, 0, 9, 14, 3, 0, 23, 0, 2,
  0, 6, 13, 11, 6, 5, 5, 2, 6]) (l 30 0 2)) z z)) (p (l 0 0 2)) (d 396 1 v189 (d 12 0 v229 (p (l 12 0 2)) v166 (p (l 30 0 2)))
  (p z) (p z)) (p (l 18 0 2))) (p z) (p z)) (p z) (p z)) (p (g 28 2)) (p z) (p z)) (p (l 168 0 5)) (p (l 24 0 2))) (p z) (p
  z)) (d 258 2 (d 360 1 (p (l 259 0 6)) (d 6 0 (d 288 1 v233 (d 324 1 (d 0 0 (p (l 0 0 7)) (p (l 0 0 2)) (d 396 1 v186 (d 12 0
  v234 (p (l 12 0 2)) v161 (p (l 30 0 2))) (p z) (p z)) (d 396 1 v200 (d 12 0 v234 (p (l 12 0 2)) v162 (p (l 30 0 2))) (p z)
  (p z))) (d 0 0 v236 (p (l 0 0 2)) (d 396 1 v186 (d 12 0 v237 (p (l 12 0 2)) v161 (p (l 30 0 2))) (p z) (p z)) (p (l 18 0
  2))) (p z) (p z)) (p z) (p z)) (d 288 1 v233 (d 324 1 (d 0 0 (p (l 0 0 7)) (p (l 0 0 2)) (d 396 1 v189 (d 12 0 v234 (p (l 12
  0 2)) v166 (p (l 30 0 2))) (p z) (p z)) (d 396 1 v202 (d 12 0 v234 (p (l 12 0 2)) v167 (p (l 30 0 2))) (p z) (p z))) (d 0 0
  v236 (p (l 0 0 2)) (d 396 1 v189 (d 12 0 v237 (p (l 12 0 2)) v166 (p (l 30 0 2))) (p z) (p z)) (p (l 18 0 2))) (p z) (p z))
  (p z) (p z)) (p (l 172 0 7)) (p (l 24 0 2))) (p z) (p z)) (p (g 258 2)) (p z) (p z)) (p (l 335 0 6)) (p z)) (p (g 264 2)) (p
  z) (p z)) (p (l 372 0 6)) (p z))
def v239 : Tl :=
  (d 246 0 (d 228 0 (p (l 228 0 2)) (d 264 2 (d 288 1 (p (l 251 0 4)) (d 12 0 (p (l 84 0 5)) (p (l 12 0 2)) (d 12 1 (d 13 1 (d
  14 1 (d 16 1 (d 222 0 (d 240 0 (p (l 222 0 2)) (d 360 1 (p (l 223 0 4)) (d 6 0 (d 234 0 v163 (d 324 1 v164 (d 0 0 (p u165)
  (p (l 0 0 2)) v161 (p (l 18 0 2))) (p z) (p z)) (p (l 415 0 6)) (p z)) (d 234 0 v168 (d 324 1 v169 (d 0 0 (p (r 5 10 [17,
  12, 9, 1, 0, 0, 0, 0, 7, 14, 3, 0, 23, 0, 0, 0, 6, 11, 11, 6, 3, 5, 2, 6])) (p (l 0 0 2)) v166 (p (l 18 0 2))) (p z) (p z))
  (p (l 415 0 6)) (p z)) (p (l 168 0 5)) (p (l 24 0 2))) (p z) (p z)) (p (l 242 0 6)) (p z)) (d 240 0 (p (l 244 0 4)) (d 360 1
  (p (l 259 0 6)) (d 6 0 (d 234 0 v163 (d 324 1 v164 (d 0 0 v170 (p (l 0 0 2)) v161 (p (l 18 0 2))) (p z) (p z)) (p (l 415 0
  6)) (p z)) (d 234 0 v168 (d 324 1 v169 (d 0 0 v170 (p (l 0 0 2)) v166 (p (l 18 0 2))) (p z) (p z)) (p (l 415 0 6)) (p z)) (p
  (l 172 0 7)) (p (l 24 0 2))) (p z) (p z)) (p (l 242 0 6)) (p z)) (p (l 335 0 6)) (p z)) (p (g 16 1)) (p z) (p z)) (p (g 14
  1)) (p z) (p z)) (p (g 13 1)) (p z) (p z)) (p (g 12 1)) (p z) (p z)) (d 12 1 (d 12 2 (d 13 2 (d 14 2 (d 16 2 (d 222 0 (d 240
  0 (p (l 222 0 2)) (d 360 1 (p (l 223 0 4)) (d 6 0 (d 234 0 v173 (d 324 1 v174 (d 0 0 (p u175) (p (l 0 0 2)) v171 (p (l 18 0
  2))) (p z) (p z)) (p (l 415 0 6)) (p z)) (d 234 0 v178 (d 324 1 v179 (d 0 0 (p (r 5 10 [17, 12, 8, 1, 0, 0, 0, 0, 6, 14, 3,
  0, 23, 0, 0, 0, 6, 0, 11, 6, 2, 5, 2, 6])) (p (l 0 0 2)) v176 (p (l 18 0 2))) (p z) (p z)) (p (l 415 0 6)) (p z)) (p (l 168
  0 5)) (p (l 24 0 2))) (p z) (p z)) (p (l 242 0 6)) (p z)) (d 240 0 (p (l 244 0 4)) (d 360 1 (p (l 259 0 6)) (d 6 0 (d 234 0
  v173 (d 324 1 v174 (d 0 0 v180 (p (l 0 0 2)) v171 (p (l 18 0 2))) (p z) (p z)) (p (l 415 0 6)) (p z)) (d 234 0 v178 (d 324 1
  v179 (d 0 0 v180 (p (l 0 0 2)) v176 (p (l 18 0 2))) (p z) (p z)) (p (l 415 0 6)) (p z)) (p (l 172 0 7)) (p (l 24 0 2))) (p
  z) (p z)) (p (l 242 0 6)) (p z)) (p (l 335 0 6)) (p z)) (p (g 16 2)) (p z) (p z)) (p (g 14 2)) (p z) (p z)) (p (g 13 2)) (p
  z) (p z)) (p (g 12 2)) (p z) (p z)) (p (l 30 0 2)) (p z) (p z))) (p z) (p z)) (p (g 264 2)) (p z) (p z)) (p u181) (p z)) (d
  282 2 (d 240 0 (p (b 222 0 (l 222 0 2) (b 258 2 (l 244 0 4) (g 258 2) z z) u182 z)) (d 276 2 (d 234 0 (d 0 0 (p (l 0 0 5))
  (p (l 0 0 2)) (d 0 1 (d 4 1 (d 5 1 (d 222 0 (d 360 1 (p (l 223 0 4)) (d 6 0 (d 228 0 v183 (d 288 1 v185 (d 324 1 v188 v188
  (p z) (p z)) (p z) (p z)) (p (l 372 0 6)) (p z)) (d 228 0 v183 (d 288 1 v185 (d 324 1 v190 v190 (p z) (p z)) (p z) (p z)) (p
  (l 372 0 6)) (p z)) (p (l 168 0 5)) (p (l 24 0 2))) (p z) (p z)) (d 360 1 (p (l 259 0 6)) (d 6 0 (d 228 0 v191 (d 288 1 v193
  (d 324 1 v195 v195 (p z) (p z)) (p z) (p z)) (p (l 372 0 6)) (p z)) (d 228 0 v191 (d 288 1 v193 (d 324 1 v196 v196 (p z) (p
  z)) (p z) (p z)) (p (l 372 0 6)) (p z)) (p (l 172 0 7)) (p (l 24 0 2))) (p z) (p z)) (p (l 335 0 6)) (p z)) (p (g 5 1)) (p
  z) (p z)) (p (g 4 1)) (p z) (p z)) (p (g 0 1)) (p z) (p z)) (d 0 1 (d 0 2 (d 4 2 (d 5 2 (d 222 0 (d 360 1 (p (l 223 0 4)) (d
  6 0 (d 228 0 v197 (d 288 1 v199 (d 396 1 v200 (d 12 0 v201 (p (l 12 0 2)) v162 (p (l 30 0 2))) (p z) (p z)) (p z) (p z)) (p
  (l 372 0 6)) (p z)) (d 228 0 v197 (d 288 1 v199 (d 396 1 v202 (d 12 0 v201 (p (l 12 0 2)) v167 (p (l 30 0 2))) (p z) (p z))
  (p z) (p z)) (p (l 372 0 6)) (p z)) (p (l 168 0 5)) (p (l 24 0 2))) (p z) (p z)) (d 360 1 (p (l 259 0 6)) (d 6 0 (d 228 0
  v203 (d 288 1 v205 (d 396 1 v200 (d 12 0 v206 (p (l 12 0 2)) v162 (p (l 30 0 2))) (p z) (p z)) (p z) (p z)) (p (l 372 0 6))
  (p z)) (d 228 0 v203 (d 288 1 v205 (d 396 1 v202 (d 12 0 v206 (p (l 12 0 2)) v167 (p (l 30 0 2))) (p z) (p z)) (p z) (p z))
  (p (l 372 0 6)) (p z)) (p (l 172 0 7)) (p (l 24 0 2))) (p z) (p z)) (p (l 335 0 6)) (p z)) (p (g 5 2)) (p z) (p z)) (p (g 4
  2)) (p z) (p z)) (p (g 0 2)) (p z) (p z)) (p (l 18 0 2)) (p z) (p z))) (d 270 2 v238 (p (g 270 2)) (p z) (p z)) (p (l 415 0
  6)) (p z)) (p (g 276 2)) (p z) (p z)) (p (l 242 0 6)) (p z)) (p (g 282 2)) (p z) (p z)) (p (l 285 0 6)) (p z))
def v240 : Tl :=
  (p (b 0 0 (l 0 0 5) (l 0 0 2) (r (-5) (-10) [0, 0, 0, 0, 0, 8, 0, 2, 0, 0, 0, 6, 0, 6, 0, 6, 0, 0, 2, 2, 6, 11, 6, 2]) (b 0
  1 (r (-5) (-10) [0, 0, 0, 0, 0, 8, 0, 2, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 2, 2, 6, 11, 6, 2]) (l 18 0 2) z z)))
def u241 : Ct := (r (-5) (-10) [0, 0, 0, 17, 0, 8, 13, 2, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 4, 2, 6, 11, 6, 2])
def v242 : Tl := (p (b 0 0 (l 0 0 7) (l 0 0 2) u241 u241))
def v243 : Tl := (p (r (-5) (-10) [1, 0, 0, 17, 0, 8, 14, 2, 0, 0, 0, 6, 0, 6, 0, 23, 0, 0, 5, 2, 6, 11, 6, 2]))
def v244 : Tl :=
  (p (b 0 0 (l 0 0 5) (l 0 0 2) (r (-5) (-10) [0, 0, 2, 0, 0, 10, 0, 2, 0, 0, 0, 8, 0, 6, 0, 6, 0, 1, 2, 2, 6, 11, 6, 4]) (b 0
  1 (r (-5) (-10) [0, 0, 2, 0, 0, 10, 0, 2, 0, 0, 0, 8, 0, 6, 0, 0, 0, 1, 2, 2, 6, 11, 6, 4]) (l 18 0 2) z z)))
def u245 : Ct := (r (-5) (-10) [0, 0, 2, 17, 0, 10, 13, 2, 0, 0, 0, 8, 0, 6, 0, 0, 0, 1, 4, 2, 6, 11, 6, 4])
def v246 : Tl := (p (b 0 0 (l 0 0 7) (l 0 0 2) u245 u245))
def v247 : Tl := (p (r (-5) (-10) [1, 0, 2, 17, 0, 10, 14, 2, 0, 0, 0, 8, 0, 6, 0, 23, 0, 1, 5, 2, 6, 11, 6, 4]))
def v248 : Tl :=
  (p (b 0 0 (l 0 0 5) (l 0 0 2) (r (-5) (-10) [0, 0, 0, 0, 12, 8, 0, 3, 0, 0, 0, 6, 0, 6, 0, 6, 0, 0, 2, 2, 6, 11, 6, 2]) (b 0
  1 (r (-5) (-10) [0, 0, 0, 0, 12, 8, 0, 3, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 2, 2, 6, 11, 6, 2]) (l 18 0 2) z z)))
def u249 : Ct := (r (-5) (-10) [0, 0, 0, 17, 12, 8, 13, 3, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 4, 2, 6, 11, 6, 2])
def v250 : Tl := (p (b 0 0 (l 0 0 7) (l 0 0 2) u249 u249))
def v251 : Tl := (p (r (-5) (-10) [1, 0, 0, 17, 12, 8, 14, 3, 0, 0, 0, 6, 0, 6, 0, 23, 0, 0, 5, 2, 6, 11, 6, 2]))
def v252 : Tl :=
  (p (b 0 0 (l 0 0 5) (l 0 0 2) (r (-5) (-10) [0, 0, 2, 0, 12, 10, 0, 3, 0, 0, 0, 8, 0, 6, 0, 6, 0, 1, 2, 2, 6, 11, 6, 4]) (b
  0 1 (r (-5) (-10) [0, 0, 2, 0, 12, 10, 0, 3, 0, 0, 0, 8, 0, 6, 0, 0, 0, 1, 2, 2, 6, 11, 6, 4]) (l 18 0 2) z z)))
def u253 : Ct := (r (-5) (-10) [0, 0, 2, 17, 12, 10, 13, 3, 0, 0, 0, 8, 0, 6, 0, 0, 0, 1, 4, 2, 6, 11, 6, 4])
def v254 : Tl := (p (b 0 0 (l 0 0 7) (l 0 0 2) u253 u253))
def v255 : Tl := (p (r (-5) (-10) [1, 0, 2, 17, 12, 10, 14, 3, 0, 0, 0, 8, 0, 6, 0, 23, 0, 1, 5, 2, 6, 11, 6, 4]))
def u256 : Ct := (r (-10) (-5) [0, 0, 0, 0, 9, 0, 2, 0, 0, 0, 7, 0, 6, 11, 0, 0, 0, 0, 2, 6, 11, 6, 3, 2])
def u257 : Ct := (r (-10) (-5) [0, 0, 17, 0, 9, 0, 2, 0, 0, 0, 7, 13, 6, 11, 0, 0, 0, 0, 2, 6, 11, 6, 3, 4])
def u258 : Ct := (r (-5) (-10) [0, 0, 0, 0, 17, 8, 0, 8, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 2, 4, 6, 11, 6, 2])
def u259 : Ct := (b 6 0 (l 43 0 7) (l 6 0 2) u258 u258)
def u260 : Ct := (r (-10) (-5) [0, 2, 0, 0, 11, 0, 2, 0, 0, 0, 9, 0, 6, 13, 0, 0, 2, 0, 2, 6, 11, 6, 5, 2])
def u261 : Ct := (r (-5) (-10) [0, 0, 0, 0, 17, 8, 0, 9, 0, 0, 0, 6, 0, 6, 0, 0, 13, 0, 2, 5, 6, 11, 6, 2])
def u262 : Ct := (r (-5) (-10) [0, 0, 0, 0, 17, 8, 0, 8, 0, 0, 0, 6, 0, 6, 0, 6, 0, 0, 2, 4, 6, 11, 6, 2])
def u263 : Ct :=
  (b 324 1 (b 360 1 u259 (b 6 0 u260 (l 6 0 2) u261 (l 24 0 2)) z z) (b 360 1 (b 6 0 (l 43 0 7) (l 6 0 2) u262 u262) (b 6 0
  u260 (l 6 0 2) (r (-5) (-10) [0, 0, 0, 0, 17, 8, 0, 9, 0, 0, 0, 6, 0, 6, 0, 6, 13, 0, 2, 5, 6, 11, 6, 2]) (l 24 0 2)) z z) z
  z)
def u264 : Ct := (r (-5) (-10) [0, 0, 2, 0, 17, 10, 0, 8, 0, 0, 0, 8, 0, 6, 0, 0, 0, 1, 2, 4, 6, 11, 6, 4])
def u265 : Ct := (b 6 0 (l 43 0 7) (l 6 0 2) u264 u264)
def u266 : Ct := (r (-10) (-5) [0, 2, 17, 0, 11, 0, 2, 0, 0, 0, 9, 13, 6, 13, 0, 0, 2, 0, 2, 6, 11, 6, 5, 4])
def u267 : Ct := (r (-5) (-10) [0, 0, 2, 0, 17, 10, 0, 9, 0, 0, 0, 8, 0, 6, 0, 0, 13, 1, 2, 5, 6, 11, 6, 4])
def u268 : Ct := (r (-5) (-10) [0, 0, 2, 0, 17, 10, 0, 8, 0, 0, 0, 8, 0, 6, 0, 6, 0, 1, 2, 4, 6, 11, 6, 4])
def u269 : Ct :=
  (b 324 1 (b 360 1 u265 (b 6 0 u266 (l 6 0 2) u267 (l 24 0 2)) z z) (b 360 1 (b 6 0 (l 43 0 7) (l 6 0 2) u268 u268) (b 6 0
  u266 (l 6 0 2) (r (-5) (-10) [0, 0, 2, 0, 17, 10, 0, 9, 0, 0, 0, 8, 0, 6, 0, 6, 13, 1, 2, 5, 6, 11, 6, 4]) (l 24 0 2)) z z)
  z z)
def u270 : Ct := (r (-10) (-5) [0, 0, 0, 12, 9, 0, 3, 0, 0, 0, 7, 0, 6, 11, 0, 0, 0, 0, 2, 6, 11, 6, 3, 2])
def u271 : Ct := (r (-10) (-5) [0, 0, 17, 12, 9, 0, 3, 0, 0, 0, 7, 13, 6, 11, 0, 0, 0, 0, 2, 6, 11, 6, 3, 4])
def u272 : Ct :=
  (b 360 1 u259 (b 6 0 (r (-10) (-5) [0, 2, 0, 12, 11, 0, 3, 0, 0, 0, 9, 0, 6, 13, 0, 0, 2, 0, 2, 6, 11, 6, 5, 2]) (l 6 0 2)
  u261 (l 24 0 2)) z z)
def u273 : Ct :=
  (b 360 1 u265 (b 6 0 (r (-10) (-5) [0, 2, 17, 12, 11, 0, 3, 0, 0, 0, 9, 13, 6, 13, 0, 0, 2, 0, 2, 6, 11, 6, 5, 4]) (l 6 0 2)
  u267 (l 24 0 2)) z z)
def u274 : Ct := (r (-10) (-5) [0, 0, 0, 17, 9, 0, 8, 0, 0, 0, 7, 0, 6, 11, 0, 0, 0, 0, 4, 6, 11, 6, 3, 2])
def u275 : Ct := (b 0 0 (l 0 0 7) (l 0 0 2) u274 u274)
def u276 : Ct := (r (-5) 5 [2, 0, 0, 11, 0, 0, 0, 0, 0, 9, 0, 2, 13, 6, 0, 2, 0, 6, 6, 11, 6, 5, 2, 2])
def u277 : Ct := (r (-10) (-5) [0, 0, 0, 17, 9, 0, 9, 0, 0, 0, 7, 0, 6, 11, 0, 13, 0, 0, 5, 6, 11, 6, 3, 2])
def u278 : Ct := (r (-5) (-10) [0, 0, 0, 17, 17, 8, 13, 8, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 4, 4, 6, 11, 6, 2])
def u279 : Ct :=
  (b 360 1 (b 6 0 (l 43 0 7) (l 6 0 2) u278 u278) (b 6 0 (r (-10) (-5) [0, 2, 0, 17, 11, 0, 8, 0, 0, 0, 9, 0, 6, 13, 0, 0, 2,
  0, 4, 6, 11, 6, 5, 2]) (l 6 0 2) (r (-5) (-10) [0, 0, 0, 17, 17, 8, 13, 9, 0, 0, 0, 6, 0, 6, 0, 0, 13, 0, 4, 5, 6, 11, 6,
  2]) (l 24 0 2)) z z)
def v280 : Tl := (p (b 0 0 (l 0 0 7) (l 0 0 2) u279 u279))
def v281 : Tl :=
  (d 360 1 v30 (d 6 0 (p (r (-5) 5 [2, 17, 0, 11, 1, 0, 0, 0, 0, 9, 14, 2, 13, 23, 0, 2, 0, 6, 6, 11, 6, 5, 5, 2])) (p (l 6 0
  2)) v25 (p (l 24 0 2))) (p z) (p z))
def u282 : Ct := (r (-5) (-10) [1, 0, 0, 17, 17, 8, 14, 8, 0, 0, 0, 6, 0, 6, 0, 23, 0, 0, 5, 4, 6, 11, 6, 2])
def v283 : Tl :=
  (p (b 360 1 (b 6 0 (l 43 0 7) (l 6 0 2) u282 u282) (b 6 0 (r (-10) (-5) [0, 2, 0, 17, 11, 0, 9, 0, 0, 0, 9, 0, 6, 13, 0, 13,
  2, 0, 5, 6, 11, 6, 5, 2]) (l 6 0 2) (r (-5) (-10) [1, 0, 0, 17, 17, 8, 14, 9, 0, 0, 0, 6, 0, 6, 0, 23, 13, 0, 5, 5, 6, 11,
  6, 2]) (l 24 0 2)) z z))
def u284 : Ct := (r (-10) (-5) [0, 0, 17, 17, 9, 0, 8, 0, 0, 0, 7, 13, 6, 11, 0, 0, 0, 0, 4, 6, 11, 6, 3, 4])
def v285 : Tl :=
  (p (b 360 1 (l 223 0 4) (b 6 0 (b 324 1 (b 0 0 (l 0 0 7) (l 0 0 2) u284 u284) (b 0 0 (r (-5) 5 [2, 0, 17, 11, 0, 0, 0, 0, 0,
  9, 0, 8, 13, 6, 0, 2, 0, 6, 6, 11, 6, 5, 2, 4]) (l 0 0 2) (r (-10) (-5) [0, 0, 17, 17, 9, 0, 9, 0, 0, 0, 7, 13, 6, 11, 0,
  13, 0, 0, 5, 6, 11, 6, 3, 4]) (l 18 0 2)) z z) (l 6 0 2) (l 168 0 5) (l 24 0 2)) z z))
def u286 : Ct := (r (-5) (-10) [0, 0, 2, 17, 17, 10, 13, 8, 0, 0, 0, 8, 0, 6, 0, 0, 0, 1, 4, 4, 6, 11, 6, 4])
def u287 : Ct :=
  (b 360 1 (b 6 0 (l 43 0 7) (l 6 0 2) u286 u286) (b 6 0 (r (-10) (-5) [0, 2, 17, 17, 11, 0, 8, 0, 0, 0, 9, 13, 6, 13, 0, 0,
  2, 0, 4, 6, 11, 6, 5, 4]) (l 6 0 2) (r (-5) (-10) [0, 0, 2, 17, 17, 10, 13, 9, 0, 0, 0, 8, 0, 6, 0, 0, 13, 1, 4, 5, 6, 11,
  6, 4]) (l 24 0 2)) z z)
def v288 : Tl := (p (b 0 0 (l 0 0 7) (l 0 0 2) u287 u287))
def v289 : Tl := (p (r (-5) 5 [2, 17, 17, 11, 1, 0, 0, 0, 0, 9, 14, 8, 13, 23, 0, 2, 0, 6, 6, 11, 6, 5, 5, 4]))
def u290 : Ct := (r (-5) (-10) [1, 0, 2, 17, 17, 10, 14, 8, 0, 0, 0, 8, 0, 6, 0, 23, 0, 1, 5, 4, 6, 11, 6, 4])
def v291 : Tl :=
  (p (b 360 1 (b 6 0 (l 43 0 7) (l 6 0 2) u290 u290) (b 6 0 (r (-10) (-5) [0, 2, 17, 17, 11, 0, 9, 0, 0, 0, 9, 13, 6, 13, 0,
  13, 2, 0, 5, 6, 11, 6, 5, 4]) (l 6 0 2) (r (-5) (-10) [1, 0, 2, 17, 17, 10, 14, 9, 0, 0, 0, 8, 0, 6, 0, 23, 13, 1, 5, 5, 6,
  11, 6, 4]) (l 24 0 2)) z z))
def v292 : Tl :=
  (d 234 0 (p (b 0 0 (l 0 0 5) (l 0 0 2) (b 0 1 (b 4 1 (b 5 1 (b 222 0 (b 360 1 (l 223 0 4) (b 6 0 (b 228 0 (b 396 1 (l 230 0
  4) (b 12 0 u256 u256 (l 210 0 5) (l 30 0 2)) z z) (b 396 1 (l 302 0 6) (b 12 0 u257 u257 (l 215 0 7) (l 30 0 2)) z z) (l 372
  0 6) z) (l 6 0 2) (l 168 0 5) (l 24 0 2)) z z) (b 228 0 (b 396 1 (l 230 0 4) (b 12 0 u263 u263 (l 210 0 5) (l 30 0 2)) z z)
  (b 396 1 (l 302 0 6) (b 12 0 u269 u269 (l 215 0 7) (l 30 0 2)) z z) (l 372 0 6) z) (l 335 0 6) z) (g 5 1) z z) (g 4 1) z z)
  (g 0 1) z z) (b 0 1 (b 0 2 (b 4 2 (b 5 2 (b 222 0 (b 360 1 (l 223 0 4) (b 6 0 (b 228 0 (b 396 1 (l 230 0 4) (b 12 0 u270
  u270 (l 210 0 5) (l 30 0 2)) z z) (b 396 1 (l 302 0 6) (b 12 0 u271 u271 (l 215 0 7) (l 30 0 2)) z z) (l 372 0 6) z) (l 6 0
  2) (l 168 0 5) (l 24 0 2)) z z) (b 228 0 (b 396 1 (l 230 0 4) (b 12 0 u272 u272 (l 210 0 5) (l 30 0 2)) z z) (b 396 1 (l 302
  0 6) (b 12 0 u273 u273 (l 215 0 7) (l 30 0 2)) z z) (l 372 0 6) z) (l 335 0 6) z) (g 5 2) z z) (g 4 2) z z) (g 0 2) z z) (l
  18 0 2) z z))) (d 306 2 (d 228 0 (d 396 1 (p (l 230 0 4)) (d 12 0 (d 34 1 (d 35 1 (d 222 0 (p (b 360 1 (l 223 0 4) (b 6 0 (b
  324 1 u275 (b 0 0 u276 (l 0 0 2) u277 (l 18 0 2)) z z) (l 6 0 2) (l 168 0 5) (l 24 0 2)) z z)) (d 324 1 v280 (d 0 0 v281 (p
  (l 0 0 2)) v283 (p (l 18 0 2))) (p z) (p z)) (p (l 335 0 6)) (p z)) (p (g 35 1)) (p z) (p z)) (p (g 34 1)) (p z) (p z)) (d
  34 2 (d 35 2 (d 222 0 (p (b 360 1 (l 223 0 4) (b 6 0 (b 324 1 u275 (b 0 0 (r (-5) 5 [2, 0, 12, 11, 0, 0, 0, 0, 0, 9, 0, 3,
  13, 6, 0, 2, 0, 6, 6, 11, 6, 5, 2, 2]) (l 0 0 2) u277 (l 18 0 2)) z z) (l 6 0 2) (l 168 0 5) (l 24 0 2)) z z)) (d 324 1 v280
  (d 0 0 (d 360 1 v38 (d 6 0 (p (r (-5) 5 [2, 17, 12, 11, 1, 0, 0, 0, 0, 9, 14, 3, 13, 23, 0, 2, 0, 6, 6, 11, 6, 5, 5, 2])) (p
  (l 6 0 2)) v33 (p (l 24 0 2))) (p z) (p z)) (p (l 0 0 2)) v283 (p (l 18 0 2))) (p z) (p z)) (p (l 335 0 6)) (p z)) (p (g 35
  2)) (p z) (p z)) (p (g 34 2)) (p z) (p z)) (p (l 210 0 5)) (p (l 30 0 2))) (p z) (p z)) (d 300 2 (d 396 1 (p (l 302 0 6)) (d
  12 0 (d 34 1 (d 222 0 v285 (d 324 1 v288 (d 0 0 (d 360 1 v30 (d 6 0 v289 (p (l 6 0 2)) v25 (p (l 24 0 2))) (p z) (p z)) (p
  (l 0 0 2)) v291 (p (l 18 0 2))) (p z) (p z)) (p (l 335 0 6)) (p z)) (p (g 34 1)) (p z) (p z)) (d 34 2 (d 222 0 v285 (d 324 1
  v288 (d 0 0 (d 360 1 v38 (d 6 0 v289 (p (l 6 0 2)) v33 (p (l 24 0 2))) (p z) (p z)) (p (l 0 0 2)) v291 (p (l 18 0 2))) (p z)
  (p z)) (p (l 335 0 6)) (p z)) (p (g 34 2)) (p z) (p z)) (p (l 215 0 7)) (p (l 30 0 2))) (p z) (p z)) (p (g 300 2)) (p z) (p
  z)) (p (l 372 0 6)) (p z)) (p (g 306 2)) (p z) (p z)) (p (l 415 0 6)) (p z))
def v293 : Tl :=
  (p (b 6 0 (l 42 0 5) (l 6 0 2) (r 5 (-5) [8, 0, 0, 0, 0, 0, 6, 0, 2, 0, 0, 0, 0, 0, 6, 0, 6, 0, 2, 2, 2, 6, 11, 6]) (b 6 1
  (r 5 (-5) [8, 0, 0, 0, 0, 0, 6, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 2, 2, 2, 6, 11, 6]) (l 24 0 2) z z)))
def u294 : Ct := (r 5 (-5) [8, 0, 0, 0, 17, 0, 6, 13, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 2, 4, 2, 6, 11, 6])
def v295 : Tl := (p (b 6 0 (l 43 0 7) (l 6 0 2) u294 u294))
def v296 : Tl := (p (r 5 (-5) [8, 1, 0, 0, 17, 0, 6, 14, 2, 0, 0, 0, 0, 0, 6, 0, 23, 0, 2, 5, 2, 6, 11, 6]))
def v297 : Tl :=
  (p (b 6 0 (l 42 0 5) (l 6 0 2) (r 5 (-5) [10, 0, 0, 2, 0, 0, 8, 0, 2, 0, 0, 0, 1, 0, 6, 0, 6, 0, 4, 2, 2, 6, 11, 6]) (b 6 1
  (r 5 (-5) [10, 0, 0, 2, 0, 0, 8, 0, 2, 0, 0, 0, 1, 0, 6, 0, 0, 0, 4, 2, 2, 6, 11, 6]) (l 24 0 2) z z)))
def u298 : Ct := (r 5 (-5) [10, 0, 0, 2, 17, 0, 8, 13, 2, 0, 0, 0, 1, 0, 6, 0, 0, 0, 4, 4, 2, 6, 11, 6])
def v299 : Tl := (p (b 6 0 (l 43 0 7) (l 6 0 2) u298 u298))
def v300 : Tl := (p (r 5 (-5) [10, 1, 0, 2, 17, 0, 8, 14, 2, 0, 0, 0, 1, 0, 6, 0, 23, 0, 4, 5, 2, 6, 11, 6]))
def v301 : Tl :=
  (p (b 6 0 (l 42 0 5) (l 6 0 2) (r 5 (-5) [8, 0, 0, 0, 0, 12, 6, 0, 3, 0, 0, 0, 0, 0, 6, 0, 6, 0, 2, 2, 2, 6, 11, 6]) (b 6 1
  (r 5 (-5) [8, 0, 0, 0, 0, 12, 6, 0, 3, 0, 0, 0, 0, 0, 6, 0, 0, 0, 2, 2, 2, 6, 11, 6]) (l 24 0 2) z z)))
def u302 : Ct := (r 5 (-5) [8, 0, 0, 0, 17, 12, 6, 13, 3, 0, 0, 0, 0, 0, 6, 0, 0, 0, 2, 4, 2, 6, 11, 6])
def v303 : Tl := (p (b 6 0 (l 43 0 7) (l 6 0 2) u302 u302))
def v304 : Tl := (p (r 5 (-5) [8, 1, 0, 0, 17, 12, 6, 14, 3, 0, 0, 0, 0, 0, 6, 0, 23, 0, 2, 5, 2, 6, 11, 6]))
def v305 : Tl :=
  (p (b 6 0 (l 42 0 5) (l 6 0 2) (r 5 (-5) [10, 0, 0, 2, 0, 12, 8, 0, 3, 0, 0, 0, 1, 0, 6, 0, 6, 0, 4, 2, 2, 6, 11, 6]) (b 6 1
  (r 5 (-5) [10, 0, 0, 2, 0, 12, 8, 0, 3, 0, 0, 0, 1, 0, 6, 0, 0, 0, 4, 2, 2, 6, 11, 6]) (l 24 0 2) z z)))
def u306 : Ct := (r 5 (-5) [10, 0, 0, 2, 17, 12, 8, 13, 3, 0, 0, 0, 1, 0, 6, 0, 0, 0, 4, 4, 2, 6, 11, 6])
def v307 : Tl := (p (b 6 0 (l 43 0 7) (l 6 0 2) u306 u306))
def v308 : Tl := (p (r 5 (-5) [10, 1, 0, 2, 17, 12, 8, 14, 3, 0, 0, 0, 1, 0, 6, 0, 23, 0, 4, 5, 2, 6, 11, 6]))
def u309 : Ct := (r (-5) (-10) [0, 0, 0, 0, 0, 9, 0, 2, 0, 0, 0, 7, 0, 6, 11, 0, 0, 0, 2, 2, 6, 11, 6, 3])
def u310 : Ct := (r (-5) (-10) [0, 0, 0, 17, 0, 9, 13, 2, 0, 0, 0, 7, 0, 6, 11, 0, 0, 0, 4, 2, 6, 11, 6, 3])
def u311 : Ct := (r 5 (-5) [8, 0, 0, 0, 0, 17, 6, 0, 8, 0, 0, 0, 0, 0, 6, 0, 0, 0, 2, 2, 4, 6, 11, 6])
def u312 : Ct := (b 12 0 (l 86 0 7) (l 12 0 2) u311 u311)
def u313 : Ct := (r (-5) (-10) [0, 0, 2, 0, 0, 11, 0, 2, 0, 0, 0, 9, 0, 6, 13, 0, 0, 2, 2, 2, 6, 11, 6, 5])
def u314 : Ct := (r 5 (-5) [8, 0, 0, 0, 0, 17, 6, 0, 9, 0, 0, 0, 0, 0, 6, 0, 0, 13, 2, 2, 5, 6, 11, 6])
def u315 : Ct := (r 5 (-5) [8, 0, 0, 0, 0, 17, 6, 0, 8, 0, 0, 0, 0, 0, 6, 0, 6, 0, 2, 2, 4, 6, 11, 6])
def u316 : Ct :=
  (b 360 1 (b 396 1 u312 (b 12 0 u313 (l 12 0 2) u314 (l 30 0 2)) z z) (b 396 1 (b 12 0 (l 86 0 7) (l 12 0 2) u315 u315) (b 12
  0 u313 (l 12 0 2) (r 5 (-5) [8, 0, 0, 0, 0, 17, 6, 0, 9, 0, 0, 0, 0, 0, 6, 0, 6, 13, 2, 2, 5, 6, 11, 6]) (l 30 0 2)) z z) z
  z)
def u317 : Ct := (r 5 (-5) [10, 0, 0, 2, 0, 17, 8, 0, 8, 0, 0, 0, 1, 0, 6, 0, 0, 0, 4, 2, 4, 6, 11, 6])
def u318 : Ct := (b 12 0 (l 86 0 7) (l 12 0 2) u317 u317)
def u319 : Ct := (r (-5) (-10) [0, 0, 2, 17, 0, 11, 13, 2, 0, 0, 0, 9, 0, 6, 13, 0, 0, 2, 4, 2, 6, 11, 6, 5])
def u320 : Ct := (r 5 (-5) [10, 0, 0, 2, 0, 17, 8, 0, 9, 0, 0, 0, 1, 0, 6, 0, 0, 13, 4, 2, 5, 6, 11, 6])
def u321 : Ct := (r 5 (-5) [10, 0, 0, 2, 0, 17, 8, 0, 8, 0, 0, 0, 1, 0, 6, 0, 6, 0, 4, 2, 4, 6, 11, 6])
def u322 : Ct :=
  (b 360 1 (b 396 1 u318 (b 12 0 u319 (l 12 0 2) u320 (l 30 0 2)) z z) (b 396 1 (b 12 0 (l 86 0 7) (l 12 0 2) u321 u321) (b 12
  0 u319 (l 12 0 2) (r 5 (-5) [10, 0, 0, 2, 0, 17, 8, 0, 9, 0, 0, 0, 1, 0, 6, 0, 6, 13, 4, 2, 5, 6, 11, 6]) (l 30 0 2)) z z) z
  z)
def u323 : Ct := (r (-5) (-10) [0, 0, 0, 0, 12, 9, 0, 3, 0, 0, 0, 7, 0, 6, 11, 0, 0, 0, 2, 2, 6, 11, 6, 3])
def u324 : Ct := (r (-5) (-10) [0, 0, 0, 17, 12, 9, 13, 3, 0, 0, 0, 7, 0, 6, 11, 0, 0, 0, 4, 2, 6, 11, 6, 3])
def u325 : Ct :=
  (b 396 1 u312 (b 12 0 (r (-5) (-10) [0, 0, 2, 0, 12, 11, 0, 3, 0, 0, 0, 9, 0, 6, 13, 0, 0, 2, 2, 2, 6, 11, 6, 5]) (l 12 0 2)
  u314 (l 30 0 2)) z z)
def u326 : Ct :=
  (b 396 1 u318 (b 12 0 (r (-5) (-10) [0, 0, 2, 17, 12, 11, 13, 3, 0, 0, 0, 9, 0, 6, 13, 0, 0, 2, 4, 2, 6, 11, 6, 5]) (l 12 0
  2) u320 (l 30 0 2)) z z)
def v327 : Tl :=
  (d 396 1 v186 (d 12 0 (p (r (-10) (-5) [0, 0, 17, 0, 9, 1, 2, 0, 0, 0, 7, 14, 6, 11, 23, 0, 0, 0, 2, 6, 11, 6, 3, 5])) (p (l
  12 0 2)) v161 (p (l 30 0 2))) (p z) (p z))
def u328 : Ct := (r (-5) (-10) [0, 0, 0, 0, 17, 9, 0, 8, 0, 0, 0, 7, 0, 6, 11, 0, 0, 0, 2, 4, 6, 11, 6, 3])
def u329 : Ct := (b 6 0 (l 43 0 7) (l 6 0 2) u328 u328)
def u330 : Ct := (r (-10) (-5) [0, 2, 0, 0, 11, 0, 2, 0, 0, 0, 9, 0, 6, 13, 6, 0, 2, 0, 2, 6, 11, 6, 5, 2])
def u331 : Ct := (r (-5) (-10) [0, 0, 0, 0, 17, 9, 0, 9, 0, 0, 0, 7, 0, 6, 11, 0, 13, 0, 2, 5, 6, 11, 6, 3])
def u332 : Ct := (r 5 (-5) [8, 0, 0, 0, 17, 17, 6, 13, 8, 0, 0, 0, 0, 0, 6, 0, 0, 0, 2, 4, 4, 6, 11, 6])
def u333 : Ct :=
  (b 396 1 (b 12 0 (l 86 0 7) (l 12 0 2) u332 u332) (b 12 0 (r (-5) (-10) [0, 0, 2, 0, 17, 11, 0, 8, 0, 0, 0, 9, 0, 6, 13, 0,
  0, 2, 2, 4, 6, 11, 6, 5]) (l 12 0 2) (r 5 (-5) [8, 0, 0, 0, 17, 17, 6, 13, 9, 0, 0, 0, 0, 0, 6, 0, 0, 13, 2, 4, 5, 6, 11,
  6]) (l 30 0 2)) z z)
def v334 : Tl := (p (b 6 0 (l 43 0 7) (l 6 0 2) u333 u333))
def v335 : Tl :=
  (d 396 1 v186 (d 12 0 (p (r (-10) (-5) [0, 2, 17, 0, 11, 1, 2, 0, 0, 0, 9, 14, 6, 13, 23, 0, 2, 0, 2, 6, 11, 6, 5, 5])) (p
  (l 12 0 2)) v161 (p (l 30 0 2))) (p z) (p z))
def u336 : Ct := (r 5 (-5) [8, 1, 0, 0, 17, 17, 6, 14, 8, 0, 0, 0, 0, 0, 6, 0, 23, 0, 2, 5, 4, 6, 11, 6])
def v337 : Tl :=
  (p (b 396 1 (b 12 0 (l 86 0 7) (l 12 0 2) u336 u336) (b 12 0 (r (-5) (-10) [0, 0, 2, 0, 17, 11, 0, 9, 0, 0, 0, 9, 0, 6, 13,
  0, 13, 2, 2, 5, 6, 11, 6, 5]) (l 12 0 2) (r 5 (-5) [8, 1, 0, 0, 17, 17, 6, 14, 9, 0, 0, 0, 0, 0, 6, 0, 23, 13, 2, 5, 5, 6,
  11, 6]) (l 30 0 2)) z z))
def v338 : Tl :=
  (p (b 396 1 (l 230 0 4) (b 12 0 (r (-10) (-5) [0, 0, 0, 17, 9, 0, 8, 0, 0, 0, 7, 0, 6, 11, 6, 0, 0, 0, 4, 6, 11, 6, 3, 2])
  (l 12 0 2) (l 210 0 5) (l 30 0 2)) z z))
def v339 : Tl := (p (r (-10) (-5) [0, 0, 17, 17, 9, 1, 8, 0, 0, 0, 7, 14, 6, 11, 23, 0, 0, 0, 4, 6, 11, 6, 3, 5]))
def u340 : Ct := (r (-5) (-10) [0, 0, 0, 17, 17, 9, 13, 8, 0, 0, 0, 7, 0, 6, 11, 0, 0, 0, 4, 4, 6, 11, 6, 3])
def v341 : Tl :=
  (p (b 396 1 (l 230 0 4) (b 12 0 (b 360 1 (b 6 0 (l 43 0 7) (l 6 0 2) u340 u340) (b 6 0 (r (-10) (-5) [0, 2, 0, 17, 11, 0, 8,
  0, 0, 0, 9, 0, 6, 13, 6, 0, 2, 0, 4, 6, 11, 6, 5, 2]) (l 6 0 2) (r (-5) (-10) [0, 0, 0, 17, 17, 9, 13, 9, 0, 0, 0, 7, 0, 6,
  11, 0, 13, 0, 4, 5, 6, 11, 6, 3]) (l 24 0 2)) z z) (l 12 0 2) (l 210 0 5) (l 30 0 2)) z z))
def u342 : Ct := (r 5 (-5) [10, 0, 0, 2, 17, 17, 8, 13, 8, 0, 0, 0, 1, 0, 6, 0, 0, 0, 4, 4, 4, 6, 11, 6])
def u343 : Ct :=
  (b 396 1 (b 12 0 (l 86 0 7) (l 12 0 2) u342 u342) (b 12 0 (r (-5) (-10) [0, 0, 2, 17, 17, 11, 13, 8, 0, 0, 0, 9, 0, 6, 13,
  0, 0, 2, 4, 4, 6, 11, 6, 5]) (l 12 0 2) (r 5 (-5) [10, 0, 0, 2, 17, 17, 8, 13, 9, 0, 0, 0, 1, 0, 6, 0, 0, 13, 4, 4, 5, 6,
  11, 6]) (l 30 0 2)) z z)
def v344 : Tl := (p (b 6 0 (l 43 0 7) (l 6 0 2) u343 u343))
def v345 : Tl := (p (r (-10) (-5) [0, 2, 17, 17, 11, 1, 8, 0, 0, 0, 9, 14, 6, 13, 23, 0, 2, 0, 4, 6, 11, 6, 5, 5]))
def u346 : Ct := (r 5 (-5) [10, 1, 0, 2, 17, 17, 8, 14, 8, 0, 0, 0, 1, 0, 6, 0, 23, 0, 4, 5, 4, 6, 11, 6])
def v347 : Tl :=
  (p (b 396 1 (b 12 0 (l 86 0 7) (l 12 0 2) u346 u346) (b 12 0 (r (-5) (-10) [0, 0, 2, 17, 17, 11, 13, 9, 0, 0, 0, 9, 0, 6,
  13, 0, 13, 2, 4, 5, 6, 11, 6, 5]) (l 12 0 2) (r 5 (-5) [10, 1, 0, 2, 17, 17, 8, 14, 9, 0, 0, 0, 1, 0, 6, 0, 23, 13, 4, 5, 5,
  6, 11, 6]) (l 30 0 2)) z z))
def v348 : Tl :=
  (d 234 0 (d 0 0 (p (l 0 0 5)) (p (l 0 0 2)) (d 0 1 (d 4 1 (d 5 1 (d 222 0 (d 360 1 (p (l 223 0 4)) (d 6 0 (d 228 0 (p (b 396
  1 (l 230 0 4) (b 12 0 (r (-10) (-5) [0, 0, 0, 0, 9, 0, 2, 0, 0, 0, 7, 0, 6, 11, 6, 0, 0, 0, 2, 6, 11, 6, 3, 2]) (l 12 0 2)
  (l 210 0 5) (l 30 0 2)) z z)) v327 (p (l 372 0 6)) (p z)) (p (l 6 0 2)) (p (l 168 0 5)) (p (l 24 0 2))) (p z) (p z)) (d 228
  0 (p (b 396 1 (l 230 0 4) (b 12 0 (b 360 1 u329 (b 6 0 u330 (l 6 0 2) u331 (l 24 0 2)) z z) (l 12 0 2) (l 210 0 5) (l 30 0
  2)) z z)) (d 360 1 v334 (d 6 0 v335 (p (l 6 0 2)) v337 (p (l 24 0 2))) (p z) (p z)) (p (l 372 0 6)) (p z)) (p (l 335 0 6))
  (p z)) (p (g 5 1)) (p z) (p z)) (p (g 4 1)) (p z) (p z)) (p (g 0 1)) (p z) (p z)) (d 0 2 (d 4 2 (d 5 2 (d 222 0 (d 360 1 (p
  (l 223 0 4)) (d 6 0 (d 228 0 (p (b 396 1 (l 230 0 4) (b 12 0 (r (-10) (-5) [0, 0, 0, 12, 9, 0, 3, 0, 0, 0, 7, 0, 6, 11, 6,
  0, 0, 0, 2, 6, 11, 6, 3, 2]) (l 12 0 2) (l 210 0 5) (l 30 0 2)) z z)) (d 396 1 v200 (d 12 0 (p (r (-10) (-5) [0, 0, 17, 12,
  9, 1, 3, 0, 0, 0, 7, 14, 6, 11, 23, 0, 0, 0, 2, 6, 11, 6, 3, 5])) (p (l 12 0 2)) v162 (p (l 30 0 2))) (p z) (p z)) (p (l 372
  0 6)) (p z)) (p (l 6 0 2)) (p (l 168 0 5)) (p (l 24 0 2))) (p z) (p z)) (d 228 0 (p (b 396 1 (l 230 0 4) (b 12 0 (b 360 1
  u329 (b 6 0 (r (-10) (-5) [0, 2, 0, 12, 11, 0, 3, 0, 0, 0, 9, 0, 6, 13, 6, 0, 2, 0, 2, 6, 11, 6, 5, 2]) (l 6 0 2) u331 (l 24
  0 2)) z z) (l 12 0 2) (l 210 0 5) (l 30 0 2)) z z)) (d 360 1 v334 (d 6 0 (d 396 1 v200 (d 12 0 (p (r (-10) (-5) [0, 2, 17,
  12, 11, 1, 3, 0, 0, 0, 9, 14, 6, 13, 23, 0, 2, 0, 2, 6, 11, 6, 5, 5])) (p (l 12 0 2)) v162 (p (l 30 0 2))) (p z) (p z)) (p
  (l 6 0 2)) v337 (p (l 24 0 2))) (p z) (p z)) (p (l 372 0 6)) (p z)) (p (l 335 0 6)) (p z)) (p (g 5 2)) (p z) (p z)) (p (g 4
  2)) (p z) (p z)) (p (g 0 2)) (p z) (p z))) (d 342 2 (d 0 0 (p (l 0 0 7)) (p (l 0 0 2)) (d 4 1 (d 5 1 (d 222 0 (d 360 1 (p (l
  223 0 4)) (d 6 0 (d 228 0 v338 (d 396 1 v186 (d 12 0 v339 (p (l 12 0 2)) v161 (p (l 30 0 2))) (p z) (p z)) (p (l 372 0 6))
  (p z)) (p (l 6 0 2)) (p (l 168 0 5)) (p (l 24 0 2))) (p z) (p z)) (d 228 0 v341 (d 360 1 v344 (d 6 0 (d 396 1 v186 (d 12 0
  v345 (p (l 12 0 2)) v161 (p (l 30 0 2))) (p z) (p z)) (p (l 6 0 2)) v347 (p (l 24 0 2))) (p z) (p z)) (p (l 372 0 6)) (p z))
  (p (l 335 0 6)) (p z)) (p (g 5 1)) (p z) (p z)) (p (g 4 1)) (p z) (p z)) (d 4 2 (d 5 2 (d 222 0 (d 360 1 (p (l 223 0 4)) (d
  6 0 (d 228 0 v338 (d 396 1 v200 (d 12 0 v339 (p (l 12 0 2)) v162 (p (l 30 0 2))) (p z) (p z)) (p (l 372 0 6)) (p z)) (p (l 6
  0 2)) (p (l 168 0 5)) (p (l 24 0 2))) (p z) (p z)) (d 228 0 v341 (d 360 1 v344 (d 6 0 (d 396 1 v200 (d 12 0 v345 (p (l 12 0
  2)) v162 (p (l 30 0 2))) (p z) (p z)) (p (l 6 0 2)) v347 (p (l 24 0 2))) (p z) (p z)) (p (l 372 0 6)) (p z)) (p (l 335 0 6))
  (p z)) (p (g 5 2)) (p z) (p z)) (p (g 4 2)) (p z) (p z))) (p (g 342 2)) (p z) (p z)) (p (l 415 0 6)) (p z))
def v349 : Tl :=
  (d 246 0 (d 228 0 (p (l 228 0 2)) (d 336 2 (d 12 0 (p (l 84 0 5)) (p (l 12 0 2)) (d 12 1 (d 13 1 (d 14 1 (d 16 1 (d 222 0 (d
  240 0 (p (l 222 0 2)) (d 360 1 (p (l 223 0 4)) (d 6 0 (d 234 0 (d 0 0 (p (l 0 0 5)) (p (l 0 0 2)) v161 v162) v164 (p (l 415
  0 6)) (p z)) (p (l 6 0 2)) (p (l 168 0 5)) (p (l 24 0 2))) (p z) (p z)) (p (l 242 0 6)) (p z)) (d 234 0 (d 0 0 (p (l 0 0 5))
  (p (l 0 0 2)) (d 240 0 v293 (d 360 1 v295 (d 6 0 v161 (p (l 6 0 2)) v296 (p (l 24 0 2))) (p z) (p z)) (p (l 242 0 6)) (p z))
  (d 240 0 v293 (d 360 1 v295 (d 6 0 v162 (p (l 6 0 2)) v296 (p (l 24 0 2))) (p z) (p z)) (p (l 242 0 6)) (p z))) (d 0 0 (p (l
  0 0 7)) (p (l 0 0 2)) (d 240 0 v297 (d 360 1 v299 (d 6 0 v161 (p (l 6 0 2)) v300 (p (l 24 0 2))) (p z) (p z)) (p (l 242 0
  6)) (p z)) (d 240 0 v297 (d 360 1 v299 (d 6 0 v162 (p (l 6 0 2)) v300 (p (l 24 0 2))) (p z) (p z)) (p (l 242 0 6)) (p z)))
  (p (l 415 0 6)) (p z)) (p (l 335 0 6)) (p z)) (p (g 16 1)) (p z) (p z)) (p (g 14 1)) (p z) (p z)) (p (g 13 1)) (p z) (p z))
  (p (g 12 1)) (p z) (p z)) (d 12 1 (d 12 2 (d 13 2 (d 14 2 (d 16 2 (d 222 0 (d 240 0 (p (l 222 0 2)) (d 360 1 (p (l 223 0 4))
  (d 6 0 (d 234 0 (d 0 0 (p (l 0 0 5)) (p (l 0 0 2)) v171 v172) v174 (p (l 415 0 6)) (p z)) (p (l 6 0 2)) (p (l 168 0 5)) (p
  (l 24 0 2))) (p z) (p z)) (p (l 242 0 6)) (p z)) (d 234 0 (d 0 0 (p (l 0 0 5)) (p (l 0 0 2)) (d 240 0 v301 (d 360 1 v303 (d
  6 0 v171 (p (l 6 0 2)) v304 (p (l 24 0 2))) (p z) (p z)) (p (l 242 0 6)) (p z)) (d 240 0 v301 (d 360 1 v303 (d 6 0 v172 (p
  (l 6 0 2)) v304 (p (l 24 0 2))) (p z) (p z)) (p (l 242 0 6)) (p z))) (d 0 0 (p (l 0 0 7)) (p (l 0 0 2)) (d 240 0 v305 (d 360
  1 v307 (d 6 0 v171 (p (l 6 0 2)) v308 (p (l 24 0 2))) (p z) (p z)) (p (l 242 0 6)) (p z)) (d 240 0 v305 (d 360 1 v307 (d 6 0
  v172 (p (l 6 0 2)) v308 (p (l 24 0 2))) (p z) (p z)) (p (l 242 0 6)) (p z))) (p (l 415 0 6)) (p z)) (p (l 335 0 6)) (p z))
  (p (g 16 2)) (p z) (p z)) (p (g 14 2)) (p z) (p z)) (p (g 13 2)) (p z) (p z)) (p (g 12 2)) (p z) (p z)) (p (l 30 0 2)) (p z)
  (p z))) (p (g 336 2)) (p z) (p z)) (p u181) (p z)) (d 354 2 (d 240 0 (p (b 222 0 (l 222 0 2) (b 330 2 (b 6 0 (l 42 0 5) (l 6
  0 2) (b 6 1 (b 7 1 (b 11 1 (b 228 0 (b 396 1 (l 230 0 4) (b 12 0 (b 234 0 (b 0 0 (l 0 0 5) (l 0 0 2) u309 u309) (b 0 0 (l 0
  0 7) (l 0 0 2) u310 u310) (l 415 0 6) z) (l 12 0 2) (l 210 0 5) (l 30 0 2)) z z) (b 234 0 (b 0 0 (l 0 0 5) (l 0 0 2) u316
  u316) (b 0 0 (l 0 0 7) (l 0 0 2) u322 u322) (l 415 0 6) z) (l 372 0 6) z) (g 11 1) z z) (g 7 1) z z) (g 6 1) z z) (b 6 1 (b
  6 2 (b 7 2 (b 11 2 (b 228 0 (b 396 1 (l 230 0 4) (b 12 0 (b 234 0 (b 0 0 (l 0 0 5) (l 0 0 2) u323 u323) (b 0 0 (l 0 0 7) (l
  0 0 2) u324 u324) (l 415 0 6) z) (l 12 0 2) (l 210 0 5) (l 30 0 2)) z z) (b 234 0 (b 0 0 (l 0 0 5) (l 0 0 2) u325 u325) (b 0
  0 (l 0 0 7) (l 0 0 2) u326 u326) (l 415 0 6) z) (l 372 0 6) z) (g 11 2) z z) (g 7 2) z z) (g 6 2) z z) (l 24 0 2) z z)) (g
  330 2) z z) u182 z)) (d 348 2 v348 (p (g 348 2)) (p z) (p z)) (p (l 242 0 6)) (p z)) (p (g 354 2)) (p z) (p z)) (p (l 285 0
  6)) (p z))
def u350 : Ct := (r 10 5 [17, 8, 0, 0, 0, 17, 0, 6, 13, 9, 0, 0, 13, 0, 0, 6, 0, 0, 6, 2, 4, 5, 6, 11])
def v351 : Tl := (p (b 12 0 (l 86 0 7) (l 12 0 2) u350 u350))
def v352 : Tl := (p (r 10 5 [17, 8, 1, 0, 0, 17, 0, 6, 14, 9, 0, 0, 13, 0, 0, 6, 0, 23, 6, 2, 5, 5, 6, 11]))
def u353 : Ct := (r 10 5 [17, 9, 0, 0, 0, 17, 0, 7, 13, 9, 0, 0, 13, 0, 0, 6, 11, 0, 6, 3, 4, 5, 6, 11])
def u354 : Ct := (r 10 5 [17, 10, 0, 0, 2, 0, 0, 8, 0, 9, 0, 0, 13, 1, 0, 6, 0, 6, 6, 4, 2, 5, 6, 11])
def u355 : Ct := (r 10 5 [17, 10, 0, 0, 2, 0, 0, 8, 0, 9, 0, 0, 13, 1, 0, 6, 0, 0, 6, 4, 2, 5, 6, 11])
def u356 : Ct := (r 10 5 [17, 10, 0, 0, 2, 17, 0, 8, 13, 9, 0, 0, 13, 1, 0, 6, 0, 0, 6, 4, 4, 5, 6, 11])
def v357 : Tl := (p (b 12 0 (l 86 0 7) (l 12 0 2) u356 u356))
def v358 : Tl := (p (r 10 5 [17, 10, 1, 0, 2, 17, 0, 8, 14, 9, 0, 0, 13, 1, 0, 6, 0, 23, 6, 4, 5, 5, 6, 11]))
def u359 : Ct := (r 5 10 [17, 17, 10, 1, 0, 2, 0, 0, 8, 14, 9, 0, 23, 13, 1, 0, 6, 0, 11, 6, 4, 5, 5, 6])
def u360 : Ct := (r 10 5 [17, 11, 0, 0, 2, 17, 0, 9, 13, 9, 0, 0, 13, 2, 0, 6, 13, 0, 6, 5, 4, 5, 6, 11])
def v361 : Tl :=
  (d 228 0 (d 246 0 (p (l 228 0 2)) (d 396 1 (p (l 230 0 4)) (d 12 0 (d 240 0 v27 v281 (p (l 242 0 6)) (p z)) (p (l 12 0 2))
  (p (l 210 0 5)) (p (l 30 0 2))) (p z) (p z)) (p (l 285 0 6)) (p z)) (d 240 0 (d 6 0 (p (l 42 0 5)) (p (l 6 0 2)) (d 246 0 (p
  (b 12 0 (l 84 0 5) (l 12 0 2) (r 10 5 [17, 9, 0, 0, 0, 0, 0, 7, 0, 9, 0, 0, 13, 0, 0, 6, 11, 6, 6, 3, 2, 5, 6, 11]) (b 12 1
  (r 10 5 [17, 9, 0, 0, 0, 0, 0, 7, 0, 9, 0, 0, 13, 0, 0, 6, 11, 0, 6, 3, 2, 5, 6, 11]) (l 30 0 2) z z))) (d 360 1 (d 396 1
  v351 (d 12 0 v25 (p (l 12 0 2)) v352 (p (l 30 0 2))) (p z) (p z)) (d 396 1 (p (b 12 0 (l 86 0 7) (l 12 0 2) u353 u353)) (d
  12 0 v25 (p (l 12 0 2)) (p (r 10 5 [17, 9, 1, 0, 0, 17, 0, 7, 14, 9, 0, 0, 13, 0, 0, 6, 11, 23, 6, 3, 5, 5, 6, 11])) (p (l
  30 0 2))) (p z) (p z)) (p z) (p z)) (p (l 285 0 6)) (p z)) (d 6 1 (d 246 0 (p (b 12 0 (l 84 0 5) (l 12 0 2) (r 10 5 [17, 8,
  0, 0, 0, 0, 0, 6, 0, 9, 0, 0, 13, 0, 0, 6, 0, 6, 6, 2, 2, 5, 6, 11]) (b 12 1 (r 10 5 [17, 8, 0, 0, 0, 0, 0, 6, 0, 9, 0, 0,
  13, 0, 0, 6, 0, 0, 6, 2, 2, 5, 6, 11]) (l 30 0 2) z z))) (d 396 1 v351 (d 12 0 v26 (p (l 12 0 2)) v352 (p (l 30 0 2))) (p z)
  (p z)) (p (l 285 0 6)) (p z)) (p (l 24 0 2)) (p z) (p z))) (d 246 0 (p (b 12 0 (l 84 0 5) (l 12 0 2) (b 360 1 (b 6 0 (l 43 0
  7) (l 6 0 2) u354 u354) (b 6 0 (r 5 10 [17, 17, 9, 1, 0, 0, 0, 0, 7, 14, 9, 0, 23, 13, 0, 0, 6, 11, 11, 6, 3, 5, 5, 6]) (l 6
  0 2) (r 10 5 [17, 11, 0, 0, 2, 0, 0, 9, 0, 9, 0, 0, 13, 2, 0, 6, 13, 6, 6, 5, 2, 5, 6, 11]) (l 24 0 2)) z z) (b 12 1 (b 360
  1 (b 6 0 (l 43 0 7) (l 6 0 2) u355 u355) (b 6 0 (r 5 10 [17, 17, 8, 1, 0, 0, 0, 0, 6, 14, 9, 0, 23, 13, 0, 0, 6, 0, 11, 6,
  2, 5, 5, 6]) (l 6 0 2) (r 10 5 [17, 11, 0, 0, 2, 0, 0, 9, 0, 9, 0, 0, 13, 2, 0, 6, 13, 0, 6, 5, 2, 5, 6, 11]) (l 24 0 2)) z
  z) (l 30 0 2) z z))) (d 360 1 (d 6 0 (p (l 43 0 7)) (p (l 6 0 2)) (d 396 1 v357 (d 12 0 v25 (p (l 12 0 2)) v358 (p (l 30 0
  2))) (p z) (p z)) (d 396 1 v357 (d 12 0 v26 (p (l 12 0 2)) v358 (p (l 30 0 2))) (p z) (p z))) (d 6 0 (p (b 396 1 (b 12 0 (l
  86 0 7) (l 12 0 2) u359 u359) (b 12 0 (r (-5) 5 [2, 17, 17, 11, 1, 0, 0, 0, 0, 9, 14, 9, 13, 23, 13, 2, 0, 6, 6, 11, 6, 5,
  5, 5]) (l 12 0 2) (r 5 10 [17, 17, 11, 1, 0, 2, 0, 0, 9, 14, 9, 0, 23, 13, 2, 0, 6, 13, 11, 6, 5, 5, 5, 6]) (l 30 0 2)) z
  z)) (p (l 6 0 2)) (d 396 1 (p (b 12 0 (l 86 0 7) (l 12 0 2) u360 u360)) (d 12 0 v25 (p (l 12 0 2)) (p (r 10 5 [17, 11, 1, 0,
  2, 17, 0, 9, 14, 9, 0, 0, 13, 2, 0, 6, 13, 23, 6, 5, 5, 5, 6, 11])) (p (l 30 0 2))) (p z) (p z)) (p (l 24 0 2))) (p z) (p
  z)) (p (l 285 0 6)) (p z)) (p (l 242 0 6)) (p z)) (p (l 372 0 6)) (p z))
def v362 : Tl := (d 12 0 (p (l 84 0 5)) (p (l 12 0 2)) v161 (d 12 1 v171 (p (l 30 0 2)) (p z) (p z)))
def u363 : Ct := (r (-5) (-10) [0, 0, 0, 0, 17, 9, 0, 8, 0, 0, 0, 7, 0, 6, 11, 6, 0, 0, 2, 4, 6, 11, 6, 3])
def u364 : Ct := (r (-5) (-10) [1, 0, 0, 17, 17, 9, 14, 8, 0, 0, 0, 7, 0, 6, 11, 23, 0, 0, 5, 4, 6, 11, 6, 3])
def u365 : Ct := (r 5 (-5) [9, 0, 0, 0, 0, 17, 7, 0, 8, 0, 0, 0, 0, 0, 6, 11, 0, 0, 3, 2, 4, 6, 11, 6])
def u366 : Ct := (b 12 0 (l 86 0 7) (l 12 0 2) u365 u365)
def u367 : Ct := (r (-5) (-10) [0, 0, 2, 0, 0, 11, 0, 2, 0, 0, 0, 9, 0, 6, 13, 6, 0, 2, 2, 2, 6, 11, 6, 5])
def u368 : Ct := (r 5 (-5) [9, 0, 0, 0, 0, 17, 7, 0, 9, 0, 0, 0, 0, 0, 6, 11, 0, 13, 3, 2, 5, 6, 11, 6])
def u369 : Ct := (r 5 (-5) [9, 0, 0, 0, 0, 17, 7, 0, 8, 0, 0, 0, 0, 0, 6, 11, 6, 0, 3, 2, 4, 6, 11, 6])
def u370 : Ct := (r 5 (-5) [9, 0, 0, 0, 17, 0, 7, 13, 2, 0, 0, 0, 0, 0, 6, 11, 0, 0, 3, 4, 2, 6, 11, 6])
def u371 : Ct := (r 5 (-5) [9, 0, 0, 0, 17, 12, 7, 13, 3, 0, 0, 0, 0, 0, 6, 11, 0, 0, 3, 4, 2, 6, 11, 6])
def u372 : Ct := (r 5 (-5) [9, 0, 0, 0, 17, 17, 7, 13, 8, 0, 0, 0, 0, 0, 6, 11, 0, 0, 3, 4, 4, 6, 11, 6])
def u373 : Ct :=
  (b 396 1 (b 12 0 (l 86 0 7) (l 12 0 2) u372 u372) (b 12 0 (r (-5) (-10) [0, 0, 2, 0, 17, 11, 0, 8, 0, 0, 0, 9, 0, 6, 13, 6,
  0, 2, 2, 4, 6, 11, 6, 5]) (l 12 0 2) (r 5 (-5) [9, 0, 0, 0, 17, 17, 7, 13, 9, 0, 0, 0, 0, 0, 6, 11, 0, 13, 3, 4, 5, 6, 11,
  6]) (l 30 0 2)) z z)
def u374 : Ct := (r 5 (-5) [9, 1, 0, 0, 17, 17, 7, 14, 8, 0, 0, 0, 0, 0, 6, 11, 23, 0, 3, 5, 4, 6, 11, 6])
def u375 : Ct := (r 5 (-5) [11, 0, 0, 2, 0, 17, 9, 0, 8, 0, 0, 0, 2, 0, 6, 13, 0, 0, 5, 2, 4, 6, 11, 6])
def u376 : Ct := (b 12 0 (l 86 0 7) (l 12 0 2) u375 u375)
def u377 : Ct := (r (-5) (-10) [1, 0, 2, 17, 0, 11, 14, 2, 0, 0, 0, 9, 0, 6, 13, 23, 0, 2, 5, 2, 6, 11, 6, 5])
def u378 : Ct := (r 5 (-5) [11, 0, 0, 2, 0, 17, 9, 0, 9, 0, 0, 0, 2, 0, 6, 13, 0, 13, 5, 2, 5, 6, 11, 6])
def u379 : Ct := (r 5 (-5) [11, 0, 0, 2, 0, 17, 9, 0, 8, 0, 0, 0, 2, 0, 6, 13, 6, 0, 5, 2, 4, 6, 11, 6])
def u380 : Ct := (r 5 (-5) [11, 0, 0, 2, 17, 0, 9, 13, 2, 0, 0, 0, 2, 0, 6, 13, 0, 0, 5, 4, 2, 6, 11, 6])
def u381 : Ct := (r 5 (-5) [11, 0, 0, 2, 17, 12, 9, 13, 3, 0, 0, 0, 2, 0, 6, 13, 0, 0, 5, 4, 2, 6, 11, 6])
def u382 : Ct := (r 5 (-5) [11, 0, 0, 2, 17, 17, 9, 13, 8, 0, 0, 0, 2, 0, 6, 13, 0, 0, 5, 4, 4, 6, 11, 6])
def u383 : Ct :=
  (b 396 1 (b 12 0 (l 86 0 7) (l 12 0 2) u382 u382) (b 12 0 (r (-5) (-10) [1, 0, 2, 17, 17, 11, 14, 8, 0, 0, 0, 9, 0, 6, 13,
  23, 0, 2, 5, 4, 6, 11, 6, 5]) (l 12 0 2) (r 5 (-5) [11, 0, 0, 2, 17, 17, 9, 13, 9, 0, 0, 0, 2, 0, 6, 13, 0, 13, 5, 4, 5, 6,
  11, 6]) (l 30 0 2)) z z)
def u384 : Ct := (r 5 (-5) [11, 1, 0, 2, 17, 17, 9, 14, 8, 0, 0, 0, 2, 0, 6, 13, 23, 0, 5, 5, 4, 6, 11, 6])
def v385 : Tl :=
  (d 234 0 (d 240 0 (p (b 6 0 (l 42 0 5) (l 6 0 2) (b 246 0 (b 12 0 (l 84 0 5) (l 12 0 2) (r 5 (-5) [9, 0, 0, 0, 0, 0, 7, 0,
  2, 0, 0, 0, 0, 0, 6, 11, 6, 0, 3, 2, 2, 6, 11, 6]) (b 12 1 (r 5 (-5) [9, 0, 0, 0, 0, 12, 7, 0, 3, 0, 0, 0, 0, 0, 6, 11, 6,
  0, 3, 2, 2, 6, 11, 6]) (l 30 0 2) z z)) (b 360 1 (b 396 1 u366 (b 12 0 u367 (l 12 0 2) u368 (l 30 0 2)) z z) (b 396 1 (b 12
  0 (l 86 0 7) (l 12 0 2) u369 u369) (b 12 0 u367 (l 12 0 2) (r 5 (-5) [9, 0, 0, 0, 0, 17, 7, 0, 9, 0, 0, 0, 0, 0, 6, 11, 6,
  13, 3, 2, 5, 6, 11, 6]) (l 30 0 2)) z z) z z) (l 285 0 6) z) (b 6 1 (b 246 0 (b 12 0 (l 84 0 5) (l 12 0 2) (r 5 (-5) [9, 0,
  0, 0, 0, 0, 7, 0, 2, 0, 0, 0, 0, 0, 6, 11, 0, 0, 3, 2, 2, 6, 11, 6]) (b 12 1 (r 5 (-5) [9, 0, 0, 0, 0, 12, 7, 0, 3, 0, 0, 0,
  0, 0, 6, 11, 0, 0, 3, 2, 2, 6, 11, 6]) (l 30 0 2) z z)) (b 396 1 u366 (b 12 0 (r (-5) (-10) [0, 0, 2, 0, 12, 11, 0, 3, 0, 0,
  0, 9, 0, 6, 13, 6, 0, 2, 2, 2, 6, 11, 6, 5]) (l 12 0 2) u368 (l 30 0 2)) z z) (l 285 0 6) z) (l 24 0 2) z z))) (d 246 0 (d
  12 0 (p (l 84 0 5)) (p (l 12 0 2)) (d 360 1 (p (b 6 0 (l 43 0 7) (l 6 0 2) u370 u370)) (d 6 0 v161 (p (l 6 0 2)) (p (r 5
  (-5) [9, 1, 0, 0, 17, 0, 7, 14, 2, 0, 0, 0, 0, 0, 6, 11, 23, 0, 3, 5, 2, 6, 11, 6])) (p (l 24 0 2))) (p z) (p z)) (d 12 1 (d
  360 1 (p (b 6 0 (l 43 0 7) (l 6 0 2) u371 u371)) (d 6 0 v171 (p (l 6 0 2)) (p (r 5 (-5) [9, 1, 0, 0, 17, 12, 7, 14, 3, 0, 0,
  0, 0, 0, 6, 11, 23, 0, 3, 5, 2, 6, 11, 6])) (p (l 24 0 2))) (p z) (p z)) (p (l 30 0 2)) (p z) (p z))) (d 360 1 (p (b 6 0 (l
  43 0 7) (l 6 0 2) u373 u373)) (d 6 0 v335 (p (l 6 0 2)) (p (b 396 1 (b 12 0 (l 86 0 7) (l 12 0 2) u374 u374) (b 12 0 (r (-5)
  (-10) [0, 0, 2, 0, 17, 11, 0, 9, 0, 0, 0, 9, 0, 6, 13, 6, 13, 2, 2, 5, 6, 11, 6, 5]) (l 12 0 2) (r 5 (-5) [9, 1, 0, 0, 17,
  17, 7, 14, 9, 0, 0, 0, 0, 0, 6, 11, 23, 13, 3, 5, 5, 6, 11, 6]) (l 30 0 2)) z z)) (p (l 24 0 2))) (p z) (p z)) (p (l 285 0
  6)) (p z)) (p (l 242 0 6)) (p z)) (d 240 0 (p (b 6 0 (l 42 0 5) (l 6 0 2) (b 246 0 (b 12 0 (l 84 0 5) (l 12 0 2) (r 5 (-5)
  [11, 0, 0, 2, 0, 0, 9, 0, 2, 0, 0, 0, 2, 0, 6, 13, 6, 0, 5, 2, 2, 6, 11, 6]) (b 12 1 (r 5 (-5) [11, 0, 0, 2, 0, 12, 9, 0, 3,
  0, 0, 0, 2, 0, 6, 13, 6, 0, 5, 2, 2, 6, 11, 6]) (l 30 0 2) z z)) (b 360 1 (b 396 1 u376 (b 12 0 u377 (l 12 0 2) u378 (l 30 0
  2)) z z) (b 396 1 (b 12 0 (l 86 0 7) (l 12 0 2) u379 u379) (b 12 0 u377 (l 12 0 2) (r 5 (-5) [11, 0, 0, 2, 0, 17, 9, 0, 9,
  0, 0, 0, 2, 0, 6, 13, 6, 13, 5, 2, 5, 6, 11, 6]) (l 30 0 2)) z z) z z) (l 285 0 6) z) (b 6 1 (b 246 0 (b 12 0 (l 84 0 5) (l
  12 0 2) (r 5 (-5) [11, 0, 0, 2, 0, 0, 9, 0, 2, 0, 0, 0, 2, 0, 6, 13, 0, 0, 5, 2, 2, 6, 11, 6]) (b 12 1 (r 5 (-5) [11, 0, 0,
  2, 0, 12, 9, 0, 3, 0, 0, 0, 2, 0, 6, 13, 0, 0, 5, 2, 2, 6, 11, 6]) (l 30 0 2) z z)) (b 396 1 u376 (b 12 0 (r (-5) (-10) [1,
  0, 2, 17, 12, 11, 14, 3, 0, 0, 0, 9, 0, 6, 13, 23, 0, 2, 5, 2, 6, 11, 6, 5]) (l 12 0 2) u378 (l 30 0 2)) z z) (l 285 0 6) z)
  (l 24 0 2) z z))) (d 246 0 (d 12 0 (p (l 84 0 5)) (p (l 12 0 2)) (d 360 1 (p (b 6 0 (l 43 0 7) (l 6 0 2) u380 u380)) (d 6 0
  v161 (p (l 6 0 2)) (p (r 5 (-5) [11, 1, 0, 2, 17, 0, 9, 14, 2, 0, 0, 0, 2, 0, 6, 13, 23, 0, 5, 5, 2, 6, 11, 6])) (p (l 24 0
  2))) (p z) (p z)) (d 12 1 (d 360 1 (p (b 6 0 (l 43 0 7) (l 6 0 2) u381 u381)) (d 6 0 v171 (p (l 6 0 2)) (p (r 5 (-5) [11, 1,
  0, 2, 17, 12, 9, 14, 3, 0, 0, 0, 2, 0, 6, 13, 23, 0, 5, 5, 2, 6, 11, 6])) (p (l 24 0 2))) (p z) (p z)) (p (l 30 0 2)) (p z)
  (p z))) (d 360 1 (p (b 6 0 (l 43 0 7) (l 6 0 2) u383 u383)) (d 6 0 (d 396 1 v186 (d 12 0 (p (r (-10) (-5) [0, 2, 17, 17, 11,
  1, 9, 0, 0, 0, 9, 14, 6, 13, 23, 13, 2, 0, 5, 6, 11, 6, 5, 5])) (p (l 12 0 2)) v161 (p (l 30 0 2))) (p z) (p z)) (p (l 6 0
  2)) (p (b 396 1 (b 12 0 (l 86 0 7) (l 12 0 2) u384 u384) (b 12 0 (r (-5) (-10) [1, 0, 2, 17, 17, 11, 14, 9, 0, 0, 0, 9, 0,
  6, 13, 23, 13, 2, 5, 5, 6, 11, 6, 5]) (l 12 0 2) (r 5 (-5) [11, 1, 0, 2, 17, 17, 9, 14, 9, 0, 0, 0, 2, 0, 6, 13, 23, 13, 5,
  5, 5, 6, 11, 6]) (l 30 0 2)) z z)) (p (l 24 0 2))) (p z) (p z)) (p (l 285 0 6)) (p z)) (p (l 242 0 6)) (p z)) (p (l 415 0
  6)) (p z))
def v386 : Tl :=
  (d 0 0 (d 18 1 (d 19 1 (d 20 1 (d 0 1 (d 234 0 (p (l 0 0 5)) (d 22 1 (d 23 1 (d 222 0 (p (b 240 0 (l 222 0 2) (b 360 1 (l
  223 0 4) (b 6 0 (b 228 0 (b 246 0 (l 228 0 2) (b 396 1 (l 230 0 4) (b 12 0 u276 (l 12 0 2) (l 210 0 5) (l 30 0 2)) z z) (l
  285 0 6) z) (b 246 0 (b 12 0 (l 84 0 5) (l 12 0 2) u165 (b 12 1 u175 (l 30 0 2) z z)) (b 396 1 u226 (b 12 0 (r (-5) 5 [2, 0,
  17, 11, 0, 0, 0, 0, 0, 9, 0, 9, 13, 6, 13, 2, 0, 6, 6, 11, 6, 5, 2, 5]) (l 12 0 2) u228 (l 30 0 2)) z z) (l 285 0 6) z) (l
  372 0 6) z) (l 6 0 2) (l 168 0 5) (l 24 0 2)) z z) (l 242 0 6) z)) v361 (p (l 335 0 6)) (p z)) (p (g 23 1)) (p z) (p z)) (p
  (g 22 1)) (p z) (p z)) (p (l 415 0 6)) (p z)) (p (g 0 1)) (p z) (p z)) (p (g 20 1)) (p z) (p z)) (p (g 19 1)) (p z) (p z))
  (p (g 18 1)) (p z) (p z)) (p (l 0 0 2)) (d 0 1 (d 1 1 (d 2 1 (d 3 1 (d 4 1 (d 5 1 (d 222 0 (d 240 0 (p (l 222 0 2)) (d 360 1
  (p (l 223 0 4)) (d 6 0 (d 228 0 (p (b 246 0 (l 228 0 2) (b 396 1 (l 230 0 4) (b 12 0 (r (-10) (-5) [0, 0, 0, 17, 9, 0, 9, 0,
  0, 0, 7, 2, 6, 11, 6, 13, 0, 0, 5, 6, 11, 6, 3, 2]) (l 12 0 2) (l 210 0 5) (l 30 0 2)) z z) (l 285 0 6) z)) (d 234 0 (d 246
  0 v362 v327 (p (l 285 0 6)) (p z)) (d 246 0 v362 (d 396 1 v186 (d 12 0 (p (r (-10) (-5) [0, 0, 17, 17, 9, 1, 9, 0, 0, 0, 7,
  14, 6, 11, 23, 13, 0, 0, 5, 6, 11, 6, 3, 5])) (p (l 12 0 2)) v161 (p (l 30 0 2))) (p z) (p z)) (p (l 285 0 6)) (p z)) (p (l
  415 0 6)) (p z)) (p (l 372 0 6)) (p z)) (p (l 6 0 2)) (p (l 168 0 5)) (p (l 24 0 2))) (p z) (p z)) (p (l 242 0 6)) (p z)) (d
  228 0 (p (b 246 0 (l 228 0 2) (b 396 1 (l 230 0 4) (b 12 0 (b 234 0 (b 240 0 (b 6 0 (l 42 0 5) (l 6 0 2) (r (-5) (-10) [0,
  0, 0, 0, 0, 9, 0, 2, 0, 0, 0, 7, 0, 6, 11, 6, 0, 0, 2, 2, 6, 11, 6, 3]) (b 6 1 (r (-5) (-10) [0, 0, 0, 0, 12, 9, 0, 3, 0, 0,
  0, 7, 0, 6, 11, 6, 0, 0, 2, 2, 6, 11, 6, 3]) (l 24 0 2) z z)) (b 360 1 (b 6 0 (l 43 0 7) (l 6 0 2) u363 u363) (b 6 0 u330 (l
  6 0 2) (r (-5) (-10) [0, 0, 0, 0, 17, 9, 0, 9, 0, 0, 0, 7, 0, 6, 11, 6, 13, 0, 2, 5, 6, 11, 6, 3]) (l 24 0 2)) z z) (l 242 0
  6) z) (b 240 0 (b 6 0 (l 42 0 5) (l 6 0 2) (r (-5) (-10) [1, 0, 0, 17, 0, 9, 14, 2, 0, 0, 0, 7, 0, 6, 11, 23, 0, 0, 5, 2, 6,
  11, 6, 3]) (b 6 1 (r (-5) (-10) [1, 0, 0, 17, 12, 9, 14, 3, 0, 0, 0, 7, 0, 6, 11, 23, 0, 0, 5, 2, 6, 11, 6, 3]) (l 24 0 2) z
  z)) (b 360 1 (b 6 0 (l 43 0 7) (l 6 0 2) u364 u364) (b 6 0 (r (-10) (-5) [0, 2, 0, 17, 11, 0, 9, 0, 0, 0, 9, 0, 6, 13, 6,
  13, 2, 0, 5, 6, 11, 6, 5, 2]) (l 6 0 2) (r (-5) (-10) [1, 0, 0, 17, 17, 9, 14, 9, 0, 0, 0, 7, 0, 6, 11, 23, 13, 0, 5, 5, 6,
  11, 6, 3]) (l 24 0 2)) z z) (l 242 0 6) z) (l 415 0 6) z) (l 12 0 2) (l 210 0 5) (l 30 0 2)) z z) (l 285 0 6) z)) v385 (p (l
  372 0 6)) (p z)) (p (l 335 0 6)) (p z)) (p (g 5 1)) (p z) (p z)) (p (g 4 1)) (p z) (p z)) (p (g 3 1)) (p z) (p z)) (p (g 2
  1)) (p z) (p z)) (p (g 1 1)) (p z) (p z)) (p (g 0 1)) (p z) (p z)) (p (l 18 0 2)))

/-- The case tree for the movers 121 of the shapes `A`, `C`, `B`. -/
def t121 : Tl :=
  (d 216 0 (d 234 0 (p (l 216 0 2)) v115 v116 (p z)) (d 216 1 (d 216 2 (d 234 0 (p (l 216 0 4)) (d 234 2 (d 324 1 (p (l 216 0
  6)) v160 (p z) (p z)) (p (g 234 2)) (p z) (p z)) v116 (p z)) (p (g 216 2)) (p z) (p z)) (d 252 1 (d 252 2 v239 (p (g 252 2))
  (p z) (p z)) (d 288 1 (d 288 2 (d 246 0 (p (b 228 0 (l 228 0 2) (b 300 2 (l 251 0 4) (g 300 2) z z) u181 z)) (d 318 2 (d 240
  0 (d 222 0 (p (l 222 0 2)) (d 294 2 (d 6 0 (p (l 42 0 5)) (p (l 6 0 2)) (d 6 1 (d 7 1 (d 11 1 (d 228 0 (d 396 1 (p (l 230 0
  4)) (d 12 0 (d 234 0 v240 (d 324 1 v242 (d 0 0 v25 (p (l 0 0 2)) v243 (p (l 18 0 2))) (p z) (p z)) (p (l 415 0 6)) (p z)) (d
  234 0 v240 (d 324 1 v242 (d 0 0 v33 (p (l 0 0 2)) v243 (p (l 18 0 2))) (p z) (p z)) (p (l 415 0 6)) (p z)) (p (l 210 0 5))
  (p (l 30 0 2))) (p z) (p z)) (d 396 1 (p (l 302 0 6)) (d 12 0 (d 234 0 v244 (d 324 1 v246 (d 0 0 v25 (p (l 0 0 2)) v247 (p
  (l 18 0 2))) (p z) (p z)) (p (l 415 0 6)) (p z)) (d 234 0 v244 (d 324 1 v246 (d 0 0 v33 (p (l 0 0 2)) v247 (p (l 18 0 2)))
  (p z) (p z)) (p (l 415 0 6)) (p z)) (p (l 215 0 7)) (p (l 30 0 2))) (p z) (p z)) (p (l 372 0 6)) (p z)) (p (g 11 1)) (p z)
  (p z)) (p (g 7 1)) (p z) (p z)) (p (g 6 1)) (p z) (p z)) (d 6 1 (d 6 2 (d 7 2 (d 11 2 (d 228 0 (d 396 1 (p (l 230 0 4)) (d
  12 0 (d 234 0 v248 (d 324 1 v250 (d 0 0 v26 (p (l 0 0 2)) v251 (p (l 18 0 2))) (p z) (p z)) (p (l 415 0 6)) (p z)) (d 234 0
  v248 (d 324 1 v250 (d 0 0 v34 (p (l 0 0 2)) v251 (p (l 18 0 2))) (p z) (p z)) (p (l 415 0 6)) (p z)) (p (l 210 0 5)) (p (l
  30 0 2))) (p z) (p z)) (d 396 1 (p (l 302 0 6)) (d 12 0 (d 234 0 v252 (d 324 1 v254 (d 0 0 v26 (p (l 0 0 2)) v255 (p (l 18 0
  2))) (p z) (p z)) (p (l 415 0 6)) (p z)) (d 234 0 v252 (d 324 1 v254 (d 0 0 v34 (p (l 0 0 2)) v255 (p (l 18 0 2))) (p z) (p
  z)) (p (l 415 0 6)) (p z)) (p (l 215 0 7)) (p (l 30 0 2))) (p z) (p z)) (p (l 372 0 6)) (p z)) (p (g 11 2)) (p z) (p z)) (p
  (g 7 2)) (p z) (p z)) (p (g 6 2)) (p z) (p z)) (p (l 24 0 2)) (p z) (p z))) (p (g 294 2)) (p z) (p z)) (p u182) (p z)) (d
  312 2 v292 (p (g 312 2)) (p z) (p z)) (p (l 242 0 6)) (p z)) (p (g 318 2)) (p z) (p z)) (p (l 285 0 6)) (p z)) (p (g 288 2))
  (p z) (p z)) (d 324 1 (d 324 2 v349 (p (g 324 2)) (p z) (p z)) v386 (p z) (p z)) (p z) (p z)) (p z) (p z)) (p z) (p z)) (p
  (b 288 1 (l 292 0 6) (g 288 1) z z)) (p z))

def u387 : Ct := (b 235 1 (l 415 0 6) (g 235 1) z z)
def v388 : Tl := (p (b 240 0 (l 222 0 2) (l 242 0 6) (l 244 0 4) z))
def v389 : Tl := (h 0 .A 1 5 .A 3 5 .A 5 5)
def v390 : Tl := (h 0 .A 1 5 .A 3 4 .A 5 5)
def v391 : Tl := (h 0 .A 1 4 .A 3 5 .A 5 5)
def v392 : Tl := (h 0 .A 1 4 .A 3 4 .A 5 5)
def u393 : Ct := (r 10 5 [0, 0, 0, 3, 13, 6, 12, 17, 0, 0, 0, 8, 0, 0, 0, 6, 0, 0, 6, 2, 4, 2, 6, 11])
def v394 : Tl := (d 6 0 v389 v391 (p (l 6 0 2)) (p (l 43 0 7)))
def v395 : Tl := (p (r 10 5 [0, 0, 0, 3, 14, 6, 12, 17, 0, 0, 1, 8, 0, 23, 0, 6, 0, 0, 6, 2, 5, 2, 6, 11]))
def u396 : Ct := (r 10 5 [0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 8, 0, 0, 0, 6, 0, 0, 6, 2, 2, 2, 6, 11])
def u397 : Ct := (r 10 5 [0, 0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 8, 0, 6, 0, 6, 0, 0, 6, 2, 2, 2, 6, 11])
def u398 : Ct := (r 10 5 [0, 0, 0, 2, 13, 6, 0, 17, 0, 0, 0, 8, 0, 0, 0, 6, 0, 0, 6, 2, 4, 2, 6, 11])
def u399 : Ct := (b 224 1 (l 302 0 6) (b 6 0 (l 24 0 2) (l 172 0 7) u398 u398) z z)
def v400 : Tl := (d 6 0 v390 v392 (p (l 6 0 2)) (p (l 43 0 7)))
def v401 : Tl := (p (r 10 5 [0, 0, 0, 2, 14, 6, 0, 17, 0, 0, 1, 8, 0, 23, 0, 6, 0, 0, 6, 2, 5, 2, 6, 11]))
def v402 : Tl := (d 224 1 v400 (d 6 0 (p (l 24 0 2)) v392 (p (l 6 0 2)) v401) (p z) (p z))
def v403 : Tl :=
  (p (b 224 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (b 6 1 (r 10 5 [0, 0, 0, 8, 0, 6, 17, 0, 0, 0, 0, 8, 0, 0, 0, 6, 0, 0,
  6, 4, 2, 2, 6, 11]) (l 6 0 2) z z) (r 10 5 [0, 0, 0, 8, 0, 6, 17, 0, 0, 0, 0, 8, 0, 6, 0, 6, 0, 0, 6, 4, 2, 2, 6, 11])) z
  z))
def u404 : Ct := (r 10 5 [0, 0, 0, 8, 13, 6, 17, 17, 0, 0, 0, 8, 0, 0, 0, 6, 0, 0, 6, 4, 4, 2, 6, 11])
def v405 : Tl := (p (b 224 1 (l 302 0 6) (b 6 0 (l 24 0 2) (l 172 0 7) u404 u404) z z))
def v406 : Tl := (p (r 10 5 [0, 0, 0, 8, 14, 6, 17, 17, 0, 0, 1, 8, 0, 23, 0, 6, 0, 0, 6, 4, 5, 2, 6, 11]))
def v407 : Tl := (h 0 .A 1 5 .A 3 5 .A 5 4)
def v408 : Tl := (h 0 .A 1 5 .A 3 4 .A 5 4)
def v409 : Tl := (h 0 .A 1 4 .A 3 5 .A 5 4)
def u410 : Ct := (r 10 5 [0, 0, 0, 3, 13, 7, 12, 17, 0, 0, 0, 9, 0, 0, 11, 6, 0, 0, 6, 2, 4, 3, 6, 11])
def v411 : Tl := (d 6 0 v407 v409 (p (l 6 0 2)) (p (l 43 0 7)))
def u412 : Ct := (r 10 5 [0, 0, 0, 2, 0, 7, 0, 0, 0, 0, 0, 9, 0, 0, 11, 6, 0, 0, 6, 2, 2, 3, 6, 11])
def u413 : Ct := (r 10 5 [0, 0, 0, 2, 0, 7, 0, 0, 0, 0, 0, 9, 0, 6, 11, 6, 0, 0, 6, 2, 2, 3, 6, 11])
def u414 : Ct := (r 10 5 [0, 0, 0, 2, 13, 7, 0, 17, 0, 0, 0, 9, 0, 0, 11, 6, 0, 0, 6, 2, 4, 3, 6, 11])
def u415 : Ct := (b 224 1 (l 302 0 6) (b 6 0 (l 24 0 2) (l 172 0 7) u414 u414) z z)
def v416 : Tl := (d 6 0 v408 v12 (p (l 6 0 2)) (p (l 43 0 7)))
def v417 : Tl := (d 224 1 v416 (d 6 0 (p (l 24 0 2)) v12 (p (l 6 0 2)) v401) (p z) (p z))
def v418 : Tl :=
  (d 224 1 v416 (d 6 0 (p (l 24 0 2)) v12 (p (l 6 0 2)) (p (r 10 5 [0, 0, 0, 2, 14, 7, 0, 17, 0, 0, 1, 9, 0, 23, 11, 6, 0, 0,
  6, 2, 5, 3, 6, 11]))) (p z) (p z))
def v419 : Tl :=
  (p (b 224 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (b 6 1 (r 10 5 [0, 0, 0, 8, 0, 7, 17, 0, 0, 0, 0, 9, 0, 0, 11, 6, 0,
  0, 6, 4, 2, 3, 6, 11]) (l 6 0 2) z z) (r 10 5 [0, 0, 0, 8, 0, 7, 17, 0, 0, 0, 0, 9, 0, 6, 11, 6, 0, 0, 6, 4, 2, 3, 6, 11]))
  z z))
def u420 : Ct := (r 10 5 [0, 0, 0, 8, 13, 7, 17, 17, 0, 0, 0, 9, 0, 0, 11, 6, 0, 0, 6, 4, 4, 3, 6, 11])
def v421 : Tl := (p (b 224 1 (l 302 0 6) (b 6 0 (l 24 0 2) (l 172 0 7) u420 u420) z z))
def v422 : Tl := (p (r 10 5 [0, 0, 0, 8, 14, 7, 17, 17, 0, 0, 1, 9, 0, 23, 11, 6, 0, 0, 6, 4, 5, 3, 6, 11]))
def v423 : Tl :=
  (d 12 0 (p (l 30 0 2)) (p (l 210 0 5)) (d 12 1 (d 30 2 (d 31 2 (d 12 2 (d 34 2 (d 35 2 (d 222 0 v388 (p (l 335 0 6)) (d 228
  0 (d 246 0 (p (l 228 0 2)) (p (l 285 0 6)) (d 227 1 (p (l 251 0 4)) (d 6 0 (d 6 1 (d 240 0 (d 223 1 (p (l 223 0 4)) (d 0 0
  (p (l 18 0 2)) (p (l 126 0 5)) v389 v390) (p z) (p z)) (p (l 242 0 6)) (d 223 1 (p (l 259 0 6)) (d 0 0 (p (l 18 0 2)) (p (l
  129 0 7)) v389 v390) (p z) (p z)) (p z)) (p (l 24 0 2)) (p z) (p z)) (d 240 0 (d 223 1 (p (l 223 0 4)) (d 0 0 (p (l 18 0 2))
  (p (l 126 0 5)) v391 v392) (p z) (p z)) (p (l 242 0 6)) (d 223 1 (p (l 259 0 6)) (d 0 0 (p (l 18 0 2)) (p (l 129 0 7)) v391
  v392) (p z) (p z)) (p z)) (p (l 6 0 2)) (p (l 42 0 5))) (p z) (p z)) (p z)) (p (l 372 0 6)) (d 240 0 (d 223 1 (p (l 223 0
  4)) (d 0 0 (p (l 18 0 2)) (p (l 126 0 5)) (d 246 0 (p (b 224 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (b 6 1 (r 10 5 [0,
  0, 0, 3, 0, 6, 12, 0, 0, 0, 0, 8, 0, 0, 0, 6, 0, 0, 6, 2, 2, 2, 6, 11]) (l 6 0 2) z z) (r 10 5 [0, 0, 0, 3, 0, 6, 12, 0, 0,
  0, 0, 8, 0, 6, 0, 6, 0, 0, 6, 2, 2, 2, 6, 11])) z z)) (p (l 285 0 6)) (d 227 1 (p (b 224 1 (l 302 0 6) (b 6 0 (l 24 0 2) (l
  172 0 7) u393 u393) z z)) (d 224 1 v394 (d 6 0 (p (l 24 0 2)) v391 (p (l 6 0 2)) v395) (p z) (p z)) (p z) (p z)) (p z)) (d
  246 0 (p (b 224 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (b 6 1 u396 (l 6 0 2) z z) u397) z z)) (p (l 285 0 6)) (d 227 1
  (p u399) v402 (p z) (p z)) (p z))) (p z) (p z)) (p (l 242 0 6)) (d 223 1 (p (l 259 0 6)) (d 0 0 (p (l 18 0 2)) (p (l 129 0
  7)) (d 246 0 v403 (p (l 285 0 6)) (d 227 1 v405 (d 224 1 v394 (d 6 0 (p (l 24 0 2)) v391 (p (l 6 0 2)) v406) (p z) (p z)) (p
  z) (p z)) (p z)) (d 246 0 v403 (p (l 285 0 6)) (d 227 1 v405 (d 224 1 v400 (d 6 0 (p (l 24 0 2)) v392 (p (l 6 0 2)) v406) (p
  z) (p z)) (p z) (p z)) (p z))) (p z) (p z)) (p z)) (p z)) (p z)) (p (g 35 2)) (p z) (p z)) (p (g 34 2)) (p z) (p z)) (p (g
  12 2)) (p z) (p z)) (p (g 31 2)) (p z) (p z)) (p (g 30 2)) (p z) (p z)) (p (l 12 0 2)) (p z) (p z)) (d 30 1 (d 31 1 (d 12 1
  (d 34 1 (d 35 1 (d 222 0 v388 (p (l 335 0 6)) (d 228 0 (d 246 0 (p (l 228 0 2)) (p (l 285 0 6)) (d 227 1 (p (l 251 0 4)) (d
  6 0 (d 6 1 (d 240 0 (d 223 1 (p (l 223 0 4)) (d 0 0 (p (l 18 0 2)) (p (l 126 0 5)) v407 v408) (p z) (p z)) (p (l 242 0 6))
  (d 223 1 (p (l 259 0 6)) (d 0 0 (p (l 18 0 2)) (p (l 129 0 7)) v407 v408) (p z) (p z)) (p z)) (p (l 24 0 2)) (p z) (p z)) (d
  240 0 (d 223 1 (p (l 223 0 4)) (d 0 0 (p (l 18 0 2)) (p (l 126 0 5)) v409 v12) (p z) (p z)) (p (l 242 0 6)) (d 223 1 (p (l
  259 0 6)) (d 0 0 (p (l 18 0 2)) (p (l 129 0 7)) v409 v12) (p z) (p z)) (p z)) (p (l 6 0 2)) (p (l 42 0 5))) (p z) (p z)) (p
  z)) (p (l 372 0 6)) (d 240 0 (d 223 1 (p (l 223 0 4)) (d 0 0 (p (l 18 0 2)) (p (l 126 0 5)) (d 246 0 (p (b 224 1 (l 230 0 4)
  (b 6 0 (l 24 0 2) (l 168 0 5) (b 6 1 (r 10 5 [0, 0, 0, 3, 0, 7, 12, 0, 0, 0, 0, 9, 0, 0, 11, 6, 0, 0, 6, 2, 2, 3, 6, 11]) (l
  6 0 2) z z) (r 10 5 [0, 0, 0, 3, 0, 7, 12, 0, 0, 0, 0, 9, 0, 6, 11, 6, 0, 0, 6, 2, 2, 3, 6, 11])) z z)) (p (l 285 0 6)) (d
  227 1 (p (b 224 1 (l 302 0 6) (b 6 0 (l 24 0 2) (l 172 0 7) u410 u410) z z)) (d 222 1 (d 224 1 v411 (d 6 0 (p (l 24 0 2))
  v409 (p (l 6 0 2)) v395) (p z) (p z)) (d 224 1 v411 (d 6 0 (p (l 24 0 2)) v409 (p (l 6 0 2)) (p (r 10 5 [0, 0, 0, 3, 14, 7,
  12, 17, 0, 0, 1, 9, 0, 23, 11, 6, 0, 0, 6, 2, 5, 3, 6, 11]))) (p z) (p z)) (p z) (p z)) (p z) (p z)) (p z)) (d 246 0 (p (b
  224 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (b 6 1 u412 (l 6 0 2) z z) u413) z z)) (p (l 285 0 6)) (d 227 1 (p u415) (d
  222 1 v417 v418 (p z) (p z)) (p z) (p z)) (p z))) (p z) (p z)) (p (l 242 0 6)) (d 223 1 (p (l 259 0 6)) (d 0 0 (p (l 18 0
  2)) (p (l 129 0 7)) (d 246 0 v419 (p (l 285 0 6)) (d 227 1 v421 (d 222 1 (d 224 1 v411 (d 6 0 (p (l 24 0 2)) v409 (p (l 6 0
  2)) v406) (p z) (p z)) (d 224 1 v411 (d 6 0 (p (l 24 0 2)) v409 (p (l 6 0 2)) v422) (p z) (p z)) (p z) (p z)) (p z) (p z))
  (p z)) (d 246 0 v419 (p (l 285 0 6)) (d 227 1 v421 (d 222 1 (d 224 1 v416 (d 6 0 (p (l 24 0 2)) v12 (p (l 6 0 2)) v406) (p
  z) (p z)) (d 224 1 v416 (d 6 0 (p (l 24 0 2)) v12 (p (l 6 0 2)) v422) (p z) (p z)) (p z) (p z)) (p z) (p z)) (p z))) (p z)
  (p z)) (p z)) (p z)) (p z)) (p (g 35 1)) (p z) (p z)) (p (g 34 1)) (p z) (p z)) (p (g 12 1)) (p z) (p z)) (p (g 31 1)) (p z)
  (p z)) (p (g 30 1)) (p z) (p z)))
def u424 : Ct := (b 246 0 (l 228 0 2) (l 285 0 6) (l 251 0 4) z)
def u425 : Ct := (r 5 10 [6, 0, 0, 0, 2, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 11, 6, 2, 2, 2, 6])
def u426 : Ct := (r 5 10 [6, 0, 0, 0, 8, 0, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 11, 6, 4, 2, 2, 6])
def u427 : Ct := (r 5 10 [7, 0, 0, 0, 2, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 11, 6, 0, 11, 6, 2, 2, 3, 6])
def u428 : Ct := (r 5 10 [7, 0, 0, 0, 8, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 11, 6, 0, 11, 6, 4, 2, 3, 6])
def u429 : Ct := (r 5 10 [8, 0, 0, 0, 3, 0, 10, 12, 0, 2, 0, 0, 1, 0, 0, 0, 6, 0, 11, 6, 2, 2, 4, 6])
def u430 : Ct := (r 10 5 [0, 0, 0, 9, 0, 6, 17, 0, 0, 0, 0, 8, 13, 0, 0, 6, 0, 0, 6, 5, 2, 2, 6, 11])
def u431 : Ct :=
  (b 223 1 (b 0 0 u429 u429 (l 0 0 2) (l 0 0 7)) (b 0 0 (l 18 0 2) (r 5 10 [9, 0, 0, 0, 3, 0, 11, 12, 0, 2, 0, 0, 2, 0, 0, 13,
  6, 0, 11, 6, 2, 2, 5, 6]) (l 0 0 2) u430) z z)
def u432 : Ct := (r 5 10 [8, 0, 0, 0, 2, 0, 10, 0, 0, 2, 0, 0, 1, 0, 0, 0, 6, 0, 11, 6, 2, 2, 4, 6])
def u433 : Ct := (b 0 0 u432 u432 (l 0 0 2) (l 0 0 7))
def u434 : Ct := (r 5 10 [9, 0, 0, 0, 2, 0, 11, 0, 0, 2, 0, 0, 2, 0, 0, 13, 6, 0, 11, 6, 2, 2, 5, 6])
def u435 : Ct := (b 223 1 u433 (b 0 0 (l 18 0 2) u434 (l 0 0 2) u430) z z)
def u436 : Ct := (r 5 10 [8, 0, 0, 0, 8, 0, 10, 17, 0, 2, 0, 0, 1, 0, 0, 0, 6, 0, 11, 6, 4, 2, 4, 6])
def u437 : Ct :=
  (b 223 1 (b 0 0 u436 u436 (l 0 0 2) (l 0 0 7)) (b 0 0 (l 18 0 2) (r 5 10 [9, 0, 0, 0, 8, 0, 11, 17, 0, 2, 0, 0, 2, 0, 0, 13,
  6, 0, 11, 6, 4, 2, 5, 6]) (l 0 0 2) (r 10 5 [0, 0, 0, 9, 13, 6, 17, 17, 0, 0, 0, 8, 13, 0, 0, 6, 0, 0, 6, 5, 4, 2, 6, 11]))
  z z)
def u438 : Ct := (r 5 10 [6, 0, 0, 0, 2, 0, 8, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6, 0, 11, 6, 2, 2, 2, 6])
def u439 : Ct := (r 5 10 [6, 0, 0, 0, 8, 0, 8, 17, 0, 0, 0, 0, 0, 0, 6, 0, 6, 0, 11, 6, 4, 2, 2, 6])
def u440 : Ct := (r 5 10 [7, 0, 0, 0, 2, 0, 9, 0, 0, 0, 0, 0, 0, 0, 6, 11, 6, 0, 11, 6, 2, 2, 3, 6])
def u441 : Ct := (r 5 10 [7, 0, 0, 0, 8, 0, 9, 17, 0, 0, 0, 0, 0, 0, 6, 11, 6, 0, 11, 6, 4, 2, 3, 6])
def u442 : Ct := (r 5 10 [8, 0, 0, 0, 3, 0, 10, 12, 0, 2, 0, 0, 1, 0, 6, 0, 6, 0, 11, 6, 2, 2, 4, 6])
def u443 : Ct := (r 10 5 [0, 0, 0, 9, 0, 7, 17, 0, 0, 0, 0, 9, 13, 0, 11, 6, 0, 0, 6, 5, 2, 3, 6, 11])
def u444 : Ct := (r 5 10 [8, 0, 0, 0, 2, 0, 10, 0, 0, 2, 0, 0, 1, 0, 6, 0, 6, 0, 11, 6, 2, 2, 4, 6])
def u445 : Ct := (r 5 10 [9, 0, 0, 0, 2, 0, 11, 0, 0, 2, 0, 0, 2, 0, 6, 13, 6, 0, 11, 6, 2, 2, 5, 6])
def u446 : Ct := (r 5 10 [8, 0, 0, 0, 8, 0, 10, 17, 0, 2, 0, 0, 1, 0, 6, 0, 6, 0, 11, 6, 4, 2, 4, 6])
def u447 : Ct :=
  (b 222 1 u437 (b 223 1 (b 0 0 u446 u446 (l 0 0 2) (l 0 0 7)) (b 0 0 (l 18 0 2) (r 5 10 [9, 0, 0, 0, 8, 0, 11, 17, 0, 2, 0,
  0, 2, 0, 6, 13, 6, 0, 11, 6, 4, 2, 5, 6]) (l 0 0 2) (r 10 5 [0, 0, 0, 9, 13, 7, 17, 17, 0, 0, 0, 9, 13, 0, 11, 6, 0, 0, 6,
  5, 4, 3, 6, 11])) z z) z z)
def u448 : Ct :=
  (b 12 0 (l 30 0 2) (l 210 0 5) (b 12 1 (b 30 2 (b 31 2 (b 12 2 (b 34 2 (b 35 2 (b 222 0 (b 240 0 (l 222 0 2) (l 242 0 6) (b
  0 0 (b 0 1 (b 228 0 u424 (l 372 0 6) (b 246 0 (b 230 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (r 5 10 [6, 0, 0, 0, 3, 0,
  8, 12, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 11, 6, 2, 2, 2, 6]) u425) z z) (l 285 0 6) (b 230 1 (l 302 0 6) (b 6 0 (l 24 0 2) (l
  172 0 7) u426 u426) z z) z) z) (l 18 0 2) z z) (b 228 0 u424 (l 372 0 6) (b 246 0 (b 230 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l
  168 0 5) (r 5 10 [7, 0, 0, 0, 3, 0, 9, 12, 0, 0, 0, 0, 0, 0, 0, 11, 6, 0, 11, 6, 2, 2, 3, 6]) u427) z z) (l 285 0 6) (b 230
  1 (l 302 0 6) (b 6 0 (l 24 0 2) (l 172 0 7) u428 u428) z z) z) z) (l 0 0 2) (l 0 0 5)) z) (l 335 0 6) (b 228 0 u424 (l 372 0
  6) (b 240 0 (b 223 1 (l 223 0 4) (b 0 0 (l 18 0 2) (l 126 0 5) (l 0 0 2) (b 246 0 (b 224 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l
  168 0 5) u396 u396) z z) (l 285 0 6) u399 z)) z z) (l 242 0 6) (b 246 0 (b 224 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5)
  u431 u435) z z) (l 285 0 6) (b 224 1 (l 302 0 6) (b 6 0 (l 24 0 2) (l 172 0 7) u437 u437) z z) z) z) z) z) (g 35 2) z z) (g
  34 2) z z) (g 12 2) z z) (g 31 2) z z) (g 30 2) z z) (l 12 0 2) z z) (b 30 1 (b 31 1 (b 12 1 (b 34 1 (b 35 1 (b 222 0 (b 240
  0 (l 222 0 2) (l 242 0 6) (b 0 0 (b 0 1 (b 228 0 u424 (l 372 0 6) (b 246 0 (b 230 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0
  5) (r 5 10 [6, 0, 0, 0, 3, 0, 8, 12, 0, 0, 0, 0, 0, 0, 6, 0, 6, 0, 11, 6, 2, 2, 2, 6]) u438) z z) (l 285 0 6) (b 230 1 (l
  302 0 6) (b 6 0 (l 24 0 2) (l 172 0 7) u439 u439) z z) z) z) (l 18 0 2) z z) (b 228 0 u424 (l 372 0 6) (b 246 0 (b 230 1 (l
  230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (r 5 10 [7, 0, 0, 0, 3, 0, 9, 12, 0, 0, 0, 0, 0, 0, 6, 11, 6, 0, 11, 6, 2, 2, 3, 6])
  u440) z z) (l 285 0 6) (b 230 1 (l 302 0 6) (b 6 0 (l 24 0 2) (l 172 0 7) u441 u441) z z) z) z) (l 0 0 2) (l 0 0 5)) z) (l
  335 0 6) (b 228 0 u424 (l 372 0 6) (b 240 0 (b 223 1 (l 223 0 4) (b 0 0 (l 18 0 2) (l 126 0 5) (l 0 0 2) (b 246 0 (b 224 1
  (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) u412 u412) z z) (l 285 0 6) u415 z)) z z) (l 242 0 6) (b 246 0 (b 224 1 (l 230 0
  4) (b 6 0 (l 24 0 2) (l 168 0 5) (b 222 1 u431 (b 223 1 (b 0 0 u442 u442 (l 0 0 2) (l 0 0 7)) (b 0 0 (l 18 0 2) (r 5 10 [9,
  0, 0, 0, 3, 0, 11, 12, 0, 2, 0, 0, 2, 0, 6, 13, 6, 0, 11, 6, 2, 2, 5, 6]) (l 0 0 2) u443) z z) z z) (b 222 1 u435 (b 223 1
  (b 0 0 u444 u444 (l 0 0 2) (l 0 0 7)) (b 0 0 (l 18 0 2) u445 (l 0 0 2) u443) z z) z z)) z z) (l 285 0 6) (b 224 1 (l 302 0
  6) (b 6 0 (l 24 0 2) (l 172 0 7) u447 u447) z z) z) z) z) z) (g 35 1) z z) (g 34 1) z z) (g 12 1) z z) (g 31 1) z z) (g 30
  1) z z))
def u449 : Ct := (b 230 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (l 6 0 2) u425) z z)
def u450 : Ct := (r (-5) 5 [0, 8, 0, 0, 0, 3, 0, 10, 12, 0, 2, 0, 0, 1, 0, 0, 0, 6, 6, 11, 6, 2, 2, 4])
def u451 : Ct := (r 5 10 [6, 0, 0, 0, 9, 0, 8, 17, 0, 0, 0, 0, 0, 13, 0, 0, 6, 0, 11, 6, 5, 2, 2, 6])
def u452 : Ct :=
  (b 230 1 (b 6 0 u450 u450 (l 6 0 2) (l 43 0 7)) (b 6 0 (l 24 0 2) (r (-5) 5 [0, 9, 0, 0, 0, 3, 0, 11, 12, 0, 2, 0, 0, 2, 0,
  0, 13, 6, 6, 11, 6, 2, 2, 5]) (l 6 0 2) u451) z z)
def u453 : Ct := (b 230 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (l 6 0 2) u427) z z)
def u454 : Ct := (r (-5) 5 [0, 8, 0, 0, 0, 3, 0, 10, 12, 0, 2, 0, 0, 1, 0, 6, 0, 6, 6, 11, 6, 2, 2, 4])
def u455 : Ct := (r 5 10 [7, 0, 0, 0, 9, 0, 9, 17, 0, 0, 0, 0, 0, 13, 0, 11, 6, 0, 11, 6, 5, 2, 3, 6])
def v456 : Tl := (d 0 0 (p (l 18 0 2)) (p (l 126 0 5)) (p (l 0 0 2)) v390)
def u457 : Ct := (r (-5) 5 [13, 6, 0, 0, 0, 3, 0, 8, 12, 17, 0, 0, 0, 0, 0, 0, 0, 6, 6, 11, 6, 2, 4, 2])
def v458 : Tl := (d 0 0 (p (l 18 0 2)) (p (l 126 0 5)) (p (l 0 0 2)) v392)
def u459 : Ct := (r (-5) 5 [13, 7, 0, 0, 0, 3, 0, 9, 12, 17, 0, 0, 0, 0, 0, 0, 11, 6, 6, 11, 6, 2, 4, 3])
def v460 : Tl := (p (b 224 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (l 6 0 2) u397) z z))
def v461 : Tl :=
  (p (b 224 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (l 6 0 2) (b 223 1 u433 (b 0 0 (l 18 0 2) u434 (l 0 0 2) (r 10 5 [0,
  0, 0, 9, 0, 6, 17, 0, 0, 0, 0, 8, 13, 6, 0, 6, 0, 0, 6, 5, 2, 2, 6, 11])) z z)) z z))
def u462 : Ct := (r (-5) 5 [13, 8, 0, 0, 0, 3, 0, 10, 12, 17, 2, 0, 0, 1, 0, 0, 0, 6, 6, 11, 6, 2, 4, 4])
def u463 : Ct := (r 5 10 [8, 0, 0, 0, 9, 0, 10, 17, 0, 2, 0, 0, 1, 13, 0, 0, 6, 0, 11, 6, 5, 2, 4, 6])
def u464 : Ct :=
  (b 224 1 (b 6 0 u462 u462 (l 6 0 2) (l 43 0 7)) (b 6 0 (l 24 0 2) (r (-5) 5 [13, 9, 0, 0, 0, 3, 0, 11, 12, 17, 2, 0, 0, 2,
  0, 0, 13, 6, 6, 11, 6, 2, 4, 5]) (l 6 0 2) u463) z z)
def u465 : Ct := (r (-5) 5 [14, 8, 0, 0, 0, 3, 1, 10, 12, 17, 2, 0, 0, 1, 0, 23, 0, 6, 6, 11, 6, 2, 5, 4])
def u466 : Ct := (r 5 10 [9, 0, 0, 0, 9, 0, 11, 17, 0, 2, 0, 0, 2, 13, 0, 13, 6, 0, 11, 6, 5, 2, 5, 6])
def v467 : Tl := (p (r 10 5 [0, 0, 0, 9, 14, 6, 17, 17, 0, 0, 1, 8, 13, 23, 0, 6, 0, 0, 6, 5, 5, 2, 6, 11]))
def u468 : Ct :=
  (b 246 0 (l 228 0 2) (l 285 0 6) (b 6 0 (b 6 1 (r (-5) 5 [0, 6, 0, 0, 0, 2, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 11, 6, 2,
  2, 2]) (l 24 0 2) z z) (r (-5) 5 [0, 7, 0, 0, 0, 2, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 11, 6, 6, 11, 6, 2, 2, 3]) (l 6 0 2) (l 42
  0 5)) z)
def u469 : Ct := (r (-5) 5 [0, 8, 0, 0, 0, 2, 0, 10, 0, 0, 2, 0, 0, 1, 0, 0, 0, 6, 6, 11, 6, 2, 2, 4])
def u470 : Ct := (b 6 0 u469 u469 (l 6 0 2) (l 43 0 7))
def u471 : Ct := (r (-5) 5 [0, 9, 0, 0, 0, 2, 0, 11, 0, 0, 2, 0, 0, 2, 0, 0, 13, 6, 6, 11, 6, 2, 2, 5])
def u472 : Ct := (b 230 1 u470 (b 6 0 (l 24 0 2) u471 (l 6 0 2) u451) z z)
def u473 : Ct :=
  (b 246 0 (l 228 0 2) (l 285 0 6) (b 6 0 (b 6 1 (r (-5) 5 [0, 6, 0, 0, 0, 2, 0, 8, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6, 6, 11, 6, 2,
  2, 2]) (l 24 0 2) z z) (r (-5) 5 [0, 7, 0, 0, 0, 2, 0, 9, 0, 0, 0, 0, 0, 0, 0, 6, 11, 6, 6, 11, 6, 2, 2, 3]) (l 6 0 2) (l 42
  0 5)) z)
def u474 : Ct := (r (-5) 5 [0, 8, 0, 0, 0, 2, 0, 10, 0, 0, 2, 0, 0, 1, 0, 6, 0, 6, 6, 11, 6, 2, 2, 4])
def u475 : Ct := (b 6 0 u474 u474 (l 6 0 2) (l 43 0 7))
def u476 : Ct := (r (-5) 5 [0, 9, 0, 0, 0, 2, 0, 11, 0, 0, 2, 0, 0, 2, 0, 6, 13, 6, 6, 11, 6, 2, 2, 5])
def v477 : Tl := (d 0 0 (p (l 18 0 2)) (p (l 126 0 5)) (p (l 0 0 2)) v408)
def u478 : Ct := (r (-5) 5 [13, 6, 0, 0, 0, 2, 0, 8, 0, 17, 0, 0, 0, 0, 0, 0, 0, 6, 6, 11, 6, 2, 4, 2])
def u479 : Ct := (r (-5) 5 [14, 6, 0, 0, 0, 2, 1, 8, 0, 17, 0, 0, 0, 0, 0, 23, 0, 6, 6, 11, 6, 2, 5, 2])
def v480 : Tl := (d 0 0 (p (l 18 0 2)) (p (l 126 0 5)) (p (l 0 0 2)) v12)
def u481 : Ct := (r (-5) 5 [13, 7, 0, 0, 0, 2, 0, 9, 0, 17, 0, 0, 0, 0, 0, 0, 11, 6, 6, 11, 6, 2, 4, 3])
def u482 : Ct := (r (-5) 5 [14, 7, 0, 0, 0, 2, 1, 9, 0, 17, 0, 0, 0, 0, 0, 23, 11, 6, 6, 11, 6, 2, 5, 3])
def u483 : Ct := (r (-5) 5 [13, 8, 0, 0, 0, 2, 0, 10, 0, 17, 2, 0, 0, 1, 0, 0, 0, 6, 6, 11, 6, 2, 4, 4])
def u484 : Ct := (b 6 0 u483 u483 (l 6 0 2) (l 43 0 7))
def u485 : Ct := (r (-5) 5 [13, 9, 0, 0, 0, 2, 0, 11, 0, 17, 2, 0, 0, 2, 0, 0, 13, 6, 6, 11, 6, 2, 4, 5])
def u486 : Ct := (b 224 1 u484 (b 6 0 (l 24 0 2) u485 (l 6 0 2) u463) z z)
def u487 : Ct := (r (-5) 5 [14, 8, 0, 0, 0, 2, 1, 10, 0, 17, 2, 0, 0, 1, 0, 23, 0, 6, 6, 11, 6, 2, 5, 4])
def u488 : Ct := (b 6 0 u487 u487 (l 6 0 2) (l 43 0 7))
def u489 : Ct := (r (-5) 5 [14, 9, 0, 0, 0, 2, 1, 11, 0, 17, 2, 0, 0, 2, 0, 23, 13, 6, 6, 11, 6, 2, 5, 5])
def v490 : Tl :=
  (d 12 0 (p (l 30 0 2)) (p (l 210 0 5)) (d 30 2 (d 31 2 (d 12 2 (d 34 2 (d 35 2 (d 222 0 (p (b 240 0 (l 222 0 2) (l 242 0 6)
  (b 0 0 (b 0 1 (b 228 0 (b 246 0 (l 228 0 2) (l 285 0 6) (b 6 0 (b 6 1 (r (-5) 5 [0, 6, 0, 0, 0, 3, 0, 8, 12, 0, 0, 0, 0, 0,
  0, 0, 0, 6, 6, 11, 6, 2, 2, 2]) (l 24 0 2) z z) (r (-5) 5 [0, 7, 0, 0, 0, 3, 0, 9, 12, 0, 0, 0, 0, 0, 0, 0, 11, 6, 6, 11, 6,
  2, 2, 3]) (l 6 0 2) (l 42 0 5)) z) (l 372 0 6) (b 246 0 u449 (l 285 0 6) u452 z) z) (l 18 0 2) z z) (b 228 0 (b 246 0 (l 228
  0 2) (l 285 0 6) (b 6 0 (b 6 1 (r (-5) 5 [0, 6, 0, 0, 0, 3, 0, 8, 12, 0, 0, 0, 0, 0, 0, 6, 0, 6, 6, 11, 6, 2, 2, 2]) (l 24 0
  2) z z) (r (-5) 5 [0, 7, 0, 0, 0, 3, 0, 9, 12, 0, 0, 0, 0, 0, 0, 6, 11, 6, 6, 11, 6, 2, 2, 3]) (l 6 0 2) (l 42 0 5)) z) (l
  372 0 6) (b 246 0 u453 (l 285 0 6) (b 229 1 u452 (b 230 1 (b 6 0 u454 u454 (l 6 0 2) (l 43 0 7)) (b 6 0 (l 24 0 2) (r (-5) 5
  [0, 9, 0, 0, 0, 3, 0, 11, 12, 0, 2, 0, 0, 2, 0, 6, 13, 6, 6, 11, 6, 2, 2, 5]) (l 6 0 2) u455) z z) z z) z) z) (l 0 0 2) (l 0
  0 5)) z)) (p (l 335 0 6)) (d 228 0 (d 246 0 (p (l 228 0 2)) (p (l 285 0 6)) (d 6 0 (d 6 1 (d 240 0 (d 223 1 (p (l 223 0 4))
  v456 (p z) (p z)) (p (l 242 0 6)) (d 223 1 (p (b 0 0 u457 u457 (l 0 0 2) (l 0 0 7))) (d 0 0 (p (l 18 0 2)) (p (r (-5) 5 [14,
  6, 0, 0, 0, 3, 1, 8, 12, 17, 0, 0, 0, 0, 0, 23, 0, 6, 6, 11, 6, 2, 5, 2])) (p (l 0 0 2)) v390) (p z) (p z)) (p z)) (p (l 24
  0 2)) (p z) (p z)) (d 240 0 (d 223 1 (p (l 223 0 4)) v458 (p z) (p z)) (p (l 242 0 6)) (d 223 1 (p (b 0 0 u459 u459 (l 0 0
  2) (l 0 0 7))) (d 0 0 (p (l 18 0 2)) (p (r (-5) 5 [14, 7, 0, 0, 0, 3, 1, 9, 12, 17, 0, 0, 0, 0, 0, 23, 11, 6, 6, 11, 6, 2,
  5, 3])) (p (l 0 0 2)) v392) (p z) (p z)) (p z)) (p (l 6 0 2)) (p (l 42 0 5))) (p z)) (p (l 372 0 6)) (d 240 0 (d 223 1 (p (l
  223 0 4)) (d 0 0 (p (l 18 0 2)) (p (l 126 0 5)) (p (l 0 0 2)) (d 246 0 v460 (p (l 285 0 6)) v402 (p z))) (p z) (p z)) (p (l
  242 0 6)) (d 246 0 v461 (p (l 285 0 6)) (d 223 1 (p (b 0 0 u464 u464 (l 0 0 2) (l 0 0 7))) (d 0 0 (p (l 18 0 2)) (p (b 224 1
  (b 6 0 u465 u465 (l 6 0 2) (l 43 0 7)) (b 6 0 (l 24 0 2) (r (-5) 5 [14, 9, 0, 0, 0, 3, 1, 11, 12, 17, 2, 0, 0, 2, 0, 23, 13,
  6, 6, 11, 6, 2, 5, 5]) (l 6 0 2) u466) z z)) (p (l 0 0 2)) (d 224 1 v400 (d 6 0 (p (l 24 0 2)) v392 (p (l 6 0 2)) v467) (p
  z) (p z))) (p z) (p z)) (p z)) (p z)) (p z)) (p z)) (p (g 35 2)) (p z) (p z)) (p (g 34 2)) (p z) (p z)) (p (g 12 2)) (p z)
  (p z)) (p (g 31 2)) (p z) (p z)) (p (g 30 2)) (p z) (p z)) (d 30 1 (d 31 1 (d 12 1 (d 34 1 (d 35 1 (d 222 0 (p (b 240 0 (l
  222 0 2) (l 242 0 6) (b 0 0 (b 0 1 (b 228 0 u468 (l 372 0 6) (b 246 0 u449 (l 285 0 6) u472 z) z) (l 18 0 2) z z) (b 228 0
  u473 (l 372 0 6) (b 246 0 u453 (l 285 0 6) (b 229 1 u472 (b 230 1 u475 (b 6 0 (l 24 0 2) u476 (l 6 0 2) u455) z z) z z) z)
  z) (l 0 0 2) (l 0 0 5)) z)) (p (l 335 0 6)) (d 228 0 (d 246 0 (p (l 228 0 2)) (p (l 285 0 6)) (d 6 0 (d 6 1 (d 240 0 (d 223
  1 (p (l 223 0 4)) v477 (p z) (p z)) (p (l 242 0 6)) (d 223 1 (p (b 0 0 u478 u478 (l 0 0 2) (l 0 0 7))) (d 0 0 (p (l 18 0 2))
  (p u479) (p (l 0 0 2)) v408) (p z) (p z)) (p z)) (p (l 24 0 2)) (p z) (p z)) (d 240 0 (d 223 1 (p (l 223 0 4)) v480 (p z) (p
  z)) (p (l 242 0 6)) (d 223 1 (p (b 0 0 u481 u481 (l 0 0 2) (l 0 0 7))) (d 0 0 (p (l 18 0 2)) (p u482) (p (l 0 0 2)) v12) (p
  z) (p z)) (p z)) (p (l 6 0 2)) (p (l 42 0 5))) (p z)) (p (l 372 0 6)) (d 240 0 (d 223 1 (p (l 223 0 4)) (d 0 0 (p (l 18 0
  2)) (p (l 126 0 5)) (p (l 0 0 2)) (d 246 0 v460 (p (l 285 0 6)) v417 (p z))) (p z) (p z)) (p (l 242 0 6)) (d 246 0 v461 (p
  (l 285 0 6)) (d 223 1 (p (b 0 0 u486 u486 (l 0 0 2) (l 0 0 7))) (d 0 0 (p (l 18 0 2)) (p (b 224 1 u488 (b 6 0 (l 24 0 2)
  u489 (l 6 0 2) u466) z z)) (p (l 0 0 2)) (d 224 1 v416 (d 6 0 (p (l 24 0 2)) v12 (p (l 6 0 2)) v467) (p z) (p z))) (p z) (p
  z)) (p z)) (p z)) (p z)) (p z)) (p (g 35 1)) (p z) (p z)) (p (g 34 1)) (p z) (p z)) (p (g 12 1)) (p z) (p z)) (p (g 31 1))
  (p z) (p z)) (p (g 30 1)) (p z) (p z)))
def u491 : Ct :=
  (b 228 0 u468 (l 372 0 6) (b 246 0 (b 230 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (l 6 0 2) u438) z z) (l 285 0 6) (b
  230 1 u470 (b 6 0 (l 24 0 2) u471 (l 6 0 2) (r 5 10 [6, 0, 0, 0, 9, 0, 8, 17, 0, 0, 0, 0, 0, 13, 6, 0, 6, 0, 11, 6, 5, 2, 2,
  6])) z z) z) z)
def u492 : Ct :=
  (b 228 0 (b 246 0 (l 228 0 2) (l 285 0 6) (b 6 0 (b 6 1 u478 (l 24 0 2) z z) u481 (l 6 0 2) (l 42 0 5)) z) (l 372 0 6) (b
  246 0 (b 224 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (l 6 0 2) u444) z z) (l 285 0 6) (b 224 1 u484 (b 6 0 (l 24 0 2)
  u485 (l 6 0 2) (r 5 10 [8, 0, 0, 0, 9, 0, 10, 17, 0, 2, 0, 0, 1, 13, 6, 0, 6, 0, 11, 6, 5, 2, 4, 6])) z z) z) z)
def v493 : Tl := (p (b 240 0 (l 222 0 2) (l 242 0 6) (l 0 0 5) z))
def v494 : Tl :=
  (d 239 1 (p (b 239 2 (b 237 1 (l 216 0 4) u448 z z) (g 239 2) z z)) (d 234 1 (d 234 2 (d 237 1 (p (l 216 0 4)) v490 (p z) (p
  z)) (p (g 234 2)) (p z) (p z)) (d 235 1 (p (b 235 2 (b 237 1 (l 216 0 4) (b 12 0 (l 30 0 2) (l 210 0 5) (l 12 0 2) (b 30 1
  (b 31 1 (b 12 1 (b 34 1 (b 35 1 (b 222 0 (b 240 0 (l 222 0 2) (l 242 0 6) (b 0 0 u491 u491 (l 0 0 2) (l 0 0 5)) z) (l 335 0
  6) (b 240 0 (l 223 0 4) (l 242 0 6) (b 0 0 u492 u492 (l 0 0 2) (l 0 0 7)) z) z) (g 35 1) z z) (g 34 1) z z) (g 12 1) z z) (g
  31 1) z z) (g 30 1) z z)) z z) (g 235 2) z z)) (d 0 0 (p (l 18 0 2)) (p (b 0 1 (b 1 1 (b 2 1 (b 3 1 (b 4 1 (b 5 1 (b 237 1
  (l 216 0 4) (b 12 0 (l 30 0 2) (l 210 0 5) (l 12 0 2) (b 222 0 (b 240 0 (l 222 0 2) (l 242 0 6) (b 228 0 u473 (l 372 0 6) (b
  246 0 (b 230 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (l 6 0 2) u440) z z) (l 285 0 6) (b 230 1 u475 (b 6 0 (l 24 0 2)
  u476 (l 6 0 2) (r 5 10 [7, 0, 0, 0, 9, 0, 9, 17, 0, 0, 0, 0, 0, 13, 6, 11, 6, 0, 11, 6, 5, 2, 3, 6])) z z) z) z) z) (l 335 0
  6) (b 240 0 (l 126 0 5) (l 242 0 6) (b 228 0 (b 246 0 (l 228 0 2) (l 285 0 6) (b 6 0 (b 6 1 u479 (l 24 0 2) z z) u482 (l 6 0
  2) (l 42 0 5)) z) (l 372 0 6) (b 246 0 (b 224 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (l 6 0 2) u445) z z) (l 285 0 6)
  (b 224 1 u488 (b 6 0 (l 24 0 2) u489 (l 6 0 2) (r 5 10 [9, 0, 0, 0, 9, 0, 11, 17, 0, 2, 0, 0, 2, 13, 6, 13, 6, 0, 11, 6, 5,
  2, 5, 6])) z z) z) z) z) z)) z z) (g 5 1) z z) (g 4 1) z z) (g 3 1) z z) (g 2 1) z z) (g 1 1) z z) (g 0 1) z z)) (p (l 0 0
  2)) (d 18 1 (d 19 1 (d 20 1 (d 0 1 (d 22 1 (d 23 1 (d 237 1 (p (l 216 0 4)) (d 12 0 (p (l 30 0 2)) (p (l 210 0 5)) (p (l 12
  0 2)) (d 222 0 v493 (p (l 335 0 6)) (d 228 0 (d 246 0 (p (l 228 0 2)) (p (l 285 0 6)) (d 6 0 (d 6 1 v408 (p (l 24 0 2)) (p
  z) (p z)) v12 (p (l 6 0 2)) (p (l 42 0 5))) (p z)) (p (l 372 0 6)) (d 240 0 (d 246 0 (p (b 224 1 (l 230 0 4) (b 6 0 (l 24 0
  2) (l 168 0 5) (l 6 0 2) u413) z z)) (p (l 285 0 6)) v418 (p z)) (p (l 242 0 6)) (d 246 0 (p (b 224 1 (l 230 0 4) (b 6 0 (l
  24 0 2) (l 168 0 5) (l 6 0 2) (r 10 5 [0, 0, 0, 9, 0, 7, 17, 0, 0, 0, 0, 9, 13, 6, 11, 6, 0, 0, 6, 5, 2, 3, 6, 11])) z z))
  (p (l 285 0 6)) (d 224 1 v416 (d 6 0 (p (l 24 0 2)) v12 (p (l 6 0 2)) (p (r 10 5 [0, 0, 0, 9, 14, 7, 17, 17, 0, 0, 1, 9, 13,
  23, 11, 6, 0, 0, 6, 5, 5, 3, 6, 11]))) (p z) (p z)) (p z)) (p z)) (p z)) (p z))) (p z) (p z)) (p (g 23 1)) (p z) (p z)) (p
  (g 22 1)) (p z) (p z)) (p (g 0 1)) (p z) (p z)) (p (g 20 1)) (p z) (p z)) (p (g 19 1)) (p z) (p z)) (p (g 18 1)) (p z) (p
  z))) (p z) (p z)) (p z) (p z)) (p z) (p z))
def u495 : Ct := (b 242 1 (l 242 0 6) (g 242 1) z z)
def u496 : Ct := (b 249 1 (l 285 0 6) (g 249 1) z z)
def u497 : Ct := (r (-5) (-10) [0, 3, 0, 6, 0, 0, 0, 0, 0, 8, 12, 0, 0, 6, 0, 0, 0, 0, 2, 2, 6, 11, 6, 2])
def u498 : Ct := (r (-5) (-10) [0, 3, 0, 8, 0, 0, 2, 0, 0, 10, 12, 0, 0, 6, 0, 1, 0, 0, 2, 4, 6, 11, 6, 2])
def u499 : Ct := (r (-5) (-10) [0, 3, 0, 6, 0, 0, 0, 0, 0, 8, 12, 0, 0, 6, 0, 0, 0, 6, 2, 2, 6, 11, 6, 2])
def u500 : Ct := (r (-5) (-10) [0, 3, 0, 8, 0, 0, 2, 0, 0, 10, 12, 0, 0, 6, 0, 1, 0, 6, 2, 4, 6, 11, 6, 2])
def v501 : Tl := (d 219 1 (p (l 216 0 6)) (d 12 0 (p (l 30 0 2)) (p (l 215 0 7)) v389 v407) (p z) (p z))
def u502 : Ct := (r (-5) (-10) [0, 3, 13, 6, 0, 0, 0, 0, 0, 8, 12, 17, 0, 6, 0, 0, 0, 0, 4, 2, 6, 11, 6, 2])
def v503 : Tl := (p (b 12 0 u502 u502 (l 12 0 2) (l 86 0 7)))
def v504 : Tl := (p (r (-5) (-10) [0, 3, 14, 6, 0, 0, 0, 0, 1, 8, 12, 17, 0, 6, 0, 0, 0, 23, 5, 2, 6, 11, 6, 2]))
def v505 : Tl := (d 219 1 (p (l 216 0 6)) (d 12 0 (p (l 30 0 2)) (p (l 215 0 7)) v390 v408) (p z) (p z))
def u506 : Ct := (r (-5) (-10) [0, 3, 13, 8, 0, 0, 2, 0, 0, 10, 12, 17, 0, 6, 0, 1, 0, 0, 4, 4, 6, 11, 6, 2])
def v507 : Tl := (p (b 12 0 u506 u506 (l 12 0 2) (l 86 0 7)))
def v508 : Tl := (p (r (-5) (-10) [0, 3, 14, 8, 0, 0, 2, 0, 1, 10, 12, 17, 0, 6, 0, 1, 0, 23, 5, 4, 6, 11, 6, 2]))
def u509 : Ct := (r (-5) (-10) [0, 2, 0, 6, 0, 0, 0, 0, 0, 8, 0, 0, 0, 6, 0, 0, 0, 0, 2, 2, 6, 11, 6, 2])
def u510 : Ct := (r (-5) (-10) [0, 2, 0, 8, 0, 0, 2, 0, 0, 10, 0, 0, 0, 6, 0, 1, 0, 0, 2, 4, 6, 11, 6, 2])
def u511 : Ct := (r (-5) (-10) [0, 2, 0, 6, 0, 0, 0, 0, 0, 8, 0, 0, 0, 6, 0, 0, 0, 6, 2, 2, 6, 11, 6, 2])
def u512 : Ct := (r (-5) (-10) [0, 2, 0, 8, 0, 0, 2, 0, 0, 10, 0, 0, 0, 6, 0, 1, 0, 6, 2, 4, 6, 11, 6, 2])
def v513 : Tl := (d 219 1 (p (l 216 0 6)) (d 12 0 (p (l 30 0 2)) (p (l 215 0 7)) v391 v409) (p z) (p z))
def u514 : Ct := (r (-5) (-10) [0, 2, 13, 6, 0, 0, 0, 0, 0, 8, 0, 17, 0, 6, 0, 0, 0, 0, 4, 2, 6, 11, 6, 2])
def v515 : Tl := (p (b 12 0 u514 u514 (l 12 0 2) (l 86 0 7)))
def v516 : Tl := (p (r (-5) (-10) [0, 2, 14, 6, 0, 0, 0, 0, 1, 8, 0, 17, 0, 6, 0, 0, 0, 23, 5, 2, 6, 11, 6, 2]))
def v517 : Tl := (d 219 1 v515 (d 12 0 (p (l 30 0 2)) v516 (p (l 12 0 2)) v409) (p z) (p z))
def v518 : Tl := (d 219 1 (p (l 216 0 6)) (d 12 0 (p (l 30 0 2)) (p (l 215 0 7)) v392 v12) (p z) (p z))
def v519 : Tl := (d 219 1 v515 (d 12 0 (p (l 30 0 2)) v516 (p (l 12 0 2)) v12) (p z) (p z))
def u520 : Ct := (r (-5) (-10) [0, 2, 13, 8, 0, 0, 2, 0, 0, 10, 0, 17, 0, 6, 0, 1, 0, 0, 4, 4, 6, 11, 6, 2])
def v521 : Tl := (p (b 12 0 u520 u520 (l 12 0 2) (l 86 0 7)))
def v522 : Tl := (p (r (-5) (-10) [0, 2, 14, 8, 0, 0, 2, 0, 1, 10, 0, 17, 0, 6, 0, 1, 0, 23, 5, 4, 6, 11, 6, 2]))
def v523 : Tl := (d 219 1 v521 (d 12 0 (p (l 30 0 2)) v522 (p (l 12 0 2)) v409) (p z) (p z))
def v524 : Tl := (d 219 1 v521 (d 12 0 (p (l 30 0 2)) v522 (p (l 12 0 2)) v12) (p z) (p z))
def u525 : Ct := (r 5 (-5) [0, 0, 3, 0, 8, 0, 0, 2, 0, 0, 10, 12, 0, 0, 6, 0, 1, 0, 2, 2, 4, 6, 11, 6])
def u526 : Ct := (r (-5) (-10) [0, 8, 0, 6, 0, 0, 0, 0, 0, 8, 17, 0, 0, 6, 0, 0, 0, 0, 2, 2, 6, 11, 6, 4])
def u527 : Ct :=
  (b 246 0 (b 218 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (b 6 1 (r 5 (-5) [0, 0, 3, 0, 6, 0, 0, 0, 0, 0, 8, 12, 0, 0, 6,
  0, 0, 0, 2, 2, 2, 6, 11, 6]) (l 6 0 2) z z) (r 5 (-5) [0, 0, 3, 0, 7, 0, 0, 0, 0, 0, 9, 12, 0, 11, 6, 0, 0, 0, 2, 2, 3, 6,
  11, 6])) z z) (l 285 0 6) (b 221 1 (b 218 1 (l 302 0 6) (b 6 0 (l 24 0 2) (l 172 0 7) u525 u525) z z) (b 218 1 (b 6 0 u526
  u526 (l 6 0 2) (l 43 0 7)) (b 6 0 (l 24 0 2) (r (-5) (-10) [0, 9, 0, 6, 0, 0, 0, 0, 0, 8, 17, 0, 0, 6, 0, 0, 13, 0, 2, 2, 6,
  11, 6, 5]) (l 6 0 2) (r 5 (-5) [0, 0, 3, 0, 9, 0, 0, 2, 0, 0, 11, 12, 0, 13, 6, 0, 2, 0, 2, 2, 5, 6, 11, 6])) z z) z z) z)
def u528 : Ct := (r 5 (-5) [0, 0, 3, 13, 8, 0, 17, 2, 0, 0, 10, 12, 0, 0, 6, 0, 1, 0, 2, 4, 4, 6, 11, 6])
def u529 : Ct := (r (-5) (-10) [0, 8, 0, 8, 0, 0, 2, 0, 0, 10, 17, 0, 0, 6, 0, 1, 0, 0, 2, 4, 6, 11, 6, 4])
def u530 : Ct :=
  (b 246 0 (b 218 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (b 6 1 (r 5 (-5) [0, 0, 3, 13, 6, 0, 17, 0, 0, 0, 8, 12, 0, 0,
  6, 0, 0, 0, 2, 4, 2, 6, 11, 6]) (l 6 0 2) z z) (r 5 (-5) [0, 0, 3, 13, 7, 0, 17, 0, 0, 0, 9, 12, 0, 11, 6, 0, 0, 0, 2, 4, 3,
  6, 11, 6])) z z) (l 285 0 6) (b 221 1 (b 218 1 (l 302 0 6) (b 6 0 (l 24 0 2) (l 172 0 7) u528 u528) z z) (b 218 1 (b 6 0
  u529 u529 (l 6 0 2) (l 43 0 7)) (b 6 0 (l 24 0 2) (r (-5) (-10) [0, 9, 0, 8, 0, 0, 2, 0, 0, 10, 17, 0, 0, 6, 0, 1, 13, 0, 2,
  4, 6, 11, 6, 5]) (l 6 0 2) (r 5 (-5) [0, 0, 3, 13, 9, 0, 17, 2, 0, 0, 11, 12, 0, 13, 6, 0, 2, 0, 2, 4, 5, 6, 11, 6])) z z) z
  z) z)
def u531 : Ct := (r 5 (-5) [0, 0, 2, 0, 8, 0, 0, 2, 0, 0, 10, 0, 0, 0, 6, 0, 1, 0, 2, 2, 4, 6, 11, 6])
def u532 : Ct := (r (-5) (-10) [0, 8, 0, 6, 0, 0, 0, 0, 0, 8, 17, 0, 0, 6, 0, 0, 0, 6, 2, 2, 6, 11, 6, 4])
def u533 : Ct :=
  (b 246 0 (b 218 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (b 6 1 (r 5 (-5) [0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 8, 0, 0, 0, 6,
  0, 0, 0, 2, 2, 2, 6, 11, 6]) (l 6 0 2) z z) (r 5 (-5) [0, 0, 2, 0, 7, 0, 0, 0, 0, 0, 9, 0, 0, 11, 6, 0, 0, 0, 2, 2, 3, 6,
  11, 6])) z z) (l 285 0 6) (b 221 1 (b 218 1 (l 302 0 6) (b 6 0 (l 24 0 2) (l 172 0 7) u531 u531) z z) (b 218 1 (b 6 0 u532
  u532 (l 6 0 2) (l 43 0 7)) (b 6 0 (l 24 0 2) (r (-5) (-10) [0, 9, 0, 6, 0, 0, 0, 0, 0, 8, 17, 0, 0, 6, 0, 0, 13, 6, 2, 2, 6,
  11, 6, 5]) (l 6 0 2) (r 5 (-5) [0, 0, 2, 0, 9, 0, 0, 2, 0, 0, 11, 0, 0, 13, 6, 0, 2, 0, 2, 2, 5, 6, 11, 6])) z z) z z) z)
def u534 : Ct := (r 5 (-5) [0, 0, 2, 13, 8, 0, 17, 2, 0, 0, 10, 0, 0, 0, 6, 0, 1, 0, 2, 4, 4, 6, 11, 6])
def u535 : Ct := (r (-5) (-10) [0, 8, 0, 8, 0, 0, 2, 0, 0, 10, 17, 0, 0, 6, 0, 1, 0, 6, 2, 4, 6, 11, 6, 4])
def u536 : Ct :=
  (b 246 0 (b 218 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (b 6 1 (r 5 (-5) [0, 0, 2, 13, 6, 0, 17, 0, 0, 0, 8, 0, 0, 0, 6,
  0, 0, 0, 2, 4, 2, 6, 11, 6]) (l 6 0 2) z z) (r 5 (-5) [0, 0, 2, 13, 7, 0, 17, 0, 0, 0, 9, 0, 0, 11, 6, 0, 0, 0, 2, 4, 3, 6,
  11, 6])) z z) (l 285 0 6) (b 221 1 (b 218 1 (l 302 0 6) (b 6 0 (l 24 0 2) (l 172 0 7) u534 u534) z z) (b 218 1 (b 6 0 u535
  u535 (l 6 0 2) (l 43 0 7)) (b 6 0 (l 24 0 2) (r (-5) (-10) [0, 9, 0, 8, 0, 0, 2, 0, 0, 10, 17, 0, 0, 6, 0, 1, 13, 6, 2, 4,
  6, 11, 6, 5]) (l 6 0 2) (r 5 (-5) [0, 0, 2, 13, 9, 0, 17, 2, 0, 0, 11, 0, 0, 13, 6, 0, 2, 0, 2, 4, 5, 6, 11, 6])) z z) z z)
  z)
def u537 : Ct := (r 10 5 [0, 0, 0, 3, 0, 8, 12, 0, 2, 0, 0, 10, 0, 0, 0, 6, 0, 1, 6, 2, 2, 4, 6, 11])
def u538 : Ct := (r 5 (-5) [0, 0, 8, 0, 6, 0, 0, 0, 0, 0, 8, 17, 0, 0, 6, 0, 0, 0, 4, 2, 2, 6, 11, 6])
def u539 : Ct := (b 12 0 u538 u538 (l 12 0 2) (l 86 0 7))
def u540 : Ct := (r 5 (-5) [0, 0, 9, 0, 6, 0, 0, 0, 0, 0, 8, 17, 0, 0, 6, 0, 0, 13, 5, 2, 2, 6, 11, 6])
def u541 : Ct :=
  (b 216 1 (b 219 1 (l 216 0 6) (b 12 0 (l 30 0 2) (l 215 0 7) u537 u537) z z) (b 219 1 u539 (b 12 0 (l 30 0 2) u540 (l 12 0
  2) (r 10 5 [0, 0, 0, 3, 0, 9, 12, 0, 2, 0, 0, 11, 0, 0, 13, 6, 0, 2, 6, 2, 2, 5, 6, 11])) z z) z z)
def u542 : Ct := (r 10 5 [0, 0, 0, 3, 0, 8, 12, 0, 2, 0, 0, 10, 0, 6, 0, 6, 0, 1, 6, 2, 2, 4, 6, 11])
def u543 : Ct := (r 5 (-5) [0, 0, 8, 0, 7, 0, 0, 0, 0, 0, 9, 17, 0, 11, 6, 0, 0, 0, 4, 2, 3, 6, 11, 6])
def u544 : Ct := (b 12 0 u543 u543 (l 12 0 2) (l 86 0 7))
def u545 : Ct := (r 5 (-5) [0, 0, 9, 0, 7, 0, 0, 0, 0, 0, 9, 17, 0, 11, 6, 0, 0, 13, 5, 2, 3, 6, 11, 6])
def u546 : Ct := (r 10 5 [0, 0, 0, 3, 13, 8, 12, 17, 2, 0, 0, 10, 0, 0, 0, 6, 0, 1, 6, 2, 4, 4, 6, 11])
def u547 : Ct := (r 5 (-5) [0, 0, 8, 0, 8, 0, 0, 2, 0, 0, 10, 17, 0, 0, 6, 0, 1, 0, 4, 2, 4, 6, 11, 6])
def u548 : Ct := (b 12 0 u547 u547 (l 12 0 2) (l 86 0 7))
def u549 : Ct := (r 5 (-5) [0, 0, 9, 0, 8, 0, 0, 2, 0, 0, 10, 17, 0, 0, 6, 0, 1, 13, 5, 2, 4, 6, 11, 6])
def u550 : Ct :=
  (b 216 1 (b 219 1 (l 216 0 6) (b 12 0 (l 30 0 2) (l 215 0 7) u546 u546) z z) (b 219 1 u548 (b 12 0 (l 30 0 2) u549 (l 12 0
  2) (r 10 5 [0, 0, 0, 3, 13, 9, 12, 17, 2, 0, 0, 11, 0, 0, 13, 6, 0, 2, 6, 2, 4, 5, 6, 11])) z z) z z)
def v551 : Tl := (p (r 10 5 [0, 0, 0, 3, 14, 8, 12, 17, 2, 0, 1, 10, 0, 23, 0, 6, 0, 1, 6, 2, 5, 4, 6, 11]))
def u552 : Ct := (r (-5) (-10) [0, 8, 13, 6, 0, 0, 0, 0, 0, 8, 17, 17, 0, 6, 0, 0, 0, 0, 4, 2, 6, 11, 6, 4])
def v553 : Tl := (p (b 12 0 u552 u552 (l 12 0 2) (l 86 0 7)))
def v554 : Tl := (p (r (-5) (-10) [0, 8, 14, 6, 0, 0, 0, 0, 1, 8, 17, 17, 0, 6, 0, 0, 0, 23, 5, 2, 6, 11, 6, 4]))
def u555 : Ct := (r (-5) (-10) [0, 9, 13, 6, 0, 0, 0, 0, 0, 8, 17, 17, 0, 6, 0, 0, 13, 0, 4, 2, 6, 11, 6, 5])
def v556 : Tl := (p (b 12 0 u555 u555 (l 12 0 2) (l 86 0 7)))
def v557 : Tl := (p (r (-5) (-10) [0, 9, 14, 6, 0, 0, 0, 0, 1, 8, 17, 17, 0, 6, 0, 0, 13, 23, 5, 2, 6, 11, 6, 5]))
def u558 : Ct := (r 5 (-5) [0, 0, 8, 0, 9, 0, 0, 2, 0, 0, 11, 17, 0, 13, 6, 0, 2, 0, 4, 2, 5, 6, 11, 6])
def u559 : Ct := (b 12 0 u558 u558 (l 12 0 2) (l 86 0 7))
def u560 : Ct := (r 5 (-5) [0, 0, 9, 0, 9, 0, 0, 2, 0, 0, 11, 17, 0, 13, 6, 0, 2, 13, 5, 2, 5, 6, 11, 6])
def u561 : Ct := (r 10 5 [0, 0, 0, 2, 0, 8, 0, 0, 2, 0, 0, 10, 0, 0, 0, 6, 0, 1, 6, 2, 2, 4, 6, 11])
def u562 : Ct := (b 219 1 (l 216 0 6) (b 12 0 (l 30 0 2) (l 215 0 7) u561 u561) z z)
def u563 : Ct := (r 10 5 [0, 0, 0, 2, 0, 9, 0, 0, 2, 0, 0, 11, 0, 0, 13, 6, 0, 2, 6, 2, 2, 5, 6, 11])
def u564 : Ct := (b 216 1 u562 (b 219 1 u539 (b 12 0 (l 30 0 2) u540 (l 12 0 2) u563) z z) z z)
def u565 : Ct := (r 10 5 [0, 0, 0, 2, 0, 8, 0, 0, 2, 0, 0, 10, 0, 6, 0, 6, 0, 1, 6, 2, 2, 4, 6, 11])
def u566 : Ct := (r 10 5 [0, 0, 0, 2, 0, 9, 0, 0, 2, 0, 0, 11, 0, 6, 13, 6, 0, 2, 6, 2, 2, 5, 6, 11])
def u567 : Ct := (r 10 5 [0, 0, 0, 2, 13, 8, 0, 17, 2, 0, 0, 10, 0, 0, 0, 6, 0, 1, 6, 2, 4, 4, 6, 11])
def u568 : Ct := (b 219 1 (l 216 0 6) (b 12 0 (l 30 0 2) (l 215 0 7) u567 u567) z z)
def u569 : Ct := (r 10 5 [0, 0, 0, 2, 13, 9, 0, 17, 2, 0, 0, 11, 0, 0, 13, 6, 0, 2, 6, 2, 4, 5, 6, 11])
def u570 : Ct := (b 216 1 u568 (b 219 1 u548 (b 12 0 (l 30 0 2) u549 (l 12 0 2) u569) z z) z z)
def v571 : Tl := (p (r 10 5 [0, 0, 0, 2, 14, 8, 0, 17, 2, 0, 1, 10, 0, 23, 0, 6, 0, 1, 6, 2, 5, 4, 6, 11]))
def v572 : Tl := (d 218 1 v400 (d 6 0 (p (l 24 0 2)) v392 (p (l 6 0 2)) v571) (p z) (p z))
def v573 : Tl := (d 218 1 v416 (d 6 0 (p (l 24 0 2)) v12 (p (l 6 0 2)) v571) (p z) (p z))
def u574 : Ct := (r 10 5 [0, 0, 0, 2, 14, 9, 0, 17, 2, 0, 1, 11, 0, 23, 13, 6, 0, 2, 6, 2, 5, 5, 6, 11])
def u575 : Ct := (r 10 5 [0, 0, 0, 8, 0, 8, 17, 0, 2, 0, 0, 10, 0, 0, 0, 6, 0, 1, 6, 4, 2, 4, 6, 11])
def u576 : Ct := (r 5 (-5) [0, 0, 8, 13, 6, 0, 17, 0, 0, 0, 8, 17, 0, 0, 6, 0, 0, 0, 4, 4, 2, 6, 11, 6])
def u577 : Ct :=
  (b 216 1 (b 219 1 (l 216 0 6) (b 12 0 (l 30 0 2) (l 215 0 7) u575 u575) z z) (b 219 1 (b 12 0 u576 u576 (l 12 0 2) (l 86 0
  7)) (b 12 0 (l 30 0 2) (r 5 (-5) [0, 0, 9, 13, 6, 0, 17, 0, 0, 0, 8, 17, 0, 0, 6, 0, 0, 13, 5, 4, 2, 6, 11, 6]) (l 12 0 2)
  (r 10 5 [0, 0, 0, 8, 0, 9, 17, 0, 2, 0, 0, 11, 0, 0, 13, 6, 0, 2, 6, 4, 2, 5, 6, 11])) z z) z z)
def u578 : Ct := (r 10 5 [0, 0, 0, 8, 0, 8, 17, 0, 2, 0, 0, 10, 0, 6, 0, 6, 0, 1, 6, 4, 2, 4, 6, 11])
def u579 : Ct := (r 5 (-5) [0, 0, 8, 13, 7, 0, 17, 0, 0, 0, 9, 17, 0, 11, 6, 0, 0, 0, 4, 4, 3, 6, 11, 6])
def v580 : Tl :=
  (p (b 218 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (b 6 1 u577 (l 6 0 2) z z) (b 221 1 u577 (b 216 1 (b 219 1 (l 216 0 6)
  (b 12 0 (l 30 0 2) (l 215 0 7) u578 u578) z z) (b 219 1 (b 12 0 u579 u579 (l 12 0 2) (l 86 0 7)) (b 12 0 (l 30 0 2) (r 5
  (-5) [0, 0, 9, 13, 7, 0, 17, 0, 0, 0, 9, 17, 0, 11, 6, 0, 0, 13, 5, 4, 3, 6, 11, 6]) (l 12 0 2) (r 10 5 [0, 0, 0, 8, 0, 9,
  17, 0, 2, 0, 0, 11, 0, 6, 13, 6, 0, 2, 6, 4, 2, 5, 6, 11])) z z) z z) z z)) z z))
def u581 : Ct := (r 10 5 [0, 0, 0, 8, 13, 8, 17, 17, 2, 0, 0, 10, 0, 0, 0, 6, 0, 1, 6, 4, 4, 4, 6, 11])
def u582 : Ct := (r 5 (-5) [0, 0, 8, 13, 8, 0, 17, 2, 0, 0, 10, 17, 0, 0, 6, 0, 1, 0, 4, 4, 4, 6, 11, 6])
def u583 : Ct :=
  (b 216 1 (b 219 1 (l 216 0 6) (b 12 0 (l 30 0 2) (l 215 0 7) u581 u581) z z) (b 219 1 (b 12 0 u582 u582 (l 12 0 2) (l 86 0
  7)) (b 12 0 (l 30 0 2) (r 5 (-5) [0, 0, 9, 13, 8, 0, 17, 2, 0, 0, 10, 17, 0, 0, 6, 0, 1, 13, 5, 4, 4, 6, 11, 6]) (l 12 0 2)
  (r 10 5 [0, 0, 0, 8, 13, 9, 17, 17, 2, 0, 0, 11, 0, 0, 13, 6, 0, 2, 6, 4, 4, 5, 6, 11])) z z) z z)
def v584 : Tl := (p (b 218 1 (l 302 0 6) (b 6 0 (l 24 0 2) (l 172 0 7) u583 u583) z z))
def v585 : Tl := (p (r 10 5 [0, 0, 0, 8, 14, 8, 17, 17, 2, 0, 1, 10, 0, 23, 0, 6, 0, 1, 6, 4, 5, 4, 6, 11]))
def u586 : Ct := (r (-5) (-10) [0, 8, 13, 8, 0, 0, 2, 0, 0, 10, 17, 17, 0, 6, 0, 1, 0, 0, 4, 4, 6, 11, 6, 4])
def v587 : Tl := (p (b 12 0 u586 u586 (l 12 0 2) (l 86 0 7)))
def v588 : Tl := (p (r (-5) (-10) [0, 8, 14, 8, 0, 0, 2, 0, 1, 10, 17, 17, 0, 6, 0, 1, 0, 23, 5, 4, 6, 11, 6, 4]))
def u589 : Ct := (r (-5) (-10) [0, 9, 13, 8, 0, 0, 2, 0, 0, 10, 17, 17, 0, 6, 0, 1, 13, 0, 4, 4, 6, 11, 6, 5])
def v590 : Tl := (p (b 12 0 u589 u589 (l 12 0 2) (l 86 0 7)))
def v591 : Tl := (p (r (-5) (-10) [0, 9, 14, 8, 0, 0, 2, 0, 1, 10, 17, 17, 0, 6, 0, 1, 13, 23, 5, 4, 6, 11, 6, 5]))
def u592 : Ct := (r 5 (-5) [0, 0, 8, 13, 9, 0, 17, 2, 0, 0, 11, 17, 0, 13, 6, 0, 2, 0, 4, 4, 5, 6, 11, 6])
def v593 : Tl :=
  (p (b 219 1 (b 12 0 u592 u592 (l 12 0 2) (l 86 0 7)) (b 12 0 (l 30 0 2) (r 5 (-5) [0, 0, 9, 13, 9, 0, 17, 2, 0, 0, 11, 17,
  0, 13, 6, 0, 2, 13, 5, 4, 5, 6, 11, 6]) (l 12 0 2) (r 10 5 [0, 0, 0, 8, 14, 9, 17, 17, 2, 0, 1, 11, 0, 23, 13, 6, 0, 2, 6,
  4, 5, 5, 6, 11])) z z))
def v594 : Tl :=
  (d 240 0 (d 217 1 (p (l 223 0 4)) (d 0 0 (p (l 18 0 2)) (p (l 126 0 5)) (d 0 2 (d 22 2 (d 246 0 (p (b 218 1 (l 230 0 4) (b 6
  0 (l 24 0 2) (l 168 0 5) (b 6 1 u541 (l 6 0 2) z z) (b 221 1 u541 (b 216 1 (b 219 1 (l 216 0 6) (b 12 0 (l 30 0 2) (l 215 0
  7) u542 u542) z z) (b 219 1 u544 (b 12 0 (l 30 0 2) u545 (l 12 0 2) (r 10 5 [0, 0, 0, 3, 0, 9, 12, 0, 2, 0, 0, 11, 0, 6, 13,
  6, 0, 2, 6, 2, 2, 5, 6, 11])) z z) z z) z z)) z z)) (p (l 285 0 6)) (d 221 1 (p (b 218 1 (l 302 0 6) (b 6 0 (l 24 0 2) (l
  172 0 7) u550 u550) z z)) (d 216 1 (d 219 1 (p (l 216 0 6)) (d 12 0 (p (l 30 0 2)) (p (l 215 0 7)) (d 218 1 v394 (d 6 0 (p
  (l 24 0 2)) v391 (p (l 6 0 2)) v551) (p z) (p z)) (d 218 1 v411 (d 6 0 (p (l 24 0 2)) v409 (p (l 6 0 2)) v551) (p z) (p z)))
  (p z) (p z)) (d 218 1 (d 6 0 (d 219 1 v553 (d 12 0 (p (l 30 0 2)) v554 (p (l 12 0 2)) v407) (p z) (p z)) (d 219 1 v553 (d 12
  0 (p (l 30 0 2)) v554 (p (l 12 0 2)) v409) (p z) (p z)) (p (l 6 0 2)) (p (l 43 0 7))) (d 6 0 (p (l 24 0 2)) (d 219 1 v556 (d
  12 0 (p (l 30 0 2)) v557 (p (l 12 0 2)) v409) (p z) (p z)) (p (l 6 0 2)) (p (b 219 1 u559 (b 12 0 (l 30 0 2) u560 (l 12 0 2)
  (r 10 5 [0, 0, 0, 3, 14, 9, 12, 17, 2, 0, 1, 11, 0, 23, 13, 6, 0, 2, 6, 2, 5, 5, 6, 11])) z z))) (p z) (p z)) (p z) (p z))
  (p z) (p z)) (p z)) (p (g 22 2)) (p z) (p z)) (p (g 0 2)) (p z) (p z)) (d 0 1 (d 22 1 (d 246 0 (p (b 218 1 (l 230 0 4) (b 6
  0 (l 24 0 2) (l 168 0 5) (b 6 1 u564 (l 6 0 2) z z) (b 221 1 u564 (b 216 1 (b 219 1 (l 216 0 6) (b 12 0 (l 30 0 2) (l 215 0
  7) u565 u565) z z) (b 219 1 u544 (b 12 0 (l 30 0 2) u545 (l 12 0 2) u566) z z) z z) z z)) z z)) (p (l 285 0 6)) (d 221 1 (p
  (b 218 1 (l 302 0 6) (b 6 0 (l 24 0 2) (l 172 0 7) u570 u570) z z)) (d 216 1 (d 219 1 (p (l 216 0 6)) (d 12 0 (p (l 30 0 2))
  (p (l 215 0 7)) v572 v573) (p z) (p z)) (d 218 1 (d 6 0 (d 219 1 v553 (d 12 0 (p (l 30 0 2)) v554 (p (l 12 0 2)) v408) (p z)
  (p z)) (d 219 1 v553 (d 12 0 (p (l 30 0 2)) v554 (p (l 12 0 2)) v12) (p z) (p z)) (p (l 6 0 2)) (p (l 43 0 7))) (d 6 0 (p (l
  24 0 2)) (d 219 1 v556 (d 12 0 (p (l 30 0 2)) v557 (p (l 12 0 2)) v12) (p z) (p z)) (p (l 6 0 2)) (p (b 219 1 u559 (b 12 0
  (l 30 0 2) u560 (l 12 0 2) u574) z z))) (p z) (p z)) (p z) (p z)) (p z) (p z)) (p z)) (p (g 22 1)) (p z) (p z)) (p (g 0 1))
  (p z) (p z))) (p z) (p z)) (p (l 242 0 6)) (d 244 2 (d 217 1 (p (l 259 0 6)) (d 0 0 (p (l 18 0 2)) (p (l 129 0 7)) (d 22 2
  (d 246 0 v580 (p (l 285 0 6)) (d 221 1 v584 (d 216 1 (d 219 1 (p (l 216 0 6)) (d 12 0 (p (l 30 0 2)) (p (l 215 0 7)) (d 218
  1 v394 (d 6 0 (p (l 24 0 2)) v391 (p (l 6 0 2)) v585) (p z) (p z)) (d 218 1 v411 (d 6 0 (p (l 24 0 2)) v409 (p (l 6 0 2))
  v585) (p z) (p z))) (p z) (p z)) (d 218 1 (d 6 0 (d 219 1 v587 (d 12 0 (p (l 30 0 2)) v588 (p (l 12 0 2)) v407) (p z) (p z))
  (d 219 1 v587 (d 12 0 (p (l 30 0 2)) v588 (p (l 12 0 2)) v409) (p z) (p z)) (p (l 6 0 2)) (p (l 43 0 7))) (d 6 0 (p (l 24 0
  2)) (d 219 1 v590 (d 12 0 (p (l 30 0 2)) v591 (p (l 12 0 2)) v409) (p z) (p z)) (p (l 6 0 2)) v593) (p z) (p z)) (p z) (p
  z)) (p z) (p z)) (p z)) (p (g 22 2)) (p z) (p z)) (d 22 1 (d 246 0 v580 (p (l 285 0 6)) (d 221 1 v584 (d 216 1 (d 219 1 (p
  (l 216 0 6)) (d 12 0 (p (l 30 0 2)) (p (l 215 0 7)) (d 218 1 v400 (d 6 0 (p (l 24 0 2)) v392 (p (l 6 0 2)) v585) (p z) (p
  z)) (d 218 1 v416 (d 6 0 (p (l 24 0 2)) v12 (p (l 6 0 2)) v585) (p z) (p z))) (p z) (p z)) (d 218 1 (d 6 0 (d 219 1 v587 (d
  12 0 (p (l 30 0 2)) v588 (p (l 12 0 2)) v408) (p z) (p z)) (d 219 1 v587 (d 12 0 (p (l 30 0 2)) v588 (p (l 12 0 2)) v12) (p
  z) (p z)) (p (l 6 0 2)) (p (l 43 0 7))) (d 6 0 (p (l 24 0 2)) (d 219 1 v590 (d 12 0 (p (l 30 0 2)) v591 (p (l 12 0 2)) v12)
  (p z) (p z)) (p (l 6 0 2)) v593) (p z) (p z)) (p z) (p z)) (p z) (p z)) (p z)) (p (g 22 1)) (p z) (p z))) (p z) (p z)) (p (g
  244 2)) (p z) (p z)) (p z))
def v595 : Tl :=
  (d 228 0 (d 246 0 (p (l 228 0 2)) (p u496) (d 250 2 (d 221 1 (p (l 251 0 4)) (d 6 0 (d 6 1 (d 7 2 (d 8 2 (d 9 2 (d 234 0 (p
  (b 216 1 (l 216 0 4) (b 12 0 (b 12 1 (b 240 0 (b 217 1 (l 223 0 4) (b 0 0 (l 18 0 2) (l 126 0 5) u497 u497) z z) (l 242 0 6)
  (b 217 1 (l 259 0 6) (b 0 0 (l 18 0 2) (l 129 0 7) u498 u498) z z) z) (l 30 0 2) z z) (b 240 0 (b 217 1 (l 223 0 4) (b 0 0
  (l 18 0 2) (l 126 0 5) u499 u499) z z) (l 242 0 6) (b 217 1 (l 259 0 6) (b 0 0 (l 18 0 2) (l 129 0 7) u500 u500) z z) z) (l
  12 0 2) (l 84 0 5)) z z)) (p (l 415 0 6)) (d 240 0 (d 217 1 (p (l 223 0 4)) (d 0 0 (p (l 18 0 2)) (p (l 126 0 5)) (d 216 1
  v501 (d 219 1 v503 (d 12 0 (p (l 30 0 2)) v504 (p (l 12 0 2)) v407) (p z) (p z)) (p z) (p z)) (d 216 1 v505 (d 219 1 v503 (d
  12 0 (p (l 30 0 2)) v504 (p (l 12 0 2)) v408) (p z) (p z)) (p z) (p z))) (p z) (p z)) (p (l 242 0 6)) (d 217 1 (p (l 259 0
  6)) (d 0 0 (p (l 18 0 2)) (p (l 129 0 7)) (d 216 1 v501 (d 219 1 v507 (d 12 0 (p (l 30 0 2)) v508 (p (l 12 0 2)) v407) (p z)
  (p z)) (p z) (p z)) (d 216 1 v505 (d 219 1 v507 (d 12 0 (p (l 30 0 2)) v508 (p (l 12 0 2)) v408) (p z) (p z)) (p z) (p z)))
  (p z) (p z)) (p z)) (p z)) (p (g 9 2)) (p z) (p z)) (p (g 8 2)) (p z) (p z)) (p (g 7 2)) (p z) (p z)) (p (l 24 0 2)) (p z)
  (p z)) (d 7 1 (d 8 1 (d 9 1 (d 234 0 (p (b 216 1 (l 216 0 4) (b 12 0 (b 12 1 (b 240 0 (b 217 1 (l 223 0 4) (b 0 0 (l 18 0 2)
  (l 126 0 5) u509 u509) z z) (l 242 0 6) (b 217 1 (l 259 0 6) (b 0 0 (l 18 0 2) (l 129 0 7) u510 u510) z z) z) (l 30 0 2) z
  z) (b 240 0 (b 217 1 (l 223 0 4) (b 0 0 (l 18 0 2) (l 126 0 5) u511 u511) z z) (l 242 0 6) (b 217 1 (l 259 0 6) (b 0 0 (l 18
  0 2) (l 129 0 7) u512 u512) z z) z) (l 12 0 2) (l 84 0 5)) z z)) (p (l 415 0 6)) (d 240 0 (d 217 1 (p (l 223 0 4)) (d 0 0 (p
  (l 18 0 2)) (p (l 126 0 5)) (d 216 1 v513 (d 218 1 v517 v517 (p z) (p z)) (p z) (p z)) (d 216 1 v518 (d 218 1 v519 v519 (p
  z) (p z)) (p z) (p z))) (p z) (p z)) (p (l 242 0 6)) (d 217 1 (p (l 259 0 6)) (d 0 0 (p (l 18 0 2)) (p (l 129 0 7)) (d 216 1
  v513 (d 218 1 v523 v523 (p z) (p z)) (p z) (p z)) (d 216 1 v518 (d 218 1 v524 v524 (p z) (p z)) (p z) (p z))) (p z) (p z))
  (p z)) (p z)) (p (g 9 1)) (p z) (p z)) (p (g 8 1)) (p z) (p z)) (p (g 7 1)) (p z) (p z)) (p (l 6 0 2)) (p (l 42 0 5))) (p z)
  (p z)) (p (g 250 2)) (p z) (p z)) (p z)) (p (l 372 0 6)) (d 232 2 (d 234 0 (p (b 216 1 (l 216 0 4) (b 12 0 (b 12 1 (b 14 2
  (b 15 2 (b 16 2 (b 240 0 (b 217 1 (l 223 0 4) (b 0 0 (l 18 0 2) (l 126 0 5) u527 u527) z z) (l 242 0 6) (b 217 1 (l 259 0 6)
  (b 0 0 (l 18 0 2) (l 129 0 7) u530 u530) z z) z) (g 16 2) z z) (g 15 2) z z) (g 14 2) z z) (l 30 0 2) z z) (b 14 1 (b 15 1
  (b 16 1 (b 240 0 (b 217 1 (l 223 0 4) (b 0 0 (l 18 0 2) (l 126 0 5) u533 u533) z z) (l 242 0 6) (b 217 1 (l 259 0 6) (b 0 0
  (l 18 0 2) (l 129 0 7) u536 u536) z z) z) (g 16 1) z z) (g 15 1) z z) (g 14 1) z z) (l 12 0 2) (l 84 0 5)) z z)) (p (l 415 0
  6)) (d 238 2 v594 (p (g 238 2)) (p z) (p z)) (p z)) (p (g 232 2)) (p z) (p z)) (p z))
def v596 : Tl := (h 1 .A 1 5 .A 3 5 .A 5 5)
def v597 : Tl := (h 1 .A 1 5 .A 3 4 .A 5 5)
def v598 : Tl := (h 1 .A 1 4 .A 3 5 .A 5 5)
def v599 : Tl := (h 1 .A 1 4 .A 3 4 .A 5 5)
def u600 : Ct := (r 5 10 [6, 0, 0, 0, 3, 13, 8, 12, 17, 0, 0, 0, 0, 0, 0, 0, 6, 0, 11, 6, 2, 4, 2, 6])
def v601 : Tl := (d 12 0 v596 v598 (p (l 12 0 2)) (p (l 86 0 7)))
def v602 : Tl := (p (r 5 10 [6, 0, 0, 0, 3, 14, 8, 12, 17, 0, 0, 1, 0, 0, 23, 0, 6, 0, 11, 6, 2, 5, 2, 6]))
def u603 : Ct := (r 5 10 [6, 0, 0, 0, 2, 13, 8, 0, 17, 0, 0, 0, 0, 0, 0, 0, 6, 0, 11, 6, 2, 4, 2, 6])
def v604 : Tl := (d 12 0 v597 v599 (p (l 12 0 2)) (p (l 86 0 7)))
def v605 : Tl := (p (r 5 10 [6, 0, 0, 0, 2, 14, 8, 0, 17, 0, 0, 1, 0, 0, 23, 0, 6, 0, 11, 6, 2, 5, 2, 6]))
def v606 : Tl := (d 219 1 v604 (d 12 0 (p (l 30 0 2)) v599 (p (l 12 0 2)) v605) (p z) (p z))
def u607 : Ct := (r 5 10 [6, 0, 0, 0, 8, 13, 8, 17, 17, 0, 0, 0, 0, 0, 0, 0, 6, 0, 11, 6, 4, 4, 2, 6])
def v608 : Tl := (p (b 219 1 (l 216 0 6) (b 12 0 (l 30 0 2) (l 215 0 7) u607 u607) z z))
def v609 : Tl := (p (r 5 10 [6, 0, 0, 0, 8, 14, 8, 17, 17, 0, 0, 1, 0, 0, 23, 0, 6, 0, 11, 6, 4, 5, 2, 6]))
def v610 : Tl := (h 1 .A 1 5 .A 3 5 .A 5 4)
def v611 : Tl := (h 1 .A 1 5 .A 3 4 .A 5 4)
def v612 : Tl := (h 1 .A 1 4 .A 3 5 .A 5 4)
def u613 : Ct := (r 5 10 [7, 0, 0, 0, 3, 13, 9, 12, 17, 0, 0, 0, 0, 0, 0, 11, 6, 0, 11, 6, 2, 4, 3, 6])
def v614 : Tl := (d 12 0 v610 v612 (p (l 12 0 2)) (p (l 86 0 7)))
def u615 : Ct := (r 5 10 [7, 0, 0, 0, 2, 13, 9, 0, 17, 0, 0, 0, 0, 0, 0, 11, 6, 0, 11, 6, 2, 4, 3, 6])
def v616 : Tl := (d 12 0 v611 v11 (p (l 12 0 2)) (p (l 86 0 7)))
def v617 : Tl := (d 219 1 v616 (d 12 0 (p (l 30 0 2)) v11 (p (l 12 0 2)) v605) (p z) (p z))
def v618 : Tl :=
  (d 219 1 v616 (d 12 0 (p (l 30 0 2)) v11 (p (l 12 0 2)) (p (r 5 10 [7, 0, 0, 0, 2, 14, 9, 0, 17, 0, 0, 1, 0, 0, 23, 11, 6,
  0, 11, 6, 2, 5, 3, 6]))) (p z) (p z))
def u619 : Ct := (r 5 10 [7, 0, 0, 0, 8, 13, 9, 17, 17, 0, 0, 0, 0, 0, 0, 11, 6, 0, 11, 6, 4, 4, 3, 6])
def v620 : Tl := (p (b 219 1 (l 216 0 6) (b 12 0 (l 30 0 2) (l 215 0 7) u619 u619) z z))
def v621 : Tl := (p (r 5 10 [7, 0, 0, 0, 8, 14, 9, 17, 17, 0, 0, 1, 0, 0, 23, 11, 6, 0, 11, 6, 4, 5, 3, 6]))
def v622 : Tl :=
  (d 0 0 (d 0 1 (d 0 2 (d 1 2 (d 2 2 (d 4 2 (d 228 0 (p u424) (p (l 372 0 6)) (d 234 0 (d 216 1 (p (l 216 0 4)) (d 12 0 (d 12
  1 (d 246 0 (d 218 1 (p (l 230 0 4)) (d 6 0 (p (l 24 0 2)) (p (l 168 0 5)) v596 v597) (p z) (p z)) (p (l 285 0 6)) (d 218 1
  (p (l 302 0 6)) (d 6 0 (p (l 24 0 2)) (p (l 172 0 7)) v596 v597) (p z) (p z)) (p z)) (p (l 30 0 2)) (p z) (p z)) (d 246 0 (d
  218 1 (p (l 230 0 4)) (d 6 0 (p (l 24 0 2)) (p (l 168 0 5)) v598 v599) (p z) (p z)) (p (l 285 0 6)) (d 218 1 (p (l 302 0 6))
  (d 6 0 (p (l 24 0 2)) (p (l 172 0 7)) v598 v599) (p z) (p z)) (p z)) (p (l 12 0 2)) (p (l 84 0 5))) (p z) (p z)) (p (l 415 0
  6)) (d 246 0 (d 218 1 (p (l 230 0 4)) (d 6 0 (p (l 24 0 2)) (p (l 168 0 5)) (d 216 1 (p (b 219 1 (l 216 0 6) (b 12 0 (l 30 0
  2) (l 215 0 7) u600 u600) z z)) (d 219 1 v601 (d 12 0 (p (l 30 0 2)) v598 (p (l 12 0 2)) v602) (p z) (p z)) (p z) (p z)) (d
  216 1 (p (b 219 1 (l 216 0 6) (b 12 0 (l 30 0 2) (l 215 0 7) u603 u603) z z)) v606 (p z) (p z))) (p z) (p z)) (p (l 285 0
  6)) (d 218 1 (p (l 302 0 6)) (d 6 0 (p (l 24 0 2)) (p (l 172 0 7)) (d 216 1 v608 (d 219 1 v601 (d 12 0 (p (l 30 0 2)) v598
  (p (l 12 0 2)) v609) (p z) (p z)) (p z) (p z)) (d 216 1 v608 (d 219 1 v604 (d 12 0 (p (l 30 0 2)) v599 (p (l 12 0 2)) v609)
  (p z) (p z)) (p z) (p z))) (p z) (p z)) (p z)) (p z)) (p z)) (p (g 4 2)) (p z) (p z)) (p (g 2 2)) (p z) (p z)) (p (g 1 2))
  (p z) (p z)) (p (g 0 2)) (p z) (p z)) (p (l 18 0 2)) (p z) (p z)) (d 0 1 (d 1 1 (d 2 1 (d 4 1 (d 228 0 (p u424) (p (l 372 0
  6)) (d 234 0 (d 216 1 (p (l 216 0 4)) (d 12 0 (d 12 1 (d 246 0 (d 218 1 (p (l 230 0 4)) (d 6 0 (p (l 24 0 2)) (p (l 168 0
  5)) v610 v611) (p z) (p z)) (p (l 285 0 6)) (d 218 1 (p (l 302 0 6)) (d 6 0 (p (l 24 0 2)) (p (l 172 0 7)) v610 v611) (p z)
  (p z)) (p z)) (p (l 30 0 2)) (p z) (p z)) (d 246 0 (d 218 1 (p (l 230 0 4)) (d 6 0 (p (l 24 0 2)) (p (l 168 0 5)) v612 v11)
  (p z) (p z)) (p (l 285 0 6)) (d 218 1 (p (l 302 0 6)) (d 6 0 (p (l 24 0 2)) (p (l 172 0 7)) v612 v11) (p z) (p z)) (p z)) (p
  (l 12 0 2)) (p (l 84 0 5))) (p z) (p z)) (p (l 415 0 6)) (d 246 0 (d 218 1 (p (l 230 0 4)) (d 6 0 (p (l 24 0 2)) (p (l 168 0
  5)) (d 216 1 (p (b 219 1 (l 216 0 6) (b 12 0 (l 30 0 2) (l 215 0 7) u613 u613) z z)) (d 217 1 (d 219 1 v614 (d 12 0 (p (l 30
  0 2)) v612 (p (l 12 0 2)) v602) (p z) (p z)) (d 219 1 v614 (d 12 0 (p (l 30 0 2)) v612 (p (l 12 0 2)) (p (r 5 10 [7, 0, 0,
  0, 3, 14, 9, 12, 17, 0, 0, 1, 0, 0, 23, 11, 6, 0, 11, 6, 2, 5, 3, 6]))) (p z) (p z)) (p z) (p z)) (p z) (p z)) (d 216 1 (p
  (b 219 1 (l 216 0 6) (b 12 0 (l 30 0 2) (l 215 0 7) u615 u615) z z)) (d 217 1 v617 v618 (p z) (p z)) (p z) (p z))) (p z) (p
  z)) (p (l 285 0 6)) (d 218 1 (p (l 302 0 6)) (d 6 0 (p (l 24 0 2)) (p (l 172 0 7)) (d 216 1 v620 (d 217 1 (d 219 1 v614 (d
  12 0 (p (l 30 0 2)) v612 (p (l 12 0 2)) v609) (p z) (p z)) (d 219 1 v614 (d 12 0 (p (l 30 0 2)) v612 (p (l 12 0 2)) v621) (p
  z) (p z)) (p z) (p z)) (p z) (p z)) (d 216 1 v620 (d 217 1 (d 219 1 v616 (d 12 0 (p (l 30 0 2)) v11 (p (l 12 0 2)) v609) (p
  z) (p z)) (d 219 1 v616 (d 12 0 (p (l 30 0 2)) v11 (p (l 12 0 2)) v621) (p z) (p z)) (p z) (p z)) (p z) (p z))) (p z) (p z))
  (p z)) (p z)) (p z)) (p (g 4 1)) (p z) (p z)) (p (g 2 1)) (p z) (p z)) (p (g 1 1)) (p z) (p z)) (p (g 0 1)) (p z) (p z)) (p
  (l 0 0 2)) (p (l 0 0 5)))
def u623 : Ct := (r 5 (-5) [0, 0, 3, 0, 6, 0, 0, 0, 0, 0, 8, 12, 6, 0, 6, 0, 0, 0, 2, 2, 2, 6, 11, 6])
def u624 : Ct := (r 5 (-5) [0, 0, 3, 0, 8, 0, 0, 2, 0, 0, 10, 12, 6, 0, 6, 0, 1, 0, 2, 2, 4, 6, 11, 6])
def v625 : Tl := (d 0 0 v596 v610 (p (l 0 0 2)) (p (l 0 0 7)))
def v626 : Tl := (p (r 5 (-5) [0, 0, 3, 14, 6, 0, 17, 0, 0, 1, 8, 12, 23, 0, 6, 0, 0, 0, 2, 5, 2, 6, 11, 6]))
def v627 : Tl := (d 0 0 v597 v611 (p (l 0 0 2)) (p (l 0 0 7)))
def v628 : Tl := (p (r 5 (-5) [0, 0, 3, 14, 8, 0, 17, 2, 0, 1, 10, 12, 23, 0, 6, 0, 1, 0, 2, 5, 4, 6, 11, 6]))
def u629 : Ct := (r 5 (-5) [0, 0, 2, 0, 6, 0, 0, 0, 0, 0, 8, 0, 6, 0, 6, 0, 0, 0, 2, 2, 2, 6, 11, 6])
def u630 : Ct := (r 5 (-5) [0, 0, 2, 0, 8, 0, 0, 2, 0, 0, 10, 0, 6, 0, 6, 0, 1, 0, 2, 2, 4, 6, 11, 6])
def v631 : Tl := (d 0 0 v598 v612 (p (l 0 0 2)) (p (l 0 0 7)))
def v632 : Tl := (p (r 5 (-5) [0, 0, 2, 14, 6, 0, 17, 0, 0, 1, 8, 0, 23, 0, 6, 0, 0, 0, 2, 5, 2, 6, 11, 6]))
def v633 : Tl := (d 0 0 v599 v11 (p (l 0 0 2)) (p (l 0 0 7)))
def v634 : Tl := (p (r 5 (-5) [0, 0, 2, 14, 8, 0, 17, 2, 0, 1, 10, 0, 23, 0, 6, 0, 1, 0, 2, 5, 4, 6, 11, 6]))
def u635 : Ct := (r 5 (-5) [0, 0, 8, 0, 6, 0, 0, 0, 0, 0, 8, 17, 6, 0, 6, 0, 0, 0, 4, 2, 2, 6, 11, 6])
def u636 : Ct :=
  (b 216 1 u562 (b 219 1 (b 12 0 u635 u635 (l 12 0 2) (l 86 0 7)) (b 12 0 (l 30 0 2) (r 5 (-5) [0, 0, 9, 0, 6, 0, 0, 0, 0, 0,
  8, 17, 6, 0, 6, 0, 0, 13, 5, 2, 2, 6, 11, 6]) (l 12 0 2) u563) z z) z z)
def u637 : Ct := (r 5 (-5) [0, 0, 8, 0, 8, 0, 0, 2, 0, 0, 10, 17, 6, 0, 6, 0, 1, 0, 4, 2, 4, 6, 11, 6])
def u638 : Ct :=
  (b 216 1 u568 (b 219 1 (b 12 0 u637 u637 (l 12 0 2) (l 86 0 7)) (b 12 0 (l 30 0 2) (r 5 (-5) [0, 0, 9, 0, 8, 0, 0, 2, 0, 0,
  10, 17, 6, 0, 6, 0, 1, 13, 5, 2, 4, 6, 11, 6]) (l 12 0 2) u569) z z) z z)
def u639 : Ct := (r 5 10 [8, 0, 0, 0, 3, 13, 10, 12, 17, 2, 0, 0, 1, 0, 0, 0, 6, 0, 11, 6, 2, 4, 4, 6])
def u640 : Ct := (r 10 5 [0, 0, 0, 9, 0, 8, 17, 0, 2, 0, 0, 10, 13, 0, 0, 6, 0, 1, 6, 5, 2, 4, 6, 11])
def u641 : Ct :=
  (b 217 1 (b 0 0 u639 u639 (l 0 0 2) (l 0 0 7)) (b 0 0 (l 18 0 2) (r 5 10 [9, 0, 0, 0, 3, 13, 11, 12, 17, 2, 0, 0, 2, 0, 0,
  13, 6, 0, 11, 6, 2, 4, 5, 6]) (l 0 0 2) u640) z z)
def v642 : Tl := (p (r 5 10 [8, 0, 0, 0, 3, 14, 10, 12, 17, 2, 0, 1, 1, 0, 23, 0, 6, 0, 11, 6, 2, 5, 4, 6]))
def u643 : Ct := (r 5 (-5) [0, 0, 8, 14, 6, 0, 17, 0, 0, 1, 8, 17, 23, 0, 6, 0, 0, 0, 4, 5, 2, 6, 11, 6])
def v644 : Tl :=
  (p (b 219 1 (b 12 0 u643 u643 (l 12 0 2) (l 86 0 7)) (b 12 0 (l 30 0 2) (r 5 (-5) [0, 0, 9, 14, 6, 0, 17, 0, 0, 1, 8, 17,
  23, 0, 6, 0, 0, 13, 5, 5, 2, 6, 11, 6]) (l 12 0 2) (r 10 5 [0, 0, 0, 9, 0, 9, 17, 0, 2, 0, 0, 11, 13, 0, 13, 6, 0, 2, 6, 5,
  2, 5, 6, 11])) z z))
def u645 : Ct := (r 5 10 [8, 0, 0, 0, 2, 13, 10, 0, 17, 2, 0, 0, 1, 0, 0, 0, 6, 0, 11, 6, 2, 4, 4, 6])
def u646 : Ct := (b 0 0 u645 u645 (l 0 0 2) (l 0 0 7))
def u647 : Ct := (r 5 10 [9, 0, 0, 0, 2, 13, 11, 0, 17, 2, 0, 0, 2, 0, 0, 13, 6, 0, 11, 6, 2, 4, 5, 6])
def u648 : Ct := (b 217 1 u646 (b 0 0 (l 18 0 2) u647 (l 0 0 2) u640) z z)
def v649 : Tl := (p (r 5 10 [8, 0, 0, 0, 2, 14, 10, 0, 17, 2, 0, 1, 1, 0, 23, 0, 6, 0, 11, 6, 2, 5, 4, 6]))
def v650 : Tl := (d 219 1 v604 (d 12 0 (p (l 30 0 2)) v599 (p (l 12 0 2)) v649) (p z) (p z))
def v651 : Tl := (d 219 1 v616 (d 12 0 (p (l 30 0 2)) v11 (p (l 12 0 2)) v649) (p z) (p z))
def v652 : Tl :=
  (d 219 1 v616 (d 12 0 (p (l 30 0 2)) v11 (p (l 12 0 2)) (p (r 5 10 [9, 0, 0, 0, 2, 14, 11, 0, 17, 2, 0, 1, 2, 0, 23, 13, 6,
  0, 11, 6, 2, 5, 5, 6]))) (p z) (p z))
def u653 : Ct := (r 5 10 [8, 0, 0, 0, 8, 13, 10, 17, 17, 2, 0, 0, 1, 0, 0, 0, 6, 0, 11, 6, 4, 4, 4, 6])
def u654 : Ct :=
  (b 217 1 (b 0 0 u653 u653 (l 0 0 2) (l 0 0 7)) (b 0 0 (l 18 0 2) (r 5 10 [9, 0, 0, 0, 8, 13, 11, 17, 17, 2, 0, 0, 2, 0, 0,
  13, 6, 0, 11, 6, 4, 4, 5, 6]) (l 0 0 2) (r 10 5 [0, 0, 0, 9, 13, 8, 17, 17, 2, 0, 0, 10, 13, 0, 0, 6, 0, 1, 6, 5, 4, 4, 6,
  11])) z z)
def v655 : Tl := (p (b 219 1 (l 216 0 6) (b 12 0 (l 30 0 2) (l 215 0 7) u654 u654) z z))
def v656 : Tl := (p (r 5 10 [8, 0, 0, 0, 8, 14, 10, 17, 17, 2, 0, 1, 1, 0, 23, 0, 6, 0, 11, 6, 4, 5, 4, 6]))
def v657 : Tl := (p (r 5 10 [9, 0, 0, 0, 8, 14, 11, 17, 17, 2, 0, 1, 2, 0, 23, 13, 6, 0, 11, 6, 4, 5, 5, 6]))
def u658 : Ct := (r 5 (-5) [0, 0, 8, 14, 8, 0, 17, 2, 0, 1, 10, 17, 23, 0, 6, 0, 1, 0, 4, 5, 4, 6, 11, 6])
def v659 : Tl :=
  (p (b 219 1 (b 12 0 u658 u658 (l 12 0 2) (l 86 0 7)) (b 12 0 (l 30 0 2) (r 5 (-5) [0, 0, 9, 14, 8, 0, 17, 2, 0, 1, 10, 17,
  23, 0, 6, 0, 1, 13, 5, 5, 4, 6, 11, 6]) (l 12 0 2) (r 10 5 [0, 0, 0, 9, 13, 9, 17, 17, 2, 0, 0, 11, 13, 0, 13, 6, 0, 2, 6,
  5, 4, 5, 6, 11])) z z))
def v660 : Tl :=
  (d 234 0 (d 216 1 (p (l 216 0 4)) (d 12 0 (d 12 1 (d 14 2 (d 15 2 (d 16 2 (d 240 0 (p (b 217 1 (l 223 0 4) (b 0 0 (l 18 0 2)
  (l 126 0 5) (l 0 0 2) (b 246 0 (b 218 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) u623 u623) z z) (l 285 0 6) (b 218 1 (l
  302 0 6) (b 6 0 (l 24 0 2) (l 172 0 7) u624 u624) z z) z)) z z)) (p (l 242 0 6)) (d 246 0 (d 218 1 (p (l 230 0 4)) (d 6 0 (p
  (l 24 0 2)) (p (l 168 0 5)) (d 217 1 v625 (d 0 0 (p (l 18 0 2)) v610 (p (l 0 0 2)) v626) (p z) (p z)) (d 217 1 v627 (d 0 0
  (p (l 18 0 2)) v611 (p (l 0 0 2)) v626) (p z) (p z))) (p z) (p z)) (p (l 285 0 6)) (d 218 1 (p (l 302 0 6)) (d 6 0 (p (l 24
  0 2)) (p (l 172 0 7)) (d 217 1 v625 (d 0 0 (p (l 18 0 2)) v610 (p (l 0 0 2)) v628) (p z) (p z)) (d 217 1 v627 (d 0 0 (p (l
  18 0 2)) v611 (p (l 0 0 2)) v628) (p z) (p z))) (p z) (p z)) (p z)) (p z)) (p (g 16 2)) (p z) (p z)) (p (g 15 2)) (p z) (p
  z)) (p (g 14 2)) (p z) (p z)) (p (l 30 0 2)) (p z) (p z)) (d 14 1 (d 15 1 (d 16 1 (d 240 0 (p (b 217 1 (l 223 0 4) (b 0 0 (l
  18 0 2) (l 126 0 5) (l 0 0 2) (b 246 0 (b 218 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) u629 u629) z z) (l 285 0 6) (b 218
  1 (l 302 0 6) (b 6 0 (l 24 0 2) (l 172 0 7) u630 u630) z z) z)) z z)) (p (l 242 0 6)) (d 246 0 (d 218 1 (p (l 230 0 4)) (d 6
  0 (p (l 24 0 2)) (p (l 168 0 5)) (d 217 1 v631 (d 0 0 (p (l 18 0 2)) v612 (p (l 0 0 2)) v632) (p z) (p z)) (d 217 1 v633 (d
  0 0 (p (l 18 0 2)) v11 (p (l 0 0 2)) v632) (p z) (p z))) (p z) (p z)) (p (l 285 0 6)) (d 218 1 (p (l 302 0 6)) (d 6 0 (p (l
  24 0 2)) (p (l 172 0 7)) (d 217 1 v631 (d 0 0 (p (l 18 0 2)) v612 (p (l 0 0 2)) v634) (p z) (p z)) (d 217 1 v633 (d 0 0 (p
  (l 18 0 2)) v11 (p (l 0 0 2)) v634) (p z) (p z))) (p z) (p z)) (p z)) (p z)) (p (g 16 1)) (p z) (p z)) (p (g 15 1)) (p z) (p
  z)) (p (g 14 1)) (p z) (p z)) (p (l 12 0 2)) (p (l 84 0 5))) (p z) (p z)) (p (l 415 0 6)) (d 239 2 (d 240 0 (p (b 217 1 (l
  223 0 4) (b 0 0 (l 18 0 2) (l 126 0 5) (l 0 0 2) (b 0 1 (b 22 1 (b 246 0 (b 218 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5)
  u636 u636) z z) (l 285 0 6) (b 218 1 (l 302 0 6) (b 6 0 (l 24 0 2) (l 172 0 7) u638 u638) z z) z) (g 22 1) z z) (g 0 1) z
  z)) z z)) (p (l 242 0 6)) (d 245 2 (d 246 0 (d 218 1 (p (l 230 0 4)) (d 6 0 (p (l 24 0 2)) (p (l 168 0 5)) (d 28 2 (d 216 1
  (p (b 219 1 (l 216 0 6) (b 12 0 (l 30 0 2) (l 215 0 7) u641 u641) z z)) (d 217 1 (d 0 0 (d 219 1 v601 (d 12 0 (p (l 30 0 2))
  v598 (p (l 12 0 2)) v642) (p z) (p z)) (d 219 1 v614 (d 12 0 (p (l 30 0 2)) v612 (p (l 12 0 2)) v642) (p z) (p z)) (p (l 0 0
  2)) (p (l 0 0 7))) (d 0 0 (p (l 18 0 2)) (d 219 1 v614 (d 12 0 (p (l 30 0 2)) v612 (p (l 12 0 2)) (p (r 5 10 [9, 0, 0, 0, 3,
  14, 11, 12, 17, 2, 0, 1, 2, 0, 23, 13, 6, 0, 11, 6, 2, 5, 5, 6]))) (p z) (p z)) (p (l 0 0 2)) v644) (p z) (p z)) (p z) (p
  z)) (p (g 28 2)) (p z) (p z)) (d 28 1 (d 216 1 (p (b 219 1 (l 216 0 6) (b 12 0 (l 30 0 2) (l 215 0 7) u648 u648) z z)) (d
  217 1 (d 0 0 v650 v651 (p (l 0 0 2)) (p (l 0 0 7))) (d 0 0 (p (l 18 0 2)) v652 (p (l 0 0 2)) v644) (p z) (p z)) (p z) (p z))
  (p (g 28 1)) (p z) (p z))) (p z) (p z)) (p (l 285 0 6)) (d 251 2 (d 218 1 (p (l 302 0 6)) (d 6 0 (p (l 24 0 2)) (p (l 172 0
  7)) (d 216 1 v655 (d 217 1 (d 0 0 (d 219 1 v601 (d 12 0 (p (l 30 0 2)) v598 (p (l 12 0 2)) v656) (p z) (p z)) (d 219 1 v614
  (d 12 0 (p (l 30 0 2)) v612 (p (l 12 0 2)) v656) (p z) (p z)) (p (l 0 0 2)) (p (l 0 0 7))) (d 0 0 (p (l 18 0 2)) (d 219 1
  v614 (d 12 0 (p (l 30 0 2)) v612 (p (l 12 0 2)) v657) (p z) (p z)) (p (l 0 0 2)) v659) (p z) (p z)) (p z) (p z)) (d 216 1
  v655 (d 217 1 (d 0 0 (d 219 1 v604 (d 12 0 (p (l 30 0 2)) v599 (p (l 12 0 2)) v656) (p z) (p z)) (d 219 1 v616 (d 12 0 (p (l
  30 0 2)) v11 (p (l 12 0 2)) v656) (p z) (p z)) (p (l 0 0 2)) (p (l 0 0 7))) (d 0 0 (p (l 18 0 2)) (d 219 1 v616 (d 12 0 (p
  (l 30 0 2)) v11 (p (l 12 0 2)) v657) (p z) (p z)) (p (l 0 0 2)) v659) (p z) (p z)) (p z) (p z))) (p z) (p z)) (p (g 251 2))
  (p z) (p z)) (p z)) (p (g 245 2)) (p z) (p z)) (p z)) (p (g 239 2)) (p z) (p z)) (p z))
def u661 : Ct := (r (-5) 5 [0, 8, 0, 0, 0, 8, 0, 10, 17, 0, 2, 0, 0, 1, 0, 0, 0, 6, 6, 11, 6, 4, 2, 4])
def u662 : Ct :=
  (b 218 1 (b 6 0 u661 u661 (l 6 0 2) (l 43 0 7)) (b 6 0 (l 24 0 2) (r (-5) 5 [0, 9, 0, 0, 0, 8, 0, 11, 17, 0, 2, 0, 0, 2, 0,
  0, 13, 6, 6, 11, 6, 4, 2, 5]) (l 6 0 2) (r 5 10 [6, 0, 0, 0, 9, 13, 8, 17, 17, 0, 0, 0, 0, 13, 0, 0, 6, 0, 11, 6, 5, 4, 2,
  6])) z z)
def u663 : Ct :=
  (b 228 0 (b 246 0 (l 228 0 2) (l 285 0 6) (b 6 0 (b 6 1 (r (-5) 5 [0, 6, 0, 0, 0, 8, 0, 8, 17, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6,
  11, 6, 4, 2, 2]) (l 24 0 2) z z) (r (-5) 5 [0, 7, 0, 0, 0, 8, 0, 9, 17, 0, 0, 0, 0, 0, 0, 0, 11, 6, 6, 11, 6, 4, 2, 3]) (l 6
  0 2) (l 42 0 5)) z) (l 372 0 6) (b 246 0 (b 218 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (l 6 0 2) u603) z z) (l 285 0 6)
  u662 z) z)
def u664 : Ct := (r (-5) 5 [0, 8, 0, 0, 0, 8, 0, 10, 17, 0, 2, 0, 0, 1, 0, 6, 0, 6, 6, 11, 6, 4, 2, 4])
def u665 : Ct :=
  (b 228 0 (b 246 0 (l 228 0 2) (l 285 0 6) (b 6 0 (b 6 1 (r (-5) 5 [0, 6, 0, 0, 0, 8, 0, 8, 17, 0, 0, 0, 0, 0, 0, 6, 0, 6, 6,
  11, 6, 4, 2, 2]) (l 24 0 2) z z) (r (-5) 5 [0, 7, 0, 0, 0, 8, 0, 9, 17, 0, 0, 0, 0, 0, 0, 6, 11, 6, 6, 11, 6, 4, 2, 3]) (l 6
  0 2) (l 42 0 5)) z) (l 372 0 6) (b 246 0 (b 218 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (l 6 0 2) u615) z z) (l 285 0 6)
  (b 217 1 u662 (b 218 1 (b 6 0 u664 u664 (l 6 0 2) (l 43 0 7)) (b 6 0 (l 24 0 2) (r (-5) 5 [0, 9, 0, 0, 0, 8, 0, 11, 17, 0,
  2, 0, 0, 2, 0, 6, 13, 6, 6, 11, 6, 4, 2, 5]) (l 6 0 2) (r 5 10 [7, 0, 0, 0, 9, 13, 9, 17, 17, 0, 0, 0, 0, 13, 0, 11, 6, 0,
  11, 6, 5, 4, 3, 6])) z z) z z) z) z)
def u666 : Ct := (r (-5) 5 [13, 6, 0, 0, 0, 8, 0, 8, 17, 17, 0, 0, 0, 0, 0, 0, 0, 6, 6, 11, 6, 4, 4, 2])
def v667 : Tl := (p (b 0 0 u666 u666 (l 0 0 2) (l 0 0 7)))
def v668 : Tl := (p (r (-5) 5 [14, 6, 0, 0, 0, 8, 1, 8, 17, 17, 0, 0, 0, 0, 0, 23, 0, 6, 6, 11, 6, 4, 5, 2]))
def u669 : Ct := (r (-5) 5 [13, 7, 0, 0, 0, 8, 0, 9, 17, 17, 0, 0, 0, 0, 0, 0, 11, 6, 6, 11, 6, 4, 4, 3])
def v670 : Tl := (p (b 0 0 u669 u669 (l 0 0 2) (l 0 0 7)))
def v671 : Tl := (p (r (-5) 5 [14, 7, 0, 0, 0, 8, 1, 9, 17, 17, 0, 0, 0, 0, 0, 23, 11, 6, 6, 11, 6, 4, 5, 3]))
def v672 : Tl := (p (b 218 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (l 6 0 2) u565) z z))
def v673 : Tl :=
  (p (b 218 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (l 6 0 2) (b 217 1 u646 (b 0 0 (l 18 0 2) u647 (l 0 0 2) (r 10 5 [0,
  0, 0, 9, 0, 8, 17, 0, 2, 0, 0, 10, 13, 6, 0, 6, 0, 1, 6, 5, 2, 4, 6, 11])) z z)) z z))
def u674 : Ct := (r (-5) 5 [13, 8, 0, 0, 0, 8, 0, 10, 17, 17, 2, 0, 0, 1, 0, 0, 0, 6, 6, 11, 6, 4, 4, 4])
def u675 : Ct :=
  (b 218 1 (b 6 0 u674 u674 (l 6 0 2) (l 43 0 7)) (b 6 0 (l 24 0 2) (r (-5) 5 [13, 9, 0, 0, 0, 8, 0, 11, 17, 17, 2, 0, 0, 2,
  0, 0, 13, 6, 6, 11, 6, 4, 4, 5]) (l 6 0 2) (r 5 10 [8, 0, 0, 0, 9, 13, 10, 17, 17, 2, 0, 0, 1, 13, 0, 0, 6, 0, 11, 6, 5, 4,
  4, 6])) z z)
def v676 : Tl := (p (b 0 0 u675 u675 (l 0 0 2) (l 0 0 7)))
def u677 : Ct := (r (-5) 5 [14, 8, 0, 0, 0, 8, 1, 10, 17, 17, 2, 0, 0, 1, 0, 23, 0, 6, 6, 11, 6, 4, 5, 4])
def v678 : Tl :=
  (p (b 218 1 (b 6 0 u677 u677 (l 6 0 2) (l 43 0 7)) (b 6 0 (l 24 0 2) (r (-5) 5 [14, 9, 0, 0, 0, 8, 1, 11, 17, 17, 2, 0, 0,
  2, 0, 23, 13, 6, 6, 11, 6, 4, 5, 5]) (l 6 0 2) (r 5 10 [9, 0, 0, 0, 9, 13, 11, 17, 17, 2, 0, 0, 2, 13, 0, 13, 6, 0, 11, 6,
  5, 4, 5, 6])) z z))
def v679 : Tl := (p (r 10 5 [0, 0, 0, 9, 14, 8, 17, 17, 2, 0, 1, 10, 13, 23, 0, 6, 0, 1, 6, 5, 5, 4, 6, 11]))
def v680 : Tl :=
  (d 222 0 (p (b 234 0 (l 216 0 4) u387 (b 234 2 (b 240 0 (l 222 0 2) (l 242 0 6) (b 219 1 (l 216 0 6) (b 240 2 (b 0 0 (b 0 1
  (b 0 2 (b 1 2 (b 4 2 (b 12 0 (l 30 0 2) (l 215 0 7) u663 u663) (g 4 2) z z) (g 1 2) z z) (g 0 2) z z) (l 18 0 2) z z) (b 0 1
  (b 1 1 (b 4 1 (b 12 0 (l 30 0 2) (l 215 0 7) u665 u665) (g 4 1) z z) (g 1 1) z z) (g 0 1) z z) (l 0 0 2) (l 0 0 5)) (g 240
  2) z z) z z) z) (g 234 2) z z) z)) (p (l 335 0 6)) (d 222 2 (d 228 0 (d 234 0 (p (l 216 0 4)) (p u387) (d 234 2 (d 219 1 (p
  (l 216 0 6)) (d 12 0 (p (l 30 0 2)) (p (l 215 0 7)) (d 31 2 (d 12 2 (d 246 0 (p (l 228 0 2)) (p (l 285 0 6)) (d 34 2 (d 6 0
  (d 6 1 (d 240 0 (d 217 1 (p (l 223 0 4)) v456 (p z) (p z)) (p (l 242 0 6)) (d 217 1 v667 (d 0 0 (p (l 18 0 2)) v668 (p (l 0
  0 2)) v390) (p z) (p z)) (p z)) (p (l 24 0 2)) (p z) (p z)) (d 240 0 (d 217 1 (p (l 223 0 4)) v458 (p z) (p z)) (p (l 242 0
  6)) (d 217 1 v670 (d 0 0 (p (l 18 0 2)) v671 (p (l 0 0 2)) v392) (p z) (p z)) (p z)) (p (l 6 0 2)) (p (l 42 0 5))) (p (g 34
  2)) (p z) (p z)) (p z)) (p (g 12 2)) (p z) (p z)) (p (g 31 2)) (p z) (p z)) (d 31 1 (d 12 1 (d 246 0 (p (l 228 0 2)) (p (l
  285 0 6)) (d 34 1 (d 6 0 (d 6 1 (d 240 0 (d 217 1 (p (l 223 0 4)) v477 (p z) (p z)) (p (l 242 0 6)) (d 217 1 v667 (d 0 0 (p
  (l 18 0 2)) v668 (p (l 0 0 2)) v408) (p z) (p z)) (p z)) (p (l 24 0 2)) (p z) (p z)) (d 240 0 (d 217 1 (p (l 223 0 4)) v480
  (p z) (p z)) (p (l 242 0 6)) (d 217 1 v670 (d 0 0 (p (l 18 0 2)) v671 (p (l 0 0 2)) v12) (p z) (p z)) (p z)) (p (l 6 0 2))
  (p (l 42 0 5))) (p (g 34 1)) (p z) (p z)) (p z)) (p (g 12 1)) (p z) (p z)) (p (g 31 1)) (p z) (p z))) (p z) (p z)) (p (g 234
  2)) (p z) (p z)) (p z)) (p (l 372 0 6)) (d 228 2 (d 234 0 (p (l 216 0 4)) (p (l 415 0 6)) (d 234 2 (d 219 1 (p (l 216 0 6))
  (d 12 0 (p (l 30 0 2)) (p (l 215 0 7)) (d 12 2 (d 34 2 (d 240 0 (d 217 1 (p (l 223 0 4)) (d 0 0 (p (l 18 0 2)) (p (l 126 0
  5)) (p (l 0 0 2)) (d 246 0 v672 (p (l 285 0 6)) v572 (p z))) (p z) (p z)) (p (l 242 0 6)) (d 246 0 v673 (p (l 285 0 6)) (d
  217 1 v676 (d 0 0 (p (l 18 0 2)) v678 (p (l 0 0 2)) (d 218 1 v400 (d 6 0 (p (l 24 0 2)) v392 (p (l 6 0 2)) v679) (p z) (p
  z))) (p z) (p z)) (p z)) (p z)) (p (g 34 2)) (p z) (p z)) (p (g 12 2)) (p z) (p z)) (d 12 1 (d 34 1 (d 240 0 (d 217 1 (p (l
  223 0 4)) (d 0 0 (p (l 18 0 2)) (p (l 126 0 5)) (p (l 0 0 2)) (d 246 0 v672 (p (l 285 0 6)) v573 (p z))) (p z) (p z)) (p (l
  242 0 6)) (d 246 0 v673 (p (l 285 0 6)) (d 217 1 v676 (d 0 0 (p (l 18 0 2)) v678 (p (l 0 0 2)) (d 218 1 v416 (d 6 0 (p (l 24
  0 2)) v12 (p (l 6 0 2)) v679) (p z) (p z))) (p z) (p z)) (p z)) (p z)) (p (g 34 1)) (p z) (p z)) (p (g 12 1)) (p z) (p z)))
  (p z) (p z)) (p (g 234 2)) (p z) (p z)) (p z)) (p (g 228 2)) (p z) (p z)) (p z)) (p (g 222 2)) (p z) (p z)) (p z))
def u681 : Ct := (r (-10) (-5) [3, 0, 8, 0, 0, 0, 0, 0, 10, 12, 0, 2, 6, 0, 1, 0, 0, 0, 4, 6, 11, 6, 2, 2])
def u682 : Ct := (r (-5) 5 [0, 6, 0, 0, 0, 9, 0, 8, 17, 0, 0, 0, 0, 0, 13, 0, 0, 6, 6, 11, 6, 5, 2, 2])
def u683 : Ct :=
  (b 219 1 (b 12 0 u681 u681 (l 12 0 2) (l 86 0 7)) (b 12 0 (l 30 0 2) (r (-10) (-5) [3, 0, 9, 0, 0, 0, 0, 0, 11, 12, 0, 2, 6,
  0, 2, 0, 0, 13, 5, 6, 11, 6, 2, 2]) (l 12 0 2) u682) z z)
def u684 : Ct := (r (-10) (-5) [3, 0, 8, 0, 0, 0, 0, 0, 10, 12, 0, 2, 6, 0, 1, 0, 6, 0, 4, 6, 11, 6, 2, 2])
def u685 : Ct := (r (-5) 5 [0, 7, 0, 0, 0, 9, 0, 9, 17, 0, 0, 0, 0, 0, 13, 0, 11, 6, 6, 11, 6, 5, 2, 3])
def v686 : Tl := (d 218 1 (p (l 230 0 4)) (d 6 0 (p (l 24 0 2)) (p (l 168 0 5)) (p (l 6 0 2)) v597) (p z) (p z))
def u687 : Ct := (r (-10) (-5) [3, 13, 6, 0, 0, 0, 0, 0, 8, 12, 17, 0, 6, 0, 0, 0, 0, 0, 2, 6, 11, 6, 2, 4])
def v688 : Tl := (d 218 1 (p (l 230 0 4)) (d 6 0 (p (l 24 0 2)) (p (l 168 0 5)) (p (l 6 0 2)) v599) (p z) (p z))
def u689 : Ct := (r (-10) (-5) [3, 13, 7, 0, 0, 0, 0, 0, 9, 12, 17, 0, 6, 0, 0, 0, 0, 11, 3, 6, 11, 6, 2, 4])
def u690 : Ct := (r (-10) (-5) [3, 13, 8, 0, 0, 0, 0, 0, 10, 12, 17, 2, 6, 0, 1, 0, 0, 0, 4, 6, 11, 6, 2, 4])
def u691 : Ct := (r (-5) 5 [0, 8, 0, 0, 0, 9, 0, 10, 17, 0, 2, 0, 0, 1, 13, 0, 0, 6, 6, 11, 6, 5, 2, 4])
def u692 : Ct :=
  (b 219 1 (b 12 0 u690 u690 (l 12 0 2) (l 86 0 7)) (b 12 0 (l 30 0 2) (r (-10) (-5) [3, 13, 9, 0, 0, 0, 0, 0, 11, 12, 17, 2,
  6, 0, 2, 0, 0, 13, 5, 6, 11, 6, 2, 4]) (l 12 0 2) u691) z z)
def u693 : Ct := (r (-10) (-5) [3, 14, 8, 0, 0, 0, 0, 1, 10, 12, 17, 2, 6, 0, 1, 0, 23, 0, 4, 6, 11, 6, 2, 5])
def u694 : Ct := (r (-5) 5 [0, 9, 0, 0, 0, 9, 0, 11, 17, 0, 2, 0, 0, 2, 13, 0, 13, 6, 6, 11, 6, 5, 2, 5])
def v695 : Tl := (p (r 5 10 [6, 0, 0, 0, 9, 14, 8, 17, 17, 0, 0, 1, 0, 13, 23, 0, 6, 0, 11, 6, 5, 5, 2, 6]))
def u696 : Ct :=
  (b 12 0 (b 12 1 (r (-10) (-5) [2, 0, 6, 0, 0, 0, 0, 0, 8, 0, 0, 0, 6, 0, 0, 0, 0, 0, 2, 6, 11, 6, 2, 2]) (l 30 0 2) z z) (r
  (-10) (-5) [2, 0, 7, 0, 0, 0, 0, 0, 9, 0, 0, 0, 6, 0, 0, 0, 0, 11, 3, 6, 11, 6, 2, 2]) (l 12 0 2) (l 84 0 5))
def u697 : Ct := (r (-10) (-5) [2, 0, 8, 0, 0, 0, 0, 0, 10, 0, 0, 2, 6, 0, 1, 0, 0, 0, 4, 6, 11, 6, 2, 2])
def u698 : Ct := (b 12 0 u697 u697 (l 12 0 2) (l 86 0 7))
def u699 : Ct := (r (-10) (-5) [2, 0, 9, 0, 0, 0, 0, 0, 11, 0, 0, 2, 6, 0, 2, 0, 0, 13, 5, 6, 11, 6, 2, 2])
def u700 : Ct := (b 219 1 u698 (b 12 0 (l 30 0 2) u699 (l 12 0 2) u682) z z)
def u701 : Ct :=
  (b 12 0 (b 12 1 (r (-10) (-5) [2, 0, 6, 0, 0, 0, 0, 0, 8, 0, 0, 0, 6, 0, 0, 0, 6, 0, 2, 6, 11, 6, 2, 2]) (l 30 0 2) z z) (r
  (-10) (-5) [2, 0, 7, 0, 0, 0, 0, 0, 9, 0, 0, 0, 6, 0, 0, 0, 6, 11, 3, 6, 11, 6, 2, 2]) (l 12 0 2) (l 84 0 5))
def u702 : Ct := (r (-10) (-5) [2, 0, 8, 0, 0, 0, 0, 0, 10, 0, 0, 2, 6, 0, 1, 0, 6, 0, 4, 6, 11, 6, 2, 2])
def u703 : Ct := (b 12 0 u702 u702 (l 12 0 2) (l 86 0 7))
def u704 : Ct := (r (-10) (-5) [2, 0, 9, 0, 0, 0, 0, 0, 11, 0, 0, 2, 6, 0, 2, 0, 6, 13, 5, 6, 11, 6, 2, 2])
def v705 : Tl := (d 218 1 (p (l 230 0 4)) (d 6 0 (p (l 24 0 2)) (p (l 168 0 5)) (p (l 6 0 2)) v611) (p z) (p z))
def u706 : Ct := (r (-10) (-5) [2, 13, 6, 0, 0, 0, 0, 0, 8, 0, 17, 0, 6, 0, 0, 0, 0, 0, 2, 6, 11, 6, 2, 4])
def v707 : Tl := (d 218 1 (p (l 230 0 4)) (d 6 0 (p (l 24 0 2)) (p (l 168 0 5)) (p (l 6 0 2)) v11) (p z) (p z))
def u708 : Ct := (r (-10) (-5) [2, 13, 7, 0, 0, 0, 0, 0, 9, 0, 17, 0, 6, 0, 0, 0, 0, 11, 3, 6, 11, 6, 2, 4])
def v709 : Tl :=
  (d 12 0 (d 12 1 (d 246 0 v705 (p (l 285 0 6)) (d 218 1 (p (b 6 0 u706 u706 (l 6 0 2) (l 43 0 7))) (d 6 0 (p (l 24 0 2)) (p
  (r (-10) (-5) [2, 14, 6, 0, 0, 0, 0, 1, 8, 0, 17, 0, 6, 0, 0, 0, 23, 0, 2, 6, 11, 6, 2, 5])) (p (l 6 0 2)) v611) (p z) (p
  z)) (p z)) (p (l 30 0 2)) (p z) (p z)) (d 246 0 v707 (p (l 285 0 6)) (d 218 1 (p (b 6 0 u708 u708 (l 6 0 2) (l 43 0 7))) (d
  6 0 (p (l 24 0 2)) (p (r (-10) (-5) [2, 14, 7, 0, 0, 0, 0, 1, 9, 0, 17, 0, 6, 0, 0, 0, 23, 11, 3, 6, 11, 6, 2, 5])) (p (l 6
  0 2)) v11) (p z) (p z)) (p z)) (p (l 12 0 2)) (p (l 84 0 5)))
def u710 : Ct := (r (-10) (-5) [2, 13, 8, 0, 0, 0, 0, 0, 10, 0, 17, 2, 6, 0, 1, 0, 0, 0, 4, 6, 11, 6, 2, 4])
def u711 : Ct := (b 12 0 u710 u710 (l 12 0 2) (l 86 0 7))
def u712 : Ct := (r (-10) (-5) [2, 13, 9, 0, 0, 0, 0, 0, 11, 0, 17, 2, 6, 0, 2, 0, 0, 13, 5, 6, 11, 6, 2, 4])
def u713 : Ct := (b 219 1 u711 (b 12 0 (l 30 0 2) u712 (l 12 0 2) u691) z z)
def u714 : Ct := (r (-10) (-5) [2, 14, 8, 0, 0, 0, 0, 1, 10, 0, 17, 2, 6, 0, 1, 0, 23, 0, 4, 6, 11, 6, 2, 5])
def u715 : Ct := (b 12 0 u714 u714 (l 12 0 2) (l 86 0 7))
def u716 : Ct := (r (-10) (-5) [2, 14, 9, 0, 0, 0, 0, 1, 11, 0, 17, 2, 6, 0, 2, 0, 23, 13, 5, 6, 11, 6, 2, 5])
def v717 : Tl :=
  (d 0 0 (d 0 2 (d 1 2 (d 2 2 (d 4 2 (d 228 0 (p (b 246 0 (l 228 0 2) (l 285 0 6) (b 6 0 (b 6 1 (b 234 0 (b 12 0 (b 12 1 (r
  (-10) (-5) [3, 0, 6, 0, 0, 0, 0, 0, 8, 12, 0, 0, 6, 0, 0, 0, 0, 0, 2, 6, 11, 6, 2, 2]) (l 30 0 2) z z) (r (-10) (-5) [3, 0,
  7, 0, 0, 0, 0, 0, 9, 12, 0, 0, 6, 0, 0, 0, 0, 11, 3, 6, 11, 6, 2, 2]) (l 12 0 2) (l 84 0 5)) (l 415 0 6) u683 z) (l 24 0 2)
  z z) (b 234 0 (b 12 0 (b 12 1 (r (-10) (-5) [3, 0, 6, 0, 0, 0, 0, 0, 8, 12, 0, 0, 6, 0, 0, 0, 6, 0, 2, 6, 11, 6, 2, 2]) (l
  30 0 2) z z) (r (-10) (-5) [3, 0, 7, 0, 0, 0, 0, 0, 9, 12, 0, 0, 6, 0, 0, 0, 6, 11, 3, 6, 11, 6, 2, 2]) (l 12 0 2) (l 84 0
  5)) (l 415 0 6) (b 218 1 u683 (b 219 1 (b 12 0 u684 u684 (l 12 0 2) (l 86 0 7)) (b 12 0 (l 30 0 2) (r (-10) (-5) [3, 0, 9,
  0, 0, 0, 0, 0, 11, 12, 0, 2, 6, 0, 2, 0, 6, 13, 5, 6, 11, 6, 2, 2]) (l 12 0 2) u685) z z) z z) z) (l 6 0 2) (l 42 0 5)) z))
  (p (l 372 0 6)) (d 234 0 (d 12 0 (d 12 1 (d 246 0 v686 (p (l 285 0 6)) (d 218 1 (p (b 6 0 u687 u687 (l 6 0 2) (l 43 0 7)))
  (d 6 0 (p (l 24 0 2)) (p (r (-10) (-5) [3, 14, 6, 0, 0, 0, 0, 1, 8, 12, 17, 0, 6, 0, 0, 0, 23, 0, 2, 6, 11, 6, 2, 5])) (p (l
  6 0 2)) v597) (p z) (p z)) (p z)) (p (l 30 0 2)) (p z) (p z)) (d 246 0 v688 (p (l 285 0 6)) (d 218 1 (p (b 6 0 u689 u689 (l
  6 0 2) (l 43 0 7))) (d 6 0 (p (l 24 0 2)) (p (r (-10) (-5) [3, 14, 7, 0, 0, 0, 0, 1, 9, 12, 17, 0, 6, 0, 0, 0, 23, 11, 3, 6,
  11, 6, 2, 5])) (p (l 6 0 2)) v599) (p z) (p z)) (p z)) (p (l 12 0 2)) (p (l 84 0 5))) (p (l 415 0 6)) (d 246 0 (d 218 1 (p
  (l 230 0 4)) (d 6 0 (p (l 24 0 2)) (p (l 168 0 5)) (p (l 6 0 2)) v606) (p z) (p z)) (p (l 285 0 6)) (d 218 1 (p (b 6 0 u692
  u692 (l 6 0 2) (l 43 0 7))) (d 6 0 (p (l 24 0 2)) (p (b 219 1 (b 12 0 u693 u693 (l 12 0 2) (l 86 0 7)) (b 12 0 (l 30 0 2) (r
  (-10) (-5) [3, 14, 9, 0, 0, 0, 0, 1, 11, 12, 17, 2, 6, 0, 2, 0, 23, 13, 5, 6, 11, 6, 2, 5]) (l 12 0 2) u694) z z)) (p (l 6 0
  2)) (d 219 1 v604 (d 12 0 (p (l 30 0 2)) v599 (p (l 12 0 2)) v695) (p z) (p z))) (p z) (p z)) (p z)) (p z)) (p z)) (p (g 4
  2)) (p z) (p z)) (p (g 2 2)) (p z) (p z)) (p (g 1 2)) (p z) (p z)) (p (g 0 2)) (p z) (p z)) (d 0 1 (d 1 1 (d 2 1 (d 4 1 (d
  228 0 (p (b 246 0 (l 228 0 2) (l 285 0 6) (b 6 0 (b 6 1 (b 234 0 u696 (l 415 0 6) u700 z) (l 24 0 2) z z) (b 234 0 u701 (l
  415 0 6) (b 218 1 u700 (b 219 1 u703 (b 12 0 (l 30 0 2) u704 (l 12 0 2) u685) z z) z z) z) (l 6 0 2) (l 42 0 5)) z)) (p (l
  372 0 6)) (d 234 0 v709 (p (l 415 0 6)) (d 246 0 (d 218 1 (p (l 230 0 4)) (d 6 0 (p (l 24 0 2)) (p (l 168 0 5)) (p (l 6 0
  2)) v617) (p z) (p z)) (p (l 285 0 6)) (d 218 1 (p (b 6 0 u713 u713 (l 6 0 2) (l 43 0 7))) (d 6 0 (p (l 24 0 2)) (p (b 219 1
  u715 (b 12 0 (l 30 0 2) u716 (l 12 0 2) u694) z z)) (p (l 6 0 2)) (d 219 1 v616 (d 12 0 (p (l 30 0 2)) v11 (p (l 12 0 2))
  v695) (p z) (p z))) (p z) (p z)) (p z)) (p z)) (p z)) (p (g 4 1)) (p z) (p z)) (p (g 2 1)) (p z) (p z)) (p (g 1 1)) (p z) (p
  z)) (p (g 0 1)) (p z) (p z)) (p (l 0 0 2)) (p (l 0 0 5)))
def u718 : Ct := (r (-10) (-5) [8, 0, 8, 0, 0, 0, 0, 0, 10, 17, 0, 2, 6, 0, 1, 0, 0, 0, 4, 6, 11, 6, 4, 2])
def u719 : Ct :=
  (b 219 1 (b 12 0 u718 u718 (l 12 0 2) (l 86 0 7)) (b 12 0 (l 30 0 2) (r (-10) (-5) [8, 0, 9, 0, 0, 0, 0, 0, 11, 17, 0, 2, 6,
  0, 2, 0, 0, 13, 5, 6, 11, 6, 4, 2]) (l 12 0 2) (r (-5) 5 [13, 6, 0, 0, 0, 9, 0, 8, 17, 17, 0, 0, 0, 0, 13, 0, 0, 6, 6, 11,
  6, 5, 4, 2])) z z)
def u720 : Ct := (r (-10) (-5) [8, 0, 8, 0, 0, 0, 0, 0, 10, 17, 0, 2, 6, 0, 1, 0, 6, 0, 4, 6, 11, 6, 4, 2])
def u721 : Ct :=
  (b 6 0 (b 6 1 (b 234 0 (b 12 0 (b 12 1 (r (-10) (-5) [8, 0, 6, 0, 0, 0, 0, 0, 8, 17, 0, 0, 6, 0, 0, 0, 0, 0, 2, 6, 11, 6, 4,
  2]) (l 30 0 2) z z) (r (-10) (-5) [8, 0, 7, 0, 0, 0, 0, 0, 9, 17, 0, 0, 6, 0, 0, 0, 0, 11, 3, 6, 11, 6, 4, 2]) (l 12 0 2) (l
  84 0 5)) (l 415 0 6) u719 z) (l 24 0 2) z z) (b 234 0 (b 12 0 (b 12 1 (r (-10) (-5) [8, 0, 6, 0, 0, 0, 0, 0, 8, 17, 0, 0, 6,
  0, 0, 0, 6, 0, 2, 6, 11, 6, 4, 2]) (l 30 0 2) z z) (r (-10) (-5) [8, 0, 7, 0, 0, 0, 0, 0, 9, 17, 0, 0, 6, 0, 0, 0, 6, 11, 3,
  6, 11, 6, 4, 2]) (l 12 0 2) (l 84 0 5)) (l 415 0 6) (b 218 1 u719 (b 219 1 (b 12 0 u720 u720 (l 12 0 2) (l 86 0 7)) (b 12 0
  (l 30 0 2) (r (-10) (-5) [8, 0, 9, 0, 0, 0, 0, 0, 11, 17, 0, 2, 6, 0, 2, 0, 6, 13, 5, 6, 11, 6, 4, 2]) (l 12 0 2) (r (-5) 5
  [13, 7, 0, 0, 0, 9, 0, 9, 17, 17, 0, 0, 0, 0, 13, 0, 11, 6, 6, 11, 6, 5, 4, 3])) z z) z z) z) (l 6 0 2) (l 42 0 5))
def u722 : Ct := (r (-10) (-5) [8, 13, 6, 0, 0, 0, 0, 0, 8, 17, 17, 0, 6, 0, 0, 0, 0, 0, 2, 6, 11, 6, 4, 4])
def v723 : Tl := (p (b 6 0 u722 u722 (l 6 0 2) (l 43 0 7)))
def v724 : Tl := (p (r (-10) (-5) [8, 14, 6, 0, 0, 0, 0, 1, 8, 17, 17, 0, 6, 0, 0, 0, 23, 0, 2, 6, 11, 6, 4, 5]))
def u725 : Ct := (r (-10) (-5) [8, 13, 7, 0, 0, 0, 0, 0, 9, 17, 17, 0, 6, 0, 0, 0, 0, 11, 3, 6, 11, 6, 4, 4])
def v726 : Tl := (p (b 6 0 u725 u725 (l 6 0 2) (l 43 0 7)))
def v727 : Tl := (p (r (-10) (-5) [8, 14, 7, 0, 0, 0, 0, 1, 9, 17, 17, 0, 6, 0, 0, 0, 23, 11, 3, 6, 11, 6, 4, 5]))
def u728 : Ct := (r (-10) (-5) [8, 13, 8, 0, 0, 0, 0, 0, 10, 17, 17, 2, 6, 0, 1, 0, 0, 0, 4, 6, 11, 6, 4, 4])
def u729 : Ct :=
  (b 219 1 (b 12 0 u728 u728 (l 12 0 2) (l 86 0 7)) (b 12 0 (l 30 0 2) (r (-10) (-5) [8, 13, 9, 0, 0, 0, 0, 0, 11, 17, 17, 2,
  6, 0, 2, 0, 0, 13, 5, 6, 11, 6, 4, 4]) (l 12 0 2) (r (-5) 5 [13, 8, 0, 0, 0, 9, 0, 10, 17, 17, 2, 0, 0, 1, 13, 0, 0, 6, 6,
  11, 6, 5, 4, 4])) z z)
def v730 : Tl := (p (b 6 0 u729 u729 (l 6 0 2) (l 43 0 7)))
def u731 : Ct := (r (-10) (-5) [8, 14, 8, 0, 0, 0, 0, 1, 10, 17, 17, 2, 6, 0, 1, 0, 23, 0, 4, 6, 11, 6, 4, 5])
def v732 : Tl :=
  (p (b 219 1 (b 12 0 u731 u731 (l 12 0 2) (l 86 0 7)) (b 12 0 (l 30 0 2) (r (-10) (-5) [8, 14, 9, 0, 0, 0, 0, 1, 11, 17, 17,
  2, 6, 0, 2, 0, 23, 13, 5, 6, 11, 6, 4, 5]) (l 12 0 2) (r (-5) 5 [13, 9, 0, 0, 0, 9, 0, 11, 17, 17, 2, 0, 0, 2, 13, 0, 13, 6,
  6, 11, 6, 5, 4, 5])) z z))
def v733 : Tl := (p (r 5 10 [8, 0, 0, 0, 9, 14, 10, 17, 17, 2, 0, 1, 1, 13, 23, 0, 6, 0, 11, 6, 5, 5, 4, 6]))
def u734 : Ct :=
  (b 219 1 u698 (b 12 0 (l 30 0 2) u699 (l 12 0 2) (r (-5) 5 [0, 6, 0, 0, 0, 9, 0, 8, 17, 0, 0, 0, 0, 0, 13, 6, 0, 6, 6, 11,
  6, 5, 2, 2])) z z)
def u735 : Ct :=
  (b 219 1 u711 (b 12 0 (l 30 0 2) u712 (l 12 0 2) (r (-5) 5 [0, 8, 0, 0, 0, 9, 0, 10, 17, 0, 2, 0, 0, 1, 13, 6, 0, 6, 6, 11,
  6, 5, 2, 4])) z z)
def u736 : Ct := (r (-10) (-5) [9, 0, 8, 0, 0, 0, 0, 0, 10, 17, 0, 2, 6, 0, 1, 13, 0, 0, 4, 6, 11, 6, 5, 2])
def u737 : Ct :=
  (b 219 1 (b 12 0 u736 u736 (l 12 0 2) (l 86 0 7)) (b 12 0 (l 30 0 2) (r (-10) (-5) [9, 0, 9, 0, 0, 0, 0, 0, 11, 17, 0, 2, 6,
  0, 2, 13, 0, 13, 5, 6, 11, 6, 5, 2]) (l 12 0 2) (r (-5) 5 [14, 6, 0, 0, 0, 9, 1, 8, 17, 17, 0, 0, 0, 0, 13, 23, 0, 6, 6, 11,
  6, 5, 5, 2])) z z)
def u738 : Ct := (r (-10) (-5) [9, 0, 8, 0, 0, 0, 0, 0, 10, 17, 0, 2, 6, 0, 1, 13, 6, 0, 4, 6, 11, 6, 5, 2])
def u739 : Ct := (r (-10) (-5) [9, 13, 6, 0, 0, 0, 0, 0, 8, 17, 17, 0, 6, 0, 0, 13, 0, 0, 2, 6, 11, 6, 5, 4])
def u740 : Ct := (r (-10) (-5) [9, 13, 7, 0, 0, 0, 0, 0, 9, 17, 17, 0, 6, 0, 0, 13, 0, 11, 3, 6, 11, 6, 5, 4])
def u741 : Ct := (r (-10) (-5) [9, 13, 8, 0, 0, 0, 0, 0, 10, 17, 17, 2, 6, 0, 1, 13, 0, 0, 4, 6, 11, 6, 5, 4])
def u742 : Ct :=
  (b 219 1 (b 12 0 u741 u741 (l 12 0 2) (l 86 0 7)) (b 12 0 (l 30 0 2) (r (-10) (-5) [9, 13, 9, 0, 0, 0, 0, 0, 11, 17, 17, 2,
  6, 0, 2, 13, 0, 13, 5, 6, 11, 6, 5, 4]) (l 12 0 2) (r (-5) 5 [14, 8, 0, 0, 0, 9, 1, 10, 17, 17, 2, 0, 0, 1, 13, 23, 0, 6, 6,
  11, 6, 5, 5, 4])) z z)
def u743 : Ct := (r (-10) (-5) [9, 14, 8, 0, 0, 0, 0, 1, 10, 17, 17, 2, 6, 0, 1, 13, 23, 0, 4, 6, 11, 6, 5, 5])
def v744 : Tl :=
  (d 222 0 (d 240 0 (p (l 222 0 2)) (p (l 242 0 6)) (d 228 0 (p (b 246 0 (l 228 0 2) (l 285 0 6) (b 6 0 (b 6 1 (b 234 0 u696
  (l 415 0 6) u734 z) (l 24 0 2) z z) (b 234 0 u701 (l 415 0 6) (b 218 1 u734 (b 219 1 u703 (b 12 0 (l 30 0 2) u704 (l 12 0 2)
  (r (-5) 5 [0, 7, 0, 0, 0, 9, 0, 9, 17, 0, 0, 0, 0, 0, 13, 6, 11, 6, 6, 11, 6, 5, 2, 3])) z z) z z) z) (l 6 0 2) (l 42 0 5))
  z)) (p (l 372 0 6)) (d 234 0 v709 (p (l 415 0 6)) (d 246 0 (d 218 1 (p (l 230 0 4)) (d 6 0 (p (l 24 0 2)) (p (l 168 0 5)) (p
  (l 6 0 2)) v618) (p z) (p z)) (p (l 285 0 6)) (d 218 1 (p (b 6 0 u735 u735 (l 6 0 2) (l 43 0 7))) (d 6 0 (p (l 24 0 2)) (p
  (b 219 1 u715 (b 12 0 (l 30 0 2) u716 (l 12 0 2) (r (-5) 5 [0, 9, 0, 0, 0, 9, 0, 11, 17, 0, 2, 0, 0, 2, 13, 6, 13, 6, 6, 11,
  6, 5, 2, 5])) z z)) (p (l 6 0 2)) (d 219 1 v616 (d 12 0 (p (l 30 0 2)) v11 (p (l 12 0 2)) (p (r 5 10 [7, 0, 0, 0, 9, 14, 9,
  17, 17, 0, 0, 1, 0, 13, 23, 11, 6, 0, 11, 6, 5, 5, 3, 6]))) (p z) (p z))) (p z) (p z)) (p z)) (p z)) (p z)) (p z)) (p (l 335
  0 6)) (d 240 0 (p (l 126 0 5)) (p (l 242 0 6)) (d 228 0 (p (b 246 0 (l 228 0 2) (l 285 0 6) (b 6 0 (b 6 1 (b 234 0 (b 12 0
  (b 12 1 (r (-10) (-5) [9, 0, 6, 0, 0, 0, 0, 0, 8, 17, 0, 0, 6, 0, 0, 13, 0, 0, 2, 6, 11, 6, 5, 2]) (l 30 0 2) z z) (r (-10)
  (-5) [9, 0, 7, 0, 0, 0, 0, 0, 9, 17, 0, 0, 6, 0, 0, 13, 0, 11, 3, 6, 11, 6, 5, 2]) (l 12 0 2) (l 84 0 5)) (l 415 0 6) u737
  z) (l 24 0 2) z z) (b 234 0 (b 12 0 (b 12 1 (r (-10) (-5) [9, 0, 6, 0, 0, 0, 0, 0, 8, 17, 0, 0, 6, 0, 0, 13, 6, 0, 2, 6, 11,
  6, 5, 2]) (l 30 0 2) z z) (r (-10) (-5) [9, 0, 7, 0, 0, 0, 0, 0, 9, 17, 0, 0, 6, 0, 0, 13, 6, 11, 3, 6, 11, 6, 5, 2]) (l 12
  0 2) (l 84 0 5)) (l 415 0 6) (b 218 1 u737 (b 219 1 (b 12 0 u738 u738 (l 12 0 2) (l 86 0 7)) (b 12 0 (l 30 0 2) (r (-10)
  (-5) [9, 0, 9, 0, 0, 0, 0, 0, 11, 17, 0, 2, 6, 0, 2, 13, 6, 13, 5, 6, 11, 6, 5, 2]) (l 12 0 2) (r (-5) 5 [14, 7, 0, 0, 0, 9,
  1, 9, 17, 17, 0, 0, 0, 0, 13, 23, 11, 6, 6, 11, 6, 5, 5, 3])) z z) z z) z) (l 6 0 2) (l 42 0 5)) z)) (p (l 372 0 6)) (d 234
  0 (d 12 0 (d 12 1 (d 246 0 v705 (p (l 285 0 6)) (d 218 1 (p (b 6 0 u739 u739 (l 6 0 2) (l 43 0 7))) (d 6 0 (p (l 24 0 2)) (p
  (r (-10) (-5) [9, 14, 6, 0, 0, 0, 0, 1, 8, 17, 17, 0, 6, 0, 0, 13, 23, 0, 2, 6, 11, 6, 5, 5])) (p (l 6 0 2)) v611) (p z) (p
  z)) (p z)) (p (l 30 0 2)) (p z) (p z)) (d 246 0 v707 (p (l 285 0 6)) (d 218 1 (p (b 6 0 u740 u740 (l 6 0 2) (l 43 0 7))) (d
  6 0 (p (l 24 0 2)) (p (r (-10) (-5) [9, 14, 7, 0, 0, 0, 0, 1, 9, 17, 17, 0, 6, 0, 0, 13, 23, 11, 3, 6, 11, 6, 5, 5])) (p (l
  6 0 2)) v11) (p z) (p z)) (p z)) (p (l 12 0 2)) (p (l 84 0 5))) (p (l 415 0 6)) (d 246 0 (d 218 1 (p (l 230 0 4)) (d 6 0 (p
  (l 24 0 2)) (p (l 168 0 5)) (p (l 6 0 2)) v652) (p z) (p z)) (p (l 285 0 6)) (d 218 1 (p (b 6 0 u742 u742 (l 6 0 2) (l 43 0
  7))) (d 6 0 (p (l 24 0 2)) (p (b 219 1 (b 12 0 u743 u743 (l 12 0 2) (l 86 0 7)) (b 12 0 (l 30 0 2) (r (-10) (-5) [9, 14, 9,
  0, 0, 0, 0, 1, 11, 17, 17, 2, 6, 0, 2, 13, 23, 13, 5, 6, 11, 6, 5, 5]) (l 12 0 2) (r (-5) 5 [14, 9, 0, 0, 0, 9, 1, 11, 17,
  17, 2, 0, 0, 2, 13, 23, 13, 6, 6, 11, 6, 5, 5, 5])) z z)) (p (l 6 0 2)) (d 219 1 v616 (d 12 0 (p (l 30 0 2)) v11 (p (l 12 0
  2)) (p (r 5 10 [9, 0, 0, 0, 9, 14, 11, 17, 17, 2, 0, 1, 2, 13, 23, 13, 6, 0, 11, 6, 5, 5, 5, 6]))) (p z) (p z))) (p z) (p
  z)) (p z)) (p z)) (p z)) (p z)) (p z))
def u745 : Ct := (r (-5) (-10) [0, 3, 13, 7, 0, 0, 0, 0, 0, 9, 12, 17, 11, 6, 0, 0, 0, 0, 4, 3, 6, 11, 6, 2])
def u746 : Ct := (r (-5) (-10) [0, 3, 13, 9, 0, 0, 2, 0, 0, 11, 12, 17, 13, 6, 0, 2, 0, 0, 4, 5, 6, 11, 6, 2])
def u747 : Ct := (r (-5) (-10) [0, 2, 13, 7, 0, 0, 0, 0, 0, 9, 0, 17, 11, 6, 0, 0, 0, 0, 4, 3, 6, 11, 6, 2])
def v748 : Tl :=
  (d 219 1 (p (b 12 0 u747 u747 (l 12 0 2) (l 86 0 7))) (d 12 0 (p (l 30 0 2)) (p (r (-5) (-10) [0, 2, 14, 7, 0, 0, 0, 0, 1,
  9, 0, 17, 11, 6, 0, 0, 0, 23, 5, 3, 6, 11, 6, 2])) (p (l 12 0 2)) v12) (p z) (p z))
def u749 : Ct := (r (-5) (-10) [0, 2, 13, 9, 0, 0, 2, 0, 0, 11, 0, 17, 13, 6, 0, 2, 0, 0, 4, 5, 6, 11, 6, 2])
def v750 : Tl :=
  (d 219 1 (p (b 12 0 u749 u749 (l 12 0 2) (l 86 0 7))) (d 12 0 (p (l 30 0 2)) (p (r (-5) (-10) [0, 2, 14, 9, 0, 0, 2, 0, 1,
  11, 0, 17, 13, 6, 0, 2, 0, 23, 5, 5, 6, 11, 6, 2])) (p (l 12 0 2)) v12) (p z) (p z))
def u751 : Ct := (r (-5) (-10) [0, 8, 0, 7, 0, 0, 0, 0, 0, 9, 17, 0, 11, 6, 0, 0, 0, 0, 2, 3, 6, 11, 6, 4])
def u752 : Ct := (r (-5) (-10) [0, 8, 0, 9, 0, 0, 2, 0, 0, 11, 17, 0, 13, 6, 0, 2, 0, 0, 2, 5, 6, 11, 6, 4])
def u753 : Ct := (r (-5) (-10) [0, 8, 0, 7, 0, 0, 0, 0, 0, 9, 17, 0, 11, 6, 0, 0, 0, 6, 2, 3, 6, 11, 6, 4])
def u754 : Ct := (r (-5) (-10) [0, 8, 0, 9, 0, 0, 2, 0, 0, 11, 17, 0, 13, 6, 0, 2, 0, 6, 2, 5, 6, 11, 6, 4])
def u755 : Ct := (r 5 (-5) [0, 0, 8, 0, 7, 0, 0, 0, 0, 0, 9, 17, 6, 11, 6, 0, 0, 0, 4, 2, 3, 6, 11, 6])
def u756 : Ct := (r (-5) (-10) [0, 8, 13, 7, 0, 0, 0, 0, 0, 9, 17, 17, 11, 6, 0, 0, 0, 0, 4, 3, 6, 11, 6, 4])
def v757 : Tl := (p (b 12 0 u756 u756 (l 12 0 2) (l 86 0 7)))
def v758 : Tl := (p (r (-5) (-10) [0, 8, 14, 7, 0, 0, 0, 0, 1, 9, 17, 17, 11, 6, 0, 0, 0, 23, 5, 3, 6, 11, 6, 4]))
def u759 : Ct := (r (-5) (-10) [0, 9, 13, 7, 0, 0, 0, 0, 0, 9, 17, 17, 11, 6, 0, 0, 13, 0, 4, 3, 6, 11, 6, 5])
def u760 : Ct := (r 5 (-5) [0, 0, 8, 0, 9, 0, 0, 2, 0, 0, 11, 17, 6, 13, 6, 0, 2, 0, 4, 2, 5, 6, 11, 6])
def u761 : Ct := (r 5 (-5) [0, 0, 8, 14, 7, 0, 17, 0, 0, 1, 9, 17, 23, 11, 6, 0, 0, 0, 4, 5, 3, 6, 11, 6])
def u762 : Ct := (r (-5) (-10) [0, 8, 13, 9, 0, 0, 2, 0, 0, 11, 17, 17, 13, 6, 0, 2, 0, 0, 4, 5, 6, 11, 6, 4])
def v763 : Tl := (p (b 12 0 u762 u762 (l 12 0 2) (l 86 0 7)))
def v764 : Tl := (p (r (-5) (-10) [0, 8, 14, 9, 0, 0, 2, 0, 1, 11, 17, 17, 13, 6, 0, 2, 0, 23, 5, 5, 6, 11, 6, 4]))
def u765 : Ct := (r (-5) (-10) [0, 9, 13, 9, 0, 0, 2, 0, 0, 11, 17, 17, 13, 6, 0, 2, 13, 0, 4, 5, 6, 11, 6, 5])
def u766 : Ct := (r 5 (-5) [0, 0, 8, 14, 9, 0, 17, 2, 0, 1, 11, 17, 23, 13, 6, 0, 2, 0, 4, 5, 5, 6, 11, 6])
def v767 : Tl :=
  (d 234 0 (p (b 12 0 (b 12 1 (b 240 0 (b 246 0 (b 218 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (l 6 0 2) (r 5 (-5) [0, 0,
  3, 0, 7, 0, 0, 0, 0, 0, 9, 12, 6, 11, 6, 0, 0, 0, 2, 2, 3, 6, 11, 6])) z z) (l 285 0 6) (b 218 1 (b 6 0 u751 u751 (l 6 0 2)
  (l 43 0 7)) (b 6 0 (l 24 0 2) (r (-5) (-10) [0, 9, 0, 7, 0, 0, 0, 0, 0, 9, 17, 0, 11, 6, 0, 0, 13, 0, 2, 3, 6, 11, 6, 5]) (l
  6 0 2) (r 5 (-5) [0, 0, 3, 0, 9, 0, 0, 2, 0, 0, 11, 12, 6, 13, 6, 0, 2, 0, 2, 2, 5, 6, 11, 6])) z z) z) (l 242 0 6) (b 246 0
  (b 218 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (l 6 0 2) (r 5 (-5) [0, 0, 3, 14, 7, 0, 17, 0, 0, 1, 9, 12, 23, 11, 6, 0,
  0, 0, 2, 5, 3, 6, 11, 6])) z z) (l 285 0 6) (b 218 1 (b 6 0 u752 u752 (l 6 0 2) (l 43 0 7)) (b 6 0 (l 24 0 2) (r (-5) (-10)
  [0, 9, 0, 9, 0, 0, 2, 0, 0, 11, 17, 0, 13, 6, 0, 2, 13, 0, 2, 5, 6, 11, 6, 5]) (l 6 0 2) (r 5 (-5) [0, 0, 3, 14, 9, 0, 17,
  2, 0, 1, 11, 12, 23, 13, 6, 0, 2, 0, 2, 5, 5, 6, 11, 6])) z z) z) z) (l 30 0 2) z z) (b 240 0 (b 246 0 (b 218 1 (l 230 0 4)
  (b 6 0 (l 24 0 2) (l 168 0 5) (l 6 0 2) (r 5 (-5) [0, 0, 2, 0, 7, 0, 0, 0, 0, 0, 9, 0, 6, 11, 6, 0, 0, 0, 2, 2, 3, 6, 11,
  6])) z z) (l 285 0 6) (b 218 1 (b 6 0 u753 u753 (l 6 0 2) (l 43 0 7)) (b 6 0 (l 24 0 2) (r (-5) (-10) [0, 9, 0, 7, 0, 0, 0,
  0, 0, 9, 17, 0, 11, 6, 0, 0, 13, 6, 2, 3, 6, 11, 6, 5]) (l 6 0 2) (r 5 (-5) [0, 0, 2, 0, 9, 0, 0, 2, 0, 0, 11, 0, 6, 13, 6,
  0, 2, 0, 2, 2, 5, 6, 11, 6])) z z) z) (l 242 0 6) (b 246 0 (b 218 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (l 6 0 2) (r 5
  (-5) [0, 0, 2, 14, 7, 0, 17, 0, 0, 1, 9, 0, 23, 11, 6, 0, 0, 0, 2, 5, 3, 6, 11, 6])) z z) (l 285 0 6) (b 218 1 (b 6 0 u754
  u754 (l 6 0 2) (l 43 0 7)) (b 6 0 (l 24 0 2) (r (-5) (-10) [0, 9, 0, 9, 0, 0, 2, 0, 0, 11, 17, 0, 13, 6, 0, 2, 13, 6, 2, 5,
  6, 11, 6, 5]) (l 6 0 2) (r 5 (-5) [0, 0, 2, 14, 9, 0, 17, 2, 0, 1, 11, 0, 23, 13, 6, 0, 2, 0, 2, 5, 5, 6, 11, 6])) z z) z)
  z) (l 12 0 2) (l 84 0 5))) (p (l 415 0 6)) (d 240 0 (d 246 0 (p (b 218 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (l 6 0 2)
  (b 219 1 (b 12 0 u755 u755 (l 12 0 2) (l 86 0 7)) (b 12 0 (l 30 0 2) (r 5 (-5) [0, 0, 9, 0, 7, 0, 0, 0, 0, 0, 9, 17, 6, 11,
  6, 0, 0, 13, 5, 2, 3, 6, 11, 6]) (l 12 0 2) u566) z z)) z z)) (p (l 285 0 6)) (d 218 1 (d 6 0 (d 219 1 v757 (d 12 0 (p (l 30
  0 2)) v758 (p (l 12 0 2)) v408) (p z) (p z)) (d 219 1 v757 (d 12 0 (p (l 30 0 2)) v758 (p (l 12 0 2)) v12) (p z) (p z)) (p
  (l 6 0 2)) (p (l 43 0 7))) (d 6 0 (p (l 24 0 2)) (d 219 1 (p (b 12 0 u759 u759 (l 12 0 2) (l 86 0 7))) (d 12 0 (p (l 30 0
  2)) (p (r (-5) (-10) [0, 9, 14, 7, 0, 0, 0, 0, 1, 9, 17, 17, 11, 6, 0, 0, 13, 23, 5, 3, 6, 11, 6, 5])) (p (l 12 0 2)) v12)
  (p z) (p z)) (p (l 6 0 2)) (p (b 219 1 (b 12 0 u760 u760 (l 12 0 2) (l 86 0 7)) (b 12 0 (l 30 0 2) (r 5 (-5) [0, 0, 9, 0, 9,
  0, 0, 2, 0, 0, 11, 17, 6, 13, 6, 0, 2, 13, 5, 2, 5, 6, 11, 6]) (l 12 0 2) u574) z z))) (p z) (p z)) (p z)) (p (l 242 0 6))
  (d 246 0 (p (b 218 1 (l 230 0 4) (b 6 0 (l 24 0 2) (l 168 0 5) (l 6 0 2) (b 219 1 (b 12 0 u761 u761 (l 12 0 2) (l 86 0 7))
  (b 12 0 (l 30 0 2) (r 5 (-5) [0, 0, 9, 14, 7, 0, 17, 0, 0, 1, 9, 17, 23, 11, 6, 0, 0, 13, 5, 5, 3, 6, 11, 6]) (l 12 0 2) (r
  10 5 [0, 0, 0, 9, 0, 9, 17, 0, 2, 0, 0, 11, 13, 6, 13, 6, 0, 2, 6, 5, 2, 5, 6, 11])) z z)) z z)) (p (l 285 0 6)) (d 218 1 (d
  6 0 (d 219 1 v763 (d 12 0 (p (l 30 0 2)) v764 (p (l 12 0 2)) v408) (p z) (p z)) (d 219 1 v763 (d 12 0 (p (l 30 0 2)) v764 (p
  (l 12 0 2)) v12) (p z) (p z)) (p (l 6 0 2)) (p (l 43 0 7))) (d 6 0 (p (l 24 0 2)) (d 219 1 (p (b 12 0 u765 u765 (l 12 0 2)
  (l 86 0 7))) (d 12 0 (p (l 30 0 2)) (p (r (-5) (-10) [0, 9, 14, 9, 0, 0, 2, 0, 1, 11, 17, 17, 13, 6, 0, 2, 13, 23, 5, 5, 6,
  11, 6, 5])) (p (l 12 0 2)) v12) (p z) (p z)) (p (l 6 0 2)) (p (b 219 1 (b 12 0 u766 u766 (l 12 0 2) (l 86 0 7)) (b 12 0 (l
  30 0 2) (r 5 (-5) [0, 0, 9, 14, 9, 0, 17, 2, 0, 1, 11, 17, 23, 13, 6, 0, 2, 13, 5, 5, 5, 6, 11, 6]) (l 12 0 2) (r 10 5 [0,
  0, 0, 9, 14, 9, 17, 17, 2, 0, 1, 11, 13, 23, 13, 6, 0, 2, 6, 5, 5, 5, 6, 11])) z z))) (p z) (p z)) (p z)) (p z)) (p z))
def v768 : Tl :=
  (d 217 1 (d 217 2 (d 222 0 (d 240 0 (p (l 222 0 2)) (p u495) (d 241 2 v717 (p (g 241 2)) (p z) (p z)) (p z)) (p (l 335 0 6))
  (d 223 2 (d 228 0 (p (b 240 0 (l 223 0 4) u495 (b 241 2 (b 246 0 (l 228 0 2) (l 285 0 6) (b 247 2 (b 0 0 (b 1 2 (b 2 2 u721
  (g 2 2) z z) (g 1 2) z z) (b 1 1 (b 2 1 u721 (g 2 1) z z) (g 1 1) z z) (l 0 0 2) (l 0 0 7)) (g 247 2) z z) z) (g 241 2) z z)
  z)) (p (l 372 0 6)) (d 229 2 (d 234 0 (d 12 0 (d 12 1 (d 14 2 (d 240 0 (p (l 223 0 4)) (p (l 242 0 6)) (d 15 2 (d 16 2 (d 0
  0 (d 246 0 v686 (p (l 285 0 6)) (d 218 1 v723 (d 6 0 (p (l 24 0 2)) v724 (p (l 6 0 2)) v597) (p z) (p z)) (p z)) (d 246 0
  v705 (p (l 285 0 6)) (d 218 1 v723 (d 6 0 (p (l 24 0 2)) v724 (p (l 6 0 2)) v611) (p z) (p z)) (p z)) (p (l 0 0 2)) (p (l 0
  0 7))) (p (g 16 2)) (p z) (p z)) (p (g 15 2)) (p z) (p z)) (p z)) (p (g 14 2)) (p z) (p z)) (p (l 30 0 2)) (p z) (p z)) (d
  14 1 (d 240 0 (p (l 223 0 4)) (p (l 242 0 6)) (d 15 1 (d 16 1 (d 0 0 (d 246 0 v688 (p (l 285 0 6)) (d 218 1 v726 (d 6 0 (p
  (l 24 0 2)) v727 (p (l 6 0 2)) v599) (p z) (p z)) (p z)) (d 246 0 v707 (p (l 285 0 6)) (d 218 1 v726 (d 6 0 (p (l 24 0 2))
  v727 (p (l 6 0 2)) v11) (p z) (p z)) (p z)) (p (l 0 0 2)) (p (l 0 0 7))) (p (g 16 1)) (p z) (p z)) (p (g 15 1)) (p z) (p z))
  (p z)) (p (g 14 1)) (p z) (p z)) (p (l 12 0 2)) (p (l 84 0 5))) (p (l 415 0 6)) (d 235 2 (d 240 0 (p (l 223 0 4)) (p (l 242
  0 6)) (d 241 2 (d 0 0 (d 4 2 (d 246 0 (d 218 1 (p (l 230 0 4)) (d 6 0 (p (l 24 0 2)) (p (l 168 0 5)) (p (l 6 0 2)) v650) (p
  z) (p z)) (p (l 285 0 6)) (d 218 1 v730 (d 6 0 (p (l 24 0 2)) v732 (p (l 6 0 2)) (d 219 1 v604 (d 12 0 (p (l 30 0 2)) v599
  (p (l 12 0 2)) v733) (p z) (p z))) (p z) (p z)) (p z)) (p (g 4 2)) (p z) (p z)) (d 4 1 (d 246 0 (d 218 1 (p (l 230 0 4)) (d
  6 0 (p (l 24 0 2)) (p (l 168 0 5)) (p (l 6 0 2)) v651) (p z) (p z)) (p (l 285 0 6)) (d 218 1 v730 (d 6 0 (p (l 24 0 2)) v732
  (p (l 6 0 2)) (d 219 1 v616 (d 12 0 (p (l 30 0 2)) v11 (p (l 12 0 2)) v733) (p z) (p z))) (p z) (p z)) (p z)) (p (g 4 1)) (p
  z) (p z)) (p (l 0 0 2)) (p (l 0 0 7))) (p (g 241 2)) (p z) (p z)) (p z)) (p (g 235 2)) (p z) (p z)) (p z)) (p (g 229 2)) (p
  z) (p z)) (p z)) (p (g 223 2)) (p z) (p z)) (p z)) (p (g 217 2)) (p z) (p z)) (d 0 0 (p (l 18 0 2)) (d 0 1 (d 1 1 (d 2 1 (d
  3 1 (d 4 1 (d 5 1 v744 (p (g 5 1)) (p z) (p z)) (p (g 4 1)) (p z) (p z)) (p (g 3 1)) (p z) (p z)) (p (g 2 1)) (p z) (p z))
  (p (g 1 1)) (p z) (p z)) (p (g 0 1)) (p z) (p z)) (p (l 0 0 2)) (d 18 1 (d 19 1 (d 20 1 (d 0 1 (d 22 1 (d 23 1 (d 222 0 v493
  (p (l 335 0 6)) (d 228 0 (d 246 0 (p (l 228 0 2)) (p (l 285 0 6)) (d 6 0 (d 6 1 (d 234 0 (p (b 12 0 (b 12 1 (r (-5) (-10)
  [0, 13, 0, 9, 17, 0, 2, 10, 0, 11, 22, 0, 13, 16, 0, 2, 0, 0, 2, 5, 23, 11, 6, 19]) (l 30 0 2) z z) (r (-5) (-10) [0, 13, 0,
  9, 17, 0, 2, 10, 0, 11, 22, 0, 13, 16, 0, 2, 0, 6, 2, 5, 23, 11, 6, 19]) (l 12 0 2) (l 84 0 5))) (p (l 415 0 6)) (d 240 0 (d
  219 1 (p (b 12 0 u745 u745 (l 12 0 2) (l 86 0 7))) (d 12 0 (p (l 30 0 2)) (p (r (-5) (-10) [0, 3, 14, 7, 0, 0, 0, 0, 1, 9,
  12, 17, 11, 6, 0, 0, 0, 23, 5, 3, 6, 11, 6, 2])) (p (l 12 0 2)) v408) (p z) (p z)) (p (l 242 0 6)) (d 219 1 (p (b 12 0 u746
  u746 (l 12 0 2) (l 86 0 7))) (d 12 0 (p (l 30 0 2)) (p (r (-5) (-10) [0, 3, 14, 9, 0, 0, 2, 0, 1, 11, 12, 17, 13, 6, 0, 2,
  0, 23, 5, 5, 6, 11, 6, 2])) (p (l 12 0 2)) v408) (p z) (p z)) (p z)) (p z)) (p (l 24 0 2)) (p z) (p z)) (d 234 0 (p (b 12 0
  (b 12 1 (r (-5) (-10) [0, 12, 0, 9, 17, 0, 2, 10, 0, 11, 0, 0, 13, 16, 0, 2, 0, 0, 2, 5, 23, 11, 6, 19]) (l 30 0 2) z z) (r
  (-5) (-10) [0, 12, 0, 9, 17, 0, 2, 10, 0, 11, 0, 0, 13, 16, 0, 2, 0, 6, 2, 5, 23, 11, 6, 19]) (l 12 0 2) (l 84 0 5))) (p (l
  415 0 6)) (d 240 0 (d 218 1 v748 v748 (p z) (p z)) (p (l 242 0 6)) (d 218 1 v750 v750 (p z) (p z)) (p z)) (p z)) (p (l 6 0
  2)) (p (l 42 0 5))) (p z)) (p (l 372 0 6)) v767 (p z)) (p z)) (p (g 23 1)) (p z) (p z)) (p (g 22 1)) (p z) (p z)) (p (g 0
  1)) (p z) (p z)) (p (g 20 1)) (p z) (p z)) (p (g 19 1)) (p z) (p z)) (p (g 18 1)) (p z) (p z))) (p z) (p z))

/-- The case tree for the movers 211 of the shapes `A`, `C`, `B`. -/
def t211 : Tl :=
  (d 216 0 (d 234 0 (p (l 216 0 2)) (p u387) (d 238 1 (d 238 2 (d 237 1 (p (l 216 0 4)) v423 (p z) (p z)) (p (g 238 2)) (p z)
  (p z)) v494 (p z) (p z)) (p z)) (p (b 220 1 (l 292 0 6) (g 220 1) z z)) (d 220 1 (d 220 2 (d 222 0 (p (b 240 0 (l 222 0 2)
  u495 (b 244 2 (l 244 0 4) (g 244 2) z z) z)) (p (l 335 0 6)) (d 226 2 v595 (p (g 226 2)) (p z) (p z)) (p z)) (p (g 220 2))
  (p z) (p z)) (d 221 1 (d 221 2 (d 222 0 (d 240 0 (p (l 222 0 2)) (p u495) (d 245 2 v622 (p (g 245 2)) (p z) (p z)) (p z)) (p
  (l 335 0 6)) (d 227 2 (d 228 0 (p (b 246 0 (l 228 0 2) u496 (b 251 2 (l 251 0 4) (g 251 2) z z) z)) (p (l 372 0 6)) (d 233 2
  v660 (p (g 233 2)) (p z) (p z)) (p z)) (p (g 227 2)) (p z) (p z)) (p z)) (p (g 221 2)) (p z) (p z)) (d 216 1 (d 216 2 v680
  (p (g 216 2)) (p z) (p z)) v768 (p z) (p z)) (p z) (p z)) (p z) (p z)) (p z))

end Trees

theorem ok020 : ckl (mo 0 2 0) Trees.t020 (fun _ => 7) = true := by decide +kernel
theorem ok202 : ckl (mo 2 0 2) Trees.t202 (fun _ => 7) = true := by decide +kernel
theorem ok120 : ckl (mo 1 2 0) Trees.t120 (fun _ => 7) = true := by decide +kernel
theorem ok212 : ckl (mo 2 1 2) Trees.t212 (fun _ => 7) = true := by decide +kernel
theorem ok220 : ckl (mo 2 2 0) Trees.t220 (fun _ => 7) = true := by decide +kernel
theorem ok222 : ckl (mo 2 2 2) Trees.t222 (fun _ => 7) = true := by decide +kernel
theorem ok121 : ckl (mo 1 2 1) Trees.t121 (fun _ => 7) = true := by decide +kernel
theorem ok211 : ckl (mo 2 1 1) Trees.t211 (fun _ => 7) = true := by decide +kernel

/-! ## No solver -/

theorem no_lane_table {M : Sh → Fin 3} (hM : Mvs rule M) {out : View 1 → Finset (List (ZMod 6))}
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) (t : Tl)
    (h : ckl M t (fun _ => 7) = true) : False := by
  obtain ⟨κ, bs, q, L⟩ := ckl_sound hM t _ (fun σ k hk m hm => by
    have : lk (fun _ => 7) σ k = 7 := by
      cases σ <;> interval_cases k <;> rfl
    rw [this] at hm
    exact absurd (mv2_lt hm) (by decide)) h
  exact no_lanes L hM.one hsol

theorem no_solver (ho : OneEnabled rule) {out : View 1 → Finset (List (ZMod 6))}
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) : False := by
  have hW : ∀ s, Start s → ∀ K : Fin 3 → ZMod 6, ∃ w, w 0 = s ∧ Walk rule K w := fun s hs K => walk_of ho hsol hs K
  obtain ⟨a, c, b, hA, hC, hB, hl⟩ := oneColourAlone_left rule ho out hsol
  have hM : Mvs rule (mo a c b) := ⟨ho, fun σ => by
      cases σ
      · exact hA
      · exact hC
      · exact only_line ho
      · exact hB, rfl, fun j ρ hj => ends_of ho hW j ρ hj, hW, fun _ _ _ _ hR => by
      obtain ⟨w, h1, h2⟩ := oneColourAlone_rising_fails rule ho hR out
      exact h2 (hsol w h1)⟩
  simp only [left8, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hl
  rcases hl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact no_lane_table hM hsol _ ok020
  · exact no_lane_table hM hsol _ ok120
  · exact no_lane_table hM hsol _ ok121
  · exact no_lane_table hM hsol _ ok202
  · exact no_lane_table hM hsol _ ok211
  · exact no_lane_table hM hsol _ ok212
  · exact no_lane_table hM hsol _ ok220
  · exact no_lane_table hM hsol _ ok222

end OneColourBoundary

open OneColourPhased OneColourAlone OneColourSchedules OneColourProximity OneColourBoundary Fresh in
/-- **[DiLuna2026Proximity] Corollary 2, second half (p. 6), for the rules with at most one enabled particle.** Three
particles with one colour; the rule may use the compass, the isolated particle may move, and nothing is assumed about the
behaviour next to the boundary. If in every configuration with at most one expanded particle, for all rotations, at most one
particle is enabled (`OneEnabled`), then for every output rule there is an admitted instance that is not solved for the
proximity goal. Rules that enable two or three particles in some configuration are not covered. -/
theorem oneColourBoundary_fails (rule : View 1 → Option (Fin 1) × Silbot.Action) (ho : OneEnabled rule)
    (out : View 1 → Finset (List (ZMod 6))) : ∃ w : World, w.Admitted ∧ ¬ Solves .proximity (alg rule out) w := by
  by_contra h
  push Not at h
  exact no_solver ho h

open OneColourPhased OneColourAlone OneColourSchedules OneColourProximity OneColourBoundary Fresh in
/-- **What a solver would need**: every algorithm of this form that solves all admitted instances for the proximity goal has a
rule that enables at least two particles in some configuration. (If Corollary 2 holds, no rule satisfies `hsol`, and this
theorem has no instance.) -/
theorem oneColourBoundary_two_enabled (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6))) (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) :
    ¬ OneEnabled rule :=
  fun ho => no_solver ho hsol

end MobilityMatters.Survey.BlackHoleSearchAmoebots
