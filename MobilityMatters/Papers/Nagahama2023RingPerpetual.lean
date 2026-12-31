module

public import MobilityMatters.Papers.Nagahama2023Ring

@[expose] public section

/-!
# Algorithm 1 of [Nagahama2023Ring]: two robots, two colours, perpetual exploration under ASYNC (`φ = 2`)

Algorithm 1 (p. 5) with `φ = 2` (`i = 1` is the only value of `1 ≤ i ≤ φ - 1`), colours
`G` and `W`:

* `R1 : X² (G over W) X² :: W, ← ∨ →` (the `W` of the tower `{G, W}` leaves it);
* `R2 : X ∅ (W) G X :: W, ←` (a `W` next to a `G` moves away from it);
* `R3a : W ∅ (G) ∅ ∅ :: G, ←` (a `G` at distance two from a `W` moves towards it);
* `R3b : W ∅ (G) ∅ W :: G, ← ∨ →` (the symmetric case, on the ring of four nodes).

From `G W` (two neighbouring robots), only `W` is enabled (`R2`): it moves away, giving
`G ∅ W`; then only `G` is enabled (`R3a`, for `n ≥ 5`): it moves towards `W`, giving `G W` one
node further.  Neither robot changes its colour, so each phase is a single move without colour
change (`single_progress`), whatever the ASYNC scheduler does; the pair walks around the ring
for ever and **both robots visit every node infinitely often** (Definition 1 of the paper,
`ExploresPerpEvery`, which implies the survey's reading `ExploresPerpA`).

| statement | Lean name |
|---|---|
| Algorithm 1 is well defined | `algorithm1_wellDefined` |
| **Theorem 1** (p. 5), from `G W`, every `n ≥ 5`, under ASYNC: every robot visits every node infinitely often | `theorem1_async_every` |
| hence every node is visited infinitely often | `theorem1_async` |

The other initial configurations of Theorem 1 (`{G, W}`, `G ∅ W`, `W ∅ G`) are not needed for
the survey's rows (the algorithm designates its start) and are not formalised.
-/

namespace MobilityMatters.Papers.Nagahama2023Ring

open MobilityMatters.Papers.Ooshita2022Ring (Config occ Move Orient leftNode rightNode target
  mirrorAct Colour pos pos_sub_one pos_add_one pos_eq_false pos_eq_true)
open MobilityMatters.Papers.Ooshita2022Ring.Colour

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## The rule table -/

/-- The rules of Algorithm 1 with `φ = 2`, in the orientation in which they are written. -/
def alg1Rules (v : View2 Colour) : Option (Colour × Move) :=
  if v.colour = W ∧ v.own = {G} + {W} then some (W, .either)
  else if v.colour = W ∧ v.own = {W} ∧ v.l1 = 0 ∧ v.r1 = {G} then some (W, .left)
  else if v.colour = G ∧ v.own = {G} ∧ v.l2 = {W} ∧ v.l1 = 0 ∧ v.r1 = 0 ∧ v.r2 = 0 then
    some (G, .left)
  else if v.colour = G ∧ v.own = {G} ∧ v.l2 = {W} ∧ v.l1 = 0 ∧ v.r1 = 0 ∧ v.r2 = {W} then
    some (G, .either)
  else none

/-- **Algorithm 1**: a robot is enabled when its forward or backward view matches a guard. -/
def algorithm1 : Algo2 Colour := close2 alg1Rules

lemma alg1Rules_consistent : Consistent2 alg1Rules := by
  intro v a b h1 h2
  obtain ⟨l2, l1, o, r1, r2, c⟩ := v
  simp only [alg1Rules, View2.rev] at h1 h2
  split_ifs at h1 h2 <;> simp_all [mirrorAct, Move.mirror] <;> (subst_vars; rfl)

theorem algorithm1_wellDefined : WellDefined2 algorithm1 :=
  close2_wellDefined alg1Rules_consistent

/-! ## The configurations -/

variable {n : ℕ}

lemma occ_two (c : Config (ZMod n) Colour 2) (y : ZMod n) :
    occ c y = (if (c 0).1 = y then {(c 0).2} else 0) + (if (c 1).1 = y then {(c 1).2} else 0) :=
  Fin.sum_univ_two _

lemma pos_sub_two (x : ZMod n) (d : ℤ) : pos x d - 2 = pos x (d - 2) := by
  simp only [pos]; push_cast; ring

lemma pos_add_two (x : ZMod n) (d : ℤ) : pos x d + 2 = pos x (d + 2) := by
  simp only [pos]; push_cast; ring

/-- `G W`: `G` (robot `0`) on `b`, `W` (robot `1`) on `b + 1`. -/
def E1 (x : ZMod n) (b : ℤ) : Config (ZMod n) Colour 2 := ![(pos x b, G), (pos x (b + 1), W)]

/-- `G ∅ W`: `G` on `b`, `W` on `b + 2`. -/
def E2 (x : ZMod n) (b : ℤ) : Config (ZMod n) Colour 2 := ![(pos x b, G), (pos x (b + 2), W)]

set_option hygiene false in
/-- The view of a robot of `E1` or `E2`, computed. -/
macro "e_view" : tactic =>
  `(tactic| simp (disch := omega) [view2, occ_two, E1, E2, left2, right2, leftNode, rightNode,
    pos_sub_one, pos_add_one, pos_sub_two, pos_add_two, pos_eq_false, pos_eq_true])

/-- **Phase (a)**: in `G W` only `W` is enabled (`R2`); it moves away from `G`. -/
lemma phase1a (hn : 5 ≤ n) (x : ZMod n) (b : ℤ) :
    (∀ d, newPos2 algorithm1 (E1 x b) 1 d = E2 x b 1) ∧
      Disabled2 algorithm1 (E1 x b) 0 := by
  have hv1 : view2 (E1 x b) 1 .bwd = ⟨0, 0, {W}, {G}, 0, W⟩ := by e_view
  have hv0 : view2 (E1 x b) 0 .fwd = ⟨0, 0, {G}, {W}, 0, G⟩ := by e_view
  refine ⟨fun d => ?_, disabled_of algorithm1_wellDefined (o := .fwd) ?_⟩
  · rw [newPos2_of_rule (col := W) (mv := .left) algorithm1_wellDefined (o := .bwd)
      (by rw [hv1]; exact close2_of_some (by simp [alg1Rules]))]
    simp [E1, E2, target, leftNode, pos_add_one]
    ring_nf
  · rw [hv0]
    exact close2_none (by simp [alg1Rules]) (by simp [alg1Rules, View2.rev])

/-- **Phase (b)**: in `G ∅ W` only `G` is enabled (`R3a`, `n ≥ 5`); it moves towards `W`. -/
lemma phase1b (hn : 5 ≤ n) (x : ZMod n) (b : ℤ) :
    (∀ d, newPos2 algorithm1 (E2 x b) 0 d = E1 x (b + 1) 0) ∧
      Disabled2 algorithm1 (E2 x b) 1 := by
  have hv0 : view2 (E2 x b) 0 .bwd = ⟨{W}, 0, {G}, 0, 0, G⟩ := by e_view
  have hv1 : view2 (E2 x b) 1 .fwd = ⟨{G}, 0, {W}, 0, 0, W⟩ := by e_view
  refine ⟨fun d => ?_, disabled_of algorithm1_wellDefined (o := .fwd) ?_⟩
  · rw [newPos2_of_rule (col := G) (mv := .left) algorithm1_wellDefined (o := .bwd)
      (by rw [hv0]; exact close2_of_some (by simp [alg1Rules]))]
    simp [E1, E2, target, leftNode, pos_add_one]
  · rw [hv1]
    exact close2_none (by simp [alg1Rules]) (by simp [alg1Rules, View2.rev])

/-- **Every robot visits every node infinitely often** (Definition 1 of the paper). -/
def ExploresPerpEvery {G' : Type} [CommRing G'] [DecidableEq G'] {k : ℕ} {A : Algo2 Colour}
    {c₀ : Config G' Colour k} (e : AExec A c₀) : Prop :=
  ∀ i, ∀ y : G', ∀ t, ∃ t' ≥ t, (e.conf t' i).1 = y

lemma explores_of_every {G' : Type} [CommRing G'] [DecidableEq G'] {k : ℕ} {A : Algo2 Colour}
    {c₀ : Config G' Colour k} (hk : 0 < k) {e : AExec A c₀} (h : ExploresPerpEvery e) :
    ExploresPerpA e := by
  intro y t
  obtain ⟨t', ht', hy⟩ := h ⟨0, hk⟩ y t
  exact ⟨t', ht', ⟨0, hk⟩, hy⟩

/-- A phase with a single mover that changes the configuration takes at least one instant. -/
lemma single_progress' {k : ℕ} {A : Algo2 Colour} {c₀ : Config (ZMod n) Colour k}
    (e : AExec A c₀) {X Y : Config (ZMod n) Colour k} {r : Fin k}
    (hmove : ∀ d, newPos2 A X r d = Y r) (hcol : (Y r).2 = (X r).2)
    (hothers : ∀ j, j ≠ r → Y j = X j) (hdis : ∀ j, j ≠ r → Disabled2 A X j)
    (hXY : X r ≠ Y r) {t : ℕ} (h : Start e t X) : ∃ t' > t, Start e t' Y := by
  obtain ⟨t', ht', hY⟩ := single_progress e hmove hcol hothers hdis h
  rcases Nat.eq_or_lt_of_le ht' with heq | hlt
  · subst heq
    exact absurd (congrFun (h.1.symm.trans hY.1) r) hXY
  · exact ⟨t', hlt, hY⟩

/-- **Theorem 1** (p. 5) with `φ = 2`, from `G W`, every `n ≥ 5`, under every fair ASYNC
scheduler: both robots visit every node infinitely often. -/
theorem theorem1_async_every (hn : 5 ≤ n) (x : ZMod n) :
    SolvesA algorithm1 (E1 x 0) ExploresPerpEvery := by
  intro e
  have laps : ∀ L : ℕ, ∃ t ≥ L, Start e t (E1 x L) := by
    intro L
    induction L with
    | zero => exact ⟨0, le_rfl, by simpa using start_zero e⟩
    | succ L ih =>
      obtain ⟨t, ht, hc⟩ := ih
      obtain ⟨ha, hda⟩ := phase1a hn x L
      obtain ⟨t₁, ht₁, h₁⟩ := single_progress' e ha (by simp [E1, E2])
        (fun j hj => by fin_cases j <;> simp_all [E1, E2]) (fun j hj => by
          fin_cases j
          · exact hda
          · exact absurd rfl hj)
        (by simp (disch := omega) [E1, E2, pos_eq_false]) hc
      obtain ⟨hb, hdb⟩ := phase1b hn x L
      obtain ⟨t₂, ht₂, h₂⟩ := single_progress' e hb (by simp [E1, E2])
        (fun j hj => by
          fin_cases j
          · exact absurd rfl hj
          · simp [E1, E2]; ring_nf)
        (fun j hj => by
          fin_cases j
          · exact absurd rfl hj
          · exact hdb)
        (by simp (disch := omega) [E1, E2, pos_eq_false]) h₁
      refine ⟨t₂, by omega, ?_⟩
      push_cast
      exact h₂
  intro i y t
  have : NeZero n := ⟨by omega⟩
  have hpos : ∀ L : ℕ, ((L : ℤ) : ZMod n) = ((y - x).val : ZMod n) - (i : ℕ) →
      ∃ t' ≥ L, (e.conf t' i).1 = y := by
    intro L hL
    obtain ⟨t', ht', hc, -⟩ := laps L
    refine ⟨t', ht', ?_⟩
    rw [hc]
    fin_cases i <;> simp [E1, pos] at hL ⊢ <;> push_cast at hL ⊢ <;> linear_combination hL
  obtain ⟨t', ht', hy⟩ := hpos (n * (t + 1) + (y - x).val - (i : ℕ)) (by
    have hi : (i : ℕ) ≤ 1 := by omega
    have : (i : ℕ) ≤ n * (t + 1) + (y - x).val := by nlinarith
    push_cast [this]
    rw [ZMod.natCast_self]; ring)
  refine ⟨t', ?_, hy⟩
  have : t + 1 ≤ n * (t + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hi : (i : ℕ) ≤ 1 := by omega
  omega

/-- **Theorem 1** in the survey's reading: every node is visited infinitely often. -/
theorem theorem1_async (hn : 5 ≤ n) (x : ZMod n) :
    SolvesA algorithm1 (E1 x 0) ExploresPerpA :=
  fun e => explores_of_every (by norm_num) (theorem1_async_every hn x e)

#print axioms theorem1_async_every
#print axioms theorem1_async

end MobilityMatters.Papers.Nagahama2023Ring
