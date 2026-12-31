module

public import MobilityMatters.Papers.Nagahama2023RingPerpetual

@[expose] public section

/-!
# Algorithm 2 of [Nagahama2023Ring]: three robots, two colours, terminating exploration under ASYNC (`φ = 2`)

Algorithm 2 (p. 8) with `φ = 2` (`i = 1`; rule `R2a` needs `1 ≤ i < j ≤ φ - 1` and is empty):

* `R1 : W ∅ (G) ∅ ∅ :: G, ←`;
* `R2b : W ∅ (G) ∅ W :: G, ← ∨ →`;
* `R3 : W ∅ (W) G X :: W, ←`;
* `R4 : X W (W) G X :: G, ⊥`;
* `R5 : ∅ ∅ (W) G X :: W, ←`;
* `R6 : W ∅ (G) G X :: G, ←` (`j = 0`) and `W ∅ (G) ∅ G :: G, ←` (`j = 1`).

The start is `W W G` (robots `r₁, r₂, r₃` on nodes `0, 1, 2`, the configuration `C_{0,0}` of
the paper).  The execution follows the proof of Theorem 4 (Fig. 2 (d)–(l)):

* `W W G`: only `r₂` is enabled (`R4`); it turns `G` without moving (`recolour_progress`: the
  phase is crossed as soon as it has computed);
* `W ∅ⁱ G ∅ʲ G ∅ʰ` with `h ≥ 2` (`Q x b i ℓ`: `r₁` on `b`, `r₂` on `b + 1 + i`, `r₃` on `ℓ`):
  if `i = 0` only `r₁` is enabled (`R5`) and moves away from `r₂`; if `i = 1` only `r₂` is
  enabled (`R1`, or `R6` while it sees `r₃`) and joins `r₁`.  The pair walks around the ring,
  one robot at a time, without changing colour (`single_progress`);
* `G ∅ W ∅ G` (`h = i = 1`): `r₂` and `r₃` are both enabled and move towards `r₁` **at the same
  time** (the paper: "since `r₂` and `r₃` can move at the same time, there exist multiple
  executions from this configuration in the ASYNC model.  However, since `r₂` and `r₃` continue
  to move toward `r₁` from different directions, their behaviors do not affect other robots");
  this is the lemma of independent movers (`movers_progress`): in every interleaving of their
  phases both arrive, while `r₁` stays disabled;
* `G W G`: no robot is enabled.  Every node has been visited.

| statement | Lean name |
|---|---|
| Algorithm 2 is well defined | `algorithm2_wellDefined` |
| **Theorem 4** (p. 8), from `W W G`, every `n ≥ 5`, under ASYNC | `theorem4_async` |
| **Theorem 4** on `C_4`, under ASYNC | `theorem4_async_four` |
| **Theorem 4**, from `W W G`, every `n ≥ 4` (the paper's range) | `theorem4_async_ge4` |

The paper states Theorem 4 for `n ≥ 4` and from every `C_{i,j}`; the algorithm designates its
start, so only `W W G` is formalised, on every `n ≥ 4`.  On `C_4` the views of radius two see
the opposite node twice and the execution is shorter (`theorem4_async_four`).
-/

namespace MobilityMatters.Papers.Nagahama2023Ring

open MobilityMatters.Papers.Ooshita2022Ring (Config occ Move Orient leftNode rightNode target
  mirrorAct Colour pos pos_sub_one pos_add_one pos_eq_true pos_eq_true_n pos_eq_true_n'
  occ_three)
open MobilityMatters.Papers.Ooshita2022Ring.Colour

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## The rule table -/

/-- The rules of Algorithm 2 with `φ = 2`, in the orientation in which they are written. -/
def alg2Rules (v : View2 Colour) : Option (Colour × Move) :=
  if v.colour = G ∧ v.own = {G} ∧ v.l2 = {W} ∧ v.l1 = 0 then
    if v.r1 = 0 ∧ v.r2 = {W} then some (G, .either)
    else if v.r1 = 0 ∧ v.r2 = 0 then some (G, .left)
    else if v.r1 = {G} then some (G, .left)
    else if v.r1 = 0 ∧ v.r2 = {G} then some (G, .left)
    else none
  else if v.colour = W ∧ v.own = {W} ∧ v.r1 = {G} then
    if v.l2 = {W} ∧ v.l1 = 0 then some (W, .left)
    else if v.l1 = {W} then some (G, .stay)
    else if v.l2 = 0 ∧ v.l1 = 0 then some (W, .left)
    else none
  else none

/-- **Algorithm 2**: a robot is enabled when its forward or backward view matches a guard. -/
def algorithm2 : Algo2 Colour := close2 alg2Rules

lemma alg2Rules_consistent : Consistent2 alg2Rules := by
  intro v a b h1 h2
  obtain ⟨l2, l1, o, r1, r2, c⟩ := v
  simp only [alg2Rules, View2.rev] at h1 h2
  split_ifs at h1 h2 <;> simp_all [mirrorAct, Move.mirror] <;> (subst_vars; rfl)

theorem algorithm2_wellDefined : WellDefined2 algorithm2 :=
  close2_wellDefined alg2Rules_consistent

/-! ## Positions on the ring -/

variable {n : ℕ}

lemma pos_eq_false2 {x : ZMod n} {d₁ d₂ : ℤ} (h0 : d₁ ≠ d₂) (hp : d₁ ≠ d₂ + n)
    (hm : d₂ ≠ d₁ + n) (hb : d₁ < d₂ + 2 * n) (hb' : d₂ < d₁ + 2 * n) :
    (pos x d₁ = pos x d₂) = False := by
  simp only [pos, add_right_inj, eq_iff_iff, iff_false]
  intro h
  have h0' : ((d₁ - d₂ : ℤ) : ZMod n) = 0 := by push_cast; rw [h, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0'
  obtain ⟨m, hm'⟩ := h0'
  have hN : (0 : ℤ) < n := by omega
  rcases (show m ≤ -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with h | h | h | h | h
  · nlinarith
  · subst h; apply hm; linarith
  · subst h; apply h0; linarith
  · subst h; apply hp; linarith
  · nlinarith

/-- The configuration `W ∅ⁱ G ∅ʲ G ∅ʰ`: `r₁` (`W`) on `b`, `r₂` (`G`) on `b + 1 + i`, `r₃`
(`G`) on `ℓ`. -/
def Q (x : ZMod n) (b i ℓ : ℤ) : Config (ZMod n) Colour 3 :=
  ![(pos x b, W), (pos x (b + 1 + i), G), (pos x ℓ, G)]

/-- The start `W W G`. -/
def S0 (x : ZMod n) : Config (ZMod n) Colour 3 := ![(pos x 0, W), (pos x 1, W), (pos x 2, G)]

/-- The terminal configuration `G W G`: `r₃` on `b - 1`, `r₁` on `b`, `r₂` on `b + 1`. -/
def Fin3 (x : ZMod n) (b : ℤ) : Config (ZMod n) Colour 3 :=
  ![(pos x b, W), (pos x (b + 1), G), (pos x (b - 1), G)]

/-- The last phase, with `r₂` arrived (`p`) or not, `r₃` arrived (`q`) or not. -/
def Mx (x : ZMod n) (b : ℤ) (p q : Bool) : Config (ZMod n) Colour 3 :=
  ![(pos x b, W), (pos x (if p then b + 1 else b + 2), G), (pos x (if q then b - 1 else b - 2), G)]

set_option hygiene false in
/-- Computes a view of radius two and evaluates the rule table. -/
macro "a2simp" : tactic =>
  `(tactic| simp (disch := omega) [alg2Rules, View2.rev, view2, occ_three, Q, S0, Fin3, Mx,
    left2, right2, leftNode, rightNode, pos_sub_one, pos_add_one, pos_sub_two, pos_add_two,
    pos_eq_false2, pos_eq_true, pos_eq_true_n, pos_eq_true_n', add_assoc])

set_option hygiene false in
/-- A robot matched by no rule. -/
macro "a2dis" : tactic =>
  `(tactic| exact disabled_of algorithm2_wellDefined (o := .fwd)
      (close2_none (by a2simp) (by a2simp)))

/-! ## The phases -/

/-- **The start**: in `W W G` only `r₂` is enabled (`R4`); it turns `G`. -/
lemma phase_start (hn : 5 ≤ n) (x : ZMod n) :
    (∀ d, newPos2 algorithm2 (S0 x) 1 d = Q x 0 0 2 1) ∧
      Disabled2 algorithm2 (S0 x) 0 ∧ Disabled2 algorithm2 (S0 x) 2 := by
  refine ⟨fun d => ?_, by a2dis, by a2dis⟩
  rw [newPos2_of_rule (col := G) (mv := .stay) algorithm2_wellDefined (o := .fwd)
    (close2_of_some (by a2simp))]
  simp [S0, Q, target]

/-- **Phase (a)**: `W G ... G` with at least two free nodes before `r₁` (`h ≥ 2`): only `r₁`
is enabled (`R5`); it moves away from `r₂`. -/
lemma phase_a (x : ZMod n) {b ℓ : ℤ} (hh : 3 ≤ b - ℓ) (hj : b - ℓ + 2 ≤ n) :
    (∀ d, newPos2 algorithm2 (Q x b 0 ℓ) 0 d = Q x (b - 1) 1 ℓ 0) ∧
      Disabled2 algorithm2 (Q x b 0 ℓ) 1 ∧ Disabled2 algorithm2 (Q x b 0 ℓ) 2 := by
  rcases (show (n : ℤ) = b - ℓ + 2 ∨ (n : ℤ) = b - ℓ + 3 ∨ b - ℓ + 4 ≤ n by omega)
    with hj' | hj' | hj'
  all_goals
    refine ⟨fun d => ?_, by a2dis, by a2dis⟩
    rw [newPos2_of_rule (col := W) (mv := .left) algorithm2_wellDefined (o := .fwd)
      (close2_of_some (by a2simp))]
    simp [Q, target, leftNode, pos_sub_one]

/-- **Phase (b)**: `W ∅ G ... G` with `h ≥ 2`: only `r₂` is enabled (`R1`, or `R6` while it
sees `r₃`); it joins `r₁`. -/
lemma phase_b (x : ZMod n) {b ℓ : ℤ} (hh : 3 ≤ b - ℓ) (hj : b - ℓ + 3 ≤ n) :
    (∀ d, newPos2 algorithm2 (Q x b 1 ℓ) 1 d = Q x b 0 ℓ 1) ∧
      Disabled2 algorithm2 (Q x b 1 ℓ) 0 ∧ Disabled2 algorithm2 (Q x b 1 ℓ) 2 := by
  rcases (show (n : ℤ) = b - ℓ + 3 ∨ (n : ℤ) = b - ℓ + 4 ∨ b - ℓ + 5 ≤ n by omega)
    with hj' | hj' | hj'
  all_goals
    refine ⟨fun d => ?_, by a2dis, by a2dis⟩
    rw [newPos2_of_rule (col := G) (mv := .left) algorithm2_wellDefined (o := .fwd)
      (close2_of_some (by a2simp))]
    simp [Q, target, leftNode, pos_sub_one]

lemma mix_last (x : ZMod n) (b : ℤ) (bv : Fin 3 → Bool) :
    mix (Q x b 1 (b - 2)) (Fin3 x b) bv = Mx x b (bv 1) (bv 2) := by
  funext j
  fin_cases j <;> simp [mix, Q, Fin3, Mx] <;> split_ifs <;> simp <;> ring_nf

set_option maxHeartbeats 2000000 in
/-- **The last phase** (`G ∅ W ∅ G`): `r₂` and `r₃` move towards `r₁`, in any interleaving,
while `r₁` stays disabled. -/
lemma phase_last (hn : 5 ≤ n) (x : ZMod n) (b : ℤ) :
    MoversData algorithm2 (Q x b 1 (b - 2)) (Fin3 x b) := by
  refine ⟨fun j => by fin_cases j <;> rfl, fun bv j hP hbj hne d => ?_, fun bv j hP hj => ?_⟩
  · rw [mix_last]
    have h0 : j ≠ 0 := by rintro rfl; exact hne (by simp [Q, Fin3])
    rcases (show (n : ℤ) = 5 ∨ (n : ℤ) = 6 ∨ 7 ≤ (n : ℤ) by omega) with hn' | hn' | hn'
    all_goals
      fin_cases j
      · exact absurd rfl h0
      · simp only [Fin.isValue, Fin.mk_one] at hbj
        rw [hbj]
        cases hq : bv 2
        all_goals
          rw [newPos2_of_rule (col := G) (mv := .left) algorithm2_wellDefined (o := .fwd)
            (close2_of_some (by a2simp))]
          simp [Mx, Fin3, target, leftNode, pos_sub_one]
          ring_nf
      · simp only [Fin.isValue, Fin.reduceFinMk] at hbj
        rw [hbj]
        cases hq : bv 1
        all_goals
          rw [newPos2_of_rule (col := G) (mv := .left) algorithm2_wellDefined (o := .bwd)
            (close2_of_some (by a2simp))]
          simp [Mx, Fin3, target, leftNode, pos_add_one]
          ring_nf
  · rw [mix_last]
    have hI1 : Q x b 1 (b - 2) 1 ≠ Fin3 x b 1 := by
      simp (disch := omega) [Q, Fin3, pos_eq_false2, add_assoc]
    have hI2 : Q x b 1 (b - 2) 2 ≠ Fin3 x b 2 := by
      simp (disch := omega) [Q, Fin3, pos_eq_false2]
    rcases (show (n : ℤ) = 5 ∨ (n : ℤ) = 6 ∨ 7 ≤ (n : ℤ) by omega) with hn' | hn' | hn'
    all_goals
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with rfl | rfl | rfl
      · cases hp : bv 1 <;> cases hq : bv 2 <;> a2dis
      · cases hp : bv 1
        · exfalso
          rw [hp] at hj
          simp only [Bool.false_eq_true, false_or] at hj
          exact hI1 hj
        · cases hq : bv 2 <;> a2dis
      · cases hq : bv 2
        · exfalso
          rw [hq] at hj
          simp only [Bool.false_eq_true, false_or] at hj
          exact hI2 hj
        · cases hp : bv 1 <;> a2dis

/-- **The end**: in `G W G` no robot is enabled. -/
lemma phase_end (hn : 5 ≤ n) (x : ZMod n) (b : ℤ) : NoEnabled2 algorithm2 (Fin3 x b) := by
  intro j
  fin_cases j <;> exact act2_none_of algorithm2_wellDefined (o := .fwd)
    (close2_none (by a2simp) (by a2simp))

/-! ## The theorem -/

/-- After the start phase and `m` cycles of the pair (`m ≤ n - 5`), the execution is at the
start of phase (a) with `r₁` on `-m` and `r₃` on `2 - n`. -/
lemma laps2 (hn : 5 ≤ n) (x : ZMod n) (e : AExec algorithm2 (S0 x)) :
    ∀ m : ℕ, m ≤ n - 5 → ∃ t, Start e t (Q x (-(m : ℤ)) 0 (2 - n)) := by
  intro m
  induction m with
  | zero =>
    intro _
    obtain ⟨hs, hd0, hd2⟩ := phase_start hn x
    obtain ⟨t, -, h⟩ := recolour_progress e hs (by simp [S0, Q])
      (fun j hj => by fin_cases j <;> simp_all [S0, Q])
      (fun j hj => by
        fin_cases j
        · exact hd0
        · exact absurd rfl hj
        · exact hd2) (start_zero e)
    refine ⟨t, ?_⟩
    have : Q x 0 0 2 = Q x (-((0 : ℕ) : ℤ)) 0 (2 - n) := by
      simp only [Q, Nat.cast_zero, neg_zero]
      rw [of_eq_true (pos_eq_true_n (x := x) (d₁ := 2) (d₂ := 2 - n) (by ring))]
    rw [← this]; exact h
  | succ m ih =>
    intro hm
    obtain ⟨t, hc⟩ := ih (by omega)
    obtain ⟨ha, hda1, hda2⟩ := phase_a x (b := -(m : ℤ)) (ℓ := 2 - n) (by omega) (by omega)
    obtain ⟨t₁, -, h₁⟩ := single_progress e ha (by simp [Q])
      (fun j hj => by
        fin_cases j
        · exact absurd rfl hj
        · simp [Q]
        · simp [Q])
      (fun j hj => by
        fin_cases j
        · exact absurd rfl hj
        · exact hda1
        · exact hda2) hc
    obtain ⟨hb, hdb0, hdb2⟩ := phase_b x (b := -(m : ℤ) - 1) (ℓ := 2 - n) (by omega) (by omega)
    obtain ⟨t₂, -, h₂⟩ := single_progress e hb (by simp [Q])
      (fun j hj => by
        fin_cases j
        · simp [Q]
        · exact absurd rfl hj
        · simp [Q])
      (fun j hj => by
        fin_cases j
        · exact hdb0
        · exact absurd rfl hj
        · exact hdb2) h₁
    refine ⟨t₂, ?_⟩
    have : -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [← this]; exact h₂

/-- **Theorem 4** (p. 8) with `φ = 2`, from `W W G`, every `n ≥ 5`, under every fair ASYNC
scheduler: the robots visit every node and terminate. -/
theorem theorem4_async (hn : 5 ≤ n) (x : ZMod n) : SolvesA algorithm2 (S0 x) ExploresTermA := by
  intro e
  have hL := laps2 hn x e
  -- the end of the walk
  obtain ⟨t, hc⟩ := hL (n - 5) le_rfl
  have hb5 : -((n - 5 : ℕ) : ℤ) = 5 - n := by push_cast [show 5 ≤ n from hn]; ring
  rw [hb5] at hc
  obtain ⟨ha, hda1, hda2⟩ := phase_a x (b := 5 - n) (ℓ := 2 - n) (by omega) (by omega)
  obtain ⟨t₁, -, h₁⟩ := single_progress e ha (by simp [Q])
    (fun j hj => by
      fin_cases j
      · exact absurd rfl hj
      · simp [Q]
      · simp [Q])
    (fun j hj => by
      fin_cases j
      · exact absurd rfl hj
      · exact hda1
      · exact hda2) hc
  have hQ : Q x (5 - n - 1) 1 (2 - n) = Q x (4 - n) 1 (4 - n - 2) := by
    simp only [Q]; ring_nf
  rw [hQ] at h₁
  obtain ⟨t₂, -, h₂⟩ := movers_progress e (phase_last hn x (4 - n)) h₁
  refine ⟨fun z => ?_, terminates_of_start2 e (phase_end hn x _) h₂⟩
  -- every node is visited
  have : NeZero n := ⟨by omega⟩
  have hz : z = pos x ((z - x).val : ℤ) := by
    simp only [pos]; push_cast; rw [ZMod.natCast_zmod_val]; ring
  have hd := ZMod.val_lt (z - x)
  set d := (z - x).val with hdd
  rw [hz]
  have h0 := start_zero e
  by_cases hd2 : d ≤ 2
  · rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with h | h | h
    · exact ⟨0, 0, by rw [h0.1, h]; simp [S0]⟩
    · exact ⟨0, 1, by rw [h0.1, h]; simp [S0]⟩
    · exact ⟨0, 2, by rw [h0.1, h]; simp [S0]⟩
  · by_cases hd3 : d = 3
    · refine ⟨t₂, 2, ?_⟩
      rw [h₂.1, hd3]
      simp only [Fin3, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      exact of_eq_true (pos_eq_true_n' (by push_cast; ring))
    · by_cases hd4 : d = 4
      · refine ⟨t₂, 0, ?_⟩
        rw [h₂.1, hd4]
        simp only [Fin3, Matrix.cons_val_zero]
        exact of_eq_true (pos_eq_true_n' (by push_cast; ring))
      · obtain ⟨t', hc'⟩ := hL (n - d) (by omega)
        refine ⟨t', 0, ?_⟩
        rw [hc'.1]
        simp only [Q, Matrix.cons_val_zero]
        exact of_eq_true (pos_eq_true_n' (by push_cast [show d ≤ n by omega]; ring))

#print axioms theorem4_async

/-! ## The ring of four nodes

The paper states Theorem 4 for `n ≥ 4`.  On `C_4` a view of radius two sees the opposite node
on both sides, and the execution from `W W G` is shorter: after `R4` the configuration
`W G G ∅` lets only `r₃` move (onto the free node), and `G W G` is terminal. -/

/-- **The start on `C_4`**: as on larger rings, only `r₂` is enabled (`R4`); it turns `G`. -/
lemma phase_start4 (x : ZMod 4) :
    (∀ d, newPos2 algorithm2 (S0 x) 1 d = Q x 0 0 2 1) ∧
      Disabled2 algorithm2 (S0 x) 0 ∧ Disabled2 algorithm2 (S0 x) 2 := by
  refine ⟨fun d => ?_, by a2dis, by a2dis⟩
  rw [newPos2_of_rule (col := G) (mv := .stay) algorithm2_wellDefined (o := .fwd)
    (close2_of_some (by a2simp))]
  simp [S0, Q, target]

/-- **The single move on `C_4`**: in `W G G ∅` the node opposite `r₂` is seen by `r₃` on both
sides (`l2 = r2`), so `r₃` sees `W ∅ (G) G W` backwards and moves onto the free node (`R6`,
`j = 0`); `r₁` and `r₂` are disabled.  The result is `G W G` (`Fin3`). -/
lemma phase_four (x : ZMod 4) :
    (∀ d, newPos2 algorithm2 (Q x 0 0 2) 2 d = Fin3 x 0 2) ∧
      Disabled2 algorithm2 (Q x 0 0 2) 0 ∧ Disabled2 algorithm2 (Q x 0 0 2) 1 := by
  refine ⟨fun d => ?_, by a2dis, by a2dis⟩
  rw [newPos2_of_rule (col := G) (mv := .left) algorithm2_wellDefined (o := .bwd)
    (close2_of_some (by a2simp))]
  simp only [Q, Fin3, target, leftNode, pos_add_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  norm_num
  exact of_eq_true (pos_eq_true_n (by norm_num))

/-- **The end on `C_4`**: in `G W G ∅` no robot is enabled. -/
lemma phase_end4 (x : ZMod 4) (b : ℤ) : NoEnabled2 algorithm2 (Fin3 x b) := by
  intro j
  fin_cases j <;> exact act2_none_of algorithm2_wellDefined (o := .fwd)
    (close2_none (by a2simp) (by a2simp))

/-- **Theorem 4** (p. 8) with `φ = 2` on the ring of **four** nodes, from `W W G`, under every
fair ASYNC scheduler: `r₂` turns `G`, then `r₃` alone moves onto the last node, and no robot is
enabled in `G W G`. -/
theorem theorem4_async_four (x : ZMod 4) : SolvesA algorithm2 (S0 x) ExploresTermA := by
  intro e
  obtain ⟨hs, hd0, hd2⟩ := phase_start4 x
  obtain ⟨t₁, -, h₁⟩ := recolour_progress e hs (by simp [S0, Q])
    (fun j hj => by fin_cases j <;> simp_all [S0, Q])
    (fun j hj => by
      fin_cases j
      · exact hd0
      · exact absurd rfl hj
      · exact hd2) (start_zero e)
  obtain ⟨hm, hm0, hm1⟩ := phase_four x
  obtain ⟨t₂, -, h₂⟩ := single_progress e hm (by simp [Q, Fin3])
    (fun j hj => by
      fin_cases j
      · simp [Q, Fin3]
      · simp [Q, Fin3]
      · exact absurd rfl hj)
    (fun j hj => by
      fin_cases j
      · exact hm0
      · exact hm1
      · exact absurd rfl hj) h₁
  refine ⟨fun z => ?_, terminates_of_start2 e (phase_end4 x _) h₂⟩
  have h0 := start_zero e
  have hz : z = pos x ((z - x).val : ℤ) := by
    simp only [pos]; push_cast; rw [ZMod.natCast_zmod_val]; ring
  have hd := ZMod.val_lt (z - x)
  set d := (z - x).val with hdd
  rw [hz]
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with h | h | h | h
  · exact ⟨0, 0, by rw [h0.1, h]; simp [S0]⟩
  · exact ⟨0, 1, by rw [h0.1, h]; simp [S0]⟩
  · exact ⟨0, 2, by rw [h0.1, h]; simp [S0]⟩
  · refine ⟨t₂, 2, ?_⟩
    rw [h₂.1, h]
    simp only [Fin3, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact of_eq_true (pos_eq_true_n' (by norm_num))

/-- **Theorem 4** (p. 8) with `φ = 2`, from `W W G`, **every `n ≥ 4`** (the paper's range),
under every fair ASYNC scheduler. -/
theorem theorem4_async_ge4 (hn : 4 ≤ n) (x : ZMod n) :
    SolvesA algorithm2 (S0 x) ExploresTermA := by
  rcases (show n = 4 ∨ 5 ≤ n by omega) with rfl | h5
  · exact theorem4_async_four x
  · exact theorem4_async h5 x

#print axioms theorem4_async_ge4


end MobilityMatters.Papers.Nagahama2023Ring
