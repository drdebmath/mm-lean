module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre leaves the square, the star moves to its centre, Q = stay, R = a fresh direction

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1489
(`path3_bad_endOut_high_cOut_tCentre_qStay`, `HypercubeUPath3EndOutHighCOutTAQStay.lean`), split by
the answer `R` of the rule at the view of the robot at `y` (frame `1`) after three single robots in
the RR order `y, x, z` moved: the centre to `flipR y f`, the leaf `x` to `y`, the endpoint `z` to
`flipR (flipR y a) b`; then the robot at `flipR y f` stayed (`hQ`).  The robot at `y` sees `y`, its
neighbour `flipR y f` and `flipR (flipR y a) b` at distance 2.  Branch: the robot at `y` leaves along a coordinate `g` other than `a`, `b`, `f` (`hR`).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, the robot at the bent view stays, then the robot at `y` leaves along a fresh coordinate | `path3_bad_endOut_high_cOut_tCentre_qStay_rOut` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQStayROut

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- A vertex of the `d`-dimensional hypercube, as a word of length `d` over `Bool`, indexed by `Fin d`. -/
abbrev RoWord (d : ℕ) := Fin d → Bool

/-- Flipping the coordinate `i` of `p` changes the value at `i`, so `flipR p i ≠ p`. -/
private theorem roFlip_ne {d : ℕ} (p : RoWord d) (i : Fin d) : flipR p i ≠ p := by
  intro h
  have he := congrFun h i
  cases hp : p i <;> simp [flipR, hp] at he

/-- Flipping the coordinates `i` and `j` of `p` in either order gives the same word: `flipR (flipR p i) j = flipR (flipR p j) i`. -/
private theorem roFlip_comm {d : ℕ} (p : RoWord d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i := by
  funext l
  by_cases hi : l = i <;> by_cases hj : l = j <;> cases hp : p l <;>
    simp [flipR, hi, hj, hp]

/-- For fixed `p`, flipping is injective in the coordinate: if `flipR p i = flipR p j` then `i = j`. -/
private theorem roFlip_injective {d : ℕ} (p : RoWord d) :
    Function.Injective (flipR p) := by
  intro i j h
  by_contra hn
  have he := congrFun h i
  cases hp : p i <;> simp [flipR, hn, hp] at he

/-- With `i ≠ j`, a single flip `flipR p l` differs from the double flip `flipR (flipR p i) j`, for every coordinate `l`. -/
private theorem roFlip_ne_two {d : ℕ} (p : RoWord d) {i j : Fin d}
    (hij : i ≠ j) (l : Fin d) : flipR p l ≠ flipR (flipR p i) j := by
  intro h
  by_cases hl : l = i
  · subst l
    exact roFlip_ne _ _ h.symm
  · have he := congrFun h i
    cases hp : p i <;> simp [flipR, hp, hij, Ne.symm hl] at he

/-- `roNear p q` holds when `q` is obtained from `p` by flipping exactly one coordinate `i`, i.e. `flipR p i = q` for some `i`. -/
def roNear {d : ℕ} (p q : RoWord d) : Prop :=
  ∃ i, flipR p i = q

/-- `roClose p q` holds when `q` is `p` itself, is one flip from `p` (`roNear p q`), or is two flips from `p`: `flipR (flipR p i) j = q` for some coordinates `i` and `j`. -/
def roClose {d : ℕ} (p q : RoWord d) : Prop :=
  p = q ∨ roNear p q ∨ ∃ i j, flipR (flipR p i) j = q

/-- `roNear` is symmetric: from `h : roNear p q`, witnessed by a coordinate `i`, flipping that same coordinate of `q` returns `p`. -/
private theorem roNear_symm {d : ℕ} {p q : RoWord d} (h : roNear p q) : roNear q p := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, by rw [← hi, flipR_flipR]⟩

/-- `roClose` is symmetric: equality reverses, a single flip reverses by `roNear_symm`, and a double flip `i` then `j` reverses as `j` then `i`. -/
private theorem roClose_symm {d : ℕ} {p q : RoWord d} (h : roClose p q) : roClose q p := by
  rcases h with he | ha | ⟨i, j, hh⟩
  · exact Or.inl he.symm
  · exact Or.inr (Or.inl (roNear_symm ha))
  · exact Or.inr (Or.inr ⟨j, i, by rw [← hh, flipR_flipR, flipR_flipR]⟩)

/-- The transported word of `w` under the coordinate permutation `π`, sending the base word `s` to `t`: at coordinate `l` it is `xor (t l) (xor (s (π.symm l)) (w (π.symm l)))`, i.e. the word `w` re-indexed by `π.symm` and xor-translated by `t` minus `s`. -/
def roMap {d : ℕ} (s t : RoWord d) (π : Equiv.Perm (Fin d)) (w : RoWord d) :
    RoWord d :=
  fun l => xor (t l) (xor (s (π.symm l)) (w (π.symm l)))

/-- The base word is sent to its target: `roMap s t π s = t`, since the two occurrences of `s (π.symm l)` cancel coordinatewise. -/
private theorem roMap_base {d : ℕ} (s t : RoWord d) (π : Equiv.Perm (Fin d)) :
    roMap s t π s = t := by
  funext l
  unfold roMap
  cases t l <;> cases s (π.symm l) <;> rfl

/-- With the identity permutation, `roMap p q 1 q = p`: the base word `p` and target `q` exchange roles, and the two occurrences of `q l` cancel coordinatewise. -/
private theorem roMap_exchange {d : ℕ} (p q : RoWord d) : roMap p q 1 q = p := by
  funext l
  change xor (q l) (xor (p l) (q l)) = p l
  cases p l <;> cases q l <;> rfl

/-- Transporting a flipped word is flipping the transported word at the permuted coordinate: `roMap s t π (flipR w i) = flipR (roMap s t π w) (π i)`. The permutation `π` sends the flipped coordinate `i` to `π i`. -/
private theorem roMap_flip {d : ℕ} (s t : RoWord d) (π : Equiv.Perm (Fin d))
    (w : RoWord d) (i : Fin d) :
    roMap s t π (flipR w i) = flipR (roMap s t π w) (π i) := by
  funext l
  simp only [roMap, flipR, Equiv.symm_apply_eq]
  cases t l <;> cases s (π.symm l) <;> cases w (π.symm l) <;>
    cases decide (l = π i) <;> rfl

/-- Transport by `roMap s t π` is injective: `roMap s t π v = roMap s t π w ↔ v = w`. -/
private theorem roMap_inj {d : ℕ} (s t : RoWord d) (π : Equiv.Perm (Fin d))
    {v w : RoWord d} : roMap s t π v = roMap s t π w ↔ v = w := by
  constructor
  · intro h
    funext l
    have he := congrFun h (π l)
    simp only [roMap, Equiv.symm_apply_apply] at he
    revert he
    cases t (π l) <;> cases s l <;> cases v l <;> cases w l <;> decide
  · intro h
    rw [h]

/-- Transport commutes with framing: framing `p` under the identity permutation by `z` and then transporting by `roMap s t π` gives framing the transported word `roMap s t π p` under `π` by the same `z`: `roMap s t π (hframe p 1 z) = hframe (roMap s t π p) π z`. -/
private theorem roMap_frame {d : ℕ} (s t : RoWord d) (π : Equiv.Perm (Fin d))
    (p z : RoWord d) : roMap s t π (hframe p 1 z) = hframe (roMap s t π p) π z := by
  funext l
  change xor (t l) (xor (s (π.symm l)) (xor (p (π.symm l)) (z (π.symm l)))) =
    xor (xor (t l) (xor (s (π.symm l)) (p (π.symm l)))) (z (π.symm l))
  cases t l <;> cases s (π.symm l) <;> cases p (π.symm l) <;>
    cases z (π.symm l) <;> rfl

/-- The destination for a move to coordinate `j` under the frame `π` is the flip of `p` at the permuted coordinate: `hdest p π (some j) = flipR p (π j)`. -/
private theorem roDest_some {d : ℕ} (p : RoWord d) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    hdest p π (some j) = flipR p (π j) := by
  funext l
  simp [hdest, hframe, unitW, flipR, Equiv.symm_apply_eq]

/-- The `.none` view of configuration `c` at `p` under frame `π`, evaluated at offset `z`, is `1` when some entry `c r` equals the framed position `hframe p π z`, and `0` otherwise. -/
private theorem roView_value {d k : ℕ} (c : Fin k → RoWord d) (p : RoWord d)
    (π : Equiv.Perm (Fin d)) (z : RoWord d) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 := by
  show min (hcount c (hframe p π z)) 1 = _
  unfold hcount
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    have hp : 0 < (Finset.univ.filter (fun j => c j = hframe p π z)).card :=
      Finset.card_pos.mpr ⟨r, by simp [hr]⟩
    omega
  · have he : Finset.univ.filter (fun j => c j = hframe p π z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun r _ hr => h ⟨r, hr⟩)
    simp [he]

/-- A word occurs in the three-entry list `![p, q, r]` exactly when it equals one of `p`, `q` or `r`: `(∃ j : Fin 3, (![p, q, r] : Fin 3 → RoWord d) j = w) ↔ w = p ∨ w = q ∨ w = r`. -/
private theorem roThree_occ {d : ℕ} (p q r w : RoWord d) :
    (∃ j : Fin 3, (![p, q, r] : Fin 3 → RoWord d) j = w) ↔
      w = p ∨ w = q ∨ w = r := by
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl hj.symm
    · exact Or.inr (Or.inl hj.symm)
    · exact Or.inr (Or.inr hj.symm)
  · rintro (h | h | h)
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩

/-- Transport preserves the shape of a three-entry view. If membership in `{p, q, r}` is equivalent to membership in the `roMap s t π`-images of `A`, `B` and `C`, then the `.none` view of `![p, q, r]` at the transported word `roMap s t π v` under frame `π` equals the `.none` view of `![A, B, C]` at `v` under the identity frame. -/
private theorem roView_shape {d : ℕ} (s t : RoWord d) (π : Equiv.Perm (Fin d))
    (v A B C p q r : RoWord d)
    (h : ∀ w, (w = p ∨ w = q ∨ w = r) ↔
      (w = roMap s t π A ∨ w = roMap s t π B ∨ w = roMap s t π C)) :
    hview .none ![p, q, r] (roMap s t π v) π = hview .none ![A, B, C] v 1 := by
  funext z
  simp only [roView_value, ← roMap_frame, roThree_occ]
  apply if_congr _ rfl rfl
  rw [h]
  simp only [roMap_inj]

/-- The destination reached by rule `u` from `p`, with the other positions `q` and `r`, under frame `π`: feed the `.none` view of `![p, q, r]` at `p` under `π` to `u.move d`, and convert the result with `hdest p π`. -/
def roMove {d : ℕ} (u : HRule) (p q r : RoWord d) (π : Equiv.Perm (Fin d)) :
    RoWord d :=
  hdest p π (u.move d (hview .none ![p, q, r] p π))

/-- Swapping the other two positions does not change the move: `roMove u p q r π = roMove u p r q π`, because the views of `![p, q, r]` and `![p, r, q]` at `p` under `π` coincide. -/
private theorem roMove_comm {d : ℕ} (u : HRule) (p q r : RoWord d)
    (π : Equiv.Perm (Fin d)) : roMove u p q r π = roMove u p r q π := by
  have hv : hview .none ![p, q, r] p π = hview .none ![p, r, q] p π := by
    funext z
    simp only [roView_value, roThree_occ]
    apply if_congr _ rfl rfl
    tauto
  unfold roMove
  rw [hv]

/-- A move that leaves `p` goes to a neighbouring word: if `roMove u p q r π ≠ p`, then `roNear p (roMove u p q r π)`, i.e. the destination is `flipR p (π j)` for the coordinate `j` chosen by the rule. -/
private theorem roMove_near {d : ℕ} (u : HRule) (p q r : RoWord d)
    (π : Equiv.Perm (Fin d)) (h : roMove u p q r π ≠ p) :
    roNear p (roMove u p q r π) := by
  unfold roMove at h ⊢
  generalize u.move d (hview .none ![p, q, r] p π) = m at h ⊢
  cases m with
  | none => exact (h rfl).elim
  | some j => exact ⟨π j, (roDest_some p π j).symm⟩

/-- Protection frame for a near pair. Assume `a ≠ b`, `e ≠ a`, `f ≠ a` and `f ≠ b`, and that `u` behaves as prescribed on the three identity-frame views in `hE`, `hC` and `hQ`: it moves from `flipR y a` in configuration `![flipR y a, y, flipR y b]` to `some e`, from `y` in that configuration to `some f`, and stays (`none`) from `flipR y f` in configuration `![flipR y f, y, flipR (flipR y a) b]`. For distinct `p`, `q`, `r` with `roNear p q` and `roClose q r`, some frame `π` makes the move from `p` avoid both `q` and `r`: `∃ π, roMove u p q r π ≠ q ∧ roMove u p q r π ≠ r`. -/
private theorem roProtect {d : ℕ} (u : HRule) (y : RoWord d) (a b e f : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (hfa : f ≠ a) (hfb : f ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = none)
    (p q r : RoWord d) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hn : roNear p q) (hc : roClose q r) :
    ∃ π, roMove u p q r π ≠ q ∧ roMove u p q r π ≠ r := by
  obtain ⟨i, hi⟩ := hn
  have hback : flipR q i = p := by rw [← hi, flipR_flipR]
  have centre (j : Fin d) (hj : flipR p j = r) (hij : i ≠ j) :
      ∃ π, roMove u p q r π ≠ q ∧ roMove u p q r π ≠ r := by
    obtain ⟨π, ha, hb⟩ := exists_perm_two hab hij
    have hma : roMap y p π (flipR y a) = q := by
      rw [roMap_flip, roMap_base, ha, hi]
    have hmb : roMap y p π (flipR y b) = r := by
      rw [roMap_flip, roMap_base, hb, hj]
    have hv : hview .none ![p, q, r] p π =
        hview .none ![flipR y a, y, flipR y b] y 1 := by
      simpa only [roMap_base] using
        (roView_shape y p π y (flipR y a) y (flipR y b) p q r (by
          intro w
          rw [hma, roMap_base, hmb]
          tauto))
    refine ⟨π, ?_⟩
    unfold roMove
    rw [hv, hC, roDest_some]
    exact ⟨fun h => hfa (π.injective ((roFlip_injective p) (h.trans (hi.symm.trans (congrArg (flipR p) ha.symm))))),
      fun h => hfb (π.injective ((roFlip_injective p) (h.trans (hj.symm.trans (congrArg (flipR p) hb.symm)))))⟩
  rcases hc with hh | ⟨j, hj⟩ | ⟨j, l, hjl⟩
  · exact (hqr hh).elim
  · have hij : i ≠ j := by
      intro h
      subst j
      exact hpr (hback.symm.trans hj)
    obtain ⟨π, ha, hb⟩ := exists_perm_two hab hij
    have hma : roMap y q π (flipR y a) = p := by
      rw [roMap_flip, roMap_base, ha, hback]
    have hmb : roMap y q π (flipR y b) = r := by
      rw [roMap_flip, roMap_base, hb, hj]
    have hv : hview .none ![p, q, r] p π =
        hview .none ![flipR y a, y, flipR y b] (flipR y a) 1 := by
      simpa only [hma] using
        (roView_shape y q π (flipR y a) (flipR y a) y (flipR y b) p q r (by
          intro w
          rw [hma, roMap_base, hmb]))
    refine ⟨π, ?_⟩
    unfold roMove
    rw [hv, hE, roDest_some]
    constructor
    · intro h
      apply hea
      apply π.injective
      apply roFlip_injective p
      rwa [ha, hi]
    · rw [← hj, ← hi]
      exact roFlip_ne_two p hij (π e)
  · have hjl' : j ≠ l := by
      intro h
      subst l
      rw [flipR_flipR] at hjl
      exact hqr hjl
    by_cases hij : i = j
    · subst j
      exact centre l (by simpa only [hback] using hjl) hjl'
    by_cases hil : i = l
    · subst l
      rw [roFlip_comm q j i, hback] at hjl
      exact centre j hjl hij
    obtain ⟨π, ha, hb, hf⟩ := exists_perm_three hab hfa.symm hfb.symm hjl' (Ne.symm hij) (Ne.symm hil)
    have hmf : roMap y q π (flipR y f) = p := by
      rw [roMap_flip, roMap_base, hf, hback]
    have hmab : roMap y q π (flipR (flipR y a) b) = r := by
      rw [roMap_flip, roMap_flip, roMap_base, ha, hb, hjl]
    have hv : hview .none ![p, q, r] p π =
        hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1 := by
      simpa only [hmf] using
        (roView_shape y q π (flipR y f) (flipR y f) y (flipR (flipR y a) b) p q r (by
          intro w
          rw [hmf, roMap_base, hmab]))
    refine ⟨π, ?_⟩
    unfold roMove
    rw [hv, hQ]
    exact ⟨hpq, hpr⟩

/-- The rule `u` can stay at `p` when the other two positions coincide at `q`: there is a frame `π` with `u.move d (hview .none ![p, q, q] p π) = none`. -/
def roStays {d : ℕ} (u : HRule) (p q : RoWord d) : Prop :=
  ∃ π, u.move d (hview .none ![p, q, q] p π) = none

/-- The three positions are listed in the order of the upcoming activations. -/
def roGood {d : ℕ} (u : HRule) (p q r : RoWord d) : Prop :=
  (p ≠ q ∧ p ≠ r ∧ q ≠ r) ∨
  (p = q ∧ p ≠ r ∧ ¬ roNear p r) ∨
  (p = r ∧ p ≠ q ∧ ¬ roNear p q) ∨
  (q = r ∧ p ≠ q ∧ ¬ roNear p q ∧ (¬ roClose p q ∨ roStays u p q))

private theorem roGood_next {d : ℕ} (u : HRule)
    (protect : ∀ p q r : RoWord d, p ≠ q → p ≠ r → q ≠ r →
      roNear p q → roClose q r → ∃ π, roMove u p q r π ≠ q ∧ roMove u p q r π ≠ r)
    (p q r : RoWord d) (hg : roGood u p q r) :
    ∃ π, roGood u q r (roMove u p q r π) := by
  rcases hg with ⟨hpq, hpr, hqr⟩ | ⟨he, hpr, hnr⟩ | ⟨he, hpq, hnq⟩ |
    ⟨he, hpq, hnq, hfar⟩
  · have hex : ∃ π, (roMove u p q r π = q → ¬ roClose q r) ∧
        (roMove u p q r π = r → ¬ roClose r q) := by
      by_cases hq : roNear p q ∧ roClose q r
      · obtain ⟨π, h₁, h₂⟩ := protect p q r hpq hpr hqr hq.1 hq.2
        exact ⟨π, fun h => (h₁ h).elim, fun h => (h₂ h).elim⟩
      by_cases hr : roNear p r ∧ roClose r q
      · obtain ⟨π, h₁, h₂⟩ := protect p r q hpr hpq (Ne.symm hqr) hr.1 hr.2
        rw [roMove_comm u p r q π] at h₁ h₂
        exact ⟨π, fun h => (h₂ h).elim, fun h => (h₁ h).elim⟩
      refine ⟨1, ?_, ?_⟩
      · intro hm hc
        apply hq
        have hn := roMove_near u p q r 1 (fun h => hpq (h.symm.trans hm))
        rw [hm] at hn
        exact ⟨hn, hc⟩
      · intro hm hc
        apply hr
        have hn := roMove_near u p q r 1 (fun h => hpr (h.symm.trans hm))
        rw [hm] at hn
        exact ⟨hn, hc⟩
    obtain ⟨π, hq, hr⟩ := hex
    refine ⟨π, ?_⟩
    by_cases hm : roMove u p q r π = q
    · rw [hm]
      exact Or.inr (Or.inr (Or.inl ⟨rfl, hqr, fun h => hq hm (Or.inr (Or.inl h))⟩))
    by_cases hm' : roMove u p q r π = r
    · have hf : ¬ roClose q r := fun h => hr hm' (roClose_symm h)
      rw [hm']
      exact Or.inr (Or.inr (Or.inr ⟨rfl, hqr, fun h => hf (Or.inr (Or.inl h)), Or.inl hf⟩))
    exact Or.inl ⟨hqr, Ne.symm hm, Ne.symm hm'⟩
  · subst q
    refine ⟨1, ?_⟩
    unfold roMove
    cases hm : u.move d (hview .none ![p, p, r] p 1) with
    | none => exact Or.inr (Or.inr (Or.inl ⟨rfl, hpr, hnr⟩))
    | some j =>
      rw [roDest_some]
      exact Or.inl ⟨hpr, Ne.symm (roFlip_ne _ _), fun h => hnr ⟨_, h.symm⟩⟩
  · subst r
    refine ⟨1, ?_⟩
    unfold roMove
    cases hm : u.move d (hview .none ![p, q, p] p 1) with
    | none =>
      have hv : hview .none ![q, p, p] q 1 = hview .none ![p, q, p] p 1 := by
        simpa only [roMap_base] using
          (roView_shape p q 1 p p q p q p p (by
            intro w
            rw [roMap_base, roMap_exchange]
            tauto))
      have hs : roStays u q p := ⟨1, by rw [hv, hm]⟩
      exact Or.inr (Or.inr (Or.inr
        ⟨rfl, Ne.symm hpq, fun h => hnq (roNear_symm h), Or.inr hs⟩))
    | some j =>
      rw [roDest_some]
      exact Or.inl ⟨Ne.symm hpq, fun h => hnq ⟨_, h.symm⟩, Ne.symm (roFlip_ne _ _)⟩
  · subst r
    rcases hfar with hf | ⟨π, hπ⟩
    · refine ⟨1, ?_⟩
      unfold roMove
      cases hm : u.move d (hview .none ![p, q, q] p 1) with
      | none =>
        exact Or.inr (Or.inl ⟨rfl, Ne.symm hpq, fun h => hnq (roNear_symm h)⟩)
      | some j =>
        rw [roDest_some]
        refine Or.inr (Or.inl ⟨rfl, fun h => hnq ⟨_, h.symm⟩, ?_⟩)
        intro hn
        obtain ⟨i, hi⟩ := roNear_symm hn
        exact hf (Or.inr (Or.inr ⟨_, i, hi⟩))
    · refine ⟨π, ?_⟩
      unfold roMove
      rw [hπ]
      exact Or.inr (Or.inl ⟨rfl, Ne.symm hpq, fun h => hnq (roNear_symm h)⟩)

def roActive (t : ℕ) : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩

def roSchedule (t : ℕ) : Set (Fin 3) := {roActive t}

open MobilityMatters.Schedule in
private theorem roSchedule_ok :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order roSchedule := by
  show IsSequential roSchedule ∧ RoundRobin roSchedule
  refine ⟨⟨fun t => ⟨roActive t, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨t * 3 + a.val, by omega, ?_⟩
    show a ∈ ({roActive (t * 3 + a.val)} : Set (Fin 3))
    rw [Set.mem_singleton_iff]
    apply Fin.ext
    change a.val = (t * 3 + a.val) % 3
    have ha := a.isLt
    omega
  · show ({roActive t} : Set (Fin 3)) = {(1 : Equiv.Perm (Fin 3)) j}
    congr 1
    ext
    simp [roActive, hj]

private theorem roActive_next_ne (t : ℕ) : roActive t ≠ roActive (t + 1) := by
  intro h
  have he := congrArg Fin.val h
  change t % 3 = (t + 1) % 3 at he
  omega

private theorem roActive_two_ne (t : ℕ) : roActive t ≠ roActive (t + 2) := by
  intro h
  have he := congrArg Fin.val h
  change t % 3 = (t + 2) % 3 at he
  omega

private theorem roActive_period (t : ℕ) : roActive (t + 3) = roActive t := by
  apply Fin.ext
  change (t + 3) % 3 = t % 3
  omega

private theorem roActive_cases (t : ℕ) (j : Fin 3) :
    j = roActive t ∨ j = roActive (t + 1) ∨ j = roActive (t + 2) := by
  by_contra! h
  have h₀ : j.val ≠ t % 3 := fun he => h.1 (Fin.ext he)
  have h₁ : j.val ≠ (t + 1) % 3 := fun he => h.2.1 (Fin.ext he)
  have h₂ : j.val ≠ (t + 2) % 3 := fun he => h.2.2 (Fin.ext he)
  have hj := j.isLt
  omega

private theorem roNever {d : ℕ} (hd : 1 ≤ d) (u : HRule) (p q r : RoWord d)
    (hg : roGood u p q r)
    (protect : ∀ p q r : RoWord d, p ≠ q → p ≠ r → q ≠ r →
      roNear p q → roClose q r → ∃ π, roMove u p q r π ≠ q ∧ roMove u p q r π ≠ r) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, ![p, q, r]⟩ := by
  classical
  let S := {s : Fin 3 → RoWord d // roGood u (s 0) (s 1) (s 2)}
  let start : S := ⟨![p, q, r], hg⟩
  let frame : S → Equiv.Perm (Fin d) :=
    fun s => Classical.choose (roGood_next u protect (s.val 0) (s.val 1) (s.val 2) s.property)
  have frame_ok (s : S) :
      roGood u (s.val 1) (s.val 2) (roMove u (s.val 0) (s.val 1) (s.val 2) (frame s)) :=
    Classical.choose_spec (roGood_next u protect (s.val 0) (s.val 1) (s.val 2) s.property)
  let next : S → S := fun s =>
    ⟨![s.val 1, s.val 2, roMove u (s.val 0) (s.val 1) (s.val 2) (frame s)], frame_ok s⟩
  let orbit : ℕ → S := fun t => Nat.rec start (fun _ s => next s) t
  let pos : ℕ → Fin 3 → RoWord d := fun t j =>
    if j = roActive t then (orbit t).val 0
    else if j = roActive (t + 1) then (orbit t).val 1 else (orbit t).val 2
  have p₀ (t : ℕ) : pos t (roActive t) = (orbit t).val 0 := by
    simp [pos]
  have p₁ (t : ℕ) : pos t (roActive (t + 1)) = (orbit t).val 1 := by
    simp [pos, Ne.symm (roActive_next_ne t)]
  have p₂ (t : ℕ) : pos t (roActive (t + 2)) = (orbit t).val 2 := by
    have h : roActive (t + 2) ≠ roActive (t + 1) := Ne.symm (roActive_next_ne (t + 1))
    simp [pos, Ne.symm (roActive_two_ne t), h]
  have hv (t : ℕ) : hview .none (pos t) ((orbit t).val 0) (frame (orbit t)) =
      hview .none ![(orbit t).val 0, (orbit t).val 1, (orbit t).val 2]
        ((orbit t).val 0) (frame (orbit t)) := by
    funext z
    simp only [roView_value, roThree_occ]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨j, hj⟩
      rcases roActive_cases t j with h | h | h
      · rw [h, p₀] at hj
        exact Or.inl hj.symm
      · rw [h, p₁] at hj
        exact Or.inr (Or.inl hj.symm)
      · rw [h, p₂] at hj
        exact Or.inr (Or.inr hj.symm)
    · rintro (h | h | h)
      · exact ⟨roActive t, (p₀ t).trans h.symm⟩
      · exact ⟨roActive (t + 1), (p₁ t).trans h.symm⟩
      · exact ⟨roActive (t + 2), (p₂ t).trans h.symm⟩
  let run : HExecution Models.axes_hypercube_rr ⟨d, hd, 3, by decide, ![p, q, r]⟩ u :=
    { pos := pos
      active := roSchedule
      frame := fun t _ => frame (orbit t)
      start := by
        funext j
        fin_cases j <;> rfl
      step_active := by
        intro t j hj
        have he : j = roActive t := hj
        subst j
        have hs : pos (t + 1) (roActive t) =
            roMove u ((orbit t).val 0) ((orbit t).val 1) ((orbit t).val 2) (frame (orbit t)) := by
          calc
            pos (t + 1) (roActive t) = pos (t + 1) (roActive ((t + 1) + 2)) := by
              exact congrArg (pos (t + 1)) (roActive_period t).symm
            _ = (orbit (t + 1)).val 2 := p₂ (t + 1)
            _ = _ := rfl
        rw [hs, p₀]
        change roMove u ((orbit t).val 0) ((orbit t).val 1) ((orbit t).val 2) (frame (orbit t)) =
          hdest ((orbit t).val 0) (frame (orbit t))
            (u.move d (hview .none (pos t) ((orbit t).val 0) (frame (orbit t))))
        rw [hv]
        rfl
      step_idle := by
        intro t j hj
        have hn : j ≠ roActive t := hj
        rcases roActive_cases t j with he | he | he
        · exact (hn he).elim
        · subst j
          rw [p₀ (t + 1), p₁ t]
          rfl
        · subst j
          change pos (t + 1) (roActive ((t + 1) + 1)) = pos t (roActive (t + 2))
          rw [p₁ (t + 1), p₂ t]
          rfl
      sched := roSchedule_ok }
  intro hs
  apply not_gathers_of_forall (pos := run.pos) _ (hs.2 run)
  intro t ht
  have h01 : (orbit t).val 0 = (orbit t).val 1 :=
    (p₀ t).symm.trans ((ht (roActive t) (roActive (t + 1))).trans (p₁ t))
  have h02 : (orbit t).val 0 = (orbit t).val 2 :=
    (p₀ t).symm.trans ((ht (roActive t) (roActive (t + 2))).trans (p₂ t))
  rcases (orbit t).property with h | h | h | h
  · exact h.1 h01
  · exact h.2.1 h02
  · exact h.2.1 h01
  · exact h.2.1 h01

/-- At the view `R` the robot leaves along a coordinate other than `a`, `b`, `f`. -/
theorem path3_bad_endOut_high_cOut_tCentre_qStay_rOut (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some a)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = none)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f)
    (hR : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] y 1) = some g) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  refine ⟨3, by decide, ![y, flipR y a, flipR y b], ?_, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  have hg : roGood u y (flipR y a) (flipR y b) :=
    Or.inl ⟨Ne.symm (roFlip_ne y a), Ne.symm (roFlip_ne y b),
      fun h => hab (roFlip_injective y h)⟩
  exact roNever hd u y (flipR y a) (flipR y b) hg
    (roProtect u y a b e f hab hea hfa hfb hE hC hQ)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQStayROut
