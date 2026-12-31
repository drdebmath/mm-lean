module

public import MobilityMatters.Papers.Flocchini2013Ring

@[expose] public section

/-!
# Optimal deterministic ring exploration with oblivious asynchronous robots (Lamani, Potop-Butucaru, Tixeuil)

Anissa Lamani, Maria Gradinariu Potop-Butucaru, Sébastien Tixeuil.  *Optimal deterministic ring
exploration with oblivious asynchronous robots.*  SIROCCO 2010, LNCS 6058, pp. 183–196.  Read:
the arXiv version 0910.0832v1 (October 2009), `papers/Lamani2010Ring.pdf`, including its
Figures 1–3 (rendered from the PDF) and its appendix.

This file formalises the paper's impossibility result, Lemma 1 (four robots cannot explore an
even ring), and its consequence stated in the conclusion.  The five-robot algorithm (§4) and
the four-robot algorithm for odd rings (appendix) are not formalised.

## The model (§2)

The paper's model is that of [5] = Flocchini et al. (`Papers/Flocchini2013Ring.lean`), which
this file imports: anonymous unoriented ring of `n` nodes, identical oblivious robots, views
`C⁺_i`, `C⁻_i` of multiplicities `0`, `1`, `2` (tower), symmetric view ⇒ the adversary chooses
the edge, initial configuration without towers, exploration = every node visited and the robots
eventually stop forever.  The paper proves Lemma 1 in the ATOM model (atomic synchronous
cycles of the activated robots; Lamani et al. note that it then extends to CORDA).  Here
`Explorable` quantifies over **fully synchronous** executions (all robots activated in every
round), a special case of ATOM executions, so the impossibility proved is stronger than the
paper's; the inclusion "FSYNC ⊆ ATOM" is by definition and not formalised.  The model is not
degenerate: `Flocchini2013Ring.explorable_four_three` is an algorithm that meets the goal in it.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| §2 model | `Flocchini2013Ring.Algo`, `FsyncExec`, `Explorable`, … | DEFINED (imported; synchronous adversary) |
| Lemma 1, Figures 1–2: the configuration with two axes of symmetry, robots at distance 2 in pairs | `C`, `C_one_injective` | DEFINED / PROVED (tower-free for `n ≥ 6`) |
| Lemma 1, step: "the four robots have identical views" | `M_neg`, `M_add_H`, `readF_C1` … `readB_C3` | PROVED |
| Lemma 1, step: "if they are activated simultaneously they exhibit the same behaviour" (the configuration keeps both axes) | `step_C`, `exec` | PROVED |
| Lemma 1, case 1 (move towards the neighbour at distance 2: two towers) | inside `lemma1` (`δ_zero`, `F_zero_eq_B_zero`) | PROVED, by a direct argument (see below) |
| Lemma 1, case 2 (move away) | inside `lemma1` (`δ_H_sub`) | PROVED, by a direct argument (see below) |
| Lemma 1 (p. 4): no deterministic protocol explores an even ring with four robots | `lemma1` | PROVED for every even `n ≥ 8`; `n = 6`: NOT STATED |
| Conclusion (p. 11): no protocol explores an even ring with `k ≤ 4` robots | `conclusion_even` | PROVED for `k ∈ {1, 2, 4}` and even `n ≥ 8` (`k = 1, 2` by [5], Lemma 2.1); `k = 3`: NOT STATED (a result of [3]) |
| Lemmas 2, 3 (Block Module), Lemma 4 (Tower Module), Lemma 5 (Tower-chain Module); the five-robot algorithm, `n` coprime with 5, `O(n)` moves | — | NOT STATED |
| "`O(n)` moves is trivially optimal" | — | NOT STATED |
| Appendix, Lemmas 6–14 (Odd-Exploration, four robots, ATOM, odd `n`) | — | NOT STATED |

Genuinely proved: Lemma 1 for even `n ≥ 8`, and the conclusion for `k = 1, 2, 4`; no hypothesis
carries any part of the argument.

## How the proof differs from the paper's

The paper's proof starts from the configuration of Figures 1–2 (here `C 1`: robots on
`1, -1, n/2 + 1, n/2 - 1`) and lets the adversary activate all robots together, so the four
robots keep two axes of symmetry and the configuration is `C p` for one parameter `p` (the node of
`R1`).  The paper then closes case 1 by appeal to [3] ("no team of two robots can explore") and
case 2 by a further case split and appeal to [5] (`k ∣ n`).  Here both cases are closed
directly inside the same execution:
* since the robots are oblivious, a repeated configuration means a loop, so a terminating run
  visits pairwise distinct `p`'s with steps `±1`, hence is monotone;
* case 1: `R1` reaches `p = 0` (two towers, on `0` and `n/2`), where the view is symmetric:
  either all stop (node `2` is never visited) or the adversary sends them back to `C 1`, a loop;
* case 2: at `p = n/2 - 1` the view of `R1` is the mirror image of its view at `p = 1`
  (`δ_H_sub`), so `R1` turns back before node `0` is ever visited.

## Remark on the paper (checked against the PDF text and Figures 1–3)

* For `n = 6` the argument of case 1 as written does not apply: `C 1 = {1, 2, 4, 5}`, and the
  robots moving towards their neighbour at distance 2 form towers on `0` and `3`, the only two
  unvisited nodes, so the ring is already explored when "the four robots behave as two robots";
  the appeal to "two robots cannot explore" then gives no contradiction.  Whether four robots can
  explore the 6-node ring is not settled here (the lemma may still hold through other
  schedules); `lemma1` assumes `n ≥ 8`.
-/

namespace MobilityMatters.Papers.Lamani2010Ring

open Finset MobilityMatters.Papers.Flocchini2013Ring

/-! ## Counting under a symmetry of the configuration -/

/-- If a bijection `g` of the ring maps the configuration onto itself (robot `i` to robot
`σ i`), then `g` preserves the number of robots on each node. -/
lemma cnt_map {n k : ℕ} (c : Config n k) (g : ZMod n → ZMod n) (hg : Function.Injective g)
    (σ : Equiv.Perm (Fin k)) (hσ : ∀ i, g (c i) = c (σ i)) (y : ZMod n) :
    cnt c (g y) = cnt c y := by
  unfold cnt
  symm
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    rw [← hσ, hi]
  · intro a _ b _ hab; exact σ.injective hab
  · intro b hb
    refine ⟨σ.symm b, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    apply hg
    rw [hσ]; simp [hb]

/-- Renumbering the robots does not change the counts. -/
lemma cnt_perm {n k : ℕ} (c : Config n k) (σ : Equiv.Perm (Fin k)) (y : ZMod n) :
    cnt (fun i => c (σ i)) y = cnt c y := by
  unfold cnt
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi; simpa using hi
  · intro a _ b _ hab; exact σ.injective hab
  · intro b hb
    exact ⟨σ.symm b, by simpa using hb, by simp⟩

/-! ## The configurations with two axes of symmetry (Figures 1 and 2) -/

variable {h : ℕ}

/-- The node antipodal to `0`, `n/2`, on the ring of `n = 2h` nodes. -/
abbrev H (h : ℕ) : ZMod (2 * h) := (h : ZMod (2 * h))

lemma H_add_H : H h + H h = 0 := by
  rw [H, ← Nat.cast_add, ← two_mul, ZMod.natCast_self]

lemma neg_H : -H h = H h := by
  rw [neg_eq_iff_add_eq_zero, H_add_H]

/-- The four robots `R1, …, R4` of the paper's Figures 1 and 2: two pairs `{p, -p}` and
`{p + n/2, -p + n/2}`, symmetric about the two axes through `0` and through `n/4`.  With
`p = 1` the two robots of each pair are at distance `2` (one empty node between them), as in
the figures. -/
def C (h : ℕ) (p : ZMod (2 * h)) : Config (2 * h) 4 := ![p, -p, p + H h, -p + H h]

/-- The multiplicities of `C p`. -/
def M (h : ℕ) (p : ZMod (2 * h)) : ZMod (2 * h) → ℕ := mult (C h p)

/-- The reflection `y ↦ -y` is a symmetry of `C p`. -/
lemma M_neg (p y : ZMod (2 * h)) : M h p (-y) = M h p y := by
  unfold M mult
  rw [cnt_map (C h p) (fun y => -y) neg_injective
    (Equiv.swap 0 1 * Equiv.swap 2 3) ?_ y]
  intro i
  fin_cases i <;>
    simp [C, Equiv.swap_apply_of_ne_of_ne, neg_H] <;> ring

/-- The half-turn `y ↦ y + n/2` is a symmetry of `C p`. -/
lemma M_add_H (p y : ZMod (2 * h)) : M h p (y + H h) = M h p y := by
  unfold M mult
  rw [cnt_map (C h p) (fun y => y + H h) (add_left_injective _)
    (Equiv.swap 0 2 * Equiv.swap 1 3) ?_ y]
  intro i
  have := H_add_H (h := h)
  fin_cases i <;>
    simp [C, Equiv.swap_apply_of_ne_of_ne] <;> linear_combination this

/-- The reading of robot `R1` (at `p`) in the first direction. -/
def F (h : ℕ) (p : ZMod (2 * h)) : Reading := readF (C h p) p

/-- The reading of robot `R1` in the second direction. -/
def B (h : ℕ) (p : ZMod (2 * h)) : Reading := readB (C h p) p

/-! ### "The four robots have identical views" (proof of Lemma 1) -/

lemma readF_C1 (p : ZMod (2 * h)) : readF (C h p) (-p) = B h p := by
  funext j
  simp only [readF, B, readB]
  change M h p _ = M h p _
  rw [← M_neg]; congr 1; ring

lemma readB_C1 (p : ZMod (2 * h)) : readB (C h p) (-p) = F h p := by
  funext j
  simp only [readB, F, readF]
  change M h p _ = M h p _
  rw [← M_neg]; congr 1; ring

lemma readF_C2 (p : ZMod (2 * h)) : readF (C h p) (p + H h) = F h p := by
  funext j
  simp only [readF, F]
  change M h p _ = M h p _
  rw [← M_add_H p (p + j)]; congr 1; ring

lemma readB_C2 (p : ZMod (2 * h)) : readB (C h p) (p + H h) = B h p := by
  funext j
  simp only [readB, B]
  change M h p _ = M h p _
  rw [← M_add_H p (p - j)]; congr 1; ring

lemma readF_C3 (p : ZMod (2 * h)) : readF (C h p) (-p + H h) = B h p := by
  funext j
  simp only [readF, B, readB]
  change M h p _ = M h p _
  rw [show -p + H h + (j : ZMod (2 * h)) = -(p - j) + H h by ring, M_add_H, M_neg]

lemma readB_C3 (p : ZMod (2 * h)) : readB (C h p) (-p + H h) = F h p := by
  funext j
  simp only [readB, F, readF]
  change M h p _ = M h p _
  rw [show -p + H h - (j : ZMod (2 * h)) = -(p + j) + H h by ring, M_add_H, M_neg]

/-- `C (n/2 - p)` is `C p` with the robots renumbered. -/
lemma M_H_sub (p y : ZMod (2 * h)) : M h (H h - p) y = M h p y := by
  unfold M mult
  have hC : C h (H h - p) =
      fun i => C h p ((Equiv.swap 0 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) i) := by
    funext i
    have := H_add_H (h := h)
    fin_cases i <;> simp [C, Equiv.swap_apply_of_ne_of_ne] <;>
      first | ring1 | linear_combination this | linear_combination -this
  rw [hC, cnt_perm]

/-- **The view of `R1` in `C (n/2 - p)` is the mirror image of its view in `C p`.** -/
lemma F_H_sub (p : ZMod (2 * h)) : F h (H h - p) = B h p := by
  funext j
  simp only [F, B, readF, readB]
  change M h _ _ = M h p _
  rw [M_H_sub, show H h - p + (j : ZMod (2 * h)) = -(p - j) + H h by ring, M_add_H, M_neg]

lemma B_H_sub (p : ZMod (2 * h)) : B h (H h - p) = F h p := by
  funext j
  simp only [F, B, readF, readB]
  change M h _ _ = M h p _
  rw [M_H_sub, show H h - p - (j : ZMod (2 * h)) = -(p + j) + H h by ring, M_add_H, M_neg]

/-! ### The adversary -/

/-- The adversary's choice of edge for `R1` when its view is symmetric: `+1`, except at
`p = n/2 - 1`, where it is `-1` (the mirror image of the choice at `p = 1`). -/
def d (h : ℕ) (p : ZMod (2 * h)) : ZMod (2 * h) := by
  classical
  exact if p = H h - 1 then -1 else 1

/-- The displacement of `R1` in one synchronous round from `C p`. -/
noncomputable def δ (A : Algo (2 * h)) (p : ZMod (2 * h)) : ZMod (2 * h) := by
  classical
  exact match A.dec (F h p) (B h p) with
  | .stay => 0
  | .fst => if F h p = B h p then d h p else 1
  | .snd => if F h p = B h p then d h p else -1

/-- The edges the adversary gives to the four robots: mirror images of each other. -/
def advDir (h : ℕ) (p : ZMod (2 * h)) : Fin 4 → ZMod (2 * h) := ![d h p, -d h p, d h p, -d h p]

lemma d_unit (p : ZMod (2 * h)) : d h p = 1 ∨ d h p = -1 := by
  unfold d; split_ifs <;> simp

/-- **Step lemma.**  With the adversary `advDir`, one synchronous round maps `C p` to
`C (p + δ p)`: the configuration keeps its two axes of symmetry. -/
lemma step_C (A : Algo (2 * h)) (p : ZMod (2 * h)) (i : Fin 4) :
    moveOf A (C h p) i (advDir h p i) = C h (p + δ A p) i := by
  classical
  fin_cases i
  · -- R1, at `p`
    show moveOf A (C h p) 0 (d h p) = p + δ A p
    unfold moveOf decOf δ
    rw [show C h p 0 = p from rfl]
    change (match A.dec (F h p) (B h p) with
      | .stay => p
      | .fst => if F h p = B h p then p + d h p else p + 1
      | .snd => if F h p = B h p then p + d h p else p - 1) = _
    cases A.dec (F h p) (B h p) <;> simp only <;> (try split_ifs) <;> ring
  · -- R2, at `-p`: mirrored view, mirrored edge
    show moveOf A (C h p) 1 (-d h p) = -(p + δ A p)
    unfold moveOf decOf δ
    rw [show C h p 1 = -p from rfl, readF_C1, readB_C1]
    by_cases hs : F h p = B h p
    · rw [hs]; simp only [ite_true]
      cases A.dec (B h p) (B h p) <;> simp only <;> ring
    · have hs' : B h p ≠ F h p := Ne.symm hs
      rw [A.consistent _ _ hs]
      cases A.dec (F h p) (B h p) <;> simp only [Dec.swap, hs, hs', ite_false] <;> ring
  · -- R3, at `p + n/2`: same view as `R1`
    show moveOf A (C h p) 2 (d h p) = p + δ A p + H h
    unfold moveOf decOf δ
    rw [show C h p 2 = p + H h from rfl, readF_C2, readB_C2]
    cases A.dec (F h p) (B h p) <;> simp only <;> (try split_ifs) <;> ring
  · -- R4, at `-p + n/2`
    show moveOf A (C h p) 3 (-d h p) = -(p + δ A p) + H h
    unfold moveOf decOf δ
    rw [show C h p 3 = -p + H h from rfl, readF_C3, readB_C3]
    by_cases hs : F h p = B h p
    · rw [hs]; simp only [ite_true]
      cases A.dec (B h p) (B h p) <;> simp only <;> ring
    · have hs' : B h p ≠ F h p := Ne.symm hs
      rw [A.consistent _ _ hs]
      cases A.dec (F h p) (B h p) <;> simp only [Dec.swap, hs, hs', ite_false] <;> ring

/-! ### Arithmetic on the ring of `2h` nodes -/

lemma cast_ne_cast {a b : ℕ} (ha : a < 2 * h) (hb : b < 2 * h) (hab : a ≠ b) :
    (a : ZMod (2 * h)) ≠ (b : ZMod (2 * h)) := by
  intro e
  have := congrArg ZMod.val e
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact hab this

lemma neg_one_eq (hh : 1 ≤ h) : (-1 : ZMod (2 * h)) = ((2 * h - 1 : ℕ) : ZMod (2 * h)) := by
  rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp

lemma H_sub_one (hh : 1 ≤ h) : H h - 1 = ((h - 1 : ℕ) : ZMod (2 * h)) := by
  rw [Nat.cast_sub hh, Nat.cast_one]

/-- The nodes of the four robots of `C 1`, as numbers. -/
def v (h : ℕ) : Fin 4 → ℕ := ![1, 2 * h - 1, h + 1, h - 1]

lemma C_one_eq (hh : 1 ≤ h) (i : Fin 4) : C h 1 i = ((v h i : ℕ) : ZMod (2 * h)) := by
  fin_cases i
  · simp [C, v]
  · simp only [C, v]; exact neg_one_eq hh
  · simp only [C, v, H]; push_cast; ring
  · change -1 + H h = ((h - 1 : ℕ) : ZMod (2 * h))
    rw [Nat.cast_sub hh, H, Nat.cast_one]; ring

/-- **The paper's initial configuration (Figures 1 and 2) has no tower** (for `n ≥ 6`). -/
lemma C_one_injective (hh : 3 ≤ h) : Function.Injective (C h 1) := by
  intro i j hij
  rw [C_one_eq (by omega), C_one_eq (by omega)] at hij
  have hv : ∀ i, v h i < 2 * h := by intro i; fin_cases i <;> simp [v] <;> omega
  by_contra hne
  apply cast_ne_cast (hv i) (hv j) _ hij
  fin_cases i <;> fin_cases j <;> simp [v] at hne ⊢ <;> omega

/-! ### The synchronous execution chosen by the adversary -/

section Lemma1

variable (A : Algo (2 * h))

/-- The node of `R1` at time `t`; the configuration at time `t` is `C (q t)`. -/
noncomputable def q : ℕ → ZMod (2 * h)
  | 0 => 1
  | t + 1 => q t + δ A (q t)

/-- The execution: start in the configuration of Figures 1 and 2, activate all robots in every
round ("if they are activated simultaneously, they will exhibit the same behavior"), and give
mirror-image edges to mirror-image robots. -/
noncomputable def exec : FsyncExec A 4 where
  pos t := C h (q A t)
  dir t := advDir h (q A t)
  dir_unit t i := by
    rcases d_unit (h := h) (q A t) with e | e <;> fin_cases i <;> simp [advDir, e]
  step t i := (step_C A (q A t) i).symm

/-- `R1` decides to stay: by the symmetry, all four robots stay. -/
def Stuck (p : ZMod (2 * h)) : Prop := A.dec (F h p) (B h p) = .stay

lemma δ_of_stuck {p : ZMod (2 * h)} (hs : Stuck A p) : δ A p = 0 := by
  unfold δ; unfold Stuck at hs; simp [hs]

lemma δ_of_not_stuck {p : ZMod (2 * h)} (hs : ¬ Stuck A p) : δ A p = 1 ∨ δ A p = -1 := by
  unfold Stuck at hs
  unfold δ
  rcases d_unit (h := h) p with e | e <;> by_cases hs' : F h p = B h p <;>
  cases hd : A.dec (F h p) (B h p) <;> simp_all

/-- At `p = 0` the two towers sit on the axis: the view is symmetric, so the adversary picks
the edge. -/
lemma F_zero_eq_B_zero : F h 0 = B h 0 := by
  funext j; simp only [F, B, readF, readB, zero_add, zero_sub]
  exact (M_neg 0 _).symm

lemma δ_zero (hs : ¬ Stuck A 0) : δ A 0 = d h 0 := by
  unfold Stuck at hs
  unfold δ
  cases hd : A.dec (F h 0) (B h 0) <;> simp_all [F_zero_eq_B_zero]

/-- **Mirror lemma.**  If the adversary's choices at `p` and `n/2 - p` are mirror images, so
are the displacements: `δ (n/2 - p) = - δ p`. -/
lemma δ_H_sub (p : ZMod (2 * h)) (hd : d h (H h - p) = -d h p) : δ A (H h - p) = -δ A p := by
  classical
  unfold δ
  rw [F_H_sub, B_H_sub, hd]
  by_cases hs : F h p = B h p
  · rw [hs]
    cases A.dec (B h p) (B h p) <;> simp
  · have hs' : B h p ≠ F h p := Ne.symm hs
    rw [A.consistent _ _ hs]
    cases A.dec (F h p) (B h p) <;> simp [Dec.swap, hs, hs']

lemma q_succ (t : ℕ) : q A (t + 1) = q A t + δ A (q A t) := rfl

/-- Determinism: equal positions have equal futures. -/
lemma q_shift {s t : ℕ} (hst : q A s = q A t) : ∀ j, q A (s + j) = q A (t + j) := by
  intro j
  induction j with
  | zero => simpa using hst
  | succ j ih => rw [← add_assoc, ← add_assoc, q_succ, q_succ, ih]

end Lemma1

/-- **Lemma 1** (p. 4).  *There exists no deterministic protocol for exploring a ring of an
even size `n` with four robots*, here for every even `n ≥ 8`, already against synchronous
adversaries.

The argument follows the paper's: from the configuration of Figures 1 and 2 (`C 1`), when all
four robots are activated together they keep two axes of symmetry and the configuration is
`C p` for a single parameter `p` (the node of `R1`).  Instead of the paper's appeal to [3] (two
robots cannot explore) and [5] (`k ∣ n`), the two cases of the paper are closed directly:
* the robots move towards their neighbour at distance 2 (case 1): they form two towers on
  `0` and `n/2`; there the view is symmetric and either everybody stays (and node `2` is never
  visited) or the adversary sends them back to `C 1`, a loop;
* they move away from it (case 2): `R1` walks `1, 2, …`; at `n/2 - 1` its view is the mirror
  image of its view at `1`, so it turns back, and the walk loops before node `0` is visited.
In both cases, since a configuration repeats only through a loop (the robots are oblivious),
the robots either never stop or stop before visiting every node. -/
theorem lemma1 (hh : 4 ≤ h) : ¬ Explorable (2 * h) 4 := by
  classical
  rintro ⟨A, hA⟩
  obtain ⟨hvis, hterm⟩ := hA (exec A) (C_one_injective (by omega))
  have hex : ∃ T, Stuck A (q A T) := by
    obtain ⟨T, hT⟩ := hterm
    exact ⟨T, hT 0⟩
  set T := Nat.find hex with hTdef
  have hTs : Stuck A (q A T) := Nat.find_spec hex
  have hmin : ∀ t < T, ¬ Stuck A (q A t) := fun t ht => Nat.find_min hex ht
  -- after `T` nothing moves
  have hconst : ∀ t, T ≤ t → q A t = q A T := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t _ ih => rw [q_succ, ih, δ_of_stuck A hTs, add_zero]
  -- what is visited is visited by time `T`
  have hvisT : ∀ x, ∃ t ≤ T, ∃ i, C h (q A t) i = x := by
    intro x
    obtain ⟨t, i, hi⟩ := hvis x
    by_cases ht : t ≤ T
    · exact ⟨t, ht, i, hi⟩
    · refine ⟨T, le_rfl, i, ?_⟩
      have := hconst t (by omega)
      simp only [exec] at hi
      rwa [this] at hi
  -- node `0` is visited only from `p ∈ {0, n/2}`
  have hH : H h + H h = 0 := H_add_H
  have hv0 : ∃ t ≤ T, q A t = 0 ∨ q A t = H h := by
    obtain ⟨t, ht, i, hi⟩ := hvisT 0
    refine ⟨t, ht, ?_⟩
    fin_cases i
    · exact Or.inl (hi : q A t = 0)
    · exact Or.inl (neg_eq_zero.mp (hi : -q A t = 0))
    · right; have hi' : q A t + H h = 0 := hi; linear_combination hi' - hH
    · right; have hi' : -q A t + H h = 0 := hi; linear_combination -hi'
  -- the walk does not repeat before `T`
  have hinj : ∀ s t, s < t → t ≤ T → q A s ≠ q A t := by
    intro s t hst htT he
    have := q_shift A he (T - t)
    rw [show t + (T - t) = T by omega] at this
    exact hmin (s + (T - t)) (by omega) (this ▸ hTs)
  have h10 : (1 : ZMod (2 * h)) ≠ 0 := by
    have := cast_ne_cast (h := h) (a := 1) (b := 0) (by omega) (by omega) (by omega)
    simpa using this
  have h1n1 : (1 : ZMod (2 * h)) ≠ -1 := by
    rw [neg_one_eq (by omega)]
    have := cast_ne_cast (h := h) (a := 1) (b := 2 * h - 1) (by omega) (by omega) (by omega)
    simpa using this
  have h20 : (2 : ZMod (2 * h)) ≠ 0 := by
    have := cast_ne_cast (h := h) (a := 2) (b := 0) (by omega) (by omega) (by omega)
    simpa using this
  -- `T ≥ 1`: at time 0 node `0` is not visited
  have hT1 : 1 ≤ T := by
    by_contra hT0
    obtain ⟨t, ht, hq⟩ := hv0
    have ht0 : t = 0 := by omega
    subst ht0
    simp only [q] at hq
    rcases hq with hq | hq
    · exact h10 hq
    · have := cast_ne_cast (h := h) (a := 1) (b := h) (by omega) (by omega) (by omega)
      simp only [Nat.cast_one] at this
      exact this hq
  -- every step before `T` is `±1`
  have hstep : ∀ t < T, q A (t + 1) - q A t = 1 ∨ q A (t + 1) - q A t = -1 := by
    intro t ht
    rw [q_succ, add_sub_cancel_left]
    exact δ_of_not_stuck A (hmin t ht)
  -- the walk is monotone: a step back would repeat a position
  set ε := q A 1 - q A 0 with hε
  have hmono : ∀ t, t + 1 ≤ T → q A (t + 1) - q A t = ε := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have ha := ih (by omega)
      rcases hstep (t + 1) (by omega) with hb | hb <;>
      rcases hstep t (by omega) with hc | hc
      · rw [hb, ← ha, hc]
      · exfalso; apply hinj t (t + 1 + 1) (by omega) ht
        linear_combination -hb - hc
      · exfalso; apply hinj t (t + 1 + 1) (by omega) ht
        linear_combination -hb - hc
      · rw [hb, ← ha, hc]
  have hlin : ∀ t, t ≤ T → q A t = 1 + (t : ZMod (2 * h)) * ε := by
    intro t
    induction t with
    | zero => intro _; simp [q]
    | succ t ih =>
      intro ht
      have := hmono t ht
      rw [ih (by omega)] at this
      push_cast
      linear_combination this
  rcases hstep 0 (by omega) with hε1 | hε1
  · -- case 2 of the paper: `R1` moves away from its neighbour at distance 2
    have hε' : ε = 1 := hε1
    by_cases hTh : T ≤ h - 2
    · obtain ⟨t, ht, hq⟩ := hv0
      rw [hlin t ht, hε', mul_one] at hq
      have hlt : 1 + t < h := by omega
      have e : (1 : ZMod (2 * h)) + t = ((1 + t : ℕ) : ZMod (2 * h)) := by push_cast; ring
      rw [e] at hq
      rcases hq with hq | hq
      · exact cast_ne_cast (h := h) (by omega) (by omega) (by omega : 1 + t ≠ 0) (by simpa using hq)
      · exact cast_ne_cast (h := h) (by omega) (by omega) (by omega : 1 + t ≠ h) hq
    · -- at `n/2 - 1` the view of `R1` is the mirror image of its view at `1`: it turns back
      have ht0 : h - 2 + 1 ≤ T := by omega
      have hq0 : q A (h - 2) = H h - 1 := by
        rw [hlin _ (by omega), hε', mul_one, H, Nat.cast_sub (by omega)]
        push_cast; ring
      have hd1 : d h 1 = 1 := by
        unfold d
        rw [ite_eq_right]
        rw [H_sub_one (by omega)]
        have := cast_ne_cast (h := h) (a := 1) (b := h - 1) (by omega) (by omega) (by omega)
        simpa using this
      have hdH : d h (H h - 1) = -d h 1 := by
        rw [hd1]; unfold d; rw [ite_eq_left rfl]
      have hδ1 : δ A 1 = 1 := by
        have := hε1; rw [q_succ] at this; simp only [q] at this
        rw [add_sub_cancel_left] at this; exact this
      have hback := q_succ A (h - 2)
      rw [hq0, δ_H_sub A 1 hdH, hδ1] at hback
      have hfwd := hmono (h - 2) ht0
      rw [hback, hq0, hε'] at hfwd
      apply h20
      linear_combination -hfwd
  · -- case 1 of the paper: `R1` moves towards its neighbour at distance 2; two towers form
    have hε' : ε = -1 := hε1
    have hq1 : q A 1 = 0 := by rw [hlin 1 hT1, hε']; simp
    by_cases hT2 : T = 1
    · -- everybody stops on the two towers: node `2` is never visited
      obtain ⟨t, ht, i, hi⟩ := hvisT 2
      have hq : q A t = 1 ∨ q A t = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hT2 ▸ ht) with rfl | rfl
        · left; rfl
        · right; exact hq1
      have hv : ∀ a : ℕ, a < 2 * h → a ≠ 2 → (a : ZMod (2 * h)) ≠ 2 := fun a ha hne e =>
        cast_ne_cast (h := h) ha (by omega : 2 < 2 * h) hne (by simpa using e)
      rcases hq with hq | hq <;> rw [hq] at hi
      · rw [C_one_eq (by omega)] at hi
        exact hv (v h i) (by fin_cases i <;> simp [v] <;> omega)
          (by fin_cases i <;> simp [v] <;> omega) hi
      · fin_cases i
        · have hi' : (0 : ZMod (2 * h)) = 2 := hi
          exact hv 0 (by omega) (by omega) (by simpa using hi')
        · have hi' : -(0 : ZMod (2 * h)) = 2 := hi
          exact hv 0 (by omega) (by omega) (by simpa using hi')
        · have hi' : (0 : ZMod (2 * h)) + H h = 2 := hi
          exact hv h (by omega) (by omega) (by simpa [H] using hi')
        · have hi' : -(0 : ZMod (2 * h)) + H h = 2 := hi
          exact hv h (by omega) (by omega) (by simpa [H] using hi')
    · -- the towers move again: the adversary sends them back to `C 1`
      have hd0 : d h 0 = 1 := by
        unfold d; rw [ite_eq_right]
        rw [H_sub_one (by omega)]
        have := cast_ne_cast (h := h) (a := 0) (b := h - 1) (by omega) (by omega) (by omega)
        simpa using this
      have h2 := q_succ A 1
      rw [hq1, δ_zero A (by rw [← hq1]; exact hmin 1 (by omega)), hd0, zero_add] at h2
      have h2' := hlin 2 (by omega)
      rw [h2, hε'] at h2'
      apply h20
      linear_combination h2'

/-- **Conclusion** (p. 11): *no deterministic protocol can explore an even ring with `k ≤ 4`
robots*, for the team sizes `1`, `2` (by [5] = Flocchini et al., Lemma 2.1, since they divide
`n`) and `4` (Lemma 1), on every even ring with `n ≥ 8`.  The case `k = 3` is the result of
[3] (Devismes, Petit, Tixeuil) and is not proved here. -/
theorem conclusion_even (hh : 4 ≤ h) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 4) :
    ¬ Explorable (2 * h) k := by
  rcases hk with rfl | rfl | rfl
  · exact lemma2_1 (by omega) (one_dvd _)
  · exact lemma2_1 (by omega) (dvd_mul_right 2 h)
  · exact lemma1 hh

end MobilityMatters.Papers.Lamani2010Ring
