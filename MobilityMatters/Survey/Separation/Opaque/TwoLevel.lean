module

public import MobilityMatters.Survey.Separation.Opaque.RevisedTwo

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, second revision: when do the ends come to one level?

Hub task #6978, on **our** revised program (second revision, `Opaque/RevisedTwo.lean`, #6899), never the algorithm
as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434).  The task is to prove or refute
`∃ c, Lemma1' revStep2 c`.  **It is neither proved nor refuted here.**  This file proves the part of the argument
that does not depend on hidden robots, and says which event is left to be counted.

| source | Lean name | status |
|---|---|---|
| Lemma 1, p. 16, second form | `RevisedTwo.Lemma1'` for `revStep2` | OPEN: neither proved nor refuted |
| what a terminal robot does, whoever is hidden (stage 1, pp. 6-7, changed) | `rule2_terminal`, `end_dest` | PROVED, hypothesis: it is alone in its column and extreme |
| an end that goes inside does not go outwards | `innerDest_left`, `innerDest_right` | PROVED |
| on the level of an end in sight a robot goes up | `rule2_onLevel`, `onLevel_rises` | PROVED, hypotheses: distinct positions, unique ends, the robot sees that end |
| a robot that sees both true ends, on two levels, stays or goes up | `sees_ends_up` | PROVED, hypotheses: distinct positions, unique ends |
| the potential is below `4 n`, and does not rise in a calm round | `pot_lt`, `pot_mono` | PROVED, hypotheses of `pot_mono`: a run, unique ends, `Calm` |
| it falls in every epoch of calm rounds without level ends | `pot_epoch` | PROVED, hypotheses: a run, unique ends, all rounds of the epoch are `Calm` |
| calm rounds bring the ends to one level in `4 n` epochs | `level_of_calm` | PROVED (CONDITIONAL: all these rounds are `Calm`) |
| level ends in `4 n` epochs, or a round that is not calm before that | `level_or_disturbed` | PROVED, hypotheses: a run, unique ends |

A run (`Stages.Run`) has distinct positions at all times by definition; that the program keeps them distinct
(`KeepsDistinct revStep2`) is another task and is not used as a proved fact.

## The argument

The weight of a robot between the ends is 2 for each end that is higher, and 1 for each end on its level.  An
active higher end either has a robot on its level, and the nearest such robot sees it and goes up; or it falls to
the level of a robot in sight.  Both lower the sum, unless the ends are level.  So Claim 2 of the paper (p. 17,
the bottom line changes at most once) is not needed, and an end may fall often, but only `O(n)` times.

## What is missing for `Lemma1'`

* A bound `c n` on the epochs lost to rounds that are not calm.  By `level_or_disturbed` this is a round in which
  an end goes inwards or is replaced, or a robot between the ends moves without going up.  Such a robot does not
  see one of the true ends.
* That the ends become unique, for the flag `false`.
* For the flag `true`, that `SameExt2` holds when the ends are level.

`Good` restricts a destination only by the robots **in sight** and `chooseTwo` is `Classical.choice`.  So a proof
has to hold for every choice of good places, also one by which robots hide a true end from each other again and
again; and a refutation has to work for every choice too.  Neither was found.

## What carries over to the third revision

The second revision is refuted as a whole: `Lemma3'` fails (`TwoLanding.not_exists_lemma3'_revStep2`, #6979) and two
robots can meet (`TwoDistinct.not_keepsDistinct_revStep2`, #6977).  Neither refutes `Lemma1'`.  It is replaced by
`rule3` (`Opaque/RevisedThree.lean`, #6990), whose Lemma 1 is a separate task (#6997).

* **As they are**, because they do not mention the rule: `rise_up`, `mem_view`, `sign_mul`, `not_terminal`,
  `end_of_view`, `view_facts`, `Ends.left`, `Ends.right`, `Calm`, `wt` and its lemmas, `mids`, `pot`, `pot_lt`.
* **With the same argument, but stated here for `rule2` or `revStep2` only**: `rule2_terminal`, `end_dest`, `dest_eq`,
  `rule2_onLevel`, `onLevel_rises`, `rule2_unlevel`, `sees_ends_up`, `calm_end`, `calm_levels`, `pot_mono`,
  `wt_const`, `ends_stay`, `pot_epoch`, `level_of_calm` (CONDITIONAL there too) and `level_or_disturbed`.  Their forms
  for `rule3` are in `Opaque/ThreeLevel.lean` (#6997).
* **Not**: `innerDest_left` and `innerDest_right`.  The end that goes inside has another destination in
  `rule3`; `endDest3_left` and `endDest3_right` of #6997 take their place.

## Search (scratch, `ownscratch/lane7/t6978/lvl.py`, no proof)

A climb for many epochs before the ends are level, with starts that hide a true end behind a robot of a false
level pair; five kinds of schedules; the simulator of #6899 (1500 bits, not exact arithmetic, pseudo-random good
places).  `n = 5, 8, 12`: 136484, 29214 and 7343 runs, all reached level ends, after at most 1.0 epochs per robot; at
most 4 downward moves of robots between the ends in a run, and at most 2 drops of one robot.  The search did not
choose the good places against the program, and did not test the flag.
-/

namespace MobilityMatters.Survey.Separation.Opaque.TwoLevel

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.InnerPoint
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo

noncomputable section

/-! ## The rule in one view -/

section View

open Classical

variable {m : ℕ} {z : P} {V : Finset (P × Fin m)}

theorem inner_point {x y c r t : ℝ} (hr : 0 < r) (h : r ≤ r * Real.cos t) (hx : x = c + r)
    (e : ℝ) (he : e = 1 ∨ e = -1) :
    Real.cos t = 1 ∧ y + r * (-(1 * Real.sin t)) = y ∧ x = c + r * (e * e * Real.cos t) := by
  have h1 : Real.cos t = 1 :=
    le_antisymm (Real.cos_le_one t) (le_of_mul_le_mul_left (by linarith) hr)
  have h2 : Real.sin t = 0 := by
    have := Real.sin_sq_add_cos_sq t
    rw [h1] at this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
  refine ⟨h1, by rw [h2]; ring, ?_⟩
  rcases he with rfl | rfl <;> rw [h1, hx] <;> ring

/-- An end that goes inside (`Leaves`) does not go outwards, unless it stays: left end. -/
theorem innerDest_left {b : P} (h : z 0 < b 0) (hx : innerDest z b z V (-1) 0 ≤ z 0) :
    innerDest z b z V (-1) = z := by
  have hr : radius z b = (b 0 - z 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have e0 : innerDest z b z V (-1) 0 = midX z b + radius z b *
      (-1 * 1 * Real.cos ((freeIdx (viewAt z b z V) (-1) : ℝ) * (viewAt z b z V).alpha)) := rfl
  have e1 : innerDest z b z V (-1) 1 = z 1 + radius z b *
      (-(1 * Real.sin ((freeIdx (viewAt z b z V) (-1) : ℝ) * (viewAt z b z V).alpha))) := rfl
  rw [e0] at hx
  have hm : midX z b = z 0 + radius z b := by rw [hr]; unfold midX; ring
  obtain ⟨h1, h2, -⟩ := inner_point (x := midX z b) (y := z 1) (c := z 0) (r := radius z b)
    (by rw [hr]; linarith) (by rw [hm] at hx; linarith) hm 1 (Or.inl rfl)
  refine P_ext ?_ (by rw [e1, h2])
  rw [e0, h1, hm]; ring

/-- The same for the right end. -/
theorem innerDest_right {a : P} (h : a 0 < z 0) (hl : a 1 = z 1)
    (hx : z 0 ≤ innerDest a z z V 1 0) : innerDest a z z V 1 = z := by
  have hr : radius a z = (z 0 - a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have e0 : innerDest a z z V 1 0 = midX a z + radius a z *
      (1 * 1 * Real.cos ((freeIdx (viewAt a z z V) 1 : ℝ) * (viewAt a z z V).alpha)) := rfl
  have e1 : innerDest a z z V 1 1 = a 1 + radius a z *
      (-(1 * Real.sin ((freeIdx (viewAt a z z V) 1 : ℝ) * (viewAt a z z V).alpha))) := rfl
  rw [e0] at hx
  have hm : z 0 = midX a z + radius a z := by rw [hr]; unfold midX; ring
  obtain ⟨h1, h2, -⟩ := inner_point (x := z 0) (y := a 1) (c := midX a z) (r := radius a z)
    (by rw [hr]; linarith) (by linarith) hm 1 (Or.inl rfl)
  refine P_ext ?_ (by rw [e1, h2, hl])
  rw [e0, h1]; linarith

/-- **What a terminal robot does that is alone in its column.**  A robot in sight is on its level, and then
it stays, unless it goes inside; or it is a lowest robot in sight, and stays; or it falls to the level of
a robot in sight. -/
theorem rule2_terminal {o : ℝ} (ho : o = 1 ∨ o = -1)
    (hT : ∀ x ∈ V.image Prod.fst, o * x 0 < o * z 0) :
    ((∃ x ∈ V.image Prod.fst, x 1 = z 1) ∧ (o * z 0 ≤ o * rule2 z V 0 → rule2 z V = z)) ∨
    ((∀ x ∈ V.image Prod.fst, z 1 ≤ x 1) ∧ rule2 z V = z) ∨
      ∃ x ∈ V.image Prod.fst, x 1 = rule2 z V 1 ∧ rule2 z V 1 < z 1 := by
  have hc : ∀ x ∈ V.image Prod.fst, x 0 ≠ z 0 := fun x hx h => by
    have := hT x hx; rw [h] at this; exact lt_irrefl _ this
  have ht : LeftTerm z (V.image Prod.fst) ∨ RightTerm z (V.image Prod.fst) := by
    rcases ho with rfl | rfl
    · exact Or.inr fun x hx => Or.inl (by linarith [hT x hx])
    · exact Or.inl fun x hx => Or.inl (by linarith [hT x hx])
  by_cases h1 : ∃ x ∈ V.image Prod.fst, x 1 = z 1
  · refine Or.inl ⟨h1, fun hout => ?_⟩
    rw [rule2_hold ht ⟨hc, h1⟩] at hout ⊢
    obtain ⟨x, hx, -⟩ := h1
    have h2 := hT x hx
    simp only [endDest_eq] at hout ⊢
    by_cases hL : LeftTerm z (V.image Prod.fst)
    · rw [ite_eq_left hL] at hout ⊢
      split_ifs at hout ⊢ with h3
      · have ho' : o = -1 := ho.resolve_left fun h => by
          rw [h] at h2; rcases hL x hx with h | h <;> linarith [h2, (h : _)]
        rw [ho'] at hout h2
        refine innerDest_left ?_ (by linarith)
        have h4 : x 0 ≤ rightEnd (V.image Prod.fst) 0 := Distinct.le_highOf hx fun q : P => q 0
        linarith
      · rfl
    · rw [ite_eq_right hL] at hout ⊢
      split_ifs at hout ⊢ with h3
      · have ho' : o = 1 := ho.resolve_right fun h => hL fun y hy => Or.inl (by
          have := hT y hy; rw [h] at this; linarith)
        rw [ho'] at hout h2
        refine innerDest_right ?_ h3.1 (by linarith)
        have h4 : leftEnd (V.image Prod.fst) 0 ≤ x 0 := Distinct.lowOf_le hx fun q : P => q 0
        linarith
      · rfl
  by_cases h2 : ∀ x ∈ V.image Prod.fst, z 1 ≤ x 1
  · refine Or.inr (Or.inl ⟨h2, ?_⟩)
    unfold rule2 endRule
    simp only
    rw [ite_eq_left ht, ite_eq_right fun h => h1 h.2, ite_eq_left ⟨hc, h2⟩]
  refine Or.inr (Or.inr ?_)
  have hd : rule2 z V 1 = bottom (insert z (V.image Prod.fst)) := by
    unfold rule2 endRule
    simp only
    rw [ite_eq_left ht, ite_eq_right fun h => h1 h.2, ite_eq_right fun h => h2 h.2]
    split_ifs <;> rfl
  push Not at h2
  obtain ⟨x, hx, hlt⟩ := h2
  obtain ⟨y, hy, he⟩ := lowOf_mem (Finset.insert_nonempty z (V.image Prod.fst)) fun q : P => q 1
  have h3 : bottom (insert z (V.image Prod.fst)) ≤ x 1 :=
    Distinct.lowOf_le (Finset.mem_insert_of_mem hx) fun q : P => q 1
  have h4 : y 1 = bottom (insert z (V.image Prod.fst)) := he
  rw [hd]
  refine ⟨y, (Finset.mem_insert.1 hy).resolve_left fun h => ?_, h4, by linarith⟩
  rw [h] at h4; linarith

theorem rise_up {S : Finset P} (hS : S.Nonempty) (hz : z ∉ S) : z 1 < RevisedTwo.rise z S 1 := by
  obtain ⟨w, ⟨-, w0, -⟩, e⟩ := aim_eq (S := S) (z := z)
    fun w => !₂[col3 z S w.1, z 1 + w.2 * (near z S / 3)]
  have h2 := near_pos hS hz
  have h3 : 0 < w.2 * (near z S / 3) := by positivity
  unfold RevisedTwo.rise; rw [e]
  show z 1 < z 1 + w.2 * (near z S / 3)
  linarith

/-- **On the level of an end in sight, a robot between the ends goes up**, for level ends as for others. -/
theorem rule2_onLevel (hS : (V.image Prod.fst).Nonempty) (hz : z ∉ V.image Prod.fst)
    (hT : ¬ (LeftTerm z (V.image Prod.fst) ∨ RightTerm z (V.image Prod.fst)))
    (h : z 1 = leftEnd (V.image Prod.fst) 1 ∨ z 1 = rightEnd (V.image Prod.fst) 1) :
    z 1 < rule2 z V 1 := by
  have hR := rise_up hS hz
  unfold rule2
  simp only
  rw [ite_eq_right hT]
  unfold midRule
  by_cases h1 : leftEnd (V.image Prod.fst) 1 = rightEnd (V.image Prod.fst) 1 ∧
      leftEnd (V.image Prod.fst) 0 < rightEnd (V.image Prod.fst) 0
  · rw [ite_eq_right (not_not.2 h1), ite_eq_left (h.elim id fun h => h.trans h1.1.symm)]
    exact hR
  · rw [ite_eq_left h1, ite_eq_left h]
    exact hR

/-- **Between two ends in sight that are not on one level, a robot stays or goes up.** -/
theorem rule2_unlevel (hS : (V.image Prod.fst).Nonempty) (hz : z ∉ V.image Prod.fst)
    (hT : ¬ (LeftTerm z (V.image Prod.fst) ∨ RightTerm z (V.image Prod.fst)))
    (h : leftEnd (V.image Prod.fst) 1 ≠ rightEnd (V.image Prod.fst) 1) :
    rule2 z V = z ∨ z 1 < rule2 z V 1 := by
  have hR := rise_up hS hz
  unfold rule2
  simp only
  rw [ite_eq_right hT]
  unfold midRule
  rw [ite_eq_left fun h' => h h'.1]
  split_ifs
  · exact Or.inr hR
  · exact Or.inl rfl

end View

/-! ## The step, for the true ends -/

section Step

variable {n m : ℕ} {col : Fin n → Fin m} {p : Config n} {a b e i : Fin n} {s o : ℝ}

theorem mem_view {x : P} : x ∈ (seenBy col s p i).image Prod.fst ↔
    ∃ j, j ≠ i ∧ SeesOpaque p i j ∧ Program.flip s (p j) = x := Distinct.mem_localPos

theorem dest_eq : destOf revisedTwo col s p i =
    Program.flip s (rule2 (Program.flip s (p i)) (seenBy col s p i)) := rfl

theorem sign_mul (hs : s = 1 ∨ s = -1) (ho : o = 1 ∨ o = -1) :
    (o * s = 1 ∨ o * s = -1) ∧ ∀ x : ℝ, o * s * (s * x) = o * x := by
  rcases hs with rfl | rfl <;> rcases ho with rfl | rfl <;> norm_num

/-- `rule2_terminal` for a true end `e`: `o = 1` for the right end and `o = -1` for the left one. -/
theorem end_dest (hs : s = 1 ∨ s = -1) (ho : o = 1 ∨ o = -1) (hE : ∀ j, j ≠ e → o * p j 0 < o * p e 0) :
    ((∃ j, j ≠ e ∧ SeesOpaque p e j ∧ p j 1 = p e 1) ∧
      (o * p e 0 ≤ o * destOf revisedTwo col s p e 0 → destOf revisedTwo col s p e = p e)) ∨
    ((∀ j, j ≠ e → SeesOpaque p e j → p e 1 ≤ p j 1) ∧ destOf revisedTwo col s p e = p e) ∨
      ∃ j, j ≠ e ∧ SeesOpaque p e j ∧ p j 1 = destOf revisedTwo col s p e 1 ∧
        destOf revisedTwo col s p e 1 < p e 1 := by
  obtain ⟨h1, h2⟩ := sign_mul hs ho
  have key := rule2_terminal (z := Program.flip s (p e)) (V := seenBy col s p e) h1 fun x hx => by
    obtain ⟨j, hj, -, rfl⟩ := mem_view.1 hx
    rw [flip_fst, flip_fst, h2, h2]; exact hE j hj
  rw [dest_eq]
  rcases key with ⟨⟨x, hx, h⟩, h'⟩ | ⟨h, h'⟩ | ⟨x, hx, h, h'⟩
  · obtain ⟨j, hj, hv, rfl⟩ := mem_view.1 hx
    rw [flip_snd, flip_snd] at h
    refine Or.inl ⟨⟨j, hj, hv, h⟩, fun hout => ?_⟩
    rw [h' ?_, Program.flip_flip hs]
    rw [flip_fst] at hout ⊢
    rw [h2]
    calc o * p e 0 ≤ _ := hout
      _ = _ := by ring
  · refine Or.inr (Or.inl ⟨fun j hj hv => ?_, by rw [h', Program.flip_flip hs]⟩)
    have := h _ (mem_view.2 ⟨j, hj, hv, rfl⟩)
    rwa [flip_snd, flip_snd] at this
  · obtain ⟨j, hj, hv, rfl⟩ := mem_view.1 hx
    rw [flip_snd] at h h'
    exact Or.inr (Or.inr ⟨j, hj, hv, by rw [flip_snd]; exact h, by rw [flip_snd]; exact h'⟩)

/-- A robot between the ends is no terminal robot in its own view, whoever is hidden. -/
theorem not_terminal (hp : Function.Injective p) (hs : s = 1 ∨ s = -1) (H : Ends p a b) (ha : i ≠ a)
    (hb : i ≠ b) :
    ¬ (LeftTerm (Program.flip s (p i)) ((seenBy col s p i).image Prod.fst) ∨
      RightTerm (Program.flip s (p i)) ((seenBy col s p i).image Prod.fst)) := by
  obtain ⟨h1, h2⟩ := H.2 i ha hb
  obtain ⟨k, hk, hv, t, t0, -, e0, -⟩ := Distinct.exists_sees hp ha.symm
  obtain ⟨l, hl, hw, u, u0, -, f0, -⟩ := Distinct.exists_sees hp hb.symm
  have h3 : p k 0 < p i 0 := by nlinarith
  have h4 : p i 0 < p l 0 := by nlinarith
  have mk := mem_view (col := col) (s := s) |>.2 ⟨k, hk, hv, rfl⟩
  have ml := mem_view (col := col) (s := s) |>.2 ⟨l, hl, hw, rfl⟩
  rintro (h | h)
  · have x1 := h _ mk
    have x2 := h _ ml
    simp only [flip_fst] at x1 x2
    rcases hs with rfl | rfl
    · rcases x1 with x | ⟨x, -⟩ <;> linarith
    · rcases x2 with x | ⟨x, -⟩ <;> linarith
  · have x1 := h _ mk
    have x2 := h _ ml
    simp only [flip_fst] at x1 x2
    rcases hs with rfl | rfl
    · rcases x2 with x | ⟨x, -⟩ <;> linarith
    · rcases x1 with x | ⟨x, -⟩ <;> linarith

/-- A true end in sight is an end of the view. -/
theorem end_of_view (hs : s = 1 ∨ s = -1) (ho : o = 1 ∨ o = -1)
    (hE : ∀ j, j ≠ e → o * p j 0 < o * p e 0) (hi : e ≠ i) (hv : SeesOpaque p i e) :
    (o * s = 1 → rightEnd ((seenBy col s p i).image Prod.fst) = Program.flip s (p e)) ∧
      (o * s = -1 → leftEnd ((seenBy col s p i).image Prod.fst) = Program.flip s (p e)) := by
  have hm := mem_view (col := col) (s := s) |>.2 ⟨e, hi, hv, rfl⟩
  obtain ⟨-, h2⟩ := sign_mul hs ho
  have key : ∀ x ∈ (seenBy col s p i).image Prod.fst, x ≠ Program.flip s (p e) →
      o * s * x 0 < o * s * Program.flip s (p e) 0 := fun x hx hne => by
    obtain ⟨j, -, -, rfl⟩ := mem_view.1 hx
    rw [flip_fst, flip_fst, h2, h2]
    exact hE j fun h => hne (by rw [h])
  constructor <;> intro h
  · exact InnerPoint.rightEnd_eq hm fun x hx hne => by have := key x hx hne; rw [h] at this; linarith
  · exact InnerPoint.leftEnd_eq hm fun x hx hne => by have := key x hx hne; rw [h] at this; linarith

theorem view_facts (hp : Function.Injective p) (hs : s = 1 ∨ s = -1) (ha : i ≠ a) :
    ((seenBy col s p i).image Prod.fst).Nonempty ∧
      Program.flip s (p i) ∉ (seenBy col s p i).image Prod.fst := by
  obtain ⟨k, hk, hv, -⟩ := Distinct.exists_sees hp ha.symm
  refine ⟨⟨_, mem_view.2 ⟨k, hk, hv, rfl⟩⟩, fun h => ?_⟩
  obtain ⟨j, hj, -, h⟩ := mem_view.1 h
  exact hj (hp (Distinct.flip_injective hs h))

/-- **On the level of a true end that it sees, a robot between the ends goes up.** -/
theorem onLevel_rises (hp : Function.Injective p) (hs : s = 1 ∨ s = -1) (H : Ends p a b) (ha : i ≠ a)
    (hb : i ≠ b) (ho : o = 1 ∨ o = -1) (hE : ∀ j, j ≠ e → o * p j 0 < o * p e 0) (hi : e ≠ i)
    (hv : SeesOpaque p i e) (hl : p i 1 = p e 1) : p i 1 < destOf revisedTwo col s p i 1 := by
  obtain ⟨h1, h2⟩ := view_facts (col := col) hp hs ha
  obtain ⟨h3, h4⟩ := end_of_view (col := col) hs ho hE hi hv
  have h := rule2_onLevel h1 h2 (not_terminal hp hs H ha hb) (by
    rcases (sign_mul hs ho).1 with h | h
    · right; rw [h3 h, flip_snd, flip_snd, hl]
    · left; rw [h4 h, flip_snd, flip_snd, hl])
  rw [flip_snd] at h
  rw [dest_eq, flip_snd]; exact h

theorem Ends.right (H : Ends p a b) : ∀ j, j ≠ b → (1 : ℝ) * p j 0 < 1 * p b 0 := fun j hj => by
  by_cases h : j = a
  · rw [h]; linarith [H.1]
  · linarith [(H.2 j h hj).2]

theorem Ends.left (H : Ends p a b) : ∀ j, j ≠ a → (-1 : ℝ) * p j 0 < -1 * p a 0 := fun j hj => by
  by_cases h : j = b
  · rw [h]; linarith [H.1]
  · linarith [(H.2 j hj h).1]

/-- **A robot that sees both true ends on two levels does not go down**: it stays or goes up. -/
theorem sees_ends_up (hp : Function.Injective p) (hs : s = 1 ∨ s = -1) (H : Ends p a b)
    (hl : p a 1 ≠ p b 1) (ha : i ≠ a) (hb : i ≠ b) (hva : SeesOpaque p i a) (hvb : SeesOpaque p i b) :
    destOf revisedTwo col s p i = p i ∨ p i 1 < destOf revisedTwo col s p i 1 := by
  obtain ⟨h1, h2⟩ := view_facts (col := col) hp hs ha
  have hA := end_of_view (col := col) hs (Or.inr rfl) (Ends.left H) ha.symm hva
  have hB := end_of_view (col := col) hs (Or.inl rfl) (Ends.right H) hb.symm hvb
  have h := rule2_unlevel h1 h2 (not_terminal hp hs H ha hb) (by
    rcases hs with e | e
    · rw [hA.2 (by rw [e]; norm_num), hB.1 (by rw [e]; norm_num), flip_snd, flip_snd]; exact hl
    · rw [hA.1 (by rw [e]; norm_num), hB.2 (by rw [e]; norm_num), flip_snd, flip_snd]; exact hl.symm)
  rw [dest_eq]
  rcases h with h | h
  · left; rw [h, Program.flip_flip hs]
  · right; rw [flip_snd] at h ⊢; exact h

end Step

/-! ## Calm rounds and the potential -/

section Calm

variable {n m : ℕ}

/-- **A calm round** from `p` to `q`: `a` and `b` stay the ends, neither goes inwards, and every other robot
stays or goes up. -/
def Calm (a b : Fin n) (p q : Config n) : Prop :=
  Ends q a b ∧ q a 0 ≤ p a 0 ∧ p b 0 ≤ q b 0 ∧ ∀ i, i ≠ a → i ≠ b → q i = p i ∨ p i 1 < q i 1

open Classical in
/-- The weight of a robot on the level `y` for an end on the level `e`: 2 below it, 1 on its level, 0 above. -/
def wt (y e : ℝ) : ℕ := if y < e then 2 else if y = e then 1 else 0

theorem wt_le_two (y e : ℝ) : wt y e ≤ 2 := by unfold wt; split_ifs <;> omega

theorem wt_mono {y y' e e' : ℝ} (h : y ≤ y') (h' : e' ≤ e) : wt y' e' ≤ wt y e := by
  unfold wt
  split_ifs <;> first | omega | (exfalso; grind)

theorem wt_lt {y y' e e' : ℝ} (_h : y ≤ y') (_h' : e' ≤ e) (hs : (y < e ∧ e' ≤ y') ∨ (y ≤ e ∧ e' < y')) :
    wt y' e' < wt y e := by
  unfold wt
  split_ifs <;> first | omega | (exfalso; grind)

theorem wt_eq_one {y e : ℝ} : wt y e = 1 ↔ y = e := by
  unfold wt
  split_ifs with h h' <;> simp_all
  exact h.ne

/-- The robots between the ends. -/
def mids (a b : Fin n) : Finset (Fin n) := Finset.univ.filter fun i => i ≠ a ∧ i ≠ b

theorem mem_mids {a b i : Fin n} : i ∈ mids a b ↔ i ≠ a ∧ i ≠ b := by simp [mids]

/-- **The potential**: the weights of the robots between the ends, for both ends. -/
def pot (a b : Fin n) (p : Config n) : ℕ :=
  ∑ i ∈ mids a b, (wt (p i 1) (p a 1) + wt (p i 1) (p b 1))

theorem pot_lt (a b : Fin n) (p : Config n) : pot a b p < 4 * n := by
  have h1 : pot a b p ≤ (mids a b).card * 4 := Finset.sum_le_card_nsmul _ _ 4 fun i _ => by
    have := wt_le_two (p i 1) (p a 1); have := wt_le_two (p i 1) (p b 1); omega
  have h2 : (mids a b).card < n := by
    have := Finset.card_lt_univ_of_notMem (s := mids a b) (x := a) fun h => (mem_mids.1 h).1 rfl
    simpa using this
  omega

variable {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {p : ℕ → Config n} {a b : Fin n}

/-- In a calm round an end stays, or falls to the level of another robot. -/
theorem calm_end (hr : Run revStep2 col σ p) {t : ℕ} (H : Ends (p t) a b)
    (hC : Calm a b (p t) (p (t + 1))) {e : Fin n} (he : e = a ∨ e = b) :
    p (t + 1) e = p t e ∨ ∃ j, j ≠ e ∧ p t j 1 = p (t + 1) e 1 ∧ p (t + 1) e 1 < p t e 1 := by
  obtain ⟨s, hs, hst⟩ := hr.step t
  by_cases hi : e ∈ σ t
  · have e1 : p (t + 1) e = destOf revisedTwo col (s e) (p t) e := by
      rw [hst]; exact ite_eq_left hi
    rcases he with rfl | rfl
    · rcases end_dest (col := col) (hs e) (Or.inr rfl) (Ends.left H) with ⟨-, h⟩ | ⟨-, h⟩ | ⟨j, h1, -, h2, h3⟩
      · left; rw [e1]; exact h (by rw [← e1]; linarith [hC.2.1])
      · left; rw [e1, h]
      · right; rw [e1]; exact ⟨j, h1, h2, h3⟩
    · rcases end_dest (col := col) (hs e) (Or.inl rfl) (Ends.right H) with ⟨-, h⟩ | ⟨-, h⟩ | ⟨j, h1, -, h2, h3⟩
      · left; rw [e1]; exact h (by rw [← e1]; linarith [hC.2.2.1])
      · left; rw [e1, h]
      · right; rw [e1]; exact ⟨j, h1, h2, h3⟩
  · left; rw [hst]; exact ite_eq_right hi

theorem calm_levels (hr : Run revStep2 col σ p) {t : ℕ} (H : Ends (p t) a b)
    (hC : Calm a b (p t) (p (t + 1))) :
    p (t + 1) a 1 ≤ p t a 1 ∧ p (t + 1) b 1 ≤ p t b 1 ∧
      ∀ i ∈ mids a b, p t i 1 ≤ p (t + 1) i 1 := by
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · rcases calm_end hr H hC (Or.inl rfl) with h | ⟨-, -, -, h⟩
    · rw [h]
    · exact h.le
  · rcases calm_end hr H hC (Or.inr rfl) with h | ⟨-, -, -, h⟩
    · rw [h]
    · exact h.le
  · rcases hC.2.2.2 i (mem_mids.1 hi).1 (mem_mids.1 hi).2 with h | h
    · rw [h]
    · exact h.le

/-- **The potential does not rise in a calm round.** -/
theorem pot_mono (hr : Run revStep2 col σ p) {t : ℕ} (H : Ends (p t) a b)
    (hC : Calm a b (p t) (p (t + 1))) : pot a b (p (t + 1)) ≤ pot a b (p t) := by
  obtain ⟨h1, h2, h3⟩ := calm_levels hr H hC
  exact Finset.sum_le_sum fun i hi => add_le_add (wt_mono (h3 i hi) h1) (wt_mono (h3 i hi) h2)

/-- If the potential does not fall in a calm round, no weight changes. -/
theorem wt_const (hr : Run revStep2 col σ p) {t : ℕ} (H : Ends (p t) a b)
    (hC : Calm a b (p t) (p (t + 1))) (hP : pot a b (p (t + 1)) = pot a b (p t)) {e i : Fin n}
    (he : e = a ∨ e = b) (hi : i ∈ mids a b) :
    wt (p (t + 1) i 1) (p (t + 1) e 1) = wt (p t i 1) (p t e 1) := by
  obtain ⟨h1, h2, h3⟩ := calm_levels hr H hC
  have h4 := (Finset.sum_eq_sum_iff_of_le fun i hi =>
    add_le_add (wt_mono (h3 i hi) h1) (wt_mono (h3 i hi) h2)).1 hP i hi
  have h5 := wt_mono (h3 i hi) h1
  have h6 := wt_mono (h3 i hi) h2
  rcases he with rfl | rfl <;> omega

/-- **If the potential does not fall in a calm round and the ends are not level after it, no end moves.** -/
theorem ends_stay (hr : Run revStep2 col σ p) {t : ℕ} (H : Ends (p t) a b)
    (hC : Calm a b (p t) (p (t + 1))) (hP : pot a b (p (t + 1)) = pot a b (p t))
    (hl : p (t + 1) a 1 ≠ p (t + 1) b 1) {e : Fin n} (he : e = a ∨ e = b) : p (t + 1) e = p t e := by
  -- an end does not fall to the level of a robot between the ends
  have h1 : ∀ {e j : Fin n}, (e = a ∨ e = b) → p t j 1 = p (t + 1) e 1 → p (t + 1) e 1 < p t e 1 →
      j ∉ mids a b := fun {e j} he h h' hj => by
    have h2 := (calm_levels hr H hC).2.2 j hj
    have h3 := wt_lt h2 h'.le (Or.inl ⟨by rw [h]; exact h', by rw [← h]; exact h2⟩)
    rw [wt_const hr H hC hP he hj] at h3
    exact lt_irrefl _ h3
  -- so it falls to the level of the other end, which stays then
  have h2 : ∀ {e e' : Fin n}, (e = a ∧ e' = b) ∨ (e = b ∧ e' = a) → p (t + 1) e = p t e := by
    intro e e' h
    have he : e = a ∨ e = b := h.imp And.left And.left
    have he' : e' = a ∨ e' = b := (h.imp And.right And.right).symm
    have hm : ∀ j, j ∉ mids a b → j = e ∨ j = e' := fun j hj => by
      by_contra hc
      push Not at hc
      refine hj (mem_mids.2 ?_)
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc
      · exact hc.symm
    refine (calm_end hr H hC he).resolve_right ?_
    rintro ⟨j, hj, h3, h4⟩
    obtain rfl := (hm j (h1 he h3 h4)).resolve_left hj
    rcases calm_end hr H hC he' with h5 | ⟨k, hk, h5, h6⟩
    · rw [← h5] at h3
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hl h3.symm
      · exact hl h3
    · obtain rfl := (hm k (h1 he' h5 h6)).resolve_right hk
      linarith
  rcases he with rfl | rfl
  · exact h2 (e' := b) (Or.inl ⟨rfl, rfl⟩)
  · exact h2 (e' := a) (Or.inr ⟨rfl, rfl⟩)

/-- **The potential falls in every epoch of calm rounds in which the ends are never level.** -/
theorem pot_epoch (hr : Run revStep2 col σ p) {s u : ℕ} (hσ : RoundEpoch σ s u) (H : Ends (p s) a b)
    (hC : ∀ r, s ≤ r → r < u → Calm a b (p r) (p (r + 1)))
    (hl : ∀ r, s ≤ r → r ≤ u → p r a 1 ≠ p r b 1) : pot a b (p u) < pot a b (p s) := by
  have hE : ∀ r, s ≤ r → r ≤ u → Ends (p r) a b := fun r h1 h2 => by
    rcases Nat.eq_or_lt_of_le h1 with rfl | h
    · exact H
    · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      exact (hC k (by omega) (by omega)).1
  have hmono : ∀ r r', s ≤ r → r ≤ r' → r' ≤ u → pot a b (p r') ≤ pot a b (p r) := by
    intro r r' h1 h2
    induction r', h2 using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k hk ih => exact fun h3 => (pot_mono hr (hE k (by omega) (by omega))
        (hC k (by omega) (by omega))).trans (ih (by omega))
  by_contra hcon
  have hP : ∀ r, s ≤ r → r < u → pot a b (p (r + 1)) = pot a b (p r) := fun r h1 h2 => by
    have := hmono s r le_rfl h1 (by omega)
    have := hmono r (r + 1) h1 (by omega) (by omega)
    have := hmono (r + 1) u (by omega) (by omega) le_rfl
    omega
  -- the ends do not move, no weight changes, robots on the level of an end do not move
  have hfix : ∀ r, s ≤ r → r ≤ u → (∀ e, e = a ∨ e = b → p r e = p s e ∧ ∀ i ∈ mids a b,
      wt (p r i 1) (p r e 1) = wt (p s i 1) (p s e 1) ∧ (p s i 1 = p s e 1 → p r i = p s i)) := by
    intro r h1
    induction r, h1 using Nat.le_induction with
    | base => exact fun _ e _ => ⟨rfl, fun i _ => ⟨rfl, fun _ => rfl⟩⟩
    | succ k hk ih =>
      intro h3 e he
      have hEk := hE k hk (by omega)
      have hCk := hC k hk (by omega)
      have hPk := hP k hk (by omega)
      obtain ⟨h4, h5⟩ := ih (by omega) e he
      have h6 := ends_stay hr hEk hCk hPk (hl (k + 1) (by omega) h3) he
      refine ⟨h6.trans h4, fun i hi => ?_⟩
      obtain ⟨h7, h8⟩ := h5 i hi
      have h9 := wt_const hr hEk hCk hPk he hi
      refine ⟨h9.trans h7, fun h => ?_⟩
      rcases hCk.2.2.2 i (mem_mids.1 hi).1 (mem_mids.1 hi).2 with h10 | h10
      · rw [h10, h8 h]
      · have h11 : p k i 1 = p k e 1 := by rw [h8 h, h4, h]
        have := wt_eq_one.1 (h9.trans (wt_eq_one.2 h11))
        rw [h6] at this
        linarith
  -- the higher end `e`, the other one `d`
  obtain ⟨e, d, o, ho, hed, hhi, hext⟩ : ∃ e d : Fin n, ∃ o : ℝ, (o = 1 ∨ o = -1) ∧
      ((e = a ∧ d = b) ∨ (e = b ∧ d = a)) ∧ p s d 1 < p s e 1 ∧
      ∀ r, s ≤ r → r ≤ u → ∀ j, j ≠ e → o * p r j 0 < o * p r e 0 := by
    rcases lt_or_gt_of_ne (hl s le_rfl hσ.1) with h | h
    · exact ⟨b, a, 1, Or.inl rfl, Or.inr ⟨rfl, rfl⟩, h, fun r h1 h2 => Ends.right (hE r h1 h2)⟩
    · exact ⟨a, b, -1, Or.inr rfl, Or.inl ⟨rfl, rfl⟩, h, fun r h1 h2 => Ends.left (hE r h1 h2)⟩
  have he : e = a ∨ e = b := hed.imp And.left And.left
  have hd : d = a ∨ d = b := (hed.imp And.right And.right).symm
  have hde : d ≠ e := fun h => by rw [h] at hhi; exact lt_irrefl _ hhi
  have hm : ∀ j, j ≠ e → j ≠ d → j ∈ mids a b := fun j h1 h2 => mem_mids.2 (by
    rcases hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩)
  have hlow : ∀ r, s ≤ r → r ≤ u → p r d 1 < p r e 1 := fun r h1 h2 => by
    rw [(hfix r h1 h2 d hd).1, (hfix r h1 h2 e he).1]; exact hhi
  -- a robot on the level of `e` at round `r` was there at round `s`
  have hon : ∀ r, s ≤ r → r ≤ u → ∀ j, j ≠ e → p r j 1 = p r e 1 →
      j ∈ mids a b ∧ p s j 1 = p s e 1 ∧ p r j = p s j := fun r h1 h2 j hj h => by
    have h3 : j ∈ mids a b := hm j hj fun h' => by
      have := hlow r h1 h2; rw [← h', h] at this; exact lt_irrefl _ this
    obtain ⟨h4, h5⟩ := (hfix r h1 h2 e he).2 j h3
    have h6 := wt_eq_one.1 (h4.symm.trans (wt_eq_one.2 h))
    exact ⟨h3, h6, h5 h6⟩
  by_cases hne : ((mids a b).filter fun i => p s i 1 = p s e 1).Nonempty
  · -- the robot on the level of `e` that is nearest to `e` goes up
    obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image _ (fun i => o * p s i 0) hne
    obtain ⟨hvm, hvl⟩ := Finset.mem_filter.1 hv
    obtain ⟨hva, hvb⟩ := mem_mids.1 hvm
    obtain ⟨r, h1, h2, h3⟩ := hσ.2 v
    have hve : e ≠ v := by rcases he with rfl | rfl; exacts [hva.symm, hvb.symm]
    have hpv := ((hfix r h1 h2.le e he).2 v hvm).2 hvl
    have hpe := (hfix r h1 h2.le e he).1
    have hsee : SeesOpaque (p r) v e := Distinct.sees_of fun l hl1 hl2 x x0 x1 e0 e1 => by
      have h4 : p r l 1 = p r e 1 := by
        rw [← e1, hpv, hpe, hvl]; ring
      obtain ⟨h5, h6, h7⟩ := hon r h1 h2.le l hl2 h4
      have h8 := hmax l (Finset.mem_filter.2 ⟨h5, h6⟩)
      simp only at h8
      have h9 := hext r h1 h2.le v hve.symm
      rw [← h7, ← e0, ← hpv] at h8
      nlinarith
    obtain ⟨g, hg, hst⟩ := hr.step r
    have h4 := onLevel_rises (col := col) (hr.inj r) (hg v) (hE r h1 h2.le) hva hvb ho
      (hext r h1 h2.le) hve hsee (by rw [hpv, hpe, hvl])
    have e1 : p (r + 1) v = destOf revisedTwo col (g v) (p r) v := by
      rw [hst]; exact ite_eq_left h3
    rw [← e1, ((hfix (r + 1) (by omega) h2 e he).2 v hvm).2 hvl, hpv] at h4
    exact lt_irrefl _ h4
  · -- nobody else is on the level of `e`: it falls
    obtain ⟨r, h1, h2, h3⟩ := hσ.2 e
    obtain ⟨g, hg, hst⟩ := hr.step r
    have e1 : p (r + 1) e = destOf revisedTwo col (g e) (p r) e := by
      rw [hst]; exact ite_eq_left h3
    have hstay : destOf revisedTwo col (g e) (p r) e = p r e := by
      rw [← e1, (hfix (r + 1) (by omega) h2 e he).1, (hfix r h1 h2.le e he).1]
    rcases end_dest (col := col) (hg e) ho (hext r h1 h2.le) with
      ⟨⟨j, hj, -, h⟩, -⟩ | ⟨h, -⟩ | ⟨j, -, -, -, h⟩
    · obtain ⟨h4, h5, -⟩ := hon r h1 h2.le j hj h
      exact hne ⟨j, Finset.mem_filter.2 ⟨h4, h5⟩⟩
    · obtain ⟨k, hk, hv, x, x0, -, -, h4⟩ := Distinct.exists_sees (hr.inj r) hde
      have h5 := h k hk hv
      have h6 := hlow r h1 h2.le
      nlinarith
    · rw [hstay] at h; exact lt_irrefl _ h

/-- **Calm rounds bring the ends to one level within `4 n` epochs.**  This is not `Lemma1'`: that the rounds
are calm is a hypothesis. -/
theorem level_of_calm (hr : Run revStep2 col σ p) {t T : ℕ} (H : Ends (p t) a b)
    (hC : ∀ r, t ≤ r → r < T → Calm a b (p r) (p (r + 1))) (hT : EpochsBetween σ (4 * n) t T) :
    ∃ u, t ≤ u ∧ u ≤ T ∧ Level (p u) := by
  by_contra hcon
  push Not at hcon
  have hE : ∀ r, t ≤ r → r ≤ T → Ends (p r) a b := fun r h1 h2 => by
    rcases Nat.eq_or_lt_of_le h1 with rfl | h
    · exact H
    · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      exact (hC k (by omega) (by omega)).1
  have key : ∀ k s, t ≤ s → pot a b (p s) < k → EpochsBetween σ k s T → False := by
    intro k
    induction k with
    | zero => intro s _ h; omega
    | succ k ih =>
      rintro s hs hk ⟨v, hv, hrest⟩
      have hvT := hrest.le
      have := pot_epoch hr hv (hE s hs (hv.1.trans hvT))
        (fun r h1 h2 => hC r (by omega) (by omega))
        fun r h1 h2 h => hcon r (by omega) (by omega) ⟨a, b, hE r (by omega) (by omega), h⟩
      exact ih v (hs.trans hv.1) (by omega) hrest
  exact key _ t le_rfl (pot_lt a b (p t)) hT

/-- **What stands in the way of `Lemma1'`.**  From unique ends, in `4 n` epochs: the ends come to one level, or
there is a round before that in which the ends change, or an end goes inwards, or a robot between the ends
moves without going up; and that robot does not see both ends. -/
theorem level_or_disturbed (hr : Run revStep2 col σ p) {t T : ℕ} (H : Ends (p t) a b)
    (hT : EpochsBetween σ (4 * n) t T) :
    (∃ u, t ≤ u ∧ u ≤ T ∧ Level (p u)) ∨
      ∃ r, t ≤ r ∧ r < T ∧ Ends (p r) a b ∧ p r a 1 ≠ p r b 1 ∧
        (¬ Ends (p (r + 1)) a b ∨ p r a 0 < p (r + 1) a 0 ∨ p (r + 1) b 0 < p r b 0 ∨
          ∃ i, i ≠ a ∧ i ≠ b ∧ p (r + 1) i ≠ p r i ∧ p (r + 1) i 1 ≤ p r i 1 ∧
            (¬ SeesOpaque (p r) i a ∨ ¬ SeesOpaque (p r) i b)) := by
  classical
  by_cases hC : ∀ r, t ≤ r → r < T → Calm a b (p r) (p (r + 1))
  · exact Or.inl (level_of_calm hr H hC hT)
  push Not at hC
  have hex : ∃ r, t ≤ r ∧ r < T ∧ ¬ Calm a b (p r) (p (r + 1)) := hC
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  have hmin : ∀ k, k < Nat.find hex → t ≤ k → Calm a b (p k) (p (k + 1)) := fun k hk htk => by
    by_contra h
    exact Nat.find_min hex hk ⟨htk, by omega, h⟩
  generalize Nat.find hex = r at h1 h2 h3 hmin
  have hEr : Ends (p r) a b := by
    rcases Nat.eq_or_lt_of_le h1 with rfl | h
    · exact H
    · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      exact (hmin k (by omega) (by omega)).1
  by_cases hl : p r a 1 = p r b 1
  · exact Or.inl ⟨r, h1, h2.le, a, b, hEr, hl⟩
  refine Or.inr ⟨r, h1, h2, hEr, hl, ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨g1, g2, g3, g4⟩ := hno
  refine h3 ⟨g1, g2, g3, fun i ha hb => ?_⟩
  by_contra hi
  push Not at hi
  obtain ⟨g5, g6⟩ := g4 i ha hb hi.1 hi.2
  obtain ⟨g, hg, hst⟩ := hr.step r
  by_cases hs : i ∈ σ r
  · have e1 : p (r + 1) i = destOf revisedTwo col (g i) (p r) i := by rw [hst]; exact ite_eq_left hs
    rcases sees_ends_up (col := col) (hr.inj r) (hg i) hEr hl ha hb g5 g6 with h | h
    · exact hi.1 (e1.trans h)
    · rw [← e1] at h; linarith [hi.2]
  · exact hi.1 (by rw [hst]; exact ite_eq_right hs)

end Calm

end

end MobilityMatters.Survey.Separation.Opaque.TwoLevel
