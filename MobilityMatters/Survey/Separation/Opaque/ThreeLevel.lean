module

public import MobilityMatters.Survey.Separation.Opaque.RevisedThree
public import MobilityMatters.Survey.Separation.Opaque.TwoLevel

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, third revision: when do the ends come to one level?

Hub task #6997, on **our** revised program (third revision, `Opaque/RevisedThree.lean`, #6990), never the algorithm
as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434).  The task is to prove or refute
`∃ c, Lemma1R revStep3 c`.  **It is neither proved nor refuted here: it stays OPEN**, and it is not pursued further,
because the third revision is refuted at a later stage: `Lemma5R revStep3 c` is false for every `c`
(`ThreeSectors.not_lemma5R`, #7000).  The lemmas for every `RiseRule` do not depend on that.  This file carries the argument of
`Opaque/TwoLevel.lean` over to rule 3, stated for every rule with three properties, and proves the fact by which the
simplest livelock fails.

| source | Lean name | status |
|---|---|---|
| Lemma 1, p. 16, third form | `RevisedThree.Lemma1R` for `revStep3` | OPEN: neither proved nor refuted; not pursued, since `Lemma5R revStep3 c` is false (#7000) |
| an end on the level of a robot in sight does not go outwards | `endDest3_left`, `endDest3_right` | PROVED, hypothesis: the other end in sight is on the other side |
| what a terminal robot does, whoever is hidden (stage 1, pp. 6-7, changed) | `rule3_terminal` | PROVED, hypothesis: it is alone in its column and extreme |
| on the level of an end in sight a robot between them goes up | `rule3_onLevel` | PROVED, hypotheses: somebody is in sight, its place is free, it is not terminal |
| between two ends in sight on two levels a robot stays or goes up | `rule3_unlevel` | PROVED, hypotheses: as before |
| the three properties, for the true ends | `RiseRule` | DEFINED |
| rule 3 has them | `riseRule_revisedThree` | PROVED |
| the potential falls in every epoch of calm rounds without level ends | `pot_mono`, `pot_epoch` | PROVED, hypotheses: `RiseRule R`, a run, unique ends, the rounds are `Calm` |
| calm rounds bring the ends to one level in `4 n` epochs | `level_of_calm` | PROVED (CONDITIONAL: all these rounds are `Calm`), hypotheses: `RiseRule R`, a run, unique ends |
| level ends in `4 n` epochs, or a round that is not calm before that | `level_or_disturbed` | PROVED, hypotheses: `RiseRule R`, a run, unique ends |
| the same for the third revision | `level_or_disturbed3` | PROVED, hypotheses: a run of `revStep3`, unique ends |
| after a good move of one robot, only a robot that was hidden from it can hide one that it saw | `hider_was_hidden` | PROVED, hypotheses: distinct positions, nobody else moves, the place is `Good` for the view |

`Calm`, the weights and the potential are those of `TwoLevel`.  A run (`Stages.Run`) has distinct positions at all
times by definition.

## What is missing for `Lemma1R`

* A bound `c n` on the epochs lost to rounds that are not calm.  By `level_or_disturbed3` this is a round in which an
  end goes inwards or is replaced, or a robot between the ends moves without going up, and does not see one of
  the true ends.  With two colours this includes the long moves of the stages 3 to 5 on a semicircle over false ends.
* That the ends become unique, for the flag `false`.  In a frame of sign `-1` the new column of a rise is on the
  other side, so a robot over an end can leave the common column outwards.
* For the flag `true`, that `SameExt3` (with `NoHeir3`) holds when the ends are level.

## The search (scratch, `ownscratch/lane7/t6997`; no proof)

`Good` restricts a destination only by the robots in sight, and `chooseTwo` is `Classical.choice`.  So a proof has to
hold for every choice of good places, and a refutation has to work for every choice too.  The search was therefore
for a cycle with places chosen against the program.

`loop.py`: eleven robots of one colour, ten at rest.  The last one is on the level of the left end and keeps it from
falling; it rises, goes over the diameter of a false pair `(-1, 0)`, `(1, 0)`, and lands where it was.  The other nine
hide the true ends from it at the right moments.  With the choice of places left free this has period 3, is fair, and
the ends are never level.  **It is no run of the program**: the second destination is on the lines through a hidden
robot and the robot of the semicircle that hides it from there (`good.py`: in all 300 parameter sets tried these two
lines, and no other level or line, are broken; `Free` was not tested).  `hider_was_hidden` is the reason: both robots
were in sight before that move.

By hand, NOT PROVED: with several robots that move by turns the same obstacle returns, since the robot nearest to an
outside robot on such a line sees it, and so makes no long move and does not come back.  No cycle was found that
avoids this, and no proof that there is none.
-/

namespace MobilityMatters.Survey.Separation.Opaque.ThreeLevel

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
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.TwoLevel (Calm wt wt_le_two wt_mono wt_lt wt_eq_one mids mem_mids pot
  pot_lt mem_view view_facts end_of_view not_terminal sign_mul rise_up Ends.right Ends.left)

noncomputable section

/-! ## The rule in one view -/

section View

open Classical

variable {m : ℕ} {z : P} {V : Finset (P × Fin m)}

/-- A place of the lower unit circle that is not to the right of `-1` is `(-1, 0)`; and its mirror image. -/
theorem polar_extreme {s t o : ℝ} (hs : s = 1 ∨ s = -1 ∨ s = 0) (ho : o = 1 ∨ o = -1)
    (h : 1 ≤ o * (polar s t 1).1) : (polar s t 1).1 = o ∧ (polar s t 1).2 = 0 := by
  have h1 := Real.sin_sq_add_cos_sq t
  have h2 := Real.cos_le_one t
  have h3 := Real.neg_one_le_cos t
  simp only [polar] at h ⊢
  have key : ∀ c : ℝ, (c = 1 ∨ c = -1) → Real.cos t = c → Real.sin t = 0 := fun c hc e => by
    rw [e] at h1
    refine pow_eq_zero_iff (two_ne_zero) |>.1 ?_
    rcases hc with rfl | rfl <;> linarith
  rcases ho with rfl | rfl <;> rcases hs with rfl | rfl | rfl
  · have e : Real.cos t = 1 := by linarith
    rw [e, key 1 (Or.inl rfl) e]; norm_num
  · have e : Real.cos t = -1 := by linarith
    rw [e, key _ (Or.inr rfl) e]; norm_num
  · norm_num at h
  · have e : Real.cos t = -1 := by linarith
    rw [e, key _ (Or.inr rfl) e]; norm_num
  · have e : Real.cos t = 1 := by linarith
    rw [e, key 1 (Or.inl rfl) e]; norm_num
  · norm_num at h

/-- The same for a grid point that is moved along the semicircle by the chart. -/
theorem bend_extreme {f : ℝ → ℝ} {s t o : ℝ} (hs : s = 1 ∨ s = -1) (ho : o = 1 ∨ o = -1)
    (h : 1 ≤ o * (bend f (polar s t 1)).1) :
    (bend f (polar s t 1)).1 = o ∧ (bend f (polar s t 1)).2 = 0 := by
  unfold bend at h ⊢
  split_ifs at h ⊢ with h1
  · refine polar_extreme ?_ ho h
    unfold side; split_ifs <;> simp
  · exact polar_extreme (hs.imp id Or.inl) ho h

/-- **A left end on the level of a robot in sight does not go outwards**: it stays, or goes to the right. -/
theorem endDest3_left {b : P} {S : Finset P} (h : z 0 < b 0) (hx : endDest3 z b z V S (-1) 0 ≤ z 0) :
    endDest3 z b z V S (-1) = z := by
  unfold endDest3 at hx ⊢
  split_ifs at hx ⊢ with hL
  · set w := bend (warp (viewAt z b z V)) ((chart (viewAt z b z V)).grid (-1)
      (freeIdx (chart (viewAt z b z V)) (-1)))
    have hr : radius z b = (b 0 - z 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
    have e0 : perform3 (viewAt z b z V) z b z S (.go ((chart (viewAt z b z V)).grid (-1)
        (freeIdx (chart (viewAt z b z V)) (-1)))) 0 = midX z b + radius z b * w.1 := rfl
    have e1 : perform3 (viewAt z b z V) z b z S (.go ((chart (viewAt z b z V)).grid (-1)
        (freeIdx (chart (viewAt z b z V)) (-1)))) 1 = z 1 + radius z b * w.2 := rfl
    have hm : midX z b = z 0 + radius z b := by rw [hr]; unfold midX; ring
    have hr0 : 0 < radius z b := by rw [hr]; linarith
    rw [e0, hm] at hx
    obtain ⟨h1, h2⟩ : w.1 = -1 ∧ w.2 = 0 := bend_extreme (Or.inr rfl) (Or.inr rfl) (show 1 ≤ -1 * w.1 by nlinarith)
    refine P_ext ?_ ?_
    · rw [e0, hm, h1]; ring
    · rw [e1, h2]; ring
  · rfl

/-- The same for the right end. -/
theorem endDest3_right {a : P} {S : Finset P} (h : a 0 < z 0) (hx : z 0 ≤ endDest3 a z z V S 1 0) :
    endDest3 a z z V S 1 = z := by
  unfold endDest3 at hx ⊢
  split_ifs at hx ⊢ with hL
  · set w := bend (warp (viewAt a z z V)) ((chart (viewAt a z z V)).grid 1
      (freeIdx (chart (viewAt a z z V)) 1))
    have hr : radius a z = (z 0 - a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
    have e0 : perform3 (viewAt a z z V) a z z S (.go ((chart (viewAt a z z V)).grid 1
        (freeIdx (chart (viewAt a z z V)) 1))) 0 = midX a z + radius a z * w.1 := rfl
    have e1 : perform3 (viewAt a z z V) a z z S (.go ((chart (viewAt a z z V)).grid 1
        (freeIdx (chart (viewAt a z z V)) 1))) 1 = a 1 + radius a z * w.2 := rfl
    have hm : midX a z = z 0 - radius a z := by rw [hr]; unfold midX; ring
    have hr0 : 0 < radius a z := by rw [hr]; linarith
    rw [e0, hm] at hx
    obtain ⟨h1, h2⟩ : w.1 = 1 ∧ w.2 = 0 := bend_extreme (Or.inl rfl) (Or.inl rfl) (show 1 ≤ 1 * w.1 by nlinarith)
    refine P_ext ?_ ?_
    · rw [e0, hm, h1]; ring
    · rw [e1, h2, hL.1]; ring
  · rfl

/-- **What a terminal robot does that is alone in its column** (rule 3).  A robot in sight is on its level, and
then it stays, unless it goes inside; or it is a lowest robot in sight, and stays; or it falls to the level
of a robot in sight. -/
theorem rule3_terminal {o : ℝ} (ho : o = 1 ∨ o = -1)
    (hT : ∀ x ∈ V.image Prod.fst, o * x 0 < o * z 0) :
    ((∃ x ∈ V.image Prod.fst, x 1 = z 1) ∧ (o * z 0 ≤ o * rule3 z V 0 → rule3 z V = z)) ∨
    ((∀ x ∈ V.image Prod.fst, z 1 ≤ x 1) ∧ rule3 z V = z) ∨
      ∃ x ∈ V.image Prod.fst, x 1 = rule3 z V 1 ∧ rule3 z V 1 < z 1 := by
  have hc : ∀ x ∈ V.image Prod.fst, x 0 ≠ z 0 := fun x hx h => by
    have := hT x hx; rw [h] at this; exact lt_irrefl _ this
  have ht : LeftTerm z (V.image Prod.fst) ∨ RightTerm z (V.image Prod.fst) := by
    rcases ho with rfl | rfl
    · exact Or.inr fun x hx => Or.inl (by linarith [hT x hx])
    · exact Or.inl fun x hx => Or.inl (by linarith [hT x hx])
  by_cases h1 : ∃ x ∈ V.image Prod.fst, x 1 = z 1
  · refine Or.inl ⟨h1, fun hout => ?_⟩
    rw [rule3_hold ht ⟨hc, h1⟩] at hout ⊢
    obtain ⟨x, hx, -⟩ := h1
    have h2 := hT x hx
    by_cases hL : LeftTerm z (V.image Prod.fst)
    · rw [ite_eq_left hL] at hout ⊢
      have ho' : o = -1 := ho.resolve_left fun h => by
        rw [h] at h2; rcases hL x hx with h | h <;> linarith [h2, (h : _)]
      rw [ho'] at hout h2
      refine endDest3_left ?_ (by linarith)
      have h4 : x 0 ≤ rightEnd (V.image Prod.fst) 0 := Distinct.le_highOf hx fun q : P => q 0
      linarith
    · rw [ite_eq_right hL] at hout ⊢
      have ho' : o = 1 := ho.resolve_right fun h => hL fun y hy => Or.inl (by
        have := hT y hy; rw [h] at this; linarith)
      rw [ho'] at hout h2
      refine endDest3_right ?_ (by linarith)
      have h4 : leftEnd (V.image Prod.fst) 0 ≤ x 0 := Distinct.lowOf_le hx fun q : P => q 0
      linarith
  by_cases h2 : ∀ x ∈ V.image Prod.fst, z 1 ≤ x 1
  · refine Or.inr (Or.inl ⟨h2, ?_⟩)
    unfold rule3 endRule3
    simp only
    rw [ite_eq_left ht, ite_eq_right fun h => h1 h.2, ite_eq_left ⟨hc, h2⟩]
  refine Or.inr (Or.inr ?_)
  have hd : rule3 z V 1 = bottom (insert z (V.image Prod.fst)) := by
    unfold rule3 endRule3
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

/-- **On the level of an end in sight, a robot between the ends goes up** (rule 3). -/
theorem rule3_onLevel (hS : (V.image Prod.fst).Nonempty) (hz : z ∉ V.image Prod.fst)
    (hT : ¬ (LeftTerm z (V.image Prod.fst) ∨ RightTerm z (V.image Prod.fst)))
    (h : z 1 = leftEnd (V.image Prod.fst) 1 ∨ z 1 = rightEnd (V.image Prod.fst) 1) :
    z 1 < rule3 z V 1 := by
  have hR := rise_up hS hz
  unfold rule3
  simp only
  rw [ite_eq_right hT]
  unfold midRule3
  by_cases h1 : leftEnd (V.image Prod.fst) 1 = rightEnd (V.image Prod.fst) 1 ∧
      leftEnd (V.image Prod.fst) 0 < rightEnd (V.image Prod.fst) 0
  · rw [ite_eq_right (not_not.2 h1), ite_eq_left (h.elim id fun h => h.trans h1.1.symm)]
    exact hR
  · rw [ite_eq_left h1, ite_eq_left h]
    exact hR

/-- **Between two ends in sight that are not on one level, a robot stays or goes up** (rule 3). -/
theorem rule3_unlevel (hS : (V.image Prod.fst).Nonempty) (hz : z ∉ V.image Prod.fst)
    (hT : ¬ (LeftTerm z (V.image Prod.fst) ∨ RightTerm z (V.image Prod.fst)))
    (h : leftEnd (V.image Prod.fst) 1 ≠ rightEnd (V.image Prod.fst) 1) :
    rule3 z V = z ∨ z 1 < rule3 z V 1 := by
  have hR := rise_up hS hz
  unfold rule3
  simp only
  rw [ite_eq_right hT]
  unfold midRule3
  rw [ite_eq_left fun h' => h h'.1]
  split_ifs
  · exact Or.inr hR
  · exact Or.inl rfl

end View

/-! ## What the argument needs of a rule -/

/-- The step of a rule, for every number of robots and every palette. -/
def ruleStep (R : RuleFn) : StepRule := fun _ _ => stepOf R

/-- **What the argument needs of a rule**, whoever is hidden.  `ends`: a unique end with a robot in
sight on its level stays or goes inwards; else it stays if nobody in sight is lower, or falls to the level of a robot in sight.
`onLevel`: a robot between the ends, on the level of a true end that it sees, goes up.  `between`: a robot
that sees both true ends, on two levels, stays or goes up. -/
structure RiseRule (R : RuleFn) : Prop where
  ends : ∀ {n m : ℕ} (col : Fin n → Fin m) {p : Config n} {e : Fin n} {s o : ℝ}, (s = 1 ∨ s = -1) →
    (o = 1 ∨ o = -1) → (∀ j, j ≠ e → o * p j 0 < o * p e 0) →
      ((∃ j, j ≠ e ∧ SeesOpaque p e j ∧ p j 1 = p e 1) ∧
        (o * p e 0 ≤ o * destOf R col s p e 0 → destOf R col s p e = p e)) ∨
      ((∀ j, j ≠ e → SeesOpaque p e j → p e 1 ≤ p j 1) ∧ destOf R col s p e = p e) ∨
        ∃ j, j ≠ e ∧ SeesOpaque p e j ∧ p j 1 = destOf R col s p e 1 ∧ destOf R col s p e 1 < p e 1
  onLevel : ∀ {n m : ℕ} (col : Fin n → Fin m) {p : Config n} {a b e i : Fin n} {s o : ℝ},
    Function.Injective p → (s = 1 ∨ s = -1) → Ends p a b → i ≠ a → i ≠ b → (o = 1 ∨ o = -1) →
      (∀ j, j ≠ e → o * p j 0 < o * p e 0) → e ≠ i → SeesOpaque p i e → p i 1 = p e 1 →
        p i 1 < destOf R col s p i 1
  between : ∀ {n m : ℕ} (col : Fin n → Fin m) {p : Config n} {a b i : Fin n} {s : ℝ},
    Function.Injective p → (s = 1 ∨ s = -1) → Ends p a b → p a 1 ≠ p b 1 → i ≠ a → i ≠ b →
      SeesOpaque p i a → SeesOpaque p i b → destOf R col s p i = p i ∨ p i 1 < destOf R col s p i 1

theorem dest3_eq {n m : ℕ} {col : Fin n → Fin m} {p : Config n} {i : Fin n} {s : ℝ} :
    destOf revisedThree col s p i =
      Program.flip s (rule3 (Program.flip s (p i)) (seenBy col s p i)) := rfl

/-- **The rule of the third revision has these three properties.** -/
theorem riseRule_revisedThree : RiseRule revisedThree where
  ends := by
    intro n m col p e s o hs ho hE
    obtain ⟨h1, h2⟩ := sign_mul hs ho
    have key := rule3_terminal (z := Program.flip s (p e)) (V := seenBy col s p e) h1 fun x hx => by
      obtain ⟨j, hj, -, rfl⟩ := mem_view.1 hx
      rw [flip_fst, flip_fst, h2, h2]; exact hE j hj
    rw [dest3_eq]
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
  onLevel := by
    intro n m col p a b e i s o hp hs H ha hb ho hE hi hv hl
    obtain ⟨h1, h2⟩ := view_facts (col := col) hp hs ha
    obtain ⟨h3, h4⟩ := end_of_view (col := col) hs ho hE hi hv
    have h := rule3_onLevel h1 h2 (not_terminal hp hs H ha hb) (by
      rcases (sign_mul hs ho).1 with h | h
      · right; rw [h3 h, flip_snd, flip_snd, hl]
      · left; rw [h4 h, flip_snd, flip_snd, hl])
    rw [flip_snd] at h
    rw [dest3_eq, flip_snd]; exact h
  between := by
    intro n m col p a b i s hp hs H hl ha hb hva hvb
    obtain ⟨h1, h2⟩ := view_facts (col := col) hp hs ha
    have hA := end_of_view (col := col) hs (Or.inr rfl) (Ends.left H) ha.symm hva
    have hB := end_of_view (col := col) hs (Or.inl rfl) (Ends.right H) hb.symm hvb
    have h := rule3_unlevel h1 h2 (not_terminal hp hs H ha hb) (by
      rcases hs with e | e
      · rw [hA.2 (by rw [e]; norm_num), hB.1 (by rw [e]; norm_num), flip_snd, flip_snd]; exact hl
      · rw [hA.1 (by rw [e]; norm_num), hB.2 (by rw [e]; norm_num), flip_snd, flip_snd]; exact hl.symm)
    rw [dest3_eq]
    rcases h with h | h
    · left; rw [h, Program.flip_flip hs]
    · right; rw [flip_snd] at h ⊢; exact h

/-! ## Calm rounds, for every rule with these properties -/

section Calm

variable {n m : ℕ} {R : RuleFn} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {p : ℕ → Config n}
  {a b : Fin n}

/-- In a calm round an end stays, or falls to the level of another robot. -/
theorem calm_end (hR : RiseRule R) (hr : Run (ruleStep R) col σ p) {t : ℕ} (H : Ends (p t) a b)
    (hC : Calm a b (p t) (p (t + 1))) {e : Fin n} (he : e = a ∨ e = b) :
    p (t + 1) e = p t e ∨ ∃ j, j ≠ e ∧ p t j 1 = p (t + 1) e 1 ∧ p (t + 1) e 1 < p t e 1 := by
  obtain ⟨s, hs, hst⟩ := hr.step t
  by_cases hi : e ∈ σ t
  · have e1 : p (t + 1) e = destOf R col (s e) (p t) e := by
      rw [hst]; exact ite_eq_left hi
    rcases he with rfl | rfl
    · rcases hR.ends col (hs e) (Or.inr rfl) (Ends.left H) with ⟨-, h⟩ | ⟨-, h⟩ | ⟨j, h1, -, h2, h3⟩
      · left; rw [e1]; exact h (by rw [← e1]; linarith [hC.2.1])
      · left; rw [e1, h]
      · right; rw [e1]; exact ⟨j, h1, h2, h3⟩
    · rcases hR.ends col (hs e) (Or.inl rfl) (Ends.right H) with ⟨-, h⟩ | ⟨-, h⟩ | ⟨j, h1, -, h2, h3⟩
      · left; rw [e1]; exact h (by rw [← e1]; linarith [hC.2.2.1])
      · left; rw [e1, h]
      · right; rw [e1]; exact ⟨j, h1, h2, h3⟩
  · left; rw [hst]; exact ite_eq_right hi

theorem calm_levels (hR : RiseRule R) (hr : Run (ruleStep R) col σ p) {t : ℕ} (H : Ends (p t) a b)
    (hC : Calm a b (p t) (p (t + 1))) :
    p (t + 1) a 1 ≤ p t a 1 ∧ p (t + 1) b 1 ≤ p t b 1 ∧
      ∀ i ∈ mids a b, p t i 1 ≤ p (t + 1) i 1 := by
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · rcases calm_end hR hr H hC (Or.inl rfl) with h | ⟨-, -, -, h⟩
    · rw [h]
    · exact h.le
  · rcases calm_end hR hr H hC (Or.inr rfl) with h | ⟨-, -, -, h⟩
    · rw [h]
    · exact h.le
  · rcases hC.2.2.2 i (mem_mids.1 hi).1 (mem_mids.1 hi).2 with h | h
    · rw [h]
    · exact h.le

/-- **The potential does not rise in a calm round.** -/
theorem pot_mono (hR : RiseRule R) (hr : Run (ruleStep R) col σ p) {t : ℕ} (H : Ends (p t) a b)
    (hC : Calm a b (p t) (p (t + 1))) : pot a b (p (t + 1)) ≤ pot a b (p t) := by
  obtain ⟨h1, h2, h3⟩ := calm_levels hR hr H hC
  exact Finset.sum_le_sum fun i hi => add_le_add (wt_mono (h3 i hi) h1) (wt_mono (h3 i hi) h2)

/-- If the potential does not fall in a calm round, no weight changes. -/
theorem wt_const (hR : RiseRule R) (hr : Run (ruleStep R) col σ p) {t : ℕ} (H : Ends (p t) a b)
    (hC : Calm a b (p t) (p (t + 1))) (hP : pot a b (p (t + 1)) = pot a b (p t)) {e i : Fin n}
    (he : e = a ∨ e = b) (hi : i ∈ mids a b) :
    wt (p (t + 1) i 1) (p (t + 1) e 1) = wt (p t i 1) (p t e 1) := by
  obtain ⟨h1, h2, h3⟩ := calm_levels hR hr H hC
  have h4 := (Finset.sum_eq_sum_iff_of_le fun i hi =>
    add_le_add (wt_mono (h3 i hi) h1) (wt_mono (h3 i hi) h2)).1 hP i hi
  have h5 := wt_mono (h3 i hi) h1
  have h6 := wt_mono (h3 i hi) h2
  rcases he with rfl | rfl <;> omega

/-- **If the potential does not fall in a calm round and the ends are not level after it, no end moves.** -/
theorem ends_stay (hR : RiseRule R) (hr : Run (ruleStep R) col σ p) {t : ℕ} (H : Ends (p t) a b)
    (hC : Calm a b (p t) (p (t + 1))) (hP : pot a b (p (t + 1)) = pot a b (p t))
    (hl : p (t + 1) a 1 ≠ p (t + 1) b 1) {e : Fin n} (he : e = a ∨ e = b) : p (t + 1) e = p t e := by
  -- an end does not fall to the level of a robot between the ends
  have h1 : ∀ {e j : Fin n}, (e = a ∨ e = b) → p t j 1 = p (t + 1) e 1 → p (t + 1) e 1 < p t e 1 →
      j ∉ mids a b := fun {e j} he h h' hj => by
    have h2 := (calm_levels hR hr H hC).2.2 j hj
    have h3 := wt_lt h2 h'.le (Or.inl ⟨by rw [h]; exact h', by rw [← h]; exact h2⟩)
    rw [wt_const hR hr H hC hP he hj] at h3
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
    refine (calm_end hR hr H hC he).resolve_right ?_
    rintro ⟨j, hj, h3, h4⟩
    obtain rfl := (hm j (h1 he h3 h4)).resolve_left hj
    rcases calm_end hR hr H hC he' with h5 | ⟨k, hk, h5, h6⟩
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
theorem pot_epoch (hR : RiseRule R) (hr : Run (ruleStep R) col σ p) {s u : ℕ} (hσ : RoundEpoch σ s u) (H : Ends (p s) a b)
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
    | succ k hk ih => exact fun h3 => (pot_mono hR hr (hE k (by omega) (by omega))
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
      have h6 := ends_stay hR hr hEk hCk hPk (hl (k + 1) (by omega) h3) he
      refine ⟨h6.trans h4, fun i hi => ?_⟩
      obtain ⟨h7, h8⟩ := h5 i hi
      have h9 := wt_const hR hr hEk hCk hPk he hi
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
    have h4 := hR.onLevel col (hr.inj r) (hg v) (hE r h1 h2.le) hva hvb ho
      (hext r h1 h2.le) hve hsee (by rw [hpv, hpe, hvl])
    have e1 : p (r + 1) v = destOf R col (g v) (p r) v := by
      rw [hst]; exact ite_eq_left h3
    rw [← e1, ((hfix (r + 1) (by omega) h2 e he).2 v hvm).2 hvl, hpv] at h4
    exact lt_irrefl _ h4
  · -- nobody else is on the level of `e`: it falls
    obtain ⟨r, h1, h2, h3⟩ := hσ.2 e
    obtain ⟨g, hg, hst⟩ := hr.step r
    have e1 : p (r + 1) e = destOf R col (g e) (p r) e := by
      rw [hst]; exact ite_eq_left h3
    have hstay : destOf R col (g e) (p r) e = p r e := by
      rw [← e1, (hfix (r + 1) (by omega) h2 e he).1, (hfix r h1 h2.le e he).1]
    rcases hR.ends col (hg e) ho (hext r h1 h2.le) with
      ⟨⟨j, hj, -, h⟩, -⟩ | ⟨h, -⟩ | ⟨j, -, -, -, h⟩
    · obtain ⟨h4, h5, -⟩ := hon r h1 h2.le j hj h
      exact hne ⟨j, Finset.mem_filter.2 ⟨h4, h5⟩⟩
    · obtain ⟨k, hk, hv, x, x0, -, -, h4⟩ := Distinct.exists_sees (hr.inj r) hde
      have h5 := h k hk hv
      have h6 := hlow r h1 h2.le
      nlinarith
    · rw [hstay] at h; exact lt_irrefl _ h

/-- **Calm rounds bring the ends to one level within `4 n` epochs.**  This is not `Lemma1R`: that the rounds
are calm is a hypothesis. -/
theorem level_of_calm (hR : RiseRule R) (hr : Run (ruleStep R) col σ p) {t T : ℕ} (H : Ends (p t) a b)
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
      have := pot_epoch hR hr hv (hE s hs (hv.1.trans hvT))
        (fun r h1 h2 => hC r (by omega) (by omega))
        fun r h1 h2 h => hcon r (by omega) (by omega) ⟨a, b, hE r (by omega) (by omega), h⟩
      exact ih v (hs.trans hv.1) (by omega) hrest
  exact key _ t le_rfl (pot_lt a b (p t)) hT

/-- **What stands in the way of `Lemma1R`.**  From unique ends, in `4 n` epochs: the ends come to one level, or
there is a round before that in which the ends change, or an end goes inwards, or a robot between the ends
moves without going up; and that robot does not see both ends. -/
theorem level_or_disturbed (hR : RiseRule R) (hr : Run (ruleStep R) col σ p) {t T : ℕ} (H : Ends (p t) a b)
    (hT : EpochsBetween σ (4 * n) t T) :
    (∃ u, t ≤ u ∧ u ≤ T ∧ Level (p u)) ∨
      ∃ r, t ≤ r ∧ r < T ∧ Ends (p r) a b ∧ p r a 1 ≠ p r b 1 ∧
        (¬ Ends (p (r + 1)) a b ∨ p r a 0 < p (r + 1) a 0 ∨ p (r + 1) b 0 < p r b 0 ∨
          ∃ i, i ≠ a ∧ i ≠ b ∧ p (r + 1) i ≠ p r i ∧ p (r + 1) i 1 ≤ p r i 1 ∧
            (¬ SeesOpaque (p r) i a ∨ ¬ SeesOpaque (p r) i b)) := by
  classical
  by_cases hC : ∀ r, t ≤ r → r < T → Calm a b (p r) (p (r + 1))
  · exact Or.inl (level_of_calm hR hr H hC hT)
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
  · have e1 : p (r + 1) i = destOf R col (g i) (p r) i := by rw [hst]; exact ite_eq_left hs
    rcases hR.between col (hr.inj r) (hg i) hEr hl ha hb g5 g6 with h | h
    · exact hi.1 (e1.trans h)
    · rw [← e1] at h; linarith [hi.2]
  · exact hi.1 (by rw [hst]; exact ite_eq_right hs)

end Calm

/-! ## The third revision -/

section Third

variable {n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {p : ℕ → Config n} {a b : Fin n}

/-- **Level ends within `4 n` epochs, or a round that is not calm before that**, for `revStep3`. -/
theorem level_or_disturbed3 (hr : Run revStep3 col σ p) {t T : ℕ} (H : Ends (p t) a b)
    (hT : EpochsBetween σ (4 * n) t T) :
    (∃ u, t ≤ u ∧ u ≤ T ∧ Level (p u)) ∨
      ∃ r, t ≤ r ∧ r < T ∧ Ends (p r) a b ∧ p r a 1 ≠ p r b 1 ∧
        (¬ Ends (p (r + 1)) a b ∨ p r a 0 < p (r + 1) a 0 ∨ p (r + 1) b 0 < p r b 0 ∨
          ∃ i, i ≠ a ∧ i ≠ b ∧ p (r + 1) i ≠ p r i ∧ p (r + 1) i 1 ≤ p r i 1 ∧
            (¬ SeesOpaque (p r) i a ∨ ¬ SeesOpaque (p r) i b)) :=
  level_or_disturbed riseRule_revisedThree hr H hT

/-- **Who was in sight can be hidden afterwards only by a robot that was hidden.**  The robot `i` alone moves, to a
good place for its view.  If it saw `u` before and `w` is on the way to `u` now, it did not see `w` before.  So a
robot at rest that `i` sees never comes to hide another one that `i` sees. -/
theorem hider_was_hidden {p q : Config n} {i u w : Fin n} {s : ℝ} (hp : Function.Injective p)
    (hs : s = 1 ∨ s = -1) (hq : ∀ j, j ≠ i → q j = p j)
    (hg : Good ((seenBy col s p i).image Prod.fst) (Program.flip s (p i)) (Program.flip s (q i)))
    (hu : u ≠ i) (hw : w ≠ i) (hwu : w ≠ u) (hv : SeesOpaque p i u) {x : ℝ}
    (h0 : q i 0 + x * (q u 0 - q i 0) = q w 0) (h1 : q i 1 + x * (q u 1 - q i 1) = q w 1) :
    ¬ SeesOpaque p i w := fun hv' => by
  have hne : Program.flip s (p w) ≠ Program.flip s (p u) := fun h =>
    hwu (hp (Distinct.flip_injective hs h))
  refine hg.2.2 _ (mem_view.2 ⟨w, hw, hv', rfl⟩) _ (mem_view.2 ⟨u, hu, hv, rfl⟩) hne ?_
  rw [hq u hu, hq w hw] at h0 h1
  unfold turn
  simp only [flip_fst, flip_snd]
  rw [← h0, ← h1]; ring

end Third

end

end MobilityMatters.Survey.Separation.Opaque.ThreeLevel
