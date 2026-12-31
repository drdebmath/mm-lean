module

public import MobilityMatters.Survey.Separation.Opaque.FiveFresh
public import MobilityMatters.Survey.Separation.Opaque.FiveLifts

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: no deadlock in any state

Hub task #7100, on **our** revised program (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm as
printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the journal version was not read).
`RevisedFive.Waiting5` is **true**: for every choice `χ` with the two known properties (`FourLevel.Chooser`), in every state
that is not final some robot moves whenever it is active, whichever robots are active with it and whatever the signs of the
frames are.  This is a statement of our own about one state; the source has no such lemma.  It gives no bound and no progress,
and the assembly of Theorem 1 does not use it.  Theorem 1 is not proved here, and no survey row is booked.

| source | Lean name | status |
|---|---|---|
| no deadlock, for the fifth revision (ours) | `waiting5`, for one choice `waiting_step5` | PROVED, no hypothesis besides `Chooser χ` and those inside `Waiting`: every colour is on two robots, distinct robots, the state is not `Done` |
| the same: if every robot stays for one sign of its own, the state is final | `still5_done` | PROVED, hypotheses: `Chooser χ`, distinct robots, every colour on two robots, at least two robots |
| nobody is higher than an end, and everybody else is lower, if all stay | `still5_top`, `still5_base` | PROVED, hypotheses: `Chooser χ`, distinct robots, at least two robots |
| such a state is `Quiet` | `still5_quiet` | PROVED, hypotheses: `Chooser χ`, distinct robots, all stay, `Base`, all others lower than the ends |
| in a `Quiet` state a highest loose robot sees everybody; all others are in the disc and everybody sees everybody | `quiet_sees_all`, `quiet_all` | PROVED, **no rule named**, hypotheses: distinct robots, `Base`, `Quiet`; for `quiet_all` all others are lower than the ends |
| a robot on the top row that sees an end moves | `row_moves` | PROVED, hypotheses: `Chooser χ`, distinct robots, robots on both sides, nobody higher |
| an end that stays sees nobody outside the disc | `end_narrow` | PROVED, hypotheses: distinct robots, `Base`, all others lower, the ends see each other |
| the robot that hides an outside robot from an end moves | `hider5_moves` | PROVED, hypotheses: `Chooser χ`, distinct robots, `Base`, all others lower, it sees both ends and the outside robot |
| when a robot inside stays, for the fifth and for the third revision | `loose5_iff`, `loose3_iff` | PROVED, hypotheses: distinct robots, `Base`, it sees both ends and is in the disc; for `loose5_iff` also `Chooser χ` and all others lower |
| a robot of the semicircle at a rational angle that stays sees robots in general position | `circ5_apart` | PROVED, hypotheses: `Chooser χ`, distinct robots, `Base`, all others lower, it sees both ends and a loose robot |
| with everybody in sight and in the disc, a robot stays under `rule5By χ` if and only if it stays under `rule4` | `rest_iff_rest4` | PROVED, hypotheses: `Chooser χ`, distinct robots, `Base`, all others lower and in the disc, everybody sees everybody |
| progress in a bounded number of epochs, Lemmas 1 to 5, pp. 16-21 | `RevisedFive.Remaining5` | not treated here |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

`Base` (`ThreeWaiting`): two robots alone in the outermost columns, on one level, nobody else on it.  Loose (`Loo`): lower than
the ends and not on the semicircle.  "All stay" is `Still5`: each robot keeps its place for at least one sign of its own frame.

## The proof

Suppose that every robot stays for one sign of its own.
1. *Ends.*  An end with somebody higher moves (`FiveLifts.round5`).  So both ends are at the top.  If somebody else is on the top
   row, the one next to the left end sees it and goes down.  So all others are lower than the ends.
2. *A highest loose robot sees both ends*: a robot that hides an end from it is on the semicircle and shifts (`Blocks5`).
3. *A loose robot that sees both ends is in the disc*, else the end goes further out (`Wide5`).  Inside it goes down, unless its
   view is legal.  So it has the `Facts` of `ThreeWaiting`.  A robot of the semicircle at a rational angle that sees somebody loose
   shifts, unless its view is legal or it holds (`Hold4`); both contain general position.
4. So everybody sees everybody and is in the disc (`quiet_all`, the argument of `ThreeWaiting.still_sees_all`, here without a rule).
5. In such a state `rule5By χ` and `rule4` let the same robots stay (`rest_iff_rest4`), and `FourRise.still4_done` applies.

`quiet_all` names no rule, so for another revision only `Quiet` and step 5 have to be proved again.

## Search before the proof (scratch programs in `ownscratch/lane3/w7100`; no proof, not exhaustive)

* **Exact fractions**, level ends with all others lower, robots at rational places, many on lines through two others.  The
  arithmetic of the codes is replaced by a weaker condition in favour of staying.  247321 states with 4 to 9 robots: none in which
  all may stay and somebody is hidden or outside.  Controls: 15012 such states without `Wide5`, 16 without `Blocks5`, 55175
  without general position.
* **The whole rule with 1500 bits, not exact**: 109756 states of random runs, 2 to 10 robots: no deadlock.  Controls: 45 deadlocks
  in 104468 states for the second revision (the fault of #6979), 519 in 16059 for the fifth one without `Wide5`.  Without `Blocks5`
  this second search finds none in 52444 states, so only the exact one shows that fault.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveWaiting

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (flip_fst flip_snd Diam unitOf)
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.RevisedFour (Hold4 Holds rule4 revisedFour revStep4)
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Base Loo ApV Facts seg_in on_ends between_mid next_behind
  turn_between base_mirror loo_mirror between_flip disc_flip unit_mirror apV_mirror loose_facts mid_sees sees_end_of_hider
  waiting_revStep3)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.FourRise (Rest4 rest4_iff Still4 still4_done apart_sees)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts (Outer Over Broad exists_outer round5 Climbs span_pos)
open MobilityMatters.Survey.Separation.Opaque.FiveFresh (mid5_sees dest5_eq)

noncomputable section

open Classical

/-! ## Who sees whom, without a rule -/

section Sight

variable {n : ℕ} {p : Config n} {a b : Fin n}

/-- `u` is a highest loose robot. -/
def TopLoose (p : Config n) (a b u : Fin n) : Prop := Loo p a b u ∧ ∀ v, Loo p a b v → p v 1 ≤ p u 1

/-- **What the argument needs of a state in which nobody moves**, for any rule: a highest loose robot sees both ends; a loose
robot that sees both ends has `Facts`; a robot of the semicircle at a rational angle that sees both ends and a loose robot
sees robots in general position. -/
structure Quiet (p : Config n) (a b : Fin n) : Prop where
  ends : ∀ u, TopLoose p a b u → SeesOpaque p u a ∧ SeesOpaque p u b
  loose : ∀ u, Loo p a b u → SeesOpaque p u a → SeesOpaque p u b → Facts p a b u
  circ : ∀ c u, c ≠ a → c ≠ b → OnCirc (p a) (p b) (p c) → SeesOpaque p c a → SeesOpaque p c b → Loo p a b u →
    SeesOpaque p c u → (∃ r : ℚ, (Program.unit (p a) (p b) (p c)).2 = -Real.sin (r * Real.pi)) → ApV p a b c

variable (hp : Function.Injective p) (B : Base p a b) (Q : Quiet p a b)
include hp B Q

/-- **A highest loose robot sees everybody**, for any rule: the argument of `ThreeWaiting.still_sees_all`. -/
theorem quiet_sees_all {u : Fin n} (hT : TopLoose p a b u) (j : Fin n) : SeesOpaque p u j := by
  obtain ⟨sa, sb⟩ := Q.ends u hT
  obtain ⟨hu, hmax⟩ := hT
  obtain ⟨F1, F2, F3, F4⟩ := Q.loose u hu sa sb
  by_contra hcon
  -- among the robots next to `u` that hide somebody take a highest one
  obtain ⟨l, l1, l2, l3, l4⟩ := StageInside.nearest hp hcon
  obtain ⟨c, hc, htop⟩ := Finset.exists_max_image
    (Finset.univ.filter fun c => c ≠ u ∧ SeesOpaque p u c ∧ ∃ d, d ≠ u ∧ d ≠ c ∧ SeesOpaque p c d ∧ StageInside.Between p u c d)
    (fun c => p c 1) ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, l1, l4, next_behind hp l1 l2 l3⟩⟩
  obtain ⟨-, cu, sc, d, du, dc, sd, hd⟩ := Finset.mem_filter.1 hc
  obtain ⟨ca, cb⟩ := between_mid B cu.symm dc hd
  obtain ⟨hc1, hcD⟩ := F1 c cu sc ca cb
  have lev : ∀ e, (e = a ∨ e = b) → p e 1 = p a 1 ∧ OnCirc (p a) (p b) (p e) := by
    rintro e (rfl | rfl)
    · exact ⟨rfl, (on_ends B).1⟩
    · exact ⟨B.level.symm, (on_ends B).2⟩
  have see : ∀ e, (e = a ∨ e = b) → SeesOpaque p c e := fun e he => by
    by_contra h
    have hce : c ≠ e := by rcases he with rfl | rfl <;> assumption
    have se : SeesOpaque p u e := by rcases he with rfl | rfl <;> assumption
    obtain ⟨w, w1, w2, w3, -⟩ := StageInside.nearest hp h
    obtain ⟨wa, wb⟩ := between_mid B w1.symm w2.symm w3
    have hT := (turn_between w3).2.1
    obtain ⟨t, t0, t1, e0, e1⟩ := w3
    have hwC := (seg_in hcD (le_of_eq (lev e he).2) (hp.ne hce) t0 t1 e0 e1).2
    rw [(lev e he).1] at e1
    have h1 : p c 1 < p w 1 := by nlinarith [mul_pos t0 (sub_pos.2 hc1)]
    have h2 : p w 1 < p a 1 := by nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 hc1)]
    by_cases hs : w = u ∨ SeesOpaque p u w
    · exact F3 w c e hs (Or.inr sc) (Or.inr se) hwC w1.symm w2.symm hce hT
    · obtain ⟨hwu, hs⟩ := not_or.1 hs
      obtain ⟨x, x1, x2, x3, x4⟩ := StageInside.nearest hp hs
      have h3 := htop x (Finset.mem_filter.2 ⟨Finset.mem_univ _, x1, x4, next_behind hp x1 x2 x3⟩)
      have h4 := hmax w ⟨wa, wb, h2, hwC⟩
      obtain ⟨r, r0, r1, -, f1⟩ := x3
      have h5 : p w 1 ≤ p x 1 := by rw [f1]; nlinarith [mul_nonneg (sub_nonneg.2 r1.le) (sub_nonneg.2 h4)]
      linarith
  have hsa := see a (Or.inl rfl)
  have hsb := see b (Or.inr rfl)
  have hAp : ApV p a b c := by
    by_cases hC : OnCirc (p a) (p b) (p c)
    · exact Q.circ c u ca cb hC hsa hsb hu (StageInside.sees_symm sc) (F4 c cu sc ca cb hC)
    · exact (Q.loose c ⟨ca, cb, hc1, hC⟩ hsa hsb).2.2.1
  exact hAp u c d (Or.inr (StageInside.sees_symm sc)) (Or.inl rfl) (Or.inr sd) hu.2.2.2 cu du dc.symm (turn_between hd).1

/-- **If moreover nobody else is as high as the ends**, these are the ends of a diameter with all others in the disc below it,
and everybody sees everybody.  For any rule. -/
theorem quiet_all (low : ∀ j, j ≠ a → j ≠ b → p j 1 < p a 1) : Diam p a b ∧ ∀ i j, i ≠ j → SeesOpaque p i j := by
  by_cases hL : ∃ u, Loo p a b u
  · obtain ⟨x, hx⟩ := hL
    obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun u => Loo p a b u) (fun u => p u 1)
      ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
    have hT : TopLoose p a b u := ⟨(Finset.mem_filter.1 hu).2, fun v hv =>
      hmax v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)⟩
    have hu := hT.1
    have hs : ∀ j, SeesOpaque p u j := quiet_sees_all hp B Q hT
    obtain ⟨F1, F2, F3, -⟩ := Q.loose u hu (hs a) (hs b)
    have hv : ∀ j, j = u ∨ SeesOpaque p u j := fun j => Or.inr (hs j)
    refine ⟨⟨B.level, B.lt, fun j ja jb => ?_⟩, fun i j hij => ?_⟩
    · by_cases e : j = u
      · rw [e]; exact ⟨hu.2.2.1, F2⟩
      · exact F1 j e (hs j) ja jb
    · by_contra h
      obtain ⟨l, l1, l2, l3, -⟩ := StageInside.nearest hp h
      obtain ⟨t1, t2, t3⟩ := turn_between l3
      by_cases ci : OnCirc (p a) (p b) (p i)
      swap
      · exact F3 i l j (hv _) (hv _) (hv _) ci l1 hij.symm l2 t1
      by_cases cj : OnCirc (p a) (p b) (p j)
      swap
      · exact F3 j i l (hv _) (hv _) (hv _) cj hij l2 l1.symm t3
      by_cases cl : OnCirc (p a) (p b) (p l)
      swap
      · exact F3 l i j (hv _) (hv _) (hv _) cl l1.symm l2.symm hij t2
      obtain ⟨t, t0, t1, e0, e1⟩ := l3
      exact (seg_in (le_of_eq ci) (le_of_eq cj) (hp.ne hij) t0 t1 e0 e1).2 cl
  · have hbl : ∀ j, j ≠ a → j ≠ b → OnCirc (p a) (p b) (p j) := fun j ja jb =>
      by_contra fun hC => hL ⟨j, ja, jb, low j ja jb, hC⟩
    have H : Diam p a b := ⟨B.level, B.lt, fun j ja jb => ⟨low j ja jb, le_of_eq (hbl j ja jb)⟩⟩
    have hC : ∀ j, OnC (unitOf p a b j) := fun j => (unit_onC H.left).2 (by
      by_cases ja : j = a
      · rw [ja]; exact (on_ends B).1
      by_cases jb : j = b
      · rw [jb]; exact (on_ends B).2
      exact hbl j ja jb)
    exact ⟨H, fun i j hij => Circle.sees ⟨a, b, H, hC⟩ hp hij⟩

end Sight

/-! ## Who moves under `rule5By`, in one frame -/

section Frame

variable {n m : ℕ} {q : Config n} {col : Fin n → Fin m} {a b i : Fin n} {χ : Choice}

/-- **A robot on the top row next to an end in sight** leaves the row. -/
theorem row_moves (hχ : Chooser χ) (hq : Function.Injective q) (hl : ∃ l, q l 0 < q i 0) (hr : ∃ r, q i 0 < q r 0)
    {e : Fin n} (hei : e ≠ i) (he : SeesOpaque q i e) (h1 : q i 1 = q e 1) (htop : ∀ j, q j 1 ≤ q i 1)
    (hext : (∀ r, r ≠ e → q e 0 < q r 0) ∨ ∀ r, r ≠ e → q r 0 < q e 0) :
    rule5By χ (q i) (globalView col q i) ≠ q i := by
  have hz := own_not (col := col) (i := i) hq
  have heS : q e ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨e, hei, he, rfl⟩
  obtain ⟨l, hl⟩ := hl
  obtain ⟨r, hr⟩ := hr
  obtain ⟨y, hy, t, t0, -, h2, -⟩ := ray_vis (col := col) hq (show l ≠ i from fun e => by rw [e] at hl; exact lt_irrefl _ hl)
  obtain ⟨x, hx, u, u0, -, h3, -⟩ := ray_vis (col := col) hq (show r ≠ i from fun e => by rw [e] at hr; exact lt_irrefl _ hr)
  have h4 : y 0 < q i 0 := by nlinarith [mul_pos t0 (sub_pos.2 hl)]
  have h5 : q i 0 < x 0 := by nlinarith [mul_pos u0 (sub_pos.2 hr)]
  have hT : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨
      RightTerm (q i) ((globalView col q i).image Prod.fst)) := by
    rintro (h | h)
    · rcases h y hy with h | h
      · exact lt_asymm h h4
      · exact h4.ne h.1
    · rcases h x hx with h | h
      · exact lt_asymm h h5
      · exact h5.ne' h.1
  have hE : leftEnd ((globalView col q i).image Prod.fst) = q e ∨ rightEnd ((globalView col q i).image Prod.fst) = q e := by
    rcases hext with h | h
    · left
      refine InnerPoint.leftEnd_eq heS fun x hx hne => ?_
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hx
      exact h j fun e => hne (by rw [e])
    · right
      refine InnerPoint.rightEnd_eq heS fun x hx hne => ?_
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hx
      exact h j fun e => hne (by rw [e])
  have hs : ∀ a b, sinkBy χ a b (q i) ((globalView col q i).image Prod.fst) ≠ q i := fun a b h =>
    (sink_low (a := a) (b := b) hχ ⟨y, hy, h4.ne⟩ hz).1.ne (congrArg (fun x : P => x 1) h)
  unfold rule5By midRule5By
  rw [ite_eq_right hT]
  by_cases c : leftEnd ((globalView col q i).image Prod.fst) 1 = rightEnd ((globalView col q i).image Prod.fst) 1 ∧
      leftEnd ((globalView col q i).image Prod.fst) 0 < rightEnd ((globalView col q i).image Prod.fst) 0
  · rw [ite_eq_right (not_not.2 c), ite_eq_left]
    · exact hs _ _
    · rcases hE with hE | hE
      · rw [hE]; exact h1
      · rw [c.1, hE]; exact h1
  · rw [ite_eq_left c, ite_eq_left]
    · exact hs _ _
    · refine ⟨?_, fun x hx => ?_⟩
      · rcases hE with hE | hE
        · exact Or.inl (by rw [hE]; exact h1)
        · exact Or.inr (by rw [hE]; exact h1)
      · obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hx; exact htop j

variable (B : Base q a b) (hq : Function.Injective q) (low : ∀ j, j ≠ a → j ≠ b → q j 1 < q a 1)
include B hq low

/-- **An end that stays sees no robot outside the disc**, if it sees the other end.  `e` is the end. -/
theorem end_narrow {e : Fin n} (he : e = a ∨ e = b) (sab : SeesOpaque q a b)
    (h : rule5By χ (q e) (globalView col q e) = q e) {u : Fin n} (ua : u ≠ a) (ub : u ≠ b) (su : SeesOpaque q e u) :
    InDisc (q a) (q b) (q u) := by
  have hle : ∀ j, q j 1 ≤ q a 1 := fun j => by
    by_cases ja : j = a
    · rw [ja]
    by_cases jb : j = b
    · rw [jb, B.level]
    exact (low j ja jb).le
  have hown := own_not (col := col) (i := e) hq
  have hue : u ≠ e := by rcases he with rfl | rfl <;> assumption
  have huS : q u ∈ (globalView col q e).image Prod.fst := mem_vis.2 ⟨u, hue, su, rfl⟩
  have hsp := span_pos hown ⟨_, huS⟩
  have hz := Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)
  by_contra hD
  have hW : Wide5 (q a) (q b) ((globalView col q e).image Prod.fst) := ⟨B.level, _, huS, low u ua ub, hD⟩
  rcases he with rfl | rfl
  · have hbS : q b ∈ (globalView col q e).image Prod.fst := mem_vis.2 ⟨b, B.ne.symm, sab, rfl⟩
    have hL : LeftTerm (q e) ((globalView col q e).image Prod.fst) := by
      intro y hy; obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy; exact Or.inl (B.left j hj)
    have hc : (∀ y ∈ (globalView col q e).image Prod.fst, y 0 ≠ q e 0) ∧
        ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1 := by
      constructor <;> intro y hy <;> obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
      · exact (B.left j hj).ne'
      · exact hle j
    have hE : rightEnd ((globalView col q e).image Prod.fst) = q b := InnerPoint.rightEnd_eq hbS fun y hy hne => by
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy; exact B.right j fun e => hne (by rw [e])
    unfold rule5By endRule5 at h
    rw [ite_eq_left (Or.inl hL), ite_eq_left hc, ite_eq_left hL, hE, ite_eq_left hW] at h
    have h0 : farL (insert (q e) ((globalView col q e).image Prod.fst)) 0 < q e 0 := by
      have := Distinct.lowOf_le hz fun y : P => y 0
      show lowOf _ _ - _ * _ < _
      simp only at this; linarith
    exact h0.ne (congrArg (fun x : P => x 0) h)
  · have haS : q a ∈ (globalView col q e).image Prod.fst := mem_vis.2 ⟨a, B.ne, StageInside.sees_symm sab, rfl⟩
    have hR : RightTerm (q e) ((globalView col q e).image Prod.fst) := by
      intro y hy; obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy; exact Or.inl (B.right j hj)
    have hL : ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst) := fun h => by
      have := B.lt
      rcases h _ haS with h | h
      · linarith
      · linarith [h.1]
    have hc : (∀ y ∈ (globalView col q e).image Prod.fst, y 0 ≠ q e 0) ∧
        ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1 := by
      constructor <;> intro y hy <;> obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
      · exact (B.right j hj).ne
      · rw [← B.level]; exact hle j
    have hE : leftEnd ((globalView col q e).image Prod.fst) = q a := InnerPoint.leftEnd_eq haS fun y hy hne => by
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy; exact B.left j fun e => hne (by rw [e])
    unfold rule5By endRule5 at h
    rw [ite_eq_left (Or.inr hR), ite_eq_left hc, ite_eq_right hL, hE, ite_eq_left hW] at h
    have h0 : q e 0 < farR (insert (q e) ((globalView col q e).image Prod.fst)) 0 := by
      have := Distinct.le_highOf hz fun y : P => y 0
      show _ < highOf _ _ + _ * _
      simp only at this; linarith
    exact h0.ne' (congrArg (fun x : P => x 0) h)

omit hq in
/-- Below level ends that are in sight, with nobody else as high as they are, the rule is `circleRule5By` or `looseRule5By`. -/
theorem below_rule (ha : i ≠ a) (hb : i ≠ b) (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) :
    rule5By χ (q i) (globalView col q i) = if OnCirc (q a) (q b) (q i)
      then circleRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst)
      else looseRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) := by
  have hlt := low i ha hb
  rw [(mid5_sees (col := col) (χ := χ) B ha hb sa sb).1]
  unfold midRule5By
  rw [ite_eq_right (not_not.2 ⟨B.level, B.lt⟩), ite_eq_right hlt.ne, ite_eq_right]
  rintro (h | ⟨x, hx, h2, h3, h4⟩)
  · linarith
  · obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hx
    exact not_lt.2 h4 (low j (fun e => h2 (by rw [e])) fun e => h3 (by rw [e]))

/-- **The robot that hides an outside robot from an end** shifts along the semicircle. -/
theorem hider5_moves (hχ : Chooser χ) {c u e : Fin n} (ca : c ≠ a) (cb : c ≠ b) (sa : SeesOpaque q c a)
    (sb : SeesOpaque q c b) (su : SeesOpaque q c u) (hC : OnCirc (q a) (q b) (q c)) (hu : Loo q a b u)
    (he : e = a ∨ e = b) (hbt : StageInside.Between q u c e) : rule5By χ (q c) (globalView col q c) ≠ q c := by
  have hz := own_not (col := col) (i := c) hq
  have hA : q a ∈ (globalView col q c).image Prod.fst := mem_vis.2 ⟨a, ca.symm, sa, rfl⟩
  have huc : u ≠ c := fun e => hu.2.2.2 (e ▸ hC)
  have he1 : q e 1 = q a 1 := by rcases he with rfl | rfl; exacts [rfl, B.level.symm]
  have heC : OnCirc (q a) (q b) (q e) := by rcases he with rfl | rfl; exacts [(on_ends B).1, (on_ends B).2]
  have hue : u ≠ e := by rcases he with rfl | rfl; exacts [hu.1, hu.2.1]
  obtain ⟨t, t0, t1, e0, e1⟩ := hbt
  have hu1 := hu.2.2.1
  rw [he1] at e1
  have h1 : q u 1 < q c 1 := by nlinarith [mul_pos t0 (sub_pos.2 hu1)]
  have hnD : ¬ InDisc (q a) (q b) (q u) := fun h =>
    (seg_in h (le_of_eq heC) (hq.ne hue) t0 t1 e0 (by rw [he1]; exact e1)).2 hC
  have hL : Loose (q a) (q b) ((globalView col q c).image Prod.fst) (q u) :=
    ⟨mem_vis.2 ⟨u, huc, su, rfl⟩, hq.ne hu.1, hq.ne hu.2.1, hu1, hu.2.2.2⟩
  rw [below_rule B low ca cb sa sb, ite_eq_left hC]
  unfold circleRule5By
  rw [ite_eq_right, ite_eq_left]
  · intro h
    exact absurd (congrArg (fun x : P => x 1) h) (slide5_up hχ B.lt hA hz hC (low c ca cb)).ne'
  · refine ⟨q u, hL, hnD, h1, q e, ?_, ?_, ?_, ?_⟩
    · rcases he with rfl | rfl <;> simp
    · unfold turn; rw [he1, e0, e1]; ring
    · rcases le_total (q e 0) (q u 0) with h | h
      · rw [min_eq_left h]; nlinarith [mul_nonneg (sub_nonneg.2 t1.le) (sub_nonneg.2 h)]
      · rw [min_eq_right h]; nlinarith [mul_nonneg t0.le (sub_nonneg.2 h)]
    · rcases le_total (q e 0) (q u 0) with h | h
      · rw [max_eq_right h]; nlinarith [mul_nonneg t0.le (sub_nonneg.2 h)]
      · rw [max_eq_left h]; nlinarith [mul_nonneg (sub_nonneg.2 t1.le) (sub_nonneg.2 h)]
  · rintro (h | h)
    · exact h _ hL
    · exact hnD (h.1.2 _ hL)

/-- **A robot inside the disc that sees both ends stays only in a legal and clean view.** -/
theorem loose5_iff (hχ : Chooser χ) (hu : Loo q a b i) (sa : SeesOpaque q i a) (sb : SeesOpaque q i b)
    (hD : InDisc (q a) (q b) (q i)) : rule5By χ (q i) (globalView col q i) = q i ↔
      Clean (q a) (q b) ((globalView col q i).image Prod.fst) ∧
        1 < (viewAt (q a) (q b) (q i) (globalView col q i)).k ∧ LegalAt (q a) (q b) (q i) (globalView col q i) := by
  have hz := own_not (col := col) (i := i) hq
  have hc : ∃ x ∈ (globalView col q i).image Prod.fst, x 0 ≠ q i 0 :=
    ⟨_, mem_vis.2 ⟨a, hu.1.symm, sa, rfl⟩, (B.left i hu.1).ne⟩
  rw [below_rule B low hu.1 hu.2.1 sa sb, ite_eq_right hu.2.2.2]
  unfold looseRule5By
  rw [ite_eq_right (not_not.2 hD)]
  constructor
  · intro h
    by_contra hN
    rw [ite_eq_right hN] at h
    split_ifs at h
    · exact (sink_low (a := q a) (b := q b) hχ hc hz).1.ne (congrArg (fun x : P => x 1) h)
    · exact (down_low hχ hc B.lt hD hu.2.2.2 hu.2.2.1).2.ne (congrArg (fun x : P => x 1) h)
  · exact fun h => ite_eq_left h

omit low in
/-- The same for the third revision. -/
theorem loose3_iff (hu : Loo q a b i) (sa : SeesOpaque q i a) (sb : SeesOpaque q i b)
    (hD : InDisc (q a) (q b) (q i)) : rule3 (q i) (globalView col q i) = q i ↔
      Clean (q a) (q b) ((globalView col q i).image Prod.fst) ∧
        1 < (viewAt (q a) (q b) (q i) (globalView col q i)).k ∧ LegalAt (q a) (q b) (q i) (globalView col q i) := by
  have hlt := hu.2.2.1
  rw [mid_sees B hq hu.1 hu.2.1 sa sb]
  constructor
  · intro h
    by_contra hN
    have h1 := loose_moves (globalView col q i) ⟨_, mem_vis.2 ⟨a, hu.1.symm, sa, rfl⟩⟩
      (own_not (col := col) (i := i) hq) B.level B.lt hlt hu.2.2.2 fun h => hN ⟨h.1, h.2.2⟩
    rw [h] at h1
    exact lt_irrefl _ h1
  · intro h
    unfold midRule3 looseRule3
    rw [ite_eq_right (not_not.2 ⟨B.level, B.lt⟩), ite_eq_right hlt.ne, ite_eq_right (not_lt.2 hlt.le),
      ite_eq_right hu.2.2.2, ite_eq_left ⟨h.1, hD, h.2⟩]

/-- **A robot of the semicircle at a rational angle that sees both ends and a loose robot stays only if it sees robots in
general position**: by a legal view or by `Hold4`. -/
theorem circ5_apart (hχ : Chooser χ) {u : Fin n} (ha : i ≠ a) (hb : i ≠ b) (hC : OnCirc (q a) (q b) (q i))
    (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) (hu : Loo q a b u) (su : SeesOpaque q i u)
    (hr : ∃ r : ℚ, (Program.unit (q a) (q b) (q i)).2 = -Real.sin (r * Real.pi))
    (h : rule5By χ (q i) (globalView col q i) = q i) : ApV q a b i := by
  refine apart_sees (col := col) B hq ?_
  have hui : u ≠ i := fun e => hu.2.2.2 (e ▸ hC)
  have hS : slide5By χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst) ≠ q i := fun h =>
    absurd (congrArg (fun x : P => x 1) h) (slide5_up hχ B.lt (mem_vis.2 ⟨a, ha.symm, sa, rfl⟩)
      (own_not (col := col) (i := i) hq) hC (low i ha hb)).ne'
  rw [below_rule B low ha hb sa sb, ite_eq_left hC] at h
  unfold circleRule5By at h
  by_cases c1 : (∀ x, ¬ Loose (q a) (q b) ((globalView col q i).image Prod.fst) x) ∨
      (Clean (q a) (q b) ((globalView col q i).image Prod.fst) ∧ LegalAt (q a) (q b) (q i) (globalView col q i))
  · rcases c1 with c1 | c1
    · exact absurd ⟨mem_vis.2 ⟨u, hui, su, rfl⟩, hq.ne hu.1, hq.ne hu.2.1, hu.2.2.1, hu.2.2.2⟩ (c1 (q u))
    · exact c1.2.2.2.1
  rw [ite_eq_right c1] at h
  by_cases c2 : Blocks5 (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
  · rw [ite_eq_left c2] at h; exact absurd h hS
  rw [ite_eq_right c2] at h
  by_cases c3 : Hold4 (chart (viewAt (q a) (q b) (q i) (globalView col q i)))
      (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i)))
  · exact c3.2.1
  rw [ite_eq_right c3, ite_eq_left (show RatAngle (viewAt (q a) (q b) (q i) (globalView col q i)) from hr)] at h
  exact absurd h hS

/-- **With everybody in sight and in the disc below the ends, a robot stays under `rule5By` if and only if it stays under
`rule4`.** -/
theorem rest_iff_rest4 (hχ : Chooser χ) (disc : ∀ j, j ≠ a → j ≠ b → InDisc (q a) (q b) (q j))
    (hsee : ∀ i j, i ≠ j → SeesOpaque q i j) (i : Fin n) :
    rule5By χ (q i) (globalView col q i) = q i ↔ rule4 (q i) (globalView col q i) = q i := by
  have hv : globalView col q i = InnerPoint.allOthers q col i := by
    have := ThreeWaiting.view_all (col := col) hsee (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) i
    simpa only [Distinct.flip_id] using this
  have H : Diam q a b := ⟨B.level, B.lt, fun j ja jb => ⟨low j ja jb, disc j ja jb⟩⟩
  by_cases hab : i = a ∨ i = b
  · have h1 := RevisedFour.end_not_holds (col := col) H hab
    unfold rule4
    rw [hv, ite_eq_right h1, rule5_same χ H i fun ha hb => (hab.elim ha hb).elim]
  obtain ⟨ha, hb⟩ := not_or.1 hab
  have sa := hsee i a ha
  have sb := hsee i b hb
  obtain ⟨-, ea, eb⟩ := mid5_sees (col := col) (χ := χ) B ha hb sa sb
  have hlt := low i ha hb
  by_cases hC : OnCirc (q a) (q b) (q i)
  swap
  · -- inside
    have hu : Loo q a b i := ⟨ha, hb, hlt, hC⟩
    have h1 : ¬ Holds (q i) (globalView col q i) := fun h => hC (by have := h.2.2.2.1; rwa [ea, eb] at this)
    unfold rule4
    rw [ite_eq_right h1, loose5_iff B hq low hχ hu sa sb (disc i ha hb), loose3_iff B hq hu sa sb (disc i ha hb)]
  -- on the semicircle
  have hA : q a ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨a, Ne.symm ha, sa, rfl⟩
  have hB : q b ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨b, Ne.symm hb, sb, rfl⟩
  have hz := own_not (col := col) (i := i) hq
  have hT : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨
      RightTerm (q i) ((globalView col q i).image Prod.fst)) := by
    have h1 := B.left i ha
    have h2 := B.right i hb
    rintro (h | h)
    · rcases h _ hA with h | h
      · linarith
      · linarith [h.1]
    · rcases h _ hB with h | h
      · linarith
      · linarith [h.1]
  have hin : ∀ x, Loose (q a) (q b) ((globalView col q i).image Prod.fst) x → InDisc (q a) (q b) x := by
    rintro x ⟨hx, h2, h3, -⟩
    obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hx
    exact disc j (fun e => h2 (by rw [e])) fun e => h3 (by rw [e])
  have hab' : ∀ x, ¬ Above (q a) (q b) ((globalView col q i).image Prod.fst) x := by
    rintro x ⟨hx, h2, h3, h4⟩
    obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hx
    exact not_lt.2 h4 (low j (fun e => h2 (by rw [e])) fun e => h3 (by rw [e]))
  have b5 : ¬ Blocks5 (q a) (q b) (q i) ((globalView col q i).image Prod.fst) := fun ⟨u, h1, h2, _⟩ => h2 (hin u h1)
  have b3 : ¬ Blocks (q a) (q b) (q i) ((globalView col q i).image Prod.fst) := fun ⟨u, h1, h2, _⟩ => h2 (hin u h1)
  have hh : Holds (q i) (globalView col q i) ↔ Hold4 (chart (viewAt (q a) (q b) (q i) (globalView col q i)))
      (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) := by
    unfold Holds
    rw [ea, eb]
    exact ⟨fun h => h.2.2.2.2.2, fun h => ⟨hT, ⟨B.level, B.lt⟩, hlt, hC, b3, h⟩⟩
  have s5 : slide5By χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst) ≠ q i := fun h =>
    absurd (congrArg (fun x : P => x 1) h) (slide5_up hχ B.lt hA hz hC hlt).ne'
  have s3 : slide (q a) (q b) (q i) ((globalView col q i).image Prod.fst) ≠ q i := fun h =>
    absurd (congrArg (fun x : P => x 1) h) (slide_up B.lt hA hB hz hC hlt).1.ne'
  have r3 : rule3 (q i) (globalView col q i) = circleRule3 (q a) (q b) (q i) (globalView col q i)
      ((globalView col q i).image Prod.fst) := by
    rw [mid_sees B hq ha hb sa sb]
    unfold midRule3
    rw [ite_eq_right (not_not.2 ⟨B.level, B.lt⟩), ite_eq_right hlt.ne, ite_eq_right (not_lt.2 hlt.le), ite_eq_left hC]
  unfold rule4
  rw [below_rule B low ha hb sa sb, ite_eq_left hC, r3]
  unfold circleRule5By circleRule3
  by_cases c1 : (∀ x, ¬ Loose (q a) (q b) ((globalView col q i).image Prod.fst) x) ∨
      (Clean (q a) (q b) ((globalView col q i).image Prod.fst) ∧ LegalAt (q a) (q b) (q i) (globalView col q i))
  · have h1 : ¬ Holds (q i) (globalView col q i) := fun h => by
      rcases c1 with c1 | c1
      · obtain ⟨x, hx, hxC⟩ := h.inside
        rw [ea, eb] at hxC
        have h2 : x ≠ q a := fun e => hxC (by rw [e]; exact (on_ends B).1)
        have h3 : x ≠ q b := fun e => hxC (by rw [e]; exact (on_ends B).2)
        exact c1 x ⟨hx, h2, h3, not_le.1 fun h => hab' x ⟨hx, h2, h3, h⟩, hxC⟩
      · exact (hh.1 h).not_legit c1.2
    rw [ite_eq_right h1, ite_eq_left c1, ite_eq_left ⟨hab', c1⟩]
  have c1' : ¬ ((∀ x, ¬ Above (q a) (q b) ((globalView col q i).image Prod.fst) x) ∧
      ((∀ x, ¬ Loose (q a) (q b) ((globalView col q i).image Prod.fst) x) ∨
        (Clean (q a) (q b) ((globalView col q i).image Prod.fst) ∧ LegalAt (q a) (q b) (q i) (globalView col q i)))) :=
    fun h => c1 h.2
  rw [ite_eq_right c1, ite_eq_right b5, ite_eq_right c1']
  by_cases c2 : Holds (q i) (globalView col q i)
  · rw [ite_eq_left c2, ite_eq_left (hh.1 c2)]
  rw [ite_eq_right c2, ite_eq_right fun h => c2 (hh.2 h)]
  by_cases c3 : RatAngle (viewAt (q a) (q b) (q i) (globalView col q i))
  · rw [ite_eq_left c3, ite_eq_left (Or.inr c3)]
    exact ⟨fun h => absurd h s5, fun h => absurd h s3⟩
  · rw [ite_eq_right c3, ite_eq_right (not_or.2 ⟨b3, c3⟩)]

end Frame

/-! ## Everybody stays under `rule5By` -/

section Still

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {a b i : Fin n} {χ : Choice}

/-- Robot `i` keeps its place under `rule5By χ` if its frame has the sign `s`. -/
def Rest5 (χ : Choice) (col : Fin n → Fin m) (p : Config n) (s : ℝ) (i : Fin n) : Prop :=
  rule5By χ (Program.flip s (p i)) (globalView col (fun j => Program.flip s (p j)) i) = Program.flip s (p i)

theorem rest5_iff {s : ℝ} (hs : s = 1 ∨ s = -1) : destOf (revisedFive χ) col s p i = p i ↔ Rest5 χ col p s i := by
  rw [dest5_eq hs]
  constructor
  · intro h; have := congrArg (Program.flip s) h; rwa [Program.flip_flip hs] at this
  · intro h; unfold Rest5 at h; rw [h, Program.flip_flip hs]

/-- **Every robot keeps its place under `rule5By χ` in some frame of its own.** -/
def Still5 (χ : Choice) (col : Fin n → Fin m) (p : Config n) : Prop := ∀ i, ∃ s, (s = 1 ∨ s = -1) ∧ Rest5 χ col p s i

variable (hχ : Chooser χ) (hp : Function.Injective p) (A : Still5 χ col p)
include hχ hp A

/-- **Nobody is higher than an end.** -/
theorem still5_top (h2 : ∃ i j : Fin n, i ≠ j) :
    Broad p ∧ ∀ o e, (o = 1 ∨ o = -1) → Outer o p e → ∀ j, p j 1 ≤ p e 1 := by
  have key : ∀ e, ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ step5 χ n m col {e} s p e = p e := fun e => by
    obtain ⟨s, hs, h⟩ := A e
    refine ⟨fun _ => s, fun _ => hs, ?_⟩
    exact (ite_eq_left (Set.mem_singleton e)).trans ((rest5_iff hs).2 h)
  obtain ⟨x, y, hxy⟩ := h2
  have hb : Broad p := by
    by_contra hb
    obtain ⟨e, he⟩ := exists_outer hp x (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)
    obtain ⟨j, hj⟩ : ∃ j, j ≠ e := by
      by_cases h : x = e
      · exact ⟨y, fun h' => hxy (h.trans h'.symm)⟩
      · exact ⟨x, h⟩
    obtain ⟨s, hs, h⟩ := key e
    refine ((round5 (col := col) hχ hp (σ := {e}) hs).thin hb).2 e he (Set.mem_singleton e) ⟨j, ?_⟩ (by rw [h])
    exact ((he j hj).resolve_left fun h => hb ⟨j, e, by linarith⟩).2
  refine ⟨hb, fun o e ho he j => not_lt.1 fun hj => ?_⟩
  obtain ⟨s, hs, h⟩ := key e
  have := ((round5 (col := col) hχ hp (σ := {e}) hs).climb o e ho hb he (Set.mem_singleton e) ⟨j, hj⟩).1
  rw [h] at this
  exact lt_irrefl _ this

/-- **The ends** are alone in their columns and on one level, and everybody else is lower. -/
theorem still5_base (h2 : ∃ i j : Fin n, i ≠ j) :
    ∃ a b, Base p a b ∧ ∀ j, j ≠ a → j ≠ b → p j 1 < p a 1 := by
  obtain ⟨hb, top⟩ := still5_top hχ hp A h2
  obtain ⟨x, -, -⟩ := id h2
  obtain ⟨a, ha⟩ := exists_outer hp x (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)
  obtain ⟨b, hb'⟩ := exists_outer hp x (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)
  have ta := top _ a (Or.inr rfl) ha
  have tb := top _ b (Or.inl rfl) hb'
  have hl : ∀ r, r ≠ a → p a 0 < p r 0 := fun r hr => by
    rcases ha r hr with h | h
    · linarith
    · exact absurd h.2 (not_lt.2 (ta r))
  have hr : ∀ r, r ≠ b → p r 0 < p b 0 := fun r hr => by
    rcases hb' r hr with h | h
    · linarith
    · exact absurd h.2 (not_lt.2 (tb r))
  have hlev : p a 1 = p b 1 := le_antisymm (tb a) (ta b)
  have hne : a ≠ b := fun e => by
    have := hb.ends_ne ha hb'
    rw [e] at this; exact lt_irrefl _ this
  have low : ∀ j, j ≠ a → j ≠ b → p j 1 < p a 1 := by
    intro j ja jb
    by_contra hcon
    -- the robot of the top row next to the left end
    obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => j ≠ a ∧ j ≠ b ∧ p j 1 = p a 1)
      (fun j => p j 0) ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ja, jb, le_antisymm (ta j) (not_lt.1 hcon)⟩⟩
    obtain ⟨-, ca, cb, h1⟩ := Finset.mem_filter.1 hc
    have hca := hl c ca
    have sc : SeesOpaque p c a := by
      by_contra h
      obtain ⟨l, l1, l2, ⟨t, t0, t1, e0, e1⟩, -⟩ := StageInside.nearest hp h
      have h3 : p l 0 < p c 0 := by nlinarith [mul_pos t0 (sub_pos.2 hca)]
      have h4 : l ≠ b := fun e => by rw [e] at h3; exact lt_asymm h3 (hr c cb)
      have h5 : p l 1 = p a 1 := by rw [e1, h1]; ring
      exact not_le.2 h3 (hmin l (Finset.mem_filter.2 ⟨Finset.mem_univ _, l2, h4, h5⟩))
    obtain ⟨s, rfl | rfl, h⟩ := A c <;> unfold Rest5 at h
    · simp only [Distinct.flip_id] at h
      exact row_moves hχ hp ⟨a, hca⟩ ⟨b, hr c cb⟩ ca.symm sc h1 (fun j => by rw [h1]; exact ta j) (Or.inl hl) h
    · refine row_moves (q := fun j => Program.flip (-1) (p j)) hχ ((Distinct.flip_injective neg_pm).comp hp) (e := a)
        ⟨b, ?_⟩ ⟨a, ?_⟩ ca.symm ((sees_flip neg_pm p c a).2 sc) ?_ (fun j => ?_) (Or.inr fun r hr => ?_) h
      · simp only [flip_fst]; linarith [hr c cb]
      · simp only [flip_fst]; linarith
      · simp only [flip_snd]; exact h1
      · simp only [flip_snd]; rw [h1]; exact ta j
      · simp only [flip_fst]; linarith [hl r hr]
  exact ⟨a, b, ⟨hlev, hl, hr, fun r h1 h2 => (low r h1 h2).ne, hne⟩, low⟩

/-- **A state in which everybody stays is `Quiet`.** -/
theorem still5_quiet (B : Base p a b) (low : ∀ j, j ≠ a → j ≠ b → p j 1 < p a 1) : Quiet p a b := by
  have hq := (Distinct.flip_injective neg_pm).comp hp
  have B' := base_mirror B
  have low' : ∀ j, j ≠ b → j ≠ a → Program.flip (-1) (p j) 1 < Program.flip (-1) (p b) 1 := fun j jb ja => by
    simp only [flip_snd, ← B.level]; exact low j ja jb
  have sv : ∀ {x y}, SeesOpaque p x y → SeesOpaque (fun j => Program.flip (-1) (p j)) x y := fun {x y} h =>
    (sees_flip neg_pm p x y).2 h
  -- the ends see each other
  have sab : SeesOpaque p a b := by
    by_contra h
    obtain ⟨l, l1, l2, l3, -⟩ := StageInside.nearest hp h
    obtain ⟨la, lb⟩ := between_mid B l1.symm l2.symm l3
    obtain ⟨t, -, -, -, e1⟩ := l3
    rw [← B.level] at e1
    linarith [low l la lb]
  have disc : ∀ u, u ≠ a → u ≠ b → SeesOpaque p a u → InDisc (p a) (p b) (p u) := fun u ua ub su => by
    obtain ⟨s, rfl | rfl, h⟩ := A a <;> unfold Rest5 at h
    · simp only [Distinct.flip_id] at h; exact end_narrow B hp low (Or.inl rfl) sab h ua ub su
    · exact (disc_flip B.level).1 (end_narrow B' hq low' (Or.inr rfl) (sv (StageInside.sees_symm sab)) h ub ua (sv su))
  refine ⟨fun u hT => ?_, fun u hu sa sb => ?_, fun c u ca cb hC sa sb hu su hr => ?_⟩
  · have key := fun e he => sees_end_of_hider hp B (fun c u e ca cb sa sb su hC hu _ he hbt => by
      obtain ⟨s, rfl | rfl, h⟩ := A c <;> unfold Rest5 at h
      · simp only [Distinct.flip_id] at h; exact hider5_moves B hp low hχ ca cb sa sb su hC hu he hbt h
      · exact hider5_moves B' hq low' hχ cb ca (sv sb) (sv sa) (sv su) ((circ_flip B.level.symm).2 hC)
          ((loo_mirror B u).2 hu) he.symm (between_flip hbt) h) (e := e) hT.1 hT.2 he
    exact ⟨key a (Or.inl rfl), key b (Or.inr rfl)⟩
  · have hm : 0 < m := (col u).pos
    have hD := disc u hu.1 hu.2.1 (StageInside.sees_symm sa)
    obtain ⟨s, rfl | rfl, h⟩ := A u <;> unfold Rest5 at h
    · simp only [Distinct.flip_id] at h
      exact loose_facts hm B hp hu sa sb ((loose3_iff B hp hu sa sb hD).2 ((loose5_iff B hp low hχ hu sa sb hD).1 h))
    · have hu' := (loo_mirror B u).2 hu
      have hD' := (disc_flip (y := p u) B.level).2 hD
      obtain ⟨h1, h2, h3, h4⟩ := loose_facts hm B' hq hu' (sv sb) (sv sa)
        ((loose3_iff B' hq hu' (sv sb) (sv sa) hD').2 ((loose5_iff B' hq low' hχ hu' (sv sb) (sv sa) hD').1 h))
      simp only [sees_flip neg_pm, disc_flip B.level, circ_flip B.level.symm, flip_snd, ← B.level, unit_mirror B]
        at h1 h2 h4
      exact ⟨fun j j1 j2 ja jb => h1 j j1 j2 jb ja, h2, apV_mirror B h3, fun j j1 j2 ja jb => h4 j j1 j2 jb ja⟩
  · obtain ⟨s, rfl | rfl, h⟩ := A c <;> unfold Rest5 at h
    · simp only [Distinct.flip_id] at h; exact circ5_apart B hp low hχ ca cb hC sa sb hu su hr h
    · exact apV_mirror B (circ5_apart B' hq low' hχ cb ca ((circ_flip B.level.symm).2 hC) (sv sb) (sv sa)
        ((loo_mirror B u).2 hu) (sv su) (by simp only [unit_mirror B]; exact hr) h)

/-- **If every robot keeps its place under `rule5By χ` in some frame, the state is final.** -/
theorem still5_done (htw : Twice col) (h2 : ∃ i j : Fin n, i ≠ j) : Done (step5 χ) n m col p := by
  obtain ⟨a, b, B, low⟩ := still5_base hχ hp A h2
  obtain ⟨H, hsee⟩ := quiet_all hp B (still5_quiet hχ hp A B low) low
  have disc : ∀ j, j ≠ a → j ≠ b → InDisc (p a) (p b) (p j) := fun j ja jb => (H.below j ja jb).2
  have same : ∀ s, (s = 1 ∨ s = -1) → ∀ i, Rest5 χ col p s i ↔ Rest4 col p s i := by
    rintro s (rfl | rfl) i
    · unfold Rest5 Rest4
      simp only [Distinct.flip_id]
      exact rest_iff_rest4 B hp low hχ disc hsee i
    · exact rest_iff_rest4 (q := fun j => Program.flip (-1) (p j)) (base_mirror B)
        ((Distinct.flip_injective neg_pm).comp hp)
        (fun j jb ja => by simp only [flip_snd, ← B.level]; exact low j ja jb) hχ
        (fun j jb ja => (disc_flip B.level).2 (disc j ja jb)) (fun i j hij => (sees_flip neg_pm p i j).2 (hsee i j hij)) i
  have A4 : Still4 col p := fun i => by
    obtain ⟨s, hs, h⟩ := A i
    exact ⟨s, hs, (same s hs i).1 h⟩
  obtain ⟨x, -, -⟩ := id h2
  have hD := still4_done (col x).pos hp htw h2 A4
  refine ⟨hD.1, fun σ s hs => funext fun i => ?_⟩
  show (if i ∈ σ then destOf (revisedFive χ) col (s i) p i else p i) = p i
  by_cases hi : i ∈ σ
  · rw [ite_eq_left hi]
    refine (rest5_iff (hs i)).2 ((same _ (hs i) i).2 ((rest4_iff (hs i)).1 ?_))
    have h : (if i ∈ σ then destOf revisedFour col (s i) p i else p i) = p i := congrFun (hD.2 σ s hs) i
    rwa [ite_eq_left hi] at h
  · exact ite_eq_right hi

end Still

/-- **No deadlock for one choice**: in every state that is not final some robot moves whenever it is active, whatever the
frames are. -/
theorem waiting_step5 {χ : Choice} (hχ : Chooser χ) : Waiting (step5 χ) := by
  intro n m col p htw hp hnd
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨i⟩ := hn
    obtain ⟨j, hj, -⟩ := htw i
    by_contra hcon
    refine hnd (still5_done hχ hp (fun i => ?_) htw ⟨j, i, hj⟩)
    push Not at hcon
    obtain ⟨σ, s, hs, hi, h⟩ := hcon i
    refine ⟨s i, hs i, (rest5_iff (hs i)).1 ?_⟩
    have h : (if i ∈ σ then destOf (revisedFive χ) col (s i) p i else p i) = p i := h
    rwa [ite_eq_left hi] at h
  · obtain ⟨i, -⟩ := waiting_revStep3 n m col p htw hp fun h =>
      hnd ⟨h.1, fun σ s _ => funext fun i => (hn ⟨i⟩).elim⟩
    exact (hn ⟨i⟩).elim

/-- **The fifth revision never waits for ever**: `RevisedFive.Waiting5`, for every choice. -/
theorem waiting5 : Waiting5 := fun _ hχ => waiting_step5 hχ

end

end MobilityMatters.Survey.Separation.Opaque.FiveWaiting
