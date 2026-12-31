module

public import MobilityMatters.Survey.Separation.Opaque.FourLevel

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fourth revision: a wait does not last

Hub task #7041, on **our** revised program (fourth revision, `Opaque/RevisedFour.lean`, #7012), never the algorithm as
printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434; the journal version was not read).  The task is
to prove or refute `∃ c, Lemma3R revStep4 c` (Lemmas 2 and 3 of the source, pp. 18-19).  **It is neither proved nor
refuted here.**  What is proved is the first step that the brief asks for: the new wait of the fourth revision (R21,
`Hold4`) ends within one epoch, and the program has no deadlock.  Added are facts on one round with somebody off the
semicircle, and a start with level ends from which an end leaves.

| source | Lean name | status |
|---|---|---|
| Lemmas 2 and 3, pp. 18-19, third form | `RevisedThree.Lemma3R` for `revStep4` | OPEN: neither proved nor refuted |
| no deadlock, for the fourth revision | `waiting_revStep4` | PROVED, no hypothesis besides those inside `Waiting`: every colour is on two robots, distinct robots, the state is not `Done` |
| the same: if every robot stays for one sign of its own, the state is final | `still4_done` | PROVED, hypotheses: the palette is not empty, distinct robots, every colour on two robots, at least two robots |
| if every robot stays, nobody holds | `still4_not_holds` | PROVED, hypotheses: the same |
| if somebody holds, some robot moves whenever it is active, and the state is not final | `held_other_moves`, `held_not_done` | PROVED, hypotheses: distinct robots, every colour on two robots, a sign `1` or `-1` |
| a wait ends within one epoch: some robot has moved | `wait_ends` | PROVED, hypotheses: a run of `revStep4`, a robot that holds at the start of the epoch |
| no epoch without a move before the end | `moves_until_done` | PROVED, hypotheses: a run of `revStep4`, the state at the start of the epoch is not `Done` |
| the step from one state to one epoch, for any rule | `changes_within_epoch` | PROVED, hypotheses: a run, a robot that moves whenever it is active |
| the ends, and who sees whom, if every robot stays | `still4_base`, `still4_above`, `still4_sees_end`, `still4_sees_all`, `still4_all` | PROVED, hypotheses: distinct robots, all stay; the later ones also name the ends, a highest loose robot, a palette that is not empty |
| only robots below the ends and outside the disc are hidden from a robot that sees everybody on the semicircle | `circle_sees`, `hidden_outside` | PROVED, no rule named, hypotheses: distinct robots, the ends as in `Base`, the robot is on the semicircle below them |
| a bound on the number of epochs, Lemmas 1, 3 and 5 | `Lemma1R`, `Lemma3R`, `Lemma5R` for `revStep4` | STATED ONLY; a move in every epoch gives no bound and no progress |
| one round of a robot of the semicircle that sees both ends, while somebody is above the ends or inside the disc: it stays, or shifts to a place that is not rational, or dives from a legal view; no long move | `short_round`, `slideBy_good`, `good_no_ratPt` | PROVED for every choice with the two known properties (`FourLevel.Chooser`), hypotheses: distinct robots, the ends as in `Base` |
| an end leaves level ends | `end_leaves_by` | PROVED for every choice, hypotheses: all others that it sees are on the semicircle, one of them on its heir place, two colours in sight |
| a start with 5 robots and level ends, after one round of which the ends are not level | `heir5_leaves`, `level_lost_revStep4` | PROVED for every choice, no hypothesis |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

No survey row is booked.  `wait_ends` says that the configuration changes, not that the robot that held is free: that
robot can hold again in the new configuration.

## The proof

Suppose that every robot keeps its place under `rule4` for one sign of its own (`Still4`).  Such a robot holds, or it keeps
its place under `rule3` (`rest4_cases`).  The argument of `Opaque/ThreeWaiting.lean` (#6996) is repeated, with one more
case each time.
1. A robot that holds is no terminal robot, is not on the level of an end in sight, and is below the ends that it sees.  So
   the ends are as in `ThreeWaiting.still_base`, and a lowest robot above them moves if nobody is loose.
2. A robot that holds blocks nobody, so a highest loose robot sees both ends.  And its view is in general position, so it
   cannot be the robot that hides somebody from a highest loose robot.  So everybody sees everybody.
3. Let `i` hold.  It sees a robot `j` at a wrong place off the semicircle and a marked robot `x`.  `x` is on a marked slot, so
   on no plain one, and does not hold.  So `x` keeps its place under `rule3`; it is at a rational place, so its view is legal.
   But `x` sees `j` too, and the colours have the same numbers in both views.  Contradiction.
4. So nobody holds, and `ThreeWaiting.still_done` applies.

The lemmas of step 1 and 2 cannot be taken from `ThreeWaiting`, since there they start from `Still`, that every robot keeps
its place under `rule3`; a robot that holds need not do so.

## What is open for `Lemma3R`

By the ruling of the coordinator (24 Dec 2026, notes of #7041) the bound is not pursued for the fourth revision, which will be
replaced.  The facts of this file are inputs for the next one.
* A potential for the climb and the landing, with a linear bound.
* From level ends an end can leave (`level_lost_revStep4`), with the flag `false`.  Then the level ends have to be built again,
  which is the subject of `Lemma1R`; and by #7040 (`Opaque/FourLevel.lean`) `Lemma1R` fails for some choice with the two known
  properties of `chooseTwo`.  So a proof of `Lemma3R` needs a part of `Lemma1R`.  Whether `Lemma3R` itself fails for some
  choice is not known: `level_lost_revStep4` is one round, not a run that never ends.
* The search of #7041 (scratch program, 1500 bits, no proof; not repeated for this file) found no counterexample in 8147
  starts.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FourRise

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (refl flip_fst flip_snd Diam unitOf)
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.RevisedFour
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Rest pl pl_world frame apart_iff bend_onC view_all
  world_k onC_frame w_others legit_good circ_all Ap end_rest level_mate Base Loo seg_in on_ends between_mid above_moves
  hider_moves loose_facts circ_view base_mirror between_flip loo_mirror unit_mirror disc_flip
  ApV Facts apV_mirror next_behind turn_between still_done waiting_revStep3)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser chooser_chooseTwo slideBy diveBy performBy
  endDestBy endRuleBy circleRuleBy midRuleBy rule4By stepBy stepBy_chooseTwo)

noncomputable section

/-! ## A robot that holds, in one frame -/

section Hold

open Classical

variable {n m : ℕ} {q : Config n} {col : Fin n → Fin m} {a b i : Fin n}

/-- A robot that keeps its place holds, or it keeps its place under the rule of the third revision. -/
theorem rest4_cases {z : P} {V : Finset (P × Fin m)} (h : rule4 z V = z) : Holds z V ∨ rule3 z V = z := by
  unfold rule4 at h
  by_cases c : Holds z V
  · exact Or.inl c
  · rw [ite_eq_right c] at h; exact Or.inr h

/-- A terminal robot does not hold. -/
theorem holds_not_end (h : Holds (q i) (globalView col q i))
    (hT : (∀ r, r ≠ i → q i 0 < q r 0 ∨ (q r 0 = q i 0 ∧ q i 1 ≤ q r 1)) ∨
      ∀ r, r ≠ i → q r 0 < q i 0 ∨ (q r 0 = q i 0 ∧ q i 1 ≤ q r 1)) : False := by
  refine h.1 ?_
  rcases hT with hT | hT
  · left; intro y hy; obtain ⟨j, h1, -, rfl⟩ := mem_vis.1 hy; exact hT j h1
  · right; intro y hy; obtain ⟨j, h1, -, rfl⟩ := mem_vis.1 hy; exact hT j h1

/-- A robot on the level of an end in sight does not hold. -/
theorem holds_not_mate (h : Holds (q i) (globalView col q i)) {e : Fin n} (hei : e ≠ i) (he : SeesOpaque q i e)
    (h1 : q i 1 = q e 1) (hext : (∀ r, r ≠ e → q e 0 < q r 0) ∨ ∀ r, r ≠ e → q r 0 < q e 0) : False := by
  have heS : q e ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨e, hei, he, rfl⟩
  obtain ⟨-, ⟨h2, -⟩, h3, -⟩ := h
  rcases hext with h | h
  · have e1 : leftEnd ((globalView col q i).image Prod.fst) = q e := InnerPoint.leftEnd_eq heS fun x hx hne => by
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hx
      exact h j fun e => hne (by rw [e])
    rw [e1] at h3; linarith
  · have e1 : rightEnd ((globalView col q i).image Prod.fst) = q e := InnerPoint.rightEnd_eq heS fun x hx hne => by
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hx
      exact h j fun e => hne (by rw [e])
    rw [h2, e1] at h3; linarith

section WithBase

variable (B : Base q a b)
include B

/-- What a robot that holds and sees both ends is told by its view. -/
theorem holds_at (ha : i ≠ a) (hb : i ≠ b) (sa : SeesOpaque q i a) (sb : SeesOpaque q i b)
    (h : Holds (q i) (globalView col q i)) :
    q i 1 < q a 1 ∧ OnCirc (q a) (q b) (q i) ∧ ¬ Blocks (q a) (q b) (q i) ((globalView col q i).image Prod.fst) ∧
      Apart3 (viewAt (q a) (q b) (q i) (globalView col q i)) := by
  have ea : leftEnd ((globalView col q i).image Prod.fst) = q a :=
    InnerPoint.leftEnd_eq (mem_vis.2 ⟨a, ha.symm, sa, rfl⟩) fun x hx hne => by
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hx; exact B.left j fun e => hne (by rw [e])
  have eb : rightEnd ((globalView col q i).image Prod.fst) = q b :=
    InnerPoint.rightEnd_eq (mem_vis.2 ⟨b, hb.symm, sb, rfl⟩) fun x hx hne => by
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hx; exact B.right j fun e => hne (by rw [e])
  obtain ⟨-, -, h3, h4, h5, h6⟩ := h
  rw [ea] at h3
  rw [ea, eb] at h4 h5 h6
  exact ⟨h3, h4, h5, h6.2.1⟩

variable (hq : Function.Injective q)
include hq

/-- **General position**, read by a robot, says it for the robots in sight. -/
theorem apart_sees (h : Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) : ApV q a b i := by
  intro x y y' hx hy hy' hC h1 h2 h3
  have hR := (radius_pos' B.lt).ne'
  have hmem : ∀ z, (z = i ∨ SeesOpaque q i z) → Program.unit (q a) (q b) (q z) ∈
      insert (viewAt (q a) (q b) (q i) (globalView col q i)).me
        ((viewAt (q a) (q b) (q i) (globalView col q i)).seen.image Prod.fst) := by
    intro z hz
    by_cases e : z = i
    · rw [e]; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(_, col z), Finset.mem_image.2 ⟨(q z, col z), ?_, rfl⟩, rfl⟩)
      exact Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, e, hz.resolve_left e⟩, rfl⟩
  have hne : ∀ {z z'}, z ≠ z' → Program.unit (q a) (q b) (q z) ≠ Program.unit (q a) (q b) (q z') := fun h h' =>
    h (hq (ThreeDistinct.unit_inj B.lt h'))
  intro ht
  refine (h _ (hmem x hx) (fun h => hC ((unit_onC B.lt).1 h)) _ (hmem y hy) (hne h1)).2 _ (hmem y' hy') (hne h2)
    (hne h3) ?_
  unfold turn at ht
  unfold Coll Program.unit
  simp only
  field_simp
  linarith

/-- A robot that hides an outside robot from an end does not hold: it blocks. -/
theorem holds_not_hider {c u e : Fin n} (ca : c ≠ a) (cb : c ≠ b) (sa : SeesOpaque q c a) (sb : SeesOpaque q c b)
    (su : SeesOpaque q c u) (hC : OnCirc (q a) (q b) (q c)) (hu : Loo q a b u)
    (hmax : ∀ v, Loo q a b v → q v 1 ≤ q u 1) (he : e = a ∨ e = b) (hbt : StageInside.Between q u c e)
    (h : Holds (q c) (globalView col q c)) : False := by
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
  refine (holds_at B ca cb sa sb h).2.2.1 ⟨q u, hL, hnD, ?_, h1, q e, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨hx, h3, h4, h5, h6⟩
    obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hx
    exact hmax j ⟨fun e => h3 (by rw [e]), fun e => h4 (by rw [e]), h5, h6⟩
  · rcases he with rfl | rfl <;> simp
  · unfold turn; rw [he1, e0, e1]; ring
  · rcases le_total (q e 0) (q u 0) with h | h
    · rw [min_eq_left h]; nlinarith [mul_nonneg (sub_nonneg.2 t1.le) (sub_nonneg.2 h)]
    · rw [min_eq_right h]; nlinarith [mul_nonneg t0.le (sub_nonneg.2 h)]
  · rcases le_total (q e 0) (q u 0) with h | h
    · rw [max_eq_right h]; nlinarith [mul_nonneg t0.le (sub_nonneg.2 h)]
    · rw [max_eq_left h]; nlinarith [mul_nonneg (sub_nonneg.2 t1.le) (sub_nonneg.2 h)]

end WithBase

end Hold

/-! ## Everybody keeps its place under `rule4`: the ends, and who sees whom -/

section Still4

open Classical

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {a b i : Fin n}

/-- Robot `i` keeps its place under `rule4` if its frame has the sign `s`. -/
def Rest4 (col : Fin n → Fin m) (p : Config n) (s : ℝ) (i : Fin n) : Prop :=
  rule4 (Program.flip s (p i)) (globalView col (fun j => Program.flip s (p j)) i) = Program.flip s (p i)

theorem rest4_iff {s : ℝ} (hs : s = 1 ∨ s = -1) : destOf revisedFour col s p i = p i ↔ Rest4 col p s i := by
  have e : destOf revisedFour col s p i =
      Program.flip s (rule4 (Program.flip s (p i)) (globalView col (fun j => Program.flip s (p j)) i)) := by
    unfold destOf; rw [view_flip hs]; rfl
  rw [e]
  constructor
  · intro h; have := congrArg (Program.flip s) h; rwa [Program.flip_flip hs] at this
  · intro h; unfold Rest4 at h; rw [h, Program.flip_flip hs]

/-- **Every robot keeps its place under `rule4` in some frame of its own.** -/
def Still4 (col : Fin n → Fin m) (p : Config n) : Prop := ∀ i, ∃ s, (s = 1 ∨ s = -1) ∧ Rest4 col p s i

variable (hp : Function.Injective p) (A : Still4 col p)
include hp A

theorem still4_end (hT : (∀ r, r ≠ i → p i 0 < p r 0 ∨ (p r 0 = p i 0 ∧ p i 1 ≤ p r 1)) ∨
      ∀ r, r ≠ i → p r 0 < p i 0 ∨ (p r 0 = p i 0 ∧ p i 1 ≤ p r 1)) :
    (∀ r, r ≠ i → p r 0 ≠ p i 0) ∧ ((∃ r, r ≠ i ∧ SeesOpaque p i r ∧ p r 1 = p i 1) ∨ ∀ r, r ≠ i → p i 1 ≤ p r 1) := by
  obtain ⟨s, rfl | rfl, h⟩ := A i <;> unfold Rest4 at h
  · simp only [Distinct.flip_id] at h
    rcases rest4_cases h with h | h
    · exact (holds_not_end h hT).elim
    · exact end_rest hp h hT
  · have hT' : (∀ r, r ≠ i → Program.flip (-1) (p i) 0 < Program.flip (-1) (p r) 0 ∨
        (Program.flip (-1) (p r) 0 = Program.flip (-1) (p i) 0 ∧ Program.flip (-1) (p i) 1 ≤ Program.flip (-1) (p r) 1)) ∨
        ∀ r, r ≠ i → Program.flip (-1) (p r) 0 < Program.flip (-1) (p i) 0 ∨
        (Program.flip (-1) (p r) 0 = Program.flip (-1) (p i) 0 ∧ Program.flip (-1) (p i) 1 ≤ Program.flip (-1) (p r) 1) := by
      simp only [flip_fst, flip_snd]
      rcases hT with hT | hT
      · right; intro r hr
        rcases hT r hr with h | ⟨h, h'⟩
        · left; linarith
        · right; exact ⟨by rw [h], h'⟩
      · left; intro r hr
        rcases hT r hr with h | ⟨h, h'⟩
        · left; linarith
        · right; exact ⟨by rw [h], h'⟩
    rcases rest4_cases h with h | h
    · exact (holds_not_end (q := fun j => Program.flip (-1) (p j)) h hT').elim
    · have := end_rest (q := fun j => Program.flip (-1) (p j)) ((Distinct.flip_injective neg_pm).comp hp) h hT'
      simp only [flip_fst, flip_snd, sees_flip neg_pm] at this
      exact ⟨fun r hr e => this.1 r hr (by rw [e]), this.2⟩

theorem still4_mate (hl : ∃ l, p l 0 < p i 0) (hr : ∃ r, p i 0 < p r 0) {e : Fin n} (hei : e ≠ i)
    (he : SeesOpaque p i e) (h1 : p i 1 = p e 1)
    (hext : (∀ r, r ≠ e → p e 0 < p r 0) ∨ ∀ r, r ≠ e → p r 0 < p e 0) : False := by
  obtain ⟨s, rfl | rfl, h⟩ := A i <;> unfold Rest4 at h
  · simp only [Distinct.flip_id] at h
    rcases rest4_cases h with h | h
    · exact holds_not_mate h hei he h1 hext
    · exact level_mate hp hl hr hei he h1 hext h
  · have he' := (sees_flip neg_pm p i e).2 he
    have h1' : Program.flip (-1) (p i) 1 = Program.flip (-1) (p e) 1 := by simp only [flip_snd]; exact h1
    have hext' : (∀ r, r ≠ e → Program.flip (-1) (p e) 0 < Program.flip (-1) (p r) 0) ∨
        ∀ r, r ≠ e → Program.flip (-1) (p r) 0 < Program.flip (-1) (p e) 0 := by
      simp only [flip_fst]
      rcases hext with h | h
      · right; intro r hr; linarith [h r hr]
      · left; intro r hr; linarith [h r hr]
    rcases rest4_cases h with h | h
    · exact holds_not_mate (q := fun j => Program.flip (-1) (p j)) h hei he' h1' hext'
    · refine level_mate (q := fun j => Program.flip (-1) (p j)) ((Distinct.flip_injective neg_pm).comp hp) ?_ ?_ hei
        he' h1' hext' h
      · obtain ⟨r, hr⟩ := hr; exact ⟨r, by simp only [flip_fst]; linarith⟩
      · obtain ⟨r, hr⟩ := hl; exact ⟨r, by simp only [flip_fst]; linarith⟩

/-- **The ends**: the two extreme robots are alone in their columns and on one level, and nobody else is on it.
The argument of `ThreeWaiting.still_base`, for `rule4`. -/
theorem still4_base (h2 : ∃ i j : Fin n, i ≠ j) : ∃ a b, Base p a b := by
  obtain ⟨x, y, hxy⟩ := h2
  have ext : ∀ f : Fin n → ℝ, ∃ a, ∀ r, f a < f r ∨ (f r = f a ∧ p a 1 ≤ p r 1) := fun f => by
    obtain ⟨u, -, hu⟩ := Finset.exists_min_image Finset.univ f ⟨x, Finset.mem_univ _⟩
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun r => f r = f u) (fun r => p r 1)
      ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    have ha := (Finset.mem_filter.1 ha).2
    refine ⟨a, fun r => ?_⟩
    rcases (hu r (Finset.mem_univ _)).lt_or_eq with h | h
    · left; rw [ha]; exact h
    · right; exact ⟨by rw [ha]; exact h.symm, hmin r (Finset.mem_filter.2 ⟨Finset.mem_univ _, h.symm⟩)⟩
  obtain ⟨a, ha⟩ := ext fun r => p r 0
  obtain ⟨b, hb⟩ := ext fun r => -p r 0
  obtain ⟨a1, a2⟩ := still4_end hp A (i := a) (Or.inl fun r _ => ha r)
  obtain ⟨b1, b2⟩ := still4_end hp A (i := b) (Or.inr fun r _ => by
    rcases hb r with h | ⟨h, h'⟩
    · left; linarith
    · right; exact ⟨by linarith, h'⟩)
  have hl : ∀ r, r ≠ a → p a 0 < p r 0 := fun r hr => (ha r).resolve_right fun h => a1 r hr h.1
  have hr : ∀ r, r ≠ b → p r 0 < p b 0 := fun r hr => by
    rcases hb r with h | h
    · linarith
    · exact absurd (by linarith [h.1]) (b1 r hr)
  have hne : a ≠ b := by
    rintro rfl
    obtain ⟨r, hra⟩ : ∃ r, r ≠ a := by
      by_cases e : x = a
      · exact ⟨y, fun e' => hxy (e.trans e'.symm)⟩
      · exact ⟨x, e⟩
    exact lt_asymm (hl r hra) (hr r hra)
  -- nobody else is on the level of an end
  have mate : ∀ e, ((∀ r, r ≠ e → p e 0 < p r 0) ∨ ∀ r, r ≠ e → p r 0 < p e 0) → ∀ c, c ≠ a → c ≠ b → c ≠ e →
      p c 1 ≠ p e 1 := by
    intro e hext c ca cb ce h1
    by_cases hs : SeesOpaque p e c
    · exact still4_mate hp A ⟨a, hl c ca⟩ ⟨b, hr c cb⟩ ce.symm (StageInside.sees_symm hs) h1 hext
    · obtain ⟨l, l1, l2, ⟨t, t0, t1, e0, e1⟩, l4⟩ := StageInside.nearest hp hs
      have hle : p l 1 = p e 1 := by rw [e1, h1]; ring
      have key : (∃ x, p x 0 < p l 0) ∧ ∃ x, p l 0 < p x 0 := by
        have hce : p c 0 ≠ p e 0 := fun h => ce (hp (P_ext h h1))
        rcases lt_or_gt_of_ne hce with h | h
        · exact ⟨⟨c, by nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 h)]⟩, e, by nlinarith [mul_pos t0 (sub_pos.2 h)]⟩
        · exact ⟨⟨e, by nlinarith [mul_pos t0 (sub_pos.2 h)]⟩, c, by nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 h)]⟩
      exact still4_mate hp A key.1 key.2 l1.symm (StageInside.sees_symm l4) hle hext
  have hlev : p a 1 = p b 1 := by
    rcases a2 with ⟨r, h1, -, h2⟩ | h1
    · by_cases e : r = b
      · rw [← h2, e]
      · exact absurd h2 (mate a (Or.inl hl) r h1 e h1)
    rcases b2 with ⟨r, h3, -, h4⟩ | h3
    · by_cases e : r = a
      · rw [← h4, e]
      · exact absurd h4 (mate b (Or.inr hr) r e h3 h3)
    exact le_antisymm (h1 b hne.symm) (h3 a hne)
  exact ⟨a, b, hlev, hl, hr, fun r h1 h2 => mate a (Or.inl hl) r h1 h2 h1, hne⟩

variable (B : Base p a b)
include B

/-- **Nobody is above the ends, unless somebody is loose** (`ThreeWaiting.still_above`, for `rule4`). -/
theorem still4_above (hno : ∀ u, ¬ Loo p a b u) (ha : i ≠ a) (hb : i ≠ b) : p i 1 < p a 1 := by
  by_contra hcon
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => j ≠ a ∧ j ≠ b ∧ p a 1 < p j 1)
    (fun j => p j 1) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, hb, lt_of_le_of_ne (not_lt.1 hcon) (B.lev i ha hb).symm⟩⟩
  obtain ⟨-, ca, cb, h1⟩ := Finset.mem_filter.1 hc
  have hlow : ∀ j, j ≠ a → j ≠ b → p a 1 < p j 1 → p c 1 ≤ p j 1 := fun j ja jb h =>
    hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, ja, jb, h⟩)
  have see : ∀ e, p e 1 = p a 1 → e ≠ c → SeesOpaque p c e := fun e he hec => by
    by_contra h
    obtain ⟨l, l1, l2, l3, -⟩ := StageInside.nearest hp h
    obtain ⟨la, lb⟩ := between_mid B l1.symm l2.symm l3
    obtain ⟨t, t0, t1, -, e1⟩ := l3
    rw [he] at e1
    have h3 : p a 1 < p l 1 := by nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 h1)]
    have h4 : p l 1 < p c 1 := by nlinarith [mul_pos t0 (sub_pos.2 h1)]
    exact not_le.2 h4 (hlow l la lb h3)
  have sa := see a rfl ca.symm
  have sb := see b B.level.symm cb.symm
  obtain ⟨s, rfl | rfl, h⟩ := A c <;> unfold Rest4 at h
  · simp only [Distinct.flip_id] at h
    rcases rest4_cases h with h | h
    · exact lt_asymm h1 (holds_at B ca cb sa sb h).1
    · exact above_moves B hp ca cb sa sb h1 hno hlow h
  · have sa' := (sees_flip neg_pm p c a).2 sa
    have sb' := (sees_flip neg_pm p c b).2 sb
    rcases rest4_cases h with h | h
    · have := (holds_at (base_mirror B) cb ca sb' sa' h).1
      simp only [flip_snd, ← B.level] at this
      exact lt_asymm h1 this
    · refine above_moves (base_mirror B) ((Distinct.flip_injective neg_pm).comp hp) cb ca sb'
        sa' ?_ (fun u hu => hno u ((loo_mirror B u).1 hu)) ?_ h <;>
        simp only [flip_snd, ← B.level]
      · exact h1
      · exact fun j jb ja => hlow j ja jb

theorem still4_hider {c u e : Fin n} (ca : c ≠ a) (cb : c ≠ b) (sa : SeesOpaque p c a) (sb : SeesOpaque p c b)
    (su : SeesOpaque p c u) (hC : OnCirc (p a) (p b) (p c)) (hu : Loo p a b u)
    (hmax : ∀ v, Loo p a b v → p v 1 ≤ p u 1) (he : e = a ∨ e = b) (hbt : StageInside.Between p u c e) : False := by
  obtain ⟨s, rfl | rfl, h⟩ := A c <;> unfold Rest4 at h
  · simp only [Distinct.flip_id] at h
    rcases rest4_cases h with h | h
    · exact holds_not_hider B hp ca cb sa sb su hC hu hmax he hbt h
    · exact hider_moves B hp ca cb sa sb su hC hu hmax he hbt h
  · have hq := (Distinct.flip_injective neg_pm).comp hp
    have sa' := (sees_flip neg_pm p c a).2 sa
    have sb' := (sees_flip neg_pm p c b).2 sb
    have su' := (sees_flip neg_pm p c u).2 su
    have hC' := (circ_flip (y := p c) B.level.symm).2 hC
    have hu' := (loo_mirror B u).2 hu
    have hmax' : ∀ v, Loo (fun j => Program.flip (-1) (p j)) b a v →
        Program.flip (-1) (p v) 1 ≤ Program.flip (-1) (p u) 1 := fun v hv => by
      simp only [flip_snd]; exact hmax v ((loo_mirror B v).1 hv)
    rcases rest4_cases h with h | h
    · exact holds_not_hider (base_mirror B) hq cb ca sb' sa' su' hC' hu' hmax' he.symm (between_flip hbt) h
    · exact hider_moves (base_mirror B) hq cb ca sb' sa' su' hC' hu' hmax' he.symm (between_flip hbt) h

theorem still4_facts (hm : 0 < m) {u : Fin n} (hu : Loo p a b u) (sa : SeesOpaque p u a) (sb : SeesOpaque p u b) :
    Facts p a b u := by
  obtain ⟨s, rfl | rfl, h⟩ := A u <;> unfold Rest4 at h
  · simp only [Distinct.flip_id] at h
    rcases rest4_cases h with h | h
    · exact absurd (holds_at B hu.1 hu.2.1 sa sb h).2.1 hu.2.2.2
    · exact loose_facts hm B hp hu sa sb h
  · have sa' := (sees_flip neg_pm p u a).2 sa
    have sb' := (sees_flip neg_pm p u b).2 sb
    have hu' := (loo_mirror B u).2 hu
    rcases rest4_cases h with h | h
    · exact absurd (holds_at (base_mirror B) hu'.1 hu'.2.1 sb' sa' h).2.1 hu'.2.2.2
    · obtain ⟨h1, h2, h3, h4⟩ := loose_facts hm (base_mirror B) ((Distinct.flip_injective neg_pm).comp hp) hu' sb' sa' h
      simp only [sees_flip neg_pm, disc_flip B.level, circ_flip B.level.symm, flip_snd, ← B.level, unit_mirror B]
        at h1 h2 h4
      exact ⟨fun j j1 j2 ja jb => h1 j j1 j2 jb ja, h2, apV_mirror B h3, fun j j1 j2 ja jb => h4 j j1 j2 jb ja⟩

/-- A robot of the semicircle at a rational place that sees both ends and a loose robot sees robots in general position:
by its legal view, or because it holds. -/
theorem still4_circ {c u : Fin n} (ca : c ≠ a) (cb : c ≠ b) (hC : OnCirc (p a) (p b) (p c))
    (hlt : p c 1 < p a 1) (sa : SeesOpaque p c a) (sb : SeesOpaque p c b) (hu : Loo p a b u) (su : SeesOpaque p c u)
    (hr : ∃ r : ℚ, (Program.unit (p a) (p b) (p c)).2 = -Real.sin (r * Real.pi)) : ApV p a b c := by
  obtain ⟨s, rfl | rfl, h⟩ := A c <;> unfold Rest4 at h
  · simp only [Distinct.flip_id] at h
    rcases rest4_cases h with h | h
    · exact apart_sees B hp (holds_at B ca cb sa sb h).2.2.2
    · exact apart_sees B hp (circ_view B hp ca cb hC hlt sa sb hu su hr h).2.2.1
  · have hq := (Distinct.flip_injective neg_pm).comp hp
    have sa' := (sees_flip neg_pm p c a).2 sa
    have sb' := (sees_flip neg_pm p c b).2 sb
    refine apV_mirror B ?_
    rcases rest4_cases h with h | h
    · exact apart_sees (base_mirror B) hq (holds_at (base_mirror B) cb ca sb' sa' h).2.2.2
    · exact apart_sees (base_mirror B) hq (circ_view (base_mirror B) hq cb ca ((circ_flip B.level.symm).2 hC)
        (by simp only [flip_snd, ← B.level]; exact hlt) sb' sa' ((loo_mirror B u).2 hu) ((sees_flip neg_pm p c u).2 su)
        (by simp only [unit_mirror B]; exact hr) h).2.2.1

/-- **A highest loose robot sees both ends** (`ThreeWaiting.sees_end_of_hider`, for `rule4`). -/
theorem still4_sees_end {u e : Fin n} (hu : Loo p a b u) (hmax : ∀ v, Loo p a b v → p v 1 ≤ p u 1)
    (he : e = a ∨ e = b) : SeesOpaque p u e :=
  MobilityMatters.Survey.Separation.Opaque.ThreeWaiting.sees_end_of_hider hp B
    (fun _ _ _ ca cb sa sb su hC hu hmax he hbt =>
      still4_hider hp A B ca cb sa sb su hC hu hmax he hbt) hu hmax he

/-- **A highest loose robot sees everybody** (`ThreeWaiting.still_sees_all`, for `rule4`). -/
theorem still4_sees_all (hm : 0 < m) {u : Fin n} (hu : Loo p a b u) (hmax : ∀ v, Loo p a b v → p v 1 ≤ p u 1)
    (j : Fin n) : SeesOpaque p u j := by
  have sa := still4_sees_end hp A B hu hmax (Or.inl rfl)
  have sb := still4_sees_end hp A B hu hmax (Or.inr rfl)
  obtain ⟨F1, F2, F3, F4⟩ := still4_facts hp A B hm hu sa sb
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
    · exact still4_circ hp A B ca cb hC hc1 hsa hsb hu (StageInside.sees_symm sc) (F4 c cu sc ca cb hC)
    · exact (still4_facts hp A B hm ⟨ca, cb, hc1, hC⟩ hsa hsb).2.2.1
  exact hAp u c d (Or.inr (StageInside.sees_symm sc)) (Or.inl rfl) (Or.inr sd) hu.2.2.2 cu du dc.symm (turn_between hd).1

omit B in
/-- **If everybody keeps its place under `rule4`**, the ends are a diameter, everybody sees everybody, and if somebody is
off the semicircle, the robots on it are at rational multiples of `π`. -/
theorem still4_all (hm : 0 < m) (h2 : ∃ i j : Fin n, i ≠ j) : ∃ a b, Diam p a b ∧ (∀ i j, i ≠ j → SeesOpaque p i j) ∧
    ∀ u, ¬ OnC (unitOf p a b u) → ∀ x ∈ body a b, OnC (unitOf p a b x) →
      ∃ r : ℚ, (unitOf p a b x).2 = -Real.sin (r * Real.pi) := by
  obtain ⟨a, b, B⟩ := still4_base hp A h2
  by_cases hL : ∃ u, Loo p a b u
  · obtain ⟨x, hx⟩ := hL
    obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun u => Loo p a b u) (fun u => p u 1)
      ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
    have hu := (Finset.mem_filter.1 hu).2
    have hmax : ∀ v, Loo p a b v → p v 1 ≤ p u 1 := fun v hv =>
      hmax v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)
    have hs : ∀ j, j ≠ u → SeesOpaque p u j := fun j hj => still4_sees_all hp A B hm hu hmax j
    obtain ⟨F1, F2, F3, F4⟩ := still4_facts hp A B hm hu (hs a hu.1.symm) (hs b hu.2.1.symm)
    have hv : ∀ j, j = u ∨ SeesOpaque p u j := fun j => or_iff_not_imp_left.2 (hs j)
    have H : Diam p a b := ⟨B.level, B.lt, fun j ja jb => by
      by_cases e : j = u
      · rw [e]; exact ⟨hu.2.2.1, F2⟩
      · exact F1 j e (hs j e) ja jb⟩
    refine ⟨a, b, H, fun i j hij => ?_, fun _ _ x hx hC => ?_⟩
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
    · have hC' := (unit_onC H.left).1 hC
      have hxu : x ≠ u := fun e => hu.2.2.2 (e ▸ hC')
      exact F4 x hxu (hs x hxu) (mem_body.1 hx).1 (mem_body.1 hx).2 hC'
  · have hno : ∀ u, ¬ Loo p a b u := fun u hu => hL ⟨u, hu⟩
    have hbl : ∀ j, j ≠ a → j ≠ b → p j 1 < p a 1 ∧ OnCirc (p a) (p b) (p j) := fun j ja jb => by
      have h := still4_above hp A B hno ja jb
      exact ⟨h, by_contra fun hC => hno j ⟨ja, jb, h, hC⟩⟩
    have H : Diam p a b := ⟨B.level, B.lt, fun j ja jb => ⟨(hbl j ja jb).1, le_of_eq (hbl j ja jb).2⟩⟩
    have hC : ∀ j, OnC (unitOf p a b j) := fun j => (unit_onC H.left).2 (by
      by_cases ja : j = a
      · rw [ja]; exact (on_ends B).1
      by_cases jb : j = b
      · rw [jb]; exact (on_ends B).2
      exact (hbl j ja jb).2)
    exact ⟨a, b, H, fun i j hij => Circle.sees ⟨a, b, H, hC⟩ hp hij, fun u hu => absurd (hC u) hu⟩

end Still4

/-! ## Nobody holds if everybody keeps its place -/

section NoWait

open Classical

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {a b i : Fin n}

/-- **The robots that hold, with everybody in sight**: what the view of such a robot says, in the places that all share. -/
theorem holds_view (hm : 0 < m) (H : Diam p a b) (hp : Function.Injective p) (hsee : ∀ i j, i ≠ j → SeesOpaque p i j)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (h : Holds (Program.flip s (p i)) (globalView col (fun j => Program.flip s (p j)) i)) :
    i ∈ body a b ∧ Hold4 (rv (pl m p a b) col s i) (Ap p a b) := by
  rw [view_all hsee hs] at h
  obtain ⟨a', b', hf, H', hun, hch⟩ := frame (col := col) hm H hp hs
  have ha : i ≠ a' := fun e => end_not_holds H' (Or.inl e) h
  have hb : i ≠ b' := fun e => end_not_holds H' (Or.inr e) h
  have hi : i ∈ body a b := by
    rcases hf with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact mem_body.2 ⟨ha, hb⟩
    · exact mem_body.2 ⟨hb, ha⟩
  obtain ⟨-, -, -, -, -, h⟩ := h
  rw [(InnerPoint.ends H' ha hb).1, (InnerPoint.ends H' ha hb).2,
    viewAt_all (fun j => Program.flip s (p j)) a' b' i, hch i, propext (apart_iff hs H hp hun i)] at h
  exact ⟨hi, h⟩

/-- **The marked robot that a waiting robot sees does not stay.**  So nobody holds if everybody keeps its place, in
whatever frames. -/
theorem still4_not_holds (hm : 0 < m) (hp : Function.Injective p) (htw : Twice col) (h2 : ∃ i j : Fin n, i ≠ j)
    (A : Still4 col p) {s : ℝ} (hs : s = 1 ∨ s = -1) (i : Fin n) :
    ¬ Holds (Program.flip s (p i)) (globalView col (fun j => Program.flip s (p j)) i) := by
  intro h
  obtain ⟨a, b, H, hsee, hrat⟩ := still4_all hp A hm h2
  have U := pl_world hm H hp htw
  have hpC : ∀ j ∈ body a b, (OnC (pl m p a b j) ↔ OnC (unitOf p a b j)) := fun j hj =>
    bend_onC hm ((unit_neg H.left).2 (H.below j (mem_body.1 hj).1 (mem_body.1 hj).2).1)
  obtain ⟨hi, -, -, -, hSE, -, -, -, -, ⟨x', hx', hmk⟩, o, ho, hns⟩ := holds_view hm H hp hsee hs h
  obtain ⟨hx1, hxC⟩ := Finset.mem_filter.1 hx'
  obtain ⟨x, hx, hxi, rfl⟩ := (w_others U hs).1 (Finset.mem_filter.1 hx1).1
  have ho' : o ∈ (rv (pl m p a b) col s i).inner := by rw [ho]; exact Finset.mem_singleton_self o
  obtain ⟨ho1, hoC⟩ := Finset.mem_filter.1 ho'
  obtain ⟨j, hj, hji, rfl⟩ := (w_others U hs).1 (Finset.mem_filter.1 ho1).1
  have hxC' : OnC (pl m p a b x) := (onC_frame hs _).1 hxC
  have hjC' : ¬ OnC (pl m p a b j) := fun h => hoC ((onC_frame hs _).2 h)
  have hjx : j ≠ x := fun e => hjC' (e ▸ hxC')
  have hin : ∃ u ∈ body a b, ¬ OnC (pl m p a b u) := ⟨j, hj, hjC'⟩
  obtain ⟨R, hRd⟩ : ∃ R, R = rv (pl m p a b) col 1 i := ⟨_, rfl⟩
  have hRn : R.n = n := by rw [hRd]; exact InnerPoint.viewIn_n U (Or.inl rfl) i
  have hRk : R.k = (Finset.univ.image col).card := by rw [hRd]; exact world_k U _ _
  have hab : col a = col b := (Codes.sameEnds_iff U hs (mem_body.1 hi).1 (mem_body.1 hi).2).1 hSE
  have num : ∀ {s : ℝ}, (s = 1 ∨ s = -1) → ∀ i, (rv (pl m p a b) col s i).n = R.n ∧
      (rv (pl m p a b) col s i).k = R.k := fun {s} hs i =>
    ⟨(show (rv (pl m p a b) col s i).n = n from InnerPoint.viewIn_n U hs i).trans hRn.symm, (world_k U s i).trans hRk.symm⟩
  obtain ⟨hn, hk⟩ := num hs i
  have hr : ∀ c, (rv (pl m p a b) col s i).rank c = Codes.number col (col a) c :=
    Codes.rank_eq U hab hs (mem_body.1 hi).1 (mem_body.1 hi).2
  -- `j` is not on a final place
  have hnG : ¬ ThreeWaiting.Good R (pl m p a b) col a j := by
    rintro (h | h)
    · exact hjC' h.1
    · refine hns ?_
      unfold View.Settled
      simp only [hr, hk]
      refine ⟨h.2.1, ?_⟩
      rw [← h.2.2]; unfold InnerPoint.refl
      rcases hs with rfl | rfl <;> simp
  obtain ⟨s', hs', hA⟩ := A x
  unfold Rest4 at hA
  rcases rest4_cases hA with hA | hA
  · -- a marked robot does not hold
    obtain ⟨-, h⟩ := holds_view hm H hp hsee hs' hA
    obtain ⟨hn', -⟩ := num hs' x
    have hP : (rv (pl m p a b) col s' x).Plain
        ((rv (pl m p a b) col s' x).idx (refl s' (pl m p a b x))) := h.2.2.2.2.2.1
    rw [idx_refl, idx_num hn'] at hP
    unfold View.Plain View.off at hP
    rw [I_num hn', hn'] at hP
    simp only [idx_refl] at hmk
    rw [idx_num hn] at hmk
    unfold View.mark View.off at hmk
    rw [I_num hn, hn, hk] at hmk
    split_ifs at hmk with c
    · exact not_le.2 c.2.2.1 hP.2.2
    all_goals exact absurd hmk (lt_irrefl _)
  · -- under the third rule it keeps its place only in a legal view
    obtain ⟨a', b', hf, H', hun, hch⟩ := frame (col := col) hm H hp hs'
    have fr : ∀ j ∈ body a b, j ≠ a' ∧ j ≠ b' := by
      intro j hj
      rcases hf with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · exact mem_body.1 hj
      · exact (mem_body.1 hj).symm
    have hq : Function.Injective fun j => Program.flip s' (p j) := (Distinct.flip_injective hs').comp hp
    rw [view_all hsee hs'] at hA
    have hxU := (hpC x hx).1 hxC'
    have hC1 : OnCirc (Program.flip s' (p a')) (Program.flip s' (p b')) (Program.flip s' (p x)) :=
      (unit_onC H'.left).1 (by
        have := (onC_frame hs' _).2 hxU; rw [← hun x] at this; exact this)
    have hjU : ¬ OnC (unitOf p a b j) := fun h => hjC' ((hpC j hj).2 h)
    have hC2 : ¬ OnCirc (Program.flip s' (p a')) (Program.flip s' (p b')) (Program.flip s' (p j)) := fun h => hjU (by
      have := (unit_onC H'.left).2 h
      exact (onC_frame hs' _).1 ((hun j) ▸ this))
    have hrA : RatAngle (Revised.viewIn (fun j => Program.flip s' (p j)) a' b' col x) := by
      obtain ⟨r, hr⟩ := hrat j hjU x hx hxU
      refine ⟨r, ?_⟩
      show (unitOf (fun j => Program.flip s' (p j)) a' b' x).2 = _
      rw [hun x]; exact hr
    obtain ⟨h3, -⟩ := circ_all H' hq (fr x hx).1 (fr x hx).2 hC1 (fr j hj).1 (fr j hj).2 hC2 hrA hA
    unfold LegalAt at h3
    rw [viewAt_all (fun j => Program.flip s' (p j)) a' b' x, hch x, propext (apart_iff hs' H hp hun x)] at h3
    exact hnG ((legit_good U hRn hRk hs' hx hin h3).2 j hj hjx)

/-- **If every robot keeps its place under `rule4` in some frame, the state is final.** -/
theorem still4_done (hm : 0 < m) (hp : Function.Injective p) (htw : Twice col) (h2 : ∃ i j : Fin n, i ≠ j)
    (A : Still4 col p) : Done revStep4 n m col p :=
  done4 (still_done hm hp htw h2 fun i => by
    obtain ⟨s, hs, h⟩ := A i
    exact ⟨s, hs, (rest4_cases h).resolve_left (still4_not_holds hm hp htw h2 A hs i)⟩)

/-- If no robot moves in every round in which it is active, whatever the frames are, then each keeps its place in some
frame. -/
theorem still4_of_stuck (h : ¬ ∃ i, ∀ (σ : Set (Fin n)) (s : Fin n → ℝ), (∀ j, s j = 1 ∨ s j = -1) → i ∈ σ →
    revStep4 n m col σ s p i ≠ p i) : Still4 col p := fun i => by
  push Not at h
  obtain ⟨σ, s, hs, hi, h⟩ := h i
  refine ⟨s i, hs i, (rest4_iff (hs i)).1 ?_⟩
  have h : stepOf revisedFour col σ s p i = p i := h
  unfold stepOf at h
  rwa [ite_eq_left hi] at h

/-- **The fourth revision never waits for ever**: `Waiting revStep4`.  In every state that is not final some robot moves
whenever it is active, whatever the frames are. -/
theorem waiting_revStep4 : Waiting revStep4 := by
  intro n m col p htw hp hnd
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨i⟩ := hn
    obtain ⟨j, hj, -⟩ := htw i
    by_contra hcon
    exact hnd (still4_done (Fin.pos (col i)) hp htw ⟨j, i, hj⟩ (still4_of_stuck hcon))
  · obtain ⟨i, -⟩ := waiting_revStep3 n m col p htw hp fun h => hnd (done4 h)
    exact (hn ⟨i⟩).elim

/-- **If a robot holds, some robot moves whenever it is active.** -/
theorem held_other_moves (hp : Function.Injective p) (htw : Twice col) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : Held col s p i) : ∃ j, ∀ (σ : Set (Fin n)) (s : Fin n → ℝ), (∀ j, s j = 1 ∨ s j = -1) → j ∈ σ →
      revStep4 n m col σ s p j ≠ p j := by
  by_contra hcon
  obtain ⟨j, hj, -⟩ := htw i
  refine still4_not_holds (Fin.pos (col i)) hp htw ⟨j, i, hj⟩ (still4_of_stuck hcon) hs i ?_
  rw [← view_flip hs]; exact h

/-- So a state in which somebody holds is not final. -/
theorem held_not_done (hp : Function.Injective p) (htw : Twice col) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : Held col s p i) : ¬ Done revStep4 n m col p := fun hd => by
  obtain ⟨j, hj⟩ := held_other_moves hp htw hs h
  exact hj Set.univ (fun _ => 1) (fun _ => Or.inl rfl) (Set.mem_univ j) (congrFun (hd.2 _ _ fun _ => Or.inl rfl) j)

/-- **One epoch is enough for a move**, for any rule: if some robot moves whenever it is active, the configuration has
changed before the end of the next epoch. -/
theorem changes_within_epoch {St : StepRule} {σ : RoundSchedule (Fin n)} {p : ℕ → Config n} (hr : Run St col σ p)
    {t T : ℕ} (hT : EpochsBetween σ 1 t T)
    (h : ∃ j, ∀ (σ : Set (Fin n)) (s : Fin n → ℝ), (∀ j, s j = 1 ∨ s j = -1) → j ∈ σ → St n m col σ s (p t) j ≠ p t j) :
    ∃ r, t ≤ r ∧ r < T ∧ p r = p t ∧ p (r + 1) ≠ p r := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨v, ⟨-, hall⟩, hv⟩ := hT
  have hv : v ≤ T := hv
  obtain ⟨r, h1, h2, h3⟩ := hall j
  by_contra hcon
  push Not at hcon
  have key : ∀ k, t ≤ k → k ≤ r → p k = p t := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ k hk ih => exact fun h => (hcon k hk (by omega) (ih (by omega))).trans (ih (by omega))
  obtain ⟨s, hs, e⟩ := hr.step r
  have h4 := hcon r h1 (by omega) (key r h1 le_rfl)
  rw [e, key r h1 le_rfl] at h4
  exact hj _ s hs h3 (congrFun h4 j)

/-- **A wait ends within one epoch**: in a run of the fourth revision, if a robot holds at time `t`, then some robot has
moved before the end of the next epoch. -/
theorem wait_ends {σ : RoundSchedule (Fin n)} {p : ℕ → Config n} (hr : Run revStep4 col σ p) {t T : ℕ}
    (hT : EpochsBetween σ 1 t T) {s : ℝ} (hs : s = 1 ∨ s = -1) (h : Held col s (p t) i) :
    ∃ r, t ≤ r ∧ r < T ∧ p r = p t ∧ p (r + 1) ≠ p r :=
  changes_within_epoch hr hT (held_other_moves (hr.inj t) hr.twice hs h)

/-- **No epoch without a move before the end**, for the fourth revision. -/
theorem moves_until_done {σ : RoundSchedule (Fin n)} {p : ℕ → Config n} (hr : Run revStep4 col σ p) {t T : ℕ}
    (hT : EpochsBetween σ 1 t T) (h : ¬ Done revStep4 n m col (p t)) :
    ∃ r, t ≤ r ∧ r < T ∧ p r = p t ∧ p (r + 1) ≠ p r :=
  changes_within_epoch hr hT (waiting_revStep4 n m col (p t) hr.twice (hr.inj t) h)

end NoWait

/-! ## Whom a robot of the semicircle can miss -/

section Hidden

open Classical

variable {n m : ℕ} {q : Config n} {col : Fin n → Fin m} {a b x h : Fin n}

/-- **A robot of the semicircle sees somebody above the ends or inside the disc, if there is one.**  No rule is named. -/
theorem circle_sees (B : Base q a b) (hq : Function.Injective q) (xa : x ≠ a) (xb : x ≠ b)
    (hC : OnCirc (q a) (q b) (q x)) (hlt : q x 1 < q a 1) (hx : h ≠ x) (ha : h ≠ a) (hb : h ≠ b)
    (hh : q a 1 ≤ q h 1 ∨ (InDisc (q a) (q b) (q h) ∧ ¬ OnCirc (q a) (q b) (q h))) :
    ∃ l, l ≠ x ∧ l ≠ a ∧ l ≠ b ∧ SeesOpaque q x l ∧
      (q a 1 ≤ q l 1 ∨ (InDisc (q a) (q b) (q l) ∧ ¬ OnCirc (q a) (q b) (q l))) := by
  by_cases hs : SeesOpaque q x h
  · exact ⟨h, hx, ha, hb, hs, hh⟩
  obtain ⟨l, l1, l2, l3, l4⟩ := StageInside.nearest hq hs
  obtain ⟨la, lb⟩ := between_mid B l1.symm l2.symm l3
  refine ⟨l, l1, la, lb, l4, ?_⟩
  obtain ⟨t, t0, t1, e0, e1⟩ := l3
  rcases hh with hh | ⟨hd, -⟩
  · by_cases hl : q a 1 ≤ q l 1
    · exact Or.inl hl
    right
    -- the segment crosses the level of the ends between them, at `c`
    have hd : 0 < q h 1 - q x 1 := by linarith
    obtain ⟨u, hu⟩ : ∃ u, u * (q h 1 - q x 1) = q a 1 - q x 1 := ⟨_, div_mul_cancel₀ _ hd.ne'⟩
    have u0 : 0 < u := by
      by_contra h0
      nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h0)) hd.le]
    have u1 : u ≤ 1 := by
      by_contra h0
      nlinarith [mul_pos (sub_pos.2 (not_le.1 h0)) hd]
    have tu : t < u := by
      by_contra h0
      nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h0)) hd.le]
    have c1 : q a 0 < q x 0 + u * (q h 0 - q x 0) := by
      nlinarith [mul_pos u0 (sub_pos.2 (B.left h ha)), mul_nonneg (sub_nonneg.2 u1) (sub_nonneg.2 (B.left x xa).le)]
    have c2 : q x 0 + u * (q h 0 - q x 0) < q b 0 := by
      nlinarith [mul_pos u0 (sub_pos.2 (B.right h hb)), mul_nonneg (sub_nonneg.2 u1) (sub_nonneg.2 (B.right x xb).le)]
    have hcD : InDisc (q a) (q b) !₂[q x 0 + u * (q h 0 - q x 0), q a 1] := by
      have hr : |q b 0 - q a 0| = q b 0 - q a 0 := abs_of_pos (sub_pos.2 B.lt)
      show (q x 0 + u * (q h 0 - q x 0) - midX (q a) (q b)) ^ 2 + (q a 1 - q a 1) ^ 2 ≤ radius (q a) (q b) ^ 2
      unfold midX radius
      rw [hr]
      nlinarith [mul_pos (sub_pos.2 c1) (sub_pos.2 c2)]
    refine seg_in (t := t / u) (le_of_eq hC) hcD (fun e => ?_) (div_pos t0 u0) ((div_lt_one u0).2 tu) ?_ ?_
    · have := congrArg (fun y : P => y 1) e
      simp at this; linarith
    · show q l 0 = q x 0 + t / u * (q x 0 + u * (q h 0 - q x 0) - q x 0)
      rw [e0]; field_simp; ring
    · show q l 1 = q x 1 + t / u * (q a 1 - q x 1)
      rw [e1, ← hu]; field_simp
  · exact Or.inr (seg_in (le_of_eq hC) hd (hq.ne hx.symm) t0 t1 e0 e1)

/-- **If a robot of the semicircle sees everybody on the semicircle, all others are on it or outside the disc**, below the
level of the ends.  So only outside robots are hidden from a robot that makes a long move of the stages 3 to 5 outside the
end phase. -/
theorem hidden_outside (B : Base q a b) (hq : Function.Injective q) (xa : x ≠ a) (xb : x ≠ b)
    (hC : OnCirc (q a) (q b) (q x)) (hlt : q x 1 < q a 1)
    (h1 : ∀ y, ¬ Above (q a) (q b) ((globalView col q x).image Prod.fst) y)
    (h2 : ∀ y, ¬ Loose (q a) (q b) ((globalView col q x).image Prod.fst) y) (ha : h ≠ a) (hb : h ≠ b) :
    q h 1 < q a 1 ∧ (OnCirc (q a) (q b) (q h) ∨ ¬ InDisc (q a) (q b) (q h)) := by
  by_cases hx : h = x
  · rw [hx]; exact ⟨hlt, Or.inl hC⟩
  by_contra hcon
  have hh : q a 1 ≤ q h 1 ∨ (InDisc (q a) (q b) (q h) ∧ ¬ OnCirc (q a) (q b) (q h)) := by
    by_cases c : q a 1 ≤ q h 1
    · exact Or.inl c
    · right
      constructor
      · by_contra c'; exact hcon ⟨not_le.1 c, Or.inr c'⟩
      · intro c'; exact hcon ⟨not_le.1 c, Or.inl c'⟩
  obtain ⟨l, l1, la, lb, l4, hl⟩ := circle_sees B hq xa xb hC hlt hx ha hb hh
  have hm : q l ∈ (globalView col q x).image Prod.fst := mem_vis.2 ⟨l, l1, l4, rfl⟩
  by_cases c : q a 1 ≤ q l 1
  · exact h1 _ ⟨hm, hq.ne la, hq.ne lb, c⟩
  · exact h2 _ ⟨hm, hq.ne la, hq.ne lb, not_le.1 c, (hl.resolve_left c).2⟩

end Hidden

/-! ## One round with somebody above the ends or inside the disc -/

section Round

open Classical

variable {S : Finset P} {a b z y : P} {χ : Choice}

/-- **A shift along the semicircle has a good destination for every choice** with the two properties. -/
theorem slideBy_good (hχ : Chooser χ) (hab : a 0 < b 0) (ha : a ∈ S) (hb : b ∈ S) (hz : z ∉ S) (hC : OnCirc a b z)
    (hlt : z 1 < a 1) : Good S z (slideBy χ a b z S) :=
  hχ.spec (fun w => Good S z (lower a b (z 0 + away a b z * w.1 * slideStep a b z S)))
    ⟨chooseTwo fun w => Good S z (lower a b (z 0 + away a b z * w.1 * slideStep a b z S)), chooseTwo_unit _,
      slide_good hab ha hb hz hC hlt⟩

/-- All places that such a shift may end at are on the semicircle, below the ends. -/
theorem slide_place (hab : a 0 < b 0) (ha : a ∈ S) (hb : b ∈ S) (hz : z ∉ S) (hC : OnCirc a b z) (hlt : z 1 < a 1)
    {w : ℝ} (w0 : 0 < w) (w1 : w < 1) :
    OnCirc a b (lower a b (z 0 + away a b z * w * slideStep a b z S)) ∧
      lower a b (z 0 + away a b z * w * slideStep a b z S) 1 < a 1 := by
  obtain ⟨h1, h2⟩ := circ_between hab hC hlt
  have h4 := slideStep_pos hab ha hz h1 hlt
  have hr : radius a b = (b 0 - a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have ha' := horiz_le ha h1.ne
  have hb' := horiz_le hb h2.ne'
  rw [abs_of_neg (by linarith)] at ha'
  rw [abs_of_pos (by linarith)] at hb'
  have d0 : 0 < w * slideStep a b z S := mul_pos w0 h4
  have d1 : w * slideStep a b z S < slideStep a b z S := by nlinarith
  have d2 : slideStep a b z S ≤ horiz z S / 3 := min_le_left _ _
  obtain ⟨x, hx⟩ : ∃ x, x = z 0 + away a b z * w * slideStep a b z S := ⟨_, rfl⟩
  have hin : a 0 < x ∧ x < b 0 := by
    rw [hx, mul_assoc]
    rcases away_cases a b z with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> constructor <;> linarith
  rw [← hx]
  have h5 : 0 < radius a b ^ 2 - (x - midX a b) ^ 2 := by
    rw [hr]; unfold midX; nlinarith [mul_pos (sub_pos.2 hin.1) (sub_pos.2 hin.2)]
  constructor
  · show (x - midX a b) ^ 2 + (a 1 - √(radius a b ^ 2 - (x - midX a b) ^ 2) - a 1) ^ 2 = radius a b ^ 2
    rw [show ∀ s : ℝ, a 1 - s - a 1 = -s from fun s => by ring, neg_sq, Real.sq_sqrt h5.le]; ring
  · show a 1 - √(radius a b ^ 2 - (x - midX a b) ^ 2) < a 1
    linarith [Real.sqrt_pos.2 h5]

/-- **A good place is no rational point** over level ends in sight. -/
theorem good_no_ratPt (ha : a ∈ S) (hb : b ∈ S) (hl : a 1 = b 1) (hab : a 0 < b 0) (h : Good S z y) : ¬ RatPt a b y := by
  have e : ∀ v, out z v 1 = v := fun v => P_ext (by simp [out]) (by simp [out])
  have := h.1 a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) 1 1 le_rfl le_rfl
  simp only [e] at this
  exact this hl hab

/-- A place of the semicircle at a rational multiple of `π` is a rational point. -/
theorem ratPt_of (hab : a 0 < b 0) (hC : OnCirc a b y) (hlt : y 1 < a 1) {r : ℚ}
    (hr : (Program.unit a b y).2 = -Real.sin (r * Real.pi)) : RatPt a b y := by
  have hR := (radius_pos' hab).ne'
  obtain ⟨h1, h2⟩ := circ_between hab hC hlt
  obtain ⟨s, hs, e⟩ := InnerPoint.eq_polar ((unit_onC hab).2 hC) hr
  have e0 : (y 0 - midX a b) / radius a b = s * 1 * Real.cos (r * Real.pi) := congrArg Prod.fst e
  have e1 : (y 1 - a 1) / radius a b = -Real.sin (r * Real.pi) := hr
  rw [div_eq_iff hR] at e0 e1
  refine ⟨⟨h1.le, h2.le, hlt.le⟩, ?_⟩
  rcases hs with rfl | rfl
  · exact ⟨r, 1, by push_cast; linarith, by push_cast; linarith⟩
  · refine ⟨1 - r, 1, ?_, ?_⟩
    · rw [pi_sub_rat, Real.cos_pi_sub]; push_cast; linarith
    · rw [pi_sub_rat, Real.sin_pi_sub]; push_cast; linarith

variable {n m : ℕ} {q : Config n} {col : Fin n → Fin m} {a b x h : Fin n}

/-- **One round, for the count, for every choice**: a robot of the semicircle that sees both ends, while a robot is
above the ends, or on their level, or strictly inside the disc.  It stays; or it makes a short move, and then it is on
the semicircle at no rational place; or its view is legal and it dives.  So it makes no long move. -/
theorem short_round (hχ : Chooser χ) (B : Base q a b) (hq : Function.Injective q) (xa : x ≠ a) (xb : x ≠ b)
    (hC : OnCirc (q a) (q b) (q x)) (hlt : q x 1 < q a 1) (sa : SeesOpaque q x a) (sb : SeesOpaque q x b)
    (hx : h ≠ x) (ha : h ≠ a) (hb : h ≠ b)
    (hh : q a 1 ≤ q h 1 ∨ (InDisc (q a) (q b) (q h) ∧ ¬ OnCirc (q a) (q b) (q h))) :
    rule4By χ (q x) (globalView col q x) = q x ∨
    (OnCirc (q a) (q b) (rule4By χ (q x) (globalView col q x)) ∧
      rule4By χ (q x) (globalView col q x) 1 < q a 1 ∧
      ¬ ∃ r : ℚ, (Program.unit (q a) (q b) (rule4By χ (q x) (globalView col q x))).2 = -Real.sin (r * Real.pi)) ∨
    (LegalAt (q a) (q b) (q x) (globalView col q x) ∧ ∃ r, rule4By χ (q x) (globalView col q x) =
      diveBy χ m (q a) (q b) (q x) ((globalView col q x).image Prod.fst) r) := by
  have hm : 0 < m := Fin.pos (col x)
  have hA : q a ∈ (globalView col q x).image Prod.fst := mem_vis.2 ⟨a, xa.symm, sa, rfl⟩
  have hB : q b ∈ (globalView col q x).image Prod.fst := mem_vis.2 ⟨b, xb.symm, sb, rfl⟩
  have hz := own_not (col := col) (i := x) hq
  obtain ⟨l, l1, la, lb, sl, hl⟩ := circle_sees B hq xa xb hC hlt hx ha hb hh
  have hS : q l ∈ (globalView col q x).image Prod.fst := mem_vis.2 ⟨l, l1, sl, rfl⟩
  by_cases hH : Holds (q x) (globalView col q x)
  · left; unfold rule4By; rw [ite_eq_left hH]
  have hT : ¬ (LeftTerm (q x) ((globalView col q x).image Prod.fst) ∨
      RightTerm (q x) ((globalView col q x).image Prod.fst)) := by
    have h1 := B.left x xa
    have h2 := B.right x xb
    rintro (h | h)
    · rcases h _ hA with h | h
      · exact lt_asymm h h1
      · exact h1.ne h.1
    · rcases h _ hB with h | h
      · exact lt_asymm h h2
      · exact h2.ne' h.1
  have ea : leftEnd ((globalView col q x).image Prod.fst) = q a :=
    InnerPoint.leftEnd_eq hA fun y hy hne => by
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy; exact B.left j fun e => hne (by rw [e])
  have eb : rightEnd ((globalView col q x).image Prod.fst) = q b :=
    InnerPoint.rightEnd_eq hB fun y hy hne => by
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy; exact B.right j fun e => hne (by rw [e])
  have e : rule4By χ (q x) (globalView col q x) = circleRuleBy χ (q a) (q b) (q x) (globalView col q x)
      ((globalView col q x).image Prod.fst) := by
    unfold rule4By
    rw [ite_eq_right hH, ite_eq_right hT, ea, eb]
    unfold midRuleBy
    rw [ite_eq_right (not_not.2 ⟨B.level, B.lt⟩), ite_eq_right hlt.ne, ite_eq_right (not_lt.2 hlt.le), ite_eq_left hC]
  rw [e]
  unfold circleRuleBy
  split_ifs with c c'
  · have hl1 : q l 1 < q a 1 := not_le.1 fun h' => c.1 _ ⟨hS, hq.ne la, hq.ne lb, h'⟩
    have hlC := (hl.resolve_left (not_le.2 hl1)).2
    have hL : LegalAt (q a) (q b) (q x) (globalView col q x) :=
      (c.2.resolve_left fun h' => h' _ ⟨hS, hq.ne la, hq.ne lb, hl1, hlC⟩).2
    have hn : ¬ OnC (bend (unwarp (viewAt (q a) (q b) (q x) (globalView col q x))) (Program.unit (q a) (q b) (q l))) :=
      fun h' => hlC ((unit_onC B.lt).1 ((bend_onC hm ((unit_neg B.lt).2 hl1)).1 h'))
    have hin : (chart (viewAt (q a) (q b) (q x) (globalView col q x))).inner.Nonempty := by
      refine ⟨(bend (unwarp (viewAt (q a) (q b) (q x) (globalView col q x))) (Program.unit (q a) (q b) (q l)), col l),
        Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨?_, ?_, ?_⟩, fun h' => hn h'.1⟩, hn⟩⟩
      · refine Finset.mem_image.2 ⟨(Program.unit (q a) (q b) (q l), col l), Finset.mem_image.2 ⟨(q l, col l), ?_, rfl⟩, rfl⟩
        exact Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, l1, sl⟩, rfl⟩
      · intro h'; apply hn; simp only at h'; rw [h']; norm_num [OnC, endL]
      · intro h'; apply hn; simp only at h'; rw [h']; norm_num [OnC, endR]
    rcases act3_inner hL hin with h' | ⟨r, h'⟩
    · left; rw [h']; rfl
    · right; right; rw [h']; exact ⟨hL, r, rfl⟩
  · right; left
    obtain ⟨w0, w1⟩ := (hχ.unit fun w => Good ((globalView col q x).image Prod.fst) (q x) (lower (q a) (q b)
      (q x 0 + away (q a) (q b) (q x) * w.1 * slideStep (q a) (q b) (q x) ((globalView col q x).image Prod.fst)))).1
    have hp : OnCirc (q a) (q b) (slideBy χ (q a) (q b) (q x) ((globalView col q x).image Prod.fst)) ∧
        slideBy χ (q a) (q b) (q x) ((globalView col q x).image Prod.fst) 1 < q a 1 :=
      slide_place B.lt hA hB hz hC hlt w0 w1
    exact ⟨hp.1, hp.2, fun ⟨r, hr⟩ => good_no_ratPt hA hB B.level B.lt (slideBy_good hχ B.lt hA hB hz hC hlt)
      (ratPt_of B.lt hp.1 hp.2 hr)⟩
  · exact Or.inl rfl

end Round

/-! ## From level ends an end can leave -/

section Leave

open Classical

variable {n m : ℕ} {q : Config n} {col : Fin n → Fin m} {a b j : Fin n}

/-- The heir place in the plane: the chart shows it at its own heir place, whatever the number of robots in sight is. -/
theorem heir_plane (hm : 0 < m) (D : View m) {e : ℝ} (he : e = 1 ∨ e = -1) :
    bend (unwarp D) (polar e (brk m) 1) = heirPt (chart D) e := by
  have h0 := RevisedThree.alpha_bounds (D := D) hm
  have h1 := (target_bend (D := D) hm (target_heir (E := D) hm he)).2
  have h2 : bend (warp D) (heirPt D e) = polar e (brk m) 1 := by
    unfold heirPt
    rw [bend_polar (warp_half hm) he h0.1 h0.2.le, ThreeGrid.warp_heir hm]
  rw [h2] at h1
  rw [h1]
  unfold heirPt
  rw [alpha_num (chart_n (D := D) hm)]

/-- **The left end leaves, for every choice of the places**: the ends are level, all others that it sees are on the
semicircle, one of these is on the heir place, and it sees two colours.  Robots that it does not see may be anywhere between
the columns of the ends.  It goes down to the semicircle. -/
theorem end_leaves_by (χ : Choice) (hl : q a 1 = q b 1) (hL : ∀ l, l ≠ a → q a 0 < q l 0) (hR : ∀ l, l ≠ b → q l 0 < q b 0)
    (hab : a ≠ b) (sb : SeesOpaque q a b)
    (hS : ∀ l, l ≠ a → l ≠ b → SeesOpaque q a l → q l 1 < q a 1 ∧ OnCirc (q a) (q b) (q l))
    (ja : j ≠ a) (sj : SeesOpaque q a j) (hj : Program.unit (q a) (q b) (q j) = polar (-1) (brk m) 1)
    (hc : ∃ l l', l ≠ a ∧ l' ≠ a ∧ SeesOpaque q a l ∧ SeesOpaque q a l' ∧ col l ≠ col l') :
    OnCirc (q a) (q b) (rule4By χ (q a) (globalView col q a)) ∧ rule4By χ (q a) (globalView col q a) 1 < q a 1 := by
  have hm : 0 < m := Fin.pos (col a)
  have hlt := hL b hab.symm
  have hB : q b ∈ (globalView col q a).image Prod.fst := mem_vis.2 ⟨b, hab.symm, sb, rfl⟩
  have hT : LeftTerm (q a) ((globalView col q a).image Prod.fst) := by
    intro x hx; obtain ⟨l, h1, -, rfl⟩ := mem_vis.1 hx; exact Or.inl (hL l h1)
  have hE : rightEnd ((globalView col q a).image Prod.fst) = q b :=
    InnerPoint.rightEnd_eq hB fun x hx hne => by
      obtain ⟨l, -, -, rfl⟩ := mem_vis.1 hx; exact hR l fun e => hne (by rw [e])
  have hV : ∀ l, l ≠ a → SeesOpaque q a l → (Program.unit (q a) (q b) (q l), col l) ∈
      (viewAt (q a) (q b) (q a) (globalView col q a)).seen := fun l h1 h2 =>
    Finset.mem_image.2 ⟨(q l, col l), Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩, rfl⟩
  have hH : ¬ Holds (q a) (globalView col q a) := fun h => h.1 (Or.inl hT)
  have hLv : Leaves3 (q a) (q b) (q a) (globalView col q a) ((globalView col q a).image Prod.fst) (-1) := by
    refine ⟨hl, fun x hx h3 h4 => ?_, ?_, ?_⟩
    · obtain ⟨l, h1, h2, rfl⟩ := mem_vis.1 hx
      exact hS l h1 (fun e => h4 (by rw [e])) h2
    · obtain ⟨l, l', h1, h2, h3, h4, h5⟩ := hc
      exact Finset.one_lt_card.2 ⟨col l, Finset.mem_image.2 ⟨_, hV l h1 h3, rfl⟩, col l',
        Finset.mem_image.2 ⟨_, hV l' h2 h4, rfl⟩, h5⟩
    · have e := heir_plane hm (viewAt (q a) (q b) (q a) (globalView col q a)) (Or.inr rfl)
      have hlow : (heirPt (chart (viewAt (q a) (q b) (q a) (globalView col q a))) (-1)).2 < 0 := by
        have h0 := RevisedThree.alpha_bounds (D := chart (viewAt (q a) (q b) (q a) (globalView col q a))) hm
        exact (polar_low (Or.inr rfl) h0.1 h0.2.le).2
      refine ⟨(bend (unwarp (viewAt (q a) (q b) (q a) (globalView col q a))) (Program.unit (q a) (q b) (q j)), col j),
        Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, hV j ja sj, rfl⟩, ?_, ?_⟩, by simp only; rw [hj]; exact e⟩
      · intro h; simp only at h; rw [hj, e] at h; rw [h] at hlow; norm_num [endL] at hlow
      · intro h; simp only at h; rw [hj, e] at h; rw [h] at hlow; norm_num [endR] at hlow
  obtain ⟨f1, f2, -⟩ := freeIdx_spec (E := chart (viewAt (q a) (q b) (q a) (globalView col q a))) hm (-1)
  have hgo := go_spec (D := viewAt (q a) (q b) (q a) (globalView col q a)) (z := q a) hm
    ((globalView col q a).image Prod.fst) hlt (target_grid hm (Or.inr rfl) f1 f2.le)
  have e : rule4By χ (q a) (globalView col q a) = perform3 (viewAt (q a) (q b) (q a) (globalView col q a)) (q a) (q b) (q a)
      ((globalView col q a).image Prod.fst) (.go ((chart (viewAt (q a) (q b) (q a) (globalView col q a))).grid (-1)
        (freeIdx (chart (viewAt (q a) (q b) (q a) (globalView col q a))) (-1)))) := by
    unfold rule4By
    rw [ite_eq_right hH, ite_eq_left (Or.inl hT)]
    unfold endRuleBy
    have hcol : ∀ x ∈ (globalView col q a).image Prod.fst, x 0 ≠ q a 0 := fun x hx => by
      obtain ⟨l, h1, -, rfl⟩ := mem_vis.1 hx; exact (hL l h1).ne'
    rw [ite_eq_left ⟨hcol, q b, hB, hl.symm⟩, ite_eq_left hT, hE]
    unfold endDestBy
    exact ite_eq_left hLv
  rw [e]
  exact ⟨hgo.1, hgo.2.1⟩

/-- **The start**: the ends `0`, `1`; robot `2` on the heir place of robot `0`; robot `3` on the semicircle; and robot `4`
outside the disc, behind robot `3` as seen from robot `0`. -/
def heir5 : Config 5 :=
  ![!₂[-1, 0], !₂[1, 0], !₂[-Real.cos (brk 2), -Real.sin (brk 2)], !₂[3 / 5, -(4 / 5)], !₂[4 / 5, -(9 / 10)]]

/-- Its colours: the ends have one, the others the second one. -/
def hcol : Fin 5 → Fin 2 := ![0, 0, 1, 1, 1]

theorem hcol_twice : Twice hcol := by unfold Twice; decide

theorem brk_two : 0 < Real.cos (brk 2) ∧ 0 < Real.sin (brk 2) ∧ Real.cos (brk 2) ^ 2 + Real.sin (brk 2) ^ 2 = 1 := by
  obtain ⟨h1, h2⟩ := brk_bounds (m := 2) (by norm_num)
  have hp := Real.pi_pos
  exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩, Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
    Real.cos_sq_add_sin_sq _⟩

theorem heir5_unit (y : P) : Program.unit (heir5 0) (heir5 1) y = (y 0, y 1) := by
  refine Prod.ext ?_ ?_ <;> norm_num [Program.unit, midX, radius, heir5]

theorem heir5_circ (y : P) : OnCirc (heir5 0) (heir5 1) y ↔ y 0 ^ 2 + y 1 ^ 2 = 1 := by
  norm_num [OnCirc, midX, radius, heir5]

theorem heir5_disc (y : P) : InDisc (heir5 0) (heir5 1) y ↔ y 0 ^ 2 + y 1 ^ 2 ≤ 1 := by
  norm_num [InDisc, midX, radius, heir5]

/-- The columns: robot `0` is the leftmost one, robot `1` the rightmost one, and the others are lower. -/
theorem heir5_cols : (∀ l, l ≠ 0 → heir5 0 0 < heir5 l 0) ∧ (∀ l, l ≠ 1 → heir5 l 0 < heir5 1 0) ∧
    ∀ l, l ≠ 0 → l ≠ 1 → heir5 l 1 < 0 := by
  obtain ⟨h1, h2, h3⟩ := brk_two
  have h4 : Real.cos (brk 2) < 1 := by nlinarith
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun l hl hl' => ?_⟩ <;> fin_cases l <;> simp [heir5] at hl ⊢ <;>
    first | linarith | exact absurd rfl hl'

theorem heir5_injective : Function.Injective heir5 := by
  obtain ⟨h1, h2, h3⟩ := brk_two
  intro i j h
  have h0 := congrArg (fun q : P => q 0) h
  have h4 : Real.cos (brk 2) < 1 := by nlinarith
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [heir5] at h0; done) |
    (exfalso; norm_num [heir5] at h0; linarith)

/-- Robots `1`, `2`, `3` are on the semicircle, and robot `4` is outside the disc. -/
theorem heir5_places : (∀ l, l ≠ 4 → OnCirc (heir5 0) (heir5 1) (heir5 l)) ∧ ¬ InDisc (heir5 0) (heir5 1) (heir5 4) := by
  obtain ⟨h1, h2, h3⟩ := brk_two
  constructor
  · intro l hl
    rw [heir5_circ]
    fin_cases l <;> simp [heir5] at hl ⊢; norm_num
  · rw [heir5_disc]; norm_num [heir5]

/-- Robot `0` sees all robots but robot `4`. -/
theorem heir5_sees {l : Fin 5} (h0 : l ≠ 0) (h4 : l ≠ 4) : SeesOpaque heir5 0 l := by
  by_contra h
  obtain ⟨c, -, -, ⟨t, t0, t1, e0, e1⟩, -⟩ := StageInside.nearest heir5_injective h
  have h1 := seg_in (le_of_eq (heir5_places.1 0 (by decide))) (le_of_eq (heir5_places.1 l h4))
    (heir5_injective.ne h0.symm) t0 t1 e0 e1
  by_cases hc : c = 4
  · rw [hc] at h1; exact heir5_places.2 h1.1
  · exact h1.2 (heir5_places.1 c hc)

/-- Robot `3` hides robot `4` from robot `0`. -/
theorem heir5_hidden : ¬ SeesOpaque heir5 0 4 := fun h =>
  h 3 (by decide) (by decide) (show ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t = 1 ∧ s • heir5 0 + t • heir5 4 = heir5 3 from
    ⟨1 / 9, 8 / 9, by norm_num, by norm_num, by norm_num, P_ext (by norm_num [heir5]) (by norm_num [heir5])⟩)

/-- The ends are level. -/
theorem heir5_level : Level heir5 :=
  ⟨0, 1, ⟨heir5_cols.1 1 (by decide), fun i h0 h1 => ⟨heir5_cols.1 i h0, heir5_cols.2.1 i h1⟩⟩, by simp [heir5]⟩

/-- **From level ends an end can leave, for every choice of the places**: robot `0` alone is active, in the frame of the
global axes.  It goes down, and then the ends are not level.  So with the flag `false` the start of `Lemma3R` can lead to a
configuration without level ends, in one round. -/
theorem heir5_leaves (χ : Choice) : stepBy χ 5 2 hcol {0} (fun _ => 1) heir5 0 1 < 0 ∧
    ¬ Level (stepBy χ 5 2 hcol {0} (fun _ => 1) heir5) := by
  have e0 : stepBy χ 5 2 hcol {0} (fun _ => 1) heir5 0 = rule4By χ (heir5 0) (globalView hcol heir5 0) := by
    have h : stepBy χ 5 2 hcol {0} (fun _ => 1) heir5 0 = Program.flip 1 (rule4By χ (Program.flip 1 (heir5 0))
        ((globalView hcol heir5 0).image fun o => (Program.flip 1 o.1, o.2))) := ite_eq_left (Set.mem_singleton _)
    rw [h, view_flip (Or.inl rfl)]
    simp only [Distinct.flip_id]
  have ei : ∀ i, i ≠ 0 → stepBy χ 5 2 hcol {0} (fun _ => 1) heir5 i = heir5 i := fun i hi => ite_eq_right hi
  have key := end_leaves_by (q := heir5) (col := hcol) (a := 0) (b := 1) (j := 2) χ (by simp [heir5]) heir5_cols.1
    heir5_cols.2.1 (by decide) (heir5_sees (by decide) (by decide))
    (fun l h0 h1 hs => ⟨(heir5_cols.2.2 l h0 h1).trans_eq (by simp [heir5]),
      heir5_places.1 l fun e => heir5_hidden (e ▸ hs)⟩)
    (by decide) (heir5_sees (by decide) (by decide))
    (by rw [heir5_unit]; simp [heir5, polar])
    ⟨1, 2, by decide, by decide, heir5_sees (by decide) (by decide), heir5_sees (by decide) (by decide), by decide⟩
  rw [← e0, heir5_circ] at key
  obtain ⟨k1, k2⟩ := key
  have k2 : stepBy χ 5 2 hcol {0} (fun _ => 1) heir5 0 1 < 0 := k2.trans_eq (by simp [heir5])
  refine ⟨k2, ?_⟩
  have h10 : heir5 1 0 = 1 := by simp [heir5]
  have h11 : heir5 1 1 = 0 := by simp [heir5]
  have hx : ∀ i, stepBy χ 5 2 hcol {0} (fun _ => 1) heir5 i 0 ≤ 1 := fun i => by
    by_cases hi : i = 0
    · rw [hi]; nlinarith [sq_nonneg (stepBy χ 5 2 hcol {0} (fun _ => 1) heir5 0 1)]
    · rw [ei i hi]
      by_cases h1 : i = 1
      · rw [h1, h10]
      · exact ((heir5_cols.2.1 i h1).trans_eq h10).le
  have hy : ∀ i, i ≠ 1 → stepBy χ 5 2 hcol {0} (fun _ => 1) heir5 i 1 < 0 := fun i h1 => by
    by_cases hi : i = 0
    · rw [hi]; exact k2
    · rw [ei i hi]; exact heir5_cols.2.2 i hi h1
  have e1 := ei 1 (by decide)
  rintro ⟨a, b, ⟨h1, h2⟩, h3⟩
  have hb : b = 1 := by
    by_contra hb
    by_cases ha : a = 1
    · rw [ha, e1, h10] at h1; exact absurd (hx b) (not_le.2 h1)
    · have := (h2 1 (Ne.symm ha) (Ne.symm hb)).2
      rw [e1, h10] at this; exact absurd (hx b) (not_le.2 this)
  have ha : a ≠ 1 := fun ha => by rw [ha, hb] at h1; exact lt_irrefl _ h1
  rw [hb, e1, h11] at h3
  exact (hy a ha).ne h3

/-- **The same for the fourth revision itself.** -/
theorem level_lost_revStep4 : ∃ (n m : ℕ) (col : Fin n → Fin m) (p : Config n), Twice col ∧ Function.Injective p ∧ Level p ∧
    ∃ (σ : Set (Fin n)) (s : Fin n → ℝ), (∀ i, s i = 1 ∨ s i = -1) ∧ ¬ Level (revStep4 n m col σ s p) :=
  ⟨5, 2, hcol, heir5, hcol_twice, heir5_injective, heir5_level, {0}, fun _ => 1, fun _ => Or.inl rfl, by
    rw [← stepBy_chooseTwo]; exact (heir5_leaves chooseTwo).2⟩

end Leave

end

end MobilityMatters.Survey.Separation.Opaque.FourRise
