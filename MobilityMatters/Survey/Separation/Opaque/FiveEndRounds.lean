module

public import MobilityMatters.Survey.Separation.Opaque.FiveBothOnCircle
public import MobilityMatters.Survey.Separation.Opaque.FiveFourWhole

@[expose] public section


/-!
# Separation of opaque robots in SSYNC, fifth revision: five robots, the moves of the end `e`

Hub task #7341 (item 1 of the list in `Opaque/FiveBothOnCircle.lean`, #7332), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`,
#7046), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the ends that go inside belong
to Lemma 3, pp. 18-19).  **All three items of the task are proved for five robots.  While `f` is alone on top, the end `e` moves in at most 2 rounds,
the robots between the ends in at most 9, and some robot in at most 11.  Within 3 epochs `f` and `e` are level and above all others.**  No survey row is booked.

`f` is on top: all others are strictly lower and strictly further on the side `o` (`FivePairRoundsTop`).  `e` is the outermost robot of the side `o`.  The
robots between the ends are the other three.  `fiveEndRoundsHigh p f e` is the set of those that are strictly higher than `e`.  `Pair o p e f`: `e` and `f` are
the two ends, level, and all others are lower.  The bounds do not depend on the choice `χ`, the colours or the schedule.

| source | Lean name | status |
|---|---|---|
| an end with somebody above it goes at least as high as every robot that it sees | `fiveEndRounds_see` | PROVED for every `n`, hypotheses: distinct places, not all in one column, `o = 1` or `-1`, frames `1` or `-1`, the end is active, somebody is higher |
| an active end `e` moves | `fiveEndRounds_active` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, `o`, `f` on top |
| **item (1): when `e` moves with `f` still on top, and where it lands** | `fiveEndRounds_end` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, `o`, `f` on top before and after the round, `e` moves |
| **item (1): the robot between the ends that moves lands below `e`, and what it sees if somebody is higher than `e`** | `fiveEndRounds_mover` | PROVED, hypotheses: `Chooser χ`, `n = 5`, distinct places, `o`, `f` on top, frames `1` or `-1`, the robot moves |
| **item (1): the set of the higher robots does not grow, its robots rest, and each move of `e` makes it smaller** | `fiveEndRoundsHigh`, `fiveEndRounds_high`, `fiveEndRounds_drop` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 5`, `o`, `f` on top before and after the round |
| **item (2): `e` moves in at most 2 rounds** | `fiveEndRounds_three`, `fiveEndRounds_two` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 5`, `o`, `f` on top in all these rounds and after the last one; that 2 is reached is not proved, only seen in the search |
| while somebody between the ends is higher than `e`, at most one round with a move of a robot between the ends | `FiveEndRoundsQuiet`, `fiveEndRounds_calm`, `fiveEndRounds_early` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 5`, `o`, `f` on top and the set not empty in all these rounds |
| **item (3): the robots between the ends move in at most 9 rounds** | `fiveEndRounds_count` | PROVED, hypotheses: as for item (2); that 9 is reached is not claimed |
| **item (3): some robot moves in at most 11 rounds** | `fiveEndRounds_all` | PROVED, hypotheses: as for item (2); that 11 is reached is not claimed |
| **item (3): what comes after this phase: `f` and `e` level and above all others, within 3 epochs** | `fiveEndRounds_over` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 5`, `o`, `f` on top at the round `t` |
| the same bounds for six robots or more | no name | OPEN |
| the other open statements | `Leaves5`, `Wides5`, `Quiet5`, `FlagBack5`, `Lifts5`, `Relays5`, `Answers5` | `FlagBack5` is FALSE (`FiveFlagFive.fiveFlagFive_not`); the others OPEN; not used |
| the bound on the moves of the ends | `RevisedFive.Widenings5` | FALSE (`SixGoalEndsThree.sixGoalEndsThree_widenings`, #7859, `92a5cb2ad`: for every `k`, `¬ Widenings5 k`, no hypothesis; one constructed `Chooser χ` at `n = 6`, start depending on `K`); not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

`Run` is a fair SSYNC run with distinct positions and every colour on two robots; it is a hypothesis, not a result.

## The argument

* `f` is higher than `e`, so an active `e` always has somebody above it, and it moves.  It goes to the highest level in sight.  If it saw `f`, it would come to
  the level of `f`, and the phase would be over.  Otherwise it lands on the level of a robot between the ends that was higher than `e`.
* A robot between the ends that moves is not higher than `e` and lands below `e`.  So nobody joins the set of the higher robots, these robots rest, and each move
  of `e` takes at least one of them out.  There are at most three.
* A third move of `e` would need three higher robots, and one leaves the set each time.  In the first of the three rounds every robot that `e` sees is at most as
  high as its new place, so `e` sees only the robot that leaves.  Then all three and `f` are on one line with `e`.  After the move `e` is above
  this line and further out, and none of the other two is between `e` and `f`.  So `e` sees `f`.
* If a robot between the ends moves while some `h` is higher than `e`, the fifth robot is level with `e`.  After the move the two others see `h`, and
  they rest until `e` moves.  By then nobody is higher than `e`.
* When nobody is higher than `e`, the next move of `e` ends the phase.  So `e` rests until then, and `FiveBothOnCircle.fiveBothOnCircle_count` gives 8 rounds.
  Together this gives 9, in place of the `9 K + 8` of `fiveBothOnCircle_ends`.
* After the phase `fiveFourWhole_climb` (`Opaque/FiveFourWhole.lean`) applies to the new pair: with two colours or more nobody is on an heir place.

## The search before the proof

Scratch programs in Python, about 5 CPU-minutes, in the notes of #7341 (not in the repository); 1500 bits, not symbolic.  All starts were planted: distinct
places with every colour on two robots, none an idle state, and none shown to arise after a departure.  In 246112 starts `e` moved in at most one round of the phase.  In
78383 starts aimed at a second hiding it moved in two rounds 78374 times, and never in three.  77 runs were not over after 80 rounds; all others ended with `f` and `e` level.
As a control, 1216 of 1216 whole runs with four and five robots ended separated.  This is evidence, no proof, and no theorem uses it.

## What is left, as a flat list

1. Six robots or more: there a robot can see two level robots that are both higher than `e` (by hand), so `fiveEndRounds_mover` has no direct counterpart.
2. `Leaves5`: how often an end goes inside, over all pairs.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveEndRounds

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.ThreeGrid (unwarp_warp unwarp_lt warp_bounds side_bend)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveLonely
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun
open MobilityMatters.Survey.Separation.Opaque.FiveCircleMoves
open MobilityMatters.Survey.Separation.Opaque.FiveManyCircle
open MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind
open MobilityMatters.Survey.Separation.Opaque.FiveBothOnCircle
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole

noncomputable section

open Classical

/-! ## The robots between the ends that are higher than `e` -/

section Round

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {e f j : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- The robots other than `f` that are strictly higher than `e`. -/
def fiveEndRoundsHigh (p : Config n) (f e : Fin n) : Finset (Fin n) := Finset.univ.filter fun i => i ≠ f ∧ p e 1 < p i 1

theorem fiveEndRounds_mem {i : Fin n} : i ∈ fiveEndRoundsHigh p f e ↔ i ≠ f ∧ p e 1 < p i 1 := by simp [fiveEndRoundsHigh]

theorem fiveEndRounds_card (hn : n = 5) (ef : e ≠ f) : (fiveEndRoundsHigh p f e).card ≤ 3 := by
  have h : fiveEndRoundsHigh p f e ⊆ (Finset.univ.erase f).erase e := fun i hi => by
    obtain ⟨h1, h2⟩ := fiveEndRounds_mem.1 hi
    exact Finset.mem_erase.2 ⟨fun h => by rw [h] at h2; exact lt_irrefl _ h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ _⟩⟩
  have := Finset.card_le_card h
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ef, Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin] at this
  omega

/-- **An end with somebody above it goes at least as high as every robot that it sees**, for every `n`. -/
theorem fiveEndRounds_see (hp : Function.Injective p) (hb : Broad p) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hσ : e ∈ τ) (hov : Over p e) {i : Fin n} (hi : i ≠ e) (si : SeesOpaque p e i) : p i 1 ≤ step5 χ n m col τ s p e 1 := by
  obtain ⟨-, e1⟩ := fiveInside_turn (χ := χ) (m := m) (col := col) hp hb ho he hs hσ
  have hq := fl_inj (hs e) hp
  have hm : fl (s e) p i ∈ insert (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) :=
    Finset.mem_insert_of_mem (mem_vis.2 ⟨i, hi, (sees_flip (hs e) p e i).2 si, rfl⟩)
  have h2 := Distinct.le_highOf hm fun y : P => y 1
  simp only [flip_one'] at h2
  obtain ⟨l, hl⟩ := hov
  obtain ⟨y, hy, t, t0, -, -, e2⟩ := ray_vis (col := col) hq (i := e) (r := l) fun h => by rw [h] at hl; exact lt_irrefl _ hl
  have hy1 : fl (s e) p e 1 < y 1 := by
    simp only [flip_one'] at e2 ⊢
    have := mul_pos t0 (sub_pos.2 hl)
    linarith
  rw [e1, flip_one']
  unfold endRule5
  rw [ite_eq_right fun h => absurd (h.2 y hy) (not_le.2 hy1)]
  split_ifs
  · exact h2
  · exact h2

/-- **The robot that moves while `f` is alone on top** (five robots): it is not higher than `e`, and it ends below `e`.  If a robot `h` is higher than `e`, the
fifth robot `x` is level with `e`, and either `x` hides `h` from the robot, whose move leaves this line, or the robot is on the level of `x` and `e` too. -/
theorem fiveEndRounds_mover (hχ : Chooser χ) (hn : n = 5) (hp : Function.Injective p) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o p f)
    (hE : Outer o p e) (hs : ∀ i, s i = 1 ∨ s i = -1) (jf : j ≠ f) (je : j ≠ e) (hj : step5 χ n m col τ s p j ≠ p j) :
    p j 1 ≤ p e 1 ∧ step5 χ n m col τ s p j 1 < p e 1 ∧
      ∀ h, h ≠ f → p e 1 < p h 1 → ∃ x, (x ≠ f ∧ x ≠ e ∧ x ≠ j ∧ x ≠ h ∧ h ≠ j) ∧ (∀ i, i = f ∨ i = e ∨ i = j ∨ i = x ∨ i = h) ∧
        p x 1 = p e 1 ∧ o * p x 0 < o * step5 χ n m col τ s p j 0 ∧
        ((p j 1 < p e 1 ∧ (∀ i, i ≠ j → SeesOpaque p j i → i = x ∨ i = e) ∧ StageInside.Between p j x h ∧
          turn (p x) (p j) (step5 χ n m col τ s p j) ≠ 0) ∨ (p j 1 = p e 1 ∧ o * p x 0 ≤ o * p h 0)) := by
  have jO : ¬ Outer o p j := fun h => je (outer_unique h hE)
  obtain ⟨n1, n2⟩ := fiveManyCircle_inner ho H jf jO
  have hb := fivePairRounds_blind hp ho H hs n1 n2 jf hj
  have ej := hE.le j
  have xj := H.out j jf
  have yj := H.low j jf
  have ef : e ≠ f := fun h => by rw [h] at ej; linarith
  obtain ⟨k, kj, kf, ⟨t, t0, t1, k0, k1⟩, sk⟩ := StageInside.nearest hp hb
  have kx : o * p k 0 = o * p j 0 + t * (o * p f 0 - o * p j 0) := by rw [k0]; ring
  have kl : o * p k 0 < o * p j 0 := by nlinarith [mul_pos t0 (sub_pos.2 xj)]
  have kh : p j 1 < p k 1 := by nlinarith [mul_pos t0 (sub_pos.2 yj)]
  have ke : k ≠ e := fun h => by rw [h] at kl; linarith
  obtain ⟨w, hw⟩ : ∃ w, w ∉ ({f, e, j, k} : Finset (Fin n)) := by
    by_contra h
    push Not at h
    have h2 := Finset.card_le_card (fun i _ => h i : (Finset.univ : Finset (Fin n)) ⊆ {f, e, j, k})
    rw [Finset.card_univ, Fintype.card_fin] at h2
    have := h2.trans Finset.card_le_four
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  obtain ⟨wf, we, wj, wk⟩ : w ≠ f ∧ w ≠ e ∧ w ≠ j ∧ w ≠ k := hw
  have all : ∀ i, i = f ∨ i = e ∨ i = j ∨ i = k ∨ i = w := by
    by_contra hno
    push Not at hno
    obtain ⟨i, i1, i2, i3, i4, i5⟩ := hno
    have h6 : ({i, f, e, j, k, w} : Finset (Fin n)).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨i1, i2, i3, i4, i5⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ef.symm, jf.symm, kf.symm, wf.symm⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨je.symm, ke.symm, we.symm⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨kj.symm, wj.symm⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact wk.symm), Finset.card_singleton]
    have := Finset.card_le_univ ({i, f, e, j, k, w} : Finset (Fin n))
    rw [h6, Fintype.card_fin] at this
    omega
  obtain ⟨a, b, aj, bj, sa, sb, hl, hle, hab, ⟨hja, -⟩, hx, hlev, hlow⟩ := fiveSingleBlind_open (col := col) (τ := τ) hχ hp ho H hs jf jO hj
  have hview := fun v (B : FiveSingleBlindBase p e f a v j) cx cy => fiveBothOnCircle_view (col := col) (τ := τ) hχ hp ho H hE hs B cx cy hj
  generalize step5 χ n m col τ s p j = x at hlev hlow hview ⊢
  have af : a ≠ f := fun h => hb (h ▸ sa)
  have bf : b ≠ f := fun h => hb (h ▸ sb)
  have ae : a ≠ e := fun h => by have := hE.le b; rw [h] at hab; linarith
  have ab : a ≠ b := fun h => by rw [h] at hab; exact lt_irrefl _ hab
  -- `e` is not strictly between `j` and another robot
  have eno : ∀ {u : ℝ} {v : Fin n}, p j 1 ≤ p e 1 → 0 < u → u < 1 → p e 0 = p j 0 + u * (p v 0 - p j 0) → False := fun {u v} h1 u0 u1 l0 => by
    have g : o * p e 0 = o * p j 0 + u * (o * p v 0 - o * p j 0) := by rw [l0]; ring
    have h2 : o * p j 0 < o * p e 0 := by
      rcases hE j je with h | ⟨-, h⟩
      · exact h
      · linarith
    nlinarith [mul_pos (sub_pos.2 u1) (sub_pos.2 h2), mul_nonneg u0.le (sub_nonneg.2 (hE.le v))]
  by_cases be : b = e
  · subst be
    obtain ⟨v, vf, vb, vj, va, all', hkv⟩ : ∃ v, v ≠ f ∧ v ≠ b ∧ v ≠ j ∧ v ≠ a ∧ (∀ i, i = f ∨ i = b ∨ i = a ∨ i = v ∨ i = j) ∧ (k = a ∨ k = v) := by
      rcases all a with h | h | h | h | h
      · exact absurd h af
      · exact absurd h ae
      · exact absurd h aj
      · exact ⟨w, wf, we, wj, h ▸ wk, fun i => by rcases all i with g | g | g | g | g <;> simp [g, h], Or.inl h.symm⟩
      · exact ⟨k, kf, ke, kj, h ▸ Ne.symm wk, fun i => by rcases all i with g | g | g | g | g <;> simp [g, h], Or.inr rfl⟩
    refine ⟨hl ▸ hle, ?_, fun h hf hh => ?_⟩
    · rcases hle.lt_or_eq with hlt | heq
      · rw [← hl]
        obtain ⟨g1, g2, g3⟩ := hlow hlt
        by_cases sv : SeesOpaque p j v
        · have lv := g1 v vj sv va vb
          by_cases hc : OnCirc (p a) (p b) (p j) ∧ OnCirc (p a) (p b) (p v)
          · have h1 := (hview v ⟨af, ae, vf, vb, jf, je, va.symm, aj, vj, all', hl, lv, hlt⟩ hc.2 hc.1).2.1
            have hr : 0 < radius (p a) (p b) := by
              unfold radius
              have : p b 0 - p a 0 ≠ 0 := fun h => by rw [show p a 0 = p b 0 by linarith] at hab; exact lt_irrefl _ hab
              have := abs_pos.2 this
              linarith
            simp only [fiveBothOnCircleAt, Program.unit] at h1
            have h2 : (x 1 - p a 1) / radius (p a) (p b) < 0 := by linarith
            have h3 := (div_lt_iff₀ hr).1 h2
            linarith
          · refine (g3 v vj sv lv (fun i i1 i2 => ?_) fun h1 h2 => hc ⟨h1, h2⟩).low
            rcases all' i with h | h | h | h | h
            · exact absurd (h ▸ i2) hb
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
            · exact absurd h i1
        · refine (g2 fun i i1 i2 => ?_).1
          rcases all' i with h | h | h | h | h
          · exact absurd (h ▸ i2) hb
          · exact Or.inr h
          · exact Or.inl h
          · exact absurd (h ▸ i2) sv
          · exact absurd h i1
      · have := (hlev heq).1; linarith
    · have hv : h = v := by
        rcases all' h with g | g | g | g | g
        · exact absurd g hf
        · rw [g] at hh; exact absurd hh (lt_irrefl _)
        · rw [g] at hh; linarith
        · exact g
        · rw [g] at hh; linarith
      subst hv
      refine ⟨a, ⟨af, ae, aj, va.symm, vj⟩, fun i => by rcases all' i with g | g | g | g | g <;> simp [g], hl, ?_⟩
      rcases hle.lt_or_eq with hlt | heq
      · obtain ⟨g1, g2, -⟩ := hlow hlt
        have sv : ¬ SeesOpaque p j h := fun sv => by have := g1 h vj sv va vb; linarith
        have only : ∀ i, i ≠ j → SeesOpaque p j i → i = a ∨ i = b := fun i i1 i2 => by
          rcases all' i with g | g | g | g | g
          · exact absurd (g ▸ i2) hb
          · exact Or.inr g
          · exact Or.inl g
          · exact absurd (g ▸ i2) sv
          · exact absurd g i1
        obtain ⟨-, g3, -, g4⟩ := g2 only
        refine ⟨g3, Or.inl ⟨hl ▸ hlt, only, ?_, g4⟩⟩
        obtain ⟨l, lj, lh, ⟨u, u0, u1, l0, l1⟩, sl⟩ := StageInside.nearest hp sv
        rcases only l lj sl with g | g
        · exact g ▸ ⟨u, u0, u1, l0, l1⟩
        · exact absurd (g ▸ l0) (eno (hl ▸ hle) u0 u1)
      · have hk : k = h := by
          rcases hkv with g | g
          · rw [g] at kh; linarith
          · exact g
        have c0 : p a 0 ≠ p j 0 := fun h => aj (hp (by ext i; fin_cases i; exacts [h, heq.symm]))
        have c1 := (hlev heq).2 a aj sa c0
        refine ⟨?_, Or.inr ⟨by rw [heq, hl], (hx h vj (hk ▸ sk)).1.1⟩⟩
        rcases ho with rfl | rfl
        · rw [abs_sub_comm (p a 0), abs_of_nonneg (by linarith : (0 : ℝ) ≤ p j 0 - p a 0)] at c1
          have := (abs_lt.1 c1).1; linarith
        · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ p a 0 - p j 0)] at c1
          have := (abs_lt.1 c1).2; linarith
  · -- the robot does not see `e`
    have hkab : k = a ∨ k = b := by
      rcases all a with h | h | h | h | h
      · exact absurd h af
      · exact absurd h ae
      · exact absurd h aj
      · exact Or.inl h.symm
      · rcases all b with h' | h' | h' | h' | h'
        · exact absurd h' bf
        · exact absurd h' be
        · exact absurd h' bj
        · exact Or.inr h'.symm
        · exact absurd (h.trans h'.symm) ab
    have all' : ∀ i, i = f ∨ i = e ∨ i = j ∨ i = a ∨ i = b := fun i => by
      rcases all a with h | h | h | h | h
      · exact absurd h af
      · exact absurd h ae
      · exact absurd h aj
      all_goals
        rcases all b with h' | h' | h' | h' | h'
        · exact absurd h' bf
        · exact absurd h' be
        · exact absurd h' bj
        all_goals first
          | exact absurd (h.trans h'.symm) ab
          | (rw [h, h']; rcases all i with g | g | g | g | g <;> simp [g])
    have hlt : p j 1 < p a 1 := by rcases hkab with h | h <;> rw [h] at kh <;> linarith
    have se : ¬ SeesOpaque p j e := fun se => by
      obtain ⟨⟨-, h1⟩, -, h2⟩ := hx e je.symm se
      rcases hE b be with h | ⟨h, h'⟩
      · linarith
      · have := h2 h.symm; linarith
    have only : ∀ i, i ≠ j → SeesOpaque p j i → i = a ∨ i = b := fun i i1 i2 => by
      rcases all' i with h | h | h | h
      · exact absurd (h ▸ i2) hb
      · exact absurd (h ▸ i2) se
      · exact absurd h i1
      · exact h
    have hae : p a 1 < p e 1 := by
      obtain ⟨l, lj, le, ⟨u, u0, u1, l0, l1⟩, sl⟩ := StageInside.nearest hp se
      have : p l 1 = p a 1 := by
        rcases only l lj sl with h | h <;> rw [h]
        exact hl.symm
      by_contra hno
      nlinarith [mul_pos (sub_pos.2 u1) (sub_pos.2 hlt), mul_nonneg u0.le (sub_nonneg.2 (not_lt.1 hno))]
    refine ⟨by linarith, by have := ((hlow hlt).2.1 only).1; linarith, fun h hf hh => ?_⟩
    exfalso
    rcases all' h with g | g | g | g | g
    · exact hf g
    all_goals rw [g] at hh; linarith

end Round

/-! ## One round -/

section Rounds

variable {n m : ℕ} {col : Fin n → Fin m} {o : ℝ} {e f i j : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {r t T : ℕ}

theorem fiveEndRounds_ne (hr : Run (step5 χ) col σ c) (H : FivePairRoundsTop o (c r) f) (hE : Outer o (c r) e) : e ≠ f := fun h => by
  obtain ⟨j, hj, -⟩ := hr.twice f
  have h1 := H.out j hj
  have h2 := hE.le j
  rw [h] at h2; linarith

/-- An active end moves, while `f` is alone on top, for every `n`. -/
theorem fiveEndRounds_active (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c r) f)
    (hE : Outer o (c r) e) (hσ : e ∈ σ r) : c (r + 1) e ≠ c r e := fun h => by
  have ef := fiveEndRounds_ne hr H hE
  have := ((run_rounds hχ hr r).climb o e ho (fivePairRounds_broad ho H ef) hE hσ ⟨f, H.low e ef⟩).1
  rw [h] at this; exact lt_irrefl _ this

/-- **Item (1): a move of the end `e` after which `f` is still alone on top**, for every `n`: `e` did not see `f`; it goes outwards and up to the level of
a robot `h` that is no end, and at least as high as every robot that it saw. -/
theorem fiveEndRounds_end (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c r) f)
    (H' : FivePairRoundsTop o (c (r + 1)) f) (hE : Outer o (c r) e) (he : c (r + 1) e ≠ c r e) :
    ¬ SeesOpaque (c r) e f ∧ o * c r e 0 < o * c (r + 1) e 0 ∧ c r e 1 < c (r + 1) e 1 ∧
      (∃ h, h ≠ f ∧ c r e 1 < c r h 1 ∧ c (r + 1) e 1 = c r h 1) ∧ ∀ i, i ≠ e → SeesOpaque (c r) e i → c r i 1 ≤ c (r + 1) e 1 := by
  have ef := fiveEndRounds_ne hr H hE
  have hb := fivePairRounds_broad ho H ef
  have hσ : e ∈ σ r := by by_contra h; exact he ((run_rounds hχ hr r).idle e h)
  have hov : Over (c r) e := ⟨f, H.low e ef⟩
  obtain ⟨h1, ⟨h, h2, h3⟩, -⟩ := (run_rounds hχ hr r).climb o e ho hb hE hσ hov
  have hf := (fiveManyCircle_ends hχ hr ho H hE).1
  have hlow := H'.low e ef
  have see : ∀ i, i ≠ e → SeesOpaque (c r) e i → c r i 1 ≤ c (r + 1) e 1 := fun i i1 i2 => by
    obtain ⟨s, hs, es⟩ := hr.step r
    rw [es]; exact fiveEndRounds_see (hr.inj r) hb ho hE hs hσ hov i1 i2
  refine ⟨fun g => ?_, h1, by rw [h3]; exact h2, ⟨h, fun g => ?_, h2, h3⟩, see⟩
  · have := see f ef.symm g; rw [hf] at hlow; linarith
  · rw [g, ← hf] at h3; linarith

/-- The end never goes inwards or down while `f` is alone on top. -/
theorem fiveEndRounds_up (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c r) f)
    (H' : FivePairRoundsTop o (c (r + 1)) f) (hE : Outer o (c r) e) : o * c r e 0 ≤ o * c (r + 1) e 0 ∧ c r e 1 ≤ c (r + 1) e 1 := by
  by_cases he : c (r + 1) e = c r e
  · rw [he]; exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨-, h1, h2, -⟩ := fiveEndRounds_end hχ hr ho H H' hE he
    exact ⟨h1.le, h2.le⟩

/-- **Item (1): the set of the robots that are higher than `e` does not grow, and its robots rest** (five robots). -/
theorem fiveEndRounds_high (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c r) f)
    (H' : FivePairRoundsTop o (c (r + 1)) f) (hE : Outer o (c r) e) (hi : i ∈ fiveEndRoundsHigh (c (r + 1)) f e) :
    i ∈ fiveEndRoundsHigh (c r) f e ∧ c (r + 1) i = c r i := by
  obtain ⟨i1, i2⟩ := fiveEndRounds_mem.1 hi
  have hu := (fiveEndRounds_up hχ hr ho H H' hE).2
  have ie : i ≠ e := fun h => by rw [h] at i2; exact lt_irrefl _ i2
  have hs : c (r + 1) i = c r i := by
    by_contra h
    obtain ⟨s, hs, es⟩ := hr.step r
    have h' := h
    rw [es] at h'
    have := (fiveEndRounds_mover hχ hn (hr.inj r) ho H hE hs i1 ie h').2.1
    rw [← es] at this; linarith
  exact ⟨fiveEndRounds_mem.2 ⟨i1, by rw [← hs]; linarith⟩, hs⟩

/-- **Item (1): a move of `e` takes a robot out of this set** (five robots). -/
theorem fiveEndRounds_drop (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c r) f)
    (H' : FivePairRoundsTop o (c (r + 1)) f) (hE : Outer o (c r) e) (he : c (r + 1) e ≠ c r e) :
    (fiveEndRoundsHigh (c (r + 1)) f e).card < (fiveEndRoundsHigh (c r) f e).card := by
  obtain ⟨-, -, -, ⟨h, h1, h2, h3⟩, -⟩ := fiveEndRounds_end hχ hr ho H H' hE he
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i hi => (fiveEndRounds_high hχ hr hn ho H H' hE hi).1).2
    ⟨h, fiveEndRounds_mem.2 ⟨h1, h2⟩, fun g => ?_⟩)
  have g1 := (fiveEndRounds_high hχ hr hn ho H H' hE g).2
  have g2 := (fiveEndRounds_mem.1 g).2
  rw [g1, h3] at g2; exact lt_irrefl _ g2

/-! ## From one round to later ones -/

theorem fiveEndRounds_outer (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (hE : Outer o (c t) e) (htT : t ≤ T)
    (H : ∀ k, t ≤ k → k < T → FivePairRoundsTop o (c k) f) : Outer o (c T) e := by
  induction T, htT using Nat.le_induction with
  | base => exact hE
  | succ T hT ih => exact (fiveManyCircle_ends hχ hr ho (H T hT (by omega)) (ih fun k a b => H k a (by omega))).2

theorem fiveEndRounds_later (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (hE : Outer o (c t) e) (htT : t ≤ T)
    (H : ∀ k, t ≤ k → k ≤ T → FivePairRoundsTop o (c k) f) : c T f = c t f ∧ o * c t e 0 ≤ o * c T e 0 ∧ c t e 1 ≤ c T e 1 ∧
      ∀ i, i ∈ fiveEndRoundsHigh (c T) f e → i ∈ fiveEndRoundsHigh (c t) f e ∧ c T i = c t i := by
  induction T, htT using Nat.le_induction with
  | base => exact ⟨rfl, le_rfl, le_rfl, fun i hi => ⟨hi, rfl⟩⟩
  | succ T hT ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih fun k a b => H k a (by omega)
    have HT := H T hT (by omega)
    have HT' := H (T + 1) (by omega) le_rfl
    have hE' := fiveEndRounds_outer hχ hr ho hE hT fun k a b => H k a (by omega)
    obtain ⟨u1, u2⟩ := fiveEndRounds_up hχ hr ho HT HT' hE'
    refine ⟨(fiveManyCircle_ends hχ hr ho HT hE').1.trans h1, h2.trans u1, h3.trans u2, fun i hi => ?_⟩
    obtain ⟨a, b⟩ := fiveEndRounds_high hχ hr hn ho HT HT' hE' hi
    exact ⟨(h4 i a).1, b.trans (h4 i a).2⟩

/-- `d` is on the line from `(E, Y)` to `F`; then it is not between `F` and a place that is further out and higher than `(E, Y)`. -/
theorem fiveEndRounds_line {ex ey gx gy fx fy l u : ℝ} (h1 : fx < ex) (h2 : ex < gx) (h3 : ey < gy) (h4 : gy < fy) (u1 : u < 1)
    (a : ex + l * (fx - ex) = gx + u * (fx - gx)) (b : ey + l * (fy - ey) = gy + u * (fy - gy)) : False := by
  have a' : (1 - l) * (ex - fx) = (1 - u) * (gx - fx) := by linarith
  have b' : (1 - l) * (fy - ey) = (1 - u) * (fy - gy) := by linarith
  have h : (1 - u) * ((gx - fx) * (fy - ey) - (fy - gy) * (ex - fx)) = 0 := by linear_combination (fy - ey) * a' * (-1) + (ex - fx) * b'
  have : 0 < (gx - fx) * (fy - ey) - (fy - gy) * (ex - fx) := by
    nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 (h3.trans h4)), mul_pos (sub_pos.2 h3) (sub_pos.2 h1)]
  have := mul_pos (sub_pos.2 u1) this
  linarith

/-- **Item (2): `e` does not move three times while `f` is alone on top** (five robots). -/
theorem fiveEndRounds_three (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) {r1 r2 r3 : ℕ} (h12 : r1 < r2) (h23 : r2 < r3)
    (H : ∀ k, r1 ≤ k → k ≤ r3 + 1 → FivePairRoundsTop o (c k) f) (hE : Outer o (c r1) e) (m1 : c (r1 + 1) e ≠ c r1 e) (m2 : c (r2 + 1) e ≠ c r2 e)
    (m3 : c (r3 + 1) e ≠ c r3 e) : False := by
  have out := fun k (a : r1 ≤ k) (b : k ≤ r3 + 1) => fiveEndRounds_outer hχ hr ho hE a fun l a' b' => H l a' (by omega)
  have H1 := H r1 le_rfl (by omega)
  have H1' := H (r1 + 1) (by omega) (by omega)
  have H2 := H r2 (by omega) (by omega)
  have ef := fiveEndRounds_ne hr H1 hE
  have L12 := fiveEndRounds_later hχ hr hn ho (out (r1 + 1) (by omega) (by omega)) (show r1 + 1 ≤ r2 by omega) fun k a b => H k (by omega) (by omega)
  have L23 := fiveEndRounds_later hχ hr hn ho (out (r2 + 1) (by omega) (by omega)) (show r2 + 1 ≤ r3 by omega) fun k a b => H k (by omega) (by omega)
  have d1 := fiveEndRounds_drop hχ hr hn ho H1 H1' hE m1
  have d2 := fiveEndRounds_drop hχ hr hn ho H2 (H _ (by omega) (by omega)) (out r2 (by omega) (by omega)) m2
  have d3 := fiveEndRounds_drop hχ hr hn ho (H r3 (by omega) (by omega)) (H _ (by omega) le_rfl) (out r3 (by omega) (by omega)) m3
  have s12 := Finset.card_le_card fun i hi => (L12.2.2.2 i hi).1
  have s23 := Finset.card_le_card fun i hi => (L23.2.2.2 i hi).1
  have c3 := fiveEndRounds_card (p := c r1) hn ef
  obtain ⟨b1, x1, y1, -, see⟩ := fiveEndRounds_end hχ hr ho H1 H1' hE m1
  obtain ⟨b2, -⟩ := fiveEndRounds_end hχ hr ho H2 (H _ (by omega) (by omega)) (out r2 (by omega) (by omega)) m2
  -- only one robot leaves the set in the first of the three rounds
  have one : ∀ l l', l ∈ fiveEndRoundsHigh (c r1) f e → l' ∈ fiveEndRoundsHigh (c r1) f e → l ∉ fiveEndRoundsHigh (c (r1 + 1)) f e →
      l' ∉ fiveEndRoundsHigh (c (r1 + 1)) f e → l = l' := fun l l' a a' b b' => by
    by_contra hne
    have hsub : insert l (insert l' (fiveEndRoundsHigh (c (r1 + 1)) f e)) ⊆ fiveEndRoundsHigh (c r1) f e := fun i hi => by
      rcases Finset.mem_insert.1 hi with h | h
      · exact h ▸ a
      rcases Finset.mem_insert.1 h with h | h
      · exact h ▸ a'
      · exact (fiveEndRounds_high hχ hr hn ho H1 H1' hE h).1
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hne, b]), Finset.card_insert_of_notMem b'] at this
    omega
  -- the robot that hides a higher robot from `e` in the first round
  have hide : ∀ i, i ≠ e → c r1 e 1 < c r1 i 1 → ¬ SeesOpaque (c r1) e i → ∃ l u : _, 0 < u ∧ l ∈ fiveEndRoundsHigh (c r1) f e ∧
      l ∉ fiveEndRoundsHigh (c (r1 + 1)) f e ∧ c r1 l 0 = c r1 e 0 + u * (c r1 i 0 - c r1 e 0) ∧ c r1 l 1 = c r1 e 1 + u * (c r1 i 1 - c r1 e 1) :=
      fun i ie hi hs => by
    obtain ⟨l, le, -, ⟨u, u0, -, l0, l1⟩, sl⟩ := StageInside.nearest (hr.inj r1) hs
    have hl : c r1 e 1 < c r1 l 1 := by have := mul_pos u0 (sub_pos.2 hi); linarith
    refine ⟨l, u, u0, fiveEndRounds_mem.2 ⟨fun h => b1 (h ▸ sl), hl⟩, fun g => ?_, l0, l1⟩
    have g1 := (fiveEndRounds_high hχ hr hn ho H1 H1' hE g).2
    have g2 := (fiveEndRounds_mem.1 g).2
    have := see l le sl
    rw [g1] at g2; linarith
  obtain ⟨d, de, df, ⟨w, w0, w1, e0, e1⟩, -⟩ := StageInside.nearest (hr.inj r2) b2
  have hd : d ∈ fiveEndRoundsHigh (c r2) f e := fiveEndRounds_mem.2 ⟨df, by have := mul_pos w0 (sub_pos.2 (H2.low e ef)); linarith⟩
  obtain ⟨hd1, k1⟩ := L12.2.2.2 d hd
  obtain ⟨hd0, k0⟩ := fiveEndRounds_high hχ hr hn ho H1 H1' hE hd1
  have hf : c (r1 + 1) f = c r1 f := (fiveManyCircle_ends hχ hr ho H1 hE).1
  have hdn : ¬ SeesOpaque (c r1) e d := fun g => by
    have a := see d de g
    have b := (fiveEndRounds_mem.1 hd1).2
    rw [k0] at b; linarith
  obtain ⟨l, u, u0, a1, a2, a3, a4⟩ := hide d de (fiveEndRounds_mem.1 hd0).2 hdn
  obtain ⟨l', v, v0, b1', b2', b3, b4⟩ := hide f ef.symm (H1.low e ef) b1
  obtain rfl := one l l' a1 b1' a2 b2'
  have q0 : c r1 d 0 = c r1 e 0 + v / u * (c r1 f 0 - c r1 e 0) := by
    have : u * (c r1 d 0 - c r1 e 0) = v * (c r1 f 0 - c r1 e 0) := by linarith
    field_simp; linarith
  have q1 : c r1 d 1 = c r1 e 1 + v / u * (c r1 f 1 - c r1 e 1) := by
    have : u * (c r1 d 1 - c r1 e 1) = v * (c r1 f 1 - c r1 e 1) := by linarith
    field_simp; linarith
  rw [k1, k0, L12.1, hf] at e0 e1
  refine fiveEndRounds_line (ex := o * c r1 e 0) (ey := c r1 e 1) (gx := o * c r2 e 0) (gy := c r2 e 1) (fx := o * c r1 f 0) (fy := c r1 f 1)
    (l := v / u) (u := w) (H1.out e ef) (x1.trans_le L12.2.1) (y1.trans_le L12.2.2.1) ?_ w1 ?_ (q1.symm.trans e1)
  · have := H2.low e ef; rwa [L12.1, hf] at this
  · linear_combination o * (e0 - q0)

/-! ## The other robots while somebody between the ends is higher than `e` -/

/-- Every robot between the ends is higher than `e`, or it sees `f`, or it sees a robot that is higher than `e` and is itself lower than `e` or alone with
`e` on this level. -/
def FiveEndRoundsQuiet (o : ℝ) (p : Config n) (f : Fin n) : Prop := ∀ e j, Outer o p e → j ≠ f → j ≠ e → p e 1 < p j 1 ∨ SeesOpaque p j f ∨
  ∃ h, h ≠ f ∧ h ≠ j ∧ p e 1 < p h 1 ∧ SeesOpaque p j h ∧ (p j 1 < p e 1 ∨ ∀ i, i ≠ j → i ≠ e → p i 1 ≠ p e 1)

/-- In such a state no robot moves that is no end. -/
theorem fiveEndRounds_quiet (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c r) f)
    (hQ : FiveEndRoundsQuiet o (c r) f) : ¬ FiveInsideBusy c r := by
  rintro ⟨j, n1, n2, hj⟩
  obtain ⟨e, hE⟩ := exists_outer (hr.inj r) f ho
  have je : j ≠ e := fun h => by
    rw [h] at n1 n2; rcases ho with rfl | rfl
    exacts [n1 hE, n2 hE]
  have jf : j ≠ f := fun h => hj (h ▸ (fiveManyCircle_ends hχ hr ho H hE).1)
  have jO : ¬ Outer o (c r) j := fun h => je (outer_unique h hE)
  obtain ⟨s, hs, es⟩ := hr.step r
  have hj' := hj
  rw [es] at hj'
  obtain ⟨g1, -, g2⟩ := fiveEndRounds_mover hχ hn (hr.inj r) ho H hE hs jf je hj'
  rcases hQ e j hE jf je with h | h | ⟨h, hf, hhj, h1, h2, h3⟩
  · linarith
  · exact hj (fiveManyCircle_still hr ho H jf jO h)
  · obtain ⟨x, ⟨-, xe, xj, xh, -⟩, -, hx, -, ⟨a, b, -⟩ | ⟨a, -⟩⟩ := g2 h hf h1
    · rcases b h hhj h2 with g | g
      · exact xh g.symm
      · rw [g] at h1; exact lt_irrefl _ h1
    · rcases h3 with h3 | h3
      · linarith
      · exact h3 x xj xe hx

/-- **After a round in which such a robot `j` moves while somebody is higher than `e`, no such robot moves until `e` does**: the state is quiet.  And only one
robot is higher than `e`. -/
theorem fiveEndRounds_calm (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c r) f)
    (hE : Outer o (c r) e) (hB : FiveInsideBusy c r) (hh : (fiveEndRoundsHigh (c r) f e).Nonempty) :
    (fiveEndRoundsHigh (c r) f e).card ≤ 1 ∧ (c (r + 1) e = c r e → FiveEndRoundsQuiet o (c (r + 1)) f) := by
  obtain ⟨j, n1, n2, hj⟩ := hB
  obtain ⟨h, hh⟩ := hh
  obtain ⟨hf, h1⟩ := fiveEndRounds_mem.1 hh
  have je : j ≠ e := fun h => by
    rw [h] at n1 n2; rcases ho with rfl | rfl
    exacts [n1 hE, n2 hE]
  obtain ⟨hf', hE'⟩ := fiveManyCircle_ends hχ hr ho H hE
  have jf : j ≠ f := fun h => hj (h ▸ hf')
  have ef := fiveEndRounds_ne hr H hE
  obtain ⟨g1, g2, g3⟩ : c r j 1 ≤ c r e 1 ∧ c (r + 1) j 1 < c r e 1 ∧ ∃ x, (x ≠ f ∧ x ≠ e ∧ x ≠ j ∧ x ≠ h ∧ h ≠ j) ∧
      (∀ i, i = f ∨ i = e ∨ i = j ∨ i = x ∨ i = h) ∧ c r x 1 = c r e 1 ∧ o * c r x 0 < o * c (r + 1) j 0 ∧
        ((StageInside.Between (c r) j x h ∧ turn (c r x) (c r j) (c (r + 1) j) ≠ 0) ∨ o * c r x 0 ≤ o * c r h 0) := by
    obtain ⟨s, hs, es⟩ := hr.step r
    rw [es] at hj ⊢
    obtain ⟨g1, g2, g3⟩ := fiveEndRounds_mover hχ hn (hr.inj r) ho H hE hs jf je hj
    obtain ⟨x, a, b, d, d', g⟩ := g3 h hf h1
    exact ⟨g1, g2, x, a, b, d, d', g.imp (fun g => g.2.2) fun g => g.2⟩
  obtain ⟨x, ⟨xf, xe, xj, xh, hhj⟩, all, lx, ox, g⟩ := g3
  have he' : h ≠ e := fun g => by rw [g] at h1; exact lt_irrefl _ h1
  refine ⟨Finset.card_le_one.2 fun a ha b hb => ?_, fun he => ?_⟩
  · have key : ∀ a, a ∈ fiveEndRoundsHigh (c r) f e → a = h := fun a ha => by
      obtain ⟨a1, a2⟩ := fiveEndRounds_mem.1 ha
      rcases all a with g | g | g | g | g
      · exact absurd g a1
      · rw [g] at a2; exact absurd a2 (lt_irrefl _)
      · rw [g] at a2; linarith
      · rw [g] at a2; linarith
      · exact g
    rw [key a ha, key b hb]
  have rest : ∀ i, i ≠ j → c (r + 1) i = c r i := fun i ij => fiveSingleBlind_others hχ hr hn ho H hE he jf je hj ij
  have rx := rest x xj
  have rh := rest h hhj
  have hp := hr.inj (r + 1)
  -- neither `f` nor `e` hides `h`
  have nof : ∀ {i : Fin n} {u : ℝ}, i ≠ f → 0 < u → u < 1 → c (r + 1) f 1 ≠ c (r + 1) i 1 + u * (c (r + 1) h 1 - c (r + 1) i 1) :=
      fun {i u} hi u0 u1 l1 => by
    have a2 : c (r + 1) h 1 < c (r + 1) f 1 := by rw [rh, hf']; exact H.low h hf
    have a1 : c (r + 1) i 1 < c (r + 1) f 1 := by
      by_cases ij : i = j
      · rw [ij, hf']; linarith [H.low e ef]
      · rw [rest i ij, hf']; exact H.low i hi
    nlinarith [mul_pos (sub_pos.2 u1) (sub_pos.2 a1), mul_pos u0 (sub_pos.2 a2)]
  have noe : ∀ {i : Fin n} {u : ℝ}, i ≠ e → c (r + 1) i 1 ≤ c (r + 1) e 1 → 0 < u → u < 1 →
      c (r + 1) e 0 ≠ c (r + 1) i 0 + u * (c (r + 1) h 0 - c (r + 1) i 0) := fun {i u} hi hl u0 u1 l0 => by
    have a1 : o * c (r + 1) i 0 < o * c (r + 1) e 0 := by
      rcases hE' i hi with g | ⟨-, g⟩
      · exact g
      · linarith
    have a2 := hE'.le h
    have g : o * c (r + 1) e 0 = o * c (r + 1) i 0 + u * (o * c (r + 1) h 0 - o * c (r + 1) i 0) := by rw [l0]; ring
    nlinarith [mul_pos (sub_pos.2 u1) (sub_pos.2 a1), mul_nonneg u0.le (sub_nonneg.2 a2)]
  have sj : SeesOpaque (c (r + 1)) j h := by
    by_contra hno
    obtain ⟨l, lj, lh, ⟨u, u0, u1, l0, l1⟩, -⟩ := StageInside.nearest hp hno
    rcases all l with q | q | q | q | q
    · exact nof jf u0 u1 (q ▸ l1)
    · exact noe je (by rw [he]; exact g2.le) u0 u1 (q ▸ l0)
    · exact lj q
    · rw [q, rx, rh] at l0 l1
      rcases g with ⟨⟨v, v0, v1, k0, k1⟩, g⟩ | g
      · have a0 : (1 - v) * (c r j 0 - c r x 0) = -v * (c r h 0 - c r x 0) := by linarith
        have a1 : (1 - v) * (c r j 1 - c r x 1) = -v * (c r h 1 - c r x 1) := by linarith
        have b0 : (1 - u) * (c (r + 1) j 0 - c r x 0) = -u * (c r h 0 - c r x 0) := by linarith
        have b1 : (1 - u) * (c (r + 1) j 1 - c r x 1) = -u * (c r h 1 - c r x 1) := by linarith
        have q : (1 - v) * (1 - u) * turn (c r x) (c r j) (c (r + 1) j) =
            ((1 - v) * (c r j 0 - c r x 0)) * ((1 - u) * (c (r + 1) j 1 - c r x 1)) -
              ((1 - v) * (c r j 1 - c r x 1)) * ((1 - u) * (c (r + 1) j 0 - c r x 0)) := by unfold turn; ring
        rw [a0, a1, b0, b1] at q
        refine mul_ne_zero (mul_ne_zero (sub_pos.2 v1).ne' (sub_pos.2 u1).ne') g (q.trans (by ring))
      · have q : o * c r x 0 = o * c (r + 1) j 0 + u * (o * c r h 0 - o * c (r + 1) j 0) := by rw [l0]; ring
        nlinarith [mul_pos (sub_pos.2 u1) (sub_pos.2 ox), mul_nonneg u0.le (sub_nonneg.2 g)]
    · exact lh q
  have sx : SeesOpaque (c (r + 1)) x h := by
    by_contra hno
    obtain ⟨l, lx', lh, ⟨u, u0, u1, l0, l1⟩, -⟩ := StageInside.nearest hp hno
    rcases all l with q | q | q | q | q
    · exact nof xf u0 u1 (q ▸ l1)
    · exact noe xe (by rw [he, rx, lx]) u0 u1 (q ▸ l0)
    · rw [q, rx, rh] at l1
      have := mul_pos u0 (show 0 < c r h 1 - c r x 1 by linarith)
      linarith
    · exact lx' q
    · exact lh q
  intro e' i hO i1 i2
  obtain rfl := outer_unique hO hE'
  rw [he]
  rcases all i with q | q | q | q | q
  · exact absurd q i1
  · exact absurd q i2
  · subst q
    exact Or.inr (Or.inr ⟨h, hf, hhj, by rw [rh]; exact h1, sj, Or.inl g2⟩)
  · subst q
    refine Or.inr (Or.inr ⟨h, hf, xh.symm, by rw [rh]; exact h1, sx, Or.inr fun l l1 l2 => ?_⟩)
    rcases all l with q | q | q | q | q
    · rw [q, hf']; exact (H.low e' ef).ne'
    · exact absurd q l2
    · rw [q]; exact g2.ne
    · exact absurd q l1
    · rw [q, rh]; exact h1.ne'
  · left; rw [q, rh]; exact h1

/-! ## The whole phase -/

/-- **While somebody between the ends is higher than `e`, the robots between the ends move in at most one round** (five robots). -/
theorem fiveEndRounds_early (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (hE : Outer o (c t) e)
    (H : ∀ k, t ≤ k → k < T → FivePairRoundsTop o (c k) f) (hh : ∀ k, t ≤ k → k < T → (fiveEndRoundsHigh (c k) f e).Nonempty) :
    fiveInsideMoves c t T ≤ 1 := by
  unfold fiveInsideMoves
  have key : ∀ r s, t ≤ r → r < s → s < T → FiveInsideBusy c r → ¬ FiveInsideBusy c s := fun r s a b d B => by
    have out := fun k (a : t ≤ k) (b : k < T) => fiveEndRounds_outer hχ hr ho hE a fun l a' b' => H l a' (by omega)
    obtain ⟨C, Q⟩ := fiveEndRounds_calm hχ hr hn ho (H r a (by omega)) (out r a (by omega)) B (hh r a (by omega))
    -- a move of `e` would leave nobody higher
    have rest : ∀ k, r ≤ k → k < s → c (k + 1) e = c k e := fun k k1 k2 => by
      by_contra hm
      have d1 := fiveEndRounds_drop hχ hr hn ho (H k (by omega) (by omega)) (H (k + 1) (by omega) (by omega)) (out k (by omega) (by omega)) hm
      have d2 := Finset.card_le_card fun i hi => ((fiveEndRounds_later hχ hr hn ho (out r a (by omega)) k1 fun l a' b' => H l (by omega) (by omega)).2.2.2 i hi).1
      have d3 := (hh (k + 1) (by omega) (by omega)).card_pos
      omega
    have Q := Q (rest r le_rfl b)
    have stay : ∀ k, r + 1 ≤ k → k ≤ s → c k = c (r + 1) := fun k k1 => by
      induction k, k1 using Nat.le_induction with
      | base => exact fun _ => rfl
      | succ k k1 ih =>
        intro k2
        have ih := ih (by omega)
        have Hk := H k (by omega) (by omega)
        refine (fiveBothOnCircle_idle hχ hr ho Hk (fun e' h => ?_) (fiveEndRounds_quiet hχ hr hn ho Hk (ih ▸ Q))).trans ih
        obtain rfl := outer_unique h (out k (by omega) (by omega))
        exact rest k (by omega) (by omega)
    exact fiveEndRounds_quiet hχ hr hn ho (H s (by omega) d) (stay s b le_rfl ▸ Q)
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
  obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
  have a1 := Finset.mem_Ico.1 a1
  have b1 := Finset.mem_Ico.1 b1
  rcases lt_trichotomy a b with h | h | h
  · exact absurd b2 (key a b a1.1 h b1.2 a2)
  · exact h
  · exact absurd a2 (key b a b1.1 h a1.2 b2)

theorem fiveEndRounds_split (c : ℕ → Config n) {u : ℕ} (h1 : t ≤ u) (h2 : u ≤ T) : fiveInsideMoves c t T = fiveInsideMoves c t u + fiveInsideMoves c u T := by
  unfold fiveInsideMoves
  simp only [Finset.card_filter]
  exact (Finset.sum_Ico_consecutive _ h1 h2).symm

/-- **Item (3): five robots, `f` alone on top: the robots between the ends move in at most 9 rounds**, whatever `e` does; for every choice and every
schedule. -/
theorem fiveEndRounds_count (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (htT : t ≤ T)
    (H : ∀ k, t ≤ k → k ≤ T → FivePairRoundsTop o (c k) f) : fiveInsideMoves c t T ≤ 9 := by
  obtain ⟨e, hE⟩ := exists_outer (hr.inj t) f ho
  obtain ⟨u, u1, u2, u3, u4⟩ : ∃ u, t ≤ u ∧ u ≤ T ∧ (∀ k, t ≤ k → k < u → (fiveEndRoundsHigh (c k) f e).Nonempty) ∧
      (u < T → ¬ (fiveEndRoundsHigh (c u) f e).Nonempty) := by
    by_cases h : ∃ u, t ≤ u ∧ u < T ∧ ¬ (fiveEndRoundsHigh (c u) f e).Nonempty
    · obtain ⟨h1, h2, h3⟩ := Nat.find_spec h
      exact ⟨Nat.find h, h1, h2.le, fun k a b => by by_contra g; exact Nat.find_min h b ⟨a, by omega, g⟩, fun _ => h3⟩
    · push Not at h
      exact ⟨T, htT, le_rfl, h, fun h => absurd h (lt_irrefl _)⟩
  have h1 := fiveEndRounds_early hχ hr hn ho hE (fun k a b => H k a (by omega)) u3
  have h2 := fiveBothOnCircle_count hχ hr hn ho u2 (fun k a b => H k (by omega) b) fun k a b e' hO => by
    have hO' := fiveEndRounds_outer hχ hr ho hE (show t ≤ k by omega) fun l a' b' => H l a' (by omega)
    obtain rfl := outer_unique hO hO'
    by_contra hm
    obtain ⟨-, -, -, ⟨h, g1, g2, -⟩, -⟩ := fiveEndRounds_end hχ hr ho (H k (by omega) (by omega)) (H (k + 1) (by omega) (by omega)) hO hm
    have hu := fiveEndRounds_outer hχ hr ho hE u1 fun l a' b' => H l a' (by omega)
    exact u4 (by omega) ⟨h, ((fiveEndRounds_later hχ hr hn ho hu a fun l a' b' => H l (by omega) (by omega)).2.2.2 h (fiveEndRounds_mem.2 ⟨g1, g2⟩)).1⟩
  rw [fiveEndRounds_split c u1 u2]; omega

/-- **Item (2): the end `e` moves in at most 2 rounds** while `f` is alone on top (five robots), for every choice and every schedule. -/
theorem fiveEndRounds_two (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1)
    (H : ∀ k, t ≤ k → k ≤ T → FivePairRoundsTop o (c k) f) : ((Finset.Ico t T).filter fun k => FiveBothOnCircleEnd o c k).card ≤ 2 := by
  by_contra hno
  obtain ⟨F, hF, h3⟩ := Finset.exists_subset_card_eq (Nat.lt_of_not_le hno)
  let g := F.orderEmbOfFin h3
  have hg : ∀ i, t ≤ g i ∧ g i < T ∧ FiveBothOnCircleEnd o c (g i) := fun i => by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 (hF (F.orderEmbOfFin_mem h3 i))
    exact ⟨(Finset.mem_Ico.1 a).1, (Finset.mem_Ico.1 a).2, b⟩
  have h01 : g 0 < g 1 := g.strictMono (show (0 : Fin 3) < 1 by decide)
  have h12 : g 1 < g 2 := g.strictMono (show (1 : Fin 3) < 2 by decide)
  obtain ⟨a1, -, e, hE, m1⟩ := hg 0
  obtain ⟨-, -, e1, hE1, m2⟩ := hg 1
  obtain ⟨-, a2, e2, hE2, m3⟩ := hg 2
  have out := fun k (a : g 0 ≤ k) (b : k ≤ T) => fiveEndRounds_outer hχ hr ho hE a fun l a' b' => H l (by omega) (by omega)
  obtain rfl := outer_unique hE1 (out _ h01.le (by omega))
  obtain rfl := outer_unique hE2 (out _ (by omega) (by omega))
  exact fiveEndRounds_three hχ hr hn ho h01 h12 (fun k a b => H k (by omega) (by omega)) hE m1 m2 m3

/-- **Item (3): all moves of this phase: some robot moves in at most 11 rounds** while `f` is alone on top (five robots). -/
theorem fiveEndRounds_all (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (htT : t ≤ T)
    (H : ∀ k, t ≤ k → k ≤ T → FivePairRoundsTop o (c k) f) : ((Finset.Ico t T).filter fun k => c (k + 1) ≠ c k).card ≤ 11 := by
  have h1 := fiveEndRounds_count hχ hr hn ho htT H
  have h2 := fiveEndRounds_two hχ hr hn ho H
  unfold fiveInsideMoves at h1
  have : ((Finset.Ico t T).filter fun k => c (k + 1) ≠ c k) ⊆
      ((Finset.Ico t T).filter fun k => FiveInsideBusy c k) ∪ (Finset.Ico t T).filter fun k => FiveBothOnCircleEnd o c k := fun k hk => by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hk
    by_cases hB : FiveInsideBusy c k
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨a, hB⟩)
    refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨a, ?_⟩)
    by_contra hK
    have a := Finset.mem_Ico.1 a
    exact b (fiveBothOnCircle_idle hχ hr ho (H k a.1 (by omega)) (fun e h => by by_contra h'; exact hK ⟨e, h, h'⟩) hB)
  have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  omega

/-- **Item (3), what comes after this phase** (five robots, `f` alone on top at round `t`): at some round `v` the robots `f` and `e` are the two ends, level
and above all others.  `v` comes within 3 epochs.  Until then `f` is alone on top, the robots between the ends move in at most 10 rounds, and `e` moves in at
most 3, the climb to the level of `f` included; for every choice and every schedule. -/
theorem fiveEndRounds_over (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c t) f) :
    ∃ v e, t < v ∧ Outer o (c t) e ∧ Pair o (c v) e f ∧ (∀ k, t ≤ k → k < v → FivePairRoundsTop o (c k) f) ∧ fiveInsideMoves c t v ≤ 10 ∧
      ((Finset.Ico t v).filter fun k => FiveBothOnCircleEnd o c k).card ≤ 3 ∧ ∀ T, EpochsBetween σ 3 t T → v ≤ T := by
  obtain ⟨e, hE⟩ := exists_outer (hr.inj t) f ho
  have key : ∀ T, EpochsBetween σ 3 t T → ∃ v, t ≤ v ∧ v ≤ T ∧ ¬ FivePairRoundsTop o (c v) f := fun T hT => by
    by_contra hno
    push Not at hno
    obtain ⟨u1, ⟨a1, b1⟩, u2, ⟨a2, b2⟩, u3, ⟨a3, b3⟩, hT⟩ := hT
    have hT : u3 ≤ T := hT
    obtain ⟨r1, c1, d1, s1⟩ := b1 e
    obtain ⟨r2, c2, d2, s2⟩ := b2 e
    obtain ⟨r3, c3, d3, s3⟩ := b3 e
    have out := fun k (a : t ≤ k) (b : k ≤ T) => fiveEndRounds_outer hχ hr ho hE a fun l a' b' => hno l a' (by omega)
    have act := fun k (a : t ≤ k) (b : k ≤ T) hs => fiveEndRounds_active hχ hr ho (hno k a b) (out k a b) hs
    exact fiveEndRounds_three hχ hr hn ho (show r1 < r2 by omega) (show r2 < r3 by omega) (fun k a b => hno k (by omega) (by omega))
      (out r1 c1 (by omega)) (act r1 c1 (by omega) s1) (act r2 (by omega) (by omega) s2) (act r3 (by omega) (by omega) s3)
  obtain ⟨T, hT⟩ := exists_epochsBetween hr.ssync.2 3 t
  have hex : ∃ v, t ≤ v ∧ ¬ FivePairRoundsTop o (c v) f := by
    obtain ⟨v, a, -, b⟩ := key T hT; exact ⟨v, a, b⟩
  obtain ⟨v1, v2⟩ := Nat.find_spec hex
  have before : ∀ k, t ≤ k → k < Nat.find hex → FivePairRoundsTop o (c k) f := fun k a b => by
    by_contra h; exact Nat.find_min hex b ⟨a, h⟩
  have last : ∀ T, EpochsBetween σ 3 t T → Nat.find hex ≤ T := fun T hT => by
    obtain ⟨v, a, b, d⟩ := key T hT
    exact (Nat.find_min' hex ⟨a, d⟩).trans b
  generalize Nat.find hex = v at v1 v2 before last
  have tv : t < v := by
    rcases v1.lt_or_eq with h | h
    · exact h
    · exact absurd (h ▸ H) v2
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  have Hw := before w (by omega) (by omega)
  have hP : Pair o (c (w + 1)) e f := by
    rcases fiveFourWhole_next hχ hr ho Hw with h | ⟨e', h1, h2⟩
    · exact absurd h v2
    · rwa [outer_unique h1 (fiveEndRounds_outer hχ hr ho hE (show t ≤ w by omega) fun k a b => before k a (by omega))] at h2
  have n1 := fiveEndRounds_count hχ hr hn ho (show t ≤ w by omega) fun k a b => before k a (by omega)
  have n2 := fiveEndRounds_two (T := w) hχ hr hn ho fun k a b => before k a (by omega)
  have one : ∀ Q : ℕ → Prop, ((Finset.Ico t (w + 1)).filter fun k => Q k).card ≤ ((Finset.Ico t w).filter fun k => Q k).card + 1 := fun Q => by
    simp only [Finset.card_filter]
    rw [Finset.sum_Ico_succ_top (by omega)]
    split_ifs <;> omega
  refine ⟨w + 1, e, tv, hE, hP, before, (one _).trans ?_, (one _).trans (by omega), last⟩
  unfold fiveInsideMoves at n1; omega

end Rounds

end

end MobilityMatters.Survey.Separation.Opaque.FiveEndRounds
