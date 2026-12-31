module

public import MobilityMatters.Survey.Separation.Opaque.FivePairRounds
public import MobilityMatters.Survey.Separation.Opaque.FiveLonely

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: four robots with `f` alone on top (part A of item 1)

Hub task #7258 (continues #7242, `Opaque/FivePairRounds.lean`), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`, #7046),
never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23).  No survey row is booked.
**Item (1) (n = 4) is NOT settled: one round is described by a theorem (part A); the moves that start on a circle and the count over many
rounds (part B) are OPEN.  Items (2) and (3) are not reached.**

## Part A (proved, `fiveEndlessRun_mover`)

Four robots, `f` alone on top (`FivePairRoundsTop`), `e` the outermost robot of the side `o`.  A robot that is no end and moves is blind to `f`
(`fivePairRounds_blind`).  The nearest robot `k` that hides `f` from it is not `e` (outermost) and not `f`, so it is the fourth robot.  `k` sees `f`,
so `k` rests, and the mover `j` is the only robot that moves and is no end.  `j` sees exactly `k` and `e`, so these are the ends of its view.
* `j` in the column of `e` (above it), or `k`, `e` not level: `j` stays (sinkBy would need `j` on the top level of its view, but `k` is higher).
* `k`, `e` level: `j` jumps by `downBy` from off the circle over `k`, `e` onto it, or the move starts on this circle (a shift up, a dive,
  or a long move).  No `sinkBy` is possible (no robot in sight in its column below it, no flank, not on the level of the ends).

## Part B (OPEN): why this would bound the returns

BY HAND (posted in the notes of #7258): a move onto the circle is a return only at the second point `X` of the line `f k` on the circle.  From
the circle, a shift up or a long move ends at another point of the circle, so off the line `f k`; a dive ends at a place that is `Good` for
`insert X S` (`RevisedThree.dive_good`), so off the line through `X` and `k`.  Off this line `j` sees `f` and never moves again while `e` sleeps.
So while `e` sleeps `j` moves at most twice.  **Not in Lean**: that a long move from `X` ends on the circle needs `Target u` for the `.go u` of
`act3`, which the library gives only inside its legal-state structures (`ThreeDistinct.act_prot`, `go_spec`); the shift needs
`FourRise.slide_place`-type lemmas for `slide5By`; and the count over many rounds (`j` stays at rest once it sees `f`, `k` and `f` keep resting)
is to be written too.  The case in which `e` moves is not covered by this argument.  No search was run (the literal program is not implemented on this machine).

| source | Lean name | status |
|---|---|---|
| the kinds of moves of a robot between the ends in its sight | `FiveEndlessRunKind`, `FiveEndlessRunWhy` | DEFINED |
| a robot between the ends stays, makes a `FiveLonelyArc`, or moves by one of the kinds | `fiveEndlessRun_frame`, `fiveEndlessRun_dest` | PROVED, hypotheses: `Chooser χ`, distinct places, robots on both sides |
| **four robots, `f` alone on top: the robot that moves and is no end is the one behind the robot `k` in front of it on a line from `f`; `k` rests; `k` and the end `e` of the side `o` are level; and the mover jumps from off the circle over `k`, `e` onto it, or starts on it** | `fiveEndlessRun_mover` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `o = 1` or `-1`, `f` on top, `e` the outermost robot of the side `o` |
| a move from this circle brings a new line through `f`; the returns are at most the new lines plus one | no name | OPEN (part B) |
| the other open statements | `Wides5`, `Leaves5`, `Quiet5`, `FlagBack5`, `Lifts5`, `Relays5`, `Answers5` | `FlagBack5` is FALSE (`FiveFlagFive.fiveFlagFive_not`); the others OPEN; not used |
| the bound on the moves of the ends | `RevisedFive.Widenings5` | FALSE (`SixGoalEndsThree.sixGoalEndsThree_widenings`, #7859, `92a5cb2ad`: for every `k`, `¬ Widenings5 k`, no hypothesis; one constructed `Chooser χ` at `n = 6`, start depending on `K`); not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun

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
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveLonely
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds

noncomputable section

open Classical

/-! ## The kinds of moves -/

section Kinds

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {i j : Fin n} {χ : Choice}

/-- The reason of a short move down. -/
def FiveEndlessRunWhy (a b z : P) (S : Finset P) : Prop :=
  (a 1 ≠ b 1 ∧ (z 1 = a 1 ∨ z 1 = b 1) ∧ ∀ q ∈ S, q 1 ≤ z 1) ∨ (a 1 = b 1 ∧ z 1 = a 1) ∨
    (a 1 = b 1 ∧ z 1 < a 1 ∧ InDisc a b z ∧ ¬ OnCirc a b z ∧ ((∃ q ∈ S, q 0 = z 0 ∧ q 1 < z 1) ∨ Flanked S z))

/-- The kinds of moves: `sinkBy` with its reason, `downBy` onto the semicircle, a shift up along it. -/
def FiveEndlessRunKind (χ : Choice) (a b z : P) (S : Finset P) (x : P) : Prop :=
  (x = sinkBy χ a b z S ∧ x 1 < z 1 ∧ FiveEndlessRunWhy a b z S) ∨
    (x = downBy χ a b z S ∧ x 1 < z 1 ∧ OnCirc a b x ∧ a 1 = b 1 ∧ InDisc a b z ∧ ¬ OnCirc a b z ∧
      ¬ (∃ q ∈ S, q 0 = z 0 ∧ q 1 < z 1) ∧ ¬ Flanked S z) ∨
    (OnCirc a b z ∧ a 1 = b 1 ∧ z 1 < a 1 ∧ (x = slide5By χ a b z S ∨ x = slide a b z S) ∧ z 1 < x 1)

theorem fiveEndlessRun_frame (hq : Function.Injective q) (hm : 0 < m) (hχ : Chooser χ) (hL : ∃ r, q r 0 < q i 0)
    (hR : ∃ r, q i 0 < q r 0) :
    rule5By χ (q i) (globalView col q i) = q i ∨ FiveLonelyArc q i (rule5By χ (q i) (globalView col q i)) ∨
      (FiveLonelyClear q i (rule5By χ (q i) (globalView col q i)) ∧
        FiveEndlessRunKind χ (leftEnd ((globalView col q i).image Prod.fst)) (rightEnd ((globalView col q i).image Prod.fst)) (q i)
          ((globalView col q i).image Prod.fst) (rule5By χ (q i) (globalView col q i))) := by
  have hown := own_not (col := col) (i := i) hq
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 < q i 0 := by
    obtain ⟨r, hr⟩ := hL
    obtain ⟨y, hy, t, t0, -, e0, -⟩ := ray_vis (col := col) hq (fun e : r = i => lt_irrefl _ (e ▸ hr))
    exact ⟨y, hy, by have := mul_neg_of_pos_of_neg t0 (sub_neg.2 hr); linarith⟩
  obtain ⟨y', hy', hy0'⟩ : ∃ y ∈ (globalView col q i).image Prod.fst, q i 0 < y 0 := by
    obtain ⟨r, hr⟩ := hR
    obtain ⟨y, hy, t, t0, -, e0, -⟩ := ray_vis (col := col) hq (fun e : r = i => lt_irrefl _ (e ▸ hr))
    exact ⟨y, hy, by have := mul_pos t0 (sub_pos.2 hr); linarith⟩
  have hTm : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst)) := by
    rintro (h | h)
    · rcases h y hy with h | ⟨h, -⟩ <;> linarith
    · rcases h y' hy' with h | ⟨h, -⟩ <;> linarith
  obtain ⟨haS, ha⟩ := left_mem ⟨y, hy⟩
  obtain ⟨hbS, hb⟩ := right_mem ⟨y, hy⟩
  have xa := (ha y hy).trans_lt hy0
  have xb := hy0'.trans_le (hb y' hy')
  obtain ⟨a, a1, a2, ea⟩ := mem_vis.1 haS
  obtain ⟨b, b1, b2, eb⟩ := mem_vis.1 hbS
  unfold rule5By
  rw [ite_eq_right hTm]
  rw [← ea] at haS xa ⊢
  rw [← eb] at hbS xb ⊢
  have hab := xa.trans xb
  have hc : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0 := ⟨_, haS, xa.ne⟩
  have good : ∀ x, Good5 ((globalView col q i).image Prod.fst) (q i) x → FiveLonelyClear q i x := fun x h k hk l hl kl => by
    obtain ⟨k1, k2⟩ := fiveLonely_mem_view.1 hk
    obtain ⟨l1, l2⟩ := fiveLonely_mem_view.1 hl
    exact h.2.2 _ (mem_vis.2 ⟨k, k1, k2, rfl⟩) _ (mem_vis.2 ⟨l, l1, l2, rfl⟩) fun e => kl (hq e)
  have sink := good _ (sink_good5 (a := q a) (b := q b) hχ hc hown)
  have slow := (sink_low (a := q a) (b := q b) hχ hc hown).1
  unfold midRule5By
  by_cases c1 : ¬ (q a 1 = q b 1 ∧ q a 0 < q b 0)
  · rw [ite_eq_left c1]
    split_ifs with h1
    · exact Or.inr (Or.inr ⟨sink, Or.inl ⟨rfl, slow, Or.inl ⟨fun e => c1 ⟨e, hab⟩, h1.1, h1.2⟩⟩⟩)
    · exact Or.inl rfl
  rw [ite_eq_right c1]
  obtain ⟨hl, -⟩ := not_not.1 c1
  by_cases c3 : q i 1 = q a 1
  · rw [ite_eq_left c3]; exact Or.inr (Or.inr ⟨sink, Or.inl ⟨rfl, slow, Or.inr (Or.inl ⟨hl, c3⟩)⟩⟩)
  rw [ite_eq_right c3]
  by_cases c4 : q a 1 < q i 1 ∨ ∃ y, Above (q a) (q b) ((globalView col q i).image Prod.fst) y
  · rw [ite_eq_left c4]; exact Or.inl rfl
  rw [ite_eq_right c4]
  obtain ⟨c4, c6⟩ := not_or.1 c4
  have c6 := not_exists.1 c6
  have hlt : q i 1 < q a 1 := lt_of_le_of_ne (not_lt.1 c4) c3
  by_cases c5 : OnCirc (q a) (q b) (q i)
  swap
  · rw [ite_eq_right c5]
    unfold looseRule5By
    split_ifs with d1 d2 d3
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨sink, Or.inl ⟨rfl, slow, Or.inr (Or.inr ⟨hl, hlt, d1, c5, d3⟩)⟩⟩)
    · have D := down_low hχ hc hab d1 c5 hlt
      exact Or.inr (Or.inr ⟨good _ (down_good5 hχ hc hab d1 c5),
        Or.inr (Or.inl ⟨rfl, D.2, D.1, hl, d1, c5, fun h => d3 (Or.inl h), fun h => d3 (Or.inr h)⟩)⟩)
    · exact Or.inl rfl
  rw [ite_eq_left c5]
  have hS := good _ (slide5_good5 hχ hab haS hbS hown c5 hlt)
  have hU := slide5_up hχ hab haS hown c5 hlt
  have arc : ∀ x : P, (q i 1 < x 1 ∨ ∀ k, k ≠ i → SeesOpaque q i k → k = a ∨ k = b ∨
      (q k 1 - q a 1) ^ 2 = (q k 0 - q a 0) * (q b 0 - q k 0)) → FiveLonelyArc q i x := fun x h =>
    ⟨a, b, hl, hab, hlt, a2, b2, (onCirc_iff hab).1 c5, h⟩
  unfold circleRule5By
  split_ifs with d1 d2 d3 d4
  · cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i)))
        (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
    | stay => exact Or.inl rfl
    | project =>
      exact Or.inr (Or.inr ⟨good _ (good5_of_good (slide_good hab haS hbS hown c5 hlt)),
        Or.inr (Or.inr ⟨c5, hl, hlt, Or.inr rfl, (slide_up hab haS hbS hown c5 hlt).1⟩)⟩)
    | jump r =>
      obtain ⟨hL, hU, hr⟩ := act3_jump h
      obtain ⟨r0, r1, -⟩ := dive_strip hm hab (globalView col q i) hL hU
      rw [← hr] at r0 r1
      exact Or.inr (Or.inl (arc _ (Or.inl (dive_up hm hab haS hbS c5 hlt r0 r1))))
    | go u =>
      refine Or.inr (Or.inl (arc _ (Or.inr fun k k1 k2 => ?_)))
      rcases long_circ (globalView col q i) hab c6 d1 h (q k) (mem_vis.2 ⟨k, k1, k2, rfl⟩) with e | e | e
      · exact Or.inl (hq e)
      · exact Or.inr (Or.inl (hq e))
      · exact Or.inr (Or.inr ((onCirc_iff hab).1 e.1))
  · exact Or.inr (Or.inr ⟨hS, Or.inr (Or.inr ⟨c5, hl, hlt, Or.inl rfl, hU⟩)⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨hS, Or.inr (Or.inr ⟨c5, hl, hlt, Or.inl rfl, hU⟩)⟩)
  · exact Or.inl rfl

/-- **The step of a robot between the ends**: it stays, makes a `FiveLonelyArc`, or the move is the flip of a move of one of the kinds in its
frame. -/
theorem fiveEndlessRun_dest (hχ : Chooser χ) (hp : Function.Injective p) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ∃ r, p r 0 < p j 0) (hR : ∃ r, p j 0 < p r 0) :
    step5 χ n m col τ s p j = p j ∨ FiveLonelyArc p j (step5 χ n m col τ s p j) ∨
      ∃ y : P, step5 χ n m col τ s p j 0 = s j * y 0 ∧ step5 χ n m col τ s p j 1 = y 1 ∧
        FiveEndlessRunKind χ (leftEnd ((globalView col (fl (s j) p) j).image Prod.fst))
          (rightEnd ((globalView col (fl (s j) p) j).image Prod.fst)) (fl (s j) p j) ((globalView col (fl (s j) p) j).image Prod.fst) y := by
  by_cases hσ : j ∈ τ
  swap
  · exact Or.inl (ite_eq_right hσ)
  have hq := fl_inj (hs j) hp
  have vs : ∀ k, SeesOpaque (fl (s j) p) j k ↔ SeesOpaque p j k := fun k => sees_flip (hs j) p j k
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  have k0 : ∀ k, fl (s j) p k 0 = s j * p k 0 := fun k => flip_zero' _ _
  have k1 : ∀ k, fl (s j) p k 1 = p k 1 := fun k => flip_one' _ _
  have kk : Program.flip (s j) (fl (s j) p j) = p j := Program.flip_flip (hs j) _
  obtain ⟨q, hqd⟩ : ∃ q, q = fl (s j) p := ⟨_, rfl⟩
  rw [← hqd] at hq vs e1 k0 k1 kk
  have K := fiveEndlessRun_frame (col := col) (i := j) (χ := χ) hq (Fin.pos (col j)) hχ
    (by rcases hs j with h | h
        · obtain ⟨r, hr⟩ := hL; exact ⟨r, by rw [k0, k0, h]; linarith⟩
        · obtain ⟨r, hr⟩ := hR; exact ⟨r, by rw [k0, k0, h]; linarith⟩)
    (by rcases hs j with h | h
        · obtain ⟨r, hr⟩ := hR; exact ⟨r, by rw [k0, k0, h]; linarith⟩
        · obtain ⟨r, hr⟩ := hL; exact ⟨r, by rw [k0, k0, h]; linarith⟩)
  generalize rule5By χ (q j) (globalView col q j) = y at K e1
  have x0 : step5 χ n m col τ s p j 0 = s j * y 0 := by rw [e1, flip_zero']
  have x1 : step5 χ n m col τ s p j 1 = y 1 := by rw [e1, flip_one']
  rcases K with K | ⟨a, b, hl, hab, hlt, a2, b2, hC, K⟩ | ⟨-, KK⟩
  · left; rw [e1, K]; exact kk
  · right; left
    generalize step5 χ n m col τ s p j = x at x0 x1 ⊢
    rw [k0, k0] at hab
    rw [k1, k1] at hl hlt
    rw [k0, k0, k0, k1, k1] at hC
    rcases hs j with h | h
    · rw [h] at hab hC
      refine ⟨a, b, hl, by linarith, hlt, (vs a).1 a2, (vs b).1 b2, by linarith, K.imp (fun h => by rwa [k1, ← x1] at h) fun K k h1 h2 => ?_⟩
      refine (K k h1 ((vs k).2 h2)).imp id (Or.imp id fun h3 => ?_)
      rw [k0, k0, k0, k1, k1, h] at h3; linarith
    · rw [h] at hab hC
      refine ⟨b, a, hl.symm, by linarith, by rwa [← hl], (vs b).1 b2, (vs a).1 a2, by rw [← hl]; linarith,
        K.imp (fun h => by rwa [k1, ← x1] at h) fun K k h1 h2 => ?_⟩
      rcases K k h1 ((vs k).2 h2) with h3 | h3 | h3
      · exact Or.inr (Or.inl h3)
      · exact Or.inl h3
      · refine Or.inr (Or.inr ?_)
        rw [k0, k0, k0, k1, k1, h] at h3; rw [← hl]; linarith
  · right; right
    subst hqd
    exact ⟨y, x0, x1, KK⟩

end Kinds

/-! ## Circles under the flip of the frame and with the ends swapped -/

section Circ

theorem fiveEndlessRun_circ_flip {s : ℝ} (hs : s = 1 ∨ s = -1) (A B Y : P) :
    OnCirc (Program.flip s A) (Program.flip s B) (Program.flip s Y) ↔ OnCirc A B Y := by
  unfold OnCirc midX radius
  simp only [flip_zero', flip_one']
  have h1 : |s * B 0 - s * A 0| = |B 0 - A 0| := by
    rw [← mul_sub, abs_mul]; rcases hs with rfl | rfl <;> simp
  have h2 : (s * Y 0 - (s * A 0 + s * B 0) / 2) ^ 2 = (Y 0 - (A 0 + B 0) / 2) ^ 2 := by
    rcases hs with rfl | rfl <;> ring
  rw [h1, h2]

theorem fiveEndlessRun_circ_swap {A B Y : P} (hl : A 1 = B 1) : OnCirc A B Y ↔ OnCirc B A Y := by
  unfold OnCirc midX radius
  rw [add_comm (A 0) (B 0), abs_sub_comm (B 0) (A 0), hl]

theorem fiveEndlessRun_pair {A B u v : P} (hA : A = u ∨ A = v) (hB : B = u ∨ B = v) (hAB : A ≠ B) :
    (A = u ∧ B = v) ∨ (A = v ∧ B = u) := by
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · exact absurd rfl hAB
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hAB

end Circ

/-! ## Four robots, `f` alone on top -/

section Four

variable {n m : ℕ} {col : Fin n → Fin m} {o : ℝ} {e f : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {r : ℕ}

/-- **Four robots, `f` alone on top: the robot that moves and is no end.**  It is behind a robot `k` on a line from `f`; `k` rests; `k` and
the outermost robot `e` of the side `o` are level; and the mover jumps from off the circle over `k`, `e` onto it, or starts on it. -/
theorem fiveEndlessRun_mover (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 4) (ho : o = 1 ∨ o = -1)
    (H : FivePairRoundsTop o (c r) f) (hE : Outer o (c r) e) {j : Fin n} (n1 : ¬ Outer 1 (c r) j) (n2 : ¬ Outer (-1) (c r) j)
    (hj : c (r + 1) j ≠ c r j) :
    ∃ k, k ≠ f ∧ k ≠ e ∧ k ≠ j ∧ StageInside.Between (c r) f k j ∧ c (r + 1) k = c r k ∧ c r k 1 = c r e 1 ∧
      ((¬ OnCirc (c r k) (c r e) (c r j) ∧ OnCirc (c r k) (c r e) (c (r + 1) j)) ∨ OnCirc (c r k) (c r e) (c r j)) := by
  obtain ⟨s, hs, es⟩ := hr.step r
  have hp := hr.inj r
  have hj' : step5 χ n m col (σ r) s (c r) j ≠ c r j := by rw [← es]; exact hj
  rw [es]
  generalize σ r = τ at hj' ⊢
  generalize c r = p at H hE n1 n2 hj' hp ⊢
  have jf : j ≠ f := fun h' => by
    have := fivePairRounds_outer H
    rw [← h'] at this
    rcases ho with rfl | rfl
    · exact n2 this
    · exact n1 (by simpa using this)
  have hb := fivePairRounds_blind hp ho H hs n1 n2 jf hj'
  obtain ⟨k, kf, kj, ⟨t, t0, t1, ek0, ek1⟩, sfk⟩ := StageInside.nearest hp (i := f) (j := j) fun h => hb (StageInside.sees_symm h)
  have je : j ≠ e := fun h => by
    subst h
    rcases ho with rfl | rfl
    · exact n1 hE
    · exact n2 hE
  have hfj := H.out j jf
  have hjE : o * p j 0 ≤ o * p e 0 := by
    rcases hE j je with h | ⟨h, -⟩
    · exact h.le
    · rw [h]
  have hok : o * p k 0 = o * p f 0 + t * (o * p j 0 - o * p f 0) := by rw [ek0]; ring
  have hkj : o * p k 0 < o * p j 0 := by nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 hfj)]
  have ke : k ≠ e := fun h => by rw [h] at hkj; linarith
  have ef : e ≠ f := fun h => by rw [h] at hjE; linarith
  have hk1 : p j 1 < p k 1 := by
    have h1 := H.low j jf
    have : p k 1 - p j 1 = (1 - t) * (p f 1 - p j 1) := by rw [ek1]; ring
    nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 h1)]
  have all : ∀ i, i = f ∨ i = e ∨ i = j ∨ i = k := by
    by_contra hno
    push Not at hno
    obtain ⟨i, i1, i2, i3, i4⟩ := hno
    have h5 : ({i, f, e, j, k} : Finset (Fin n)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨i1, i2, i3, i4⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ef.symm, jf.symm, kf.symm⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨je.symm, ke.symm⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact kj.symm), Finset.card_singleton]
    have := Finset.card_le_univ ({i, f, e, j, k} : Finset (Fin n))
    rw [h5, Fintype.card_fin] at this
    omega
  -- `k` rests
  have hkO : ¬ Outer 1 p k ∧ ¬ Outer (-1) p k := by
    have k1 : ¬ Outer o p k := fun h => ke (outer_unique h hE)
    have k2 : ¬ Outer (-o) p k := fun h => kf (outer_unique h (fivePairRounds_outer H))
    rcases ho with rfl | rfl
    · exact ⟨k1, k2⟩
    · exact ⟨by simpa using k2, k1⟩
  have krest : step5 χ n m col τ s p k = p k := by
    by_contra hno
    exact fivePairRounds_blind hp ho H hs hkO.1 hkO.2 kf hno (StageInside.sees_symm sfk)
  -- what `j` sees
  have sk : SeesOpaque p j k := fiveLonely_sees.2 fun l l1 l2 hM => by
    obtain ⟨b, b0, b1, g0, -⟩ := hM
    have hol : o * p l 0 = o * p j 0 + b * (o * p k 0 - o * p j 0) := by rw [g0]; ring
    rcases all l with h | h | h | h
    · rw [h] at hol
      have := H.out k kf
      nlinarith [mul_pos (sub_pos.2 b1) (sub_pos.2 hkj)]
    · rw [h] at hol
      nlinarith [mul_pos b0 (sub_pos.2 hkj)]
    · exact l1 h
    · exact l2 h
  have se : SeesOpaque p j e := fiveLonely_sees.2 fun l l1 l2 hM => by
    obtain ⟨b, b0, b1, g0, -⟩ := hM
    have hol : o * p l 0 = o * p j 0 + b * (o * p e 0 - o * p j 0) := by rw [g0]; ring
    have := mul_nonneg b0.le (sub_nonneg.2 hjE)
    rcases all l with h | h | h | h
    · rw [h] at hol; linarith
    · exact l2 h
    · exact l1 h
    · rw [h] at hol; linarith
  have hS : (globalView col (fl (s j) p) j).image Prod.fst = {fl (s j) p k, fl (s j) p e} := by
    ext y
    rw [mem_vis]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, i1, i2, rfl⟩
      rcases all i with h | h | h | h
      · rw [h] at i2; exact absurd ((sees_flip (hs j) p j f).1 i2) hb
      · rw [h]; right; rfl
      · exact absurd h i1
      · rw [h]; left; rfl
    · rintro (rfl | rfl)
      · exact ⟨k, kj, (sees_flip (hs j) p j k).2 sk, rfl⟩
      · exact ⟨e, je.symm, (sees_flip (hs j) p j e).2 se, rfl⟩
  -- the ends `A`, `B` of the view of `j` in its frame are `k` and `e`
  have hq0 : ∀ i, fl (s j) p i 0 = s j * p i 0 := fun i => flip_zero' _ _
  have hq1 : ∀ i, fl (s j) p i 1 = p i 1 := fun i => flip_one' _ _
  have hne : ({fl (s j) p k, fl (s j) p e} : Finset P).Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  obtain ⟨hAS, hAL⟩ := left_mem hne
  obtain ⟨hBS, hBR⟩ := right_mem hne
  have mk : fl (s j) p k ∈ ({fl (s j) p k, fl (s j) p e} : Finset P) := Finset.mem_insert_self _ _
  have me : fl (s j) p e ∈ ({fl (s j) p k, fl (s j) p e} : Finset P) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ke0 : fl (s j) p k 0 ≠ fl (s j) p e 0 := by
    rw [hq0, hq0]; intro h
    have : o * (s j * p k 0) = o * (s j * p e 0) := by rw [h]
    rcases hs j with h' | h' <;> rw [h'] at this <;> linarith
  have hAB : leftEnd ({fl (s j) p k, fl (s j) p e} : Finset P) 0 < rightEnd ({fl (s j) p k, fl (s j) p e} : Finset P) 0 := by
    refine lt_of_le_of_ne (hAL _ hBS) fun h => ke0 ?_
    have a1 := hAL _ mk; have a2 := hAL _ me; have b1 := hBR _ mk; have b2 := hBR _ me
    linarith
  have hpair := fiveEndlessRun_pair (by simpa using hAS) (by simpa using hBS) fun h => hAB.ne (by rw [h])
  generalize hAe : leftEnd ({fl (s j) p k, fl (s j) p e} : Finset P) = A at hAS hAL hAB hpair
  generalize hBe : rightEnd ({fl (s j) p k, fl (s j) p e} : Finset P) = B at hBS hBR hAB hpair
  -- level ends are `k` and `e` on one level, and the circle over them is that over `k`, `e`
  have lev : A 1 = B 1 → p k 1 = p e 1 := fun hl => by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← hq1, ← hq1 e]; exact hl
    · rw [← hq1, ← hq1 e]; exact hl.symm
  have circ : A 1 = B 1 → ∀ Y, (OnCirc A B Y ↔ OnCirc (fl (s j) p k) (fl (s j) p e) Y) := fun hl Y => by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Iff.rfl
    · exact fiveEndlessRun_circ_swap hl
  have back : ∀ Y, OnCirc (fl (s j) p k) (fl (s j) p e) (Program.flip (s j) Y) ↔ OnCirc (p k) (p e) Y := fun Y =>
    fiveEndlessRun_circ_flip (hs j) _ _ _
  have backj : OnCirc (fl (s j) p k) (fl (s j) p e) (fl (s j) p j) ↔ OnCirc (p k) (p e) (p j) := back (p j)
  have hk1q : fl (s j) p j 1 < fl (s j) p k 1 := by rw [hq1, hq1]; exact hk1
  refine ⟨k, kf, ke, kj, ⟨t, t0, t1, ek0, ek1⟩, krest, ?_⟩
  -- the same column as `e`: `j` stays
  by_cases hcol : o * p j 0 = o * p e 0
  · exfalso
    have hej : p e 1 < p j 1 := by
      rcases hE j je with h | ⟨-, h⟩
      · exact absurd hcol h.ne
      · exact h
    have hσ : j ∈ τ := by by_contra hσ; exact hj' (ite_eq_right hσ)
    have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
      rw [← dest5 (hs j)]; exact ite_eq_left hσ
    have hT := fivePairRounds_mid (col := col) (hs j) hp n1 n2
    refine hj' ?_
    rw [e1]
    have hst : rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) = fl (s j) p j := by
      unfold rule5By
      rw [ite_eq_right hT]
      unfold midRule5By
      rw [hS]
      by_cases c1 : ¬ (leftEnd ({fl (s j) p k, fl (s j) p e} : Finset P) 1 = rightEnd ({fl (s j) p k, fl (s j) p e} : Finset P) 1 ∧
          leftEnd ({fl (s j) p k, fl (s j) p e} : Finset P) 0 < rightEnd ({fl (s j) p k, fl (s j) p e} : Finset P) 0)
      · rw [ite_eq_left c1]
        exact ite_eq_right fun h => absurd (h.2 _ mk) (not_le.2 hk1q)
      · exfalso
        obtain ⟨hl, -⟩ := not_not.1 c1
        have hpair' := fiveEndlessRun_pair (A := leftEnd ({fl (s j) p k, fl (s j) p e} : Finset P))
          (B := rightEnd ({fl (s j) p k, fl (s j) p e} : Finset P)) (by simpa using (left_mem hne).1)
          (by simpa using (right_mem hne).1) (fun h => (not_not.1 c1).2.ne (by rw [h]))
        have hke : p k 1 = p e 1 := by
          rcases hpair' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2, hq1, hq1] at hl; exact hl
          · rw [h1, h2, hq1, hq1] at hl; exact hl.symm
        linarith
    rw [hst]; exact Program.flip_flip (hs j) _
  have hjE' : o * p j 0 < o * p e 0 := lt_of_le_of_ne hjE hcol
  have hL : ∃ r, p r 0 < p j 0 := by
    rcases ho with rfl | rfl
    · exact ⟨f, by linarith⟩
    · exact ⟨e, by linarith⟩
  have hR : ∃ r, p j 0 < p r 0 := by
    rcases ho with rfl | rfl
    · exact ⟨e, by linarith⟩
    · exact ⟨f, by linarith⟩
  have D := fiveEndlessRun_dest (col := col) (τ := τ) (j := j) hχ hp hs hL hR
  rw [hS, hAe, hBe] at D
  rcases D with D | ⟨a', b', hl, hab, hlt, sa, sb, hC, -⟩ | ⟨y, x0, x1, K⟩
  · exact absurd D hj'
  · -- an arc: `j` is on the circle over the two robots that it sees
    have mem : ∀ i, SeesOpaque p j i → p j 1 < p i 1 → i = k ∨ i = e := fun i hi hl' => by
      rcases all i with h | h | h | h
      · rw [h] at hi; exact absurd hi hb
      · exact Or.inr h
      · rw [h] at hl'; exact absurd hl' (lt_irrefl _)
      · exact Or.inl h
    have hab' : a' ≠ b' := fun h => by rw [h] at hab; exact lt_irrefl _ hab
    have hC' := (onCirc_iff hab).2 hC
    rcases mem a' sa hlt with rfl | rfl <;> rcases mem b' sb (by rw [← hl]; exact hlt) with rfl | rfl
    · exact absurd rfl hab'
    · exact ⟨hl, Or.inr hC'⟩
    · exact ⟨hl.symm, Or.inr ((fiveEndlessRun_circ_swap hl).1 hC')⟩
    · exact absurd rfl hab'
  · have hy : y = Program.flip (s j) (step5 χ n m col τ s p j) := by
      refine P_ext ?_ ?_
      · rw [flip_zero', x0, ← mul_assoc]; rcases hs j with h | h <;> rw [h] <;> ring
      · rw [flip_one', x1]
    rcases K with ⟨-, -, why⟩ | ⟨-, -, hCy, hl, -, hnC, -, -⟩ | ⟨hC, hl, -, -, -⟩
    · exfalso
      rcases why with ⟨-, -, hall⟩ | ⟨hl, hz⟩ | ⟨hl, -, -, -, hc⟩
      · exact absurd (hall _ mk) (not_le.2 hk1q)
      · have := lev hl
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hk1q.ne hz
        · rw [hq1, hq1] at hz hl; rw [hq1] at hk1q; linarith
      · have hke := lev hl
        rcases hc with ⟨q', hq', -, h2⟩ | ⟨⟨q', hq', h1, -⟩, -⟩
        · rcases (by simpa using hq' : q' = fl (s j) p k ∨ q' = fl (s j) p e) with rfl | rfl
          · exact (lt_asymm h2 hk1q)
          · rw [hq1, hq1] at h2; rw [hq1, hq1] at hk1q; linarith
        · rcases (by simpa using hq' : q' = fl (s j) p k ∨ q' = fl (s j) p e) with rfl | rfl
          · exact hk1q.ne' h1
          · rw [hq1, hq1] at h1; rw [hq1, hq1] at hk1q; linarith
    · refine ⟨lev hl, Or.inl ⟨fun h => hnC ((circ hl _).2 (backj.2 h)), ?_⟩⟩
      rw [hy] at hCy
      exact (back _).1 ((circ hl _).1 hCy)
    · exact ⟨lev hl, Or.inr (backj.1 ((circ hl _).1 hC))⟩

end Four

end

end MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun
