module

public import MobilityMatters.Survey.Separation.Opaque.FiveGoal

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: five robots, at most 455 quiet epochs in a row

Hub task #7372 (continues #7370), on our revised program (fifth revision, `Opaque/RevisedFive.lean`,
#7046), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version
2510.22434, pp. 17-23; Lemma 2 / Lemma 3, pp. 18-19).

`FiveGoal.lean` (#7370) reduces Goal3 for five robots to `Leaves5 k`, `Wides5 w` and `Quiet5 d`. An
epoch is quiet if no end moves in it. **Here `Quiet5` is removed for five robots**: at most 455 quiet
epochs follow each other, so the other two statements are enough, already for five robots only.

| source | Lean name | status |
|---|---|---|
| `Quiet5` for five robots | `FiveQuietFew χ d` | DEFINED |
| `Quiet5 d` gives it with `d * 5` | `fiveQuiet_few_of` | PROVED, hypothesis: `Chooser χ` |
| it is enough in the place of `Quiet5` in `fiveGoal_goal` | `fiveQuiet_enough` | PROVED (CONDITIONAL: `Leaves5 k`, `Wides5 w`, `FiveQuietFew χ d`), hypothesis: `Chooser χ` |
| the same with the other two for five robots | `fiveQuiet_enough_five` | PROVED (CONDITIONAL: `FiveQuietLeaves χ k`, `FiveQuietWides χ w`, `FiveQuietFew χ d`), hypothesis: `Chooser χ` |
| our program: a move below two level ends, any number of robots in sight (every `n`) | `fiveQuiet_frame`, `fiveQuiet_move` | PROVED, the hypotheses in their statements |
| the four kinds of a round of a robot between the ends (at most three of them) | `fiveQuiet_kind` | PROVED, hypotheses: `Chooser χ`, distinct robots, `Pair` |
| all robots in the disc: the potential goes down in every epoch | `fiveQuiet_drop_in` | PROVED, hypotheses: `Chooser χ`, `FiveQuietStretch` |
| one robot outside: the same after one epoch | `fiveQuiet_clear_epoch`, `fiveQuiet_drop_out` | PROVED, the same hypotheses |
| two robots outside: an end moves in the epoch | `fiveQuiet_two_out` | PROVED, the same hypotheses |
| both ends rest, level and above the others: at most 453 epochs before Goal3 | `fiveQuiet_stretch_le` | PROVED, the same hypotheses |
| **at most 455 consecutive quiet epochs before Goal3, `n = 5`** | `fiveQuiet_run` | PROVED, hypotheses: `Chooser χ`, `Run`, `Broad` at the start |
| `FiveQuietFew χ ((k + w + 11) * 456)` | `fiveQuiet_few` | PROVED (CONDITIONAL: `FiveQuietLeaves χ k`, `FiveQuietWides χ w`), hypothesis: `Chooser χ` |
| **Goal3 within `21 + (k + w + 11) * 456` epochs, `n = 5`, without `Quiet5`** | `fiveQuiet_goal` | PROVED (CONDITIONAL: `FiveQuietLeaves χ k`, `FiveQuietWides χ w`), hypothesis: `Chooser χ` |
| `Leaves5` and `Wides5` for five robots | `FiveQuietLeaves`, `FiveQuietWides` | OPEN; they follow from `Leaves5`, `Wides5` (`fiveQuiet_leaves_of`, `fiveQuiet_wides_of`) |
| `FiveQuietFew χ d` without a hypothesis on the ends | `FiveQuietFew` | OPEN |
| Theorem 1, pp. 17-23 | `Theorem1` | OPEN |

A row marked CONDITIONAL is an implication; its hypotheses are proved nowhere. So a fixed bound on
ALL quiet epochs together is NOT proved without them: 455 bounds each stretch, and the number of
stretches is bounded by the epochs in which an end moves. `Broad` (not all robots in one column) holds
from level ends on. `FiveQuietStretch` is no assumption about the program: `fiveQuiet_run` proves it from
the third epoch on. The case "an inner robot is hidden" is included.

## The argument

1. After one quiet epoch both ends are on the highest level (`FiveWidenings.quiet_top`). After the
   second one no robot between them is on this level, and none comes back (`fiveQuiet_leave`).
2. A robot outside the disc over the ends rests as long as the ends do. An active end that rests sees
   nobody outside. Two robots outside would thus be on one line with each end, which is impossible.
3. All in the disc: no robot that moves lands at a rational place of the circle; robots inside go
   down to the circle or sink out of a shared column or level. The potential `fiveQuietPot` (at most
   291) goes down in every round with a move, except if the lowest robot moves under two level
   robots that see everybody. If these two rest in an epoch, each has a legal view, and this is Goal3.
4. One robot `d` outside: after one epoch `FiveQuietClear` holds, and `fiveQuietOut` (at most 159) goes
   down in every round with a move. An epoch without a move does not occur before Goal3 (`waiting_step5`).

## The search before the proof

Outside Lean, evidence and no proof: five robots, two colours, 60 decimal digits with equality up to
`1e-38`, so NOT exact arithmetic. Robots with a complete legal view on the circle are included. In
221604 runs from level ends the largest number of quiet epochs is 5, all in one stretch (three robots
sinking in one column). Two runs did not reach Goal3: in one of them, replayed, three robots are
within `1e-12` and the tolerance fails; the other, flagged as a collision, was not reproduced
(`Distinct5` excludes it). The constant 455 is far from this and not claimed to be sharp.

## What is left, as a flat list

* `FiveQuietLeaves χ k` and `FiveQuietWides χ w`: OPEN (a sister task). With them `fiveQuiet_goal` gives Goal3.
* `Quiet5` for six or more robots: OPEN. The kinds of moves here use at most three robots between the ends.
* Exact runs with two colours: NOT done.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveQuiet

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
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Base Loo seg_in)
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds (fivePairRounds_mid)
open MobilityMatters.Survey.Separation.Opaque.Counting (epochsBetween_split)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (Kind5 horiz_all)
open MobilityMatters.Survey.Separation.Opaque.FiveFresh (mid5_sees)
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (loose5_iff waiting_step5)
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole
open MobilityMatters.Survey.Separation.Opaque.FiveFourAfter
open MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveCircleFlag
open MobilityMatters.Survey.Separation.Opaque.FiveGoal

noncomputable section

open Classical

/-! ## One move below two level ends, with any number of robots in sight -/

section Frame

variable {m : ℕ} {a b z x : P} {S : Finset P} {V : Finset (P × Fin m)} {χ : Choice}

/-- **Why a robot inside sinks and does not go down to the circle**: a robot in sight is below it in its column, or robots in sight are on both sides on its level. -/
def FiveQuietWhy (z : P) (S : Finset P) : Prop := (∃ q ∈ S, q 0 = z 0 ∧ q 1 < z 1) ∨ Flanked S z

/-- **Where a robot lands** that moves from `z` to `x` below the level ends `a`, `b`, if it sees the places `S`: a short step to a new column, on no line through two
places in sight, on none of their levels, and at no rational place of the circle over the ends.  From inside it goes to the circle, or it sinks for one of the two reasons.  From the
circle it starts only at a rational place, or if it hides a robot from an end. -/
structure FiveQuietTo (a b z : P) (S : Finset P) (x : P) : Prop where
  low : x 1 < a 1
  ne : x 0 ≠ z 0
  short : |x 0 - z 0| < horiz z S / 3
  off : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → turn v w x ≠ 0
  lev : ∀ v ∈ S, v 1 ≠ x 1
  rat : OnCirc a b x → ¬ FiveSingleBlindRat a b x
  disc : InDisc a b z
  kind : (¬ OnCirc a b z ∧ x 1 < z 1 ∧ (OnCirc a b x ∨ (FiveQuietWhy z S ∧ ∀ v ∈ S, v 0 = z 0 → v 1 < z 1 → v 1 < x 1))) ∨
    (OnCirc a b z ∧ InDisc a b x ∧ (OnCirc a b x ∨ Clean a b S) ∧ (FiveSingleBlindRat a b z ∨ Blocks5 a b z S))

theorem fiveQuiet_near {v : P} (hv : v ∈ S) (h0 : v 0 = z 0) : near z S ≤ |v 1 - z 1| := by
  have h : near z S ≤ dist v z := by
    unfold near lowOf
    rw [dite_eq_left ⟨v, hv⟩]
    exact Finset.inf'_le _ hv
  rwa [EuclideanSpace.dist_eq, Fin.sum_univ_two, h0, dist_self, Real.dist_eq, sq_abs, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs] at h

/-- **The move**, for every choice, unless the robot is on the circle and sees nobody off it.  Generalises `fiveSingleBlind_frame` to any number of robots in sight. -/
theorem fiveQuiet_frame (hm : 0 < m) (hχ : Chooser χ) (hl : a 1 = b 1) (hab : a 0 < b 0) (ha : a ∈ V.image Prod.fst) (hb : b ∈ V.image Prod.fst)
    (hz : z ∉ V.image Prod.fst) (hlt : z 1 < a 1) (hnc : OnCirc a b z → ∃ w, Loose a b (V.image Prod.fst) w)
    (hne : midRule5By χ a b z V (V.image Prod.fst) ≠ z) : FiveQuietTo a b z (V.image Prod.fst) (midRule5By χ a b z V (V.image Prod.fst)) := by
  have hc : ∃ q ∈ V.image Prod.fst, q 0 ≠ z 0 := by
    by_cases h : a 0 = z 0
    · exact ⟨b, hb, fun h' => by linarith⟩
    · exact ⟨a, ha, h⟩
  have rat : ∀ {T : Finset P} {x : P}, a ∈ T → b ∈ T → x 1 < a 1 → Good5 T z x → OnCirc a b x → ¬ FiveSingleBlindRat a b x := fun {T x} ha hb hx hG hC ⟨r, hr⟩ => by
    have e : ∀ v, out z v 1 = v := fun v => P_ext (by simp [out]) (by simp [out])
    have := hG.1 a ha b hb 1 1 le_rfl le_rfl
    simp only [e] at this
    exact this hl hlt.ne' hab (FourRise.ratPt_of hab hC hx hr)
  have circ_in : ∀ x, OnCirc a b x → InDisc a b x := fun x h => le_of_eq h
  unfold midRule5By at hne ⊢
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne] at hne ⊢
  by_cases c1 : a 1 < z 1 ∨ ∃ q, Above a b (V.image Prod.fst) q
  · rw [ite_eq_left c1] at hne; exact absurd rfl hne
  rw [ite_eq_right c1] at hne ⊢
  by_cases c2 : OnCirc a b z
  · rw [ite_eq_left c2] at hne ⊢
    obtain ⟨w, hw⟩ := hnc c2
    have slide : FiveSingleBlindRat a b z ∨ Blocks5 a b z (V.image Prod.fst) →
        FiveQuietTo a b z (V.image Prod.fst) (slide5By χ a b z (V.image Prod.fst)) := fun h => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := fiveSingleBlind_slide hχ hl hab ha hb hz c2 hlt
      have hG := slide5_good5 hχ hab ha hb hz c2 hlt
      exact ⟨h2, h3, h4, hG.2.2, hG.2.1, rat ha hb h2 hG, circ_in _ c2, Or.inr ⟨c2, circ_in _ h1, Or.inl h1, h⟩⟩
    unfold circleRule5By at hne ⊢
    by_cases d1 : (∀ q, ¬ Loose a b (V.image Prod.fst) q) ∨ (Clean a b (V.image Prod.fst) ∧ LegalAt a b z V)
    · rw [ite_eq_left d1] at hne ⊢
      obtain ⟨hK, hL⟩ := d1.resolve_left fun h => h w hw
      have key : ∀ A, act3 (chart (viewAt a b z V)) (Apart3 (viewAt a b z V)) = A →
          perform3 (viewAt a b z V) a b z (V.image Prod.fst) A ≠ z →
          FiveQuietTo a b z (V.image Prod.fst) (perform3 (viewAt a b z V) a b z (V.image Prod.fst) A) := by
        intro A h hne
        cases A with
        | stay => exact absurd rfl hne
        | project => exact absurd h (fiveSingleBlind_project hL)
        | go u =>
          rcases long_circ V hab (not_exists.1 (not_or.1 c1).2) d1 h w hw.1 with e | e | e
          · exact absurd e hw.2.1
          · exact absurd e hw.2.2.1
          · exact absurd e.1 hw.2.2.2.2
        | jump r =>
          obtain ⟨-, hU, hr⟩ := act3_jump h
          obtain ⟨r0, r1, r2⟩ := dive_strip hm hab V hL hU
          rw [← hr] at r0 r1 r2
          have hG := good5_of_good (dive_good hm hab ha hb c2 hlt r0 r1 r2).1
          obtain ⟨k1, k2⟩ := fiveSingleBlind_dive hm hab ha hb c2 hlt r0 r1 r2
          obtain ⟨k3, k4⟩ := dive_column hm hab ha hb c2 hlt r
          rw [horiz_insert] at k4
          have ins : ∀ {v}, v ∈ V.image Prod.fst → v ∈ insert z (V.image Prod.fst) := fun h => Finset.mem_insert_of_mem h
          have hrat : FiveSingleBlindRat a b z := by
            have hi := hL.1.1.2.2 hU.1.1 hU.1.2
            rw [StageGrid.idx_num (chart_n hm)] at hi
            exact FourStates.rat_of_idx hm hi hU.1.1
          exact ⟨k1, k3, k4, fun v hv w hw => hG.2.2 v (ins hv) w (ins hw), fun v hv => hG.2.1 v (ins hv), rat (ins ha) (ins hb) k1 hG, circ_in _ c2,
            Or.inr ⟨c2, k2, Or.inr hK, Or.inl hrat⟩⟩
      exact key _ rfl hne
    rw [ite_eq_right d1] at hne ⊢
    by_cases d2 : Blocks5 a b z (V.image Prod.fst)
    · rw [ite_eq_left d2]; exact slide (Or.inr d2)
    rw [ite_eq_right d2] at hne ⊢
    split_ifs at hne ⊢ with d3 d4
    · exact absurd rfl hne
    · exact slide (Or.inl d4)
    · exact absurd rfl hne
  · rw [ite_eq_right c2] at hne ⊢
    unfold looseRule5By at hne ⊢
    by_cases d1 : InDisc a b z
    swap
    · rw [ite_eq_left d1] at hne; exact absurd rfl hne
    rw [ite_eq_right (not_not.2 d1)] at hne ⊢
    split_ifs at hne ⊢ with d2 d3
    · exact absurd rfl hne
    · obtain ⟨h1, h2, h3⟩ := fiveSingleBlind_sink (a := a) (b := b) hχ hc hz
      have hG := sink_good5 (a := a) (b := b) hχ hc hz
      refine ⟨h1.trans hlt, h2, h3, hG.2.2, hG.2.1, rat ha hb (h1.trans hlt) hG, d1, Or.inl ⟨c2, h1, Or.inr ⟨d3, fun v hv v0 v1 => ?_⟩⟩⟩
      have k1 := (sink_low (a := a) (b := b) hχ hc hz).2
      have k2 := fiveQuiet_near hv v0
      rw [abs_of_neg (sub_neg.2 v1)] at k2
      have k3 := min_le_left (near z (V.image Prod.fst)) (horiz z (V.image Prod.fst))
      linarith
    · obtain ⟨h1, h2, h3, h4, h5⟩ := fiveSingleBlind_down hχ hl hab hc d1 c2 hlt
      have hG := down_good5 hχ hc hab d1 c2
      exact ⟨h2, h3, h4, hG.2.2, hG.2.1, rat ha hb h2 hG, d1, Or.inl ⟨c2, (down_low hχ hc hab d1 c2 hlt).2, Or.inl h1⟩⟩

end Frame

/-! ## The same in the plane, for a state with two level ends above all others -/

section State

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {e f i j k u v w : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x : P}

/-- The two reasons to sink, for the robot `j`. -/
def FiveQuietReason (p : Config n) (j : Fin n) : Prop :=
  (∃ k, k ≠ j ∧ SeesOpaque p j k ∧ p k 0 = p j 0 ∧ p k 1 < p j 1) ∨
    ∃ k l, SeesOpaque p j k ∧ SeesOpaque p j l ∧ p k 1 = p j 1 ∧ p l 1 = p j 1 ∧ p k 0 < p j 0 ∧ p j 0 < p l 0

/-- `FiveQuietTo` in the plane, for the ends `e`, `f`.  The step is short against the columns of ALL robots. -/
structure FiveQuietMove (p : Config n) (e f j : Fin n) (x : P) : Prop where
  low : x 1 < p e 1
  ne : x 0 ≠ p j 0
  short : ∀ r, p r 0 ≠ p j 0 → |x 0 - p j 0| < |p r 0 - p j 0| / 3
  off : ∀ v w, v ≠ j → w ≠ j → v ≠ w → SeesOpaque p j v → SeesOpaque p j w → turn (p v) (p w) x ≠ 0
  lev : ∀ v, v ≠ j → SeesOpaque p j v → p v 1 ≠ x 1
  rat : OnCirc (p e) (p f) x → ¬ FiveSingleBlindRat (p e) (p f) x
  disc : InDisc (p e) (p f) (p j)
  kind : (¬ OnCirc (p e) (p f) (p j) ∧ x 1 < p j 1 ∧ (OnCirc (p e) (p f) x ∨
      (FiveQuietReason p j ∧ ∀ v, v ≠ j → SeesOpaque p j v → p v 0 = p j 0 → p v 1 < p j 1 → p v 1 < x 1))) ∨
    (OnCirc (p e) (p f) (p j) ∧ InDisc (p e) (p f) x ∧
      (OnCirc (p e) (p f) x ∨ ∀ k, k ≠ j → SeesOpaque p j k → k ≠ e → k ≠ f → InDisc (p e) (p f) (p k)) ∧
      (FiveSingleBlindRat (p e) (p f) (p j) ∨ ∃ u, u ≠ j ∧ SeesOpaque p j u ∧ ¬ InDisc (p e) (p f) (p u) ∧ (turn (p e) (p u) (p j) = 0 ∨ turn (p f) (p u) (p j) = 0)))

theorem fiveQuiet_turn_flip {t : ℝ} (u v w : P) : turn (Program.flip t u) (Program.flip t v) (Program.flip t w) = t * turn u v w := by
  unfold turn; simp only [flip_zero', flip_one']; ring

theorem fiveQuiet_rat_flip {t : ℝ} (ht : t = 1 ∨ t = -1) (A B y : P) :
    FiveSingleBlindRat (Program.flip t A) (Program.flip t B) (Program.flip t y) ↔ FiveSingleBlindRat A B y := by
  have h : |t * B 0 - t * A 0| = |B 0 - A 0| := by
    rw [← mul_sub, abs_mul]; rcases ht with h | h <;> rw [h] <;> norm_num
  unfold FiveSingleBlindRat Program.unit radius
  simp only [flip_zero', flip_one', h]

theorem fiveQuiet_rat_swap {A B y : P} (hl : A 1 = B 1) : FiveSingleBlindRat A B y ↔ FiveSingleBlindRat B A y := by
  unfold FiveSingleBlindRat Program.unit radius
  simp only [abs_sub_comm (B 0) (A 0), hl]

theorem fiveQuiet_disc_flip {t : ℝ} (ht : t = 1 ∨ t = -1) (A B y : P) :
    InDisc (Program.flip t A) (Program.flip t B) (Program.flip t y) ↔ InDisc A B y := by
  unfold InDisc midX radius
  simp only [flip_zero', flip_one']
  have h : |t * B 0 - t * A 0| = |B 0 - A 0| := by
    rw [← mul_sub, abs_mul]; rcases ht with h | h <;> rw [h] <;> norm_num
  rw [h]
  have h2 : (t * y 0 - (t * A 0 + t * B 0) / 2) ^ 2 = (y 0 - (A 0 + B 0) / 2) ^ 2 := by rcases ht with h | h <;> rw [h] <;> ring
  rw [h2]

theorem fiveQuiet_disc_swap {A B y : P} (hl : A 1 = B 1) : InDisc A B y ↔ InDisc B A y := by
  unfold InDisc midX radius
  rw [add_comm (A 0) (B 0), abs_sub_comm (B 0) (A 0), hl]

/-- The base of the frame of a robot. -/
theorem fiveQuiet_base (H : Pair o p e f) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ a b, ((a = f ∧ b = e) ∨ (a = e ∧ b = f)) ∧ Base (fl s p) a b ∧ ∀ i, i ≠ a → i ≠ b → fl s p i 1 < fl s p a 1 := by
  have key : ∀ {q : Config n} {e f : Fin n}, Pair 1 q e f → Base q f e ∧ ∀ i, i ≠ f → i ≠ e → q i 1 < q f 1 := fun {q e f} K => by
    have l := K.lt
    refine ⟨⟨K.lev, fun r hr => ?_, fun r hr => ?_, fun r h1 h2 => ?_, K.ne⟩, fun i h1 h2 => by rw [K.lev]; exact K.low i h2 h1⟩
    · by_cases h : r = e
      · rw [h]; linarith
      · linarith [(K.strict h hr).1]
    · by_cases h : r = f
      · rw [h]; linarith
      · linarith [(K.strict hr h).2]
    · rw [K.lev]; exact (K.low r h2 h1).ne
  have G := H.flip hs
  rcases G.ho with h | h
  · rw [h] at G
    obtain ⟨B, l⟩ := key G
    exact ⟨f, e, Or.inl ⟨rfl, rfl⟩, B, l⟩
  · rw [h] at G
    have G' := Pair.swap G
    rw [neg_neg] at G'
    obtain ⟨B, l⟩ := key G'
    exact ⟨e, f, Or.inr ⟨rfl, rfl⟩, B, l⟩

/-- **The move of a robot below two level ends that sees one of them**, for every choice, unless it is on the circle and sees nobody off it: it sees both ends, and
`FiveQuietMove` holds. -/
theorem fiveQuiet_move (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f)
    (so : SeesOpaque p j e ∨ SeesOpaque p j f)
    (hnc : OnCirc (p e) (p f) (p j) → ∃ w, w ≠ j ∧ w ≠ e ∧ w ≠ f ∧ SeesOpaque p j w ∧ ¬ OnCirc (p e) (p f) (p w))
    (hj : step5 χ n m col τ s p j ≠ p j) : SeesOpaque p j e ∧ SeesOpaque p j f ∧ FiveQuietMove p e f j (step5 χ n m col τ s p j) := by
  have hσ : j ∈ τ := by by_contra h; exact hj (ite_eq_right h)
  obtain ⟨se, sf, -, -⟩ := (pair_mid (m := m) (col := col) (τ := τ) hχ hp H hs je jf so).resolve_left hj
  refine ⟨se, sf, ?_⟩
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  obtain ⟨a, b, hAB, B, low⟩ := fiveQuiet_base H (hs j)
  have hq := fl_inj (hs j) hp
  have ja : j ≠ a := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have jb : j ≠ b := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have sv : ∀ i, SeesOpaque (fl (s j) p) j i ↔ SeesOpaque p j i := fun i => sees_flip (hs j) p j i
  have sa : SeesOpaque p j a := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have sb : SeesOpaque p j b := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have hr := (mid5_sees (col := col) (χ := χ) B ja jb ((sv a).2 sa) ((sv b).2 sb)).1
  have hx : Program.flip (s j) (step5 χ n m col τ s p j) = rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) := by
    rw [e1]; exact Program.flip_flip (hs j) _
  have k0 : ∀ i, fl (s j) p i = Program.flip (s j) (p i) := fun i => rfl
  have lev := H.lev
  have cv : ∀ y, OnCirc (fl (s j) p a) (fl (s j) p b) (Program.flip (s j) y) ↔ OnCirc (p e) (p f) y := fun y => by
    rw [k0, k0, fiveEndlessRun_circ_flip (hs j)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveEndlessRun_circ_swap lev
  have dv : ∀ y, InDisc (fl (s j) p a) (fl (s j) p b) (Program.flip (s j) y) ↔ InDisc (p e) (p f) y := fun y => by
    rw [k0, k0, fiveQuiet_disc_flip (hs j)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveQuiet_disc_swap lev
  have rv : ∀ y, FiveSingleBlindRat (fl (s j) p a) (fl (s j) p b) (Program.flip (s j) y) ↔ FiveSingleBlindRat (p e) (p f) y := fun y => by
    rw [k0, k0, fiveQuiet_rat_flip (hs j)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveQuiet_rat_swap lev
  have mem : ∀ i, i ≠ j → SeesOpaque p j i → fl (s j) p i ∈ (globalView col (fl (s j) p) j).image Prod.fst := fun i h h' => mem_vis.2 ⟨i, h, (sv i).2 h', rfl⟩
  have s0 : s j ≠ 0 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have ss : s j * s j = 1 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have sabs : |s j| = 1 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have a1 : p a 1 = p e 1 := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]; exact lev
  have ab_low : ∀ i, i ≠ a → i ≠ b → i ≠ e ∧ i ≠ f := fun i h1 h2 => by
    rcases hAB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] at h1 <;> rw [h4] at h2 <;> exact ⟨by assumption, by assumption⟩
  have ab_low' : ∀ i, i ≠ e → i ≠ f → i ≠ a ∧ i ≠ b := fun i h1 h2 => by
    rcases hAB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4] <;> exact ⟨by assumption, by assumption⟩
  have M := fiveQuiet_frame (V := globalView col (fl (s j) p) j) (Fin.pos (col j)) hχ B.level B.lt (mem a ja.symm sa) (mem b jb.symm sb) (own_not hq) (low j ja jb) (fun h => by
    obtain ⟨w, wj, we, wf, sw, hw⟩ := hnc ((cv _).1 h)
    obtain ⟨wa, wb⟩ := ab_low' w we wf
    exact ⟨_, mem w wj sw, hq.ne wa, hq.ne wb, low w wa wb, fun h => hw ((cv _).1 h)⟩) (by
      rw [← hr]; intro h; refine hj ?_
      rw [e1, h]; exact Program.flip_flip (hs j) _)
  rw [← hr, ← hx] at M
  have why : FiveQuietWhy (fl (s j) p j) ((globalView col (fl (s j) p) j).image Prod.fst) ↔ FiveQuietReason p j := by
    constructor
    · rintro (⟨y, hy, h0, h1⟩ | ⟨⟨y, hy, h1, h0⟩, y', hy', h1', h0'⟩)
      · obtain ⟨k, kj, sk, rfl⟩ := mem_vis.1 hy
        exact Or.inl ⟨k, kj, (sv k).1 sk, mul_left_cancel₀ s0 (by simpa only [flip_zero'] using h0), by simpa only [flip_one'] using h1⟩
      · obtain ⟨k, kj, sk, rfl⟩ := mem_vis.1 hy
        obtain ⟨l, lj, sl, rfl⟩ := mem_vis.1 hy'
        simp only [flip_zero', flip_one'] at h0 h1 h0' h1'
        rcases hs j with h | h <;> rw [h] at h0 h0'
        · exact Or.inr ⟨k, l, (sv k).1 sk, (sv l).1 sl, h1, h1', by linarith, by linarith⟩
        · exact Or.inr ⟨l, k, (sv l).1 sl, (sv k).1 sk, h1', h1, by linarith, by linarith⟩
    · rintro (⟨k, kj, sk, h0, h1⟩ | ⟨k, l, sk, sl, h1, h1', h0, h0'⟩)
      · exact Or.inl ⟨_, mem k kj sk, by simp only [flip_zero', h0], by simpa only [flip_one'] using h1⟩
      · have kj : k ≠ j := fun h => by rw [h] at h0; exact lt_irrefl _ h0
        have lj : l ≠ j := fun h => by rw [h] at h0'; exact lt_irrefl _ h0'
        rcases hs j with h | h
        · exact Or.inr ⟨⟨_, mem k kj sk, by simpa only [flip_one'] using h1, by simp only [flip_zero', h]; linarith⟩, _, mem l lj sl,
            by simpa only [flip_one'] using h1', by simp only [flip_zero', h]; linarith⟩
        · exact Or.inr ⟨⟨_, mem l lj sl, by simpa only [flip_one'] using h1', by simp only [flip_zero', h]; linarith⟩, _, mem k kj sk,
            by simpa only [flip_one'] using h1, by simp only [flip_zero', h]; linarith⟩
  have m0 := M.short
  refine ⟨?_, ?_, fun r hr => ?_, fun v w vj wj vw sv' sw' h => ?_, fun v vj sv' h => ?_, fun h h' => ?_, (dv _).1 M.disc, ?_⟩
  · have := M.low; simp only [flip_one'] at this; rwa [a1] at this
  · intro h; refine M.ne ?_; simp only [flip_zero', h]
  · have h1 := FiveDistinct.horiz_all (col := col) hq (i := j) (r := r) (by simp only [flip_zero']; exact fun h => hr (mul_left_cancel₀ s0 h))
    simp only [flip_zero', ← mul_sub, abs_mul, sabs, one_mul] at m0 h1
    linarith
  · refine M.off _ (mem v vj sv') _ (mem w wj sw') (hq.ne vw) ?_
    rw [k0, k0, fiveQuiet_turn_flip, h, mul_zero]
  · exact M.lev _ (mem v vj sv') (by simpa only [flip_one'] using h)
  · exact M.rat ((cv _).2 h) ((rv _).2 h')
  · rcases M.kind with ⟨h1, h0, h2⟩ | ⟨h1, h2, h3, h4⟩
    · refine Or.inl ⟨fun h => h1 ((cv _).2 h), by simpa only [flip_one'] using h0, h2.imp (cv _).1 fun h => ⟨why.1 h.1, fun v vj sv' v0 v1 => ?_⟩⟩
      have := h.2 _ (mem v vj sv') (by simp only [flip_zero', v0]) (by simpa only [flip_one'] using v1)
      simpa only [flip_one'] using this
    · refine Or.inr ⟨(cv _).1 h1, (dv _).1 h2, h3.imp (cv _).1 fun hK k kj sk ke kf => ?_, h4.imp (rv _).1 ?_⟩
      · obtain ⟨ka, kb⟩ := ab_low' k ke kf
        by_cases hC : OnCirc (p e) (p f) (p k)
        · exact le_of_eq hC
        · exact (dv _).1 (hK.2 _ ⟨mem k kj sk, hq.ne ka, hq.ne kb, low k ka kb, fun h => hC ((cv _).1 h)⟩)
      · rintro ⟨y, hy, hD, -, z, hz, ht, -⟩
        obtain ⟨u, uj, su, rfl⟩ := mem_vis.1 hy.1
        refine ⟨u, uj, (sv u).1 su, fun h => hD ((dv _).2 h), ?_⟩
        have hz : z = fl (s j) p a ∨ z = fl (s j) p b := by simpa using hz
        have tr : ∀ i, turn (fl (s j) p i) (fl (s j) p u) (fl (s j) p j) = 0 → turn (p i) (p u) (p j) = 0 := fun i h => by
          rw [k0, k0, k0, fiveQuiet_turn_flip] at h; exact (mul_eq_zero.1 h).resolve_left s0
        rcases hz with h | h <;> rw [h] at ht <;> have ht := tr _ ht <;> rcases hAB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp only [h3, h4] at ht
        · exact Or.inr ht
        · exact Or.inl ht
        · exact Or.inl ht
        · exact Or.inr ht

/-! ## A robot on the circle that sees nobody off it, and a robot that sees neither end -/

theorem fiveQuiet_slide (a b z : P) (S : Finset P) :
    ∃ w : ℝ × ℝ, Unit2 w ∧ slide a b z S = lower a b (z 0 + away a b z * w.1 * slideStep a b z S) :=
  ⟨chooseTwo fun w => Good S z (lower a b (z 0 + away a b z * w.1 * slideStep a b z S)), chooseTwo_unit _, rfl⟩

/-- **On the circle, with a complete view**: the robot stays, goes to another place of the circle, or goes inside from a rational place. -/
theorem fiveQuiet_full {q : Config n} {a b : Fin n} (hm : 0 < m) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) (hlt : q i 1 < q a 1) (hC : OnCirc (q a) (q b) (q i))
    (hall : AllCirc (q a) (q b) ((globalView col q i).image Prod.fst)) :
    midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) = q i ∨
      (midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) 1 < q a 1 ∧
        (OnCirc (q a) (q b) (midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst)) ∨
          (FiveSingleBlindRat (q a) (q b) (q i) ∧
            InDisc (q a) (q b) (midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst))))) := by
  have hz := own_not (col := col) (i := i) hq
  have ha : q a ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨a, ia.symm, sa, rfl⟩
  have hb : q b ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨b, ib.symm, sb, rfl⟩
  have hA : ∀ y, ¬ Above (q a) (q b) ((globalView col q i).image Prod.fst) y := fun y ⟨h1, h2, h3, h4⟩ => by
    rcases hall y h1 with h | h | h
    · exact h2 h
    · exact h3 h
    · exact absurd h.2 (not_lt.2 h4)
  have hL : ∀ y, ¬ Loose (q a) (q b) ((globalView col q i).image Prod.fst) y := fun y ⟨h1, h2, h3, _, h5⟩ => by
    rcases hall y h1 with h | h | h
    · exact h2 h
    · exact h3 h
    · exact h5 h.1
  unfold midRule5By
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne, ite_eq_right (not_or.2 ⟨not_lt.2 hlt.le, not_exists.2 hA⟩), ite_eq_left hC]
  unfold circleRule5By
  rw [ite_eq_left (Or.inl hL)]
  cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
  | stay => exact Or.inl rfl
  | project =>
    obtain ⟨w, hw, e⟩ : ∃ w : ℝ × ℝ, Unit2 w ∧ slide (q a) (q b) (q i) ((globalView col q i).image Prod.fst) =
        lower (q a) (q b) (q i 0 + away (q a) (q b) (q i) * w.1 * slideStep (q a) (q b) (q i) ((globalView col q i).image Prod.fst)) := fiveQuiet_slide _ _ _ _
    obtain ⟨h1, h2⟩ := FourRise.slide_place hab ha hb hz hC hlt hw.1.1 hw.1.2
    refine Or.inr ⟨(congrArg (fun y : P => y 1) e).trans_lt h2, Or.inl ?_⟩
    show OnCirc _ _ (slide _ _ _ _)
    rw [e]; exact h1
  | jump r =>
    obtain ⟨hL', hU, hr⟩ := act3_jump h
    obtain ⟨r0, r1, r2⟩ := dive_strip hm hab _ hL' hU
    rw [← hr] at r0 r1 r2
    obtain ⟨k1, k2⟩ := fiveSingleBlind_dive hm hab ha hb hC hlt r0 r1 r2
    have hi := hL'.1.1.2.2 hU.1.1 hU.1.2
    rw [StageGrid.idx_num (chart_n hm)] at hi
    exact Or.inr ⟨k1, Or.inr ⟨FourStates.rat_of_idx hm hi hU.1.1, k2⟩⟩
  | go u =>
    obtain ⟨ca, cb⟩ := circ_ends (q := q) hl
    have hi : i ∈ Bod q a b := mem_bod.2 ⟨ia, ib, hC⟩
    have si : ∀ j, j ≠ i → SeesOpaque q i j → OnCirc (q a) (q b) (q j) := fun j h1 h2 => by
      rcases hall _ (mem_vis.2 ⟨j, h1, h2, rfl⟩) with h | h | h
      · rw [h]; exact ca
      · rw [h]; exact cb
      · exact h.1
    have hlow : ∀ j ∈ Bod q a b, q j 1 < q a 1 := fun j hj => by
      by_cases e : j = i
      · rw [e]; exact hlt
      obtain ⟨j1, j2, j3⟩ := mem_bod.1 hj
      rcases hall _ (mem_vis.2 ⟨j, e, long_sees_circ hq hC si j3 e, rfl⟩) with h | h | h
      · exact absurd (hq h) j1
      · exact absurd (hq h) j2
      · exact h.2
    have hN : (cv q col a b i).n = (Num q m a b).n := (chart_n hm).trans (view_num hm hq hl hab hC si)
    have H := reads_cv (col := col) hm hq hl hab hi si hlow
    have hN0 : ∀ j ∈ Bod q a b, (cp (Num q m a b) (q a) (q b) (q j)).2 < 0 := fun j hj => (cp_low hm hab (mem_bod.1 hj).2.2 (hlow j hj)).2
    have hB := bod_lt (q := q) hm (hN.trans (num_n hm))
    rcases H.act_prot hm hN0 hB h with h' | ⟨hT, -, -⟩
    · left
      replace h' : u = cp (Num q m a b) (q a) (q b) (q i) := h'
      rw [← cp_num (view_num (col := col) hm hq hl hab hC si)] at h'
      have hR := (radius_pos' hab).ne'
      have h3 : bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u = Program.unit (q a) (q b) (q i) := by
        rw [h']; exact bend_back hm _
      show Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
        (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u)) = q i
      rw [h3]
      refine P_ext ?_ ?_
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
      · simp only [Program.perform, Program.unit]; simp; field_simp; ring
    · obtain ⟨h1, h2, -⟩ := go_spec (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm (z := q i) ((globalView col q i).image Prod.fst) hab hT
      exact Or.inr ⟨h2, Or.inl h1⟩

/-- **A robot that sees only two level robots**, one on each side above it, and is in the disc over them: it stays, or it lands in this disc below them. -/
theorem fiveQuiet_two {q : Config n} {a b : Fin n} (hm : 0 < m) (hχ : Chooser χ) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) (hlt : q i 1 < q a 1) (hD : InDisc (q a) (q b) (q i)) (only : ∀ k, k ≠ i → SeesOpaque q i k → k = a ∨ k = b) :
    midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) = q i ∨
      (midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) 1 < q a 1 ∧
        InDisc (q a) (q b) (midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst))) := by
  have S : ∀ y ∈ (globalView col q i).image Prod.fst, y = q a ∨ y = q b := fun y hy => by
    obtain ⟨k, k1, k2, rfl⟩ := mem_vis.1 hy
    exact (only k k1 k2).imp (fun h => by rw [h]) fun h => by rw [h]
  by_cases hC : OnCirc (q a) (q b) (q i)
  · refine (fiveQuiet_full hm hq hl hab ia ib sa sb hlt hC fun y hy => (S y hy).imp id Or.inl).imp id fun h => ⟨h.1, ?_⟩
    rcases h.2 with h | h
    · exact le_of_eq h
    · exact h.2
  have hb : q b ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨b, ib.symm, sb, rfl⟩
  have ha : q a ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨a, ia.symm, sa, rfl⟩
  unfold midRule5By
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne, ite_eq_right (not_or.2 ⟨not_lt.2 hlt.le, not_exists.2 fun y h =>
    (S y h.1).elim h.2.1 h.2.2.1⟩), ite_eq_right hC]
  unfold looseRule5By
  rw [ite_eq_right (not_not.2 hD)]
  by_cases c1 : Clean (q a) (q b) ((globalView col q i).image Prod.fst) ∧ 1 < (viewAt (q a) (q b) (q i) (globalView col q i)).k ∧ LegalAt (q a) (q b) (q i) (globalView col q i)
  · rw [ite_eq_left c1]; exact Or.inl rfl
  have c2 : ¬ ((∃ y ∈ (globalView col q i).image Prod.fst, y 0 = q i 0 ∧ y 1 < q i 1) ∨ Flanked ((globalView col q i).image Prod.fst) (q i)) := by
    rintro (⟨y, hy, -, h⟩ | ⟨⟨y, hy, h, -⟩, -⟩) <;> rcases S y hy with e | e <;> rw [e] at h <;> linarith
  rw [ite_eq_right c1, ite_eq_right c2]
  have hc : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0 := by
    by_cases h : q a 0 = q i 0
    · exact ⟨_, hb, fun h' => by linarith⟩
    · exact ⟨_, ha, h⟩
  obtain ⟨h1, h2⟩ := down_low (S := (globalView col q i).image Prod.fst) hχ hc hab hD hC hlt
  exact Or.inr ⟨h2.trans hlt, le_of_eq h1⟩

/-! ## Who is hidden, and the kinds of moves of five robots -/

/-- The robots that are no ends. -/
def fiveQuietInner (a b : Fin n) : Finset (Fin n) := Finset.univ.filter fun j => j ≠ a ∧ j ≠ b

variable {a b c d l : Fin n}

theorem fiveQuiet_inner : j ∈ fiveQuietInner a b ↔ j ≠ a ∧ j ≠ b := by simp [fiveQuietInner]

theorem fiveQuiet_card (hn : n = 5) (hab : a ≠ b) : (fiveQuietInner a b).card ≤ 3 := by
  have h : fiveQuietInner a b = (Finset.univ.erase a).erase b := by
    ext j; simp only [fiveQuietInner, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; exact and_comm
  rw [h, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hn]

/-- Of three robots between the ends there is no fourth one. -/
theorem fiveQuiet_third (few : (fiveQuietInner a b).card ≤ 3) (hi : i ∈ fiveQuietInner a b) (hj : j ∈ fiveQuietInner a b) (hk : k ∈ fiveQuietInner a b) (hl : l ∈ fiveQuietInner a b)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : l = i ∨ l = j ∨ l = k := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : ({l, i, j, k} : Finset (Fin n)) ⊆ fiveQuietInner a b := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have h5 := Finset.card_le_card h4
  rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]), Finset.card_insert_of_notMem (by simp [ij, ik]), Finset.card_insert_of_notMem (by simp [jk]), Finset.card_singleton] at h5
  omega

theorem fiveQuiet_lt (H : Pair (-1) p a b) : p a 0 < p b 0 := by linarith [H.lt]

theorem fiveQuiet_strict (H : Pair (-1) p a b) (hj : j ∈ fiveQuietInner a b) : p a 0 < p j 0 ∧ p j 0 < p b 0 := by
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  obtain ⟨h1, h2⟩ := H.strict ja jb
  exact ⟨by linarith, by linarith⟩

theorem fiveQuiet_low (H : Pair (-1) p a b) (hj : j ∈ fiveQuietInner a b) : p j 1 < p a 1 := H.low j (fiveQuiet_inner.1 hj).1 (fiveQuiet_inner.1 hj).2

theorem fiveQuiet_top (H : Pair (-1) p a b) (j : Fin n) : p j 1 ≤ p a 1 := by
  by_cases ja : j = a
  · rw [ja]
  by_cases jb : j = b
  · rw [jb, H.lev]
  · exact (H.low j ja jb).le

/-- Whoever hides one robot from another one is no end. -/
theorem fiveQuiet_hider (hp : Function.Injective p) (H : Pair (-1) p a b) (h1 : p j 1 < p a 1 ∨ p k 1 < p a 1) (h : ¬ SeesOpaque p j k) :
    ∃ l ∈ fiveQuietInner a b, l ≠ j ∧ l ≠ k ∧ StageInside.Between p j l k ∧ SeesOpaque p j l := by
  obtain ⟨l, l1, l2, l3, l4⟩ := StageInside.nearest hp h
  refine ⟨l, ?_, l1, l2, l3, l4⟩
  obtain ⟨t, t0, t1, -, e⟩ := l3
  have hj := fiveQuiet_top H j
  have hk := fiveQuiet_top H k
  have : p l 1 < p a 1 := by
    rw [e]
    rcases h1 with h1 | h1
    · nlinarith [mul_nonneg t0.le (sub_nonneg.2 hk), mul_pos (sub_pos.2 t1) (sub_pos.2 h1)]
    · nlinarith [mul_pos t0 (sub_pos.2 h1), mul_nonneg (sub_pos.2 t1).le (sub_nonneg.2 hj)]
  refine fiveQuiet_inner.2 ⟨fun h => ?_, fun h => ?_⟩
  · rw [h] at this; exact lt_irrefl _ this
  · rw [h, H.lev] at this; exact lt_irrefl _ this

theorem fiveQuiet_between_turn (h : StageInside.Between p i l j) : turn (p i) (p l) (p j) = 0 := by
  obtain ⟨t, -, -, e0, e1⟩ := h
  unfold turn; rw [e0, e1]; ring

/-- **No line meets a circle in three places.** -/
theorem fiveQuiet_three {A B x y z : P} (hx : OnCirc A B x) (hy : OnCirc A B y) (hz : OnCirc A B z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : turn x y z ≠ 0 := by
  intro h
  unfold OnCirc at hx hy hz
  unfold turn at h
  generalize midX A B = o0 at hx hy hz
  generalize radius A B = ρ at hx hy hz
  have e0 : ∀ u v : P, u ≠ v → 0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := fun u v huv => by
    by_contra h'
    have q0 := sq_nonneg (v 0 - u 0)
    have q1 := sq_nonneg (v 1 - u 1)
    have z0 := pow_eq_zero_iff two_ne_zero |>.1 (show (v 0 - u 0) ^ 2 = 0 by linarith)
    have z1 := pow_eq_zero_iff two_ne_zero |>.1 (show (v 1 - u 1) ^ 2 = 0 by linarith)
    exact huv (P_ext (by linarith) (by linarith))
  have hd := e0 x y xy
  have hg := e0 x z xz
  have hyz := e0 y z yz
  have k0 : ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) * (z 0 - x 0) = ((z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2) * (y 0 - x 0) := by
    linear_combination (z 0 - x 0) * (hy - hx) - (y 0 - x 0) * (hz - hx) + 2 * (x 1 - A 1) * h
  have k1 : ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) * (z 1 - x 1) = ((z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2) * (y 1 - x 1) := by
    linear_combination (z 1 - x 1) * (hy - hx) - (y 1 - x 1) * (hz - hx) - 2 * (x 0 - o0) * h
  have d1 : (y 0 - x 0) * (z 0 - x 0) + (y 1 - x 1) * (z 1 - x 1) = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
    refine mul_left_cancel₀ hg.ne' ?_
    linear_combination -(z 0 - x 0) * k0 - (z 1 - x 1) * k1
  have d2 : (y 0 - x 0) * (z 0 - x 0) + (y 1 - x 1) * (z 1 - x 1) = (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2 := by
    refine mul_left_cancel₀ hd.ne' ?_
    linear_combination (y 0 - x 0) * k0 + (y 1 - x 1) * k1
  nlinarith

/-- **A small disc over two hiders is in the disc over the ends**: `u` is on the way from `z` to `A`, `w` on the way from `z` to `B`, and the two are level. -/
theorem fiveQuiet_homo {A B z u w x : P} {t s : ℝ} (hl : A 1 = B 1) (hz : z 1 < A 1) (t0 : 0 < t) (t1 : t < 1) (u0 : u 0 = z 0 + t * (A 0 - z 0)) (u1 : u 1 = z 1 + t * (A 1 - z 1))
    (w0 : w 0 = z 0 + s * (B 0 - z 0)) (w1 : w 1 = z 1 + s * (B 1 - z 1)) (huw : u 1 = w 1) (hD : (z 1 - u 1) ^ 2 ≤ (z 0 - u 0) * (w 0 - z 0)) :
    (z 1 - A 1) ^ 2 ≤ (z 0 - A 0) * (B 0 - z 0) ∧ (x ≠ z → (x 1 - u 1) ^ 2 ≤ (x 0 - u 0) * (w 0 - x 0) → (x 1 - A 1) ^ 2 < (x 0 - A 0) * (B 0 - x 0)) := by
  have hst : s = t := by
    rw [u1, w1, ← hl] at huw
    exact (mul_right_cancel₀ (sub_pos.2 hz).ne' (add_left_cancel huw)).symm
  subst hst
  have h1 : (z 1 - A 1) ^ 2 ≤ (z 0 - A 0) * (B 0 - z 0) := by
    rw [u0, u1, w0] at hD
    have : s ^ 2 * (z 1 - A 1) ^ 2 ≤ s ^ 2 * ((z 0 - A 0) * (B 0 - z 0)) := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  refine ⟨h1, fun hx h => ?_⟩
  have hN : 0 < (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 := by
    by_contra h'
    have q0 := sq_nonneg (x 0 - z 0)
    have q1 := sq_nonneg (x 1 - z 1)
    have z0 := pow_eq_zero_iff two_ne_zero |>.1 (show (x 0 - z 0) ^ 2 = 0 by linarith)
    have z1 := pow_eq_zero_iff two_ne_zero |>.1 (show (x 1 - z 1) ^ 2 = 0 by linarith)
    exact hx (P_ext (by linarith) (by linarith))
  rw [u0, u1, w0] at h
  have k1 := mul_pos (sub_pos.2 t1) hN
  have k2 := mul_nonneg (mul_pos t0 (sub_pos.2 t1)).le (sub_nonneg.2 h1)
  have : s * (x 1 - A 1) ^ 2 < s * ((x 0 - A 0) * (B 0 - x 0)) := by linarith
  exact lt_of_mul_lt_mul_left this t0.le

/-- **The landing of a robot that sees only two level robots `u`, `w`**, for every choice. -/
theorem fiveQuiet_land (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j)
    (hlev : p u 1 = p w 1) (hu : p u 0 < p j 0) (hw : p j 0 < p w 0) (hlt : p j 1 < p u 1) (hD : InDisc (p u) (p w) (p j)) (su : SeesOpaque p j u) (sw : SeesOpaque p j w)
    (only : ∀ k, k ≠ j → SeesOpaque p j k → k = u ∨ k = w) :
    step5 χ n m col τ s p j = p j ∨ (step5 χ n m col τ s p j 1 < p u 1 ∧ InDisc (p u) (p w) (step5 χ n m col τ s p j)) := by
  by_cases hσ : j ∈ τ
  swap
  · exact Or.inl (ite_eq_right hσ)
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  have hx : Program.flip (s j) (step5 χ n m col τ s p j) = rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) := by
    rw [e1]; exact Program.flip_flip (hs j) _
  have hq := fl_inj (hs j) hp
  have sv : ∀ i, SeesOpaque (fl (s j) p) j i ↔ SeesOpaque p j i := fun i => sees_flip (hs j) p j i
  have hT := fivePairRounds_mid (col := col) (hs j) hp n1 n2
  have key : ∀ a' b', (a' = u ∧ b' = w ∨ a' = w ∧ b' = u) → fl (s j) p a' 0 < fl (s j) p j 0 → fl (s j) p j 0 < fl (s j) p b' 0 →
      rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) = fl (s j) p j ∨ (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) 1 < fl (s j) p a' 1 ∧
        InDisc (fl (s j) p a') (fl (s j) p b') (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j))) := fun a' b' hab' ha hb => by
    have ja : j ≠ a' := fun h => by rw [← h] at ha; exact lt_irrefl _ ha
    have jb : j ≠ b' := fun h => by rw [← h] at hb; exact lt_irrefl _ hb
    have sa : SeesOpaque p j a' := by rcases hab' with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
    have sb : SeesOpaque p j b' := by rcases hab' with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
    have hon : ∀ k, k ≠ j → SeesOpaque (fl (s j) p) j k → k = a' ∨ k = b' := fun k k1 k2 => by
      have := only k k1 ((sv k).1 k2)
      rcases hab' with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
      · exact this
      · exact this.symm
    have ha' : fl (s j) p a' ∈ (globalView col (fl (s j) p) j).image Prod.fst := mem_vis.2 ⟨a', ja.symm, (sv a').2 sa, rfl⟩
    have hb' : fl (s j) p b' ∈ (globalView col (fl (s j) p) j).image Prod.fst := mem_vis.2 ⟨b', jb.symm, (sv b').2 sb, rfl⟩
    have eL : leftEnd ((globalView col (fl (s j) p) j).image Prod.fst) = fl (s j) p a' := by
      obtain ⟨h1, h2⟩ := left_mem ⟨_, ha'⟩
      obtain ⟨k, k1, k2, k3⟩ := mem_vis.1 h1
      rcases hon k k1 k2 with h | h
      · rw [← k3, h]
      · have := h2 _ ha'; rw [← k3, h] at this; linarith
    have eR : rightEnd ((globalView col (fl (s j) p) j).image Prod.fst) = fl (s j) p b' := by
      obtain ⟨h1, h2⟩ := right_mem ⟨_, ha'⟩
      obtain ⟨k, k1, k2, k3⟩ := mem_vis.1 h1
      rcases hon k k1 k2 with h | h
      · have := h2 _ hb'; rw [← k3, h] at this; linarith
      · rw [← k3, h]
    have l1 : fl (s j) p a' 1 = fl (s j) p b' 1 := by
      simp only [flip_one']; rcases hab' with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
      · exact hlev
      · exact hlev.symm
    have l2 : fl (s j) p j 1 < fl (s j) p a' 1 := by
      simp only [flip_one']; rcases hab' with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
      · exact hlt
      · rw [← hlev]; exact hlt
    have d1 : InDisc (fl (s j) p a') (fl (s j) p b') (fl (s j) p j) := by
      refine (fiveQuiet_disc_flip (hs j) _ _ _).2 ?_
      rcases hab' with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
      · exact hD
      · exact (fiveQuiet_disc_swap hlev).1 hD
    unfold rule5By
    rw [ite_eq_right hT, eL, eR]
    exact fiveQuiet_two (Fin.pos (col j)) hχ hq l1 (ha.trans hb) ja jb ((sv a').2 sa) ((sv b').2 sb) l2 d1 hon
  have done : ∀ a' b', (a' = u ∧ b' = w ∨ a' = w ∧ b' = u) → fl (s j) p a' 0 < fl (s j) p j 0 → fl (s j) p j 0 < fl (s j) p b' 0 →
      step5 χ n m col τ s p j = p j ∨ (step5 χ n m col τ s p j 1 < p u 1 ∧ InDisc (p u) (p w) (step5 χ n m col τ s p j)) := fun a' b' hab' ha hb => by
    rcases key a' b' hab' ha hb with h | ⟨h1, h2⟩
    · left; rw [e1, h]; exact Program.flip_flip (hs j) _
    · right
      rw [← hx] at h1 h2
      have h2 := (fiveQuiet_disc_flip (hs j) _ _ _).1 h2
      simp only [flip_one'] at h1
      rcases hab' with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [h] at h1 h2; rw [h'] at h2; exact ⟨h1, h2⟩
      · rw [h] at h1 h2; rw [h'] at h2; exact ⟨by rw [hlev]; exact h1, (fiveQuiet_disc_swap hlev).2 h2⟩
  rcases hs j with h | h
  · exact done u w (Or.inl ⟨rfl, rfl⟩) (by simp only [flip_zero', h]; linarith) (by simp only [flip_zero', h]; linarith)
  · exact done w u (Or.inr ⟨rfl, rfl⟩) (by simp only [flip_zero', h]; linarith) (by simp only [flip_zero', h]; linarith)

/-- **A robot that sees neither end and moves** (five robots): the two others hide the ends from it, they are level, above it and strictly inside; it is in the disc and lands strictly inside, below them. -/
structure FiveQuietBlind (p : Config n) (a b j u w : Fin n) (x : P) : Prop where
  hu : u ∈ fiveQuietInner a b
  hw : w ∈ fiveQuietInner a b
  uj : u ≠ j
  wj : w ≠ j
  lev : p u 1 = p w 1
  below : p j 1 < p u 1
  left : p u 0 < p j 0
  right : p j 0 < p w 0
  disc : InDisc (p a) (p b) (p j)
  inu : InDisc (p a) (p b) (p u) ∧ ¬ OnCirc (p a) (p b) (p u)
  inw : InDisc (p a) (p b) (p w) ∧ ¬ OnCirc (p a) (p b) (p w)
  low : x 1 < p u 1
  land : InDisc (p a) (p b) x ∧ ¬ OnCirc (p a) (p b) x

theorem fiveQuiet_onEnds (hl : p a 1 = p b 1) : OnCirc (p a) (p b) (p a) ∧ OnCirc (p a) (p b) (p b) := circ_ends hl

theorem fiveQuiet_blind (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p a b) (few : (fiveQuietInner a b).card ≤ 3) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hj : j ∈ fiveQuietInner a b) (na : ¬ SeesOpaque p j a) (nb : ¬ SeesOpaque p j b) (hm : step5 χ n m col τ s p j ≠ p j) :
    ∃ u w, FiveQuietBlind p a b j u w (step5 χ n m col τ s p j) := by
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  have hab := fiveQuiet_lt H
  have jl := fiveQuiet_low H hj
  obtain ⟨j0, j1⟩ := fiveQuiet_strict H hj
  obtain ⟨u, hu, uj, ua, ⟨t, t0, t1, u0, u1⟩, su⟩ := fiveQuiet_hider hp H (Or.inl jl) na
  obtain ⟨w, hw, wj, wb, ⟨r, r0, r1, w0, w1⟩, sw⟩ := fiveQuiet_hider hp H (Or.inl jl) nb
  have hu0 : p u 0 < p j 0 := by nlinarith
  have hw0 : p j 0 < p w 0 := by nlinarith
  have hu1 : p j 1 < p u 1 := by nlinarith
  have uw : u ≠ w := fun h => by rw [h] at hu0; exact lt_asymm hu0 hw0
  have third := fun k hk => fiveQuiet_third (l := k) few hj hu hw hk uj.symm wj.symm uw
  have only : ∀ k, k ≠ j → SeesOpaque p j k → k = u ∨ k = w := fun k k1 k2 =>
    (third k (fiveQuiet_inner.2 ⟨fun h => na (h ▸ k2), fun h => nb (h ▸ k2)⟩)).resolve_left k1
  obtain ⟨u', w', u1', w1', su', sw', lev, hu', hw', c⟩ := (blind_pair (m := m) (col := col) (χ := χ) (τ := τ) hp H hs ja jb na nb).resolve_left hm
  have eu : u' = u := (only u' u1' su').resolve_right fun h => by rw [h] at hu'; exact lt_asymm hu' hw0
  have ew : w' = w := (only w' w1' sw').resolve_left fun h => by rw [h] at hw'; exact lt_asymm hw' hu0
  subst eu ew
  have hC := (c.resolve_left hu1.ne).2
  unfold Cap at hC
  have hD : InDisc (p u') (p w') (p j) := (inDisc_iff (hu'.trans hw')).2 hC
  have hom := fun x => fiveQuiet_homo (x := x) H.lev.symm jl t0 t1 u0 u1 w0 w1 lev hC
  have dj : InDisc (p a) (p b) (p j) := (inDisc_iff hab).2 (hom (p j)).1
  obtain ⟨ca, cb⟩ := fiveQuiet_onEnds H.lev.symm
  obtain ⟨n1, n2⟩ := mid_not_outer H ja jb
  obtain ⟨x1, x2⟩ := (fiveQuiet_land (m := m) (col := col) (τ := τ) hχ hp hs n1 n2 lev hu' hw' hu1 hD su sw only).resolve_left hm
  have x3 := (hom _).2 hm ((inDisc_iff (hu'.trans hw')).1 x2)
  exact ⟨u', w', hu, hw, uj, wj, lev, hu1, hu', hw', dj, seg_in dj (le_of_eq ca) (hp.ne ja) t0 t1 u0 u1, seg_in dj (le_of_eq cb) (hp.ne jb) r0 r1 w0 w1, x1,
    (inDisc_iff hab).2 x3.le, fun h => x3.ne ((onCirc_iff hab).1 h)⟩

/-- **A robot of the circle that sees nobody off it**: it goes to a place of the circle, or inside from a rational place. -/
structure FiveQuietFull (p : Config n) (a b j : Fin n) (x : P) : Prop where
  sa : SeesOpaque p j a
  sb : SeesOpaque p j b
  circ : OnCirc (p a) (p b) (p j)
  all : ∀ k ∈ fiveQuietInner a b, k ≠ j → SeesOpaque p j k → OnCirc (p a) (p b) (p k)
  low : x 1 < p a 1
  land : OnCirc (p a) (p b) x ∨ (FiveSingleBlindRat (p a) (p b) (p j) ∧ InDisc (p a) (p b) x)

theorem fiveQuiet_circle (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (hj : j ∈ fiveQuietInner a b)
    (sa : SeesOpaque p j a) (sb : SeesOpaque p j b) (hC : OnCirc (p a) (p b) (p j))
    (hall : ∀ k ∈ fiveQuietInner a b, k ≠ j → SeesOpaque p j k → OnCirc (p a) (p b) (p k)) (hm : step5 χ n m col τ s p j ≠ p j) :
    FiveQuietFull p a b j (step5 χ n m col τ s p j) := by
  suffices h : step5 χ n m col τ s p j 1 < p a 1 ∧ (OnCirc (p a) (p b) (step5 χ n m col τ s p j) ∨
      (FiveSingleBlindRat (p a) (p b) (p j) ∧ InDisc (p a) (p b) (step5 χ n m col τ s p j))) from ⟨sa, sb, hC, hall, h.1, h.2⟩
  have hσ : j ∈ τ := by by_contra h; exact hm (ite_eq_right h)
  obtain ⟨ja0, jb0⟩ := fiveQuiet_inner.1 hj
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  have hx : Program.flip (s j) (step5 χ n m col τ s p j) = rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) := by
    rw [e1]; exact Program.flip_flip (hs j) _
  obtain ⟨a', b', hAB, B, low⟩ := fiveQuiet_base H (hs j)
  have hq := fl_inj (hs j) hp
  have ja : j ≠ a' := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have jb : j ≠ b' := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have sv : ∀ i, SeesOpaque (fl (s j) p) j i ↔ SeesOpaque p j i := fun i => sees_flip (hs j) p j i
  have sa' : SeesOpaque p j a' := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have sb' : SeesOpaque p j b' := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have hr := (mid5_sees (col := col) (χ := χ) B ja jb ((sv a').2 sa') ((sv b').2 sb')).1
  have k0 : ∀ i, fl (s j) p i = Program.flip (s j) (p i) := fun i => rfl
  have lev := H.lev.symm
  have cv : ∀ y, OnCirc (fl (s j) p a') (fl (s j) p b') (Program.flip (s j) y) ↔ OnCirc (p a) (p b) y := fun y => by
    rw [k0, k0, fiveEndlessRun_circ_flip (hs j)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveEndlessRun_circ_swap lev.symm
  have dv : ∀ y, InDisc (fl (s j) p a') (fl (s j) p b') (Program.flip (s j) y) ↔ InDisc (p a) (p b) y := fun y => by
    rw [k0, k0, fiveQuiet_disc_flip (hs j)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveQuiet_disc_swap lev.symm
  have rv : ∀ y, FiveSingleBlindRat (fl (s j) p a') (fl (s j) p b') (Program.flip (s j) y) ↔ FiveSingleBlindRat (p a) (p b) y := fun y => by
    rw [k0, k0, fiveQuiet_rat_flip (hs j)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveQuiet_rat_swap lev.symm
  have a1 : p a' 1 = p a 1 := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]; exact lev.symm
  have M := (fiveQuiet_full (χ := χ) (col := col) (Fin.pos (col j)) hq B.level B.lt ja jb ((sv a').2 sa') ((sv b').2 sb') (low j ja jb) ((cv _).2 hC) (fun y hy => by
    obtain ⟨k, k1, k2, rfl⟩ := mem_vis.1 hy
    by_cases ka : k = a'
    · left; rw [ka]
    by_cases kb : k = b'
    · right; left; rw [kb]
    refine Or.inr (Or.inr ⟨(cv _).2 (hall k (fiveQuiet_inner.2 ?_) k1 ((sv k).1 k2)), low k ka kb⟩)
    rcases hAB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] at ka <;> rw [h4] at kb
    · exact ⟨kb, ka⟩
    · exact ⟨ka, kb⟩)).resolve_left (by
      rw [← hr]; intro h; refine hm ?_
      rw [e1, h]; exact Program.flip_flip (hs j) _)
  rw [← hr, ← hx] at M
  obtain ⟨h1, h2⟩ := M
  simp only [flip_one'] at h1
  exact ⟨by rwa [a1] at h1, h2.imp (cv _).1 fun h => ⟨(rv _).1 h.1, (dv _).1 h.2⟩⟩

/-- **The four kinds of a round of a robot between the ends**, while the ends are level and above it (five robots). -/
def FiveQuietKind (p : Config n) (a b j : Fin n) (x : P) : Prop :=
  x = p j ∨ (SeesOpaque p j a ∧ SeesOpaque p j b ∧ FiveQuietMove p a b j x) ∨ (∃ u w, FiveQuietBlind p a b j u w x) ∨ FiveQuietFull p a b j x

theorem fiveQuiet_kind (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p a b) (few : (fiveQuietInner a b).card ≤ 3) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hj : j ∈ fiveQuietInner a b) : FiveQuietKind p a b j (step5 χ n m col τ s p j) := by
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  by_cases hm : step5 χ n m col τ s p j = p j
  · exact Or.inl hm
  right
  by_cases so : SeesOpaque p j a ∨ SeesOpaque p j b
  swap
  · exact Or.inr (Or.inl (fiveQuiet_blind hχ hp H few hs hj (fun h => so (Or.inl h)) (fun h => so (Or.inr h)) hm))
  by_cases h : OnCirc (p a) (p b) (p j) ∧ ∀ k ∈ fiveQuietInner a b, k ≠ j → SeesOpaque p j k → OnCirc (p a) (p b) (p k)
  · obtain ⟨sa, sb, -⟩ := (pair_mid (m := m) (col := col) (τ := τ) hχ hp H hs ja jb so).resolve_left hm
    exact Or.inr (Or.inr (fiveQuiet_circle hp H hs hj sa sb h.1 h.2 hm))
  · refine Or.inl (fiveQuiet_move hχ hp H hs ja jb so (fun hC => ?_) hm)
    by_contra h'
    refine h ⟨hC, fun k hk k1 k2 => ?_⟩
    obtain ⟨ka, kb⟩ := fiveQuiet_inner.1 hk
    by_contra h3
    exact h' ⟨k, k1, ka, kb, k2, h3⟩

/-! ## The potential of a round -/

/-- One round while the two ends rest, level and above the others (`n = 5`: at most three others). -/
structure FiveQuietRound (p q : Config n) (a b : Fin n) : Prop where
  pair : Pair (-1) p a b
  next : Pair (-1) q a b
  few : (fiveQuietInner a b).card ≤ 3
  inj : Function.Injective p
  inj' : Function.Injective q
  ea : q a = p a
  eb : q b = p b
  kind : ∀ j ∈ fiveQuietInner a b, FiveQuietKind p a b j (q j)

/-- **A sinking robot**: a short move down into a new column, for one of the two reasons. -/
structure FiveQuietSinks (p : Config n) (j : Fin n) (x : P) : Prop where
  ne : x 0 ≠ p j 0
  short : ∀ r, p r 0 ≠ p j 0 → |x 0 - p j 0| < |p r 0 - p j 0| / 3
  down : x 1 < p j 1
  why : FiveQuietReason p j

/-- The robots between the ends that share their column with another one. -/
def fiveQuietShared (p : Config n) (a b : Fin n) : Finset (Fin n) :=
  (fiveQuietInner a b).filter fun j => ∃ k ∈ fiveQuietInner a b, k ≠ j ∧ p k 0 = p j 0

/-- Three robots between the ends are on one level. -/
def FiveQuietLine (p : Config n) (a b : Fin n) : Prop := ∃ i ∈ fiveQuietInner a b, ∃ j ∈ fiveQuietInner a b, ∃ k ∈ fiveQuietInner a b,
  p i 1 = p j 1 ∧ p j 1 = p k 1 ∧ p i 0 < p j 0 ∧ p j 0 < p k 0

/-- Twice the robots in shared columns, and one more if three are on one level. -/
def fiveQuietPsi (p : Config n) (a b : Fin n) : ℕ := 2 * (fiveQuietShared p a b).card + if FiveQuietLine p a b then 1 else 0

theorem fiveQuiet_psi_le (few : (fiveQuietInner a b).card ≤ 3) : fiveQuietPsi p a b ≤ 7 := by
  have : (fiveQuietShared p a b).card ≤ (fiveQuietInner a b).card := Finset.card_filter_le _ _
  unfold fiveQuietPsi
  split_ifs <;> omega

/-- The reasons to sink name robots between the ends. -/
theorem fiveQuiet_reason (H : Pair (-1) p a b) (hj : j ∈ fiveQuietInner a b) (h : FiveQuietReason p j) :
    (∃ k ∈ fiveQuietInner a b, k ≠ j ∧ SeesOpaque p j k ∧ p k 0 = p j 0 ∧ p k 1 < p j 1) ∨
      ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, SeesOpaque p j k ∧ SeesOpaque p j l ∧ p k 1 = p j 1 ∧ p l 1 = p j 1 ∧ p k 0 < p j 0 ∧ p j 0 < p l 0 := by
  have hl := fiveQuiet_low H hj
  have low : ∀ k, p k 1 ≤ p j 1 → k ∈ fiveQuietInner a b := fun k hk => fiveQuiet_inner.2
    ⟨fun h => by rw [h] at hk; linarith, fun h => by rw [h, H.lev] at hk; linarith⟩
  rcases h with ⟨k, h1, h2, h3, h4⟩ | ⟨k, l, h1, h2, h3, h4, h5, h6⟩
  · exact Or.inl ⟨k, low k h4.le, h1, h2, h3, h4⟩
  · exact Or.inr ⟨k, low k h3.le, l, low l h4.le, h1, h2, h3, h4, h5, h6⟩

/-- **If all moves of a round sink, the number of shared columns and lines goes down.** -/
theorem fiveQuiet_psi (H : Pair (-1) p a b) (few : (fiveQuietInner a b).card ≤ 3) (S : ∀ j ∈ fiveQuietInner a b, q j = p j ∨ FiveQuietSinks p j (q j))
    (hm : ∃ j ∈ fiveQuietInner a b, q j ≠ p j) : fiveQuietPsi q a b < fiveQuietPsi p a b := by
  have sep : ∀ i ∈ fiveQuietInner a b, ∀ j ∈ fiveQuietInner a b, q i 0 = q j 0 → p i 0 = p j 0 := fun i hi j hj h => by
    by_contra hne
    have hd : 0 < |p i 0 - p j 0| := abs_pos.2 (sub_ne_zero.2 hne)
    have h1 : |q i 0 - p i 0| ≤ |p i 0 - p j 0| / 3 := by
      rcases S i hi with h | h
      · rw [h, sub_self, abs_zero]; positivity
      · have := h.short j (Ne.symm hne); rw [abs_sub_comm (p j 0)] at this; exact this.le
    have h2 : |q j 0 - p j 0| ≤ |p i 0 - p j 0| / 3 := by
      rcases S j hj with h | h
      · rw [h, sub_self, abs_zero]; positivity
      · exact (h.short i hne).le
    have h3 : |p i 0 - p j 0| ≤ |q i 0 - p i 0| + |q j 0 - p j 0| := by
      have : p i 0 - p j 0 = -(q i 0 - p i 0) + (q j 0 - p j 0) := by rw [h]; ring
      rw [this]; refine (abs_add_le _ _).trans ?_; rw [abs_neg]
    linarith
  have sub : fiveQuietShared q a b ⊆ fiveQuietShared p a b := fun j hj => by
    obtain ⟨h1, k, h2, h3, h4⟩ := Finset.mem_filter.1 hj
    exact Finset.mem_filter.2 ⟨h1, k, h2, h3, sep k h2 j h1 h4⟩
  by_cases c : ∃ j ∈ fiveQuietInner a b, q j ≠ p j ∧ ∃ k ∈ fiveQuietInner a b, k ≠ j ∧ p k 0 = p j 0
  · obtain ⟨j, hj, mj, k, hk, kj, k0⟩ := c
    obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image ((fiveQuietInner a b).filter fun x => p x 0 = p j 0) (fun x => p x 1) ⟨j, Finset.mem_filter.2 ⟨hj, rfl⟩⟩
    obtain ⟨hl, l0⟩ := Finset.mem_filter.1 hl
    have lr : q l = p l := (S l hl).resolve_right fun h => by
      rcases fiveQuiet_reason H hl h.why with ⟨x, hx, -, -, x0, x1⟩ | ⟨x, hx, y, hy, -, -, -, -, x0, y0⟩
      · exact absurd (hmin x (Finset.mem_filter.2 ⟨hx, x0.trans l0⟩)) (not_le.2 x1)
      · have : ∃ z ∈ fiveQuietInner a b, z ≠ l ∧ p z 0 = p l 0 := by
          by_cases e : j = l
          · exact ⟨k, hk, by rw [← e]; exact kj, by rw [k0, l0]⟩
          · exact ⟨j, hj, e, l0.symm⟩
        obtain ⟨z, hz, zl, z0⟩ := this
        have xl : x ≠ l := fun h => by rw [h] at x0; exact lt_irrefl _ x0
        have yl : y ≠ l := fun h => by rw [h] at y0; exact lt_irrefl _ y0
        have xy : x ≠ y := fun h => by rw [h] at x0; exact lt_asymm x0 y0
        rcases fiveQuiet_third few hx hy hl hz xy xl yl with h | h | h
        · rw [← h, z0] at x0; exact lt_irrefl _ x0
        · rw [← h, z0] at y0; exact lt_irrefl _ y0
        · exact zl h
    have jl : j ≠ l := fun h => mj (by rw [h]; exact lr)
    have qj : q j 0 ≠ p j 0 := ((S j hj).resolve_left mj).ne
    have ss : fiveQuietShared q a b ⊂ fiveQuietShared p a b := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨sub, fun e => ?_⟩
      have mem : ∀ x ∈ fiveQuietInner a b, p x 0 = p j 0 → x ∈ fiveQuietShared q a b := fun x hx x0 => by
        rw [e]
        by_cases h : x = j
        · exact Finset.mem_filter.2 ⟨hx, l, hl, by rw [h]; exact jl.symm, by rw [l0, x0]⟩
        · exact Finset.mem_filter.2 ⟨hx, j, hj, Ne.symm h, x0.symm⟩
      obtain ⟨-, x, hx, xl, x0⟩ := Finset.mem_filter.1 (mem l hl l0)
      have x0' := sep x hx l hl x0
      rw [lr, l0] at x0
      have xj : x ≠ j := fun h => by rw [h] at x0; exact qj x0
      have xr : q x = p x := (S x hx).resolve_right fun h => h.ne (by rw [x0, x0', l0])
      obtain ⟨-, y, hy, yj, y0⟩ := Finset.mem_filter.1 (mem j hj rfl)
      rcases fiveQuiet_third few hj hl hx hy jl xj.symm xl.symm with h | h | h
      · exact yj h
      · rw [h, lr, l0] at y0; exact qj y0.symm
      · rw [h, x0] at y0; exact qj y0.symm
    have := Finset.card_lt_card ss
    unfold fiveQuietPsi
    split_ifs <;> omega
  · push Not at c
    obtain ⟨j, hj, mj⟩ := hm
    have flank : ∀ x ∈ fiveQuietInner a b, q x ≠ p x → ∃ k ∈ fiveQuietInner a b, ∃ l ∈ fiveQuietInner a b, p k 1 = p x 1 ∧ p l 1 = p x 1 ∧ p k 0 < p x 0 ∧ p x 0 < p l 0 :=
      fun x hx mx => by
        rcases fiveQuiet_reason H hx ((S x hx).resolve_left mx).why with ⟨k, h1, h2, -, h3, -⟩ | ⟨k, h1, l, h2, -, -, h3⟩
        · exact absurd h3 (c x hx mx k h1 h2)
        · exact ⟨k, h1, l, h2, h3⟩
    obtain ⟨k, hk, l, hl, k1, l1, k0, l0⟩ := flank j hj mj
    have kj : k ≠ j := fun h => by rw [h] at k0; exact lt_irrefl _ k0
    have lj : l ≠ j := fun h => by rw [h] at l0; exact lt_irrefl _ l0
    have kl : k ≠ l := fun h => by rw [h] at k0; exact lt_asymm k0 l0
    have third := fun x hx => fiveQuiet_third (l := x) few hk hj hl hx kj kl lj.symm
    have kr : q k = p k := by
      by_contra h
      obtain ⟨x, hx, -, -, -, -, x0, -⟩ := flank k hk h
      rcases third x hx with h | h | h <;> rw [h] at x0 <;> linarith
    have Lp : FiveQuietLine p a b := ⟨k, hk, j, hj, l, hl, k1, l1.symm, k0, l0⟩
    have Lq : ¬ FiveQuietLine q a b := by
      rintro ⟨x, hx, y, hy, z, hz, e1, e2, e3, e4⟩
      have xy : x ≠ y := fun h => by rw [h] at e3; exact lt_irrefl _ e3
      have yz : y ≠ z := fun h => by rw [h] at e4; exact lt_irrefl _ e4
      have xz : x ≠ z := fun h => by rw [h] at e3; exact lt_asymm e3 e4
      have lev : ∀ i ∈ fiveQuietInner a b, q i 1 = q x 1 := fun i hi => by
        rcases fiveQuiet_third few hx hy hz hi xy xz yz with h | h | h <;> rw [h]
        · exact e1.symm
        · rw [e1, e2]
      have h1 := lev k hk
      have h2 := lev j hj
      have h3 := ((S j hj).resolve_left mj).down
      rw [kr, k1] at h1
      linarith
    have := Finset.card_le_card sub
    unfold fiveQuietPsi
    rw [ite_eq_left Lp, ite_eq_right Lq]
    omega

/-- In a move that `FiveQuietMove` describes, a robot from inside goes to the circle, or it sinks and stays off it. -/
theorem fiveQuiet_sinks (M : FiveQuietMove p a b j x) (hC : ¬ OnCirc (p a) (p b) (p j)) (hx : ¬ OnCirc (p a) (p b) x) : FiveQuietSinks p j x := by
  rcases M.kind with ⟨-, h1, h2⟩ | ⟨h, -⟩
  · exact ⟨M.ne, M.short, h1, (h2.resolve_left hx).1⟩
  · exact absurd h hC

/-! ## All robots in the disc -/

/-- The robots of the circle at a rational place. -/
def fiveQuietRats (p : Config n) (a b : Fin n) : Finset (Fin n) :=
  (fiveQuietInner a b).filter fun j => OnCirc (p a) (p b) (p j) ∧ FiveSingleBlindRat (p a) (p b) (p j)

/-- The robots between the ends that are not on the circle. -/
def fiveQuietOff (p : Config n) (a b : Fin n) : Finset (Fin n) := (fiveQuietInner a b).filter fun j => ¬ OnCirc (p a) (p b) (p j)

/-- Two robots off the circle are level. -/
def FiveQuietLevel (p : Config n) (a b : Fin n) : Prop := ∃ u ∈ fiveQuietInner a b, ∃ w ∈ fiveQuietInner a b, u ≠ w ∧
  ¬ OnCirc (p a) (p b) (p u) ∧ ¬ OnCirc (p a) (p b) (p w) ∧ p u 1 = p w 1

/-- The robots `u`, `w` are level and off the circle, and the third robot `c` is lower. -/
structure FiveQuietUnder (p : Config n) (a b u w c : Fin n) : Prop where
  hu : u ∈ fiveQuietInner a b
  hw : w ∈ fiveQuietInner a b
  hc : c ∈ fiveQuietInner a b
  uw : u ≠ w
  uc : u ≠ c
  wc : w ≠ c
  nu : ¬ OnCirc (p a) (p b) (p u)
  nw : ¬ OnCirc (p a) (p b) (p w)
  lev : p u 1 = p w 1
  low : p c 1 < p u 1

theorem FiveQuietUnder.swap (U : FiveQuietUnder p a b u w c) : FiveQuietUnder p a b w u c :=
  ⟨U.hw, U.hu, U.hc, U.uw.symm, U.wc, U.uc, U.nw, U.nu, U.lev.symm, by rw [← U.lev]; exact U.low⟩

/-- **The potential while all robots are in the disc.** -/
def fiveQuietPot (p : Config n) (a b : Fin n) : ℕ := 73 * (fiveQuietRats p a b).card +
  if ∃ u w c, FiveQuietUnder p a b u w c then 40
  else if FiveQuietLevel p a b then 41 + (8 * (fiveQuietOff p a b).card + fiveQuietPsi p a b) else 8 * (fiveQuietOff p a b).card + fiveQuietPsi p a b

theorem fiveQuiet_rest_le (few : (fiveQuietInner a b).card ≤ 3) : 8 * (fiveQuietOff p a b).card + fiveQuietPsi p a b ≤ 31 := by
  have h1 : (fiveQuietOff p a b).card ≤ (fiveQuietInner a b).card := Finset.card_filter_le _ _
  have h2 := fiveQuiet_psi_le (p := p) few
  omega

theorem fiveQuiet_pot_le (few : (fiveQuietInner a b).card ≤ 3) : fiveQuietPot p a b ≤ 73 * (fiveQuietRats p a b).card + 72 := by
  have := fiveQuiet_rest_le (p := p) few
  unfold fiveQuietPot
  split_ifs <;> omega

theorem fiveQuiet_pot_bound (few : (fiveQuietInner a b).card ≤ 3) : fiveQuietPot p a b ≤ 291 := by
  have h1 : (fiveQuietRats p a b).card ≤ (fiveQuietInner a b).card := Finset.card_filter_le _ _
  have := fiveQuiet_pot_le (p := p) few
  omega

/-- If a robot of the circle sees only robots of the circle, all are on it, as long as all are in the disc. -/
theorem fiveQuiet_all (hp : Function.Injective p) (H : Pair (-1) p a b) (D : ∀ j ∈ fiveQuietInner a b, InDisc (p a) (p b) (p j)) (hj : j ∈ fiveQuietInner a b)
    (F : FiveQuietFull p a b j x) : ∀ k ∈ fiveQuietInner a b, OnCirc (p a) (p b) (p k) := fun k hk => by
  by_cases kj : k = j
  · rw [kj]; exact F.circ
  by_cases sk : SeesOpaque p j k
  · exact F.all k hk kj sk
  obtain ⟨l, hl, lj, lk, ⟨t, t0, t1, e0, e1⟩, sl⟩ := fiveQuiet_hider hp H (Or.inl (fiveQuiet_low H hj)) sk
  exact absurd (F.all l hl lj sl) (seg_in (D j hj) (D k hk) (hp.ne (Ne.symm kj)) t0 t1 e0 e1).2

/-- The kinds of a round while all robots are in the disc and not all on the circle. -/
theorem fiveQuiet_kinds (R : FiveQuietRound p q a b) (D : ∀ j ∈ fiveQuietInner a b, InDisc (p a) (p b) (p j)) (nc : ∃ k ∈ fiveQuietInner a b, ¬ OnCirc (p a) (p b) (p k))
    (hj : j ∈ fiveQuietInner a b) : q j = p j ∨
      (FiveQuietMove p a b j (q j) ∧ (¬ OnCirc (p a) (p b) (p j) ∨ j ∈ fiveQuietRats p a b)) ∨ ∃ u w, FiveQuietBlind p a b j u w (q j) := by
  obtain ⟨ca, cb⟩ := fiveQuiet_onEnds R.pair.lev.symm
  rcases R.kind j hj with h | ⟨-, -, M⟩ | h | h
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨M, ?_⟩)
    rcases M.kind with ⟨h, -⟩ | ⟨h1, -, -, h4⟩
    · exact Or.inl h
    refine Or.inr (Finset.mem_filter.2 ⟨hj, h1, h4.resolve_right ?_⟩)
    rintro ⟨v, -, -, hv, -⟩
    by_cases va : v = a
    · rw [va] at hv; exact hv (le_of_eq ca)
    by_cases vb : v = b
    · rw [vb] at hv; exact hv (le_of_eq cb)
    exact hv (D v (fiveQuiet_inner.2 ⟨va, vb⟩))
  · exact Or.inr (Or.inr h)
  · obtain ⟨k, hk, h'⟩ := nc
    exact absurd (fiveQuiet_all R.inj R.pair D hj h k hk) h'

/-- **Two robots do not come to one level by sinking.** -/
theorem fiveQuiet_apart {y : Fin n} (R : FiveQuietRound p q a b) (hx : i ∈ fiveQuietInner a b) (hy : y ∈ fiveQuietInner a b) (xy : i ≠ y)
    (M : FiveQuietMove p a b i (q i)) (nx : ¬ OnCirc (p a) (p b) (p i)) (nx' : ¬ OnCirc (p a) (p b) (q i))
    (hM : q y = p y ∨ (FiveQuietMove p a b y (q y) ∧ ¬ OnCirc (p a) (p b) (p y) ∧ ¬ OnCirc (p a) (p b) (q y))) (e : q i 1 = q y 1) : False := by
  have H := R.pair
  have B : ∀ {j}, FiveQuietMove p a b j (q j) → ¬ OnCirc (p a) (p b) (p j) → ¬ OnCirc (p a) (p b) (q j) →
      FiveQuietReason p j ∧ q j 1 < p j 1 ∧ ∀ v, v ≠ j → SeesOpaque p j v → p v 0 = p j 0 → p v 1 < p j 1 → p v 1 < q j 1 := fun M h1 h2 => by
    rcases M.kind with ⟨-, h3, h4⟩ | ⟨h, -⟩
    · exact ⟨(h4.resolve_left h2).1, h3, (h4.resolve_left h2).2⟩
    · exact absurd h h1
  have below : ∀ {j k}, j ∈ fiveQuietInner a b → k ≠ j → FiveQuietMove p a b j (q j) → ¬ OnCirc (p a) (p b) (p j) → ¬ OnCirc (p a) (p b) (q j) → p k 0 = p j 0 → p k 1 < p j 1 →
      p k 1 < q j 1 := fun {j k} hj kj M h1 h2 k0 k1 => by
    obtain ⟨-, -, h⟩ := B M h1 h2
    by_cases sk : SeesOpaque p j k
    · exact h k kj sk k0 k1
    obtain ⟨l, -, lj, -, ⟨t, t0, t1, e0, e1⟩, sl⟩ := fiveQuiet_hider R.inj H (Or.inl (fiveQuiet_low H hj)) sk
    have h2 := h l lj sl (by rw [e0, k0]; ring) (by rw [e1]; nlinarith)
    have : p k 1 < p l 1 := by rw [e1]; nlinarith
    exact this.trans h2
  obtain ⟨rx, dx, -⟩ := B M nx nx'
  have dy : q y 1 ≤ p y 1 := by
    rcases hM with h | ⟨h1, h2, h3⟩
    · rw [h]
    · exact (B h1 h2 h3).2.1.le
  have col : p y 0 ≠ p i 0 := fun h0 => by
    have h1 : p y 1 ≠ p i 1 := fun h1 => xy (R.inj (P_ext h0.symm h1.symm))
    rcases lt_or_gt_of_ne h1 with h1 | h1
    · have := below hx xy.symm M nx nx' h0 h1
      linarith
    · rcases hM with h | ⟨h2, h3, h4⟩
      · rw [h] at e; linarith
      · have := below hy xy h2 h3 h4 h0.symm h1
        linarith
  rcases fiveQuiet_reason H hx rx with ⟨k, hk, ki, sk, k0, k1⟩ | ⟨k, hk, l, hl, sk, sl, k1, l1, k0, l0⟩
  · have ky : k ≠ y := fun h => col (by rw [← h]; exact k0)
    have third := fun z hz => fiveQuiet_third (l := z) R.few hx hy hk hz xy ki.symm ky.symm
    rcases hM with h | ⟨h2, h3, h4⟩
    · by_cases sy : SeesOpaque p i y
      · exact M.lev y xy.symm sy (by rw [e, h])
      obtain ⟨l, hl, li, ly, ⟨t, t0, t1, e0, -⟩, -⟩ := fiveQuiet_hider R.inj H (Or.inl (fiveQuiet_low H hx)) sy
      rw [((third l hl).resolve_left li).resolve_left ly, k0] at e0
      exact col (by
        have : t * (p y 0 - p i 0) = 0 := by linarith
        linarith [(mul_eq_zero.1 this).resolve_left t0.ne'])
    · rcases fiveQuiet_reason H hy (B h2 h3 h4).1 with ⟨z, hz, zy, -, z0, -⟩ | ⟨z, hz, z', hz', -, -, -, -, z0, z0'⟩
      · rcases third z hz with h | h | h
        · rw [h] at z0; exact col z0.symm
        · exact zy h
        · rw [h, k0] at z0; exact col z0.symm
      · have g : ∀ z ∈ fiveQuietInner a b, p z 0 ≠ p y 0 → p z 0 = p i 0 := fun z hz h' => by
          rcases third z hz with h | h | h
          · rw [h]
          · rw [h] at h'; exact absurd rfl h'
          · rw [h, k0]
        have g1 := g z hz z0.ne
        have g2 := g z' hz' z0'.ne'
        linarith
  · have ki : k ≠ i := fun h => by rw [h] at k0; exact lt_irrefl _ k0
    have li : l ≠ i := fun h => by rw [h] at l0; exact lt_irrefl _ l0
    have kl : k ≠ l := fun h => by rw [h] at k0; exact lt_asymm k0 l0
    have third := fun z hz => fiveQuiet_third (l := z) R.few hk hx hl hz ki kl li.symm
    have sy : SeesOpaque p i y := by
      rcases third y hy with h | h | h
      · rw [h]; exact sk
      · exact absurd h.symm xy
      · rw [h]; exact sl
    rcases hM with h | ⟨h2, h3, h4⟩
    · exact M.lev y xy.symm sy (by rw [e, h])
    rcases fiveQuiet_reason H hy (B h2 h3 h4).1 with ⟨z, hz, zy, -, z0, -⟩ | ⟨z, hz, z', hz', -, -, -, -, z0, z0'⟩
    · rcases third z hz with h | h | h <;> rcases third y hy with h' | h' | h' <;> rw [h, h'] at z0 <;>
        first | exact zy (h.trans h'.symm) | linarith
    · rcases third y hy with h' | h' | h'
      · rcases third z hz with h | h | h <;> rw [h, h'] at z0 <;> linarith
      · exact xy h'.symm
      · rcases third z' hz' with h | h | h <;> rw [h, h'] at z0' <;> linarith

/-- The two level robots see everybody. -/
theorem fiveQuiet_under_sees (hp : Function.Injective p) (H : Pair (-1) p a b) (few : (fiveQuietInner a b).card ≤ 3) (U : FiveQuietUnder p a b u w c) (k : Fin n) :
    SeesOpaque p u k := by
  by_contra h
  have hul := fiveQuiet_low H U.hu
  obtain ⟨l, hl, lu, lk, ⟨t, t0, t1, e0, e1⟩, -⟩ := fiveQuiet_hider hp H (Or.inl hul) h
  have low := U.low
  rcases (fiveQuiet_third few U.hu U.hw U.hc hl U.uw U.uc U.wc).resolve_left lu with h' | h'
  · -- `w` is level with `u`, so `k` is level too
    rw [h', ← U.lev] at e1
    have ek : p k 1 = p u 1 := by
      have : t * (p k 1 - p u 1) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left t0.ne']
    have hk : k ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨fun h => by rw [h] at ek; linarith, fun h => by rw [h, H.lev] at ek; linarith⟩
    rcases fiveQuiet_third few U.hu U.hw U.hc hk U.uw U.uc U.wc with h2 | h2 | h2
    · rw [h2] at e0
      rw [sub_self, mul_zero, add_zero] at e0
      exact lu (hp (P_ext e0 (by rw [h', ← U.lev])))
    · exact lk (h'.trans h2.symm)
    · rw [h2] at ek; linarith
  · rw [h'] at e1
    have hk1 : p k 1 < p u 1 := by
      by_contra h2
      have := mul_nonneg t0.le (sub_nonneg.2 (not_lt.1 h2))
      linarith
    have hk : k ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨fun h => by rw [h] at hk1; linarith, fun h => by rw [h, H.lev] at hk1; linarith⟩
    rcases fiveQuiet_third few U.hu U.hw U.hc hk U.uw U.uc U.wc with h2 | h2 | h2
    · rw [h2] at hk1; exact lt_irrefl _ hk1
    · rw [h2, ← U.lev] at hk1; exact lt_irrefl _ hk1
    · exact lk (h'.trans h2.symm)

/-- **One round while all robots are in the disc**: the potential goes down; or nobody moves; or only the lowest robot under two level ones moves. -/
theorem fiveQuiet_round_in (R : FiveQuietRound p q a b) (D : ∀ j ∈ fiveQuietInner a b, InDisc (p a) (p b) (p j)) (nc : ∃ k ∈ fiveQuietInner a b, ¬ OnCirc (p a) (p b) (p k)) :
    fiveQuietPot q a b < fiveQuietPot p a b ∨ q = p ∨
      (fiveQuietPot q a b ≤ fiveQuietPot p a b ∧ ∃ u w c, FiveQuietUnder p a b u w c ∧ FiveQuietUnder q a b u w c ∧ q u = p u ∧ q w = p w) := by
  have few := R.few
  have H := R.pair
  have K := fun j hj => fiveQuiet_kinds (j := j) R D nc hj
  have ea := R.ea
  have eb := R.eb
  -- rational places
  have r1 : ∀ j ∈ fiveQuietInner a b, q j ≠ p j → j ∉ fiveQuietRats q a b := fun j hj mj h => by
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 h
    rw [ea, eb] at h1 h2
    rcases (K j hj).resolve_left mj with ⟨M, -⟩ | ⟨u, w, B⟩
    · exact M.rat h1 h2
    · exact B.land.2 h1
  have r2 : fiveQuietRats q a b ⊆ fiveQuietRats p a b := fun j hj => by
    have hj' := (Finset.mem_filter.1 hj).1
    by_cases mj : q j = p j
    · have := (Finset.mem_filter.1 hj).2
      rw [ea, eb, mj] at this
      exact Finset.mem_filter.2 ⟨hj', this⟩
    · exact absurd hj (r1 j hj' mj)
  by_cases c1 : ∃ j ∈ fiveQuietRats p a b, q j ≠ p j
  · left
    obtain ⟨j, hj, mj⟩ := c1
    have h1 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨r2, fun h => r1 j (Finset.mem_filter.1 hj).1 mj (h ▸ hj)⟩)
    have h2 := fiveQuiet_pot_le (p := q) few
    have h3 : 73 * (fiveQuietRats p a b).card ≤ fiveQuietPot p a b := Nat.le_add_right _ _
    omega
  push Not at c1
  have r3 := Finset.card_le_card r2
  have K' : ∀ j ∈ fiveQuietInner a b, q j = p j ∨ (FiveQuietMove p a b j (q j) ∧ ¬ OnCirc (p a) (p b) (p j)) ∨ ∃ u w, FiveQuietBlind p a b j u w (q j) := fun j hj => by
    rcases K j hj with h | ⟨M, h | h⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨M, h⟩)
    · exact Or.inl (c1 j h)
    · exact Or.inr (Or.inr h)
  have lower : ∀ {j}, FiveQuietMove p a b j (q j) → ¬ OnCirc (p a) (p b) (p j) → q j 1 < p j 1 := fun M h => by
    rcases M.kind with ⟨-, h3, -⟩ | ⟨h', -⟩
    · exact h3
    · exact absurd h' h
  by_cases c2 : ∃ u w c, FiveQuietUnder p a b u w c
  · obtain ⟨u, w, c, U⟩ := id c2
    have P1 : fiveQuietPot p a b = 73 * (fiveQuietRats p a b).card + 40 := by unfold fiveQuietPot; rw [ite_eq_left c2]
    -- the lowest robot
    have hc : q c = p c ∨ OnCirc (p a) (p b) (q c) ∨ (q c 1 < p u 1 ∧ (q c 1 < p c 1 ∨ (p c 0 ≠ p u 0 ∧ p c 0 ≠ p w 0))) := by
      rcases K' c U.hc with h | ⟨M, h⟩ | ⟨u', w', B⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨(lower M h).trans U.low, Or.inl (lower M h)⟩)
      · have third := fun z hz => fiveQuiet_third (l := z) few U.hu U.hw U.hc hz U.uw U.uc U.wc
        have l1 := B.left
        have l2 := B.right
        rcases third u' B.hu with h1 | h1 | h1
        · rcases third w' B.hw with h2 | h2 | h2
          · rw [h1] at l1; rw [h2] at l2; linarith
          · have := B.low; rw [h1] at this l1; rw [h2] at l2; exact Or.inr (Or.inr ⟨this, Or.inr ⟨l1.ne', l2.ne⟩⟩)
          · exact absurd h2 B.wj
        · rcases third w' B.hw with h2 | h2 | h2
          · have := B.low; rw [h1, ← U.lev] at this; rw [h1] at l1; rw [h2] at l2; exact Or.inr (Or.inr ⟨this, Or.inr ⟨l2.ne, l1.ne'⟩⟩)
          · rw [h1] at l1; rw [h2] at l2; linarith
          · exact absurd h2 B.wj
        · exact absurd h1 B.uj
    have hc' : q c 1 < p u 1 := by
      rcases K' c U.hc with h | ⟨M, h⟩ | ⟨u', w', B⟩
      · rw [h]; exact U.low
      · exact (lower M h).trans U.low
      · have := B.low
        rcases fiveQuiet_third few U.hu U.hw U.hc B.hu U.uw U.uc U.wc with h1 | h1 | h1
        · rwa [h1] at this
        · rwa [h1, ← U.lev] at this
        · exact absurd h1 B.uj
    -- each of the two level ones
    have hu : ∀ {u w}, FiveQuietUnder p a b u w c → q u = p u ∨ OnCirc (p a) (p b) (q u) ∨ (p c 0 = p u 0 ∧ p c 1 < q u 1 ∧ (q w = p w → q u 1 ≠ p w 1)) := fun {u w} U => by
      have third := fun z hz => fiveQuiet_third (l := z) few U.hu U.hw U.hc hz U.uw U.uc U.wc
      rcases K' u U.hu with h | ⟨M, h⟩ | ⟨u', w', B⟩
      · exact Or.inl h
      · by_cases hC : OnCirc (p a) (p b) (q u)
        · exact Or.inr (Or.inl hC)
        right; right
        rcases M.kind with ⟨-, -, h4⟩ | ⟨h', -⟩
        swap
        · exact absurd h' h
        obtain ⟨h5, h6⟩ := h4.resolve_left hC
        have low := U.low
        rcases fiveQuiet_reason H U.hu h5 with ⟨k, hk, ki, sk, k0, k1⟩ | ⟨k, hk, l, hl, sk, sl, k1, l1, k0, l0⟩
        · have kc : k = c := ((third k hk).resolve_left ki).resolve_left fun h => by rw [h, U.lev] at k1; exact lt_irrefl _ k1
          rw [kc] at k0 k1 sk ki
          exact ⟨k0, h6 c ki sk k0 k1, fun _ => (M.lev w U.uw.symm (fiveQuiet_under_sees R.inj H few U w)).symm⟩
        · have g : ∀ z ∈ fiveQuietInner a b, p z 1 = p u 1 → p z 0 ≠ p u 0 → z = w := fun z hz z1 z0 => by
            rcases third z hz with h | h | h
            · rw [h] at z0; exact absurd rfl z0
            · exact h
            · rw [h] at z1; linarith
          rw [g k hk k1 k0.ne] at k0
          rw [g l hl l1 l0.ne'] at l0
          linarith
      · have h1 := B.below
        have h2 := B.lev
        have low := U.low
        have g : ∀ z ∈ fiveQuietInner a b, p u 1 < p z 1 → False := fun z hz h => by
          rcases third z hz with h' | h' | h' <;> rw [h'] at h
          · exact lt_irrefl _ h
          · rw [U.lev] at h; exact lt_irrefl _ h
          · linarith
        exact (g u' B.hu h1).elim
    have hu1 := hu U
    have hw1 := hu U.swap
    by_cases c3 : q u = p u ∧ q w = p w
    · right; right
      have U' : FiveQuietUnder q a b u w c := ⟨U.hu, U.hw, U.hc, U.uw, U.uc, U.wc, by rw [ea, eb, c3.1]; exact U.nu, by rw [ea, eb, c3.2]; exact U.nw,
        by rw [c3.1, c3.2]; exact U.lev, by rw [c3.1]; exact hc'⟩
      refine ⟨?_, u, w, c, U, U', c3⟩
      rw [P1]
      unfold fiveQuietPot
      rw [ite_eq_left ⟨u, w, c, U'⟩]
      omega
    · left
      have cols : p u 0 ≠ p w 0 := fun h => U.uw (R.inj (P_ext h U.lev))
      have e_uw : ¬ OnCirc (p a) (p b) (q u) → ¬ OnCirc (p a) (p b) (q w) → q u 1 ≠ q w 1 := fun n1 n2 e => by
        rcases hu1 with h | h | ⟨h1, h2, h3⟩
        · rcases hw1 with h' | h' | ⟨h1', h2', h3'⟩
          · exact c3 ⟨h, h'⟩
          · exact n2 h'
          · exact h3' h (by rw [← e, h])
        · exact n1 h
        · rcases hw1 with h' | h' | ⟨h1', h2', h3'⟩
          · exact h3 h' (by rw [e, h'])
          · exact n2 h'
          · exact cols (h1.symm.trans h1')
      have e_uc : ∀ {u w}, FiveQuietUnder p a b u w c → (q u = p u ∨ OnCirc (p a) (p b) (q u) ∨ (p c 0 = p u 0 ∧ p c 1 < q u 1 ∧ (q w = p w → q u 1 ≠ p w 1))) →
          (q c = p c ∨ OnCirc (p a) (p b) (q c) ∨ (q c 1 < p u 1 ∧ (q c 1 < p c 1 ∨ p c 0 ≠ p u 0))) →
          ¬ OnCirc (p a) (p b) (q u) → ¬ OnCirc (p a) (p b) (q c) → q u 1 ≠ q c 1 := fun {u w} U hu hc n1 n2 e => by
        have low := U.low
        rcases hu with h | h | ⟨h1, h2, h3⟩
        · rcases hc with h' | h' | ⟨h1', h2'⟩
          · rw [h, h'] at e; linarith
          · exact n2 h'
          · rw [h] at e; linarith
        · exact n1 h
        · rcases hc with h' | h' | ⟨h1', h2' | h2'⟩
          · rw [h'] at e; linarith
          · exact n2 h'
          · linarith
          · exact h2' h1
      have g1 := e_uc U hu1 (hc.imp id (Or.imp id fun h => ⟨h.1, h.2.imp id fun h => h.1⟩))
      have g2 := e_uc U.swap hw1 (hc.imp id (Or.imp id fun h => ⟨by rw [← U.lev]; exact h.1, h.2.imp id fun h => h.2⟩))
      have nL : ¬ FiveQuietLevel q a b := by
        rintro ⟨x, hx, y, hy, xy, n1, n2, e⟩
        rw [ea, eb] at n1 n2
        rcases fiveQuiet_third few U.hu U.hw U.hc hx U.uw U.uc U.wc with h | h | h <;>
          rcases fiveQuiet_third few U.hu U.hw U.hc hy U.uw U.uc U.wc with h' | h' | h' <;> subst h <;> subst h' <;>
          first
          | exact xy rfl
          | exact e_uw n1 n2 e
          | exact e_uw n2 n1 e.symm
          | exact g1 n1 n2 e
          | exact g1 n2 n1 e.symm
          | exact g2 n1 n2 e
          | exact g2 n2 n1 e.symm
      have nU : ¬ ∃ u w c, FiveQuietUnder q a b u w c := fun ⟨u, w, c, V⟩ => nL ⟨u, V.hu, w, V.hw, V.uw, V.nu, V.nw, V.lev⟩
      have := fiveQuiet_rest_le (p := q) few
      rw [P1]
      unfold fiveQuietPot
      rw [ite_eq_right nU, ite_eq_right nL]
      omega
  · -- nobody is under two level robots
    have K2 : ∀ j ∈ fiveQuietInner a b, q j = p j ∨ (FiveQuietMove p a b j (q j) ∧ ¬ OnCirc (p a) (p b) (p j)) := fun j hj => by
      rcases K' j hj with h | h | ⟨u, w, B⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd ⟨u, w, j, B.hu, B.hw, hj, fun h => by have h1 := B.left; have h2 := B.right; rw [h] at h1; linarith, B.uj, B.wj, B.inu.2, B.inw.2, B.lev, B.below⟩ c2
    by_cases c3 : ∃ j ∈ fiveQuietInner a b, q j ≠ p j
    swap
    · push Not at c3
      right; left
      funext j
      by_cases ja : j = a
      · rw [ja, ea]
      by_cases jb : j = b
      · rw [jb, eb]
      exact c3 j (fiveQuiet_inner.2 ⟨ja, jb⟩)
    left
    have sub : fiveQuietOff q a b ⊆ fiveQuietOff p a b := fun j hj => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
      refine Finset.mem_filter.2 ⟨h1, ?_⟩
      rcases K2 j h1 with h | h
      · rwa [ea, eb, h] at h2
      · exact h.2
    have hQ : 8 * (fiveQuietOff q a b).card + fiveQuietPsi q a b < 8 * (fiveQuietOff p a b).card + fiveQuietPsi p a b := by
      by_cases c4 : ∃ j ∈ fiveQuietInner a b, q j ≠ p j ∧ OnCirc (p a) (p b) (q j)
      · obtain ⟨j, hj, mj, hC⟩ := c4
        have h1 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨sub, fun h => by
          have h2 : j ∈ fiveQuietOff p a b := Finset.mem_filter.2 ⟨hj, ((K2 j hj).resolve_left mj).2⟩
          rw [← h] at h2
          have h3 := (Finset.mem_filter.1 h2).2
          rw [ea, eb] at h3
          exact h3 hC⟩)
        have h2 := fiveQuiet_psi_le (p := q) few
        omega
      · push Not at c4
        have h1 := Finset.card_le_card sub
        have h2 := fiveQuiet_psi H few (fun j hj => by
          by_cases mj : q j = p j
          · exact Or.inl mj
          · obtain ⟨M, h⟩ := (K2 j hj).resolve_left mj
            exact Or.inr (fiveQuiet_sinks M h (c4 j hj mj))) c3
        omega
    have hL : FiveQuietLevel q a b → FiveQuietLevel p a b := by
      rintro ⟨x, hx, y, hy, xy, n1, n2, e⟩
      rw [ea, eb] at n1 n2
      by_cases mx : q x = p x
      · by_cases my : q y = p y
        · exact ⟨x, hx, y, hy, xy, by rwa [mx] at n1, by rwa [my] at n2, by rwa [mx, my] at e⟩
        · obtain ⟨M, h⟩ := (K2 y hy).resolve_left my
          exact (fiveQuiet_apart R hy hx xy.symm M h n2 (Or.inl mx) e.symm).elim
      · obtain ⟨M, h⟩ := (K2 x hx).resolve_left mx
        exact (fiveQuiet_apart R hx hy xy M h n1 ((K2 y hy).imp id fun h => ⟨h.1, h.2, n2⟩) e).elim
    have hU : (∃ u w c, FiveQuietUnder q a b u w c) → FiveQuietLevel q a b := fun ⟨u, w, c, V⟩ => ⟨u, V.hu, w, V.hw, V.uw, V.nu, V.nw, V.lev⟩
    unfold fiveQuietPot
    rw [ite_eq_right c2]
    by_cases c5 : FiveQuietLevel p a b
    · rw [ite_eq_left c5]
      split_ifs <;> omega
    · rw [ite_eq_right c5, ite_eq_right fun h => c5 (hL (hU h)), ite_eq_right fun h => c5 (hL h)]
      omega

/-! ## One robot outside the disc -/

/-- `z` is on the line through an end and the robot `d`. -/
def FiveQuietRay (p : Config n) (a b d : Fin n) (z : P) : Prop := turn (p a) (p d) z = 0 ∨ turn (p b) (p d) z = 0

/-- The weight of a place: `3` at a rational place of the circle, `2` inside, `1` on the circle on a line through an end and `d`, else `0`. -/
def fiveQuietWeight (p : Config n) (a b d j : Fin n) : ℕ :=
  if j = d then 0
  else if ¬ OnCirc (p a) (p b) (p j) then 2
  else if FiveSingleBlindRat (p a) (p b) (p j) then 3
  else if FiveQuietRay p a b d (p j) then 1 else 0

/-- The sum of the weights and the shared columns. -/
def fiveQuietSum (p : Config n) (a b d : Fin n) : ℕ := 8 * (∑ j ∈ fiveQuietInner a b, fiveQuietWeight p a b d j) + fiveQuietPsi p a b

/-- **A robot `i` that rests for good**: on the circle, at no rational place, on no line through an end and `d`; and no other robot is on one line with `i` and `d`. -/
def FiveQuietFixed (p : Config n) (a b d : Fin n) : Prop := ∃ i ∈ fiveQuietInner a b, i ≠ d ∧ OnCirc (p a) (p b) (p i) ∧ ¬ FiveSingleBlindRat (p a) (p b) (p i) ∧
  ¬ FiveQuietRay p a b d (p i) ∧ ∀ k ∈ fiveQuietInner a b, k ≠ d → k ≠ i → turn (p i) (p k) (p d) ≠ 0

/-- **What holds after an active end saw nobody outside**: no robot is on one line with `d` and a robot `i` at a rational place of the circle, unless `i` is on a line through an end and `d`. -/
def FiveQuietClear (p : Config n) (a b d : Fin n) : Prop := ∀ i ∈ fiveQuietInner a b, i ≠ d → OnCirc (p a) (p b) (p i) → FiveSingleBlindRat (p a) (p b) (p i) →
  ¬ FiveQuietRay p a b d (p i) → ∀ k ∈ fiveQuietInner a b, k ≠ d → k ≠ i → turn (p i) (p k) (p d) ≠ 0

/-- The potential with one robot outside. -/
def fiveQuietOut (p : Config n) (a b d : Fin n) : ℕ := if FiveQuietFixed p a b d then fiveQuietSum p a b d else 80 + fiveQuietSum p a b d

theorem fiveQuiet_sum_le (few : (fiveQuietInner a b).card ≤ 3) : fiveQuietSum p a b d ≤ 79 := by
  have h1 : ∑ j ∈ fiveQuietInner a b, fiveQuietWeight p a b d j ≤ (fiveQuietInner a b).card * 3 := by
    refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
    unfold fiveQuietWeight; split_ifs <;> omega
  have h2 := fiveQuiet_psi_le (p := p) few
  unfold fiveQuietSum
  omega

theorem fiveQuiet_out_bound (few : (fiveQuietInner a b).card ≤ 3) : fiveQuietOut p a b d ≤ 159 := by
  have := fiveQuiet_sum_le (p := p) (d := d) few
  unfold fiveQuietOut; split_ifs <;> omega

theorem fiveQuiet_turn_rot (x y z : P) : turn x y z = turn y z x := by unfold turn; ring
theorem fiveQuiet_turn_neg (x y z : P) : turn x y z = -turn y x z := by unfold turn; ring

/-- Two lines through `d` that share another place are one line. -/
theorem fiveQuiet_turn_trans {x y z w : P} (hyz : y ≠ z) (h1 : turn x y z = 0) (h2 : turn w y z = 0) : turn x w z = 0 := by
  unfold turn at *
  have k0 : (z 0 - y 0) * ((w 0 - x 0) * (z 1 - x 1) - (w 1 - x 1) * (z 0 - x 0)) = 0 := by
    linear_combination (x 0 - z 0) * h2 - (w 0 - z 0) * h1
  have k1 : (z 1 - y 1) * ((w 0 - x 0) * (z 1 - x 1) - (w 1 - x 1) * (z 0 - x 0)) = 0 := by
    linear_combination (x 1 - z 1) * h2 - (w 1 - z 1) * h1
  by_contra h
  exact hyz (P_ext (by linarith [(mul_eq_zero.1 k0).resolve_right h]) (by linarith [(mul_eq_zero.1 k1).resolve_right h]))

/-- One round with exactly the robot `d` outside, before and after. -/
structure FiveQuietOne (p q : Config n) (a b d : Fin n) : Prop where
  round : FiveQuietRound p q a b
  hd : d ∈ fiveQuietInner a b
  out : ¬ InDisc (p a) (p b) (p d)
  disc : ∀ j ∈ fiveQuietInner a b, j ≠ d → InDisc (p a) (p b) (p j)
  disc' : ∀ j ∈ fiveQuietInner a b, j ≠ d → InDisc (q a) (q b) (q j)

/-- **A robot outside the disc rests** (five robots). -/
theorem fiveQuiet_stays (R : FiveQuietRound p q a b) (hd : d ∈ fiveQuietInner a b) (out : ¬ InDisc (p a) (p b) (p d)) : q d = p d := by
  rcases R.kind d hd with h | ⟨-, -, M⟩ | ⟨u, w, B⟩ | F
  · exact h
  · exact absurd M.disc out
  · exact absurd B.disc out
  · exact absurd (le_of_eq F.circ) out

/-- Who does not see `d` is on a line with `d` and the third robot. -/
theorem fiveQuiet_behind (R : FiveQuietRound p q a b) (hd : d ∈ fiveQuietInner a b) (hi : i ∈ fiveQuietInner a b) (hk : k ∈ fiveQuietInner a b) (di : i ≠ d) (dk : k ≠ d) (ki : k ≠ i)
    (h : ¬ SeesOpaque p i d) : turn (p i) (p k) (p d) = 0 := by
  obtain ⟨l, hl, li, ld, hb, -⟩ := fiveQuiet_hider R.inj R.pair (Or.inl (fiveQuiet_low R.pair hi)) h
  have : l = k := ((fiveQuiet_third R.few hi hd hk hl di ki.symm dk.symm).resolve_left li).resolve_left ld
  rw [← this]; exact fiveQuiet_between_turn hb

/-- The two robots of the disc see each other. -/
theorem fiveQuiet_mutual (R : FiveQuietRound p q a b) (hd : d ∈ fiveQuietInner a b) (out : ¬ InDisc (p a) (p b) (p d)) (hi : i ∈ fiveQuietInner a b) (hk : k ∈ fiveQuietInner a b)
    (di : i ≠ d) (dk : k ≠ d) (ki : k ≠ i) (Di : InDisc (p a) (p b) (p i)) (Dk : InDisc (p a) (p b) (p k)) : SeesOpaque p i k := by
  by_contra h
  obtain ⟨l, hl, li, lk, ⟨t, t0, t1, e0, e1⟩, -⟩ := fiveQuiet_hider R.inj R.pair (Or.inl (fiveQuiet_low R.pair hi)) h
  have : l = d := ((fiveQuiet_third R.few hi hk hd hl ki.symm di dk).resolve_left li).resolve_left lk
  rw [this] at e0 e1
  exact out (seg_in Di Dk (R.inj.ne ki.symm) t0 t1 e0 e1).1

/-- A robot of the circle that is on one line with `d` and another robot of the circle is on no line through an end and `d`. -/
theorem fiveQuiet_noRay (hp : Function.Injective p) (H : Pair (-1) p a b) (hi : i ∈ fiveQuietInner a b) (hk : k ∈ fiveQuietInner a b) (di : i ≠ d) (ki : k ≠ i)
    (ci : OnCirc (p a) (p b) (p i)) (ck : OnCirc (p a) (p b) (p k)) (h : turn (p i) (p k) (p d) = 0) : ¬ FiveQuietRay p a b d (p i) := by
  obtain ⟨ca, cb⟩ := fiveQuiet_onEnds H.lev.symm
  obtain ⟨ia, ib⟩ := fiveQuiet_inner.1 hi
  obtain ⟨ka, kb⟩ := fiveQuiet_inner.1 hk
  have key : ∀ e, OnCirc (p a) (p b) (p e) → i ≠ e → k ≠ e → turn (p e) (p d) (p i) ≠ 0 := fun e ce ie ke h' => by
    have h1 : turn (p e) (p i) (p d) = 0 := by rw [fiveQuiet_turn_neg, fiveQuiet_turn_rot] at *; unfold turn at *; linarith
    have h2 : turn (p k) (p i) (p d) = 0 := by rw [fiveQuiet_turn_neg, h, neg_zero]
    have h3 := fiveQuiet_turn_trans (hp.ne di) h1 h2
    -- `e`, `k`, `i` on one line
    have h4 : turn (p e) (p k) (p i) = 0 := by
      have a1 : turn (p e) (p d) (p i) = 0 := h'
      have a2 : turn (p k) (p d) (p i) = 0 := by unfold turn at h2 ⊢; linarith
      exact fiveQuiet_turn_trans (hp.ne di.symm) a1 a2
    exact fiveQuiet_three ce ck ci (hp.ne ke.symm) (hp.ne ie.symm) (hp.ne ki) h4
  rintro (h' | h')
  · exact key a ca ia ka h'
  · exact key b cb ib kb h'

/-- **The weights in a round** of a robot that sees somebody off the circle: its weight goes down, or it sinks. -/
theorem fiveQuiet_weight (O : FiveQuietOne p q a b d) (hj : j ∈ fiveQuietInner a b) (jd : j ≠ d) (sa : SeesOpaque p j a) (sb : SeesOpaque p j b) (M : FiveQuietMove p a b j (q j)) :
    fiveQuietWeight q a b d j < fiveQuietWeight p a b d j ∨ (fiveQuietWeight q a b d j ≤ fiveQuietWeight p a b d j ∧ FiveQuietSinks p j (q j)) := by
  have R := O.round
  have ed := fiveQuiet_stays R O.hd O.out
  obtain ⟨ca, cb⟩ := fiveQuiet_onEnds R.pair.lev.symm
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  obtain ⟨da, db⟩ := fiveQuiet_inner.1 O.hd
  unfold fiveQuietWeight FiveQuietRay
  rw [R.ea, R.eb, ed, ite_eq_right jd, ite_eq_right jd]
  have hr := M.rat
  rcases M.kind with ⟨h1, -, -⟩ | ⟨h1, -, h3, h4⟩
  · rw [ite_eq_left h1]
    by_cases hC : OnCirc (p a) (p b) (q j)
    · left; rw [ite_eq_right (not_not.2 hC), ite_eq_right (hr hC)]; split_ifs <;> omega
    · right; rw [ite_eq_left hC]; exact ⟨le_rfl, fiveQuiet_sinks M h1 hC⟩
  · left
    rw [ite_eq_right (not_not.2 h1)]
    by_cases hR : FiveSingleBlindRat (p a) (p b) (p j)
    · rw [ite_eq_left hR]
      by_cases hC : OnCirc (p a) (p b) (q j)
      · rw [ite_eq_right (not_not.2 hC), ite_eq_right (hr hC)]; split_ifs <;> omega
      · rw [ite_eq_left hC]; omega
    · obtain ⟨v, vj, sv, hv, ht⟩ := h4.resolve_left hR
      have va : v ≠ a := fun h => hv (by rw [h]; exact le_of_eq ca)
      have vb : v ≠ b := fun h => hv (by rw [h]; exact le_of_eq cb)
      have vd : v = d := by
        by_contra h; exact hv (O.disc v (fiveQuiet_inner.2 ⟨va, vb⟩) h)
      rw [vd] at sv ht hv
      have hC : OnCirc (p a) (p b) (q j) := h3.resolve_right fun h => hv (h d jd.symm sv da db)
      have n1 := M.off a d ja.symm jd.symm da.symm sa sv
      have n2 := M.off b d jb.symm jd.symm db.symm sb sv
      rw [ite_eq_right hR, ite_eq_left ht, ite_eq_right (not_not.2 hC), ite_eq_right (hr hC), ite_eq_right (not_or.2 ⟨n1, n2⟩)]
      omega

/-- **One round with one robot outside**: the statement `FiveQuietClear` is kept, and the potential goes down unless nobody moves. -/
theorem fiveQuiet_round_out (O : FiveQuietOne p q a b d) (hK : FiveQuietClear p a b d) :
    FiveQuietClear q a b d ∧ (q = p ∨ fiveQuietOut q a b d < fiveQuietOut p a b d) := by
  have R := O.round
  have few := R.few
  have H := R.pair
  have hd := O.hd
  have ed := fiveQuiet_stays R hd O.out
  have ea := R.ea
  have eb := R.eb
  have nC : ¬ OnCirc (p a) (p b) (p d) := fun h => O.out (le_of_eq h)
  -- no robot is without sight of both ends
  have noB : ∀ j ∈ fiveQuietInner a b, ¬ ∃ u w, FiveQuietBlind p a b j u w (q j) := fun j hj ⟨u, w, B⟩ => by
    have uw : u ≠ w := fun h => by have h1 := B.left; have h2 := B.right; rw [h] at h1; linarith
    have ud : u ≠ d := fun h => O.out (h ▸ B.inu.1)
    have wd : w ≠ d := fun h => O.out (h ▸ B.inw.1)
    have jd : j ≠ d := fun h => O.out (h ▸ B.disc)
    rcases fiveQuiet_third few B.hu B.hw hj hd uw B.uj B.wj with h | h | h
    · exact ud h.symm
    · exact wd h.symm
    · exact jd h.symm
  by_cases c1 : ∃ j ∈ fiveQuietInner a b, q j ≠ p j ∧ FiveQuietFull p a b j (q j)
  · -- a robot of the circle does not see `d`
    obtain ⟨j, hj, mj, F⟩ := c1
    have jd : j ≠ d := fun h => nC (h ▸ F.circ)
    have hns : ¬ SeesOpaque p j d := fun h => nC (F.all d hd jd.symm h)
    obtain ⟨k, hk, kj, kd, hbt, sk⟩ := fiveQuiet_hider R.inj H (Or.inl (fiveQuiet_low H hj)) hns
    have ck := F.all k hk kj sk
    have line := fiveQuiet_between_turn hbt
    have line' : turn (p k) (p j) (p d) = 0 := by rw [fiveQuiet_turn_neg, line, neg_zero]
    have rj := fiveQuiet_noRay R.inj H hj hk jd kj F.circ ck line
    have rk := fiveQuiet_noRay R.inj H hk hj kd kj.symm ck F.circ line'
    have nj : ¬ FiveSingleBlindRat (p a) (p b) (p j) := fun h => hK j hj jd F.circ h rj k hk kd kj line
    have nk : ¬ FiveSingleBlindRat (p a) (p b) (p k) := fun h => hK k hk kd ck h rk j hj jd kj.symm line'
    have cq : OnCirc (p a) (p b) (q j) := F.land.resolve_right fun h => nj h.1
    have third := fun z hz => fiveQuiet_third (l := z) few hj hk hd hz kj.symm jd kd
    -- `k` rests
    have qk : q k = p k := by
      rcases R.kind k hk with h | ⟨-, -, M⟩ | h | F'
      · exact h
      · exfalso
        rcases M.kind with ⟨h, -⟩ | ⟨-, -, -, h4⟩
        · exact h ck
        obtain ⟨v, vj, sv, hv, ht⟩ := h4.resolve_left nk
        obtain ⟨ca, cb⟩ := fiveQuiet_onEnds H.lev.symm
        have va : v ≠ a := fun h => hv (by rw [h]; exact le_of_eq ca)
        have vb : v ≠ b := fun h => hv (by rw [h]; exact le_of_eq cb)
        have vd : v = d := by
          by_contra h; exact hv (O.disc v (fiveQuiet_inner.2 ⟨va, vb⟩) h)
        rw [vd] at ht
        exact rk ht
      · exact absurd h (noB k hk)
      · exfalso
        have hns' : ¬ SeesOpaque p k d := fun h => nC (F'.all d hd kd.symm h)
        obtain ⟨l, hl, lk, ld, ⟨t, t0, t1, e0, e1⟩, -⟩ := fiveQuiet_hider R.inj H (Or.inl (fiveQuiet_low H hk)) hns'
        have hlj : l = j := ((third l hl).resolve_right fun h => h.elim lk ld)
        obtain ⟨r, r0, r1, f0, f1⟩ := hbt
        rw [hlj] at e0 e1
        have g0 : (1 - r) * (1 - t) < 1 := by nlinarith
        have z0 : (1 - (1 - r) * (1 - t)) * (p j 0 - p d 0) = 0 := by linear_combination (1 - t) * f0 + e0
        have z1 : (1 - (1 - r) * (1 - t)) * (p j 1 - p d 1) = 0 := by linear_combination (1 - t) * f1 + e1
        have nz : 1 - (1 - r) * (1 - t) ≠ 0 := by linarith
        exact jd (R.inj (P_ext (by linarith [(mul_eq_zero.1 z0).resolve_left nz]) (by linarith [(mul_eq_zero.1 z1).resolve_left nz])))
    have off : turn (p k) (q j) (p d) ≠ 0 := fun h => by
      have h1 : turn (q j) (p k) (p d) = 0 := by rw [fiveQuiet_turn_neg, h, neg_zero]
      have h2 : turn (p j) (p d) (p k) = 0 := by unfold turn at line ⊢; linarith
      have h3 : turn (q j) (p d) (p k) = 0 := by unfold turn at h1 ⊢; linarith
      have h4 := fiveQuiet_turn_trans (R.inj.ne kd.symm) h2 h3
      exact fiveQuiet_three F.circ cq ck (Ne.symm mj) (R.inj.ne kj.symm) (by rw [← qk]; exact R.inj'.ne kj.symm) h4
    have fixed : FiveQuietFixed q a b d := by
      refine ⟨k, hk, kd, by rwa [ea, eb, qk], by rwa [ea, eb, qk], by unfold FiveQuietRay at rk ⊢; rwa [ea, eb, qk, ed], fun x hx xd xk => ?_⟩
      have : x = j := (third x hx).resolve_right fun h => h.elim xk xd
      rw [this, qk, ed]; exact off
    refine ⟨fun i hi id ci hr hray x hx xd xi => ?_, Or.inr ?_⟩
    · rcases third i hi with h | h | h
      · have : x = k := ((third x hx).resolve_left (by rw [← h]; exact xi)).resolve_right xd
        rw [h, this, qk, ed, fiveQuiet_turn_neg]
        exact neg_ne_zero.2 off
      · rw [h, ea, eb, qk] at hr; exact absurd hr nk
      · exact absurd h id
    · have nf : ¬ FiveQuietFixed p a b d := by
        rintro ⟨i, hi, id, -, -, -, h⟩
        rcases third i hi with h' | h' | h'
        · rw [h'] at h; exact h k hk kd kj line
        · rw [h'] at h; exact h j hj jd kj.symm line'
        · exact id h'
      have := fiveQuiet_sum_le (p := q) (d := d) few
      unfold fiveQuietOut
      rw [ite_eq_left fixed, ite_eq_right nf]
      omega
  · -- every robot that moves sees somebody off the circle
    have K : ∀ j ∈ fiveQuietInner a b, q j = p j ∨ (j ≠ d ∧ SeesOpaque p j a ∧ SeesOpaque p j b ∧ FiveQuietMove p a b j (q j)) := fun j hj => by
      by_cases mj : q j = p j
      · exact Or.inl mj
      rcases R.kind j hj with h | h | h | h
      · exact Or.inl h
      · exact Or.inr ⟨fun h' => mj (by rw [h', ed]), h⟩
      · exact absurd h (noB j hj)
      · exact absurd ⟨j, hj, mj, h⟩ c1
    -- the line through `d` and a robot at rest is left by the other one
    have leave : ∀ i ∈ fiveQuietInner a b, ∀ k ∈ fiveQuietInner a b, i ≠ d → k ≠ d → k ≠ i → q i = p i → turn (p i) (p k) (p d) ≠ 0 → turn (q i) (q k) (q d) ≠ 0 :=
      fun i hi k hk id kd ki qi h => by
        rw [qi, ed]
        rcases K k hk with h' | ⟨-, -, -, M⟩
        · rw [h']; exact h
        · have sd : SeesOpaque p k d := by
            by_contra hs
            have := fiveQuiet_behind R hd hk hi kd id ki.symm hs
            rw [fiveQuiet_turn_neg] at this
            exact h (neg_eq_zero.1 this)
          have si := fiveQuiet_mutual R hd O.out hk hi kd id ki.symm (O.disc k hk kd) (O.disc i hi id)
          have := M.off i d ki.symm kd.symm id si sd
          intro h'
          refine this ?_
          unfold turn at h' ⊢; linarith
    refine ⟨fun i hi id ci hr hray k hk kd ki => ?_, ?_⟩
    · have qi : q i = p i := by
        rcases K i hi with h | ⟨-, -, -, M⟩
        · exact h
        · rw [ea, eb] at ci hr; exact absurd hr (M.rat ci)
      refine leave i hi k hk id kd ki qi (hK i hi id (by rwa [ea, eb, qi] at ci) (by rwa [ea, eb, qi] at hr) ?_ k hk kd ki)
      unfold FiveQuietRay at hray ⊢
      rwa [ea, eb, qi, ed] at hray
    by_cases c2 : ∃ j ∈ fiveQuietInner a b, q j ≠ p j
    swap
    · push Not at c2
      left
      funext j
      by_cases ja : j = a
      · rw [ja, ea]
      by_cases jb : j = b
      · rw [jb, eb]
      exact c2 j (fiveQuiet_inner.2 ⟨ja, jb⟩)
    right
    have same : ∀ j, q j = p j → fiveQuietWeight q a b d j = fiveQuietWeight p a b d j := fun j h => by
      unfold fiveQuietWeight FiveQuietRay; rw [ea, eb, ed, h]
    have W : ∀ j ∈ fiveQuietInner a b, fiveQuietWeight q a b d j ≤ fiveQuietWeight p a b d j := fun j hj => by
      rcases K j hj with h | ⟨jd, sa, sb, M⟩
      · exact (same j h).le
      · rcases fiveQuiet_weight O hj jd sa sb M with h | h
        · exact h.le
        · exact h.1
    have hS : fiveQuietSum q a b d < fiveQuietSum p a b d := by
      unfold fiveQuietSum
      by_cases c3 : ∃ j ∈ fiveQuietInner a b, fiveQuietWeight q a b d j < fiveQuietWeight p a b d j
      · have h1 := Finset.sum_lt_sum W c3
        have h2 := fiveQuiet_psi_le (p := q) few
        omega
      · push Not at c3
        have h1 := Finset.sum_le_sum W
        have h2 := fiveQuiet_psi H few (fun j hj => by
          rcases K j hj with h | ⟨jd, sa, sb, M⟩
          · exact Or.inl h
          · exact Or.inr ((fiveQuiet_weight O hj jd sa sb M).resolve_left (not_lt.2 (c3 j hj))).2) c2
        omega
    have hF : FiveQuietFixed p a b d → FiveQuietFixed q a b d := by
      rintro ⟨i, hi, id, ci, nr, nray, h⟩
      have qi : q i = p i := by
        rcases K i hi with h' | ⟨-, -, -, M⟩
        · exact h'
        exfalso
        rcases M.kind with ⟨h', -⟩ | ⟨-, -, -, h4⟩
        · exact h' ci
        obtain ⟨v, vj, sv, hv, ht⟩ := h4.resolve_left nr
        obtain ⟨ca, cb⟩ := fiveQuiet_onEnds H.lev.symm
        have va : v ≠ a := fun h => hv (by rw [h]; exact le_of_eq ca)
        have vb : v ≠ b := fun h => hv (by rw [h]; exact le_of_eq cb)
        have vd : v = d := by
          by_contra h; exact hv (O.disc v (fiveQuiet_inner.2 ⟨va, vb⟩) h)
        rw [vd] at ht
        exact nray ht
      refine ⟨i, hi, id, by rwa [ea, eb, qi], by rwa [ea, eb, qi], by unfold FiveQuietRay at nray ⊢; rwa [ea, eb, qi, ed], fun k hk kd ki => ?_⟩
      exact leave i hi k hk id kd ki qi (h k hk kd ki)
    unfold fiveQuietOut
    by_cases c4 : FiveQuietFixed p a b d
    · rw [ite_eq_left c4, ite_eq_left (hF c4)]; exact hS
    · rw [ite_eq_right c4]; split_ifs <;> omega

/-- **After an end saw nobody outside, `FiveQuietClear` holds.** -/
theorem fiveQuiet_clear (hp : Function.Injective p) (H : Pair (-1) p a b) (few : (fiveQuietInner a b).card ≤ 3) (hd : d ∈ fiveQuietInner a b) {e : Fin n} (he : e = a ∨ e = b)
    (h : ¬ SeesOpaque p e d) : FiveQuietClear p a b d := by
  obtain ⟨l, hl, -, ld, hb, -⟩ := fiveQuiet_hider hp H (Or.inr (fiveQuiet_low H hd)) h
  have ht := fiveQuiet_between_turn hb
  have ray : ∀ {z : P}, turn (p e) (p d) z = 0 → FiveQuietRay p a b d z := fun h => by
    rcases he with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
  intro i hi id ci hr hray k hk kd ki h'
  rcases fiveQuiet_third few hi hk hd hl ki.symm id kd with h1 | h1 | h1
  · rw [h1] at ht
    exact hray (ray (by unfold turn at ht ⊢; linarith))
  · rw [h1] at ht
    have := fiveQuiet_turn_trans (hp.ne kd) ht h'
    exact hray (ray (by unfold turn at this ⊢; linarith))
  · exact ld h1

/-! ## Two robots outside the disc -/

/-- **An end that is active and rests sees nobody outside the disc.** -/
theorem fiveQuiet_end_sees (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (hj : j ∈ fiveQuietInner a b) (out : ¬ InDisc (p a) (p b) (p j)) :
    (a ∈ τ → step5 χ n m col τ s p a = p a → ¬ SeesOpaque p a j) ∧ (b ∈ τ → step5 χ n m col τ s p b = p b → ¬ SeesOpaque p b j) := by
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  have hl := fiveQuiet_lt H
  constructor <;> intro hσ hst h
  · have h1 := (pair_round (χ := χ) (col := col) hp H hs hσ).1 hst j ja jb h
    exact out ((inDisc_iff hl).2 h1)
  · have h1 := (pair_round (χ := χ) (col := col) hp (Pair.swap H) hs hσ).1 hst j jb ja h
    refine out ((inDisc_iff hl).2 ?_)
    unfold Cap at h1
    rw [H.lev] at h1
    linarith

/-- **An end that is active and rests is on one line with any two robots outside** (five robots). -/
theorem fiveQuiet_end_line {e : Fin n} (he : e = a ∨ e = b) (hp : Function.Injective p) (H : Pair (-1) p a b) (few : (fiveQuietInner a b).card ≤ 3) (hj : j ∈ fiveQuietInner a b)
    (hd : d ∈ fiveQuietInner a b) (jd : j ≠ d) (blind : ∀ z ∈ fiveQuietInner a b, ¬ InDisc (p a) (p b) (p z) → ¬ SeesOpaque p e z)
    (oj : ¬ InDisc (p a) (p b) (p j)) (od : ¬ InDisc (p a) (p b) (p d)) : turn (p e) (p j) (p d) = 0 := by
  have key : ∀ z ∈ fiveQuietInner a b, ¬ InDisc (p a) (p b) (p z) → ∃ l ∈ fiveQuietInner a b, l ≠ j ∧ l ≠ d ∧ turn (p e) (p l) (p z) = 0 := fun z hz oz => by
    obtain ⟨l, hl, -, -, hb, sl⟩ := fiveQuiet_hider hp H (Or.inr (fiveQuiet_low H hz)) (blind z hz oz)
    have hD : InDisc (p a) (p b) (p l) := by by_contra h; exact blind l hl h sl
    exact ⟨l, hl, fun h => oj (h ▸ hD), fun h => od (h ▸ hD), fiveQuiet_between_turn hb⟩
  obtain ⟨l, hl, lj, ld, h1⟩ := key j hj oj
  obtain ⟨l', hl', lj', ld', h2⟩ := key d hd od
  have : l' = l := ((fiveQuiet_third few hj hd hl hl' jd lj.symm ld.symm).resolve_left lj').resolve_left ld'
  rw [this] at h2
  have le : p e ≠ p l := hp.ne fun h => by
    rcases he with h' | h'
    · exact (fiveQuiet_inner.1 hl).1 (h.symm.trans h')
    · exact (fiveQuiet_inner.1 hl).2 (h.symm.trans h')
  have h3 : turn (p j) (p e) (p l) = 0 := by unfold turn at h1 ⊢; linarith
  have h4 : turn (p d) (p e) (p l) = 0 := by unfold turn at h2 ⊢; linarith
  -- the three places are on the line through `e` and `l`
  have h5 := fiveQuiet_turn_trans (z := p l) le h3 h4
  have h6 := fiveQuiet_turn_trans (x := p j) (y := p l) (z := p e) (w := p d) le.symm (by unfold turn at h3 ⊢; linarith) (by unfold turn at h4 ⊢; linarith)
  unfold turn at h6 ⊢; linarith

/-! ## A robot at rest with a complete view -/

/-- What a legal view of `u` says: two colours, ends of one colour, general position, and all others are at a place of their colour. -/
structure FiveQuietLegal (col : Fin n → Fin m) (p : Config n) (a b u : Fin n) : Prop where
  two : TwoColours col
  ends : col a = col b
  apart : ThreeWaiting.Ap p a b
  good : ∀ R : View m, R.n = n → R.k = (Finset.univ.image col).card → ∀ j ∈ body a b, j ≠ u → ThreeWaiting.Good R (ThreeWaiting.pl m p a b) col a j

/-- **A robot off the circle that sees everybody and rests when it is active has a legal view.** -/
theorem fiveQuiet_legal (hχ : Chooser χ) (htw : Twice col) (hp : Function.Injective p) (H : Pair (-1) p a b) (D : ∀ j ∈ fiveQuietInner a b, InDisc (p a) (p b) (p j))
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hσ : u ∈ τ) (hu : u ∈ fiveQuietInner a b) (nu : ¬ OnCirc (p a) (p b) (p u)) (see : ∀ k, SeesOpaque p u k)
    (hr : step5 χ n m col τ s p u = p u) : FiveQuietLegal col p a b u := by
  obtain ⟨ua, ub⟩ := fiveQuiet_inner.1 hu
  have hm : 0 < m := Fin.pos (col u)
  have Hd : InnerPoint.Diam p a b := ⟨H.lev.symm, fiveQuiet_lt H, fun i ia ib => ⟨H.low i ia ib, D i (fiveQuiet_inner.2 ⟨ia, ib⟩)⟩⟩
  have e1 : step5 χ n m col τ s p u = Program.flip (s u) (rule5By χ (fl (s u) p u) (globalView col (fl (s u) p) u)) := by
    rw [← dest5 (hs u)]; exact ite_eq_left hσ
  have hx : rule5By χ (fl (s u) p u) (globalView col (fl (s u) p) u) = fl (s u) p u := by
    rw [← Program.flip_flip (hs u) (rule5By χ (fl (s u) p u) (globalView col (fl (s u) p) u)), ← e1, hr]
  obtain ⟨a', b', hAB, B, low⟩ := fiveQuiet_base H (hs u)
  have hq := fl_inj (hs u) hp
  obtain ⟨a₂, b₂, hf, Hf, hun, hch⟩ := ThreeWaiting.frame (col := col) hm Hd hp (hs u)
  obtain ⟨rfl, rfl⟩ : a' = a₂ ∧ b' = b₂ := by
    have h1 : a' = a₂ := by
      by_contra h; exact lt_asymm (B.left a₂ (Ne.symm h)) (StageInside.left_lt Hf h)
    refine ⟨h1, ?_⟩
    rcases hAB with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rcases hf with ⟨-, h4, h5⟩ | ⟨-, h4, h5⟩
    · exact absurd (h2.symm.trans (h1.trans h4)) (fiveQuiet_lt H |> fun h h' => by rw [h'] at h; exact lt_irrefl _ h)
    · rw [h3, h5]
    · rw [h3, h5]
    · exact absurd (h2.symm.trans (h1.trans h4)) (fiveQuiet_lt H |> fun h h' => by rw [h'] at h; exact lt_irrefl _ h)
  have ua' : u ≠ a' := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have ub' : u ≠ b' := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have sv : ∀ i, SeesOpaque (fl (s u) p) u i := fun i => (sees_flip (hs u) p u i).2 (see i)
  have nu' : ¬ OnCirc (fl (s u) p a') (fl (s u) p b') (fl (s u) p u) := fun h => nu ((unit_onC Hd.left).1 (by
    have h1 := (unit_onC Hf.left).2 h
    have h2 := hun u
    unfold InnerPoint.unitOf at h2
    rw [h2] at h1
    exact (ThreeWaiting.onC_frame (hs u) _).1 h1))
  have hD' : InDisc (fl (s u) p a') (fl (s u) p b') (fl (s u) p u) := ThreeInside.disc_all Hf u
  obtain ⟨-, hk, L⟩ := (loose5_iff (col := col) B hq low hχ ⟨ua', ub', low u ua' ub', nu'⟩ (sv a') (sv b') hD').1 hx
  have gv : globalView col (fl (s u) p) u = InnerPoint.allOthers (fl (s u) p) col u := by
    unfold globalView InnerPoint.allOthers
    congr 1
    ext k; simp [sv k]
  have hc : chart (viewAt (fl (s u) p a') (fl (s u) p b') (fl (s u) p u) (globalView col (fl (s u) p) u)) = rv (ThreeWaiting.pl m p a b) col (s u) u := by
    rw [gv]
    exact (congrArg chart (Revised.viewAt_all (fl (s u) p) a' b' u)).trans (hch u)
  have U := ThreeWaiting.pl_world hm Hd hp htw
  unfold LegalAt at L
  have hap := ThreeWaiting.apart_iff (col := col) (hs u) Hd hp hun u
  have hA : Apart3 (viewAt (fl (s u) p a') (fl (s u) p b') (fl (s u) p u) (globalView col (fl (s u) p) u)) = ThreeWaiting.Ap p a b := by
    rw [gv]
    exact (congrArg Apart3 (Revised.viewAt_all (fl (s u) p) a' b' u)).trans (propext hap)
  rw [hc, hA] at L
  rw [← chart_k, hc, ThreeWaiting.world_k U] at hk
  have two : TwoColours col := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hk
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨x, y, hxy⟩
  have hu' : u ∈ body a b := mem_body.2 ⟨ua, ub⟩
  have hin : ∃ u ∈ body a b, ¬ OnC (ThreeWaiting.pl m p a b u) := ⟨u, hu', fun h => nu ((unit_onC Hd.left).1
    ((ThreeWaiting.bend_onC hm ((unit_neg Hd.left).2 (H.low u ua ub))).1 h))⟩
  have G := fun (R : View m) (hn : R.n = n) (hk : R.k = (Finset.univ.image col).card) => ThreeWaiting.legit_good U hn hk (hs u) (i := u) hu' hin L
  exact ⟨two, (G (rv (ThreeWaiting.pl m p a b) col 1 a) (InnerPoint.viewIn_n U (Or.inl rfl) a) (ThreeWaiting.world_k U _ _)).1, L.2.2.1, fun R h1 h2 => (G R h1 h2).2⟩

/-- **Two robots with legal views at two times, both at rest between them**: the state is one of the last phase. -/
theorem fiveQuiet_last (htw : Twice col) (hp : Function.Injective p) (H : Pair (-1) p a b) (D : ∀ j ∈ fiveQuietInner a b, InDisc (p a) (p b) (p j)) (uw : u ≠ w)
    (hu : u ∈ fiveQuietInner a b) (nu : ¬ OnCirc (p a) (p b) (p u)) (L : FiveQuietLegal col p a b u) (L' : FiveQuietLegal col q a b w) (ea : q a = p a) (eb : q b = p b) (eu : q u = p u) :
    Goal3 n m col p := by
  have hm : 0 < m := Fin.pos (col u)
  have Hd : InnerPoint.Diam p a b := ⟨H.lev.symm, fiveQuiet_lt H, fun i ia ib => ⟨H.low i ia ib, D i (fiveQuiet_inner.2 ⟨ia, ib⟩)⟩⟩
  have U := ThreeWaiting.pl_world hm Hd hp htw
  have hn : (rv (ThreeWaiting.pl m p a b) col 1 a).n = n := InnerPoint.viewIn_n U (Or.inl rfl) a
  have hk := ThreeWaiting.world_k U 1 a
  obtain ⟨ua, ub⟩ := fiveQuiet_inner.1 hu
  have hu' : u ∈ body a b := mem_body.2 ⟨ua, ub⟩
  refine Or.inr ⟨L.two, ThreeInside.Phase.last (R := rv (ThreeWaiting.pl m p a b) col 1 a) (a := a) (b := b) ⟨hm, htw, L.two, L.ends, hn, hk⟩ ⟨Hd, hp, L.apart, fun j hj => ?_,
    Or.inl ⟨u, hu', fun h => nu ((unit_onC Hd.left).1 ((ThreeWaiting.bend_onC hm ((unit_neg Hd.left).2 (H.low u ua ub))).1 h))⟩⟩⟩
  by_cases ju : j = u
  · have h := L'.good _ hn hk u hu' uw
    have e : ThreeWaiting.pl m q a b u = ThreeWaiting.pl m p a b u := by unfold ThreeWaiting.pl; rw [ea, eb, eu]
    rw [ju]
    unfold ThreeWaiting.Good at h ⊢
    rwa [e] at h
  · exact L.good _ hn hk j hj ju

/-- Not all robots are on the circle, if the state is not a full semicircle. -/
theorem fiveQuiet_somebody (H : Pair (-1) p a b) (D : ∀ j ∈ fiveQuietInner a b, InDisc (p a) (p b) (p j)) (hG : ¬ Goal3 n m col p) :
    ∃ k ∈ fiveQuietInner a b, ¬ OnCirc (p a) (p b) (p k) := by
  by_contra h
  push Not at h
  have Hd : InnerPoint.Diam p a b := ⟨H.lev.symm, fiveQuiet_lt H, fun i ia ib => ⟨H.low i ia ib, D i (fiveQuiet_inner.2 ⟨ia, ib⟩)⟩⟩
  obtain ⟨ca, cb⟩ := fiveQuiet_onEnds H.lev.symm
  refine hG (Or.inl ⟨a, b, Hd, fun i => (unit_onC Hd.left).2 ?_⟩)
  by_cases ia : i = a
  · rw [ia]; exact ca
  by_cases ib : i = b
  · rw [ib]; exact cb
  exact h i (fiveQuiet_inner.2 ⟨ia, ib⟩)

/-- There is only one pair of level robots off the circle above the third robot. -/
theorem fiveQuiet_under_unique {u' w' c' : Fin n} (few : (fiveQuietInner a b).card ≤ 3) (U : FiveQuietUnder p a b u w c) (V : FiveQuietUnder p a b u' w' c') :
    c' = c ∧ ((u' = u ∧ w' = w) ∨ (u' = w ∧ w' = u)) := by
  have third := fun z hz => fiveQuiet_third (l := z) few U.hu U.hw U.hc hz U.uw U.uc U.wc
  have l1 := U.lev
  have l2 := U.low
  have l3 := V.lev
  have l4 := V.low
  have x1 := V.uw
  have x2 := V.uc
  have x3 := V.wc
  rcases third u' V.hu with h | h | h <;> rcases third w' V.hw with h' | h' | h' <;> rcases third c' V.hc with h2 | h2 | h2 <;> subst h <;> subst h' <;> subst h2 <;>
    first
    | exact absurd rfl x1
    | exact absurd rfl x2
    | exact absurd rfl x3
    | exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    | exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    | (exfalso; linarith)

/-- In a round in which the potential does not go down, the level pair is the same before and after, and it rests. -/
theorem fiveQuiet_under_step (R : FiveQuietRound p q a b) (D : ∀ j ∈ fiveQuietInner a b, InDisc (p a) (p b) (p j)) (nc : ∃ k ∈ fiveQuietInner a b, ¬ OnCirc (p a) (p b) (p k))
    (h : ¬ fiveQuietPot q a b < fiveQuietPot p a b) :
    (q = p ∨ ∃ u w c, FiveQuietUnder p a b u w c) ∧ ∀ u w c, (FiveQuietUnder p a b u w c ↔ FiveQuietUnder q a b u w c) ∧ (FiveQuietUnder p a b u w c → q u = p u ∧ q w = p w) := by
  rcases (fiveQuiet_round_in R D nc).resolve_left h with h | ⟨-, u, w, c, U, V, e1, e2⟩
  · rw [h]; exact ⟨Or.inl rfl, fun u w c => ⟨Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩⟩
  refine ⟨Or.inr ⟨u, w, c, U⟩, fun u' w' c' => ⟨⟨fun K => ?_, fun K => ?_⟩, fun K => ?_⟩⟩
  · obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := fiveQuiet_under_unique R.few U K
    · exact V
    · exact V.swap
  · obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := fiveQuiet_under_unique R.few V K
    · exact U
    · exact U.swap
  · obtain ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := fiveQuiet_under_unique R.few U K
    · exact ⟨e1, e2⟩
    · exact ⟨e2, e1⟩

/-! ## Level ends on top -/

/-- The robots `a`, `b` are the ends, level, and nobody is higher. -/
structure FiveQuietTop (p : Config n) (a b : Fin n) : Prop where
  left : Outer (-1) p a
  right : Outer 1 p b
  lt : p a 0 < p b 0
  lev : p b 1 = p a 1
  top : ∀ j, p j 1 ≤ p a 1

/-- **A robot between the ends does not stay on their level when it is active, and it does not come back** (five robots). -/
theorem fiveQuiet_leave (hχ : Chooser χ) (hp : Function.Injective p) (H : FiveQuietTop p a b) (few : (fiveQuietInner a b).card ≤ 3) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hj : j ∈ fiveQuietInner a b) : step5 χ n m col τ s p j 1 ≤ p a 1 ∧ (p j 1 < p a 1 ∨ j ∈ τ → step5 χ n m col τ s p j 1 < p a 1) := by
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  by_cases hσ : j ∈ τ
  swap
  · have e : step5 χ n m col τ s p j = p j := ite_eq_right hσ
    rw [e]; exact ⟨H.top j, fun h => h.resolve_right hσ⟩
  suffices h : step5 χ n m col τ s p j 1 < p a 1 from ⟨h.le, fun _ => h⟩
  have T := fiveGoal_turn (χ := χ) (col := col) hχ hp ⟨a, b, H.lt⟩ hs (fun h => jb (outer_unique h H.right)) (fun h => ja (outer_unique h H.left)) hσ (Or.inl rfl)
  by_cases hl : p j 1 < p a 1
  · exact fiveGoal_low T H.top hl
  have ej : p j 1 = p a 1 := le_antisymm (H.top j) (not_lt.1 hl)
  obtain ⟨a', b', K, ⟨-, h1, h2⟩ | ⟨h1, -⟩⟩ := fiveGoal_high T fun i => by rw [ej]; exact H.top i
  swap
  · rw [← ej]; exact h1.1
  exfalso
  have ej1 : ∀ e, e ≠ j → p e 1 = p a 1 → ¬ SeesOpaque p j e → ∃ l, l ≠ j ∧ l ≠ e ∧ p l 1 = p a 1 ∧ StageInside.Between p j l e := fun e _ he h => by
    obtain ⟨l, h3, h4, h5, -⟩ := StageInside.nearest hp h
    refine ⟨l, h3, h4, ?_, h5⟩
    obtain ⟨t, -, -, -, e1⟩ := h5
    rw [e1, he, ej]; ring
  have la := H.left j ja
  have lb := H.right j jb
  have xa : p a 0 < p j 0 := by
    rcases la with h | ⟨h, h'⟩
    · linarith
    · linarith
  have xb : p j 0 < p b 0 := by
    rcases lb with h | ⟨h, h'⟩
    · linarith
    · rw [H.lev] at h'; linarith
  rw [ej] at h1 h2
  have a'a : a' ≠ a := fun h => by rw [h] at h1; exact lt_irrefl _ h1
  have a'b : a' ≠ b := fun h => by rw [h, H.lev] at h1; exact lt_irrefl _ h1
  have b'a : b' ≠ a := fun h => by rw [h] at h2; exact lt_irrefl _ h2
  have b'b : b' ≠ b := fun h => by rw [h, H.lev] at h2; exact lt_irrefl _ h2
  have sa : ¬ SeesOpaque p j a := fun h => by
    have h3 := H.left a' a'a
    rcases K.left a ja.symm h with h4 | ⟨h4, -⟩ <;> rcases h3 with h3 | ⟨h3, h5⟩ <;> linarith
  have sb : ¬ SeesOpaque p j b := fun h => by
    have h3 := H.right b' b'b
    rcases K.right b jb.symm h with h4 | ⟨h4, -⟩ <;> rcases h3 with h3 | ⟨h3, h5⟩ <;> first | linarith | (rw [H.lev] at h5; linarith)
  obtain ⟨l, l1, l2, l3, t, t0, t1, l4, -⟩ := ej1 a ja.symm rfl sa
  obtain ⟨k, k1, k2, k3, r, r0, r1, k4, -⟩ := ej1 b jb.symm H.lev sb
  have x1 : p l 0 < p j 0 := by rw [l4]; nlinarith
  have x2 : p j 0 < p k 0 := by rw [k4]; nlinarith
  have hl' : l ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨l2, fun h => by rw [h] at x1; linarith⟩
  have hk' : k ∈ fiveQuietInner a b := fiveQuiet_inner.2 ⟨fun h => by rw [h] at x2; linarith, k2⟩
  rcases fiveQuiet_third few hj hl' hk' (fiveQuiet_inner.2 ⟨a'a, a'b⟩) l1.symm k1.symm (fun h => by rw [h] at x1; linarith) with h | h | h <;> rw [h] at h1 <;> linarith

end State

/-! ## Stretches of a run in which both ends rest -/

section Runs

variable {n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {χ : Choice} {a b d j : Fin n} {r r' s t u T N : ℕ}

/-- The rounds from `s` to `T` of a run before the goal, in which `a` and `b` are level ends above all others and rest; at most three robots are between them. -/
structure FiveQuietStretch (χ : Choice) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n)) (c : ℕ → Config n) (a b : Fin n) (s T : ℕ) : Prop where
  run : Run (step5 χ) col σ c
  few : (fiveQuietInner a b).card ≤ 3
  pair : ∀ r, s ≤ r → r ≤ T → Pair (-1) (c r) a b
  rest : ∀ r, s ≤ r → r < T → c (r + 1) a = c r a ∧ c (r + 1) b = c r b
  goal : ∀ r, s ≤ r → r < T → ¬ Goal3 n m col (c r)

theorem fiveQuiet_round (hχ : Chooser χ) (S : FiveQuietStretch χ col σ c a b s T) (h1 : s ≤ r) (h2 : r < T) : FiveQuietRound (c r) (c (r + 1)) a b := by
  obtain ⟨f, hf, e⟩ := S.run.step r
  refine ⟨S.pair r h1 h2.le, S.pair (r + 1) (by omega) h2, S.few, S.run.inj r, S.run.inj _, (S.rest r h1 h2).1, (S.rest r h1 h2).2, fun j hj => ?_⟩
  rw [e]
  exact fiveQuiet_kind hχ (S.run.inj r) (S.pair r h1 h2.le) S.few hf hj

theorem fiveQuiet_fixed (S : FiveQuietStretch χ col σ c a b s T) (h1 : s ≤ r) (h : r ≤ r') (h2 : r' ≤ T) : c r' a = c r a ∧ c r' b = c r b := by
  induction r', h using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ x hx ih =>
    obtain ⟨e1, e2⟩ := ih (by omega)
    obtain ⟨e3, e4⟩ := S.rest x (by omega) (by omega)
    exact ⟨e3.trans e1, e4.trans e2⟩

/-- **A robot outside the disc rests for the whole stretch.** -/
theorem fiveQuiet_out_fixed (hχ : Chooser χ) (S : FiveQuietStretch χ col σ c a b s T) (hd : d ∈ fiveQuietInner a b) (h1 : s ≤ r) (out : ¬ InDisc (c r a) (c r b) (c r d))
    (h : r ≤ r') (h2 : r' ≤ T) : c r' d = c r d ∧ ¬ InDisc (c r' a) (c r' b) (c r' d) := by
  induction r', h using Nat.le_induction with
  | base => exact ⟨rfl, out⟩
  | succ x hx ih =>
    obtain ⟨e1, o1⟩ := ih (by omega)
    obtain ⟨e3, e4⟩ := S.rest x (by omega) (by omega)
    have e := fiveQuiet_stays (fiveQuiet_round hχ S (by omega) (by omega)) hd o1
    exact ⟨e.trans e1, by rw [e, e3, e4]; exact o1⟩

/-- **Two robots outside the disc make an end move**: there is no epoch of the stretch with two. -/
theorem fiveQuiet_two_out (hχ : Chooser χ) (S : FiveQuietStretch χ col σ c a b s T) (hE : RoundEpoch σ t u) (h1 : s ≤ t) (h2 : u ≤ T) (hj : j ∈ fiveQuietInner a b)
    (hd : d ∈ fiveQuietInner a b) (jd : j ≠ d) (oj : ¬ InDisc (c t a) (c t b) (c t j)) (od : ¬ InDisc (c t a) (c t b) (c t d)) : False := by
  have line : ∀ e, (e = a ∨ e = b) → turn (c t e) (c t j) (c t d) = 0 := by
    intro e he
    obtain ⟨r, r1, r2, hr⟩ := hE.2 e
    obtain ⟨f, hf, ef⟩ := S.run.step r
    have hr1 : s ≤ r := h1.trans r1
    have hrT : r < T := by omega
    obtain ⟨ra, rb⟩ := S.rest r hr1 hrT
    rw [ef] at ra rb
    obtain ⟨ea, eb⟩ := fiveQuiet_fixed S h1 r1 hrT.le
    obtain ⟨e1, o1⟩ := fiveQuiet_out_fixed hχ S hj h1 oj r1 hrT.le
    obtain ⟨e2, o2⟩ := fiveQuiet_out_fixed hχ S hd h1 od r1 hrT.le
    have blind : ∀ z ∈ fiveQuietInner a b, ¬ InDisc (c r a) (c r b) (c r z) → ¬ SeesOpaque (c r) e z := fun z hz oz => by
      have h := fiveQuiet_end_sees (χ := χ) (col := col) (τ := σ r) (S.run.inj r) (S.pair r hr1 hrT.le) hf hz oz
      rcases he with h' | h' <;> rw [h'] at hr ⊢
      · exact h.1 hr ra
      · exact h.2 hr rb
    have h := fiveQuiet_end_line he (S.run.inj r) (S.pair r hr1 hrT.le) S.few hj hd jd blind o1 o2
    have ee : c r e = c t e := by
      rcases he with h' | h' <;> rw [h']
      · exact ea
      · exact eb
    rwa [e1, e2, ee] at h
  have htT : t ≤ T := hE.1.trans h2
  have H := S.pair t h1 htT
  have h := fiveQuiet_turn_trans ((S.run.inj t).ne jd) (line a (Or.inl rfl)) (line b (Or.inr rfl))
  have lo := fiveQuiet_low H hd
  have lt := fiveQuiet_lt H
  unfold turn at h
  rw [H.lev, sub_self, zero_mul, sub_zero] at h
  rcases mul_eq_zero.1 h with h | h <;> linarith

/-- **In every epoch of the stretch somebody moves.** -/
theorem fiveQuiet_busy (hχ : Chooser χ) (S : FiveQuietStretch χ col σ c a b s T) (hE : RoundEpoch σ t u) (h1 : s ≤ t) (h2 : u ≤ T) (hs : ∀ r, t ≤ r → r ≤ u → c r = c t) : False := by
  have htu : t < u := by obtain ⟨x, x1, x2, -⟩ := hE.2 a; omega
  have hG := S.goal t h1 (by omega)
  have H := S.pair t h1 (by omega)
  have ht : ¬ Done (step5 χ) n m col (c t) := fun hD => hG (by
    by_cases hC : Circle (c t)
    · exact Or.inl hC
    · exact Or.inr (fiveFourAfter_last hχ (S.run.inj t) S.run.twice ⟨b, a, H.ne⟩ hD hC))
  obtain ⟨i, hi⟩ := waiting_step5 hχ n m col (c t) S.run.twice (S.run.inj t) ht
  obtain ⟨r, r1, r2, hr⟩ := hE.2 i
  obtain ⟨f, hf, ef⟩ := S.run.step r
  refine hi (σ r) f hf hr ?_
  have h : c (r + 1) i = c t i := by rw [hs (r + 1) (by omega) (by omega)]
  rwa [ef, hs r r1 r2.le] at h

/-- **All robots in the disc**: the potential goes down in every epoch. -/
theorem fiveQuiet_drop_in (hχ : Chooser χ) (S : FiveQuietStretch χ col σ c a b s T) (hE : RoundEpoch σ t u) (h1 : s ≤ t) (h2 : u ≤ T)
    (D : ∀ r, t ≤ r → r ≤ u → ∀ j ∈ fiveQuietInner a b, InDisc (c r a) (c r b) (c r j)) : fiveQuietPot (c u) a b < fiveQuietPot (c t) a b := by
  by_contra hno
  have R := fun r (h : t ≤ r) (h' : r < u) => fiveQuiet_round hχ S (h1.trans h) (h'.trans_le h2)
  have nc := fun r (h : t ≤ r) (h' : r < u) => fiveQuiet_somebody (S.pair r (h1.trans h) (h'.le.trans h2)) (D r h h'.le) (S.goal r (h1.trans h) (h'.trans_le h2))
  have mn : ∀ r r', t ≤ r → r ≤ r' → r' ≤ u → fiveQuietPot (c r') a b ≤ fiveQuietPot (c r) a b := by
    intro r r' h h'
    induction r', h' using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ x hx ih =>
      intro h3
      refine le_trans ?_ (ih (by omega))
      rcases fiveQuiet_round_in (R x (by omega) (by omega)) (D x (by omega) (by omega)) (nc x (by omega) (by omega)) with h4 | h4 | h4
      · exact h4.le
      · rw [h4]
      · exact h4.1
  have st := fun r (h : t ≤ r) (h' : r < u) => fiveQuiet_under_step (R r h h') (D r h h'.le) (nc r h h') fun hlt =>
    hno (((mn (r + 1) u (by omega) (by omega) le_rfl).trans_lt hlt).trans_le (mn t r le_rfl h h'.le))
  have keep : ∀ x y z r, t ≤ r → r ≤ u → (FiveQuietUnder (c r) a b x y z ↔ FiveQuietUnder (c t) a b x y z) ∧
      (FiveQuietUnder (c t) a b x y z → c r x = c t x ∧ c r y = c t y) := by
    intro x y z r h
    induction r, h using Nat.le_induction with
    | base => exact fun _ => ⟨Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩
    | succ r hr ih =>
      intro h3
      obtain ⟨k1, k2⟩ := ih (by omega)
      obtain ⟨k3, k4⟩ := (st r hr (by omega)).2 x y z
      refine ⟨k3.symm.trans k1, fun U => ?_⟩
      obtain ⟨e1, e2⟩ := k4 (k1.2 U)
      exact ⟨e1.trans (k2 U).1, e2.trans (k2 U).2⟩
  by_cases hU : ∃ x y z, FiveQuietUnder (c t) a b x y z
  · obtain ⟨x, y, z, U⟩ := hU
    have leg : ∀ x y z, FiveQuietUnder (c t) a b x y z → ∃ r, t ≤ r ∧ r < u ∧ FiveQuietUnder (c r) a b x y z ∧ FiveQuietLegal col (c r) a b x := by
      intro x y z U
      obtain ⟨r, r1, r2, hr⟩ := hE.2 x
      have V := (keep x y z r r1 r2.le).1.2 U
      obtain ⟨f, hf, ef⟩ := S.run.step r
      have e := (((st r r1 r2).2 x y z).2 V).1
      rw [ef] at e
      have H := S.pair r (h1.trans r1) (r2.le.trans h2)
      exact ⟨r, r1, r2, V, fiveQuiet_legal hχ S.run.twice (S.run.inj r) H (D r r1 r2.le) hf hr V.hu V.nu (fiveQuiet_under_sees (S.run.inj r) H S.few V) e⟩
    obtain ⟨r, r1, r2, V, L⟩ := leg x y z U
    obtain ⟨r', r1', r2', V', L'⟩ := leg y x z U.swap
    obtain ⟨a1, b1⟩ := fiveQuiet_fixed S h1 r1 (r2.le.trans h2)
    obtain ⟨a2, b2⟩ := fiveQuiet_fixed S h1 r1' (r2'.le.trans h2)
    have x1 := ((keep x y z r r1 r2.le).2 U).1
    have x2 := ((keep x y z r' r1' r2'.le).2 U).1
    exact S.goal r (h1.trans r1) (r2.trans_le h2) (fiveQuiet_last S.run.twice (S.run.inj r) (S.pair r (h1.trans r1) (r2.le.trans h2)) (D r r1 r2.le) U.uw V.hu V.nu L L'
      (a2.trans a1.symm) (b2.trans b1.symm) (x2.trans x1.symm))
  · refine fiveQuiet_busy hχ S hE h1 h2 fun r h => ?_
    induction r, h using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ r hr ih =>
      intro h3
      rcases (st r hr (by omega)).1 with h | ⟨x, y, z, V⟩
      · exact h.trans (ih (by omega))
      · exact absurd ⟨x, y, z, (keep x y z r hr (by omega)).1.1 V⟩ hU

/-- The rounds from `t` to `u`: the robot `d` is outside the disc, and nobody else is. -/
def FiveQuietAlone (c : ℕ → Config n) (a b d : Fin n) (t u : ℕ) : Prop :=
  ∀ r, t ≤ r → r ≤ u → ¬ InDisc (c r a) (c r b) (c r d) ∧ ∀ j ∈ fiveQuietInner a b, j ≠ d → InDisc (c r a) (c r b) (c r j)

theorem fiveQuiet_alone_round (hχ : Chooser χ) (S : FiveQuietStretch χ col σ c a b s T) (h1 : s ≤ t) (h2 : u ≤ T) (hd : d ∈ fiveQuietInner a b) (D : FiveQuietAlone c a b d t u)
    (h : t ≤ r) (h' : r < u) : FiveQuietOne (c r) (c (r + 1)) a b d :=
  ⟨fiveQuiet_round hχ S (h1.trans h) (h'.trans_le h2), hd, (D r h h'.le).1, (D r h h'.le).2, (D (r + 1) (by omega) h').2⟩

theorem fiveQuiet_clear_keep (hχ : Chooser χ) (S : FiveQuietStretch χ col σ c a b s T) (h1 : s ≤ t) (h2 : u ≤ T) (hd : d ∈ fiveQuietInner a b) (D : FiveQuietAlone c a b d t u)
    (K : FiveQuietClear (c t) a b d) : ∀ r, t ≤ r → r ≤ u → FiveQuietClear (c r) a b d := by
  intro r h
  induction r, h using Nat.le_induction with
  | base => exact fun _ => K
  | succ r hr ih => exact fun h3 => (fiveQuiet_round_out (fiveQuiet_alone_round hχ S h1 h2 hd D hr (by omega)) (ih (by omega))).1

/-- **One robot outside**: after one epoch `FiveQuietClear` holds. -/
theorem fiveQuiet_clear_epoch (hχ : Chooser χ) (S : FiveQuietStretch χ col σ c a b s T) (hE : RoundEpoch σ t u) (h1 : s ≤ t) (h2 : u ≤ T) (hd : d ∈ fiveQuietInner a b)
    (D : FiveQuietAlone c a b d t u) : FiveQuietClear (c u) a b d := by
  obtain ⟨r, r1, r2, hr⟩ := hE.2 a
  obtain ⟨f, hf, ef⟩ := S.run.step r
  have hr1 := h1.trans r1
  have ra := (S.rest r hr1 (r2.trans_le h2)).1
  rw [ef] at ra
  have H := S.pair r hr1 (r2.le.trans h2)
  have K := fiveQuiet_clear (S.run.inj r) H S.few hd (Or.inl rfl) ((fiveQuiet_end_sees (S.run.inj r) H hf hd (D r r1 r2.le).1).1 hr ra)
  exact fiveQuiet_clear_keep hχ S hr1 h2 hd (fun x hx => D x (r1.trans hx)) K u r2.le le_rfl

/-- **One robot outside**: the potential goes down in every later epoch. -/
theorem fiveQuiet_drop_out (hχ : Chooser χ) (S : FiveQuietStretch χ col σ c a b s T) (hE : RoundEpoch σ t u) (h1 : s ≤ t) (h2 : u ≤ T) (hd : d ∈ fiveQuietInner a b)
    (D : FiveQuietAlone c a b d t u) (K : FiveQuietClear (c t) a b d) : fiveQuietOut (c u) a b d < fiveQuietOut (c t) a b d := by
  by_contra hno
  have st := fun r (h : t ≤ r) (h' : r < u) => (fiveQuiet_round_out (fiveQuiet_alone_round hχ S h1 h2 hd D h h') (fiveQuiet_clear_keep hχ S h1 h2 hd D K r h h'.le)).2
  have mn : ∀ r r', t ≤ r → r ≤ r' → r' ≤ u → fiveQuietOut (c r') a b d ≤ fiveQuietOut (c r) a b d := by
    intro r r' h h'
    induction r', h' using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ x hx ih =>
      intro h3
      refine le_trans ?_ (ih (by omega))
      rcases st x (by omega) (by omega) with h4 | h4
      · rw [h4]
      · exact h4.le
  refine fiveQuiet_busy hχ S hE h1 h2 fun r h => ?_
  induction r, h using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ r hr ih =>
    intro h3
    rcases st r hr (by omega) with h | h
    · exact h.trans (ih (by omega))
    · exact absurd (((mn (r + 1) u (by omega) (by omega) le_rfl).trans_lt h).trans_le (mn t r le_rfl hr (by omega))) hno

/-- **At most 453 epochs in which two level ends above all others rest**, before the goal, with at most three robots between them. -/
theorem fiveQuiet_stretch_le (hχ : Chooser χ) (S : FiveQuietStretch χ col σ c a b s T) {t : ℕ → ℕ} (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) (h0 : s ≤ t 0) (hT : t N ≤ T) :
    N ≤ 453 := by
  by_contra hN
  have E : Epochs σ N t fun i => t (i + 1) := fun i hi => ⟨hE i hi, le_rfl⟩
  have mn : ∀ {i j}, i ≤ j → j ≤ N → t i ≤ t j := fun h h' => E.mono h h'
  have lo : ∀ {i}, i ≤ N → s ≤ t i := fun h => h0.trans (mn (Nat.zero_le _) h)
  have hi : ∀ {i}, i ≤ N → t i ≤ T := fun h => (mn h le_rfl).trans hT
  have ex : ∃ d ∈ fiveQuietInner a b, ¬ InDisc (c (t 292) a) (c (t 292) b) (c (t 292) d) := by
    by_contra h
    push Not at h
    have D : ∀ r, s ≤ r → r ≤ t 292 → ∀ j ∈ fiveQuietInner a b, InDisc (c r a) (c r b) (c r j) := fun r r1 r2 j hj => by
      by_contra o
      exact (fiveQuiet_out_fixed hχ S hj r1 o r2 (hi (by omega))).2 (h j hj)
    have key : ∀ k, k ≤ 292 → fiveQuietPot (c (t k)) a b + k ≤ 291 := by
      intro k
      induction k with
      | zero => exact fun _ => fiveQuiet_pot_bound S.few
      | succ k ih =>
        intro hk
        have h3 := ih (by omega)
        have h4 := fiveQuiet_drop_in hχ S (hE k (by omega)) (lo (by omega)) (hi (by omega)) fun r r1 r2 => D r ((lo (by omega)).trans r1) (r2.trans (mn hk (by omega)))
        omega
    have := key 292 le_rfl
    omega
  obtain ⟨d, hd, od⟩ := ex
  have D : FiveQuietAlone c a b d (t 292) (t 453) := fun r r1 r2 => by
    have hs : s ≤ r := (lo (by omega)).trans r1
    refine ⟨(fiveQuiet_out_fixed hχ S hd (lo (by omega)) od r1 (r2.trans (hi (by omega)))).2, fun j hj jd => ?_⟩
    by_contra oj
    exact fiveQuiet_two_out hχ S (hE 453 (by omega)) (lo (by omega)) (hi (by omega)) hj hd jd (fiveQuiet_out_fixed hχ S hj hs oj r2 (hi (by omega))).2
      (fiveQuiet_out_fixed hχ S hd (lo (by omega)) od (mn (by omega) (by omega)) (hi (by omega))).2
  have sub : ∀ {i j}, 292 ≤ i → i ≤ N → j ≤ 453 → FiveQuietAlone c a b d (t i) (t j) := fun h hij h' r r1 r2 =>
    D r ((mn h hij).trans r1) (r2.trans (mn h' (by omega)))
  have K := fiveQuiet_clear_epoch hχ S (hE 292 (by omega)) (lo (by omega)) (hi (by omega)) hd (sub le_rfl (by omega) (by omega))
  have KK : ∀ k, k ≤ 160 → FiveQuietClear (c (t (293 + k))) a b d := fun k hk =>
    fiveQuiet_clear_keep hχ S (lo (by omega)) (hi (by omega)) hd (sub (i := 293) (j := 453) (by omega) (by omega) le_rfl) K _ (mn (by omega) (by omega)) (mn (by omega) (by omega))
  have key : ∀ k, k ≤ 160 → fiveQuietOut (c (t (293 + k))) a b d + k ≤ 159 := by
    intro k
    induction k with
    | zero => exact fun _ => fiveQuiet_out_bound S.few
    | succ k ih =>
      intro hk
      have h3 := ih (by omega)
      have h4 := fiveQuiet_drop_out hχ S (hE (293 + k) (by omega)) (lo (by omega)) (hi (by omega)) hd (sub (by omega) (by omega) (by omega)) (KK k (by omega))
      have e : 293 + (k + 1) = 293 + k + 1 := by omega
      rw [e]; omega
  have := key 160 le_rfl
  omega

theorem fiveQuiet_find {t : ℕ → ℕ} : ∀ {N : ℕ}, t 0 ≤ r → r < t N → ∃ i, i < N ∧ t i ≤ r ∧ r < t (i + 1)
  | 0, h, h' => absurd h' (not_lt.2 h)
  | N + 1, h, h' => by
    by_cases h3 : r < t N
    · obtain ⟨i, h4, h5⟩ := fiveQuiet_find h h3
      exact ⟨i, by omega, h5⟩
    · exact ⟨N, by omega, not_lt.1 h3, h'⟩

/-- **(3) At most 455 consecutive epochs are quiet** (five robots), from every state whose robots are not in one column, before the goal of Lemma 3, for every choice and every schedule. -/
theorem fiveQuiet_run (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) {t : ℕ → ℕ} (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) (hb : Broad (c (t 0)))
    (hG : ∀ r, t 0 ≤ r → r < t N → ¬ Goal3 n m col (c r)) (hQ : ∀ i, i < N → ¬ Moving c (t i) (t (i + 1))) : N ≤ 455 := by
  by_contra hN
  have E : Epochs σ N t fun i => t (i + 1) := fun i hi => ⟨hE i hi, le_rfl⟩
  have mn : ∀ {i j}, i ≤ j → j ≤ N → t i ≤ t j := fun h h' => E.mono h h'
  have t01 : t 0 ≤ t 1 := mn (by omega) (by omega)
  have t12 : t 1 ≤ t 2 := mn (by omega) (by omega)
  have hbr := run_broad hχ hr hb
  have hno : ∀ r, t 0 ≤ r → r < t N → ∀ o e, (o = 1 ∨ o = -1) → Outer o (c r) e → c (r + 1) e = c r e := fun r h h' o e ho he => by
    by_contra h2
    obtain ⟨i, i1, i2, i3⟩ := fiveQuiet_find h h'
    refine hQ i i1 ⟨r, i2, i3, e, ?_, h2⟩
    rcases ho with rfl | rfl
    · exact Or.inr fun j hj => (he j hj).imp (fun h => by linarith) id
    · exact Or.inl fun j hj => (he j hj).imp (fun h => by linarith) id
  have hd : ∀ r, t 0 ≤ r → r < t N → ¬ Departure (c r) (c (r + 1)) := by
    rintro r h h' ⟨o, e, ho, he, h2⟩
    rw [hno r h h' o e ho he] at h2; exact lt_irrefl _ h2
  obtain ⟨⟨a', b', E1, E2⟩, a, b, A, B, -, -, top⟩ := quiet_top hχ hr (hE 0 (by omega)) hb (hQ 0 (by omega))
  have E3 : ∀ x, x ≠ a' → c (t 1) a' 0 < c (t 1) x 0 := fun x hx => by
    by_cases h : x = b'
    · rw [h]; exact E1.1
    · exact (E1.2 x hx h).1
  have E4 : ∀ x, x ≠ b' → c (t 1) x 0 < c (t 1) b' 0 := fun x hx => by
    by_cases h : x = a'
    · rw [h]; exact E1.1
    · exact (E1.2 x h hx).2
  have ea : a = a' := by
    by_contra h
    have h1 := E3 a h
    rcases A a' (Ne.symm h) with h2 | ⟨h2, -⟩ <;> linarith
  have eb : b = b' := by
    by_contra h
    have h1 := E4 b h
    rcases B b' (Ne.symm h) with h2 | ⟨h2, -⟩ <;> linarith
  rw [← ea, ← eb] at E1 E2
  have hab : a ≠ b := fun h => by have := E1.1; rw [h] at this; exact lt_irrefl _ this
  have few := fiveQuiet_card hn hab
  have hT : ∀ r, t 1 ≤ r → r ≤ t N → FiveQuietTop (c r) a b := by
    intro r h
    induction r, h using Nat.le_induction with
    | base => exact fun _ => ⟨A, B, E1.1, E2.symm, top⟩
    | succ r h ih =>
      intro h'
      have K := ih (by omega)
      have r0 : t 0 ≤ r := by omega
      have e1 := hno r r0 (by omega) _ a (Or.inr rfl) K.left
      have e2 := hno r r0 (by omega) _ b (Or.inl rfl) K.right
      have hR := run_rounds hχ hr r
      refine ⟨hR.outer (hbr r r0) (hd r r0 (by omega)) (Or.inr rfl) K.left, hR.outer (hbr r r0) (hd r r0 (by omega)) (Or.inl rfl) K.right, by rw [e1, e2]; exact K.lt,
        by rw [e1, e2]; exact K.lev, fun j => ?_⟩
      rw [e1]
      by_cases ja : j = a
      · rw [ja, e1]
      by_cases jb : j = b
      · rw [jb, e2, K.lev]
      obtain ⟨f, hf, ef⟩ := hr.step r
      rw [ef]
      exact (fiveQuiet_leave hχ (hr.inj r) K few hf (fiveQuiet_inner.2 ⟨ja, jb⟩)).1
  have low : ∀ j, j ≠ a → j ≠ b → ∀ r, t 2 ≤ r → r ≤ t N → c r j 1 < c r a 1 := by
    intro j ja jb
    obtain ⟨x, x1, x2, hx⟩ := (hE 1 (by omega)).2 j
    have x2 : x < t 2 := x2
    have t2N : t 2 ≤ t N := mn (by omega) le_rfl
    have step : ∀ r, t 1 ≤ r → r < t N → (c r j 1 < c r a 1 ∨ j ∈ σ r) → c (r + 1) j 1 < c (r + 1) a 1 := fun r h h' hh => by
      have K := hT r h h'.le
      obtain ⟨f, hf, ef⟩ := hr.step r
      rw [hno r (by omega) h' _ a (Or.inr rfl) K.left, ef]
      exact (fiveQuiet_leave hχ (hr.inj r) K few hf (fiveQuiet_inner.2 ⟨ja, jb⟩)).2 hh
    have all : ∀ r, x + 1 ≤ r → r ≤ t N → c r j 1 < c r a 1 := by
      intro r h
      induction r, h using Nat.le_induction with
      | base => exact fun h => step x x1 (by omega) (Or.inr hx)
      | succ r h ih => exact fun h' => step r (by omega) (by omega) (Or.inl (ih (by omega)))
    exact fun r h h' => all r (by omega) h'
  have S : FiveQuietStretch χ col σ c a b (t 2) (t N) := by
    refine ⟨hr, few, fun r h h' => ?_, fun r h h' => ?_, fun r h h' => hG r (by omega) h'⟩
    · have K := hT r (by omega) h'
      exact ⟨Or.inr rfl, K.left, by rw [neg_neg]; exact K.right, by linarith [K.lt], K.lev, fun j ja jb => low j ja jb r h h'⟩
    · have K := hT r (by omega) h'.le
      exact ⟨hno r (by omega) h' _ a (Or.inr rfl) K.left, hno r (by omega) h' _ b (Or.inl rfl) K.right⟩
  have := fiveQuiet_stretch_le (N := N - 2) (t := fun i => t (i + 2)) hχ S (fun i hi => by
    have h := hE (i + 2) (by omega)
    have e : i + 1 + 2 = i + 2 + 1 := by omega
    show RoundEpoch σ (t (i + 2)) (t (i + 1 + 2))
    rw [e]; exact h) le_rfl (by show t (N - 2 + 2) ≤ t N; rw [show N - 2 + 2 = N by omega])
  omega

end Runs

/-! ## What is left of `Goal3` for five robots -/

section Goal

variable {χ : Choice} {k w d : ℕ}

/-- `FiveWidenings.FewEpochs` for five robots and one choice, with a plain constant: from level ends to the goal of Lemma 3, at most `d` of any disjoint epochs are of the kind `K`. -/
def FiveQuietEpochs (χ : Choice) (d : ℕ) (K : (ℕ → Config 5) → ℕ → ℕ → Prop) : Prop :=
  ∀ (m : ℕ) (col : Fin 5 → Fin m) (σ : RoundSchedule (Fin 5)) (c : ℕ → Config 5), Run (step5 χ) col σ c → ∀ (N : ℕ) (t u : ℕ → ℕ), Epochs σ N t u → Level (c (t 0)) →
    (∀ r, t 0 ≤ r → r < t N → ¬ Goal3 5 m col (c r)) → ((Finset.range N).filter fun i => K c (t i) (u i)).card ≤ d

/-- **(1) `Quiet5` for five robots**: at most `d` epochs, all together, are quiet. -/
def FiveQuietFew (χ : Choice) (d : ℕ) : Prop := FiveQuietEpochs χ d fun c t u => ¬ Moving c t u

/-- `Wides5` for five robots.  NOT PROVED here. -/
def FiveQuietWides (χ : Choice) (w : ℕ) : Prop := FiveQuietEpochs χ w fun c t u => ∃ r, t ≤ r ∧ r < u ∧ WideRound (c r) (c (r + 1))

/-- `Leaves5` for five robots.  NOT PROVED here. -/
def FiveQuietLeaves (χ : Choice) (k : ℕ) : Prop :=
  ∀ (m : ℕ) (col : Fin 5 → Fin m) (σ : RoundSchedule (Fin 5)) (c : ℕ → Config 5), Run (step5 χ) col σ c → ∀ t T, Level (c t) →
    (∀ r, t ≤ r → r < T → ¬ Goal3 5 m col (c r)) → leaveCost σ c t T ≤ k

theorem fiveQuiet_few_of (hχ : Chooser χ) (h : Quiet5 d) : FiveQuietFew χ (d * 5) := fun m col σ c hr N t u hE hL hG => by
  have h := h χ hχ 5 m col σ c hr N t u hE hL hG
  convert h

theorem fiveQuiet_wides_of (hχ : Chooser χ) (h : Wides5 w) : FiveQuietWides χ (w * 5) := fun m col σ c hr N t u hE hL hG => by
  have h := h χ hχ 5 m col σ c hr N t u hE hL hG
  convert h

theorem fiveQuiet_leaves_of (hχ : Chooser χ) (h : Leaves5 k) : FiveQuietLeaves χ (k * 5) := fun m col σ c hr t T hL hG => h χ hχ 5 m col σ c hr t T hL hG

/-- The epochs in which an end moves. -/
theorem fiveQuiet_moving (hχ : Chooser χ) (h1 : FiveQuietLeaves χ k) (h2 : FiveQuietWides χ w) : FiveQuietEpochs χ (k + w + 10) fun c t u => Moving c t u := by
  intro m col σ c hr N t u hE hL hG
  have h3 := moving_le hr.inj (run_rounds hχ hr) (run_sharp hχ hr) hE fun r h _ => run_broad hχ hr (broad_of_level hL) r h
  have h4 := h1 m col σ c hr (t 0) (t N) hL hG
  have h5 : ((Finset.range N).filter fun i => ∃ r, t i ≤ r ∧ r < u i ∧ WideRound (c r) (c (r + 1))).card ≤ w := by
    have h := h2 m col σ c hr N t u hE hL hG
    convert h
  show ((Finset.range N).filter fun i => Moving c (t i) (u i)).card ≤ _
  omega

/-- **All epochs from level ends to the goal**, quiet or not: every 456 consecutive ones contain a move of an end. -/
theorem fiveQuiet_total (hχ : Chooser χ) (h1 : FiveQuietLeaves χ k) (h2 : FiveQuietWides χ w) {m : ℕ} {col : Fin 5 → Fin m} {σ : RoundSchedule (Fin 5)} {c : ℕ → Config 5}
    (hr : Run (step5 χ) col σ c) {N : ℕ} {t u : ℕ → ℕ} (hE : Epochs σ N t u) (hL : Level (c (t 0))) (hG : ∀ r, t 0 ≤ r → r < t N → ¬ Goal3 5 m col (c r)) :
    N < (k + w + 11) * 456 := by
  by_contra hN
  have E : Epochs σ N t fun i => t (i + 1) := fun i hi => by
    obtain ⟨h, h'⟩ := hE i hi
    exact ⟨⟨h.1.trans h', fun x => by obtain ⟨r, r1, r2, r3⟩ := h.2 x; exact ⟨r, r1, r2.trans_le h', r3⟩⟩, le_rfl⟩
  have hM := fiveQuiet_moving hχ h1 h2 m col σ c hr N t _ E hL hG
  have block : ∀ x, x < k + w + 11 → ∃ i, 456 * x ≤ i ∧ i < 456 * x + 456 ∧ Moving c (t i) (t (i + 1)) := by
    intro x hx
    by_contra hno
    push Not at hno
    have hle : 456 * x + 456 ≤ N := by omega
    have := fiveQuiet_run (N := 456) (t := fun i => t (456 * x + i)) hχ hr rfl (fun i hi => (E (456 * x + i) (by omega)).1)
      (run_broad hχ hr (broad_of_level hL) _ (E.mono (Nat.zero_le _) (by omega)))
      (fun r r1 r2 => hG r ((E.mono (Nat.zero_le _) (by omega)).trans r1) (r2.trans_le (E.mono hle le_rfl))) fun i hi => hno (456 * x + i) (by omega) (by omega)
    omega
  choose! f hf using block
  have h3 : (Finset.range (k + w + 11)).card ≤ ((Finset.range N).filter fun i => Moving c (t i) (t (i + 1))).card := by
    refine Finset.card_le_card_of_injOn f (fun x hx => ?_) fun x hx y hy hxy => ?_
    · have hx := Finset.mem_range.1 (Finset.mem_coe.1 hx)
      obtain ⟨h4, h5, h6⟩ := hf x hx
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h6⟩)
    · have h4 := hf x (Finset.mem_range.1 (Finset.mem_coe.1 hx))
      have h5 := hf y (Finset.mem_range.1 (Finset.mem_coe.1 hy))
      rw [hxy] at h4
      omega
  rw [Finset.card_range] at h3
  have h4 : ((Finset.range N).filter fun i => Moving c (t i) (t (i + 1))).card ≤ k + w + 10 := hM
  omega

/-- **`Quiet5` for five robots, with an explicit constant, from the two other statements.** -/
theorem fiveQuiet_few (hχ : Chooser χ) (h1 : FiveQuietLeaves χ k) (h2 : FiveQuietWides χ w) : FiveQuietFew χ ((k + w + 11) * 456) := fun m col σ c hr N t u hE hL hG => by
  have h3 := fiveQuiet_total hχ h1 h2 hr hE hL hG
  have h4 := Finset.card_filter_le (Finset.range N) fun i => ¬ Moving c (t i) (u i)
  rw [Finset.card_range] at h4
  have h5 := h4.trans h3.le
  convert h5

/-- If from level ends to the goal there are less than `K` epochs, `Goal3` comes within `21 + K` epochs from every start. -/
theorem fiveQuiet_goal_of (hχ : Chooser χ) {K : ℕ} (h : ∀ (m : ℕ) (col : Fin 5 → Fin m) (σ : RoundSchedule (Fin 5)) (c : ℕ → Config 5), Run (step5 χ) col σ c →
    ∀ (N : ℕ) (t : ℕ → ℕ), Epochs σ N t (fun i => t (i + 1)) → Level (c (t 0)) → (∀ r, t 0 ≤ r → r < t N → ¬ Goal3 5 m col (c r)) → N < K) :
    FiveCircleFlagGoal χ 5 (21 + K) := by
  intro m col σ c hr t T _ hT
  obtain ⟨v, hT1, hT2⟩ := epochsBetween_split hT
  obtain ⟨t', t1, t2, hL⟩ := fiveGoal_level_leads hχ m col σ c hr t v trivial hT1
  obtain ⟨u, u0, hN, hE⟩ := epochs_of_between (epochsBetween_start t2 hT2)
  by_contra hno
  push Not at hno
  exact lt_irrefl _ (h m col σ c hr K u hE (by rw [u0]; exact hL) fun r h h' => hno r (t1.trans (u0 ▸ h)) (by omega))

/-- **(1) `FiveQuietFew` is enough in the place of `Quiet5`**, with the two other statements for five robots. -/
theorem fiveQuiet_enough_five (hχ : Chooser χ) (h1 : FiveQuietLeaves χ k) (h2 : FiveQuietWides χ w) (h3 : FiveQuietFew χ d) : FiveCircleFlagGoal χ 5 (21 + (k + w + d + 11)) :=
  fiveQuiet_goal_of hχ fun m col σ c hr N t hE hL hG => by
    have h4 : ((Finset.range N).filter fun i => Moving c (t i) (t (i + 1))).card ≤ k + w + 10 := fiveQuiet_moving hχ h1 h2 m col σ c hr N t _ hE hL hG
    have h5 : ((Finset.range N).filter fun i => ¬ Moving c (t i) (t (i + 1))).card ≤ d := by
      have h := h3 m col σ c hr N t _ hE hL hG
      convert h
    have h7 := Finset.card_filter_add_card_filter_not (s := Finset.range N) fun i => Moving c (t i) (t (i + 1))
    rw [Finset.card_range] at h7
    omega

/-- **(1) `fiveGoal_goal` with `FiveQuietFew` in the place of `Quiet5`**: the other hypotheses are the same. -/
theorem fiveQuiet_enough (hχ : Chooser χ) (h1 : Leaves5 k) (h2 : Wides5 w) (h3 : FiveQuietFew χ d) : FiveCircleFlagGoal χ 5 (21 + (k * 5 + w * 5 + d + 11)) :=
  fiveQuiet_enough_five hχ (fiveQuiet_leaves_of hχ h1) (fiveQuiet_wides_of hχ h2) h3

/-- **(3) `Goal3` for five robots without any hypothesis on quiet epochs**: only the ends that go inside and the ends that go further out are left. -/
theorem fiveQuiet_goal (hχ : Chooser χ) (h1 : FiveQuietLeaves χ k) (h2 : FiveQuietWides χ w) : FiveCircleFlagGoal χ 5 (21 + (k + w + 11) * 456) :=
  fiveQuiet_goal_of hχ fun _ _ _ _ hr _ _ hE hL hG => fiveQuiet_total hχ h1 h2 hr hE hL hG


end Goal

end

end MobilityMatters.Survey.Separation.Opaque.FiveQuiet
