module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalSecond

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots, a robot goes into the disc and out again

Hub task #7572 (continues #7560), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23;
the stages pp. 17-23).
**PARTIAL: no item of the task is proved.  Items (1), (2) and (3) are OPEN.**  There is no bound on how often a robot goes into the disc and out again, and no endless run.  Proved are the ways out of the disc
and what a move outside does to the columns.  `FiveCircleFlagGoal χ 6 K` stays OPEN for every `K`.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`, a hypothesis.  "Round" means: distinct positions, `Pair o p e f` (`e`, `f` are the ends, level, all others strictly lower and between their columns; `o = ±1`
says on which side `e` is), and every robot has its view as it is or turned over (`s i = ±1`).  "Base" is `SixGoalInsideBase`: `Pair`, exactly four robots between the ends, `z` one of them and outside the disc.
"Loose" (`SixGoalReturnsLoose`): between the ends and strictly inside their disc.  "Apart" (`SixGoalReturnsApart`): the robots between the ends are in different columns.  "Calm" (`SixGoalReturnsCalm`): somebody
is loose and every robot between the ends sees an end.

| source | Lean name | status |
|---|---|---|
| **(1) a bound on the returns of a robot, or an endless run** | no name | OPEN |
| (2) how often an end goes further out | no name | OPEN, not attempted |
| (3) a bound on the rounds with a `Departure`, then `Goal3` | no name | OPEN, not attempted |
| **the ways out of the disc**: loose, with a reason to sink; or two others are loose | `sixGoalReturns_exit` | PROVED, hypotheses: `Chooser χ`, Round, `j` in the disc before and not after |
| a robot that sees an end leaves only by sinking | `sixGoalReturns_exitSees` | PROVED, hypotheses: those of `sixGoalReturns_exit`, `j` sees an end |
| nobody leaves if nobody is loose | `sixGoalReturns_noExit` | PROVED, hypotheses: `Chooser χ`, Round, `j` in the disc, nobody loose |
| a robot that sees neither end has two loose hiders | `sixGoalReturns_blind` | PROVED, hypotheses: distinct positions, `Pair`, `j` in the disc |
| no long move of a robot that sees an end while somebody is loose | `sixGoalReturns_quiet` | PROVED, hypotheses: `Chooser χ`, Round, `j` sees an end, somebody loose |
| **after a move outside all columns are different** | `sixGoalReturns_apart` | PROVED, hypotheses: `Chooser χ`, Round, Base, `z` moves |
| in that round all others see `z` and an end, all steps are short, the order of the columns stays | `sixGoalReturns_seers`, `_allShort`, `_order` | PROVED, hypotheses: `SixGoalSecondShape`; for the last two also `Chooser χ`, Round |
| Apart stays | `sixGoalReturns_apartNext`, `_apartRun` | PROVED, hypotheses: `Chooser χ`; one Round, or a `Run` with `Pair` in each of its rounds; Apart at the start, every round Calm |
| in Apart the only reason to sink is one robot on each side on the own level | `sixGoalReturns_reason` | PROVED, hypotheses: `Pair`, Apart, `FiveQuietReason` |
| **the first way out after a move outside** | `sixGoalReturns_afterMove` | PROVED, hypotheses: `Chooser χ`, `Run`, Base and a move of `z` in the round `t`; `Pair` and Calm in the rounds after `t` up to `T`; the ends rest in the round `T`; `j` in the disc before it and not after.  **That the rounds are Calm is not derived** |
| the robot of the last column on a side never leaves | `sixGoalReturns_extreme` | PROVED, hypotheses: `Chooser χ`, Round, `j` in the disc, all others between the ends strictly on one side of its column |
| two robots come to one level only if both move in one round | `sixGoalReturns_together` | PROVED, hypotheses: `Chooser χ`, Round, somebody loose, both see an end and one sees the other, not level before |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## What is open, and a plan (by hand, NOT proved)

No search by program was made; the task asked for one.  Nothing in this file rests on a search.
* In calm rounds nobody comes in, so each robot leaves at most once.  Left are the rounds with a robot that sees neither end, and the long moves.
* As long as no long move is made the order of the columns stays.  The two robots `k`, `g` of the outer columns never leave (`sixGoalReturns_extreme`), and `z` comes in only while `k` and `g` are level
  (`SixGoalSecondShape.lev`).  A level triple needs `k` or `g`; so before each sink out of the disc `z` and an outer robot must have moved in one round (`sixGoalReturns_together`).  While `z` then rests outside,
  its two hiders rest too up to its next move (`sixGoalSecond_back`, there with a second robot outside).  So `g` alone must come back to the level of `k`, which a short move in sight of `k` does not do.
* A long move needs a round with nobody loose, so with `z` still outside, and then only a robot that does not see `z` makes it.  The grids for five and for six robots in sight share no place; so after a
  move of `z` into the disc nobody should be on a grid place of the full view.
-/

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalReturns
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
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind
open MobilityMatters.Survey.Separation.Opaque.FiveQuiet
open MobilityMatters.Survey.Separation.Opaque.SixGoalCircle
open MobilityMatters.Survey.Separation.Opaque.SixGoalUnseen
open MobilityMatters.Survey.Separation.Opaque.SixGoalInside
open MobilityMatters.Survey.Separation.Opaque.SixGoalSecond
noncomputable section
open Classical

/-! ## Robots strictly inside -/

section Loose

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b c e f g h i j k l r u v w x z : Fin n} {y : P}

/-- `j` is between the ends and strictly inside their disc. -/
def SixGoalReturnsLoose (p : Config n) (e f j : Fin n) : Prop := (j ≠ e ∧ j ≠ f) ∧ InDisc (p e) (p f) (p j) ∧ ¬ OnCirc (p e) (p f) (p j)

/-- Who is between two robots of the disc is strictly inside. -/
theorem sixGoalReturns_between (hp : Function.Injective p) (H : Pair o p e f) (hi : InDisc (p e) (p f) (p i)) (hj : InDisc (p e) (p f) (p j)) (ij : i ≠ j) (B : StageInside.Between p i l j) :
    SixGoalReturnsLoose p e f l := by
  obtain ⟨d, d'⟩ := SixGoalUnseenState.inside hp hi hj ij B
  obtain ⟨ce, cf⟩ := circ_ends H.lev.symm
  exact ⟨⟨fun h => d' (h ▸ ce), fun h => d' (h ▸ cf)⟩, d, d'⟩

/-- **If somebody is strictly inside, every other robot of the disc sees somebody strictly inside.** -/
theorem sixGoalReturns_seesLoose (hp : Function.Injective p) (H : Pair o p e f) (D : InDisc (p e) (p f) (p j)) (hv : SixGoalReturnsLoose p e f v) (vj : v ≠ j) :
    ∃ w, SixGoalReturnsLoose p e f w ∧ w ≠ j ∧ SeesOpaque p j w := by
  by_cases sv : SeesOpaque p j v
  · exact ⟨v, hv, vj, sv⟩
  obtain ⟨l, l1, -, B, sl⟩ := StageInside.nearest hp sv
  exact ⟨l, sixGoalReturns_between hp H D hv.2.1 vj.symm B, l1, sl⟩

/-- **No long move while somebody is strictly inside**: a robot between the ends that sees an end rests, or sees both ends and makes a step of the kind `FiveQuietMove`, for every choice. -/
theorem sixGoalReturns_quiet (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f) (so : SeesOpaque p j e ∨ SeesOpaque p j f)
    (hv : SixGoalReturnsLoose p e f v) :
    step5 χ n m col τ s p j = p j ∨ (SeesOpaque p j e ∧ SeesOpaque p j f ∧ FiveQuietMove p e f j (step5 χ n m col τ s p j)) := by
  by_cases hm : step5 χ n m col τ s p j = p j
  · exact Or.inl hm
  rcases sixGoalUnseen_kind hχ hp H hs je jf so hm with h | ⟨h1, h2, -⟩
  · exact Or.inr h
  exfalso
  by_cases vj : v = j
  · exact hv.2.2 (vj ▸ h1)
  obtain ⟨w, hw, wj, sw⟩ := sixGoalReturns_seesLoose hp H (le_of_eq h1) hv vj
  exact hw.2.2 (h2 w hw.1.1 hw.1.2 wj sw)

/-- **A robot that sees an end leaves the disc only by sinking**, for every choice: it sees both ends, it was strictly inside, it goes down, and it has one of the two reasons to sink. -/
theorem sixGoalReturns_exitSees (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f) (so : SeesOpaque p j e ∨ SeesOpaque p j f)
    (D : InDisc (p e) (p f) (p j)) (out : ¬ InDisc (p e) (p f) (step5 χ n m col τ s p j)) :
    (SeesOpaque p j e ∧ SeesOpaque p j f) ∧ SixGoalReturnsLoose p e f j ∧ step5 χ n m col τ s p j 1 < p j 1 ∧ FiveQuietReason p j := by
  have hm : step5 χ n m col τ s p j ≠ p j := fun h => out (by rw [h]; exact D)
  rcases sixGoalUnseen_kind hχ hp H hs je jf so hm with ⟨h1, h2, M⟩ | ⟨-, -, h, -⟩
  · rcases M.kind with ⟨k1, k2, k3 | k3⟩ | ⟨-, k2, -⟩
    · exact absurd (le_of_eq k3) out
    · exact ⟨⟨h1, h2⟩, ⟨⟨je, jf⟩, D, k1⟩, k2, k3.1⟩
    · exact absurd k2 out
  · exact absurd h out

/-- **A robot of the disc that sees neither end has two hiders strictly inside.** -/
theorem sixGoalReturns_blind (hp : Function.Injective p) (H : Pair o p e f) (je : j ≠ e) (jf : j ≠ f) (na : ¬ SeesOpaque p j e) (nb : ¬ SeesOpaque p j f) (D : InDisc (p e) (p f) (p j)) :
    ∃ a b, SixGoalReturnsLoose p e f a ∧ SixGoalReturnsLoose p e f b ∧ a ≠ j ∧ b ≠ j ∧ a ≠ b ∧ SeesOpaque p j a ∧ SeesOpaque p j b ∧ StageInside.Between p j a e ∧ StageInside.Between p j b f := by
  obtain ⟨ce, cf⟩ := circ_ends H.lev.symm
  obtain ⟨a, a1, -, B, sa⟩ := StageInside.nearest hp na
  obtain ⟨b, b1, -, B', sb⟩ := StageInside.nearest hp nb
  obtain ⟨x1, x2⟩ := H.strict je jf
  have c1 := (sixGoalCircle_betweenCol B x2).1
  have c2 := (sixGoalCircle_betweenCol (o := -o) B' (by linarith)).1
  exact ⟨a, b, sixGoalReturns_between hp H D (le_of_eq ce) je B, sixGoalReturns_between hp H D (le_of_eq cf) jf B', a1, b1, fun h => by rw [h] at c1; linarith, sa, sb, B, B'⟩

/-- **The ways out of the disc**, for every choice: a robot of the disc that is outside after the round was strictly inside and had a reason to sink; or two others were strictly inside.  The statement does not say
which ends the robot saw: in the proof the first case is a robot that sees an end (`sixGoalReturns_exitSees`), the second one that sees neither (`sixGoalReturns_blind`). -/
theorem sixGoalReturns_exit (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f)
    (D : InDisc (p e) (p f) (p j)) (out : ¬ InDisc (p e) (p f) (step5 χ n m col τ s p j)) :
    (SixGoalReturnsLoose p e f j ∧ FiveQuietReason p j) ∨ ∃ a b, SixGoalReturnsLoose p e f a ∧ SixGoalReturnsLoose p e f b ∧ a ≠ j ∧ b ≠ j ∧ a ≠ b := by
  by_cases so : SeesOpaque p j e ∨ SeesOpaque p j f
  · obtain ⟨-, h1, -, h2⟩ := sixGoalReturns_exitSees hχ hp H hs je jf so D out
    exact Or.inl ⟨h1, h2⟩
  · obtain ⟨na, nb⟩ := not_or.1 so
    obtain ⟨a, b, h1, h2, h3, h4, h5, -⟩ := sixGoalReturns_blind hp H je jf na nb D
    exact Or.inr ⟨a, b, h1, h2, h3, h4, h5⟩

/-- **From a round with nobody strictly inside nobody leaves the disc**, for every choice. -/
theorem sixGoalReturns_noExit (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f)
    (D : InDisc (p e) (p f) (p j)) (no : ∀ v, ¬ SixGoalReturnsLoose p e f v) : InDisc (p e) (p f) (step5 χ n m col τ s p j) := by
  by_contra out
  rcases sixGoalReturns_exit hχ hp H hs je jf D out with ⟨h, -⟩ | ⟨a, -, h, -⟩
  exacts [no j h, no a h]

end Loose

/-! ## The round of a move outside the disc -/

section Entry

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b c e f g h i j k l r u v w x z : Fin n} {y y' : P}

/-- `h`, which hides `e` from `z`, sees `e`: a hider of it would be `g`, and `z` sees `g`. -/
theorem sixGoalReturns_he (Q : SixGoalSecondShape o p e f z g h k y) (hp : Function.Injective p) : SeesOpaque p h e := by
  have c1 := Q.c1; have c2 := Q.c2; have c3 := Q.c3
  have x2 := (Q.pair.strict Q.bi.1 Q.bi.2).2
  by_contra hn
  obtain ⟨l, le, lf, l1, -, B⟩ := sixGoalCircle_hider hp Q.pair (Q.pair.low h Q.bi.1 Q.bi.2) hn
  have cl := (sixGoalCircle_betweenCol B x2).1
  have t := fiveQuiet_between_turn B
  rcases Q.all l le lf with e1 | e1 | e1 | e1
  · rw [e1] at cl; linarith
  · rw [e1] at t
    have t1 := (sixGoalInside_line2 (A := p e) (B := p h) (C := p z) (D := p g) Q.te (by unfold turn at t ⊢; linarith) (sixGoalInside_col x2).symm).2
    exact sixGoalCircle_hides Q.bz Q.ab.symm (sixGoalCircle_betweenOf (o := o) (by unfold turn at t1 ⊢; linarith) c2 c3) Q.sg
  · exact l1 e1
  · rw [e1] at cl; linarith

/-- **In a round in which a robot outside moves, all others see it and an end.** -/
theorem sixGoalReturns_seers (Q : SixGoalSecondShape o p e f z g h k y) (hp : Function.Injective p) (je : j ≠ e) (jf : j ≠ f) (jz : j ≠ z) :
    SeesOpaque p j z ∧ (SeesOpaque p j e ∨ SeesOpaque p j f) := by
  have c1 := Q.c1; have c2 := Q.c2; have c3 := Q.c3
  rcases (Q.all j je jf).resolve_left jz with rfl | rfl | rfl
  · refine ⟨StageInside.sees_symm Q.sg, Or.inl (Q.topSees hp je jf fun v ve vf vj => ?_)⟩
    rcases Q.all v ve vf with e1 | e1 | e1 | e1
    · rw [e1]; linarith
    · exact absurd e1 vj
    · rw [e1]; linarith
    · rw [e1]; linarith
  · refine ⟨StageInside.sees_symm (Q.seesCol hp Q.zi.1 Q.zi.2 c2 fun v ve vf v1 v2 h1 h2 => ?_), Or.inl (sixGoalReturns_he Q hp)⟩
    rcases Q.all v ve vf with e1 | e1 | e1 | e1
    · exact v1 e1
    · rw [e1] at h2; linarith
    · exact v2 e1
    · rw [e1] at h1; linarith
  · refine ⟨Q.seesCol hp je jf c1 fun v ve vf v1 v2 h1 h2 => ?_, Or.inr (Q.toSixGoalInsideBase.swap.topSees hp jf je fun v vf ve vj => ?_)⟩
    · rcases Q.all v ve vf with e1 | e1 | e1 | e1
      · exact v2 e1
      · rw [e1] at h2; linarith
      · rw [e1] at h2; linarith
      · exact v1 e1
    · rcases Q.all v ve vf with e1 | e1 | e1 | e1
      · rw [e1]; linarith
      · rw [e1]; linarith
      · rw [e1]; linarith
      · exact absurd e1 vj

/-- **All steps of that round are short**, for every choice. -/
theorem sixGoalReturns_allShort (Q : SixGoalSecondShape o p e f z g h k (step5 χ n m col τ s p z)) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f) :
    SixGoalInsideNear p j (step5 χ n m col τ s p j) := by
  by_cases jz : j = z
  · rw [jz]; exact Or.inr Q.go.short
  obtain ⟨sz, so⟩ := sixGoalReturns_seers Q hp je jf jz
  exact (sixGoalSecond_quiet hχ hp Q.pair hs je jf so (Ne.symm jz) Q.zi sz Q.out).imp id fun h => h.2.2.short

/-- **After a round in which a robot outside moves the columns are in the order `k`, `z`, `h`, `g`**, all different, wherever `z` goes, for every choice. -/
theorem sixGoalReturns_order (Q : SixGoalSecondShape o p e f z g h k (step5 χ n m col τ s p z)) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (es : q = step5 χ n m col τ s p) :
    o * q k 0 < o * q z 0 ∧ o * q z 0 < o * q h 0 ∧ o * q h 0 < o * q g 0 := by
  have N : ∀ j, j ≠ e → j ≠ f → SixGoalInsideNear p j (q j) := fun j je jf => by rw [es]; exact sixGoalReturns_allShort Q hχ hp hs je jf
  have K := N k Q.ci.1 Q.ci.2; have Z := N z Q.zi.1 Q.zi.2; have I := N h Q.bi.1 Q.bi.2; have G := N g Q.ai.1 Q.ai.2
  exact ⟨sixGoalInside_order Q.pair.ho K Z Q.c1, sixGoalInside_order Q.pair.ho Z I Q.c2, sixGoalInside_order Q.pair.ho I G Q.c3⟩

/-- The robots between the ends are in different columns. -/
def SixGoalReturnsApart (p : Config n) (e f : Fin n) : Prop := ∀ i j, i ≠ e → i ≠ f → j ≠ e → j ≠ f → i ≠ j → p i 0 ≠ p j 0

/-- **After a round in which a robot outside moves all columns are different**, for every choice. -/
theorem sixGoalReturns_apart (S : SixGoalInsideBase o p e f z a b c) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hm : step5 χ n m col τ s p z ≠ p z) :
    SixGoalReturnsApart (step5 χ n m col τ s p) e f := by
  have key : ∀ {o : ℝ} {e f g h k : Fin n}, SixGoalSecondShape o p e f z g h k (step5 χ n m col τ s p z) → SixGoalReturnsApart (step5 χ n m col τ s p) e f := fun {o e f g h k} Q => by
    obtain ⟨c1, c2, c3⟩ := sixGoalReturns_order Q hχ hp hs rfl
    intro i j ie jf' je jf ij hc
    have hc' : o * step5 χ n m col τ s p i 0 = o * step5 χ n m col τ s p j 0 := by rw [hc]
    rcases Q.all i ie jf' with e1 | e1 | e1 | e1 <;> rcases Q.all j je jf with e2 | e2 | e2 | e2 <;> rw [e1, e2] at hc' <;>
      first
      | exact ij (e1.trans e2.symm)
      | linarith
  rcases sixGoalSecond_shape S hχ hp hs hm with ⟨g, h, k, Q⟩ | ⟨g, h, k, Q⟩
  · exact key Q
  · exact fun i j ie jf' je jf ij => key Q i j jf' ie jf je ij

/-- **With different columns the only reason to sink is a robot on each side on the own level.** -/
theorem sixGoalReturns_reason (H : Pair o p e f) (A : SixGoalReturnsApart p e f) (je : j ≠ e) (jf : j ≠ f) (R : FiveQuietReason p j) :
    ∃ k l, (k ≠ e ∧ k ≠ f) ∧ (l ≠ e ∧ l ≠ f) ∧ SeesOpaque p j k ∧ SeesOpaque p j l ∧ p k 1 = p j 1 ∧ p l 1 = p j 1 ∧ p k 0 < p j 0 ∧ p j 0 < p l 0 := by
  have lo := H.low j je jf
  have lev := H.lev
  have inn : ∀ v, p v 1 = p j 1 → v ≠ e ∧ v ≠ f := fun v hv => ⟨fun h => by rw [h] at hv; linarith, fun h => by rw [h] at hv; linarith⟩
  rcases R with ⟨v, vj, -, v0, v1⟩ | ⟨k, l, sk, sl, k1, l1, k0, l0⟩
  · refine absurd v0 (A v j (fun h => ?_) (fun h => ?_) je jf vj) <;> rw [h] at v1 <;> linarith
  · exact ⟨k, l, inn k k1, inn l l1, sk, sl, k1, l1, k0, l0⟩

/-- **Different columns stay different** in a round in which somebody is strictly inside and nobody is blind, for every choice. -/
theorem sixGoalReturns_apartNext (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (A : SixGoalReturnsApart p e f) (hv : SixGoalReturnsLoose p e f v)
    (so : ∀ j, j ≠ e → j ≠ f → SeesOpaque p j e ∨ SeesOpaque p j f) : SixGoalReturnsApart (step5 χ n m col τ s p) e f := by
  have N : ∀ j, j ≠ e → j ≠ f → SixGoalInsideNear p j (step5 χ n m col τ s p j) := fun j je jf =>
    (sixGoalReturns_quiet hχ hp H hs je jf (so j je jf) hv).imp id fun h => h.2.2.short
  intro i j ie jf' je jf ij
  rcases lt_or_gt_of_ne (A i j ie jf' je jf ij) with h | h
  · have := sixGoalInside_order (q := step5 χ n m col τ s p) (Or.inl rfl) (N i ie jf') (N j je jf) (by linarith)
    exact fun h' => by rw [h'] at this; exact lt_irrefl _ this
  · have := sixGoalInside_order (q := step5 χ n m col τ s p) (Or.inl rfl) (N j je jf) (N i ie jf') (by linarith)
    exact fun h' => by rw [h'] at this; exact lt_irrefl _ this

/-- **The robot of the last column on one side does not leave the disc**, for every choice: it sees the end of its side, and it has no reason to sink. -/
theorem sixGoalReturns_extreme (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f)
    (top : ∀ v, v ≠ e → v ≠ f → v ≠ j → o * p v 0 < o * p j 0) (D : InDisc (p e) (p f) (p j)) : InDisc (p e) (p f) (step5 χ n m col τ s p j) := by
  by_contra out
  obtain ⟨x1, x2⟩ := H.strict je jf
  have lo := H.low j je jf
  have lev := H.lev
  have se : SeesOpaque p j e := by
    by_contra hn
    obtain ⟨l, le, lf, l1, -, B⟩ := sixGoalCircle_hider hp H lo hn
    have := (sixGoalCircle_betweenCol B x2).1
    linarith [top l le lf l1]
  obtain ⟨-, -, -, R⟩ := sixGoalReturns_exitSees hχ hp H hs je jf (Or.inl se) D out
  have inn : ∀ v, p v 1 = p j 1 → v ≠ e ∧ v ≠ f := fun v hv => ⟨fun h => by rw [h] at hv; linarith, fun h => by rw [h] at hv; linarith⟩
  rcases R with ⟨v, vj, -, v0, -⟩ | ⟨k, l, -, -, k1, l1, k0, l0⟩
  · have h0 : o * p v 0 = o * p j 0 := by rw [v0]
    have ve : v ≠ e := fun h => by rw [h] at h0; linarith
    have vf : v ≠ f := fun h => by rw [h] at h0; linarith
    linarith [top v ve vf vj]
  · have kj : k ≠ j := fun h => by rw [h] at k0; exact lt_irrefl _ k0
    have lj : l ≠ j := fun h => by rw [h] at l0; exact lt_irrefl _ l0
    have t1 := top k (inn k k1).1 (inn k k1).2 kj
    have t2 := top l (inn l l1).1 (inn l l1).2 lj
    rcases H.ho with h | h <;> rw [h] at t1 t2 <;> linarith

/-- **Two robots that see each other come to one level only if both move in the same round**, for every choice, while somebody is strictly inside and both see an end. -/
theorem sixGoalReturns_together (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (hv : SixGoalReturnsLoose p e f v)
    (ie : i ≠ e) (jf' : i ≠ f) (je : j ≠ e) (jf : j ≠ f) (ij : i ≠ j) (si : SeesOpaque p i e ∨ SeesOpaque p i f) (sj : SeesOpaque p j e ∨ SeesOpaque p j f) (sij : SeesOpaque p i j)
    (h0 : p i 1 ≠ p j 1) (h1 : step5 χ n m col τ s p i 1 = step5 χ n m col τ s p j 1) : step5 χ n m col τ s p i ≠ p i ∧ step5 χ n m col τ s p j ≠ p j := by
  have I := sixGoalReturns_quiet (m := m) (col := col) (τ := τ) hχ hp H hs ie jf' si hv
  have J := sixGoalReturns_quiet (m := m) (col := col) (τ := τ) hχ hp H hs je jf sj hv
  constructor
  · intro hi
    rcases J with hj | ⟨-, -, M⟩
    · rw [hi, hj] at h1; exact h0 h1
    · rw [hi] at h1; exact M.lev i ij (StageInside.sees_symm sij) h1
  · intro hj
    rcases I with hi | ⟨-, -, M⟩
    · rw [hi, hj] at h1; exact h0 h1
    · rw [hj] at h1; exact M.lev j ij.symm sij h1.symm

end Entry

/-! ## From a move outside the disc to the next way out -/

section Next

variable {n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {χ : Choice} {o : ℝ} {a b d e f j z : Fin n} {t u T : ℕ}

/-- A round in which every robot between the ends sees an end and one of them is strictly inside. -/
def SixGoalReturnsCalm (p : Config n) (e f : Fin n) : Prop :=
  (∃ v, SixGoalReturnsLoose p e f v) ∧ ∀ j, j ≠ e → j ≠ f → SeesOpaque p j e ∨ SeesOpaque p j f

/-- Different columns stay different through calm rounds, for every choice and every number of robots. -/
theorem sixGoalReturns_apartRun (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (uT : u ≤ T) (A : SixGoalReturnsApart (c u) e f) (pr : ∀ r, u ≤ r → r < T → Pair o (c r) e f)
    (calm : ∀ r, u ≤ r → r < T → SixGoalReturnsCalm (c r) e f) : SixGoalReturnsApart (c T) e f := by
  induction T, uT using Nat.le_induction with
  | base => exact A
  | succ T h1 ih =>
    have A' := ih (fun r a1 a2 => pr r a1 (by omega)) fun r a1 a2 => calm r a1 (by omega)
    obtain ⟨s, hs, es⟩ := hr.step T
    obtain ⟨⟨v, hv⟩, so⟩ := calm T h1 (by omega)
    rw [es]
    exact sixGoalReturns_apartNext hχ (hr.inj T) (pr T h1 (by omega)) hs A' hv so

/-- **The first way out after a move outside the disc**, for every choice.  `z` moves in the round `t` while it is outside, the ends stay level and on top until `T`, and the rounds after `t` up to `T` are calm.
If then `j` leaves the disc in the round `T`, it was strictly inside and two robots between the ends that it sees were on its own level, one on each side. -/
theorem sixGoalReturns_afterMove (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (S : SixGoalInsideBase o (c t) e f z a b d) (hm : c (t + 1) z ≠ c t z) (tT : t < T)
    (pr : ∀ r, t < r → r ≤ T → Pair o (c r) e f) (calm : ∀ r, t < r → r ≤ T → SixGoalReturnsCalm (c r) e f) (ee : c (T + 1) e = c T e) (ef : c (T + 1) f = c T f)
    (je : j ≠ e) (jf : j ≠ f) (D : InDisc (c T e) (c T f) (c T j)) (out : ¬ InDisc (c (T + 1) e) (c (T + 1) f) (c (T + 1) j)) :
    SixGoalReturnsLoose (c T) e f j ∧ ∃ k l, (k ≠ e ∧ k ≠ f) ∧ (l ≠ e ∧ l ≠ f) ∧ SeesOpaque (c T) j k ∧ SeesOpaque (c T) j l ∧ c T k 1 = c T j 1 ∧ c T l 1 = c T j 1 ∧
      c T k 0 < c T j 0 ∧ c T j 0 < c T l 0 := by
  obtain ⟨s, hs, es⟩ := hr.step t
  have A : SixGoalReturnsApart (c (t + 1)) e f := by
    rw [es] at hm ⊢
    exact sixGoalReturns_apart S hχ (hr.inj t) hs hm
  have A' := sixGoalReturns_apartRun (T := T) hχ hr tT A (fun r a1 a2 => pr r a1 a2.le) fun r a1 a2 => calm r a1 a2.le
  obtain ⟨s', hs', es'⟩ := hr.step T
  rw [ee, ef, es'] at out
  have H := pr T tT le_rfl
  obtain ⟨-, L, -, R⟩ := sixGoalReturns_exitSees hχ (hr.inj T) H hs' je jf ((calm T tT le_rfl).2 j je jf) D out
  exact ⟨L, sixGoalReturns_reason H A' je jf R⟩

end Next

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalReturns
