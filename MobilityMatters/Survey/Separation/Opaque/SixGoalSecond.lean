module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalInside

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots, the outside robot moves while a second robot is outside

Hub task #7560 (continues #7550), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for [Pyati2026Separation], Theorem 1
(arXiv version 2510.22434, p. 23; the stages pp. 17-23; the ends that go inside belong to Lemma 3, pp. 18-19).
**PARTIAL: item (1) of the task is proved in full, items (2) and (3) are OPEN.**  While the ends rest and `z` is outside their disc, `z` moves in at most four rounds in which a second robot between the ends
is outside the disc, and in at most sixteen rounds altogether, for every choice.  `FiveCircleFlagGoal χ 6 K` stays OPEN for every `K`.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.  `Pair o p e f`: `e` and `f` are the two
ends, level, all others strictly lower and between their columns; `o = ±1` says on which side `e` is.  "Round" means: distinct positions, `Pair`, and every robot has its view as it is or turned over
(`s i = ±1`).  "Base" (`SixGoalInsideBase`): `Pair`, the four robots between the ends by name, `z` outside the disc.  "Rest round" (`SixGoalInsideRound`): a Round in which the ends and `z` rest.
"Window" means, for the rounds from `u` to before `T`: `Chooser χ`, `Run`, exactly four robots between the ends (`sixGoalInside_card`: six robots), `z` one of them, `Pair` in the round `u`, the ends rest,
`z` is outside the disc.

| source | Lean name | status |
|---|---|---|
| **(1), second case: at most four moves of `z` from a move on in which a second robot is outside**; nothing is asked of what the others see | `sixGoalSecond_four` | PROVED, hypotheses: Window; in the round `u` `z` moves and another robot between the ends is outside the disc |
| (1), the rounds in which `z` moves while a second robot is outside are at most four | `sixGoalSecond_rounds` | PROVED, hypotheses: Window |
| **(1) in full: `z` moves in at most sixteen rounds** | `sixGoalSecond_fewMoves` | PROVED, hypotheses: Window |
| (1), no endless run: from some round on `z` rests | `sixGoalSecond_restsAtLast` | PROVED, hypotheses: Window without an end `T` |
| (2) `z` goes into the disc and out again, an end goes further out | no name | OPEN, not attempted |
| (3) a bound on the rounds with a `Departure`, then `Goal3` within a fixed number of epochs from every `Pair` | no name | OPEN, not attempted |
| the shape of a move of a robot outside the disc, wherever the others are; the step is short | `SixGoalSecondShape`, `sixGoalSecond_shape` | PROVED, hypotheses: `Chooser χ`, Round, Base, `z` moves |
| a robot in the disc sees an end if two others are outside | `sixGoalSecond_end` | PROVED, hypotheses: distinct positions, Base, a second robot outside |
| what stays from a move of `z` to the next one | `SixGoalSecondTrack`, `.step` | PROVED, hypotheses: `Chooser χ`, Round, the state, the ends rest, `Pair` and `z` outside after the round, `z` rests or makes a short step |
| the places from which `z` does not move again while the ends rest | `SixGoalSecondFar`, `SixGoalSecondSplit`, `SixGoalSecondDead`, `.rest`, `.next` | PROVED, hypotheses: `Chooser χ`, Round (for `.next`: Rest round), the state |
| backwards from the next move of `z` | `sixGoalSecond_back` | PROVED, hypotheses: `Chooser χ`, `Run`, `SixGoalInsideWindow`, the state in these rounds, `z` rests in between, the shape at the next move |
| a number that is at most 3 falls from move to move | `sixGoalSecondBill`, `sixGoalSecond_drop`, `sixGoalSecond_count` | PROVED, hypotheses in the statements |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The argument

`z` moves and is outside, so it sees neither end: `h` hides `e`, `k` hides `f`; `g` and `k` are level and the ends of its view; `h` is lower, `z` lowest; the columns are those of `k`, `z`, `h`, `g`
(`sixGoalSecond_shape`).  `h` is never on the circle over `g`, `k` if `z` is (`sixGoalInside_loose`), so the step of `z` is always short.

*Two robots outside.*  A robot in the disc that sees neither end needs two hiders in the disc; so with two robots outside every robot of the disc sees an end, and then it moves only if it sees both.  A robot
outside that sees an end rests.  So `g`, `h`, `k` rest for ever once they are outside: `g` and `k` are next to an end, and `g`, which sees `h` and `e`, does not come to the line of `e` and `h`.

*Between two moves.*  `h` and `k` are next to `z` and see it.  So one that moves leaves the line of its end and `z` and does not come back to it: at the next move both are where they were after the last one.
The order of the columns could change only by a long move of `g` along the circle.  Then `g` sees nobody outside, so `g`, `h`, `z` and `k` are on one line and `k` is not on the line of `f` and `z`;
from there `z` never moves again (`SixGoalSecondDead`).

*From move to move.*  If `g` and `k` are the same at two moves in a row, then `z` was on the circle over them at the first and is not at the second: from off this circle `z` goes to an irrational place of it, and
from there it does not move.  If `k` has moved then it is not level with the old `g`, so `g` has moved too.  `g` goes to an irrational place of the circle over the ends, and leaves it only if it hides `k`,
outside, from `e`; then it sees `k` and is not level with it any more.  So `g` changes at most once, and `2 ·` (one if `g` is not at an irrational place) `+` (one if `z` is on the circle over `g`, `k`)
falls.

No search by program was made for this file.

## What is open

The bound is for one stay of `z` outside with the ends at rest.  How often `z`, or another robot, goes into the disc and out again, and how often an end goes further out, is not bounded here.
-/

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalSecond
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
open MobilityMatters.Survey.Separation.Opaque.FiveFresh (mid5_sees)
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (loose5_iff hider5_moves)
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (horiz_all go_deep act_deep)
open MobilityMatters.Survey.Separation.Opaque.FiveLifts hiding horiz_all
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
open MobilityMatters.Survey.Separation.Opaque.FiveQuiet
open MobilityMatters.Survey.Separation.Opaque.FiveEndMoves
open MobilityMatters.Survey.Separation.Opaque.FiveSettledRun
open MobilityMatters.Survey.Separation.Opaque.FiveOutside
open MobilityMatters.Survey.Separation.Opaque.FiveHidden
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveBills
open MobilityMatters.Survey.Separation.Opaque.FiveFar
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveAfterBoth
open MobilityMatters.Survey.Separation.Opaque.FiveDepartures
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureCount
open MobilityMatters.Survey.Separation.Opaque.FiveSettled
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureBound
open MobilityMatters.Survey.Separation.Opaque.SixGoalCircle
open MobilityMatters.Survey.Separation.Opaque.SixGoalUnseen
open MobilityMatters.Survey.Separation.Opaque.SixGoalInside
noncomputable section
open Classical

/-! ## One robot in one round -/

section One

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b c e f g h i j k l r u v w x z : Fin n} {y : P}

/-- A robot outside the disc that sees an end rests, for every choice. -/
theorem sixGoalSecond_rests (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f)
    (so : SeesOpaque p j e ∨ SeesOpaque p j f) (out : ¬ InDisc (p e) (p f) (p j)) : step5 χ n m col τ s p j = p j := by
  by_contra hm
  exact out (fiveQuiet_move hχ hp H hs je jf so (fun h => absurd (le_of_eq h) out) hm).2.2.disc

/-- A robot that sees an end and a robot `u` outside makes no long move. -/
theorem sixGoalSecond_quiet (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f)
    (so : SeesOpaque p j e ∨ SeesOpaque p j f) (uj : u ≠ j) (ui : u ≠ e ∧ u ≠ f) (su : SeesOpaque p j u) (ou : ¬ InDisc (p e) (p f) (p u)) :
    step5 χ n m col τ s p j = p j ∨ (SeesOpaque p j e ∧ SeesOpaque p j f ∧ FiveQuietMove p e f j (step5 χ n m col τ s p j)) := by
  by_cases hm : step5 χ n m col τ s p j = p j
  · exact Or.inl hm
  rcases sixGoalUnseen_kind hχ hp H hs je jf so hm with h | ⟨-, h2, -⟩
  · exact Or.inr h
  · exact absurd (le_of_eq (h2 u ui.1 ui.2 uj su)) ou

/-- There are no five different robots between the ends. -/
theorem sixGoalSecond_five (S : SixGoalInsideBase o p e f z a b c) (hj : j ≠ e ∧ j ≠ f) (hx : x ≠ e ∧ x ≠ f) (hu : u ≠ e ∧ u ≠ f) (hv : v ≠ e ∧ v ≠ f) (hw : w ≠ e ∧ w ≠ f)
    (jx : j ≠ x) (ju : j ≠ u) (jv : j ≠ v) (jw : j ≠ w) (xu : x ≠ u) (xv : x ≠ v) (xw : x ≠ w) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) : False := by
  have mem : ∀ i, i ≠ e ∧ i ≠ f → i ∈ ({z, a, b, c} : Finset (Fin n)) := fun i hi => by
    have := S.all i hi.1 hi.2
    simpa using this
  exact sixGoalCircle_five (Finset.card_le_four) (mem j hj) (mem x hx) (mem u hu) (mem v hv) (mem w hw) jx ju jv jw xu xv xw uv uw vw

/-- The same four robots, with another one outside in the first place. -/
theorem sixGoalSecond_re (S : SixGoalInsideBase o p e f z a b c) (hx : x ≠ e ∧ x ≠ f) (hu : u ≠ e ∧ u ≠ f) (hv : v ≠ e ∧ v ≠ f) (hw : w ≠ e ∧ w ≠ f) (ox : ¬ InDisc (p e) (p f) (p x))
    (ux : u ≠ x) (vx : v ≠ x) (wx : w ≠ x) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) : SixGoalInsideBase o p e f x u v w := by
  refine ⟨S.pair, hx, hu, hv, hw, fun j je jf => ?_, ox, ux, vx, wx, uv, uw, vw⟩
  by_contra hj
  push Not at hj
  obtain ⟨j1, j2, j3, j4⟩ := hj
  exact sixGoalSecond_five S ⟨je, jf⟩ hx hu hv hw j1 j2 j3 j4 ux.symm vx.symm wx.symm uv uw vw

/-- **With a second robot `w` outside every robot in the disc sees an end**: its two hiders would be in the disc. -/
theorem sixGoalSecond_end (hp : Function.Injective p) (S : SixGoalInsideBase o p e f z a b c) (ji : j ≠ e ∧ j ≠ f) (D : InDisc (p e) (p f) (p j)) (wi : w ≠ e ∧ w ≠ f) (wz : w ≠ z)
    (ow : ¬ InDisc (p e) (p f) (p w)) : SeesOpaque p j e ∨ SeesOpaque p j f := by
  by_contra hn
  obtain ⟨na, nb⟩ := not_or.1 hn
  obtain ⟨ce, cf⟩ := circ_ends S.pair.lev.symm
  obtain ⟨l, le, lf, lj, -, B, -⟩ := S.nearest hp ji.1 ji.2 na
  obtain ⟨l', le', lf', lj', -, B', -⟩ := S.nearest hp ji.1 ji.2 nb
  have d := (SixGoalUnseenState.inside hp D (le_of_eq ce) ji.1 B).1
  have d' := (SixGoalUnseenState.inside hp D (le_of_eq cf) ji.2 B').1
  obtain ⟨s1, s2⟩ := S.pair.strict ji.1 ji.2
  have c1 := (sixGoalCircle_betweenCol B s2).1
  have c2 := (sixGoalCircle_betweenCol (o := -o) B' (by linarith)).1
  have ll : l ≠ l' := fun h => by rw [h] at c1; linarith
  exact sixGoalSecond_five S ji S.zi wi ⟨le, lf⟩ ⟨le', lf'⟩ (fun h => S.out (by rw [← h]; exact D)) (fun h => ow (by rw [← h]; exact D)) lj.symm lj'.symm wz.symm
    (fun h => S.out (by rw [h]; exact d)) (fun h => S.out (by rw [h]; exact d')) (fun h => ow (by rw [h]; exact d)) (fun h => ow (by rw [h]; exact d')) ll

end One

/-! ## The shape of a move outside the disc -/

section Shape

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b c e f g h i j k l r u v w x z : Fin n} {y : P}

/-- **The shape of a move of `z` outside the disc** to `y`, wherever the three others are: `h` hides `e` from it, `k` hides `f`; `g` and `k` are the ends of its view and level, `h` is lower and `z` lowest. -/
structure SixGoalSecondShape (o : ℝ) (p : Config n) (e f z g h k : Fin n) (y : P) : Prop extends SixGoalInsideBase o p e f z g h k where
  c1 : o * p k 0 < o * p z 0
  c2 : o * p z 0 < o * p h 0
  c3 : o * p h 0 < o * p g 0
  lev : p g 1 = p k 1
  hl : p h 1 < p g 1
  zl : p z 1 < p h 1
  te : turn (p e) (p h) (p z) = 0
  tf : turn (p f) (p k) (p z) = 0
  sg : SeesOpaque p z g
  go : SixGoalCircleShort p z g k y

/-- **A robot outside the disc that moves has the shape**, from one of the two sides, for every choice. -/
theorem sixGoalSecond_shape (S : SixGoalInsideBase o p e f z a b c) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hm : step5 χ n m col τ s p z ≠ p z) :
    (∃ g h k, SixGoalSecondShape o p e f z g h k (step5 χ n m col τ s p z)) ∨ ∃ g h k, SixGoalSecondShape (-o) p f e z g h k (step5 χ n m col τ s p z) := by
  obtain ⟨na, nb⟩ := S.blind hχ hp hs hm
  obtain ⟨A, r, H, h', T⟩ := sixGoalInside_to hχ hp S.pair hs S.zi.1 S.zi.2 na nb hm
  have t1 := T.ck; have t2 := T.cr; have t3 := T.ch; have t4 := T.ch'
  have Ai : A ≠ e ∧ A ≠ f := ⟨fun h => na (h ▸ T.sk), fun h => nb (h ▸ T.sk)⟩
  have ri : r ≠ e ∧ r ≠ f := ⟨fun h => na (h ▸ T.sr), fun h => nb (h ▸ T.sr)⟩
  have ne : ∀ {i j : Fin n}, o * p i 0 < o * p j 0 → i ≠ j := fun h e => by rw [e] at h; exact lt_irrefl _ h
  have te : turn (p e) (p H) (p z) = 0 := by have := fiveQuiet_between_turn T.B; unfold turn at this ⊢; linarith
  have tf : turn (p f) (p h') (p z) = 0 := by have := fiveQuiet_between_turn T.B'; unfold turn at this ⊢; linarith
  have rA : r ≠ A := ne (t2.trans t1)
  have rH : r ≠ H := ne (t2.trans t3)
  have hA : h' ≠ A := ne (t4.trans t1)
  have hH : h' ≠ H := ne (t4.trans t3)
  have both : A = H ∨ r = h' := by
    by_contra hn
    obtain ⟨AH, rh⟩ := not_or.1 hn
    exact sixGoalSecond_five S S.zi Ai ri T.nh.2 T.nh'.2 T.nk.symm T.nr.symm T.nh.1.symm T.nh'.1.symm rA.symm AH hA.symm rH rh hH.symm
  obtain ⟨g1, g2, g3, g4⟩ := T.kind.resolve_left (by
    intro h
    rcases both with e1 | e1
    · have := T.lh; rw [← e1] at this; exact this.ne h
    · have := T.lh'; rw [← e1, ← T.lev] at this; exact this.ne h)
  have lo := S.pair.low z S.zi.1 S.zi.2
  have opp := sixGoalInside_opp S.pair S.zi.1 S.zi.2
  obtain ⟨t, t0, t1', a0, a1⟩ := T.B
  obtain ⟨t', t0', t1'', b0, b1⟩ := T.B'
  have hl : p e 1 = p f 1 := S.pair.lev.symm
  by_cases AH : A = H
  · subst AH
    have rh : r ≠ h' := fun h => by
      subst h
      exact S.out (sixGoalInside_homothety hl lo t0 t1' a0 a1 b0 b1 T.lev g2).1
    have low' := g3 h' T.nh'.1 T.sh' hA (Ne.symm rh)
    have lt : o * p r 0 < o * p h' 0 := (T.outr h' T.nh'.1 T.sh').resolve_right fun h => by have := h.2; rw [← T.lev] at this; linarith
    have go := g4.resolve_right fun ⟨d1, d2, _⟩ => sixGoalInside_loose hl lo opp t0 a0 a1 t0' b0 b1 T.lev low' S.out d1 (d2 h' T.nh'.1 T.sh' hA (Ne.symm rh))
    have B := (sixGoalSecond_re S S.zi ri T.nh'.2 Ai S.out T.nr T.nh'.1 T.nk rh rA hA).swap
    exact Or.inr ⟨r, h', A, B, by linarith, by linarith, by linarith, T.lev.symm, by rw [← T.lev]; exact low', T.lh', tf, te, T.sr, go.swap T.lev⟩
  · have rh := both.resolve_left AH
    subst rh
    have low' := g3 H T.nh.1 T.sh (Ne.symm AH) rH.symm
    have lt : o * p H 0 < o * p A 0 := (T.outk H T.nh.1 T.sh).resolve_right fun h => by linarith [h.2]
    have go := g4.resolve_right fun ⟨d1, d2, _⟩ => sixGoalInside_loose hl.symm (by rw [← hl]; exact lo) (by rw [mul_comm]; exact opp) t0' b0 b1 t0 a0 a1 T.lev.symm (by rw [← T.lev]; exact low')
      (fun h => S.out ((fiveQuiet_disc_swap hl).2 h)) ((fiveEndlessRun_circ_swap T.lev).1 d1) ((fiveEndlessRun_circ_swap T.lev).1 (d2 H T.nh.1 T.sh (Ne.symm AH) rH.symm))
    have B := sixGoalSecond_re S S.zi Ai T.nh.2 ri S.out T.nk T.nh.1 T.nr AH rA.symm rH.symm
    exact Or.inl ⟨A, H, r, B, t2, t3, lt, T.lev, low', T.lh, te, tf, T.sk, go⟩

/-- **A step of a robot other than `z` is short** if a second robot is outside, unless it is on the circle and sees nobody off it. -/
theorem sixGoalSecond_near (S : SixGoalInsideBase o p e f z a b c) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (ji : j ≠ e ∧ j ≠ f) (jz : j ≠ z)
    (wi : w ≠ e ∧ w ≠ f) (wz : w ≠ z) (ow : ¬ InDisc (p e) (p f) (p w)) :
    SixGoalInsideNear p j (step5 χ n m col τ s p j) ∨ (OnCirc (p e) (p f) (p j) ∧ ∀ v, v ≠ e → v ≠ f → v ≠ j → SeesOpaque p j v → OnCirc (p e) (p f) (p v)) := by
  by_cases hm : step5 χ n m col τ s p j = p j
  · exact Or.inl (Or.inl hm)
  by_cases so : SeesOpaque p j e ∨ SeesOpaque p j f
  · rcases sixGoalUnseen_kind hχ hp S.pair hs ji.1 ji.2 so hm with ⟨-, -, M⟩ | ⟨h1, h2, -⟩
    · exact Or.inl (Or.inr M.short)
    · exact Or.inr ⟨h1, h2⟩
  by_cases D : InDisc (p e) (p f) (p j)
  · exact absurd (sixGoalSecond_end hp S ji D wi wz ow) so
  obtain ⟨u, v, w', B⟩ : ∃ u v w, SixGoalInsideBase o p e f j u v w := by
    rcases (S.all j ji.1 ji.2).resolve_left jz with rfl | rfl | rfl
    · exact ⟨z, b, c, sixGoalSecond_re S ji S.zi S.bi S.ci D S.az.symm S.ab.symm S.ac.symm S.bz.symm S.cz.symm S.bc⟩
    · exact ⟨z, a, c, sixGoalSecond_re S ji S.zi S.ai S.ci D S.bz.symm S.ab S.bc.symm S.az.symm S.cz.symm S.ac⟩
    · exact ⟨z, a, b, sixGoalSecond_re S ji S.zi S.ai S.bi D S.cz.symm S.ac S.bc S.az.symm S.bz.symm S.ab⟩
  rcases sixGoalSecond_shape B hχ hp hs hm with ⟨g, h, k, Q⟩ | ⟨g, h, k, Q⟩ <;> exact Or.inl (Or.inr Q.go.short)

end Shape

/-! ## Places from which `z` does not move again -/

section Dead

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b c e f g h i j k l r u v w x z : Fin n} {y : P}

/-- **`k` outside is the only robot on the side of `f`** of `z`, and does not hide `f` from it. -/
structure SixGoalSecondFar (o : ℝ) (p : Config n) (e f z k l r : Fin n) : Prop extends SixGoalInsideBase o p e f z l r k where
  ok : ¬ InDisc (p e) (p f) (p k)
  c1 : o * p k 0 < o * p z 0
  cl : o * p z 0 < o * p l 0
  cr : o * p z 0 < o * p r 0
  tk : turn (p f) (p k) (p z) ≠ 0

/-- **`l` is the only robot on the side of `e`** of `z`, and does not hide `e` from it; `k` is outside, and `z` does not hide `e` from `k`. -/
structure SixGoalSecondSplit (o : ℝ) (p : Config n) (e f z k l r : Fin n) : Prop extends SixGoalInsideBase o p e f z l r k where
  ok : ¬ InDisc (p e) (p f) (p k)
  c1 : o * p k 0 < o * p z 0
  cl : o * p z 0 < o * p l 0
  cr : o * p r 0 ≤ o * p z 0
  tk : turn (p f) (p k) (p z) ≠ 0
  tl : turn (p e) (p l) (p z) ≠ 0
  tz : turn (p e) (p z) (p k) ≠ 0

/-- One of these two places, for some names of the two others. -/
def SixGoalSecondDead (o : ℝ) (p : Config n) (e f z k : Fin n) : Prop := ∃ l r, SixGoalSecondFar o p e f z k l r ∨ SixGoalSecondSplit o p e f z k l r

/-- **There `z` rests**, for every choice. -/
theorem SixGoalSecondDead.rest (S : SixGoalSecondDead o p e f z k) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) : step5 χ n m col τ s p z = p z := by
  by_contra hm
  obtain ⟨l, r, S | S⟩ := S
  · obtain ⟨-, nb⟩ := S.toSixGoalInsideBase.blind hχ hp hs hm
    obtain ⟨v, ve, vf, -, -, B, -⟩ := S.nearest hp S.zi.1 S.zi.2 nb
    have c := (sixGoalCircle_betweenCol (o := -o) B (by linarith [(S.pair.strict S.zi.1 S.zi.2).1])).1
    have t := fiveQuiet_between_turn B
    have c1 := S.cl; have c2 := S.cr
    rcases S.all v ve vf with e1 | e1 | e1 | e1 <;> rw [e1] at c t
    · linarith
    · linarith
    · linarith
    · exact S.tk (by unfold turn at t ⊢; linarith)
  · obtain ⟨na, -⟩ := S.toSixGoalInsideBase.blind hχ hp hs hm
    obtain ⟨v, ve, vf, -, -, B, -⟩ := S.nearest hp S.zi.1 S.zi.2 na
    have c := (sixGoalCircle_betweenCol B (S.pair.strict S.zi.1 S.zi.2).2).1
    have t := fiveQuiet_between_turn B
    have c1 := S.c1; have c2 := S.cr
    rcases S.all v ve vf with e1 | e1 | e1 | e1 <;> rw [e1] at c t
    · linarith
    · exact S.tl (by unfold turn at t ⊢; linarith)
    · linarith
    · linarith

theorem SixGoalSecondFar.kRest (S : SixGoalSecondFar o p e f z k l r) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) : step5 χ n m col τ s p k = p k := by
  have c1 := S.c1; have c2 := S.cl; have c3 := S.cr
  refine sixGoalSecond_rests hχ hp S.pair hs S.ci.1 S.ci.2 (Or.inr (S.toSixGoalInsideBase.swap.topSees hp S.ci.2 S.ci.1 fun v vf ve vk => ?_)) S.ok
  rcases S.all v ve vf with e1 | e1 | e1 | e1
  · rw [e1]; linarith
  · rw [e1]; linarith
  · rw [e1]; linarith
  · exact absurd e1 vk

theorem SixGoalSecondSplit.kRest (S : SixGoalSecondSplit o p e f z k l r) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) : step5 χ n m col τ s p k = p k := by
  by_contra hm
  have c1 := S.c1; have c2 := S.cl; have c3 := S.cr
  have B := sixGoalSecond_re S.toSixGoalInsideBase S.ci S.zi S.ai S.bi S.ok S.cz.symm S.ac S.bc S.az.symm S.bz.symm S.ab
  have low : ∀ v, v ≠ e → v ≠ f → o * p v 0 < o * p k 0 → v = r := fun v ve vf hv => by
    rcases S.all v ve vf with e1 | e1 | e1 | e1
    · rw [e1] at hv; linarith
    · rw [e1] at hv; linarith
    · exact e1
    · rw [e1] at hv; linarith
  rcases sixGoalSecond_shape B hχ hp hs hm with ⟨g, h, k', Q⟩ | ⟨g, h, k', Q⟩
  · have q1 := Q.c1; have q2 := Q.c2; have q3 := Q.c3
    have kr := low k' Q.ci.1 Q.ci.2 q1
    have hr : h ≠ r := fun h' => Q.bc (h'.trans kr.symm)
    have gr : g ≠ r := fun h' => Q.ac (h'.trans kr.symm)
    have te := Q.te
    rcases S.all h Q.bi.1 Q.bi.2 with e1 | e1 | e1 | e1
    · rw [e1] at te; exact S.tz te
    · rw [e1] at q3
      rcases S.all g Q.ai.1 Q.ai.2 with e2 | e2 | e2 | e2
      · rw [e2] at q3; linarith
      · rw [e2] at q3; linarith
      · exact gr e2
      · rw [e2] at q3; linarith
    · exact hr e1
    · exact Q.bz e1
  · have q2 := Q.c2; have q3 := Q.c3
    have h1 := low h Q.bi.2 Q.bi.1 (by linarith)
    have h2 := low g Q.ai.2 Q.ai.1 (by linarith)
    exact Q.ab (h2.trans h1.symm)

/-- **A robot `l` there that sees nobody off the circle**: `r` is between it and `z` on one line, on which `k` is too, and `e` is not. -/
theorem SixGoalSecondFar.full (S : SixGoalSecondFar o p e f z k l r) (hp : Function.Injective p) (hC : OnCirc (p e) (p f) (p l))
    (hv : ∀ v, v ≠ e → v ≠ f → v ≠ l → SeesOpaque p l v → OnCirc (p e) (p f) (p v)) :
    o * p r 0 < o * p l 0 ∧ OnCirc (p e) (p f) (p r) ∧ turn (p e) (p r) (p z) ≠ 0 ∧ turn (p e) (p z) (p k) ≠ 0 := by
  have c1 := S.c1; have c2 := S.cl; have c3 := S.cr
  have nz : ¬ SeesOpaque p l z := fun h => S.out (le_of_eq (hv z S.zi.1 S.zi.2 S.az.symm h))
  have nk : ¬ SeesOpaque p l k := fun h => S.ok (le_of_eq (hv k S.ci.1 S.ci.2 S.ac.symm h))
  have who : ∀ v, v ≠ e → v ≠ f → v ≠ l → SeesOpaque p l v → v = r := fun v ve vf vl sv => by
    rcases S.all v ve vf with e1 | e1 | e1 | e1
    · exact absurd (e1 ▸ sv) nz
    · exact absurd e1 vl
    · exact e1
    · exact absurd (e1 ▸ sv) nk
  obtain ⟨v, ve, vf, vl, -, B, sv⟩ := S.nearest hp S.ai.1 S.ai.2 nz
  obtain ⟨v', ve', vf', vl', -, B', sv'⟩ := S.nearest hp S.ai.1 S.ai.2 nk
  have onR : OnCirc (p e) (p f) (p r) := by have := hv v ve vf vl sv; rwa [who v ve vf vl sv] at this
  rw [who v ve vf vl sv] at B
  rw [who v' ve' vf' vl' sv'] at B'
  have cc := (sixGoalCircle_betweenCol (o := -o) B (by linarith)).1
  have rl : o * p r 0 < o * p l 0 := by linarith
  have t1 := fiveQuiet_between_turn B
  have t2 := fiveQuiet_between_turn B'
  have tr : turn (p e) (p r) (p z) ≠ 0 := fun h => by
    have := (sixGoalInside_line2 (A := p r) (B := p z) (C := p l) (D := p e) (by unfold turn at t1 ⊢; linarith) (by unfold turn at h ⊢; linarith) (sixGoalInside_col c3).symm).1
    exact (SixGoalUnseenState.inside hp (le_of_eq onR) (le_of_eq (circ_ends S.pair.lev.symm).1) S.bi.1 (sixGoalCircle_betweenOf (o := o) this rl (S.pair.strict S.ai.1 S.ai.2).2)).2 hC
  refine ⟨rl, onR, tr, fun h => tr ?_⟩
  have h1 := (sixGoalInside_line2 (A := p l) (B := p r) (C := p z) (D := p k) (by unfold turn at t1 ⊢; linarith) (by unfold turn at t2 ⊢; linarith) (sixGoalInside_col rl).symm).2
  have h2 := (sixGoalInside_line2 (A := p z) (B := p k) (C := p r) (D := p e) (by unfold turn at h1 ⊢; linarith) (by unfold turn at h ⊢; linarith) (sixGoalInside_col c1).symm).1
  unfold turn at h2 ⊢; linarith

theorem SixGoalSecondFar.swap' (S : SixGoalSecondFar o p e f z k l r) : SixGoalSecondFar o p e f z k r l := ⟨S.toSixGoalInsideBase.ba, S.ok, S.c1, S.cr, S.cl, S.tk⟩

/-- The round after which one robot may have gone along the circle to the other side of `z`. -/
theorem SixGoalSecondFar.nextFull (S : SixGoalSecondFar o p e f z k l r) (hχ : Chooser χ) (R : SixGoalInsideRound χ col τ s o p q e f z) (hC : OnCirc (p e) (p f) (p l))
    (hv : ∀ v, v ≠ e → v ≠ f → v ≠ l → SeesOpaque p l v → OnCirc (p e) (p f) (p v)) : SixGoalSecondDead o q e f z k := by
  have hp := R.hp
  have es : ∀ j, q j = step5 χ n m col τ s p j := fun j => congrFun R.es j
  have kk : q k = p k := (es k).trans (S.kRest hχ hp R.hs)
  have B := S.toSixGoalInsideBase.next R
  have c1 := S.c1; have c2 := S.cl; have c3 := S.cr
  obtain ⟨rl, onR, tr, tz⟩ := S.full hp hC hv
  have srz : SeesOpaque p r z := StageInside.sees_symm (S.seesCol hp S.zi.1 S.zi.2 c3 fun v ve vf v1 v2 h1 h2 => by
    rcases S.all v ve vf with e1 | e1 | e1 | e1
    · exact v1 e1
    · rw [e1] at h2; linarith
    · exact v2 e1
    · rw [e1] at h1; linarith)
  have se := (S.onSees hp S.bi.1 S.bi.2 onR fun v ve vf _ D => by
    rcases S.all v ve vf with e1 | e1 | e1 | e1
    · exact absurd (e1 ▸ D) S.out
    · rw [e1]; exact hC
    · rw [e1]; exact onR
    · exact absurd (e1 ▸ D) S.ok).1
  have M := sixGoalSecond_quiet (col := col) (τ := τ) hχ hp S.pair R.hs S.bi.1 S.bi.2 (Or.inl se) S.bz.symm S.zi srz S.out
  rw [← es r] at M
  have nr : SixGoalInsideNear p r (q r) := M.imp id fun h => h.2.2.short
  have tr' : turn (q e) (q r) (q z) ≠ 0 := by
    rw [R.ee, R.zz]
    rcases M with h | ⟨-, -, M⟩
    · rw [h]; exact tr
    · intro h; exact M.off e z S.bi.1.symm S.bz.symm S.zi.1.symm se srz (by unfold turn at h ⊢; linarith)
  have cr' := sixGoalInside_order (q := q) S.pair.ho (Or.inl R.zz : SixGoalInsideNear p z (q z)) nr c3
  have ok' : ¬ InDisc (q e) (q f) (q k) := by rw [R.ee, R.ef, kk]; exact S.ok
  have c1' : o * q k 0 < o * q z 0 := by rw [kk, R.zz]; exact c1
  have tk' : turn (q f) (q k) (q z) ≠ 0 := by rw [R.ef, kk, R.zz]; exact S.tk
  rcases le_or_gt (o * q l 0) (o * q z 0) with h | h
  · exact ⟨r, l, Or.inr ⟨B.ba, ok', c1', cr', h, tk', tr', by rw [R.ee, R.zz, kk]; exact tz⟩⟩
  · exact ⟨l, r, Or.inl ⟨B, ok', c1', h, cr', tk'⟩⟩

/-- **These places stay** while the ends and `z` rest, for every choice. -/
theorem SixGoalSecondDead.next (S : SixGoalSecondDead o p e f z k) (hχ : Chooser χ) (R : SixGoalInsideRound χ col τ s o p q e f z) : SixGoalSecondDead o q e f z k := by
  have hp := R.hp
  have es : ∀ j, q j = step5 χ n m col τ s p j := fun j => congrFun R.es j
  obtain ⟨l, r, S | S⟩ := S
  · have kk : q k = p k := (es k).trans (S.kRest hχ hp R.hs)
    have zn : SixGoalInsideNear p z (q z) := Or.inl R.zz
    rcases sixGoalSecond_near (col := col) (τ := τ) S.toSixGoalInsideBase hχ hp R.hs S.ai S.az S.ci S.cz S.ok with h1 | ⟨h1, h2⟩
    swap
    · exact S.nextFull hχ R h1 h2
    rcases sixGoalSecond_near (col := col) (τ := τ) S.toSixGoalInsideBase hχ hp R.hs S.bi S.bz S.ci S.cz S.ok with h3 | ⟨h3, h4⟩
    swap
    · exact S.swap'.nextFull hχ R h3 h4
    rw [← es] at h1 h3
    exact ⟨l, r, Or.inl ⟨S.toSixGoalInsideBase.next R, by rw [R.ee, R.ef, kk]; exact S.ok, by rw [kk, R.zz]; exact S.c1, sixGoalInside_order S.pair.ho zn h1 S.cl, sixGoalInside_order S.pair.ho zn h3 S.cr,
      by rw [R.ef, kk, R.zz]; exact S.tk⟩⟩
  · have kk : q k = p k := (es k).trans (S.kRest hχ hp R.hs)
    have c1 := S.c1; have c2 := S.cl; have c3 := S.cr
    have B := S.toSixGoalInsideBase.next R
    have slz : SeesOpaque p l z := StageInside.sees_symm (S.seesCol hp S.zi.1 S.zi.2 c2 fun v ve vf v1 v2 h1 h2 => by
      rcases S.all v ve vf with e1 | e1 | e1 | e1
      · exact v1 e1
      · exact v2 e1
      · rw [e1] at h1; linarith
      · rw [e1] at h1; linarith)
    have se : SeesOpaque p l e := S.topSees hp S.ai.1 S.ai.2 fun v ve vf vl => by
      rcases S.all v ve vf with e1 | e1 | e1 | e1
      · rw [e1]; exact c2
      · exact absurd e1 vl
      · rw [e1]; linarith
      · rw [e1]; linarith
    have M := sixGoalSecond_quiet (col := col) (τ := τ) hχ hp S.pair R.hs S.ai.1 S.ai.2 (Or.inl se) S.az.symm S.zi slz S.out
    rw [← es l] at M
    have nl : SixGoalInsideNear p l (q l) := M.imp id fun h => h.2.2.short
    have tl' : turn (q e) (q l) (q z) ≠ 0 := by
      rw [R.ee, R.zz]
      rcases M with h | ⟨-, -, M⟩
      · rw [h]; exact S.tl
      · intro h; exact M.off e z S.ai.1.symm S.az.symm S.zi.1.symm se slz (by unfold turn at h ⊢; linarith)
    have cl' := sixGoalInside_order (q := q) S.pair.ho (Or.inl R.zz : SixGoalInsideNear p z (q z)) nl c2
    have ok' : ¬ InDisc (q e) (q f) (q k) := by rw [R.ee, R.ef, kk]; exact S.ok
    have c1' : o * q k 0 < o * q z 0 := by rw [kk, R.zz]; exact c1
    have tk' : turn (q f) (q k) (q z) ≠ 0 := by rw [R.ef, kk, R.zz]; exact S.tk
    rcases le_or_gt (o * q r 0) (o * q z 0) with h | h
    · exact ⟨l, r, Or.inr ⟨B, ok', c1', cl', h, tk', tl', by rw [R.ee, R.zz, kk]; exact S.tz⟩⟩
    · exact ⟨l, r, Or.inl ⟨B, ok', c1', cl', h, tk'⟩⟩

end Dead

/-! ## From one move of `z` to the next -/

section Track

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {o : ℝ} {a b c e f g h i j k l r u v w x z : Fin n} {y y' : P}

/-- **What stays from one move of `z` to the next**: the order of the columns; a second robot is outside; `h` outside sees `e`; `h` off the circle is not level with `g`; `k` outside hides `f` from `z`. -/
structure SixGoalSecondTrack (o : ℝ) (p : Config n) (e f z g h k : Fin n) : Prop extends SixGoalInsideBase o p e f z g h k where
  c1 : o * p k 0 < o * p z 0
  c2 : o * p z 0 < o * p h 0
  c3 : o * p h 0 < o * p g 0
  two : ¬ InDisc (p e) (p f) (p g) ∨ ¬ InDisc (p e) (p f) (p h) ∨ ¬ InDisc (p e) (p f) (p k)
  th : ¬ InDisc (p e) (p f) (p h) → turn (p e) (p g) (p h) ≠ 0
  lv : OnCirc (p e) (p f) (p h) ∨ p h 1 ≠ p g 1
  tk : ¬ InDisc (p e) (p f) (p k) → turn (p f) (p k) (p z) = 0

/-- The shape of a move with a second robot outside gives the state. -/
theorem SixGoalSecondShape.track (Q : SixGoalSecondShape o p e f z g h k y) (two : ¬ InDisc (p e) (p f) (p g) ∨ ¬ InDisc (p e) (p f) (p h) ∨ ¬ InDisc (p e) (p f) (p k)) :
    SixGoalSecondTrack o p e f z g h k := by
  refine ⟨Q.toSixGoalInsideBase, Q.c1, Q.c2, Q.c3, two, fun _ t => ?_, Or.inr Q.hl.ne, fun _ => Q.tf⟩
  have te := Q.te
  have := (sixGoalInside_line2 te (show turn (p e) (p h) (p g) = 0 by unfold turn at t ⊢; linarith) (sixGoalInside_col (Q.pair.strict Q.bi.1 Q.bi.2).2).symm).2
  exact sixGoalCircle_hides Q.bz Q.ab.symm (sixGoalCircle_betweenOf (o := o) (p := p) (i := z) (l := h) (j := g) (by unfold turn at this ⊢; linarith) Q.c2 Q.c3) Q.sg

/-- `z` is lower than all others. -/
theorem SixGoalSecondShape.lowest (Q : SixGoalSecondShape o p e f z g h k y) (vz : v ≠ z) : p z 1 < p v 1 := by
  have h1 := Q.zl; have h2 := Q.hl; have h3 := Q.lev; have h4 := Q.pair.low z Q.zi.1 Q.zi.2; have h5 := Q.pair.lev
  by_cases ve : v = e
  · rw [ve]; exact h4
  by_cases vf : v = f
  · rw [vf]; linarith
  rcases Q.all v ve vf with e1 | e1 | e1 | e1
  · exact absurd e1 vz
  all_goals rw [e1]; linarith

theorem SixGoalSecondShape.kg (Q : SixGoalSecondShape o p e f z g h k y) : SeesOpaque p k g := by
  refine Distinct.sees_of fun l l1 l2 t t0 t1 e0 e1 => ?_
  have h1 := Q.zl; have h2 := Q.hl; have h3 := Q.lev
  have B : StageInside.Between p k l g := ⟨t, t0, t1, by linarith, by linarith⟩
  have le1 : p l 1 = p g 1 := by obtain ⟨t, -, -, -, e⟩ := B; rw [e, Q.lev]; ring
  have lo := Q.pair.low g Q.ai.1 Q.ai.2
  have le : l ≠ e := fun h => by rw [h] at le1; linarith
  have lf : l ≠ f := fun h => by rw [h, Q.pair.lev] at le1; linarith
  rcases Q.all l le lf with e2 | e2 | e2 | e2
  · rw [e2] at le1; linarith
  · exact l2 e2
  · rw [e2] at le1; linarith
  · exact l1 e2

namespace SixGoalSecondTrack

variable (S : SixGoalSecondTrack o p e f z g h k)
include S

theorem topG : ∀ v, v ≠ e → v ≠ f → v ≠ g → o * p v 0 < o * p g 0 := fun v ve vf vg => by
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  rcases S.all v ve vf with e1 | e1 | e1 | e1
  · rw [e1]; linarith
  · exact absurd e1 vg
  · rw [e1]; exact c3
  · rw [e1]; linarith

theorem topK : ∀ v, v ≠ f → v ≠ e → v ≠ k → -o * p v 0 < -o * p k 0 := fun v vf ve vk => by
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  rcases S.all v ve vf with e1 | e1 | e1 | e1
  · rw [e1]; linarith
  · rw [e1]; linarith
  · rw [e1]; linarith
  · exact absurd e1 vk

theorem ge (hp : Function.Injective p) : SeesOpaque p g e := S.topSees hp S.ai.1 S.ai.2 S.topG

theorem kf (hp : Function.Injective p) : SeesOpaque p k f := S.toSixGoalInsideBase.swap.topSees hp S.ci.2 S.ci.1 S.topK

theorem kz (hp : Function.Injective p) : SeesOpaque p k z := S.seesCol hp S.ci.1 S.ci.2 S.c1 fun v ve vf v1 v2 h1 h2 => by
  have c2 := S.c2; have c3 := S.c3
  rcases S.all v ve vf with e1 | e1 | e1 | e1
  · exact v2 e1
  · rw [e1] at h2; linarith
  · rw [e1] at h2; linarith
  · exact v1 e1

theorem hz (hp : Function.Injective p) : SeesOpaque p h z := StageInside.sees_symm (S.seesCol hp S.zi.1 S.zi.2 S.c2 fun v ve vf v1 v2 h1 h2 => by
  have c1 := S.c1; have c3 := S.c3
  rcases S.all v ve vf with e1 | e1 | e1 | e1
  · exact v1 e1
  · rw [e1] at h2; linarith
  · exact v2 e1
  · rw [e1] at h1; linarith)

theorem gh (hp : Function.Injective p) : SeesOpaque p g h := StageInside.sees_symm (S.seesCol hp S.bi.1 S.bi.2 S.c3 fun v ve vf v1 v2 h1 h2 => by
  have c1 := S.c1; have c2 := S.c2
  rcases S.all v ve vf with e1 | e1 | e1 | e1
  · rw [e1] at h1; linarith
  · exact v2 e1
  · exact v1 e1
  · rw [e1] at h1; linarith)

/-- `h` outside sees `e`. -/
theorem he (hp : Function.Injective p) (oh : ¬ InDisc (p e) (p f) (p h)) : SeesOpaque p h e := by
  by_contra hn
  obtain ⟨v, ve, vf, vh, -, B, -⟩ := S.nearest hp S.bi.1 S.bi.2 hn
  have c := (sixGoalCircle_betweenCol B (S.pair.strict S.bi.1 S.bi.2).2).1
  have t := fiveQuiet_between_turn B
  have c1 := S.c1; have c2 := S.c2
  rcases S.all v ve vf with e1 | e1 | e1 | e1
  · rw [e1] at c; linarith
  · rw [e1] at t; exact S.th oh (by unfold turn at t ⊢; linarith)
  · exact vh e1
  · rw [e1] at c; linarith

/-- `h` has no reason to sink. -/
theorem noReasonH (hC : ¬ OnCirc (p e) (p f) (p h)) : ¬ FiveQuietReason p h := by
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  have lv := S.lv.resolve_left hC
  obtain ⟨s1, s2⟩ := S.pair.strict S.bi.1 S.bi.2
  have lo := S.pair.low h S.bi.1 S.bi.2
  have right : ∀ v, o * p h 0 < o * p v 0 → p v 1 = p h 1 → False := fun v h1 h2 => by
    by_cases ve : v = e
    · rw [ve] at h2; linarith
    by_cases vf : v = f
    · rw [vf] at h1; linarith
    rcases S.all v ve vf with e1 | e1 | e1 | e1
    · rw [e1] at h1; linarith
    · rw [e1] at h2; exact lv h2.symm
    · rw [e1] at h1; linarith
    · rw [e1] at h1; linarith
  rintro (⟨v, vh, -, v0, -⟩ | ⟨v, v', -, -, l1, l2, v0, v1⟩)
  · have v0' : o * p v 0 = o * p h 0 := by rw [v0]
    by_cases ve : v = e
    · rw [ve] at v0'; linarith
    by_cases vf : v = f
    · rw [vf] at v0'; linarith
    rcases S.all v ve vf with e1 | e1 | e1 | e1
    · rw [e1] at v0'; linarith
    · rw [e1] at v0'; linarith
    · exact vh e1
    · rw [e1] at v0'; linarith
  · rcases S.pair.ho with h1 | h1
    · exact right v' (by rw [h1]; linarith) l2
    · exact right v (by rw [h1]; linarith) l1

/-- `g` sees somebody off the circle, or it is off it. -/
theorem notFull (hp : Function.Injective p) (hC : OnCirc (p e) (p f) (p g)) (hv : ∀ v, v ≠ e → v ≠ f → v ≠ g → SeesOpaque p g v → OnCirc (p e) (p f) (p v)) : False := by
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  have onH := hv h S.bi.1 S.bi.2 S.ab.symm (S.gh hp)
  have ok : ¬ InDisc (p e) (p f) (p k) := by
    rcases S.two with h1 | h1 | h1
    · exact absurd (le_of_eq hC) h1
    · exact absurd (le_of_eq onH) h1
    · exact h1
  have tk := S.tk ok
  have nz : ¬ SeesOpaque p g z := fun h => S.out (le_of_eq (hv z S.zi.1 S.zi.2 S.az.symm h))
  have nk : ¬ SeesOpaque p g k := fun h => ok (le_of_eq (hv k S.ci.1 S.ci.2 S.ac.symm h))
  have who : ∀ v, v ≠ e → v ≠ f → v ≠ g → SeesOpaque p g v → v = h := fun v ve vf vg sv => by
    rcases S.all v ve vf with e1 | e1 | e1 | e1
    · exact absurd (e1 ▸ sv) nz
    · exact absurd e1 vg
    · exact e1
    · exact absurd (e1 ▸ sv) nk
  obtain ⟨v, ve, vf, vl, -, B, sv⟩ := S.nearest hp S.ai.1 S.ai.2 nz
  obtain ⟨v', ve', vf', vl', -, B', sv'⟩ := S.nearest hp S.ai.1 S.ai.2 nk
  rw [who v ve vf vl sv] at B
  rw [who v' ve' vf' vl' sv'] at B'
  have t1 := fiveQuiet_between_turn B
  have t2 := fiveQuiet_between_turn B'
  have h1 := (sixGoalInside_line2 (A := p g) (B := p h) (C := p z) (D := p k) (by unfold turn at t1 ⊢; linarith) (by unfold turn at t2 ⊢; linarith) (sixGoalInside_col c3).symm).2
  have h2 := (sixGoalInside_line2 (A := p z) (B := p k) (C := p h) (D := p f) (by unfold turn at h1 ⊢; linarith) (by unfold turn at tk ⊢; linarith) (sixGoalInside_col c1).symm).1
  have h3 := (sixGoalInside_line2 (A := p z) (B := p h) (C := p g) (D := p f) (by unfold turn at t1 ⊢; linarith) h2 (sixGoalInside_col c2)).2
  exact (SixGoalUnseenState.inside hp (le_of_eq hC) (le_of_eq (circ_ends S.pair.lev.symm).2) S.ai.2
    (sixGoalInside_between (o := o) (p := p) (i := g) (l := h) (j := f) (by unfold turn at h3 ⊢; linarith) c3 (S.pair.strict S.bi.1 S.bi.2).1)).2 onH

variable (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1)
include hχ hp hs

/-- **`k` rests or goes to an irrational place of the circle.** -/
theorem moveK : step5 χ n m col τ s p k = p k ∨ (InDisc (p e) (p f) (p k) ∧ SixGoalCircleMove p e f z k (step5 χ n m col τ s p k)) := by
  by_cases hm : step5 χ n m col τ s p k = p k
  · exact Or.inl hm
  by_cases D : InDisc (p e) (p f) (p k)
  · exact Or.inr ⟨D, (sixGoalUnseen_mover hχ hp S.pair hs S.ci.1 S.ci.2 S.cz S.zi S.out (Or.inr (S.kf hp)) (S.kz hp)
      (fun _ => S.toSixGoalInsideBase.swap.noReason S.ci.2 S.ci.1 S.topK) hm).1⟩
  · exact Or.inl (sixGoalSecond_rests hχ hp S.pair hs S.ci.1 S.ci.2 (Or.inr (S.kf hp)) D)

/-- **`h` rests or goes to an irrational place of the circle.** -/
theorem moveH : step5 χ n m col τ s p h = p h ∨ (InDisc (p e) (p f) (p h) ∧ SixGoalCircleMove p e f z h (step5 χ n m col τ s p h)) := by
  by_cases hm : step5 χ n m col τ s p h = p h
  · exact Or.inl hm
  by_cases D : InDisc (p e) (p f) (p h)
  · have so : SeesOpaque p h e ∨ SeesOpaque p h f := by
      rcases S.two with h1 | h1 | h1
      · exact sixGoalSecond_end hp S.toSixGoalInsideBase S.bi D S.ai S.az h1
      · exact absurd D h1
      · exact sixGoalSecond_end hp S.toSixGoalInsideBase S.bi D S.ci S.cz h1
    exact Or.inr ⟨D, (sixGoalUnseen_mover hχ hp S.pair hs S.bi.1 S.bi.2 S.bz S.zi S.out so (S.hz hp) S.noReasonH hm).1⟩
  · exact Or.inl (sixGoalSecond_rests hχ hp S.pair hs S.bi.1 S.bi.2 (Or.inl (S.he hp D)) D)

/-- `g` makes no long move. -/
theorem moveG : step5 χ n m col τ s p g = p g ∨ (InDisc (p e) (p f) (p g) ∧ FiveQuietMove p e f g (step5 χ n m col τ s p g)) := by
  by_cases hm : step5 χ n m col τ s p g = p g
  · exact Or.inl hm
  rcases sixGoalUnseen_kind hχ hp S.pair hs S.ai.1 S.ai.2 (Or.inl (S.ge hp)) hm with ⟨-, -, M⟩ | ⟨h1, h2, -⟩
  · exact Or.inr ⟨M.disc, M⟩
  · exact (S.notFull hp h1 h2).elim

/-- **The state stays in every round in which `z` rests or makes a short step**, or `z` does not move again. -/
theorem step (es : q = step5 χ n m col τ s p) (H : Pair o q e f) (ee : q e = p e) (ef : q f = p f) (out : ¬ InDisc (q e) (q f) (q z)) (zn : SixGoalInsideNear p z (q z)) :
    SixGoalSecondTrack o q e f z g h k ∨ SixGoalSecondDead o q e f z k := by
  have mK := S.moveK (col := col) (τ := τ) hχ hp hs
  have mH := S.moveH (col := col) (τ := τ) hχ hp hs
  have mG := S.moveG (col := col) (τ := τ) hχ hp hs
  rw [← es] at mK mH mG
  have ho := S.pair.ho
  have B : SixGoalInsideBase o q e f z g h k := ⟨H, S.zi, S.ai, S.bi, S.ci, S.all, out, S.az, S.bz, S.cz, S.ab, S.ac, S.bc⟩
  have nK : SixGoalInsideNear p k (q k) := mK.imp id fun h => h.2.short
  have nH : SixGoalInsideNear p h (q h) := mH.imp id fun h => h.2.short
  have nG : SixGoalInsideNear p g (q g) := mG.imp id fun h => h.2.short
  have d1 := sixGoalInside_order ho nK zn S.c1
  have d2 := sixGoalInside_order ho zn nH S.c2
  have d3 := sixGoalInside_order ho nH nG S.c3
  by_cases bad : ¬ InDisc (q e) (q f) (q k) ∧ turn (q f) (q k) (q z) ≠ 0
  · exact Or.inr ⟨h, g, Or.inl ⟨B.ba, bad.1, d1, d2, d2.trans d3, bad.2⟩⟩
  refine Or.inl ⟨B, d1, d2, d3, ?_, fun oh => ?_, ?_, fun ok => by_contra fun t => bad ⟨ok, t⟩⟩
  · rw [ee, ef]
    rcases S.two with h1 | h1 | h1
    · left; rw [mG.resolve_right fun h => h1 h.1]; exact h1
    · right; left; rw [mH.resolve_right fun h => h1 h.1]; exact h1
    · right; right; rw [mK.resolve_right fun h => h1 h.1]; exact h1
  · rw [ee, ef] at oh
    have h1 := mH.resolve_right fun h => oh (le_of_eq h.2.circ)
    rw [h1] at oh
    rw [ee, h1]
    rcases mG with h2 | ⟨-, M⟩
    · rw [h2]; exact S.th oh
    · intro t
      exact M.off e h S.ai.1.symm S.ab.symm S.bi.1.symm (S.ge hp) (S.gh hp) (by unfold turn at t ⊢; linarith)
  · rw [ee, ef]
    rcases mH with h1 | ⟨-, M⟩
    · rw [h1]
      rcases S.lv with h2 | h2
      · exact Or.inl h2
      · right
        rcases mG with h3 | ⟨-, M⟩
        · rw [h3]; exact h2
        · exact M.lev h S.ab.symm (S.gh hp)
    · exact Or.inl M.circ

/-- **A move of `g` while `h` hides `e` from `z`** ends at an irrational place of the circle; and it starts at none, or `k` is outside and `g` is not level with it afterwards. -/
theorem irrG (te : turn (p e) (p h) (p z) = 0) : step5 χ n m col τ s p g = p g ∨
    ((OnCirc (p e) (p f) (step5 χ n m col τ s p g) ∧ ¬ FiveSingleBlindRat (p e) (p f) (step5 χ n m col τ s p g)) ∧
      (¬ SixGoalCircleIrr p e f g ∨ (¬ InDisc (p e) (p f) (p k) ∧ p k 1 ≠ step5 χ n m col τ s p g 1))) := by
  by_cases hm : step5 χ n m col τ s p g = p g
  · exact Or.inl hm
  right
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  have nr := S.noReason S.ai.1 S.ai.2 S.topG
  obtain ⟨ce, cf⟩ := circ_ends S.pair.lev.symm
  have eh0 : p e 0 ≠ p h 0 := (sixGoalInside_col (S.pair.strict S.bi.1 S.bi.2).2).symm
  have ez0 : p e 0 ≠ p z 0 := (sixGoalInside_col (S.pair.strict S.zi.1 S.zi.2).2).symm
  by_cases sz : SeesOpaque p g z
  · obtain ⟨M, -⟩ := sixGoalUnseen_mover hχ hp S.pair hs S.ai.1 S.ai.2 S.az S.zi S.out (Or.inl (S.ge hp)) sz (fun _ => nr) hm
    refine ⟨⟨M.circ, M.irr⟩, or_iff_not_imp_left.2 fun hI => ?_⟩
    obtain ⟨u, ug, su, uo, ut⟩ := M.block (not_not.1 hI)
    have onG := (not_not.1 hI).1
    have ue : u ≠ e := fun h => uo (by rw [h]; exact le_of_eq ce)
    have uf : u ≠ f := fun h => uo (by rw [h]; exact le_of_eq cf)
    have t : turn (p e) (p u) (p g) = 0 := ut.resolve_right fun t =>
      uo (SixGoalUnseenState.inside hp (le_of_eq onG) (le_of_eq cf) S.ai.2
        (sixGoalInside_between (o := o) (p := p) (i := g) (l := u) (j := f) (by unfold turn at t ⊢; linarith) (S.topG u ue uf ug) (S.pair.strict ue uf).1)).1
    rcases S.all u ue uf with e1 | e1 | e1 | e1
    · exfalso
      rw [e1] at t
      have := (sixGoalInside_line2 t (show turn (p e) (p z) (p h) = 0 by unfold turn at te ⊢; linarith) ez0).2
      exact sixGoalCircle_hides S.ab.symm S.bz (sixGoalInside_between (o := o) (p := p) (i := g) (l := h) (j := z) (by unfold turn at this ⊢; linarith) c3 c2) sz
    · exact absurd e1 ug
    · exfalso
      rw [e1] at t uo
      exact S.th uo (by unfold turn at t ⊢; linarith)
    · rw [e1] at uo su
      exact ⟨uo, M.lev k S.ac.symm su⟩
  · obtain ⟨v, ve, vf, v1, v2, Bt, -⟩ := S.nearest hp S.ai.1 S.ai.2 sz
    have hc := (sixGoalCircle_betweenCol (o := -o) Bt (by linarith)).2
    have vh : v = h := by
      rcases S.all v ve vf with e1 | e1 | e1 | e1
      · exact absurd e1 v2
      · exact absurd e1 v1
      · exact e1
      · rw [e1] at hc; linarith
    rw [vh] at Bt
    have t := fiveQuiet_between_turn Bt
    have t' := (sixGoalInside_line2 (show turn (p z) (p h) (p g) = 0 by unfold turn at t ⊢; linarith) (show turn (p z) (p h) (p e) = 0 by unfold turn at te ⊢; linarith) (sixGoalInside_col c2)).2
    have inH : InDisc (p e) (p f) (p h) := by_contra fun oh => S.th oh (by unfold turn at t' ⊢; linarith)
    have nC : ¬ OnCirc (p e) (p f) (p g) := (SixGoalUnseenState.inside hp inH (le_of_eq ce) S.bi.1 (sixGoalCircle_betweenOf (o := o) t' c3 (S.pair.strict S.ai.1 S.ai.2).2)).2
    have M := ((S.moveG (col := col) (τ := τ) hχ hp hs).resolve_left hm).2
    have hC : OnCirc (p e) (p f) (step5 χ n m col τ s p g) := by
      rcases M.kind with ⟨-, -, h2 | h2⟩ | ⟨h1, -⟩
      exacts [h2, absurd h2.1 nr, absurd h1 nC]
    exact ⟨⟨hC, M.rat hC⟩, Or.inl fun h => nC h.1⟩

/-- **The next move of `z` has the same names.** -/
theorem shape (hm : step5 χ n m col τ s p z ≠ p z) : SixGoalSecondShape o p e f z g h k (step5 χ n m col τ s p z) := by
  have c1 := S.c1; have c2 := S.c2; have c3 := S.c3
  have dn : ∀ v, v ≠ e → v ≠ f → o * p v 0 < o * p z 0 → v = k := fun v ve vf hv => by
    rcases S.all v ve vf with e1 | e1 | e1 | e1
    · rw [e1] at hv; linarith
    · rw [e1] at hv; linarith
    · rw [e1] at hv; linarith
    · exact e1
  rcases sixGoalSecond_shape S.toSixGoalInsideBase hχ hp hs hm with ⟨g', h', k', Q⟩ | ⟨g', h', k', Q⟩
  · have q1 := Q.c1; have q2 := Q.c2; have q3 := Q.c3
    have e3 := dn k' Q.ci.1 Q.ci.2 q1
    have e1 : g' = g := by
      by_contra ng
      have h1 := S.topG g' Q.ai.1 Q.ai.2 ng
      rcases S.all g' Q.ai.1 Q.ai.2 with e4 | e4 | e4 | e4
      · rw [e4] at q3; linarith
      · exact ng e4
      · rw [e4] at q3
        rcases S.all h' Q.bi.1 Q.bi.2 with e5 | e5 | e5 | e5
        · rw [e5] at q2; linarith
        · rw [e5] at q3; linarith
        · rw [e5] at q3; linarith
        · rw [e5] at q2; linarith
      · rw [e4] at q3; linarith
    have e2 : h' = h := by
      rcases S.all h' Q.bi.1 Q.bi.2 with e5 | e5 | e5 | e5
      · rw [e5] at q2; linarith
      · rw [e5, e1] at q3; linarith
      · exact e5
      · rw [e5] at q2; linarith
    rw [e1, e2, e3] at Q
    exact Q
  · exfalso
    have q2 := Q.c2; have q3 := Q.c3
    exact Q.ab ((dn g' Q.ai.2 Q.ai.1 (by linarith)).trans (dn h' Q.bi.2 Q.bi.1 (by linarith)).symm)

end SixGoalSecondTrack

/-- **The number that falls from one move of `z` to the next**; it is at most 3. -/
def sixGoalSecondBill (p : Config n) (e f z g k : Fin n) : ℕ := 2 * sixGoalInsideOpen p e f g + if OnCirc (p g) (p k) (p z) then 1 else 0

theorem sixGoalSecond_bill3 : sixGoalSecondBill p e f z g k ≤ 3 := by
  have := sixGoalInside_open1 (p := p) (e := e) (f := f) (j := g)
  unfold sixGoalSecondBill; split_ifs <;> omega

/-- **From one move of `z` to the next the number falls**: `p` the places in the round of a move, `p1` one round later, `q` in the round of the next move. -/
theorem sixGoalSecond_drop {p1 : Config n} (S : SixGoalSecondTrack o p e f z g h k) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (es : p1 = step5 χ n m col τ s p)
    (hm : p1 z ≠ p z) (Q0 : SixGoalSecondShape o p e f z g h k (p1 z)) (Q : SixGoalSecondShape o q e f z g h k y') (ee : q e = p e) (ef : q f = p f) (e1 : p1 e = p e) (f1 : p1 f = p f)
    (zz : q z = p1 z) (kk : q k = p1 k) (gg : q g = p1 g ∨ (¬ SixGoalCircleIrr p1 e f g ∧ SixGoalCircleIrr q e f g)) : sixGoalSecondBill q e f z g k < sixGoalSecondBill p e f z g k := by
  have mK := S.moveK (col := col) (τ := τ) hχ hp hs
  have mG := S.irrG (col := col) (τ := τ) hχ hp hs Q0.te
  rw [← es] at mK mG
  have lvQ := Q.lev
  by_cases same : q g = p g
  · have k1 : p1 k = p k := mK.resolve_right fun ⟨_, M⟩ => M.lev g S.ac Q0.kg (by rw [← kk, ← lvQ, same])
    have sk : q k = p k := kk.trans k1
    unfold sixGoalSecondBill
    rw [sixGoalInside_openEq same ee ef, same, sk]
    have low : ¬ ∃ v, v ≠ z ∧ SeesOpaque p z v ∧ p v 1 ≤ p z 1 := fun ⟨v, v1, _, v3⟩ => absurd (Q0.lowest v1) (not_lt.2 v3)
    have lowQ : ¬ ∃ v, v ≠ z ∧ SeesOpaque q z v ∧ q v 1 ≤ q z 1 := fun ⟨v, v1, _, v3⟩ => absurd (Q.lowest v1) (not_lt.2 v3)
    have on : OnCirc (p g) (p k) (p z) := by
      by_contra off
      have on' := (Q0.go.down off).resolve_right low
      have irr := Q0.go.irr on'
      have G := Q.go.rat
      rw [same, sk, zz] at G
      exact irr ((G on').resolve_right (by rw [← zz]; exact lowQ))
    have off : ¬ OnCirc (p g) (p k) (q z) := fun hO => by
      have lk : p f 1 ≠ p k 1 := by have := S.pair.low k S.ci.1 S.ci.2; rw [S.pair.lev]; exact this.ne'
      have tQ := Q.tf
      rw [ef, sk] at tQ
      have l1 := Q0.zl; have l2 := Q0.hl; have l3 := Q.zl; have l4 := Q.hl
      rw [same] at l4
      exact hm (zz.symm.trans (sixGoalInside_second Q0.lev lk hO on (by linarith) (by linarith) tQ Q0.tf))
    rw [ite_eq_left on, ite_eq_right off]
    omega
  · have irrQ : q g = p1 g → OnCirc (p e) (p f) (p1 g) ∧ ¬ FiveSingleBlindRat (p e) (p f) (p1 g) → SixGoalCircleIrr q e f g := fun h1 h2 => by
      unfold SixGoalCircleIrr; rw [h1, ee, ef]; exact h2
    have key : ¬ SixGoalCircleIrr p e f g ∧ SixGoalCircleIrr q e f g := by
      rcases mG with g1 | ⟨g1, g2⟩
      · obtain ⟨h1, h2⟩ := gg.resolve_left fun h => same (h.trans g1)
        refine ⟨fun h => h1 ?_, h2⟩
        unfold SixGoalCircleIrr at h ⊢; rw [g1, e1, f1]; exact h
      · have h1 : q g = p1 g := gg.resolve_right fun h => h.1 (by unfold SixGoalCircleIrr; rw [e1, f1]; exact g1)
        refine ⟨g2.resolve_right fun ⟨ok, h2⟩ => h2 ?_, irrQ h1 g1⟩
        rw [← h1, lvQ, kk, mK.resolve_right fun h => ok h.1]
    unfold sixGoalSecondBill
    rw [sixGoalInside_openN key.1, sixGoalInside_open0 key.2]
    split_ifs <;> omega

end Track

/-! ## The count -/

section Count

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {χ : Choice} {o : ℝ} {y' : P} {a b e f g h i j k z : Fin n} {u v T r t t' : ℕ}

/-- **While `z` rests the state stays**, or `z` does not move again, for every choice. -/
theorem sixGoalSecond_track (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (W : SixGoalInsideWindow o c e f z u T) (ut : u ≤ t) (S : SixGoalSecondTrack o (c t) e f z g h k ∨ SixGoalSecondDead o (c t) e f z k) :
    ∀ r, t ≤ r → r < T → (∀ x, t ≤ x → x < r → c (x + 1) z = c x z) → (∀ x, t ≤ x → x ≤ r → SixGoalSecondTrack o (c x) e f z g h k) ∨ SixGoalSecondDead o (c r) e f z k := by
  intro r h1
  induction r, h1 using Nat.le_induction with
  | base =>
    intro _ _
    refine S.imp (fun S x x1 x2 => ?_) id
    obtain rfl : x = t := by omega
    exact S
  | succ r h1 ih =>
    intro h2 rest
    obtain ⟨s, R⟩ := W.round hr (by omega) h2 (rest r h1 (by omega))
    rcases ih (by omega) fun x x1 x2 => rest x x1 (by omega) with A | D
    · rcases (A r h1 le_rfl).step hχ R.hp R.hs R.es R.pair R.ee R.ef (W.out (r + 1) (by omega) h2) (Or.inl R.zz) with S' | D
      · left
        intro x x1 x2
        rcases x2.eq_or_lt with rfl | x3
        · exact S'
        · exact A x x1 (by omega)
      · exact Or.inr D
    · exact Or.inr (D.next hχ R)

/-- **Backwards from the next move of `z`** in the round `t'`: `h` and `k` rested; `g` rested, or it went from no irrational place of the circle to one. -/
theorem sixGoalSecond_back (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (W : SixGoalInsideWindow o c e f z u T) (ut : u ≤ t) (tT : t' < T) (rest : ∀ x, t ≤ x → x < t' → c (x + 1) z = c x z)
    (A : ∀ x, t ≤ x → x ≤ t' → SixGoalSecondTrack o (c x) e f z g h k) (Q : SixGoalSecondShape o (c t') e f z g h k y') :
    ∀ d r, r + d = t' → t ≤ r → c t' z = c r z ∧ c t' k = c r k ∧ c t' h = c r h ∧ (c t' g = c r g ∨ (¬ SixGoalCircleIrr (c r) e f g ∧ SixGoalCircleIrr (c t') e f g)) := by
  intro d
  induction d with
  | zero =>
    intro r h1 _
    obtain rfl : r = t' := by omega
    exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
  | succ d ih =>
    intro r h1 h2
    obtain ⟨b4, b5, b6, b7⟩ := ih (r + 1) (by omega) (by omega)
    obtain ⟨s, R⟩ := W.round hr (by omega) (by omega) (rest r h2 (by omega))
    have S := A r h2 (by omega)
    have e1 : c t' e = c r e := (W.re t' (by omega) tT).trans (W.re r (by omega) (by omega)).symm
    have f1 : c t' f = c r f := (W.rf' t' (by omega) tT).trans (W.rf' r (by omega) (by omega)).symm
    have mK := S.moveK (col := col) (τ := σ r) hχ R.hp R.hs
    have mH := S.moveH (col := col) (τ := σ r) hχ R.hp R.hs
    rw [← R.es] at mK mH
    have tf := Q.tf
    have te := Q.te
    rw [f1, b5, b4, R.zz] at tf
    rw [e1, b6, b4, R.zz] at te
    have kk : c (r + 1) k = c r k := mK.resolve_right fun ⟨_, M⟩ => M.off f z S.ci.2.symm S.cz.symm S.zi.2.symm M.sf M.sz (by unfold turn at tf ⊢; linarith)
    have hh : c (r + 1) h = c r h := mH.resolve_right fun ⟨_, M⟩ => M.off e z S.bi.1.symm S.bz.symm S.zi.1.symm M.se M.sz (by unfold turn at te ⊢; linarith)
    rw [hh] at te
    refine ⟨b4.trans R.zz, b5.trans kk, b6.trans hh, ?_⟩
    have mG := S.irrG (col := col) (τ := σ r) hχ R.hp R.hs te
    rw [← R.es] at mG
    rcases mG with g1 | ⟨g1, g2⟩
    · rcases b7 with b7 | ⟨b7, b8⟩
      · exact Or.inl (b7.trans g1)
      · refine Or.inr ⟨fun h => b7 ?_, b8⟩
        unfold SixGoalCircleIrr at h ⊢; rw [R.ee, R.ef, g1]; exact h
    · have b8 : c t' g = c (r + 1) g := b7.resolve_right fun h => h.1 (by unfold SixGoalCircleIrr; rw [R.ee, R.ef]; exact g1)
      refine Or.inr ⟨g2.resolve_right fun h => h.2 ?_, by unfold SixGoalCircleIrr; rw [b8, e1, f1]; exact g1⟩
      rw [← b8, Q.lev, b5, kk]

/-- **After a move of `z` whose number is at most `N` it moves at most `N` times**, for every choice. -/
theorem sixGoalSecond_count (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (W : SixGoalInsideWindow o c e f z u T) :
    ∀ N t, u ≤ t → t < T → c (t + 1) z ≠ c t z → SixGoalSecondTrack o (c t) e f z g h k → SixGoalSecondShape o (c t) e f z g h k (c (t + 1) z) → sixGoalSecondBill (c t) e f z g k ≤ N →
      (sixGoalCircleSteps c z (t + 1) T).card ≤ N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro t ut tT hm S Q0 hN
    obtain ⟨w, hw⟩ : ∃ w, w = (sixGoalCircleSteps c z (t + 1) T).card := ⟨_, rfl⟩
    rw [← hw]
    rcases w with _ | w
    · omega
    obtain ⟨t', a1, a2, a3, a4, a5⟩ := sixGoalCircle_first (w := w) hw.le
    have rest : ∀ x, t + 1 ≤ x → x < t' → c (x + 1) z = c x z := fun x x1 x2 => (a4 (x + 1) (by omega) (by omega)).trans (a4 x x1 (by omega)).symm
    obtain ⟨s, hs, es⟩ := hr.step t
    have E1 := (W.re (t + 1) (by omega) (by omega)).trans (W.re t ut tT).symm
    have F1 := (W.rf' (t + 1) (by omega) (by omega)).trans (W.rf' t ut tT).symm
    have land := S.step hχ (hr.inj t) hs es (W.pair (t + 1) (by omega) (by omega)) E1 F1 (W.out (t + 1) (by omega) (by omega)) (Or.inr Q0.go.short)
    obtain ⟨s', hs', es'⟩ := hr.step t'
    have a3' := a3
    rw [es'] at a3'
    have A := (sixGoalSecond_track hχ hr W (by omega) land t' a1 a2 rest).resolve_right fun D => a3' (D.rest hχ (hr.inj t') hs')
    have S' := A t' a1 le_rfl
    have Q := S'.shape hχ (hr.inj t') hs' a3'
    rw [← es'] at Q
    obtain ⟨b4, b5, -, b7⟩ := sixGoalSecond_back hχ hr W (by omega) a2 rest A Q (t' - (t + 1)) (t + 1) (by omega) le_rfl
    have lt := sixGoalSecond_drop S hχ (hr.inj t) hs es hm Q0 Q ((W.re t' (by omega) a2).trans (W.re t ut tT).symm) ((W.rf' t' (by omega) a2).trans (W.rf' t ut tT).symm) E1 F1 b4 b5 b7
    have := ih _ (lt.trans_le hN) t' (by omega) a2 a3 S' Q le_rfl
    omega

/-- **At most four moves with a second robot outside**, for every choice and with nothing asked of what the others see: four robots between the ends of a `Pair` (six robots: `sixGoalInside_card`); the ends
rest and `z` is outside their disc in the rounds from `u` to before `T`; in the round `u` `z` moves and another robot between the ends is outside the disc.  Then `z` moves in at most four of these rounds. -/
theorem sixGoalSecond_four (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (hz : z ∈ fiveQuietInner a b) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r < T → c r a = c u a ∧ c r b = c u b) (out : ∀ r, u ≤ r → r < T → ¬ InDisc (c r a) (c r b) (c r z)) (hm : c (u + 1) z ≠ c u z)
    (sec : ∃ j ∈ fiveQuietInner a b, j ≠ z ∧ ¬ InDisc (c u a) (c u b) (c u j)) : (sixGoalCircleSteps c z u T).card ≤ 4 := by
  rcases le_or_gt T u with uT | uT
  · have : sixGoalCircleSteps c z u T = ∅ := by unfold sixGoalCircleSteps; rw [Finset.Ico_eq_empty (by omega)]; rfl
    rw [this]; simp
  have W : SixGoalInsideWindow (-1) c a b z u T := ⟨sixGoalUnseen_pairs hχ hr H rest, fun r h1 h2 => (rest r h1 h2).1, fun r h1 h2 => (rest r h1 h2).2, out⟩
  obtain ⟨x, y, w, B⟩ := sixGoalInside_base four hz H (out u le_rfl uT)
  obtain ⟨j, hj, jz, jo⟩ := sec
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  obtain ⟨s, hs, es⟩ := hr.step u
  have hm' := hm
  rw [es] at hm'
  rw [sixGoalInside_steps uT hm]
  rcases sixGoalSecond_shape B hχ (hr.inj u) hs hm' with ⟨g, h, k, Q⟩ | ⟨g, h, k, Q⟩ <;> rw [← es] at Q
  · have := sixGoalSecond_count hχ hr W 3 u le_rfl uT hm (Q.track (by
      rcases (Q.all j ja jb).resolve_left jz with e1 | e1 | e1 <;> rw [e1] at jo
      exacts [Or.inl jo, Or.inr (Or.inl jo), Or.inr (Or.inr jo)])) Q sixGoalSecond_bill3
    omega
  · have jo' : ¬ InDisc (c u b) (c u a) (c u j) := fun h => jo ((fiveQuiet_disc_swap H.lev.symm).2 h)
    have := sixGoalSecond_count hχ hr W.swap 3 u le_rfl uT hm (Q.track (by
      rcases (Q.all j jb ja).resolve_left jz with e1 | e1 | e1 <;> rw [e1] at jo'
      exacts [Or.inl jo', Or.inr (Or.inl jo'), Or.inr (Or.inr jo')])) Q sixGoalSecond_bill3
    omega

/-- **The rounds in which `z` moves while a second robot between the ends is outside are at most four**, in any window in which the ends rest and `z` is outside, for every choice. -/
theorem sixGoalSecond_rounds (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (hz : z ∈ fiveQuietInner a b) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r < T → c r a = c u a ∧ c r b = c u b) (out : ∀ r, u ≤ r → r < T → ¬ InDisc (c r a) (c r b) (c r z)) : (sixGoalInsideSecond c a b z u T).card ≤ 4 := by
  rcases (sixGoalInsideSecond c a b z u T).eq_empty_or_nonempty with h0 | h0
  · rw [h0]; simp
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image _ (fun r => r) h0
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
  obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
  obtain ⟨h5, h6⟩ := Finset.mem_Ico.1 h3
  refine (Finset.card_le_card (t := sixGoalCircleSteps c z t T) fun r hr' => ?_).trans
    (sixGoalSecond_four hχ hr four hz (sixGoalUnseen_pairs hχ hr H rest t h5 h6)
      (fun r a1 a2 => ⟨(rest r (by omega) a2).1.trans (rest t h5 h6).1.symm, (rest r (by omega) a2).2.trans (rest t h5 h6).2.symm⟩) (fun r a1 a2 => out r (by omega) a2) h4 h2)
  have := hmin r hr'
  obtain ⟨r1, r2⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hr').1
  exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨this, (Finset.mem_Ico.1 r1).2⟩, r2⟩

/-- **At most sixteen moves of the robot outside**, for every choice and with nothing asked of the places of the others: four robots between the ends of a `Pair` (six robots: `sixGoalInside_card`); the ends
rest and `z` is outside their disc in the rounds from `u` to before `T`.  Then `z` moves in at most sixteen of these rounds. -/
theorem sixGoalSecond_fewMoves (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (hz : z ∈ fiveQuietInner a b) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → r < T → c r a = c u a ∧ c r b = c u b) (out : ∀ r, u ≤ r → r < T → ¬ InDisc (c r a) (c r b) (c r z)) : (sixGoalCircleSteps c z u T).card ≤ 16 := by
  rcases (sixGoalCircleSteps c z u T).eq_empty_or_nonempty with h0 | h0
  · rw [h0]; simp
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image _ (fun r => r) h0
  obtain ⟨h3, h4⟩ := Finset.mem_filter.1 ht
  obtain ⟨h5, h6⟩ := Finset.mem_Ico.1 h3
  have sub : (sixGoalCircleSteps c z u T).card ≤ (sixGoalCircleSteps c z t T).card := Finset.card_le_card fun r hr' => by
    have := hmin r hr'
    obtain ⟨r1, r2⟩ := Finset.mem_filter.1 hr'
    exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨this, (Finset.mem_Ico.1 r1).2⟩, r2⟩
  have H' := sixGoalUnseen_pairs hχ hr H rest t h5 h6
  have rest' : ∀ r, t ≤ r → r < T → c r a = c t a ∧ c r b = c t b := fun r a1 a2 =>
    ⟨(rest r (by omega) a2).1.trans (rest t h5 h6).1.symm, (rest r (by omega) a2).2.trans (rest t h5 h6).2.symm⟩
  have out' : ∀ r, t ≤ r → r < T → ¬ InDisc (c r a) (c r b) (c r z) := fun r a1 a2 => out r (by omega) a2
  by_cases sec : ∃ j ∈ fiveQuietInner a b, j ≠ z ∧ ¬ InDisc (c t a) (c t b) (c t j)
  · have := sixGoalSecond_four hχ hr four hz H' rest' out' h4 sec
    omega
  · exact sub.trans (sixGoalInside_fewMoves hχ hr four hz H' rest' out' h4 fun j hj jz => by_contra fun hn => sec ⟨j, hj, jz, hn⟩)

/-- **No endless run**: if the ends rest and `z` is outside in all rounds from `u` on, then from some round on `z` rests. -/
theorem sixGoalSecond_restsAtLast (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (four : (fiveQuietInner a b).card = 4) (hz : z ∈ fiveQuietInner a b) (H : Pair (-1) (c u) a b)
    (rest : ∀ r, u ≤ r → c r a = c u a ∧ c r b = c u b) (out : ∀ r, u ≤ r → ¬ InDisc (c r a) (c r b) (c r z)) : ∃ v, u ≤ v ∧ ∀ r, v ≤ r → c (r + 1) z = c r z := by
  by_contra hno
  push Not at hno
  have many : ∀ w, ∃ T, u ≤ T ∧ w ≤ (sixGoalCircleSteps c z u T).card := by
    intro w
    induction w with
    | zero => exact ⟨u, le_rfl, Nat.zero_le _⟩
    | succ w ih =>
      obtain ⟨T, h1, h2⟩ := ih
      obtain ⟨r, r1, r2⟩ := hno T h1
      refine ⟨r + 1, by omega, h2.trans_lt (Finset.card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩)⟩
      · obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
        obtain ⟨x3, x4⟩ := Finset.mem_Ico.1 x1
        exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨x3, by omega⟩, x2⟩
      · have := h (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, r2⟩ : r ∈ sixGoalCircleSteps c z u (r + 1))
        have := (Finset.mem_Ico.1 (Finset.mem_filter.1 this).1).2
        omega
  obtain ⟨T, -, hT⟩ := many 17
  have := sixGoalSecond_fewMoves (T := T) hχ hr four hz H (fun r h1 _ => rest r h1) (fun r h1 _ => out r h1)
  omega

end Count

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalSecond
