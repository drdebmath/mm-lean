module

public import MobilityMatters.Survey.Separation.Opaque.FiveEndMoves
public import MobilityMatters.Survey.Separation.Opaque.FiveQuiet
public import MobilityMatters.Survey.Separation.Opaque.FiveSettled

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: five robots, at most one widening from a pair with all robots in the disc

Hub task #7373 (step B of item (3), `Opaque/FiveEndMoves.lean`), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for
[Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; Lemma 3, pp. 18-19).

`Pair (-1) p a b`: `a` (left) and `b` (right) are the two ends, level, all others strictly lower.  The disc is the closed one over the ends.  `Departure`: an end goes inside in this
round.  `WideRound`: an end goes further out in this round.  `Circle`: all robots are on one full semicircle.  `Goal3`: `Circle`, or two colours and a legal last stage.  Any set of
robots may move in one round (SSYNC); two movers in one round are included everywhere here.

**This does not prove `FiveQuietLeaves` or `FiveQuietWides`; both stay OPEN.**  It settles the runs from a pair with nobody outside the disc, as long as no end goes inside before the
first widening.

| source | Lean name | status |
|---|---|---|
| a robot inside goes to the circle, or it sinks by less than a third of the distance to the robots of its column and to all other columns | `fiveSettledRun_drop` | PROVED, hypotheses: `Chooser χ`, distinct places, `Pair`, it sees an end, is not on the circle and moves |
| the program makes only the moves of `FiveSettled.FiveSettledMv` | `fiveSettledRun_mv` | PROVED, hypotheses: `FiveSettledRunState`, not `Circle`, `Chooser χ`, distinct places, at most three robots between the ends |
| the state after a widening | `FiveSettledRunState` | DEFINED |
| **this state stays and the ends rest until `Circle`** | `fiveSettledRun_next`, `fiveSettledRun_stay` | PROVED, hypotheses: `Chooser χ`, `Run`, at most three robots between the ends, not `Circle` before |
| from this state at most 453 epochs to `Goal3` | `fiveSettledRun_epochs` | PROVED, the same hypotheses |
| every robot is less deep than the bounds that a landing has | `FiveSettledRunSoft` | DEFINED; it holds if all are in the disc: `fiveSettledRun_soft` |
| from there an end goes further out into the state above, or both ends rest and this stays | `fiveSettledRun_wide` | PROVED, hypotheses: `Chooser χ`, `Run`, no `Departure` in this round |
| **five robots: at most one round with a widening** | `fiveSettledRun_once` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 5`, a pair with nobody outside the disc at the start, no `Circle` and no `Departure` in these rounds |
| **five robots: at most 907 epochs to `Goal3`** | `fiveSettledRun_goal` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 5`, a pair with nobody outside the disc at the start, no `Departure` before `Goal3` |
| `FiveQuietLeaves`, `FiveQuietWides`; Theorem 1, pp. 17-23 | no name here | OPEN |

What is left: pairs with a robot outside the disc that is deeper than a landing, an end that goes inside before the first widening, and starts with more robots on the highest level.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveSettledRun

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
open MobilityMatters.Survey.Separation.Opaque.FiveQuiet
open MobilityMatters.Survey.Separation.Opaque.FiveEndMoves
open MobilityMatters.Survey.Separation.Opaque.FiveSettled

noncomputable section

open Classical

/-! ## How far a robot inside goes down -/

section Drop

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {e f j : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

theorem fiveSettledRun_frame {a b z : P} {V : Finset (P × Fin m)} (hχ : Chooser χ) (hl : a 1 = b 1) (hab : a 0 < b 0) (ha : a ∈ V.image Prod.fst) (hb : b ∈ V.image Prod.fst)
    (hz : z ∉ V.image Prod.fst) (hlt : z 1 < a 1) (hC : ¬ OnCirc a b z) (hne : midRule5By χ a b z V (V.image Prod.fst) ≠ z) :
    (OnCirc a b (midRule5By χ a b z V (V.image Prod.fst)) ∧ ¬ FiveQuietWhy z (V.image Prod.fst)) ∨
      (FiveQuietWhy z (V.image Prod.fst) ∧
        z 1 - min (near z (V.image Prod.fst)) (horiz z (V.image Prod.fst)) / 3 < midRule5By χ a b z V (V.image Prod.fst) 1) := by
  have hc : ∃ q ∈ V.image Prod.fst, q 0 ≠ z 0 := by
    by_cases h : a 0 = z 0
    · exact ⟨b, hb, fun h' => by linarith⟩
    · exact ⟨a, ha, h⟩
  unfold midRule5By at hne ⊢
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne] at hne ⊢
  by_cases c1 : a 1 < z 1 ∨ ∃ q, Above a b (V.image Prod.fst) q
  · rw [ite_eq_left c1] at hne; exact absurd rfl hne
  rw [ite_eq_right c1, ite_eq_right hC] at hne ⊢
  unfold looseRule5By at hne ⊢
  by_cases d1 : InDisc a b z
  swap
  · rw [ite_eq_left d1] at hne; exact absurd rfl hne
  rw [ite_eq_right (not_not.2 d1)] at hne ⊢
  split_ifs at hne ⊢ with d2 d3
  · exact absurd rfl hne
  · exact Or.inr ⟨d3, (sink_low (a := a) (b := b) hχ hc hz).2⟩
  · exact Or.inl ⟨(down_low hχ hc hab d1 hC hlt).1, d3⟩

/-- **A robot inside goes to the circle, or it sinks**: then by less than a third of the distance to each robot in sight in its column and to every other column. -/
theorem fiveSettledRun_drop (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f)
    (so : SeesOpaque p j e ∨ SeesOpaque p j f) (hC : ¬ OnCirc (p e) (p f) (p j)) (hj : step5 χ n m col τ s p j ≠ p j) :
    (OnCirc (p e) (p f) (step5 χ n m col τ s p j) ∧ ¬ FiveQuietReason p j) ∨
      (FiveQuietReason p j ∧ (∀ v, v ≠ j → SeesOpaque p j v → p v 0 = p j 0 → 3 * (p j 1 - step5 χ n m col τ s p j 1) < |p v 1 - p j 1|) ∧
        ∀ r, p r 0 ≠ p j 0 → 3 * (p j 1 - step5 χ n m col τ s p j 1) < |p r 0 - p j 0|) := by
  have hσ : j ∈ τ := by by_contra h; exact hj (ite_eq_right h)
  obtain ⟨se, sf, -, -⟩ := (pair_mid (m := m) (col := col) (τ := τ) hχ hp H hs je jf so).resolve_left hj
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
  have mem : ∀ i, i ≠ j → SeesOpaque p j i → fl (s j) p i ∈ (globalView col (fl (s j) p) j).image Prod.fst := fun i h h' => mem_vis.2 ⟨i, h, (sv i).2 h', rfl⟩
  have s0 : s j ≠ 0 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have sabs : |s j| = 1 := by rcases hs j with h | h <;> rw [h] <;> norm_num
  have M := fiveSettledRun_frame (V := globalView col (fl (s j) p) j) hχ B.level B.lt (mem a ja.symm sa) (mem b jb.symm sb) (own_not hq) (low j ja jb)
    (fun h => hC ((cv _).1 h)) (by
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
  rcases M with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨(cv _).1 h1, fun h => h2 (why.2 h)⟩
  · have k1 := min_le_left (near (fl (s j) p j) ((globalView col (fl (s j) p) j).image Prod.fst)) (horiz (fl (s j) p j) ((globalView col (fl (s j) p) j).image Prod.fst))
    have k2 := min_le_right (near (fl (s j) p j) ((globalView col (fl (s j) p) j).image Prod.fst)) (horiz (fl (s j) p j) ((globalView col (fl (s j) p) j).image Prod.fst))
    simp only [flip_one'] at h2
    refine Or.inr ⟨why.1 h1, fun v vj sv' v0 => ?_, fun r hr' => ?_⟩
    · have h3 := fiveQuiet_near (z := fl (s j) p j) (mem v vj sv') (by simp only [flip_zero', v0])
      simp only [flip_one'] at h3
      linarith
    · have h3 := FiveDistinct.horiz_all (col := col) hq (i := j) (r := r) (by simp only [flip_zero']; exact fun h => hr' (mul_left_cancel₀ s0 h))
      simp only [flip_zero', ← mul_sub, abs_mul, sabs, one_mul] at h3
      linarith

variable {a b : Fin n}

theorem fiveSettledRun_right (H : Pair (-1) p a b) : Pair 1 p b a := by
  have := fiveEndMoves_swap H
  rwa [neg_neg] at this

/-- A robot inside that moves does not come nearer to an end than a third of the way, unless it moves away from it. -/
theorem fiveSettledRun_inward (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (hj : j ∈ fiveQuietInner a b)
    (sa : SeesOpaque p j a) (hC : ¬ OnCirc (p a) (p b) (p j)) (hm : step5 χ n m col τ s p j ≠ p j) :
    (p j 0 ≤ step5 χ n m col τ s p j 0 ∨ (p b 0 - p a 0) / 3 ≤ step5 χ n m col τ s p j 0 - p a 0) ∧
      (step5 χ n m col τ s p j 0 ≤ p j 0 ∨ (p b 0 - p a 0) / 3 ≤ p b 0 - step5 χ n m col τ s p j 0) := by
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  have hab := fiveQuiet_lt H
  constructor
  · obtain ⟨-, -, -, h⟩ := (pair_mid (m := m) (col := col) (τ := τ) hχ hp H hs ja jb (Or.inl sa)).resolve_left hm
    rcases h with h | h | h
    · exact absurd ((onCirc_iff hab).2 h) hC
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · obtain ⟨-, -, -, h⟩ := (pair_mid (m := m) (col := col) (τ := τ) hχ hp (fiveSettledRun_right H) hs jb ja (Or.inr sa)).resolve_left hm
    rcases h with h | h | h
    · refine absurd ((onCirc_iff hab).2 ?_) hC
      unfold Rim at h
      rw [H.lev] at h
      linarith
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- **A robot that sees neither end and moves**, with the way it is hidden: `u` and `w` are at the same part `t` of the ways to the two ends. -/
structure FiveSettledRunBlind (p : Config n) (a b j u w : Fin n) (t : ℝ) (x : P) : Prop where
  hu : u ∈ fiveQuietInner a b
  hw : w ∈ fiveQuietInner a b
  t0 : 0 < t
  t1 : t < 1
  u0 : p u 0 = p j 0 + t * (p a 0 - p j 0)
  u1 : p u 1 = p j 1 + t * (p a 1 - p j 1)
  w0 : p w 0 = p j 0 + t * (p b 0 - p j 0)
  w1 : p w 1 = p u 1
  nu : ¬ OnCirc (p a) (p b) (p u)
  nw : ¬ OnCirc (p a) (p b) (p w)
  low : x 1 < p u 1
  small : InDisc (p u) (p w) x
  land : InDisc (p a) (p b) x ∧ ¬ OnCirc (p a) (p b) x

theorem fiveSettledRun_blind (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p a b) (few : (fiveQuietInner a b).card ≤ 3) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hj : j ∈ fiveQuietInner a b) (na : ¬ SeesOpaque p j a) (nb : ¬ SeesOpaque p j b) (hm : step5 χ n m col τ s p j ≠ p j) :
    ∃ u w t, FiveSettledRunBlind p a b j u w t (step5 χ n m col τ s p j) := by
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
  have rt : r = t := by
    have h := lev
    rw [u1, w1, H.lev] at h
    exact (mul_right_cancel₀ (sub_pos.2 jl).ne' (add_left_cancel h)).symm
  have w0' := w0
  rw [rt] at w0
  exact ⟨u', w', t, hu, hw, t0, t1, u0, u1, w0, lev.symm, (seg_in dj (le_of_eq ca) (hp.ne ja) t0 t1 u0 u1).2, (seg_in dj (le_of_eq cb) (hp.ne jb) r0 r1 w0' w1).2, x1, x2,
    (inDisc_iff hab).2 x3.le, fun h => x3.ne ((onCirc_iff hab).1 h)⟩

/-- With all robots in the disc and before the full semicircle, no robot of the circle has only robots of the circle in sight. -/
theorem fiveSettledRun_full {x : P} (hp : Function.Injective p) (H : Pair (-1) p a b) (D : ∀ j ∈ fiveQuietInner a b, InDisc (p a) (p b) (p j)) (nC : ¬ Circle p)
    (hj : j ∈ fiveQuietInner a b) (F : FiveQuietFull p a b j x) : False := by
  have A := fiveQuiet_all hp H D hj F
  refine nC (fiveFourWhole_circle H fun i ia ib => ?_)
  have := (onCirc_iff (fiveQuiet_lt H)).1 (A i (fiveQuiet_inner.2 ⟨ia, ib⟩))
  linarith

end Drop

/-! ## Columns and depths in units of the distance of the ends -/

section Units

variable {a b y z : P}

/-- The column of `y`, with the ends at `0` and `1`. -/
def fiveSettledRunCol (a b y : P) : ℝ := (y 0 - a 0) / (b 0 - a 0)

/-- The depth of `y` below the ends, in units of their distance. -/
def fiveSettledRunDep (a b y : P) : ℝ := (a 1 - y 1) / (b 0 - a 0)

theorem fiveSettledRun_colSub (a b y z : P) : fiveSettledRunCol a b y - fiveSettledRunCol a b z = (y 0 - z 0) / (b 0 - a 0) := by
  unfold fiveSettledRunCol; ring

theorem fiveSettledRun_depSub (a b y z : P) : fiveSettledRunDep a b y - fiveSettledRunDep a b z = (z 1 - y 1) / (b 0 - a 0) := by
  unfold fiveSettledRunDep; ring

theorem fiveSettledRun_colOne (hab : a 0 < b 0) (y : P) : 1 - fiveSettledRunCol a b y = (b 0 - y 0) / (b 0 - a 0) := by
  unfold fiveSettledRunCol
  rw [one_sub_div (sub_pos.2 hab).ne']
  congr 1; ring

theorem fiveSettledRun_colLt (hab : a 0 < b 0) : fiveSettledRunCol a b y < fiveSettledRunCol a b z ↔ y 0 < z 0 := by
  unfold fiveSettledRunCol
  rw [div_lt_div_iff_of_pos_right (sub_pos.2 hab), sub_lt_sub_iff_right]

theorem fiveSettledRun_colEq (hab : a 0 < b 0) : fiveSettledRunCol a b y = fiveSettledRunCol a b z ↔ y 0 = z 0 := by
  unfold fiveSettledRunCol
  rw [div_left_inj' (sub_pos.2 hab).ne', sub_left_inj]

theorem fiveSettledRun_depLt (hab : a 0 < b 0) : fiveSettledRunDep a b y < fiveSettledRunDep a b z ↔ z 1 < y 1 := by
  unfold fiveSettledRunDep
  rw [div_lt_div_iff_of_pos_right (sub_pos.2 hab), sub_lt_sub_iff_left]

theorem fiveSettledRun_depEq (hab : a 0 < b 0) : fiveSettledRunDep a b y = fiveSettledRunDep a b z ↔ y 1 = z 1 := by
  unfold fiveSettledRunDep
  rw [div_left_inj' (sub_pos.2 hab).ne', sub_right_inj]

theorem fiveSettledRun_colAbs (hab : a 0 < b 0) (y z : P) : |fiveSettledRunCol a b y - fiveSettledRunCol a b z| = |y 0 - z 0| / (b 0 - a 0) := by
  rw [fiveSettledRun_colSub, abs_div, abs_of_pos (sub_pos.2 hab)]

theorem fiveSettledRun_colPos (hab : a 0 < b 0) : 0 < fiveSettledRunCol a b y ↔ a 0 < y 0 := by
  unfold fiveSettledRunCol
  rw [div_pos_iff_of_pos_right (sub_pos.2 hab), sub_pos]

theorem fiveSettledRun_colLtOne (hab : a 0 < b 0) : fiveSettledRunCol a b y < 1 ↔ y 0 < b 0 := by
  rw [← sub_pos, fiveSettledRun_colOne hab, div_pos_iff_of_pos_right (sub_pos.2 hab), sub_pos]

theorem fiveSettledRun_depPos (hab : a 0 < b 0) : 0 < fiveSettledRunDep a b y ↔ y 1 < a 1 := by
  unfold fiveSettledRunDep
  rw [div_pos_iff_of_pos_right (sub_pos.2 hab), sub_pos]

theorem fiveSettledRun_prod (hab : a 0 < b 0) (y : P) :
    fiveSettledRunCol a b y * (1 - fiveSettledRunCol a b y) = (y 0 - a 0) * (b 0 - y 0) / (b 0 - a 0) ^ 2 := by
  rw [fiveSettledRun_colOne hab]
  unfold fiveSettledRunCol
  rw [div_mul_div_comm, ← pow_two]

theorem fiveSettledRun_sq (a b y : P) : fiveSettledRunDep a b y ^ 2 = (y 1 - a 1) ^ 2 / (b 0 - a 0) ^ 2 := by
  unfold fiveSettledRunDep
  rw [div_pow, sub_sq_comm]

theorem fiveSettledRun_circ (hab : a 0 < b 0) : OnCirc a b y ↔ fiveSettledRunDep a b y ^ 2 = fiveSettledRunCol a b y * (1 - fiveSettledRunCol a b y) := by
  rw [fiveSettledRun_prod hab, fiveSettledRun_sq, div_left_inj' (pow_pos (sub_pos.2 hab) 2).ne']
  exact onCirc_iff hab

theorem fiveSettledRun_disc (hab : a 0 < b 0) : InDisc a b y ↔ fiveSettledRunDep a b y ^ 2 ≤ fiveSettledRunCol a b y * (1 - fiveSettledRunCol a b y) := by
  rw [fiveSettledRun_prod hab, fiveSettledRun_sq, div_le_div_iff_of_pos_right (pow_pos (sub_pos.2 hab) 2)]
  exact inDisc_iff hab

theorem fiveSettledRun_scale {u v L : ℝ} (hL : 0 < L) (h : 3 * u < v) : 3 * (u / L) < v / L := by
  rw [← mul_div_assoc]; exact div_lt_div_of_pos_right h hL

/-- A place of the disc below its ends is strictly between their columns. -/
theorem fiveSettledRun_between (hab : a 0 < b 0) (hl : y 1 < a 1) (h : InDisc a b y) : a 0 < y 0 ∧ y 0 < b 0 := by
  have h := (inDisc_iff hab).1 h
  have h0 : 0 < (y 1 - a 1) ^ 2 := by nlinarith [mul_pos (sub_pos.2 hl) (sub_pos.2 hl)]
  constructor
  · by_contra h'
    have := mul_nonneg (sub_nonneg.2 (not_lt.1 h')) (show 0 ≤ b 0 - y 0 by linarith [not_lt.1 h'])
    linarith
  · by_contra h'
    have := mul_nonneg (sub_nonneg.2 (not_lt.1 h')) (show 0 ≤ y 0 - a 0 by linarith [not_lt.1 h'])
    linarith

end Units

/-! ## The program makes only the moves of `FiveSettledMv` -/

section State

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {a b j : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {g : Fin 3 → Fin n} {v : Fin 3}

/-- **The state after a widening**: `g` numbers the three robots between the ends, all are in the disc, those on the circle are at no rational place, and the invariant of `FiveSettled` holds. -/
structure FiveSettledRunState (p : Config n) (a b : Fin n) (g : Fin 3 → Fin n) : Prop where
  pair : Pair (-1) p a b
  mem : ∀ v, g v ∈ fiveQuietInner a b
  onto : ∀ j ∈ fiveQuietInner a b, ∃ v, g v = j
  rat : ∀ j ∈ fiveQuietInner a b, OnCirc (p a) (p b) (p j) → ¬ FiveSingleBlindRat (p a) (p b) (p j)
  ok : FiveSettledOk (fun v => fiveSettledRunCol (p a) (p b) (p (g v))) (fun v => fiveSettledRunDep (p a) (p b) (p (g v)))
  inv : FiveSettledInv (fun v => fiveSettledRunCol (p a) (p b) (p (g v))) (fun v => fiveSettledRunDep (p a) (p b) (p (g v)))

theorem FiveSettledRunState.disc (S : FiveSettledRunState p a b g) : ∀ j ∈ fiveQuietInner a b, InDisc (p a) (p b) (p j) := fun j hj => by
  obtain ⟨v, rfl⟩ := S.onto j hj
  exact (fiveSettledRun_disc (fiveQuiet_lt S.pair)).2 (S.ok.disc v)

/-- **The program makes only the moves of `FiveSettledMv`.** -/
theorem fiveSettledRun_mv (hχ : Chooser χ) (hp : Function.Injective p) (few : (fiveQuietInner a b).card ≤ 3) (hs : ∀ i, s i = 1 ∨ s i = -1) (S : FiveSettledRunState p a b g)
    (nC : ¬ Circle p) (v : Fin 3) :
    FiveSettledMv (fun v => fiveSettledRunCol (p a) (p b) (p (g v))) (fun v => fiveSettledRunDep (p a) (p b) (p (g v)))
      (fun v => fiveSettledRunCol (p a) (p b) (step5 χ n m col τ s p (g v))) (fun v => fiveSettledRunDep (p a) (p b) (step5 χ n m col τ s p (g v))) v := by
  have H := S.pair
  have hab := fiveQuiet_lt H
  have hL := sub_pos.2 hab
  have D := S.disc
  have hj := S.mem v
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  obtain ⟨j0, j1⟩ := fiveQuiet_strict H hj
  have jl := fiveQuiet_low H hj
  by_cases hm : step5 χ n m col τ s p (g v) = p (g v)
  · exact .rest (by simp only [hm]) (by simp only [hm])
  by_cases so : SeesOpaque p (g v) a ∨ SeesOpaque p (g v) b
  swap
  · obtain ⟨u, w, t, B⟩ := fiveSettledRun_blind hχ hp H few hs hj (fun h => so (Or.inl h)) (fun h => so (Or.inr h)) hm
    obtain ⟨u', hu⟩ := S.onto u B.hu
    obtain ⟨w', hw⟩ := S.onto w B.hw
    have B := B
    rw [← hu, ← hw] at B
    have u0 : p (g u') 0 < p (g v) 0 := by rw [B.u0]; nlinarith [mul_pos B.t0 (sub_pos.2 j0)]
    have w0 : p (g v) 0 < p (g w') 0 := by rw [B.w0]; nlinarith [mul_pos B.t0 (sub_pos.2 j1)]
    have huw := u0.trans w0
    obtain ⟨x1, x2⟩ := fiveSettledRun_between huw B.low B.small
    have uv : u' ≠ v := fun h => by rw [h] at u0; exact lt_irrefl _ u0
    have wv : w' ≠ v := fun h => by rw [h] at w0; exact lt_irrefl _ w0
    have uw : u' ≠ w' := fun h => by rw [h] at huw; exact lt_irrefl _ huw
    have nu : ¬ FiveSettledRim (fun v => fiveSettledRunCol (p a) (p b) (p (g v))) (fun v => fiveSettledRunDep (p a) (p b) (p (g v))) u' :=
      fun h => B.nu ((fiveSettledRun_circ hab).2 h)
    have nw : ¬ FiveSettledRim (fun v => fiveSettledRunCol (p a) (p b) (p (g v))) (fun v => fiveSettledRunDep (p a) (p b) (p (g v))) w' :=
      fun h => B.nw ((fiveSettledRun_circ hab).2 h)
    refine .blind u' w' (fun h => ?_) nu nw ((fiveSettledRun_colLt hab).2 u0) ((fiveSettledRun_colLt hab).2 w0) ((fiveSettledRun_depEq hab).2 B.w1.symm)
      ((fiveSettledRun_colLt hab).2 x1) ((fiveSettledRun_colLt hab).2 x2) ((fiveSettledRun_depLt hab).2 B.low) ?_ ?_
    · have one := fiveSettledRun_colOne hab (p (g v))
      refine (S.inv.one u' w' v uw uv wv nu nw h).hom t B.t0 B.t1 ?_ ?_ ?_ ?_
      · simp only [fiveSettledRunCol, B.u0]; ring
      · simp only [fiveSettledRunDep, B.u1]; ring
      · show fiveSettledRunCol _ _ _ = _ + t * (1 - fiveSettledRunCol _ _ _)
        rw [one]; simp only [fiveSettledRunCol, B.w0]; ring
      · simp only [fiveSettledRunDep, B.w1, B.u1]; ring
    · simp only [fiveSettledRun_depSub, fiveSettledRun_colSub]
      rw [div_pow, div_mul_div_comm, ← pow_two (p b 0 - p a 0), sub_sq_comm]
      exact div_le_div_of_nonneg_right ((inDisc_iff huw).1 B.small) (sq_nonneg _)
    · exact lt_of_le_of_ne ((fiveSettledRun_disc hab).1 B.land.1) fun h => B.land.2 ((fiveSettledRun_circ hab).2 h)
  by_cases h : OnCirc (p a) (p b) (p (g v)) ∧ ∀ k ∈ fiveQuietInner a b, k ≠ g v → SeesOpaque p (g v) k → OnCirc (p a) (p b) (p k)
  · obtain ⟨sa, sb, -⟩ := (pair_mid (m := m) (col := col) (τ := τ) hχ hp H hs ja jb so).resolve_left hm
    exact (fiveSettledRun_full hp H D nC hj (fiveQuiet_circle hp H hs hj sa sb h.1 h.2 hm)).elim
  obtain ⟨sa, sb, M⟩ := fiveQuiet_move hχ hp H hs ja jb so (fun hC => by
    by_contra h'
    refine h ⟨hC, fun k hk k1 k2 => ?_⟩
    obtain ⟨ka, kb⟩ := fiveQuiet_inner.1 hk
    by_contra h3
    exact h' ⟨k, k1, ka, kb, k2, h3⟩) hm
  obtain ⟨hC, dn, -⟩ := M.kind.resolve_right fun ⟨h1, _, _, h4⟩ => by
    rcases h4 with h4 | ⟨u, -, -, h4, -⟩
    · exact S.rat _ hj h1 h4
    · obtain ⟨ca, cb⟩ := fiveQuiet_onEnds H.lev.symm
      by_cases ua : u = a
      · exact h4 (by rw [ua]; exact le_of_eq ca)
      by_cases ub : u = b
      · exact h4 (by rw [ub]; exact le_of_eq cb)
      exact h4 (D u (fiveQuiet_inner.2 ⟨ua, ub⟩))
  have nr : ¬ FiveSettledRim (fun v => fiveSettledRunCol (p a) (p b) (p (g v))) (fun v => fiveSettledRunDep (p a) (p b) (p (g v))) v :=
    fun h => hC ((fiveSettledRun_circ hab).2 h)
  have sh : FiveSettledShort (fun v => fiveSettledRunCol (p a) (p b) (p (g v))) (fun v => fiveSettledRunCol (p a) (p b) (step5 χ n m col τ s p (g v))) v := by
    refine ⟨fun h => M.ne ((fiveSettledRun_colEq hab).1 h), ?_, ?_, fun i hi => ?_⟩
    · have := M.short a j0.ne
      rw [abs_of_neg (sub_neg.2 j0)] at this
      show 3 * |_ - _| < _
      rw [fiveSettledRun_colAbs hab]
      exact fiveSettledRun_scale hL (by linarith)
    · have := M.short b j1.ne'
      rw [abs_of_pos (sub_pos.2 j1)] at this
      show 3 * |_ - _| < 1 - _
      rw [fiveSettledRun_colAbs hab, fiveSettledRun_colOne hab]
      exact fiveSettledRun_scale hL (by linarith)
    · have := M.short (g i) fun h => hi ((fiveSettledRun_colEq hab).2 h)
      show 3 * |_ - _| < |_ - _|
      rw [fiveSettledRun_colAbs hab, fiveSettledRun_colAbs hab]
      exact fiveSettledRun_scale hL (by linarith)
  have low1 : fiveSettledRunDep (p a) (p b) (p (g v)) < fiveSettledRunDep (p a) (p b) (step5 χ n m col τ s p (g v)) := (fiveSettledRun_depLt hab).2 dn
  rcases fiveSettledRun_drop hχ hp H hs ja jb so hC hm with ⟨hO, nR⟩ | ⟨hR, dc, dh⟩
  · refine .circ nr sh ((fiveSettledRun_circ hab).1 hO) fun k hk => ?_
    by_contra hlt
    have k1 := (fiveSettledRun_depLt hab).1 (not_le.1 hlt)
    have k0 := (fiveSettledRun_colEq hab).1 hk
    by_cases sk : SeesOpaque p (g v) (g k)
    · exact nR (Or.inl ⟨g k, fun h => by rw [h] at k1; exact lt_irrefl _ k1, sk, k0, k1⟩)
    · obtain ⟨l, -, lj, -, ⟨t, t0, -, e0, e1⟩, sl⟩ := fiveQuiet_hider hp H (Or.inl jl) sk
      refine nR (Or.inl ⟨l, lj, sl, by rw [e0, k0]; ring, ?_⟩)
      rw [e1]; nlinarith [mul_pos t0 (sub_pos.2 k1)]
  · obtain ⟨c1, c2⟩ := fiveSettledRun_inward hχ hp H hs hj sa hC hm
    by_cases below : ∃ k ∈ fiveQuietInner a b, p k 0 = p (g v) 0 ∧ p k 1 < p (g v) 1
    · obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image ((fiveQuietInner a b).filter fun k => p k 0 = p (g v) 0 ∧ p k 1 < p (g v) 1) (fun k => p k 1)
        (by obtain ⟨k, h1, h2⟩ := below; exact ⟨k, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
      obtain ⟨hk, k0, k1⟩ := Finset.mem_filter.1 hk
      have kj : k ≠ g v := fun h => by rw [h] at k1; exact lt_irrefl _ k1
      have sk : SeesOpaque p (g v) k := by
        by_contra sk
        obtain ⟨l, hl, -, -, ⟨t, t0, t1, e0, e1⟩, -⟩ := fiveQuiet_hider hp H (Or.inl jl) sk
        have h1 : p l 1 < p (g v) 1 := by rw [e1]; nlinarith [mul_pos t0 (sub_pos.2 k1)]
        have h2 := hmax l (Finset.mem_filter.2 ⟨hl, by rw [e0, k0]; ring, h1⟩)
        simp only [e1] at h2
        nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 k1)]
      obtain ⟨k', rfl⟩ := S.onto k hk
      have h3 := dc _ kj sk k0
      rw [abs_of_neg (sub_neg.2 k1)] at h3
      refine .sink k' nr sh low1 ((fiveSettledRun_colEq hab).2 k0) ((fiveSettledRun_depLt hab).2 k1) ?_ (fun l hl hl' => ?_) ?_ ?_
      · show 3 * (_ - _) ≤ _ - _
        rw [fiveSettledRun_depSub, fiveSettledRun_depSub]
        exact (fiveSettledRun_scale hL (by linarith)).le
      · by_contra hlt
        have := (fiveSettledRun_depLt hab).1 (not_le.1 hlt)
        have h4 := hmax (g l) (Finset.mem_filter.2 ⟨S.mem l, (fiveSettledRun_colEq hab).1 hl, (fiveSettledRun_depLt hab).1 hl'⟩)
        exact absurd this (not_lt.2 h4)
      · rcases c1 with c | c
        · exact Or.inl (div_le_div_of_nonneg_right (by linarith) hL.le)
        · exact Or.inr ((le_div_iff₀ hL).2 (by linarith))
      · rcases c2 with c | c
        · exact Or.inl (div_le_div_of_nonneg_right (by linarith) hL.le)
        · exact Or.inr ((div_le_iff₀ hL).2 (by linarith))
    · rcases fiveQuiet_reason H hj hR with ⟨k, hk, -, -, h1, h2⟩ | ⟨k, hk, l, hl, -, -, k1, l1, k0, l0⟩
      · exact absurd ⟨k, hk, h1, h2⟩ below
      obtain ⟨k', rfl⟩ := S.onto k hk
      obtain ⟨l', rfl⟩ := S.onto l hl
      have h3 := dh _ k0.ne
      have h4 := dh _ l0.ne'
      rw [abs_of_neg (sub_neg.2 k0)] at h3
      rw [abs_of_pos (sub_pos.2 l0)] at h4
      refine .flank k' l' nr sh low1 ((fiveSettledRun_colLt hab).2 k0) ((fiveSettledRun_colLt hab).2 l0) ((fiveSettledRun_depEq hab).2 k1) ((fiveSettledRun_depEq hab).2 l1) ?_ ?_
      · show 3 * (_ - _) ≤ _ - _
        rw [fiveSettledRun_depSub, fiveSettledRun_colSub]
        exact (fiveSettledRun_scale hL (by linarith)).le
      · show 3 * (_ - _) ≤ _ - _
        rw [fiveSettledRun_depSub, fiveSettledRun_colSub]
        exact (fiveSettledRun_scale hL (by linarith)).le

/-- Two level ends with all others strictly between and below them. -/
theorem fiveSettledRun_pair (hab : q a 0 < q b 0) (lev : q b 1 = q a 1) (h : ∀ j ∈ fiveQuietInner a b, q a 0 < q j 0 ∧ q j 0 < q b 0 ∧ q j 1 < q a 1) : Pair (-1) q a b := by
  refine ⟨Or.inr rfl, fun j ja => Or.inl ?_, fun j jb => Or.inl ?_, by linarith, lev, fun j ja jb => (h j (fiveQuiet_inner.2 ⟨ja, jb⟩)).2.2⟩
  · by_cases jb : j = b
    · rw [jb]; linarith
    · linarith [(h j (fiveQuiet_inner.2 ⟨ja, jb⟩)).1]
  · by_cases ja : j = a
    · rw [ja]; linarith
    · linarith [(h j (fiveQuiet_inner.2 ⟨ja, jb⟩)).2.1]

theorem fiveSettledRun_noOver (H : Pair (-1) p a b) : ¬ Over p a ∧ ¬ Over p b := by
  constructor
  · rintro ⟨j, hj⟩; exact absurd (fiveQuiet_top H j) (not_le.2 hj)
  · rintro ⟨j, hj⟩; rw [H.lev] at hj; exact absurd (fiveQuiet_top H j) (not_le.2 hj)

/-- If both ends rest, the round has no widening. -/
theorem fiveSettledRun_noWide (H : Pair (-1) p a b) (ea : q a = p a) (eb : q b = p b) : ¬ WideRound p q := by
  rintro ⟨o, e, (rfl | rfl), he, -, h⟩
  · rw [outer_unique he (fiveSettledRun_right H).he, eb] at h; exact lt_irrefl _ h
  · rw [outer_unique he H.he, ea] at h; exact lt_irrefl _ h

end State

/-! ## From round to round -/

section Rounds

variable {n m N : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {χ : Choice} {a b e f : Fin n} {g : Fin 3 → Fin n} {o : ℝ} {r u T : ℕ}

/-- **One round after a widening, before the full semicircle**: both ends rest and the state stays, for every choice and every set of movers. -/
theorem fiveSettledRun_next (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (few : (fiveQuietInner a b).card ≤ 3) (S : FiveSettledRunState (c r) a b g) (nC : ¬ Circle (c r)) :
    FiveSettledRunState (c (r + 1)) a b g ∧ c (r + 1) a = c r a ∧ c (r + 1) b = c r b := by
  obtain ⟨s, hs, es⟩ := hr.step r
  have H := S.pair
  have H1 := fiveSettledRun_right H
  have hab := fiveQuiet_lt H
  have D := S.disc
  have hb : Broad (c r) := ⟨a, b, hab⟩
  obtain ⟨oa, ob⟩ := fiveSettledRun_noOver H
  have cap : ∀ j, j ≠ a → j ≠ b → (c r j 1 - c r a 1) ^ 2 ≤ (c r j 0 - c r a 0) * (c r b 0 - c r j 0) := fun j ja jb => (inDisc_iff hab).1 (D j (fiveQuiet_inner.2 ⟨ja, jb⟩))
  have nd : ¬ Departure (c r) (c (r + 1)) := fiveEndMoves_inDisc hχ hr H nC fun z za zb h => by
    unfold FiveEndMovesFar at h; linarith [cap z za zb]
  have ea : c (r + 1) a = c r a := by
    rcases (run_rounds hχ hr r).top (-1) a (Or.inr rfl) hb H.he oa with h | ⟨h, -⟩ | h
    · exact h
    · rw [es] at h
      obtain ⟨j, ja, jb, hj⟩ := out_outside (hr.inj r) H hs h
      exact absurd (cap j ja jb) hj
    · exact absurd ⟨-1, a, Or.inr rfl, H.he, h.1⟩ nd
  have eb : c (r + 1) b = c r b := by
    rcases (run_rounds hχ hr r).top 1 b (Or.inl rfl) hb H1.he ob with h | ⟨h, -⟩ | h
    · exact h
    · rw [es] at h
      obtain ⟨j, jb, ja, hj⟩ := out_outside (hr.inj r) H1 hs h
      refine absurd ?_ hj
      unfold Cap
      rw [H.lev]; linarith [cap j ja jb]
    · exact absurd ⟨1, b, Or.inl rfl, H1.he, h.1⟩ nd
  have K := fun j hj => fiveQuiet_kind (m := m) (col := col) (τ := σ r) hχ (hr.inj r) H few hs (j := j) hj
  rw [← es] at K
  have low : ∀ j ∈ fiveQuietInner a b, c (r + 1) j 1 < c r a 1 := fun j hj => by
    rcases K j hj with h | ⟨-, -, M⟩ | ⟨u, w, B⟩ | F
    · rw [h]; exact fiveQuiet_low H hj
    · exact M.low
    · exact B.low.trans (fiveQuiet_low H B.hu)
    · exact F.low
  have Mv := fun v => fiveSettledRun_mv (m := m) (col := col) (τ := σ r) hχ (hr.inj r) few hs S nC v
  rw [← es] at Mv
  obtain ⟨O', I'⟩ := fiveSettled_round S.ok S.inv Mv (fun v => (fiveSettledRun_depPos hab).2 (low _ (S.mem v))) fun i j h1 h2 => by
    have h := hr.inj (r + 1) (P_ext ((fiveSettledRun_colEq hab).1 h1) ((fiveSettledRun_depEq hab).1 h2))
    exact S.ok.inj i j (by simp only [h]) (by simp only [h])
  refine ⟨⟨fiveSettledRun_pair (by rw [ea, eb]; exact hab) (by rw [ea, eb]; exact H.lev) fun j hj => ?_, S.mem, S.onto, fun j hj h => ?_, by rw [ea, eb]; exact O', by rw [ea, eb]; exact I'⟩, ea, eb⟩
  · obtain ⟨v, rfl⟩ := S.onto j hj
    rw [ea, eb]
    exact ⟨(fiveSettledRun_colPos hab).1 (O'.pos v), (fiveSettledRun_colLtOne hab).1 (O'.lt v), low _ hj⟩
  · rw [ea, eb] at h ⊢
    rcases K j hj with h' | ⟨-, -, M⟩ | ⟨u, w, B⟩ | F
    · rw [h'] at h ⊢; exact S.rat j hj h
    · exact M.rat h
    · exact absurd h B.land.2
    · exact (fiveSettledRun_full (hr.inj r) H D nC hj F).elim

/-- **After a widening the state stays until the full semicircle.** -/
theorem fiveSettledRun_stay (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (few : (fiveQuietInner a b).card ≤ 3) (S : FiveSettledRunState (c u) a b g)
    (nC : ∀ r, u ≤ r → r < T → ¬ Circle (c r)) (h : u ≤ r) (h' : r ≤ T) : FiveSettledRunState (c r) a b g := by
  induction r, h using Nat.le_induction with
  | base => exact S
  | succ r h ih => exact (fiveSettledRun_next hχ hr few (ih (by omega)) (nC r h (by omega))).1

/-- **From the state after a widening at most 453 epochs to `Goal3`**: in 454 epochs it is reached. -/
theorem fiveSettledRun_epochs (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (few : (fiveQuietInner a b).card ≤ 3) (S : FiveSettledRunState (c u) a b g)
    (nG : ∀ r, u ≤ r → r < T → ¬ Goal3 n m col (c r)) {t : ℕ → ℕ} (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) (h0 : u ≤ t 0) (hT : t N ≤ T) : N ≤ 453 := by
  have nC : ∀ r, u ≤ r → r < T → ¬ Circle (c r) := fun r h h' h2 => nG r h h' (Or.inl h2)
  have st := fun {r} (h : u ≤ r) (h' : r ≤ T) => fiveSettledRun_stay hχ hr few S nC h h'
  exact fiveQuiet_stretch_le hχ ⟨hr, few, fun r h h' => (st h h').pair, fun r h h' => (fiveSettledRun_next hχ hr few (st h h'.le) (nC r h h')).2, nG⟩ hE h0 hT

/-! ## The landings before the widening -/

/-- The place `y` is less deep than every landing below the ends `a`, `b` can be. -/
structure FiveSettledRunFlat (a b y : P) : Prop where
  left : a 0 < y 0
  right : y 0 < b 0
  low : y 1 < a 1
  f1 : 3 * (a 1 - y 1) ^ 2 < 4 * (b 0 - a 0) * (y 0 - a 0)
  f2 : 3 * (a 1 - y 1) ^ 2 < 4 * (b 0 - a 0) * (b 0 - y 0)
  f3 : 3 * (a 1 - y 1) ≤ 2 * (b 0 - a 0)

/-- Two level ends with all others strictly below, each less deep than a landing can be. -/
structure FiveSettledRunSoft (p : Config n) (a b : Fin n) : Prop where
  pair : Pair (-1) p a b
  flat : ∀ j ∈ fiveQuietInner a b, FiveSettledRunFlat (p a) (p b) (p j)

theorem fiveSettledRun_flat {a b y : P} (hab : a 0 < b 0) (hl : y 1 < a 1) (h : InDisc a b y) : FiveSettledRunFlat a b y := by
  obtain ⟨y0, y1⟩ := fiveSettledRun_between hab hl h
  have h := (inDisc_iff hab).1 h
  have A := sub_pos.2 y0
  have B := sub_pos.2 y1
  have AB := mul_pos A B
  have AA := mul_pos A A
  have BB := mul_pos B B
  have e : (y 1 - a 1) ^ 2 = (a 1 - y 1) ^ 2 := by ring
  rw [e] at h
  have k : (a 1 - y 1) ^ 2 ≤ ((b 0 - a 0) / 2) ^ 2 := by nlinarith [sq_nonneg ((y 0 - a 0) - (b 0 - y 0))]
  have k' := (abs_le_of_sq_le_sq' k (by linarith)).2
  exact ⟨y0, y1, hl, by nlinarith, by nlinarith, by linarith⟩

/-- The numbers for a robot that sinks. -/
theorem fiveSettledRun_sink {A B A' d d' : ℝ} (hA : 0 < A) (hB : 0 < B) (d0 : 0 < d') (h : d ^ 2 ≤ A * B) (h1 : 3 * (d' - d) < A) (h2 : 3 * (d' - d) < B)
    (c : A ≤ A' ∨ (A + B) / 3 ≤ A') : 3 * d' ^ 2 < 4 * (A + B) * A' ∧ 3 * d' ≤ 2 * (A + B) := by
  have k : d ^ 2 ≤ ((A + B) / 2) ^ 2 := by nlinarith [sq_nonneg (A - B)]
  have k' := (abs_le_of_sq_le_sq' k (by linarith)).2
  have W : 0 < A + B := by linarith
  refine ⟨?_, by linarith⟩
  rcases c with c | c
  · have e1 : d' ^ 2 < (d + A / 3) ^ 2 := pow_lt_pow_left₀ (by linarith) d0.le two_ne_zero
    have e2 := mul_le_mul_of_nonneg_right k' hA.le
    have e3 := mul_le_mul_of_nonneg_left c W.le
    nlinarith [mul_pos hA hA]
  · have e1 : d' ^ 2 < (2 * (A + B) / 3) ^ 2 := pow_lt_pow_left₀ (by linarith) d0.le two_ne_zero
    have e3 := mul_le_mul_of_nonneg_left c W.le
    nlinarith

/-- **Every landing is flat**, with respect to the old ends, also if there are robots outside the disc. -/
theorem fiveSettledRun_landing {p : Config n} {τ : Set (Fin n)} {s : Fin n → ℝ} {j : Fin n} (hχ : Chooser χ) (hp : Function.Injective p) (few : (fiveQuietInner a b).card ≤ 3)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (S : FiveSettledRunSoft p a b) (hj : j ∈ fiveQuietInner a b) : FiveSettledRunFlat (p a) (p b) (step5 χ n m col τ s p j) := by
  have H := S.pair
  have hab := fiveQuiet_lt H
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  obtain ⟨j0, j1⟩ := fiveQuiet_strict H hj
  have circ : ∀ {x : P}, OnCirc (p a) (p b) x → InDisc (p a) (p b) x := fun h => le_of_eq h
  rcases fiveQuiet_kind (m := m) (col := col) (τ := τ) hχ hp H few hs hj with h | ⟨sa, sb, M⟩ | ⟨u, w, B⟩ | F
  · rw [h]; exact S.flat j hj
  · rcases M.kind with ⟨hC, dn, -⟩ | ⟨-, h, -⟩
    swap
    · exact fiveSettledRun_flat hab M.low h
    have hm : step5 χ n m col τ s p j ≠ p j := fun h => M.ne (by rw [h])
    rcases fiveSettledRun_drop hχ hp H hs ja jb (Or.inl sa) hC hm with ⟨hO, -⟩ | ⟨-, -, dh⟩
    · exact fiveSettledRun_flat hab M.low (circ hO)
    obtain ⟨c1, c2⟩ := fiveSettledRun_inward hχ hp H hs hj sa hC hm
    have h1 := dh a j0.ne
    have h2 := dh b j1.ne'
    have s1 := M.short a j0.ne
    have s2 := M.short b j1.ne'
    rw [abs_of_neg (sub_neg.2 j0)] at h1 s1
    rw [abs_of_pos (sub_pos.2 j1)] at h2 s2
    have hD := (inDisc_iff hab).1 M.disc
    have low := M.low
    generalize step5 χ n m col τ s p j = x at *
    obtain ⟨t1, t2⟩ := abs_lt.1 s1
    obtain ⟨t3, t4⟩ := abs_lt.1 s2
    have e : (p j 0 - p a 0) + (p b 0 - p j 0) = p b 0 - p a 0 := by ring
    have e' : (p b 0 - p j 0) + (p j 0 - p a 0) = p b 0 - p a 0 := by ring
    have X := fiveSettledRun_sink (A := p j 0 - p a 0) (B := p b 0 - p j 0) (A' := x 0 - p a 0) (d := p a 1 - p j 1) (d' := p a 1 - x 1) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by rw [e]; exact c1.imp (fun h => by linarith) id)
    have Y := fiveSettledRun_sink (A := p b 0 - p j 0) (B := p j 0 - p a 0) (A' := p b 0 - x 0) (d := p a 1 - p j 1) (d' := p a 1 - x 1) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by rw [e']; exact c2.imp (fun h => by linarith) id)
    rw [e] at X; rw [e'] at Y
    exact ⟨by linarith, by linarith, low, X.1, Y.1, X.2⟩
  · exact fiveSettledRun_flat hab (B.low.trans (fiveQuiet_low H B.hu)) B.land.1
  · refine fiveSettledRun_flat hab F.low ?_
    rcases F.land with h | h
    · exact circ h
    · exact h.2

theorem fiveSettledRun_shallow {x e : ℝ} (e0 : 0 ≤ e) (h1 : 3 * e < x) (h2 : 3 * e < 1 - x) : e < x * (1 - x) := by
  rcases le_total x (1 / 2) with h | h
  · nlinarith [mul_nonneg (show 0 ≤ x by linarith) (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg (show 0 ≤ 1 - x by linarith) (sub_nonneg.2 h)]

theorem fiveSettledRun_ratio {d x L : ℝ} (hL : 0 < L) (h : 3 * d ^ 2 < L * x) : 3 * (d / L) ^ 2 < x / L := by
  rw [div_pow, ← mul_div_assoc, div_lt_div_iff₀ (pow_pos hL 2) hL]
  nlinarith [mul_lt_mul_of_pos_right h hL]

/-- **One round from flat robots without an end that goes inside**: either both ends rest and all stay flat, or an end goes further out and then the state after a widening holds. -/
theorem fiveSettledRun_wide (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (few : (fiveQuietInner a b).card ≤ 3) (gm : ∀ v, g v ∈ fiveQuietInner a b)
    (go : ∀ j ∈ fiveQuietInner a b, ∃ v, g v = j) (gi : Function.Injective g) (S : FiveSettledRunSoft (c r) a b) (nd : ¬ Departure (c r) (c (r + 1))) :
    ((c (r + 1) a = c r a ∧ c (r + 1) b = c r b) ∧ FiveSettledRunSoft (c (r + 1)) a b) ∨ FiveSettledRunState (c (r + 1)) a b g := by
  obtain ⟨s, hs, es⟩ := hr.step r
  have H := S.pair
  have H1 := fiveSettledRun_right H
  have hab := fiveQuiet_lt H
  have hb : Broad (c r) := ⟨a, b, hab⟩
  obtain ⟨oa, ob⟩ := fiveSettledRun_noOver H
  have F := fun j hj => fiveSettledRun_landing (m := m) (col := col) (τ := σ r) hχ (hr.inj r) few hs S (j := j) hj
  rw [← es] at F
  have A : c (r + 1) a = c r a ∨ (-1 * c r a 0 < -1 * c (r + 1) a 0 ∧ c (r + 1) a 1 = c r a 1) := by
    rcases (run_rounds hχ hr r).top (-1) a (Or.inr rfl) hb H.he oa with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd ⟨-1, a, Or.inr rfl, H.he, h.1⟩ nd
  have B : c (r + 1) b = c r b ∨ (1 * c r b 0 < 1 * c (r + 1) b 0 ∧ c (r + 1) b 1 = c r b 1) := by
    rcases (run_rounds hχ hr r).top 1 b (Or.inl rfl) hb H1.he ob with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd ⟨1, b, Or.inl rfl, H1.he, h.1⟩ nd
  by_cases both : c (r + 1) a = c r a ∧ c (r + 1) b = c r b
  · obtain ⟨ea, eb⟩ := both
    refine Or.inl ⟨⟨ea, eb⟩, fiveSettledRun_pair (by rw [ea, eb]; exact hab) (by rw [ea, eb]; exact H.lev) fun j hj => ?_, fun j hj => ?_⟩
    · rw [ea, eb]; exact ⟨(F j hj).left, (F j hj).right, (F j hj).low⟩
    · rw [ea, eb]; exact F j hj
  right
  have a0 : c (r + 1) a 0 ≤ c r a 0 := by rcases A with h | ⟨h, -⟩; exacts [by rw [h], by linarith]
  have b0 : c r b 0 ≤ c (r + 1) b 0 := by rcases B with h | ⟨h, -⟩; exacts [by rw [h], by linarith]
  have a1 : c (r + 1) a 1 = c r a 1 := by rcases A with h | ⟨-, h⟩; exacts [by rw [h], h]
  have b1 : c (r + 1) b 1 = c r a 1 := by rw [← H.lev]; rcases B with h | ⟨-, h⟩; exacts [by rw [h], h]
  have W : 4 * (c r b 0 - c r a 0) ≤ c (r + 1) b 0 - c (r + 1) a 0 := by
    rcases A with h | ⟨h, -⟩
    · rcases B with h' | ⟨h', -⟩
      · exact absurd ⟨h, h'⟩ both
      · have := wide_four hr H1 h'
        rw [h]; linarith
    · have := wide_four hr H h
      linarith
  have hab' : c (r + 1) a 0 < c (r + 1) b 0 := by linarith
  have hL := sub_pos.2 hab'
  have N : ∀ v, fiveSettledRunDep (c (r + 1) a) (c (r + 1) b) (c (r + 1) (g v)) ≤ 1 / 6 ∧
      3 * fiveSettledRunDep (c (r + 1) a) (c (r + 1) b) (c (r + 1) (g v)) ^ 2 < fiveSettledRunCol (c (r + 1) a) (c (r + 1) b) (c (r + 1) (g v)) ∧
      3 * fiveSettledRunDep (c (r + 1) a) (c (r + 1) b) (c (r + 1) (g v)) ^ 2 < 1 - fiveSettledRunCol (c (r + 1) a) (c (r + 1) b) (c (r + 1) (g v)) := fun v => by
    obtain ⟨y0, y1, y2, f1, f2, f3⟩ := F (g v) (gm v)
    rw [fiveSettledRun_colOne hab']
    unfold fiveSettledRunDep fiveSettledRunCol
    rw [a1]
    refine ⟨(div_le_iff₀ hL).2 (by linarith), fiveSettledRun_ratio hL (f1.trans_le ?_), fiveSettledRun_ratio hL (f2.trans_le ?_)⟩
    · exact mul_le_mul W (by linarith) (by linarith) hL.le
    · exact mul_le_mul W (by linarith) (by linarith) hL.le
  have P0 : ∀ v, c (r + 1) a 0 < c (r + 1) (g v) 0 ∧ c (r + 1) (g v) 0 < c (r + 1) b 0 := fun v => by
    obtain ⟨y0, y1, -⟩ := F (g v) (gm v)
    exact ⟨by linarith, by linarith⟩
  have dl : ∀ v, 0 < fiveSettledRunDep (c (r + 1) a) (c (r + 1) b) (c (r + 1) (g v)) := fun v => (fiveSettledRun_depPos hab').2 (by rw [a1]; exact (F (g v) (gm v)).low)
  have Q := fun v => fiveSettledRun_shallow (sq_nonneg _) (N v).2.1 (N v).2.2
  refine ⟨fiveSettledRun_pair hab' (by rw [b1, a1]) fun j hj => ?_, gm, go, fun j hj h => ?_,
    ⟨fun v => (fiveSettledRun_colPos hab').2 (P0 v).1, fun v => (fiveSettledRun_colLtOne hab').2 (P0 v).2, dl, fun v => (Q v).le, fun i j h1 h2 => ?_⟩,
    fiveSettled_start N fun i j => ?_⟩
  · obtain ⟨v, rfl⟩ := go j hj
    exact ⟨(P0 v).1, (P0 v).2, by rw [a1]; exact (F _ hj).low⟩
  · obtain ⟨v, rfl⟩ := go j hj
    exact absurd ((fiveSettledRun_circ hab').1 h) (Q v).ne
  · exact gi (hr.inj (r + 1) (P_ext ((fiveSettledRun_colEq hab').1 h1) ((fiveSettledRun_depEq hab').1 h2)))
  · show _ - _ ≤ _
    rw [fiveSettledRun_colSub]
    refine (div_le_iff₀ hL).2 ?_
    linarith [(F (g i) (gm i)).right, (F (g j) (gm j)).left]

/-! ## Five robots -/

theorem fiveSettledRun_soft {p : Config n} (H : Pair (-1) p a b) (hD : ∀ z, z ≠ a → z ≠ b → ¬ FiveEndMovesFar (-1) p a b z) : FiveSettledRunSoft p a b := by
  refine ⟨H, fun j hj => fiveSettledRun_flat (fiveQuiet_lt H) (fiveQuiet_low H hj) ((inDisc_iff (fiveQuiet_lt H)).2 ?_)⟩
  obtain ⟨ja, jb⟩ := fiveQuiet_inner.1 hj
  have := hD j ja jb
  unfold FiveEndMovesFar at this
  linarith [not_lt.1 this]

/-- Three robots are between the ends. -/
theorem fiveSettledRun_number (hn : n = 5) (hab : a ≠ b) :
    ∃ g : Fin 3 → Fin n, (∀ v, g v ∈ fiveQuietInner a b) ∧ (∀ j ∈ fiveQuietInner a b, ∃ v, g v = j) ∧ Function.Injective g := by
  have h : fiveQuietInner a b = (Finset.univ.erase a).erase b := by
    ext j; simp only [fiveQuietInner, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; exact and_comm
  have h1 : (fiveQuietInner a b).card = n - 1 - 1 := by
    rw [h, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have h2 : (fiveQuietInner a b).card = 3 := by omega
  let E := (fiveQuietInner a b).equivFinOfCardEq h2
  exact ⟨fun v => (E.symm v).1, fun v => (E.symm v).2, fun j hj => ⟨E ⟨j, hj⟩, by simp⟩, fun v w h => E.symm.injective (Subtype.ext h)⟩

/-- **The history from a pair with nobody outside the disc**, as long as there is no full semicircle and no end goes inside: the pair stays, and at most one round has a moving end. -/
theorem fiveSettledRun_history (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (S : FiveSettledRunSoft (c u) a b)
    (nC : ∀ r, u ≤ r → r < T → ¬ Circle (c r)) (nd : ∀ r, u ≤ r → r < T → ¬ Departure (c r) (c (r + 1))) :
    (∀ r, u ≤ r → r ≤ T → Pair (-1) (c r) a b) ∧
      ((∀ r, u ≤ r → r < T → c (r + 1) a = c r a ∧ c (r + 1) b = c r b) ∨
        ∃ x, u ≤ x ∧ x < T ∧ ∀ r, u ≤ r → r < T → r ≠ x → c (r + 1) a = c r a ∧ c (r + 1) b = c r b) := by
  have ab : a ≠ b := fun h => by have := fiveQuiet_lt S.pair; rw [h] at this; exact lt_irrefl _ this
  have few := fiveQuiet_card hn ab
  obtain ⟨g, gm, go, gi⟩ := fiveSettledRun_number hn ab
  have key : ∀ r, u ≤ r → r ≤ T →
      (FiveSettledRunSoft (c r) a b ∧ ∀ x, u ≤ x → x < r → c (x + 1) a = c x a ∧ c (x + 1) b = c x b) ∨
        (FiveSettledRunState (c r) a b g ∧ ∃ y, u ≤ y ∧ y < r ∧ ∀ x, u ≤ x → x < r → x ≠ y → c (x + 1) a = c x a ∧ c (x + 1) b = c x b) := by
    intro r h
    induction r, h using Nat.le_induction with
    | base => exact fun _ => Or.inl ⟨S, fun x h h' => by omega⟩
    | succ r h ih =>
      intro h'
      rcases ih (by omega) with ⟨K, R⟩ | ⟨K, y, y1, y2, R⟩
      · rcases fiveSettledRun_wide hχ hr few gm go gi K (nd r h (by omega)) with ⟨e, K'⟩ | K'
        · refine Or.inl ⟨K', fun x x1 x2 => ?_⟩
          by_cases xr : x = r
          · rw [xr]; exact e
          · exact R x x1 (by omega)
        · exact Or.inr ⟨K', r, h, by omega, fun x x1 x2 x3 => R x x1 (by omega)⟩
      · obtain ⟨K', e⟩ := fiveSettledRun_next hχ hr few K (nC r h (by omega))
        refine Or.inr ⟨K', y, y1, by omega, fun x x1 x2 x3 => ?_⟩
        by_cases xr : x = r
        · rw [xr]; exact e
        · exact R x x1 (by omega) x3
  refine ⟨fun r h h' => ?_, ?_⟩
  · rcases key r h h' with K | K
    · exact K.1.pair
    · exact K.1.pair
  · by_cases h : u ≤ T
    · rcases key T h le_rfl with K | ⟨-, K⟩
      · exact Or.inl K.2
      · exact Or.inr K
    · exact Or.inl fun r h1 h2 => by omega

/-- The same pair with the left end first. -/
theorem fiveSettledRun_left {p : Config n} (H : Pair o p e f) (hD : ∀ z, z ≠ e → z ≠ f → ¬ FiveEndMovesFar o p e f z) :
    ∃ a b, FiveSettledRunSoft p a b := by
  rcases H.ho with rfl | rfl
  · refine ⟨f, e, fiveSettledRun_soft (fiveEndMoves_swap H) fun z z1 z2 h => hD z z2 z1 ?_⟩
    exact (fiveEndMoves_farSwap H).1 h
  · exact ⟨e, f, fiveSettledRun_soft H hD⟩

/-- **Five robots: at most one round with a widening**, from level ends above all others with nobody outside the disc over them, as long as there is no full semicircle and no end goes
inside; for every choice, every schedule and every number of movers in a round. -/
theorem fiveSettledRun_once (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) (H : Pair o (c u) e f) (hD : ∀ z, z ≠ e → z ≠ f → ¬ FiveEndMovesFar o (c u) e f z)
    (nC : ∀ r, u ≤ r → r < T → ¬ Circle (c r)) (nd : ∀ r, u ≤ r → r < T → ¬ Departure (c r) (c (r + 1))) :
    ((Finset.Ico u T).filter fun r => WideRound (c r) (c (r + 1))).card ≤ 1 := by
  obtain ⟨a, b, S⟩ := fiveSettledRun_left H hD
  obtain ⟨P, R⟩ := fiveSettledRun_history hχ hr hn S nC nd
  have no : ∀ r, u ≤ r → r < T → c (r + 1) a = c r a ∧ c (r + 1) b = c r b → ¬ WideRound (c r) (c (r + 1)) := fun r h h' e => fiveSettledRun_noWide (P r h h'.le) e.1 e.2
  refine Finset.card_le_one.2 fun x hx y hy => ?_
  obtain ⟨hx, wx⟩ := Finset.mem_filter.1 hx
  obtain ⟨hy, wy⟩ := Finset.mem_filter.1 hy
  obtain ⟨x1, x2⟩ := Finset.mem_Ico.1 hx
  obtain ⟨y1, y2⟩ := Finset.mem_Ico.1 hy
  rcases R with R | ⟨z, -, -, R⟩
  · exact absurd wx (no x x1 x2 (R x x1 x2))
  · have hx : x = z := by by_contra h; exact no x x1 x2 (R x x1 x2 h) wx
    have hy : y = z := by by_contra h; exact no y y1 y2 (R y y1 y2 h) wy
    rw [hx, hy]

/-- **Five robots: at most 907 epochs to `Goal3`**, from level ends above all others with nobody outside the disc over them, if no end goes inside before. -/
theorem fiveSettledRun_goal (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) {t : ℕ → ℕ} (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1)))
    (H : Pair o (c (t 0)) e f) (hD : ∀ z, z ≠ e → z ≠ f → ¬ FiveEndMovesFar o (c (t 0)) e f z)
    (nG : ∀ r, t 0 ≤ r → r < t N → ¬ Goal3 n m col (c r)) (nd : ∀ r, t 0 ≤ r → r < t N → ¬ Departure (c r) (c (r + 1))) : N ≤ 907 := by
  obtain ⟨a, b, S⟩ := fiveSettledRun_left H hD
  have ab : a ≠ b := fun h => by have := fiveQuiet_lt S.pair; rw [h] at this; exact lt_irrefl _ this
  have few := fiveQuiet_card hn ab
  obtain ⟨P, R⟩ := fiveSettledRun_history hχ hr hn S (fun r h h' h2 => nG r h h' (Or.inl h2)) nd
  rcases R with R | ⟨x, x1, x2, R⟩
  · exact (fiveQuiet_stretch_le hχ ⟨hr, few, P, R, nG⟩ hE le_rfl le_rfl).trans (by norm_num)
  have E : Epochs σ N t fun i => t (i + 1) := fun i hi => ⟨hE i hi, le_rfl⟩
  have mn : ∀ {i j}, i ≤ j → j ≤ N → t i ≤ t j := fun h h' => E.mono h h'
  obtain ⟨i, i1, i2, i3⟩ := fiveQuiet_find x1 x2
  have k1 : i ≤ 453 := fiveQuiet_stretch_le (s := t 0) (T := t i) hχ
    ⟨hr, few, fun r h h' => P r h (h'.trans (mn i1.le le_rfl)), fun r h h' => R r h (h'.trans_le (mn i1.le le_rfl)) (by omega), fun r h h' => nG r h (h'.trans_le (mn i1.le le_rfl))⟩
    (fun k hk => hE k (by omega)) le_rfl le_rfl
  have h0 : t 0 ≤ t (i + 1) := mn (by omega) (by omega)
  have k2 : N - (i + 1) ≤ 453 := fiveQuiet_stretch_le (s := t (i + 1)) (T := t N) (t := fun k => t (i + 1 + k)) hχ
    ⟨hr, few, fun r h h' => P r (h0.trans h) h', fun r h h' => R r (h0.trans h) h' (by omega), fun r h h' => nG r (h0.trans h) h'⟩
    (fun k hk => hE (i + 1 + k) (by omega)) le_rfl (by show t (i + 1 + (N - (i + 1))) ≤ t N; rw [show i + 1 + (N - (i + 1)) = N by omega])
  omega

end Rounds

end

end MobilityMatters.Survey.Separation.Opaque.FiveSettledRun
