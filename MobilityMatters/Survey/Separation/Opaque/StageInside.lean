module

public import MobilityMatters.Survey.Separation.Opaque.Codes
public import MobilityMatters.Survey.Separation.Opaque.Stages

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, the revised program: sight in the last stage, and stale marks

Hub task #6897, for the stage from the sectors to the concentric semicircles of the **revised program
(repairs G1 to G14, R1 to R5)** of `Opaque/Revised.lean`, never the algorithm as printed.  Source:
[Pyati2026Separation], arXiv version 2510.22434 (the journal version was not read), proof of Lemma 6,
p. 22, and pp. 14 to 15 (a robot marks the number of the leader's colour, the leader goes in).

**`Stages.Lemma6 revStep c` and `Stages.ReturnG13 revStep c` are NOT PROVED here.**  Lemma 6 is false for
every constant `c` **by simulation only** (below): Lean contains no refutation.  `ReturnG13` is **OPEN**:
neither a proof nor a counterexample is known.  The rule is changed in #6899 (ruling of 24 Dec 2026), so
neither is attempted for `revStep`.

| source | Lean name | status |
|---|---|---|
| p. 22, "all the robots can see the two diameter robots" | `legal_sees`, `sees_of_legal` | PROVED for every legal state, hypothesis: distinct positions |
| the view of a robot in a legal state is the one with all robots in sight | `viewOf_all` | PROVED, hypotheses: `Diam`, all in sight, the observer is no diameter robot |
| all robots number the colours alike | `rank_eq` | PROVED, hypotheses: `Diam`, distinct positions, every colour on two robots, the observer is not the left diameter robot |
| p. 15, the leader goes where the lowest mark says | `lead_reads_mark` | PROVED, hypotheses: more than one colour in view, legal view, the observer is the only leader, its code is quiet, a mark `v < k` |
| a stale mark sends the leader to a wrong semicircle; then the state is neither legal nor on the semicircle | `stale_mark` | PROVED, hypotheses: legal state, every colour on two robots, distinct positions before and after the round, one leader with a quiet code, only it is active, its frame has the global orientation, a mark `v < k` that is not the number of its colour |
| Lemma 6, p. 22 | `Stages.Lemma6` | STATED ONLY; false for `revStep` BY SIMULATION only, not refuted in Lean |
| repair G13 | `Stages.ReturnG13` | STATED ONLY; OPEN |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## What depends on the moves

* **Not on the moves** (`View.act` and the step are not used): all of the section `Sight` (`nearest`,
  `diam_unique`, `between_ne`, `disc_le`, `frame_right`, `squeeze_sight`, `squeeze`, `legal_sees`,
  `sees_of_legal`, `viewOf_all` and their helpers), all of the section `Colours` (`mem_seen`, `colours`,
  `k_eq`, `rank_eq`), and `mark_unique`, `innerPt_place`, `side_of_quiet`.  They use only definitions of the
  view: `SameEnds` and `GeneralPos` in `Legit` for the sight, `rank`, and the places of marks, codes and
  destinations.  They survive a change of the rule that keeps these definitions.
* **On the moves**: `lead_reads_mark` (the branch `leadOne` of `View.act`) and `stale_mark` (`revStep`).
  They have to be checked again when the rule changes.

## Sight

`Legal` speaks of the views, and a view contains only the robots in sight.  `legal_sees` shows that this
is enough: nobody is hidden in a legal state.  A robot nearest to `a` among those that hide `a` sees `a`.
Its view has ends of one level (`SameEnds`), so it sees `b` too and uses the right coordinates.  It is
between two robots in its sight, which `GeneralPos` excludes.  So no induction over the rounds
is needed, as it was for `InnerPoint.lastStage_sight`.  Nothing is said about states that are not legal.

## Stale marks (scratch simulation, no proof): `ownscratch/lane1/t6897/slow.py`

`Legit` does not ask that a mark stands for the colour of the **present** leader, and nobody but the
other robots could tell.  `Sectors` allows such marks.  Start: `K` colours, palette `K`, `3 K` robots on the
semicircle, every view legal; `K - 1` robots of the end colour on the slots of sector `K` marked
`1, ..., K - 1`; one leader of the end colour with the code `1`; two robots of every other colour in their
sectors.  All robots of other colours go inside, one per epoch; the leader obeys the lowest mark
(`stale_mark`); everybody returns to the semicircle and is sorted again; the marked robot is the next
leader, and the other stale marks remain.  With `K = 3, 4, 5, 6` this needs 37, 76, 129, 196 epochs, that is
4.1, 6.3, 8.6, 10.9 per robot, computed with 60 digits, positions distinct in every round.
-/

namespace MobilityMatters.Survey.Separation.Opaque.StageInside

open MobilityMatters.Plane
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.InnerPoint
open MobilityMatters.Survey.Separation.Opaque.Stages

noncomputable section

open Classical

/-! ## Sight in a legal state -/

section Sight

variable {n m : ℕ} {p : Config n} {a b : Fin n} {col : Fin n → Fin m}

/-- Robot `l` is strictly between `i` and `j`. -/
def Between (p : Config n) (i l j : Fin n) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p l 0 = p i 0 + t * (p j 0 - p i 0) ∧ p l 1 = p i 1 + t * (p j 1 - p i 1)

theorem sees_symm {i j : Fin n} (h : SeesOpaque p i j) : SeesOpaque p j i := fun l h1 h2 h3 =>
  h l h2 h1 (by rwa [openSegment_symm])

/-- **The nearest robot that hides `j` from `i`** is in sight of `i`. -/
theorem nearest (hp : Function.Injective p) {i j : Fin n} (h : ¬ SeesOpaque p i j) :
    ∃ l, l ≠ i ∧ l ≠ j ∧ Between p i l j ∧ SeesOpaque p i l := by
  let T : Finset (Fin n) := Finset.univ.filter fun l => l ≠ i ∧ l ≠ j ∧ Between p i l j
  have hT : T.Nonempty := by
    by_contra h0
    refine h (Distinct.sees_of fun l h1 h2 t t0 t1 e0 e1 => h0 ⟨l, ?_⟩)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, t, t0, t1, e0.symm, e1.symm⟩
  let D : Fin n → ℝ := fun l => (p l 0 - p i 0) ^ 2 + (p l 1 - p i 1) ^ 2
  obtain ⟨l, hl, hmin⟩ := T.exists_min_image D hT
  obtain ⟨-, h1, h2, t, t0, t1, e0, e1⟩ := Finset.mem_filter.1 hl
  refine ⟨l, h1, h2, ⟨t, t0, t1, e0, e1⟩, Distinct.sees_of fun l' h3 h4 u u0 u1 f0 f1 => ?_⟩
  have g0 : p l' 0 = p i 0 + u * t * (p j 0 - p i 0) := by rw [← f0, e0]; ring
  have g1 : p l' 1 = p i 1 + u * t * (p j 1 - p i 1) := by rw [← f1, e1]; ring
  have hut : u * t < t := by nlinarith
  have hut0 : 0 < u * t := mul_pos u0 t0
  by_cases h5 : l' = j
  · subst h5
    have k : 1 - u * t ≠ 0 := by linarith
    have z0 := (mul_eq_zero.1 (show (1 - u * t) * (p l' 0 - p i 0) = 0 by linarith)).resolve_left k
    have z1 := (mul_eq_zero.1 (show (1 - u * t) * (p l' 1 - p i 1) = 0 by linarith)).resolve_left k
    exact h3 (hp (P_ext (by linarith) (by linarith)))
  · have h6 := hmin l' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, h5, u * t, hut0, by linarith, g0, g1⟩)
    have hd : 0 < (p j 0 - p i 0) ^ 2 + (p j 1 - p i 1) ^ 2 := by
      by_contra hd
      have q0 := sq_nonneg (p j 0 - p i 0)
      have q1 := sq_nonneg (p j 1 - p i 1)
      have z0 := pow_eq_zero_iff two_ne_zero |>.1 (show (p j 0 - p i 0) ^ 2 = 0 by linarith)
      have z1 := pow_eq_zero_iff two_ne_zero |>.1 (show (p j 1 - p i 1) ^ 2 = 0 by linarith)
      rw [z0] at e0; rw [z1] at e1
      exact h1 (hp (P_ext (by linarith) (by linarith)))
    have h7 : t ^ 2 * ((p j 0 - p i 0) ^ 2 + (p j 1 - p i 1) ^ 2) ≤
        (u * t) ^ 2 * ((p j 0 - p i 0) ^ 2 + (p j 1 - p i 1) ^ 2) := by
      have h8 : (p l 0 - p i 0) ^ 2 + (p l 1 - p i 1) ^ 2 ≤
        (p l' 0 - p i 0) ^ 2 + (p l' 1 - p i 1) ^ 2 := h6
      rw [e0, e1, g0, g1] at h8
      linarith
    have h9 : (u * t) ^ 2 < t ^ 2 := by nlinarith
    exact absurd (le_of_mul_le_mul_right h7 hd) (not_le.2 h9)

theorem left_lt (H : Diam p a b) {i : Fin n} (h : i ≠ a) : p a 0 < p i 0 := by
  by_cases hb : i = b
  · rw [hb]; exact H.left
  · exact (H.between h hb).1
theorem lt_right (H : Diam p a b) {i : Fin n} (h : i ≠ b) : p i 0 < p b 0 := by
  by_cases ha : i = a
  · rw [ha]; exact H.left
  · exact (H.between ha h).2

/-- The diameter robots are determined by the configuration. -/
theorem diam_unique (H : Diam p a b) {a' b' : Fin n} (H' : Diam p a' b') : a' = a ∧ b' = b := by
  constructor
  · by_contra h; exact lt_asymm (left_lt H h) (left_lt H' (Ne.symm h))
  · by_contra h; exact lt_asymm (lt_right H h) (lt_right H' (Ne.symm h))

/-- Nobody has a diameter robot strictly between itself and another robot. -/
theorem between_ne (H : Diam p a b) {i l j : Fin n} (hi : l ≠ i) (hj : l ≠ j) (h : Between p i l j) :
    l ≠ a ∧ l ≠ b := by
  obtain ⟨t, t0, t1, e0, -⟩ := h
  constructor
  · rintro rfl
    have h1 := left_lt H hi.symm
    have h2 := left_lt H hj.symm
    nlinarith [mul_pos t0 (sub_pos.2 h2), mul_pos (sub_pos.2 t1) (sub_pos.2 h1)]
  · rintro rfl
    have h1 := lt_right H hi.symm
    have h2 := lt_right H hj.symm
    nlinarith [mul_pos t0 (sub_pos.2 h2), mul_pos (sub_pos.2 t1) (sub_pos.2 h1)]

/-- All robots are in the closed unit disc. -/
theorem disc_le (H : Diam p a b) (i : Fin n) : (unitOf p a b i).1 ^ 2 + (unitOf p a b i).2 ^ 2 ≤ 1 := by
  by_cases ha : i = a
  · rw [ha, unitOf_left H]; norm_num [endL]
  by_cases hb : i = b
  · rw [hb, unitOf_right H]; norm_num [endR]
  have hr := H.radius_pos
  have h := (H.below i ha hb).2
  unfold InDisc at h
  simp only [unitOf, Program.unit, div_pow]
  rw [← add_div, div_le_one (by positivity)]
  exact h

/-- The view of robot `i` in the global frame. -/
theorem viewOf_one (i : Fin n) : Revised.viewOf col 1 p i =
    Revised.viewAt (leftEnd ((globalView col p i).image Prod.fst))
      (rightEnd ((globalView col p i).image Prod.fst)) (p i) (globalView col p i) := by
  have h : ((globalView col p i).image fun o => (flip 1 o.1, o.2)) = globalView col p i := by
    simp only [flip_one, Prod.mk.eta, Finset.image_id']
  unfold Revised.viewOf
  simp only
  rw [h, flip_one]

theorem mem_sight {i : Fin n} {x : P} : x ∈ (globalView col p i).image Prod.fst ↔
    ∃ j, j ≠ i ∧ SeesOpaque p i j ∧ p j = x := by
  simp [globalView, and_assoc]

theorem mem_viewAt {e e' : P} {i : Fin n} {z : ℝ × ℝ} {c : Fin m} :
    (z, c) ∈ (Revised.viewAt e e' (p i) (globalView col p i)).seen ↔
      ∃ j, j ≠ i ∧ SeesOpaque p i j ∧ Program.unit e e' (p j) = z ∧ col j = c := by
  simp [Revised.viewAt, globalView, and_assoc, and_comm (a := col _ = c)]

/-- **A robot that sees the left diameter robot, and two ends of one level, uses the right
coordinates**: it sees the right diameter robot too. -/
theorem frame_right (H : Diam p a b) {l : Fin n} (ha : l ≠ a) (hs : SeesOpaque p l a)
    (hE : (Revised.viewOf col 1 p l).SameEnds) : SeesOpaque p l b ∧
      Revised.viewOf col 1 p l = Revised.viewAt (p a) (p b) (p l) (globalView col p l) := by
  have hl : leftEnd ((globalView col p l).image Prod.fst) = p a := by
    refine leftEnd_eq (mem_sight.2 ⟨a, ha.symm, hs, rfl⟩) fun q hq hne => ?_
    obtain ⟨j, -, -, rfl⟩ := mem_sight.1 hq
    exact left_lt H fun e => hne (by rw [e])
  rw [viewOf_one, hl] at hE ⊢
  obtain ⟨c, h1, h2⟩ := hE
  obtain ⟨j, hj, hsj, ej, -⟩ := mem_viewAt.1 h1
  obtain ⟨j', hj', hsj', ej', -⟩ := mem_viewAt.1 h2
  have key : ∀ x : Fin n, ∀ v : ℝ, v ≠ 0 →
      Program.unit (p a) (rightEnd ((globalView col p l).image Prod.fst)) (p x) = (v, 0) →
        x = a ∨ x = b := by
    intro x v hv h
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    simp only [Program.unit] at e1 e2
    have hr : radius (p a) (rightEnd ((globalView col p l).image Prod.fst)) ≠ 0 := by
      intro h0; rw [h0, div_zero] at e1; exact hv e1.symm
    have e3 := (div_eq_zero_iff.1 e2).resolve_right hr
    by_contra hx
    rw [not_or] at hx
    linarith [(H.below x hx.1 hx.2).1]
  have hb : l ≠ b ∧ SeesOpaque p l b := by
    rcases key j (-1) (by norm_num) ej with e | e
    · rcases key j' 1 one_ne_zero ej' with e' | e'
      · rw [e] at ej; rw [e', ej] at ej'
        norm_num [endL, endR] at ej'
      · rw [e'] at hj' hsj'; exact ⟨hj'.symm, hsj'⟩
    · rw [e] at hj hsj; exact ⟨hj.symm, hsj⟩
  refine ⟨hb.2, ?_⟩
  have hr : rightEnd ((globalView col p l).image Prod.fst) = p b := by
    refine rightEnd_eq (mem_sight.2 ⟨b, hb.1.symm, hb.2, rfl⟩) fun q hq hne => ?_
    obtain ⟨j, -, -, rfl⟩ := mem_sight.1 hq
    exact lt_right H fun e => hne (by rw [e])
  rw [hr]

/-- A robot in general position is not between two robots in its sight. -/
theorem squeeze_sight (H : Diam p a b) {l i x : Fin n} (hG :
      (Revised.viewAt (p a) (p b) (p l) (globalView col p l)).GeneralPos)
    (hp : Function.Injective p) (hil : i ≠ l) (hi : SeesOpaque p l i) (hxl : x ≠ l)
    (hx : SeesOpaque p l x) {s t d0 d1 : ℝ} (hs : 0 < s) (ht : 0 < t)
    (i0 : p i 0 = p l 0 - t * d0) (i1 : p i 1 = p l 1 - t * d1)
    (x0 : p x 0 = p l 0 + s * d0) (x1 : p x 1 = p l 1 + s * d1) : False := by
  have hr := H.radius_pos
  set r := radius (p a) (p b) with hrd
  set A := (unitOf p a b l).1 with hA
  set B := (unitOf p a b l).2 with hB
  have ui : unitOf p a b i = (A - t * (d0 / r), B - t * (d1 / r)) := by
    refine Prod.ext ?_ ?_
    · simp only [hA, unitOf, Program.unit, i0, ← hrd]; ring
    · simp only [hB, unitOf, Program.unit, i1, ← hrd]; ring
  have ux : unitOf p a b x = (A + s * (d0 / r), B + s * (d1 / r)) := by
    refine Prod.ext ?_ ?_
    · simp only [hA, unitOf, Program.unit, x0, ← hrd]; ring
    · simp only [hB, unitOf, Program.unit, x1, ← hrd]; ring
  have hN : 0 < (d0 / r) ^ 2 + (d1 / r) ^ 2 := by
    by_contra h
    have q0 := sq_nonneg (d0 / r)
    have q1 := sq_nonneg (d1 / r)
    have z0 := pow_eq_zero_iff two_ne_zero |>.1 (show (d0 / r) ^ 2 = 0 by linarith)
    have z1 := pow_eq_zero_iff two_ne_zero |>.1 (show (d1 / r) ^ 2 = 0 by linarith)
    refine hil (hp (unit_inj H (?_ : unitOf p a b i = unitOf p a b l)))
    rw [ui, z0, z1]; simp [hA, hB]
  have hnC : ¬ OnC (unitOf p a b l) := by
    intro hC
    have hC : A ^ 2 + B ^ 2 = 1 := hC
    have h1 := disc_le H i
    have h2 := disc_le H x
    rw [ui] at h1; rw [ux] at h2
    simp only at h1 h2
    have h3 : t * (t * ((d0 / r) ^ 2 + (d1 / r) ^ 2)) ≤ t * (2 * (A * (d0 / r) + B * (d1 / r))) := by
      linarith
    have h4 : s * (s * ((d0 / r) ^ 2 + (d1 / r) ^ 2)) ≤ s * (-(2 * (A * (d0 / r) + B * (d1 / r)))) := by
      linarith
    have h5 := le_of_mul_le_mul_left h3 ht
    have h6 := le_of_mul_le_mul_left h4 hs
    linarith [mul_pos ht hN, mul_pos hs hN]
  have hmem : ∀ y, y ≠ l → SeesOpaque p l y → unitOf p a b y ∈
      insert (Revised.viewAt (p a) (p b) (p l) (globalView col p l)).me
        ((Revised.viewAt (p a) (p b) (p l) (globalView col p l)).seen.image Prod.fst) ∪
        (Revised.viewAt (p a) (p b) (p l) (globalView col p l)).special := fun y hy hsy =>
    Finset.mem_union_left _ (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨(unitOf p a b y, col y), mem_viewAt.2 ⟨y, hy, hsy, rfl, rfl⟩, rfl⟩))
  have hne : ∀ y, y ≠ l → unitOf p a b y ≠ unitOf p a b l := fun y hy e => hy (hp (unit_inj H e))
  have hix : unitOf p a b i ≠ unitOf p a b x := by
    intro e
    rw [ui, ux] at e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only at e1 e2
    have k : s + t ≠ 0 := by linarith
    have z0 := (mul_eq_zero.1 (show (s + t) * (d0 / r) = 0 by linarith)).resolve_left k
    have z1 := (mul_eq_zero.1 (show (s + t) * (d1 / r) = 0 by linarith)).resolve_left k
    rw [z0, z1] at hN; norm_num at hN
  refine ((hG (unitOf p a b l) (Finset.mem_insert_self _ _) hnC _ (hmem i hil hi) (hne i hil)).2 _
    (hmem x hxl hx) (hne x hxl) hix) ?_
  rw [ui, ux]
  simp only [Coll, ← hA, ← hB]
  ring

/-- A robot with a legal view that sees `a` is not between a robot in its sight and any other. -/
theorem squeeze (H : Diam p a b) (hp : Function.Injective p) {i l j : Fin n} (ha : l ≠ a)
    (hL : (Revised.viewOf col 1 p l).Legit) (hsa : SeesOpaque p l a) (hil : l ≠ i) (hjl : l ≠ j)
    (hi : SeesOpaque p l i) (h : Between p i l j) : False := by
  have hF := (frame_right H ha hsa hL.1.1.2.1).2
  rw [hF] at hL
  have hG := hL.1.2.2
  obtain ⟨t, t0, t1, e0, e1⟩ := h
  by_cases hj : SeesOpaque p l j
  · exact squeeze_sight H hG hp hil.symm hi hjl.symm hj (s := 1 - t) (t := t) (d0 := p j 0 - p i 0)
      (d1 := p j 1 - p i 1) (by linarith) t0 (by linarith) (by linarith) (by linarith) (by linarith)
  · obtain ⟨x, h1, -, ⟨u, u0, u1, f0, f1⟩, hx⟩ := nearest hp hj
    refine squeeze_sight H hG hp hil.symm hi h1 hx (s := u * (1 - t)) (t := t) (d0 := p j 0 - p i 0)
      (d1 := p j 1 - p i 1) (mul_pos u0 (by linarith)) t0 (by linarith) (by linarith) ?_ ?_
    · rw [f0, e0]; ring
    · rw [f1, e1]; ring

/-- **In a legal state of the last stage nobody is hidden** (p. 22: "all the robots can see the two
diameter robots").  Robots may be inside. -/
theorem legal_sees (H : Diam p a b) (hp : Function.Injective p)
    (hL : ∀ i, i ≠ a → i ≠ b → (Revised.viewOf col 1 p i).Legit) (i j : Fin n) :
    SeesOpaque p i j := by
  have hA : ∀ i, i ≠ a → SeesOpaque p i a := by
    intro i hi
    by_contra h
    obtain ⟨l, h1, h2, h3, h4⟩ := nearest hp fun h' => h (sees_symm h')
    obtain ⟨n1, n2⟩ := between_ne H h1 h2 h3
    exact squeeze H hp n1 (hL l n1 n2) (sees_symm h4) h1 h2 (sees_symm h4) h3
  by_contra h
  obtain ⟨l, h1, h2, h3, h4⟩ := nearest hp h
  obtain ⟨n1, n2⟩ := between_ne H h1 h2 h3
  exact squeeze H hp n1 (hL l n1 n2) (hA l n1) h1 h2 (sees_symm h4) h3

theorem sees_of_legal (h : Legal col p) (hp : Function.Injective p) (i j : Fin n) :
    SeesOpaque p i j := by
  obtain ⟨a, b, H, -, hL⟩ := h
  exact legal_sees H hp hL i j

/-- With all robots in sight the view is the one in the coordinates of the diameter. -/
theorem viewOf_all (H : Diam p a b) (h : ∀ i j, i ≠ j → SeesOpaque p i j) {i : Fin n} (ha : i ≠ a)
    (hb : i ≠ b) : Revised.viewOf col 1 p i = Revised.viewIn p a b col i := by
  have hV : globalView col p i = allOthers p col i := by
    have := globalView_all (col := col) h i 1
    simpa only [flip_one, Prod.mk.eta, Finset.image_id'] using this
  rw [viewOf_one, hV, (ends H ha hb).1, (ends H ha hb).2, Revised.viewAt_all]

end Sight

/-! ## The colours in the view -/

section Colours

variable {n m : ℕ} {p : Config n} {a b : Fin n} {col : Fin n → Fin m}

theorem mem_seen {i : Fin n} {o : (ℝ × ℝ) × Fin m} : o ∈ (Revised.viewIn p a b col i).seen ↔
    ∃ j, j ≠ i ∧ (unitOf p a b j, col j) = o := by
  simp [Revised.viewIn]

theorem colours (htw : Twice col) (i : Fin n) :
    (Revised.viewIn p a b col i).seen.image Prod.snd = Finset.univ.image col := by
  ext c
  simp only [Finset.mem_image, mem_seen, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨j, -, rfl⟩, h⟩; exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    by_cases e : j = i
    · obtain ⟨j', h1, h2⟩ := htw j
      exact ⟨_, ⟨j', e ▸ h1, rfl⟩, h2.trans h⟩
    · exact ⟨_, ⟨j, e, rfl⟩, h⟩

theorem k_eq (htw : Twice col) (i : Fin n) :
    (Revised.viewIn p a b col i).k = (Finset.univ.image col).card := by
  unfold Revised.View.k; rw [colours htw]

/-- **All robots number the colours alike** (repair G9), by `Codes.number`. -/
theorem rank_eq (H : Diam p a b) (hp : Function.Injective p) (htw : Twice col) {i : Fin n} (ha : i ≠ a)
    (c : Fin m) : (Revised.viewIn p a b col i).rank c = Codes.number col (col a) c := by
  have hL : ∀ c, (endL, c) ∈ (Revised.viewIn p a b col i).seen ↔ c = col a := by
    intro c
    rw [mem_seen]
    constructor
    · rintro ⟨j, -, h⟩
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      rw [← h2, hp (unit_inj H (h1.trans (unitOf_left H).symm))]
    · rintro rfl; exact ⟨a, ha.symm, by rw [unitOf_left H]⟩
  unfold Revised.View.rank Codes.number
  simp only [hL, colours htw, k_eq htw, ne_eq]

end Colours

/-! ## The leader obeys the lowest mark -/

section Leader

variable {m : ℕ} {D : Revised.View m}

theorem mark_unique {v v' : ℕ} (h : D.Mark v) (h' : D.Mark v') : v = v' := by
  obtain ⟨-, o, ho, h1, -, h2⟩ := h
  obtain ⟨-, o', ho', h1', -, h2'⟩ := h'
  have e : o.1.2 = o'.1.2 := le_antisymm (h1 o' ho') (h1' o ho)
  have : D.idx o.1 = D.idx o'.1 := by unfold Revised.View.idx; simp only [e]
  rw [← h2, ← h2', this]

/-- **The only leader goes to the semicircle whose number the lowest mark shows** (p. 15), whatever the
leader's own colour is: it does not see it. -/
theorem lead_reads_mark (hk : 1 < D.k) (hL : D.Legit) (hA : D.Arc D.me) (h1 : D.arcs = ∅)
    (hQ : D.Quiet (D.code D.me)) {v : ℕ} (hv : D.Mark v) (hvk : v < D.k) :
    D.act = .go (D.innerPt v (side D.me)) := by
  have h0 : ¬ D.arcs.Nonempty := by rw [h1]; simp
  have hW : D.onW.Nonempty := by obtain ⟨-, o, ho, -⟩ := hv; exact ⟨o, ho⟩
  have hT : D.Told := by
    have := hL.2; rw [ite_eq_left (Or.inl hA)] at this; exact this.2
  have hex : ∃ v, D.Mark v := ⟨v, hv⟩
  have hf : Nat.find hex = v := mark_unique (Nat.find_spec hex) hv
  unfold Revised.View.act
  rw [ite_eq_right (not_le.2 hk), ite_eq_right (not_not.2 hA.1), ite_eq_right (not_not.2 hL.1.1.1),
    ite_eq_left hA]
  unfold Revised.View.lead
  rw [ite_eq_right (fun h => h0 h.1), ite_eq_left ⟨hL.1.1, Or.inr ⟨hL.1, hT⟩⟩, ite_eq_right h0]
  unfold Revised.View.leadOne
  rw [ite_eq_left ⟨hW, hQ⟩, dite_eq_left hex, hf, ite_eq_left hvk]

/-- The destination on semicircle `j`: below the diameter, at the distance `j / k` from the centre. -/
theorem innerPt_place {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ m) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (D.innerPt j s).1 ^ 2 + (D.innerPt j s).2 ^ 2 = ((j : ℝ) / D.k) ^ 2 ∧
      (0 < D.k → (D.innerPt j s).2 < 0) := by
  obtain ⟨t, ht⟩ : ∃ t, D.innerPt j s = D.cand j s t := by
    unfold Revised.View.innerPt; split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  rw [ht]
  refine ⟨polar_sq hs _ _, fun hk => ?_⟩
  have hn : 0 < D.n := Nat.succ_pos _
  have hI : 0 < D.I := by unfold Revised.View.I; have : 0 < m := by omega
                          positivity
  have hI' : (0 : ℝ) < D.I := by exact_mod_cast hI
  have hn' : (0 : ℝ) < D.n := by exact_mod_cast hn
  have ha : 0 < D.alpha := by unfold Revised.View.alpha; have := Real.pi_pos; positivity
  have hIa : (D.I : ℝ) * D.alpha = Real.pi / 2 := by unfold Revised.View.alpha; field_simp
  have hle : (((j - 1) * (2 * D.n) : ℕ) : ℝ) + 2 * D.n ≤ D.I := by
    have : (j - 1) * (2 * D.n) + 2 * D.n ≤ D.I := by
      calc (j - 1) * (2 * D.n) + 2 * D.n = (j - 1 + 1) * (2 * D.n) := by ring
        _ ≤ m * (2 * D.n) := Nat.mul_le_mul_right _ (by omega)
        _ = D.I := by unfold Revised.View.I; ring
    exact_mod_cast this
  have hq : D.n * D.alpha / ((t : ℝ) + 2) ≤ D.n * D.alpha := by
    apply div_le_self (by positivity)
    have : (0 : ℝ) ≤ t := t.cast_nonneg
    linarith
  have hj' : (0 : ℝ) < j := by exact_mod_cast h1
  have hk' : (0 : ℝ) < D.k := by exact_mod_cast hk
  have hsin : 0 < Real.sin (((j - 1) * (2 * D.n) : ℕ) * D.alpha + D.n * D.alpha / (t + 2)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    have := mul_le_mul_of_nonneg_right hle ha.le
    nlinarith [Real.pi_pos, mul_pos hn' ha]
  show -((j : ℝ) / D.k * Real.sin _) < 0
  exact neg_neg_of_pos (mul_pos (div_pos hj' hk') hsin)

theorem side_of_quiet (h : D.Quiet (D.code D.me)) : side D.me = 1 ∨ side D.me = -1 := by
  refine side_pm ?_
  have h1 : 0 < D.code D.me := h.1
  unfold Revised.View.code at h1
  split_ifs at h1 with h'
  · exact (Nat.find_spec h').2.1
  · exact absurd h1 (lt_irrefl _)

end Leader

/-! ## A stale mark -/

section Stale

variable {n m : ℕ} {p : Config n} {a b : Fin n} {col : Fin n → Fin m}

/-- **A stale mark breaks the last stage.**  In a legal state let robot `i` be the only leader, with a
quiet code, and let the lowest robot of the semicircle be marked `v < k`, where `v` is not the number of
the colour of `i`.  If `i` alone is active, it goes to semicircle `v`.  Then the state is not legal, and
not all robots are on the semicircle. -/
theorem stale_mark (H : Diam p a b) (hc : col a = col b) (htw : Twice col)
    (hp : Function.Injective p) (hL : ∀ i, i ≠ a → i ≠ b → (Revised.viewOf col 1 p i).Legit)
    {i : Fin n} (ha : i ≠ a) (hb : i ≠ b)
    (hA : (Revised.viewIn p a b col i).Arc (Revised.viewIn p a b col i).me)
    (h1 : (Revised.viewIn p a b col i).arcs = ∅)
    (hQ : (Revised.viewIn p a b col i).Quiet
      ((Revised.viewIn p a b col i).code (Revised.viewIn p a b col i).me)) {v : ℕ}
    (hv : (Revised.viewIn p a b col i).Mark v) (hvk : v < (Finset.univ.image col).card)
    (hne : v ≠ Codes.number col (col a) (col i))
    (hp' : Function.Injective (revStep n m col {i} (fun _ => 1) p)) :
    ¬ Legal col (revStep n m col {i} (fun _ => 1) p) ∧
      ¬ Circle (revStep n m col {i} (fun _ => 1) p) := by
  have hsee : ∀ i j, i ≠ j → SeesOpaque p i j := fun i j _ => legal_sees H hp hL i j
  set q := revStep n m col {i} (fun _ => 1) p with hq
  set u := (Revised.viewIn p a b col i).innerPt v (side (Revised.viewIn p a b col i).me) with hu
  have hv0 : 0 < v := by obtain ⟨-, o, -, -, h, -⟩ := hv; exact h
  have hkm : (Finset.univ.image col).card ≤ m := by
    simpa using Finset.card_le_univ (Finset.univ.image col)
  have hK := k_eq (p := p) (a := a) (b := b) htw i
  have hact := lead_reads_mark (D := Revised.viewIn p a b col i) (by omega)
    (viewOf_all H hsee ha hb ▸ hL i ha hb) hA h1 hQ hv (by omega)
  have hpl := innerPt_place (D := Revised.viewIn p a b col i) (j := v) hv0 (by omega) (side_of_quiet hQ)
  rw [← hu, hK] at hpl
  have hr := H.radius_pos
  have hoth : ∀ j, j ≠ i → q j = p j := fun j hj => by
    show Revised.stepOf Revised.revised col {i} (fun _ => 1) p j = p j
    rw [Revised.stepOf, ite_eq_right (by simpa using hj)]
  have hqi : q i = !₂[midX (p a) (p b) + radius (p a) (p b) * u.1,
      p a 1 + radius (p a) (p b) * u.2] := by
    show Revised.stepOf Revised.revised col {i} (fun _ => 1) p i = _
    rw [Revised.stepOf, ite_eq_left (by simp), Revised.destOf, globalView_all hsee]
    show flip 1 (Revised.rule _ _) = _
    simp only [flip_one]
    rw [Revised.rule_below H ha hb, hact]
    rfl
  have hqa : q a = p a := hoth a ha.symm
  have hqb : q b = p b := hoth b hb.symm
  have hu2 := hpl.2 (by omega)
  have hvK : (0 : ℝ) ≤ (v : ℝ) / (Finset.univ.image col).card ∧
      (v : ℝ) / (Finset.univ.image col).card < 1 := by
    have h0 : (0 : ℝ) < (Finset.univ.image col).card := by exact_mod_cast (by omega : 0 < _)
    exact ⟨by positivity, by rw [div_lt_one h0]; exact_mod_cast hvk⟩
  have hlt : u.1 ^ 2 + u.2 ^ 2 < 1 := by rw [hpl.1]; nlinarith [hvK.1, hvK.2]
  have Hq : Diam q a b := by
    refine ⟨by rw [hqa, hqb]; exact H.level, by rw [hqa, hqb]; exact H.left, fun j ja jb => ?_⟩
    rw [hqa, hqb]
    by_cases hj : j = i
    · rw [hj, hqi]
      unfold InDisc
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · nlinarith [mul_pos hr (neg_pos.2 hu2)]
      · nlinarith [mul_pos (pow_pos hr 2) (sub_pos.2 hlt)]
    · rw [hoth j hj]; exact H.below j ja jb
  have hui : unitOf q a b i = u := by
    unfold unitOf Program.unit
    rw [hqa, hqb, hqi]
    refine Prod.ext ?_ ?_
    · simp only [Matrix.cons_val_zero]; field_simp; ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp; ring
  have hnC : ¬ OnC (unitOf q a b i) := by rw [hui]; exact fun h => absurd h hlt.ne
  constructor
  · rintro ⟨a', b', H', -, hL'⟩
    obtain ⟨rfl, rfl⟩ := diam_unique Hq H'
    have hsee' : ∀ i j, i ≠ j → SeesOpaque q i j := fun i j _ => legal_sees Hq hp' hL' i j
    -- the marked robot sees the leader on the wrong semicircle
    obtain ⟨-, o, ho, -⟩ := hv
    have ho2 := Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 ho).1).1
    obtain ⟨j, hji, rfl⟩ := mem_seen.1 ho2.1
    have ja : j ≠ a' := fun e => ho2.2.1 (by rw [e]; exact unitOf_left H)
    have jb : j ≠ b' := fun e => ho2.2.2 (by rw [e]; exact unitOf_right H)
    have hJ := hL' j ja jb
    rw [viewOf_all Hq hsee' ja jb] at hJ
    have hin : (unitOf q a' b' i, col i) ∈ (Revised.viewIn q a' b' col j).inner := by
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨mem_seen.2 ⟨i, hji.symm, rfl⟩, ?_, ?_⟩, fun h => hnC h.1⟩, hnC⟩
      · intro e; exact hnC (by rw [show unitOf q a' b' i = endL from e]; norm_num [OnC, endL])
      · intro e; exact hnC (by rw [show unitOf q a' b' i = endR from e]; norm_num [OnC, endR])
    have hS := (hJ.1.1.2.2.2 _ hin).2
    simp only at hS
    rw [rank_eq Hq hp' htw ja, k_eq htw, hui, hpl.1] at hS
    have h0 : (0 : ℝ) < (Finset.univ.image col).card := by exact_mod_cast (by omega : 0 < _)
    have h2 := (sq_eq_sq₀ (by positivity) (by positivity)).1 hS
    have h3 := (div_left_inj' h0.ne').1 h2
    exact hne (by exact_mod_cast h3)
  · rintro ⟨a', b', H', hC⟩
    obtain ⟨rfl, rfl⟩ := diam_unique Hq H'
    exact hnC (hC i)

end Stale

end

end MobilityMatters.Survey.Separation.Opaque.StageInside
