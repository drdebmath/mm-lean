module

public import MobilityMatters.Survey.PatternFormation.BoseFat.ProtocolTwo

@[expose] public section

/-!
# [Bose2020Fat] Phase 1 repaired, two or more leftmost robots: the lights and the progress

Hub task 6930 (obligations 9 and 10 of the design 6920).  **These are facts about our own repaired
program `BoseFat/ProtocolTwo` and our own invariant `PairInv`, not printed statements of the
paper**; no survey row is booked here.

**The premise `PairStep`** (obligation 8, hub task 6929) is open.  Its first version was refuted
there, and `PairInv` was corrected on 24 Dec 2026 (field `fresh`); this file is over the corrected
`PairInv`.  `pairLights` and `pairAdvances`, whose form the task fixes, are conditional on it.  The
content is in `pairLit_of_stays` and `pairRank_drops_of_stays`, which do not use `PairStep`: they
speak of a run on which `PairInv` holds from some time on, with the discs apart and `TwoBoundary`
not reached (`Stays`).

*Lights.*  While nobody has left the column, every `off` robot between the ends sees a neighbour on
both sides and turns `interior`.  Once an end has left, its nearest robot is `interior`
(`Released`), and the nearest one that is not `interior` sees an `interior` neighbour.  Then an
`off` end sees its neighbour in the column and turns `terminal`, by repair (C) before it moves.

*Rank.*  Suppose the rank never decreases.  Then no end finishes a move that ends in a column
`p j 1 - gapD F` or has length at least `1`.  So every *Look* of an end finds the ends not level
and aims at the left one.  Once both ends have finished their old moves, nobody aims to the left of
both, so the left end stays, the other one reaches it, and the next *Look* finds them level.

| Source | Lean declarations | Status |
| --- | --- | --- |
| neighbours in a column see each other (ours; cf. Bose2020Fat §3.3.1 p. 6) | `sees_column` | PROVED (hypotheses: every third disc is in the column or to its right but not between the two, or is more than `1` further out in height) |
| a robot between the ends turns `interior` (repaired Algorithm 2, p. 5) | `mate_look` | PROVED (hypotheses: `Stand`, light `off`, a visible neighbour on both sides, nobody left of the column or one of them `interior`) |
| an `off` end turns `terminal` (repaired Algorithm 2, p. 5) | `end_off_look` | PROVED (hypotheses: `Stand`, light `off`, all robots between the ends `interior`) |
| destination of a `terminal` end (repaired Algorithm 1 line 5, p. 4, and Algorithm 2, p. 5) | `end_look` | PROVED (hypotheses: `SeesSomeLeft`, `SeesNearRight`, `PairLit`, not `TwoBoundary`, start and state `FatConfig`, start not `MirrorPaired`) |
| level ends far enough from the rest end Phase 1 (cf. Thms 4, 5, pp. 11-13) | `PairLit.boundary` | PROVED (hypotheses: `PairLit`, `FatConfig` twice, not `MirrorPaired p`, level ends, all others at distance `gapD F` or more) |
| the lights get set (ours) | `pairLit_of_stays` | PROVED (hypotheses: `Setting`, `Stays`) |
| the rank decreases (ours) | `pairRank_drops_of_stays` | PROVED (hypotheses: `SeesSomeLeft`, `SeesNearRight`, `Setting`, not `MirrorPaired p`, `Stays`, `PairLit`) |
| obligation 9 of design 6920 (ours; for Thms 4, 5, pp. 11-13) | `pairLights` | PROVED (CONDITIONAL: `SeesSomeLeft`, `SeesNearRight`, `PairStep`; the last is open, hub task 6929) |
| obligation 10 of design 6920 (ours; for Thms 4, 5, pp. 11-13) | `pairAdvances` | PROVED (CONDITIONAL: `SeesSomeLeft`, `SeesNearRight`, `PairStep`; the last is open, hub task 6929) |

`SeesSomeLeft` and `SeesNearRight` are proved in `BoseFat/TwoSight` (hub task 6926), which is not
imported here.
-/

namespace MobilityMatters.Survey.PatternFormation.BoseFat.Two

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs MobilityMatters.Assemble.Plane.FatEventAbs
open Classical

noncomputable section

/-! ## Geometry of the first batch -/

private theorem sq_dist (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  have e := EuclideanSpace.dist_sq_eq x y
  rwa [Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at e

/-- Two discs of one column are at least `2` apart in height. -/
private theorem column_far {x y : P} (h : 2 ≤ dist x y) (h1 : x 1 = y 1) {d : ℝ}
    (hd : d = 1 ∨ d = -1) (hlt : d * x 0 < d * y 0) : d * x 0 + 2 ≤ d * y 0 := by
  have e := sq_dist x y
  rw [h1] at e
  by_contra hc
  rcases hd with rfl | rfl <;> nlinarith

private theorem sign_cancel {d x y : ℝ} (hd : d = 1 ∨ d = -1) (h : d * x = d * y) : x = y := by
  rcases hd with rfl | rfl <;> linarith

private theorem sees_symm {n : ℕ} {c : Config n} {i j : Fin n} (h : SeesFatBoundary c i j) :
    SeesFatBoundary c j i := by
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact ⟨y, hy, x, hx, fun l hj hi => by rw [segment_symm]; exact h l hi hj⟩

/-- **Neighbours in a column see each other** along the left tangent, even when robots further out
in height have already left the column to the left. -/
theorem sees_column {n : ℕ} {c : Config n} {i j : Fin n} {d : ℝ} (hd : d = 1 ∨ d = -1)
    (hij : c i 1 = c j 1) (hlt : d * c i 0 < d * c j 0)
    (h : ∀ l, l ≠ i → l ≠ j →
      (c i 1 ≤ c l 1 ∧ (c l 1 = c i 1 → d * c l 0 < d * c i 0 ∨ d * c j 0 < d * c l 0)) ∨
        d * c l 0 + 1 < d * c i 0 ∨ d * c j 0 + 1 < d * c l 0) : SeesFatBoundary c i j := by
  have hn : ‖pt2 0 (-1)‖ = 1 := norm_pt2 (by norm_num)
  refine ⟨c i + pt2 0 (-1), by simp [hn], c j + pt2 0 (-1), by simp [hn], fun l hi hj =>
    Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro x ⟨hs, hx⟩
  obtain ⟨s, h0, h1, e⟩ := mem_segment_coord hs
  have e0 := e 0; have e1 := e 1
  simp [pt2] at e0 e1
  have hx1 : x 1 = c i 1 - 1 := by rw [e1, hij]; ring
  have hq := sq_dist x (c l)
  have hq' : (x 0 - c l 0) ^ 2 + (x 1 - c l 1) ^ 2 ≤ 1 := by
    rw [← hq]; have := Metric.mem_closedBall.1 hx; nlinarith [dist_nonneg (x := x) (y := c l)]
  have hd2 : d ^ 2 = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hdx : d * x 0 = d * c i 0 + s * (d * c j 0 - d * c i 0) := by rw [e0]; ring
  have hlo : d * c i 0 ≤ d * x 0 := by nlinarith
  have hhi : d * x 0 ≤ d * c j 0 := by nlinarith
  have hsq : (d * x 0 - d * c l 0) ^ 2 = (x 0 - c l 0) ^ 2 := by
    have : (d * x 0 - d * c l 0) ^ 2 = d ^ 2 * (x 0 - c l 0) ^ 2 := by ring
    rw [this, hd2, one_mul]
  rcases h l hi hj with ⟨hl, hb⟩ | hl | hl
  · have a1 : 1 ≤ (x 1 - c l 1) ^ 2 := by nlinarith
    have a2 : (x 0 - c l 0) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have a3 : c l 1 = c i 1 := by
      have := sq_nonneg (x 0 - c l 0)
      nlinarith
    rw [← hsq] at a2
    have a4 : d * x 0 - d * c l 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 a2
    rcases hb a3 with hb | hb <;> linarith
  · nlinarith [sq_nonneg (x 1 - c l 1)]
  · nlinarith [sq_nonneg (x 1 - c l 1)]

/-! ## The first batch from one of its ends -/

/-- `e` is the end of the first batch on the side `-d` and `f` the other end. -/
structure EndSide {n : ℕ} (p : Config n) (a b e f : Fin n) (d : ℝ) : Prop where
  sign : d = 1 ∨ d = -1
  ends : (e = a ∧ f = b) ∨ (e = b ∧ f = a)
  order : d * p e 0 < d * p f 0
  mates : ∀ m, PairMate p a b m → d * p e 0 < d * p m 0 ∧ d * p m 0 < d * p f 0

/-- What `PairInv` says of positions and lights, read from the end `e`. -/
structure Stand {n : ℕ} (F : Multiset P) (p : Config n) (a b e f : Fin n) (d : ℝ)
    (g : GS n (Fin 10)) : Prop where
  sign : d = 1 ∨ d = -1
  ends : (e = a ∧ f = b) ∨ (e = b ∧ f = a)
  ne : e ≠ f
  inj : Function.Injective g.pos
  cls : ∀ l, l = e ∨ l = f ∨ PairMate p a b l ∨ p a 1 < p l 1
  e0 : g.pos e 0 = p e 0
  f0 : g.pos f 0 = p f 0
  e1 : g.pos e 1 ≤ p a 1
  f1 : g.pos f 1 ≤ p a 1
  ef : d * p e 0 + 2 ≤ d * p f 0
  mate : ∀ m, PairMate p a b m → m ≠ e ∧ m ≠ f ∧ g.pos m = p m ∧ p m 1 = p a 1 ∧
    (g.lt m = off ∨ g.lt m = interior) ∧ d * p e 0 + 2 ≤ d * p m 0 ∧ d * p m 0 + 2 ≤ d * p f 0
  out : ∀ l, p a 1 < p l 1 → l ≠ e ∧ l ≠ f ∧ g.pos l = p l ∧ g.lt l = off
  le : g.lt e = off ∨ g.lt e = terminal
  lf : g.lt f = off ∨ g.lt f = terminal
  offe : g.lt e = off → g.pos e 1 = p a 1
  offf : g.lt f = off → g.pos f 1 = p a 1
  near : g.pos e 1 < p a 1 → (∃ m, PairMate p a b m) →
    ∃ m, PairMate p a b m ∧ g.lt m = interior ∧ ∀ m', PairMate p a b m' → d * p m 0 ≤ d * p m' 0
  both : g.pos e 1 < p a 1 ∨ g.pos f 1 < p a 1 → (¬ ∃ m, PairMate p a b m) →
    g.lt e = terminal ∧ g.lt f = terminal

section State

variable {n : ℕ} {F : Multiset P} {rule : Rule n} {p : Config n} {a b e f : Fin n} {d : ℝ}
  {g : GS n (Fin 10)}

/-- The lower end `a` as an `EndSide`. -/
theorem PairInv.sideA (h : PairInv F rule p a b g) : EndSide p a b a b 1 :=
  ⟨Or.inl rfl, Or.inl ⟨rfl, rfl⟩, by linarith [h.order], fun m hm => by
    have := h.between m hm; constructor <;> linarith⟩

/-- The upper end `b` as an `EndSide`. -/
theorem PairInv.sideB (h : PairInv F rule p a b g) : EndSide p a b b a (-1) :=
  ⟨Or.inr rfl, Or.inr ⟨rfl, rfl⟩, by linarith [h.order], fun m hm => by
    have := h.between m hm; constructor <;> linarith⟩

/-- Both ends satisfy `PairEnd`. -/
theorem EndSide.endInv (S : EndSide p a b e f d) (h : PairInv F rule p a b g) :
    PairEnd F rule p a b e g ∧ PairEnd F rule p a b f g := by
  rcases S.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h.endA, h.endB⟩
  · exact ⟨h.endB, h.endA⟩

/-- `PairInv` with the discs apart gives the reading `Stand` from either end. -/
theorem PairInv.stand (h : PairInv F rule p a b g) (hp : FatConfig p) (hg : FatConfig g.pos)
    (S : EndSide p a b e f d) : Stand F p a b e f d g := by
  obtain ⟨he, hf⟩ := S.endInv h
  have pe : p e 1 = p a 1 := by rcases S.ends with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [rfl, h.column.symm]
  have pf : p f 1 = p a 1 := by rcases S.ends with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [h.column.symm, rfl]
  have hne : e ≠ f := fun he => by have := S.order; rw [he] at this; exact lt_irrefl _ this
  have hmne : ∀ m, PairMate p a b m → m ≠ e ∧ m ≠ f := fun m hm => by
    rcases S.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hm.1, hm.2.1⟩, ⟨hm.2.1, hm.1⟩]
  refine
    { sign := S.sign
      ends := S.ends
      ne := hne
      inj := hg.injective
      cls := fun l => ?_
      e0 := he.height
      f0 := hf.height
      e1 := he.high
      f1 := hf.high
      ef := column_far (hp e f hne) (pe.trans pf.symm) S.sign S.order
      mate := fun m hm => ?_
      out := fun l hl => ?_
      le := he.light
      lf := hf.light
      offe := he.offStart
      offf := hf.offStart
      near := fun hlt hm => ?_
      both := fun hlt hm => ?_ }
  · by_cases h1 : l = e
    · exact Or.inl h1
    by_cases h2 : l = f
    · exact Or.inr (Or.inl h2)
    right; right
    rcases (h.first l).lt_or_eq with h3 | h3
    · exact Or.inr h3
    · left
      rcases S.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨h1, h2, h3.symm⟩, ⟨h2, h1, h3.symm⟩]
  · obtain ⟨n1, n2⟩ := hmne m hm
    obtain ⟨m1, m2, -, -⟩ := h.mates m hm
    exact ⟨n1, n2, m1, hm.2.2, m2,
      column_far (hp e m n1.symm) (pe.trans hm.2.2.symm) S.sign (S.mates m hm).1,
      column_far (hp m f n2) (hm.2.2.trans pf.symm) S.sign (S.mates m hm).2⟩
  · obtain ⟨o1, o2, -, -⟩ := h.outside l hl
    refine ⟨fun e => ?_, fun e => ?_, o1, o2⟩
    · rw [e, pe] at hl; exact lt_irrefl _ hl
    · rw [e, pf] at hl; exact lt_irrefl _ hl
  · have hr := (he.released (lt_of_le_of_lt he.destHigh hlt)).1
    obtain ⟨m, hm, hmin⟩ := (Finset.univ.filter fun m => PairMate p a b m).exists_min_image
      (fun m => d * p m 0) (by obtain ⟨m, hm⟩ := hm; exact ⟨m, by simpa using hm⟩)
    have hm' : PairMate p a b m := by simpa using hm
    have hmin' : ∀ m', PairMate p a b m' → d * p m 0 ≤ d * p m' 0 := fun m' h' =>
      hmin m' (by simpa using h')
    refine ⟨m, hm', hr m hm' fun m' h' => ?_, hmin'⟩
    have a1 := (S.mates m hm').1
    have a2 := hmin' m' h'
    rcases S.sign with rfl | rfl
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
  · have : g.lt a = terminal ∧ g.lt b = terminal := by
      rcases hlt with hlt | hlt
      · exact (he.released (lt_of_le_of_lt he.destHigh hlt)).2 hm
      · exact (hf.released (lt_of_le_of_lt hf.destHigh hlt)).2 hm
    rcases S.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [this, this.symm]

/-- Only the lights `off`, `terminal` and `interior` occur. -/
theorem Stand.lights3 (T : Stand F p a b e f d g) (l : Fin n) :
    g.lt l = off ∨ g.lt l = terminal ∨ g.lt l = interior := by
  rcases T.cls l with rfl | rfl | h | h
  · rcases T.le with h | h <;> simp [h]
  · rcases T.lf with h | h <;> simp [h]
  · rcases (T.mate l h).2.2.2.2.1 with h | h <;> simp [h]
  · simp [(T.out l h).2.2.2]

/-- A robot between the ends sees its neighbour towards the end `e`. -/
theorem Stand.mateNeighbour (T : Stand F p a b e f d g) {m : Fin n} (hm : PairMate p a b m)
    (h : g.pos e 1 = p a 1 ∨ ∃ m', PairMate p a b m' ∧ d * p m' 0 < d * p m 0) :
    ∃ j, j ≠ m ∧ g.pos j 1 = p a 1 ∧ d * g.pos j 0 < d * g.pos m 0 ∧
      SeesFatBoundary g.pos m j ∧ (j = e ∨ PairMate p a b j) := by
  obtain ⟨me, mf, mp, m1, -, m2, m3⟩ := T.mate m hm
  obtain ⟨j, hj, hmax⟩ := (Finset.univ.filter fun j => g.pos j 1 = p a 1 ∧
      d * g.pos j 0 < d * p m 0).exists_max_image (fun j => d * g.pos j 0) (by
    rcases h with h | ⟨m', h', hlt⟩
    · exact ⟨e, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [T.e0]
                   exact ⟨h, by linarith⟩⟩
    · obtain ⟨-, -, q, q1, -⟩ := T.mate m' h'
      exact ⟨m', by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [q]
                    exact ⟨q1, hlt⟩⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmax
  obtain ⟨j1, j2⟩ := hj
  have hjm : j ≠ m := fun e => by rw [e, mp] at j2; exact lt_irrefl _ j2
  have hjc : j = e ∨ PairMate p a b j := by
    rcases T.cls j with h | h | h | h
    · exact Or.inl h
    · rw [h, T.f0] at j2; linarith
    · exact Or.inr h
    · rw [(T.out j h).2.2.1] at j1; linarith
  have hstrict : ∀ l, l ≠ j → g.pos l 1 = p a 1 → d * g.pos l 0 < d * p m 0 →
      d * g.pos l 0 < d * g.pos j 0 := fun l hl h1 h2 =>
    lt_of_le_of_ne (hmax l ⟨h1, h2⟩) fun h =>
      hl (T.inj (ext2 (sign_cancel T.sign h) (h1.trans j1.symm)))
  refine ⟨j, hjm, j1, by rwa [mp], sees_symm (sees_column T.sign (by rw [mp, j1, m1])
    (by rwa [mp]) fun l lj lm => ?_), hjc⟩
  rw [mp]
  rcases T.cls l with rfl | rfl | h | h
  · by_cases hl : g.pos l 1 = p a 1
    · exact Or.inl ⟨by rw [hl, j1], fun _ => Or.inl
        (hstrict l lj hl (by rw [T.e0]; linarith))⟩
    · right; left
      have := (T.mate j (hjc.resolve_left lj.symm))
      rw [T.e0, this.2.2.1]; linarith [this.2.2.2.2.2.1]
  · right; right; rw [T.f0]; linarith
  · obtain ⟨-, -, q, q1, -⟩ := T.mate l h
    left
    refine ⟨by rw [j1, q, q1], fun _ => ?_⟩
    rcases lt_trichotomy (d * p l 0) (d * p m 0) with h2 | h2 | h2
    · exact Or.inl (hstrict l lj (by rw [q, q1]) (by rwa [q]))
    · exact absurd (T.inj (ext2 (by rw [q, mp]; exact sign_cancel T.sign h2)
        (by rw [q, q1, mp, m1]))) lm
    · right; rwa [q]
  · obtain ⟨-, -, q, -⟩ := T.out l h
    left
    exact ⟨by rw [j1, q]; exact h.le, fun h' => by rw [q, j1] at h'; linarith⟩

/-- An end that is still in the column sees its neighbour there. -/
theorem Stand.endNeighbour (T : Stand F p a b e f d g) (he : g.pos e 1 = p a 1)
    (h : (∃ m, PairMate p a b m) ∨ g.pos f 1 = p a 1) :
    ∃ j, j ≠ e ∧ g.pos j 1 = p a 1 ∧ SeesFatBoundary g.pos e j ∧
      ((PairMate p a b j) ∨ (j = f ∧ ¬ ∃ m, PairMate p a b m)) := by
  obtain ⟨j, hj, hmin⟩ := (Finset.univ.filter fun j => g.pos j 1 = p a 1 ∧
      j ≠ e).exists_min_image (fun j => d * g.pos j 0) (by
    rcases h with ⟨m', h'⟩ | h
    · obtain ⟨q0, -, q, q1, -⟩ := T.mate m' h'
      exact ⟨m', by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [q]
                    exact ⟨q1, q0⟩⟩
    · exact ⟨f, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                   exact ⟨h, T.ne.symm⟩⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmin
  obtain ⟨j1, j2⟩ := hj
  have hjc : PairMate p a b j ∨ (j = f ∧ ¬ ∃ m, PairMate p a b m) := by
    rcases T.cls j with h | h | h | h
    · exact absurd h j2
    · refine Or.inr ⟨h, ?_⟩
      rintro ⟨m, hm⟩
      obtain ⟨q0, -, q, q1, -, -, q2⟩ := T.mate m hm
      have := hmin m ⟨by rw [q, q1], q0⟩
      rw [h, T.f0, q] at this; linarith
    · exact Or.inl h
    · rw [(T.out j h).2.2.1] at j1; linarith
  have hej : d * p e 0 < d * g.pos j 0 ∧ d * g.pos j 0 ≤ d * p f 0 := by
    rcases hjc with h | ⟨rfl, -⟩
    · obtain ⟨-, -, q, -, -, q1, q2⟩ := T.mate j h; rw [q]; constructor <;> linarith
    · rw [T.f0]; exact ⟨by linarith [T.ef], le_rfl⟩
  have hstrict : ∀ l, l ≠ j → l ≠ e → g.pos l 1 = p a 1 → d * g.pos j 0 < d * g.pos l 0 :=
    fun l hl hle h1 => lt_of_le_of_ne (hmin l ⟨h1, hle⟩) fun h =>
      hl (T.inj (ext2 (sign_cancel T.sign h.symm) (h1.trans j1.symm)))
  refine ⟨j, j2, j1, sees_column T.sign (by rw [he, j1]) (by rw [T.e0]; exact hej.1)
    fun l le lj => ?_, hjc⟩
  rcases T.cls l with h | rfl | h | h
  · exact absurd h le
  · by_cases hl : g.pos l 1 = p a 1
    · exact Or.inl ⟨by rw [hl, he], fun _ => Or.inr (hstrict l lj le hl)⟩
    · right; right
      rcases hjc with h | ⟨h, -⟩
      · obtain ⟨-, -, q, -, -, -, q2⟩ := T.mate j h
        rw [q, T.f0]; linarith
      · exact absurd h.symm lj
  · obtain ⟨-, -, q, q1, -⟩ := T.mate l h
    exact Or.inl ⟨by rw [he, q, q1], fun _ => Or.inr (hstrict l lj le (by rw [q, q1]))⟩
  · obtain ⟨-, -, q, -⟩ := T.out l h
    exact Or.inl ⟨by rw [he, q]; exact h.le, fun h' => by rw [q, he] at h'; linarith⟩

end State

/-! ## Reading a view -/

/-- The view of robot `i` in the state `g`, read in the frame `Fr`. -/
abbrev eyeView {n : ℕ} (Fr : Frame) (g : GS n (Fin 10)) (i : Fin n) : FView 0 :=
  reindexPlaneView (a := .both) (j := 0) (oview .unlimited (fatSight n) Fr (cur g) i)

/-- The coordinates of a one-axis frame of scale `1`. -/
private theorem frame_spec {Fr : Frame} (h : Fr.R 0 1 = 0 ∧ Fr.R 1 1 = 1 ∧ Fr.scale = 1) :
    ∃ o o0 s : ℝ, (s = 1 ∨ s = -1) ∧ (∀ x, Fr.toLocal x 1 = x 1 - o) ∧
      (∀ x, Fr.toLocal x 0 = s * (x 0 - o0)) ∧ ∀ y, Fr.toGlobal y 1 = y 1 + o := by
  obtain ⟨h0, h1, hs⟩ := h
  have k := congrFun (congrFun Fr.orthogonal 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1] at k
  have k0 := congrFun (congrFun Fr.orthogonal 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, k] at k0
  have ax := toLocal_axis h0 h1 hs
  refine ⟨Fr.origin 1, Fr.origin 0, Fr.R 0 0, ?_, ax, fun x => ?_, fun y => ?_⟩
  · exact mul_self_eq_one_iff.1 k0
  · simp [Frame.toLocal, k, h0, hs]
  · have := ax (Fr.toGlobal y)
    rw [Frame.toLocal_toGlobal] at this; linarith

private theorem mem_eye {n : ℕ} {Fr : Frame} {g : GS n (Fin 10)} {i : Fin n}
    (hinj : Function.Injective g.pos) {q : P × Fin 10} :
    q ∈ lights (eyeView Fr g i) ↔
      ∃ j, j ≠ i ∧ SeesFatBoundary g.pos i j ∧ q = (Fr.toLocal (g.pos j), g.lt j) := by
  refine mem_lights.trans ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨j, hj, -, rfl⟩ := h
  intro he
  have := congrArg Fr.toGlobal he
  simp only [Frame.toGlobal_toLocal] at this
  exact hj (hinj this)

section Rules

variable {F : Multiset P} {v : FView 0}

private theorem dispatch_one (p2 s2 : PatternRule)
    (hl : light v = off ∨ light v = terminal ∨ light v = interior)
    (hq : ∀ q ∈ lights v, q.2 = off ∨ q.2 = terminal ∨ q.2 = interior)
    (h5 : ¬ lineFiveTwo F v) : dispatchTwo p2 s2 F v = phaseOneTwo F v := by
  have k1 : ∀ c : Fin 10, (c = off ∨ c = terminal ∨ c = interior) → c ≠ leader ∧ c ≠ done ∧
      ¬ phaseTwoColour c := by unfold phaseTwoColour; decide
  have h2 : ¬ stageTwoRoute v := by
    rintro (h | h | ⟨q, hq', h⟩ | ⟨q, hq', h⟩)
    · exact (k1 _ hl).1 h
    · exact (k1 _ hl).2.1 h
    · exact (k1 _ (hq q hq')).1 h
    · exact (k1 _ (hq q hq')).2.1 h
  have h3 : ¬ phaseTwoRouteTwo F v := by
    rintro (h | h | ⟨q, hq', h⟩)
    · exact h5 h
    · exact (k1 _ hl).2.2 h
    · exact (k1 _ (hq q hq')).2.2 h
  unfold dispatchTwo
  rw [ite_eq_right h2, ite_eq_right h3]

private theorem not_five_of_off (h : light v = off) : ¬ lineFiveTwo F v := fun h' =>
  absurd (h.symm.trans h'.1) (by decide)

private theorem rule_mate (h0 : light v = off) (h1 : ¬ aloneInBatch v) (h2 : ¬ isTerminal v)
    (h3 : firstBatch v ∨ onLineWith v interior) : (phaseOneTwo F v).1 = interior := by
  unfold phaseOneTwo
  rw [ite_eq_right (fun h => h1 h.2.2),
    ite_eq_right (fun h => absurd (h0.symm.trans h.1) (by decide))]
  unfold phaseOne
  dsimp only
  rw [ite_eq_left h0, ite_eq_right (fun h => h1 h.2)]
  by_cases hf : firstBatch v
  · rw [ite_eq_left hf, ite_eq_right h2]
  · rw [ite_eq_right hf, ite_eq_left (h3.resolve_left hf), ite_eq_left h2]

private theorem rule_end_off (h0 : light v = off) (h1 : ¬ aloneInBatch v) (h2 : isTerminal v)
    (h3 : firstBatch v ∨ (onLineWith v interior ∧ (leftOf v).card = 1 ∧
      ∀ q ∈ leftOf v, q.2 = terminal)) : (phaseOneTwo F v).1 = terminal := by
  unfold phaseOneTwo
  rw [ite_eq_right (fun h => h1 h.2.2),
    ite_eq_right (fun h => absurd (h0.symm.trans h.1) (by decide))]
  unfold phaseOne
  dsimp only
  rw [ite_eq_left h0, ite_eq_right (fun h => h1 h.2)]
  by_cases hf : firstBatch v
  · rw [ite_eq_left hf, ite_eq_left h2]
  · obtain ⟨h4, h5⟩ := h3.resolve_left hf
    rw [ite_eq_right hf, ite_eq_left h4, ite_eq_right (not_not.2 h2), ite_eq_left h5]

private theorem ter_ne_off : ¬ (terminal : Fin 10) = off := by decide

private theorem rule_release (h0 : light v = terminal) (h1 : onLineWith v interior) :
    phaseOneTwo F v = (terminal, leftBy v (gapD F)) := by
  unfold phaseOneTwo
  rw [ite_eq_right (fun h => ter_ne_off (h0.symm.trans h.1)),
    ite_eq_right (fun h => h.2.2.1 h1)]
  unfold phaseOne
  dsimp only
  rw [ite_eq_right (fun h => ter_ne_off (h0.symm.trans h)), ite_eq_left h0, ite_eq_left h1]

private theorem rule_gap (h0 : light v = terminal) (h1 : ¬ onLineWith v interior)
    (h2 : onLineWith v terminal) (h3 : gapRight v (gapD F) < gapD F) :
    phaseOneTwo F v = (terminal, leftBy v (gapD F - gapRight v (gapD F))) := by
  unfold phaseOneTwo
  rw [ite_eq_right (fun h => ter_ne_off (h0.symm.trans h.1)), ite_eq_right (fun h => h.2.2.2 h2)]
  unfold phaseOne
  dsimp only
  rw [ite_eq_right (fun h => ter_ne_off (h0.symm.trans h)), ite_eq_left h0, ite_eq_right h1,
    ite_eq_left h2, ite_eq_left h3]

private theorem alone_not_line (h : aloneInBatch v) (c : Fin 10) : ¬ onLineWith v c :=
  fun ⟨q, hq, h1, _⟩ => h q hq h1

private theorem rule_align (h0 : light v = terminal) (h1 : aloneInBatch v)
    (h2 : ∃ q ∈ leftOf v, q.2 = terminal) :
    phaseOneTwo F v = (terminal, leftBy v (gapLeftTerminal v)) := by
  unfold phaseOneTwo
  rw [ite_eq_right (fun h => ter_ne_off (h0.symm.trans h.1)), ite_eq_right (fun h => h.2.1 h1)]
  unfold phaseOne
  dsimp only
  rw [ite_eq_right (fun h => ter_ne_off (h0.symm.trans h)), ite_eq_left h0,
    ite_eq_right (alone_not_line h1 _), ite_eq_right (alone_not_line h1 _), ite_eq_left h2]

private theorem rule_wait (h0 : light v = terminal) (h1 : aloneInBatch v)
    (h2 : ¬ ∃ q ∈ leftOf v, q.2 = terminal) : phaseOneTwo F v = stay v := by
  unfold phaseOneTwo
  rw [ite_eq_right (fun h => ter_ne_off (h0.symm.trans h.1)), ite_eq_right (fun h => h.2.1 h1)]
  unfold phaseOne
  dsimp only
  rw [ite_eq_right (fun h => ter_ne_off (h0.symm.trans h)), ite_eq_left h0,
    ite_eq_right (alone_not_line h1 _), ite_eq_right (alone_not_line h1 _), ite_eq_right h2]

end Rules

/-! ## What a robot of the first batch computes on a fresh *Look* -/

section Looks

variable {n : ℕ} {F : Multiset P} {p : Config n} {a b e f : Fin n} {d : ℝ} {g : GS n (Fin 10)}
  {Fr : Frame}

/-- The dispatcher on a view of the state. -/
private theorem run_eq (p2 s2 : PatternRule) (T : Stand F p a b e f d g) (i : Fin n)
    (h5 : ¬ lineFiveTwo F (eyeView Fr g i)) :
    runRuleTwo p2 s2 F (oview .unlimited (fatSight n) Fr (cur g) i) =
      phaseOneTwo F (eyeView Fr g i) :=
  dispatch_one p2 s2 (T.lights3 i) (fun q hq => by
    obtain ⟨j, -, -, rfl⟩ := (mem_eye T.inj).1 hq; exact T.lights3 j) h5

/-- **An `off` robot between the ends turns `interior`** when it has a neighbour in the column on
both sides, and either nobody has left the column or one of the neighbours is `interior`. -/
theorem mate_look (p2 s2 : PatternRule) (hF : Fr.R 0 1 = 0 ∧ Fr.R 1 1 = 1 ∧ Fr.scale = 1)
    (T : Stand F p a b e f d g) {m j k : Fin n} (hm : PairMate p a b m) (h0 : g.lt m = off)
    (hj : j ≠ m ∧ g.pos j 1 = p a 1 ∧ g.pos j 0 < g.pos m 0 ∧ SeesFatBoundary g.pos m j)
    (hk : k ≠ m ∧ g.pos k 1 = p a 1 ∧ g.pos m 0 < g.pos k 0 ∧ SeesFatBoundary g.pos m k)
    (h : (∀ l, p a 1 ≤ g.pos l 1) ∨ g.lt j = interior ∨ g.lt k = interior) :
    (runRuleTwo p2 s2 F (oview .unlimited (fatSight n) Fr (cur g) m)).1 = interior := by
  obtain ⟨o, o0, s, hs, ax, ht, -⟩ := frame_spec hF
  have hl : light (eyeView Fr g m) = off := h0
  have hx : g.pos m 1 = p a 1 := by
    obtain ⟨-, -, q, q1, -⟩ := T.mate m hm; rw [q, q1]
  have own1 : (eyeView Fr g m).own 1 = p a 1 - o := by rw [← hx]; exact ax _
  have own0 : (eyeView Fr g m).own 0 = s * (g.pos m 0 - o0) := ht _
  have vj : (Fr.toLocal (g.pos j), g.lt j) ∈ lights (eyeView Fr g m) :=
    (mem_eye T.inj).2 ⟨j, hj.1, hj.2.2.2, rfl⟩
  have vk : (Fr.toLocal (g.pos k), g.lt k) ∈ lights (eyeView Fr g m) :=
    (mem_eye T.inj).2 ⟨k, hk.1, hk.2.2.2, rfl⟩
  have lj : Fr.toLocal (g.pos j) 1 = (eyeView Fr g m).own 1 := by rw [own1, ax, hj.2.1]
  have lk : Fr.toLocal (g.pos k) 1 = (eyeView Fr g m).own 1 := by rw [own1, ax, hk.2.1]
  rw [run_eq p2 s2 T m (not_five_of_off hl)]
  refine rule_mate hl (fun hal => hal _ vj lj) ?_ ?_
  · rintro (hter | hter)
    · have h1 := hter _ vj lj
      have h2 := hter _ vk lk
      simp only [ht, own0] at h1 h2
      rcases hs with rfl | rfl <;> linarith [hj.2.2.1, hk.2.2.1]
    · have h1 := hter _ vj lj
      have h2 := hter _ vk lk
      simp only [ht, own0] at h1 h2
      rcases hs with rfl | rfl <;> linarith [hj.2.2.1, hk.2.2.1]
  · rcases h with h | h | h
    · left
      intro q hq
      obtain ⟨l, -, -, rfl⟩ := (mem_eye T.inj).1 hq
      show _ ≤ Fr.toLocal (g.pos l) 1
      rw [own1, ax]; linarith [h l]
    · exact Or.inr ⟨_, vj, lj, h⟩
    · exact Or.inr ⟨_, vk, lk, h⟩

/-- **An `off` end turns `terminal`** once all robots between the ends are `interior`. -/
theorem end_off_look (p2 s2 : PatternRule) (hF : Fr.R 0 1 = 0 ∧ Fr.R 1 1 = 1 ∧ Fr.scale = 1)
    (T : Stand F p a b e f d g) (hint : ∀ m, PairMate p a b m → g.lt m = interior)
    (h0 : g.lt e = off) :
    (runRuleTwo p2 s2 F (oview .unlimited (fatSight n) Fr (cur g) e)).1 = terminal := by
  obtain ⟨o, o0, s, hs, ax, ht, -⟩ := frame_spec hF
  have hl : light (eyeView Fr g e) = off := h0
  have hx : g.pos e 1 = p a 1 := T.offe h0
  have own1 : (eyeView Fr g e).own 1 = p a 1 - o := by rw [← hx]; exact ax _
  have own0 : (eyeView Fr g e).own 0 = s * (p e 0 - o0) := by rw [← T.e0]; exact ht _
  have hcase : (∃ m, PairMate p a b m) ∨ g.pos f 1 = p a 1 := by
    by_contra hc
    push Not at hc
    have := (T.both (Or.inr (lt_of_le_of_ne T.f1 hc.2)) (by push Not; exact hc.1)).1
    exact ter_ne_off (this.symm.trans h0)
  obtain ⟨j, j1, j2, j3, j4⟩ := T.endNeighbour hx hcase
  have vj : (Fr.toLocal (g.pos j), g.lt j) ∈ lights (eyeView Fr g e) :=
    (mem_eye T.inj).2 ⟨j, j1, j3, rfl⟩
  have lj : Fr.toLocal (g.pos j) 1 = (eyeView Fr g e).own 1 := by rw [own1, ax, j2]
  have habove : ∀ q ∈ lights (eyeView Fr g e), q.1 1 = (eyeView Fr g e).own 1 →
      ∃ l, q.1 0 = s * (g.pos l 0 - o0) ∧ d * p e 0 < d * g.pos l 0 := by
    intro q hq hq1
    obtain ⟨l, le, -, rfl⟩ := (mem_eye T.inj).1 hq
    refine ⟨l, ht _, ?_⟩
    simp only [ax, own1] at hq1
    rcases T.cls l with h | rfl | h | h
    · exact absurd h le
    · rw [T.f0]; linarith [T.ef]
    · obtain ⟨-, -, q, -, -, q2, -⟩ := T.mate l h; rw [q]; linarith
    · rw [(T.out l h).2.2.1] at hq1; linarith
  rw [run_eq p2 s2 T e (not_five_of_off hl)]
  refine rule_end_off hl (fun hal => hal _ vj lj) ?_ ?_
  · by_cases hsd : s = d
    · right
      intro q hq hq1
      obtain ⟨l, h1, h2⟩ := habove q hq hq1
      rw [h1, own0, hsd]; linarith
    · left
      have : s = -d := by rcases hs with rfl | rfl <;> rcases T.sign with rfl | rfl <;> simp_all
      intro q hq hq1
      obtain ⟨l, h1, h2⟩ := habove q hq hq1
      rw [h1, own0, this]; linarith
  · by_cases hfb : firstBatch (eyeView Fr g e)
    · exact Or.inl hfb
    right
    have hleft : ∀ l, g.pos l 1 < p a 1 → l = f := fun l hl => by
      rcases T.cls l with rfl | h | h | h
      · linarith
      · exact h
      · obtain ⟨-, -, q, q1, -⟩ := T.mate l h; rw [q, q1] at hl; exact absurd hl (lt_irrefl _)
      · rw [(T.out l h).2.2.1] at hl; linarith
    have hin : ∀ q ∈ leftOf (eyeView Fr g e), q = (Fr.toLocal (g.pos f), g.lt f) ∧
        g.pos f 1 < p a 1 := by
      intro q hq
      obtain ⟨hq, hq1⟩ := Finset.mem_filter.1 hq
      obtain ⟨l, -, -, rfl⟩ := (mem_eye T.inj).1 hq
      simp only [ax, own1] at hq1
      have hlt : g.pos l 1 < p a 1 := by linarith
      obtain rfl := hleft l hlt
      exact ⟨rfl, hlt⟩
    obtain ⟨q, hq, hq1⟩ : ∃ q ∈ lights (eyeView Fr g e), q.1 1 < (eyeView Fr g e).own 1 := by
      unfold firstBatch at hfb; push Not at hfb; exact hfb
    have hq2 : q ∈ leftOf (eyeView Fr g e) := Finset.mem_filter.2 ⟨hq, hq1⟩
    obtain ⟨hqf, hfl⟩ := hin q hq2
    have hft : g.lt f = terminal := T.lf.resolve_left fun h => by linarith [T.offf h]
    refine ⟨⟨_, vj, lj, ?_⟩, ?_, fun q' hq' => ?_⟩
    · rcases j4 with h | ⟨rfl, -⟩
      · exact hint j h
      · linarith
    · refine Finset.card_eq_one.2 ⟨q, Finset.eq_singleton_iff_unique_mem.2 ⟨hq2, fun q' hq' => ?_⟩⟩
      rw [(hin q' hq').1, hqf]
    · rw [(hin q' hq').1]; exact hft

private theorem gapD_big (F : Multiset P) : 2 < gapD F := by
  have : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  unfold gapD; linarith

/-- A mirror pairing after both ends moved left together is one of the start. -/
private theorem mirror_back (T : Stand F p a b e f d g) (hpx : p e 1 = p f 1)
    (hx : g.pos e 1 = g.pos f 1) (hr : ∀ l, l ≠ e → l ≠ f → g.pos e 1 < g.pos l 1)
    (h : MirrorPaired g.pos) : MirrorPaired p := by
  obtain ⟨c, σ, h1, h2, h3, h4⟩ := h
  have hf : ∀ i, p i 0 = g.pos i 0 ∧ (i ≠ e → i ≠ f → p i = g.pos i) := fun i => by
    rcases T.cls i with rfl | rfl | h | h
    · exact ⟨T.e0.symm, fun h => absurd rfl h⟩
    · exact ⟨T.f0.symm, fun _ h => absurd rfl h⟩
    · rw [(T.mate i h).2.2.1]; exact ⟨rfl, fun _ _ => rfl⟩
    · rw [(T.out i h).2.2.1]; exact ⟨rfl, fun _ _ => rfl⟩
  have hx1 : ∀ i, g.pos (σ i) 1 = g.pos i 1 := fun i => by rw [h4 i]; simp [Symmetry.northMirror]
  have hx0 : ∀ i, g.pos (σ i) 0 = 2 * c - g.pos i 0 := fun i => by
    rw [h4 i]; simp [Symmetry.northMirror]
  have se : σ e = f := by
    by_contra hc
    have := hr _ (h1 e) hc
    rw [hx1] at this; exact lt_irrefl _ this
  have sf : σ f = e := by rw [← se, h2]
  refine ⟨c, σ, h1, h2, fun i => by rw [(hf i).1]; exact h3 i, fun i => ext2 ?_ ?_⟩
  · rw [(hf (σ i)).1, hx0, ← (hf i).1]; simp [Symmetry.northMirror]
  · show p (σ i) 1 = p i 1
    by_cases i1 : i = e
    · rw [i1, se, hpx]
    by_cases i2 : i = f
    · rw [i2, sf, hpx]
    have i3 : σ i ≠ e := fun h => i2 (by rw [← se, ← h, h2])
    have i4 : σ i ≠ f := fun h => i1 (by rw [← sf, ← h, h2])
    rw [(hf _).2 i3 i4, (hf _).2 i1 i2, hx1]

/-- **The end of Phase 1**: with the lights set, both ends in one column and every other robot at
distance at least `gapD F` to the right of it, `TwoBoundary` holds. -/
theorem PairLit.boundary {rule : Rule n} (h : PairLit F rule p a b g) (hp : FatConfig p)
    (hg : FatConfig g.pos) (hmir : ¬ MirrorPaired p) (S : EndSide p a b e f d)
    (hx : g.pos e 1 = g.pos f 1)
    (hr : ∀ l, l ≠ e → l ≠ f → g.pos e 1 + gapD F ≤ g.pos l 1) : TwoBoundary F rule g := by
  obtain ⟨hI, la, lb, lm⟩ := h
  have T := hI.stand hp hg S
  have hD := gapD_big F
  obtain ⟨Ie, If⟩ := S.endInv hI
  have hle : g.lt e = terminal ∧ g.lt f = terminal := by
    rcases S.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨la, lb⟩, ⟨lb, la⟩]
  have hpx : p e 1 = p f 1 := by
    rcases S.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hI.column, hI.column.symm]
  have hgoal : g.pos e 1 ≤ goalX F p a b := by
    unfold goalX
    split_ifs with h1 h2
    · obtain ⟨m, hm⟩ := h1
      obtain ⟨m1, m2, m3, m4, -⟩ := T.mate m hm
      have := hr m m1 m2
      rw [m3, m4] at this; linarith
    · refine le_min T.e1 ?_
      have : g.pos e 1 + gapD F ≤ (rightRobots p a).inf' h2 (fun i => p i 1) :=
        Finset.le_inf' _ _ fun i hi => by
          obtain ⟨m1, m2, m3, -⟩ := T.out i (Finset.mem_filter.1 hi).2
          rw [← m3]; exact hr i m1 m2
      linarith
    · exact T.e1
  have rest : ∀ i, PairEnd F rule p a b i g → g.lt i = terminal → g.pos i 1 ≤ goalX F p a b →
      heldLight rule g i = g.lt i ∧ heldDest rule g i = g.pos i := fun i Ii li hi =>
    ⟨Ii.held.elim id fun h => h.trans li.symm,
      ext2 (Ii.destHeight.trans Ii.height.symm) (le_antisymm Ii.destHigh (hi.trans Ii.destLow))⟩
  refine ⟨⟨e, f, T.ne, hx, hle.1, hle.2, hr, ?_⟩, fun hm => hmir (mirror_back T hpx hx
    (fun l h1 h2 => by linarith [hr l h1 h2]) hm), hg, pendingNoops_iff.2 fun i => ?_⟩
  · by_cases hm : ∃ m, PairMate p a b m
    · refine ⟨interior, Or.inr rfl, fun i i1 i2 => ?_⟩
      rcases T.cls i with h | h | h | h
      · exact absurd h i1
      · exact absurd h i2
      · obtain ⟨-, -, q, q1, -⟩ := T.mate i h
        rw [lm i h, ite_eq_left]
        intro j j1 j2
        rw [q, q1]
        rcases T.cls j with h | h | h | h
        · exact absurd h j1
        · exact absurd h j2
        · rw [(T.mate j h).2.2.1, (T.mate j h).2.2.2.1]
        · rw [(T.out j h).2.2.1]; exact h.le
      · obtain ⟨m, hm⟩ := hm
        obtain ⟨m1, m2, m3, m4, -⟩ := T.mate m hm
        obtain ⟨-, -, q, q1⟩ := T.out i h
        rw [q1, ite_eq_right]
        intro hall
        have := hall m m1 m2
        rw [q, m3, m4] at this; linarith
    · refine ⟨off, Or.inl rfl, fun i i1 i2 => ?_⟩
      rw [ite_self]
      rcases T.cls i with h | h | h | h
      · exact absurd h i1
      · exact absurd h i2
      · exact absurd ⟨i, h⟩ hm
      · exact (T.out i h).2.2.2
  · rcases T.cls i with rfl | rfl | h | h
    · exact rest _ Ie hle.1 hgoal
    · exact rest _ If hle.2 (hx ▸ hgoal)
    · obtain ⟨m1, -, m3, m4⟩ := hI.mates i h
      exact ⟨m3.elim id fun h' => h'.trans (lm i h).symm, m4.trans m1.symm⟩
    · obtain ⟨m1, m2, m3, m4⟩ := hI.outside i h
      exact ⟨m3.trans m2.symm, m4.trans m1.symm⟩

/-- **Where a `terminal` end goes on a fresh *Look*** when the lights are set and Phase 1 is not
over: to a point at distance exactly `gapD F` to the left of the column of some robot, strictly to
the left of itself; or, when the two ends are not level, to the column of the left one. -/
theorem end_look (hG : SeesSomeLeft) (hN : SeesNearRight) (p2 s2 : PatternRule)
    (hF : Fr.R 0 1 = 0 ∧ Fr.R 1 1 = 1 ∧ Fr.scale = 1) {rule : Rule n}
    (h : PairLit F rule p a b g) (hB : ¬ TwoBoundary F rule g) (hp : FatConfig p)
    (hg : FatConfig g.pos) (hmir : ¬ MirrorPaired p) (S : EndSide p a b e f d) :
    let x := Fr.toGlobal
      (runRuleTwo p2 s2 F (oview .unlimited (fatSight n) Fr (cur g) e)).2 1
    (x < g.pos e 1 ∧ ∃ j, x = p j 1 - gapD F) ∨
      (x = min (g.pos e 1) (g.pos f 1) ∧ g.pos e 1 ≠ g.pos f 1) := by
  intro x
  have T := h.1.stand hp hg S
  have hD := gapD_big F
  obtain ⟨o, o0, s, hs, ax, ht, gl⟩ := frame_spec hF
  have hle : g.lt e = terminal ∧ g.lt f = terminal := by
    rcases S.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨h.2.1, h.2.2.1⟩, ⟨h.2.2.1, h.2.1⟩]
  have hl : light (eyeView Fr g e) = terminal := hle.1
  have own1 : (eyeView Fr g e).own 1 = g.pos e 1 - o := ax _
  have hxe : x = (runRuleTwo p2 s2 F (oview .unlimited (fatSight n) Fr (cur g) e)).2 1 + o := gl _
  have vis : ∀ j, j ≠ e → SeesFatBoundary g.pos e j →
      (Fr.toLocal (g.pos j), g.lt j) ∈ lights (eyeView Fr g e) := fun j h1 h2 =>
    (mem_eye T.inj).2 ⟨j, h1, h2, rfl⟩
  have lby : ∀ r, (leftBy (eyeView Fr g e) r) 1 + o = g.pos e 1 - r := fun r => by
    show (eyeView Fr g e).own 1 - r + o = _; rw [own1]; ring
  -- a visible robot, not `terminal` or not level, that is nearer than `gapD F` refutes line 5
  have nofive : (∃ j, j ≠ e ∧ SeesFatBoundary g.pos e j ∧ g.pos j 1 < g.pos e 1 + gapD F ∧
      (g.lt j ≠ terminal ∨ g.pos j 1 ≠ g.pos e 1)) → ¬ lineFiveTwo F (eyeView Fr g e) := by
    rintro ⟨j, j1, j2, j3, j4⟩ ⟨-, q, -, q1, q2, q3, -⟩
    have := q3 _ (vis j j1 j2) fun hq => by
      rw [← hq] at q1 q2
      simp only [ax, own1] at q1
      exact j4.elim (fun h => h q2) fun h => h (by linarith)
    simp only [ax, own1] at this
    linarith
  by_cases hc : g.pos e 1 = p a 1 ∧ ∃ m, PairMate p a b m
  · -- still in the column with robots between the ends
    obtain ⟨hx, hm⟩ := hc
    obtain ⟨j, j1, j2, j3, j4⟩ := T.endNeighbour hx (Or.inl hm)
    have hjm : PairMate p a b j := j4.elim id fun h => absurd hm h.2
    have hji : g.lt j = interior := h.2.2.2 j hjm
    have h5 := nofive ⟨j, j1, j3, by linarith, Or.inl (by rw [hji]; decide)⟩
    have hline : onLineWith (eyeView Fr g e) interior :=
      ⟨_, vis j j1 j3, by simp only [ax, own1]; rw [j2, hx], hji⟩
    left
    rw [hxe, run_eq p2 s2 T e h5, rule_release hl hline]
    show (leftBy _ _) 1 + o < _ ∧ ∃ j, (leftBy _ _) 1 + o = _
    rw [lby]
    exact ⟨by linarith, j, by rw [hjm.2.2, hx]⟩
  -- now only the ends can be in the column of `e` or to its left
  have hright : ∀ l, l ≠ e → l ≠ f → g.pos e 1 < g.pos l 1 := fun l l1 l2 => by
    rcases T.cls l with h | h | h | h
    · exact absurd h l1
    · exact absurd h l2
    · obtain ⟨-, -, q, q1, -⟩ := T.mate l h
      rw [q, q1]
      exact lt_of_le_of_ne T.e1 fun h' => hc ⟨h', l, h⟩
    · rw [(T.out l h).2.2.1]; exact lt_of_le_of_lt T.e1 h
  have hpos : ∀ l, l ≠ e → l ≠ f → g.pos l = p l := fun l l1 l2 => by
    rcases T.cls l with h | h | h | h
    · exact absurd h l1
    · exact absurd h l2
    · exact (T.mate l h).2.2.1
    · exact (T.out l h).2.2.1
  rcases lt_trichotomy (g.pos f 1) (g.pos e 1) with hfe | hfe | hfe
  · -- `f` is further left: align
    right
    have halone : aloneInBatch (eyeView Fr g e) := by
      intro q hq hq1
      obtain ⟨l, l1, -, rfl⟩ := (mem_eye T.inj).1 hq
      simp only [ax, own1] at hq1
      by_cases l2 : l = f
      · rw [l2] at hq1; linarith
      · linarith [hright l l1 l2]
    have h5 : ¬ lineFiveTwo F (eyeView Fr g e) := fun ⟨_, q, hq, hq1, _⟩ => halone q hq hq1
    obtain ⟨j, j1, j2⟩ := hG n g.pos e hg ⟨f, hfe⟩
    have hjf : j = f := by
      by_contra hj
      have := hright j (fun h => by rw [h] at j1; exact lt_irrefl _ j1) hj
      linarith
    rw [hjf] at j2
    have hmem : (Fr.toLocal (g.pos f), g.lt f) ∈
        (leftOf (eyeView Fr g e)).filter fun q => q.2 = terminal :=
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨vis f T.ne.symm j2, by
        simp only [ax, own1]; linarith⟩, hle.2⟩
    have hall : ∀ q ∈ (leftOf (eyeView Fr g e)).filter fun q => q.2 = terminal,
        q.1 1 = g.pos f 1 - o := by
      intro q hq
      obtain ⟨hq, hq1⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hq).1
      obtain ⟨l, l1, -, rfl⟩ := (mem_eye T.inj).1 hq
      simp only [ax, own1] at hq1 ⊢
      by_cases l2 : l = f
      · rw [l2]
      · linarith [hright l l1 l2]
    have hgap : gapLeftTerminal (eyeView Fr g e) = g.pos e 1 - g.pos f 1 := by
      unfold gapLeftTerminal
      dsimp only
      rw [dite_eq_left ⟨_, hmem⟩]
      have : ((leftOf (eyeView Fr g e)).filter fun q => q.2 = terminal).sup' ⟨_, hmem⟩
          (fun q => q.1 1) = g.pos f 1 - o :=
        le_antisymm (Finset.sup'_le _ _ fun q hq => (hall q hq).le)
          ((hall _ hmem).ge.trans (Finset.le_sup' (fun q : P × Fin 10 => q.1 1) hmem))
      rw [this, own1]; ring
    refine ⟨?_, hfe.ne'⟩
    rw [hxe, run_eq p2 s2 T e h5, rule_align hl halone
      ⟨_, (Finset.mem_filter.1 hmem).1, hle.2⟩]
    show (leftBy _ _) 1 + o = _
    rw [lby, hgap, min_eq_right hfe.le]; ring
  · -- level ends: the gap to the next robot is too small, since Phase 1 is not over
    left
    have hnear : ∃ j, g.pos e 1 < g.pos j 1 ∧ g.pos j 1 < g.pos e 1 + gapD F := by
      by_contra hno
      push Not at hno
      exact hB (h.boundary hp hg hmir S hfe.symm fun l l1 l2 => hno l (hright l l1 l2))
    obtain ⟨j, j1, j2, j3⟩ := hN n g.pos e f (gapD F) hg hD T.ne hfe.symm
      (fun i => by
        by_cases i1 : i = e
        · rw [i1]
        by_cases i2 : i = f
        · rw [i2, hfe]
        exact (hright i i1 i2).le)
      (fun i hi => by
        by_contra hc'
        push Not at hc'
        linarith [hright i hc'.1 hc'.2]) hnear
    have hje : j ≠ e := fun h => by rw [h] at j1; exact lt_irrefl _ j1
    have h5 := nofive ⟨j, hje, j3, j2, Or.inr j1.ne'⟩
    have hsee : SeesFatBoundary g.pos e f :=
      sees_column T.sign hfe.symm (by rw [T.e0, T.f0]; linarith [T.ef]) fun l l1 l2 =>
        Or.inl ⟨(hright l l1 l2).le, fun h => by linarith [hright l l1 l2]⟩
    have hter : onLineWith (eyeView Fr g e) terminal :=
      ⟨_, vis f T.ne.symm hsee, by simp only [ax, own1]; rw [hfe], hle.2⟩
    have hnint : ¬ onLineWith (eyeView Fr g e) interior := by
      rintro ⟨q, hq, hq1, hq2⟩
      obtain ⟨l, l1, -, rfl⟩ := (mem_eye T.inj).1 hq
      simp only [ax, own1] at hq1 hq2
      by_cases l2 : l = f
      · rw [l2, hle.2] at hq2; exact absurd hq2 (by decide)
      · linarith [hright l l1 l2]
    have hjr : (Fr.toLocal (g.pos j), g.lt j) ∈ rightOf (eyeView Fr g e) :=
      Finset.mem_filter.2 ⟨vis j hje j3, by simp only [ax, own1]; linarith⟩
    obtain ⟨q, hq, hqe⟩ := Finset.exists_mem_eq_inf' ⟨_, hjr⟩ (fun q : P × Fin 10 => q.1 1)
    have hqj : q.1 1 ≤ g.pos j 1 - o := by
      rw [← hqe, ← ax]; exact Finset.inf'_le (fun q : P × Fin 10 => q.1 1) hjr
    have hgap : gapRight (eyeView Fr g e) (gapD F) = q.1 1 - (g.pos e 1 - o) := by
      unfold gapRight; rw [dite_eq_left ⟨_, hjr⟩, hqe, own1]
    obtain ⟨hq', hq1⟩ := Finset.mem_filter.1 hq
    obtain ⟨l, l1, -, rfl⟩ := (mem_eye T.inj).1 hq'
    simp only [ax, own1] at hq1 hqj hgap
    have l2 : l ≠ f := fun h => by rw [h] at hq1; linarith
    have hlt : gapRight (eyeView Fr g e) (gapD F) < gapD F := by rw [hgap]; linarith
    rw [hxe, run_eq p2 s2 T e h5, rule_gap hl hnint hter hlt]
    show (leftBy _ _) 1 + o < _ ∧ ∃ j, (leftBy _ _) 1 + o = _
    rw [lby]
    exact ⟨by linarith, l, by rw [hgap, ← hpos l l1 l2]; ring⟩
  · -- `e` is the left one: wait
    right
    have halone : aloneInBatch (eyeView Fr g e) := by
      intro q hq hq1
      obtain ⟨l, l1, -, rfl⟩ := (mem_eye T.inj).1 hq
      simp only [ax, own1] at hq1
      by_cases l2 : l = f
      · rw [l2] at hq1; linarith
      · linarith [hright l l1 l2]
    have h5 : ¬ lineFiveTwo F (eyeView Fr g e) := fun ⟨_, q, hq, hq1, _⟩ => halone q hq hq1
    have hno : ¬ ∃ q ∈ leftOf (eyeView Fr g e), q.2 = terminal := by
      rintro ⟨q, hq, -⟩
      obtain ⟨hq, hq1⟩ := Finset.mem_filter.1 hq
      obtain ⟨l, l1, -, rfl⟩ := (mem_eye T.inj).1 hq
      simp only [ax, own1] at hq1
      by_cases l2 : l = f
      · rw [l2] at hq1; linarith
      · linarith [hright l l1 l2]
    refine ⟨?_, hfe.ne⟩
    rw [hxe, run_eq p2 s2 T e h5, rule_wait hl halone hno, min_eq_left hfe.le]
    show (eyeView Fr g e).own 1 + o = _
    rw [own1]; ring

end Looks

/-! ## One robot across events, and one full cycle -/

section Cycle

variable {n : ℕ} {rule : Rule n}

/-- One event of the repaired program's fat model: `gstep` with the fat sight and moves of length at
least `1`. -/
abbrev fatStep (rule : Rule n) (g : GS n (Fin 10)) (fr : Fin n → Frame) (tr : Fin n → ℝ)
    (e : Ev n P) : GS n (Fin 10) := gstep .unlimited (fatSight n) (.nonRigid 1) rule g fr tr e

private theorem st_moving {g : GS n (Fin 10)} {fr : Fin n → Frame} {tr : Fin n → ℝ} {e : Ev n P}
    {j : Fin n} {y : P} (h : g.ph j = .moving y) :
    (fatStep rule g fr tr e).ph j = .moving y ∨
      (e = .arrive j ∧ (fatStep rule g fr tr e).ph j = .idle ∧ (fatStep rule g fr tr e).pos j = y) := by
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl h
  · left
    by_cases hij : i = j
    · subst hij; simp [fatStep, gstep, h]
    · cases hp : g.ph i <;> simp [fatStep, gstep, hp, Function.update_of_ne (Ne.symm hij), h]
  · left
    by_cases hij : i = j
    · subst hij; simp [fatStep, gstep, h]
    · cases hp : g.ph i <;> simp [fatStep, gstep, hp, Function.update_of_ne (Ne.symm hij), h]
  · left; cases hp : g.ph i <;> simp [fatStep, gstep, hp, h]; split_ifs <;> simp [h]
  · by_cases hij : i = j
    · subst hij; right; simp [fatStep, gstep, h]
    · left; cases hp : g.ph i <;> simp [fatStep, gstep, hp, Function.update_of_ne (Ne.symm hij), h]

private theorem st_pos {g : GS n (Fin 10)} {fr : Fin n → Frame} {tr : Fin n → ℝ} {e : Ev n P}
    {j : Fin n} : (fatStep rule g fr tr e).pos j = g.pos j ∨
      ∃ y, g.ph j = .moving y ∧ (fatStep rule g fr tr e).pos j ∈ segment ℝ (g.pos j) y := by
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl rfl
  · left; cases hp : g.ph i <;> simp [fatStep, gstep, hp]
  · left; cases hp : g.ph i <;> simp [fatStep, gstep, hp]
  · by_cases hij : i = j
    · subst hij
      cases hp : g.ph i with
      | idle => left; simp [fatStep, gstep, hp]
      | looked _ _ _ => left; simp [fatStep, gstep, hp]
      | moving y =>
        by_cases hq : q ∈ segment ℝ (g.pos i) y
        · right; exact ⟨y, rfl, by simp [fatStep, gstep, hp, hq]⟩
        · left; simp [fatStep, gstep, hp, hq]
    · left; cases hp : g.ph i <;> simp [fatStep, gstep, hp]
      split_ifs <;> simp [Function.update_of_ne (Ne.symm hij)]
  · by_cases hij : i = j
    · subst hij
      cases hp : g.ph i with
      | idle => left; simp [fatStep, gstep, hp]
      | looked _ _ _ => left; simp [fatStep, gstep, hp]
      | moving y =>
        right; exact ⟨y, rfl, by simpa [fatStep, gstep, hp] using right_mem_segment ℝ (g.pos i) y⟩
    · left; cases hp : g.ph i <;> simp [fatStep, gstep, hp, Function.update_of_ne (Ne.symm hij)]

private theorem st_lt {g : GS n (Fin 10)} {fr : Fin n → Frame} {tr : Fin n → ℝ} {e : Ev n P}
    {j : Fin n} : (fatStep rule g fr tr e).lt j = g.lt j ∨
      (fatStep rule g fr tr e).lt j = heldLight rule g j := by
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl rfl
  · left; cases hp : g.ph i <;> simp [fatStep, gstep, hp]
  · by_cases hij : i = j
    · subst hij
      cases hp : g.ph i with
      | idle => left; simp [fatStep, gstep, hp]
      | moving _ => left; simp [fatStep, gstep, hp]
      | looked Fr τ cf => right; simp [fatStep, gstep, hp, heldLight]
    · left; cases hp : g.ph i <;> simp [fatStep, gstep, hp, Function.update_of_ne (Ne.symm hij)]
  · left; cases hp : g.ph i <;> simp [fatStep, gstep, hp]; split_ifs <;> simp
  · left; cases hp : g.ph i <;> simp [fatStep, gstep, hp]

variable {g : ℕ → GS n (Fin 10)} {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ}
  {ev : ℕ → Ev n P}

/-- Every robot takes a *Look* after any time. -/
theorem next_look (hR : FatRun rule g fr tr ev) (i : Fin n) (T : ℕ) :
    ∃ l ≥ T, (g l).ph i = .idle ∧ ev l = .look i := by
  obtain ⟨t₁, ht₁, he₁, y₁, hy₁⟩ := hR.fair i T
  have hidle : (g (t₁ + 1)).ph i = .idle := by rw [hR.step, he₁]; exact gstep_arrive_idle hy₁
  obtain ⟨t₂, ht₂, -, y₂, hy₂⟩ := hR.fair i (t₁ + 1)
  have key : ∀ k s, (g s).ph i = .idle → (g (s + k)).ph i = .moving y₂ →
      ∃ l ≥ s, (g l).ph i = .idle ∧ ev l = .look i := by
    intro k
    induction k with
    | zero => intro s h1 h2; rw [Nat.add_zero, h1] at h2; cases h2
    | succ k ih =>
      intro s h1 h2
      rcases gstep_ph_idle (vis := .unlimited) (sight := fatSight n) (mv := .nonRigid 1)
        (rule := rule) (fr := fr s) (tr := tr s) (e := ev s) h1 with h | ⟨h, -⟩
      · rw [← hR.step] at h
        obtain ⟨l, hl, h'⟩ := ih (s + 1) h (by rwa [show s + 1 + k = s + (k + 1) by ring])
        exact ⟨l, by omega, h'⟩
      · exact ⟨s, le_rfl, h1, h⟩
  obtain ⟨l, hl, h⟩ := key (t₂ - (t₁ + 1)) (t₁ + 1) hidle
    (by rwa [show t₁ + 1 + (t₂ - (t₁ + 1)) = t₂ by omega])
  exact ⟨l, by omega, h⟩

/-- **A cycle runs to its end**: after a *Look* the robot takes the light that the rule computes on
that snapshot, and later stands at the stopping point of its move. -/
theorem cycle (hR : FatRun rule g fr tr ev) {i : Fin n} {l : ℕ} (h1 : (g l).ph i = .idle)
    (h2 : ev l = .look i) :
    (∃ c > l, (g c).lt i = (rule (oview .unlimited (fatSight n) (fr l i) (cur (g l)) i)).1) ∧
      ∃ r > l, (g r).pos i = stopPoint ((g l).pos i)
        ((fr l i).toGlobal (rule (oview .unlimited (fatSight n) (fr l i) (cur (g l)) i)).2)
        (tr l i) 1 := by
  have h3 : (g (l + 1)).ph i = .looked (fr l i) (tr l i) (cur (g l)) := by
    rw [hR.step, h2]; simp [gstep, h1]
  obtain ⟨t₂, ht₂, -, y₂, hy₂⟩ := hR.fair i (l + 1)
  obtain ⟨c, c1, -, c3, c4⟩ := compute_after hR (t₂ - (l + 1)) (l + 1) h3
    (by rwa [show l + 1 + (t₂ - (l + 1)) = t₂ by omega])
  refine ⟨⟨c + 1, by omega, light_after hR c3 c4⟩, ?_⟩
  have h5 := target_after hR c3 c4
  obtain ⟨t₃, ht₃, he₃, -⟩ := hR.fair i (c + 1)
  have key : ∀ k s Y, (g s).ph i = .moving Y → ev (s + k) = .arrive i →
      ∃ r > s, (g r).pos i = Y := by
    intro k
    induction k with
    | zero =>
      intro s Y h1 h2
      refine ⟨s + 1, by omega, ?_⟩
      rw [hR.step, show ev s = .arrive i from h2]; simp [gstep, h1]
    | succ k ih =>
      intro s Y h1 h2
      rcases st_moving (rule := rule) (fr := fr s) (tr := tr s) (e := ev s) h1 with h | ⟨-, -, h⟩
      · obtain ⟨r, hr, h'⟩ := ih (s + 1) Y (by rw [hR.step]; exact h)
          (by rwa [show s + 1 + k = s + (k + 1) by ring])
        exact ⟨r, by omega, h'⟩
      · exact ⟨s + 1, by omega, by rw [hR.step]; exact h⟩
  obtain ⟨r, hr, h'⟩ := key (t₃ - (c + 1)) (c + 1) _ h5
    (by rwa [show c + 1 + (t₃ - (c + 1)) = t₃ by omega])
  exact ⟨r, by omega, h'⟩

end Cycle

/-! ## The rank of an end -/

section Rank

variable {n : ℕ} {F : Multiset P} {p : Config n} {a b : Fin n} {x y : ℝ}

/-- The rank of an end is monotone in its horizontal coordinate. -/
theorem endRank_mono (h : x ≤ y) : endRank F p a b x ≤ endRank F p a b y := by
  unfold endRank
  refine Nat.add_le_add (Nat.ceil_mono (by linarith)) (Finset.card_le_card fun j hj => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  linarith

/-- Reaching a column `p j 1 - gapD F` from its right lowers the rank. -/
theorem endRank_column {j : Fin n} (h : p j 1 - gapD F < x) :
    endRank F p a b (p j 1 - gapD F) < endRank F p a b x := by
  unfold endRank
  refine Nat.add_lt_add_of_le_of_lt (Nat.ceil_mono (by linarith)) (Finset.card_lt_card ?_)
  refine Finset.ssubset_iff_of_subset (fun i hi => ?_) |>.2 ⟨j, by simpa using h, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  linarith

/-- A move of length at least `1` lowers the rank. -/
theorem endRank_unit (h0 : goalX F p a b ≤ x) (h : x + 1 ≤ y) :
    endRank F p a b x < endRank F p a b y := by
  unfold endRank
  refine Nat.add_lt_add_of_lt_of_le ?_ (Finset.card_le_card fun j hj => ?_)
  · have h1 : ⌈x - goalX F p a b + 1⌉₊ = ⌈x - goalX F p a b⌉₊ + 1 :=
      Nat.ceil_add_one (by linarith)
    have h2 : ⌈x - goalX F p a b + 1⌉₊ ≤ ⌈y - goalX F p a b⌉₊ := Nat.ceil_mono (by linarith)
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    linarith

end Rank

/-! ## Progress of a run on which `PairInv` holds -/

/-- From time `t` on the run satisfies `PairInv`, the discs are apart and Phase 1 is not over. -/
def Stays {n : ℕ} (F : Multiset P) (rule : Rule n) (p : Config n) (a b : Fin n)
    (g : ℕ → GS n (Fin 10)) (t : ℕ) : Prop :=
  ∀ s ≥ t, PairInv F rule p a b (g s) ∧ FatConfig (g s).pos ∧ ¬ TwoBoundary F rule (g s)

section Progress

variable {n : ℕ} {F : Multiset P} {p : Config n} {a b e f : Fin n} {d : ℝ} {rule : Rule n}
  {g : ℕ → GS n (Fin 10)} {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P} {t : ℕ}

private theorem Stays.mono (h : Stays F rule p a b g t) {s : ℕ} (hs : t ≤ s) :
    Stays F rule p a b g s := fun r hr => h r (hs.trans hr)

private theorem interior_stays (hR : FatRun rule g fr tr ev) (h : Stays F rule p a b g t)
    {m : Fin n} (hm : PairMate p a b m) {s s' : ℕ} (hs : t ≤ s) (hss : s ≤ s')
    (h0 : (g s).lt m = interior) : (g s').lt m = interior := by
  induction s', hss using Nat.le_induction with
  | base => exact h0
  | succ r hr ih =>
    rw [hR.step]
    rcases st_lt (rule := rule) (g := g r) (fr := fr r) (tr := tr r) (e := ev r) (j := m)
      with h1 | h1
    · exact h1.trans ih
    · rcases ((h r (hs.trans hr)).1.mates m hm).2.2.1 with h2 | h2
      · exact h1.trans (h2.trans ih)
      · exact h1.trans h2

private theorem terminal_stays (hR : FatRun rule g fr tr ev) (h : Stays F rule p a b g t)
    (S : EndSide p a b e f d) {s s' : ℕ} (hs : t ≤ s) (hss : s ≤ s')
    (h0 : (g s).lt e = terminal) : (g s').lt e = terminal := by
  induction s', hss using Nat.le_induction with
  | base => exact h0
  | succ r hr ih =>
    rw [hR.step]
    rcases st_lt (rule := rule) (g := g r) (fr := fr r) (tr := tr r) (e := ev r) (j := e)
      with h1 | h1
    · exact h1.trans ih
    · rcases (S.endInv (h r (hs.trans hr)).1).1.held with h2 | h2
      · exact h1.trans (h2.trans ih)
      · exact h1.trans h2

/-- One event moves an end towards its held destination. -/
private theorem step_between (hR : FatRun rule g fr tr ev) (h : Stays F rule p a b g t)
    (S : EndSide p a b e f d) {s : ℕ} (hs : t ≤ s) :
    heldDest rule (g s) e 1 ≤ (g (s + 1)).pos e 1 ∧ (g (s + 1)).pos e 1 ≤ (g s).pos e 1 := by
  have hd := (S.endInv (h s hs).1).1.destHigh
  rw [hR.step]
  rcases st_pos (rule := rule) (g := g s) (fr := fr s) (tr := tr s) (e := ev s) (j := e)
    with h1 | ⟨y, h1, h2⟩
  · rw [show (gstep _ _ _ _ _ _ _ _).pos e = _ from h1]; exact ⟨hd, le_rfl⟩
  · have hy : heldDest rule (g s) e = y := by simp only [heldDest, h1]
    rw [hy] at hd ⊢
    obtain ⟨r, r0, r1, hr⟩ := mem_segment_coord h2
    have := hr 1
    constructor <;> · rw [show (gstep _ _ _ _ _ _ _ _).pos e 1 = _ from this]; nlinarith

private theorem pos_anti (hR : FatRun rule g fr tr ev) (h : Stays F rule p a b g t)
    (S : EndSide p a b e f d) {s s' : ℕ} (hs : t ≤ s) (hss : s ≤ s') :
    (g s').pos e 1 ≤ (g s).pos e 1 := by
  induction s', hss using Nat.le_induction with
  | base => exact le_rfl
  | succ r hr ih => exact (step_between hR h S (hs.trans hr)).2.trans ih

end Progress

section Lights

variable {n : ℕ} {F : Multiset P} {p : Config n} {a b : Fin n} {p2 s2 : PatternRule}
  {g : ℕ → GS n (Fin 10)} {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P} {t : ℕ}

/-- The robots between the ends that are not yet `interior`. -/
def unlit (p : Config n) (a b : Fin n) (g : GS n (Fin 10)) : Finset (Fin n) :=
  Finset.univ.filter fun m => PairMate p a b m ∧ g.lt m ≠ interior

private theorem mem_unlit {g : GS n (Fin 10)} {m : Fin n} :
    m ∈ unlit p a b g ↔ PairMate p a b m ∧ g.lt m ≠ interior := by simp [unlit]

/-- As long as some robot between the ends is not `interior`, one more of them turns `interior`. -/
private theorem unlit_drops (S : Setting p2 s2 F p g fr tr ev)
    (h : Stays F (runRuleTwo p2 s2 F) p a b g t) (hne : (unlit p a b (g t)).Nonempty) :
    ∃ t' ≥ t, (unlit p a b (g t')).card < (unlit p a b (g t)).card := by
  have hR := S.run
  have SA := (h t le_rfl).1.sideA
  have SB := (h t le_rfl).1.sideB
  have hsub : ∀ s ≥ t, unlit p a b (g s) ⊆ unlit p a b (g t) := fun s hs m hm => by
    rw [mem_unlit] at hm ⊢
    exact ⟨hm.1, fun h' => hm.2 (interior_stays hR h hm.1 le_rfl hs h')⟩
  have win : ∀ s ≥ t, ∀ m ∈ unlit p a b (g t), (g s).lt m = interior →
      ∃ t' ≥ t, (unlit p a b (g t')).card < (unlit p a b (g t)).card := fun s hs m hm h' =>
    ⟨s, hs, Finset.card_lt_card (Finset.ssubset_iff_of_subset (hsub s hs) |>.2
      ⟨m, hm, fun h'' => (mem_unlit.1 h'').2 h'⟩)⟩
  -- the common end of both cases: `m` looks at time `l` with good neighbours
  have go : ∀ l ≥ t, ∀ m ∈ unlit p a b (g t), (g l).ph m = .idle → ev l = .look m →
      (g l).lt m = off →
      ((g l).pos a 1 = p a 1 ∨ ∃ m', PairMate p a b m' ∧ 1 * p m' 0 < 1 * p m 0) →
      ((g l).pos b 1 = p a 1 ∨ ∃ m', PairMate p a b m' ∧ -1 * p m' 0 < -1 * p m 0) →
      (((g l).pos a 1 = p a 1 ∧ (g l).pos b 1 = p a 1) ∨
        ((g l).pos a 1 < p a 1 ∧ ∀ m', PairMate p a b m' → 1 * p m' 0 < 1 * p m 0 →
          (g l).lt m' = interior) ∨
        ((g l).pos b 1 < p a 1 ∧ ∀ m', PairMate p a b m' → -1 * p m' 0 < -1 * p m 0 →
          (g l).lt m' = interior)) →
      ∃ t' ≥ t, (unlit p a b (g t')).card < (unlit p a b (g t)).card := by
    intro l hl m hm h1 h2 h3 ha hb hc
    obtain ⟨hI, hg, -⟩ := h l hl
    have TA := hI.stand S.fat hg SA
    have TB := hI.stand S.fat hg SB
    have hmm := (mem_unlit.1 hm).1
    obtain ⟨j, j1, j2, j3, j4, j5⟩ := TA.mateNeighbour hmm ha
    obtain ⟨k, k1, k2, k3, k4, k5⟩ := TB.mateNeighbour hmm hb
    have hmp := (TA.mate m hmm).2.2.1
    obtain ⟨⟨c, c1, c2⟩, -⟩ := cycle hR h1 h2
    refine win c (by omega) m hm (c2.trans (mate_look p2 s2 (S.axis l m) TA hmm h3
      ⟨j1, j2, by linarith, j4⟩ ⟨k1, k2, by linarith, k4⟩ ?_))
    rcases hc with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
    · left
      intro i
      rcases TA.cls i with rfl | rfl | h | h
      · exact c1.ge
      · exact c2.ge
      · rw [(TA.mate i h).2.2.1, (TA.mate i h).2.2.2.1]
      · rw [(TA.out i h).2.2.1]; exact h.le
    · right; left
      have hj : PairMate p a b j := j5.resolve_left fun h => by rw [h] at j2; linarith
      rw [(TA.mate j hj).2.2.1, hmp] at j3
      exact c2 j hj j3
    · right; right
      have hk : PairMate p a b k := k5.resolve_left fun h => by rw [h] at k2; linarith
      rw [(TA.mate k hk).2.2.1, hmp] at k3
      exact c2 k hk k3
  have hoff : ∀ l ≥ t, ∀ m ∈ unlit p a b (g t), (g l).lt m = interior ∨ (g l).lt m = off :=
    fun l hl m hm => ((h l hl).1.mates m (mem_unlit.1 hm).1).2.1.symm
  -- the case that an end `e` has left the column at time `s`
  have moved : ∀ e f d, EndSide p a b e f d → ∀ s ≥ t, (g s).pos e 1 < p a 1 →
      ∃ m ∈ unlit p a b (g t), ∀ l ≥ s, ∀ m', PairMate p a b m' → d * p m' 0 < d * p m 0 →
        (g l).lt m' = interior := by
    intro e f d hS s hs _
    by_cases hemp : (unlit p a b (g s)).Nonempty
    · obtain ⟨m, hm, hmin⟩ := (unlit p a b (g s)).exists_min_image (fun m => d * p m 0) hemp
      refine ⟨m, hsub s hs hm, fun l hl m' h' hlt => ?_⟩
      by_contra hc
      have : m' ∈ unlit p a b (g s) :=
        mem_unlit.2 ⟨h', fun h'' => hc (interior_stays hR h h' hs hl h'')⟩
      linarith [hmin m' this]
    · obtain ⟨m, hm⟩ := hne
      refine ⟨m, hm, fun l hl m' h' _ => interior_stays hR h h' hs hl ?_⟩
      by_contra hc
      exact hemp ⟨m', mem_unlit.2 ⟨h', hc⟩⟩
  -- the nearest robot to an end that has left is `interior`, hence not `m`
  have side : ∀ e f d, EndSide p a b e f d → ∀ l ≥ t, ∀ m, PairMate p a b m →
      (g l).lt m = off → (g l).pos e 1 = p a 1 ∨
        ∃ m', PairMate p a b m' ∧ d * p m' 0 < d * p m 0 := by
    intro e f d hS l hl m hm hmo
    obtain ⟨hI, hg, -⟩ := h l hl
    have T := hI.stand S.fat hg hS
    rcases T.e1.lt_or_eq with h1 | h1
    · obtain ⟨m0, m1, m2, m3⟩ := T.near h1 ⟨m, hm⟩
      refine Or.inr ⟨m0, m1, lt_of_le_of_ne (m3 m hm) fun h' => ?_⟩
      have : m0 = m := S.inj (ext2 (sign_cancel hS.sign h') (m1.2.2.trans hm.2.2.symm))
      rw [this, hmo] at m2; exact absurd m2 (by decide)
    · exact Or.inl h1
  by_cases hmv : ∃ s ≥ t, (g s).pos a 1 < p a 1 ∨ (g s).pos b 1 < p a 1
  · obtain ⟨s, hs, hmv⟩ := hmv
    rcases hmv with hmv | hmv
    · obtain ⟨m, hm, hbelow⟩ := moved a b 1 SA s hs hmv
      obtain ⟨l, hl, h1, h2⟩ := next_look hR m s
      have hlt := hs.trans hl
      rcases hoff l hlt m hm with h3 | h3
      · exact win l hlt m hm h3
      have hmm := (mem_unlit.1 hm).1
      exact go l hlt m hm h1 h2 h3 (side _ _ _ SA l hlt m hmm h3) (side _ _ _ SB l hlt m hmm h3)
        (Or.inr (Or.inl ⟨lt_of_le_of_lt (pos_anti hR h SA hs hl) hmv, hbelow l hl⟩))
    · obtain ⟨m, hm, hbelow⟩ := moved b a (-1) SB s hs hmv
      obtain ⟨l, hl, h1, h2⟩ := next_look hR m s
      have hlt := hs.trans hl
      rcases hoff l hlt m hm with h3 | h3
      · exact win l hlt m hm h3
      have hmm := (mem_unlit.1 hm).1
      exact go l hlt m hm h1 h2 h3 (side _ _ _ SA l hlt m hmm h3) (side _ _ _ SB l hlt m hmm h3)
        (Or.inr (Or.inr ⟨lt_of_le_of_lt (pos_anti hR h SB hs hl) hmv, hbelow l hl⟩))
  · push Not at hmv
    obtain ⟨m, hm⟩ := hne
    obtain ⟨l, hl, h1, h2⟩ := next_look hR m t
    rcases hoff l hl m hm with h3 | h3
    · exact win l hl m hm h3
    have ea : (g l).pos a 1 = p a 1 := le_antisymm (h l hl).1.endA.high (hmv l hl).1
    have eb : (g l).pos b 1 = p a 1 := le_antisymm (h l hl).1.endB.high (hmv l hl).2
    exact go l hl m hm h1 h2 h3 (Or.inl ea) (Or.inl eb) (Or.inl ⟨ea, eb⟩)

/-- **The lights of the first batch get set** on every run that keeps `PairInv` (no use of
`PairStep`). -/
theorem pairLit_of_stays (S : Setting p2 s2 F p g fr tr ev)
    (h : Stays F (runRuleTwo p2 s2 F) p a b g t) :
    ∃ t' ≥ t, PairLit F (runRuleTwo p2 s2 F) p a b (g t') := by
  have hR := S.run
  have mates : ∀ N t, Stays F (runRuleTwo p2 s2 F) p a b g t → (unlit p a b (g t)).card ≤ N →
      ∃ t' ≥ t, ∀ m, PairMate p a b m → (g t').lt m = interior := by
    intro N
    induction N with
    | zero =>
      intro t _ hN
      refine ⟨t, le_rfl, fun m hm => ?_⟩
      by_contra hc
      have : m ∈ unlit p a b (g t) := mem_unlit.2 ⟨hm, hc⟩
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hN)] at this
      exact absurd this (Finset.notMem_empty _)
    | succ N ih =>
      intro t ht hN
      rcases (unlit p a b (g t)).eq_empty_or_nonempty with he | he
      · exact ih t ht (by rw [he]; simp)
      · obtain ⟨t', h1, h2⟩ := unlit_drops S ht he
        obtain ⟨t'', h3, h4⟩ := ih t' (ht.mono h1) (by omega)
        exact ⟨t'', h1.trans h3, h4⟩
  obtain ⟨u, hu, hint⟩ := mates _ t h le_rfl
  have ends : ∀ e f d, EndSide p a b e f d → ∃ v ≥ u, (g v).lt e = terminal := by
    intro e f d hS
    obtain ⟨l, hl, h1, h2⟩ := next_look hR e u
    obtain ⟨hI, hg, -⟩ := h l (hu.trans hl)
    have T := hI.stand S.fat hg hS
    rcases T.le with h3 | h3
    · obtain ⟨⟨c, c1, c2⟩, -⟩ := cycle hR h1 h2
      exact ⟨c, by omega, c2.trans (end_off_look p2 s2 (S.axis l e) T
        (fun m hm => interior_stays hR h hm hu hl (hint m hm)) h3)⟩
    · exact ⟨l, hl, h3⟩
  have SA := (h t le_rfl).1.sideA
  have SB := (h t le_rfl).1.sideB
  obtain ⟨v, hv, h1⟩ := ends _ _ _ SA
  obtain ⟨w, hw, h2⟩ := ends _ _ _ SB
  have hm : t ≤ max v w := hu.trans (hv.trans (le_max_left _ _))
  exact ⟨max v w, hm, (h _ hm).1, terminal_stays hR h SA (hu.trans hv) (le_max_left _ _) h1,
    terminal_stays hR h SB (hu.trans hw) (le_max_right _ _) h2,
    fun m hm' => interior_stays hR h hm' hu (hv.trans (le_max_left _ _)) (hint m hm')⟩

end Lights

/-! ## With the lights set the rank decreases -/

section Advance

variable {n : ℕ} {F : Multiset P} {p : Config n} {a b e f : Fin n} {d : ℝ} {p2 s2 : PatternRule}
  {g : ℕ → GS n (Fin 10)} {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ} {ev : ℕ → Ev n P} {t : ℕ}

private theorem lit_stays (hR : FatRun (runRuleTwo p2 s2 F) g fr tr ev)
    (h : Stays F (runRuleTwo p2 s2 F) p a b g t) (hL : PairLit F (runRuleTwo p2 s2 F) p a b (g t))
    {s : ℕ} (hs : t ≤ s) : PairLit F (runRuleTwo p2 s2 F) p a b (g s) :=
  ⟨(h s hs).1, terminal_stays hR h hL.1.sideA le_rfl hs hL.2.1,
    terminal_stays hR h hL.1.sideB le_rfl hs hL.2.2.1,
    fun m hm => interior_stays hR h hm le_rfl hs (hL.2.2.2 m hm)⟩

/-- The end `e` holds no destination to the left of both ends, and a held *Look* of `e` was taken
where it stands. -/
def HoldsLevel (rule : Rule n) (g : GS n (Fin 10)) (e f : Fin n) : Prop :=
  min (g.pos e 1) (g.pos f 1) ≤ heldDest rule g e 1 ∧
    ∀ Fr τ cf, g.ph e = .looked Fr τ cf → (cf e).1 = g.pos e

/-- **With the lights set, the rank decreases** on every run that keeps `PairInv` (no use of
`PairStep`). -/
theorem pairRank_drops_of_stays (hG : SeesSomeLeft) (hN : SeesNearRight)
    (S : Setting p2 s2 F p g fr tr ev) (hmir : ¬ MirrorPaired p)
    (h : Stays F (runRuleTwo p2 s2 F) p a b g t)
    (hL : PairLit F (runRuleTwo p2 s2 F) p a b (g t)) :
    ∃ t' ≥ t, PairLit F (runRuleTwo p2 s2 F) p a b (g t') ∧
      pairRank F p a b (g t') < pairRank F p a b (g t) := by
  have hR := S.run
  have SA := hL.1.sideA
  have SB := hL.1.sideB
  by_contra hcon
  push Not at hcon
  -- the rank of each end is constant
  have const : ∀ e f d, EndSide p a b e f d → ∀ s ≥ t,
      ¬ endRank F p a b ((g s).pos e 1) < endRank F p a b ((g t).pos e 1) := by
    intro e f d hS s hs hlt
    have h0 := hcon s hs (lit_stays hR h hL hs)
    have h1 := endRank_mono (F := F) (p := p) (a := a) (b := b) (pos_anti hR h SA le_rfl hs)
    have h2 := endRank_mono (F := F) (p := p) (a := a) (b := b) (pos_anti hR h SB le_rfl hs)
    unfold pairRank at h0
    rcases hS.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs at h0 <;> omega
  -- a finished move of an end is at the destination: a shorter one has length at least 1
  have full : ∀ e f d, EndSide p a b e f d → ∀ l ≥ t, ∀ r ≥ l, ∀ D τ,
      (g r).pos e = stopPoint ((g l).pos e) D τ 1 → (g r).pos e = D := by
    intro e f d hS l hl r hr D τ hst
    rcases stopPoint_reaches_or_far ((g l).pos e) D τ 1 with h1 | h1
    · rw [hst, h1]
    · exfalso
      rw [← hst] at h1
      have Il := (hS.endInv (h l hl).1).1
      have Ir := (hS.endInv (h r (hl.trans hr)).1).1
      have hq := sq_dist ((g l).pos e) ((g r).pos e)
      rw [Il.height, Ir.height] at hq
      have hm := pos_anti hR h hS hl hr
      have hu : (g r).pos e 1 + 1 ≤ (g l).pos e 1 := by nlinarith
      exact const e f d hS r (hl.trans hr) (lt_of_lt_of_le (endRank_unit Ir.low hu)
        (endRank_mono (pos_anti hR h hS le_rfl hl)))
  -- so every fresh Look of an end finds the ends not level, and aims at the left one
  have look : ∀ e f d, EndSide p a b e f d → ∀ l ≥ t, (g l).ph e = .idle → ev l = .look e →
      ((fr l e).toGlobal (runRuleTwo p2 s2 F
        (oview .unlimited (fatSight n) (fr l e) (cur (g l)) e)).2) 1 =
          min ((g l).pos e 1) ((g l).pos f 1) ∧ (g l).pos e 1 ≠ (g l).pos f 1 := by
    intro e f d hS l hl h1 h2
    refine (end_look hG hN p2 s2 (S.axis l e) (lit_stays hR h hL hl) (h l hl).2.2 S.fat
      (h l hl).2.1 hmir hS).resolve_left ?_
    rintro ⟨h3, j, h4⟩
    obtain ⟨-, r, hr, h5⟩ := cycle hR h1 h2
    have h6 := full e f d hS l hl r hr.le _ _ h5
    refine const e f d hS r (hl.trans hr.le) ?_
    rw [h6, h4]
    rw [h4] at h3
    exact lt_of_lt_of_le (endRank_column h3) (endRank_mono (pos_anti hR h hS le_rfl hl))
  have minle : ∀ e f d, EndSide p a b e f d → EndSide p a b f e (-d) → ∀ s ≥ t,
      min ((g (s + 1)).pos e 1) ((g (s + 1)).pos f 1) ≤ min ((g s).pos e 1) ((g s).pos f 1) :=
    fun e f d h1 h2 s hs => min_le_min (step_between hR h h1 hs).2 (step_between hR h h2 hs).2
  have holdStep : ∀ e f d, EndSide p a b e f d → EndSide p a b f e (-d) → ∀ s ≥ t,
      HoldsLevel (runRuleTwo p2 s2 F) (g s) e f →
        HoldsLevel (runRuleTwo p2 s2 F) (g (s + 1)) e f := by
    intro e f d h1 h2 s hs ⟨k1, k2⟩
    have hmin := minle e f d h1 h2 s hs
    cases hp : (g s).ph e with
    | idle =>
      have hpos : (g (s + 1)).pos e = (g s).pos e := by
        rw [hR.step]
        rcases st_pos (rule := runRuleTwo p2 s2 F) (g := g s) (fr := fr s) (tr := tr s)
          (e := ev s) (j := e) with h | ⟨y, h, -⟩
        · exact h
        · rw [hp] at h; cases h
      rcases gstep_ph_idle (vis := .unlimited) (sight := fatSight n) (mv := .nonRigid 1)
        (rule := runRuleTwo p2 s2 F) (fr := fr s) (tr := tr s) (e := ev s) hp with h3 | ⟨h3, h4⟩
      · rw [← hR.step] at h3
        refine ⟨?_, fun Fr τ cf h' => by rw [h3] at h'; cases h'⟩
        simp only [heldDest, h3]; exact min_le_left _ _
      · rw [← hR.step] at h4
        refine ⟨?_, fun Fr τ cf h' => ?_⟩
        · simp only [heldDest, h4]
          rw [(look e f d h1 s hs hp h3).1]; exact hmin
        · rw [h4] at h'; cases h'; exact hpos.symm
    | looked Fr τ cf =>
      have hpos : (g (s + 1)).pos e = (g s).pos e := by
        rw [hR.step]
        rcases st_pos (rule := runRuleTwo p2 s2 F) (g := g s) (fr := fr s) (tr := tr s)
          (e := ev s) (j := e) with h | ⟨y, h, -⟩
        · exact h
        · rw [hp] at h; cases h
      simp only [heldDest, hp] at k1
      rcases gstep_ph_looked (vis := .unlimited) (sight := fatSight n) (mv := .nonRigid 1)
        (rule := runRuleTwo p2 s2 F) (fr := fr s) (tr := tr s) (e := ev s) hp with h3 | h3
      · rw [← hR.step] at h3
        refine ⟨?_, fun Fr' τ' cf' h' => ?_⟩
        · simp only [heldDest, h3]; exact hmin.trans k1
        · rw [h3] at h'; cases h'; rw [hpos]; exact k2 _ _ _ hp
      · have h4 := target_after hR hp h3
        refine ⟨?_, fun Fr' τ' cf' h' => by rw [h4] at h'; cases h'⟩
        simp only [heldDest, h4]
        refine hmin.trans ?_
        obtain ⟨r, r0, r1, hr⟩ := mem_segment_coord (stopPoint_mem_segment (cf e).1
          (Fr.toGlobal (runRuleTwo p2 s2 F (oview .unlimited (fatSight n) Fr cf e)).2) τ 1)
        have hr1 := hr 1
        rw [k2 _ _ _ hp] at hr1
        have k3 := min_le_left ((g s).pos e 1) ((g s).pos f 1)
        show _ ≤ stopPoint (cf e).1 _ τ 1 1
        rw [k2 _ _ _ hp, hr1]
        nlinarith
    | moving y =>
      simp only [heldDest, hp] at k1
      rcases st_moving (rule := runRuleTwo p2 s2 F) (fr := fr s) (tr := tr s) (e := ev s) hp
        with h3 | ⟨-, h3, -⟩
      · have h4 : (g (s + 1)).ph e = .moving y := by rw [hR.step]; exact h3
        refine ⟨?_, fun Fr' τ' cf' h' => by rw [h4] at h'; cases h'⟩
        simp only [heldDest, h4]; exact hmin.trans k1
      · have h4 : (g (s + 1)).ph e = .idle := by rw [hR.step]; exact h3
        refine ⟨?_, fun Fr' τ' cf' h' => by rw [h4] at h'; cases h'⟩
        simp only [heldDest, h4]; exact min_le_left _ _
  have holds : ∀ e f d, EndSide p a b e f d → EndSide p a b f e (-d) → ∃ T ≥ t, ∀ s ≥ T,
      HoldsLevel (runRuleTwo p2 s2 F) (g s) e f := by
    intro e f d h1 h2
    obtain ⟨l, hl, h3, -⟩ := next_look hR e t
    refine ⟨l, hl, fun s hs => ?_⟩
    induction s, hs using Nat.le_induction with
    | base =>
      exact ⟨by simp only [heldDest, h3]; exact min_le_left _ _,
        fun Fr τ cf h' => by rw [h3] at h'; cases h'⟩
    | succ r hr ih => exact holdStep e f d h1 h2 r (hl.trans hr) ih
  have SA' : EndSide p a b a b (-(-1)) := by rw [neg_neg]; exact SA
  obtain ⟨T1, hT1, H1⟩ := holds a b 1 SA SB
  obtain ⟨T2, hT2, H2⟩ := holds b a (-1) SB SA'
  -- from the time `T` on, with the left end `e`, both ends meet and `e` looks
  have final : ∀ e f d, EndSide p a b e f d → EndSide p a b f e (-d) → ∀ T ≥ t,
      (∀ s ≥ T, HoldsLevel (runRuleTwo p2 s2 F) (g s) e f) →
      (∀ s ≥ T, HoldsLevel (runRuleTwo p2 s2 F) (g s) f e) →
      (g T).pos e 1 ≤ (g T).pos f 1 → False := by
    intro e f d h1 h2 T hT He Hf hle
    have low : ∀ s ≥ T, (g T).pos e 1 ≤ (g s).pos e 1 ∧ (g T).pos e 1 ≤ (g s).pos f 1 := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => exact ⟨le_rfl, hle⟩
      | succ r hr ih =>
        have k1 := (He r hr).1
        have k2 := (Hf r hr).1
        have k3 := (step_between hR h h1 (hT.trans hr)).1
        have k4 := (step_between hR h h2 (hT.trans hr)).1
        exact ⟨(le_min ih.1 ih.2).trans (k1.trans k3), (le_min ih.2 ih.1).trans (k2.trans k4)⟩
    have eqe : ∀ s ≥ T, (g s).pos e 1 = (g T).pos e 1 := fun s hs =>
      le_antisymm (pos_anti hR h h1 hT hs) (low s hs).1
    obtain ⟨l, hl, h3, h4⟩ := next_look hR f T
    have h5 := (look f e (-d) h2 l (hT.trans hl) h3 h4).1
    rw [eqe l hl, min_eq_right (low l hl).2] at h5
    obtain ⟨-, r, hr, h6⟩ := cycle hR h3 h4
    have h7 := full f e (-d) h2 l (hT.trans hl) r hr.le _ _ h6
    have hTr : T ≤ r := hl.trans hr.le
    obtain ⟨l', hl', h8, h9⟩ := next_look hR e r
    refine (look e f d h1 l' (hT.trans (hTr.trans hl')) h8 h9).2 ?_
    rw [eqe l' (hTr.trans hl')]
    refine le_antisymm (low l' (hTr.trans hl')).2 ?_
    have := pos_anti hR h h2 (hT.trans hTr) hl'
    rwa [h7, h5] at this
  have hT : t ≤ max T1 T2 := hT1.trans (le_max_left _ _)
  have K1 : ∀ s ≥ max T1 T2, HoldsLevel (runRuleTwo p2 s2 F) (g s) a b := fun s hs =>
    H1 s ((le_max_left _ _).trans hs)
  have K2 : ∀ s ≥ max T1 T2, HoldsLevel (runRuleTwo p2 s2 F) (g s) b a := fun s hs =>
    H2 s ((le_max_right _ _).trans hs)
  rcases le_total ((g (max T1 T2)).pos a 1) ((g (max T1 T2)).pos b 1) with hle | hle
  · exact final a b 1 SA SB _ hT K1 K2 hle
  · exact final b a (-1) SB SA' _ hT K2 K1 hle

end Advance

/-! ## Obligations 9 and 10 -/

/-- With `PairStep`, a run that never reaches `TwoBoundary` keeps `PairInv`. -/
theorem stays_of_pairStep (h8 : PairStep) {n : ℕ} {p2 s2 : PatternRule} {F : Multiset P}
    {p : Config n} {g : ℕ → GS n (Fin 10)} {fr : ℕ → Fin n → Frame} {tr : ℕ → Fin n → ℝ}
    {ev : ℕ → Ev n P} (S : Setting p2 s2 F p g fr tr ev) (hmir : ¬ MirrorPaired p)
    {a b : Fin n} {t : ℕ} (h : PairInv F (runRuleTwo p2 s2 F) p a b (g t))
    (hB : ∀ s ≥ t, ¬ TwoBoundary F (runRuleTwo p2 s2 F) (g s)) :
    Stays F (runRuleTwo p2 s2 F) p a b g t := by
  have hI : ∀ s ≥ t, PairInv F (runRuleTwo p2 s2 F) p a b (g s) := fun s hs => by
    induction s, hs using Nat.le_induction with
    | base => exact h
    | succ r hr ih => exact (h8 p2 s2 F p g fr tr ev S hmir a b r ih (hB r hr)).2
  exact fun s hs => ⟨hI s hs,
    (h8 p2 s2 F p g fr tr ev S hmir a b s (hI s hs) (hB s hs)).1.fatConfig_endpoints.1, hB s hs⟩

/-- **Obligation 9 of design 6920** (our repaired program): `PairLights` from the two sight facts
and `PairStep`. -/
theorem pairLights : SeesSomeLeft → SeesNearRight → PairStep → PairLights := by
  intro _ _ h8 n p2 s2 F p g fr tr ev S hmir a b t h
  by_cases hB : ∃ t' ≥ t, TwoBoundary F (runRuleTwo p2 s2 F) (g t')
  · obtain ⟨t', h1, h2⟩ := hB
    exact ⟨t', h1, Or.inl h2⟩
  · push Not at hB
    obtain ⟨t', h1, h2⟩ := pairLit_of_stays S (stays_of_pairStep h8 S hmir h hB)
    exact ⟨t', h1, Or.inr h2⟩

/-- **Obligation 10 of design 6920** (our repaired program): `PairAdvances` from the two sight facts
and `PairStep`. -/
theorem pairAdvances : SeesSomeLeft → SeesNearRight → PairStep → PairAdvances := by
  intro hG hN h8 n p2 s2 F p g fr tr ev S hmir a b t h
  by_cases hB : ∃ t' ≥ t, TwoBoundary F (runRuleTwo p2 s2 F) (g t')
  · obtain ⟨t', h1, h2⟩ := hB
    exact ⟨t', h1, Or.inl h2⟩
  · push Not at hB
    obtain ⟨t', h1, h2⟩ := pairRank_drops_of_stays hG hN S hmir
      (stays_of_pairStep h8 S hmir h.1 hB) h
    exact ⟨t', h1, Or.inr h2⟩

end

end MobilityMatters.Survey.PatternFormation.BoseFat.Two
