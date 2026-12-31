module

public import MobilityMatters.Survey.CentralisedTransformations.LadderLower

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: reversing a valid parallel step

Hub task #1719 split (part A). A valid parallel step whose every move can be undone in the shape after the step is reversible as a valid parallel step.

| Source | Lean name | Status |
| --- | --- | --- |
| [Michail2019Transformation] §2 fn. 1 p. 6, Thm 19 p. 32 (steps undone in reverse) | `validParallelStep_reverse` | PROVED |

Proof: the reverse step moves `f '' P` back by `invFunOn f P`; it reads in `S'`, its
destinations `P` are empty in `S'` and are not moved cells, and it restores `S`. Its swept areas lie
inside the forward ones (`rv_sweep`): a sliding pair is adjacent and has no common neighbour
(`rv_no_common`); a rotation pair is diagonal with exactly two common neighbours, the pivot and the
corner (`rv_common`). If the cell swept back were an occupied cell of `S` vacated by the step, the
reverse pivot would be the forward corner, filled by another module of the step, against the
disjointness of the forward swept areas. Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel

open MobilityMatters.Assemble.Matter.Centralised.Parallel

/-- A unit vector `u` of the four-neighbour set `Problems.unit4` has one of the four coordinate forms `(1,0)`, `(0,1)`, `(-1,0)`, `(0,-1)`. -/
theorem rv_unit_cases {u : Cell} (hu : u ∈ Problems.unit4) :
    (u.1 = 1 ∧ u.2 = 0) ∨ (u.1 = 0 ∧ u.2 = 1) ∨ (u.1 = -1 ∧ u.2 = 0) ∨ (u.1 = 0 ∧ u.2 = -1) := by
  simp only [Problems.unit4, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> simp

/-- A vector `w` in `{rot90 u, -rot90 u}` is perpendicular to `u`: `w = (-u.2, u.1)` or `w = (u.2, -u.1)`, in coordinates. -/
theorem rv_perp {u w : Cell} (hw : w ∈ ({Problems.rot90 u, -Problems.rot90 u} : Set Cell)) :
    (w.1 = -u.2 ∧ w.2 = u.1) ∨ (w.1 = u.2 ∧ w.2 = -u.1) := by
  rcases hw with rfl | rfl
  · left; exact ⟨rfl, rfl⟩
  · right; simp [Problems.rot90]

/-- A quarter turn `rot90 u` of a unit vector `u` is again a unit vector of `Problems.unit4`. -/
theorem rv_rot90_unit4 {u : Cell} (hu : u ∈ Problems.unit4) : Problems.rot90 u ∈ Problems.unit4 := by
  simp only [Problems.unit4, Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
  rcases hu with rfl | rfl | rfl | rfl <;> simp [Problems.rot90]

/-- If `u` is a unit vector and `w` is `rot90 u` or `-rot90 u`, then `w` is a unit vector. -/
theorem rv_w_unit {u w : Cell} (hu : u ∈ Problems.unit4)
    (hw : w ∈ ({Problems.rot90 u, -Problems.rot90 u} : Set Cell)) : w ∈ Problems.unit4 := by
  rcases hw with rfl | rfl
  · exact rv_rot90_unit4 hu
  · exact neg_unit4 (rv_rot90_unit4 hu)

/-- Two grid-adjacent cells `x`, `y` differ by one step: `y` is `x` shifted by `(1,0)`, `(0,1)`, `(-1,0)` or `(0,-1)`, given as coordinate equations. -/
theorem rv_adj_cases {x y : Cell} (h : grid.Adj x y) :
    (y.1 = x.1 + 1 ∧ y.2 = x.2) ∨ (y.1 = x.1 ∧ y.2 = x.2 + 1) ∨
      (y.1 = x.1 - 1 ∧ y.2 = x.2) ∨ (y.1 = x.1 ∧ y.2 = x.2 - 1) := by
  obtain ⟨u, hu, rfl⟩ := h
  have := rv_unit_cases hu
  simp only [Prod.fst_add, Prod.snd_add]
  omega

/-- Two adjacent cells have no common neighbour. -/
theorem rv_no_common {a b c w : Cell} (hw : w ∈ Problems.unit4) (hb : b = a + w)
    (h1 : grid.Adj a c) (h2 : grid.Adj c b) : False := by
  have e1 := rv_adj_cases h1
  have e2 := rv_adj_cases h2
  have uw := rv_unit_cases hw
  have hb1 : b.1 = a.1 + w.1 := by rw [hb, Prod.fst_add]
  have hb2 : b.2 = a.2 + w.2 := by rw [hb, Prod.snd_add]
  omega

/-- The common neighbours of a diagonal pair `a`, `a + u + w` are `a + u` and `a + w`. -/
theorem rv_common {a b c u w : Cell} (hu : u ∈ Problems.unit4)
    (hw : w ∈ ({Problems.rot90 u, -Problems.rot90 u} : Set Cell)) (hb : b = a + u + w)
    (h1 : grid.Adj a c) (h2 : grid.Adj c b) : c = a + u ∨ c = a + w := by
  have e1 := rv_adj_cases h1
  have e2 := rv_adj_cases h2
  have uu := rv_unit_cases hu
  have ww := rv_perp hw
  have hb1 : b.1 = a.1 + u.1 + w.1 := by rw [hb, Prod.fst_add, Prod.fst_add]
  have hb2 : b.2 = a.2 + u.2 + w.2 := by rw [hb, Prod.snd_add, Prod.snd_add]
  have key : (c.1 = a.1 + u.1 ∧ c.2 = a.2 + u.2) ∨ (c.1 = a.1 + w.1 ∧ c.2 = a.2 + w.2) := by
    omega
  rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · left; exact Prod.ext (by rw [Prod.fst_add]; exact k1) (by rw [Prod.snd_add]; exact k2)
  · right; exact Prod.ext (by rw [Prod.fst_add]; exact k1) (by rw [Prod.snd_add]; exact k2)

/-- A sliding step and a rotation step cannot undo each other. -/
theorem rv_slide_rot {a b w2 u' w' : Cell} (hw2 : w2 ∈ Problems.unit4) (hu' : u' ∈ Problems.unit4)
    (hw' : w' ∈ ({Problems.rot90 u', -Problems.rot90 u'} : Set Cell)) (hfe : b = a + w2)
    (hpe : a = b + u' + w') : False := by
  have e1 := congrArg Prod.fst hpe
  have e2 := congrArg Prod.snd hpe
  rw [hfe] at e1 e2
  simp only [Prod.fst_add, Prod.snd_add] at e1 e2
  have c1 := rv_unit_cases hw2
  have c2 := rv_unit_cases hu'
  have c3 := rv_perp hw'
  omega

/-- Adding a unit vector `u` to a cell `x` moves it: `x + u ≠ x`. -/
theorem rv_unit_ne {u : Cell} (hu : u ∈ Problems.unit4) (x : Cell) : x + u ≠ x := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add] at h1 h2
  have := rv_unit_cases hu
  omega

/-- The area swept back by an undone move lies inside the area it swept forward. -/
theorem rv_sweep {S S' : Set Cell} {P : Finset Cell} {f : Cell → Cell}
    (hmove : ∀ p ∈ P, Problems.RotationOrSlidingMove S p (f p))
    (hS' : S' = (S \ (P : Set Cell)) ∪ f '' (P : Set Cell))
    (hdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (sweep S p (f p)) (sweep S q (f q)))
    (hrev : ∀ p ∈ P, Problems.RotationOrSlidingMove S' (f p) p) {p : Cell} (hp : p ∈ P) :
    sweep S' (f p) p ⊆ sweep S p (f p) := by
  intro c hc
  unfold sweep at hc ⊢
  rcases hc with hc | ⟨hcS', h1, h2⟩
  · rcases hc with rfl | rfl
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl rfl)
  by_cases hcS : c ∈ S
  swap
  · exact Or.inr ⟨hcS, h2.symm, h1.symm⟩
  exfalso
  rcases hrev p hp with ⟨-, u', hu', w', hw', hpiv, -, hpe, -⟩ | ⟨-, w1, hw1, -, -, -, -, hpe, -⟩
  · -- the move is undone by a rotation about the pivot `f p + u'`
    rcases hmove p hp with ⟨-, u, hu, w, hw, -, hpw, hfe, -⟩ | ⟨-, w2, hw2, -, -, -, -, hfe, -⟩
    · have hcu : c = p + u := by
        rcases rv_common hu hw hfe h2.symm h1.symm with h | h
        · exact h
        · exact absurd (by rw [← h]; exact hcS) hpw
      have hd1 : grid.Adj p (f p + u') :=
        (show grid.Adj (f p + u') p from ⟨w', rv_w_unit hu' hw', hpe⟩).symm
      have hd2 : grid.Adj (f p + u') (f p) :=
        (show grid.Adj (f p) (f p + u') from ⟨u', hu', rfl⟩).symm
      rcases rv_common hu hw hfe hd1 hd2 with hd | hd
      · exact hcS' (by rw [hcu, ← hd]; exact hpiv)
      · have hdS' := hpiv
        rw [hS', hd] at hdS'
        rcases hdS' with ⟨hdS, -⟩ | ⟨q, hq, hfq⟩
        · exact hpw hdS
        · have hqp : q ≠ p := by
            intro hqp
            rw [hqp] at hfq
            exact rv_unit_ne hu' (f p) (hd.trans hfq.symm)
          have hD := hdisj p hp q hq hqp.symm
          have hx1 : p + w ∈ sweep S p (f p) :=
            Or.inr ⟨hpw, ⟨w, rv_w_unit hu hw, rfl⟩, ⟨u, hu, by rw [hfe]; abel⟩⟩
          have hx2 : p + w ∈ sweep S q (f q) := Or.inl (Or.inr hfq.symm)
          exact Set.disjoint_left.1 hD hx1 hx2
    · exact rv_slide_rot hw2 hu' hw' hfe hpe
  · -- the move is undone by a sliding: `p` and `f p` are adjacent
    exact rv_no_common hw1 hpe h1 h2

/-- **Reversing a valid parallel step** whose moves can each be undone in the shape after the
step (the pivot of a rotation and the line of a sliding stayed put).  The reverse step moves the
modules at `f '' P` back. -/
theorem validParallelStep_reverse {S S' : Set Cell} {P : Finset Cell} {f : Cell → Cell}
    (h : ValidParallelStep Problems.RotationOrSlidingMove S S' P f)
    (hrev : ∀ p ∈ P, Problems.RotationOrSlidingMove S' (f p) p)
    (hS : ConnectedShape S) :
    ∃ (P' : Finset Cell) (f' : Cell → Cell),
      ValidParallelStep Problems.RotationOrSlidingMove S' S P' f' := by
  obtain ⟨⟨hmove, hfree, hinjf, hnotP, hS'⟩, hdisj, -⟩ := h
  have hinjOn : Set.InjOn f (P : Set Cell) := fun p hp q hq he => hinjf p hp q hq he
  have hleft : ∀ p ∈ P, Function.invFunOn f (P : Set Cell) (f p) = p :=
    fun p hp => hinjOn.leftInvOn_invFunOn (Finset.mem_coe.2 hp)
  have hPS : ∀ p ∈ P, p ∈ S := by
    intro p hp
    rcases hmove p hp with h | h
    · exact h.1
    · exact h.1
  have hpS' : ∀ p ∈ P, p ∉ S' := by
    intro p hp hm
    rw [hS'] at hm
    rcases hm with ⟨-, hnp⟩ | ⟨r, hr, hfr⟩
    · exact hnp (Finset.mem_coe.2 hp)
    · exact hnotP r (Finset.mem_coe.1 hr) (by rw [hfr]; exact hp)
  refine ⟨P.image f, Function.invFunOn f (P : Set Cell), ?_⟩
  unfold ValidParallelStep ParallelStep
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, hS⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    rw [hleft p hp]
    exact hrev p hp
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    rw [hleft p hp]
    exact hpS' p hp
  · intro q1 hq1 q2 hq2 he
    obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.1 hq1
    obtain ⟨p2, hp2, rfl⟩ := Finset.mem_image.1 hq2
    rw [hleft p1 hp1, hleft p2 hp2] at he
    rw [he]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    rw [hleft p hp]
    intro hm
    obtain ⟨r, hr, hfr⟩ := Finset.mem_image.1 hm
    exact hnotP r hr (by rw [hfr]; exact hp)
  · rw [Finset.coe_image]
    ext x
    constructor
    · intro hx
      by_cases hxP : x ∈ P
      · exact Or.inr ⟨f x, ⟨x, Finset.mem_coe.2 hxP, rfl⟩, hleft x hxP⟩
      · refine Or.inl ⟨by rw [hS']; exact Or.inl ⟨hx, fun h => hxP (Finset.mem_coe.1 h)⟩, ?_⟩
        rintro ⟨r, hr, hfr⟩
        exact hfree r (Finset.mem_coe.1 hr) (by rw [hfr]; exact hx)
    · rintro (⟨hx, hnx⟩ | ⟨y, ⟨p, hp, rfl⟩, rfl⟩)
      · rw [hS'] at hx
        rcases hx with ⟨hxS, -⟩ | hxf
        · exact hxS
        · exact absurd hxf hnx
      · rw [hleft p (Finset.mem_coe.1 hp)]
        exact hPS p (Finset.mem_coe.1 hp)
  · intro q1 hq1 q2 hq2 hne
    obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.1 hq1
    obtain ⟨p2, hp2, rfl⟩ := Finset.mem_image.1 hq2
    rw [hleft p1 hp1, hleft p2 hp2]
    have hp12 : p1 ≠ p2 := fun h => hne (by rw [h])
    exact Disjoint.mono (rv_sweep hmove hS' hdisj hrev hp1) (rv_sweep hmove hS' hdisj hrev hp2)
      (hdisj p1 hp1 p2 hp2 hp12)

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel
