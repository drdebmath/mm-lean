module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveConverge
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TwoAdjacent

@[expose] public section

/-!
Navarra2025Oblivious, Corollary III.1 (pp. 5–6) → `fiveFour_iStaySingletonEndpoints` → PROVED.
One hole of a 5-ring, no multiplicity detection, round-robin scheduling, case `I` stays.

When a singleton becomes isolated, the other robots cross between two adjacent
nodes until the singleton's next turn. We track one witness from each side in
the cyclic order. If a side empties early, the next robot is on the other side
and restores three consecutive nodes. The order is fixed throughout.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- A signed coordinate system on the five nodes. -/
structure FseFrame (p : ZMod 5 → ZMod 5) : Prop where
  inj : Function.Injective p
  offset : ∃ b : Bool, ∀ x z, p x + sign b * z = p (x + z)

private theorem fse_rev {p : ZMod 5 → ZMod 5} (f : FseFrame p) :
    FseFrame (fun d => p (-d)) := by
  obtain ⟨b, hb⟩ := f.offset
  refine ⟨fun _ _ e => neg_injective (f.inj e), !b, fun x z => ?_⟩
  rw [sign_not, neg_mul, ← mul_neg, hb, neg_add]

private theorem fse_shift {p : ZMod 5 → ZMod 5} (f : FseFrame p) :
    FseFrame (fun d => p (d - 1)) := by
  obtain ⟨b, hb⟩ := f.offset
  refine ⟨fun _ _ e => sub_left_inj.mp (f.inj e), b, fun x z => ?_⟩
  rw [hb]; congr 1; ring

/-- The robot in place a acts now, and the next place is a' (with wraparound). -/
def FseSucc {k : ℕ} (a a' : Fin k) : Prop :=
  a'.val = a.val + 1 ∨ (a.val + 1 = k ∧ a'.val = 0)

/-- Robot j acts in the cyclic interval from a inclusive to i exclusive. -/
def FseDue {k : ℕ} (a i j : Fin k) : Prop :=
  (a.val ≤ j.val ∧ j.val < i.val) ∨
  (i.val < a.val ∧ (a.val ≤ j.val ∨ j.val < i.val))

private theorem fse_first {k : ℕ} {a a' j : Fin k} (s : FseSucc a a') (h : j ≠ a) :
    FseDue a' a j := by
  unfold FseDue; unfold FseSucc at s; omega

private theorem fse_tail {k : ℕ} {a a' i j : Fin k} (s : FseSucc a a') (h : a ≠ i) :
    FseDue a' i j ↔ FseDue a i j ∧ j ≠ a := by
  unfold FseDue; unfold FseSucc at s; omega

/-- A robot originally on x is still there until its turn, then stands on y. -/
def FseWitness {k : ℕ} (a i : Fin k) (c : Fin k → ZMod 5) (x y : ZMod 5) : Prop :=
  ∃ j, (FseDue a i j ∧ c j = x) ∨ (¬ FseDue a i j ∧ c j = y)

private theorem fse_swap {k : ℕ} {a a' i : Fin k} {c : Fin k → ZMod 5} {x y z : ZMod 5}
    (s : FseSucc a a') (h : a ≠ i) (w : FseWitness a i c x y) (e : c a = x → z = y) :
    FseWitness a' i (Function.update c a z) x y := by
  obtain ⟨j, hj⟩ := w
  refine ⟨j, ?_⟩
  rw [fse_tail s h]
  by_cases hj' : j = a
  · subst j
    have hd : FseDue a i a := by unfold FseDue; omega
    exact Or.inr ⟨fun q => q.2 rfl, (Function.update_self ..).trans
      (e ((hj.resolve_right (fun q => q.1 hd)).2))⟩
  rw [Function.update_of_ne hj']
  exact hj.imp (fun q => ⟨⟨q.1, hj'⟩, q.2⟩) (fun q => ⟨fun r => q.1 r.1, q.2⟩)

/-- Occupied node. -/
def FseHas {k : ℕ} (c : Fin k → ZMod 5) (x : ZMod 5) : Prop := ∃ j, c j = x

/-- At most one robot at this node. -/
def FseOne {k : ℕ} (c : Fin k → ZMod 5) (x : ZMod 5) : Prop :=
  ∀ i j, c i = x → c j = x → i = j

private theorem fse_keep {k : ℕ} {c : Fin k → ZMod 5} {a : Fin k} {x z : ZMod 5}
    (h : FseHas c x) (hne : c a ≠ x) : FseHas (Function.update c a z) x := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, (Function.update_of_ne (show j ≠ a from fun e => hne (e ▸ hj)) _ _).trans hj⟩

private theorem fse_unique {k : ℕ} {c : Fin k → ZMod 5} {a : Fin k} {x z : ZMod 5}
    (h : FseOne c x) (hne : z ≠ x) : FseOne (Function.update c a z) x := by
  have H (j) (hj : Function.update c a z j = x) : c j = x := by
    by_cases e : j = a
    · subst j; rw [Function.update_self] at hj; contradiction
    rwa [Function.update_of_ne e] at hj
  exact fun i j hi hj => h i j (H i hi) (H j hj)

private theorem fse_new {k : ℕ} {c : Fin k → ZMod 5} {a : Fin k} {z : ZMod 5}
    (h : ∀ j, c j ≠ z) : FseOne (Function.update c a z) z := by
  have H (j) (hj : Function.update c a z j = z) : j = a := by
    by_contra e; rw [Function.update_of_ne e] at hj; exact h j hj
  exact fun i j hi hj => (H i hi).trans (H j hj).symm

/-- Both endpoints are singletons. -/
structure FseFour {k : ℕ} (c : Fin k → ZMod 5) (p : ZMod 5 → ZMod 5) : Prop where
  cover : ∀ j, c j = p 1 ∨ c j = p 2 ∨ c j = p 3 ∨ c j = p 4
  h1 : FseHas c (p 1)
  h2 : FseHas c (p 2)
  h3 : FseHas c (p 3)
  h4 : FseHas c (p 4)
  u1 : FseOne c (p 1)
  u4 : FseOne c (p 4)

/-- Three consecutive nodes, with a singleton at the first. -/
structure FseThree {k : ℕ} (c : Fin k → ZMod 5) (p : ZMod 5 → ZMod 5) : Prop where
  cover : ∀ j, c j = p 1 ∨ c j = p 2 ∨ c j = p 3
  h1 : FseHas c (p 1)
  h2 : FseHas c (p 2)
  h3 : FseHas c (p 3)
  u1 : FseOne c (p 1)

/-- The isolated singleton i and a pair of adjacent nodes. One of the pair may
empty before i acts again. The two witnesses record the original occupants. -/
structure FseSplit {k : ℕ} (a i : Fin k) (c : Fin k → ZMod 5) (p : ZMod 5 → ZMod 5) : Prop where
  iso : c i = p 0
  cover : ∀ j, j ≠ i → c j = p 2 ∨ c j = p 3
  left : FseWitness a i c (p 2) (p 3)
  right : FseWitness a i c (p 3) (p 2)

/-- The inductive invariant at the start of the turn of a. -/
def FseGood {k : ℕ} (a : Fin k) (c : Fin k → ZMod 5) : Prop :=
  ∃ p, FseFrame p ∧ (FseFour c p ∨ FseThree c p ∨ ∃ i, FseSplit a i c p)

private theorem fse_enter {k : ℕ} {c : Fin k → ZMod 5} {a a' : Fin k}
    {p : ZMod 5 → ZMod 5} (f : FseFrame p) (s : FseSucc a a')
    (cover : ∀ j, j ≠ a → c j = p 2 ∨ c j = p 3)
    (l : FseHas c (p 2)) (r : FseHas c (p 3)) (hl : c a ≠ p 2) (hr : c a ≠ p 3) :
    FseGood a' (Function.update c a (p 0)) := by
  obtain ⟨j, hj⟩ := l
  obtain ⟨m, hm⟩ := r
  have nj : j ≠ a := by rintro rfl; contradiction
  have nm : m ≠ a := by rintro rfl; contradiction
  refine ⟨p, f, Or.inr (Or.inr ⟨a, Function.update_self .., ?_, ?_, ?_⟩)⟩
  · intro u hu; rw [Function.update_of_ne hu]; exact cover u hu
  · exact ⟨j, Or.inl ⟨fse_first s nj, by rwa [Function.update_of_ne nj]⟩⟩
  · exact ⟨m, Or.inl ⟨fse_first s nm, by rwa [Function.update_of_ne nm]⟩⟩

/-- The answers needed from the rule, in suitable frames. -/
structure FseRule (alg : RingProgram) : Prop where
  end4 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .fwd
  mid4 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .stay
  end3 : alg.move 5 (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .fwd
  mid3 : alg.move 5 (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay
  pair : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = -2 then 1 else 0) = .fwd
  dist : alg.move 5 (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd
  iso : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = -2 then 1 else 0) ≠ .stay

/-- An orientation preserving the invariant for the next turn. -/
def FseNext (alg : RingProgram) (a a' : Fin alg.robots) (c : Fin alg.robots → ZMod 5) : Prop :=
  ∃ o, FseGood a' (Function.update c a (dest .none alg c o a))

private theorem fse_move {alg : RingProgram} {a a' : Fin alg.robots}
    {c : Fin alg.robots → ZMod 5} {p : ZMod 5 → ZMod 5}
    (f : FseFrame p) (d : ZMod 5) (ha : c a = p d) (u : Bool)
    (V : ZMod 5 → ℕ) (m : Move) (hm : alg.move 5 V = m)
    (hv : ∀ z, V z = 0 ∨ V z = 1)
    (occ : ∀ z, FseHas c (p (d + sign u * z)) ↔ V z = 1)
    (good : FseGood a' (Function.update c a (p (d + sign u * m.delta)))) :
    FseNext alg a a' c := by
  obtain ⟨b, hb⟩ := f.offset
  have eq (z : ZMod 5) : c a + sign (b == u) * z = p (d + sign u * z) := by
    rw [ha, sign_beq, mul_assoc, hb]
  have H : view .none c (c a) (b == u) = V := by
    refine (cv_view_of c (c a) (b == u) (fun z => V z = 1) ?_).trans ?_
    · intro z; rw [eq]; exact occ z
    · funext z; rcases hv z with h | h <;> simp [h]
  refine ⟨b == u, ?_⟩
  unfold dest
  rw [H, hm, eq]
  exact good

private theorem fse_four_left {alg : RingProgram} (r : FseRule alg) {a a' : Fin alg.robots}
    {c : Fin alg.robots → ZMod 5} {p : ZMod 5 → ZMod 5}
    (f : FseFrame p) (h : FseFour c p) (ha : c a = p 1 ∨ c a = p 2) :
    FseNext alg a a' c := by
  have occ (x) : FseHas c (p x) ↔ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
    constructor
    · rintro ⟨j, hj⟩
      have e := h.cover j
      rwa [hj, f.inj.eq_iff, f.inj.eq_iff, f.inj.eq_iff, f.inj.eq_iff] at e
    · rintro (rfl | rfl | rfl | rfl)
      · exact h.h1
      · exact h.h2
      · exact h.h3
      · exact h.h4
  rcases ha with ha | ha
  · refine fse_move f 1 ha true _ _ r.end4 (by decide)
      (fun z => (occ _).trans (by revert z; decide)) ?_
    change FseGood a' (Function.update c a (p 2))
    refine ⟨_, fse_rev f, Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩)⟩
    · intro j
      change Function.update c a (p 2) j = p 4 ∨ Function.update c a (p 2) j = p 3 ∨
        Function.update c a (p 2) j = p 2
      by_cases e : j = a
      · subst j; exact Or.inr (Or.inr (Function.update_self ..))
      rw [Function.update_of_ne e]
      rcases h.cover j with q | q | q | q
      · exact absurd (h.u1 j a q ha) e
      · exact Or.inr (Or.inr q)
      · exact Or.inr (Or.inl q)
      · exact Or.inl q
    · exact fse_keep h.h4 (by rw [ha, Ne, f.inj.eq_iff]; decide)
    · exact fse_keep h.h3 (by rw [ha, Ne, f.inj.eq_iff]; decide)
    · exact ⟨a, Function.update_self ..⟩
    · exact fse_unique h.u4 (by rw [Ne, f.inj.eq_iff]; decide)
  · refine fse_move f 2 ha true _ _ r.mid4 (by decide)
      (fun z => (occ _).trans (by revert z; decide)) ?_
    change FseGood a' (Function.update c a (p 2))
    rw [← ha, Function.update_eq_self]
    exact ⟨p, f, Or.inl h⟩

private theorem fse_four {alg : RingProgram} (r : FseRule alg) {a a' : Fin alg.robots}
    {c : Fin alg.robots → ZMod 5} {p : ZMod 5 → ZMod 5}
    (f : FseFrame p) (h : FseFour c p) : FseNext alg a a' c := by
  rcases or_assoc.symm.mp (h.cover a) with ha | ha
  · exact fse_four_left r f h ha
  refine fse_four_left r (fse_rev f) ⟨?_, h.h4, h.h3, h.h2, h.h1, h.u4, h.u1⟩ ha.symm
  intro j
  change c j = p 4 ∨ c j = p 3 ∨ c j = p 2 ∨ c j = p 1
  have := h.cover j
  tauto

private theorem fse_three {alg : RingProgram} (r : FseRule alg) {a a' : Fin alg.robots}
    {c : Fin alg.robots → ZMod 5} {p : ZMod 5 → ZMod 5}
    (s : FseSucc a a') (f : FseFrame p) (h : FseThree c p) : FseNext alg a a' c := by
  have occ (x) : FseHas c (p x) ↔ x = 1 ∨ x = 2 ∨ x = 3 := by
    constructor
    · rintro ⟨j, hj⟩
      have e := h.cover j
      rwa [hj, f.inj.eq_iff, f.inj.eq_iff, f.inj.eq_iff] at e
    · rintro (rfl | rfl | rfl)
      · exact h.h1
      · exact h.h2
      · exact h.h3
  rcases h.cover a with ha | ha | ha
  · refine fse_move f 1 ha false _ _ r.end3 (by decide)
      (fun z => (occ _).trans (by revert z; decide)) ?_
    exact fse_enter f s (fun j e => (h.cover j).resolve_left (fun q => e (h.u1 j a q ha)))
      h.h2 h.h3 (by rw [ha, Ne, f.inj.eq_iff]; decide) (by rw [ha, Ne, f.inj.eq_iff]; decide)
  · refine fse_move f 2 ha true _ _ r.mid3 (by decide)
      (fun z => (occ _).trans (by revert z; decide)) ?_
    change FseGood a' (Function.update c a (p 2))
    rw [← ha, Function.update_eq_self]
    exact ⟨p, f, Or.inr (Or.inl h)⟩
  · refine fse_move f 3 ha true _ _ r.end3 (by decide)
      (fun z => (occ _).trans (by revert z; decide)) ?_
    change FseGood a' (Function.update c a (p 4))
    have n1 : c a ≠ p 1 := by rw [ha, Ne, f.inj.eq_iff]; decide
    have n2 : c a ≠ p 2 := by rw [ha, Ne, f.inj.eq_iff]; decide
    by_cases rep : ∃ j, j ≠ a ∧ c j = p 3
    · obtain ⟨j, nj, hj⟩ := rep
      refine ⟨p, f, Or.inl ⟨?_, fse_keep h.h1 n1, fse_keep h.h2 n2,
        ⟨j, by rwa [Function.update_of_ne nj]⟩, ⟨a, Function.update_self ..⟩,
        fse_unique h.u1 (by rw [Ne, f.inj.eq_iff]; decide), fse_new ?_⟩⟩
      · intro l
        by_cases e : l = a
        · subst l; exact Or.inr (Or.inr (Or.inr (Function.update_self ..)))
        rw [Function.update_of_ne e]
        exact (h.cover l).imp_right (fun q => q.imp_right Or.inl)
      · exact fun l hl => (show ¬ FseHas c (p 4) by rw [occ]; decide) ⟨l, hl⟩
    · refine fse_enter (fse_shift f) s ?_ h.h1 h.h2 n1 n2
      intro j e
      exact (or_assoc.symm.mp (h.cover j)).resolve_right (fun q => rep ⟨j, e, q⟩)

private theorem fse_both {k : ℕ} {a i : Fin k} {c : Fin k → ZMod 5}
    {p : ZMod 5 → ZMod 5} (f : FseFrame p) (h : FseSplit a i c p)
    (l : FseHas c (p 2)) (r : FseHas c (p 3)) (x) :
    FseHas c (p x) ↔ x = 0 ∨ x = 2 ∨ x = 3 := by
  constructor
  · rintro ⟨j, hj⟩
    by_cases e : j = i
    · subst j; exact Or.inl (f.inj (hj.symm.trans h.iso))
    have q := h.cover j e
    rw [hj, f.inj.eq_iff, f.inj.eq_iff] at q
    exact Or.inr q
  · rintro (rfl | rfl | rfl)
    · exact ⟨i, h.iso⟩
    · exact l
    · exact r

/-- At the next turn of the isolated robot every witness has crossed the pair.
In particular both nodes are occupied again. -/
private theorem fse_isolated {alg : RingProgram} (r : FseRule alg) {a a' : Fin alg.robots}
    {c : Fin alg.robots → ZMod 5} {p : ZMod 5 → ZMod 5}
    (f : FseFrame p) (h : FseSplit a a c p) : FseNext alg a a' c := by
  have crossed {x y} (w : FseWitness a a c x y) : FseHas c y := by
    obtain ⟨j, hj⟩ := w
    exact ⟨j, (hj.resolve_left (fun q => by have := q.1; unfold FseDue at this; omega)).2⟩
  have l := crossed h.right
  have m := crossed h.left
  have occ := fse_both f h l m
  have good : FseGood a' (Function.update c a (p 1)) := by
    refine ⟨p, f, Or.inr (Or.inl ⟨?_, ⟨a, Function.update_self ..⟩,
      fse_keep l (by rw [h.iso, Ne, f.inj.eq_iff]; decide),
      fse_keep m (by rw [h.iso, Ne, f.inj.eq_iff]; decide), fse_new ?_⟩)⟩
    · intro j
      by_cases e : j = a
      · subst j; exact Or.inl (Function.update_self ..)
      rw [Function.update_of_ne e]
      exact Or.inr (h.cover j e)
    · exact fun j hj => (show ¬ FseHas c (p 1) by rw [occ]; decide) ⟨j, hj⟩
  generalize he : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = -2 then 1 else 0) = mv
  cases mv with
  | stay => exact absurd he r.iso
  | fwd =>
    exact fse_move f 0 h.iso true _ _ he (by decide)
      (fun z => (occ _).trans (by revert z; decide)) good
  | bwd =>
    exact fse_move f 0 h.iso false _ _ he (by decide)
      (fun z => (occ _).trans (by revert z; decide)) good

/-- If the pair collapses early, a robot at its remaining node moves into the
gap, leaving another robot behind. The isolated robot is still a singleton. -/
private theorem fse_gap {alg : RingProgram} (hk : 5 ≤ alg.robots) (r : FseRule alg)
    {a a' i : Fin alg.robots} {c : Fin alg.robots → ZMod 5} {p : ZMod 5 → ZMod 5}
    (f : FseFrame p) (h : FseSplit a i c p) (ne : a ≠ i)
    (ha : c a = p 2) (empty : ¬ FseHas c (p 3)) : FseNext alg a a' c := by
  have rest (j) (e : j ≠ i) : c j = p 2 :=
    (h.cover j e).resolve_right (fun q => empty ⟨j, q⟩)
  have occ (x) : FseHas c (p x) ↔ x = 0 ∨ x = 2 := by
    constructor
    · rintro ⟨j, hj⟩
      by_cases e : j = i
      · subst j; exact Or.inl (f.inj (hj.symm.trans h.iso))
      exact Or.inr (f.inj (hj.symm.trans (rest j e)))
    · rintro (rfl | rfl)
      · exact ⟨i, h.iso⟩
      · exact ⟨a, ha⟩
  refine fse_move f 2 ha false _ _ r.dist (by decide)
    (fun z => (occ _).trans (by revert z; decide)) ?_
  change FseGood a' (Function.update c a (p 1))
  obtain ⟨m, ma, mi⟩ : ∃ m : Fin alg.robots, m ≠ a ∧ m ≠ i := by
    by_contra! hc
    have := hc ⟨0, by omega⟩
    have h1 := hc ⟨1, by omega⟩
    have h2 := hc ⟨2, by omega⟩
    simp only [ne_eq, Fin.ext_iff] at this h1 h2
    omega
  have only (j) (hj : c j = p 0) : j = i := by
    by_contra e
    exact (show (0 : ZMod 5) ≠ 2 by decide) (f.inj (hj.symm.trans (rest j e)))
  have u : FseOne c (p 0) := fun j l hj hl => (only j hj).trans (only l hl).symm
  refine ⟨_, fse_shift f, Or.inr (Or.inl ⟨?_,
    ⟨i, by rw [Function.update_of_ne ne.symm]; exact h.iso⟩, ⟨a, Function.update_self ..⟩,
    ⟨m, by rw [Function.update_of_ne ma]; exact rest m mi⟩,
    fse_unique u (by rw [Ne, f.inj.eq_iff]; decide)⟩)⟩
  intro j
  by_cases e : j = a
  · subst j; exact Or.inr (Or.inl (Function.update_self ..))
  rw [Function.update_of_ne e]
  by_cases d : j = i
  · subst j; exact Or.inl h.iso
  exact Or.inr (Or.inr (rest j d))

private theorem fse_pair {alg : RingProgram} (hk : 5 ≤ alg.robots) (r : FseRule alg)
    {a a' i : Fin alg.robots} {c : Fin alg.robots → ZMod 5} {p : ZMod 5 → ZMod 5}
    (s : FseSucc a a') (f : FseFrame p) (h : FseSplit a i c p) (ne : a ≠ i)
    (ha : c a = p 2) : FseNext alg a a' c := by
  by_cases m : FseHas c (p 3)
  · have occ := fse_both f h ⟨a, ha⟩ m
    refine fse_move f 2 ha true _ _ r.pair (by decide)
      (fun z => (occ _).trans (by revert z; decide)) ?_
    change FseGood a' (Function.update c a (p 3))
    refine ⟨p, f, Or.inr (Or.inr ⟨i, ?_, ?_, fse_swap s ne h.left (fun _ => rfl),
      fse_swap s ne h.right (fun q => absurd (f.inj (ha.symm.trans q))
        (by decide))⟩)⟩
    · rw [Function.update_of_ne ne.symm]; exact h.iso
    · intro j hj
      by_cases e : j = a
      · subst j; exact Or.inr (Function.update_self ..)
      rw [Function.update_of_ne e]; exact h.cover j hj
  exact fse_gap hk r f h ne ha m

private theorem fse_next {alg : RingProgram} (hk : 5 ≤ alg.robots) (r : FseRule alg)
    {a a' : Fin alg.robots} {c : Fin alg.robots → ZMod 5}
    (s : FseSucc a a') (h : FseGood a c) : FseNext alg a a' c := by
  obtain ⟨p, f, h | h | ⟨i, h⟩⟩ := h
  · exact fse_four r f h
  · exact fse_three r s f h
  by_cases e : a = i
  · subst i; exact fse_isolated r f h
  rcases h.cover a e with ha | ha
  · exact fse_pair hk r s f h e ha
  exact fse_pair hk r s (fse_rev f)
    ⟨h.iso, fun j hj => (h.cover j hj).symm, h.right, h.left⟩ e ha

private theorem fse_separate {k : ℕ} {a : Fin k} {c : Fin k → ZMod 5}
    (h : FseGood a c) : ¬ Gathered c := by
  intro hg
  obtain ⟨p, f, shapes⟩ := h
  have same {x y} (hx : FseHas c (p x)) (hy : FseHas c (p y)) : x = y := by
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    exact f.inj (hi.symm.trans ((hg i j).trans hj))
  rcases shapes with h | h | ⟨i, h⟩
  · exact absurd (same h.h1 h.h2) (by decide)
  · exact absurd (same h.h1 h.h2) (by decide)
  obtain ⟨j, q | q⟩ := h.left
  · exact absurd (same (x := 0) (y := 2) ⟨i, h.iso⟩ ⟨j, q.2⟩) (by decide)
  · exact absurd (same (x := 0) (y := 3) ⟨i, h.iso⟩ ⟨j, q.2⟩) (by decide)

private theorem fse_run {alg : RingProgram} (hk : 5 ≤ alg.robots) (r : FseRule alg)
    (c : Fin alg.robots → ZMod 5) (init : ∀ a, FseGood a c) (hk0 : 0 < alg.robots) :
    ∃ (pos : ℕ → Fin alg.robots → ZMod 5) (o : ℕ → Bool), pos 0 = c ∧
      (∀ t, let a := ta_act alg.robots hk0 (Equiv.refl _) t
            pos (t+1) = Function.update (pos t) a (dest .none alg (pos t) (o t) a)) ∧
      ∀ t, ¬ Gathered (pos t) := by
  let act := ta_act alg.robots hk0 (Equiv.refl _)
  have succ (t : ℕ) : FseSucc (act t) (act (t+1)) := by
    change (t+1) % alg.robots = t % alg.robots + 1 ∨
      (t % alg.robots + 1 = alg.robots ∧ (t+1) % alg.robots = 0)
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < alg.robots by omega)]
    have := Nat.mod_lt t hk0
    by_cases e : t % alg.robots + 1 = alg.robots
    · exact Or.inr ⟨e, by rw [e, Nat.mod_self]⟩
    exact Or.inl (Nat.mod_eq_of_lt (by omega))
  let State (t : ℕ) := {q : Fin alg.robots → ZMod 5 // FseGood (act t) q}
  have next (t : ℕ) (q : State t) : FseNext alg (act t) (act (t+1)) q.val :=
    fse_next hk r (succ t) q.property
  let turn (t : ℕ) (q : State t) : Bool := Classical.choose (next t q)
  let advance (t : ℕ) (q : State t) : State (t+1) :=
    ⟨Function.update q.val (act t) (dest .none alg q.val (turn t q) (act t)),
      Classical.choose_spec (next t q)⟩
  let run : ∀ t, State t := Nat.rec (motive := State) ⟨c, init _⟩ advance
  exact ⟨fun t => (run t).val, fun t => turn t (run t), rfl, fun _ => rfl,
    fun t => fse_separate (run t).property⟩

/-- The four occupied nodes have singleton endpoints and both interiors repeated. -/
theorem fiveFour_iStaySingletonEndpoints (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots)
    (y : ZMod w.n) (b : Bool)
    (hh : ∀ j, w.start alg.robots j ≠ y)
    (hpop : ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .fwd)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd)
    (hT : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd)
    (hT' : alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd)
    (hD : alg.move w.n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd)
    (hD' : alg.move w.n (fun z => if z = 0 ∨ z = -2 then 1 else 0) = .bwd)
    (hS : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay)
    (hV : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = -2 then 1 else 0) = .fwd)
    (hV' : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = 2 then 1 else 0) = .bwd)
    (hEf : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .fwd)
    (hW : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = -2 then 1 else 0) ≠ .stay)
    (hI : alg.move w.n (fun z => if z = -2 then 0 else 1) = .stay)
    (h1 : Set.Subsingleton
      {j : Fin alg.robots | w.start alg.robots j = y + sign b * 1})
    (h2 : ¬ Set.Subsingleton
      {j : Fin alg.robots | w.start alg.robots j = y + sign b * 2})
    (h3 : ¬ Set.Subsingleton
      {j : Fin alg.robots | w.start alg.robots j = y + sign b * 3})
    (h4 : Set.Subsingleton
      {j : Fin alg.robots | w.start alg.robots j = y + sign b * 4}) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  rcases w with ⟨n, hn, start⟩
  change n = 5 at h5
  subst n
  dsimp only at hh hpop h1 h4
  have r : FseRule alg := ⟨h0, hI, hEf, hS, hV, hD, hW⟩
  let p (x : ZMod 5) := y + sign b * x
  have f : FseFrame p := by
    refine ⟨?_, b, fun x z => by unfold p; rw [mul_add, add_assoc]⟩
    intro x z e
    have he := congrArg (fun u : ZMod 5 => sign b * (u - y)) e
    simpa only [p, add_sub_cancel_left, ← mul_assoc, sign_mul_self, one_mul] using he
  have pop (x) (hx : x ≠ 0) : FseHas (start alg.robots) (p x) := by
    apply hpop
    have e : p 0 = y := by simp [p]
    exact fun q => hx (f.inj (q.trans e.symm))
  have four : FseFour (start alg.robots) p := by
    refine ⟨?_, pop 1 (by decide), pop 2 (by decide), pop 3 (by decide), pop 4 (by decide),
      fun _ _ hi hj => h1 hi hj, fun _ _ hi hj => h4 hi hj⟩
    intro j
    let x : ZMod 5 := sign b * (start alg.robots j - y)
    have e : start alg.robots j = p x := by
      simp only [p, x, ← mul_assoc, sign_mul_self, one_mul, add_sub_cancel]
    have nz : x ≠ 0 := by
      intro h; apply hh j; rw [e, h]; simp [p]
    rw [e, f.inj.eq_iff, f.inj.eq_iff, f.inj.eq_iff, f.inj.eq_iff]
    exact (show ∀ z : ZMod 5, z ≠ 0 → z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 by decide) x nz
  have hk0 : 0 < alg.robots := by omega
  obtain ⟨pos, o, init, step, sep⟩ := fse_run hk r (start alg.robots)
    (fun _ => ⟨p, f, Or.inl four⟩) hk0
  refine ⟨{ pos := pos
            active := cv_sched alg.robots hk0 (Equiv.refl _)
            orient := fun t _ => o t
            start := init
            step_active := ?_
            step_idle := ?_
            sched := by rw [hs, ho]; exact cv_sched_ok alg.robots hk0 (Equiv.refl _) },
    not_gathers_of_forall sep⟩
  · intro t j hj
    have e : j = ta_act alg.robots hk0 (Equiv.refl _) t := Set.mem_singleton_iff.mp hj
    change pos (t+1) j = dest axes.multiplicity alg (pos t) (o t) j
    rw [e, step t, Function.update_self, hm]
  · intro t j hj
    have e : j ≠ ta_act alg.robots hk0 (Equiv.refl _) t := fun h => hj (Set.mem_singleton_iff.mpr h)
    change pos (t+1) j = pos t j
    rw [step t, Function.update_of_ne e]

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
