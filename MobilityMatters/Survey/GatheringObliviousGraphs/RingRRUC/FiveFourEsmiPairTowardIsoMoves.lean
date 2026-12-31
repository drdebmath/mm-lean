module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SuccModEq
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveConverge
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TwoAdjacent

@[expose] public section

/-!
# The 5-ring with one hole, endpoints stay and inner nodes move inward

| Source | Lean | Status |
|---|---|---|
| Navarra2025Oblivious, Corollary III.1 (pp. 5–6) | `fiveFour_esmiPairTowardIsoMoves` | PROVED (CONDITIONAL: the move hypotheses of this case) |

Case where pair robots move toward each other and the isolated robot moves (piece of hub task
#1396), under no multiplicity detection and round robin, for every multiplicity.

**The adversary.** One fixed cyclic order.  In coordinates `g + σ x` (`σ = ±1`) a split
configuration has the isolated node `0` and the pair `2, 3`.  Its pair robots cross.  The invariant
`TmC` asks for five robots in activation order, with any others between them: isolated, far pair
node `3`, isolated, near pair node `2`, and a robot at `3` after every robot at `2`; before the
first of them only robots at `2` act.  The first isolated robot moves to `1` (`TmB`: hole `4`).
Now the endpoints `0, 3` stay and the robots at `2` move to `1`.  When `2` empties, the
configuration is split again with isolated node `3` and pair `0, 1`, and the same five-robot pattern
holds in the coordinates rotated by `3`.  At the start (`TmS`) the inner robot next to an endpoint
tower acts first and joins the other inner robot.  No configuration of the run is gathered.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ### Activation order -/

/-- The waiting times `W` before and `W'` after the activation of the robot `a`. -/
structure TmShift {k : ℕ} (a : Fin k) (W W' : Fin k → ℕ) : Prop where
  zero : W a = 0
  next : ∀ r, r ≠ a → W' r + 1 = W r
  last : ∀ r, r ≠ a → W' r < W' a

/-- The split configuration: isolated node `0`, pair `2, 3`, with the five witnesses. -/
def TmC {k : ℕ} (W : Fin k → ℕ) (κ : Fin k → ZMod 5) : Prop :=
  (∀ r, κ r = 0 ∨ κ r = 2 ∨ κ r = 3) ∧ ∃ i p j b e, κ i = 0 ∧ κ p = 3 ∧ κ j = 0 ∧ κ b = 2 ∧
    κ e = 3 ∧ W i < W p ∧ W p < W j ∧ W j < W b ∧ (∀ r, W r < W i → κ r = 2) ∧
    ∀ r, κ r = 2 → W r < W e

/-- Four occupied nodes, hole `4`, while the robots at `2` move to `1`.  The robot `m` is the first
that moved to `1`; the witnesses `p` at `3` and `j` at `0` act in this order, before `b` or in the
next round. -/
def TmB {k : ℕ} (W : Fin k → ℕ) (κ : Fin k → ZMod 5) : Prop :=
  (∀ r, κ r ≠ 4) ∧ ∃ m e b p j, κ m = 1 ∧ κ e = 3 ∧ κ b = 2 ∧ κ p = 3 ∧ κ j = 0 ∧ W e < W m ∧
    (∀ r, κ r = 2 → W r < W e) ∧ (∀ r, κ r = 1 → W m ≤ W r) ∧
    ((W p < W j ∧ W j < W b) ∨ (W j < W b ∧ W m < W p) ∨ (W m < W p ∧ W p < W j))

/-- The start: hole `1`, a tower at `0`, and the only robot `d` at `4` acts first. -/
def TmS {k : ℕ} (W : Fin k → ℕ) (κ : Fin k → ZMod 5) : Prop :=
  (∀ r, κ r ≠ 1) ∧ ∃ d i p j b, κ d = 4 ∧ κ i = 0 ∧ κ p = 3 ∧ κ j = 0 ∧ κ b = 2 ∧ W d = 0 ∧
    W i < W p ∧ W p < W j ∧ W j < W b ∧ (∀ r, κ r = 4 → r = d) ∧ ∀ r, W r < W i → r = d

private theorem tm_ne {k : ℕ} {a r : Fin k} {W W' : Fin k → ℕ} (sh : TmShift a W W')
    (h : 0 < W r) : r ≠ a := by
  rintro rfl; have := sh.zero; omega

private theorem tm_col {k : ℕ} {κ : Fin k → ZMod 5} {a r : Fin k} {x y : ZMod 5}
    (hr : κ r = x) (ha : κ a = y) (h : x ≠ y) : r ≠ a := by
  rintro rfl; exact h (hr.symm.trans ha)

private theorem tm_C_iso {k : ℕ} {a : Fin k} {W W' : Fin k → ℕ} {κ : Fin k → ZMod 5}
    (sh : TmShift a W W') (h : TmC W κ) (ha : κ a = 0) : TmB W' (Function.update κ a 1) := by
  obtain ⟨cov, i, p, j, b, e, hi, hp, hj, hb, he, h1, h2, h3, hf, hl⟩ := h
  have ia : i = a := by
    by_contra ne
    have q := sh.next i ne
    have := hf a (by rw [sh.zero]; omega)
    rw [ha] at this
    exact absurd this (by decide)
  have h4 := hl b hb
  have np := tm_ne sh (r := p) (by omega)
  have nj := tm_ne sh (r := j) (by omega)
  have nb := tm_ne sh (r := b) (by omega)
  have ne := tm_ne sh (r := e) (by omega)
  have up (r) (h : r ≠ a) : Function.update κ a 1 r = κ r := Function.update_of_ne h _ _
  have sp := sh.next p np
  have sj := sh.next j nj
  have sb := sh.next b nb
  have se := sh.next e ne
  refine ⟨?_, a, e, b, p, j, Function.update_self .., (up _ ne).trans he, (up _ nb).trans hb,
    (up _ np).trans hp, (up _ nj).trans hj, sh.last e ne, ?_, ?_, Or.inl ⟨by omega, by omega⟩⟩
  · intro r
    by_cases q : r = a
    · rw [q, Function.update_self]; decide
    rw [up r q]
    rcases cov r with q | q | q <;> rw [q] <;> decide
  · intro r hr
    by_cases q : r = a
    · rw [q, Function.update_self] at hr; exact absurd hr (by decide)
    rw [up r q] at hr
    have := hl r hr
    have := sh.next r q
    omega
  · intro r hr
    by_cases q : r = a
    · rw [q]
    rw [up r q] at hr
    rcases cov r with q | q | q <;> rw [q] at hr <;> exact absurd hr (by decide)

private theorem tm_C_pair {k : ℕ} {a : Fin k} {W W' : Fin k → ℕ} {κ : Fin k → ZMod 5}
    (sh : TmShift a W W') (h : TmC W κ) (ha : κ a ≠ 0) :
    κ a = 2 ∧ TmC W' (Function.update κ a 3) := by
  obtain ⟨cov, i, p, j, b, e, hi, hp, hj, hb, he, h1, h2, h3, hf, hl⟩ := h
  have ni : i ≠ a := by rintro rfl; exact ha hi
  have si := sh.next i ni
  have h4 := hl b hb
  have np := tm_ne sh (r := p) (by omega)
  have nj := tm_ne sh (r := j) (by omega)
  have nb := tm_ne sh (r := b) (by omega)
  have ne := tm_ne sh (r := e) (by omega)
  have up (r) (h : r ≠ a) : Function.update κ a 3 r = κ r := Function.update_of_ne h _ _
  have sp := sh.next p np
  have sj := sh.next j nj
  have sb := sh.next b nb
  refine ⟨hf a (by rw [sh.zero]; omega), ?_, i, p, j, b, a, (up _ ni).trans hi,
    (up _ np).trans hp, (up _ nj).trans hj, (up _ nb).trans hb, Function.update_self ..,
    by omega, by omega, by omega, ?_, ?_⟩
  · intro r
    by_cases q : r = a
    · rw [q, Function.update_self]; decide
    rw [up r q]; exact cov r
  · intro r hr
    have q : r ≠ a := by rintro rfl; have := sh.last i ni; omega
    rw [up r q]
    have := sh.next r q
    exact hf r (by omega)
  · intro r hr
    refine sh.last r ?_
    rintro rfl
    rw [Function.update_self] at hr; exact absurd hr (by decide)

private theorem tm_B_stay {k : ℕ} {a : Fin k} {W W' : Fin k → ℕ} {κ : Fin k → ZMod 5}
    (sh : TmShift a W W') (h : TmB W κ) (ha : κ a = 0 ∨ κ a = 3) : TmB W' κ := by
  obtain ⟨cov, m, e, b, p, j, hm, he, hb, hp, hj, h1, hl, hu, ord⟩ := h
  have h2 := hl b hb
  have n2 (r) (hr : κ r = 2) : r ≠ a := by
    rintro rfl; rw [hr] at ha; exact absurd ha (by decide)
  have n1 (r) (hr : κ r = 1) : r ≠ a := by
    rintro rfl; rw [hr] at ha; exact absurd ha (by decide)
  have npj : p ≠ j := tm_col hp hj (by decide)
  have sm := sh.next m (n1 m hm)
  have se := sh.next e (tm_ne sh (by omega))
  have sb := sh.next b (n2 b hb)
  have lm := sh.last m (n1 m hm)
  refine ⟨cov, m, e, b, p, j, hm, he, hb, hp, hj, by omega, ?_, ?_, ?_⟩
  · intro r hr; have := hl r hr; have := sh.next r (n2 r hr); omega
  · intro r hr; have := hu r hr; have := sh.next r (n1 r hr); omega
  · by_cases ep : p = a
    · have z := sh.zero
      have sj := sh.next j (fun q => npj (ep.trans q.symm))
      rw [← ep] at z lm
      omega
    have sp := sh.next p ep
    by_cases ej : j = a
    · have z := sh.zero
      have lp := sh.last p ep
      rw [← ej] at z lp
      omega
    have sj := sh.next j ej
    omega

private theorem tm_B_one {k : ℕ} {a : Fin k} {W W' : Fin k → ℕ} {κ : Fin k → ZMod 5}
    (sh : TmShift a W W') (h : TmB W κ) : κ a ≠ 1 := by
  obtain ⟨cov, m, e, b, p, j, hm, he, hb, hp, hj, h1, hl, hu, ord⟩ := h
  intro ha
  have := hu a ha
  have := sh.zero
  omega

private theorem tm_B_in {k : ℕ} {a : Fin k} {W W' : Fin k → ℕ} {κ : Fin k → ZMod 5}
    (sh : TmShift a W W') (h : TmB W κ) (ha : κ a = 2) :
    TmB W' (Function.update κ a 1) ∨ TmC W' (fun r => Function.update κ a 1 r + 2) := by
  obtain ⟨cov, m, e, b, p, j, hm, he, hb, hp, hj, h1, hl, hu, ord⟩ := h
  have up (r) (h : r ≠ a) : Function.update κ a 1 r = κ r := Function.update_of_ne h _ _
  have z := sh.zero
  have nm : m ≠ a := tm_col hm ha (by decide)
  have ne : e ≠ a := tm_col he ha (by decide)
  have np : p ≠ a := tm_col hp ha (by decide)
  have nj : j ≠ a := tm_col hj ha (by decide)
  have sm := sh.next m nm
  have se := sh.next e ne
  have sp := sh.next p np
  have sj := sh.next j nj
  by_cases ex : ∃ b', b' ≠ a ∧ κ b' = 2
  · left
    obtain ⟨b', nb, hb', ord'⟩ : ∃ b', b' ≠ a ∧ κ b' = 2 ∧
        ((W p < W j ∧ W j < W b') ∨ (W j < W b' ∧ W m < W p) ∨ (W m < W p ∧ W p < W j)) := by
      by_cases q : b = a
      · obtain ⟨b', nb, hb'⟩ := ex
        rw [q] at ord
        exact ⟨b', nb, hb', by omega⟩
      · exact ⟨b, q, hb, ord⟩
    have sb := sh.next b' nb
    refine ⟨?_, m, e, b', p, j, (up _ nm).trans hm, (up _ ne).trans he, (up _ nb).trans hb',
      (up _ np).trans hp, (up _ nj).trans hj, by omega, ?_, ?_, by omega⟩
    · intro r
      by_cases q : r = a
      · rw [q, Function.update_self]; decide
      rw [up r q]; exact cov r
    · intro r hr
      by_cases q : r = a
      · rw [q, Function.update_self] at hr; exact absurd hr (by decide)
      rw [up r q] at hr
      have := hl r hr
      have := sh.next r q
      omega
    · intro r hr
      by_cases q : r = a
      · rw [q]; exact (sh.last m nm).le
      rw [up r q] at hr
      have := hu r hr
      have := sh.next r q
      omega
  · right
    have only (r) (q : r ≠ a) : κ r ≠ 2 := fun h => ex ⟨r, q, h⟩
    have ba : b = a := by by_contra q; exact only b q hb
    rw [ba] at ord
    obtain ⟨i, hi, hmin⟩ : ∃ i, κ i = 3 ∧ ∀ r, κ r = 3 → W i ≤ W r := by
      obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (fun r => κ r = 3)) W
        ⟨p, by simp [hp]⟩
      exact ⟨i, by simpa using hi, fun r hr => hmin r (by simp [hr])⟩
    have ni : i ≠ a := tm_col hi ha (by decide)
    have si := sh.next i ni
    have hie := hmin e he
    have val (r) (q : r ≠ a) {x : ZMod 5} (h : κ r = x) :
        Function.update κ a 1 r + 2 = x + 2 := by rw [up r q, h]
    have self : Function.update κ a 1 a + 2 = 3 := by rw [Function.update_self]; decide
    refine ⟨?_, i, m, p, j, a, val i ni hi, val m nm hm, val p np hp, val j nj hj, self,
      by omega, by omega, by omega, ?_, ?_⟩
    · intro r
      by_cases q : r = a
      · rw [q]; exact Or.inr (Or.inr self)
      have := (show ∀ x : ZMod 5, x ≠ 4 → x ≠ 2 → (x + 2 = 0 ∨ x + 2 = 2 ∨ x + 2 = 3) by decide)
        _ (cov r) (only r q)
      simpa only [up r q] using this
    · intro r hr
      have q : r ≠ a := by rintro rfl; have := sh.last i ni; omega
      have sr := sh.next r q
      have q3 : κ r ≠ 3 := fun h => by have := hmin r h; omega
      have q1 : κ r ≠ 1 := fun h => by have := hu r h; omega
      exact val r q ((show ∀ x : ZMod 5, x ≠ 4 → x ≠ 2 → x ≠ 3 → x ≠ 1 → x = 0 by decide)
        _ (cov r) (only r q) q3 q1)
    · intro r hr
      refine sh.last r ?_
      rintro rfl
      exact absurd (hr.symm.trans self) (by decide)

private theorem tm_S {k : ℕ} {a : Fin k} {W W' : Fin k → ℕ} {κ : Fin k → ZMod 5}
    (sh : TmShift a W W') (h : TmS W κ) : κ a = 4 ∧ TmC W' (Function.update κ a 3) := by
  obtain ⟨cov, d, i, p, j, b, hd, hi, hp, hj, hb, h0, h1, h2, h3, h4, hf⟩ := h
  have da : d = a := by by_contra q; have := sh.next d q; omega
  rw [da] at hd
  have up (r) (h : r ≠ a) : Function.update κ a 3 r = κ r := Function.update_of_ne h _ _
  have ni : i ≠ a := tm_col hi hd (by decide)
  have np : p ≠ a := tm_col hp hd (by decide)
  have nj : j ≠ a := tm_col hj hd (by decide)
  have nb : b ≠ a := tm_col hb hd (by decide)
  have si := sh.next i ni
  have sp := sh.next p np
  have sj := sh.next j nj
  have sb := sh.next b nb
  refine ⟨hd, ?_, i, p, j, b, a, (up _ ni).trans hi, (up _ np).trans hp, (up _ nj).trans hj,
    (up _ nb).trans hb, Function.update_self .., by omega, by omega, by omega, ?_, ?_⟩
  · intro r
    by_cases q : r = a
    · rw [q, Function.update_self]; decide
    rw [up r q]
    exact (show ∀ x : ZMod 5, x ≠ 1 → x ≠ 4 → (x = 0 ∨ x = 2 ∨ x = 3) by decide)
      _ (cov r) (fun h => q ((h4 r h).trans da))
  · intro r hr
    have q : r ≠ a := by rintro rfl; have := sh.last i ni; omega
    have := sh.next r q
    exact absurd ((hf r (by omega)).trans da) q
  · intro r hr
    refine sh.last r ?_
    rintro rfl
    rw [Function.update_self] at hr; exact absurd hr (by decide)

/-! ### Occupied nodes -/

private theorem tm_C_img {k : ℕ} {W : Fin k → ℕ} {κ : Fin k → ZMod 5} (h : TmC W κ) (x : ZMod 5) :
    (∃ l, κ l = x) ↔ x = 0 ∨ x = 2 ∨ x = 3 := by
  obtain ⟨cov, i, p, j, b, e, hi, hp, hj, hb, -⟩ := h
  constructor
  · rintro ⟨l, rfl⟩; exact cov l
  · rintro (rfl | rfl | rfl)
    exacts [⟨i, hi⟩, ⟨b, hb⟩, ⟨p, hp⟩]

private theorem tm_B_img {k : ℕ} {W : Fin k → ℕ} {κ : Fin k → ZMod 5} (h : TmB W κ) (x : ZMod 5) :
    (∃ l, κ l = x) ↔ x ≠ 4 := by
  obtain ⟨cov, m, e, b, p, j, hm, he, hb, hp, hj, -⟩ := h
  constructor
  · rintro ⟨l, rfl⟩; exact cov l
  · intro hx
    rcases (show ∀ x : ZMod 5, x ≠ 4 → x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by decide) x hx with
      rfl | rfl | rfl | rfl
    exacts [⟨j, hj⟩, ⟨m, hm⟩, ⟨b, hb⟩, ⟨p, hp⟩]

private theorem tm_S_img {k : ℕ} {W : Fin k → ℕ} {κ : Fin k → ZMod 5} (h : TmS W κ) (x : ZMod 5) :
    (∃ l, κ l = x) ↔ x ≠ 1 := by
  obtain ⟨cov, d, i, p, j, b, hd, hi, hp, hj, hb, -⟩ := h
  constructor
  · rintro ⟨l, rfl⟩; exact cov l
  · intro hx
    rcases (show ∀ x : ZMod 5, x ≠ 1 → x = 0 ∨ x = 2 ∨ x = 3 ∨ x = 4 by decide) x hx with
      rfl | rfl | rfl | rfl
    exacts [⟨i, hi⟩, ⟨b, hb⟩, ⟨p, hp⟩, ⟨d, hd⟩]

/-! ### One activation -/

/-- The invariant: in some signed coordinates `c` is one of the three kinds. -/
def TmGood {k : ℕ} (W : Fin k → ℕ) (c : Fin k → ZMod 5) : Prop :=
  ∃ (g : ZMod 5) (s : Bool) (κ : Fin k → ZMod 5), (∀ r, c r = g + sign s * κ r) ∧
    (TmS W κ ∨ TmB W κ ∨ TmC W κ)

private theorem tm_inj : ∀ (s : Bool) (g a b : ZMod 5),
    g + sign s * a = g + sign s * b ↔ a = b := by decide

private theorem tm_move {alg : RingProgram} {W' : Fin alg.robots → ℕ} {a : Fin alg.robots}
    {c κ : Fin alg.robots → ZMod 5} {g : ZMod 5} {s : Bool}
    (hc : ∀ r, c r = g + sign s * κ r) (u : Bool) (V : ZMod 5 → ℕ) (m : Move)
    (hm : alg.move 5 V = m) (hv : ∀ z, V z = 0 ∨ V z = 1)
    (occ : ∀ z, (∃ l, κ l = κ a + sign u * z) ↔ V z = 1) (v : ZMod 5)
    (hd : κ a + sign u * m.delta = v)
    (good : TmGood W' (fun r => g + sign s * Function.update κ a v r)) :
    ∃ o, TmGood W' (Function.update c a (dest .none alg c o a)) := by
  have eq (z : ZMod 5) : c a + sign (s == u) * z = g + sign s * (κ a + sign u * z) := by
    rw [hc, sign_beq]; ring
  have H : view .none c (c a) (s == u) = V := by
    refine (cv_view_of c (c a) (s == u) (fun z => V z = 1) ?_).trans ?_
    · intro z
      rw [eq, ← occ z]
      exact exists_congr (fun l => by rw [hc l]; exact tm_inj s g _ _)
    · funext z; rcases hv z with h | h <;> simp [h]
  refine ⟨s == u, ?_⟩
  have hdest : dest .none alg c (s == u) a = g + sign s * v := by
    unfold dest; rw [H, hm, eq, hd]
  rw [hdest]
  convert good using 1
  funext r
  by_cases q : r = a
  · rw [q, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne q, Function.update_of_ne q, hc]

private theorem tm_step (alg : RingProgram)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .fwd)
    (hP : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd)
    (hiso : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    {a : Fin alg.robots} {W W' : Fin alg.robots → ℕ} {c : Fin alg.robots → ZMod 5}
    (sh : TmShift a W W') (h : TmGood W c) :
    ∃ o, TmGood W' (Function.update c a (dest .none alg c o a)) := by
  obtain ⟨g, s, κ, hc, h | h | h⟩ := h
  · obtain ⟨ha, next⟩ := tm_S sh h
    refine tm_move hc false _ _ h1 (by decide) ?_ 3 (by rw [ha]; decide)
      ⟨g, s, _, fun _ => rfl, Or.inr (Or.inr next)⟩
    intro z; rw [ha]; exact (tm_S_img h _).trans (by revert z; decide)
  · have img := tm_B_img h
    have stay (ha : κ a = 0 ∨ κ a = 3) :
        TmGood W' (fun r => g + sign s * Function.update κ a (κ a) r) := by
      rw [Function.update_eq_self]
      exact ⟨g, s, κ, fun _ => rfl, Or.inr (Or.inl (tm_B_stay sh h ha))⟩
    rcases (show ∀ x : ZMod 5, x ≠ 4 → x ≠ 1 → x = 0 ∨ x = 2 ∨ x = 3 by decide) _
      (h.1 a) (tm_B_one sh h) with ha | ha | ha
    · refine tm_move hc true _ _ h0 (by decide) ?_ (κ a) (by simp [Move.delta]) (stay (Or.inl ha))
      intro z; rw [ha]; exact (img _).trans (by revert z; decide)
    · refine tm_move hc false _ _ h1 (by decide) ?_ 1 (by rw [ha]; decide) ?_
      · intro z; rw [ha]; exact (img _).trans (by revert z; decide)
      rcases tm_B_in sh h ha with q | q
      · exact ⟨g, s, _, fun _ => rfl, Or.inr (Or.inl q)⟩
      · refine ⟨g + sign s * 3, s, _, fun r => ?_, Or.inr (Or.inr q)⟩
        exact (show ∀ (g : ZMod 5) (s : Bool) (x : ZMod 5),
          g + sign s * x = g + sign s * 3 + sign s * (x + 2) by decide) g s _
    · refine tm_move hc false _ _ h0 (by decide) ?_ (κ a) (by simp [Move.delta]) (stay (Or.inr ha))
      intro z; rw [ha]; exact (img _).trans (by revert z; decide)
  · have img := tm_C_img h
    by_cases ha : κ a = 0
    · have good : TmGood W' (fun r => g + sign s * Function.update κ a 1 r) :=
        ⟨g, s, _, fun _ => rfl, Or.inr (Or.inl (tm_C_iso sh h ha))⟩
      generalize he : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = mv at hiso
      cases mv with
      | stay => exact absurd rfl hiso
      | fwd =>
        refine tm_move hc true _ _ he (by decide) ?_ 1 (by rw [ha]; decide) good
        intro z; rw [ha]; exact (img _).trans (by revert z; decide)
      | bwd =>
        refine tm_move hc false _ _ he (by decide) ?_ 1 (by rw [ha]; decide) good
        intro z; rw [ha]; exact (img _).trans (by revert z; decide)
    · obtain ⟨ha, next⟩ := tm_C_pair sh h ha
      refine tm_move hc true _ _ hP (by decide) ?_ 3 (by rw [ha]; decide)
        ⟨g, s, _, fun _ => rfl, Or.inr (Or.inr next)⟩
      intro z; rw [ha]; exact (img _).trans (by revert z; decide)

private theorem tm_separate {k : ℕ} {W : Fin k → ℕ} {c : Fin k → ZMod 5} (h : TmGood W c) :
    ¬ Gathered c := by
  intro hg
  obtain ⟨g, s, κ, hc, h⟩ := h
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ : (∃ l, κ l = 0) ∧ ∃ l, κ l = 3 := by
    rcases h with h | h | h
    · exact ⟨(tm_S_img h _).2 (by decide), (tm_S_img h _).2 (by decide)⟩
    · exact ⟨(tm_B_img h _).2 (by decide), (tm_B_img h _).2 (by decide)⟩
    · exact ⟨(tm_C_img h _).2 (by decide), (tm_C_img h _).2 (by decide)⟩
  have e := hg i j
  rw [hc, hc, tm_inj, hi, hj] at e
  exact absurd e (by decide)

/-! ### The fixed order and the run -/

/-- The turns the robot `r` waits at time `t` in the cyclic order `π`. -/
def tmWait {k : ℕ} (π : Equiv.Perm (Fin k)) (t : ℕ) (r : Fin k) : ℕ :=
  ((π.symm r).val + k - t % k) % k

private theorem tm_shift {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) :
    TmShift (ta_act k hk π t) (tmWait π t) (tmWait π (t + 1)) := by
  have hm := Nat.mod_lt t hk
  have hs := Shared.succ_mod_eq_ite hk t
  have hv : (π.symm (ta_act k hk π t)).val = t % k := by simp [ta_act]
  have hne (r) (h : r ≠ ta_act k hk π t) : (π.symm r).val ≠ t % k := by
    intro e
    apply h
    rw [← hv] at e
    exact π.symm.injective (Fin.ext e)
  have key (x : ℕ) (hx : x < k) :
      (x = t % k → (x + k - t % k) % k = 0 ∧ (x + k - (t + 1) % k) % k = k - 1) ∧
      (x ≠ t % k → (x + k - (t + 1) % k) % k + 1 = (x + k - t % k) % k ∧
        (x + k - (t + 1) % k) % k < k - 1) := by
    rw [hs]
    generalize t % k = m at *
    have h1 : x + k - (if m + 1 < k then m + 1 else 0) < 2 * k := by split_ifs <;> omega
    rw [mod_eq_ite_of_lt_two_mul (by omega : x + k - m < 2 * k), mod_eq_ite_of_lt_two_mul h1]
    split_ifs <;> omega
  have ka := (key _ (π.symm (ta_act k hk π t)).isLt).1 hv
  refine ⟨ka.1, fun r hr => ((key _ (π.symm r).isLt).2 (hne r hr)).1, fun r hr => ?_⟩
  have := ((key _ (π.symm r).isLt).2 (hne r hr)).2
  unfold tmWait
  rw [ka.2]
  exact this

private theorem tm_start {k : ℕ} (hk : 5 ≤ k) (st : Fin k → ZMod 5) (y : ZMod 5)
    (hy : ∀ j, st j ≠ y) (hcov : ∀ x, x ≠ y → ∃ j, st j = x)
    (hinner : ∀ i j, (st i = y + 2 ∨ st i = y - 2) → st i = st j → i = j) :
    ∃ π : Equiv.Perm (Fin k), TmGood (tmWait π 0) st := by
  classical
  obtain ⟨s, i, j, hij, hi, hj⟩ : ∃ s : Bool, ∃ i j, i ≠ j ∧ st i = y + sign s ∧
      st j = y + sign s := by
    by_contra hno
    have hinj : Function.Injective st := by
      intro i j e
      by_contra ne
      rcases (show ∀ y x : ZMod 5, x ≠ y → x = y + sign true ∨ x = y + sign false ∨ x = y + 2 ∨
        x = y - 2 by decide) y (st i) (hy i) with q | q | q | q
      · exact hno ⟨true, i, j, ne, q, e.symm.trans q⟩
      · exact hno ⟨false, i, j, ne, q, e.symm.trans q⟩
      · exact ne (hinner i j (Or.inl q) e)
      · exact ne (hinner i j (Or.inr q) e)
    have := Fintype.card_lt_of_injective_of_notMem _ hinj (b := y)
      (by rintro ⟨i, hi⟩; exact hy i hi)
    simp only [Fintype.card_fin, ZMod.card] at this
    omega
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin k → ZMod 5, ∀ r, κ r = sign (!s) * (st r - (y + sign s)) :=
    ⟨_, fun _ => rfl⟩
  have hc (r) : st r = (y + sign s) + sign (!s) * κ r := by
    rw [hκ]
    exact (show ∀ (s : Bool) (g x : ZMod 5), x = g + sign (!s) * (sign (!s) * (x - g)) by decide)
      s _ _
  have col (x : ZMod 5) (hx : x ≠ 1) : ∃ r, κ r = x := by
    obtain ⟨r, hr⟩ := hcov ((y + sign s) + sign (!s) * x)
      ((show ∀ (s : Bool) (y x : ZMod 5), x ≠ 1 → (y + sign s) + sign (!s) * x ≠ y by decide)
        s y x hx)
    exact ⟨r, (tm_inj (!s) (y + sign s) _ _).1 ((hc r).symm.trans hr)⟩
  have k0 (r) (h : st r = y + sign s) : κ r = 0 := by rw [hκ, h, sub_self, mul_zero]
  have ki := k0 i hi
  have kj := k0 j hj
  obtain ⟨d, kd⟩ := col 4 (by decide)
  obtain ⟨p, kp⟩ := col 3 (by decide)
  obtain ⟨b, kb⟩ := col 2 (by decide)
  have single (r) (h : κ r = 4) : r = d := by
    refine hinner r d ?_ (by rw [hc r, hc d, h, kd])
    rw [hc r, h]
    exact (show ∀ (s : Bool) (y : ZMod 5), (y + sign s) + sign (!s) * 4 = y + 2 ∨
      (y + sign s) + sign (!s) * 4 = y - 2 by decide) s y
  have hid : i ≠ d := tm_col ki kd (by decide)
  have hpd : p ≠ d := tm_col kp kd (by decide)
  have hjd : j ≠ d := tm_col kj kd (by decide)
  have hbd : b ≠ d := tm_col kb kd (by decide)
  have hpi : p ≠ i := tm_col kp ki (by decide)
  have hbi : b ≠ i := tm_col kb ki (by decide)
  have hjp : j ≠ p := tm_col kj kp (by decide)
  have hbp : b ≠ p := tm_col kb kp (by decide)
  have hbj : b ≠ j := tm_col kb kj (by decide)
  obtain ⟨key, hkey⟩ : ∃ key : Fin k → ℕ, ∀ r, key r =
      if r = d then 0 else if r = i then 1 else if r = p then 2 else if r = j then 3 else 4 :=
    ⟨_, fun _ => rfl⟩
  have ed : key d = 0 := by rw [hkey, ite_eq_left rfl]
  have ei : key i = 1 := by rw [hkey, ite_eq_right hid, ite_eq_left rfl]
  have ep : key p = 2 := by rw [hkey, ite_eq_right hpd, ite_eq_right hpi, ite_eq_left rfl]
  have ej : key j = 3 := by rw [hkey, ite_eq_right hjd, ite_eq_right hij.symm, ite_eq_right hjp, ite_eq_left rfl]
  have eb : key b = 4 := by rw [hkey, ite_eq_right hbd, ite_eq_right hbi, ite_eq_right hbp, ite_eq_right hbj]
  have big (r) (h : r ≠ d) (h' : r ≠ i) : 1 < key r := by
    rw [hkey, ite_eq_right h, ite_eq_right h']; split_ifs <;> omega
  have hk0 : 0 < k := by omega
  refine ⟨Tuple.sort key, y + sign s, !s, κ, hc, Or.inl ?_⟩
  have w0 (r) : tmWait (Tuple.sort key) 0 r = ((Tuple.sort key).symm r).val := by
    unfold tmWait
    rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (Fin.isLt _)]
  have lt (r q) (h : key r < key q) :
      tmWait (Tuple.sort key) 0 r < tmWait (Tuple.sort key) 0 q := by
    rw [w0, w0]; exact cv_place_lt key r q h
  refine ⟨fun r h => hy r ?_, d, i, p, j, b, kd, ki, kp, kj, kb, ?_, lt _ _ (by omega),
    lt _ _ (by omega), lt _ _ (by omega), single, ?_⟩
  · rw [hc r, h]
    exact (show ∀ (s : Bool) (y : ZMod 5), (y + sign s) + sign (!s) * 1 = y by decide) s y
  · by_contra q
    let f := Tuple.sort key ⟨0, hk0⟩
    have hf : tmWait (Tuple.sort key) 0 f = 0 := by rw [w0]; simp [f]
    have nf : f ≠ d := fun e => q (by rw [← e]; exact hf)
    have pos : key d < key f := by
      by_cases e : f = i
      · rw [e]; omega
      · have := big f nf e; omega
    have := lt d f pos
    omega
  · intro r hr
    by_contra q
    by_cases e : r = i
    · rw [e] at hr; omega
    · have := lt i r (by have := big r q e; omega)
      omega

theorem fiveFour_esmiPairTowardIsoMoves (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (y : ZMod w.n) (hy : ∀ j, w.start alg.robots j ≠ y)
    (hcov : ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move w.n (fun z => if z = -2 then 0 else 1) = .fwd)
    (hinner : ∀ i j, (w.start alg.robots i = y + 2 ∨ w.start alg.robots i = y - 2) →
      w.start alg.robots i = w.start alg.robots j → i = j)
    (hother : alg.move w.n (fun z => if z = 2 then 0 else 1) ≠ .stay)
    (htoward : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd))
    (hnoStay : ¬ (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hnoOut : ¬ (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd))
    (hiso : (alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  rcases w with ⟨n, hn, st⟩
  change n = 5 at h5
  subst n
  have hk0 : 0 < alg.robots := by omega
  have hP : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd := by
    generalize he : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = mv
    cases mv with
    | stay => exact absurd (Or.inl he) hnoStay
    | fwd => rfl
    | bwd => exact absurd (Or.inl he) hnoOut
  obtain ⟨π, init⟩ := tm_start hk (st alg.robots) y hy hcov hinner
  let act := ta_act alg.robots hk0 π
  let State (t : ℕ) := {q : Fin alg.robots → ZMod 5 // TmGood (tmWait π t) q}
  have next (t : ℕ) (q : State t) : ∃ o, TmGood (tmWait π (t + 1))
      (Function.update q.val (act t) (dest .none alg q.val o (act t))) :=
    tm_step alg h0 h1 hP hiso (tm_shift hk0 π t) q.property
  let turn (t : ℕ) (q : State t) : Bool := Classical.choose (next t q)
  let advance (t : ℕ) (q : State t) : State (t + 1) :=
    ⟨Function.update q.val (act t) (dest .none alg q.val (turn t q) (act t)),
      Classical.choose_spec (next t q)⟩
  let run : ∀ t, State t := Nat.rec (motive := State) ⟨st alg.robots, init⟩ advance
  have step (t : ℕ) : (run (t + 1)).val = Function.update (run t).val (act t)
      (dest .none alg (run t).val (turn t (run t)) (act t)) := rfl
  refine ⟨{ pos := fun t => (run t).val
            active := cv_sched alg.robots hk0 π
            orient := fun t _ => turn t (run t)
            start := rfl
            step_active := ?_
            step_idle := ?_
            sched := by rw [hs, ho]; exact cv_sched_ok alg.robots hk0 π },
    not_gathers_of_forall (fun t => tm_separate (run t).property)⟩
  · intro t j hj
    have e : j = act t := Set.mem_singleton_iff.mp hj
    change (run (t + 1)).val j = dest axes.multiplicity alg (run t).val (turn t (run t)) j
    rw [e, step t, Function.update_self, hm]
  · intro t j hj
    have e : j ≠ act t := fun h => hj (Set.mem_singleton_iff.mpr h)
    change (run (t + 1)).val j = (run t).val j
    rw [step t, Function.update_of_ne e]

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
