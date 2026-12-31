module

public import MobilityMatters.Formalization.Bound.ObliviousExploration.RingSsync
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Row of `oblivious-exploration/ring_ssync`: four robots on rings of odd size (hub task 6094)

[Lamani2010Ring] (arXiv 0910.0832v1), Appendix A, pp. 14-23: four oblivious robots explore, with
stop, every ring of odd size `n > 7` in the ATOM (SSYNC) model, from every tower-free start.  The
row is existential in the program.  The proof uses the library's own four-robot `program`, which
follows the source's three phases (gather, create one tower, explore) with simpler rules; it is
not a transcription of Algorithms 5-8, and Lemmas 6-14 are not formalised one by one.

| Source | Lean | Status |
|---|---|---|
| [Lamani2010Ring] App. A p. 14, Lemma 14 p. 23: four robots, odd `n > 7`, SSYNC | `lamani_row` (`obligation_Lamani2010Ring_ring_ssync_0_at_model`) | PROVED in `model_ring_ssync` |
| the same, for `program` on one ring | `program_solves` | PROVED |
| the class is inhabited and the goal is met (`n = 9`) | `lamani_row_met` | PROVED |
| Algorithms 5-8 (Exploration-odd) and Lemmas 6-13 as printed | none | NOT STATED |

**The program.**  A robot reads the distances `a, b, e, d` between successive robots from its own
node, in each direction; `En a b e d` says that it steps in that direction.  On an odd ring a
tower-free configuration has no rotation, and a symmetric one is `a, b, e, b` with `a` even and `e`
odd.
* Symmetric: the pair around `a` closes it, except that the pair around `e` opens it when `b ≥ 2`
  and either `a = 2`, or `a = e + 1` and `b` is odd.  At `a = 2`, `b = 1` the pair around `a` meets
  in a tower on the axis.
* No axis: with `a < e` and `b < d`, the two robots next to the one between `a` and `b` step
  towards it until `a = b = 1`; then the fourth robot approaches until its smaller distance is 2;
  then the middle robot joins its neighbour away from the fourth robot.
* One tower, a robot on each side: each walks away from the tower up to distance `(n - 1) / 2`.
* One tower, both robots on one side (distances 2 and 4): the far one steps to 3, the near one to
  1, and the far one walks round the ring to the other side of the tower.

**The proof.**  `Rep` places a configuration by its distances, `Rep.lift` turns a round into
displacements, `Stage` lists the shapes of a run with a lexicographic rank, `Stage.step` shows that
every round that changes the configuration lowers the rank, `Stage.covered` shows that a terminal
configuration has every node visited.

**Model reading (declared deviations, audit #874).**  `model_ring_ssync` gives the robots exact
counts at every node (strong multiplicity) and `n`; both are stronger than the source.  `program`
uses `n` only as the sum of the distances it reads.  The exclusions `n` even and `n ≤ 7` are the
source's (p. 14: "We consider rings of odd size n such that n > 7").

Evidence only, not used in the proof: an enumeration of all tower-free starts and all activated
sets for `n = 9, 11, 13, 15, 17, 19` found no cycle and full coverage at every terminal
configuration.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RowsRingSsync

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphRobots

/-! ## The program -/

/-- The **enabled readings**: the robot steps towards its first robot when the distances between
successive robots, read from it, are `a, b, e, d` (`d` closes the ring).  In order: symmetric
configuration, closing the even gap; symmetric configuration, opening the odd gap; asymmetric
configuration (gathering in, approaching, creating the tower); one tower, walking away from it;
one tower with both other robots on one side (three rules). -/
def En (a b e d : ℕ) : Prop :=
  1 ≤ a ∧ 1 ≤ d ∧
    ((1 ≤ b ∧ 1 ≤ e ∧ b = d ∧ a % 2 = 0 ∧ ¬ (2 ≤ b ∧ (a = 2 ∨ (a = e + 1 ∧ b % 2 = 1)))) ∨
      (1 ≤ b ∧ 1 ≤ e ∧ a = e ∧ b % 2 = 0 ∧ 2 ≤ a ∧ (b = 2 ∨ (b = d + 1 ∧ a % 2 = 1))) ∨
      (1 ≤ b ∧ 1 ≤ e ∧ b ≠ d ∧ a ≠ e ∧
        ((a < e ∧ b < d ∧ 2 ≤ a) ∨ (b = 1 ∧ e = 1 ∧ 2 < a ∧ a < d) ∨
          (a = 1 ∧ d = 1 ∧ e = 2 ∧ 3 ≤ b))) ∨
      (e = 0 ∧ 2 ≤ d ∧ 2 * d + 1 < a + b + d ∧ 2 ≤ b ∧ 2 * b < a + b + d) ∨
      (e = 0 ∧ a = 2 ∧ b = 2 ∧ a + b + d < 2 * d) ∨
      (a = 2 ∧ b = 0 ∧ d = 1 ∧ 2 ≤ e) ∨
      (b = 0 ∧ e = 1 ∧ 2 ≤ a ∧ 2 ≤ d))

/-- The number of robots at distance `y` from a robot whose reading starts with `a, b, e`. -/
def pat (a b e y : ℕ) : ℕ :=
  (if y = 0 then 1 else 0) + (if y = a then 1 else 0) + (if y = a + b then 1 else 0) +
    (if y = a + b + e then 1 else 0)

/-- The view `v` has an enabled reading. -/
def Fwd (n : ℕ) (v : RingView n) : Prop :=
  ∃ a b e d : ℕ, a + b + e + d = n ∧ En a b e d ∧ ∀ y < n, v (y : ZMod n) = pat a b e y

open scoped Classical in
/-- The **rule**: forward if the view has an enabled reading, else backward if its mirror image
has one, else stay. -/
noncomputable def rule (n : ℕ) (v : RingView n) : RingStep :=
  if Fwd n v then .forward else if Fwd n (fun x => v (-x)) then .backward else .stay

/-- The **four-robot program** (the placement is never read: the start is the adversary's). -/
noncomputable def program : ObliviousRingProgram where
  robots := 4
  initPos := fun n _ i => ((i : ℕ) : ZMod n)
  compute := rule

/-- The view of robot `i` in the positions `c` under the orientation `b`. -/
def view (n : ℕ) (c : Fin 4 → ZMod n) (i : Fin 4) (b : Bool) : RingView n :=
  fun x => ringCount c (c i + ringSign n b * x)

/-- Where robot `i` goes when it is activated with the orientation `b`. -/
noncomputable def moveOf (n : ℕ) (c : Fin 4 → ZMod n) (i : Fin 4) (b : Bool) : ZMod n :=
  match rule n (view n c i b) with
  | .stay => c i
  | .forward => c i + ringSign n b
  | .backward => c i - ringSign n b

/-- One atomic round of an arbitrary set of robots, each with its own orientation. -/
def Step (n : ℕ) (c c' : Fin 4 → ZMod n) : Prop :=
  ∀ i, c' i = c i ∨ ∃ b, c' i = moveOf n c i b

/-- No robot moves, whatever its orientation. -/
def Terminal (n : ℕ) (c : Fin 4 → ZMod n) : Prop :=
  ∀ i b, moveOf n c i b = c i

/-! ## Readings -/

/-- A view determines its reading. -/
theorem pat_unique {n a b e d a' b' e' d' : ℕ} (hs : a + b + e + d = n) (hd : 1 ≤ d)
    (hs' : a' + b' + e' + d' = n) (hd' : 1 ≤ d')
    (h : ∀ y < n, pat a b e y = pat a' b' e' y) : a = a' ∧ b = b' ∧ e = e' ∧ d = d' := by
  have hp : List.Perm [a, a + b, a + b + e] [a', a' + b', a' + b' + e'] := by
    rw [List.perm_iff_count]
    intro y
    by_cases hy : y < n
    · have := h y hy
      simp only [pat, eq_comm (a := y)] at this
      simp only [List.count_cons, List.count_nil, beq_iff_eq]
      omega
    · rw [List.count_eq_zero.2, List.count_eq_zero.2] <;> simp <;> omega
  have hl := List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (by simp; omega) (by simp; omega) hp
  simp only [List.cons.injEq, and_true] at hl
  omega

/-- The configuration `c` read from the node `x` in the direction `s`: the robots
`σ 0, σ 1, σ 2, σ 3` follow each other at the distances `a, b, e`, and `d` closes the ring. -/
structure Rep {n : ℕ} (c : Fin 4 → ZMod n) (σ : Equiv.Perm (Fin 4)) (s : Bool) (x : ZMod n)
    (a b e d : ℕ) : Prop where
  sum : a + b + e + d = n
  h0 : c (σ 0) = x
  h1 : c (σ 1) = x + ringSign n s * (a : ZMod n)
  h2 : c (σ 2) = x + ringSign n s * ((a : ZMod n) + b)
  h3 : c (σ 3) = x + ringSign n s * ((a : ZMod n) + b + e)

/-- The four distances sum to `0` in `ZMod n`. -/
theorem Rep.cast {n : ℕ} {c : Fin 4 → ZMod n} {σ s x a b e d} (h : Rep c σ s x a b e d) :
    (a : ZMod n) + b + e + d = 0 := by
  have := congrArg (Nat.cast : ℕ → ZMod n) h.sum
  push_cast at this
  rw [this]; exact ZMod.natCast_self n

/-- Read from the next robot. -/
theorem Rep.rot {n : ℕ} {c : Fin 4 → ZMod n} {σ s x a b e d} (h : Rep c σ s x a b e d) :
    Rep c ((finRotate 4).trans σ) s (x + ringSign n s * (a : ZMod n)) b e d a := by
  have hz := h.cast
  have e0 : finRotate 4 0 = 1 := by decide
  have e1 : finRotate 4 1 = 2 := by decide
  have e2 : finRotate 4 2 = 3 := by decide
  have e3 : finRotate 4 3 = 0 := by decide
  refine ⟨by have := h.sum; omega, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Equiv.trans_apply, e0, e1, e2, e3, h.h0, h.h1, h.h2, h.h3]
  · ring
  · ring
  · linear_combination -(ringSign n s) * hz

/-- Read in the other direction. -/
theorem Rep.flip {n : ℕ} {c : Fin 4 → ZMod n} {σ s x a b e d} (h : Rep c σ s x a b e d) :
    Rep c ((Equiv.swap 1 3).trans σ) (!s) x d e b a := by
  have hz := h.cast
  have e0 : Equiv.swap (1 : Fin 4) 3 0 = 0 := by decide
  have e1 : Equiv.swap (1 : Fin 4) 3 1 = 3 := by decide
  have e2 : Equiv.swap (1 : Fin 4) 3 2 = 2 := by decide
  have e3 : Equiv.swap (1 : Fin 4) 3 3 = 1 := by decide
  refine ⟨by have := h.sum; omega, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Equiv.trans_apply, e0, e1, e2, e3, h.h0, h.h1, h.h2, h.h3, ringSign_not]
  · linear_combination (ringSign n s) * hz
  · linear_combination (ringSign n s) * hz
  · linear_combination (ringSign n s) * hz

/-- An orientation is its own inverse. -/
theorem sign_mul (n : ℕ) (s : Bool) : ringSign n s * ringSign n s = 1 := by
  cases s <;> simp [ringSign]

/-- Distances below `n` are read off the nodes. -/
theorem at_iff {n : ℕ} (s : Bool) (x : ZMod n) {u y : ℕ} (hu : u < n) (hy : y < n) :
    x + ringSign n s * (u : ZMod n) = x + ringSign n s * (y : ZMod n) ↔ y = u := by
  constructor
  · intro h
    have h' : (u : ZMod n) = (y : ZMod n) := by
      linear_combination (ringSign n s) * h - ((u : ZMod n) - y) * sign_mul n s
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hy] at h'
    exact h'.symm
  · rintro rfl; rfl

/-- The robots on a node, counted along the labelling `σ`. -/
theorem count_eq {n : ℕ} (c : Fin 4 → ZMod n) (σ : Equiv.Perm (Fin 4)) (z : ZMod n) :
    ringCount c z = (if c (σ 0) = z then 1 else 0) + (if c (σ 1) = z then 1 else 0) +
      (if c (σ 2) = z then 1 else 0) + (if c (σ 3) = z then 1 else 0) := by
  rw [ringCount, Finset.card_filter, ← Equiv.sum_comp σ, Fin.sum_univ_four]

/-- The first robot has the enabled reading exactly when its distances are enabled. -/
theorem Rep.fwd_iff {n : ℕ} {c : Fin 4 → ZMod n} {σ s x a b e d} (h : Rep c σ s x a b e d) :
    Fwd n (view n c (σ 0) s) ↔ En a b e d := by
  have hsum := h.sum
  have hv : 1 ≤ d → ∀ y < n, view n c (σ 0) s (y : ZMod n) = pat a b e y := by
    intro hd y hy
    have k0 := at_iff s x (u := 0) (y := y) (by omega) hy
    have k1 := at_iff s x (u := a) (y := y) (by omega) hy
    have k2 := at_iff s x (u := a + b) (y := y) (by omega) hy
    have k3 := at_iff s x (u := a + b + e) (y := y) (by omega) hy
    push_cast at k0 k1 k2 k3
    rw [mul_zero, add_zero] at k0
    simp only [view]
    rw [count_eq c σ, h.h1, h.h2, h.h3, h.h0]
    simp only [k0, k1, k2, k3, pat]
  constructor
  · rintro ⟨a', b', e', d', hs', hen, hy⟩
    by_cases hd : 1 ≤ d
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := pat_unique hsum hd hs' hen.2.1
        (fun y hyn => (hv hd y hyn).symm.trans (hy y hyn))
      exact hen
    · exfalso
      have h1 := hy 0 (by have := hen.1; omega)
      have hz := h.cast
      have hd0 : d = 0 := by omega
      have h3 : c (σ 3) = x := by
        rw [h.h3]; subst hd0; push_cast at hz; linear_combination (ringSign n s) * hz
      simp only [view] at h1
      rw [count_eq c σ, h3, h.h0] at h1
      have := hen.1
      simp [pat, show ¬ (0 = a') by omega, show ¬ (0 = a' + b') by omega,
        show ¬ (0 = a' + b' + e') by omega] at h1
  · intro hen
    exact ⟨a, b, e, d, hsum, hen, hv hen.2.1⟩

/-- The mirror image of a view is the view in the other orientation. -/
theorem view_neg (n : ℕ) (c : Fin 4 → ZMod n) (i : Fin 4) (b : Bool) :
    (fun x => view n c i b (-x)) = view n c i (!b) := by
  funext x
  cases b <;> simp [view, ringSign]

/-- The move of the first robot. -/
theorem Rep.move {n : ℕ} {c : Fin 4 → ZMod n} {σ s x a b e d} (h : Rep c σ s x a b e d)
    (b' : Bool) : moveOf n c (σ 0) b' = c (σ 0) ∨
      (moveOf n c (σ 0) b' = c (σ 0) + ringSign n s ∧ En a b e d) ∨
      (moveOf n c (σ 0) b' = c (σ 0) - ringSign n s ∧ En d e b a) := by
  have h1 := h.fwd_iff
  have h2 : Fwd n (view n c (σ 0) (!s)) ↔ En d e b a := h.flip.fwd_iff
  rw [← h1, ← h2]
  have hb : b' = s ∨ b' = !s := by cases b' <;> cases s <;> simp
  unfold moveOf rule
  rw [view_neg]
  rcases hb with rfl | rfl
  · split_ifs with p q <;> simp_all
  · rw [Bool.not_not]
    split_ifs with p q <;> simp_all [ringSign_not, sub_eq_add_neg]

/-- If the first robot stays, it is not enabled in either direction. -/
theorem Rep.not_en {n : ℕ} (hn : 3 ≤ n) {c : Fin 4 → ZMod n} {σ s x a b e d}
    (h : Rep c σ s x a b e d) (ht : Terminal n c) : ¬ En a b e d ∧ ¬ En d e b a := by
  have h1 := h.fwd_iff
  have h2 : Fwd n (view n c (σ 0) (!s)) ↔ En d e b a := h.flip.fwd_iff
  rw [← h1, ← h2]
  have hs : ringSign n s ≠ 0 := by
    have : Fact (1 < n) := ⟨by omega⟩
    cases s <;> simp [ringSign]
  have := ht (σ 0) s
  unfold moveOf rule at this
  rw [view_neg] at this
  split_ifs at this with p q <;> simp_all

/-- The displacement `m` a round may apply to a robot with distances `a, b, e, d`. -/
def Mv (m : ℤ) (a b e d : ℕ) : Prop := m = 0 ∨ (m = 1 ∧ En a b e d) ∨ (m = -1 ∧ En d e b a)

/-- A round displaces the first robot by an allowed `m`. -/
theorem Rep.lift0 {n : ℕ} {c c' : Fin 4 → ZMod n} {σ s x a b e d} (h : Rep c σ s x a b e d)
    (hst : Step n c c') :
    ∃ m : ℤ, Mv m a b e d ∧ c' (σ 0) = c (σ 0) + ringSign n s * (m : ZMod n) := by
  rcases hst (σ 0) with h' | ⟨b', h'⟩
  · exact ⟨0, Or.inl rfl, by simp [h']⟩
  · rcases h.move b' with q | ⟨q, he⟩ | ⟨q, he⟩
    · exact ⟨0, Or.inl rfl, by simp [h', q]⟩
    · exact ⟨1, Or.inr (Or.inl ⟨rfl, he⟩), by simp [h', q]⟩
    · exact ⟨-1, Or.inr (Or.inr ⟨rfl, he⟩), by simp [h', q, sub_eq_add_neg]⟩

/-- A round, on the distances. -/
theorem Rep.lift {n : ℕ} {c c' : Fin 4 → ZMod n} {σ s x a b e d} (h : Rep c σ s x a b e d)
    (hst : Step n c c') : ∃ m0 m1 m2 m3 : ℤ, Mv m0 a b e d ∧ Mv m1 b e d a ∧ Mv m2 e d a b ∧
      Mv m3 d a b e ∧
      (∀ a' b' e' d' : ℕ, (a' : ℤ) = a - m0 + m1 → (b' : ℤ) = b - m1 + m2 →
        (e' : ℤ) = e - m2 + m3 → (d' : ℤ) = d - m3 + m0 →
        Rep c' σ s (x + ringSign n s * (m0 : ZMod n)) a' b' e' d') ∧
      (m0 = 0 → m1 = 0 → m2 = 0 → m3 = 0 → c' = c) := by
  obtain ⟨m0, k0, r0⟩ := h.lift0 hst
  obtain ⟨m1, k1, r1⟩ := h.rot.lift0 hst
  obtain ⟨m2, k2, r2⟩ := h.rot.rot.lift0 hst
  obtain ⟨m3, k3, r3⟩ := h.rot.rot.rot.lift0 hst
  change c' (σ 1) = c (σ 1) + _ at r1
  change c' (σ 2) = c (σ 2) + _ at r2
  change c' (σ 3) = c (σ 3) + _ at r3
  refine ⟨m0, m1, m2, m3, k0, k1, k2, k3, ?_, ?_⟩
  · intro a' b' e' d' ha hb he hd
    have hs := h.sum
    have ha' := congrArg (Int.cast : ℤ → ZMod n) ha
    have hb' := congrArg (Int.cast : ℤ → ZMod n) hb
    have he' := congrArg (Int.cast : ℤ → ZMod n) he
    push_cast at ha' hb' he'
    refine ⟨by omega, by rw [r0, h.h0], ?_, ?_, ?_⟩
    · rw [r1, h.h1, ha']; ring
    · rw [r2, h.h2, ha', hb']; ring
    · rw [r3, h.h3, ha', hb', he']; ring
  · rintro rfl rfl rfl rfl
    funext i
    obtain ⟨k, rfl⟩ := σ.surjective i
    fin_cases k
    · simpa using r0
    · simpa using r1
    · simpa using r2
    · simpa using r3

/-- The last robot, placed from the other side. -/
theorem Rep.h3' {n : ℕ} {c : Fin 4 → ZMod n} {σ s x a b e d} (h : Rep c σ s x a b e d) :
    c (σ 3) = x - ringSign n s * (d : ZMod n) := by
  rw [h.h3]; linear_combination (ringSign n s) * h.cast

/-! ## The stages of a run -/

/-- The **stages**, with a rank `(p, q, r)`; `V` is the set of the nodes visited so far.
`hi`, `eq`, `lo`: symmetric, even gap `a`, odd gap `e`; `asym`: no axis; `c1`, `c2`, `c3`: a tower
with both other robots on one side; `w`: a tower with one robot on each side. -/
inductive K {n : ℕ} (V : Set (ZMod n)) (u x : ZMod n) :
    (a b e d p q r : ℕ) → Prop
  | hi {a b e : ℕ} (hb : 1 ≤ b) (he : 1 ≤ e) (ha : a % 2 = 0) (h : e + 1 < a) :
      K V u x a b e b 9 a b
  | eq {a b e q : ℕ} (hb : 1 ≤ b) (he : 1 ≤ e) (ha : a % 2 = 0) (h : a = e + 1)
      (hq : (q = 1 ∧ 4 ≤ a ∧ 2 ≤ b) ∨ (q = 2 ∧ a = 2) ∨ (q = 3 ∧ 4 ≤ a ∧ b = 1)) :
      K V u x a b e b 8 q 0
  | lo {a b e : ℕ} (hb : 1 ≤ b) (ha2 : 2 ≤ a) (ha : a % 2 = 0) (h : a < e) : K V u x a b e b 7 a b
  | asym {a b e d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a < e) (h' : b < d) :
      K V u x a b e d 6 (a + b) (min e d)
  | c1 {d : ℕ} : K V u x 0 2 2 d 5 0 0
  | c2 {d : ℕ} : K V u x 0 2 1 d 4 0 0
  | c3 {e d : ℕ} (he : 2 ≤ e) (hd : 1 ≤ d) (hV : ∀ k : ℕ, k ≤ e + 1 → x + u * (k : ZMod n) ∈ V) :
      K V u x 0 1 e d 3 d 0
  | w {b e d : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d) (hbn : 2 * b < n) (hdn : 2 * d < n)
      (hV : ∀ k : ℕ, k ≤ b → x + u * (k : ZMod n) ∈ V)
      (hV' : ∀ k : ℕ, k ≤ d → x - u * (k : ZMod n) ∈ V) : K V u x 0 b e d 2 e 0

/-- The configuration `c` is at a stage of rank `(p, q, r)`. -/
def Stage {n : ℕ} (V : Set (ZMod n)) (c : Fin 4 → ZMod n) (p q r : ℕ) : Prop :=
  ∃ σ s x a b e d, Rep c σ s x a b e d ∧ K V (ringSign n s) x a b e d p q r

/-- The configuration `c` is at a stage of rank below `(p, q, r)`. -/
def Below {n : ℕ} (V : Set (ZMod n)) (c : Fin 4 → ZMod n) (p q r : ℕ) : Prop :=
  ∃ p' q' r', (p' < p ∨ (p' = p ∧ (q' < q ∨ (q' = q ∧ r' < r)))) ∧ Stage V c p' q' r'

theorem Stage.mono {n : ℕ} {V V' : Set (ZMod n)} {c : Fin 4 → ZMod n} {p q r : ℕ} (hV : V ⊆ V')
    (h : Stage V c p q r) : Stage V' c p q r := by
  obtain ⟨σ, s, x, a, b, e, d, hr, hk⟩ := h
  refine ⟨σ, s, x, a, b, e, d, hr, ?_⟩
  cases hk with
  | hi h1 h2 h3 h4 => exact .hi h1 h2 h3 h4
  | eq h1 h2 h3 h4 h5 => exact .eq h1 h2 h3 h4 h5
  | lo h1 h2 h3 h4 => exact .lo h1 h2 h3 h4
  | asym h1 h2 h3 h4 => exact .asym h1 h2 h3 h4
  | c1 => exact .c1
  | c2 => exact .c2
  | c3 h1 h2 h3 => exact .c3 h1 h2 fun k hk => hV (h3 k hk)
  | w h1 h2 h3 h4 h5 h6 => exact .w h1 h2 h3 h4 (fun k hk => hV (h5 k hk)) fun k hk => hV (h6 k hk)

/-- A tower-free configuration without axis is at stage `asym`. -/
theorem Rep.toAsym {n : ℕ} {c : Fin 4 → ZMod n} {σ s x a b e d} (h : Rep c σ s x a b e d)
    (V : Set (ZMod n)) (ha : 1 ≤ a) (hb : 1 ≤ b) (he : 1 ≤ e) (hd : 1 ≤ d) (hae : a ≠ e)
    (hbd : b ≠ d) : ∃ q r, Stage V c 6 q r := by
  rcases Nat.lt_or_gt_of_ne hae with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hbd with h2 | h2
  · exact ⟨_, _, _, _, _, _, _, _, _, h, .asym ha hb h1 h2⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, h.rot.rot.rot, .asym hd ha h2 h1⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, h.rot, .asym hb he h2 h1⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, h.rot.rot, .asym he hd h1 h2⟩

/-- A tower-free configuration without axis is below every symmetric stage. -/
theorem Rep.belowAsym {n : ℕ} {c : Fin 4 → ZMod n} {σ s x a b e d} (h : Rep c σ s x a b e d)
    (V : Set (ZMod n)) (ha : 1 ≤ a) (hb : 1 ≤ b) (he : 1 ≤ e) (hd : 1 ≤ d) (hae : a ≠ e)
    (hbd : b ≠ d) {p q r : ℕ} (hp : 6 < p) : Below V c p q r := by
  obtain ⟨q', r', hs⟩ := h.toAsym V ha hb he hd hae hbd
  exact ⟨6, q', r', Or.inl hp, hs⟩

/-- Every tower-free configuration on an odd ring is at a stage. -/
theorem Rep.start {n : ℕ} (hn : n % 2 = 1) {c : Fin 4 → ZMod n} {σ s x a b e d}
    (h : Rep c σ s x a b e d) (V : Set (ZMod n)) (ha : 1 ≤ a) (hb : 1 ≤ b) (he : 1 ≤ e)
    (hd : 1 ≤ d) : ∃ p q r, Stage V c p q r := by
  have key : ∀ {σ s x a b e}, Rep c σ s x a b e b → 1 ≤ a → 1 ≤ b → 1 ≤ e → a % 2 = 0 →
      ∃ p q r, Stage V c p q r := by
    intro σ s x a b e h ha hb he ha2
    have hs := h.sum
    rcases Nat.lt_trichotomy a (e + 1) with h1 | h1 | h1
    · exact ⟨_, _, _, _, _, _, _, _, _, _, h, .lo hb (by omega) ha2 (by omega)⟩
    · by_cases h4 : a = 2
      · exact ⟨_, _, _, _, _, _, _, _, _, _, h, .eq (q := 2) hb he ha2 h1 (by omega)⟩
      · by_cases h5 : b = 1
        · exact ⟨_, _, _, _, _, _, _, _, _, _, h, .eq (q := 3) hb he ha2 h1 (by omega)⟩
        · exact ⟨_, _, _, _, _, _, _, _, _, _, h, .eq (q := 1) hb he ha2 h1 (by omega)⟩
    · exact ⟨_, _, _, _, _, _, _, _, _, _, h, .hi hb he ha2 h1⟩
  have hs := h.sum
  by_cases hbd : b = d
  · subst hbd
    by_cases h2 : a % 2 = 0
    · exact key h ha hb he h2
    · exact key h.rot.rot he hb ha (by omega)
  · by_cases hae : a = e
    · subst hae
      by_cases h2 : b % 2 = 0
      · exact key h.rot hb ha hd h2
      · exact key h.rot.rot.rot hd ha hb (by omega)
    · obtain ⟨q, r, hq⟩ := h.toAsym V ha hb he hd hae hbd
      exact ⟨6, q, r, hq⟩

/-- Progress, stage `hi`: symmetric, even gap larger than the odd gap plus one. -/
theorem step_hi {n : ℕ} (hn : n % 2 = 1) (hn9 : 9 ≤ n) (V' : Set (ZMod n))
    {c c' : Fin 4 → ZMod n} {σ : Equiv.Perm (Fin 4)} {s : Bool} {x : ZMod n} {a b e : ℕ}
    (hr : Rep c σ s x a b e b) (hst : Step n c c')
    (hb : 1 ≤ b)
    (he : 1 ≤ e)
    (ha : a % 2 = 0)
    (hlt : e + 1 < a) :
    c' = c ∨ Below V' c' 9 a b := by
  have hs := hr.sum
  obtain ⟨m0, m1, m2, m3, k0, k1, k2, k3, hR, hR0⟩ := hr.lift hst
  unfold Mv En at k0 k1 k2 k3
  have j0 : m0 = 0 ∨ m0 = 1 := by
    clear k1 k2 k3; omega
  have j1 : m1 = 0 ∨ m1 = -1 := by
    clear k0 k2 k3; omega
  have j2 : m2 = 0 := by
    clear k0 k1 k3; omega
  have j3 : m3 = 0 := by
    clear k0 k1 k2; omega
  clear k0 k1 k2 k3
  rcases j0 with rfl | rfl <;> rcases j1 with rfl | rfl
  · exact Or.inl (hR0 rfl rfl j2 j3)
  · exact Or.inr ((hR (a - 1) (b + 1) e b (by omega) (by omega) (by omega) (by omega)).belowAsym
      V' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact Or.inr ((hR (a - 1) b e (b + 1) (by omega) (by omega) (by omega) (by omega)).belowAsym
      V' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  · have h2 := hR (a - 2) (b + 1) e (b + 1) (by omega) (by omega) (by omega) (by omega)
    by_cases h3 : a - 2 = e + 1
    · by_cases h4 : a - 2 = 2
      · exact Or.inr ⟨8, 2, 0, by omega, _, _, _, _, _, _, _, h2,
          .eq (by omega) he (by omega) h3 (by omega)⟩
      · exact Or.inr ⟨8, 1, 0, by omega, _, _, _, _, _, _, _, h2,
          .eq (by omega) he (by omega) h3 (by omega)⟩
    · exact Or.inr ⟨9, _, _, by omega, _, _, _, _, _, _, _, h2,
        .hi (by omega) he (by omega) (by omega)⟩

/-- Progress, stage `eq`: symmetric, even gap one more than the odd gap. -/
theorem step_eq {n : ℕ} (hn : n % 2 = 1) (hn9 : 9 ≤ n) (V' : Set (ZMod n))
    {c c' : Fin 4 → ZMod n} {σ : Equiv.Perm (Fin 4)} {s : Bool} {x : ZMod n} {a b e q : ℕ}
    (hr : Rep c σ s x a b e b) (hst : Step n c c')
    (hb : 1 ≤ b)
    (he : 1 ≤ e)
    (ha : a % 2 = 0)
    (hae : a = e + 1)
    (hq : (q = 1 ∧ 4 ≤ a ∧ 2 ≤ b) ∨ (q = 2 ∧ a = 2) ∨ (q = 3 ∧ 4 ≤ a ∧ b = 1)) :
    c' = c ∨ Below V' c' 8 q 0 := by
  have hs := hr.sum
  obtain ⟨m0, m1, m2, m3, k0, k1, k2, k3, hR, hR0⟩ := hr.lift hst
  unfold Mv En at k0 k1 k2 k3
  by_cases hP : 2 ≤ b ∧ (a = 2 ∨ b % 2 = 1)
  · have j0 : m0 = 0 := by clear k1 k2 k3; omega
    have j1 : m1 = 0 := by
      clear k0 k2 k3; omega
    have j2 : m2 = 0 ∨ m2 = -1 := by
      clear k0 k1 k3; omega
    have j3 : m3 = 0 ∨ m3 = 1 := by
      clear k0 k1 k2; omega
    clear k0 k1 k2 k3
    rcases j2 with rfl | rfl <;> rcases j3 with rfl | rfl
    · exact Or.inl (hR0 j0 j1 rfl rfl)
    · have h2 := hR a b a (b - 1) (by omega) (by omega) (by omega) (by omega)
      by_cases h3 : b % 2 = 0
      · exact Or.inr ⟨8, 1, 0, by omega, _, _, _, _, _, _, _, h2.rot,
          .eq (by omega) (by omega) h3 (by omega) (by omega)⟩
      · exact Or.inr ⟨7, _, _, by omega, _, _, _, _, _, _, _, h2.rot.rot.rot,
          .lo (by omega) (by omega) (by omega) (by omega)⟩
    · have h2 := hR a (b - 1) a b (by omega) (by omega) (by omega) (by omega)
      by_cases h3 : b % 2 = 0
      · exact Or.inr ⟨8, 1, 0, by omega, _, _, _, _, _, _, _, h2.rot.rot.rot,
          .eq (by omega) (by omega) h3 (by omega) (by omega)⟩
      · exact Or.inr ⟨7, _, _, by omega, _, _, _, _, _, _, _, h2.rot,
          .lo (by omega) (by omega) (by omega) (by omega)⟩
    · exact Or.inr ⟨7, _, _, by omega, _, _, _, _, _, _, _,
        hR a (b - 1) (e + 2) (b - 1) (by omega) (by omega) (by omega) (by omega),
        .lo (by omega) (by omega) (by omega) (by omega)⟩
  · have j0 : m0 = 0 ∨ m0 = 1 := by clear k1 k2 k3; omega
    have j1 : m1 = 0 ∨ m1 = -1 := by
      clear k0 k2 k3; omega
    have j2 : m2 = 0 := by
      clear k0 k1 k3; omega
    have j3 : m3 = 0 := by
      clear k0 k1 k2; omega
    clear k0 k1 k2 k3
    rcases j0 with rfl | rfl <;> rcases j1 with rfl | rfl
    · exact Or.inl (hR0 rfl rfl j2 j3)
    · have h2 := hR e (b + 1) e b (by omega) (by omega) (by omega) (by omega)
      by_cases h3 : b % 2 = 0
      · exact Or.inr ⟨7, _, _, by omega, _, _, _, _, _, _, _, h2.rot.rot.rot,
          .lo (by omega) (by omega) (by omega) (by omega)⟩
      · exact Or.inr ⟨8, 2, 0, by omega, _, _, _, _, _, _, _, h2.rot,
          .eq (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · have h2 := hR e b e (b + 1) (by omega) (by omega) (by omega) (by omega)
      by_cases h3 : b % 2 = 0
      · exact Or.inr ⟨7, _, _, by omega, _, _, _, _, _, _, _, h2.rot,
          .lo (by omega) (by omega) (by omega) (by omega)⟩
      · exact Or.inr ⟨8, 2, 0, by omega, _, _, _, _, _, _, _, h2.rot.rot.rot,
          .eq (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · exact Or.inr ⟨7, _, _, by omega, _, _, _, _, _, _, _,
        hR (a - 2) (b + 1) e (b + 1) (by omega) (by omega) (by omega) (by omega),
        .lo (by omega) (by omega) (by omega) (by omega)⟩

/-- Progress, stage `lo`: symmetric, even gap smaller than the odd gap. -/
theorem step_lo {n : ℕ} (hn : n % 2 = 1) (hn9 : 9 ≤ n) {V V' : Set (ZMod n)}
    {c c' : Fin 4 → ZMod n} {σ : Equiv.Perm (Fin 4)} {s : Bool} {x : ZMod n} {a b e : ℕ}
    (hr : Rep c σ s x a b e b) (hst : Step n c c') (hV : V ⊆ V')
    (hc : ∀ i, c i ∈ V) (hc' : ∀ i, c' i ∈ V')
    (hb : 1 ≤ b)
    (ha2 : 2 ≤ a)
    (ha : a % 2 = 0)
    (hlt : a < e) :
    c' = c ∨ Below V' c' 7 a b := by
  have hs := hr.sum
  obtain ⟨m0, m1, m2, m3, k0, k1, k2, k3, hR, hR0⟩ := hr.lift hst
  unfold Mv En at k0 k1 k2 k3
  by_cases hP : 2 ≤ b ∧ a = 2
  · have j0 : m0 = 0 := by clear k1 k2 k3; omega
    have j1 : m1 = 0 := by
      clear k0 k2 k3; omega
    have j2 : m2 = 0 ∨ m2 = -1 := by
      clear k0 k1 k3; omega
    have j3 : m3 = 0 ∨ m3 = 1 := by
      clear k0 k1 k2; omega
    clear k0 k1 k2 k3
    rcases j2 with rfl | rfl <;> rcases j3 with rfl | rfl
    · exact Or.inl (hR0 j0 j1 rfl rfl)
    · exact Or.inr ((hR a b (e + 1) (b - 1) (by omega) (by omega) (by omega)
        (by omega)).belowAsym V' (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega))
    · exact Or.inr ((hR a (b - 1) (e + 1) b (by omega) (by omega) (by omega)
        (by omega)).belowAsym V' (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega))
    · exact Or.inr ⟨7, _, _, by omega, _, _, _, _, _, _, _,
        hR a (b - 1) (e + 2) (b - 1) (by omega) (by omega) (by omega) (by omega),
        .lo (by omega) (by omega) (by omega) (by omega)⟩
  · have j0 : m0 = 0 ∨ m0 = 1 := by clear k1 k2 k3; omega
    have j1 : m1 = 0 ∨ m1 = -1 := by
      clear k0 k2 k3; omega
    have j2 : m2 = 0 := by
      clear k0 k1 k3; omega
    have j3 : m3 = 0 := by
      clear k0 k1 k2; omega
    clear k0 k1 k2 k3
    rcases j0 with rfl | rfl <;> rcases j1 with rfl | rfl
    · exact Or.inl (hR0 rfl rfl j2 j3)
    · exact Or.inr ((hR (a - 1) (b + 1) e b (by omega) (by omega) (by omega)
        (by omega)).belowAsym V' (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega))
    · exact Or.inr ((hR (a - 1) b e (b + 1) (by omega) (by omega) (by omega)
        (by omega)).belowAsym V' (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega))
    · by_cases h4 : a = 2
      · -- the tower is created on the axis
        have hb1 : b = 1 := by omega
        subst hb1; subst h4
        have h2 := hR 0 2 e 2 (by omega) (by omega) (by omega) (by omega)
        have v0 := hV (hc (σ 0)); have v1 := hV (hc (σ 1))
        have v2 := hV (hc (σ 2)); have v3 := hV (hc (σ 3))
        have w0 := hc' (σ 0)
        rw [hr.h0] at v0; rw [hr.h1] at v1; rw [hr.h2] at v2; rw [hr.h3'] at v3
        rw [h2.h0] at w0
        push_cast at v1 v2 v3 w0
        refine Or.inr ⟨2, _, _, by omega, _, _, _, _, _, _, _, h2,
          .w le_rfl le_rfl (by omega) (by omega) ?_ ?_⟩
        · intro k hk
          interval_cases k <;> push_cast
          · convert w0 using 1; ring
          · convert v1 using 1; ring
          · convert v2 using 1; ring
        · intro k hk
          interval_cases k <;> push_cast
          · convert w0 using 1; ring
          · convert v0 using 1; ring
          · convert v3 using 1; ring
      · exact Or.inr ⟨7, _, _, by omega, _, _, _, _, _, _, _,
          hR (a - 2) (b + 1) e (b + 1) (by omega) (by omega) (by omega) (by omega),
          .lo (by omega) (by omega) (by omega) (by omega)⟩

/-- The displacements in a tower-free configuration without axis. -/
theorem mv_asym {m : ℤ} {a b e d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (he : 1 ≤ e) (hd : 1 ≤ d)
    (hae : a ≠ e) (hbd : b ≠ d) (h : Mv m a b e d) :
    m = 0 ∨ (m = 1 ∧ ((a < e ∧ b < d ∧ 2 ≤ a) ∨ (b = 1 ∧ e = 1 ∧ 2 < a ∧ a < d) ∨
        (a = 1 ∧ d = 1 ∧ e = 2 ∧ 3 ≤ b))) ∨
      (m = -1 ∧ ((d < b ∧ e < a ∧ 2 ≤ d) ∨ (e = 1 ∧ b = 1 ∧ 2 < d ∧ d < a) ∨
        (d = 1 ∧ a = 1 ∧ b = 2 ∧ 3 ≤ e))) := by
  rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨h, ?_⟩)
    unfold En at h'
    omega
  · refine Or.inr (Or.inr ⟨h, ?_⟩)
    unfold En at h'
    omega

/-- Progress, stage `asym`: no axis. -/
theorem step_asym {n : ℕ} (hn : n % 2 = 1) (hn9 : 9 ≤ n) (V' : Set (ZMod n))
    {c c' : Fin 4 → ZMod n} {σ : Equiv.Perm (Fin 4)} {s : Bool} {x : ZMod n} {a b e d : ℕ}
    (hr : Rep c σ s x a b e d) (hst : Step n c c')
    (ha : 1 ≤ a)
    (hb : 1 ≤ b)
    (hae : a < e)
    (hbd : b < d) :
    c' = c ∨ Below V' c' 6 (a + b) (min e d) := by
  have hs := hr.sum
  obtain ⟨m0, m1, m2, m3, k0, k1, k2, k3, hR, hR0⟩ := hr.lift hst
  replace k0 := mv_asym ha hb (by omega) (by omega) (by omega) (by omega) k0
  replace k1 := mv_asym hb (by omega) (by omega) ha (by omega) (by omega) k1
  replace k2 := mv_asym (by omega) (by omega) ha hb (by omega) (by omega) k2
  replace k3 := mv_asym (by omega) ha hb (by omega) (by omega) (by omega) k3
  have j0 : m0 = 0 ∨ (m0 = 1 ∧ 2 ≤ a) := by
    clear k1 k2 k3; omega
  have j1 : m1 = 0 ∨ (m1 = 1 ∧ a = 1 ∧ b = 1 ∧ d = 2) ∨
      (m1 = -1 ∧ a = 1 ∧ b = 1 ∧ e = 2) := by
    clear k0 k2 k3; omega
  have j2 : m2 = 0 ∨ (m2 = -1 ∧ 2 ≤ b) := by
    clear k0 k1 k3; omega
  have j3 : m3 = 0 ∨ (m3 = 1 ∧ a = 1 ∧ b = 1 ∧ 2 < d ∧ d < e) ∨
      (m3 = -1 ∧ a = 1 ∧ b = 1 ∧ 2 < e ∧ e < d) := by
    clear k0 k1 k2; omega
  clear k0 k1 k2 k3
  by_cases hz : m0 = 0 ∧ m1 = 0 ∧ m2 = 0 ∧ m3 = 0
  · exact Or.inl (hR0 hz.1 hz.2.1 hz.2.2.1 hz.2.2.2)
  refine Or.inr ?_
  by_cases h1 : m1 = 0
  · clear j1
    rcases j3 with h3 | ⟨h3, rfl, rfl, h4, h5⟩ | ⟨h3, rfl, rfl, h4, h5⟩
    · obtain ⟨a', ha'⟩ : ∃ a' : ℕ, (a' : ℤ) = a - m0 + m1 := ⟨(a - m0 + m1).toNat, by omega⟩
      obtain ⟨b', hb'⟩ : ∃ b' : ℕ, (b' : ℤ) = b - m1 + m2 := ⟨(b - m1 + m2).toNat, by omega⟩
      obtain ⟨e', he'⟩ : ∃ e' : ℕ, (e' : ℤ) = e - m2 + m3 := ⟨(e - m2 + m3).toNat, by omega⟩
      obtain ⟨d', hd'⟩ : ∃ d' : ℕ, (d' : ℤ) = d - m3 + m0 := ⟨(d - m3 + m0).toNat, by omega⟩
      exact ⟨6, _, _, Or.inr ⟨rfl, Or.inl (by omega)⟩, _, _, _, _, _, _, _,
        hR a' b' e' d' ha' hb' he' hd', .asym (by omega) (by omega) (by omega) (by omega)⟩
    · have h6 : m0 = 0 := by omega
      have h7 : m2 = 0 := by omega
      exact ⟨6, _, _, Or.inr ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩, _, _, _, _, _, _, _,
        hR 1 1 (e + 1) (d - 1) (by omega) (by omega) (by omega) (by omega),
        .asym le_rfl le_rfl (by omega) (by omega)⟩
    · have h6 : m0 = 0 := by omega
      have h7 : m2 = 0 := by omega
      exact ⟨6, _, _, Or.inr ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩, _, _, _, _, _, _, _,
        hR 1 1 (e - 1) (d + 1) (by omega) (by omega) (by omega) (by omega),
        .asym le_rfl le_rfl (by omega) (by omega)⟩
  · rcases j1 with j1 | ⟨j1, rfl, rfl, rfl⟩ | ⟨j1, rfl, rfl, rfl⟩
    · exact absurd j1 h1
    · exact ⟨5, 0, 0, by omega, _, _, _, _, _, _, _,
        (hR 2 0 e 2 (by omega) (by omega) (by omega) (by omega)).flip.rot.rot, .c1⟩
    · exact ⟨5, 0, 0, by omega, _, _, _, _, _, _, _,
        hR 0 2 2 d (by omega) (by omega) (by omega) (by omega), .c1⟩

/-- Progress, stage `c1`: tower, other robots at distances 2 and 4. -/
theorem step_c1 {n : ℕ} (hn9 : 9 ≤ n) (V' : Set (ZMod n))
    {c c' : Fin 4 → ZMod n} {σ : Equiv.Perm (Fin 4)} {s : Bool} {x : ZMod n} {d : ℕ}
    (hr : Rep c σ s x 0 2 2 d) (hst : Step n c c') :
    c' = c ∨ Below V' c' 5 0 0 := by
  have hs := hr.sum
  obtain ⟨m0, m1, m2, m3, k0, k1, k2, k3, hR, hR0⟩ := hr.lift hst
  unfold Mv En at k0 k1 k2 k3
  have j0 : m0 = 0 := by
    clear k1 k2 k3; omega
  have j1 : m1 = 0 := by
    clear k0 k2 k3; omega
  have j2 : m2 = 0 := by
    clear k0 k1 k3; omega
  have j3 : m3 = 0 ∨ m3 = -1 := by
    clear k0 k1 k2; omega
  clear k0 k1 k2 k3
  rcases j3 with j3 | j3
  · exact Or.inl (hR0 j0 j1 j2 j3)
  · exact Or.inr ⟨4, 0, 0, by omega, _, _, _, _, _, _, _,
      hR 0 2 1 (d + 1) (by omega) (by omega) (by omega) (by omega), .c2⟩

/-- Progress, stage `c2`: tower, other robots at distances 2 and 3. -/
theorem step_c2 {n : ℕ} (hn9 : 9 ≤ n) {V V' : Set (ZMod n)}
    {c c' : Fin 4 → ZMod n} {σ : Equiv.Perm (Fin 4)} {s : Bool} {x : ZMod n} {d : ℕ}
    (hr : Rep c σ s x 0 2 1 d) (hst : Step n c c') (hV : V ⊆ V')
    (hc : ∀ i, c i ∈ V) (hc' : ∀ i, c' i ∈ V') :
    c' = c ∨ Below V' c' 4 0 0 := by
  have hs := hr.sum
  obtain ⟨m0, m1, m2, m3, k0, k1, k2, k3, hR, hR0⟩ := hr.lift hst
  unfold Mv En at k0 k1 k2 k3
  have j0 : m0 = 0 := by
    clear k1 k2 k3; omega
  have j1 : m1 = 0 := by
    clear k0 k2 k3; omega
  have j2 : m2 = 0 ∨ m2 = -1 := by
    clear k0 k1 k3; omega
  have j3 : m3 = 0 := by
    clear k0 k1 k2; omega
  clear k0 k1 k2 k3
  rcases j2 with j2 | j2
  · exact Or.inl (hR0 j0 j1 j2 j3)
  · have h2 := hR 0 1 2 d (by omega) (by omega) (by omega) (by omega)
    have w0 := hc' (σ 0); have w2 := hc' (σ 2); have w3 := hc' (σ 3)
    have v2 := hV (hc (σ 2))
    rw [h2.h0] at w0; rw [h2.h2] at w2; rw [h2.h3] at w3; rw [hr.h2] at v2
    subst j0
    push_cast at w0 w2 w3 v2
    refine Or.inr ⟨3, _, _, by omega, _, _, _, _, _, _, _, h2, .c3 le_rfl (by omega) ?_⟩
    intro k hk
    interval_cases k <;> push_cast
    · convert w0 using 1; ring
    · convert w2 using 1; ring
    · convert v2 using 1; ring
    · convert w3 using 1; ring

/-- Progress, stage `c3`: tower with a neighbour, the last robot walks. -/
theorem step_c3 {n : ℕ} {V V' : Set (ZMod n)}
    {c c' : Fin 4 → ZMod n} {σ : Equiv.Perm (Fin 4)} {s : Bool} {x : ZMod n} {e d : ℕ}
    (hr : Rep c σ s x 0 1 e d) (hst : Step n c c') (hV : V ⊆ V') (hc' : ∀ i, c' i ∈ V')
    (he : 2 ≤ e)
    (hd : 1 ≤ d)
    (hvis : ∀ k : ℕ, k ≤ e + 1 → x + ringSign n s * (k : ZMod n) ∈ V) :
    c' = c ∨ Below V' c' 3 d 0 := by
  have hs := hr.sum
  obtain ⟨m0, m1, m2, m3, k0, k1, k2, k3, hR, hR0⟩ := hr.lift hst
  unfold Mv En at k0 k1 k2 k3
  have j0 : m0 = 0 := by
    clear k1 k2 k3; omega
  have j1 : m1 = 0 := by
    clear k0 k2 k3; omega
  have j2 : m2 = 0 := by
    clear k0 k1 k3; omega
  have j3 : m3 = 0 ∨ (m3 = 1 ∧ 2 ≤ d) := by
    clear k0 k1 k2; omega
  clear k0 k1 k2 k3
  rcases j3 with j3 | ⟨j3, hd2⟩
  · exact Or.inl (hR0 j0 j1 j2 j3)
  · have h2 := hR 0 1 (e + 1) (d - 1) (by omega) (by omega) (by omega) (by omega)
    have w3 := hc' (σ 3)
    rw [h2.h3] at w3
    subst j0
    refine Or.inr ⟨3, _, _, by omega, _, _, _, _, _, _, _, h2, .c3 (by omega) (by omega) ?_⟩
    intro k hk
    by_cases hk' : k ≤ e + 1
    · convert hV (hvis k hk') using 1; push_cast; ring
    · obtain rfl : k = e + 1 + 1 := by omega
      convert w3 using 1; push_cast; ring

/-- Progress, stage `w`: tower with one robot walking on each side. -/
theorem step_w {n : ℕ} (hn : n % 2 = 1) (hn9 : 9 ≤ n) {V V' : Set (ZMod n)}
    {c c' : Fin 4 → ZMod n} {σ : Equiv.Perm (Fin 4)} {s : Bool} {x : ZMod n} {b e d : ℕ}
    (hr : Rep c σ s x 0 b e d) (hst : Step n c c') (hV : V ⊆ V') (hc' : ∀ i, c' i ∈ V')
    (hb : 2 ≤ b)
    (hd : 2 ≤ d)
    (hbn : 2 * b < n)
    (hdn : 2 * d < n)
    (hvis : ∀ k : ℕ, k ≤ b → x + ringSign n s * (k : ZMod n) ∈ V)
    (hvis' : ∀ k : ℕ, k ≤ d → x - ringSign n s * (k : ZMod n) ∈ V) :
    c' = c ∨ Below V' c' 2 e 0 := by
  have hs := hr.sum
  obtain ⟨m0, m1, m2, m3, k0, k1, k2, k3, hR, hR0⟩ := hr.lift hst
  unfold Mv En at k0 k1 k2 k3
  have j0 : m0 = 0 := by
    clear k1 k2 k3; omega
  have j1 : m1 = 0 := by
    clear k0 k2 k3; omega
  have j2 : m2 = 0 ∨ (m2 = 1 ∧ 2 * b + 1 < n) := by
    clear k0 k1 k3; omega
  have j3 : m3 = 0 ∨ (m3 = -1 ∧ 2 * d + 1 < n) := by
    clear k0 k1 k2; omega
  clear k0 k1 k2 k3
  by_cases hz : m2 = 0 ∧ m3 = 0
  · exact Or.inl (hR0 j0 j1 hz.1 hz.2)
  obtain ⟨b', hb'⟩ : ∃ b' : ℕ, (b' : ℤ) = b - m1 + m2 := ⟨(b - m1 + m2).toNat, by omega⟩
  obtain ⟨e', he'⟩ : ∃ e' : ℕ, (e' : ℤ) = e - m2 + m3 := ⟨(e - m2 + m3).toNat, by omega⟩
  obtain ⟨d', hd'⟩ : ∃ d' : ℕ, (d' : ℤ) = d - m3 + m0 := ⟨(d - m3 + m0).toNat, by omega⟩
  have h2 := hR 0 b' e' d' (by omega) hb' he' hd'
  have w2 := hc' (σ 2); have w3 := hc' (σ 3)
  rw [h2.h2] at w2; rw [h2.h3'] at w3
  subst j0
  refine Or.inr ⟨2, _, _, by omega, _, _, _, _, _, _, _, h2,
    .w (by omega) (by omega) (by omega) (by omega) ?_ ?_⟩
  · intro k hk
    by_cases hk' : k ≤ b
    · convert hV (hvis k hk') using 1; push_cast; ring
    · obtain rfl : k = b' := by omega
      convert w2 using 1; push_cast; ring
  · intro k hk
    by_cases hk' : k ≤ d
    · convert hV (hvis' k hk') using 1; push_cast; ring
    · obtain rfl : k = d' := by omega
      exact w3

/-- **Progress**: a round changes nothing or lowers the rank. -/
theorem Stage.step {n : ℕ} (hn : n % 2 = 1) (hn9 : 9 ≤ n) {V V' : Set (ZMod n)}
    {c c' : Fin 4 → ZMod n} {p q r : ℕ} (h : Stage V c p q r) (hst : Step n c c') (hV : V ⊆ V')
    (hc : ∀ i, c i ∈ V) (hc' : ∀ i, c' i ∈ V') : c' = c ∨ Below V' c' p q r := by
  obtain ⟨σ, s, x, a, b, e, d, hr, hk⟩ := h
  cases hk with
  | hi hb he ha hlt => exact step_hi hn hn9 V' hr hst hb he ha hlt
  | eq hb he ha hae hq => exact step_eq hn hn9 V' hr hst hb he ha hae hq
  | lo hb ha2 ha hlt => exact step_lo hn hn9 hr hst hV hc hc' hb ha2 ha hlt
  | asym ha hb hae hbd => exact step_asym hn hn9 V' hr hst ha hb hae hbd
  | c1 => exact step_c1 hn9 V' hr hst
  | c2 => exact step_c2 hn9 hr hst hV hc hc'
  | c3 he hd hvis => exact step_c3 hr hst hV hc' he hd hvis
  | w hb hd hbn hdn hvis hvis' => exact step_w hn hn9 hr hst hV hc' hb hd hbn hdn hvis hvis'

/-- Every node is at some distance below `n`. -/
theorem exists_dist {n : ℕ} (hn : 0 < n) (s : Bool) (x y : ZMod n) :
    ∃ k < n, y = x + ringSign n s * (k : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨(ringSign n s * (y - x)).val, ZMod.val_lt _, ?_⟩
  rw [ZMod.natCast_val, ZMod.cast_id]
  linear_combination -(y - x) * sign_mul n s

/-- **Coverage**: at a terminal configuration every node has been visited. -/
theorem Stage.covered {n : ℕ} (hn : n % 2 = 1) (hn9 : 9 ≤ n) {V : Set (ZMod n)}
    {c : Fin 4 → ZMod n} {p q r : ℕ} (h : Stage V c p q r) (ht : Terminal n c) (y : ZMod n) :
    y ∈ V := by
  obtain ⟨σ, s, x, a, b, e, d, hr, hk⟩ := h
  have hs := hr.sum
  obtain ⟨p0, -⟩ := hr.not_en (by omega) ht
  obtain ⟨p1, p1'⟩ := hr.rot.not_en (by omega) ht
  obtain ⟨p2, p2'⟩ := hr.rot.rot.not_en (by omega) ht
  obtain ⟨p3, p3'⟩ := hr.rot.rot.rot.not_en (by omega) ht
  obtain ⟨k, hkn, rfl⟩ := exists_dist (by omega) s x y
  have hE := em (2 ≤ b ∧ (a = 2 ∨ b % 2 = 1))
  have hF := em (2 ≤ b ∧ a = 2)
  have hD := em (d = 1)
  cases hk with
  | hi hb he ha hlt =>
    exact absurd ⟨by omega, hb, Or.inl ⟨hb, he, rfl, ha, by omega⟩⟩ p0
  | eq hb he ha hae hq =>
    rcases hE with hP | hP
    · exact absurd ⟨hb, he, Or.inr (Or.inl ⟨by omega, hb, rfl, ha, hP.1, by omega⟩)⟩ p3
    · exact absurd ⟨by omega, hb, Or.inl ⟨hb, he, rfl, ha, by omega⟩⟩ p0
  | lo hb ha2 ha hlt =>
    rcases hF with hP | hP
    · exact absurd ⟨hb, by omega, Or.inr (Or.inl ⟨by omega, hb, rfl, ha, hP.1, by omega⟩)⟩ p3
    · exact absurd ⟨by omega, hb, Or.inl ⟨hb, by omega, rfl, ha, by omega⟩⟩ p0
  | @asym a b e d ha hb hae hbd =>
    by_cases h1 : 2 ≤ a
    · exact absurd ⟨ha, by omega, Or.inr (Or.inr (Or.inl
        ⟨hb, by omega, by omega, by omega, Or.inl ⟨hae, hbd, h1⟩⟩))⟩ p0
    by_cases h2 : 2 ≤ b
    · exact absurd ⟨hb, by omega, Or.inr (Or.inr (Or.inl
        ⟨ha, by omega, by omega, by omega, Or.inl ⟨hbd, hae, h2⟩⟩))⟩ p2'
    obtain rfl : a = 1 := by omega
    obtain rfl : b = 1 := by omega
    rcases Nat.lt_trichotomy e d with h | h | h
    · by_cases h3 : e = 2
      · exact absurd ⟨le_rfl, le_rfl, Or.inr (Or.inr (Or.inl
          ⟨by omega, by omega, by omega, by omega, Or.inr (Or.inr ⟨rfl, rfl, h3, by omega⟩)⟩))⟩ p1'
      · exact absurd ⟨by omega, by omega, Or.inr (Or.inr (Or.inl
          ⟨le_rfl, le_rfl, by omega, by omega, Or.inr (Or.inl ⟨rfl, rfl, by omega, h⟩)⟩))⟩ p3'
    · omega
    · by_cases h3 : d = 2
      · exact absurd ⟨le_rfl, le_rfl, Or.inr (Or.inr (Or.inl
          ⟨by omega, by omega, by omega, by omega, Or.inr (Or.inr ⟨rfl, rfl, h3, by omega⟩)⟩))⟩ p1
      · exact absurd ⟨by omega, by omega, Or.inr (Or.inr (Or.inl
          ⟨le_rfl, le_rfl, by omega, by omega, Or.inr (Or.inl ⟨rfl, rfl, by omega, h⟩)⟩))⟩ p3
  | c1 =>
    exact absurd ⟨by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, rfl, rfl, by omega⟩))))⟩ p3'
  | c2 =>
    exact absurd ⟨by omega, le_rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, rfl, rfl, by omega⟩)))))⟩ p2'
  | c3 he hd hvis =>
    rcases hD with hd1 | hd1
    · exact hvis k (by omega)
    · exact absurd ⟨by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, rfl, by omega, he⟩)))))⟩ p3
  | @w b e d hb hd hbn hdn hvis hvis' =>
    have h1 : 2 * b + 1 = n := by
      by_contra h
      exact p2 ⟨by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, hb, by omega, hd, by omega⟩)))⟩
    have h2 : 2 * d + 1 = n := by
      by_contra h
      exact p3' ⟨by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, hd, by omega, hb, by omega⟩)))⟩
    by_cases hkb : k ≤ b
    · exact hvis k hkb
    · convert hvis' (n - k) (by omega) using 1
      rw [Nat.cast_sub hkn.le, ZMod.natCast_self]; ring

/-- **The runs**: a run that starts at a stage stops, with every node visited. -/
theorem runs {n : ℕ} (hn : n % 2 = 1) (hn9 : 9 ≤ n) (c : ℕ → Fin 4 → ZMod n)
    (V : ℕ → Set (ZMod n)) (hV : ∀ t t', t ≤ t' → V t ⊆ V t') (hc : ∀ t i, c t i ∈ V t)
    (hst : ∀ t, Step n (c t) (c (t + 1)))
    (hfin : ∀ T, (∀ t, T ≤ t → c t = c T) → Terminal n (c T)) :
    ∀ (m : ℕ ×ₗ ℕ ×ₗ ℕ) (p q r t : ℕ), m = toLex (p, toLex (q, r)) → Stage (V t) (c t) p q r →
      ∃ T, (∀ t, T ≤ t → c t = c T) ∧ ∀ y, y ∈ V T := by
  intro m
  induction m using WellFoundedLT.induction with
  | ind m ih =>
    rintro p q r t rfl hs
    by_cases h : ∀ t', t ≤ t' → c t' = c t
    · exact ⟨t, h, hs.covered hn hn9 (hfin t h)⟩
    · have h' : ∃ j, c (t + j) ≠ c t := by
        push Not at h
        obtain ⟨t', h1, h2⟩ := h
        exact ⟨t' - t, by rwa [Nat.add_sub_cancel' h1]⟩
      classical
      have h1 := Nat.find_spec h'
      have h2 := fun j => Nat.find_min h' (m := j)
      generalize Nat.find h' = j at h1 h2
      cases j with
      | zero => exact absurd rfl h1
      | succ j =>
        have h3 : c (t + j) = c t := not_not.1 (h2 j (by omega))
        have hs' : Stage (V (t + j)) (c (t + j)) p q r := by
          rw [h3]; exact hs.mono (hV _ _ (by omega))
        rcases hs'.step hn hn9 (hst (t + j)) (hV _ _ (by omega)) (hc _) (hc _) with h4 | h4
        · exact absurd (h4.trans h3) h1
        · obtain ⟨p', q', r', hlt, h5⟩ := h4
          refine ih _ ?_ p' q' r' (t + j + 1) rfl h5
          simp only [Prod.Lex.toLex_lt_toLex]
          exact hlt

/-- A tower-free placement, read from its smallest node. -/
theorem exists_rep {n : ℕ} (hn : 0 < n) (c : Fin 4 → ZMod n) (hc : Function.Injective c) :
    ∃ σ s x a b e d, Rep c σ s x a b e d ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ e ∧ 1 ≤ d := by
  have : NeZero n := ⟨by omega⟩
  let f : Fin 4 → ℕ := fun i => (c i).val
  have hf : Function.Injective f := (ZMod.val_injective n).comp hc
  have hm : StrictMono (f ∘ Tuple.sort f) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)
  set σ := Tuple.sort f
  have h1 : f (σ 0) < f (σ 1) := hm (by decide)
  have h2 : f (σ 1) < f (σ 2) := hm (by decide)
  have h3 : f (σ 2) < f (σ 3) := hm (by decide)
  have h4 : f (σ 3) < n := ZMod.val_lt _
  have hv : ∀ i, c i = (f i : ZMod n) := fun i => by simp [f]
  refine ⟨σ, true, c (σ 0), f (σ 1) - f (σ 0), f (σ 2) - f (σ 1), f (σ 3) - f (σ 2),
    n - f (σ 3) + f (σ 0), ⟨by omega, rfl, ?_, ?_, ?_⟩, by omega, by omega, by omega, by omega⟩ <;>
    simp only [hv, ringSign, Nat.cast_sub h1.le, Nat.cast_sub h2.le, Nat.cast_sub h3.le] <;> ring

/-- Staying does not depend on the orientation. -/
theorem moveOf_eq_self_of {n : ℕ} (hn : 3 ≤ n) (c : Fin 4 → ZMod n) (i : Fin 4) {b : Bool}
    (h : moveOf n c i b = c i) (b' : Bool) : moveOf n c i b' = c i := by
  have hs : ∀ b, ringSign n b ≠ 0 := by
    have : Fact (1 < n) := ⟨by omega⟩
    intro b
    cases b <;> simp [ringSign]
  have s1 := hs b
  have s2 := hs (!b)
  clear hs
  by_cases hb : b' = b
  · rw [hb]; exact h
  · obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
    unfold moveOf rule at h ⊢
    rw [view_neg] at h ⊢
    rw [Bool.not_not]
    split_ifs at h ⊢ <;> simp_all

/-- **[Lamani2010Ring], Appendix A**: four oblivious robots explore, with stop, every ring of odd
size `n > 7`, from every tower-free start and under every fair SSYNC scheduler. -/
theorem program_solves (w : ObliviousRingInstance) (hodd : Odd w.n) (h7 : 7 < w.n) :
    Models.model_ring_ssync.Solves program w := by
  intro pos hp e hi henv hs
  have hn : w.n % 2 = 1 := Nat.odd_iff.1 hodd
  have hnf : MobilityMatters.Common.NoFaults e := henv.2.2.1
  have hfair : e.sched.Fair := hs.2
  let c : ℕ → Fin 4 → ZMod w.n := fun t i => (e.conf t i).1.1
  have hact : ∀ t i, i ∈ e.sched t → c (t + 1) i = moveOf w.n (c t) i (e.adv t i) := by
    intro t i hit
    have h := hnf t i
    simp only [MobilityMatters.Common.RelaxedExecution.FollowsStep] at h
    show (e.conf (t + 1) i).1.1 = _
    rw [h, MobilityMatters.Common.step_active_position _ _ _ _ _ hit]
    rfl
  have hstep : ∀ t, Step w.n (c t) (c (t + 1)) := by
    intro t i
    by_cases hit : i ∈ e.sched t
    · exact Or.inr ⟨e.adv t i, hact t i hit⟩
    · left
      have h := hnf t i
      simp only [MobilityMatters.Common.RelaxedExecution.FollowsStep] at h
      show (e.conf (t + 1) i).1.1 = (e.conf t i).1.1
      rw [h]
      simp only [MobilityMatters.Common.step]
      split_ifs with h'
      · exact (hit h').elim
      · rfl
  have h0 : c 0 = pos := by
    funext i
    show (e.conf 0 i).1.1 = pos i
    rw [hi]
    rfl
  have hinj : Function.Injective (c 0) := by rw [h0]; exact hp
  let V : ℕ → Set (ZMod w.n) := fun t => {y | ∃ t' ≤ t, ∃ i, c t' i = y}
  obtain ⟨σ, s, x, a, b, g, d, hr, ha, hb, hg, hd⟩ := exists_rep (by omega) (c 0) hinj
  obtain ⟨p, q, r, hst0⟩ := hr.start hn (V 0) ha hb hg hd
  obtain ⟨T, hT, hcov⟩ := runs hn (by omega) c V
    (fun t t' h y hy => by obtain ⟨u, hu, i, hi⟩ := hy; exact ⟨u, by omega, i, hi⟩)
    (fun t i => ⟨t, le_rfl, i, rfl⟩) hstep
    (by
      intro T hT i b
      obtain ⟨t', ht', hit'⟩ := hfair i T
      have h1 := hact t' i hit'
      rw [hT t' ht', hT (t' + 1) (by omega)] at h1
      exact moveOf_eq_self_of w.hn (c T) i h1.symm b)
    _ p q r 0 rfl hst0
  refine ⟨fun y => ?_, T, fun t ht => ?_⟩
  · obtain ⟨t, -, i, hti⟩ := hcov y
    exact ⟨t, i, hti⟩
  · funext i
    exact Prod.ext (Prod.ext (congrFun (hT t ht) i) rfl) rfl

/-- The nine-node ring is in the class of the row, and the program is admitted there and meets
the goal. -/
theorem lamani_row_met : QuestionOnT.Met Models.model_ring_ssync
    (fun w => Odd (Models.model_ring_ssync.size w) ∧ 7 < Models.model_ring_ssync.size w)
    (Bound.atMost (fun _ => 4)) := by
  refine ⟨program, 0, ⟨9, by norm_num⟩, ⟨⟨by decide, by decide⟩, ?_⟩, ⟨by decide, by decide⟩,
    program_solves _ (by decide) (by decide)⟩
  exact le_refl 4

/-- **The row** `obligation_Lamani2010Ring_ring_ssync_0` at its generated model. -/
theorem lamani_row :
    Claims.oblivious_exploration.obligation_Lamani2010Ring_ring_ssync_0_at_model := by
  refine ⟨program, 0, ⟨⟨9, by norm_num⟩, ⟨⟨by decide, by decide⟩, le_refl 4⟩, by decide, by decide⟩,
    trivial, trivial, trivial, fun w hw => program_solves w hw.2.1 hw.2.2⟩

end MobilityMatters.Survey.ObliviousExploration.RowsRingSsync

#print axioms MobilityMatters.Survey.ObliviousExploration.RowsRingSsync.lamani_row
#print axioms MobilityMatters.Survey.ObliviousExploration.RowsRingSsync.lamani_row_met
