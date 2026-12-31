module

public import MobilityMatters.Assemble.GraphRobots.RingRandomized
public import MobilityMatters.Survey.ObliviousExploration.Rows.Shared.OneBitRuns

@[expose] public section
/-!
# Four probabilistic robots explore every ring of more than 8 nodes

Lemma file of `ring-randomized-ssync`, shared by `Rows/RingRandomizedSsyncUpper.lean` and
`Rows/RingRandomizedSsync/Part2.lean` (hub task #6391); moved unchanged from the former, whose module
docstring has the declared deviations and the outline of the proof.

| Source | Lean | Status |
|---|---|---|
| [Devismes2013Probabilistic] (report RR-6838) Theorem 3, p. 23: four probabilistic robots explore every ring of `n > 8` nodes, with probability 1 | `RingRandomizedSsyncUpper.four_robots_explore` | PROVED |
-/

namespace MobilityMatters.Survey.ObliviousExploration.Rows.RingRandomizedSsyncUpper

open MeasureTheory ProbabilityTheory Filter
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GraphRobots.RingRandomized
open MobilityMatters.Schedule MobilityMatters.Formalization
open MobilityMatters.Survey.ObliviousExploration.RowsRingRandomizedSsync
  (bitsAt next OneBit trace_succ_next ae_eventually_not measurable_firstBit)

/-! ## The rule -/

/-- **The rule without a tower.**  A robot reads the holes `a, b, p, d` on the way round the ring:
`a` is the hole in front of it and `d` the one behind it.  It tries to move forward if the hole
behind it is a longest one, except into a hole of length one whose other neighbour may enter it
too; or if both its neighbouring segments touch (`b = d = 0`) and the hole in front is shorter than
the opposite one (this includes the inner robots of a 4-segment); or in the symmetric
configurations `a = p`, `b, d ≤ 1`. -/
def goes (a b p d : ℕ) : Prop :=
  (a ≤ d ∧ b ≤ d ∧ p ≤ d ∧ 1 ≤ a ∧ ¬(a = 1 ∧ b = d)) ∨ (b = 0 ∧ d = 0 ∧ a < p) ∨
    (a = p ∧ b ≤ 1 ∧ d ≤ 1)

/-- The counts `f`, read from a robot, show four isolated positions with the holes `a, b, p, d`. -/
def Four (n : ℕ) (f : ℕ → ℕ) (a b p d : ℕ) : Prop :=
  a + b + p + d + 4 = n ∧
    ∀ j < n, f j = if j = 0 ∨ j = a + 1 ∨ j = a + b + 2 ∨ j = a + b + p + 3 then 1 else 0

/-- The counts `f`, read from an isolated robot, show the other isolated robot after a hole of
length `h`, and then the tower after a hole of length `q`. -/
def Tail (n : ℕ) (f : ℕ → ℕ) (h q : ℕ) : Prop :=
  h + q + 3 ≤ n ∧
    ∀ j < n, f j = if j = 0 ∨ j = h + 1 then 1 else if j = h + q + 2 then 2 else 0

/-- **The rule**: does a robot that reads the counts `f` in one direction try to move in this
direction?  Without a tower by `goes`; with one tower, an isolated robot walks towards the other
isolated robot through the hole without the tower, as long as this hole is not empty. -/
def wants (n : ℕ) (f : ℕ → ℕ) : Prop :=
  (∃ a b p d, Four n f a b p d ∧ goes a b p d) ∨ ∃ h q, Tail n f h q ∧ 1 ≤ h

open Classical in
/-- The direction a robot tries, from its view: the rule in one direction, then in the other. -/
noncomputable def act (n : ℕ) (v : RingView n) : RingStep :=
  if wants n (fun j => v (j : ZMod n)) then .forward
  else if wants n (fun j => v (-(j : ZMod n))) then .backward
  else .stay

/-- **The program**: four robots; an activated robot computes its direction and moves there if its
random bit is `1` (*Try to move*). -/
noncomputable abbrev program : RandRingProgram where
  robots := 4
  compute n v b := if b 0 then act n v else .stay
  measurableSet_compute n v s :=
    measurable_firstBit (MeasurableSet.of_discrete
      (s := {x : Bool | (if x then act n v else .stay) = s}))

/-- The program reads one bit per activation. -/
theorem oneBit : OneBit program := by
  intro n v b b' h
  show (if b 0 then act n v else .stay) = (if b' 0 then act n v else .stay)
  rw [h]

/-! ## A reading determines the holes -/

/-- The four holes are determined by the counts. -/
theorem four_unique {n : ℕ} {f : ℕ → ℕ} {a b p d a' b' p' d' : ℕ} (h : Four n f a b p d)
    (h' : Four n f a' b' p' d') : a = a' ∧ b = b' ∧ p = p' ∧ d = d' := by
  obtain ⟨hn, h⟩ := h
  obtain ⟨hn', h'⟩ := h'
  have key : ∀ j < n, (j = 0 ∨ j = a + 1 ∨ j = a + b + 2 ∨ j = a + b + p + 3) ↔
      (j = 0 ∨ j = a' + 1 ∨ j = a' + b' + 2 ∨ j = a' + b' + p' + 3) := by
    intro j hj
    have e := (h j hj).symm.trans (h' j hj)
    split_ifs at e with h1 h2 h2 <;> simp_all
  have ha : a = a' := by
    have k1 := (key (a + 1) (by omega)).1 (by omega)
    have k2 := (key (a' + 1) (by omega)).2 (by omega)
    omega
  subst ha
  have hb : b = b' := by
    have k1 := (key (a + b + 2) (by omega)).1 (by omega)
    have k2 := (key (a + b' + 2) (by omega)).2 (by omega)
    omega
  subst hb
  have hp : p = p' := by
    have k1 := (key (a + b + p + 3) (by omega)).1 (by omega)
    omega
  omega

/-- A reading with four isolated positions shows no tower. -/
theorem four_not_tail {n : ℕ} {f : ℕ → ℕ} {a b p d h q : ℕ} (h4 : Four n f a b p d)
    (ht : Tail n f h q) : False := by
  have h1 := h4.2 (h + q + 2) (by have := ht.1; omega)
  have h2 := ht.2 (h + q + 2) (by have := ht.1; omega)
  rw [ite_eq_right (by omega), ite_eq_left rfl] at h2
  rw [h2] at h1
  split_ifs at h1 <;> omega

/-- The rule on a reading with four isolated positions. -/
theorem wants_four {n : ℕ} {f : ℕ → ℕ} {a b p d : ℕ} (h : Four n f a b p d) :
    wants n f ↔ goes a b p d := by
  constructor
  · rintro (⟨a', b', p', d', h', hg⟩ | ⟨h', q', ht, -⟩)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := four_unique h h'
      exact hg
    · exact (four_not_tail h ht).elim
  · exact fun hg => Or.inl ⟨a, b, p, d, h, hg⟩

/-- A robot that tries to move is alone on its node. -/
theorem wants_zero {n : ℕ} {f : ℕ → ℕ} (h : wants n f) : f 0 = 1 := by
  rcases h with ⟨a, b, p, d, h, -⟩ | ⟨h', q, h, -⟩
  · simpa using h.2 0 (by have := h.1; omega)
  · simpa using h.2 0 (by have := h.1; omega)

/-- Next to a tower, an isolated robot does not try to move towards the tower. -/
theorem not_wants_tower {n : ℕ} {f : ℕ → ℕ} {u v : ℕ} (huv : u < v) (hv : v < n)
    (hu : f u = 2) (h : ∀ j < n, f j = 1 → j = 0 ∨ j = v) : ¬ wants n f := by
  rintro (⟨a, b, p, d, h4, -⟩ | ⟨h', q, ht, -⟩)
  · have := h4.2 u (by omega)
    rw [hu] at this
    split_ifs at this
    omega
  · obtain ⟨hn, ht⟩ := ht
    have h1 := ht u (by omega)
    have h2 := h (h' + 1) (by omega) (by rw [ht _ (by omega), ite_eq_left (Or.inr rfl)])
    rw [hu] at h1
    split_ifs at h1 <;> omega

/-! ## Configurations -/

variable {n : ℕ}

/-- Robot `i` tries to move in direction `o` when it is activated. -/
def Wants (c : Placement n 4) (o : Bool) (i : Fin 4) : Prop :=
  wants n fun j => ringCount c (c i + ringSign n o * (j : ZMod n))

/-- Robot `i` tries to move when it is activated. -/
def Mover (c : Placement n 4) (i : Fin 4) : Prop := Wants c true i ∨ Wants c false i

/-- Read from the node `x`, the robots `s 0, s 1, s 2, s 3` stand on four different nodes, with the
holes `a, b, p, d` after them. -/
structure Desc (c : Placement n 4) (s : Equiv.Perm (Fin 4)) (x : ZMod n) (a b p d : ℕ) : Prop where
  h0 : c (s 0) = x
  h1 : c (s 1) = x + ((a + 1 : ℕ) : ZMod n)
  h2 : c (s 2) = x + ((a + b + 2 : ℕ) : ZMod n)
  h3 : c (s 3) = x + ((a + b + p + 3 : ℕ) : ZMod n)
  hn : a + b + p + d + 4 = n

/-- One tower: the isolated robot `s 0` on `x`, a hole of length `h`, the isolated robot `s 1`, a
hole of length `q`, and the tower of `s 2` and `s 3`. -/
structure Tow (c : Placement n 4) (s : Equiv.Perm (Fin 4)) (x : ZMod n) (h q : ℕ) : Prop where
  h0 : c (s 0) = x
  h1 : c (s 1) = x + ((h + 1 : ℕ) : ZMod n)
  h2 : c (s 2) = x + ((h + q + 2 : ℕ) : ZMod n)
  h3 : c (s 3) = x + ((h + q + 2 : ℕ) : ZMod n)
  hn : h + q + 3 ≤ n

/-- The same configuration, read from the next robot. -/
theorem Desc.rot {c : Placement n 4} {s : Equiv.Perm (Fin 4)} {x : ZMod n} {a b p d : ℕ}
    (D : Desc c s x a b p d) :
    Desc c ((Equiv.addRight 1).trans s) (x + ((a + 1 : ℕ) : ZMod n)) b p d a where
  h0 := D.h1
  h1 := by
    refine D.h2.trans ?_
    push_cast; ring
  h2 := by
    refine D.h3.trans ?_
    push_cast; ring
  h3 := by
    refine D.h0.trans ?_
    have h : ((a + b + p + d + 4 : ℕ) : ZMod n) = 0 := by rw [D.hn]; simp
    push_cast at h ⊢
    linear_combination -h
  hn := by have := D.hn; omega

/-- Two offsets give the same node, forward. -/
theorem off_fwd {x : ZMod n} {q m j : ℕ} (hq : q < n) (hm : m < n) (hj : j < n) :
    x + (q : ZMod n) = x + (m : ZMod n) + ringSign n true * (j : ZMod n) ↔
      q = m + j ∨ q + n = m + j := by
  have : x + (q : ZMod n) = x + (m : ZMod n) + ringSign n true * (j : ZMod n) ↔
      ((q : ℕ) : ZMod n) = ((m + j : ℕ) : ZMod n) := by
    simp only [ringSign, one_mul, add_assoc, add_right_inj, Nat.cast_add]
  rw [this, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hq]
  rcases lt_or_ge (m + j) n with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega

/-- Two offsets give the same node, backward. -/
theorem off_bwd {x : ZMod n} {q m j : ℕ} (hq : q < n) (hm : m < n) (hj : j < n) :
    x + (q : ZMod n) = x + (m : ZMod n) + ringSign n false * (j : ZMod n) ↔
      q + j = m ∨ q + j = m + n := by
  have : x + (q : ZMod n) = x + (m : ZMod n) + ringSign n false * (j : ZMod n) ↔
      ((m : ℕ) : ZMod n) = ((q + j : ℕ) : ZMod n) := by
    simp only [ringSign, Nat.cast_add]
    constructor <;> intro h
    · linear_combination -h
    · linear_combination -h
  rw [this, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hm]
  rcases lt_or_ge (q + j) n with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega

/-- The count of a node, robot by robot, in any order of the robots. -/
theorem count_perm (c : Placement n 4) (s : Equiv.Perm (Fin 4)) (y : ZMod n) :
    ringCount c y = (if c (s 0) = y then 1 else 0) + (if c (s 1) = y then 1 else 0) +
      (if c (s 2) = y then 1 else 0) + (if c (s 3) = y then 1 else 0) := by
  classical
  have h : ringCount c y = ∑ i, if c i = y then 1 else 0 := by
    simp only [ringCount, Finset.card_filter]
  rw [h, ← Equiv.sum_comp s, Fin.sum_univ_four]

/-- Robot `s 0` reads the holes forward. -/
theorem Desc.read_fwd {c : Placement n 4} {s : Equiv.Perm (Fin 4)} {x : ZMod n} {a b p d : ℕ}
    (D : Desc c s x a b p d) : Wants c true (s 0) ↔ goes a b p d := by
  refine wants_four ⟨D.hn, fun j hj => ?_⟩
  have hn := D.hn
  have e : c (s 0) = x + ((0 : ℕ) : ZMod n) := by simp [D.h0]
  beta_reduce
  rw [count_perm c s, D.h1, D.h2, D.h3, e]
  simp only [off_fwd (show 0 < n by omega) (show 0 < n by omega) hj,
    off_fwd (show a + 1 < n by omega) (show 0 < n by omega) hj,
    off_fwd (show a + b + 2 < n by omega) (show 0 < n by omega) hj,
    off_fwd (show a + b + p + 3 < n by omega) (show 0 < n by omega) hj]
  split_ifs <;> omega

/-- Robot `s 0` reads the holes backward. -/
theorem Desc.read_bwd {c : Placement n 4} {s : Equiv.Perm (Fin 4)} {x : ZMod n} {a b p d : ℕ}
    (D : Desc c s x a b p d) : Wants c false (s 0) ↔ goes d p b a := by
  have hn := D.hn
  refine wants_four ⟨by omega, fun j hj => ?_⟩
  have e : c (s 0) = x + ((0 : ℕ) : ZMod n) := by simp [D.h0]
  beta_reduce
  rw [count_perm c s, D.h1, D.h2, D.h3, e]
  simp only [off_bwd (show 0 < n by omega) (show 0 < n by omega) hj,
    off_bwd (show a + 1 < n by omega) (show 0 < n by omega) hj,
    off_bwd (show a + b + 2 < n by omega) (show 0 < n by omega) hj,
    off_bwd (show a + b + p + 3 < n by omega) (show 0 < n by omega) hj]
  split_ifs <;> omega

/-- The counts of a configuration with one tower, read from offset `m` in direction `o`. -/
theorem Tow.count {c : Placement n 4} {s : Equiv.Perm (Fin 4)} {x : ZMod n} {h q : ℕ}
    (D : Tow c s x h q) {m j : ℕ} (hm : m < n) (hj : j < n) :
    (ringCount c (x + (m : ZMod n) + ringSign n true * (j : ZMod n)) =
      (if 0 = m + j ∨ 0 + n = m + j then 1 else 0) +
      (if h + 1 = m + j ∨ h + 1 + n = m + j then 1 else 0) +
      (if h + q + 2 = m + j ∨ h + q + 2 + n = m + j then 1 else 0) +
      (if h + q + 2 = m + j ∨ h + q + 2 + n = m + j then 1 else 0)) ∧
    (ringCount c (x + (m : ZMod n) + ringSign n false * (j : ZMod n)) =
      (if 0 + j = m ∨ 0 + j = m + n then 1 else 0) +
      (if h + 1 + j = m ∨ h + 1 + j = m + n then 1 else 0) +
      (if h + q + 2 + j = m ∨ h + q + 2 + j = m + n then 1 else 0) +
      (if h + q + 2 + j = m ∨ h + q + 2 + j = m + n then 1 else 0)) := by
  have hn := D.hn
  have e : c (s 0) = x + ((0 : ℕ) : ZMod n) := by simp [D.h0]
  constructor
  · rw [count_perm c s, D.h1, D.h2, D.h3, e]
    simp only [off_fwd (show 0 < n by omega) hm hj, off_fwd (show h + 1 < n by omega) hm hj,
      off_fwd (show h + q + 2 < n by omega) hm hj]
  · rw [count_perm c s, D.h1, D.h2, D.h3, e]
    simp only [off_bwd (show 0 < n by omega) hm hj, off_bwd (show h + 1 < n by omega) hm hj,
      off_bwd (show h + q + 2 < n by omega) hm hj]

/-- Who tries to move in a configuration with one tower. -/
theorem Tow.read {c : Placement n 4} {s : Equiv.Perm (Fin 4)} {x : ZMod n} {h q : ℕ}
    (D : Tow c s x h q) :
    (Wants c true (s 0) ↔ 1 ≤ h) ∧ ¬ Wants c false (s 0) ∧
    (Wants c false (s 1) ↔ 1 ≤ h) ∧ ¬ Wants c true (s 1) ∧
    (∀ o, ¬ Wants c o (s 2)) ∧ ∀ o, ¬ Wants c o (s 3) := by
  have hn := D.hn
  have e : c (s 0) = x + ((0 : ℕ) : ZMod n) := by simp [D.h0]
  have tail_iff : ∀ {f : ℕ → ℕ} {q'}, Tail n f h q' → (wants n f ↔ 1 ≤ h) := by
    intro f q' ht
    constructor
    · rintro (⟨a, b, p, d, h4, -⟩ | ⟨h', q'', ht', hh⟩)
      · exact (four_not_tail h4 ht).elim
      · by_contra hc
        have h1 := ht.2 (h' + 1) (by have := ht'.1; omega)
        rw [ht'.2 (h' + 1) (by have := ht'.1; omega), ite_eq_left (Or.inr rfl),
          ite_eq_right (by omega)] at h1
        split_ifs at h1
        omega
    · exact fun hh => Or.inr ⟨h, q', ht, hh⟩
  have tower : ∀ o, ringCount c (x + ((h + q + 2 : ℕ) : ZMod n) +
      ringSign n o * ((0 : ℕ) : ZMod n)) ≠ 1 := by
    intro o
    cases o
    · rw [(D.count (m := h + q + 2) (j := 0) (by omega) (by omega)).2]
      split_ifs <;> omega
    · rw [(D.count (m := h + q + 2) (j := 0) (by omega) (by omega)).1]
      split_ifs <;> omega
  refine ⟨tail_iff (q' := q) ⟨hn, fun j hj => ?_⟩, ?_,
    tail_iff (q' := n - (h + q + 3)) ⟨by omega, fun j hj => ?_⟩, ?_, ?_, ?_⟩
  · beta_reduce
    rw [e, (D.count (by omega) hj).1]
    split_ifs <;> omega
  · refine not_wants_tower (u := n - (h + q + 2)) (v := n - (h + 1)) (by omega) (by omega) ?_ ?_
    · rw [e, (D.count (by omega) (by omega)).2]
      split_ifs <;> omega
    · intro j hj h1
      beta_reduce at h1
      rw [e, (D.count (by omega) hj).2] at h1
      split_ifs at h1 <;> omega
  · beta_reduce
    rw [D.h1, (D.count (by omega) hj).2]
    split_ifs <;> omega
  · refine not_wants_tower (u := q + 1) (v := n - (h + 1)) (by omega) (by omega) ?_ ?_
    · rw [D.h1, (D.count (by omega) (by omega)).1, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega)]
    · intro j hj h1
      beta_reduce at h1
      rw [D.h1, (D.count (by omega) hj).1] at h1
      split_ifs at h1 <;> omega
  · intro o hw
    have := wants_zero hw
    rw [D.h2] at this
    exact tower o this
  · intro o hw
    have := wants_zero hw
    rw [D.h3] at this
    exact tower o this

/-- On every towerless start the robots can be listed in the order of the ring. -/
theorem exists_desc [NeZero n] (c : Placement n 4) (hc : Function.Injective c) :
    ∃ s x a b p d, Desc c s x a b p d := by
  classical
  let f : Fin 4 → ℕ := fun i => (c i - c 0).val
  have hf : Function.Injective f := fun i j h => hc (sub_left_injective (ZMod.val_injective n h))
  have hs : StrictMono (f ∘ Tuple.sort f) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)
  set s := Tuple.sort f
  have h01 : f (s 0) < f (s 1) := hs (by decide)
  have h12 : f (s 1) < f (s 2) := hs (by decide)
  have h23 : f (s 2) < f (s 3) := hs (by decide)
  have h3 : f (s 3) < n := ZMod.val_lt _
  have hv : ∀ i, ((f i : ℕ) : ZMod n) = c i - c 0 := fun i => ZMod.natCast_zmod_val _
  have hstep : ∀ i m, f i = f (s 0) + m → c i = c (s 0) + (m : ZMod n) := by
    intro i m h
    have := congrArg (Nat.cast : ℕ → ZMod n) h
    rw [Nat.cast_add, hv, hv] at this
    linear_combination this
  exact ⟨s, c (s 0), f (s 1) - f (s 0) - 1, f (s 2) - f (s 1) - 1, f (s 3) - f (s 2) - 1,
    n - 1 - (f (s 3) - f (s 0)), rfl, hstep _ _ (by omega), hstep _ _ (by omega),
    hstep _ _ (by omega), by omega⟩

/-! ## The potential -/

/-- No robot tries to move by the first line of `goes`. -/
def Stuck (a b p d : ℕ) : Prop :=
  (b = 0 ∧ d = 0) ∨ (a = 0 ∧ p = 0) ∨ (a = p ∧ b ≤ 1 ∧ d ≤ 1) ∨ (b = d ∧ a ≤ 1 ∧ p ≤ 1)

instance (a b p d : ℕ) : Decidable (Stuck a b p d) := by unfold Stuck; infer_instance

/-- The rank of a configuration without a tower: it falls when the longest hole grows, or when a
symmetric configuration is left. -/
def val (n a b p d : ℕ) : ℕ :=
  n + 2 * (n - 4 - max (max a b) (max p d)) + if Stuck a b p d then 1 else 0

/-- The rank does not depend on the first robot. -/
theorem val_rot (n a b p d : ℕ) : val n b p d a = val n a b p d := by
  have : Stuck b p d a ↔ Stuck a b p d := by unfold Stuck; omega
  simp only [val, this]
  congr 3
  omega

/-- The rank does not depend on the direction. -/
theorem val_refl (n a b p d : ℕ) : val n d p b a = val n a b p d := by
  have : Stuck d p b a ↔ Stuck a b p d := by unfold Stuck; omega
  simp only [val, this]
  congr 3
  omega

/-- A move of one robot into a non-empty hole lowers the rank. -/
theorem val_drop {a b p d : ℕ} (hn : a + b + p + d + 4 = n) (h9 : 9 ≤ n) (hg : goes a b p d)
    (ha : 1 ≤ a) : val n (a - 1) b p (d + 1) < val n a b p d := by
  unfold val
  by_cases h1 : Stuck a b p d
  · rw [ite_eq_left h1]
    by_cases h2 : Stuck (a - 1) b p (d + 1)
    · rw [ite_eq_left h2]
      unfold goes at hg; unfold Stuck at h1 h2
      omega
    · rw [ite_eq_right h2]
      unfold goes at hg; unfold Stuck at h1
      omega
  · rw [ite_eq_right h1]
    have hd : a ≤ d ∧ b ≤ d ∧ p ≤ d := by unfold goes at hg; unfold Stuck at h1; omega
    split_ifs <;> omega

/-- The configuration `c` has rank `r`. -/
def Rk (c : Placement n 4) (r : ℕ) : Prop :=
  (∃ s x a b p d, Desc c s x a b p d ∧ r = val n a b p d) ∨
  (∃ s x h q, Tow c s x h q ∧ r = h) ∨
  ((∀ i, ringCount c (c i) ≠ 1) ∧ r = 0)

/-- Ranks are at most `3 n`. -/
theorem Rk.le {c : Placement n 4} {r : ℕ} (h : Rk c r) : r ≤ 3 * n := by
  rcases h with ⟨s, x, a, b, p, d, D, rfl⟩ | ⟨s, x, h, q, D, rfl⟩ | ⟨-, rfl⟩
  · have := D.hn
    unfold val
    split_ifs <;> omega
  · have := D.hn; omega
  · omega

/-! ## One round -/

/-- The displacements `e` of the robots `s 0, …, s 3` follow the rule. -/
def Legal (a b p d : ℕ) (e0 e1 e2 e3 : ℤ) : Prop :=
  (e0 = 0 ∨ (e0 = 1 ∧ goes a b p d) ∨ (e0 = -1 ∧ goes d p b a)) ∧
  (e1 = 0 ∨ (e1 = 1 ∧ goes b p d a) ∨ (e1 = -1 ∧ goes a d p b)) ∧
  (e2 = 0 ∨ (e2 = 1 ∧ goes p d a b) ∨ (e2 = -1 ∧ goes b a d p)) ∧
  (e3 = 0 ∨ (e3 = 1 ∧ goes d a b p) ∨ (e3 = -1 ∧ goes p b a d))

/-- Two robots meet, or change places, only in the middle of a 4-segment or in the hole of length
one between two 2-segments. -/
theorem meet {a b p d : ℕ} {e0 e1 e2 e3 : ℤ} (hn : a + b + p + d + 4 = n) (h9 : 9 ≤ n)
    (hl : Legal a b p d e0 e1 e2 e3) (h : (a : ℤ) + e1 - e0 < 0) :
    b = 0 ∧ d = 0 ∧ e2 = 0 ∧ e3 = 0 ∧ ((a = 0 ∧ e0 = 1 ∧ e1 = 0) ∨ (a = 0 ∧ e0 = 0 ∧ e1 = -1) ∨
      (a = 0 ∧ e0 = 1 ∧ e1 = -1) ∨ (a = 1 ∧ e0 = 1 ∧ e1 = -1)) := by
  obtain ⟨l0, l1, l2, l3⟩ := hl
  have hbd : b = 0 ∧ d = 0 ∧ ((a = 0 ∧ e0 = 1 ∧ e1 = 0) ∨ (a = 0 ∧ e0 = 0 ∧ e1 = -1) ∨
      (a = 0 ∧ e0 = 1 ∧ e1 = -1) ∨ (a = 1 ∧ e0 = 1 ∧ e1 = -1)) := by
    clear l2 l3
    unfold goes at l0 l1
    omega
  obtain ⟨rfl, rfl, h'⟩ := hbd
  have ha : a ≤ 1 := by omega
  clear l0 l1 h
  unfold goes at l2 l3
  refine ⟨rfl, rfl, ?_, ?_, h'⟩ <;> omega

/-- What a round from a configuration without a tower gives. -/
def Out (c c' : Placement n 4) (a b p d : ℕ) (e0 e1 e2 e3 : ℤ) : Prop :=
  (∃ s x, ∃ a' b' p' d' : ℕ, Desc c' s x a' b' p' d' ∧ (a' : ℤ) = a + e1 - e0 ∧
    (b' : ℤ) = b + e2 - e1 ∧ (p' : ℤ) = p + e3 - e2 ∧ (d' : ℤ) = d + e0 - e3) ∨
  (∃ s x a' b' p' d', Desc c' s x a' b' p' d') ∧ 2 ≤ |e0| + |e1| + |e2| + |e3| ∨
  ∃ s x h q, Tow c' s x h q ∧ ∀ j < n, j = 0 ∨ h < j →
    ∃ i, c i = x + (j : ZMod n) ∨ c' i = x + (j : ZMod n)

/-- Two robots meet in the hole `a`. -/
theorem step_meet {c c' : Placement n 4} {s : Equiv.Perm (Fin 4)} {x : ZMod n} {a b p d : ℕ}
    {e0 e1 e2 e3 : ℤ} (D : Desc c s x a b p d) (h9 : 9 ≤ n) (hl : Legal a b p d e0 e1 e2 e3)
    (m0 : c' (s 0) = c (s 0) + (e0 : ZMod n)) (m1 : c' (s 1) = c (s 1) + (e1 : ZMod n))
    (m2 : c' (s 2) = c (s 2) + (e2 : ZMod n)) (m3 : c' (s 3) = c (s 3) + (e3 : ZMod n))
    (h : (a : ℤ) + e1 - e0 < 0) :
    ((∃ s x a' b' p' d', Desc c' s x a' b' p' d') ∧ 2 ≤ |e0| + |e1| + |e2| + |e3|) ∨
    ∃ s x h q, Tow c' s x h q ∧ ∀ j < n, j = 0 ∨ h < j →
      ∃ i, c i = x + (j : ZMod n) ∨ c' i = x + (j : ZMod n) := by
  obtain ⟨d0, d1, d2, d3, hn⟩ := D
  obtain ⟨rfl, rfl, rfl, rfl, h'⟩ := meet hn h9 hl h
  have hz : ((a + 0 + p + 0 + 4 : ℕ) : ZMod n) = 0 := by rw [hn]; simp
  rw [d0] at m0; rw [d1] at m1; rw [d2] at m2; rw [d3] at m3
  push_cast at hz m0 m1 m2 m3 d1 d2 d3
  rcases h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- the first robot steps onto the second
    right
    refine ⟨(Equiv.addRight 2).trans s, x + 2, p, 1, ⟨?_, ?_, ?_, ?_, by omega⟩, ?_⟩
    · refine m2.trans ?_; push_cast; ring
    · refine m3.trans ?_; push_cast; ring
    · refine m0.trans ?_; push_cast at hz ⊢; linear_combination -hz
    · refine m1.trans ?_; push_cast at hz ⊢; linear_combination -hz
    · intro j hj hjp
      have : j = 0 ∨ j = p + 1 ∨ j = p + 2 ∨ j = p + 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact ⟨s 2, Or.inl (d2.trans (by push_cast; ring))⟩
      · exact ⟨s 3, Or.inl (d3.trans (by push_cast; ring))⟩
      · exact ⟨s 0, Or.inl (d0.trans (by push_cast at hz ⊢; linear_combination -hz))⟩
      · exact ⟨s 1, Or.inl (d1.trans (by push_cast at hz ⊢; linear_combination -hz))⟩
  · -- the second robot steps onto the first
    right
    refine ⟨(Equiv.addRight 2).trans s, x + 2, p, 0, ⟨?_, ?_, ?_, ?_, by omega⟩, ?_⟩
    · refine m2.trans ?_; push_cast; ring
    · refine m3.trans ?_; push_cast; ring
    · refine m0.trans ?_; push_cast at hz ⊢; linear_combination -hz
    · refine m1.trans ?_; push_cast at hz ⊢; linear_combination -hz
    · intro j hj hjp
      have : j = 0 ∨ j = p + 1 ∨ j = p + 2 ∨ j = p + 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact ⟨s 2, Or.inl (d2.trans (by push_cast; ring))⟩
      · exact ⟨s 3, Or.inl (d3.trans (by push_cast; ring))⟩
      · exact ⟨s 0, Or.inl (d0.trans (by push_cast at hz ⊢; linear_combination -hz))⟩
      · exact ⟨s 1, Or.inl (d1.trans (by push_cast at hz ⊢; linear_combination -hz))⟩
  · -- they change places
    left
    refine ⟨⟨(Equiv.swap 0 1).trans s, x, 0, 0, p, 0, ?_, ?_, ?_, ?_, by omega⟩, by norm_num⟩
    · refine m1.trans ?_; push_cast; ring
    · refine m0.trans ?_; push_cast; ring
    · refine m2.trans ?_; push_cast; ring
    · refine m3.trans ?_; push_cast; ring
  · -- they meet in the hole of length one
    right
    refine ⟨(Equiv.addRight 2).trans s, x + 3, p, 1, ⟨?_, ?_, ?_, ?_, by omega⟩, ?_⟩
    · refine m2.trans ?_; push_cast; ring
    · refine m3.trans ?_; push_cast; ring
    · refine m0.trans ?_; push_cast at hz ⊢; linear_combination -hz
    · refine m1.trans ?_; push_cast at hz ⊢; linear_combination -hz
    · intro j hj hjp
      have : j = 0 ∨ j = p + 1 ∨ j = p + 2 ∨ j = p + 3 ∨ j = p + 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact ⟨s 2, Or.inl (d2.trans (by push_cast; ring))⟩
      · exact ⟨s 3, Or.inl (d3.trans (by push_cast; ring))⟩
      · exact ⟨s 0, Or.inl (d0.trans (by push_cast at hz ⊢; linear_combination -hz))⟩
      · exact ⟨s 0, Or.inr (m0.trans (by push_cast at hz ⊢; linear_combination -hz))⟩
      · exact ⟨s 1, Or.inl (d1.trans (by push_cast at hz ⊢; linear_combination -hz))⟩

/-- **One round without a tower.** -/
theorem step_desc {c c' : Placement n 4} {s : Equiv.Perm (Fin 4)} {x : ZMod n} {a b p d : ℕ}
    {e0 e1 e2 e3 : ℤ} (D : Desc c s x a b p d) (h9 : 9 ≤ n) (hl : Legal a b p d e0 e1 e2 e3)
    (m0 : c' (s 0) = c (s 0) + (e0 : ZMod n)) (m1 : c' (s 1) = c (s 1) + (e1 : ZMod n))
    (m2 : c' (s 2) = c (s 2) + (e2 : ZMod n)) (m3 : c' (s 3) = c (s 3) + (e3 : ZMod n)) :
    Out c c' a b p d e0 e1 e2 e3 := by
  obtain ⟨l0, l1, l2, l3⟩ := id hl
  by_cases ha : (a : ℤ) + e1 - e0 < 0
  · exact Or.inr (step_meet D h9 hl m0 m1 m2 m3 ha)
  by_cases hb : (b : ℤ) + e2 - e1 < 0
  · refine Or.inr ((step_meet D.rot h9 ⟨l1, l2, l3, l0⟩ m1 m2 m3 m0 hb).imp_left ?_)
    exact fun h => ⟨h.1, by have := h.2; omega⟩
  by_cases hp : (p : ℤ) + e3 - e2 < 0
  · refine Or.inr ((step_meet D.rot.rot h9 ⟨l2, l3, l0, l1⟩ m2 m3 m0 m1 hp).imp_left ?_)
    exact fun h => ⟨h.1, by have := h.2; omega⟩
  by_cases hd : (d : ℤ) + e0 - e3 < 0
  · refine Or.inr ((step_meet D.rot.rot.rot h9 ⟨l3, l0, l1, l2⟩ m3 m0 m1 m2 hd).imp_left ?_)
    exact fun h => ⟨h.1, by have := h.2; omega⟩
  obtain ⟨a', ha'⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp ha)
  obtain ⟨b', hb'⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hb)
  obtain ⟨p', hp'⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hp)
  obtain ⟨d', hd'⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hd)
  have za := congrArg (Int.cast : ℤ → ZMod n) ha'
  have zb := congrArg (Int.cast : ℤ → ZMod n) hb'
  have zp := congrArg (Int.cast : ℤ → ZMod n) hp'
  push_cast at za zb zp
  have hn := D.hn
  refine Or.inl ⟨s, x + (e0 : ZMod n), a', b', p', d', ⟨?_, ?_, ?_, ?_, by omega⟩,
    ha'.symm, hb'.symm, hp'.symm, hd'.symm⟩
  · rw [m0, D.h0]
  · rw [m1, D.h1]; push_cast; linear_combination za
  · rw [m2, D.h2]; push_cast; linear_combination za + zb
  · rw [m3, D.h3]; push_cast; linear_combination za + zb + zp

/-- A round from `c` to `c'` with the displacements `e` follows the rule. -/
def Moves (c c' : Placement n 4) (e : Fin 4 → ℤ) : Prop :=
  ∀ i, c' i = c i + (e i : ZMod n) ∧
    (e i = 0 ∨ (e i = 1 ∧ Wants c true i) ∨ (e i = -1 ∧ Wants c false i))

/-- The displacements of a round without a tower are legal. -/
theorem Desc.legal {c c' : Placement n 4} {s : Equiv.Perm (Fin 4)} {x : ZMod n} {a b p d : ℕ}
    {e : Fin 4 → ℤ} (D : Desc c s x a b p d) (he : Moves c c' e) :
    Legal a b p d (e (s 0)) (e (s 1)) (e (s 2)) (e (s 3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (he (s 0)).2
    rwa [D.read_fwd, D.read_bwd] at this
  · have := (he (s 1)).2
    rwa [show Wants c true (s 1) ↔ _ from D.rot.read_fwd,
      show Wants c false (s 1) ↔ _ from D.rot.read_bwd] at this
  · have := (he (s 2)).2
    rwa [show Wants c true (s 2) ↔ _ from D.rot.rot.read_fwd,
      show Wants c false (s 2) ↔ _ from D.rot.rot.read_bwd] at this
  · have := (he (s 3)).2
    rwa [show Wants c true (s 3) ↔ _ from D.rot.rot.rot.read_fwd,
      show Wants c false (s 3) ↔ _ from D.rot.rot.rot.read_bwd] at this

/-- **One round with a tower**: the isolated robots enter the hole between them, or meet in it. -/
theorem step_tow {c c' : Placement n 4} {s : Equiv.Perm (Fin 4)} {x : ZMod n} {h q : ℕ}
    {e : Fin 4 → ℤ} (D : Tow c s x h q) (he : Moves c c' e) :
    (e (s 2) = 0 ∧ e (s 3) = 0) ∧
    ((∃ h' q' : ℕ, Tow c' s (x + (e (s 0) : ZMod n)) h' q' ∧ (h' : ℤ) = h + e (s 1) - e (s 0) ∧
      (e (s 0) = 0 ∨ e (s 0) = 1) ∧ (e (s 1) = 0 ∨ e (s 1) = -1)) ∨
    (h = 1 ∧ e (s 0) = 1 ∧ e (s 1) = -1 ∧ ∀ i, ringCount c' (c' i) ≠ 1)) := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := D.read
  obtain ⟨m0, l0⟩ := he (s 0)
  obtain ⟨m1, l1⟩ := he (s 1)
  obtain ⟨m2, l2⟩ := he (s 2)
  obtain ⟨m3, l3⟩ := he (s 3)
  have hn := D.hn
  have l2 : e (s 2) = 0 := by simpa [r5] using l2
  have l3 : e (s 3) = 0 := by simpa [r6] using l3
  have l0 : e (s 0) = 0 ∨ (e (s 0) = 1 ∧ 1 ≤ h) := by simpa [r1, r2] using l0
  have l1 : e (s 1) = 0 ∨ (e (s 1) = -1 ∧ 1 ≤ h) := by simpa [r3, r4] using l1
  refine ⟨⟨l2, l3⟩, ?_⟩
  rw [D.h0] at m0; rw [D.h1] at m1; rw [D.h2, l2] at m2; rw [D.h3, l3] at m3
  by_cases hh : (h : ℤ) + e (s 1) - e (s 0) < 0
  · right
    have h1 : h = 1 := by omega
    have h2 : e (s 0) = 1 := by omega
    have h3 : e (s 1) = -1 := by omega
    refine ⟨h1, h2, h3, ?_⟩
    have e1 : c' (s 0) = c' (s 1) := by rw [m0, m1, h1, h2, h3]; push_cast; ring
    have e2 : c' (s 2) = c' (s 3) := by rw [m2, m3]
    intro i
    obtain ⟨k, rfl⟩ := s.surjective i
    rw [count_perm c' s, e1, e2]
    split_ifs <;> omega
  · left
    obtain ⟨h', hh'⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hh)
    have zh := congrArg (Int.cast : ℤ → ZMod n) hh'
    push_cast at zh
    obtain ⟨q', hq'⟩ : ∃ q' : ℕ, (q' : ℤ) = q - e (s 1) :=
      ⟨(q - e (s 1)).toNat, by omega⟩
    have zq := congrArg (Int.cast : ℤ → ZMod n) hq'
    push_cast at zq
    refine ⟨h', q', ⟨m0, ?_, ?_, ?_, by omega⟩, hh'.symm, by omega, by omega⟩
    · rw [m1]; push_cast; linear_combination zh
    · rw [m2]; push_cast; linear_combination zh - zq
    · rw [m3]; push_cast; linear_combination zh - zq

/-- With two towers nobody moves. -/
theorem not_wants_of_count {c : Placement n 4} (h : ∀ i, ringCount c (c i) ≠ 1) (o : Bool)
    (i : Fin 4) : ¬ Wants c o i := by
  intro hw
  have := wants_zero hw
  exact h i (by simpa using this)

/-! ## The invariant -/

/-- The invariant, for the set `S` of the visited nodes: no tower; or one tower, and only the hole
between the isolated robots may be unvisited; or two towers, and every node is visited. -/
def Good (S : Set (ZMod n)) (c : Placement n 4) : Prop :=
  (∃ s x a b p d, Desc c s x a b p d) ∨
  (∃ s x h q, Tow c s x h q ∧ ∀ j < n, j = 0 ∨ h < j → x + (j : ZMod n) ∈ S) ∨
  ((∀ i, ringCount c (c i) ≠ 1) ∧ ∀ y, y ∈ S)

/-- A configuration of the invariant has a rank. -/
theorem Good.rk {S : Set (ZMod n)} {c : Placement n 4} (h : Good S c) : ∃ r, Rk c r := by
  rcases h with ⟨s, x, a, b, p, d, D⟩ | ⟨s, x, h, q, D, -⟩ | ⟨h, -⟩
  · exact ⟨_, Or.inl ⟨s, x, a, b, p, d, D, rfl⟩⟩
  · exact ⟨_, Or.inr (Or.inl ⟨s, x, h, q, D, rfl⟩)⟩
  · exact ⟨0, Or.inr (Or.inr ⟨h, rfl⟩)⟩

/-- **The invariant is kept** by every round, whichever robots move. -/
theorem Good.step [NeZero n] (h9 : 9 ≤ n) {S S' : Set (ZMod n)} {c c' : Placement n 4}
    {e : Fin 4 → ℤ} (h : Good S c) (he : Moves c c' e) (hS : S ⊆ S') (hc : ∀ i, c i ∈ S)
    (hc' : ∀ i, c' i ∈ S') : Good S' c' := by
  rcases h with ⟨s, x, a, b, p, d, D⟩ | ⟨s, x, h, q, D, hv⟩ | ⟨h, hv⟩
  · rcases step_desc D h9 (D.legal he) (he _).1 (he _).1 (he _).1 (he _).1 with
      ⟨s', x', a', b', p', d', D', -⟩ | ⟨⟨s', x', a', b', p', d', D'⟩, -⟩ | ⟨s', x', h', q', D', hv⟩
    · exact Or.inl ⟨s', x', a', b', p', d', D'⟩
    · exact Or.inl ⟨s', x', a', b', p', d', D'⟩
    · refine Or.inr (Or.inl ⟨s', x', h', q', D', fun j hj hh => ?_⟩)
      obtain ⟨i, hi | hi⟩ := hv j hj hh
      · exact hi ▸ hS (hc i)
      · exact hi ▸ hc' i
  · have hn := D.hn
    -- every node is `x + j`
    have hall : ∀ (z y : ZMod n), ∃ j < n, y = z + ((j : ℕ) : ZMod n) := fun z y =>
      ⟨(y - z).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; ring⟩
    obtain ⟨-, ⟨h', q', D', hh, h0, h1⟩ | ⟨rfl, h0, h1, hcnt⟩⟩ := step_tow D he
    · refine Or.inr (Or.inl ⟨s, _, h', q', D', fun j hj hj' => ?_⟩)
      by_cases hj0 : j = 0
      · subst hj0
        have := hc' (s 0)
        rw [D'.h0] at this
        simpa using this
      by_cases hj1 : j = h' + 1
      · subst hj1
        have := hc' (s 1)
        rwa [D'.h1] at this
      · -- the node is `x + (e + j)`
        rcases h0 with h0 | h0
        · rw [h0]
          have := hS (hv j hj (Or.inr (by omega)))
          simpa using this
        · rw [h0]
          by_cases hjn : j + 1 < n
          · have := hS (hv (j + 1) hjn (Or.inr (by omega)))
            have e' : x + ((1 : ℤ) : ZMod n) + (j : ZMod n) = x + ((j + 1 : ℕ) : ZMod n) := by
              push_cast; ring
            rwa [e']
          · have := hS (hv 0 (by omega) (Or.inl rfl))
            have e' : x + ((1 : ℤ) : ZMod n) + (j : ZMod n) = x + ((0 : ℕ) : ZMod n) := by
              have hz : ((j + 1 : ℕ) : ZMod n) = 0 := by
                rw [show j + 1 = n by omega]; simp
              push_cast at hz ⊢
              linear_combination hz
            rwa [e']
    · refine Or.inr (Or.inr ⟨hcnt, fun y => ?_⟩)
      obtain ⟨j, hj, rfl⟩ := hall x y
      by_cases hj1 : j = 1
      · subst hj1
        have := hc' (s 0)
        rw [(he (s 0)).1, D.h0, h0] at this
        simpa using this
      · exact hS (hv j hj (by omega))
  · have hz : ∀ i, e i = 0 := fun i => by
      simpa [not_wants_of_count h] using (he i).2
    have : c' = c := funext fun i => by rw [(he i).1, hz i]; simp
    rw [this]
    exact Or.inr (Or.inr ⟨h, fun y => hS (hv y)⟩)

/-- Without a tower, some robot tries to move. -/
theorem live {a b p d : ℕ} (hn : a + b + p + d + 4 = n) (h0 : ¬ goes a b p d)
    (h0' : ¬ goes d p b a) (h1 : ¬ goes b p d a) (h1' : ¬ goes a d p b) (h2 : ¬ goes p d a b)
    (h2' : ¬ goes b a d p) (h3 : ¬ goes d a b p) (h3' : ¬ goes p b a d) : False := by
  have key : ∀ a b p d : ℕ, a + b + p + d + 4 = n → a ≤ d → b ≤ d → p ≤ d → ¬ goes a b p d →
      ¬ goes p b a d → ¬ goes b p d a → False := by
    intro a b p d hn ha hb hp g1 g2 g4
    have h1 : a = 0 ∨ (a = 1 ∧ b = d) := by
      by_contra h
      exact g1 (Or.inl ⟨ha, hb, hp, by omega, by omega⟩)
    have h2 : p = 0 ∨ (p = 1 ∧ b = d) := by
      by_contra h
      exact g2 (Or.inl ⟨hp, hb, ha, by omega, by omega⟩)
    rcases hb.lt_or_eq with h | h
    · exact g4 (Or.inr (Or.inl ⟨by omega, by omega, h⟩))
    · exact g4 (Or.inr (Or.inr ⟨h, by omega, by omega⟩))
  rcases le_total (max a b) (max p d) with h | h
  · rcases le_total p d with h' | h'
    · exact key a b p d hn (by omega) (by omega) (by omega) h0 h3' h1
    · exact key d a b p (by omega) (by omega) (by omega) (by omega) h3 h2' h0
  · rcases le_total a b with h' | h'
    · exact key p d a b (by omega) (by omega) (by omega) (by omega) h2 h1' h3
    · exact key b p d a (by omega) (by omega) (by omega) (by omega) h1 h0' h2

/-- **When no robot tries to move, every node is visited.** -/
theorem Good.done [NeZero n] {S : Set (ZMod n)} {c : Placement n 4} (h : Good S c)
    (hm : ∀ i, ¬ Mover c i) (y : ZMod n) : y ∈ S := by
  rcases h with ⟨s, x, a, b, p, d, D⟩ | ⟨s, x, h, q, D, hv⟩ | ⟨-, hv⟩
  · exact (live D.hn (fun g => hm _ (Or.inl (D.read_fwd.2 g)))
      (fun g => hm _ (Or.inr (D.read_bwd.2 g))) (fun g => hm _ (Or.inl (D.rot.read_fwd.2 g)))
      (fun g => hm _ (Or.inr (D.rot.read_bwd.2 g)))
      (fun g => hm _ (Or.inl (D.rot.rot.read_fwd.2 g)))
      (fun g => hm _ (Or.inr (D.rot.rot.read_bwd.2 g)))
      (fun g => hm _ (Or.inl (D.rot.rot.rot.read_fwd.2 g)))
      (fun g => hm _ (Or.inr (D.rot.rot.rot.read_bwd.2 g)))).elim
  · have h0 : h = 0 := by
      by_contra hh
      exact hm _ (Or.inl (D.read.1.2 (by omega)))
    have := hv (y - x).val (ZMod.val_lt _) (by omega)
    rw [ZMod.natCast_zmod_val] at this
    simpa using this
  · exact hv y

/-- The rank falls when the first robot of the list moves alone. -/
theorem drop_first (h9 : 9 ≤ n) {c c' : Placement n 4} {s : Equiv.Perm (Fin 4)} {x : ZMod n}
    {a b p d : ℕ} {e : Fin 4 → ℤ} (D : Desc c s x a b p d) (he : Moves c c' e)
    (h0 : e (s 0) ≠ 0) (h1 : e (s 1) = 0) (h2 : e (s 2) = 0) (h3 : e (s 3) = 0) :
    ∃ r < val n a b p d, Rk c' r := by
  have hn := D.hn
  have hl := D.legal he
  have hout := step_desc D h9 hl (he _).1 (he _).1 (he _).1 (he _).1
  rw [h1, h2, h3] at hout
  have hl0 := hl.1
  rcases hout with ⟨s', x', a', b', p', d', D', ha, hb, hp, hd⟩ | ⟨-, h⟩ | ⟨s', x', h', q', D', -⟩
  · refine ⟨_, ?_, Or.inl ⟨s', x', a', b', p', d', D', rfl⟩⟩
    obtain rfl : b' = b := by omega
    obtain rfl : p' = p := by omega
    rcases hl0 with h | ⟨h, hg⟩ | ⟨h, hg⟩
    · exact absurd h h0
    · have := val_drop hn h9 hg (by omega)
      rwa [show a - 1 = a' by omega, show d + 1 = d' by omega] at this
    · have := val_drop (n := n) (by omega) h9 hg (by omega)
      rwa [show d - 1 = d' by omega, show a + 1 = a' by omega, val_refl n a', val_refl n a] at this
  · exfalso
    have : |e (s 0)| ≤ 1 := by rcases hl0 with h | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
    simp only [abs_zero] at h
    omega
  · refine ⟨h', ?_, Or.inr (Or.inl ⟨s', x', h', q', D', rfl⟩)⟩
    have := D'.hn
    unfold val
    omega

/-- **The move of a single robot lowers the rank.** -/
theorem Rk.drop (h9 : 9 ≤ n) {c c' : Placement n 4} {r : ℕ} {e : Fin 4 → ℤ} (h : Rk c r)
    (he : Moves c c' e) {i : Fin 4} (hi : e i ≠ 0) (hj : ∀ j, j ≠ i → e j = 0) :
    ∃ r' < r, Rk c' r' := by
  rcases h with ⟨s, x, a, b, p, d, D, rfl⟩ | ⟨s, x, h, q, D, rfl⟩ | ⟨h, rfl⟩
  · obtain ⟨k, rfl⟩ := s.surjective i
    have hs : ∀ m, m ≠ k → e (s m) = 0 := fun m hm => hj _ (fun h => hm (s.injective h))
    fin_cases k
    · exact drop_first h9 D he hi (hs 1 (by decide)) (hs 2 (by decide)) (hs 3 (by decide))
    · have := drop_first h9 D.rot he hi (hs 2 (by decide)) (hs 3 (by decide)) (hs 0 (by decide))
      rwa [val_rot] at this
    · have := drop_first h9 D.rot.rot he hi (hs 3 (by decide)) (hs 0 (by decide))
        (hs 1 (by decide))
      rwa [val_rot, val_rot] at this
    · have := drop_first h9 D.rot.rot.rot he hi (hs 0 (by decide)) (hs 1 (by decide))
        (hs 2 (by decide))
      rwa [val_rot, val_rot, val_rot] at this
  · obtain ⟨⟨h2, h3⟩, ⟨h', q', D', hh, h0, h1⟩ | ⟨-, h0, h1, -⟩⟩ := step_tow D he
    · refine ⟨h', ?_, Or.inr (Or.inl ⟨s, _, h', q', D', rfl⟩)⟩
      have : e (s 0) ≠ 0 ∨ e (s 1) ≠ 0 := by
        obtain ⟨k, rfl⟩ := s.surjective i
        fin_cases k
        · exact Or.inl hi
        · exact Or.inr hi
        · exact absurd h2 hi
        · exact absurd h3 hi
      omega
    · exfalso
      by_cases h : s 0 = i
      · have := hj (s 1) (by rw [← h]; exact fun h => absurd (s.injective h) (by decide))
        omega
      · have := hj (s 0) h
        omega
  · exact absurd (by simpa [not_wants_of_count h] using (he i).2) hi

/-! ## The runs of the program -/

/-- The rank of a configuration: the least one. -/
noncomputable def rank (c : Placement n 4) : ℕ := sInf {r | Rk c r}

/-- An activated robot in a round. -/
theorem round_mem (c : Placement n 4) (A : Set (Fin 4)) (o g : Fin 4 → Bool) {i : Fin 4}
    (h : i ∈ A) : RingRandomized.round program n A o (fun i _ => g i) c i =
      moveBy n (o i) (c i) (if g i then act n (view c (o i) i) else .stay) := by
  unfold RingRandomized.round
  exact ite_eq_left h

/-- A robot that is not activated stays. -/
theorem round_not_mem (c : Placement n 4) (A : Set (Fin 4)) (o g : Fin 4 → Bool) {i : Fin 4}
    (h : i ∉ A) : RingRandomized.round program n A o (fun i _ => g i) c i = c i := by
  unfold RingRandomized.round
  exact ite_eq_right h

/-- The move of a robot whose coin allows it. -/
theorem move_act (c : Placement n 4) (o : Bool) (i : Fin 4) :
    ∃ e : ℤ, moveBy n o (c i) (act n (view c o i)) = c i + (e : ZMod n) ∧
      (e = 0 ∨ (e = 1 ∧ Wants c true i) ∨ (e = -1 ∧ Wants c false i)) ∧
      (Mover c i → e ≠ 0) := by
  classical
  have hf : wants n (fun j => view c o i (j : ZMod n)) ↔ Wants c o i := Iff.rfl
  have hb : wants n (fun j => view c o i (-(j : ZMod n))) ↔ Wants c (!o) i := by
    unfold Wants
    have : (fun j : ℕ => view c o i (-(j : ZMod n))) =
        fun j : ℕ => ringCount c (c i + ringSign n (!o) * (j : ZMod n)) := by
      funext j
      cases o <;> simp [view, ringSign]
    rw [this]
  unfold act Mover
  rw [hf, hb]
  by_cases h1 : Wants c o i
  · rw [ite_eq_left h1]
    cases o
    · exact ⟨-1, by simp [moveBy, ringSign], Or.inr (Or.inr ⟨rfl, h1⟩), fun _ => by decide⟩
    · exact ⟨1, by simp [moveBy, ringSign], Or.inr (Or.inl ⟨rfl, h1⟩), fun _ => by decide⟩
  · rw [ite_eq_right h1]
    by_cases h2 : Wants c (!o) i
    · rw [ite_eq_left h2]
      cases o
      · exact ⟨1, by simp [moveBy, ringSign], Or.inr (Or.inl ⟨rfl, h2⟩), fun _ => by decide⟩
      · exact ⟨-1, by simp [moveBy, ringSign, sub_eq_add_neg], Or.inr (Or.inr ⟨rfl, h2⟩),
          fun _ => by decide⟩
    · rw [ite_eq_right h2]
      refine ⟨0, by simp [moveBy], Or.inl rfl, fun h => ?_⟩
      cases o
      · exact (h.elim h2 h1).elim
      · exact (h.elim h1 h2).elim

/-- One round of the program, for the first bits `g`. -/
theorem round_moves (c : Placement n 4) (A : Set (Fin 4)) (o g : Fin 4 → Bool) :
    ∃ e : Fin 4 → ℤ, Moves c (RingRandomized.round program n A o (fun i _ => g i) c) e ∧
      (∀ i, i ∉ A ∨ g i = false → e i = 0) ∧ ∀ i, i ∈ A → g i = true → Mover c i → e i ≠ 0 := by
  classical
  have h : ∀ i, ∃ e : ℤ,
      (RingRandomized.round program n A o (fun i _ => g i) c i = c i + (e : ZMod n) ∧
        (e = 0 ∨ (e = 1 ∧ Wants c true i) ∨ (e = -1 ∧ Wants c false i))) ∧
      (i ∉ A ∨ g i = false → e = 0) ∧ (i ∈ A → g i = true → Mover c i → e ≠ 0) := by
    intro i
    by_cases hA : i ∈ A
    · cases hg : g i
      · refine ⟨0, ⟨(round_mem c A o g hA).trans ?_, Or.inl rfl⟩, by simp, by simp⟩
        simp [hg, moveBy]
      · obtain ⟨e, h1, h2, h3⟩ := move_act c (o i) i
        refine ⟨e, ⟨(round_mem c A o g hA).trans ?_, h2⟩, by simp [hA], fun _ _ => h3⟩
        rw [← h1]; simp [hg]
    · exact ⟨0, ⟨(round_not_mem c A o g hA).trans (by simp), Or.inl rfl⟩, by simp,
        fun h => absurd h hA⟩
  choose e he using h
  exact ⟨e, fun i => (he i).1, fun i => (he i).2.1, fun i => (he i).2.2⟩

/-- A round that activates no `Mover` changes nothing. -/
theorem round_idle (c : Placement n 4) (A : Set (Fin 4)) (o g : Fin 4 → Bool)
    (hA : ∀ i ∈ A, ¬ Mover c i) :
    RingRandomized.round program n A o (fun i _ => g i) c = c := by
  obtain ⟨e, he, h0, -⟩ := round_moves c A o g
  funext i
  have : e i = 0 := by
    by_cases hi : i ∈ A
    · have := hA i hi
      unfold Mover at this
      rw [not_or] at this
      simpa [this.1, this.2] using (he i).2
    · exact h0 i (Or.inl hi)
  rw [(he i).1, this]
  simp

/-- The potential: a drop of the rank outweighs the fifteen other outcomes of the bits. -/
noncomputable def W (c : Placement n 4) : ℕ := 16 ^ (3 * n) - 16 ^ (3 * n - rank c)

/-- The potential does not increase on average, and it drops when a `Mover` is activated. -/
theorem potential (h9 : 9 ≤ n) (c : Placement n 4) (hc : ∃ r, Rk c r) (A : Set (Fin 4))
    (o : Fin 4 → Bool) :
    ((∃ i ∈ A, Mover c i) →
      ∑ g : Fin 4 → Bool, W (RingRandomized.round program n A o (fun i _ => g i) c) + 1 ≤
        2 ^ 4 * W c) ∧
    ∑ g : Fin 4 → Bool, W (RingRandomized.round program n A o (fun i _ => g i) c) ≤
      2 ^ 4 * W c := by
  classical
  have hcard : (Finset.univ : Finset (Fin 4 → Bool)).card = 16 := by simp
  have main : (∃ i ∈ A, Mover c i) →
      ∑ g : Fin 4 → Bool, W (RingRandomized.round program n A o (fun i _ => g i) c) + 1 ≤
        2 ^ 4 * W c := by
    rintro ⟨i, hi, hm⟩
    have hrk : Rk c (rank c) := Nat.sInf_mem hc
    have hr := hrk.le
    let g₀ : Fin 4 → Bool := fun j => decide (j = i)
    obtain ⟨e, he, h2, h3⟩ := round_moves c A o g₀
    obtain ⟨r', hr', hk'⟩ := hrk.drop h9 he (h3 i hi (by simp [g₀]) hm)
      (fun j hj => h2 j (Or.inr (by simp [g₀, hj])))
    have hlt : rank (RingRandomized.round program n A o (fun i _ => g₀ i) c) < rank c :=
      (Nat.sInf_le hk').trans_lt hr'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g₀)]
    have hrest : ∑ g ∈ Finset.univ.erase g₀,
        W (RingRandomized.round program n A o (fun i _ => g i) c) ≤ 15 * (16 ^ (3 * n) - 1) := by
      refine (Finset.sum_le_card_nsmul _ _ (16 ^ (3 * n) - 1) fun g _ => ?_).trans ?_
      · exact Nat.sub_le_sub_left (Nat.one_le_pow _ _ (by norm_num)) _
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcard]; simp
    set d := RingRandomized.round program n A o (fun i _ => g₀ i) c
    have hp1 : 16 ^ (3 * n - rank c) * 16 ≤ 16 ^ (3 * n - rank d) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp2 : 16 ^ (3 * n - rank d) ≤ 16 ^ (3 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp3 : 1 ≤ 16 ^ (3 * n - rank c) := Nat.one_le_pow _ _ (by norm_num)
    have hWd : W d = 16 ^ (3 * n) - 16 ^ (3 * n - rank d) := rfl
    have hWc : W c = 16 ^ (3 * n) - 16 ^ (3 * n - rank c) := rfl
    rw [hWd, hWc]
    generalize 16 ^ (3 * n - rank c) = X at *
    generalize 16 ^ (3 * n - rank d) = Y at *
    generalize 16 ^ (3 * n) = Z at *
    omega
  refine ⟨main, ?_⟩
  by_cases h : ∃ i ∈ A, Mover c i
  · exact (Nat.le_succ _).trans (main h)
  · have : ∀ g : Fin 4 → Bool, W (RingRandomized.round program n A o (fun i _ => g i) c) = W c :=
      fun g => by rw [round_idle c A o g fun i hi hm => h ⟨i, hi, hm⟩]
    simp [this]

/-- **[Devismes2013Probabilistic], Theorem 3 (p. 23)**: four probabilistic robots explore every
ring of `n > 8` nodes and stop, with probability 1. -/
theorem four_robots_explore (w : ObliviousRingInstance) (h8 : 8 < w.n) : Solves program w := by
  intro c₀ hc₀ σ
  have h9 : 9 ≤ w.n := h8
  have : NeZero w.n := ⟨by omega⟩
  have hnext : ∀ ω t, pos program w.n σ c₀ ω (t + 1) =
      next program w.n σ t (trace program w.n σ c₀ ω t) (bitsAt ω t) := fun ω t =>
    congrArg Prod.fst (trace_succ_next oneBit w.n σ c₀ ω t)
  have hgood : ∀ ω t, Good {y | ∃ s ≤ t, ∃ i, pos program w.n σ c₀ ω s i = y}
      (pos program w.n σ c₀ ω t) := by
    intro ω t
    induction t with
    | zero => exact Or.inl (exists_desc c₀ hc₀)
    | succ t ih =>
      obtain ⟨e, he, -, -⟩ := round_moves (pos program w.n σ c₀ ω t)
        (σ.act t (trace program w.n σ c₀ ω t).1 (trace program w.n σ c₀ ω t).2)
        (σ.orient t (trace program w.n σ c₀ ω t).1 (trace program w.n σ c₀ ω t).2) (bitsAt ω t)
      rw [hnext]
      refine ih.step h9 he ?_ (fun i => ⟨t, le_refl t, i, rfl⟩)
        (fun i => ⟨t + 1, le_refl _, i, by rw [hnext]⟩)
      rintro y ⟨s, hs, i, hi⟩
      exact ⟨s, by omega, i, hi⟩
  have hae := ae_eventually_not oneBit w.n σ c₀ W
    (fun t x => ∃ i ∈ σ.act t x.1 x.2, Mover x.1 i)
    (fun ω t => potential h9 _ (hgood ω t).rk _ _)
  have hall : ∀ᵐ ω ∂(coins program.robots),
      IsSSync (sched program w.n σ c₀ ω) → Explores (pos program w.n σ c₀ ω) := by
    filter_upwards [hae] with ω hω hs
    obtain ⟨T, hT⟩ := eventually_atTop.mp hω
    have hconst : ∀ d, pos program w.n σ c₀ ω (T + d) = pos program w.n σ c₀ ω T := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [← add_assoc, hnext, ← ih]
        exact round_idle _ _ _ _ fun i hi hm => hT (T + d) (by omega) ⟨i, hi, hm⟩
    have hno : ∀ i, ¬ Mover (pos program w.n σ c₀ ω T) i := by
      intro i hm
      obtain ⟨t, ht, hi⟩ := hs.2 i T
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
      refine hT (T + d) (by omega) ⟨i, hi, ?_⟩
      show Mover (pos program w.n σ c₀ ω (T + d)) i
      rwa [hconst d]
    refine ⟨fun y => ?_, T, fun t ht => ?_⟩
    · obtain ⟨s, -, i, hi⟩ := (hgood ω T).done hno y
      exact ⟨s, i, hi⟩
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
      exact hconst d
  rw [measure_congr (eventuallyEqSet_univ.2 hall), measure_univ]

end MobilityMatters.Survey.ObliviousExploration.Rows.RingRandomizedSsyncUpper
