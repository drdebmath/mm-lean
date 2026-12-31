module

public import MobilityMatters.Theorems.RingOblivious.Sound
public import MobilityMatters.Theorems.RingOblivious.CertsOK
public import MobilityMatters.Theorems.RingOblivious.Core
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# Three oblivious myopic robots cannot explore a ring perpetually under SSYNC

**Linkage to the survey (artifact audit, hub task 330).**  Class: a supporting file (its
`RingOblivious/Core` model, `Act`, `Algo`, is used by `RingObliviousHand`, `RingCrash`,
`RingCrashTerminating`, `DispersionRingInvisible`; `RingExclusiveLowerBounds` declares its own
`Act` and `Algo` and does not import this file) plus an alternative
derivation (`n ≥ 10`, certificates) of a result whose canonical endpoint is
`RingObliviousHand.lean` (`n ≥ 7`, see below); it is not counted as a separate result.  The record
it bears on is the open question `exploration-luminous/ring-async-perpetual/open/content-ceb41befa84478a0d4fac2a0dd5125b3f0e6e4205e65443fd651d865b3ced37c`
(`open_ring_async_perpetual_exploration_luminous_0`), read through `RingObliviousHand`.  Reachable
(root import).

**Open question** (Mobility Matters, *Exploration by luminous robots*, variant *Rings, ASYNC,
perpetual, φ = 1*): "Can three oblivious robots (c = 1) with φ = 1 explore a ring
perpetually under SSYNC or ASYNC, or are two colours necessary?"

**Answer: no.** On every ring of `n ≥ 10` nodes, for every algorithm and every starting
configuration of three robots, the SSYNC adversary has a fair execution in which some node
is never visited. Every SSYNC execution is also an ASYNC execution, so the answer is no
for ASYNC too, and two colours are necessary: three robots with two colours do explore
perpetually under ASYNC [Ooshita2022Ring].

## The model

* The ring has `n` nodes, `ZMod n`. Three robots `Fin 3`; a configuration says where each is.
  Several robots may share a node.
* A robot sees its own node and its two neighbours (visibility `φ = 1`), with the number of
  robots on each (it sees towers). It has no light, no memory and no sense of direction.
* An algorithm `A o f s` decides from the number of robots `o` on the robot's node, `f` on
  the neighbour it calls "first" and `s` on the one it calls "second": stay, or move to the
  first or second neighbour. Which neighbour is "first" is chosen by the adversary at each
  activation (`d = 1` or `d = -1`), because the ring has no common orientation.
* SSYNC: in each round the adversary activates a nonempty set of robots, which all look at
  the same configuration and then move. It must be fair: every robot is activated infinitely
  often.
* The algorithm may depend on `n` and may choose any starting configuration: both are
  quantified before the adversary plays.

## Canonical result and retained proof components

The designated canonical result is
`MobilityMatters.Theorems.RingOblivious.Hand.exists_fair_execution_missing_node`, in
`RingObliviousHand.lean`, with its goal-facing corollary `Hand.no_perpetual_exploration`.
That hand proof covers `n ≥ 7`; the certificate proof here covers `n ≥ 10`. They are not
aliases, and must not be counted as two independent results. The shared model and realization
lemmas are in `RingOblivious/Core.lean`; this facade retains the older alternative derivation
and re-exports the shared declarations. See `docs/canonical-formalization-plan.md`.

Both are **myopic** results, not refutations of the full-visibility Blin/Bérard protocols.
The ASYNC interpretation in the introduction requires an execution bridge; this file's
formal execution type is SSYNC.

## The certificate proof

The adversary keeps every robot within distance one of its starting node. Then at most nine
nodes are ever visited, and `n ≥ 10` leaves one unvisited.

Whether this is possible depends only on the seven views a robot can have and on how the
three robots start relative to each other. Robots more than three apart never see each
other while they stay within one step of home, so there are 95 starting patterns
(`patterns`). For each pattern, a decision tree over the algorithm's choices ends in a
*certificate*, a lasso of SSYNC rounds that returns to an earlier state and activates every
robot in its loop. Lean's kernel checks all 430 certificates (`certs_ok`). This file shows
that a checked certificate is a real fair execution on the ring.
-/

namespace MobilityMatters.Theorems.RingOblivious

/-! ## Starting patterns -/

/-- The offset `x` written as a number in `-3, …, 3`, if it is one. -/
def cl (x : ZMod n) : Option ℤ := L7.find? fun m => decide ((m : ZMod n) = x)

lemma mem_L7 {m : ℤ} : m ∈ L7 ↔ |m| ≤ 3 := by
  simp only [L7, List.mem_cons, List.mem_nil_iff, or_false, abs_le]
  omega

lemma cl_some {x : ZMod n} {k : ℤ} (h : cl x = some k) : |k| ≤ 3 ∧ (k : ZMod n) = x := by
  unfold cl at h
  exact ⟨mem_L7.mp (List.mem_of_find?_eq_some h), by simpa using List.find?_some h⟩

lemma cl_none {x : ZMod n} (h : cl x = none) {m : ℤ} (hm : |m| ≤ 3) : x ≠ (m : ZMod n) := by
  unfold cl at h
  rw [List.find?_eq_none] at h
  have := h m (mem_L7.mpr hm)
  simp only [decide_eq_true_eq] at this
  exact fun h' => this h'.symm

lemma cast_eq_zero (hn : 10 ≤ n) {a : ℤ} (ha : |a| ≤ 9) : (a : ZMod n) = 0 ↔ a = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro h
    exact Int.eq_zero_of_abs_lt_dvd h (by omega)
  · rintro rfl
    simp

/-- `x` and `K` agree on which small offsets they equal. -/
def Rel (x : ZMod n) (K : ℤ) : Prop := ∀ m : ℤ, |m| ≤ 3 → (x = (m : ZMod n) ↔ K = m)

lemma rel_cast (hn : 10 ≤ n) {K : ℤ} (hK : |K| ≤ 6) : Rel (K : ZMod n) K := by
  intro m hm
  rw [← sub_eq_zero, ← Int.cast_sub, cast_eq_zero hn, sub_eq_zero]
  rw [abs_le] at *
  constructor <;> linarith

lemma rel_far {x : ZMod n} (h : cl x = none) {K : ℤ} (hK : 4 ≤ |K|) : Rel x K := by
  intro m hm
  constructor
  · intro h'
    exact absurd h' (cl_none h hm)
  · rintro rfl
    linarith

lemma rel_neg {x : ZMod n} {K : ℤ} (h : Rel x K) : Rel (-x) (-K) := by
  intro m hm
  have := h (-m) (by rwa [abs_neg])
  rw [neg_eq_iff_eq_neg, show -(m : ZMod n) = ((-m : ℤ) : ZMod n) by push_cast; rfl, this]
  constructor <;> intro <;> omega

lemma rel_eq {x y : ZMod n} {K L : ℤ} (h : Rel x K) (hx : x = y) (hK : K = L) : Rel y L := by
  subst hx hK; exact h

/-- The pattern `p` (on the line) represents the configuration `c₀` (on the ring). -/
def Rep (c₀ : Config n) (p : T3 ℤ) : Prop := ∀ i j, Rel (c₀ j - c₀ i) (p.get j - p.get i)

lemma rep_of (hn : 10 ≤ n) {c₀ : Config n} {p : T3 ℤ}
    (h01 : Rel (c₀ 1 - c₀ 0) (p.b - p.a)) (h02 : Rel (c₀ 2 - c₀ 0) (p.c - p.a))
    (h12 : Rel (c₀ 2 - c₀ 1) (p.c - p.b)) : Rep c₀ p := by
  have hs : ∀ i, Rel (c₀ i - c₀ i) (p.get i - p.get i) := fun i => by
    rw [sub_self, sub_self]; exact_mod_cast rel_cast hn (K := 0) (by simp)
  intro i j
  fin_cases i <;> fin_cases j
  · exact hs 0
  · exact h01
  · exact h02
  · exact rel_eq (rel_neg h01) (neg_sub _ _) (by simp [T3.get])
  · exact hs 1
  · exact h12
  · exact rel_eq (rel_neg h02) (neg_sub _ _) (by simp [T3.get])
  · exact rel_eq (rel_neg h12) (neg_sub _ _) (by simp [T3.get])
  · exact hs 2

lemma abs_add_le6 {a b : ℤ} (ha : |a| ≤ 3) (hb : |b| ≤ 3) : |a + b| ≤ 6 := by
  rw [abs_le] at *; constructor <;> linarith

lemma abs_sub_le6 {a b : ℤ} (ha : |a| ≤ 3) (hb : |b| ≤ 3) : |a - b| ≤ 6 := by
  rw [abs_le] at *; constructor <;> linarith

lemma far_bound {k : ℤ} (hk : |k| ≤ 3) : 4 ≤ |far + k| ∧ 4 ≤ |k - far| ∧ 4 ≤ |far - k| ∧
    4 ≤ |far| ∧ 4 ≤ |2 * far - far| ∧ 4 ≤ |2 * far| := by
  simp only [far]; rw [abs_le] at hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (rw [abs_of_nonneg (by linarith)]; linarith)
    | (rw [abs_of_nonpos (by linarith)]; linarith)

lemma mem1 {a b : ℤ} (ha : |a| ≤ 3) (hb : |b| ≤ 3) : (⟨0, a, b⟩ : T3 ℤ) ∈ patterns := by
  unfold patterns
  simp only [List.mem_append, List.mem_flatMap, List.mem_map]
  left; left; left; left
  exact ⟨a, mem_L7.mpr ha, b, mem_L7.mpr hb, rfl⟩

lemma mem2 {k1 k3 : ℤ} (h1 : |k1| ≤ 3) (h3 : |k3| ≤ 3) :
    (⟨0, k1, k1 + k3⟩ : T3 ℤ) ∈ patterns := by
  by_cases h : 4 ≤ |k1 + k3|
  · unfold patterns
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
    left; left; left; right
    exact ⟨k1, mem_L7.mpr h1, k3, ⟨mem_L7.mpr h3, by simpa using h⟩, rfl⟩
  · exact mem1 h1 (by push Not at h; rw [abs_lt] at h; rw [abs_le]; constructor <;> omega)

lemma mem3 {k2 k3 : ℤ} (h2 : |k2| ≤ 3) (h3 : |k3| ≤ 3) :
    (⟨0, k2 - k3, k2⟩ : T3 ℤ) ∈ patterns := by
  by_cases h : 4 ≤ |k2 - k3|
  · unfold patterns
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
    left; left; right
    exact ⟨k2, mem_L7.mpr h2, k3, ⟨mem_L7.mpr h3, by simpa using h⟩, rfl⟩
  · exact mem1 (by push Not at h; rw [abs_lt] at h; rw [abs_le]; constructor <;> omega) h2

lemma mem4 {k : ℤ} (hk : |k| ≤ 3) : (⟨0, k, far⟩ : T3 ℤ) ∈ patterns ∧
    (⟨0, far, k⟩ : T3 ℤ) ∈ patterns ∧ (⟨0, far, far + k⟩ : T3 ℤ) ∈ patterns := by
  unfold patterns
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false]
  refine ⟨?_, ?_, ?_⟩ <;> left <;> right <;> exact ⟨k, mem_L7.mpr hk, by simp⟩

lemma mem5 : (⟨0, far, 2 * far⟩ : T3 ℤ) ∈ patterns := by
  unfold patterns; simp

/-- Every configuration on a ring of at least ten nodes is represented by a pattern. -/
theorem exists_pattern (hn : 10 ≤ n) (c₀ : Config n) : ∃ p ∈ patterns, Rep c₀ p := by
  have e02 : c₀ 2 - c₀ 0 = (c₀ 1 - c₀ 0) + (c₀ 2 - c₀ 1) := by ring
  rcases ha : cl (c₀ 1 - c₀ 0) with _ | k1 <;> rcases hb : cl (c₀ 2 - c₀ 0) with _ | k2 <;>
    rcases hc : cl (c₀ 2 - c₀ 1) with _ | k3
  · -- nobody sees anybody
    refine ⟨⟨0, far, 2 * far⟩, mem5, rep_of hn ?_ ?_ ?_⟩ <;> simp only [sub_zero]
    · exact rel_far ha (far_bound (k := 0) (by simp)).2.2.2.1
    · exact rel_far hb (far_bound (k := 0) (by simp)).2.2.2.2.2
    · exact rel_far hc (far_bound (k := 0) (by simp)).2.2.2.2.1
  · -- only robots 1 and 2 are close
    obtain ⟨h3, e3⟩ := cl_some hc
    refine ⟨⟨0, far, far + k3⟩, (mem4 h3).2.2, rep_of hn ?_ ?_ ?_⟩ <;> simp only [sub_zero]
    · exact rel_far ha (far_bound h3).2.2.2.1
    · exact rel_far hb (far_bound h3).1
    · exact rel_eq (rel_cast hn (K := k3) (by linarith)) e3 (by ring)
  · -- only robots 0 and 2 are close
    obtain ⟨h2, e2⟩ := cl_some hb
    refine ⟨⟨0, far, k2⟩, (mem4 h2).2.1, rep_of hn ?_ ?_ ?_⟩ <;> simp only [sub_zero]
    · exact rel_far ha (far_bound h2).2.2.2.1
    · exact rel_eq (rel_cast hn (K := k2) (by linarith)) e2 rfl
    · exact rel_far hc (far_bound h2).2.1
  · -- 0–2 and 1–2 close, so 0–1 is determined
    obtain ⟨h2, e2⟩ := cl_some hb
    obtain ⟨h3, e3⟩ := cl_some hc
    refine ⟨⟨0, k2 - k3, k2⟩, mem3 h2 h3, rep_of hn ?_ ?_ ?_⟩ <;> simp only [sub_zero]
    · exact rel_eq (rel_cast hn (abs_sub_le6 h2 h3)) (by push_cast; rw [e2, e3]; ring) rfl
    · exact rel_eq (rel_cast hn (K := k2) (by linarith)) e2 rfl
    · exact rel_eq (rel_cast hn (K := k3) (by linarith)) e3 (by ring)
  · -- only robots 0 and 1 are close
    obtain ⟨h1, e1⟩ := cl_some ha
    refine ⟨⟨0, k1, far⟩, (mem4 h1).1, rep_of hn ?_ ?_ ?_⟩ <;> simp only [sub_zero]
    · exact rel_eq (rel_cast hn (K := k1) (by linarith)) e1 rfl
    · exact rel_far hb (far_bound h1).2.2.2.1
    · exact rel_far hc (far_bound h1).2.2.1
  · -- 0–1 and 1–2 close, so 0–2 is determined
    obtain ⟨h1, e1⟩ := cl_some ha
    obtain ⟨h3, e3⟩ := cl_some hc
    refine ⟨⟨0, k1, k1 + k3⟩, mem2 h1 h3, rep_of hn ?_ ?_ ?_⟩ <;> simp only [sub_zero]
    · exact rel_eq (rel_cast hn (K := k1) (by linarith)) e1 rfl
    · exact rel_eq (rel_cast hn (abs_add_le6 h1 h3)) (by push_cast; rw [e02, e1, e3]) rfl
    · exact rel_eq (rel_cast hn (K := k3) (by linarith)) e3 (by ring)
  all_goals
    -- 0–1 and 0–2 close, so 1–2 is determined
    obtain ⟨h1, e1⟩ := cl_some ha
    obtain ⟨h2, e2⟩ := cl_some hb
    refine ⟨⟨0, k1, k2⟩, mem1 h1 h2, rep_of hn ?_ ?_ ?_⟩ <;> simp only [sub_zero]
    · exact rel_eq (rel_cast hn (K := k1) (by linarith)) e1 rfl
    · exact rel_eq (rel_cast hn (K := k2) (by linarith)) e2 rfl
    · exact rel_eq (rel_cast hn (abs_sub_le6 h2 h1))
        (by push_cast; rw [e1, e2]; ring) rfl

/-! ## From the line back to the ring -/

/-- The ring configuration with robot `i` moved by `δ i` from `c₀ i`. -/
def place (c₀ : Config n) (δ : T3 ℤ) : Config n := fun i => c₀ i + ((δ.get i : ℤ) : ZMod n)

/-- The same on the line, starting from the pattern `p`. -/
def lpos (p δ : T3 ℤ) : Fin 3 → ℤ := fun k => p.get k + δ.get k

lemma inBox_iff {δ : T3 ℤ} : inBox δ = true ↔ ∀ i, -1 ≤ δ.get i ∧ δ.get i ≤ 1 := by
  simp [inBox, List.all_eq_true]

/-- While the robots stay within one step of home, counting robots near robot `i` on the
ring gives the same answer as on the line. -/
lemma cnt_place {c₀ : Config n} {p δ : T3 ℤ} (hR : Rep c₀ p)
    (hδ : ∀ k, -1 ≤ δ.get k ∧ δ.get k ≤ 1) (i : Fin 3) (m : ℤ) (hm : -1 ≤ m ∧ m ≤ 1) :
    cnt (place c₀ δ) (place c₀ δ i + (m : ZMod n)) = lcnt (lpos p δ) (lpos p δ i + m) := by
  have key : ∀ j, place c₀ δ j = place c₀ δ i + (m : ZMod n) ↔ lpos p δ j = lpos p δ i + m := by
    intro j
    have hb : |δ.get i + m - δ.get j| ≤ 3 := by
      rw [abs_le]; have := hδ i; have := hδ j; constructor <;> linarith
    have := hR i j _ hb
    unfold place lpos
    constructor
    · intro h
      have : p.get j - p.get i = δ.get i + m - δ.get j :=
        this.mp (by push_cast; linear_combination h)
      linarith
    · intro h
      have := this.mpr (by linarith)
      push_cast at this
      linear_combination this
  rw [cnt_eq]
  unfold lcnt
  simp only [key]

/-- The set of robots marked in `S`. -/
def actOf (S : T3 Bool) : Finset (Fin 3) := Finset.univ.filter fun i => S.get i = true

/-- A checked round on the line is an SSYNC round on the ring. -/
theorem step_of_stepOK (A : Algo) {c₀ : Config n} {p δ δ' : T3 ℤ} {S : T3 Bool}
    (hR : Rep c₀ p) (hδ : inBox δ = true)
    (h : stepOK (total (canon A)) p δ S δ' = true) :
    Step A (place c₀ δ) (actOf S) (place c₀ δ') := by
  rw [inBox_iff] at hδ
  unfold stepOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true] at h
  obtain ⟨⟨hS, -⟩, hall⟩ := h
  refine ⟨?_, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · rcases hS with (h | h) | h
    · exact ⟨0, by simp [actOf, T3.get, h]⟩
    · exact ⟨1, by simp [actOf, T3.get, h]⟩
    · exact ⟨2, by simp [actOf, T3.get, h]⟩
  · have hi' : S.get i = true := by simpa [actOf] using hi
    have hm := hall i
    rw [ite_eq_left hi'] at hm
    unfold moveOK at hm
    split at hm
    · exact absurd hm (by simp)
    · rename_i v hv
      simp only [total] at hm
      have hv' : vidx (lcnt (lpos p δ) (lpos p δ i))
          (min (lcnt (lpos p δ) (lpos p δ i - 1)) (lcnt (lpos p δ) (lpos p δ i + 1)))
          (max (lcnt (lpos p δ) (lpos p δ i - 1)) (lcnt (lpos p δ) (lpos p δ i + 1))) =
          some v := hv
      have hm' : allowed (canon A v) (lcnt (lpos p δ) (lpos p δ i - 1))
          (lcnt (lpos p δ) (lpos p δ i + 1)) (δ'.get i - δ.get i) = true := hm
      have hview := vidx_spec hv'
      have h0 : cnt (place c₀ δ) (place c₀ δ i) = lcnt (lpos p δ) (lpos p δ i) := by
        simpa using cnt_place hR hδ i 0 (by norm_num)
      have hm1 : cnt (place c₀ δ) (place c₀ δ i - 1) = lcnt (lpos p δ) (lpos p δ i - 1) := by
        simpa [sub_eq_add_neg] using cnt_place hR hδ i (-1) (by norm_num)
      have hp1 : cnt (place c₀ δ) (place c₀ δ i + 1) = lcnt (lpos p δ) (lpos p δ i + 1) := by
        simpa using cnt_place hR hδ i 1 (by norm_num)
      have hcode : canon A v = code A (cnt (place c₀ δ) (place c₀ δ i))
          (min (cnt (place c₀ δ) (place c₀ δ i - 1)) (cnt (place c₀ δ) (place c₀ δ i + 1)))
          (max (cnt (place c₀ δ) (place c₀ δ i - 1)) (cnt (place c₀ δ) (place c₀ δ i + 1))) := by
        rw [h0, hm1, hp1]; unfold canon; rw [hview]
      rw [← hm1, ← hp1, hcode] at hm'
      obtain ⟨d, hd, hxd⟩ := realize A (cnt (place c₀ δ)) (place c₀ δ i) _ hm'
      refine ⟨d, hd, ?_⟩
      unfold target
      rw [← hxd]
      simp only [place]
      push_cast
      ring
  · have hi' : S.get i = false := by simpa [actOf] using hi
    have hm := hall i
    rw [ite_eq_right (by simp [hi'])] at hm
    have : δ'.get i = δ.get i := by simpa using hm
    simp [place, this]

/-! ## A certificate gives an infinite fair execution -/

/-- Which state of the lasso we are in at time `t`. -/
def idx (c : Cert) (t : ℕ) : ℕ := if t < c.j then t else c.j + (t - c.j) % (c.sts.length - c.j)

lemma idx_lt {c : Cert} (hj : c.j < c.sts.length) (t : ℕ) : idx c t < c.sts.length := by
  unfold idx
  split
  · omega
  · have := Nat.mod_lt (t - c.j) (show 0 < c.sts.length - c.j by omega)
    omega

lemma idx_succ {c : Cert} (hj : c.j < c.sts.length) (t : ℕ) :
    idx c (t + 1) = c.next (idx c t) := by
  unfold idx Cert.next
  by_cases h1 : t + 1 < c.j
  · rw [ite_eq_left h1, ite_eq_left (show t < c.j by omega), ite_eq_left (show t + 1 < c.sts.length by omega)]
  · by_cases h2 : t < c.j
    · have : t + 1 = c.j := by omega
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (by omega)]
      simp [this]
    · rw [ite_eq_right h1, ite_eq_right h2]
      set m := c.sts.length - c.j with hm
      have hm0 : 0 < m := by omega
      have hr := Nat.mod_lt (t - c.j) hm0
      have hsub : t + 1 - c.j = (t - c.j) + 1 := by omega
      rw [hsub]
      by_cases hlast : (t - c.j) % m + 1 < m
      · rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m by omega),
          Nat.mod_eq_of_lt hlast, ite_eq_left (by omega)]
        ring
      · have heq : (t - c.j) % m + 1 = m := by omega
        rw [Nat.add_mod, ite_eq_right (by omega)]
        by_cases hm1 : m = 1
        · simp [hm1, Nat.mod_one]
        · rw [Nat.mod_eq_of_lt (show 1 < m by omega), heq, Nat.mod_self]
          simp

lemma idx_hit {c : Cert} (hj : c.j < c.sts.length) {k : ℕ} (hk1 : c.j ≤ k)
    (hk2 : k < c.sts.length) (T0 : ℕ) : ∃ t ≥ T0, idx c t = k := by
  set m := c.sts.length - c.j with hm
  refine ⟨c.j + m * T0 + (k - c.j), ?_, ?_⟩
  · have : T0 ≤ m * T0 := Nat.le_mul_of_pos_left T0 (by omega)
    omega
  · unfold idx
    rw [ite_eq_right (by omega)]
    have : c.j + m * T0 + (k - c.j) - c.j = (k - c.j) + m * T0 := by omega
    rw [← hm, this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega

lemma place_zero (c₀ : Config n) : place c₀ z3 = c₀ := by
  funext i; fin_cases i <;> simp [place, z3, T3.get]

/-- A certificate that passes the check, for a pattern that represents `c₀`, gives a fair
execution in which every robot stays within one step of where it started. -/
theorem execution_of_cert (A : Algo) {c₀ : Config n} {p : T3 ℤ} (hR : Rep c₀ p) {c : Cert}
    (hc : certOK (total (canon A)) p c = true) :
    ∃ e : Execution A c₀, ∀ t i, ∃ m : ℤ, -1 ≤ m ∧ m ≤ 1 ∧ e.conf t i = c₀ i + (m : ZMod n) := by
  unfold certOK at hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, List.mem_range, List.mem_finRange, true_implies] at hc
  obtain ⟨⟨⟨⟨⟨⟨hlen, hpos⟩, hj⟩, hhead⟩, hbox⟩, hsteps⟩, hcov⟩ := hc
  have getD_mem : ∀ k, k < c.sts.length → c.sts.getD k z3 ∈ c.sts := fun k hk => by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  have box : ∀ t, inBox (c.sts.getD (idx c t) z3) = true := fun t =>
    hbox _ (getD_mem _ (idx_lt hj t))
  refine ⟨{ conf := fun t => place c₀ (c.sts.getD (idx c t) z3)
            act := fun t => actOf (c.lbl.getD (idx c t) f3)
            start := ?_
            step := fun t => ?_
            fair := fun i T0 => ?_ }, fun t i => ?_⟩
  · have h0 : idx c 0 = 0 := by
      unfold idx; split
      · rfl
      · have hj0 : c.j = 0 := by omega
        simp [hj0]
    have : c.sts.getD 0 z3 = z3 := by
      cases hs : c.sts with
      | nil => simp [hs] at hpos
      | cons a l => simp [hs] at hhead ⊢; exact hhead
    simp only [h0, this, place_zero]
  · have := hsteps (idx c t) (idx_lt hj t)
    rw [← idx_succ hj] at this
    exact step_of_stepOK A hR (box t) this
  · obtain ⟨k, hk, hjk, hik⟩ := hcov i
    obtain ⟨t, ht, htk⟩ := idx_hit hj hjk hk T0
    exact ⟨t, ht, by simp only [actOf, Finset.mem_filter, Finset.mem_univ, true_and, htk]; exact hik⟩
  · have := (inBox_iff.mp (box t)) i
    exact ⟨_, this.1, this.2, rfl⟩

/-! ## The theorem -/

/-- **Three oblivious robots with visibility one cannot explore a ring perpetually under
SSYNC.** On every ring of at least ten nodes, whatever the algorithm and the starting
configuration, the adversary has a fair execution that never visits some node. -/
theorem exists_fair_execution_missing_node (hn : 10 ≤ n) (A : Algo) (c₀ : Config n) :
    ∃ e : Execution A c₀, ∃ x : ZMod n, ∀ t i, e.conf t i ≠ x := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨p, hp, hR⟩ := exists_pattern hn c₀
  rw [← certs_patterns, List.mem_map] at hp
  obtain ⟨⟨p', t⟩, hmem, rfl⟩ := hp
  have hchk : checkTree (fun _ => none) p' t = true := by
    have := certs_ok
    rw [List.all_eq_true] at this
    exact this _ hmem
  have hc := lookup_ok (canon_sym A) (canon_le A) t (fun _ _ h => by simp at h) hchk
  obtain ⟨e, he⟩ := execution_of_cert A hR hc
  -- the nine nodes near the starting positions
  let near : Finset (ZMod n) := Finset.univ.biUnion fun i => {c₀ i - 1, c₀ i, c₀ i + 1}
  have hcard : near.card ≤ 9 := by
    calc near.card ≤ ∑ i : Fin 3, ({c₀ i - 1, c₀ i, c₀ i + 1} : Finset (ZMod n)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin 3, 3 := Finset.sum_le_sum fun i _ => Finset.card_le_three
      _ = 9 := by simp
  obtain ⟨x, hx⟩ : ∃ x, x ∉ near := by
    by_contra h
    push Not at h
    have : (Finset.univ : Finset (ZMod n)).card ≤ near.card :=
      Finset.card_le_card fun x _ => h x
    rw [Finset.card_univ, ZMod.card] at this
    omega
  refine ⟨e, x, fun t i hti => hx ?_⟩
  obtain ⟨m, hm1, hm2, hm⟩ := he t i
  rw [← hti, hm]
  simp only [near, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨i, ?_⟩
  have : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  rcases this with rfl | rfl | rfl
  · left; push_cast; ring
  · right; left; simp
  · right; right; push_cast; ring

/-- Goal-facing corollary of the retained certificate proof (`n ≥ 10`). New consumers should
use the canonical `RingOblivious.Hand.no_perpetual_exploration` (`n ≥ 7`); this is an alternative
derivation, not an alias or a second independent result. -/
theorem no_perpetual_exploration (hn : 10 ≤ n) (A : Algo) (c₀ : Config n) :
    ∃ e : Execution A c₀, ¬ ExploresPerpetually e := by
  obtain ⟨e, x, hx⟩ := exists_fair_execution_missing_node hn A c₀
  refine ⟨e, fun h => ?_⟩
  obtain ⟨t, -, i, hi⟩ := h x 0
  exact hx t i hi

end MobilityMatters.Theorems.RingOblivious
