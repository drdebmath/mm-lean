module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FiveRobots.Rules

@[expose] public section

/-!
# Five robots on rings of size coprime with 5: termination

Part of hub task 1893 (part A of hub task 905, [Lamani2010Ring] arXiv 0910.0832v1, abstract p.1,
main theorem p.11).  Every sequence of atomic rounds (`Step`) of the five-robot program from a
tower-free start, on a ring of `n > 5` nodes with `gcd(n, 5) = 1`, is eventually constant: the
non-trivial steps admit no infinite chain.

**Route (hub task 1906).** A configuration is written `place n p g ∘ σ`: base node `p`, cyclic gap
tuple `g` (`∑ g = n`) of the sorted positions, labelling `σ` (`exists_place`).  The reading of a
robot is the gap tuple rotated to the start (forward) or the end (backward) of its node's block
(`reading_view`), so a round moves gap index `k` by `m k ∈ {-1, 0, 1}` (`Allowed`, `step_lift`)
and the gap tuple becomes `g k + m (k + 1) - m k` with the same labelling (`place_shift`).  Towers
never move (no rule reads `t0 = 0`).  The potential `phi` (`W = n² + 4n + 1`):
* tower-free: `2W + n² - ∑ g²`; the rules P, S, S3 move a robot towards a nearest neighbour, so
  `∑ g²` strictly grows unless every robot rotates the same way, which forces equal gaps and
  `5 ∣ n` (excluded by `gcd(n, 5) = 1`; for `n = 15` the start `(3,3,3,3,3)` really rotates);
  merges create one tower of two or three (`phase5_step`);
* one tower of two: `W + phi4` (gaps `a b c d` from the tower; `phase4_step`);
* one tower of three: `x + z`, the singles' distances to the tower (rule T3; `phase3_step`).
The invariant `Inv` (no zero gap, one, or two adjacent) is kept and `phi` strictly drops on every
round that moves a robot, so the round sequence is eventually constant (`eventually_constant`).
Evidence before the proof: `ownscratch/lane3/t1906/gap.py` checked every `Inv` gap tuple and
every allowed `m ≠ 0` for `n = 6..29` coprime with 5.

| Item | Lean | Status |
|---|---|---|
| sorted gap form | `exists_place` | PROVED |
| reading = rotated gap tuple | `reading_view` | PROVED |
| a round is a gap displacement | `step_lift`, `place_shift` | PROVED |
| tower-free phase | `phase5_step` | PROVED |
| one-tower phase | `phase4_step` | PROVED |
| three-tower phase | `phase3_step` | PROVED |
| termination | `eventually_constant` | PROVED |

`#print axioms eventually_constant`: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FiveRobots


open MobilityMatters.Assemble.GraphRobots in
/-- The prefix sum `g 0 + ⋯ + g (k - 1)` of a gap tuple. -/
def pre (g : Fin 5 → ℕ) (k : Fin 5) : ℕ := ∑ j : Fin 5, if j < k then g j else 0

open MobilityMatters.Assemble.GraphRobots in
/-- The configuration with base node `p` and cyclic gap tuple `g`: robot index `k` stands at
`p + g 0 + ⋯ + g (k - 1)`. -/
def place (n : ℕ) (p : ZMod n) (g : Fin 5 → ℕ) (k : Fin 5) : ZMod n := p + (pre g k : ZMod n)

open MobilityMatters.Assemble.GraphRobots in
/-- The first index of the block of indices sharing the node of index `k`. -/
def blockStart (g : Fin 5 → ℕ) (k : Fin 5) : Fin 5 :=
  if g (k - 1) ≠ 0 then k else if g (k - 2) ≠ 0 then k - 1 else if g (k - 3) ≠ 0 then k - 2
  else if g (k - 4) ≠ 0 then k - 3 else k - 4

open MobilityMatters.Assemble.GraphRobots in
/-- The last index of the block of indices sharing the node of index `k`. -/
def blockEnd (g : Fin 5 → ℕ) (k : Fin 5) : Fin 5 :=
  if g k ≠ 0 then k else if g (k + 1) ≠ 0 then k + 1 else if g (k + 2) ≠ 0 then k + 2
  else if g (k + 3) ≠ 0 then k + 3 else k + 4

open MobilityMatters.Assemble.GraphRobots in
/-- The forward reading of index `k`, computed from the gap tuple. -/
def fwdReading (g : Fin 5 → ℕ) (k : Fin 5) : List ℕ :=
  let j := blockStart g k
  [g j, g (j + 1), g (j + 2), g (j + 3), g (j + 4)]

open MobilityMatters.Assemble.GraphRobots in
/-- The backward reading of index `k`, computed from the gap tuple. -/
def bwdReading (g : Fin 5 → ℕ) (k : Fin 5) : List ℕ :=
  let e := blockEnd g k
  [g (e - 1), g (e - 2), g (e - 3), g (e - 4), g e]

open MobilityMatters.Assemble.GraphRobots in
/-- The displacements `m` an atomic round may apply to the indices of the gap tuple `g`. -/
def Allowed (g : Fin 5 → ℕ) (m : Fin 5 → ℤ) : Prop :=
  ∀ k, m k = 0 ∨ (m k = 1 ∧ enabled (fwdReading g k) = true) ∨
    (m k = -1 ∧ enabled (bwdReading g k) = true)

open MobilityMatters.Assemble.GraphRobots in
/-- The number of zero gaps. -/
def zeros (g : Fin 5 → ℕ) : ℕ := (Finset.univ.filter fun k => g k = 0).card

open MobilityMatters.Assemble.GraphRobots in
/-- The phase invariant: tower-free, one tower of two, or one tower of three. -/
def Inv (g : Fin 5 → ℕ) : Prop :=
  zeros g ≤ 1 ∨ (zeros g = 2 ∧ ∃ k, g k = 0 ∧ g (k + 1) = 0)

open MobilityMatters.Assemble.GraphRobots in
/-- The measure of the one-tower phase, gaps `a b c d` read from the tower. -/
def phi4 (n a b c d : ℕ) : ℕ :=
  if a = 1 ∧ 2 ≤ d then 2 * n + d + (n - b)
  else if d = 1 ∧ 2 ≤ a then 2 * n + a + (n - c)
  else if 2 ≤ a ∧ 2 ≤ d then (if a + b = c + d then a + d else b + c) else 0

open MobilityMatters.Assemble.GraphRobots in
/-- The potential. -/
def phi (n : ℕ) (g : Fin 5 → ℕ) : ℕ :=
  if zeros g = 0 then 2 * (n * n + 4 * n + 1) + (n * n - ∑ k, g k ^ 2)
  else if zeros g = 1 then (n * n + 4 * n + 1) +
    ∑ k, (if g k = 0 then phi4 n (g (k + 1)) (g (k + 2)) (g (k + 3)) (g (k + 4)) else 0)
  else ∑ k, (if g k = 0 ∧ g (k + 1) = 0 then g (k + 2) + g (k + 4) else 0)

open MobilityMatters.Assemble.GraphRobots in
/-- The sum over `List.range n` of the indicator that picks out `L.count x` at `x = y` is
`L.count y` when `y < n`, and `0` otherwise. -/
theorem rv_sum_range (L : List ℕ) (y : ℕ) : ∀ n : ℕ,
    ((List.range n).map fun x => if x = y then L.count x else 0).sum =
      if y < n then L.count y else 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    by_cases h1 : y < n
    · have : n ≠ y := by omega
      simp [h1, this, show y < n + 1 by omega]
    · by_cases h2 : y = n
      · subst h2; simp
      · have : n ≠ y := fun h => h2 h.symm
        simp [h1, this, show ¬ y < n + 1 by omega]

open MobilityMatters.Assemble.GraphRobots in
/-- A sorted list `L` with every entry below `n` is reconstructed exactly by expanding
`(List.range n)` and repeating each `x` as many times as it occurs in `L`. The
sortedness (`hL`) is what makes the reconstruction equal on the nose, not merely a
permutation. -/
theorem rv_flat_eq (n : ℕ) (L : List ℕ) (hL : L.Pairwise (· ≤ ·)) (hlt : ∀ a ∈ L, a < n) :
    (List.range n).flatMap (fun x => List.replicate (L.count x) x) = L := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) _ hL
  · rw [List.perm_iff_count]; intro y
    rw [List.count_flatMap]
    have := rv_sum_range L y n
    simp only [Function.comp_def, List.count_replicate, beq_iff_eq]
    rw [this]
    split_ifs with h
    · rfl
    · exact (List.count_eq_zero.2 fun hm => h (hlt y hm)).symm
  · rw [List.pairwise_flatMap]
    refine ⟨fun a _ => ?_, ?_⟩
    · exact List.pairwise_replicate.2 (Or.inr le_rfl)
    · refine (List.pairwise_lt_range).imp ?_
      intro a b hab x hx z hz
      rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hz]; omega

open MobilityMatters.Assemble.GraphRobots in
/-- If the robot offsets are the sorted list `D 0 ≤ D 1 ≤ D 2 ≤ D 3 ≤ D 4 < n`, and `v`
counts the robots at each offset `y < n` (`hv`), then `reading` is the list of
consecutive differences, with the last entry wrapping around the ring as `n - D 4`. -/
theorem rv_reading_of (n : ℕ) (v : RingView n) (D : Fin 5 → ℕ) (h01 : D 0 ≤ D 1)
    (h12 : D 1 ≤ D 2) (h23 : D 2 ≤ D 3) (h34 : D 3 ≤ D 4) (h4 : D 4 < n)
    (hv : ∀ y < n, v (y : ZMod n) = (Finset.univ.filter fun s => D s = y).card) :
    reading n v = [D 1 - D 0, D 2 - D 1, D 3 - D 2, D 4 - D 3, n - D 4] := by
  have hoff : offsets n v = [D 0, D 1, D 2, D 3, D 4] := by
    unfold offsets
    rw [← rv_flat_eq n [D 0, D 1, D 2, D 3, D 4] (by simp; omega) (by simp; omega)]
    apply List.flatMap_congr
    intro x hx
    rw [List.mem_range] at hx
    rw [hv x hx, Finset.card_filter, Fin.sum_univ_five]
    simp only [List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> simp_all
  simp [reading, hoff]

open MobilityMatters.Assemble.GraphRobots in
/-- Forward partial sums from `j`. -/
def rvE (g : Fin 5 → ℕ) (j s : Fin 5) : ℕ := ∑ t : Fin 5, if t < s then g (j + t) else 0

open MobilityMatters.Assemble.GraphRobots in
/-- Backward partial sums from `e`. -/
def rvF (g : Fin 5 → ℕ) (e s : Fin 5) : ℕ := ∑ t : Fin 5, if t < s then g (e - 1 - t) else 0

open MobilityMatters.Assemble.GraphRobots in
/-- If the gap tuple sums to the ring size `n`, then the sum of the five gaps, cast to
`ZMod n`, is `0`. -/
theorem rv_hz {n : ℕ} (g : Fin 5 → ℕ) (hs : ∑ k, g k = n) :
    ((g 0 : ZMod n) + g 1 + g 2 + g 3 + g 4) = 0 := by
  have := congrArg (Nat.cast : ℕ → ZMod n) hs
  simp only [Fin.sum_univ_five, Nat.cast_add] at this
  rw [this]; exact ZMod.natCast_self n

open MobilityMatters.Assemble.GraphRobots in
/-- Prefix sums split in `ZMod n`: the prefix up to `j + s` is the prefix up to `j`
plus the forward partial sum `rvE g j s`, using that the gaps sum to `n` (`hs`). -/
theorem rv_pre_add {n : ℕ} (g : Fin 5 → ℕ) (hs : ∑ k, g k = n) (j s : Fin 5) :
    (pre g (j + s) : ZMod n) = pre g j + rvE g j s := by
  have hz := rv_hz g hs
  fin_cases j <;> fin_cases s <;> simp [pre, rvE, Fin.sum_univ_five] <;>
    first | linear_combination hz | linear_combination -hz | linear_combination (0 : ZMod n) * hz

open MobilityMatters.Assemble.GraphRobots in
/-- The backward analogue of `rv_pre_add`: in `ZMod n`, the prefix up to `e - s` plus
the backward partial sum `rvF g e s` is the prefix up to `e`, using `hs`. -/
theorem rv_pre_sub {n : ℕ} (g : Fin 5 → ℕ) (hs : ∑ k, g k = n) (e s : Fin 5) :
    (pre g (e - s) : ZMod n) + rvF g e s = pre g e := by
  have hz := rv_hz g hs
  fin_cases e <;> fin_cases s <;>
    simp only [pre, rvF, Fin.sum_univ_five, Fin.reduceSub, Fin.reduceLT, Fin.isValue,
      Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] <;> simp <;>
    first | linear_combination hz | linear_combination -hz | linear_combination (0 : ZMod n) * hz

open MobilityMatters.Assemble.GraphRobots in
/-- Unless all five cyclic gaps are `0` (`hne`), the gap before `blockStart g k` is
nonzero, and `k` is reached from `blockStart g k` by some number `m` of steps whose
gaps are all `0` (`rvE g (blockStart g k) m = 0`), so `k` lies in that block. -/
theorem rv_blockStart (g : Fin 5 → ℕ) (k : Fin 5)
    (hne : ¬ (g k = 0 ∧ g (k - 1) = 0 ∧ g (k - 2) = 0 ∧ g (k - 3) = 0 ∧ g (k - 4) = 0)) :
    g (blockStart g k - 1) ≠ 0 ∧ ∃ m, blockStart g k + m = k ∧ rvE g (blockStart g k) m = 0 := by
  unfold blockStart
  split_ifs with h1 h2 h3 h4
  · exact ⟨h1, 0, by simp, by simp [rvE]⟩
  · push Not at h1
    refine ⟨by rwa [show k - 1 - 1 = k - 2 by fin_cases k <;> rfl], 1, by fin_cases k <;> rfl, ?_⟩
    simp [rvE, h1]
  · push Not at h1 h2
    refine ⟨by rwa [show k - 2 - 1 = k - 3 by fin_cases k <;> rfl], 2, by fin_cases k <;> rfl, ?_⟩
    simp [rvE, Fin.sum_univ_five, show k - 2 + 1 = k - 1 by fin_cases k <;> rfl, h1, h2]
  · push Not at h1 h2 h3
    refine ⟨by rwa [show k - 3 - 1 = k - 4 by fin_cases k <;> rfl], 3, by fin_cases k <;> rfl, ?_⟩
    simp [rvE, Fin.sum_univ_five, show k - 3 + 1 = k - 2 by fin_cases k <;> rfl, show k - 3 + 2 = k - 1 by fin_cases k <;> rfl,
      h1, h2, h3]
  · push Not at h1 h2 h3 h4
    refine ⟨?_, 4, by fin_cases k <;> rfl, ?_⟩
    · rw [show k - 4 - 1 = k by fin_cases k <;> rfl]; intro h0; exact hne ⟨h0, h1, h2, h3, h4⟩
    simp [rvE, Fin.sum_univ_five, show k - 4 + 1 = k - 3 by fin_cases k <;> rfl, show k - 4 + 2 = k - 2 by fin_cases k <;> rfl,
      show k - 4 + 3 = k - 1 by fin_cases k <;> rfl, h1, h2, h3, h4]

open MobilityMatters.Assemble.GraphRobots in
/-- Unless all five cyclic gaps are `0` (`hne`), the gap at `blockEnd g k` is nonzero,
and `k + m = blockEnd g k` for some `m` with all intermediate gaps `0`
(`rvE g k m = 0`), so `blockEnd g k` is the last index of `k`'s block. -/
theorem rv_blockEnd (g : Fin 5 → ℕ) (k : Fin 5)
    (hne : ¬ (g k = 0 ∧ g (k + 1) = 0 ∧ g (k + 2) = 0 ∧ g (k + 3) = 0 ∧ g (k + 4) = 0)) :
    g (blockEnd g k) ≠ 0 ∧ ∃ m, k + m = blockEnd g k ∧ rvE g k m = 0 := by
  unfold blockEnd
  split_ifs with h1 h2 h3 h4
  · exact ⟨h1, 0, by simp, by simp [rvE]⟩
  · push Not at h1
    exact ⟨h2, 1, rfl, by simp [rvE, h1]⟩
  · push Not at h1 h2
    exact ⟨h3, 2, rfl, by simp [rvE, Fin.sum_univ_five, h1, h2]⟩
  · push Not at h1 h2 h3
    exact ⟨h4, 3, rfl, by simp [rvE, Fin.sum_univ_five, h1, h2, h3]⟩
  · push Not at h1 h2 h3 h4
    refine ⟨?_, 4, rfl, by simp [rvE, Fin.sum_univ_five, h1, h2, h3, h4]⟩
    intro h0; exact hne ⟨h1, h2, h3, h4, h0⟩

open MobilityMatters.Assemble.GraphRobots in
/-- The reading of robot `i` in the configuration `c` placed from base `p` and gap tuple
`g` (summing to `n`, with `5 < n`) under the labelling `σ` is the gap tuple rotated to
the start of `i`'s block for a forward look, and to the end of its block for a backward
look. -/
theorem reading_view {n : ℕ} (hn : 5 < n) (p : ZMod n) (g : Fin 5 → ℕ) (hs : ∑ k, g k = n)
    (σ : Equiv.Perm (Fin 5)) (c : Fin 5 → ZMod n) (hc : ∀ i, c i = place n p g (σ i))
    (i : Fin 5) :
    reading n (view n c i true) = fwdReading g (σ i) ∧
      reading n (view n c i false) = bwdReading g (σ i) := by
  set k := σ i with hk
  rw [Fin.sum_univ_five] at hs
  have hz0 : ∀ k' : Fin 5,
      ¬ (g k' = 0 ∧ g (k' - 1) = 0 ∧ g (k' - 2) = 0 ∧ g (k' - 3) = 0 ∧ g (k' - 4) = 0) := by
    rintro k' ⟨h0, h1, h2, h3, h4⟩
    fin_cases k' <;>
      simp only [Fin.reduceSub, Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at * <;>
      omega
  have hz1 : ∀ k' : Fin 5,
      ¬ (g k' = 0 ∧ g (k' + 1) = 0 ∧ g (k' + 2) = 0 ∧ g (k' + 3) = 0 ∧ g (k' + 4) = 0) := by
    rintro k' ⟨h0, h1, h2, h3, h4⟩
    fin_cases k' <;>
      simp only [Fin.reduceAdd, Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at * <;>
      omega
  have hs' : ∑ t, g t = n := by rw [Fin.sum_univ_five]; exact hs
  constructor
  · obtain ⟨hj, m, hm, hE⟩ := rv_blockStart g k (hz0 k)
    set j := blockStart g k with hjdef
    have hpk : (pre g k : ZMod n) = pre g j := by rw [← hm, rv_pre_add g hs', hE]; simp
    have htot : ∑ t, g (j + t) = ∑ t, g t := Equiv.sum_comp (Equiv.addLeft j) g
    rw [hs', Fin.sum_univ_five] at htot
    simp only [add_zero] at htot
    have hj4 : g (j + 4) ≠ 0 := by
      rwa [show ∀ x : Fin 5, x + 4 = x - 1 by decide]
    have e0 : rvE g j 0 = 0 := by simp [rvE]
    have e1 : rvE g j 1 = g j := by simp [rvE]
    have e2 : rvE g j 2 = g j + g (j + 1) := by simp [rvE, Fin.sum_univ_five]
    have e3 : rvE g j 3 = g j + g (j + 1) + g (j + 2) := by simp [rvE, Fin.sum_univ_five]
    have e4 : rvE g j 4 = g j + g (j + 1) + g (j + 2) + g (j + 3) := by
      simp [rvE, Fin.sum_univ_five]
    have hlt : ∀ s, rvE g j s < n := by
      intro s; fin_cases s <;> simp [e0, e1, e2, e3, e4] <;> omega
    rw [rv_reading_of n _ (rvE g j) (by omega) (by omega) (by omega) (by omega) (hlt 4)]
    · show _ = [g j, g (j + 1), g (j + 2), g (j + 3), g (j + 4)]
      simp only [e0, e1, e2, e3, e4, List.cons.injEq, and_true]
      omega
    · intro y hy
      simp only [view, ringSign, ringCount, one_mul]
      apply Finset.card_equiv (σ.trans (Equiv.subRight j))
      intro a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply,
        Equiv.subRight_apply, hc, place]
      obtain ⟨s, hsa⟩ : ∃ s, σ a = j + s := ⟨σ a - j, by abel⟩
      rw [hsa, add_sub_cancel_left, rv_pre_add g hs', hpk]
      constructor
      · intro h
        have h' : ((rvE g j s : ℕ) : ZMod n) = (y : ZMod n) := by linear_combination h
        rw [ZMod.natCast_eq_natCast_iff'] at h'
        rwa [Nat.mod_eq_of_lt (hlt s), Nat.mod_eq_of_lt hy] at h'
      · intro h; rw [h]; ring
  · obtain ⟨he, m, hm, hE⟩ := rv_blockEnd g k (hz1 k)
    set e := blockEnd g k with hedef
    have hpk : (pre g e : ZMod n) = pre g k := by rw [← hm, rv_pre_add g hs', hE]; simp
    have htot : ∑ t, g (e - t) = ∑ t, g t := Equiv.sum_comp (Equiv.subLeft e) g
    rw [hs', Fin.sum_univ_five] at htot
    simp only [sub_zero] at htot
    have f0 : rvF g e 0 = 0 := by simp [rvF]
    have f1 : rvF g e 1 = g (e - 1) := by simp [rvF]
    have f2 : rvF g e 2 = g (e - 1) + g (e - 2) := by simp [rvF, Fin.sum_univ_five, sub_sub]
    have f3 : rvF g e 3 = g (e - 1) + g (e - 2) + g (e - 3) := by
      simp [rvF, Fin.sum_univ_five, sub_sub]
    have f4 : rvF g e 4 = g (e - 1) + g (e - 2) + g (e - 3) + g (e - 4) := by
      simp [rvF, Fin.sum_univ_five, sub_sub]
    have hlt : ∀ s, rvF g e s < n := by
      intro s; fin_cases s <;> simp [f0, f1, f2, f3, f4] <;> omega
    rw [rv_reading_of n _ (rvF g e) (by omega) (by omega) (by omega) (by omega) (hlt 4)]
    · show _ = [g (e - 1), g (e - 2), g (e - 3), g (e - 4), g e]
      simp only [f0, f1, f2, f3, f4, List.cons.injEq, and_true]
      omega
    · intro y hy
      simp only [view, ringSign, ringCount, neg_one_mul]
      apply Finset.card_equiv (σ.trans (Equiv.subLeft e))
      intro a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply,
        Equiv.subLeft_apply, hc, place]
      obtain ⟨s, hsa⟩ : ∃ s, σ a = e - s := ⟨e - σ a, by abel⟩
      rw [hsa, sub_sub_cancel, eq_sub_of_add_eq (rv_pre_sub g hs' e s), ← hpk]
      constructor
      · intro h
        have h' : ((rvF g e s : ℕ) : ZMod n) = (y : ZMod n) := by linear_combination -h
        rw [ZMod.natCast_eq_natCast_iff'] at h'
        rwa [Nat.mod_eq_of_lt (hlt s), Nat.mod_eq_of_lt hy] at h'
      · intro h; rw [h]; ring

open MobilityMatters.Assemble.GraphRobots in
/-- If each new gap differs from the old by the displacement difference
`m (k + 1) - m k` (as integers), then prefix sums shift by the displacement at the
endpoint: `pre g' k + m 0 = pre g k + m k`. -/
theorem pre_shift (g g' : Fin 5 → ℕ) (m : Fin 5 → ℤ)
    (hg' : ∀ k, (g' k : ℤ) = g k + m (k + 1) - m k) (k : Fin 5) :
    (pre g' k : ℤ) + m 0 = pre g k + m k := by
  have h0 := hg' 0; have h1 := hg' 1; have h2 := hg' 2; have h3 := hg' 3
  have e1 : ((0 : Fin 5) + 1) = 1 := rfl
  have e2 : ((1 : Fin 5) + 1) = 2 := rfl
  have e3 : ((2 : Fin 5) + 1) = 3 := rfl
  have e4 : ((3 : Fin 5) + 1) = 4 := rfl
  rw [e1] at h0; rw [e2] at h1; rw [e3] at h2; rw [e4] at h3
  fin_cases k <;> simp [pre, Fin.sum_univ_five] <;> push_cast <;> omega

open MobilityMatters.Assemble.GraphRobots in
/-- The placement analogue of `pre_shift`: shifting the base by `m 0` and replacing
`g` by `g'` as in `hg'` moves every robot `k` by exactly `m k` in `ZMod n`. -/
theorem place_shift {n : ℕ} (p : ZMod n) (g g' : Fin 5 → ℕ) (m : Fin 5 → ℤ)
    (hg' : ∀ k, (g' k : ℤ) = g k + m (k + 1) - m k) (k : Fin 5) :
    place n (p + ((m 0 : ℤ) : ZMod n)) g' k = place n p g k + ((m k : ℤ) : ZMod n) := by
  have h := congrArg (Int.cast : ℤ → ZMod n) (pre_shift g g' m hg' k)
  push_cast at h
  simp only [place]
  linear_combination h

open MobilityMatters.Assemble.GraphRobots in
/-- Negating the observation coordinate reverses the looking direction: the view at `-x`
with direction `b` is the view at `x` with direction `!b`. -/
theorem view_neg (n : ℕ) (c : Fin 5 → ZMod n) (i : Fin 5) (b : Bool) :
    (fun x => view n c i b (-x)) = view n c i (!b) := by
  funext x
  cases b <;> simp [view, ringSign]

open MobilityMatters.Assemble.GraphRobots in
/-- One activated robot either stays, or moves one step forward (`c i + 1`) when its
forward reading is `enabled`, or one step backward (`c i - 1`) when its backward
reading is `enabled`. The orientation `b` does not appear in the conclusion: `view_neg`
identifies the two orientations with the forward and backward readings. -/
theorem move_cases (n : ℕ) (c : Fin 5 → ZMod n) (i : Fin 5) (b : Bool) :
    moveOf n c i b = c i ∨
      (moveOf n c i b = c i + 1 ∧ enabled (reading n (view n c i true)) = true) ∨
      (moveOf n c i b = c i - 1 ∧ enabled (reading n (view n c i false)) = true) := by
  have hv := view_neg n c i b
  cases b with
  | true =>
    unfold moveOf rule
    simp only [hv]
    split_ifs with h1 h2 <;> simp_all [ringSign]
  | false =>
    unfold moveOf rule
    simp only [hv]
    split_ifs with h1 h2 <;> simp_all [ringSign, sub_eq_add_neg]

open MobilityMatters.Assemble.GraphRobots in
/-- Lift an atomic round `Step n c c'` on the placed configuration `c i = place n p g (σ i)`
to a gap displacement. The conclusion supplies `m` indexed by gap position (`σ i` for robot `i`),
with `Allowed g m` — each `m k` is `0`, or `±1` only when the corresponding forward or
backward reading of `g` at `k` is enabled — and `c' i = c i + m (σ i)` in `ZMod n`. The
hypotheses `hn` and `hs` (the gaps sum to `n`) make the reading of a placed robot the
rotated gap tuple (`reading_view`). -/
theorem step_lift {n : ℕ} (hn : 5 < n) (p : ZMod n) (g : Fin 5 → ℕ) (hs : ∑ k, g k = n)
    (σ : Equiv.Perm (Fin 5)) (c c' : Fin 5 → ZMod n) (hc : ∀ i, c i = place n p g (σ i))
    (hstep : Step n c c') :
    ∃ m : Fin 5 → ℤ, Allowed g m ∧ ∀ i, c' i = c i + ((m (σ i) : ℤ) : ZMod n) := by
  have key : ∀ k, ∃ z : ℤ, (z = 0 ∨ (z = 1 ∧ enabled (fwdReading g k) = true) ∨
      (z = -1 ∧ enabled (bwdReading g k) = true)) ∧
      c' (σ.symm k) = c (σ.symm k) + ((z : ℤ) : ZMod n) := by
    intro k
    obtain ⟨hf, hb⟩ := reading_view hn p g hs σ c hc (σ.symm k)
    simp only [Equiv.apply_symm_apply] at hf hb
    rcases hstep (σ.symm k) with h | ⟨b, h⟩
    · exact ⟨0, Or.inl rfl, by simp [h]⟩
    · rcases move_cases n c (σ.symm k) b with h' | ⟨h', he⟩ | ⟨h', he⟩
      · exact ⟨0, Or.inl rfl, by simp [h, h']⟩
      · exact ⟨1, Or.inr (Or.inl ⟨rfl, hf ▸ he⟩), by simp [h, h']⟩
      · exact ⟨-1, Or.inr (Or.inr ⟨rfl, hb ▸ he⟩), by simp [h, h', sub_eq_add_neg]⟩
  choose m hm hc' using key
  exact ⟨m, hm, fun i => by simpa using hc' (σ i)⟩

open MobilityMatters.Assemble.GraphRobots in
/-- A placed configuration whose positions are all distinct (`hinj`) has no zero gap: a
zero gap `g k = 0` would place two consecutive indices at the same node, contradicting
injectivity. The hypothesis `_hn` is unused; `hs` is used only for the wraparound gap `g 4`.
Hence `zeros g = 0`, i.e. the configuration is tower-free. -/
theorem zeros_eq_zero_of_injective {n : ℕ} (_hn : 5 < n) (p : ZMod n) (g : Fin 5 → ℕ)
    (hs : ∑ k, g k = n) (hinj : Function.Injective (place n p g)) : zeros g = 0 := by
  unfold zeros
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ hk
  simp only [Fin.sum_univ_five] at hs
  fin_cases k
  · exact absurd (hinj (a₁ := 0) (a₂ := 1) (by simp [place, pre, Fin.sum_univ_five]; simp_all))
      (by decide)
  · exact absurd (hinj (a₁ := 1) (a₂ := 2) (by simp [place, pre, Fin.sum_univ_five]; simp_all))
      (by decide)
  · exact absurd (hinj (a₁ := 2) (a₂ := 3) (by simp [place, pre, Fin.sum_univ_five]; simp_all))
      (by decide)
  · exact absurd (hinj (a₁ := 3) (a₂ := 4) (by simp [place, pre, Fin.sum_univ_five]; simp_all))
      (by decide)
  · refine absurd (hinj (a₁ := 4) (a₂ := 0) ?_) (by decide)
    simp only [place, pre, Fin.sum_univ_five]
    simp at hk ⊢
    have : g 0 + g 1 + g 2 + g 3 = n := by simp_all
    have h2 : ((g 0 : ZMod n) + g 1 + g 2 + g 3) = ((n : ℕ) : ZMod n) := by
      rw [← this]; push_cast; ring
    rw [h2, ZMod.natCast_self]

open MobilityMatters.Assemble.GraphRobots in
/-- Every configuration `c` on a ring with `5 < n` is a placed configuration: sorting the
offsets `c i - c 0` gives a base `p = c 0`, a cyclic gap tuple `g` of consecutive differences
ending in `n - e 4`, and a labelling `σ` (the inverse sorting permutation) with `∑ g = n`
and `c i = place n p g (σ i)`. -/
theorem exists_place {n : ℕ} (hn : 5 < n) (c : Fin 5 → ZMod n) :
    ∃ (p : ZMod n) (g : Fin 5 → ℕ) (σ : Equiv.Perm (Fin 5)),
      ∑ k, g k = n ∧ ∀ i, c i = place n p g (σ i) := by
  have : NeZero n := ⟨by omega⟩
  set d : Fin 5 → ℕ := fun i => (c i - c 0).val with hd
  set τ := Tuple.sort d
  have hmono : Monotone (d ∘ τ) := Tuple.monotone_sort d
  set e := d ∘ τ with he
  have hlt : ∀ k, e k < n := fun k => ZMod.val_lt _
  have h01 : e 0 ≤ e 1 := hmono (by decide)
  have h12 : e 1 ≤ e 2 := hmono (by decide)
  have h23 : e 2 ≤ e 3 := hmono (by decide)
  have h34 : e 3 ≤ e 4 := hmono (by decide)
  have he0 : e 0 = 0 := by
    have : e 0 ≤ e (τ.symm 0) := hmono (Fin.zero_le _)
    have h2 : e (τ.symm 0) = 0 := by simp [he, hd]
    omega
  have h4 := hlt 4
  refine ⟨c 0, ![e 1 - e 0, e 2 - e 1, e 3 - e 2, e 4 - e 3, n - e 4], τ.symm, ?_, fun i => ?_⟩
  · simp [Fin.sum_univ_five]; omega
  · have hpre : ∀ k, pre ![e 1 - e 0, e 2 - e 1, e 3 - e 2, e 4 - e 3, n - e 4] k = e k := by
      intro k
      fin_cases k <;> simp [pre, Fin.sum_univ_five] <;> omega
    simp only [place, hpre]
    have : e (τ.symm i) = d i := by simp [he]
    rw [this, hd]
    simp

open MobilityMatters.Assemble.GraphRobots in
/-- The numerical facts a forward reading `[t0, t1, t2, t3, t4]` must satisfy for the
displacement `+1` in `RobF`: the first gap is no larger than the last (`t0 ≤ t4`), is
positive, and the small first-gap cases `t0 = 1` and `t0 = 2` impose the extra patterns
recorded in the implications. This is the condition extracted from `enabled` by `en_facts`. -/
def Facts (t0 t1 t2 t3 t4 : ℕ) : Prop :=
  t0 ≤ t4 ∧ 1 ≤ t0 ∧ (t0 = 1 → t1 = 1 ∧ 2 ≤ t2 ∧ t3 = 1) ∧
  (t0 = 2 → t1 = 1 ∨ t1 < t4 ∨ (2 ≤ t1 ∧ t2 = 1 ∧ t3 = 1 ∧ t4 = t1))

open MobilityMatters.Assemble.GraphRobots in
/-- A single displacement `m` is allowed when the forward condition `f` holds for `m = 1`
or the backward condition `b` holds for `m = -1`; `m = 0` is always allowed. In use, `f`
and `b` are `Facts` of the forward and backward readings at the same gap index. -/
def RobF (m : ℤ) (f b : Prop) : Prop := m = 0 ∨ (m = 1 ∧ f) ∨ (m = -1 ∧ b)

open MobilityMatters.Assemble.GraphRobots in
structure H5 (a0 a1 a2 a3 a4 : ℕ) (m0 m1 m2 m3 m4 : ℤ) : Prop where
  p0 : 1 ≤ a0
  p1 : 1 ≤ a1
  p2 : 1 ≤ a2
  p3 : 1 ≤ a3
  p4 : 1 ≤ a4
  r0 : RobF m0 (Facts a0 a1 a2 a3 a4) (Facts a4 a3 a2 a1 a0)
  r1 : RobF m1 (Facts a1 a2 a3 a4 a0) (Facts a0 a4 a3 a2 a1)
  r2 : RobF m2 (Facts a2 a3 a4 a0 a1) (Facts a1 a0 a4 a3 a2)
  r3 : RobF m3 (Facts a3 a4 a0 a1 a2) (Facts a2 a1 a0 a4 a3)
  r4 : RobF m4 (Facts a4 a0 a1 a2 a3) (Facts a3 a2 a1 a0 a4)

open MobilityMatters.Assemble.GraphRobots in
/-- `H5` is cyclically symmetric: rotating the gap tuple `(a0, ..., a4)` and the
displacements `(m0, ..., m4)` by one position preserves the positivity bounds `p0`-`p4`
and the five `RobF` conditions `r0`-`r4` (each `r k` moves to the next slot). -/
theorem H5.rot {a0 a1 a2 a3 a4 : ℕ} {m0 m1 m2 m3 m4 : ℤ} (h : H5 a0 a1 a2 a3 a4 m0 m1 m2 m3 m4) :
    H5 a1 a2 a3 a4 a0 m1 m2 m3 m4 m0 :=
  ⟨h.p1, h.p2, h.p3, h.p4, h.p0, h.r1, h.r2, h.r3, h.r4, h.r0⟩

open MobilityMatters.Assemble.GraphRobots in
/-- In a configuration `H5`, the updated first gap `(a0 : ℤ) + m1 - m0` is nonnegative:
the displacement of the next gap and the displacement of the first gap are each in
`{-1, 0, 1}` and constrained by `RobF`, and `1 ≤ a0`. This is the nonnegativity needed
for the shifted tuple to remain a gap tuple. -/
theorem H5.nonneg0 {a0 a1 a2 a3 a4 : ℕ} {m0 m1 m2 m3 m4 : ℤ}
    (h : H5 a0 a1 a2 a3 a4 m0 m1 m2 m3 m4) : 0 ≤ (a0 : ℤ) + m1 - m0 := by
  obtain ⟨p0, p1, p2, p3, p4, r0, r1, -, -, -⟩ := h
  unfold RobF Facts at *
  omega

open MobilityMatters.Assemble.GraphRobots in
/-- The first and third updated gaps cannot both vanish in an `H5` configuration:
`(a0 : ℤ) + m1 - m0 = 0` and `(a2 : ℤ) + m3 - m2 = 0` are incompatible with the
positivity bounds and the `RobF` conditions. -/
theorem H5.na0 {a0 a1 a2 a3 a4 : ℕ} {m0 m1 m2 m3 m4 : ℤ}
    (h : H5 a0 a1 a2 a3 a4 m0 m1 m2 m3 m4) :
    ¬ ((a0 : ℤ) + m1 - m0 = 0 ∧ (a2 : ℤ) + m3 - m2 = 0) := by
  obtain ⟨p0, p1, p2, p3, p4, r0, r1, r2, r3, -⟩ := h
  unfold RobF Facts at *
  omega

open MobilityMatters.Assemble.GraphRobots in
/-- A `RobF` displacement contributes a nonnegative product term: if `m` is allowed
from the forward facts on `(x0, ..., x4)` or the backward facts on `(y0, ..., y4)`, and the
two readings share the end gaps (`hx : x0 = y4`, `hy : y0 = x4`), then
`m * ((x4 : ℤ) - x0) ≥ 0`. The `+1` case uses `x0 ≤ x4` from `Facts`; the `-1` case uses
the corresponding bound in the backward `Facts`. -/
theorem robF_prod {m : ℤ} {x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : ℕ}
    (r : RobF m (Facts x0 x1 x2 x3 x4) (Facts y0 y1 y2 y3 y4)) (hx : x0 = y4) (hy : y0 = x4) :
    0 ≤ m * ((x4 : ℤ) - x0) := by
  rcases r with h | ⟨h, f⟩ | ⟨h, f⟩ <;> subst h
  · simp
  · unfold Facts at f; simp; omega
  · unfold Facts at f; subst hx hy; simp; omega

open MobilityMatters.Assemble.GraphRobots in
/-- The potential `∑ a i ^ 2` strictly increases after one round in the tower-free phase.
Given `H5` for the gaps and displacements, `hne` (not all displacements zero, i.e. some
robot moves) and `heq` (the gaps are not all equal — the rotation case excluded via
`gcd(n, 5) = 1` at the call site), the sum of the squares of the updated gaps
`a i + m (i+1) - m i` exceeds `∑ a i ^ 2`. Equivalently, `phi` strictly drops in this phase. -/
theorem H5.sq {a0 a1 a2 a3 a4 : ℕ} {m0 m1 m2 m3 m4 : ℤ}
    (h : H5 a0 a1 a2 a3 a4 m0 m1 m2 m3 m4)
    (hne : ¬ (m0 = 0 ∧ m1 = 0 ∧ m2 = 0 ∧ m3 = 0 ∧ m4 = 0))
    (heq : ¬ (a0 = a1 ∧ a1 = a2 ∧ a2 = a3 ∧ a3 = a4)) :
    (a0 : ℤ) ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 <
      ((a0 : ℤ) + m1 - m0) ^ 2 + ((a1 : ℤ) + m2 - m1) ^ 2 + ((a2 : ℤ) + m3 - m2) ^ 2 +
        ((a3 : ℤ) + m4 - m3) ^ 2 + ((a4 : ℤ) + m0 - m4) ^ 2 := by
  have P0 := robF_prod h.r0 rfl rfl
  have P1 := robF_prod h.r1 rfl rfl
  have P2 := robF_prod h.r2 rfl rfl
  have P3 := robF_prod h.r3 rfl rfl
  have P4 := robF_prod h.r4 rfl rfl
  have hid : ((a0 : ℤ) + m1 - m0) ^ 2 + ((a1 : ℤ) + m2 - m1) ^ 2 + ((a2 : ℤ) + m3 - m2) ^ 2 +
        ((a3 : ℤ) + m4 - m3) ^ 2 + ((a4 : ℤ) + m0 - m4) ^ 2 -
      ((a0 : ℤ) ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) =
      2 * (m0 * ((a4 : ℤ) - a0) + m1 * ((a0 : ℤ) - a1) + m2 * ((a1 : ℤ) - a2) +
        m3 * ((a2 : ℤ) - a3) + m4 * ((a3 : ℤ) - a4)) +
      ((m1 - m0) ^ 2 + (m2 - m1) ^ 2 + (m3 - m2) ^ 2 + (m4 - m3) ^ 2 + (m0 - m4) ^ 2) := by ring
  by_cases hc : m0 = m1 ∧ m1 = m2 ∧ m2 = m3 ∧ m3 = m4
  · exfalso
    obtain ⟨e1, e2, e3, e4⟩ := hc
    subst e1 e2 e3 e4
    obtain ⟨p0, p1, p2, p3, p4, r0, r1, r2, r3, r4⟩ := h
    unfold RobF Facts at *
    omega
  · have hQ : 1 ≤ (m1 - m0) ^ 2 + (m2 - m1) ^ 2 + (m3 - m2) ^ 2 + (m4 - m3) ^ 2 + (m0 - m4) ^ 2 := by
      have s0 := sq_nonneg (m1 - m0); have s1 := sq_nonneg (m2 - m1)
      have s2 := sq_nonneg (m3 - m2); have s3 := sq_nonneg (m4 - m3)
      have s4 := sq_nonneg (m0 - m4)
      have one : ∀ x : ℤ, x ≠ 0 → 1 ≤ x ^ 2 := fun x hx => by
        rcases lt_or_gt_of_ne hx with h | h <;> nlinarith
      by_cases d1 : m0 = m1
      · by_cases d2 : m1 = m2
        · by_cases d3 : m2 = m3
          · have d4 : m3 ≠ m4 := fun d4 => hc ⟨d1, d2, d3, d4⟩
            have := one (m4 - m3) (sub_ne_zero.mpr (Ne.symm d4)); linarith
          · have := one (m3 - m2) (sub_ne_zero.mpr (Ne.symm d3)); linarith
        · have := one (m2 - m1) (sub_ne_zero.mpr (Ne.symm d2)); linarith
      · have := one (m1 - m0) (sub_ne_zero.mpr (Ne.symm d1)); linarith
    linarith

open MobilityMatters.Assemble.GraphRobots in
/-- An enabled reading satisfies `Facts`: from `enabled [t0, t1, t2, t3, t4] = true`
together with the positivity hypotheses `1 ≤ t1`, `1 ≤ t2`, `1 ≤ t3` (the enabled
disjuncts give `1 ≤ t0` and `t0 ≤ t4`, plus the `t0 = 1` and `t0 = 2` patterns).
The remaining entry `1 ≤ t4` is part of `Facts` only through the implications and the
`t0 ≤ t4` bound, not as a separate hypothesis here. -/
theorem en_facts {t0 t1 t2 t3 t4 : ℕ} (h1 : 1 ≤ t1) (h2 : 1 ≤ t2) (h3 : 1 ≤ t3)
    (h : enabled [t0, t1, t2, t3, t4] = true) : Facts t0 t1 t2 t3 t4 := by
  simp [enabled] at h
  unfold Facts
  omega

open MobilityMatters.Assemble.GraphRobots in
theorem nz_of_zeros {g : Fin 5 → ℕ} (hz : zeros g = 0) (k : Fin 5) : g k ≠ 0 := by
  unfold zeros at hz
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
  exact hz (Finset.mem_univ k)

open MobilityMatters.Assemble.GraphRobots in
theorem robF_of {g : Fin 5 → ℕ} {m : Fin 5 → ℤ} (hnz : ∀ k, g k ≠ 0) (hm : Allowed g m)
    (k : Fin 5) :
    RobF (m k) (Facts (g k) (g (k + 1)) (g (k + 2)) (g (k + 3)) (g (k + 4)))
      (Facts (g (k - 1)) (g (k - 2)) (g (k - 3)) (g (k - 4)) (g k)) := by
  have hp : ∀ j, 1 ≤ g j := fun j => Nat.one_le_iff_ne_zero.mpr (hnz j)
  have hf : fwdReading g k = [g k, g (k + 1), g (k + 2), g (k + 3), g (k + 4)] := by
    simp [fwdReading, blockStart, hnz]
  have hb : bwdReading g k = [g (k - 1), g (k - 2), g (k - 3), g (k - 4), g k] := by
    simp [bwdReading, blockEnd, hnz]
  rcases hm k with h | ⟨h, e⟩ | ⟨h, e⟩
  · exact Or.inl h
  · rw [hf] at e; exact Or.inr (Or.inl ⟨h, en_facts (hp _) (hp _) (hp _) e⟩)
  · rw [hb] at e; exact Or.inr (Or.inr ⟨h, en_facts (hp _) (hp _) (hp _) e⟩)

open MobilityMatters.Assemble.GraphRobots in
theorem inv_of_na (g : Fin 5 → ℕ) (h : ∀ k, ¬ (g k = 0 ∧ g (k + 2) = 0)) : Inv g := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have e0 : ((0 : Fin 5) + 2) = 2 := rfl
  have e1 : ((1 : Fin 5) + 2) = 3 := rfl
  have e2 : ((2 : Fin 5) + 2) = 4 := rfl
  have e3 : ((3 : Fin 5) + 2) = 0 := rfl
  have e4 : ((4 : Fin 5) + 2) = 1 := rfl
  rw [e0] at h0; rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
  unfold Inv zeros
  rw [Finset.card_filter, Fin.sum_univ_five]
  by_cases z0 : g 0 = 0 <;> by_cases z1 : g 1 = 0 <;> by_cases z2 : g 2 = 0 <;>
    by_cases z3 : g 3 = 0 <;> by_cases z4 : g 4 = 0 <;> simp only [z0, z1, z2, z3, z4] at h0 h1 h2 h3 h4 ⊢ <;>
    simp at h0 h1 h2 h3 h4 ⊢
  all_goals first
    | omega
    | exact ⟨0, z0, z1⟩
    | exact ⟨1, z1, z2⟩
    | exact ⟨2, z2, z3⟩
    | exact ⟨3, z3, z4⟩
    | exact ⟨4, z4, z0⟩

open MobilityMatters.Assemble.GraphRobots in
theorem phi4_le (n a b c d : ℕ) (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) (hd : d ≤ n) :
    phi4 n a b c d ≤ 4 * n := by
  unfold phi4; split_ifs <;> omega

open MobilityMatters.Assemble.GraphRobots in
theorem phi_lt_of_zeros_pos {n : ℕ} (g : Fin 5 → ℕ) (hs : ∑ k, g k = n) (hz : zeros g ≠ 0) :
    phi n g < 2 * (n * n + 4 * n + 1) := by
  have hle : ∀ k, g k ≤ n := fun k => by
    rw [← hs]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hpair : ∀ k : Fin 5, g (k + 2) + g (k + 4) ≤ n := by
    intro k; rw [← hs]; simp only [Fin.sum_univ_five]; fin_cases k <;> simp <;> omega
  unfold phi
  rw [ite_eq_right_iff.mpr (fun h => absurd h hz)]
  split_ifs with h1
  · have : ∑ k, (if g k = 0 then phi4 n (g (k + 1)) (g (k + 2)) (g (k + 3)) (g (k + 4)) else 0)
        ≤ ∑ k, (if g k = 0 then 4 * n else 0) := Finset.sum_le_sum fun k _ => by
      split_ifs
      · exact phi4_le _ _ _ _ _ (hle _) (hle _) (hle _) (hle _)
      · exact le_rfl
    have hr : ∑ k, (if g k = 0 then 4 * n else 0) = zeros g * (4 * n) := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; rfl
    rw [hr, h1] at this
    nlinarith
  · have : ∑ k, (if g k = 0 ∧ g (k + 1) = 0 then g (k + 2) + g (k + 4) else 0) ≤ ∑ _k : Fin 5, n :=
      Finset.sum_le_sum fun k _ => by split_ifs; exacts [hpair k, Nat.zero_le _]
    simp at this
    nlinarith

open MobilityMatters.Assemble.GraphRobots in
theorem phase5_step {n : ℕ} (_hn : 5 < n) (hco : Nat.Coprime n 5) (g : Fin 5 → ℕ)
    (hs : ∑ k, g k = n) (hz : zeros g = 0) (m : Fin 5 → ℤ) (hm : Allowed g m) (hne : m ≠ 0) :
    ∃ g' : Fin 5 → ℕ, (∀ k, (g' k : ℤ) = g k + m (k + 1) - m k) ∧ Inv g' ∧
      phi n g' < phi n g := by
  have hnz := nz_of_zeros hz
  have H : H5 (g 0) (g 1) (g 2) (g 3) (g 4) (m 0) (m 1) (m 2) (m 3) (m 4) :=
    ⟨Nat.one_le_iff_ne_zero.mpr (hnz 0), Nat.one_le_iff_ne_zero.mpr (hnz 1),
      Nat.one_le_iff_ne_zero.mpr (hnz 2), Nat.one_le_iff_ne_zero.mpr (hnz 3),
      Nat.one_le_iff_ne_zero.mpr (hnz 4), robF_of hnz hm 0, robF_of hnz hm 1, robF_of hnz hm 2,
      robF_of hnz hm 3, robF_of hnz hm 4⟩
  have H1 := H.rot; have H2 := H1.rot; have H3 := H2.rot; have H4 := H3.rot
  have n0 := H.nonneg0; have n1 := H1.nonneg0; have n2 := H2.nonneg0; have n3 := H3.nonneg0
  have n4 := H4.nonneg0
  set g' : Fin 5 → ℕ := fun k => (g k + m (k + 1) - m k).toNat with hg'def
  have hg' : ∀ k, (g' k : ℤ) = g k + m (k + 1) - m k := by
    intro k; simp only [hg'def]; fin_cases k <;> simp <;> omega
  have c0 := hg' 0; have c1 := hg' 1; have c2 := hg' 2; have c3 := hg' 3; have c4 := hg' 4
  simp only [show ((0 : Fin 5) + 1) = 1 from rfl, show ((1 : Fin 5) + 1) = 2 from rfl,
    show ((2 : Fin 5) + 1) = 3 from rfl, show ((3 : Fin 5) + 1) = 4 from rfl,
    show ((4 : Fin 5) + 1) = 0 from rfl] at c0 c1 c2 c3 c4
  have hs5 := hs; simp only [Fin.sum_univ_five] at hs5
  have hs' : ∑ k, g' k = n := by
    simp only [Fin.sum_univ_five]; omega
  have hphig : 2 * (n * n + 4 * n + 1) ≤ phi n g := by simp [phi, hz]
  refine ⟨g', hg', ?_, ?_⟩
  · apply inv_of_na
    intro k
    fin_cases k
    · have := H.na0; simp; omega
    · have := H1.na0; simp; omega
    · have := H2.na0; simp; omega
    · have := H3.na0; simp; omega
    · have := H4.na0; simp; omega
  · by_cases hz' : zeros g' = 0
    · have hnz' := nz_of_zeros hz'
      have q0 := hnz' 0; have q1 := hnz' 1; have q2 := hnz' 2; have q3 := hnz' 3
      have q4 := hnz' 4
      have hne' : ¬ (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 ∧ m 4 = 0) := by
        rintro ⟨e0, e1, e2, e3, e4⟩
        apply hne; funext k; fin_cases k <;> simp [e0, e1, e2, e3, e4]
      have heq : ¬ (g 0 = g 1 ∧ g 1 = g 2 ∧ g 2 = g 3 ∧ g 3 = g 4) := by
        rintro ⟨e1, e2, e3, e4⟩
        have h5 : n = 5 * g 0 := by omega
        rw [h5] at hco
        have : Nat.gcd (5 * g 0) 5 = 5 := by simp [Nat.gcd_comm]
        rw [Nat.Coprime] at hco
        omega
      have hsq := H.sq hne' heq
      rw [← c0, ← c1, ← c2, ← c3, ← c4] at hsq
      have hsqN : ∑ k, g k ^ 2 < ∑ k, g' k ^ 2 := by
        simp only [Fin.sum_univ_five]; exact_mod_cast hsq
      have hbound : ∑ k, g' k ^ 2 ≤ n * n := by
        rw [← hs']; simp only [Fin.sum_univ_five]; nlinarith [Nat.zero_le (g' 0 * g' 1)]
      simp only [phi, hz, hz', ite_true]
      omega
    · exact lt_of_lt_of_le (phi_lt_of_zeros_pos g' hs' hz') hphig

open MobilityMatters.Assemble.GraphRobots in
theorem zeros_eq5 (g : Fin 5 → ℕ) : zeros g = (if g 0 = 0 then 1 else 0) + (if g 1 = 0 then 1 else 0) +
    (if g 2 = 0 then 1 else 0) + (if g 3 = 0 then 1 else 0) + (if g 4 = 0 then 1 else 0) := by
  rw [zeros, Finset.card_filter, Fin.sum_univ_five]

open MobilityMatters.Assemble.GraphRobots in
theorem fin5_zs1 : (0 : Fin 5) - 1 = 4 := by decide
open MobilityMatters.Assemble.GraphRobots in
theorem fin5_zs2 : (0 : Fin 5) - 2 = 3 := by decide
open MobilityMatters.Assemble.GraphRobots in
theorem fin5_zs3 : (0 : Fin 5) - 3 = 2 := by decide
open MobilityMatters.Assemble.GraphRobots in
theorem fin5_zs4 : (0 : Fin 5) - 4 = 1 := by decide

open MobilityMatters.Assemble.GraphRobots in
theorem zeros_congr5 {g g' : Fin 5 → ℕ} (h : ∀ k, g' k = 0 ↔ g k = 0) : zeros g' = zeros g := by
  simp only [zeros, h]

open MobilityMatters.Assemble.GraphRobots in
theorem phase3_step {n : ℕ} (_hn : 5 < n) (_hco : Nat.Coprime n 5) (g : Fin 5 → ℕ)
    (hs : ∑ k, g k = n) (hz : zeros g = 2) (hadj : ∃ k, g k = 0 ∧ g (k + 1) = 0)
    (m : Fin 5 → ℤ) (hm : Allowed g m) (hne : m ≠ 0) :
    ∃ g' : Fin 5 → ℕ, (∀ k, (g' k : ℤ) = g k + m (k + 1) - m k) ∧ Inv g' ∧
      phi n g' < phi n g := by
  obtain ⟨k0, h0, h1⟩ := hadj
  have gz : ∀ k, g k = 0 ↔ (k = k0 ∨ k = k0 + 1) := by
    intro k; constructor
    · intro hk; by_contra hc; push Not at hc
      have hsub : ({k, k0, k0 + 1} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun k => g k = 0) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [*]
      have h3 := Finset.card_le_card hsub
      rw [← zeros, hz, Finset.card_insert_of_notMem (by simp [hc.1, hc.2]),
        Finset.card_pair (by simp)] at h3
      omega
    · rintro (rfl | rfl) <;> assumption
  clear h0 h1
  have hk : k0 = 0 ∨ k0 = 1 ∨ k0 = 2 ∨ k0 = 3 ∨ k0 = 4 := by fin_cases k0 <;> simp
  rcases hk with rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Fin.isValue, Fin.reduceAdd] at gz
    have G0 := gz 0
    have G1 := gz 1
    have G2 := gz 2
    have G3 := gz 3
    have G4 := gz 4
    simp (config := {decide := true}) only [iff_true, iff_false] at G0 G1 G2 G3 G4
    have M0 := hm 0
    have M1 := hm 1
    have M2 := hm 2
    have M3 := hm 3
    have M4 := hm 4
    simp only [fwdReading, bwdReading, blockStart, blockEnd, Fin.isValue, Fin.reduceSub,
      Fin.reduceAdd, fin5_zs1, fin5_zs2, fin5_zs3, fin5_zs4] at M0 M1 M2 M3 M4
    simp [enabled, G0, G1, G2, G3, G4, -zero_sub, fin5_zs1, fin5_zs2, fin5_zs3, fin5_zs4] at M0 M1 M2 M3 M4
    have hne' : m 0 ≠ 0 ∨ m 1 ≠ 0 ∨ m 2 ≠ 0 ∨ m 3 ≠ 0 ∨ m 4 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hne
      funext k
      fin_cases k <;> simp [hcon]
    have hs5 := hs
    simp only [Fin.sum_univ_five] at hs5
    obtain ⟨g', hg'⟩ : ∃ g' : Fin 5 → ℕ, ∀ k, g' k = (g k + m (k + 1) - m k).toNat :=
      ⟨_, fun _ => rfl⟩
    have E : ∀ k, (g' k : ℤ) = g k + m (k + 1) - m k := by
      intro k; fin_cases k <;> simp [hg'] <;> omega
    have bz : ∀ k, g' k = 0 ↔ g k = 0 := by
      intro k; fin_cases k <;> simp [hg', G0, G1, G2, G3, G4] <;> omega
    have hzz := zeros_congr5 bz
    refine ⟨g', E, ?_, ?_⟩
    · right
      refine ⟨hzz.trans hz, ?_⟩
      simp only [bz, gz]
      decide
    · simp only [phi, hzz, hz]
      simp [Fin.sum_univ_five, bz, G0, G1, G2, G3, G4]
      simp only [hg', Fin.isValue, Fin.reduceAdd]
      omega

open MobilityMatters.Assemble.GraphRobots in
theorem phi4_core (n a b c d : ℕ) (p q r s t : ℤ) (hs0 : s = 0) (ht0 : t = 0)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (hn : a + b + c + d = n)
    (Mp : p = 0 ∨ p = 1 ∧ 2 ≤ b ∧ c = 1 ∧ d = 2 ∨
      p = -1 ∧ (3 ≤ a ∧ d = 1 ∨ 3 ≤ a ∧ 2 ≤ d ∧ d + c = a + b))
    (Mq : q = 0 ∨ q = 1 ∧ 2 ≤ c ∧ 2 ≤ d ∧ a = 1 ∨ q = -1 ∧ 2 ≤ b ∧ 2 ≤ a ∧ d = 1)
    (Mr : r = 0 ∨ r = 1 ∧ (3 ≤ d ∧ a = 1 ∨ 3 ≤ d ∧ 2 ≤ a ∧ a + b = d + c) ∨
      r = -1 ∧ 2 ≤ c ∧ b = 1 ∧ a = 2)
    (hne : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    phi4 n (a + p - t).toNat (b + q - p).toNat (c + r - q).toNat (d + s - r).toNat <
      phi4 n a b c d := by
  subst hs0 ht0
  rcases Mp with rfl | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;>
  rcases Mq with rfl | ⟨rfl, hq⟩ | ⟨rfl, hq⟩ <;>
  rcases Mr with rfl | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ <;>
  first
  | (exfalso; omega)
  | (unfold phi4; split_ifs <;> omega)

open MobilityMatters.Assemble.GraphRobots in
set_option maxHeartbeats 2000000 in
theorem phase4_step {n : ℕ} (_hn : 5 < n) (_hco : Nat.Coprime n 5) (g : Fin 5 → ℕ)
    (hs : ∑ k, g k = n) (hz : zeros g = 1) (m : Fin 5 → ℤ) (hm : Allowed g m) (hne : m ≠ 0) :
    ∃ g' : Fin 5 → ℕ, (∀ k, (g' k : ℤ) = g k + m (k + 1) - m k) ∧ Inv g' ∧
      phi n g' < phi n g := by
  obtain ⟨k0, h0⟩ : ∃ k0, g k0 = 0 := by
    have : 0 < zeros g := by omega
    obtain ⟨k0, hk0⟩ := Finset.card_pos.1 this
    exact ⟨k0, (Finset.mem_filter.1 hk0).2⟩
  have gz : ∀ k, g k = 0 ↔ k = k0 := by
    intro k; constructor
    · intro hk; by_contra hc
      have hsub : ({k, k0} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun k => g k = 0) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [*]
      have h3 := Finset.card_le_card hsub
      rw [← zeros, hz, Finset.card_pair hc] at h3
      omega
    · rintro rfl; assumption
  clear h0
  have hk : k0 = 0 ∨ k0 = 1 ∨ k0 = 2 ∨ k0 = 3 ∨ k0 = 4 := by fin_cases k0 <;> simp
  rcases hk with rfl | rfl | rfl | rfl | rfl
  all_goals
    have G0 := gz 0
    have G1 := gz 1
    have G2 := gz 2
    have G3 := gz 3
    have G4 := gz 4
    simp (config := {decide := true}) only [iff_true, iff_false] at G0 G1 G2 G3 G4
    have M0 := hm 0
    have M1 := hm 1
    have M2 := hm 2
    have M3 := hm 3
    have M4 := hm 4
    simp only [fwdReading, bwdReading, blockStart, blockEnd, Fin.isValue, Fin.reduceSub,
      Fin.reduceAdd, fin5_zs1, fin5_zs2, fin5_zs3, fin5_zs4] at M0 M1 M2 M3 M4
    simp [enabled, G0, G1, G2, G3, G4, -zero_sub, fin5_zs1, fin5_zs2, fin5_zs3, fin5_zs4] at M0 M1 M2 M3 M4
    have hne' : m 0 ≠ 0 ∨ m 1 ≠ 0 ∨ m 2 ≠ 0 ∨ m 3 ≠ 0 ∨ m 4 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hne
      funext k
      fin_cases k <;> simp [hcon]
    have hs5 := hs
    simp only [Fin.sum_univ_five] at hs5
    obtain ⟨g', hg'⟩ : ∃ g' : Fin 5 → ℕ, ∀ k, g' k = (g k + m (k + 1) - m k).toNat :=
      ⟨_, fun _ => rfl⟩
    have E : ∀ k, (g' k : ℤ) = g k + m (k + 1) - m k := by
      intro k; fin_cases k <;> simp [hg'] <;> omega
    have bz : ∀ k, g' k = 0 ↔ g k = 0 := by
      intro k; fin_cases k <;> simp [hg', G0, G1, G2, G3, G4] <;> omega
    have hzz := zeros_congr5 bz
    refine ⟨g', E, ?_, ?_⟩
    · left
      omega
    · simp only [phi, hzz, hz]
      simp [Fin.sum_univ_five, bz, G0, G1, G2, G3, G4]
      simp only [hg', Fin.isValue, Fin.reduceAdd]
      apply phi4_core <;> first | assumption | omega

open MobilityMatters.Assemble.GraphRobots in
theorem gsum_eq {n : ℕ} (g g' : Fin 5 → ℕ) (m : Fin 5 → ℤ) (hs : ∑ k, g k = n)
    (hg' : ∀ k, (g' k : ℤ) = g k + m (k + 1) - m k) : ∑ k, g' k = n := by
  have h0 := hg' 0; have h1 := hg' 1; have h2 := hg' 2; have h3 := hg' 3; have h4 := hg' 4
  simp only [Fin.sum_univ_five] at hs ⊢
  have e : ((4 : Fin 5) + 1) = 0 := rfl
  rw [e] at h4
  have e1 : ((0 : Fin 5) + 1) = 1 := rfl
  have e2 : ((1 : Fin 5) + 1) = 2 := rfl
  have e3 : ((2 : Fin 5) + 1) = 3 := rfl
  have e4 : ((3 : Fin 5) + 1) = 4 := rfl
  rw [e1] at h0; rw [e2] at h1; rw [e3] at h2; rw [e4] at h3
  omega

open MobilityMatters.Assemble.GraphRobots in
theorem next_state {n : ℕ} (hn : 5 < n) (hco : Nat.Coprime n 5) (σ : Equiv.Perm (Fin 5))
    (c c' : Fin 5 → ZMod n) (hstep : Step n c c') (p : ZMod n) (g : Fin 5 → ℕ)
    (hs : ∑ k, g k = n) (hI : Inv g) (hc : ∀ i, c i = place n p g (σ i)) :
    ∃ (p' : ZMod n) (g' : Fin 5 → ℕ), ∑ k, g' k = n ∧ Inv g' ∧
      (∀ i, c' i = place n p' g' (σ i)) ∧ phi n g' ≤ phi n g ∧
      (c' ≠ c → phi n g' < phi n g) := by
  obtain ⟨m, hm, hc'⟩ := step_lift hn p g hs σ c c' hc hstep
  by_cases h0 : m = 0
  · refine ⟨p, g, hs, hI, fun i => by rw [hc' i, hc i, h0]; simp, le_rfl, fun hne => ?_⟩
    exact absurd (funext fun i => by rw [hc' i, h0]; simp) hne
  · have key : ∃ g' : Fin 5 → ℕ, (∀ k, (g' k : ℤ) = g k + m (k + 1) - m k) ∧ Inv g' ∧
        phi n g' < phi n g := by
      rcases hI with hI | ⟨hz, hadj⟩
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hI with hz | hz
        · exact phase5_step hn hco g hs hz m hm h0
        · exact phase4_step hn hco g hs hz m hm h0
      · exact phase3_step hn hco g hs hz hadj m hm h0
    obtain ⟨g', hg', hI', hlt⟩ := key
    refine ⟨p + ((m 0 : ℤ) : ZMod n), g', gsum_eq g g' m hs hg', hI', fun i => ?_, hlt.le,
      fun _ => hlt⟩
    rw [hc' i, hc i, place_shift p g g' m hg']

/-- **Termination**: from a tower-free start, every sequence of atomic rounds of the program is
eventually constant. -/
theorem eventually_constant {n : ℕ} (hn : 5 < n) (hc : Nat.Coprime n 5)
    (c : ℕ → Fin 5 → ZMod n) (h0 : Function.Injective (c 0))
    (hs : ∀ t, Step n (c t) (c (t + 1))) : ∃ T, ∀ t ≥ T, c t = c T := by
  obtain ⟨p0, g0, σ, hsum0, hc0⟩ := exists_place hn (c 0)
  -- walking forward from a good state
  have walk : ∀ t p g, ∑ k, g k = n → Inv g → (∀ i, c t i = place n p g (σ i)) →
      ∀ d, ∃ (p' : ZMod n) (g' : Fin 5 → ℕ), ∑ k, g' k = n ∧ Inv g' ∧
        (∀ i, c (t + d) i = place n p' g' (σ i)) ∧ phi n g' ≤ phi n g ∧
        (c (t + d) ≠ c t → phi n g' < phi n g) := by
    intro t p g hs' hI hct d
    induction d with
    | zero => exact ⟨p, g, hs', hI, hct, le_rfl, fun h => absurd rfl h⟩
    | succ d ih =>
      obtain ⟨p1, g1, hs1, hI1, hc1, hle1, hlt1⟩ := ih
      obtain ⟨p2, g2, hs2, hI2, hc2, hle2, hlt2⟩ :=
        next_state hn hc σ _ _ (hs (t + d)) p1 g1 hs1 hI1 hc1
      refine ⟨p2, g2, hs2, hI2, hc2, hle2.trans hle1, fun hne => ?_⟩
      by_cases he : c (t + d) = c t
      · exact lt_of_lt_of_le (hlt2 (by rw [he]; exact hne)) hle1
      · exact lt_of_le_of_lt hle2 (hlt1 he)
  have main : ∀ N t p g, ∑ k, g k = n → Inv g → (∀ i, c t i = place n p g (σ i)) →
      phi n g = N → ∃ T, ∀ s ≥ T, c s = c T := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro t p g hs' hI hct hN
      by_cases hall : ∀ s ≥ t, c s = c t
      · exact ⟨t, hall⟩
      · push Not at hall
        obtain ⟨s, hst, hne⟩ := hall
        obtain ⟨p', g', hs'', hI', hc', -, hlt⟩ := walk t p g hs' hI hct (s - t)
        rw [Nat.add_sub_cancel' hst] at hc' hlt
        exact ih _ (hN ▸ hlt hne) s p' g' hs'' hI' hc' rfl
  have hinj : Function.Injective (place n p0 g0) := by
    intro a b hab
    have := h0 (a₁ := σ.symm a) (a₂ := σ.symm b) (by simp [hc0, hab])
    simpa using this
  exact main _ 0 p0 g0 hsum0 (Or.inl (by rw [zeros_eq_zero_of_injective hn p0 g0 hsum0 hinj]; omega))
    hc0 rfl

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FiveRobots
