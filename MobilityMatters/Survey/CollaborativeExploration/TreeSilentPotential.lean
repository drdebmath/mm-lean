module

public import MobilityMatters.Survey.CollaborativeExploration.TreeSilentAdversary
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# The potential argument for the continuation choices

Item 5 of the dependency table of `proof/silent-tree-lower-design.md` (§3.4, §4.4): finite
counting over natural numbers, independent of the engine.  For **any** adaptive rank table
`rank : List (Fin b) → Fin k → Equiv.Perm (Fin b)` (a permutation of the `b = 2q` slots for
every prefix and label), the integer potential `Φ = Σ_i 2^(early_i)` can be kept within
`2^j Φ_j ≤ 3^j k` by choosing each next slot greedily (`potential_step`,
`potential_iterate`); at `m = 4s` stages and `s ≥ 8` this forces **every** label to have at
least `s` late stages (`many_late`).  Summing the labels' weights before choosing the slot
replaces the source's union bound; no probability is used.
-/
namespace MobilityMatters.Survey.CollaborativeExploration.TreeSilentPotential

open MobilityMatters.Survey.CollaborativeExploration.TreeSilentAdversary
open scoped BigOperators

/-- **One label's weights over all slots.**  Of the `b = 2q` slots, the `q` slots with value
`≥ q` (late) carry `weight` and the `q` slots below `q` (early) carry `2 * weight`, so the total
over all slots is `3 * q * weight`.  `potential_step` applies it to each label after reindexing
the slots by that label's permutation. -/
theorem balanced_sum {b q : ℕ} (hq : 0 < q) (hb : b = 2*q)
    (weight : ℕ) :
    (∑ c : Fin b, if q ≤ c.val then weight else 2*weight) = 3*q*weight := by
  classical
  have hqb : q < b := by omega
  let x : Fin b := ⟨q, hqb⟩
  have hearly : (Finset.univ.filter fun c : Fin b => ¬q ≤ c.val) = Finset.Iio x := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Nat.not_le]
    change c.val < q ↔ c.val < q
    rfl
  have hc : (Finset.univ.filter fun c : Fin b => ¬q ≤ c.val).card = q := by
    rw [hearly, Fin.card_Iio]
  have hall := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b)))
      (fun c : Fin b => q ≤ c.val)
  have hlate : (Finset.univ.filter fun c : Fin b => q ≤ c.val).card = q := by
    simp only [Finset.card_univ, Fintype.card_fin, hc] at hall
    omega
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, hlate, hc]
  change q * weight + q * (2 * weight) = 3 * q * weight
  ring

/-- **One greedy stage.**  For any permutation `rank i` of the `b = 2q` slots per label and any
weights, some slot `c` keeps the new potential (weight unchanged when `c` is late for label `i`,
doubled when early) within `3/2` of the old one: `2 * new ≤ 3 * Σ weight`.  Summing
`balanced_sum` over the labels gives total `3 q Σ weight` over the `2q` slots, so the minimum
slot is at most the average; this replaces the source's union bound. -/
theorem potential_step {k b q : ℕ} (hq : 0 < q) (hb : b = 2*q)
    (rank : Fin k → Equiv.Perm (Fin b)) (weight : Fin k → ℕ) :
    ∃ c : Fin b,
      2 * (∑ i, if q ≤ (rank i c).val then weight i else 2*weight i)
        ≤ 3 * ∑ i, weight i := by
  classical
  let F : Fin b → ℕ := fun c => ∑ i, if q ≤ (rank i c).val then weight i else 2*weight i
  have hsum : (∑ c, F c) = 3*q*(∑ i, weight i) := by
    dsimp [F]
    rw [Finset.sum_comm]
    calc
      (∑ i, ∑ c, if q ≤ (rank i c).val then weight i else 2*weight i) =
          ∑ i, 3*q*weight i := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Equiv.sum_comp (rank i) (fun c : Fin b => if q ≤ c.val then weight i else 2*weight i)]
            exact balanced_sum hq hb (weight i)
      _ = _ := by rw [Finset.mul_sum]
  by_contra h
  have hh : ∀ c : Fin b, 3 * (∑ i, weight i) < 2 * F c := by
    intro c
    have := not_le.mp (not_exists.mp h c)
    exact this
  have hnonempty : (Finset.univ : Finset (Fin b)).Nonempty := by
    refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hlt := Finset.sum_lt_sum_of_nonempty hnonempty (fun c _ => hh c)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at hlt
  rw [hsum, hb] at hlt
  nlinarith

/-- The number of **early stages** of label `i` along the prefix `p`: the positions `j < p.length`
where label `i`'s rank, given the earlier choices `p.take j`, sends the chosen slot `p[j]` below
`q`. -/
noncomputable def earlyCount {b k : ℕ} [Inhabited (Fin b)] (q : ℕ)
    (rank : List (Fin b) → Fin k → Equiv.Perm (Fin b))
    (p : List (Fin b)) (i : Fin k) : ℕ :=
  ((Finset.range p.length).filter fun j =>
    (rank (p.take j) i (p.getD j default)).val < q).card

/-- The empty prefix has no early stages. -/
theorem earlyCount_nil {b k : ℕ} [Inhabited (Fin b)] (q : ℕ)
    (rank : List (Fin b) → Fin k → Equiv.Perm (Fin b)) (i : Fin k) :
    earlyCount q rank [] i = 0 := by simp [earlyCount]

/-- Appending one slot `c` to the prefix `p` adds one early stage to label `i` exactly when
`rank p i c < q`; the earlier stages are unchanged.  This is the step of `potential_prefix`. -/
theorem earlyCount_append {b k : ℕ} [Inhabited (Fin b)] (q : ℕ)
    (rank : List (Fin b) → Fin k → Equiv.Perm (Fin b))
    (p : List (Fin b)) (c : Fin b) (i : Fin k) :
    earlyCount q rank (p ++ [c]) i =
      earlyCount q rank p i + if (rank p i c).val < q then 1 else 0 := by
  classical
  unfold earlyCount
  simp only [List.length_append, List.length_singleton, Finset.range_add_one,
    Finset.filter_insert]
  have hfilter : (Finset.range p.length).filter (fun j =>
      (rank ((p ++ [c]).take j) i ((p ++ [c]).getD j default)).val < q) =
      (Finset.range p.length).filter (fun j => (rank (p.take j) i (p.getD j default)).val < q) := by
    apply Finset.filter_congr
    intro j hj
    have hj' : j < p.length := Finset.mem_range.mp hj
    rw [List.take_append_of_le_length (Nat.le_of_lt hj'), List.getD_append _ _ _ _ hj']
  rw [hfilter]
  have hn : p.length ∉ (Finset.range p.length).filter (fun j =>
      (rank (p.take j) i (p.getD j default)).val < q) := by simp
  simp only [List.take_append_of_le_length le_rfl, List.take_length,
    List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
  split <;> simp_all [Finset.card_insert_of_notMem]

/-- **The greedy prefix.**  For every length `t` there is a prefix of `t` slots whose potential
`Σ_i 2^(earlyCount i)` satisfies `2^t * Φ ≤ 3^t * k`: induction on `t`, choosing each next slot
by `potential_step` with weights `2^(earlyCount i)` and updating them by `earlyCount_append`. -/
theorem potential_prefix {b k q : ℕ} [Inhabited (Fin b)] (hq : 0 < q) (hb : b = 2*q)
    (rank : List (Fin b) → Fin k → Equiv.Perm (Fin b)) (t : ℕ) :
    ∃ p : List (Fin b), p.length = t ∧
      2^t * (∑ i, 2^(earlyCount q rank p i)) ≤ 3^t * k := by
  induction t with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    simp [earlyCount_nil]
  | succ t ih =>
    obtain ⟨p, hp, hpot⟩ := ih
    let weight : Fin k → ℕ := fun i => 2^(earlyCount q rank p i)
    obtain ⟨c, hc⟩ := potential_step hq hb (rank p) weight
    refine ⟨p ++ [c], by simp [hp], ?_⟩
    have hsum : (∑ i, 2^(earlyCount q rank (p ++ [c]) i)) =
        ∑ i, if q ≤ (rank p i c).val then weight i else 2*weight i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [earlyCount_append]
      by_cases h : q ≤ (rank p i c).val
      · simp [h, Nat.not_lt.mpr h, weight]
      · have h' : (rank p i c).val < q := Nat.lt_of_not_ge h
        simp [h, h', weight, pow_succ, Nat.mul_comm]
    rw [hsum]
    calc
      2 ^ (t + 1) * (∑ i, if q ≤ (rank p i c).val then weight i else 2*weight i) =
          2^t * (2 * ∑ i, if q ≤ (rank p i c).val then weight i else 2*weight i) := by
            rw [pow_succ]; ring
      _ ≤ 2^t * (3 * ∑ i, weight i) := Nat.mul_le_mul_left _ hc
      _ = 3 * (2^t * ∑ i, 2^(earlyCount q rank p i)) := by simp [weight]; ring
      _ ≤ 3 * (3^t*k) := Nat.mul_le_mul_left _ hpot
      _ = 3^(t+1)*k := by rw [pow_succ]; ring

/-- The number of **late stages** of label `i` along the word `σ` of `m` slots: the stages `j`
where label `i`'s rank, given the earlier choices, sends `σ j` to a value `≥ q`. -/
def lateCount {b k m : ℕ} (q : ℕ)
    (rank : List (Fin b) → Fin k → Equiv.Perm (Fin b))
    (σ : Fin m → Fin b) (i : Fin k) : ℕ :=
  (Finset.univ.filter fun j : Fin m =>
    q ≤ ((rank ((List.ofFn σ).take j.val) i) (σ j)).val).card

/-- Every stage of the word `σ` is either early or late for label `i`, so the early and the late
stages of `List.ofFn σ` add up to `m`.  Used to restate the potential through `lateCount`. -/
theorem early_late_sum {b k m : ℕ} [Inhabited (Fin b)] (q : ℕ)
    (rank : List (Fin b) → Fin k → Equiv.Perm (Fin b))
    (σ : Fin m → Fin b) (i : Fin k) :
    earlyCount q rank (List.ofFn σ) i + lateCount q rank σ i = m := by
  classical
  let P : Fin m → Prop := fun j => q ≤ (rank ((List.ofFn σ).take j.val) i (σ j)).val
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) P
  have hearly : earlyCount q rank (List.ofFn σ) i =
      (Finset.univ.filter fun j : Fin m => ¬P j).card := by
    unfold earlyCount
    simp only [List.length_ofFn]
    apply Finset.card_bij (fun j hj => ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hjm : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hj' := (Finset.mem_filter.mp hj).2
      have hget : (List.ofFn σ).getD j default = σ ⟨j, hjm⟩ := by
        have h := List.getD_eq_getElem (List.ofFn σ) default (by simpa using hjm)
        simpa using h
      rw [hget] at hj'
      simpa [P, Nat.not_le] using hj' 
    · intro a ha b hb h
      exact congrArg Fin.val h
    · intro j hj
      refine ⟨j.val, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨j.isLt, ?_⟩
      have hj' : ¬P j := by simpa using hj
      have hget : (List.ofFn σ).getD j.val default = σ j := by
        rw [List.getD_eq_getElem]
        · simp
        · simp
      simpa [P, hget, Nat.not_le] using hj'
  rw [hearly]
  have hlate : lateCount q rank σ i = (Finset.univ.filter P).card := rfl
  rw [hlate]
  simp only [Finset.card_univ, Fintype.card_fin] at hpart
  omega

/-- **The potential bound on the hard carrier.**  At the parameters of `TreeSilentAdversary`
(`b s = 2 * q s`, `m s` stages, `k s` labels), for every adaptive rank table there is a word
`σ` with `2^(m s) * Σ_i 2^(m s - lateCount i) ≤ 3^(m s) * k s`: `potential_prefix` at length
`m s`, read as a word, with `early_late_sum` turning early counts into `m s - lateCount`. -/
theorem potential_iterate (s : ℕ)
    (rank : List (Choice s) → Fin (k s) → Equiv.Perm (Choice s)) :
    ∃ σ : Word s,
      2^(m s) * (∑ i, 2^(m s - lateCount (q s) rank σ i))
        ≤ 3^(m s) * k s := by
  let _ : Inhabited (Choice s) := ⟨⟨0, by simp [b, k]⟩⟩
  have hq : 0 < q s := by simp [q]
  have hb : b s = 2*q s := by simp [b, k, q]; omega
  obtain ⟨p, hp, hpot⟩ := potential_prefix hq hb rank (m s)
  let σ : Word s := fun j => p.get ⟨j.val, by omega⟩
  have hpof : List.ofFn σ = p := by
    apply List.ext_getElem
    · simp [hp]
    · intro j hj₁ hj₂
      simp [σ]
  refine ⟨σ, ?_⟩
  have hsums : (∑ i, 2^(m s - lateCount (q s) rank σ i)) =
      ∑ i, 2^(earlyCount (q s) rank p i) := by
    apply Finset.sum_congr rfl
    intro i _
    have h := early_late_sum (q s) rank σ i
    rw [hpof] at h
    congr 1
    omega
  rwa [hsums]

/-- The numerical inequality `(4s+1) * 81^s < 128^s` for `s ≥ 8` (induction from `s = 8`);
`many_late` uses it to refute a label with fewer than `s` late stages. -/
theorem exponent_gap (s : ℕ) (hs : 8 ≤ s) :
    (4*s+1) * 81^s < 128^s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hcoef : (4*(n+1)+1)*81 ≤ 128*(4*n+1) := by omega
    calc
      (4*(n+1)+1) * 81^(n+1) = ((4*(n+1)+1)*81)*81^n := by rw [pow_succ]; ring
      _ ≤ (128*(4*n+1))*81^n := Nat.mul_le_mul_right _ hcoef
      _ = 128 * ((4*n+1)*81^n) := by ring
      _ < 128 * 128^n := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 128^(n+1) := by rw [pow_succ]; ring

/-- A label has at most `m` late stages along a word of `m` slots. -/
theorem lateCount_le {b k m : ℕ} (q : ℕ)
    (rank : List (Fin b) → Fin k → Equiv.Perm (Fin b))
    (σ : Fin m → Fin b) (i : Fin k) : lateCount q rank σ i ≤ m := by
  unfold lateCount
  simpa using Finset.card_le_univ (Finset.univ.filter fun j : Fin m =>
    q ≤ ((rank ((List.ofFn σ).take j.val) i) (σ j)).val)

/-- **Every label has at least `s` late stages.**  For `s ≥ 8` and every adaptive rank table
there is a word `σ` in which each label `i` has `s ≤ lateCount i`.  Take `σ` from
`potential_iterate`; a label with fewer than `s` late stages contributes `2^(3s)` to the
potential, giving `128^s ≤ (4s+1) * 81^s` (with `m s = 4s`, `k s = 4s+1`), which contradicts
`exponent_gap`. -/
theorem many_late (s : ℕ) (hs : 8 ≤ s)
    (rank : List (Choice s) → Fin (k s) → Equiv.Perm (Choice s)) :
    ∃ σ : Word s, ∀ i : Fin (k s), s ≤ lateCount (q s) rank σ i := by
  obtain ⟨σ, hpot⟩ := potential_iterate s rank
  refine ⟨σ, ?_⟩
  intro i
  by_contra h
  have hsmall : lateCount (q s) rank σ i < s := Nat.lt_of_not_ge h
  have hexp : 3*s ≤ m s - lateCount (q s) rank σ i := by
    have hm : m s = 4*s := rfl
    have hl := lateCount_le (q s) rank σ i
    omega
  have hpow : 2^(3*s) ≤ 2^(m s - lateCount (q s) rank σ i) := Nat.pow_le_pow_right (by decide) hexp
  have hsingle : 2^(m s - lateCount (q s) rank σ i) ≤
      ∑ i, 2^(m s - lateCount (q s) rank σ i) :=
    Finset.single_le_sum (f := fun j : Fin (k s) => 2^(m s - lateCount (q s) rank σ j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hbound : 2^(m s) * 2^(3*s) ≤ 3^(m s) * k s :=
    (Nat.mul_le_mul_left _ (hpow.trans hsingle)).trans hpot
  have htwo : 2^(m s) * 2^(3*s) = 128^s := by
    rw [← pow_add]
    have : m s + 3*s = 7*s := by simp [m]; omega
    rw [this, pow_mul]
    norm_num
  have hthree : 3^(m s) * k s = (4*s+1)*81^s := by
    simp only [m, k, pow_mul]
    norm_num
    ring
  rw [htwo, hthree] at hbound
  exact (not_le_of_gt (exponent_gap s hs)) hbound

end MobilityMatters.Survey.CollaborativeExploration.TreeSilentPotential
