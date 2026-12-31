module

public import MobilityMatters.Survey.Rendezvous.Rows.UTSWalkDefs

@[expose] public section

/-! Hub task #2302 piece: by Markov's inequality, `2 n^3` steps of the simple random walk hit a given node with probability at least `1/2`. -/

namespace MobilityMatters.Survey.Rendezvous.Rows.UTSWalk

variable {n M : ℕ}

def utsHalfProb (st : Fin n → Fin M → Fin n) (x u : Fin n) (j : ℕ) : ℚ :=
  (avoidCount st x u j : ℚ) / (M : ℚ) ^ j

private theorem utsHalfCount_le (st : Fin n → Fin M → Fin n) (x u : Fin n) (j : ℕ) :
    avoidCount st x u j ≤ M ^ j := by
  unfold avoidCount
  calc
    _ ≤ (Finset.univ : Finset (Fin j → Fin M)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = _ := by simp

private theorem utsHalfProb_zero (st : Fin n → Fin M → Fin n) (x u : Fin n)
    (hu : u ≠ x) : utsHalfProb st x u 0 = 1 := by
  have hempty : Avoids st x u [] := by
    intro j hj
    have hj' : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    simpa [walk] using hu
  have hc : avoidCount st x u 0 = 1 := by
    simp [avoidCount, hempty]
  simp [utsHalfProb, hc]

private theorem utsHalfProb_succ (st : Fin n → Fin M → Fin n) (x u : Fin n)
    (hu : u ≠ x) (j : ℕ) :
    utsHalfProb st x u (j + 1) =
      (∑ p : Fin M, utsHalfProb st x (st u p) j) / (M : ℚ) := by
  simp only [utsHalfProb, avoidCount_succ st x u hu j, Nat.cast_sum, pow_succ,
    Finset.sum_div, div_div]

private theorem utsHalfHit_self (st : Fin n → Fin M → Fin n) (x : Fin n) (t : ℕ) :
    hitSum st x x t = 0 := by
  simp [hitSum, avoidCount_self]

private theorem utsHalfHit_nonneg (st : Fin n → Fin M → Fin n) (x u : Fin n) (t : ℕ) :
    0 ≤ hitSum st x u t := by
  unfold hitSum
  exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem utsHalfHit_mono_step (st : Fin n → Fin M → Fin n) (x u : Fin n) (t : ℕ) :
    hitSum st x u t ≤ hitSum st x u (t + 1) := by
  rw [hitSum, hitSum, Finset.sum_range_succ]
  exact le_add_of_nonneg_right (by positivity)

private theorem utsHalfHit_succ (st : Fin n → Fin M → Fin n) (x u : Fin n)
    (hu : u ≠ x) (t : ℕ) :
    hitSum st x u (t + 1) =
      1 + (∑ p : Fin M, hitSum st x (st u p) t) / (M : ℚ) := by
  change (∑ j ∈ Finset.range (t + 1), utsHalfProb st x u j) =
    1 + (∑ p : Fin M, ∑ j ∈ Finset.range t, utsHalfProb st x (st u p) j) / (M : ℚ)
  have hshift :
      (∑ j ∈ Finset.range t, utsHalfProb st x u (j + 1)) =
        (∑ p : Fin M, ∑ j ∈ Finset.range t, utsHalfProb st x (st u p) j) / (M : ℚ) := by
    simp only [utsHalfProb_succ st x u hu, Finset.sum_div]
    rw [Finset.sum_comm]
  rw [Finset.sum_range_succ', hshift, utsHalfProb_zero st x u hu]
  ac_rfl

private theorem utsHalf_neighbors (A : SimpleGraph (Fin n)) [DecidableRel A.Adj] (v : Fin n) :
    A.neighborFinset v = Finset.univ.filter (A.Adj v) := by
  ext w
  simp

private theorem utsHalf_adj_reverse (A : SimpleGraph (Fin n)) {v w : Fin n}
    (h : A.Adj v w) : A.Adj w v :=
  h.symm

private theorem utsHalf_ports (st : Fin n → Fin M → Fin n) (u : Fin n)
    (g : Fin n → ℚ) :
    (∑ p : Fin M, g (st u p)) =
      ∑ w : Fin n, ((Finset.univ.filter (fun p : Fin M => st u p = w)).card : ℚ) * g w := by
  calc
    _ = ∑ p : Fin M, ∑ w : Fin n, if st u p = w then g w else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      simp [eq_comm]
    _ = ∑ w : Fin n, ∑ p : Fin M, if st u p = w then g w else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      rw [← Finset.sum_filter]
      simp [nsmul_eq_mul]

private theorem utsHalf_weighted (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (st : Fin n → Fin M → Fin n) (hst : IsSRW A st) (hM : (M : ℚ) ≠ 0)
    (x u : Fin n) (hu : u ≠ x) (t : ℕ) :
    (A.degree u : ℚ) * hitSum st x u (t + 1) =
      (A.degree u : ℚ) + ∑ w ∈ A.neighborFinset u, hitSum st x w t := by
  have hcard (w : Fin n) :
      (A.degree u : ℚ) * ((Finset.univ.filter (fun p : Fin M => st u p = w)).card : ℚ) =
        if A.Adj u w then (M : ℚ) else 0 := by
    have hw := hst u w
    by_cases ha : A.Adj u w
    · rw [if_pos ha] at hw ⊢
      exact_mod_cast hw
    · rw [if_neg ha] at hw ⊢
      exact_mod_cast hw
  have hgroup :
      (∑ w : Fin n, (A.degree u : ℚ) *
        (((Finset.univ.filter (fun p : Fin M => st u p = w)).card : ℚ) * hitSum st x w t)) =
          (M : ℚ) * ∑ w ∈ A.neighborFinset u, hitSum st x w t := by
    rw [utsHalf_neighbors A u, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    rw [← mul_assoc, hcard w]
    by_cases ha : A.Adj u w <;> simp [ha]
  calc
    _ = (A.degree u : ℚ) +
        ((A.degree u : ℚ) * (∑ p : Fin M, hitSum st x (st u p) t)) / (M : ℚ) := by
      rw [utsHalfHit_succ st x u hu t, mul_add, mul_one]
      simp only [div_eq_mul_inv, mul_assoc]
    _ = _ := by
      rw [utsHalf_ports st u (fun w => hitSum st x w t), Finset.mul_sum, hgroup]
      have hcancel (a : ℚ) : (M : ℚ) * a / (M : ℚ) = a := by
        field_simp [hM]
      rw [hcancel]

private theorem utsHalf_neighbor_sum (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (g : Fin n → ℚ) :
    (∑ v : Fin n, ∑ w ∈ A.neighborFinset v, g w) =
      ∑ w : Fin n, (A.degree w : ℚ) * g w := by
  calc
    _ = ∑ v : Fin n, ∑ w : Fin n, if A.Adj v w then g w else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [utsHalf_neighbors A v, Finset.sum_filter]
    _ = ∑ w : Fin n, ∑ v : Fin n, if A.Adj v w then g w else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      calc
        _ = ∑ v : Fin n, if A.Adj w v then g w else 0 := by
          apply Finset.sum_congr rfl
          intro v _
          by_cases ha : A.Adj w v
          · simp [ha, utsHalf_adj_reverse A ha]
          · have hb : ¬ A.Adj v w := fun hv => ha (utsHalf_adj_reverse A hv)
            simp [ha, hb]
        _ = _ := by
          rw [← Finset.sum_filter, ← utsHalf_neighbors A w]
          simp only [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]

private theorem utsHalf_degree_sum (A : SimpleGraph (Fin n)) [DecidableRel A.Adj] :
    (∑ v : Fin n, (A.degree v : ℚ)) = 2 * (A.edgeFinset.card : ℚ) := by
  have hd : (∑ v : Fin n, A.degree v) = 2 * A.edgeFinset.card := by
    simpa [mul_comm] using A.sum_degrees_eq_twice_card_edges
  exact_mod_cast hd

/-- For a simple random walk `st` on the graph `A` (`IsSRW A st`) and adjacent nodes `x y`, the truncated hitting sum `hitSum st x y t` from `y` to `x` is at most `2 * |E(A)|`, uniformly in the horizon `t`. Proved by a degree-weighted summation of the one-step recurrence over all nodes. -/
theorem hitSum_adj_le (A : SimpleGraph (Fin n)) [DecidableRel A.Adj] (st : Fin n → Fin M → Fin n)
    (hst : IsSRW A st) (x y : Fin n) (hxy : A.Adj x y) (t : ℕ) :
    hitSum st x y t ≤ 2 * (A.edgeFinset.card : ℚ) := by
  have hy : y ∈ A.neighborFinset x := by simpa using hxy
  by_cases hM : M = 0
  · subst M
    have hyx : y ≠ x := by
      intro he
      subst y
      simpa using hxy
    have hh : hitSum st x y t ≤ 1 := by
      cases t with
      | zero => simp [hitSum]
      | succ t =>
        rw [utsHalfHit_succ st x y hyx t]
        simp
    have hd : 1 ≤ A.degree x := by
      change 1 ≤ (A.neighborFinset x).card
      exact Finset.card_pos.mpr ⟨y, hy⟩
    have hd' : (1 : ℚ) ≤ (A.degree x : ℚ) := by exact_mod_cast hd
    have hnneg (v : Fin n) : (0 : ℚ) ≤ (A.degree v : ℚ) := by positivity
    have hd'' : (A.degree x : ℚ) ≤ ∑ v : Fin n, (A.degree v : ℚ) :=
      Finset.single_le_sum (fun v _ => hnneg v) (Finset.mem_univ x)
    rw [utsHalf_degree_sum A] at hd''
    exact hh.trans (hd'.trans hd'')
  · have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM
    let d (v : Fin n) : ℚ := A.degree v
    let s (v : Fin n) : ℚ := ∑ w ∈ A.neighborFinset v, hitSum st x w t
    have hpoint (v : Fin n) :
        d v * hitSum st x v (t + 1) + (if v = x then s x else 0) ≤ d v + s v := by
      by_cases hv : v = x
      · subst v
        simp only [utsHalfHit_self, mul_zero, if_pos rfl, zero_add]
        exact le_add_of_nonneg_left (by dsimp [d]; positivity)
      · simp only [if_neg hv, add_zero]
        exact (utsHalf_weighted A st hst hM' x v hv t).le
    have hsum :
        (∑ v : Fin n, (d v * hitSum st x v (t + 1) + if v = x then s x else 0)) ≤
          ∑ v : Fin n, (d v + s v) :=
      Finset.sum_le_sum (fun v _ => hpoint v)
    have hmono :
        (∑ v : Fin n, d v * hitSum st x v t) ≤
          ∑ v : Fin n, d v * hitSum st x v (t + 1) := by
      apply Finset.sum_le_sum
      intro v _
      exact mul_le_mul_of_nonneg_left (utsHalfHit_mono_step st x v t)
        (by dsimp [d]; positivity)
    have hx : (∑ v : Fin n, if v = x then s x else 0) = s x := by simp
    have hrev : (∑ v : Fin n, s v) = ∑ v : Fin n, d v * hitSum st x v t :=
      utsHalf_neighbor_sum A (fun v => hitSum st x v t)
    have hd : (∑ v : Fin n, d v) = 2 * (A.edgeFinset.card : ℚ) := utsHalf_degree_sum A
    simp only [Finset.sum_add_distrib] at hsum
    rw [hx, hrev, hd] at hsum
    have hs : s x ≤ 2 * (A.edgeFinset.card : ℚ) := by linarith
    have hy_le : hitSum st x y t ≤ s x :=
      Finset.single_le_sum (fun v _ => utsHalfHit_nonneg st x v t) hy
    exact hy_le.trans hs

/-- Triangle inequality for truncated hitting sums: if `hitSum st x y s ≤ B` for every horizon `s`, then `hitSum st x u t ≤ hitSum st y u t + B` for every node `u` and horizon `t`. Proved by induction on `t` using the one-step recurrence. -/
theorem hitSum_triangle (st : Fin n → Fin M → Fin n) (x y u : Fin n) (B : ℚ)
    (hB : ∀ s, hitSum st x y s ≤ B) (t : ℕ) : hitSum st x u t ≤ hitSum st y u t + B := by
  have hB0 : 0 ≤ B := by simpa [hitSum] using hB 0
  induction t generalizing u with
  | zero => simpa [hitSum] using hB0
  | succ t ih =>
    by_cases hux : u = x
    · subst u
      rw [utsHalfHit_self]
      exact add_nonneg (utsHalfHit_nonneg st y x (t + 1)) hB0
    by_cases huy : u = y
    · subst u
      simpa only [utsHalfHit_self, zero_add] using hB (t + 1)
    rw [utsHalfHit_succ st x u hux t, utsHalfHit_succ st y u huy t]
    have hs :
        (∑ p : Fin M, hitSum st x (st u p) t) ≤
          ∑ p : Fin M, (hitSum st y (st u p) t + B) :=
      Finset.sum_le_sum (fun p _ => ih (st u p))
    have hc : (∑ _p : Fin M, B) = (M : ℚ) * B := by simp [nsmul_eq_mul]
    rw [Finset.sum_add_distrib, hc] at hs
    have hq := div_le_div_of_nonneg_right hs (show (0 : ℚ) ≤ (M : ℚ) by positivity)
    rw [add_div] at hq
    have hb : (M : ℚ) * B / (M : ℚ) ≤ B := by
      by_cases hM : (M : ℚ) = 0
      · simpa [hM] using hB0
      · have he : (M : ℚ) * B / (M : ℚ) = B := by
          field_simp [hM]
        exact he.le
    linarith

private theorem utsHalf_walk_bound (A : SimpleGraph (Fin n)) [DecidableRel A.Adj]
    (st : Fin n → Fin M → Fin n) (hst : IsSRW A st)
    {u v : Fin n} (p : A.Walk u v) :
    ∀ t, hitSum st v u t ≤ (2 * (A.edgeFinset.card : ℚ)) * p.length := by
  induction p with
  | nil =>
    intro t
    simp [utsHalfHit_self]
  | @cons a b c hab p ih =>
    intro t
    calc
      hitSum st c a t ≤ hitSum st b a t +
          (2 * (A.edgeFinset.card : ℚ)) * (p.length : ℚ) :=
        hitSum_triangle st c b a ((2 * (A.edgeFinset.card : ℚ)) * (p.length : ℚ)) ih t
      _ ≤ 2 * (A.edgeFinset.card : ℚ) +
          (2 * (A.edgeFinset.card : ℚ)) * (p.length : ℚ) :=
        add_le_add (hitSum_adj_le A st hst b a (utsHalf_adj_reverse A hab) t) le_rfl
      _ = _ := by
        simp only [SimpleGraph.Walk.length_cons, Nat.cast_succ, Nat.cast_one]
        ring

private theorem utsHalfProb_step (st : Fin n → Fin M → Fin n) (x : Fin n)
    (hM : (0 : ℚ) < (M : ℚ)) (t : ℕ) :
    ∀ u, utsHalfProb st x u (t + 1) ≤ utsHalfProb st x u t := by
  induction t with
  | zero =>
    intro u
    by_cases hu : u = x
    · subst u
      simp [utsHalfProb, avoidCount_self]
    · rw [utsHalfProb_zero st x u hu]
      change (avoidCount st x u 1 : ℚ) / (M : ℚ) ^ 1 ≤ 1
      apply (div_le_iff₀ (pow_pos hM 1)).2
      rw [one_mul]
      exact_mod_cast (utsHalfCount_le st x u 1)
  | succ t ih =>
    intro u
    by_cases hu : u = x
    · subst u
      simp [utsHalfProb, avoidCount_self]
    · rw [utsHalfProb_succ st x u hu (t + 1), utsHalfProb_succ st x u hu t]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun p _ => ih (st u p))) hM.le

/-- Markov-inequality step: on a connected graph `A` with a simple random walk `st`, for any horizon `T ≥ 2 * n ^ 3` at most half of the `M ^ T` port sequences of length `T` avoid the node `x` when started at `u`, i.e. `2 * avoidCount st x u T ≤ M ^ T`. Combines the walk bound `hitSum ≤ n ^ 3` (via `hitSum_adj_le` and `hitSum_triangle` along a path of length at most `n`) with the monotonicity of the avoidance probability. -/
theorem hit_half (A : SimpleGraph (Fin n)) [DecidableRel A.Adj] (hA : A.Connected)
    (st : Fin n → Fin M → Fin n) (hst : IsSRW A st) (x u : Fin n) (T : ℕ) (hT : 2 * n ^ 3 ≤ T) :
    2 * avoidCount st x u T ≤ M ^ T := by
  classical
  have hn : 0 < n := Nat.zero_lt_of_lt x.isLt
  have hTpos : 0 < T := by
    have hp : 0 < n ^ 3 := pow_pos hn 3
    omega
  by_cases hM : M = 0
  · subst M
    have hc := utsHalfCount_le st x u T
    have hz : avoidCount st x u T = 0 := by
      rw [zero_pow hTpos.ne'] at hc
      omega
    simp [hz]
  have hMpos : (0 : ℚ) < (M : ℚ) := by
    exact_mod_cast (Nat.pos_of_ne_zero hM)
  obtain ⟨p⟩ := hA.preconnected u x
  let q := p.toPath
  have hshort : q.val.length ≤ n := by
    have hnd : q.val.support.Nodup := by
      first
      | exact q.property.support_nodup
      | exact q.property.nodup_support
      | exact (SimpleGraph.Walk.isPath_def.mp q.property)
      | exact q.property
      | exact?
    have hlen : q.val.support.length = q.val.length + 1 := by
      first
      | exact SimpleGraph.Walk.length_support _
      | simp
      | exact?
    have hc : q.val.support.toFinset.card ≤ n := by
      simpa using Finset.card_le_card (Finset.subset_univ q.val.support.toFinset)
    rw [List.toFinset_card_of_nodup hnd, hlen] at hc
    omega
  have hEdges : 2 * (A.edgeFinset.card : ℚ) ≤ (n : ℚ) ^ 2 := by
    rw [← utsHalf_degree_sum A]
    calc
      _ ≤ ∑ _v : Fin n, (n : ℚ) := by
        apply Finset.sum_le_sum
        intro v _
        have hd : A.degree v ≤ n := by
          change (A.neighborFinset v).card ≤ n
          simpa using Finset.card_le_card (Finset.subset_univ (A.neighborFinset v))
        exact_mod_cast hd
      _ = _ := by simp [nsmul_eq_mul, pow_two]
  have hw := utsHalf_walk_bound A st hst q.val T
  have hhigh : hitSum st x u T ≤ (n : ℚ) ^ 3 := by
    calc
      _ ≤ (2 * (A.edgeFinset.card : ℚ)) * (q.val.length : ℚ) := hw
      _ ≤ (n : ℚ) ^ 2 * (n : ℚ) :=
        mul_le_mul hEdges (by exact_mod_cast hshort) (by positivity) (by positivity)
      _ = _ := by ring
  have hanti : Antitone (utsHalfProb st x u) := by
    exact antitone_nat_of_succ_le (fun j => utsHalfProb_step st x hMpos j u)
  have hlow : (T : ℚ) * utsHalfProb st x u T ≤ hitSum st x u T := by
    calc
      _ = ∑ _j ∈ Finset.range T, utsHalfProb st x u T := by simp [nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range T, utsHalfProb st x u j :=
        Finset.sum_le_sum (fun j hj => hanti (Finset.mem_range.mp hj).le)
      _ = _ := rfl
  have hT' : 2 * (n : ℚ) ^ 3 ≤ (T : ℚ) := by exact_mod_cast hT
  have hs : (T : ℚ) * (2 * utsHalfProb st x u T) ≤ (T : ℚ) := by
    calc
      _ = 2 * ((T : ℚ) * utsHalfProb st x u T) := by ring
      _ ≤ 2 * (n : ℚ) ^ 3 := mul_le_mul_of_nonneg_left (hlow.trans hhigh) (by norm_num)
      _ ≤ _ := hT'
  have hP : 2 * utsHalfProb st x u T ≤ 1 := by
    by_contra! h
    have ht : (0 : ℚ) < (T : ℚ) := by exact_mod_cast hTpos
    have hh := mul_lt_mul_of_pos_left h ht
    rw [mul_one] at hh
    exact (not_lt_of_ge hs) hh
  have hratio : ((2 : ℚ) * (avoidCount st x u T : ℚ)) / (M : ℚ) ^ T ≤ 1 := by
    simpa only [utsHalfProb, div_eq_mul_inv, mul_assoc] using hP
  have hout : (2 : ℚ) * (avoidCount st x u T : ℚ) ≤ (M : ℚ) ^ T := by
    simpa only [one_mul] using (div_le_iff₀ (pow_pos hMpos T)).1 hratio
  exact_mod_cast hout

end MobilityMatters.Survey.Rendezvous.Rows.UTSWalk
