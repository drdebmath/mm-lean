module

public import MobilityMatters.Assemble.UniformDeployment

@[expose] public section

/-!
# Evenly spread places on a ring, chosen from a set of tokens

The combinatorial core of the deployment algorithm of `Solver.lean`. The agents know the set
`A` of token nodes (relative to their own home). A node `b` is a **base** of `A` when the
rotation of `A` that puts `b` at `0` is a fixed canonical representative of the rotations of
`A` (`canon`, chosen by `Classical.epsilon` from the orbit, so that it depends on the orbit
only). The token node `x` of **rank** `j` counted clockwise from a base `b` goes to the
**place** `b + ⌊j n / k⌋` (`k = |A|`).

* `place_shift`: if `A + p = A`, then the places computed from `b` and from `b + p` agree.
  Two bases differ by such a `p` (`isBase_shift`), so every agent computes the same place
  for every token node, whichever base it picks: the configuration may be periodic, and the
  agents cannot tell the bases apart. The proof counts: a window of length `P = p.val`
  holds the same number `m` of token nodes wherever it starts, so `n m = P k`.
* `place_injOn`, `uniformSet_image_place`: from a fixed base, the places of the token nodes are
  pairwise distinct and evenly spread (`UniformSet`): consecutive places are `⌊n/k⌋` or
  `⌈n/k⌉` apart.
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.Places

open MobilityMatters.Assemble.UniformDeployment

variable {n : ℕ}

/-! ## Rotations, bases, ranks and places -/

/-- The rotation of `A` that puts `c` at `0`. -/
def rot (c : ZMod n) (A : Finset (ZMod n)) : Finset (ZMod n) := A.image (· - c)

/-- The rotations of `A`. -/
def orbit (A : Finset (ZMod n)) : Set (Finset (ZMod n)) := Set.range fun c => rot c A

/-- The canonical rotation: a choice that depends on the orbit only. -/
noncomputable def canon (A : Finset (ZMod n)) : Finset (ZMod n) :=
  Classical.epsilon (· ∈ orbit A)

/-- `b` is a **base** of `A`: the rotation that puts `b` at `0` is the canonical one. -/
def IsBase (A : Finset (ZMod n)) (b : ZMod n) : Prop := rot b A = canon A

/-- A base, chosen. -/
noncomputable def chooseBase (A : Finset (ZMod n)) : ZMod n := Classical.epsilon (IsBase A)

/-- The **rank** of `x` from `b`: the number of nodes of `A` strictly between `b` (included)
and `x` (excluded), clockwise. -/
def rank (A : Finset (ZMod n)) (b x : ZMod n) : ℕ :=
  (A.filter fun y => (y - b).val < (x - b).val).card

/-- The **place** of `x` from `b`: `b + ⌊rank · n / |A|⌋`. -/
def place (A : Finset (ZMod n)) (b x : ZMod n) : ZMod n :=
  b + ((rank A b x * n / A.card : ℕ) : ZMod n)

/-- The place, relative to `0`, of the agent whose token set relative to its home is `S`. -/
noncomputable def relTarget (S : Finset (ZMod n)) : ZMod n := place S (chooseBase S) 0

/-- Rotating by `c` and then by `d` is rotating by `c + d`: `rot d (rot c A) = rot (c + d) A`, for any `c d` and any set `A` of nodes. -/
theorem rot_rot (c d : ZMod n) (A : Finset (ZMod n)) : rot d (rot c A) = rot (c + d) A := by
  simp only [rot, Finset.image_image]
  congr 1; funext x; simp only [Function.comp]; ring

/-- The set of rotations of a rotated set is the same as the set of rotations of the original set: `orbit (rot c A) = orbit A`, for any `c` and `A`. -/
theorem orbit_rot (c : ZMod n) (A : Finset (ZMod n)) : orbit (rot c A) = orbit A := by
  ext B
  simp only [orbit, Set.mem_range]
  constructor
  · rintro ⟨d, rfl⟩; exact ⟨c + d, (rot_rot c d A).symm⟩
  · rintro ⟨d, rfl⟩; exact ⟨d - c, by rw [rot_rot]; congr 1; ring⟩

/-- The canonical rotation depends only on the orbit, so rotating `A` does not change it: `canon (rot c A) = canon A`, for any `c` and `A`. -/
theorem canon_rot (c : ZMod n) (A : Finset (ZMod n)) : canon (rot c A) = canon A := by
  simp only [canon, orbit_rot]

/-- Every set `A` of nodes has a base: some node `b` whose rotation `rot b A` is the canonical rotation `canon A`. -/
theorem exists_base (A : Finset (ZMod n)) : ∃ b, IsBase A b := by
  have : canon A ∈ orbit A := Classical.epsilon_spec (p := (· ∈ orbit A)) ⟨rot 0 A, 0, rfl⟩
  obtain ⟨b, hb⟩ := this
  exact ⟨b, hb⟩

/-- The chosen base `chooseBase A` is indeed a base of `A`: the rotation putting it at `0` is the canonical rotation. -/
theorem isBase_chooseBase (A : Finset (ZMod n)) : IsBase A (chooseBase A) :=
  Classical.epsilon_spec (exists_base A)

/-- A base of a rotation is a base of the set, moved. -/
theorem isBase_of_rot {A : Finset (ZMod n)} {h c : ZMod n} (hc : IsBase (rot h A) c) :
    IsBase A (h + c) := by
  unfold IsBase at hc ⊢
  rw [← rot_rot, hc, canon_rot]

/-- Two bases differ by a translation that fixes the set. -/
theorem isBase_shift {A : Finset (ZMod n)} {b b' : ZMod n} (hb : IsBase A b)
    (hb' : IsBase A b') : A.image (· + (b' - b)) = A := by
  have h := congrArg (fun B : Finset (ZMod n) => B.image (· + b')) (hb.trans hb'.symm)
  simp only [rot, Finset.image_image] at h
  have e1 : ((· + b') ∘ fun x => x - b) = (· + (b' - b)) := by funext x; simp; ring
  have e2 : ((· + b') ∘ fun x => x - b') = id := by funext x; simp
  rw [e1, e2, Finset.image_id] at h
  exact h

/-! ## Windows -/

section Windows

variable [NeZero n]

/-- The number of nodes of `A` among the `L` nodes `b, b + 1, …, b + L - 1`. -/
def winCount (A : Finset (ZMod n)) (b : ZMod n) (L : ℕ) : ℕ :=
  ((Finset.range L).filter fun i : ℕ => b + (i : ZMod n) ∈ A).card

omit [NeZero n] in
/-- For `i < n`, the natural-number cast of `i` to `ZMod n` has representative `i` itself: `((i : ZMod n)).val = i`. -/
theorem val_natCast_of_lt {i : ℕ} (h : i < n) : ((i : ZMod n)).val = i := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]

/-- For `L ≤ n`, the number of nodes `y ∈ A` with `(y - b).val < L` equals the window count `winCount A b L`: the nodes `y` counted by the filter are exactly the nodes of `A` in the `L` nodes `b, b + 1, …, b + L - 1`. -/
theorem filter_card_eq_winCount (A : Finset (ZMod n)) (b : ZMod n) {L : ℕ} (hL : L ≤ n) :
    (A.filter fun y => (y - b).val < L).card = winCount A b L := by
  symm
  apply Finset.card_nbij' (fun i : ℕ => b + (i : ZMod n)) (fun y : ZMod n => (y - b).val)
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi ⊢
    refine ⟨hi.2, ?_⟩
    rw [add_sub_cancel_left, val_natCast_of_lt (by omega)]; exact hi.1
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hy ⊢
    refine ⟨hy.2, ?_⟩
    rw [ZMod.natCast_zmod_val]; simpa using hy.1
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi
    simp only [add_sub_cancel_left]; exact val_natCast_of_lt (by omega)
  · intro y _
    simp only [ZMod.natCast_zmod_val]; ring

/-- The rank of `x` from `b` is the window count up to `x`: `rank A b x = winCount A b (x - b).val`, counting the nodes of `A` going clockwise from `b` (included) up to `x` (excluded). -/
theorem rank_eq (A : Finset (ZMod n)) (b x : ZMod n) :
    rank A b x = winCount A b (x - b).val :=
  filter_card_eq_winCount A b (ZMod.val_lt _).le

omit [NeZero n] in
/-- The window count is the sum of indicators over the window: `winCount A b L` is the sum over `i < L` of `1` when `b + i ∈ A` and `0` otherwise. -/
theorem winCount_eq_sum (A : Finset (ZMod n)) (b : ZMod n) (L : ℕ) :
    winCount A b L = ∑ i ∈ Finset.range L, if b + (i : ZMod n) ∈ A then 1 else 0 := by
  rw [winCount, Finset.card_filter]

omit [NeZero n] in
/-- A window of length `L + M` starting at `b` splits into a window of length `L` starting at `b` and a window of length `M` starting at `b + L`: `winCount A b (L + M) = winCount A b L + winCount A (b + L) M`. -/
theorem winCount_add (A : Finset (ZMod n)) (b : ZMod n) (L M : ℕ) :
    winCount A b (L + M) = winCount A b L + winCount A (b + (L : ZMod n)) M := by
  rw [winCount_eq_sum, winCount_eq_sum, winCount_eq_sum, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; rw [add_assoc]

omit [NeZero n] in
/-- A window of length `1` contains only its starting node: `winCount A b 1` is `1` if `b ∈ A` and `0` otherwise. -/
theorem winCount_one (A : Finset (ZMod n)) (b : ZMod n) :
    winCount A b 1 = if b ∈ A then 1 else 0 := by
  simp only [winCount, Finset.range_one, Finset.filter_singleton, Nat.cast_zero, add_zero]
  split_ifs <;> simp

/-- A window of length `n` starting at `b` contains every node of the ring, so it contains all of `A`: `winCount A b n = A.card`. -/
theorem winCount_full (A : Finset (ZMod n)) (b : ZMod n) : winCount A b n = A.card := by
  rw [← filter_card_eq_winCount A b le_rfl]
  congr 1
  exact Finset.filter_true_of_mem fun y _ => ZMod.val_lt _

/-- Translating the window by one node of a `p`-periodic set does not change its count. -/
theorem winCount_succ_of_periodic (A : Finset (ZMod n)) (p : ZMod n)
    (hA : ∀ c, c + p ∈ A ↔ c ∈ A) (c : ZMod n) :
    winCount A (c + 1) p.val = winCount A c p.val := by
  have h1 := winCount_add A c 1 p.val
  have h2 := winCount_add A c p.val 1
  rw [add_comm 1 p.val] at h1
  rw [h1, winCount_one, winCount_one, ZMod.natCast_zmod_val] at h2
  simp only [hA, Nat.cast_one] at h2
  omega

theorem winCount_const_of_periodic (A : Finset (ZMod n)) (p : ZMod n)
    (hA : ∀ c, c + p ∈ A ↔ c ∈ A) (b c : ZMod n) :
    winCount A c p.val = winCount A b p.val := by
  have : ∀ j : ℕ, winCount A (b + (j : ZMod n)) p.val = winCount A b p.val := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, ← add_assoc, winCount_succ_of_periodic A p hA, ih]
  have h := this (c - b).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h

/-- **The counting identity**: a window of length `P = p.val` of a `p`-periodic set holds
`m` nodes, with `n m = P |A|`. -/
theorem n_mul_winCount (A : Finset (ZMod n)) (p : ZMod n) (hA : ∀ c, c + p ∈ A ↔ c ∈ A)
    (b : ZMod n) : n * winCount A b p.val = p.val * A.card := by
  have hsum : ∑ c : ZMod n, winCount A c p.val = p.val * A.card := by
    simp_rw [winCount_eq_sum]
    rw [Finset.sum_comm]
    have : ∀ i ∈ Finset.range p.val,
        (∑ c : ZMod n, if c + (i : ZMod n) ∈ A then 1 else 0) = A.card := by
      intro i _
      rw [← Finset.card_filter]
      apply Finset.card_nbij' (fun c => c + (i : ZMod n)) (fun y => y - (i : ZMod n))
      · intro c hc; simpa using hc
      · intro y hy; simp only [Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq]; simpa using hy
      · intro c _; simp
      · intro y _; simp
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hconst : ∑ c : ZMod n, winCount A c p.val = n * winCount A b p.val := by
    rw [Finset.sum_congr rfl fun c _ => winCount_const_of_periodic A p hA b c,
      Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  rw [← hconst, hsum]

end Windows

/-! ## The place does not depend on the base -/

section Shift

variable [NeZero n]

/-- **The places from `b` and from `b + p` agree** when `A + p = A`. -/
theorem place_shift (A : Finset (ZMod n)) (hne : 0 < A.card) (b p : ZMod n)
    (hA : A.image (· + p) = A) (x : ZMod n) : place A b x = place A (b + p) x := by
  have hper : ∀ c, c + p ∈ A ↔ c ∈ A := by
    have key : ∀ c, c + p ∈ A.image (· + p) ↔ c ∈ A := fun c => by simp
    rwa [hA] at key
  set P := p.val with hP
  by_cases hP0 : P = 0
  · have : p = 0 := (ZMod.val_eq_zero p).mp hP0
    rw [this, add_zero]
  set k := A.card with hk
  set m := winCount A b P with hm
  have hnm : n * m = P * k := n_mul_winCount A p hper b
  have hPn : P < n := ZMod.val_lt p
  have hpcast : ((P : ℕ) : ZMod n) = p := ZMod.natCast_zmod_val p
  -- the rest of the ring, from `b + p`, holds `k - m` nodes
  have hrest : winCount A (b + p) (n - P) = k - m := by
    have := winCount_add A b P (n - P)
    rw [show P + (n - P) = n by omega, winCount_full, hpcast] at this
    omega
  have hmk : m ≤ k := by
    have := winCount_add A b P (n - P)
    rw [show P + (n - P) = n by omega, winCount_full] at this
    omega
  have hkpos : 0 < k := hne
  set r := (x - b).val with hr
  unfold place
  rw [rank_eq, rank_eq, ← hk, ← hr]
  by_cases hrP : P ≤ r
  · -- `x` lies after `b + p`
    have hval : (x - (b + p)).val = r - P := by
      have : x - (b + p) = (((r - P : ℕ) : ZMod n)) := by
        rw [Nat.cast_sub hrP, hpcast, hr, ZMod.natCast_zmod_val]; ring
      rw [this, val_natCast_of_lt (by have := ZMod.val_lt (x - b); omega)]
    rw [hval]
    have hsplit := winCount_add A b P (r - P)
    rw [show P + (r - P) = r by omega, hpcast] at hsplit
    rw [hsplit, ← hm]
    have : (m + winCount A (b + p) (r - P)) * n / k = winCount A (b + p) (r - P) * n / k + P := by
      rw [add_mul, mul_comm m n, hnm, mul_comm P k, add_comm, Nat.add_mul_div_left _ _ hkpos]
    rw [this]; push_cast; rw [hpcast]; ring
  · -- `x` lies between `b` and `b + p`
    rw [not_le] at hrP
    have hval : (x - (b + p)).val = (n - P) + r := by
      have : x - (b + p) = ((((n - P) + r : ℕ)) : ZMod n) := by
        rw [Nat.cast_add, Nat.cast_sub hPn.le, ZMod.natCast_self, hpcast, hr,
          ZMod.natCast_zmod_val]; ring
      rw [this, val_natCast_of_lt (by omega)]
    rw [hval]
    have hsplit := winCount_add A (b + p) (n - P) r
    have hb : b + p + (((n - P : ℕ)) : ZMod n) = b := by
      rw [Nat.cast_sub hPn.le, ZMod.natCast_self, hpcast]; ring
    rw [hb, hrest] at hsplit
    rw [hsplit]
    have hkm : (k - m) * n = k * (n - P) := by
      rw [Nat.sub_mul, mul_comm m n, hnm, Nat.mul_sub, mul_comm P k]
    have : (k - m + winCount A b r) * n / k = winCount A b r * n / k + (n - P) := by
      rw [add_mul, hkm, add_comm, Nat.add_mul_div_left _ _ hkpos]
    rw [this]; push_cast
    rw [Nat.cast_sub hPn.le, ZMod.natCast_self, hpcast]; ring

end Shift

/-! ## From one base, the places are distinct and evenly spread -/

/-- `(a + b) / c ≤ a / c + ⌈b / c⌉`. -/
theorem add_div_le_add_ceil (a b c : ℕ) (hc : 0 < c) : (a + b) / c ≤ a / c + (b + c - 1) / c := by
  have ha : a + b = (a % c + b) + c * (a / c) := by have := Nat.mod_add_div a c; omega
  rw [ha, Nat.add_mul_div_left _ _ hc, add_comm]
  have : a % c ≤ c - 1 := by have := Nat.mod_lt a hc; omega
  have : (a % c + b) / c ≤ (b + c - 1) / c := Nat.div_le_div_right (by omega)
  omega

/-- The offsets `f j = ⌊j n / k⌋`. -/
def offs (n k j : ℕ) : ℕ := j * n / k

theorem offs_succ (n k j : ℕ) : offs n k j + n / k ≤ offs n k (j + 1) := by
  unfold offs; rw [add_mul, one_mul]; exact Nat.div_add_div_le_add_div

theorem offs_succ_le (n k j : ℕ) (hk : 0 < k) :
    offs n k (j + 1) ≤ offs n k j + (n + k - 1) / k := by
  unfold offs; rw [add_mul, one_mul]; exact add_div_le_add_ceil _ _ _ hk

theorem offs_mono (n k : ℕ) {j j' : ℕ} (h : j ≤ j') : offs n k j ≤ offs n k j' :=
  Nat.div_le_div_right (Nat.mul_le_mul_right n h)

theorem offs_strict (n k : ℕ) (hkn : k ≤ n) (hk : 0 < k) {j j' : ℕ} (h : j < j') :
    offs n k j + n / k ≤ offs n k j' := by
  have h1 : 1 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  exact (offs_succ n k j).trans (offs_mono n k h)

theorem offs_lt (n k : ℕ) (hk : 0 < k) (hn : 0 < n) {j : ℕ} (hj : j < k) : offs n k j < n := by
  unfold offs
  rw [Nat.div_lt_iff_lt_mul hk]
  exact Nat.mul_lt_mul_of_pos_right hj hn |>.trans_le (by rw [mul_comm])

theorem offs_top (n k : ℕ) (hk : 0 < k) {j : ℕ} (hj : j < k) : offs n k j + n / k ≤ n := by
  have h1 : offs n k j ≤ offs n k (k - 1) := offs_mono n k (by omega)
  have h2 : offs n k (k - 1) + n / k ≤ n := by
    unfold offs
    calc (k - 1) * n / k + n / k ≤ ((k - 1) * n + n) / k := Nat.div_add_div_le_add_div
      _ = n := by
        rw [show (k - 1) * n + n = k * n by
          cases k with | zero => omega | succ k => simp [add_mul]]
        exact Nat.mul_div_cancel_left n hk
  omega

theorem offs_wrap (n k : ℕ) (hk : 0 < k) : n ≤ offs n k (k - 1) + (n + k - 1) / k := by
  unfold offs
  calc n = ((k - 1) * n + n) / k := by
        rw [show (k - 1) * n + n = k * n by
          cases k with | zero => omega | succ k => simp [add_mul]]
        exact (Nat.mul_div_cancel_left n hk).symm
    _ ≤ (k - 1) * n / k + (n + k - 1) / k := add_div_le_add_ceil _ _ _ hk

section Uniform

variable [NeZero n]

omit [NeZero n] in
theorem rank_lt_card {A : Finset (ZMod n)} {b x : ZMod n} (hx : x ∈ A) : rank A b x < A.card :=
  Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨x, hx, lt_irrefl _⟩)

omit [NeZero n] in
theorem rank_lt_rank {A : Finset (ZMod n)} {b x y : ZMod n} (hx : x ∈ A)
    (hxy : (x - b).val < (y - b).val) : rank A b x < rank A b y := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans hxy⟩

theorem rank_injOn (A : Finset (ZMod n)) (b : ZMod n) : Set.InjOn (rank A b) A := by
  intro x hx y hy hxy
  by_contra hne
  have hv : (x - b).val ≠ (y - b).val := by
    intro h
    exact hne (by have := ZMod.val_injective n h; simpa using this)
  rcases Nat.lt_or_gt_of_ne hv with h | h
  · exact absurd hxy (rank_lt_rank hx h).ne
  · exact absurd hxy (rank_lt_rank hy h).ne'

theorem image_rank (A : Finset (ZMod n)) (b : ZMod n) :
    A.image (rank A b) = Finset.range A.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (rank_lt_card hx)
  · rw [Finset.card_range, Finset.card_image_of_injOn (rank_injOn A b)]

omit [NeZero n] in
theorem place_eq (A : Finset (ZMod n)) (b x : ZMod n) :
    place A b x = b + ((offs n A.card (rank A b x) : ℕ) : ZMod n) := rfl

/-- From one base, distinct token nodes get distinct places. -/
theorem place_injOn (A : Finset (ZMod n)) (hkn : A.card ≤ n) (b : ZMod n) :
    Set.InjOn (place A b) A := by
  intro x hx y hy hxy
  have hk : 0 < A.card := Finset.card_pos.mpr ⟨x, hx⟩
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [place_eq, place_eq, add_right_inj, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (offs_lt n _ hk hn (rank_lt_card hx)),
    Nat.mod_eq_of_lt (offs_lt n _ hk hn (rank_lt_card hy))] at hxy
  apply rank_injOn A b hx hy
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := offs_strict n _ hkn hk h
    have : 1 ≤ n / A.card := (Nat.le_div_iff_mul_le hk).mpr (by omega)
    omega
  · have := offs_strict n _ hkn hk h
    have : 1 ≤ n / A.card := (Nat.le_div_iff_mul_le hk).mpr (by omega)
    omega

/-- **From one base, the places are evenly spread.** -/
theorem uniformSet_image_place (A : Finset (ZMod n)) (hk : 0 < A.card) (hkn : A.card ≤ n)
    (b : ZMod n) : UniformSet n A.card (A.image (place A b)) := by
  set k := A.card with hkdef
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 : 1 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  refine ⟨Finset.card_image_of_injOn (place_injOn A hkn b), fun u hu => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  set j := rank A b x with hj
  have hjk : j < k := rank_lt_card hx
  have hfj := offs_lt n k hk hn hjk
  refine ⟨fun d hd1 hdk hmem => ?_, ?_⟩
  · obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp hmem
    have hyk : rank A b y < k := rank_lt_card hy
    rw [place_eq, place_eq, ← hkdef, ← hj, add_assoc, add_right_inj, ← Nat.cast_add,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (offs_lt n k hk hn hyk)] at hyeq
    have htop := offs_top n k hk hjk
    rw [Nat.mod_eq_of_lt (by omega)] at hyeq
    rcases Nat.lt_or_ge j (rank A b y) with h | h
    · have := offs_strict n k hkn hk h; omega
    · have := offs_mono n k h; omega
  · by_cases hjl : j + 1 < k
    · obtain ⟨y, hy, hyr⟩ : ∃ y ∈ A, rank A b y = j + 1 := by
        have : j + 1 ∈ A.image (rank A b) := by rw [image_rank]; exact Finset.mem_range.mpr hjl
        simpa using this
      have hs := offs_strict n k hkn hk (show j < j + 1 by omega)
      have hs2 := offs_succ_le n k j hk
      refine ⟨offs n k (j + 1) - offs n k j, by omega, by omega, ?_⟩
      refine Finset.mem_image.mpr ⟨y, hy, ?_⟩
      rw [place_eq, place_eq, ← hkdef, ← hj, hyr, add_assoc, Nat.cast_sub (by omega)]
      ring
    · have hjk' : j = k - 1 := by omega
      obtain ⟨y, hy, hyr⟩ : ∃ y ∈ A, rank A b y = 0 := by
        have : 0 ∈ A.image (rank A b) := by rw [image_rank]; exact Finset.mem_range.mpr hk
        simpa using this
      have hw := offs_wrap n k hk
      rw [← hjk'] at hw
      refine ⟨n - offs n k j, by omega, by omega, ?_⟩
      refine Finset.mem_image.mpr ⟨y, hy, ?_⟩
      rw [place_eq, place_eq, ← hkdef, ← hj, hyr, Nat.cast_sub hfj.le, ZMod.natCast_self]
      simp [offs]

end Uniform

end MobilityMatters.Survey.UniformDeploymentGraphs.Places
