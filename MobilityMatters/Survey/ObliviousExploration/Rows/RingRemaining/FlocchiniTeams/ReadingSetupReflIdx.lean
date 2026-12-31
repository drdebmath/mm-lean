module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpOcc
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupRot

@[expose] public section

/-!
# Robot indices under the reflection `z ↦ -z`; some link is broken

Subtask of hub task 2512 (FlocchiniTeams/ReadingSetupRefl.lean, `setupPlayers_refl`).
[Flocchini2013Ring] Algorithmica 65(3) 2013, Section 3 (Set-Up types pp.8-9, Tower-Creation p.15).
`g'` is the reflection `fun z => g (bw n 0 z)`; robot `j` of `g'` is robot `c + kk - j % kk` of `g` (`sRefl_index`).

Proof.  `occ n g = A ++ T` with `A` the robot on node `0` (if any) and `T` the occupied nodes in
`1, …, n - 1` (`sReflIdx_occ`); since `bw n 0 x = n - x` on `1, …, n - 1`, `occ n g'` is
`A ++ (T.reverse.map (n - ·))` (`sReflIdx_occ'`), and the index formula is list arithmetic
(`sReflIdx_core`, `c = 0` when node `0` is occupied, else `c = kk - 1`).  For `sRefl_exists_broken`:
`kk n g = k` (`filter_length_eq_sum`); if every link held, every gap is `dmin`, so the robots sit at
`p 0 + i * dmin` and the closing gap gives `n = k * dmin`, so `k ∣ n`, against `gcd(n, k) = 1`, `k ≥ 2`.

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| robot indices reverse under the reflection | `sRefl_index` | PROVED | propext, Classical.choice, Quot.sound |
| some pair of successive robots is not linked | `sRefl_exists_broken` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Reversing `[1, …, m]` and applying `x ↦ m + 1 - x` gives back `[1, …, m]`. Used in `sReflIdx_occ'` (with `m = n - 1`) to rewrite the occupied nodes `1, …, n - 1` after the reflection. -/
theorem sReflIdx_range'_rev (m : ℕ) :
    ((List.range' 1 m).reverse).map (fun x => m + 1 - x) = List.range' 1 m := by
  apply List.ext_getElem (by simp)
  intro i _ h2
  have hi : i < m := by simpa using h2
  simp [List.getElem_reverse, List.getElem_range']
  omega

/-- The reflection `bw n 0` (node `t ↦ (0 + n - t % n) % n`, that is `t ↦ (n - t % n) % n`) fixes node `0`. Used in `sReflIdx_occ'` and `sReflIdx_core` when node `0` is occupied. -/
theorem sReflIdx_bw0_zero (n : ℕ) : bw n 0 0 = 0 := by simp [bw]

/-- For `1 ≤ x < n`, `bw n 0 x = n - x`: the reflection sends node `x` to `n - x`. Used in `sReflIdx_core` to turn `bw` of a listed node into `n - x`. -/
theorem sReflIdx_bw0 (n x : ℕ) (h1 : 1 ≤ x) (h2 : x < n) : bw n 0 x = n - x := by
  unfold bw
  rw [Nat.mod_eq_of_lt h2, Nat.zero_add, Nat.mod_eq_of_lt (show n - x < n by omega)]

/-- For `1 ≤ x < n`, `bw n 0 (n - x) = x`: the reflection is an involution on nodes `1, …, n - 1`. Used in `sReflIdx_occ'` to show node `n - x` of the reflected configuration is occupied iff node `x` is. -/
theorem sReflIdx_bw0_neg (n x : ℕ) (h1 : 1 ≤ x) (h2 : x < n) : bw n 0 (n - x) = x := by
  unfold bw
  rw [Nat.mod_eq_of_lt (show n - x < n by omega), Nat.zero_add, show n - (n - x) = x by omega,
    Nat.mod_eq_of_lt h2]

/-- For `0 < n`, the occupied-node list `occ n g` is the node `0` part (empty or `[0]`) followed by the occupied nodes of `1, …, n - 1` in increasing order, where occupied means `0 < g x`. This is `sRot_occ_split` at rotation `1`. Used in `sRefl_index`. -/
theorem sReflIdx_occ (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) :
    occ n g = (List.range 1).filter (fun x => decide (0 < g x)) ++
      (List.range' 1 (n - 1)).filter (fun x => decide (0 < g x)) :=
  sRot_occ_split n g 1 hn

theorem sReflIdx_occ' (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) :
    occ n (fun z => g (bw n 0 z)) = (List.range 1).filter (fun x => decide (0 < g x)) ++
      ((List.range' 1 (n - 1)).filter (fun x => decide (0 < g x))).reverse.map
        (fun x => n - x) := by
  rw [sRot_occ_split _ _ 1 hn]
  congr 1
  · apply List.filter_congr
    intro x hx
    have hx0 : x = 0 := by have := List.mem_range.mp hx; omega
    subst hx0
    simp [sReflIdx_bw0_zero]
  · have e := sReflIdx_range'_rev (n - 1)
    rw [show n - 1 + 1 = n by omega] at e
    conv_lhs => rw [← e]
    rw [List.filter_map, List.filter_reverse]
    refine congrArg (fun l => List.map (fun x => n - x) (List.reverse l))
      (List.filter_congr fun x hx => ?_)
    have hx' := List.mem_range'_1.mp hx
    show decide (0 < g (bw n 0 (n - x))) = decide (0 < g x)
    rw [sReflIdx_bw0_neg n x (by omega) (by omega)]

theorem sReflIdx_getD_mem (T : List ℕ) (k : ℕ) (hk : k < T.length) : T.getD k 0 ∈ T := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  exact List.getElem_mem hk

theorem sReflIdx_getD_revmap (T : List ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i < T.length) :
    (T.reverse.map f).getD i 0 = f (T.getD (T.length - 1 - i) 0) := by
  have h1 : i < (T.reverse.map f).length := by simpa using hi
  have h2 : T.length - 1 - i < T.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2]
  simp [List.getElem_reverse]

theorem sReflIdx_core (n : ℕ) (A T : List ℕ) (hT : ∀ x ∈ T, 1 ≤ x ∧ x < n)
    (hA : A = [0] ∨ A = []) (hk : 0 < A.length + T.length) :
    ∃ c < A.length + T.length, ∀ j,
      (A ++ T.reverse.map (fun x => n - x)).getD (j % (A.length + T.length)) 0 =
        bw n 0 ((A ++ T).getD ((c + (A.length + T.length) - j % (A.length + T.length)) %
          (A.length + T.length)) 0) := by
  have hbw : ∀ k < T.length, bw n 0 (T.getD k 0) = n - T.getD k 0 := by
    intro k hk'
    have := hT _ (sReflIdx_getD_mem T k hk')
    exact sReflIdx_bw0 n _ this.1 this.2
  rcases hA with rfl | rfl
  · simp only [List.length_singleton]
    refine ⟨0, by omega, fun j => ?_⟩
    have hi : j % (1 + T.length) < 1 + T.length := Nat.mod_lt _ (by omega)
    rcases Nat.eq_zero_or_pos (j % (1 + T.length)) with h | h
    · rw [h]
      simp [sReflIdx_bw0_zero]
    · obtain ⟨i, hi'⟩ : ∃ i, j % (1 + T.length) = i + 1 :=
        ⟨j % (1 + T.length) - 1, by omega⟩
      rw [hi']
      have hiT : i < T.length := by omega
      have e : (0 + (1 + T.length) - (i + 1)) % (1 + T.length) = (T.length - 1 - i) + 1 := by
        rw [Nat.mod_eq_of_lt (show 0 + (1 + T.length) - (i + 1) < 1 + T.length by omega)]
        omega
      rw [e]
      simp only [List.singleton_append, List.getD_cons_succ]
      rw [sReflIdx_getD_revmap T _ i hiT, hbw (T.length - 1 - i) (by omega)]
  · simp only [List.length_nil, Nat.zero_add, List.nil_append] at hk ⊢
    refine ⟨T.length - 1, by omega, fun j => ?_⟩
    have hi : j % T.length < T.length := Nat.mod_lt _ hk
    have e : (T.length - 1 + T.length - j % T.length) % T.length =
        T.length - 1 - j % T.length := by
      rw [show T.length - 1 + T.length - j % T.length =
          (T.length - 1 - j % T.length) + T.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show T.length - 1 - j % T.length < T.length by omega)]
    rw [e, sReflIdx_getD_revmap T _ _ hi, hbw (T.length - 1 - j % T.length) (by omega)]

/-- Under the reflection `z ↦ -z` the robots keep their number and their order reverses. -/
theorem sRefl_index (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) :
    kk n (fun z => g (bw n 0 z)) = kk n g ∧
      ∃ c < kk n g, ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g)) := by
  have hocc := sReflIdx_occ n g hn
  have hocc' := sReflIdx_occ' n g hn
  obtain ⟨A, hAe⟩ : ∃ A, A = (List.range 1).filter (fun x => decide (0 < g x)) := ⟨_, rfl⟩
  obtain ⟨T, hTe⟩ : ∃ T, T = (List.range' 1 (n - 1)).filter (fun x => decide (0 < g x)) :=
    ⟨_, rfl⟩
  rw [← hAe, ← hTe] at hocc hocc'
  have hT : ∀ x ∈ T, 1 ≤ x ∧ x < n := by
    rw [hTe]
    intro x hx
    have := List.mem_range'_1.mp (List.mem_filter.mp hx).1
    omega
  have hA : A = [0] ∨ A = [] := by
    rw [hAe]
    by_cases h0 : 0 < g 0
    · left; simp [h0]
    · right; simp [h0]
  have hK : kk n g = A.length + T.length := by
    unfold kk; rw [hocc, List.length_append]
  have hK' : kk n (fun z => g (bw n 0 z)) = A.length + T.length := by
    unfold kk; rw [hocc', List.length_append, List.length_map, List.length_reverse]
  refine ⟨hK'.trans hK.symm, ?_⟩
  obtain ⟨c, hc, hj⟩ := sReflIdx_core n A T hT hA (by rw [← hK]; exact hk)
  refine ⟨c, by rw [hK]; exact hc, fun j => ?_⟩
  unfold pj
  rw [hK, hK', hocc, hocc']
  exact hj j

theorem sReflIdx_pj_lt (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (i : ℕ) (hi : i + 1 < kk n g) :
    pj n g i < pj n g (i + 1) := by
  have ea : pj n g i = (occ n g)[i]'(Nat.lt_of_succ_lt hi) := by
    rw [pj_eq n g hK i]; simp only [Nat.mod_eq_of_lt (show i < kk n g by omega)]; rfl
  have eb : pj n g (i + 1) = (occ n g)[i + 1]'hi := by
    rw [pj_eq n g hK (i + 1)]; simp only [Nat.mod_eq_of_lt hi]; rfl
  rw [ea, eb]
  exact List.pairwise_iff_getElem.mp (occ_pairwise n g) _ _ _ _ (by omega)

/-- With `2 ≤ k < n` robots, tower-free, `gcd(n, k) = 1`, some link is broken. -/
theorem sRefl_exists_broken (n k : ℕ) (hk : 2 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k) (hfree : ∀ z < n, g z ≤ 1) :
    ∃ j, link n g j = false := by
  have _hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le k) hkn
  have hK : kk n g = k := (filter_length_eq_sum g n hfree).trans hsum
  by_contra hall
  have hl : ∀ j, gap n g j = dmin n g := by
    intro j
    have h1 : link n g j = true := by
      by_contra h
      exact hall ⟨j, by simpa using h⟩
    simpa [link] using h1
  have hK0 : 0 < kk n g := by omega
  have hd : 0 < dmin n g := by rw [← hl 0]; exact gap_pos n g (by omega) 0
  have hprog : ∀ i, i < kk n g → pj n g i = pj n g 0 + i * dmin n g := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have hlt := sReflIdx_pj_lt n g hK0 i hi
      have hg := hl i
      unfold gap at hg
      rw [sub_mod_eq n _ _ (pj_occupied n g hK0 i).1 (pj_occupied n g hK0 (i + 1)).1] at hg
      simp only [hlt.le, ↓reduceIte] at hg
      rw [Nat.add_mul, Nat.one_mul]
      omega
  have e0 : pj n g (kk n g - 1 + 1) = pj n g 0 :=
    sRot_pj_congr n g _ _ (by rw [show kk n g - 1 + 1 = kk n g by omega, Nat.mod_self, Nat.zero_mod])
  have hpK := hprog (kk n g - 1) (by omega)
  have hmle : 1 * dmin n g ≤ (kk n g - 1) * dmin n g := Nat.mul_le_mul_right _ (by omega)
  have hlast := hl (kk n g - 1)
  unfold gap at hlast
  rw [e0, sub_mod_eq n _ _ (pj_occupied n g hK0 (kk n g - 1)).1 (pj_occupied n g hK0 0).1] at hlast
  simp only [show ¬ (pj n g (kk n g - 1) ≤ pj n g 0) by omega, ↓reduceIte] at hlast
  have hmul : (kk n g - 1) * dmin n g + dmin n g = kk n g * dmin n g := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ kk n g)]
  have hp := (pj_occupied n g hK0 (kk n g - 1)).1
  have hn : n = kk n g * dmin n g := by omega
  have hdvd : k ∣ n := ⟨dmin n g, by rw [← hK]; exact hn⟩
  have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm hc) hdvd
  omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
