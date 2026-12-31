module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpOcc
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Aperiodic
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpB1Sym

@[expose] public section

/-!
# type B1, blocks of size 2, several leaders: a player exists [Flocchini2013Ring pp.8-9]

Subtask of hub task 2419 (FlocchiniTeams/SetUpLive.lean, `setup_has_player`); hub task 2574.
[Flocchini2013Ring] Algorithmica 65(3) 2013 §3.2 pp.8-9 (Set-Up type B1, p.9).

Branch 2 of `playersB1` (not exactly one leader, blocks of size 2): the players are the robots of
`Q` (mirror in another block, at least three blocks between them on both sides) of minimal view.

* Every block has size 2 (`b1s_kind`), so links alternate (`link (x + 1) = !link x`): there is a
  parity `b` with `link x = false ↔ x % 2 = b`, and `K = kk` is even (`K ≥ 18`).
* Two leaders have equal views (`b1s_two_leaders`); a rotation is excluded, so the configuration is
  symmetric about the computed `axis` (`b1s_refl`, `b1s_axis`) and `mirror i` sits on `a - pj i`
  (`b1s_mirror`).
* The mirror reverses the robots: the robot before `mirror i` is `mirror (i + 1)`, at the same gap
  (`b1q_gap_eq`: the next robot is the first occupied node), so `mirror i + i ≡ σ (mod K)` with
  `σ = mirror 0`; equal gaps give equal links, hence `σ` is odd.
* The robot `j` with `j % 2 = b` and `2j + 7 = σ + K` or `2j + 9 = σ + K` is the last robot of its
  block, its mirror `m` the first of its block, and there are 3 (resp. 4) and `K/2 - 5`
  (resp. `K/2 - 6`) blocks between them (`b1q_arith`, `b1q_three` exhibits the blocks starting
  at offsets 1, 3, 5). So `Q` is nonempty and has a member of minimal view (`b1q_exists_min`).

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| Type B1, blocks of size 2, not exactly one leader: some robot is a Set-Up player | `setup_player_B1_pairs` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Reduction modulo `K` of a number below `2 * K`: if `x < K` then `x % K = x`, otherwise `x % K = x - K`. -/
theorem b1q_mod2 (K x : ℕ) (hx : x < 2 * K) :
    (x < K ∧ x % K = x) ∨ (K ≤ x ∧ x % K = x - K) := by
  rcases Nat.lt_or_ge x K with h | h
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · exact Or.inr ⟨h, by rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]⟩

/-- A nonempty list has an element of minimal `lexLe`-image. -/
theorem b1q_exists_min (f : ℕ → List ℕ) : ∀ l : List ℕ, l ≠ [] →
    ∃ x ∈ l, ∀ y ∈ l, lexLe (f x) (f y) = true
  | [], h => absurd rfl h
  | a :: l, _ => by
    by_cases hl : l = []
    · subst hl
      exact ⟨a, by simp, fun y hy => by simp at hy; subst hy; exact b1s_lexLe_refl _⟩
    obtain ⟨x, hx, hmin⟩ := b1q_exists_min f l hl
    cases h : lexLe (f x) (f a) with
    | true =>
      refine ⟨x, List.mem_cons_of_mem _ hx, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h
      · exact hmin y hy
    | false =>
      have h' := b1s_lexLe_total _ _ h
      refine ⟨a, by simp, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact b1s_lexLe_refl _
      · exact b1s_lexLe_trans _ _ _ h' (hmin y hy)

/-- If `K > 0` and `P 0 = true`, the maximal prefix of `List.range K` on which `P` holds has length at least 1. -/
theorem b1q_run_pos (K : ℕ) (hK : 0 < K) (P : ℕ → Bool) (h : P 0 = true) :
    1 ≤ ((List.range K).takeWhile P).length := by
  by_contra h'
  have h0 : ((List.range K).takeWhile P).length = 0 := by omega
  have := b1s_run_stop P K (by omega)
  rw [h0, h] at this
  simp at this

/-- If `K ≥ 2`, `P 0 = true` and `P 1 = false`, the maximal prefix of `List.range K` on which `P` holds has length exactly 1. -/
theorem b1q_run_one (K : ℕ) (hK : 2 ≤ K) (P : ℕ → Bool) (h0 : P 0 = true) (h1 : P 1 = false) :
    ((List.range K).takeWhile P).length = 1 := by
  have a := b1q_run_pos K (by omega) P h0
  by_contra hne
  have := b1s_run_get P K 1 (by omega)
  rw [h1] at this
  simp at this

/-- If `K > 5` and `P` holds at 1, 3 and 5, then at least three numbers below `K` satisfy `P` (the filter of `List.range K` has length at least 3). -/
theorem b1q_three (K : ℕ) (P : ℕ → Bool) (hK : 5 < K) (h1 : P 1 = true) (h3 : P 3 = true)
    (h5 : P 5 = true) : 3 ≤ ((List.range K).filter P).length := by
  have hsub : [1, 3, 5] ⊆ (List.range K).filter P := by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl <;>
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by assumption⟩
  have := (List.Nodup.subperm (by decide) hsub).length_le
  simpa using this

/-- If `kk n g > 0` and the link at `j` is false, the forward run `fwdRun n g j` is 0. -/
theorem b1q_fwd_zero (n : ℕ) (g : ℕ → ℕ) (j : ℕ)
    (hK0 : 0 < kk n g) (h : link n g j = false) : fwdRun n g j = 0 := by
  unfold fwdRun
  exact b1s_takeWhile_zero _ hK0 (fun t => link n g (j + t)) (by simpa using h)

/-- If `kk n g > 0` and the link at `j` is true, the forward run `fwdRun n g j` is at least 1. -/
theorem b1q_fwd_pos (n : ℕ) (g : ℕ → ℕ) (j : ℕ)
    (hK0 : 0 < kk n g) (h : link n g j = true) : 1 ≤ fwdRun n g j := by
  unfold fwdRun
  exact b1q_run_pos _ hK0 (fun t => link n g (j + t)) (by simpa using h)

/-- If `kk n g ≥ 2`, the link at `j` is true and the link at `j + 1` is false, then `fwdRun n g j = 1`. -/
theorem b1q_fwd_one (n : ℕ) (g : ℕ → ℕ) (j : ℕ)
    (hK2 : 2 ≤ kk n g) (h0 : link n g j = true) (h1 : link n g (j + 1) = false) :
    fwdRun n g j = 1 := by
  unfold fwdRun
  exact b1q_run_one _ hK2 (fun t => link n g (j + t)) (by simpa using h0) (by simpa using h1)

/-- If `kk n g > 0` and the link just before `j` (at `j + kk n g - 1`) is false, the backward run `bwdRun n g j` is 0. -/
theorem b1q_bwd_zero (n : ℕ) (g : ℕ → ℕ) (j : ℕ)
    (hK0 : 0 < kk n g) (h : link n g (j + kk n g - 1) = false) :
    bwdRun n g j = 0 := by
  unfold bwdRun
  exact b1s_takeWhile_zero _ hK0 (fun t => link n g (j + kk n g - 1 - t)) (by simpa using h)

/-- If `kk n g > 0` and the link just before `j` (at `j + kk n g - 1`) is true, the backward run `bwdRun n g j` is at least 1. -/
theorem b1q_bwd_pos (n : ℕ) (g : ℕ → ℕ) (j : ℕ)
    (hK0 : 0 < kk n g) (h : link n g (j + kk n g - 1) = true) :
    1 ≤ bwdRun n g j := by
  unfold bwdRun
  exact b1q_run_pos _ hK0 (fun t => link n g (j + kk n g - 1 - t)) (by simpa using h)

/-- If `kk n g ≥ 2`, the link just before `j` is true and the one before that is false, then `bwdRun n g j = 1`. -/
theorem b1q_bwd_one (n : ℕ) (g : ℕ → ℕ) (j : ℕ)
    (hK2 : 2 ≤ kk n g) (h0 : link n g (j + kk n g - 1) = true)
    (h1 : link n g (j + kk n g - 1 - 1) = false) : bwdRun n g j = 1 := by
  unfold bwdRun
  exact b1q_run_one _ hK2 (fun t => link n g (j + kk n g - 1 - t)) (by simpa using h0)
    (by simpa using h1)

/-- The robot after robot `r` is the first occupied node at distance `d`. -/
theorem b1q_gap_eq (n : ℕ) [NeZero n] (g : ℕ → ℕ) (cnt : ZMod n → ℕ) (hg : ∀ x : ℕ, g x = cnt x)
    (hK2 : 2 ≤ kk n g) (r d : ℕ) (hd0 : 0 < d)
    (hocc : 0 < cnt ((pj n g r : ZMod n) + d))
    (hemp : ∀ t : ℕ, 0 < t → t < d → cnt ((pj n g r : ZMod n) + t) = 0) : gap n g r = d := by
  have hK0 : 0 < kk n g := by omega
  have hgp := gap_pos n g hK2 r
  rcases Nat.lt_trichotomy (gap n g r) d with h | h | h
  · exfalso
    have ho := (pj_occupied n g hK0 (r + 1)).2
    rw [hg, b1s_pj_succ n g hK0 r, hemp _ hgp h] at ho
    exact absurd ho (lt_irrefl 0)
  · exact h
  · exfalso
    have he := between_empty n g r d hd0 h
    rw [hg, b1s_fw_cast] at he
    rw [he] at hocc
    exact absurd hocc (lt_irrefl 0)

/-- The index arithmetic of the chosen robot `j` and its mirror `m` (`m + j ≡ σ`, `σ` odd). -/
theorem b1q_arith (K σ j m b A B C D : ℕ) (hK : 18 ≤ K) (hKe : K % 2 = 0) (hσ : σ % 2 = 1)
    (hσK : σ < K) (hjK : j < K) (hmK : m < K) (hb2 : b < 2) (hmb : m % 2 ≠ b)
    (hj7 : 2 * j + 7 = σ + K ∨ 2 * j + 9 = σ + K) (hmj : m + j = σ ∨ m + j = σ + K)
    (hA : (j + K - 1 < K ∧ A = j + K - 1) ∨ (K ≤ j + K - 1 ∧ A = j + K - 1 - K))
    (hB : (m + 1 < K ∧ B = m + 1) ∨ (K ≤ m + 1 ∧ B = m + 1 - K))
    (hC : (m + K - j < K ∧ C = m + K - j) ∨ (K ≤ m + K - j ∧ C = m + K - j - K))
    (hD : (A + K - B < K ∧ D = A + K - B) ∨ (K ≤ A + K - B ∧ D = A + K - B - K)) :
    m ≠ A ∧ 5 < C ∧ 5 < D ∧ B % 2 = b := by
  omega

/-- Core of `setup_player_B1_pairs` on a counting function `cnt`: for `17 ≤ k < n` coprime to `n`, at most one robot per node, `kk n g = k`, type B1, a leader count different from 1 and blocks of size 2, some robot index `x < kk n g` has `(pj n g x, outward n g x)` in `playersB1 n g`. Proof: links alternate, so `K` is even; two leaders give a mirror symmetry that reverses the robots; a robot `j` with its mirror lies in `Q`, which is nonempty and has a member of minimal view. -/
theorem b1q_core (n k : ℕ) [NeZero n] (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (cnt : ZMod n → ℕ) (hsum : ∑ x, cnt x = k) (g : ℕ → ℕ) (hg : ∀ x : ℕ, g x = cnt x)
    (h1 : ∀ y, cnt y ≤ 1) (hK : kk n g = k) (hB : kind n g = .B1)
    (hL : ((robots n g).filter (leader n g)).length ≠ 1) (h2 : bsize n g 0 = 2) :
    ∃ x < kk n g, (pj n g x, outward n g x) ∈ playersB1 n g := by
  have hn : 0 < n := by omega
  have hK0 : 0 < kk n g := by omega
  have hK2 : 2 ≤ kk n g := by omega
  -- links alternate
  have hbs := b1s_kind n g hB
  have halt : ∀ i < kk n g, link n g (i + kk n g - 1) = !link n g i := by
    intro i hi
    have hb : bsize n g i = 2 := (hbs i hi).trans h2
    unfold bsize at hb
    cases hli : link n g i <;> cases hlp : link n g (i + kk n g - 1)
    · exfalso
      rw [b1q_fwd_zero n g i hK0 hli, b1q_bwd_zero n g i hK0 hlp] at hb
      omega
    · rfl
    · rfl
    · exfalso
      have a := b1q_fwd_pos n g i hK0 hli
      have b := b1q_bwd_pos n g i hK0 hlp
      omega
  have hstep : ∀ x, link n g (x + 1) = !link n g x := by
    intro x
    have e := halt _ (Nat.mod_lt (x + 1) hK0)
    have e1 : ((x + 1) % kk n g + kk n g - 1) % kk n g = x % kk n g := by
      rw [b1s_mod_pred _ _ hK0, show x + 1 + kk n g - 1 = x + kk n g by omega, Nat.add_mod_right]
    rw [b1s_link_congr n g _ x e1, b1s_link_congr n g ((x + 1) % kk n g) (x + 1)
      (Nat.mod_mod _ _)] at e
    rw [e, Bool.not_not]
  have hpar : ∀ x, (link n g x = true ↔ (x % 2 = 0 ↔ link n g 0 = true)) := by
    intro x
    induction x with
    | zero => simp
    | succ x ih =>
      rw [hstep x]
      cases hx : link n g x <;> cases h0 : link n g 0 <;> simp only [hx, h0] at ih ⊢ <;>
        simp at ih ⊢ <;> omega
  obtain ⟨b, hb2, hpb⟩ : ∃ b, b < 2 ∧ ∀ x, (link n g x = true ↔ x % 2 ≠ b) := by
    cases h0 : link n g 0
    · refine ⟨0, by omega, fun x => ?_⟩
      rw [hpar x, h0]; simp
    · refine ⟨1, by omega, fun x => ?_⟩
      rw [hpar x, h0]; simp
  have hT : ∀ x, x % 2 ≠ b → link n g x = true := fun x h => (hpb x).mpr h
  have hF : ∀ x, x % 2 = b → link n g x = false := by
    intro x h
    cases hx : link n g x
    · rfl
    · exact absurd h ((hpb x).mp hx)
  have hT' : ∀ x, link n g x = true → x % 2 ≠ b := fun x h => (hpb x).mp h
  have hF' : ∀ x, link n g x = false → x % 2 = b := by
    intro x h
    by_contra hne
    rw [hT x hne] at h
    simp at h
  have hKe : kk n g % 2 = 0 := by
    have e : link n g (kk n g) = link n g 0 := b1s_link_congr n g _ _ (by simp)
    cases h0 : link n g 0
    · have a := hF' 0 h0
      have c := hF' (kk n g) (by rw [e, h0])
      omega
    · have a := hT' 0 h0
      have c := hT' (kk n g) (by rw [e, h0])
      omega
  have hK18 : 18 ≤ kk n g := by omega
  -- the configuration is symmetric
  obtain ⟨i₁, i₂, hi₁, hi₂, hne, hv⟩ := b1s_two_leaders n g hK0 hL
  have hp1 := (pj_occupied n g hK0 i₁).1
  have hp2 := (pj_occupied n g hK0 i₂).1
  have hpq : ((pj n g i₁ : ℕ) : ZMod n) ≠ pj n g i₂ := fun h =>
    hne (b1s_pj_inj n g hK0 _ _ hi₁ hi₂ (b1s_natCast_inj hp1 hp2 h))
  have hr := b1s_refl n k hc cnt hsum g hg h1 _ _ hpq hv
  have hax := b1s_axis n k hc cnt hsum g hg _ (Nat.mod_lt _ hn) hr
  generalize (pj n g i₁ + pj n g i₂) % n = a0 at hr hax
  have hmir := b1s_mirror n g cnt hg hK0 a0 hax hr
  -- the mirror reverses the order of the robots
  have hms : ∀ i, gap n g (mirror n g (i + 1)) = gap n g i ∧
      (mirror n g (i + 1) + 1) % kk n g = mirror n g i := by
    intro i
    obtain ⟨hmlt, hmP⟩ := hmir (i + 1)
    obtain ⟨hmlt', hmP'⟩ := hmir i
    have hsucc := b1s_pj_succ n g hK0 i
    have hgp := gap_pos n g hK2 i
    have hge : gap n g (mirror n g (i + 1)) = gap n g i := by
      apply b1q_gap_eq n g cnt hg hK2 _ _ hgp
      · rw [hmP, hsucc, show (a0 : ZMod n) - (pj n g i + gap n g i) + gap n g i =
          a0 - pj n g i by ring, hr, ← hg]
        exact (pj_occupied n g hK0 i).2
      · intro t ht0 ht
        rw [hmP, hsucc, show (a0 : ZMod n) - ((pj n g i : ℕ) + (gap n g i : ℕ)) + (t : ℕ) =
          a0 - ((pj n g i : ℕ) + ((gap n g i - t : ℕ) : ZMod n)) by
            rw [Nat.cast_sub ht.le]; ring, hr]
        have := between_empty n g i (gap n g i - t) (by omega) (by omega)
        rwa [hg, b1s_fw_cast] at this
    refine ⟨hge, ?_⟩
    have e : ((pj n g (mirror n g (i + 1) + 1) : ℕ) : ZMod n) = pj n g (mirror n g i) := by
      rw [b1s_pj_succ n g hK0 (mirror n g (i + 1)), hge, hmP, hmP', hsucc]; ring
    have e2 := b1s_natCast_inj (pj_occupied n g hK0 _).1 (pj_occupied n g hK0 _).1 e
    rw [b1s_pj_congr n g _ ((mirror n g (i + 1) + 1) % kk n g) (Nat.mod_mod _ _).symm] at e2
    exact b1s_pj_inj n g hK0 _ _ (Nat.mod_lt _ hK0) hmlt' e2
  have hsig : ∀ i, (mirror n g i + i) % kk n g = mirror n g 0 := by
    intro i
    induction i with
    | zero => simpa using Nat.mod_eq_of_lt (hmir 0).1
    | succ i ih =>
      rw [show mirror n g (i + 1) + (i + 1) = (mirror n g (i + 1) + 1) + i by ring,
        ← Nat.mod_add_mod, (hms i).2, ih]
  -- `σ = mirror 0` is odd
  have hσK := (hmir 0).1
  have hσ : mirror n g 0 % 2 = 1 := by
    obtain ⟨hg1, hm1⟩ := hms 0
    have hl1 : link n g (mirror n g (0 + 1)) = link n g 0 := by unfold link; rw [hg1]
    have hm1K := (hmir (0 + 1)).1
    have hpm : mirror n g (0 + 1) % 2 = 0 := by
      cases h0 : link n g 0
      · have a := hF' 0 h0
        have c := hF' _ (by rw [hl1, h0])
        omega
      · have a := hT' 0 h0
        have c := hT' _ (by rw [hl1, h0])
        omega
    rcases b1q_mod2 (kk n g) (mirror n g (0 + 1) + 1) (by omega) with ⟨_, h⟩ | ⟨_, h⟩ <;>
      rw [h] at hm1 <;> omega
  -- the chosen robot
  obtain ⟨j, hjK, hjb, hj7⟩ : ∃ j, j < kk n g ∧ j % 2 = b ∧
      (2 * j + 7 = mirror n g 0 + kk n g ∨ 2 * j + 9 = mirror n g 0 + kk n g) := by
    by_cases h : ((mirror n g 0 + kk n g - 7) / 2) % 2 = b
    · exact ⟨(mirror n g 0 + kk n g - 7) / 2, by omega, h, by omega⟩
    · exact ⟨(mirror n g 0 + kk n g - 9) / 2, by omega, by omega, by omega⟩
  obtain ⟨hmK, -⟩ := hmir j
  have hmj := hsig j
  generalize mirror n g 0 = σ at hσ hσK hj7 hmj
  generalize hm : mirror n g j = m at hmK hmj
  have hmj' := b1q_mod2 (kk n g) (m + j) (by omega)
  have hmb : m % 2 ≠ b := by omega
  -- blocks of the two robots
  have hfirstT : ∀ x, x % 2 ≠ b → firstOf n g x = x % kk n g := by
    intro x hx
    unfold firstOf
    rw [b1q_bwd_zero n g x hK0 (hF _ (by omega)), Nat.sub_zero, Nat.add_mod_right]
  have hfj : firstOf n g j = (j + kk n g - 1) % kk n g := by
    unfold firstOf
    rw [b1q_bwd_one n g j hK2 (hT _ (by omega)) (hF _ (by omega))]
  have hlj : lastOf n g j = j := by
    unfold lastOf
    rw [b1q_fwd_zero n g j hK0 (hF _ hjb), Nat.add_zero, Nat.mod_eq_of_lt hjK]
  have hfm : firstOf n g m = m := by rw [hfirstT m hmb, Nat.mod_eq_of_lt hmK]
  have hlm : lastOf n g m = (m + 1) % kk n g := by
    unfold lastOf
    rw [b1q_fwd_one n g m hK2 (hT _ hmb) (hF _ (by omega))]
  have hA := b1q_mod2 (kk n g) (j + kk n g - 1) (by omega)
  have hB' := b1q_mod2 (kk n g) (m + 1) (by omega)
  have hC := b1q_mod2 (kk n g) (m + kk n g - j) (by omega)
  have hD := b1q_mod2 (kk n g) ((j + kk n g - 1) % kk n g + kk n g - (m + 1) % kk n g)
    (by rcases hA with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> omega)
  obtain ⟨hmA, hC5, hD5, hBb⟩ := b1q_arith _ _ _ _ _ _ _ _ _ hK18 hKe hσ hσK hjK hmK hb2 hmb
    hj7 (by rcases hmj' with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [hmj] at e <;> omega) hA hB' hC hD
  clear hA hB' hC hD hmj' hj7
  have hjQ : j ∈ (robots n g).filter fun j =>
      firstOf n g (mirror n g j) != firstOf n g j &&
        decide (3 ≤ blocksBetween n g j (mirror n g j)) &&
          decide (3 ≤ blocksBetween n g (mirror n g j) j) := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hjK, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    rw [hm, hfm, hfj]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · omega
    · unfold blocksBetween
      rw [hfm, hlj]
      have hP : ∀ t, t % 2 = 1 → t < (m + kk n g - j) % kk n g →
          (decide (0 < t) && decide (t < (m + kk n g - j) % kk n g) &&
            (firstOf n g (j + t) == (j + t) % kk n g)) = true := by
        intro t ht1 ht2
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨⟨by omega, ht2⟩, hfirstT _ (by omega)⟩
      refine b1q_three _ _ (by omega) ?_ ?_ ?_
      · exact hP 1 rfl (by omega)
      · exact hP 3 rfl (by omega)
      · exact hP 5 rfl (by omega)
    · unfold blocksBetween
      rw [hfj, hlm]
      have hP : ∀ t, t % 2 = 1 →
          t < ((j + kk n g - 1) % kk n g + kk n g - (m + 1) % kk n g) % kk n g →
          (decide (0 < t) &&
            decide (t < ((j + kk n g - 1) % kk n g + kk n g - (m + 1) % kk n g) % kk n g) &&
            (firstOf n g ((m + 1) % kk n g + t) == ((m + 1) % kk n g + t) % kk n g)) = true := by
        intro t ht1 ht2
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨⟨by omega, ht2⟩, hfirstT _ (by omega)⟩
      refine b1q_three _ _ (by omega) ?_ ?_ ?_
      · exact hP 1 rfl (by omega)
      · exact hP 3 rfl (by omega)
      · exact hP 5 rfl (by omega)
  obtain ⟨x, hx, hmin⟩ := b1q_exists_min (rview n g) _ (List.ne_nil_of_mem hjQ)
  refine ⟨x, by simpa [robots] using (List.mem_filter.mp hx).1, ?_⟩
  unfold playersB1
  simp only [hL, h2, ↓reduceIte]
  exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, List.all_eq_true.mpr hmin⟩, rfl⟩

/-- Type B1, blocks of size 2, not exactly one leader: some robot is a Set-Up player. -/
theorem setup_player_B1_pairs (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1)
    (hB : kind n (cfgOf c) = .B1)
    (hL : ((robots n (cfgOf c)).filter (leader n (cfgOf c))).length ≠ 1)
    (h2 : bsize n (cfgOf c) 0 = 2) :
    ∃ i : Fin k, ∃ y < n, ((c i).val, y) ∈ setupPlayers n (cfgOf c) := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hsum : ∑ y : ZMod n, ringCount c y = k := by
    have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
      (fun j _ => Finset.mem_univ (c j))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have h1 : ∀ y : ZMod n, ringCount c y ≤ 1 := by
    intro y
    have := hfree y.val (ZMod.val_lt y)
    unfold cfgOf at this
    rwa [ZMod.natCast_zmod_val] at this
  have hKk := kk_cfgOf n k hn c hfree
  obtain ⟨x, -, hx⟩ := b1q_core n k hk hkn hc (ringCount c) hsum (cfgOf c) (fun _ => rfl) h1
    hKk hB hL h2
  have hK : 0 < kk n (cfgOf c) := by omega
  obtain ⟨hlt, hpos⟩ := pj_occupied n (cfgOf c) hK x
  have hy : outward n (cfgOf c) x < n := by
    unfold outward bw fw
    split <;> exact Nat.mod_lt _ hn
  have hsp : setupPlayers n (cfgOf c) = playersB1 n (cfgOf c) := by
    unfold setupPlayers; rw [hB]
  rw [hsp]
  generalize pj n (cfgOf c) x = p at hlt hpos hx
  unfold cfgOf ringCount at hpos
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  refine ⟨i, outward n (cfgOf c) x, hy, ?_⟩
  rw [hi, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  exact hx

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
