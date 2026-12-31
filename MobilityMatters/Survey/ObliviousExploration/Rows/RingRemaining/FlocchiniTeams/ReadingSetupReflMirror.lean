module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpB1Leader
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpSafeA
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupRot
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ReadingSetupReflBlocks

@[expose] public section

/-!
# Leaders are border robots; mirror and blocksBetween under the reflection `z ↦ -z`

Subtask of hub task 2512 (FlocchiniTeams/ReadingSetupRefl.lean, `setupPlayers_refl`).
[Flocchini2013Ring] Algorithmica 65(3) 2013, Section 3 (Set-Up types pp.8-9, Tower-Creation p.15).
`g'` is the reflection `fun z => g (bw n 0 z)`; robot `j` of `g'` is robot `c + kk - j % kk` of `g` (`sRefl_index`).

Proofs.
* `sRefl_leader_border`: generalises `LeaderBorderB1.leader_not_interior` (SetUpB1Leader.lean,
  `dmin = 1`) to any interdistance `d`.  Inside a chain of links the occupancy is exactly the multiples
  of `d` and the cell after it is empty (`sRLB_chain`, `sRLB_pat`; a chain of fewer than `kk` links
  spans less than `n`, `sRLB_chain_lt`).  If both links of `j` hold and its view is its forward
  sequence, robot `j - 1` reads one more robot before the gap after the block, so `seqF` of `j - 1` is
  strictly larger, against `leader j`; dually with robot `j + 1` for the backward sequence.
* `sRefl_mirror`: the axis of `g` is unique (`sRot_sym_unique`, from `reflection_unique`), the
  reflected configuration is symmetric about `-axis g` (`sRM_sym_refl`), so `axis g = -(axis g')`;
  both mirrors are read through `sRot_mirror_spec` and the index identity is checked in `ZMod`.
* `sRefl_blocksBetween`: both sides are counts over `t ∈ (0, D)` with the same
  `D = (firstOf (σ j) + kk - lastOf (σ j')) % kk` (`sRBB_bb_card`).  First robots of `g'` are last
  robots of `g` (`sRefl_firstOf`); a robot is last iff its forward link is broken and first iff its
  backward link is broken (`sRBB_last_iff`, `sRBB_first_iff`).  After `t ↦ D - t` the left side counts
  last robots and the right side first robots strictly between the last robot `lastOf (σ j')` and the
  first robot `firstOf (σ j)`; these counts agree (`sRBB_shift`).

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| a leader is not inside its block | `sRefl_leader_border` | PROVED | propext, Classical.choice, Quot.sound |
| mirror commutes with the reflection | `sRefl_mirror` | PROVED | propext, Classical.choice, Quot.sound |
| blocksBetween reverses its arguments | `sRefl_blocksBetween` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Under `hn : 0 < n` and `hfree : ∀ z < n, g z ≤ 1` (no towers below `n`), the entry at index `t < n` of the forward occupancy sequence `seqF n g x` is `g (fw n x t)`: the `min _ 2` cap in `seqF` does not bite under `hfree`. -/
theorem sRLB_sF (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hfree : ∀ z < n, g z ≤ 1) (x t : ℕ)
    (ht : t < n) : (seqF n g x)[t]? = some (g (fw n x t)) := by
  have h1 := hfree _ (Nat.mod_lt (x + t) hn)
  simp only [seqF, List.getElem?_map, List.getElem?_range ht, Option.map_some]
  congr 1
  unfold fw at h1 ⊢
  omega

/-- Under `hn : 0 < n` and `hfree : ∀ z < n, g z ≤ 1` (no towers below `n`), the entry at index `t < n` of the backward occupancy sequence `seqB n g x` is `g (bw n x t)`: the `min _ 2` cap in `seqB` does not bite under `hfree`. -/
theorem sRLB_sB (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hfree : ∀ z < n, g z ≤ 1) (x t : ℕ)
    (ht : t < n) : (seqB n g x)[t]? = some (g (bw n x t)) := by
  have h1 := hfree _ (Nat.mod_lt (x + n - t % n) hn)
  simp only [seqB, List.getElem?_map, List.getElem?_range ht, Option.map_some]
  congr 1
  unfold bw at h1 ⊢
  omega

/-- Stepping `t` nodes backward from the node `a` steps forward from `x` is the node `a - t` steps forward from `x`, for `t ≤ a` and `t < n`. -/
theorem sRLB_bw_fw (n x a t : ℕ) (hta : t ≤ a) (htn : t < n) :
    bw n (fw n x a) t = fw n x (a - t) := by
  unfold bw fw
  rw [Nat.mod_eq_of_lt htn]
  have : (x + a) % n + n - t = (x + a) % n + (n - t) := by omega
  rw [this, Nat.mod_add_mod, show x + a + (n - t) = x + (a - t) + n by omega, Nat.add_mod_right]

/-- If `link n g r = true`, i.e. `gap n g r == dmin n g`, then the gap from robot `r` to the next robot equals the interdistance `dmin n g`. -/
theorem sRLB_gap_eq (n : ℕ) (g : ℕ → ℕ) (r : ℕ) (h : link n g r = true) :
    gap n g r = dmin n g := by simpa [link] using h

/-- If `0 < kk n g` and `link n g r = false`, then the gap from robot `r` to the next robot strictly exceeds the interdistance `dmin n g` (the interdistance is a lower bound on every gap, and a broken link means the gap is not equal to it). -/
theorem sRLB_gap_gt (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (r : ℕ) (h : link n g r = false) :
    dmin n g < gap n g r :=
  lt_of_le_of_ne (dmin_le_gap n g hK r) (fun e => by simp [link, e] at h)

/-- If `0 < kk n g` and the links `i, i + 1, …, i + m - 1` are all `true` (each successive gap equals `dmin n g`), then for every `q ≤ m` the occupied node `pj n g (i + q)` is `q * dmin n g` forward steps from `pj n g i`. -/
theorem sRLB_chain (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (i m : ℕ)
    (h : ∀ s < m, link n g (i + s) = true) :
    ∀ q ≤ m, pj n g (i + q) = fw n (pj n g i) (q * dmin n g) := by
  intro q
  induction q with
  | zero => intro _; simp [fw, Nat.mod_eq_of_lt (pj_occupied n g hK i).1]
  | succ q ih =>
    intro hq
    rw [← Nat.add_assoc, LeaderBorderB1.pj_succ n g hK, sRLB_gap_eq n g _ (h q (by omega)),
      ih (by omega), LeaderBorderB1.fw_fw, Nat.succ_mul]

/-- Under `0 < kk n g`, `hfree : ∀ z < n, g z ≤ 1` (no towers below `n`) and `0 < dmin n g`, if the links `i, …, i + m - 1` are all `true`, then for `u < m * dmin n g + gap n g (i + m)` the occupancy at `u` forward steps from `pj n g i` is `1` exactly when `u ≤ m * dmin n g` and `dmin n g` divides `u` (a robot position of the chain), and `0` otherwise (the empty cells between chain robots and after the chain, before the next robot). -/
theorem sRLB_pat (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (hfree : ∀ z < n, g z ≤ 1)
    (hd : 0 < dmin n g) (i m : ℕ) (h : ∀ s < m, link n g (i + s) = true) (u : ℕ)
    (hu : u < m * dmin n g + gap n g (i + m)) :
    g (fw n (pj n g i) u) = if u ≤ m * dmin n g ∧ u % dmin n g = 0 then 1 else 0 := by
  have occ1 : ∀ x, g (pj n g x) = 1 := fun x => by
    have h1 := pj_occupied n g hK x
    have h2 := hfree _ h1.1
    omega
  have ch := sRLB_chain n g hK i m h
  by_cases hle : u ≤ m * dmin n g
  · have hq : u / dmin n g ≤ m := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hle)
    have hdecomp : u / dmin n g * dmin n g + u % dmin n g = u := Nat.div_add_mod' u (dmin n g)
    have e : fw n (pj n g i) u = fw n (pj n g (i + u / dmin n g)) (u % dmin n g) := by
      rw [ch _ hq, LeaderBorderB1.fw_fw, hdecomp]
    rw [e]
    by_cases hr : u % dmin n g = 0
    · rw [hr, if_pos ⟨hle, rfl⟩]
      simp [fw, Nat.mod_eq_of_lt (pj_occupied n g hK _).1, occ1]
    · rw [if_neg (by tauto)]
      have hqm : u / dmin n g < m := by
        rcases lt_or_eq_of_le hq with h' | h'
        · exact h'
        · exfalso; rw [h'] at hdecomp; omega
      have hg := sRLB_gap_eq n g _ (h _ hqm)
      exact between_empty n g _ _ (Nat.pos_of_ne_zero hr) (by rw [hg]; exact Nat.mod_lt _ hd)
  · rw [if_neg (by tauto)]
    have e : fw n (pj n g i) u = fw n (pj n g (i + m)) (u - m * dmin n g) := by
      rw [ch m le_rfl, LeaderBorderB1.fw_fw]; congr 1; omega
    rw [e]
    exact between_empty _ _ _ _ (by omega) (by omega)

/-- A chain of `m < kk n g` links, with `0 < kk n g`, spans less than the whole ring: `m * dmin n g < n`. -/
theorem sRLB_chain_lt (n : ℕ) (g : ℕ → ℕ) (hK : 0 < kk n g) (i m : ℕ)
    (h : ∀ s < m, link n g (i + s) = true) (hm : m < kk n g) : m * dmin n g < n := by
  classical
  by_contra hc
  replace hc := Nat.le_of_not_lt hc
  have hex : ∃ q, n ≤ q * dmin n g := ⟨m, hc⟩
  have hq : n ≤ Nat.find hex * dmin n g := Nat.find_spec hex
  have hqm : Nat.find hex ≤ m := Nat.find_min' hex hc
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (pj_occupied n g hK 0).1
  have hq0 : 0 < Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0] at hq; simp at hq; omega
    · exact h0
  have hq1 : ¬ n ≤ (Nat.find hex - 1) * dmin n g := Nat.find_min hex (by omega)
  have hqd : Nat.find hex * dmin n g = (Nat.find hex - 1) * dmin n g + dmin n g := by
    rw [← Nat.succ_mul]; congr 1; omega
  have e := sRLB_chain n g hK i m h _ hqm
  have e2 : fw n (pj n g i) (Nat.find hex * dmin n g) =
      fw n (pj n g i) (Nat.find hex * dmin n g - n) := by
    unfold fw
    rw [show pj n g i + Nat.find hex * dmin n g = pj n g i + (Nat.find hex * dmin n g - n) + n by
      omega, Nat.add_mod_right]
  rw [e2] at e
  by_cases hr : Nat.find hex * dmin n g - n = 0
  · rw [hr] at e
    simp only [fw, Nat.add_zero, Nat.mod_eq_of_lt (pj_occupied n g hK i).1] at e
    have h1 := pj_inj n g hK _ _ e
    have h3 := Nat.sub_mod_eq_zero_of_mod_eq h1
    rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by omega)] at h3
    omega
  · have hg := sRLB_gap_eq n g i (by simpa using h 0 (by omega))
    have := between_empty n g i (Nat.find hex * dmin n g - n) (by omega) (by omega)
    rw [← e] at this
    have := (pj_occupied n g hK (i + Nat.find hex)).2
    omega

/-- Under `hfree : ∀ z < n, g z ≤ 1` (no towers below `n`), `2 ≤ kk n g` and the existence of a broken link (`hbr`), a leader `j < kk n g` (whose view `rview n g j` is lexicographically maximal) is a border robot of its block: either its forward link `link n g j` or its backward link `link n g (j + kk n g - 1)` is `false`. -/
theorem sRefl_leader_border (n : ℕ) (g : ℕ → ℕ) (hfree : ∀ z < n, g z ≤ 1) (hK : 2 ≤ kk n g)
    (hbr : ∃ j, link n g j = false) (j : ℕ) (hj : j < kk n g) (hl : leader n g j = true) :
    link n g j = false ∨ link n g (j + kk n g - 1) = false := by
  have hK0 : 0 < kk n g := by omega
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (pj_occupied n g hK0 0).1
  cases hlink : link n g j
  · exact Or.inl rfl
  cases hb : link n g (j + kk n g - 1)
  · exact Or.inr rfl
  exfalso
  have hd : 0 < dmin n g := by rw [← sRLB_gap_eq n g j hlink]; exact gap_pos n g hK j
  have hlead : ∀ j', lexLe (rview n g j') (rview n g j) = true := by
    intro j'
    rw [← LeaderBorderB1.rview_mod n g j']
    unfold leader at hl
    rw [List.all_eq_true] at hl
    exact hl _ (List.mem_range.mpr (Nat.mod_lt _ hK0))
  have gp := gap_pos n g hK
  obtain ⟨hF0, hF1, hF2⟩ := sRB_fwd_spec n g j
  obtain ⟨hB0, hB1, hB2⟩ := sRB_bwd_spec n g j
  have hsum := sRB_sum_lt n g hK0 hbr j
  have hFpos : 0 < fwdRun n g j := by
    rcases Nat.eq_zero_or_pos (fwdRun n g j) with h0 | h0
    · have := hF2 (by omega); rw [h0, Nat.add_zero, hlink] at this; exact absurd this (by simp)
    · exact h0
  have hBpos : 0 < bwdRun n g j := by
    rcases Nat.eq_zero_or_pos (bwdRun n g j) with h0 | h0
    · have := hB2 (by omega); rw [h0, Nat.sub_zero, hb] at this; exact absurd this (by simp)
    · exact h0
  have hF3 := hF2 (by omega)
  have hB3 := hB2 (by omega)
  generalize fwdRun n g j = F at *
  generalize bwdRun n g j = B at *
  cases hcase : lexLe (seqF n g (pj n g j)) (seqB n g (pj n g j)) with
  | false =>
    have hX : rview n g j = seqF n g (pj n g j) := by
      simp only [rview, viewAt, vmax, hcase]; rfl
    have hi : ∀ s < F + 1, link n g (j + kk n g - 1 + s) = true := by
      intro s hs
      rcases Nat.eq_zero_or_pos s with rfl | hs0
      · simpa using hb
      · rw [show j + kk n g - 1 + s = j + (s - 1) + kk n g by omega,
          LeaderBorderB1.link_addK]
        exact hF1 _ (by omega)
    have hM := sRLB_chain_lt n g hK0 _ (F + 1) hi (by omega)
    have pA := sRLB_pat n g hK0 hfree hd _ (F + 1) hi
    have pX := sRLB_pat n g hK0 hfree hd j F hF1
    have hgF := sRLB_gap_gt n g hK0 _ hF3
    have hFd : (F + 1) * (dmin n g) = F * (dmin n g) + (dmin n g) := Nat.succ_mul F _
    have gA := gp (j + kk n g - 1 + (F + 1))
    have hfalse : lexLe (seqF n g (pj n g (j + kk n g - 1))) (seqF n g (pj n g j)) = false := by
      apply LeaderBorderB1.lexLe_false ((F + 1) * (dmin n g))
      · intro t ht
        rw [sRLB_sF n g hn hfree _ _ (by omega), sRLB_sF n g hn hfree _ _ (by omega),
          pA t (by omega), pX t (by omega)]
        have key : t % (dmin n g) = 0 → t ≤ F * (dmin n g) := by
          intro h0
          have h1 := Nat.div_add_mod' t (dmin n g)
          rw [h0, Nat.add_zero] at h1
          have h2 : t / (dmin n g) < F + 1 := (Nat.div_lt_iff_lt_mul hd).mpr ht
          have h3 : t / (dmin n g) * (dmin n g) ≤ F * (dmin n g) := Nat.mul_le_mul_right (dmin n g) (by omega)
          omega
        by_cases h0 : t % (dmin n g) = 0
        · have := key h0
          rw [if_pos ⟨by omega, h0⟩, if_pos ⟨this, h0⟩]
        · rw [if_neg (by tauto), if_neg (by tauto)]
      · rw [sRLB_sF n g hn hfree _ _ (by omega), pA _ (by omega), if_pos ⟨le_rfl, Nat.mul_mod_left _ _⟩]
      · rw [sRLB_sF n g hn hfree _ _ (by omega), pX _ (by omega), if_neg (by omega)]
    have hl' := hlead (j + kk n g - 1)
    have hv : rview n g (j + kk n g - 1) =
        vmax (seqF n g (pj n g (j + kk n g - 1))) (seqB n g (pj n g (j + kk n g - 1))) := rfl
    rw [hX, hv] at hl'
    have htrue := LeaderBorderB1.lexLe_trans _ _ _ (LeaderBorderB1.lexLe_vmax_left _ _) hl'
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  | true =>
    have hX : rview n g j = seqB n g (pj n g j) := by
      simp only [rview, viewAt, vmax, hcase]; rfl
    have hi : ∀ s < B + 1, link n g (j + kk n g - B + s) = true := by
      intro s hs
      rcases Nat.lt_or_ge s B with hsB | hsB
      · rw [show j + kk n g - B + s = j + kk n g - 1 - (B - 1 - s) by omega]
        exact hB1 _ (by omega)
      · rw [show j + kk n g - B + s = j + kk n g by omega, LeaderBorderB1.link_addK]
        exact hlink
    have hM := sRLB_chain_lt n g hK0 _ (B + 1) hi (by omega)
    have ch := sRLB_chain n g hK0 _ (B + 1) hi
    have pat := sRLB_pat n g hK0 hfree hd _ (B + 1) hi
    have gA := gp (j + kk n g - B + (B + 1))
    have hBd : (B + 1) * (dmin n g) = B * (dmin n g) + (dmin n g) := Nat.succ_mul B _
    have eJ : pj n g j = fw n (pj n g (j + kk n g - B)) (B * (dmin n g)) := by
      rw [← ch B (by omega), show j + kk n g - B + B = j + kk n g by omega,
        LeaderBorderB1.pj_addK]
    have eJ1 : pj n g (j + 1) = fw n (pj n g (j + kk n g - B)) ((B + 1) * (dmin n g)) := by
      rw [← ch (B + 1) le_rfl, show j + kk n g - B + (B + 1) = j + 1 + kk n g by omega,
        LeaderBorderB1.pj_addK]
    have e0 := LeaderBorderB1.pj_succ n g hK0 (j + kk n g - 1 - B)
    rw [show j + kk n g - 1 - B + 1 = j + kk n g - B by omega] at e0
    have hG := sRLB_gap_gt n g hK0 _ hB3
    have pA : ∀ t ≤ (B + 1) * (dmin n g), g (bw n (pj n g (j + 1)) t) =
        if (B + 1) * (dmin n g) - t ≤ (B + 1) * (dmin n g) ∧ ((B + 1) * (dmin n g) - t) % (dmin n g) = 0 then 1 else 0 := by
      intro t ht
      rw [eJ1, sRLB_bw_fw _ _ _ _ ht (by omega)]
      exact pat _ (by omega)
    have pX1 : ∀ t ≤ B * (dmin n g), g (bw n (pj n g j) t) =
        if B * (dmin n g) - t ≤ (B + 1) * (dmin n g) ∧ (B * (dmin n g) - t) % (dmin n g) = 0 then 1 else 0 := by
      intro t ht
      rw [eJ, sRLB_bw_fw _ _ _ _ ht (by omega)]
      exact pat _ (by omega)
    have pX2 : ∀ t, B * (dmin n g) < t → t ≤ (B + 1) * (dmin n g) → g (bw n (pj n g j) t) = 0 := by
      intro t ht1 ht2
      rw [eJ, e0, LeaderBorderB1.fw_fw, sRLB_bw_fw _ _ _ _ (by omega) (by omega)]
      exact between_empty _ _ _ _ (by omega) (by omega)
    have hfalse : lexLe (seqB n g (pj n g (j + 1))) (seqB n g (pj n g j)) = false := by
      apply LeaderBorderB1.lexLe_false ((B + 1) * (dmin n g))
      · intro t ht
        rw [sRLB_sB n g hn hfree _ _ (by omega), sRLB_sB n g hn hfree _ _ (by omega),
          pA t (by omega)]
        by_cases htB : t ≤ B * (dmin n g)
        · rw [pX1 t htB, show (B + 1) * (dmin n g) - t = (B * (dmin n g) - t) + (dmin n g) by omega, Nat.add_mod_right]
          by_cases h0 : (B * (dmin n g) - t) % (dmin n g) = 0
          · rw [if_pos ⟨by omega, h0⟩, if_pos ⟨by omega, h0⟩]
          · rw [if_neg (by tauto), if_neg (by tauto)]
        · rw [pX2 t (by omega) (by omega), if_neg]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [sRLB_sB n g hn hfree _ _ (by omega), pA _ le_rfl, Nat.sub_self, if_pos ⟨by omega, by simp⟩]
      · rw [sRLB_sB n g hn hfree _ _ (by omega), pX2 _ (by omega) le_rfl]
    have hl' := hlead (j + 1)
    have hv : rview n g (j + 1) =
        vmax (seqF n g (pj n g (j + 1))) (seqB n g (pj n g (j + 1))) := rfl
    rw [hX, hv] at hl'
    have htrue := LeaderBorderB1.lexLe_trans _ _ _ (LeaderBorderB1.lexLe_vmax_right _ _) hl'
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse

/-- The reflection `z ↦ -z` sends an axis `b` of `g'` to the axis `-b` of `g`. -/
theorem sRM_sym_refl (n : ℕ) [NeZero n] (g : ℕ → ℕ) (b : ℕ) :
    sRotSym n (fun z => g (bw n 0 z)) b ↔ sRotSym n g (-(b : ZMod n)).val := by
  rw [sRot_sym_zmod, sRot_sym_zmod, ZMod.natCast_zmod_val]
  have e : ∀ w : ZMod n, g (bw n 0 w.val) = g (-w).val := by
    intro w
    congr 1
    apply fb_cast_inj (sRot_bw_lt n _ _) (ZMod.val_lt _)
    rw [sRot_bw_cast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; simp
  simp only [e]
  constructor
  · intro h w
    have := h (-w)
    rw [show -((b : ZMod n) - -w) = -(b : ZMod n) - w by ring, neg_neg] at this
    exact this
  · intro h z
    have := h (-z)
    rw [show -(b : ZMod n) - -z = -((b : ZMod n) - z) by ring] at this
    exact this

/-- For the reflected configuration `fun z => g (bw n 0 z)` (with `17 ≤ k`, `k < n`, `Nat.Coprime n k`, `∑ z ∈ Finset.range n, g z = k`, `hfree : ∀ z < n, g z ≤ 1`, `c < kk n g`, the same number of robots `hK`, the index identity `hσ` relating `pj` of the reflection to `bw n 0` of `pj n g (c + kk n g - j % kk n g)`, and a symmetry `hsym` of `g`), the mirror of `j` in the reflection is `c + kk n g - mirror n g (c + kk n g - j % kk n g)`, reduced mod `kk n g`. -/
theorem sRefl_mirror (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (g : ℕ → ℕ) (hsum : ∑ z ∈ Finset.range n, g z = k) (hfree : ∀ z < n, g z ≤ 1)
    (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g)))
    (hsym : ∃ a < n, ∀ x < n, g (bw n a x) = g x) (j : ℕ) :
    mirror n (fun z => g (bw n 0 z)) j = (c + kk n g - mirror n g (c + kk n g - j % kk n g)) % kk n g := by
  rename_i hcop
  have : NeZero n := ⟨by omega⟩
  have hs := fb_sum_zmod n k g hsum
  have hkk : kk n g = k := (filter_length_eq_sum g n hfree).trans hsum
  have hk0 : 0 < kk n g := by omega
  have hk' : 0 < kk n (fun z => g (bw n 0 z)) := hK ▸ hk0
  have hax := sRot_axis_spec n g hsym
  have hsym' : ∃ b < n, sRotSym n (fun z => g (bw n 0 z)) b := by
    refine ⟨(-((axis n g : ℕ) : ZMod n)).val, ZMod.val_lt _, ?_⟩
    rw [sRM_sym_refl, ZMod.natCast_zmod_val, neg_neg, ZMod.val_natCast, Nat.mod_eq_of_lt hax.1]
    exact hax.2
  have hax' := sRot_axis_spec n (fun z => g (bw n 0 z)) hsym'
  have hrel : axis n g = (-((axis n (fun z => g (bw n 0 z)) : ℕ) : ZMod n)).val :=
    sRot_sym_unique hcop g hs _ _ hax.1 (ZMod.val_lt _) hax.2 ((sRM_sym_refl n g _).1 hax'.2)
  set J := c + kk n g - j % kk n g with hJ
  set M := mirror n g J with hM
  obtain ⟨hm', hpm'⟩ := sRot_mirror_spec n (fun z => g (bw n 0 z)) hk' hax'.2 j
  obtain ⟨hm, hpm⟩ := sRot_mirror_spec n g hk0 hax.2 J
  have hR : (c + kk n g - M) % kk n g < kk n g := Nat.mod_lt _ hk0
  have hpre : (c + kk n g - ((c + kk n g - M) % kk n g) % kk n g) % kk n g = M % kk n g :=
    sRB_pre _ c M hk0 hm
  have key : pj n (fun z => g (bw n 0 z)) ((c + kk n g - M) % kk n g) =
      pj n (fun z => g (bw n 0 z)) (mirror n (fun z => g (bw n 0 z)) j) := by
    rw [hpm', hσ, hσ, sRot_pj_congr n g _ M hpre, hpm]
    apply fb_cast_inj (sRot_bw_lt n _ _) (sRot_bw_lt n _ _)
    rw [sRot_bw_cast, sRot_bw_cast, sRot_bw_cast, sRot_bw_cast, hrel, ZMod.natCast_zmod_val]
    ring
  have := sRot_pj_mod_inj n _ hk' _ _ key
  rw [Nat.mod_eq_of_lt (hK ▸ hR : (c + kk n g - M) % kk n g < kk n (fun z => g (bw n 0 z))),
    Nat.mod_eq_of_lt hm'] at this
  exact this.symm

/-- For `D ≤ K`, the number of `t < K` with `0 < t < D` and `p t = true` (counted as a filtered list of `List.range K`) equals the cardinality of the finset `{t ∈ Finset.Ioo 0 D | p t = true}`. -/
theorem sRBB_list_card (K D : ℕ) (hD : D ≤ K) (p : ℕ → Bool) :
    ((List.range K).filter fun t => decide (0 < t) && decide (t < D) && p t).length =
      ((Finset.Ioo 0 D).filter fun t => p t = true).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _), List.toFinset_filter,
    List.toFinset_range]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, ⟨h1, h2⟩, h3⟩

/-- The cardinality of `{t ∈ Finset.Ioo 0 D | p t = true}` equals the sum over `i ∈ Finset.range D` of the indicator `1` if `0 < i ∧ p i = true` and `0` otherwise. -/
theorem sRBB_card_sum (D : ℕ) (p : ℕ → Bool) :
    ((Finset.Ioo 0 D).filter fun t => p t = true).card =
      ∑ i ∈ Finset.range D, if 0 < i ∧ p i = true then 1 else 0 := by
  rw [← Finset.card_filter]
  congr 1
  ext t; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range]; tauto

theorem sRBB_shift (f l : ℕ → Bool) (hfl : ∀ u, f (u + 1) = l u) (hl0 : l 0 = true) (D : ℕ)
    (hfD : 0 < D → f D = true) :
    ((Finset.Ioo 0 D).filter fun t => f t = true).card =
      ((Finset.Ioo 0 D).filter fun t => l t = true).card := by
  rcases D with _ | _ | m
  · rfl
  · rfl
  rw [sRBB_card_sum, sRBB_card_sum]
  have hm : l (m + 1) = true := by rw [← hfl]; exact hfD (by omega)
  have e1 : (∑ i ∈ Finset.range (m + 2), if 0 < i ∧ f i = true then 1 else 0) =
      ∑ i ∈ Finset.range (m + 1), if l i = true then 1 else 0 := by
    rw [Finset.sum_range_succ']
    simp only [lt_irrefl, false_and, ite_false, add_zero, Nat.succ_pos, true_and, hfl]
  have e2 : (∑ i ∈ Finset.range (m + 2), if 0 < i ∧ l i = true then 1 else 0) =
      (∑ i ∈ Finset.range (m + 1), if 0 < i ∧ l i = true then 1 else 0) + 1 := by
    rw [Finset.sum_range_succ]; simp [hm]
  have e3 : (∑ i ∈ Finset.range (m + 1), if l i = true then 1 else 0) =
      (∑ i ∈ Finset.range (m + 1), if 0 < i ∧ l i = true then 1 else 0) + 1 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun i => if 0 < i ∧ l i = true then 1 else 0)]
    simp [hl0]
  rw [e1, e2, e3]

theorem sRBB_bb_card (n : ℕ) (g : ℕ → ℕ) (hk : 0 < kk n g) (j j' : ℕ) :
    blocksBetween n g j j' =
      ((Finset.Ioo 0 ((firstOf n g j' + kk n g - lastOf n g j) % kk n g)).filter fun t =>
        (firstOf n g (lastOf n g j + t) == (lastOf n g j + t) % kk n g) = true).card := by
  unfold blocksBetween
  exact sRBB_list_card _ _ (Nat.mod_lt _ hk).le _

theorem sRBB_last_iff (n : ℕ) (g : ℕ → ℕ) (hk : 0 < kk n g) (hbr : ∃ j, link n g j = false)
    (r : ℕ) : lastOf n g r = r % kk n g ↔ link n g r = false := by
  obtain ⟨-, hr1, hr2⟩ := sRB_fwd_spec n g r
  have hs := sRB_sum_lt n g hk hbr r
  unfold lastOf
  constructor
  · intro h
    by_contra hl
    have hf : fwdRun n g r ≠ 0 := by
      intro h0; have := hr2 (by omega); rw [h0, Nat.add_zero] at this; exact hl this
    have h2 : r + fwdRun n g r ≡ r + 0 [MOD kk n g] := by simpa [Nat.ModEq] using h
    have h3 := Nat.ModEq.add_left_cancel' r h2
    unfold Nat.ModEq at h3
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h3
    exact hf h3
  · intro h
    have h0 : fwdRun n g r = 0 := by
      by_contra h0
      have := hr1 0 (by omega)
      rw [Nat.add_zero, h] at this; exact Bool.false_ne_true this
    rw [h0, Nat.add_zero]

theorem sRBB_first_iff (n : ℕ) (g : ℕ → ℕ) (hk : 0 < kk n g) (hbr : ∃ j, link n g j = false)
    (r : ℕ) : firstOf n g r = r % kk n g ↔ link n g (r + kk n g - 1) = false := by
  obtain ⟨-, hb1, hb2⟩ := sRB_bwd_spec n g r
  have hs := sRB_sum_lt n g hk hbr r
  unfold firstOf
  constructor
  · intro h
    by_contra hl
    have hf : bwdRun n g r ≠ 0 := by
      intro h0; have := hb2 (by omega); rw [h0, Nat.sub_zero] at this; exact hl this
    have h2 : r + (kk n g - bwdRun n g r) ≡ r + 0 [MOD kk n g] := by
      have e : r + kk n g - bwdRun n g r = r + (kk n g - bwdRun n g r) := by omega
      rw [e] at h; simpa [Nat.ModEq] using h
    have h3 := Nat.ModEq.add_left_cancel' r h2
    unfold Nat.ModEq at h3
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h3
    omega
  · intro h
    have h0 : bwdRun n g r = 0 := by
      by_contra h0
      have := hb1 0 (by omega)
      rw [Nat.sub_zero, h] at this; exact Bool.false_ne_true this
    rw [h0, Nat.sub_zero, Nat.add_mod_right]

theorem sRBB_link_last (n : ℕ) (g : ℕ → ℕ) (hk : 0 < kk n g) (hbr : ∃ j, link n g j = false)
    (a : ℕ) : link n g (lastOf n g a) = false := by
  obtain ⟨-, -, hr2⟩ := sRB_fwd_spec n g a
  have hs := sRB_sum_lt n g hk hbr a
  show link n g ((a + fwdRun n g a) % kk n g) = false
  rw [sRot_link_congr n g _ (a + fwdRun n g a) (Nat.mod_mod _ _)]
  exact hr2 (by omega)

theorem sRBB_link_first (n : ℕ) (g : ℕ → ℕ) (hk : 0 < kk n g) (hbr : ∃ j, link n g j = false)
    (a : ℕ) : link n g (firstOf n g a + kk n g - 1) = false := by
  obtain ⟨-, -, hb2⟩ := sRB_bwd_spec n g a
  have hs := sRB_sum_lt n g hk hbr a
  have h1 := Nat.mod_lt (a + kk n g - bwdRun n g a) hk
  rw [sRot_link_congr n g _ (a + kk n g - 1 - bwdRun n g a)
    (sRB_mod _ _ _ (by unfold firstOf; simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self, add_zero, zero_add, sub_zero]; try ring))]
  exact hb2 (by omega)

theorem sRBB_modiff (K c x r : ℕ) (hc : c < K) (hx : x < K) :
    (c + K - x) % K = r % K ↔ x = (c + K - r % K) % K := by
  have hK : 0 < K := by omega
  have hr := Nat.mod_lt r hK
  constructor
  · intro h
    rw [← Nat.mod_eq_of_lt hx]
    apply sRB_mod
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ K).mpr h
    simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self, add_zero, zero_add, sub_zero] at h' ⊢
    rw [← h']; ring
  · intro h
    rw [h]
    apply sRB_mod
    simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self, add_zero, zero_add, sub_zero]
    ring

theorem sRefl_blocksBetween (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (hk : 0 < kk n g) (c : ℕ) (hc : c < kk n g)
    (hK : kk n (fun z => g (bw n 0 z)) = kk n g)
    (hσ : ∀ j, pj n (fun z => g (bw n 0 z)) j = bw n 0 (pj n g (c + kk n g - j % kk n g)))
    (hbr : ∃ j, link n g j = false) (j j' : ℕ) :
    blocksBetween n (fun z => g (bw n 0 z)) j j' =
      blocksBetween n g (c + kk n g - j' % kk n g) (c + kk n g - j % kk n g) := by
  have hk' : 0 < kk n (fun z => g (bw n 0 z)) := hK ▸ hk
  rw [sRBB_bb_card _ _ hk' j j', sRBB_bb_card n g hk, sRefl_lastOf n g hn hk c hc hK hσ j,
    sRefl_firstOf n g hn hk c hc hK hσ j', hK]
  set K := kk n g with hKdef
  set F := firstOf n g (c + K - j % K) with hF
  set L := lastOf n g (c + K - j' % K) with hL
  have hFK : F < K := Nat.mod_lt _ hk
  have hLK : L < K := Nat.mod_lt _ hk
  set D := (F + K - L) % K with hD
  have hDK : D < K := Nat.mod_lt _ hk
  have hD' : ((c + K - L) % K + K - (c + K - F) % K) % K = D := by
    have := Nat.mod_lt (c + K - L) hk
    have := Nat.mod_lt (c + K - F) hk
    apply sRB_mod; simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self, add_zero, zero_add, sub_zero]; try ring
  rw [hD']
  have hDz : (D : ZMod K) = (F : ZMod K) - L := by
    rw [hD]; simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self, add_zero, zero_add, sub_zero]; try ring
  -- the two predicates
  let l : ℕ → Bool := fun u => !link n g (L + u)
  let f : ℕ → Bool := fun u => !link n g (L + u + K - 1)
  have P1 : ∀ t ∈ Finset.Ioo 0 D,
      ((firstOf n (fun z => g (bw n 0 z)) ((c + K - F) % K + t) ==
        ((c + K - F) % K + t) % K) = true ↔ l (D - t) = true) := by
    intro t ht
    rw [Finset.mem_Ioo] at ht
    rw [beq_iff_eq, sRefl_firstOf n g hn hk c hc hK hσ, ← hKdef]
    have hx : lastOf n g (c + K - ((c + K - F) % K + t) % K) < K := Nat.mod_lt _ hk
    rw [sRBB_modiff K c _ _ hc hx]
    have hlast := sRBB_last_iff n g hk hbr (c + K - ((c + K - F) % K + t) % K)
    rw [← hKdef] at hlast
    rw [hlast]
    have h1 := Nat.mod_lt ((c + K - F) % K + t) hk
    have h2 := Nat.mod_lt (c + K - F) hk
    rw [sRot_link_congr n g _ (L + (D - t)) (sRB_mod _ _ _ (by simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self, add_zero, zero_add, sub_zero]; rw [hDz]; ring))]
    simp [l]
  have P2 : ∀ t ∈ Finset.Ioo 0 D,
      ((firstOf n g (L + t) == (L + t) % K) = true ↔ f t = true) := by
    intro t _
    rw [beq_iff_eq, sRBB_first_iff n g hk hbr, ← hKdef]
    simp [f]
  rw [Finset.filter_congr P1, Finset.filter_congr P2]
  have hl0 : l 0 = true := by
    simp only [l, Nat.add_zero, hL, sRBB_link_last n g hk hbr, Bool.not_false]
  have hfl : ∀ u, f (u + 1) = l u := by
    intro u
    simp only [f, l]
    rw [sRot_link_congr n g (L + (u + 1) + K - 1) (L + u)
      (by rw [show L + (u + 1) + K - 1 = L + u + K by omega, Nat.add_mod_right])]
  have hfD : 0 < D → f D = true := by
    intro _
    simp only [f]
    rw [sRot_link_congr n g (L + D + K - 1) (F + K - 1) (sRB_mod _ _ _ (by simp (disch := omega) only [Nat.cast_add, Nat.cast_sub, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod, ZMod.natCast_self, add_zero, zero_add, sub_zero]; rw [hDz]; ring)),
      sRBB_link_first n g hk hbr]
    rfl
  rw [sRBB_shift f l hfl hl0 D hfD]
  symm
  apply Finset.card_bij' (fun t _ => D - t) (fun t _ => D - t)
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_Ioo] at ha ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [show D - (D - a) = a by omega]; exact ha.2
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_Ioo] at ha ⊢
    exact ⟨⟨by omega, by omega⟩, ha.2⟩
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_Ioo] at ha
    omega
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_Ioo] at ha
    omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
