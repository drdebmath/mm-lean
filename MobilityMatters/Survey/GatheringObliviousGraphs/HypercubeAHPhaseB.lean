module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHRun
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHShapeD
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHDescent
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHFullRecover
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.CardLeTwoPowFree

@[expose] public section

/-!
# Algorithm `A_H`: the phase `b ≥ 4` reaches Task T1 in `O(d)` epochs (Tasks T2–T8)

Source: [Cicerone2025Gathering] §5.2 pp.9-18 (Tasks T2–T8, Lemmas 3–11, Table 1) and the proof of
Theorem 4 p.18 (at most a constant number of epochs per dimension of the bounding sub-cube `Q_b`).
Subtask of #1158 (`HypercubeAHClaim.cube_AH_claim`): with this lemma and `gather_T1_d`
(`HypercubeAHT1D.lean`) the corrected `A_H` gathers every admitted start of `Q_d`, `d ≥ 3`.

**`phaseB_reaches_T1`**: one constant `C` such that every round-robin run of the corrected `A_H`
(`IsRun pos (rrAct σ hk)`) on `Q_d`, `d ≥ 3`, that starts outside the phase of Task T1 (bounding
sub-cube of dimension `b ≥ 4`, or at least eight occupied nodes, i.e. a full sub-cube `Q_3`, read
as Task T8 by `core`) and does not fill `Q_d`, reaches within `(C d + C) k` rounds an occupied set
with `b ≤ 3`, at most seven nodes, that is neither a `P₂` nor a `P₃` (the entry state of
`gather_T1_d`).  Taking `s` as the first such round works: one move lowers `b` by at most one, so
`b = 3` there if `b ≥ 4` before, and the card drops by at most one, so `≥ 7` if a full `Q_3` before.

| Source | Lean name | Status |
| --- | --- | --- |
| §5.2 Lemmas 3–11, proof of Theorem 4 | `phaseB_reaches_T1` | PROVED (from `descent_nonfull`, #1189, and `full_recovers`, #1190, both proved) |
| (helper) `S.card ≤ 2 ^ b` | `card_le_two_pow_free` | PROVED |
| (helper) one round lowers `b` and `S.card` by at most one | `step_bounds` | PROVED |
| (helper) the potential `2 b + [Q_b full]` drops at each stage | `reach_T1_aux` | PROVED |

**Proof.** Potential `phiB S = 2 b + [Q_b full] ≤ 2 d + 1`.  At a phase-B state (`b ≥ 4` or a full
`Q_3`), either `Q_b` is not full and `b ≥ 4` (`descent_nonfull`: `b` drops within `C₀ k` rounds),
or `Q_b` is full with `b ≥ 3` (`full_recovers`: within `C₁ k` rounds a non-full `Q_{b'}`, `b' ≤ b`);
both lower `phiB`, so the entry state `b ≤ 3`, `|S| ≤ 7` is reached within `(2 d + 1)(C₀ + C₁) k`
rounds.  At the first such round `b ≥ 3` or `|S| ≥ 7` (`step_bounds`), which excludes `P₂`, `P₃`.
The constant is `C = 2 (C₀ + C₁)`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

/-- A set of nodes has at most `2 ^ b` nodes (it lies in its bounding sub-cube `Q_b`). -/
theorem card_le_two_pow_free {d : ℕ} (S : Finset (W d)) : S.card ≤ 2 ^ (free S).card :=
  Shared.card_le_two_pow_free S

/-- The cube `Q_d` has `2 ^ d` nodes: `W d = Fin d → Bool` has `2 ^ d` elements.  Used to
compare a set with the whole cube in `ne_univ_of_card_lt` and `ne_univ_of_free_lt`. -/
theorem card_univ_W {d : ℕ} : (Finset.univ : Finset (W d)).card = 2 ^ d := by
  simp [Finset.card_univ, Fintype.card_bool]

/-- `b ≤ d`: the free coordinates of `S` (those on which two nodes of `S` differ) form a subset
of the `d` coordinates of `Q_d`.  It bounds the potential, `phiB S ≤ 2 d + 1`, in
`phaseB_reaches_T1`, and gives `2 ^ b ≤ 2 ^ d` in `ne_univ_of_card_lt`. -/
theorem card_free_le {d : ℕ} (S : Finset (W d)) : (free S).card ≤ d := by
  simpa using Finset.card_le_univ (free S)

/-- A set with fewer than `2 ^ b` nodes is not the whole cube. -/
theorem ne_univ_of_card_lt {d : ℕ} {S : Finset (W d)} (h : S.card < 2 ^ (free S).card) :
    S ≠ Finset.univ := by
  rintro rfl
  rw [card_univ_W] at h
  exact absurd (Nat.pow_le_pow_right (by norm_num) (card_free_le _)) (not_le.2 h)

/-- A set whose bounding sub-cube has dimension `< d` is not the whole cube. -/
theorem ne_univ_of_free_lt {d : ℕ} {S : Finset (W d)} (h : (free S).card < d) :
    S ≠ Finset.univ := by
  rintro rfl
  have h1 := card_le_two_pow_free (Finset.univ : Finset (W d))
  rw [card_univ_W] at h1
  exact absurd (Nat.pow_lt_pow_right (by norm_num) h) (not_lt.2 h1)

/-- One round lowers `b` and the number of occupied nodes by at most one each. -/
theorem step_bounds {d k : ℕ} {pos : ℕ → Fin k → W d} {act : ℕ → Fin k} (h : IsRun pos act)
    (t : ℕ) : (free (occ (pos t))).card ≤ (free (occ (pos (t + 1)))).card + 1 ∧
      (occ (pos t)).card ≤ (occ (pos (t + 1))).card + 1 := by
  have hp : pos t (act t) ∈ occ (pos t) := (mem_occ _ _).2 ⟨act t, rfl⟩
  have hstep := h.occ_step t
  refine ⟨?_, card_step_le hstep hp⟩
  rcases mem_ahNext (h.lands t) with ⟨_, hq⟩ | ⟨i, _, hq⟩
  · rw [hq] at hstep
    have he : occ (pos (t + 1)) = occ (pos t) := by
      rcases hstep with e | e
      · rw [e, Finset.insert_eq_of_mem hp]
      · rw [e, Finset.insert_erase hp]
    rw [he]; exact Nat.le_succ _
  · rw [hq] at hstep
    exact (Finset.card_le_card (free_step_subset hp hstep)).trans (Finset.card_insert_le _ _)

/-- The potential `2 b + [Q_b full]` of an occupied set `S`, with `b = |free S|` the dimension
of its bounding sub-cube `Q_b`; `Q_b` counts as full when `2 ^ b ≤ |S|` (then `|S| = 2 ^ b` by
`card_le_two_pow_free`).  On `Q_d` it is at most `2 d + 1`.  A drop of `b`, or the passage from a
full `Q_b` to a non-full `Q_{b'}` with `b' ≤ b`, lowers it (`reach_T1_aux`). -/
def phiB {d : ℕ} (S : Finset (W d)) : ℕ :=
  2 * (free S).card + (if 2 ^ (free S).card ≤ S.card then 1 else 0)

/-- **The potential argument**, with the two stage lemmas as hypotheses.  `h0` has the shape of
`descent_nonfull` (at `b ≥ 4`, `Q_b` not full, `b` drops within `C0 k` rounds) and `h1` the shape
of `full_recovers` (a full `Q_b`, `b ≥ 3`, not the whole cube, becomes a non-full `Q_{b'}`,
`b' ≤ b`, within `C1 k` rounds).  Then for a round-robin run, by induction on `n`: from any round
`t` at which the occupied set is not the whole cube, is in the phase `b ≥ 4` or has at least eight
nodes, and has `phiB ≤ n`, some round `s ∈ [t, t + n (C0 + C1) k]` has `b ≤ 3` and at most seven
occupied nodes.  Each stage costs at most `(C0 + C1) k` rounds and lowers `phiB` by at least one;
`phiB = 0` is impossible in the phase (it forces `b = 0`, hence at most one node).
The case `8 ≤ |S|`, `b ≤ 3` is a full `Q_3` (`card_le_two_pow_free`), handled by `h1`. -/
theorem reach_T1_aux (C0 C1 : ℕ)
    (h0 : ∀ {d k : ℕ} (σ : Equiv.Perm (Fin k)) (hk : 0 < k)
      (pos : ℕ → Fin k → W d), IsRun pos (rrAct σ hk) → ∀ t : ℕ,
      4 ≤ (free (occ (pos t))).card → (occ (pos t)).card < 2 ^ (free (occ (pos t))).card →
      ∃ s, s ≤ C0 * k ∧ (free (occ (pos (t + s)))).card < (free (occ (pos t))).card)
    (h1 : ∀ {d k : ℕ} (σ : Equiv.Perm (Fin k)) (hk : 0 < k)
      (pos : ℕ → Fin k → W d), IsRun pos (rrAct σ hk) → ∀ t : ℕ,
      3 ≤ (free (occ (pos t))).card → (occ (pos t)).card = 2 ^ (free (occ (pos t))).card →
      occ (pos t) ≠ Finset.univ →
      ∃ s, s ≤ C1 * k ∧ (free (occ (pos (t + s)))).card ≤ (free (occ (pos t))).card ∧
        (occ (pos (t + s))).card < 2 ^ (free (occ (pos (t + s)))).card)
    {d k : ℕ} (σ : Equiv.Perm (Fin k)) (hk : 0 < k) (pos : ℕ → Fin k → W d)
    (hrun : IsRun pos (rrAct σ hk)) :
    ∀ n t, occ (pos t) ≠ Finset.univ →
      (4 ≤ (free (occ (pos t))).card ∨ 8 ≤ (occ (pos t)).card) → phiB (occ (pos t)) ≤ n →
      ∃ s, t ≤ s ∧ s ≤ t + n * ((C0 + C1) * k) ∧
        (free (occ (pos s))).card ≤ 3 ∧ (occ (pos s)).card ≤ 7 := by
  intro n
  induction n with
  | zero =>
    intro t _ hB hphi
    have hc := card_le_two_pow_free (occ (pos t))
    simp only [phiB, Nat.le_zero, Nat.add_eq_zero_iff] at hphi
    have hb : (free (occ (pos t))).card = 0 := by omega
    rw [hb] at hc
    omega
  | succ n ih =>
    intro t hne hB hphi
    have hc := card_le_two_pow_free (occ (pos t))
    set b := (free (occ (pos t))).card with hbdef
    by_cases hcase : 4 ≤ b ∧ (occ (pos t)).card < 2 ^ b
    · obtain ⟨s1, hs1, hlt⟩ := h0 σ hk pos hrun t hcase.1 hcase.2
      by_cases hT : (free (occ (pos (t + s1)))).card ≤ 3 ∧ (occ (pos (t + s1))).card ≤ 7
      · refine ⟨t + s1, by omega, ?_, hT⟩
        have : s1 ≤ (n + 1) * ((C0 + C1) * k) := by
          calc s1 ≤ C0 * k := hs1
            _ ≤ (C0 + C1) * k := Nat.mul_le_mul_right _ (by omega)
            _ ≤ (n + 1) * ((C0 + C1) * k) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · have hB' : 4 ≤ (free (occ (pos (t + s1)))).card ∨ 8 ≤ (occ (pos (t + s1))).card := by
          omega
        have hne' : occ (pos (t + s1)) ≠ Finset.univ :=
          ne_univ_of_free_lt (lt_of_lt_of_le hlt (card_free_le _))
        have hphi' : phiB (occ (pos (t + s1))) ≤ n := by
          have e1 : phiB (occ (pos (t + s1))) ≤ 2 * (free (occ (pos (t + s1)))).card + 1 := by
            unfold phiB; split_ifs <;> omega
          have e2 : 2 * b ≤ phiB (occ (pos t)) := by
            unfold phiB; split_ifs <;> omega
          omega
        obtain ⟨s, hs, hs', hT'⟩ := ih (t + s1) hne' hB' hphi'
        refine ⟨s, by omega, ?_, hT'⟩
        have : s1 ≤ (C0 + C1) * k :=
          hs1.trans (Nat.mul_le_mul_right _ (by omega))
        have e : (n + 1) * ((C0 + C1) * k) = n * ((C0 + C1) * k) + (C0 + C1) * k := by ring
        omega
    · have hfull : 3 ≤ b ∧ (occ (pos t)).card = 2 ^ b := by
        by_cases h4 : 4 ≤ b
        · exact ⟨by omega, le_antisymm hc (by omega)⟩
        · have hb8 : 8 ≤ (occ (pos t)).card := by omega
          have hb3 : b = 3 := by
            by_contra hb3
            have h2 : 2 ^ b ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          refine ⟨by omega, ?_⟩
          rw [hb3] at hc ⊢
          norm_num at hc ⊢
          omega
      obtain ⟨s1, hs1, hle, hlt⟩ := h1 σ hk pos hrun t hfull.1 hfull.2 hne
      by_cases hT : (free (occ (pos (t + s1)))).card ≤ 3 ∧ (occ (pos (t + s1))).card ≤ 7
      · refine ⟨t + s1, by omega, ?_, hT⟩
        have : s1 ≤ (n + 1) * ((C0 + C1) * k) := by
          calc s1 ≤ C1 * k := hs1
            _ ≤ (C0 + C1) * k := Nat.mul_le_mul_right _ (by omega)
            _ ≤ (n + 1) * ((C0 + C1) * k) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · have hB' : 4 ≤ (free (occ (pos (t + s1)))).card ∨ 8 ≤ (occ (pos (t + s1))).card := by
          omega
        have hne' : occ (pos (t + s1)) ≠ Finset.univ := ne_univ_of_card_lt hlt
        have hphi' : phiB (occ (pos (t + s1))) ≤ n := by
          have e1 : phiB (occ (pos (t + s1))) = 2 * (free (occ (pos (t + s1)))).card := by
            unfold phiB; split_ifs <;> omega
          have e2 : phiB (occ (pos t)) = 2 * b + 1 := by
            have hge : 2 ^ b ≤ (occ (pos t)).card := hfull.2.ge
            unfold phiB; rw [← hbdef]; split_ifs; omega
          omega
        obtain ⟨s, hs, hs', hT'⟩ := ih (t + s1) hne' hB' hphi'
        refine ⟨s, by omega, ?_, hT'⟩
        have : s1 ≤ (C0 + C1) * k :=
          hs1.trans (Nat.mul_le_mul_right _ (by omega))
        have e : (n + 1) * ((C0 + C1) * k) = n * ((C0 + C1) * k) + (C0 + C1) * k := by ring
        omega

/-- **The phase `b ≥ 4` of `A_H` ends within `O(d)` epochs** in the entry state of Task T1. -/
theorem phaseB_reaches_T1 : ∃ C : ℕ, ∀ {d k : ℕ}, 3 ≤ d → ∀ (σ : Equiv.Perm (Fin k)) (hk : 0 < k)
    (pos : ℕ → Fin k → W d), IsRun pos (rrAct σ hk) → occ (pos 0) ≠ Finset.univ →
    (4 ≤ (free (occ (pos 0))).card ∨ 8 ≤ (occ (pos 0)).card) →
    ∃ s, s ≤ (C * d + C) * k ∧ (free (occ (pos s))).card ≤ 3 ∧ (occ (pos s)).card ≤ 7 ∧
      ¬ IsP2 (occ (pos s)) ∧ ¬ IsP3 (occ (pos s)) := by
  classical
  obtain ⟨C0, h0⟩ := descent_nonfull
  obtain ⟨C1, h1⟩ := full_recovers
  refine ⟨2 * (C0 + C1), ?_⟩
  intro d k _ σ hk pos hrun hne hB
  have hphi : phiB (occ (pos 0)) ≤ 2 * d + 1 := by
    have := card_free_le (occ (pos 0))
    unfold phiB; split_ifs <;> omega
  obtain ⟨s, -, hs, hT⟩ :=
    reach_T1_aux C0 C1 h0 h1 σ hk pos hrun (2 * d + 1) 0 hne hB hphi
  have hex : ∃ s, (free (occ (pos s))).card ≤ 3 ∧ (occ (pos s)).card ≤ 7 := ⟨s, hT⟩
  let s0 := Nat.find hex
  have hs0 : (free (occ (pos s0))).card ≤ 3 ∧ (occ (pos s0)).card ≤ 7 := Nat.find_spec hex
  have hs0le : s0 ≤ s := Nat.find_min' hex hT
  have hs0pos : 0 < s0 := by
    rcases Nat.eq_zero_or_pos s0 with h | h
    · rw [h] at hs0; omega
    · exact h
  have hprev : ¬ ((free (occ (pos (s0 - 1)))).card ≤ 3 ∧ (occ (pos (s0 - 1))).card ≤ 7) :=
    Nat.find_min hex (by omega)
  have hst := step_bounds hrun (s0 - 1)
  rw [Nat.sub_add_cancel hs0pos] at hst
  have hbig : 3 ≤ (free (occ (pos s0))).card ∨ 7 ≤ (occ (pos s0)).card := by omega
  refine ⟨s0, ?_, hs0.1, hs0.2, ?_, ?_⟩
  · have e : (2 * (C0 + C1) * d + 2 * (C0 + C1)) * k = (2 * d + 2) * ((C0 + C1) * k) := by ring
    rw [e]
    have : (2 * d + 1) * ((C0 + C1) * k) ≤ (2 * d + 2) * ((C0 + C1) * k) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · rintro ⟨x, j, hx⟩
    have h1 := free_P2 x j
    have h2 := card_P2 x j
    rw [← hx] at h1 h2
    omega
  · rintro ⟨c, i, j, hij, hx⟩
    have h1 := free_P3 c i j
    have h2 := card_P3 c hij
    rw [← hx] at h1 h2
    omega


end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
