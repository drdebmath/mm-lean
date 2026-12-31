module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHRun
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHStepInv

@[expose] public section

/-!
# Algorithm `A_H`: Task T3 (`|L2| ≥ 2`, `L3 ≠ ∅`) ends within `O(1)` epochs

Source: [Cicerone2025Gathering] §5.2 Task T3, Lemma 4 (H1, H2), proof of Thm 4 p.18-19.
Subtask of #1265 (`HypercubeAHDescentT34.descent_T34`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 4 (T3 leads to T2-T5, finitely many moves), epoch count | `descent_T3` | PROVED (`C = 1`) |
| a T3 move lands on an empty node; emptying its source leaves `L0 ⊆ {crossed cut}` | `t3_step`, `t3_empty_L0` | PROVED |
| after a T3 move from a multiplicity, every new `L0` cut is an old `L0` cut whose `D`-side holds the landing node | `t3_grow_L0` | PROVED |
| a cut of `L2` after such a move, with an unmoved witness robot node on its `S`-side next to an empty node, was already in `L3` | `t3_back_L3` | PROVED |

Proof of `descent_T3` (one epoch, `C = 1`).  Suppose every state of `[t, t + k]` is a T3
state at the same `b`.  Every move of the stretch is a T3 move onto an empty node; one that
empties its source leaves `|L2| ≤ 1`, so every move keeps its source occupied, the occupied set
only grows and `L0` only shrinks.  At `t + k` take a cut `(i, s)` of `L3` and a robot `r` on its
`S`-side next to an empty node.  `r` was activated exactly once in the epoch, at `u`.  If it moved,
it sits on the `D`-side of every later `L0` cut, a contradiction.  If it did not move, the cut was
already in `L3` at `u` with the same witness (`t3_back_L3`, backwards along the stretch; in a T3
state `L1 = L0`, `t3_L1_of_L0`), so `r` had a T3 move at `u` and moved, a contradiction.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

/-- **The neighbour across a free coordinate stays in `Q_b`.**  For an occupied node `v ∈ S` and a
free coordinate `i ∈ free S`, the node `flip v i` lies in the bounding sub-cube (`inQb S`): every
coordinate `k ≠ i` that is not free takes the same value on all of `S`, and `flip v i` agrees with
`v` there.  Used to place the empty node across an `L3` cut in `dEmpty` (`t3_back_L3`) and to see
that the landing node of a T3 move is in `Q_b` (`t3_step`). -/
theorem t3_inQb_flip {d : ℕ} {S : Finset (W d)} {v : W d} {i : Fin d} (hv : v ∈ S)
    (hi : i ∈ free S) : inQb S (flip v i) := by
  intro k hk w hw
  have hki : k ≠ i := fun e => hk (e ▸ hi)
  rw [flip_apply_ne v hki]
  by_contra hne
  exact hk (by
    simp only [free, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨v, hv, w, hw, hne⟩)

/-- **Adding an empty node to the occupied set.**  For `q ∉ S`, the `D`-side occupancy of the cut
`(i, t)` grows by one exactly when `q` is on the `D`-side (`q i ≠ t`), and is unchanged otherwise.
This is the occupancy change of a move from a multiplicity onto an empty node. -/
theorem t3_oD_insert {d : ℕ} {S : Finset (W d)} {q : W d} (hq : q ∉ S) (i : Fin d) (t : Bool) :
    oD (insert q S) (i, t) = oD S (i, t) + (if q i ≠ t then 1 else 0) := by
  unfold oD
  rw [Finset.filter_insert]
  by_cases h : q i ≠ t
  · rw [ite_eq_left h, ite_eq_left h,
      Finset.card_insert_of_notMem (fun hm => hq (Finset.mem_filter.1 hm).1)]
  · rw [ite_eq_right h, ite_eq_right h, Nat.add_zero]

/-- **Moving the last robot of `p` onto an empty node `q`.**  For `p ∈ S` and `q ∉ S`, with the new
occupied set `insert q (S.erase p)`, the `D`-side occupancy of a cut `(i, t)` loses one if `p` was
on its `D`-side and gains one if `q` is: `oD S' (i, t) + [p i ≠ t] = oD S (i, t) + [q i ≠ t]`.
Used by `t3_empty_L0` for a T3 move that empties its source. -/
theorem t3_oD_move {d : ℕ} {S : Finset (W d)} {p q : W d} (hp : p ∈ S) (hq : q ∉ S)
    (i : Fin d) (t : Bool) :
    oD (insert q (S.erase p)) (i, t) + (if p i ≠ t then 1 else 0) =
      oD S (i, t) + (if q i ≠ t then 1 else 0) := by
  have hq' : q ∉ S.erase p := fun h => hq (Finset.mem_of_mem_erase h)
  rw [t3_oD_insert hq' i t]
  unfold oD
  rw [Finset.filter_erase]
  by_cases hpc : p i ≠ t
  · have hm : p ∈ S.filter (fun v => v (i, t).1 ≠ (i, t).2) := Finset.mem_filter.2 ⟨hp, hpc⟩
    rw [Finset.card_erase_of_mem hm, ite_eq_left hpc]
    have := Finset.card_pos.2 ⟨p, hm⟩
    split_ifs <;> omega
  · have hm : p ∉ S.filter (fun v => v (i, t).1 ≠ (i, t).2) :=
      fun h => hpc (Finset.mem_filter.1 h).2
    rw [Finset.erase_eq_of_notMem hm, ite_eq_right hpc]
    split_ifs <;> omega

/-- When `L1` is nonempty, every cut of `L0` is in `L1` (`oS = |S| - mx` on `L0`). -/
theorem t3_L1_of_L0 {d : ℕ} {S : Finset (W d)} (hL1 : (L1 S).Nonempty) {c : Fin d × Bool}
    (hc : c ∈ L0 S) : c ∈ L1 S := by
  obtain ⟨c0, hc0⟩ := hL1
  have h00 := (Finset.mem_filter.1 hc0).1
  have h01 := (Finset.mem_filter.1 hc0).2
  have e0 := (Finset.mem_filter.1 h00).2
  have e1 := (Finset.mem_filter.1 hc).2
  have h0 := oS_add_oD S c0
  have h1 := oS_add_oD S c
  exact Finset.mem_filter.2 ⟨hc, by omega⟩

/-- In a T3 state, the moves are the T3 moves. -/
theorem t3_coreBig {d : ℕ} {S : Finset (W d)} (hL1 : (L1 S).Nonempty) (hL2 : 2 ≤ (L2 S).card)
    (hL3 : (L3 S).Nonempty) (p : W d) (j : Fin d) :
    j ∈ coreBig S p ↔ ∃ s, (j, s) ∈ L3 S ∧ p j = s ∧ flip p j ∉ S := by
  have h2 : (L2 S).Nonempty := Finset.card_pos.1 (by omega)
  have h2' : (L2 S).card ≠ 1 := by omega
  unfold coreBig
  rw [ite_eq_left hL1, ite_eq_left h2, ite_eq_right h2', ite_eq_left hL3]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **The destinations in a T3 state.**  At `b ≥ 4` (`4 ≤ |free S|`) with `L1 ≠ ∅`, `|L2| ≥ 2` and
`L3 ≠ ∅`, every node `q ∈ ahNext S p` is `p` itself (the robot stays) or `flip p j` for a cut
`(j, s) ∈ L3 S` with `p` on its `S`-side (`p j = s`) and `flip p j` empty: a T3 move across an
`L3` cut onto an empty node.  From `ahFlips_eq_coreBig` and `t3_coreBig`. -/
theorem t3_next {d : ℕ} {S : Finset (W d)} (h4 : 4 ≤ (free S).card) (hL1 : (L1 S).Nonempty)
    (hL2 : 2 ≤ (L2 S).card) (hL3 : (L3 S).Nonempty) {p q : W d} (hq : q ∈ ahNext S p) :
    q = p ∨ ∃ j s, q = flip p j ∧ (j, s) ∈ L3 S ∧ p j = s ∧ flip p j ∉ S := by
  rcases mem_ahNext hq with ⟨-, rfl⟩ | ⟨j, hj, rfl⟩
  · exact Or.inl rfl
  · rw [ahFlips_eq_coreBig h4, t3_coreBig hL1 hL2 hL3] at hj
    obtain ⟨s, h1, h2, h3⟩ := hj
    exact Or.inr ⟨j, s, rfl, h1, h2, h3⟩

/-- A robot with a T3 move moves when activated. -/
theorem t3_moves {d : ℕ} {S : Finset (W d)} (h4 : 4 ≤ (free S).card) (hL1 : (L1 S).Nonempty)
    (hL2 : 2 ≤ (L2 S).card) (hL3 : (L3 S).Nonempty) {p q : W d} (hq : q ∈ ahNext S p)
    {i : Fin d} {s : Bool} (hi : (i, s) ∈ L3 S) (hpi : p i = s) (hfi : flip p i ∉ S) :
    q ≠ p := by
  rcases mem_ahNext hq with ⟨he, hqp⟩ | ⟨j, -, rfl⟩
  · subst hqp
    have : i ∈ ahFlips S q := by
      rw [ahFlips_eq_coreBig h4, t3_coreBig hL1 hL2 hL3]; exact ⟨s, hi, hpi, hfi⟩
    rw [he] at this
    simp at this
  · exact flip_ne p j

/-- A T3 move that empties its source leaves at most the crossed cut in `L0`.  The robot leaves
`p ∈ S` across the `L0` cut `(j, s)` (`p j = s`) onto the empty node `flip p j`, and the free
coordinates are unchanged (`hfree`).  Conclusion: every cut of the new `L0` equals `(j, s)`,
i.e. `L0 (insert (flip p j) (S.erase p)) ⊆ {(j, s)}` (equality is not stated).  In the proof the
crossed cut reaches `mx S + 1`, while every other cut keeps or loses `D`-side occupancy and so
stays `≤ mx S`.  In `t3_step` this gives `|L2| ≤ 1` after the move, contradicting `|L2| ≥ 2`. -/
theorem t3_empty_L0 {d : ℕ} {S : Finset (W d)} {p : W d} {j : Fin d} {s : Bool}
    (hp : p ∈ S) (hj : (j, s) ∈ L0 S) (hpj : p j = s) (hq : flip p j ∉ S)
    (hfree : free (insert (flip p j) (S.erase p)) = free S) :
    ∀ i t, (i, t) ∈ L0 (insert (flip p j) (S.erase p)) → (i, t) = (j, s) := by
  intro i t hc
  have hpairs : pairs (insert (flip p j) (S.erase p)) = pairs S := by simp only [pairs, hfree]
  have hjp : (j, s) ∈ pairs S := (Finset.mem_filter.1 hj).1
  have hjm : oD S (j, s) = mx S := (Finset.mem_filter.1 hj).2
  have hqj : flip p j j ≠ s := by rw [flip_apply_self, hpj]; cases s <;> decide
  have hge : oD (insert (flip p j) (S.erase p)) (j, s) = mx S + 1 := by
    have key := t3_oD_move hp hq j s
    rw [ite_eq_right (fun h => h hpj), ite_eq_left hqj] at key
    omega
  have hge' : mx S + 1 ≤ mx (insert (flip p j) (S.erase p)) :=
    hge ▸ oD_le_mx (by rw [hpairs]; exact hjp)
  have hcm := (Finset.mem_filter.1 hc).2
  have hcp : (i, t) ∈ pairs S := hpairs ▸ (Finset.mem_filter.1 hc).1
  have hle := oD_le_mx hcp
  have key := t3_oD_move hp hq i t
  by_contra hne
  by_cases hij : i = j
  · subst hij
    have hts : t ≠ s := fun e => hne (by rw [e])
    have h1 : p i ≠ t := by rw [hpj]; exact Ne.symm hts
    have h2 : ¬ (flip p i i ≠ t) := by
      rw [flip_apply_self, hpj]; cases s <;> cases t <;> simp at hts ⊢
    rw [ite_eq_left h1, ite_eq_right h2] at key
    omega
  · have e : flip p j i = p i := flip_apply_ne p hij
    rw [e] at key
    split_ifs at key <;> omega

/-- A T3 move from a multiplicity: every cut `(i, t)` of the new `L0` is a cut of the old `L0`
and has the landing node on its `D`-side (`flip p j i ≠ t`).  Hypotheses: `(j, s) ∈ L0 S`,
`p j = s`, the landing node `flip p j` is empty, the source `p` stays occupied (new set
`insert (flip p j) S`) and the free coordinates are unchanged (`hfree`).  The theorem states only
this inclusion; that `mx` rises to `mx S + 1` is used inside the proof but not stated.  Used by
`t3_step`; along a T3 stretch it makes `L0` shrink. -/
theorem t3_grow_L0 {d : ℕ} {S : Finset (W d)} {p : W d} {j : Fin d} {s : Bool}
    (hj : (j, s) ∈ L0 S) (hpj : p j = s) (hq : flip p j ∉ S)
    (hfree : free (insert (flip p j) S) = free S) :
    ∀ i t, (i, t) ∈ L0 (insert (flip p j) S) → (i, t) ∈ L0 S ∧ flip p j i ≠ t := by
  intro i t hc
  have hpairs : pairs (insert (flip p j) S) = pairs S := by simp only [pairs, hfree]
  have hjp : (j, s) ∈ pairs S := (Finset.mem_filter.1 hj).1
  have hjm : oD S (j, s) = mx S := (Finset.mem_filter.1 hj).2
  have hqj : flip p j j ≠ s := by rw [flip_apply_self, hpj]; cases s <;> decide
  have hge : oD (insert (flip p j) S) (j, s) = mx S + 1 := by
    rw [t3_oD_insert hq, ite_eq_left hqj, hjm]
  have hge' : mx S + 1 ≤ mx (insert (flip p j) S) :=
    hge ▸ oD_le_mx (by rw [hpairs]; exact hjp)
  have hcm := (Finset.mem_filter.1 hc).2
  have hcp : (i, t) ∈ pairs S := hpairs ▸ (Finset.mem_filter.1 hc).1
  have hle := oD_le_mx hcp
  have hcp' : (i, t) ∈ pairs (insert (flip p j) S) := (Finset.mem_filter.1 hc).1
  have hle' := oD_le_mx hcp'
  rw [t3_oD_insert hq] at hcm
  by_cases hqi : flip p j i ≠ t
  · rw [ite_eq_left hqi] at hcm
    have hmx : mx (insert (flip p j) S) ≤ mx S + 1 := by
      apply Finset.sup_le
      rintro ⟨i', t'⟩ hc'
      rw [hpairs] at hc'
      have := oD_le_mx hc'
      rw [t3_oD_insert hq]
      split_ifs <;> omega
    exact ⟨Finset.mem_filter.2 ⟨hcp, by omega⟩, hqi⟩
  · rw [ite_eq_right hqi] at hcm
    omega

/-- **Backwards**: a cut of `L2` after a T3 move from a multiplicity, whose `D`-side holds the
landing node, with an unmoved robot node `v` on its `S`-side next to an empty node, was in `L3`. -/
theorem t3_back_L3 {d : ℕ} {S : Finset (W d)} {q v : W d} {i : Fin d} {s : Bool}
    (hq : q ∉ S) (hqQ : inQb S q) (hfree : free (insert q S) = free S) (hL1 : (L1 S).Nonempty)
    (h2 : (i, s) ∈ L2 (insert q S)) (h0 : (i, s) ∈ L0 S) (hqi : q i ≠ s)
    (hv : v ∈ S) (hvi : v i = s) (hfv : flip v i ∉ insert q S) : (i, s) ∈ L3 S := by
  have hi' : i ∈ free (insert q S) := mem_pairs.1 (L2_sub_pairs h2)
  have hip : i ∈ free S := by rw [← hfree]; exact hi'
  have hD := si_oD_le hi' s
  have hhalf : half (insert q S) = half S := by simp only [half, hfree]
  have hins := t3_oD_insert hq i s
  rw [ite_eq_left hqi] at hins
  have hfv' : flip v i ∉ S := fun h => hfv (Finset.mem_insert_of_mem h)
  have hqne : q ≠ flip v i := fun e => hfv (e ▸ Finset.mem_insert_self q S)
  have hdE : 2 ≤ (dEmpty S (i, s)).card := by
    have hsub : ({q, flip v i} : Finset (W d)) ⊆ dEmpty S (i, s) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [dEmpty, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl
      · exact ⟨hqQ, hqi, hq⟩
      · refine ⟨t3_inQb_flip hv hip, ?_, hfv'⟩
        rw [flip_apply_self, hvi]; cases s <;> decide
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hqne] at this
    exact this
  have hnf : ¬ (failA S (i, s) ∨ failB S (i, s) ∨ failC S (i, s)) := by
    rintro (⟨-, hA⟩ | ⟨-, hB, -⟩ | ⟨-, -, hC, -⟩)
    · rw [hhalf] at hD; omega
    · omega
    · omega
  have hL1' : (i, s) ∈ L1 S := t3_L1_of_L0 hL1 h0
  simp only [L3, L2, Finset.mem_filter]
  exact ⟨⟨hL1', hnf⟩, v, hv, hvi, hfv'⟩

/-- **One round of a T3 stretch**: between two T3-type states at the same `b`, the active robot
either stays, or makes a T3 move from a multiplicity onto an empty node. -/
theorem t3_step {d : ℕ} {S S' : Finset (W d)} {p q : W d} (h4 : 4 ≤ (free S).card)
    (hL1 : (L1 S).Nonempty) (hL2 : 2 ≤ (L2 S).card) (hL3 : (L3 S).Nonempty) (hp : p ∈ S)
    (hq : q ∈ ahNext S p) (hS' : S' = insert q S ∨ S' = insert q (S.erase p))
    (hb : (free S').card = (free S).card) (hL2' : 2 ≤ (L2 S').card) :
    (q = p ∧ S' = S) ∨ (q ∉ S ∧ S' = insert q S ∧
      (∀ i t, (i, t) ∈ L0 S' → (i, t) ∈ L0 S ∧ q i ≠ t) ∧
      ∀ i s v, (i, s) ∈ L2 S' → v ∈ S → v i = s → flip v i ∉ S' → (i, s) ∈ L3 S) := by
  rcases t3_next h4 hL1 hL2 hL3 hq with rfl | ⟨j, s, rfl, hj3, hpj, hfj⟩
  · left
    refine ⟨rfl, ?_⟩
    rcases hS' with rfl | rfl
    · exact Finset.insert_eq_of_mem hp
    · exact Finset.insert_erase hp
  · right
    have hjL2 : (j, s) ∈ L2 S := (Finset.mem_filter.1 hj3).1
    have hjL1 : (j, s) ∈ L1 S := (Finset.mem_filter.1 hjL2).1
    have hjL0 : (j, s) ∈ L0 S := (Finset.mem_filter.1 hjL1).1
    have hjfree : j ∈ free S := mem_pairs.1 (L1_sub_pairs hjL1)
    have hsub := free_step_subset_big hp hjfree hS'
    have hfree : free S' = free S := Finset.eq_of_subset_of_card_le hsub (by omega)
    rcases hS' with rfl | rfl
    · refine ⟨hfj, rfl, t3_grow_L0 hjL0 hpj hfj hfree, ?_⟩
      intro i t v h2 hv hvi hfv
      obtain ⟨h0, hqi⟩ := t3_grow_L0 hjL0 hpj hfj hfree i t
        (Finset.mem_filter.1 (Finset.mem_filter.1 h2).1).1
      exact t3_back_L3 hfj (t3_inQb_flip hp hjfree) hfree hL1 h2 h0 hqi hv hvi hfv
    · exfalso
      have hall := t3_empty_L0 hp hjL0 hpj hfj hfree
      have hsub2 : L2 (insert (flip p j) (S.erase p)) ⊆ {(j, s)} := by
        rintro ⟨i, t⟩ hc
        have := hall i t (Finset.mem_filter.1 (Finset.mem_filter.1 hc).1).1
        rw [this]; exact Finset.mem_singleton_self _
      have := Finset.card_le_card hsub2
      rw [Finset.card_singleton] at this
      omega

/-- **Task T3 ends within one epoch** ([Cicerone2025Gathering] §5.2, Lemma 4, proof of Thm 4
p.18-19), with `C = 1`.  For every round-robin run (`IsRun pos (rrAct σ hk)`, `k ≥ 1` robots) and
round `t` at which the state is a T3 state (`b = |free| ≥ 4`, `Q_b` not full, `L1 ≠ ∅`,
`|L2| ≥ 2`, `L3 ≠ ∅`), some round `t + s` with `s ≤ C * k` has either a smaller `b`, or the same
`b` with `Q_b` still not full, `L1 ≠ ∅` and a state of Task T2/T5 (`|L2| ≤ 1`) or T4 (`|L2| ≥ 2`,
`L3 = ∅`).  The proof is the epoch argument of the module docstring. -/
theorem descent_T3 : ∃ C : ℕ, ∀ {d k : ℕ} (σ : Equiv.Perm (Fin k)) (hk : 0 < k)
    (pos : ℕ → Fin k → W d), IsRun pos (rrAct σ hk) → ∀ t : ℕ,
    4 ≤ (free (occ (pos t))).card → (occ (pos t)).card < 2 ^ (free (occ (pos t))).card →
    (L1 (occ (pos t))).Nonempty → 2 ≤ (L2 (occ (pos t))).card → (L3 (occ (pos t))).Nonempty →
    ∃ s, s ≤ C * k ∧ ((free (occ (pos (t + s)))).card < (free (occ (pos t))).card ∨
      ((free (occ (pos (t + s)))).card = (free (occ (pos t))).card ∧
        (occ (pos (t + s))).card < 2 ^ (free (occ (pos (t + s)))).card ∧
        (L1 (occ (pos (t + s)))).Nonempty ∧
        ((L2 (occ (pos (t + s)))).card ≤ 1 ∨
          (2 ≤ (L2 (occ (pos (t + s)))).card ∧ L3 (occ (pos (t + s))) = ∅)))) := by
  refine ⟨1, ?_⟩
  intro d k σ hk pos hrun t h4 hc hL1 hL2 hL3
  by_contra H
  -- every state of `[t, t + k]` is a T3 state at the same `b`
  have hall : ∀ w, w ≤ k → (free (occ (pos (t + w)))).card = (free (occ (pos t))).card ∧
      (occ (pos (t + w))).card < 2 ^ (free (occ (pos (t + w)))).card ∧
      (L1 (occ (pos (t + w)))).Nonempty ∧ 2 ≤ (L2 (occ (pos (t + w)))).card ∧
      (L3 (occ (pos (t + w)))).Nonempty := by
    intro w hw
    rcases stay_or_drop hrun h4 hc w with ⟨v, hv, hlt⟩ | ⟨hb, hcw, hLw⟩
    · exact (H ⟨v, by omega, Or.inl hlt⟩).elim
    · have hL1w := hLw hL1
      by_cases h2 : 2 ≤ (L2 (occ (pos (t + w)))).card
      · by_cases h3 : (L3 (occ (pos (t + w)))).Nonempty
        · exact ⟨hb, hcw, hL1w, h2, h3⟩
        · exact (H ⟨w, by omega, Or.inr ⟨hb, hcw, hL1w,
            Or.inr ⟨h2, Finset.not_nonempty_iff_eq_empty.1 h3⟩⟩⟩).elim
      · exact (H ⟨w, by omega, Or.inr ⟨hb, hcw, hL1w, Or.inl (by omega)⟩⟩).elim
  have hT3 : ∀ w, t ≤ w → w ≤ t + k → 4 ≤ (free (occ (pos w))).card ∧
      (L1 (occ (pos w))).Nonempty ∧ 2 ≤ (L2 (occ (pos w))).card ∧
      (L3 (occ (pos w))).Nonempty ∧
      (free (occ (pos w))).card = (free (occ (pos t))).card := by
    intro w hw1 hw2
    obtain ⟨hb, -, h1, h2, h3⟩ := hall (w - t) (by omega)
    rw [show t + (w - t) = w by omega] at hb h1 h2 h3
    exact ⟨by omega, h1, h2, h3, hb⟩
  have hstep : ∀ w, t ≤ w → w < t + k →
      (pos (w + 1) (rrAct σ hk w) = pos w (rrAct σ hk w) ∧ occ (pos (w + 1)) = occ (pos w)) ∨
        (pos (w + 1) (rrAct σ hk w) ∉ occ (pos w) ∧
          occ (pos (w + 1)) = insert (pos (w + 1) (rrAct σ hk w)) (occ (pos w)) ∧
          (∀ i t', (i, t') ∈ L0 (occ (pos (w + 1))) →
            (i, t') ∈ L0 (occ (pos w)) ∧ pos (w + 1) (rrAct σ hk w) i ≠ t') ∧
          ∀ i s v, (i, s) ∈ L2 (occ (pos (w + 1))) → v ∈ occ (pos w) → v i = s →
            flip v i ∉ occ (pos (w + 1)) → (i, s) ∈ L3 (occ (pos w))) := by
    intro w hw1 hw2
    obtain ⟨h4w, h1, h2, h3, hb⟩ := hT3 w hw1 (by omega)
    obtain ⟨-, -, h2', -, hb'⟩ := hT3 (w + 1) (by omega) (by omega)
    exact t3_step h4w h1 h2 h3 ((mem_occ _ _).2 ⟨_, rfl⟩) (hrun.lands w) (hrun.occ_step w)
      (by omega) h2'
  -- along the stretch the occupied set grows and `L0` shrinks
  have hchain : ∀ a b, t ≤ a → a ≤ b → b ≤ t + k →
      occ (pos a) ⊆ occ (pos b) ∧ L0 (occ (pos b)) ⊆ L0 (occ (pos a)) := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => intro _; exact ⟨subset_rfl, subset_rfl⟩
    | succ b hab ih =>
      intro hb
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rcases hstep b (by omega) (by omega) with ⟨-, e⟩ | ⟨-, e, hL0, -⟩
      · rw [e]; exact ⟨ih1, ih2⟩
      · refine ⟨ih1.trans (by rw [e]; exact Finset.subset_insert _ _), fun c hc => ih2 ?_⟩
        obtain ⟨i, t'⟩ := c
        exact (hL0 i t' hc).1
  -- the final state has a T3 move: a cut `(i, s)` and a robot `r` at `v`
  obtain ⟨⟨i, s⟩, hi3⟩ := (hT3 (t + k) (by omega) le_rfl).2.2.2.1
  have hi3' := hi3
  simp only [L3, Finset.mem_filter] at hi3'
  obtain ⟨hi2, v, hvT, hvi, hfv⟩ := hi3'
  obtain ⟨r, hr⟩ := (mem_occ _ _).1 hvT
  obtain ⟨u, hu1, hu2, hur⟩ := rrAct_cover σ hk t r
  have hnot : ∀ u', u < u' → u' < t + k → rrAct σ hk u' ≠ r := fun u' h1 h2 e => by
    have := rrAct_window_inj σ hk (s := t) (t := u') (t' := u) (by omega) (by omega) hu1 hu2
      (e.trans hur.symm)
    omega
  have hidle : ∀ w, u + 1 ≤ w → w ≤ t + k → pos w r = pos (u + 1) r := fun w h1 _ =>
    hrun.idle h1 r (fun u' h1' h2' => hnot u' (by omega) (by omega))
  have hvq : pos (u + 1) r = v := by rw [← hidle (t + k) (by omega) le_rfl, hr]
  have hi0 : (i, s) ∈ L0 (occ (pos (t + k))) :=
    (Finset.mem_filter.1 (Finset.mem_filter.1 hi2).1).1
  rcases hstep u hu1 hu2 with ⟨hstay, -⟩ | ⟨-, -, hL0, -⟩
  · -- `r` did not move at `u`: the cut was in `L3` already at `u`, so `r` had a T3 move
    rw [hur] at hstay
    have hpos : ∀ w, u ≤ w → w ≤ t + k → pos w r = v := by
      intro w h1 h2
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · rw [← hstay, hvq]
      · rw [hidle w h1 h2, hvq]
    have hback : ∀ n, n ≤ t + k - u → (i, s) ∈ L3 (occ (pos (t + k - n))) := by
      intro n
      induction n with
      | zero => intro _; simpa using hi3
      | succ n ih =>
        intro hn
        have ih' := ih (by omega)
        have hw1 : t + k - n = (t + k - (n + 1)) + 1 := by omega
        rw [hw1] at ih'
        have hvw : v ∈ occ (pos (t + k - (n + 1))) :=
          (mem_occ _ _).2 ⟨r, hpos _ (by omega) (by omega)⟩
        have hfvw : flip v i ∉ occ (pos (t + k - (n + 1) + 1)) := fun h =>
          hfv ((hchain _ (t + k) (by omega) (by omega) le_rfl).1 h)
        rcases hstep (t + k - (n + 1)) (by omega) (by omega) with ⟨-, e'⟩ | ⟨-, -, -, hb3⟩
        · rw [← e']; exact ih'
        · exact hb3 i s v (Finset.mem_filter.1 ih').1 hvw hvi hfvw
    have hu3 : (i, s) ∈ L3 (occ (pos u)) := by
      have := hback (t + k - u) le_rfl
      rwa [show t + k - (t + k - u) = u by omega] at this
    obtain ⟨h4u, h1u, h2u, h3u, -⟩ := hT3 u hu1 (by omega)
    have hland := hrun.lands u
    rw [hur] at hland
    have hpu : pos u r = v := hpos u le_rfl (by omega)
    rw [hpu] at hland hstay
    exact t3_moves h4u h1u h2u h3u hland hu3 hvi
      (fun h => hfv ((hchain u (t + k) hu1 (by omega) le_rfl).1 h)) hstay
  · -- `r` moved at `u`: it lies on the `D`-side of every later `L0` cut
    rw [hur, hvq] at hL0
    exact (hL0 i s ((hchain (u + 1) (t + k) (by omega) (by omega) le_rfl).2 hi0)).2 hvi

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
