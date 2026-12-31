module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHRun
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHBigEquiv
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHBigQb
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHNoT7

@[expose] public section

/-!
# Algorithm `A_H`: Task T6 (`L1 = ∅`, `Q_b` not full) ends within one epoch

Source: [Cicerone2025Gathering] §5.2 Task T6 and Lemma 9 (PDF p. 17; H1: after the move
`occ(S) ≠ occ(D)`, so one of T2–T5 applies; H2: "in one robot movement, the configuration is
changed so that the precondition of T6 is no longer valid"; H3: the move cannot fill `Q_b`);
T7 is never taken (`HypercubeAHNoT7.coreBig_of_not_L1`).
Subtask of #1189 (`HypercubeAHDescent.descent_nonfull`).

In Lean, "one of T2–T5 applies" is `L1 ≠ ∅` at the same `b ≥ 4` with `Q_b` not full (the first
branch of `coreBig`); the conclusion also allows `b` to drop, which the paper's proof excludes
("the dimension of the minimum bounding hypercube does not decrease") but which costs nothing
downstream.  "One robot movement" becomes "within `k` rounds": under round robin the first round
in which some robot moves comes within one epoch, because the robot on the node given by
`T6_of_not_L1` has a nonempty move set and is activated within every `k` rounds.

| Source | Lean name | Status |
| --- | --- | --- |
| (counting helper for one move onto an empty node) | `t6_filter_count_after_empty_flip` | PROVED |
| Lemma 9, H1–H3 for one T6 move | `t6_exit_of_empty_flip` | PROVED |
| Lemma 9, one epoch | `descent_T6` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

/-- **Counting one move onto an empty node.**  A robot leaves `p` for a node `q ∉ A`; the
occupied set becomes `B = insert q A` (other robots stay on `p`) or `B = insert q (A.erase p)`
(`p` empties), as in `IsRun.occ_step`.  Then for every predicate `P` on nodes, the number of
occupied nodes satisfying `P` grows by at most one, and by exactly one when `q` satisfies `P`
and `p` does not.  Pure `Finset` lemma, no hypothesis on `p`.

Used by `t6_exit_of_empty_flip` with `P = True` (`|S'| ≤ |S| + 1`), with `P` = "on the `D`-side
of the crossed cut" (that side gains a node) and with `P` = "on the `D`-side of a cut `(j, b)`"
(no `D`-side occupancy grows by more than one, so `mx` grows by at most one). -/
theorem t6_filter_count_after_empty_flip {α : Type*} [DecidableEq α]
    {A B : Finset α} {p q : α} (P : α → Prop) [DecidablePred P]
    (hq : q ∉ A) (hB : B = insert q A ∨ B = insert q (A.erase p)) :
    (B.filter P).card ≤ (A.filter P).card + 1 ∧
      (¬ P p → P q → (B.filter P).card = (A.filter P).card + 1) := by
  have hsub : B.filter P ⊆ insert q (A.filter P) := by
    intro z hz
    obtain ⟨hzB, hzP⟩ := Finset.mem_filter.1 hz
    have hzA : z = q ∨ z ∈ A := by
      rcases hB with e | e
      · rw [e] at hzB
        exact Finset.mem_insert.1 hzB
      · rw [e] at hzB
        rcases Finset.mem_insert.1 hzB with he | hzA
        · exact Or.inl he
        · exact Or.inr (Finset.mem_erase.1 hzA).2
    rcases hzA with e | hzA
    · exact Finset.mem_insert.2 (Or.inl e)
    · exact Finset.mem_insert.2 (Or.inr (Finset.mem_filter.2 ⟨hzA, hzP⟩))
  refine ⟨(Finset.card_le_card hsub).trans (Finset.card_insert_le _ _), ?_⟩
  intro hpP hqP
  have hback : insert q (A.filter P) ⊆ B.filter P := by
    intro z hz
    apply Finset.mem_filter.2
    rcases Finset.mem_insert.1 hz with rfl | hz
    · refine ⟨?_, hqP⟩
      rcases hB with e | e <;> rw [e] <;> exact Finset.mem_insert_self _ _
    · obtain ⟨hzA, hzP⟩ := Finset.mem_filter.1 hz
      refine ⟨?_, hzP⟩
      rcases hB with e | e
      · rw [e]
        exact Finset.mem_insert.2 (Or.inr hzA)
      · rw [e]
        have hzNe : z ≠ p := fun e => hpP (e ▸ hzP)
        exact Finset.mem_insert.2 (Or.inr (Finset.mem_erase.2 ⟨hzNe, hzA⟩))
  rw [Finset.Subset.antisymm hsub hback]
  exact Finset.card_insert_of_notMem (fun h => hq (Finset.mem_filter.1 h).1)

/-- **One move of Task T6 ends Task T6** ([Cicerone2025Gathering] Lemma 9, H1–H3, p. 17).
Let `L1 S = ∅` and `Q_b` not full (`|S| < 2^b`), and let the robot at `p ∈ S` cross a free
coordinate `i` onto the empty node `flip p i`, giving `S'` (either form of `hstep`).  Then `b`
drops, or `b` is unchanged, `Q_b` is still not full and `L1 S' ≠ ∅`.

Proof: with `L1 = ∅` every cut of a free coordinate is in `L0`, so both sides of the cut
`(i, p i)` hold `mx S` occupied nodes and `|S| = 2 mx S`; as `|S|` and `2^b` are even,
`|S'| ≤ |S| + 1 < 2^b` (H3).  If `b` does not drop, `free S' = free S`; the `D`-side of
`(i, p i)` gains `flip p i` and reaches `mx S + 1`, no `D`-side grows by more than one, so this
cut is in `L0 S'` with `oS < oD`, i.e. in `L1 S'` (H1/H2).  The hypothesis `b ≥ 4` is not
needed here. -/
theorem t6_exit_of_empty_flip {d : ℕ} {S S' : Finset (Fin d → Bool)}
    {p : Fin d → Bool} {i : Fin d}
    (hL1 : ¬ (L1 S).Nonempty) (hfull : S.card < 2 ^ (free S).card)
    (hp : p ∈ S) (hi : i ∈ free S) (hq : flip p i ∉ S)
    (hstep : S' = insert (flip p i) S ∨ S' = insert (flip p i) (S.erase p)) :
    (free S').card < (free S).card ∨
      ((free S').card = (free S).card ∧ S'.card < 2 ^ (free S').card ∧
        (L1 S').Nonempty) := by
  have hsub := free_step_subset_big hp hi hstep
  rcases lt_or_eq_of_le (Finset.card_le_card hsub) with hlt | heq
  · exact Or.inl hlt
  have hfree : free S' = free S :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq heq.symm)
  have oldD (j : Fin d) (b : Bool) (hj : j ∈ free S) : oD S (j, b) = mx S :=
    (Finset.mem_filter.1 (mem_L0_of_not_L1 hL1 ⟨i, hi⟩ hj b)).2
  let cut : Fin d × Bool := (i, p i)
  have hDst : oD S cut = mx S := oldD i (p i) hi
  have hSrc : oS S cut = mx S := by
    change oS S (i, p i) = mx S
    rw [oS_eq_oD_not]
    exact oldD i (!(p i)) hi
  have hbalanced : S.card = mx S + mx S := by
    simpa only [hSrc, hDst] using (oS_add_oD S cut).symm
  have hcard : S'.card ≤ S.card + 1 := by
    simpa using (t6_filter_count_after_empty_flip (fun _ => True) hq hstep).1
  have hnonfull : S'.card < 2 ^ (free S').card := by
    rw [heq]
    have hpos : 0 < (free S).card := Finset.card_pos.2 ⟨i, hi⟩
    have hpow : (2 : ℕ) ^ (free S).card = 2 ^ ((free S).card - 1) * 2 := by
      calc
        _ = (2 : ℕ) ^ ((free S).card - 1 + 1) :=
          congrArg (fun n : ℕ => (2 : ℕ) ^ n) (by omega)
        _ = _ := pow_succ _ _
    omega
  have hcut : cut ∈ pairs S' := by
    have hi' : i ∈ free S' := by rwa [hfree]
    simpa only [cut, pairs, Finset.mem_product, Finset.mem_univ, and_true] using hi'
  have hrise : oD S' cut = mx S + 1 := by
    have hqD : flip p i i ≠ p i := by
      rw [flip_apply_self]
      cases p i <;> simp
    have hcount :=
      (t6_filter_count_after_empty_flip (fun z => z i ≠ p i) hq hstep).2
        (by simp) hqD
    change oD S' cut = oD S cut + 1 at hcount
    rwa [hDst] at hcount
  have hmax : mx S' ≤ mx S + 1 := by
    obtain ⟨⟨j, b⟩, hj, hmx⟩ :=
      Finset.exists_mem_eq_sup (pairs S') ⟨cut, hcut⟩ (oD S')
    change mx S' = oD S' (j, b) at hmx
    have hj' : j ∈ free S' := by
      simpa only [pairs, Finset.mem_product, Finset.mem_univ, and_true] using hj
    rw [hmx, ← oldD j b (hsub hj')]
    exact (t6_filter_count_after_empty_flip (fun z => z j ≠ b) hq hstep).1
  have hcut_le : oD S' cut ≤ mx S' := Finset.le_sup (f := oD S') hcut
  have hcut_max : oD S' cut = mx S' := by omega
  have hcut_lt : oS S' cut < oD S' cut := by
    have hsum := oS_add_oD S' cut
    omega
  exact Or.inr ⟨heq, hnonfull, cut,
    Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hcut, hcut_max⟩, hcut_lt⟩⟩

/-- **T6 ends within one epoch** ([Cicerone2025Gathering] Lemma 9, p. 17): in a round-robin
run of `A_H` (`IsRun pos (rrAct σ hk)`, `k` robots), from a round `t` with `b ≥ 4`, `Q_b` not
full and `L1 = ∅`, there is `s ≤ k` such that at round `t + s` `b` has dropped, or `b` is
unchanged, `Q_b` is not full and `L1 ≠ ∅` (one of Tasks T2–T5 applies).

`b ≥ 4` makes the moves those of `coreBig` (`ahFlips_eq_coreBig`), and with `L1 = ∅` and `Q_b`
not full they are the T6 moves (`coreBig_of_not_L1`).  The robot on the node given by
`T6_of_not_L1` has a T6 move, so it moves when activated (`rrAct_cover`, within `k` rounds);
hence some robot moves at a first round `t + n`, `n < k`, before which nothing changed.  That
move is a T6 move from the occupied set at `t`, and `t6_exit_of_empty_flip` gives the claim at
`t + n + 1`. -/
theorem descent_T6 : ∀ {d k : ℕ} (σ : Equiv.Perm (Fin k)) (hk : 0 < k)
    (pos : ℕ → Fin k → W d), IsRun pos (rrAct σ hk) → ∀ t : ℕ,
    4 ≤ (free (occ (pos t))).card → (occ (pos t)).card < 2 ^ (free (occ (pos t))).card →
    ¬ (L1 (occ (pos t))).Nonempty →
    ∃ s, s ≤ k ∧ ((free (occ (pos (t + s)))).card < (free (occ (pos t))).card ∨
      ((free (occ (pos (t + s)))).card = (free (occ (pos t))).card ∧
        (occ (pos (t + s))).card < 2 ^ (free (occ (pos (t + s)))).card ∧
        (L1 (occ (pos (t + s)))).Nonempty)) := by
  classical
  intro d k σ hk pos hrun t hb hnfull hL1
  let S := occ (pos t)
  change 4 ≤ (free S).card at hb
  change S.card < 2 ^ (free S).card at hnfull
  change ¬ (L1 S).Nonempty at hL1
  have hS : S.Nonempty :=
    ⟨pos t ⟨0, hk⟩, (mem_occ _ _).2 ⟨⟨0, hk⟩, rfl⟩⟩
  have hflips (p : Fin d → Bool) :
      ahFlips S p =
        Finset.univ.filter (fun i => ∃ b, (i, b) ∈ L0 S ∧ p i = b ∧ flip p i ∉ S) := by
    rw [ahFlips_eq_coreBig hb, coreBig_of_not_L1 hS hL1, if_pos hnfull]
  obtain ⟨⟨i, b⟩, hcut, p, hp, hpi, hq⟩ := T6_of_not_L1 hS hL1 hnfull
  obtain ⟨r, hr⟩ := (mem_occ (pos t) p).1 hp
  have hi : i ∈ ahFlips S p := by
    rw [hflips]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hcut, hpi, hq⟩
  have same_before (n : ℕ)
      (h : ∀ m : ℕ, m < n → pos (t + m + 1) = pos t) :
      pos (t + n) = pos t := by
    cases n with
    | zero => rfl
    | succ n => exact h n (Nat.lt_succ_self n)
  obtain ⟨u, htu, huk, hur⟩ := rrAct_cover σ hk t r
  have hex : ∃ n : ℕ, n < k ∧ pos (t + n + 1) ≠ pos t := by
    by_contra h
    have hsame (m : ℕ) (hm : m < k) : pos (t + m + 1) = pos t := by
      by_contra he
      exact h ⟨m, hm, he⟩
    let m := u - t
    have hm : m < k := by
      dsimp [m]
      omega
    have hu : t + m = u := by
      dsimp [m]
      omega
    have hbefore : pos u = pos t := by
      rw [← hu]
      exact same_before m (fun j hj => hsame j (hj.trans hm))
    have hafter : pos (u + 1) = pos t := by
      simpa only [hu] using hsame m hm
    have hl := hrun.lands u
    rw [hafter, hbefore, hur, hr] at hl
    change p ∈ ahNext S p at hl
    rcases mem_ahNext hl with ⟨hzero, _⟩ | ⟨j, _, he⟩
    · simpa [hzero] using hi
    · exact flip_ne _ _ he.symm
  let n := Nat.find hex
  have hn : n < k ∧ pos (t + n + 1) ≠ pos t := Nat.find_spec hex
  let v := t + n
  have hv : pos v = pos t := by
    apply same_before n
    intro m hm
    by_contra he
    exact Nat.find_min hex hm ⟨hm.trans hn.1, he⟩
  have hvS : occ (pos v) = S := by rw [hv]
  let a := rrAct σ hk v
  let x := pos v a
  let y := pos (v + 1) a
  have hmove : y ≠ x := by
    intro e
    apply hn.2
    change pos (v + 1) = pos t
    rw [← hv]
    funext z
    by_cases hz : z = a
    · subst z
      exact e
    · exact hrun.stays v z hz
  have hx : x ∈ S := by
    rw [← hvS]
    exact (mem_occ _ _).2 ⟨a, rfl⟩
  have hl : y ∈ ahNext S x := by
    rw [← hvS]
    exact hrun.lands v
  obtain ⟨j, hj, hy⟩ := (mem_ahNext hl).resolve_left (fun h => hmove h.2)
  rw [hflips] at hj
  obtain ⟨c, hjL0, _, hjempty⟩ := (Finset.mem_filter.1 hj).2
  have hjFree : j ∈ free S := by
    have hpair : (j, c) ∈ pairs S := (Finset.mem_filter.1 hjL0).1
    simpa only [pairs, Finset.mem_product, Finset.mem_univ, and_true] using hpair
  let R := occ (pos (v + 1))
  have hstep : R = insert (flip x j) S ∨ R = insert (flip x j) (S.erase x) := by
    have he := hrun.occ_step v
    change R = insert y (occ (pos v)) ∨
      R = insert y ((occ (pos v)).erase x) at he
    simpa only [hvS, hy] using he
  refine ⟨n + 1, by omega, ?_⟩
  rw [show t + (n + 1) = v + 1 by simp [v, Nat.add_assoc]]
  exact t6_exit_of_empty_flip hL1 hnfull hx hjFree hjempty hstep

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
