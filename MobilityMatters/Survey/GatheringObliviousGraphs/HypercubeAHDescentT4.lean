module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHRun
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHBigEquiv
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHT4Erase
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHT4Stretch
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.T4Lands

@[expose] public section

/-!
# Algorithm `A_H`: Task T4 (`|L2| ≥ 2`, `L3 = ∅`) ends within `O(1)` epochs

Source: [Cicerone2025Gathering] §5.2 Task T4, Lemma 5 (H1, H2), proof of Thm 4 p.18-19.
Subtask of #1265 (`HypercubeAHDescentT34.descent_T34`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5 (T4 leads to T2, T5, finitely many moves), epoch count | `descent_T4` | PROVED (with `t4_erase` #1437, `t4_stretch` #1438, both proved) |
| T4 moves land on occupied nodes (`L3 = ∅`) | `t4_lands` | PROVED |

Assembly: the first round of `[t, t + C k]` that leaves T4 at the same `b` (`t4_stretch`) is
entered by one move; it lands on an occupied node (`t4_lands`), so the occupied set is unchanged
or loses the mover `p`; then `b` dropped, or (`t4_erase`) `L1 ≠ ∅`, `L3 = ∅`, `Q_b` not full,
hence `|L2| ≤ 1`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

/-- **A T4 move lands on an occupied node.**  Let `S` be the occupied set with `b = |free S| ≥ 4`
(`h4`), `L1 S` nonempty, `|L2 S| ≥ 2` and `L3 S = ∅`, i.e. Task T4 of [Cicerone2025Gathering] §5.2.
If the robot at `p ∈ S` ends its activation at `q ∈ ahNext S p`, then either it stayed (`q = p`),
or it crossed a cut `(i, s) ∈ L2 S` from its `S`-side (`p i = s`), so `q = flip p i`, and `q` is
already occupied (`q ∈ S`).

Proof: by `h4` and `ahFlips_eq_coreBig` the moves are those of `coreBig`; `hL1`, `hL2`
(nonempty, `≠ 1`) and `hL3` select its T4 branch, which gives the cut `(i, s)`.  If `flip p i ∉ S`,
the cut `(i, s)` would lie in `L3 S` (filter of `L2 S` by a robot node with an empty neighbour
across the cut), contradicting `L3 S = ∅`.  The hypothesis `|S| < 2^b` is not needed.  This is
the step of `descent_T4` that keeps the occupied set from growing.  Same statement as
`HypercubeAHT4Stretch.st4_lands`. -/
theorem t4_lands {d : ℕ} {S : Finset (W d)} {p q : W d} (h4 : 4 ≤ (free S).card)
    (hL1 : (L1 S).Nonempty) (hL2 : 2 ≤ (L2 S).card)
    (hL3 : L3 S = ∅) (hp : p ∈ S) (hq : q ∈ ahNext S p) :
    q = p ∨ ∃ i s, (i, s) ∈ L2 S ∧ p i = s ∧ q = flip p i ∧ q ∈ S :=
  Shared.t4_lands h4 hL1 hL2 hL3 hp hq

/-- **Task T4 at `b` free coordinates**: the occupied set `S` has `|free S| = b`, `b ≥ 4`, its
bounding sub-cube `Q_b` is not full (`|S| < 2^b`), `L1 S ≠ ∅`, `|L2 S| ≥ 2` and `L3 S = ∅`
([Cicerone2025Gathering] §5.2, Task T4).  Definitionally the same predicate as `St4At` of
`HypercubeAHT4Stretch`, whose `t4_stretch` bounds how long it can hold at fixed `b`. -/
abbrev T4At {d : ℕ} (b : ℕ) (S : Finset (W d)) : Prop :=
  (free S).card = b ∧ 4 ≤ (free S).card ∧ S.card < 2 ^ (free S).card ∧ (L1 S).Nonempty ∧
    2 ≤ (L2 S).card ∧ L3 S = ∅

/-- **Task T4 ends within `O(1)` epochs** ([Cicerone2025Gathering] §5.2 Task T4, Lemma 5, proof
of Thm 4 pp.18-19).  There is a constant `C`, independent of `d`, `k`, the round-robin order `σ`
and the run, such that: for every run `pos` of `A_H` under round robin `rrAct σ hk`
(`IsRun`), if at round `t` the occupied set `S = occ (pos t)` is in Task T4 (`b = |free S| ≥ 4`,
`|S| < 2^b`, `L1 S ≠ ∅`, `|L2 S| ≥ 2`, `L3 S = ∅`), then within `s ≤ C * k` rounds (`C` epochs)
either `b` has dropped, or `b` is unchanged and the occupied set is in Task T2 or T5:
`Q_b` not full, `L1 ≠ ∅` and `|L2| ≤ 1`.

Proof: `C` is the constant of `t4_stretch`, so some round of `[t, t + C k]` is not `T4At b`;
take the first one, `t + v + 1` (`Nat.find`; it is not `t` itself).  At `t + v` the set is
`T4At b`, so by `t4_lands` the active robot either stays or lands on an occupied node
`flip p i` across a cut `(i, s) ∈ L2`.  By `IsRun.occ_step` the next occupied set is then the
same set (impossible, as T4 would still hold) or `S.erase p`.  By `free_mono` either
`|free|` drops (first disjunct), or it is kept, and then `t4_erase` gives `L1 ≠ ∅`, `L3 = ∅`;
`Q_b` stays not full since `|S.erase p| ≤ |S|`, and `|L2| ≥ 2` would make round `t + v + 1`
`T4At b` again, so `|L2| ≤ 1`.  Used by `HypercubeAHDescentT34.descent_T34` (#1265). -/
theorem descent_T4 : ∃ C : ℕ, ∀ {d k : ℕ} (σ : Equiv.Perm (Fin k)) (hk : 0 < k)
    (pos : ℕ → Fin k → W d), IsRun pos (rrAct σ hk) → ∀ t : ℕ,
    4 ≤ (free (occ (pos t))).card → (occ (pos t)).card < 2 ^ (free (occ (pos t))).card →
    (L1 (occ (pos t))).Nonempty → 2 ≤ (L2 (occ (pos t))).card → L3 (occ (pos t)) = ∅ →
    ∃ s, s ≤ C * k ∧ ((free (occ (pos (t + s)))).card < (free (occ (pos t))).card ∨
      ((free (occ (pos (t + s)))).card = (free (occ (pos t))).card ∧
        (occ (pos (t + s))).card < 2 ^ (free (occ (pos (t + s)))).card ∧
        (L1 (occ (pos (t + s)))).Nonempty ∧ (L2 (occ (pos (t + s)))).card ≤ 1)) := by
  classical
  obtain ⟨C, hC⟩ := t4_stretch
  refine ⟨C, ?_⟩
  intro d k σ hk pos h t h4 hc hL1 hL2 hL3
  have hex : ∃ u, u ≤ C * k ∧ ¬ T4At (free (occ (pos t))).card (occ (pos (t + u))) := by
    by_contra hn
    exact hC σ hk pos h t (fun u hu => Classical.byContradiction fun hP => hn ⟨u, hu, hP⟩)
  have h0 : T4At (free (occ (pos t))).card (occ (pos (t + 0))) :=
    ⟨rfl, h4, hc, hL1, hL2, hL3⟩
  have hne : Nat.find hex ≠ 0 := by
    intro e
    have := (Nat.find_spec hex).2
    rw [e] at this
    exact this h0
  obtain ⟨v, hv⟩ : ∃ v, Nat.find hex = v + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hPv : T4At (free (occ (pos t))).card (occ (pos (t + v))) := by
    have := Nat.find_min hex (show v < Nat.find hex by omega)
    by_contra hn
    exact this ⟨by have := (Nat.find_spec hex).1; omega, hn⟩
  have hnv : ¬ T4At (free (occ (pos t))).card (occ (pos (t + v + 1))) := by
    have := (Nat.find_spec hex).2
    rw [hv] at this
    exact this
  have hvle : v + 1 ≤ C * k := by rw [← hv]; exact (Nat.find_spec hex).1
  obtain ⟨hbv, h4v, hcv, hL1v, hL2v, hL3v⟩ := hPv
  have hp : pos (t + v) (rrAct σ hk (t + v)) ∈ occ (pos (t + v)) := (mem_occ _ _).2 ⟨_, rfl⟩
  have hstep := h.occ_step (t + v)
  rcases t4_lands h4v hL1v hL2v hL3v hp (h.lands (t + v)) with hqp | ⟨i, s, hi, hpi, hqf, hqS⟩
  · exfalso
    apply hnv
    have hocc : occ (pos (t + v + 1)) = occ (pos (t + v)) := by
      rw [hqp] at hstep
      rcases hstep with e | e
      · rw [e, Finset.insert_eq_of_mem hp]
      · rw [e, Finset.insert_erase hp]
    rw [hocc]
    exact ⟨hbv, h4v, hcv, hL1v, hL2v, hL3v⟩
  · have hqp : pos (t + v + 1) (rrAct σ hk (t + v)) ≠ pos (t + v) (rrAct σ hk (t + v)) := by
      rw [hqf]; exact flip_ne _ _
    rcases hstep with e | e
    · exfalso
      apply hnv
      rw [e, Finset.insert_eq_of_mem hqS]
      exact ⟨hbv, h4v, hcv, hL1v, hL2v, hL3v⟩
    · rw [Finset.insert_eq_of_mem (Finset.mem_erase.2 ⟨hqp, hqS⟩)] at e
      refine ⟨v + 1, hvle, ?_⟩
      rw [show t + (v + 1) = t + v + 1 from rfl, e]
      have hsub := free_mono (Finset.erase_subset (pos (t + v) (rrAct σ hk (t + v)))
        (occ (pos (t + v))))
      rcases lt_or_eq_of_le (Finset.card_le_card hsub) with hlt | heq
      · left; rw [← hbv]; exact hlt
      · right
        obtain ⟨hL1', hL3'⟩ := t4_erase hL1v hL3v hp hi hpi heq
        have hc' : ((occ (pos (t + v))).erase (pos (t + v) (rrAct σ hk (t + v)))).card <
            2 ^ (free ((occ (pos (t + v))).erase (pos (t + v) (rrAct σ hk (t + v))))).card := by
          rw [heq]; exact lt_of_le_of_lt (Finset.card_erase_le) hcv
        refine ⟨heq.trans hbv, hc', hL1', ?_⟩
        by_contra hL2'
        apply hnv
        rw [e]
        exact ⟨heq.trans hbv, by rw [heq]; exact h4v, hc', hL1', by omega, hL3'⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
