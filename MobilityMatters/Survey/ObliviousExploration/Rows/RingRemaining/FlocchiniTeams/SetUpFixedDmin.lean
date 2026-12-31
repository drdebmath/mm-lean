module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedA
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedB1One
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedB1Pairs
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedB1Sym
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedB2
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedFair

@[expose] public section

/-!
# no fair Set-Up run of types A/B at a fixed interdistance [Flocchini2013Ring Lemmas 3.2-3.5]

Subtask of hub task 2396 (FlocchiniTeams/SetUpTerm.lean). See the brief.

| Item | Lean | Status |
|---|---|---|
| no fair run of types A, B1, B2 keeps the interdistance forever | `setup_fixed_dmin` | PROVED from the six subtask contracts (#2769–2774) |

[Flocchini2013Ring], Lemmas 3.1–3.5, pp. 10–13. A type A move decreases the rank
given by the deficit in block mass and the best eligible gap. From a type B configuration,
the next non-idle round either grows a block beyond the minimum size or supplies a target
for subsequent type A rounds. At the next type B configuration the base-`(k + 1)`
block mass is strictly greater. Fairness rules out constant tails.

`#print axioms setup_fixed_dmin`: `propext`, `Classical.choice`, `Quot.sound` (hub build of
8 Dec 2026, all six subtasks #2769–2774 sorry-free). Import closure: 76 files, of which 62
same-family proof files (the B1Sym subtask alone brings 50); every subtask import is needed.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- A one-unit gain in the exponent above a threshold outweighs all smaller contributions. -/
def fixedMass {n k : ℕ} (c : Fin k → ZMod n) : ℕ :=
  ∑ i : Fin k, (k + 1) ^ fixedBlockSize c i

/-- A crude uniform upper bound for `fixedMass c`: `k` copies of the maximal term `(k + 1) ^ (2 * n + 1)`. Each robot's block size is at most `2 * n + 1`, so each summand in `fixedMass` is at most that term and there are `k` summands. -/
def fixedMassBound (n k : ℕ) : ℕ := k * (k + 1) ^ (2 * n + 1)

/-- Taking a prefix of a list while a Boolean predicate holds never lengthens the list: the length of `xs.takeWhile p` is at most the length of `xs`, for every predicate `p` and list `xs`. -/
private theorem fixed_takeWhile_le (p : ℕ → Bool) (xs : List ℕ) :
    (xs.takeWhile p).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [List.takeWhile, h, ih]

/-- The base-`(k + 1)` block mass `fixedMass c` of any configuration `c` is at most `fixedMassBound n k`. This bounds the deficit `fixedMassBound n k - fixedMass c` used in `fixedARank` and in `setup_fixed_dmin`. -/
private theorem fixedMass_le_bound {n k : ℕ} (c : Fin k → ZMod n) :
    fixedMass c ≤ fixedMassBound n k := by
  unfold fixedMass fixedMassBound
  calc
    _ ≤ Finset.univ.card • ((k + 1) ^ (2 * n + 1)) := by
      apply Finset.sum_le_card_nsmul
      intro i _
      apply Nat.pow_le_pow_right (by omega)
      have hK : kk n (cfgOf c) ≤ n := by
        unfold kk occ
        simpa using List.length_filter_le (fun x => decide (0 < cfgOf c x)) (List.range n)
      unfold fixedBlockSize bsize fwdRun bwdRun
      have hf := fixed_takeWhile_le
        (fun t => link n (cfgOf c) (((occ n (cfgOf c)).idxOf (c i).val) + t))
        (List.range (kk n (cfgOf c)))
      have hb := fixed_takeWhile_le
        (fun t => link n (cfgOf c) (((occ n (cfgOf c)).idxOf (c i).val) + kk n (cfgOf c) - 1 - t))
        (List.range (kk n (cfgOf c)))
      simp only [List.length_range] at hf hb
      omega
    _ = _ := by simp

/-- The best eligible type-A target gap `fixedATargetGap n g` is at most `n`: the gap is a fold of `min` starting from `n` over the distances to blocks of largest eligible size in `g`, so the initial value `n` bounds the result. -/
private theorem fixedATargetGap_le (n : ℕ) (g : ℕ → ℕ) : fixedATargetGap n g ≤ n := by
  unfold fixedATargetGap
  generalize (((fixedACandidates n g).filter fun q => q.1 == fixedATargetSize n g).map
    (·.2.1)) = l
  induction l with
  | nil => exact le_rfl
  | cons x l ih => exact (min_le_right _ _).trans ih

/-- The rank of a configuration `c` for type-A progress: the deficit `fixedMassBound n k - fixedMass c` scaled by `n + 1`, plus the best eligible target gap `fixedATargetGap n (cfgOf c)`. The scaling makes a unit gain in mass outweigh any possible change in the gap (which is at most `n` by `fixedATargetGap_le`), so the rank decreases under every actual type-A move (see `fixedARank_decreases`). -/
def fixedARank {n k : ℕ} (c : Fin k → ZMod n) : ℕ :=
  (fixedMassBound n k - fixedMass c) * (n + 1) + fixedATargetGap n (cfgOf c)

/-- Under `FixedSetupAProgress c c'`, the rank strictly decreases: `fixedARank c' < fixedARank c`. Either some robot's block size grows strictly past `max 1 (fixedATargetSize n (cfgOf c))`, increasing `fixedMass`, or all block sizes and the target size are unchanged and the target gap strictly decreases. The hypothesis `hk : 17 ≤ k` is part of the signature (the progress conditions are only invoked in that regime). -/
private theorem fixedARank_decreases {n k : ℕ} (hk : 17 ≤ k) (c c' : Fin k → ZMod n)
    (h : FixedSetupAProgress c c') : fixedARank c' < fixedARank c := by
  rcases h.progress with ⟨i, hi, hj⟩ | ⟨heq, _, _, hgap⟩
  · have hmass : fixedMass c < fixedMass c' := by
      apply Finset.sum_lt_sum
      · intro j _
        exact Nat.pow_le_pow_right (by omega) (h.sizes j)
      · refine ⟨i, Finset.mem_univ i, Nat.pow_lt_pow_right (by omega) ?_⟩
        rw [hi]
        exact (le_max_left _ _).trans_lt hj
    have hbound := fixedMass_le_bound c'
    have hdiff : fixedMassBound n k - fixedMass c' + 1 ≤ fixedMassBound n k - fixedMass c :=
      by omega
    have hmul := Nat.mul_le_mul_right (n + 1) hdiff
    rw [Nat.add_mul, one_mul] at hmul
    have hgap := fixedATargetGap_le n (cfgOf c')
    unfold fixedARank
    omega
  · have hm : fixedMass c' = fixedMass c :=
      Finset.sum_congr rfl fun i _ => by rw [heq i]
    simp only [fixedARank, hm, Nat.add_lt_add_iff_left, hgap]

/-- A sequence of `FixedSetupRound`s that moves infinitely often cannot stay of kind `.A` forever: given `hk : 17 ≤ k`, `hkn : k < n`, `hc : Nat.Coprime n k`, every consecutive pair satisfying `hr`, and liveness `hlive` (for every `T` some `t ≥ T` has `c (t + 1) ≠ c t`), there is some `t ≥ T` with `kind n (cfgOf (c t)) ≠ .A`. The argument is by contradiction from the minimal value of `fixedARank` along the tail, which strictly decreases at every moving round. -/
private theorem fixedSetupA_exit (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n)
    (hc : Nat.Coprime n k) (c : ℕ → Fin k → ZMod n)
    (hr : ∀ t, FixedSetupRound n k (c t) (c (t + 1)))
    (hlive : ∀ T, ∃ t ≥ T, c (t + 1) ≠ c t) (T : ℕ) :
    ∃ t ≥ T, kind n (cfgOf (c t)) ≠ .A := by
  classical
  by_contra hNoExit
  have hA : ∀ t ≥ T, kind n (cfgOf (c t)) = .A :=
    fun t ht => by
      by_contra hne
      exact hNoExit ⟨t, ht, hne⟩
  have hDecrease : ∀ t ≥ T, fixedARank (c (t + 1)) ≤ fixedARank (c t) := by
    intro t ht
    by_cases he : c (t + 1) = c t
    · simp [he]
    · exact (fixedARank_decreases hk _ _
        (fixed_setup_A n k hk hkn hc _ _ (hr t) he (hA t ht))).le
  have hSome : ∃ v, ∃ t ≥ T, fixedARank (c t) = v := ⟨_, T, le_rfl, rfl⟩
  obtain ⟨u, hu, heu⟩ := Nat.find_spec hSome
  have hant (t : ℕ) (hut : u ≤ t) : fixedARank (c t) ≤ fixedARank (c u) := by
    induction t, hut using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (hDecrease j (hu.trans hj)).trans ih
  obtain ⟨t, hut, ht⟩ := hlive u
  have hle := hant t hut
  have hj := fixedARank_decreases hk _ _
    (fixed_setup_A n k hk hkn hc _ _ (hr t) ht (hA t (hu.trans hut)))
  have hmin := Nat.find_min' hSome ⟨t + 1, by omega, rfl⟩
  omega

/-- A `FixedSetupTransfer s c a` (threshold `s`, with `1 ≤ s`, block sizes above `s` non-decreasing, and either a robot growing past `s` or a type-A target of size at least `s`) is preserved through an actual type-A move `FixedSetupAProgress a b`: the result is `FixedSetupTransfer s c b`. Block sizes are non-decreasing under `hA`, so the retained and grown robots stay as required, and a target supplied at `a` either grows further or is carried unchanged to `b`. -/
private theorem fixedTransfer_through_A {n k s : ℕ} (c a b : Fin k → ZMod n)
    (h : FixedSetupTransfer s c a) (hA : FixedSetupAProgress a b) :
    FixedSetupTransfer s c b := by
  rcases h with ⟨hs, hkeep, hgain | ⟨_, htarget⟩⟩
  · obtain ⟨i, hi, hj⟩ := hgain
    exact ⟨hs, fun j hj' => (hkeep j hj').trans (hA.sizes j),
      Or.inl ⟨i, hi, hj.trans_le (hA.sizes i)⟩⟩
  · refine ⟨hs, fun j hj => (hkeep j hj).trans (hA.sizes j), ?_⟩
    rcases hA.progress with ⟨i, hi, hj⟩ | ⟨_, hnext, heq, _⟩
    · refine Or.inl ⟨i, ?_, htarget.trans_lt ((le_max_right _ _).trans_lt hj)⟩
      by_contra hn
      have hlarge := hkeep i (Nat.lt_of_not_ge hn)
      omega
    · exact Or.inr ⟨hnext, heq ▸ htarget⟩

/-- If `FixedSetupTransfer s c c'` holds and the landing configuration is not of kind `.A` (`hB`), then `fixedMass c < fixedMass c'`. The target alternative of the transfer would give `kind n (cfgOf c') = .A`, contradicting `hB`, so a robot in a block of size at most `s` in `c` must have grown past `s` in `c'`; in base `k + 1` this single gain outweighs all blocks that stayed at most `s`, while blocks above `s` do not shrink. -/
private theorem fixedMass_grows {n k s : ℕ} (c c' : Fin k → ZMod n)
    (h : FixedSetupTransfer s c c') (hB : kind n (cfgOf c') ≠ .A) :
    fixedMass c < fixedMass c' := by
  classical
  obtain ⟨_, hkeep, hgain | htarget⟩ := h
  · obtain ⟨j, hj, hj'⟩ := hgain
    let small : Finset (Fin k) := Finset.univ.filter fun i => fixedBlockSize c i ≤ s
    let large : Finset (Fin k) := Finset.univ.filter fun i => ¬ fixedBlockSize c i ≤ s
    have hsplit (a : Fin k → ZMod n) : fixedMass a =
        small.sum (fun i => (k + 1) ^ fixedBlockSize a i) +
          large.sum (fun i => (k + 1) ^ fixedBlockSize a i) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hsmall : small.sum (fun i => (k + 1) ^ fixedBlockSize c i) ≤ k * (k + 1) ^ s := by
      calc
        _ ≤ small.card • ((k + 1) ^ s) := by
          apply Finset.sum_le_card_nsmul
          intro i hi
          apply Nat.pow_le_pow_right (by omega)
          exact (Finset.mem_filter.mp hi).2
        _ ≤ _ := by
          have hcard : small.card ≤ k := by simpa using small.card_le_univ
          exact Nat.mul_le_mul_right _ hcard
    have hcost : k * (k + 1) ^ s < (k + 1) ^ (s + 1) := by
      rw [pow_succ, Nat.mul_comm ((k + 1) ^ s) (k + 1)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
    have hnew : (k + 1) ^ (s + 1) ≤ small.sum (fun i => (k + 1) ^ fixedBlockSize c' i) := by
      apply (Nat.pow_le_pow_right (by omega : 0 < k + 1) (by omega : s + 1 ≤ fixedBlockSize c' j)).trans
      have hjmem : j ∈ small := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      exact Finset.single_le_sum (f := fun i => (k + 1) ^ fixedBlockSize c' i)
        (fun _ _ => Nat.zero_le _) hjmem
    have hlarge : large.sum (fun i => (k + 1) ^ fixedBlockSize c i) ≤
        large.sum (fun i => (k + 1) ^ fixedBlockSize c' i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact Nat.pow_le_pow_right (by omega) (hkeep i (Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2))
    rw [hsplit c, hsplit c']
    exact Nat.add_lt_add_of_lt_of_le (hsmall.trans_lt (hcost.trans_le hnew)) hlarge
  · exact (hB htarget.1).elim

/-- No fair Set-Up run of kinds A, B1 and B2 keeps the interdistance fixed forever. Given `hk : 17 ≤ k`, `hkn : k < n`, `hc : Nat.Coprime n k`, a step sequence `c` for `program k` satisfying `hstep`, fairness `hfair`, tower-freeness and non-finality at every time (`hsetup`), constant interdistance `hd` (`dmin` of every `c t` equals that of `c 0`), and no kind `.C` ever (`hnC`), the hypotheses are contradictory. The proof takes the first non-A time, the first moving round after it (a type-B move, hence a `FixedSetupTransfer`), follows the transfer through any intervening A rounds to the next non-A configuration, and contradicts minimality of the mass deficit by `fixedMass_grows`. -/
theorem setup_fixed_dmin (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : ℕ → Fin k → ZMod n) (hstep : ∀ t, Step (program k) n (c t) (c (t + 1)))
    (hfair : FairSeq (program k) n c)
    (hsetup : ∀ t, (∀ x < n, cfgOf (c t) x ≤ 1) ∧ ¬ IsFinal n (cfgOf (c t)))
    (hd : ∀ t, dmin n (cfgOf (c t)) = dmin n (cfgOf (c 0)))
    (hnC : ∀ t, kind n (cfgOf (c t)) ≠ .C) : False := by
  classical
  have hr (t : ℕ) : FixedSetupRound n k (c t) (c (t + 1)) :=
    ⟨hstep t, (hsetup t).1, (hsetup (t + 1)).1, (hd (t + 1)).trans (hd t).symm⟩
  have hlive := fixed_setup_not_idle n k hk hkn hc c hfair hsetup
  have hnext := fixedSetupA_exit n k hk hkn hc c hr hlive
  let deficit (t : ℕ) := fixedMassBound n k - fixedMass (c t)
  obtain ⟨u, _, hu⟩ := hnext 0
  have hSome : ∃ v, ∃ t, kind n (cfgOf (c t)) ≠ .A ∧ deficit t = v :=
    ⟨_, u, hu, rfl⟩
  obtain ⟨T, hB, hT⟩ := Nat.find_spec hSome
  -- Select the first non-idle round at or after T.
  have hMove := hlive T
  obtain ⟨hTu, hMoveU⟩ := Nat.find_spec hMove
  let u := Nat.find hMove
  change T ≤ u at hTu
  change c (u + 1) ≠ c u at hMoveU
  have hconst : c u = c T := by
    have h (j : ℕ) (hj : T ≤ j) : j ≤ u → c j = c T := by
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => rfl
      | succ j hj ih =>
        intro hju
        rw [← ih (by omega : j ≤ u)]
        by_contra he
        have hmin := Nat.find_min' hMove ⟨hj, he⟩
        change u ≤ j at hmin
        omega
    exact h u hTu le_rfl
  rw [← hconst] at hB
  have hTransfer : ∃ s, FixedSetupTransfer s (c u) (c (u + 1)) := by
    cases hK : kind n (cfgOf (c u)) with
    | A => exact (hB hK).elim
    | C => exact (hnC u hK).elim
    | D => exact ((hsetup u).2 ⟨(hsetup u).1, hK⟩).elim
    | B2 => exact fixed_setup_B2 n k hk hkn hc _ _ (hr u) hMoveU hK
    | B1 =>
      by_cases hL : ((robots n (cfgOf (c u))).filter (leader n (cfgOf (c u)))).length = 1
      · exact fixed_setup_B1_one n k hk hkn hc _ _ (hr u) hMoveU hK hL
      by_cases h2 : bsize n (cfgOf (c u)) 0 = 2
      · exact fixed_setup_B1_pairs n k hk hkn hc _ _ (hr u) hMoveU hK hL h2
      · exact fixed_setup_B1_sym n k hk hkn hc _ _ (hr u) hMoveU hK hL h2
  obtain ⟨s, hs⟩ := hTransfer
  -- Follow the A rounds, if any, up to the next configuration outside A.
  have hExit := hnext (u + 1)
  obtain ⟨hlo, hEnd⟩ := Nat.find_spec hExit
  let v := Nat.find hExit
  change u + 1 ≤ v at hlo
  change kind n (cfgOf (c v)) ≠ .A at hEnd
  have hkeep (j : ℕ) (hj : u + 1 ≤ j) : j ≤ v → FixedSetupTransfer s (c u) (c j) := by
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => hs
    | succ j hj ih =>
      intro hjv
      have hjA : kind n (cfgOf (c j)) = .A := by
        by_contra hn
        have hmin := Nat.find_min' hExit ⟨hj, hn⟩
        change v ≤ j at hmin
        omega
      have hp := ih (by omega : j ≤ v)
      by_cases he : c (j + 1) = c j
      · simpa only [he] using hp
      · exact fixedTransfer_through_A _ _ _ hp (fixed_setup_A n k hk hkn hc _ _ (hr j) he hjA)
  have hgrow := fixedMass_grows _ _ (hkeep v hlo le_rfl) hEnd
  rw [hconst] at hgrow
  have hbound := fixedMass_le_bound (c v)
  have hmin := Nat.find_min' hSome ⟨v, hEnd, rfl⟩
  dsimp [deficit] at hT hmin
  omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
