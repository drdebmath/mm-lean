module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ExploreMove
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ExploreRound
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ExploreOccupied
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ExploreCover

@[expose] public section

/-!
# the Exploration phase visits every node and stops [Flocchini2013Ring Thm 3.3]

Subtask of hub task 2384 (FlocchiniTeams/Program.lean). See the brief.

| Item | Lean | Status |
|---|---|---|
| the Exploration phase visits every node and stops [Flocchini2013Ring Thm 3.3] | `explore_completed` | PROVED (standard axioms only, accept.py 8 Dec 2026) |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- A default-indexed lookup in a list of nodes stays below `n` (when `0 < n`): every entry of `l` is below `n` and the fallback is `0`. This is the basic range fact behind `pj`, `blockNodes` and the walkers. -/
theorem ex_getD_lt {n : ℕ} (hn : 0 < n) (l : List ℕ) (hl : ∀ a ∈ l, a < n) (i : ℕ) :
    l.getD i 0 < n := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simpa using hn
  | some a => simpa using hl a (List.mem_of_getElem? h)

/-- The `j`-th occupied node `pj n g j` lies below `n`: it is read from `occ n g`, a filtered sublist of `List.range n`, with a default of `0`. -/
theorem ex_pj_lt {n : ℕ} (hn : 0 < n) (g : ℕ → ℕ) (j : ℕ) : pj n g j < n := by
  unfold pj
  refine ex_getD_lt hn _ ?_ _
  intro a ha
  unfold occ at ha
  simpa using (List.mem_filter.1 ha).1

/-- Every node of the block starting at robot `f`, `blockNodes n g f`, lies below `n`; the block lists occupied nodes `pj n g (f + t)`. -/
theorem ex_blockNodes_lt {n : ℕ} (hn : 0 < n) (g : ℕ → ℕ) (f : ℕ) :
    ∀ a ∈ blockNodes n g f, a < n := by
  intro a ha
  unfold blockNodes at ha
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 ha
  exact ex_pj_lt hn g _

/-- The start node of every walker of `walkers n g done` lies below `n`, in both the odd-`kk` branch (a block node) and the even branch (a border node of a block). It keeps walker positions inside the ring. -/
theorem ex_walkers_start_lt {n : ℕ} (hn : 0 < n) (g : ℕ → ℕ) (done : List (ℕ × ℕ)) :
    ∀ q ∈ walkers n g done, q.1 < n := by
  intro q hq
  unfold walkers at hq
  split_ifs at hq with h1
  · dsimp only at hq
    split_ifs at hq <;>
    · simp only [List.mem_singleton] at hq
      subst hq
      exact ex_getD_lt hn _ (ex_blockNodes_lt hn g _) _
  · obtain ⟨i, _, hq⟩ := List.mem_flatMap.1 hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ex_getD_lt hn _ (ex_blockNodes_lt hn g _) _
    · exact ex_getD_lt hn _ (ex_blockNodes_lt hn g _) _

theorem ex_start (n : ℕ) (hn : 0 < n) (g D : ℕ → ℕ) (done : List (ℕ × ℕ)) (hD : IsFinal n D)
    (hsel : Selection n D done) (hrest : tcRest n D done = [])
    (h0 : SameOn n g (applyMoves D done)) :
    EXFrom n g D done (List.replicate (walkers n D done).length 0) := by
  refine ⟨hD, hsel, hrest, by simp, ?_, ?_⟩
  · intro i
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> simp
  · intro x hx
    rw [h0 x hx]
    have hfix : ∀ q ∈ walkerMoves n (walkers n D done)
        (List.replicate (walkers n D done).length 0), q.2 = q.1 := by
      intro q hq
      unfold walkerMoves at hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      have hp1 : p.1 ∈ walkers n D done := (List.of_mem_zip hp).1
      have hp2 : p.2 ∈ List.replicate (walkers n D done).length 0 := (List.of_mem_zip hp).2
      have hz : p.2 = 0 := List.eq_of_mem_replicate hp2
      have hlt := ex_walkers_start_lt hn D done p.1 hp1
      simp only [stepFrom, fw, bw, hz]
      split_ifs
      · simp [Nat.mod_eq_of_lt hlt]
      · simp [Nat.mod_eq_of_lt hlt]
    set MV := walkerMoves n (walkers n D done) (List.replicate (walkers n D done).length 0)
    have key : (MV.filter fun q => q.2 == x) = (MV.filter fun q => q.1 == x) :=
      List.filter_congr (fun q hq => by rw [hfix q hq])
    show applyMoves D done x = applyMoves D done x + (MV.filter fun q => q.2 == x).length -
      (MV.filter fun q => q.1 == x).length
    rw [key]
    omega

theorem ex_walkerPlayers_mem (n : ℕ) (W : List (ℕ × ℕ × Bool)) (s : List ℕ) (j : ℕ)
    (hj : j < W.length) (hs : s.length = W.length)
    (hlt : s.getD j 0 < (W.getD j (0, 0, true)).2.1) :
    (stepFrom n (W.getD j (0, 0, true)).1 (s.getD j 0) (W.getD j (0, 0, true)).2.2,
      stepFrom n (W.getD j (0, 0, true)).1 (s.getD j 0 + 1) (W.getD j (0, 0, true)).2.2) ∈
        walkerPlayers n W s := by
  have hjs : j < s.length := hs ▸ hj
  have hz : j < (W.zip s).length := by simp [hj, hjs]
  have e1 : W.getD j (0, 0, true) = W[j] := by simp [List.getD_eq_getElem?_getD, hj]
  have e2 : s.getD j 0 = s[j] := by simp [List.getD_eq_getElem?_getD, hjs]
  rw [e1, e2] at hlt ⊢
  unfold walkerPlayers
  rw [List.mem_map]
  refine ⟨(W.zip s)[j], List.mem_filter.2 ⟨List.getElem_mem hz, ?_⟩, ?_⟩
  · simpa [List.getElem_zip] using hlt
  · simp [List.getElem_zip]

theorem explore_completed (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (c : ℕ → Fin k → ZMod n) (hstep : ∀ t, Step (program k) n (c t) (c (t + 1)))
    (hfair : FairSeq (program k) n c) (D : ℕ → ℕ) (done : List (ℕ × ℕ)) (hD : IsFinal n D)
    (hsel : Selection n D done) (hrest : tcRest n D done = [])
    (h0 : SameOn n (cfgOf (c 0)) (applyMoves D done)) :
    (∀ x < n, 0 < D x ∨ ∃ t i, c t i = (x : ZMod n)) ∧ ∃ T, ∀ t ≥ T, c t = c T := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hsumD : (∑ z ∈ Finset.range n, D z) = k := exc_sum n k (by omega) D done hsel (c 0) h0
  set W := walkers n D done with hW
  have hmv : ∀ t s, EXFrom n (cfgOf (c t)) D done s → ∀ i,
      c (t + 1) i = c t i ∨ ((c t i).val, (c (t + 1) i).val) ∈ walkerPlayers n W s := by
    intro t s hs i
    rcases hstep t i with h | ⟨b, hb⟩
    · exact Or.inl h
    · rcases (ex_moveOf n k hk hkn hc D done s (c t) hs hsumD i b).1 with h | h
      · exact Or.inl (hb.trans h)
      · right
        rw [hb]
        exact h
  have hround : ∀ t s, EXFrom n (cfgOf (c t)) D done s → ∃ s',
      EXFrom n (cfgOf (c (t + 1))) D done s' ∧
      (∀ j, s.getD j 0 ≤ s'.getD j 0 ∧ s'.getD j 0 ≤ s.getD j 0 + 1) ∧
      ∀ i, c (t + 1) i ≠ c t i → ∃ j, s.getD j 0 < s'.getD j 0 :=
    fun t s hs => ex_round n k hk hkn hc D done s (c t) (c (t + 1)) hs hsumD (hmv t s hs)
  obtain ⟨st, hst0, hstS⟩ : ∃ st : ℕ → List ℕ, st 0 = List.replicate W.length 0 ∧
      ∀ t, st (t + 1) = if h : EXFrom n (cfgOf (c t)) D done (st t) then
        Classical.choose (hround t (st t) h) else st t :=
    ⟨fun t => Nat.rec (List.replicate W.length 0) (fun t s =>
      if h : EXFrom n (cfgOf (c t)) D done s then Classical.choose (hround t s h) else s) t,
      rfl, fun _ => rfl⟩
  have hex : ∀ t, EXFrom n (cfgOf (c t)) D done (st t) := by
    intro t
    induction t with
    | zero => rw [hst0]; exact ex_start n (by omega) _ D done hD hsel hrest h0
    | succ t ih =>
      rw [hstS t]
      simp only [ih, ↓reduceDIte]
      exact (Classical.choose_spec (hround t (st t) ih)).1
  have hrel : ∀ t, (∀ j, (st t).getD j 0 ≤ (st (t + 1)).getD j 0 ∧
      (st (t + 1)).getD j 0 ≤ (st t).getD j 0 + 1) ∧
      ∀ i, c (t + 1) i ≠ c t i → ∃ j, (st t).getD j 0 < (st (t + 1)).getD j 0 := by
    intro t
    have h := hex t
    rw [hstS t]
    simp only [h, ↓reduceDIte]
    exact (Classical.choose_spec (hround t (st t) (hex t))).2
  let len : ℕ → ℕ := fun j => (W.getD j (0, 0, true)).2.1
  have hle : ∀ t j, (st t).getD j 0 ≤ len j := fun t j => (hex t).2.2.2.2.1 j
  let μ : ℕ → ℕ := fun t => ∑ j ∈ Finset.range W.length, (len j - (st t).getD j 0)
  have hμ : ∀ t, μ (t + 1) ≤ μ t ∧ (∀ i, c (t + 1) i ≠ c t i → μ (t + 1) < μ t) := by
    intro t
    obtain ⟨hmono, hmoved⟩ := hrel t
    constructor
    · apply Finset.sum_le_sum
      intro j _
      have := (hmono j).1
      omega
    · intro i hi
      obtain ⟨j, hj⟩ := hmoved i hi
      have hjL : j < W.length := by
        by_contra hjL
        rw [not_lt] at hjL
        have : (st (t + 1)).getD j 0 = 0 := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by rw [(hex (t + 1)).2.2.2.1]; exact hjL)]
          rfl
        omega
      apply Finset.sum_lt_sum
      · intro j' _
        have := (hmono j').1
        omega
      · exact ⟨j, Finset.mem_range.2 hjL, by have := hle (t + 1) j; omega⟩
  have hanti : Antitone μ := antitone_nat_of_succ_le fun t => (hμ t).1
  have hexm : ∃ m, ∃ T, μ T = m := ⟨_, 0, rfl⟩
  obtain ⟨T, hT⟩ := Nat.find_spec hexm
  have hμT : ∀ t ≥ T, μ t = μ T := by
    intro t ht
    have h1 := hanti ht
    have h2 := Nat.find_min' hexm ⟨t, rfl⟩
    omega
  have hconst : ∀ t ≥ T, c (t + 1) = c t := by
    intro t ht
    funext i
    by_contra h
    have := (hμ t).2 i h
    have e1 := hμT t ht
    have e2 := hμT (t + 1) (by omega)
    omega
  have hcT : ∀ t ≥ T, c t = c T := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih => rw [hconst t ht, ih]
  have hfin : ∀ j < W.length, (st T).getD j 0 = len j := by
    intro j hj
    by_contra hne
    have hlt : (st T).getD j 0 < len j := lt_of_le_of_ne (hle T j) hne
    obtain ⟨i, hi⟩ := ex_walker_occupied n k hk hkn hc D done (st T) (c T) (hex T) hsumD j hj
    have hmem := ex_walkerPlayers_mem n W (st T) j hj (hex T).2.2.2.1 hlt
    rw [← hi] at hmem
    obtain ⟨t1, ht1, b, hb⟩ := hfair i T
    have hne' := (ex_moveOf n k hk hkn hc D done (st T) (c T) (hex T) hsumD i b).2 _ hmem
    rw [hcT (t1 + 1) (by omega), hcT t1 ht1] at hb
    exact hne' hb.symm
  have hpass : ∀ j t s0, s0 ≤ (st t).getD j 0 → ∃ t' ≤ t, (st t').getD j 0 = s0 := by
    intro j t
    induction t with
    | zero =>
      intro s0 hs0
      refine ⟨0, le_rfl, ?_⟩
      have : (st 0).getD j 0 = 0 := by
        rw [hst0, List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split_ifs <;> simp
      omega
    | succ t ih =>
      intro s0 hs0
      by_cases h : s0 ≤ (st t).getD j 0
      · obtain ⟨t', ht', e⟩ := ih s0 h
        exact ⟨t', by omega, e⟩
      · refine ⟨t + 1, le_rfl, ?_⟩
        have := ((hrel t).1 j).2
        omega
  refine ⟨?_, T, hcT⟩
  intro x hx
  rcases ex_cover n k hk hkn hc D done hD hsel hrest (c 0) h0 x hx with h | ⟨j, hj, s0, hs0, hxe⟩
  · exact Or.inl h
  · right
    obtain ⟨t', _, ht'⟩ := hpass j T s0 (by rw [hfin j hj]; exact hs0)
    obtain ⟨i, hi⟩ := ex_walker_occupied n k hk hkn hc D done (st t') (c t') (hex t') hsumD j hj
    refine ⟨t', i, ?_⟩
    rw [← ZMod.natCast_zmod_val (c t' i), hi, ht', hxe]

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
