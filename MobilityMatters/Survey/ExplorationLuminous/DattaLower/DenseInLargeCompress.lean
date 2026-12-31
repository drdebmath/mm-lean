module

public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseSwap
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseThree
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargeFreeze

@[expose] public section

/-!
# Datta et al. (2013), Theorem 3.1, border robots only step in, five or more robots: full compression

Subtask of hub task 78 (`DenseInLarge.lean`).  Case of the written proof
`proof/datta2013-dense-in-large.md`, §1 first paragraph and §2 (odd block: one isolated k-tower; even block: two adjacent k/2-towers).  Notation of that proof: `B(b)` an inward move of an
end `b`-tower next to a singleton, `A(b)` an outward one, `G(b)` / `D(b)` a singleton next to a `b`-tower
moving towards / away from it.  Start with one block on nodes `0 … k-1`; node `k` is never visited.

Proof.  Let `q = ⌊(k-1)/2⌋` (so `k = 2q+1` or `k = 2q+2`, `q ≥ 2`).  The inward rules
`B(1), …, B(q)` (`hall`) compress the block, round by round, through the patterns
`S_b = (b, 1^(k-2b), b)` on the nodes `b-1, …, k-b` (`DenseInLargeFreeze.compress_to`), and one
more inward round of both end `q`-towers (`DenseInLargeFreeze.inward_round` at `b = q`) gives the
labelled configuration `P = sPos (q+1)`: for odd `k` one isolated `k`-tower on node `q`, for even
`k` two adjacent `(q+1)`-towers on nodes `q, q+1`.  Every configuration lies in `[0, k-1]`.

* Odd `k`, `R 0 k 0 = none`: every robot stays; freeze (`DenseThree.defeats_of_frozen`), node `k`
  unvisited.
* Odd `k`, the isolated `k`-tower moves: `q` robots step left and `q` right (the view `(0,k,0)` is
  symmetric, so the scheduler picks the direction), one robot stays; this is `S_q`, and `B(q)`
  returns to `P`.
* Even `k`, `R 0 a a = none` or `R a a 0 = none` (`a = q+1`): both towers stay; freeze.
* Even `k`, an outward move (`R 0 a a = some false` or `R a a 0 = some true`): `q` robots of each
  tower step out, giving `S_q`, and `B(q)` returns to `P`.
* Even `k`, only inward moves: one robot of each tower exchange their nodes.

In the three recurrent cases the class is `{P ∘ σ | σ a permutation}`; a requested robot is made a
mover by relabelling the tower it is in (`defeats_of_relabel_cycle`, through the relabelling lemmas
`exec_relabel`, `ringNext_relabel` copied from `ownscratch/task13/DenseInLarge.draft.lean`), and
`FairRuns.exists_fair_run` gives the fair run.  `hX`, `hY`, `hM`, `n < 2k` are not used (`B(1)`
is `hall 1`).

| source | Lean name | status |
|---|---|---|
| [Datta2013Local] Lemmas 3.5-3.8 (repaired), this case | `compress` | PROVED |
| recurrent relabelling class | `defeats_of_relabel_cycle` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargeCompress

open MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns

/-- Counts are unchanged by permuting the robot identities. -/
theorem cnt_relabel {n k : ℕ} (p : Fin k → ZMod n) (σ : Equiv.Perm (Fin k))
    (v : ZMod n) : DenseSwap.cnt (fun i => p (σ i)) v = DenseSwap.cnt p v := by
  classical
  unfold DenseSwap.cnt
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi
    simpa using hi
  · intro i hi j hj hij
    exact σ.injective hij
  · intro j hj
    exact ⟨σ.symm j, by simpa using hj, by simp⟩

/-- A destination commutes with a permutation of robot identities. -/
theorem rdest_relabel {n k : ℕ} (R : ℕ → ℕ → ℕ → Option Bool)
    (p : Fin k → ZMod n) (σ : Equiv.Perm (Fin k)) (i : Fin k) (o : Bool) :
    DenseSwap.rdest R (fun j => p (σ j)) i o = DenseSwap.rdest R p (σ i) o := by
  simp only [DenseSwap.rdest, cnt_relabel]

/-- The same round with robot names transported by a permutation. -/
def relabelRound {k : ℕ} (σ : Equiv.Perm (Fin k))
    (s : Finset (Fin k) × (Fin k → Bool)) : Finset (Fin k) × (Fin k → Bool) :=
  (s.1.map σ.symm.toEmbedding, fun i => s.2 (σ i))

/-- One round commutes with permuting robot identities. -/
theorem ringNext_relabel {n k : ℕ} (R : ℕ → ℕ → ℕ → Option Bool)
    (p : Fin k → ZMod n) (σ : Equiv.Perm (Fin k))
    (s : Finset (Fin k) × (Fin k → Bool)) :
    ringNext R (fun i => p (σ i)) (relabelRound σ s).1 (relabelRound σ s).2 =
      fun i => ringNext R p s.1 s.2 (σ i) := by
  classical
  funext i
  rw [DenseSwap.ringNext_eq, DenseSwap.ringNext_eq]
  have hm : i ∈ Finset.map (Equiv.symm σ).toEmbedding s.1 ↔ σ i ∈ s.1 := by
    simp
  simp only [relabelRound, hm, rdest_relabel]

/-- Finite schedules commute with permuting robot identities. -/
theorem exec_relabel {n k : ℕ} (R : ℕ → ℕ → ℕ → Option Bool)
    (σ : Equiv.Perm (Fin k)) (l : List (Finset (Fin k) × (Fin k → Bool))) :
    ∀ p : Fin k → ZMod n,
      exec (ringNext R) (fun i => p (σ i)) (l.map (relabelRound σ)) =
        fun i => exec (ringNext R) p l (σ i) := by
  induction l with
  | nil => intro p; rfl
  | cons s l ih =>
    intro p
    change exec (ringNext R)
      (ringNext R (fun i => p (σ i)) (relabelRound σ s).1 (relabelRound σ s).2)
      (l.map (relabelRound σ)) = _
    rw [ringNext_relabel, ih]
    rfl

/-- A round given by the robots that move and their destinations. -/
theorem round_of_moves {n k : ℕ} (R : ℕ → ℕ → ℕ → Option Bool) (p q : Fin k → ZMod n)
    (S : Finset (Fin k)) (hS : ∀ j ∈ S, ∃ o, DenseSwap.rdest R p j o = q j)
    (hout : ∀ j ∉ S, q j = p j) : ∃ o : Fin k → Bool, ringNext R p S o = q := by
  classical
  refine ⟨fun j => if h : j ∈ S then (hS j h).choose else true, ?_⟩
  funext j
  rw [DenseSwap.ringNext_eq]
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceIte, ↓reduceDIte]
    exact (hS j hj).choose_spec
  · simp only [hj, ↓reduceIte]
    exact (hout j hj).symm

/-- Exchanging two robots on the same node does not change the positions. -/
theorem comp_swap {k : ℕ} {α : Type*} (P : Fin k → α) (r r' : Fin k) (h : P r = P r') (j : Fin k) :
    P (Equiv.swap r r' j) = P j := by
  by_cases h1 : j = r
  · subst h1; rw [Equiv.swap_apply_left]; exact h.symm
  by_cases h2 : j = r'
  · subst h2; rw [Equiv.swap_apply_right]; exact h
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- **A cycle up to relabelling**: after the prefix `l₀` the robots are on `P`; the schedule
`s :: l₂` changes the positions in its first round, activates the robots of `M` and ends on a
relabelling of `P`; every robot can be relabelled into `M` without changing `P`.  The class of
relabellings of `P` is recurrent, so the scheduler defeats the rule. -/
theorem defeats_of_relabel_cycle {n k : ℕ} [Nonempty (Fin k)] (R : ℕ → ℕ → ℕ → Option Bool)
    (p₀ P : Fin k → ZMod n) (hinj : Function.Injective p₀)
    (l₀ : List (Finset (Fin k) × (Fin k → Bool))) (h₀ : exec (ringNext R) p₀ l₀ = P)
    (M : Finset (Fin k))
    (hsym : ∀ r, ∃ τ : Equiv.Perm (Fin k), (∀ j, P (τ j) = P j) ∧ τ r ∈ M)
    (s : Finset (Fin k) × (Fin k → Bool)) (l₂ : List (Finset (Fin k) × (Fin k → Bool)))
    (ρ : Equiv.Perm (Fin k))
    (hback : exec (ringNext R) P (s :: l₂) = fun j => P (ρ j))
    (hact : ∀ r ∈ M, ∃ a ∈ s :: l₂, r ∈ a.1)
    (hmove : ringNext R P s.1 s.2 ≠ P) : Defeats n k R := by
  classical
  obtain ⟨pos, act, orient, hp0, hstep, hfair, hchange⟩ :=
    exists_fair_run (ringNext (n := n) (k := k) R)
      (fun p => ∃ σ : Equiv.Perm (Fin k), p = fun j => P (σ j))
      (fun p hp i => by
        obtain ⟨σ, rfl⟩ := hp
        obtain ⟨τ, hτP, hτM⟩ := hsym (σ i)
        have hσ' : (fun j => P (σ j)) = fun j => P ((σ.trans τ) j) := by
          funext j; exact (hτP (σ j)).symm
        refine ⟨[], relabelRound (σ.trans τ) s, l₂.map (relabelRound (σ.trans τ)), ?_, ?_, ?_⟩
        · refine ⟨(σ.trans τ).trans ρ, ?_⟩
          have e := exec_relabel R (σ.trans τ) (s :: l₂) P
          rw [List.map_cons] at e
          rw [List.nil_append, hσ', e, hback]
          rfl
        · obtain ⟨a, ha, hia⟩ := hact _ hτM
          refine ⟨relabelRound (σ.trans τ) a, ?_, ?_⟩
          · rw [List.nil_append, ← List.map_cons]
            exact List.mem_map_of_mem ha
          · show i ∈ a.1.map (σ.trans τ).symm.toEmbedding
            rw [Finset.mem_map_equiv]
            simpa using hia
        · show ringNext R (fun j => P (σ j)) _ _ ≠ fun j => P (σ j)
          rw [hσ', ringNext_relabel]
          intro h
          apply hmove
          funext x
          have := congrFun h ((σ.trans τ).symm x)
          simpa using this)
      p₀ l₀ ⟨Equiv.refl _, by rw [h₀]; rfl⟩
  refine ⟨p₀, hinj, pos, act, orient, hp0, hstep, hfair, ?_⟩
  rintro ⟨-, T, hT⟩
  obtain ⟨t, ht, hne⟩ := hchange T
  exact hne (by rw [hT (t + 1) (by omega), hT t ht])

/-- **The robots of `S_b` stay on the first `k` nodes**: for `1 ≤ b ≤ k` and `j < k`, the node
`DenseInLargeFreeze.clampNode k b j` of robot `j` is `< k` (the towers sit on nodes `b - 1` and
`k - b`, the other robots on their own index).  Unlike `DenseInLargeFreeze.clampNode_lt`, which
needs `2b + 1 ≤ k`, only `b ≤ k` is assumed, so it also covers the last configuration
`P = S_(q+1)` of the compression.  Used in `cnt_sPos_filter` and in `compress` (node `k` is never
visited), and in `DenseInLargePeelTowards.finF_lt`, `DenseInLargePeelTowards.fi_round` and
`DenseInLargePeelTowards.none_case`. -/
theorem clamp_lt (k b j : ℕ) (hb : 1 ≤ b) (hbk : b ≤ k) (hj : j < k) :
    DenseInLargeFreeze.clampNode k b j < k := by
  unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega

/-- The counts of `S_b`, for any `1 ≤ b ≤ k`, as a filter of the nodes of the robots. -/
theorem cnt_sPos_filter {n k : ℕ} (hk : k < n) (b : ℕ) (hb : 1 ≤ b) (hbk : b ≤ k)
    (v : ℕ) (hv : v < n) :
    DenseSwap.cnt (DenseInLargeFreeze.sPos n k b) (v : ZMod n) =
      ((Finset.range k).filter (fun j => DenseInLargeFreeze.clampNode k b j = v)).card := by
  classical
  unfold DenseSwap.cnt
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    rw [Finset.mem_filter] at hi
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨i.isLt, DenseSwap.natCast_inj_of_lt
      (by have := clamp_lt k b i.val hb hbk i.isLt; omega) hv hi.2⟩
  · intro i _ j _ h
    exact Fin.ext h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨⟨j, hj.1⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, show ((DenseInLargeFreeze.clampNode k b j : ℕ) : ZMod n) = v by
      rw [hj.2]⟩

/-- The node of a robot in `P = S_(q+1)`. -/
theorem clampP (k q j : ℕ) (hq1 : 2 * q + 1 ≤ k) (hq2 : k ≤ 2 * q + 2) :
    DenseInLargeFreeze.clampNode k (q + 1) j = if j ≤ q then q else k - q - 1 := by
  unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega

/-- **The counts of `P = S_(q+1)`** on the ring of `n > k` nodes, when `2q + 1 ≤ k ≤ 2q + 2`:
node `q` holds all `k` robots if `k = 2q + 1` (the two towers meet there) and the `q + 1` robots
`j ≤ q` otherwise; if `k = 2q + 2`, node `q + 1` holds the other `q + 1` robots; every other node
`v < n` is empty.  Used for the views in `viewP` (hence in `compress`) and in
`DenseInLargePeelTowards.fc_clampP`. -/
theorem cntP {n k q : ℕ} (hk : k < n) (hq1 : 2 * q + 1 ≤ k) (hq2 : k ≤ 2 * q + 2)
    (v : ℕ) (hv : v < n) :
    DenseSwap.cnt (DenseInLargeFreeze.sPos n k (q + 1)) (v : ZMod n) =
      if v = q then (if k = 2 * q + 1 then k else q + 1)
      else if v = q + 1 ∧ k = 2 * q + 2 then q + 1 else 0 := by
  classical
  rw [cnt_sPos_filter hk (q + 1) (by omega) (by omega) v hv]
  have e : (Finset.range k).filter (fun j => DenseInLargeFreeze.clampNode k (q + 1) j = v) =
      (Finset.range k).filter (fun j => (if j ≤ q then q else k - q - 1) = v) := by
    apply Finset.filter_congr
    intro j _
    rw [clampP k q j hq1 hq2]
  rw [e]
  split_ifs with h1 h2 h3
  · have : (Finset.range k).filter (fun j => (if j ≤ q then q else k - q - 1) = v) =
        Finset.range k := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; split_ifs <;> omega
    rw [this, Finset.card_range]
  · have : (Finset.range k).filter (fun j => (if j ≤ q then q else k - q - 1) = v) =
        Finset.range (q + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; split_ifs <;> omega
    rw [this, Finset.card_range]
  · have : (Finset.range k).filter (fun j => (if j ≤ q then q else k - q - 1) = v) =
        Finset.Ico (q + 1) k := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; split_ifs <;> omega
    rw [this, Nat.card_Ico]; omega
  · rw [Finset.card_eq_zero]
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
    split_ifs <;> omega

/-- The view of a robot in `P = S_(q+1)`: the counts on its node and its two neighbours. -/
theorem viewP {n k q : ℕ} (hk : k < n) (hq1 : 2 * q + 1 ≤ k) (hq2 : k ≤ 2 * q + 2) (hq : 2 ≤ q)
    (j : Fin k) :
    let P := DenseInLargeFreeze.sPos n k (q + 1)
    let c := if j.val ≤ q then q else k - q - 1
    P j = (c : ZMod n) ∧ P j - 1 = ((c - 1 : ℕ) : ZMod n) ∧ P j + 1 = ((c + 1 : ℕ) : ZMod n) ∧
    DenseSwap.cnt P (P j - 1) = (if c - 1 = q then (if k = 2 * q + 1 then k else q + 1)
      else if c - 1 = q + 1 ∧ k = 2 * q + 2 then q + 1 else 0) ∧
    DenseSwap.cnt P (P j) = (if c = q then (if k = 2 * q + 1 then k else q + 1)
      else if c = q + 1 ∧ k = 2 * q + 2 then q + 1 else 0) ∧
    DenseSwap.cnt P (P j + 1) = (if c + 1 = q then (if k = 2 * q + 1 then k else q + 1)
      else if c + 1 = q + 1 ∧ k = 2 * q + 2 then q + 1 else 0) := by
  intro P c
  have hc1 : 1 ≤ c := by simp only [c]; split_ifs <;> omega
  have hc2 : c + 1 < n := by simp only [c]; split_ifs <;> omega
  have e0 : P j = (c : ZMod n) := by
    show ((DenseInLargeFreeze.clampNode k (q + 1) j.val : ℕ) : ZMod n) = _
    rw [clampP k q j.val hq1 hq2]
  have e1 : P j - 1 = ((c - 1 : ℕ) : ZMod n) := by
    rw [e0, Nat.cast_sub hc1, Nat.cast_one]
  have e2 : P j + 1 = ((c + 1 : ℕ) : ZMod n) := by
    rw [e0]; push_cast; rfl
  refine ⟨e0, e1, e2, ?_, ?_, ?_⟩
  · rw [e1, cntP hk hq1 hq2 _ (by omega)]
  · rw [e0, cntP hk hq1 hq2 _ (by omega)]
  · rw [e2, cntP hk hq1 hq2 _ (by omega)]

/-- **Full compression: every inward tower move B(b), 1 ≤ b ≤ (k-1)/2, is available**: the scheduler defeats the rule. -/
theorem compress (n k : ℕ) (hk : k < n) (hd : n < 2 * k) (h5 : 5 ≤ k)
    (R : ℕ → ℕ → ℕ → Option Bool) (hX : R 1 1 0 = some false) (hY : R 0 1 1 = some true)
    (hM : R 1 1 1 = none)
    (hall : ∀ b : ℕ, 1 ≤ b → 2 * b + 1 ≤ k → (R 0 b 1 = some true ∨ R 1 b 0 = some false)) :
    Defeats n k R := by
  classical
  -- `n < 2k`, `hX`, `hY`, `hM` are not needed (`B(1)` is `hall 1`)
  have _unused := And.intro hd (And.intro hX (And.intro hY hM))
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨q, hq1, hq2⟩ : ∃ q, 2 * q + 1 ≤ k ∧ k ≤ 2 * q + 2 := ⟨(k - 1) / 2, by omega, by omega⟩
  have hq : 2 ≤ q := by omega
  -- compression `S_1 → S_q → S_(q+1) = P`
  obtain ⟨l, hl, hpre⟩ := DenseInLargeFreeze.compress_to (n := n) (k := k) hk R q (by omega) hq1
    (fun b hb1 hb2 => hall b hb1 (by omega))
  obtain ⟨s₀, hs₀⟩ := DenseInLargeFreeze.inward_round (n := n) (k := k) hk R q (by omega) hq1
    (hall q (by omega) hq1)
  have h₀ : exec (ringNext R) (DenseInLargeFreeze.sPos n k 1) (l ++ [s₀]) =
      DenseInLargeFreeze.sPos n k (q + 1) := by
    rw [exec_append, hl]; exact hs₀
  have hinj : Function.Injective (DenseInLargeFreeze.sPos n k 1) := by
    intro i j h
    rw [DenseInLargeFreeze.sPos_one] at h
    exact Fin.ext (DenseSwap.natCast_inj_of_lt (by omega) (by omega) h)
  -- node `k` is never visited during the compression
  have hvis : ∀ m i, exec (ringNext R) (DenseInLargeFreeze.sPos n k 1) ((l ++ [s₀]).take m) i ≠
      (k : ZMod n) := by
    intro m i
    by_cases hm : m ≤ l.length
    · rw [List.take_append_of_le_length hm]
      obtain ⟨b, hb1, hb2, hb⟩ := hpre m
      rw [hb]
      intro h
      have hc := clamp_lt k b i.val hb1 (by omega) i.isLt
      have := DenseSwap.natCast_inj_of_lt (n := n) (by omega) hk h
      omega
    · rw [List.take_of_length_le (by simp; omega), h₀]
      intro h
      have hc := clamp_lt k (q + 1) i.val (by omega) (by omega) i.isLt
      have := DenseSwap.natCast_inj_of_lt (n := n) (by omega) hk h
      omega
  -- the views at `P`
  have hV := fun j => viewP (n := n) hk hq1 hq2 hq j
  -- relabelling inside a tower of `P`
  let z : Fin k := ⟨0, by omega⟩
  let e : Fin k := ⟨k - 1, by omega⟩
  have hPz : ∀ r : Fin k, r.val ≤ q →
      DenseInLargeFreeze.sPos n k (q + 1) r = DenseInLargeFreeze.sPos n k (q + 1) z := by
    intro r hr
    rw [(hV r).1, (hV z).1]
    simp only [z, hr, ite_true, Nat.zero_le]
  have hPe : ∀ r : Fin k, ¬ r.val ≤ q →
      DenseInLargeFreeze.sPos n k (q + 1) r = DenseInLargeFreeze.sPos n k (q + 1) e := by
    intro r hr
    rw [(hV r).1, (hV e).1]
    have : ¬ k - 1 ≤ q := by omega
    simp only [e, hr, this, ite_false]
  have hsym : ∀ M : Finset (Fin k), z ∈ M → e ∈ M → ∀ r, ∃ τ : Equiv.Perm (Fin k),
      (∀ j, DenseInLargeFreeze.sPos n k (q + 1) (τ j) = DenseInLargeFreeze.sPos n k (q + 1) j) ∧
        τ r ∈ M := by
    intro M hz he r
    by_cases hr : r.val ≤ q
    · exact ⟨Equiv.swap r z, comp_swap _ r z (hPz r hr), by rw [Equiv.swap_apply_left]; exact hz⟩
    · exact ⟨Equiv.swap r e, comp_swap _ r e (hPe r hr), by rw [Equiv.swap_apply_left]; exact he⟩
  -- the outward round `P → S_q` gives a cycle `P → S_q → P`
  have hcycle : ∀ M : Finset (Fin k), z ∈ M → e ∈ M →
      (∀ j : Fin k, j ∈ M ↔ DenseInLargeFreeze.clampNode k q j.val ≠
        DenseInLargeFreeze.clampNode k (q + 1) j.val) →
      (∀ j ∈ M, ∃ o, DenseSwap.rdest R (DenseInLargeFreeze.sPos n k (q + 1)) j o =
        DenseInLargeFreeze.sPos n k q j) → Defeats n k R := by
    intro M hz he hMdef hmv
    obtain ⟨o, ho⟩ := round_of_moves R (DenseInLargeFreeze.sPos n k (q + 1))
      (DenseInLargeFreeze.sPos n k q) M hmv (by
        intro j hj
        have := (not_iff_not.mpr (hMdef j)).mp hj
        push Not at this
        show ((DenseInLargeFreeze.clampNode k q j.val : ℕ) : ZMod n) =
          ((DenseInLargeFreeze.clampNode k (q + 1) j.val : ℕ) : ZMod n)
        rw [this])
    refine defeats_of_relabel_cycle R (DenseInLargeFreeze.sPos n k 1)
      (DenseInLargeFreeze.sPos n k (q + 1)) hinj (l ++ [s₀]) h₀ M (hsym M hz he) (M, o) [s₀]
      (Equiv.refl _) ?_ ?_ ?_
    · show ringNext R (ringNext R (DenseInLargeFreeze.sPos n k (q + 1)) M o) s₀.1 s₀.2 = _
      rw [ho, hs₀]; rfl
    · intro r hr
      exact ⟨(M, o), List.mem_cons_self .., hr⟩
    · show ringNext R _ M o ≠ _
      rw [ho]
      intro h
      have h' := congrFun h z
      have hz0 : DenseInLargeFreeze.clampNode k q 0 = q - 1 := by
        unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega
      have hz1 : DenseInLargeFreeze.clampNode k (q + 1) 0 = q := by
        unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega
      change ((DenseInLargeFreeze.clampNode k q 0 : ℕ) : ZMod n) =
        ((DenseInLargeFreeze.clampNode k (q + 1) 0 : ℕ) : ZMod n) at h'
      rw [hz0, hz1] at h'
      have := DenseSwap.natCast_inj_of_lt (by omega) (by omega) h'
      omega
  -- target nodes of the outward round
  have htgt : ∀ j : Fin k,
      (j.val < q → DenseInLargeFreeze.sPos n k q j = DenseInLargeFreeze.sPos n k (q + 1) j - 1) ∧
      (k - q ≤ j.val → DenseInLargeFreeze.sPos n k q j = DenseInLargeFreeze.sPos n k (q + 1) j + 1) := by
    intro j
    obtain ⟨e0, e1, e2, -⟩ := hV j
    refine ⟨fun hj => ?_, fun hj => ?_⟩
    · rw [e1]
      show ((DenseInLargeFreeze.clampNode k q j.val : ℕ) : ZMod n) = _
      congr 1
      unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega
    · rw [e2]
      show ((DenseInLargeFreeze.clampNode k q j.val : ℕ) : ZMod n) = _
      congr 1
      unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega
  rcases Nat.lt_or_ge k (2 * q + 2) with hodd | heven
  · -- odd `k = 2q+1`: one isolated `k`-tower on node `q`
    have hk' : k = 2 * q + 1 := by omega
    have hv : ∀ j : Fin k,
        DenseSwap.cnt (DenseInLargeFreeze.sPos n k (q + 1))
          (DenseInLargeFreeze.sPos n k (q + 1) j - 1) = 0 ∧
        DenseSwap.cnt (DenseInLargeFreeze.sPos n k (q + 1))
          (DenseInLargeFreeze.sPos n k (q + 1) j) = k ∧
        DenseSwap.cnt (DenseInLargeFreeze.sPos n k (q + 1))
          (DenseInLargeFreeze.sPos n k (q + 1) j + 1) = 0 := by
      intro j
      obtain ⟨-, -, -, c1, c2, c3⟩ := hV j
      refine ⟨?_, ?_, ?_⟩
      · rw [c1]; split_ifs <;> omega
      · rw [c2]; split_ifs <;> omega
      · rw [c3]; split_ifs <;> omega
    rcases DenseThree.opt_cases (R 0 k 0) with h0 | h0 | h0
    · -- the tower stays: freeze
      refine DenseThree.defeats_of_frozen R (DenseInLargeFreeze.sPos n k 1) hinj (l ++ [s₀])
        (fun _ => true) ?_ (k : ZMod n) hvis
      rw [h₀]
      funext j
      rw [DenseSwap.ringNext_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [DenseSwap.rdest_true]
      obtain ⟨c1, c2, c3⟩ := hv j
      rw [c1, c2, c3, h0]
    all_goals
      refine hcycle (Finset.univ.filter (fun j : Fin k => j.val ≠ q)) (by simp [z]; omega)
        (by simp [e]; omega) ?_ ?_
      · intro j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨c1, c2, c3⟩ := hv j
        have hmo := DenseThree.move_opts R (DenseInLargeFreeze.sPos n k (q + 1)) j 0 k 0 c1 c2 c3
        rcases Nat.lt_or_ge j.val q with hjq | hjq
        · rw [(htgt j).1 hjq]
          exact hmo.2.2 (by simp [h0])
        · rw [(htgt j).2 (by omega)]
          exact hmo.2.1 (by simp [h0])
  · -- even `k = 2q+2`: two adjacent `(q+1)`-towers on nodes `q`, `q+1`
    have hk' : k = 2 * q + 2 := by omega
    have hvL : ∀ j : Fin k, j.val ≤ q →
        DenseSwap.cnt (DenseInLargeFreeze.sPos n k (q + 1))
          (DenseInLargeFreeze.sPos n k (q + 1) j - 1) = 0 ∧
        DenseSwap.cnt (DenseInLargeFreeze.sPos n k (q + 1))
          (DenseInLargeFreeze.sPos n k (q + 1) j) = q + 1 ∧
        DenseSwap.cnt (DenseInLargeFreeze.sPos n k (q + 1))
          (DenseInLargeFreeze.sPos n k (q + 1) j + 1) = q + 1 := by
      intro j hj
      obtain ⟨-, -, -, c1, c2, c3⟩ := hV j
      simp only [hj, ite_true, true_and] at c1 c2 c3
      refine ⟨?_, ?_, ?_⟩
      · rw [c1]; split_ifs <;> omega
      · rw [c2]; split_ifs <;> omega
      · rw [c3]; split_ifs <;> omega
    have hvR : ∀ j : Fin k, ¬ j.val ≤ q →
        DenseSwap.cnt (DenseInLargeFreeze.sPos n k (q + 1))
          (DenseInLargeFreeze.sPos n k (q + 1) j - 1) = q + 1 ∧
        DenseSwap.cnt (DenseInLargeFreeze.sPos n k (q + 1))
          (DenseInLargeFreeze.sPos n k (q + 1) j) = q + 1 ∧
        DenseSwap.cnt (DenseInLargeFreeze.sPos n k (q + 1))
          (DenseInLargeFreeze.sPos n k (q + 1) j + 1) = 0 := by
      intro j hj
      obtain ⟨-, -, -, c1, c2, c3⟩ := hV j
      simp only [hj, ite_false] at c1 c2 c3
      refine ⟨?_, ?_, ?_⟩
      · rw [c1]; split_ifs <;> omega
      · rw [c2]; split_ifs <;> omega
      · rw [c3]; split_ifs <;> omega
    by_cases hstay : R 0 (q + 1) (q + 1) = none ∨ R (q + 1) (q + 1) 0 = none
    · -- both towers stay: freeze
      have hfr : ∀ o : Fin k → Bool,
          (∀ j : Fin k, DenseSwap.rdest R (DenseInLargeFreeze.sPos n k (q + 1)) j (o j) =
            DenseInLargeFreeze.sPos n k (q + 1) j) → Defeats n k R := by
        intro o ho
        refine DenseThree.defeats_of_frozen R (DenseInLargeFreeze.sPos n k 1) hinj (l ++ [s₀])
          o ?_ (k : ZMod n) hvis
        rw [h₀]
        funext j
        rw [DenseSwap.ringNext_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
        exact ho j
      rcases hstay with h0 | h0
      · refine hfr (fun j => decide (j.val ≤ q)) ?_
        intro j
        by_cases hj : j.val ≤ q
        · obtain ⟨c1, c2, c3⟩ := hvL j hj
          simp only [hj, decide_true]
          rw [DenseSwap.rdest_true, c1, c2, c3, h0]
        · obtain ⟨c1, c2, c3⟩ := hvR j hj
          simp only [hj, decide_false]
          rw [DenseSwap.rdest_false, c1, c2, c3, h0]
      · refine hfr (fun j => decide (¬ j.val ≤ q)) ?_
        intro j
        by_cases hj : j.val ≤ q
        · obtain ⟨c1, c2, c3⟩ := hvL j hj
          simp only [hj, not_true_eq_false, decide_false]
          rw [DenseSwap.rdest_false, c1, c2, c3, h0]
        · obtain ⟨c1, c2, c3⟩ := hvR j hj
          simp only [hj, not_false_eq_true, decide_true]
          rw [DenseSwap.rdest_true, c1, c2, c3, h0]
    push Not at hstay
    obtain ⟨hs1, hs2⟩ := hstay
    by_cases hout : R 0 (q + 1) (q + 1) = some false ∨ R (q + 1) (q + 1) 0 = some true
    · -- an outward move: `q` robots of each tower step out, `S_q`, and `B(q)` returns
      refine hcycle (Finset.univ.filter (fun j : Fin k => j.val ≠ q ∧ j.val ≠ q + 1))
        (by simp [z]; omega) (by simp [e]; omega) ?_ ?_
      · intro j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rcases Nat.lt_or_ge j.val q with hjq | hjq
        · obtain ⟨c1, c2, c3⟩ := hvL j (by omega)
          rw [(htgt j).1 hjq]
          exact (DenseThree.move_opts R _ j 0 (q + 1) (q + 1) c1 c2 c3).2.2 hout
        · obtain ⟨c1, c2, c3⟩ := hvR j (by omega)
          rw [(htgt j).2 (by omega)]
          exact (DenseThree.move_opts R _ j (q + 1) (q + 1) 0 c1 c2 c3).2.1 hout.symm
    · -- only inward moves: one robot of each tower exchange their nodes
      push Not at hout
      obtain ⟨ho1, ho2⟩ := hout
      have hin1 : R 0 (q + 1) (q + 1) = some true := by
        rcases DenseThree.opt_cases (R 0 (q + 1) (q + 1)) with h | h | h
        · exact absurd h hs1
        · exact absurd h ho1
        · exact h
      have hin2 : R (q + 1) (q + 1) 0 = some false := by
        rcases DenseThree.opt_cases (R (q + 1) (q + 1) 0) with h | h | h
        · exact absurd h hs2
        · exact h
        · exact absurd h ho2
      have hze : z ≠ e := by
        intro h; have := congrArg Fin.val h; simp [z, e] at this; omega
      have hPze : DenseInLargeFreeze.sPos n k (q + 1) e =
          DenseInLargeFreeze.sPos n k (q + 1) z + 1 := by
        rw [(hV z).2.2.1, (hV e).1]
        have : ¬ k - 1 ≤ q := by omega
        simp only [z, e, this, ite_false, Nat.zero_le, ite_true]
        congr 1; omega
      have hPez : DenseInLargeFreeze.sPos n k (q + 1) z =
          DenseInLargeFreeze.sPos n k (q + 1) e - 1 := by
        rw [hPze]; ring
      obtain ⟨o, ho⟩ := round_of_moves R (DenseInLargeFreeze.sPos n k (q + 1))
        (fun j => DenseInLargeFreeze.sPos n k (q + 1) (Equiv.swap z e j)) {z, e}
        (by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · rw [Equiv.swap_apply_left, hPze]
            obtain ⟨c1, c2, c3⟩ := hvL z (by simp [z])
            exact (DenseThree.move_opts R _ z 0 (q + 1) (q + 1) c1 c2 c3).2.1 (Or.inl hin1)
          · rw [Finset.mem_singleton] at hj
            subst hj
            rw [Equiv.swap_apply_right, hPez]
            obtain ⟨c1, c2, c3⟩ := hvR e (by simp [e]; omega)
            exact (DenseThree.move_opts R _ e (q + 1) (q + 1) 0 c1 c2 c3).2.2 (Or.inl hin2))
        (by
          intro j hj
          have h1 : j ≠ z := fun h => hj (by rw [h]; simp)
          have h2 : j ≠ e := fun h => hj (by rw [h]; simp)
          simp only [Equiv.swap_apply_of_ne_of_ne h1 h2])
      refine defeats_of_relabel_cycle R (DenseInLargeFreeze.sPos n k 1)
        (DenseInLargeFreeze.sPos n k (q + 1)) hinj (l ++ [s₀]) h₀ {z, e}
        (hsym {z, e} (by simp) (by simp)) ({z, e}, o) [] (Equiv.swap z e) ?_ ?_ ?_
      · show ringNext R _ {z, e} o = _
        exact ho
      · intro r hr
        exact ⟨({z, e}, o), List.mem_cons_self .., hr⟩
      · show ringNext R _ {z, e} o ≠ _
        rw [ho]
        intro h
        have h' := congrFun h z
        simp only [Equiv.swap_apply_left] at h'
        rw [hPze] at h'
        have h1 : (1 : ZMod n) = 0 := by linear_combination h'
        have : Fact (1 < n) := ⟨by omega⟩
        exact one_ne_zero h1

end MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargeCompress
