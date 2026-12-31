module

public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseSwap
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseThree
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargeFreeze
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargeCompress
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargeOutward

@[expose] public section

/-!
# Datta et al. (2013), Theorem 3.1, border robots only step in, five or more robots: first missing inward move at x, no outward move, k = 2x+1

Subtask of hub task 78 (`DenseInLarge.lean`).  Case of the written proof
`proof/datta2013-dense-in-large.md`, §4 with no peeled towers.  Notation of that proof: `B(b)` an inward move of an
end `b`-tower next to a singleton, `A(b)` an outward one, `G(b)` / `D(b)` a singleton next to a `b`-tower
moving towards / away from it.  Start with one block on nodes `0 … k-1`; node `k` is never visited.

Proof.  The inward rules `B(1), …, B(x-1)` (`hlow`) compress the block to
`S_x = (x, 1, x)` on the nodes `x-1, x, x+1` (`DenseInLargeFreeze.compress_to`; `k = 2x+1`).  Neither
`B(x)` nor `A(x)` exists, so `R 0 x 1 = R 1 x 0 = none`: an end tower stays whatever the
orientation.  The singleton (robot `x`) sees the symmetric view `(x,1,x)`.

* (a) `R x 1 x = none`: every robot stays at `S_x`; freeze (`DenseThree.defeats_of_frozen`), node `k`
  unvisited.
* Otherwise (`merge_round`), activating every robot, the singleton joins the left tower: `mPos 0`,
  with `x+1` robots on node `x-1` and `x` robots on node `x+1`; their views are `(0,x+1,0)` and
  `(0,x,0)` (`view_mPos`).
  * (b) `R 0 (x+1) 0` moves: robot `x` steps back to node `x` (`return_round`), which is `S_x` with
    the same labels; every robot was activated in the merge round.  Recurrent cycle.
  * (c) `R 0 (x+1) 0 = R 0 x 0 = none`: every robot stays at `mPos 0`; freeze, node `k` unvisited.
  * (d) `R 0 (x+1) 0 = none`, `R 0 x 0` moves: the right tower steps to node `x+2 = k-x+1 ≤ k-1`
    and back (`bounce_round`), every robot activated in both rounds (the left tower stays).
    Recurrent cycle.

The recurrent cycles go through `DenseInLargeCompress.defeats_of_relabel_cycle` (identity
relabelling, every robot activated), which uses `FairRuns.exists_fair_run`.  Every configuration
lies in `[0, k-1]`.  `hX`, `hY`, `hM` and `n < 2k` are not used (`B(1)` is the case `b = 1` of
`hlow`).

| source | Lean name | status |
|---|---|---|
| [Datta2013Local] Lemmas 3.5-3.8 (repaired), this case | `oneSingleton` | PROVED |
| merged and bounced configurations | `mNode`, `mPos` | DEFINED |
| counts and views | `cnt_nat`, `cnt_mPos`, `view_mPos`, `view_single` | PROVED (helper) |
| rounds of the cases | `merge_round`, `return_round`, `bounce_round` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargeOneSingleton

open MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns

/-- The counts of a configuration given by node numbers below `n`. -/
theorem cnt_nat {n k : ℕ} (f : ℕ → ℕ) (hf : ∀ j, j < k → f j < n) (v : ℕ) (hv : v < n) :
    DenseSwap.cnt (fun j : Fin k => ((f j.val : ℕ) : ZMod n)) (v : ZMod n) =
      ((Finset.range k).filter (fun j => f j = v)).card := by
  classical
  unfold DenseSwap.cnt
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    rw [Finset.mem_filter] at hi
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨i.isLt, DenseSwap.natCast_inj_of_lt (hf i.val i.isLt) hv hi.2⟩
  · intro i _ j _ h
    exact Fin.ext h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨⟨j, hj.1⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, show ((f j : ℕ) : ZMod n) = v by rw [hj.2]⟩

/-- The node of robot `j` once the singleton has joined the left tower: robots `0 … x` on node
`x-1`, the others on node `x+1+d` (`d = 1`: the right tower has stepped out once). -/
def mNode (x d j : ℕ) : ℕ := if j ≤ x then x - 1 else x + 1 + d

/-- The labelled configuration of `mNode`. -/
def mPos (n k x d : ℕ) (j : Fin k) : ZMod n := ((mNode x d j.val : ℕ) : ZMod n)

theorem cnt_mPos {n k : ℕ} (hk : k < n) (x d : ℕ) (hx2 : 2 ≤ x) (hk1 : k = 2 * x + 1)
    (hd : d ≤ 1) (v : ℕ) (hv : v < n) :
    DenseSwap.cnt (mPos n k x d) (v : ZMod n) =
      if v = x - 1 then x + 1 else if v = x + 1 + d then x else 0 := by
  classical
  have e := cnt_nat (n := n) (k := k) (mNode x d)
    (fun j _ => by unfold mNode; split_ifs <;> omega) v hv
  change DenseSwap.cnt (fun j : Fin k => ((mNode x d j.val : ℕ) : ZMod n)) (v : ZMod n) = _
  rw [e]
  split_ifs with h1 h2
  · have : (Finset.range k).filter (fun j => mNode x d j = v) = Finset.range (x + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; unfold mNode; split_ifs <;> omega
    rw [this, Finset.card_range]
  · have : (Finset.range k).filter (fun j => mNode x d j = v) = Finset.Ico (x + 1) k := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      unfold mNode; split_ifs <;> omega
    rw [this, Nat.card_Ico]; omega
  · rw [Finset.card_eq_zero]
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
    unfold mNode; split_ifs <;> omega

/-- The views in `mPos`: `(0, x+1, 0)` in the left tower, `(0, x, 0)` in the right tower. -/
theorem view_mPos {n k : ℕ} (hk : k < n) (x d : ℕ) (hx2 : 2 ≤ x) (hk1 : k = 2 * x + 1)
    (hd : d ≤ 1) (j : Fin k) :
    DenseSwap.cnt (mPos n k x d) (mPos n k x d j - 1) = 0 ∧
    DenseSwap.cnt (mPos n k x d) (mPos n k x d j) = (if j.val ≤ x then x + 1 else x) ∧
    DenseSwap.cnt (mPos n k x d) (mPos n k x d j + 1) = 0 := by
  have hc1 : 1 ≤ mNode x d j.val := by unfold mNode; split_ifs <;> omega
  have hc2 : mNode x d j.val + 1 < n := by unfold mNode; split_ifs <;> omega
  have e0 : mPos n k x d j = ((mNode x d j.val : ℕ) : ZMod n) := rfl
  have e1 : mPos n k x d j - 1 = ((mNode x d j.val - 1 : ℕ) : ZMod n) := by
    rw [e0, Nat.cast_sub hc1, Nat.cast_one]
  have e2 : mPos n k x d j + 1 = ((mNode x d j.val + 1 : ℕ) : ZMod n) := by
    rw [e0, Nat.cast_add, Nat.cast_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, cnt_mPos hk x d hx2 hk1 hd _ (by omega)]
    unfold mNode; split_ifs <;> omega
  · rw [e0, cnt_mPos hk x d hx2 hk1 hd _ (by omega)]
    unfold mNode; split_ifs <;> omega
  · rw [e2, cnt_mPos hk x d hx2 hk1 hd _ (by omega)]
    unfold mNode; split_ifs <;> omega

/-- The view of the singleton of `S_x = (x, 1, x)`: `(x, 1, x)`. -/
theorem view_single {n k : ℕ} (hk : k < n) (x : ℕ) (hx2 : 2 ≤ x) (hk1 : k = 2 * x + 1)
    (j : Fin k) (hj : j.val = x) :
    DenseSwap.cnt (DenseInLargeFreeze.sPos n k x) (DenseInLargeFreeze.sPos n k x j - 1) = x ∧
    DenseSwap.cnt (DenseInLargeFreeze.sPos n k x) (DenseInLargeFreeze.sPos n k x j) = 1 ∧
    DenseSwap.cnt (DenseInLargeFreeze.sPos n k x) (DenseInLargeFreeze.sPos n k x j + 1) = x := by
  obtain ⟨h1, h2, h3⟩ := DenseInLargeFreeze.view_sPos hk x (by omega) (by omega) j
  have hcl : DenseInLargeFreeze.clampNode k x j.val = x := by
    unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega
  rw [hcl] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; unfold DenseInLargeFreeze.cntS; split_ifs <;> omega
  · rw [h2]; unfold DenseInLargeFreeze.cntS; split_ifs <;> omega
  · rw [h3]; unfold DenseInLargeFreeze.cntS; split_ifs <;> omega

/-- **The singleton joins the left tower**: from `S_x` to `mPos 0`, every robot activated. -/
theorem merge_round {n k : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool) (x : ℕ)
    (hx2 : 2 ≤ x) (hk1 : k = 2 * x + 1) (hL : R 0 x 1 = none) (hR : R 1 x 0 = none)
    (hmv : R x 1 x = some false ∨ R x 1 x = some true) :
    ∃ o : Fin k → Bool, ringNext R (DenseInLargeFreeze.sPos n k x) Finset.univ o =
      mPos n k x 0 := by
  classical
  refine DenseInLargeCompress.round_of_moves R _ _ _ ?_
    (fun j hj => absurd (Finset.mem_univ j) hj)
  intro j _
  have hxk : 2 * x + 1 ≤ k := by omega
  by_cases h1 : j.val < x
  · obtain ⟨c1, c2, c3⟩ := DenseInLargeOutward.view_left hk x (by omega) hxk j h1
    have e : mPos n k x 0 j = DenseInLargeFreeze.sPos n k x j := by
      show ((mNode x 0 j.val : ℕ) : ZMod n) =
        ((DenseInLargeFreeze.clampNode k x j.val : ℕ) : ZMod n)
      congr 1
      unfold mNode DenseInLargeFreeze.clampNode; split_ifs <;> omega
    rw [e]
    exact (DenseThree.move_opts R _ j 0 x 1 c1 c2 c3).1 (Or.inl hL)
  by_cases h2 : j.val = x
  · obtain ⟨c1, c2, c3⟩ := view_single hk x hx2 hk1 j h2
    have a1 : mNode x 0 j.val = x - 1 := by unfold mNode; split_ifs <;> omega
    have a2 : DenseInLargeFreeze.clampNode k x j.val = x - 1 + 1 := by
      unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega
    have e : mPos n k x 0 j = DenseInLargeFreeze.sPos n k x j - 1 := by
      show ((mNode x 0 j.val : ℕ) : ZMod n) =
        ((DenseInLargeFreeze.clampNode k x j.val : ℕ) : ZMod n) - 1
      rw [a1, a2, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [e]
    exact (DenseThree.move_opts R _ j x 1 x c1 c2 c3).2.2 hmv
  · obtain ⟨c1, c2, c3⟩ := DenseInLargeOutward.view_right hk x (by omega) hxk j (by omega)
    have e : mPos n k x 0 j = DenseInLargeFreeze.sPos n k x j := by
      show ((mNode x 0 j.val : ℕ) : ZMod n) =
        ((DenseInLargeFreeze.clampNode k x j.val : ℕ) : ZMod n)
      congr 1
      unfold mNode DenseInLargeFreeze.clampNode; split_ifs <;> omega
    rw [e]
    exact (DenseThree.move_opts R _ j 1 x 0 c1 c2 c3).1 (Or.inl hR)

/-- **The singleton returns** from the symmetric view `(0, x+1, 0)`: from `mPos 0` back to
`S_x`, only robot `x` activated. -/
theorem return_round {n k : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool) (x : ℕ)
    (hx2 : 2 ≤ x) (hk1 : k = 2 * x + 1)
    (hmvT : R 0 (x + 1) 0 = some true ∨ R 0 (x + 1) 0 = some false)
    (xr : Fin k) (hxr : xr.val = x) :
    ∃ o : Fin k → Bool, ringNext R (mPos n k x 0) {xr} o = DenseInLargeFreeze.sPos n k x := by
  classical
  refine DenseInLargeCompress.round_of_moves R _ _ _ ?_ ?_
  · intro j hj
    rw [Finset.mem_singleton] at hj
    have hjx : j.val = x := by rw [hj]; exact hxr
    obtain ⟨c1, c2, c3⟩ := view_mPos hk x 0 hx2 hk1 (by omega) j
    have hjle : j.val ≤ x := by omega
    simp only [hjle, ↓reduceIte] at c2
    have a1 : mNode x 0 j.val = x - 1 := by unfold mNode; split_ifs; omega
    have a2 : DenseInLargeFreeze.clampNode k x j.val = x - 1 + 1 := by
      unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega
    have e : DenseInLargeFreeze.sPos n k x j = mPos n k x 0 j + 1 := by
      show ((DenseInLargeFreeze.clampNode k x j.val : ℕ) : ZMod n) =
        ((mNode x 0 j.val : ℕ) : ZMod n) + 1
      rw [a1, a2, Nat.cast_add, Nat.cast_one]
    rw [e]
    exact (DenseThree.move_opts R _ j 0 (x + 1) 0 c1 c2 c3).2.1 hmvT
  · intro j hj
    rw [Finset.mem_singleton] at hj
    have hjx : j.val ≠ x := fun h => hj (Fin.ext (by omega))
    show ((DenseInLargeFreeze.clampNode k x j.val : ℕ) : ZMod n) =
      ((mNode x 0 j.val : ℕ) : ZMod n)
    congr 1
    unfold DenseInLargeFreeze.clampNode mNode; split_ifs <;> omega

/-- **The right tower steps out or back** from the symmetric view `(0, x, 0)`, the left tower
`(0, x+1, 0)` stays; every robot activated. -/
theorem bounce_round {n k : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool) (x d d' : ℕ)
    (hx2 : 2 ≤ x) (hk1 : k = 2 * x + 1) (hd : d ≤ 1)
    (hT : R 0 (x + 1) 0 = none) (hU : R 0 x 0 = some true ∨ R 0 x 0 = some false)
    (hdd : d' = d + 1 ∨ d = d' + 1) :
    ∃ o : Fin k → Bool, ringNext R (mPos n k x d) Finset.univ o = mPos n k x d' := by
  classical
  refine DenseInLargeCompress.round_of_moves R _ _ _ ?_
    (fun j hj => absurd (Finset.mem_univ j) hj)
  intro j _
  obtain ⟨c1, c2, c3⟩ := view_mPos hk x d hx2 hk1 hd j
  by_cases hj : j.val ≤ x
  · simp only [hj, ↓reduceIte] at c2
    have e : mPos n k x d' j = mPos n k x d j := by
      show ((mNode x d' j.val : ℕ) : ZMod n) = ((mNode x d j.val : ℕ) : ZMod n)
      congr 1
      unfold mNode; split_ifs; omega
    rw [e]
    exact (DenseThree.move_opts R _ j 0 (x + 1) 0 c1 c2 c3).1 (Or.inl hT)
  · simp only [hj, ↓reduceIte] at c2
    rcases hdd with hdd | hdd
    · have a : mNode x d' j.val = mNode x d j.val + 1 := by unfold mNode; split_ifs; omega
      have e : mPos n k x d' j = mPos n k x d j + 1 := by
        show ((mNode x d' j.val : ℕ) : ZMod n) = ((mNode x d j.val : ℕ) : ZMod n) + 1
        rw [a, Nat.cast_add, Nat.cast_one]
      rw [e]
      exact (DenseThree.move_opts R _ j 0 x 0 c1 c2 c3).2.1 hU
    · have a : mNode x d j.val = mNode x d' j.val + 1 := by unfold mNode; split_ifs; omega
      have e : mPos n k x d' j = mPos n k x d j - 1 := by
        show ((mNode x d' j.val : ℕ) : ZMod n) = ((mNode x d j.val : ℕ) : ZMod n) - 1
        rw [a, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [e]
      exact (DenseThree.move_opts R _ j 0 x 0 c1 c2 c3).2.2 hU.symm

/-- **First missing inward move at x, no outward move, k = 2x+1: one singleton between two x-towers**: the scheduler defeats the rule. -/
theorem oneSingleton (n k : ℕ) (hk : k < n) (hd : n < 2 * k) (h5 : 5 ≤ k)
    (R : ℕ → ℕ → ℕ → Option Bool) (hX : R 1 1 0 = some false) (hY : R 0 1 1 = some true)
    (hM : R 1 1 1 = none)
    (x : ℕ) (hx2 : 2 ≤ x) (hxk : 2 * x + 1 ≤ k)
    (hlow : ∀ b : ℕ, 1 ≤ b → b < x → (R 0 b 1 = some true ∨ R 1 b 0 = some false))
    (hBx : ¬ (R 0 x 1 = some true ∨ R 1 x 0 = some false))
    (hAx : ¬ (R 0 x 1 = some false ∨ R 1 x 0 = some true)) (hk1 : k = 2 * x + 1) :
    Defeats n k R := by
  classical
  -- `n < 2k`, `hX`, `hY`, `hM` are not needed (`B(1)` is `hlow 1`)
  have _unused := And.intro hd (And.intro hX (And.intro hY (And.intro hM h5)))
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hL : R 0 x 1 = none :=
    DenseInLargeFreeze.opt_none _ (fun h => hBx (Or.inl h)) (fun h => hAx (Or.inl h))
  have hR : R 1 x 0 = none :=
    DenseInLargeFreeze.opt_none _ (fun h => hAx (Or.inr h)) (fun h => hBx (Or.inr h))
  -- compression `S_1 → S_x`
  obtain ⟨l, hl, hpre⟩ :=
    DenseInLargeFreeze.compress_to (n := n) (k := k) hk R x (by omega) hxk hlow
  have hinj : Function.Injective (DenseInLargeFreeze.sPos n k 1) := by
    intro i j h
    rw [DenseInLargeFreeze.sPos_one] at h
    exact Fin.ext (DenseSwap.natCast_inj_of_lt (by omega) (by omega) h)
  -- node `k` is never visited during the compression
  have hvpre : ∀ m i, exec (ringNext R) (DenseInLargeFreeze.sPos n k 1) (l.take m) i ≠
      (k : ZMod n) := by
    intro m i
    obtain ⟨b, hb1, hb2, hb⟩ := hpre m
    rw [hb]
    intro h
    have hc := DenseInLargeFreeze.clampNode_lt k b i.val hb1 (by omega) i.isLt
    have := DenseSwap.natCast_inj_of_lt (n := n) (by omega) hk h
    omega
  by_cases hS : R x 1 x = none
  · -- (a) the singleton stays: freeze at `S_x`
    refine DenseThree.defeats_of_frozen R (DenseInLargeFreeze.sPos n k 1) hinj l (fun _ => true)
      ?_ (k : ZMod n) hvpre
    rw [hl]
    funext j
    rw [DenseSwap.ringNext_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [DenseSwap.rdest_true]
    by_cases h1 : j.val < x
    · obtain ⟨c1, c2, c3⟩ := DenseInLargeOutward.view_left hk x (by omega) hxk j h1
      rw [c1, c2, c3, hL]
    by_cases h2 : j.val = x
    · obtain ⟨c1, c2, c3⟩ := view_single hk x hx2 hk1 j h2
      rw [c1, c2, c3, hS]
    · obtain ⟨c1, c2, c3⟩ := DenseInLargeOutward.view_right hk x (by omega) hxk j (by omega)
      rw [c1, c2, c3, hR]
  have hmv : R x 1 x = some false ∨ R x 1 x = some true := by
    rcases DenseThree.opt_cases (R x 1 x) with h | h | h
    · exact absurd h hS
    · exact Or.inl h
    · exact Or.inr h
  -- the singleton joins the left tower
  obtain ⟨o₁, ho₁⟩ := merge_round (n := n) (k := k) hk R x hx2 hk1 hL hR hmv
  have hex : exec (ringNext R) (DenseInLargeFreeze.sPos n k 1) (l ++ [(Finset.univ, o₁)]) =
      mPos n k x 0 := by
    rw [exec_append, hl]; exact ho₁
  by_cases hT : R 0 (x + 1) 0 = none
  · by_cases hU : R 0 x 0 = none
    · -- (c) both towers stay: freeze at `mPos 0`
      refine DenseThree.defeats_of_frozen R (DenseInLargeFreeze.sPos n k 1) hinj
        (l ++ [(Finset.univ, o₁)]) (fun _ => true) ?_ (k : ZMod n) ?_
      · rw [hex]
        funext j
        rw [DenseSwap.ringNext_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
        rw [DenseSwap.rdest_true]
        obtain ⟨c1, c2, c3⟩ := view_mPos hk x 0 hx2 hk1 (by omega) j
        by_cases hj : j.val ≤ x
        · simp only [hj, ↓reduceIte] at c2
          rw [c1, c2, c3, hT]
        · simp only [hj, ↓reduceIte] at c2
          rw [c1, c2, c3, hU]
      · intro m i
        by_cases hm : m ≤ l.length
        · rw [List.take_append_of_le_length hm]
          exact hvpre m i
        · rw [List.take_of_length_le (by simp; omega), hex]
          intro h
          have hc : mNode x 0 i.val < k := by unfold mNode; split_ifs <;> omega
          have := DenseSwap.natCast_inj_of_lt (n := n) (by omega) hk h
          omega
    · -- (d) the right tower bounces between nodes `x+1` and `x+2`
      have hmvU : R 0 x 0 = some true ∨ R 0 x 0 = some false := by
        rcases DenseThree.opt_cases (R 0 x 0) with h | h | h
        · exact absurd h hU
        · exact Or.inr h
        · exact Or.inl h
      obtain ⟨oa, hoa⟩ := bounce_round (n := n) (k := k) hk R x 0 1 hx2 hk1 (by omega)
        hT hmvU (Or.inl rfl)
      obtain ⟨ob, hob⟩ := bounce_round (n := n) (k := k) hk R x 1 0 hx2 hk1 (by omega)
        hT hmvU (Or.inr rfl)
      refine DenseInLargeCompress.defeats_of_relabel_cycle R (DenseInLargeFreeze.sPos n k 1)
        (mPos n k x 0) hinj (l ++ [(Finset.univ, o₁)]) hex Finset.univ
        (fun _ => ⟨Equiv.refl _, fun _ => rfl, Finset.mem_univ _⟩)
        (Finset.univ, oa) [(Finset.univ, ob)] (Equiv.refl _) ?_ ?_ ?_
      · show ringNext R (ringNext R (mPos n k x 0) Finset.univ oa) Finset.univ ob = _
        rw [hoa, hob]
        rfl
      · intro r _
        exact ⟨(Finset.univ, oa), List.mem_cons_self .., Finset.mem_univ r⟩
      · show ringNext R (mPos n k x 0) Finset.univ oa ≠ _
        rw [hoa]
        intro h
        obtain ⟨e, he⟩ : ∃ e : Fin k, e.val = k - 1 := ⟨⟨k - 1, by omega⟩, rfl⟩
        have h' := congrFun h e
        change ((mNode x 1 e.val : ℕ) : ZMod n) = ((mNode x 0 e.val : ℕ) : ZMod n) at h'
        have a1 : mNode x 1 e.val = x + 2 := by unfold mNode; split_ifs <;> omega
        have a2 : mNode x 0 e.val = x + 1 := by unfold mNode; split_ifs <;> omega
        rw [a1, a2] at h'
        have := DenseSwap.natCast_inj_of_lt (by omega) (by omega) h'
        omega
  · -- (b) the merged tower sends robot `x` back: cycle `S_x → mPos 0 → S_x`
    have hmvT : R 0 (x + 1) 0 = some true ∨ R 0 (x + 1) 0 = some false := by
      rcases DenseThree.opt_cases (R 0 (x + 1) 0) with h | h | h
      · exact absurd h hT
      · exact Or.inr h
      · exact Or.inl h
    obtain ⟨xr, hxr⟩ : ∃ xr : Fin k, xr.val = x := ⟨⟨x, by omega⟩, rfl⟩
    obtain ⟨o₂, ho₂⟩ := return_round (n := n) (k := k) hk R x hx2 hk1 hmvT xr hxr
    refine DenseInLargeCompress.defeats_of_relabel_cycle R (DenseInLargeFreeze.sPos n k 1)
      (DenseInLargeFreeze.sPos n k x) hinj l hl Finset.univ
      (fun _ => ⟨Equiv.refl _, fun _ => rfl, Finset.mem_univ _⟩)
      (Finset.univ, o₁) [({xr}, o₂)] (Equiv.refl _) ?_ ?_ ?_
    · show ringNext R (ringNext R (DenseInLargeFreeze.sPos n k x) Finset.univ o₁) {xr} o₂ = _
      rw [ho₁, ho₂]
      rfl
    · intro r _
      exact ⟨(Finset.univ, o₁), List.mem_cons_self .., Finset.mem_univ r⟩
    · show ringNext R (DenseInLargeFreeze.sPos n k x) Finset.univ o₁ ≠ _
      rw [ho₁]
      intro h
      have h' := congrFun h xr
      change ((mNode x 0 xr.val : ℕ) : ZMod n) =
        ((DenseInLargeFreeze.clampNode k x xr.val : ℕ) : ZMod n) at h'
      have a1 : mNode x 0 xr.val = x - 1 := by unfold mNode; split_ifs <;> omega
      have a2 : DenseInLargeFreeze.clampNode k x xr.val = x := by
        unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega
      rw [a1, a2] at h'
      have := DenseSwap.natCast_inj_of_lt (by omega) (by omega) h'
      omega

end MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargeOneSingleton
