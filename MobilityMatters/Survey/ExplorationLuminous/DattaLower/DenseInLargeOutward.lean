module

public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseSwap
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseThree
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargeFreeze
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargeCompress

@[expose] public section

/-!
# Datta et al. (2013), Theorem 3.1, border robots only step in, five or more robots: first missing inward move at size x, outward move A(x) available

Subtask of hub task 78 (`DenseInLarge.lean`).  Case of the written proof
`proof/datta2013-dense-in-large.md`, §1 second paragraph.  Notation of that proof: `B(b)` an inward move of an
end `b`-tower next to a singleton, `A(b)` an outward one, `G(b)` / `D(b)` a singleton next to a `b`-tower
moving towards / away from it.  Start with one block on nodes `0 … k-1`; node `k` is never visited.

Proof.  The inward rules `B(1), …, B(x-1)` (`hlow`) compress the block `S_1` to
`S_x = (x, 1^(k-2x), x)` on the nodes `x-1, …, k-x` (`DenseInLargeFreeze.compress_to`).  From `S_x`
the scheduler plays a cycle of three rounds:

1. (`outward_round`) the robots `j < x-1` of the left end tower and `j > k-x` of the right end
   tower step out by `A(x)` (`hAx`; their views are `(0,x,1)` and `(1,x,0)`); robots `x-1` and
   `k-x` stay, which gives exactly the labelled pattern `S_(x-1)` on the nodes `x-2, …, k-x+1`;
2. (`serve_round`) at `S_(x-1)` the singletons `x ≤ j < k-x` see `(1,1,1)` and are activated;
   they stay by `hM`;
3. the inward rule `B(x-1)` (`hlow (x-1)`) returns to `S_x` (`DenseInLargeFreeze.inward_round`).

The cycle ends on `S_x` with the same labels and changes the positions in its first round.  A robot of
an end tower of `S_x` is relabelled into robot `0` or `k-1` (both move in round 1); the singletons of
`S_x` are served in round 2.  `DenseInLargeCompress.defeats_of_relabel_cycle` (through
`FairRuns.exists_fair_run`) gives a fair run whose positions change infinitely often.  Every
configuration of the run lies in `[0, k-1]`.  `hX`, `hY`, `hBx` and `n < 2k` are not used (`B(1)`
is the case `b = 1` of `hlow`).

| source | Lean name | status |
|---|---|---|
| [Datta2013Local] Lemmas 3.5-3.8 (repaired), this case | `outward` | PROVED |
| views of `S_b` (end towers, inner singletons) | `view_left`, `view_right`, `view_mid` | PROVED (helper) |
| `S_x → S_(x-1)` by `A(x)` | `outward_round` | PROVED (helper) |
| service of the singletons at `S_(x-1)` | `serve_round` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargeOutward

open MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns

/-- The view of a robot of the left end tower of `S_b`: `(0, b, 1)`. -/
theorem view_left {n k : ℕ} (hk : k < n) (b : ℕ) (hb : 1 ≤ b) (hbk : 2 * b + 1 ≤ k)
    (j : Fin k) (hj : j.val < b) :
    DenseSwap.cnt (DenseInLargeFreeze.sPos n k b) (DenseInLargeFreeze.sPos n k b j - 1) = 0 ∧
    DenseSwap.cnt (DenseInLargeFreeze.sPos n k b) (DenseInLargeFreeze.sPos n k b j) = b ∧
    DenseSwap.cnt (DenseInLargeFreeze.sPos n k b) (DenseInLargeFreeze.sPos n k b j + 1) = 1 := by
  obtain ⟨h1, h2, h3⟩ := DenseInLargeFreeze.view_sPos hk b hb hbk j
  have hcl : DenseInLargeFreeze.clampNode k b j.val = b - 1 := by
    unfold DenseInLargeFreeze.clampNode; split_ifs; omega
  rw [hcl] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; unfold DenseInLargeFreeze.cntS; split_ifs <;> omega
  · rw [h2]; unfold DenseInLargeFreeze.cntS; split_ifs <;> omega
  · rw [h3]; unfold DenseInLargeFreeze.cntS; split_ifs <;> omega

/-- The view of a robot of the right end tower of `S_b`: `(1, b, 0)`. -/
theorem view_right {n k : ℕ} (hk : k < n) (b : ℕ) (hb : 1 ≤ b) (hbk : 2 * b + 1 ≤ k)
    (j : Fin k) (hj : k - b ≤ j.val) :
    DenseSwap.cnt (DenseInLargeFreeze.sPos n k b) (DenseInLargeFreeze.sPos n k b j - 1) = 1 ∧
    DenseSwap.cnt (DenseInLargeFreeze.sPos n k b) (DenseInLargeFreeze.sPos n k b j) = b ∧
    DenseSwap.cnt (DenseInLargeFreeze.sPos n k b) (DenseInLargeFreeze.sPos n k b j + 1) = 0 := by
  obtain ⟨h1, h2, h3⟩ := DenseInLargeFreeze.view_sPos hk b hb hbk j
  have hcl : DenseInLargeFreeze.clampNode k b j.val = k - b := by
    unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega
  rw [hcl] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; unfold DenseInLargeFreeze.cntS; split_ifs <;> omega
  · rw [h2]; unfold DenseInLargeFreeze.cntS; split_ifs <;> omega
  · rw [h3]; unfold DenseInLargeFreeze.cntS; split_ifs <;> omega

/-- The view of a singleton of `S_b` whose two neighbours are singletons: `(1, 1, 1)`. -/
theorem view_mid {n k : ℕ} (hk : k < n) (b : ℕ) (hb : 1 ≤ b) (hbk : 2 * b + 1 ≤ k)
    (j : Fin k) (hj1 : b + 1 ≤ j.val) (hj2 : j.val + b + 2 ≤ k) :
    DenseSwap.cnt (DenseInLargeFreeze.sPos n k b) (DenseInLargeFreeze.sPos n k b j - 1) = 1 ∧
    DenseSwap.cnt (DenseInLargeFreeze.sPos n k b) (DenseInLargeFreeze.sPos n k b j) = 1 ∧
    DenseSwap.cnt (DenseInLargeFreeze.sPos n k b) (DenseInLargeFreeze.sPos n k b j + 1) = 1 := by
  obtain ⟨h1, h2, h3⟩ := DenseInLargeFreeze.view_sPos hk b hb hbk j
  have hcl : DenseInLargeFreeze.clampNode k b j.val = j.val := by
    unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega
  rw [hcl] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; unfold DenseInLargeFreeze.cntS; split_ifs <;> omega
  · rw [h2]; unfold DenseInLargeFreeze.cntS; split_ifs <;> omega
  · rw [h3]; unfold DenseInLargeFreeze.cntS; split_ifs <;> omega

/-- The robots that step out of the end towers of `S_x`: all but the innermost robot of each. -/
def outSet (k x : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun j : Fin k => j.val < x - 1 ∨ k - x + 1 ≤ j.val)

/-- The singletons of `S_x`, served at `S_(x-1)`. -/
def serveSet (k x : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun j : Fin k => x ≤ j.val ∧ j.val < k - x)

/-- **`A(x)`: from `S_x` to `S_(x-1)`**: `x-1` robots of each end tower step out. -/
theorem outward_round {n k : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool) (x : ℕ)
    (hx2 : 2 ≤ x) (hxk : 2 * x + 1 ≤ k) (hAx : R 0 x 1 = some false ∨ R 1 x 0 = some true) :
    ∃ o : Fin k → Bool, ringNext R (DenseInLargeFreeze.sPos n k x) (outSet k x) o =
      DenseInLargeFreeze.sPos n k (x - 1) := by
  classical
  refine DenseInLargeCompress.round_of_moves R _ _ _ ?_ ?_
  · intro j hj
    simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj with hj | hj
    · obtain ⟨c1, c2, c3⟩ := view_left hk x (by omega) hxk j (by omega)
      have e1 : DenseInLargeFreeze.clampNode k (x - 1) j.val = x - 2 := by
        unfold DenseInLargeFreeze.clampNode; split_ifs; omega
      have e2 : DenseInLargeFreeze.clampNode k x j.val = x - 2 + 1 := by
        unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega
      have htgt : DenseInLargeFreeze.sPos n k (x - 1) j = DenseInLargeFreeze.sPos n k x j - 1 := by
        show ((DenseInLargeFreeze.clampNode k (x - 1) j.val : ℕ) : ZMod n) =
          ((DenseInLargeFreeze.clampNode k x j.val : ℕ) : ZMod n) - 1
        rw [e1, e2, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [htgt]
      exact (DenseThree.move_opts R _ j 0 x 1 c1 c2 c3).2.2 hAx
    · obtain ⟨c1, c2, c3⟩ := view_right hk x (by omega) hxk j (by omega)
      have e1 : DenseInLargeFreeze.clampNode k (x - 1) j.val = k - x + 1 := by
        unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega
      have e2 : DenseInLargeFreeze.clampNode k x j.val = k - x := by
        unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega
      have htgt : DenseInLargeFreeze.sPos n k (x - 1) j = DenseInLargeFreeze.sPos n k x j + 1 := by
        show ((DenseInLargeFreeze.clampNode k (x - 1) j.val : ℕ) : ZMod n) =
          ((DenseInLargeFreeze.clampNode k x j.val : ℕ) : ZMod n) + 1
        rw [e1, e2, Nat.cast_add, Nat.cast_one]
      rw [htgt]
      exact (DenseThree.move_opts R _ j 1 x 0 c1 c2 c3).2.1 hAx.symm
  · intro j hj
    simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    show ((DenseInLargeFreeze.clampNode k (x - 1) j.val : ℕ) : ZMod n) =
      ((DenseInLargeFreeze.clampNode k x j.val : ℕ) : ZMod n)
    congr 1
    unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega

/-- **Service at `S_(x-1)`**: the singletons `x ≤ j < k-x` see `(1,1,1)` and stay. -/
theorem serve_round {n k : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool) (hM : R 1 1 1 = none)
    (x : ℕ) (hx2 : 2 ≤ x) (hxk : 2 * x + 1 ≤ k) :
    ∃ o : Fin k → Bool, ringNext R (DenseInLargeFreeze.sPos n k (x - 1)) (serveSet k x) o =
      DenseInLargeFreeze.sPos n k (x - 1) := by
  classical
  refine DenseInLargeCompress.round_of_moves R _ _ _ ?_ (fun _ _ => rfl)
  intro j hj
  simp only [serveSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  obtain ⟨c1, c2, c3⟩ := view_mid hk (x - 1) (by omega) (by omega) j (by omega) (by omega)
  exact (DenseThree.move_opts R _ j 1 1 1 c1 c2 c3).1 (Or.inl hM)

/-- **First missing inward move at size x, outward move A(x) available: recurrence S_(x-1) ↔ S_x**: the scheduler defeats the rule. -/
theorem outward (n k : ℕ) (hk : k < n) (hd : n < 2 * k) (h5 : 5 ≤ k)
    (R : ℕ → ℕ → ℕ → Option Bool) (hX : R 1 1 0 = some false) (hY : R 0 1 1 = some true)
    (hM : R 1 1 1 = none)
    (x : ℕ) (hx2 : 2 ≤ x) (hxk : 2 * x + 1 ≤ k)
    (hlow : ∀ b : ℕ, 1 ≤ b → b < x → (R 0 b 1 = some true ∨ R 1 b 0 = some false))
    (hBx : ¬ (R 0 x 1 = some true ∨ R 1 x 0 = some false))
    (hAx : (R 0 x 1 = some false ∨ R 1 x 0 = some true)) :
    Defeats n k R := by
  classical
  -- `n < 2k`, `hX`, `hY`, `hBx` are not needed (`B(1)` is `hlow 1`)
  have _unused := And.intro hd (And.intro hX (And.intro hY hBx))
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  -- compression `S_1 → S_x`
  obtain ⟨l, hl, -⟩ := DenseInLargeFreeze.compress_to (n := n) (k := k) hk R x (by omega) hxk hlow
  -- the three rounds of the cycle `S_x → S_(x-1) → S_(x-1) → S_x`
  obtain ⟨o₁, ho₁⟩ := outward_round (n := n) (k := k) hk R x hx2 hxk hAx
  obtain ⟨o₂, ho₂⟩ := serve_round (n := n) (k := k) hk R hM x hx2 hxk
  obtain ⟨s₀, hs₀⟩ := DenseInLargeFreeze.inward_round (n := n) (k := k) hk R (x - 1) (by omega)
    (by omega) (hlow (x - 1) (by omega) (by omega))
  have hx1 : x - 1 + 1 = x := by omega
  rw [hx1] at hs₀
  have hinj : Function.Injective (DenseInLargeFreeze.sPos n k 1) := by
    intro i j h
    rw [DenseInLargeFreeze.sPos_one] at h
    exact Fin.ext (DenseSwap.natCast_inj_of_lt (by omega) (by omega) h)
  obtain ⟨z, hz⟩ : ∃ z : Fin k, z.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin k, e.val = k - 1 := ⟨⟨k - 1, by omega⟩, rfl⟩
  have hPeq : ∀ r r' : Fin k,
      DenseInLargeFreeze.clampNode k x r.val = DenseInLargeFreeze.clampNode k x r'.val →
      DenseInLargeFreeze.sPos n k x r = DenseInLargeFreeze.sPos n k x r' := by
    intro r r' h
    show ((DenseInLargeFreeze.clampNode k x r.val : ℕ) : ZMod n) =
      ((DenseInLargeFreeze.clampNode k x r'.val : ℕ) : ZMod n)
    rw [h]
  refine DenseInLargeCompress.defeats_of_relabel_cycle R (DenseInLargeFreeze.sPos n k 1)
    (DenseInLargeFreeze.sPos n k x) hinj l hl (outSet k x ∪ serveSet k x) ?_
    (outSet k x, o₁) [(serveSet k x, o₂), s₀] (Equiv.refl _) ?_ ?_ ?_
  · -- every robot can be relabelled into a robot that is activated
    intro r
    by_cases h1 : r.val < x
    · refine ⟨Equiv.swap r z, DenseInLargeCompress.comp_swap _ r z (hPeq r z ?_), ?_⟩
      · unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega
      · rw [Equiv.swap_apply_left]
        refine Finset.mem_union_left _ ?_
        simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    by_cases h2 : k - x ≤ r.val
    · refine ⟨Equiv.swap r e, DenseInLargeCompress.comp_swap _ r e (hPeq r e ?_), ?_⟩
      · unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega
      · rw [Equiv.swap_apply_left]
        refine Finset.mem_union_left _ ?_
        simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    · refine ⟨Equiv.refl _, fun j => rfl, ?_⟩
      show r ∈ outSet k x ∪ serveSet k x
      refine Finset.mem_union_right _ ?_
      simp only [serveSet, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  · -- the cycle returns to `S_x` with the same labels
    show ringNext R (ringNext R (ringNext R (DenseInLargeFreeze.sPos n k x) (outSet k x) o₁)
      (serveSet k x) o₂) s₀.1 s₀.2 = _
    rw [ho₁, ho₂, hs₀]
    rfl
  · -- the robots of `outSet ∪ serveSet` are activated in the cycle
    intro r hr
    rcases Finset.mem_union.mp hr with hr | hr
    · exact ⟨(outSet k x, o₁), List.mem_cons_self .., hr⟩
    · exact ⟨(serveSet k x, o₂), by simp, hr⟩
  · -- the first round changes the positions: robot `0` steps from node `x-1` to node `x-2`
    show ringNext R _ (outSet k x) o₁ ≠ _
    rw [ho₁]
    intro h
    have h' := congrFun h z
    have e1 : DenseInLargeFreeze.clampNode k (x - 1) z.val = x - 2 := by
      unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega
    have e2 : DenseInLargeFreeze.clampNode k x z.val = x - 1 := by
      unfold DenseInLargeFreeze.clampNode; split_ifs <;> omega
    change ((DenseInLargeFreeze.clampNode k (x - 1) z.val : ℕ) : ZMod n) =
      ((DenseInLargeFreeze.clampNode k x z.val : ℕ) : ZMod n) at h'
    rw [e1, e2] at h'
    have := DenseSwap.natCast_inj_of_lt (by omega) (by omega) h'
    omega

end MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargeOutward
