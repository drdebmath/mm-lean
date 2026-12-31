module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.Search
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.Phases

@[expose] public section

/-!
# Treasure hunt with labelled nodes: Theorem 5.1 for the replayed phase loop

Piece of hub task 1872. Assembles [Bouchard2023Almost], Theorem 5.1 (PDF p.28) from the pieces:
the policy is `phasePolicy initMap search Map.complete` (`TreasureHunt(1)`: repeat `Search(1)`,
stop once the map is complete) with `search` from `exists_search`. By `simulation`, the walk
follows the phases; by Lemma 5.4 (`exists_search`) and `represents_init` the `k`-th phase starts at
`s` with `M = B_{f_k}(G, s)`, `f_0 = 0 < f_1 < …` (Lemma 5.5), and all nodes of `B_{f_k}` were
visited; the loop stops by `n` phases (`complete_of_le`); a reachable `v` lies in `B_{f_K}` for the
first `K` with `f_K ≥ dist(s, v)` or a complete map (`ballNode_of_dist_le`, `ballNode_of_complete`);
`phase_sum` bounds the moves before, and `dist_le_ballEdges` absorbs the `+ d`.
The statement is `HistPolicy.Good` of `Labelled/Hunt.lean` for a raw policy (`polWalk`).

| source | Lean | status |
|---|---|---|
| Theorem 5.1 (PDF p.28) with halting, on the walk | `exists_good_pol` | PROVED (from the sibling pieces) |
| radii `f_k` of the phases (Lemma 5.5) | `asmRad`, `asmNext`, `AsmOK` | DEFINED (helpers) |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- The conclusion of Lemma 5.4 (`exists_search`) for one phase run from the source on `M` with
radius `f`, for the new radius `f'`. -/
def AsmOK (w : GraphAgentInstance) (search : (D : ℕ) → Map → Prog D Map) (c f : ℕ) (M : Map)
    (f' : ℕ) : Prop :=
  f < f' ∧ Represents w ((search w.D M).run w (src w)).1 f' ∧
    (∀ v, BallNode w f' v → BallNode w f v ∨ v ∈ ((search w.D M).run w (src w)).2) ∧
    ((f < 3 ∧ ((search w.D M).run w (src w)).2.length ≤ c * (ballEdges w (f + 1) + 1)) ∨
      (4 * f < 3 * f' ∧ ((search w.D M).run w (src w)).2.length ≤ c * (ballEdges w f + 1)) ∨
      (2 * ballEdges w f ≤ ballEdges w (f' + 1) ∧
        ((search w.D M).run w (src w)).2.length ≤ c * (ballEdges w f * Nat.log 2 (f + 2) + 1)) ∨
      (2 * ballEdges w f ≤ ballEdges w (f + 1) ∧
        ((search w.D M).run w (src w)).2.length ≤ c * (ballEdges w (f + 1) + 1)))

open Classical in
/-- The radius after one more phase (chosen from Lemma 5.4); unchanged once the map is complete. -/
noncomputable def asmNext (w : GraphAgentInstance) (search : (D : ℕ) → Map → Prog D Map)
    (c f : ℕ) (M : Map) : ℕ :=
  if h : M.complete = false ∧ ∃ f', AsmOK w search c f M f' then Classical.choose h.2 else f

/-- The radii `f_k` of the explored balls at the start of the phases. -/
noncomputable def asmRad (w : GraphAgentInstance) (search : (D : ℕ) → Map → Prog D Map)
    (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => asmNext w search c (asmRad w search c k) (runPhases w initMap search Map.complete k).1

/-- If the map `M` is not yet complete and some radius `f'` satisfies `AsmOK` for the phase run from the source on `M` with radius `f`, then the radius chosen by `asmNext` satisfies `AsmOK`. -/
theorem asmNext_spec (w : GraphAgentInstance) (search : (D : ℕ) → Map → Prog D Map)
    (c f : ℕ) (M : Map) (hM : M.complete = false) (h : ∃ f', AsmOK w search c f M f') :
    AsmOK w search c f M (asmNext w search c f M) := by
  unfold asmNext
  rw [dite_eq_left_of_eq_true (eq_true ⟨hM, h⟩)]
  exact Classical.choose_spec h

/-- Once the map `M` is complete, `asmNext` leaves the radius `f` unchanged. -/
theorem asmNext_done (w : GraphAgentInstance) (search : (D : ℕ) → Map → Prog D Map)
    (c f : ℕ) (M : Map) (hM : M.complete = true) : asmNext w search c f M = f := by
  unfold asmNext
  rw [dite_eq_right_of_eq_false (eq_false (fun h => absurd (hM.symm.trans h.1) (by decide)))]

/-- Unfolding equation for `asmRad`: the radius after phase `k + 1` is `asmNext` applied to the radius after phase `k` and the map state of `runPhases` after `k` phases (holds by `rfl`). -/
theorem asmRad_succ (w : GraphAgentInstance) (search : (D : ℕ) → Map → Prog D Map) (c k : ℕ) :
    asmRad w search c (k + 1) =
      asmNext w search c (asmRad w search c k) (runPhases w initMap search Map.complete k).1 := rfl

/-- Replay every search phase with the initial observation, which stays at the head of
the walk's observation history. -/
def sourceSearchPolicy (search : (D : ℕ) → Obs → Map → Prog D Map)
    (D : ℕ) : List Obs → Option (Fin D)
  | [] => none
  | o :: os => phasePolicy initMap (fun D => search D o) Map.complete D (o :: os)

/-- The walk of `sourceSearchPolicy search` on any instance `w` agrees at every step `j` with the walk of `phasePolicy` using the search fixed to the source observation `obsAt w (src w)`. Proved by induction: the observation history always starts with the source observation (or is empty at the source). -/
theorem sourceSearchPolicy_walk (search : (D : ℕ) → Obs → Map → Prog D Map)
    (w : GraphAgentInstance) (j : ℕ) :
    polWalk (sourceSearchPolicy search) w j =
      polWalk (phasePolicy initMap (fun D => search D (obsAt w (src w))) Map.complete) w j := by
  let fixed := phasePolicy initMap (fun D => search D (obsAt w (src w))) Map.complete
  have h : ∀ k, polWalk (sourceSearchPolicy search) w k = polWalk fixed w k ∧
      ((polWalk fixed w k).2 = [] ∧ (polWalk fixed w k).1 = src w ∨
        (polWalk fixed w k).2.head? = some (obsAt w (src w))) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    | succ k ih =>
      rw [polWalk_succ, polWalk_succ, ih.1]
      generalize hx : polWalk fixed w k = x at ih ⊢
      obtain ⟨v, os⟩ := x
      cases os with
      | nil =>
        have hv : v = src w := by simpa using ih.2
        subst v
        have he : sourceSearchPolicy search w.D [obsAt w (src w)] =
            fixed w.D [obsAt w (src w)] := rfl
        simp only [polStep, List.nil_append, he]
        cases fixed w.D [obsAt w (src w)] <;> simp
      | cons o os =>
        have ho : o = obsAt w (src w) := by simpa using ih.2
        subst o
        have he : sourceSearchPolicy search w.D (obsAt w (src w) :: (os ++ [obsAt w v])) =
            fixed w.D (obsAt w (src w) :: (os ++ [obsAt w v])) := rfl
        simp only [polStep, List.cons_append]
        rw [he]
        cases fixed w.D (obsAt w (src w) :: (os ++ [obsAt w v])) <;> simp
  exact (h j).1

/-- **[Bouchard2023Almost], Theorem 5.1, on the walk of a history policy**: some raw policy stops
on every instance and visits every node `v` reachable from the source within
`C * (e(d) * log₂ d) + C` steps, `d = max 2 (dist s v)`. -/
theorem exists_good_pol :
    ∃ (pol : (D : ℕ) → List Obs → Option (Fin D)) (C : ℕ), ∀ w : GraphAgentInstance,
      (∃ J : ℕ, ∀ j : ℕ, J ≤ j → polWalk pol w j = polWalk pol w J) ∧
      ∀ v : Fin w.n, w.H.Reachable (w.start ⟨0, w.hteam⟩) v →
        ∃ j : ℕ, j ≤ C * (ballEdges w (max 2 (w.H.dist (w.start ⟨0, w.hteam⟩) v)) *
            Nat.log 2 (max 2 (w.H.dist (w.start ⟨0, w.hteam⟩) v))) + C ∧
          (polWalk pol w j).1 = v := by
  classical
  obtain ⟨searchWithObs, c, hs⟩ := exists_search
  obtain ⟨C0, hC0⟩ := phase_sum c
  refine ⟨sourceSearchPolicy searchWithObs, 2 * C0, ?_⟩
  intro w
  simp only [sourceSearchPolicy_walk searchWithObs w]
  let search := fun D => searchWithObs D (obsAt w (src w))
  -- the state represents `B_{f_k}` and the hunter is back at the source
  have hinv : ∀ k, Represents w (runPhases w initMap search Map.complete k).1 (asmRad w search c k) ∧
      (runPhases w initMap search Map.complete k).2.1 = src w := by
    intro k
    induction k with
    | zero => exact ⟨represents_init w, rfl⟩
    | succ k ih =>
      cases hd : (runPhases w initMap search Map.complete k).1.complete with
      | true =>
        rw [runPhases_succ_done w initMap search Map.complete k hd, asmRad_succ,
          asmNext_done w search c _ _ hd]
        exact ih
      | false =>
        obtain ⟨-, hend, hex⟩ := hs w _ _ ih.1 hd
        have hk := asmNext_spec w search c _ _ hd hex
        rw [runPhases_succ_live w initMap search Map.complete k hd, asmRad_succ]
        refine ⟨?_, ?_⟩
        · rw [ih.2]; exact hk.2.1
        · rw [ih.2]; exact hend
  have hmove : ∀ k, Map.complete (runPhases w initMap search Map.complete k).1 = false →
      ((search w.D (runPhases w initMap search Map.complete k).1).run w
        (runPhases w initMap search Map.complete k).2.1).2 ≠ [] := by
    intro k hd
    rw [(hinv k).2]
    exact (hs w _ _ (hinv k).1 hd).1
  have hsim := simulation w initMap search Map.complete hmove
  have hstep : ∀ k, (runPhases w initMap search Map.complete k).1.complete = false →
      AsmOK w search c (asmRad w search c k) (runPhases w initMap search Map.complete k).1
        (asmRad w search c (k + 1)) := fun k hd =>
    asmNext_spec w search c _ _ hd (hs w _ _ (hinv k).1 hd).2.2
  have hge : ∀ k, (∀ i, i < k → (runPhases w initMap search Map.complete i).1.complete = false) →
      k ≤ asmRad w search c k := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro h
      have h1 := ih (fun i hi => h i (by omega))
      have h2 := (hstep k (h k (by omega))).1
      omega
  have hfin : ∃ k, (runPhases w initMap search Map.complete k).1.complete = true := by
    by_contra hno
    have hf : ∀ k, (runPhases w initMap search Map.complete k).1.complete = false := fun k =>
      Bool.eq_false_iff.mpr fun h => hno ⟨k, h⟩
    have h1 := complete_of_le w (hinv w.n).1 (hge w.n fun i _ => hf i)
    rw [hf w.n] at h1
    exact Bool.false_ne_true h1
  have hmono : ∀ k, (runPhases w initMap search Map.complete k).2.2 ≤
      (runPhases w initMap search Map.complete (k + 1)).2.2 := by
    intro k
    cases hd : (runPhases w initMap search Map.complete k).1.complete with
    | true => rw [runPhases_succ_done w initMap search Map.complete k hd]
    | false =>
      rw [runPhases_succ_live w initMap search Map.complete k hd]
      exact Nat.le_add_right _ _
  -- every node of `B_{f_k}` was visited by the end of phase `k`
  have hvis : ∀ k u, BallNode w (asmRad w search c k) u →
      ∃ j, j ≤ (runPhases w initMap search Map.complete k).2.2 ∧
        (polWalk (phasePolicy initMap search Map.complete) w j).1 = u := by
    intro k
    induction k with
    | zero =>
      intro u hu
      have h0 : asmRad w search c 0 = 0 := rfl
      rw [h0] at hu
      rcases hu with rfl | ⟨p, hp⟩
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · rcases hp.2.2 with h | h <;> omega
    | succ k ih =>
      intro u hu
      cases hd : (runPhases w initMap search Map.complete k).1.complete with
      | true =>
        rw [asmRad_succ, asmNext_done w search c _ _ hd] at hu
        rw [runPhases_succ_done w initMap search Map.complete k hd]
        exact ih u hu
      | false =>
        rcases (hstep k hd).2.2.1 u hu with h | h
        · obtain ⟨j, hj, hju⟩ := ih u h
          exact ⟨j, hj.trans (hmono k), hju⟩
        · have h' : u ∈ ((search w.D (runPhases w initMap search Map.complete k).1).run w
              (runPhases w initMap search Map.complete k).2.1).2 := by
            rw [(hinv k).2]; exact h
          obtain ⟨j, -, hj2, hju⟩ := (hsim k).2.1 hd u h'
          exact ⟨j, hj2, hju⟩
  have hsum : ∀ k, (runPhases w initMap search Map.complete k).2.2 =
      ∑ i ∈ Finset.range k, ((runPhases w initMap search Map.complete (i + 1)).2.2 -
        (runPhases w initMap search Map.complete i).2.2) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      have := hmono k
      omega
  obtain ⟨k₀, hk₀⟩ := hfin
  refine ⟨⟨(runPhases w initMap search Map.complete k₀).2.2, fun j hj => (hsim k₀).2.2 hk₀ j hj⟩, ?_⟩
  intro v hv
  -- the first phase whose ball contains `v`
  obtain ⟨K, hK, hmin⟩ : ∃ K, ((runPhases w initMap search Map.complete K).1.complete = true ∨
      w.H.dist (w.start ⟨0, w.hteam⟩) v ≤ asmRad w search c K) ∧
      ∀ i, i < K → ¬ ((runPhases w initMap search Map.complete i).1.complete = true ∨
        w.H.dist (w.start ⟨0, w.hteam⟩) v ≤ asmRad w search c i) := by
    have hP : ∃ K, (runPhases w initMap search Map.complete K).1.complete = true ∨
        w.H.dist (w.start ⟨0, w.hteam⟩) v ≤ asmRad w search c K := ⟨k₀, Or.inl hk₀⟩
    exact ⟨Nat.find hP, Nat.find_spec hP, fun i hi => Nat.find_min hP hi⟩
  have hnot : ∀ i, i < K → (runPhases w initMap search Map.complete i).1.complete = false ∧
      asmRad w search c i < w.H.dist (w.start ⟨0, w.hteam⟩) v := by
    intro i hi
    have h := hmin i hi
    simp only [not_or, Bool.not_eq_true, not_le] at h
    exact h
  have hvK : BallNode w (asmRad w search c K) v := by
    rcases hK with h | h
    · exact ballNode_of_complete w (hinv K).1 h hv
    · exact ballNode_of_dist_le w hv h
  obtain ⟨j, hjK, hjv⟩ := hvis K v hvK
  refine ⟨j, le_trans hjK ?_, hjv⟩
  rw [hsum K]
  refine (hC0 (ballEdges w) (asmRad w search c) (fun i =>
      (runPhases w initMap search Map.complete (i + 1)).2.2 -
        (runPhases w initMap search Map.complete i).2.2)
    (max 2 (w.H.dist (w.start ⟨0, w.hteam⟩) v)) K (ballEdges_mono w) (le_max_left _ _) rfl
    ?_ ?_ ?_).trans ?_
  · intro i hi
    exact (hstep i (hnot i hi).1).1
  · intro i hi
    exact lt_of_lt_of_le (hnot i hi).2 (le_max_right _ _)
  · intro i hi
    have hd := (hnot i hi).1
    have hc : (runPhases w initMap search Map.complete (i + 1)).2.2 -
        (runPhases w initMap search Map.complete i).2.2 =
        ((search w.D (runPhases w initMap search Map.complete i).1).run w (src w)).2.length := by
      rw [runPhases_succ_live w initMap search Map.complete i hd, (hinv i).2]
      simp
    rw [hc]
    exact (hstep i hd).2.2.2
  · have hX : max 2 (w.H.dist (w.start ⟨0, w.hteam⟩) v) ≤
        ballEdges w (max 2 (w.H.dist (w.start ⟨0, w.hteam⟩) v)) *
          Nat.log 2 (max 2 (w.H.dist (w.start ⟨0, w.hteam⟩) v)) + 2 := by
      rcases le_or_gt 2 (w.H.dist (w.start ⟨0, w.hteam⟩) v) with h2 | h2
      · rw [max_eq_right h2]
        have h1 : 0 < Nat.log 2 (w.H.dist (w.start ⟨0, w.hteam⟩) v) := Nat.log_pos (by norm_num) h2
        have h3 : w.H.dist (w.start ⟨0, w.hteam⟩) v ≤
            ballEdges w (w.H.dist (w.start ⟨0, w.hteam⟩) v) := dist_le_ballEdges w hv
        have h4 : ballEdges w (w.H.dist (w.start ⟨0, w.hteam⟩) v) ≤
            ballEdges w (w.H.dist (w.start ⟨0, w.hteam⟩) v) *
              Nat.log 2 (w.H.dist (w.start ⟨0, w.hteam⟩) v) := Nat.le_mul_of_pos_right _ h1
        omega
      · rw [max_eq_left h2.le]; omega
    generalize ballEdges w (max 2 (w.H.dist (w.start ⟨0, w.hteam⟩) v)) *
      Nat.log 2 (max 2 (w.H.dist (w.start ⟨0, w.hteam⟩) v)) = X at hX ⊢
    generalize max 2 (w.H.dist (w.start ⟨0, w.hteam⟩) v) = d at hX ⊢
    calc C0 * (X + d) ≤ C0 * (2 * X + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * C0 * X + 2 * C0 := by ring

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
