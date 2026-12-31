module

public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.CornerBoxes
public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.PairArrival

@[expose] public section

/-!
# The core of [Rauch2021Chirality] Theorem 1 (subtask of hub task 121)

Two robots near each other on a large square grid lose: the adversary reaches a tower or
empties some node for ever.  [Rauch2021Chirality] Lemmas 1-7 and Theorem 1, pp. 101-103.

**What is here.**  The potential argument that assembles the adversary's segments
(`good_of_potential`): if from every *arrival* the adversary wins or plays a segment of positive
length that ends in an arrival with a potential not larger, during which the node `v y` of the final
potential `y` stays empty, then every arrival is good.  The segments are concatenated into one
policy (`potLoc` locates round `t` in its segment, `potPol`); the potentials of the segment ends
decrease weakly, hence are eventually constant `y`, and `v y` is empty from then on.  With the
arrivals of `pairArrivals` (subtask #160) this gives `pairCoreNear_proof`.

| source | Lean name | status |
|---|---|---|
| assembly of the adversary's segments (the eventual corner boxes of Lemma 7, p. 103, as a potential argument) | `good_of_potential` | PROVED |
| [Rauch2021Chirality] Lemmas 1-7, Theorem 1 core (pp. 101-103) | `pairCoreNear_proof` | PROVED (via `pairArrivals`, subtask #160, which uses #158 `polConf_iso` and #159 `interior_glider`; all proved, standard axioms only) |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridRauchLower

open MobilityMatters.Assemble.GridEgo
open MobilityMatters.Survey.ExplorationLuminous.Models

/-- One segment of the adversary from `d`: a policy and a positive length, ending in `Arr` with a
potential not above the one of `d`, and keeping the node `v` of the final potential empty in rounds
`1, …, t` of the segment. -/
def PotSeg {col K : ℕ} (p : EgoProgram col K) (a b : ℕ) (Arr : Set (Cfg p a b))
    (ψ : Cfg p a b → ℕ) (v : ℕ → Fin a × Fin b) (d : Cfg p a b)
    (x : (ℕ → Cfg p a b → Fin p.robots → GFrame) × ℕ) : Prop :=
  0 < x.2 ∧ polConf p a b x.1 d x.2 ∈ Arr ∧ ψ (polConf p a b x.1 d x.2) ≤ ψ d ∧
    ∀ s, 0 < s → s ≤ x.2 → ∀ i, pos p a b (polConf p a b x.1 d s) i ≠ v (ψ (polConf p a b x.1 d x.2))

/-- The segment the adversary plays from `d` (a chosen one if there is one). -/
noncomputable def potSeg {col K : ℕ} (p : EgoProgram col K) (a b : ℕ) (Arr : Set (Cfg p a b))
    (ψ : Cfg p a b → ℕ) (v : ℕ → Fin a × Fin b) (d : Cfg p a b) :
    (ℕ → Cfg p a b → Fin p.robots → GFrame) × ℕ :=
  open Classical in
  if h : ∃ x, PotSeg p a b Arr ψ v d x then Classical.choose h else (fun _ _ _ => ⟨0, false⟩, 1)

/-- The end of the segment played from `d`. -/
noncomputable def potNext {col K : ℕ} (p : EgoProgram col K) (a b : ℕ) (Arr : Set (Cfg p a b))
    (ψ : Cfg p a b → ℕ) (v : ℕ → Fin a × Fin b) (d : Cfg p a b) : Cfg p a b :=
  polConf p a b (potSeg p a b Arr ψ v d).1 d (potSeg p a b Arr ψ v d).2

/-- Where round `t` of the concatenated run lies: the index of its segment and the round inside it. -/
noncomputable def potLoc {col K : ℕ} (p : EgoProgram col K) (a b : ℕ) (Arr : Set (Cfg p a b))
    (ψ : Cfg p a b → ℕ) (v : ℕ → Fin a × Fin b) (d0 : Cfg p a b) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 =>
    if (potLoc p a b Arr ψ v d0 t).2 + 1 <
        (potSeg p a b Arr ψ v ((potNext p a b Arr ψ v)^[(potLoc p a b Arr ψ v d0 t).1] d0)).2
    then ((potLoc p a b Arr ψ v d0 t).1, (potLoc p a b Arr ψ v d0 t).2 + 1)
    else ((potLoc p a b Arr ψ v d0 t).1 + 1, 0)

/-- The concatenation of the segments: in round `t`, the policy of its segment at its inner round. -/
noncomputable def potPol {col K : ℕ} (p : EgoProgram col K) (a b : ℕ) (Arr : Set (Cfg p a b))
    (ψ : Cfg p a b → ℕ) (v : ℕ → Fin a × Fin b) (d0 : Cfg p a b) :
    ℕ → Cfg p a b → Fin p.robots → GFrame :=
  fun t => (potSeg p a b Arr ψ v ((potNext p a b Arr ψ v)^[(potLoc p a b Arr ψ v d0 t).1] d0)).1
    (potLoc p a b Arr ψ v d0 t).2

/-- **The potential argument.**  Suppose that from every configuration of `Arr` the adversary
reaches a good configuration, or plays a segment of positive length that ends in `Arr` with a
potential `ψ` not larger, during which the node `v y` of the final potential `y` stays empty.  Then
every configuration of `Arr` is good: if no segment end is good, the potentials of the ends decrease
weakly, hence are eventually constant `y`, and `v y` stays empty from then on. -/
theorem good_of_potential {col K : ℕ} (p : EgoProgram col K) (a b : ℕ)
    (Arr : Set (Cfg p a b)) (ψ : Cfg p a b → ℕ) (v : ℕ → Fin a × Fin b)
    (hstep : ∀ d ∈ Arr, Good p a b d ∨ ∃ π t, 0 < t ∧ polConf p a b π d t ∈ Arr ∧
      ψ (polConf p a b π d t) ≤ ψ d ∧
      ∀ s, 0 < s → s ≤ t → ∀ i, pos p a b (polConf p a b π d s) i ≠ v (ψ (polConf p a b π d t))) :
    ∀ d ∈ Arr, Good p a b d := by
  classical
  intro d0 hd0
  by_contra hng
  set seg := potSeg p a b Arr ψ v with hseg
  set nxt := potNext p a b Arr ψ v with hnxt
  set A : ℕ → Cfg p a b := fun k => nxt^[k] d0 with hA
  have hspec : ∀ d ∈ Arr, ¬ Good p a b d → PotSeg p a b Arr ψ v d (seg d) := by
    intro d hd hg
    have hex : ∃ x, PotSeg p a b Arr ψ v d x := by
      rcases hstep d hd with h | ⟨π, t, h⟩
      · exact absurd h hg
      · exact ⟨(π, t), h⟩
    simp only [hseg, potSeg, hex]
    exact Classical.choose_spec hex
  have hAsucc : ∀ k, A (k + 1) = polConf p a b (seg (A k)).1 (A k) (seg (A k)).2 := by
    intro k
    simp only [hA, Function.iterate_succ_apply']
    rfl
  -- every segment end is in `Arr` and not good
  have hgood : ∀ k, A k ∈ Arr ∧ ¬ Good p a b (A k) := by
    intro k
    induction k with
    | zero => exact ⟨hd0, hng⟩
    | succ k ih =>
      have hs := hspec _ ih.1 ih.2
      refine ⟨by rw [hAsucc]; exact hs.2.1, fun hg => ih.2 ?_⟩
      rw [hAsucc] at hg
      exact good_of_reach p a b _ _ _ hg
  have hS : ∀ k, PotSeg p a b Arr ψ v (A k) (seg (A k)) := fun k => hspec _ (hgood k).1 (hgood k).2
  set loc := potLoc p a b Arr ψ v d0 with hloc
  set Pol := potPol p a b Arr ψ v d0 with hPol
  have hloc_succ : ∀ t, loc (t + 1) =
      if (loc t).2 + 1 < (seg (A (loc t).1)).2 then ((loc t).1, (loc t).2 + 1)
      else ((loc t).1 + 1, 0) := fun t => rfl
  -- the run of the concatenation follows the segments
  have hrun : ∀ t, (loc t).2 < (seg (A (loc t).1)).2 ∧
      polConf p a b Pol d0 t = polConf p a b (seg (A (loc t).1)).1 (A (loc t).1) (loc t).2 := by
    intro t
    induction t with
    | zero => exact ⟨(hS 0).1, rfl⟩
    | succ t ih =>
      obtain ⟨hlt, heq⟩ := ih
      have hstepeq : polConf p a b Pol d0 (t + 1) =
          polConf p a b (seg (A (loc t).1)).1 (A (loc t).1) ((loc t).2 + 1) := by
        show Common.step _ _ _ (Pol t (polConf p a b Pol d0 t)) (polConf p a b Pol d0 t) =
          Common.step _ _ _ ((seg (A (loc t).1)).1 (loc t).2
            (polConf p a b (seg (A (loc t).1)).1 (A (loc t).1) (loc t).2))
            (polConf p a b (seg (A (loc t).1)).1 (A (loc t).1) (loc t).2)
        rw [← heq]
        rfl
      rw [hloc_succ]
      split_ifs with h
      · exact ⟨h, hstepeq⟩
      · refine ⟨(hS _).1, ?_⟩
        rw [hstepeq, show (loc t).2 + 1 = (seg (A (loc t).1)).2 by omega, ← hAsucc]
        rfl
  -- the potentials of the ends decrease weakly, hence are eventually constant
  have hanti : Antitone (fun k => ψ (A k)) := by
    refine antitone_nat_of_succ_le fun k => ?_
    show ψ (A (k + 1)) ≤ ψ (A k)
    rw [hAsucc]
    exact (hS k).2.2.1
  obtain ⟨K0, hK0⟩ : ∃ K0, ∀ k, ψ (A K0) ≤ ψ (A k) := by
    obtain ⟨y, ⟨K0, rfl⟩, hy⟩ := WellFounded.has_min wellFounded_lt (Set.range fun k => ψ (A k))
      ⟨_, ⟨0, rfl⟩⟩
    exact ⟨K0, fun k => not_lt.mp (hy _ ⟨k, rfl⟩)⟩
  have hconst : ∀ k, K0 ≤ k → ψ (A k) = ψ (A K0) :=
    fun k hk => le_antisymm (hanti hk) (hK0 k)
  -- the segment index never decreases and reaches `K0 + 1`
  have hmono : Monotone (fun t => (loc t).1) := by
    refine monotone_nat_of_le_succ fun t => ?_
    show (loc t).1 ≤ (loc (t + 1)).1
    rw [hloc_succ]
    split_ifs <;> simp
  have hreach : ∀ k, ∃ t, k ≤ (loc t).1 := by
    intro k
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      -- after at most the length of the current segment, the index grows
      by_contra hno
      push Not at hno
      have hfix : ∀ s, (loc (t + s)).1 = (loc t).1 ∧ (loc (t + s)).2 = (loc t).2 + s := by
        intro s
        induction s with
        | zero => simp
        | succ s ihs =>
          have hlt := hno (t + s + 1)
          have hnext := hloc_succ (t + s)
          rw [show t + (s + 1) = t + s + 1 by omega]
          split_ifs at hnext with h
          · rw [hnext, ihs.1, ihs.2]; exact ⟨rfl, by omega⟩
          · exfalso
            rw [hnext] at hlt
            have := ihs.1
            simp only at hlt
            omega
      have h1 := (hrun (t + (seg (A (loc t).1)).2)).1
      rw [(hfix _).1, (hfix _).2] at h1
      omega
  obtain ⟨T0, hT0⟩ := hreach (K0 + 1)
  refine hng ?_
  -- unwind: `Good` of the start
  refine ⟨Pol, Or.inr ⟨v (ψ (A K0)), T0, fun t ht i hi => ?_⟩⟩
  have hk : K0 + 1 ≤ (loc t).1 := le_trans hT0 (hmono ht)
  obtain ⟨_, heq⟩ := hrun t
  rw [heq] at hi
  rcases Nat.eq_zero_or_pos (loc t).2 with h0 | hpos
  · -- the first round of a segment is the last round of the previous one
    obtain ⟨k, hk'⟩ : ∃ k, (loc t).1 = k + 1 := ⟨(loc t).1 - 1, by omega⟩
    rw [h0, hk'] at hi
    have hseg := (hS k).2.2.2 (seg (A k)).2 (hS k).1 le_rfl i
    rw [← hAsucc, hconst (k + 1) (by omega)] at hseg
    exact hseg hi
  · have hseg := (hS (loc t).1).2.2.2 (loc t).2 hpos (le_of_lt (hrun t).1) i
    rw [← hAsucc, hconst ((loc t).1 + 1) (by omega)] at hseg
    exact hseg hi

/-- **The core of the adversary argument**: for every program of two robots there is a square
grid of side `N ≥ 5` on which every configuration with the two robots within distance `5` is
good. -/
theorem pairCoreNear_proof (alg : model_grid_fsync_perpetual.Algo) (h2 : alg.1.team = 2) :
    ∃ N, 5 ≤ N ∧ ∀ c : Cfg alg.1.program N N,
      (∃ i j, i ≠ j ∧
        mNorm (gAx (pos alg.1.program N N c j) - gAx (pos alg.1.program N N c i)) ≤ 5) →
        Good alg.1.program N N c := by
  obtain ⟨N, hN, Arr, ψ, v, hstart, hstep⟩ := pairArrivals alg h2
  refine ⟨N, hN, fun c hc => ?_⟩
  rcases hstart c hc with hg | ⟨π, t, ht⟩
  · exact hg
  · exact good_of_reach _ _ _ c π t (good_of_potential _ _ _ Arr ψ v hstep _ ht)

end MobilityMatters.Survey.ExplorationLuminous.GridRauchLower
