module

public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.ArrivalDefs
public import MobilityMatters.Survey.ExplorationLuminous.Shared.DupShiftOffGrid
public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.PairInterior

@[expose] public section

/-!
# Interior pairs reach the band (subtask of hub task 160)

[Rauch2021Chirality] Lemmas 1-2 and the start of Theorem 1 (pp. 101-103) for
`model_grid_fsync_perpetual`: two robots near each other and more than `R` from every wall either
lose (`Good`) or, under `interior_glider` (`PairInterior.lean`), glide along an axis until one of
them is within `R` of a wall, still adjacent (`InBand`, `ArrivalDefs.lean`).

**Proof.** `R0 = M` from `interior_glider`; off the band every coordinate is in `(R, N - 1 - R)`,
so both robots are `DeepIn N M`.  In the glider case take the first round `s ≥ t0` at which some
robot is within `R` of a wall: it exists, since otherwise the glider formula holds for `N` periods
and moves a robot by `N * k ≠ 0` steps along an axis (`shift_off_grid`); before `s` every
coordinate is in `[1, N - 2]`, so at `s` both robots are translated by the same vector from round
`t0 + r` and are still adjacent.  `N0 = 0`: no bound on `N` is needed.  The sibling lemmas of
`ArrivalDefs.lean` are not used.

| source | Lean name | status |
|---|---|---|
| [Rauch2021Chirality] Lemmas 1-2 and Theorem 1, pp. 101-103 (interior pair reaches a wall) | `arrivalStart` | PROVED |
| a glider leaves the grid within `N` periods | `shift_off_grid` | PROVED |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridRauchLower

open MobilityMatters.Assemble.GridEgo
open MobilityMatters.Survey.ExplorationLuminous.Models

/-- A translation by `N * k` steps along a unit direction leaves the `N × N` grid. -/
theorem shift_off_grid {N : ℕ} (u v : Fin N × Fin N) (e : ℤ × ℤ) (he : mNorm e = 1) (k : ℤ)
    (hk : k ≠ 0) (h : gAx v = gAx u + ((N : ℤ) * k) • e) : False :=
  shift_off_grid_shared u v e he k hk h

/-- **Start**: from near robots off the band, the adversary wins or reaches the band.  For every
large enough band `R` and grid side `N`. -/
theorem arrivalStart (alg : model_grid_fsync_perpetual.Algo) (h2 : alg.1.team = 2) :
    ∃ R0, ∀ R, R0 ≤ R → ∃ N0, ∀ N, N0 ≤ N → ∀ c : Cfg alg.1.program N N,
      NearPair alg.1.program N c → ¬ InBand alg.1.program N R c →
      Good alg.1.program N N c ∨ ∃ π t, InBand alg.1.program N R (polConf alg.1.program N N π c t) := by
  classical
  have hr2 : alg.1.program.robots = 2 := h2
  obtain ⟨M, hM2, hG⟩ := interior_glider alg h2
  refine ⟨M, fun R hR => ⟨0, fun N _ c hnear hband => ?_⟩⟩
  have hoff : ∀ i, ¬ (NearX N R (pos alg.1.program N N c i) ∨ NearY N R (pos alg.1.program N N c i)) :=
    fun i hi => hband ⟨hnear, i, hi⟩
  have hdeep : ∀ i, DeepIn N M (pos alg.1.program N N c i) := by
    intro i
    have := hoff i
    unfold NearX NearY at this
    unfold DeepIn
    omega
  rcases hG N c hdeep hnear with hgood | ⟨π, t0, q, e, k, hq, _, he, hk, hadj, _, hper⟩
  · exact Or.inl hgood
  right
  refine ⟨π, ?_⟩
  -- the first round from `t0` on at which some robot is within `R` of a wall
  have hex : ∃ s, t0 ≤ s ∧ ∃ i, NearX N R (pos alg.1.program N N (polConf alg.1.program N N π c s) i) ∨
      NearY N R (pos alg.1.program N N (polConf alg.1.program N N π c s) i) := by
    by_contra hno
    push Not at hno
    have hall : ∀ s, t0 ≤ s → s < t0 + N * q + 0 →
        ∀ i, DeepIn N 1 (pos alg.1.program N N (polConf alg.1.program N N π c s) i) := by
      intro s hs _ i
      have := hno s hs i
      unfold NearX NearY at this
      unfold DeepIn
      omega
    have hi := (hper N 0 hq hall ⟨0, by omega⟩).1
    exact shift_off_grid _ _ e he k hk hi
  let s := Nat.find hex
  have hs := Nat.find_spec hex
  have hmin : ∀ s', t0 ≤ s' → s' < s →
      ∀ i, DeepIn N 1 (pos alg.1.program N N (polConf alg.1.program N N π c s') i) := by
    intro s' h0 h1 i
    have hn := Nat.find_min hex h1
    push Not at hn
    have := hn h0 i
    unfold NearX NearY at this
    unfold DeepIn
    omega
  refine ⟨s, ⟨?_, hs.2⟩⟩
  -- the pair is still adjacent at round `s`
  have hst : t0 ≤ s := hs.1
  obtain ⟨n, r, hr, hsd⟩ : ∃ n r, r < q ∧ s = t0 + n * q + r := by
    refine ⟨(s - t0) / q, (s - t0) % q, Nat.mod_lt _ hq, ?_⟩
    have := Nat.div_add_mod (s - t0) q
    rw [mul_comm] at this
    omega
  have hshift := hper n r hr (by rw [← hsd]; exact hmin)
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, ?_⟩
  rw [hsd, (hshift _).1, (hshift _).1]
  have := hadj r hr.le ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
  have e2 : gAx (pos alg.1.program N N (polConf alg.1.program N N π c (t0 + r)) ⟨1, by omega⟩) +
        ((n : ℤ) * k) • e -
      (gAx (pos alg.1.program N N (polConf alg.1.program N N π c (t0 + r)) ⟨0, by omega⟩) +
        ((n : ℤ) * k) • e) =
      gAx (pos alg.1.program N N (polConf alg.1.program N N π c (t0 + r)) ⟨1, by omega⟩) -
      gAx (pos alg.1.program N N (polConf alg.1.program N N π c (t0 + r)) ⟨0, by omega⟩) := by abel
  rw [e2, this]
  norm_num

end MobilityMatters.Survey.ExplorationLuminous.GridRauchLower
