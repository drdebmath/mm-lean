module

public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.ArrivalDefs
public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.PairInterior
public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.ArrivalStart

@[expose] public section

/-!
# Steps from the corner boxes (subtask of hub task 160)

[Rauch2021Chirality] Lemma 7 (p. 103) made rigorous for `model_grid_fsync_perpetual`.  From a
corner box (potential `Cb`) the adversary wins or plays a segment to an arrival of potential `Cb`
(`SegOK`, `ArrivalDefs.lean`), keeping the node `(Cb + 2, Cb + 2)` empty.

**Proof.**  In a corner box both coordinates of both robots are within `Cs + 5` of a wall
(`corner_near`); a robot moves at most one step per round (`corner_drift`).  Play one round with a
fixed frame (configuration `c1`).  If `c1` is in a corner box or in the band, stop (`t = 1`); if
its robots are at distance `6` or more, `good_far` wins.  Otherwise both robots are more than
`R ≥ M` from every wall, and `interior_glider` (`PairInterior.lean`) gives `Good` or a glider from
round `t0 ≤ M`; follow it to the first round `s ≥ t0` at which a robot is within `R` of a wall (as
in `arrivalStart`, using `shift_off_grid`): the robots are adjacent there (`InBand`).  Up to `t0`
both coordinates stay within `L = Cs + M + 7` of a wall; from `t0` on the robots are on the line of
direction `e` through their position at `t0`, so the coordinate across `e` stays within `L`; at
`s > t0` the robot that reached the band did so along `e`, so robot `i0` has offset at most `L`.
With `L + Cs ≤ Cb` the final potential is `Cb` (`psiA_eq_of`), and the node `(Cb + 2, Cb + 2)`
is avoided since every robot keeps a coordinate within `L < Cb + 2` of a wall and
`N ≥ Cb + L + 4` (`segOK_of_near`).  Constants: `R0 = M`, `Cs0 = R`, `Cb0 = 2 Cs + M + 20`,
`N0 = 2 Cb + 2 M + 40`.  The facts of `ArrivalDefs.lean` (#161) are not used: the potential is
unfolded directly, so the result does not depend on that subtask's proofs.

| source | Lean name | status |
|---|---|---|
| [Rauch2021Chirality] Lemma 7, p. 103 (corner boxes) | `arrivalCornerStep` | PROVED |
| corner boxes and one-step drift | `corner_near`, `corner_drift`, `NearC`, `nearC_mono`, `nearC_close`, `coord_close`, `lineOff_le_of` | PROVED |
| potential `Cb` and the segment from a corner box | `psiA_eq_of`, `segOK_of_near` | PROVED |
| a glider keeps the coordinate across its direction | `line_fix` | PROVED |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridRauchLower

open MobilityMatters.Assemble.GridEgo
open MobilityMatters.Survey.ExplorationLuminous.Models

/-- A coordinate `x` within `L` of one of the two walls across it. -/
def NearC (N L x : ℕ) : Prop := x ≤ L ∨ N ≤ x + L + 1

/-- `NearC` is monotone in the bound: a coordinate within `L` of a wall is within every `L' ≥ L` of
a wall.  Used in `arrivalCornerStep` to bring its bounds to a common value. -/
theorem nearC_mono {N L L' x : ℕ} (h : NearC N L x) (hL : L ≤ L') : NearC N L' x := by
  unfold NearC at *; omega

/-- If the coordinate `x` is within `L` of a wall and `y` differs from `x` by at most `e`, then `y`
is within `L + e` of a wall.  Used in `corner_near` and `arrivalCornerStep`. -/
theorem nearC_close {N L e x y : ℕ} (h : NearC N L x) (hxy : ((y : ℤ) - x).natAbs ≤ e) :
    NearC N (L + e) y := by
  unfold NearC at *
  rcases Int.natAbs_eq ((y : ℤ) - x) with h1 | h1 <;> omega

/-- If the difference of the nodes `u` and `v` has `mNorm` (sum of the absolute coordinates) at most
`e`, then each of their two coordinates differs by at most `e`.  Used in `corner_near` and
`arrivalCornerStep`, where it supplies the hypothesis of `nearC_close`. -/
theorem coord_close {N : ℕ} {u v : Fin N × Fin N} {e : ℕ} (h : mNorm (gAx v - gAx u) ≤ e) :
    ((v.1.val : ℤ) - u.1.val).natAbs ≤ e ∧ ((v.2.val : ℤ) - u.2.val).natAbs ≤ e := by
  unfold mNorm at h
  rw [gAx_sub_fst, gAx_sub_snd] at h
  omega

/-- A robot moves at most one step per round. -/
theorem corner_drift {col K : ℕ} (p : EgoProgram col K) (N : ℕ)
    (π : ℕ → Cfg p N N → Fin p.robots → GFrame) (c : Cfg p N N) (i : Fin p.robots) :
    ∀ s, mNorm (gAx (pos p N N (polConf p N N π c s) i) - gAx (pos p N N c i)) ≤ s := by
  intro s
  induction s with
  | zero =>
    show mNorm (gAx (pos p N N c i) - gAx (pos p N N c i)) ≤ 0
    rw [sub_self, mNorm_zero]
  | succ s ih =>
    rw [polConf_succ_pos]
    rcases dest_cases p N N (polConf p N N π c s) i (π s (polConf p N N π c s) i) with h | h
    · rw [h]; omega
    · calc mNorm (gAx (dest p N N (polConf p N N π c s) i (π s (polConf p N N π c s) i)) -
            gAx (pos p N N c i))
          = mNorm ((gAx (dest p N N (polConf p N N π c s) i (π s (polConf p N N π c s) i)) -
              gAx (pos p N N (polConf p N N π c s) i)) +
              (gAx (pos p N N (polConf p N N π c s) i) - gAx (pos p N N c i))) := by
            congr 1; abel
        _ ≤ _ := mNorm_add_le _ _
        _ ≤ s + 1 := by rw [h]; omega

/-- In a corner box both coordinates of every robot are within `Cs + 5` of a wall. -/
theorem corner_near {col K : ℕ} (p : EgoProgram col K) (hr : p.robots = 2) (N Cs : ℕ)
    (d : Cfg p N N) (hd : InCorner p N Cs d) :
    ∀ m, NearC N (Cs + 5) (pos p N N d m).1.val ∧ NearC N (Cs + 5) (pos p N N d m).2.val := by
  obtain ⟨⟨i, j, hij, hd5⟩, k, hkx, hky⟩ := hd
  have hall : ∀ x : Fin p.robots, x = i ∨ x = j := by
    intro x
    by_contra hx
    push Not at hx
    have h1 := Fin.val_ne_of_ne hx.1
    have h2 := Fin.val_ne_of_ne hx.2
    have h3 := Fin.val_ne_of_ne hij
    have := x.isLt; have := i.isLt; have := j.isLt
    omega
  intro m
  have hmk : mNorm (gAx (pos p N N d m) - gAx (pos p N N d k)) ≤ 5 := by
    rcases hall m with rfl | rfl <;> rcases hall k with rfl | rfl
    · rw [sub_self, mNorm_zero]; omega
    · rw [mNorm_sub_comm]; exact hd5
    · exact hd5
    · rw [sub_self, mNorm_zero]; omega
  obtain ⟨h1, h2⟩ := coord_close hmk
  exact ⟨nearC_close hkx h1, nearC_close hky h2⟩

/-- If both coordinates of the node `u` are within `L` of a wall, its offset `lineOff N u` is at most
`L`.  Used in `arrivalCornerStep` to bound the offset of robot `i0` at the end of the segment. -/
theorem lineOff_le_of {N L : ℕ} {u : Fin N × Fin N} (h1 : NearC N L u.1.val)
    (h2 : NearC N L u.2.val) : lineOff N u ≤ L := by
  unfold NearC at h1 h2
  unfold lineOff
  have := u.1.isLt; have := u.2.isLt
  omega

/-- An arrival whose robot `i0` has offset at most `L` has potential `Cb` once `L + Cs ≤ Cb`. -/
theorem psiA_eq_of {col K : ℕ} (p : EgoProgram col K) (N R Cs Cb L : ℕ) (i0 : Fin p.robots)
    (c : Cfg p N N) (hL : L + Cs ≤ Cb) (hl : lineOff N (pos p N N c i0) ≤ L) :
    psiA p N R Cs Cb i0 c = Cb := by
  classical
  unfold psiA
  split_ifs <;> omega

/-- A segment from a corner box whose robots keep a coordinate within `L` of a wall. -/
theorem segOK_of_near {col K : ℕ} (p : EgoProgram col K) (N R Cs Cb L : ℕ) (i0 : Fin p.robots)
    (d : Cfg p N N) (π : ℕ → Cfg p N N → Fin p.robots → GFrame) (t : ℕ)
    (hd : InCorner p N Cs d) (ht : 0 < t)
    (hfin : InBand p N R (polConf p N N π d t) ∨ InCorner p N Cs (polConf p N N π d t))
    (hl : lineOff N (pos p N N (polConf p N N π d t) i0) ≤ L)
    (hL : L + Cs ≤ Cb) (hN : Cb + L + 4 ≤ N)
    (hav : ∀ s, 0 < s → s ≤ t → ∀ i, NearC N L (pos p N N (polConf p N N π d s) i).1.val ∨
      NearC N L (pos p N N (polConf p N N π d s) i).2.val) :
    SegOK p N R Cs Cb i0 d π t := by
  have hψ := psiA_eq_of p N R Cs Cb L i0 _ hL hl
  refine ⟨ht, hfin, ?_, ?_⟩
  · rw [hψ]
    classical
    unfold psiA
    simp only [hd, ↓reduceIte, le_refl]
  · intro s hs hst i
    rw [hψ]
    have hD : diagM Cb Cb = Cb + 2 := by unfold diagM; split_ifs with h <;> omega
    rw [hD]
    have := hav s hs hst i
    unfold NearC at this
    omega

/-- Points of a line of direction `e` share the coordinate across `e`. -/
theorem line_fix {N : ℕ} {u v : Fin N × Fin N} {e : ℤ × ℤ} {w : ℤ}
    (h : gAx v = gAx u + w • e) :
    (e.1 = 0 → v.1.val = u.1.val) ∧ (e.2 = 0 → v.2.val = u.2.val) := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [gAx, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  constructor
  · intro h0; rw [h0, mul_zero, add_zero] at h1; exact_mod_cast h1
  · intro h0; rw [h0, mul_zero, add_zero] at h2; exact_mod_cast h2

/-- **Corner step**: from a corner box, the adversary wins or plays a segment of positive length
to an arrival of potential not larger, keeping the diagonal node of the final potential empty.  For
every large enough `R`, then `Cs`, then `Cb`, then `N`. -/
theorem arrivalCornerStep (alg : model_grid_fsync_perpetual.Algo) (h2 : alg.1.team = 2) :
    ∃ R0, ∀ R, R0 ≤ R → ∃ Cs0, ∀ Cs, Cs0 ≤ Cs → ∃ Cb0, ∀ Cb, Cb0 ≤ Cb → ∃ N0, ∀ N, N0 ≤ N →
      ∀ (i0 : Fin alg.1.program.robots) (d : Cfg alg.1.program N N),
        InCorner alg.1.program N Cs d →
        Good alg.1.program N N d ∨ ∃ π t, SegOK alg.1.program N R Cs Cb i0 d π t := by
  classical
  have hr2 : alg.1.program.robots = 2 := h2
  obtain ⟨M, hM2, hG⟩ := interior_glider alg h2
  refine ⟨M, fun R hR => ⟨R, fun Cs hCs => ⟨2 * Cs + M + 20, fun Cb hCb =>
    ⟨2 * Cb + 2 * M + 40, fun N hN i0 d hd => ?_⟩⟩⟩⟩
  have hL : (Cs + M + 7) + Cs ≤ Cb := by omega
  have hLN : Cb + (Cs + M + 7) + 4 ≤ N := by omega
  have hd5 := corner_near alg.1.program hr2 N Cs d hd
  have hnr : ∀ (π : ℕ → Cfg alg.1.program N N → Fin alg.1.program.robots → GFrame) s i,
      NearC N (Cs + 5 + s) (pos alg.1.program N N (polConf alg.1.program N N π d s) i).1.val ∧
      NearC N (Cs + 5 + s) (pos alg.1.program N N (polConf alg.1.program N N π d s) i).2.val := by
    intro π s i
    obtain ⟨h1, h2⟩ := coord_close (corner_drift alg.1.program N π d i s)
    exact ⟨nearC_close (hd5 i).1 h1, nearC_close (hd5 i).2 h2⟩
  let π0 : ℕ → Cfg alg.1.program N N → Fin alg.1.program.robots → GFrame := fun _ _ _ => ⟨0, false⟩
  have hav1 : ∀ s, 0 < s → s ≤ 1 → ∀ i,
      NearC N (Cs + M + 7) (pos alg.1.program N N (polConf alg.1.program N N π0 d s) i).1.val ∨
      NearC N (Cs + M + 7) (pos alg.1.program N N (polConf alg.1.program N N π0 d s) i).2.val :=
    fun s _ hs1 i => Or.inl (nearC_mono (hnr π0 s i).1 (by omega))
  have hl1 : lineOff N (pos alg.1.program N N (polConf alg.1.program N N π0 d 1) i0) ≤ Cs + M + 7 :=
    lineOff_le_of (nearC_mono (hnr π0 1 i0).1 (by omega)) (nearC_mono (hnr π0 1 i0).2 (by omega))
  -- round 1 in a corner box
  by_cases hA : InCorner alg.1.program N Cs (polConf alg.1.program N N π0 d 1)
  · exact Or.inr ⟨π0, 1, segOK_of_near _ N R Cs Cb _ i0 d π0 1 hd (by omega) (Or.inr hA) hl1 hL
      hLN hav1⟩
  -- round 1 far apart
  by_cases hB : NearPair alg.1.program N (polConf alg.1.program N N π0 d 1)
  swap
  · left
    refine good_of_reach _ N N d π0 1 (good_far _ N N _ (by omega) (by omega) (by omega) ?_)
    intro i j hij
    by_contra h
    exact hB ⟨i, j, hij, by omega⟩
  -- round 1 in the band
  by_cases hC : InBand alg.1.program N R (polConf alg.1.program N N π0 d 1)
  · exact Or.inr ⟨π0, 1, segOK_of_near _ N R Cs Cb _ i0 d π0 1 hd (by omega) (Or.inl hC) hl1 hL
      hLN hav1⟩
  -- round 1 in the interior: the glider
  set c1 := polConf alg.1.program N N π0 d 1 with hc1
  have hdeep : ∀ i, DeepIn N M (pos alg.1.program N N c1 i) := by
    intro i
    have : ¬ (NearX N R (pos alg.1.program N N c1 i) ∨ NearY N R (pos alg.1.program N N c1 i)) :=
      fun h => hC ⟨hB, i, h⟩
    unfold NearX NearY at this
    unfold DeepIn
    omega
  rcases hG N c1 hdeep hB with hgood | ⟨π, t0, q, e, k, hq, htq, he, hk, hadj, hdir, hper⟩
  · exact Or.inl (good_of_reach _ N N d π0 1 hgood)
  right
  set Pi1 := concatPol alg.1.program N N π0 π 1 with hPi1def
  have hPi1 : ∀ s, polConf alg.1.program N N Pi1 d (1 + s) = polConf alg.1.program N N π c1 s :=
    polConf_concat_add alg.1.program N N π0 π 1 d
  -- the first round from `t0` on at which some robot is within `R` of a wall
  have hex : ∃ s, t0 ≤ s ∧ ∃ i, NearX N R (pos alg.1.program N N (polConf alg.1.program N N π c1 s) i) ∨
      NearY N R (pos alg.1.program N N (polConf alg.1.program N N π c1 s) i) := by
    by_contra hno
    push Not at hno
    have hall : ∀ s, t0 ≤ s → s < t0 + N * q + 0 →
        ∀ i, DeepIn N 1 (pos alg.1.program N N (polConf alg.1.program N N π c1 s) i) := by
      intro s hs _ i
      have := hno s hs i
      unfold NearX NearY at this
      unfold DeepIn
      omega
    have hi := (hper N 0 hq hall ⟨0, by omega⟩).1
    exact shift_off_grid _ _ e he k hk hi
  obtain ⟨s, hs, hsmin⟩ : ∃ s, (t0 ≤ s ∧ ∃ i,
      NearX N R (pos alg.1.program N N (polConf alg.1.program N N π c1 s) i) ∨
      NearY N R (pos alg.1.program N N (polConf alg.1.program N N π c1 s) i)) ∧
      ∀ s', s' < s → ¬ (t0 ≤ s' ∧ ∃ i,
        NearX N R (pos alg.1.program N N (polConf alg.1.program N N π c1 s') i) ∨
        NearY N R (pos alg.1.program N N (polConf alg.1.program N N π c1 s') i)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s' h => Nat.find_min hex h⟩
  have hmin : ∀ s', t0 ≤ s' → s' < s →
      ∀ i, DeepIn N 1 (pos alg.1.program N N (polConf alg.1.program N N π c1 s') i) := by
    intro s' h0 h1 i
    have hn := hsmin s' h1
    push Not at hn
    have := hn h0 i
    unfold NearX NearY at this
    unfold DeepIn
    omega
  -- from `t0` to `s` the robots are on the line of direction `e` through `u0`
  let j0 : Fin alg.1.program.robots := ⟨0, by omega⟩
  have hline : ∀ s', t0 ≤ s' → s' ≤ s → ∀ i, ∃ w : ℤ,
      gAx (pos alg.1.program N N (polConf alg.1.program N N π c1 s') i) =
        gAx (pos alg.1.program N N (polConf alg.1.program N N π c1 t0) j0) + w • e := by
    intro s' h0 h1 i
    obtain ⟨n, r, hr, hsd⟩ : ∃ n r, r < q ∧ s' = t0 + n * q + r := by
      refine ⟨(s' - t0) / q, (s' - t0) % q, Nat.mod_lt _ hq, ?_⟩
      have := Nat.div_add_mod (s' - t0) q
      rw [mul_comm] at this
      omega
    subst hsd
    have hshift := hper n r hr (fun s'' a b => hmin s'' a (by omega))
    obtain ⟨z, hz⟩ := hdir r hr.le i j0
    refine ⟨z + n * k, ?_⟩
    rw [(hshift i).1, add_smul, ← hz]
    abel
  -- the robots stay near the corner walls until `t0`
  have hnearS : ∀ s', s' ≤ t0 → ∀ i,
      NearC N (Cs + M + 7) (pos alg.1.program N N (polConf alg.1.program N N π c1 s') i).1.val ∧
      NearC N (Cs + M + 7) (pos alg.1.program N N (polConf alg.1.program N N π c1 s') i).2.val := by
    intro s' hs' i
    have h := hnr Pi1 (1 + s') i
    rw [hPi1] at h
    exact ⟨nearC_mono h.1 (by omega), nearC_mono h.2 (by omega)⟩
  have hone : ∀ s', s' ≤ s → ∀ i,
      NearC N (Cs + M + 7) (pos alg.1.program N N (polConf alg.1.program N N π c1 s') i).1.val ∨
      NearC N (Cs + M + 7) (pos alg.1.program N N (polConf alg.1.program N N π c1 s') i).2.val := by
    intro s' hs' i
    by_cases h0 : s' ≤ t0
    · exact Or.inl (hnearS s' h0 i).1
    obtain ⟨w, hw⟩ := hline s' (by omega) hs' i
    have hf := line_fix hw
    have hu := hnearS t0 le_rfl j0
    rcases mNorm_eq_one he with ⟨he1, _⟩ | ⟨he2, _⟩
    · left; rw [hf.1 he1]; exact hu.1
    · right; rw [hf.2 he2]; exact hu.2
  -- the robots are adjacent at round `s`
  have hadjs : ∀ i j, mNorm (gAx (pos alg.1.program N N (polConf alg.1.program N N π c1 s) j) -
      gAx (pos alg.1.program N N (polConf alg.1.program N N π c1 s) i)) ≤ 1 := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [sub_self, mNorm_zero]; omega
    obtain ⟨n, r, hr, hsd⟩ : ∃ n r, r < q ∧ s = t0 + n * q + r := by
      refine ⟨(s - t0) / q, (s - t0) % q, Nat.mod_lt _ hq, ?_⟩
      have := Nat.div_add_mod (s - t0) q
      rw [mul_comm] at this
      omega
    have hshift := hper n r hr (by rw [← hsd]; exact hmin)
    rw [hsd, (hshift i).1, (hshift j).1]
    have := hadj r hr.le i j hij
    have e2 : gAx (pos alg.1.program N N (polConf alg.1.program N N π c1 (t0 + r)) j) +
          ((n : ℤ) * k) • e -
        (gAx (pos alg.1.program N N (polConf alg.1.program N N π c1 (t0 + r)) i) +
          ((n : ℤ) * k) • e) =
        gAx (pos alg.1.program N N (polConf alg.1.program N N π c1 (t0 + r)) j) -
        gAx (pos alg.1.program N N (polConf alg.1.program N N π c1 (t0 + r)) i) := by abel
    rw [e2, this]
  have hband : InBand alg.1.program N R (polConf alg.1.program N N π c1 s) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp,
      le_trans (hadjs ⟨0, by omega⟩ ⟨1, by omega⟩) (by omega)⟩, hs.2⟩
  -- the offset of robot `i0` at round `s`
  have hlfin : lineOff N (pos alg.1.program N N (polConf alg.1.program N N π c1 s) i0) ≤
      Cs + M + 7 := by
    by_cases h0 : s ≤ t0
    · exact lineOff_le_of (hnearS s h0 i0).1 (hnearS s h0 i0).2
    obtain ⟨m, hm⟩ := hs.2
    have hprev := hsmin (s - 1) (by omega)
    push Not at hprev
    have hpm := hprev (by omega) m
    obtain ⟨w1, hw1⟩ := hline s (by omega) le_rfl m
    obtain ⟨w2, hw2⟩ := hline (s - 1) (by omega) (by omega) m
    obtain ⟨w3, hw3⟩ := hline s (by omega) le_rfl i0
    have hu := hnearS t0 le_rfl j0
    obtain ⟨c1x, c1y⟩ := coord_close (hadjs m i0)
    unfold NearX NearY at hm hpm
    rcases mNorm_eq_one he with ⟨he1, _⟩ | ⟨he2, _⟩
    · have e1 := (line_fix hw1).1 he1
      have e2 := (line_fix hw2).1 he1
      have e3 := (line_fix hw3).1 he1
      have hy : NearC N (R + 1) (pos alg.1.program N N (polConf alg.1.program N N π c1 s) i0).2.val :=
        nearC_close (x := (pos alg.1.program N N (polConf alg.1.program N N π c1 s) m).2.val)
          (by unfold NearC; omega) c1y
      refine lineOff_le_of ?_ (nearC_mono hy (by omega))
      rw [e3]; exact hu.1
    · have e1 := (line_fix hw1).2 he2
      have e2 := (line_fix hw2).2 he2
      have e3 := (line_fix hw3).2 he2
      have hx : NearC N (R + 1) (pos alg.1.program N N (polConf alg.1.program N N π c1 s) i0).1.val :=
        nearC_close (x := (pos alg.1.program N N (polConf alg.1.program N N π c1 s) m).1.val)
          (by unfold NearC; omega) c1x
      refine lineOff_le_of (nearC_mono hx (by omega)) ?_
      rw [e3]; exact hu.2
  refine ⟨Pi1, 1 + s, segOK_of_near _ N R Cs Cb _ i0 d Pi1 (1 + s) hd (by omega)
    (by rw [hPi1]; exact Or.inl hband) (by rw [hPi1]; exact hlfin) hL hLN ?_⟩
  intro s'' h0 h1 i
  obtain ⟨s', rfl⟩ : ∃ s', s'' = 1 + s' := ⟨s'' - 1, by omega⟩
  rw [hPi1]
  exact hone s' (by omega) i


end MobilityMatters.Survey.ExplorationLuminous.GridRauchLower
