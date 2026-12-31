module

public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.ArrivalDefs
public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.PairInterior
public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.PairMirror
public import MobilityMatters.Survey.ExplorationLuminous.GridRauchLower.ArrivalWallRun

@[expose] public section

/-!
# Steps from the band: the walls (subtask of hub task 160)

[Rauch2021Chirality] Lemmas 3-6 (pp. 101-102) made rigorous for `model_grid_fsync_perpetual`.
From a configuration in the band of a wall `W` and outside the corner boxes, the adversary wins or
plays a segment to an arrival of potential not larger (`SegOK`, `ArrivalDefs.lean`), keeping the
diagonal node of the final potential empty.  At a symmetric arrival (`SymArr`) the side is chosen by
the mirror lookahead (`polConf_iso`, `PairMirror.lean`), so the offset of the next line does not
grow; elsewhere the potential has the slack `Cs`.

**Proof.**  The run itself comes from `wallRun` (`ArrivalWallRun.lean`, subtask #165: band shape
periodicity and exits as gliders): `Good`, or a run to a corner box with the robots within `R + D`
of `W` (`segOK_corner`: potential `Cb`, the node `(Cb + 2, Cb + 2)` is farther from every wall), or
a run to a symmetric arrival on a line `lc = xf` perpendicular to `W`, at most `D` along `W` from the
start.  `segOK_line` turns the last outcome into `SegOK` when the offset of the line is at most the
potential: the diagonal node differs from the final potential by `2` or more (`diagM_sep`), and the
far coordinate `N - 1 - xf` is above `Cb + 5`.  General start: the potential `lineOff + Cs` absorbs
the drift `D ≤ Cs`.  Symmetric start on the line `lc = a`: `d` is fixed by the reflection across
its line; if the run moves the line away from the nearer parallel wall, the reflected policy
(`mirror_run`, via `polConf_iso`; valid since the run stays within `D < a` of the line, away from
the parallel walls) moves it towards that wall (`symArr_mirror`), so the offset does not grow.
Constants: `Cs ≥ D + R + 2`, `Cb ≥ Cs + R + D + 10`, `N ≥ N1 + 2 Cb + R + D + 20`.

| source | Lean name | status |
|---|---|---|
| [Rauch2021Chirality] Lemmas 3-6, pp. 101-102 (band dynamics, adversary's choice of side) | `arrivalWallStep` | PROVED (uses `wallRun` #165, ArrivalDefs facts #161, `polConf_iso` #158, all proved) |
| segment to a corner box; to a symmetric arrival | `segOK_corner`, `segOK_line` | PROVED |
| Lemma 6 (p. 102): the adversary's choice of side by the mirror lookahead | `mirror_run`, `symArr_mirror` | PROVED |
| orientation helpers | `acr`, `nearW_iff`, `lc_lt`, `acr_lt`, `lineOff_ge_lc`, `lineOff_le`, `mNorm_lc`, `pos_eq_of` | PROVED |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridRauchLower

open MobilityMatters.Assemble.GridEgo
open MobilityMatters.Survey.ExplorationLuminous.Models

/-- The coordinate of `u` across the walls of orientation `b` (its distance coordinate to them). -/
def acr {N : ℕ} (b : Bool) (u : Fin N × Fin N) : ℕ := if b then u.2.val else u.1.val

/-- `NearW` read on the coordinate `acr`: the node `u` is within distance `r` of a wall of
orientation `b` exactly when `acr b u ≤ r` or `N ≤ acr b u + r + 1`.  Used in `lineOff_le`,
`segOK_corner`, `segOK_line` and `arrivalWallStep`. -/
theorem nearW_iff (N r : ℕ) (b : Bool) (u : Fin N × Fin N) :
    NearW N r b u ↔ (acr b u ≤ r ∨ N ≤ acr b u + r + 1) := by
  cases b <;> rfl

/-- The coordinate `lc b u` of a node of the `N × N` grid along the walls of orientation `b` is
less than `N`.  Used in `lineOff_le`, `segOK_line` and `arrivalWallStep`. -/
theorem lc_lt {N : ℕ} (b : Bool) (u : Fin N × Fin N) : lc b u < N := by
  cases b
  · exact u.2.isLt
  · exact u.1.isLt

/-- The coordinate `acr b u` of a node of the `N × N` grid across the walls of orientation `b` is
less than `N`.  Used in `lineOff_le`. -/
theorem acr_lt {N : ℕ} (b : Bool) (u : Fin N × Fin N) : acr b u < N := by
  cases b
  · exact u.1.isLt
  · exact u.2.isLt

/-- The offset of a node is at least its distance to the nearer wall across `lc`. -/
theorem lineOff_ge_lc {N : ℕ} (b : Bool) (u : Fin N × Fin N) :
    min (lc b u) (N - 1 - lc b u) ≤ lineOff N u := by
  cases b <;> simp [lc, lineOff]

/-- The offset of a node within `r` of a wall of orientation `b`. -/
theorem lineOff_le {N : ℕ} (b : Bool) (u : Fin N × Fin N) (r : ℕ) (h : NearW N r b u) :
    lineOff N u ≤ max (min (lc b u) (N - 1 - lc b u)) r := by
  rw [nearW_iff] at h
  have h1 := lc_lt b u
  have h2 := acr_lt b u
  cases b <;> simp only [lc, acr, lineOff, Bool.false_eq_true, ite_false, ite_true] at h h1 h2 ⊢ <;> omega

/-- For either orientation `b`, the `mNorm` of the difference of two nodes is the sum of the
absolute differences of their coordinates `lc b` (along the walls) and `acr b` (across them).
Used in `symArr_mirror`. -/
theorem mNorm_lc {N : ℕ} (b : Bool) (u v : Fin N × Fin N) :
    mNorm (gAx v - gAx u) = ((lc b v : ℤ) - lc b u).natAbs + ((acr b v : ℤ) - acr b u).natAbs := by
  cases b
  · simp [mNorm, gAx, lc, acr, add_comm]
  · simp [mNorm, gAx, lc, acr]

/-- Two nodes with the same coordinate `lc b` along the walls of orientation `b` and the same
coordinate `acr b` across them are equal.  Used in `symArr_mirror`. -/
theorem pos_eq_of {N : ℕ} (b : Bool) {u v : Fin N × Fin N} (h1 : lc b u = lc b v)
    (h2 : acr b u = acr b v) : u = v := by
  cases b
  · exact Prod.ext (Fin.ext h2) (Fin.ext h1)
  · exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- A segment ending in a corner box, with the robots near the wall throughout. -/
theorem segOK_corner {col K : ℕ} (p : EgoProgram col K) (N R Cs Cb D : ℕ) (i0 : Fin p.robots)
    (d : Cfg p N N)
    (π : ℕ → Cfg p N N → Fin p.robots → GFrame) (t : ℕ) (b : Bool)
    (hCb : R + D + 10 ≤ Cb) (hN : 2 * Cb + R + D + 20 ≤ N) (ht : 0 < t)
    (hc : InCorner p N Cs (polConf p N N π d t))
    (hav : ∀ s, 0 < s → s ≤ t → ∀ i, NearW N (R + D) b (pos p N N (polConf p N N π d s) i)) :
    SegOK p N R Cs Cb i0 d π t := by
  refine ⟨ht, Or.inr hc, ?_, ?_⟩
  · rw [psiA_corner p N R Cs Cb i0 _ hc]
    exact psiA_ge p N R Cs Cb i0 d
  · intro s hs hst i hxy
    rw [psiA_corner p N R Cs Cb i0 _ hc] at hxy
    have hb := diagM_bounds Cb Cb
    have h := (nearW_iff _ _ _ _).1 (hav s hs hst i)
    cases b <;> simp only [acr, Bool.false_eq_true, ite_false, ite_true] at h <;> omega

/-- A segment ending at a symmetric arrival on the line `lc = xf`, the robots near the wall or on
that line throughout, the line offset at most `Y`. -/
theorem segOK_line {col K : ℕ} (p : EgoProgram col K) (hr : p.robots = 2) (N R Cs Cb D : ℕ)
    (i0 : Fin p.robots) (d : Cfg p N N)
    (π : ℕ → Cfg p N N → Fin p.robots → GFrame) (t : ℕ) (b : Bool) (xf Y : ℕ)
    (_hRC : R ≤ Cs) (hCb : Cs + R + D + 10 ≤ Cb) (hN : 2 * Cb + R + D + 20 ≤ N) (ht : 0 < t)
    (hS : SymArr p N R (polConf p N N π d t))
    (hl : ∀ i, lc b (pos p N N (polConf p N N π d t) i) = xf ∧
      NearW N R b (pos p N N (polConf p N N π d t) i))
    (hav : ∀ s, 0 < s → s ≤ t → ∀ i,
      NearW N (R + D) b (pos p N N (polConf p N N π d s) i) ∨
        lc b (pos p N N (polConf p N N π d s) i) = xf)
    (hY : min xf (N - 1 - xf) ≤ Y) (hRY : R ≤ Y) (hψ : max Cb Y ≤ psiA p N R Cs Cb i0 d) :
    SegOK p N R Cs Cb i0 d π t := by
  classical
  have hxf : xf < N := (hl i0).1 ▸ lc_lt b _
  refine ⟨ht, Or.inl ⟨nearPair_of_adj p N _ ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
      (hS.1 _ _ (by simp)), ⟨0, by omega⟩, ?_⟩, ?_, ?_⟩
  · have h := (hl ⟨0, by omega⟩).2
    cases b
    · exact Or.inl h
    · exact Or.inr h
  · by_cases hc : InCorner p N Cs (polConf p N N π d t)
    · rw [psiA_corner p N R Cs Cb i0 _ hc]
      exact le_trans (le_max_left _ _) hψ
    · rw [psiA_sym p N R Cs Cb i0 _ hc hS]
      refine le_trans ?_ hψ
      have h := lineOff_le b _ R (hl i0).2
      rw [(hl i0).1] at h
      exact max_le_max le_rfl (by omega)
  · intro s hs hst i hxy
    generalize hyf : psiA p N R Cs Cb i0 (polConf p N N π d t) = yf at hxy
    have hb := diagM_bounds Cb yf
    have hsep := diagM_sep Cb yf
    rcases hav s hs hst i with h | h
    · have h := (nearW_iff _ _ _ _).1 h
      cases b <;> simp only [acr, Bool.false_eq_true, ite_false, ite_true] at h <;> omega
    · have hxd : xf = diagM Cb yf := by
        cases b <;> simp only [lc, Bool.false_eq_true, ite_false, ite_true] at h <;> omega
      by_cases hc : InCorner p N Cs (polConf p N N π d t)
      · rw [psiA_corner p N R Cs Cb i0 _ hc] at hyf
        subst hyf
        obtain ⟨-, k, hkx, hky⟩ := hc
        have hk := (hl k).1
        cases b <;> simp only [lc, Bool.false_eq_true, ite_false, ite_true] at hk
        · unfold NearY at hky; omega
        · unfold NearX at hkx; omega
      · rw [psiA_sym p N R Cs Cb i0 _ hc hS] at hyf
        have h1 := lineOff_le b _ R (hl i0).2
        have h2 := lineOff_ge_lc b (pos p N N (polConf p N N π d t) i0)
        rw [(hl i0).1] at h1 h2
        omega

/-- **The mirror run.**  If all robots of `d` are on the line `lc = a` and the run of `π` from `d`
stays within `D` of that line until round `t`, far enough from the parallel walls, then the
reflection across the line gives a run whose positions are the mirror images. -/
theorem mirror_run {col K : ℕ} (p : EgoProgram col K) (N : ℕ)
    (π : ℕ → Cfg p N N → Fin p.robots → GFrame) (d : Cfg p N N)
    (b : Bool) (a D t : ℕ) (hd : ∀ i, lc b (pos p N N d i) = a) (ha : D + 2 ≤ a ∧ a + D + 2 ≤ N)
    (hrg : ∀ s, s ≤ t → ∀ i, lc b (pos p N N (polConf p N N π d s) i) ≤ a + D ∧
      a ≤ lc b (pos p N N (polConf p N N π d s) i) + D) :
    ∃ π' : ℕ → Cfg p N N → Fin p.robots → GFrame, ∀ s, s ≤ t → ∀ i,
      lc b (pos p N N (polConf p N N π' d s) i) + lc b (pos p N N (polConf p N N π d s) i) = 2 * a ∧
        acr b (pos p N N (polConf p N N π' d s) i) = acr b (pos p N N (polConf p N N π d s) i) := by
  cases b
  · refine ⟨isoPol p N N false true π d, fun s hs i => ?_⟩
    have hiso := polConf_iso p N N π d d false true (0, (2 * a : ℤ)) t
      (fun i => ⟨by
        have := hd i
        simp only [lc, Bool.false_eq_true, ite_false] at this
        ext <;> (simp [isoV, gAx]; all_goals omega), rfl, rfl⟩)
      (fun s hs i v hv => by
        have h := hrg s hs.le i
        simp only [lc, Bool.false_eq_true, ite_false] at h
        obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := mNorm_le_one hv
        simp only [Prod.fst_sub, Prod.snd_sub, gAx] at h1 h2 h3 h4
        have := (pos p N N (polConf p N N π d s) i).1.isLt
        unfold InGrid isoV
        simp only [Bool.false_eq_true, ite_false, ite_true]
        constructor <;> intro <;> omega) s hs i
    have e1 := congrArg Prod.fst hiso.1
    have e2 := congrArg Prod.snd hiso.1
    simp only [isoV, gAx, Bool.false_eq_true, ite_false, ite_true] at e1 e2
    simp only [lc, acr, Bool.false_eq_true, ite_false]
    omega
  · refine ⟨isoPol p N N true false π d, fun s hs i => ?_⟩
    have hiso := polConf_iso p N N π d d true false ((2 * a : ℤ), 0) t
      (fun i => ⟨by
        have := hd i
        simp only [lc, ite_true] at this
        ext <;> (simp [isoV, gAx]; all_goals omega), rfl, rfl⟩)
      (fun s hs i v hv => by
        have h := hrg s hs.le i
        simp only [lc, ite_true] at h
        obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := mNorm_le_one hv
        simp only [Prod.fst_sub, Prod.snd_sub, gAx] at h1 h2 h3 h4
        have := (pos p N N (polConf p N N π d s) i).2.isLt
        unfold InGrid isoV
        simp only [Bool.false_eq_true, ite_false, ite_true]
        constructor <;> intro <;> omega) s hs i
    have e1 := congrArg Prod.fst hiso.1
    have e2 := congrArg Prod.snd hiso.1
    simp only [isoV, gAx, Bool.false_eq_true, ite_false, ite_true] at e1 e2
    simp only [lc, acr, ite_true]
    omega

/-- A symmetric arrival on the line `lc = xf` is carried by the mirror onto the line `lc = xf'`. -/
theorem symArr_mirror {col K : ℕ} (p : EgoProgram col K) (hr : p.robots = 2) (N R : ℕ)
    (c c' : Cfg p N N) (b : Bool) (xf xf' : ℕ)
    (hS : SymArr p N R c) (hl : ∀ i, lc b (pos p N N c i) = xf)
    (hl' : ∀ i, lc b (pos p N N c' i) = xf')
    (hacr : ∀ i, acr b (pos p N N c' i) = acr b (pos p N N c i)) : SymArr p N R c' := by
  have h01 : (⟨0, by omega⟩ : Fin p.robots) ≠ ⟨1, by omega⟩ := by simp
  have hadj : ∀ i j, i ≠ j → mNorm (gAx (pos p N N c' j) - gAx (pos p N N c' i)) = 1 := by
    intro i j hij
    have h := hS.1 i j hij
    rw [mNorm_lc b] at h ⊢
    rw [hl' i, hl' j, hacr i, hacr j]
    rw [hl i, hl j] at h
    simpa using h
  have hsame : ¬ ∀ i j, acr b (pos p N N c i) = acr b (pos p N N c j) := by
    intro h
    have he : pos p N N c ⟨0, by omega⟩ = pos p N N c ⟨1, by omega⟩ :=
      pos_eq_of b (by rw [hl, hl]) (h _ _)
    have := hS.1 _ _ h01
    rw [he, sub_self] at this
    exact absurd this (by simp [mNorm])
  refine ⟨hadj, ?_⟩
  cases b
  · simp only [lc, acr, Bool.false_eq_true, ite_false] at hl hl' hacr hsame
    right
    refine ⟨fun i j => Fin.ext (by rw [hl' i, hl' j]), ?_⟩
    rcases hS.2 with ⟨heq, -⟩ | ⟨-, hw⟩
    · exact absurd (fun i j => congrArg Fin.val (heq i j)) hsame
    · rcases hw with h | h
      · exact Or.inl fun i => by rw [hacr i]; exact h i
      · exact Or.inr fun i => by rw [hacr i]; exact h i
  · simp only [lc, acr, ite_true] at hl hl' hacr hsame
    left
    refine ⟨fun i j => Fin.ext (by rw [hl' i, hl' j]), ?_⟩
    rcases hS.2 with ⟨-, hw⟩ | ⟨heq, -⟩
    · rcases hw with h | h
      · exact Or.inl fun i => by rw [hacr i]; exact h i
      · exact Or.inr fun i => by rw [hacr i]; exact h i
    · exact absurd (fun i j => congrArg Fin.val (heq i j)) hsame

/-- **Wall step**: from the band outside the corner boxes, the adversary wins or plays a segment
of positive length to an arrival of potential not larger, keeping the diagonal node of the final
potential empty.  For every large enough `R`, then `Cs`, then `Cb`, then `N`. -/
theorem arrivalWallStep (alg : model_grid_fsync_perpetual.Algo) (h2 : alg.1.team = 2) :
    ∃ R0, ∀ R, R0 ≤ R → ∃ Cs0, ∀ Cs, Cs0 ≤ Cs → ∃ Cb0, ∀ Cb, Cb0 ≤ Cb → ∃ N0, ∀ N, N0 ≤ N →
      ∀ (i0 : Fin alg.1.program.robots) (d : Cfg alg.1.program N N),
        InBand alg.1.program N R d → ¬ InCorner alg.1.program N Cs d →
        Good alg.1.program N N d ∨ ∃ π t, SegOK alg.1.program N R Cs Cb i0 d π t := by
  classical
  have hr : alg.1.program.robots = 2 := h2
  obtain ⟨R0, hW⟩ := wallRun alg h2
  refine ⟨R0, fun R hR => ?_⟩
  obtain ⟨D, hRD, hW⟩ := hW R hR
  refine ⟨D + R + 2, fun Cs hCs => ?_⟩
  obtain ⟨N1, hW⟩ := hW Cs (by omega)
  refine ⟨Cs + R + D + 10, fun Cb hCb =>
    ⟨N1 + 2 * Cb + R + D + 20, fun N hN i0 d hband hcorner => ?_⟩⟩
  have hW := hW N (by omega)
  obtain ⟨hnear, k, hk⟩ := hband
  by_cases hsym : SymArr alg.1.program N R d
  · -- a symmetric arrival: the mirror lookahead
    have hψ := psiA_sym alg.1.program N R Cs Cb i0 d hcorner hsym
    obtain ⟨b, hline, hwall⟩ : ∃ b, (∀ i, lc b (pos alg.1.program N N d i) =
        lc b (pos alg.1.program N N d i0)) ∧ ∀ i, NearW N R b (pos alg.1.program N N d i) := by
      rcases hsym.2 with ⟨heq, hw⟩ | ⟨heq, hw⟩
      · refine ⟨true, fun i => by simp [lc, heq i i0], fun i => ?_⟩
        rcases hw with h | h
        · exact Or.inl (h i)
        · exact Or.inr (h i)
      · refine ⟨false, fun i => by simp [lc, heq i i0], fun i => ?_⟩
        rcases hw with h | h
        · exact Or.inl (h i)
        · exact Or.inr (h i)
    generalize ha : lc b (pos alg.1.program N N d i0) = a at hline
    have hfar : Cs < a ∧ a + Cs + 1 < N := by
      have h1 := (nearW_iff _ _ _ _).1 (hwall i0)
      have hnc : ¬ (NearX N Cs (pos alg.1.program N N d i0) ∧
          NearY N Cs (pos alg.1.program N N d i0)) := fun h => hcorner ⟨hnear, i0, h⟩
      unfold NearX NearY at hnc
      cases b <;> simp only [lc, acr, Bool.false_eq_true, ite_false, ite_true] at h1 ha <;> omega
    have hoff0 : R ≤ lineOff N (pos alg.1.program N N d i0) ∧
        min a (N - 1 - a) ≤ lineOff N (pos alg.1.program N N d i0) := by
      have := lineOff_ge_lc b (pos alg.1.program N N d i0)
      rw [ha] at this
      omega
    rcases hW b d hnear ⟨i0, hwall i0⟩ hcorner with
      hg | ⟨π, t, ht, ⟨hc, hav⟩ | ⟨xf, hS, hl, hrg, hav⟩⟩
    · exact Or.inl hg
    · exact Or.inr ⟨π, t, segOK_corner _ N R Cs Cb D i0 d π t b (by omega) (by omega) ht hc hav⟩
    · have hxr : xf ≤ a + D ∧ a ≤ xf + D := by
        have := hrg t le_rfl i0 i0
        rw [(hl i0).1, ha] at this
        exact this
      by_cases hoff : min xf (N - 1 - xf) ≤ min a (N - 1 - a)
      · exact Or.inr ⟨π, t, segOK_line _ hr N R Cs Cb D i0 d π t b xf _ (by omega) (by omega)
          (by omega) ht hS hl hav (by omega) hoff0.1 (by rw [hψ])⟩
      · -- the mirror image of the run goes towards the nearer parallel wall
        obtain ⟨π', hπ'⟩ := mirror_run alg.1.program N π d b a D t hline (by omega)
          (fun s hs i => by
            have := hrg s hs i i0
            rw [ha] at this
            exact this)
        refine Or.inr ⟨π', t, segOK_line _ hr N R Cs Cb D i0 d π' t b (2 * a - xf) _ (by omega)
          (by omega) (by omega) ht ?_ ?_ ?_ (by omega) hoff0.1 (by rw [hψ])⟩
        · exact symArr_mirror _ hr N R _ _ b xf (2 * a - xf) hS (fun i => (hl i).1)
            (fun i => by have := (hπ' t le_rfl i).1; rw [(hl i).1] at this; omega)
            (fun i => (hπ' t le_rfl i).2)
        · intro i
          have h1 := (hπ' t le_rfl i).1
          rw [(hl i).1] at h1
          refine ⟨by omega, ?_⟩
          rw [nearW_iff, (hπ' t le_rfl i).2, ← nearW_iff]
          exact (hl i).2
        · intro s hs hst i
          have h1 := (hπ' s hst i).1
          rcases hav s hs hst i with h | h
          · left
            rw [nearW_iff, (hπ' s hst i).2, ← nearW_iff]
            exact h
          · right
            omega
  · -- a general arrival in the band: the slack `Cs` of the potential absorbs the drift
    have hψ := psiA_other alg.1.program N R Cs Cb i0 d hcorner hsym
    obtain ⟨b, hb⟩ : ∃ b, NearW N R b (pos alg.1.program N N d k) := by
      rcases hk with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    rcases hW b d hnear ⟨k, hb⟩ hcorner with
      hg | ⟨π, t, ht, ⟨hc, hav⟩ | ⟨xf, hS, hl, hrg, hav⟩⟩
    · exact Or.inl hg
    · exact Or.inr ⟨π, t, segOK_corner _ N R Cs Cb D i0 d π t b (by omega) (by omega) ht hc hav⟩
    · have hxr := hrg t le_rfl i0 i0
      rw [(hl i0).1] at hxr
      have h0 := lineOff_ge_lc b (pos alg.1.program N N d i0)
      have h1 := lc_lt b (pos alg.1.program N N d i0)
      exact Or.inr ⟨π, t, segOK_line _ hr N R Cs Cb D i0 d π t b xf
        (lineOff N (pos alg.1.program N N d i0) + Cs) (by omega) (by omega) (by omega) ht hS hl hav
        (by omega) (by omega) (by rw [hψ])⟩


end MobilityMatters.Survey.ExplorationLuminous.GridRauchLower
