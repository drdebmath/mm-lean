module

public import MobilityMatters.Survey.PatternFormation.BoseOpaque.Protocol
public import MobilityMatters.Survey.PatternFormation.BoseOpaque.ColumnPieces

@[expose] public section

/-!
Phase 1 when all robots lie on one line perpendicular to the agreed axis ([Bose2021Opaque] §5.1 Alg 2, Thm 3 case of one column).

Bose2021Opaque Lemma 4 (PDF p. 20) allows unequal terminal moves. For equal moves,
the run reaches a Candidate boundary.  For unequal moves the lower candidate is reset
and the run reaches a Leader boundary (`column_reset_boundary`); stale Looks, visibility
and pending no-ops are handled in ColumnPieces.lean.

Subtask of hub task 932 ([Bose2021Opaque] Thm 7, sufficiency).  Phase 2 is not treated here.

| Source | Lean declarations | Status |
| --- | --- | --- |
| Bose2021Opaque, Lemma 4, PDF p. 20 (equal moves: two candidates, not mirror-paired) | `phaseOne_sameColumn`, `column_mirror_pullback` | PROVED (from `column_prefix_rules`, `column_prefix_run` of ColumnPieces.lean, #2249) |
| Bose2021Opaque, Lemma 4, PDF p. 20 (unequal moves: reset to a leader) | `column_reset_boundary` | PROVED (from `column_reset_rules`, `column_reset_run` of ColumnPieces.lean, #2249) |

Model note: frames are re-chosen at every Look (engine finding PE-frames-per-activation),
a stronger adversary than the paper's fixed local frames; OneAxis fixes only the agreed axis.
-/

namespace MobilityMatters.Survey.PatternFormation.BoseOpaque

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs

theorem column_pt_ext (x y : P) (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  apply PiLp.ext
  intro k
  fin_cases k
  exacts [h0, h1]

theorem column_nm0 (c : ℝ) (x : P) : Symmetry.northMirror c x 0 = 2 * c - x 0 := rfl

theorem column_nm1 (c : ℝ) (x : P) : Symmetry.northMirror c x 1 = x 1 := rfl

/-- Moving robots along the agreed axis cannot create a mirror pairing of a column. -/
theorem column_mirror_pullback {n : ℕ} (p q : Config n) (hcol : SameColumn p)
    (h0 : ∀ i, q i 0 = p i 0) (hq : MirrorPaired q) : MirrorPaired p := by
  obtain ⟨c, σ, h1, h2, h3, h4⟩ := hq
  refine ⟨c, σ, h1, h2, fun i => by rw [← h0 i]; exact h3 i, fun i => ?_⟩
  apply column_pt_ext
  · rw [← h0 (σ i), h4 i, column_nm0, column_nm0, h0 i]
  · rw [column_nm1]; exact hcol _ _

theorem columnLayout_swap {n : ℕ} {p : Config n} {a b : Fin n} (h : ColumnLayout p a b) :
    ColumnLayout p b a := by
  obtain ⟨h1, h2, h3, ⟨i, hia, hib⟩, h5⟩ := h
  exact ⟨h1, h2, h3.symm, ⟨i, hib, hia⟩,
    h5.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)⟩

theorem columnCandidates_swap {n : ℕ} {p : Config n} {a b : Fin n} {g : GS n (Fin 6)}
    (h : ColumnCandidates p a b g) : ColumnCandidates p b a g :=
  ⟨h.1, fun i hb ha => h.2.1 i ha hb, fun i hi => h.2.2 i hi.symm⟩

/-- Unequal terminal moves: the lower candidate `lo` resets and becomes the leader. -/
theorem column_reset_boundary {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P)
    (hF : 2 < F.card) (p : Config n) (lo hi : Fin n) (hL : ColumnLayout p lo hi)
    (g : ℕ → GS n (Fin 6)) (fr : ℕ → Fin n → Frame) (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P)
    (hrun : OpaqueRun (runRule phaseTwo form F) g fr tr ev) (hax : OneAxis fr) (t1 : ℕ)
    (hC : ColumnCandidates p lo hi (g t1))
    (hP1 : PendingNoops (runRule phaseTwo form F) (g t1))
    (hlt : (g t1).pos lo 1 < (g t1).pos hi 1) :
    ∃ t, Boundary (runRule phaseTwo form F) (g t) := by
  have hR := column_reset_rules phaseTwo form F hF p (g t1).pos lo hi lo hi hL hC.1
    (fun i h1 h2 => (hC.2.1 i h1 h2).1)
    ⟨(hC.2.2 lo (Or.inl rfl)).1, (hC.2.2 hi (Or.inr rfl)).1⟩ (Or.inl ⟨rfl, rfl⟩) hlt
  obtain ⟨hC0, hCm, hCe⟩ := hC
  obtain ⟨hcol, hp, hne, -, hor⟩ := hL
  have hlt0 : (g t1).lt = columnResetLights lo hi 0 := by
    funext i
    by_cases h1 : i = lo
    · rw [h1]; simp [columnResetLights, (hCe lo (Or.inl rfl)).2]
    · by_cases h2 : i = hi
      · rw [h2]; simp [columnResetLights, hne.symm, (hCe hi (Or.inr rfl)).2]
      · simp [columnResetLights, h1, h2, (hCm i h1 h2).2]
  obtain ⟨t, hpos, hlt2, hP⟩ := column_reset_run (runRule phaseTwo form F) (g t1).pos lo hi
    hne hR g fr tr ev hrun hax t1 rfl hlt0 hP1
  have hinj0 : ∀ i j, p i 0 = p j 0 → i = j := fun i j h => hp (column_pt_ext _ _ h (hcol i j))
  refine ⟨t, Or.inl ⟨?_, lo, ?_, fun i hi' => ?_, ?_⟩, hP⟩
  · intro i j h
    rw [hpos] at h
    exact hinj0 i j (by rw [← hC0 i, ← hC0 j, h])
  · rw [hlt2]; simp
  · rw [hpos, hlt2]
    refine ⟨?_, by simp [columnResetLights, hi']⟩
    by_cases h2 : i = hi
    · rw [h2]; exact hlt
    · rw [(hCm i hi' h2).1]
      calc (g t1).pos lo 1 < p lo 1 := (hCe lo (Or.inl rfl)).1
        _ = p i 1 := hcol lo i
  · rw [hpos]
    rcases hor with ⟨h1, -⟩ | ⟨h1, -⟩
    · left; intro i hi'; rw [hC0, hC0]; exact h1 i hi'
    · right; intro i hi'; rw [hC0, hC0]; exact h1 i hi'

theorem phaseOne_sameColumn {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P)
    (hF : 2 < F.card) (hn : F.card = n) (p : Config n) (hp : Function.Injective p)
    (hmir : ¬ MirrorPaired p) (hcase : SameColumn p)
    (g : ℕ → GS n (Fin 6)) (fr : ℕ → Fin n → Frame) (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P)
    (hrun : OpaqueRun (runRule phaseTwo form F) g fr tr ev) (hax : OneAxis fr)
    (h0 : g 0 = initial p) :
    ∃ t, Boundary (runRule phaseTwo form F) (g t) := by
  have hn2 : 2 < n := hn ▸ hF
  have hinj0 : ∀ i j, p i 0 = p j 0 → i = j := fun i j h =>
    hp (column_pt_ext _ _ h (hcase i j))
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ (fun i => p i 0) hne
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun i => p i 0) hne
  have ha' : ∀ i ≠ a, p a 0 < p i 0 := fun i hi =>
    lt_of_le_of_ne (ha i (Finset.mem_univ _)) (fun h => hi (hinj0 _ _ h).symm)
  have hb' : ∀ i ≠ b, p i 0 < p b 0 := fun i hi =>
    lt_of_le_of_ne (hb i (Finset.mem_univ _)) (fun h => hi (hinj0 _ _ h))
  have hab : a ≠ b := by
    intro h
    obtain ⟨i, hi⟩ : ∃ i : Fin n, i ≠ a := by
      by_cases h0 : a = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, fun e => h0 e.symm⟩
    exact lt_asymm (ha' i hi) (h ▸ hb' i (fun e => hi (e.trans h.symm)))
  obtain ⟨m, hm⟩ : ((Finset.univ.erase a).erase b).Nonempty := by
    rw [← Finset.card_pos,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  simp only [Finset.mem_erase] at hm
  have hL : ColumnLayout p a b := ⟨hcase, hp, hab, ⟨m, hm.2.1, hm.1⟩, Or.inl ⟨ha', hb'⟩⟩
  have hrules := column_prefix_rules phaseTwo form F hF p a b hL
  obtain ⟨t1, hC, hP1⟩ :=
    column_prefix_run (runRule phaseTwo form F) p a b hL hrules g fr tr ev hrun hax h0
  rcases lt_trichotomy ((g t1).pos a 1) ((g t1).pos b 1) with hlt | heq | hgt
  · exact column_reset_boundary phaseTwo form F hF p a b hL g fr tr ev hrun hax t1 hC hP1 hlt
  · obtain ⟨hC0, hCm, hCe⟩ := hC
    have hinjg : Function.Injective (g t1).pos := fun i j h =>
      hinj0 i j (by rw [← hC0 i, ← hC0 j, h])
    refine ⟨t1, Or.inr ⟨⟨hinjg, a, b, hab, heq, (hCe a (Or.inl rfl)).2,
      (hCe b (Or.inr rfl)).2, fun i hia hib => ?_⟩, ?_⟩, hP1⟩
    · obtain ⟨hpi, hli⟩ := hCm i hia hib
      refine ⟨?_, hli⟩
      rw [hpi]
      calc (g t1).pos a 1 < p a 1 := (hCe a (Or.inl rfl)).1
        _ = p i 1 := hcase a i
    · exact fun hq => hmir (column_mirror_pullback p (g t1).pos hcase hC0 hq)
  · exact column_reset_boundary phaseTwo form F hF p b a (columnLayout_swap hL) g fr tr ev
      hrun hax t1 (columnCandidates_swap hC) hP1 hgt

end MobilityMatters.Survey.PatternFormation.BoseOpaque
