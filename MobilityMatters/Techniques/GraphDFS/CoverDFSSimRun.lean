module

public import MobilityMatters.Techniques.GraphDFS.CoverDFSSim8
public import MobilityMatters.Techniques.GraphDFS.CoverDFSMain

@[expose] public section

namespace MobilityMatters.Survey.Dispersion.CoverSim

open MobilityMatters.Survey.Dispersion.CoverAbs

variable {n D k : ℕ} {C : Ctx n D k}

/-- Apply a verified rule transition to a run whose configuration is known. -/
theorem CRun.advance (R : CRun C) (t : ℕ) (p p' : Fin k → Fin n) (s s' : Fin k → CoverDFS.St)
    (hp : R.pos t = p) (hs : R.rc t = s) (h : RoundOK C p s p' s') :
    R.pos (t + 1) = p' ∧ R.rc (t + 1) = s' := by
  constructor <;> funext i
  all_goals have hi := R.hstep t i
  all_goals rw [hp, hs] at hi
  · exact hi.1.trans (h i).1
  · exact hi.2.trans (h i).2

/-- The engine configuration at each round of each abstract cycle, after initialization. -/
theorem CRun.sim (R : CRun C) (hinv : ∀ j, SInv C (run C j)) :
    ∀ j r, r < 4 → (0 < j ∨ 0 < r) → ∀ i,
      R.pos (4 * j + r) i = posR C (run C j) r i ∧ R.rc (4 * j + r) i = recR C (run C j) r i := by
  let P := fun j r => R.pos (4*j+r) = posR C (run C j) r ∧
    R.rc (4*j+r) = recR C (run C j) r
  have next1 : ∀ j, P j 1 → P j 2 := by
    intro j h
    have h' := R.advance (4*j+1) _ _ _ _ h.1 h.2 (round1 C (run C j))
    simpa [P] using h'
  have next2 : ∀ j, P j 2 → P j 3 := by
    intro j h
    have h' := R.advance (4*j+2) _ _ _ _ h.1 h.2 (round2 C (run C j) (hinv j))
    simpa [P] using h'
  have next3 : ∀ j, P j 3 → P (j+1) 0 := by
    intro j h
    have h' := R.advance (4*j+3) _ _ _ _ h.1 h.2 (round3 C (run C j) (hinv j))
    have ht : (4*j+3)+1 = 4*(j+1)+0 := by omega
    rw [ht, ← run_succ] at h'
    exact h'
  have next0 : ∀ j, P j 0 → P j 1 := by
    intro j h
    have h' := R.advance (4*j+0) _ _ _ _ h.1 h.2 (round0 C (run C j) (hinv j))
    simpa [P] using h'
  have base : P 0 1 := by
    have hp : R.pos 0 = fun _ => C.root := funext R.hpos0
    have hs : R.rc 0 = fun _ => {} := funext R.hrec0
    have h' := R.advance 0 _ _ _ _ hp hs (round_init C)
    simpa [P, run_zero] using h'
  have hone : ∀ j, P j 1 := by
    intro j
    induction j with
    | zero => exact base
    | succ j ih => exact next0 (j+1) (next3 j (next2 j (next1 j ih)))
  intro j r hr hpos i
  have h : P j r := by
    have h1 := hone j
    interval_cases r
    · cases j with
      | zero => simp at hpos
      | succ j => exact next3 j (next2 j (next1 j (hone j)))
    · exact h1
    · exact next1 j h1
    · exact next2 j (next1 j h1)
  exact ⟨congrFun h.1 i, congrFun h.2 i⟩

/-- Once an abstract state is final, all agents are at their permanent homes. -/
theorem Final.position (σ : LS n D k) (h : Final C σ) (r : ℕ) (i : Fin k) :
    ∃ x, σ.home i = some x ∧ posR C σ r i = x := by
  have hn : σ.home i ≠ none := by
    intro hi
    have : i ∈ σ.freeS := by simp [LS.freeS, hi]
    have : 0 < σ.F := Finset.card_pos.mpr ⟨i, this⟩
    have := h.F0
    omega
  rcases hh : σ.home i with _ | x
  · exact False.elim (hn hh)
  · refine ⟨x, rfl, ?_⟩
    rw [posR_set C σ hh]
    have hs : setPos2 C σ x = x := setPos2_of_not C σ (by
      intro q hq
      exact h.stp x ⟨i, hh⟩ (by rw [hq]; simp))
    simp [hs]

/-- The rule run disperses and remains dispersed within a linear number of rounds. -/
theorem CRun.disperses (R : CRun C) :
    ∃ T ≤ 48 * k + 12, (∀ a b, a ≠ b → R.pos T a ≠ R.pos T b) ∧
      ∀ t, T ≤ t → ∀ a, R.pos t a = R.pos T a := by
  obtain ⟨hinv, J, hJ, hfinal⟩ := CoverAbs.main C
  let T := 4 * (J + 1)
  have hT := hfinal (J + 1) (by omega)
  have hsT := R.sim hinv (J+1) 0 (by omega) (Or.inl (by omega))
  simp only [Nat.add_zero] at hsT
  refine ⟨T, by dsimp [T]; omega, ?_, ?_⟩
  · intro a b hab heq
    obtain ⟨x, hx, hp⟩ := Final.position (run C (J+1)) hT.1 0 a
    obtain ⟨y, hy, hq⟩ := Final.position (run C (J+1)) hT.1 0 b
    have : x = y := by
      have hpa := (hsT a).1
      have hpb := (hsT b).1
      dsimp [T] at heq
      rw [hpa, hpb, hp, hq] at heq
      exact heq
    have hy' : (run C (J+1)).home b = some x := by rw [this]; exact hy
    exact hab (hT.1.t.s.inj a b x hx hy')
  · intro t ht a
    let j := t / 4
    let r := t % 4
    have hr : r < 4 := Nat.mod_lt _ (by decide)
    have hj : J + 1 ≤ j := by dsimp [T, j] at *; omega
    have heq : t = 4*j+r := by dsimp [j, r]; omega
    have ht' := hfinal j (by omega)
    obtain ⟨x, hx, hp⟩ := Final.position (run C j) ht'.1 r a
    obtain ⟨y, hy, hq⟩ := Final.position (run C (J+1)) hT.1 0 a
    have hxy : x = y := by
      rw [ht'.2, ← hT.2] at hx
      rw [hy] at hx
      exact (Option.some.inj hx).symm
    have htpos := (R.sim hinv j r hr (Or.inl (by omega)) a).1
    have hTpos := (hsT a).1
    dsimp [T] at hTpos ⊢
    rw [heq, htpos, hp, hTpos, hq, hxy]

end MobilityMatters.Survey.Dispersion.CoverSim
