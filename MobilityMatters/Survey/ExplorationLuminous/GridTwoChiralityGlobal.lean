module

public import MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityTerminal

@[expose] public section

/-! Row-by-row coverage for Nagahama Algorithm 3 on m × n grids with
2 ≤ m and 3 ≤ n. The proof covers every admissible FSYNC scheduler and ends in a
permanently stationary tower. -/

namespace MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityGlobal
open MobilityMatters.Survey.ExplorationLuminous.GridTwoChirality
open MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityCorrect
open MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityTurns
open MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityTerminal
open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot Move nbrPos allNodes)
open MobilityMatters.Assemble.LuminousGrid (GCell GView GBot GConfig contentG nbhdG countG)
open MobilityMatters.Assemble.LuminousGridVariants (rots canonR canonFrameR canonFrameR_spec viewR stepC moveG runC AdmissibleC SolvesC visitedC)
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

abbrev Run (m n : ℕ) (σ : ℕ → Fin 2 → Dir → Dir) : ℕ → GConfig 3 2 := runC algorithm m n σ

def Good (m n : ℕ) (c : GConfig 3 2) (σ : Fin 2 → Dir → Dir) : Prop :=
  ∀ i, σ i ∈ rots ∧ ∀ d, nbhdG m n c (c i).pos (σ i d) = canonR (nbhdG m n c (c i).pos) d

lemma frame_run (m n t : ℕ) (σ : ℕ → Fin 2 → Dir → Dir) (hσ : AdmissibleC algorithm m n σ) :
    Good m n (Run m n σ t) (σ t) := hσ t

lemma eastP_run (m n r j t : ℕ) (hr : r < m) (σ : ℕ → Fin 2 → Dir → Dir)
    (hσ : AdmissibleC algorithm m n σ) (s : Bool)
    (hstart : Run m n σ t = eastP s r j) :
    ∀ x, j + x + 1 < n → Run m n σ (t+x) = eastP s r (j+x) := by
  intro x
  induction x with
  | zero => intro _; simpa using hstart
  | succ x ih =>
    intro hx
    have hp : j+x+1 < n := by omega
    have he := ih hp
    have hf := frame_run m n (t+x) σ hσ
    rw [he] at hf
    rw [Nat.add_succ]
    change stepC algorithm m n (σ (t+x)) (Run m n σ (t+x)) = _
    rw [he]
    have hb : j+x+2 < n := by omega
    have h := eastP_step s m n r (j+x) hr hb (σ (t+x)) hf
    convert h using 1 <;> congr 1 <;> omega

lemma westP_run (m n r j t : ℕ) (hr0 : 0 < r) (hr : r < m) (hj : j + 1 < n)
    (σ : ℕ → Fin 2 → Dir → Dir) (hσ : AdmissibleC algorithm m n σ) (s : Bool)
    (hstart : Run m n σ t = westP s r j) :
    ∀ x, x ≤ j → Run m n σ (t+x) = westP s r (j-x) := by
  intro x
  induction x with
  | zero => intro _; simpa using hstart
  | succ x ih =>
    intro hx
    have hp : x ≤ j := by omega
    have he := ih hp
    have hf := frame_run m n (t+x) σ hσ
    rw [he] at hf
    rw [Nat.add_succ]
    change stepC algorithm m n (σ (t+x)) (Run m n σ (t+x)) = _
    rw [he]
    have hpos : 0 < j-x := by omega
    have hb : j-x+1 < n := by omega
    have h := westP_step s m n r (j-x) hr0 hr hpos hb (σ (t+x)) hf
    convert h using 1 <;> congr 1 <;> omega

lemma eastP_positions (s : Bool) (r j : ℕ) :
    (∃ i, (eastP s r j i).pos = (r,j)) ∧ (∃ i, (eastP s r j i).pos = (r,j+1)) := by
  cases s
  · exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  · exact ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩

lemma westP_positions (s : Bool) (r j : ℕ) :
    (∃ i, (westP s r j i).pos = (r,j)) ∧ (∃ i, (westP s r j i).pos = (r,j+1)) := by
  cases s
  · exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  · exact ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩

def Covered (m n : ℕ) (σ : ℕ → Fin 2 → Dir → Dir) (T : ℕ) (p : ℕ × ℕ) : Prop :=
  ∃ t ≤ T, ∃ i, (Run m n σ t i).pos = p

lemma covered_mono {m n : ℕ} {σ : ℕ → Fin 2 → Dir → Dir} {T U : ℕ} {p : ℕ × ℕ}
    (h : Covered m n σ T p) (hTU : T ≤ U) : Covered m n σ U p := by
  obtain ⟨t, ht, i, hi⟩ := h
  exact ⟨t, ht.trans hTU, i, hi⟩

lemma eastP_sweep (m n r t : ℕ) (hr : r < m) (hn : 3 ≤ n)
    (σ : ℕ → Fin 2 → Dir → Dir) (hσ : AdmissibleC algorithm m n σ) (s : Bool)
    (hstart : Run m n σ t = eastP s r 0) :
    Run m n σ (t+(n-2)) = eastP s r (n-2) ∧
    ∀ y < n, Covered m n σ (t+(n-2)) (r,y) := by
  have hrun := eastP_run m n r 0 t hr σ hσ s hstart
  have hb : 0+(n-2)+1 < n := by omega
  have he := hrun (n-2) hb
  simp only [Nat.zero_add] at he
  refine ⟨he, ?_⟩
  intro y hy
  by_cases hy1 : y+1 < n
  · have h := hrun y (by omega)
    simp only [Nat.zero_add] at h
    obtain ⟨i, hi⟩ := (eastP_positions s r y).1
    refine ⟨t+y, by omega, i, ?_⟩
    rw [h]
    exact hi
  · obtain ⟨i, hi⟩ := (eastP_positions s r (n-2)).2
    refine ⟨t+(n-2), le_rfl, i, ?_⟩
    rw [he]
    have : n-2+1 = y := by omega
    simpa [this] using hi

lemma westP_sweep (m n r t : ℕ) (hr0 : 0 < r) (hr : r < m) (hn : 3 ≤ n)
    (σ : ℕ → Fin 2 → Dir → Dir) (hσ : AdmissibleC algorithm m n σ) (s : Bool)
    (hstart : Run m n σ t = westP s r (n-2)) :
    Run m n σ (t+(n-2)) = westP s r 0 ∧
    ∀ y < n, Covered m n σ (t+(n-2)) (r,y) := by
  have hb : n-2+1 < n := by omega
  have hrun := westP_run m n r (n-2) t hr0 hr hb σ hσ s hstart
  have he := hrun (n-2) le_rfl
  simp only [Nat.sub_self] at he
  refine ⟨he, ?_⟩
  intro y hy
  by_cases hy1 : y ≤ n-2
  · have h := hrun (n-2-y) (by omega)
    have hey : n-2-(n-2-y) = y := by omega
    rw [hey] at h
    obtain ⟨i, hi⟩ := (westP_positions s r y).1
    refine ⟨t+(n-2-y), by omega, i, ?_⟩
    rw [h]
    exact hi
  · obtain ⟨i, hi⟩ := (westP_positions s r (n-2)).2
    refine ⟨t, by omega, i, ?_⟩
    rw [hstart]
    have : n-2+1 = y := by omega
    simpa [this] using hi

lemma east_next_row (m n r t : ℕ) (hr : r+1 < m) (hn : 3 ≤ n)
    (σ : ℕ → Fin 2 → Dir → Dir) (hσ : AdmissibleC algorithm m n σ) (s : Bool)
    (hstart : Run m n σ t = eastP s r (n-2)) :
    Run m n σ (t+2) = westP (!s) (r+1) (n-2) := by
  have hn' : n-2+2 = n := by omega
  have hj : 0 < n-2 := by omega
  have hf0 := frame_run m n t σ hσ
  rw [hstart] at hf0
  have ht0 := eastTurn0P_step s m r (n-2) hr hj (σ t)
  rw [hn'] at ht0
  have hfirst : Run m n σ (t+1) = eastTurnP s r (n-2) := by
    change stepC algorithm m n (σ t) (Run m n σ t) = _
    rw [hstart]
    exact ht0 hf0
  have hf1 := frame_run m n (t+1) σ hσ
  rw [hfirst] at hf1
  have ht1 := eastTurn1P_step s m r (n-2) hr hj (σ (t+1))
  rw [hn'] at ht1
  change stepC algorithm m n (σ (t+1)) (Run m n σ (t+1)) = _
  rw [hfirst]
  exact ht1 hf1

lemma west_next_row (m n r t : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n)
    (σ : ℕ → Fin 2 → Dir → Dir) (hσ : AdmissibleC algorithm m n σ) (s : Bool)
    (hstart : Run m n σ t = westP s r 0) :
    Run m n σ (t+2) = eastP (!s) (r+1) 0 := by
  have hf0 := frame_run m n t σ hσ
  rw [hstart] at hf0
  have hfirst : Run m n σ (t+1) = westTurnP s r := by
    change stepC algorithm m n (σ t) (Run m n σ t) = _
    rw [hstart]
    exact westTurn0P_step s m n r hr0 hr hn (σ t) hf0
  have hf1 := frame_run m n (t+1) σ hσ
  rw [hfirst] at hf1
  change stepC algorithm m n (σ (t+1)) (Run m n σ (t+1)) = _
  rw [hfirst]
  exact westTurn1P_step s m n r hr0 hr hn (σ (t+1)) hf1

def Phase (m n : ℕ) (σ : ℕ → Fin 2 → Dir → Dir) (r t : ℕ) : Prop :=
  (∃ s, Run m n σ t = eastP s r 0) ∨ (0 < r ∧ ∃ s, Run m n σ t = westP s r (n-2))

lemma rows_reached (m n : ℕ) (hm : 2 ≤ m) (hn : 3 ≤ n)
    (σ : ℕ → Fin 2 → Dir → Dir) (hσ : AdmissibleC algorithm m n σ) :
    ∀ r, r < m → ∃ t, Phase m n σ r t ∧
      ∀ x < r, ∀ y < n, Covered m n σ t (x,y) := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨0, Or.inl ⟨false, ?_⟩, ?_⟩
    · have hn2 : n ≠ 2 := by omega
      simp [Run, runC, algorithm, eastP, permute, eastPair, hn2]
      rfl
    · intro x hx; omega
  | succ r ih =>
    intro hr
    have hr' : r < m := by omega
    obtain ⟨t, hp, hc⟩ := ih hr'
    rcases hp with ⟨s, he⟩ | ⟨hr0, s, hw⟩
    · obtain ⟨hend, hrow⟩ := eastP_sweep m n r t hr' hn σ hσ s he
      have ht := east_next_row m n r (t+(n-2)) hr hn σ hσ s hend
      refine ⟨t+(n-2)+2, Or.inr ⟨by omega, !s, ht⟩, ?_⟩
      intro x hx y hy
      by_cases hxr : x = r
      · subst x
        exact covered_mono (hrow y hy) (by omega)
      · exact covered_mono (hc x (by omega) y hy) (by omega)
    · obtain ⟨hend, hrow⟩ := westP_sweep m n r t hr0 hr' hn σ hσ s hw
      have ht := west_next_row m n r (t+(n-2)) hr0 hr hn σ hσ s hend
      refine ⟨t+(n-2)+2, Or.inl ⟨!s, ht⟩, ?_⟩
      intro x hx y hy
      by_cases hxr : x = r
      · subst x
        exact covered_mono (hrow y hy) (by omega)
      · exact covered_mono (hc x (by omega) y hy) (by omega)

lemma permute_pair_tower (s : Bool) (p : ℕ × ℕ) (c d : Fin 3) :
    (permute s (pair p p c d) 0).pos = (permute s (pair p p c d) 1).pos := by
  cases s <;> rfl

lemma last_row_done (m n r t : ℕ) (hm : m = r+1) (hr0 : 0 < r) (hn : 3 ≤ n)
    (σ : ℕ → Fin 2 → Dir → Dir) (hσ : AdmissibleC algorithm m n σ)
    (hp : Phase m n σ r t) :
    ∃ T, t ≤ T ∧ (Run m n σ T 0).pos = (Run m n σ T 1).pos ∧
      ∀ y < n, Covered m n σ T (r,y) := by
  have hr : r < m := by omega
  rcases hp with ⟨s, he⟩ | ⟨-, s, hw⟩
  · obtain ⟨hend, hrow⟩ := eastP_sweep m n r t hr hn σ hσ s he
    have hf := frame_run m n (t+(n-2)) σ hσ
    rw [hend] at hf
    have hj : 0 < n-2 := by omega
    have hne : n-2+2 = n := by omega
    have hstep := east_lastP_step s r (n-2) hr0 hj (σ (t+(n-2)))
    rw [← hm, hne] at hstep
    have hfinish : Run m n σ (t+(n-2)+1) = permute s (pair (r,n-2+1) (r,n-2+1) g w) := by
      change stepC algorithm m n (σ (t+(n-2))) (Run m n σ (t+(n-2))) = _
      rw [hend]
      exact hstep hf
    refine ⟨t+(n-2)+1, by omega, ?_, ?_⟩
    · rw [hfinish]
      exact permute_pair_tower s _ _ _
    · intro y hy
      exact covered_mono (hrow y hy) (by omega)
  · obtain ⟨hend, hrow⟩ := westP_sweep m n r t hr0 hr hn σ hσ s hw
    have hf := frame_run m n (t+(n-2)) σ hσ
    rw [hend] at hf
    have hstep := west_lastP_step s n r hr0 hn (σ (t+(n-2)))
    rw [← hm] at hstep
    have hfinish : Run m n σ (t+(n-2)+1) = permute s (pair (r,0) (r,0) b g) := by
      change stepC algorithm m n (σ (t+(n-2))) (Run m n σ (t+(n-2))) = _
      rw [hend]
      exact hstep hf
    refine ⟨t+(n-2)+1, by omega, ?_, ?_⟩
    · rw [hfinish]
      exact permute_pair_tower s _ _ _
    · intro y hy
      exact covered_mono (hrow y hy) (by omega)

lemma source_explores (m n : ℕ) (hm : 2 ≤ m) (hn : 3 ≤ n)
    (σ : ℕ → Fin 2 → Dir → Dir) (hσ : AdmissibleC algorithm m n σ) :
    ∃ T, (∀ t, T ≤ t → Run m n σ t = Run m n σ T) ∧
      ∀ x < m, ∀ y < n, Covered m n σ T (x,y) := by
  have hr : m-1 < m := by omega
  have hr0 : 0 < m-1 := by omega
  have hme : m = m-1+1 := by omega
  obtain ⟨t, hp, hc⟩ := rows_reached m n hm hn σ hσ (m-1) hr
  obtain ⟨T, ht, htower, hlast⟩ := last_row_done m n (m-1) t hme hr0 hn σ hσ hp
  refine ⟨T, ?_, ?_⟩
  · intro u hu
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hu
    exact tower_permanent m n σ T htower z
  · intro x hx y hy
    by_cases he : x = m-1
    · subst x
      exact hlast y hy
    · exact covered_mono (hc x (by omega) y hy) ht

lemma source_solves (m n : ℕ) (hm : 2 ≤ m) (hn : 3 ≤ n) : SolvesC algorithm m n := by
  refine ⟨start_on_grid m n (Or.inl ⟨hm, hn⟩), ?_⟩
  intro σ hσ
  obtain ⟨T, hstop, hvis⟩ := source_explores m n hm hn σ hσ
  refine ⟨T, hstop, ?_⟩
  intro p hp
  obtain ⟨x,y⟩ := p
  change (x,y) ∈ (Finset.range m).product (Finset.range n) at hp
  have hxy := Finset.mem_product.mp hp
  simp only [Finset.mem_range] at hxy
  obtain ⟨t, ht, i, hi⟩ := hvis x hxy.1 y hxy.2
  simp only [visitedC, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨t, by omega, i, hi⟩

end MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityGlobal
