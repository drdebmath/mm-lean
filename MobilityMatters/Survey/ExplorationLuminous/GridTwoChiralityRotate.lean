module

public import MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityGlobal
public import MobilityMatters.Theorems.GridTwoRobotsSym

@[expose] public section

/-! Quarter-turn transfer and the solver for every admitted chirality grid.
Canonical views and arbitrary FSYNC steps commute with the rotation from 2 × n
to n × 2, and every target scheduler induces an admissible source scheduler. -/

namespace MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityRotate
open MobilityMatters.Survey.ExplorationLuminous.GridTwoChirality
open MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityCorrect
open MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityGlobal
open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot Move nbrPos allNodes)
open MobilityMatters.Theorems.GridTwoRobotsSym (WF CellWF nbLt_irrefl nbLt_total foldl_min wf_perm nbhdG_wf)
open MobilityMatters.Assemble.LuminousGrid (GCell GView GBot GConfig contentG nbhdG countG permG nbLtG betterG)
open MobilityMatters.Assemble.LuminousGridVariants (rots canonR canonFrameR canonFrameR_spec viewR stepC moveG runC AdmissibleC SolvesC visitedC)
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

lemma canonR_orbit (nb : Dir → GCell) : canonR nb = permG (canonFrameR nb) nb := by
  funext d
  exact ((canonFrameR_spec nb).2 d).symm

lemma canonR_min (nb : Dir → GCell) : ∀ σ ∈ rots, nbLtG (permG σ nb) (canonR nb) = false := by
  intro σ hσ
  have h := (foldl_min nb (rots.tail) (permG (rot 0) nb, rot 0) [permG (rot 0) nb]
    (by intro x hx; simp at hx; subst hx; exact nbLt_irrefl _)).1
  have hmem : permG σ nb ∈ [permG (rot 0) nb] ++ rots.tail.map (fun τ => permG τ nb) := by
    have : rots = rot 0 :: rots.tail := rfl
    rw [this] at hσ
    rcases List.mem_cons.mp hσ with rfl | h'
    · simp
    · exact List.mem_append_right _ (List.mem_map_of_mem h')
  exact h _ hmem

lemma rots_comp : ∀ g ∈ rots, ∀ τ ∈ rots, (fun i => g (τ i)) ∈ rots := by decide +kernel
lemma rots_div : ∀ g ∈ rots, ∀ τ ∈ rots, ∃ ν ∈ rots, ∀ i, g (ν i) = τ i := by decide +kernel

lemma canonR_perm {k : ℕ} (nb : Dir → GCell) (hwf : WF k nb) (g : Dir → Dir) (hg : g ∈ rots) :
    canonR (permG g nb) = canonR nb := by
  have h1 := canonR_orbit (permG g nb)
  have h2 := canonR_orbit nb
  have hσ1 := (canonFrameR_spec (permG g nb)).1
  have hσ2 := (canonFrameR_spec nb).1
  apply nbLt_total (k := k)
  · rw [h1]; exact wf_perm (wf_perm hwf g) _
  · rw [h2]; exact wf_perm hwf _
  · rw [h1]; exact canonR_min nb _ (rots_comp g hg _ hσ1)
  · obtain ⟨ν, hν, hν'⟩ := rots_div g hg _ hσ2
    have he : canonR nb = permG ν (permG g nb) := by
      rw [h2]; funext i; simp only [permG]; rw [hν' i]
    rw [he]; exact canonR_min _ ν hν

def rotP (p : ℕ × ℕ) : ℕ × ℕ := (p.2, 1-p.1)
def unrotP (p : ℕ × ℕ) : ℕ × ℕ := (1-p.2, p.1)

def rotC (c : GConfig 3 2) : GConfig 3 2 := fun i => ⟨rotP (c i).pos, (c i).col⟩

lemma unrot_rot {p : ℕ × ℕ} (hp : p.1 < 2) : unrotP (rotP p) = p := by
  rcases p with ⟨a,b⟩
  simp [unrotP, rotP]
  omega

lemma rotP_inj {p q : ℕ × ℕ} (hp : p.1 < 2) (hq : q.1 < 2) : rotP p = rotP q ↔ p = q := by
  constructor
  · intro h
    have := congrArg unrotP h
    simpa [unrot_rot hp, unrot_rot hq] using this
  · exact congrArg rotP

lemma rot_nbr (n : ℕ) (p : ℕ × ℕ) (hp : p.1 < 2 ∧ p.2 < n) (d : Dir) :
    nbrPos n 2 (rotP p) (rot 1 d) = (nbrPos 2 n p d).map rotP := by
  rcases p with ⟨a,b⟩
  have ha : a = 0 ∨ a = 1 := by omega
  rcases ha with rfl | rfl <;> by_cases hb : b = 0 <;> fin_cases d <;>
    simp [nbrPos, rotP, rot, hb] <;> repeat' (split_ifs <;> simp_all) <;> omega

lemma rot_content (c : GConfig 3 2) (hc : ∀ i, (c i).pos.1 < 2) (p : ℕ × ℕ) (hp : p.1 < 2) :
    contentG (rotC c) (rotP p) = contentG c p := by
  unfold contentG
  congr 2
  funext col
  unfold countG
  congr 1
  apply Finset.filter_congr
  intro i hi
  simp only [rotC]
  rw [rotP_inj (hc i) hp]

lemma nbr_in (m n : ℕ) (p q : ℕ × ℕ) (d : Dir) (h : nbrPos m n p d = some q) :
    q.1 < m ∧ q.2 < n := by
  unfold nbrPos at h
  repeat' (split at h)
  all_goals simp_all
  all_goals obtain ⟨hh, rfl⟩ := h; exact hh

lemma rot_nbhd (n : ℕ) (c : GConfig 3 2) (hc : ∀ i, (c i).pos.1 < 2)
    (p : ℕ × ℕ) (hp : p.1 < 2 ∧ p.2 < n) (d : Dir) :
    nbhdG n 2 (rotC c) (rotP p) (rot 1 d) = nbhdG 2 n c p d := by
  simp only [nbhdG, rot_nbr n p hp d]
  cases h : nbrPos 2 n p d with
  | none => rfl
  | some q =>
    simp only [Option.map_some]
    exact rot_content c hc q (nbr_in 2 n p q d h).1

lemma rot_nbhd_all (n : ℕ) (c : GConfig 3 2) (hc : ∀ i, (c i).pos.1 < 2)
    (p : ℕ × ℕ) (hp : p.1 < 2 ∧ p.2 < n) :
    permG (rot 1) (nbhdG n 2 (rotC c) (rotP p)) = nbhdG 2 n c p := by
  funext d
  exact rot_nbhd n c hc p hp d

lemma rot_view (n : ℕ) (c : GConfig 3 2) (hc : ∀ i, (c i).pos.1 < 2 ∧ (c i).pos.2 < n)
    (i : Fin 2) : viewR n 2 (rotC c) i = viewR 2 n c i := by
  have hc' : ∀ i, (c i).pos.1 < 2 := fun i => (hc i).1
  have hnb := rot_nbhd_all n c hc' (c i).pos (hc i)
  have hwf := nbhdG_wf n 2 (rotC c) (rotP (c i).pos)
  have hcan := canonR_perm _ hwf (rot 1) (rot_mem 1)
  rw [hnb] at hcan
  simp [viewR, rotC, rot_content c hc' (c i).pos (hc i).1, hcan]

def unrotFrame (σ : Fin 2 → Dir → Dir) (i : Fin 2) (d : Dir) : Dir := rot 3 (σ i d)

lemma rot_one_three (d : Dir) : rot 1 (rot 3 d) = d := by fin_cases d <;> decide
lemma rot_three_one (d : Dir) : rot 3 (rot 1 d) = d := by fin_cases d <;> decide

lemma rot_step (n : ℕ) (c : GConfig 3 2) (hc : ∀ i, (c i).pos.1 < 2 ∧ (c i).pos.2 < n)
    (σ : Fin 2 → Dir → Dir) :
    stepC algorithm n 2 σ (rotC c) = rotC (stepC algorithm 2 n (unrotFrame σ) c) := by
  change (show GConfig 3 2 from stepC algorithm n 2 σ (rotC c)) =
    (show GConfig 3 2 from rotC (stepC algorithm 2 n (unrotFrame σ) c))
  funext i
  have hv := rot_view n c hc i
  change moveG n 2 (rotP (c i).pos) (rule (viewR n 2 (rotC c) i)) (σ i) =
    ⟨rotP (moveG 2 n (c i).pos (rule (viewR 2 n c i)) (unrotFrame σ i)).pos,
      (moveG 2 n (c i).pos (rule (viewR 2 n c i)) (unrotFrame σ i)).col⟩
  rw [hv]
  generalize rule (viewR 2 n c i) = a
  obtain ⟨col, mv⟩ := a
  cases mv with
  | stay => rfl
  | step d =>
    have he := rot_nbr n (c i).pos (hc i) (rot 3 (σ i d))
    rw [rot_one_three] at he
    simp only [moveG, unrotFrame]
    rw [he]
    cases nbrPos 2 n (c i).pos (rot 3 (σ i d)) <;> rfl

def unrotSched (σ : ℕ → Fin 2 → Dir → Dir) : ℕ → Fin 2 → Dir → Dir :=
  fun t => unrotFrame (σ t)

lemma step_onGrid (m n : ℕ) (c : GConfig 3 2) (σ : Fin 2 → Dir → Dir)
    (hc : ∀ i, (c i).pos.1 < m ∧ (c i).pos.2 < n) :
    ∀ i, (stepC algorithm m n σ c i).pos.1 < m ∧ (stepC algorithm m n σ c i).pos.2 < n := by
  intro i
  change (moveG m n (c i).pos (rule (viewR m n c i)) (σ i)).pos.1 < m ∧
    (moveG m n (c i).pos (rule (viewR m n c i)) (σ i)).pos.2 < n
  generalize rule (viewR m n c i) = a
  obtain ⟨col, mv⟩ := a
  cases mv with
  | stay => exact hc i
  | step d =>
    simp only [moveG]
    cases h : nbrPos m n (c i).pos (σ i d) with
    | none => exact hc i
    | some q => exact nbr_in m n _ q _ h

lemma source_run_onGrid (n : ℕ) (hn : 3 ≤ n) (σ : ℕ → Fin 2 → Dir → Dir) :
    ∀ t i, (Run 2 n σ t i).pos.1 < 2 ∧ (Run 2 n σ t i).pos.2 < n := by
  intro t
  induction t with
  | zero =>
    intro i
    have h := start_on_grid 2 n (Or.inl ⟨by omega, hn⟩) i
    exact h
  | succ t ih =>
    intro i
    exact step_onGrid 2 n (Run 2 n σ t) (σ t) ih i

lemma rot_start (n : ℕ) (hn : 3 ≤ n) :
    (show GConfig 3 2 from algorithm.start n 2) = rotC (algorithm.start 2 n) := by
  have hn2 : n ≠ 2 := by omega
  funext i
  fin_cases i <;> simp [algorithm, rotC, rotP, hn2, hn]

lemma rot_run (n : ℕ) (hn : 3 ≤ n) (σ : ℕ → Fin 2 → Dir → Dir) :
    ∀ t, Run n 2 σ t = rotC (Run 2 n (unrotSched σ) t) := by
  intro t
  induction t with
  | zero => exact rot_start n hn
  | succ t ih =>
    change stepC algorithm n 2 (σ t) (Run n 2 σ t) =
      rotC (stepC algorithm 2 n (unrotSched σ t) (Run 2 n (unrotSched σ) t))
    rw [ih]
    exact rot_step n _ (source_run_onGrid n hn (unrotSched σ) t) (σ t)

lemma unrot_admissible (n : ℕ) (hn : 3 ≤ n) (σ : ℕ → Fin 2 → Dir → Dir)
    (hσ : AdmissibleC algorithm n 2 σ) : AdmissibleC algorithm 2 n (unrotSched σ) := by
  intro t i
  have hc := source_run_onGrid n hn (unrotSched σ) t
  have hrun := rot_run n hn σ t
  have ha := hσ t i
  rw [show runC algorithm n 2 σ t = Run n 2 σ t from rfl, hrun] at ha
  let c : GConfig 3 2 := Run 2 n (unrotSched σ) t
  have hview := rot_view n c hc i
  have hcan : canonR (nbhdG n 2 (rotC c) (rotP (c i).pos)) = canonR (nbhdG 2 n c (c i).pos) := by
    exact congrArg GView.nb hview
  refine ⟨rots_comp (rot 3) (rot_mem 3) _ ha.1, ?_⟩
  intro d
  have hnb := rot_nbhd n c (fun i => (hc i).1) (c i).pos (hc i) (rot 3 (σ t i d))
  rw [rot_one_three] at hnb
  change nbhdG 2 n c (c i).pos (rot 3 (σ t i d)) = canonR (nbhdG 2 n c (c i).pos) d
  rw [← hnb, ← hcan]
  exact ha.2 d

lemma thin_solves (n : ℕ) (hn : 3 ≤ n) : SolvesC algorithm n 2 := by
  refine ⟨start_on_grid n 2 (Or.inr ⟨hn, rfl⟩), ?_⟩
  intro σ hσ
  have hs := unrot_admissible n hn σ hσ
  obtain ⟨T, hstop, hvis⟩ := source_explores 2 n (by omega) hn (unrotSched σ) hs
  refine ⟨T, ?_, ?_⟩
  · intro t ht
    change Run n 2 σ t = Run n 2 σ T
    rw [rot_run n hn σ t, rot_run n hn σ T, hstop t ht]
  · intro p hp
    obtain ⟨x,y⟩ := p
    change (x,y) ∈ (Finset.range n).product (Finset.range 2) at hp
    have hxy := Finset.mem_product.mp hp
    simp only [Finset.mem_range] at hxy
    have hr : 1-y < 2 := by omega
    obtain ⟨t, ht, i, hi⟩ := hvis (1-y) hr x hxy.1
    simp only [visitedC, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨t, by omega, i, ?_⟩
    change (Run n 2 σ t i).pos = (x,y)
    rw [rot_run n hn σ t]
    change rotP (Run 2 n (unrotSched σ) t i).pos = (x,y)
    rw [hi]
    simp [rotP]
    omega

lemma all_solves (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) : SolvesC algorithm m n := by
  rcases h with ⟨hm, hn⟩ | ⟨hm, rfl⟩
  · exact source_solves m n hm hn
  · exact thin_solves m hm

end MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityRotate
