module

public import MobilityMatters.Survey.ExplorationLuminous.GridTwoChirality

@[expose] public section

/-! Robot-index relabelling for the two-robot chirality-grid algorithm.
Swapping indices preserves views and commutes with every FSYNC step. The straight
sweep transitions are therefore available with either assignment of robot indices. -/

namespace MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityCorrect

open MobilityMatters.Survey.ExplorationLuminous.GridTwoChirality
open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot Move nbrPos allNodes)
open MobilityMatters.Assemble.LuminousGrid (GCell GView GBot GConfig contentG nbhdG countG)
open MobilityMatters.Assemble.LuminousGridVariants (rots canonR viewR stepC moveG runC AdmissibleC SolvesC visitedC)

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def swap (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

def reindex {α : Type} (c : Fin 2 → α) (i : Fin 2) : α := c (swap i)

lemma swap_swap (i : Fin 2) : swap (swap i) = i := by
  fin_cases i <;> rfl

lemma reindex_twice {α : Type} (c : Fin 2 → α) : reindex (reindex c) = c := by
  funext i
  simp [reindex, swap_swap]

lemma reindex_content (c : GConfig 3 2) (p : ℕ × ℕ) :
    contentG (reindex c) p = contentG c p := by
  simp only [contentG, countG, List.ofFn_succ, List.ofFn_zero, Finset.card_filter, Fin.sum_univ_two]
  simp [reindex, swap, Nat.add_comm]

lemma reindex_nbhd (m n : ℕ) (c : GConfig 3 2) (p : ℕ × ℕ) :
    nbhdG m n (reindex c) p = nbhdG m n c p := by
  funext d
  simp only [nbhdG]
  cases nbrPos m n p d <;> simp [reindex_content]

lemma reindex_view (m n : ℕ) (c : GConfig 3 2) (i : Fin 2) :
    viewR m n (reindex c) i = viewR m n c (swap i) := by
  simp [viewR, reindex, reindex_content, reindex_nbhd]

lemma reindex_step (m n : ℕ) (c : GConfig 3 2) (σ : Fin 2 → Dir → Dir) :
    stepC algorithm m n (reindex σ) (reindex c) = reindex (stepC algorithm m n σ c) := by
  change (show GConfig 3 2 from stepC algorithm m n (reindex σ) (reindex c)) =
    (show GConfig 3 2 from reindex (stepC algorithm m n σ c))
  funext i
  simp only [reindex]
  change moveG m n (c (swap i)).pos (rule (viewR m n (reindex c) i)) (σ (swap i)) =
    moveG m n (c (swap i)).pos (rule (viewR m n c (swap i))) (σ (swap i))
  rw [reindex_view]

lemma reindex_frame (m n : ℕ) (c : GConfig 3 2) (σ : Fin 2 → Dir → Dir)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ d, nbhdG m n c (c i).pos (σ i d) =
      canonR (nbhdG m n c (c i).pos) d) :
    ∀ i, reindex σ i ∈ rots ∧ ∀ d, nbhdG m n (reindex c) (reindex c i).pos (reindex σ i d) =
      canonR (nbhdG m n (reindex c) (reindex c i).pos) d := by
  intro i
  simpa only [reindex, reindex_nbhd] using hσ (swap i)

def permute {α : Type} (s : Bool) (v : Fin 2 → α) : Fin 2 → α :=
  if s then reindex v else v

lemma permute_twice {α : Type} (s : Bool) (v : Fin 2 → α) : permute s (permute s v) = v := by
  cases s <;> simp [permute, reindex_twice]

lemma permute_step (s : Bool) (m n : ℕ) (c : GConfig 3 2) (σ : Fin 2 → Dir → Dir) :
    stepC algorithm m n (permute s σ) (permute s c) = permute s (stepC algorithm m n σ c) := by
  cases s
  · rfl
  · exact reindex_step m n c σ

lemma permute_frame (s : Bool) (m n : ℕ) (c : GConfig 3 2) (σ : Fin 2 → Dir → Dir)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ d, nbhdG m n c (c i).pos (σ i d) =
      canonR (nbhdG m n c (c i).pos) d) :
    ∀ i, permute s σ i ∈ rots ∧ ∀ d,
      nbhdG m n (permute s c) (permute s c i).pos (permute s σ i d) =
        canonR (nbhdG m n (permute s c) (permute s c i).pos) d := by
  cases s
  · exact hσ
  · exact reindex_frame m n c σ hσ

def eastP (s : Bool) (r j : ℕ) : GConfig 3 2 := permute s (eastPair r j)
def westP (s : Bool) (r j : ℕ) : GConfig 3 2 := permute s (westPair r j)

lemma eastP_step (s : Bool) (m n r j : ℕ) (hr : r < m) (hj : j + 2 < n)
    (σ : Fin 2 → Dir → Dir)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ d,
      nbhdG m n (eastP s r j) (eastP s r j i).pos (σ i d) =
      canonR (nbhdG m n (eastP s r j) (eastP s r j i).pos) d) :
    stepC algorithm m n σ (eastP s r j) = eastP s r (j+1) := by
  have hf := permute_frame s m n (eastP s r j) σ hσ
  simp only [eastP, permute_twice] at hf
  have h := east_step m n r j hr hj (permute s σ) hf
  have he := permute_step s m n (eastPair r j) (permute s σ)
  rw [permute_twice, h] at he
  exact he

lemma westP_step (s : Bool) (m n r j : ℕ) (hr0 : 0 < r) (hr : r < m)
    (hj0 : 0 < j) (hj : j + 1 < n) (σ : Fin 2 → Dir → Dir)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ d,
      nbhdG m n (westP s r j) (westP s r j i).pos (σ i d) =
      canonR (nbhdG m n (westP s r j) (westP s r j i).pos) d) :
    stepC algorithm m n σ (westP s r j) = westP s r (j-1) := by
  have hf := permute_frame s m n (westP s r j) σ hσ
  simp only [westP, permute_twice] at hf
  have h := west_step m n r j hr0 hr hj0 hj (permute s σ) hf
  have he := permute_step s m n (westPair r j) (permute s σ)
  rw [permute_twice, h] at he
  exact he

end MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityCorrect
