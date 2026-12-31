module

public import MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityCorrect

@[expose] public section

/-! The two boundary turns of Nagahama Algorithm 3.
Each two-round turn is proved for every admissible scheduler frame and either
assignment of robot indices, including the three-column boundary case. -/

namespace MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityTurns
open MobilityMatters.Survey.ExplorationLuminous.GridTwoChirality
open MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityCorrect
open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot Move nbrPos)
open MobilityMatters.Assemble.LuminousGrid (GCell GView GBot GConfig contentG nbhdG countG)
open MobilityMatters.Assemble.LuminousGridVariants (rots canonR viewR stepC moveG)
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

def pair (p q : ℕ × ℕ) (c d : Fin 3) : GConfig 3 2 := fun i =>
  if i = 0 then ⟨p,c⟩ else ⟨q,d⟩

lemma pair_content (p q x : ℕ × ℕ) (c d : Fin 3) :
    contentG (pair p q c d) x = .node
      [(if x=p ∧ c=0 then 1 else 0)+(if x=q ∧ d=0 then 1 else 0),
       (if x=p ∧ c=1 then 1 else 0)+(if x=q ∧ d=1 then 1 else 0),
       (if x=p ∧ c=2 then 1 else 0)+(if x=q ∧ d=2 then 1 else 0)] := by
  simp only [contentG, countG, List.ofFn_succ, List.ofFn_zero, Finset.card_filter, Fin.sum_univ_two]
  simp [pair, eq_comm]

def eastTurn1 (r j : ℕ) : GConfig 3 2 := pair (r,j+1) (r+1,j+1) g g


lemma et0g_n (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j) :
    vacant (nbhdG m (j+2) (eastPair r j) (r,j) 0) = true := by
  simp [vacant, nbhdG, nbrPos, eastPair_content, eastTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma et0g_e (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j) :
    nbhdG m (j+2) (eastPair r j) (r,j) 1 = white := by
  simp [vacant, nbhdG, nbrPos, eastPair_content, eastTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma et0g_s (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j) :
    vacant (nbhdG m (j+2) (eastPair r j) (r,j) 2) = true := by
  simp [vacant, nbhdG, nbrPos, eastPair_content, eastTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma et0g_w (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j) :
    vacant (nbhdG m (j+2) (eastPair r j) (r,j) 3) = true := by
  simp [vacant, nbhdG, nbrPos, eastPair_content, eastTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma et0w_n (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j) :
    vacant (nbhdG m (j+2) (eastPair r j) (r,j+1) 0) = true := by
  simp [vacant, nbhdG, nbrPos, eastPair_content, eastTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma et0w_e (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j) :
    nbhdG m (j+2) (eastPair r j) (r,j+1) 1 = .wall := by
  simp [vacant, nbhdG, nbrPos, eastPair_content, eastTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma et0w_s (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j) :
    nbhdG m (j+2) (eastPair r j) (r,j+1) 2 = empty := by
  simp [vacant, nbhdG, nbrPos, eastPair_content, eastTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma et0w_w (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j) :
    nbhdG m (j+2) (eastPair r j) (r,j+1) 3 = green := by
  simp [vacant, nbhdG, nbrPos, eastPair_content, eastTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma et1g0_n (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j) :
    vacant (nbhdG m (j+2) (eastTurn1 r j) (r,j+1) 0) = true := by
  simp [vacant, nbhdG, nbrPos, eastPair_content, eastTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma et1g0_e (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j) :
    nbhdG m (j+2) (eastTurn1 r j) (r,j+1) 1 = .wall := by
  simp [vacant, nbhdG, nbrPos, eastPair_content, eastTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma et1g0_s (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j) :
    nbhdG m (j+2) (eastTurn1 r j) (r,j+1) 2 = green := by
  simp [vacant, nbhdG, nbrPos, eastPair_content, eastTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma et1g0_w (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j) :
    nbhdG m (j+2) (eastTurn1 r j) (r,j+1) 3 = empty := by
  simp [vacant, nbhdG, nbrPos, eastPair_content, eastTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma et1g1_n (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j) :
    nbhdG m (j+2) (eastTurn1 r j) (r+1,j+1) 0 = green := by
  simp [vacant, nbhdG, nbrPos, eastPair_content, eastTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma et1g1_e (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j) :
    nbhdG m (j+2) (eastTurn1 r j) (r+1,j+1) 1 = .wall := by
  simp [vacant, nbhdG, nbrPos, eastPair_content, eastTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma et1g1_s (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j) :
    vacant (nbhdG m (j+2) (eastTurn1 r j) (r+1,j+1) 2) = true := by
  simp [vacant, nbhdG, nbrPos, eastPair_content, eastTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma et1g1_w (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j) :
    nbhdG m (j+2) (eastTurn1 r j) (r+1,j+1) 3 = empty := by
  simp [vacant, nbhdG, nbrPos, eastPair_content, eastTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma et1g0_self (r j : ℕ) : contentG (eastTurn1 r j) (r,j+1) = green := by
  simp [eastTurn1, pair_content, green, g]
lemma et1g1_self (r j : ℕ) : contentG (eastTurn1 r j) (r+1,j+1) = green := by
  simp [eastTurn1, pair_content, green, g]

lemma eastTurn0_green (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j) :
    sourceRule ⟨g, contentG (eastPair r j) (r,j), nbhdG m (j+2) (eastPair r j) (r,j)⟩ =
      some (g, .step 1) := by
  simp [sourceRule, east_green_self, et0g_n m r j hr hj, et0g_e m r j hr hj,
    et0g_s m r j hr hj, et0g_w m r j hr hj, g, w]

lemma eastTurn0_white (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j) :
    sourceRule ⟨w, contentG (eastPair r j) (r,j+1), nbhdG m (j+2) (eastPair r j) (r,j+1)⟩ =
      some (g, .step 2) := by
  simp [sourceRule, east_white_self, et0w_n m r j hr hj, et0w_e m r j hr hj,
    et0w_s m r j hr hj, et0w_w m r j hr hj, g, w, empty, white, green]

lemma eastTurn1_upper (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j) :
    sourceRule ⟨g, contentG (eastTurn1 r j) (r,j+1), nbhdG m (j+2) (eastTurn1 r j) (r,j+1)⟩ =
      some (g, .step 2) := by
  simp [sourceRule, et1g0_self, et1g0_n m r j hr hj, et1g0_e m r j hr hj,
    et1g0_s m r j hr hj, et1g0_w m r j hr hj, g, w, empty, white, green]
  simp [vacant, green, empty]

lemma eastTurn1_lower (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j) :
    sourceRule ⟨g, contentG (eastTurn1 r j) (r+1,j+1), nbhdG m (j+2) (eastTurn1 r j) (r+1,j+1)⟩ =
      some (b, .step 3) := by
  simp [sourceRule, et1g1_self, et1g1_n m r j hr hj, et1g1_e m r j hr hj,
    et1g1_s m r j hr hj, et1g1_w m r j hr hj, g, w, empty, white, green]

lemma eastTurn0_step (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j)
    (σ : Fin 2 → Dir → Dir)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ d,
      nbhdG m (j+2) (eastPair r j) (eastPair r j i).pos (σ i d) =
      canonR (nbhdG m (j+2) (eastPair r j) (eastPair r j i).pos) d) :
    stepC algorithm m (j+2) σ (eastPair r j) = eastTurn1 r j := by
  have hrot : rot 0 = id := by funext d; fin_cases d <;> decide
  have hr' : r < m := by omega
  funext i
  fin_cases i
  · have hk : sourceRule ⟨(eastPair r j 0).col, contentG (eastPair r j) (eastPair r j 0).pos,
        fun t => nbhdG m (j+2) (eastPair r j) (eastPair r j 0).pos (rot 0 t)⟩ =
        some (g, .step 1) := by
      simpa [eastPair, hrot] using eastTurn0_green m r j hr hj
    exact (stepC_source m (j+2) (eastPair r j) 0 σ (hσ 0).1 (hσ 0).2 0 g 1 hk).trans (by
      simp [moveG, eastPair, eastTurn1, pair, rot, nbrPos, hr', algorithm])
  · have hk : sourceRule ⟨(eastPair r j 1).col, contentG (eastPair r j) (eastPair r j 1).pos,
        fun t => nbhdG m (j+2) (eastPair r j) (eastPair r j 1).pos (rot 0 t)⟩ =
        some (g, .step 2) := by
      simpa [eastPair, hrot] using eastTurn0_white m r j hr hj
    exact (stepC_source m (j+2) (eastPair r j) 1 σ (hσ 1).1 (hσ 1).2 0 g 2 hk).trans (by
      simp [moveG, eastPair, eastTurn1, pair, rot, nbrPos, hr, algorithm])

lemma eastTurn1_step (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j)
    (σ : Fin 2 → Dir → Dir)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ d,
      nbhdG m (j+2) (eastTurn1 r j) (eastTurn1 r j i).pos (σ i d) =
      canonR (nbhdG m (j+2) (eastTurn1 r j) (eastTurn1 r j i).pos) d) :
    stepC algorithm m (j+2) σ (eastTurn1 r j) = westP true (r+1) j := by
  have hrot : rot 0 = id := by funext d; fin_cases d <;> decide
  funext i
  fin_cases i
  · have hk : sourceRule ⟨(eastTurn1 r j 0).col, contentG (eastTurn1 r j) (eastTurn1 r j 0).pos,
        fun t => nbhdG m (j+2) (eastTurn1 r j) (eastTurn1 r j 0).pos (rot 0 t)⟩ =
        some (g, .step 2) := by
      simpa [eastTurn1, pair, hrot] using eastTurn1_upper m r j hr hj
    exact (stepC_source m (j+2) (eastTurn1 r j) 0 σ (hσ 0).1 (hσ 0).2 0 g 2 hk).trans (by
      simp [moveG, eastTurn1, pair, westP, permute, reindex, swap, westPair, rot, nbrPos, hr, algorithm])
  · have hk : sourceRule ⟨(eastTurn1 r j 1).col, contentG (eastTurn1 r j) (eastTurn1 r j 1).pos,
        fun t => nbhdG m (j+2) (eastTurn1 r j) (eastTurn1 r j 1).pos (rot 0 t)⟩ =
        some (b, .step 3) := by
      simpa [eastTurn1, pair, hrot] using eastTurn1_lower m r j hr hj
    exact (stepC_source m (j+2) (eastTurn1 r j) 1 σ (hσ 1).1 (hσ 1).2 0 b 3 hk).trans (by
      simp [moveG, eastTurn1, pair, westP, permute, reindex, swap, westPair, rot, nbrPos, hr, algorithm])

def eastTurnP (s : Bool) (r j : ℕ) : GConfig 3 2 := permute s (eastTurn1 r j)

lemma permute_westP_true (s : Bool) (r j : ℕ) :
    permute s (westP true r j) = westP (!s) r j := by
  cases s <;> simp [westP, permute, reindex_twice]

lemma eastTurn0P_step (s : Bool) (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j)
    (σ : Fin 2 → Dir → Dir)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ d,
      nbhdG m (j+2) (eastP s r j) (eastP s r j i).pos (σ i d) =
      canonR (nbhdG m (j+2) (eastP s r j) (eastP s r j i).pos) d) :
    stepC algorithm m (j+2) σ (eastP s r j) = eastTurnP s r j := by
  have hf := permute_frame s m (j+2) (eastP s r j) σ hσ
  simp only [eastP, permute_twice] at hf
  have h := eastTurn0_step m r j hr hj (permute s σ) hf
  have he := permute_step s m (j+2) (eastPair r j) (permute s σ)
  rw [permute_twice, h] at he
  exact he

lemma eastTurn1P_step (s : Bool) (m r j : ℕ) (hr : r+1 < m) (hj : 0 < j)
    (σ : Fin 2 → Dir → Dir)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ d,
      nbhdG m (j+2) (eastTurnP s r j) (eastTurnP s r j i).pos (σ i d) =
      canonR (nbhdG m (j+2) (eastTurnP s r j) (eastTurnP s r j i).pos) d) :
    stepC algorithm m (j+2) σ (eastTurnP s r j) = westP (!s) (r+1) j := by
  have hf := permute_frame s m (j+2) (eastTurnP s r j) σ hσ
  simp only [eastTurnP, permute_twice] at hf
  have h := eastTurn1_step m r j hr hj (permute s σ) hf
  have he := permute_step s m (j+2) (eastTurn1 r j) (permute s σ)
  rw [permute_twice, h] at he
  exact he.trans (permute_westP_true s (r+1) j)

def westTurn1 (r : ℕ) : GConfig 3 2 := pair (r+1,0) (r,0) b g

lemma wt0b_n (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n) :
    nbhdG m n (westPair r 0) (r,0) 0 = empty := by
  simp [vacant, nbhdG, nbrPos, westPair_content, westTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma wt0b_e (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n) :
    nbhdG m n (westPair r 0) (r,0) 1 = green := by
  simp [vacant, nbhdG, nbrPos, westPair_content, westTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma wt0b_s (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n) :
    nbhdG m n (westPair r 0) (r,0) 2 = empty := by
  simp [vacant, nbhdG, nbrPos, westPair_content, westTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma wt0b_w (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n) :
    nbhdG m n (westPair r 0) (r,0) 3 = .wall := by
  simp [vacant, nbhdG, nbrPos, westPair_content, westTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma wt0g_n (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n) :
    nbhdG m n (westPair r 0) (r,1) 0 = empty := by
  simp [vacant, nbhdG, nbrPos, westPair_content, westTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma wt0g_e (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n) :
    vacant (nbhdG m n (westPair r 0) (r,1) 1) = true := by
  simp [vacant, nbhdG, nbrPos, westPair_content, westTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma wt0g_s (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n) :
    vacant (nbhdG m n (westPair r 0) (r,1) 2) = true := by
  simp [vacant, nbhdG, nbrPos, westPair_content, westTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma wt0g_w (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n) :
    nbhdG m n (westPair r 0) (r,1) 3 = blue := by
  simp [vacant, nbhdG, nbrPos, westPair_content, westTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma wt1b_n (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n) :
    nbhdG m n (westTurn1 r) (r+1,0) 0 = green := by
  simp [vacant, nbhdG, nbrPos, westPair_content, westTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma wt1b_e (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n) :
    nbhdG m n (westTurn1 r) (r+1,0) 1 = empty := by
  simp [vacant, nbhdG, nbrPos, westPair_content, westTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma wt1b_s (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n) :
    vacant (nbhdG m n (westTurn1 r) (r+1,0) 2) = true := by
  simp [vacant, nbhdG, nbrPos, westPair_content, westTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma wt1b_w (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n) :
    nbhdG m n (westTurn1 r) (r+1,0) 3 = .wall := by
  simp [vacant, nbhdG, nbrPos, westPair_content, westTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma wt1g_n (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n) :
    vacant (nbhdG m n (westTurn1 r) (r,0) 0) = true := by
  simp [vacant, nbhdG, nbrPos, westPair_content, westTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma wt1g_e (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n) :
    nbhdG m n (westTurn1 r) (r,0) 1 = empty := by
  simp [vacant, nbhdG, nbrPos, westPair_content, westTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma wt1g_s (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n) :
    nbhdG m n (westTurn1 r) (r,0) 2 = blue := by
  simp [vacant, nbhdG, nbrPos, westPair_content, westTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma wt1g_w (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n) :
    nbhdG m n (westTurn1 r) (r,0) 3 = .wall := by
  simp [vacant, nbhdG, nbrPos, westPair_content, westTurn1, pair_content,
    empty, green, white, blue, g, w, b]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma wt1b_self (r : ℕ) : contentG (westTurn1 r) (r+1,0) = blue := by
  simp [westTurn1, pair_content, blue, g, b]
lemma wt1g_self (r : ℕ) : contentG (westTurn1 r) (r,0) = green := by
  simp [westTurn1, pair_content, green, g, b]

lemma westTurn0_blue (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n) :
    sourceRule ⟨b, contentG (westPair r 0) (r,0), nbhdG m n (westPair r 0) (r,0)⟩ =
      some (b, .step 2) := by
  simp [sourceRule, west_blue_self, wt0b_n m n r hr0 hr hn, wt0b_e m n r hr0 hr hn,
    wt0b_s m n r hr0 hr hn, wt0b_w m n r hr0 hr hn, g, w, b, empty]

lemma westTurn0_green (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n) :
    sourceRule ⟨g, contentG (westPair r 0) (r,1), nbhdG m n (westPair r 0) (r,1)⟩ =
      some (g, .step 3) := by
  have he := wt0g_e m n r hr0 hr hn
  have hs := wt0g_s m n r hr0 hr hn
  simp [vacant, empty] at he hs
  simpa only [Nat.zero_add] using (show
    sourceRule ⟨g, contentG (westPair r 0) (r,0+1), nbhdG m n (westPair r 0) (r,1)⟩ =
      some (g, .step 3) by
    simp [sourceRule, west_green_self, wt0g_n m n r hr0 hr hn,
      wt0g_w m n r hr0 hr hn, g, w, b, vacant, empty, green, white, blue, he, hs])

lemma westTurn1_blue (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n) :
    sourceRule ⟨b, contentG (westTurn1 r) (r+1,0), nbhdG m n (westTurn1 r) (r+1,0)⟩ =
      some (w, .step 1) := by
  simp [sourceRule, wt1b_self, wt1b_n m n r hr0 hr hn, wt1b_e m n r hr0 hr hn,
    wt1b_s m n r hr0 hr hn, wt1b_w m n r hr0 hr hn, g, w, b, empty, green]

lemma westTurn1_green (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n) :
    sourceRule ⟨g, contentG (westTurn1 r) (r,0), nbhdG m n (westTurn1 r) (r,0)⟩ =
      some (g, .step 2) := by
  have hn' := wt1g_n m n r hr0 hr hn
  simp [vacant, empty] at hn'
  simp [sourceRule, wt1g_self, wt1g_e m n r hr0 hr hn,
    wt1g_s m n r hr0 hr hn, wt1g_w m n r hr0 hr hn, g, w, b, vacant, empty, green, white, blue, hn']

lemma westTurn0_step (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n)
    (σ : Fin 2 → Dir → Dir)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ d,
      nbhdG m n (westPair r 0) (westPair r 0 i).pos (σ i d) =
      canonR (nbhdG m n (westPair r 0) (westPair r 0 i).pos) d) :
    stepC algorithm m n σ (westPair r 0) = westTurn1 r := by
  have hrot : rot 0 = id := by funext d; fin_cases d <;> decide
  have hr' : r < m := by omega
  funext i
  fin_cases i
  · have hk : sourceRule ⟨(westPair r 0 0).col, contentG (westPair r 0) (westPair r 0 0).pos,
        fun t => nbhdG m n (westPair r 0) (westPair r 0 0).pos (rot 0 t)⟩ =
        some (b, .step 2) := by
      simpa [westPair, hrot] using westTurn0_blue m n r hr0 hr hn
    exact (stepC_source m n (westPair r 0) 0 σ (hσ 0).1 (hσ 0).2 0 b 2 hk).trans (by
      simp [moveG, westPair, westTurn1, pair, rot, nbrPos, hr, algorithm, show 0 < n by omega])
  · have hk : sourceRule ⟨(westPair r 0 1).col, contentG (westPair r 0) (westPair r 0 1).pos,
        fun t => nbhdG m n (westPair r 0) (westPair r 0 1).pos (rot 0 t)⟩ =
        some (g, .step 3) := by
      simpa [westPair, hrot] using westTurn0_green m n r hr0 hr hn
    exact (stepC_source m n (westPair r 0) 1 σ (hσ 1).1 (hσ 1).2 0 g 3 hk).trans (by
      simp [moveG, westPair, westTurn1, pair, rot, nbrPos, hr', algorithm, show 0 < n by omega])

lemma westTurn1_step (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n)
    (σ : Fin 2 → Dir → Dir)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ d,
      nbhdG m n (westTurn1 r) (westTurn1 r i).pos (σ i d) =
      canonR (nbhdG m n (westTurn1 r) (westTurn1 r i).pos) d) :
    stepC algorithm m n σ (westTurn1 r) = eastP true (r+1) 0 := by
  have hrot : rot 0 = id := by funext d; fin_cases d <;> decide
  funext i
  fin_cases i
  · have hk : sourceRule ⟨(westTurn1 r 0).col, contentG (westTurn1 r) (westTurn1 r 0).pos,
        fun t => nbhdG m n (westTurn1 r) (westTurn1 r 0).pos (rot 0 t)⟩ =
        some (w, .step 1) := by
      simpa [westTurn1, pair, hrot] using westTurn1_blue m n r hr0 hr hn
    exact (stepC_source m n (westTurn1 r) 0 σ (hσ 0).1 (hσ 0).2 0 w 1 hk).trans (by
      simp [moveG, westTurn1, pair, eastP, permute, reindex, swap, eastPair, rot, nbrPos, hr, algorithm, show 1 < n by omega])
  · have hk : sourceRule ⟨(westTurn1 r 1).col, contentG (westTurn1 r) (westTurn1 r 1).pos,
        fun t => nbhdG m n (westTurn1 r) (westTurn1 r 1).pos (rot 0 t)⟩ =
        some (g, .step 2) := by
      simpa [westTurn1, pair, hrot] using westTurn1_green m n r hr0 hr hn
    exact (stepC_source m n (westTurn1 r) 1 σ (hσ 1).1 (hσ 1).2 0 g 2 hk).trans (by
      simp [moveG, westTurn1, pair, eastP, permute, reindex, swap, eastPair, rot, nbrPos, hr, algorithm, show 0 < n by omega])

def westTurnP (s : Bool) (r : ℕ) : GConfig 3 2 := permute s (westTurn1 r)

lemma permute_eastP_true (s : Bool) (r j : ℕ) :
    permute s (eastP true r j) = eastP (!s) r j := by
  cases s <;> simp [eastP, permute, reindex_twice]

lemma westTurn0P_step (s : Bool) (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n)
    (σ : Fin 2 → Dir → Dir)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ d,
      nbhdG m n (westP s r 0) (westP s r 0 i).pos (σ i d) =
      canonR (nbhdG m n (westP s r 0) (westP s r 0 i).pos) d) :
    stepC algorithm m n σ (westP s r 0) = westTurnP s r := by
  have hf := permute_frame s m n (westP s r 0) σ hσ
  simp only [westP, permute_twice] at hf
  have h := westTurn0_step m n r hr0 hr hn (permute s σ) hf
  have he := permute_step s m n (westPair r 0) (permute s σ)
  rw [permute_twice, h] at he
  exact he

lemma westTurn1P_step (s : Bool) (m n r : ℕ) (hr0 : 0 < r) (hr : r+1 < m) (hn : 3 ≤ n)
    (σ : Fin 2 → Dir → Dir)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ d,
      nbhdG m n (westTurnP s r) (westTurnP s r i).pos (σ i d) =
      canonR (nbhdG m n (westTurnP s r) (westTurnP s r i).pos) d) :
    stepC algorithm m n σ (westTurnP s r) = eastP (!s) (r+1) 0 := by
  have hf := permute_frame s m n (westTurnP s r) σ hσ
  simp only [westTurnP, permute_twice] at hf
  have h := westTurn1_step m n r hr0 hr hn (permute s σ) hf
  have he := permute_step s m n (westTurn1 r) (permute s σ)
  rw [permute_twice, h] at he
  exact he.trans (permute_eastP_true s (r+1) 0)

end MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityTurns
