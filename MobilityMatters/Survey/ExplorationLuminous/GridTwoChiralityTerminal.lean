module

public import MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityTurns

@[expose] public section

/-! Last-row transitions of Nagahama Algorithm 3.
At either edge, the leading robot stays while the other joins it. The earlier
tower theorem then gives permanent stopping. -/

namespace MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityTerminal
open MobilityMatters.Survey.ExplorationLuminous.GridTwoChirality
open MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityCorrect
open MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityTurns
open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot Move nbrPos)
open MobilityMatters.Assemble.LuminousGrid (GCell GView GBot GConfig contentG nbhdG countG)
open MobilityMatters.Assemble.LuminousGridVariants (rots canonR canonFrameR canonFrameR_spec viewR stepC moveG)
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

lemma rot_comp (i j : Dir) : ∃ k : Dir, ∀ d, rot i (rot j d) = rot k d := by
  fin_cases i <;> fin_cases j <;> decide +kernel

lemma rule_idle (v : GView 3)
    (hall : ∀ k : Dir, sourceRule ⟨v.own,v.self,fun j => v.nb (rot k j)⟩ = none) :
    rule ⟨v.own,v.self,canonR v.nb⟩ = (v.own, .stay) := by
  obtain ⟨k, hk⟩ := rotation_of_mem _ (canonFrameR_spec v.nb).1
  have hv : canonR v.nb = fun d => v.nb (rot k d) := by
    funext d
    rw [← (canonFrameR_spec v.nb).2 d, hk]
  have hn (j : Dir) : sourceRule ⟨v.own, v.self, fun d => v.nb (rot k (rot j d))⟩ = none := by
    obtain ⟨l, hl⟩ := rot_comp k j
    have he : (fun d => v.nb (rot k (rot j d))) = (fun d => v.nb (rot l d)) := by
      funext d; rw [hl]
    rw [he]
    exact hall l
  rw [hv]
  simp [rule, sourceOnRotations, rots, hn]

lemma elg_n (r j : ℕ) (hr : 0 < r) (hj : 0 < j) :
    nbhdG (r+1) (j+2) (eastPair r j) (r,j) 0 = empty := by
  simp [nbhdG, nbrPos, eastPair_content, empty, green, white, blue]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma elg_e (r j : ℕ) (hr : 0 < r) (hj : 0 < j) :
    nbhdG (r+1) (j+2) (eastPair r j) (r,j) 1 = white := by
  simp [nbhdG, nbrPos, eastPair_content, empty, green, white, blue]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma elg_s (r j : ℕ) (hr : 0 < r) (hj : 0 < j) :
    nbhdG (r+1) (j+2) (eastPair r j) (r,j) 2 = .wall := by
  simp [nbhdG, nbrPos, eastPair_content, empty, green, white, blue]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma elg_w (r j : ℕ) (hr : 0 < r) (hj : 0 < j) :
    nbhdG (r+1) (j+2) (eastPair r j) (r,j) 3 = empty := by
  simp [nbhdG, nbrPos, eastPair_content, empty, green, white, blue]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma elw_n (r j : ℕ) (hr : 0 < r) (hj : 0 < j) :
    nbhdG (r+1) (j+2) (eastPair r j) (r,j+1) 0 = empty := by
  simp [nbhdG, nbrPos, eastPair_content, empty, green, white, blue]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma elw_e (r j : ℕ) (hr : 0 < r) (hj : 0 < j) :
    nbhdG (r+1) (j+2) (eastPair r j) (r,j+1) 1 = .wall := by
  simp [nbhdG, nbrPos, eastPair_content, empty, green, white, blue]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma elw_s (r j : ℕ) (hr : 0 < r) (hj : 0 < j) :
    nbhdG (r+1) (j+2) (eastPair r j) (r,j+1) 2 = .wall := by
  simp [nbhdG, nbrPos, eastPair_content, empty, green, white, blue]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma elw_w (r j : ℕ) (hr : 0 < r) (hj : 0 < j) :
    nbhdG (r+1) (j+2) (eastPair r j) (r,j+1) 3 = green := by
  simp [nbhdG, nbrPos, eastPair_content, empty, green, white, blue]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma east_last_green (r j : ℕ) (hr : 0 < r) (hj : 0 < j) :
    sourceRule ⟨g, contentG (eastPair r j) (r,j), nbhdG (r+1) (j+2) (eastPair r j) (r,j)⟩ =
      some (g, .step 1) := by
  simp [sourceRule, east_green_self, elg_n r j hr hj, elg_e r j hr hj,
    elg_s r j hr hj, elg_w r j hr hj, vacant, empty, green, white, g, w]

lemma east_last_white_idle (r j : ℕ) (hr : 0 < r) (hj : 0 < j) :
    rule ⟨w, contentG (eastPair r j) (r,j+1),
      canonR (nbhdG (r+1) (j+2) (eastPair r j) (r,j+1))⟩ = (w, .stay) := by
  have hn : nbhdG (r+1) (j+2) (eastPair r j) (r,j+1) = ![empty, .wall, .wall, green] := by
    funext d
    fin_cases d
    · exact elw_n r j hr hj
    · exact elw_e r j hr hj
    · exact elw_s r j hr hj
    · exact elw_w r j hr hj
  rw [east_white_self, hn]
  apply rule_idle ⟨w, white, ![empty, .wall, .wall, green]⟩
  intro k
  fin_cases k <;> decide +kernel

lemma east_last_step (r j : ℕ) (hr : 0 < r) (hj : 0 < j) (σ : Fin 2 → Dir → Dir)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ d,
      nbhdG (r+1) (j+2) (eastPair r j) (eastPair r j i).pos (σ i d) =
      canonR (nbhdG (r+1) (j+2) (eastPair r j) (eastPair r j i).pos) d) :
    stepC algorithm (r+1) (j+2) σ (eastPair r j) = pair (r,j+1) (r,j+1) g w := by
  have hrot : rot 0 = id := by funext d; fin_cases d <;> decide
  funext i
  fin_cases i
  · have hk : sourceRule ⟨(eastPair r j 0).col, contentG (eastPair r j) (eastPair r j 0).pos,
        fun t => nbhdG (r+1) (j+2) (eastPair r j) (eastPair r j 0).pos (rot 0 t)⟩ =
        some (g, .step 1) := by
      simpa [eastPair, hrot] using east_last_green r j hr hj
    exact (stepC_source (r+1) (j+2) (eastPair r j) 0 σ (hσ 0).1 (hσ 0).2 0 g 1 hk).trans (by
      simp [moveG, eastPair, pair, rot, nbrPos, algorithm])
  · have hidle := east_last_white_idle r j hr hj
    have he : rule (viewR (r+1) (j+2) (eastPair r j) 1) = (w,.stay) := by
      simpa [viewR, eastPair] using hidle
    change moveG (r+1) (j+2) (eastPair r j 1).pos (rule (viewR (r+1) (j+2) (eastPair r j) 1)) (σ 1) = _
    rw [he]
    simp [moveG, eastPair, pair, algorithm]

lemma wlb_n (n r : ℕ) (hr : 0 < r) (hn : 3 ≤ n) :
    nbhdG (r+1) n (westPair r 0) (r,0) 0 = empty := by
  simp [nbhdG, nbrPos, westPair_content, empty, green, white, blue]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma wlb_e (n r : ℕ) (hr : 0 < r) (hn : 3 ≤ n) :
    nbhdG (r+1) n (westPair r 0) (r,0) 1 = green := by
  simp [nbhdG, nbrPos, westPair_content, empty, green, white, blue]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma wlb_s (n r : ℕ) (hr : 0 < r) (hn : 3 ≤ n) :
    nbhdG (r+1) n (westPair r 0) (r,0) 2 = .wall := by
  simp [nbhdG, nbrPos, westPair_content, empty, green, white, blue]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma wlb_w (n r : ℕ) (hr : 0 < r) (hn : 3 ≤ n) :
    nbhdG (r+1) n (westPair r 0) (r,0) 3 = .wall := by
  simp [nbhdG, nbrPos, westPair_content, empty, green, white, blue]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma wlg_n (n r : ℕ) (hr : 0 < r) (hn : 3 ≤ n) :
    nbhdG (r+1) n (westPair r 0) (r,1) 0 = empty := by
  simp [nbhdG, nbrPos, westPair_content, empty, green, white, blue]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma wlg_e (n r : ℕ) (hr : 0 < r) (hn : 3 ≤ n) :
    nbhdG (r+1) n (westPair r 0) (r,1) 1 = empty := by
  simp [nbhdG, nbrPos, westPair_content, empty, green, white, blue]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma wlg_s (n r : ℕ) (hr : 0 < r) (hn : 3 ≤ n) :
    nbhdG (r+1) n (westPair r 0) (r,1) 2 = .wall := by
  simp [nbhdG, nbrPos, westPair_content, empty, green, white, blue]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma wlg_w (n r : ℕ) (hr : 0 < r) (hn : 3 ≤ n) :
    nbhdG (r+1) n (westPair r 0) (r,1) 3 = blue := by
  simp [nbhdG, nbrPos, westPair_content, empty, green, white, blue]
  repeat' (split_ifs <;> simp_all [Prod.mk.injEq])
  all_goals omega

lemma west_last_green (n r : ℕ) (hr : 0 < r) (hn : 3 ≤ n) :
    sourceRule ⟨g, contentG (westPair r 0) (r,1), nbhdG (r+1) n (westPair r 0) (r,1)⟩ =
      some (g, .step 3) := by
  have hself := west_green_self r 0
  simp only [Nat.zero_add] at hself
  simp [sourceRule, hself, wlg_n n r hr hn, wlg_e n r hr hn,
    wlg_s n r hr hn, wlg_w n r hr hn, vacant, empty, green, white, blue, g, w, b]

lemma west_last_blue_idle (n r : ℕ) (hr : 0 < r) (hn : 3 ≤ n) :
    rule ⟨b, contentG (westPair r 0) (r,0), canonR (nbhdG (r+1) n (westPair r 0) (r,0))⟩ =
      (b, .stay) := by
  have hv : nbhdG (r+1) n (westPair r 0) (r,0) = ![empty, green, .wall, .wall] := by
    funext d
    fin_cases d
    · exact wlb_n n r hr hn
    · exact wlb_e n r hr hn
    · exact wlb_s n r hr hn
    · exact wlb_w n r hr hn
  rw [west_blue_self, hv]
  apply rule_idle ⟨b, blue, ![empty, green, .wall, .wall]⟩
  intro k
  fin_cases k <;> decide +kernel

lemma west_last_step (n r : ℕ) (hr : 0 < r) (hn : 3 ≤ n) (σ : Fin 2 → Dir → Dir)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ d,
      nbhdG (r+1) n (westPair r 0) (westPair r 0 i).pos (σ i d) =
      canonR (nbhdG (r+1) n (westPair r 0) (westPair r 0 i).pos) d) :
    stepC algorithm (r+1) n σ (westPair r 0) = pair (r,0) (r,0) b g := by
  have hrot : rot 0 = id := by funext d; fin_cases d <;> decide
  funext i
  fin_cases i
  · have hidle := west_last_blue_idle n r hr hn
    have he : rule (viewR (r+1) n (westPair r 0) 0) = (b,.stay) := by
      simpa [viewR, westPair] using hidle
    change moveG (r+1) n (westPair r 0 0).pos (rule (viewR (r+1) n (westPair r 0) 0)) (σ 0) = _
    rw [he]
    simp [moveG, westPair, pair, algorithm]
  · have hk : sourceRule ⟨(westPair r 0 1).col, contentG (westPair r 0) (westPair r 0 1).pos,
        fun t => nbhdG (r+1) n (westPair r 0) (westPair r 0 1).pos (rot 0 t)⟩ =
        some (g, .step 3) := by
      simpa [westPair, hrot] using west_last_green n r hr hn
    exact (stepC_source (r+1) n (westPair r 0) 1 σ (hσ 1).1 (hσ 1).2 0 g 3 hk).trans (by
      simp [moveG, westPair, pair, rot, nbrPos, algorithm, show 0 < n by omega])

lemma east_lastP_step (s : Bool) (r j : ℕ) (hr : 0 < r) (hj : 0 < j) (σ : Fin 2 → Dir → Dir)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ d,
      nbhdG (r+1) (j+2) (eastP s r j) (eastP s r j i).pos (σ i d) =
      canonR (nbhdG (r+1) (j+2) (eastP s r j) (eastP s r j i).pos) d) :
    stepC algorithm (r+1) (j+2) σ (eastP s r j) = permute s (pair (r,j+1) (r,j+1) g w) := by
  have hf := permute_frame s (r+1) (j+2) (eastP s r j) σ hσ
  simp only [eastP, permute_twice] at hf
  have h := east_last_step r j hr hj (permute s σ) hf
  have he := permute_step s (r+1) (j+2) (eastPair r j) (permute s σ)
  rw [permute_twice, h] at he
  exact he

lemma west_lastP_step (s : Bool) (n r : ℕ) (hr : 0 < r) (hn : 3 ≤ n) (σ : Fin 2 → Dir → Dir)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ d,
      nbhdG (r+1) n (westP s r 0) (westP s r 0 i).pos (σ i d) =
      canonR (nbhdG (r+1) n (westP s r 0) (westP s r 0 i).pos) d) :
    stepC algorithm (r+1) n σ (westP s r 0) = permute s (pair (r,0) (r,0) b g) := by
  have hf := permute_frame s (r+1) n (westP s r 0) σ hσ
  simp only [westP, permute_twice] at hf
  have h := west_last_step n r hr hn (permute s σ) hf
  have he := permute_step s (r+1) n (westPair r 0) (permute s σ)
  rw [permute_twice, h] at he
  exact he

end MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityTerminal
