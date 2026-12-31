module

public import MobilityMatters.Assemble.EnergyDelivery

@[expose] public section

/-!
# Energy delivery on a path with equal budgets: the push frontier and its optimality

Hub task 903 (split). Source: [Anaya2014Convergecast], Section 2.1, Lemma 1 (PDF p. 5): the
**push** strategy, agents in order of position, `b₁ = min(Pos[1], s)`,
`bᵢ = min(fᵢ₋₁, Pos[i])`, `fᵢ = P + 2bᵢ - Pos[i]`. `pushStep P f p` is this update with
`fᵢ₋₁ = f` and `Pos[i] = p`; the `max` with `f` keeps the frontier when the agent cannot reach
the message (the paper excludes such agents by its restriction `|s - Pos[1]| < P`,
`|t - Pos[n]| < P`, p. 5). `pushReach P s ps` is the frontier `fₙ` after the agents at the
positions `ps`, in the order of the list, starting with the message at `s`.

`LineChart w C pt lo hi`: a coordinate `C` on the points of the graph with `|C x - C y| ≤ pdist`
for all valid points, and a section `pt` of `C` on `[lo, hi]` (valid points, nodes sent to
themselves) along which `pdist` is at most the coordinate distance: the graph is the segment
`[lo, hi]` of the line, as in the paper's "line of length ℓ".

| Source | Lean name | Status |
|---|---|---|
| Push frontier (Lemma 1, p. 5) | `pushStep`, `pushReach` | DEFINITION |
| Order of agents by position is the best order (Lemma 1/Remark 1, used for optimality) | `pushReach_le_of_subperm_sorted` | PROVED (pure list inequality; helpers `pushStep_ge`, `pushStep_mono`, `pushStep_swap`, `foldl_pushStep_mono`, `foldl_pushStep_le_erase`) |
-/

namespace MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformPush

open MobilityMatters.Assemble.EnergyDelivery

/-- One step of the **push** strategy ([Anaya2014Convergecast], Lemma 1): the message is at the
frontier `f`, the next agent starts at `p`, each agent has power `P`. -/
noncomputable def pushStep (P f p : ℝ) : ℝ := max f (P + 2 * min f p - p)

/-- The push frontier after the agents at the positions `ps`, in order, from the source `s`. -/
noncomputable def pushReach (P s : ℝ) (ps : List ℝ) : ℝ := ps.foldl (pushStep P) s

/-- The graph of the instance is a **segment of the line** `[lo, hi]` through the coordinate `C`
and its section `pt`. -/
def LineChart (w : EInstance) (C : Pt w.n → ℝ) (pt : ℝ → Pt w.n) (lo hi : ℝ) : Prop :=
  (∀ x y : Pt w.n, x.Valid w → y.Valid w → |C x - C y| ≤ pdist w x y) ∧
  (∀ v : Fin w.n, C (.node v) ∈ Set.Icc lo hi ∧ pt (C (.node v)) = .node v) ∧
  (∀ r ∈ Set.Icc lo hi, (pt r).Valid w ∧ C (pt r) = r) ∧
  (∀ r ∈ Set.Icc lo hi, ∀ r' ∈ Set.Icc lo hi, pdist w (pt r) (pt r') ≤ |r - r'|)

/-- The push step never moves the frontier back. -/
theorem pushStep_ge (P f p : ℝ) : f ≤ pushStep P f p := le_max_left _ _

/-- The push step is monotone in the frontier. -/
theorem pushStep_mono (P p : ℝ) {f f' : ℝ} (h : f ≤ f') : pushStep P f p ≤ pushStep P f' p := by
  unfold pushStep
  exact max_le_max h (by have := min_le_min_right p h; linarith)

/-- Swapping two adjacent agents into position order does not lower the frontier. -/
theorem pushStep_swap (P f : ℝ) {p q : ℝ} (hpq : p ≤ q) :
    pushStep P (pushStep P f q) p ≤ pushStep P (pushStep P f p) q := by
  simp only [pushStep, max_def, min_def]
  split_ifs <;> linarith

/-- The fold of the push step is monotone in the start. -/
theorem foldl_pushStep_mono (P : ℝ) (l : List ℝ) {s s' : ℝ} (h : s ≤ s') :
    l.foldl (pushStep P) s ≤ l.foldl (pushStep P) s' := by
  induction l generalizing s s' with
  | nil => simpa using h
  | cons x t ih => exact ih (pushStep_mono P x h)

/-- Moving a smallest position to the front does not lower the frontier. -/
theorem foldl_pushStep_le_erase (P : ℝ) {a : ℝ} :
    ∀ (l : List ℝ) (s : ℝ), a ∈ l → (∀ x ∈ l, a ≤ x) →
      l.foldl (pushStep P) s ≤ (l.erase a).foldl (pushStep P) (pushStep P s a)
  | [], _, h, _ => by simp at h
  | x :: t, s, hmem, hmin => by
    by_cases hx : x = a
    · subst hx; simp
    · have hat : a ∈ t := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h.symm hx
        · exact h
      have hbeq : (x == a) = false := by simpa using hx
      rw [List.erase_cons, hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
      calc t.foldl (pushStep P) (pushStep P s x)
          ≤ (t.erase a).foldl (pushStep P) (pushStep P (pushStep P s x) a) :=
            foldl_pushStep_le_erase P t _ hat (fun y hy => hmin y (List.mem_cons_of_mem _ hy))
        _ ≤ (t.erase a).foldl (pushStep P) (pushStep P (pushStep P s a) x) :=
            foldl_pushStep_mono P _ (pushStep_swap P s (hmin x (List.mem_cons_self ..)))

/-- **Agents in order of position push farthest**: any sub-multiset of the positions, in any
order, gives a frontier at most the push frontier of all positions sorted. -/
theorem pushReach_le_of_subperm_sorted (P s : ℝ) {l ps : List ℝ} (hsub : l.Subperm ps)
    (hps : ps.Pairwise (· ≤ ·)) : pushReach P s l ≤ pushReach P s ps := by
  induction ps generalizing s l with
  | nil =>
    rw [List.subperm_nil.mp hsub]
  | cons a rest ih =>
    obtain ⟨ha, hrest⟩ := List.pairwise_cons.mp hps
    have hle : ∀ x ∈ l, a ≤ x := fun x hx => by
      rcases List.mem_cons.mp (hsub.subset hx) with h | h
      · exact h ▸ le_refl a
      · exact ha x h
    have hsub' : (l.erase a).Subperm rest := by
      simpa using hsub.erase a
    unfold pushReach at ih ⊢
    rw [List.foldl_cons]
    by_cases hal : a ∈ l
    · exact (foldl_pushStep_le_erase P l s hal hle).trans (ih _ hsub' hrest)
    · rw [List.erase_of_not_mem hal] at hsub'
      exact (ih s hsub' hrest).trans (foldl_pushStep_mono P rest (pushStep_ge P s a))

end MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformPush
