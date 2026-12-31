module

public import MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformPush

@[expose] public section

/-!
# Energy delivery on a line: no schedule carries the message beyond a push frontier

Hub task 903 (split). [Anaya2014Convergecast] Lemma 1 (PDF p. 5), optimality half (Remark 1):
on a line, every carry strategy with power `P` per agent reaches at most the push frontier of
the agents that take part, in the order in which they first pick the message up.

| Source | Lean name | Status |
|---|---|---|
| Every feasible schedule ends at most at a push frontier of distinct agents (Lemma 1, p. 5) | `feasible_tgt_le_pushReach` | PROVED (helpers `upFrontier`, `upFrontier_append`, `le_pushStep_of_le`, `abs_le_routeLen`, `le_of_routeLen_le`, `itinerary_valid`, `upper_aux`; uses only the first conjunct of `LineChart`) |
-/

namespace MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformUpper

open MobilityMatters.Assemble.EnergyDelivery
open MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformPush

/-- The push frontier of the agents `l` (in order) from the source, with positions read
through the coordinate `C`. -/
noncomputable def upFrontier (w : EInstance) (P : ℝ) (C : Pt w.n → ℝ) (l : List (Fin w.k)) : ℝ :=
  pushReach P (C (.node w.src)) (l.map fun i => C (.node (w.start i)))

/-- Appending one agent `i` to the list `l` advances the push frontier by one push step: for any instance `w`, power `P`, coordinate `C` and agent `i`, `upFrontier w P C (l ++ [i])` equals `pushStep P (upFrontier w P C l) (C (.node (w.start i)))`. Follows by unfolding `upFrontier` and `pushReach` and using `List.foldl_append`. -/
theorem upFrontier_append (w : EInstance) (P : ℝ) (C : Pt w.n → ℝ) (l : List (Fin w.k))
    (i : Fin w.k) :
    upFrontier w P C (l ++ [i]) = pushStep P (upFrontier w P C l) (C (.node (w.start i))) := by
  simp [upFrontier, pushReach, List.foldl_append]

/-- `a ↦ P + a - |p - a|` lies below the push step from any frontier `H ≥ a`. -/
theorem le_pushStep_of_le (P a H p : ℝ) (h : a ≤ H) : P + a - |p - a| ≤ pushStep P H p := by
  refine le_trans ?_ (le_max_right _ _)
  have h2 := le_abs_self (p - a)
  have h3 := neg_abs_le (p - a)
  rcases le_total H p with h1 | h1
  · rw [min_eq_left h1]; linarith
  · rw [min_eq_right h1]; linarith

/-- Along a route of valid points, the route length from its first point bounds the coordinate
distance to every later point. -/
theorem abs_le_routeLen (w : EInstance) {C : Pt w.n → ℝ}
    (hC1 : ∀ x y : Pt w.n, x.Valid w → y.Valid w → |C x - C y| ≤ pdist w x y) :
    ∀ (rest : List (Pt w.n)) (a : Pt w.n), (∀ x ∈ a :: rest, x.Valid w) →
      ∀ b ∈ a :: rest, |C a - C b| ≤ routeLen w (a :: rest)
  | [], a, _, b, hb => by
    rw [List.mem_singleton.mp hb, sub_self, abs_zero]
    simp [routeLen]
  | y :: r, a, hv, b, hb => by
    have ih := abs_le_routeLen w hC1 r y (fun x hx => hv x (List.mem_cons_of_mem _ hx))
    have hay := hC1 a y (hv a (by simp)) (hv y (by simp))
    rw [routeLen]
    rcases List.mem_cons.mp hb with h | hb'
    · subst h
      have := ih y (by simp)
      have := abs_nonneg (C b - C y)
      have := abs_nonneg (C y - C y)
      rw [sub_self, abs_zero]
      linarith
    · have := ih b hb'
      have := abs_sub_le (C a) (C y) (C b)
      linarith

/-- An agent with route length at most `P` from `x` through `a` never takes a point beyond
`P + C a - |C x - C a|`. -/
theorem le_of_routeLen_le (w : EInstance) {C : Pt w.n → ℝ}
    (hC1 : ∀ x y : Pt w.n, x.Valid w → y.Valid w → |C x - C y| ≤ pdist w x y) (P : ℝ)
    (x a : Pt w.n) (rest : List (Pt w.n)) (hv : ∀ y ∈ x :: a :: rest, y.Valid w)
    (hR : routeLen w (x :: a :: rest) ≤ P) :
    ∀ b ∈ a :: rest, C b ≤ P + C a - |C x - C a| := by
  intro b hb
  have h1 := abs_le_routeLen w hC1 rest a (fun y hy => hv y (List.mem_cons_of_mem _ hy)) b hb
  have h2 := hC1 x a (hv x (by simp)) (hv a (by simp))
  rw [routeLen] at hR
  have h3 := le_abs_self (C b - C a)
  rw [abs_sub_comm] at h3
  linarith

/-- Every point of an itinerary is valid when the legs are. -/
theorem itinerary_valid (w : EInstance) (S : Schedule w.n w.k)
    (hv : ∀ l ∈ S, l.pick.Valid w ∧ l.drop.Valid w) (i : Fin w.k) :
    ∀ x ∈ itinerary w S i, x.Valid w := by
  intro x hx
  simp only [itinerary, List.mem_cons, List.mem_flatMap, List.mem_filter] at hx
  rcases hx with rfl | ⟨L, ⟨hL, _⟩, hx⟩
  · trivial
  · simp only [List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [(hv L hL).1, (hv L hL).2]

/-- The walk along the legs: the invariant of the frontier of the agents met so far. -/
theorem upper_aux (w : EInstance) (P : ℝ) (hP : ∀ i, w.budget i = P) {C : Pt w.n → ℝ}
    (hC1 : ∀ x y : Pt w.n, x.Valid w → y.Valid w → |C x - C y| ≤ pdist w x y)
    (S : Schedule w.n w.k) (hS : Feasible w 1 S) :
    ∀ (S₂ S₁ : Schedule w.n w.k) (p : Pt w.n) (l : List (Fin w.k)),
      S₁ ++ S₂ = S → ChainFrom w p S₂ → l.Nodup → (∀ L ∈ S₁, L.agent ∈ l) →
      (∀ i ∈ l, ∀ b ∈ (itinerary w S i).tail, C b ≤ upFrontier w P C l) →
      C p ≤ upFrontier w P C l →
      ∃ l' : List (Fin w.k), l'.Nodup ∧ C (.node w.tgt) ≤ upFrontier w P C l'
  | [], _, p, l, _, hch, hnd, _, _, hp => by
    have h : p = .node w.tgt := hch
    exact ⟨l, hnd, h ▸ hp⟩
  | L :: S₂, S₁, p, l, hS₁, hch, hnd, hag, hinv, hp => by
    obtain ⟨hpick, hch'⟩ : L.pick = p ∧ ChainFrom w L.drop S₂ := hch
    have hS' : (S₁ ++ [L]) ++ S₂ = S := by simpa using hS₁
    have hLS : L ∈ S := by rw [← hS₁]; simp
    have hdrop : L.drop ∈ (itinerary w S L.agent).tail := by
      simp only [itinerary, List.tail_cons, List.mem_flatMap, List.mem_filter]
      exact ⟨L, ⟨hLS, by simp⟩, by simp⟩
    by_cases hi : L.agent ∈ l
    · refine upper_aux w P hP hC1 S hS S₂ (S₁ ++ [L]) L.drop l hS' hch' hnd ?_ hinv
        (hinv _ hi _ hdrop)
      intro L' hL'
      rcases List.mem_append.mp hL' with h | h
      · exact hag L' h
      · rw [List.mem_singleton.mp h]; exact hi
    · have hnil : S₁.filter (fun l => decide (l.agent = L.agent)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro L' hL' h
        simp only [decide_eq_true_eq] at h
        exact hi (h ▸ hag L' hL')
      have hit : itinerary w S L.agent = .node (w.start L.agent) :: L.pick :: L.drop ::
          ((S₂.filter fun l => l.agent = L.agent).flatMap fun l => [l.pick, l.drop]) := by
        rw [← hS₁]
        simp [itinerary, List.filter_append, hnil]
      have hR : routeLen w (itinerary w S L.agent) ≤ P := by
        have := hS.2.2 L.agent
        rwa [hP, one_mul] at this
      have hV := itinerary_valid w S hS.2.1 L.agent
      rw [hit] at hR hV
      have hb := le_of_routeLen_le w hC1 P _ _ _ hV hR
      have hstep : P + C L.pick - |C (.node (w.start L.agent)) - C L.pick| ≤
          upFrontier w P C (l ++ [L.agent]) := by
        rw [upFrontier_append]
        exact le_pushStep_of_le P _ _ _ (by rw [hpick]; exact hp)
      have hmono : upFrontier w P C l ≤ upFrontier w P C (l ++ [L.agent]) := by
        rw [upFrontier_append]; exact pushStep_ge _ _ _
      have hinv' : ∀ i ∈ l ++ [L.agent], ∀ b ∈ (itinerary w S i).tail,
          C b ≤ upFrontier w P C (l ++ [L.agent]) := by
        intro i hi' b hb'
        rcases List.mem_append.mp hi' with h | h
        · exact (hinv i h b hb').trans hmono
        · rw [List.mem_singleton.mp h, hit, List.tail_cons] at hb'
          exact (hb b hb').trans hstep
      refine upper_aux w P hP hC1 S hS S₂ (S₁ ++ [L]) L.drop (l ++ [L.agent]) hS' hch'
        (List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨hi, hnd⟩)) ?_ hinv'
        (hinv' _ (by simp) _ hdrop)
      intro L' hL'
      rcases List.mem_append.mp hL' with h | h
      · exact List.mem_append_left _ (hag L' h)
      · rw [List.mem_singleton.mp h]; simp

/-- **Upper bound**: in a line chart, the target of a feasible schedule (budgets `P`) is at most
the push frontier of some list of distinct agents (those that carry the message, in the order of
their first pick-up), starting at the source. -/
theorem feasible_tgt_le_pushReach (w : EInstance) (P : ℝ) (hP : ∀ i, w.budget i = P)
    {C : Pt w.n → ℝ} {pt : ℝ → Pt w.n} {lo hi : ℝ} (hC : LineChart w C pt lo hi)
    (S : Schedule w.n w.k) (hS : Feasible w 1 S) :
    ∃ l : List (Fin w.k), l.Nodup ∧
      C (.node w.tgt) ≤ pushReach P (C (.node w.src)) (l.map fun i => C (.node (w.start i))) := by
  obtain ⟨l, hnd, h⟩ := upper_aux w P hP hC.1 S hS S [] (.node w.src) [] rfl hS.1
    List.nodup_nil (by simp) (by simp) (by simp [upFrontier, pushReach])
  exact ⟨l, hnd, h⟩

end MobilityMatters.Survey.EnergyDelivery.Rows.PathUniformUpper
