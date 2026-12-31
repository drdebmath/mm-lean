module

public import MobilityMatters.Survey.Exploration.TreePolylog.NBCount

@[expose] public section

/-!
# A port-preserving map of a tree fixes a node or swaps the ends of an edge

`f : V → V` with `f (nbr x p) = nbr (f x) p`, `rev (f x) p = rev x p`, `deg (f x) = deg x`.  If `f`
fixes no node, take `v` minimizing `dist(v, f v) = D` and a shortest port walk `ω` from `v` to `f v`.
`f` carries `ω` from `f^i v` to `f^{i+1} v`; if `ω` does not end by the port it starts with, the
repetitions of `ω` are non-backtracking walks of every length — impossible on a tree.  Otherwise
the second node `u` of `ω` has `f u` = the node before `f v`, at distance `D − 2` from `u`, so
`D = 1`: `f` swaps `v` and `f v` (`displacement`).
-/

namespace MobilityMatters.Survey.Exploration.TreeLog

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Exploration.TreePolylog

variable {V : Type*} {D : ℕ} {G : PortGraph V D}

section transport

variable (f : V → V)
  (hf : ∀ x (p : Fin D), p.val < G.degree x → f (G.nbr x p) = G.nbr (f x) p)
  (hr : ∀ x (p : Fin D), p.val < G.degree x → G.rev (f x) p = G.rev x p)
  (hd : ∀ x, G.degree (f x) = G.degree x)

include hf hr hd in
/-- A port-preserving map `f` (hypotheses `hf`, `hr`, `hd`) carries a non-backtracking walk `l` from `x`
entered by `pr` to one from `f x` with the same entry port. It also sends the end `wend G x l` to
`wend G (f x) l` and keeps the arrival port `warr`. Used in `displacement` to move the repeated
walk along `f`. -/
theorem transport_NB : ∀ (l : List (Fin D)) (x : V) (pr : Option (Fin D)),
    NB G x pr l → NB G (f x) pr l ∧ wend G (f x) l = f (wend G x l) ∧
      warr G (f x) pr l = warr G x pr l := by
  intro l
  induction l with
  | nil => intro x pr _; exact ⟨trivial, rfl, rfl⟩
  | cons q l ih =>
    intro x pr h
    obtain ⟨hq, hpq, h'⟩ := h
    obtain ⟨i1, i2, i3⟩ := ih (G.nbr x q) (some (G.rev x q)) h'
    refine ⟨⟨by rw [hd]; exact hq, hpq, ?_⟩, ?_, ?_⟩
    · rw [← hf x q hq, hr x q hq]; exact i1
    · show wend G (G.nbr (f x) q) l = f (wend G (G.nbr x q) l)
      rw [← hf x q hq]; exact i2
    · show warr G (G.nbr (f x) q) (some (G.rev (f x) q)) l = warr G (G.nbr x q) (some (G.rev x q)) l
      rw [← hf x q hq, hr x q hq]; exact i3

end transport

/-- Every repetition `rep (c :: l) m` of a walk starting with port `c` again starts with `c`. Used in
`displacement` to apply `NB_cons_change` and `warr_cons_change` to the repeated walk. -/
theorem rep_cons (c : Fin D) (l : List (Fin D)) (m : ℕ) : ∃ t, rep (c :: l) m = c :: t := by
  cases m with
  | zero => exact ⟨l, rfl⟩
  | succ m => exact ⟨l ++ rep (c :: l) m, rfl⟩

section tree

variable [Fintype V] {H : SimpleGraph V} (ht : H.IsTree)
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)

include ht compat in
/-- On a tree `H` compatible with `G` (`ht`, `compat`), a non-backtracking walk `l` from `x` ends at
distance at most `l.length` from `x`: `H.dist x (wend G x l) ≤ l.length`, by the triangle inequality
step by step. Used in `displacement` to bound the distance of the second node of the shortest walk. -/
theorem dist_wend_le : ∀ (l : List (Fin D)) (x : V) (pr : Option (Fin D)),
    NB G x pr l → H.dist x (wend G x l) ≤ l.length := by
  intro l
  induction l with
  | nil => intro x _ _; simp [wend]
  | cons q l ih =>
    intro x pr h
    obtain ⟨hq, -, h'⟩ := h
    have h1 := ih (G.nbr x q) _ h'
    have hadj : H.Adj x (G.nbr x q) := (compat _ _).2 ⟨q, hq, rfl⟩
    have h2 := ht.connected.dist_triangle (u := x) (v := G.nbr x q) (w := wend G (G.nbr x q) l)
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj] at h2
    show H.dist x (wend G (G.nbr x q) l) ≤ l.length + 1
    omega

variable [DecidableEq V]

include ht compat in
/-- **Fixed node or inverted edge.** -/
theorem displacement (v₁ : V) (f : V → V)
    (hf : ∀ x (p : Fin D), p.val < G.degree x → f (G.nbr x p) = G.nbr (f x) p)
    (hr : ∀ x (p : Fin D), p.val < G.degree x → G.rev (f x) p = G.rev x p)
    (hd : ∀ x, G.degree (f x) = G.degree x) (hfix : ∀ v, f v ≠ v) :
    ∃ (v : V) (c : Fin D), c.val < G.degree v ∧ f v = G.nbr v c ∧ f (f v) = v := by
  obtain ⟨v₀, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun v => H.dist v (f v))
    ⟨v₁, Finset.mem_univ _⟩
  obtain ⟨ω, hω, hωe⟩ := exists_walk ht compat v₀ (f v₀)
  have hlen : H.dist v₀ (f v₀) = ω.length := by
    have := dist_wend ht compat v₀ ω v₀ none (fun _ => rfl) (fun e he => by simp at he) hω
    rw [hωe, SimpleGraph.dist_self, zero_add] at this
    exact this
  rcases ω with _ | ⟨c₁, ω₁⟩
  · exact absurd hωe.symm (hfix v₀)
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 (warr_cons_ne_none (G := G) v₀ none c₁ ω₁)
  have hc₁ : c₁.val < G.degree v₀ := hω.1
  by_cases hce : c₁ = e
  · -- the walk ends by its first port: `f` brings the second node next to `v₀`
    set u := G.nbr v₀ c₁ with hu
    have hfu : f u = G.nbr (f v₀) c₁ := hf v₀ c₁ hc₁
    obtain ⟨ω₀, l, hωl⟩ := eq_concat_of_ne_nil (show c₁ :: ω₁ ≠ [] by simp)
    have hω' := hω; rw [hωl] at hω'
    have he' := he; rw [hωl] at he'
    obtain ⟨hlast, -⟩ := last_step v₀ none ω₀ l e hω' he'
    rw [← hωl, hωe, ← hce, ← hfu] at hlast
    rcases ω₀ with _ | ⟨c₀, ω₂⟩
    · -- `D = 1`: `f` swaps `v₀` and `u`
      simp only [List.nil_append, List.cons.injEq] at hωl
      obtain ⟨rfl, rfl⟩ := hωl
      have hfv : f v₀ = u := by rw [← hωe]; rfl
      refine ⟨v₀, c₁, hc₁, hfv, ?_⟩
      rw [hfv]; exact hlast.symm
    · -- `D ≥ 2`: `u` moves less than `v₀`
      exfalso
      simp only [List.cons_append, List.cons.injEq] at hωl
      obtain ⟨rfl, rfl⟩ := hωl
      have hNB2 : NB G u (some (G.rev v₀ c₁)) ω₂ := by
        have := hω.2.2
        rw [NB_append] at this
        exact this.1
      have hd2 := dist_wend_le ht compat ω₂ u _ hNB2
      have : wend G u ω₂ = f u := hlast
      rw [this] at hd2
      have hm := hmin u (Finset.mem_univ _)
      simp only [List.length_cons, List.length_append, List.length_nil] at hlen
      omega
  · -- the repetitions of `ω` are non-backtracking: impossible on a tree
    exfalso
    have hrep : ∀ m, NB G v₀ none (rep (c₁ :: ω₁) m) ∧ wend G v₀ (rep (c₁ :: ω₁) m) = f^[m + 1] v₀ ∧
        warr G v₀ none (rep (c₁ :: ω₁) m) = some e := by
      intro m
      induction m with
      | zero => exact ⟨hω, hωe, he⟩
      | succ m ih =>
        obtain ⟨i1, i2, i3⟩ := ih
        obtain ⟨t1, t2, t3⟩ := transport_NB f hf hr hd _ v₀ none i1
        obtain ⟨tl, htl⟩ := rep_cons c₁ ω₁ m
        show NB G v₀ none ((c₁ :: ω₁) ++ rep (c₁ :: ω₁) m) ∧
          wend G v₀ ((c₁ :: ω₁) ++ rep (c₁ :: ω₁) m) = f^[m + 1 + 1] v₀ ∧
          warr G v₀ none ((c₁ :: ω₁) ++ rep (c₁ :: ω₁) m) = some e
        rw [NB_append, wend_append, warr_append, hωe, he]
        refine ⟨⟨hω, ?_⟩, ?_, ?_⟩
        · rw [htl] at t1 ⊢
          exact NB_cons_change _ none (some e) c₁ tl t1 (fun h => hce (Option.some.inj h).symm)
        · rw [t2, i2]; exact (Function.iterate_succ_apply' f (m + 1) v₀).symm
        · rw [htl] at t3 i3 ⊢
          rw [warr_cons_change _ (some e) none, t3, i3]
    obtain ⟨i1, -, -⟩ := hrep (Fintype.card V)
    have := length_lt_card ht compat v₀ _ i1
    rw [rep_length] at this
    simp only [List.length_cons] at this
    nlinarith

end tree

end MobilityMatters.Survey.Exploration.TreeLog
