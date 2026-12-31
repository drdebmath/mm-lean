module

public import MobilityMatters.Survey.Exploration.TreePolylog.Count

@[expose] public section

/-!
# Non-backtracking walks: a finite branch has at most `n` walks

A walk is a list of ports.  `NB u pr l`: the walk `l` from `u`, entered by the port `pr`
(`none` at the start), uses valid ports and never leaves by the port it entered by.

* `wset u c R`: the walks of a branch of length `≤ R`; `card_wset`: there are `cnt R u c` of them.
* **Pumping** (`pump`): two distinct non-backtracking walks from the same dart with the same end
  give arbitrarily long non-backtracking walks from that dart (minimal pair; reversal of a walk).
* `sz_le_card`: hence a **finite** branch has at most `|V|` walks (they end at distinct nodes).
-/

namespace MobilityMatters.Survey.Exploration.TreePolylog

open MobilityMatters.Graphs.AgentsRound

variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-- The end of a walk. -/
def wend : V → List (Fin D) → V
  | u, [] => u
  | u, q :: l => wend (G.nbr u q) l

/-- The walk is non-backtracking, from `u` entered by `pr`. -/
def NB : V → Option (Fin D) → List (Fin D) → Prop
  | _, _, [] => True
  | u, pr, q :: l => q.val < G.degree u ∧ pr ≠ some q ∧ NB (G.nbr u q) (some (G.rev u q)) l

/-- The port by which the walk enters its end (`pr` if the walk is empty). -/
def warr : V → Option (Fin D) → List (Fin D) → Option (Fin D)
  | _, pr, [] => pr
  | u, _, q :: l => warr (G.nbr u q) (some (G.rev u q)) l

/-- The reverse of a walk. -/
def rwalk : V → List (Fin D) → List (Fin D)
  | _, [] => []
  | u, q :: l => rwalk (G.nbr u q) l ++ [G.rev u q]

variable {G}

/-- The end of `l₁ ++ l₂` starting from `u` is the end of `l₂` starting from the end of `l₁`.
No hypothesis on the ports or on non-backtracking is needed. -/
theorem wend_append (u : V) (l₁ l₂ : List (Fin D)) :
    wend G u (l₁ ++ l₂) = wend G (wend G u l₁) l₂ := by
  induction l₁ generalizing u with
  | nil => rfl
  | cons q l ih => exact ih _

/-- The entry port at the end of `l₁ ++ l₂` is obtained by walking `l₂` from
`wend G u l₁`, entered by `warr G u pr l₁`. -/
theorem warr_append (u : V) (pr : Option (Fin D)) (l₁ l₂ : List (Fin D)) :
    warr G u pr (l₁ ++ l₂) = warr G (wend G u l₁) (warr G u pr l₁) l₂ := by
  induction l₁ generalizing u pr with
  | nil => rfl
  | cons q l ih => exact ih _ _

/-- `l₁ ++ l₂` is non-backtracking from `u` entered by `pr` exactly when `l₁` is
non-backtracking from `u` entered by `pr` and `l₂` is non-backtracking from
`wend G u l₁` entered by `warr G u pr l₁`. -/
theorem NB_append (u : V) (pr : Option (Fin D)) (l₁ l₂ : List (Fin D)) :
    NB G u pr (l₁ ++ l₂) ↔ NB G u pr l₁ ∧ NB G (wend G u l₁) (warr G u pr l₁) l₂ := by
  induction l₁ generalizing u pr with
  | nil => simp [NB, wend, warr]
  | cons q l ih =>
    simp only [List.cons_append, NB, wend, warr]
    rw [ih]; tauto

/-- A nonempty walk always ends with an entry port: `warr G u pr (q :: l)` is
never `none`, whatever the starting entry `pr`. -/
theorem warr_cons_ne_none (u : V) (pr : Option (Fin D)) (q : Fin D) (l : List (Fin D)) :
    warr G u pr (q :: l) ≠ none := by
  induction l generalizing u pr q with
  | nil => simp [warr]
  | cons r l ih => exact ih (G.nbr u q) (some (G.rev u q)) r

/-- The non-backtracking condition of a nonempty walk does not depend on the entry, except at the
first port. -/
theorem NB_cons_change (u : V) (pr pr' : Option (Fin D)) (q : Fin D) (l : List (Fin D))
    (h : NB G u pr (q :: l)) (h' : pr' ≠ some q) : NB G u pr' (q :: l) :=
  ⟨h.1, h', h.2.2⟩

/-- The entry port at the end of a nonempty walk `q :: l` does not depend on the
starting entry: it is the same for `pr` and for `pr'`. -/
theorem warr_cons_change (u : V) (pr pr' : Option (Fin D)) (q : Fin D) (l : List (Fin D)) :
    warr G u pr (q :: l) = warr G u pr' (q :: l) := rfl

/-! ## Reversal -/

/-- If `l` is non-backtracking from `u` entered by `pr`, then walking its reversal
`rwalk G u l` from the end `wend G u l` returns to `u`. -/
theorem wend_rwalk (u : V) (l : List (Fin D)) (pr : Option (Fin D)) (h : NB G u pr l) :
    wend G (wend G u l) (rwalk G u l) = u := by
  induction l generalizing u pr with
  | nil => rfl
  | cons q l ih =>
    simp only [wend, rwalk]
    rw [wend_append, ih _ _ h.2.2]
    simp only [wend]
    exact G.rev_spec u q h.1

/-- **The reverse of a non-backtracking walk is non-backtracking**, from its end, entered by any
port other than the one the walk enters its end by; and it enters `u` by the first port. -/
theorem NB_rwalk (u : V) (q : Fin D) (l : List (Fin D)) (pr : Option (Fin D))
    (h : NB G u pr (q :: l)) (pr' : Option (Fin D)) (hpr : pr' ≠ warr G u pr (q :: l)) :
    NB G (wend G u (q :: l)) pr' (rwalk G u (q :: l)) ∧
      warr G (wend G u (q :: l)) pr' (rwalk G u (q :: l)) = some q := by
  induction l generalizing u q pr pr' with
  | nil =>
    simp only [wend, rwalk, List.nil_append, NB, warr] at h hpr ⊢
    refine ⟨⟨G.rev_valid u q h.1, hpr, trivial⟩, ?_⟩
    rw [ChooseNextTree.rev_rev G h.1]
  | cons r l ih =>
    obtain ⟨hq, hpq, hrest⟩ := h
    have hrest' := hrest
    obtain ⟨hr, hrq, -⟩ := hrest'
    have hih := ih (G.nbr u q) r (some (G.rev u q)) hrest pr' hpr
    have hw := wend_rwalk (G := G) (G.nbr u q) (r :: l) (some (G.rev u q)) hrest
    show NB G (wend G (G.nbr u q) (r :: l)) pr' (rwalk G (G.nbr u q) (r :: l) ++ [G.rev u q]) ∧
      warr G (wend G (G.nbr u q) (r :: l)) pr' (rwalk G (G.nbr u q) (r :: l) ++ [G.rev u q]) =
        some q
    rw [NB_append, warr_append, hih.2, hw]
    refine ⟨⟨hih.1, G.rev_valid u q hq, fun h => hrq (by rw [Option.some.inj h]), trivial⟩, ?_⟩
    show some (G.rev (G.nbr u q) (G.rev u q)) = some q
    rw [ChooseNextTree.rev_rev G hq]

/-! ## Pumping a closed walk -/

/-- `m + 1` copies of a walk. -/
def rep (C : List (Fin D)) : ℕ → List (Fin D)
  | 0 => C
  | m + 1 => C ++ rep C m

/-- `rep C m` consists of `m + 1` copies of `C`, so its length is
`(m + 1) * C.length`. -/
theorem rep_length (C : List (Fin D)) (m : ℕ) : (rep C m).length = (m + 1) * C.length := by
  induction m with
  | zero => simp [rep]
  | succ m ih => simp [rep, ih]; ring

/-- **A cyclically reduced closed walk can be repeated.** -/
theorem rep_NB (u : V) (q : Fin D) (l : List (Fin D)) (pr : Option (Fin D))
    (hNB : NB G u pr (q :: l)) (hc : wend G u (q :: l) = u)
    (hr : warr G u pr (q :: l) ≠ some q) :
    ∀ m (pr' : Option (Fin D)), pr' ≠ some q → NB G u pr' (rep (q :: l) m) := by
  intro m
  induction m with
  | zero => intro pr' h; exact NB_cons_change u pr pr' q l hNB h
  | succ m ih =>
    intro pr' h
    simp only [rep]
    rw [NB_append]
    refine ⟨NB_cons_change u pr pr' q l hNB h, ?_⟩
    rw [hc, ← warr_cons_change u pr pr' q l]
    exact ih _ hr

/-! ## The pumping lemma -/

/-- Long walks from a dart, starting like `α` or `β` (or empty). -/
def LongFrom (G : PortGraph V D) (u : V) (pr : Option (Fin D)) (α β : List (Fin D)) : Prop :=
  ∀ L, ∃ γ, NB G u pr γ ∧ L ≤ γ.length ∧ (γ = [] ∨ γ.head? = α.head? ∨ γ.head? = β.head?)

/-- Prepending a valid first port `q` lifts long walks from `G.nbr u q`, entered by
`some (G.rev u q)`, to long walks from `u` entered by `pr`: `hq` makes `q` valid
and `hpr` keeps the first step non-backtracking. The first ports of the two
patterns become `q :: α` and `q :: β`. -/
theorem longFrom_cons (u : V) (pr : Option (Fin D)) (q : Fin D) (hq : q.val < G.degree u)
    (hpr : pr ≠ some q) (α β : List (Fin D))
    (h : LongFrom G (G.nbr u q) (some (G.rev u q)) α β) : LongFrom G u pr (q :: α) (q :: β) := by
  intro L
  obtain ⟨γ, h1, h2, -⟩ := h L
  exact ⟨q :: γ, ⟨hq, hpr, h1⟩, by simp; omega, Or.inr (Or.inl rfl)⟩

/-- A closed non-backtracking walk `q :: l` from `u`, with `hc` returning to `u`
and `hr` excluding an arrival by `some q` (so the walk is cyclically reduced),
gives long walks from `u` entered by `pr` starting like `q :: l`; the second
pattern `β` is arbitrary. The witnesses are the repetitions `rep (q :: l) L`. -/
theorem longFrom_rep (u : V) (q : Fin D) (l : List (Fin D)) (pr : Option (Fin D))
    (hNB : NB G u pr (q :: l)) (hc : wend G u (q :: l) = u)
    (hr : warr G u pr (q :: l) ≠ some q) (β : List (Fin D)) : LongFrom G u pr (q :: l) β := by
  intro L
  refine ⟨rep (q :: l) L, rep_NB u q l pr hNB hc hr L pr hNB.2.1, ?_, ?_⟩
  · rw [rep_length]; simp; nlinarith
  · right; left
    cases L <;> simp [rep]

/-- A nonempty list is its first part and its last port. -/
theorem eq_concat_of_ne_nil {l : List (Fin D)} (h : l ≠ []) : ∃ l₀ p, l = l₀ ++ [p] := by
  obtain ⟨l₀, p, hp⟩ := List.eq_nil_or_concat l |>.resolve_left h
  exact ⟨l₀, p, by rw [hp, List.concat_eq_append]⟩

/-- The last step of a walk entered by `some e` at its end comes from `nbr v e` through
`rev v e`. -/
theorem last_step (u : V) (pr : Option (Fin D)) (l₀ : List (Fin D)) (p e : Fin D)
    (h : NB G u pr (l₀ ++ [p])) (he : warr G u pr (l₀ ++ [p]) = some e) :
    wend G u l₀ = G.nbr (wend G u (l₀ ++ [p])) e ∧ p = G.rev (wend G u (l₀ ++ [p])) e := by
  rw [NB_append] at h
  rw [warr_append] at he
  simp only [warr, Option.some.injEq] at he
  rw [wend_append]
  simp only [wend]
  have hp : p.val < G.degree (wend G u l₀) := h.2.1
  rw [← he]
  exact ⟨(G.rev_spec _ _ hp).symm, (ChooseNextTree.rev_rev G hp).symm⟩

/-- **The pumping lemma.** -/
theorem pump (noloop : ∀ u (q : Fin D), q.val < G.degree u → G.nbr u q ≠ u) :
    ∀ N (u : V) (pr : Option (Fin D)) (α β : List (Fin D)), α.length + β.length ≤ N → α ≠ β →
      NB G u pr α → NB G u pr β → wend G u α = wend G u β → LongFrom G u pr α β := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
  -- the closed-walk case, used for `([], β)` and `(α, [])`
  have closed : ∀ (u : V) (pr : Option (Fin D)) (b : Fin D) (β : List (Fin D)),
      (b :: β).length ≤ N → NB G u pr (b :: β) → wend G u (b :: β) = u →
      LongFrom G u pr (b :: β) [] := by
    intro u pr b β hlen hNB hc
    by_cases hr : warr G u pr (b :: β) = some b
    · -- not cyclically reduced: go one step in
      have hβ : β ≠ [] := by
        rintro rfl
        simp only [wend] at hc
        exact noloop u b hNB.1 hc
      obtain ⟨β₂, r, rfl⟩ := eq_concat_of_ne_nil hβ
      set y := G.nbr u b with hy
      have hNBy : NB G y (some (G.rev u b)) (β₂ ++ [r]) := hNB.2.2
      have hry : warr G y (some (G.rev u b)) (β₂ ++ [r]) = some b := hr
      have hcy : wend G y (β₂ ++ [r]) = u := hc
      obtain ⟨hx, hrr⟩ := last_step y (some (G.rev u b)) β₂ r b hNBy hry
      rw [hcy] at hx hrr
      -- `β₂` is a closed walk at `y`, entered by `r`
      have hNB2 := (NB_append y _ β₂ [r]).1 hNBy
      have hβ₂ : β₂ ≠ [] := by
        rintro rfl
        simp only [NB, wend, warr] at hNB2
        exact hNB2.2.2.1 (by rw [hrr])
      obtain ⟨c, β₃, rfl⟩ := List.exists_cons_of_ne_nil hβ₂
      have hlong := ihN ((c :: β₃).length) (by simp at hlen ⊢; omega) y (some (G.rev u b))
        (c :: β₃) [] (by simp) (by simp) hNB2.1 trivial (by rw [hx]; rfl)
      intro L
      obtain ⟨γ, h1, h2, -⟩ := hlong L
      refine ⟨b :: γ, ⟨hNB.1, hNB.2.1, h1⟩, by simp; omega, Or.inr (Or.inl rfl)⟩
    · exact longFrom_rep u b β pr hNB hc hr []
  intro u pr α β hlen hne hα hβ hend
  rcases α with _ | ⟨a, α'⟩ <;> rcases β with _ | ⟨b, β'⟩
  · exact absurd rfl hne
  · -- `([], b :: β')`
    have := closed u pr b β' (by simpa using hlen) hβ hend.symm
    intro L
    obtain ⟨γ, h1, h2, h3⟩ := this L
    exact ⟨γ, h1, h2, by rcases h3 with h3 | h3 | h3 <;> simp_all⟩
  · -- `(a :: α', [])`
    exact closed u pr a α' (by simpa using hlen) hα hend
  · by_cases hab : a = b
    · subst hab
      have hne' : α' ≠ β' := fun h => hne (by rw [h])
      exact longFrom_cons u pr a hα.1 hα.2.1 α' β'
        (ihN (α'.length + β'.length) (by simp at hlen; omega) _ _ α' β' le_rfl hne' hα.2.2 hβ.2.2
          hend)
    · by_cases harr : warr G u pr (a :: α') = warr G u pr (b :: β')
      · -- the same last step: strip it
        obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 (warr_cons_ne_none (G := G) u pr a α')
        obtain ⟨α₀, p, hα₀⟩ := eq_concat_of_ne_nil (show a :: α' ≠ [] by simp)
        obtain ⟨β₀, p', hβ₀⟩ := eq_concat_of_ne_nil (show b :: β' ≠ [] by simp)
        rw [hα₀] at hα he hend harr
        rw [hβ₀] at hβ hend harr
        rw [he] at harr
        obtain ⟨hx, hp⟩ := last_step u pr α₀ p e hα he
        obtain ⟨hx', hp'⟩ := last_step u pr β₀ p' e hβ harr.symm
        rw [hend] at hx hp
        have hpp : p = p' := hp.trans hp'.symm
        subst hpp
        have hne₀ : α₀ ≠ β₀ := by
          intro h; apply hne; rw [hα₀, hβ₀, h]
        have hl : α₀.length + β₀.length < N := by
          have h1 := congrArg List.length hα₀
          have h2 := congrArg List.length hβ₀
          simp at h1 h2 hlen; omega
        have hlong := ihN _ hl u pr α₀ β₀ le_rfl hne₀ ((NB_append u pr α₀ [p]).1 hα).1
          ((NB_append u pr β₀ [p]).1 hβ).1 (hx.trans hx'.symm)
        intro L
        obtain ⟨γ, h1, h2, h3⟩ := hlong L
        refine ⟨γ, h1, h2, ?_⟩
        rcases h3 with h3 | h3 | h3
        · exact Or.inl h3
        · rcases α₀ with _ | ⟨a₀, α₁⟩
          · left; simpa using h3
          · right; left; rw [h3, hα₀]; rfl
        · rcases β₀ with _ | ⟨b₀, β₁⟩
          · left; simpa using h3
          · right; right; rw [h3, hβ₀]; rfl
      · -- different first ports and different last steps: a cyclically reduced closed walk
        have hrev := NB_rwalk u b β' pr hβ (warr G u pr (a :: α')) harr
        rw [← hend] at hrev
        have hC : NB G u pr ((a :: α') ++ rwalk G u (b :: β')) := by
          rw [NB_append]; exact ⟨hα, hrev.1⟩
        have hCe : wend G u ((a :: α') ++ rwalk G u (b :: β')) = u := by
          rw [wend_append, hend]; exact wend_rwalk u (b :: β') pr hβ
        have hCr : warr G u pr ((a :: α') ++ rwalk G u (b :: β')) ≠ some a := by
          rw [warr_append, hrev.2]
          intro h; exact hab (Option.some.inj h).symm
        intro L
        obtain ⟨γ, h1, h2, h3⟩ := longFrom_rep u a (α' ++ rwalk G u (b :: β')) pr hC hCe hCr [] L
        exact ⟨γ, h1, h2, by rcases h3 with h3 | h3 | h3 <;> simp_all⟩

end MobilityMatters.Survey.Exploration.TreePolylog
