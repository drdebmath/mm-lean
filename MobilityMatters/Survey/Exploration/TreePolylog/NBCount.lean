module

public import MobilityMatters.Survey.Exploration.TreePolylog.NBWalk
public import MobilityMatters.Survey.Exploration.TreePolylog.CallBasic
public import MobilityMatters.Survey.Exploration.TreeDiksStack

@[expose] public section

/-!
# Counting the walks of a branch

* `wset R u c`: the walks of `Br(u,c)` of length at most `R`; `card_wset`: there are
  `cnt R u c` of them; `mem_wset`: membership.
* `sz_le_card`: **a finite branch has at most `|V|` walks** (by `pump`, their ends are distinct).
* `sz_ne_top_of_tree`: on a tree every branch is finite (a non-backtracking walk from `s` ends at
  distance its length from `s`).
-/

namespace MobilityMatters.Survey.Exploration.TreePolylog

open MobilityMatters.Graphs.AgentsRound

variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-- The walks of `Br(u,c)` of length at most `R`. -/
def wset : ℕ → V → Fin D → Finset (List (Fin D))
  | 0, _, _ => ∅
  | R + 1, u, c => insert [c] ((oports G (G.nbr u c) (G.rev u c)).biUnion
      (fun q => (wset R (G.nbr u c) q).image (List.cons c)))

variable {G}

/-- Membership in `wset G R u c`: `ω` is a walk of `Br(u,c)` of length at most `R` exactly when
`ω = c :: l`, where `l` is a non-backtracking walk (`NB`) from `G.nbr u c` that arrived by port
`G.rev u c`, and `l.length < R`. Used by `card_wset`, `NB_of_mem_wset`, `cnt_le_card` and
`sz_ne_top_of_tree`. -/
theorem mem_wset : ∀ (R : ℕ) (u : V) (c : Fin D) (ω : List (Fin D)),
    ω ∈ wset G R u c ↔ ∃ l, ω = c :: l ∧ NB G (G.nbr u c) (some (G.rev u c)) l ∧ l.length < R := by
  intro R
  induction R with
  | zero => intro u c ω; simp [wset]
  | succ R ih =>
    intro u c ω
    simp only [wset, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨q, hq, l', hl', rfl⟩)
      · exact ⟨[], rfl, trivial, by simp⟩
      · obtain ⟨l'', rfl, hNB, hlen⟩ := (ih _ _ _).1 hl'
        simp only [oports, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact ⟨q :: l'', rfl, ⟨hq.1, fun h => hq.2 (Option.some.inj h).symm, hNB⟩, by simp; omega⟩
    · rintro ⟨l, rfl, hNB, hlen⟩
      rcases l with _ | ⟨q, l''⟩
      · left; rfl
      · right
        obtain ⟨hq, hqe, hNB'⟩ := hNB
        refine ⟨q, ?_, q :: l'', (ih _ _ _).2 ⟨l'', rfl, hNB', by simp at hlen; omega⟩, rfl⟩
        simp only [oports, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hq, fun h => hqe (by rw [h])⟩

/-- The number of walks in `wset G R u c` is `cnt G R u c`. Proved by induction on `R`; the
images under `List.cons c` of the sub-branch sets are disjoint (by `mem_wset`). Used by
`cnt_le_card` and `sz_ne_top_of_tree`. -/
theorem card_wset : ∀ (R : ℕ) (u : V) (c : Fin D), (wset G R u c).card = cnt G R u c := by
  intro R
  induction R with
  | zero => intro u c; rfl
  | succ R ih =>
    intro u c
    simp only [wset, cnt_succ]
    rw [Finset.card_insert_of_notMem, Finset.card_biUnion, add_comm]
    · congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.card_image_of_injective _ (List.cons_injective), ih]
    · intro q₁ _ q₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro ω h₁ h₂
      simp only [Finset.mem_image] at h₁ h₂
      obtain ⟨l₁, hl₁, rfl⟩ := h₁
      obtain ⟨l₂, hl₂, he⟩ := h₂
      obtain ⟨m₁, rfl, -⟩ := (mem_wset _ _ _ _).1 hl₁
      obtain ⟨m₂, rfl, -⟩ := (mem_wset _ _ _ _).1 hl₂
      simp only [List.cons.injEq] at he
      exact hne he.2.1.symm
    · simp only [Finset.mem_biUnion, Finset.mem_image, not_exists, not_and]
      intro q _ l hl he
      obtain ⟨m, rfl, -⟩ := (mem_wset _ _ _ _).1 hl
      simp at he

/-- A walk of the branch, as a walk from the start. -/
theorem NB_of_mem_wset {R : ℕ} {u : V} {c : Fin D} (hc : c.val < G.degree u) {ω : List (Fin D)}
    (h : ω ∈ wset G R u c) : NB G u none ω := by
  obtain ⟨l, rfl, hNB, -⟩ := (mem_wset _ _ _ _).1 h
  exact ⟨hc, by simp, hNB⟩

/-- A prefix `l.take i` of a non-backtracking walk `l` from `u` (arrived by `pr`) is again
non-backtracking, via `NB_append`. Used in `cnt_le_card` to show that the prefixes of a long
walk lie in `wset G R u c`. -/
theorem NB_take (u : V) (pr : Option (Fin D)) (l : List (Fin D)) (h : NB G u pr l) (i : ℕ) :
    NB G u pr (l.take i) := by
  have := (NB_append u pr (l.take i) (l.drop i)).1 (by rw [List.take_append_drop]; exact h)
  exact this.1

/-- **A finite branch has at most `|V|` walks.** -/
theorem cnt_le_card [Fintype V] [DecidableEq V]
    (noloop : ∀ u (q : Fin D), q.val < G.degree u → G.nbr u q ≠ u)
    (u : V) (c : Fin D) (hc : c.val < G.degree u) (R : ℕ) (hfin : cnt G R u c < R) :
    cnt G R u c ≤ Fintype.card V := by
  rw [← card_wset]
  have hinj : Set.InjOn (fun ω => wend G u ω) (wset G R u c) := by
    intro ω₁ h₁ ω₂ h₂ he
    by_contra hne
    have hlong := pump noloop _ u none ω₁ ω₂ le_rfl hne (NB_of_mem_wset hc h₁)
      (NB_of_mem_wset hc h₂) he
    obtain ⟨γ, hγ, hlen, hhead⟩ := hlong R
    have hR : 1 ≤ R := by
      rcases Nat.eq_zero_or_pos R with h | h
      · subst h; simp at hfin
      · exact h
    -- `γ` starts with `c`
    obtain ⟨l₁, rfl, -, -⟩ := (mem_wset _ _ _ _).1 h₁
    obtain ⟨l₂, rfl, -, -⟩ := (mem_wset _ _ _ _).1 h₂
    obtain ⟨l, rfl⟩ : ∃ l, γ = c :: l := by
      rcases γ with _ | ⟨q, l⟩
      · simp at hlen; omega
      · rcases hhead with h | h | h
        · simp at h
        · simp at h; exact ⟨l, by rw [h]⟩
        · simp at h; exact ⟨l, by rw [h]⟩
    -- its prefixes are `R` distinct walks of the branch
    have hsub : (Finset.range R).image (fun i => c :: l.take i) ⊆ wset G R u c := by
      intro ω hω
      simp only [Finset.mem_image, Finset.mem_range] at hω
      obtain ⟨i, hi, rfl⟩ := hω
      rw [mem_wset]
      refine ⟨l.take i, rfl, NB_take _ _ l hγ.2.2 i, ?_⟩
      simp only [List.length_take]; omega
    have hcard := Finset.card_le_card hsub
    have hl : R ≤ l.length + 1 := by simpa using hlen
    rw [Finset.card_image_of_injOn] at hcard
    · rw [card_wset] at hcard; simp at hcard; omega
    · intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      have := congrArg List.length hij
      simp only [List.length_cons, List.length_take] at this
      omega
  calc (wset G R u c).card = ((wset G R u c).image (fun ω => wend G u ω)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- **A finite branch has at most `|V|` walks**, in the measure of the sizes. -/
theorem sz_le_card [Fintype V] [DecidableEq V]
    (noloop : ∀ u (q : Fin D), q.val < G.degree u → G.nbr u q ≠ u)
    {u : V} {c : Fin D} (hc : c.val < G.degree u) {v : ℕ} (hv : sz (G := G) u c = v) :
    v ≤ Fintype.card V := by
  obtain ⟨R, hR, rfl⟩ := sz_eq_coe_iff.1 hv
  exact cnt_le_card noloop u c hc R hR

section tree

variable {H : SimpleGraph V} (ht : H.IsTree)
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)

include ht compat in
/-- **On a tree a non-backtracking walk from `s` ends at distance its length.** -/
theorem dist_wend (s : V) : ∀ (l : List (Fin D)) (x : V) (pr : Option (Fin D)),
    (pr = none → x = s) → (∀ e, pr = some e → e.val < G.degree x ∧
      H.dist s (G.nbr x e) + 1 = H.dist s x) → NB G x pr l →
    H.dist s (wend G x l) = H.dist s x + l.length := by
  intro l
  induction l with
  | nil => intro _ _ _ _ _; rfl
  | cons q l ih =>
    intro x pr h1 h2 hNB
    obtain ⟨hq, hpq, hNB'⟩ := hNB
    set y := G.nbr x q
    have hadj : H.Adj x y := (compat _ _).2 ⟨q, hq, rfl⟩
    have hy : H.dist s y = H.dist s x + 1 := by
      rcases ht.dist_eq_dist_add_one_of_adj s hadj with h | h
      · exfalso
        rcases hpr : pr with _ | e
        · have := h1 hpr; subst this
          rw [SimpleGraph.dist_self] at h; omega
        · obtain ⟨he, hde⟩ := h2 e hpr
          have hadj' : H.Adj (G.nbr x e) x := ((compat _ _).2 ⟨e, he, rfl⟩).symm
          have := TreeDiksStack.parent_unique ht hadj.symm hadj' h.symm hde
          have hqe : q = e := by
            by_contra hne
            exact G.nbr_inj x q e hq he hne this
          rw [hpr, hqe] at hpq; exact hpq rfl
      · exact h
    have := ih y (some (G.rev x q)) (fun h => by simp at h)
      (fun e he => by
        simp only [Option.some.injEq] at he; subst he
        refine ⟨G.rev_valid x q hq, ?_⟩
        rw [G.rev_spec x q hq, hy]) hNB'
    simp only [wend, List.length_cons]
    rw [this, hy]; ring

include ht compat in
/-- On a tree, a non-backtracking walk from `s` is shorter than the number of nodes. -/
theorem length_lt_card [Fintype V] (s : V) (l : List (Fin D)) (h : NB G s none l) :
    l.length < Fintype.card V := by
  have hd := dist_wend ht compat s l s none (fun _ => rfl) (fun e he => by simp at he) h
  rw [SimpleGraph.dist_self, zero_add] at hd
  obtain ⟨p, hp⟩ := ht.connected.exists_walk_length_eq_dist s (wend G s l)
  have hpath := SimpleGraph.Walk.isPath_of_length_eq_dist p hp
  rw [← hd, ← hp]
  exact hpath.length_lt

include ht compat in
/-- **On a tree every branch at `s` is finite.** -/
theorem sz_ne_top_of_tree [Fintype V] (s : V) (c : Fin D) (hc : c.val < G.degree s) :
    sz (G := G) s c ≠ ⊤ := by
  rw [sz_ne_top_iff]
  set n := Fintype.card V
  have hsub : ∀ R, wset G R s c ⊆ wset G n s c := by
    intro R ω hω
    obtain ⟨l, rfl, hNB, -⟩ := (mem_wset _ _ _ _).1 hω
    rw [mem_wset]
    refine ⟨l, rfl, hNB, ?_⟩
    have := length_lt_card ht compat s (c :: l) ⟨hc, by simp, hNB⟩
    simp at this; omega
  refine ⟨cnt G n s c + n + 1, ?_⟩
  have := Finset.card_le_card (hsub (cnt G n s c + n + 1))
  rw [card_wset, card_wset] at this
  omega

/-- The arrival invariant of a walk from `s`: the port it entered by leads one step closer. -/
def ArrInv (H : SimpleGraph V) (s x : V) (pr : Option (Fin D)) : Prop :=
  (pr = none → x = s) ∧ ∀ e, pr = some e → e.val < G.degree x ∧ H.dist s (G.nbr x e) + 1 = H.dist s x

include ht compat in
/-- On a tree, `ArrInv H s x pr` is preserved along a non-backtracking walk `l` from `x`: the end
`wend G x l` with arrival port `warr G x pr l` again satisfies it. Proved by induction on `l`
using `dist_wend` for one step. Used in `exists_walk`. -/
theorem arrInv_walk (s : V) : ∀ (l : List (Fin D)) (x : V) (pr : Option (Fin D)),
    ArrInv (G := G) H s x pr → NB G x pr l → ArrInv (G := G) H s (wend G x l) (warr G x pr l) := by
  intro l
  induction l with
  | nil => intro x pr h _; exact h
  | cons q l ih =>
    intro x pr h hNB
    obtain ⟨hq, hpq, hNB'⟩ := hNB
    have hd := dist_wend ht compat s [q] x pr h.1 h.2 ⟨hq, hpq, trivial⟩
    simp only [wend, List.length_cons, List.length_nil] at hd
    apply ih (G.nbr x q) (some (G.rev x q)) _ hNB'
    refine ⟨fun h => by simp at h, fun e he => ?_⟩
    simp only [Option.some.injEq] at he; subst he
    refine ⟨G.rev_valid x q hq, ?_⟩
    rw [G.rev_spec x q hq, hd]

include ht compat in
/-- **On a tree every node is the end of a non-backtracking walk from `s`.** -/
theorem exists_walk [Fintype V] (s : V) : ∀ v, ∃ l, NB G s none l ∧ wend G s l = v := by
  intro v
  induction hdv : H.dist s v using Nat.strong_induction_on generalizing v with
  | _ d ih =>
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · refine ⟨[], trivial, ?_⟩
    subst h0
    exact ((ht.connected.preconnected s v).dist_eq_zero_iff).1 hdv
  · obtain ⟨p, hp⟩ := ht.connected.exists_walk_length_eq_dist s v
    -- the node before `v` on a shortest walk
    have hvs : v ≠ s := by
      rintro rfl; rw [SimpleGraph.dist_self] at hdv; omega
    cases hrev : p.reverse with
    | nil => exact absurd rfl hvs
    | cons hadj q =>
      rename_i u
      have hlen : q.length + 1 = d := by
        have := congrArg SimpleGraph.Walk.length hrev
        simp at this; omega
      have hdu : H.dist s u = d - 1 := by
        have h1 : H.dist s u ≤ q.length := by
          rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_le q
        have h2 : H.dist s v ≤ H.dist s u + 1 := by
          have := ht.connected.dist_triangle (u := s) (v := u) (w := v)
          rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj.symm] at this
          exact this
        omega
      obtain ⟨l, hl, hle⟩ := ih (d - 1) (by omega) u hdu
      obtain ⟨q₀, hq₀, hq₀v⟩ := (compat u v).1 hadj.symm
      refine ⟨l ++ [q₀], ?_, by rw [wend_append, hle]; exact hq₀v⟩
      rw [NB_append, hle]
      refine ⟨hl, hq₀, ?_, trivial⟩
      intro he
      have hinv := arrInv_walk ht compat s l s none ⟨fun _ => rfl, fun e he => by simp at he⟩ hl
      rw [hle] at hinv
      obtain ⟨-, hdd⟩ := hinv.2 q₀ he
      rw [hq₀v, hdv, hdu] at hdd
      omega

/-- A walk of a branch ends in the branch. -/
theorem inBr_of_walk : ∀ (l : List (Fin D)) (u : V) (c : Fin D),
    NB G (G.nbr u c) (some (G.rev u c)) l → InBr G u c (wend G (G.nbr u c) l) := by
  intro l
  induction l with
  | nil => intro u c _; exact InBr.here u c
  | cons q l ih =>
    intro u c h
    obtain ⟨hq, hqe, h'⟩ := h
    refine InBr.there u c q _ ?_ (ih _ _ h')
    simp only [oports, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hq, fun h => hqe (by rw [h])⟩

include ht compat in
/-- **On a tree every node is the start or in a branch at the start.** -/
theorem tree_cover [Fintype V] (s v : V) :
    v = s ∨ ∃ c : Fin D, c.val < G.degree s ∧ InBr G s c v := by
  obtain ⟨l, hl, rfl⟩ := exists_walk ht compat s v
  rcases l with _ | ⟨c, l⟩
  · left; rfl
  · right
    exact ⟨c, hl.1, inBr_of_walk l s c hl.2.2⟩

end tree

end MobilityMatters.Survey.Exploration.TreePolylog
