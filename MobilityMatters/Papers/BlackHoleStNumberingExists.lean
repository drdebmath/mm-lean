module

public import MobilityMatters.Papers.BlackHoleStNumbering

@[expose] public section

/-!
# Every 2-connected port graph has an st-numbering from every node

Lempel, Even and Cederbaum, by incremental ears.  Instead of a list we keep a set `S` of
placed nodes and an injective position `f : V → ℚ` on `S` (`f h = 0`, `f t = 1` for a fixed
neighbour `t` of `h`, all positions in `[0, 1]`), such that every placed node other than `h`
has a placed neighbour of smaller position, and every placed node other than `h` and `t` a
placed neighbour of larger position.  An ear `a, w₁, …, wₖ, b` with `a, b` placed, `f a < f b`
and new interior nodes is placed with positions strictly between `f a` and the next position
after `f a`, increasing along the ear.  When every node is placed, sorting the nodes other
than `h` by position gives the st-numbering.
-/

namespace MobilityMatters.Papers.BlackHoleStNumbering

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

variable {V : Type*} {D : ℕ}

/-- Adjacency is symmetric. -/
theorem adj_symm {G : PortGraph V D} {x y : V} (hxy : Adj G x y) : Adj G y x := by
  obtain ⟨p, hp, rfl⟩ := hxy
  exact ⟨G.rev x p, G.rev_valid x p hp, G.rev_spec x p hp⟩

/-- A walk from a node with a property to a node without it crosses the boundary. -/
theorem exists_cross {R : V → V → Prop} {P : V → Prop} {a b : V}
    (hab : Relation.ReflTransGen R a b) (ha : P a) (hb : ¬ P b) :
    ∃ c d, R c d ∧ P c ∧ ¬ P d := by
  induction hab with
  | refl => exact absurd ha hb
  | @tail c d _ hcd ih =>
    by_cases hc : P c
    · exact ⟨c, d, hcd, hc, hb⟩
    · exact ih hc

/-- A node distinct from two given nodes. -/
theorem exists_ne_ne [Fintype V] [DecidableEq V] (hV : 3 ≤ Fintype.card V) (x y : V) :
    ∃ z, z ≠ x ∧ z ≠ y := by
  have hcard : 0 < ((Finset.univ.erase x).erase y).card := by
    have h1 := Finset.card_erase_le (s := Finset.univ.erase x) (a := y)
    have h2 := Finset.pred_card_le_card_erase (s := Finset.univ.erase x) (a := y)
    have h3 := Finset.card_erase_of_mem (Finset.mem_univ x)
    rw [Finset.card_univ] at h3
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hz
  exact ⟨z, hz.2, hz.1⟩

/-- The invariant of the incremental construction. -/
structure Inv (G : PortGraph V D) (h t : V) (S : Finset V) (f : V → ℚ) : Prop where
  h_mem : h ∈ S
  t_mem : t ∈ S
  f_h : f h = 0
  f_t : f t = 1
  bound : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1
  inj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y
  earlier : ∀ x ∈ S, x ≠ h → ∃ y ∈ S, f y < f x ∧ Adj G y x
  later : ∀ x ∈ S, x ≠ h → x ≠ t → ∃ y ∈ S, f x < f y ∧ Adj G y x

/-- Placing an ear. -/
theorem Inv.extend [DecidableEq V] {G : PortGraph V D} {h t : V} {S : Finset V} {f : V → ℚ}
    (hI : Inv G h t S f) (E : List V) (a b : V)
    (hnd : E.Nodup) (hch : E.IsChain (Adj G)) (hhead : E.head? = some a)
    (hlast : E.getLast? = some b) (ha : a ∈ S) (hb : b ∈ S) (hab : f a < f b)
    (hS : ∀ y ∈ E, y ∈ S → y = a ∨ y = b) (hnew : ∃ y ∈ E, y ∉ S) :
    ∃ S' f', Inv G h t S' f' ∧ S.card < S'.card := by
  classical
  have hne : (S.filter (fun y => f a < f y)).Nonempty := ⟨b, by simp [hb, hab]⟩
  obtain ⟨c, hcmem, hcmin⟩ : ∃ c, c ∈ (S.filter (fun y => f a < f y)).image f ∧
      ∀ z ∈ (S.filter (fun y => f a < f y)).image f, c ≤ z :=
    ⟨_, Finset.min'_mem _ (hne.image f), fun z hz => Finset.min'_le _ z hz⟩
  have hc1 : f a < c := by
    obtain ⟨y, hy, hyc⟩ := Finset.mem_image.mp hcmem
    rw [← hyc]; exact (Finset.mem_filter.mp hy).2
  have hc2 : ∀ y ∈ S, f a < f y → c ≤ f y := fun y hy hlt =>
    hcmin _ (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hy, hlt⟩))
  have hcb : c ≤ f b := hc2 b hb hab
  have hb1 : f b ≤ 1 := (hI.bound b hb).2
  have ha0 : 0 ≤ f a := (hI.bound a ha).1
  -- the ends of the ear
  have hL0 : 0 < E.length := by
    rcases E with _ | _
    · simp at hhead
    · simp
  have hE0 : E[0]'hL0 = a := by
    rw [List.head?_eq_getElem?] at hhead
    exact (List.getElem?_eq_some_iff.mp hhead).2
  have hEL : ∀ k (hk : k < E.length), k + 1 = E.length → E[k] = b := by
    intro k hk hk1
    rw [List.getLast?_eq_getElem?] at hlast
    have hk' : k = E.length - 1 := by omega
    subst hk'
    exact (List.getElem?_eq_some_iff.mp hlast).2
  -- the interior nodes
  have hint : ∀ k (hk : k < E.length), 0 < k → k + 1 < E.length → E[k] ∉ S := by
    intro k hk hk0 hk1 hkS
    rcases hS _ (List.getElem_mem hk) hkS with hka | hkb
    · rw [← hE0] at hka
      have := (hnd.getElem_inj_iff).mp hka
      omega
    · rw [← hEL (E.length - 1) (by omega) (by omega)] at hkb
      have := (hnd.getElem_inj_iff).mp hkb
      omega
  have key : ∀ x ∈ E, x ∉ S → ∃ i, ∃ hi : i + 2 < E.length, E[i + 1] = x := by
    intro x hx hxS
    have hj := List.idxOf_lt_length_iff.mpr hx
    have hEj := List.getElem_idxOf hj
    generalize E.idxOf x = j at hj hEj
    have hj0 : j ≠ 0 := by
      rintro rfl; rw [hE0] at hEj; exact hxS (hEj ▸ ha)
    have hjL : j + 1 ≠ E.length := by
      intro hjL; rw [hEL j hj hjL] at hEj; exact hxS (hEj ▸ hb)
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact ⟨i, by omega, hEj⟩
  -- positions along the ear
  set L : ℚ := (E.length : ℚ) - 1 with hLdef
  have hL2 : ∃ y ∈ E, y ∉ S := hnew
  obtain ⟨y₀, hy₀E, hy₀S⟩ := hL2
  obtain ⟨i₀, hi₀, -⟩ := key y₀ hy₀E hy₀S
  have hLpos : 0 < L := by
    have : (2 : ℚ) < E.length := by exact_mod_cast (by omega : 2 < E.length)
    rw [hLdef]; linarith
  let g : ℕ → ℚ := fun j => f a + (c - f a) * j / L
  have g_lt : ∀ m n : ℕ, m < n → g m < g n := by
    intro m n hmn
    have : (m : ℚ) < n := by exact_mod_cast hmn
    have : (c - f a) * m < (c - f a) * n := mul_lt_mul_of_pos_left this (by linarith)
    have := div_lt_div_of_pos_right this hLpos
    simp only [g]; linarith
  have g_inj : ∀ m n : ℕ, g m = g n → m = n := by
    intro m n hmn
    rcases lt_trichotomy m n with h1 | h1 | h1
    · exact absurd hmn (ne_of_lt (g_lt _ _ h1))
    · exact h1
    · exact absurd hmn (ne_of_gt (g_lt _ _ h1))
  have g0 : g 0 = f a := by simp [g]
  have g_gt : ∀ j : ℕ, 0 < j → f a < g j := fun j hj => g0 ▸ g_lt 0 j hj
  have g_c : ∀ j : ℕ, j + 1 < E.length → g j < c := by
    intro j hj
    have : (j : ℚ) < L := by
      rw [hLdef]
      have : ((j + 1 : ℕ) : ℚ) < E.length := by exact_mod_cast hj
      push_cast at this; linarith
    have h1 : (c - f a) * j < (c - f a) * L := mul_lt_mul_of_pos_left this (by linarith)
    have h2 : (c - f a) * j / L < c - f a := by
      rw [div_lt_iff₀ hLpos]; exact h1
    simp only [g]; linarith
  let f' : V → ℚ := fun x => if x ∈ S then f x else g (E.idxOf x)
  have f'S : ∀ x ∈ S, f' x = f x := fun x hx => by simp [f', hx]
  have f'E : ∀ k (hk : k + 1 < E.length), f' (E[k]'(by omega)) = g k := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [g0, f'S _ (by rw [hE0]; exact ha), hE0]
    · have hn := hint k (by omega) hk0 hk
      simp only [f', hn, ite_false]
      rw [hnd.idxOf_getElem]
  have f'new : ∀ x ∈ E, x ∉ S → f a < f' x ∧ f' x < c := by
    intro x hx hxS
    obtain ⟨i, hi, rfl⟩ := key x hx hxS
    rw [f'E (i + 1) hi]
    exact ⟨g_gt _ (by omega), g_c _ hi⟩
  refine ⟨S ∪ E.toFinset, f', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact Finset.mem_union_left _ hI.h_mem
  · exact Finset.mem_union_left _ hI.t_mem
  · rw [f'S _ hI.h_mem, hI.f_h]
  · rw [f'S _ hI.t_mem, hI.f_t]
  · intro x hx
    by_cases hxS : x ∈ S
    · rw [f'S _ hxS]; exact hI.bound x hxS
    · have hxE : x ∈ E := by simpa [hxS] using hx
      obtain ⟨h1, h2⟩ := f'new x hxE hxS
      constructor <;> linarith
  · intro x hx y hy hxy
    by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
    · rw [f'S _ hxS, f'S _ hyS] at hxy; exact hI.inj x hxS y hyS hxy
    · have hyE : y ∈ E := by simpa [hyS] using hy
      obtain ⟨h1, h2⟩ := f'new y hyE hyS
      rw [f'S _ hxS] at hxy
      have := hc2 x hxS (by linarith)
      linarith
    · have hxE : x ∈ E := by simpa [hxS] using hx
      obtain ⟨h1, h2⟩ := f'new x hxE hxS
      rw [f'S _ hyS] at hxy
      have := hc2 y hyS (by linarith)
      linarith
    · have hxE : x ∈ E := by simpa [hxS] using hx
      have hyE : y ∈ E := by simpa [hyS] using hy
      obtain ⟨i, hi, rfl⟩ := key x hxE hxS
      obtain ⟨k, hk, rfl⟩ := key y hyE hyS
      rw [f'E _ hi, f'E _ hk] at hxy
      have := g_inj _ _ hxy
      simp only [Nat.add_right_cancel_iff] at this
      subst this; rfl
  · intro x hx hxh
    by_cases hxS : x ∈ S
    · obtain ⟨y, hy, hlt, hadj⟩ := hI.earlier x hxS hxh
      exact ⟨y, Finset.mem_union_left _ hy, by rw [f'S _ hy, f'S _ hxS]; exact hlt, hadj⟩
    · have hxE : x ∈ E := by simpa [hxS] using hx
      obtain ⟨i, hi, rfl⟩ := key x hxE hxS
      refine ⟨E[i], Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _)), ?_,
        hch.getElem i (by omega)⟩
      rw [f'E i (by omega), f'E (i + 1) hi]
      exact g_lt _ _ (by omega)
  · intro x hx hxh _
    by_cases hxS : x ∈ S
    · obtain ⟨y, hy, hlt, hadj⟩ := hI.later x hxS hxh (by assumption)
      exact ⟨y, Finset.mem_union_left _ hy, by rw [f'S _ hy, f'S _ hxS]; exact hlt, hadj⟩
    · have hxE : x ∈ E := by simpa [hxS] using hx
      obtain ⟨i, hi, rfl⟩ := key x hxE hxS
      refine ⟨E[i + 2], Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _)),
        ?_, adj_symm (hch.getElem (i + 1) (by omega))⟩
      rw [f'E (i + 1) hi]
      by_cases h3 : i + 3 < E.length
      · rw [f'E (i + 2) h3]; exact g_lt _ _ (by omega)
      · rw [hEL (i + 2) hi (by omega), f'S _ hb]
        have := g_c (i + 1) hi
        linarith
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset Finset.subset_union_left]
    exact ⟨y₀, Finset.mem_union_right _ (List.mem_toFinset.mpr hy₀E), hy₀S⟩

/-- An ear: from a node `x` outside `S` that reaches `c ∈ S` avoiding `u`, a path of distinct
nodes outside `S` from `x` to a node `v ∈ S`, `v ≠ u`. -/
theorem exists_ear {G : PortGraph V D} (S : Finset V) (u c : V) (hc : c ∈ S) (x : V)
    (hx : Relation.ReflTransGen (fun a d => a ≠ u ∧ d ≠ u ∧ Adj G a d) x c) :
    x ∉ S → ∃ P : List V, ∃ v, (x :: P).Nodup ∧ (∀ y ∈ x :: P, y ∉ S) ∧ v ∈ S ∧ v ≠ u ∧
      (x :: (P ++ [v])).IsChain (Adj G) := by
  induction hx using Relation.ReflTransGen.head_induction_on with
  | refl => intro h; exact absurd hc h
  | @head x y hxy _ ih =>
    intro hxS
    obtain ⟨-, hyu, hadj⟩ := hxy
    by_cases hyS : y ∈ S
    · exact ⟨[], y, by simp, by simpa using hxS, hyS, hyu, by simp [hadj]⟩
    · obtain ⟨P, v, hnd, hout, hv, hvu, hch⟩ := ih hyS
      by_cases hxP : x ∈ y :: P
      · obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hxP
        refine ⟨l₂, v, ?_, ?_, hv, hvu, ?_⟩
        · rw [hl] at hnd; exact hnd.sublist (List.sublist_append_right _ _)
        · intro z hz; apply hout; rw [hl]; exact List.mem_append_right _ hz
        · have : (y :: (P ++ [v])) = l₁ ++ (x :: (l₂ ++ [v])) := by
            rw [← List.cons_append, hl]; simp
          rw [this] at hch; exact hch.right_of_append
      · refine ⟨y :: P, v, List.nodup_cons.mpr ⟨hxP, hnd⟩, ?_, hv, hvu, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hxS
          · exact hout z hz
        · exact hch.cons (by simp [hadj])

/-- One step: if some node is not placed, a larger placed set exists. -/
theorem Inv.step [Fintype V] [DecidableEq V] {G : PortGraph V D} (hG : TwoConnected G)
    {h t : V} {S : Finset V} {f : V → ℚ} (hI : Inv G h t S f) (hht : h ≠ t)
    (hS : S ≠ Finset.univ) : ∃ S' f', Inv G h t S' f' ∧ S.card < S'.card := by
  obtain ⟨y, hy⟩ : ∃ y, y ∉ S := by
    by_contra hcon; push Not at hcon
    exact hS (Finset.eq_univ_of_forall hcon)
  obtain ⟨z, hzy, hzh⟩ := exists_ne_ne hG.1 y h
  have hwalk := Relation.ReflTransGen.mono (p := Adj G) (fun _ _ hab => hab.2.2)
    _ _ (hG.2 z y h hzy.symm hzh.symm)
  obtain ⟨w, u, hwu, hw, hu⟩ := exists_cross (P := fun x => x ∉ S) hwalk hy
    (by simpa using hI.h_mem)
  simp only [not_not] at hu
  have hwu' : w ≠ u := by rintro rfl; exact hw hu
  set c := if u = h then t else h with hcdef
  have hcS : c ∈ S := by by_cases huh : u = h <;> simp [hcdef, huh, hI.h_mem, hI.t_mem]
  have hcu : c ≠ u := by
    by_cases huh : u = h
    · simp only [hcdef, huh, ite_true]; exact hht.symm
    · simp only [hcdef, huh, ite_false]; exact Ne.symm huh
  obtain ⟨P, v, hnd, hout, hv, hvu, hch⟩ := exists_ear S u c hcS w (hG.2 u w c hwu' hcu) hw
  have huE : u ∉ w :: P := fun h' => hout u h' hu
  have hvE : v ∉ w :: P := fun h' => hout v h' hv
  let E : List V := u :: (w :: (P ++ [v]))
  have hEeq : E = (u :: w :: P) ++ [v] := rfl
  have hEnd : E.Nodup := by
    rw [hEeq, List.nodup_append]
    refine ⟨List.nodup_cons.mpr ⟨huE, hnd⟩, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hvu.symm
    · rintro rfl; exact hvE ha
  have hEch : E.IsChain (Adj G) := hch.cons (by simp [adj_symm hwu])
  have hEh : E.head? = some u := rfl
  have hEl : E.getLast? = some v := by rw [hEeq, List.getLast?_concat]
  have hES : ∀ x ∈ E, x ∈ S → x = u ∨ x = v := by
    intro x hx hxS
    rw [hEeq, List.mem_append] at hx
    rcases hx with hx | hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl rfl
      · exact absurd hxS (hout x hx)
    · exact Or.inr (List.mem_singleton.mp hx)
  have hEnew : ∃ x ∈ E, x ∉ S := ⟨w, by simp [E], hw⟩
  have hfuv : f u ≠ f v := fun he => hvu (hI.inj u hu v hv he).symm
  rcases lt_or_gt_of_ne hfuv with hlt | hlt
  · exact hI.extend E u v hEnd hEch hEh hEl hu hv hlt hES hEnew
  · refine hI.extend E.reverse v u (List.nodup_reverse.mpr hEnd) ?_
      (by rw [List.head?_reverse, hEl])
      (by rw [List.getLast?_reverse, hEh]) hv hu hlt ?_ ?_
    · exact List.isChain_reverse.mpr (hEch.imp (fun _ _ hab => adj_symm hab))
    · intro x hx hxS
      rcases hES x (List.mem_reverse.mp hx) hxS with h1 | h1
      · exact Or.inr h1
      · exact Or.inl h1
    · obtain ⟨x, hx, hxS⟩ := hEnew
      exact ⟨x, List.mem_reverse.mpr hx, hxS⟩

/-- Iterating the step until every node is placed. -/
theorem Inv.full [Fintype V] [DecidableEq V] {G : PortGraph V D} (hG : TwoConnected G)
    {h t : V} (hht : h ≠ t) :
    ∀ n : ℕ, ∀ (S : Finset V) (f : V → ℚ), Inv G h t S f → Fintype.card V - S.card ≤ n →
      ∃ f, Inv G h t Finset.univ f := by
  intro n
  induction n with
  | zero =>
    intro S f hI hn
    have : S = Finset.univ := Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S)
      (by omega))
    exact ⟨f, this ▸ hI⟩
  | succ n ih =>
    intro S f hI hn
    by_cases hS : S = Finset.univ
    · exact ⟨f, hS ▸ hI⟩
    · obtain ⟨S', f', hI', hcard⟩ := hI.step hG hht hS
      exact ih S' f' hI' (by have := Finset.card_le_univ S'; omega)

/-- From a complete placement to an st-numbering. -/
theorem stNumbering_of_inv [Fintype V] [DecidableEq V] {G : PortGraph V D} {h t : V}
    {f : V → ℚ} (hI : Inv G h t Finset.univ f) (hadj : Adj G h t) :
    Nonempty (StNumbering G h) := by
  let le : V → V → Bool := fun x y => decide (f x ≤ f y)
  let seq := ((Finset.univ.erase h).toList).mergeSort le
  have hperm : seq.Perm ((Finset.univ.erase h).toList) := List.mergeSort_perm _ _
  have hsort : seq.Pairwise (fun a b => le a b = true) :=
    List.pairwise_mergeSort (fun a b c hab hbc => by
      simp only [le, decide_eq_true_eq] at *; linarith)
      (fun a b => by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) _
  have hmem : ∀ x, x ∈ seq ↔ x ≠ h := by intro x; rw [hperm.mem_iff]; simp
  have hnd : seq.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hle : ∀ i j (hi : i < seq.length) (hj : j < seq.length), i < j → f seq[i] ≤ f seq[j] := by
    intro i j hi hj hij
    have := List.pairwise_iff_getElem.mp hsort i j hi hj hij
    simpa [le] using this
  have hord : ∀ i j (hi : i < seq.length) (hj : j < seq.length), f seq[i] < f seq[j] → i < j := by
    intro i j hi hj hlt
    by_contra hcon
    rcases Nat.lt_or_ge j i with hji | hji
    · have := hle j i hj hi hji; linarith
    · have : i = j := by omega
      subst this; exact lt_irrefl _ hlt
  refine ⟨⟨seq, hnd, hmem, ?_, ?_⟩⟩
  · intro j hj
    obtain ⟨y, -, hy, hadjy⟩ := hI.earlier seq[j] (Finset.mem_univ _)
      ((hmem _).mp (List.getElem_mem hj))
    by_cases hyh : y = h
    · left; rw [← hyh]; exact hadjy
    · right
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hmem y).mpr hyh)
      exact ⟨i, hord i j hi hj hy, hadjy⟩
  · intro j hj
    by_cases hxt : seq[j] = t
    · left
      refine ⟨?_, hxt ▸ hadj⟩
      by_contra hne
      have hk : j + 1 < seq.length := by omega
      have hne' : seq[j + 1] ≠ t := by
        rw [← hxt]; intro heq; have := (hnd.getElem_inj_iff).mp heq; omega
      have h1 : f seq[j + 1] < 1 := by
        rcases lt_or_eq_of_le (hI.bound seq[j + 1] (Finset.mem_univ _)).2 with h1 | h1
        · exact h1
        · exact absurd (hI.inj _ (Finset.mem_univ _) t (Finset.mem_univ _) (h1.trans hI.f_t.symm))
            hne'
      have := hle j (j + 1) hj hk (by omega)
      rw [hxt, hI.f_t] at this; linarith
    · right
      obtain ⟨y, -, hy, hadjy⟩ := hI.later seq[j] (Finset.mem_univ _)
        ((hmem _).mp (List.getElem_mem hj)) hxt
      have hyh : y ≠ h := by
        rintro rfl
        have := (hI.bound seq[j] (Finset.mem_univ _)).1
        rw [hI.f_h] at hy; linarith
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hmem y).mpr hyh)
      exact ⟨i, hi, hord j i hj hi hy, hadjy⟩

/-- **Every 2-connected port graph has an st-numbering from every node** (Lempel, Even and
Cederbaum). -/
theorem stNumbering_exists {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : PortGraph V D) (hG : TwoConnected G) (h : V) : Nonempty (StNumbering G h) := by
  -- a neighbour `t ≠ h` of `h`
  have hV : 2 ≤ Fintype.card V := le_trans (by norm_num) hG.1
  obtain ⟨x, hxh⟩ : ∃ x, x ≠ h := by
    obtain ⟨x, hx, -⟩ := exists_ne_ne hG.1 h h
    exact ⟨x, hx⟩
  obtain ⟨z, hzx, hzh⟩ := exists_ne_ne hG.1 x h
  have hwalk := Relation.ReflTransGen.mono (p := Adj G) (fun _ _ hab => hab.2.2)
    _ _ (hG.2 z h x hzh.symm hzx.symm)
  obtain ⟨c, t, hct, hc, ht⟩ := exists_cross (P := fun y => y = h) hwalk rfl hxh
  subst hc
  have hth : c ≠ t := fun he => ht he.symm
  -- the initial placement `{h, t}`
  let f : V → ℚ := fun y => if y = t then 1 else 0
  have hI : Inv G c t {c, t} f := by
    refine ⟨by simp, by simp, by simp [f, hth], by simp [f], ?_, ?_, ?_, ?_⟩
    · intro y _; by_cases hy : y = t <;> simp [f, hy]
    · intro y hy y' hy' hyy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy hy'
      rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl <;> simp_all [f]
    · intro y hy hyh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact absurd rfl hyh
      · exact ⟨c, by simp, by simp [f, hth], hct⟩
    · intro y hy hyh hyt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact absurd rfl hyh
      · exact absurd rfl hyt
  obtain ⟨f', hI'⟩ := Inv.full hG hth _ _ _ hI le_rfl
  exact stNumbering_of_inv hI' hct

end MobilityMatters.Papers.BlackHoleStNumbering
