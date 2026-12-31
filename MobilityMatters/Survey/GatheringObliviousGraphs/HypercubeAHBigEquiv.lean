module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHDests

@[expose] public section

/-!
# Algorithm `A_H`: the moves of Tasks T2–T8 (`coreBig`) are equivariant

Source: [Cicerone2025Gathering] §5.2 (Tasks T2–T8 are defined from invariant data: the cuts of
the bounding sub-cube, their occupancies, the DMA failures).  Subtask of #1190
(`HypercubeAHFullRecover.full_recovers`).

* `coreBig_actSet`: an automorphism `g` maps the moves of `coreBig` at `q` in `T` to the moves at
  `g q` in `g T` (a cut `(i, s)` goes to `(g.perm i, xor s (g.mask (g.perm i)))`).
* `ahFlips_eq_coreBig`: for `b = |free T| ≥ 4` the symmetrised rule `ahFlips` is `coreBig` itself.

Proof: every ingredient of `coreBig` is transported by `g` (cuts by `actPr g`: `pairs`, `oS`,
`oD`, `mx`, `L0`–`L3`, `half`, `dEmpty`, the failures (a)–(c)); so `g` maps each branch condition
to itself and each move to its image (`coreBig_act_fwd`); the converse is the same statement for
`g⁻¹`.

| Source | Lean name | Status |
| --- | --- | --- |
| §5.2 T2–T8 (equivariance) | `coreBig_actSet` | PROVED |
| §5.2 T2–T8, `b ≥ 4` | `ahFlips_eq_coreBig` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

variable {d : ℕ}

/-! ## Transport of the ingredients -/

/-- Cancelling a common right `xor` mask on `Bool`: `xor a m = xor b m ↔ a = b`.  This is how a
change of side by an automorphism mask (`g.mask`) is undone in `side_act` and `actPr_injective`. -/
theorem xor_eq_xor_iff_left (a b m : Bool) : (xor a m = xor b m) ↔ a = b := by
  cases a <;> cases b <;> cases m <;> decide

/-- The side of a cut is transported: `x i = s` iff `g x` is on the side `xor s (mask)` of
`g.perm i`. -/
theorem side_act (g : Auto d) (x : W d) (i : Fin d) (s : Bool) :
    act g x (g.perm i) = xor s (g.mask (g.perm i)) ↔ x i = s := by
  rw [act_apply_perm]; exact xor_eq_xor_iff_left _ _ _

/-- The negated form of `side_act`: `g x` is off the side `xor s (mask)` of `g.perm i` iff `x i ≠ s`
(used for the `D`-side counts `oD` and the empty `D`-side nodes `dEmpty`). -/
theorem side_act_ne (g : Auto d) (x : W d) (i : Fin d) (s : Bool) :
    act g x (g.perm i) ≠ xor s (g.mask (g.perm i)) ↔ x i ≠ s :=
  not_congr (side_act g x i s)

/-- `act g` is injective, as an `iff` for `simp`. -/
theorem act_inj (g : Auto d) (u v : W d) : act g u = act g v ↔ u = v :=
  (act_injective g).eq_iff

/-- An existential over the image `actSet g S` is an existential over `S`, read through `act g`. -/
theorem exists_mem_actSet (g : Auto d) (S : Finset (W d)) (P : W d → Prop) :
    (∃ v ∈ actSet g S, P v) ↔ ∃ u ∈ S, P (act g u) := by
  constructor
  · rintro ⟨v, hv, hp⟩
    exact ⟨act g⁻¹ v, (mem_actSet g S v).1 hv, by simpa using hp⟩
  · rintro ⟨u, hu, hp⟩
    exact ⟨act g u, (act_mem_actSet g S u).2 hu, hp⟩

/-- A universal over the image `actSet g S` is a universal over `S`, read through `act g`. -/
theorem forall_mem_actSet (g : Auto d) (S : Finset (W d)) (P : W d → Prop) :
    (∀ v ∈ actSet g S, P v) ↔ ∀ u ∈ S, P (act g u) := by
  constructor
  · intro h u hu; exact h _ ((act_mem_actSet g S u).2 hu)
  · intro h v hv
    have := h _ ((mem_actSet g S v).1 hv)
    simpa using this

/-- Adjacency is transported: `g v` is a neighbour of `g u` in `Q_d` iff `v` is a neighbour of `u`
(the flipped coordinate `k` goes to `g.perm k`).  Used for the adjacency clause of failure (c). -/
theorem exists_flip_act (g : Auto d) (u v : W d) :
    (∃ k, act g v = flip (act g u) k) ↔ ∃ k, v = flip u k := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨k, rfl⟩ := g.perm.surjective k
    rw [← act_flip] at hk
    exact ⟨k, act_injective g hk⟩
  · rintro ⟨k, rfl⟩; exact ⟨g.perm k, act_flip g u k⟩

/-- The free coordinates are transported: `g.perm i` is free in `g S` iff `i` is free in `S`
(the pointwise form of `free_actSet`). -/
theorem free_act_mem (g : Auto d) (S : Finset (W d)) (i : Fin d) :
    g.perm i ∈ free (actSet g S) ↔ i ∈ free S := by
  rw [free_actSet, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, e⟩; rwa [← g.perm.injective e]
  · intro h; exact ⟨i, h, rfl⟩

/-- The action of an automorphism on the cuts. -/
def actPr (g : Auto d) (pr : Fin d × Bool) : Fin d × Bool :=
  (g.perm pr.1, xor pr.2 (g.mask (g.perm pr.1)))

/-- Every cut `(i, s)` is the image under `actPr g` of the cut `(g.perm⁻¹ i, xor s (g.mask i))`. -/
theorem actPr_surj (g : Auto d) (pr : Fin d × Bool) : ∃ pr0, actPr g pr0 = pr := by
  obtain ⟨i, s⟩ := pr
  refine ⟨(g.perm.symm i, xor s (g.mask i)), ?_⟩
  simp only [actPr, Equiv.apply_symm_apply]
  generalize g.mask i = m
  cases s <;> cases m <;> rfl

/-- The action `actPr g` on the cuts is injective. -/
theorem actPr_injective (g : Auto d) : Function.Injective (actPr g) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  simp only [actPr, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  obtain rfl := g.perm.injective h1
  rw [xor_eq_xor_iff_left] at h2
  rw [h2]

/-- If membership of the image cut `actPr g (i, s)` in `A` matches membership of `(i, s)` in `B`
for every cut, then `A` is the image of `B` under `actPr g`. -/
theorem eq_image_actPr (g : Auto d) {A B : Finset (Fin d × Bool)}
    (h : ∀ i s, (g.perm i, xor s (g.mask (g.perm i))) ∈ A ↔ (i, s) ∈ B) :
    A = B.image (actPr g) := by
  ext pr'
  obtain ⟨⟨i, s⟩, rfl⟩ := actPr_surj g pr'
  rw [Finset.mem_image]
  refine (h i s).trans ⟨fun hb => ⟨(i, s), hb, rfl⟩, ?_⟩
  rintro ⟨p0, hp0, e⟩
  rwa [← actPr_injective g e]

/-- Under the hypothesis of `eq_image_actPr`, `A` and `B` have the same number of cuts
(`actPr g` is injective). -/
theorem card_act_pr (g : Auto d) {A B : Finset (Fin d × Bool)}
    (h : ∀ i s, (g.perm i, xor s (g.mask (g.perm i))) ∈ A ↔ (i, s) ∈ B) :
    A.card = B.card := by
  rw [eq_image_actPr g h, Finset.card_image_of_injective _ (actPr_injective g)]

/-- Under the hypothesis of `eq_image_actPr`, `A` is nonempty iff `B` is.  This transports the
branch tests `(L1 S).Nonempty`, `(L2 S).Nonempty`, … of `coreBig`. -/
theorem nonempty_act_pr (g : Auto d) {A B : Finset (Fin d × Bool)}
    (h : ∀ i s, (g.perm i, xor s (g.mask (g.perm i))) ∈ A ↔ (i, s) ∈ B) :
    A.Nonempty ↔ B.Nonempty := by
  rw [← Finset.card_pos, ← Finset.card_pos, card_act_pr g h]

/-- If `act g x ∈ A ↔ x ∈ B` for every node `x`, then `A` is the image of `B` under `act g`. -/
theorem eq_image_act (g : Auto d) {A B : Finset (W d)} (h : ∀ x, act g x ∈ A ↔ x ∈ B) :
    A = B.image (act g) := by
  ext y
  rw [Finset.mem_image]
  constructor
  · intro hy
    exact ⟨act g⁻¹ y, (h _).1 (by simpa using hy), by simp⟩
  · rintro ⟨x, hx, rfl⟩; exact (h x).2 hx

/-- Counting the nodes of `g S` that satisfy `P` is counting the nodes `v` of `S` with `P (g v)`
(`act g` is injective). -/
theorem card_filter_actSet (g : Auto d) (S : Finset (W d)) (P : W d → Prop)
    [DecidablePred P] :
    ((actSet g S).filter P).card = (S.filter (fun v => P (act g v))).card := by
  unfold actSet
  rw [Finset.filter_image, Finset.card_image_of_injective _ (act_injective g)]

/-- The cuts of the bounding sub-cube are transported: `actPr g (i, s)` is a cut of `g S` iff
`(i, s)` is a cut of `S`. -/
theorem pairs_act_mem (g : Auto d) (S : Finset (W d)) (i : Fin d) (s : Bool) :
    (g.perm i, xor s (g.mask (g.perm i))) ∈ pairs (actSet g S) ↔ (i, s) ∈ pairs S := by
  simp only [pairs, Finset.mem_product, Finset.mem_univ, and_true]
  exact free_act_mem g S i

/-- The `S`-side occupancy of a cut is invariant: `oS (g S) (actPr g (i, s)) = oS S (i, s)`. -/
theorem oS_act (g : Auto d) (S : Finset (W d)) (i : Fin d) (s : Bool) :
    oS (actSet g S) (g.perm i, xor s (g.mask (g.perm i))) = oS S (i, s) := by
  unfold oS
  rw [card_filter_actSet]
  congr 1
  apply Finset.filter_congr
  intro v _
  exact side_act g v i s

/-- The `D`-side occupancy of a cut is invariant: `oD (g S) (actPr g (i, s)) = oD S (i, s)`. -/
theorem oD_act (g : Auto d) (S : Finset (W d)) (i : Fin d) (s : Bool) :
    oD (actSet g S) (g.perm i, xor s (g.mask (g.perm i))) = oD S (i, s) := by
  unfold oD
  rw [card_filter_actSet]
  congr 1
  apply Finset.filter_congr
  intro v _
  exact side_act_ne g v i s

/-- The largest `D`-side occupancy `mx` is invariant under automorphisms. -/
theorem mx_actSet (g : Auto d) (S : Finset (W d)) : mx (actSet g S) = mx S := by
  unfold mx
  rw [eq_image_actPr g (pairs_act_mem g S), Finset.sup_image]
  apply Finset.sup_congr rfl
  rintro ⟨i, s⟩ _
  exact oD_act g S i s

/-- `L0` (cuts of largest `D`-side occupancy) is transported by `actPr g`. -/
theorem L0_act_mem (g : Auto d) (S : Finset (W d)) (i : Fin d) (s : Bool) :
    (g.perm i, xor s (g.mask (g.perm i))) ∈ L0 (actSet g S) ↔ (i, s) ∈ L0 S := by
  simp only [L0, Finset.mem_filter, pairs_act_mem, oD_act, mx_actSet]

/-- `L1` (cuts of `L0` whose `S`-side has fewer occupied nodes) is transported by `actPr g`. -/
theorem L1_act_mem (g : Auto d) (S : Finset (W d)) (i : Fin d) (s : Bool) :
    (g.perm i, xor s (g.mask (g.perm i))) ∈ L1 (actSet g S) ↔ (i, s) ∈ L1 S := by
  simp only [L1, Finset.mem_filter, L0_act_mem, oS_act, oD_act]

/-- `half` (half the number of nodes of `Q_b`) is invariant under automorphisms, since `b` is
(`card_free_actSet`). -/
theorem half_actSet (g : Auto d) (S : Finset (W d)) : half (actSet g S) = half S := by
  simp only [half, card_free_actSet]

/-- The empty `D`-side nodes of `Q_b` are transported: `g x` is one for the cut `actPr g (i, s)`
of `g S` iff `x` is one for `(i, s)` of `S`. -/
theorem dEmpty_act_mem (g : Auto d) (S : Finset (W d)) (i : Fin d) (s : Bool) (x : W d) :
    act g x ∈ dEmpty (actSet g S) (g.perm i, xor s (g.mask (g.perm i))) ↔
      x ∈ dEmpty S (i, s) := by
  simp only [dEmpty, Finset.mem_filter, Finset.mem_univ, true_and, inQb_actSet, side_act_ne,
    act_mem_actSet]

/-- The number of empty `D`-side nodes of `Q_b` of a cut is invariant under automorphisms. -/
theorem dEmpty_card_act (g : Auto d) (S : Finset (W d)) (i : Fin d) (s : Bool) :
    (dEmpty (actSet g S) (g.perm i, xor s (g.mask (g.perm i)))).card =
      (dEmpty S (i, s)).card := by
  rw [eq_image_act g (dEmpty_act_mem g S i s),
    Finset.card_image_of_injective _ (act_injective g)]

/-- DMA failure (a) is transported by `actPr g`. -/
theorem failA_act (g : Auto d) (S : Finset (W d)) (i : Fin d) (s : Bool) :
    failA (actSet g S) (g.perm i, xor s (g.mask (g.perm i))) ↔ failA S (i, s) := by
  simp only [failA, oS_act, oD_act, half_actSet]

/-- DMA failure (b) is transported by `actPr g`. -/
theorem failB_act (g : Auto d) (S : Finset (W d)) (i : Fin d) (s : Bool) :
    failB (actSet g S) (g.perm i, xor s (g.mask (g.perm i))) ↔ failB S (i, s) := by
  simp only [failB, oS_act, dEmpty_card_act, forall_mem_actSet, side_act, ← act_flip,
    dEmpty_act_mem]

/-- DMA failure (c) is transported by `actPr g`. -/
theorem failC_act (g : Auto d) (S : Finset (W d)) (i : Fin d) (s : Bool) :
    failC (actSet g S) (g.perm i, xor s (g.mask (g.perm i))) ↔ failC S (i, s) := by
  simp only [failC, oS_act, dEmpty_card_act, forall_mem_actSet, exists_mem_actSet, side_act,
    ne_eq, act_inj, exists_flip_act, ← act_flip, dEmpty_act_mem]

/-- `L2` (cuts of `L1` meeting the DMA condition, i.e. no failure (a)–(c)) is transported by
`actPr g`. -/
theorem L2_act_mem (g : Auto d) (S : Finset (W d)) (i : Fin d) (s : Bool) :
    (g.perm i, xor s (g.mask (g.perm i))) ∈ L2 (actSet g S) ↔ (i, s) ∈ L2 S := by
  simp only [L2, Finset.mem_filter, L1_act_mem, failA_act, failB_act, failC_act]

/-- The crossing condition is transported: some robot node on the `S`-side of the cut
`actPr g (i, s)` of `g S` has an empty neighbour across it iff the same holds for `(i, s)` of `S`.
This is the filter of `L3` and the test of Task T6. -/
theorem cross_act (g : Auto d) (S : Finset (W d)) (i : Fin d) (s : Bool) :
    (∃ v ∈ actSet g S, v (g.perm i) = xor s (g.mask (g.perm i)) ∧
        flip v (g.perm i) ∉ actSet g S) ↔ ∃ v ∈ S, v i = s ∧ flip v i ∉ S := by
  simp only [exists_mem_actSet, side_act, ← act_flip, act_mem_actSet]

/-- `L3` (cuts of `L2` with a robot node whose neighbour across the cut is empty) is transported
by `actPr g`. -/
theorem L3_act_mem (g : Auto d) (S : Finset (W d)) (i : Fin d) (s : Bool) :
    (g.perm i, xor s (g.mask (g.perm i))) ∈ L3 (actSet g S) ↔ (i, s) ∈ L3 S := by
  simp only [L3, Finset.mem_filter, L2_act_mem]
  exact and_congr Iff.rfl (cross_act g S i s)

/-- The cuts of `L1` with failure (a) (the test of Task T5.a) are transported by `actPr g`. -/
theorem L1A_act_mem (g : Auto d) (S : Finset (W d)) (i : Fin d) (s : Bool) :
    (g.perm i, xor s (g.mask (g.perm i))) ∈ (L1 (actSet g S)).filter (failA (actSet g S)) ↔
      (i, s) ∈ (L1 S).filter (failA S) := by
  simp only [Finset.mem_filter, L1_act_mem, failA_act]

/-- The cuts of `L1` with failure (b) (the test of Task T5.b) are transported by `actPr g`. -/
theorem L1B_act_mem (g : Auto d) (S : Finset (W d)) (i : Fin d) (s : Bool) :
    (g.perm i, xor s (g.mask (g.perm i))) ∈ (L1 (actSet g S)).filter (failB (actSet g S)) ↔
      (i, s) ∈ (L1 S).filter (failB S) := by
  simp only [Finset.mem_filter, L1_act_mem, failB_act]

/-- The cuts of `L1` with failure (c) (the cuts used by Task T5.c) are transported by `actPr g`. -/
theorem L1C_act_mem (g : Auto d) (S : Finset (W d)) (i : Fin d) (s : Bool) :
    (g.perm i, xor s (g.mask (g.perm i))) ∈ (L1 (actSet g S)).filter (failC (actSet g S)) ↔
      (i, s) ∈ (L1 S).filter (failC S) := by
  simp only [Finset.mem_filter, L1_act_mem, failC_act]

/-- The test that selects Task T6 over T7 (some cut of `L0` with a robot node whose neighbour
across it is empty) holds in `g S` iff it holds in `S`. -/
theorem t6_act (g : Auto d) (S : Finset (W d)) :
    (∃ pr ∈ L0 (actSet g S), ∃ v ∈ actSet g S, v pr.1 = pr.2 ∧ flip v pr.1 ∉ actSet g S) ↔
      ∃ pr ∈ L0 S, ∃ v ∈ S, v pr.1 = pr.2 ∧ flip v pr.1 ∉ S := by
  constructor
  · rintro ⟨pr', hpr, hv⟩
    obtain ⟨⟨i, s⟩, rfl⟩ := actPr_surj g pr'
    exact ⟨(i, s), (L0_act_mem g S i s).1 hpr, (cross_act g S i s).1 hv⟩
  · rintro ⟨⟨i, s⟩, hpr, hv⟩
    exact ⟨_, (L0_act_mem g S i s).2 hpr, (cross_act g S i s).2 hv⟩

/-! ## The branches -/

/-- One direction of the equivariance, for every automorphism. -/
theorem coreBig_act_fwd (g : Auto d) (S : Finset (W d)) (q : W d) (j : Fin d)
    (h : j ∈ coreBig S q) : g.perm j ∈ coreBig (actSet g S) (act g q) := by
  have c1 := nonempty_act_pr g (L1_act_mem g S)
  have c2 := nonempty_act_pr g (L2_act_mem g S)
  have c3 := card_act_pr g (L2_act_mem g S)
  have c4 := nonempty_act_pr g (L3_act_mem g S)
  have c5 := nonempty_act_pr g (L1A_act_mem g S)
  have c6 := nonempty_act_pr g (L1B_act_mem g S)
  have c7 : (actSet g S).card < 2 ^ (free (actSet g S)).card ↔ S.card < 2 ^ (free S).card := by
    rw [card_actSet, card_free_actSet]
  have c8 := t6_act g S
  unfold coreBig at h ⊢
  by_cases h1 : (L1 S).Nonempty
  · rw [ite_eq_left h1] at h; rw [ite_eq_left (c1.2 h1)]
    by_cases h2 : (L2 S).Nonempty
    · rw [ite_eq_left h2] at h; rw [ite_eq_left (c2.2 h2)]
      by_cases h3 : (L2 S).card = 1
      · rw [ite_eq_left h3] at h; rw [ite_eq_left (c3.trans h3)]
        -- T2
        obtain ⟨-, s, hs, hq⟩ := Finset.mem_filter.1 h
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, xor s (g.mask (g.perm j)),
          (L2_act_mem g S j s).2 hs, (side_act g q j s).2 hq⟩
      · rw [ite_eq_right h3] at h; rw [ite_eq_right (fun e => h3 (c3.symm.trans e))]
        by_cases h4 : (L3 S).Nonempty
        · rw [ite_eq_left h4] at h; rw [ite_eq_left (c4.2 h4)]
          -- T3
          obtain ⟨-, s, hs, hq, hf⟩ := Finset.mem_filter.1 h
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, xor s (g.mask (g.perm j)),
            (L3_act_mem g S j s).2 hs, (side_act g q j s).2 hq, ?_⟩
          rw [← act_flip, act_mem_actSet]; exact hf
        · rw [ite_eq_right h4] at h; rw [ite_eq_right (fun e => h4 (c4.1 e))]
          -- T4
          obtain ⟨-, s, hs, hq, k, hk1, hk2, hk3⟩ := Finset.mem_filter.1 h
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, xor s (g.mask (g.perm j)),
            (L2_act_mem g S j s).2 hs, (side_act g q j s).2 hq, g.perm k, ?_, ?_, ?_⟩
          · rw [← act_flip, inQb_actSet]; exact hk1
          · rw [← act_flip]; exact (side_act g _ j s).2 hk2
          · rw [← act_flip, act_mem_actSet]; exact hk3
    · rw [ite_eq_right h2] at h; rw [ite_eq_right (fun e => h2 (c2.1 e))]
      by_cases h5 : ((L1 S).filter (failA S)).Nonempty
      · rw [ite_eq_left h5] at h; rw [ite_eq_left (c5.2 h5)]
        -- T5.a
        obtain ⟨-, s, hs, v, hv, hvj, hq⟩ := Finset.mem_filter.1 h
        subst hq
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, xor s (g.mask (g.perm j)),
          (L1A_act_mem g S j s).2 hs, act g v, (act_mem_actSet g S v).2 hv,
          (side_act g v j s).2 hvj, act_flip g v j⟩
      · rw [ite_eq_right h5] at h; rw [ite_eq_right (fun e => h5 (c5.1 e))]
        by_cases h6 : ((L1 S).filter (failB S)).Nonempty
        · rw [ite_eq_left h6] at h; rw [ite_eq_left (c6.2 h6)]
          -- T5.b
          obtain ⟨-, i, s, hs, hq, hin, hf⟩ := Finset.mem_filter.1 h
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, g.perm i, xor s (g.mask (g.perm i)),
            (L1B_act_mem g S i s).2 hs, (side_act g q i s).2 hq, ?_, ?_⟩
          · rw [← act_flip, inQb_actSet]; exact hin
          · rw [← act_flip]; exact (side_act g _ i s).2 hf
        · rw [ite_eq_right h6] at h; rw [ite_eq_right (fun e => h6 (c6.1 e))]
          -- T5.c
          obtain ⟨-, i, s, hs, w, hw, hq, v₂, hv₂, hv₂i, hne, hf⟩ := Finset.mem_filter.1 h
          subst hq
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, g.perm i, xor s (g.mask (g.perm i)),
            (L1C_act_mem g S i s).2 hs, act g w, (dEmpty_act_mem g S i s w).2 hw,
            act_flip g w i, act g v₂, (act_mem_actSet g S v₂).2 hv₂,
            (side_act g v₂ i s).2 hv₂i, fun e => hne (act_injective g e), ?_⟩
          rw [← act_flip, hf]
  · rw [ite_eq_right h1] at h; rw [ite_eq_right (fun e => h1 (c1.1 e))]
    by_cases h7 : S.card < 2 ^ (free S).card
    · rw [ite_eq_left h7] at h; rw [ite_eq_left (c7.2 h7)]
      by_cases h8 : ∃ pr ∈ L0 S, ∃ v ∈ S, v pr.1 = pr.2 ∧ flip v pr.1 ∉ S
      · rw [ite_eq_left h8] at h; rw [ite_eq_left (c8.2 h8)]
        -- T6
        obtain ⟨-, s, hs, hq, hf⟩ := Finset.mem_filter.1 h
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, xor s (g.mask (g.perm j)),
          (L0_act_mem g S j s).2 hs, (side_act g q j s).2 hq, ?_⟩
        rw [← act_flip, act_mem_actSet]; exact hf
      · rw [ite_eq_right h8] at h; rw [ite_eq_right (fun e => h8 (c8.1 e))]
        -- T7
        obtain ⟨-, i, s, hs, hq, hin, hfi, hf⟩ := Finset.mem_filter.1 h
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, g.perm i, xor s (g.mask (g.perm i)),
          (L0_act_mem g S i s).2 hs, (side_act g q i s).2 hq, ?_, ?_, ?_⟩
        · rw [← act_flip, inQb_actSet]; exact hin
        · rw [← act_flip]; exact (side_act g _ i s).2 hfi
        · rw [← act_flip, act_mem_actSet]; exact hf
    · rw [ite_eq_right h7] at h; rw [ite_eq_right (fun e => h7 (c7.1 e))]
      -- T8
      obtain ⟨-, hf⟩ := Finset.mem_filter.1 h
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [← act_flip, act_mem_actSet]; exact hf

/-- **`coreBig` is equivariant.** -/
theorem coreBig_actSet (g : Auto d) (T : Finset (W d)) (q : W d) :
    coreBig (actSet g T) (act g q) = (coreBig T q).image g.perm := by
  ext j
  obtain ⟨i, rfl⟩ := g.perm.surjective j
  rw [Finset.mem_image]
  constructor
  · intro h
    refine ⟨i, ?_, rfl⟩
    have := coreBig_act_fwd g⁻¹ _ _ _ h
    rw [actSet_inv_actSet, act_inv_act] at this
    simpa using this
  · rintro ⟨i', hi', e⟩
    rw [← e]; exact coreBig_act_fwd g T q i' hi'

/-- **For `b ≥ 4` the moves of `A_H` are those of `coreBig`.** -/
theorem ahFlips_eq_coreBig {T : Finset (W d)} (h4 : 4 ≤ (free T).card) (q : W d) :
    ahFlips T q = coreBig T q := by
  ext j
  rw [mem_ahFlips_big (by omega) q j]
  constructor
  · rintro ⟨g, hg⟩
    rw [coreBig_actSet, Finset.mem_image] at hg
    obtain ⟨i, hi, e⟩ := hg
    rwa [g.perm.injective e] at hi
  · intro hj; exact ⟨1, by simpa using hj⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
