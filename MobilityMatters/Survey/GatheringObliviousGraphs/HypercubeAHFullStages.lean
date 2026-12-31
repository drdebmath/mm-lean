module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHNoT7

@[expose] public section

/-!
# Algorithm `A_H`: the moves from a full bounding sub-cube `Q_b`, `b ≥ 3`, and the four stages of
the recovery (Task T8, then T5.a, T5.b, T5.c, T2)

Source: [Cicerone2025Gathering] §5.2 (Tasks T8, T5.i–iii, T2) and
`proof/cicerone2025-hypercube-findings.md` §2, Further findings item 2.  Subtask of #1190
(`HypercubeAHFullRecover.full_recovers`).

Setting: `S0` fills its bounding sub-cube `Q_b` (`|S0| = 2 ^ b`, `b = |free S0| ≥ 3`), `i ∉ free S0`
is an outside coordinate, `w` a node with `v = flip w i ∈ S0` (so `w` is the one node on the
`S`-side of the cut `(i, w i)`).  The stages (`c ∈ free S0`):

* A: `insert w S0` — failure (a), T5.a: only the robots on `v` move, across `i` (onto `w`);
* B: `insert w (S0.erase v)` — failure (b), T5.b: only the robots on `w` move, along any free `c`;
* C: `insert (flip w c) (insert w (S0.erase v))` — failure (c), T5.c: only the robots on `w`
  move, onto `flip w c`;
* D: `insert (flip w c) (S0.erase v)` — DMA holds, `L2 = {(i, w i)}`, T2: only the robots on
  `flip w c` move, across `i`.

In every stage `(i, w i)` is the only cut of `L0` and of `L1`: its `D`-side holds `2^b` or
`2^b - 1` nodes, every other cut at most `2^(b-1) + 2 < 2^b - 1`.

| Source | Lean name | Status |
| --- | --- | --- |
| full `Q_b` closed under free flips | `full_flip_mem`, `free_erase_full` | PROVED |
| T8 (`core`/`coreBig` on a full `Q_b`) | `ahFlips_full` | PROVED |
| dimension of the stages | `free_stage` | PROVED |
| T5.a, T5.b, T5.c, T2 | `coreBig_stageA` … `coreBig_stageD` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

variable {d : ℕ}

/-- If the decidable proposition `c` holds (`h : c`), the conditional `if c then a else b` takes its first branch and equals `a`. -/
theorem fst_if_pos {α : Type _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

/-- If the decidable proposition `c` fails (`h : ¬ c`), the conditional `if c then a else b` takes its second branch and equals `b`. -/
theorem fst_if_neg {α : Type _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-! ### Helpers on the bounding sub-cube -/

/-- Two members `u` and `v` of `T` agree on every coordinate `l` that is not free in `T` (`hl : l ∉ free T`): a coordinate outside `free T` is constant on `T`. -/
theorem fst_agree {T : Finset (W d)} {u v : W d} (hu : u ∈ T) (hv : v ∈ T) {l : Fin d}
    (hl : l ∉ free T) : u l = v l := by
  by_contra h
  apply hl
  simp only [free, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨u, hu, v, hv, h⟩

/-- If two members `u` and `v` of `T` differ at coordinate `l` (`h : u l ≠ v l`), then `l` is free in `T` (`l ∈ free T`): `free T` collects exactly the coordinates on which members of `T` take both values. -/
theorem fst_mem_free {T : Finset (W d)} {u v : W d} (hu : u ∈ T) (hv : v ∈ T) {l : Fin d}
    (h : u l ≠ v l) : l ∈ free T := by
  simp only [free, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨u, hu, v, hv, h⟩

/-- Boolean negation changes a bit: `!b ≠ b` for every `b : Bool`. -/
theorem fst_not_self (b : Bool) : (!b) ≠ b := by cases b <;> simp

/-- Flipping `x` at coordinate `j` changes that coordinate: `(flip x j) j ≠ x j`. -/
theorem fst_flip_self_ne (x : W d) (j : Fin d) : flip x j j ≠ x j := by
  rw [flip_apply_self]; exact fst_not_self _

/-- If `c ≠ i`, flipping `w` at `c` and then at `i` differs from flipping `w` at `i` alone: the two nodes differ at coordinate `c`, where the first flip has toggled the bit and the second has not. -/
theorem fst_flip_flip_ne {w : W d} {c i : Fin d} (h : c ≠ i) : flip (flip w c) i ≠ flip w i := by
  intro h'
  have := congrFun h' c
  rw [flip_apply_ne _ h, flip_apply_self, flip_apply_ne _ h] at this
  exact fst_not_self _ this

/-- If `q ∈ T` and `flip q k` lies in the bounding sub-cube of `T` (`inQb T (flip q k)`, i.e. it agrees with every member of `T` on every non-free coordinate), then `k ∈ free T`: flipping a non-free coordinate would change a coordinate on which `q` and every member of `T` agree. -/
theorem fst_mem_free_of_inQb {T : Finset (W d)} {q : W d} {k : Fin d} (hq : q ∈ T)
    (h : inQb T (flip q k)) : k ∈ free T := by
  by_contra hk
  have := h k hk q hq
  rw [flip_apply_self] at this
  cases hqk : q k <;> rw [hqk] at this <;> simp at this

/-- If `q ∈ T` and `k ∈ free T`, then `flip q k` lies in the bounding sub-cube of `T` (`inQb T (flip q k)`): on every non-free coordinate `l ≠ k` the flip leaves the bit unchanged, so `flip q k` agrees there with every member of `T`, as `q` does. -/
theorem fst_inQb_flip {T : Finset (W d)} {q : W d} {k : Fin d} (hq : q ∈ T) (hk : k ∈ free T) :
    inQb T (flip q k) := by
  intro l hl y hy
  have hlk : l ≠ k := fun e => hl (by rw [e]; exact hk)
  rw [flip_apply_ne q hlk]
  exact fst_agree hq hy hl

/-- For `3 ≤ k`, the power `2 ^ k` is at least `8 = 2 ^ 3`, by monotonicity of powers of `2`. -/
theorem fst_pow8 {k : ℕ} (h3 : 3 ≤ k) : 8 ≤ 2 ^ k :=
  calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h3

/-- A full bounding sub-cube is the whole sub-cube: `S = {x | inQb S x}` (cf.
`card_le_two_pow_free` of `HypercubeAHPhaseB`, copied). -/
theorem fst_mem_full_iff {S : Finset (W d)} (hfull : S.card = 2 ^ (free S).card) {x : W d} :
    x ∈ S ↔ inQb S x := by
  classical
  have hne : S.Nonempty := Finset.card_pos.1 (by rw [hfull]; positivity)
  have hsub : S ⊆ Finset.univ.filter (fun x => inQb S x) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro k hk v hv
    exact fst_agree hy hv hk
  have hcard : (Finset.univ.filter (fun x => inQb S x)).card ≤ 2 ^ (free S).card := by
    let f : W d → ({x // x ∈ free S} → Bool) := fun u i => u i.1
    obtain ⟨s, hs⟩ := hne
    have hinj : Set.InjOn f ↑(Finset.univ.filter (fun x => inQb S x)) := by
      intro u hu v hv huv
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      funext i
      by_cases hi : i ∈ free S
      · exact congrFun huv ⟨i, hi⟩
      · rw [hu.2 i hi s hs, hv.2 i hi s hs]
    have := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] using this
  have heq : S = Finset.univ.filter (fun x => inQb S x) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  constructor
  · intro hx
    have := hsub hx
    simpa using this
  · intro h
    have : x ∈ Finset.univ.filter (fun x => inQb S x) := by simpa using h
    exact (Finset.ext_iff.1 heq x).2 this

/-- A full bounding sub-cube is closed under the flips of its free coordinates. -/
theorem full_flip_mem {S : Finset (W d)} (hfull : S.card = 2 ^ (free S).card) {x : W d}
    (hx : x ∈ S) {j : Fin d} (hj : j ∈ free S) : flip x j ∈ S := by
  have hx' := (fst_mem_full_iff hfull).1 hx
  refine (fst_mem_full_iff hfull).2 ?_
  intro k hk v hv
  have hkj : k ≠ j := fun h => hk (by rw [h]; exact hj)
  rw [flip_apply_ne _ hkj]
  exact hx' k hk v hv

/-- If `S0` is full, `S0.card = 2 ^ (free S0).card`, and `v ∈ S0`, then erasing `v` leaves a set of cardinality one less: `(S0.erase v).card + 1 = 2 ^ (free S0).card`. -/
theorem fst_erase_card {S0 : Finset (W d)} (hfull : S0.card = 2 ^ (free S0).card) {v : W d}
    (hv : v ∈ S0) : (S0.erase v).card + 1 = 2 ^ (free S0).card := by
  rw [Finset.card_erase_add_one hv, hfull]

/-- If `3 ≤ (free S0).card` and `S0` is full, `S0.card = 2 ^ (free S0).card`, then erasing any member `v ∈ S0` leaves a nonempty set: the erased set still has cardinality at least `8 - 1`, hence positive. -/
theorem fst_erase_nonempty {S0 : Finset (W d)} (h3 : 3 ≤ (free S0).card)
    (hfull : S0.card = 2 ^ (free S0).card) {v : W d} (hv : v ∈ S0) : (S0.erase v).Nonempty := by
  have h1 := fst_erase_card hfull hv
  have h2 := fst_pow8 h3
  exact Finset.card_pos.1 (by omega)

/-- Removing one node from a full `Q_b`, `b ≥ 3`, keeps every free coordinate. -/
theorem free_erase_full {S : Finset (W d)} (h3 : 3 ≤ (free S).card)
    (hfull : S.card = 2 ^ (free S).card) (v : W d) : free (S.erase v) = free S := by
  apply Finset.Subset.antisymm
  · exact free_mono (Finset.erase_subset v S)
  · intro j hj
    obtain ⟨k, hk, hkj⟩ := Finset.exists_mem_ne (by omega : 1 < (free S).card) j
    obtain ⟨x, hx, hxv, hxjv⟩ : ∃ x ∈ S, x ≠ v ∧ flip x j ≠ v := by
      by_cases hv : v ∈ S
      · refine ⟨flip v k, full_flip_mem hfull hv hk, flip_ne v k, ?_⟩
        intro h
        have := congrFun h k
        rw [flip_apply_ne _ hkj] at this
        exact fst_flip_self_ne v k this
      · obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.1 (by rw [hfull]; positivity)
        refine ⟨s, hs, fun h => hv (by rw [← h]; exact hs), fun h => hv ?_⟩
        rw [← h]
        exact full_flip_mem hfull hs hj
    exact fst_mem_free (Finset.mem_erase.2 ⟨hxv, hx⟩)
      (Finset.mem_erase.2 ⟨hxjv, full_flip_mem hfull hx hj⟩) (fst_flip_self_ne x j).symm

/-- A full `Q_b` splits evenly across every free coordinate. -/
theorem fst_oS_eq_oD {S : Finset (W d)} (hfull : S.card = 2 ^ (free S).card) {j : Fin d}
    (hj : j ∈ free S) (s : Bool) : oS S (j, s) = oD S (j, s) := by
  show (S.filter (fun x => x j = s)).card = (S.filter (fun x => x j ≠ s)).card
  apply Finset.card_bij (fun x _ => flip x j)
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    refine ⟨full_flip_mem hfull hx.1 hj, ?_⟩
    rw [flip_apply_self, hx.2]
    exact fst_not_self _
  · intro x _ y _ h
    have := congrArg (fun z => flip z j) h
    simpa using this
  · intro y hy
    simp only [Finset.mem_filter] at hy
    refine ⟨flip y j, ?_, flip_flip y j⟩
    simp only [Finset.mem_filter]
    refine ⟨full_flip_mem hfull hy.1 hj, ?_⟩
    have h2 : y j ≠ s := hy.2
    rw [flip_apply_self]
    revert h2
    cases s <;> cases y j <;> simp

theorem fst_two_oD {S : Finset (W d)} (hfull : S.card = 2 ^ (free S).card) {j : Fin d}
    (hj : j ∈ free S) (s : Bool) : 2 * oD S (j, s) = 2 ^ (free S).card := by
  have h1 := oS_add_oD S (j, s)
  have h2 := fst_oS_eq_oD hfull hj s
  omega

theorem fst_oD_le {S0 T : Finset (W d)} {a b : W d} (hT : T ⊆ insert a (insert b S0))
    (pr : Fin d × Bool) : oD T pr ≤ oD S0 pr + 2 := by
  have hsub : T.filter (fun v => v pr.1 ≠ pr.2) ⊆
      (S0.filter (fun v => v pr.1 ≠ pr.2)) ∪ {a, b} := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have := hT hx.1
    simp only [Finset.mem_insert] at this
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (S0.filter (fun v => v pr.1 ≠ pr.2)) {a, b}
  have h3 : ({a, b} : Finset (W d)).card ≤ 2 := Finset.card_le_two
  show (T.filter (fun v => v pr.1 ≠ pr.2)).card ≤ (S0.filter (fun v => v pr.1 ≠ pr.2)).card + 2
  omega

theorem fst_S0_ne {S0 : Finset (W d)} {i : Fin d} (hi : i ∉ free S0) {w : W d}
    (hv : flip w i ∈ S0) {x : W d} (hx : x ∈ S0) : x i ≠ w i := by
  have := fst_agree hx hv hi
  rw [this]
  exact fst_flip_self_ne w i

theorem fst_off {S0 T : Finset (W d)} {i : Fin d} (_hi : i ∉ free S0) {w : W d}
    (hv : flip w i ∈ S0) {c : Fin d} (hc : c ∈ free S0)
    (hT2 : T ⊆ insert w (insert (flip w c) S0)) {y : W d} (hy : y ∈ T) {k : Fin d}
    (hki : k ≠ i) (hk : k ∉ free S0) : y k = w k := by
  have h1 := hT2 hy
  simp only [Finset.mem_insert] at h1
  rcases h1 with h | h | h
  · rw [h]
  · rw [h]; exact flip_apply_ne w (fun e => hk (by rw [e]; exact hc))
  · rw [fst_agree h hv hk, flip_apply_ne w hki]

theorem fst_insert_sub {S0 T : Finset (W d)} (h3 : 3 ≤ (free S0).card)
    (hfull : S0.card = 2 ^ (free S0).card) {i : Fin d} (hi : i ∉ free S0) {w : W d}
    (hv : flip w i ∈ S0) (hT : S0.erase (flip w i) ⊆ T) {y : W d} (hy : y ∈ T)
    (hyi : y i = w i) : insert i (free S0) ⊆ free T := by
  have h1 : free S0 ⊆ free T := by
    have := free_mono hT
    rwa [free_erase_full h3 hfull] at this
  have hiT : i ∈ free T := by
    obtain ⟨z, hz⟩ := fst_erase_nonempty h3 hfull hv
    exact fst_mem_free (hT hz) hy
      (by rw [hyi]; exact fst_S0_ne hi hv (Finset.mem_of_mem_erase hz))
  exact Finset.insert_subset hiT h1

/-- **Task T8** on a full `Q_b`, `b ≥ 3` (`core` reads a full `Q_3` as T8; for `b ≥ 4`
`coreBig_of_not_L1`): a robot of `S` may flip exactly the coordinates outside `Q_b`. -/
theorem ahFlips_full {S : Finset (W d)} (h3 : 3 ≤ (free S).card)
    (hfull : S.card = 2 ^ (free S).card) {p : W d} (hp : p ∈ S) (j : Fin d) :
    j ∈ ahFlips S p ↔ j ∉ free S := by
  have hflip : flip p j ∉ S ↔ j ∉ free S := by
    constructor
    · intro h hj; exact h (full_flip_mem hfull hp hj)
    · intro hj h; exact hj (fst_mem_free hp h (fst_flip_self_ne p j).symm)
  by_cases h4 : (free S).card ≤ 3
  · have h8 : S.card = 8 := by
      have h33 : (free S).card = 3 := by omega
      rw [h33] at hfull
      simpa using hfull
    rw [mem_ahFlips_full3 h4 h8 p j]
    exact hflip
  · have key : ∀ g : Auto d, g.perm j ∈ coreBig (actSet g S) (act g p) ↔ flip p j ∉ S := by
      intro g
      have hfull' : (actSet g S).card = 2 ^ (free (actSet g S)).card := by
        rw [card_actSet, card_free_actSet]; exact hfull
      have hne : (actSet g S).Nonempty := Finset.card_pos.1 (by rw [hfull']; positivity)
      have hL1 : ¬ (L1 (actSet g S)).Nonempty := by
        rintro ⟨⟨j', s⟩, hpr⟩
        obtain ⟨h0, hlt⟩ := Finset.mem_filter.1 hpr
        obtain ⟨hpairs, -⟩ := Finset.mem_filter.1 h0
        have hj' : j' ∈ free (actSet g S) := mem_pairs.1 hpairs
        have := fst_oS_eq_oD hfull' hj' s
        omega
      have hnlt : ¬ (actSet g S).card < 2 ^ (free (actSet g S)).card := by omega
      rw [coreBig_of_not_L1 hne hL1, fst_if_neg hnlt]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← act_flip, act_mem_actSet]
    rw [mem_ahFlips_big h4 p j]
    constructor
    · rintro ⟨g, hg⟩
      exact hflip.1 ((key g).1 hg)
    · intro hj
      exact ⟨1, (key 1).2 (hflip.2 hj)⟩

/-- Every stage has dimension `b + 1 ≥ 4`. -/
theorem free_stage {S0 : Finset (W d)} (h3 : 3 ≤ (free S0).card)
    (hfull : S0.card = 2 ^ (free S0).card) {i : Fin d} (hi : i ∉ free S0) {w : W d}
    (hv : flip w i ∈ S0) {T : Finset (W d)} (hT : S0.erase (flip w i) ⊆ T) {y : W d}
    (hy : y ∈ T) (hyi : y i = w i) : 4 ≤ (free T).card := by
  have := Finset.card_le_card (fst_insert_sub h3 hfull hi hv hT hy hyi)
  rw [Finset.card_insert_eq_ite, fst_if_neg hi] at this
  omega

/-! ### The cuts of a stage -/

theorem fst_half {S0 T : Finset (W d)} {i : Fin d} (hi : i ∉ free S0)
    (hfree : free T = insert i (free S0)) : half T = 2 ^ (free S0).card := by
  unfold half
  rw [hfree, Finset.card_insert_eq_ite, fst_if_neg hi, pow_succ]
  exact Nat.mul_div_cancel _ (by norm_num)

theorem fst_insert_eq {R : Finset (W d)} {w y : W d} {i : Fin d} {s : Bool}
    (hR : ∀ x ∈ R, x i ≠ s) (hy : y ∈ insert w R) (hyi : y i = s) : y = w := by
  rcases Finset.mem_insert.1 hy with h | h
  · exact h
  · exact (hR y h hyi).elim

theorem fst_cut_insert {R : Finset (W d)} {w : W d} {i : Fin d} {s : Bool} (hws : w i = s)
    (hR : ∀ x ∈ R, x i ≠ s) :
    oS (insert w R) (i, s) = 1 ∧ oD (insert w R) (i, s) = R.card := by
  have h1 : (insert w R).filter (fun x => x i = s) = {w} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact h
      · exact (hR x h hx).elim
    · intro h
      exact ⟨Or.inl h, by rw [h]; exact hws⟩
  have h2 : (insert w R).filter (fun x => x i ≠ s) = R := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact (hx (by rw [h]; exact hws)).elim
      · exact h
    · intro h
      exact ⟨Or.inr h, hR x h⟩
  refine ⟨?_, ?_⟩
  · show ((insert w R).filter (fun x => x i = s)).card = 1
    rw [h1]; exact Finset.card_singleton w
  · show ((insert w R).filter (fun x => x i ≠ s)).card = R.card
    rw [h2]

theorem fst_cut_insert2 {R : Finset (W d)} {w u : W d} {i : Fin d} {s : Bool} (hws : w i = s)
    (hus : u i = s) (hR : ∀ x ∈ R, x i ≠ s) (huw : u ≠ w) :
    oS (insert u (insert w R)) (i, s) = 2 ∧ oD (insert u (insert w R)) (i, s) = R.card := by
  have h1 : (insert u (insert w R)).filter (fun x => x i = s) = {u, w} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h | h, hx⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact (hR x h hx).elim
    · rintro (h | h)
      · exact ⟨Or.inl h, by rw [h]; exact hus⟩
      · exact ⟨Or.inr (Or.inl h), by rw [h]; exact hws⟩
  have h2 : (insert u (insert w R)).filter (fun x => x i ≠ s) = R := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨h | h | h, hx⟩
      · exact (hx (by rw [h]; exact hus)).elim
      · exact (hx (by rw [h]; exact hws)).elim
      · exact h
    · intro h
      exact ⟨Or.inr (Or.inr h), hR x h⟩
  refine ⟨?_, ?_⟩
  · show ((insert u (insert w R)).filter (fun x => x i = s)).card = 2
    rw [h1]; exact Finset.card_pair huw
  · show ((insert u (insert w R)).filter (fun x => x i ≠ s)).card = R.card
    rw [h2]

/-- In every stage `(i, w i)` is the only cut of `L0` and of `L1`, and `free T = insert i (free S0)`. -/
theorem fst_main {S0 : Finset (W d)} (h3 : 3 ≤ (free S0).card)
    (hfull : S0.card = 2 ^ (free S0).card) {i : Fin d} (hi : i ∉ free S0) {w : W d}
    (hv : flip w i ∈ S0) {c : Fin d} (hc : c ∈ free S0) {T : Finset (W d)}
    (hT1 : S0.erase (flip w i) ⊆ T) (hT2 : T ⊆ insert w (insert (flip w c) S0)) {y : W d}
    (hy : y ∈ T) (hyi : y i = w i) :
    free T = insert i (free S0) ∧ L0 T = {(i, w i)} ∧ L1 T = {(i, w i)} := by
  have hN := fst_pow8 h3
  have hsub := fst_insert_sub h3 hfull hi hv hT1 hy hyi
  have hfree : free T = insert i (free S0) := by
    apply Finset.Subset.antisymm
    · intro l hl
      by_contra hn
      rw [Finset.mem_insert, not_or] at hn
      simp only [free, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      obtain ⟨u, hu, v, hv', huv⟩ := hl
      exact huv ((fst_off hi hv hc hT2 hu hn.1 hn.2).trans
        (fst_off hi hv hc hT2 hv' hn.1 hn.2).symm)
    · exact hsub
  have hiT : i ∈ free T := by rw [hfree]; exact Finset.mem_insert_self _ _
  have hoS : oS T (i, w i) ≤ 2 := by
    show (T.filter (fun x => x i = w i)).card ≤ 2
    have h2set : ({w, flip w c} : Finset (W d)).card ≤ 2 := Finset.card_le_two
    have hsub2 : T.filter (fun x => x i = w i) ⊆ {w, flip w c} := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have h1 := hT2 hx.1
      simp only [Finset.mem_insert] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases h1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd hx.2 (fst_S0_ne hi hv h)
    have := Finset.card_le_card hsub2
    omega
  have hoD : 2 ^ (free S0).card ≤ oD T (i, w i) + 1 := by
    have hE := fst_erase_card hfull hv
    have : (S0.erase (flip w i)).card ≤ oD T (i, w i) := by
      show _ ≤ (T.filter (fun x => x i ≠ w i)).card
      apply Finset.card_le_card
      intro x hx
      rw [Finset.mem_filter]
      exact ⟨hT1 hx, fst_S0_ne hi hv (Finset.mem_of_mem_erase hx)⟩
    omega
  have hcut : ∀ j ∈ free S0, ∀ s, 2 * oD T (j, s) ≤ 2 ^ (free S0).card + 4 := by
    intro j hj s
    have h1 := fst_oD_le hT2 (j, s)
    have h2 := fst_two_oD hfull hj s
    omega
  have hmx : mx T = oD T (i, w i) := by
    apply le_antisymm
    · unfold mx
      apply Finset.sup_le
      intro pr hpr
      obtain ⟨j, s⟩ := pr
      have hj : j ∈ free T := mem_pairs.1 hpr
      rw [hfree] at hj
      rcases Finset.mem_insert.1 hj with hji | hjF
      · by_cases hs : s = w i
        · exact le_of_eq (by rw [hji, hs])
        · have hs' : s = !(w i) := by revert hs; cases s <;> cases w i <;> simp
          rw [hji, hs', ← oS_eq_oD_not]
          omega
      · have := hcut j hjF s
        omega
    · exact oD_le_mx (mem_pairs.2 hiT)
  have hL0 : L0 T = {(i, w i)} := by
    ext pr
    simp only [L0, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hpr, hD⟩
      obtain ⟨j, s⟩ := pr
      have hj : j ∈ free T := mem_pairs.1 hpr
      rw [hfree] at hj
      rw [hmx] at hD
      rcases Finset.mem_insert.1 hj with hji | hjF
      · by_cases hs : s = w i
        · rw [hji, hs]
        · exfalso
          have hs' : s = !(w i) := by revert hs; cases s <;> cases w i <;> simp
          rw [hji, hs', ← oS_eq_oD_not] at hD
          omega
      · exfalso
        have := hcut j hjF s
        omega
    · intro h
      rw [h]
      exact ⟨mem_pairs.2 hiT, hmx.symm⟩
  have hlt : oS T (i, w i) < oD T (i, w i) := by omega
  have hL1 : L1 T = {(i, w i)} := by
    simp only [L1, hL0, Finset.filter_singleton, hlt, ↓reduceIte]
  exact ⟨hfree, hL0, hL1⟩

theorem fst_L2_of_fail {T : Finset (W d)} {pr : Fin d × Bool} (h : L1 T = {pr})
    (hf : failA T pr ∨ failB T pr ∨ failC T pr) : L2 T = ∅ := by
  unfold L2
  rw [h]
  simp only [Finset.filter_singleton]
  rw [fst_if_neg (not_not.2 hf)]

theorem fst_L2_single {T : Finset (W d)} {pr : Fin d × Bool} (h : L1 T = {pr})
    (hf : ¬ (failA T pr ∨ failB T pr ∨ failC T pr)) : L2 T = {pr} := by
  unfold L2
  rw [h]
  simp only [Finset.filter_singleton]
  rw [fst_if_pos hf]

/-- The only empty node of the `D`-side of the cut `(i, w i)` is `v = flip w i`. -/
theorem fst_dEmpty {S0 T : Finset (W d)} (h3 : 3 ≤ (free S0).card)
    (hfull : S0.card = 2 ^ (free S0).card) {i : Fin d} (hi : i ∉ free S0) {w : W d}
    (hv : flip w i ∈ S0) {c : Fin d} (hc : c ∈ free S0)
    (hT1 : S0.erase (flip w i) ⊆ T) (hT2 : T ⊆ insert w (insert (flip w c) S0))
    (hvT : flip w i ∉ T) (hfree : free T = insert i (free S0)) :
    dEmpty T (i, w i) = {flip w i} := by
  ext x
  simp only [dEmpty, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hxi, hxT⟩
    have hxi' : x i ≠ w i := hxi
    have hxS : x ∈ S0 := by
      rw [fst_mem_full_iff hfull]
      intro k hk y hy
      by_cases hki : k = i
      · rw [hki]
        have h1 := fst_S0_ne hi hv hy
        revert hxi' h1
        cases x i <;> cases y i <;> cases w i <;> simp
      · have hkT : k ∉ free T := by
          rw [hfree]
          intro h
          rcases Finset.mem_insert.1 h with h | h
          · exact hki h
          · exact hk h
        obtain ⟨z, hz⟩ := fst_erase_nonempty h3 hfull hv
        rw [hq k hkT z (hT1 hz)]
        exact fst_agree (Finset.mem_of_mem_erase hz) hy hk
    by_contra hne
    exact hxT (hT1 (Finset.mem_erase.2 ⟨hne, hxS⟩))
  · intro hx
    rw [hx]
    refine ⟨?_, fst_flip_self_ne w i, hvT⟩
    intro k hk y hy
    have hk' : k ∉ insert i (free S0) := by rw [← hfree]; exact hk
    rw [Finset.mem_insert, not_or] at hk'
    rw [flip_apply_ne w hk'.1, fst_off hi hv hc hT2 hy hk'.1 hk'.2]

/-! ### The four stages -/

/-- **Stage A** (failure (a), Task T5.a). -/
theorem coreBig_stageA {S0 : Finset (W d)} (h3 : 3 ≤ (free S0).card)
    (hfull : S0.card = 2 ^ (free S0).card) {i : Fin d} (hi : i ∉ free S0) {w : W d}
    (hv : flip w i ∈ S0) {q : W d} (hq : q ∈ insert w S0) :
    coreBig (insert w S0) q = if q = flip w i then {i} else ∅ := by
  have _hq := hq
  obtain ⟨c, hc⟩ : (free S0).Nonempty := Finset.card_pos.1 (by omega)
  have hRi : ∀ x ∈ S0, x i ≠ w i := fun x hx => fst_S0_ne hi hv hx
  have hT1 : S0.erase (flip w i) ⊆ insert w S0 := fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hx)
  have hT2 : insert w S0 ⊆ insert w (insert (flip w c) S0) := by
    intro x hx
    rcases Finset.mem_insert.1 hx with h | h
    · exact Finset.mem_insert.2 (Or.inl h)
    · exact Finset.mem_insert.2 (Or.inr (Finset.mem_insert.2 (Or.inr h)))
  obtain ⟨hfree, hL0, hL1⟩ :=
    fst_main h3 hfull hi hv hc hT1 hT2 (Finset.mem_insert_self w S0) rfl
  obtain ⟨hoS, hoD⟩ := fst_cut_insert (R := S0) (w := w) (s := w i) rfl hRi
  have hhalf := fst_half hi hfree
  have hfA : failA (insert w S0) (i, w i) := by
    unfold failA
    exact ⟨hoS, by rw [hoD, hhalf]; exact hfull⟩
  have hL1ne : (L1 (insert w S0)).Nonempty := by
    rw [hL1]; exact Finset.singleton_nonempty _
  have hL2 : L2 (insert w S0) = ∅ := fst_L2_of_fail hL1 (Or.inl hfA)
  have hFA : (L1 (insert w S0)).filter (failA (insert w S0)) = {(i, w i)} := by
    rw [hL1]; simp only [Finset.filter_singleton]; rw [fst_if_pos hfA]
  have hn2 : ¬ (L2 (insert w S0)).Nonempty := by
    rw [hL2]; exact Finset.not_nonempty_empty
  have hp3 : ((L1 (insert w S0)).filter (failA (insert w S0))).Nonempty := by
    rw [hFA]; exact Finset.singleton_nonempty _
  unfold coreBig
  rw [fst_if_pos hL1ne, fst_if_neg hn2, fst_if_pos hp3, hFA]
  by_cases hqv : q = flip w i
  · rw [fst_if_pos hqv]
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, hs, -⟩
      rw [Finset.mem_singleton]
      exact (Prod.mk.inj (Finset.mem_singleton.1 hs)).1
    · intro hk
      have hk' : k = i := Finset.mem_singleton.1 hk
      refine ⟨w i, ?_, w, Finset.mem_insert_self _ _, ?_, ?_⟩
      · rw [hk']; exact Finset.mem_singleton_self _
      · rw [hk']
      · rw [hqv, hk']
  · rw [fst_if_neg hqv]
    apply Finset.filter_eq_empty_iff.2
    rintro k _ ⟨s, hs, v', hv', hvs, hq'⟩
    obtain ⟨hk, hs'⟩ := Prod.mk.inj (Finset.mem_singleton.1 hs)
    rw [hk, hs'] at hvs
    rw [hk] at hq'
    rcases Finset.mem_insert.1 hv' with h | h
    · exact hqv (by rw [hq', h])
    · exact hRi v' h hvs

/-- **Stage B** (failure (b), Task T5.b). -/
theorem coreBig_stageB {S0 : Finset (W d)} (h3 : 3 ≤ (free S0).card)
    (hfull : S0.card = 2 ^ (free S0).card) {i : Fin d} (hi : i ∉ free S0) {w : W d}
    (hv : flip w i ∈ S0) {q : W d} (hq : q ∈ insert w (S0.erase (flip w i))) :
    coreBig (insert w (S0.erase (flip w i))) q = if q = w then free S0 else ∅ := by
  obtain ⟨c, hc⟩ : (free S0).Nonempty := Finset.card_pos.1 (by omega)
  have hRi : ∀ x ∈ S0.erase (flip w i), x i ≠ w i := fun x hx =>
    fst_S0_ne hi hv (Finset.mem_of_mem_erase hx)
  have hT1 : S0.erase (flip w i) ⊆ insert w (S0.erase (flip w i)) := Finset.subset_insert _ _
  have hT2 : insert w (S0.erase (flip w i)) ⊆ insert w (insert (flip w c) S0) := by
    intro x hx
    rcases Finset.mem_insert.1 hx with h | h
    · exact Finset.mem_insert.2 (Or.inl h)
    · exact Finset.mem_insert.2
        (Or.inr (Finset.mem_insert.2 (Or.inr (Finset.mem_of_mem_erase h))))
  obtain ⟨hfree, hL0, hL1⟩ :=
    fst_main h3 hfull hi hv hc hT1 hT2 (Finset.mem_insert_self _ _) rfl
  obtain ⟨hoS, hoD⟩ := fst_cut_insert (R := S0.erase (flip w i)) (w := w) (s := w i) rfl hRi
  have hvT : flip w i ∉ insert w (S0.erase (flip w i)) := by
    intro h
    rcases Finset.mem_insert.1 h with h | h
    · exact flip_ne w i h
    · exact (Finset.mem_erase.1 h).1 rfl
  have hDE := fst_dEmpty h3 hfull hi hv hc hT1 hT2 hvT hfree
  have hE := fst_erase_card hfull hv
  have hhalf := fst_half hi hfree
  have hfB : failB (insert w (S0.erase (flip w i))) (i, w i) := by
    unfold failB
    refine ⟨hoS, ?_, ?_⟩
    · rw [hDE]; exact Finset.card_singleton _
    · intro x hx hxi
      have hxw : x = w := fst_insert_eq hRi hx hxi
      simp only [hDE, Finset.mem_singleton, hxw]
  have hnfA : ¬ failA (insert w (S0.erase (flip w i))) (i, w i) := by
    intro h
    unfold failA at h
    obtain ⟨-, h2⟩ := h
    rw [hoD, hhalf] at h2
    omega
  have hL1ne : (L1 (insert w (S0.erase (flip w i)))).Nonempty := by
    rw [hL1]; exact Finset.singleton_nonempty _
  have hL2 : L2 (insert w (S0.erase (flip w i))) = ∅ :=
    fst_L2_of_fail hL1 (Or.inr (Or.inl hfB))
  have hFA : (L1 (insert w (S0.erase (flip w i)))).filter
      (failA (insert w (S0.erase (flip w i)))) = ∅ := by
    rw [hL1]; simp only [Finset.filter_singleton]; rw [fst_if_neg hnfA]
  have hFB : (L1 (insert w (S0.erase (flip w i)))).filter
      (failB (insert w (S0.erase (flip w i)))) = {(i, w i)} := by
    rw [hL1]; simp only [Finset.filter_singleton]; rw [fst_if_pos hfB]
  have hn2 : ¬ (L2 (insert w (S0.erase (flip w i)))).Nonempty := by
    rw [hL2]; exact Finset.not_nonempty_empty
  have hn3 : ¬ ((L1 (insert w (S0.erase (flip w i)))).filter
      (failA (insert w (S0.erase (flip w i))))).Nonempty := by
    rw [hFA]; exact Finset.not_nonempty_empty
  have hp4 : ((L1 (insert w (S0.erase (flip w i)))).filter
      (failB (insert w (S0.erase (flip w i))))).Nonempty := by
    rw [hFB]; exact Finset.singleton_nonempty _
  have hkF : ∀ k, k ∈ free S0 → k ≠ i := fun k hk e => hi (by rw [← e]; exact hk)
  unfold coreBig
  rw [fst_if_pos hL1ne, fst_if_neg hn2, fst_if_neg hn3, fst_if_pos hp4, hFB]
  by_cases hqw : q = w
  · rw [fst_if_pos hqw]
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i', s, hs, hqs, hin, hfl⟩
      obtain ⟨hi', hs'⟩ := Prod.mk.inj (Finset.mem_singleton.1 hs)
      have hkT : k ∈ free (insert w (S0.erase (flip w i))) := fst_mem_free_of_inQb hq hin
      rw [hfree] at hkT
      rcases Finset.mem_insert.1 hkT with hki | hkF'
      · exfalso
        rw [hi', hs', hki, flip_apply_self, hqw] at hfl
        exact fst_not_self _ hfl
      · exact hkF'
    · intro hk
      have hkT : k ∈ free (insert w (S0.erase (flip w i))) := by
        rw [hfree]; exact Finset.mem_insert_of_mem hk
      refine ⟨i, w i, Finset.mem_singleton_self _, by rw [hqw], fst_inQb_flip hq hkT, ?_⟩
      rw [flip_apply_ne q (Ne.symm (hkF k hk)), hqw]
  · rw [fst_if_neg hqw]
    apply Finset.filter_eq_empty_iff.2
    rintro k _ ⟨i', s, hs, hqs, -⟩
    obtain ⟨hi', hs'⟩ := Prod.mk.inj (Finset.mem_singleton.1 hs)
    rw [hi', hs'] at hqs
    exact hqw (fst_insert_eq hRi hq hqs)

/-- **Stage C** (failure (c), Task T5.c). -/
theorem coreBig_stageC {S0 : Finset (W d)} (h3 : 3 ≤ (free S0).card)
    (hfull : S0.card = 2 ^ (free S0).card) {i : Fin d} (hi : i ∉ free S0) {w : W d}
    (hv : flip w i ∈ S0) {c : Fin d} (hc : c ∈ free S0) {q : W d}
    (hq : q ∈ insert (flip w c) (insert w (S0.erase (flip w i)))) :
    coreBig (insert (flip w c) (insert w (S0.erase (flip w i)))) q =
      if q = w then {c} else ∅ := by
  have _hq := hq
  have hic : i ≠ c := fun e => hi (by rw [e]; exact hc)
  have hui : flip w c i = w i := flip_apply_ne w hic
  have huw : flip w c ≠ w := flip_ne w c
  have hRi : ∀ x ∈ S0.erase (flip w i), x i ≠ w i := fun x hx =>
    fst_S0_ne hi hv (Finset.mem_of_mem_erase hx)
  have hT1 : S0.erase (flip w i) ⊆ insert (flip w c) (insert w (S0.erase (flip w i))) :=
    fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have hT2 : insert (flip w c) (insert w (S0.erase (flip w i))) ⊆
      insert w (insert (flip w c) S0) := by
    intro x hx
    rcases Finset.mem_insert.1 hx with h | h
    · exact Finset.mem_insert.2 (Or.inr (Finset.mem_insert.2 (Or.inl h)))
    · rcases Finset.mem_insert.1 h with h | h
      · exact Finset.mem_insert.2 (Or.inl h)
      · exact Finset.mem_insert.2
          (Or.inr (Finset.mem_insert.2 (Or.inr (Finset.mem_of_mem_erase h))))
  obtain ⟨hfree, hL0, hL1⟩ :=
    fst_main h3 hfull hi hv hc hT1 hT2 (Finset.mem_insert_self _ _) hui
  obtain ⟨hoS, hoD⟩ := fst_cut_insert2 (R := S0.erase (flip w i)) (w := w) (u := flip w c)
    (s := w i) rfl hui hRi huw
  have hvT : flip w i ∉ insert (flip w c) (insert w (S0.erase (flip w i))) := by
    intro h
    rcases Finset.mem_insert.1 h with h | h
    · exact hic (flip_injective w h)
    · rcases Finset.mem_insert.1 h with h | h
      · exact flip_ne w i h
      · exact (Finset.mem_erase.1 h).1 rfl
  have hDE := fst_dEmpty h3 hfull hi hv hc hT1 hT2 hvT hfree
  have hpair : ∀ y ∈ insert (flip w c) (insert w (S0.erase (flip w i))), y i = w i →
      y = flip w c ∨ y = w := by
    intro y hy hyi
    rcases Finset.mem_insert.1 hy with h | h
    · exact Or.inl h
    · exact Or.inr (fst_insert_eq hRi h hyi)
  have hfC : failC (insert (flip w c) (insert w (S0.erase (flip w i)))) (i, w i) := by
    unfold failC
    refine ⟨hoS, ?_, ?_, ?_⟩
    · intro u1 hu1 v2 hv2 h1 h2 hne
      have h1' : u1 i = w i := h1
      have h2' : v2 i = w i := h2
      rcases hpair u1 hu1 h1' with e1 | e1 <;> rcases hpair v2 hv2 h2' with e2 | e2
      · exact absurd (e1.trans e2.symm) hne
      · exact ⟨c, by rw [e1, e2, flip_flip]⟩
      · exact ⟨c, by rw [e1, e2]⟩
      · exact absurd (e1.trans e2.symm) hne
    · rw [hDE]; exact Finset.card_singleton _
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl,
        by rw [hDE]; exact Finset.mem_singleton_self _⟩
  have hnfA : ¬ failA (insert (flip w c) (insert w (S0.erase (flip w i)))) (i, w i) := by
    intro h
    unfold failA at h
    obtain ⟨h1, -⟩ := h
    omega
  have hnfB : ¬ failB (insert (flip w c) (insert w (S0.erase (flip w i)))) (i, w i) := by
    intro h
    unfold failB at h
    obtain ⟨h1, -⟩ := h
    omega
  have hL1ne : (L1 (insert (flip w c) (insert w (S0.erase (flip w i))))).Nonempty := by
    rw [hL1]; exact Finset.singleton_nonempty _
  have hL2 : L2 (insert (flip w c) (insert w (S0.erase (flip w i)))) = ∅ :=
    fst_L2_of_fail hL1 (Or.inr (Or.inr hfC))
  have hFA : (L1 (insert (flip w c) (insert w (S0.erase (flip w i))))).filter
      (failA (insert (flip w c) (insert w (S0.erase (flip w i))))) = ∅ := by
    rw [hL1]; simp only [Finset.filter_singleton]; rw [fst_if_neg hnfA]
  have hFB : (L1 (insert (flip w c) (insert w (S0.erase (flip w i))))).filter
      (failB (insert (flip w c) (insert w (S0.erase (flip w i))))) = ∅ := by
    rw [hL1]; simp only [Finset.filter_singleton]; rw [fst_if_neg hnfB]
  have hFC : (L1 (insert (flip w c) (insert w (S0.erase (flip w i))))).filter
      (failC (insert (flip w c) (insert w (S0.erase (flip w i))))) = {(i, w i)} := by
    rw [hL1]; simp only [Finset.filter_singleton]; rw [fst_if_pos hfC]
  have hn2 : ¬ (L2 (insert (flip w c) (insert w (S0.erase (flip w i))))).Nonempty := by
    rw [hL2]; exact Finset.not_nonempty_empty
  have hn3 : ¬ ((L1 (insert (flip w c) (insert w (S0.erase (flip w i))))).filter
      (failA (insert (flip w c) (insert w (S0.erase (flip w i)))))).Nonempty := by
    rw [hFA]; exact Finset.not_nonempty_empty
  have hn4 : ¬ ((L1 (insert (flip w c) (insert w (S0.erase (flip w i))))).filter
      (failB (insert (flip w c) (insert w (S0.erase (flip w i)))))).Nonempty := by
    rw [hFB]; exact Finset.not_nonempty_empty
  unfold coreBig
  rw [fst_if_pos hL1ne, fst_if_neg hn2, fst_if_neg hn3, fst_if_neg hn4, hFC]
  by_cases hqw : q = w
  · rw [fst_if_pos hqw]
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i', s, hs, w', hw', hqw', v₂, hv₂, hv₂i, hv₂q, hk⟩
      obtain ⟨hi', hs'⟩ := Prod.mk.inj (Finset.mem_singleton.1 hs)
      rw [hi', hs'] at hv₂i
      rcases hpair v₂ hv₂ hv₂i with e | e
      · rw [Finset.mem_singleton]
        rw [e, hqw] at hk
        exact flip_injective w hk
      · exact (hv₂q (by rw [e, hqw])).elim
    · intro hk
      have hk' : k = c := Finset.mem_singleton.1 hk
      refine ⟨i, w i, Finset.mem_singleton_self _, flip w i, ?_, ?_, flip w c,
        Finset.mem_insert_self _ _, hui, ?_, ?_⟩
      · rw [hDE]; exact Finset.mem_singleton_self _
      · rw [flip_flip, hqw]
      · rw [hqw]; exact huw
      · rw [hk', hqw]
  · rw [fst_if_neg hqw]
    apply Finset.filter_eq_empty_iff.2
    rintro k _ ⟨i', s, hs, w', hw', hqw', -⟩
    obtain ⟨hi', hs'⟩ := Prod.mk.inj (Finset.mem_singleton.1 hs)
    rw [hi', hs', hDE, Finset.mem_singleton] at hw'
    apply hqw
    rw [hqw', hi', hw', flip_flip]

/-- **Stage D** (DMA holds, `L2` a single cut, Task T2). -/
theorem coreBig_stageD {S0 : Finset (W d)} (h3 : 3 ≤ (free S0).card)
    (hfull : S0.card = 2 ^ (free S0).card) {i : Fin d} (hi : i ∉ free S0) {w : W d}
    (hv : flip w i ∈ S0) {c : Fin d} (hc : c ∈ free S0) {q : W d}
    (hq : q ∈ insert (flip w c) (S0.erase (flip w i))) :
    coreBig (insert (flip w c) (S0.erase (flip w i))) q =
      if q = flip w c then {i} else ∅ := by
  have hic : i ≠ c := fun e => hi (by rw [e]; exact hc)
  have hui : flip w c i = w i := flip_apply_ne w hic
  have hRi : ∀ x ∈ S0.erase (flip w i), x i ≠ w i := fun x hx =>
    fst_S0_ne hi hv (Finset.mem_of_mem_erase hx)
  have hT1 : S0.erase (flip w i) ⊆ insert (flip w c) (S0.erase (flip w i)) :=
    Finset.subset_insert _ _
  have hT2 : insert (flip w c) (S0.erase (flip w i)) ⊆ insert w (insert (flip w c) S0) := by
    intro x hx
    rcases Finset.mem_insert.1 hx with h | h
    · exact Finset.mem_insert.2 (Or.inr (Finset.mem_insert.2 (Or.inl h)))
    · exact Finset.mem_insert.2
        (Or.inr (Finset.mem_insert.2 (Or.inr (Finset.mem_of_mem_erase h))))
  obtain ⟨hfree, hL0, hL1⟩ :=
    fst_main h3 hfull hi hv hc hT1 hT2 (Finset.mem_insert_self _ _) hui
  obtain ⟨hoS, hoD⟩ := fst_cut_insert (R := S0.erase (flip w i)) (w := flip w c) (s := w i)
    hui hRi
  have hvT : flip w i ∉ insert (flip w c) (S0.erase (flip w i)) := by
    intro h
    rcases Finset.mem_insert.1 h with h | h
    · exact hic (flip_injective w h)
    · exact (Finset.mem_erase.1 h).1 rfl
  have hDE := fst_dEmpty h3 hfull hi hv hc hT1 hT2 hvT hfree
  have hE := fst_erase_card hfull hv
  have hhalf := fst_half hi hfree
  have hnfA : ¬ failA (insert (flip w c) (S0.erase (flip w i))) (i, w i) := by
    intro h
    unfold failA at h
    obtain ⟨-, h2⟩ := h
    rw [hoD, hhalf] at h2
    omega
  have hnfB : ¬ failB (insert (flip w c) (S0.erase (flip w i))) (i, w i) := by
    intro h
    unfold failB at h
    obtain ⟨-, -, h3'⟩ := h
    have h4 := h3' (flip w c) (Finset.mem_insert_self _ _) hui
    rw [hDE, Finset.mem_singleton] at h4
    exact fst_flip_flip_ne (Ne.symm hic) h4
  have hnfC : ¬ failC (insert (flip w c) (S0.erase (flip w i))) (i, w i) := by
    intro h
    unfold failC at h
    obtain ⟨h1, -⟩ := h
    omega
  have hL1ne : (L1 (insert (flip w c) (S0.erase (flip w i)))).Nonempty := by
    rw [hL1]; exact Finset.singleton_nonempty _
  have hL2 : L2 (insert (flip w c) (S0.erase (flip w i))) = {(i, w i)} :=
    fst_L2_single hL1 (fun h => h.elim hnfA (fun h' => h'.elim hnfB hnfC))
  have hn2 : (L2 (insert (flip w c) (S0.erase (flip w i)))).Nonempty := by
    rw [hL2]; exact Finset.singleton_nonempty _
  have hc1 : (L2 (insert (flip w c) (S0.erase (flip w i)))).card = 1 := by
    rw [hL2]; exact Finset.card_singleton _
  unfold coreBig
  rw [fst_if_pos hL1ne, fst_if_pos hn2, fst_if_pos hc1, hL2]
  by_cases hqu : q = flip w c
  · rw [fst_if_pos hqu]
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, hs, -⟩
      rw [Finset.mem_singleton]
      exact (Prod.mk.inj (Finset.mem_singleton.1 hs)).1
    · intro hk
      have hk' : k = i := Finset.mem_singleton.1 hk
      refine ⟨w i, ?_, ?_⟩
      · rw [hk']; exact Finset.mem_singleton_self _
      · rw [hk', hqu]; exact hui
  · rw [fst_if_neg hqu]
    apply Finset.filter_eq_empty_iff.2
    rintro k _ ⟨s, hs, hqs⟩
    obtain ⟨hk, hs'⟩ := Prod.mk.inj (Finset.mem_singleton.1 hs)
    rw [hk, hs'] at hqs
    exact hqu (fst_insert_eq hRi hq hqs)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
