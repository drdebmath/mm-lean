module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeP3Refute
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUnsolvable
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3Near
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3NotOnto
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3FarSquare

@[expose] public section

/-!
# Hypercubes, round robin: the `P₃` occupancy is gatherable on `Q_d` iff `d ≥ 4`

Source: [Cicerone2025Gathering] Theorem 3 p.7 and Corollary 1 p.8 ("when the graph is a
hypercube, all P3 are equivalent": every `P₃` occupancy of `Q_d` is ungatherable under RR), §3 p.4
("If there exists a gathering algorithm for all the placements of robots corresponding to C, we say
that C is gatherable").  Hub task #3355, the corrected form of the row refuted in #773
(`HypercubeP3Refute.refute_obligation_lb_0`, at `Q₄` only).  Model: `model_hypercube_rr`
(round robin, no multiplicity detection, adversarial frames `z ↦ p ⊕ π z`); "gatherable" is read
on the class `occClass_hypercube_rr ⟨d, {e₀, 0, e₁}⟩` (every team, every placement, towers allowed).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8 corrected: `{e₀, 0, e₁}` is gatherable on every `Q_d`, `d ≥ 4` (one rule `uQ` for all `d`) | `p3_gatherable_ge4` | PROVED (refutes the source for `d ≥ 4`) |
| Corollary 1 p.8 on `Q₂` and `Q₃`: `{e₀, 0, e₁}` is ungatherable | `p3_ungatherable_le3` (`p3_ungatherable_2`, `p3_ungatherable_3`) | PROVED |
| Corollary 1 p.8 corrected, `d ≥ 2`: gatherable iff `d ≥ 4` | `p3_gatherable_iff` | PROVED |

**`d ≥ 4` (`uQ_solves_p3`).**  The rule `uQ` reads the coordinates of its frame spanned by the
occupied nodes; when there are at most four, it picks four frame coordinates containing them
(`psiV`), reads the view on that four-dimensional sub-cube through the robot and answers as
`HypercubeP3Refute.u4` does there.  Every run of `uQ` on `Q_d` from `{e₀, 0, e₁}` is followed by a
run of `u4` on `Q₄` (`sim_step`, `sim_good`): the placement on `Q_d` is the placement on `Q₄`
lifted along an embedding `φ : Fin 4 ↪ Fin d` and shifted by `b` (`Inv`).  At each round the
embedding is re-chosen, equal to `φ` on the coordinates where the robots differ and with the range
of the active robot's sub-cube (`Finset.exists_equiv_extend_of_card_eq`); the `Q₄` frame is then
the permutation matching the two.  The `Q₄` run has the same round-robin schedule, so
`u4_solves_all_p3` gathers it; a gathered `Q₄` placement lifts to a gathered `Q_d` placement, and
an idle robot shows the `Q_d` placement no longer moves.

**`d = 2, 3`.**  `Q₃`: the certificate `HypercubeUnsolvable.path3_not_solved` (the instance
`wP3`, one robot on each of `e₀, 0, e₁`).  `Q₂`: the case analysis of `cube_path3_bad` at `d = 2`,
where no move leaves the square spanned by the path: `path3_bad_notOnto`, `path3_bad_near`,
`far_C0`, `far_D0`, `far_D1` (sorry-free; the first and the last three moved by this task into
`HypercubeUPath3NotOnto.lean` and `HypercubeUPath3FarSquare.lean`, so that their import chains
carry no open subtask).

Imports: `HypercubeP3Refute` (the rule `u4` and its proof, generalised here), and the sorry-free
`P₃` files above.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeP3Correct

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## 1. The statement -/

/-- The words of `Q_d`. -/
abbrev Wd (d : ℕ) := Fin d → Bool

/-- The words of `Q₄`. -/
abbrev W4 := Fin 4 → Bool

/-- The unit word `e₀`. -/
def E0 (d : ℕ) : Wd d := fun i => decide (i.val = 0)
/-- The word `0`. -/
def Z (d : ℕ) : Wd d := fun _ => false
/-- The unit word `e₁`. -/
def E1 (d : ℕ) : Wd d := fun i => decide (i.val = 1)

/-- The `P₃` occupancy `{e₀, 0, e₁}` of `Q_d`. -/
def p3Set (d : ℕ) : Finset (Wd d) := {E0 d, Z d, E1 d}

/-- **The `P₃` occupancy is gatherable on `Q_d`** ([Cicerone2025Gathering] §3 p.4: one algorithm
gathers every placement of the occupancy): one rule solves every instance of the class
`occClass_hypercube_rr ⟨d, {e₀, 0, e₁}⟩` (every team, every placement with exactly these occupied
nodes, towers allowed). -/
def P3Gatherable (d : ℕ) : Prop :=
  ∃ u : Models.model_hypercube_rr.Algo, ∀ w : Models.model_hypercube_rr.World,
    Models.occClass_hypercube_rr ⟨d, p3Set d⟩ w → Models.model_hypercube_rr.Solves u w

/-! ## 2. Words of `Q₄` lifted along a coordinate embedding -/

/-- The word of `Q_d` equal to `z` on the coordinates `φ m` and `0` elsewhere. -/
def liftW {d : ℕ} (φ : Fin 4 ↪ Fin d) (z : W4) : Wd d :=
  fun i => decide (∃ m, φ m = i ∧ z m = true)

/-- At a coordinate in the range of `φ`, lifting recovers the original word: `liftW φ z` agrees with `z` at `φ m`. -/
theorem liftW_apply_emb {d : ℕ} (φ : Fin 4 ↪ Fin d) (z : W4) (m : Fin 4) :
    liftW φ z (φ m) = z m := by
  simp [liftW]

/-- At a coordinate `i` outside the range of `φ` (`φ m ≠ i` for every `m`), the lifted word is `false`, since `liftW φ z` is `0` away from the coordinates `φ m`. -/
theorem liftW_apply_of_not {d : ℕ} (φ : Fin 4 ↪ Fin d) (z : W4) (i : Fin d)
    (h : ∀ m, φ m ≠ i) : liftW φ z i = false := by
  simp [liftW, h]

/-- Lifting along `φ` is injective: two words `W4` with the same lift agree at every `m`, by evaluating both lifts at `φ m` and using `liftW_apply_emb`. -/
theorem liftW_inj {d : ℕ} (φ : Fin 4 ↪ Fin d) : Function.Injective (liftW φ) := by
  intro z w h
  funext m
  have := congrFun h (φ m)
  rwa [liftW_apply_emb, liftW_apply_emb] at this

/-- Lifting commutes with pointwise `xor` of words: lifting `fun m => xor (z m) (w m)` at `i` gives `xor (liftW φ z i) (liftW φ w i)`. -/
theorem liftW_xor_apply {d : ℕ} (φ : Fin 4 ↪ Fin d) (z w : W4) (i : Fin d) :
    liftW φ (fun m => xor (z m) (w m)) i = xor (liftW φ z i) (liftW φ w i) := by
  by_cases h : ∃ m, φ m = i
  · obtain ⟨m, rfl⟩ := h
    simp only [liftW_apply_emb]
  · push Not at h
    rw [liftW_apply_of_not φ _ i h, liftW_apply_of_not φ _ i h, liftW_apply_of_not φ _ i h]
    rfl

/-- The lift of the unit word at `n` is the unit word at `φ n`: lifting sends the single coordinate `n` to the single coordinate `φ n`. -/
theorem liftW_unit {d : ℕ} (φ : Fin 4 ↪ Fin d) (n : Fin 4) :
    liftW φ (unitW n) = unitW (φ n) := by
  funext i
  by_cases h : ∃ m, φ m = i
  · obtain ⟨m, rfl⟩ := h
    rw [liftW_apply_emb]
    simp [unitW]
  · push Not at h
    rw [liftW_apply_of_not φ _ i h]
    symm
    simp only [unitW, decide_eq_false_iff_not]
    exact fun e => h n e.symm

/-- If `φ'` agrees with `φ` on every coordinate `m` in `S`, and `w` is `true` only at coordinates in `S` (`hw`), then `φ'` and `φ` lift `w` to the same word of `Q_d`. -/
theorem liftW_congr {d : ℕ} (φ φ' : Fin 4 ↪ Fin d) (S : Finset (Fin 4))
    (hS : ∀ m ∈ S, φ' m = φ m) (w : W4) (hw : ∀ m, w m = true → m ∈ S) :
    liftW φ' w = liftW φ w := by
  funext i
  simp only [liftW, decide_eq_decide]
  constructor
  · rintro ⟨m, h1, h2⟩
    exact ⟨m, by rw [← hS m (hw m h2)]; exact h1, h2⟩
  · rintro ⟨m, h1, h2⟩
    exact ⟨m, by rw [hS m (hw m h2)]; exact h1, h2⟩

/-- Permuting the target coordinates by `π`: evaluating `liftW ψ z` at `π.symm i` is the same as evaluating the lift of `z` along `ψ` followed by `π` (the embedding `ψ.trans π.toEmbedding`) at `i`. -/
theorem liftW_perm_apply {d : ℕ} (ψ : Fin 4 ↪ Fin d) (π : Equiv.Perm (Fin d)) (z : W4)
    (i : Fin d) : liftW ψ z (π.symm i) = liftW (ψ.trans π.toEmbedding) z i := by
  simp only [liftW, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, decide_eq_decide]
  constructor
  · rintro ⟨m, h1, h2⟩
    exact ⟨m, by rw [h1]; simp, h2⟩
  · rintro ⟨m, h1, h2⟩
    exact ⟨m, by rw [← h1]; simp, h2⟩

/-- Reindexing the source by `σ`: lifting the word `fun m => z (σ.symm m)` along `φ'` is the same as lifting `z` along `σ` followed by `φ'` (the embedding `σ.toEmbedding.trans φ'`). -/
theorem liftW_comp_perm {d : ℕ} (φ' : Fin 4 ↪ Fin d) (σ : Equiv.Perm (Fin 4)) (z : W4) :
    liftW φ' (fun m => z (σ.symm m)) = liftW (σ.toEmbedding.trans φ') z := by
  funext i
  simp only [liftW, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, decide_eq_decide]
  constructor
  · rintro ⟨m, h1, h2⟩
    exact ⟨σ.symm m, by simpa using h1, h2⟩
  · rintro ⟨m, h1, h2⟩
    exact ⟨σ m, h1, by simpa using h2⟩

/-- `xor` with a fixed first argument `a` is injective in the second argument: `xor a b = xor a c` implies `b = c`. -/
theorem bxor_inj {a b c : Bool} (h : xor a b = xor a c) : b = c := by
  revert h; cases a <;> cases b <;> cases c <;> decide

/-! ## 3. The simulation invariant -/

/-- The placement `cd` of `Q_d` is the placement `c4` of `Q₄`, lifted along `φ` and shifted by
`b`. -/
def Inv {d k : ℕ} (cd : Fin k → Wd d) (c4 : Fin k → W4) (φ : Fin 4 ↪ Fin d) (b : Wd d) : Prop :=
  ∀ r, cd r = fun i => xor (b i) (liftW φ (c4 r) i)

/-- Under the simulation invariant `Inv cd c4 φ b`, counting robots of `cd` at the word obtained from `y` by lifting along `φ` and shifting by `b` gives the same count as counting robots of `c4` at `y`. -/
theorem hcount_sim {d k : ℕ} {cd : Fin k → Wd d} {c4 : Fin k → W4} {φ : Fin 4 ↪ Fin d}
    {b : Wd d} (hI : Inv cd c4 φ b) (y : W4) :
    hcount cd (fun i => xor (b i) (liftW φ y i)) = hcount c4 y := by
  unfold hcount
  congr 1
  apply Finset.filter_congr
  intro r _
  rw [hI r]
  constructor
  · intro h
    apply liftW_inj φ
    funext i
    exact bxor_inj (congrFun h i)
  · intro h; rw [h]

/-- The uncapped count truncated by `cap .none` (`min n 1`) is nonzero exactly when the underlying count `n` is nonzero. -/
theorem cap_none_ne_zero {n : ℕ} : cap .none n ≠ 0 ↔ n ≠ 0 := by
  show min n 1 ≠ 0 ↔ n ≠ 0
  omega

/-- A nonzero uncapped view `hview .none c p π z` at the frame determined by `p` and `π` means some robot `r` of `c` is actually at `hframe p π z`. -/
theorem occ_of_view {d k : ℕ} {c : Fin k → Wd d} {p : Wd d} {π : Equiv.Perm (Fin d)} {z : Wd d}
    (h : hview .none c p π z ≠ 0) : ∃ r, c r = hframe p π z := by
  have h1 : hcount c (hframe p π z) ≠ 0 := (cap_none_ne_zero (n := hcount c (hframe p π z))).mp h
  unfold hcount at h1
  obtain ⟨r, hr⟩ := Finset.card_ne_zero.mp h1
  exact ⟨r, (Finset.mem_filter.mp hr).2⟩

theorem view_of_occ {d k : ℕ} {c : Fin k → Wd d} {p : Wd d} {π : Equiv.Perm (Fin d)} {z : Wd d}
    (r : Fin k) (h : c r = hframe p π z) : hview .none c p π z ≠ 0 := by
  apply (cap_none_ne_zero (n := hcount c (hframe p π z))).mpr
  unfold hcount
  apply Finset.card_ne_zero.mpr
  exact ⟨r, by simp [h]⟩

/-! ## 4. The rule `uQ` on every `Q_d`, `d ≥ 4` -/

/-- The coordinates (of the frame) spanned by the occupied nodes of a view. -/
noncomputable def spanV {d : ℕ} (v : Wd d → ℕ) : Finset (Fin d) := by
  classical exact Finset.univ.filter (fun i => ∃ z, v z ≠ 0 ∧ z i = true)

theorem mem_spanV {d : ℕ} (v : Wd d → ℕ) (i : Fin d) :
    i ∈ spanV v ↔ ∃ z, v z ≠ 0 ∧ z i = true := by
  unfold spanV; simp

theorem exists_psi {d : ℕ} (S : Finset (Fin d)) (hS : S.card ≤ 4) (hd : 4 ≤ d) :
    ∃ ψ : Fin 4 ↪ Fin d, ∀ i ∈ S, ∃ m, ψ m = i := by
  obtain ⟨T, hST, hT⟩ := Finset.exists_superset_card_eq hS (by simpa using hd)
  refine ⟨⟨fun m => (T.equivFin.symm (Fin.cast hT.symm m)).1, ?_⟩, ?_⟩
  · intro m m' h
    have h2 := T.equivFin.symm.injective (Subtype.ext h)
    simpa using h2
  · intro i hi
    refine ⟨Fin.cast hT (T.equivFin ⟨i, hST hi⟩), ?_⟩
    show (T.equivFin.symm (Fin.cast hT.symm (Fin.cast hT (T.equivFin ⟨i, hST hi⟩)))).1 = i
    simp

/-- The four coordinates the rule reads: a choice containing the spanned ones. -/
noncomputable def psiV {d : ℕ} (v : Wd d → ℕ) (h : (spanV v).card ≤ 4 ∧ 4 ≤ d) : Fin 4 ↪ Fin d :=
  Classical.choose (exists_psi (spanV v) h.1 h.2)

theorem psiV_spec {d : ℕ} (v : Wd d → ℕ) (h : (spanV v).card ≤ 4 ∧ 4 ≤ d) :
    ∀ i ∈ spanV v, ∃ m, psiV v h m = i :=
  Classical.choose_spec (exists_psi (spanV v) h.1 h.2)

/-- **The rule `uQ`**: on `Q_d`, `d ≥ 4`, when the occupied nodes span at most four coordinates
of the frame, read the view on a four-dimensional sub-cube through the robot containing them
and answer as `u4` does there; otherwise stay. -/
noncomputable def uQ : HRule where
  move d v :=
    if h : (spanV v).card ≤ 4 ∧ 4 ≤ d then
      (HypercubeP3Refute.u4.move 4 (fun z => v (liftW (psiV v h) z))).map (psiV v h)
    else none

/-! ## 5. One step of `uQ` on `Q_d` is one step of `u4` on `Q₄` -/

theorem sim_step {d k : ℕ} (hd : 4 ≤ d) (cd : Fin k → Wd d) (c4 : Fin k → W4)
    (φ : Fin 4 ↪ Fin d) (b : Wd d) (hI : Inv cd c4 φ b) (j : Fin k) (π : Equiv.Perm (Fin d)) :
    ∃ π4 : Equiv.Perm (Fin 4), ∃ φ' : Fin 4 ↪ Fin d, ∃ b' : Wd d,
      Inv (Function.update cd j (hdest (cd j) π (uQ.move d (hview .none cd (cd j) π))))
        (Function.update c4 j (hdest (c4 j) π4 (HypercubeP3Refute.u4.move 4 (hview .none c4 (c4 j) π4)))) φ' b' := by
  classical
  set v := hview .none cd (cd j) π with hv
  -- the spanned coordinates of the view come from `φ`
  have hspan : ∀ i ∈ spanV v, ∃ m, φ m = π i := by
    intro i hi
    obtain ⟨z, hz, hzi⟩ := (mem_spanV v i).mp hi
    obtain ⟨r, hr⟩ := occ_of_view hz
    by_contra hno
    push Not at hno
    have h1 : cd r (π i) = cd j (π i) := by
      rw [hI r, hI j]
      simp only [liftW_apply_of_not φ _ _ hno]
    have h2 : cd r (π i) = xor (cd j (π i)) true := by
      rw [hr]; simp [hframe, hzi]
    rw [h1] at h2
    revert h2; cases cd j (π i) <;> decide
  have hcard : (spanV v).card ≤ 4 := by
    have hsub : spanV v ⊆ Finset.univ.map (φ.trans π.symm.toEmbedding) := by
      intro i hi
      obtain ⟨m, hm⟩ := hspan i hi
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding]
      exact ⟨m, by rw [hm]; simp⟩
    calc (spanV v).card ≤ (Finset.univ.map (φ.trans π.symm.toEmbedding)).card :=
          Finset.card_le_card hsub
      _ = 4 := by simp
  have h : (spanV v).card ≤ 4 ∧ 4 ≤ d := ⟨hcard, hd⟩
  set ψ := psiV v h with hψ
  have hψS : ∀ i ∈ spanV v, ∃ m, ψ m = i := psiV_spec v h
  let χ : Fin 4 ↪ Fin d := ψ.trans π.toEmbedding
  -- the coordinates of `Q₄` on which the placement varies
  let S4 : Finset (Fin 4) := Finset.univ.filter (fun m => ∃ r, c4 r m ≠ c4 j m)
  have hS4 : ∀ m ∈ S4, ∃ m', χ m' = φ m := by
    intro m hm
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hm).2
    let z : Wd d := fun i => xor (cd r (π i)) (cd j (π i))
    have hz : cd r = hframe (cd j) π z := by
      funext i
      simp only [z, hframe, Equiv.apply_symm_apply]
      cases cd r i <;> cases cd j i <;> rfl
    have hv0 : v z ≠ 0 := view_of_occ r hz
    have hzi : z (π.symm (φ m)) = true := by
      simp only [z, Equiv.apply_symm_apply]
      rw [hI r, hI j]
      simp only [liftW_apply_emb]
      revert hr
      cases b (φ m) <;> cases c4 r m <;> cases c4 j m <;> decide
    obtain ⟨m', hm'⟩ := hψS _ ((mem_spanV v _).mpr ⟨z, hv0, hzi⟩)
    refine ⟨m', ?_⟩
    show π (ψ m') = φ m
    rw [hm']; simp
  -- a new embedding `φ'`, equal to `φ` on `S4`, with the range of `χ`
  let t : Finset (Fin d) := Finset.univ.map χ
  have hαt : Fintype.card (Fin 4) = t.card := by simp [t]
  have hfst : S4.image φ ⊆ t := by
    intro i hi
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨m', hm'⟩ := hS4 m hm
    exact Finset.mem_map.mpr ⟨m', Finset.mem_univ _, hm'⟩
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq hαt hfst φ.injective.injOn
  let φ' : Fin 4 ↪ Fin d := ⟨fun m => (g m).1, fun a a' hh => g.injective (Subtype.ext hh)⟩
  have hmemt : ∀ m, χ m ∈ t := fun m => Finset.mem_map_of_mem χ (Finset.mem_univ m)
  have hbij : Function.Bijective (fun m : Fin 4 => (⟨χ m, hmemt m⟩ : t)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun a a' hh => χ.injective (congrArg Subtype.val hh), by rw [Fintype.card_coe]; simp [t]⟩
  let π4 : Equiv.Perm (Fin 4) := (Equiv.ofBijective _ hbij).trans g.symm
  have hφπ : π4.toEmbedding.trans φ' = χ := by
    refine Function.Embedding.ext fun m => ?_
    show (g (g.symm ⟨χ m, hmemt m⟩)).1 = χ m
    rw [Equiv.apply_symm_apply]
  let b' : Wd d := fun i => xor (cd j i) (liftW φ' (c4 j) i)
  have hI' : Inv cd c4 φ' b' := by
    intro r
    funext i
    have hc := congrFun (liftW_congr φ φ' S4 (fun m hm => hg m hm)
      (fun m => xor (c4 j m) (c4 r m)) (fun m hm => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, fun hh => ?_⟩
        rw [hh] at hm; revert hm; cases c4 j m <;> decide)) i
    rw [liftW_xor_apply, liftW_xor_apply] at hc
    have e1 : cd r i = xor (b i) (liftW φ (c4 r) i) := congrFun (hI r) i
    have e2 : cd j i = xor (b i) (liftW φ (c4 j) i) := congrFun (hI j) i
    show cd r i = xor (xor (cd j i) (liftW φ' (c4 j) i)) (liftW φ' (c4 r) i)
    rw [Bool.xor_assoc, hc, e1, e2]
    generalize b i = x; generalize liftW φ (c4 j) i = y; generalize liftW φ (c4 r) i = w
    revert x y w; decide
  have frame_corr : ∀ z : W4, hframe (cd j) π (liftW ψ z) =
      fun i => xor (b' i) (liftW φ' (hframe (c4 j) π4 z) i) := by
    intro z
    funext i
    have hL : liftW φ' (fun m => z (π4.symm m)) i = liftW χ z i := by
      rw [liftW_comp_perm, hφπ]
    show xor (cd j i) (liftW ψ z (π.symm i)) =
      xor (xor (cd j i) (liftW φ' (c4 j) i)) (liftW φ' (fun m => xor (c4 j m) (z (π4.symm m))) i)
    rw [liftW_perm_apply, liftW_xor_apply, hL]
    generalize cd j i = x; generalize liftW φ' (c4 j) i = y
    generalize liftW (ψ.trans π.toEmbedding) z i = w
    revert x y w; decide
  have hview_eq : (fun z => v (liftW ψ z)) = hview .none c4 (c4 j) π4 := by
    funext z
    show cap .none (hcount cd (hframe (cd j) π (liftW ψ z))) =
      cap .none (hcount c4 (hframe (c4 j) π4 z))
    rw [frame_corr z, hcount_sim hI']
  have hmove : uQ.move d v = (HypercubeP3Refute.u4.move 4 (hview .none c4 (c4 j) π4)).map ψ := by
    show (if h : (spanV v).card ≤ 4 ∧ 4 ≤ d then
      (HypercubeP3Refute.u4.move 4 (fun z => v (liftW (psiV v h) z))).map (psiV v h) else none) = _
    rw [dite_eq_left h, ← hview_eq]
  refine ⟨π4, φ', b', ?_⟩
  intro r
  by_cases hr : r = j
  · subst hr
    rw [Function.update_self, Function.update_self, hmove]
    rcases ha : HypercubeP3Refute.u4.move 4 (hview .none c4 (c4 r) π4) with _ | m
    · exact hI' r
    · show hframe (cd r) π (unitW (ψ m)) =
        fun i => xor (b' i) (liftW φ' (hframe (c4 r) π4 (unitW m)) i)
      rw [← liftW_unit ψ m]
      exact frame_corr (unitW m)
  · rw [Function.update_of_ne hr, Function.update_of_ne hr]
    exact hI' r

/-! ## 6. A run of `uQ` on `Q_d` is followed by a run of `u4` on `Q₄` -/

/-- The state of the simulation: the placement on `Q₄`, the embedding and the shift. -/
structure St (d k : ℕ) where
  c4 : Fin k → W4
  φ : Fin 4 ↪ Fin d
  b : Wd d

/-- One step of `u4` on `Q₄`: the robot `j` moves through the frame `π4`. -/
def c4next {k : ℕ} (c4 : Fin k → W4) (j : Fin k) (π4 : Equiv.Perm (Fin 4)) : Fin k → W4 :=
  Function.update c4 j (hdest (c4 j) π4 (HypercubeP3Refute.u4.move 4 (hview .none c4 (c4 j) π4)))

/-- A good next state at round `t`. -/
def Good {d k : ℕ} (P : ℕ → Fin k → Wd d) (act : ℕ → Fin k) (t : ℕ) (s : St d k)
    (q : Equiv.Perm (Fin 4) × St d k) : Prop :=
  q.2.c4 = c4next s.c4 (act t) q.1 ∧ Inv (P (t + 1)) q.2.c4 q.2.φ q.2.b

/-- The chosen frame and next state. -/
noncomputable def nxt {d k : ℕ} (P : ℕ → Fin k → Wd d) (act : ℕ → Fin k) (t : ℕ) (s : St d k) :
    Equiv.Perm (Fin 4) × St d k := by
  classical exact if h : ∃ q, Good P act t s q then Classical.choose h else (1, s)

theorem nxt_good {d k : ℕ} (P : ℕ → Fin k → Wd d) (act : ℕ → Fin k) (t : ℕ) (s : St d k)
    (h : ∃ q, Good P act t s q) : Good P act t s (nxt P act t s) := by
  classical
  unfold nxt
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- The states of the simulation. -/
noncomputable def stt {d k : ℕ} (P : ℕ → Fin k → Wd d) (act : ℕ → Fin k) (s0 : St d k) :
    ℕ → St d k
  | 0 => s0
  | t + 1 => (nxt P act t (stt P act s0 t)).2

theorem sim_good {d k : ℕ} (hd : 4 ≤ d) (P : ℕ → Fin k → Wd d) (act : ℕ → Fin k)
    (fr : ℕ → Equiv.Perm (Fin d))
    (hstep : ∀ t, P (t + 1) = Function.update (P t) (act t)
      (hdest (P t (act t)) (fr t) (uQ.move d (hview .none (P t) (P t (act t)) (fr t)))))
    (s0 : St d k) (h0 : Inv (P 0) s0.c4 s0.φ s0.b) :
    ∀ t, Inv (P t) (stt P act s0 t).c4 (stt P act s0 t).φ (stt P act s0 t).b ∧
      Good P act t (stt P act s0 t) (nxt P act t (stt P act s0 t)) := by
  have hex : ∀ t (s : St d k), Inv (P t) s.c4 s.φ s.b → ∃ q, Good P act t s q := by
    intro t s hI
    obtain ⟨π4, φ', b', h⟩ := sim_step hd (P t) s.c4 s.φ s.b hI (act t) (fr t)
    exact ⟨(π4, ⟨c4next s.c4 (act t) π4, φ', b'⟩), rfl, by rw [hstep t]; exact h⟩
  intro t
  induction t with
  | zero => exact ⟨h0, nxt_good P act 0 s0 (hex 0 s0 h0)⟩
  | succ t ih =>
    have hI : Inv (P (t + 1)) (stt P act s0 (t + 1)).c4 (stt P act s0 (t + 1)).φ
        (stt P act s0 (t + 1)).b := ih.2.2
    exact ⟨hI, nxt_good P act (t + 1) _ (hex (t + 1) _ hI)⟩

theorem restrict_E0 {d : ℕ} (hd : 4 ≤ d) : (fun m : Fin 4 => E0 d (Fin.castLE hd m)) = HypercubeP3Refute.ofN 1 := by
  funext m; fin_cases m <;> rfl
theorem restrict_Z {d : ℕ} (hd : 4 ≤ d) : (fun m : Fin 4 => Z d (Fin.castLE hd m)) = HypercubeP3Refute.ofN 0 := by
  funext m; fin_cases m <;> rfl
theorem restrict_E1 {d : ℕ} (hd : 4 ≤ d) : (fun m : Fin 4 => E1 d (Fin.castLE hd m)) = HypercubeP3Refute.ofN 2 := by
  funext m; fin_cases m <;> rfl

/-- **`uQ` gathers every placement of `{e₀, 0, e₁}` on `Q_d`, `d ≥ 4`.** -/
theorem uQ_solves_p3 {d : ℕ} (hd : 4 ≤ d) (hd1 : 1 ≤ d) (k : ℕ) (hk : 1 ≤ k) (c : Fin k → Wd d)
    (hsub : ∀ j, c j = E0 d ∨ c j = Z d ∨ c j = E1 d)
    (hx : ∃ j, c j = E0 d) (hy : ∃ j, c j = Z d) (hz : ∃ j, c j = E1 d) :
    hSolves Models.axes_hypercube_rr uQ ⟨d, hd1, k, hk, c⟩ := by
  refine ⟨trivial, fun e => ?_⟩
  have hseq : ∀ t, ∃ a, e.active t = {a} := e.sched.1.1
  choose act hact using hseq
  have hstep : ∀ t, e.pos (t + 1) = Function.update (e.pos t) (act t)
      (hdest (e.pos t (act t)) (e.frame t (act t))
        (uQ.move d (hview .none (e.pos t) (e.pos t (act t)) (e.frame t (act t))))) := by
    intro t; funext j
    by_cases hj : j = act t
    · subst hj
      rw [Function.update_self]
      exact e.step_active t _ (by rw [hact t]; exact Set.mem_singleton _)
    · rw [Function.update_of_ne hj]
      exact e.step_idle t j (by rw [hact t]; exact hj)
  let c40 : Fin k → W4 := fun j m => c j (Fin.castLE hd m)
  let φ0 : Fin 4 ↪ Fin d := ⟨Fin.castLE hd, fun a b hab => Fin.ext (by
    have := congrArg Fin.val hab; simpa using this)⟩
  let s0 : St d k := ⟨c40, φ0, fun _ => false⟩
  have h0 : Inv (e.pos 0) s0.c4 s0.φ s0.b := by
    rw [e.start]
    intro r; funext i
    show c r i = xor false (liftW φ0 (c40 r) i)
    rw [Bool.false_xor]
    by_cases hi : i.val < 4
    · obtain ⟨m, rfl⟩ : ∃ m : Fin 4, φ0 m = i := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      rw [liftW_apply_emb]
      rfl
    · rw [liftW_apply_of_not]
      · rcases hsub r with h | h | h <;> rw [h] <;> simp [E0, Z, E1] <;> omega
      · intro m hm; apply hi; rw [← hm]; exact m.isLt
  have hgood := sim_good hd e.pos act (fun t => e.frame t (act t)) hstep s0 h0
  have hc40 : ∀ j, c40 j = (fun m : Fin 4 => c j (Fin.castLE hd m)) := fun j => rfl
  have hsub4 : ∀ j, c40 j = HypercubeP3Refute.ofN 1 ∨ c40 j = HypercubeP3Refute.ofN 0 ∨ c40 j = HypercubeP3Refute.ofN 2 := by
    intro j
    rw [hc40]
    rcases hsub j with h | h | h <;> rw [h]
    · exact Or.inl (restrict_E0 hd)
    · exact Or.inr (Or.inl (restrict_Z hd))
    · exact Or.inr (Or.inr (restrict_E1 hd))
  obtain ⟨jx, hjx⟩ := hx
  obtain ⟨jy, hjy⟩ := hy
  obtain ⟨jz, hjz⟩ := hz
  have hx4 : ∃ j, c40 j = HypercubeP3Refute.ofN 1 := ⟨jx, by rw [hc40, hjx]; exact restrict_E0 hd⟩
  have hy4 : ∃ j, c40 j = HypercubeP3Refute.ofN 0 := ⟨jy, by rw [hc40, hjy]; exact restrict_Z hd⟩
  have hz4 : ∃ j, c40 j = HypercubeP3Refute.ofN 2 := ⟨jz, by rw [hc40, hjz]; exact restrict_E1 hd⟩
  have hall := (HypercubeP3Refute.u4_solves_all_p3 k hk c40 hsub4 hx4 hy4 hz4).2
  let P := e.pos
  let fr4 : ℕ → Equiv.Perm (Fin 4) := fun t => (nxt P act t (stt P act s0 t)).1
  have step4 : ∀ t, (stt P act s0 (t + 1)).c4 = c4next (stt P act s0 t).c4 (act t) (fr4 t) :=
    fun t => (hgood t).2.1
  let e4 : HExecution Models.axes_hypercube_rr ⟨4, by decide, k, hk, c40⟩  HypercubeP3Refute.u4 :=
    { pos := fun t => (stt P act s0 t).c4
      active := e.active
      frame := fun t _ => fr4 t
      start := rfl
      step_active := fun t j hj => by
        have hj' : j = act t := by rw [hact t] at hj; exact hj
        subst hj'
        show (stt P act s0 (t + 1)).c4 (act t) = _
        rw [step4 t]
        exact Function.update_self _ _ _
      step_idle := fun t j hj => by
        have hj' : j ≠ act t := by rw [hact t] at hj; exact hj
        show (stt P act s0 (t + 1)).c4 j = (stt P act s0 t).c4 j
        rw [step4 t]
        exact Function.update_of_ne hj' _ _
      sched := e.sched }
  obtain ⟨T, x, hT⟩ := hall e4
  have hT' : ∀ t, T ≤ t → ∀ j, (stt P act s0 t).c4 j = x := fun t ht j => hT t ht j
  have hg : ∀ t, T ≤ t → ∀ r r', e.pos t r = e.pos t r' := by
    intro t ht r r'
    rw [(hgood t).1 r, (hgood t).1 r', hT' t ht r, hT' t ht r']
  have hne : jx ≠ jy := by
    intro hh
    rw [hh, hjy] at hjx
    have := congrFun hjx ⟨0, by omega⟩
    simp [E0, Z] at this
  have hstay : ∀ n, ∀ r, e.pos (T + n) r = e.pos T jx := by
    intro n
    induction n with
    | zero => intro r; exact hg T le_rfl r jx
    | succ n ih =>
      intro r
      obtain ⟨r', hr'⟩ : ∃ r', r' ≠ act (T + n) := by
        by_cases hh : jx = act (T + n)
        · exact ⟨jy, fun h' => hne (hh.trans h'.symm)⟩
        · exact ⟨jx, hh⟩
      show e.pos (T + n + 1) r = _
      rw [hg (T + n + 1) (by omega) r r', hstep (T + n), Function.update_of_ne hr']
      exact ih r'
  refine ⟨T, e.pos T jx, fun t ht j => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact hstay n j

/-! ## 7. The three statements -/

theorem p3_gatherable_ge4 : ∀ d ≥ 4, P3Gatherable d := by
  intro d hd
  refine ⟨uQ, ?_⟩
  rintro ⟨d', hd1, k, hk, c⟩ ⟨-, hdd, hS⟩
  change d' = d at hdd
  subst hdd
  have hmem : ∀ x, (∃ j, c j = x) ↔ (x = E0 d' ∨ x = Z d' ∨ x = E1 d') := by
    intro x
    have hx := congrArg (fun s => x ∈ s) hS
    simpa [p3Set, Finset.mem_image, Fin.cast_eq_self] using hx
  exact uQ_solves_p3 hd hd1 k hk c (fun j => (hmem (c j)).mp ⟨j, rfl⟩)
    ((hmem _).mpr (Or.inl rfl)) ((hmem _).mpr (Or.inr (Or.inl rfl)))
    ((hmem _).mpr (Or.inr (Or.inr rfl)))

theorem p3_ungatherable_3 : ¬ P3Gatherable 3 := by
  rintro ⟨u, hu⟩
  apply HypercubeUnsolvable.path3_not_solved u
  apply hu HypercubeUnsolvable.wP3
  refine ⟨Or.inr (Or.inl HypercubeUnsolvable.path3_start), rfl, ?_⟩
  decide

theorem adj_E0_Z : Models.cubeAdj (E0 2) (Z 2) := by unfold Models.cubeAdj; decide
theorem adj_Z_E1 : Models.cubeAdj (Z 2) (E1 2) := by unfold Models.cubeAdj; decide
theorem E0_ne_E1 : E0 2 ≠ E1 2 := by decide

/-- A placement of `{e₀, 0, e₁}` on `Q₂` is in the class `occClass_hypercube_rr ⟨2, {e₀, 0, e₁}⟩`. -/
theorem q2_occ {k : ℕ} (hk : 1 ≤ k) (c : Fin k → Wd 2)
    (hc : ∀ j, c j = E0 2 ∨ c j = Z 2 ∨ c j = E1 2) (h0 : ∃ j, c j = E0 2)
    (h1 : ∃ j, c j = Z 2) (h2 : ∃ j, c j = E1 2) :
    Models.occClass_hypercube_rr ⟨2, p3Set 2⟩ (⟨2, by norm_num, k, hk, c⟩ : HInstance) := by
  refine ⟨Or.inr (Or.inl ⟨E0 2, Z 2, E1 2, adj_E0_Z, adj_Z_E1, E0_ne_E1, hc, h0, h1, h2⟩),
    rfl, ?_⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.cast_eq_self, p3Set,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩; exact hc j
  · rintro (rfl | rfl | rfl) <;> assumption

/-- **`P₃` is ungatherable on `Q₂`**: every rule leaves some placement of `{e₀, 0, e₁}` ungathered.
The case analysis of `cube_path3_bad` (`HypercubeUPath3.lean`) at `d = 2`, where no coordinate
leaves the square: the pair rule does not merge (`path3_bad_notOnto`), the endpoint moves inside
the square (`path3_bad_near`), or the endpoint stays (`far_C0`, `far_D0`, `far_D1`). -/
theorem p3_ungatherable_2 : ¬ P3Gatherable 2 := by
  rintro ⟨u, hu⟩
  have hd : 1 ≤ 2 := by norm_num
  have hab : (0 : Fin 2) ≠ 1 := by decide
  have hE0 : HypercubeUQuestion.flipW (Z 2) 0 = E0 2 := by decide
  have hE1 : HypercubeUQuestion.flipW (Z 2) 1 = E1 2 := by decide
  have key : ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → Wd 2,
      (∀ j, c j = HypercubeUQuestion.flipW (Z 2) 0 ∨ c j = Z 2 ∨
        c j = HypercubeUQuestion.flipW (Z 2) 1) ∧
      (∃ j, c j = HypercubeUQuestion.flipW (Z 2) 0) ∧ (∃ j, c j = Z 2) ∧
      (∃ j, c j = HypercubeUQuestion.flipW (Z 2) 1) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨2, hd, k, hk, c⟩ := by
    by_cases hA : u.move 2 (hview .none ![Z 2, HypercubeUQuestion.flipW (Z 2) 0] (Z 2) 1) = some 0
    · rcases hm : u.move 2 (hview .none ![HypercubeUQuestion.flipW (Z 2) 0, Z 2,
          HypercubeUQuestion.flipW (Z 2) 1] (HypercubeUQuestion.flipW (Z 2) 0) 1) with _ | j
      · rcases hC : u.move 2 (hview .none ![HypercubeUQuestion.flipW (Z 2) 0, Z 2,
            HypercubeUQuestion.flipW (Z 2) 1] (Z 2) 1) with _ | jC
        · exact HypercubeUPath3Far.far_C0 u hd (Z 2) hab hm hC
        · obtain ⟨jc, hjc⟩ := HypercubeUPath3Far.ans_of (a := (0 : Fin 2)) (b := 1) (j := jC)
            (by fin_cases jC <;> simp)
          rw [hjc] at hC
          rcases hD : u.move 2 (hview .none ![HypercubeUQuestion.flipW (Z 2) 0,
              HypercubeUQuestion.flipW (Z 2) 1] (HypercubeUQuestion.flipW (Z 2) 0) 1) with _ | i
          · exact HypercubeUPath3Far.far_D0 u hd (Z 2) hab jc hm hC hD
          · obtain ⟨jd, hjd⟩ := HypercubeUPath3Far.ans_of (a := (0 : Fin 2)) (b := 1) (j := i)
              (by fin_cases i <;> simp)
            rw [hjd] at hD
            exact HypercubeUPath3Far.far_D1 u hd (Z 2) hab jc jd hm hC hD
      · fin_cases j
        · exact HypercubeUPath3Near.path3_bad_near u hd (Z 2) 0 1 hab hA (Or.inl hm)
        · exact HypercubeUPath3Near.path3_bad_near u hd (Z 2) 0 1 hab hA (Or.inr hm)
    · exact HypercubeUQuestion.path3_bad_notOnto u hd (Z 2) 0 1 hA
  obtain ⟨k, hk, c, hc, h0, h1, h2, hns⟩ := key
  rw [hE0, hE1] at hc
  rw [hE0] at h0
  rw [hE1] at h2
  exact hns (hu ⟨2, hd, k, hk, c⟩ (q2_occ hk c hc h0 h1 h2))

/-- **[Cicerone2025Gathering] Corollary 1, corrected**: on `Q_d`, `d ≥ 2`, the `P₃` occupancy
`{e₀, 0, e₁}` is gatherable if and only if `d ≥ 4`. -/
theorem p3_gatherable_iff (d : ℕ) (hd : 2 ≤ d) : P3Gatherable d ↔ 4 ≤ d := by
  constructor
  · intro h
    by_contra hlt
    have : d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl
    · exact p3_ungatherable_2 h
    · exact p3_ungatherable_3 h
  · exact p3_gatherable_ge4 d

/-- `P₃` is ungatherable on `Q₂` and on `Q₃`. -/
theorem p3_ungatherable_le3 : ¬ P3Gatherable 2 ∧ ¬ P3Gatherable 3 :=
  ⟨p3_ungatherable_2, p3_ungatherable_3⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeP3Correct
