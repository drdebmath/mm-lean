module

public import MobilityMatters.Survey.KGrouping.EqualGroupsModel
public import MobilityMatters.Survey.KGrouping.RankBlocks
public import MobilityMatters.Theorems.CentreOfGravity.Bridge
public import MobilityMatters.Theorems.CentreOfGravity.Converges
public import MobilityMatters.Assemble.Plane.EventCycles
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-!
# `k-grouping/equal-groups`: algorithm Part, [Efrima2009Partition] Proposition 2.7 (hub task #6837)

**Source.** [Efrima2009Partition] §2.1 (pp. 1359-1360), Proposition 2.7 (p. 1360): "Algorithm Part
solves the Partition(n, k) problem in the full-compass ASYNC model and is n-fault-tolerant in the
crash-fault model."  The model is `model_equal_groups` (`EqualGroupsModel.lean`, with the declared
deviations D1-D3).

**Algorithm Part** (`partLocal`, `partAlgo`).  Order the robots by `x`, then by `y` (`<o`, here
`key`), cut the order into `k` blocks of `m = n / k`, and go to the centre of gravity of the own
block.

**The proof.**
1. A compass frame keeps `<o` (`key_toLocal`), so in a sorted configuration a *Look* finds the own
   block and its centre of gravity in every such frame (`rank_block`, `part_dest`), also when robots
   of one block share a point (strong multiplicity).
2. The points before, or after, a given point in `<o` form a convex set, so the hulls of the starting
   blocks are in the order `<o` (`hull_lt`).  Robots and destinations stay in the hull of their block
   (`inv`), so the blocks are the same at every *Look* (`sorted_at`).  The hulls are compact and
   disjoint, which gives `η` (`exists_eta`).
3. Each block is an abstract run of Go to COG with `m` robots (`blockRun`).  If no robot of it
   crashes, it converges by [Cohen2005Gravitational] Theorem 2.9 (`CogRun.converges`).  If one does,
   the correct robots converge to the centre of gravity of the crashed ones
   (`CogRun.converges_crash`).

**A gap in the written proof, not an error.**  For crashes the proof of Proposition 2.7 only says that
Go_to_COG "is known to be n-fault-tolerant (see references in related work subsection)".  That
subsection (p. 1358) names no timing model for the crash result, so the step "ASYNC with crashes" is
not argued in the paper.  The step is true: `CogRun.converges_crash` proves it.

| source | Lean name | status |
|---|---|---|
| p. 1359, the order `<o`; Lemma 2.1 | `key`, `key_toLocal`, `key_injective` | PROVED |
| p. 1359, the partition POB; Lemma 2.2 | `exists_sorted`, `rank_block` | PROVED |
| p. 1359, algorithm Part | `partLocal`, `partProgram`, `partAlgo`, `part_dest` | DEFINED; `part_dest` PROVED |
| p. 1359, Observations 2.3 and 2.4 | `hull_lt`, `exists_eta` | PROVED |
| p. 1359, Lemmas 2.5 and 2.6 | `inv`, `sorted_at` | PROVED |
| p. 1357, the sizes of the subsets with crashes | `block_card`, by `blk_card` (`RankBlocks.lean`) | PROVED |
| p. 1360, convergence of each subset, with crashes | `block_converges` | PROVED |
| Proposition 2.7 (p. 1360), `k ∣ n`, on one run | `part_partitions` | PROVED |
| Proposition 2.7 (p. 1360), `k ∣ n`, at the model, at most `n - 1` crashes | `part_solves` | PROVED |
| row R3, `obligation_Efrima2009Partition_equal_groups_0` | `Efrima2009Partition_equal_groups_0_at_model` | PROVED |
| row R4, `obligation_optimal_colours_equal_groups` | `optimal_colours_equal_groups_at_model` | PROVED; its lower half `0 ≤ colours` is empty |
| Proposition 2.7 for `k ∤ n` (nearly balanced subsets, p. 1357) | none | NOT FORMALISED |
| a time bound for Part | none | NOT STATED: the source gives none; the row's `finite` is not a time result |
-/

namespace MobilityMatters.Survey.KGrouping.EqualGroupsPart

open MobilityMatters.Formalization
open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.Assumptions.Family.KGrouping.Goal (groups)
open MobilityMatters.Survey.Convergence.Gravitational
open MobilityMatters.Survey.Convergence.GravitationalAsync
open MobilityMatters.Survey.KGrouping.EqualGroupsModel
open MobilityMatters.Survey.KGrouping.RandomizedSsyncRows (Blk blk_unique blk_card)

noncomputable section

/-! ## The order `<o` -/

/-- The order `<o` of the points: first by `x`, then by `y`. -/
def key (p : P) : ℝ ×ₗ ℝ := toLex (p 0, p 1)

/-- The order `<o`, spelt out as on p. 1359. -/
theorem key_lt {p q : P} : key p < key q ↔ p 0 < q 0 ∨ p 0 = q 0 ∧ p 1 < q 1 :=
  Prod.Lex.toLex_lt_toLex

/-- Different points are comparable in `<o`. -/
theorem key_injective : Function.Injective key := by
  intro p q h
  have h' : ((p 0, p 1) : ℝ × ℝ) = (q 0, q 1) := toLex.injective h
  apply WithLp.ofLp_injective
  funext i
  fin_cases i
  · exact congrArg Prod.fst h'
  · exact congrArg Prod.snd h'

/-- A compass frame keeps the order `<o`. -/
theorem key_toLocal {F : Frame} (hR : F.R = 1) (p q : P) :
    key (F.toLocal p) < key (F.toLocal q) ↔ key p < key q := by
  have e : ∀ (x : P) (i : Fin 2), F.toLocal x i = F.scale * (x i - F.origin i) := by
    intro x i
    simp [Frame.toLocal, hR]
  have hs := F.scale_pos
  rw [key_lt, key_lt, e, e, e, e, mul_lt_mul_iff_right₀ hs, mul_lt_mul_iff_right₀ hs,
    mul_right_inj' hs.ne', sub_lt_sub_iff_right, sub_lt_sub_iff_right, sub_left_inj]

/-- The points before `z` form a convex set. -/
theorem convex_key_lt (z : P) : Convex ℝ {p : P | key p < key z} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, key_lt] at hp hq ⊢
  have e : ∀ i : Fin 2, (a • p + b • q) i = a * p i + b * q i := fun i => rfl
  rw [e, e]
  obtain rfl : b = 1 - a := by linarith
  rcases ha.eq_or_lt with rfl | ha'
  · simpa using hq
  rcases hb.eq_or_lt with hb' | hb'
  · obtain rfl : a = 1 := by linarith
    simpa using hp
  rcases hp with hp | ⟨hp, hp'⟩ <;> rcases hq with hq | ⟨hq, hq'⟩
  · left; nlinarith
  · left; nlinarith
  · left; nlinarith
  · right; exact ⟨by rw [hp, hq]; ring, by nlinarith⟩

/-- The points after `z` form a convex set. -/
theorem convex_key_gt (z : P) : Convex ℝ {p : P | key z < key p} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, key_lt] at hp hq ⊢
  have e : ∀ i : Fin 2, (a • p + b • q) i = a * p i + b * q i := fun i => rfl
  rw [e, e]
  obtain rfl : b = 1 - a := by linarith
  rcases ha.eq_or_lt with rfl | ha'
  · simpa using hq
  rcases hb.eq_or_lt with hb' | hb'
  · obtain rfl : a = 1 := by linarith
    simpa using hp
  rcases hp with hp | ⟨hp, hp'⟩ <;> rcases hq with hq | ⟨hq, hq'⟩
  · left; nlinarith
  · left; nlinarith
  · left; nlinarith
  · right; exact ⟨by rw [← hp, ← hq]; ring, by nlinarith⟩

/-! ## Algorithm Part -/

/-- The number of robots of the view strictly before the point `p` in the order `<o`. -/
def rank (M : Multiset P) (p : P) : ℕ := (M.filter fun q => key q < key p).card

/-- **Algorithm Part** ([Efrima2009Partition] p. 1359), one cycle for `K` groups, in the robot's own
coordinates: with `m = n / K`, the robots whose rank lies in the same interval `[j m, (j + 1) m)` as
the robot's own rank are its subset; the robot goes to their centre of gravity. -/
def partLocal (K : ℕ) (v : View .strong) : P :=
  let M := Finsupp.toMultiset v.seen
  let m := Multiset.card M / K
  let S := M.filter fun p => rank M p / m = rank M v.own / m
  (Multiset.card S : ℝ)⁻¹ • S.sum

/-- Part as a team-free program of the model: `K` is the number of points of the pattern. -/
def partProgram : PlaneUniformProgram axes_equal_groups where
  c := 1
  init := idleState axes_equal_groups.memory
  initLight := idleLight axes_equal_groups.memory
  compute := fun F v => (idleState axes_equal_groups.memory, idleLight axes_equal_groups.memory,
    partLocal (groups F) (show View .strong from v))

/-- **Algorithm Part as an algorithm of the model.** -/
def partAlgo : model_equal_groups.Algo :=
  ⟨partProgram, parts_equal_groups.uniform_admissible axes_equal_groups goal_equal_groups rfl _⟩

/-! ## The blocks

`E (j, a)` is robot `a` of block `j`: the robots are numbered along `<o` at the start. -/

section Blocks

variable {n K m : ℕ} (E : Fin K × Fin m ≃ Fin n)

/-- The blocks are in the order `<o`: every robot of a block is before all robots of later ones. -/
def Sorted (c : Config n) : Prop :=
  ∀ j j' a a', j < j' → key (c (E (j, a))) < key (c (E (j', a')))

/-- Distinct positions can be cut into `K` blocks of `m` in the order `<o`. -/
theorem exists_sorted (hn : n = K * m) (s : Config n) (hs : Function.Injective s) :
    ∃ E : Fin K × Fin m ≃ Fin n, Sorted E s := by
  let f : Fin n → ℝ ×ₗ ℝ := fun i => key (s i)
  have hmono : StrictMono (f ∘ Tuple.sort f) :=
    (Tuple.monotone_sort f).strictMono_of_injective
      ((key_injective.comp hs).comp (Tuple.sort f).injective)
  refine ⟨(finProdFinEquiv.trans (finCongr hn.symm)).trans (Tuple.sort f), ?_⟩
  intro j j' a a' hj
  refine hmono (show _ < _ from ?_)
  rw [Fin.lt_def]
  show (a : ℕ) + m * j < a' + m * j'
  have h1 := a.2
  have h2 : m * (j + 1) ≤ m * (j' : ℕ) := Nat.mul_le_mul_left m hj
  rw [mul_add, mul_one] at h2
  omega

/-- The robots of block `j`. -/
def row (j : Fin K) : Fin m ↪ Fin n :=
  ⟨fun b => E (j, b), fun _ _ hb => (Prod.mk.inj (E.injective hb)).2⟩

variable {E}

/-- The robots of block `j` are those that the numbering puts there. -/
theorem mem_row {j : Fin K} {l : Fin n} :
    l ∈ (Finset.univ : Finset (Fin m)).map (row E j) ↔ (E.symm l).1 = j := by
  constructor
  · intro h
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 h
    show (E.symm (E (j, b))).1 = j
    rw [Equiv.symm_apply_apply]
  · rintro rfl
    exact Finset.mem_map.2 ⟨(E.symm l).2, Finset.mem_univ _, E.apply_symm_apply l⟩

/-- The blocks before block `j` have `j m` robots. -/
theorem card_block_lt (j : Fin K) :
    (Finset.univ.filter fun i => (E.symm i).1 < j).card = j * m := by
  have : (Finset.univ.filter fun i => (E.symm i).1 < j) =
      (Finset.Iio j ×ˢ (Finset.univ : Finset (Fin m))).map E.toEmbedding := by
    ext i
    obtain ⟨x, rfl⟩ := E.surjective i
    simp
  rw [this, Finset.card_map, Finset.card_product, Fin.card_Iio, Finset.card_univ, Fintype.card_fin]

/-- The blocks up to block `j` have `(j + 1) m` robots. -/
theorem card_block_le (j : Fin K) :
    (Finset.univ.filter fun i => (E.symm i).1 ≤ j).card = (j + 1) * m := by
  have : (Finset.univ.filter fun i => (E.symm i).1 ≤ j) =
      (Finset.Iic j ×ˢ (Finset.univ : Finset (Fin m))).map E.toEmbedding := by
    ext i
    obtain ⟨x, rfl⟩ := E.surjective i
    simp
  rw [this, Finset.card_map, Finset.card_product, Fin.card_Iic, Finset.card_univ, Fintype.card_fin]

/-- In a sorted configuration the rank gives the block, also when robots share a point. -/
theorem rank_block {c : Config n} (h : Sorted E c) (l : Fin n) :
    (Finset.univ.filter fun i => key (c i) < key (c l)).card / m = (E.symm l).1 := by
  have key_of : ∀ i i', (E.symm i).1 < (E.symm i').1 → key (c i) < key (c i') := fun i i' hi => by
    have := h _ _ (E.symm i).2 (E.symm i').2 hi
    rwa [Prod.mk.eta, Prod.mk.eta, E.apply_symm_apply, E.apply_symm_apply] at this
  apply Nat.div_eq_of_lt_le
  · rw [← card_block_lt (E := E)]
    exact Finset.card_le_card fun i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, key_of _ _ (Finset.mem_filter.1 hi).2⟩
  · refine lt_of_lt_of_eq (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨fun i hi => ?_, fun he => ?_⟩)) (card_block_le (E := E) (E.symm l).1)
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      by_contra hj
      exact absurd (Finset.mem_filter.1 hi).2 (key_of _ _ (not_le.1 hj)).not_gt
    · have : l ∈ Finset.univ.filter fun i => (E.symm i).1 ≤ (E.symm l).1 := by simp
      rw [← he] at this
      exact absurd (Finset.mem_filter.1 this).2 (lt_irrefl _)

/-- **Part goes to the centre of gravity of its block** (Lemmas 2.1, 2.2): in a sorted
configuration, for every compass frame. -/
theorem part_dest (hK : 0 < K) (hm : 0 < m) (hn : n = K * m) {F : Frame} (hR : F.R = 1)
    {c : Config n} (h : Sorted E c) (j : Fin K) (a : Fin m) :
    F.toGlobal (partLocal K ⟨F.toLocal (c (E (j, a))),
      MobilityMatters.Common.Multiplicity.observe .strong
        (visiblePositions .unlimited F c (E (j, a)))⟩) = cog fun b => c (E (j, b)) := by
  classical
  have hrank : ∀ l, rank (Finset.univ.val.map fun i => F.toLocal (c i)) (F.toLocal (c l)) / m =
      (E.symm l).1 := by
    intro l
    rw [← rank_block h l]
    unfold rank
    rw [Multiset.filter_map, Multiset.card_map]
    congr 2
    rw [← Finset.filter_val]
    congr 1
    ext i
    simp only [Finset.mem_filter, Function.comp, key_toLocal hR]
  have hcard : Multiset.card (Finset.univ.val.map fun i => F.toLocal (c i)) / K = m := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, hn,
      Nat.mul_div_cancel_left _ hK]
  have hS : ((Finset.univ.val.map fun i => F.toLocal (c i)).filter fun p =>
      rank (Finset.univ.val.map fun i => F.toLocal (c i)) p / m =
        rank (Finset.univ.val.map fun i => F.toLocal (c i)) (F.toLocal (c (E (j, a)))) / m) =
      Finset.univ.val.map fun b : Fin m => F.toLocal (c (E (j, b))) := by
    rw [Multiset.filter_map]
    have : (Finset.univ.val.filter ((fun p =>
        rank (Finset.univ.val.map fun i => F.toLocal (c i)) p / m =
        rank (Finset.univ.val.map fun i => F.toLocal (c i)) (F.toLocal (c (E (j, a)))) / m) ∘
          fun i => F.toLocal (c i))) =
        ((Finset.univ : Finset (Fin m)).map (row E j)).val := by
      rw [← Finset.filter_val]
      congr 1
      ext l
      rw [mem_row, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Function.comp, hrank, Equiv.symm_apply_apply,
        Fin.val_inj]
    rw [this, Finset.map_val, Multiset.map_map]
    rfl
  simp only [partLocal, MobilityMatters.Common.Multiplicity.observe,
    Multiset.toFinsupp_toMultiset, visiblePositions_unlimited]
  rw [hcard, hS, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  rw [show (Finset.univ.val.map fun b : Fin m => F.toLocal (c (E (j, b)))).sum =
      ∑ b, F.toLocal (c (E (j, b))) from rfl, toLocal_avg F hm, Frame.toGlobal_toLocal]
  rfl

variable (E) in
/-- The hull of the starting positions of block `j`. -/
def hull (s : Config n) (j : Fin K) : Set P := convexHull ℝ (Set.range fun a => s (E (j, a)))

/-- The hulls of the starting blocks are in the order `<o`. -/
theorem hull_lt {s : Config n} (h : Sorted E s) {j j' : Fin K} (hj : j < j') {p q : P}
    (hp : p ∈ hull E s j) (hq : q ∈ hull E s j') : key p < key q := by
  refine convexHull_min ?_ (convex_key_gt p) hq
  rintro _ ⟨a', rfl⟩
  refine convexHull_min ?_ (convex_key_lt (s (E (j', a')))) hp
  rintro _ ⟨a, rfl⟩
  exact h _ _ _ _ hj

/-- Robots inside the hulls of their starting blocks are sorted. -/
theorem sorted_of_hull {s c : Config n} (h : Sorted E s) (hc : ∀ j a, c (E (j, a)) ∈ hull E s j) :
    Sorted E c := fun _ _ _ _ hj => hull_lt h hj (hc _ _) (hc _ _)

/-- **The separation `η`**: the hulls of different starting blocks are more than `2 η` apart. -/
theorem exists_eta {s : Config n} (h : Sorted E s) :
    ∃ η > 0, ∀ j j', j ≠ j' → ∀ p ∈ hull E s j, ∀ q ∈ hull E s j', 2 * η < dist p q := by
  have hcomp : ∀ j, IsCompact (hull E s j) := fun j => (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)
  have one : ∀ x : Fin K × Fin K, ∃ η > 0, x.1 ≠ x.2 →
      ∀ p ∈ hull E s x.1, ∀ q ∈ hull E s x.2, 2 * η < dist p q := by
    rintro ⟨j, j'⟩
    by_cases hj : j = j'
    · exact ⟨1, one_pos, fun hne => absurd hj hne⟩
    have hd : Disjoint (hull E s j) (hull E s j') := by
      rw [Set.disjoint_left]
      intro p hp hp'
      rcases lt_or_gt_of_ne hj with hlt | hlt
      · exact lt_irrefl _ (hull_lt h hlt hp hp')
      · exact lt_irrefl _ (hull_lt h hlt hp' hp)
    obtain ⟨r, hr, hr'⟩ := Metric.exists_pos_forall_lt_edist (hcomp j) (hcomp j').isClosed hd
    refine ⟨r / 2, by positivity, fun _ p hp q hq => ?_⟩
    have := hr' p hp q hq
    rw [edist_nndist, ENNReal.coe_lt_coe] at this
    rw [show 2 * ((r : ℝ) / 2) = r by ring, ← coe_nndist]
    exact_mod_cast this
  choose f hf hf' using one
  have hev : ∀ᶠ η in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ x, η < f x :=
    Filter.eventually_all.2 fun x => by
      filter_upwards [Ioo_mem_nhdsGT (hf x)] with η hη using hη.2
  obtain ⟨η, hη, hpos⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨η, hpos, fun j j' hj p hp q hq =>
    (mul_lt_mul_of_pos_left (hη (j, j')) two_pos).trans (hf' (j, j') hj p hp q hq)⟩

/-- **Sizes of the subsets**: a block has at least `m` less the number of crashed robots and at most
`m` correct ones (`blk_card`, with the number of the block as the coordinate of a robot). -/
theorem block_card (hm : 0 < m) (hn : n = K * m) (C : Finset (Fin n)) (j : Fin K) :
    m - (n - C.card) ≤ (group (fun i => (E.symm i).1) j ∩ C).card ∧
      (group (fun i => (E.symm i).1) j ∩ C).card ≤ m := by
  classical
  let x : Fin n → ℝ := fun i => ((E.symm i).1 : ℕ)
  have own : ∀ i, Blk m x (E.symm i).1 i := by
    intro i
    constructor
    · rw [← card_block_lt (E := E)]
      refine Finset.card_le_card fun l hl => ?_
      simpa [x] using hl
    · rw [← card_block_le (E := E)]
      refine Finset.card_le_card fun l hl => ?_
      simpa [x] using hl
  have hg : (Finset.univ.filter fun i => Blk m x j i) = group (fun i => (E.symm i).1) j := by
    ext i
    simp only [group, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => Fin.ext (blk_unique (own i) h), fun h => h ▸ own i⟩
  have h := blk_card hm hn x j.2 C fun i _ => ⟨_, own i⟩
  rw [← hg]
  convert h

end Blocks

/-! ## The event runs of Part -/

section Runs

variable {k K m : ℕ} {E : Fin K × Fin m ≃ Fin k} {F : Multiset P}

/-- An event run of Part with `k` robots and the pattern `F`. -/
abbrev PartRun (k : ℕ) (F : Multiset P) :=
  PlaneEventRun axes_equal_groups ((partProgram.run k).at F)

/-- All frames of the run agree on the directions of the axes. -/
def CompassRun (r : PartRun k F) : Prop :=
  ∀ t i, ((show PlaneAdv k from r.adv t).frames i).R = 1

/-- **A *Look* in a sorted configuration**: the *Move* that follows ends on the way to the centre of
gravity of the robot's own block, where the adversary stops it. -/
theorem look_dest (hF : groups F = K) (hK : 0 < K) (hm : 0 < m) (hn : k = K * m) {r : PartRun k F}
    (hR : CompassRun r) {t : ℕ} (hs : Sorted E (r.posAt t)) {j : Fin K} {a : Fin m}
    (hl : lookerOf r t = some (E (j, a))) :
    destS (r.state (t + 1)) (E (j, a)) = stopPoint (r.posAt t (E (j, a)))
      (cog fun b => r.posAt t (E (j, b))) ((show PlaneAdv k from r.adv t).travel (E (j, a))) 1 := by
  obtain ⟨hev, hph⟩ := lookerOf_some hl
  have h1 : destS (r.state (t + 1)) (E (j, a)) = destS ((r.state t).run
      (PlaneAlgo.algorithm axes_equal_groups ((partProgram.run k).at F))
      (planePaths axes_equal_groups ((partProgram.run k).at F)) (r.adv t) (.look (E (j, a))))
      (E (j, a)) := by rw [← hev]; rfl
  rw [h1, (run_look (r.state t) (r.adv t) hph).2.2.2]
  subst hF
  have h2 := part_dest hK hm hn (hR t (E (j, a))) hs j a
  exact congrArg (fun z => stopPoint (r.posAt t (E (j, a))) z
    ((show PlaneAdv k from r.adv t).travel (E (j, a))) 1) h2

/-- One event in which robot `i` does not look: it keeps its destination and moves towards it. -/
theorem step_other (r : PartRun k F) (t : ℕ) (i : Fin k) (h : lookerOf r t ≠ some i) :
    destS (r.state (t + 1)) i = destS (r.state t) i ∧
      r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) (destS (r.state t) i) := by
  cases hl : lookerOf r t with
  | none =>
    have := run_nonlook (r.state t) (r.adv t) (r.ev t) (lookerOf_none hl)
    exact ⟨this.1 i, this.2 i⟩
  | some l =>
    obtain ⟨hev, hph⟩ := lookerOf_some hl
    have := run_look (r.state t) (r.adv t) hph
    rw [← hev] at this
    have hne : i ≠ l := fun e => h (by rw [hl, e])
    refine ⟨this.2.2.1 i hne, ?_⟩
    rw [show r.posAt (t + 1) i = r.posAt t i from this.1 i]
    exact left_mem_segment ℝ _ _

/-- A *Look* moves nobody, and the robot that looks was at its destination. -/
theorem step_look (r : PartRun k F) (t : ℕ) {l : Fin k} (hl : lookerOf r t = some l) :
    r.posAt (t + 1) = r.posAt t ∧ destS (r.state t) l = r.posAt t l := by
  obtain ⟨hev, hph⟩ := lookerOf_some hl
  have := run_look (r.state t) (r.adv t) hph
  rw [← hev] at this
  exact ⟨funext this.1, this.2.1⟩

/-- **The invariant** (Lemmas 2.3-2.6): every robot and its destination stay in the hull of the
starting positions of its block. -/
theorem inv (hF : groups F = K) (hK : 0 < K) (hm : 0 < m) (hn : k = K * m) {r : PartRun k F}
    (hR : CompassRun r) (h0 : Sorted E (r.posAt 0)) (t : ℕ) : ∀ j a,
    r.posAt t (E (j, a)) ∈ hull E (r.posAt 0) j ∧
      destS (r.state t) (E (j, a)) ∈ hull E (r.posAt 0) j := by
  induction t with
  | zero =>
    intro j a
    have : r.posAt 0 (E (j, a)) ∈ hull E (r.posAt 0) j := subset_convexHull ℝ _ ⟨a, rfl⟩
    exact ⟨this, this⟩
  | succ t ih =>
    intro j a
    have hc : Convex ℝ (hull E (r.posAt 0) j) := convex_convexHull ℝ _
    by_cases hl : lookerOf r t = some (E (j, a))
    · rw [(step_look r t hl).1,
        look_dest hF hK hm hn hR (sorted_of_hull h0 fun j a => (ih j a).1) hl]
      refine ⟨(ih j a).1, hc.segment_subset (ih j a).1 ?_ (stopPoint_mem_segment _ _ _ _)⟩
      exact CogRun.cog_mem hc hm _ fun b => (ih j b).1
    · have := step_other r t _ hl
      exact ⟨hc.segment_subset (ih j a).1 (ih j a).2 this.2, by rw [this.1]; exact (ih j a).2⟩

/-- The configuration stays sorted, so Part cuts the same blocks at every *Look*. -/
theorem sorted_at (hF : groups F = K) (hK : 0 < K) (hm : 0 < m) (hn : k = K * m) {r : PartRun k F}
    (hR : CompassRun r) (h0 : Sorted E (r.posAt 0)) (t : ℕ) : Sorted E (r.posAt t) :=
  sorted_of_hull h0 fun j a => (inv hF hK hm hn hR h0 t j a).1

variable (E) in
/-- The robot of block `j` that looks at time `t`, if any. -/
def blockLooker (r : PartRun k F) (j : Fin K) (t : ℕ) : Option (Fin m) :=
  (lookerOf r t).bind fun i => if (E.symm i).1 = j then some (E.symm i).2 else none

/-- The looker of block `j` is the looker of the run, if it is in the block. -/
theorem blockLooker_some {r : PartRun k F} {j : Fin K} {t : ℕ} {a : Fin m} :
    blockLooker E r j t = some a ↔ lookerOf r t = some (E (j, a)) := by
  unfold blockLooker
  cases lookerOf r t with
  | none => simp
  | some i =>
    obtain ⟨⟨j', a'⟩, rfl⟩ := E.surjective i
    by_cases h : j' = j <;> simp [h]

/-- **Every block runs Go_to_COG**: the locations and destinations of block `j` are an abstract run
of Go to COG with `m` robots; a *Look* of a robot of another block is a step in which this block
stands still. -/
def blockRun (hF : groups F = K) (hK : 0 < K) (hm : 0 < m) (hn : k = K * m) (r : PartRun k F)
    (hR : CompassRun r) (h0 : Sorted E (r.posAt 0)) (j : Fin K) : CogRun m 1 where
  x t a := r.posAt t (E (j, a))
  γ t a := destS (r.state t) (E (j, a))
  looker := blockLooker E r j
  init _ := rfl
  look_x t a h := by rw [(step_look r t (blockLooker_some.1 h)).1]
  look_idle t a h := (step_look r t (blockLooker_some.1 h)).2
  look_other t a b h hb := (step_other r t _ fun e => hb (by
    rw [blockLooker_some.1 h] at e
    exact ((Prod.mk.inj (E.injective (Option.some.inj e))).2).symm)).1
  look_seg t a h := by
    rw [look_dest hF hK hm hn hR (sorted_at hF hK hm hn hR h0 t) (blockLooker_some.1 h)]
    exact stopPoint_mem_segment _ _ _ _
  look_far t a h := by
    rw [look_dest hF hK hm hn hR (sorted_at hF hK hm hn hR h0 t) (blockLooker_some.1 h)]
    exact stopPoint_reaches_or_far _ _ _ _
  move_γ t h := funext fun a => (step_other r t _ fun e => by
    rw [blockLooker_some.2 e] at h; cases h).1
  move_seg t h a := (step_other r t _ fun e => by rw [blockLooker_some.2 e] at h; cases h).2

/-- A robot that completes cycles at arbitrarily late times looks and then arrives after every
time. -/
theorem looks_and_arrives (r : PartRun k F) {i : Fin k}
    (h : ∀ T, ∃ t ≥ T, r.Completes t i) (T : ℕ) :
    ∃ a ≥ T, lookerOf r a = some i ∧ ∃ b > a, r.posAt b i = destS (r.state b) i := by
  obtain ⟨a, b, hTa, hab, hla, hcb⟩ := ERun.cycle_of_completes r h T
  refine ⟨a, hTa, lookerOf_of_looks hla, b + 1, by omega, ?_⟩
  have hidle := ERun.phase_idle_of_completes r hcb
  unfold destS
  simp only [hidle]
  rfl

/-- A robot without an event keeps its place. -/
theorem pos_of_no_event (r : PartRun k F) (t : ℕ) (i : Fin k) (h : (r.ev t).robot ≠ some i) :
    r.posAt (t + 1) i = r.posAt t i := by
  show (((r.state t).run _ _ (r.adv t) (r.ev t)).conf i).1.1 = ((r.state t).conf i).1.1
  generalize r.ev t = e at h ⊢
  generalize r.state t = s
  rcases e with _ | l | l | ⟨l, q⟩ | l
  · rfl
  all_goals
    have hne : i ≠ l := fun hij => h (by subst hij; rfl)
    simp only [EState.run]
    repeat' split
    all_goals first
      | rfl
      | (simp only [Function.update]; split <;> first | exact absurd ‹i = l› hne | rfl)

/-- **Each block converges**: the correct robots of a block get and stay arbitrarily close, whoever
crashes. -/
theorem block_converges (hF : groups F = K) (hK : 0 < K) (hm : 0 < m) (hn : k = K * m)
    {r : PartRun k F} (hR : CompassRun r) (h0 : Sorted E (r.posAt 0)) (d : PlaneEventCrash r)
    (hfair : ∀ i ∉ d.crashed, ∀ T, ∃ t ≥ T, r.Completes t i) (j : Fin K) :
    ∀ ε > 0, ∃ T, ∀ t ≥ T, ∀ a a', E (j, a) ∉ d.crashed → E (j, a') ∉ d.crashed →
      dist (r.posAt t (E (j, a))) (r.posAt t (E (j, a'))) < ε := by
  classical
  intro ε hε
  set R := blockRun hF hK hm hn r hR h0 j with hRdef
  have hlook : ∀ a, E (j, a) ∉ d.crashed → ∀ T, ∃ s ≥ T, R.looker s = some a ∧
      ∃ b > s, R.x b a = R.γ b a := by
    intro a ha T
    obtain ⟨s, hs, hl, b, hb, hx⟩ := looks_and_arrives r (hfair _ ha) T
    exact ⟨s, hs, blockLooker_some.2 hl, b, hb, hx⟩
  have close : ∀ p : P, (∃ T, ∀ t ≥ T, ∀ a, E (j, a) ∉ d.crashed → dist (R.x t a) p < ε / 2) →
      ∃ T, ∀ t ≥ T, ∀ a a', E (j, a) ∉ d.crashed → E (j, a') ∉ d.crashed →
        dist (r.posAt t (E (j, a))) (r.posAt t (E (j, a'))) < ε := by
    rintro p ⟨T, hT⟩
    refine ⟨T, fun t ht a a' ha ha' => ?_⟩
    calc dist (R.x t a) (R.x t a') ≤ dist (R.x t a) p + dist (R.x t a') p :=
          dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hT t ht a ha) (hT t ht a' ha')
      _ = ε := by ring
  let A : Finset (Fin m) := Finset.univ.filter fun a => E (j, a) ∉ d.crashed
  have hA : ∀ a, a ∈ A ↔ E (j, a) ∉ d.crashed := fun a => by simp [A]
  by_cases hall : A = Finset.univ
  · -- no crash in the block
    have hall' : ∀ a, E (j, a) ∉ d.crashed := fun a => (hA a).1 (hall ▸ Finset.mem_univ a)
    rcases Nat.lt_or_ge m 2 with h1 | h2
    · refine ⟨0, fun t _ a a' _ _ => ?_⟩
      obtain rfl : a = a' := Fin.ext (by omega)
      rwa [dist_self]
    · obtain ⟨p, hp⟩ := R.converges h2 one_pos fun a T => hlook a (hall' a) T
      obtain ⟨T, hT⟩ := hp (ε / 2) (by linarith)
      exact close p ⟨T, fun t ht a _ => hT t ht a⟩
  · -- a crash in the block
    have hlt : A.card < m := by
      obtain ⟨a, ha⟩ := not_forall.1 fun h => hall (Finset.eq_univ_iff_forall.2 h)
      simpa using Finset.card_lt_univ_of_notMem ha
    let T0 := Finset.univ.sup d.crashAt
    have hT0 : ∀ i, d.crashAt i ≤ T0 := fun i => Finset.le_sup (Finset.mem_univ i)
    let h : P := ((Aᶜ).card : ℝ)⁻¹ • ∑ a ∈ Aᶜ, R.x T0 a
    have hh : ∑ a ∈ Aᶜ, (R.x T0 a - h) = 0 := by
      have hc : ((Aᶜ).card : ℝ) ≠ 0 := by
        rw [Finset.card_compl, Fintype.card_fin]
        exact_mod_cast (show m - A.card ≠ 0 by omega)
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ hc, one_smul, sub_self]
    have hfix : ∀ t ≥ T0, ∀ a ∉ A, R.x t a = R.x T0 a ∧ R.looker t ≠ some a := by
      intro t ht a ha
      have hcr : E (j, a) ∈ d.crashed := by rw [hA, not_not] at ha; exact ha
      have hfr : ∀ s ≥ T0, (r.ev s).robot ≠ some (E (j, a)) := fun s hs =>
        d.frozen _ hcr s ((hT0 _).trans hs)
      refine ⟨?_, fun hl => hfr t ht ?_⟩
      · induction t, ht using Nat.le_induction with
        | base => rfl
        | succ t ht ih => exact (pos_of_no_event r t _ (hfr t ht)).trans ih
      · rw [(lookerOf_some (blockLooker_some.1 hl)).1]; rfl
    obtain ⟨T, hT⟩ := R.converges_crash one_pos A hlt T0 h hfix hh
      (fun a ha T => hlook a ((hA a).1 ha) T) (ε / 2) (by linarith)
    exact close h ⟨T, fun t ht a ha => hT t ht a ((hA a).2 ha)⟩

/-- **Proposition 2.7 on one run**: in a run of Part from distinct positions, with compass frames,
in which every robot that does not crash completes infinitely many cycles, the correct robots
partition into `K` groups. -/
theorem part_partitions (hF : groups F = K) (hK : 0 < K) (hdvd : K ∣ k) (hk : 0 < k)
    {r : PartRun k F} (hR : CompassRun r) (h0 : Function.Injective (r.posAt 0))
    (d : PlaneEventCrash r) (hfair : ∀ i ∉ d.crashed, ∀ T, ∃ t ≥ T, r.Completes t i) :
    GoalPartitionFaulty K (k / K) (correctRobots d.crashed) r.posAt := by
  classical
  obtain ⟨m, hn⟩ := hdvd
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by subst h; omega
  have hq : k / K = m := by rw [hn, Nat.mul_div_cancel_left _ hK]
  rw [hq]
  obtain ⟨E, hE⟩ := exists_sorted hn (r.posAt 0) h0
  obtain ⟨η, hη, hsep⟩ := exists_eta hE
  have hcor : ∀ i, i ∈ correctRobots d.crashed ↔ i ∉ d.crashed := fun i => by
    simp [correctRobots]
  refine ⟨η, hη, fun i => (E.symm i).1, block_card hm hn _, fun ε hε => ?_, 0,
    fun t _ j j' hj i hi i' hi' => ?_⟩
  · choose T hT using fun j => block_converges hF hK hm hn hR hE d hfair j ε hε
    refine ⟨Finset.univ.sup T, fun t ht i hi i' hi' hg => ?_⟩
    obtain ⟨⟨j, a⟩, rfl⟩ := E.surjective i
    obtain ⟨⟨j', a'⟩, rfl⟩ := E.surjective i'
    simp only [Equiv.symm_apply_apply] at hg
    subst hg
    exact hT j t ((Finset.le_sup (Finset.mem_univ j)).trans ht) a a' ((hcor _).1 hi)
      ((hcor _).1 hi')
  · obtain ⟨⟨l, a⟩, rfl⟩ := E.surjective i
    obtain ⟨⟨l', a'⟩, rfl⟩ := E.surjective i'
    have e1 : l = j := by simpa [group] using (Finset.mem_inter.1 hi).1
    have e2 : l' = j' := by simpa [group] using (Finset.mem_inter.1 hi').1
    subst e1 e2
    exact hsep _ _ hj _ (inv hF hK hm hn hR hE t _ _).1 _ (inv hF hK hm hn hR hE t _ _).1

end Runs

/-! ## Proposition 2.7 at the model, and the rows -/

/-- **[Efrima2009Partition] Proposition 2.7** (p. 1360): algorithm Part solves `Partition(n, k)` in
every world of the model: `k ∣ n`, distinct starts, full compass, ASYNC, at most `n - 1` crashes. -/
theorem part_solves (w : model_equal_groups.World) : model_equal_groups.Solves partAlgo w := by
  rw [solves_iff]
  intro r d ha
  obtain ⟨hteam, hinj, -, hK, hdvd⟩ := (world_iff w.1).1 w.2
  obtain ⟨hc, hfr, -, hfair, -⟩ := ha
  have h0 : r.posAt 0 = w.1.2.start := by
    funext i
    show (r.c₀ i).1.1 = _
    rw [hc]
    rfl
  refine part_partitions rfl hK hdvd (by omega) (fun t i => ?_) (h0 ▸ hinj) d fun i hi => ?_
  · exact mem_compassFrames_similarity.1 (hfr t i)
  · exact hfair i hi (PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i)

/-- An admitted world: two robots at the points `(0, 0)` and `(1, 0)`, one group. -/
def world2 : model_equal_groups.World :=
  ⟨⟨2, ⟨fun i => !₂[(i.val : ℝ), 0], {0}⟩⟩, (world_iff _).2 ⟨le_rfl, fun i i' h => by
    have := congrArg (fun p : P => p 0) h
    exact Fin.ext (by simpa using this), rfl, Nat.one_pos, one_dvd _⟩⟩

/-- **Row R3**, `obligation_Efrima2009Partition_equal_groups_0`, at the model: by Part. -/
theorem Efrima2009Partition_equal_groups_0_at_model :
    Claims.k_grouping.obligation_Efrima2009Partition_equal_groups_0 model_equal_groups
      model_equal_groups_assumptions :=
  ⟨partAlgo, trivial, fun _ => le_of_eq rfl, trivial, trivial, ⟨world2, admits_all _ _⟩,
    fun w _ => part_solves w⟩

/-- **Row R4**, `obligation_optimal_colours_equal_groups`, at the model: Part uses `0` colours; the
lower half `0 ≤ colours` is empty. -/
theorem optimal_colours_equal_groups_at_model :
    Claims.k_grouping.obligation_optimal_colours_equal_groups model_equal_groups
      model_equal_groups_assumptions :=
  ⟨⟨partAlgo, le_of_eq rfl, ⟨world2, admits_all _ _⟩, fun w _ => part_solves w⟩,
    fun _ _ => Nat.zero_le _⟩

end

end MobilityMatters.Survey.KGrouping.EqualGroupsPart
