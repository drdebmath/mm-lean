module

public import MobilityMatters.Assemble.Plane.ProbabilisticGoalChoices
public import MobilityMatters.Survey.KGrouping.Goal
public import MobilityMatters.Survey.KGrouping.RankBlocks
public import MobilityMatters.Plane.SmallestDisk
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public section

/-!
# Randomized partition into `K` equal groups under crashes, SSYNC (hub task #6826)

The two rows of the variant `randomized_ssync` of the family `k-grouping` ask for one oblivious coin
program per `K` that partitions with probability 1. Here this is proved against the adversary that
sees the choices made (`SolvesASc`, `Assemble/Plane/ProbabilisticGoalChoices.lean`), with the start,
the goal and the crash bound of the generated rows (coordinator ruling, 23 Dec 2026, item A).

| Source | Lean name | Status |
|---|---|---|
| [Efrima2009Partition] Prop. 2.18 (p. 1365; model §2.3 p. 1363, §1 p. 1356-1357), over `SolvesASc` | `randomized_partition` | PROVED, by the program `prog (rule K)`, not by the printed algorithm |
| row `obligation_Efrima2009Partition_randomized_ssync_0`, now generated over `SolvesASc` | `Efrima2009Partition_randomized_ssync_0_at_model` in RandomizedSsyncModel.lean | PROVED there, from `randomized_partition` |
| row `obligation_optimal_colours_randomized_ssync`, now generated over `SolvesASc` | `optimal_colours_randomized_ssync_at_model` in RandomizedSsyncModel.lean | PROVED there, from `randomized_partition` |
| at least two groups | `many_groups` | PROVED |
| one group: Go_to_COG ([Efrima2009Partition] §2.1) with crashes | `cog_converges`, `one_group` | PROVED |
| sanity: a failing program; an admitted start and adversary | `idle_fails`, `admitted_start` | PROVED |
| Algorithm Part_Expand as printed (p. 1365; its procedures, p. 1364) | - | NOT FORMALISED |

How the rows are bound: they read neither the model `M` nor its assumptions. The generator states them
with `SolvesASc`, so both follow from `randomized_partition`, for every `M`.

Small cases: `K = 0` forces `n = 0`, where no schedule is fair (every round activates somebody), so
nothing is claimed. `K = 1` is convergence. For `n = K` a block is one
robot; robots with equal coordinates along `ab` are tied then too, and the proof takes any `m > 0`.

## The program: a variant of Part_Expand

`K ≥ 2`, `m = n / K`. If several pairs of points are at the largest distance, a robot at an end of
such a pair draws a coin and jumps away from its partner or stays; the others walk to a nearest such
end. If the farthest pair `a`, `b` is unique, the robots are ordered by their coordinate along `ab`
and cut into blocks of `m`. A class of equal coordinates that straddles a cut is **tied**; its
robots draw a coin and step towards the next class (beyond the end, if they are at `a` or `b`), or stay. An
untied robot goes to the target point of its block on `ab`. The changes to the printed algorithm:

1. one fair coin per robot and round, in place of the probability `1 / |Q|` of Procedure Expand;
2. a jump has length `D`, the largest distance, in place of `D / 100`;
3. an untied block gathers at a clamped point of `ab`, in place of its centre of gravity: the point
   with coordinate `j / (K - 1)` for block `j = 0, …, K - 1`, clamped to the range of the untied
   robots of the block. This is `a` for the first block and `b` for the last one. (The contract
   clamped the midpoint of `ab` and named the two ends separately; the formula covers both.)
4. a tied robot inside goes, if its coin shows `1`, to the point of `ab` half-way in the coordinate
   to the next class, and stays otherwise. Procedure Rand-Tie-Break moves it by a quarter of the gap
   in one of two random directions. (In the contract's rules, but not in its list of deviations.)

## The proof

The ranks and blocks (`lo`, `up`, `Blk`, `Tied`, `blk_card`) are in `RankBlocks.lean`, names unchanged.

* **Positive probability per phase.** A lottery round has an activated robot, not crashed before,
  whose rule reads the coin (`Lot`). It is good if exactly one such robot draws `1`; given the past
  this has probability at least `2⁻ⁿ`. `phi` is `n + 1` without a unique farthest pair, else the
  number of tied robots. A good round without a new crash lowers `phi` (`phi_good`), a round
  without a winner does not raise it (`phi_quiet`).
* **Crashes after the destinations** spoil only the rounds before the last crash. After it, `n + 2`
  good lottery rounds in a row are impossible, but `ae_streak` gives them if there are infinitely
  many lottery rounds. So almost surely there are finitely many.
* **The end** (`ends_quiet`): with no lottery left, every correct robot is untied, the target of a
  block does not change, and every correct robot reaches it. All tied robots are crashed, so a block
  keeps at least `m` less the number of crashed robots.
* **`K = 1`** (`cog_converges`): the sum of the squared distances to the centre of gravity falls by
  a fixed share of `|yᵢ - g|²` at every activation, so activated robots are finally near `g`. The
  robots activated so far stay in a small ball around the centre of gravity of the others (`Near`).

## Source finding

[Efrima2009Partition] p. 1357 calls convergence "the special case Partition(n, 1)", and Prop. 2.18
does not exclude `k = 1`. ARGUED, not proved in Lean: for `k = 1`, `n ≥ 2` Part_Expand (p. 1365)
does not converge. Then `m = n`, so with a unique farthest pair the robots at its two ends fall under
[Point-few] ("At most m robots reside at pi: do not move") for ever, and their distance stays. This
is why `K = 1` uses Go_to_COG.
-/

namespace MobilityMatters.Survey.KGrouping.RandomizedSsyncRows

open Finset
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.CoinRuns

noncomputable section

/-! ## Blocks of a line of robots -/

section Rank
open Classical

variable {n : ℕ}

theorem Blk.not_tied {m : ℕ} {x : Fin n → ℝ} {j : ℕ} {i : Fin n} (h : Blk m x j i) :
    ¬ Tied m x i := by
  rintro ⟨j', h1, h2⟩
  have := lt_of_mul_lt_mul_right (h.1.trans_lt h1) (Nat.zero_le _)
  have := lt_of_mul_lt_mul_right (h2.trans_le h.2) (Nat.zero_le _)
  omega

/-- Blocks are intervals. -/
theorem blk_convex {m : ℕ} {x : Fin n → ℝ} {j : ℕ} {i l r : Fin n} (hi : Blk m x j i)
    (hr : Blk m x j r) (h1 : x i ≤ x l) (h2 : x l ≤ x r) : Blk m x j l :=
  ⟨hi.1.trans (lo_mono h1), (up_mono h2).trans hr.2⟩

/-- The same robot, or two robots of one block. -/
def Sim (m : ℕ) (x : Fin n → ℝ) (i l : Fin n) : Prop := i = l ∨ ∃ j, Blk m x j i ∧ Blk m x j l

theorem Sim.symm {m : ℕ} {x : Fin n → ℝ} {i l : Fin n} (h : Sim m x i l) : Sim m x l i := by
  rcases h with h | ⟨j, h1, h2⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨j, h2, h1⟩

theorem Sim.trans {m : ℕ} {x : Fin n → ℝ} {i l r : Fin n} (h : Sim m x i l) (h' : Sim m x l r) :
    Sim m x i r := by
  rcases h with rfl | ⟨j, h1, h2⟩
  · exact h'
  · rcases h' with rfl | ⟨j', h3, h4⟩
    · exact Or.inr ⟨j, h1, h2⟩
    · obtain rfl := blk_unique h2 h3
      exact Or.inr ⟨j, h1, h4⟩

theorem sim_lt_right {m : ℕ} {x : Fin n → ℝ} {i l l' : Fin n} (h : x i < x l)
    (hn : ¬ Sim m x i l) (hl : Sim m x l l') : x i < x l' := by
  by_contra hc
  rw [not_lt] at hc
  rcases hl with rfl | ⟨j, h1, h2⟩
  · exact absurd h (not_lt.2 hc)
  · exact hn (Or.inr ⟨j, blk_convex h2 h1 hc h.le, h1⟩)

theorem sim_lt_left {m : ℕ} {x : Fin n → ℝ} {i i' l : Fin n} (h : x i < x l)
    (hn : ¬ Sim m x i l) (hi : Sim m x i i') : x i' < x l := by
  by_contra hc
  rw [not_lt] at hc
  rcases hi with rfl | ⟨j, h1, h2⟩
  · exact absurd h (not_lt.2 hc)
  · exact hn (Or.inr ⟨j, h1, blk_convex h1 h2 h.le hc⟩)

/-- Robot `i` **keeps its block**: its new coordinate lies in the old range of its block (of itself,
if it is tied). -/
def Kept (m : ℕ) (x x' : Fin n → ℝ) (i : Fin n) : Prop :=
  ∃ l l', Sim m x i l ∧ Sim m x i l' ∧ x l ≤ x' i ∧ x' i ≤ x l'

theorem Kept.of_eq {m : ℕ} {x x' : Fin n → ℝ} {i : Fin n} (h : x' i = x i) : Kept m x x' i :=
  ⟨i, i, Or.inl rfl, Or.inl rfl, h.ge, h.le⟩

theorem Tied.sim_eq {m : ℕ} {x : Fin n → ℝ} {i l : Fin n} (h : Tied m x i) (hs : Sim m x i l) :
    l = i := by
  rcases hs with h' | ⟨j, h1, -⟩
  · exact h'.symm
  · exact absurd h h1.not_tied

theorem Kept.eq_of_tied {m : ℕ} {x x' : Fin n → ℝ} {i : Fin n} (hk : Kept m x x' i)
    (h : Tied m x i) : x' i = x i := by
  obtain ⟨l, l', h1, h2, h3, h4⟩ := hk
  rw [h.sim_eq h1] at h3
  rw [h.sim_eq h2] at h4
  exact le_antisymm h4 h3

theorem kept_lt {m : ℕ} {x x' : Fin n → ℝ} {i l : Fin n} (hi : Kept m x x' i)
    (hl : Kept m x x' l) (h : x i < x l) (hn : ¬ Sim m x i l) : x' i < x' l := by
  obtain ⟨-, i', -, h1, -, h2⟩ := hi
  obtain ⟨l', -, h3, -, h4, -⟩ := hl
  have h5 := sim_lt_left h hn h1
  have h6 := sim_lt_right h5 (fun hs => hn (h1.trans hs)) h3
  linarith

/-- The strict order of robots of different blocks is kept. -/
def OrderKept (m : ℕ) (x x' : Fin n → ℝ) : Prop :=
  ∀ i l, x i < x l → ¬ Sim m x i l → x' i < x' l

/-- An untied robot stays untied, in the same block. -/
theorem OrderKept.blk {m : ℕ} {x x' : Fin n → ℝ} (h : OrderKept m x x') {j : ℕ} {i : Fin n}
    (hi : Blk m x j i) : Blk m x' j i := by
  have hne : (univ.filter fun l => Blk m x j l).Nonempty := ⟨i, by simp [hi]⟩
  obtain ⟨a, ha, hmin⟩ := exists_min_image _ x hne
  obtain ⟨b, hb, hmax⟩ := exists_max_image _ x hne
  simp only [mem_filter, mem_univ, true_and] at ha hb hmin hmax
  have hns : ∀ l, ¬ Blk m x j l → ¬ Sim m x i l := by
    rintro l hl (rfl | ⟨j', h1, h2⟩)
    · exact hl hi
    · obtain rfl := blk_unique hi h1; exact hl h2
  constructor
  · refine ha.1.trans (card_le_card fun l hl => ?_)
    simp only [mem_filter, mem_univ, true_and] at hl ⊢
    exact h l i (hl.trans_le (hmin i hi))
      fun hs => hns l (fun h' => absurd hl (not_lt.2 (hmin l h'))) hs.symm
  · refine le_trans (card_le_card fun l hl => ?_) hb.2
    simp only [mem_filter, mem_univ, true_and] at hl ⊢
    by_contra hc
    rw [not_le] at hc
    exact absurd (h i l ((hmax i hi).trans_lt hc)
      (hns l fun h' => absurd hc (not_lt.2 (hmax l h')))) (not_lt.2 hl)

theorem OrderKept.tied_of {m : ℕ} (hm : 0 < m) {x x' : Fin n → ℝ} (h : OrderKept m x x')
    {i : Fin n} (hi : Tied m x' i) : Tied m x i := by
  rcases tied_or_blk hm x i with h1 | ⟨j, h1⟩
  · exact h1
  · exact absurd hi (h.blk h1).not_tied

/-- If every robot keeps its block, the blocks are the same. -/
theorem blk_iff_of_kept {m : ℕ} (hm : 0 < m) {x x' : Fin n → ℝ} (h : ∀ i, Kept m x x' i) (j : ℕ)
    (i : Fin n) : Blk m x' j i ↔ Blk m x j i := by
  have ho : OrderKept m x x' := fun a b hab hs => kept_lt (h a) (h b) hab hs
  refine ⟨fun h' => ?_, ho.blk⟩
  rcases tied_or_blk hm x i with ht | ⟨j', h1⟩
  · exfalso
    have key : ∀ l, (x' l < x' i ↔ x l < x i) ∧ (x' l ≤ x' i ↔ x l ≤ x i) := by
      intro l
      by_cases hli : l = i
      · subst hli; simp
      have hs : ¬ Sim m x i l := fun hs => hli (ht.sim_eq hs)
      rcases lt_trichotomy (x l) (x i) with h1 | h1 | h1
      · have := ho l i h1 fun q => hs q.symm
        exact ⟨iff_of_true this h1, iff_of_true this.le h1.le⟩
      · have hl : Tied m x l := by simpa [Tied, lo, up, h1] using ht
        have e1 := (h l).eq_of_tied hl
        have e2 := (h i).eq_of_tied ht
        rw [e1, e2, h1]; simp
      · have := ho i l h1 hs
        exact ⟨iff_of_false this.asymm h1.asymm, iff_of_false this.not_ge h1.not_ge⟩
    refine h'.not_tied ?_
    have e1 : lo x' i = lo x i := by exact congrArg card (filter_congr fun l _ => (key l).1)
    have e2 : up x' i = up x i := by exact congrArg card (filter_congr fun l _ => (key l).2)
    unfold Tied; rw [e1, e2]; exact ht
  · obtain rfl := blk_unique (ho.blk h1) h'
    exact h1

/-- **A tied robot leaves its class to the right**, not further than the next class; everybody else
keeps the block. Then the order between blocks is kept and that robot is untied. -/
theorem good_order {m : ℕ} {x x' : Fin n → ℝ} {i₀ : Fin n} (ht : Tied m x i₀)
    (h0 : x i₀ < x' i₀) (h1 : ∀ l, x i₀ < x l → x' i₀ < x l)
    (hk : ∀ i, i ≠ i₀ → Kept m x x' i) : OrderKept m x x' ∧ ¬ Tied m x' i₀ := by
  have hlt : ∀ l, x l < x i₀ → x' l < x' i₀ := by
    intro l hl
    obtain ⟨-, l', -, h2, -, h3⟩ := hk l (fun e => by simp [e] at hl)
    have := sim_lt_left hl (fun hs => by
      have := ht.sim_eq hs.symm; subst this; exact lt_irrefl _ hl) h2
    linarith
  have hgt : ∀ l, x i₀ < x l → x' i₀ < x' l := by
    intro l hl
    obtain ⟨l', -, h2, -, h3, -⟩ := hk l (fun e => by simp [e] at hl)
    have := sim_lt_right hl (fun hs => by
      have := ht.sim_eq hs; subst this; exact lt_irrefl _ hl) h2
    exact (h1 _ this).trans_le h3
  refine ⟨fun i l hil hs => ?_, ?_⟩
  · by_cases hi : i = i₀
    · subst hi; exact hgt l hil
    by_cases hl : l = i₀
    · subst hl; exact hlt i hil
    exact kept_lt (hk i hi) (hk l hl) hil hs
  · rintro ⟨j, h2, h3⟩
    have : up x' i₀ ≤ lo x' i₀ + 1 := by
      refine (card_le_card (t := insert i₀ (univ.filter fun l => x' l < x' i₀)) fun l hl => ?_).trans
        (card_insert_le _ _)
      simp only [mem_filter, mem_univ, true_and, mem_insert] at hl ⊢
      by_cases hli : l = i₀
      · exact Or.inl hli
      right
      rcases lt_trichotomy (x l) (x i₀) with h4 | h4 | h4
      · exact hlt l h4
      · have hl' : Tied m x l := by simpa [Tied, lo, up, h4] using ht
        rw [(hk l hli).eq_of_tied hl', h4]; exact h0
      · exact absurd (hgt l h4) (not_lt.2 hl)
    omega

/-- Blocks depend only on the order. -/
theorem lo_up_congr {n' : ℕ} {x : Fin n → ℝ} {y : Fin n' → ℝ} (e : Fin n' ≃ Fin n)
    (h : ∀ i l, y i < y l ↔ x (e i) < x (e l)) (i : Fin n') :
    lo y i = lo x (e i) ∧ up y i = up x (e i) := by
  have h' : ∀ i l, y i ≤ y l ↔ x (e i) ≤ x (e l) := fun i l => by
    rw [← not_lt, h, not_lt]
  constructor
  · refine card_equiv e fun l => ?_
    simp [h]
  · refine card_equiv e fun l => ?_
    simp [h']

/-- Reversing the line. -/
theorem lo_up_reverse {x y : Fin n → ℝ} (h : ∀ i, y i = 1 - x i) (i : Fin n) :
    lo y i + up x i = n ∧ up y i + lo x i = n := by
  constructor
  · have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun l => x l ≤ x i)
    simp only [card_univ, Fintype.card_fin, not_le] at this
    rw [add_comm]; refine Eq.trans ?_ this
    unfold up lo; congr 2; ext l; simp only [mem_filter, mem_univ, true_and, h]
    constructor <;> intro q <;> linarith
  · have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun l => x l < x i)
    simp only [card_univ, Fintype.card_fin, not_lt] at this
    rw [add_comm]; refine Eq.trans ?_ this
    unfold up lo; congr 2; ext l; simp only [mem_filter, mem_univ, true_and, h]
    constructor <;> intro q <;> linarith

theorem blk_lt {K m : ℕ} (hn : n = K * m) {x : Fin n → ℝ} {j : ℕ} {i : Fin n}
    (h : Blk m x j i) : j < K := by
  have h1 : j * m < K * m := h.1.trans_lt ((lo_lt_up x i).trans_le ((up_le x i).trans hn.le))
  exact lt_of_mul_lt_mul_right h1 (Nat.zero_le _)

theorem blk_reverse {K m : ℕ} (hn : n = K * m) {x y : Fin n → ℝ} (h : ∀ i, y i = 1 - x i)
    {j : ℕ} {i : Fin n} (hi : Blk m x j i) : Blk m y (K - 1 - j) i := by
  obtain ⟨h1, h2⟩ := lo_up_reverse h i
  have hj := blk_lt hn hi
  obtain ⟨r, rfl⟩ : ∃ r, K = j + 1 + r := ⟨K - (j + 1), by omega⟩
  have e : j + 1 + r - 1 - j = r := by omega
  rw [e]
  obtain ⟨h3, h4⟩ := hi
  have e2 : (j + 1 + r) * m = (j + 1) * m + r * m := by ring
  have e3 : (j + 1 + r) * m = j * m + (r + 1) * m := by ring
  constructor <;> omega

theorem tied_reverse {K m : ℕ} (hn : n = K * m) {x y : Fin n → ℝ} (h : ∀ i, y i = 1 - x i)
    {i : Fin n} (hi : Tied m x i) : Tied m y i := by
  obtain ⟨h1, h2⟩ := lo_up_reverse h i
  obtain ⟨j, h3, h4⟩ := hi
  have hj : j < K := lt_of_mul_lt_mul_right
    (h4.trans_le ((up_le x i).trans hn.le)) (Nat.zero_le _)
  obtain ⟨r, rfl⟩ : ∃ r, K = j + r := ⟨K - j, by omega⟩
  have e2 : (j + r) * m = j * m + r * m := by ring
  exact ⟨r, by omega, by omega⟩

/-- **The target coordinate of block `j`**: the point `j / (K - 1)` clamped to the range of the
untied robots of the block. -/
def Tg (K m : ℕ) (x : Fin n → ℝ) (j : ℕ) (τ : ℝ) : Prop :=
  (∃ l, Blk m x j l ∧ x l ≤ τ) ∧ (∃ l, Blk m x j l ∧ τ ≤ x l) ∧
  ((j : ℝ) / (K - 1) < τ → ∀ l, Blk m x j l → τ ≤ x l) ∧
  (τ < (j : ℝ) / (K - 1) → ∀ l, Blk m x j l → x l ≤ τ)

theorem tg_unique {K m : ℕ} {x : Fin n → ℝ} {j : ℕ} {τ τ' : ℝ} (h : Tg K m x j τ)
    (h' : Tg K m x j τ') : τ = τ' := by
  have key : ∀ {τ τ' : ℝ}, Tg K m x j τ → Tg K m x j τ' → ¬ τ < τ' := by
    rintro τ τ' ⟨⟨l, hl, h1⟩, -, -, h2⟩ ⟨-, ⟨l', hl', h3⟩, h4, -⟩ hlt
    by_cases he : (j : ℝ) / (K - 1) < τ'
    · have := h4 he l hl; linarith
    · have := h2 (hlt.trans_le (not_lt.1 he)) l' hl'; linarith
  exact le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))

theorem tg_exists (K : ℕ) {m : ℕ} {x : Fin n → ℝ} {j : ℕ} {i : Fin n} (hi : Blk m x j i) :
    ∃ τ, Tg K m x j τ := by
  have hne : (univ.filter fun l => Blk m x j l).Nonempty := ⟨i, by simp [hi]⟩
  obtain ⟨a, ha, hmin⟩ := exists_min_image _ x hne
  obtain ⟨b, hb, hmax⟩ := exists_max_image _ x hne
  simp only [mem_filter, mem_univ, true_and] at ha hb hmin hmax
  rcases le_total (x b) ((j : ℝ) / (K - 1)) with h | h
  · exact ⟨x b, ⟨b, hb, le_rfl⟩, ⟨b, hb, le_rfl⟩, fun h' => absurd h (not_le.2 h'), fun _ => hmax⟩
  rcases le_total ((j : ℝ) / (K - 1)) (x a) with h' | h'
  · exact ⟨x a, ⟨a, ha, le_rfl⟩, ⟨a, ha, le_rfl⟩, fun _ => hmin,
      fun h'' => absurd h' (not_le.2 h'')⟩
  · exact ⟨_, ⟨a, ha, h'⟩, ⟨b, hb, h⟩, fun h'' => absurd h'' (lt_irrefl _),
      fun h'' => absurd h'' (lt_irrefl _)⟩

theorem tg_congr {n' K m : ℕ} {x : Fin n → ℝ} {y : Fin n' → ℝ} (e : Fin n' ≃ Fin n)
    (h : ∀ i, y i = x (e i)) {j : ℕ} {τ : ℝ} (ht : Tg K m x j τ) : Tg K m y j τ := by
  have hb : ∀ l, Blk m y j l ↔ Blk m x j (e l) := fun l => by
    have := lo_up_congr (x := x) (y := y) e (fun i l => by rw [h, h]) l
    unfold Blk; rw [this.1, this.2]
  obtain ⟨⟨l, h1, h2⟩, ⟨l', h3, h4⟩, h5, h6⟩ := ht
  refine ⟨⟨e.symm l, ?_, ?_⟩, ⟨e.symm l', ?_, ?_⟩, fun q r hr => ?_, fun q r hr => ?_⟩
  · rw [hb]; simpa using h1
  · rw [h]; simpa using h2
  · rw [hb]; simpa using h3
  · rw [h]; simpa using h4
  · rw [h]; exact h5 q _ ((hb r).1 hr)
  · rw [h]; exact h6 q _ ((hb r).1 hr)

theorem tg_reverse {K m : ℕ} (hK : 2 ≤ K) (hn : n = K * m) {x y : Fin n → ℝ}
    (h : ∀ i, y i = 1 - x i) {j : ℕ} {τ : ℝ} (ht : Tg K m x j τ) :
    Tg K m y (K - 1 - j) (1 - τ) := by
  obtain ⟨⟨l, h1, h2⟩, ⟨l', h3, h4⟩, h5, h6⟩ := ht
  have hj := blk_lt hn h1
  have hx : ∀ i, x i = 1 - y i := fun i => by rw [h]; ring
  have hb : ∀ r, Blk m y (K - 1 - j) r → Blk m x j r := fun r hr => by
    have := blk_reverse hn hx hr
    rwa [show K - 1 - (K - 1 - j) = j by omega] at this
  have he : ((K - 1 - j : ℕ) : ℝ) / (K - 1) = 1 - (j : ℝ) / (K - 1) := by
    have hK' : (K : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    field_simp
    push_cast; ring
  refine ⟨⟨l', blk_reverse hn h h3, by rw [h]; linarith⟩, ⟨l, blk_reverse hn h h1, by
    rw [h]; linarith⟩, fun q r hr => ?_, fun q r hr => ?_⟩
  · rw [he] at q; have := h6 (by linarith) r (hb r hr); rw [h]; linarith
  · rw [he] at q; have := h5 (by linarith) r (hb r hr); rw [h]; linarith

/-- The first class: its block, if it is untied, has the target `0`. -/
theorem tg_first {K m : ℕ} (hm : 0 < m) {x : Fin n → ℝ} (h0 : ∀ l, 0 ≤ x l) {i : Fin n}
    (hi : x i = 0) {j : ℕ} (hb : Blk m x j i) {τ : ℝ} (ht : Tg K m x j τ) : τ = 0 := by
  have hlo : lo x i = 0 := by
    unfold lo; rw [card_eq_zero, filter_eq_empty_iff]
    intro l _; rw [hi]; exact not_lt.2 (h0 l)
  have hj : j = 0 := by
    have := hb.1; rw [hlo] at this
    rcases Nat.eq_zero_or_pos j with h | h
    · exact h
    · exact absurd this (not_le.2 (Nat.mul_pos h hm))
  subst hj
  obtain ⟨⟨l, -, h2⟩, -, h5, -⟩ := ht
  have h3 : 0 ≤ τ := (h0 l).trans h2
  rcases h3.eq_or_lt with h4 | h4
  · exact h4.symm
  · have := h5 (by simpa using h4) i hb
    linarith

/-- The target of a block is the same after its robots moved towards it. -/
theorem tg_keep {K m : ℕ} (hm : 0 < m) {x x' : Fin n → ℝ} (hk : ∀ i, Kept m x x' i) {j : ℕ}
    {τ : ℝ} (ht : Tg K m x j τ)
    (hmv : ∀ l, Blk m x j l → ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ x' l = (1 - s) * x l + s * τ) :
    Tg K m x' j τ := by
  have hle : ∀ l, Blk m x j l → x l ≤ τ → x' l ≤ τ := fun l hl h => by
    obtain ⟨s, h0, h1, e⟩ := hmv l hl; rw [e]; nlinarith
  have hge : ∀ l, Blk m x j l → τ ≤ x l → τ ≤ x' l := fun l hl h => by
    obtain ⟨s, h0, h1, e⟩ := hmv l hl; rw [e]; nlinarith
  obtain ⟨⟨l, h1, h2⟩, ⟨l', h3, h4⟩, h5, h6⟩ := ht
  have hb := fun r => blk_iff_of_kept hm hk j r
  exact ⟨⟨l, (hb l).2 h1, hle l h1 h2⟩, ⟨l', (hb l').2 h3, hge l' h3 h4⟩,
    fun q r hr => hge r ((hb r).1 hr) (h5 q r ((hb r).1 hr)),
    fun q r hr => hle r ((hb r).1 hr) (h6 q r ((hb r).1 hr))⟩

end Rank

/-! ## Points of the plane -/

section Geometry
open Classical

theorem dsq (p q : P) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- The point `(1 - s) p + s q`. -/
abbrev lm (p q : P) (s : ℝ) : P := AffineMap.lineMap p q s

theorem lm_coord (p q : P) (s : ℝ) (r : Fin 2) : lm p q s r = p r + s * (q r - p r) := by
  simp [lm, AffineMap.lineMap_apply]; ring

theorem pt_ext {x y : P} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext r; fin_cases r
  · exact h0
  · exact h1

/-- The coordinate of `q` along `ab`: `0` at `a`, `1` at `b`. -/
def coord (a b q : P) : ℝ := (dist q a ^ 2 + dist a b ^ 2 - dist q b ^ 2) / (2 * dist a b ^ 2)

theorem coord_eq (a b q : P) : coord a b q =
    ((q 0 - a 0) * (b 0 - a 0) + (q 1 - a 1) * (b 1 - a 1)) / dist a b ^ 2 := by
  unfold coord
  rw [show dist q a ^ 2 + dist a b ^ 2 - dist q b ^ 2 =
    2 * ((q 0 - a 0) * (b 0 - a 0) + (q 1 - a 1) * (b 1 - a 1)) by
      rw [dsq, dsq, dsq]; ring, mul_div_mul_left _ _ two_ne_zero]

theorem dsq_pos {a b : P} (h : a ≠ b) : 0 < dist a b ^ 2 := pow_pos (dist_pos.2 h) 2

theorem coord_left (a b : P) : coord a b a = 0 := by simp [coord]

theorem coord_right {a b : P} (h : a ≠ b) : coord a b b = 1 := by
  have := (dist_pos.2 h).ne'
  unfold coord; rw [dist_comm b a, dist_self]; field_simp; ring

theorem coord_swap {a b : P} (h : a ≠ b) (q : P) : coord b a q = 1 - coord a b q := by
  have := (dist_pos.2 h).ne'
  unfold coord; rw [dist_comm b a]; field_simp; ring

theorem coord_lm (a b p q : P) (s : ℝ) :
    coord a b (lm p q s) = (1 - s) * coord a b p + s * coord a b q := by
  rw [coord_eq, coord_eq, coord_eq, lm_coord, lm_coord]; ring

theorem coord_lm_self {a b : P} (h : a ≠ b) (s : ℝ) : coord a b (lm a b s) = s := by
  rw [coord_lm, coord_left, coord_right h]; ring

theorem coord_range {a b q : P} (h : a ≠ b) (ha : dist q a ≤ dist a b)
    (hb : dist q b ≤ dist a b) : 0 ≤ coord a b q ∧ coord a b q ≤ 1 := by
  have h0 := dsq_pos h
  have h1 := pow_le_pow_left₀ dist_nonneg ha 2
  have h2 := pow_le_pow_left₀ dist_nonneg hb 2
  have h3 := sq_nonneg (dist q a)
  have h4 := sq_nonneg (dist q b)
  unfold coord
  exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

theorem coord_zero {a b q : P} (h : a ≠ b) (hb : dist q b ≤ dist a b) (h0 : coord a b q = 0) :
    q = a := by
  have h1 := dsq_pos h
  have h2 := pow_le_pow_left₀ dist_nonneg hb 2
  unfold coord at h0
  rw [div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · have : dist q a ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · linarith

theorem coord_one {a b q : P} (h : a ≠ b) (ha : dist q a ≤ dist a b) (h0 : coord a b q = 1) :
    q = b := by
  refine coord_zero h.symm (by rwa [dist_comm b a]) ?_
  rw [coord_swap h, h0]; ring

/-- Lengthening the segment `ab` scales the coordinate. -/
theorem coord_scale {a b : P} (q : P) {r : ℝ} (hr : r ≠ 0) :
    coord a b q = r * coord a (lm a b r) q := by
  by_cases h : a = b
  · subst h; simp [coord, lm]
  have h1 := (dsq_pos h).ne'
  have h2 : dist a (lm a b r) ^ 2 = r ^ 2 * dist a b ^ 2 := by
    rw [dsq, dsq, lm_coord, lm_coord]; ring
  rw [coord_eq, coord_eq, h2, lm_coord, lm_coord]
  field_simp
  ring

theorem hull_dist {S : Set P} {D : ℝ} (hS : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ D) {p q : P}
    (hp : p ∈ convexHull ℝ S) (hq : q ∈ convexHull ℝ S) : dist p q ≤ D := by
  obtain ⟨x, hx, y, hy, h⟩ := convexHull_exists_dist_ge2 hp hq
  exact h.trans (hS x hx y hy)

/-- Two points of the hull at the largest distance are points of the set. -/
theorem hull_extreme {S : Set P} {D : ℝ} (hS : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ D) (hD : 0 < D)
    {p q : P} (hp : p ∈ convexHull ℝ S) (hq : q ∈ convexHull ℝ S) (h : dist p q = D) : p ∈ S := by
  apply extremePoints_convexHull_subset (𝕜 := ℝ)
  rw [mem_extremePoints_iff_left]
  refine ⟨hp, fun x hx y hy hpxy => ?_⟩
  by_contra hne
  have hxy : x ≠ y := by
    rintro rfl
    rw [openSegment_same] at hpxy
    exact hne hpxy.symm
  have h1 := (strictConvex_closedBall ℝ q D).openSegment_subset
    (Metric.mem_closedBall.2 (hull_dist hS hx hq)) (Metric.mem_closedBall.2 (hull_dist hS hy hq))
    hxy hpxy
  rw [interior_closedBall q hD.ne', Metric.mem_ball] at h1
  linarith

/-- A point that jumped away from `a` beyond `b` has `a` as its only farthest point. -/
theorem far_unique {a b y : P} (h : dist y b ≤ dist a b) {s : ℝ} (hs : 0 < s) :
    dist y (lm a b (1 + s)) ≤ (1 + s) * dist a b ∧
      (dist y (lm a b (1 + s)) = (1 + s) * dist a b → y = a) := by
  have h2 := pow_le_pow_left₀ dist_nonneg h 2
  have h3 := sq_nonneg (dist y a)
  have h0 : 0 ≤ (1 + s) * dist a b := by positivity
  set B := (y 0 - b 0) * (b 0 - a 0) + (y 1 - b 1) * (b 1 - a 1) + dist a b ^ 2 with hB
  have e1 : dist y (lm a b (1 + s)) ^ 2 =
      ((1 + s) * dist a b) ^ 2 + (dist y b ^ 2 - dist a b ^ 2) - 2 * s * B := by
    rw [hB, mul_pow, dsq, dsq a b, dsq y b, lm_coord, lm_coord]; ring
  have e2 : dist y a ^ 2 = (dist y b ^ 2 - dist a b ^ 2) + 2 * B := by
    rw [hB, dsq, dsq a b, dsq y b]; ring
  have hB0 : 0 ≤ B := by linarith
  have hsB : 0 ≤ s * B := mul_nonneg hs.le hB0
  refine ⟨le_of_sq_le_sq (by linarith) h0, fun he => ?_⟩
  rw [he] at e1
  have h5 : s * B = 0 := by linarith
  have h6 : B = 0 := (mul_eq_zero.1 h5).resolve_left hs.ne'
  have : dist y a ^ 2 = 0 := le_antisymm (by linarith) h3
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-! ## Farthest pairs -/

variable {n : ℕ}

/-- `p`, `q` are occupied and at the largest distance of the configuration. -/
def Diam (c : Fin n → P) (p q : P) : Prop :=
  (∃ i, c i = p) ∧ (∃ i, c i = q) ∧ ∀ i l, dist (c i) (c l) ≤ dist p q

/-- `a`, `b` is the only farthest pair. -/
def Uniq (c : Fin n → P) (a b : P) : Prop :=
  Diam c a b ∧ ∀ p q, Diam c p q → (p = a ∧ q = b) ∨ (p = b ∧ q = a)

/-- Not all robots are on one point. -/
def Spread (c : Fin n → P) : Prop := ∃ i l, c i ≠ c l

theorem Diam.symm {c : Fin n → P} {p q : P} (h : Diam c p q) : Diam c q p :=
  ⟨h.2.1, h.1, fun i l => by rw [dist_comm q p]; exact h.2.2 i l⟩

theorem Uniq.symm {c : Fin n → P} {a b : P} (h : Uniq c a b) : Uniq c b a :=
  ⟨h.1.symm, fun p q hpq => (h.2 p q hpq).symm⟩

theorem Diam.pos {c : Fin n → P} (hc : Spread c) {p q : P} (h : Diam c p q) : 0 < dist p q := by
  obtain ⟨i, l, hil⟩ := hc
  exact (dist_pos.2 hil).trans_le (h.2.2 i l)

theorem Diam.ne {c : Fin n → P} (hc : Spread c) {p q : P} (h : Diam c p q) : p ≠ q :=
  dist_pos.1 (h.pos hc)

theorem Diam.dist_eq {c : Fin n → P} {p q p' q' : P} (h : Diam c p q) (h' : Diam c p' q') :
    dist p q = dist p' q' := by
  obtain ⟨⟨i, rfl⟩, ⟨l, rfl⟩, h1⟩ := h
  obtain ⟨⟨i', rfl⟩, ⟨l', rfl⟩, h2⟩ := h'
  exact le_antisymm (h2 i l) (h1 i' l')

theorem exists_diam (c : Fin n → P) (i₀ : Fin n) : ∃ p q, Diam c p q := by
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n × Fin n))
    (fun x => dist (c x.1) (c x.2)) ⟨(i₀, i₀), Finset.mem_univ _⟩
  exact ⟨_, _, ⟨x.1, rfl⟩, ⟨x.2, rfl⟩, fun i l => hx (i, l) (Finset.mem_univ _)⟩

theorem Diam.range {c : Fin n → P} {p q : P} (h : Diam c p q) :
    ∀ x ∈ Set.range c, ∀ y ∈ Set.range c, dist x y ≤ dist p q := by
  rintro _ ⟨i, rfl⟩ _ ⟨l, rfl⟩; exact h.2.2 i l

theorem mem_hull (c : Fin n → P) (i : Fin n) : c i ∈ convexHull ℝ (Set.range c) :=
  subset_convexHull ℝ _ ⟨i, rfl⟩

theorem lm_hull {S : Set P} {p q : P} (hp : p ∈ convexHull ℝ S) (hq : q ∈ convexHull ℝ S) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) : lm p q s ∈ convexHull ℝ S :=
  (convex_convexHull ℝ S).lineMap_mem hp hq ⟨h0, h1⟩

/-- Moves inside the hull that leave the pair `p`, `q` occupied do not create farthest pairs. -/
theorem diam_of_hull {c c' : Fin n → P} (hc : Spread c)
    (hh : ∀ i, c' i ∈ convexHull ℝ (Set.range c)) {p q : P} (h : Diam c p q)
    (hp : ∃ i, c' i = p) (hq : ∃ i, c' i = q) :
    Diam c' p q ∧ ∀ p' q', Diam c' p' q' → Diam c p' q' := by
  have h1 : Diam c' p q := ⟨hp, hq, fun i l => hull_dist h.range (hh i) (hh l)⟩
  refine ⟨h1, fun p' q' h' => ?_⟩
  have h2 := h'.dist_eq h1
  obtain ⟨⟨i, rfl⟩, ⟨l, rfl⟩, h3⟩ := h'
  refine ⟨hull_extreme h.range (h.pos hc) (hh i) (hh l) h2,
    hull_extreme h.range (h.pos hc) (hh l) (hh i) (by rw [dist_comm]; exact h2), ?_⟩
  rw [h2]; exact h.2.2

theorem uniq_of_hull {c c' : Fin n → P} (hc : Spread c)
    (hh : ∀ i, c' i ∈ convexHull ℝ (Set.range c)) {a b : P} (h : Uniq c a b)
    (ha : ∃ i, c' i = a) (hb : ∃ i, c' i = b) : Uniq c' a b :=
  have h1 := diam_of_hull hc hh h.1 ha hb
  ⟨h1.1, fun p q hpq => h.2 p q (h1.2 p q hpq)⟩

/-- **One robot jumps beyond `b`, away from `a`**: the farthest pair is unique afterwards. -/
theorem uniq_of_jump {c c' : Fin n → P} (hc : Spread c) {a b : P} (h : Diam c a b) {i₀ : Fin n}
    {s : ℝ} (hs : 0 < s) (hj : c' i₀ = lm a b (1 + s))
    (hh : ∀ i, i ≠ i₀ → c' i ∈ convexHull ℝ (Set.range c)) (ha : ∃ i, c' i = a) :
    Uniq c' a (c' i₀) := by
  have hD := h.pos hc
  have hb : b ∈ convexHull ℝ (Set.range c) := subset_convexHull ℝ _ h.2.1
  have hlen : dist a (c' i₀) = (1 + s) * dist a b := by
    rw [hj, lm, dist_left_lineMap, Real.norm_of_nonneg (by linarith)]
  have hfar := fun i (hi : i ≠ i₀) => far_unique (hull_dist h.range (hh i hi) hb) hs
  have hlt : dist a b < (1 + s) * dist a b := by nlinarith
  have hall : ∀ i l, dist (c' i) (c' l) ≤ (1 + s) * dist a b := by
    intro i l
    by_cases hi : i = i₀
    · by_cases hl : l = i₀
      · rw [hi, hl, dist_self]; positivity
      · rw [hi, dist_comm, hj]; exact (hfar l hl).1
    · by_cases hl : l = i₀
      · rw [hl, hj]; exact (hfar i hi).1
      · exact (hull_dist h.range (hh i hi) (hh l hl)).trans hlt.le
  have h1 : Diam c' a (c' i₀) := ⟨ha, ⟨i₀, rfl⟩, by rw [hlen]; exact hall⟩
  refine ⟨h1, fun p q hpq => ?_⟩
  have h2 := (hpq.dist_eq h1).trans hlen
  obtain ⟨⟨i, rfl⟩, ⟨l, rfl⟩, -⟩ := hpq
  by_cases hi : i = i₀
  · by_cases hl : l = i₀
    · rw [hi, hl, dist_self] at h2; linarith [mul_pos (by linarith : 0 < 1 + s) hD]
    · right
      refine ⟨by rw [hi], (hfar l hl).2 ?_⟩
      rw [← hj, dist_comm, ← hi]; exact h2
  · by_cases hl : l = i₀
    · left
      refine ⟨(hfar i hi).2 ?_, by rw [hl]⟩
      rw [← hj, ← hl]; exact h2
    · have := hull_dist h.range (hh i hi) (hh l hl)
      linarith

/-! ## The rule for at least two groups -/

/-- The coordinates of the robots along `ab`. -/
def cx (c : Fin n → P) (a b : P) : Fin n → ℝ := fun i => coord a b (c i)

/-- **The rule** (a variant of Part_Expand, [Efrima2009Partition] p. 1364-1365): `z` is a destination of
robot `i` in the configuration `c` when its coin shows `β`.  `K` groups of `m` robots. -/
def Dest (K m : ℕ) (c : Fin n → P) (i : Fin n) (β : Bool) (z : P) : Prop :=
  (∃ a b, Uniq c a b ∧
    ((Tied m (cx c a b) i ∧ c i = b ∧ z = if β then lm a b 2 else c i) ∨
     (Tied m (cx c a b) i ∧ c i ≠ a ∧ c i ≠ b ∧ ∃ l, cx c a b i < cx c a b l ∧
        (∀ r, cx c a b i < cx c a b r → cx c a b l ≤ cx c a b r) ∧
        z = if β then lm a b ((cx c a b i + cx c a b l) / 2) else c i) ∨
     (∃ j τ, Blk m (cx c a b) j i ∧ Tg K m (cx c a b) j τ ∧ z = lm a b τ))) ∨
  ((¬ ∃ a b, Uniq c a b) ∧
    ((∃ q, Diam c (c i) q ∧ z = if β then lm q (c i) 2 else c i) ∨
     ((¬ ∃ q, Diam c (c i) q) ∧ (∃ q, Diam c z q) ∧
        ∀ r q, Diam c r q → dist (c i) z ≤ dist (c i) r)))

/-- Robot `i` draws a **lottery**: its rule reads the coin. -/
def Lot (m : ℕ) (c : Fin n → P) (i : Fin n) : Prop :=
  (∃ a b, Uniq c a b ∧ Tied m (cx c a b) i) ∨ ((¬ ∃ a b, Uniq c a b) ∧ ∃ q, Diam c (c i) q)

/-- The number of robots that still have to win a lottery. -/
def phi (m : ℕ) (c : Fin n → P) : ℕ :=
  if ∃ a b, Uniq c a b then (Finset.univ.filter fun i => Lot m c i).card else n + 1

/-- A non-rigid move from `p` towards `z`, with minimal step `1`, that ends in `p'`. -/
def Mv (p z p' : P) : Prop :=
  ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ p' = lm p z s ∧ (s = 1 ∨ 1 ≤ s * dist p z)

/-- One round of the rule `R` with the active set `act` and the coins `β`. -/
def StepRel (R : Fin n → Bool → P → Prop) (act : Set (Fin n)) (β : Fin n → Bool)
    (c c' : Fin n → P) : Prop :=
  ∀ i, (i ∉ act → c' i = c i) ∧ (i ∈ act → ∃ z, R i (β i) z ∧ Mv (c i) z (c' i))

section Unique

variable {K m : ℕ} {c c' : Fin n → P} {a b : P}

theorem cx_swap (hab : a ≠ b) (i : Fin n) : cx c b a i = 1 - cx c a b i := coord_swap hab _

theorem cx_range (hab : a ≠ b) (h : Diam c a b) (i : Fin n) :
    0 ≤ cx c a b i ∧ cx c a b i ≤ 1 := by
  obtain ⟨⟨r, hr⟩, ⟨l, hl⟩, h1⟩ := h
  exact coord_range hab (by have := h1 i r; rwa [hr] at this) (by have := h1 i l; rwa [hl] at this)

theorem lot_iff (hn : n = K * m) (hab : a ≠ b) (hU : Uniq c a b) (i : Fin n) :
    Lot m c i ↔ Tied m (cx c a b) i := by
  constructor
  · rintro (⟨a', b', hU', ht⟩ | ⟨h, -⟩)
    · rcases hU.2 a' b' hU'.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ht
      · exact tied_reverse hn (fun i => cx_swap hab.symm i) ht
    · exact absurd ⟨a, b, hU⟩ h
  · exact fun h => Or.inl ⟨a, b, hU, h⟩

theorem tg_range (hab : a ≠ b) (h : Diam c a b) {j : ℕ} {τ : ℝ} (ht : Tg K m (cx c a b) j τ) :
    0 ≤ τ ∧ τ ≤ 1 := by
  obtain ⟨⟨l, -, h1⟩, ⟨l', -, h2⟩, -⟩ := ht
  exact ⟨(cx_range hab h l).1.trans h1, h2.trans (cx_range hab h l').2⟩

/-- The target of the last block is the end `b`. -/
theorem tg_last (hK : 2 ≤ K) (hm : 0 < m) (hn : n = K * m) (hab : a ≠ b) (h : Diam c a b)
    {i : Fin n} (hi : c i = b) {j : ℕ} (hb : Blk m (cx c a b) j i) {τ : ℝ}
    (ht : Tg K m (cx c a b) j τ) : τ = 1 := by
  have h1 := tg_reverse hK hn (fun i => cx_swap (c := c) hab i) ht
  have h2 := blk_reverse hn (fun i => cx_swap (c := c) hab i) hb
  have h3 := tg_first hm (fun l => (cx_range hab.symm h.symm l).1) (i := i)
    (by unfold cx; rw [hi, coord_left]) h2 h1
  linarith

/-- The rule with a unique farthest pair, read along any orientation `ab` of it. -/
theorem dest_uniq (hK : 2 ≤ K) (hn : n = K * m) (hab : a ≠ b) (hU : Uniq c a b) {i : Fin n}
    {β : Bool} {z : P} (hz : Dest K m c i β z) :
    (∃ j τ, Blk m (cx c a b) j i ∧ Tg K m (cx c a b) j τ ∧ z = lm a b τ) ∨
    (Tied m (cx c a b) i ∧ (β = false → z = c i) ∧ (c i = b → β = true → z = lm a b 2)) := by
  rcases hz with ⟨a', b', hU', h⟩ | ⟨h, -⟩
  · rcases hU.2 a' b' hU'.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, -, h2, l, -, -, h3⟩ | h
      · exact Or.inr ⟨h1, fun e => by simp [h3, e], fun _ e => by simp [h3, e]⟩
      · exact Or.inr ⟨h1, fun e => by simp [h3, e], fun e => absurd e h2⟩
      · exact Or.inl h
    · have hr := fun i => cx_swap (c := c) hab.symm i
      rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, -, l, -, -, h3⟩ | ⟨j, τ, h1, h2, h3⟩
      · exact Or.inr ⟨tied_reverse hn hr h1, fun e => by simp [h3, e],
          fun e => absurd (h2.symm.trans e) hab⟩
      · exact Or.inr ⟨tied_reverse hn hr h1, fun e => by simp [h3, e], fun e => absurd e h2⟩
      · refine Or.inl ⟨_, _, blk_reverse hn hr h1, tg_reverse hK hn hr h2, ?_⟩
        rw [h3, lm, lm, AffineMap.lineMap_apply_one_sub]
  · exact absurd ⟨a, b, hU⟩ h

/-- What a robot that does not win a lottery does. -/
theorem calm_uniq (hK : 2 ≤ K) (hn : n = K * m) (hab : a ≠ b) (hU : Uniq c a b)
    {act : Set (Fin n)} {β : Fin n → Bool} (hs : StepRel (Dest K m c) act β c c') {i : Fin n}
    (hq : i ∈ act → Lot m c i → β i = false) :
    (c' i = c i ∧ (i ∈ act → Lot m c i)) ∨ ∃ j τ, Blk m (cx c a b) j i ∧ Tg K m (cx c a b) j τ ∧
      Mv (c i) (lm a b τ) (c' i) := by
  by_cases hi : i ∈ act
  · obtain ⟨z, hz, hmv⟩ := (hs i).2 hi
    rcases dest_uniq hK hn hab hU hz with ⟨j, τ, h1, h2, rfl⟩ | ⟨h1, h2, -⟩
    · exact Or.inr ⟨j, τ, h1, h2, hmv⟩
    · have hl := (lot_iff hn hab hU i).2 h1
      obtain ⟨s, -, -, h3, -⟩ := hmv
      rw [h2 (hq hi hl)] at h3
      exact Or.inl ⟨by simpa [lm] using h3, fun _ => hl⟩
  · exact Or.inl ⟨(hs i).1 hi, fun h => absurd h hi⟩

theorem mv_cx (hab : a ≠ b) {i : Fin n} {τ : ℝ} (h : Mv (c i) (lm a b τ) (c' i)) :
    ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ cx c' a b i = (1 - s) * cx c a b i + s * τ := by
  obtain ⟨s, h0, h1, h2, -⟩ := h
  exact ⟨s, h0.le, h1, by unfold cx; rw [h2, coord_lm, coord_lm_self hab]⟩

theorem calm_kept (hK : 2 ≤ K) (hn : n = K * m) (hab : a ≠ b) (hU : Uniq c a b)
    {act : Set (Fin n)} {β : Fin n → Bool} (hs : StepRel (Dest K m c) act β c c') {i : Fin n}
    (hq : i ∈ act → Lot m c i → β i = false) : Kept m (cx c a b) (cx c' a b) i := by
  rcases calm_uniq hK hn hab hU hs hq with ⟨h, -⟩ | ⟨j, τ, h1, ⟨⟨l, h2, h3⟩, ⟨l', h4, h5⟩, -⟩, h6⟩
  · exact Kept.of_eq (by unfold cx; rw [h])
  · obtain ⟨s, s0, s1, e⟩ := mv_cx hab h6
    rcases le_total (cx c a b i) τ with h | h
    · exact ⟨i, l', Or.inl rfl, Or.inr ⟨j, h1, h4⟩, by rw [e]; nlinarith, by rw [e]; nlinarith⟩
    · exact ⟨l, i, Or.inr ⟨j, h1, h2⟩, Or.inl rfl, by rw [e]; nlinarith, by rw [e]; nlinarith⟩

theorem calm_hull (hK : 2 ≤ K) (hn : n = K * m) (hab : a ≠ b) (hU : Uniq c a b)
    {act : Set (Fin n)} {β : Fin n → Bool} (hs : StepRel (Dest K m c) act β c c') {i : Fin n}
    (hq : i ∈ act → Lot m c i → β i = false) : c' i ∈ convexHull ℝ (Set.range c) := by
  rcases calm_uniq hK hn hab hU hs hq with ⟨h, -⟩ | ⟨j, τ, -, h1, s, s0, s1, h2, -⟩
  · rw [h]; exact mem_hull c i
  · have h3 := tg_range hab hU.1 h1
    rw [h2]
    exact lm_hull (mem_hull c i) (lm_hull (subset_convexHull ℝ _ hU.1.1)
      (subset_convexHull ℝ _ hU.1.2.1) h3.1 h3.2) s0.le s1

theorem calm_end (hK : 2 ≤ K) (hm : 0 < m) (hn : n = K * m) (hab : a ≠ b) (hU : Uniq c a b)
    {act : Set (Fin n)} {β : Fin n → Bool} (hs : StepRel (Dest K m c) act β c c') {i : Fin n}
    (hq : i ∈ act → Lot m c i → β i = false) (hi : c i = b) : c' i = b := by
  rcases calm_uniq hK hn hab hU hs hq with ⟨h, -⟩ | ⟨j, τ, h0, h1, s, s0, s1, h2, -⟩
  · rw [h, hi]
  · rw [h2, tg_last hK hm hn hab hU.1 hi h0 h1, hi]; simp [lm]

/-- The robots at an end never come back inside. -/
theorem end_move (hK : 2 ≤ K) (hm : 0 < m) (hn : n = K * m) (hab : a ≠ b) (hU : Uniq c a b)
    {act : Set (Fin n)} {β : Fin n → Bool} (hs : StepRel (Dest K m c) act β c c') {i : Fin n}
    (hi : c i = b) : 1 ≤ cx c' a b i := by
  by_cases hq : i ∈ act → Lot m c i → β i = false
  · unfold cx; rw [calm_end hK hm hn hab hU hs hq hi, coord_right hab]
  · push Not at hq
    obtain ⟨h1, h2, h3⟩ := hq
    obtain ⟨z, hz, s, s0, s1, h4, -⟩ := (hs i).2 h1
    have h5 := (lot_iff hn hab hU i).1 h2
    rcases dest_uniq hK hn hab hU hz with ⟨j, τ, h6, -⟩ | ⟨-, -, h6⟩
    · exact absurd h5 h6.not_tied
    · have h7 := h6 hi (by simpa using h3)
      unfold cx
      rw [h4, h7, coord_lm, coord_lm_self hab, hi, coord_right hab]; linarith

theorem phi_uniq (hn : n = K * m) (hab : a ≠ b) (hU : Uniq c a b) :
    phi m c = (Finset.univ.filter fun i => Tied m (cx c a b) i).card := by
  unfold phi
  rw [ite_eq_left ⟨a, b, hU⟩]
  exact congrArg Finset.card (Finset.filter_congr fun i _ => lot_iff hn hab hU i)

/-- **A round without a winner** keeps the farthest pair. -/
theorem quiet_uniq (hK : 2 ≤ K) (hm : 0 < m) (hn : n = K * m) (hc : Spread c) (hU : Uniq c a b)
    {act : Set (Fin n)} {β : Fin n → Bool} (hs : StepRel (Dest K m c) act β c c')
    (hq : ∀ i ∈ act, Lot m c i → β i = false) : Uniq c' a b := by
  have hab := hU.1.ne hc
  obtain ⟨⟨r, hr⟩, ⟨l, hl⟩, -⟩ := hU.1
  exact uniq_of_hull hc (fun i => calm_hull hK hn hab hU hs (hq i)) hU
    ⟨r, calm_end hK hm hn hab.symm hU.symm hs (hq r) hr⟩ ⟨l, calm_end hK hm hn hab hU hs (hq l) hl⟩

end Unique

theorem phi_le (m : ℕ) (c : Fin n → P) : phi m c ≤ n + 1 := by
  unfold phi; split_ifs
  · exact ((Finset.card_le_univ _).trans (Fintype.card_fin n).le).trans (Nat.le_succ n)
  · exact le_rfl

theorem phi_quiet {K m : ℕ} (hK : 2 ≤ K) (hm : 0 < m) (hn : n = K * m) {c c' : Fin n → P}
    (hc : Spread c) {act : Set (Fin n)} {β : Fin n → Bool}
    (hs : StepRel (Dest K m c) act β c c') (hq : ∀ i ∈ act, Lot m c i → β i = false) :
    phi m c' ≤ phi m c := by
  by_cases hU : ∃ a b, Uniq c a b
  · obtain ⟨a, b, hU⟩ := hU
    have hab := hU.1.ne hc
    rw [phi_uniq hn hab hU, phi_uniq hn hab (quiet_uniq hK hm hn hc hU hs hq)]
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact OrderKept.tied_of hm (fun i l h1 h2 => kept_lt (calm_kept hK hn hab hU hs (hq i))
      (calm_kept hK hn hab hU hs (hq l)) h1 h2) hi
  · have : phi m c = n + 1 := by unfold phi; rw [ite_eq_right hU]
    rw [this]; exact phi_le m c'

/-- What a robot does without a unique farthest pair, if it does not win. -/
theorem calm_non {K m : ℕ} {c c' : Fin n → P} (hU : ¬ ∃ a b, Uniq c a b) {act : Set (Fin n)}
    {β : Fin n → Bool} (hs : StepRel (Dest K m c) act β c c') {i : Fin n}
    (hq : i ∈ act → Lot m c i → β i = false) :
    (c' i = c i ∧ (i ∈ act → Lot m c i)) ∨ ((¬ ∃ q, Diam c (c i) q) ∧ ∃ z, (∃ q, Diam c z q) ∧
      (∀ r q, Diam c r q → dist (c i) z ≤ dist (c i) r) ∧ Mv (c i) z (c' i)) := by
  by_cases hi : i ∈ act
  · obtain ⟨z, hz, hmv⟩ := (hs i).2 hi
    rcases hz with ⟨a, b, h, -⟩ | ⟨-, ⟨q, h1, h2⟩ | ⟨h1, h2, h3⟩⟩
    · exact absurd ⟨a, b, h⟩ hU
    · have hl : Lot m c i := Or.inr ⟨hU, q, h1⟩
      obtain ⟨s, -, -, h3, -⟩ := hmv
      rw [h2, hq hi hl] at h3
      exact Or.inl ⟨by simpa [lm] using h3, fun _ => hl⟩
    · exact Or.inr ⟨h1, z, h2, h3, hmv⟩
  · exact Or.inl ⟨(hs i).1 hi, fun h => absurd h hi⟩

theorem calm_non_hull {K m : ℕ} {c c' : Fin n → P} (hU : ¬ ∃ a b, Uniq c a b) {act : Set (Fin n)}
    {β : Fin n → Bool} (hs : StepRel (Dest K m c) act β c c') {i : Fin n}
    (hq : i ∈ act → Lot m c i → β i = false) : c' i ∈ convexHull ℝ (Set.range c) := by
  rcases calm_non hU hs hq with ⟨h, -⟩ | ⟨-, z, ⟨q, hz⟩, -, s, s0, s1, h, -⟩
  · rw [h]; exact mem_hull c i
  · rw [h]; exact lm_hull (mem_hull c i) (subset_convexHull ℝ _ hz.1) s0.le s1

theorem calm_non_end {K m : ℕ} {c c' : Fin n → P} (hU : ¬ ∃ a b, Uniq c a b) {act : Set (Fin n)}
    {β : Fin n → Bool} (hs : StepRel (Dest K m c) act β c c') {i : Fin n}
    (hq : i ∈ act → Lot m c i → β i = false) {q : P} (hi : Diam c (c i) q) : c' i = c i := by
  rcases calm_non hU hs hq with ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · exact absurd ⟨q, hi⟩ h

/-- **A round with exactly one winner** lowers the count. -/
theorem phi_good {K m : ℕ} (hK : 2 ≤ K) (hm : 0 < m) (hn : n = K * m) {c c' : Fin n → P}
    (hc : Spread c) {act : Set (Fin n)} {β : Fin n → Bool}
    (hs : StepRel (Dest K m c) act β c c') {i₀ : Fin n} (h0 : i₀ ∈ act) (hL : Lot m c i₀)
    (hb : β i₀ = true) (hq : ∀ i ∈ act, i ≠ i₀ → Lot m c i → β i = false) :
    phi m c' < phi m c := by
  obtain ⟨z, hz, s, s0, s1, hmv, -⟩ := (hs i₀).2 h0
  have hq' : ∀ i, i ≠ i₀ → i ∈ act → Lot m c i → β i = false := fun i h1 h2 => hq i h2 h1
  rcases hz with ⟨a, b, hU, h⟩ | ⟨hU, h⟩
  · have hab := hU.1.ne hc
    have ht := (lot_iff hn hab hU i₀).1 hL
    -- the order along `ab`
    have key : ∀ a' b' : P, Uniq c' a' b' → a' ≠ b' →
        (∀ i l, cx c' a' b' i < cx c' a' b' l ↔ cx c' a b i < cx c' a b l) →
        cx c a b i₀ < cx c' a b i₀ → (∀ l, cx c a b i₀ < cx c a b l → cx c' a b i₀ < cx c a b l) →
        phi m c' < phi m c := by
      intro a' b' hU' hab' hord h1 h2
      obtain ⟨h3, h4⟩ := good_order ht h1 h2 fun i hi => calm_kept hK hn hab hU hs (hq' i hi)
      rw [phi_uniq hn hab hU, phi_uniq hn hab' hU']
      have hT : ∀ i, Tied m (cx c' a' b') i ↔ Tied m (cx c' a b) i := fun i => by
        have := lo_up_congr (x := cx c' a b) (y := cx c' a' b') (Equiv.refl _) hord i
        unfold Tied; rw [this.1, this.2]; rfl
      refine Finset.card_lt_card ⟨fun i hi => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact h3.tied_of hm ((hT i).1 hi)
      · have := hsub (show i₀ ∈ Finset.univ.filter fun i => Tied m (cx c a b) i by simpa using ht)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact h4 ((hT i₀).1 this)
    obtain ⟨⟨r, hr⟩, ⟨l₀, hl₀⟩, -⟩ := hU.1
    rcases h with ⟨-, h2, h3⟩ | ⟨-, h1, h2, l, h4, h5, h3⟩ | ⟨j, τ, h1, -⟩
    · -- the winner is at the end `b` and jumps out
      rw [h3, hb, ite_eq_left rfl, h2] at hmv
      have hj : c' i₀ = lm a b (1 + s) := by
        rw [hmv]; apply pt_ext <;> simp only [lm_coord] <;> ring
      have hri : r ≠ i₀ := by rintro rfl; exact hab (hr.symm.trans h2)
      have hU' := uniq_of_jump hc hU.1 s0 hj
        (fun i hi => calm_hull hK hn hab hU hs (hq' i hi))
        ⟨r, calm_end hK hm hn hab.symm hU.symm hs (hq' r hri) hr⟩
      have hs1 : (0 : ℝ) < 1 + s := by linarith
      have hx : cx c a b i₀ = 1 := by unfold cx; rw [h2, coord_right hab]
      refine key a (c' i₀) hU' ?_ (fun i l => ?_) ?_ fun l hl => ?_
      · rw [hj]; intro h
        have := congrArg (coord a b) h
        rw [coord_left, coord_lm_self hab] at this; linarith
      · unfold cx
        rw [hj, coord_scale (a := a) (b := b) (c' i) hs1.ne',
          coord_scale (a := a) (b := b) (c' l) hs1.ne', mul_lt_mul_iff_right₀ hs1]
      · rw [hx]; unfold cx; rw [hj, coord_lm_self hab]; linarith
      · rw [hx] at hl; exact absurd (cx_range hab hU.1 l).2 (not_le.2 hl)
    · -- the winner is inside and steps towards the next class
      rw [h3, hb, ite_eq_left rfl] at hmv
      have hri : r ≠ i₀ := by rintro rfl; exact h1 hr
      have hli : l₀ ≠ i₀ := by rintro rfl; exact h2 hl₀
      have hx : cx c' a b i₀ = (1 - s) * cx c a b i₀ + s * ((cx c a b i₀ + cx c a b l) / 2) := by
        conv_lhs => unfold cx
        rw [hmv, coord_lm, coord_lm_self hab]; rfl
      have hrg := cx_range hab hU.1 i₀
      have hrl := cx_range hab hU.1 l
      have hU' : Uniq c' a b := by
        refine uniq_of_hull hc (fun i => ?_) hU
          ⟨r, calm_end hK hm hn hab.symm hU.symm hs (hq' r hri) hr⟩
          ⟨l₀, calm_end hK hm hn hab hU hs (hq' l₀ hli) hl₀⟩
        by_cases hi : i = i₀
        · rw [hi, hmv]
          exact lm_hull (mem_hull c i₀) (lm_hull (subset_convexHull ℝ _ hU.1.1)
            (subset_convexHull ℝ _ hU.1.2.1) (by linarith) (by linarith)) s0.le s1
        · exact calm_hull hK hn hab hU hs (hq' i hi)
      refine key a b hU' hab (fun _ _ => Iff.rfl) ?_ fun r hr => ?_
      · rw [hx]; nlinarith
      · have := h5 r hr; rw [hx]; nlinarith
    · exact absurd ht h1.not_tied
  · -- several farthest pairs: the winner makes its own pair the only one
    have hphi : phi m c = n + 1 := by unfold phi; rw [ite_eq_right hU]
    rcases h with ⟨q, h1, h2⟩ | ⟨h1, -⟩
    · rw [h2, hb, ite_eq_left rfl] at hmv
      have hj : c' i₀ = lm q (c i₀) (1 + s) := by
        rw [hmv]; apply pt_ext <;> simp only [lm_coord] <;> ring
      obtain ⟨l, hl⟩ := h1.2.1
      have hli : l ≠ i₀ := by rintro rfl; exact h1.ne hc hl
      have h3 := calm_non_end hU hs (hq' l hli) (q := c i₀) (by rw [hl]; exact h1.symm)
      have hU' := uniq_of_jump hc h1.symm s0 hj
        (fun i hi => calm_non_hull hU hs (hq' i hi)) ⟨l, h3.trans hl⟩
      rw [hphi]; unfold phi; rw [ite_eq_left ⟨_, _, hU'⟩]
      exact Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (Fintype.card_fin n).le)
    · rcases hL with ⟨a, b, h, -⟩ | ⟨-, h⟩
      · exact absurd ⟨a, b, h⟩ hU
      · exact absurd h h1

/-- The robots are never all on one point. -/
theorem step_spread {K m : ℕ} (hK : 2 ≤ K) (hm : 0 < m) (hn : n = K * m) {c c' : Fin n → P}
    (hc : Spread c) {act : Set (Fin n)} {β : Fin n → Bool}
    (hs : StepRel (Dest K m c) act β c c') : Spread c' := by
  by_contra hno
  have hall : ∀ i l, c' i = c' l := fun i l => by
    by_contra h; exact hno ⟨i, l, h⟩
  by_cases hU : ∃ a b, Uniq c a b
  · obtain ⟨a, b, hU⟩ := hU
    have hab := hU.1.ne hc
    obtain ⟨⟨r, hr⟩, ⟨l, hl⟩, -⟩ := hU.1
    have h1 := end_move hK hm hn hab hU hs hl
    have h2 := end_move hK hm hn hab.symm hU.symm hs hr
    rw [cx_swap hab] at h2
    unfold cx at h1 h2; rw [hall l r] at h1; linarith
  · -- a robot on a farthest pair stays or jumps away from a partner
    have hmove : ∀ i q, Diam c (c i) q → c' i = c i ∨
        ∃ q' s, Diam c (c i) q' ∧ 0 < s ∧ s ≤ 1 ∧ c' i = lm q' (c i) (1 + s) := by
      intro i q hi
      by_cases hq : i ∈ act → Lot m c i → β i = false
      · exact Or.inl (calm_non_end hU hs hq hi)
      · push Not at hq
        obtain ⟨h1, -, h3⟩ := hq
        obtain ⟨z, hz, s, s0, s1, h4, -⟩ := (hs i).2 h1
        rcases hz with ⟨a, b, h, -⟩ | ⟨-, ⟨q', h5, h6⟩ | ⟨h5, -⟩⟩
        · exact absurd ⟨a, b, h⟩ hU
        · right
          rw [h6, ite_eq_left (by simpa using h3)] at h4
          refine ⟨q', s, h5, s0, s1, ?_⟩
          rw [h4]; apply pt_ext <;> simp only [lm_coord] <;> ring
        · exact absurd ⟨q, hi⟩ h5
    have hlen : ∀ (p q : P) (s : ℝ), 0 < s → dist q (lm q p (1 + s)) = (1 + s) * dist q p := by
      intro p q s hs
      rw [lm, dist_left_lineMap, Real.norm_of_nonneg (by linarith)]
    have hstep : ∀ (p q : P) (s : ℝ), 0 < s → dist p (lm q p (1 + s)) = s * dist q p := by
      intro p q s hs
      have := far_unique (a := q) (b := p) (y := p) (by simp) hs
      have e : lm q p (1 + s) = lm p q (-s) := by
        apply pt_ext <;> simp only [lm_coord] <;> ring
      rw [e, lm, dist_left_lineMap, norm_neg, Real.norm_of_nonneg hs.le, dist_comm]
    obtain ⟨⟨i₀, -⟩, -⟩ := (exists_diam c hc.choose).choose_spec.choose_spec
    obtain ⟨p, q, hpq⟩ := exists_diam c i₀
    have hD := hpq.pos hc
    obtain ⟨⟨i, rfl⟩, ⟨l, rfl⟩, -⟩ := id hpq
    -- whoever jumps, a partner cannot follow
    have hnj : ∀ i q, Diam c (c i) q → c' i = c i := by
      intro i q hi
      rcases hmove i q hi with h | ⟨q', s, h1, s0, s1, h2⟩
      · exact h
      · exfalso
        obtain ⟨r, rfl⟩ := h1.2.1
        have hD' := h1.pos hc
        have e1 := hlen (c i) (c r) s s0
        rw [← h2, hall i r] at e1
        rcases hmove r (c i) h1.symm with h | ⟨q'', s', h3, s0', s1', h4⟩
        · rw [h, dist_self, dist_comm] at e1
          have := mul_pos (by linarith : 0 < 1 + s) hD'
          linarith
        · have e2 := hstep (c r) q'' s' s0'
          rw [← h4, e1, dist_comm q'' (c r), h3.dist_eq h1.symm] at e2
          have := h1.symm.pos hc
          nlinarith
    exact hpq.ne hc ((hnj i _ hpq).symm.trans ((hall i l).trans (hnj l _ hpq.symm)))

/-- The rule always gives a destination. -/
theorem dest_total {K m : ℕ} (hm : 0 < m) {c : Fin n → P} (hc : Spread c)
    (i : Fin n) (β : Bool) : ∃ z, Dest K m c i β z := by
  by_cases hU : ∃ a b, Uniq c a b
  · obtain ⟨a, b, hU⟩ := hU
    have hab := hU.1.ne hc
    have main : ∀ a b : P, a ≠ b → Uniq c a b → c i ≠ a → ∃ z, Dest K m c i β z := by
      intro a b hab hU hia
      rcases tied_or_blk hm (cx c a b) i with ht | ⟨j, hj⟩
      · by_cases hib : c i = b
        · exact ⟨_, Or.inl ⟨a, b, hU, Or.inl ⟨ht, hib, rfl⟩⟩⟩
        · obtain ⟨l₀, hl₀⟩ := hU.1.2.1
          have hne : (Finset.univ.filter fun l => cx c a b i < cx c a b l).Nonempty := by
            refine ⟨l₀, ?_⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine lt_of_le_of_ne ?_ fun h => hib ?_
            · have : cx c a b l₀ = 1 := by unfold cx; rw [hl₀, coord_right hab]
              rw [this]; exact (cx_range hab hU.1 i).2
            · have : cx c a b l₀ = 1 := by unfold cx; rw [hl₀, coord_right hab]
              obtain ⟨r, hr⟩ := hU.1.1
              exact coord_one hab (by have := hU.1.2.2 i r; rwa [hr] at this) (h.trans this)
          obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image _ (cx c a b) hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl hmin
          exact ⟨_, Or.inl ⟨a, b, hU, Or.inr (Or.inl ⟨ht, hia, hib, l, hl, hmin, rfl⟩)⟩⟩
      · obtain ⟨τ, hτ⟩ := tg_exists K hj
        exact ⟨_, Or.inl ⟨a, b, hU, Or.inr (Or.inr ⟨j, τ, hj, hτ, rfl⟩)⟩⟩
    by_cases hia : c i = a
    · exact main b a hab.symm hU.symm (by rw [hia]; exact hab)
    · exact main a b hab hU hia
  · by_cases hi : ∃ q, Diam c (c i) q
    · obtain ⟨q, hq⟩ := hi
      exact ⟨_, Or.inr ⟨hU, Or.inl ⟨q, hq, rfl⟩⟩⟩
    · obtain ⟨p, q, hpq⟩ := exists_diam c i
      obtain ⟨r, hr⟩ := id hpq.1
      have hne : (Finset.univ.filter fun l => ∃ q, Diam c (c l) q).Nonempty :=
        ⟨r, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨q, by rwa [hr]⟩⟩
      obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image _ (fun l => dist (c i) (c l)) hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl hmin
      refine ⟨c l, Or.inr ⟨hU, Or.inr ⟨hi, hl, fun r q h => ?_⟩⟩⟩
      obtain ⟨t, rfl⟩ := id h.1
      exact hmin t ⟨q, h⟩

end Geometry

/-! ## Programs given by an invariant rule -/

section Program
open Classical

/-- A **rule**: the destinations allowed to robot `i` of a configuration when its coin shows `β`. -/
abbrev Rule := ∀ n : ℕ, (Fin n → P) → Fin n → Bool → P → Prop

/-- The rule does not depend on the names of the robots, nor on the frame. -/
def RuleInv (R : Rule) : Prop :=
  ∀ {n n' : ℕ} (c : Fin n → P) (e : Fin n' ≃ Fin n) (f : P →ᵃ[ℝ] P) (ρ : ℝ), 0 < ρ →
    (∀ x y, dist (f x) (f y) = ρ * dist x y) → ∀ (i : Fin n') (β : Bool) (z : P),
      R n c (e i) β z → R n' (fun l => f (c (e l))) i β (f z)

/-- **The program of a rule**: rebuild from the view some configuration with the same numbers of
robots at the same points, and go to a destination the rule allows there. It reads one coin. -/
def prog (R : Rule) : CoinProgram .strong := fun v coin =>
  if h : ∃ z, ∃ (n : ℕ) (c : Fin n → P) (i : Fin n), c i = v.own ∧
      Multiset.toFinsupp (Finset.univ.val.map c) = v.seen ∧ R n c i (coin 0) z
  then h.choose else v.own

theorem prog_oneBit (R : Rule) : OneBit (prog R) := by
  intro v x y h
  unfold prog; rw [h]

theorem visible_eq {n : ℕ} (F : Frame) (c : Config n) (i : Fin n) :
    visiblePositions .unlimited F c i = Finset.univ.val.map fun l => F.toLocal (c l) := by
  have h : (Finset.univ : Finset (Fin n)) = insert i (visibleRobots .unlimited c i) := by
    ext l
    simp only [visibleRobots, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
      true_iff]
    by_cases hl : l = i
    · exact Or.inl hl
    · exact Or.inr ⟨hl, trivial⟩
  have hn : i ∉ visibleRobots .unlimited c i := by simp [visibleRobots]
  rw [h, Finset.insert_val_of_notMem hn, Multiset.map_cons, visiblePositions]

theorem exists_relabel {α : Type*} {n n' : ℕ} {c : Fin n → α} {c' : Fin n' → α}
    (h : Finset.univ.val.map c = Finset.univ.val.map c') :
    ∃ e : Fin n ≃ Fin n', ∀ i, c' (e i) = c i := by
  have hx : ∀ x, Nonempty ({a // c a = x} ≃ {b // c' b = x}) := by
    intro x
    refine ⟨Fintype.equivOfCardEq ?_⟩
    have := congrArg (Multiset.count x) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card_def, eq_comm] using this
  let E := fun x => Classical.choice (hx x)
  exact ⟨Equiv.ofFiberEquiv E, fun i => Equiv.ofFiberEquiv_map E i⟩

/-- The inverse of a frame, as an affine map. -/
def globF (F : Frame) : P →ᵃ[ℝ] P where
  toFun := F.toGlobal
  linear :=
    { toFun := fun v => WithLp.toLp 2 (F.scale⁻¹ • F.R.transpose.mulVec v.ofLp)
      map_add' := fun u v => by
        apply WithLp.ofLp_injective
        ext i
        simp only [WithLp.ofLp_add, Matrix.mulVec_add, smul_add]
      map_smul' := fun r v => by
        apply WithLp.ofLp_injective
        ext i
        simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, RingHom.id_apply]
        rw [smul_comm] }
  map_vadd' p v := by
    rw [vadd_eq_add, vadd_eq_add]
    apply WithLp.ofLp_injective
    ext i
    simp only [Frame.toGlobal, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_add,
      Matrix.mulVec_add, smul_add, Pi.add_apply]
    ring

theorem globF_dist (F : Frame) (x y : P) : dist (globF F x) (globF F y) = F.scale⁻¹ * dist x y := by
  have h := UniformCircleFormation.AsyncCircle.frame_dist F (F.toGlobal x) (F.toGlobal y)
  rw [F.toLocal_toGlobal, F.toLocal_toGlobal] at h
  change dist (F.toGlobal x) (F.toGlobal y) = _
  rw [h, inv_mul_cancel_left₀ F.scale_pos.ne']

/-- **What the program does**, in global coordinates: it goes to a destination of its rule. -/
theorem prog_dest {R : Rule} (hR : RuleInv R) {n : ℕ} (c : Config n) (F : Frame) (i : Fin n)
    (coin : Coin) (h : ∃ z, R n c i (coin 0) z) :
    R n c i (coin 0) (F.toGlobal (prog R ⟨F.toLocal (c i),
      Multiplicity.observe .strong (visiblePositions .unlimited F c i)⟩ coin)) := by
  obtain ⟨z₀, hz₀⟩ := h
  have hl := hR c (Equiv.refl _) (UniformCircleFormation.AsyncCircle.affF F) F.scale F.scale_pos
    (UniformCircleFormation.AsyncCircle.frame_dist F) i _ _ hz₀
  have hseen : Multiplicity.observe .strong (visiblePositions .unlimited F c i) =
      Multiset.toFinsupp (Finset.univ.val.map fun l => F.toLocal (c l)) := by
    rw [visible_eq]
    simp only [Multiplicity.observe]
  have hex : ∃ z, ∃ (n' : ℕ) (c' : Fin n' → P) (i' : Fin n'), c' i' = F.toLocal (c i) ∧
      Multiset.toFinsupp (Finset.univ.val.map c') =
        Multiplicity.observe .strong (visiblePositions .unlimited F c i) ∧
          R n' c' i' (coin 0) z :=
    ⟨_, n, fun l => F.toLocal (c l), i, rfl, hseen.symm, hl⟩
  have hp : prog R ⟨F.toLocal (c i),
      Multiplicity.observe .strong (visiblePositions .unlimited F c i)⟩ coin = hex.choose := by
    unfold prog; exact dite_eq_left hex
  rw [hp]
  obtain ⟨n', c', i', h1, h2, h3⟩ := hex.choose_spec
  rw [hseen] at h2
  obtain ⟨e, he⟩ := exists_relabel (Multiset.toFinsupp.injective h2.symm)
  -- the relabelling can be chosen to send `i` to `i'`
  let e' : Fin n ≃ Fin n' := e.trans (Equiv.swap (e i) i')
  have he' : ∀ l, c' (e' l) = F.toLocal (c l) := by
    intro l
    simp only [e', Equiv.trans_apply]
    rw [Equiv.swap_apply_def]
    split_ifs with h4 h5
    · rw [h1, e.injective h4]
    · rw [he, ← h1, ← h5, he]
    · exact he l
  have hi' : e' i = i' := by simp [e']
  have h4 := hR c' e' (globF F) F.scale⁻¹ (inv_pos.2 F.scale_pos) (globF_dist F) i (coin 0) _
    (by rw [hi']; exact h3)
  have h5 : (fun l => globF F (c' (e' l))) = c := by
    funext l; rw [he']; exact F.toGlobal_toLocal (c l)
  rw [h5] at h4
  exact h4

theorem mv_stopPoint (p z : P) (τ : ℝ) : Mv p z (stopPoint p z τ 1) := by
  have hlm : ∀ s : ℝ, p + s • (z - p) = lm p z s := fun s => by
    simp [lm, AffineMap.lineMap_apply, add_comm]
  unfold stopPoint
  split_ifs with h1 h2 h3
  · exact ⟨1, one_pos, le_rfl, by simp [lm], Or.inl rfl⟩
  · refine ⟨τ, ?_, (not_le.1 h1).le, hlm τ, Or.inr h2.2⟩
    rcases h2.1.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at h2; linarith [h2.2]
  · have hd : 0 < dist p z := h3.1.trans_le h3.2
    refine ⟨1 / dist p z, by positivity, (div_le_one hd).2 h3.2, hlm _, Or.inr ?_⟩
    rw [one_div, inv_mul_cancel₀ hd.ne']
  · exact ⟨1, one_pos, le_rfl, by simp [lm], Or.inl rfl⟩

/-- **One round of the program is one round of its rule.** -/
theorem run_step {R : Rule} (hR : RuleInv R) {n : ℕ} (s : Config n) (adv : AdaptAdv n)
    (ω : CoinOutcome n) (t : ℕ)
    (h : ∀ i β, ∃ z, R n (adaptRun .unlimited (.nonRigid 1) (prog R) s adv ω t) i β z) :
    StepRel (R n (adaptRun .unlimited (.nonRigid 1) (prog R) s adv ω t)) (adv.active ω t)
      (nowBits t ω) (adaptRun .unlimited (.nonRigid 1) (prog R) s adv ω t)
      (adaptRun .unlimited (.nonRigid 1) (prog R) s adv ω (t + 1)) := by
  intro i
  rw [adaptRun_succ]
  refine ⟨fun hi => coinStep_inactive _ _ _ _ _ _ hi, fun hi => ?_⟩
  rw [coinStep_active _ _ _ _ _ _ hi]
  exact ⟨_, prog_dest hR _ ((adv.planeAdv ω t _).frames i) i (ω.tape t i) (h i _),
    mv_stopPoint _ _ _⟩

/-! ### The rule for at least two groups is invariant -/

section Inv

variable {n n' : ℕ} {c : Fin n → P} {e : Fin n' ≃ Fin n} {f : P →ᵃ[ℝ] P} {ρ : ℝ}

theorem inj_of_dist (hρ : 0 < ρ) (hf : ∀ x y, dist (f x) (f y) = ρ * dist x y) :
    Function.Injective f := fun x y h => by
  have := hf x y
  rw [h, dist_self] at this
  exact dist_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left hρ.ne')

theorem diam_map (hρ : 0 < ρ) (hf : ∀ x y, dist (f x) (f y) = ρ * dist x y) {p q : P} :
    Diam (fun l => f (c (e l))) (f p) (f q) ↔ Diam c p q := by
  have hi := inj_of_dist hρ hf
  constructor
  · rintro ⟨⟨i, h1⟩, ⟨l, h2⟩, h3⟩
    refine ⟨⟨_, hi h1⟩, ⟨_, hi h2⟩, fun r r' => ?_⟩
    have := h3 (e.symm r) (e.symm r')
    simp only [Equiv.apply_symm_apply, hf] at this
    exact le_of_mul_le_mul_left this hρ
  · rintro ⟨⟨i, h1⟩, ⟨l, h2⟩, h3⟩
    refine ⟨⟨e.symm i, by simp [h1]⟩, ⟨e.symm l, by simp [h2]⟩, fun r r' => ?_⟩
    rw [hf, hf]; exact mul_le_mul_of_nonneg_left (h3 _ _) hρ.le

theorem diam_pre {p' q' : P} (h : Diam (fun l => f (c (e l))) p' q') :
    ∃ p q, p' = f p ∧ q' = f q :=
  let ⟨⟨_, h1⟩, ⟨_, h2⟩, _⟩ := h
  ⟨_, _, h1.symm, h2.symm⟩

theorem uniq_map (hρ : 0 < ρ) (hf : ∀ x y, dist (f x) (f y) = ρ * dist x y) {a b : P} :
    Uniq (fun l => f (c (e l))) (f a) (f b) ↔ Uniq c a b := by
  have hi := inj_of_dist hρ hf
  refine and_congr (diam_map hρ hf) ⟨fun h p q hpq => ?_, fun h p' q' hpq => ?_⟩
  · have := h _ _ ((diam_map hρ hf).2 hpq)
    simpa [hi.eq_iff] using this
  · obtain ⟨p, q, rfl, rfl⟩ := diam_pre hpq
    have := h _ _ ((diam_map hρ hf).1 hpq)
    simpa [hi.eq_iff] using this

theorem cx_map (hρ : 0 < ρ) (hf : ∀ x y, dist (f x) (f y) = ρ * dist x y) (a b : P)
    (i : Fin n') : cx (fun l => f (c (e l))) (f a) (f b) i = cx c a b (e i) := by
  unfold cx coord
  rw [hf, hf, hf, show (ρ * dist (c (e i)) a) ^ 2 + (ρ * dist a b) ^ 2 -
    (ρ * dist (c (e i)) b) ^ 2 = ρ ^ 2 * (dist (c (e i)) a ^ 2 + dist a b ^ 2 -
      dist (c (e i)) b ^ 2) by ring, show 2 * (ρ * dist a b) ^ 2 = ρ ^ 2 * (2 * dist a b ^ 2) by
        ring, mul_div_mul_left _ _ (pow_pos hρ 2).ne']

theorem dest_inv (K m : ℕ) (hρ : 0 < ρ) (hf : ∀ x y, dist (f x) (f y) = ρ * dist x y)
    {i : Fin n'} {β : Bool} {z : P} (h : Dest K m c (e i) β z) :
    Dest K m (fun l => f (c (e l))) i β (f z) := by
  have hi := inj_of_dist hρ hf
  have hU : (∃ a b, Uniq (fun l => f (c (e l))) a b) → ∃ a b, Uniq c a b := by
    rintro ⟨a', b', h⟩
    obtain ⟨a, b, rfl, rfl⟩ := diam_pre h.1
    exact ⟨a, b, (uniq_map hρ hf).1 h⟩
  have hlm : ∀ (p q : P) (s : ℝ), f (lm p q s) = lm (f p) (f q) s :=
    fun p q s => f.apply_lineMap p q s
  have hite : ∀ (p q : P), f (if β then p else q) = if β then f p else f q :=
    fun p q => by cases β <;> rfl
  rcases h with ⟨a, b, hab, h⟩ | ⟨hno, h⟩
  · have hx := cx_map (c := c) (e := e) hρ hf a b
    have hlu := fun i => lo_up_congr (x := cx c a b) (y := cx (fun l => f (c (e l))) (f a) (f b)) e
      (fun i l => by rw [hx, hx]) i
    have hT : ∀ i, Tied m (cx c a b) (e i) → Tied m (cx (fun l => f (c (e l))) (f a) (f b)) i :=
      fun i h => by unfold Tied; rw [(hlu i).1, (hlu i).2]; exact h
    refine Or.inl ⟨f a, f b, (uniq_map hρ hf).2 hab, ?_⟩
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, l, h4, h5, h6⟩ | ⟨j, τ, h1, h2, h3⟩
    · exact Or.inl ⟨hT i h1, congrArg f h2, by rw [h3, hite, hlm]⟩
    · refine Or.inr (Or.inl ⟨hT i h1, fun h => h2 (hi h), fun h => h3 (hi h), e.symm l, ?_, ?_, ?_⟩)
      · rw [hx, hx]; simpa using h4
      · intro r hr
        rw [hx, hx] at hr
        rw [hx, hx]; simpa using h5 _ hr
      · rw [h6, hite, hlm, hx, hx]; simp
    · refine Or.inr (Or.inr ⟨j, τ, ?_, tg_congr e hx h2, by rw [h3, hlm]⟩)
      unfold Blk; rw [(hlu i).1, (hlu i).2]; exact h1
  · refine Or.inr ⟨fun h => hno (hU h), ?_⟩
    rcases h with ⟨q, h1, h2⟩ | ⟨h1, ⟨q, h2⟩, h3⟩
    · exact Or.inl ⟨f q, (diam_map hρ hf).2 h1, by rw [h2, hite, hlm]⟩
    · refine Or.inr ⟨?_, ⟨f q, (diam_map hρ hf).2 h2⟩, ?_⟩
      · rintro ⟨q', h⟩
        obtain ⟨-, ⟨l, rfl⟩, -⟩ := id h
        exact h1 ⟨_, (diam_map hρ hf).1 h⟩
      · intro r' q' h
        obtain ⟨r, q, rfl, rfl⟩ := diam_pre h
        rw [hf, hf]
        exact mul_le_mul_of_nonneg_left (h3 r q ((diam_map hρ hf).1 h)) hρ.le

/-- The centre of gravity. -/
def cog {n : ℕ} (c : Fin n → P) : P := (n : ℝ)⁻¹ • ∑ i, c i

theorem cog_inv (i : Fin n') : f (cog c) = cog fun l => f (c (e l)) := by
  have hn : n' = n := by simpa using Fintype.card_congr e
  subst hn
  have h0 : (n' : ℝ) ≠ 0 := by
    have : 0 < n' := i.pos
    positivity
  have hd : ∀ x, f x = f.linear x + f 0 := fun x => congrFun f.decomp x
  unfold cog
  rw [hd, Equiv.sum_comp e (fun l => f (c l))]
  simp only [hd (c _), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, map_smul, map_sum, smul_add]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ h0, one_smul]

end Inv

/-- **The rule of the program for `K` groups**: Go_to_COG for one group, the variant of
Part_Expand for more. -/
def rule (K : ℕ) : Rule := fun n c i β z =>
  if K = 1 then z = cog c else Dest K (n / K) c i β z

theorem rule_inv (K : ℕ) : RuleInv (rule K) := by
  intro n n' c e f ρ hρ hf i β z h
  have hn : n' = n := by simpa using Fintype.card_congr e
  unfold rule at h ⊢
  split_ifs at h ⊢ with hK
  · rw [h]; exact cog_inv i
  · rw [show n' / K = n / K by rw [hn]]; exact dest_inv K _ hρ hf h

end Program

/-! ## One group: Go_to_COG with crashes -/

section Cog

variable {n : ℕ}

theorem sum_sub_cog (hn : 0 < n) (y : Fin n → P) : ∑ i, (y i - cog y) = 0 := by
  have h0 : (n : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, cog,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ h0, one_smul, sub_self]

/-- The sum of the squared distances to the centre of gravity. -/
def spreadSum (y : Fin n → P) : ℝ := ∑ i, dist (y i) (cog y) ^ 2

theorem spreadSum_le (hn : 0 < n) (y : Fin n → P) (p : P) :
    spreadSum y ≤ ∑ i, dist (y i) p ^ 2 := by
  have h : ∀ i, dist (y i) p ^ 2 = dist (y i) (cog y) ^ 2 + 2 * inner ℝ (y i - cog y) (cog y - p) +
      dist (cog y) p ^ 2 := by
    intro i
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← norm_add_sq_real]; congr 2; abel
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, sum_sub_cog hn,
    inner_zero_left, mul_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

variable {c : ℕ → Fin n → P} {act : ℕ → Set (Fin n)}

/-- A run of Go_to_COG with non-rigid moves. -/
def CogRun (c : ℕ → Fin n → P) (act : ℕ → Set (Fin n)) : Prop :=
  ∀ t i, (i ∉ act t → c (t + 1) i = c t i) ∧ (i ∈ act t → Mv (c t i) (cog (c t)) (c (t + 1) i))

theorem mv_dist {p z p' : P} (h : Mv p z p') : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
    dist p' z = (1 - s) * dist p z ∧ (s = 1 ∨ 1 ≤ s * dist p z) := by
  obtain ⟨s, h0, h1, h2, h3⟩ := h
  refine ⟨s, h0, h1, ?_, h3⟩
  rw [h2, lm, dist_lineMap_right, Real.norm_of_nonneg (by linarith)]

theorem spreadSum_drop (hn : 0 < n) (h : CogRun c act) {B : ℝ} (hB : 1 ≤ B) (t : ℕ)
    (hd : ∀ i, dist (c t i) (cog (c t)) ≤ B) :
    spreadSum (c (t + 1)) ≤ spreadSum (c t) ∧ ∀ i ∈ act t,
      dist (c t i) (cog (c t)) ^ 2 ≤ B * (spreadSum (c t) - spreadSum (c (t + 1))) := by
  have hB0 : 0 < B := by linarith
  have h1 : ∀ i, dist (c (t + 1) i) (cog (c t)) ^ 2 ≤ dist (c t i) (cog (c t)) ^ 2 := by
    intro i
    by_cases hi : i ∈ act t
    · obtain ⟨s, s0, s1, e, -⟩ := mv_dist ((h t i).2 hi)
      rw [e]; exact pow_le_pow_left₀ (mul_nonneg (by linarith) dist_nonneg)
        (mul_le_of_le_one_left dist_nonneg (by linarith)) 2
    · rw [(h t i).1 hi]
  have h2 := spreadSum_le hn (c (t + 1)) (cog (c t))
  refine ⟨h2.trans (Finset.sum_le_sum fun i _ => h1 i), fun i hi => ?_⟩
  obtain ⟨s, s0, s1, e, hs⟩ := mv_dist ((h t i).2 hi)
  set d := dist (c t i) (cog (c t)) with hdd
  have hd0 : 0 ≤ d := dist_nonneg
  have hsB : 1 ≤ s * B := by
    rcases hs with hs | hs
    · rw [hs, one_mul]; exact hB
    · exact hs.trans (mul_le_mul_of_nonneg_left (hd i) s0.le)
  have h3 : dist (c (t + 1) i) (cog (c t)) ^ 2 ≤ d ^ 2 - s * d ^ 2 := by
    rw [e]; nlinarith [mul_nonneg (mul_nonneg s0.le (by linarith : 0 ≤ 1 - s)) (sq_nonneg d)]
  have h4 : ∑ l, dist (c (t + 1) l) (cog (c t)) ^ 2 ≤ spreadSum (c t) - s * d ^ 2 := by
    unfold spreadSum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun l => dist (c t l) (cog (c t)) ^ 2) (Finset.mem_univ i)]
    have := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ.erase i) => h1 l
    linarith
  have h5 : s * d ^ 2 ≤ spreadSum (c t) - spreadSum (c (t + 1)) := by linarith
  calc d ^ 2 ≤ (s * B) * d ^ 2 := le_mul_of_one_le_left (sq_nonneg d) hsB
    _ = B * (s * d ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 hB0.le

/-- From some round on, the activated robots are close to the centre of gravity. -/
theorem active_near (hn : 0 < n) (h : CogRun c act) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T, ∀ t ≥ T, ∀ i ∈ act t, dist (c t i) (cog (c t)) ≤ δ := by
  set B := spreadSum (c 0) + 1 with hBdef
  have hnn : ∀ y : Fin n → P, 0 ≤ spreadSum y := fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 1 ≤ B := by have := hnn (c 0); linarith
  have hle : ∀ y : Fin n → P, spreadSum y ≤ spreadSum (c 0) → ∀ i, dist (y i) (cog y) ≤ B := by
    intro y hy i
    have h1 : dist (y i) (cog y) ^ 2 ≤ spreadSum y :=
      Finset.single_le_sum (f := fun i => dist (y i) (cog y) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    by_contra hc
    rw [not_le] at hc
    nlinarith
  have hbd : ∀ t, spreadSum (c t) ≤ spreadSum (c 0) := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact (spreadSum_drop hn h hB t (hle _ ih)).1.trans ih
  have hd := fun t => spreadSum_drop hn h hB t (hle _ (hbd t))
  have hanti : Antitone fun t => spreadSum (c t) := antitone_nat_of_succ_le fun t => (hd t).1
  have hlim := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨t, rfl⟩; exact hnn _⟩
  have hdiff := (hlim.sub (hlim.comp (Filter.tendsto_add_atTop_nat 1))).const_mul B
  rw [sub_self, mul_zero] at hdiff
  have := hdiff.eventually (gt_mem_nhds (pow_pos hδ 2))
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 this
  refine ⟨T, fun t ht i hi => ?_⟩
  have h1 := (hd t).2 i hi
  exact le_of_sq_le_sq (h1.trans (hT t ht).le) hδ.le

/-- The robots of `A` are within `ρ` of `h`, the centre of gravity of the others. -/
def Near (y : Fin n → P) (A : Finset (Fin n)) (h : P) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ (∀ i ∈ A, dist (y i) h ≤ ρ) ∧ ∑ i ∈ Aᶜ, (y i - h) = 0

theorem Near.cog (hn : 0 < n) {y : Fin n → P} {A : Finset (Fin n)} {h : P} {ρ : ℝ}
    (H : Near y A h ρ) : dist (cog y) h ≤ ρ := by
  obtain ⟨h0, h1, h2⟩ := H
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (n : ℝ) • (RandomizedSsyncRows.cog y - h) = ∑ i ∈ A, (y i - h) := by
    have h3 := Finset.sum_add_sum_compl A fun i => y i - h
    rw [h2, add_zero] at h3
    rw [h3, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      RandomizedSsyncRows.cog, smul_sub, smul_smul, mul_inv_cancel₀ hn'.ne', one_smul,
      ← Nat.cast_smul_eq_nsmul ℝ]
  have h3 : (n : ℝ) * dist (RandomizedSsyncRows.cog y) h ≤ n * ρ := by
    calc (n : ℝ) * dist (RandomizedSsyncRows.cog y) h
        = ‖(n : ℝ) • (RandomizedSsyncRows.cog y - h)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hn'.le, dist_eq_norm]
      _ ≤ ∑ i ∈ A, ‖y i - h‖ := by rw [e]; exact norm_sum_le _ _
      _ ≤ ∑ _i ∈ A, ρ := Finset.sum_le_sum fun i hi => by rw [← dist_eq_norm]; exact h1 i hi
      _ = A.card * ρ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * ρ := by
          refine mul_le_mul_of_nonneg_right ?_ h0
          exact_mod_cast (Finset.card_le_univ A).trans (Fintype.card_fin n).le
  exact le_of_mul_le_mul_left h3 hn'

theorem dist_lm_le {p q h : P} {s ρ : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hp : dist p h ≤ ρ)
    (hq : dist q h ≤ ρ) : dist (lm p q s) h ≤ ρ :=
  (convex_closedBall h ρ).lineMap_mem (Metric.mem_closedBall.2 hp) (Metric.mem_closedBall.2 hq)
    ⟨h0, h1⟩

theorem near_keep (hn : 0 < n) (hr : CogRun c act) {t : ℕ} {A : Finset (Fin n)} {h : P} {ρ : ℝ}
    (H : Near (c t) A h ρ) (hA : ∀ i ∈ act t, i ∈ A) : Near (c (t + 1)) A h ρ := by
  have hg := H.cog hn
  refine ⟨H.1, fun i hi => ?_, ?_⟩
  · by_cases ha : i ∈ act t
    · obtain ⟨s, s0, s1, e, -⟩ := (hr t i).2 ha
      rw [e]; exact dist_lm_le s0.le s1 (H.2.1 i hi) hg
    · rw [(hr t i).1 ha]; exact H.2.1 i hi
  · rw [← H.2.2]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(hr t i).1 fun ha => (Finset.mem_compl.1 hi) (hA i ha)]

theorem near_step (hn : 0 < n) (hr : CogRun c act) {t : ℕ} {A : Finset (Fin n)} {h : P} {ρ δ : ℝ}
    (H : Near (c t) A h ρ) (hδ : 0 ≤ δ) (hd : ∀ i ∈ act t, dist (c t i) (cog (c t)) ≤ δ)
    {A' : Finset (Fin n)} (hA' : ∀ i, i ∈ A' ↔ i ∈ A ∨ i ∈ act t) :
    ∃ h', Near (c (t + 1)) A' h' ((n + 1) * (ρ + δ)) := by
  have hg := H.cog hn
  have hρ := H.1
  have hrd : 0 ≤ ρ + δ := by linarith
  have hold : ∀ i ∈ A', dist (c t i) h ≤ ρ + δ := by
    intro i hi
    by_cases ha : i ∈ act t
    · have := dist_triangle (c t i) (cog (c t)) h
      have := hd i ha
      linarith
    · have := H.2.1 i (((hA' i).1 hi).resolve_right ha); linarith
  have hnew : ∀ i ∈ A', dist (c (t + 1) i) h ≤ ρ + δ := by
    intro i hi
    by_cases ha : i ∈ act t
    · obtain ⟨s, s0, s1, e, -⟩ := (hr t i).2 ha
      rw [e]; exact dist_lm_le s0.le s1 (hold i hi) (by linarith)
    · rw [(hr t i).1 ha]; exact hold i hi
  have hstay : ∀ i ∈ A'ᶜ, c (t + 1) i = c t i := fun i hi =>
    (hr t i).1 fun ha => (Finset.mem_compl.1 hi) ((hA' i).2 (Or.inr ha))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases A'ᶜ.eq_empty_or_nonempty with he | hne
  · refine ⟨h, by positivity, fun i hi => (hnew i hi).trans ?_, by rw [he, Finset.sum_empty]⟩
    nlinarith
  · have hu : (1 : ℝ) ≤ (A'ᶜ.card : ℝ) := by exact_mod_cast hne.card_pos
    set u : ℝ := (A'ᶜ.card : ℝ) with hudef
    set v : P := u⁻¹ • ∑ i ∈ A'ᶜ, (c t i - h) with hv
    have hsub : A ⊆ A' := fun i hi => (hA' i).2 (Or.inl hi)
    have hv1 : ‖v‖ ≤ n * (ρ + δ) := by
      have e : ∑ i ∈ A'ᶜ, (c t i - h) = -∑ i ∈ A' \ A, (c t i - h) := by
        rw [eq_neg_iff_add_eq_zero, ← H.2.2, ← Finset.sum_union]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext i
          simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff]
          have := @hsub i
          tauto
        · rw [Finset.disjoint_left]
          intro i h1 h2
          exact (Finset.mem_compl.1 h1) (Finset.mem_sdiff.1 h2).1
      have h1 : ‖∑ i ∈ A' \ A, (c t i - h)‖ ≤ n * (ρ + δ) := by
        calc _ ≤ ∑ i ∈ A' \ A, ‖c t i - h‖ := norm_sum_le _ _
          _ ≤ ∑ _i ∈ A' \ A, (ρ + δ) := Finset.sum_le_sum fun i hi => by
              rw [← dist_eq_norm]; exact hold i (Finset.mem_sdiff.1 hi).1
          _ = (A' \ A).card * (ρ + δ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_right ?_ hrd
              exact_mod_cast (Finset.card_le_univ _).trans (Fintype.card_fin n).le
      rw [hv, e, norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg (by linarith)]
      calc u⁻¹ * ‖∑ i ∈ A' \ A, (c t i - h)‖ ≤ 1 * ‖∑ i ∈ A' \ A, (c t i - h)‖ :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hu) (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact h1
    refine ⟨h + v, by positivity, fun i hi => ?_, ?_⟩
    · have h1 := dist_triangle (c (t + 1) i) h (h + v)
      have h2 : dist h (h + v) = ‖v‖ := by simp
      have h3 := hnew i hi
      rw [h2] at h1
      linarith
    · have e1 : ∑ i ∈ A'ᶜ, (c (t + 1) i - (h + v)) = ∑ i ∈ A'ᶜ, (c t i - h) - u • v := by
        rw [Finset.sum_congr rfl fun i hi => show c (t + 1) i - (h + v) = (c t i - h) - v by
          rw [hstay i hi]; abel, Finset.sum_sub_distrib, Finset.sum_const, hudef,
          Nat.cast_smul_eq_nsmul]
      rw [e1, hv, smul_smul, mul_inv_cancel₀ (by linarith), one_smul, sub_self]

/-- **Go_to_COG with crashes**: if exactly the robots of `C` are activated, each infinitely often,
they get arbitrarily close to one another (the other robots stand still). -/
theorem cog_converges (hn : 0 < n) (hr : CogRun c act) (C : Finset (Fin n))
    (hact : ∀ t, ∀ i ∈ act t, i ∈ C) (hfair : ∀ i ∈ C, ∀ T, ∃ t ≥ T, i ∈ act t) {ε : ℝ}
    (hε : 0 < ε) : ∃ T, ∀ t ≥ T, ∀ i ∈ C, ∀ i' ∈ C, dist (c t i) (c t i') < ε := by
  classical
  have hpow : (0 : ℝ) < (n + 2) ^ n := by positivity
  set δ : ℝ := ε / (4 * (n + 2) ^ n) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨T, hT⟩ := active_near hn hr hδ
  have hkeep : ∀ {t A h ρ}, Near (c t) A h ρ → ∀ t' ≥ t,
      (∀ r, t ≤ r → r < t' → ∀ i ∈ act r, i ∈ A) → Near (c t') A h ρ := by
    intro t A h ρ H t' ht'
    induction t', ht' using Nat.le_induction with
    | base => intro _; exact H
    | succ u hu ih =>
      intro hA
      exact near_keep hn hr (ih fun r h1 h2 => hA r h1 (by omega)) (hA u hu (by omega))
  have main : ∀ k t (A : Finset (Fin n)) h ρ, T ≤ t → Near (c t) A h ρ → (C \ A).card ≤ k →
      ∃ t' ≥ t, ∃ A' h' ρ', C ⊆ A' ∧ Near (c t') A' h' ρ' ∧
        ρ' + δ ≤ (n + 2 : ℝ) ^ k * (ρ + δ) := by
    intro k
    induction k with
    | zero =>
      intro t A h ρ _ H hk
      refine ⟨t, le_rfl, A, h, ρ, ?_, H, by simp⟩
      exact Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 (Nat.le_zero.1 hk))
    | succ k ih =>
      intro t A h ρ ht H hk
      have hρ := H.1
      have h1 : (1 : ℝ) ≤ (n + 2 : ℝ) ^ (k + 1) :=
        one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      by_cases hCA : C ⊆ A
      · exact ⟨t, le_rfl, A, h, ρ, hCA, H, le_mul_of_one_le_left (by linarith) h1⟩
      · obtain ⟨i₀, hi₀, hi₀A⟩ := Finset.not_subset.1 hCA
        have hex : ∃ u, t ≤ u ∧ ∃ i ∈ act u, i ∉ A := by
          obtain ⟨u, hu, hiu⟩ := hfair i₀ hi₀ t
          exact ⟨u, hu, i₀, hiu, hi₀A⟩
        obtain ⟨hu, i₁, hi₁, hi₁A⟩ := Nat.find_spec hex
        have H1 := hkeep H _ hu fun r h2 h3 i hi => by
          by_contra hc; exact Nat.find_min hex h3 ⟨h2, i, hi, hc⟩
        obtain ⟨h', H2⟩ := near_step hn hr H1 hδ.le (hT _ (le_trans ht hu))
          (A' := A ∪ Finset.univ.filter fun i => i ∈ act (Nat.find hex)) (by simp)
        have hcard : (C \ (A ∪ Finset.univ.filter fun i => i ∈ act (Nat.find hex))).card ≤ k := by
          refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ⟨?_, fun hs => ?_⟩) hk)
          · exact Finset.sdiff_subset_sdiff le_rfl Finset.subset_union_left
          · have := hs (Finset.mem_sdiff.2 ⟨hact _ _ hi₁, hi₁A⟩)
            simp [hi₁] at this
        obtain ⟨t', ht', A', h'', ρ', h3, h4, h5⟩ := ih _ _ _ _ (by omega) H2 hcard
        refine ⟨t', by omega, A', h'', ρ', h3, h4, h5.trans ?_⟩
        rw [pow_succ, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have H0 : Near (c T) ∅ (cog (c T)) 0 := ⟨le_rfl, by simp, by simpa using sum_sub_cog hn (c T)⟩
  obtain ⟨T', hT', A, h, ρ, hCA, H, hρ⟩ := main n T ∅ _ 0 le_rfl H0 (by
    simpa using (Finset.card_le_univ C).trans (Fintype.card_fin n).le)
  refine ⟨T', fun t ht i hi i' hi' => ?_⟩
  have H' := hkeep H t ht fun r _ _ i hi => hCA (hact r i hi)
  have h1 := H'.2.1 i (hCA hi)
  have h2 := H'.2.1 i' (hCA hi')
  have h3 := dist_triangle_right (c t i) (c t i') h
  have h4 : (n + 2 : ℝ) ^ n * (0 + δ) = ε / 4 := by rw [hδdef]; field_simp; ring
  rw [h4] at hρ
  linarith

end Cog

/-! ## After the last lottery -/

section End
open Classical

variable {n : ℕ}

theorem exists_first {c : ℕ → Fin n → P} {act : ℕ → Set (Fin n)} {i : Fin n}
    (hstay : ∀ t, i ∉ act t → c (t + 1) i = c t i) (hfair : ∀ T, ∃ t ≥ T, i ∈ act t) (t : ℕ) :
    ∃ t' ≥ t, i ∈ act t' ∧ c t' i = c t i := by
  have hex : ∃ u, t ≤ u ∧ i ∈ act u := let ⟨u, h1, h2⟩ := hfair t; ⟨u, h1, h2⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h1, h2, ?_⟩
  have : ∀ u, t ≤ u → u ≤ Nat.find hex → c u i = c t i := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => intro _; rfl
    | succ u hu ih =>
      intro h3
      rw [hstay u fun h => Nat.find_min hex (Nat.lt_of_succ_le h3) ⟨hu, h⟩]
      exact ih (by omega)
  exact this _ h1 le_rfl

/-- A move towards `z` arrives or comes nearer by at least `1`. -/
theorem mv_nearer {p z p' : P} (h : Mv p z p') {N : ℕ} (hN : dist p z ≤ (N + 1 : ℕ)) :
    dist p' z ≤ N := by
  obtain ⟨s, -, -, h1, h2⟩ := mv_dist h
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  push_cast at hN
  rcases h2 with h2 | h2
  · rw [h1, h2]; simp
  · rw [h1]; linarith

theorem mv_self {z p' : P} (h : Mv z z p') : p' = z := by
  obtain ⟨s, -, -, h1, -⟩ := h
  rw [h1]; simp [lm]

/-- With no lottery drawn any more, the farthest pair is unique at some time. -/
theorem exists_uniq {K m : ℕ} {c : ℕ → Fin n → P} {act : ℕ → Set (Fin n)} {β : ℕ → Fin n → Bool}
    (hs : ∀ t, StepRel (Dest K m (c t)) (act t) (β t) (c t) (c (t + 1)))
    (hc : ∀ t, Spread (c t)) (hq : ∀ t, ∀ i ∈ act t, ¬ Lot m (c t) i) {i₀ : Fin n}
    (hfair : ∀ T, ∃ t ≥ T, i₀ ∈ act t) : ∃ t a b, Uniq (c t) a b := by
  by_contra hno
  have hU : ∀ t, ¬ ∃ a b, Uniq (c t) a b := fun t h => hno ⟨t, h⟩
  have hq' : ∀ t i, i ∈ act t → Lot m (c t) i → β t i = false := fun t i h1 h2 =>
    absurd h2 (hq t i h1)
  have hD : ∀ t p q, Diam (c t) p q → Diam (c (t + 1)) p q := by
    intro t p q h
    obtain ⟨⟨r, hr⟩, ⟨l, hl⟩, -⟩ := id h
    refine (diam_of_hull (hc t) (fun i => calm_non_hull (hU t) (hs t) (hq' t i)) h ⟨r, ?_⟩
      ⟨l, ?_⟩).1
    · rw [calm_non_end (hU t) (hs t) (hq' t r) (q := q) (by rw [hr]; exact h), hr]
    · rw [calm_non_end (hU t) (hs t) (hq' t l) (q := p) (by rw [hl]; exact h.symm), hl]
  have hD' : ∀ t t', t ≤ t' → ∀ p q, Diam (c t) p q → Diam (c t') p q := by
    intro t t' h
    induction t', h using Nat.le_induction with
    | base => exact fun _ _ h => h
    | succ u _ ih => exact fun p q h => hD u p q (ih p q h)
  have hstay : ∀ t, i₀ ∉ act t → c (t + 1) i₀ = c t i₀ := fun t => (hs t i₀).1
  have main : ∀ (N t : ℕ), (∃ r q, Diam (c t) r q ∧ dist (c t i₀) r ≤ N) → False := by
    intro N
    induction N with
    | zero =>
      rintro t ⟨r, q, h, hd⟩
      obtain ⟨t', ht', h1, h2⟩ := exists_first hstay hfair t
      have e : c t i₀ = r := dist_le_zero.1 (by simpa using hd)
      refine hq t' i₀ h1 (Or.inr ⟨hU t', q, ?_⟩)
      rw [h2, e]; exact hD' t t' ht' r q h
    | succ N ih =>
      rintro t ⟨r, q, h, hd⟩
      obtain ⟨t', ht', h1, h2⟩ := exists_first hstay hfair t
      have h3 := hD' t t' ht' r q h
      rcases calm_non (hU t') (hs t') (hq' t' i₀) with ⟨-, h4⟩ | ⟨-, z, ⟨q', h4⟩, h5, h6⟩
      · exact hq t' i₀ h1 (h4 h1)
      · refine ih (t' + 1) ⟨z, q', hD t' z q' h4, mv_nearer h6 ?_⟩
        refine (h5 r q h3).trans ?_
        rw [h2]; exact hd
  obtain ⟨p, q, h⟩ := exists_diam (c 0) i₀
  obtain ⟨N, hN⟩ := exists_nat_ge (dist (c 0 i₀) p)
  exact main N 0 ⟨p, q, h, hN⟩

/-- **After the last lottery the correct robots partition**: `C` is the set of the correct robots,
each activated infinitely often. -/
theorem ends_quiet {K m : ℕ} (hK : 2 ≤ K) (hm : 0 < m) (hn : n = K * m) {c : ℕ → Fin n → P}
    {act : ℕ → Set (Fin n)} {β : ℕ → Fin n → Bool}
    (hs : ∀ t, StepRel (Dest K m (c t)) (act t) (β t) (c t) (c (t + 1)))
    (hc : ∀ t, Spread (c t)) (hq : ∀ t, ∀ i ∈ act t, ¬ Lot m (c t) i) {C : Finset (Fin n)}
    (hne : C.Nonempty) (hfair : ∀ i ∈ C, ∀ T, ∃ t ≥ T, i ∈ act t) :
    GoalPartitionFaulty K m C c := by
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨t₁, a, b, hU₁⟩ := exists_uniq hs hc hq (hfair i₀ hi₀)
  have hab := hU₁.1.ne (hc t₁)
  have hq' : ∀ t i, i ∈ act t → Lot m (c t) i → β t i = false := fun t i h1 h2 =>
    absurd h2 (hq t i h1)
  have hU : ∀ t ≥ t₁, Uniq (c t) a b := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hU₁
    | succ u hu ih => exact quiet_uniq hK hm hn (hc u) ih (hs u) (hq' u)
  have hk : ∀ t ≥ t₁, ∀ i, Kept m (cx (c t) a b) (cx (c (t + 1)) a b) i := fun t ht i =>
    calm_kept hK hn hab (hU t ht) (hs t) (hq' t i)
  have hB : ∀ t ≥ t₁, ∀ j i, Blk m (cx (c t) a b) j i ↔ Blk m (cx (c t₁) a b) j i := by
    intro t ht j i
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ u hu ih => rw [blk_iff_of_kept hm (hk u hu), ih]
  have hT : ∀ t ≥ t₁, ∀ j τ, Tg K m (cx (c t₁) a b) j τ → Tg K m (cx (c t) a b) j τ := by
    intro t ht j τ h
    induction t, ht using Nat.le_induction with
    | base => exact h
    | succ u hu ih =>
      refine tg_keep hm (hk u hu) ih fun l hl => ?_
      rcases calm_uniq hK hn hab (hU u hu) (hs u) (hq' u l) with ⟨h1, -⟩ | ⟨j', τ', h1, h2, h3⟩
      · exact ⟨0, le_rfl, zero_le_one, by unfold cx; rw [h1]; ring⟩
      · obtain rfl := blk_unique hl h1
        obtain rfl := tg_unique ih h2
        exact mv_cx hab h3
  have hstay : ∀ i t, i ∉ act t → c (t + 1) i = c t i := fun i t => (hs t i).1
  -- every correct robot is untied
  have hblk : ∀ i ∈ C, ∃ j, Blk m (cx (c t₁) a b) j i := by
    intro i hi
    obtain ⟨t, ht, h1, -⟩ := exists_first (hstay i) (hfair i hi) t₁
    rcases tied_or_blk hm (cx (c t) a b) i with h2 | ⟨j, h2⟩
    · exact absurd ((lot_iff hn hab (hU t ht) i).2 h2) (hq t i h1)
    · exact ⟨j, (hB t ht j i).1 h2⟩
  choose! J hJ using hblk
  have htg : ∀ i ∈ C, ∃ τ, Tg K m (cx (c t₁) a b) (J i) τ := fun i hi => tg_exists K (hJ i hi)
  choose! τ hτ using htg
  have hstep : ∀ t ≥ t₁, ∀ i ∈ C, i ∈ act t → Mv (c t i) (lm a b (τ i)) (c (t + 1) i) := by
    intro t ht i hi h1
    rcases calm_uniq hK hn hab (hU t ht) (hs t) (hq' t i) with ⟨-, h2⟩ | ⟨j', τ', h2, h3, h4⟩
    · exact absurd (h2 h1) (hq t i h1)
    · obtain rfl := blk_unique ((hB t ht _ i).2 (hJ i hi)) h2
      obtain rfl := tg_unique (hT t ht _ _ (hτ i hi)) h3
      exact h4
  have harr : ∀ i ∈ C, ∃ T, ∀ t ≥ T, c t i = lm a b (τ i) := by
    intro i hi
    have main : ∀ (N t : ℕ), t₁ ≤ t → dist (c t i) (lm a b (τ i)) ≤ N →
        ∃ T ≥ t₁, c T i = lm a b (τ i) := by
      intro N
      induction N with
      | zero => exact fun t ht h => ⟨t, ht, dist_le_zero.1 (by simpa using h)⟩
      | succ N ih =>
        intro t ht h
        obtain ⟨t', ht', h1, h2⟩ := exists_first (hstay i) (hfair i hi) t
        exact ih (t' + 1) (by omega) (mv_nearer (hstep t' (by omega) i hi h1) (by rw [h2]; exact h))
    obtain ⟨N, hN⟩ := exists_nat_ge (dist (c t₁ i) (lm a b (τ i)))
    obtain ⟨T, hT₁, hT⟩ := main N t₁ le_rfl hN
    refine ⟨T, fun t ht => ?_⟩
    induction t, ht using Nat.le_induction with
    | base => exact hT
    | succ u hu ih =>
      by_cases h1 : i ∈ act u
      · have := hstep u (by omega) i hi h1
        rw [ih] at this; exact mv_self this
      · rw [hstay i u h1, ih]
  have hall : ∃ T ≥ t₁, ∀ t ≥ T, ∀ i ∈ C, c t i = lm a b (τ i) := by
    choose! T hT' using harr
    refine ⟨max t₁ (C.sup T), le_max_left _ _, fun t ht i hi => hT' i hi t ?_⟩
    exact (Finset.le_sup hi).trans ((le_max_right _ _).trans ht)
  obtain ⟨T, hT₁, hfin⟩ := hall
  obtain ⟨η, hη, hsep⟩ := exists_separation (C.image fun i => lm a b (τ i))
  have hlt : ∀ i ∈ C, J i < K := fun i hi => blk_lt hn (hJ i hi)
  let g : Fin n → Fin K := fun i => if h : J i < K then ⟨J i, h⟩ else ⟨0, by omega⟩
  have hg : ∀ i ∈ C, (g i : ℕ) = J i := fun i hi => by simp [g, hlt i hi]
  refine ⟨η, hη, g, fun j => ?_, fun ε hε => ⟨T, fun t ht i hi i' hi' hii => ?_⟩,
    T, fun t ht j j' hjj i hi i' hi' => ?_⟩
  · have e : group g j ∩ C = (Finset.univ.filter fun i => Blk m (cx (c t₁) a b) j i) ∩ C := by
      ext i
      simp only [group, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_left fun hi => ⟨fun h => ?_, fun h => ?_⟩
      · rw [← h, hg i hi]; exact hJ i hi
      · exact Fin.ext ((hg i hi).trans (blk_unique (hJ i hi) h))
    have := blk_card hm hn (cx (c t₁) a b) j.2 C fun i hi => ⟨_, hJ i hi⟩
    rw [← e] at this
    convert this
  · have h1 : J i = J i' := by rw [← hg i hi, ← hg i' hi', hii]
    have h2 := hτ i' hi'
    rw [← h1] at h2
    rw [hfin t ht i hi, hfin t ht i' hi', tg_unique (hτ i hi) h2, dist_self]
    exact hε
  · simp only [group, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    rw [hfin t ht i hi.2, hfin t ht i' hi'.2]
    refine hsep _ (Finset.mem_image_of_mem _ hi.2) _ (Finset.mem_image_of_mem _ hi'.2) fun h => ?_
    -- equal targets would give equal coordinates, hence equal blocks
    have h3 : cx (c t) a b i = cx (c t) a b i' := by
      unfold cx; rw [hfin t ht i hi.2, hfin t ht i' hi'.2, h]
    have h4 := (hB t (by omega) _ i).2 (hJ i hi.2)
    have h5 := (hB t (by omega) _ i').2 (hJ i' hi'.2)
    have h6 : Blk m (cx (c t) a b) (J i) i' := by simpa [Blk, lo, up, h3] using h4
    apply hjj
    rw [← hi.1, ← hi'.1]
    exact Fin.ext (by rw [hg i hi.2, hg i' hi'.2]; exact blk_unique h6 h5)

/-! ## The runs -/

/-- The goal does not depend on finitely many rounds. -/
theorem goal_of_shift {K m N : ℕ} {C : Finset (Fin n)} {c : ℕ → Config n}
    (h : GoalPartitionFaulty K m C fun t => c (N + t)) : GoalPartitionFaulty K m C c := by
  obtain ⟨η, hη, g, h1, h2, T, h3⟩ := h
  have e : ∀ {T t : ℕ}, N + T ≤ t → N + (t - N) = t ∧ T ≤ t - N := fun h => by omega
  refine ⟨η, hη, g, h1, fun ε hε => ?_, N + T, fun t ht => ?_⟩
  · obtain ⟨T', h4⟩ := h2 ε hε
    refine ⟨N + T', fun t ht => ?_⟩
    have := h4 (t - N) (e ht).2
    simp only [(e ht).1] at this; exact this
  · have := h3 (t - N) (e ht).2
    simp only [(e ht).1] at this; exact this

theorem goal_empty {K m : ℕ} (hK : 0 < K) (hm : m ≤ n) (c : ℕ → Config n) :
    GoalPartitionFaulty K m ∅ c :=
  ⟨1, one_pos, fun _ => ⟨0, hK⟩, fun j => by simp [hm], fun ε _ => ⟨0, by simp⟩, 0, by simp⟩

/-- The set of crashed robots is constant from some round on. -/
theorem crash_stable (adv : AdaptAdv n) (ω : CoinOutcome n) :
    ∃ T, ∀ t ≥ T, adv.crashed ω t = adv.crashed ω T := by
  obtain ⟨T, hT⟩ := WellFoundedGT.monotone_chain_condition ⟨adv.crashed ω, adv.crashed_mono ω⟩
  exact ⟨T, fun t ht => (hT t ht).symm⟩

theorem mem_correct {adv : AdaptAdv n} {ω : CoinOutcome n} {T : ℕ}
    (hT : ∀ t ≥ T, adv.crashed ω t = adv.crashed ω T) (i : Fin n) :
    i ∈ (Set.toFinite (correct adv ω)).toFinset ↔ i ∉ adv.crashed ω T := by
  rw [Set.Finite.mem_toFinset]
  refine ⟨fun h => h T, fun h t ht => h ?_⟩
  rcases le_total T t with h1 | h1
  · rw [← hT t h1]; exact ht
  · exact adv.crashed_mono ω h1 ht

theorem active_iff {adv : AdaptAdv n} {ω : CoinOutcome n} {T : ℕ}
    (hT : ∀ t ≥ T, adv.crashed ω t = adv.crashed ω T) {t : ℕ} (ht : T ≤ t) (i : Fin n) :
    i ∈ adv.active ω t ↔ i ∈ adv.sched ω t ∧ i ∉ adv.crashed ω T := by
  unfold AdaptAdv.active; rw [hT t ht]; rfl

theorem fair_active {adv : AdaptAdv n} (hf : adv.Fair) {ω : CoinOutcome n} {T : ℕ}
    (hT : ∀ t ≥ T, adv.crashed ω t = adv.crashed ω T) {i : Fin n} (hi : i ∉ adv.crashed ω T)
    (U : ℕ) : ∃ t ≥ U, i ∈ adv.active ω (T + t) := by
  obtain ⟨t, ht, h⟩ := (hf ω).1 i (T + U)
  refine ⟨t - T, by omega, ?_⟩
  rw [show T + (t - T) = t by omega, active_iff hT (by omega)]
  exact ⟨h, hi⟩

/-- **One group**: Go_to_COG converges on every coin outcome. -/
theorem one_group (hn : 0 < n) (s : Config n) {adv : AdaptAdv n} (hf : adv.Fair)
    (ω : CoinOutcome n) : GoalPartitionFaulty 1 n (Set.toFinite (correct adv ω)).toFinset
      (adaptRun .unlimited (.nonRigid 1) (prog (rule 1)) s adv ω) := by
  obtain ⟨T, hT⟩ := crash_stable adv ω
  set c := adaptRun .unlimited (.nonRigid 1) (prog (rule 1)) s adv ω with hc
  have hr : CogRun (fun t => c (T + t)) fun t => adv.active ω (T + t) := by
    intro t i
    have := run_step (rule_inv 1) s adv ω (T + t) (fun i β =>
      ⟨cog (adaptRun .unlimited (.nonRigid 1) (prog (rule 1)) s adv ω (T + t)), by simp [rule]⟩) i
    refine ⟨this.1, fun hi => ?_⟩
    obtain ⟨z, hz, hmv⟩ := this.2 hi
    have : z = cog (c (T + t)) := by simpa [rule] using hz
    rw [this] at hmv; exact hmv
  refine goal_of_shift (N := T) ⟨1, one_pos, fun _ => 0, fun j => ?_, fun ε hε => ?_, 0, ?_⟩
  · have hj : group (fun _ : Fin n => (0 : Fin 1)) j = Finset.univ := by
      ext i; simp [group, Subsingleton.elim j 0]
    rw [hj, Finset.univ_inter]
    have := (Finset.card_le_univ (Set.toFinite (correct adv ω)).toFinset).trans
      (Fintype.card_fin n).le
    omega
  · obtain ⟨T', h⟩ := cog_converges hn hr (Set.toFinite (correct adv ω)).toFinset
      (fun t i hi => (mem_correct hT i).2 ((active_iff hT (Nat.le_add_right _ _) i).1 hi).2)
      (fun i hi U => fair_active hf hT ((mem_correct hT i).1 hi) U) hε
    exact ⟨T', fun t ht i hi i' hi' _ => h t ht i hi i' hi'⟩
  · exact fun t _ j j' hjj => absurd (Subsingleton.elim j j') hjj

/-- **At least two groups**: the variant of Part_Expand partitions with probability 1. -/
theorem many_groups {K m : ℕ} (hK : 2 ≤ K) (hm : 0 < m) (hn : n = K * m) (s : Config n)
    (hs : Function.Injective s) {adv : AdaptAdv n} (hf : adv.Fair)
    (hv : SeesChoices .unlimited (.nonRigid 1) (prog (rule K)) s adv) :
    ∀ᵐ ω ∂(coinLaw n), GoalPartitionFaulty K m (Set.toFinite (correct adv ω)).toFinset
      (adaptRun .unlimited (.nonRigid 1) (prog (rule K)) s adv ω) := by
  have hKm : n / K = m := by rw [hn, Nat.mul_div_cancel_left _ (by omega)]
  set run := adaptRun .unlimited (.nonRigid 1) (prog (rule K)) s adv with hrun
  have hR : ∀ c i β z, rule K n c i β z = Dest K m c i β z := by
    intro c i β z; unfold rule; rw [ite_eq_right (by omega), hKm]
  have hstep' : ∀ ω t, Spread (run ω t) → StepRel (Dest K m (run ω t)) (adv.active ω t)
      (nowBits t ω) (run ω t) (run ω (t + 1)) := by
    intro ω t h
    have := run_step (rule_inv K) s adv ω t fun i β => by
      obtain ⟨z, hz⟩ := dest_total (K := K) hm h i β
      exact ⟨z, by rw [hR]; exact hz⟩
    intro i
    refine ⟨(this i).1, fun hi => ?_⟩
    obtain ⟨z, hz, hmv⟩ := (this i).2 hi
    exact ⟨z, by rw [← hR]; exact hz, hmv⟩
  have hspread : ∀ ω t, Spread (run ω t) := by
    intro ω t
    induction t with
    | zero =>
      have h2 : 2 ≤ n := by rw [hn]; nlinarith
      exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by simpa using hs h⟩
    | succ t ih => exact step_spread hK hm hn ih (hstep' ω t ih)
  have hstep := fun ω t => hstep' ω t (hspread ω t)
  -- the robots that draw a lottery in round `t`, and the wanted coins: one of them wins
  let L : CoinOutcome n → ℕ → Fin n → Prop := fun ω t i =>
    i ∈ adv.sched ω t ∧ (∀ r < t, i ∉ adv.crashed ω r) ∧ Lot m (run ω t) i
  have hL : BitBefore L := by
    intro t ω ω' h
    obtain ⟨h1, h2, -, h3⟩ := run_bitPast (prog_oneBit _) hv t ω ω' h
    funext i
    have h4 : (∀ r < t, i ∉ adv.crashed ω r) ↔ ∀ r < t, i ∉ adv.crashed ω' r :=
      forall₂_congr fun r hr => by rw [(h3 r hr).2]
    simp only [L, hrun, h1, h2, h4]
  let pick : (Fin n → Prop) → Fin n → Bool := fun q i =>
    decide (∃ h : ∃ l, q l, i = h.choose)
  let W : CoinOutcome n → ℕ → Prop := fun ω t => ∃ i, L ω t i
  let T : CoinOutcome n → ℕ → Fin n → Bool := fun ω t => pick (L ω t)
  have hW : BitBefore W := fun t ω ω' h => by simp only [W, hL t ω ω' h]
  have hT : BitBefore T := fun t ω ω' h => by simp only [T, hL t ω ω' h]
  filter_upwards [ae_streak hW hT] with ω hω
  obtain ⟨T₀, hT₀⟩ := crash_stable adv ω
  have hact : ∀ t, T₀ < t → ∀ i, i ∈ adv.active ω t ∧ Lot m (run ω t) i ↔ L ω t i := by
    intro t ht i
    rw [active_iff hT₀ ht.le]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun r hr h => h2 ?_, h3⟩
      rcases le_total T₀ r with h4 | h4
      · rw [← hT₀ r h4]; exact h
      · exact adv.crashed_mono ω h4 h
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2 T₀ ht⟩, h3⟩
  -- finitely many lottery rounds
  have hfin : ¬ ∃ᶠ t in Filter.atTop, W ω t := by
    intro hio
    obtain ⟨t, ht, -, h1⟩ := (Filter.frequently_atTop.1 (hω hio (T₀ + 1) (n + 2))) (T₀ + 1)
    have h0 : ∀ t ≤ T₀ + 1, streak W T (T₀ + 1) ω t = 0 := by
      intro t ht
      cases t with
      | zero => rfl
      | succ t => simp only [streak]; rw [ite_eq_left (by omega)]
    have h2 : ∀ t, T₀ + 1 ≤ t → phi m (run ω t) + streak W T (T₀ + 1) ω t ≤ n + 1 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => rw [h0 _ le_rfl]; exact phi_le m _
      | succ t ht ih =>
        have hnl : ¬ t < T₀ + 1 := by omega
        by_cases hWt : W ω t
        · by_cases hb : nowBits t ω = T ω t
          · -- a round with exactly one winner
            have hwin := (hact t (by omega) _).2 hWt.choose_spec
            have hbit : ∀ i, nowBits t ω i = true ↔ i = hWt.choose := by
              intro i
              rw [hb]
              simp only [T, pick, decide_eq_true_eq]
              exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hWt, h⟩⟩
            have := phi_good hK hm hn (hspread ω t) (hstep ω t) hwin.1 hwin.2
              ((hbit _).2 rfl) fun i _ hi _ => by
                by_contra h
                exact hi ((hbit i).1 (by simpa using h))
            simp only [streak, ite_eq_right hnl, ite_eq_left hWt, ite_eq_left hb]
            omega
          · simp only [streak, ite_eq_right hnl, ite_eq_left hWt, ite_eq_right hb]
            exact phi_le m _
        · have := phi_quiet hK hm hn (hspread ω t) (hstep ω t) fun i hi h =>
            absurd ⟨i, (hact t (by omega) i).1 ⟨hi, h⟩⟩ hWt
          simp only [streak, ite_eq_right hnl, ite_eq_right hWt]
          omega
    have := h2 t ht
    omega
  rw [Filter.not_frequently, Filter.eventually_atTop] at hfin
  obtain ⟨N₀, hN₀⟩ := hfin
  set N := max N₀ (T₀ + 1) with hN
  have hN1 : N₀ ≤ N := le_max_left _ _
  have hN2 : T₀ + 1 ≤ N := le_max_right _ _
  have hTN : ∀ t ≥ N, adv.crashed ω t = adv.crashed ω N := fun t ht => by
    rw [hT₀ t (by omega), hT₀ N (by omega)]
  rcases (Set.toFinite (correct adv ω)).toFinset.eq_empty_or_nonempty with he | hne
  · rw [he]
    exact goal_empty (by omega) (by rw [hn]; exact Nat.le_mul_of_pos_left m (by omega)) _
  · refine goal_of_shift (N := N) (ends_quiet hK hm hn (act := fun t => adv.active ω (N + t))
      (β := fun t => nowBits (N + t) ω) (fun t => hstep ω (N + t)) (fun t => hspread ω (N + t))
      (fun t i hi h => hN₀ (N + t) (by omega) ⟨i, (hact (N + t) (by omega) i).1 ⟨hi, h⟩⟩) hne ?_)
    exact fun i hi U => fair_active hf hTN ((mem_correct hTN i).1 hi) U

/-- **[Efrima2009Partition] Proposition 2.18 against the adversary that sees the choices**: for
every number `K` of groups one oblivious coin program partitions, with probability 1, every team
`n` with `K ∣ n` from every start with distinct positions, in the no-compass SSYNC model with
non-rigid moves, against every fair adaptive adversary that sees the choices made, with at most
`n` crashes. -/
theorem randomized_partition : ∀ K : ℕ, SolvesASc .strong .unlimited (.nonRigid 1)
    (fun n => n) (fun n s => Function.Injective s ∧ K ∣ n)
    (fun n S c => GoalPartitionFaulty K (n / K) (Set.toFinite S).toFinset c) := by
  intro K
  refine ⟨prog (rule K), fun n s hs adv hf _ hv => ProbOne.of_ae ?_⟩
  have hn : 0 < n := by
    obtain ⟨i, -⟩ := (hf fun _ => false).2 0
    exact i.pos
  obtain ⟨hinj, m, hm⟩ := hs
  have hKm : 0 < K * m := by omega
  have hK : 0 < K := Nat.pos_of_mul_pos_right hKm
  have hm0 : 0 < m := Nat.pos_of_mul_pos_left hKm
  rcases Nat.lt_or_ge 1 K with h2 | h2
  · have := many_groups h2 hm0 hm s hinj hf hv
    beta_reduce
    rwa [show n / K = m by rw [hm, Nat.mul_div_cancel_left _ hK]]
  · obtain rfl : K = 1 := by omega
    beta_reduce
    rw [Nat.div_one]
    exact Filter.Eventually.of_forall fun ω => one_group hn s hf ω

/-! ## Sanity: an admitted start, a failing program -/

/-- **A failing program**: the idle program does not bring two robots at distinct points together
(`K = 1`), against any adversary without crashes. -/
theorem idle_fails (s : Config 2) (hs : Function.Injective s) (adv : AdaptAdv 2)
    (hc : ∀ ω t, adv.crashed ω t = ∅) :
    ¬ ProbOne (coinLaw 2) (fun ω => GoalPartitionFaulty 1 (2 / 1)
      (Set.toFinite (correct adv ω)).toFinset
      (adaptRun .unlimited (.nonRigid 1) (idle .strong) s adv ω)) := by
  rintro ⟨S, hS, hm, hG⟩
  have hne : S.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; rintro rfl; simp at hm
  obtain ⟨ω, hω⟩ := hne
  obtain ⟨η, -, g, -, hp, -⟩ := hG ω hω
  have hd : 0 < dist (s 0) (s 1) := dist_pos.2 fun h => absurd (hs h) (by decide)
  obtain ⟨T, hT⟩ := hp _ hd
  have := hT T le_rfl 0 (by simp [correct, hc]) 1 (by simp [correct, hc]) (Subsingleton.elim _ _)
  rw [adaptRun_idle] at this
  exact lt_irrefl _ this

/-- **An admitted start and adversary**: two robots at distinct points, all robots active in every
round, no crash; every premise of the theorem holds, for every program. -/
theorem admitted_start (A : CoinProgram .strong) : ∃ s : Config 2,
    (Function.Injective s ∧ 1 ∣ 2) ∧ (fsyncAdv 2).Fair ∧ CrashBound (fun n => n) (fsyncAdv 2) ∧
      SeesChoices .unlimited (.nonRigid 1) A s (fsyncAdv 2) := by
  refine ⟨fun i => EuclideanSpace.single 0 (i : ℝ), ⟨fun i l h => ?_, one_dvd _⟩,
    fsyncAdv_fair (by norm_num), fsyncAdv_crashBound _ 2,
    fun _ _ _ _ => ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩
  have := congrArg (fun p : P => p 0) h
  exact Fin.ext (by simpa using this)

end End

end

end MobilityMatters.Survey.KGrouping.RandomizedSsyncRows
