module

public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseSwap
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseThree
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargeFreeze

@[expose] public section

/-!
# Datta et al. (2013), Theorem 3.1, border robots only step in, five or more robots: first missing inward move at x, no outward move, k ≥ 2x+2, no G(x) but D(x)

Subtask of hub task 78 (`DenseInLarge.lean`).  Case of the written proof
`proof/datta2013-dense-in-large.md`, §3D, with the endings of §2 and §4.  Notation of that proof: `B(b)` an inward move of an
end `b`-tower next to a singleton, `A(b)` an outward one, `G(b)` / `D(b)` a singleton next to a `b`-tower
moving towards / away from it.  Start with one block on nodes `0 … k-1`; node `k` is never visited.

**Method: count-level schedules.**  A configuration is described by its counts `f : ℕ → ℕ` on the
nodes `0 … k-1` (`Rep f p`: the robots of `p` are on those nodes with those counts, any
labelling).  A round is given by the numbers `l v`, `r v` of robots of node `v` that step left /
right (`Spec`, each move allowed by the view `(lv f v, f v, f (v+1))` under one of the two
orientations).  `step_real` realises such a round for *every* labelling, activating a requested
robot when its node has a mover or allows staying, and the counts become `upd f l r`.  Hence a
class "counts equal `F`" with, for every occupied node, a round serving it that returns to `F`
is recurrent (`defeats_of_cycles`, through `FairRuns.exists_fair_run`), and a count pattern where
every occupied node allows staying is a freeze (`defeats_of_freeze`, through
`DenseThree.defeats_of_frozen`).  Every configuration is on `[0, k-1]`, so node `k` (`k < n`) is
never visited.

**The construction (§3D).**  `B(1), …, B(x-1)` (`hlow`) compress the block to `S_x`
(`compress`).  If `k = 2x+2`, the two singletons exchange by `D(x)` (`swap_leaf`).  Otherwise both
border singletons step inward by `D(x)` (`peel`): the two end `x`-towers become *peeled towers*
(`ChainL`, `ChainR`: isolated `x`-towers, consecutive ones `x ≥ 2` apart) and the remaining
`c = k - 2x` robots form a `3`-tower or `S_2` of a block two nodes inside.  `B(2), …` compress it
again, and this repeats (`loop`) until `c ≤ 2x+2`: a `(2a+1)`-tower (`odd_leaf`; it stays, or `a`
robots go to each side and `B(a)`, or `D(x)` when `a = 1`, return them), two adjacent `a`-towers
(`even_leaf`; stay, or `a-1` robots of each go out and `B(a-1)` / `D(x)` return, or one robot of
each exchanges), `(x,1,x)` (`sec4_leaf`; the singleton stays, or joins a tower, which returns one
robot or stays while the right `x`-tower joins the right peeled towers), or `S_x` with two
singletons (`swap_leaf`).  The peeled towers have view `(0,x,0)`: they stay if `R 0 x 0 = none`,
otherwise all left ones step left and all right ones step right, then back (`bounce`, the
whole-prefix excursion of the written proof).  `leaf` combines the central part with the peeled
towers into a freeze or a fair recurrence.  `hX`, `hY`, `hM`, `¬ G(x)` and `n < 2k` are not used
(`B(1)` is `hlow 1`; untouched robots are simply not activated).

This is the two-sided peeling of the written proof's §3D (peeled towers on both sides, spacing `x`),
not the one-sided plan `ownscratch/task84/PLAN.md`; the count-level machinery is self-contained,
and `R 0 x 1 = R 1 x 0 = none` comes from `DenseInLargeFreeze.opt_none`.

| source | Lean name | status |
|---|---|---|
| [Datta2013Local] Lemmas 3.5-3.8 (repaired), this case | `peelAway` | PROVED |
| one round realised for any labelling | `step_real` | PROVED (helper) |
| recurrent count class / freeze at the count level | `defeats_of_cycles`, `defeats_of_freeze` | PROVED (helper) |
| §3D peeling round; repeated peeling | `peel`, `loop` | PROVED (helper) |
| §2 endings, §4, §3D two singletons; peeled-group excursion | `odd_leaf`, `even_leaf`, `sec4_leaf`, `swap_leaf`, `bounce` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargePeelAway

open MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns

/-- The number of robots on the node to the left of `v` (none to the left of node `0`). -/
def lv (f : ℕ → ℕ) (v : ℕ) : ℕ := if v = 0 then 0 else f (v - 1)

/-- A robot with the view `(a, b, c)` (left, own, right) can step left. -/
def LOK (R : ℕ → ℕ → ℕ → Option Bool) (a b c : ℕ) : Prop := R a b c = some false ∨ R c b a = some true
/-- A robot with the view `(a, b, c)` can step right. -/
def ROK (R : ℕ → ℕ → ℕ → Option Bool) (a b c : ℕ) : Prop := R a b c = some true ∨ R c b a = some false
/-- A robot with the view `(a, b, c)` can be activated and stay. -/
def SOK (R : ℕ → ℕ → ℕ → Option Bool) (a b c : ℕ) : Prop := R a b c = none ∨ R c b a = none

/-- The counts after `l v` robots of node `v` step left and `r v` step right. -/
def upd (f l r : ℕ → ℕ) (v : ℕ) : ℕ := f v - l v - r v + lv r v + l (v + 1)

/-- A count-level round: the moves `l`, `r` are allowed by the views of `f`, inside `[0, k-1]`. -/
structure Spec (R : ℕ → ℕ → ℕ → Option Bool) (k : ℕ) (f l r : ℕ → ℕ) : Prop where
  le : ∀ v, l v + r v ≤ f v
  lok : ∀ v, 0 < l v → 1 ≤ v ∧ LOK R (lv f v) (f v) (f (v + 1))
  rok : ∀ v, 0 < r v → v + 1 < k ∧ ROK R (lv f v) (f v) (f (v + 1))

/-- The positions `p` are on the nodes `0, …, k-1` with the counts `f`. -/
def Rep {n k : ℕ} (f : ℕ → ℕ) (p : Fin k → ZMod n) : Prop :=
  ∃ q : Fin k → ℕ, (∀ i, q i < k) ∧ p = (fun i => (q i : ZMod n)) ∧
    ∀ v, (Finset.univ.filter (fun i => q i = v)).card = f v

theorem cnt_rep {n k : ℕ} (hk : k < n) (f : ℕ → ℕ) (q : Fin k → ℕ) (hq : ∀ i, q i < k)
    (hf : ∀ v, (Finset.univ.filter (fun i => q i = v)).card = f v) (v : ℕ) (hv : v < n) :
    DenseSwap.cnt (fun i => (q i : ZMod n)) (v : ZMod n) = f v := by
  rw [← hf v]
  unfold DenseSwap.cnt
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact DenseSwap.natCast_inj_of_lt (by have := hq i; omega) hv h
  · intro h; rw [h]

theorem zero_of_ge {k : ℕ} (f : ℕ → ℕ) (q : Fin k → ℕ) (hq : ∀ i, q i < k)
    (hf : ∀ v, (Finset.univ.filter (fun i => q i = v)).card = f v) (v : ℕ) (hv : k ≤ v) :
    f v = 0 := by
  rw [← hf v, Finset.card_eq_zero]
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  have := hq i; omega

/-- The view of a robot on node `u` of a represented configuration. -/
theorem view_rep {n k : ℕ} (hk : k < n) (f : ℕ → ℕ) (q : Fin k → ℕ) (hq : ∀ i, q i < k)
    (hf : ∀ v, (Finset.univ.filter (fun i => q i = v)).card = f v) (u : ℕ) (hu : u < k) :
    DenseSwap.cnt (fun i => (q i : ZMod n)) ((u : ZMod n) - 1) = lv f u ∧
    DenseSwap.cnt (fun i => (q i : ZMod n)) (u : ZMod n) = f u ∧
    DenseSwap.cnt (fun i => (q i : ZMod n)) ((u : ZMod n) + 1) = f (u + 1) := by
  refine ⟨?_, cnt_rep hk f q hq hf u (by omega), ?_⟩
  · unfold lv
    split_ifs with h0
    · subst h0
      have e : ((0 : ℕ) : ZMod n) - 1 = ((n - 1 : ℕ) : ZMod n) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      rw [e, cnt_rep hk f q hq hf _ (by omega)]
      exact zero_of_ge f q hq hf _ (by omega)
    · have e : (u : ZMod n) - 1 = ((u - 1 : ℕ) : ZMod n) := by
        rw [Nat.cast_sub (by omega : 1 ≤ u)]; simp
      rw [e, cnt_rep hk f q hq hf _ (by omega)]
  · have e : (u : ZMod n) + 1 = ((u + 1 : ℕ) : ZMod n) := by simp
    rw [e, cnt_rep hk f q hq hf _ (by omega)]

/-- Choose `m` robots out of `S`, including `i` when possible. -/
theorem exists_sel {k : ℕ} (S : Finset (Fin k)) (m : ℕ) (hm : m ≤ S.card) (i : Fin k) :
    ∃ T ⊆ S, T.card = m ∧ (i ∈ S → 0 < m → i ∈ T) := by
  classical
  by_cases hi : i ∈ S ∧ 0 < m
  · have h1 : m - 1 ≤ (S.erase i).card := by rw [Finset.card_erase_of_mem hi.1]; omega
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq h1
    have hiT : i ∉ T := fun h => by have := hT h; simp at this
    refine ⟨insert i T, ?_, ?_, fun _ _ => Finset.mem_insert_self _ _⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi.1
      · exact Finset.mem_of_mem_erase (hT hj)
    · rw [Finset.card_insert_of_notMem hiT]; omega
  · obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hm
    exact ⟨T, hT, hTc, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩

theorem card_filter_eq_sum {k : ℕ} (P : Fin k → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ∑ j, if P j then 1 else 0 := by
  rw [Finset.card_filter]

/-- **One round, realised for any labelling**: from positions with the counts `f`, the moves
`l`, `r` give positions with the counts `upd f l r`; a robot on a node where some robot moves or
where staying is allowed is activated; if some robot moves, the positions change. -/
theorem step_real {n k : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool) (f l r : ℕ → ℕ)
    (hs : Spec R k f l r) (p : Fin k → ZMod n) (hp : Rep f p) (i : Fin k) :
    ∃ s : Finset (Fin k) × (Fin k → Bool), Rep (upd f l r) (ringNext R p s.1 s.2) ∧
      (∀ v, v < k → p i = (v : ZMod n) →
        (0 < l v + r v ∨ SOK R (lv f v) (f v) (f (v + 1))) → i ∈ s.1) ∧
      ((∃ v, 0 < l v + r v) → ringNext R p s.1 s.2 ≠ p) := by
  classical
  obtain ⟨q, hq, rfl, hf⟩ := hp
  -- the robots of each node, the movers and the left movers
  have hT : ∀ v, ∃ T ⊆ Finset.univ.filter (fun j => q j = v), T.card = l v + r v ∧
      (q i = v → 0 < l v + r v → i ∈ T) := by
    intro v
    obtain ⟨T, h1, h2, h3⟩ := exists_sel (Finset.univ.filter (fun j => q j = v)) (l v + r v)
      (by rw [hf]; exact hs.le v) i
    exact ⟨T, h1, h2, fun h h' => h3 (by simp [h]) h'⟩
  choose T hTS hTc hTi using hT
  have hL : ∀ v, ∃ L ⊆ T v, L.card = l v := fun v =>
    Finset.exists_subset_card_eq (by rw [hTc]; omega)
  choose L hLT hLc using hL
  let isL : Fin k → Prop := fun j => j ∈ L (q j)
  let isR : Fin k → Prop := fun j => j ∈ T (q j) ∧ j ∉ L (q j)
  have hTq : ∀ v j, j ∈ T v → q j = v := fun v j h => by
    have := hTS v h; simpa using this
  let nq : Fin k → ℕ := fun j => if isL j then q j - 1 else if isR j then q j + 1 else q j
  -- counts of the classes on a node
  have cL : ∀ v, (Finset.univ.filter (fun j => q j = v ∧ isL j)).card = l v := by
    intro v; rw [← hLc v]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isL]
    constructor
    · rintro ⟨rfl, h⟩; exact h
    · intro h; have := hTq v j (hLT v h); subst this; exact ⟨rfl, h⟩
  have cR : ∀ v, (Finset.univ.filter (fun j => q j = v ∧ isR j)).card = r v := by
    intro v
    have : Finset.univ.filter (fun j => q j = v ∧ isR j) = T v \ L v := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isR, Finset.mem_sdiff]
      constructor
      · rintro ⟨rfl, h⟩; exact h
      · intro h; have := hTq v j h.1; subst this; exact ⟨rfl, h⟩
    rw [this, Finset.card_sdiff_of_subset (hLT v), hTc, hLc]; omega
  have cS : ∀ v, (Finset.univ.filter (fun j => q j = v ∧ ¬ isL j ∧ ¬ isR j)).card =
      f v - l v - r v := by
    intro v
    have hsum : f v = (Finset.univ.filter (fun j => q j = v ∧ isL j)).card +
        (Finset.univ.filter (fun j => q j = v ∧ isR j)).card +
        (Finset.univ.filter (fun j => q j = v ∧ ¬ isL j ∧ ¬ isR j)).card := by
      rw [← hf v, card_filter_eq_sum, card_filter_eq_sum, card_filter_eq_sum, card_filter_eq_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hLR : isL j → ¬ isR j := fun h h' => h'.2 h
      by_cases h1 : q j = v <;> by_cases h2 : isL j <;> by_cases h3 : isR j <;> simp_all
    rw [cL, cR] at hsum; omega
  have hnq : ∀ j, nq j < k := by
    intro j
    simp only [nq]
    split_ifs with h1 h2
    · have := hq j; omega
    · have hr : 0 < r (q j) := by
        rw [← cR (q j)]; exact Finset.card_pos.mpr ⟨j, by simp [h2]⟩
      exact (hs.rok _ hr).1
    · exact hq j
  -- the round
  let act : Finset (Fin k) := Finset.univ.filter (fun j => isL j ∨ isR j ∨
    (j = i ∧ SOK R (lv f (q i)) (f (q i)) (f (q i + 1))))
  have hmoves : ∀ j ∈ act, ∃ o, DenseSwap.rdest R (fun i => (q i : ZMod n)) j o = (nq j : ZMod n) := by
    intro j hj
    obtain ⟨v1, v2, v3⟩ := view_rep (n := n) hk f q hq hf (q j) (hq j)
    have mo := DenseThree.move_opts R (fun i => (q i : ZMod n)) j _ _ _ v1 v2 v3
    simp only [act, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_cases h1 : isL j
    · have hl : 0 < l (q j) := by
        rw [← cL (q j)]; exact Finset.card_pos.mpr ⟨j, by simp [h1]⟩
      obtain ⟨hv1, hok⟩ := hs.lok _ hl
      obtain ⟨o, ho⟩ := mo.2.2 hok
      refine ⟨o, ?_⟩
      rw [ho]; simp only [nq, h1, ite_true]
      rw [Nat.cast_sub hv1]; simp
    by_cases h2 : isR j
    · have hr : 0 < r (q j) := by
        rw [← cR (q j)]; exact Finset.card_pos.mpr ⟨j, by simp [h2]⟩
      obtain ⟨_, hok⟩ := hs.rok _ hr
      obtain ⟨o, ho⟩ := mo.2.1 hok
      refine ⟨o, ?_⟩
      rw [ho]; simp only [nq, h1, h2, ite_true, ite_false]; simp
    · rcases hj with h | h | ⟨rfl, hok⟩
      · exact absurd h h1
      · exact absurd h h2
      obtain ⟨o, ho⟩ := mo.1 hok
      refine ⟨o, ?_⟩
      rw [ho]; simp only [nq, h1, h2, ite_false]
  have hout : ∀ j ∉ act, (nq j : ZMod n) = (q j : ZMod n) := by
    intro j hj
    simp only [act, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
    simp only [nq, hj.1, hj.2.1, ite_false]
  have hround : ∃ o : Fin k → Bool,
      ringNext R (fun i => (q i : ZMod n)) act o = fun j => (nq j : ZMod n) := by
    refine ⟨fun j => if h : j ∈ act then (hmoves j h).choose else true, ?_⟩
    funext j
    rw [DenseSwap.ringNext_eq]
    by_cases hj : j ∈ act
    · simp only [hj, ↓reduceIte, ↓reduceDIte]
      exact (hmoves j hj).choose_spec
    · simp only [hj, ↓reduceIte]
      exact (hout j hj).symm
  obtain ⟨o, ho⟩ := hround
  refine ⟨(act, o), ?_, ?_, ?_⟩
  · refine ⟨nq, hnq, ho, ?_⟩
    intro w
    -- the robots ending on `w`
    have hsplit : (Finset.univ.filter (fun j => nq j = w)).card =
        (Finset.univ.filter (fun j => q j = w ∧ ¬ isL j ∧ ¬ isR j)).card +
        (Finset.univ.filter (fun j => q j + 1 = w ∧ isR j)).card +
        (Finset.univ.filter (fun j => q j = w + 1 ∧ isL j)).card := by
      rw [card_filter_eq_sum, card_filter_eq_sum, card_filter_eq_sum, card_filter_eq_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hLR : isL j → ¬ isR j := fun h h' => h'.2 h
      have hL1 : isL j → 1 ≤ q j := by
        intro h
        have hl : 0 < l (q j) := by
          rw [← cL (q j)]; exact Finset.card_pos.mpr ⟨j, by simp [h]⟩
        exact (hs.lok _ hl).1
      simp only [nq]
      by_cases h2 : isL j
      · have := hL1 h2
        by_cases h1 : q j - 1 = w
        · simp [h2, h1, hLR h2]; omega
        · simp [h2, h1, hLR h2]; omega
      · by_cases h3 : isR j
        · by_cases h1 : q j + 1 = w
          · simp [h2, h3, h1]
          · simp [h2, h3, h1]
        · by_cases h1 : q j = w
          · simp [h2, h3, h1]
          · simp [h2, h3, h1]
    have hR' : (Finset.univ.filter (fun j => q j + 1 = w ∧ isR j)).card = lv r w := by
      unfold lv
      split_ifs with h0
      · rw [Finset.card_eq_zero]; ext j; simp; omega
      · rw [← cR (w - 1)]; congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h, h'⟩; exact ⟨by omega, h'⟩
        · rintro ⟨h, h'⟩; exact ⟨by omega, h'⟩
    rw [hsplit, cS, hR', cL]
    rfl
  · intro v hv hiv hsv
    have hqi : q i = v := DenseSwap.natCast_inj_of_lt (by have := hq i; omega) (by omega) hiv
    simp only [act, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hsv with h | h
    · have := hTi v hqi h
      by_cases h1 : isL i
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨by rw [hqi]; exact this, h1⟩)
    · refine Or.inr (Or.inr ?_)
      exact (by rw [hqi]; exact h)
  · rintro ⟨v, hv⟩ heq
    rw [← hTc v] at hv
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hv
    have hqj := hTq v j hj
    have h2 : (nq j : ZMod n) = (q j : ZMod n) := by
      have := congrFun heq j
      rw [ho] at this
      exact this
    have h3 := DenseSwap.natCast_inj_of_lt (hnq j |>.trans hk) (hq j |>.trans hk) h2
    simp only [nq] at h3
    by_cases hl : isL j
    · simp only [hl, ite_true] at h3
      have hl' : 0 < l (q j) := by
        rw [← cL (q j)]; exact Finset.card_pos.mpr ⟨j, by simp [hl]⟩
      have := (hs.lok _ hl').1; omega
    · have hr : isR j := ⟨by rw [hqj]; exact hj, by rw [hqj]; exact fun h => hl (by simp only [isL, hqj]; exact h)⟩
      simp only [hl, hr, ite_true, ite_false] at h3
      omega

/-- Count-level schedules. -/
inductive Reach (R : ℕ → ℕ → ℕ → Option Bool) (k : ℕ) : (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | refl (f : ℕ → ℕ) : Reach R k f f
  | step (f l r g : ℕ → ℕ) : Spec R k f l r → Reach R k (upd f l r) g → Reach R k f g

theorem Reach.trans {R : ℕ → ℕ → ℕ → Option Bool} {k : ℕ} {f g h : ℕ → ℕ}
    (h1 : Reach R k f g) (h2 : Reach R k g h) : Reach R k f h := by
  induction h1 with
  | refl => exact h2
  | step f l r g hs _ ih => exact Reach.step f l r h hs (ih h2)

theorem reach_one {R : ℕ → ℕ → ℕ → Option Bool} {k : ℕ} {f l r g h : ℕ → ℕ}
    (hs : Spec R k f l r) (he : upd f l r = g) (h2 : Reach R k g h) : Reach R k f h :=
  Reach.step f l r h hs (he ▸ h2)

theorem rep_ink {n k : ℕ} {f : ℕ → ℕ} {p : Fin k → ZMod n} (hp : Rep f p) (hk : k < n) (i : Fin k) :
    p i ≠ (k : ZMod n) := by
  obtain ⟨q, hq, rfl, -⟩ := hp
  intro h
  have := DenseSwap.natCast_inj_of_lt (hq i |>.trans hk) hk h
  have := hq i; omega

theorem reach_real {n k : ℕ} (hk : k < n) (hk1 : 1 ≤ k) (R : ℕ → ℕ → ℕ → Option Bool) {f g : ℕ → ℕ}
    (h : Reach R k f g) : ∀ p : Fin k → ZMod n, Rep f p →
      ∃ L : List (Finset (Fin k) × (Fin k → Bool)), Rep g (exec (ringNext R) p L) ∧
        ∀ m i, exec (ringNext R) p (L.take m) i ≠ (k : ZMod n) := by
  induction h with
  | refl f =>
    intro p hp
    refine ⟨[], hp, fun m i => ?_⟩
    simpa [exec] using rep_ink hp hk i
  | step f l r g hs _ ih =>
    intro p hp
    obtain ⟨s, hs1, -, -⟩ := step_real hk R f l r hs p hp ⟨0, hk1⟩
    obtain ⟨L, hL1, hL2⟩ := ih _ hs1
    refine ⟨s :: L, hL1, fun m i => ?_⟩
    cases m with
    | zero => simpa [exec] using rep_ink hp hk i
    | succ m => simpa [exec] using hL2 m i

/-- The start: one robot on each of the nodes `0, …, k-1`. -/
def blockCnt (k : ℕ) (v : ℕ) : ℕ := if v < k then 1 else 0

theorem rep_block {n k : ℕ} :
    Rep (blockCnt k) (fun j : Fin k => ((j.val : ℕ) : ZMod n)) := by
  refine ⟨fun j => j.val, fun j => j.isLt, rfl, fun v => ?_⟩
  unfold blockCnt
  split_ifs with h
  · rw [Finset.card_eq_one]; exact ⟨⟨v, h⟩, by ext j; simp [Fin.ext_iff]⟩
  · rw [Finset.card_eq_zero]; ext j; simp; have := j.isLt; omega

/-- **Recurrence at the count level**: from the block the counts reach `F`; for each occupied node
`v` of `F` a round from `F` serves the robots of `v` (a robot of `v` moves or `v` allows staying),
moves some robot, and the counts return to `F`.  Then the scheduler defeats the rule. -/
theorem defeats_of_cycles {n k : ℕ} (hk : k < n) (hk1 : 1 ≤ k) (R : ℕ → ℕ → ℕ → Option Bool)
    (F : ℕ → ℕ) (h0 : Reach R k (blockCnt k) F)
    (hcyc : ∀ v, v < k → 0 < F v → ∃ l r : ℕ → ℕ, Spec R k F l r ∧
      (0 < l v + r v ∨ SOK R (lv F v) (F v) (F (v + 1))) ∧ (∃ w, 0 < l w + r w) ∧
      Reach R k (upd F l r) F) : Defeats n k R := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  obtain ⟨L₀, hL₀, -⟩ := reach_real hk hk1 R h0 _ (rep_block (n := n))
  obtain ⟨pos, act, orient, hp0, hstep, hfair, hchange⟩ :=
    exists_fair_run (ringNext (n := n) (k := k) R) (fun p => Rep F p)
      (fun p hp i => by
        obtain ⟨q, hq, hpq, hf⟩ := hp
        have hFi : 0 < F (q i) := by
          rw [← hf]; exact Finset.card_pos.mpr ⟨i, by simp⟩
        obtain ⟨l, r, hs, hsv, hmv, hback⟩ := hcyc (q i) (hq i) hFi
        obtain ⟨s, hs1, hs2, hs3⟩ := step_real hk R F l r hs p ⟨q, hq, hpq, hf⟩ i
        obtain ⟨L, hL, -⟩ := reach_real hk hk1 R hback _ hs1
        refine ⟨[], s, L, ?_, ⟨s, by simp, hs2 (q i) (hq i) (by rw [hpq]) hsv⟩, ?_⟩
        · simpa [exec] using hL
        · simpa [exec] using hs3 hmv)
      _ L₀ hL₀
  refine ⟨_, ?_, pos, act, orient, hp0, hstep, hfair, ?_⟩
  · intro i j h
    exact Fin.ext (DenseSwap.natCast_inj_of_lt (i.isLt.trans hk) (j.isLt.trans hk) h)
  · rintro ⟨-, T, hT⟩
    obtain ⟨t, ht, hne⟩ := hchange T
    exact hne (by rw [hT (t + 1) (by omega), hT t ht])

/-- **Freeze at the count level**: from the block the counts reach `F`, and every occupied node of
`F` allows staying; node `k` is never visited. -/
theorem defeats_of_freeze {n k : ℕ} (hk : k < n) (hk1 : 1 ≤ k) (R : ℕ → ℕ → ℕ → Option Bool)
    (F : ℕ → ℕ) (h0 : Reach R k (blockCnt k) F)
    (hst : ∀ v, v < k → 0 < F v → SOK R (lv F v) (F v) (F (v + 1))) : Defeats n k R := by
  classical
  obtain ⟨L₀, hL₀, hpre⟩ := reach_real hk hk1 R h0 _ (rep_block (n := n))
  obtain ⟨q, hq, hpq, hf⟩ := hL₀
  have hstay : ∀ j, ∃ o, DenseSwap.rdest R (exec (ringNext R) (fun j : Fin k => ((j.val : ℕ) : ZMod n)) L₀) j o =
      exec (ringNext R) (fun j : Fin k => ((j.val : ℕ) : ZMod n)) L₀ j := by
    intro j
    rw [hpq]
    obtain ⟨v1, v2, v3⟩ := view_rep (n := n) hk F q hq hf (q j) (hq j)
    have hFj : 0 < F (q j) := by rw [← hf]; exact Finset.card_pos.mpr ⟨j, by simp⟩
    exact (DenseThree.move_opts R (fun i => (q i : ZMod n)) j _ _ _ v1 v2 v3).1 (hst _ (hq j) hFj)
  refine DenseThree.defeats_of_frozen R _ ?_ L₀ (fun j => (hstay j).choose) ?_ (k : ZMod n) hpre
  · intro i j h
    exact Fin.ext (DenseSwap.natCast_inj_of_lt (i.isLt.trans hk) (j.isLt.trans hk) h)
  · funext j
    rw [DenseSwap.ringNext_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    exact (hstay j).choose_spec

/-! ### Configurations: peeled towers on the left and on the right, and a central part -/

/-- The peeled `x`-towers on the left of node `o`: isolated, on nodes `1, …, o-1`. -/
structure ChainL (x o : ℕ) (h : ℕ → ℕ) : Prop where
  val : ∀ v, h v = 0 ∨ h v = x
  supp : ∀ v, o ≤ v → h v = 0
  pos : ∀ v, 0 < h v → 1 ≤ v
  iso : ∀ v, 0 < h v → h (v + 1) = 0

/-- The peeled `x`-towers on the right: isolated, on nodes `k-o, …, k-2`. -/
structure ChainR (x k o : ℕ) (h : ℕ → ℕ) : Prop where
  val : ∀ v, h v = 0 ∨ h v = x
  supp : ∀ v, v + o < k → h v = 0
  top : ∀ v, 0 < h v → v + 2 ≤ k
  iso : ∀ v, 0 < h v → h (v + 1) = 0

/-- The central part lies on the nodes `oL+1, …, k-2-oR`. -/
def Sep (k oL oR : ℕ) (cen : ℕ → ℕ) : Prop := ∀ v, 0 < cen v → oL + 1 ≤ v ∧ v + oR + 2 ≤ k

/-- The configuration: left peeled towers, central part, right peeled towers. -/
def cfg (hL cen hR : ℕ → ℕ) (v : ℕ) : ℕ := hL v + cen v + hR v

theorem iso_pred {h : ℕ → ℕ} (iso : ∀ v, 0 < h v → h (v + 1) = 0) (v : ℕ) (hv : 1 ≤ v)
    (h1 : 0 < h (v - 1)) : h v = 0 := by
  have := iso (v - 1) h1; rwa [Nat.sub_add_cancel hv] at this

theorem iso_back {h : ℕ → ℕ} (iso : ∀ v, 0 < h v → h (v + 1) = 0) (v : ℕ) (hv : 1 ≤ v)
    (h1 : 0 < h v) : h (v - 1) = 0 := by
  by_contra hc
  have := iso_pred iso v hv (by omega); omega

theorem lok_zero (R : ℕ → ℕ → ℕ → Option Bool) (x : ℕ) (d : Bool) (hd : R 0 x 0 = some d) :
    LOK R 0 x 0 := by
  cases d
  · exact Or.inl hd
  · exact Or.inr hd

theorem rok_zero (R : ℕ → ℕ → ℕ → Option Bool) (x : ℕ) (d : Bool) (hd : R 0 x 0 = some d) :
    ROK R 0 x 0 := by
  cases d
  · exact Or.inr hd
  · exact Or.inl hd

/-- The view of a left peeled tower is `(0, x, 0)`. -/
theorem viewL {k x oL oR : ℕ} {hL cen hR : ℕ → ℕ} (cL : ChainL x oL hL) (cR : ChainR x k oR hR)
    (sep : Sep k oL oR cen) (hko : oL + oR + 2 ≤ k) (v : ℕ) (hv : 0 < hL v) :
    lv (cfg hL cen hR) v = 0 ∧ cfg hL cen hR v = x ∧ cfg hL cen hR (v + 1) = 0 := by
  have h1 := cL.pos v hv
  have h2 : v < oL := by by_contra hc; have := cL.supp v (by omega); omega
  have h3 := cL.val v
  have h4 := cL.iso v hv
  have h5 := iso_back cL.iso v h1 hv
  have s1 := sep (v - 1); have s2 := sep v; have s3 := sep (v + 1)
  have r1 := cR.supp (v - 1) (by omega); have r2 := cR.supp v (by omega)
  have r3 := cR.supp (v + 1) (by omega)
  unfold lv cfg
  refine ⟨?_, ?_, ?_⟩
  · split_ifs <;> omega
  · omega
  · omega

/-- The view of a right peeled tower is `(0, x, 0)`. -/
theorem viewR {k x oL oR : ℕ} {hL cen hR : ℕ → ℕ} (cL : ChainL x oL hL) (cR : ChainR x k oR hR)
    (sep : Sep k oL oR cen) (hko : oL + oR + 2 ≤ k) (v : ℕ) (hv : 0 < hR v) :
    lv (cfg hL cen hR) v = 0 ∧ cfg hL cen hR v = x ∧ cfg hL cen hR (v + 1) = 0 := by
  have h1 := cR.top v hv
  have h2 : k ≤ v + oR := by by_contra hc; have := cR.supp v (by omega); omega
  have h3 := cR.val v
  have h4 := cR.iso v hv
  have h5 := iso_back cR.iso v (by omega) hv
  have s1 := sep (v - 1); have s2 := sep v; have s3 := sep (v + 1)
  have r1 := cL.supp (v - 1) (by omega); have r2 := cL.supp v (by omega)
  have r3 := cL.supp (v + 1) (by omega)
  unfold lv cfg
  refine ⟨?_, ?_, ?_⟩
  · split_ifs <;> omega
  · omega
  · omega

/-- A round of the central part only. -/
theorem cen_step {hL cen hR cen' l r : ℕ → ℕ} (hle : ∀ v, l v + r v ≤ cen v)
    (hc : ∀ v, cen v - l v - r v + lv r v + l (v + 1) = cen' v) :
    upd (cfg hL cen hR) l r = cfg hL cen' hR := by
  funext v
  have := hle v; have := hc v
  unfold upd cfg
  omega

/-- A round of the central part that also adds peeled towers. -/
theorem cen_step2 {hL cen hR hL' cen' hR' l r eL eR : ℕ → ℕ} (hle : ∀ v, l v + r v ≤ cen v)
    (eqL : ∀ v, hL' v = hL v + eL v) (eqR : ∀ v, hR' v = hR v + eR v)
    (hc : ∀ v, cen v - l v - r v + lv r v + l (v + 1) = eL v + cen' v + eR v) :
    upd (cfg hL cen hR) l r = cfg hL' cen' hR' := by
  funext v
  have := hle v; have := hc v; have := eqL v; have := eqR v
  unfold upd cfg
  omega

/-- **The peeled towers bounce**: if an isolated `x`-tower moves, all left peeled towers step left
and all right ones step right, then all step back. -/
theorem bounce {k x oL oR : ℕ} (R : ℕ → ℕ → ℕ → Option Bool) {hL cen hR : ℕ → ℕ}
    (cL : ChainL x oL hL) (cR : ChainR x k oR hR)
    (sep : Sep k oL oR cen) (hko : oL + oR + 2 ≤ k) (d : Bool) (hd : R 0 x 0 = some d) :
    Spec R k (cfg hL cen hR) hL hR ∧ Reach R k (upd (cfg hL cen hR) hL hR) (cfg hL cen hR) := by
  have hF1 : upd (cfg hL cen hR) hL hR = fun v => cen v + lv hR v + hL (v + 1) := by
    funext v; unfold upd cfg; omega
  refine ⟨⟨fun v => by unfold cfg; omega, fun v hv => ?_, fun v hv => ?_⟩, ?_⟩
  · obtain ⟨e1, e2, e3⟩ := viewL cL cR sep hko v hv
    exact ⟨cL.pos v hv, by rw [e1, e2, e3]; exact lok_zero R x d hd⟩
  · obtain ⟨e1, e2, e3⟩ := viewR cL cR sep hko v hv
    exact ⟨by have := cR.top v hv; omega, by rw [e1, e2, e3]; exact rok_zero R x d hd⟩
  rw [hF1]
  refine reach_one (l := lv hR) (r := fun v => hL (v + 1)) ⟨fun v => by omega, ?_, ?_⟩ ?_
    (Reach.refl _)
  · intro v hv
    have hv1 : 1 ≤ v := by unfold lv at hv; split_ifs at hv with h; omega; omega
    have hRv : 0 < hR (v - 1) := by unfold lv at hv; simpa [show v ≠ 0 by omega] using hv
    have t1 := cR.top (v - 1) hRv
    have t2 : k ≤ v - 1 + oR := by by_contra hc; have := cR.supp (v - 1) (by omega); omega
    have t3 := cR.val (v - 1)
    have t4 := iso_pred cR.iso v hv1 hRv
    have t5 : 1 ≤ v - 1 → hR (v - 1 - 1) = 0 := fun h => iso_back cR.iso (v - 1) h hRv
    have s1 := sep (v - 1); have s2 := sep v; have s3 := sep (v + 1)
    have r1 := cL.supp v (by omega); have r2 := cL.supp (v + 1) (by omega)
    have r3 := cL.supp (v + 1 + 1) (by omega)
    refine ⟨hv1, ?_⟩
    have a1 : lv (fun v => cen v + lv hR v + hL (v + 1)) v = 0 := by
      unfold lv; simp only [show v ≠ 0 by omega, ite_false, Nat.sub_add_cancel hv1]
      split_ifs <;> omega
    have a2 : cen v + lv hR v + hL (v + 1) = x := by
      unfold lv; simp only [show v ≠ 0 by omega, ite_false]; omega
    have a3 : cen (v + 1) + lv hR (v + 1) + hL (v + 1 + 1) = 0 := by
      unfold lv; simp only [show v + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel]; omega
    rw [a1, a2, a3]; exact lok_zero R x d hd
  · intro v hv
    have t1 := cL.pos (v + 1) hv
    have t2 : v + 1 < oL := by by_contra hc; have := cL.supp (v + 1) (by omega); omega
    have t3 := cL.val (v + 1)
    have t4 := cL.iso (v + 1) hv
    have t5 : 1 ≤ v → hL v = 0 := fun _ => by
      have := iso_back cL.iso (v + 1) (by omega) hv; simpa using this
    have s1 := sep (v - 1); have s2 := sep v; have s3 := sep (v + 1)
    have r1 := cR.supp (v - 1 - 1) (by omega); have r2 := cR.supp (v - 1) (by omega)
    have r3 := cR.supp v (by omega)
    refine ⟨by omega, ?_⟩
    have a1 : lv (fun v => cen v + lv hR v + hL (v + 1)) v = 0 := by
      unfold lv
      by_cases h0 : v = 0
      · simp [h0]
      · simp only [h0, ite_false, Nat.sub_add_cancel (show 1 ≤ v by omega)]
        split_ifs <;> omega
    have a2 : cen v + lv hR v + hL (v + 1) = x := by
      unfold lv; split_ifs <;> omega
    have a3 : cen (v + 1) + lv hR (v + 1) + hL (v + 1 + 1) = 0 := by
      unfold lv; simp only [show v + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel]; omega
    rw [a1, a2, a3]; exact rok_zero R x d hd
  · funext v
    unfold upd cfg lv
    by_cases h0 : v = 0
    · subst h0
      have := cL.supp 0; have := cL.pos 0
      simp only [ite_true]
      by_cases hz : hL 0 = 0
      · simp [hz]
      · have := cL.pos 0 (by omega); omega
    · simp only [h0, ite_false, Nat.sub_add_cancel (show 1 ≤ v by omega), Nat.add_sub_cancel,
        show v + 1 ≠ 0 by omega]
      omega

/-- **A leaf**: from the block the counts reach `F` = peeled towers + central part.  The central
part either allows every robot to stay, or has a round from `F`, serving every central node and
moving some robot, after which the counts return to `F`.  The peeled towers stay or bounce.  Then
the scheduler defeats the rule (a freeze or a fair recurrence). -/
theorem leaf {n k : ℕ} (hk : k < n) (hk1 : 1 ≤ k) (R : ℕ → ℕ → ℕ → Option Bool) {x oL oR : ℕ}
    {hL cen hR : ℕ → ℕ} (cL : ChainL x oL hL) (cR : ChainR x k oR hR)
    (sep : Sep k oL oR cen) (hko : oL + oR + 2 ≤ k)
    (h0 : Reach R k (blockCnt k) (cfg hL cen hR))
    (hcen : (∀ v, 0 < cen v → SOK R (lv (cfg hL cen hR) v) (cfg hL cen hR v)
        (cfg hL cen hR (v + 1))) ∨
      ∃ l r : ℕ → ℕ, Spec R k (cfg hL cen hR) l r ∧
        (∀ v, 0 < cen v → 0 < l v + r v ∨ SOK R (lv (cfg hL cen hR) v) (cfg hL cen hR v)
          (cfg hL cen hR (v + 1))) ∧
        (∃ w, 0 < l w + r w) ∧ Reach R k (upd (cfg hL cen hR) l r) (cfg hL cen hR)) :
    Defeats n k R := by
  have hocc : ∀ v, 0 < cfg hL cen hR v → 0 < hL v ∨ 0 < cen v ∨ 0 < hR v := by
    intro v hv; unfold cfg at hv; omega
  rcases DenseThree.opt_cases (R 0 x 0) with h00 | h00 | h00
  · -- the peeled towers stay
    have hch : ∀ v, (0 < hL v ∨ 0 < hR v) →
        SOK R (lv (cfg hL cen hR) v) (cfg hL cen hR v) (cfg hL cen hR (v + 1)) := by
      rintro v (hv | hv)
      · obtain ⟨e1, e2, e3⟩ := viewL cL cR sep hko v hv
        rw [e1, e2, e3]; exact Or.inl h00
      · obtain ⟨e1, e2, e3⟩ := viewR cL cR sep hko v hv
        rw [e1, e2, e3]; exact Or.inl h00
    rcases hcen with hst | ⟨l, r, hs, hsv, hmv, hback⟩
    · refine defeats_of_freeze hk hk1 R _ h0 (fun v _ hv => ?_)
      rcases hocc v hv with h | h | h
      · exact hch v (Or.inl h)
      · exact hst v h
      · exact hch v (Or.inr h)
    · refine defeats_of_cycles hk hk1 R _ h0 (fun v _ hv => ⟨l, r, hs, ?_, hmv, hback⟩)
      rcases hocc v hv with h | h | h
      · exact Or.inr (hch v (Or.inl h))
      · exact hsv v h
      · exact Or.inr (hch v (Or.inr h))
  all_goals
    obtain ⟨d, hd⟩ : ∃ d, R 0 x 0 = some d := ⟨_, h00⟩
    obtain ⟨bs, bb⟩ := bounce R cL cR sep hko d hd
    by_cases hany : ∃ w, 0 < hL w + hR w
    · rcases hcen with hst | ⟨l, r, hs, hsv, hmv, hback⟩
      · refine defeats_of_cycles hk hk1 R _ h0 (fun v _ hv => ⟨hL, hR, bs, ?_, hany, bb⟩)
        rcases hocc v hv with h | h | h
        · left; omega
        · exact Or.inr (hst v h)
        · left; omega
      · refine defeats_of_cycles hk hk1 R _ h0 (fun v _ hv => ?_)
        by_cases hc : 0 < cen v
        · exact ⟨l, r, hs, hsv v hc, hmv, hback⟩
        · exact ⟨hL, hR, bs, by rcases hocc v hv with h | h | h <;> omega, hany, bb⟩
    · have hcen' : ∀ v, 0 < cfg hL cen hR v → 0 < cen v := by
        intro v hv
        have : ¬ 0 < hL v + hR v := fun h => hany ⟨v, h⟩
        unfold cfg at hv; omega
      rcases hcen with hst | ⟨l, r, hs, hsv, hmv, hback⟩
      · exact defeats_of_freeze hk hk1 R _ h0 (fun v _ hv => hst v (hcen' v hv))
      · exact defeats_of_cycles hk hk1 R _ h0
          (fun v _ hv => ⟨l, r, hs, hsv v (hcen' v hv), hmv, hback⟩)

/-! ### Central patterns -/

/-- `S_b` on the block of `c` nodes starting at `o`: two end `b`-towers and singletons between. -/
def sp (o c b v : ℕ) : ℕ :=
  if v = o + b - 1 then b else if v = o + c - b then b else
    if o + b ≤ v ∧ v + b < o + c then 1 else 0

/-- One isolated `(2a+1)`-tower on node `o + a`. -/
def tw (o a v : ℕ) : ℕ := if v = o + a then 2 * a + 1 else 0

theorem cfg_c {k x o : ℕ} {hL cen hR : ℕ → ℕ} (cL : ChainL x o hL) (cR : ChainR x k o hR) (v : ℕ)
    (h1 : o ≤ v) (h2 : v + o < k ∨ k ≤ v) : cfg hL cen hR v = cen v := by
  have a1 := cL.supp v h1
  have a2 : hR v = 0 := by
    rcases h2 with h2 | h2
    · exact cR.supp v h2
    · by_contra hc; have := cR.top v (by omega); omega
  unfold cfg; omega

/-- One inward round of the two end `b`-towers of `S_b`. -/
theorem inward {k x o c b : ℕ} (R : ℕ → ℕ → ℕ → Option Bool) {hL hR : ℕ → ℕ}
    (cL : ChainL x o hL) (cR : ChainR x k o hR) (hkc : 2 * o + c = k) (hb : 1 ≤ b)
    (hbc : 2 * b + 2 ≤ c) (hb1 : b = 1 → o = 0)
    (hB : R 0 b 1 = some true ∨ R 1 b 0 = some false) :
    Spec R k (cfg hL (sp o c b) hR) (fun v => if v = o + c - b then b else 0)
      (fun v => if v = o + b - 1 then b else 0) ∧
    upd (cfg hL (sp o c b) hR) (fun v => if v = o + c - b then b else 0)
      (fun v => if v = o + b - 1 then b else 0) = cfg hL (sp o c (b + 1)) hR := by
  have hle : ∀ v, (if v = o + c - b then b else 0) + (if v = o + b - 1 then b else 0) ≤ sp o c b v := by
    intro v; unfold sp; split_ifs <;> omega
  refine ⟨⟨fun v => le_trans (hle v) (by unfold cfg; omega), fun v hv => ?_, fun v hv => ?_⟩, ?_⟩
  · have hv' : v = o + c - b := by split_ifs at hv with h <;> omega
    subst hv'
    refine ⟨by omega, ?_⟩
    have e1 : lv (cfg hL (sp o c b) hR) (o + c - b) = 1 := by
      unfold lv; rw [ite_eq_right (by omega), cfg_c cL cR _ (by omega) (by omega)]
      unfold sp; split_ifs <;> omega
    have e2 : cfg hL (sp o c b) hR (o + c - b) = b := by
      rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
    have e3 : cfg hL (sp o c b) hR (o + c - b + 1) = 0 := by
      rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
    rw [e1, e2, e3]
    rcases hB with h | h
    · exact Or.inr h
    · exact Or.inl h
  · have hv' : v = o + b - 1 := by split_ifs at hv with h <;> omega
    subst hv'
    refine ⟨by omega, ?_⟩
    have e1 : lv (cfg hL (sp o c b) hR) (o + b - 1) = 0 := by
      unfold lv
      split_ifs with h0
      · rfl
      · have : 2 ≤ b := by omega
        rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
    have e2 : cfg hL (sp o c b) hR (o + b - 1) = b := by
      rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
    have e3 : cfg hL (sp o c b) hR (o + b - 1 + 1) = 1 := by
      rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
    rw [e1, e2, e3]
    rcases hB with h | h
    · exact Or.inl h
    · exact Or.inr h
  · apply cen_step hle
    intro v
    unfold sp lv
    beta_reduce
    split_ifs <;> omega

/-- Compression `S_b₁ → S_b₂` of the central block by inward rounds. -/
theorem compress {k x o c : ℕ} (R : ℕ → ℕ → ℕ → Option Bool) {hL hR : ℕ → ℕ}
    (cL : ChainL x o hL) (cR : ChainR x k o hR) (hkc : 2 * o + c = k) (b₁ b₂ : ℕ) (h1 : 1 ≤ b₁)
    (h12 : b₁ ≤ b₂) (h2c : 2 * b₂ ≤ c) (ho : b₁ = 1 → o = 0)
    (hB : ∀ b, b₁ ≤ b → b < b₂ → (R 0 b 1 = some true ∨ R 1 b 0 = some false)) :
    Reach R k (cfg hL (sp o c b₁) hR) (cfg hL (sp o c b₂) hR) := by
  induction b₂, h12 using Nat.le_induction with
  | base => exact Reach.refl _
  | succ b hb ih =>
    have ih' := ih (by omega) (fun b' h1' h2' => hB b' h1' (by omega))
    obtain ⟨hs, he⟩ := inward R cL cR hkc (b := b) (by omega) (by omega)
      (fun h => ho (by omega)) (hB b hb (by omega))
    exact ih'.trans (reach_one hs he (Reach.refl _))

/-- The central part right after a peeling round: one `3`-tower, or `S_2`. -/
def post (o c : ℕ) : ℕ → ℕ := if c = 3 then tw o 1 else sp o c 2

set_option maxHeartbeats 2000000 in
/-- **Peeling away from the towers**: at `S_x` with at least three singletons, both border
singletons step inward by `D(x)`; the two end `x`-towers become peeled towers. -/
theorem peel {k x o c : ℕ} (R : ℕ → ℕ → ℕ → Option Bool) {hL hR : ℕ → ℕ}
    (cL : ChainL x o hL) (cR : ChainR x k o hR) (hkc : 2 * o + c = k) (hx : 2 ≤ x)
    (hc : 2 * x + 3 ≤ c) (hD : R x 1 1 = some true ∨ R 1 1 x = some false) :
    ∃ hL' hR' : ℕ → ℕ, ChainL x (o + x) hL' ∧ ChainR x k (o + x) hR' ∧ hL' (o + x - 1) = x ∧
      hR' (k - (o + x)) = x ∧
      Reach R k (cfg hL (sp o c x) hR) (cfg hL' (post (o + x) (c - 2 * x)) hR') := by
  refine ⟨fun v => if v = o + x - 1 then x else hL v, fun v => if v = k - o - x then x else hR v,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, by simp, by simp; omega, ?_⟩
  · intro v; have := cL.val v; split_ifs <;> omega
  · intro v hv; have := cL.supp v (by omega); split_ifs <;> omega
  · intro v hv; have := cL.pos v; split_ifs at hv ⊢ <;> omega
  · intro v hv
    have a1 := cL.supp v; have a2 := cL.supp (v + 1); have a3 := cL.iso v
    split_ifs at hv ⊢ <;> omega
  · intro v; have := cR.val v; split_ifs <;> omega
  · intro v hv; have := cR.supp v (by omega); split_ifs <;> omega
  · intro v hv; have := cR.top v; split_ifs at hv ⊢ <;> omega
  · intro v hv
    have a1 := cR.supp v; have a2 := cR.supp (v + 1); have a3 := cR.iso v
    split_ifs at hv ⊢ <;> omega
  · refine reach_one (l := fun v => if v = o + c - x - 1 then 1 else 0)
      (r := fun v => if v = o + x then 1 else 0) ⟨?_, ?_, ?_⟩ ?_ (Reach.refl _)
    · intro v
      by_cases h : v = o + c - x - 1 ∨ v = o + x
      · rw [cfg_c cL cR v (by omega) (by omega)]; unfold sp; split_ifs <;> omega
      · simp only [show v ≠ o + c - x - 1 by omega, show v ≠ o + x by omega, ite_false]; omega
    · intro v hv
      have hv' : v = o + c - x - 1 := by split_ifs at hv with h <;> omega
      subst hv'
      refine ⟨by omega, ?_⟩
      have e1 : lv (cfg hL (sp o c x) hR) (o + c - x - 1) = 1 := by
        unfold lv; rw [ite_eq_right (by omega), cfg_c cL cR _ (by omega) (by omega)]
        unfold sp; split_ifs <;> omega
      have e2 : cfg hL (sp o c x) hR (o + c - x - 1) = 1 := by
        rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
      have e3 : cfg hL (sp o c x) hR (o + c - x - 1 + 1) = x := by
        rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
      rw [e1, e2, e3]
      rcases hD with h | h
      · exact Or.inr h
      · exact Or.inl h
    · intro v hv
      have hv' : v = o + x := by split_ifs at hv with h <;> omega
      subst hv'
      refine ⟨by omega, ?_⟩
      have e1 : lv (cfg hL (sp o c x) hR) (o + x) = x := by
        unfold lv; rw [ite_eq_right (by omega), cfg_c cL cR _ (by omega) (by omega)]
        unfold sp; split_ifs <;> omega
      have e2 : cfg hL (sp o c x) hR (o + x) = 1 := by
        rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
      have e3 : cfg hL (sp o c x) hR (o + x + 1) = 1 := by
        rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
      rw [e1, e2, e3]
      exact hD
    · have e1 : lv (fun v => if v = o + x then 1 else 0) = fun v => if v = o + x + 1 then 1 else 0 := by
        funext v; unfold lv; beta_reduce; split_ifs <;> omega
      have hle : ∀ v, (if v = o + c - x - 1 then 1 else 0) + (if v = o + x then 1 else 0) ≤ sp o c x v := by
        intro v; unfold sp; split_ifs <;> omega
      apply cen_step2 (eL := fun v => if v = o + x - 1 then x else 0)
        (eR := fun v => if v = k - o - x then x else 0) hle
      · intro v
        have := cL.supp v
        split_ifs <;> omega
      · intro v
        have := cR.supp v
        split_ifs <;> omega
      · intro v
        rw [e1]
        unfold post sp tw
        by_cases h3 : c - 2 * x = 3
        · simp only [h3, ite_true]
          split_ifs <;> omega
        · simp only [h3, ite_false]
          rcases (by omega : v ≤ o + x + 2 ∨ (o + x + 3 ≤ v ∧ v + x + 3 ≤ o + c) ∨
              o + c ≤ v + x + 2) with hv | hv | hv
          · simp (disch := omega) only [ite_eq_right]
            split_ifs <;> omega
          · simp (disch := omega) only [ite_eq_right, ite_eq_left]
          · simp (disch := omega) only [ite_eq_right]
            split_ifs <;> omega

/-- `m` robots on the node `u`. -/
def dl (u m : ℕ) (v : ℕ) : ℕ := if v = u then m else 0

/-- A round in which `m₁` robots of node `u₁` step left and `m₂` robots of node `u₂` step right. -/
theorem spec_two {R : ℕ → ℕ → ℕ → Option Bool} {k : ℕ} {F : ℕ → ℕ} (u₁ u₂ m₁ m₂ : ℕ)
    (hle : ∀ v, dl u₁ m₁ v + dl u₂ m₂ v ≤ F v)
    (hl : 0 < m₁ → 1 ≤ u₁ ∧ LOK R (lv F u₁) (F u₁) (F (u₁ + 1)))
    (hr : 0 < m₂ → u₂ + 1 < k ∧ ROK R (lv F u₂) (F u₂) (F (u₂ + 1))) :
    Spec R k F (dl u₁ m₁) (dl u₂ m₂) := by
  refine ⟨hle, fun v hv => ?_, fun v hv => ?_⟩
  · unfold dl at hv; split_ifs at hv with h
    · subst h; exact hl hv
    · omega
  · unfold dl at hv; split_ifs at hv with h
    · subst h; exact hr hv
    · omega

/-- Return by `D(x)` for a central block of three or four robots next to the innermost peeled
towers: `(x,1,1,1,x)` gives `(x,0,3,0,x)` and `(x,1,1,1,1,x)` gives `(x,0,2,2,0,x)`. -/
theorem dret {k x o c : ℕ} (R : ℕ → ℕ → ℕ → Option Bool) {hL hR : ℕ → ℕ}
    (cL : ChainL x o hL) (cR : ChainR x k o hR) (hkc : 2 * o + c = k) (hc : c = 3 ∨ c = 4)
    (ho : 1 ≤ o) (hLo : hL (o - 1) = x) (hRo : hR (k - o) = x)
    (hD : R x 1 1 = some true ∨ R 1 1 x = some false) :
    Reach R k (cfg hL (sp o c 1) hR) (cfg hL (post o c) hR) := by
  refine reach_one (spec_two (o + c - 1) o 1 1 ?_ (fun _ => ⟨by omega, ?_⟩)
    (fun _ => ⟨by omega, ?_⟩)) ?_ (Reach.refl _)
  · intro v
    by_cases h : v = o + c - 1 ∨ v = o
    · rw [cfg_c cL cR v (by omega) (by omega)]; unfold dl sp; split_ifs <;> omega
    · unfold dl; simp only [show v ≠ o + c - 1 by omega, show v ≠ o by omega, ite_false]; omega
  · have e1 : lv (cfg hL (sp o c 1) hR) (o + c - 1) = 1 := by
      unfold lv; rw [ite_eq_right (by omega), cfg_c cL cR _ (by omega) (by omega)]
      unfold sp; split_ifs <;> omega
    have e2 : cfg hL (sp o c 1) hR (o + c - 1) = 1 := by
      rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
    have e3 : cfg hL (sp o c 1) hR (o + c - 1 + 1) = x := by
      have a2 : o + c - 1 + 1 = k - o := by omega
      rw [a2]; unfold cfg; rw [cL.supp _ (by omega), hRo]; unfold sp; split_ifs <;> omega
    rw [e1, e2, e3]
    rcases hD with h | h
    · exact Or.inr h
    · exact Or.inl h
  · have e1 : lv (cfg hL (sp o c 1) hR) o = x := by
      unfold lv; rw [ite_eq_right (by omega)]
      have a1 := cR.supp (o - 1) (by omega)
      unfold cfg; rw [hLo, a1]; unfold sp; split_ifs <;> omega
    have e2 : cfg hL (sp o c 1) hR o = 1 := by
      rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
    have e3 : cfg hL (sp o c 1) hR (o + 1) = 1 := by
      rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
    rw [e1, e2, e3]
    exact hD
  · apply cen_step (fun v => by unfold dl sp; split_ifs <;> omega)
    intro v
    rcases hc with rfl | rfl
    · unfold dl sp lv post tw
      beta_reduce
      simp only [ite_true]
      split_ifs <;> omega
    · unfold post
      simp only [show (4 : ℕ) ≠ 3 by omega, ite_false]
      unfold dl sp lv
      beta_reduce
      split_ifs <;> omega

/-- Return by `B(a)` of the two end `a`-towers onto the middle singleton: `(a,1,a)` gives one
`(2a+1)`-tower. -/
theorem ret_odd {k x o a : ℕ} (R : ℕ → ℕ → ℕ → Option Bool) {hL hR : ℕ → ℕ}
    (cL : ChainL x o hL) (cR : ChainR x k o hR) (hkc : 2 * o + (2 * a + 1) = k) (ha : 2 ≤ a)
    (hB : R 0 a 1 = some true ∨ R 1 a 0 = some false) :
    Reach R k (cfg hL (sp o (2 * a + 1) a) hR) (cfg hL (tw o a) hR) := by
  refine reach_one (spec_two (o + a + 1) (o + a - 1) a a ?_ (fun _ => ⟨by omega, ?_⟩)
    (fun _ => ⟨by omega, ?_⟩)) ?_ (Reach.refl _)
  · intro v
    by_cases h : v = o + a + 1 ∨ v = o + a - 1
    · rw [cfg_c cL cR v (by omega) (by omega)]; unfold dl sp; split_ifs <;> omega
    · unfold dl; simp only [show v ≠ o + a + 1 by omega, show v ≠ o + a - 1 by omega, ite_false]
      omega
  · have e1 : lv (cfg hL (sp o (2 * a + 1) a) hR) (o + a + 1) = 1 := by
      unfold lv; rw [ite_eq_right (by omega), cfg_c cL cR _ (by omega) (by omega)]
      unfold sp; split_ifs <;> omega
    have e2 : cfg hL (sp o (2 * a + 1) a) hR (o + a + 1) = a := by
      rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
    have e3 : cfg hL (sp o (2 * a + 1) a) hR (o + a + 1 + 1) = 0 := by
      rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
    rw [e1, e2, e3]
    rcases hB with h | h
    · exact Or.inr h
    · exact Or.inl h
  · have e1 : lv (cfg hL (sp o (2 * a + 1) a) hR) (o + a - 1) = 0 := by
      unfold lv; rw [ite_eq_right (by omega), cfg_c cL cR _ (by omega) (by omega)]
      unfold sp; split_ifs <;> omega
    have e2 : cfg hL (sp o (2 * a + 1) a) hR (o + a - 1) = a := by
      rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
    have e3 : cfg hL (sp o (2 * a + 1) a) hR (o + a - 1 + 1) = 1 := by
      rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
    rw [e1, e2, e3]
    exact hB
  · apply cen_step (fun v => by unfold dl sp; split_ifs <;> omega)
    intro v
    unfold dl sp lv tw
    beta_reduce
    split_ifs <;> omega

theorem dl_pos (u m v : ℕ) (h : v = u) (hm : 0 < m) : 0 < dl u m v := by
  unfold dl; rw [ite_eq_left h]; exact hm

/-- **Leaf: one isolated `(2a+1)`-tower** (`a < x`). It stays, or `a` robots step to each side and
`B(a)` (or `D(x)` for `a = 1`) brings them back. -/
theorem odd_leaf {n k x o a : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool) {hL hR : ℕ → ℕ}
    (cL : ChainL x o hL) (cR : ChainR x k o hR) (hkc : 2 * o + (2 * a + 1) = k) (ha : 1 ≤ a)
    (hax : a < x) (hv : a = 1 → 1 ≤ o ∧ hL (o - 1) = x ∧ hR (k - o) = x)
    (hlow : ∀ b : ℕ, 1 ≤ b → b < x → (R 0 b 1 = some true ∨ R 1 b 0 = some false))
    (hD : R x 1 1 = some true ∨ R 1 1 x = some false)
    (h0 : Reach R k (blockCnt k) (cfg hL (tw o a) hR)) : Defeats n k R := by
  have sep : Sep k o o (tw o a) := by
    intro v hv; unfold tw at hv; split_ifs at hv with h <;> omega
  have hcv : ∀ v, 0 < tw o a v → v = o + a := by
    intro v hv; unfold tw at hv; split_ifs at hv with h <;> omega
  have e1 : lv (cfg hL (tw o a) hR) (o + a) = 0 := by
    unfold lv; rw [ite_eq_right (by omega), cfg_c cL cR _ (by omega) (by omega)]
    unfold tw; split_ifs <;> omega
  have e2 : cfg hL (tw o a) hR (o + a) = 2 * a + 1 := by
    rw [cfg_c cL cR _ (by omega) (by omega)]; unfold tw; simp
  have e3 : cfg hL (tw o a) hR (o + a + 1) = 0 := by
    rw [cfg_c cL cR _ (by omega) (by omega)]; unfold tw; split_ifs <;> omega
  refine leaf hk (by omega) R cL cR sep (by omega) h0 ?_
  rcases DenseThree.opt_cases (R 0 (2 * a + 1) 0) with h | h | h
  · left; intro v hv; rw [hcv v hv, e1, e2, e3]; exact Or.inl h
  all_goals
    obtain ⟨d, hd⟩ : ∃ d, R 0 (2 * a + 1) 0 = some d := ⟨_, h⟩
    right
    refine ⟨dl (o + a) a, dl (o + a) a, spec_two _ _ _ _ ?_ (fun _ => ⟨by omega, ?_⟩)
      (fun _ => ⟨by omega, ?_⟩), fun v hv => Or.inl ?_, ⟨o + a, ?_⟩, ?_⟩
    · intro v
      by_cases hva : v = o + a
      · rw [cfg_c cL cR v (by omega) (by omega)]; unfold dl tw; simp [hva]; omega
      · unfold dl; simp only [hva, ite_false]; omega
    · rw [e1, e2, e3]; exact lok_zero R _ d hd
    · rw [e1, e2, e3]; exact rok_zero R _ d hd
    · have := dl_pos (o + a) a v (hcv v hv) (by omega); omega
    · have := dl_pos (o + a) a (o + a) rfl (by omega); omega
    · rw [cen_step (cen' := sp o (2 * a + 1) a) (fun v => by unfold dl tw; split_ifs <;> omega)
        (fun v => by unfold dl tw sp lv; beta_reduce; split_ifs <;> omega)]
      by_cases ha1 : a = 1
      · subst ha1
        obtain ⟨ho, hLo, hRo⟩ := hv rfl
        have := dret R cL cR hkc (Or.inl rfl) ho hLo hRo hD
        unfold post at this; simpa using this
      · exact ret_odd R cL cR hkc (by omega) (hlow a ha hax)

set_option maxHeartbeats 2000000 in
/-- **Leaf: two adjacent `a`-towers** (`2 ≤ a ≤ x`). They stay; or `a-1` robots of each step out
and `B(a-1)` (or `D(x)` for `a = 2`) brings them back; or one robot of each exchanges. -/
theorem even_leaf {n k x o a : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool) {hL hR : ℕ → ℕ}
    (cL : ChainL x o hL) (cR : ChainR x k o hR) (hkc : 2 * o + 2 * a = k) (ha : 2 ≤ a)
    (hax : a ≤ x) (hv : a = 2 → 1 ≤ o ∧ hL (o - 1) = x ∧ hR (k - o) = x)
    (hlow : ∀ b : ℕ, 1 ≤ b → b < x → (R 0 b 1 = some true ∨ R 1 b 0 = some false))
    (hD : R x 1 1 = some true ∨ R 1 1 x = some false)
    (h0 : Reach R k (blockCnt k) (cfg hL (sp o (2 * a) a) hR)) : Defeats n k R := by
  have sep : Sep k o o (sp o (2 * a) a) := by
    intro v hv; unfold sp at hv; split_ifs at hv with h1 h2 h3 <;> omega
  have hcv : ∀ v, 0 < sp o (2 * a) a v → v = o + a - 1 ∨ v = o + a := by
    intro v hv; unfold sp at hv; split_ifs at hv with h1 h2 h3 <;> omega
  have e1 : lv (cfg hL (sp o (2 * a) a) hR) (o + a - 1) = 0 := by
    unfold lv; rw [ite_eq_right (by omega), cfg_c cL cR _ (by omega) (by omega)]
    unfold sp; split_ifs <;> omega
  have e2 : cfg hL (sp o (2 * a) a) hR (o + a - 1) = a := by
    rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
  have e3 : cfg hL (sp o (2 * a) a) hR (o + a - 1 + 1) = a := by
    rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
  have f1 : lv (cfg hL (sp o (2 * a) a) hR) (o + a) = a := by
    unfold lv; rw [ite_eq_right (by omega), cfg_c cL cR _ (by omega) (by omega)]
    unfold sp; split_ifs <;> omega
  have f2 : cfg hL (sp o (2 * a) a) hR (o + a) = a := by
    rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
  have f3 : cfg hL (sp o (2 * a) a) hR (o + a + 1) = 0 := by
    rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
  have hle2 : ∀ (m₁ m₂ : ℕ), m₁ ≤ a → m₂ ≤ a →
      ∀ v, dl (o + a) m₁ v + dl (o + a - 1) m₂ v ≤ cfg hL (sp o (2 * a) a) hR v := by
    intro m₁ m₂ h1 h2 v
    by_cases hva : v = o + a ∨ v = o + a - 1
    · rw [cfg_c cL cR v (by omega) (by omega)]; unfold dl sp; split_ifs <;> omega
    · unfold dl; simp only [show v ≠ o + a by omega, show v ≠ o + a - 1 by omega, ite_false]
      omega
  refine leaf hk (by omega) R cL cR sep (by omega) h0 ?_
  by_cases hs : R 0 a a = none ∨ R a a 0 = none
  · left
    intro v hv
    rcases hcv v hv with rfl | rfl
    · rw [e1, e2, e3]; exact hs
    · rw [f1, f2, f3]; exact hs.symm
  right
  by_cases ho : R 0 a a = some false ∨ R a a 0 = some true
  · refine ⟨dl (o + a - 1) (a - 1), dl (o + a) (a - 1),
      spec_two _ _ _ _ ?_ (fun _ => ⟨by omega, ?_⟩) (fun _ => ⟨by omega, ?_⟩),
      fun v hv => Or.inl ?_, ⟨o + a, ?_⟩, ?_⟩
    · intro v; have := hle2 (a - 1) (a - 1) (by omega) (by omega) v; unfold dl at this ⊢
      split_ifs at this ⊢ <;> omega
    · rw [e1, e2, e3]; exact ho
    · rw [f1, f2, f3]; exact ho.symm
    · rcases hcv v hv with rfl | rfl
      · have := dl_pos (o + a - 1) (a - 1) (o + a - 1) rfl (by omega); omega
      · have := dl_pos (o + a) (a - 1) (o + a) rfl (by omega); omega
    · have := dl_pos (o + a) (a - 1) (o + a) rfl (by omega); omega
    · rw [cen_step (cen' := sp o (2 * a) (a - 1))
        (fun v => by unfold dl sp; split_ifs <;> omega)
        (fun v => by unfold dl sp lv; beta_reduce; split_ifs <;> omega)]
      by_cases ha2 : a = 2
      · subst ha2
        obtain ⟨ho', hLo, hRo⟩ := hv rfl
        have := dret R cL cR hkc (Or.inr rfl) ho' hLo hRo hD
        unfold post at this; simpa using this
      · obtain ⟨hs', he⟩ := inward R cL cR hkc (b := a - 1) (by omega) (by omega)
          (fun h => by omega) (hlow (a - 1) (by omega) (by omega))
        rw [show a - 1 + 1 = a by omega] at he
        exact reach_one hs' he (Reach.refl _)
  · have h1 : R 0 a a = some true := by
      rcases DenseThree.opt_cases (R 0 a a) with h | h | h
      · exact absurd (Or.inl h) hs
      · exact absurd (Or.inl h) ho
      · exact h
    have h2 : R a a 0 = some false := by
      rcases DenseThree.opt_cases (R a a 0) with h | h | h
      · exact absurd (Or.inr h) hs
      · exact h
      · exact absurd (Or.inr h) ho
    refine ⟨dl (o + a) 1, dl (o + a - 1) 1,
      spec_two _ _ _ _ (hle2 1 1 (by omega) (by omega)) (fun _ => ⟨by omega, ?_⟩)
        (fun _ => ⟨by omega, ?_⟩), fun v hv => Or.inl ?_, ⟨o + a, ?_⟩, ?_⟩
    · rw [f1, f2, f3]; exact Or.inl h2
    · rw [e1, e2, e3]; exact Or.inl h1
    · rcases hcv v hv with rfl | rfl
      · have := dl_pos (o + a - 1) 1 (o + a - 1) rfl (by omega); omega
      · have := dl_pos (o + a) 1 (o + a) rfl (by omega); omega
    · have := dl_pos (o + a) 1 (o + a) rfl (by omega); omega
    · rw [cen_step (cen' := sp o (2 * a) a)
        (fun v => by unfold dl sp; split_ifs <;> omega)
        (fun v => by unfold dl sp lv; beta_reduce; split_ifs <;> omega)]
      exact Reach.refl _

/-- The views in `S_x` with the end `x`-towers at `o+x-1` and `o+c-x`. -/
theorem views_sx {k x o c : ℕ} {hL hR : ℕ → ℕ}
    (cL : ChainL x o hL) (cR : ChainR x k o hR) (hkc : 2 * o + c = k) (hx : 2 ≤ x)
    (hc : 2 * x + 1 ≤ c) :
    (lv (cfg hL (sp o c x) hR) (o + x - 1) = 0 ∧ cfg hL (sp o c x) hR (o + x - 1) = x ∧
      cfg hL (sp o c x) hR (o + x - 1 + 1) = 1) ∧
    (lv (cfg hL (sp o c x) hR) (o + c - x) = 1 ∧ cfg hL (sp o c x) hR (o + c - x) = x ∧
      cfg hL (sp o c x) hR (o + c - x + 1) = 0) ∧
    (∀ v, o + x ≤ v → v + x < o + c →
      lv (cfg hL (sp o c x) hR) v = (if v = o + x then x else 1) ∧ cfg hL (sp o c x) hR v = 1 ∧
      cfg hL (sp o c x) hR (v + 1) = (if v + x + 1 = o + c then x else 1)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun v h1 h2 => ⟨?_, ?_, ?_⟩⟩
  · unfold lv; rw [ite_eq_right (by omega), cfg_c cL cR _ (by omega) (by omega)]
    unfold sp; split_ifs <;> omega
  · rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
  · rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
  · unfold lv; rw [ite_eq_right (by omega), cfg_c cL cR _ (by omega) (by omega)]
    unfold sp; split_ifs <;> omega
  · rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
  · rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
  · unfold lv; rw [ite_eq_right (by omega), cfg_c cL cR _ (by omega) (by omega)]
    unfold sp; split_ifs <;> omega
  · rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega
  · rw [cfg_c cL cR _ (by omega) (by omega)]; unfold sp; split_ifs <;> omega

/-- **Leaf: `S_x` with two singletons**: the two singletons exchange their nodes by `D(x)`; the
end `x`-towers stay (`R 0 x 1 = R 1 x 0 = none`). -/
theorem swap_leaf {n k x o : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool) {hL hR : ℕ → ℕ}
    (cL : ChainL x o hL) (cR : ChainR x k o hR) (hkc : 2 * o + (2 * x + 2) = k) (hx : 2 ≤ x)
    (hL0 : R 0 x 1 = none) (hR0 : R 1 x 0 = none)
    (hD : R x 1 1 = some true ∨ R 1 1 x = some false)
    (h0 : Reach R k (blockCnt k) (cfg hL (sp o (2 * x + 2) x) hR)) : Defeats n k R := by
  have sep : Sep k o o (sp o (2 * x + 2) x) := by
    intro v hv; unfold sp at hv; split_ifs at hv with h1 h2 h3 <;> omega
  have hcv : ∀ v, 0 < sp o (2 * x + 2) x v →
      v = o + x - 1 ∨ v = o + x ∨ v = o + x + 1 ∨ v = o + (2 * x + 2) - x := by
    intro v hv; unfold sp at hv; split_ifs at hv with h1 h2 h3 <;> omega
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, hmid⟩ := views_sx cL cR hkc hx (by omega)
  obtain ⟨c1, c2, c3⟩ := hmid (o + x) (by omega) (by omega)
  obtain ⟨d1, d2, d3⟩ := hmid (o + x + 1) (by omega) (by omega)
  simp only [ite_true, show o + x + x + 1 ≠ o + (2 * x + 2) by omega, ite_false] at c1 c3
  simp only [show o + x + 1 ≠ o + x by omega, ite_false,
    show o + x + 1 + x + 1 = o + (2 * x + 2) by omega, ite_true] at d1 d3
  refine leaf hk (by omega) R cL cR sep (by omega) h0 (Or.inr ⟨dl (o + x + 1) 1, dl (o + x) 1,
    spec_two _ _ _ _ ?_ (fun _ => ⟨by omega, ?_⟩) (fun _ => ⟨by omega, ?_⟩),
    fun v hv => ?_, ⟨o + x, ?_⟩, ?_⟩)
  · intro v
    by_cases hva : v = o + x + 1 ∨ v = o + x
    · rw [cfg_c cL cR v (by omega) (by omega)]; unfold dl sp; split_ifs <;> omega
    · unfold dl; simp only [show v ≠ o + x + 1 by omega, show v ≠ o + x by omega, ite_false]
      omega
  · rw [d1, d2, d3]; rcases hD with h | h
    · exact Or.inr h
    · exact Or.inl h
  · rw [c1, c2, c3]; exact hD
  · rcases hcv v hv with rfl | rfl | rfl | rfl
    · right; rw [a1, a2, a3]; exact Or.inl hL0
    · left; have := dl_pos (o + x) 1 (o + x) rfl (by omega); omega
    · left; have := dl_pos (o + x + 1) 1 (o + x + 1) rfl (by omega); omega
    · right; rw [b1, b2, b3]; exact Or.inl hR0
  · have := dl_pos (o + x) 1 (o + x) rfl (by omega); omega
  · rw [cen_step (cen' := sp o (2 * x + 2) x)
      (fun v => by unfold dl sp; split_ifs <;> omega)
      (fun v => by unfold dl sp lv; beta_reduce; split_ifs <;> omega)]
    exact Reach.refl _

/-- The pattern after the singleton of `(x,1,x)` joins the left tower: `(x+1, 0, x)`. -/
def mg (o x v : ℕ) : ℕ := if v = o + x - 1 then x + 1 else if v = o + x + 1 then x else 0

set_option maxHeartbeats 2000000 in
/-- **Leaf: `S_x` with one singleton**, the pattern `(x,1,x)`.  The singleton stays (freeze of
the central part); or it joins the left tower, and either one robot of the `(x+1)`-tower returns,
or the `(x+1)`-tower stays and the right `x`-tower joins the right peeled towers. -/
theorem sec4_leaf {n k x o : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool) {hL hR : ℕ → ℕ}
    (cL : ChainL x o hL) (cR : ChainR x k o hR) (hkc : 2 * o + (2 * x + 1) = k) (hx : 2 ≤ x)
    (hL0 : R 0 x 1 = none) (hR0 : R 1 x 0 = none)
    (h0 : Reach R k (blockCnt k) (cfg hL (sp o (2 * x + 1) x) hR)) : Defeats n k R := by
  have sep : Sep k o o (sp o (2 * x + 1) x) := by
    intro v hv; unfold sp at hv; split_ifs at hv with h1 h2 h3 <;> omega
  have hcv : ∀ v, 0 < sp o (2 * x + 1) x v →
      v = o + x - 1 ∨ v = o + x ∨ v = o + (2 * x + 1) - x := by
    intro v hv; unfold sp at hv; split_ifs at hv with h1 h2 h3 <;> omega
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, hmid⟩ := views_sx cL cR hkc hx (by omega)
  obtain ⟨c1, c2, c3⟩ := hmid (o + x) (by omega) (by omega)
  simp only [ite_true, show o + x + x + 1 = o + (2 * x + 1) by omega] at c1 c3
  have hsok : ∀ v, 0 < sp o (2 * x + 1) x v → v ≠ o + x →
      SOK R (lv (cfg hL (sp o (2 * x + 1) x) hR) v) (cfg hL (sp o (2 * x + 1) x) hR v)
        (cfg hL (sp o (2 * x + 1) x) hR (v + 1)) := by
    intro v hv hne
    rcases hcv v hv with rfl | rfl | rfl
    · rw [a1, a2, a3]; exact Or.inl hL0
    · exact absurd rfl hne
    · rw [b1, b2, b3]; exact Or.inl hR0
  rcases DenseThree.opt_cases (R x 1 x) with h | h | h
  · refine leaf hk (by omega) R cL cR sep (by omega) h0 (Or.inl fun v hv => ?_)
    by_cases hv' : v = o + x
    · subst hv'; rw [c1, c2, c3]; exact Or.inl h
    · exact hsok v hv hv'
  all_goals
    obtain ⟨d, hd⟩ : ∃ d, R x 1 x = some d := ⟨_, h⟩
    have hs1 : Spec R k (cfg hL (sp o (2 * x + 1) x) hR) (dl (o + x) 1) (dl 0 0) := by
      refine spec_two _ _ _ _ ?_ (fun _ => ⟨by omega, ?_⟩) (fun h => absurd h (by omega))
      · intro v
        by_cases hva : v = o + x
        · rw [cfg_c cL cR v (by omega) (by omega)]; unfold dl sp; split_ifs <;> omega
        · unfold dl; simp only [hva, ite_false]; split_ifs <;> omega
      · rw [c1, c2, c3]; cases d
        · exact Or.inl hd
        · exact Or.inr hd
    have hm1 : upd (cfg hL (sp o (2 * x + 1) x) hR) (dl (o + x) 1) (dl 0 0) = cfg hL (mg o x) hR :=
      cen_step (fun v => by unfold dl sp; split_ifs <;> omega)
        (fun v => by unfold dl sp lv mg; beta_reduce; split_ifs <;> omega)
    have m1 : lv (cfg hL (mg o x) hR) (o + x - 1) = 0 := by
      unfold lv; rw [ite_eq_right (by omega), cfg_c cL cR _ (by omega) (by omega)]
      unfold mg; split_ifs <;> omega
    have m2 : cfg hL (mg o x) hR (o + x - 1) = x + 1 := by
      rw [cfg_c cL cR _ (by omega) (by omega)]; unfold mg; split_ifs <;> omega
    have m3 : cfg hL (mg o x) hR (o + x - 1 + 1) = 0 := by
      rw [cfg_c cL cR _ (by omega) (by omega)]; unfold mg; split_ifs <;> omega
    rcases DenseThree.opt_cases (R 0 (x + 1) 0) with h' | h' | h'
    · -- the `(x+1)`-tower stays: the right `x`-tower joins the right peeled towers
      have cR2 : ChainR x k (o + x) (fun v => if v = o + x + 1 then x else hR v) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro v; have := cR.val v; split_ifs <;> omega
        · intro v hv; have := cR.supp v (by omega); split_ifs <;> omega
        · intro v hv; have := cR.top v; split_ifs at hv ⊢ <;> omega
        · intro v hv
          have a1 := cR.supp v; have a2 := cR.supp (v + 1); have a3 := cR.iso v
          split_ifs at hv ⊢ <;> omega
      have heq : cfg hL (mg o x) hR =
          cfg hL (dl (o + x - 1) (x + 1)) (fun v => if v = o + x + 1 then x else hR v) := by
        funext v
        have := cR.supp v
        unfold cfg mg dl; beta_reduce; split_ifs <;> omega
      have sep2 : Sep k o (o + x) (dl (o + x - 1) (x + 1)) := by
        intro v hv; unfold dl at hv; split_ifs at hv with h1 <;> omega
      refine leaf hk (by omega) R cL cR2 sep2 (by omega)
        (h0.trans (reach_one hs1 (hm1.trans heq) (Reach.refl _))) (Or.inl fun v hv => ?_)
      have hv' : v = o + x - 1 := by unfold dl at hv; split_ifs at hv with h1 <;> omega
      subst hv'
      rw [← heq, m1, m2, m3]; exact Or.inl h'
    all_goals
      obtain ⟨d', hd'⟩ : ∃ d', R 0 (x + 1) 0 = some d' := ⟨_, h'⟩
      refine leaf hk (by omega) R cL cR sep (by omega) h0
        (Or.inr ⟨dl (o + x) 1, dl 0 0, hs1, fun v hv => ?_, ⟨o + x, ?_⟩, ?_⟩)
      · by_cases hv' : v = o + x
        · left; have := dl_pos (o + x) 1 v hv' (by omega); omega
        · exact Or.inr (hsok v hv hv')
      · have := dl_pos (o + x) 1 (o + x) rfl (by omega); omega
      · rw [hm1]
        refine reach_one (spec_two 0 (o + x - 1) 0 1 ?_ (fun h => absurd h (by omega))
          (fun _ => ⟨by omega, ?_⟩)) ?_ (Reach.refl _)
        · intro v
          by_cases hva : v = o + x - 1
          · rw [cfg_c cL cR v (by omega) (by omega)]; unfold dl mg; split_ifs <;> omega
          · unfold dl; simp only [hva, ite_false]; split_ifs <;> omega
        · rw [m1, m2, m3]; exact rok_zero R _ d' hd'
        · exact cen_step (fun v => by unfold dl mg; split_ifs <;> omega)
            (fun v => by unfold dl sp lv mg; beta_reduce; split_ifs <;> omega)

/-- **Repeated peeling**: after a peeling round the central block of `c ≥ 3` robots (a `3`-tower or
`S_2`) is compressed by `B(2), …`; it ends at a leaf or is peeled again. -/
theorem loop {n k x : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool) (hx : 2 ≤ x)
    (hlow : ∀ b : ℕ, 1 ≤ b → b < x → (R 0 b 1 = some true ∨ R 1 b 0 = some false))
    (hL0 : R 0 x 1 = none) (hR0 : R 1 x 0 = none)
    (hD : R x 1 1 = some true ∨ R 1 1 x = some false) :
    ∀ c o : ℕ, ∀ hL hR : ℕ → ℕ, ChainL x o hL → ChainR x k o hR → 1 ≤ o → hL (o - 1) = x →
      hR (k - o) = x → 2 * o + c = k → 3 ≤ c →
      Reach R k (blockCnt k) (cfg hL (post o c) hR) → Defeats n k R := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro o hL hR cL cR ho hLo hRo hkc hc3 h0
  by_cases c3 : c = 3
  · subst c3
    have hp : post o 3 = tw o 1 := by unfold post; simp
    rw [hp] at h0
    exact odd_leaf hk R cL cR (by omega) le_rfl (by omega) (fun _ => ⟨ho, hLo, hRo⟩) hlow hD h0
  have hp : post o c = sp o c 2 := by unfold post; simp [c3]
  rw [hp] at h0
  have hcomp : ∀ b, 2 ≤ b → b ≤ x → 2 * b ≤ c →
      Reach R k (blockCnt k) (cfg hL (sp o c b) hR) := fun b h1 h2 h3 =>
    h0.trans (compress R cL cR hkc 2 b (by omega) h1 h3 (fun h => by omega)
      (fun b' h1' h2' => hlow b' (by omega) (by omega)))
  by_cases hsmall : c ≤ 2 * x
  · rcases Nat.even_or_odd' c with ⟨a, ha | ha⟩
    · -- two adjacent `a`-towers
      subst ha
      exact even_leaf hk R cL cR hkc (by omega) (by omega) (fun _ => ⟨ho, hLo, hRo⟩) hlow hD
        (hcomp a (by omega) (by omega) le_rfl)
    · -- one `(2a+1)`-tower
      subst ha
      exact odd_leaf hk R cL cR hkc (by omega) (by omega) (fun h => by omega) hlow hD
        ((hcomp a (by omega) (by omega) (by omega)).trans
          (ret_odd R cL cR hkc (by omega) (hlow a (by omega) (by omega))))
  have hSx := hcomp x hx le_rfl (by omega)
  by_cases c1 : c = 2 * x + 1
  · subst c1
    exact sec4_leaf hk R cL cR hkc hx hL0 hR0 hSx
  by_cases c2 : c = 2 * x + 2
  · subst c2
    exact swap_leaf hk R cL cR hkc hx hL0 hR0 hD hSx
  obtain ⟨hL', hR', cL', cR', h1, h2, hpe⟩ := peel R cL cR hkc hx (by omega) hD
  exact ih (c - 2 * x) (by omega) (o + x) hL' hR' cL' cR' (by omega) h1 h2 (by omega) (by omega)
    (hSx.trans hpe)

/-- **First missing inward move at x, no outward move, k ≥ 2x+2, no G(x) but D(x): repeated peeling away from the towers**: the scheduler defeats the rule. -/
theorem peelAway (n k : ℕ) (hk : k < n) (hd : n < 2 * k) (h5 : 5 ≤ k)
    (R : ℕ → ℕ → ℕ → Option Bool) (hX : R 1 1 0 = some false) (hY : R 0 1 1 = some true)
    (hM : R 1 1 1 = none)
    (x : ℕ) (hx2 : 2 ≤ x) (hxk : 2 * x + 1 ≤ k)
    (hlow : ∀ b : ℕ, 1 ≤ b → b < x → (R 0 b 1 = some true ∨ R 1 b 0 = some false))
    (hBx : ¬ (R 0 x 1 = some true ∨ R 1 x 0 = some false))
    (hAx : ¬ (R 0 x 1 = some false ∨ R 1 x 0 = some true)) (hk2 : 2 * x + 2 ≤ k)
    (hGx : ¬ (R x 1 1 = some false ∨ R 1 1 x = some true)) (hDx : (R x 1 1 = some true ∨ R 1 1 x = some false)) :
    Defeats n k R := by
  -- `n < 2k`, `hX`, `hY`, `hM`, `¬ G(x)` are not needed (`B(1)` is `hlow 1`)
  have _unused := And.intro hd (And.intro hX (And.intro hY (And.intro hM hGx)))
  have hL0 : R 0 x 1 = none :=
    DenseInLargeFreeze.opt_none _ (fun h => hBx (Or.inl h)) (fun h => hAx (Or.inl h))
  have hR0 : R 1 x 0 = none :=
    DenseInLargeFreeze.opt_none _ (fun h => hAx (Or.inr h)) (fun h => hBx (Or.inr h))
  have cL0 : ChainL x 0 (fun _ => 0) := ⟨fun _ => Or.inl rfl, fun _ _ => rfl,
    fun _ h => absurd h (by omega), fun _ _ => rfl⟩
  have cR0 : ChainR x k 0 (fun _ => 0) := ⟨fun _ => Or.inl rfl, fun _ _ => rfl,
    fun _ h => absurd h (by omega), fun _ _ => rfl⟩
  have hb : blockCnt k = cfg (fun _ => 0) (sp 0 k 1) (fun _ => 0) := by
    funext v; unfold blockCnt cfg sp; beta_reduce; split_ifs <;> omega
  have h1 : Reach R k (blockCnt k) (cfg (fun _ => 0) (sp 0 k x) (fun _ => 0)) := by
    rw [hb]
    exact compress R cL0 cR0 (by omega) 1 x le_rfl (by omega) (by omega) (fun _ => rfl)
      (fun b h1 h2 => hlow b h1 h2)
  by_cases hk22 : k = 2 * x + 2
  · subst hk22
    exact swap_leaf hk R cL0 cR0 (by omega) hx2 hL0 hR0 hDx h1
  obtain ⟨hL', hR', cL', cR', e1, e2, hpe⟩ := peel (c := k) R cL0 cR0 (by omega) hx2 (by omega) hDx
  exact loop hk R hx2 hlow hL0 hR0 hDx (k - 2 * x) (0 + x) hL' hR' cL' cR' (by omega) e1 e2
    (by omega) (by omega) (h1.trans hpe)

end MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargePeelAway
