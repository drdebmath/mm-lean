module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.List
public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeGlobal
public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.TreeGlobal
public import MobilityMatters.Formalization.Bound.CollaborativeExploration.TreeGlobal
public import MobilityMatters.Assemble.CollaborativeExploration
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PortTree
public import MobilityMatters.Survey.CollaborativeExploration.Shared.OneinstOk

@[expose] public section

/-!
# Collaborative exploration, `tree_global`: `2 n / k + O(k D)` rounds (potential functions)

Row `obligation_Cosson2024Potential_tree_global_3` (hub task 6290), at its pin
(`measures axes_tree_global`): `k` robots that start at the root of a tree with `n` nodes and depth
`D`, with the global view, visit every node within `2 ⌈n/k⌉ + 896 k D + 2` rounds.

| source | Lean name | status |
|---|---|---|
| [Cosson2024Potential] Thm 4.2 p.18, `2 n / k + O(k D)` | `obligation_Cosson2024Potential_tree_global_3` | PROVED at `measures axes_tree_global` |
| the potential argument on the leaves (no single paper statement; discrete version, see below) | `descend`, `ascend`, `compare`, `elong_step`, `kill_step`, `clone_step` | PROVED |
| the choice of the targets | `settle_exists` | PROVED |
| one synchronous round: invariants and ledger | `pi_phys`, `led_phys` | PROVED |
| the time of the public run, `k t ≤ 2 n + 896 k² D` | `time_bound` | PROVED |
| addresses and nodes of the tree | `top_of_vl`, `loc_inj`, `loc_surj`, `move_ok` | PROVED |
| shortest walks and parent ports in a tree (no paper statement) | `tree_parent_unique`, `tree_adj_dist`, `exists_upPort`, `upPort_unique` | PROVED in `Lemmas/PortTree.lean`, exported here |
| the program and the engine | `potProgram`, `engine_inv`, `pot_regBounded`, `pot_explores` | PROVED |
| the variant is inhabited (one node, one robot) | `oneInst` (defined in `Lemmas/PortTree.lean`), `oneInst_ok` | PROVED |

**The proof.**
* *Part I* (`Game`): robots are assigned to the live leaves of an ultrametric tree; the potential
  `pot` is a linear term plus the pairwise common lengths.  The assignment is kept stable (`Stab`),
  so prices of two leaves differ by at most a constant times their distance, and the potential of
  the present assignment is compared with that of every other assignment (`Led`).
* *Part II*: a leaf is an address (`List ℕ`, the last step first; an ancestor is a suffix).  Edges
  have the integer length `NN k = 576 k²`, and a new leaf grows from a small length.
* *Part III*: in a round a robot inside the subtree of its target takes an undiscovered child by
  rank or goes up; outside it walks to its target (`nx`).  Every robot pays one edge per round;
  a new node pays two, the rest is paid by the way to the target and the potential.
* *Part IV*: the register of a robot holds the numbers of children it has read and the stack of
  its parent ports.  Every robot reads all registers and replays the same public run (`rp`, `plan`),
  one round behind; when the run is done the registers do not change any more, so they are bounded.
* *Parts V, VI*: addresses and nodes correspond; the engine follows the public run.

**Declared deviations.**  (1) The time is the first round by which every node has been visited
(`TeamExploresBy`, the measure of the model); the paper's robots also return to the root, a later
event.  (2) The robots communicate by the global view of the lights, one round late, instead of
the paper's complete communication; the constant is absorbed in `O(k D)`.  (3) Nodes are labelled
in the model; the program does not read the labels.  (4) The paper's continuous game with a
fractional strategy is replaced by an integer assignment with stable prices; the constant `896` is
not optimised.  (5) The targets are chosen by `Classical.choose`, the same choice for every robot;
local computation is not bounded in the model.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Rows.Potential

export MobilityMatters.Survey.CollaborativeExploration.PortTree (tree_not_mem_support tree_parent_unique tree_adj_dist tree_last_step adj_nbr dist_eq_zero_iff adj_dist exists_upPort upPort_unique rt arr Kw toAct oneInst)

/-! ## Part I: the game on a finite ultrametric set of leaves -/

section Game

variable {ν : Type*} [DecidableEq ν]

/-- The distance of two leaves, from the common depths `w`. -/
def gd (w : ν → ν → ℤ) (q r : ν) : ℤ := w q q + w r r - 2 * w q r

/-- The price of a leaf: the derivative of the potential. -/
def price (k : ℤ) (A : Finset ν) (w : ν → ν → ℤ) (x : ν → ℤ) (q : ν) : ℤ :=
  24 * k * w q q + 8 * ∑ r ∈ A, x r * w q r

/-- The potential of a configuration. -/
def pot (k : ℤ) (A : Finset ν) (w : ν → ν → ℤ) (x : ν → ℤ) : ℤ :=
  24 * k * ∑ r ∈ A, x r * w r r + 4 * ∑ q ∈ A, x q * ∑ r ∈ A, x r * w q r

/-- Move one robot from `q` to `p`. -/
def mv (x : ν → ℤ) (q p : ν) : ν → ℤ :=
  fun r => x r - (if r = q then 1 else 0) + (if r = p then 1 else 0)

/-- `w` is an ultrametric family of common depths on `A`. -/
structure Geo (A : Finset ν) (w : ν → ν → ℤ) : Prop where
  symm : ∀ q ∈ A, ∀ r ∈ A, w q r = w r q
  ultra : ∀ q ∈ A, ∀ r ∈ A, ∀ t ∈ A, w q r ≤ w q t ∨ w r t ≤ w q t
  diag : ∀ q ∈ A, ∀ r ∈ A, w q r ≤ w q q

/-- A configuration of `k` robots on `A`. -/
def Cfg (k : ℤ) (A : Finset ν) (z : ν → ℤ) : Prop := (∀ r ∈ A, 0 ≤ z r) ∧ ∑ r ∈ A, z r = k

/-- Stability: no single move gains more than its length. -/
def Stab (k : ℤ) (A : Finset ν) (w : ν → ν → ℤ) (x : ν → ℤ) : Prop :=
  ∀ q ∈ A, ∀ r ∈ A, price k A w x q - price k A w x r ≤ 5 * gd w q r

/-- The margin of a leaf: a configuration that leaves `l` empty is improved by filling it. -/
def Mg (k : ℤ) (A : Finset ν) (w : ν → ν → ℤ) (l : ν) : Prop :=
  ∀ z, Cfg k A z → z l = 0 → ∃ p ∈ A, 1 ≤ z p ∧
    w l l - w l p ≤ price k A w z p - price k A w z l - 4 * gd w l p

/-- Moving one unit from `q` to `p` changes the `f`-weighted sum over `A` by `-f q + f p`, where `hq` and `hp` place the source and target in `A`. -/
theorem sum_mv (A : Finset ν) (x f : ν → ℤ) {q p : ν} (hq : q ∈ A) (hp : p ∈ A) :
    ∑ r ∈ A, mv x q p r * f r = ∑ r ∈ A, x r * f r - f q + f p := by
  simp only [mv, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', hq, hp, ite_true]

/-- The total over `A` is unchanged by moving one unit from `q` to `p`, where `hq` and `hp` place the source and target in `A`. -/
theorem sum_mv_one (A : Finset ν) (x : ν → ℤ) {q p : ν} (hq : q ∈ A) (hp : p ∈ A) :
    ∑ r ∈ A, mv x q p r = ∑ r ∈ A, x r := by
  have := sum_mv A x (fun _ => 1) hq hp
  simpa using this

/-- After moving one unit from `q` to `p`, the price at `t` increases by `8 * (w t p - w t q)`, where `hq` and `hp` place the source and target in `A`. -/
theorem price_mv (k : ℤ) (A : Finset ν) (w : ν → ν → ℤ) (x : ν → ℤ) {q p : ν} (hq : q ∈ A)
    (hp : p ∈ A) (t : ν) :
    price k A w (mv x q p) t = price k A w x t + 8 * (w t p - w t q) := by
  unfold price
  rw [sum_mv A x (w t) hq hp]; ring

/-- Moving one unit from `q` to `p` changes the potential by `-price k A w x q + price k A w x p + 4 * gd w q p`; the ultrametric hypothesis `h` on `A` gives the symmetry used in the calculation. -/
theorem pot_mv {k : ℤ} {A : Finset ν} {w : ν → ν → ℤ} (h : Geo A w) (x : ν → ℤ) {q p : ν}
    (hq : q ∈ A) (hp : p ∈ A) :
    pot k A w (mv x q p) = pot k A w x - price k A w x q + price k A w x p + 4 * gd w q p := by
  unfold pot price gd
  rw [sum_mv A x (fun r => w r r) hq hp, sum_mv A x _ hq hp]
  simp only [sum_mv A x _ hq hp]
  have e : ∑ r ∈ A, x r * (∑ s ∈ A, x s * w r s - w r q + w r p)
      = ∑ r ∈ A, x r * ∑ s ∈ A, x s * w r s - ∑ r ∈ A, x r * w q r + ∑ r ∈ A, x r * w p r := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [h.symm r hr q hq, h.symm r hr p hp]; ring
  rw [e, h.symm p hp q hq]; ring

/-- If `z` is a configuration of `k` robots on `A` and `h1` gives `z q ≥ 1`, moving one unit from `q` to `p` (both in `A`) yields another such configuration. -/
theorem cfg_mv {k : ℤ} {A : Finset ν} {z : ν → ℤ} (h : Cfg k A z) {q p : ν} (hq : q ∈ A)
    (hp : p ∈ A) (h1 : 1 ≤ z q) : Cfg k A (mv z q p) := by
  refine ⟨fun r hr => ?_, by rw [sum_mv_one A z hq hp]; exact h.2⟩
  have := h.1 r hr
  unfold mv
  split_ifs with a b <;> first | omega | (subst a; omega)

omit [DecidableEq ν] in
/-- In a configuration of `k` robots on `A`, the count at any leaf `q ∈ A` is at most `k`, since the other counts are nonnegative and the total is `k`. -/
theorem cfg_le {k : ℤ} {A : Finset ν} {z : ν → ℤ} (h : Cfg k A z) {q : ν} (hq : q ∈ A) :
    z q ≤ k := by
  rw [← h.2]; exact Finset.single_le_sum (f := z) (fun i hi => h.1 i hi) hq

omit [DecidableEq ν] in
/-- Four-point condition. -/
theorem Geo.four {A : Finset ν} {w : ν → ν → ℤ} (h : Geo A w) {a b c d : ν} (ha : a ∈ A)
    (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) :
    w a b + w c d ≤ w a d + w b c ∨ w a c + w b d ≤ w a d + w b c := by
  have s1 := h.symm a ha b hb
  have s2 := h.symm a ha c hc
  have s3 := h.symm a ha d hd
  have s4 := h.symm b hb c hc
  have s5 := h.symm b hb d hd
  have s6 := h.symm c hc d hd
  have t1 := h.ultra a ha b hb d hd
  have t2 := h.ultra a ha c hc d hd
  have t3 := h.ultra b hb a ha c hc
  have t4 := h.ultra b hb d hd c hc
  omega

omit [DecidableEq ν] in
/-- Leaves are at comparable distance from their branching point. -/
theorem ratio {k : ℤ} (hk : 1 ≤ k) {A : Finset ν} {w : ν → ν → ℤ} (h : Geo A w) {x : ν → ℤ}
    (hx : Cfg k A x) (hs : Stab k A w x) {c p : ν} (hc : c ∈ A) (hp : p ∈ A) :
    w p p - w c p ≤ 2 * (w c c - w c p) := by
  have h1 := hs p hp c hc
  unfold price gd at h1
  have hsum : ∑ r ∈ A, x r * w c r - ∑ r ∈ A, x r * w p r ≤ k * (w c c - w c p) := by
    rw [← hx.2, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (hx.1 r hr)
    have a1 := h.ultra p hp c hc r hr
    have a2 := h.ultra c hc r hr p hp
    have a3 := h.diag c hc r hr
    have a4 := h.symm p hp c hc
    have a5 := h.symm r hr p hp
    have a6 := h.diag c hc p hp
    omega
  have a4 := h.symm p hp c hc
  have a6 := h.diag c hc p hp
  rw [a4] at h1
  by_contra hcon
  push Not at hcon
  obtain ⟨u, hu⟩ : ∃ u, u = w c c - w c p := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = w p p - w c p := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by omega
  have hvu : 2 * u + 1 ≤ v := by omega
  have key : 24 * k * (v - u) - 8 * (k * u) ≤ 5 * (u + v) := by
    have : 24 * k * (v - u) = 24 * k * w p p - 24 * k * w c c := by rw [hu, hv]; ring
    rw [← hu] at hsum
    have e2 : u + v = w p p + w c c - 2 * w c p := by omega
    rw [e2]; linarith
  nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ k - 1) hu0,
    mul_nonneg (by omega : (0:ℤ) ≤ k - 1) (by omega : (0:ℤ) ≤ v - 2 * u - 1)]

/-- Descent: a set with negative total holds a leaf all of whose balls are negative. -/
theorem descend {A : Finset ν} {w : ν → ν → ℤ} (h : Geo A w) (D : ν → ℤ) :
    ∀ n : ℕ, ∀ B ⊆ A, B.card = n → ∀ lo : ℤ, (∀ q ∈ B, ∀ r ∈ B, lo ≤ w q r) →
      ∑ r ∈ B, D r ≤ -1 → ∃ p ∈ B, D p ≤ -1 ∧
        ∑ r ∈ B, D r * (w p r - lo) ≤ -(w p p - lo) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B hB hn lo hlo hD
    have hne : B.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at hD
    obtain ⟨⟨q, r⟩, hqr, hmin⟩ := Finset.exists_min_image (B ×ˢ B) (fun t => w t.1 t.2)
      (hne.product hne)
    rw [Finset.mem_product] at hqr
    obtain ⟨hq, hr⟩ := hqr
    simp only at hq hr hmin
    set m := w q r
    have hm : ∀ a ∈ B, ∀ b ∈ B, m ≤ w a b := fun a ha b hb =>
      hmin (a, b) (Finset.mem_product.2 ⟨ha, hb⟩)
    have hlom : lo ≤ m := hlo q hq r hr
    -- it is enough to argue with the level `m`
    suffices hs : ∃ p ∈ B, D p ≤ -1 ∧ ∑ r ∈ B, D r * (w p r - m) ≤ -(w p p - m) by
      obtain ⟨p, hp, h1, h2⟩ := hs
      refine ⟨p, hp, h1, ?_⟩
      have e : ∑ r ∈ B, D r * (w p r - lo) = ∑ r ∈ B, D r * (w p r - m)
          + (m - lo) * ∑ r ∈ B, D r := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e]; nlinarith
    -- split `B` in `C` and its complement, with common depth `m` across
    have split : ∀ C ⊆ B, C ≠ B → C.Nonempty → (∀ a ∈ C, ∀ b ∈ B \ C, w a b = m) →
        ∃ p ∈ B, D p ≤ -1 ∧ ∑ r ∈ B, D r * (w p r - m) ≤ -(w p p - m) := by
      intro C hC hCB hCn hcross
      have hsum := Finset.sum_sdiff (f := D) hC
      have hcard := Finset.card_sdiff_add_card_eq_card hC
      have hCc : C.card < B.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hC, hCB⟩)
      have hCp := Finset.card_pos.2 hCn
      rcases le_or_gt (∑ r ∈ C, D r) (-1) with h1 | h1
      · obtain ⟨p, hp, a1, a2⟩ := ih C.card (by omega) C (hC.trans hB) rfl m
          (fun a ha b hb => hm a (hC ha) b (hC hb)) h1
        refine ⟨p, hC hp, a1, ?_⟩
        rw [← Finset.sum_sdiff hC, Finset.sum_eq_zero (s := B \ C), zero_add]
        · exact a2
        · intro b hb; rw [hcross p hp b hb]; ring
      · obtain ⟨p, hp, a1, a2⟩ := ih (B \ C).card (by omega) (B \ C)
          (Finset.sdiff_subset.trans hB) rfl m
          (fun a ha b hb => hm a (Finset.sdiff_subset ha) b (Finset.sdiff_subset hb)) (by omega)
        refine ⟨p, Finset.sdiff_subset hp, a1, ?_⟩
        rw [← Finset.sum_sdiff hC, Finset.sum_eq_zero (s := C), add_zero]
        · exact a2
        · intro b hb
          rw [h.symm p (hB (Finset.sdiff_subset hp)) b (hB (hC hb)), hcross b hb p hp]; ring
    rcases eq_or_ne B {q} with hBq | hBq
    · refine ⟨q, hq, ?_, ?_⟩
      · rw [hBq] at hD; simpa using hD
      · have : r = q := by rw [hBq] at hr; simpa using hr
        have hmq : m = w q q := by show w q r = _; rw [this]
        rw [hBq, Finset.sum_singleton, hmq]; simp
    · by_cases hqm : w q q = m
      · refine split {q} (by simpa using hq) hBq.symm ⟨q, by simp⟩ ?_
        intro a ha b hb
        rw [Finset.mem_singleton] at ha; subst ha
        have := hm a hq b (Finset.sdiff_subset hb)
        have := h.diag a (hB hq) b (hB (Finset.sdiff_subset hb))
        omega
      · refine split (B.filter fun b => m < w q b) (Finset.filter_subset _ _) ?_ ?_ ?_
        · intro he
          have : r ∈ B.filter fun b => m < w q b := by rw [he]; exact hr
          exact absurd (Finset.mem_filter.1 this).2 (lt_irrefl _)
        · exact ⟨q, Finset.mem_filter.2 ⟨hq, lt_of_le_of_ne (hm q hq q hq) (Ne.symm hqm)⟩⟩
        · intro a ha b hb
          obtain ⟨ha, ha'⟩ := Finset.mem_filter.1 ha
          obtain ⟨hb, hb'⟩ := Finset.mem_sdiff.1 hb
          have hb2 : ¬ m < w q b := fun hh => hb' (Finset.mem_filter.2 ⟨hb, hh⟩)
          have := h.ultra q (hB hq) a (hB ha) b (hB hb)
          have := hm a ha b hb
          omega

/-- Ascent from `c`: either a good leaf in the ball, or all balls around `c` have surplus `2`. -/
theorem ascend {A : Finset ν} {w : ν → ν → ℤ} (h : Geo A w) (D : ν → ℤ) {c : ν} (hc : c ∈ A)
    (hG : 2 ≤ ∑ r ∈ A.filter (fun r => w c r = w c c), D r) :
    ∀ n : ℕ, ∀ B ⊆ A, B.card = n → c ∈ B → A.filter (fun r => w c r = w c c) ⊆ B →
      ∀ lo : ℤ, (∀ r ∈ B, lo ≤ w c r) →
      (∃ p ∈ B, D p ≤ -1 ∧ w c p < w c c ∧
        2 * (w c c - w c p) + (w p p - w c p) ≤ ∑ r ∈ B, D r * (w c r - w p r)) ∨
      (2 ≤ ∑ r ∈ B, D r ∧ 2 * (w c c - lo) ≤ ∑ r ∈ B, D r * (w c r - lo)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B hB hn hcB hGB lo hlo
    obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image B (fun t => w c t) ⟨c, hcB⟩
    set m := w c q
    have hlom : lo ≤ m := hlo q hq
    have lift : 2 ≤ ∑ r ∈ B, D r → 2 * (w c c - m) ≤ ∑ r ∈ B, D r * (w c r - m) →
        2 * (w c c - lo) ≤ ∑ r ∈ B, D r * (w c r - lo) := by
      intro h1 h2
      have e : ∑ r ∈ B, D r * (w c r - lo) = ∑ r ∈ B, D r * (w c r - m)
          + (m - lo) * ∑ r ∈ B, D r := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e]; nlinarith
    by_cases hmc : m = w c c
    · right
      have hBG : B = A.filter (fun r => w c r = w c c) := by
        refine Finset.Subset.antisymm (fun r hr => ?_) hGB
        have := hmin r hr
        have := h.diag c hc r (hB hr)
        exact Finset.mem_filter.2 ⟨hB hr, by omega⟩
      have h1 : 2 ≤ ∑ r ∈ B, D r := by rw [hBG]; exact hG
      refine ⟨h1, lift h1 ?_⟩
      rw [Finset.sum_eq_zero]
      · omega
      · intro r hr
        have := hmin r hr
        have := h.diag c hc r (hB hr)
        have e : w c r - m = 0 := by omega
        rw [e, mul_zero]
    · have hcm : m < w c c := lt_of_le_of_ne (h.diag c hc q (hB hq)) hmc
      set C := B.filter fun b => m < w c b with hCdef
      have hC : C ⊆ B := Finset.filter_subset _ _
      have hcC : c ∈ C := Finset.mem_filter.2 ⟨hcB, hcm⟩
      have hCc : C.card < B.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hC, fun he => ?_⟩)
        have : q ∈ C := by rw [he]; exact hq
        exact absurd (Finset.mem_filter.1 this).2 (lt_irrefl _)
      have hGC : A.filter (fun r => w c r = w c c) ⊆ C := fun r hr =>
        Finset.mem_filter.2 ⟨hGB hr, by rw [(Finset.mem_filter.1 hr).2]; exact hcm⟩
      have hout : ∀ b ∈ B \ C, w c b = m := by
        intro b hb
        obtain ⟨hb, hb'⟩ := Finset.mem_sdiff.1 hb
        have : ¬ m < w c b := fun hh => hb' (Finset.mem_filter.2 ⟨hb, hh⟩)
        have := hmin b hb
        omega
      have hcross : ∀ a ∈ C, ∀ b ∈ B \ C, w a b = m := by
        intro a ha b hb
        have h1 := (Finset.mem_filter.1 ha).2
        have h2 := hout b hb
        have hb1 := (Finset.mem_sdiff.1 hb).1
        have h3 := h.ultra c hc a (hB (hC ha)) b (hB hb1)
        have h4 := h.ultra a (hB (hC ha)) c hc b (hB hb1)
        have h5 := h.symm a (hB (hC ha)) c hc
        omega
      have hsum := Finset.sum_sdiff (f := D) hC
      rcases ih C.card (by omega) C (hC.trans hB) rfl hcC hGC m
          (fun r hr => le_of_lt (Finset.mem_filter.1 hr).2) with ⟨p, hp, a1, a2, a3⟩ | ⟨a1, a2⟩
      · left
        refine ⟨p, hC hp, a1, a2, a3.trans (le_of_eq ?_)⟩
        rw [← Finset.sum_sdiff hC, Finset.sum_eq_zero (s := B \ C), zero_add]
        intro b hb
        rw [hout b hb, hcross p hp b hb]; ring
      · have hCs : ∑ r ∈ B, D r * (w c r - m) = ∑ r ∈ C, D r * (w c r - m) := by
          rw [← Finset.sum_sdiff hC, Finset.sum_eq_zero (s := B \ C), zero_add]
          intro b hb
          rw [hout b hb]; ring
        rcases le_or_gt 2 (∑ r ∈ B, D r) with h1 | h1
        · right
          exact ⟨h1, lift h1 (by rw [hCs]; exact a2)⟩
        · left
          have hBC : ∀ a ∈ B \ C, a ∈ A := fun a ha => hB (Finset.sdiff_subset ha)
          obtain ⟨p, hp, b1, b2⟩ := descend h D _ (B \ C) (Finset.sdiff_subset.trans hB) rfl m
            (fun a ha b hb => by
              have h3 := h.ultra a (hBC a ha) c hc b (hBC b hb)
              have h4 := hout a ha
              have h5 := hout b hb
              have h6 := h.symm a (hBC a ha) c hc
              omega) (by omega)
          have hpm := hout p hp
          refine ⟨p, Finset.sdiff_subset hp, b1, by omega, ?_⟩
          have e : ∑ r ∈ B, D r * (w c r - w p r) = ∑ r ∈ B, D r * (w c r - m)
              - ∑ r ∈ B \ C, D r * (w p r - m) := by
            have e2 : ∑ r ∈ B, D r * (w p r - m) = ∑ r ∈ B \ C, D r * (w p r - m) := by
              rw [← Finset.sum_sdiff hC, Finset.sum_eq_zero (s := C), add_zero]
              intro b hb
              rw [h.symm p (hBC p hp) b (hB (hC hb)), hcross b hb p hp]; ring
            rw [← e2, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [e, hCs, hpm]; linarith

/-- **The comparison lemma**: if a stable `x` has at least two robots more than `z` at the point of
`c`, then moving a robot of `z` to `c` gains five times the way up from `c`. -/
theorem compare {k : ℤ} (hk : 1 ≤ k) {A : Finset ν} {w : ν → ν → ℤ} (h : Geo A w) {x z : ν → ℤ}
    (hx : Cfg k A x) (hz : Cfg k A z) (hs : Stab k A w x) {c : ν} (hc : c ∈ A)
    (hG : ∑ r ∈ A.filter (fun r => w c r = w c c), z r + 2
      ≤ ∑ r ∈ A.filter (fun r => w c r = w c c), x r) :
    ∃ p ∈ A, 1 ≤ z p ∧ w c p < w c c ∧
      5 * (w c c - w c p) ≤ price k A w z p - price k A w z c - 4 * gd w c p := by
  have h0 : ∑ r ∈ A, (x r - z r) = 0 := by
    rw [Finset.sum_sub_distrib, hx.2, hz.2, sub_self]
  obtain ⟨lo, hlo⟩ : ∃ lo, ∀ r ∈ A, lo ≤ w c r := by
    obtain ⟨q, _, hq⟩ := Finset.exists_min_image A (fun t => w c t) ⟨c, hc⟩
    exact ⟨_, hq⟩
  rcases ascend h (fun r => x r - z r) hc (by rw [Finset.sum_sub_distrib]; omega) _ A
      (Finset.Subset.refl _) rfl hc (Finset.filter_subset _ _) lo hlo with
    ⟨p, hp, a1, a2, a3⟩ | ⟨a1, _⟩
  · refine ⟨p, hp, by have := hx.1 p hp; omega, a2, ?_⟩
    have r1 := ratio hk h hx hs hc hp
    have r2 := hs c hc p hp
    have e : ∑ r ∈ A, (x r - z r) * (w c r - w p r)
        = (∑ r ∈ A, x r * w c r - ∑ r ∈ A, x r * w p r)
          - (∑ r ∈ A, z r * w c r - ∑ r ∈ A, z r * w p r) := by
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e] at a3
    unfold price gd at *
    linarith
  · omega

/-- The core of stability after one move `c → p`, where `p` minimises `price + 5 distance`. -/
theorem stab_move {k : ℤ} {A : Finset ν} {w : ν → ν → ℤ} (h : Geo A w) {x : ν → ℤ} {c p q r : ν}
    (hc : c ∈ A) (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A)
    (hF : price k A w x p + 5 * gd w c p ≤ price k A w x r + 5 * gd w c r)
    (h1 : q ≠ p → price k A w x q - price k A w x r ≤ 5 * gd w q r)
    (h2 : q ≠ p → price k A w x q - price k A w x p ≤ 5 * gd w q p) :
    price k A w (mv x c p) q - price k A w (mv x c p) r ≤ 5 * gd w q r := by
  rw [price_mv k A w x hc hp, price_mv k A w x hc hp]
  have s1 := h.symm c hc p hp
  have s2 := h.symm c hc r hr
  have s3 := h.symm c hc q hq
  have s4 := h.symm p hp r hr
  have s5 := h.symm p hp q hq
  by_cases hqp : q = p
  · subst hqp
    have t1 := h.ultra c hc q hq r hr
    have t2 := h.diag q hq c hc
    have t3 := h.diag q hq r hr
    unfold gd at *
    omega
  · have h1 := h1 hqp
    have h2 := h2 hqp
    have f := h.four hc hr hp hq
    have s6 := h.symm r hr q hq
    unfold gd at *
    omega

/-- The elongation of the leaves of `G` by `δ`. -/
def elong (w : ν → ν → ℤ) (G : Finset ν) (δ : ℤ) (q r : ν) : ℤ :=
  w q r + if q = r ∧ q ∈ G then δ else 0

/-- Elongating by `δ` raises the diagonal entry at a leaf `q ∈ G` by `δ`. -/
theorem elong_diag_mem {w : ν → ν → ℤ} {G : Finset ν} {δ : ℤ} {q : ν} (h : q ∈ G) :
    elong w G δ q q = w q q + δ := by simp [elong, h]

/-- Elongating by `δ` leaves the diagonal entry at a leaf `q ∉ G` unchanged. -/
theorem elong_diag_not {w : ν → ν → ℤ} {G : Finset ν} {δ : ℤ} {q : ν} (h : q ∉ G) :
    elong w G δ q q = w q q := by simp [elong, h]

/-- Elongating by `δ` leaves every off-diagonal entry unchanged: only diagonal entries of leaves in `G` are raised. -/
theorem elong_ne {w : ν → ν → ℤ} {G : Finset ν} {δ : ℤ} {q r : ν} (h : q ≠ r) :
    elong w G δ q r = w q r := by simp [elong, h]

/-- The `x`-weighted sum of `elong w G δ` against `q` differs from the same sum for `w` only in the `r = q` term, by `δ * x q` when `q ∈ G` and by nothing otherwise. -/
theorem sum_elong {A G : Finset ν} (_hGA : G ⊆ A) (w : ν → ν → ℤ) (δ : ℤ) (x : ν → ℤ) {q : ν}
    (hq : q ∈ A) : ∑ r ∈ A, x r * elong w G δ q r
      = ∑ r ∈ A, x r * w q r + if q ∈ G then δ * x q else 0 := by
  simp only [elong, mul_add, Finset.sum_add_distrib]
  congr 1
  by_cases h : q ∈ G
  · simp [h, hq, mul_comm]
  · simp [h]

/-- Elongating `w` by `δ` on `G ⊆ A` raises the price at `q` by `δ * (24 * k + 8 * x q)` when `q ∈ G`, and leaves it unchanged otherwise. -/
theorem price_elong {k : ℤ} {A G : Finset ν} (hGA : G ⊆ A) (w : ν → ν → ℤ) (δ : ℤ) (x : ν → ℤ)
    {q : ν} (hq : q ∈ A) : price k A (elong w G δ) x q
      = price k A w x q + if q ∈ G then δ * (24 * k + 8 * x q) else 0 := by
  unfold price
  rw [sum_elong hGA w δ x hq]
  by_cases h : q ∈ G
  · rw [elong_diag_mem h, ite_eq_left h, ite_eq_left h]; ring
  · rw [elong_diag_not h, ite_eq_right h, ite_eq_right h]; ring

/-- Elongating `w` by `δ` on `G ⊆ A` raises the potential by `δ * ∑ r ∈ G, (24 * k * x r + 4 * (x r * x r))`. -/
theorem pot_elong {k : ℤ} {A G : Finset ν} (hGA : G ⊆ A) (w : ν → ν → ℤ) (δ : ℤ) (x : ν → ℤ) :
    pot k A (elong w G δ) x
      = pot k A w x + δ * ∑ r ∈ G, (24 * k * x r + 4 * (x r * x r)) := by
  unfold pot
  have e1 : ∑ r ∈ A, x r * elong w G δ r r = ∑ r ∈ A, x r * w r r + δ * ∑ r ∈ G, x r := by
    have : ∀ r ∈ A, x r * elong w G δ r r = x r * w r r + if r ∈ G then δ * x r else 0 := by
      intro r _
      by_cases h : r ∈ G
      · rw [elong_diag_mem h, ite_eq_left h]; ring
      · rw [elong_diag_not h, ite_eq_right h]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hGA, Finset.mul_sum]
  have e2 : ∑ q ∈ A, x q * ∑ r ∈ A, x r * elong w G δ q r
      = ∑ q ∈ A, x q * ∑ r ∈ A, x r * w q r + δ * ∑ r ∈ G, x r * x r := by
    have : ∀ q ∈ A, x q * ∑ r ∈ A, x r * elong w G δ q r
        = x q * ∑ r ∈ A, x r * w q r + if q ∈ G then δ * (x q * x q) else 0 := by
      intro q hq
      rw [sum_elong hGA w δ x hq]
      by_cases h : q ∈ G
      · rw [ite_eq_left h, ite_eq_left h]; ring
      · rw [ite_eq_right h, ite_eq_right h]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hGA, Finset.mul_sum]
  rw [e1, e2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- Elongating `w` by a nonnegative `δ` on `G` preserves `Geo A w`: raising only the diagonal entries at leaves in `G` does not disturb symmetry, the ultrametric condition, or the diagonal bound. -/
theorem geo_elong {A G : Finset ν} {w : ν → ν → ℤ} (h : Geo A w) {δ : ℤ} (hδ : 0 ≤ δ) :
    Geo A (elong w G δ) := by
  have le : ∀ q r, w q r ≤ elong w G δ q r := fun q r => by
    unfold elong; split_ifs <;> omega
  refine ⟨fun q hq r hr => ?_, fun q hq r hr t ht => ?_, fun q hq r hr => ?_⟩
  · by_cases e : q = r
    · subst e; rfl
    · rw [elong_ne e, elong_ne (Ne.symm e)]; exact h.symm q hq r hr
  · by_cases e : q = r
    · subst e; right; exact le_rfl
    · by_cases e' : r = t
      · subst e'; left; exact le_rfl
      · rw [elong_ne e, elong_ne e']
        have := le q t
        rcases h.ultra q hq r hr t ht with a | a
        · left; omega
        · right; omega
  · by_cases e : q = r
    · subst e; exact le_rfl
    · rw [elong_ne e]; exact (h.diag q hq r hr).trans (le q q)

/-- **The elongation step.**  The leaves of `G` stand at one point, at distance `≥ 12 k δ` below
the branching to every other leaf, and hold in total more than `|G|` robots in a balanced way.
They are elongated by `δ`, and one robot of a fullest leaf `c` moves to the best leaf `p`. -/
theorem elong_step {k : ℤ} (hk : 1 ≤ k) {A G : Finset ν} {w : ν → ν → ℤ} (h : Geo A w)
    {x : ν → ℤ} (hx : Cfg k A x) (hx1 : ∀ r ∈ A, 1 ≤ x r) (hs : Stab k A w x)
    (hm : ∀ l ∈ A, Mg k A w l) (hGA : G ⊆ A) {δ : ℤ} (hδ : 1 ≤ δ)
    (hpt : ∀ c ∈ G, ∀ c' ∈ G, w c c' = w c c)
    (hout : ∀ c ∈ G, ∀ q ∈ A, q ∉ G → 24 * k * δ ≤ 2 * (w c c - w c q))
    (hbal : ∀ c ∈ G, ∀ c' ∈ G, x c ≤ x c' + 1) (hX : (G.card : ℤ) + 1 ≤ ∑ r ∈ G, x r)
    {c : ν} (hc : c ∈ G) (hcmax : ∀ c' ∈ G, x c' ≤ x c) :
    2 ≤ x c ∧ ∃ p ∈ A, Stab k A (elong w G δ) (mv x c p) ∧ (∀ l ∈ A, Mg k A (elong w G δ) l) ∧
      Cfg k A (mv x c p) ∧ (∀ r ∈ A, 1 ≤ mv x c p r) ∧
      pot k A (elong w G δ) (mv x c p) + gd (elong w G δ) c p
        ≤ pot k A w x + 48 * k * δ * ∑ r ∈ G, x r ∧
      ∀ z, Cfg k A z → ∃ z', Cfg k A z' ∧
        pot k A w z' + 24 * k * δ * (∑ r ∈ G, x r - 1) ≤ pot k A (elong w G δ) z := by
  set w' := elong w G δ with hw'
  have h' : Geo A w' := geo_elong h (by omega)
  have hcA := hGA hc
  have hkδ : 24 * δ ≤ 24 * k * δ := by nlinarith
  have hc2 : 2 ≤ x c := by
    by_contra hcon
    have : ∑ r ∈ G, x r ≤ ∑ r ∈ G, (1 : ℤ) :=
      Finset.sum_le_sum fun r hr => by have := hcmax r hr; omega
    simp at this; omega
  have hball : ∀ c ∈ G, A.filter (fun r => w c r = w c c) = G := by
    intro c hc
    ext r
    rw [Finset.mem_filter]
    refine ⟨fun hr => ?_, fun hr => ⟨hGA hr, hpt c hc r hr⟩⟩
    by_contra hn
    have := hout c hc r hr.1 hn
    omega
  have hrow : ∀ c ∈ G, ∀ c' ∈ G, ∀ t ∈ A, w c t = w c' t := by
    intro c hc c' hc' t ht
    have a1 := h.ultra c (hGA hc) c' (hGA hc') t ht
    have a2 := h.ultra c' (hGA hc') c (hGA hc) t ht
    have a3 := hpt c hc c' hc'
    have a4 := hpt c' hc' c hc
    have a5 := h.symm c (hGA hc) c' (hGA hc')
    have a6 := h.diag c (hGA hc) t ht
    have a7 := h.diag c' (hGA hc') t ht
    omega
  have hprow : ∀ c ∈ G, ∀ c' ∈ G, price k A w x c = price k A w x c' := by
    intro c hc c' hc'
    have a1 := hs c (hGA hc) c' (hGA hc')
    have a2 := hs c' (hGA hc') c (hGA hc)
    have a3 := hpt c hc c' hc'
    have a4 := hpt c' hc' c hc
    have a5 := h.symm c (hGA hc) c' (hGA hc')
    unfold gd at a1 a2
    omega
  have hP : ∀ z : ν → ℤ, ∀ q ∈ A, q ∈ G →
      price k A w' z q = price k A w z q + δ * (24 * k + 8 * z q) := fun z q hq hG => by
    rw [hw', price_elong hGA w δ z hq, ite_eq_left hG]
  have hP' : ∀ z : ν → ℤ, ∀ q ∈ A, q ∉ G → price k A w' z q = price k A w z q :=
    fun z q hq hG => by rw [hw', price_elong hGA w δ z hq, ite_eq_right hG, add_zero]
  have hPle : ∀ q ∈ A, price k A w x q ≤ price k A w' x q := fun q hq => by
    by_cases hG : q ∈ G
    · rw [hP x q hq hG]
      have := hx.1 q hq
      nlinarith
    · rw [hP' x q hq hG]
  have hdle : ∀ q ∈ A, ∀ r ∈ A, gd w q r ≤ gd w' q r := by
    intro q hq r hr
    by_cases e : q = r
    · subst e; unfold gd; omega
    · unfold gd
      rw [hw', elong_ne e]
      have hh : ∀ t, w t t ≤ elong w G δ t t := fun t => by unfold elong; split_ifs <;> omega
      have := hh q
      have := hh r
      omega
  -- the best leaf
  obtain ⟨p, hp, hpmin⟩ := Finset.exists_min_image A
    (fun t => price k A w' x t + 5 * gd w' c t) ⟨c, hcA⟩
  have hpc : price k A w' x p + 5 * gd w' c p ≤ price k A w' x c := by
    have := hpmin c hcA
    have e : gd w' c c = 0 := by unfold gd; ring
    simp only [e] at this; omega
  have hpG : p ≠ c → p ∉ G := by
    intro hne hG
    have a1 := hprow p hG c hc
    have a2 := hbal c hc p hG
    rw [hP x p hp hG, hP x c hcA hc] at hpc
    have : gd w' c p = 2 * δ := by
      unfold gd
      rw [hw', elong_ne hne.symm, elong_diag_mem hc, elong_diag_mem hG]
      have := hpt c hc p hG
      have := hpt p hG c hc
      have := h.symm c hcA p hp
      omega
    rw [this] at hpc
    nlinarith
  have hstab0 : ∀ q ∈ A, q ∉ G → ∀ r ∈ A, price k A w' x q - price k A w' x r ≤ 5 * gd w' q r := by
    intro q hq hqG r hr
    rw [hP' x q hq hqG]
    have := hs q hq r hr
    have := hPle r hr
    have := hdle q hq r hr
    omega
  have hin : ∀ q ∈ G, ∀ r ∈ G, q ≠ r → gd w' q r = 2 * δ := by
    intro q hq r hr hne
    unfold gd
    rw [hw', elong_ne hne, elong_diag_mem hq, elong_diag_mem hr]
    have := hpt q hq r hr
    have := hpt r hr q hq
    have := h.symm q (hGA hq) r (hGA hr)
    omega
  refine ⟨hc2, p, hp, ?_, ?_, cfg_mv hx hcA hp (by omega), ?_, ?_, ?_⟩
  · -- stability
    intro q hq r hr
    by_cases hqG : q ∈ G
    · by_cases hrG : r ∈ G
      · by_cases hqr : q = r
        · subst hqr; unfold gd; omega
        rw [price_mv k A w' x hcA hp, price_mv k A w' x hcA hp, hin q hqG r hrG hqr,
          hP x q hq hqG, hP x r hr hrG]
        have a1 := hprow q hqG r hrG
        have a2 := hbal q hqG r hrG
        have a3 := hcmax q hqG
        have a4 := hcmax r hrG
        by_cases hpc' : p = c
        · subst hpc'; nlinarith
        have hpnG := hpG hpc'
        have b1 : w' q p = w' r p := by
          rw [hw', elong_ne (fun e : q = p => hpnG (by rw [← e]; exact hqG)), elong_ne (fun e : r = p => hpnG (by rw [← e]; exact hrG))]
          exact hrow q hqG r hrG p hp
        have b2 : ∀ t ∈ G, w' t c = w c c + if t = c then δ else 0 := by
          intro t ht
          by_cases e : t = c
          · subst e; rw [hw', elong_diag_mem ht, ite_eq_left rfl]
          · rw [hw', elong_ne e, ite_eq_right e, add_zero, h.symm t (hGA ht) c hcA]; exact hpt c hc t ht
        rw [b1, b2 q hqG, b2 r hrG]
        by_cases e1 : q = c
        · have e2 : r ≠ c := fun e => hqr (e1.trans e.symm)
          rw [ite_eq_left e1, ite_eq_right e2]; nlinarith
        · rw [ite_eq_right e1]
          by_cases e2 : r = c
          · rw [ite_eq_left e2]; subst e2; nlinarith
          · rw [ite_eq_right e2]; nlinarith
      · -- `q ∈ G`, `r ∉ G`
        have hqr : q ≠ r := fun e => hrG (e ▸ hqG)
        by_cases hpc' : p = c
        · subst hpc'
          rw [price_mv k A w' x hcA hp, price_mv k A w' x hcA hp]
          have a1 := hpmin r hr
          have e : gd w' p p = 0 := by unfold gd; ring
          simp only [e] at a1
          have a2 := hprow q hqG p hc
          have a3 := hcmax q hqG
          have a4 : gd w' p r = gd w' q r := by
            unfold gd
            rw [hw', elong_ne hqr, elong_ne (fun e : p = r => hrG (by rw [← e]; exact hc)), elong_diag_mem hqG,
              elong_diag_mem hc, hrow q hqG p hc r hr]
            have := hpt q hqG p hc
            have := hpt p hc q hqG
            have := h.symm q hq p hcA
            omega
          have a5 : price k A w' x q ≤ price k A w' x p := by
            rw [hP x q hq hqG, hP x p hcA hc, a2]; nlinarith
          rw [← a4]; omega
        · have hpnG := hpG hpc'
          rw [price_mv k A w' x hcA hp, price_mv k A w' x hcA hp, hP x q hq hqG, hP' x r hr hrG]
          have a1 := hs q hq r hr
          have a2 := hdle q hq r hr
          have a3 := cfg_le hx hq
          have b1 : w' q p = w c p := by
            rw [hw', elong_ne (fun e : q = p => hpnG (by rw [← e]; exact hqG))]; exact hrow q hqG c hc p hp
          have b2 : w' r c = w c r := by
            rw [hw', elong_ne (fun e : r = c => hrG (by rw [e]; exact hc))]; exact h.symm r hr c hcA
          have b3 : w c c ≤ w' q c := by
            have : w q c ≤ w' q c := by rw [hw']; unfold elong; split_ifs <;> omega
            have := hpt c hc q hqG
            have := h.symm c hcA q hq
            omega
          have b4 : w r p ≤ w' r p := by rw [hw']; unfold elong; split_ifs <;> omega
          have b5 := h.ultra r hr c hcA p hp
          have b6 := h.symm r hr c hcA
          have b7 := hout c hc p hp hpnG
          have b8 := hout c hc r hr hrG
          have b9 : δ * (24 * k + 8 * x q) ≤ 2 * (24 * k * δ) := by nlinarith
          rw [b1, b2]
          omega
    · exact stab_move h' hcA hp hq hr (hpmin r hr) (fun _ => hstab0 q hq hqG r hr)
        (fun _ => hstab0 q hq hqG p hp)
  · -- margins
    intro l hl z hz hzl
    by_cases hlG : l ∈ G
    · rcases le_or_gt (∑ r ∈ G, x r - 1) (∑ r ∈ G, z r) with h1 | h1
      · obtain ⟨c', hc', h2⟩ : ∃ c' ∈ G, 2 ≤ z c' := by
          by_contra hcon
          push Not at hcon
          have e := Finset.add_sum_erase G z hlG
          have : ∑ r ∈ G.erase l, z r ≤ ∑ r ∈ G.erase l, (1 : ℤ) :=
            Finset.sum_le_sum fun r hr => by have := hcon r (Finset.mem_of_mem_erase hr); omega
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hlG] at this
          have hpos := Finset.card_pos.2 ⟨l, hlG⟩
          have : ((G.card - 1 : ℕ) : ℤ) = G.card - 1 := by omega
          omega
        have hne : l ≠ c' := by rintro rfl; omega
        refine ⟨c', hGA hc', by omega, ?_⟩
        rw [hP z c' (hGA hc') hc', hP z l hl hlG, hin l hlG c' hc' hne]
        have e1 : price k A w z c' = price k A w z l := by
          unfold price
          rw [Finset.sum_congr rfl fun r hr => by rw [hrow c' hc' l hlG r hr]]
          have a3 := hpt l hlG c' hc'
          have a4 := hpt c' hc' l hlG
          have a5 := h.symm l hl c' (hGA hc')
          rw [show w c' c' = w l l by omega]
        have e2 : w' l l - w' l c' = δ := by
          rw [hw', elong_ne hne, elong_diag_mem hlG, hpt l hlG c' hc']; ring
        rw [e1, e2, hzl]; nlinarith
      · obtain ⟨p', hp', b1, b2, b3⟩ := compare hk h hx hz hs hl
          (by rw [hball l hlG]; omega)
        have hpnG : p' ∉ G := fun hG => by have := hpt l hlG p' hG; omega
        have hne : l ≠ p' := fun e => hpnG (e ▸ hlG)
        refine ⟨p', hp', b1, ?_⟩
        rw [hP' z p' hp' hpnG, hP z l hl hlG, hzl]
        have a1 := hout l hlG p' hp' hpnG
        unfold gd at b3 ⊢
        rw [hw', elong_ne hne, elong_diag_mem hlG, elong_diag_not hpnG]
        have : δ * (24 * k + 8 * 0) = 24 * k * δ := by ring
        omega
    · obtain ⟨p', hp', b1, b2⟩ := hm l hl z hz hzl
      have hne : l ≠ p' := by rintro rfl; omega
      refine ⟨p', hp', b1, ?_⟩
      rw [hP' z l hl hlG]
      unfold gd at b2 ⊢
      rw [hw', elong_ne hne, elong_diag_not hlG]
      by_cases hpG' : p' ∈ G
      · rw [← hw', hP z p' hp' hpG', hw', elong_diag_mem hpG']
        nlinarith
      · rw [← hw', hP' z p' hp' hpG', hw', elong_diag_not hpG']
        exact b2
  · intro r hr
    have := hx1 r hr
    unfold mv
    split_ifs with e1 e2 <;> first | omega | (subst e1; omega)
  · rw [pot_mv h' x hcA hp, hw', pot_elong hGA, ← hw']
    have a1 : ∑ r ∈ G, (24 * k * x r + 4 * (x r * x r)) ≤ ∑ r ∈ G, 48 * k * x r := by
      refine Finset.sum_le_sum fun r hr => ?_
      have := cfg_le hx (hGA hr)
      have := hx.1 r (hGA hr)
      nlinarith
    rw [← Finset.mul_sum] at a1
    nlinarith
  · -- the comparison configuration
    have hmain : ∀ n : ℕ, ∀ z, Cfg k A z → (∑ r ∈ G, x r - 1 - ∑ r ∈ G, z r) ≤ n →
        ∃ z', Cfg k A z' ∧
          pot k A w z' + 24 * k * δ * (∑ r ∈ G, x r - 1) ≤ pot k A w' z := by
      have hbase : ∀ z, Cfg k A z → (∑ r ∈ G, x r - 1 ≤ ∑ r ∈ G, z r) → ∃ z', Cfg k A z' ∧
          pot k A w z' + 24 * k * δ * (∑ r ∈ G, x r - 1) ≤ pot k A w' z := by
        intro z hz h1
        refine ⟨z, hz, ?_⟩
        rw [hw', pot_elong hGA]
        have a1 : 24 * k * ∑ r ∈ G, z r ≤ ∑ r ∈ G, (24 * k * z r + 4 * (z r * z r)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun r _ => by nlinarith [mul_self_nonneg (z r)]
        have a2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℤ) ≤ 24 * k)
        nlinarith
      intro n
      induction n with
      | zero => intro z hz h1; exact hbase z hz (by push_cast at h1; omega)
      | succ n ih =>
        intro z hz h1
        rcases le_or_gt (∑ r ∈ G, x r - 1) (∑ r ∈ G, z r) with h2 | h2
        · exact hbase z hz h2
        obtain ⟨p', hp', b1, b2, b3⟩ := compare hk h hx hz hs hcA (by rw [hball c hc]; omega)
        have hpnG : p' ∉ G := fun hG => by have := hpt c hc p' hG; omega
        have hne : p' ≠ c := fun e => hpnG (e ▸ hc)
        obtain ⟨z', hz', h3⟩ := ih (mv z p' c) (cfg_mv hz hp' hcA b1) (by
          have : ∑ r ∈ G, mv z p' c r = ∑ r ∈ G, z r + 1 := by
            simp [mv, Finset.sum_add_distrib, Finset.sum_sub_distrib, hpnG, hc]
          rw [this]; push_cast at h1 ⊢; omega)
        refine ⟨z', hz', h3.trans ?_⟩
        rw [pot_mv h' z hp' hcA, hP' z p' hp' hpnG, hP z c hcA hc]
        have a1 := hout c hc p' hp' hpnG
        have a2 := cfg_le hz hcA
        have a3 : δ * (24 * k + 8 * z c) ≤ 32 * k * δ := by nlinarith
        have a4 := h.symm c hcA p' hp'
        unfold gd at b3 ⊢
        rw [hw', elong_ne hne, elong_diag_mem hc, elong_diag_not hpnG]
        nlinarith
    intro z hz
    exact hmain (∑ r ∈ G, x r - 1 - ∑ r ∈ G, z r).toNat z hz (Int.self_le_toNat _)

/-- If `l ∈ A` and `x l = 0`, deleting `l` from `A` does not change the `x`-weighted sum of `f`: the deleted term is zero. -/
theorem sum_erase' {A : Finset ν} {l : ν} (hl : l ∈ A) {x : ν → ℤ} (hx : x l = 0) (f : ν → ℤ) :
    ∑ r ∈ A.erase l, x r * f r = ∑ r ∈ A, x r * f r := by
  rw [← Finset.add_sum_erase A _ hl, hx, zero_mul, zero_add]

/-- If `l ∈ A` and `x l = 0`, the potential `pot` is unchanged when `l` is erased from `A`, since `l` carries no robots. -/
theorem pot_erase (k : ℤ) {A : Finset ν} (w : ν → ν → ℤ) {l : ν} (hl : l ∈ A) {x : ν → ℤ}
    (hx : x l = 0) : pot k (A.erase l) w x = pot k A w x := by
  unfold pot
  rw [sum_erase' hl hx, sum_erase' hl hx]
  simp only [sum_erase' hl hx]

/-- If `l ∈ A` and `x l = 0`, the price at any `q` is unchanged when `l` is erased from `A`, since `l` carries no robots. -/
theorem price_erase (k : ℤ) {A : Finset ν} (w : ν → ν → ℤ) {l : ν} (hl : l ∈ A) {x : ν → ℤ}
    (hx : x l = 0) (q : ν) : price k (A.erase l) w x q = price k A w x q := by
  unfold price; rw [sum_erase' hl hx]

omit [DecidableEq ν] in
/-- The price at any `q` depends only on the values of the configuration on `A`: if `x` and `y` agree on every `r ∈ A`, then `price k A w x q = price k A w y q`. -/
theorem price_congr (k : ℤ) {A : Finset ν} (w : ν → ν → ℤ) {x y : ν → ℤ}
    (h : ∀ r ∈ A, x r = y r) (q : ν) : price k A w x q = price k A w y q := by
  unfold price; rw [Finset.sum_congr rfl fun r hr => by rw [h r hr]]

omit [DecidableEq ν] in
/-- The potential depends only on the values of the configuration on `A`: if `x` and `y` agree on every `r ∈ A`, then `pot k A w x = pot k A w y`. -/
theorem pot_congr (k : ℤ) {A : Finset ν} (w : ν → ν → ℤ) {x y : ν → ℤ}
    (h : ∀ r ∈ A, x r = y r) : pot k A w x = pot k A w y := by
  unfold pot
  have e : ∀ q, ∑ r ∈ A, x r * w q r = ∑ r ∈ A, y r * w q r := fun q =>
    Finset.sum_congr rfl fun r hr => by rw [h r hr]
  rw [Finset.sum_congr rfl fun r hr => by rw [h r hr]]
  congr 2
  exact Finset.sum_congr rfl fun r hr => by rw [h r hr, e]

omit [DecidableEq ν] in
/-- The `Geo` properties for `w` on `A` restrict to any subset `B ⊆ A`. -/
theorem Geo.mono {A B : Finset ν} {w : ν → ν → ℤ} (h : Geo A w) (hB : B ⊆ A) : Geo B w :=
  ⟨fun q hq r hr => h.symm q (hB hq) r (hB hr),
    fun q hq r hr t ht => h.ultra q (hB hq) r (hB hr) t (hB ht),
    fun q hq r hr => h.diag q (hB hq) r (hB hr)⟩

/-- **The deletion step**: the only robot of the leaf `l` moves to the best other leaf. -/
theorem kill_step {k : ℤ} (hk : 1 ≤ k) {A : Finset ν} {w : ν → ν → ℤ} (h : Geo A w)
    {x : ν → ℤ} (hx : Cfg k A x) (hx1 : ∀ r ∈ A, 1 ≤ x r) (hs : Stab k A w x)
    (hm : ∀ q ∈ A, Mg k A w q) {l : ν} (hl : l ∈ A) (hxl : x l = 1) (hne : (A.erase l).Nonempty) :
    ∃ p ∈ A.erase l, Stab k (A.erase l) w (mv x l p) ∧ (∀ q ∈ A.erase l, Mg k (A.erase l) w q) ∧
      Cfg k (A.erase l) (mv x l p) ∧ (∀ r ∈ A.erase l, 1 ≤ mv x l p r) ∧
      ∀ z, Cfg k (A.erase l) z → ∃ z', Cfg k A z' ∧ ∃ p0 ∈ A.erase l,
        pot k A w z' + (w l l - w l p0) ≤ pot k (A.erase l) w z ∧
        pot k (A.erase l) w (mv x l p) + gd w l p ≤ pot k A w x + 30 * (w l l - w l p0) := by
  obtain ⟨p, hp, hpmin⟩ := Finset.exists_min_image (A.erase l)
    (fun t => price k A w x t + 5 * gd w l t) hne
  have hpA := Finset.mem_of_mem_erase hp
  have hpl := Finset.ne_of_mem_erase hp
  have h0 : mv x l p l = 0 := by simp [mv, hxl, hpl.symm]
  have hcfg : Cfg k A (mv x l p) := cfg_mv hx hl hpA (by omega)
  have hE : ∀ z, Cfg k (A.erase l) z → Cfg k A (fun r => if r = l then 0 else z r) := by
    intro z hz
    refine ⟨fun r hr => ?_, ?_⟩
    · by_cases e : r = l
      · simp [e]
      · simp only [e, ite_false]; exact hz.1 r (Finset.mem_erase.2 ⟨e, hr⟩)
    · rw [← Finset.add_sum_erase A _ hl, ite_eq_left rfl, zero_add, ← hz.2]
      exact Finset.sum_congr rfl fun r hr => by rw [ite_eq_right (Finset.ne_of_mem_erase hr)]
  have hEc : ∀ z : ν → ℤ, ∀ r ∈ A.erase l, z r = (fun r => if r = l then 0 else z r) r :=
    fun z r hr => by simp [Finset.ne_of_mem_erase hr]
  refine ⟨p, hp, ?_, ?_, ⟨fun r hr => hcfg.1 r (Finset.mem_of_mem_erase hr), ?_⟩, ?_, ?_⟩
  · intro q hq r hr
    rw [price_erase k w hl h0, price_erase k w hl h0]
    have hqA := Finset.mem_of_mem_erase hq
    have hrA := Finset.mem_of_mem_erase hr
    exact stab_move h hl hpA hqA hrA (hpmin r hr) (fun _ => hs q hqA r hrA)
      (fun _ => hs q hqA p hpA)
  · intro q hq z hz hzq
    have hql := Finset.ne_of_mem_erase hq
    obtain ⟨p', hp', b1, b2⟩ := hm q (Finset.mem_of_mem_erase hq) _ (hE z hz)
      (by simp [hql, hzq])
    have hpl' : p' ≠ l := by rintro rfl; simp at b1
    refine ⟨p', Finset.mem_erase.2 ⟨hpl', hp'⟩, by simpa [hpl'] using b1, ?_⟩
    rw [price_congr k w (hEc z), price_congr k w (hEc z), price_erase k w hl (by simp),
      price_erase k w hl (by simp)]
    exact b2
  · have := hcfg.2
    rw [← Finset.add_sum_erase A _ hl, h0, zero_add] at this
    exact this
  · intro r hr
    have a1 := hx1 r (Finset.mem_of_mem_erase hr)
    unfold mv
    rw [ite_eq_right (Finset.ne_of_mem_erase hr)]
    split_ifs <;> omega
  · intro z hz
    obtain ⟨p0, hp0, b1, b2⟩ := hm l hl _ (hE z hz) (by simp)
    have hpl' : p0 ≠ l := by rintro rfl; simp at b1
    have hp0' : p0 ∈ A.erase l := Finset.mem_erase.2 ⟨hpl', hp0⟩
    refine ⟨_, cfg_mv (hE z hz) hp0 hl b1, p0, hp0', ?_, ?_⟩
    · rw [pot_mv h _ hp0 hl, pot_congr k w (hEc z), pot_erase k w hl (by simp)]
      have := h.symm l hl p0 hp0
      unfold gd at b2 ⊢
      omega
    · rw [pot_erase k w hl h0, pot_mv h x hl hpA]
      have a1 := hpmin p0 hp0'
      have a2 := hs p0 hp0 l hl
      have a3 := ratio hk h hx hs hl hp0
      have a4 := h.symm l hl p0 hp0
      unfold gd at *
      omega

/-- The sum over the clones. -/
theorem clone_sum {A C : Finset ν} {l : ν} (hl : l ∈ A) (hC : Disjoint A C) (z f f0 : ν → ℤ)
    (h1 : ∀ r ∈ A.erase l, f0 r = f r) (h2 : ∀ r ∈ C, f0 r = f l) :
    ∑ r ∈ A.erase l ∪ C, z r * f0 r
      = ∑ r ∈ A, (if r = l then ∑ c ∈ C, z c else z r) * f r := by
  rw [Finset.sum_union (hC.mono_left (Finset.erase_subset _ _)), ← Finset.add_sum_erase A _ hl,
    ite_eq_left rfl, add_comm, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun r hr => by rw [h2 r hr]
  · exact Finset.sum_congr rfl fun r hr => by
      rw [h1 r hr, ite_eq_right (Finset.ne_of_mem_erase hr)]

/-- **The free fork**: the leaf `l` is replaced by clones `C` at the same point. -/
theorem clone_step {k : ℤ} {A C : Finset ν} {w w0 : ν → ν → ℤ} (h : Geo A w) {l : ν} (hl : l ∈ A)
    (hC : Disjoint A C) (_hCn : C.Nonempty)
    (e1 : ∀ q ∈ A.erase l, ∀ r ∈ A.erase l, w0 q r = w q r)
    (e2 : ∀ q ∈ A.erase l, ∀ r ∈ C, w0 q r = w q l)
    (e3 : ∀ q ∈ C, ∀ r ∈ A.erase l, w0 q r = w l r)
    (e4 : ∀ q ∈ C, ∀ r ∈ C, w0 q r = w l l)
    {x x0 : ν → ℤ} (hx : Cfg k A x) (hx0 : ∀ r ∈ C, 0 ≤ x0 r) (hx1 : ∀ r ∈ A.erase l, x0 r = x r)
    (hx2 : ∑ r ∈ C, x0 r = x l) (hs : Stab k A w x) (hm : ∀ q ∈ A, Mg k A w q) :
    Geo (A.erase l ∪ C) w0 ∧ Cfg k (A.erase l ∪ C) x0 ∧ Stab k (A.erase l ∪ C) w0 x0 ∧
      (∀ q ∈ A.erase l ∪ C, Mg k (A.erase l ∪ C) w0 q) ∧
      pot k (A.erase l ∪ C) w0 x0 = pot k A w x ∧
      ∀ z, Cfg k (A.erase l ∪ C) z → ∃ z', Cfg k A z' ∧
        pot k A w z' = pot k (A.erase l ∪ C) w0 z := by
  classical
  set A0 := A.erase l ∪ C
  let π : ν → ν := fun q => if q ∈ C then l else q
  have hπC : ∀ q ∈ C, π q = l := fun q hq => ite_eq_left hq
  have hπA : ∀ q ∈ A.erase l, π q = q := fun q hq =>
    ite_eq_right (fun hc => Finset.disjoint_left.1 hC (Finset.mem_of_mem_erase hq) hc)
  have hπm : ∀ q ∈ A0, π q ∈ A := by
    intro q hq
    rcases Finset.mem_union.1 hq with h1 | h1
    · rw [hπA q h1]; exact Finset.mem_of_mem_erase h1
    · rw [hπC q h1]; exact hl
  have hw : ∀ q ∈ A0, ∀ r ∈ A0, w0 q r = w (π q) (π r) := by
    intro q hq r hr
    rcases Finset.mem_union.1 hq with h1 | h1 <;> rcases Finset.mem_union.1 hr with h2 | h2
    · rw [hπA q h1, hπA r h2]; exact e1 q h1 r h2
    · rw [hπA q h1, hπC r h2]; exact e2 q h1 r h2
    · rw [hπC q h1, hπA r h2]; exact e3 q h1 r h2
    · rw [hπC q h1, hπC r h2]; exact e4 q h1 r h2
  let push : (ν → ℤ) → ν → ℤ := fun z r => if r = l then ∑ c ∈ C, z c else z r
  have hsum : ∀ z f f0 : ν → ℤ, (∀ r ∈ A0, f0 r = f (π r)) →
      ∑ r ∈ A0, z r * f0 r = ∑ r ∈ A, push z r * f r := by
    intro z f f0 hf
    refine clone_sum hl hC z f f0 (fun r hr => ?_) (fun r hr => ?_)
    · rw [hf r (Finset.mem_union_left _ hr), hπA r hr]
    · rw [hf r (Finset.mem_union_right _ hr), hπC r hr]
  have hprice : ∀ z : ν → ℤ, ∀ q ∈ A0, price k A0 w0 z q = price k A w (push z) (π q) := by
    intro z q hq
    unfold price
    rw [hsum z (w (π q)) (w0 q) (fun r hr => hw q hq r hr), hw q hq q hq]
  have hpot : ∀ z : ν → ℤ, pot k A0 w0 z = pot k A w (push z) := by
    intro z
    unfold pot
    rw [hsum z (fun r => w r r) (fun r => w0 r r) (fun r hr => hw r hr r hr)]
    rw [hsum z (fun q => ∑ r ∈ A, push z r * w q r) (fun q => ∑ r ∈ A0, z r * w0 q r)
      (fun q hq => hsum z (w (π q)) (w0 q) (fun r hr => hw q hq r hr))]
  have hgd : ∀ q ∈ A0, ∀ r ∈ A0, gd w0 q r = gd w (π q) (π r) := by
    intro q hq r hr
    unfold gd
    rw [hw q hq q hq, hw r hr r hr, hw q hq r hr]
  have hcfg : ∀ z, Cfg k A0 z → Cfg k A (push z) := by
    intro z hz
    refine ⟨fun r hr => ?_, ?_⟩
    · show 0 ≤ if r = l then _ else _
      split_ifs with e
      · exact Finset.sum_nonneg fun c hc => hz.1 c (Finset.mem_union_right _ hc)
      · exact hz.1 r (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨e, hr⟩))
    · have := hsum z (fun _ => 1) (fun _ => 1) (fun _ _ => rfl)
      simp only [mul_one] at this
      rw [← this]; exact hz.2
  have hpx : ∀ r ∈ A, push x0 r = x r := by
    intro r hr
    show (if r = l then _ else _) = _
    split_ifs with e
    · rw [hx2, e]
    · exact hx1 r (Finset.mem_erase.2 ⟨e, hr⟩)
  refine ⟨⟨fun q hq r hr => ?_, fun q hq r hr t ht => ?_, fun q hq r hr => ?_⟩, ⟨?_, ?_⟩, ?_, ?_,
    ?_, fun z hz => ⟨push z, hcfg z hz, (hpot z).symm⟩⟩
  · rw [hw q hq r hr, hw r hr q hq]; exact h.symm _ (hπm q hq) _ (hπm r hr)
  · rw [hw q hq r hr, hw r hr t ht, hw q hq t ht]
    exact h.ultra _ (hπm q hq) _ (hπm r hr) _ (hπm t ht)
  · rw [hw q hq r hr, hw q hq q hq]; exact h.diag _ (hπm q hq) _ (hπm r hr)
  · intro r hr
    rcases Finset.mem_union.1 hr with h1 | h1
    · rw [hx1 r h1]; exact hx.1 r (Finset.mem_of_mem_erase h1)
    · exact hx0 r h1
  · have := hsum x0 (fun _ => 1) (fun _ => 1) (fun _ _ => rfl)
    simp only [mul_one] at this
    rw [this, Finset.sum_congr rfl hpx]; exact hx.2
  · intro q hq r hr
    rw [hprice x0 q hq, hprice x0 r hr, hgd q hq r hr, price_congr k w hpx, price_congr k w hpx]
    exact hs _ (hπm q hq) _ (hπm r hr)
  · intro q hq z hz hzq
    -- a clone that `z` fills
    have hfill : 1 ≤ push z l → ∃ c ∈ C, 1 ≤ z c := by
      intro h1
      by_contra hcon
      push Not at hcon
      have : push z l ≤ 0 := by
        show (if l = l then _ else _) ≤ _
        rw [ite_eq_left rfl]
        exact Finset.sum_nonpos fun c hc => by have := hcon c hc; omega
      omega
    by_cases hz' : push z (π q) = 0
    · obtain ⟨p, hp, b1, b2⟩ := hm _ (hπm q hq) (push z) (hcfg z hz) hz'
      obtain ⟨p0, hp0, hpp, hzp⟩ : ∃ p0 ∈ A0, π p0 = p ∧ 1 ≤ z p0 := by
        by_cases e : p = l
        · subst e
          obtain ⟨c, hc, h1⟩ := hfill b1
          exact ⟨c, Finset.mem_union_right _ hc, hπC c hc, h1⟩
        · have hpe := Finset.mem_erase.2 ⟨e, hp⟩
          refine ⟨p, Finset.mem_union_left _ hpe, hπA p hpe, ?_⟩
          have : push z p = z p := ite_eq_right e
          omega
      refine ⟨p0, hp0, hzp, ?_⟩
      rw [hw q hq q hq, hw q hq p0 hp0, hprice z p0 hp0, hprice z q hq, hgd q hq p0 hp0, hpp]
      exact b2
    · have hqC : q ∈ C := by
        rcases Finset.mem_union.1 hq with h1 | h1
        · exfalso; apply hz'
          rw [hπA q h1]
          show (if q = l then _ else _) = _
          rw [ite_eq_right (Finset.ne_of_mem_erase h1)]; exact hzq
        · exact h1
      rw [hπC q hqC] at hz'
      obtain ⟨c, hc, h1⟩ := hfill (by have := (hcfg z hz).1 l hl; omega)
      have hcA := Finset.mem_union_right (A.erase l) hc
      refine ⟨c, hcA, h1, ?_⟩
      rw [hw q hq q hq, hw q hq c hcA, hprice z c hcA, hprice z q hq, hgd q hq c hcA, hπC q hqC,
        hπC c hc]
      unfold gd; omega
  · rw [hpot x0]; exact pot_congr k w hpx

end Game

/-! ## Part II.a: addresses in a rooted ordered tree -/

/-- The length of the longest common suffix: the depth of the lowest common ancestor. -/
def cs : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | x :: a, b => if (x :: a) <:+ b then a.length + 1 else cs a b

/-- There is a common suffix `c` of `a` and `b` whose length is `cs a b`, so `cs a b` is realized by an actual common suffix. -/
theorem cs_spec : ∀ a b : List ℕ, ∃ c, c <:+ a ∧ c <:+ b ∧ c.length = cs a b
  | [], b => ⟨[], List.suffix_rfl, List.nil_suffix, rfl⟩
  | x :: a, b => by
    unfold cs
    split_ifs with h
    · exact ⟨x :: a, List.suffix_rfl, h, by simp⟩
    · obtain ⟨c, h1, h2, h3⟩ := cs_spec a b
      exact ⟨c, h1.trans (List.suffix_cons x a), h2, h3⟩

/-- Every common suffix `c` of `a` and `b` has length at most `cs a b`; thus `cs a b` bounds the lengths of all common suffixes. -/
theorem le_cs : ∀ {a b c : List ℕ}, c <:+ a → c <:+ b → c.length ≤ cs a b
  | [], b, c, h1, _ => by rw [List.suffix_nil.1 h1]; simp
  | x :: a, b, c, h1, h2 => by
    unfold cs
    split_ifs with h
    · simpa using h1.length_le
    · rcases List.suffix_cons_iff.1 h1 with e | e
      · exact absurd (e ▸ h2) h
      · exact le_cs e h2

/-- The longest common suffix length is symmetric in `a` and `b`. -/
theorem cs_comm (a b : List ℕ) : cs a b = cs b a := by
  obtain ⟨c, h1, h2, h3⟩ := cs_spec a b
  obtain ⟨d, g1, g2, g3⟩ := cs_spec b a
  have := le_cs h2 h1
  have := le_cs g2 g1
  omega

/-- A common suffix of `a` and `b` cannot be longer than `a` itself, so `cs a b ≤ a.length`. -/
theorem cs_le_left (a b : List ℕ) : cs a b ≤ a.length := by
  obtain ⟨c, h1, _, h3⟩ := cs_spec a b
  rw [← h3]; exact h1.length_le

/-- A common suffix of `a` and `b` cannot be longer than `b` itself, so `cs a b ≤ b.length`. -/
theorem cs_le_right (a b : List ℕ) : cs a b ≤ b.length := by rw [cs_comm]; exact cs_le_left b a

/-- Two suffixes `a` and `b` of a common list `c`, given by `h1` and `h2`, are comparable: the shorter one is a suffix of the longer one. -/
theorem suffix_total {a b c : List ℕ} (h1 : a <:+ c) (h2 : b <:+ c) : a <:+ b ∨ b <:+ a := by
  rcases le_total a.length b.length with h | h
  · exact Or.inl (List.suffix_of_suffix_length_le h1 h2 h)
  · exact Or.inr (List.suffix_of_suffix_length_le h2 h1 h)

/-- The ultrametric inequality for `cs`: the common suffix of `a` and `b` is no longer than that of `a` and `c`, or the common suffix of `b` and `c` is no longer than that of `a` and `c`. -/
theorem cs_ultra (a b c : List ℕ) : cs a b ≤ cs a c ∨ cs b c ≤ cs a c := by
  obtain ⟨d, h1, h2, h3⟩ := cs_spec a b
  obtain ⟨e, g1, g2, g3⟩ := cs_spec b c
  rcases suffix_total h2 g1 with h | h
  · left; rw [← h3]; exact le_cs h1 (h.trans g2)
  · right; rw [← g3]; exact le_cs (h.trans h1) g2

/-- If `h` says `a` is a suffix of `b`, then the longest common suffix of `a` and `b` is `a` itself, so `cs a b = a.length`. -/
theorem cs_of_suffix {a b : List ℕ} (h : a <:+ b) : cs a b = a.length :=
  le_antisymm (cs_le_left a b) (le_cs List.suffix_rfl h)

/-- If `h` says `a` is not a suffix of `b`, then the longest common suffix of `a` and `b` is strictly shorter than `a`, so `cs a b < a.length`. -/
theorem cs_lt {a b : List ℕ} (h : ¬ a <:+ b) : cs a b < a.length := by
  obtain ⟨c, h1, h2, h3⟩ := cs_spec a b
  refine lt_of_le_of_ne (cs_le_left a b) fun e => h ?_
  rw [← h1.eq_of_length (h3.trans e)]; exact h2

/-- If `h` says `x :: a` is not a suffix of `b`, then prepending `x` to `a` does not change the longest common suffix with `b`: `cs (x :: a) b = cs a b`. -/
theorem cs_cons {a b : List ℕ} {x : ℕ} (h : ¬ (x :: a) <:+ b) : cs (x :: a) b = cs a b := by
  rw [cs, ite_eq_right h]

/-- A strict descendant of `l` is below a child of `l`. -/
theorem child_of_suffix : ∀ {a l : List ℕ}, l <:+ a → a ≠ l → ∃ j, (j :: l) <:+ a
  | [], l, h, hne => absurd (List.suffix_nil.1 h).symm hne
  | x :: a, l, h, hne => by
    rcases List.suffix_cons_iff.1 h with e | e
    · exact absurd e.symm hne
    · by_cases h' : a = l
      · subst h'; exact ⟨x, List.suffix_rfl⟩
      · obtain ⟨j, hj⟩ := child_of_suffix e h'
        exact ⟨j, hj.trans (List.suffix_cons x a)⟩

/-- A child `j :: l` of `l` is strictly longer than `l`, so it cannot be a suffix of `l`. -/
theorem not_child_suffix (j : ℕ) (l : List ℕ) : ¬ (j :: l) <:+ l := fun h => by
  have := h.length_le; simp at this

/-- If both children `j :: l` and `j' :: l` of the same parent `l` are suffixes of `a`, given by `h` and `h'`, then they have the same length and are comparable, hence equal, so `j = j'`. -/
theorem child_inj {j j' : ℕ} {l a : List ℕ} (h : (j :: l) <:+ a) (h' : (j' :: l) <:+ a) :
    j = j' := by
  have : (j :: l) = (j' :: l) := by
    rcases suffix_total h h' with e | e
    · exact e.eq_of_length (by simp)
    · exact (e.eq_of_length (by simp)).symm
  exact (List.cons.inj this).1

/-! ## Part II.b: targets, virtual depths and the ledger -/

/-- The virtual length unit of an edge, for `k` robots. -/
def NN (k : ℤ) : ℤ := 576 * k * k

/-- Common depths of the leaves: `N` per edge, and `W a` for a leaf itself. -/
def dw (k : ℤ) (W : List ℕ → ℤ) (a b : List ℕ) : ℤ := if a = b then W a else NN k * cs a b

/-- The virtual distance from the node `p` to the leaf `l`. -/
def vd (k : ℤ) (W : List ℕ → ℤ) (p l : List ℕ) : ℤ :=
  NN k * p.length + W l - 2 * min (W l) (NN k * cs p l)

section Targets

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The number of robots with target `a`. -/
def cnt (tgt : R → List ℕ) (a : List ℕ) : ℤ := ∑ i, if tgt i = a then (1 : ℤ) else 0

/-- The total virtual distance to the targets. -/
def QQ (k : ℤ) (W : List ℕ → ℤ) (pos tgt : R → List ℕ) : ℤ := ∑ i, vd k W (pos i) (tgt i)

omit [DecidableEq R] in
/-- The count `cnt tgt a` of robots with target `a` is a sum of `0`/`1` indicators, hence nonnegative. -/
theorem cnt_nonneg (tgt : R → List ℕ) (a : List ℕ) : 0 ≤ cnt tgt a :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> omega

omit [DecidableEq R] in
/-- The count `cnt tgt a` of robots with target `a` equals, as an integer, the cardinality of the finset of robots `i` with `tgt i = a`. -/
theorem cnt_eq_card (tgt : R → List ℕ) (a : List ℕ) :
    cnt tgt a = ((Finset.univ.filter fun i => tgt i = a).card : ℤ) := by
  unfold cnt; rw [Finset.sum_boole]

omit [DecidableEq R] in
/-- If `h` says some robot `i` has target `a`, then at least one robot has target `a`, so `1 ≤ cnt tgt a`. -/
theorem cnt_pos {tgt : R → List ℕ} {i : R} {a : List ℕ} (h : tgt i = a) : 1 ≤ cnt tgt a := by
  rw [cnt_eq_card]
  have : 0 < (Finset.univ.filter fun i => tgt i = a).card :=
    Finset.card_pos.2 ⟨i, by simp [h]⟩
  omega

omit [DecidableEq R] in
/-- If `h` says `1 ≤ cnt tgt a`, then some robot `i` has target `a`. -/
theorem cnt_exists {tgt : R → List ℕ} {a : List ℕ} (h : 1 ≤ cnt tgt a) : ∃ i, tgt i = a := by
  rw [cnt_eq_card] at h
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < (Finset.univ.filter fun i => tgt i = a).card)
  exact ⟨i, (Finset.mem_filter.1 hi).2⟩

omit [DecidableEq R] in
/-- Two robots at a target of count `≥ 2`: one of them is not `i`-like. -/
theorem cnt_two {tgt : R → List ℕ} {a : List ℕ} (h : 2 ≤ cnt tgt a) (P : R → Prop)
    (hP : ∀ i i', P i → P i' → i = i') : ∃ i, tgt i = a ∧ ¬ P i := by
  rw [cnt_eq_card] at h
  obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.1
    (by omega : 1 < (Finset.univ.filter fun i => tgt i = a).card)
  by_cases hpi : P i
  · exact ⟨j, (Finset.mem_filter.1 hj).2, fun hpj => hne (hP i j hpi hpj)⟩
  · exact ⟨i, (Finset.mem_filter.1 hi).2, hpi⟩

omit [DecidableEq R] in
/-- Summing `cnt tgt a` over `a ∈ G` counts each robot once exactly when its target lies in `G`: the left side is the number of robots whose target is in `G`. -/
theorem sum_cnt (tgt : R → List ℕ) (G : Finset (List ℕ)) :
    ∑ a ∈ G, cnt tgt a = ∑ i, if tgt i ∈ G then (1 : ℤ) else 0 := by
  unfold cnt
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq]

omit [DecidableEq R] in
theorem cfg_cnt {tgt : R → List ℕ} {A : Finset (List ℕ)} (h : ∀ i, tgt i ∈ A) {k : ℤ}
    (hk : (Fintype.card R : ℤ) = k) : Cfg k A (cnt tgt) := by
  refine ⟨fun a _ => cnt_nonneg tgt a, ?_⟩
  rw [sum_cnt, Finset.sum_congr rfl fun i _ => ite_eq_left (h i)]
  simp [hk]

theorem cnt_update (tgt : R → List ℕ) (i : R) (p : List ℕ) :
    cnt (Function.update tgt i p) = mv (cnt tgt) (tgt i) p := by
  funext a
  unfold cnt mv
  beta_reduce
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ : Finset R) (fun i => if tgt i = a then (1 : ℤ) else 0)
      (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  rw [Function.update_self]
  simp only [eq_comm (a := a)]
  ring

theorem vd_retarget {k : ℤ} (hk : 1 ≤ k) {W : List ℕ → ℤ} (p : List ℕ) {c q : List ℕ}
    (h1 : c ≠ q → NN k * cs c q ≤ W c) (h2 : c ≠ q → NN k * cs c q ≤ W q) :
    vd k W p q ≤ vd k W p c + gd (dw k W) c q := by
  by_cases e : c = q
  · subst e; unfold gd; omega
  · have h1 := h1 e
    have h2 := h2 e
    unfold vd gd dw
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right e]
    have hN : 0 ≤ NN k := by unfold NN; positivity
    have u : min (NN k * (cs c q : ℤ)) (NN k * (cs p c : ℤ)) ≤ NN k * (cs p q : ℤ) := by
      rcases cs_ultra p c q with h | h
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hN)
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hN)
    omega

theorem QQ_update {k : ℤ} (hk : 1 ≤ k) {W : List ℕ → ℤ} (pos tgt : R → List ℕ) (i : R)
    {q : List ℕ} (h1 : tgt i ≠ q → NN k * cs (tgt i) q ≤ W (tgt i))
    (h2 : tgt i ≠ q → NN k * cs (tgt i) q ≤ W q) :
    QQ k W pos (Function.update tgt i q) ≤ QQ k W pos tgt + gd (dw k W) (tgt i) q := by
  unfold QQ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ : Finset R) (fun i => vd k W (pos i) (tgt i))
      (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  rw [Function.update_self]
  have := vd_retarget hk (pos i) h1 h2
  omega

/-- The depths after an elongation of `G` by `δ`. -/
def upW (W : List ℕ → ℤ) (G : Finset (List ℕ)) (δ : ℤ) (a : List ℕ) : ℤ :=
  if a ∈ G then W a + δ else W a

theorem dw_upW (k : ℤ) (W : List ℕ → ℤ) (G : Finset (List ℕ)) (δ : ℤ) :
    dw k (upW W G δ) = elong (dw k W) G δ := by
  funext a b
  unfold dw elong upW
  by_cases e : a = b
  · subst e; by_cases h : a ∈ G <;> simp [h]
  · simp [e]

omit [DecidableEq R] in
theorem QQ_upW {k : ℤ} {W : List ℕ → ℤ} (pos tgt : R → List ℕ) (G : Finset (List ℕ)) {δ : ℤ}
    (hδ : 0 ≤ δ) : QQ k (upW W G δ) pos tgt ≤ QQ k W pos tgt + δ * ∑ a ∈ G, cnt tgt a := by
  rw [sum_cnt, Finset.mul_sum]
  unfold QQ
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold vd upW
  split_ifs <;> omega

/-- **The elongation step on targets**: the numeric effect of elongating `G` and moving the target
of the robot `i`, a robot of a fullest leaf of `G`. -/
theorem elong_state {k : ℤ} (hk1 : 1 ≤ k) (hk : (Fintype.card R : ℤ) = k) {A G : Finset (List ℕ)}
    {W : List ℕ → ℤ} {pos tgt : R → List ℕ} (h : Geo A (dw k W)) (ht : ∀ i, tgt i ∈ A)
    (hx1 : ∀ r ∈ A, 1 ≤ cnt tgt r) (hs : Stab k A (dw k W) (cnt tgt))
    (hm : ∀ l ∈ A, Mg k A (dw k W) l) (hGA : G ⊆ A) {δ : ℤ} (hδ : 1 ≤ δ)
    (hpt : ∀ c ∈ G, ∀ c' ∈ G, dw k W c c' = dw k W c c)
    (hout : ∀ c ∈ G, ∀ q ∈ A, q ∉ G → 24 * k * δ ≤ 2 * (dw k W c c - dw k W c q))
    (hbal : ∀ c ∈ G, ∀ c' ∈ G, cnt tgt c ≤ cnt tgt c' + 1)
    (hX : (G.card : ℤ) + 1 ≤ ∑ r ∈ G, cnt tgt r)
    {i : R} (hc : tgt i ∈ G) (hcmax : ∀ c' ∈ G, cnt tgt c' ≤ cnt tgt (tgt i)) :
    ∃ p ∈ A, Stab k A (dw k (upW W G δ)) (cnt (Function.update tgt i p)) ∧
      (∀ l ∈ A, Mg k A (dw k (upW W G δ)) l) ∧
      (∀ r ∈ A, 1 ≤ cnt (Function.update tgt i p) r) ∧
      ∀ B D D' : ℤ, D - D' ≤ 48 * k * δ * ∑ r ∈ G, cnt tgt r →
        (∀ z, Cfg k A z → B + QQ k W pos tgt + pot k A (dw k W) (cnt tgt)
          ≤ 32 * pot k A (dw k W) z + D) →
        ∀ z, Cfg k A z → B + QQ k (upW W G δ) pos (Function.update tgt i p)
          + pot k A (dw k (upW W G δ)) (cnt (Function.update tgt i p))
          ≤ 32 * pot k A (dw k (upW W G δ)) z + D' := by
  obtain ⟨_, p, hp, s1, s2, _, s4, s5, s6⟩ := elong_step hk1 h (cfg_cnt ht hk) hx1 hs hm hGA hδ
    hpt hout hbal hX hc hcmax
  have h' : Geo A (elong (dw k W) G δ) := geo_elong h (by omega)
  refine ⟨p, hp, ?_, ?_, ?_, ?_⟩
  · rw [dw_upW, cnt_update]; exact s1
  · rw [dw_upW]; exact s2
  · rw [cnt_update]; exact s4
  · intro B D D' hD hB z hz
    obtain ⟨z', hz', e1⟩ := s6 z hz
    have e2 := hB z' hz'
    have d1 := h'.diag (tgt i) (hGA hc) p hp
    have d2 := h'.diag p hp (tgt i) (hGA hc)
    have d3 := h'.symm p hp (tgt i) (hGA hc)
    rw [← dw_upW] at d1 d2 d3
    have e3 := QQ_update hk1 (W := upW W G δ) pos tgt i (q := p)
      (fun e => by simpa [dw, e] using d1)
      (fun e => by rw [d3] at d2; simpa [dw, e] using d2)
    have e4 := QQ_upW (k := k) (W := W) pos tgt G (by omega : 0 ≤ δ)
    rw [dw_upW] at e3 ⊢
    rw [cnt_update]
    set X := ∑ r ∈ G, cnt tgt r
    have hG1 : 1 ≤ (G.card : ℤ) := by
      have := Finset.card_pos.2 ⟨_, hc⟩; omega
    have hX2 : 2 ≤ X := by omega
    have hkδ : 1 ≤ k * δ := by nlinarith
    have f1 : δ * X ≤ k * δ * X := by nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ δ) (by omega : (0:ℤ) ≤ X)]
    have f2 : k * δ * X ≤ 2 * (k * δ * (X - 1)) := by nlinarith
    nlinarith

end Targets

/-! ## Part II.c: the public state and the settling of the targets -/

/-- The public state: positions, targets, live leaves with their virtual depths, the discovered
and the reported nodes, and the reported numbers of children. -/
structure St (R : Type) where
  pos : R → List ℕ
  tgt : R → List ℕ
  act : Finset (List ℕ)
  W : List ℕ → ℤ
  disc : Finset (List ℕ)
  rep : Finset (List ℕ)
  kc : List ℕ → ℕ

section Settle

variable {R : Type}

/-- A discovered node that is not reported or has an undiscovered child. -/
def Opn (S : St R) (a : List ℕ) : Prop :=
  a ∈ S.disc ∧ (a ∉ S.rep ∨ ∃ j < S.kc a, (j :: a) ∉ S.disc)

/-- An unfinished subtree. -/
def Unf (S : St R) (c : List ℕ) : Prop := c ∉ S.disc ∨ ∃ a, c <:+ a ∧ Opn S a

open Classical in
/-- The unfinished children of a node. -/
noncomputable def chl (S : St R) (l : List ℕ) : Finset ℕ :=
  (Finset.range (S.kc l)).filter fun j => Unf S (j :: l)

theorem mem_chl {S : St R} {l : List ℕ} {j : ℕ} : j ∈ chl S l ↔ j < S.kc l ∧ Unf S (j :: l) := by
  classical
  unfold chl; rw [Finset.mem_filter, Finset.mem_range]

variable [Fintype R] [DecidableEq R]

/-- The invariants of a public state; the leaf `e` (if any) is being emptied. -/
structure PI (k : ℤ) (e : Option (List ℕ)) (S : St R) : Prop where
  dt : ∀ j a, (j :: a) ∈ S.disc → a ∈ S.rep ∧ j < S.kc a
  rd : S.rep ⊆ S.disc
  rt : [] ∈ S.rep
  pd : ∀ i, S.pos i ∈ S.disc
  an : ∀ a ∈ S.act, ∀ b ∈ S.act, a <:+ b → a = b
  ta : ∀ i, S.tgt i ∈ S.act
  ac : ∀ a ∈ S.act, 1 ≤ cnt S.tgt a
  ok : ∀ a ∈ S.act, a ∈ S.disc ∨ ∃ j b, a = j :: b ∧ b ∈ S.rep ∧ j < S.kc b
  j1 : ∀ i, ∀ l ∈ S.act, e ≠ some l → l <:+ S.pos i → S.tgt i = l
  j2 : ∀ l ∈ S.act, ∀ j i i', (j :: l) <:+ S.pos i → (j :: l) <:+ S.pos i' → i = i'
  j3 : ∀ l ∈ S.act, ∀ a, l <:+ a → a ≠ l → Opn S a → ∃ i, a <:+ S.pos i
  j5a : ∀ a ∈ S.disc, a ∉ S.rep → ∃ l ∈ S.act, l <:+ a
  j5b : ∀ a ∈ S.rep, ∀ j < S.kc a, (j :: a) ∉ S.disc → ∃ l ∈ S.act, l <:+ (j :: a)
  low : ∀ l ∈ S.act, l ≠ [] → NN k * (l.length - 1) + 24 * k ≤ S.W l
  root : [] ∈ S.act → S.W [] = 0
  up : ∀ l ∈ S.act, e ≠ some l → S.W l ≤ NN k * l.length
  j4 : ∀ l ∈ S.act, e ≠ some l → S.W l < NN k * l.length →
    ∀ i i', l <:+ S.pos i → l <:+ S.pos i' → i = i'
  j6 : ∀ l ∈ S.act, e ≠ some l → l ∈ S.disc → S.W l < NN k * l.length →
    (∃ i, l <:+ S.pos i) ∨ (l ∈ S.rep ∧ chl S l = ∅)

/-- The stability and the margins of a public state. -/
structure Num (k : ℤ) (S : St R) : Prop where
  st : Stab k S.act (dw k S.W) (cnt S.tgt)
  mg : ∀ l ∈ S.act, Mg k S.act (dw k S.W) l

/-- The ledger inequality with slack `D`. -/
def Led (k : ℤ) (S : St R) (B D : ℤ) : Prop :=
  ∀ z, Cfg k S.act z → B + QQ k S.W S.pos S.tgt + pot k S.act (dw k S.W) (cnt S.tgt)
    ≤ 32 * pot k S.act (dw k S.W) z + D

omit [DecidableEq R] in
theorem Led.mono {k : ℤ} {S : St R} {B D D' : ℤ} (h : Led k S B D) (hD : D ≤ D') :
    Led k S B D' := fun z hz => (h z hz).trans (by omega)

/-- The same physical data. -/
def Same (S S' : St R) : Prop :=
  S'.pos = S.pos ∧ S'.disc = S.disc ∧ S'.rep = S.rep ∧ S'.kc = S.kc

theorem NN_pos {k : ℤ} (hk : 1 ≤ k) : 576 * k ≤ NN k := by unfold NN; nlinarith

omit [DecidableEq R] in
/-- A leaf is virtually deeper than its branching to another leaf. -/
theorem PI.low' {k : ℤ} (hk : 1 ≤ k) {e : Option (List ℕ)} {S : St R} (h : PI k e S)
    {a b : List ℕ} (ha : a ∈ S.act) (hb : b ∈ S.act) (hne : a ≠ b) :
    a ≠ [] ∧ NN k * cs a b ≤ NN k * (a.length - 1) ∧ NN k * cs a b + 24 * k ≤ S.W a := by
  have h1 : ¬ a <:+ b := fun hs => hne (h.an a ha b hb hs)
  have h2 : a ≠ [] := by rintro rfl; exact h1 List.nil_suffix
  have h3 := cs_lt h1
  have h4 := h.low a ha h2
  have h5 : NN k * cs a b ≤ NN k * (a.length - 1) :=
    mul_le_mul_of_nonneg_left (by omega) (by have := NN_pos hk; omega)
  exact ⟨h2, h5, by omega⟩

omit [DecidableEq R] in
theorem PI.geo {k : ℤ} (hk : 1 ≤ k) {e : Option (List ℕ)} {S : St R} (h : PI k e S) :
    Geo S.act (dw k S.W) := by
  have hN : 0 ≤ NN k := by have := NN_pos hk; omega
  have hlow : ∀ a ∈ S.act, ∀ b ∈ S.act, a ≠ b → NN k * cs a b ≤ S.W a := fun a ha b hb hne => by
    have := (h.low' hk ha hb hne).2.2; omega
  refine ⟨fun a _ b _ => ?_, fun a ha b hb c _ => ?_, fun a ha b hb => ?_⟩
  · unfold dw
    by_cases e : a = b
    · subst e; rfl
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e), cs_comm]
  · by_cases e1 : a = b
    · subst e1; right; exact le_rfl
    · by_cases e2 : b = c
      · subst e2; left; exact le_rfl
      · unfold dw
        rw [ite_eq_right e1, ite_eq_right e2]
        by_cases e3 : a = c
        · rw [ite_eq_left e3]; left; exact hlow a ha b hb e1
        · rw [ite_eq_right e3]
          rcases cs_ultra a b c with g | g
          · left; exact mul_le_mul_of_nonneg_left (by exact_mod_cast g) hN
          · right; exact mul_le_mul_of_nonneg_left (by exact_mod_cast g) hN
  · unfold dw
    by_cases e : a = b
    · subst e; exact le_rfl
    · rw [ite_eq_right e, ite_eq_left rfl]; exact hlow a ha b hb e

theorem dw_self (k : ℤ) (W : List ℕ → ℤ) (a : List ℕ) : dw k W a a = W a := by simp [dw]

theorem dw_ne (k : ℤ) (W : List ℕ → ℤ) {a b : List ℕ} (h : a ≠ b) :
    dw k W a b = NN k * cs a b := by simp [dw, h]

/-- **One leaf is elongated** by `δ`, and one of its robots gets a new target. -/
theorem elong_one {k : ℤ} (hk1 : 1 ≤ k) (hk : (Fintype.card R : ℤ) = k) {e : Option (List ℕ)}
    {S : St R} (h : PI k e S) (hn : Num k S) {l : List ℕ} (hl : l ∈ S.act)
    (hc : 2 ≤ cnt S.tgt l) (hl0 : l ≠ []) {δ : ℤ} (hδ : 1 ≤ δ)
    (hout : ∀ q ∈ S.act, l ≠ q → 24 * k * δ ≤ 2 * (S.W l - NN k * cs l q))
    (hcap : e = some l ∨ S.W l + δ ≤ NN k * l.length) :
    ∃ S' : St R, Same S S' ∧ S'.act = S.act ∧ S'.W = upW S.W {l} δ ∧ PI k e S' ∧ Num k S' ∧
      (∀ q, q ≠ l → cnt S.tgt q ≤ cnt S'.tgt q) ∧ cnt S.tgt l - 1 ≤ cnt S'.tgt l ∧
      ∀ B D D' : ℤ, D - D' ≤ 48 * k * δ * cnt S.tgt l → Led k S B D → Led k S' B D' := by
  obtain ⟨i, hi, hin⟩ : ∃ i, S.tgt i = l ∧ (e ≠ some l → ¬ l <:+ S.pos i) := by
    by_cases he : e = some l
    · obtain ⟨i, hi⟩ := cnt_exists (by omega : 1 ≤ cnt S.tgt l)
      exact ⟨i, hi, fun h => absurd he h⟩
    · have hcap := hcap.resolve_left he
      obtain ⟨i, hi, hp⟩ := cnt_two hc (fun i => l <:+ S.pos i)
        (h.j4 l hl he (by omega))
      exact ⟨i, hi, fun _ => hp⟩
  obtain ⟨p, hp, s1, s2, s3, s4⟩ := elong_state (pos := S.pos) hk1 hk (h.geo hk1) h.ta h.ac hn.st
    hn.mg (Finset.singleton_subset_iff.2 hl) hδ
    (by intro c hc c' hc'; rw [Finset.mem_singleton] at hc hc'; rw [hc, hc'])
    (by
      intro c hc q hq hqG
      rw [Finset.mem_singleton] at hc hqG; subst hc
      rw [dw_self, dw_ne k _ (Ne.symm hqG)]; exact hout q hq (Ne.symm hqG))
    (by intro c hc c' hc'; rw [Finset.mem_singleton] at hc hc'; rw [hc, hc']; omega)
    (by simpa using hc) (i := i) (by simp [hi])
    (by intro c hc; rw [Finset.mem_singleton] at hc; rw [hc, hi])
  have hcu := cnt_update S.tgt i p
  rw [hi] at hcu
  have hWle : ∀ a, S.W a ≤ upW S.W {l} δ a := fun a => by unfold upW; split_ifs <;> omega
  refine ⟨{ S with W := upW S.W {l} δ, tgt := Function.update S.tgt i p }, ⟨rfl, rfl, rfl, rfl⟩,
    rfl, rfl, ?_, ⟨s1, s2⟩, ?_, ?_, ?_⟩
  · exact
      { dt := h.dt
        rd := h.rd
        rt := h.rt
        pd := h.pd
        an := h.an
        ta := fun i' => by
          by_cases e' : i' = i
          · subst e'; simpa using hp
          · simpa [Function.update_of_ne e'] using h.ta i'
        ac := s3
        ok := h.ok
        j1 := fun i' l' hl' he' hs => by
          have h1 := h.j1 i' l' hl' he' hs
          by_cases e' : i' = i
          · exfalso
            subst e'
            have : l' = l := h1.symm.trans hi
            subst this
            exact hin he' hs
          · simpa [Function.update_of_ne e'] using h1
        j2 := h.j2
        j3 := h.j3
        j5a := h.j5a
        j5b := h.j5b
        low := fun a ha h0 => (h.low a ha h0).trans (hWle a)
        root := fun h0 => by
          have : ([] : List ℕ) ∉ ({l} : Finset (List ℕ)) := by simpa using hl0.symm
          simp only [upW, this, ite_false]; exact h.root h0
        up := fun a ha he => by
          by_cases e' : a = l
          · subst e'
            have := hcap.resolve_left he
            simpa [upW] using this
          · simpa [upW, e'] using h.up a ha he
        j4 := fun a ha he hW => h.j4 a ha he (lt_of_le_of_lt (hWle a) hW)
        j6 := fun a ha he hd hW => h.j6 a ha he hd (lt_of_le_of_lt (hWle a) hW) }
  · intro q hq
    show _ ≤ cnt (Function.update S.tgt i p) q
    rw [hcu]; unfold mv; rw [ite_eq_right hq]; split_ifs <;> omega
  · show _ ≤ cnt (Function.update S.tgt i p) l
    rw [hcu]; unfold mv; split_ifs <;> omega
  · intro B D D' hD hB
    exact s4 B D D' (by simpa using hD) hB

omit [DecidableEq R] in
theorem PI.disc_suffix {k : ℤ} {e : Option (List ℕ)} {S : St R} (h : PI k e S) :
    ∀ {a b : List ℕ}, a ∈ S.disc → b <:+ a → b ∈ S.disc
  | [], b, ha, hb => by rw [List.suffix_nil.1 hb]; exact ha
  | x :: a, b, ha, hb => by
    rcases List.suffix_cons_iff.1 hb with e | e
    · rw [e]; exact ha
    · exact h.disc_suffix (h.rd (h.dt x a ha).1) e

omit [DecidableEq R] in
/-- Below a finished leaf nothing is open. -/
theorem PI.no_opn {k : ℤ} {e : Option (List ℕ)} {S : St R} (h : PI k e S) {l : List ℕ}
    (hr : l ∈ S.rep) (hch : chl S l = ∅) {a : List ℕ} (ha : l <:+ a) : ¬ Opn S a := by
  intro ho
  by_cases hal : a = l
  · subst hal
    rcases ho.2 with g | ⟨j, hj, g⟩
    · exact g hr
    · have : j ∈ chl S a := mem_chl.2 ⟨hj, Or.inl g⟩
      rw [hch] at this; simp at this
  · obtain ⟨j, hj⟩ := child_of_suffix ha hal
    have : j ∈ chl S l := mem_chl.2 ⟨(h.dt j l (h.disc_suffix ho.1 hj)).2, Or.inr ⟨a, hj, ho⟩⟩
    rw [hch] at this; simp at this

/-- **A finished leaf is emptied** and removed. -/
theorem evac {k : ℤ} (hk1 : 1 ≤ k) (hk : (Fintype.card R : ℤ) = k) {l q0 : List ℕ} :
    ∀ n : ℕ, ∀ S : St R, PI k (some l) S → Num k S → l ∈ S.act → l ∈ S.rep → chl S l = ∅ →
      q0 ∈ S.act → q0 ≠ l → (2 ≤ cnt S.tgt l → NN k * l.length ≤ S.W l) →
      2 * S.W q0 - S.W l + 1 ≤ n →
      ∃ S' : St R, Same S S' ∧ S'.act = S.act.erase l ∧ PI k none S' ∧ Num k S' ∧
        (∀ q ∈ S'.act, S'.W q = S.W q ∧ cnt S.tgt q ≤ cnt S'.tgt q) ∧
        ∀ B D : ℤ, Led k S B (D + 2 * (S.W l - NN k * (l.length - 1))) → Led k S' B D := by
  intro n
  induction n with
  | zero =>
    intro S h hn hl _ _ hq hql _ hb
    exfalso
    have h1 := ratio hk1 (h.geo hk1) (cfg_cnt h.ta hk) hn.st hq hl
    rw [dw_self, dw_self, dw_ne k _ hql] at h1
    have h3 : 0 ≤ NN k * (cs q0 l : ℤ) := mul_nonneg (by have := NN_pos hk1; omega) (by omega)
    push_cast at hb
    omega
  | succ n ih =>
    intro S h hn hl hr hch hq hql hfull hb
    have hl0 := (h.low' hk1 hl hq hql.symm).1
    have hNk := NN_pos hk1
    rcases le_or_gt 2 (cnt S.tgt l) with hc | hc
    · obtain ⟨S1, ⟨m1, m2, m3, m4⟩, e2, e3, e4, e5, e6, e7, e8⟩ := elong_one hk1 hk h hn hl hc hl0
        (le_refl 1) (fun q hq' hne => by have := (h.low' hk1 hl hq' hne).2.2; omega) (Or.inl rfl)
      have hW1 : S1.W l = S.W l + 1 := by rw [e3]; simp [upW]
      have hW2 : ∀ a, a ≠ l → S1.W a = S.W a := fun a ha => by rw [e3]; simp [upW, ha]
      have hch1 : chl S1 l = ∅ := by
        rw [← hch]; ext j; rw [mem_chl, mem_chl]; unfold Unf Opn; rw [m2, m3, m4]
      obtain ⟨S', ⟨g1, g2, g3, g4⟩, f2, f3, f4, f5, f6⟩ := ih S1 e4 e5 (e2 ▸ hl) (m3 ▸ hr) hch1
        (e2 ▸ hq) hql (fun _ => by have := hfull hc; omega)
        (by rw [hW1, hW2 q0 hql]; push_cast at hb; omega)
      refine ⟨S', ⟨g1.trans m1, g2.trans m2, g3.trans m3, g4.trans m4⟩, by rw [f2, e2], f3, f4,
        fun q hq' => ?_, fun B D hB => f6 B D ?_⟩
      · have hqne : q ≠ l := by rw [f2] at hq'; exact Finset.ne_of_mem_erase hq'
        obtain ⟨a1, a2⟩ := f5 q hq'
        exact ⟨a1.trans (hW2 q hqne), (e6 q hqne).trans a2⟩
      · refine e8 B _ _ ?_ hB
        rw [hW1]
        have : 0 ≤ 48 * k * 1 * cnt S.tgt l := by nlinarith
        omega
    · have hc1 : cnt S.tgt l = 1 := by have := h.ac l hl; omega
      obtain ⟨i, hi⟩ := cnt_exists (by omega : 1 ≤ cnt S.tgt l)
      have huniq : ∀ i', S.tgt i' = l → i' = i := by
        intro i' hi'
        by_contra hne
        rw [cnt_eq_card] at hc1
        have : 1 < (Finset.univ.filter fun i => S.tgt i = l).card :=
          Finset.one_lt_card.2 ⟨i', by simp [hi'], i, by simp [hi], hne⟩
        omega
      obtain ⟨p, hp, s1, s2, _, s4, s5⟩ := kill_step hk1 (h.geo hk1) (cfg_cnt h.ta hk) h.ac hn.st
        hn.mg hl hc1 ⟨q0, Finset.mem_erase.2 ⟨hql, hq⟩⟩
      have hpA := Finset.mem_of_mem_erase hp
      have hpl := Finset.ne_of_mem_erase hp
      have hcu := cnt_update S.tgt i p
      rw [hi] at hcu
      have hne : ∀ {l'}, l' ∈ S.act.erase l → some l ≠ some l' := fun hl' e =>
        Finset.ne_of_mem_erase hl' (Option.some.inj e).symm
      refine ⟨{ S with act := S.act.erase l, tgt := Function.update S.tgt i p },
        ⟨rfl, rfl, rfl, rfl⟩, rfl, ?_, ⟨by rw [hcu]; exact s1, s2⟩, fun q hq' => ⟨rfl, ?_⟩, ?_⟩
      · exact
          { dt := h.dt
            rd := h.rd
            rt := h.rt
            pd := h.pd
            an := fun a ha b hb =>
              h.an a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
            ta := fun i' => by
              by_cases e' : i' = i
              · subst e'; simpa using hp
              · show Function.update S.tgt i p i' ∈ _
                rw [Function.update_of_ne e']
                exact Finset.mem_erase.2 ⟨fun g => e' (huniq i' g), h.ta i'⟩
            ac := by
              intro a ha
              show 1 ≤ cnt (Function.update S.tgt i p) a
              rw [hcu]; exact s4 a ha
            ok := fun a ha => h.ok a (Finset.mem_of_mem_erase ha)
            j1 := fun i' l' hl' _ hs => by
              have h1 := h.j1 i' l' (Finset.mem_of_mem_erase hl') (hne hl') hs
              have e' : i' ≠ i := by
                rintro rfl
                exact Finset.ne_of_mem_erase hl' (h1.symm.trans hi)
              show Function.update S.tgt i p i' = _
              rw [Function.update_of_ne e']; exact h1
            j2 := fun l' hl' => h.j2 l' (Finset.mem_of_mem_erase hl')
            j3 := fun l' hl' => h.j3 l' (Finset.mem_of_mem_erase hl')
            j5a := fun a ha har => by
              obtain ⟨l', hl', hs⟩ := h.j5a a ha har
              by_cases e' : l' = l
              · subst e'; exact absurd ⟨ha, Or.inl har⟩ (h.no_opn hr hch hs)
              · exact ⟨l', Finset.mem_erase.2 ⟨e', hl'⟩, hs⟩
            j5b := fun a ha j hj hd => by
              obtain ⟨l', hl', hs⟩ := h.j5b a ha j hj hd
              by_cases e' : l' = l
              · subst e'
                exfalso
                rcases List.suffix_cons_iff.1 hs with g | g
                · exact hd (g ▸ h.rd hr)
                · exact h.no_opn hr hch g ⟨h.rd ha, Or.inr ⟨j, hj, hd⟩⟩
              · exact ⟨l', Finset.mem_erase.2 ⟨e', hl'⟩, hs⟩
            low := fun a ha => h.low a (Finset.mem_of_mem_erase ha)
            root := fun ha => h.root (Finset.mem_of_mem_erase ha)
            up := fun a ha _ => h.up a (Finset.mem_of_mem_erase ha) (hne ha)
            j4 := fun a ha _ => h.j4 a (Finset.mem_of_mem_erase ha) (hne ha)
            j6 := fun a ha _ => h.j6 a (Finset.mem_of_mem_erase ha) (hne ha) }
      · show _ ≤ cnt (Function.update S.tgt i p) q
        rw [hcu]; unfold mv
        rw [ite_eq_right (Finset.ne_of_mem_erase hq')]; split_ifs <;> omega
      · intro B D hB z hz
        obtain ⟨z', hz', p0, hp0, a1, a2⟩ := s5 z hz
        have a3 := hB z' hz'
        have b1 := h.low' hk1 hl hpA hpl.symm
        have b2 := h.low' hk1 hpA hl hpl
        have b3 := h.low' hk1 hl (Finset.mem_of_mem_erase hp0) (Finset.ne_of_mem_erase hp0).symm
        have a4 := QQ_update hk1 (W := S.W) S.pos S.tgt i (q := p)
          (fun _ => by rw [hi]; omega) (fun _ => by rw [hi, cs_comm]; omega)
        rw [hi] at a4
        rw [dw_self, dw_ne k _ (Finset.ne_of_mem_erase hp0).symm] at a1 a2
        show B + QQ k S.W S.pos (Function.update S.tgt i p)
          + pot k (S.act.erase l) (dw k S.W) (cnt (Function.update S.tgt i p)) ≤ _
        rw [hcu]
        show _ ≤ 32 * pot k (S.act.erase l) (dw k S.W) z + D
        omega

theorem cs_min (p l : List ℕ) (j : ℕ) : min l.length (cs p (j :: l)) = cs p l := by
  by_cases h : (j :: l) <:+ p
  · rw [cs_comm, cs_of_suffix h, cs_comm p l, cs_of_suffix ((List.suffix_cons j l).trans h)]
    simp
  · rw [cs_comm, cs_cons h, cs_comm p l]
    exact min_eq_right (cs_le_left l p)

/-- The balanced distribution of the robots of `l` on the clones of `l`. -/
theorem balance {l : List ℕ} {pos tgt : R → List ℕ} {A C : Finset (List ℕ)} (hAC : Disjoint A C)
    (hCn : C.Nonempty) (hC2 : ∀ c ∈ C, ∀ i i', c <:+ pos i → c <:+ pos i' → i = i')
    (hC1 : ∀ c ∈ C, ∀ i, c <:+ pos i → tgt i = l)
    (hCC : ∀ c ∈ C, ∀ c' ∈ C, ∀ i, c <:+ pos i → c' <:+ pos i → c = c') (ht : ∀ i, tgt i ∈ A) :
    ∃ h : R → List ℕ, (∀ i, tgt i = l → h i ∈ C) ∧ (∀ i, tgt i ≠ l → h i = tgt i) ∧
      (∀ i, ∀ c ∈ C, c <:+ pos i → h i = c) ∧ ∀ c ∈ C, ∀ c' ∈ C, cnt h c ≤ cnt h c' + 1 := by
  classical
  let P : (R → List ℕ) → Prop := fun h => (∀ i, tgt i = l → h i ∈ C) ∧
    (∀ i, tgt i ≠ l → h i = tgt i) ∧ (∀ i, ∀ c ∈ C, c <:+ pos i → h i = c)
  let m : (R → List ℕ) → ℕ := fun h => (∑ c ∈ C, cnt h c * cnt h c).toNat
  obtain ⟨c0, hc0⟩ := hCn
  have hne : ∃ h, P h := by
    refine ⟨fun i => if tgt i = l then (if hh : ∃ c ∈ C, c <:+ pos i then hh.choose else c0)
      else tgt i, fun i hi => ?_, fun i hi => ?_, fun i c hc hs => ?_⟩
    · simp only [hi, ite_true]
      split_ifs with hh
      · exact hh.choose_spec.1
      · exact hc0
    · simp [hi]
    · simp only [hC1 c hc i hs, ite_true]
      have hh : ∃ c ∈ C, c <:+ pos i := ⟨c, hc, hs⟩
      rw [dite_eq_left hh]
      exact hCC _ hh.choose_spec.1 c hc i hh.choose_spec.2 hs
  obtain ⟨h, hP, hmin⟩ := WellFounded.has_min (measure m).wf {h | P h} hne
  refine ⟨h, hP.1, hP.2.1, hP.2.2, fun c hc c' hc' => ?_⟩
  by_contra hcon
  have hcc : c ≠ c' := by rintro rfl; omega
  obtain ⟨i, hi, hin⟩ := cnt_two (by have := cnt_nonneg h c'; omega : 2 ≤ cnt h c)
    (fun i => c <:+ pos i) (hC2 c hc)
  have htl : tgt i = l := by
    by_contra hh
    have := hP.2.1 i hh
    exact Finset.disjoint_left.1 hAC (ht i) (by rw [← this, hi]; exact hc)
  refine hmin (Function.update h i c') ⟨fun i' hi' => ?_, fun i' hi' => ?_, fun i' c'' hc'' hs => ?_⟩ ?_
  · by_cases e : i' = i
    · subst e; simpa using hc'
    · rw [Function.update_of_ne e]; exact hP.1 i' hi'
  · by_cases e : i' = i
    · subst e; exact absurd htl hi'
    · rw [Function.update_of_ne e]; exact hP.2.1 i' hi'
  · by_cases e : i' = i
    · subst e
      have := hP.2.2 i' c'' hc'' hs
      exact absurd (by rw [← hi, this]; exact hs) hin
    · rw [Function.update_of_ne e]; exact hP.2.2 i' c'' hc'' hs
  · show m _ < m h
    have hsum : ∑ a ∈ C, cnt (Function.update h i c') a * cnt (Function.update h i c') a
        = ∑ a ∈ C, cnt h a * cnt h a - 2 * cnt h c + 2 * cnt h c' + 2 := by
      have : ∀ a ∈ C, cnt (Function.update h i c') a * cnt (Function.update h i c') a
          = cnt h a * cnt h a + (if a = c then 1 - 2 * cnt h c else 0)
            + (if a = c' then 1 + 2 * cnt h c' else 0) := by
        intro a _
        rw [cnt_update, hi]; unfold mv
        by_cases e1 : a = c
        · subst e1; simp [hcc]; ring
        · by_cases e2 : a = c'
          · subst e2; simp [e1]; ring
          · simp [e1, e2]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left hc, ite_eq_left hc']
      ring
    have h0 : 0 ≤ ∑ a ∈ C, cnt (Function.update h i c') a * cnt (Function.update h i c') a :=
      Finset.sum_nonneg fun a _ => mul_self_nonneg _
    show Int.toNat _ < Int.toNat _
    omega

/-- **A fork**: a reported leaf without a free child for every robot is replaced by its unfinished
children. -/
theorem fork {k : ℤ} (hk1 : 1 ≤ k) (hk : (Fintype.card R : ℤ) = k) {S : St R} (h : PI k none S)
    (hn : Num k S) {l : List ℕ} (hl : l ∈ S.act) (hr : l ∈ S.rep) (hch : (chl S l).Nonempty)
    (hc : ((chl S l).card : ℤ) < cnt S.tgt l) (hfull : S.W l = NN k * l.length) :
    ∃ S' : St R, Same S S' ∧ S'.act = S.act.erase l ∪ (chl S l).image (· :: l) ∧ PI k none S' ∧
      Num k S' ∧ (∀ q ∈ S.act.erase l, S'.W q = S.W q ∧ cnt S.tgt q ≤ cnt S'.tgt q) ∧
      ∀ B D D' : ℤ, D - D' ≤ 2 * NN k * cnt S.tgt l → Led k S B D → Led k S' B D' := by
  classical
  have hNk := NN_pos hk1
  set C := (chl S l).image (· :: l) with hCdef
  have hCm : ∀ c, c ∈ C ↔ ∃ j ∈ chl S l, j :: l = c := fun c => Finset.mem_image
  have hCl : ∀ c ∈ C, l <:+ c ∧ c ≠ l ∧ c.length = l.length + 1 := by
    intro c hc
    obtain ⟨j, _, rfl⟩ := (hCm c).1 hc
    exact ⟨List.suffix_cons j l, fun e => by simpa using congrArg List.length e, rfl⟩
  have hdis : Disjoint S.act C := by
    rw [Finset.disjoint_left]
    intro a ha hc
    obtain ⟨g1, g2, _⟩ := hCl a hc
    exact g2 (h.an l hl a ha g1).symm
  have hcard : C.card = (chl S l).card :=
    Finset.card_image_of_injective _ fun a b hab => (List.cons.inj hab).1
  have hCn : C.Nonempty := hch.image _
  have hC2 : ∀ c ∈ C, ∀ i i', c <:+ S.pos i → c <:+ S.pos i' → i = i' := by
    intro c hc
    obtain ⟨j, _, rfl⟩ := (hCm c).1 hc
    exact h.j2 l hl j
  have hC1 : ∀ c ∈ C, ∀ i, c <:+ S.pos i → S.tgt i = l := fun c hc i hs =>
    h.j1 i l hl (by simp) ((hCl c hc).1.trans hs)
  have hCC : ∀ c ∈ C, ∀ c' ∈ C, ∀ a, c <:+ a → c' <:+ a → c = c' := by
    intro c hc c' hc' a h1 h2
    obtain ⟨j, _, rfl⟩ := (hCm c).1 hc
    obtain ⟨j', _, rfl⟩ := (hCm c').1 hc'
    rw [child_inj h1 h2]
  obtain ⟨g, g1, g2, g3, g4⟩ := balance hdis hCn hC2 hC1 (fun c hc c' hc' i => hCC c hc c' hc' _)
    h.ta
  have hgC : ∀ i, g i ∈ C ↔ S.tgt i = l := by
    intro i
    refine ⟨fun hg => ?_, g1 i⟩
    by_contra hne
    exact Finset.disjoint_left.1 hdis (h.ta i) (by rw [← g2 i hne]; exact hg)
  have hsumC : ∑ c ∈ C, cnt g c = cnt S.tgt l := by
    rw [sum_cnt]; unfold cnt
    exact Finset.sum_congr rfl fun i _ => by simp only [hgC]
  have hgE : ∀ q ∈ S.act.erase l, cnt g q = cnt S.tgt q := by
    intro q hq
    unfold cnt
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : S.tgt i = l
    · rw [ite_eq_right, ite_eq_right]
      · rw [hi]; exact (Finset.ne_of_mem_erase hq).symm
      · intro e
        exact Finset.disjoint_left.1 hdis (Finset.mem_of_mem_erase hq) (e ▸ g1 i hi)
    · rw [g2 i hi]
  have hg1 : ∀ c ∈ C, 1 ≤ cnt g c := by
    intro c hc'
    by_contra hcon
    have : ∑ c ∈ C, cnt g c ≤ ∑ c ∈ C, (1 : ℤ) := Finset.sum_le_sum fun c' hc'' => by
      have := g4 c' hc'' c hc'; omega
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    omega
  -- the clones at zero length
  let W0 : List ℕ → ℤ := fun a => if a ∈ C then NN k * l.length else S.W a
  have hW0C : ∀ c ∈ C, W0 c = NN k * l.length := fun c hc => ite_eq_left hc
  have hW0A : ∀ a ∈ S.act, W0 a = S.W a := fun a ha =>
    ite_eq_right (Finset.disjoint_left.1 hdis ha)
  have hcsC : ∀ c ∈ C, ∀ q ∈ S.act.erase l, c ≠ q ∧ cs c q = cs l q := by
    intro c hc q hq
    have hqA := Finset.mem_of_mem_erase hq
    refine ⟨fun e => Finset.disjoint_left.1 hdis hqA (e ▸ hc), ?_⟩
    obtain ⟨j, _, rfl⟩ := (hCm c).1 hc
    refine cs_cons fun hs => Finset.ne_of_mem_erase hq ?_
    exact (h.an l hl q hqA ((List.suffix_cons j l).trans hs)).symm
  have hptC : ∀ c ∈ C, ∀ c' ∈ C, dw k W0 c c' = NN k * l.length := by
    intro c hc c' hc'
    by_cases e : c = c'
    · subst e; rw [dw_self]; exact hW0C c hc
    · rw [dw_ne k _ e]
      obtain ⟨j, _, rfl⟩ := (hCm c).1 hc
      obtain ⟨j', _, rfl⟩ := (hCm c').1 hc'
      rw [cs_cons, cs_of_suffix (List.suffix_cons j' l)]
      exact fun hs => e (hs.eq_of_length (by simp))
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := clone_step (w := dw k S.W) (w0 := dw k W0) (h.geo hk1) hl hdis
    hCn
    (fun q hq r hr => by
      unfold dw; rw [hW0A q (Finset.mem_of_mem_erase hq)])
    (fun q hq r hr => by
      obtain ⟨n1, n2⟩ := hcsC r hr q hq
      rw [dw_ne k _ n1.symm, dw_ne k _ (Finset.ne_of_mem_erase hq), cs_comm, n2, cs_comm])
    (fun q hq r hr => by
      obtain ⟨n1, n2⟩ := hcsC q hq r hr
      rw [dw_ne k _ n1, dw_ne k _ (Finset.ne_of_mem_erase hr).symm, n2])
    (fun q hq r hr => by rw [hptC q hq r hr, dw_self, hfull])
    (cfg_cnt h.ta hk) (x0 := cnt g) (fun r _ => cnt_nonneg g r) hgE hsumC hn.st hn.mg
  have hgA : ∀ i, g i ∈ S.act.erase l ∪ C := by
    intro i
    by_cases hi : S.tgt i = l
    · exact Finset.mem_union_right _ (g1 i hi)
    · rw [g2 i hi]; exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hi, h.ta i⟩)
  have hQ0 : QQ k W0 S.pos g = QQ k S.W S.pos S.tgt := by
    unfold QQ
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : S.tgt i = l
    · have hgi := g1 i hi
      unfold vd
      rw [hW0C _ hgi, hi, hfull]
      obtain ⟨j, _, hj⟩ := (hCm _).1 hgi
      have := cs_min (S.pos i) l j
      rw [← hj, ← mul_min_of_nonneg _ _ (by omega : 0 ≤ NN k),
        ← mul_min_of_nonneg _ _ (by omega : 0 ≤ NN k), ← this]
      push_cast
      rw [← min_assoc, min_self]
    · unfold vd
      rw [g2 i hi, hW0A _ (h.ta i)]
  -- the fullest clone and a robot of it that is not inside
  obtain ⟨c, hcC, hcmax⟩ := Finset.exists_max_image C (cnt g) hCn
  have hc2 : 2 ≤ cnt g c := by
    by_contra hcon
    have : ∑ c ∈ C, cnt g c ≤ ∑ c ∈ C, (1 : ℤ) := Finset.sum_le_sum fun c' hc'' => by
      have := hcmax c' hc''; omega
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    omega
  obtain ⟨i, hi, hin⟩ := cnt_two hc2 (fun i => c <:+ S.pos i) (hC2 c hcC)
  have hil : S.tgt i = l := (hgC i).1 (hi ▸ hcC)
  obtain ⟨p, hp, s1, s2, s3, s4⟩ := elong_state (pos := S.pos) hk1 hk c1 hgA
    (fun r hr => by
      rcases Finset.mem_union.1 hr with hr | hr
      · rw [hgE r hr]; exact h.ac r (Finset.mem_of_mem_erase hr)
      · exact hg1 r hr) c3 c4 (G := C) Finset.subset_union_right (δ := 24 * k) (by omega)
    (fun c hc c' hc' => by rw [hptC c hc c' hc', hptC c hc c hc])
    (fun c hc q hq hqC => by
      have hq' : q ∈ S.act.erase l := (Finset.mem_union.1 hq).resolve_right hqC
      obtain ⟨n1, n2⟩ := hcsC c hc q hq'
      rw [hptC c hc c hc, dw_ne k _ n1, n2]
      have := (h.low' hk1 hl (Finset.mem_of_mem_erase hq') (Finset.ne_of_mem_erase hq').symm).2.1
      have e : 24 * k * (24 * k) = NN k := by unfold NN; ring
      rw [e]
      have e2 : NN k * ((l.length : ℤ) - 1) = NN k * l.length - NN k := by ring
      omega)
    g4 (by rw [hsumC, hcard]; omega) (i := i) (by rw [hi]; exact hcC)
    (by rw [hi]; exact hcmax)
  have hcu := cnt_update g i p
  rw [hi] at hcu
  have hWE : ∀ q ∈ S.act.erase l, upW W0 C (24 * k) q = S.W q := fun q hq => by
    have hqA := Finset.mem_of_mem_erase hq
    unfold upW
    rw [ite_eq_right (Finset.disjoint_left.1 hdis hqA), hW0A q hqA]
  have hWC : ∀ c ∈ C, upW W0 C (24 * k) c = NN k * l.length + 24 * k := fun c hc => by
    unfold upW; rw [ite_eq_left hc, hW0C c hc]
  have hopn : ∀ a, l <:+ a → a ≠ l → Opn S a → ∃ c ∈ C, c <:+ a := by
    intro a h1 h2 h3
    obtain ⟨j, hj⟩ := child_of_suffix h1 h2
    exact ⟨j :: l, (hCm _).2 ⟨j, mem_chl.2 ⟨(h.dt j l (h.disc_suffix h3.1 hj)).2,
      Or.inr ⟨a, hj, h3⟩⟩, rfl⟩, hj⟩
  refine ⟨{ S with act := S.act.erase l ∪ C, W := upW W0 C (24 * k),
                   tgt := Function.update g i p }, ⟨rfl, rfl, rfl, rfl⟩, rfl, ?_, ⟨s1, s2⟩,
    fun q hq => ⟨hWE q hq, ?_⟩, ?_⟩
  · exact
      { dt := h.dt
        rd := h.rd
        rt := h.rt
        pd := h.pd
        an := fun a ha b hb hs => by
          rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
          · exact h.an a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hs
          · exfalso
            obtain ⟨j, _, rfl⟩ := (hCm b).1 hb
            have haA := Finset.mem_of_mem_erase ha
            rcases List.suffix_cons_iff.1 hs with e | e
            · exact Finset.disjoint_left.1 hdis haA (e ▸ hb)
            · exact Finset.ne_of_mem_erase ha (h.an a haA l hl e)
          · exfalso
            exact Finset.ne_of_mem_erase hb (h.an l hl b (Finset.mem_of_mem_erase hb)
              ((hCl a ha).1.trans hs)).symm
          · exact hs.eq_of_length (by rw [(hCl a ha).2.2, (hCl b hb).2.2])
        ta := fun i' => by
          by_cases e' : i' = i
          · subst e'; simpa using hp
          · show Function.update g i p i' ∈ _
            rw [Function.update_of_ne e']; exact hgA i'
        ac := s3
        ok := fun a ha => by
          rcases Finset.mem_union.1 ha with ha | ha
          · exact h.ok a (Finset.mem_of_mem_erase ha)
          · obtain ⟨j, hj, rfl⟩ := (hCm a).1 ha
            exact Or.inr ⟨j, l, rfl, hr, (mem_chl.1 hj).1⟩
        j1 := fun i' l' hl' _ hs => by
          have key : g i' = l' ∧ i' ≠ i := by
            rcases Finset.mem_union.1 hl' with hl' | hl'
            · have h1 := h.j1 i' l' (Finset.mem_of_mem_erase hl') (by simp) hs
              have h2 : S.tgt i' ≠ l := by rw [h1]; exact Finset.ne_of_mem_erase hl'
              exact ⟨(g2 i' h2).trans h1, by rintro rfl; exact h2 hil⟩
            · have h1 := g3 i' l' hl' hs
              refine ⟨h1, ?_⟩
              rintro rfl
              have : l' = c := h1.symm.trans hi
              subst this; exact hin hs
          show Function.update g i p i' = _
          rw [Function.update_of_ne key.2]; exact key.1
        j2 := fun l' hl' j i1 i2 h1 h2 => by
          rcases Finset.mem_union.1 hl' with hl' | hl'
          · exact h.j2 l' (Finset.mem_of_mem_erase hl') j i1 i2 h1 h2
          · exact hC2 l' hl' i1 i2 ((List.suffix_cons j l').trans h1)
              ((List.suffix_cons j l').trans h2)
        j3 := fun l' hl' a h1 h2 h3 => by
          rcases Finset.mem_union.1 hl' with hl' | hl'
          · exact h.j3 l' (Finset.mem_of_mem_erase hl') a h1 h2 h3
          · obtain ⟨n1, n2, n3⟩ := hCl l' hl'
            refine h.j3 l hl a (n1.trans h1) (fun e => ?_) h3
            have := h1.length_le
            rw [e] at this; omega
        j5a := fun a ha har => by
          obtain ⟨l', hl', hs⟩ := h.j5a a ha har
          by_cases e' : l' = l
          · subst e'
            obtain ⟨c', hc', hs'⟩ := hopn a hs (by rintro rfl; exact har hr) ⟨ha, Or.inl har⟩
            exact ⟨c', Finset.mem_union_right _ hc', hs'⟩
          · exact ⟨l', Finset.mem_union_left _ (Finset.mem_erase.2 ⟨e', hl'⟩), hs⟩
        j5b := fun a ha j hj hd => by
          obtain ⟨l', hl', hs⟩ := h.j5b a ha j hj hd
          by_cases e' : l' = l
          · subst e'
            rcases List.suffix_cons_iff.1 hs with q | q
            · exact absurd (q ▸ h.rd hr) hd
            · by_cases hal : a = l'
              · subst hal
                exact ⟨j :: a, Finset.mem_union_right _
                  ((hCm _).2 ⟨j, mem_chl.2 ⟨hj, Or.inl hd⟩, rfl⟩), List.suffix_rfl⟩
              · obtain ⟨c', hc', hs'⟩ := hopn a q hal ⟨h.rd ha, Or.inr ⟨j, hj, hd⟩⟩
                exact ⟨c', Finset.mem_union_right _ hc', hs'.trans (List.suffix_cons j a)⟩
          · exact ⟨l', Finset.mem_union_left _ (Finset.mem_erase.2 ⟨e', hl'⟩), hs⟩
        low := fun a ha h0 => by
          rcases Finset.mem_union.1 ha with ha | ha
          · show _ ≤ upW W0 C (24 * k) a
            rw [hWE a ha]; exact h.low a (Finset.mem_of_mem_erase ha) h0
          · show _ ≤ upW W0 C (24 * k) a
            rw [hWC a ha, (hCl a ha).2.2]; push_cast; simp
        root := fun ha => by
          rcases Finset.mem_union.1 ha with ha | ha
          · show upW W0 C (24 * k) [] = 0
            rw [hWE [] ha]; exact h.root (Finset.mem_of_mem_erase ha)
          · have := (hCl [] ha).2.2; simp at this
        up := fun a ha _ => by
          rcases Finset.mem_union.1 ha with ha | ha
          · show upW W0 C (24 * k) a ≤ _
            rw [hWE a ha]; exact h.up a (Finset.mem_of_mem_erase ha) (by simp)
          · show upW W0 C (24 * k) a ≤ _
            rw [hWC a ha, (hCl a ha).2.2]; push_cast
            have : NN k * ((l.length : ℤ) + 1) = NN k * l.length + NN k := by ring
            omega
        j4 := fun a ha _ hW => by
          rcases Finset.mem_union.1 ha with ha | ha
          · have hW' : upW W0 C (24 * k) a < NN k * a.length := hW
            rw [hWE a ha] at hW'
            exact h.j4 a (Finset.mem_of_mem_erase ha) (by simp) hW'
          · exact hC2 a ha
        j6 := fun a ha _ hd hW => by
          rcases Finset.mem_union.1 ha with ha | ha
          · have hW' : upW W0 C (24 * k) a < NN k * a.length := hW
            rw [hWE a ha] at hW'
            exact h.j6 a (Finset.mem_of_mem_erase ha) (by simp) hd hW'
          · left
            obtain ⟨j, hj, rfl⟩ := (hCm a).1 ha
            rcases (mem_chl.1 hj).2 with q | ⟨b, hb, hob⟩
            · exact absurd hd q
            · obtain ⟨i', hi'⟩ := h.j3 l hl b ((List.suffix_cons j l).trans hb)
                (by rintro rfl; exact not_child_suffix j b hb) hob
              exact ⟨i', hb.trans hi'⟩ }
  · show _ ≤ cnt (Function.update g i p) q
    rw [hcu]; unfold mv
    rw [ite_eq_right (fun e : q = c => Finset.disjoint_left.1 hdis (Finset.mem_of_mem_erase hq)
      (e ▸ hcC)), hgE q hq]
    split_ifs <;> omega
  · intro B D D' hD hB
    refine s4 B D D' ?_ ?_
    · rw [hsumC]
      have : 48 * k * (24 * k) = 2 * NN k := by unfold NN; ring
      rw [this]; exact hD
    · intro z hz
      obtain ⟨z', hz', e1⟩ := c6 z hz
      rw [hQ0, c5, ← e1]; exact hB z' hz'

/-- The settled states: a leaf with two robots has full depth, and a reported leaf has an
unfinished child for each of its robots. -/
def Settled (k : ℤ) (S : St R) : Prop :=
  ∀ l ∈ S.act, (S.W l < NN k * l.length → cnt S.tgt l ≤ 1) ∧
    (l ∈ S.rep → cnt S.tgt l ≤ (chl S l).card)

/-- Everything is discovered and reported. -/
def Dn (S : St R) : Prop := ∀ a ∈ S.disc, a ∈ S.rep ∧ ∀ j < S.kc a, (j :: a) ∈ S.disc

/-- The bookkeeping of the debt of the leaves. -/
def Debt (k : ℤ) (S : St R) (db : List ℕ → ℤ) : Prop :=
  ∀ l ∈ S.act, 0 ≤ db l ∧ (db l = 0 ∨
    (l ∈ S.rep ∧ chl S l = ∅ ∧ db l ≤ 2 * (S.W l - NN k * (l.length - 1))) ∨
    (l ∈ S.rep ∧ ((chl S l).card : ℤ) < cnt S.tgt l ∧ NN k * l.length ≤ S.W l ∧
      db l ≤ 2 * NN k * cnt S.tgt l))

omit [Fintype R] [DecidableEq R] in
theorem Same.chl_eq {S S' : St R} (h : Same S S') (l : List ℕ) : chl S' l = chl S l := by
  obtain ⟨_, h2, h3, h4⟩ := h
  ext j; rw [mem_chl, mem_chl]; unfold Unf Opn; rw [h2, h3, h4]

omit [Fintype R] [DecidableEq R] in
theorem Same.trans {S S' S'' : St R} (h : Same S S') (g : Same S' S'') : Same S S'' :=
  ⟨g.1.trans h.1, g.2.1.trans h.2.1, g.2.2.1.trans h.2.2.1, g.2.2.2.trans h.2.2.2⟩

omit [Fintype R] [DecidableEq R] in
theorem Same.dn {S S' : St R} (h : Same S S') (g : Dn S) : Dn S' := by
  obtain ⟨_, h2, h3, h4⟩ := h
  unfold Dn; rw [h2, h3, h4]; exact g

omit [DecidableEq R] in
theorem PI.weaken {k : ℤ} {S : St R} (h : PI k none S) (l : List ℕ) : PI k (some l) S :=
  { h with
    j1 := fun i l' hl' _ => h.j1 i l' hl' (by simp)
    up := fun l' hl' _ => h.up l' hl' (by simp)
    j4 := fun l' hl' _ => h.j4 l' hl' (by simp)
    j6 := fun l' hl' _ => h.j6 l' hl' (by simp) }

open Classical in
/-- The nodes below live leaves (discovered nodes and their children). -/
noncomputable def cover (S : St R) : Finset (List ℕ) :=
  (S.disc ∪ S.rep.biUnion fun a => (Finset.range (S.kc a)).image (· :: a)).filter
    fun a => ∃ l ∈ S.act, l <:+ a

omit [DecidableEq R] in
theorem cover_lt {k : ℤ} {S S' : St R} (h : PI k none S) (hs : Same S S') {l : List ℕ}
    (hl : l ∈ S.act) (h1 : ∀ a, (∃ l' ∈ S'.act, l' <:+ a) → ∃ l' ∈ S.act, l' <:+ a)
    (h2 : ¬ ∃ l' ∈ S'.act, l' <:+ l) : (cover S').card < (cover S).card := by
  classical
  obtain ⟨_, g2, g3, g4⟩ := hs
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun a ha => ?_, fun he => ?_⟩)
  · unfold cover at *
    rw [Finset.mem_filter, g2, g3, g4] at ha
    exact Finset.mem_filter.2 ⟨ha.1, h1 a ha.2⟩
  · have : l ∈ cover S := by
      refine Finset.mem_filter.2 ⟨?_, l, hl, List.suffix_rfl⟩
      rcases h.ok l hl with g | ⟨j, b, rfl, hb, hj⟩
      · exact Finset.mem_union_left _ g
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, hb,
          Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩⟩)
    rw [← he] at this
    exact h2 (Finset.mem_filter.1 this).2

/-- **The targets can be settled.** -/
theorem settle_exists {k : ℤ} (hk1 : 1 ≤ k) (hk : (Fintype.card R : ℤ) = k) :
    ∀ n1 n2 : ℕ, ∀ S : St R, ∀ db : List ℕ → ℤ, PI k none S → Num k S → Debt k S db →
      (cover S).card ≤ n1 → ∑ l ∈ S.act, (NN k * l.length - S.W l) ≤ n2 →
      ∃ S' : St R, Same S S' ∧ ((S'.act = ∅ ∧ Dn S') ∨ (PI k none S' ∧ Num k S' ∧ Settled k S' ∧
        ∀ B, Led k S B (∑ l ∈ S.act, db l) → Led k S' B 0)) := by
  have hNk := NN_pos hk1
  intro n1
  induction n1 with
  | zero =>
    intro n2 S db h hn hdb hcov _
    exfalso
    have hcard : 0 < Fintype.card R := by omega
    obtain ⟨i⟩ := Fintype.card_pos_iff.1 hcard
    have : S.tgt i ∈ cover S := by
      classical
      refine Finset.mem_filter.2 ⟨?_, _, h.ta i, List.suffix_rfl⟩
      rcases h.ok _ (h.ta i) with g | ⟨j, b, hb, hb', hj⟩
      · exact Finset.mem_union_left _ g
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, hb',
          Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, hb.symm⟩⟩)
    have := Finset.card_pos.2 ⟨_, this⟩
    omega
  | succ n1 ih1 =>
    intro n2
    induction n2 with
    | zero =>
      -- no partial leaf: same argument as in the step, without the first case
      intro S db h hn hdb hcov hdef
      exact settle_full hk1 hk ih1 h hn hdb hcov (fun l hl hW _ => by
        have h1 := Finset.single_le_sum (f := fun l : List ℕ => NN k * l.length - S.W l)
          (fun l hl => by have := h.up l hl (by simp); omega) hl
        push_cast at hdef; omega)
    | succ n2 ih2 =>
      intro S db h hn hdb hcov hdef
      by_cases hp : ∃ l ∈ S.act, S.W l < NN k * l.length ∧ 2 ≤ cnt S.tgt l
      · obtain ⟨l, hl, hW, hc⟩ := hp
        have hl0 : l ≠ [] := by
          rintro rfl; have := h.root hl; simp at hW; omega
        obtain ⟨S1, m, e2, e3, e4, e5, e6, e7, e8⟩ := elong_one hk1 hk h hn hl hc hl0
          (le_refl 1) (fun q hq' hne => by have := (h.low' hk1 hl hq' hne).2.2; omega)
          (Or.inr (by omega))
        have hW1 : S1.W l = S.W l + 1 := by rw [e3]; simp [upW]
        have hW2 : ∀ a, a ≠ l → S1.W a = S.W a := fun a ha => by rw [e3]; simp [upW, ha]
        obtain ⟨S', m', r⟩ := ih2 S1 db e4 e5 (fun a ha => by
            rw [e2] at ha
            obtain ⟨a1, a2⟩ := hdb a ha
            refine ⟨a1, ?_⟩
            rw [m.chl_eq, m.2.2.1]
            by_cases e : a = l
            · subst e
              rcases a2 with a2 | a2 | a2
              · exact Or.inl a2
              · exact Or.inr (Or.inl ⟨a2.1, a2.2.1, by rw [hW1]; have := a2.2.2; omega⟩)
              · exact absurd a2.2.2.1 (by omega)
            · have a3 := e6 a e
              rcases a2 with a2 | a2 | ⟨b1, b2, b3, b4⟩
              · exact Or.inl a2
              · exact Or.inr (Or.inl (by rw [hW2 a e]; exact a2))
              · refine Or.inr (Or.inr ⟨b1, by omega, by rw [hW2 a e]; exact b3, b4.trans ?_⟩)
                exact mul_le_mul_of_nonneg_left a3 (by omega))
          (by
            have : cover S1 = cover S := by
              unfold cover; rw [m.2.1, m.2.2.1, m.2.2.2, e2]
            rw [this]; exact hcov)
          (by
            rw [e2, ← Finset.add_sum_erase _ _ hl]
            rw [← Finset.add_sum_erase _ _ hl] at hdef
            rw [Finset.sum_congr rfl fun a ha => by rw [hW2 a (Finset.ne_of_mem_erase ha)], hW1]
            push_cast at hdef ⊢; omega)
        refine ⟨S', m.trans m', r.imp id fun ⟨r1, r2, r3, r4⟩ => ⟨r1, r2, r3, fun B hB => r4 B ?_⟩⟩
        rw [e2]
        refine e8 B _ _ ?_ hB
        rw [sub_self]; nlinarith
      · push Not at hp
        exact settle_full hk1 hk ih1 h hn hdb hcov (fun l hl hW hc => by
          have := hp l hl hW; omega)
where
  /-- The settling when every leaf with two robots has full depth. -/
  settle_full {k : ℤ} (hk1 : 1 ≤ k) (hk : (Fintype.card R : ℤ) = k) {n1 : ℕ}
      (ih1 : ∀ n2 : ℕ, ∀ S : St R, ∀ db : List ℕ → ℤ, PI k none S → Num k S → Debt k S db →
        (cover S).card ≤ n1 → ∑ l ∈ S.act, (NN k * l.length - S.W l) ≤ n2 →
        ∃ S' : St R, Same S S' ∧ ((S'.act = ∅ ∧ Dn S') ∨ (PI k none S' ∧ Num k S' ∧
          Settled k S' ∧ ∀ B, Led k S B (∑ l ∈ S.act, db l) → Led k S' B 0)))
      {S : St R} {db : List ℕ → ℤ} (h : PI k none S) (hn : Num k S) (hdb : Debt k S db)
      (hcov : (cover S).card ≤ n1 + 1)
      (hfull : ∀ l ∈ S.act, S.W l < NN k * l.length → 2 ≤ cnt S.tgt l → False) :
      ∃ S' : St R, Same S S' ∧ ((S'.act = ∅ ∧ Dn S') ∨ (PI k none S' ∧ Num k S' ∧ Settled k S' ∧
        ∀ B, Led k S B (∑ l ∈ S.act, db l) → Led k S' B 0)) := by
    have hNk := NN_pos hk1
    by_cases ht : ∃ l ∈ S.act, l ∈ S.rep ∧ ((chl S l).card : ℤ) < cnt S.tgt l
    · obtain ⟨l, hl, hr, hc⟩ := ht
      have hful : 2 ≤ cnt S.tgt l → S.W l = NN k * l.length := fun h2 =>
        le_antisymm (h.up l hl (by simp)) (not_lt.1 fun hW => hfull l hl hW h2)
      -- transport of the debt to the leaves that are left
      have htr : ∀ S1 : St R, Same S S1 → (∀ q ∈ S.act.erase l, S1.W q = S.W q ∧
          cnt S.tgt q ≤ cnt S1.tgt q) → ∀ q ∈ S.act.erase l, 0 ≤ db q ∧ (db q = 0 ∨
          (q ∈ S1.rep ∧ chl S1 q = ∅ ∧ db q ≤ 2 * (S1.W q - NN k * (q.length - 1))) ∨
          (q ∈ S1.rep ∧ ((chl S1 q).card : ℤ) < cnt S1.tgt q ∧ NN k * q.length ≤ S1.W q ∧
            db q ≤ 2 * NN k * cnt S1.tgt q)) := by
        intro S1 m hq q hqe
        obtain ⟨a1, a2⟩ := hdb q (Finset.mem_of_mem_erase hqe)
        obtain ⟨a3, a4⟩ := hq q hqe
        refine ⟨a1, ?_⟩
        rw [m.chl_eq, m.2.2.1, a3]
        rcases a2 with a2 | a2 | ⟨b1, b2, b3, b4⟩
        · exact Or.inl a2
        · exact Or.inr (Or.inl a2)
        · exact Or.inr (Or.inr ⟨b1, by omega, b3,
            b4.trans (mul_le_mul_of_nonneg_left a4 (by omega))⟩)
      rcases (chl S l).eq_empty_or_nonempty with hch | hch
      · -- a finished leaf
        by_cases hq0 : ∃ q0 ∈ S.act, q0 ≠ l
        · obtain ⟨q0, hq0, hql⟩ := hq0
          have hl0 := (h.low' hk1 hl hq0 hql.symm).1
          have hlow := (h.low l hl hl0)
          obtain ⟨S1, m, f2, f3, f4, f5, f6⟩ : ∃ S1 : St R, Same S S1 ∧ S1.act = S.act.erase l ∧
              PI k none S1 ∧ Num k S1 ∧
              (∀ q ∈ S1.act, S1.W q = S.W q ∧ cnt S.tgt q ≤ cnt S1.tgt q) ∧
              ∀ B D : ℤ, Led k S B (D + db l) → Led k S1 B D := by
            rcases le_or_gt 2 (cnt S.tgt l) with h2 | h2
            · -- first a long elongation, that pays the debt
              have hWl := hful h2
              have e24 : 24 * k * (24 * k) = NN k := by unfold NN; ring
              obtain ⟨S1, m, e2, e3, e4, e5, e6, e7, e8⟩ := elong_one hk1 hk (h.weaken l) hn hl h2
                hl0 (δ := 24 * k) (by omega) (fun q hq' hne => by
                  have := (h.low' hk1 hl hq' hne).2.1
                  have e2 : NN k * ((l.length : ℤ) - 1) = NN k * l.length - NN k := by ring
                  rw [e24]; omega) (Or.inl rfl)
              have hW1 : S1.W l = S.W l + 24 * k := by rw [e3]; simp [upW]
              have hW2 : ∀ a, a ≠ l → S1.W a = S.W a := fun a ha => by rw [e3]; simp [upW, ha]
              obtain ⟨S2, m', f2, f3, f4, f5, f6⟩ := evac hk1 hk
                (2 * S1.W q0 - S1.W l + 1).toNat S1 e4 e5
                (e2 ▸ hl) (m.2.2.1 ▸ hr) (by rw [m.chl_eq]; exact hch) (e2 ▸ hq0) hql
                (fun _ => by omega) (Int.self_le_toNat _)
              refine ⟨S2, m.trans m', by rw [f2, e2], f3, f4, fun q hq => ?_, fun B D hB => ?_⟩
              · have hqne : q ≠ l := by rw [f2] at hq; exact Finset.ne_of_mem_erase hq
                obtain ⟨a1, a2⟩ := f5 q hq
                exact ⟨a1.trans (hW2 q hqne), (e6 q hqne).trans a2⟩
              · refine f6 B D (Led.mono (e8 B _ D ?_ hB) ?_)
                · have e48 : 48 * k * (24 * k) = 2 * NN k := by unfold NN; ring
                  rw [e48]
                  rcases (hdb l hl).2 with a | ⟨_, _, a⟩ | ⟨_, _, _, a⟩
                  · rw [a]; nlinarith
                  · have e2 : NN k * ((l.length : ℤ) - 1) = NN k * l.length - NN k := by ring
                    nlinarith
                  · linarith
                · rw [hW1]; omega
            · obtain ⟨S2, m', f2, f3, f4, f5, f6⟩ := evac hk1 hk
                (2 * S.W q0 - S.W l + 1).toNat S (h.weaken l) hn hl hr hch hq0 hql
                (fun h3 => by omega) (Int.self_le_toNat _)
              refine ⟨S2, m', f2, f3, f4, f5, fun B D hB => f6 B D (hB.mono ?_)⟩
              have h1 : cnt S.tgt l = 1 := by have := h.ac l hl; omega
              rcases (hdb l hl).2 with a | ⟨_, _, a⟩ | ⟨_, _, a', a⟩
              · rw [a]; omega
              · omega
              · rw [h1] at a
                have e2 : NN k * ((l.length : ℤ) - 1) = NN k * l.length - NN k := by ring
                omega
          obtain ⟨S', m', r⟩ := ih1 _ S1 db f3 f4 (fun q hq => by
              have hq' : q ∈ S.act.erase l := f2 ▸ hq
              exact htr S1 m (fun q hq => f5 q (by rw [f2]; exact hq)) q hq')
            (Nat.lt_succ_iff.1 (lt_of_lt_of_le (cover_lt h m hl
              (fun a ⟨l', hl', hs⟩ => ⟨l', Finset.mem_of_mem_erase (f2 ▸ hl'), hs⟩)
              (fun ⟨l', hl', hs⟩ => by
                rw [f2] at hl'
                exact Finset.ne_of_mem_erase hl' (h.an l' (Finset.mem_of_mem_erase hl') l hl hs)))
              hcov)) (Int.self_le_toNat _)
          refine ⟨S', m.trans m', r.imp id fun ⟨r1, r2, r3, r4⟩ =>
            ⟨r1, r2, r3, fun B hB => r4 B (f6 B _ ?_)⟩⟩
          rw [f2, add_comm, Finset.add_sum_erase _ _ hl]; exact hB
        · -- the last leaf is finished: everything is explored
          push Not at hq0
          refine ⟨{ S with act := ∅ }, ⟨rfl, rfl, rfl, rfl⟩, Or.inl ⟨rfl, fun a ha => ?_⟩⟩
          have h1 : a ∈ S.rep := by
            by_contra har
            obtain ⟨l', hl', hs⟩ := h.j5a a ha har
            rw [hq0 l' hl'] at hs
            exact h.no_opn hr hch hs ⟨ha, Or.inl har⟩
          refine ⟨h1, fun j hj => ?_⟩
          by_contra hd
          obtain ⟨l', hl', hs⟩ := h.j5b a h1 j hj hd
          rw [hq0 l' hl'] at hs
          rcases List.suffix_cons_iff.1 hs with g | g
          · exact hd (g ▸ h.rd hr)
          · exact h.no_opn hr hch g ⟨ha, Or.inr ⟨j, hj, hd⟩⟩
      · -- a fork
        have hcp : 0 < (chl S l).card := Finset.card_pos.2 hch
        have h2 : 2 ≤ cnt S.tgt l := by omega
        obtain ⟨S1, m, f2, f3, f4, f5, f6⟩ := fork hk1 hk h hn hl hr hch hc (hful h2)
        have hdis : ∀ c ∈ (chl S l).image (· :: l), c ∉ S.act := by
          intro c hc hca
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hc
          have := h.an l hl _ hca (List.suffix_cons j l)
          exact absurd (congrArg List.length this) (by simp)
        obtain ⟨S', m', r⟩ := ih1 _ S1 (fun q => if q ∈ S.act.erase l then db q else 0) f3 f4
          (fun q hq => by
            by_cases hqe : q ∈ S.act.erase l
            · simp only [hqe, ite_true]; exact htr S1 m f5 q hqe
            · simp only [hqe, ite_false]; exact ⟨le_rfl, Or.inl trivial⟩)
          (Nat.lt_succ_iff.1 (lt_of_lt_of_le (cover_lt h m hl
            (fun a ⟨l', hl', hs⟩ => by
              rw [f2] at hl'
              rcases Finset.mem_union.1 hl' with g | g
              · exact ⟨l', Finset.mem_of_mem_erase g, hs⟩
              · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 g
                exact ⟨l, hl, (List.suffix_cons j l).trans hs⟩)
            (fun ⟨l', hl', hs⟩ => by
              rw [f2] at hl'
              rcases Finset.mem_union.1 hl' with g | g
              · exact Finset.ne_of_mem_erase g (h.an l' (Finset.mem_of_mem_erase g) l hl hs)
              · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 g
                exact not_child_suffix j l hs))
            hcov)) (Int.self_le_toNat _)
        refine ⟨S', m.trans m', r.imp id fun ⟨r1, r2, r3, r4⟩ =>
          ⟨r1, r2, r3, fun B hB => r4 B (f6 B _ _ ?_ hB)⟩⟩
        have e1 : ∑ q ∈ S1.act, (if q ∈ S.act.erase l then db q else 0)
            = ∑ q ∈ S.act.erase l, db q := by
          rw [f2, Finset.sum_union (Finset.disjoint_left.2 fun a ha hc =>
            hdis a hc (Finset.mem_of_mem_erase ha))]
          rw [Finset.sum_congr rfl fun q hq => ite_eq_left hq, Finset.sum_eq_zero (s := Finset.image _ _),
            add_zero]
          intro q hq
          exact ite_eq_right fun hqe => hdis q hq (Finset.mem_of_mem_erase hqe)
        rw [e1, ← Finset.add_sum_erase _ _ hl]
        rcases (hdb l hl).2 with a | ⟨_, a, _⟩ | ⟨_, _, _, a⟩
        · rw [a]; nlinarith
        · rw [a] at hcp; simp at hcp
        · linarith
    · -- settled
      push Not at ht
      refine ⟨S, ⟨rfl, rfl, rfl, rfl⟩, Or.inr ⟨h, hn, fun l hl => ⟨fun hW => ?_, ht l hl⟩,
        fun B hB => hB.mono (le_of_eq (Finset.sum_eq_zero fun l hl => ?_))⟩⟩
      · by_contra hcon
        exact hfull l hl hW (by omega)
      · rcases (hdb l hl).2 with a | ⟨a1, a2, _⟩ | ⟨a1, a2, _⟩
        · exact a
        · have := ht l hl a1
          have := h.ac l hl
          rw [a2] at *; simp at *; omega
        · have := ht l hl a1; omega

end Settle

/-! ## Part III: the synchronous round -/

section Round

variable {R : Type} [Fintype R] [LinearOrder R]

/-- The undiscovered children of `a`, when `a` has `o` children. -/
def fr (S : St R) (a : List ℕ) (o : ℕ) : List ℕ :=
  (List.range o).filter fun j => decide ((j :: a) ∉ S.disc)

/-- The rank of a robot among the robots of its node. -/
def rk (S : St R) (i : R) : ℕ := (Finset.univ.filter fun j => S.pos j = S.pos i ∧ j < i).card

/-- **The move of a robot** on a node with `o` children: inside the subtree of its target it takes
an undiscovered child by rank, or goes up; outside it walks to its target. -/
def nx (S : St R) (i : R) (o : ℕ) : List ℕ :=
  if S.tgt i <:+ S.pos i then
    match (fr S (S.pos i) o)[rk S i]? with
    | some j => j :: S.pos i
    | none => (S.pos i).tail
  else if S.pos i <:+ S.tgt i then
    (S.tgt i).drop ((S.tgt i).length - (S.pos i).length - 1)
  else (S.pos i).tail

open Classical in
/-- The state after the moves, before the targets are settled again. -/
noncomputable def phys (S : St R) (o : R → ℕ) : St R where
  pos := fun i => nx S i (o i)
  tgt := S.tgt
  act := S.act
  W := S.W
  disc := S.disc ∪ Finset.univ.image fun i => nx S i (o i)
  rep := S.rep ∪ Finset.univ.image S.pos
  kc := fun a => if h : ∃ i, S.pos i = a then o h.choose else S.kc a

omit [Fintype R] [LinearOrder R] in
theorem mem_fr {S : St R} {a : List ℕ} {o j : ℕ} : j ∈ fr S a o ↔ j < o ∧ (j :: a) ∉ S.disc := by
  unfold fr; simp

omit [Fintype R] [LinearOrder R] in
theorem fr_nodup (S : St R) (a : List ℕ) (o : ℕ) : (fr S a o).Nodup :=
  List.nodup_range.filter _

theorem rk_inj {S : St R} {i i' : R} (hp : S.pos i = S.pos i') (h : rk S i = rk S i') :
    i = i' := by
  have key : ∀ a b : R, S.pos a = S.pos b → a < b → rk S a < rk S b := by
    intro a b hab hlt
    unfold rk
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun c hc => ?_, fun he => ?_⟩)
    · rw [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, hc.2.1.trans hab, hc.2.2.trans hlt⟩
    · have : a ∈ Finset.univ.filter fun j => S.pos j = S.pos b ∧ j < b := by simp [hab, hlt]
      rw [← he] at this
      exact absurd (Finset.mem_filter.1 this).2.2 (lt_irrefl _)
  rcases lt_trichotomy i i' with g | g | g
  · have := key i i' hp g; omega
  · exact g
  · have := key i' i hp.symm g; omega

/-- The five kinds of moves. -/
theorem nx_spec (S : St R) (i : R) (o : ℕ) :
    (∃ j, S.tgt i <:+ S.pos i ∧ (fr S (S.pos i) o)[rk S i]? = some j ∧
      nx S i o = j :: S.pos i) ∨
    (S.tgt i <:+ S.pos i ∧ (fr S (S.pos i) o).length ≤ rk S i ∧ nx S i o = (S.pos i).tail) ∨
    (∃ j, ¬ S.tgt i <:+ S.pos i ∧ S.pos i <:+ S.tgt i ∧ nx S i o = j :: S.pos i ∧
      (j :: S.pos i) <:+ S.tgt i) ∨
    (¬ S.tgt i <:+ S.pos i ∧ ¬ S.pos i <:+ S.tgt i ∧ nx S i o = (S.pos i).tail) := by
  unfold nx
  by_cases h1 : S.tgt i <:+ S.pos i
  · rw [ite_eq_left h1]
    cases hg : (fr S (S.pos i) o)[rk S i]? with
    | some j => exact Or.inl ⟨j, h1, rfl, rfl⟩
    | none => exact Or.inr (Or.inl ⟨h1, List.getElem?_eq_none_iff.1 hg, rfl⟩)
  · rw [ite_eq_right h1]
    by_cases h2 : S.pos i <:+ S.tgt i
    · rw [ite_eq_left h2]
      obtain ⟨j, hj⟩ := child_of_suffix h2 (fun e => h1 (e ▸ List.suffix_rfl))
      refine Or.inr (Or.inr (Or.inl ⟨j, h1, h2, ?_, hj⟩))
      have hd := List.drop_suffix ((S.tgt i).length - (S.pos i).length - 1) (S.tgt i)
      have hl := hj.length_le
      simp only [List.length_cons] at hl
      have hlen : ((S.tgt i).drop ((S.tgt i).length - (S.pos i).length - 1)).length
          = (j :: S.pos i).length := by
        rw [List.length_drop, List.length_cons]; omega
      rcases suffix_total hd hj with g | g
      · exact g.eq_of_length hlen
      · exact (g.eq_of_length hlen.symm).symm
    · rw [ite_eq_right h2]
      exact Or.inr (Or.inr (Or.inr ⟨h1, h2, rfl⟩))

/-- The known numbers of children are the true ones. -/
def Kn (ch : List ℕ → ℕ) (S : St R) : Prop := ∀ a ∈ S.rep, S.kc a = ch a

omit [Fintype R] [LinearOrder R] in
theorem kc_phys_pos [Fintype R] [LinearOrder R] {S : St R} {ch : List ℕ → ℕ} (i : R) :
    (phys S fun i => ch (S.pos i)).kc (S.pos i) = ch (S.pos i) := by
  have h : ∃ i', S.pos i' = S.pos i := ⟨i, rfl⟩
  show (if h : ∃ i', S.pos i' = S.pos i then _ else _) = _
  rw [dite_eq_left h]
  show ch (S.pos h.choose) = _
  rw [h.choose_spec]

theorem kn_phys {S : St R} {ch : List ℕ → ℕ} (hK : Kn ch S) :
    Kn ch (phys S fun i => ch (S.pos i)) := by
  intro a ha
  by_cases h : ∃ i, S.pos i = a
  · obtain ⟨i, rfl⟩ := h; exact kc_phys_pos i
  · show (if h : ∃ i', S.pos i' = a then _ else _) = _
    rw [dite_eq_right h]
    rcases Finset.mem_union.1 ha with g | g
    · exact hK a g
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.1 g
      exact absurd ⟨i, hi⟩ h

theorem mem_disc' {S : St R} {o : R → ℕ} {a : List ℕ} :
    a ∈ (phys S o).disc ↔ a ∈ S.disc ∨ ∃ i, nx S i (o i) = a := by
  show a ∈ S.disc ∪ _ ↔ _
  simp

theorem mem_rep' {S : St R} {o : R → ℕ} {a : List ℕ} :
    a ∈ (phys S o).rep ↔ a ∈ S.rep ∨ ∃ i, S.pos i = a := by
  show a ∈ S.rep ∪ _ ↔ _
  simp

theorem cnt_uniq {tgt : R → List ℕ} {l : List ℕ} (h : cnt tgt l ≤ 1) {i i' : R} (h1 : tgt i = l)
    (h2 : tgt i' = l) : i = i' := by
  by_contra hne
  rw [cnt_eq_card] at h
  have : 1 < (Finset.univ.filter fun i => tgt i = l).card :=
    Finset.one_lt_card.2 ⟨i, by simp [h1], i', by simp [h2], hne⟩
  omega

/-- The rank is below the number of robots of the target. -/
theorem rk_lt_cnt {k : ℤ} {S : St R} (h : PI k none S) {i : R} (hs : S.pos i = S.tgt i) :
    (rk S i : ℤ) + 1 ≤ cnt S.tgt (S.tgt i) := by
  rw [cnt_eq_card]
  have : (Finset.univ.filter fun j => S.pos j = S.pos i ∧ j < i).card
      < (Finset.univ.filter fun j => S.tgt j = S.tgt i).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun c hc => ?_, fun he => ?_⟩)
    · rw [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, h.j1 c _ (h.ta i) (by simp) (by rw [hc.2.1, hs])⟩
    · have : i ∈ Finset.univ.filter fun j => S.tgt j = S.tgt i := by simp
      rw [← he] at this
      exact absurd (Finset.mem_filter.1 this).2.2 (lt_irrefl _)
  unfold rk; omega

/-- A robot on a reported target always finds an undiscovered child. -/
theorem not_stuck {k : ℤ} {S : St R} (h : PI k none S) (hst : Settled k S) {i : R}
    (hs : S.pos i = S.tgt i) (hr : S.tgt i ∈ S.rep) :
    rk S i < (fr S (S.pos i) (S.kc (S.pos i))).length := by
  classical
  set l := S.tgt i with hl
  rw [hs]
  have hlA : l ∈ S.act := h.ta i
  have h2 := (hst l hlA).2 hr
  let U := (chl S l).filter fun j => (j :: l) ∉ S.disc
  let E := (chl S l).filter fun j => ¬ (j :: l) ∉ S.disc
  have hUE : U.card + E.card = (chl S l).card := Finset.card_filter_add_card_filter_not _
  have hU : U.card ≤ (fr S l (S.kc l)).length := by
    rw [← List.toFinset_card_of_nodup (fr_nodup S l _)]
    refine Finset.card_le_card fun j hj => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
    exact List.mem_toFinset.2 (mem_fr.2 ⟨(mem_chl.1 h1).1, h2⟩)
  have hex : ∀ j ∈ E, ∃ i', (j :: l) <:+ S.pos i' := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
    rcases (mem_chl.1 h1).2 with g | ⟨a, ha, ho⟩
    · exact absurd g h2
    · obtain ⟨i', hi'⟩ := h.j3 l hlA a ((List.suffix_cons j l).trans ha)
        (fun e => by rw [e] at ha; exact not_child_suffix j l ha) ho
      exact ⟨i', ha.trans hi'⟩
  have : Nonempty R := ⟨i⟩
  choose! f hf using hex
  let P := Finset.univ.filter fun j => S.pos j = l
  have hPE : P.card + E.card ≤ (Finset.univ.filter fun j => S.tgt j = l).card := by
    rw [← Finset.card_image_of_injOn (s := E) (f := f), ← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun c hc => ?_
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.1 hc with g | g
      · exact h.j1 c l hlA (by simp) (by rw [(Finset.mem_filter.1 g).2])
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 g
        exact h.j1 _ l hlA (by simp) ((List.suffix_cons j l).trans (hf j hj))
    · rw [Finset.disjoint_left]
      intro c hc hc'
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hc'
      have := hf j hj
      rw [(Finset.mem_filter.1 hc).2] at this
      exact not_child_suffix j l this
    · intro j hj j' hj' e
      have h1 := hf j hj
      have h2 := hf j' hj'
      rw [← e] at h2
      exact child_inj h1 h2
  have hrk : rk S i < P.card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun c hc => ?_, fun he => ?_⟩)
    · rw [Finset.mem_filter] at hc
      exact Finset.mem_filter.2 ⟨hc.1, hc.2.1.trans hs⟩
    · have : i ∈ P := Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩
      rw [← he] at this
      exact absurd (Finset.mem_filter.1 this).2.2 (lt_irrefl _)
  rw [cnt_eq_card] at h2
  omega

/-- The facts on a stuck robot: its target was not reported, and it has fewer children than
robots. -/
theorem stuck_facts {k : ℤ} {S : St R} {ch : List ℕ → ℕ} (h : PI k none S) (hst : Settled k S)
    (hK : Kn ch S) {i : R} (hs : S.pos i = S.tgt i)
    (hf : (fr S (S.pos i) (ch (S.pos i))).length ≤ rk S i) :
    S.tgt i ∉ S.rep ∧ ((chl (phys S fun i => ch (S.pos i)) (S.tgt i)).card : ℤ)
      < cnt S.tgt (S.tgt i) := by
  have hr : S.tgt i ∉ S.rep := by
    intro hr
    have := not_stuck h hst hs hr
    rw [hs, hK _ hr, ← hs] at this
    omega
  refine ⟨hr, ?_⟩
  have h1 := rk_lt_cnt h hs
  have h2 : fr S (S.pos i) (ch (S.pos i)) = List.range (ch (S.pos i)) := by
    unfold fr
    rw [List.filter_eq_self]
    intro j _
    simp only [decide_eq_true_eq]
    intro hd
    exact hr (hs ▸ (h.dt j _ hd).1)
  rw [h2, List.length_range] at hf
  have h3 : (chl (phys S fun i => ch (S.pos i)) (S.tgt i)).card ≤ ch (S.pos i) := by
    rw [← hs, ← kc_phys_pos (S := S) (ch := ch) i]
    conv_rhs => rw [← Finset.card_range ((phys S fun i => ch (S.pos i)).kc (S.pos i))]
    exact Finset.card_le_card fun j hj => Finset.mem_range.2 (mem_chl.1 hj).1
  omega

/-- The invariants survive the moves. -/
theorem pi_phys {k : ℤ} {S : St R} {ch : List ℕ → ℕ} (h : PI k none S) (hst : Settled k S)
    (hK : Kn ch S) : PI k none (phys S fun i => ch (S.pos i)) := by
  set S' := phys S fun i => ch (S.pos i) with hS'
  have hK' : Kn ch S' := kn_phys hK
  have hkc : ∀ a ∈ S.rep, S'.kc a = S.kc a := fun a ha =>
    (hK' a (mem_rep'.2 (Or.inl ha))).trans (hK a ha).symm
  have htail : ∀ i, (S.pos i).tail ∈ S.disc := fun i => h.disc_suffix (h.pd i) (List.tail_suffix _)
  -- a suffix of a target that is not discovered is the target
  have hund : ∀ i, ∀ b, b <:+ S.tgt i → b ∉ S.disc → b = S.tgt i := by
    intro i b hb hd
    rcases h.ok _ (h.ta i) with g | ⟨j, c, hc, hc', _⟩
    · exact absurd (h.disc_suffix g hb) hd
    · rw [hc] at hb ⊢
      rcases List.suffix_cons_iff.1 hb with e | e
      · exact e
      · exact absurd (h.disc_suffix (h.rd hc') e) hd
  have hnewdt : ∀ i j, (j :: S.pos i) = nx S i (ch (S.pos i)) → j < ch (S.pos i) := by
    intro i j hj
    rcases nx_spec S i (ch (S.pos i)) with ⟨j', _, g, e⟩ | ⟨_, _, e⟩ | ⟨j', _, _, e, g⟩ | ⟨_, _, e⟩
    · rw [e] at hj
      rw [(List.cons.inj hj).1]
      exact (mem_fr.1 (List.mem_of_getElem? g)).1
    · rw [e] at hj
      have := congrArg List.length hj; simp at this; omega
    · rw [e] at hj
      rw [(List.cons.inj hj).1]
      by_cases hd : (j' :: S.pos i) ∈ S.disc
      · obtain ⟨g1, g2⟩ := h.dt _ _ hd
        rwa [hK _ g1] at g2
      · have e1 := hund i _ g hd
        rcases h.ok _ (h.ta i) with q | ⟨j2, c, hc, hc', hj2⟩
        · exact absurd (e1 ▸ q) hd
        · rw [hc] at e1
          obtain ⟨e2, e3⟩ := List.cons.inj e1
          rw [e2, e3, ← hK _ hc']; exact hj2
    · rw [e] at hj
      have := congrArg List.length hj; simp at this; omega
  have j1' : ∀ i, ∀ l ∈ S.act, l <:+ nx S i (ch (S.pos i)) → S.tgt i = l := by
    intro i l hl hs
    rcases nx_spec S i (ch (S.pos i)) with ⟨j', g, _, e⟩ | ⟨_, _, e⟩ | ⟨j', _, _, e, g⟩ | ⟨_, _, e⟩
    · rw [e] at hs
      rcases suffix_total (g.trans (List.suffix_cons j' _)) hs with q | q
      · exact h.an _ (h.ta i) l hl q
      · exact (h.an l hl _ (h.ta i) q).symm
    · rw [e] at hs; exact h.j1 i l hl (by simp) (hs.trans (List.tail_suffix _))
    · rw [e] at hs; exact (h.an l hl _ (h.ta i) (hs.trans g)).symm
    · rw [e] at hs; exact h.j1 i l hl (by simp) (hs.trans (List.tail_suffix _))
  exact
    { dt := fun j a hd => by
        rcases mem_disc'.1 hd with g | ⟨i, hi⟩
        · obtain ⟨g1, g2⟩ := h.dt j a g
          exact ⟨mem_rep'.2 (Or.inl g1), by rw [hkc a g1]; exact g2⟩
        · by_cases hd' : (j :: a) ∈ S.disc
          · obtain ⟨g1, g2⟩ := h.dt j a hd'
            exact ⟨mem_rep'.2 (Or.inl g1), by rw [hkc a g1]; exact g2⟩
          · have hpa : S.pos i = a := by
              rcases nx_spec S i (ch (S.pos i)) with ⟨j', _, _, e⟩ | ⟨_, _, e⟩ | ⟨j', _, _, e, _⟩ |
                ⟨_, _, e⟩
              · rw [e] at hi; exact (List.cons.inj hi).2
              · rw [e] at hi; exact absurd (hi ▸ htail i) hd'
              · rw [e] at hi; exact (List.cons.inj hi).2
              · rw [e] at hi; exact absurd (hi ▸ htail i) hd'
            subst hpa
            refine ⟨mem_rep'.2 (Or.inr ⟨i, rfl⟩), ?_⟩
            rw [hS', kc_phys_pos]; exact hnewdt i j hi.symm
      rd := fun a ha => by
        rcases mem_rep'.1 ha with g | ⟨i, rfl⟩
        · exact mem_disc'.2 (Or.inl (h.rd g))
        · exact mem_disc'.2 (Or.inl (h.pd i))
      rt := mem_rep'.2 (Or.inl h.rt)
      pd := fun i => mem_disc'.2 (Or.inr ⟨i, rfl⟩)
      an := h.an
      ta := h.ta
      ac := h.ac
      ok := fun a ha => by
        rcases h.ok a ha with g | ⟨j, b, e, hb, hj⟩
        · exact Or.inl (mem_disc'.2 (Or.inl g))
        · exact Or.inr ⟨j, b, e, mem_rep'.2 (Or.inl hb), by rw [hkc b hb]; exact hj⟩
      j1 := fun i l hl _ hs => j1' i l hl hs
      j2 := fun l hl j i i' h1 h2 => by
        have key : ∀ i, (j :: l) <:+ nx S i (ch (S.pos i)) → (j :: l) <:+ S.pos i ∨
            (S.pos i = l ∧ (fr S l (ch l))[rk S i]? = some j) := by
          intro i hs
          have ht := j1' i l hl ((List.suffix_cons j l).trans hs)
          rcases nx_spec S i (ch (S.pos i)) with ⟨j', _, g, e⟩ | ⟨_, _, e⟩ | ⟨j', _, _, e, g⟩ |
            ⟨_, _, e⟩
          · rw [e] at hs
            rcases List.suffix_cons_iff.1 hs with q | q
            · obtain ⟨q1, q2⟩ := List.cons.inj q
              right; rw [← q2] at g; rw [q1]; exact ⟨q2.symm, g⟩
            · exact Or.inl q
          · rw [e] at hs; exact Or.inl (hs.trans (List.tail_suffix _))
          · rw [e] at hs
            have := hs.trans g
            rw [ht] at this; exact absurd this (not_child_suffix j l)
          · rw [e] at hs; exact Or.inl (hs.trans (List.tail_suffix _))
        have hno : ∀ i i', (j :: l) <:+ S.pos i → (fr S l (ch l))[rk S i']? = some j → False :=
          fun i i' q1 q2 =>
            (mem_fr.1 (List.mem_of_getElem? q2)).2 (h.disc_suffix (h.pd i) q1)
        rcases key i h1 with a1 | ⟨a1, a2⟩ <;> rcases key i' h2 with b1 | ⟨b1, b2⟩
        · exact h.j2 l hl j i i' a1 b1
        · exact (hno i i' a1 b2).elim
        · exact (hno i' i b1 a2).elim
        · refine rk_inj (a1.trans b1.symm) ?_
          have hlt := (List.getElem?_eq_some_iff.1 a2).1
          exact ((fr_nodup S l (ch l)).getElem?_inj hlt).1 (a2.trans b2.symm)
      j3 := fun l hl a h1 h2 h3 => by
        by_cases ha : a ∈ S.disc
        · have ho : Opn S a := by
            refine ⟨ha, ?_⟩
            by_cases har : a ∈ S.rep
            · right
              rcases h3.2 with g | ⟨j, hj, g⟩
              · exact absurd (mem_rep'.2 (Or.inl har)) g
              · exact ⟨j, by rw [← hkc a har]; exact hj, fun q => g (mem_disc'.2 (Or.inl q))⟩
            · exact Or.inl har
          obtain ⟨i, hi⟩ := h.j3 l hl a h1 h2 ho
          have ht := h.j1 i l hl (by simp) (h1.trans hi)
          have hin : S.tgt i <:+ S.pos i := by rw [ht]; exact h1.trans hi
          refine ⟨i, ?_⟩
          show a <:+ nx S i (ch (S.pos i))
          rcases nx_spec S i (ch (S.pos i)) with ⟨j', _, g, e⟩ | ⟨_, hf, e⟩ | ⟨j', g, _⟩ | ⟨g, _⟩
          · rw [e]; exact hi.trans (List.suffix_cons j' _)
          · rw [e]
            by_cases hap : a = S.pos i
            · exfalso
              obtain ⟨j, hj⟩ := child_of_suffix h1 h2
              have hrk : rk S i = 0 := by
                unfold rk
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                rintro c - ⟨c1, c2⟩
                have := h.j2 l hl j c i (by rw [c1, ← hap]; exact hj) (by rw [← hap]; exact hj)
                rw [this] at c2; exact lt_irrefl _ c2
              rw [hrk, Nat.le_zero, List.length_eq_zero_iff] at hf
              rcases h3.2 with g | ⟨j', hj', g⟩
              · exact g (mem_rep'.2 (Or.inr ⟨i, hap.symm⟩))
              · rw [hap, hS', kc_phys_pos] at hj'
                have : j' ∈ fr S (S.pos i) (ch (S.pos i)) :=
                  mem_fr.2 ⟨hj', fun q => g (mem_disc'.2 (Or.inl (hap ▸ q)))⟩
                rw [hf] at this; simp at this
            · cases hp : S.pos i with
              | nil => rw [hp] at hi hap; exact absurd (List.suffix_nil.1 hi) hap
              | cons x t =>
                rw [hp] at hi hap
                exact (List.suffix_cons_iff.1 hi).resolve_left hap
          · exact absurd hin g
          · exact absurd hin g
        · rcases mem_disc'.1 h3.1 with g | ⟨i, hi⟩
          · exact absurd g ha
          · exact ⟨i, by rw [← hi]; exact List.suffix_rfl⟩
      j5a := fun a ha har => by
        by_cases hd : a ∈ S.disc
        · exact h.j5a a hd fun q => har (mem_rep'.2 (Or.inl q))
        · rcases mem_disc'.1 ha with g | ⟨i, hi⟩
          · exact absurd g hd
          · refine ⟨S.tgt i, h.ta i, ?_⟩
            rcases nx_spec S i (ch (S.pos i)) with ⟨j', g, _, e⟩ | ⟨_, _, e⟩ | ⟨j', _, _, e, g⟩ |
              ⟨_, _, e⟩
            · rw [← hi, e]; exact g.trans (List.suffix_cons j' _)
            · rw [e] at hi; exact absurd (hi ▸ htail i) hd
            · rw [← e, hi] at g
              rw [hund i a g hd]
            · rw [e] at hi; exact absurd (hi ▸ htail i) hd
      j5b := fun a ha j hj hd => by
        by_cases har : a ∈ S.rep
        · exact h.j5b a har j (by rw [← hkc a har]; exact hj)
            fun q => hd (mem_disc'.2 (Or.inl q))
        · rcases mem_rep'.1 ha with g | ⟨i, rfl⟩
          · exact absurd g har
          · obtain ⟨l, hl, hs⟩ := h.j5a _ (h.pd i) har
            exact ⟨l, hl, hs.trans (List.suffix_cons j _)⟩
      low := h.low
      root := h.root
      up := h.up
      j4 := fun l hl _ hW i i' h1 h2 =>
        cnt_uniq ((hst l hl).1 hW) (j1' i l hl h1) (j1' i' l hl h2)
      j6 := fun l hl _ hd hW => by
        by_cases hd' : l ∈ S.disc
        · have hc := (hst l hl).1 hW
          rcases h.j6 l hl (by simp) hd' hW with ⟨i, hi⟩ | ⟨g1, g2⟩
          · have ht := h.j1 i l hl (by simp) hi
            have hin : S.tgt i <:+ S.pos i := by rw [ht]; exact hi
            by_cases hin' : l <:+ nx S i (ch (S.pos i))
            · exact Or.inl ⟨i, hin'⟩
            right
            rcases nx_spec S i (ch (S.pos i)) with ⟨j', _, _, e⟩ | ⟨_, hf, e⟩ | ⟨j', g, _⟩ | ⟨g, _⟩
            · exact absurd (by rw [e]; exact hi.trans (List.suffix_cons j' _)) hin'
            · have hpl : S.pos i = l := by
                by_contra hne
                apply hin'
                rw [e]
                cases hp : S.pos i with
                | nil => rw [hp] at hi hne; exact absurd (List.suffix_nil.1 hi).symm hne
                | cons x t =>
                  rw [hp] at hi hne
                  exact (List.suffix_cons_iff.1 hi).resolve_left (Ne.symm hne)
              have hs := (stuck_facts h hst hK (hpl.trans ht.symm) hf).2
              rw [ht] at hs
              refine ⟨mem_rep'.2 (Or.inr ⟨i, hpl⟩), Finset.card_eq_zero.1 ?_⟩
              rw [← hS'] at hs; omega
            · exact absurd hin g
            · exact absurd hin g
          · have := (hst l hl).2 g1
            have := h.ac l hl
            rw [g2] at *; simp at *; omega
        · rcases mem_disc'.1 hd with g | ⟨i, hi⟩
          · exact absurd g hd'
          · exact Or.inl ⟨i, by show l <:+ nx S i _; rw [hi]⟩ }

open Classical in
/-- The largest debt a leaf may carry. -/
noncomputable def db0 (k : ℤ) (S : St R) (l : List ℕ) : ℤ :=
  if l ∈ S.rep ∧ ((chl S l).card : ℤ) < cnt S.tgt l ∧ NN k * l.length ≤ S.W l then
    2 * NN k * cnt S.tgt l
  else if l ∈ S.rep ∧ chl S l = ∅ then 2 * (S.W l - NN k * (l.length - 1)) else 0

omit [LinearOrder R] in
theorem debt_db0 {k : ℤ} (hk1 : 1 ≤ k) {S : St R} (h : PI k none S) : Debt k S (db0 k S) := by
  intro l hl
  have hN := NN_pos hk1
  have hc := cnt_nonneg S.tgt l
  unfold db0
  split_ifs with h1 h2
  · exact ⟨mul_nonneg (by omega) hc, Or.inr (Or.inr ⟨h1.1, h1.2.1, h1.2.2, le_rfl⟩)⟩
  · refine ⟨?_, Or.inr (Or.inl ⟨h2.1, h2.2, le_rfl⟩)⟩
    by_cases h0 : l = []
    · subst h0; rw [h.root hl]; simp; omega
    · have := h.low l hl h0; omega
  · exact ⟨le_rfl, Or.inl rfl⟩

/-- **The ledger of a round**: a robot that does not discover a node comes nearer to its target,
except the robots stuck on a target that nobody had reported; these pay by the debt. -/
theorem led_phys {k : ℤ} (hk1 : 1 ≤ k) (hk : (Fintype.card R : ℤ) = k) {S : St R}
    {ch : List ℕ → ℕ} (h : PI k none S) (hst : Settled k S) (hK : Kn ch S) {B : ℤ}
    (hB : Led k S B 0) :
    Led k (phys S fun i => ch (S.pos i))
      (B + NN k * k - 2 * NN k * (((phys S fun i => ch (S.pos i)).disc.card : ℤ) - S.disc.card))
      (∑ l ∈ S.act, db0 k (phys S fun i => ch (S.pos i)) l) := by
  classical
  have hN := NN_pos hk1
  set S' := phys S fun i => ch (S.pos i) with hS'
  let nw : R → List ℕ := fun i => nx S i (ch (S.pos i))
  let Cr : R → Prop := fun i => nw i ∉ S.disc ∧
    (S.tgt i <:+ S.pos i ∨ S.W (S.tgt i) < NN k * (S.tgt i).length)
  let Sk : R → Prop := fun i => S.pos i = S.tgt i ∧
    (fr S (S.pos i) (ch (S.pos i))).length ≤ rk S i
  let ln : List ℕ → ℤ := fun l => S.W l - NN k * ((l.length : ℤ) - 1)
  have htail : ∀ i, (S.pos i).tail ∈ S.disc := fun i => h.disc_suffix (h.pd i) (List.tail_suffix _)
  have hund : ∀ i, ∀ b, b <:+ S.tgt i → b ∉ S.disc → b = S.tgt i := by
    intro i b hb hd
    rcases h.ok _ (h.ta i) with g | ⟨j, c, hc, hc', _⟩
    · exact absurd (h.disc_suffix g hb) hd
    · rw [hc] at hb ⊢
      rcases List.suffix_cons_iff.1 hb with e | e
      · exact e
      · exact absurd (h.disc_suffix (h.rd hc') e) hd
  -- the cost of one robot
  have hone : ∀ i, NN k + vd k S.W (nw i) (S.tgt i) ≤ vd k S.W (S.pos i) (S.tgt i)
      + (if Cr i then 2 * NN k else 0) + (if Sk i then 2 * ln (S.tgt i) else 0) := by
    intro i
    have hlA := h.ta i
    have hup := h.up _ hlA (by simp)
    have hc0 : 0 ≤ (if Cr i then 2 * NN k else 0) := by split_ifs <;> omega
    have hs0 : 0 ≤ (if Sk i then 2 * ln (S.tgt i) else 0) := by
      split_ifs with g
      · by_cases h0 : S.tgt i = []
        · show 0 ≤ 2 * (S.W (S.tgt i) - NN k * (((S.tgt i).length : ℤ) - 1))
          have := h.root (h0 ▸ hlA)
          rw [h0, this]; simp; omega
        · have := h.low _ hlA h0
          show 0 ≤ 2 * (S.W (S.tgt i) - NN k * (((S.tgt i).length : ℤ) - 1))
          omega
      · exact le_rfl
    have hc1 : Cr i → (if Cr i then 2 * NN k else 0) = 2 * NN k := fun q => ite_eq_left q
    have hs1 : Sk i → (if Sk i then 2 * ln (S.tgt i) else 0) = 2 * ln (S.tgt i) :=
      fun q => ite_eq_left q
    generalize (if Cr i then 2 * NN k else 0) = c at hc0 hc1 ⊢
    generalize (if Sk i then 2 * ln (S.tgt i) else 0) = s at hs0 hs1 ⊢
    rcases nx_spec S i (ch (S.pos i)) with ⟨j, g1, g2, e⟩ | ⟨g1, hf, e⟩ | ⟨j, g1, g2, e, g3⟩ |
      ⟨g1, g2, e⟩
    · -- a new node
      have hcr : Cr i := ⟨by
        show nx S i (ch (S.pos i)) ∉ S.disc
        rw [e]; exact (mem_fr.1 (List.mem_of_getElem? g2)).2, Or.inl g1⟩
      rw [hc1 hcr]
      show NN k + vd k S.W (nx S i (ch (S.pos i))) (S.tgt i) ≤ _
      rw [e]; unfold vd
      rw [cs_comm _ (S.tgt i), cs_comm _ (S.tgt i), cs_of_suffix g1,
        cs_of_suffix (g1.trans (List.suffix_cons j _)), min_eq_left hup, List.length_cons]
      push_cast
      have : NN k * ((S.pos i).length + 1 : ℤ) = NN k * (S.pos i).length + NN k := by ring
      omega
    · show NN k + vd k S.W (nx S i (ch (S.pos i))) (S.tgt i) ≤ _
      rw [e]
      by_cases hp : S.pos i = S.tgt i
      · -- stuck
        have hsk : Sk i := ⟨hp, hf⟩
        have hnr := (stuck_facts h hst hK hp hf).1
        rw [hs1 hsk]
        show _ ≤ _ + _ + 2 * (S.W (S.tgt i) - NN k * (((S.tgt i).length : ℤ) - 1))
        rw [hp]
        cases ht : S.tgt i with
        | nil => rw [ht] at hnr; exact absurd h.rt hnr
        | cons x t =>
          have hlow := h.low _ hlA (by rw [ht]; simp)
          rw [ht] at hlow hup
          unfold vd
          rw [cs_of_suffix List.suffix_rfl, List.tail_cons, cs_of_suffix (List.suffix_cons x t),
            min_eq_left hup]
          rw [List.length_cons] at *
          push_cast at *
          have e1 : NN k * ((t.length : ℤ) + 1) = NN k * t.length + NN k := by ring
          have e2 : NN k * ((t.length : ℤ) + 1 - 1) = NN k * t.length := by ring
          rw [e2] at hlow
          rw [min_eq_right (by omega), e1, e2]
          omega
      · -- up, inside
        cases hq : S.pos i with
        | nil => rw [hq] at g1 hp; exact absurd (List.suffix_nil.1 g1).symm hp
        | cons x t =>
          rw [hq] at g1 hp
          have g3 := (List.suffix_cons_iff.1 g1).resolve_left (Ne.symm hp)
          unfold vd
          rw [List.tail_cons, cs_comm _ (S.tgt i), cs_comm _ (S.tgt i), cs_of_suffix g1,
            cs_of_suffix g3, List.length_cons]
          push_cast
          have : NN k * ((t.length : ℤ) + 1) = NN k * t.length + NN k := by ring
          omega
    · -- down to the target
      have h0 : S.tgt i ≠ [] := fun h0 => g1 (h0 ▸ List.nil_suffix)
      have hlow := h.low _ hlA h0
      have hlen := g3.length_le
      rw [List.length_cons] at hlen
      have e1 : NN k * ((S.pos i).length + 1 : ℤ) = NN k * (S.pos i).length + NN k := by ring
      have hmul : NN k * ((S.pos i).length : ℤ) ≤ NN k * ((S.tgt i).length - 1) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      show NN k + vd k S.W (nx S i (ch (S.pos i))) (S.tgt i) ≤ _
      by_cases hfl : NN k * ((S.pos i).length + 1 : ℤ) ≤ S.W (S.tgt i)
      · rw [e]; unfold vd
        rw [cs_of_suffix g2, cs_of_suffix g3, List.length_cons]
        push_cast
        rw [min_eq_right hfl, min_eq_right (by omega)]
        omega
      · push Not at hfl
        have hlen2 : (S.tgt i).length = (S.pos i).length + 1 := by
          by_contra hne
          have : NN k * ((S.pos i).length + 1 : ℤ) ≤ NN k * ((S.tgt i).length - 1) :=
            mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        have hpart : S.W (S.tgt i) < NN k * (S.tgt i).length := by
          rw [hlen2]; push_cast; exact hfl
        have hnt : nx S i (ch (S.pos i)) = S.tgt i := by
          rw [e]; exact g3.eq_of_length (by rw [List.length_cons, hlen2])
        have hcr : Cr i := by
          refine ⟨fun hd => ?_, Or.inr hpart⟩
          have hd' : S.tgt i ∈ S.disc := by rw [← hnt]; exact hd
          have hc := (hst _ hlA).1 hpart
          rcases h.j6 _ hlA (by simp) hd' hpart with ⟨i', hi'⟩ | ⟨q1, q2⟩
          · have := cnt_uniq hc (h.j1 i' _ hlA (by simp) hi') rfl
            rw [this] at hi'; exact g1 hi'
          · have := (hst _ hlA).2 q1
            have := h.ac _ hlA
            rw [q2] at *; simp at *; omega
        rw [hc1 hcr, e]; unfold vd
        rw [cs_of_suffix g2, cs_of_suffix g3, List.length_cons]
        push_cast
        rw [min_eq_left hfl.le, min_eq_right (by omega)]
        omega
    · -- up, outside
      show NN k + vd k S.W (nx S i (ch (S.pos i))) (S.tgt i) ≤ _
      rw [e]
      cases hq : S.pos i with
      | nil => rw [hq] at g2; exact absurd List.nil_suffix g2
      | cons x t =>
        rw [hq] at g2
        unfold vd
        rw [List.tail_cons, cs_cons g2, List.length_cons]
        push_cast
        have : NN k * ((t.length : ℤ) + 1) = NN k * t.length + NN k := by ring
        omega
  -- the discoveries are distinct
  have hcr : ((Finset.univ.filter Cr).card : ℤ) ≤ (S'.disc.card : ℤ) - S.disc.card := by
    have hsub : S.disc ⊆ S'.disc := Finset.subset_union_left
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    have h2 : (Finset.univ.filter Cr).card ≤ (S'.disc \ S.disc).card := by
      refine Finset.card_le_card_of_injOn nw (fun i hi => ?_) (fun i hi i' hi' he => ?_)
      · have := (Finset.mem_filter.1 hi).2
        exact Finset.mem_sdiff.2 ⟨mem_disc'.2 (Or.inr ⟨i, rfl⟩), this.1⟩
      · have ci := (Finset.mem_filter.1 hi).2
        have ci' := (Finset.mem_filter.1 hi').2
        have key : ∀ i, Cr i → (∃ j, S.tgt i <:+ S.pos i ∧
            (fr S (S.pos i) (ch (S.pos i)))[rk S i]? = some j ∧ nw i = j :: S.pos i) ∨
            (nw i = S.tgt i ∧ S.W (S.tgt i) < NN k * (S.tgt i).length) := by
          intro i hi
          rcases nx_spec S i (ch (S.pos i)) with q | ⟨_, _, e⟩ | ⟨j, g1, _, e, g3⟩ | ⟨_, _, e⟩
          · exact Or.inl q
          · exact absurd (by show nx S i _ ∈ _; rw [e]; exact htail i) hi.1
          · right
            refine ⟨?_, hi.2.resolve_left g1⟩
            exact hund i _ (by show nx S i _ <:+ _; rw [e]; exact g3) hi.1
          · exact absurd (by show nx S i _ ∈ _; rw [e]; exact htail i) hi.1
        have hmix : ∀ i i' j, S.tgt i <:+ S.pos i → nw i = j :: S.pos i → nw i' = S.tgt i' →
            nw i = nw i' → False := by
          intro i i' j g1 g2 g3 g4
          have q : S.tgt i <:+ S.tgt i' := by
            rw [← g3, ← g4, g2]; exact g1.trans (List.suffix_cons j _)
          have q1 := h.an _ (h.ta i) _ (h.ta i') q
          have q2 := g1.length_le
          have q3 : (S.tgt i).length = (S.pos i).length + 1 := by
            rw [q1, ← g3, ← g4, g2, List.length_cons]
          omega
        rcases key i ci with ⟨j, a1, a2, a3⟩ | ⟨a1, a2⟩ <;>
          rcases key i' ci' with ⟨j', b1, b2, b3⟩ | ⟨b1, b2⟩
        · have he' : nw i = nw i' := he
          rw [a3, b3] at he'
          obtain ⟨e1, e2⟩ := List.cons.inj he'
          refine rk_inj e2 ?_
          rw [← e2, ← e1] at b2
          exact ((fr_nodup S _ _).getElem?_inj (List.getElem?_eq_some_iff.1 a2).1).1
            (a2.trans b2.symm)
        · exact (hmix i i' j a1 a3 b1 he).elim
        · exact (hmix i' i j' b1 b3 a1 he.symm).elim
        · have e1 : S.tgt i' = S.tgt i := by rw [← a1, ← b1]; exact he.symm
          exact cnt_uniq ((hst _ (h.ta i)).1 a2) rfl e1
    omega
  -- the debt covers the stuck robots
  have hdebt : ∑ i, (if Sk i then 2 * ln (S.tgt i) else 0) ≤ ∑ l ∈ S.act, db0 k S' l := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S.act) (g := S.tgt)
      (fun i _ => h.ta i)]
    refine Finset.sum_le_sum fun l hl => ?_
    have hnn := (debt_db0 hk1 (pi_phys h hst hK) l hl).1
    by_cases hex : ∃ i, S.tgt i = l ∧ Sk i
    · obtain ⟨i, rfl, hsk⟩ := hex
      obtain ⟨f1, f2⟩ := stuck_facts h hst hK hsk.1 hsk.2
      have hrep : S.tgt i ∈ S'.rep := mem_rep'.2 (Or.inr ⟨i, hsk.1⟩)
      have hl0 : S.tgt i ≠ [] := fun e => f1 (e ▸ h.rt)
      have hlow := h.low _ hl hl0
      have hup := h.up _ hl (by simp)
      have hac := h.ac _ hl
      have hln : 0 ≤ ln (S.tgt i) := by
        show 0 ≤ S.W (S.tgt i) - NN k * (((S.tgt i).length : ℤ) - 1); omega
      have hle : ∑ i' ∈ Finset.univ.filter (fun i' => S.tgt i' = S.tgt i),
          (if Sk i' then 2 * ln (S.tgt i') else 0) ≤ cnt S.tgt (S.tgt i) * (2 * ln (S.tgt i)) := by
        rw [cnt_eq_card, ← nsmul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun i' hi' => ?_
        have q := (Finset.mem_filter.1 hi').2
        split_ifs
        · exact le_of_eq (by rw [q])
        · omega
      refine hle.trans ?_
      by_cases hful : NN k * (S.tgt i).length ≤ S.W (S.tgt i)
      · have hd : db0 k S' (S.tgt i) = 2 * NN k * cnt S.tgt (S.tgt i) :=
          ite_eq_left ⟨hrep, f2, hful⟩
        rw [hd]
        have : ln (S.tgt i) = NN k := by
          show S.W (S.tgt i) - NN k * (((S.tgt i).length : ℤ) - 1) = NN k
          have : NN k * (((S.tgt i).length : ℤ) - 1) = NN k * (S.tgt i).length - NN k := by ring
          omega
        rw [this]; exact le_of_eq (by ring)
      · have hc1 := (hst _ hl).1 (by omega)
        have hc1' : cnt S.tgt (S.tgt i) = 1 := by omega
        have hch0 : chl S' (S.tgt i) = ∅ := Finset.card_eq_zero.1 (by rw [hS']; omega)
        have hd : db0 k S' (S.tgt i) = 2 * ln (S.tgt i) := by
          unfold db0
          rw [ite_eq_right (fun q => hful q.2.2), ite_eq_left ⟨hrep, hch0⟩]
          rfl
        rw [hd, hc1', one_mul]
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun i hi => ?_)) hnn
      exact ite_eq_right fun q => hex ⟨i, (Finset.mem_filter.1 hi).2, q⟩
  intro z hz
  have hz0 := hB z hz
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset R)) => hone i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hk, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
  have e1 : QQ k S'.W S'.pos S'.tgt = ∑ i, vd k S.W (nw i) (S.tgt i) := rfl
  have e2 : QQ k S.W S.pos S.tgt = ∑ i, vd k S.W (S.pos i) (S.tgt i) := rfl
  have e3 := mul_le_mul_of_nonneg_right hcr (by omega : 0 ≤ 2 * NN k)
  rw [e1]
  rw [e2] at hz0
  show _ + pot k S.act (dw k S.W) (cnt S.tgt) ≤ 32 * pot k S.act (dw k S.W) z + _
  nlinarith

/-- What the settling must achieve: a public relation. -/
def Good (k : ℤ) (S S' : St R) : Prop :=
  Same S S' ∧ ((S'.act = ∅ ∧ Dn S') ∨ (PI k none S' ∧ Num k S' ∧ Settled k S' ∧
    ∀ B, Led k S B (∑ l ∈ S.act, db0 k S l) → Led k S' B 0))

open Classical in
/-- The settled state (a fixed choice, the same for every robot). -/
noncomputable def settle (k : ℤ) (S : St R) : St R :=
  if h : ∃ S', Good k S S' then h.choose else S

theorem settle_good {k : ℤ} (hk1 : 1 ≤ k) (hk : (Fintype.card R : ℤ) = k) {S : St R}
    (h : PI k none S) (hn : Num k S) : Good k S (settle k S) := by
  have : ∃ S', Good k S S' := settle_exists hk1 hk _ _ S (db0 k S) h hn (debt_db0 hk1 h) le_rfl
    (Int.self_le_toNat _)
  unfold settle
  rw [dite_eq_left this]; exact this.choose_spec

/-- The good public states with ledger `B`. -/
structure OK (k : ℤ) (ch : List ℕ → ℕ) (S : St R) (B : ℤ) : Prop where
  pi : PI k none S
  nu : Num k S
  se : Settled k S
  kn : Kn ch S
  le : Led k S B 0

/-- One round of the public machine; it stops when nothing is left. -/
noncomputable def stepM (k : ℤ) (S : St R) (o : R → ℕ) : St R :=
  if S.act = ∅ then S else settle k (phys S o)

theorem step_ok {k : ℤ} (hk1 : 1 ≤ k) (hk : (Fintype.card R : ℤ) = k) {ch : List ℕ → ℕ}
    {S : St R} {B : ℤ} (h : OK k ch S B) :
    Same (phys S fun i => ch (S.pos i)) (stepM k S fun i => ch (S.pos i)) ∧
      (((stepM k S fun i => ch (S.pos i)).act = ∅ ∧ Dn (stepM k S fun i => ch (S.pos i))) ∨
      OK k ch (stepM k S fun i => ch (S.pos i)) (B + NN k * k
        - 2 * NN k * (((stepM k S fun i => ch (S.pos i)).disc.card : ℤ) - S.disc.card))) := by
  have hne : S.act ≠ ∅ := by
    have : 0 < Fintype.card R := by omega
    obtain ⟨i⟩ := Fintype.card_pos_iff.1 this
    exact Finset.ne_empty_of_mem (h.pi.ta i)
  have hpi := pi_phys h.pi h.se h.kn
  have hle := led_phys hk1 hk h.pi h.se h.kn h.le
  obtain ⟨hs, hg⟩ := settle_good hk1 hk hpi ⟨h.nu.st, h.nu.mg⟩
  unfold stepM
  rw [ite_eq_right hne]
  refine ⟨hs, hg.imp id fun ⟨a1, a2, a3, a4⟩ => ⟨a1, a2, a3, ?_, ?_⟩⟩
  · intro a ha
    rw [hs.2.2.2]
    exact kn_phys h.kn a (hs.2.2.1 ▸ ha)
  · rw [hs.2.1]; exact a4 _ hle

/-- The state after the first round, in which every robot reads the root. -/
def init0 (o : ℕ) : St R where
  pos := fun _ => []
  tgt := fun _ => []
  act := {[]}
  W := fun _ => 0
  disc := {[]}
  rep := {[]}
  kc := fun _ => o

omit [LinearOrder R] in
theorem init_pi {k : ℤ} (hk1 : 1 ≤ k) (hk : (Fintype.card R : ℤ) = k) (o : ℕ) :
    PI k none (init0 o : St R) ∧ Num k (init0 o : St R) ∧
      Led k (init0 o : St R) 0 (∑ l ∈ (init0 o : St R).act, db0 k (init0 o : St R) l) := by
  have hcard : 0 < Fintype.card R := by omega
  obtain ⟨i0⟩ := Fintype.card_pos_iff.1 hcard
  have hN := NN_pos hk1
  have m : ∀ {a : List ℕ}, a ∈ ({[]} : Finset (List ℕ)) → a = [] := fun h =>
    Finset.mem_singleton.1 h
  have hpi : PI k none (init0 o : St R) :=
    { dt := fun j a h => by simpa using m h
      rd := fun a h => h
      rt := Finset.mem_singleton_self _
      pd := fun _ => Finset.mem_singleton_self _
      an := fun a ha b hb _ => (m ha).trans (m hb).symm
      ta := fun _ => Finset.mem_singleton_self _
      ac := fun a ha => cnt_pos (i := i0) (m ha).symm
      ok := fun a ha => Or.inl ha
      j1 := fun i l hl _ _ => (m hl).symm
      j2 := fun l _ j i i' h _ => absurd (List.suffix_nil.1 h) (by simp)
      j3 := fun l hl a _ h2 h3 => absurd ((m h3.1).trans (m hl).symm) h2
      j5a := fun a ha h => absurd ha h
      j5b := fun a ha j _ _ => ⟨[], Finset.mem_singleton_self _, List.nil_suffix⟩
      low := fun l hl h => absurd (m hl) h
      root := fun _ => rfl
      up := fun l hl _ => by rw [m hl]; simp [init0]
      j4 := fun l hl _ hW => by rw [m hl] at hW; simp [init0] at hW
      j6 := fun l hl _ _ hW => by rw [m hl] at hW; simp [init0] at hW }
  refine ⟨hpi, ⟨?_, ?_⟩, ?_⟩
  · intro q hq r hr
    rw [m hq, m hr]; unfold gd; omega
  · intro l hl z hz h0
    exfalso
    have := hz.2
    have e : ∑ r ∈ ({[]} : Finset (List ℕ)), z r = z [] := Finset.sum_singleton _ _
    rw [m hl] at h0
    rw [show (init0 o : St R).act = {[]} from rfl, e, h0] at this
    omega
  · intro z _
    have h0 : 0 ≤ ∑ l ∈ (init0 o : St R).act, db0 k (init0 o : St R) l :=
      Finset.sum_nonneg fun l hl => (debt_db0 hk1 hpi l hl).1
    have e1 : QQ k (init0 o : St R).W (init0 o : St R).pos (init0 o : St R).tgt = 0 := by
      unfold QQ; exact Finset.sum_eq_zero fun i _ => by simp [vd, init0, cs]
    have e2 : ∀ z, pot k (init0 o : St R).act (dw k (init0 o : St R).W) z = 0 := by
      intro z; simp [pot, init0, dw]
    rw [e1, e2, e2]; omega

/-- **The public run** in the tree with `ch a` children at the address `a`. -/
noncomputable def run (R : Type) [Fintype R] [LinearOrder R] (k : ℤ) (ch : List ℕ → ℕ) : ℕ → St R
  | 0 => settle k (init0 (ch []))
  | t + 1 => stepM k (run R k ch t) fun i => ch ((run R k ch t).pos i)

/-- The addresses of the tree. -/
def Vl (ch : List ℕ → ℕ) : List ℕ → Prop
  | [] => True
  | j :: a => Vl ch a ∧ j < ch a

theorem run_inv {k : ℤ} (hk1 : 1 ≤ k) (hk : (Fintype.card R : ℤ) = k) (ch : List ℕ → ℕ) :
    ∀ t : ℕ, [] ∈ (run R k ch t).disc ∧ Kn ch (run R k ch t) ∧
      (∀ a ∈ (run R k ch t).disc, ∃ s ≤ t, ∃ i, (run R k ch s).pos i = a) ∧
      (((run R k ch t).act = ∅ ∧ Dn (run R k ch t)) ∨
        OK k ch (run R k ch t) (NN k * k * t - 2 * NN k * (((run R k ch t).disc.card : ℤ) - 1))) := by
  have hcard : 0 < Fintype.card R := by omega
  obtain ⟨i0⟩ := Fintype.card_pos_iff.1 hcard
  intro t
  induction t with
  | zero =>
    obtain ⟨h1, h2, h3⟩ := init_pi (R := R) hk1 hk (ch [])
    obtain ⟨hs, hg⟩ := settle_good hk1 hk h1 h2
    have hd : (run R k ch 0).disc = {[]} := hs.2.1
    have hK : Kn ch (run R k ch 0) := by
      intro a ha
      have ha' : a ∈ ({[]} : Finset (List ℕ)) := by
        have : (run R k ch 0).rep = {[]} := hs.2.2.1
        rw [← this]; exact ha
      have : (run R k ch 0).kc = fun _ => ch [] := hs.2.2.2
      rw [this, Finset.mem_singleton.1 ha']
    refine ⟨by rw [hd]; simp, hK, fun a ha => ⟨0, le_rfl, i0, ?_⟩, hg.imp id
      fun ⟨a1, a2, a3, a4⟩ => ⟨a1, a2, a3, hK, ?_⟩⟩
    · rw [hd] at ha
      have : (run R k ch 0).pos = fun _ => [] := hs.1
      rw [this, Finset.mem_singleton.1 ha]
    · have e : NN k * k * ((0 : ℕ) : ℤ)
          - 2 * NN k * ((({[]} : Finset (List ℕ)).card : ℤ) - 1) = 0 := by simp
      rw [hd, e]; exact a4 0 h3
  | succ t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rcases h4 with ⟨h4, h5⟩ | h4
    · have e : run R k ch (t + 1) = run R k ch t := by
        show stepM k _ _ = _
        unfold stepM; rw [ite_eq_left h4]
      rw [e]
      exact ⟨h1, h2, fun a ha => by
        obtain ⟨s, hs, r⟩ := h3 a ha; exact ⟨s, by omega, r⟩, Or.inl ⟨h4, h5⟩⟩
    · obtain ⟨hs, hg⟩ := step_ok hk1 hk h4
      have hd := hs.2.1
      have hp := hs.1
      change (run R k ch (t + 1)).disc = _ at hd
      change (run R k ch (t + 1)).pos = _ at hp
      refine ⟨by rw [hd]; exact mem_disc'.2 (Or.inl h1), ?_, fun a ha => ?_, hg.imp id fun q => ?_⟩
      · intro a ha
        have e1 : (run R k ch (t + 1)).kc = _ := hs.2.2.2
        have e2 : (run R k ch (t + 1)).rep = _ := hs.2.2.1
        rw [e1]; exact kn_phys h2 a (e2 ▸ ha)
      · rw [hd] at ha
        rcases mem_disc'.1 ha with g | ⟨i, hi⟩
        · obtain ⟨s, hs, r⟩ := h3 a g; exact ⟨s, by omega, r⟩
        · exact ⟨t + 1, le_rfl, i, by rw [hp]; exact hi⟩
      · have e : NN k * k * ((t + 1 : ℕ) : ℤ)
            - 2 * NN k * (((run R k ch (t + 1)).disc.card : ℤ) - 1)
            = NN k * k * t - 2 * NN k * (((run R k ch t).disc.card : ℤ) - 1) + NN k * k
              - 2 * NN k * (((run R k ch (t + 1)).disc.card : ℤ) - (run R k ch t).disc.card) := by
          push_cast; ring
        rw [e]; exact q

omit [LinearOrder R] in
/-- The addresses seen by a good state are addresses of the tree. -/
theorem vl_of_ok {k : ℤ} {ch : List ℕ → ℕ} {S : St R} (h : PI k none S) (hK : Kn ch S) :
    (∀ a ∈ S.disc, Vl ch a) ∧ ∀ a ∈ S.act, Vl ch a := by
  have h1 : ∀ a ∈ S.disc, Vl ch a := by
    intro a
    induction a with
    | nil => intro _; trivial
    | cons j a ih =>
      intro ha
      obtain ⟨g1, g2⟩ := h.dt j a ha
      exact ⟨ih (h.rd g1), by rw [← hK a g1]; exact g2⟩
  refine ⟨h1, fun a ha => ?_⟩
  rcases h.ok a ha with g | ⟨j, b, rfl, hb, hj⟩
  · exact h1 a g
  · exact ⟨h1 b (h.rd hb), by rw [← hK b hb]; exact hj⟩

omit [Fintype R] [LinearOrder R] in
theorem all_of_done {ch : List ℕ → ℕ} {S : St R} (h0 : [] ∈ S.disc) (hK : Kn ch S) (hD : Dn S) :
    ∀ a, Vl ch a → a ∈ S.disc := by
  intro a
  induction a with
  | nil => intro _; exact h0
  | cons j a ih =>
    intro ha
    obtain ⟨g1, g2⟩ := hD a (ih ha.1)
    exact g2 j (by rw [hK a g1]; exact ha.2)

/-- **The time bound of the public run**: if the run is not finished in round `t`, then
`k t ≤ 2 n + 896 k² D`. -/
theorem time_bound {k : ℤ} (hk1 : 1 ≤ k) (hk : (Fintype.card R : ℤ) = k) {ch : List ℕ → ℕ}
    {n D : ℕ} (hn : ∀ F : Finset (List ℕ), (∀ a ∈ F, Vl ch a) → F.card ≤ n)
    (hD : ∀ a, Vl ch a → a.length ≤ D) {t : ℕ} (ht : (run R k ch t).act ≠ ∅) :
    k * t ≤ 2 * n + 896 * (k * k * D) := by
  have hN := NN_pos hk1
  obtain ⟨_, hK, _, h4⟩ := run_inv (R := R) hk1 hk ch t
  have h := h4.resolve_left fun q => ht q.1
  obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.2 ht
  obtain ⟨v1, v2⟩ := vl_of_ok h.pi hK
  set S := run R k ch t
  have hW0 : ∀ a ∈ S.act, 0 ≤ S.W a := by
    intro a ha
    by_cases e : a = []
    · subst e; rw [h.pi.root ha]
    · have := h.pi.low a ha e
      have hlen : 1 ≤ a.length := List.length_pos_iff.2 e
      have : 0 ≤ NN k * ((a.length : ℤ) - 1) := mul_nonneg (by omega) (by omega)
      omega
  have hdw : ∀ a ∈ S.act, ∀ b, 0 ≤ dw k S.W a b := by
    intro a ha b
    unfold dw; split_ifs
    · exact hW0 a ha
    · exact mul_nonneg (by omega) (by omega)
  have hpot : 0 ≤ pot k S.act (dw k S.W) (cnt S.tgt) := by
    unfold pot
    have a1 : 0 ≤ ∑ r ∈ S.act, cnt S.tgt r * dw k S.W r r :=
      Finset.sum_nonneg fun r hr => mul_nonneg (cnt_nonneg _ _) (hdw r hr r)
    have a2 : 0 ≤ ∑ q ∈ S.act, cnt S.tgt q * ∑ r ∈ S.act, cnt S.tgt r * dw k S.W q r :=
      Finset.sum_nonneg fun q hq => mul_nonneg (cnt_nonneg _ _)
        (Finset.sum_nonneg fun r _ => mul_nonneg (cnt_nonneg _ _) (hdw q hq r))
    positivity
  have hQ : 0 ≤ QQ k S.W S.pos S.tgt := by
    unfold QQ
    refine Finset.sum_nonneg fun i _ => ?_
    unfold vd
    have := min_le_left (S.W (S.tgt i)) (NN k * (cs (S.pos i) (S.tgt i) : ℤ))
    have := min_le_right (S.W (S.tgt i)) (NN k * (cs (S.pos i) (S.tgt i) : ℤ))
    have : NN k * (cs (S.pos i) (S.tgt i) : ℤ) ≤ NN k * (S.pos i).length :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast cs_le_left _ _) (by omega)
    omega
  have hz := h.le (fun r => if r = l then k else 0) ⟨fun r _ => by
    show 0 ≤ if r = l then k else 0
    split_ifs <;> omega, by simp [hl]⟩
  have e : pot k S.act (dw k S.W) (fun r => if r = l then k else 0) = 28 * (k * k * S.W l) := by
    unfold pot
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', hl, ite_true, dw_self]
    ring
  rw [e] at hz
  have h5 : S.W l ≤ NN k * D := (h.pi.up l hl (by simp)).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hD l (v2 l hl)) (by omega))
  have h6 : (S.disc.card : ℤ) ≤ n := by exact_mod_cast hn S.disc v1
  have h7 : k * k * S.W l ≤ k * k * (NN k * D) := mul_le_mul_of_nonneg_left h5 (by positivity)
  have h8 : NN k * (S.disc.card : ℤ) ≤ NN k * n := mul_le_mul_of_nonneg_left h6 (by omega)
  have h9 : NN k * (k * t) ≤ NN k * (2 * n + 896 * (k * k * D)) := by nlinarith
  exact le_of_mul_le_mul_left h9 (by omega)

end Round

/-! ## Part IV: every robot replays the public run -/

section Replay

variable {R : Type} [Fintype R] [LinearOrder R]

/-- The public run, replayed from the observation histories `h`. -/
noncomputable def rp (k : ℤ) (o0 : ℕ) (h : R → List ℕ) : ℕ → St R
  | 0 => settle k (init0 o0)
  | t + 1 => stepM k (rp k o0 h t) fun i => (h i).getD (t + 1) 0

theorem rp_eq {k : ℤ} {ch : List ℕ → ℕ} {h : R → List ℕ} : ∀ t : ℕ,
    (∀ i, ∀ s < t, (h i).getD (s + 1) 0 = ch ((run R k ch s).pos i)) →
    rp k (ch []) h t = run R k ch t
  | 0, _ => rfl
  | t + 1, hh => by
    have ih := rp_eq t fun i s hs => hh i s (by omega)
    show stepM k _ _ = stepM k _ _
    rw [ih]
    congr 1
    funext i
    exact hh i t (by omega)

/-- The number of public rounds made after `t` rounds: the clock stops when the run is done. -/
noncomputable def cl (R : Type) [Fintype R] [LinearOrder R] (k : ℤ) (ch : List ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if (run R k ch (cl R k ch t)).act = ∅ then cl R k ch t else cl R k ch t + 1

/-- The history of a robot after `m` public rounds. -/
noncomputable def hs (k : ℤ) (ch : List ℕ → ℕ) (i : R) (m : ℕ) : List ℕ :=
  ch [] :: (List.range m).map fun s => ch ((run R k ch s).pos i)

theorem hs_succ (k : ℤ) (ch : List ℕ → ℕ) (i : R) (m : ℕ) :
    hs k ch i (m + 1) = hs k ch i m ++ [ch ((run R k ch m).pos i)] := by
  simp [hs, List.range_succ]

theorem hs_len (k : ℤ) (ch : List ℕ → ℕ) (i : R) (m : ℕ) : (hs k ch i m).length = m + 1 := by
  simp [hs]

theorem hs_get (k : ℤ) (ch : List ℕ → ℕ) (i : R) {m s : ℕ} (h : s < m) :
    (hs k ch i m).getD (s + 1) 0 = ch ((run R k ch s).pos i) := by
  simp [hs, List.getD, h]

theorem run_pos {k : ℤ} (hk1 : 1 ≤ k) (hk : (Fintype.card R : ℤ) = k) (ch : List ℕ → ℕ) (t : ℕ)
    (h : (run R k ch t).act ≠ ∅) (i : R) :
    (run R k ch (t + 1)).pos i = nx (run R k ch t) i (ch ((run R k ch t).pos i)) ∧
      Vl ch ((run R k ch (t + 1)).pos i) := by
  have ok := (run_inv hk1 hk ch t).2.2.2.resolve_left fun q => h q.1
  have hp : (run R k ch (t + 1)).pos = _ := (step_ok hk1 hk ok).1.1
  have hpi := pi_phys ok.pi ok.se ok.kn
  rw [hp]
  exact ⟨rfl, (vl_of_ok hpi (kn_phys ok.kn)).1 _ (hpi.pd i)⟩

theorem run_vl {k : ℤ} (hk1 : 1 ≤ k) (hk : (Fintype.card R : ℤ) = k) (ch : List ℕ → ℕ) :
    ∀ (t : ℕ) (i : R), Vl ch ((run R k ch t).pos i)
  | 0, i => by
    obtain ⟨h1, h2, -⟩ := init_pi (R := R) hk1 hk (ch [])
    have : (run R k ch 0).pos = fun _ => [] := (settle_good hk1 hk h1 h2).1.1
    rw [this]; trivial
  | t + 1, i => by
    by_cases h : (run R k ch t).act = ∅
    · have e : run R k ch (t + 1) = run R k ch t := by
        show stepM k _ _ = _
        unfold stepM; rw [ite_eq_left h]
      rw [e]; exact run_vl hk1 hk ch t i
    · exact (run_pos hk1 hk ch t h i).2

end Replay

/-- **The plan of a robot**: replay the public run on the labels `K`; `none` when it is done, else
the address of the robot and the address it moves to. -/
noncomputable def plan (K : Finset ℕ) (h : ℕ → List ℕ) (me o : ℕ) :
    Option (List ℕ × List ℕ) :=
  if hm : me ∈ K then
    if (rp (K.card : ℤ) ((h me).getD 0 0) (fun x : {x // x ∈ K} => h x)
      ((h me).length - 1)).act = ∅ then none
    else some ((rp (K.card : ℤ) ((h me).getD 0 0) (fun x : {x // x ∈ K} => h x)
        ((h me).length - 1)).pos ⟨me, hm⟩,
      nx (rp (K.card : ℤ) ((h me).getD 0 0) (fun x : {x // x ∈ K} => h x)
        ((h me).length - 1)) ⟨me, hm⟩ o)
  else none

theorem plan_eq {K : Finset ℕ} {h : ℕ → List ℕ} {ch : List ℕ → ℕ} {m : ℕ}
    (hh : ∀ x : {x // x ∈ K}, h x = hs (K.card : ℤ) ch x m) (i : {x // x ∈ K}) (o : ℕ) :
    plan K h i o = if (run {x // x ∈ K} (K.card : ℤ) ch m).act = ∅ then none else
      some ((run {x // x ∈ K} (K.card : ℤ) ch m).pos i,
        nx (run {x // x ∈ K} (K.card : ℤ) ch m) i o) := by
  have e : rp (K.card : ℤ) ((h i).getD 0 0) (fun x : {x // x ∈ K} => h x) ((h i).length - 1)
      = run {x // x ∈ K} (K.card : ℤ) ch m := by
    rw [hh i, hs_len]
    refine rp_eq m fun x s hs' => ?_
    rw [hh x]; exact hs_get _ _ _ hs'
  unfold plan
  rw [dite_eq_left i.2, e]

/-- The port of the `j`-th child, at a node with the parent port on top of the stack `s`. -/
def prt : List ℕ → ℕ → ℕ
  | [], j => j
  | p :: _, j => if j < p then j else j + 1

/-- The port from the address `a` to the address `b`. -/
def go (s a b : List ℕ) : Option ℕ :=
  if a.length < b.length then some (prt s (b.headD 0)) else s.head?

/-- The stack of parent ports after the move from `a` to `b`. -/
def nst (arr : ℕ → ℕ) (s a b : List ℕ) : List ℕ :=
  if a.length < b.length then arr (prt s (b.headD 0)) :: s else s.tail

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents

/-- The lights of the program. -/
abbrev Mem (D : ℕ) : Type := GraphAgentMem 1 D (RegType true)

/-- The register: the observations and the stack of parent ports. -/
def encR (r : List ℕ × List ℕ) : ℕ := Encodable.encode r

/-- Reading a register. -/
def decR (x : ℕ) : List ℕ × List ℕ := (Encodable.decode x).getD ([], [])

theorem dec_enc (r : List ℕ × List ℕ) : decR (encR r) = r := by
  unfold decR encR; rw [Encodable.encodek]; rfl

/-- The label of a light. -/
def lb {D : ℕ} (m : Mem D) : ℕ := (m.label : Option ℕ).getD 0

/-- The labels seen in a view. -/
def Ks {D : ℕ} (own : Mem D) (oth : Multiset (Mem D)) : Finset ℕ :=
  insert (lb own) (oth.map lb).toFinset

open Classical in
/-- The history of the robot with label `x`, as read in a view. -/
noncomputable def Hs {D : ℕ} (own : Mem D) (oth : Multiset (Mem D)) (x : ℕ) : List ℕ :=
  if x = lb own then (decR own.reg).1
  else if h : ∃ m ∈ oth, lb m = x then (decR h.choose.reg).1 else []

theorem ks_eq {D N : ℕ} {L : Fin N → Mem D} {f : Fin N → ℕ} (hL : ∀ a, lb (L a) = f a)
    (i : Fin N) : Ks (L i) ((Finset.univ.val.filter fun a => a ≠ i).map L)
      = Finset.univ.image f := by
  ext x
  simp only [Ks, Multiset.map_map, Finset.mem_insert, Multiset.mem_toFinset, Multiset.mem_map,
    Multiset.mem_filter, Finset.mem_val, Finset.mem_univ, true_and, Finset.mem_image,
    Function.comp, hL]
  constructor
  · rintro (h | ⟨a, -, h⟩)
    · exact ⟨i, h.symm⟩
    · exact ⟨a, h⟩
  · rintro ⟨a, h⟩
    by_cases ha : a = i
    · exact Or.inl (by rw [← h, ha])
    · exact Or.inr ⟨a, ha, h⟩

theorem hs_eq {D N : ℕ} {L : Fin N → Mem D} {f : Fin N → ℕ} (hL : ∀ a, lb (L a) = f a)
    (hf : Function.Injective f) (i a : Fin N) :
    Hs (L i) ((Finset.univ.val.filter fun a => a ≠ i).map L) (f a) = (decR (L a).reg).1 := by
  unfold Hs
  by_cases ha : a = i
  · rw [ha, ite_eq_left (hL i).symm]
  · have h1 : f a ≠ lb (L i) := by rw [hL]; exact fun e => ha (hf e)
    have h2 : ∃ m ∈ (Finset.univ.val.filter fun a => a ≠ i).map L, lb m = f a :=
      ⟨L a, Multiset.mem_map.2 ⟨a, Multiset.mem_filter.2 ⟨Finset.mem_univ_val a, ha⟩, rfl⟩, hL a⟩
    rw [ite_eq_right h1, dite_eq_left h2]
    obtain ⟨q1, q2⟩ := h2.choose_spec
    obtain ⟨b, -, hb⟩ := Multiset.mem_map.1 q1
    rw [← hb, hL] at q2
    rw [← hb, hf q2]

/-- The new register and the port of a robot. -/
noncomputable def cmp (D : ℕ) (v : GraphUniformView (Mem D) (Fin D) ℕ ℕ) : ℕ × Option ℕ :=
  if (decR v.own.reg).1 = [] then
    (encR ([v.degree - if (decR v.own.reg).2 = [] then 0 else 1], (decR v.own.reg).2), none)
  else
    match plan (Ks v.own v.others) (Hs v.own v.others) (lb v.own)
      (v.degree - if (decR v.own.reg).2 = [] then 0 else 1) with
    | none => (v.own.reg, none)
    | some (a, b) =>
      (encR ((decR v.own.reg).1 ++ [v.degree - if (decR v.own.reg).2 = [] then 0 else 1],
        nst (fun q => if h : q < D then (v.arrival ⟨q, h⟩).val else 0) (decR v.own.reg).2 a b),
      go (decR v.own.reg).2 a b)

/-- **The program**: record the number of children of the node, replay the public run from the
histories of all robots, and make the own move of the current round. -/
noncomputable def potProgram : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, encR ([], [])⟩
  compute := fun D _ v => (0, ⟨⟨none, 0⟩, v.own.label, (cmp D v).1⟩, toAct D (cmp D v).2)
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-! ## Part V: addresses and nodes -/

/-! The tree and port facts are in `Lemmas/PortTree.lean` (imported above). -/

section Tree

variable (w : GraphAgentInstance)

/-- The node an agent at `x` reaches with an action. -/
abbrev mvA (x : Fin w.n) : AgentAct (Fin w.D) → Fin w.n := MobilityMatters.Survey.CollaborativeExploration.PortTree.mvNode w x

/-- The node of an address, with its stack of parent ports. -/
def loc : List ℕ → Fin w.n × List ℕ
  | [] => (rt w, [])
  | j :: a => (mvA w (loc a).1 (toAct w.D (some (prt (loc a).2 j))),
      arr w (loc a).1 (prt (loc a).2 j) :: (loc a).2)

/-- The number of children of an address. -/
def chA (a : List ℕ) : ℕ := w.G.degree (loc w a).1 - if (loc w a).2 = [] then 0 else 1

variable {w}

theorem prt_inj {s : List ℕ} {j j' : ℕ} (h : prt s j = prt s j') : j = j' := by
  cases s with
  | nil => exact h
  | cons p s => simp only [prt] at h; split_ifs at h <;> omega

theorem mv_valid {x : Fin w.n} {q : ℕ} (h : q < w.G.degree x) :
    mvA w x (toAct w.D (some q)) = w.G.nbr x ⟨q, h.trans_le (w.G.degree_le x)⟩ ∧
      arr w x q = (w.G.rev x ⟨q, h.trans_le (w.G.degree_le x)⟩).val := by
  have hD := h.trans_le (w.G.degree_le x)
  constructor
  · simp only [toAct, hD, dite_true, mvA, MobilityMatters.Survey.CollaborativeExploration.PortTree.mvNode, h, ite_true]
  · simp only [arr, hD, dite_true, h, ite_true]

/-- What the stack says at a valid address. -/
def Top (a : List ℕ) : Prop :=
  w.H.dist (rt w) (loc w a).1 = a.length ∧ (loc w a).2.length = a.length ∧
    ∀ j b, a = j :: b → ∃ (p : Fin w.D), (loc w a).2 = p.val :: (loc w b).2 ∧
      p.val < w.G.degree (loc w a).1 ∧ w.G.nbr (loc w a).1 p = (loc w b).1

theorem prt_lt {a : List ℕ} (h : Top (w := w) a) {j : ℕ} (hj : j < chA w a) :
    prt (loc w a).2 j < w.G.degree (loc w a).1 := by
  unfold chA at hj
  cases a with
  | nil => simpa [loc, prt] using hj
  | cons x b =>
    obtain ⟨p, h1, h2, -⟩ := h.2.2 x b rfl
    rw [h1] at hj ⊢
    simp only [List.cons_ne_nil, ite_false] at hj
    simp only [prt]; split_ifs <;> omega

theorem top_of_vl (ht : w.H.IsTree) : ∀ a, Vl (chA w) a → Top (w := w) a
  | [], _ => ⟨by simp [loc], rfl, fun _ _ h => by simp at h⟩
  | j :: a, hv => by
    have ih := top_of_vl ht a hv.1
    have hq := prt_lt ih hv.2
    obtain ⟨m1, m2⟩ := mv_valid hq
    set q : Fin w.D := ⟨prt (loc w a).2 j, hq.trans_le (w.G.degree_le _)⟩ with hqd
    have e1 : (loc w (j :: a)).1 = w.G.nbr (loc w a).1 q := m1
    have e2 : (loc w (j :: a)).2 = (w.G.rev (loc w a).1 q).val :: (loc w a).2 := by
      show arr w _ _ :: _ = _
      rw [m2]
    refine ⟨?_, by rw [e2, List.length_cons, ih.2.1, List.length_cons], ?_⟩
    · rw [e1, List.length_cons]
      rcases adj_dist w ht (rt w) _ _ (adj_nbr w _ q hq) with g | g
      · rw [g, ih.1]
      · exfalso
        cases a with
        | nil => rw [ih.1] at g; simp at g
        | cons x b =>
          obtain ⟨p, h1, h2, h3⟩ := ih.2.2 x b rfl
          have hb := top_of_vl ht b hv.1.1
          have : p = q := upPort_unique w ht (rt w) _ p q h2 hq
            (by rw [h3, hb.1, ih.1, List.length_cons]) g.symm
          have h4 : p.val = prt (loc w (x :: b)).2 j := by rw [this]
          rw [h1] at h4
          simp only [prt] at h4; split_ifs at h4 <;> omega
    · intro j' b hb
      obtain ⟨rfl, rfl⟩ := List.cons.inj hb
      refine ⟨w.G.rev (loc w a).1 q, e2, ?_, ?_⟩
      · rw [e1]; exact w.G.rev_valid _ q hq
      · rw [e1]; exact w.G.rev_spec _ q hq

theorem loc_inj (ht : w.H.IsTree) : ∀ a b, Vl (chA w) a → Vl (chA w) b →
    (loc w a).1 = (loc w b).1 → a = b
  | [], b, ha, hb, h => by
    have h1 := (top_of_vl ht _ ha).1
    have h2 := (top_of_vl ht _ hb).1
    rw [h, h2] at h1
    exact (List.length_eq_zero_iff.1 h1).symm
  | j :: a, [], ha, hb, h => by
    have h1 := (top_of_vl ht _ ha).1
    have h2 := (top_of_vl ht _ hb).1
    rw [h, h2] at h1
    simp at h1
  | j :: a, j' :: b, ha, hb, h => by
    have ta := top_of_vl ht _ ha
    have tb := top_of_vl ht _ hb
    have ta' := top_of_vl ht _ ha.1
    have tb' := top_of_vl ht _ hb.1
    obtain ⟨p, -, p2, p3⟩ := ta.2.2 j a rfl
    obtain ⟨p', -, q2, q3⟩ := tb.2.2 j' b rfl
    have hl := ta.1
    rw [h, tb.1] at hl
    simp only [List.length_cons] at hl
    rw [← h] at q2 q3
    have e : p = p' := upPort_unique w ht (rt w) _ p p' p2 q2
      (by rw [p3, ta'.1, ta.1, List.length_cons]) (by rw [q3, tb'.1, ta.1, List.length_cons]; omega)
    rw [e, q3] at p3
    have hab := loc_inj ht a b ha.1 hb.1 p3.symm
    subst hab
    have v1 := prt_lt ta' ha.2
    have v2 := prt_lt ta' hb.2
    have h' : w.G.nbr (loc w a).1 ⟨_, v1.trans_le (w.G.degree_le _)⟩
        = w.G.nbr (loc w a).1 ⟨_, v2.trans_le (w.G.degree_le _)⟩ :=
      (mv_valid v1).1.symm.trans (h.trans (mv_valid v2).1)
    by_contra hne
    exact w.G.nbr_inj _ _ _ v1 v2 (fun q => hne (by
      rw [prt_inj (congrArg Fin.val q)])) h'

theorem loc_surj (ht : w.H.IsTree) : ∀ (d : ℕ) (v : Fin w.n), w.H.dist (rt w) v = d →
    ∃ a, Vl (chA w) a ∧ (loc w a).1 = v
  | 0, v, h => ⟨[], trivial, ((dist_eq_zero_iff w ht _ _).1 h).symm⟩
  | d + 1, v, h => by
    have hv : v ≠ rt w := fun e => by rw [e, SimpleGraph.dist_self] at h; omega
    obtain ⟨p, hp, hpd⟩ := exists_upPort w ht (rt w) v hv
    obtain ⟨a, ha, hla⟩ := loc_surj ht d (w.G.nbr v p) (by omega)
    have ta := top_of_vl ht a ha
    have hq := w.G.rev_valid v p hp
    have hs := w.G.rev_spec v p hp
    rw [← hla] at hq hs
    set q := w.G.rev v p
    have key : ∃ j, j < chA w a ∧ prt (loc w a).2 j = q.val := by
      unfold chA
      cases a with
      | nil => exact ⟨q.val, by simpa [loc] using hq, rfl⟩
      | cons x b =>
        obtain ⟨p', h1, h2, h3⟩ := ta.2.2 x b rfl
        have hne : p' ≠ q := by
          intro e
          rw [e, hs] at h3
          have := (top_of_vl ht b ha.1).1
          have h5 := ta.1
          rw [← h3] at this
          rw [hla] at h5
          simp only [List.length_cons] at h5
          omega
        have hne' : p'.val ≠ q.val := fun e => hne (Fin.ext e)
        rw [h1]
        simp only [List.cons_ne_nil, ite_false, prt]
        by_cases hlt : q.val < p'.val
        · exact ⟨q.val, by omega, ite_eq_left hlt⟩
        · refine ⟨q.val - 1, by omega, ?_⟩
          rw [ite_eq_right (by omega)]; omega
    obtain ⟨j, hj, hjq⟩ := key
    refine ⟨j :: a, ⟨ha, hj⟩, ?_⟩
    have := (mv_valid (prt_lt ta hj)).1
    show mvA w _ _ = v
    rw [this, ← hs]
    congr 1
    exact Fin.ext hjq

/-- A move between neighbouring addresses is made by the port `go`, and updates the stack. -/
theorem move_ok (ht : w.H.IsTree) {a b : List ℕ} (ha : Vl (chA w) a)
    (h : (∃ j, b = j :: a) ∨ b = a.tail) :
    mvA w (loc w a).1 (toAct w.D (go (loc w a).2 a b)) = (loc w b).1 ∧
      nst (arr w (loc w a).1) (loc w a).2 a b = (loc w b).2 := by
  rcases h with ⟨j, rfl⟩ | rfl
  · simp [go, nst, loc]
  · cases a with
    | nil => simp [go, nst, loc, toAct, mvA, MobilityMatters.Survey.CollaborativeExploration.PortTree.mvNode]
    | cons x b =>
      obtain ⟨p, h1, h2, h3⟩ := (top_of_vl ht _ ha).2.2 x b rfl
      have hn : ¬ (x :: b).length < ((x :: b).tail).length := by simp
      unfold go nst
      rw [ite_eq_right hn, ite_eq_right hn, h1, List.head?_cons, (mv_valid h2).1]
      exact ⟨h3, rfl⟩

end Tree

/-! ## Part VI: the engine runs the public run -/

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Formalization MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Assemble.CollaborativeExploration

/-- The executions of the program. -/
abbrev Ex (w : GraphAgentInstance) : Type :=
  RelaxedExecution (graphAgentSystem w (potProgram.runProgram w.team))
    ((potProgram.runProgram w.team).toAlgorithm w)

/-- The light of agent `a` in round `t`. -/
def lightA (w : GraphAgentInstance) (e : Ex w) (t : ℕ)
    (a : Fin (potProgram.runProgram w.team).agents) : Mem w.D := (e.conf t a).1.2

/-- The global view of agent `i` in round `t`. -/
noncomputable def viewA (w : GraphAgentInstance) (e : Ex w) (t : ℕ)
    (i : Fin (potProgram.runProgram w.team).agents) :
    GraphUniformView (Mem w.D) (Fin w.D) ℕ ℕ :=
  collapseView ((graphAgentSystemG true w (potProgram.runProgram w.team)).look (e.adv t)
    (fun j => (e.conf t j).1) i)

/-- The move of the global system. -/
theorem sysG_move (w : GraphAgentInstance) (p : GraphAgentProgram)
    (env : (graphAgentSystemG true w p).Adv)
    (c : Fin p.agents → (graphAgentSystemG true w p).Pos × (graphAgentSystemG true w p).Light)
    (i : Fin p.agents) (act : AgentAct (Fin w.D)) :
    (graphAgentSystemG true w p).move env c i act = mvA w (c i).1 act := by
  cases act <;> rfl

/-- One round of an active agent that follows the global step. -/
theorem engine_step (w : GraphAgentInstance) (e : Ex w) (t : ℕ)
    (i : Fin (potProgram.runProgram w.team).agents) (hf : (e.viewAs true).FollowsStep t i)
    (ha : i ∈ e.sched t) :
    (e.conf (t + 1) i).1.1 = mvA w (e.conf t i).1.1 (toAct w.D (cmp w.D (viewA w e t i)).2) ∧
      (lightA w e (t + 1) i).reg = (cmp w.D (viewA w e t i)).1 ∧
      (lightA w e (t + 1) i).label = (lightA w e t i).label := by
  unfold RelaxedExecution.FollowsStep at hf
  have hf' : e.conf (t + 1) i = Common.step (graphAgentSystemG true w (potProgram.runProgram w.team))
      ((potProgram.runProgram w.team).toAlgorithmG w true) (e.sched t) (e.adv t) (e.conf t) i := hf
  unfold lightA
  rw [hf']
  unfold Common.step
  simp only [ha, ↓reduceIte]
  exact ⟨sysG_move w _ (e.adv t) _ i _, rfl, rfl⟩

/-- The others of a global view: the lights of all the other agents. -/
theorem viewA_others (w : GraphAgentInstance) (e : Ex w) (t : ℕ)
    (i : Fin (potProgram.runProgram w.team).agents) :
    (viewA w e t i).others = (Finset.univ.val.filter (fun a => a ≠ i)).map (lightA w e t) := by
  classical
  unfold viewA collapseView
  dsimp only
  rw [Multiset.filterMap_map]
  have key : ∀ (s : Multiset (Fin (potProgram.runProgram w.team).agents))
      (g : Fin (potProgram.runProgram w.team).agents → Option (Mem w.D)),
      (∀ a, a ≠ i → g a = some (lightA w e t a)) → g i = none →
      s.filterMap g = (s.filter fun a => a ≠ i).map (lightA w e t) := by
    intro s g h1 h2
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      by_cases hp : a = i
      · subst hp
        rw [Multiset.filterMap_cons_none _ _ h2, Multiset.filter_cons_of_neg (p := fun b => b ≠ a) _ (by simp), ih]
      · rw [Multiset.filterMap_cons_some _ _ _ (h1 a hp), Multiset.filter_cons_of_pos (p := fun a => a ≠ i) _ hp,
          Multiset.map_cons, ih]
  apply key
  · intro a ha
    simp only [Function.comp, id]
    exact (graphAgentSystemG_look_others_global w _ _ _ i a).trans (by simp [ha]; rfl)
  · simp only [Function.comp, id]
    exact (graphAgentSystemG_look_others_global w _ _ _ i i).trans (by simp; rfl)

/-- The robots of the public run. -/
abbrev RR (w : GraphAgentInstance) : Type := {x // x ∈ Kw w}

/-- The robot of an agent. -/
def ix (w : GraphAgentInstance) (a : Fin w.team) : RR w :=
  ⟨w.labels a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩

/-- The public run on the instance `w`. -/
noncomputable def pr (w : GraphAgentInstance) (t : ℕ) : St (RR w) :=
  run (RR w) ((Kw w).card : ℤ) (chA w) t

/-- The clock on the instance `w`. -/
noncomputable def clk (w : GraphAgentInstance) (t : ℕ) : ℕ :=
  cl (RR w) ((Kw w).card : ℤ) (chA w) t

theorem kk_card {w : GraphAgentInstance} (hl : Function.Injective w.labels) :
    (Kw w).card = w.team := by
  unfold Kw; rw [Finset.card_image_of_injective _ hl, Finset.card_univ, Fintype.card_fin]

theorem kk_one {w : GraphAgentInstance} (hl : Function.Injective w.labels) :
    (1 : ℤ) ≤ ((Kw w).card : ℤ) := by
  rw [kk_card hl]; exact_mod_cast w.hteam

theorem rr_card (w : GraphAgentInstance) : (Fintype.card (RR w) : ℤ) = ((Kw w).card : ℤ) := by
  rw [Fintype.card_coe]

/-- **The engine follows the public run**: after the first round, a robot stands at the node of its
address, and its register holds its history and its stack. -/
theorem engine_inv (w : GraphAgentInstance)
    (hw : parts_tree_global.instanceOk axes_tree_global w)
    (h : (potProgram.runProgram w.team).agents = w.team) (e : Ex w)
    (htime : parts_tree_global.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_tree_global.initialConf w (potProgram.runProgram w.team) h)
    (hok : parts_tree_global.execOk axes_tree_global w h e) (t : ℕ)
    (i : Fin (potProgram.runProgram w.team).agents) :
    (e.conf (t + 1) i).1.1 = (loc w ((pr w (clk w t)).pos (ix w (Fin.cast h i)))).1 ∧
      decR (lightA w e (t + 1) i).reg
        = (hs ((Kw w).card : ℤ) (chA w) (ix w (Fin.cast h i)) (clk w t),
          (loc w ((pr w (clk w t)).pos (ix w (Fin.cast h i)))).2) ∧
      (lightA w e (t + 1) i).reg
        = encR (hs ((Kw w).card : ℤ) (chA w) (ix w (Fin.cast h i)) (clk w t),
          (loc w ((pr w (clk w t)).pos (ix w (Fin.cast h i)))).2) ∧
      lb (lightA w e (t + 1) i) = w.labels (Fin.cast h i) := by
  have hnf : NoFaults (e.viewAs true) := hok.1
  have ht : w.H.IsTree := hw.2.2.2.2.2.1
  have hlab : Function.Injective w.labels := hw.2.1
  have hk1 := kk_one hlab
  have hk := rr_card w
  have hact : ∀ t i, i ∈ e.sched t := fun t i => by
    rw [show e.sched t = Set.univ from htime t]; trivial
  induction t generalizing i with
  | zero =>
    have h0i := congrFun h0 i
    simp [Parts.initialConf] at h0i
    have hr : parts_tree_global.initial.ok w.start := hw.2.2.2.2.1
    have p0 : (e.conf 0 i).1.1 = rt w := by rw [h0i]; exact hr _ _
    have r0 : decR (lightA w e 0 i).reg = ([], []) := by
      unfold lightA; rw [h0i]; exact dec_enc _
    have l0 : lb (lightA w e 0 i) = w.labels (Fin.cast h i) := by
      unfold lightA; rw [h0i]
      simp [parts_tree_global, Assumptions.Model.Ids.Unique.meaning, lb]
    obtain ⟨s1, s2, s3⟩ := engine_step w e 0 i (hnf 0 i) (hact 0 i)
    have hc : cmp w.D (viewA w e 0 i) = (encR ([chA w []], []), none) := by
      have e1 : decR (viewA w e 0 i).own.reg = ([], []) := r0
      have e2 : (viewA w e 0 i).degree = w.G.degree (rt w) := by
        show w.G.degree (e.conf 0 i).1.1 = _
        rw [p0]
      unfold cmp
      rw [e1, e2]; rfl
    have hp : (pr w (clk w 0)).pos (ix w (Fin.cast h i)) = [] := by
      obtain ⟨h1, h2, -⟩ := init_pi (R := RR w) hk1 hk (chA w [])
      have : (pr w 0).pos = fun _ => [] := (settle_good hk1 hk h1 h2).1.1
      show (pr w 0).pos _ = _
      rw [this]
    have hreg : (lightA w e (0 + 1) i).reg
        = encR (hs ((Kw w).card : ℤ) (chA w) (ix w (Fin.cast h i)) (clk w 0),
          (loc w ((pr w (clk w 0)).pos (ix w (Fin.cast h i)))).2) := by
      rw [s2, hc, hp]; rfl
    refine ⟨?_, by rw [hreg, dec_enc], hreg, ?_⟩
    · rw [s1, hc, hp]; exact p0
    · rw [← l0]; unfold lb; rw [s3]
  | succ t ih =>
    obtain ⟨s1, s2, s3⟩ := engine_step w e (t + 1) i (hnf (t + 1) i) (hact (t + 1) i)
    obtain ⟨i1, i2, i3, i4⟩ := ih i
    set m := clk w t with hm
    set x := ix w (Fin.cast h i) with hx
    have hlab4 : lb (lightA w e (t + 1 + 1) i) = w.labels (Fin.cast h i) := by
      rw [← i4]; unfold lb; rw [s3]
    have hinj : Function.Injective fun a => w.labels (Fin.cast h a) := fun a b hab =>
      Fin.cast_injective h (hlab hab)
    have hK : Ks (viewA w e (t + 1) i).own (viewA w e (t + 1) i).others = Kw w := by
      rw [viewA_others]
      refine (ks_eq (L := lightA w e (t + 1)) (fun a => (ih a).2.2.2) i).trans ?_
      ext y
      simp only [Kw, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, ha⟩ => ⟨_, ha⟩, fun ⟨a, ha⟩ => ⟨Fin.cast h.symm a, by simpa using ha⟩⟩
    have hH : ∀ y : RR w, Hs (viewA w e (t + 1) i).own (viewA w e (t + 1) i).others y
        = hs ((Kw w).card : ℤ) (chA w) y m := by
      rintro ⟨y, hy⟩
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
      have := hs_eq (L := lightA w e (t + 1)) (fun a => (ih a).2.2.2) hinj i (Fin.cast h.symm a)
      rw [viewA_others]
      refine (?_ : _ = _).trans (this.trans ?_)
      · simp; rfl
      · rw [(ih (Fin.cast h.symm a)).2.1]; rfl
    have hown : lb (viewA w e (t + 1) i).own = x := i4
    have hdec : decR (viewA w e (t + 1) i).own.reg
        = (hs ((Kw w).card : ℤ) (chA w) x m, (loc w ((pr w m).pos x)).2) := i2
    have hreg : (viewA w e (t + 1) i).own.reg
        = encR (hs ((Kw w).card : ℤ) (chA w) x m, (loc w ((pr w m).pos x)).2) := i3
    have hdeg : ((viewA w e (t + 1) i).degree
        - if (loc w ((pr w m).pos x)).2 = [] then 0 else 1) = chA w ((pr w m).pos x) := by
      show (w.G.degree (e.conf (t + 1) i).1.1 - _) = _
      rw [i1]; rfl
    have harr : (fun q => if hq : q < w.D then ((viewA w e (t + 1) i).arrival ⟨q, hq⟩).val else 0)
        = arr w (loc w ((pr w m).pos x)).1 := by
      rw [← i1]; rfl
    have hplan := plan_eq (h := Hs (viewA w e (t + 1) i).own (viewA w e (t + 1) i).others) hH x
      (chA w ((pr w m).pos x))
    have hne : hs ((Kw w).card : ℤ) (chA w) x m ≠ [] := by simp [hs]
    have hcl : clk w (t + 1) = if (pr w m).act = ∅ then m else m + 1 := rfl
    by_cases hd : (pr w m).act = ∅
    · -- the public run is done
      have hcl' : clk w (t + 1) = m := by rw [hcl, ite_eq_left hd]
      have hc : cmp w.D (viewA w e (t + 1) i) = ((viewA w e (t + 1) i).own.reg, none) := by
        unfold cmp
        simp only [hdec]
        rw [ite_eq_right hne, hdeg, hK, hown, hplan]
        rw [ite_eq_left (show (run (RR w) ((Kw w).card : ℤ) (chA w) m).act = ∅ from hd)]
      have hr2 : (lightA w e (t + 1 + 1) i).reg
          = encR (hs ((Kw w).card : ℤ) (chA w) x m, (loc w ((pr w m).pos x)).2) := by
        rw [s2, hc]; exact hreg
      rw [hcl']
      refine ⟨?_, by rw [hr2, dec_enc], hr2, hlab4⟩
      rw [s1, hc]; exact i1
    · have hcl' : clk w (t + 1) = m + 1 := by rw [hcl, ite_eq_right hd]
      obtain ⟨g1, g2⟩ := run_pos hk1 hk (chA w) m hd x
      have hb : (∃ j, (pr w (m + 1)).pos x = j :: (pr w m).pos x) ∨
          (pr w (m + 1)).pos x = ((pr w m).pos x).tail := by
        have : (pr w (m + 1)).pos x = nx (pr w m) x (chA w ((pr w m).pos x)) := g1
        rw [this]
        rcases nx_spec (pr w m) x (chA w ((pr w m).pos x)) with ⟨j, _, _, q⟩ | ⟨_, _, q⟩ |
          ⟨j, _, _, q, _⟩ | ⟨_, _, q⟩
        · exact Or.inl ⟨j, q⟩
        · exact Or.inr q
        · exact Or.inl ⟨j, q⟩
        · exact Or.inr q
      obtain ⟨m1, m2⟩ := move_ok ht (run_vl hk1 hk (chA w) m x) hb
      have hc : cmp w.D (viewA w e (t + 1) i)
          = (encR (hs ((Kw w).card : ℤ) (chA w) x (m + 1), (loc w ((pr w (m + 1)).pos x)).2),
            go (loc w ((pr w m).pos x)).2 ((pr w m).pos x) ((pr w (m + 1)).pos x)) := by
        unfold cmp
        simp only [hdec]
        rw [ite_eq_right hne, hdeg, hK, hown, hplan]
        have g1' : nx (run (RR w) ((Kw w).card : ℤ) (chA w) m) x (chA w ((pr w m).pos x))
            = (pr w (m + 1)).pos x := g1.symm
        rw [ite_eq_right (show ¬ (run (RR w) ((Kw w).card : ℤ) (chA w) m).act = ∅ from hd), g1']
        dsimp only
        rw [harr, hs_succ, ← m2]; rfl
      have hr2 : (lightA w e (t + 1 + 1) i).reg
          = encR (hs ((Kw w).card : ℤ) (chA w) x (m + 1), (loc w ((pr w (m + 1)).pos x)).2) := by
        rw [s2, hc]
      rw [hcl']
      refine ⟨?_, by rw [hr2, dec_enc], hr2, hlab4⟩
      rw [s1, hc, i1]; exact m1

/-- The public run on an instance ends, within `2 ⌈n/k⌉ + 896 k D + 1` rounds. -/
theorem done_bound (w : GraphAgentInstance) (ht : w.H.IsTree)
    (hlab : Function.Injective w.labels) :
    ∃ T ≤ 2 * ((w.n + w.team - 1) / w.team) + 896 * (w.team * depth w) + 1,
      (pr w T).act = ∅ ∧ ∀ s < T, (pr w s).act ≠ ∅ := by
  classical
  have hk1 := kk_one hlab
  have hk := rr_card w
  have hteam := w.hteam
  have hn : ∀ F : Finset (List ℕ), (∀ a ∈ F, Vl (chA w) a) → F.card ≤ w.n := by
    intro F hF
    have := Finset.card_le_card_of_injOn (s := F) (t := (Finset.univ : Finset (Fin w.n)))
      (fun a => (loc w a).1) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      (fun a ha b hb hab => loc_inj ht a b (hF a ha) (hF b hb) hab)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hD : ∀ a, Vl (chA w) a → a.length ≤ depth w := by
    intro a ha
    rw [← (top_of_vl ht a ha).1]
    exact Finset.le_sup (f := fun v => w.H.dist (w.start ⟨0, w.hteam⟩) v) (Finset.mem_univ _)
  set c := (w.n + w.team - 1) / w.team with hc
  have hc1 : w.n ≤ w.team * c := by
    have h1 := Nat.div_add_mod (w.n + w.team - 1) w.team
    have h2 := Nat.mod_lt (w.n + w.team - 1) (show 0 < w.team from hteam)
    rw [← hc] at h1
    omega
  have hb : ∀ t, (pr w t).act ≠ ∅ → t ≤ 2 * c + 896 * (w.team * depth w) := by
    intro t h
    have q := time_bound hk1 hk hn hD h
    rw [kk_card hlab] at q
    have q' : w.team * t ≤ 2 * w.n + 896 * (w.team * w.team * depth w) := by exact_mod_cast q
    refine le_of_mul_le_mul_left (a := w.team) ?_ hteam
    calc w.team * t ≤ 2 * w.n + 896 * (w.team * w.team * depth w) := q'
      _ ≤ 2 * (w.team * c) + 896 * (w.team * w.team * depth w) := by omega
      _ = w.team * (2 * c + 896 * (w.team * depth w)) := by ring
  have hex : ∃ T, (pr w T).act = ∅ := by
    by_contra hne
    push Not at hne
    have := hb (2 * c + 896 * (w.team * depth w) + 1) (Finset.nonempty_iff_ne_empty.1 (hne _))
    omega
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · omega
  · have := hb (Nat.find hex - 1) (Nat.find_min hex (by omega))
    omega

theorem clk_eq {w : GraphAgentInstance} {T : ℕ} (h : ∀ s < T, (pr w s).act ≠ ∅) :
    ∀ s ≤ T, clk w s = s
  | 0, _ => rfl
  | s + 1, hs => by
    have ih := clk_eq h s (by omega)
    show (if (pr w (clk w s)).act = ∅ then clk w s else clk w s + 1) = _
    rw [ih, ite_eq_right (h s (by omega))]

theorem clk_le {w : GraphAgentInstance} {T : ℕ} (h : (pr w T).act = ∅) : ∀ s, clk w s ≤ T
  | 0 => Nat.zero_le _
  | s + 1 => by
    have ih := clk_le h s
    show (if (pr w (clk w s)).act = ∅ then clk w s else clk w s + 1) ≤ _
    split_ifs with g
    · exact ih
    · have : clk w s ≠ T := fun q => g (by rw [q]; exact h)
      omega

/-- **The registers are bounded** on every instance: a register is the first one or one of the
finitely many registers of the public run up to its end. -/
theorem pot_regBounded (w : GraphAgentInstance)
    (hw : parts_tree_global.instanceOk axes_tree_global w) :
    parts_tree_global.RegBoundedOn axes_tree_global w (potProgram.runProgram w.team) := by
  obtain ⟨T, -, hT, -⟩ := done_bound w hw.2.2.2.2.2.1 hw.2.1
  let g : ℕ × RR w → ℕ := fun q => Nat.size (encR (hs ((Kw w).card : ℤ) (chA w) q.2 q.1,
    (loc w ((pr w q.1).pos q.2)).2))
  refine ⟨Nat.size (encR ([], [])) + (Finset.range (T + 1) ×ˢ Finset.univ).sup g, ?_⟩
  rintro _ ⟨r, ⟨h, e, t, i, htime, h0, hok, -, -, rfl⟩, rfl⟩
  show Nat.size (lightA w e t i).reg ≤ _
  cases t with
  | zero =>
    have h0i := congrFun h0 i
    simp [Parts.initialConf] at h0i
    have : (lightA w e 0 i).reg = encR ([], []) := by unfold lightA; rw [h0i]; rfl
    rw [this]; exact Nat.le_add_right _ _
  | succ t =>
    rw [(engine_inv w hw h e htime h0 hok t i).2.2.1]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Finset.le_sup (f := g) (b := (clk w t, ix w (Fin.cast h i)))
      (Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (clk_le hT t)),
        Finset.mem_univ _⟩)

/-- **Every admitted run explores** within `2 ⌈n/k⌉ + 896 k D + 2` rounds. -/
theorem pot_explores (w : GraphAgentInstance)
    (hw : parts_tree_global.instanceOk axes_tree_global w)
    (h : (potProgram.runProgram w.team).agents = w.team) (e : Ex w)
    (htime : parts_tree_global.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_tree_global.initialConf w (potProgram.runProgram w.team) h)
    (hok : parts_tree_global.execOk axes_tree_global w h e) :
    MobilityMatters.Specs.TeamExploresBy (agentPosition e)
      (2 * ((w.n + w.team - 1) / w.team) + 896 * (w.team * depth w) + 2) := by
  have ht : w.H.IsTree := hw.2.2.2.2.2.1
  have hlab : Function.Injective w.labels := hw.2.1
  have hk1 := kk_one hlab
  have hk := rr_card w
  obtain ⟨T, hTb, hT, hTm⟩ := done_bound w ht hlab
  intro v
  obtain ⟨a, ha, hav⟩ := loc_surj ht _ v rfl
  obtain ⟨r1, r2, r3, r4⟩ := run_inv (R := RR w) hk1 hk (chA w) T
  have hDn : Dn (pr w T) := by
    rcases r4 with q | q
    · exact q.2
    · exfalso
      have : 0 < Fintype.card (RR w) := by omega
      obtain ⟨x⟩ := Fintype.card_pos_iff.1 this
      have h1 := q.pi.ta x
      rw [show (run (RR w) ((Kw w).card : ℤ) (chA w) T).act = ∅ from hT] at h1
      simp at h1
  obtain ⟨s, hs, x, hx⟩ := r3 a (all_of_done r1 r2 hDn a ha)
  obtain ⟨y, hy⟩ := x
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy
  refine ⟨s + 1, by omega, Fin.cast h.symm b, ?_⟩
  show (e.conf (s + 1) (Fin.cast h.symm b)).1.1 = v
  rw [(engine_inv w hw h e htime h0 hok s _).1, clk_eq hTm s hs, ← hav, ← hx]
  rfl

theorem oneInst_ok : parts_tree_global.instanceOk axes_tree_global oneInst :=
  MobilityMatters.Survey.CollaborativeExploration.Shared.oneInst_instanceOk_tree_global

/-- **[Cosson2024Potential] Thm 4.2 p.18**: `2 n / k + O(k D)` rounds on trees, over the global
view, at the row's pin. -/
theorem obligation_Cosson2024Potential_tree_global_3 :
    Claims.collaborative_exploration.obligation_Cosson2024Potential_tree_global_3_at_model := by
  let ua : parts_tree_global.UniformAlgo := ⟨potProgram, fun h => absurd h (by decide)⟩
  refine ⟨ua, ⟨oneInst, (composeU_admits _ _ _ _ ua _).2 oneInst_ok⟩, 896, ?_⟩
  intro w hadm
  have hw : parts_tree_global.instanceOk axes_tree_global w :=
    (composeU_admits _ _ _ _ ua _).1 hadm
  have hag : (potProgram.runProgram w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hTB : parts_tree_global.TimeBound axes_tree_global (potProgram.runAlgorithm w.team) w hag
      (2 * ((w.n + w.team - 1) / w.team) + 896 * (w.team * depth w) + 2) := by
    intro e htime h0 hok
    refine ⟨_, ?_, pot_explores w hw hag e htime h0 hok⟩
    rw [execDelay_of_FSync e htime]; omega
  refine ⟨?_, ⟨hag, _, hTB⟩, ?_⟩
  · refine ⟨hag, ⟨fun h => absurd h (by decide), pot_regBounded w hw⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide), ?_⟩
    intro h e htime h0 hok
    exact ⟨_, pot_explores w hw h e htime h0 hok⟩
  · refine (leastTime_le hag _ hTB).trans ?_
    show _ ≤ 2 * ((w.n + w.team - 1) / w.team) + 896 * (w.team * depth w) + 896
    omega

end MobilityMatters.Survey.CollaborativeExploration.Rows.Potential
