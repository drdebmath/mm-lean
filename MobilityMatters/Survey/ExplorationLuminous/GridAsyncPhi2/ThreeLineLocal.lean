module

public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncPerpetualChiralityPhi2
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Ring.Basic

@[expose] public section

/-!
# Local confinement on an unbounded line

| Source | Lean name | Status |
| --- | --- | --- |
| Model-specific argument for Bramas2026AsyncGrid, Theorem 3 (PDF p. 9), audit #240 | `lineAtMostTwo` | PROVED (abstract line model `LineRun`, wall-free) |
| Model-specific argument for Bramas2026AsyncGrid, Theorem 3 (PDF p. 9), audit #240 | `lineSeparatedThree` | PROVED (abstract line model `LineRun`, wall-free) |

The paper (PDF p. 9) gives only an exclusive ASYNC wall-free translation sketch; these are the
local adversary obligations of the model-specific route (tasks #604, #442) for the abstract line
SSYNC rules of this file: arbitrary starts, towers, frames chosen per robot and round, nonempty
activation sets and fairness.  Both theorems quantify over every `LineRule`; no simulation or search.

Proof outline.  `tll_tick` normalises a tick on `Set.univ` to `pos i + o_b(mv(rule V counts))`;
`tll_cnt_iso`, `tll_cnt_tower`, `tll_cnt_pair` identify the counts of an isolated robot, a robot
in an isolated tower, and a robot with one visible partner at offset `e`.  Runs are built from
two-configuration cycles with all robots active (`tll_cycle`, hence fair) after a finite prefix
(`tll_cons`), and transported along robot permutations (`tll_perm`) and the reflection
`x ↦ -x` with flipped frames (`tll_refl`).

* One robot: it stays or oscillates between `x` and `x + 1`.
* Two robots `x ≤ y` (`tll_core2`, bound `[x-1, y+1]`): isolated robots oscillate together or are
  frozen; a tower oscillates as one with identical frames; a visible pair at distance 1 or 2 is
  frozen if some mirrored frame choice gives no move, swaps (distance 1) or forms a tower
  (distance 2) if both can step inward, and otherwise (both always step away) expands once with
  mirrored frames and then bounces back (isolated robots move) or stays.
* Three robots, after sorting and possibly reflecting: a group `x ≤ y` and a singleton `z ≥ y + 3`
  (`tll_core3`, bound `[x-2, z+1]`).  If an isolated robot moves (`tll_A3`), the singleton
  oscillates between `z` and `z + 1` and a pair that always steps away expands only in the round
  where `z` steps right, so the separating gap stays at least 3.  If isolated robots cannot move
  (`tll_B3`, `tll_B2`), such a pair is made to expand by activating only its far member, until it
  separates (and freezes), stays, or contracts to a tower, which oscillates away from `z`.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

/-- A robot receives the available offsets and the number of robots at each offset. -/
abbrev LineRule := Set ℤ → (ℤ → ℕ) → ℤ

/-- An activated robot moves by one edge or stays. The frame can reverse the axis. -/
noncomputable def lineTick {k : ℕ} (nodes : Set ℤ) (rule : LineRule)
    (pos : Fin k → ℤ) (backward : Bool) (i : Fin k) : ℤ :=
  open Classical in
  let orient := fun d : ℤ => if backward then -d else d
  let visible : Set ℤ := {d | abs d ≤ 2 ∧ pos i + orient d ∈ nodes}
  let counts := fun d : ℤ =>
    (Finset.univ.filter (fun j => d ∈ visible ∧ pos j = pos i + orient d)).card
  let step := rule visible counts
  if (step = 1 ∨ step = -1) ∧ step ∈ visible then pos i + orient step else pos i

/-- A fair atomic execution with one frame and one activation choice per robot and round. -/
structure LineRun {k : ℕ} (nodes : Set ℤ) (rule : LineRule) (start : Fin k → ℤ) where
  pos : ℕ → Fin k → ℤ
  active : ℕ → Finset (Fin k)
  backward : ℕ → Fin k → Bool
  initial : pos 0 = start
  valid : ∀ t i, pos t i ∈ nodes
  nonempty : ∀ t, (active t).Nonempty
  step : ∀ t i, pos (t + 1) i =
    if i ∈ active t then lineTick nodes rule (pos t) (backward t i) i else pos t i
  fair : ∀ i t, ∃ u ≥ t, i ∈ active u

/-- The integer interval of nodes of a finite line. -/
def lineSegment (n : ℕ) : Set ℤ := Set.Ico 0 (n : ℤ)

/-- The frame orientation of an offset. -/
def tllO (b : Bool) (d : ℤ) : ℤ := if b then -d else d

/-- The effective move of a computed step. -/
def tllMv (s : ℤ) : ℤ := if s = 1 ∨ s = -1 then s else 0

/-- The visible offsets on the unbounded line. -/
def tllV : Set ℤ := {d | |d| ≤ 2}

/-- The counts seen by a robot at `p` with frame `b`. -/
def tllCnt {k : ℕ} (pos : Fin k → ℤ) (p : ℤ) (b : Bool) : ℤ → ℕ := fun d =>
  (Finset.univ.filter (fun j => -2 ≤ d ∧ d ≤ 2 ∧ pos j = p + tllO b d)).card

/-- View of an isolated robot. -/
def tllV1 : ℤ → ℕ := fun d => if d = 0 then 1 else 0

/-- View of a robot in an isolated tower of two. -/
def tllVT : ℤ → ℕ := fun d => if d = 0 then 2 else 0

/-- View of a robot whose only visible partner is at offset `e`. -/
def tllVP (e : ℤ) : ℤ → ℕ := fun d => if d = 0 ∨ d = e then 1 else 0

theorem tll_tick {k : ℕ} (rule : LineRule) (pos : Fin k → ℤ) (b : Bool) (i : Fin k) :
    lineTick Set.univ rule pos b i = pos i + tllO b (tllMv (rule tllV (tllCnt pos (pos i) b))) := by
  have hV : {d : ℤ | |d| ≤ 2 ∧ pos i + (if b then -d else d) ∈ (Set.univ : Set ℤ)} = tllV := by
    ext d; simp [tllV]
  have hC : (fun d : ℤ => (Finset.univ.filter (fun j => d ∈ {d : ℤ | |d| ≤ 2 ∧
      pos i + (if b then -d else d) ∈ (Set.univ : Set ℤ)} ∧
      pos j = pos i + (if b then -d else d))).card) = tllCnt pos (pos i) b := by
    funext d
    unfold tllCnt tllO
    congr 1
    ext j
    simp [abs_le, and_assoc]
  unfold lineTick
  simp only
  rw [hC]
  by_cases hc : (rule {d : ℤ | |d| ≤ 2 ∧ pos i + (if b then -d else d) ∈ (Set.univ : Set ℤ)}
      (tllCnt pos (pos i) b) = 1 ∨ rule {d : ℤ | |d| ≤ 2 ∧ pos i + (if b then -d else d) ∈
      (Set.univ : Set ℤ)} (tllCnt pos (pos i) b) = -1) ∧
      rule {d : ℤ | |d| ≤ 2 ∧ pos i + (if b then -d else d) ∈ (Set.univ : Set ℤ)}
      (tllCnt pos (pos i) b) ∈ {d : ℤ | |d| ≤ 2 ∧ pos i + (if b then -d else d) ∈ (Set.univ : Set ℤ)}
  · rw [ite_eq_left hc]
    rw [hV] at hc ⊢
    unfold tllMv tllO
    rw [ite_eq_left hc.1]
  · rw [ite_eq_right hc]
    rw [hV] at hc
    unfold tllMv
    by_cases h : rule tllV (tllCnt pos (pos i) b) = 1 ∨ rule tllV (tllCnt pos (pos i) b) = -1
    · exfalso; apply hc; refine ⟨h, ?_⟩
      rcases h with h | h <;> rw [h] <;> simp [tllV]
    · rw [ite_eq_right h]; cases b <;> simp [tllO]

theorem tll_mv_cases (s : ℤ) : tllMv s = 0 ∨ tllMv s = 1 ∨ tllMv s = -1 := by
  unfold tllMv; split_ifs with h
  · rcases h with h | h <;> simp [h]
  · simp

theorem tll_o_o (b : Bool) (d : ℤ) : tllO b (tllO b d) = d := by
  cases b <;> simp [tllO]

theorem tll_cnt_iso {k : ℕ} (pos : Fin k → ℤ) (i : Fin k) (b : Bool)
    (far : ∀ j, j ≠ i → pos j ≤ pos i - 3 ∨ pos i + 3 ≤ pos j) :
    tllCnt pos (pos i) b = tllV1 := by
  funext d
  unfold tllCnt tllV1
  split_ifs with hd
  · rw [Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hd]
    constructor
    · rintro ⟨-, -, h⟩
      by_contra hj
      have := far j hj
      cases b <;> simp [tllO] at h <;> omega
    · rintro rfl; simp [tllO]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ ⟨h1, h2, h3⟩
    by_cases hj : j = i
    · subst hj; cases b <;> simp [tllO] at h3 <;> omega
    · have := far j hj
      cases b <;> simp [tllO] at h3 <;> omega

theorem tll_cnt_tower {k : ℕ} (pos : Fin k → ℤ) (i j : Fin k) (b : Bool) (hij : j ≠ i)
    (hj : pos j = pos i)
    (far : ∀ l, l ≠ i → l ≠ j → pos l ≤ pos i - 3 ∨ pos i + 3 ≤ pos l) :
    tllCnt pos (pos i) b = tllVT := by
  funext d
  unfold tllCnt tllVT
  split_ifs with hd
  · rw [Finset.card_eq_two]
    refine ⟨i, j, hij.symm, ?_⟩
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, hd]
    constructor
    · rintro ⟨-, -, h⟩
      by_contra hl
      push Not at hl
      have := far l hl.1 hl.2
      cases b <;> simp [tllO] at h <;> omega
    · rintro (rfl | rfl) <;> simp [tllO, hj]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l _ ⟨h1, h2, h3⟩
    by_cases hl : l = i
    · subst hl; cases b <;> simp [tllO] at h3 <;> omega
    by_cases hl' : l = j
    · subst hl'; cases b <;> simp [tllO] at h3 <;> omega
    · have := far l hl hl'
      cases b <;> simp [tllO] at h3 <;> omega

theorem tll_cnt_pair {k : ℕ} (pos : Fin k → ℤ) (i j : Fin k) (b : Bool) (hij : j ≠ i) (e : ℤ)
    (he : e = 1 ∨ e = 2 ∨ e = -1 ∨ e = -2) (hj : pos j = pos i + tllO b e)
    (far : ∀ l, l ≠ i → l ≠ j → pos l ≤ pos i - 3 ∨ pos i + 3 ≤ pos l) :
    tllCnt pos (pos i) b = tllVP e := by
  funext d
  unfold tllCnt tllVP
  by_cases hd0 : d = 0
  · rw [ite_eq_left_iff.mpr (fun h => absurd (Or.inl hd0) h), Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hd0]
    constructor
    · rintro ⟨-, -, h⟩
      by_contra hl
      by_cases hl' : l = j
      · subst hl'; cases b <;> simp [tllO] at h hj <;> omega
      · have := far l hl hl'
        cases b <;> simp [tllO] at h <;> omega
    · rintro rfl; simp [tllO]
  by_cases hde : d = e
  · rw [ite_eq_left_iff.mpr (fun h => absurd (Or.inr hde) h), Finset.card_eq_one]
    refine ⟨j, ?_⟩
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hde]
    constructor
    · rintro ⟨-, -, h⟩
      by_contra hl
      by_cases hl' : l = i
      · subst hl'; cases b <;> simp [tllO] at h <;> omega
      · have := far l hl' hl
        cases b <;> simp [tllO] at h <;> omega
    · rintro rfl; refine ⟨?_, ?_, hj⟩ <;> omega
  · rw [ite_eq_right (by tauto), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l _ ⟨h1, h2, h3⟩
    by_cases hl : l = i
    · subst hl; cases b <;> simp [tllO] at h3 <;> omega
    by_cases hl' : l = j
    · subst hl'; cases b <;> simp [tllO] at h3 hj <;> omega
    · have := far l hl hl'
      cases b <;> simp [tllO] at h3 <;> omega

/-- Move value of an isolated robot. -/
noncomputable def tllM1 (rule : LineRule) : ℤ := tllMv (rule tllV tllV1)
/-- Move value of a robot in a tower. -/
noncomputable def tllMT (rule : LineRule) : ℤ := tllMv (rule tllV tllVT)
/-- Move value of a robot with partner at offset `e`. -/
noncomputable def tllMP (rule : LineRule) (e : ℤ) : ℤ := tllMv (rule tllV (tllVP e))

theorem tll_tick_iso {k : ℕ} (rule : LineRule) (pos : Fin k → ℤ) (i : Fin k) (b : Bool)
    (far : ∀ j, j ≠ i → pos j ≤ pos i - 3 ∨ pos i + 3 ≤ pos j) :
    lineTick Set.univ rule pos b i = pos i + tllO b (tllM1 rule) := by
  rw [tll_tick, tll_cnt_iso pos i b far]; rfl

theorem tll_tick_tower {k : ℕ} (rule : LineRule) (pos : Fin k → ℤ) (i j : Fin k) (b : Bool)
    (hij : j ≠ i) (hj : pos j = pos i)
    (far : ∀ l, l ≠ i → l ≠ j → pos l ≤ pos i - 3 ∨ pos i + 3 ≤ pos l) :
    lineTick Set.univ rule pos b i = pos i + tllO b (tllMT rule) := by
  rw [tll_tick, tll_cnt_tower pos i j b hij hj far]; rfl

theorem tll_tick_pair {k : ℕ} (rule : LineRule) (pos : Fin k → ℤ) (i j : Fin k) (b : Bool)
    (hij : j ≠ i) (e : ℤ) (he : e = 1 ∨ e = 2 ∨ e = -1 ∨ e = -2) (hj : pos j = pos i + e)
    (far : ∀ l, l ≠ i → l ≠ j → pos l ≤ pos i - 3 ∨ pos i + 3 ≤ pos l) :
    lineTick Set.univ rule pos b i = pos i + tllO b (tllMP rule (tllO b e)) := by
  have he' : tllO b e = 1 ∨ tllO b e = 2 ∨ tllO b e = -1 ∨ tllO b e = -2 := by
    cases b <;> simp [tllO] <;> omega
  rw [tll_tick, tll_cnt_pair pos i j b hij (tllO b e) he' (by rw [tll_o_o]; exact hj) far]; rfl

/-- Frame turning a nonzero move `m` into the displacement `δ`. -/
def tllFr (m δ : ℤ) : Bool := decide (m ≠ δ)

theorem tll_fr (m δ : ℤ) (hm : m = 1 ∨ m = -1) (hδ : δ = 1 ∨ δ = -1) :
    tllO (tllFr m δ) m = δ := by
  unfold tllFr tllO
  by_cases h : m = δ
  · simp [h]
  · simp [h]; omega

/-- A fair run from `start` keeping `Q` invariant. -/
def TllReach {k : ℕ} (rule : LineRule) (Q : (Fin k → ℤ) → Prop) (start : Fin k → ℤ) : Prop :=
  ∃ run : LineRun Set.univ rule start, ∀ t, Q (run.pos t)

theorem tll_cycle {k : ℕ} (hk : 0 < k) (rule : LineRule) (Q : (Fin k → ℤ) → Prop)
    (A B : Fin k → ℤ) (bA bB : Fin k → Bool)
    (hAB : ∀ i, lineTick Set.univ rule A (bA i) i = B i)
    (hBA : ∀ i, lineTick Set.univ rule B (bB i) i = A i) (hA : Q A) (hB : Q B) :
    TllReach rule Q A := by
  refine ⟨{ pos := fun t => if t % 2 = 0 then A else B
            active := fun _ => Finset.univ
            backward := fun t => if t % 2 = 0 then bA else bB
            initial := by simp
            valid := by simp
            nonempty := fun _ => ⟨⟨0, hk⟩, Finset.mem_univ _⟩
            step := ?_
            fair := fun i t => ⟨t, le_rfl, Finset.mem_univ _⟩ }, ?_⟩
  · intro t i
    simp only [Finset.mem_univ, ite_true]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · have h' : (t + 1) % 2 = 1 := by omega
      simp [h, h', hAB]
    · have h' : (t + 1) % 2 = 0 := by omega
      simp [h, h', hBA]
  · intro t; by_cases h : t % 2 = 0 <;> simp [h, hA, hB]

theorem tll_frozen {k : ℕ} (hk : 0 < k) (rule : LineRule) (Q : (Fin k → ℤ) → Prop)
    (A : Fin k → ℤ) (bA : Fin k → Bool)
    (hAA : ∀ i, lineTick Set.univ rule A (bA i) i = A i) (hA : Q A) : TllReach rule Q A :=
  tll_cycle hk rule Q A A bA bA hAA hAA hA hA

/-- Prepend one element to a sequence. -/
def tllCons {α : Type} (a : α) (f : ℕ → α) : ℕ → α
  | 0 => a
  | n + 1 => f n

theorem tll_cons {k : ℕ} (rule : LineRule) (Q : (Fin k → ℤ) → Prop) (A B : Fin k → ℤ)
    (act : Finset (Fin k)) (hact : act.Nonempty) (bA : Fin k → Bool)
    (hAB : ∀ i, (if i ∈ act then lineTick Set.univ rule A (bA i) i else A i) = B i)
    (hA : Q A) (hB : TllReach rule Q B) : TllReach rule Q A := by
  obtain ⟨r, hr⟩ := hB
  refine ⟨{ pos := tllCons A r.pos
            active := tllCons act r.active
            backward := tllCons bA r.backward
            initial := rfl
            valid := by simp
            nonempty := fun t => by cases t <;> simp [tllCons, hact, r.nonempty]
            step := ?_
            fair := ?_ }, ?_⟩
  · intro t i
    cases t with
    | zero =>
      show r.pos 0 i = _
      rw [r.initial, ← hAB i]; rfl
    | succ u => exact r.step u i
  · intro i t
    obtain ⟨u, hu, hi⟩ := r.fair i t
    exact ⟨u + 1, by omega, hi⟩
  · intro t; cases t with
    | zero => exact hA
    | succ u => exact hr u

theorem tll_perm {k : ℕ} (rule : LineRule) (start : Fin k → ℤ) (σ : Equiv.Perm (Fin k))
    (run' : LineRun Set.univ rule (start ∘ σ)) :
    ∃ run : LineRun Set.univ rule start, ∀ t i, run.pos t i = run'.pos t (σ.symm i) := by
  have htick : ∀ (p : Fin k → ℤ) (b : Bool) (i : Fin k),
      lineTick Set.univ rule (p ∘ σ.symm) b i = lineTick Set.univ rule p b (σ.symm i) := by
    intro p b i
    rw [tll_tick, tll_tick]
    have : tllCnt (p ∘ σ.symm) ((p ∘ σ.symm) i) b = tllCnt p (p (σ.symm i)) b := by
      funext d
      unfold tllCnt
      apply Finset.card_bij (fun j _ => σ.symm j)
      · intro j hj; simpa using hj
      · intro a _ b _ h; simpa using h
      · intro j hj
        refine ⟨σ j, ?_, by simp⟩
        simpa using hj
    rw [this]; rfl
  refine ⟨{ pos := fun t => run'.pos t ∘ σ.symm
            active := fun t => (run'.active t).map σ.toEmbedding
            backward := fun t => run'.backward t ∘ σ.symm
            initial := by funext i; simp [run'.initial]
            valid := by simp
            nonempty := fun t => (run'.nonempty t).map
            step := ?_
            fair := ?_ }, fun t i => rfl⟩
  · intro t i
    simp only [Function.comp, Finset.mem_map_equiv]
    rw [run'.step]
    split_ifs
    · have := htick (run'.pos t) (run'.backward t (σ.symm i)) i
      simpa [Function.comp] using this.symm
    · rfl
  · intro i t
    obtain ⟨u, hu, hi⟩ := run'.fair (σ.symm i) t
    exact ⟨u, hu, by simpa [Finset.mem_map_equiv] using hi⟩

theorem tll_refl {k : ℕ} (rule : LineRule) (start : Fin k → ℤ)
    (run' : LineRun Set.univ rule (fun i => -start i)) :
    ∃ run : LineRun Set.univ rule start, ∀ t i, run.pos t i = -run'.pos t i := by
  have htick : ∀ (p : Fin k → ℤ) (b : Bool) (i : Fin k),
      lineTick Set.univ rule (fun j => -p j) (!b) i = -lineTick Set.univ rule p b i := by
    intro p b i
    rw [tll_tick, tll_tick]
    have : tllCnt (fun j => -p j) (-p i) (!b) = tllCnt p (p i) b := by
      funext d
      unfold tllCnt
      congr 1
      ext j
      cases b <;> simp [tllO] <;> omega
    simp only [this]
    cases b <;> simp [tllO] <;> ring
  refine ⟨{ pos := fun t i => -run'.pos t i
            active := run'.active
            backward := fun t i => !run'.backward t i
            initial := by funext i; simp [run'.initial]
            valid := by simp
            nonempty := run'.nonempty
            step := ?_
            fair := run'.fair }, fun t i => rfl⟩
  intro t i
  show -run'.pos (t + 1) i = _
  rw [run'.step]
  split_ifs
  · exact (htick (run'.pos t) (run'.backward t i) i).symm
  · rfl

theorem tll_all3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption

theorem tll_all2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption

theorem tll_all1 {P : Fin 1 → Prop} (h0 : P 0) : ∀ i, P i := by
  intro i; fin_cases i; assumption

/-- All positions in an interval. -/
def tllBox {k : ℕ} (L U : ℤ) (c : Fin k → ℤ) : Prop := ∀ i, L ≤ c i ∧ c i ≤ U

theorem tll_box3 (L U x y z : ℤ) :
    tllBox L U ![x, y, z] ↔ L ≤ x ∧ x ≤ U ∧ L ≤ y ∧ y ≤ U ∧ L ≤ z ∧ z ≤ U := by
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp at h0 h1 h2; omega
  · intro h; refine tll_all3 ?_ ?_ ?_ <;> simp <;> omega

theorem tll_box2 (L U x y : ℤ) : tllBox L U ![x, y] ↔ L ≤ x ∧ x ≤ U ∧ L ≤ y ∧ y ≤ U := by
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1
    simp at h0 h1; omega
  · intro h; refine tll_all2 ?_ ?_ <;> simp <;> omega

theorem tll_box1 (L U x : ℤ) : tllBox L U ![x] ↔ L ≤ x ∧ x ≤ U := by
  constructor
  · intro h; have h0 := h 0; simpa using h0
  · intro h; refine tll_all1 ?_; simpa using h

theorem tll_mono {k : ℕ} (rule : LineRule) (Q Q' : (Fin k → ℤ) → Prop) (A : Fin k → ℤ)
    (h : TllReach rule Q A) (hQ : ∀ c, Q c → Q' c) : TllReach rule Q' A := by
  obtain ⟨r, hr⟩ := h; exact ⟨r, fun t => hQ _ (hr t)⟩

theorem tll_box_mono {k : ℕ} (rule : LineRule) (L U L' U' : ℤ) (A : Fin k → ℤ)
    (h : TllReach rule (tllBox L U) A) (hL : L' ≤ L) (hU : U ≤ U') :
    TllReach rule (tllBox L' U') A :=
  tll_mono rule _ _ A h (fun _ hc i => ⟨le_trans hL (hc i).1, le_trans (hc i).2 hU⟩)

theorem tll_o_false (d : ℤ) : tllO false d = d := rfl
theorem tll_o_true (d : ℤ) : tllO true d = -d := rfl

theorem tll_toward (rule : LineRule) (e : ℤ) (h0 : tllMP rule e ≠ 0)
    (h1 : tllMP rule (-e) ≠ 0) (h2 : ¬(tllMP rule e = -1 ∧ tllMP rule (-e) = 1)) :
    (∃ bl, tllO bl (tllMP rule (tllO bl e)) = 1) ∧
      ∃ br, tllO br (tllMP rule (tllO br (-e))) = -1 := by
  have ha := tll_mv_cases (rule tllV (tllVP e))
  have hb := tll_mv_cases (rule tllV (tllVP (-e)))
  change tllMP rule e = 0 ∨ tllMP rule e = 1 ∨ tllMP rule e = -1 at ha
  change tllMP rule (-e) = 0 ∨ tllMP rule (-e) = 1 ∨ tllMP rule (-e) = -1 at hb
  constructor
  · by_cases ha1 : tllMP rule e = 1
    · exact ⟨false, by simp [tllO, ha1]⟩
    · have hb1 : tllMP rule (-e) = -1 := by
        rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> simp_all
      exact ⟨true, by simp [tllO, hb1]⟩
  · by_cases hb1 : tllMP rule (-e) = -1
    · exact ⟨false, by simp [tllO, hb1]⟩
    · have ha1 : tllMP rule e = 1 := by
        rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> simp_all
      exact ⟨true, by simp [tllO, ha1]⟩

/-! Ticks of the concrete configurations. -/

theorem t3_iso0 (rule : LineRule) (x y z : ℤ) (b : Bool) (h1 : x + 3 ≤ y ∨ y + 3 ≤ x)
    (h2 : x + 3 ≤ z ∨ z + 3 ≤ x) :
    lineTick Set.univ rule ![x, y, z] b 0 = x + tllO b (tllM1 rule) := by
  rw [tll_tick_iso rule _ 0 b]
  · rfl
  · intro j hj; fin_cases j <;> simp_all <;> omega

theorem t3_iso1 (rule : LineRule) (x y z : ℤ) (b : Bool) (h1 : x + 3 ≤ y ∨ y + 3 ≤ x)
    (h2 : y + 3 ≤ z ∨ z + 3 ≤ y) :
    lineTick Set.univ rule ![x, y, z] b 1 = y + tllO b (tllM1 rule) := by
  rw [tll_tick_iso rule _ 1 b]
  · rfl
  · intro j hj; fin_cases j <;> simp_all <;> omega

theorem t3_iso2 (rule : LineRule) (x y z : ℤ) (b : Bool) (h1 : x + 3 ≤ z ∨ z + 3 ≤ x)
    (h2 : y + 3 ≤ z ∨ z + 3 ≤ y) :
    lineTick Set.univ rule ![x, y, z] b 2 = z + tllO b (tllM1 rule) := by
  rw [tll_tick_iso rule _ 2 b]
  · rfl
  · intro j hj; fin_cases j <;> simp_all <;> omega

theorem t3_tow0 (rule : LineRule) (x y z : ℤ) (b : Bool) (h1 : y = x)
    (h2 : x + 3 ≤ z ∨ z + 3 ≤ x) :
    lineTick Set.univ rule ![x, y, z] b 0 = x + tllO b (tllMT rule) := by
  rw [tll_tick_tower rule _ 0 1 b (by decide) (by simpa using h1)]
  · rfl
  · intro l hl hl'; fin_cases l <;> (simp_all; try omega)

theorem t3_tow1 (rule : LineRule) (x y z : ℤ) (b : Bool) (h1 : y = x)
    (h2 : y + 3 ≤ z ∨ z + 3 ≤ y) :
    lineTick Set.univ rule ![x, y, z] b 1 = y + tllO b (tllMT rule) := by
  rw [tll_tick_tower rule _ 1 0 b (by decide) (by simpa using h1.symm)]
  · rfl
  · intro l hl hl'; fin_cases l <;> (simp_all; try omega)

theorem t3_pair0 (rule : LineRule) (x y z : ℤ) (b : Bool) (e : ℤ)
    (he : e = 1 ∨ e = 2 ∨ e = -1 ∨ e = -2) (h1 : y = x + e)
    (h2 : x + 3 ≤ z ∨ z + 3 ≤ x) :
    lineTick Set.univ rule ![x, y, z] b 0 = x + tllO b (tllMP rule (tllO b e)) := by
  rw [tll_tick_pair rule _ 0 1 b (by decide) e he (by simpa using h1)]
  · rfl
  · intro l hl hl'; fin_cases l <;> (simp_all; try omega)

theorem t3_pair1 (rule : LineRule) (x y z : ℤ) (b : Bool) (e : ℤ)
    (he : e = 1 ∨ e = 2 ∨ e = -1 ∨ e = -2) (h1 : y = x + e)
    (h2 : y + 3 ≤ z ∨ z + 3 ≤ y) :
    lineTick Set.univ rule ![x, y, z] b 1 = y + tllO b (tllMP rule (tllO b (-e))) := by
  rw [tll_tick_pair rule _ 1 0 b (by decide) (-e) (by omega) (by simp; omega)]
  · rfl
  · intro l hl hl'; fin_cases l <;> (simp_all; try omega)

theorem t2_iso0 (rule : LineRule) (x y : ℤ) (b : Bool) (h1 : x + 3 ≤ y ∨ y + 3 ≤ x) :
    lineTick Set.univ rule ![x, y] b 0 = x + tllO b (tllM1 rule) := by
  rw [tll_tick_iso rule _ 0 b]
  · rfl
  · intro j hj; fin_cases j <;> (simp_all; try omega)

theorem t2_iso1 (rule : LineRule) (x y : ℤ) (b : Bool) (h1 : x + 3 ≤ y ∨ y + 3 ≤ x) :
    lineTick Set.univ rule ![x, y] b 1 = y + tllO b (tllM1 rule) := by
  rw [tll_tick_iso rule _ 1 b]
  · rfl
  · intro j hj; fin_cases j <;> (simp_all; try omega)

theorem t2_tow0 (rule : LineRule) (x y : ℤ) (b : Bool) (h1 : y = x) :
    lineTick Set.univ rule ![x, y] b 0 = x + tllO b (tllMT rule) := by
  rw [tll_tick_tower rule _ 0 1 b (by decide) (by simpa using h1)]
  · rfl
  · intro l hl hl'; fin_cases l <;> simp_all

theorem t2_tow1 (rule : LineRule) (x y : ℤ) (b : Bool) (h1 : y = x) :
    lineTick Set.univ rule ![x, y] b 1 = y + tllO b (tllMT rule) := by
  rw [tll_tick_tower rule _ 1 0 b (by decide) (by simpa using h1.symm)]
  · rfl
  · intro l hl hl'; fin_cases l <;> simp_all

theorem t2_pair0 (rule : LineRule) (x y : ℤ) (b : Bool) (e : ℤ)
    (he : e = 1 ∨ e = 2 ∨ e = -1 ∨ e = -2) (h1 : y = x + e) :
    lineTick Set.univ rule ![x, y] b 0 = x + tllO b (tllMP rule (tllO b e)) := by
  rw [tll_tick_pair rule _ 0 1 b (by decide) e he (by simpa using h1)]
  · rfl
  · intro l hl hl'; fin_cases l <;> simp_all

theorem t2_pair1 (rule : LineRule) (x y : ℤ) (b : Bool) (e : ℤ)
    (he : e = 1 ∨ e = 2 ∨ e = -1 ∨ e = -2) (h1 : y = x + e) :
    lineTick Set.univ rule ![x, y] b 1 = y + tllO b (tllMP rule (tllO b (-e))) := by
  rw [tll_tick_pair rule _ 1 0 b (by decide) (-e) (by omega) (by simp; omega)]
  · rfl
  · intro l hl hl'; fin_cases l <;> simp_all

theorem t1_iso (rule : LineRule) (x : ℤ) (b : Bool) :
    lineTick Set.univ rule ![x] b 0 = x + tllO b (tllM1 rule) := by
  rw [tll_tick_iso rule _ 0 b]
  · rfl
  · intro j hj; fin_cases j; simp at hj

theorem tll_m1_cases (rule : LineRule) : tllM1 rule = 0 ∨ (tllM1 rule = 1 ∨ tllM1 rule = -1) := by
  have := tll_mv_cases (rule tllV tllV1); unfold tllM1; omega

theorem tll_mT_cases (rule : LineRule) : tllMT rule = 0 ∨ (tllMT rule = 1 ∨ tllMT rule = -1) := by
  have := tll_mv_cases (rule tllV tllVT); unfold tllMT; omega

theorem tll_cons_all {k : ℕ} (hk : 0 < k) (rule : LineRule) (Q : (Fin k → ℤ) → Prop)
    (A B : Fin k → ℤ) (bA : Fin k → Bool)
    (hAB : ∀ i, lineTick Set.univ rule A (bA i) i = B i)
    (hA : Q A) (hB : TllReach rule Q B) : TllReach rule Q A :=
  tll_cons rule Q A B Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩ bA
    (fun i => by rw [ite_eq_left (Finset.mem_univ i)]; exact hAB i) hA hB

/-! One robot. -/

theorem tll_core1 (rule : LineRule) (x : ℤ) : TllReach rule (tllBox x (x + 1)) ![x] := by
  rcases tll_m1_cases rule with h0 | hm
  · exact tll_frozen (by norm_num) rule _ ![x] ![false]
      (tll_all1 (by rw [t1_iso]; simp [h0, tllO])) (by rw [tll_box1]; omega)
  · have f1 := tll_fr _ 1 hm (Or.inl rfl)
    have f2 := tll_fr _ (-1) hm (Or.inr rfl)
    exact tll_cycle (by norm_num) rule _ ![x] ![x + 1] ![tllFr (tllM1 rule) 1]
      ![tllFr (tllM1 rule) (-1)] (tll_all1 (by rw [t1_iso]; simp [f1]))
      (tll_all1 (by rw [t1_iso]; simp [f2])) (by rw [tll_box1]; omega) (by rw [tll_box1]; omega)

/-! Two robots. -/

theorem tll_tower2 (rule : LineRule) (Q : (Fin 2 → ℤ) → Prop) (p δ : ℤ) (hδ : δ = 1 ∨ δ = -1)
    (h1 : Q ![p, p]) (h2 : Q ![p + δ, p + δ]) : TllReach rule Q ![p, p] := by
  rcases tll_mT_cases rule with h0 | hm
  · exact tll_frozen (by norm_num) rule _ ![p, p] ![false, false]
      (tll_all2 (by rw [t2_tow0 _ _ _ _ rfl]; simp [h0, tllO])
        (by rw [t2_tow1 _ _ _ _ rfl]; simp [h0, tllO])) h1
  · have f1 := tll_fr _ δ hm hδ
    have f2 := tll_fr _ (-δ) hm (by omega)
    exact tll_cycle (by norm_num) rule _ ![p, p] ![p + δ, p + δ]
      ![tllFr (tllMT rule) δ, tllFr (tllMT rule) δ] ![tllFr (tllMT rule) (-δ), tllFr (tllMT rule) (-δ)]
      (tll_all2 (by rw [t2_tow0 _ _ _ _ rfl]; simp [f1]) (by rw [t2_tow1 _ _ _ _ rfl]; simp [f1]))
      (tll_all2 (by rw [t2_tow0 _ _ _ _ rfl]; simp [f2]) (by rw [t2_tow1 _ _ _ _ rfl]; simp [f2]))
      h1 h2

theorem tll_core2 (rule : LineRule) (x y : ℤ) (hxy : x ≤ y) :
    TllReach rule (tllBox (x - 1) (y + 1)) ![x, y] := by
  by_cases hiso : x + 3 ≤ y
  · rcases tll_m1_cases rule with h0 | hm
    · exact tll_frozen (by norm_num) rule _ ![x, y] ![false, false]
        (tll_all2 (by rw [t2_iso0 _ _ _ _ (by omega)]; simp [h0, tllO])
          (by rw [t2_iso1 _ _ _ _ (by omega)]; simp [h0, tllO])) (by rw [tll_box2]; omega)
    · have f1 := tll_fr _ 1 hm (Or.inl rfl)
      have f2 := tll_fr _ (-1) hm (Or.inr rfl)
      exact tll_cycle (by norm_num) rule _ ![x, y] ![x + 1, y + 1]
        ![tllFr (tllM1 rule) 1, tllFr (tllM1 rule) 1] ![tllFr (tllM1 rule) (-1), tllFr (tllM1 rule) (-1)]
        (tll_all2 (by rw [t2_iso0 _ _ _ _ (by omega)]; simp [f1])
          (by rw [t2_iso1 _ _ _ _ (by omega)]; simp [f1]))
        (tll_all2 (by rw [t2_iso0 _ _ _ _ (by omega)]; simp [f2])
          (by rw [t2_iso1 _ _ _ _ (by omega)]; simp [f2]))
        (by rw [tll_box2]; omega) (by rw [tll_box2]; omega)
  by_cases htow : y = x
  · rw [htow]
    exact tll_tower2 rule _ x 1 (Or.inl rfl) (by rw [tll_box2]; omega) (by rw [tll_box2]; omega)
  obtain ⟨e, he, rfl⟩ : ∃ e, (e = 1 ∨ e = 2) ∧ y = x + e := ⟨y - x, by omega, by omega⟩
  have he' : e = 1 ∨ e = 2 ∨ e = -1 ∨ e = -2 := by omega
  by_cases hA0 : tllMP rule e = 0
  · exact tll_frozen (by norm_num) rule _ ![x, x + e] ![false, true]
      (tll_all2 (by rw [t2_pair0 _ _ _ _ e he' rfl]; simp [tllO, hA0])
        (by rw [t2_pair1 _ _ _ _ e he' rfl]; simp [tllO, hA0])) (by rw [tll_box2]; omega)
  by_cases hB0 : tllMP rule (-e) = 0
  · exact tll_frozen (by norm_num) rule _ ![x, x + e] ![true, false]
      (tll_all2 (by rw [t2_pair0 _ _ _ _ e he' rfl]; simp [tllO, hB0])
        (by rw [t2_pair1 _ _ _ _ e he' rfl]; simp [tllO, hB0])) (by rw [tll_box2]; omega)
  by_cases haway : tllMP rule e = -1 ∧ tllMP rule (-e) = 1
  · have hAB : ∀ i, lineTick Set.univ rule ![x, x + e] (![false, false] i) i = ![x - 1, x + e + 1] i :=
      tll_all2 (by rw [t2_pair0 _ _ _ _ e he' rfl]; simp [tllO, haway.1]; omega)
        (by rw [t2_pair1 _ _ _ _ e he' rfl]; simp [tllO, haway.2])
    rcases tll_m1_cases rule with h0 | hm
    · exact tll_cons_all (by norm_num) rule _ _ _ _ hAB (by rw [tll_box2]; omega)
        (tll_frozen (by norm_num) rule _ _ ![false, false]
          (tll_all2 (by rw [t2_iso0 _ _ _ _ (by omega)]; simp [h0, tllO])
            (by rw [t2_iso1 _ _ _ _ (by omega)]; simp [h0, tllO])) (by rw [tll_box2]; omega))
    · have f1 := tll_fr _ 1 hm (Or.inl rfl)
      have f2 := tll_fr _ (-1) hm (Or.inr rfl)
      exact tll_cycle (by norm_num) rule _ _ _ _ ![tllFr (tllM1 rule) 1, tllFr (tllM1 rule) (-1)] hAB
        (tll_all2 (by rw [t2_iso0 _ _ _ _ (by omega)]; simp [f1])
          (by rw [t2_iso1 _ _ _ _ (by omega)]; simp [f2]))
        (by rw [tll_box2]; omega) (by rw [tll_box2]; omega)
  obtain ⟨⟨bl, hbl⟩, ⟨br, hbr⟩⟩ := tll_toward rule e hA0 hB0 haway
  rcases he with rfl | rfl
  · exact tll_cycle (by norm_num) rule _ ![x, x + 1] ![x + 1, x] ![bl, br] ![br, bl]
      (tll_all2 (by rw [t2_pair0 _ _ _ _ 1 (by norm_num) rfl]; simp [hbl])
        (by rw [t2_pair1 _ _ _ _ 1 (by norm_num) rfl]; simp [hbr]))
      (tll_all2 (by rw [t2_pair0 _ _ _ _ (-1) (by norm_num) (by ring)]; simp [hbr])
        (by rw [t2_pair1 _ _ _ _ (-1) (by norm_num) (by ring), neg_neg]; simp [hbl]))
      (by rw [tll_box2]; omega) (by rw [tll_box2]; omega)
  · exact tll_cons_all (by norm_num) rule _ ![x, x + 2] ![x + 1, x + 1] ![bl, br]
      (tll_all2 (by rw [t2_pair0 _ _ _ _ 2 (by norm_num) rfl]; simp [hbl])
        (by rw [t2_pair1 _ _ _ _ 2 (by norm_num) rfl]; simp [hbr]; ring))
      (by rw [tll_box2]; omega)
      (tll_tower2 rule _ (x + 1) 1 (Or.inl rfl) (by rw [tll_box2]; omega) (by rw [tll_box2]; omega))

/-! Three robots: a pair (robots `0`, `1`) and a singleton (robot `2`) on its right. -/

theorem tll_towerA (rule : LineRule) (Q : (Fin 3 → ℤ) → Prop)
    (hm : tllM1 rule = 1 ∨ tllM1 rule = -1) (p z δ : ℤ) (hδ : δ = 1 ∨ δ = -1)
    (hz1 : p + 3 ≤ z) (hz2 : p + 3 ≤ z + δ) (h1 : Q ![p, p, z]) (h2 : Q ![p + δ, p + δ, z + δ])
    (h3 : Q ![p, p, z + δ]) : TllReach rule Q ![p, p, z] := by
  have f1 := tll_fr _ δ hm hδ
  have f2 := tll_fr _ (-δ) hm (by omega)
  rcases tll_mT_cases rule with h0 | hT
  · exact tll_cycle (by norm_num) rule _ ![p, p, z] ![p, p, z + δ]
      ![false, false, tllFr (tllM1 rule) δ] ![false, false, tllFr (tllM1 rule) (-δ)]
      (tll_all3 (by rw [t3_tow0 _ _ _ _ _ rfl (by omega)]; simp [h0, tllO])
        (by rw [t3_tow1 _ _ _ _ _ rfl (by omega)]; simp [h0, tllO])
        (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [f1]))
      (tll_all3 (by rw [t3_tow0 _ _ _ _ _ rfl (by omega)]; simp [h0, tllO])
        (by rw [t3_tow1 _ _ _ _ _ rfl (by omega)]; simp [h0, tllO])
        (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [f2])) h1 h3
  · have g1 := tll_fr _ δ hT hδ
    have g2 := tll_fr _ (-δ) hT (by omega)
    exact tll_cycle (by norm_num) rule _ ![p, p, z] ![p + δ, p + δ, z + δ]
      ![tllFr (tllMT rule) δ, tllFr (tllMT rule) δ, tllFr (tllM1 rule) δ]
      ![tllFr (tllMT rule) (-δ), tllFr (tllMT rule) (-δ), tllFr (tllM1 rule) (-δ)]
      (tll_all3 (by rw [t3_tow0 _ _ _ _ _ rfl (by omega)]; simp [g1])
        (by rw [t3_tow1 _ _ _ _ _ rfl (by omega)]; simp [g1])
        (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [f1]))
      (tll_all3 (by rw [t3_tow0 _ _ _ _ _ rfl (by omega)]; simp [g2])
        (by rw [t3_tow1 _ _ _ _ _ rfl (by omega)]; simp [g2])
        (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [f2])) h1 h2

theorem tll_towerB (rule : LineRule) (Q : (Fin 3 → ℤ) → Prop) (h00 : tllM1 rule = 0)
    (p z δ : ℤ) (hδ : δ = 1 ∨ δ = -1) (hz1 : p + 3 ≤ z) (hz2 : p + δ + 3 ≤ z)
    (h1 : Q ![p, p, z]) (h2 : Q ![p + δ, p + δ, z]) : TllReach rule Q ![p, p, z] := by
  rcases tll_mT_cases rule with h0 | hT
  · exact tll_frozen (by norm_num) rule _ ![p, p, z] ![false, false, false]
      (tll_all3 (by rw [t3_tow0 _ _ _ _ _ rfl (by omega)]; simp [h0, tllO])
        (by rw [t3_tow1 _ _ _ _ _ rfl (by omega)]; simp [h0, tllO])
        (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [h00, tllO])) h1
  · have g1 := tll_fr _ δ hT hδ
    have g2 := tll_fr _ (-δ) hT (by omega)
    exact tll_cycle (by norm_num) rule _ ![p, p, z] ![p + δ, p + δ, z]
      ![tllFr (tllMT rule) δ, tllFr (tllMT rule) δ, false]
      ![tllFr (tllMT rule) (-δ), tllFr (tllMT rule) (-δ), false]
      (tll_all3 (by rw [t3_tow0 _ _ _ _ _ rfl (by omega)]; simp [g1])
        (by rw [t3_tow1 _ _ _ _ _ rfl (by omega)]; simp [g1])
        (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [h00, tllO]))
      (tll_all3 (by rw [t3_tow0 _ _ _ _ _ rfl (by omega)]; simp [g2])
        (by rw [t3_tow1 _ _ _ _ _ rfl (by omega)]; simp [g2])
        (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [h00, tllO])) h1 h2

theorem tll_A3 (rule : LineRule) (hm : tllM1 rule = 1 ∨ tllM1 rule = -1) (x y z : ℤ)
    (hxy : x ≤ y) (hyz : y + 3 ≤ z) : TllReach rule (tllBox (x - 2) (z + 1)) ![x, y, z] := by
  have f1 := tll_fr _ 1 hm (Or.inl rfl)
  have f2 := tll_fr _ (-1) hm (Or.inr rfl)
  by_cases hiso : x + 3 ≤ y
  · exact tll_cycle (by norm_num) rule _ ![x, y, z] ![x + 1, y + 1, z + 1]
      ![tllFr (tllM1 rule) 1, tllFr (tllM1 rule) 1, tllFr (tllM1 rule) 1]
      ![tllFr (tllM1 rule) (-1), tllFr (tllM1 rule) (-1), tllFr (tllM1 rule) (-1)]
      (tll_all3 (by rw [t3_iso0 _ _ _ _ _ (by omega) (by omega)]; simp [f1])
        (by rw [t3_iso1 _ _ _ _ _ (by omega) (by omega)]; simp [f1])
        (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [f1]))
      (tll_all3 (by rw [t3_iso0 _ _ _ _ _ (by omega) (by omega)]; simp [f2])
        (by rw [t3_iso1 _ _ _ _ _ (by omega) (by omega)]; simp [f2])
        (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [f2]))
      (by rw [tll_box3]; omega) (by rw [tll_box3]; omega)
  by_cases htow : y = x
  · rw [htow]
    exact tll_towerA rule _ hm x z 1 (Or.inl rfl) (by omega) (by omega) (by rw [tll_box3]; omega)
      (by rw [tll_box3]; omega) (by rw [tll_box3]; omega)
  obtain ⟨e, he, rfl⟩ : ∃ e, (e = 1 ∨ e = 2) ∧ y = x + e := ⟨y - x, by omega, by omega⟩
  have he' : e = 1 ∨ e = 2 ∨ e = -1 ∨ e = -2 := by omega
  by_cases hA0 : tllMP rule e = 0
  · exact tll_cycle (by norm_num) rule _ ![x, x + e, z] ![x, x + e, z + 1]
      ![false, true, tllFr (tllM1 rule) 1] ![false, true, tllFr (tllM1 rule) (-1)]
      (tll_all3 (by rw [t3_pair0 _ _ _ _ _ e he' rfl (by omega)]; simp [tllO, hA0])
        (by rw [t3_pair1 _ _ _ _ _ e he' rfl (by omega)]; simp [tllO, hA0])
        (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [f1]))
      (tll_all3 (by rw [t3_pair0 _ _ _ _ _ e he' rfl (by omega)]; simp [tllO, hA0])
        (by rw [t3_pair1 _ _ _ _ _ e he' rfl (by omega)]; simp [tllO, hA0])
        (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [f2]))
      (by rw [tll_box3]; omega) (by rw [tll_box3]; omega)
  by_cases hB0 : tllMP rule (-e) = 0
  · exact tll_cycle (by norm_num) rule _ ![x, x + e, z] ![x, x + e, z + 1]
      ![true, false, tllFr (tllM1 rule) 1] ![true, false, tllFr (tllM1 rule) (-1)]
      (tll_all3 (by rw [t3_pair0 _ _ _ _ _ e he' rfl (by omega)]; simp [tllO, hB0])
        (by rw [t3_pair1 _ _ _ _ _ e he' rfl (by omega)]; simp [tllO, hB0])
        (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [f1]))
      (tll_all3 (by rw [t3_pair0 _ _ _ _ _ e he' rfl (by omega)]; simp [tllO, hB0])
        (by rw [t3_pair1 _ _ _ _ _ e he' rfl (by omega)]; simp [tllO, hB0])
        (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [f2]))
      (by rw [tll_box3]; omega) (by rw [tll_box3]; omega)
  by_cases haway : tllMP rule e = -1 ∧ tllMP rule (-e) = 1
  · exact tll_cycle (by norm_num) rule _ ![x, x + e, z] ![x - 1, x + e + 1, z + 1]
      ![false, false, tllFr (tllM1 rule) 1]
      ![tllFr (tllM1 rule) 1, tllFr (tllM1 rule) (-1), tllFr (tllM1 rule) (-1)]
      (tll_all3 (by rw [t3_pair0 _ _ _ _ _ e he' rfl (by omega)]; simp [tllO, haway.1]; omega)
        (by rw [t3_pair1 _ _ _ _ _ e he' rfl (by omega)]; simp [tllO, haway.2])
        (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [f1]))
      (tll_all3 (by rw [t3_iso0 _ _ _ _ _ (by omega) (by omega)]; simp [f1])
        (by rw [t3_iso1 _ _ _ _ _ (by omega) (by omega)]; simp [f2])
        (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [f2]))
      (by rw [tll_box3]; omega) (by rw [tll_box3]; omega)
  obtain ⟨⟨bl, hbl⟩, ⟨br, hbr⟩⟩ := tll_toward rule e hA0 hB0 haway
  rcases he with rfl | rfl
  · exact tll_cycle (by norm_num) rule _ ![x, x + 1, z] ![x + 1, x, z + 1]
      ![bl, br, tllFr (tllM1 rule) 1] ![br, bl, tllFr (tllM1 rule) (-1)]
      (tll_all3 (by rw [t3_pair0 _ _ _ _ _ 1 (by norm_num) rfl (by omega)]; simp [hbl])
        (by rw [t3_pair1 _ _ _ _ _ 1 (by norm_num) rfl (by omega)]; simp [hbr])
        (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [f1]))
      (tll_all3 (by rw [t3_pair0 _ _ _ _ _ (-1) (by norm_num) (by ring) (by omega)]; simp [hbr])
        (by rw [t3_pair1 _ _ _ _ _ (-1) (by norm_num) (by ring) (by omega), neg_neg]; simp [hbl])
        (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [f2]))
      (by rw [tll_box3]; omega) (by rw [tll_box3]; omega)
  · exact tll_cons_all (by norm_num) rule _ ![x, x + 2, z] ![x + 1, x + 1, z + 1]
      ![bl, br, tllFr (tllM1 rule) 1]
      (tll_all3 (by rw [t3_pair0 _ _ _ _ _ 2 (by norm_num) rfl (by omega)]; simp [hbl])
        (by rw [t3_pair1 _ _ _ _ _ 2 (by norm_num) rfl (by omega)]; simp [hbr]; ring)
        (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [f1]))
      (by rw [tll_box3]; omega)
      (tll_towerA rule _ hm (x + 1) (z + 1) (-1) (Or.inr rfl) (by omega) (by omega)
        (by rw [tll_box3]; omega) (by rw [tll_box3]; omega) (by rw [tll_box3]; omega))

theorem tll_B2 (rule : LineRule) (h00 : tllM1 rule = 0) (x y z : ℤ) (hy : y = x + 2)
    (hz : x + 5 ≤ z) : TllReach rule (tllBox (x - 1) z) ![x, y, z] := by
  subst hy
  have he' : (2 : ℤ) = 1 ∨ (2 : ℤ) = 2 ∨ (2 : ℤ) = -1 ∨ (2 : ℤ) = -2 := by norm_num
  by_cases hA0 : tllMP rule 2 = 0
  · exact tll_frozen (by norm_num) rule _ ![x, x + 2, z] ![false, true, false]
      (tll_all3 (by rw [t3_pair0 _ _ _ _ _ 2 he' rfl (by omega)]; simp [tllO, hA0])
        (by rw [t3_pair1 _ _ _ _ _ 2 he' rfl (by omega)]; simp [tllO, hA0])
        (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [h00, tllO]))
      (by rw [tll_box3]; omega)
  by_cases hB0 : tllMP rule (-2) = 0
  · exact tll_frozen (by norm_num) rule _ ![x, x + 2, z] ![true, false, false]
      (tll_all3 (by rw [t3_pair0 _ _ _ _ _ 2 he' rfl (by omega)]; simp [tllO, hB0])
        (by rw [t3_pair1 _ _ _ _ _ 2 he' rfl (by omega)]; simp [tllO, hB0])
        (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [h00, tllO]))
      (by rw [tll_box3]; omega)
  by_cases haway : tllMP rule 2 = -1 ∧ tllMP rule (-2) = 1
  · refine tll_cons rule _ ![x, x + 2, z] ![x - 1, x + 2, z] {0} (by simp)
      ![false, false, false] (tll_all3 ?_ ?_ ?_) (by rw [tll_box3]; omega)
      (tll_frozen (by norm_num) rule _ _ ![false, false, false]
        (tll_all3 (by rw [t3_iso0 _ _ _ _ _ (by omega) (by omega)]; simp [h00, tllO])
          (by rw [t3_iso1 _ _ _ _ _ (by omega) (by omega)]; simp [h00, tllO])
          (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [h00, tllO]))
        (by rw [tll_box3]; omega))
    · rw [ite_eq_left (Finset.mem_singleton_self _), t3_pair0 _ _ _ _ _ 2 he' rfl (by omega)]
      simp [tllO, haway.1]; omega
    · rw [ite_eq_right (by decide)]; rfl
    · rw [ite_eq_right (by decide)]; rfl
  obtain ⟨⟨bl, hbl⟩, ⟨br, hbr⟩⟩ := tll_toward rule 2 hA0 hB0 haway
  exact tll_cons_all (by norm_num) rule _ ![x, x + 2, z] ![x + 1, x + 1, z] ![bl, br, false]
    (tll_all3 (by rw [t3_pair0 _ _ _ _ _ 2 (by norm_num) rfl (by omega)]; simp [hbl])
      (by rw [t3_pair1 _ _ _ _ _ 2 (by norm_num) rfl (by omega)]; simp [hbr]; ring)
      (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [h00, tllO]))
    (by rw [tll_box3]; omega)
    (tll_towerB rule _ h00 (x + 1) z (-1) (Or.inr rfl) (by omega) (by omega)
      (by rw [tll_box3]; omega) (by rw [tll_box3]; omega))

theorem tll_B3 (rule : LineRule) (h00 : tllM1 rule = 0) (x y z : ℤ)
    (hxy : x ≤ y) (hyz : y + 3 ≤ z) : TllReach rule (tllBox (x - 2) (z + 1)) ![x, y, z] := by
  by_cases hiso : x + 3 ≤ y
  · exact tll_frozen (by norm_num) rule _ ![x, y, z] ![false, false, false]
      (tll_all3 (by rw [t3_iso0 _ _ _ _ _ (by omega) (by omega)]; simp [h00, tllO])
        (by rw [t3_iso1 _ _ _ _ _ (by omega) (by omega)]; simp [h00, tllO])
        (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [h00, tllO]))
      (by rw [tll_box3]; omega)
  by_cases htow : y = x
  · rw [htow]
    exact tll_towerB rule _ h00 x z (-1) (Or.inr rfl) (by omega) (by omega)
      (by rw [tll_box3]; omega) (by rw [tll_box3]; omega)
  by_cases h2 : y = x + 2
  · exact tll_box_mono rule _ _ _ _ _ (tll_B2 rule h00 x y z h2 (by omega)) (by omega) (by omega)
  have hy : y = x + 1 := by omega
  subst hy
  have he' : (1 : ℤ) = 1 ∨ (1 : ℤ) = 2 ∨ (1 : ℤ) = -1 ∨ (1 : ℤ) = -2 := by norm_num
  by_cases hA0 : tllMP rule 1 = 0
  · exact tll_frozen (by norm_num) rule _ ![x, x + 1, z] ![false, true, false]
      (tll_all3 (by rw [t3_pair0 _ _ _ _ _ 1 he' rfl (by omega)]; simp [tllO, hA0])
        (by rw [t3_pair1 _ _ _ _ _ 1 he' rfl (by omega)]; simp [tllO, hA0])
        (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [h00, tllO]))
      (by rw [tll_box3]; omega)
  by_cases hB0 : tllMP rule (-1) = 0
  · exact tll_frozen (by norm_num) rule _ ![x, x + 1, z] ![true, false, false]
      (tll_all3 (by rw [t3_pair0 _ _ _ _ _ 1 he' rfl (by omega)]; simp [tllO, hB0])
        (by rw [t3_pair1 _ _ _ _ _ 1 he' rfl (by omega)]; simp [tllO, hB0])
        (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [h00, tllO]))
      (by rw [tll_box3]; omega)
  by_cases haway : tllMP rule 1 = -1 ∧ tllMP rule (-1) = 1
  · refine tll_cons rule _ ![x, x + 1, z] ![x - 1, x + 1, z] {0} (by simp)
      ![false, false, false] (tll_all3 ?_ ?_ ?_) (by rw [tll_box3]; omega)
      (tll_box_mono rule _ _ _ _ _ (tll_B2 rule h00 (x - 1) (x + 1) z (by ring) (by omega))
        (by omega) (by omega))
    · rw [ite_eq_left (Finset.mem_singleton_self _), t3_pair0 _ _ _ _ _ 1 he' rfl (by omega)]
      simp [tllO, haway.1]; omega
    · rw [ite_eq_right (by decide)]; rfl
    · rw [ite_eq_right (by decide)]; rfl
  obtain ⟨⟨bl, hbl⟩, ⟨br, hbr⟩⟩ := tll_toward rule 1 hA0 hB0 haway
  exact tll_cycle (by norm_num) rule _ ![x, x + 1, z] ![x + 1, x, z]
    ![bl, br, false] ![br, bl, false]
    (tll_all3 (by rw [t3_pair0 _ _ _ _ _ 1 (by norm_num) rfl (by omega)]; simp [hbl])
      (by rw [t3_pair1 _ _ _ _ _ 1 (by norm_num) rfl (by omega)]; simp [hbr])
      (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [h00, tllO]))
    (tll_all3 (by rw [t3_pair0 _ _ _ _ _ (-1) (by norm_num) (by ring) (by omega)]; simp [hbr])
      (by rw [t3_pair1 _ _ _ _ _ (-1) (by norm_num) (by ring) (by omega), neg_neg]; simp [hbl])
      (by rw [t3_iso2 _ _ _ _ _ (by omega) (by omega)]; simp [h00, tllO]))
    (by rw [tll_box3]; omega) (by rw [tll_box3]; omega)

theorem tll_core3 (rule : LineRule) (x y z : ℤ) (hxy : x ≤ y) (hyz : y + 3 ≤ z) :
    TllReach rule (tllBox (x - 2) (z + 1)) ![x, y, z] := by
  rcases tll_m1_cases rule with h0 | hm
  · exact tll_B3 rule h0 x y z hxy hyz
  · exact tll_A3 rule hm x y z hxy hyz

/-- A wall-free singleton or pair stays within two nodes of its initial interval. -/
theorem lineAtMostTwo {k : ℕ} (hpos : 0 < k) (hk : k ≤ 2) (rule : LineRule)
    (start : Fin k → ℤ) (lo hi : ℤ) (hull : ∀ i, lo ≤ start i ∧ start i ≤ hi) :
    ∃ run : LineRun Set.univ rule start, ∀ t i, lo - 2 ≤ run.pos t i ∧ run.pos t i ≤ hi + 2 := by
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · have hs : start = ![start 0] := by funext i; fin_cases i; rfl
    obtain ⟨r, hr⟩ : TllReach rule (tllBox (start 0) (start 0 + 1)) start :=
      hs ▸ tll_core1 rule (start 0)
    refine ⟨r, fun t i => ?_⟩
    have h1 := hr t i; have h2 := hull 0; omega
  · by_cases h : start 0 ≤ start 1
    · have hs : start = ![start 0, start 1] := by funext i; fin_cases i <;> rfl
      obtain ⟨r, hr⟩ : TllReach rule (tllBox (start 0 - 1) (start 1 + 1)) start :=
        hs ▸ tll_core2 rule (start 0) (start 1) h
      refine ⟨r, fun t i => ?_⟩
      have h1 := hr t i; have h2 := hull 0; have h3 := hull 1; omega
    · have hs : start ∘ Equiv.swap 0 1 = ![start 1, start 0] := by
        funext i; fin_cases i <;> simp
      obtain ⟨r', hr'⟩ : TllReach rule (tllBox (start 1 - 1) (start 0 + 1))
          (start ∘ Equiv.swap 0 1) := hs ▸ tll_core2 rule (start 1) (start 0) (by omega)
      obtain ⟨r, hr⟩ := tll_perm rule start (Equiv.swap 0 1) r'
      refine ⟨r, fun t i => ?_⟩
      rw [hr]
      have h1 := hr' t ((Equiv.swap 0 1).symm i); have h2 := hull 0; have h3 := hull 1; omega

/-- A visibility gap between three robots admits a bounded fair continuation. -/
theorem lineSeparatedThree (rule : LineRule) (start : Fin 3 → ℤ) (lo hi cut : ℤ)
    (hull : ∀ i, lo ≤ start i ∧ start i ≤ hi)
    (gap : ∀ i, start i ≤ cut ∨ cut + 3 ≤ start i)
    (left : ∃ i, start i ≤ cut) (right : ∃ i, cut + 3 ≤ start i) :
    ∃ run : LineRun Set.univ rule start, ∀ t i, lo - 2 ≤ run.pos t i ∧ run.pos t i ≤ hi + 2 := by
  set σ := Tuple.sort start with hσ
  have hmono := Tuple.monotone_sort start
  rw [← hσ] at hmono
  have m01 : start (σ 0) ≤ start (σ 1) := hmono (by decide : (0 : Fin 3) ≤ 1)
  have m12 : start (σ 1) ≤ start (σ 2) := hmono (by decide : (1 : Fin 3) ≤ 2)
  obtain ⟨il, hil⟩ := left
  obtain ⟨ir, hir⟩ := right
  have hl : start (σ 0) ≤ cut := by
    have : start (σ 0) ≤ start (σ (σ.symm il)) := hmono (Fin.zero_le _)
    simp only [Equiv.apply_symm_apply] at this; omega
  have hr2 : cut + 3 ≤ start (σ 2) := by
    have : start (σ (σ.symm ir)) ≤ start (σ 2) := hmono (Fin.le_last _)
    simp only [Equiv.apply_symm_apply] at this; omega
  have g1 := gap (σ 1)
  have b0 := hull (σ 0); have b2 := hull (σ 2)
  rcases g1 with g1 | g1
  · have hs : start ∘ σ = ![start (σ 0), start (σ 1), start (σ 2)] := by
      funext i; fin_cases i <;> rfl
    obtain ⟨r', hr'⟩ : TllReach rule (tllBox (start (σ 0) - 2) (start (σ 2) + 1)) (start ∘ σ) :=
      hs ▸ tll_core3 rule _ _ _ m01 (by omega)
    obtain ⟨r, hr⟩ := tll_perm rule start σ r'
    refine ⟨r, fun t i => ?_⟩
    rw [hr]
    have h1 := hr' t (σ.symm i); omega
  · set τ : Equiv.Perm (Fin 3) := Fin.revPerm.trans σ with hτ
    have hs : (fun i => -(start ∘ τ) i) = ![-start (σ 2), -start (σ 1), -start (σ 0)] := by
      funext i; fin_cases i <;> rfl
    obtain ⟨r'', hr''⟩ : TllReach rule (tllBox (-start (σ 2) - 2) (-start (σ 0) + 1))
        (fun i => -(start ∘ τ) i) := hs ▸ tll_core3 rule _ _ _ (by omega) (by omega)
    obtain ⟨r', hr'⟩ := tll_refl rule (start ∘ τ) r''
    obtain ⟨r, hr⟩ := tll_perm rule start τ r'
    refine ⟨r, fun t i => ?_⟩
    rw [hr, hr']
    have h1 := hr'' t (τ.symm i); omega

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
