module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.MnPlaceLt
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.CvVtX1Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers11
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.IaModSucc
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.MnSchedOkCommon

@[expose] public section

/-!
# Three consecutive occupied nodes: the case `InAway` of the rule's answers

Piece of hub task 1370 (`RingRRUC.threeConsecutive_never`, [Navarra2025Oblivious] Theorem III.2 ii)
p.3-4).  Views named below (frame `z`, orientation `o`, node `p + sign o * z`): `S = {-1,0,1}`
(the centre robot), `E = {0,1,2}`, `E' = {0,-1,-2}` (an end robot facing the centre / away),
`T = {0,1}`, `T' = {0,-1}` (a robot on two adjacent occupied nodes).

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.2 ii), rule case InAway | `threeConsecutive_inAway` | PROVED |

Proof (hub task 1387).  The start occupies exactly `x − 1, x, x + 1`.  The adversary fixes the
round-robin order that sorts the robots by node (`x − 1` first, then `x`, then `x + 1`).  An end
robot of three consecutive nodes gets the orientation under which the rule moves it in (`hin`);
a robot on two adjacent occupied nodes moves away from the other node under every orientation
(`htow`, `hst`: `T ↦ bwd`, `T' ↦ fwd`); the centre robot sees `S` under both orientations, and if
the rule moves it, the adversary sends it to the end whose robots move last.

Read in the order of the coming activations, starting with the robot activated now, the nodes of
the robots always form the word `x^i (x+s)^j x^l (x−s)^q x^r` (`s = ±1`, `l, q ≥ 1`, `j ≥ 1` or
`i = 0 < r`, and `i = 0` or `r = 0` when the rule moves the centre robot): `IAState`, `ia_Good`.
Each round removes the first letter and appends the activated robot's new node (`ia_next`,
`ia_seg_shift`, `ia_dest`):

* `x` in front, three nodes: the centre robot stays (word `… x`), or moves to `x − s` (`r = 0`);
* `x + s` in front: the end robot moves in; if it was the last on `x + s`, the next robot is a
  robot on `x` with another robot on `x` (`l ≥ 1`, `r ≥ 1`), which moves away from `x − s` to
  `x + s`, and the word starts again with `s` replaced by `−s`.

The centre `x` never changes and `x`, `x − s` are always occupied, so the run never gathers.
The argument holds for every team `k` (the paper writes it for `k = 3` and says it extends).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## Views -/

/-- The view `E` (an end robot facing the centre). -/
def ia_E (n : ℕ) : ZMod n → ℕ := fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0
/-- The view `E'` (an end robot facing away). -/
def ia_E' (n : ℕ) : ZMod n → ℕ := fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0
/-- The view `T` (two adjacent occupied nodes, facing the other one). -/
def ia_T (n : ℕ) : ZMod n → ℕ := fun z => if z = 0 ∨ z = 1 then 1 else 0
/-- The view `T'` (two adjacent occupied nodes, facing away). -/
def ia_T' (n : ℕ) : ZMod n → ℕ := fun z => if z = 0 ∨ z = -1 then 1 else 0
/-- The view `S` (the centre robot of three consecutive occupied nodes). -/
def ia_S (n : ℕ) : ZMod n → ℕ := fun z => if z = 0 ∨ z = 1 ∨ z = -1 then 1 else 0

/-- If `hocc` says the occupied nodes are exactly `x - 1`, `x` and `x + 1`, then the robot at `x - 1` sees `ia_E n` when `o` is `true` and `ia_E' n` when `o` is `false`; that is, `view .none c (x - 1) o = cond o (ia_E n) (ia_E' n)`. -/
theorem ia_vIn {n k : ℕ} {c : Fin k → ZMod n} {x : ZMod n}
    (hocc : ∀ y, (∃ l, c l = y) ↔ (y = x - 1 ∨ y = x ∨ y = x + 1)) (o : Bool) :
    view .none c (x - 1) o = cond o (ia_E n) (ia_E' n) := by
  cases o
  · exact view_eq_ite_of_iff c (x - 1) false (fun z => z = 0 ∨ z = -1 ∨ z = -2) (fun z => by
      rw [hocc, show (sign false : ZMod n) = -1 from rfl]
      constructor <;> rintro (h | h | h) <;>
        first
        | (left; linear_combination h)
        | (right; left; linear_combination h)
        | (right; right; linear_combination h)
        | (left; linear_combination -h)
        | (right; left; linear_combination -h)
        | (right; right; linear_combination -h))
  · exact view_eq_ite_of_iff c (x - 1) true (fun z => z = 0 ∨ z = 1 ∨ z = 2) (fun z => by
      rw [hocc, show (sign true : ZMod n) = 1 from rfl]
      constructor <;> rintro (h | h | h) <;>
        first
        | (left; linear_combination h)
        | (right; left; linear_combination h)
        | (right; right; linear_combination h)
        | (left; linear_combination -h)
        | (right; left; linear_combination -h)
        | (right; right; linear_combination -h))

/-- The end robot on `x + 1`, with the reversed orientation, sees what the robot on `x − 1` sees. -/
theorem ia_vIn' {n k : ℕ} {c : Fin k → ZMod n} {x : ZMod n}
    (hocc : ∀ y, (∃ l, c l = y) ↔ (y = x - 1 ∨ y = x ∨ y = x + 1)) (o : Bool) :
    view .none c (x + 1) (!o) = cond o (ia_E n) (ia_E' n) := by
  cases o
  · exact view_eq_ite_of_iff c (x + 1) true (fun z => z = 0 ∨ z = -1 ∨ z = -2) (fun z => by
      rw [hocc, show (sign true : ZMod n) = 1 from rfl]
      constructor <;> rintro (h | h | h) <;>
        first
        | (left; linear_combination h)
        | (right; left; linear_combination h)
        | (right; right; linear_combination h)
        | (left; linear_combination -h)
        | (right; left; linear_combination -h)
        | (right; right; linear_combination -h))
  · exact view_eq_ite_of_iff c (x + 1) false (fun z => z = 0 ∨ z = 1 ∨ z = 2) (fun z => by
      rw [hocc, show (sign false : ZMod n) = -1 from rfl]
      constructor <;> rintro (h | h | h) <;>
        first
        | (left; linear_combination h)
        | (right; left; linear_combination h)
        | (right; right; linear_combination h)
        | (left; linear_combination -h)
        | (right; left; linear_combination -h)
        | (right; right; linear_combination -h))

/-- The centre robot sees `S` under both orientations. -/
theorem ia_vS {n k : ℕ} {c : Fin k → ZMod n} {x : ZMod n}
    (hocc : ∀ y, (∃ l, c l = y) ↔ (y = x - 1 ∨ y = x ∨ y = x + 1)) (o : Bool) :
    view .none c x o = ia_S n := by
  cases o
  · exact view_eq_ite_of_iff c x false (fun z => z = 0 ∨ z = 1 ∨ z = -1) (fun z => by
      rw [hocc, show (sign false : ZMod n) = -1 from rfl]
      constructor <;> rintro (h | h | h) <;>
        first
        | (left; linear_combination h)
        | (right; left; linear_combination h)
        | (right; right; linear_combination h)
        | (left; linear_combination -h)
        | (right; left; linear_combination -h)
        | (right; right; linear_combination -h))
  · exact view_eq_ite_of_iff c x true (fun z => z = 0 ∨ z = 1 ∨ z = -1) (fun z => by
      rw [hocc, show (sign true : ZMod n) = 1 from rfl]
      constructor <;> rintro (h | h | h) <;>
        first
        | (left; linear_combination h)
        | (right; left; linear_combination h)
        | (right; right; linear_combination h)
        | (left; linear_combination -h)
        | (right; left; linear_combination -h)
        | (right; right; linear_combination -h))

/-- If `hocc` says the occupied nodes are exactly `x` and `x + 1`, then the robot at `x` sees `ia_T n` when `u` is `true` and `ia_T' n` when `u` is `false`; that is, `view .none c x u = cond u (ia_T n) (ia_T' n)`. -/
theorem ia_vT_x {n k : ℕ} {c : Fin k → ZMod n} {x : ZMod n}
    (hocc : ∀ y, (∃ l, c l = y) ↔ (y = x ∨ y = x + 1)) (u : Bool) :
    view .none c x u = cond u (ia_T n) (ia_T' n) := MobilityMatters.Survey.GatheringObliviousGraphs.Shared.vT_x hocc u

/-- If `hocc` says the occupied nodes are exactly `x` and `x + 1`, then the robot at `x + 1` with the reversed orientation `!u` sees the same view as the robot at `x` with orientation `u`: `ia_T n` when `u` is `true` and `ia_T' n` when `u` is `false`. -/
theorem ia_vT_x1 {n k : ℕ} {c : Fin k → ZMod n} {x : ZMod n}
    (hocc : ∀ y, (∃ l, c l = y) ↔ (y = x ∨ y = x + 1)) (u : Bool) :
    view .none c (x + 1) (!u) = cond u (ia_T n) (ia_T' n) := MobilityMatters.Survey.GatheringObliviousGraphs.Shared.vT_x1 hocc u

/-! ## The abstract state: the word of nodes in activation order -/

/-- The word `x^i (x+s)^j x^l (x−s)^q x^r` (`s = sign b`, `r = k − i − j − l − q`). -/
structure IAState where
  b : Bool
  i : ℕ
  j : ℕ
  l : ℕ
  q : ℕ

/-- One round: the first letter is removed and the activated robot's new node appended. -/
def ia_next (k : ℕ) (mv : Bool) (s : IAState) : IAState :=
  if 0 < s.i then (if mv then ⟨s.b, s.i - 1, s.j, s.l, s.q + 1⟩ else ⟨s.b, s.i - 1, s.j, s.l, s.q⟩)
  else if 0 < s.j then ⟨s.b, 0, s.j - 1, s.l, s.q⟩
  else ⟨!s.b, s.l - 1, s.q, k - s.l - s.q, 1⟩

/-- The states of the run. -/
def ia_st (k : ℕ) (mv : Bool) (s0 : IAState) : ℕ → IAState
  | 0 => s0
  | t + 1 => ia_next k mv (ia_st k mv s0 t)

/-- The letter at place `m` of the word. -/
def ia_seg {n : ℕ} (x : ZMod n) (s : IAState) (m : ℕ) : ZMod n :=
  if m < s.i then x else if m < s.i + s.j then x + sign s.b
  else if m < s.i + s.j + s.l then x else if m < s.i + s.j + s.l + s.q then x - sign s.b else x

/-- The invariant of the words. -/
def ia_Good (k : ℕ) (mv : Bool) (s : IAState) : Prop :=
  1 ≤ s.l ∧ 1 ≤ s.q ∧ s.i + s.j + s.l + s.q ≤ k ∧
    (0 < s.j ∨ (s.i = 0 ∧ s.i + s.j + s.l + s.q < k)) ∧
    (mv = false ∨ s.i = 0 ∨ s.i + s.j + s.l + s.q = k)

/-- When the first letter is an `x` (`hi : 0 < s.i`) and the activated robot moves (`hmv : mv = true`), `ia_next k mv s` drops one `x` from the front (`s.i - 1`), appends one `x - sign s.b` at the end (`s.q + 1`), and leaves `s.b`, `s.j` and `s.l` unchanged. -/
theorem ia_next_c1 {k : ℕ} {mv : Bool} {s : IAState} (hi : 0 < s.i) (hmv : mv = true) :
    ia_next k mv s = ⟨s.b, s.i - 1, s.j, s.l, s.q + 1⟩ := by
  unfold ia_next; rw [ite_eq_left hi, ite_eq_left hmv]

/-- When the first letter is an `x` (`hi : 0 < s.i`) and the activated robot stays (`hmv : mv = false`), `ia_next k mv s` drops one `x` from the front (`s.i - 1`) and leaves `s.b`, `s.j`, `s.l` and `s.q` unchanged. -/
theorem ia_next_c2 {k : ℕ} {mv : Bool} {s : IAState} (hi : 0 < s.i) (hmv : mv = false) :
    ia_next k mv s = ⟨s.b, s.i - 1, s.j, s.l, s.q⟩ := by
  unfold ia_next; rw [ite_eq_left hi, ite_eq_right (by rw [hmv]; exact Bool.false_ne_true)]

/-- When there is no leading `x` (`hi : ¬ 0 < s.i`) but there is a leading `x + sign s.b` (`hj : 0 < s.j`), `ia_next k mv s` drops one such letter from the front (`s.j - 1`, with `s.i = 0`) and leaves `s.b`, `s.l` and `s.q` unchanged; `mv` plays no role in this case. -/
theorem ia_next_c3 {k : ℕ} {mv : Bool} {s : IAState} (hi : ¬ 0 < s.i) (hj : 0 < s.j) :
    ia_next k mv s = ⟨s.b, 0, s.j - 1, s.l, s.q⟩ := by
  unfold ia_next; rw [ite_eq_right hi, ite_eq_left hj]

/-- When there is neither a leading `x` nor a leading `x + sign s.b` (`hi : ¬ 0 < s.i` and `hj : ¬ 0 < s.j`), so the first letter is from the `x`-block counted by `s.l`, `ia_next k mv s` flips the sign (`!s.b`), puts `s.l - 1` in the new `i`, `s.q` in the new `j`, the remaining count `k - s.l - s.q` in the new `l`, and `1` in the new `q`; `mv` plays no role in this case. -/
theorem ia_next_c4 {k : ℕ} {mv : Bool} {s : IAState} (hi : ¬ 0 < s.i) (hj : ¬ 0 < s.j) :
    ia_next k mv s = ⟨!s.b, s.l - 1, s.q, k - s.l - s.q, 1⟩ := by
  unfold ia_next; rw [ite_eq_right hi, ite_eq_right hj]

/-- The invariant `ia_Good k mv s` is preserved by one round: if `h : ia_Good k mv s`, then `ia_Good k mv (ia_next k mv s)`. -/
theorem ia_good_next {k : ℕ} {mv : Bool} {s : IAState} (h : ia_Good k mv s) :
    ia_Good k mv (ia_next k mv s) := by
  unfold ia_Good at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  by_cases hi : 0 < s.i
  · have hj : 0 < s.j := by omega
    cases mv
    · rw [ia_next_c2 hi rfl]
      unfold ia_Good; dsimp only
      exact ⟨h1, h2, by omega, Or.inl hj, Or.inl rfl⟩
    · have hs : s.i + s.j + s.l + s.q = k := by
        rcases h5 with h5 | h5 | h5
        · exact absurd h5 (by decide)
        · omega
        · exact h5
      rw [ia_next_c1 hi rfl]
      unfold ia_Good; dsimp only
      exact ⟨h1, by omega, by omega, Or.inl hj, Or.inr (Or.inr (by omega))⟩
  · by_cases hj : 0 < s.j
    · rw [ia_next_c3 hi hj]
      unfold ia_Good; dsimp only
      refine ⟨h1, h2, by omega, ?_, Or.inr (Or.inl rfl)⟩
      by_cases hj1 : 0 < s.j - 1
      · exact Or.inl hj1
      · exact Or.inr ⟨rfl, by omega⟩
    · rw [ia_next_c4 hi hj]
      unfold ia_Good; dsimp only
      exact ⟨by omega, le_refl 1, by omega, Or.inl (by omega), Or.inr (Or.inr (by omega))⟩

/-- Starting from `s0` with `h0 : ia_Good k mv s0`, every state reached by iterating `ia_next` via `ia_st k mv s0` is good: for all `t`, `ia_Good k mv (ia_st k mv s0 t)`. -/
theorem ia_good_st (k : ℕ) (mv : Bool) (s0 : IAState) (h0 : ia_Good k mv s0) :
    ∀ t, ia_Good k mv (ia_st k mv s0 t)
  | 0 => h0
  | t + 1 => ia_good_next (ia_good_st k mv s0 h0 t)

/-- **The shift**: the letters after the first one move one place to the front. -/
theorem ia_seg_shift {n k : ℕ} (x : ZMod n) {mv : Bool} {s : IAState} (h : ia_Good k mv s)
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k) :
    ia_seg x (ia_next k mv s) (m - 1) = ia_seg x s m := by
  unfold ia_Good at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  by_cases hi : 0 < s.i
  · cases mv
    · rw [ia_next_c2 hi rfl]
      unfold ia_seg; dsimp only
      split_ifs <;> first | rfl | omega
    · have hs : s.i + s.j + s.l + s.q = k := by
        rcases h5 with h5 | h5 | h5
        · exact absurd h5 (by decide)
        · omega
        · exact h5
      rw [ia_next_c1 hi rfl]
      unfold ia_seg; dsimp only
      split_ifs <;> first | rfl | omega
  · by_cases hj : 0 < s.j
    · rw [ia_next_c3 hi hj]
      unfold ia_seg; dsimp only
      split_ifs <;> first | rfl | omega
    · rw [ia_next_c4 hi hj]
      unfold ia_seg; dsimp only
      split_ifs <;> first | rfl | omega | (rw [sign_not]; linear_combination)

/-- Place `s.i + s.j` is the first place of the `x`-block counted by `s.l` in the word of `ia_seg`. Provided `hl : 1 ≤ s.l`, that place is occupied by `x`. -/
theorem ia_seg_M {n : ℕ} (x : ZMod n) (s : IAState) (hl : 1 ≤ s.l) :
    ia_seg x s (s.i + s.j) = x := by
  unfold ia_seg; split_ifs <;> first | rfl | omega

/-- Place `s.i + s.j + s.l` is the first place of the `x - sign s.b`-block counted by `s.q` in the word of `ia_seg`. Provided `hq : 1 ≤ s.q`, that place is occupied by `x - sign s.b`. -/
theorem ia_seg_G {n : ℕ} (x : ZMod n) (s : IAState) (hq : 1 ≤ s.q) :
    ia_seg x s (s.i + s.j + s.l) = x - sign s.b := by
  unfold ia_seg; split_ifs <;> first | rfl | omega

/-- If `hi : 0 < s.i`, the first place of the word of `ia_seg` lies in the leading `x`-block, so `ia_seg x s 0 = x`. -/
theorem ia_seg_zero1 {n : ℕ} (x : ZMod n) {s : IAState} (hi : 0 < s.i) : ia_seg x s 0 = x := by
  unfold ia_seg; rw [ite_eq_left hi]

theorem ia_seg_zero2 {n : ℕ} (x : ZMod n) {s : IAState} (hi : ¬ 0 < s.i) (hj : 0 < s.j) :
    ia_seg x s 0 = x + sign s.b := by
  unfold ia_seg; rw [ite_eq_right hi, ite_eq_left (by omega)]

theorem ia_seg_zero3 {n : ℕ} (x : ZMod n) {s : IAState} (hi : ¬ 0 < s.i) (hj : ¬ 0 < s.j)
    (hl : 1 ≤ s.l) : ia_seg x s 0 = x := by
  unfold ia_seg; rw [ite_eq_right hi, ite_eq_right (by omega), ite_eq_left (by omega)]

theorem ia_pm {n : ℕ} (x : ZMod n) (b : Bool) (y : ZMod n) :
    (y = x + sign b ∨ y = x ∨ y = x - sign b) ↔ (y = x - 1 ∨ y = x ∨ y = x + 1) := by
  cases b
  · rw [show (sign false : ZMod n) = -1 from rfl, ← sub_eq_add_neg, sub_neg_eq_add]
  · rw [show (sign true : ZMod n) = 1 from rfl]
    tauto

/-- Three occupied nodes when `j ≥ 1`. -/
theorem ia_occ3 {n k : ℕ} (x : ZMod n) {mv : Bool} {s : IAState} (h : ia_Good k mv s)
    (hj : 0 < s.j) :
    ∀ y, (∃ m, m < k ∧ ia_seg x s m = y) ↔ (y = x - 1 ∨ y = x ∨ y = x + 1) := by
  unfold ia_Good at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  intro y
  rw [← ia_pm x s.b y]
  constructor
  · rintro ⟨m, -, rfl⟩
    unfold ia_seg
    split_ifs <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  · rintro (hy | hy | hy) <;> rw [hy]
    · exact ⟨s.i, by omega, by unfold ia_seg; split_ifs <;> first | rfl | omega⟩
    · exact ⟨s.i + s.j, by omega, ia_seg_M x s h1⟩
    · exact ⟨s.i + s.j + s.l, by omega, ia_seg_G x s h2⟩

/-- Two occupied nodes when `i = j = 0`. -/
theorem ia_occ2 {n k : ℕ} (x : ZMod n) {mv : Bool} {s : IAState} (h : ia_Good k mv s)
    (hi : s.i = 0) (hj : s.j = 0) :
    ∀ y, (∃ m, m < k ∧ ia_seg x s m = y) ↔ (y = x ∨ y = x - sign s.b) := by
  unfold ia_Good at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  intro y
  constructor
  · rintro ⟨m, -, rfl⟩
    unfold ia_seg
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
  · rintro (hy | hy) <;> rw [hy]
    · exact ⟨s.i + s.j, by omega, ia_seg_M x s h1⟩
    · exact ⟨s.i + s.j + s.l, by omega, ia_seg_G x s h2⟩

/-- The adversary's orientation for the robot in front of the word. -/
def ia_or (s : IAState) (fS oIn : Bool) : Bool :=
  if 0 < s.i then (if fS then !s.b else s.b) else if 0 < s.j then (if s.b then !oIn else oIn)
  else true

theorem ia_or_c1 {s : IAState} {fS oIn : Bool} (hi : 0 < s.i) :
    ia_or s fS oIn = if fS then !s.b else s.b := by
  unfold ia_or; rw [ite_eq_left hi]

theorem ia_or_c2 {s : IAState} {fS oIn : Bool} (hi : ¬ 0 < s.i) (hj : 0 < s.j) :
    ia_or s fS oIn = if s.b then !oIn else oIn := by
  unfold ia_or; rw [ite_eq_right hi, ite_eq_left hj]

theorem ia_or_c3 {s : IAState} {fS oIn : Bool} (hi : ¬ 0 < s.i) (hj : ¬ 0 < s.j) :
    ia_or s fS oIn = true := by
  unfold ia_or; rw [ite_eq_right hi, ite_eq_right hj]

/-- **The move of the robot in front of the word** is the last letter of the next word. -/
theorem ia_dest {n : ℕ} (alg : RingProgram) (x : ZMod n) (mv fS oIn : Bool) (s : IAState)
    (hg : ia_Good alg.robots mv s)
    (hIn : (sign oIn : ZMod n) * (alg.move n (cond oIn (ia_E n) (ia_E' n))).delta = 1)
    (hT : alg.move n (ia_T n) = .bwd) (hT' : alg.move n (ia_T' n) = .fwd)
    (hS : (alg.move n (ia_S n) = .stay ∧ mv = false) ∨
      (alg.move n (ia_S n) = .fwd ∧ mv = true ∧ fS = true) ∨
      (alg.move n (ia_S n) = .bwd ∧ mv = true ∧ fS = false))
    (c : Fin alg.robots → ZMod n)
    (hocc : ∀ y, (∃ r, c r = y) ↔ ∃ m, m < alg.robots ∧ ia_seg x s m = y)
    (r0 : Fin alg.robots) (hr0 : c r0 = ia_seg x s 0) :
    dest .none alg c (ia_or s fS oIn) r0 = ia_seg x (ia_next alg.robots mv s) (alg.robots - 1) := by
  have hg' := hg
  unfold ia_Good at hg'
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg'
  unfold dest
  by_cases hi : 0 < s.i
  · have hj : 0 < s.j := by omega
    have occ := fun y => (hocc y).trans (ia_occ3 x hg hj y)
    rw [ia_or_c1 hi, hr0, ia_seg_zero1 x hi, ia_vS occ]
    rcases hS with ⟨hSm, hmv⟩ | ⟨hSm, hmv, hf⟩ | ⟨hSm, hmv, hf⟩
    · rw [ia_next_c2 hi hmv, hSm]
      have hR : ia_seg x (⟨s.b, s.i - 1, s.j, s.l, s.q⟩ : IAState) (alg.robots - 1) = x := by
        unfold ia_seg; dsimp only; split_ifs <;> first | rfl | omega
      rw [hR, show (Move.stay.delta : ZMod n) = 0 from rfl, mul_zero, add_zero]
    · have hs : s.i + s.j + s.l + s.q = alg.robots := by
        rcases h5 with h5 | h5 | h5
        · rw [hmv] at h5; exact absurd h5 (by decide)
        · omega
        · exact h5
      rw [ia_next_c1 hi hmv, hSm, hf, ite_eq_left rfl]
      have hR : ia_seg x (⟨s.b, s.i - 1, s.j, s.l, s.q + 1⟩ : IAState) (alg.robots - 1) =
          x - sign s.b := by
        unfold ia_seg; dsimp only; split_ifs <;> first | rfl | omega
      rw [hR, sign_not, show (Move.fwd.delta : ZMod n) = 1 from rfl]
      ring
    · have hs : s.i + s.j + s.l + s.q = alg.robots := by
        rcases h5 with h5 | h5 | h5
        · rw [hmv] at h5; exact absurd h5 (by decide)
        · omega
        · exact h5
      rw [ia_next_c1 hi hmv, hSm, hf, ite_eq_right Bool.false_ne_true]
      have hR : ia_seg x (⟨s.b, s.i - 1, s.j, s.l, s.q + 1⟩ : IAState) (alg.robots - 1) =
          x - sign s.b := by
        unfold ia_seg; dsimp only; split_ifs <;> first | rfl | omega
      rw [hR, show (Move.bwd.delta : ZMod n) = -1 from rfl]
      ring
  · by_cases hj : 0 < s.j
    · have occ := fun y => (hocc y).trans (ia_occ3 x hg hj y)
      rw [ia_or_c2 hi hj, hr0, ia_seg_zero2 x hi hj, ia_next_c3 hi hj]
      have hR : ia_seg x (⟨s.b, 0, s.j - 1, s.l, s.q⟩ : IAState) (alg.robots - 1) = x := by
        unfold ia_seg; dsimp only; split_ifs <;> first | rfl | omega
      rw [hR]
      cases hb : s.b
      · rw [ite_eq_right Bool.false_ne_true,
          show x + (sign false : ZMod n) = x - 1 by
            rw [show (sign false : ZMod n) = -1 from rfl]; ring,
          ia_vIn occ oIn, hIn]
        ring
      · rw [ite_eq_left rfl, show (sign true : ZMod n) = 1 from rfl, ia_vIn' occ oIn, sign_not, neg_mul,
          hIn]
        ring
    · have occ2 : ∀ y, (∃ r, c r = y) ↔ (y = x ∨ y = x - sign s.b) :=
        fun y => (hocc y).trans (ia_occ2 x hg (by omega) (by omega) y)
      rw [ia_or_c3 hi hj, hr0, ia_seg_zero3 x hi hj h1, ia_next_c4 hi hj]
      have hR : ia_seg x (⟨!s.b, s.l - 1, s.q, alg.robots - s.l - s.q, 1⟩ : IAState)
          (alg.robots - 1) = x - sign (!s.b) := by
        unfold ia_seg; dsimp only; split_ifs <;> first | rfl | omega
      rw [hR, sign_not, sub_neg_eq_add]
      cases hb : s.b
      · rw [hb] at occ2
        have occ' : ∀ y, (∃ r, c r = y) ↔ (y = x ∨ y = x + 1) := fun y => by
          rw [occ2 y, show (sign false : ZMod n) = -1 from rfl, sub_neg_eq_add]
        have hv : view .none c x true = ia_T n := ia_vT_x occ' true
        rw [hv, hT, show (sign true : ZMod n) = 1 from rfl,
          show (sign false : ZMod n) = -1 from rfl, show (Move.bwd.delta : ZMod n) = -1 from rfl]
        ring
      · rw [hb] at occ2
        have occ'' : ∀ y, (∃ r, c r = y) ↔ (y = x - 1 ∨ y = x - 1 + 1) := fun y => by
          rw [occ2 y, show (sign true : ZMod n) = 1 from rfl, sub_add_cancel, or_comm]
        have hv : view .none c x true = ia_T' n := by
          have := ia_vT_x1 occ'' false
          rw [sub_add_cancel] at this
          exact this
        rw [hv, hT', show (sign true : ZMod n) = 1 from rfl,
          show (Move.fwd.delta : ZMod n) = 1 from rfl]
        ring

/-! ## Places in the round-robin order -/

/-- The delay of the robot of place `pl` at round `t`: it is activated in round `t + ia_m`. -/
def ia_m (k pl t : ℕ) : ℕ := if t % k ≤ pl then pl - t % k else pl + k - t % k

theorem ia_mod_succ (k t : ℕ) (hk : 0 < k) :
    (t + 1) % k = if t % k + 1 < k then t % k + 1 else 0 :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.mod_succ_eq_ite k t hk

theorem ia_m_lt (k pl t : ℕ) (hk : 0 < k) (hpl : pl < k) : ia_m k pl t < k := by
  have := Nat.mod_lt t hk
  unfold ia_m; split_ifs <;> omega

theorem ia_m_zero (k pl : ℕ) : ia_m k pl 0 = pl := by
  unfold ia_m; simp

theorem ia_m_self (k pl t : ℕ) (hk : 0 < k) (hpl : pl < k) (h : pl = t % k) :
    ia_m k pl t = 0 ∧ ia_m k pl (t + 1) = k - 1 := by
  have := Nat.mod_lt t hk
  unfold ia_m
  rw [ia_mod_succ k t hk]
  constructor <;> split_ifs <;> omega

theorem ia_m_other (k pl t : ℕ) (hk : 0 < k) (hpl : pl < k) (h : pl ≠ t % k) :
    1 ≤ ia_m k pl t ∧ ia_m k pl (t + 1) = ia_m k pl t - 1 := by
  have := Nat.mod_lt t hk
  unfold ia_m
  rw [ia_mod_succ k t hk]
  constructor <;> split_ifs <;> omega

theorem ia_m_surj (k t m : ℕ) (hk : 0 < k) (hm : m < k) : ia_m k ((t % k + m) % k) t = m := by
  have := Nat.mod_lt t hk
  unfold ia_m
  by_cases h : t % k + m < k
  · have e : (t % k + m) % k = t % k + m := Nat.mod_eq_of_lt h
    rw [e]; split_ifs <;> omega
  · have e : (t % k + m) % k = t % k + m - k := by
      rw [Nat.mod_eq_sub_mod (show k ≤ t % k + m by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e]; split_ifs <;> omega

/-- The positions of the run. -/
def ia_pos {n : ℕ} (x : ZMod n) (k : ℕ) (mv : Bool) (s0 : IAState) (π : Equiv.Perm (Fin k))
    (t : ℕ) (r : Fin k) : ZMod n :=
  ia_seg x (ia_st k mv s0 t) (ia_m k (π.symm r).val t)

theorem ia_pos_occ {n k : ℕ} (x : ZMod n) (mv : Bool) (s0 : IAState) (π : Equiv.Perm (Fin k))
    (hk : 0 < k) (t : ℕ) :
    ∀ y, (∃ r, ia_pos x k mv s0 π t r = y) ↔ ∃ m, m < k ∧ ia_seg x (ia_st k mv s0 t) m = y := by
  intro y
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨_, ia_m_lt k _ t hk (π.symm r).isLt, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    refine ⟨π ⟨(t % k + m) % k, Nat.mod_lt _ hk⟩, ?_⟩
    unfold ia_pos
    rw [Equiv.symm_apply_apply, Fin.val_mk, ia_m_surj k t m hk hm]

/-! ## The round-robin order -/

/-- The sorting order puts a robot of smaller key in an earlier place. -/
theorem ia_place_lt {k : ℕ} (key : Fin k → ℕ) (i j : Fin k) (h : key i < key j) :
    ((Tuple.sort key).symm i).val < ((Tuple.sort key).symm j).val := by
  exact Shared.sort_place_lt key i j h

/-- The round-robin schedule of the order `π`. -/
abbrev ia_sched (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) : Schedule.RoundSchedule (Fin k) :=
  Shared.rr_sched k hk π

theorem ia_sched_ok (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    Schedule.IsSequential (ia_sched k hk π) ∧ RoundRobin (ia_sched k hk π) :=
  Shared.rr_sched_ok k hk π

/-- The key of a robot: `0, 1, 2` on `x − 1, x, x + 1`. -/
def ia_key {n k : ℕ} (s : Fin k → ZMod n) (x : ZMod n) (j : Fin k) : ℕ :=
  if s j = x - 1 then 0 else if s j = x then 1 else 2

/-- The key of the robot in place `m` (`3` past the end). -/
def ia_kp {k : ℕ} (key : Fin k → ℕ) (π : Equiv.Perm (Fin k)) (m : ℕ) : ℕ :=
  if h : m < k then key (π ⟨m, h⟩) else 3

theorem ia_kp_place {k : ℕ} (key : Fin k → ℕ) (π : Equiv.Perm (Fin k)) (r : Fin k) :
    ia_kp key π (π.symm r).val = key r := by
  unfold ia_kp
  rw [dite_eq_left (π.symm r).isLt]
  simp

theorem ia_kp_mono {k : ℕ} (key : Fin k → ℕ) (π : Equiv.Perm (Fin k)) (hkey : ∀ r, key r ≤ 2)
    (hmono : ∀ i l, key i < key l → (π.symm i).val < (π.symm l).val) {m m' : ℕ} (h : m ≤ m') :
    ia_kp key π m ≤ ia_kp key π m' := by
  unfold ia_kp
  by_cases hm' : m' < k
  · rw [dite_eq_left (show m < k by omega), dite_eq_left hm']
    by_contra hc
    push_neg at hc
    have := hmono _ _ hc
    simp only [Equiv.symm_apply_apply, Fin.val_mk] at this
    omega
  · rw [dite_eq_right hm']
    split_ifs
    · exact le_trans (hkey _) (by norm_num)
    · exact le_refl _

/-- **Three consecutive occupied nodes, case `InAway`** ([Navarra2025Oblivious] Theorem III.2 ii)). -/
theorem threeConsecutive_inAway (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h4 : 4 ≤ w.n) (hc : Models.onThreeConsecutive (w.start alg.robots))
    (hin : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd))
    (htow : ¬ (alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd))
    (hst : ¬ (alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .stay)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨x, hall, ⟨j1, hj1⟩, ⟨j0, hj0⟩, ⟨j2, hj2⟩⟩ := hc
  have h1 : (1 : ZMod w.n) ≠ 0 := by
    have : Fact (1 < w.n) := ⟨by omega⟩
    exact one_ne_zero
  have h2 : (2 : ZMod w.n) ≠ 0 := two_ne_zero_of_three_le (by omega)
  have hxm : x ≠ x - 1 := fun h => h1 (by linear_combination h)
  have h20 : x + 1 ≠ x := fun h => h1 (by linear_combination h)
  have h21 : x + 1 ≠ x - 1 := fun h => h2 (by linear_combination h)
  obtain ⟨key, K0, K1, K2, hk1, hk0, hk2, hkey2⟩ : ∃ key : Fin alg.robots → ℕ,
      (∀ j, key j = 0 → w.start alg.robots j = x - 1) ∧
      (∀ j, key j = 1 → w.start alg.robots j = x) ∧
      (∀ j, key j ≠ 0 → key j ≠ 1 → w.start alg.robots j = x + 1) ∧
      key j1 = 0 ∧ key j0 = 1 ∧ key j2 = 2 ∧ (∀ j, key j ≤ 2) := by
    refine ⟨ia_key (w.start alg.robots) x, fun j hj => ?_, fun j hj => ?_, fun j a b => ?_,
      ?_, ?_, ?_, fun j => ?_⟩
    · by_contra ha
      unfold ia_key at hj
      rw [ite_eq_right ha] at hj
      split_ifs at hj
    · unfold ia_key at hj
      split_ifs at hj with ha hb <;> omega
    · by_cases ha : w.start alg.robots j = x - 1
      · exact absurd (by unfold ia_key; rw [ite_eq_left ha]) a
      · by_cases hb : w.start alg.robots j = x
        · exact absurd (by unfold ia_key; rw [ite_eq_right ha, ite_eq_left hb]) b
        · rcases hall j with h | h | h
          · exact absurd h ha
          · exact absurd h hb
          · exact h
    · unfold ia_key; rw [ite_eq_left hj1]
    · unfold ia_key
      rw [ite_eq_right (show ¬ w.start alg.robots j0 = x - 1 by rw [hj0]; exact hxm), ite_eq_left hj0]
    · unfold ia_key
      rw [ite_eq_right (show ¬ w.start alg.robots j2 = x - 1 by rw [hj2]; exact h21),
        ite_eq_right (show ¬ w.start alg.robots j2 = x by rw [hj2]; exact h20)]
    · unfold ia_key; split_ifs <;> omega
  obtain ⟨π, hmono⟩ : ∃ π : Equiv.Perm (Fin alg.robots),
      ∀ i l, key i < key l → (π.symm i).val < (π.symm l).val :=
    ⟨Tuple.sort key, ia_place_lt key⟩
  -- the places of the three blocks
  classical
  have hex0 : ∃ m, ia_kp key π m ≠ 0 :=
    ⟨alg.robots, by unfold ia_kp; rw [dite_eq_right (lt_irrefl _)]; norm_num⟩
  have hex2 : ∃ m, 2 ≤ ia_kp key π m :=
    ⟨alg.robots, by unfold ia_kp; rw [dite_eq_right (lt_irrefl _)]; norm_num⟩
  obtain ⟨J0, hJ0a, hJ0b⟩ : ∃ J, (∀ m, m < J → ia_kp key π m = 0) ∧
      (∀ m, J ≤ m → ia_kp key π m ≠ 0) := by
    refine ⟨Nat.find hex0, fun m hm => ?_, fun m hm => ?_⟩
    · have := Nat.find_min hex0 hm
      push_neg at this
      exact this
    · have hsp := Nat.find_spec hex0
      have := ia_kp_mono key π hkey2 hmono hm
      omega
  obtain ⟨J2, hJ2a, hJ2b⟩ : ∃ J, (∀ m, m < J → ia_kp key π m < 2) ∧
      (∀ m, J ≤ m → 2 ≤ ia_kp key π m) := by
    refine ⟨Nat.find hex2, fun m hm => ?_, fun m hm => ?_⟩
    · have := Nat.find_min hex2 hm
      push_neg at this
      exact this
    · have hsp := Nat.find_spec hex2
      have := ia_kp_mono key π hkey2 hmono hm
      omega
  have e1 := ia_kp_place key π j1
  have e0 := ia_kp_place key π j0
  have e2 := ia_kp_place key π j2
  have p1 := (π.symm j1).isLt
  have p2 := (π.symm j2).isLt
  have hJ0pos : 0 < J0 := by
    by_contra h
    exact hJ0b (π.symm j1).val (by omega) (e1.trans hk1)
  have hJ0B : J0 ≤ (π.symm j0).val := by
    by_contra h
    have := hJ0a (π.symm j0).val (by omega)
    omega
  have hJ2B : (π.symm j0).val < J2 := by
    by_contra h
    have := hJ2b (π.symm j0).val (by omega)
    omega
  have hJ2C : J2 ≤ (π.symm j2).val := by
    by_contra h
    have := hJ2a (π.symm j2).val (by omega)
    omega
  have hk0' : 0 < alg.robots := by omega
  -- the rule's answers
  obtain ⟨oIn, hIn⟩ : ∃ o : Bool,
      (sign o : ZMod w.n) * (alg.move w.n (cond o (ia_E w.n) (ia_E' w.n))).delta = 1 := by
    rcases hin with h | h
    · refine ⟨true, ?_⟩
      rw [show cond true (ia_E w.n) (ia_E' w.n) = ia_E w.n from rfl,
        show alg.move w.n (ia_E w.n) = .fwd from h]
      simp [sign, Move.delta]
    · refine ⟨false, ?_⟩
      rw [show cond false (ia_E w.n) (ia_E' w.n) = ia_E' w.n from rfl,
        show alg.move w.n (ia_E' w.n) = .bwd from h]
      simp [sign, Move.delta]
  have hT : alg.move w.n (ia_T w.n) = .bwd := by
    cases h : alg.move w.n (ia_T w.n)
    · exact (hst (Or.inl h)).elim
    · exact (htow (Or.inl h)).elim
    · rfl
  have hT' : alg.move w.n (ia_T' w.n) = .fwd := by
    cases h : alg.move w.n (ia_T' w.n)
    · exact (hst (Or.inr h)).elim
    · rfl
    · exact (htow (Or.inr h)).elim
  obtain ⟨mv, fS, hS⟩ : ∃ mv fS : Bool,
      (alg.move w.n (ia_S w.n) = .stay ∧ mv = false) ∨
      (alg.move w.n (ia_S w.n) = .fwd ∧ mv = true ∧ fS = true) ∨
      (alg.move w.n (ia_S w.n) = .bwd ∧ mv = true ∧ fS = false) := by
    cases h : alg.move w.n (ia_S w.n)
    · exact ⟨false, false, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨true, true, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · exact ⟨true, false, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
  -- the start word
  obtain ⟨s0, hs0⟩ : ∃ s0 : IAState, s0 = ⟨false, 0, J0, J2 - J0, alg.robots - J2⟩ := ⟨_, rfl⟩
  have good0 : ia_Good alg.robots mv s0 := by
    rw [hs0]; unfold ia_Good; dsimp only
    exact ⟨by omega, by omega, by omega, Or.inl hJ0pos, Or.inr (Or.inl rfl)⟩
  have hgood := ia_good_st alg.robots mv s0 good0
  refine ⟨{ pos := ia_pos x alg.robots mv s0 π
            active := ia_sched alg.robots hk0' π
            orient := fun t _ => ia_or (ia_st alg.robots mv s0 t) fS oIn
            start := ?_
            step_active := fun t j hj => ?_
            step_idle := fun t j hj => ?_
            sched := ?_ }, ?_⟩
  · funext r
    have hp := (π.symm r).isLt
    have hkr := ia_kp_place key π r
    show ia_seg x s0 (ia_m alg.robots (π.symm r).val 0) = w.start alg.robots r
    rw [ia_m_zero, hs0]
    unfold ia_seg; dsimp only
    split_ifs with c1 c2 c3 c4
    · omega
    · have := hJ0a (π.symm r).val (by omega)
      rw [hkr] at this
      rw [K0 r this, show (sign false : ZMod w.n) = -1 from rfl]
      ring
    · have a := hJ0b (π.symm r).val (by omega)
      have b := hJ2a (π.symm r).val (by omega)
      rw [hkr] at a b
      rw [K1 r (by omega)]
    · have b := hJ2b (π.symm r).val (by omega)
      rw [hkr] at b
      rw [K2 r (by omega) (by omega), show (sign false : ZMod w.n) = -1 from rfl]
      ring
    · omega
  · rw [hm]
    have hj' : j = π ⟨t % alg.robots, Nat.mod_lt _ hk0'⟩ := Set.mem_singleton_iff.mp hj
    have hpl : (π.symm j).val = t % alg.robots := by rw [hj', Equiv.symm_apply_apply]
    obtain ⟨hm0, hm1⟩ := ia_m_self alg.robots _ t hk0' (π.symm j).isLt hpl
    have hr0 : ia_pos x alg.robots mv s0 π t j = ia_seg x (ia_st alg.robots mv s0 t) 0 := by
      unfold ia_pos; rw [hm0]
    have := ia_dest alg x mv fS oIn _ (hgood t) hIn hT hT' hS _
      (ia_pos_occ x mv s0 π hk0' t) j hr0
    show ia_seg x (ia_st alg.robots mv s0 (t + 1)) (ia_m alg.robots (π.symm j).val (t + 1)) = _
    rw [hm1]
    exact this.symm
  · have hpl : (π.symm j).val ≠ t % alg.robots := by
      intro h
      apply hj
      show j ∈ ({π _} : Set (Fin alg.robots))
      rw [Set.mem_singleton_iff, (Equiv.symm_apply_eq π).mp (Fin.ext (show (π.symm j).val =
        (⟨t % alg.robots, Nat.mod_lt _ hk0'⟩ : Fin alg.robots).val from h))]
    obtain ⟨hge, hm1⟩ := ia_m_other alg.robots _ t hk0' (π.symm j).isLt hpl
    show ia_seg x (ia_next alg.robots mv (ia_st alg.robots mv s0 t))
        (ia_m alg.robots (π.symm j).val (t + 1)) =
      ia_seg x (ia_st alg.robots mv s0 t) (ia_m alg.robots (π.symm j).val t)
    rw [hm1]
    exact ia_seg_shift x (hgood t) hge (ia_m_lt alg.robots _ t hk0' (π.symm j).isLt)
  · rw [hs, ho]
    exact ia_sched_ok alg.robots hk0' π
  · refine not_gathers_of_forall fun t hg => ?_
    have hgt := hgood t
    unfold ia_Good at hgt
    obtain ⟨g1, g2, g3, -, -⟩ := hgt
    obtain ⟨r1, hr1⟩ := (ia_pos_occ x mv s0 π hk0' t x).2
      ⟨_, by omega, ia_seg_M x _ g1⟩
    obtain ⟨r2, hr2⟩ := (ia_pos_occ x mv s0 π hk0' t _).2
      ⟨_, by omega, ia_seg_G x _ g2⟩
    have e : x = x - sign (ia_st alg.robots mv s0 t).b := hr1.symm.trans ((hg r1 r2).trans hr2)
    have hs0' : (sign (ia_st alg.robots mv s0 t).b : ZMod w.n) = 0 := by linear_combination e
    cases hb : (ia_st alg.robots mv s0 t).b
    · rw [hb] at hs0'
      exact h1 (neg_eq_zero.mp hs0')
    · rw [hb] at hs0'
      exact h1 hs0'

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
