module

public import MobilityMatters.Survey.ExplorationLuminous.TriangularTriangle

@[expose] public section

/-!
# Two robots with three colours explore every triangular grid (no common chirality, `φ = 1`)

[Das2025Triangular], algorithm AV123RL as we reconstruct it (`search/triangular/av123.py`), in the
variant `triangular-fsync-perpetual`: no common
chirality, but every robot keeps its own handedness for the whole run
(`frameConsistency = .perRobot`: "the clockwise sense remains the same in each round"); the
rotation of every frame is the adversary's in every round.  The light is the robot's only memory
(one state); the colours are `L`, `R` (the leader) and `F` (the follower).

* **The follower** (`F`) steps onto its partner's node.
* **The leader** (`L` or `R`) reads its last move `a` (the opposite of its partner's direction)
  and the six nodes `d_k = rot^(σ k) a` around it (`σ = +1` for `L`, `−1` for `R`, in its own
  frame), and looks the pattern of the existing ones up in a table (`tbl`): it moves to one of
  them, and may swap `L` and `R`.  The rule is written relative to `a`, so every rotation
  commutes with it; a mirror turns `σ` into `−σ` (`leaderOut_fwd`).  As the mirror bit of a robot
  is fixed, the **global side** `s = σ xor mirror` of the leader is a well-defined state of the
  abstract run (`LS`).
* **The start.**  The model gives both robots the same first colour (`initLight`), so the
  designated start is two leaders `L` on the nodes `(1, 0)` and `(1, 1)` of column `1`; in the
  first round the robot whose node opposite its partner is missing (the one on `(1, 0)`) turns
  `F`, and neither moves.  This is the only addition to the table of `search/triangular/av123.py`;
  the start of the leader walk is then `(1, 1)` with last move `(0, 1)`, which lies on the cycle
  for **both** global sides.
* **The abstract run** `next`: a boustrophedon over the columns, odd columns upwards and even
  columns downwards, `1 → a − 1` on the way right and `a − 2 → 0` on the way left; each column
  takes `b` rounds, and from both starts the run is periodic with period `per a b = 2 (a − 1) b`
  (`cycle`, `per_eq`); every node is visited (`cover`), hence in every period.  Every state of the
  run keeps the follower next to the leader on the grid (`good_run`).
* **The engine** (`step_corr`, `round0_corr`): one FSYNC round of the program, for every choice of
  rotations, is one step of the abstract run, with the leader's global side computed from its
  colour and its fixed mirror bit.  `cons_solves` is the result in the generated model.
* Simulated first on every grid `3 ≤ a, b ≤ 30` (`av123.py`) and in the engine's terms with random
  rotations (`av123_engine.py`).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.TriangularConsistent

open MobilityMatters.Graphs MobilityMatters.Common
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ExplorationLuminous.TriangularOneRobot
open MobilityMatters.Survey.ExplorationLuminous.TriangularPair

/-! ## A. The rule, relative to the last move -/

/-- The rotation by `k` sixths of a turn, counter-clockwise (`true`) or clockwise (`false`). -/
def rotS : Bool → ℕ → ℤ × ℤ → ℤ × ℤ
  | true, k, v => triRot^[k] v
  | false, k, v => triRotInv^[k] v

/-- **The table of AV123RL** (`search/triangular/av123_table.json`): from the existence of the six
nodes `d_0, …, d_5` around the leader, whether it swaps its colour and the index of its move
(`none`: it stays; that pattern never occurs). -/
def tbl : Bool → Bool → Bool → Bool → Bool → Bool → Bool × Option ℕ
  | true, true, true, true, false, false => (false, some 0)
  | true, true, true, true, true, true => (false, some 0)
  | true, true, true, true, false, true => (false, some 1)
  | true, true, false, true, true, true => (true, some 1)
  | true, false, false, true, true, true => (false, some 0)
  | false, true, true, true, false, false => (false, some 1)
  | false, false, true, true, false, false => (false, some 2)
  | false, false, true, true, true, false => (true, some 4)
  | false, false, false, true, true, false => (false, some 4)
  | false, false, false, true, true, true => (false, some 5)
  | _, _, _, _, _, _ => (false, none)

/-- The move of an index. -/
def mvOf (s : Bool) (v : ℤ × ℤ) : Option ℕ → ℤ × ℤ
  | some k => rotS s k v
  | none => 0

/-- **The leader's rule**: side `s`, last move `v`, and the existence of the nodes around
(`E z`: the node at the displacement `z` exists).  The answer: whether it swaps its colour, and
its move. -/
def leaderOut (s : Bool) (v : ℤ × ℤ) (E : ℤ × ℤ → Bool) : Bool × (ℤ × ℤ) :=
  let r := tbl (E (rotS s 0 v)) (E (rotS s 1 v)) (E (rotS s 2 v)) (E (rotS s 3 v))
    (E (rotS s 4 v)) (E (rotS s 5 v))
  (r.1, mvOf s v r.2)

/-! ### Frames and the rule -/

theorem fwd_triRot (f : TriFrame) (v : ℤ × ℤ) :
    f.fwd (triRot v) = if f.mirror then triRotInv (f.fwd v) else triRot (f.fwd v) := by
  obtain ⟨n, m⟩ := f
  obtain ⟨x, y⟩ := v
  fin_cases n <;> cases m <;>
    simp only [TriFrame.fwd, Function.iterate_succ_apply', Function.iterate_zero_apply, triRot,
      triRotInv, triMirror, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] <;>
    refine ⟨?_, ?_⟩ <;> first | trivial | ring

theorem fwd_triRotInv (f : TriFrame) (v : ℤ × ℤ) :
    f.fwd (triRotInv v) = if f.mirror then triRot (f.fwd v) else triRotInv (f.fwd v) := by
  obtain ⟨n, m⟩ := f
  obtain ⟨x, y⟩ := v
  fin_cases n <;> cases m <;>
    simp only [TriFrame.fwd, Function.iterate_succ_apply', Function.iterate_zero_apply, triRot,
      triRotInv, triMirror, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] <;>
    refine ⟨?_, ?_⟩ <;> first | trivial | ring

/-- **A frame turns the side `s` into `s xor mirror`.** -/
theorem fwd_rotS (f : TriFrame) (s : Bool) (k : ℕ) (v : ℤ × ℤ) :
    f.fwd (rotS s k v) = rotS (xor s f.mirror) k (f.fwd v) := by
  induction k with
  | zero => cases s <;> cases f.mirror <;> rfl
  | succ k ih =>
    cases s <;> cases hm : f.mirror <;>
      simp only [rotS, Function.iterate_succ_apply', fwd_triRot, fwd_triRotInv, hm,
        Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.xor_true, Bool.not_false,
        Bool.not_true] <;>
      simp only [rotS, hm, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true] at ih <;>
      rw [ih]

theorem rotS_fwd (f : TriFrame) (σ : Bool) (k : ℕ) (v : ℤ × ℤ) :
    rotS σ k (f.fwd v) = f.fwd (rotS (xor σ f.mirror) k v) := by
  rw [fwd_rotS, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- **The rule is the same in every frame**, up to the side: read through a frame `f`, the last
move and the nodes are renamed by `f`, the side `σ` becomes `σ xor mirror`, and so is the
answer. -/
theorem leaderOut_fwd (f : TriFrame) (σ : Bool) (v : ℤ × ℤ) (E : ℤ × ℤ → Bool) :
    leaderOut σ (f.fwd v) (fun z => E (f.bwd z)) =
      ((leaderOut (xor σ f.mirror) v E).1, f.fwd (leaderOut (xor σ f.mirror) v E).2) := by
  unfold leaderOut
  simp only [rotS_fwd, TriFrame.bwd_fwd]
  generalize tbl _ _ _ _ _ _ = r
  obtain ⟨fl, _ | k⟩ := r
  · simp [mvOf, TriFrame.fwd_zero]
  · simp [mvOf, rotS_fwd]

/-- The rule reads the six nodes `rotS s k v` only. -/
theorem leaderOut_congr (s : Bool) (v : ℤ × ℤ) (E E' : ℤ × ℤ → Bool)
    (h : ∀ k : ℕ, k < 6 → E (rotS s k v) = E' (rotS s k v)) :
    leaderOut s v E = leaderOut s v E' := by
  unfold leaderOut
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega)]

theorem hexNorm_rotS (s : Bool) (k : ℕ) (v : ℤ × ℤ) : hexNorm (rotS s k v) = hexNorm v := by
  induction k with
  | zero => cases s <;> rfl
  | succ k ih =>
    cases s <;> simp only [rotS, Function.iterate_succ_apply'] at ih ⊢ <;> rw [← ih]
    · generalize triRotInv^[k] v = w
      obtain ⟨x, y⟩ := w; simp only [triRotInv, hexNorm]; omega
    · generalize triRot^[k] v = w
      obtain ⟨x, y⟩ := w; simp only [triRot, hexNorm]; omega

/-! ## B. The abstract run -/

/-- **An abstract state**: the leader's node `p` (axial coordinates), its last move `v` (the
follower stands on `p − v`), and its global side `s`. -/
structure LS where
  p : ℤ × ℤ
  v : ℤ × ℤ
  s : Bool
  deriving DecidableEq

/-- The node at `q` exists, as a Boolean. -/
def ExB (a b : ℕ) (q : ℤ × ℤ) : Bool := decide (Ex a b q.1 q.2)

theorem ExB_true {a b : ℕ} {X Y : ℤ} (h : Ex a b X Y) : ExB a b (X, Y) = true := by
  simp [ExB, h]

theorem ExB_false {a b : ℕ} {X Y : ℤ} (h : ¬ Ex a b X Y) : ExB a b (X, Y) = false := by
  simp [ExB, h]

/-- **One round of the abstract run**: the leader applies the rule with global vectors and its
global side; the follower steps onto the leader's node. -/
def next (a b : ℕ) (st : LS) : LS :=
  let r := leaderOut st.s st.v (fun z => ExB a b (st.p + z))
  ⟨st.p + r.2, r.2, xor st.s r.1⟩

/-- The lowest node of column `x`, in axial coordinates. -/
def bot (x : ℤ) : ℤ := -(x / 2)
/-- The highest node of column `x`, in axial coordinates. -/
def top (b : ℕ) (x : ℤ) : ℤ := b - 1 - x / 2

/-- Unfold one round on a concrete last move and side, and decide every node by arithmetic. -/
macro "nsolve" : tactic => `(tactic| (
  simp only [next, leaderOut, rotS, Function.iterate_succ_apply', Function.iterate_zero_apply,
    triRot, triRotInv, Prod.mk_add_mk, add_zero, zero_add, neg_zero, neg_neg, bot, top,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  simp (disch := (unfold Ex; omega)) only [ExB_true, ExB_false]
  simp only [tbl, mvOf, rotS, Function.iterate_succ_apply', Function.iterate_zero_apply,
    triRot, triRotInv, Prod.mk_add_mk, add_zero, zero_add, neg_zero, neg_neg, LS.mk.injEq,
    Prod.mk.injEq, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, and_true,
    true_and, Bool.false_eq_true, ↓reduceIte]
  try omega))

/-! ### One round, case by case -/

/-- **Along a column**: both neighbours in the column exist, so the side columns decide the
pattern, and the leader goes straight on. -/
theorem next_travel {a b : ℕ} (ha : 3 ≤ a) {x y d : ℤ} (s : Bool) (hd : d = 1 ∨ d = -1)
    (h1 : Ex a b x (y - d)) (h2 : Ex a b x (y + d)) :
    next a b ⟨(x, y), (0, d), s⟩ = ⟨(x, y + d), (0, d), s⟩ := by
  unfold Ex at h1 h2
  rcases hd with rfl | rfl <;> cases s <;>
    rcases (show x = 0 ∨ x = a - 1 ∨ (0 < x ∧ x < a - 1) by omega) with hx | hx | hx <;> nsolve

/-! ### The states of a visit to a column

Odd columns are run upwards and even columns downwards.  A **visit** to column `x` is on the way
right (`r = true`) or on the way left (`r = false`); the side of the leader is `r` in the odd
columns and `!r` in the even ones.  `Vs`: the leader has just entered the column at its end;
`W`: one step later (the follower on the end); `Fs`: the leader at the far end. -/

/-- The state one step into a visit. -/
def W (b : ℕ) (x : ℤ) (r : Bool) : LS :=
  if x % 2 = 1 then ⟨(x, bot x + 1), (0, 1), r⟩ else ⟨(x, top b x - 1), (0, -1), !r⟩

/-- The state at the far end of a visit. -/
def Fs (b : ℕ) (x : ℤ) (r : Bool) : LS :=
  if x % 2 = 1 then ⟨(x, top b x), (0, 1), r⟩ else ⟨(x, bot x), (0, -1), !r⟩

/-- The state on entering a column. -/
def Vs (b : ℕ) (x : ℤ) (r : Bool) : LS :=
  if x % 2 = 1 then ⟨(x, bot x), if r then (1, 0) else (-1, 1), r⟩
  else ⟨(x, top b x), if r then (1, -1) else (-1, 0), !r⟩

/-- The visits of the cycle: columns `1, …, a − 1` on the way right, `0, …, a − 2` on the way
left. -/
def VV (a : ℕ) (x : ℤ) (r : Bool) : Prop :=
  if r then 1 ≤ x ∧ x + 1 ≤ a else 0 ≤ x ∧ x + 2 ≤ a

theorem iter_travel {a b : ℕ} (ha : 3 ≤ a) {x y d : ℤ} (s : Bool) (hd : d = 1 ∨ d = -1)
    (k : ℕ) (h1 : Ex a b x (y - d)) (h2 : Ex a b x (y + k * d)) :
    (next a b)^[k] ⟨(x, y), (0, d), s⟩ = ⟨(x, y + k * d), (0, d), s⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    unfold Ex at h1 h2
    rw [Function.iterate_succ_apply', ih (by
      unfold Ex; rcases hd with rfl | rfl <;> push_cast at h2 <;> omega)]
    rw [next_travel ha s hd (by unfold Ex; rcases hd with rfl | rfl <;> push_cast at h2 <;> omega)
      (by unfold Ex; rcases hd with rfl | rfl <;> push_cast at h2 <;> omega)]
    congr 2; push_cast; ring

theorem travel_W {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) {x : ℤ} (hx : 0 ≤ x ∧ x < a) (r : Bool) :
    (next a b)^[b - 2] (W b x r) = Fs b x r := by
  unfold W Fs
  split_ifs with hp
  · rw [iter_travel ha r (Or.inl rfl) (b - 2) (by unfold Ex bot; omega)
      (by unfold Ex bot; omega)]
    simp only [LS.mk.injEq, Prod.mk.injEq, true_and, and_true]
    unfold bot top; push_cast [Nat.cast_sub (by omega : 2 ≤ b)]; ring
  · rw [iter_travel ha (!r) (Or.inr rfl) (b - 2) (by unfold Ex top; omega)
      (by unfold Ex top; omega)]
    simp only [LS.mk.injEq, Prod.mk.injEq, true_and, and_true]
    unfold bot top; push_cast [Nat.cast_sub (by omega : 2 ≤ b)]; ring

/-! ### The turns at the far end of a column -/

theorem turn_R {a b : ℕ} (hb : 3 ≤ b) {x : ℤ} (h1 : 1 ≤ x) (h2 : x + 1 < a) :
    next a b (Fs b x true) = Vs b (x + 1) true := by
  rcases Int.emod_two_eq_zero_or_one x with hp | hp
  · have hq : ¬ x % 2 = 1 := by omega
    have hq' : (x + 1) % 2 = 1 := by omega
    simp only [Fs, Vs, hq, hq', ↓reduceIte, Bool.not_true]
    nsolve
  · have hq' : ¬ (x + 1) % 2 = 1 := by omega
    simp only [Fs, Vs, hp, hq', ↓reduceIte, Bool.not_true]
    nsolve

theorem turn_Rlast {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) {x : ℤ} (h1 : x + 1 = a) :
    next a b (Fs b x true) = Vs b (x - 1) false := by
  rcases Int.emod_two_eq_zero_or_one x with hp | hp
  · have hq : ¬ x % 2 = 1 := by omega
    have hq' : (x - 1) % 2 = 1 := by omega
    simp only [Fs, Vs, hq, hq', ↓reduceIte, Bool.not_true]
    nsolve
  · have hq' : ¬ (x - 1) % 2 = 1 := by omega
    simp only [Fs, Vs, hp, hq', ↓reduceIte, Bool.not_false]
    nsolve

theorem turn_L {a b : ℕ} (hb : 3 ≤ b) {x : ℤ} (h1 : 1 ≤ x) (h2 : x + 1 < a) :
    next a b (Fs b x false) = Vs b (x - 1) false := by
  rcases Int.emod_two_eq_zero_or_one x with hp | hp
  · have hq : ¬ x % 2 = 1 := by omega
    have hq' : (x - 1) % 2 = 1 := by omega
    simp only [Fs, Vs, hq, hq', ↓reduceIte, Bool.not_false]
    nsolve
  · have hq' : ¬ (x - 1) % 2 = 1 := by omega
    simp only [Fs, Vs, hp, hq', ↓reduceIte, Bool.not_false]
    nsolve

theorem turn_L0 {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    next a b (Fs b 0 false) = Vs b 1 true := by
  simp only [Fs, Vs, ↓reduceIte, Bool.not_false, Int.zero_emod, Int.one_emod_two]
  norm_num
  nsolve

/-! ### The entries into a column -/

theorem entry_T {a b : ℕ} (hb : 3 ≤ b) {x : ℤ} (h1 : 1 ≤ x) (h2 : x < a) :
    next a b (Vs b x true) = W b x true := by
  rcases Int.emod_two_eq_zero_or_one x with hp | hp
  · have hq : ¬ x % 2 = 1 := by omega
    simp only [Vs, W, hq, ↓reduceIte, Bool.not_true]
    rcases (show x + 1 < a ∨ x + 1 = a by omega) with hx | hx <;> nsolve
  · simp only [Vs, W, hp, ↓reduceIte]
    rcases (show x + 1 < a ∨ x + 1 = a by omega) with hx | hx <;> nsolve

theorem entry_F {a b : ℕ} (_ha : 3 ≤ a) (hb : 3 ≤ b) {x : ℤ} (h1 : 0 ≤ x) (h2 : x + 1 < a) :
    next a b (Vs b x false) = W b x false := by
  rcases Int.emod_two_eq_zero_or_one x with hp | hp
  · have hq : ¬ x % 2 = 1 := by omega
    simp only [Vs, W, hq, ↓reduceIte, Bool.not_false, Bool.false_eq_true]
    rcases (show x = 0 ∨ 2 ≤ x by omega) with hx | hx <;> nsolve
  · simp only [Vs, W, hp, ↓reduceIte, Bool.false_eq_true]
    nsolve

/-! ### One visit -/

theorem visit_step {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) {x x' : ℤ} {r r' : Bool}
    (hx : 0 ≤ x ∧ x < a) (ht : next a b (Fs b x r) = Vs b x' r')
    (he : next a b (Vs b x' r') = W b x' r') :
    (next a b)^[b] (W b x r) = W b x' r' := by
  have e : (next a b)^[b] = (next a b)^[1 + 1 + (b - 2)] := by congr 1; omega
  rw [e, Function.iterate_add_apply, travel_W ha hb hx, Function.iterate_add_apply,
    Function.iterate_one, ht, he]

theorem visit_R {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) {x : ℤ} (h1 : 1 ≤ x) (h2 : x + 1 < a) :
    (next a b)^[b] (W b x true) = W b (x + 1) true :=
  visit_step ha hb (by omega) (turn_R hb h1 h2) (entry_T hb (by omega) h2)

theorem visit_Rlast {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) {x : ℤ} (h1 : x + 1 = a) :
    (next a b)^[b] (W b x true) = W b (x - 1) false :=
  visit_step ha hb (by omega) (turn_Rlast ha hb h1) (entry_F ha hb (by omega) (by omega))

theorem visit_L {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) {x : ℤ} (h1 : 1 ≤ x) (h2 : x + 1 < a) :
    (next a b)^[b] (W b x false) = W b (x - 1) false :=
  visit_step ha hb (by omega) (turn_L hb h1 h2) (entry_F ha hb (by omega) (by omega))

theorem visit_L0 {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    (next a b)^[b] (W b 0 false) = W b 1 true :=
  visit_step ha hb (by omega) (turn_L0 ha hb) (entry_T hb (by omega) (by omega))

/-! ### The sweeps and the cycle -/

theorem sweepR {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (k : ℕ) (hk : k + 2 ≤ a) :
    (next a b)^[k * b] (W b 1 true) = W b (1 + k) true := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * b = b + k * b by ring, Function.iterate_add_apply, ih (by omega),
      visit_R ha hb (by omega) (by omega)]
    congr 1

theorem sweepL {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (k : ℕ) (hk : k + 2 ≤ a) :
    (next a b)^[k * b] (W b ((a : ℤ) - 2) false) = W b ((a : ℤ) - 2 - k) false := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * b = b + k * b by ring, Function.iterate_add_apply, ih (by omega),
      visit_L ha hb (by omega) (by omega)]
    congr 1; push_cast; ring

/-- From the visit of column `1` on the way left to the one on the way right. -/
theorem hFT {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    (next a b)^[b + b] (W b 1 false) = W b 1 true := by
  rw [Function.iterate_add_apply, visit_L ha hb (by omega) (by omega)]
  exact visit_L0 ha hb

/-- From the visit of column `1` on the way right to the one on the way left. -/
theorem hTF {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    (next a b)^[(a - 3) * b + (b + (a - 2) * b)] (W b 1 true) = W b 1 false := by
  rw [Function.iterate_add_apply, Function.iterate_add_apply, sweepR ha hb (a - 2) (by omega),
    show (1 : ℤ) + ((a - 2 : ℕ) : ℤ) = (a : ℤ) - 1 by omega,
    visit_Rlast ha hb (by omega), show (a : ℤ) - 1 - 1 = (a : ℤ) - 2 by ring,
    sweepL ha hb (a - 3) (by omega)]
  congr 1; omega

/-- **The period** of the run: `2 (a − 1) b` rounds (`per_eq`). -/
def per (a b : ℕ) : ℕ := (a - 3) * b + (b + (a - 2) * b) + (b + b)

theorem per_eq {a b : ℕ} (ha : 3 ≤ a) : per a b = 2 * (a - 1) * b := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 3 := ⟨a - 3, by omega⟩
  simp only [per, show c + 3 - 3 = c by omega, show c + 3 - 2 = c + 1 by omega,
    show c + 3 - 1 = c + 2 by omega]
  ring

theorem per_pos {a b : ℕ} (_ha : 3 ≤ a) (hb : 3 ≤ b) : 1 ≤ per a b := by
  unfold per; omega

/-- **The run is periodic**, from both starts. -/
theorem cycle {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (s : Bool) :
    (next a b)^[per a b] (W b 1 s) = W b 1 s := by
  cases s
  · rw [per, Function.iterate_add_apply, hFT ha hb, hTF ha hb]
  · rw [per, add_comm, Function.iterate_add_apply, hTF ha hb, hFT ha hb]

theorem iterate_period {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (s : Bool) (n k : ℕ) :
    (next a b)^[n + k * per a b] (W b 1 s) = (next a b)^[n] (W b 1 s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) * per a b = (n + k * per a b) + per a b by ring,
      Function.iterate_add_apply, cycle ha hb, ih]

/-! ### Every node is visited -/

/-- Some robot stands on `q`: the leader, or the follower on `p − v`. -/
def Occ (st : LS) (q : ℤ × ℤ) : Prop := st.p = q ∨ st.p - st.v = q

theorem cover_visit {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) {x Y : ℤ} (hx : 0 ≤ x ∧ x < a)
    (hE : Ex a b x Y) (r : Bool) : ∃ j, Occ ((next a b)^[j] (W b x r)) (x, Y) := by
  unfold W
  unfold Ex at hE
  split_ifs with hp
  · rcases (show Y = bot x ∨ bot x + 1 ≤ Y by unfold bot; omega) with h | h
    · exact ⟨0, Or.inr (by simp [h])⟩
    · refine ⟨(Y - bot x - 1).toNat, Or.inl ?_⟩
      rw [iter_travel ha r (Or.inl rfl) _ (by unfold Ex bot; omega) (by unfold Ex bot; omega)]
      simp only [Prod.mk.injEq, true_and]; omega
  · rcases (show Y = top b x ∨ Y + 1 ≤ top b x by unfold top; omega) with h | h
    · exact ⟨0, Or.inr (by simp [h])⟩
    · refine ⟨(top b x - 1 - Y).toNat, Or.inl ?_⟩
      rw [iter_travel ha (!r) (Or.inr rfl) _ (by unfold Ex top; omega) (by unfold Ex top; omega)]
      simp only [Prod.mk.injEq, true_and]; omega

theorem coverT {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) {X Y : ℤ} (hE : Ex a b X Y) :
    ∃ n, Occ ((next a b)^[n] (W b 1 true)) (X, Y) := by
  have hX : 0 ≤ X ∧ X < a := ⟨hE.1, hE.2.1⟩
  rcases (show X = 0 ∨ 1 ≤ X by omega) with h | h
  · subst h
    obtain ⟨j, hj⟩ := cover_visit ha hb hX hE false
    refine ⟨j + ((a - 2) * b + (b + (a - 2) * b)), ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
      sweepR ha hb (a - 2) (by omega), show (1 : ℤ) + ((a - 2 : ℕ) : ℤ) = (a : ℤ) - 1 by omega,
      visit_Rlast ha hb (by omega), show (a : ℤ) - 1 - 1 = (a : ℤ) - 2 by ring,
      sweepL ha hb (a - 2) (by omega), show (a : ℤ) - 2 - ((a - 2 : ℕ) : ℤ) = 0 by omega]
    exact hj
  · obtain ⟨j, hj⟩ := cover_visit ha hb hX hE true
    refine ⟨j + (X - 1).toNat * b, ?_⟩
    rw [Function.iterate_add_apply, sweepR ha hb _ (by omega),
      show (1 : ℤ) + ((X - 1).toNat : ℤ) = X by omega]
    exact hj

/-- **Every node is visited**, from both starts. -/
theorem cover {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (s : Bool) {X Y : ℤ} (hE : Ex a b X Y) :
    ∃ n, Occ ((next a b)^[n] (W b 1 s)) (X, Y) := by
  cases s
  · obtain ⟨n, hn⟩ := coverT ha hb hE
    exact ⟨n + (b + b), by rw [Function.iterate_add_apply, hFT ha hb]; exact hn⟩
  · exact coverT ha hb hE

/-! ### The shape of the run -/

/-- **A state of the run**: the last move is a unit vector, and both robots stand on nodes. -/
def Good (a b : ℕ) (st : LS) : Prop :=
  hexNorm st.v = 1 ∧ Ex a b st.p.1 st.p.2 ∧ Ex a b (st.p - st.v).1 (st.p - st.v).2

theorem good_travel {a b : ℕ} (ha : 3 ≤ a) (_hb : 3 ≤ b) {x : ℤ} (hx : 0 ≤ x ∧ x < a)
    (r : Bool) (j : ℕ) (hj : j + 2 ≤ b) : Good a b ((next a b)^[j] (W b x r)) := by
  unfold W
  split_ifs with hp
  · rw [iter_travel ha r (Or.inl rfl) _ (by unfold Ex bot; omega) (by unfold Ex bot; omega)]
    refine ⟨by simp [hexNorm], ?_, ?_⟩ <;> simp only [Prod.mk_sub_mk, Ex, bot] <;> omega
  · rw [iter_travel ha (!r) (Or.inr rfl) _ (by unfold Ex top; omega) (by unfold Ex top; omega)]
    refine ⟨by simp [hexNorm], ?_, ?_⟩ <;> simp only [Prod.mk_sub_mk, Ex, top] <;> omega

theorem good_V {a b : ℕ} (hb : 3 ≤ b) {x : ℤ} {r : Bool} (h : VV a x r) : Good a b (Vs b x r) := by
  unfold VV at h
  unfold Vs
  cases r <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> split_ifs with hp <;>
    refine ⟨by simp [hexNorm], ?_, ?_⟩ <;> simp only [Prod.mk_sub_mk, Ex, bot, top] <;> omega

/-- **One visit leads to the next one**, through its last entry state. -/
theorem visit_any {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) {x : ℤ} {r : Bool} (h : VV a x r) :
    ∃ x' r', VV a x' r' ∧ next a b (Fs b x r) = Vs b x' r' ∧
      next a b (Vs b x' r') = W b x' r' := by
  unfold VV at h
  cases r <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · rcases (show x = 0 ∨ 1 ≤ x by omega) with hx | hx
    · subst hx
      exact ⟨1, true, by unfold VV; simp; omega, turn_L0 ha hb, entry_T hb (by omega) (by omega)⟩
    · exact ⟨x - 1, false, by unfold VV; simp; omega, turn_L hb hx (by omega),
        entry_F ha hb (by omega) (by omega)⟩
  · rcases (show x + 1 < a ∨ x + 1 = a by omega) with hx | hx
    · exact ⟨x + 1, true, by unfold VV; simp; omega, turn_R hb h.1 hx,
        entry_T hb (by omega) (by omega)⟩
    · exact ⟨x - 1, false, by unfold VV; simp; omega, turn_Rlast ha hb hx,
        entry_F ha hb (by omega) (by omega)⟩

theorem VV_bounds {a : ℕ} {x : ℤ} {r : Bool} (h : VV a x r) : 0 ≤ x ∧ x < a := by
  unfold VV at h; cases r <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega

theorem good_visit {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) {x : ℤ} {r : Bool} (h : VV a x r)
    (j : ℕ) (hj : j < b) : Good a b ((next a b)^[j] (W b x r)) := by
  rcases (show j + 2 ≤ b ∨ j = (b - 2) + 1 by omega) with hj' | hj'
  · exact good_travel ha hb (VV_bounds h) r j hj'
  · obtain ⟨x', r', h', ht, -⟩ := visit_any ha hb h
    rw [hj', Function.iterate_succ_apply', travel_W ha hb (VV_bounds h), ht]
    exact good_V hb h'

/-- Every state of the run is a state of some visit. -/
theorem run_visit {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (s : Bool) (n : ℕ) :
    ∃ x r j, VV a x r ∧ j < b ∧ (next a b)^[n] (W b 1 s) = (next a b)^[j] (W b x r) := by
  induction n with
  | zero =>
    refine ⟨1, s, 0, ?_, by omega, rfl⟩
    unfold VV; cases s <;> simp <;> omega
  | succ n ih =>
    obtain ⟨x, r, j, hv, hj, he⟩ := ih
    rw [Function.iterate_succ_apply', he]
    rcases (show j + 1 < b ∨ j + 1 = b by omega) with h | h
    · exact ⟨x, r, j + 1, hv, h, by rw [Function.iterate_succ_apply']⟩
    · obtain ⟨x', r', h', ht, hen⟩ := visit_any ha hb hv
      refine ⟨x', r', 0, h', by omega, ?_⟩
      have hj : j = (b - 2) + 1 := by omega
      rw [hj, Function.iterate_succ_apply', travel_W ha hb (VV_bounds hv), ht, hen]
      rfl

theorem good_run {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (s : Bool) (n : ℕ) :
    Good a b ((next a b)^[n] (W b 1 s)) := by
  obtain ⟨x, r, j, hv, hj, he⟩ := run_visit ha hb s n
  rw [he]
  exact good_visit ha hb hv j hj

/-! ## C. The program in the engine -/

/-- The colours: `L` and `R` (the leader, its two sides) and `F` (the follower). -/
abbrev Col := Fin 3

/-- The leader's colour naming the counter-clockwise side of its frame. -/
def cL : Col := 0
/-- The leader's colour naming the clockwise side of its frame. -/
def cR : Col := 1
/-- The follower's colour. -/
def cF : Col := 2

/-- The side a leader's colour names in its own frame. -/
def sideCol (c : Col) : Bool := decide (c = cL)

/-- `L` and `R` exchanged. -/
def swapC (c : Col) : Col := if c = cL then cR else cL

theorem sideCol_swapC (c : Col) : sideCol (swapC c) = !sideCol c := by
  fin_cases c <;> decide

theorem swapC_ne (c : Col) : swapC c ≠ cF := by
  fin_cases c <;> decide

open Classical in
/-- The colour on a node with one robot (`F` if there is none or several). -/
noncomputable def colAtC (m : Multiset Col) : Col :=
  if h : ∃ k, m = {k} then Classical.choose h else cF

theorem colAtC_single (k : Col) : colAtC {k} = k := by
  have h : ∃ k', ({k} : Multiset Col) = {k'} := ⟨k, rfl⟩
  unfold colAtC; rw [dite_eq_left h]
  exact (Multiset.singleton_inj.1 (Classical.choose_spec h)).symm

open Classical in
/-- **The Compute phase.**  The robot reads its own colour, its partner's name `δ` and colour.
* `F`: it steps onto its partner.
* Two leaders (only at the start): the robot whose node opposite its partner exists stays a
  leader, the other turns `F`; neither moves.
* A leader with an `F` partner: the rule of the leader with its last move `−δ` and the side its
  colour names; it swaps `L` and `R` when the table says so. -/
noncomputable def logicC (v : HopView (ℤ × ℤ) Col) : Col × (ℤ × ℤ) :=
  let own := colAtC (v.colours 0)
  let δ := partnerDir v
  if own = cF then (cF, δ)
  else if colAtC (v.colours δ) ≠ cF then
    (if -δ ∈ v.visible then own else cF, 0)
  else
    let r := leaderOut (sideCol own) (-δ) (fun z => decide (z ∈ v.visible))
    (if r.1 then swapC own else own, r.2)

/-- **The program**: two robots on the nodes `(1, 0)` and `(1, 1)`, both showing `L`, three
colours, **one state** (the light is the only memory).  It does not read the sides of the
grid. -/
noncomputable def consProgram : TriRobotProgram 3 1 where
  robots := 2
  initPos _ _ ha _ i := (⟨1, by omega⟩, ⟨i.val, by have := i.isLt; omega⟩)
  init := 0
  initLight := cL
  compute _ _ st v := (st, (logicC v).1, .step (logicC v).2)
  stopped _ := False
  staysWhenStopped _ _ _ _ h := h.elim

/-- **The algorithm**: two robots, three colours, one state. -/
noncomputable def consAlg : TriRobotAlgorithm := ⟨3, 1, consProgram⟩

/-! ### What a robot sees (`φ = 1`) -/

section viewC

variable {a b k : ℕ} {C : Type*} (adv : Fin k → TriFrame) (cfg : Fin k → (Fin a × Fin b) × C)
  (i : Fin k)

theorem viewC_colours (hnear : ∀ j, hexNorm (triAxial (cfg j).1 - triAxial (cfg i).1) ≤ 1)
    (δ : ℤ × ℤ) :
    (triView a b 1 adv cfg i).colours δ =
      ((Finset.univ.filter (fun j => (adv i).fwd (triAxial (cfg j).1 - triAxial (cfg i).1) = δ)).val).map
        (fun j => (cfg j).2) := by
  simp only [triView]
  congr 2
  ext j; simp [TriangularTriangle.dist_le_one_of (hnear j)]

theorem viewC_single (hnear : ∀ j, hexNorm (triAxial (cfg j).1 - triAxial (cfg i).1) ≤ 1)
    (hinj : Function.Injective (fun j => (cfg j).1)) (j : Fin k) :
    (triView a b 1 adv cfg i).colours ((adv i).fwd (triAxial (cfg j).1 - triAxial (cfg i).1)) =
      {(cfg j).2} := by
  rw [viewC_colours adv cfg i hnear]
  have : Finset.univ.filter (fun l => (adv i).fwd (triAxial (cfg l).1 - triAxial (cfg i).1) =
      (adv i).fwd (triAxial (cfg j).1 - triAxial (cfg i).1)) = {j} := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have := fwd_injective _ h
      exact hinj (triAxial_injective a b (by simpa using this))
    · rintro rfl; rfl
  rw [this]; simp

theorem visibleC_unit (Q : ℤ × ℤ) (hQ : hexNorm Q = 1) :
    (adv i).fwd Q ∈ (triView a b 1 adv cfg i).visible ↔ Ex a b (triAxial (cfg i).1 + Q).1
      (triAxial (cfg i).1 + Q).2 := by
  rw [← exists_node_iff]
  constructor
  · rintro ⟨w, -, hw⟩
    refine ⟨w, ?_⟩
    have := fwd_injective _ hw
    rw [Prod.mk.eta, ← this]; abel
  · rintro ⟨w, hw⟩
    rw [Prod.mk.eta] at hw
    exact ⟨w, TriangularTriangle.dist_le_one_of (by rw [hw]; simp [hQ]), by rw [hw]; congr 1; abel⟩

end viewC

/-! ### The Compute phase of a pair of adjacent robots -/

section logic

variable {a b : ℕ} (adv : Fin 2 → TriFrame) (cfg : Fin 2 → (Fin a × Fin b) × Col)

theorem other_zero : other (0 : Fin 2) = 1 := rfl
theorem other_one : other (1 : Fin 2) = 0 := rfl

/-- Two adjacent robots: each sees itself at the origin and its partner at its name. -/
theorem pair_facts (i : Fin 2) (hP : hexNorm (triAxial (cfg (other i)).1 - triAxial (cfg i).1) = 1) :
    colAtC ((triView a b 1 adv cfg i).colours 0) = (cfg i).2 ∧
      partnerDir (triView a b 1 adv cfg i) =
        (adv i).fwd (triAxial (cfg (other i)).1 - triAxial (cfg i).1) ∧
      colAtC ((triView a b 1 adv cfg i).colours
        ((adv i).fwd (triAxial (cfg (other i)).1 - triAxial (cfg i).1))) = (cfg (other i)).2 := by
  have hne : (cfg (other i)).1 ≠ (cfg i).1 := by
    intro h; rw [h, sub_self] at hP; simp [hexNorm] at hP
  have hnear : ∀ j, hexNorm (triAxial (cfg j).1 - triAxial (cfg i).1) ≤ 1 := by
    intro j
    rcases eq_or_other i j with rfl | rfl
    · simp [hexNorm]
    · omega
  have hinj : Function.Injective (fun j => (cfg j).1) := by
    intro j l hjl
    simp only at hjl
    by_contra hjl'
    rcases eq_or_other i j with hj | hj <;> rcases eq_or_other i l with hl | hl <;> subst hj hl
    · exact hjl' rfl
    · exact hne hjl.symm
    · exact hne hjl
    · exact hjl' rfl
  refine ⟨?_, partnerDir_eq adv cfg le_rfl i hP, ?_⟩
  · have := viewC_single adv cfg i hnear hinj i
    rw [sub_self, TriFrame.fwd_zero] at this
    rw [this, colAtC_single]
  · rw [viewC_single adv cfg i hnear hinj (other i), colAtC_single]

/-- **The follower** steps onto its partner. -/
theorem logic_follower (hP : hexNorm (triAxial (cfg 1).1 - triAxial (cfg 0).1) = 1)
    (hc : (cfg 0).2 = cF) :
    logicC (triView a b 1 adv cfg 0) = (cF, (adv 0).fwd (triAxial (cfg 1).1 - triAxial (cfg 0).1)) := by
  obtain ⟨h1, h2, -⟩ := pair_facts adv cfg 0 hP
  unfold logicC
  simp only [h1, hc, ↓reduceIte, h2, other_zero]

/-- **Two leaders**: the one whose node opposite its partner exists stays, the other turns `F`. -/
theorem logic_two (i : Fin 2)
    (hP : hexNorm (triAxial (cfg (other i)).1 - triAxial (cfg i).1) = 1)
    (hc : (cfg i).2 ≠ cF) (hc' : (cfg (other i)).2 ≠ cF) :
    logicC (triView a b 1 adv cfg i) =
      (if Ex a b (triAxial (cfg i).1 + (triAxial (cfg i).1 - triAxial (cfg (other i)).1)).1
          (triAxial (cfg i).1 + (triAxial (cfg i).1 - triAxial (cfg (other i)).1)).2
        then (cfg i).2 else cF, 0) := by
  obtain ⟨h1, h2, h3⟩ := pair_facts adv cfg i hP
  have hvis := visibleC_unit adv cfg i (triAxial (cfg i).1 - triAxial (cfg (other i)).1)
    (by rw [← hexNorm_neg, neg_sub]; exact hP)
  have hm : -((adv i).fwd (triAxial (cfg (other i)).1 - triAxial (cfg i).1)) =
      (adv i).fwd (triAxial (cfg i).1 - triAxial (cfg (other i)).1) := by
    rw [← fwd_neg, neg_sub]
  unfold logicC
  simp only [h1, hc, ↓reduceIte, h2, h3, ne_eq, hc', not_false_eq_true]
  rw [h2, hm]
  by_cases hE : Ex a b (triAxial (cfg i).1 + (triAxial (cfg i).1 - triAxial (cfg (other i)).1)).1
      (triAxial (cfg i).1 + (triAxial (cfg i).1 - triAxial (cfg (other i)).1)).2
  · rw [ite_eq_left (hvis.2 hE), ite_eq_left hE]
  · rw [ite_eq_right (fun h => hE (hvis.1 h)), ite_eq_right hE]

/-- **The leader** applies the rule with its global side `sideCol c xor mirror`. -/
theorem logic_leader (hP : hexNorm (triAxial (cfg 0).1 - triAxial (cfg 1).1) = 1)
    (hc0 : (cfg 0).2 = cF) (hc1 : (cfg 1).2 ≠ cF) :
    logicC (triView a b 1 adv cfg 1) =
      (if (leaderOut (xor (sideCol (cfg 1).2) (adv 1).mirror)
            (triAxial (cfg 1).1 - triAxial (cfg 0).1) (fun z => ExB a b (triAxial (cfg 1).1 + z))).1
        then swapC (cfg 1).2 else (cfg 1).2,
       (adv 1).fwd (leaderOut (xor (sideCol (cfg 1).2) (adv 1).mirror)
            (triAxial (cfg 1).1 - triAxial (cfg 0).1) (fun z => ExB a b (triAxial (cfg 1).1 + z))).2) := by
  obtain ⟨h1, h2, h3⟩ := pair_facts adv cfg 1 hP
  rw [other_one] at h2 h3
  set v := triAxial (cfg 1).1 - triAxial (cfg 0).1 with hv
  have hvn : hexNorm v = 1 := by rw [hv, ← hexNorm_neg, neg_sub]; exact hP
  have hδ : -((adv 1).fwd (triAxial (cfg 0).1 - triAxial (cfg 1).1)) = (adv 1).fwd v := by
    rw [← fwd_neg, neg_sub]
  unfold logicC
  simp only [h1, hc1, ↓reduceIte, h2, h3, hc0, ne_eq, not_true_eq_false, hδ]
  rw [leaderOut_congr _ _ _ (fun z => ExB a b (triAxial (cfg 1).1 + (adv 1).bwd z)) (by
    intro k _
    rw [rotS_fwd, TriFrame.bwd_fwd, ExB, decide_eq_decide]
    exact visibleC_unit adv cfg 1 _ (by rw [hexNorm_rotS]; exact hvn))]
  have h := leaderOut_fwd (adv 1) (sideCol (cfg 1).2) v (fun y => ExB a b (triAxial (cfg 1).1 + y))
  rw [h]

end logic

/-! ### One round of the program is one step of the abstract run -/

/-- **The configuration and the abstract state agree**: robot `1` is the leader on `p`, robot
`0` the follower on `p − v` with colour `F`, and the leader's colour names the global side `s`
through its mirror bit `m`. -/
def Corr {a b : ℕ} (cfg : Fin 2 → ((Fin a × Fin b) × Col) × Fin 1) (st : LS) (m : Bool) : Prop :=
  triAxial (cfg 1).1.1 = st.p ∧ triAxial (cfg 0).1.1 = st.p - st.v ∧ (cfg 0).1.2 = cF ∧
    (cfg 1).1.2 ≠ cF ∧ xor (sideCol (cfg 1).1.2) m = st.s

local notation "CSys" w => Assemble.GraphRobots.triSystem (TriRobotInstance.a w)
  (TriRobotInstance.b w) 1 Col consProgram.robots
local notation "CAlg" w => consProgram.toAlgorithm (TriRobotInstance.a w) (TriRobotInstance.b w) 1

open Classical in
theorem step_corr (w : TriRobotInstance) (adv : Fin 2 → TriFrame)
    (cfg : Fin 2 → ((Fin w.a × Fin w.b) × Col) × Fin 1) (st : LS) (m : Bool)
    (hm : (adv 1).mirror = m) (hg : Good w.a w.b st) (hg' : Good w.a w.b (next w.a w.b st))
    (hc : Corr cfg st m) :
    Corr (step (CSys w) (CAlg w) Set.univ adv cfg) (next w.a w.b st) m := by
  obtain ⟨h1, h0, hc0, hc1, hs⟩ := hc
  have hv : triAxial (cfg 1).1.1 - triAxial (cfg 0).1.1 = st.v := by rw [h1, h0]; abel
  have hP1 : hexNorm (triAxial (cfg 1).1.1 - triAxial (cfg 0).1.1) = 1 := by rw [hv]; exact hg.1
  have hP0 : hexNorm (triAxial (cfg 0).1.1 - triAxial (cfg 1).1.1) = 1 := by
    rw [← hexNorm_neg, neg_sub]; exact hP1
  have hlead := logic_leader adv (fun j => (cfg j).1) hP0 hc0 hc1
  have hside : xor (sideCol (cfg 1).1.2) (adv 1).mirror = st.s := by rw [hm]; exact hs
  rw [hside, hv, h1] at hlead
  set r := leaderOut st.s st.v (fun z => ExB w.a w.b (st.p + z)) with hr
  have hnext : next w.a w.b st = ⟨st.p + r.2, r.2, xor st.s r.1⟩ := rfl
  have hfol := logic_follower adv (fun j => (cfg j).1) hP1 hc0
  have hout1 : (CAlg w).compute (cfg 1).2 ((CSys w).look adv (fun j => (cfg j).1) (1 : Fin 2)) =
      ((cfg 1).2, if r.1 then swapC (cfg 1).1.2 else (cfg 1).1.2, .step ((adv 1).fwd r.2)) := by
    show ((cfg 1).2, (logicC (triView w.a w.b 1 adv (fun j => (cfg j).1) 1)).1,
      RobotAct.step (logicC (triView w.a w.b 1 adv (fun j => (cfg j).1) 1)).2) = _
    rw [hlead]; rfl
  have hout0 : (CAlg w).compute (cfg 0).2 ((CSys w).look adv (fun j => (cfg j).1) (0 : Fin 2)) =
      ((cfg 0).2, cF, .step ((adv 0).fwd (triAxial (cfg 1).1.1 - triAxial (cfg 0).1.1))) := by
    show ((cfg 0).2, (logicC (triView w.a w.b 1 adv (fun j => (cfg j).1) 0)).1,
      RobotAct.step (logicC (triView w.a w.b 1 adv (fun j => (cfg j).1) 0)).2) = _
    rw [hfol]; rfl
  obtain ⟨hr1, hEx, -⟩ := hg'
  rw [hnext] at hr1 hEx ⊢
  simp only at hr1 hEx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the leader moves to `p + r.2`
    rw [step_active_position (CSys w) (CAlg w) Set.univ adv cfg (Set.mem_univ (1 : Fin 2)), hout1]
    obtain ⟨T, hT⟩ := (exists_node_iff w.a w.b _ _).2 hEx
    rw [Prod.mk.eta] at hT
    have hTm : triAxial T - triAxial (cfg 1).1.1 = r.2 := by rw [hT, h1]; abel
    have hadj : (triGraph w.a w.b).Adj (cfg 1).1.1 T := by
      show hexNorm (triAxial T - triAxial (cfg 1).1.1) = 1
      rw [hTm]; exact hr1
    refine (congrArg triAxial
      (move_target (φ := 1) adv (fun j => (cfg j).1) 1 ((adv 1).fwd r.2) T hadj (by rw [hTm]))).trans ?_
    exact hT
  · -- the follower moves onto the leader's node
    rw [step_active_position (CSys w) (CAlg w) Set.univ adv cfg (Set.mem_univ (0 : Fin 2)), hout0]
    have hadj : (triGraph w.a w.b).Adj (cfg 0).1.1 (cfg 1).1.1 := hP1
    refine (congrArg triAxial
      (move_target (φ := 1) adv (fun j => (cfg j).1) 0 _ (cfg 1).1.1 hadj rfl)).trans ?_
    show triAxial (cfg 1).1.1 = st.p + r.2 - r.2
    rw [h1, add_sub_cancel_right]
  · rw [step_active_light (CSys w) (CAlg w) Set.univ adv cfg (Set.mem_univ (0 : Fin 2)), hout0]
  · rw [step_active_light (CSys w) (CAlg w) Set.univ adv cfg (Set.mem_univ (1 : Fin 2)), hout1]
    split_ifs
    · exact swapC_ne _
    · exact hc1
  · rw [step_active_light (CSys w) (CAlg w) Set.univ adv cfg (Set.mem_univ (1 : Fin 2)), hout1]
    split_ifs with hfl
    · rw [sideCol_swapC, hfl, ← hs]
      cases sideCol (cfg 1).1.2 <;> cases m <;> rfl
    · rw [Bool.not_eq_true] at hfl
      rw [hfl, Bool.xor_false]; exact hs

/-! ### The first round -/

theorem W_one (b : ℕ) (s : Bool) : W b 1 s = ⟨(1, 1), (0, 1), s⟩ := by
  simp [W, bot]

open Classical in
/-- **The first round**: two leaders on `(1, 0)` and `(1, 1)`; the lower one turns `F`, nobody
moves.  The state is then the start of the leader walk, with the side that `L` names through the
leader's mirror bit. -/
theorem round0_corr (w : TriRobotInstance) (adv : Fin 2 → TriFrame) :
    Corr (step (CSys w) (CAlg w) Set.univ adv (startDesignated consProgram w 1))
      (W w.b 1 (!(adv 1).mirror)) (adv 1).mirror := by
  set cfg : Fin 2 → ((Fin w.a × Fin w.b) × Col) × Fin 1 :=
    startDesignated consProgram w 1 with hcfg
  have hb := w.hb
  have ha := w.ha
  have hp0 : triAxial (cfg 0).1.1 = (1, 0) := by
    simp [hcfg, startDesignated, Assumptions.Model.Topology.Triangular.startConfig,
      initialConfiguration, Assumptions.Engine.Start.Designated.meaning, consProgram,
      triAxial]
  have hp1 : triAxial (cfg 1).1.1 = (1, 1) := by
    simp [hcfg, startDesignated, Assumptions.Model.Topology.Triangular.startConfig,
      initialConfiguration, Assumptions.Engine.Start.Designated.meaning, consProgram,
      triAxial]
  have hcol : ∀ j, (cfg j).1.2 = cL := fun j => rfl
  have hP0 : hexNorm (triAxial (cfg (other 0)).1.1 - triAxial (cfg 0).1.1) = 1 := by
    rw [other_zero, hp0, hp1]; decide
  have hP1 : hexNorm (triAxial (cfg (other 1)).1.1 - triAxial (cfg 1).1.1) = 1 := by
    rw [other_one, hp0, hp1]; decide
  have hLF : cL ≠ cF := by decide
  have hL0 := logic_two adv (fun j => (cfg j).1) 0 hP0 (by rw [hcol]; exact hLF)
    (by rw [hcol]; exact hLF)
  have hL1 := logic_two adv (fun j => (cfg j).1) 1 hP1 (by rw [hcol]; exact hLF)
    (by rw [hcol]; exact hLF)
  simp only [other_zero, other_one, hp0, hp1, hcol] at hL0 hL1
  have e0 : ¬ Ex w.a w.b ((1, 0) + ((1, 0) - (1, 1)) : ℤ × ℤ).1 ((1, 0) + ((1, 0) - (1, 1)) : ℤ × ℤ).2 := by
    simp [Ex]
  have e1 : Ex w.a w.b ((1, 1) + ((1, 1) - (1, 0)) : ℤ × ℤ).1 ((1, 1) + ((1, 1) - (1, 0)) : ℤ × ℤ).2 := by
    simp [Ex]; omega
  rw [ite_eq_right e0] at hL0
  rw [ite_eq_left e1] at hL1
  have hc : ∀ i : Fin 2, (CAlg w).compute (cfg i).2 ((CSys w).look adv (fun j => (cfg j).1) i) =
      ((cfg i).2, (logicC (triView w.a w.b 1 adv (fun j => (cfg j).1) i)).1,
        .step (logicC (triView w.a w.b 1 adv (fun j => (cfg j).1) i)).2) := fun i => rfl
  have hstay : ∀ i : Fin 2, (Graphs.triSystem w.a w.b 1 Col 2).move adv (fun j => (cfg j).1) i
      (.step 0) = (cfg i).1.1 := by
    intro i
    have := move_zero (φ := 1) adv (fun j => (cfg j).1) i
    rwa [TriFrame.fwd_zero] at this
  rw [W_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [step_active_position (CSys w) (CAlg w) Set.univ adv cfg (Set.mem_univ (1 : Fin 2)), hc, hL1]
    exact (congrArg triAxial (hstay 1)).trans hp1
  · rw [step_active_position (CSys w) (CAlg w) Set.univ adv cfg (Set.mem_univ (0 : Fin 2)), hc, hL0]
    exact (congrArg triAxial (hstay 0)).trans (by rw [hp0]; rfl)
  · rw [step_active_light (CSys w) (CAlg w) Set.univ adv cfg (Set.mem_univ (0 : Fin 2)), hc, hL0]
  · rw [step_active_light (CSys w) (CAlg w) Set.univ adv cfg (Set.mem_univ (1 : Fin 2)), hc, hL1]
    exact hLF
  · rw [step_active_light (CSys w) (CAlg w) Set.univ adv cfg (Set.mem_univ (1 : Fin 2)), hc, hL1]
    simp [sideCol]

/-! ## D. The program explores every triangular grid perpetually -/

/-- **Two robots with three colours and no other memory explore every triangular grid
perpetually**, in the variant with no common chirality, consistent handedness and `φ = 1`: in
every run the environment allows (any rotation for every robot in every round, a mirror bit fixed
per robot, FSYNC, no fault), every node is visited in infinitely many rounds. -/
theorem cons_solves (w : TriRobotInstance) :
    Assumptions.Model.Topology.Triangular.task
      Models.parts_triangular_fsync_perpetual consAlg w := by
  intro e h0 henv hrun
  have hfs : ∀ t, e.sched t = Set.univ := hrun
  have hnf : NoFaults e := henv.2.2.1
  have hmir : ∀ t, (e.adv t (1 : Fin 2)).mirror = (e.adv 0 (1 : Fin 2)).mirror :=
    fun t => henv.2.2.2.2.2.2 trivial t (1 : Fin 2)
  set m := (e.adv 0 (1 : Fin 2)).mirror with hmdef
  have hstep : ∀ t, e.conf (t + 1) = step (CSys w) (CAlg w) Set.univ (e.adv t) (e.conf t) := by
    intro t; funext i
    have := hnf t i
    rw [RelaxedExecution.FollowsStep, hfs t] at this
    exact this
  have hrun' : ∀ n, Corr (e.conf (n + 1)) ((next w.a w.b)^[n] (W w.b 1 (!m))) m := by
    intro n
    induction n with
    | zero => rw [hstep 0, h0]; exact round0_corr w (e.adv 0)
    | succ n ih =>
      rw [hstep (n + 1), Function.iterate_succ_apply']
      exact step_corr w (e.adv (n + 1)) (e.conf (n + 1)) _ m (hmir _) (good_run w.ha w.hb _ n)
        (by have := good_run w.ha w.hb (!m) (n + 1); rwa [Function.iterate_succ_apply'] at this) ih
  intro d hd v t
  have hempty : d.crashed = ∅ := by
    obtain ⟨hfin, hcard⟩ := hd
    have hc0 : d.crashed.ncard ≤ 0 := hcard
    exact (Set.ncard_eq_zero hfin).1 (by omega)
  have hE : Ex w.a w.b (triAxial v).1 (triAxial v).2 := (exists_node_iff _ _ _ _).1 ⟨v, rfl⟩
  obtain ⟨n0, hocc⟩ := cover w.ha w.hb (!m) hE
  have hP := per_pos w.ha w.hb
  have hocc' : Occ ((next w.a w.b)^[n0 + t * per w.a w.b] (W w.b 1 (!m))) (triAxial v) := by
    rw [iterate_period w.ha w.hb]; simpa using hocc
  have htN : t ≤ n0 + t * per w.a w.b + 1 := by have := Nat.le_mul_of_pos_right t hP; omega
  obtain ⟨hc1, hc0, -⟩ := hrun' (n0 + t * per w.a w.b)
  rcases hocc' with h | h
  · refine ⟨n0 + t * per w.a w.b + 1, htN, (1 : Fin 2), Or.inl (by rw [hempty]; exact fun h => h), ?_⟩
    apply triAxial_injective
    exact hc1.trans h
  · refine ⟨n0 + t * per w.a w.b + 1, htN, (0 : Fin 2), Or.inl (by rw [hempty]; exact fun h => h), ?_⟩
    apply triAxial_injective
    exact hc0.trans h

/-! ## E. The rows -/

theorem consAlg_admissible :
    Models.parts_triangular_fsync_perpetual.memory.admissible consAlg.colours consAlg.states := by
  exact ⟨by decide, rfl⟩

open MobilityMatters.Formalization in
/-- **[Das2025Triangular], the result of the variant with no chirality and `φ = 1`, as
generated**: an algorithm of at most two robots and at most three colours explores every
triangular grid perpetually.  The witness is AV123RL as reconstructed (`consAlg`): two robots,
three colours, one state (the light is the only memory), for robots that keep their handedness. -/
theorem Das2025Triangular_triangular_fsync_perpetual_0 :
    Claims.exploration_luminous.obligation_Das2025Triangular_triangular_fsync_perpetual_0
      Models.model_triangular_fsync_perpetual
      Models.model_triangular_fsync_perpetual_assumptions :=
  ⟨⟨consAlg, consAlg_admissible⟩, fun _ => le_rfl, fun _ => le_rfl, trivial, trivial,
    ⟨grid11, trivial⟩, fun w _ => cons_solves w⟩

open MobilityMatters.Formalization in
/-- **[Das2025Triangular], the agent optimality of the variant with no chirality and `φ = 1`, as
generated**: two robots explore every triangular grid perpetually (`cons_solves`), and no
algorithm of one robot does (`TriangularOneRobot.not_task_one`). -/
theorem optimal_agents_triangular_fsync_perpetual :
    Claims.exploration_luminous.obligation_optimal_agents_triangular_fsync_perpetual
      Models.model_triangular_fsync_perpetual
      Models.model_triangular_fsync_perpetual_assumptions := by
  refine ⟨⟨⟨consAlg, consAlg_admissible⟩, le_rfl, ⟨grid11, trivial⟩, fun w _ => cons_solves w⟩, ?_⟩
  intro alg hall
  by_contra hlt
  have hk : alg.1.team ≤ 1 := by
    have : Models.model_triangular_fsync_perpetual.agents alg < 2 := by omega
    exact Nat.lt_succ_iff.mp this
  exact not_task_one Models.parts_triangular_fsync_perpetual rfl rfl rfl
    Assumptions.Engine.Exclusivity.Towers.admitsSolo rfl (by decide) (by decide) alg.1 hk
    (hall grid11 trivial)

end MobilityMatters.Survey.ExplorationLuminous.TriangularConsistent

#print axioms MobilityMatters.Survey.ExplorationLuminous.TriangularConsistent.Das2025Triangular_triangular_fsync_perpetual_0
#print axioms MobilityMatters.Survey.ExplorationLuminous.TriangularConsistent.optimal_agents_triangular_fsync_perpetual
