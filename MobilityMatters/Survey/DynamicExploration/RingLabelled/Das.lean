module

public import MobilityMatters.Survey.DynamicExploration.RingLabelled.Core
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# [Das2022Landmark], ring: three labelled agents without crossing detection (hub task #6077)

A protocol for three agents with `k`-bit labels (`k > 1`), no bound on the ring size `m`, no
detection of crossings and invisible terminated agents, which explores and terminates explicitly
within `k² · 2 ^ (k + ⌈log₂ m⌉ + 4) + 23 m` rounds.

| source | Lean name | status |
|---|---|---|
| [Das2022Landmark] §2 pp. 4-5, Thm 5 pp. 21-22 and the extensions after it | `das_row` | PROVED |

## The protocol

Phase `j` consists of `2 k²` blocks of `8 · 2 ^ j` rounds.  A block names a label bit `i`, a value
`v` and a second bit `i'`: the agents whose bit `i` equals `v` stay, the others walk in the
direction given by bit `i'`.  Two walking agents that are alone together split, one of them turning
for `2 ^ j` rounds.  A phase is certified when a walking agent returns to the same staying agent
after a short nonzero displacement, or when two partners meet again during or after a split in a way
that proves the ring explored.  Certified phases are exchanged at every meeting, and an agent stops
at the first round of phase `d + 2` when it knows that phase `d` is certified.

## Declared deviations

* The protocol is not the algorithm of the paper.  The row asserts that some protocol for three
  agents meets the bound; this one does, and the statement is the row, unchanged.
* States and messages are unbounded, as the model allows.
-/

namespace MobilityMatters.Survey.DynamicExploration.RingLabelled.Das

open MobilityMatters.Assemble.DynamicRing
open MobilityMatters.Assemble.DynamicRing.Labelled

/-! ## The clock -/

/-- The first round of phase `j`. -/
def beg (k j : ℕ) : ℕ := 16 * k ^ 2 * (2 ^ j - 1)
/-- The phase of round `t`. -/
def phase (k t : ℕ) : ℕ := Nat.log 2 (t / (16 * k ^ 2) + 1)
/-- The block of round `t` in its phase. -/
def blk (k t : ℕ) : ℕ := (t - beg k (phase k t)) / (8 * 2 ^ phase k t)
/-- The offset of round `t` in its block. -/
def loc (k t : ℕ) : ℕ := (t - beg k (phase k t)) % (8 * 2 ^ phase k t)

/-- The first round of phase `j + 1` is the first round of phase `j` plus the length `16 * k ^ 2 * 2 ^ j` of phase `j`. -/
theorem beg_succ (k j : ℕ) : beg k (j + 1) = beg k j + 16 * k ^ 2 * 2 ^ j := by
  unfold beg
  rw [← Nat.mul_add]
  congr 1
  have := Nat.one_le_two_pow (n := j)
  rw [pow_succ]; omega

/-- `beg k` is monotone: if `i ≤ j`, then the first round `beg k i` of phase `i` does not exceed the first round `beg k j` of phase `j`. -/
theorem beg_mono (k : ℕ) {i j : ℕ} (h : i ≤ j) : beg k i ≤ beg k j :=
  Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) h) 1)

/-- The first round of block `q` of phase `j`. -/
def bs (k j q : ℕ) : ℕ := beg k j + q * (8 * 2 ^ j)

/-- If `q < 2 * k ^ 2`, block `q` of phase `j` fits inside that phase: its first round `bs k j q` plus its length `8 * 2 ^ j` does not exceed `beg k (j + 1)`, the first round of the next phase. -/
theorem bs_end {k j q : ℕ} (hq : q < 2 * k ^ 2) : bs k j q + 8 * 2 ^ j ≤ beg k (j + 1) := by
  rw [beg_succ, bs, add_assoc]
  apply Nat.add_le_add_left
  calc q * (8 * 2 ^ j) + 8 * 2 ^ j = (q + 1) * (8 * 2 ^ j) := by ring
    _ ≤ (2 * k ^ 2) * (8 * 2 ^ j) := Nat.mul_le_mul_right _ hq
    _ = _ := by ring

/-- For `0 < k`, a round `t` lying in the interval `beg k j ≤ t < beg k (j + 1)` belongs to phase `j`: `phase k t = j`. -/
theorem phase_eq {k t j : ℕ} (hk : 0 < k) (h1 : beg k j ≤ t) (h2 : t < beg k (j + 1)) :
    phase k t = j := by
  have hQ : 0 < 16 * k ^ 2 := by positivity
  have hp := Nat.one_le_two_pow (n := j)
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · have : 2 ^ j - 1 ≤ t / (16 * k ^ 2) := (Nat.le_div_iff_mul_le hQ).2 (by unfold beg at h1; linarith)
    omega
  · have : t / (16 * k ^ 2) < 2 ^ (j + 1) - 1 := (Nat.div_lt_iff_lt_mul hQ).2 (by unfold beg at h2; linarith)
    omega

/-- For `0 < k`, a block index `q < 2 * k ^ 2` and an offset `l < 8 * 2 ^ j`, the round `bs k j q + l` has phase `j`, block `q` and offset `l`, i.e. `phase`, `blk` and `loc` read back the coordinates used to build it. -/
theorem clock {k j q l : ℕ} (hk : 0 < k) (hq : q < 2 * k ^ 2) (hl : l < 8 * 2 ^ j) :
    phase k (bs k j q + l) = j ∧ blk k (bs k j q + l) = q ∧ loc k (bs k j q + l) = l := by
  have he := bs_end (k := k) (j := j) hq
  have h1 : phase k (bs k j q + l) = j :=
    phase_eq hk (by unfold bs; omega) (by omega)
  have h2 : bs k j q + l - beg k j = l + (8 * 2 ^ j) * q := by unfold bs; rw [mul_comm q]; omega
  refine ⟨h1, ?_, ?_⟩
  · unfold blk; rw [h1, h2, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl, zero_add]
  · unfold loc; rw [h1, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]

/-- `phase k` is monotone: if `s ≤ t`, then the phase of `s` does not exceed the phase of `t`. -/
theorem phase_mono (k : ℕ) {s t : ℕ} (h : s ≤ t) : phase k s ≤ phase k t :=
  Nat.log_mono_right (Nat.add_le_add_right (Nat.div_le_div_right h) 1)

/-- For `0 < k`, every round `t` lies in the phase `phase k t`: `beg k (phase k t) ≤ t < beg k (phase k t + 1)`. -/
theorem beg_phase {k t : ℕ} (hk : 0 < k) : beg k (phase k t) ≤ t ∧ t < beg k (phase k t + 1) := by
  have hQ : 0 < 16 * k ^ 2 := by positivity
  have h1 : 2 ^ phase k t ≤ t / (16 * k ^ 2) + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
  have h2 : t / (16 * k ^ 2) + 1 < 2 ^ (phase k t + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h3 := Nat.div_mul_le_self t (16 * k ^ 2)
  constructor
  · unfold beg
    calc 16 * k ^ 2 * (2 ^ phase k t - 1) ≤ 16 * k ^ 2 * (t / (16 * k ^ 2)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ t := by rw [mul_comm]; exact h3
  · unfold beg
    have : t / (16 * k ^ 2) < 2 ^ (phase k t + 1) - 1 := by omega
    have := (Nat.div_lt_iff_lt_mul hQ).1 this
    rw [mul_comm]; exact this

/-! ## The protocol -/

/-- What a moving agent does in a block: walk (`pre`), walk away from a partner and come back
(`split partner start flipped displacement-at-start displacement-in-the-split`), or walk on. -/
inductive Mode where
  | pre
  | void
  | split (p s : ℕ) (f : Bool) (d0 e : ℤ)

/-- The state of an agent; it is also its message. -/
structure St where
  name : ℕ
  k : ℕ
  t : ℕ
  disp : ℤ
  last : ℤ
  mode : Mode
  seen : Option (ℕ × ℤ)
  done : Set ℕ

/-- Block `q` keeps the agent at its node. -/
def isStat (nm k q : ℕ) : Prop := (nm - 1).testBit (q % k) = decide (q / k % 2 = 1)
/-- The direction letter of the agent in block `q`. -/
def ltr (nm k q : ℕ) : Bool := (nm - 1).testBit (q / (2 * k))

/-- The displacement in the block, the last move included. -/
def newD (b : Bool) (s : St) : ℤ := s.disp + if b then 0 else s.last

/-- Certificate 1: the agent is back at an agent that stays in this block, from the other side. -/
def C1 (b : Bool) (P : Set St) (s : St) : Prop :=
  ∃ p ∈ P, isStat p.name s.k (blk s.k s.t) ∧ ∃ d, s.seen = some (p.name, d) ∧
    newD b s ≠ d ∧ |newD b s - d| ≤ 4 * 2 ^ phase s.k s.t

/-- Certificate 2: the agent is back at its partner, and either their displacements differ or a
round of the split blocked both. -/
def C2 (b : Bool) (P : Set St) (s : St) : Prop :=
  ∃ p ∈ P, ∃ s0 f d0 e, s.mode = .split p.name s0 f d0 e ∧ s0 + 2 ≤ s.t ∧
    (s.t ≤ s0 + 2 ^ phase s.k s.t ∨ ∃ s1 f1 d1 e1, p.mode = .split s.name s1 f1 d1 e1 ∧
      ((newD b s - d0 - (p.disp + (if b then 1 else 0) - d1) ≠ 0 ∧
        |newD b s - d0 - (p.disp + (if b then 1 else 0) - d1)| ≤ 4 * 2 ^ phase s.k s.t) ∨
       |e - e1| < 2 ^ phase s.k s.t))

/-- The agent certifies the current phase. -/
def cert (b : Bool) (P : Set St) (s : St) : Prop :=
  loc s.k s.t ≠ 0 ∧ ¬ isStat s.name s.k (blk s.k s.t) ∧ (C1 b P s ∨ C2 b P s)

/-- There is one other moving agent here, and it has not met a moving agent in this block. -/
def meets (P : Set St) (s : St) (p : St) : Prop :=
  p ∈ P ∧ ¬ isStat p.name s.k (blk s.k s.t) ∧ p.mode = .pre ∧
    ∀ p' ∈ P, ¬ isStat p'.name s.k (blk s.k s.t) → p'.name = p.name

open Classical in
/-- The next `Mode` from state `s`, the co-located states `P` and flag `b`. A `void` mode stays `void`; a `pre` mode splits with the unique moving partner supplied by `meets` (recording its name, start round `s.t`, direction flag `decide (s.name < h.choose.name)`, displacement `newD b s` and initial split displacement `0`) if such a partner exists, and stays `pre` otherwise; a `split` mode becomes `void` when its partner is present in `P`, and otherwise stays a `split` whose split displacement is updated to `newD b s - d0` while `s.t ≤ s0 + 2 ^ phase s.k s.t` and unchanged afterwards. -/
noncomputable def newM (b : Bool) (P : Set St) (s : St) : Mode :=
  match s.mode with
  | .void => .void
  | .pre => if h : ∃ p, meets P s p then
      .split h.choose.name s.t (decide (s.name < h.choose.name)) (newD b s) 0 else .pre
  | .split p s0 f d0 e => if ∃ x ∈ P, x.name = p then .void else
      .split p s0 f d0 (if s.t ≤ s0 + 2 ^ phase s.k s.t then newD b s - d0 else e)

open Classical in
/-- The next recorded staying agent from state `s` and co-located states `P`: an already recorded `seen` value is kept, and if none is recorded, a staying agent supplied from `P` is recorded as its name together with the current displacement `newD b s`; otherwise the value stays `none`. -/
noncomputable def newS (b : Bool) (P : Set St) (s : St) : Option (ℕ × ℤ) :=
  match s.seen with
  | some x => some x
  | none => if h : ∃ p ∈ P, isStat p.name s.k (blk s.k s.t) then some (h.choose.name, newD b s)
      else none

/-- The next step relative to the direction letter: `-1` for the flipped agent of a split. -/
def nextL (H t : ℕ) : Mode → ℤ
  | .split _ s0 f _ _ => if f = true ∧ t < s0 + H then -1 else 1
  | _ => 1

/-- The certified phases known after seeing `P` from state `s` with flag `b`: the phases in `s.done`, every phase in any `p.done` for `p ∈ P`, and the current phase `phase s.k s.t` when `cert b P s` holds. -/
def newDone (b : Bool) (P : Set St) (s : St) : Set ℕ :=
  {d | d ∈ s.done ∨ (∃ p ∈ P, d ∈ p.done) ∨ (cert b P s ∧ d = phase s.k s.t)}

open Classical in
/-- The successor state of `s` after one round, given co-located states `P` and flag `b`. A staying agent resets `disp` and `last` to `0`, returns to mode `pre`, clears `seen`, advances `t` by one and collects `newDone b P s`. At the first round of a block (`loc s.k s.t = 0`) a moving agent likewise resets `disp` and `seen` and returns to `pre`, but sets `last` to `1`. In any other round it advances `disp` by `newD b s`, sets `last` to `0` when `s.done = ∅` and `cert b P s` and to `nextL (2 ^ phase s.k s.t) s.t (newM b P s)` otherwise, and updates `mode`, `seen` and `done` by `newM`, `newS` and `newDone`. -/
noncomputable def upd (b : Bool) (P : Set St) (s : St) : St :=
  if isStat s.name s.k (blk s.k s.t) then ⟨s.name, s.k, s.t + 1, 0, 0, .pre, none, newDone b P s⟩
  else if loc s.k s.t = 0 then ⟨s.name, s.k, s.t + 1, 0, 1, .pre, none, newDone b P s⟩
  else ⟨s.name, s.k, s.t + 1, newD b s,
    if s.done = ∅ ∧ cert b P s then 0 else nextL (2 ^ phase s.k s.t) s.t (newM b P s),
    newM b P s, newS b P s, newDone b P s⟩

/-- The port for a step `x` relative to letter `c`. -/
noncomputable def port (c : Bool) (x : ℤ) : Action :=
  if x = 0 then .stay else if x = (if c then 1 else -1) then .port0 else .port1

open Classical in
/-- The action from state `s` given co-located states `P` and flag `b`: terminate when some phase `d` in `newDone b P s` satisfies `beg s.k (d + 2) ≤ s.t`, and otherwise take the port for the successor state's `last` step relative to the direction letter `ltr s.name s.k (blk s.k s.t)`. -/
noncomputable def out (b : Bool) (P : Set St) (s : St) : Action :=
  if ∃ d ∈ newDone b P s, beg s.k (d + 2) ≤ s.t then .terminate
  else port (ltr s.name s.k (blk s.k s.t)) (upd b P s).last

/-- The protocol step: from the view `v` and state `s`, return the successor state `upd v.lastBlocked (here v) s` together with the action `out v.lastBlocked (here v) s`, both computed from the flag `v.lastBlocked` and the co-located states `here v`. -/
noncomputable def prog (v : LView St) (s : St) : St × Action :=
  (upd v.lastBlocked (here v) s, out v.lastBlocked (here v) s)

/-- The initial state: from `some (nm, k)` the agent takes name `nm` and parameter `k`, with time, displacement and last step `0`, mode `.pre`, no recorded staying agent and no certified phases; from `none` it takes the all-zero default. -/
def init : InitialLabel → St
  | some (nm, k) => ⟨nm, k, 0, 0, 0, .pre, none, ∅⟩
  | none => ⟨0, 0, 0, 0, 0, .pre, none, ∅⟩

/-- The successor state `upd b P s` keeps the name and `k` of `s`, advances `t` by one, and sets `done` to `newDone b P s`. -/
theorem upd_name (b P s) : (upd b P s).name = s.name ∧ (upd b P s).k = s.k ∧
    (upd b P s).t = s.t + 1 ∧ (upd b P s).done = newDone b P s := by
  unfold upd; split <;> [skip; split] <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- For every `H`, `t` and mode `M`, the next relative step `nextL H t M` is `1` or `-1`. -/
theorem nextL_cases (H t : ℕ) (M : Mode) : nextL H t M = 1 ∨ nextL H t M = -1 := by
  cases M <;> simp only [nextL] <;> [simp; simp; (split <;> simp)]

/-- The `last` field of the successor state `upd b P s` is `0`, `1` or `-1`. -/
theorem upd_last (b P s) : (upd b P s).last = 0 ∨ (upd b P s).last = 1 ∨ (upd b P s).last = -1 := by
  unfold upd
  split
  · exact .inl rfl
  · split
    · exact .inr (.inl rfl)
    · dsimp only
      split
      · exact .inl rfl
      · exact .inr (nextL_cases _ _ _)

/-- The port action `port c x` is never `.terminate`: it is `.stay` or one of the two ports. -/
theorem port_ne (c : Bool) (x : ℤ) : port c x ≠ .terminate := by
  unfold port; split
  · simp
  · generalize (if c = true then (1 : ℤ) else -1) = y
    split <;> simp

/-- If `x` is `0`, `1` or `-1`, the signed value `aval (port c x)` is `(if c then 1 else -1) * x`: the direction sign selected by `c` times `x`. -/
theorem port_val (c : Bool) (x : ℤ) (hx : x = 0 ∨ x = 1 ∨ x = -1) :
    aval (port c x) = (if c then 1 else -1) * x := by
  rcases hx with rfl | rfl | rfl <;> cases c <;> simp [port, aval]

/-! ## A pair that splits and re-converges -/

section Pair
variable {m : ℕ} (W : Walk (Fin 3) m)

/-- `U` keeps the direction `w`; `V` walks against it for `H` rounds from round `s` and then along
it; they start together and do not meet strictly between `s` and `τ`. -/
structure PD (U V : Fin 3) (s H : ℕ) (w : ℤ) (τ : ℕ) : Prop where
  hw : w = 1 ∨ w = -1
  hs : s < τ
  start : W.co U V s
  gU : ∀ u, s ≤ u → u < τ → W.g U u = w
  gV : ∀ u, s ≤ u → u < τ → W.g V u = if u < s + H then -w else w
  apart : ∀ u, s < u → u < τ → ¬ W.co U V u

/-- The relative displacement since the split. -/
def dl (U V : Fin 3) (s : ℕ) (w : ℤ) (u : ℕ) : ℤ :=
  w * (W.X U u - W.X V u) - w * (W.X U s - W.X V s)

variable {W} {U V : Fin 3} {s H τ : ℕ} {w : ℤ}

/-- For `w = 1` or `w = -1`, if `U` and `V` are co-located at `s` (`W.co U V s`), then `m` divides the relative displacement `dl W U V s w u` exactly when `U` and `V` are co-located at `u` (`W.co U V u`). -/
theorem dl_dvd (hw : w = 1 ∨ w = -1) (hc : W.co U V s) (u : ℕ) :
    (m : ℤ) ∣ dl W U V s w u ↔ W.co U V u := by
  have h1 : (m : ℤ) ∣ w * (W.X U s - W.X V s) := hc.mul_left w
  unfold dl
  rw [dvd_sub_left h1]
  unfold Walk.co
  rcases hw with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, dvd_neg]

/-- For `w = 1` or `w = -1`, the absolute difference between the increments of `U` and `V` from `s` to `u` equals the absolute value of the relative displacement `dl W U V s w u`. -/
theorem dl_abs (hw : w = 1 ∨ w = -1) (u : ℕ) :
    |(W.X U u - W.X U s) - (W.X V u - W.X V s)| = |dl W U V s w u| := by
  unfold dl
  rcases hw with rfl | rfl
  · congr 1; ring
  · rw [← abs_neg]; congr 1; ring

/-- During the split, for `3 ≤ m`, a pair `h : PD W U V s H w τ` and `s ≤ u ≤ τ` with `u ≤ s + H`: the relative displacement `dl W U V s w u` is nonnegative and at most `2 * ((u : ℤ) - s)`, it is at least `1` when `s < u`, and either `(u : ℤ) - s ≤ dl W U V s w u` or some earlier `v` with `s ≤ v < u` satisfies `(m : ℤ) ∣ dl W U V s w v + 1`, `0 ≤ dl W U V s w v` and `dl W U V s w v ≤ dl W U V s w u`. -/
theorem PD.split (hm : 3 ≤ m) (h : PD W U V s H w τ) : ∀ u, s ≤ u → u ≤ τ → u ≤ s + H →
    0 ≤ dl W U V s w u ∧ dl W U V s w u ≤ 2 * ((u : ℤ) - s) ∧ (s < u → 1 ≤ dl W U V s w u) ∧
    ((u : ℤ) - s ≤ dl W U V s w u ∨
      ∃ v, s ≤ v ∧ v < u ∧ (m : ℤ) ∣ dl W U V s w v + 1 ∧ 0 ≤ dl W U V s w v ∧
        dl W U V s w v ≤ dl W U V s w u) := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => intro _ _; simp [dl]
  | succ u hu ih =>
    intro h1 h2
    obtain ⟨a, b, c, d⟩ := ih (by omega) (by omega)
    have gv := h.gV u hu (by omega)
    rw [ite_eq_left (by omega : u < s + H)] at gv
    have e : dl W U V s w (u + 1) - dl W U V s w u =
        w * (W.X U (u + 1) - W.X V (u + 1)) - w * (W.X U u - W.X V u) := by unfold dl; ring
    push_cast
    rcases W.opp_step h.hw (h.gU u hu (by omega)) gv with ⟨x, y⟩ | ⟨_, _, x, y, z⟩
    · rw [← e] at x y
      refine ⟨by omega, by omega, fun _ => by omega, ?_⟩
      rcases d with d | ⟨v, d1, d2, d3, d4, d5⟩
      · left; omega
      · right; exact ⟨v, d1, by omega, d3, d4, by omega⟩
    · have e' : dl W U V s w (u + 1) = dl W U V s w u := by unfold dl; rw [x, y]
      have hz : (m : ℤ) ∣ dl W U V s w u + 1 := by
        have := dvd_sub z (h.start.mul_left w)
        unfold dl; convert this using 1; ring
      have hsu : s < u := by
        rcases Nat.lt_or_eq_of_le hu with h' | h'
        · exact h'
        · exfalso; subst h'
          have h0 : dl W U V s w s = 0 := by simp [dl]
          rw [h0, zero_add] at hz
          have := Int.le_of_dvd (by norm_num) hz
          omega
      rw [e']
      exact ⟨a, by omega, fun _ => c hsu, .inr ⟨u, hu, by omega, hz, a, le_rfl⟩⟩

/-- After the split, for a pair `h : PD W U V s H w τ` with `0 < H` and `s + H ≤ u < τ`, the relative displacement `dl W U V s w` changes by at most `1` from `u` to `u + 1`. -/
theorem PD.post_step (h : PD W U V s H w τ) (hH : 0 < H) {u : ℕ} (h1 : s + H ≤ u) (h2 : u < τ) :
    |dl W U V s w (u + 1) - dl W U V s w u| ≤ 1 := by
  have g1 := h.gU u (by omega) h2
  have g2 := h.gV u (by omega) h2
  rw [ite_eq_right (by omega : ¬ u < s + H)] at g2
  have hn := W.same_step g1 g2 (h.apart u (by omega) h2)
  unfold dl
  rw [abs_le]
  rcases W.step_cases U u with ⟨a, x⟩ | ⟨a, x⟩ <;> rcases W.step_cases V u with ⟨b, y⟩ | ⟨b, y⟩ <;>
    rw [x, y] <;> rcases h.hw with rfl | rfl <;> constructor <;> omega

/-- What the pair checks at its meeting at time `τ`. -/
def Sem (W : Walk (Fin 3) m) (U V : Fin 3) (s H : ℕ) (w : ℤ) (τ : ℕ) : Prop :=
  τ ≤ s + H ∨ (dl W U V s w τ ≠ 0 ∧ |dl W U V s w τ| ≤ 4 * (H : ℤ)) ∨ |dl W U V s w (s + H)| < H

/-- **Soundness of certificate 2.** -/
theorem PD.sound (hm : 3 ≤ m) (h : PD W U V s H w τ) (hc : W.co U V τ) (hS : Sem W U V s H w τ) :
    W.Cov s τ ∧ (m : ℤ) ≤ 4 * H := by
  have hd := (dl_dvd h.hw h.start τ).2 hc
  have big : dl W U V s w τ ≠ 0 → |dl W U V s w τ| ≤ 4 * (H : ℤ) → W.Cov s τ ∧ (m : ℤ) ≤ 4 * H := by
    intro h0 h1
    have : (m : ℤ) ≤ |dl W U V s w τ| := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 hd)
    exact ⟨W.cover (by omega) h.hs.le h.start (by rw [dl_abs h.hw]; omega), by omega⟩
  by_cases h1 : τ ≤ s + H
  · obtain ⟨a, b, c, _⟩ := h.split hm τ h.hs.le le_rfl h1
    have := c h.hs
    exact big (by omega) (by rw [abs_of_nonneg a]; omega)
  · rcases hS with h' | ⟨h2, h3⟩ | h2
    · exact absurd h' h1
    · exact big h2 h3
    · obtain ⟨a, b, c, d⟩ := h.split hm (s + H) (by omega) (by omega) le_rfl
      rw [abs_of_nonneg a] at h2
      rcases d with d | ⟨v, d1, d2, d3, d4, d5⟩
      · push_cast at d; omega
      · have : (m : ℤ) ≤ dl W U V s w v + 1 := Int.le_of_dvd (by omega) d3
        exact ⟨(W.cover (by omega) d1 h.start (by
          rw [dl_abs h.hw, abs_of_nonneg d4]; omega)).mono W le_rfl (by omega), by omega⟩

/-- **Completeness of certificate 2** when the split is at least as long as the ring. -/
theorem PD.complete (hm : 3 ≤ m) (h : PD W U V s H w τ) (hH : m ≤ H) (_hc : W.co U V τ) :
    Sem W U V s H w τ := by
  by_cases h1 : τ ≤ s + H
  · exact .inl h1
  obtain ⟨a, b, c, _⟩ := h.split hm (s + H) (by omega) (by omega) le_rfl
  push_cast at b
  by_cases h2 : dl W U V s w (s + H) < H
  · right; right; rwa [abs_of_nonneg a]
  right; left
  have hnd : ∀ u, s + H ≤ u → u < τ → ¬ (m : ℤ) ∣ dl W U V s w u := fun u h3 h4 => by
    rw [dl_dvd h.hw h.start]; exact h.apart u (by omega) h4
  have hst : ∀ u, s + H ≤ u → u < τ → |dl W U V s w (u + 1) - dl W U V s w u| ≤ 1 :=
    fun u h3 h4 => h.post_step (by omega) h3 h4
  have g1 := gap_lb m (dl W U V s w) 1 (s + H) τ (by omega) hst hnd (by omega)
  have g2 := abs_le.1 (gap_abs m (by omega) (dl W U V s w) (s + H) τ (by omega) hst hnd)
  refine ⟨by omega, ?_⟩
  rw [abs_of_nonneg (by omega)]; omega

end Pair

/-! ## Basic facts of a run -/

section Runs
variable {m k : ℕ} (R : Run Reading.das init prog m k)

/-- The global direction of agent `i` in block `q`. -/
def sg (i : Fin 3) (q : ℕ) : ℤ := R.o i * (if ltr (R.nm i) k q then 1 else -1)

/-- The global direction `sg R i q` of agent `i` in block `q` is `1` or `-1`. -/
theorem sg_cases (i : Fin 3) (q : ℕ) : sg R i q = 1 ∨ sg R i q = -1 := by
  unfold sg; rcases R.o_cases i with h | h <;> rw [h] <;> split <;> simp

/-- The square of the global direction `sg R i q` is `1`, since `sg_cases` says it is `1` or `-1`. -/
theorem sg_sq (i : Fin 3) (q : ℕ) : sg R i q * sg R i q = 1 := by
  rcases sg_cases R i q with h | h <;> rw [h] <;> norm_num

/-- The last-block flag at time `t`. -/
def bf (i : Fin 3) (t : ℕ) : Bool := (R.v i t).lastBlocked
/-- The states seen at time `t`. -/
def pr (i : Fin 3) (t : ℕ) : Set St := here (R.v i t)

/-- Stopping is monotone: if agent `i` is not stopped at the later round `t`, with `s ≤ t`, then it is not stopped at the earlier round `s` either. -/
theorem stop_down {i : Fin 3} {s t : ℕ} (h : s ≤ t) (ht : R.stop i t = false) :
    R.stop i s = false := by
  induction t, h using Nat.le_induction with
  | base => exact ht
  | succ t _ ih =>
    apply ih
    by_contra hc
    have := (R.stop_succ i t).2 (.inl (by simpa using hc))
    rw [ht] at this; cases this

/-- While agent `i` is not stopped at `t`, its state still carries its label: `(R.st i t).name = R.nm i` and `(R.st i t).k = k`, and its clock reads `(R.st i t).t = t`. -/
theorem flds {i : Fin 3} : ∀ {t : ℕ}, R.stop i t = false →
    (R.st i t).name = R.nm i ∧ (R.st i t).k = k ∧ (R.st i t).t = t := by
  intro t
  induction t with
  | zero => intro _; rw [R.st0]; exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    intro h
    have h0 := stop_down R (Nat.le_succ t) h
    obtain ⟨a, b, c⟩ := ih h0
    rw [(R.step i t h0).1]
    obtain ⟨a', b', c', _⟩ := upd_name (R.v i t).lastBlocked (here (R.v i t)) (R.st i t)
    exact ⟨a'.trans a, b'.trans b, c'.trans (by rw [c])⟩

/-- One step of an unstopped agent `i` at `t`: the next state is `upd (bf R i t) (pr R i t) (R.st i t)`, i.e. `upd` applied to the view flag `bf R i t` and the co-located states `pr R i t`. -/
theorem st_succ {i : Fin 3} {t : ℕ} (h : R.stop i t = false) :
    R.st i (t + 1) = upd (bf R i t) (pr R i t) (R.st i t) := (R.step i t h).1

/-- The action of an unstopped agent `i` at `t` is `out (bf R i t) (pr R i t) (R.st i t)`, computed from the view flag `bf R i t` and the co-located states `pr R i t`. -/
theorem ac_eq {i : Fin 3} {t : ℕ} (h : R.stop i t = false) :
    R.ac i t = out (bf R i t) (pr R i t) (R.st i t) := (R.step i t h).2

/-- The certified phases of an unstopped agent `i` at `t + 1` are exactly `newDone (bf R i t) (pr R i t) (R.st i t)`: its previous `done`, the `done` sets of the co-located states in `pr R i t`, and the current phase when it certifies. -/
theorem done_succ {i : Fin 3} {t : ℕ} (h : R.stop i t = false) :
    (R.st i (t + 1)).done = newDone (bf R i t) (pr R i t) (R.st i t) := by
  rw [st_succ R h]; exact (upd_name _ _ _).2.2.2

/-- Certified phases are retained: a phase `d` in `(R.st i s).done` stays in `(R.st i t).done` for every later `t ≥ s`, whether or not agent `i` has stopped in between. -/
theorem done_mono {i : Fin 3} {s t d : ℕ} (h : s ≤ t) (hd : d ∈ (R.st i s).done) :
    d ∈ (R.st i t).done := by
  induction t, h using Nat.le_induction with
  | base => exact hd
  | succ t _ ih =>
    by_cases hs : R.stop i t = false
    · rw [done_succ R hs]; exact .inl ih
    · rw [(R.stopped i t (by simpa using hs)).1]; exact ih

/-- An unstopped agent `i` terminates at `t` exactly when some phase `d` already in `(R.st i (t + 1)).done` satisfies `beg k (d + 2) ≤ t`: the first round of phase `d + 2` has been reached. -/
theorem ac_term {i : Fin 3} {t : ℕ} (h : R.stop i t = false) : R.ac i t = .terminate ↔
    ∃ d ∈ (R.st i (t + 1)).done, beg k (d + 2) ≤ t := by
  have hf := flds R h
  rw [ac_eq R h, done_succ R h]
  unfold out
  rw [hf.2.1, hf.2.2]
  constructor
  · intro h1
    by_contra h2
    rw [ite_eq_right h2] at h1
    exact port_ne _ _ h1
  · intro h1; rw [ite_eq_left h1]

/-- The walk step `R.W.g i t` of an unstopped agent `i` whose action at `t` is not `.terminate` is the global direction `sg R i (blk k t)` of the current block times `(R.st i (t + 1)).last`, the step relative to that direction letter. -/
theorem g_next {i : Fin 3} {t : ℕ} (h : R.stop i t = false) (ha : R.ac i t ≠ .terminate) :
    R.W.g i t = sg R i (blk k t) * (R.st i (t + 1)).last := by
  have hf := flds R h
  rw [R.g_eq, ac_eq R h, st_succ R h]
  rw [ac_eq R h] at ha
  unfold out at ha ⊢
  split at ha
  · exact absurd rfl ha
  · next h1 =>
    rw [ite_eq_right h1, port_val _ _ (upd_last _ _ _), hf.1, hf.2.1, hf.2.2, sg]; ring

/-- When no agent is stopped at `t`, the co-located states `pr R i t` seen by agent `i` are exactly the states of the other agents co-located with `i` at `t`: `p ∈ pr R i t` iff some `j ≠ i` has `R.W.co j i t` and `p = R.st j t`. -/
theorem mem_pr {i : Fin 3} {t : ℕ} (h : ∀ j, R.stop j t = false) (p : St) :
    p ∈ pr R i t ↔ ∃ j, j ≠ i ∧ R.W.co j i t ∧ p = R.st j t := by
  unfold pr
  rw [R.mem_here]
  exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun x => x.2, fun x => ⟨.inr (h j), x⟩⟩

/-- Distinct agents have distinct names: `R.nm i ≠ R.nm j` whenever `i ≠ j`, from the injectivity `R.nm_inj`. -/
theorem nm_ne {i j : Fin 3} (h : i ≠ j) : R.nm i ≠ R.nm j := fun h' => h (R.nm_inj i j h')

/-- Nobody has certified anything by time `t`. -/
def Quiet (t : ℕ) : Prop := ∀ i, (R.st i t).done = ∅

/-- Quietness goes backwards: if no agent has certified a phase by time `t` (`Quiet R t`, i.e. every `(R.st i t).done = ∅`), then no agent has certified one by any earlier `s ≤ t` either, by `done_mono`. -/
theorem Quiet.down {s t : ℕ} (hq : Quiet R t) (h : s ≤ t) : Quiet R s := fun i =>
  Set.eq_empty_iff_forall_notMem.2 fun d hd => by
    have := done_mono R h hd; rw [hq i] at this; exact this

/-- If agent `i` is stopped at round `t` (`R.stop i t = true`), then its state `(R.st i t)` records some certified phase `d` in `done` whose two-phase delay has elapsed: `beg k (d + 2) ≤ t`. -/
theorem stop_done {i : Fin 3} : ∀ {t : ℕ}, R.stop i t = true → ∃ d ∈ (R.st i t).done, beg k (d + 2) ≤ t := by
  intro t
  induction t with
  | zero => intro h; rw [R.stop0] at h; cases h
  | succ t ih =>
    intro h
    by_cases hs : R.stop i t = false
    · rcases (R.stop_succ i t).1 h with h' | h'
      · rw [hs] at h'; cases h'
      · obtain ⟨d, a, b⟩ := (ac_term R hs).1 h'; exact ⟨d, a, by omega⟩
    · obtain ⟨d, a, b⟩ := ih (by simpa using hs)
      exact ⟨d, done_mono R (Nat.le_succ t) a, by omega⟩

/-- Under `hq : Quiet R t`, i.e. every agent's state at `t` has `(R.st i' t).done = ∅`, no agent is stopped at `t`: `R.stop i t = false` for the given `i`. -/
theorem Quiet.run {t : ℕ} (hq : Quiet R t) (i : Fin 3) : R.stop i t = false := by
  by_contra h
  obtain ⟨d, a, _⟩ := stop_done R (by simpa using h)
  rw [hq i] at a; exact a

/-- If no agent has certified a phase by round `t + 1` (`hq : Quiet R (t + 1)`), then agent `i`'s action at round `t` is not `.terminate`. -/
theorem Quiet.act {t : ℕ} (hq : Quiet R (t + 1)) (i : Fin 3) : R.ac i t ≠ .terminate := by
  rw [Ne, ac_term R ((hq.down R (Nat.le_succ t)).run R i), hq i]
  rintro ⟨d, a, _⟩; exact a

/-- If no agent has certified a phase by round `t + 1` (`hq : Quiet R (t + 1)`), then agent `i` does not certify the current phase at round `t`: `¬ cert (bf R i t) (pr R i t) (R.st i t)`, where `bf R i t` is the view flag and `pr R i t` the co-located states seen by `i` at `t`. -/
theorem Quiet.nocert {t : ℕ} (hq : Quiet R (t + 1)) (i : Fin 3) :
    ¬ cert (bf R i t) (pr R i t) (R.st i t) := by
  intro h
  have h1 := done_succ R ((hq.down R (Nat.le_succ t)).run R i)
  have : phase (R.st i t).k (R.st i t).t ∈ (R.st i (t + 1)).done := by
    rw [h1]; exact .inr (.inr ⟨h, rfl⟩)
  rw [hq i] at this; exact this

/-- An agent that stays in the block does not move. -/
theorem static_g {i : Fin 3} {t : ℕ} (hb : isStat (R.nm i) k (blk k t)) : R.W.g i t = 0 := by
  by_cases hs : R.stop i t = false
  · by_cases ha : R.ac i t = .terminate
    · rw [R.g_eq, ha]; simp [aval]
    · have hf := flds R hs
      rw [g_next R hs ha, st_succ R hs]
      unfold upd
      rw [ite_eq_left (by rw [hf.1, hf.2.1, hf.2.2]; exact hb), mul_zero]
  · rw [R.g_eq, (R.stopped i t (by simpa using hs)).2]; simp [aval]

end Runs
end MobilityMatters.Survey.DynamicExploration.RingLabelled.Das

namespace MobilityMatters.Survey.DynamicExploration.RingLabelled.Das

open MobilityMatters.Assemble.DynamicRing
open MobilityMatters.Assemble.DynamicRing.Labelled

/-! ## The block invariant -/

/-- For a state `s` in mode `.pre` and a partner `p` with `h : meets P s p` (the unique moving, non-staying co-located agent in `P` with `p.mode = .pre`), the next mode `newM b P s` is `.split p.name s.t (decide (s.name < p.name)) (newD b s) 0`: it records the partner's name, the start round `s.t`, the direction flag, the current displacement `newD b s`, and initial split displacement `0`. -/
theorem newM_some {b : Bool} {P : Set St} {s p : St} (hs : s.mode = .pre) (h : meets P s p) :
    newM b P s = .split p.name s.t (decide (s.name < p.name)) (newD b s) 0 := by
  have hex : ∃ p, meets P s p := ⟨p, h⟩
  have hn : hex.choose.name = p.name := h.2.2.2 _ hex.choose_spec.1 hex.choose_spec.2.1
  unfold newM; rw [hs]; simp only [dite_eq_left hex, hn]

/-- For a state `s` in mode `.pre` with no moving partner (`h : ¬ ∃ p, meets P s p`), the next mode stays `newM b P s = .pre`. -/
theorem newM_none {b : Bool} {P : Set St} {s : St} (hs : s.mode = .pre) (h : ¬ ∃ p, meets P s p) :
    newM b P s = .pre := by
  unfold newM; rw [hs]; simp only [dite_eq_right h]

/-- For a state `s` in mode `.split p s0 f d0 e`, `newM b P s` is `.void` whenever some state in `P` has name `p`, and otherwise it remains `.split p s0 f d0` with the split displacement updated to `newD b s - d0` while `s.t ≤ s0 + 2 ^ phase s.k s.t`, and unchanged (`e`) afterwards. -/
theorem newM_split {b : Bool} {P : Set St} {s : St} {p s0 f d0 e} (hs : s.mode = .split p s0 f d0 e) :
    ((∃ x ∈ P, x.name = p) → newM b P s = .void) ∧
    ((¬ ∃ x ∈ P, x.name = p) → newM b P s =
      .split p s0 f d0 (if s.t ≤ s0 + 2 ^ phase s.k s.t then newD b s - d0 else e)) := by
  unfold newM; rw [hs]
  exact ⟨fun h => by simp only [ite_eq_left h], fun h => by simp only [ite_eq_right h]⟩

/-- A recorded staying agent is retained: if `s.seen = some x`, then `newS b P s = some x`. -/
theorem newS_some {b : Bool} {P : Set St} {s : St} {x} (hs : s.seen = some x) :
    newS b P s = some x := by unfold newS; rw [hs]

/-- If `s.seen = none` and some state `p ∈ P` is staying in the current block (`isStat p.name s.k (blk s.k s.t)`), then `newS b P s` records such a `p` as `some (p.name, newD b s)`, with the current displacement `newD b s`. -/
theorem newS_new {b : Bool} {P : Set St} {s : St} (hs : s.seen = none)
    (h : ∃ p ∈ P, isStat p.name s.k (blk s.k s.t)) :
    ∃ p ∈ P, isStat p.name s.k (blk s.k s.t) ∧ newS b P s = some (p.name, newD b s) := by
  refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩
  unfold newS; rw [hs]; simp only [dite_eq_left h]

/-- If `s.seen = none` and no state in `P` is staying in the current block (`¬ ∃ p ∈ P, isStat p.name s.k (blk s.k s.t)`), then `newS b P s = none`. -/
theorem newS_none {b : Bool} {P : Set St} {s : St} (hs : s.seen = none)
    (h : ¬ ∃ p ∈ P, isStat p.name s.k (blk s.k s.t)) : newS b P s = none := by
  unfold newS; rw [hs]; simp only [dite_eq_right h]

section Inv
variable {m k : ℕ} (R : Run Reading.das init prog m k) (j q : ℕ)

/-- The displacement of agent `i` in the block along its direction. -/
def D (i : Fin 3) (u : ℕ) : ℤ := sg R i q * (R.W.X i u - R.W.X i (bs k j q))

/-- What `split p s f d0 e` records, in the state computed at time `t`. -/
def SpOK (i : Fin 3) (t p s : ℕ) (f : Bool) (d0 e : ℤ) (i' : Fin 3) : Prop :=
  i' ≠ i ∧ ¬ isStat (R.nm i') k q ∧ R.nm i' = p ∧ bs k j q + 1 ≤ s ∧ s ≤ t ∧ R.W.co i i' s ∧
  (∀ u, s < u → u ≤ t → ¬ R.W.co i i' u) ∧ d0 = D R j q i s ∧
  e = D R j q i (min t (s + 2 ^ j)) - D R j q i s ∧
  (∀ u, bs k j q ≤ u → u ≤ t →
    R.W.g i u = sg R i q * (if f = true ∧ s ≤ u ∧ u < s + 2 ^ j then -1 else 1)) ∧
  ∃ d1 e1, (R.st i' (t + 1)).mode = .split (R.nm i) s (!f) d1 e1

/-- The mode invariant for agent `i` at round `t` of block `q` in phase `j`: a `.pre` mode means `i` has walked in its global direction `sg R i q` throughout the block up to `t`; a `.void` mode means `i` met a distinct moving agent at some round in the block; and a `.split p s f d0 e` mode satisfies `SpOK R j q i t p s f d0 e i'` for some partner `i'`, recording the split's start, direction flag, displacement at start and split displacement. -/
def ModeOK (i : Fin 3) (t : ℕ) : Mode → Prop
  | .pre => ∀ u, bs k j q ≤ u → u ≤ t → R.W.g i u = sg R i q
  | .void => ∃ i', i' ≠ i ∧ ¬ isStat (R.nm i') k q ∧ ∃ u, bs k j q + 1 ≤ u ∧ u ≤ t ∧ R.W.co i i' u
  | .split p s f d0 e => ∃ i', SpOK R j q i t p s f d0 e i'

/-- The `seen` invariant for agent `i` at round `t` of block `q` in phase `j`: `none` means `i` has met no staying agent since the first round of the block; `some (α, d)` means `i` met a staying agent `a` with `R.nm a = α` at some round `u` in the block, with `d = D R j q i u` the displacement at that meeting, and no staying agent was met earlier in the block. -/
def SeenOK (i : Fin 3) (t : ℕ) : Option (ℕ × ℤ) → Prop
  | none => ∀ u, bs k j q + 1 ≤ u → u ≤ t → ∀ a, isStat (R.nm a) k q → ¬ R.W.co i a u
  | some (α, d) => ∃ a, isStat (R.nm a) k q ∧ R.nm a = α ∧ ∃ u, bs k j q + 1 ≤ u ∧ u ≤ t ∧
      R.W.co i a u ∧ d = D R j q i u ∧
      ∀ u', bs k j q + 1 ≤ u' → u' < u → ∀ a', isStat (R.nm a') k q → ¬ R.W.co i a' u'

/-- The state of a moving agent computed at time `t` of the block. -/
structure Inv (i : Fin 3) (t : ℕ) : Prop where
  disp : (R.st i (t + 1)).disp = D R j q i t
  last : R.W.g i t = sg R i q * (R.st i (t + 1)).last
  mode : ModeOK R j q i t (R.st i (t + 1)).mode
  seen : SeenOK R j q i t (R.st i (t + 1)).seen

variable {R j q}

theorem newD_eq {i : Fin 3} {t : ℕ} (h : Inv R j q i t) :
    newD (bf R i (t + 1)) (R.st i (t + 1)) = D R j q i (t + 1) := by
  unfold newD
  rw [h.disp]
  have hs := sg_sq R i q
  have hb := R.bl i t
  have hl := h.last
  unfold D
  rcases R.W.step_cases i t with ⟨b, x⟩ | ⟨b, x⟩
  · rw [x, show bf R i (t + 1) = true from hb.2 b]; simp
  · rw [x, show bf R i (t + 1) = false by simpa [bf] using fun h' => b (hb.1 h'), hl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    linear_combination (-(R.st i (t + 1)).last) * hs

/-- The clock at a time of the block. -/
structure InBlk (k j q t : ℕ) : Prop where
  hk : 0 < k
  hq : q < 2 * k ^ 2
  lo : bs k j q ≤ t
  hi : t < bs k j q + 8 * 2 ^ j

theorem InBlk.clk {t : ℕ} (h : InBlk k j q t) :
    phase k t = j ∧ blk k t = q ∧ loc k t = t - bs k j q := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h.lo
  have := clock (j := j) h.hk h.hq (l := l) (by have := h.hi; omega)
  rwa [Nat.add_sub_cancel_left]

/-- The state after a look inside the block that certifies nothing. -/
theorem look {i : Fin 3} {t : ℕ} (hB : InBlk k j q t) (h0 : bs k j q < t) (hs : R.stop i t = false)
    (hi : ¬ isStat (R.nm i) k q) (hc : ¬ ((R.st i t).done = ∅ ∧ cert (bf R i t) (pr R i t) (R.st i t))) :
    (R.st i (t + 1)).disp = newD (bf R i t) (R.st i t) ∧
    (R.st i (t + 1)).last = nextL (2 ^ j) t (newM (bf R i t) (pr R i t) (R.st i t)) ∧
    (R.st i (t + 1)).mode = newM (bf R i t) (pr R i t) (R.st i t) ∧
    (R.st i (t + 1)).seen = newS (bf R i t) (pr R i t) (R.st i t) := by
  obtain ⟨c1, c2, c3⟩ := hB.clk
  obtain ⟨f1, f2, f3⟩ := flds R hs
  rw [st_succ R hs]
  unfold upd
  rw [ite_eq_right (by rw [f1, f2, f3, c2]; exact hi), ite_eq_right (by rw [f2, f3, c3]; omega),
    ite_eq_right hc]
  refine ⟨rfl, ?_, rfl, rfl⟩
  rw [f2, f3, c1]

/-- The state after the first look of the block. -/
theorem look0 {i : Fin 3} {t : ℕ} (hB : InBlk k j q t) (h0 : bs k j q = t) (hs : R.stop i t = false)
    (hi : ¬ isStat (R.nm i) k q) :
    (R.st i (t + 1)).disp = 0 ∧ (R.st i (t + 1)).last = 1 ∧ (R.st i (t + 1)).mode = .pre ∧
    (R.st i (t + 1)).seen = none := by
  obtain ⟨c1, c2, c3⟩ := hB.clk
  obtain ⟨f1, f2, f3⟩ := flds R hs
  rw [st_succ R hs]
  unfold upd
  rw [ite_eq_right (by rw [f1, f2, f3, c2]; exact hi), ite_eq_left (by rw [f2, f3, c3]; omega)]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem seen_step {i : Fin 3} {t : ℕ} (hB : InBlk k j q (t + 1)) (hB0 : bs k j q ≤ t)
    (hQ : Quiet R (t + 1)) (hi : ¬ isStat (R.nm i) k q) (hI : Inv R j q i t) :
    SeenOK R j q i (t + 1) (newS (bf R i (t + 1)) (pr R i (t + 1)) (R.st i (t + 1))) := by
  obtain ⟨c1, c2, c3⟩ := hB.clk
  obtain ⟨f1, f2, f3⟩ := flds R (hQ.run R i)
  have hP := mem_pr R (i := i) (fun a => hQ.run R a)
  have hs := hI.seen
  have hnd := newD_eq hI
  rcases hx : (R.st i (t + 1)).seen with _ | ⟨α, d⟩
  · rw [hx] at hs
    simp only [SeenOK] at hs
    by_cases hex : ∃ p ∈ pr R i (t + 1), isStat p.name (R.st i (t + 1)).k
        (blk (R.st i (t + 1)).k (R.st i (t + 1)).t)
    · obtain ⟨p, a1, a2, a3⟩ := newS_new (b := bf R i (t + 1)) hx hex
      obtain ⟨a, h1, h2, h3⟩ := (hP _).1 a1
      have hn : p.name = R.nm a := by rw [h3]; exact (flds R (hQ.run R a)).1
      rw [f2, f3, c2, hn] at a2
      rw [a3, hn, hnd]
      simp only [SeenOK]
      exact ⟨a, a2, rfl, t + 1, by omega, le_rfl, R.W.co_symm h2, rfl,
        fun u' h4 h5 a' h6 => hs u' h4 (by omega) a' h6⟩
    · rw [newS_none hx hex]
      simp only [SeenOK]
      intro u h1 h2 a h3 h4
      rcases Nat.lt_or_eq_of_le h2 with h5 | rfl
      · exact hs u h1 (by omega) a h3 h4
      · by_cases hia : a = i
        · subst hia; exact hi h3
        · exact hex ⟨R.st a (t + 1), (hP _).2 ⟨a, hia, R.W.co_symm h4, rfl⟩, by
            rw [f2, f3, c2, (flds R (hQ.run R a)).1]; exact h3⟩
  · rw [hx] at hs
    rw [newS_some hx]
    simp only [SeenOK] at hs ⊢
    obtain ⟨a, h1, h2, u, h3, h4, h5⟩ := hs
    exact ⟨a, h1, h2, u, h3, by omega, h5⟩

theorem not_decide_lt {a b : ℕ} (h : a ≠ b) : decide (b < a) = !decide (a < b) := by
  rcases Nat.lt_or_gt_of_ne h with h | h <;> simp [h, Nat.le_of_lt h]

/-- `i` meets `i'` symmetrically: both walk, nobody else that walks is there. -/
theorem meets_symm {i : Fin 3} {t : ℕ} (hB : InBlk k j q t) (hQ : Quiet R t)
    (hi : ¬ isStat (R.nm i) k q) (hm : (R.st i t).mode = .pre) {p : St}
    (h : meets (pr R i t) (R.st i t) p) : ∃ i', i' ≠ i ∧ ¬ isStat (R.nm i') k q ∧ R.W.co i i' t ∧
      p = R.st i' t ∧ (R.st i' t).mode = .pre ∧ meets (pr R i' t) (R.st i' t) (R.st i t) := by
  obtain ⟨c1, c2, c3⟩ := hB.clk
  have hf := fun a => flds R (hQ.run R a)
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨i', a1, a2, rfl⟩ := (mem_pr R (fun a => hQ.run R a) _).1 h1
  rw [(hf i').1, (hf i).2.1, (hf i).2.2, c2] at h2
  refine ⟨i', a1, h2, R.W.co_symm a2, rfl, h3, (mem_pr R (fun a => hQ.run R a) _).2
    ⟨i, a1.symm, R.W.co_symm a2, rfl⟩, ?_, hm, ?_⟩
  · rw [(hf i).1, (hf i').2.1, (hf i').2.2, c2]; exact hi
  · intro p' h5 h6
    obtain ⟨i2, b1, b2, rfl⟩ := (mem_pr R (fun a => hQ.run R a) _).1 h5
    by_cases h7 : i2 = i
    · rw [h7]
    · exfalso
      have := h4 (R.st i2 t) ((mem_pr R (fun a => hQ.run R a) _).2 ⟨i2, h7, R.W.co_trans b2 a2, rfl⟩)
        (by rw [(hf i2).1, (hf i).2.1, (hf i).2.2, c2]
            rwa [(hf i2).1, (hf i').2.1, (hf i').2.2, c2] at h6)
      rw [(hf i2).1, (hf i').1] at this
      exact b1 (R.nm_inj _ _ this)

theorem D_self (i : Fin 3) (u : ℕ) : D R j q i u - D R j q i u = 0 := sub_self _

theorem mode_step {t : ℕ} (hB : InBlk k j q (t + 1)) (hB0 : bs k j q ≤ t) (hQ : Quiet R (t + 2))
    (hI : ∀ i, ¬ isStat (R.nm i) k q → Inv R j q i t) (i : Fin 3) (hi : ¬ isStat (R.nm i) k q) :
    R.W.g i (t + 1) = sg R i q * nextL (2 ^ j) (t + 1)
        (newM (bf R i (t + 1)) (pr R i (t + 1)) (R.st i (t + 1))) →
    ModeOK R j q i (t + 1) (newM (bf R i (t + 1)) (pr R i (t + 1)) (R.st i (t + 1))) := by
  intro hg
  have hQ' : Quiet R (t + 1) := hQ.down R (by omega)
  obtain ⟨c1, c2, c3⟩ := hB.clk
  have hf := fun a => flds R (hQ'.run R a)
  have hP := mem_pr R (i := i) (fun a => hQ'.run R a)
  have hnd := newD_eq (hI i hi)
  have hM := (hI i hi).mode
  have hH : 0 < 2 ^ j := by positivity
  have lk := fun a (ha : ¬ isStat (R.nm a) k q) => (look hB (by omega) (hQ'.run R a) ha
    (fun h => hQ.nocert R a h.2)).2.2.1
  rcases hx : (R.st i (t + 1)).mode with _ | _ | ⟨p, s, f, d0, e⟩
  · rw [hx] at hM
    by_cases hex : ∃ p, meets (pr R i (t + 1)) (R.st i (t + 1)) p
    · obtain ⟨p, hp⟩ := hex
      obtain ⟨i', a1, a2, a3, a4, a5, a6⟩ := meets_symm hB hQ' hi hx hp
      rw [newM_some hx hp] at hg ⊢
      rw [(hf i).2.2, (hf i).1, a4, (hf i').1] at hg ⊢
      refine ⟨i', a1, a2, rfl, by omega, le_rfl, a3, fun u h1 h2 => by omega, hnd, ?_, ?_, ?_⟩
      · rw [min_eq_left (by omega), sub_self]
      · intro u h1 h2
        rcases Nat.lt_or_eq_of_le h2 with h3 | rfl
        · rw [ite_eq_right (by omega), mul_one]; exact hM u h1 (by omega)
        · rw [hg]; congr 1
          simp only [nextL]
          exact if_congr (by simp) rfl rfl
      · rw [lk i' a2, newM_some a5 a6, (hf i').2.2, (hf i').1, (hf i).1]
        exact ⟨_, _, by rw [not_decide_lt (nm_ne R a1.symm)]⟩
    · rw [newM_none hx hex] at hg ⊢
      intro u h1 h2
      rcases Nat.lt_or_eq_of_le h2 with h3 | rfl
      · exact hM u h1 (by omega)
      · rw [hg]; simp [nextL]
  · rw [hx] at hM
    have : newM (bf R i (t + 1)) (pr R i (t + 1)) (R.st i (t + 1)) = .void := by
      unfold newM; rw [hx]
    rw [this]
    obtain ⟨i', a, b, u, c, d, e⟩ := hM
    exact ⟨i', a, b, u, c, by omega, e⟩
  · rw [hx] at hM
    obtain ⟨i', a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, d1, e1, a11⟩ := hM
    obtain ⟨n1, n2⟩ := newM_split (b := bf R i (t + 1)) (P := pr R i (t + 1)) hx
    by_cases hc : R.W.co i i' (t + 1)
    · rw [n1 ⟨_, (hP _).2 ⟨i', a1, R.W.co_symm hc, rfl⟩, (hf i').1.trans a3⟩]
      exact ⟨i', a1, a2, t + 1, by omega, le_rfl, hc⟩
    · have hno : ¬ ∃ x ∈ pr R i (t + 1), x.name = p := by
        rintro ⟨x, h1, h2⟩
        obtain ⟨i2, b1, b2, rfl⟩ := (hP _).1 h1
        rw [(hf i2).1, ← a3] at h2
        rw [R.nm_inj _ _ h2] at b2
        exact hc (R.W.co_symm b2)
      have hno' : ¬ ∃ x ∈ pr R i' (t + 1), x.name = R.nm i := by
        rintro ⟨x, h1, h2⟩
        obtain ⟨i2, b1, b2, rfl⟩ := (mem_pr R (fun a => hQ'.run R a) _).1 h1
        rw [(hf i2).1] at h2
        rw [R.nm_inj _ _ h2] at b2
        exact hc b2
      rw [n2 hno] at hg ⊢
      refine ⟨i', a1, a2, a3, a4, by omega, a6, ?_, a8, ?_, ?_, ?_⟩
      · intro u h1 h2
        rcases Nat.lt_or_eq_of_le h2 with h3 | rfl
        · exact a7 u h1 (by omega)
        · exact hc
      · rw [(hf i).2.1, (hf i).2.2, c1]
        split
        · next h => rw [min_eq_left h, hnd, a8]
        · next h => rw [a9, min_eq_right (by omega), min_eq_right (by omega)]
      · intro u h1 h2
        rcases Nat.lt_or_eq_of_le h2 with h3 | rfl
        · exact a10 u h1 (by omega)
        · rw [hg]; congr 1
          simp only [nextL]
          exact if_congr (by constructor <;> rintro ⟨x, y⟩ <;> [exact ⟨x, by omega, y⟩; exact ⟨x, y.2⟩]) rfl rfl
      · rw [lk i' a2, (newM_split a11).2 hno']
        exact ⟨_, _, rfl⟩

/-- **The block invariant.** -/
theorem inv (hk : 0 < k) (hq : q < 2 * k ^ 2) : ∀ l, l < 8 * 2 ^ j → Quiet R (bs k j q + l + 1) →
    ∀ i, ¬ isStat (R.nm i) k q → Inv R j q i (bs k j q + l) := by
  intro l
  induction l with
  | zero =>
    intro hl hQ i hi
    have hB : InBlk k j q (bs k j q) := ⟨hk, hq, le_rfl, by omega⟩
    have hQ' := hQ.down R (Nat.le_succ _)
    obtain ⟨a, b, c, d⟩ := look0 hB rfl (hQ'.run R i) hi
    have hg := g_next R (hQ'.run R i) (hQ.act R i)
    rw [hB.clk.2.1] at hg
    rw [add_zero]
    refine ⟨by rw [a]; simp [D], hg, ?_, ?_⟩
    · rw [c]; intro u h1 h2
      obtain rfl : u = bs k j q := by omega
      rw [hg, b, mul_one]
    · rw [d]; intro u h1 h2; omega
  | succ l ih =>
    intro hl hQ i hi
    have hB : InBlk k j q (bs k j q + l + 1) := ⟨hk, hq, by omega, by omega⟩
    have hQ' : Quiet R (bs k j q + l + 1) := hQ.down R (Nat.le_succ _)
    have hI := ih (by omega) hQ'
    obtain ⟨a, b, c, d⟩ := look hB (by omega) (hQ'.run R i) hi (fun h => hQ.nocert R i h.2)
    have hg := g_next R (hQ'.run R i) (hQ.act R i)
    rw [hB.clk.2.1] at hg
    refine ⟨a.trans (newD_eq (hI i hi)), hg, ?_, ?_⟩
    · rw [b] at hg
      have := mode_step hB (by omega) hQ hI i hi hg
      rw [← c] at this; exact this
    · have := seen_step hB (by omega) hQ' hi (hI i hi)
      rw [← d] at this; exact this

end Inv
end MobilityMatters.Survey.DynamicExploration.RingLabelled.Das

namespace MobilityMatters.Survey.DynamicExploration.RingLabelled.Das

open MobilityMatters.Assemble.DynamicRing
open MobilityMatters.Assemble.DynamicRing.Labelled

/-! ## Certificates are sound -/

section Sound
variable {m k : ℕ} {R : Run Reading.das init prog m k} {j q : ℕ}

theorem dl_symm (W : Walk (Fin 3) m) (U V : Fin 3) (s : ℕ) (w : ℤ) (u : ℕ) :
    dl W V U s w u = - dl W U V s w u := by unfold dl; ring

theorem Sem_symm {W : Walk (Fin 3) m} {U V : Fin 3} {s H : ℕ} {w : ℤ} {τ : ℕ}
    (h : Sem W U V s H w τ) : Sem W V U s H w τ := by
  unfold Sem at *
  rwa [dl_symm W U V, dl_symm W U V, abs_neg, abs_neg, neg_ne_zero]

/-- The two records of a split, for agents with one global direction, describe one pair. -/
theorem pair_pd {i i' : Fin 3} {t s : ℕ} {f : Bool} {d0 e d1 e1 : ℤ} {p p' : ℕ}
    (h : SpOK R j q i t p s f d0 e i') (h' : SpOK R j q i' t p' s (!f) d1 e1 i)
    (hsg : sg R i q = sg R i' q) :
    (f = false → PD R.W i i' s (2 ^ j) (sg R i q) (t + 1)) ∧
    (f = true → PD R.W i' i s (2 ^ j) (sg R i q) (t + 1)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _⟩ := h'
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · subst hf
    refine ⟨sg_cases R i q, by omega, a6, fun u h1 h2 => ?_, fun u h1 h2 => ?_,
      fun u h1 h2 => a7 u h1 (by omega)⟩
    · rw [a10 u (by omega) (by omega)]; simp
    · rw [b10 u (by omega) (by omega), hsg]
      simp only [Bool.not_false, true_and, h1]
      split <;> ring
  · subst hf
    refine ⟨sg_cases R i q, by omega, b6, fun u h1 h2 => ?_, fun u h1 h2 => ?_,
      fun u h1 h2 => b7 u h1 (by omega)⟩
    · rw [b10 u (by omega) (by omega), hsg]; simp
    · rw [a10 u (by omega) (by omega)]
      simp only [true_and, h1]
      split <;> ring

/-- The two records of a split describe one pair. -/
theorem pair_of {i i' : Fin 3} {t s : ℕ} {f : Bool} {d0 e d1 e1 : ℤ} {p p' : ℕ}
    (h : SpOK R j q i t p s f d0 e i') (h' : SpOK R j q i' t p' s (!f) d1 e1 i) (hs : s + 1 ≤ t) :
    sg R i q = sg R i' q ∧
    (f = false → PD R.W i i' s (2 ^ j) (sg R i q) (t + 1)) ∧
    (f = true → PD R.W i' i s (2 ^ j) (sg R i q) (t + 1)) := by
  have h0 := h
  have h0' := h'
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _⟩ := h'
  have hH : 0 < 2 ^ j := by positivity
  have hsg : sg R i q = sg R i' q := by
    by_contra hne
    apply a7 (s + 1) (by omega) hs
    apply R.W.co_step a6
    rw [a10 s (by omega) (by omega), b10 s (by omega) (by omega)]
    rcases sg_cases R i q with h1 | h1 <;> rcases sg_cases R i' q with h2 | h2 <;>
      rw [h1, h2] at hne ⊢ <;> cases f <;> simp_all
  exact ⟨hsg, pair_pd h0 h0' hsg⟩

/-- **Certificate 2 is a property of the pair.** -/
theorem c2_iff {x y : Fin 3} {t s : ℕ} {f : Bool} {d0 e d1 e1 : ℤ}
    (hB : InBlk k j q (t + 1)) (hB0 : bs k j q ≤ t) (hQ : Quiet R (t + 1))
    (hx : Inv R j q x t) (hy : Inv R j q y t)
    (mx : (R.st x (t + 1)).mode = .split (R.nm y) s f d0 e)
    (my : (R.st y (t + 1)).mode = .split (R.nm x) s (!f) d1 e1)
    (h : SpOK R j q x t (R.nm y) s f d0 e y) (h' : SpOK R j q y t (R.nm x) s (!f) d1 e1 x)
    (hs : s + 1 ≤ t) (hc : R.W.co x y (t + 1)) :
    C2 (bf R x (t + 1)) (pr R x (t + 1)) (R.st x (t + 1)) ↔
      Sem R.W x y s (2 ^ j) (sg R x q) (t + 1) := by
  obtain ⟨c1, c2, c3⟩ := hB.clk
  have hf := fun a => flds R (hQ.run R a)
  have hsg := (pair_of h h' hs).1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _⟩ := h'
  have hin : R.st y (t + 1) ∈ pr R x (t + 1) :=
    (mem_pr R (fun a => hQ.run R a) _).2 ⟨y, a1, R.W.co_symm hc, rfl⟩
  have hname : ∀ {p}, p ∈ pr R x (t + 1) → p.name = R.nm y → p = R.st y (t + 1) := by
    intro p h1 h2
    obtain ⟨i2, _, _, rfl⟩ := (mem_pr R (fun a => hQ.run R a) _).1 h1
    rw [(hf i2).1] at h2; rw [R.nm_inj _ _ h2]
  have key : s + 2 ^ j ≤ t →
      newD (bf R x (t + 1)) (R.st x (t + 1)) - d0 -
        ((R.st y (t + 1)).disp + (if bf R x (t + 1) = true then 1 else 0) - d1) =
        dl R.W x y s (sg R x q) (t + 1) ∧ |e - e1| = |dl R.W x y s (sg R x q) (s + 2 ^ j)| := by
    intro ht
    have gx := a10 t (by omega) le_rfl
    have gy := b10 t (by omega) le_rfl
    rw [ite_eq_right (by omega), mul_one] at gx gy
    have hn := a7 t (by omega) le_rfl
    have hnb := R.W.same_step gx (gy.trans hsg.symm) hn
    have hbf : bf R x (t + 1) = true ↔ R.W.B x t := R.bl x t
    have hw := sg_cases R x q
    constructor
    · rw [newD_eq hx, hy.disp, a8, b8]
      have e1' : D R j q y (t + 1) = D R j q y t + if bf R x (t + 1) = true then 1 else 0 := by
        unfold D
        by_cases hb : R.W.B x t
        · rw [ite_eq_left (hbf.2 hb), R.W.free y t (fun h => hnb ⟨hb, h⟩), gy]
          linear_combination sg_sq R y q
        · rw [ite_eq_right (fun h => hb (hbf.1 h))]
          have : R.W.B y t := by
            by_contra hb'
            apply hn
            have h1 := R.W.free x t hb
            have h2 := R.W.free y t hb'
            unfold Walk.co at hc ⊢
            rw [h1, h2, gx, gy, hsg, add_sub_add_right_eq_sub] at hc
            exact hc
          rw [R.W.blk y t this, add_zero]
      rw [← e1']
      unfold D dl; rw [← hsg]; ring
    · rw [a9, b9, min_eq_right ht]
      congr 1
      unfold D dl; rw [← hsg]; ring
  unfold C2 Sem
  rw [(hf x).2.1, (hf x).2.2, (hf x).1, c1, mx]
  constructor
  · rintro ⟨p, h1, s0, f0, d, e0, h2, h3, h4⟩
    injection h2 with n1 n2 n3 n4 n5
    subst n2 n4 n5
    obtain rfl := hname h1 n1.symm
    by_cases h5 : t + 1 ≤ s + 2 ^ j
    · exact .inl h5
    rcases h4 with h4 | ⟨s1, f1, d2, e2, h4, h6⟩
    · exact absurd h4 h5
    rw [my] at h4
    injection h4 with n1 n2 n3 n4 n5
    subst n4 n5
    obtain ⟨k1, k2⟩ := key (by omega)
    rw [k1, k2] at h6
    right; push_cast; exact h6
  · intro h4
    refine ⟨_, hin, s, f, d0, e, by rw [(hf y).1], by omega, ?_⟩
    by_cases h5 : t + 1 ≤ s + 2 ^ j
    · exact .inl h5
    rcases h4 with h4 | h4
    · exact absurd h4 h5
    right
    refine ⟨s, _, d1, e1, my, ?_⟩
    obtain ⟨k1, k2⟩ := key (by omega)
    rw [k1, k2]; push_cast at h4; exact h4

/-- A staying agent keeps its position in the block. -/
theorem static_X {a : Fin 3} (ha : isStat (R.nm a) k q) {s e : ℕ} (hse : s ≤ e)
    (h0 : bs k j q ≤ s) (hk : 0 < k) (hq : q < 2 * k ^ 2) (h1 : e ≤ bs k j q + 8 * 2 ^ j) :
    R.W.X a e = R.W.X a s :=
  R.W.stay_range e hse fun u hu hu' => static_g R (by
    rw [(InBlk.clk (j := j) (q := q) ⟨hk, hq, by omega, by omega⟩).2.1]; exact ha)

/-- **Soundness.**  At the first certificate the ring is covered, its size is at most four times
the unit of the phase, and another agent at the node stays there or certifies as well. -/
theorem cert_sound {t : ℕ} (hB : InBlk k j q (t + 1)) (hB0 : bs k j q ≤ t) (hQ : Quiet R (t + 1))
    {i : Fin 3} (hc : cert (bf R i (t + 1)) (pr R i (t + 1)) (R.st i (t + 1))) :
    R.W.Cov 0 (t + 1) ∧ m ≤ 4 * 2 ^ j ∧ ∃ i', i' ≠ i ∧ R.W.co i i' (t + 1) ∧
      (isStat (R.nm i') k q ∨ cert (bf R i' (t + 1)) (pr R i' (t + 1)) (R.st i' (t + 1))) := by
  obtain ⟨c1, c2, c3⟩ := hB.clk
  have hf := fun a => flds R (hQ.run R a)
  have hm := R.hm
  obtain ⟨_, hi, hC⟩ := hc
  rw [(hf i).1, (hf i).2.1, (hf i).2.2, c2] at hi
  have hI : ∀ a, ¬ isStat (R.nm a) k q → Inv R j q a t := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hB0
    exact inv hB.hk hB.hq l (by have := hB.hi; omega) hQ
  rcases hC with ⟨p, h1, h2, d, h3, h4, h5⟩ | hC
  · obtain ⟨a, a1, a2, rfl⟩ := (mem_pr R (fun a => hQ.run R a) _).1 h1
    rw [(hf a).1, (hf i).2.1, (hf i).2.2, c2] at h2
    rw [newD_eq (hI i hi)] at h4 h5
    rw [(hf i).2.1, (hf i).2.2, c1] at h5
    have hs := (hI i hi).seen
    rw [h3] at hs
    simp only [SeenOK] at hs
    obtain ⟨a', b1, b2, u, b3, b4, b5, b6, _⟩ := hs
    rw [(hf a).1] at b2
    obtain rfl := R.nm_inj _ _ b2
    have hX : R.W.X a' (t + 1) = R.W.X a' u :=
      static_X (j := j) h2 (by omega) (by omega) hB.hk hB.hq (by have := hB.hi; omega)
    have hw := sg_cases R i q
    have hd : (m : ℤ) ∣ R.W.X i (t + 1) - R.W.X i u := by
      have := dvd_sub (R.W.co_symm a2) b5
      rw [hX] at this
      convert this using 1; ring
    have hD : |D R j q i (t + 1) - d| = |R.W.X i (t + 1) - R.W.X i u| := by
      rw [b6]; unfold D
      rcases hw with h | h <;> rw [h]
      · congr 1; ring
      · rw [← abs_neg]; congr 1; ring
    have hne : R.W.X i (t + 1) - R.W.X i u ≠ 0 := by
      intro h; apply h4
      have : |D R j q i (t + 1) - d| = 0 := by rw [hD, h, abs_zero]
      have := abs_eq_zero.1 this; omega
    have hle : (m : ℤ) ≤ |R.W.X i (t + 1) - R.W.X i u| :=
      Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 hd)
    rw [hD] at h5
    refine ⟨(R.W.cover (by omega) (by omega : u ≤ t + 1) b5 ?_).mono R.W (Nat.zero_le _) le_rfl, ?_,
      a', a1, R.W.co_symm a2, .inl h2⟩
    · rw [hX, sub_self, sub_zero]; omega
    · have := hle.trans h5; exact_mod_cast this
  · have hC' := hC
    obtain ⟨p, h1, s, f, d0, e, h2, h3, _⟩ := hC
    have hM := (hI i hi).mode
    rw [h2] at hM
    simp only [ModeOK] at hM
    obtain ⟨i', hS⟩ := hM
    have hS0 := hS
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, d1, e1, a11⟩ := hS
    have hM' := (hI i' a2).mode
    rw [a11] at hM'
    simp only [ModeOK] at hM'
    obtain ⟨i2, hS'⟩ := hM'
    obtain rfl : i2 = i := R.nm_inj _ _ hS'.2.2.1
    rw [(hf i2).2.2] at h3
    rw [← a3] at hS0 h2
    have hco : R.W.co i2 i' (t + 1) := by
      obtain ⟨i3, b1, b2, rfl⟩ := (mem_pr R (fun a => hQ.run R a) _).1 h1
      rw [(hf i3).1] at a3
      rw [R.nm_inj _ _ a3]; exact R.W.co_symm b2
    have hSem := (c2_iff hB hB0 hQ (hI i2 hi) (hI i' a2) h2 a11 hS0 hS' (by omega) hco).1 hC'
    obtain ⟨hsg, p1, p2⟩ := pair_of hS0 hS' (by omega)
    have hcov : R.W.Cov s (t + 1) ∧ (m : ℤ) ≤ 4 * (2 ^ j : ℕ) := by
      cases f
      · exact (p1 rfl).sound hm hco hSem
      · exact (p2 rfl).sound hm (R.W.co_symm hco) (Sem_symm hSem)
    refine ⟨hcov.1.mono R.W (Nat.zero_le _) le_rfl, by exact_mod_cast hcov.2, i', a1, hco, .inr ?_⟩
    refine ⟨?_, ?_, .inr ?_⟩
    · rw [(hf i').2.1, (hf i').2.2, c3]; exact Nat.sub_ne_zero_of_lt (Nat.lt_succ_of_le hB0)
    · rw [(hf i').1, (hf i').2.1, (hf i').2.2, c2]; exact a2
    · refine (c2_iff (f := !f) hB hB0 hQ (hI i' a2) (hI i2 hi) a11 (by rw [Bool.not_not]; exact h2)
        hS' (by rw [Bool.not_not]; exact hS0) (by omega) (R.W.co_symm hco)).2 ?_
      rw [← hsg]; exact Sem_symm hSem

end Sound
end MobilityMatters.Survey.DynamicExploration.RingLabelled.Das

namespace MobilityMatters.Survey.DynamicExploration.RingLabelled.Das

open MobilityMatters.Assemble.DynamicRing
open MobilityMatters.Assemble.DynamicRing.Labelled

section Complete
variable {m k : ℕ} {R : Run Reading.das init prog m k} {j q : ℕ}

/-- Block `q` keeps only agent `A` at its node and gives the other two one global direction. -/
structure Good (R : Run Reading.das init prog m k) (q : ℕ) (A : Fin 3) : Prop where
  lt : q < 2 * k ^ 2
  stat : isStat (R.nm A) k q
  mov : ∀ i, i ≠ A → ¬ isStat (R.nm i) k q
  dir : ∀ i i', i ≠ A → i' ≠ A → sg R i q = sg R i' q

/-- **Good blocks exist**, with any given agent moving. -/
theorem good_exists (hk : 0 < k) (T : Fin 3) : ∃ q A, A ≠ T ∧ Good R q A := by
  have bits : ∀ x y : Fin 3, x ≠ y → ∃ i < k, (R.nm x - 1).testBit i ≠ (R.nm y - 1).testBit i := by
    intro x y hxy
    by_contra hno
    push Not at hno
    apply hxy
    apply R.nm_inj
    have h1 := R.nm_pos x; have h2 := R.nm_pos y
    have : R.nm x - 1 = R.nm y - 1 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < k
      · exact hno i hi
      · have hp : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (R.nm_lt x) hp),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (R.nm_lt y) hp)]
    omega
  -- the two other agents and the bit that separates them
  obtain ⟨x, y, hxT, hyT, hxy, hall⟩ : ∃ x y : Fin 3, x ≠ T ∧ y ≠ T ∧ x ≠ y ∧
      ∀ z, z = x ∨ z = y ∨ z = T := by
    fin_cases T
    · exact ⟨1, 2, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide, by decide⟩
  have main : ∀ A Z : Fin 3, A ≠ T → Z ≠ T → A ≠ Z → (∀ z, z = A ∨ z = Z ∨ z = T) →
      ∀ i < k, (R.nm A - 1).testBit i ≠ (R.nm T - 1).testBit i →
      (R.nm Z - 1).testBit i = (R.nm T - 1).testBit i → ∃ q A, A ≠ T ∧ Good R q A := by
    intro A Z hA hZ hAZ hz i hi h1 h2
    obtain ⟨i', hi', hdir⟩ : ∃ i' < k, R.o Z * (if (R.nm Z - 1).testBit i' then 1 else -1) =
        R.o T * (if (R.nm T - 1).testBit i' then 1 else -1) := by
      by_cases ho : R.o Z = R.o T
      · exact ⟨i, hi, by rw [ho, h2]⟩
      · obtain ⟨i', hi', hb⟩ := bits Z T hZ
        refine ⟨i', hi', ?_⟩
        rcases R.o_cases Z with a | a <;> rcases R.o_cases T with b | b <;> rw [a, b] at ho ⊢ <;>
          revert hb <;> cases (R.nm Z - 1).testBit i' <;> cases (R.nm T - 1).testBit i' <;> simp_all
    let v : ℕ := if (R.nm A - 1).testBit i then 1 else 0
    have hv : v < 2 := by simp only [v]; split <;> omega
    let q := i + k * (v + 2 * i')
    have q1 : q % k = i := by simp only [q]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    have q2 : q / k = v + 2 * i' := by
      simp only [q]; rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hi, zero_add]
    have q3 : q / k % 2 = v := by rw [q2]; omega
    have q4 : q / (2 * k) = i' := by rw [mul_comm, ← Nat.div_div_eq_div_mul, q2]; omega
    have hs : ∀ a, isStat (R.nm a) k q ↔ (R.nm a - 1).testBit i = (R.nm A - 1).testBit i := by
      intro a
      unfold isStat
      rw [q1, q3]
      simp only [v]
      by_cases hb : (R.nm A - 1).testBit i = true <;> simp [hb]
    refine ⟨q, A, hA, ?_, (hs A).2 rfl, ?_, ?_⟩
    · have : v + 2 * i' + 1 ≤ 2 * k := by omega
      calc q < k * (v + 2 * i' + 1) := by simp only [q]; rw [Nat.mul_add _ _ 1]; omega
        _ ≤ k * (2 * k) := Nat.mul_le_mul_left _ this
        _ = 2 * k ^ 2 := by ring
    · intro a ha hst
      have := (hs a).1 hst
      rcases hz a with rfl | rfl | rfl
      · exact ha rfl
      · exact h1 (this.symm.trans h2)
      · exact h1 this.symm
    · have hd : sg R Z q = sg R T q := by unfold sg ltr; rw [q4]; exact hdir
      intro a b ha hb
      rcases hz a with rfl | rfl | rfl <;> rcases hz b with rfl | rfl | rfl <;>
        first | rfl | exact hd | exact hd.symm | exact absurd rfl ha | exact absurd rfl hb
  obtain ⟨i, hi, hb⟩ := bits x y hxy
  by_cases h : (R.nm y - 1).testBit i = (R.nm T - 1).testBit i
  · exact main x y hxT hyT hxy hall i hi (by rw [← h]; exact hb) h
  · refine main y x hyT hxT hxy.symm (fun z => by rcases hall z with h | h | h <;> simp [h]) i hi h ?_
    revert hb h
    cases (R.nm x - 1).testBit i <;> cases (R.nm y - 1).testBit i <;>
      cases (R.nm T - 1).testBit i <;> simp

/-- A moving agent that has advanced twice around the ring since the first round of the block has
certified. -/
theorem lap_cert {A i : Fin 3} (hk : 0 < k) (hG : Good R q A) (hi : i ≠ A) (hm : m ≤ 2 ^ j)
    (hQ : Quiet R (bs k j q + 8 * 2 ^ j)) {E : ℕ} (hE : E < bs k j q + 8 * 2 ^ j)
    (hE1 : bs k j q + 1 ≤ E)
    (hg : ∀ u, bs k j q ≤ u → u < E → R.W.g i u = sg R i q)
    (hD : D R j q i (bs k j q + 1) + 2 * m ≤ D R j q i E) : False := by
  have hm3 := R.hm
  have hw := sg_cases R i q
  have hst : ∀ u, |D R j q i (u + 1) - D R j q i u| ≤ 1 := fun u => by
    have := abs_le.1 (R.W.step_abs i u)
    unfold D; rw [abs_le]
    rcases hw with h | h <;> rw [h] <;> constructor <;> omega
  have hmono : ∀ u e, bs k j q ≤ u → u ≤ e → e ≤ E → D R j q i u ≤ D R j q i e := by
    intro u e h1 h2 h3
    induction e, h2 using Nat.le_induction with
    | base => exact le_rfl
    | succ e h2 ih =>
      have := ih (by omega)
      have hge := hg e (by omega) (by omega)
      unfold D at *
      rcases R.W.step_cases i e with ⟨_, h⟩ | ⟨_, h⟩ <;> rcases hw with h' | h' <;>
        rw [h'] at this hge ⊢ <;> omega
  set y0 := sg R i q * (R.W.X A (bs k j q) - R.W.X i (bs k j q)) with hy0
  -- agent `i` is at the node of `A` when its displacement is congruent to `y0`
  have hat : ∀ u, bs k j q ≤ u → u ≤ E → ((m : ℤ) ∣ D R j q i u - y0 ↔ R.W.co i A u) := by
    intro u h1 h2
    have hX := static_X (R := R) (j := j) hG.stat h1 le_rfl hk hG.lt (by omega)
    have : D R j q i u - y0 = sg R i q * (R.W.X i u - R.W.X A u) := by
      rw [hy0, hX]; unfold D; ring
    rw [this]; unfold Walk.co
    rcases hw with h | h <;> rw [h]
    · rw [one_mul]
    · rw [neg_one_mul, dvd_neg]
  -- the first displacement congruent to `y0`
  have hm' : (0 : ℤ) < m := by omega
  set c := D R j q i (bs k j q + 1) with hc
  have z1 := Int.emod_nonneg (y0 - c) hm'.ne'
  have z2 := Int.emod_lt_of_pos (y0 - c) hm'
  have z3 := Int.mul_ediv_add_emod (y0 - c) m
  set z := c + (y0 - c) % m with hz
  have hzd : (m : ℤ) ∣ z - y0 := ⟨-((y0 - c) / m), by rw [mul_neg, hz]; omega⟩
  obtain ⟨u1, a1, a2, a3⟩ := ivt_up (D R j q i) (bs k j q + 1) E hE1 (fun u _ _ => hst u) z
    (by omega) (by omega)
  obtain ⟨u2, b1, b2, b3⟩ := ivt_up (D R j q i) (bs k j q + 1) E hE1 (fun u _ _ => hst u) (z + m)
    (by omega) (by omega)
  have h12 : u1 < u2 := by
    by_contra h
    have := hmono u2 u1 (by omega) (by omega) a2
    omega
  have co1 : R.W.co i A u1 := (hat u1 (by omega) a2).1 (by rw [a3]; exact hzd)
  have co2 : R.W.co i A u2 := (hat u2 (by omega) b2).1 (by
    rw [b3, add_sub_right_comm]; exact dvd_add hzd (dvd_refl _))
  obtain ⟨t, rfl⟩ : ∃ t, u2 = t + 1 := ⟨u2 - 1, by omega⟩
  have hB : InBlk k j q (t + 1) := ⟨hk, hG.lt, by omega, by omega⟩
  have hQt : Quiet R (t + 1) := hQ.down R (by omega)
  have hi' := hG.mov i hi
  have hI : Inv R j q i t := by
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show bs k j q ≤ t by omega)
    subst hl
    exact inv hk hG.lt l (by omega) hQt i hi'
  obtain ⟨c1, c2, c3⟩ := hB.clk
  have hf := fun a => flds R (hQt.run R a)
  have hs := hI.seen
  apply (hQ.down R (show t + 1 + 1 ≤ _ by omega)).nocert R i
  refine ⟨by rw [(hf i).2.1, (hf i).2.2, c3]; omega,
    by rw [(hf i).1, (hf i).2.1, (hf i).2.2, c2]; exact hi', .inl ?_⟩
  rcases hx : (R.st i (t + 1)).seen with _ | ⟨α, d⟩
  · rw [hx] at hs
    exact absurd co1 (hs u1 (by omega) (by omega) A hG.stat)
  · rw [hx] at hs
    simp only [SeenOK] at hs
    obtain ⟨a, s1, s2, u, s3, s4, s5, s6, s7⟩ := hs
    obtain rfl : a = A := by
      by_contra h; exact hG.mov a h s1
    have hu : u ≤ u1 := by
      by_contra h; exact s7 u1 (by omega) (by omega) a s1 co1
    have d1 := hmono _ u (by omega) s3 (by omega)
    have d2 := hmono u u1 (by omega) hu a2
    have d3 := (hat u (by omega) (by omega)).2 s5
    have hdz : d = z := by
      have h4 := dvd_sub hzd d3
      rw [sub_sub_sub_cancel_right] at h4
      have h5 := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) h4
      omega
    refine ⟨R.st a (t + 1), (mem_pr R (fun a => hQt.run R a) _).2 ⟨a, hi.symm, R.W.co_symm co2, rfl⟩, ?_,
      d, by rw [hx, (hf a).1, s2], ?_, ?_⟩
    · rw [(hf a).1, (hf i).2.1, (hf i).2.2, c2]; exact s1
    · rw [newD_eq hI, b3]; omega
    · rw [newD_eq hI, b3, (hf i).2.1, (hf i).2.2, c1, hdz, add_sub_cancel_left, abs_of_pos hm']
      have : (m : ℤ) ≤ (2 ^ j : ℕ) := by exact_mod_cast hm
      push_cast at this; omega

end Complete
end MobilityMatters.Survey.DynamicExploration.RingLabelled.Das

namespace MobilityMatters.Survey.DynamicExploration.RingLabelled.Das

open MobilityMatters.Assemble.DynamicRing
open MobilityMatters.Assemble.DynamicRing.Labelled

section Complete
variable {m k : ℕ} {R : Run Reading.das init prog m k} {j q : ℕ}

theorem D_mono {i : Fin 3} {s e : ℕ} (hse : s ≤ e) (hg : ∀ u, s ≤ u → u < e → R.W.g i u = sg R i q) :
    D R j q i s ≤ D R j q i e := by
  induction e, hse using Nat.le_induction with
  | base => exact le_rfl
  | succ e h2 ih =>
    have := ih fun u h1 h2 => hg u h1 (by omega)
    have hge := hg e h2 (by omega)
    unfold D at *
    rcases R.W.step_cases i e with ⟨_, h⟩ | ⟨_, h⟩ <;> rcases sg_cases R i q with h' | h' <;>
      rw [h'] at this hge ⊢ <;> omega

theorem D_sub {i : Fin 3} (s e : ℕ) :
    D R j q i e - D R j q i s = sg R i q * (R.W.X i e - R.W.X i s) := by unfold D; ring

/-- The round count of a block without a certificate. -/
theorem count {A U V : Fin 3} (hk : 0 < k) (hG : Good R q A) (hU : U ≠ A) (_hV : V ≠ A)
    (hm : m ≤ 2 ^ j) (hQ : Quiet R (bs k j q + 8 * 2 ^ j)) {s E : ℕ}
    (hE : E + 1 = bs k j q + 8 * 2 ^ j) (hs1 : bs k j q + 1 ≤ s) (hsE : s ≤ E)
    (h1 : ∀ u, bs k j q ≤ u → u < s → R.W.g U u = sg R U q ∧ R.W.g V u = sg R U q)
    (h2 : ∀ u, bs k j q + 1 ≤ u → u < s → ¬ R.W.co U V u)
    (h3 : s < E → PD R.W U V s (2 ^ j) (sg R U q) E) : False := by
  have hm3 := R.hm
  have hw := sg_cases R U q
  obtain ⟨a1, a2, a3, a4⟩ := R.W.samedir (by omega) hw s hs1 fun u h h' =>
    ⟨(h1 u (by omega) h').1, (h1 u (by omega) h').2, h2 u h h'⟩
  rw [← D_sub (R := R) (j := j)] at a1 a3 a4
  have a4 := abs_le.1 a4
  by_cases hc : E ≤ s + 2 ^ j
  · refine lap_cert hk hG hU hm hQ (E := s) (by omega) hs1 (fun u h h' => (h1 u h h').1) ?_
    have : (E : ℤ) + 1 = bs k j q + 8 * (2 ^ j : ℕ) := by exact_mod_cast hE
    omega
  · have hP := h3 (by omega)
    obtain ⟨b1, b2, b3, b4⟩ := R.W.samedir (i := U) (j := V) (by omega) hw E
      (show s + 2 ^ j ≤ E by omega) fun u h h' =>
      ⟨hP.gU u (by omega) h', by rw [hP.gV u (by omega) h', ite_eq_right (by omega)],
        hP.apart u (by have : 0 < 2 ^ j := by positivity
                       omega) h'⟩
    rw [← D_sub (R := R) (j := j)] at b1 b3 b4
    have b4 := abs_le.1 b4
    have hg : ∀ u, bs k j q ≤ u → u < E → R.W.g U u = sg R U q := fun u h h' => by
      by_cases hu : u < s
      · exact (h1 u h hu).1
      · exact hP.gU u (by omega) h'
    have hmid := D_mono (R := R) (j := j) (i := U) (show s ≤ s + 2 ^ j by omega)
      fun u h h' => hg u (by omega) (by omega)
    refine lap_cert hk hG hU hm hQ (E := E) (by omega) (by omega) hg ?_
    have : (E : ℤ) + 1 = bs k j q + 8 * (2 ^ j : ℕ) := by exact_mod_cast hE
    omega

/-- **Completeness.**  In a phase whose unit is at least the ring size, a good block produces a
certificate. -/
theorem block_cert {A : Fin 3} (hk : 0 < k) (hG : Good R q A) (hm : m ≤ 2 ^ j) :
    ¬ Quiet R (bs k j q + 8 * 2 ^ j) := by
  intro hQ
  have hm3 := R.hm
  obtain ⟨E, hE⟩ : ∃ E, E + 1 = bs k j q + 8 * 2 ^ j := ⟨bs k j q + 8 * 2 ^ j - 1, by omega⟩
  obtain ⟨B, C, hB, hC, hBC, hall⟩ : ∃ x y : Fin 3, x ≠ A ∧ y ≠ A ∧ x ≠ y ∧
      ∀ z, z = x ∨ z = y ∨ z = A := by
    fin_cases A
    · exact ⟨1, 2, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide, by decide⟩
  have hsg := hG.dir B C hB hC
  have hI : ∀ t, bs k j q ≤ t → t + 1 ≤ E + 1 → ∀ i, i ≠ A → Inv R j q i t := by
    intro t h1 h2 i hi
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h1
    exact inv hk hG.lt l (by omega) (hQ.down R (by omega)) i (hG.mov i hi)
  -- before the first meeting both walk
  have hpre : ∀ t, bs k j q ≤ t → t + 1 ≤ E + 1 → (∀ u, bs k j q + 1 ≤ u → u ≤ t → ¬ R.W.co B C u) →
      ((R.st B (t + 1)).mode = .pre ∧ ∀ u, bs k j q ≤ u → u ≤ t → R.W.g B u = sg R B q) ∧
      ((R.st C (t + 1)).mode = .pre ∧ ∀ u, bs k j q ≤ u → u ≤ t → R.W.g C u = sg R B q) := by
    intro t h1 h2 h3
    have gen : ∀ x y, x ≠ A → (∀ z, z = x ∨ z = y ∨ z = A) →
        (∀ u, bs k j q + 1 ≤ u → u ≤ t → ¬ R.W.co x y u) →
        (R.st x (t + 1)).mode = .pre ∧ ∀ u, bs k j q ≤ u → u ≤ t → R.W.g x u = sg R x q := by
      intro x y hx hz hno
      have hM := (hI t h1 h2 x hx).mode
      have oth : ∀ i', i' ≠ x → ¬ isStat (R.nm i') k q → i' = y := by
        intro i' h4 h5
        rcases hz i' with h | h | h
        · exact absurd h h4
        · exact h
        · rw [h] at h5; exact absurd hG.stat h5
      rcases hx' : (R.st x (t + 1)).mode with _ | _ | ⟨p, s, f, d0, e⟩ <;> rw [hx'] at hM
      · exact ⟨rfl, hM⟩
      · obtain ⟨i', a, b, u, c, d, e⟩ := hM
        rw [oth i' a b] at e; exact absurd e (hno u c d)
      · obtain ⟨i', a, b, _, c, d, e, _⟩ := hM
        rw [oth i' a b] at e; exact absurd e (hno s c d)
    refine ⟨gen B C hB hall h3, ?_⟩
    have := gen C B hC (fun z => by rcases hall z with h | h | h <;> simp [h])
      fun u h4 h5 h6 => h3 u h4 h5 (R.W.co_symm h6)
    rw [← hsg] at this; exact this
  by_cases hex : ∃ s, (bs k j q + 1 ≤ s ∧ s ≤ E) ∧ R.W.co B C s
  swap
  · have hno : ∀ u, bs k j q + 1 ≤ u → u ≤ E → ¬ R.W.co B C u := fun u h1 h2 h3 =>
      hex ⟨u, ⟨h1, h2⟩, h3⟩
    obtain ⟨⟨_, p1⟩, ⟨_, p2⟩⟩ := hpre E (by omega) le_rfl hno
    exact count hk hG hB hC hm hQ hE (s := E) (by omega) le_rfl
      (fun u h h' => ⟨p1 u h (by omega), p2 u h (by omega)⟩) (fun u h h' => hno u h (by omega))
      (fun h => absurd h (lt_irrefl _))
  · classical
    obtain ⟨s, ⟨⟨s1, s2⟩, s3⟩, smin⟩ : ∃ s, ((bs k j q + 1 ≤ s ∧ s ≤ E) ∧ R.W.co B C s) ∧
        ∀ u, u < s → ¬ ((bs k j q + 1 ≤ u ∧ u ≤ E) ∧ R.W.co B C u) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun u h => Nat.find_min hex h⟩
    have sno : ∀ u, bs k j q + 1 ≤ u → u < s → ¬ R.W.co B C u := fun u h1 h2 h3 =>
      smin u h2 ⟨⟨h1, by omega⟩, h3⟩
    obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
    obtain ⟨⟨m1, p1⟩, ⟨m2, p2⟩⟩ := hpre r (by omega) (by omega) fun u h h' => sno u h (by omega)
    set f := decide (R.nm B < R.nm C) with hf
    have ck : ∀ t, r + 1 ≤ t → t ≤ E → InBlk k j q t := fun t h h' => ⟨hk, hG.lt, by omega, by omega⟩
    have lk : ∀ t, r + 1 ≤ t → t ≤ E → ∀ a, a ≠ A → (R.st a (t + 1)).mode =
        newM (bf R a t) (pr R a t) (R.st a t) := fun t h h' a ha =>
      (look (ck t h h') (by omega) ((hQ.down R (show t ≤ _ by omega)).run R a) (hG.mov a ha)
        (fun hc => (hQ.down R (show t + 1 ≤ _ by omega)).nocert R a hc.2)).2.2.1
    have fl : ∀ t, t ≤ E → ∀ a, (R.st a t).name = R.nm a ∧ (R.st a t).k = k ∧ (R.st a t).t = t :=
      fun t h a => flds R ((hQ.down R (show t ≤ _ by omega)).run R a)
    have mp : ∀ t, t ≤ E → ∀ (i : Fin 3) (p : St), p ∈ pr R i t ↔ ∃ j, j ≠ i ∧ R.W.co j i t ∧ p = R.st j t :=
      fun t h i p => mem_pr R (fun a => (hQ.down R (show t ≤ _ by omega)).run R a) p
    -- the split starts at the first meeting and lasts while they are apart
    have hmode : ∀ t, r + 1 ≤ t → t ≤ E → (∀ u, r + 1 < u → u ≤ t → ¬ R.W.co B C u) →
        (∃ d e, (R.st B (t + 1)).mode = .split (R.nm C) (r + 1) f d e) ∧
        (∃ d e, (R.st C (t + 1)).mode = .split (R.nm B) (r + 1) (!f) d e) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        intro h1 _
        have q1 := (ck _ le_rfl h1).clk.2.1
        have mt : ∀ x y, x ≠ A → y ≠ A → x ≠ y → (∀ z, z = x ∨ z = y ∨ z = A) → R.W.co x y (r + 1) →
            (R.st y (r + 1)).mode = .pre →
            meets (pr R x (r + 1)) (R.st x (r + 1)) (R.st y (r + 1)) := by
          intro x y hx hy hxy hz hc hp
          refine ⟨(mp _ h1 x _).2 ⟨y, hxy.symm, R.W.co_symm hc, rfl⟩, ?_, hp, ?_⟩
          · rw [(fl _ h1 y).1, (fl _ h1 x).2.1, (fl _ h1 x).2.2, q1]; exact hG.mov y hy
          · intro p' h2 h3
            obtain ⟨i2, b1, b2, rfl⟩ := (mp _ h1 x _).1 h2
            rw [(fl _ h1 i2).1, (fl _ h1 x).2.1, (fl _ h1 x).2.2, q1] at h3
            rcases hz i2 with h | h | h
            · exact absurd h b1
            · rw [h]
            · rw [h] at h3; exact absurd hG.stat h3
        rw [lk _ le_rfl h1 B hB, lk _ le_rfl h1 C hC,
          newM_some m1 (mt B C hB hC hBC hall s3 m2),
          newM_some m2 (mt C B hC hB hBC.symm (fun z => by rcases hall z with h | h | h <;> simp [h])
            (R.W.co_symm s3) m1), (fl _ h1 B).1, (fl _ h1 C).1, (fl _ h1 B).2.2, (fl _ h1 C).2.2,
          not_decide_lt (nm_ne R hBC)]
        exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
      | succ t ht ih =>
        intro h1 h2
        obtain ⟨⟨d, e, x1⟩, ⟨d', e', x2⟩⟩ := ih (by omega) fun u h h' => h2 u h (by omega)
        have hn := h2 (t + 1) (by omega) le_rfl
        rw [lk _ (by omega) h1 B hB, lk _ (by omega) h1 C hC, (newM_split x1).2, (newM_split x2).2]
        · exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
        · rintro ⟨x, b0, b1⟩
          obtain ⟨i2, b2, b3, rfl⟩ := (mp _ h1 C _).1 b0
          rw [(fl _ h1 i2).1] at b1
          rw [R.nm_inj _ _ b1] at b3; exact hn b3
        · rintro ⟨x, b0, b1⟩
          obtain ⟨i2, b2, b3, rfl⟩ := (mp _ h1 B _).1 b0
          rw [(fl _ h1 i2).1] at b1
          rw [R.nm_inj _ _ b1] at b3; exact hn (R.W.co_symm b3)
    -- the records and the pair
    have hrec : ∀ t, r + 1 ≤ t → t ≤ E → (∀ u, r + 1 < u → u ≤ t → ¬ R.W.co B C u) →
        ∃ d e d' e', (R.st B (t + 1)).mode = .split (R.nm C) (r + 1) f d e ∧
          (R.st C (t + 1)).mode = .split (R.nm B) (r + 1) (!f) d' e' ∧
          SpOK R j q B t (R.nm C) (r + 1) f d e C ∧ SpOK R j q C t (R.nm B) (r + 1) (!f) d' e' B := by
      intro t h1 h2 h3
      obtain ⟨⟨d, e, x1⟩, ⟨d', e', x2⟩⟩ := hmode t h1 h2 h3
      refine ⟨d, e, d', e', x1, x2, ?_, ?_⟩
      · have := (hI t (by omega) (by omega) B hB).mode
        rw [x1] at this
        obtain ⟨i', hS⟩ := this
        obtain rfl := R.nm_inj _ _ hS.2.2.1; exact hS
      · have := (hI t (by omega) (by omega) C hC).mode
        rw [x2] at this
        obtain ⟨i', hS⟩ := this
        obtain rfl := R.nm_inj _ _ hS.2.2.1; exact hS
    have hapart : ∀ t, r + 1 ≤ t → t ≤ E → ∀ u, r + 1 < u → u ≤ t → ¬ R.W.co B C u := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => intro _ u h1 h2; omega
      | succ t ht ih =>
        intro h1 u h2 h3 hco
        have hno := ih (by omega)
        rcases Nat.lt_or_eq_of_le h3 with h4 | rfl
        · exact hno u h2 (by omega) hco
        obtain ⟨d, e, d', e', x1, x2, S1, S2⟩ := hrec t ht (by omega) hno
        obtain ⟨g1, g2⟩ := pair_pd S1 S2 hsg
        have hSem : t + 1 ≤ r + 1 + 1 → False := by
          intro h5
          have hH : 0 < 2 ^ j := by positivity
          rcases hfb : f with _ | _
          · have P := g1 hfb
            obtain ⟨_, y2, y3, _⟩ := P.split hm3 (t + 1) (by omega) le_rfl (by omega)
            have := Int.le_of_dvd (by have := y3 (by omega); omega) ((dl_dvd P.hw P.start (t + 1)).2 hco)
            push_cast at y2; omega
          · have P := g2 hfb
            obtain ⟨_, y2, y3, _⟩ := P.split hm3 (t + 1) (by omega) le_rfl (by omega)
            have := Int.le_of_dvd (by have := y3 (by omega); omega)
              ((dl_dvd P.hw P.start (t + 1)).2 (R.W.co_symm hco))
            push_cast at y2; omega
        have h6 : r + 1 + 1 ≤ t := by by_contra h; exact hSem (by omega)
        have hS : Sem R.W B C (r + 1) (2 ^ j) (sg R B q) (t + 1) := by
          rcases hfb : f with _ | _
          · exact (g1 hfb).complete hm3 hm hco
          · exact Sem_symm ((g2 hfb).complete hm3 hm (R.W.co_symm hco))
        have hck := ck (t + 1) (by omega) h1
        have hQt : Quiet R (t + 1) := hQ.down R (by omega)
        apply (hQ.down R (show t + 1 + 1 ≤ _ by omega)).nocert R B
        refine ⟨?_, ?_, .inr ?_⟩
        · rw [(fl _ h1 B).2.1, (fl _ h1 B).2.2, hck.clk.2.2]
          exact Nat.sub_ne_zero_of_lt (by omega)
        · rw [(fl _ h1 B).1, (fl _ h1 B).2.1, (fl _ h1 B).2.2, hck.clk.2.1]; exact hG.mov B hB
        · exact (c2_iff hck (by omega) hQt (hI t (by omega) (by omega) B hB)
            (hI t (by omega) (by omega) C hC) x1 x2 S1 S2 h6 hco).2 hS
    have key : r + 1 < E → (f = false → PD R.W B C (r + 1) (2 ^ j) (sg R B q) E) ∧
        (f = true → PD R.W C B (r + 1) (2 ^ j) (sg R B q) E) := by
      intro h
      obtain ⟨t, rfl⟩ : ∃ t, E = t + 1 := ⟨E - 1, by omega⟩
      obtain ⟨d, e, d', e', x1, x2, S1, S2⟩ := hrec t (by omega) (by omega)
        (fun u h1 h2 => hapart t (by omega) (by omega) u h1 h2)
      exact pair_pd S1 S2 hsg
    rcases hfb : f with _ | _
    · exact count hk hG hB hC hm hQ hE s1 s2
        (fun u h h' => ⟨p1 u h (by omega), p2 u h (by omega)⟩) sno (fun h => (key h).1 hfb)
    · exact count hk hG hC hB hm hQ hE s1 s2
        (fun u h h' => ⟨by rw [← hsg]; exact p2 u h (by omega), by rw [← hsg]; exact p1 u h (by omega)⟩)
        (fun u h h' h'' => sno u h h' (R.W.co_symm h'')) (fun h => by rw [← hsg]; exact (key h).2 hfb)

end Complete
end MobilityMatters.Survey.DynamicExploration.RingLabelled.Das

namespace MobilityMatters.Survey.DynamicExploration.RingLabelled.Das

open MobilityMatters.Assemble.DynamicRing
open MobilityMatters.Assemble.DynamicRing.Labelled

section Spread
variable {m k : ℕ} {R : Run Reading.das init prog m k}

theorem inBlk (hk : 0 < k) (t : ℕ) : InBlk k (phase k t) (blk k t) t := by
  obtain ⟨h1, h2⟩ := beg_phase (t := t) hk
  have hp : 0 < 8 * 2 ^ phase k t := by positivity
  have h3 := Nat.div_add_mod (t - beg k (phase k t)) (8 * 2 ^ phase k t)
  have h4 := Nat.mod_lt (t - beg k (phase k t)) hp
  rw [beg_succ] at h2
  refine ⟨hk, ?_, ?_, ?_⟩
  · unfold blk
    rw [Nat.div_lt_iff_lt_mul hp]
    calc t - beg k (phase k t) < 16 * k ^ 2 * 2 ^ phase k t := by omega
      _ = 2 * k ^ 2 * (8 * 2 ^ phase k t) := by ring
  · unfold bs blk; rw [mul_comm]; omega
  · unfold bs blk; rw [mul_comm ((t - beg k (phase k t)) / _)]; omega

theorem init_quiet : Quiet R 0 := fun i => by rw [R.st0]; rfl

/-- An agent that meets no moving agent in the block, and does not pause, walks. -/
theorem walk_pre {j q : ℕ} {i : Fin 3} (hk : 0 < k) (hq : q < 2 * k ^ 2) (hi : ¬ isStat (R.nm i) k q) :
    ∀ l, l < 8 * 2 ^ j → (∀ a u, u ≤ bs k j q + l → R.stop a u = false) →
    (∀ u, u ≤ bs k j q + l → R.ac i u ≠ .terminate) →
    (∀ u, bs k j q + 1 ≤ u → u ≤ bs k j q + l → ∀ i', i' ≠ i → ¬ isStat (R.nm i') k q → ¬ R.W.co i i' u) →
    (∀ u, bs k j q + 1 ≤ u → u ≤ bs k j q + l →
      ¬ ((R.st i u).done = ∅ ∧ cert (bf R i u) (pr R i u) (R.st i u))) →
    (R.st i (bs k j q + l + 1)).mode = .pre ∧ R.W.g i (bs k j q + l) = sg R i q := by
  intro l
  induction l with
  | zero =>
    intro hl h1 h2 _ _
    have hB : InBlk k j q (bs k j q) := ⟨hk, hq, le_rfl, by omega⟩
    obtain ⟨_, b, c, _⟩ := look0 hB rfl (h1 i _ (by omega)) hi
    have hg := g_next R (h1 i (bs k j q) (by omega)) (h2 _ (by omega))
    rw [hB.clk.2.1, b, mul_one] at hg
    exact ⟨c, hg⟩
  | succ l ih =>
    intro hl h1 h2 h3 h4
    obtain ⟨a1, _⟩ := ih (by omega) (fun a u h => h1 a u (by omega)) (fun u h => h2 u (by omega))
      (fun u h h' => h3 u h (by omega)) (fun u h h' => h4 u h (by omega))
    have hB : InBlk k j q (bs k j q + l + 1) := ⟨hk, hq, by omega, by omega⟩
    obtain ⟨_, b, c, _⟩ := look hB (by omega) (h1 i _ (by omega)) hi (h4 _ (by omega) (by omega))
    have hg := g_next R (h1 i (bs k j q + l + 1) (by omega)) (h2 _ (by omega))
    have hs := fun a => h1 a (bs k j q + l + 1) (by omega)
    have hn : ¬ ∃ p, meets (pr R i (bs k j q + l + 1)) (R.st i (bs k j q + l + 1)) p := by
      rintro ⟨p, p1, p2, _⟩
      obtain ⟨i', b1, b2, rfl⟩ := (mem_pr R hs _).1 p1
      rw [(flds R (hs i')).1, (flds R (hs i)).2.1, (flds R (hs i)).2.2, hB.clk.2.1] at p2
      exact h3 _ (by omega) (by omega) i' b1 p2 (R.W.co_symm b2)
    rw [newM_none a1 hn] at b c
    rw [hB.clk.2.1, b] at hg
    exact ⟨c, by rw [← Nat.add_assoc, hg]; simp [nextL]⟩

/-- The first certificate appears before phase `j + 1` if the unit of phase `j` is at least the
ring size. -/
theorem first_cert (hk : 0 < k) {j : ℕ} (hm : m ≤ 2 ^ j) :
    ∃ t, t < beg k (j + 1) ∧ Quiet R t ∧ ¬ Quiet R (t + 1) := by
  classical
  obtain ⟨q, A, _, hG⟩ := good_exists (R := R) hk 0
  have h1 : ∃ t, ¬ Quiet R t := ⟨_, block_cert hk hG hm⟩
  have h2 := Nat.find_spec h1
  have h3 : Nat.find h1 ≤ beg k (j + 1) :=
    (Nat.find_min' h1 (block_cert hk hG hm)).trans (bs_end hG.lt)
  obtain ⟨t, ht⟩ : ∃ t, Nat.find h1 = t + 1 := by
    rcases h : Nat.find h1 with _ | t
    · rw [h] at h2; exact absurd init_quiet h2
    · exact ⟨t, rfl⟩
  rw [ht] at h2 h3
  exact ⟨t, by omega, not_not.1 (Nat.find_min h1 (by omega)), h2⟩

/-- **After the first certificate** at time `t`, in phase `j`: no agent stops before phase
`j + 2`, and at its first round all do. -/
theorem spread (hk : 0 < k) {t : ℕ} (hQ : Quiet R t) (hQ1 : ¬ Quiet R (t + 1)) :
    R.W.Cov 0 t ∧ (∀ i u, R.ac i u = .terminate → t ≤ u) ∧
      ∀ i, R.stop i (beg k (phase k t + 2) + 1) = true := by
  set j := phase k t with hj
  have hm3 := R.hm
  obtain ⟨i0, hi0⟩ : ∃ i, (R.st i (t + 1)).done ≠ ∅ := by
    by_contra h; push Not at h; exact hQ1 h
  have hBt : InBlk k j (blk k t) t := inBlk hk t
  have ht2 : t < beg k (j + 1) := (beg_phase hk).2
  have hS : beg k (j + 1) ≤ beg k (j + 2) := beg_mono k (by omega)
  -- the certificate
  have hc0 : cert (bf R i0 t) (pr R i0 t) (R.st i0 t) := by
    rw [done_succ R (hQ.run R i0)] at hi0
    obtain ⟨d, h | ⟨p, h1, h2⟩ | h⟩ := Set.nonempty_iff_ne_empty.2 hi0
    · rw [hQ i0] at h; exact absurd h (Set.notMem_empty _)
    · obtain ⟨i, _, _, rfl⟩ := (mem_pr R (fun a => hQ.run R a) _).1 h1
      rw [hQ i] at h2; exact absurd h2 (Set.notMem_empty _)
    · exact h.1
  have hf := fun a => flds R (hQ.run R a)
  have hloc : bs k j (blk k t) < t := by
    have h1 := hc0.1
    rw [(hf i0).2.1, (hf i0).2.2, hBt.clk.2.2] at h1
    have := hBt.lo; omega
  obtain ⟨hcov, hm4, i1, hi1, hco, hor⟩ : R.W.Cov 0 t ∧ m ≤ 4 * 2 ^ j ∧ ∃ i', i' ≠ i0 ∧
      R.W.co i0 i' t ∧ (isStat (R.nm i') k (blk k t) ∨ cert (bf R i' t) (pr R i' t) (R.st i' t)) := by
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    exact cert_sound hBt (by omega) hQ hc0
  -- no phase below `j` is ever certified
  have hge : ∀ u i d, d ∈ (R.st i u).done → j ≤ d := by
    intro u
    induction u with
    | zero => intro i d h; rw [init_quiet i] at h; exact absurd h (Set.notMem_empty _)
    | succ u ih =>
      intro i d h
      by_cases hut : u + 1 ≤ t
      · rw [hQ.down R hut i] at h; exact absurd h (Set.notMem_empty _)
      by_cases hs : R.stop i u = false
      · rw [done_succ R hs] at h
        rcases h with h | ⟨p, h1, h2⟩ | ⟨_, h⟩
        · exact ih i d h
        · unfold pr at h1
          rw [R.mem_here] at h1
          obtain ⟨i', _, _, _, rfl⟩ := h1
          exact ih i' d h2
        · rw [h, (flds R hs).2.1, (flds R hs).2.2]; exact phase_mono k (by omega)
      · rw [(R.stopped i u (by simpa using hs)).1] at h; exact ih i d h
  have hrun : ∀ i u, u ≤ beg k (j + 2) → R.stop i u = false := by
    intro i u
    induction u with
    | zero => intro _; exact R.stop0 i
    | succ u ih =>
      intro hu
      have hs := ih (by omega)
      by_contra h
      rcases (R.stop_succ i u).1 (by simpa using h) with h' | h'
      · rw [hs] at h'; cases h'
      · obtain ⟨d, a, b⟩ := (ac_term R hs).1 h'
        have := beg_mono k (Nat.add_le_add_right (hge _ i d a) 2); omega
  have hnt : ∀ i u, R.ac i u = .terminate → beg k (j + 2) ≤ u := by
    intro i u h
    by_contra hu
    obtain ⟨d, a, b⟩ := (ac_term R (hrun i u (by omega))).1 h
    have := beg_mono k (Nat.add_le_add_right (hge _ i d a) 2); omega
  refine ⟨hcov, fun i u h => by have := hnt i u h; omega, ?_⟩
  -- the two agents of the certificate stay together for a round
  have hpause : ∀ i, cert (bf R i t) (pr R i t) (R.st i t) → R.W.g i t = 0 := by
    intro i hc
    rw [g_next R (hQ.run R i) (fun h => by have := hnt i t h; omega), st_succ R (hQ.run R i)]
    unfold upd
    rw [ite_eq_right hc.2.1, ite_eq_right hc.1]
    dsimp only
    rw [ite_eq_left ⟨hQ i, hc⟩, mul_zero]
  have hg1 : R.W.g i1 t = 0 := hor.elim (static_g R) (hpause i1)
  have hco1 : R.W.co i0 i1 (t + 1) := R.W.co_step hco ((hpause i0 hc0).trans hg1.symm)
  have hK0 : j ∈ (R.st i0 (t + 1)).done := by
    rw [done_succ R (hQ.run R i0)]
    exact .inr (.inr ⟨hc0, by rw [(hf i0).2.1, (hf i0).2.2]⟩)
  have learn : ∀ x y u, x ≠ y → u ≤ beg k (j + 2) → R.W.co x y u → j ∈ (R.st y u).done →
      j ∈ (R.st x (u + 1)).done := by
    intro x y u hxy hu hc hK
    rw [done_succ R (hrun x u hu)]
    exact .inr (.inl ⟨_, (mem_pr R (fun a => hrun a u hu) _).2 ⟨y, hxy.symm, R.W.co_symm hc, rfl⟩, hK⟩)
  have hK1 : j ∈ (R.st i1 (t + 2)).done := learn i1 i0 (t + 1) hi1 (by omega) (R.W.co_symm hco1) hK0
  -- the third agent
  obtain ⟨T, hT0, hT1, hall⟩ : ∃ T : Fin 3, T ≠ i0 ∧ T ≠ i1 ∧ ∀ z, z = i0 ∨ z = i1 ∨ z = T := by
    revert hi1; clear * -; fin_cases i0 <;> fin_cases i1 <;> decide
  have hKT : j ∈ (R.st T (beg k (j + 2) + 1)).done := by
    by_contra hno
    have hnoco : ∀ u, t + 1 ≤ u → u ≤ beg k (j + 2) → ∀ y, y ≠ T → ¬ R.W.co T y u := by
      intro u h1 h2 y hy hc
      apply hno
      have go : ∀ y, y ≠ T → R.W.co T y u → j ∈ (R.st y u).done →
          j ∈ (R.st T (beg k (j + 2) + 1)).done := fun y hy hc hK =>
        done_mono R (by omega) (learn T y u hy.symm h2 hc hK)
      rcases Nat.lt_or_eq_of_le h1 with h3 | rfl
      · refine go y hy hc ?_
        rcases hall y with rfl | rfl | h
        · exact done_mono R (by omega) hK0
        · exact done_mono R (by omega) hK1
        · exact absurd h hy
      · rcases hall y with rfl | rfl | h
        · exact go _ hy hc hK0
        · exact go i0 hT0.symm (R.W.co_trans hc (R.W.co_symm hco1)) hK0
        · exact absurd h hy
    obtain ⟨q, A, hAT, hG⟩ := good_exists (R := R) hk T
    obtain ⟨Z, hZA, hZT, hz⟩ : ∃ Z : Fin 3, Z ≠ A ∧ Z ≠ T ∧ ∀ z, z = A ∨ z = T ∨ z = Z := by
      revert hAT; clear * -; fin_cases A <;> fin_cases T <;> decide
    have hlo : beg k (j + 1) ≤ bs k (j + 1) q := by unfold bs; omega
    have hhi : bs k (j + 1) q + 8 * 2 ^ (j + 1) ≤ beg k (j + 2) := bs_end hG.lt
    have hp : 0 < 2 ^ (j + 1) := by positivity
    set b := bs k (j + 1) q with hb
    have gT : ∀ l, l < 8 * 2 ^ (j + 1) → R.W.g T (b + l) = sg R T q := fun l hl =>
      (walk_pre hk hG.lt (hG.mov T hAT.symm) l hl (fun a u h => hrun a u (by omega))
        (fun u h h' => by have := hnt T u h'; omega)
        (fun u h h' i' h1 _ => hnoco u (by omega) (by omega) i' h1)
        (fun u h h' h1 => by
          have none : ∀ p, p ∉ pr R T u := fun p h2 => by
            obtain ⟨i', a, c, _⟩ := (mem_pr R (fun a => hrun a u (by omega)) _).1 h2
            exact hnoco u (by omega) (by omega) i' a (R.W.co_symm c)
          rcases h1.2.2.2 with ⟨p, h2, _⟩ | ⟨p, h2, _⟩ <;> exact none p h2)).2
    have gZ : ∀ l, l < 8 * 2 ^ (j + 1) → R.W.g Z (b + l) = sg R T q := fun l hl => by
      rw [← hG.dir Z T hZA hAT.symm]
      refine (walk_pre hk hG.lt (hG.mov Z hZA) l hl (fun a u h => hrun a u (by omega))
        (fun u h h' => by have := hnt Z u h'; omega)
        (fun u h h' i' h1 h2 h3 => ?_) (fun u h h' h1 => ?_)).2
      · rcases hz i' with rfl | rfl | rfl
        · exact h2 hG.stat
        · exact hnoco u (by omega) (by omega) Z hZT (R.W.co_symm h3)
        · exact h1 rfl
      · have : j ∈ (R.st Z u).done := by
          rcases hall Z with rfl | rfl | h2
          · exact done_mono R (by omega) hK0
          · exact done_mono R (by omega) hK1
          · exact absurd h2 hZT
        rw [h1.1] at this; exact this
    obtain ⟨E, hE⟩ : ∃ E, E + 1 = b + 8 * 2 ^ (j + 1) := ⟨b + 8 * 2 ^ (j + 1) - 1, by omega⟩
    have hw := sg_cases R T q
    obtain ⟨a1, a2, a3, a4⟩ := R.W.samedir (i := T) (j := Z) (by omega) hw E (show b ≤ E by omega)
      fun u h h' => by
        obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
        exact ⟨gT l (by omega), gZ l (by omega), hnoco _ (by omega) (by omega) Z hZT⟩
    have a4 := abs_le.1 a4
    have hx : (m : ℤ) ≤ sg R T q * (R.W.X T E - R.W.X T b) := by
      have h1 : (E : ℤ) + 1 = b + 8 * (2 ^ (j + 1) : ℕ) := by exact_mod_cast hE
      have h2 : (m : ℤ) ≤ 2 * (2 ^ (j + 1) : ℕ) := by rw [pow_succ]; push_cast; exact_mod_cast (by omega : m ≤ 2 * (2 ^ j * 2))
      have h3 : (0 : ℤ) < (2 ^ (j + 1) : ℕ) := by exact_mod_cast hp
      omega
    -- it passes the agent that stays
    set y0 := sg R T q * (R.W.X A b - R.W.X T b) with hy0
    have hm' : (0 : ℤ) < m := by omega
    have z1 := Int.emod_nonneg y0 hm'.ne'
    have z2 := Int.emod_lt_of_pos y0 hm'
    have z3 := Int.mul_ediv_add_emod y0 m
    obtain ⟨u, b1, b2, b3⟩ := ivt_up (D R (j + 1) q T) b E (by omega) (fun u _ _ => by
      have := abs_le.1 (R.W.step_abs T u)
      unfold D; rw [abs_le]
      rcases hw with h | h <;> rw [h] <;> constructor <;> omega) (y0 % m)
      (by unfold D; rw [← hb, sub_self, mul_zero]; exact z1) (by unfold D; rw [← hb]; omega)
    have hX := static_X (R := R) (j := j + 1) hG.stat (show b ≤ u from b1) le_rfl hk hG.lt (by omega)
    refine hnoco u (by omega) (by omega) A hAT ?_
    have : sg R T q * (R.W.X T u - R.W.X A u) = m * (-(y0 / m)) := by
      rw [hX]
      have : sg R T q * (R.W.X T u - R.W.X A b) = D R (j + 1) q T u - y0 := by
        rw [hy0]; unfold D; rw [← hb]; ring
      rw [this, b3, mul_neg]; omega
    have : (m : ℤ) ∣ sg R T q * (R.W.X T u - R.W.X A u) := ⟨_, this⟩
    unfold Walk.co
    rcases hw with h | h <;> rw [h] at this
    · rwa [one_mul] at this
    · rwa [neg_one_mul, dvd_neg] at this
  intro i
  refine (R.stop_succ i _).2 (.inr ((ac_term R (hrun i _ le_rfl)).2 ⟨j, ?_, le_rfl⟩))
  rcases hall i with rfl | rfl | rfl
  · exact done_mono R (by omega) hK0
  · exact done_mono R (by omega) hK1
  · exact hKT

end Spread

/-- **Row R3**, [Das2022Landmark] Thm 5 with its extensions. -/
theorem das_row : statement_Das2022Landmark_ring_2 := by
  refine ⟨St, St, proto init prog, rfl, fun w _ hb => ?_⟩
  refine uniform_of_runs init prog w rfl rfl rfl _ fun R => ?_
  have hk : 0 < w.bits := by omega
  have hc : w.base.n + 3 ≤ 2 ^ Nat.clog 2 (w.base.n + 3) := Nat.le_pow_clog (by norm_num) _
  obtain ⟨t, h1, h2, h3⟩ := first_cert (R := R) hk hc
  obtain ⟨h4, h5, h6⟩ := spread hk h2 h3
  have hle : phase w.bits t ≤ Nat.clog 2 (w.base.n + 3) := by
    by_contra h
    have := beg_mono w.bits (show Nat.clog 2 (w.base.n + 3) + 1 ≤ phase w.bits t by omega)
    have := (beg_phase (t := t) hk).1; omega
  have hT : beg w.bits (phase w.bits t + 2) ≤
      w.bits ^ 2 * 2 ^ (w.bits + clog2 (w.base.n + 3) + 4) + 23 * (w.base.n + 3) := by
    refine (beg_mono _ (Nat.add_le_add_right hle 2)).trans (le_trans ?_ (Nat.le_add_right _ _))
    unfold beg clog2
    set c := Nat.clog 2 (w.base.n + 3)
    calc 16 * w.bits ^ 2 * (2 ^ (c + 2) - 1) ≤ 16 * w.bits ^ 2 * 2 ^ (c + 2) :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = w.bits ^ 2 * 2 ^ (2 + c + 4) := by rw [show 2 + c + 4 = (c + 2) + 4 by ring, pow_add 2 (c + 2) 4]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine ⟨t, ?_, h4, h5, fun i => ⟨_, hT, h6 i⟩⟩
  have := (beg_phase (t := t) hk).2
  have := beg_mono w.bits (show phase w.bits t + 1 ≤ phase w.bits t + 2 by omega)
  omega

end MobilityMatters.Survey.DynamicExploration.RingLabelled.Das
