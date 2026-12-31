module

public import MobilityMatters.Survey.Rendezvous.NodeLabels.LineSchedule
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The schedule of Arv-noD (hub task #6890)

Piece S1 of the approved Step-1 contract of #6890.  The positions of an agent that runs Algorithm
Arv-noD of [Miller2025Fast], section 5.1, p. 36-37, as a function of its own clock, of the unit
`a = κ log* ℓ(v)` and of the colours `c g` that it computes in phase `g`.  Labels do not occur here.

Phase `g = 1, 2, …`, with `d = 1 + ⌊log₂ g⌋` (`ep g`):

* Stage 0: rest for `36 · 2^d · a` rounds;
* Stage 1: right `g a`, left `2 g a`, right `g a`; the agent has then read the labels that its colour
  of phase `g` depends on;
* Stage 2: `a` periods of nine blocks of `4 · 2^d` rounds, one block for each bit of the string `S` made
  from the colour; bit `1`: right `2^d`, left `2 · 2^d`, right `2^d`; bit `0`: rest.

**Two forms, one definition.**  `σ = 0` is the algorithm of section 5.1.  `σ = 1` adds excursions
"right `R`, back" with `R = 3 a 4^j`, one before phase 1 (`j = 0`) and one in the first phase of each
epoch `j`, between Stages 1 and 2.  **The excursions are ours, not the paper's**: p. 5 claims the bound
`O(min(n, D² (log* ℓ)³))` on finite cycles for "a slightly modified version" of the algorithm, which it
does not describe.  They are needed for the exploration property `sched_explore`.

| source ([Miller2025Fast]) | Lean name | status |
|---|---|---|
| section 5.1, p. 36-37 (`σ = 0`) | `phasePos`, `schedPos`, `searches` | DEFINED |
| a walk of at most one edge per round from the start node | `sched_zero`, `sched_step` | PROVED |
| the colour of phase `g` is used only after Stage 1 of phase `g` | `sched_online` | PROVED |
| Stage 0, Stage 1, Stage 2 | `sched_rest`, `sched_walk`, `sched_block`, `sched_tail` | PROVED |
| the first rounds of the epochs and phases (for `σ = 0` the epoch lengths of Fact 5.2) | `phaseStart_two_pow`, `phaseStart_epoch` | PROVED (exact values) |
| Lemma 5.12, an agent searches within `44 a 2^j` rounds in epoch `j` | `sched_search` | PROVED for radius `2^(j-1)`, from the end of Stage 1 and the excursion of the first phase of the epoch on |
| the ring form explores (not in the paper) | `sched_explore` | PROVED (`σ = 1`) |

The text does not fix the bit order of the two-bit colour; here the high bit comes first.  No proof
depends on it.  All statements about `schedPos` need `1 ≤ a`.
-/

namespace MobilityMatters.Survey.Rendezvous.NodeLabels.ArvNoD

open LineSchedule (zwalk zwalk_zero zwalk_step zwalk_cover)

/-! ## 1. Definitions -/

/-- Epoch of phase `g`: `d = 1 + ⌊log₂ g⌋`.  Epoch `j` consists of the phases `2^(j-1), …, 2^j - 1`. -/
def ep (g : ℕ) : ℕ := Nat.log 2 g + 1

/-- Radius of the excursion of epoch `j`; `σ = 0`: none (the source), `σ = 1`: the ring form. -/
def sweep (σ a j : ℕ) : ℕ := 3 * σ * a * 4 ^ j

/-- Length of the excursion inside phase `g`: only the first phase of an epoch has one. -/
def sweepLen (σ a g : ℕ) : ℕ := if g = 2 ^ Nat.log 2 g then 2 * sweep σ a (ep g) else 0

/-- Length of phase `g ≥ 1`; "phase `0`" is the excursion before phase `1`. -/
def phaseLen (σ a g : ℕ) : ℕ :=
  if g = 0 then 2 * sweep σ a 0 else 72 * 2 ^ ep g * a + 4 * g * a + sweepLen σ a g

/-- First round of phase `g`. -/
def phaseStart (σ a : ℕ) : ℕ → ℕ
  | 0 => 0
  | g + 1 => phaseStart σ a g + phaseLen σ a g

/-- The phase of round `t`. -/
def phaseIdx (σ a t : ℕ) : ℕ := Nat.findGreatest (fun g => phaseStart σ a g ≤ t) (t + 1)

/-- The excursion: `r` steps right and back. -/
def outBack (r u : ℕ) : ℤ := (min u (2 * r - u) : ℕ)

/-- Bit `i` of `S`: each bit of the colour, high bit first, `0 ↦ 0011`, `1 ↦ 1100`; then `1`. -/
def searches (c i : ℕ) : Bool :=
  if i < 4 then c.testBit 1 == decide (i < 2) else if i < 8 then c.testBit 0 == decide (i < 6)
  else true

/-- Position `w` rounds after the start of phase `g`, for the colour `c`: Stage 0 (rest), Stage 1
(right, left, right over distance `g a`), the excursion, Stage 2 (`a` periods of nine blocks). -/
def phasePos (σ a c g w : ℕ) : ℤ :=
  if g = 0 then outBack (sweep σ a 0) w
  else if w < 36 * 2 ^ ep g * a then 0
  else if w < 36 * 2 ^ ep g * a + 4 * g * a then zwalk (g * a) (w - 36 * 2 ^ ep g * a)
  else
    let w1 := w - (36 * 2 ^ ep g * a + 4 * g * a)
    if w1 < sweepLen σ a g then outBack (sweep σ a (ep g)) w1
    else
      let w2 := w1 - sweepLen σ a g
      if searches c (w2 / (4 * 2 ^ ep g) % 9) then zwalk (2 ^ ep g) (w2 % (4 * 2 ^ ep g)) else 0

/-- Position in round `t` of the agent's own clock, for the unit `a` and the colours `c g`. -/
def schedPos (σ a : ℕ) (c : ℕ → ℕ) (t : ℕ) : ℤ :=
  phasePos σ a (c (phaseIdx σ a t)) (phaseIdx σ a t) (t - phaseStart σ a (phaseIdx σ a t))

/-! ## 2. One phase -/

/-- First round of Stage 2, counted from the start of the phase. -/
def stage2 (σ a g : ℕ) : ℕ := 36 * 2 ^ ep g * a + 4 * g * a + sweepLen σ a g

theorem zwalk_end (K : ℕ) : zwalk K (4 * K) = 0 := by unfold zwalk; split_ifs <;> omega

theorem outBack_zero (r : ℕ) : outBack r 0 = 0 := by simp [outBack]

theorem outBack_end (r : ℕ) : outBack r (2 * r) = 0 := by simp [outBack]

theorem outBack_step (r u : ℕ) : |outBack r (u + 1) - outBack r u| ≤ 1 := by
  unfold outBack; rw [abs_le]; constructor <;> omega

theorem sweepLen_cases (σ a g : ℕ) :
    sweepLen σ a g = 2 * sweep σ a (ep g) ∨ sweepLen σ a g = 0 := by
  unfold sweepLen; split_ifs <;> simp

theorem phaseLen_eq {g : ℕ} (σ a : ℕ) (hg : 1 ≤ g) :
    phaseLen σ a g = stage2 σ a g + 9 * a * (4 * 2 ^ ep g) := by
  unfold phaseLen stage2; rw [ite_eq_right (by omega)]; ring

section Phase

variable {σ a c g : ℕ} (hg : 1 ≤ g)
include hg

/-- Stage 0: rest. -/
theorem phasePos_rest {w : ℕ} (hw : w ≤ 36 * 2 ^ ep g * a) (ha : 1 ≤ a) : phasePos σ a c g w = 0 := by
  have : 1 ≤ g * a := Nat.mul_pos hg ha
  have h4 : 4 * g * a = 4 * (g * a) := by ring
  unfold phasePos
  rw [ite_eq_right (by omega)]
  split_ifs with h1 h2
  · rfl
  · rw [show w - 36 * 2 ^ ep g * a = 0 by omega, zwalk_zero]
  all_goals omega

/-- Stage 2, block `k`. -/
theorem phasePos_block {v : ℕ} (k : ℕ) (hv : v ≤ 4 * 2 ^ ep g) :
    phasePos σ a c g (stage2 σ a g + (k * (4 * 2 ^ ep g) + v)) =
      if searches c (k % 9) then zwalk (2 ^ ep g) v else 0 := by
  have key : ∀ k v, v < 4 * 2 ^ ep g → phasePos σ a c g (stage2 σ a g + (k * (4 * 2 ^ ep g) + v)) =
      if searches c (k % 9) then zwalk (2 ^ ep g) v else 0 := by
    intro k v hv
    unfold phasePos
    rw [ite_eq_right (by omega), ite_eq_right (by unfold stage2; omega), ite_eq_right (by unfold stage2; omega)]
    simp only
    rw [ite_eq_right (by unfold stage2; omega),
      show stage2 σ a g + (k * (4 * 2 ^ ep g) + v) - (36 * 2 ^ ep g * a + 4 * g * a) - sweepLen σ a g
        = v + 4 * 2 ^ ep g * k by rw [Nat.mul_comm k]; unfold stage2; omega,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hv, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hv, zero_add]
  rcases Nat.lt_or_ge v (4 * 2 ^ ep g) with h | h
  · exact key k v h
  · obtain rfl : v = 4 * 2 ^ ep g := by omega
    have := key (k + 1) 0 (by positivity)
    rw [add_zero, Nat.succ_mul] at this
    rw [this, zwalk_zero, zwalk_end]; simp

/-- The excursion. -/
theorem phasePos_sweep {v : ℕ} (hv : v ≤ sweepLen σ a g) :
    phasePos σ a c g (36 * 2 ^ ep g * a + 4 * g * a + v) = outBack (sweep σ a (ep g)) v := by
  rcases Nat.lt_or_ge v (sweepLen σ a g) with h | h
  · unfold phasePos
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only
    rw [Nat.add_sub_cancel_left, ite_eq_left h]
  · obtain rfl : v = sweepLen σ a g := by omega
    have := phasePos_block (σ := σ) (a := a) (c := c) hg 0 (Nat.zero_le (4 * 2 ^ ep g))
    rw [zwalk_zero, ite_self, zero_mul, add_zero, add_zero] at this
    rw [show 36 * 2 ^ ep g * a + 4 * g * a + sweepLen σ a g = stage2 σ a g from rfl, this]
    rcases sweepLen_cases σ a g with h | h <;> rw [h]
    · rw [outBack_end]
    · rw [outBack_zero]

/-- Stage 1. -/
theorem phasePos_walk {v : ℕ} (hv : v ≤ 4 * g * a) :
    phasePos σ a c g (36 * 2 ^ ep g * a + v) = zwalk (g * a) v := by
  rcases Nat.lt_or_ge v (4 * g * a) with h | h
  · unfold phasePos
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · obtain rfl : v = 4 * g * a := by omega
    have := phasePos_sweep (σ := σ) (a := a) (c := c) hg (Nat.zero_le _)
    rw [add_zero, outBack_zero] at this
    rw [this, mul_assoc, zwalk_end]

end Phase

/-- A phase ends at the start node. -/
theorem phasePos_end (σ a c g : ℕ) : phasePos σ a c g (phaseLen σ a g) = 0 := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · unfold phasePos phaseLen; rw [ite_eq_left rfl, ite_eq_left rfl, outBack_end]
  · have := phasePos_block (σ := σ) (a := a) (c := c) hg (9 * a) (Nat.zero_le (4 * 2 ^ ep g))
    rw [add_zero, zwalk_zero, ite_self] at this
    rw [phaseLen_eq σ a hg, this]

/-- A phase starts at the start node. -/
theorem phasePos_start {a : ℕ} (σ c g : ℕ) (ha : 1 ≤ a) : phasePos σ a c g 0 = 0 := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · unfold phasePos; rw [ite_eq_left rfl, outBack_zero]
  · exact phasePos_rest hg (Nat.zero_le _) ha

/-- One step inside a phase. -/
theorem phasePos_step {a : ℕ} (σ c g w : ℕ) (ha : 1 ≤ a) :
    |phasePos σ a c g (w + 1) - phasePos σ a c g w| ≤ 1 := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · unfold phasePos; rw [ite_eq_left rfl, ite_eq_left rfl]; exact outBack_step _ _
  rcases Nat.lt_or_ge w (36 * 2 ^ ep g * a) with h1 | h1
  · rw [phasePos_rest hg (by omega) ha, phasePos_rest hg h1.le ha]; simp
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h1
  rcases Nat.lt_or_ge v (4 * g * a) with h2 | h2
  · rw [add_assoc, phasePos_walk hg (by omega), phasePos_walk hg h2.le]
    exact abs_le.2 (zwalk_step _ _)
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h2
  rw [← add_assoc]
  rcases Nat.lt_or_ge v (sweepLen σ a g) with h3 | h3
  · rw [add_assoc _ v 1, phasePos_sweep hg (by omega), phasePos_sweep hg h3.le]
    exact outBack_step _ _
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h3
  have hB : 0 < 4 * 2 ^ ep g := by positivity
  have e : 36 * 2 ^ ep g * a + 4 * g * a + (sweepLen σ a g + v) =
      stage2 σ a g + (v / (4 * 2 ^ ep g) * (4 * 2 ^ ep g) + v % (4 * 2 ^ ep g)) := by
    rw [Nat.div_add_mod']; unfold stage2; omega
  have hm := Nat.mod_lt v hB
  rw [e, add_assoc, add_assoc, phasePos_block hg _ hm, phasePos_block hg _ hm.le]
  split_ifs
  · exact abs_le.2 (zwalk_step _ _)
  · simp

/-- Before the end of Stage 1 the colour is not used. -/
theorem phasePos_congr {σ a g w : ℕ} (c c' : ℕ) (h : g = 0 ∨ w < 36 * 2 ^ ep g * a + 4 * g * a) :
    phasePos σ a c' g w = phasePos σ a c g w := by
  unfold phasePos
  rcases h with h | h
  · rw [ite_eq_left h, ite_eq_left h]
  · split_ifs <;> rfl

/-! ## 3. The run -/

section Run

variable {a : ℕ} (σ : ℕ) (c : ℕ → ℕ) (ha : 1 ≤ a)
include ha

theorem phaseLen_pos {g : ℕ} (hg : 1 ≤ g) : 1 ≤ phaseLen σ a g := by
  rw [phaseLen_eq σ a hg]
  have : 0 < 9 * a * (4 * 2 ^ ep g) := by positivity
  omega

omit ha in
theorem phaseStart_mono : Monotone (phaseStart σ a) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

theorem le_phaseStart (g : ℕ) : g ≤ phaseStart σ a g + 1 := by
  induction g with
  | zero => omega
  | succ g ih =>
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · omega
    · have := phaseLen_pos σ ha hg
      show g + 1 ≤ phaseStart σ a g + phaseLen σ a g + 1
      omega

theorem phaseIdx_eq {g w : ℕ} (hw : w < phaseLen σ a g) : phaseIdx σ a (phaseStart σ a g + w) = g := by
  unfold phaseIdx
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by have := le_phaseStart σ ha g; omega, fun _ => Nat.le_add_right _ _, fun n hn _ h => ?_⟩
  have h1 : phaseStart σ a g + phaseLen σ a g ≤ phaseStart σ a n := phaseStart_mono σ hn
  omega

/-- The position in phase `g`. -/
theorem sched_at {g w : ℕ} (hw : w ≤ phaseLen σ a g) :
    schedPos σ a c (phaseStart σ a g + w) = phasePos σ a (c g) g w := by
  rcases Nat.lt_or_ge w (phaseLen σ a g) with h | h
  · unfold schedPos; rw [phaseIdx_eq σ ha h, Nat.add_sub_cancel_left]
  · obtain rfl : w = phaseLen σ a g := by omega
    rw [phasePos_end]
    have h0 := phaseLen_pos σ ha (Nat.le_add_left 1 g)
    have := phaseIdx_eq σ ha (g := g + 1) (w := 0) h0
    rw [add_zero] at this
    show schedPos σ a c (phaseStart σ a (g + 1)) = 0
    unfold schedPos
    rw [this, Nat.sub_self, phasePos_start _ _ _ ha]

/-- Every round lies in a phase. -/
theorem exists_phase (t : ℕ) : ∃ g w, w < phaseLen σ a g ∧ t = phaseStart σ a g + w := by
  induction t with
  | zero =>
    rcases Nat.eq_zero_or_pos (phaseLen σ a 0) with h | h
    · exact ⟨1, 0, phaseLen_pos σ ha le_rfl, by show 0 = 0 + phaseLen σ a 0 + 0; omega⟩
    · exact ⟨0, 0, h, rfl⟩
  | succ t ih =>
    obtain ⟨g, w, hw, rfl⟩ := ih
    rcases Nat.lt_or_ge (w + 1) (phaseLen σ a g) with h | h
    · exact ⟨g, w + 1, h, by omega⟩
    · exact ⟨g + 1, 0, phaseLen_pos σ ha (Nat.le_add_left 1 g), by
        show _ = phaseStart σ a g + phaseLen σ a g + 0; omega⟩

/-- The agent starts at its start node. -/
theorem sched_zero : schedPos σ a c 0 = 0 := by
  have := sched_at σ c ha (g := 0) (Nat.zero_le _)
  rwa [phasePos_start _ _ _ ha] at this

/-- At most one edge per round. -/
theorem sched_step (t : ℕ) : |schedPos σ a c (t + 1) - schedPos σ a c t| ≤ 1 := by
  obtain ⟨g, w, hw, rfl⟩ := exists_phase σ ha t
  rw [add_assoc, sched_at σ c ha hw, sched_at σ c ha hw.le]
  exact phasePos_step _ _ _ _ ha

/-- **The schedule is online**: the position in round `t + 1` depends on the colour of phase `g` only
if the agent has visited all nodes within distance `g a` by round `t`. -/
theorem sched_online (c' : ℕ → ℕ) (t : ℕ)
    (h : ∀ g, 1 ≤ g → (∀ z : ℤ, |z| ≤ (g * a : ℕ) → ∃ s ≤ t, schedPos σ a c s = z) → c' g = c g) :
    schedPos σ a c' (t + 1) = schedPos σ a c (t + 1) := by
  obtain ⟨g, w, hw, ht⟩ := exists_phase σ ha (t + 1)
  rw [ht, sched_at σ c ha hw.le, sched_at σ c' ha hw.le]
  by_cases hc : g = 0 ∨ w < 36 * 2 ^ ep g * a + 4 * g * a
  · exact phasePos_congr _ _ hc
  · obtain ⟨hg, hw'⟩ := not_or.1 hc
    have hg : 1 ≤ g := by omega
    have hga : 1 ≤ g * a := Nat.mul_pos hg ha
    have h4 : 4 * g * a = 4 * (g * a) := by ring
    rw [h g hg fun z hz => ?_]
    obtain ⟨v, hv, hz⟩ := zwalk_cover (g * a) z hz
    refine ⟨phaseStart σ a g + (36 * 2 ^ ep g * a + v), by omega, ?_⟩
    rw [sched_at σ c ha (by omega), phasePos_walk hg (by omega), hz]

/-- **Stage 0**: the agent rests at its start node. -/
theorem sched_rest {g u : ℕ} (hg : 1 ≤ g) (hu : u ≤ 36 * 2 ^ ep g * a) :
    schedPos σ a c (phaseStart σ a g + u) = 0 := by
  rw [sched_at σ c ha, phasePos_rest hg hu ha]
  unfold phaseLen; rw [ite_eq_right (by omega)]
  have : 36 * 2 ^ ep g * a ≤ 72 * 2 ^ ep g * a := by gcongr; omega
  omega

/-- **Stage 1** visits all nodes within distance `g a`. -/
theorem sched_walk {g : ℕ} (hg : 1 ≤ g) {z : ℤ} (hz : |z| ≤ (g * a : ℕ)) :
    ∃ v ≤ 3 * (g * a), schedPos σ a c (phaseStart σ a g + (36 * 2 ^ ep g * a + v)) = z := by
  obtain ⟨v, hv, hz⟩ := zwalk_cover (g * a) z hz
  have h4 : 4 * g * a = 4 * (g * a) := by ring
  refine ⟨v, hv, ?_⟩
  rw [sched_at σ c ha, phasePos_walk hg (by omega), hz]
  rw [phaseLen_eq σ a hg]; unfold stage2; omega

/-- **Stage 2**, block `k < 9 a`. -/
theorem sched_block {g : ℕ} (hg : 1 ≤ g) {k v : ℕ} (hk : k < 9 * a) (hv : v ≤ 4 * 2 ^ ep g) :
    schedPos σ a c (phaseStart σ a g + (stage2 σ a g + (k * (4 * 2 ^ ep g) + v))) =
      if searches (c g) (k % 9) then zwalk (2 ^ ep g) v else 0 := by
  rw [sched_at σ c ha, phasePos_block hg k hv]
  rw [phaseLen_eq σ a hg]
  have : (k + 1) * (4 * 2 ^ ep g) ≤ 9 * a * (4 * 2 ^ ep g) := Nat.mul_le_mul_right _ hk
  rw [Nat.succ_mul] at this
  omega

/-- The last block of a phase is a search. -/
theorem sched_tail {g : ℕ} (hg : 1 ≤ g) {z : ℤ} (hz : |z| ≤ (2 ^ ep g : ℕ)) :
    ∃ s, phaseStart σ a (g + 1) ≤ s + 4 * 2 ^ ep g ∧ s ≤ phaseStart σ a (g + 1) ∧
      schedPos σ a c s = z := by
  obtain ⟨v, hv, hz⟩ := zwalk_cover (2 ^ ep g) z hz
  have h := sched_block σ c ha hg (k := 9 * a - 1) (v := v) (by omega) (by omega)
  rw [show (9 * a - 1) % 9 = 8 by omega] at h
  have hB : (9 * a - 1) * (4 * 2 ^ ep g) + 4 * 2 ^ ep g = 9 * a * (4 * 2 ^ ep g) := by
    rw [← Nat.succ_mul]; congr 1; omega
  have hs : phaseStart σ a (g + 1) = phaseStart σ a g + phaseLen σ a g := rfl
  rw [phaseLen_eq σ a hg] at hs
  exact ⟨_, by rw [hs]; omega, by rw [hs]; omega, h.trans (by simpa [searches] using hz)⟩

/-! ## 4. The rounds in which phases start -/

omit ha in
theorem ep_eq {M g : ℕ} (h1 : 2 ^ M ≤ g) (h2 : g < 2 ^ (M + 1)) : ep g = M + 1 := by
  unfold ep; rw [Nat.log_eq_of_pow_le_of_lt_pow h1 h2]

omit ha in
theorem phaseLen_epoch {M k : ℕ} (hk : k < 2 ^ M) :
    phaseLen σ a (2 ^ M + k) = 144 * 2 ^ M * a + 4 * (2 ^ M + k) * a +
      if k = 0 then 24 * σ * a * 4 ^ M else 0 := by
  have h0 : 0 < 2 ^ M := by positivity
  have he : ep (2 ^ M + k) = M + 1 := ep_eq (by omega) (by rw [pow_succ]; omega)
  have hl : Nat.log 2 (2 ^ M + k) = M := by unfold ep at he; omega
  unfold phaseLen sweepLen sweep
  rw [ite_eq_right (by omega), he, hl]
  by_cases hk0 : k = 0
  · rw [ite_eq_left (by omega), ite_eq_left hk0, pow_succ, pow_succ]; ring
  · rw [ite_eq_right (by omega), ite_eq_right hk0, pow_succ]; ring

omit ha in
theorem phaseStart_epoch (M : ℕ) : ∀ k, 1 ≤ k → k ≤ 2 ^ M →
    (phaseStart σ a (2 ^ M + k) : ℤ) = phaseStart σ a (2 ^ M) + 24 * σ * a * 4 ^ M +
      144 * 2 ^ M * a * k + 4 * a * 2 ^ M * k + 2 * a * k * (k - 1)
  | 0, h, _ => absurd h (by omega)
  | 1, _, h => by
    have := phaseLen_epoch (a := a) σ (M := M) (k := 0) (by omega)
    rw [ite_eq_left rfl, add_zero] at this
    show ((phaseStart σ a (2 ^ M) + phaseLen σ a (2 ^ M) : ℕ) : ℤ) = _
    rw [this]; push_cast; ring
  | k + 2, _, h => by
    have := phaseLen_epoch (a := a) σ (M := M) (k := k + 1) (by omega)
    rw [ite_eq_right (by omega)] at this
    show ((phaseStart σ a (2 ^ M + (k + 1)) + phaseLen σ a (2 ^ M + (k + 1)) : ℕ) : ℤ) = _
    rw [Nat.cast_add, phaseStart_epoch M (k + 1) (by omega) (by omega), this]; push_cast; ring

omit ha in
/-- Epoch `M + 1` starts in round `a ((50 + 8 σ) 4^M - 2·2^M - 48 - 2 σ)`. -/
theorem phaseStart_two_pow (M : ℕ) : (phaseStart σ a (2 ^ M) : ℤ) =
    a * ((50 + 8 * σ) * (2 ^ M) ^ 2 - 2 * 2 ^ M - 48 - 2 * σ) := by
  induction M with
  | zero =>
    show ((0 + phaseLen σ a 0 : ℕ) : ℤ) = _
    unfold phaseLen sweep; rw [ite_eq_left rfl]; push_cast; ring
  | succ M ih =>
    have h := phaseStart_epoch (a := a) σ M (2 ^ M) (by exact Nat.one_le_two_pow) le_rfl
    rw [show 2 ^ (M + 1) = 2 ^ M + 2 ^ M by rw [pow_succ]; omega, h, ih,
      show (4 : ℤ) ^ M = (2 ^ M) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    push_cast; ring

/-- In the ring form the agent goes to distance `m` in `O(m)` rounds. -/
theorem sched_explore (c : ℕ → ℕ) (m : ℕ) : ∃ t ≤ 80 * m + 80, (m : ℤ) ≤ |schedPos 1 a c t| := by
  by_cases h0 : m ≤ 3 * a
  · refine ⟨m, by omega, ?_⟩
    have hl : phaseLen 1 a 0 = 6 * a := by unfold phaseLen sweep; simp; ring
    have := sched_at 1 c ha (g := 0) (w := m) (by omega)
    rw [show phaseStart 1 a 0 + m = m from Nat.zero_add m] at this
    rw [this]; unfold phasePos outBack sweep
    rw [ite_eq_left rfl]; refine le_trans ?_ (le_abs_self _); push_cast; omega
  -- the first epoch `M + 1` whose excursion is long enough
  have hex : ∃ M, m ≤ 3 * a * 4 ^ (M + 1) := ⟨m, by
    have h1 : m < 4 ^ m := Nat.lt_pow_self (by omega)
    have h2 : 4 ^ m ≤ 4 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith⟩
  classical
  obtain ⟨M, hM, hmin⟩ : ∃ M, m ≤ 3 * a * 4 ^ (M + 1) ∧ 3 * a * 4 ^ M < m := by
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]; omega
    · have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
      omega
  have hq : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have he : ep (2 ^ M) = M + 1 := ep_eq le_rfl (by rw [pow_succ]; omega)
  have hl : Nat.log 2 (2 ^ M) = M := by unfold ep at he; omega
  have hsw : sweepLen 1 a (2 ^ M) = 2 * (3 * a * 4 ^ (M + 1)) := by
    unfold sweepLen sweep; rw [hl, ite_eq_left rfl, he]
  refine ⟨phaseStart 1 a (2 ^ M) + (36 * 2 ^ ep (2 ^ M) * a + 4 * 2 ^ M * a + m), ?_, ?_⟩
  · have h1 := phaseStart_two_pow (a := a) 1 M
    have h4 : 4 ^ M = (2 ^ M) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [he, pow_succ]
    rw [h4] at hmin
    zify at hmin hq ha ⊢
    rw [h1]
    push_cast
    generalize (2 : ℤ) ^ M = q at *
    have h5 : (a : ℤ) * q ≤ a * q ^ 2 := by nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ a) (by nlinarith : (0:ℤ) ≤ q ^ 2 - q)]
    nlinarith
  · rw [sched_at 1 c ha, phasePos_sweep hq (by omega)]
    · unfold outBack sweep
      refine le_trans ?_ (le_abs_self _)
      rw [he]
      have : 3 * 1 * a * 4 ^ (M + 1) = 3 * a * 4 ^ (M + 1) := by ring
      rw [this]; push_cast; omega
    · rw [phaseLen_eq 1 a hq]; unfold stage2; omega

/-! ## 5. The search lemma -/

omit ha in
/-- In a period of nine blocks a search starts within four blocks. -/
theorem searches_soon (c r : ℕ) (hr : r < 9) : ∃ i, r ≤ i ∧ i ≤ r + 4 ∧ i < 9 ∧ searches c i = true := by
  unfold searches
  generalize c.testBit 1 = x
  generalize c.testBit 0 = y
  revert hr; revert r x y
  have : ∀ r < 9, ∀ x y : Bool, ∃ i < 9, r ≤ i ∧ i ≤ r + 4 ∧
      (if i < 4 then x == decide (i < 2) else if i < 8 then y == decide (i < 6) else true) = true := by
    decide
  intro r x y hr
  obtain ⟨i, h1, h2, h3, h4⟩ := this r hr x y
  exact ⟨i, h2, h3, h1, h4⟩

/-- **[Miller2025Fast] Lemma 5.12** (epoch `j = M + 1`, `44 a 2^j` rounds): from every round `u` of epoch
`M + 1` after Stage 1 and the excursion of its first phase, and at least one block before its end, the
agent visits all nodes within distance `2^M` in the next `88 a 2^M` rounds. -/
theorem sched_search {M u : ℕ} {z : ℤ} (hz : |z| ≤ (2 ^ M : ℕ))
    (h1 : phaseStart σ a (2 ^ M) + 76 * a * 2 ^ M + 24 * σ * a * 4 ^ M ≤ u)
    (h2 : u + 8 * 2 ^ M ≤ phaseStart σ a (2 ^ (M + 1))) :
    ∃ s, u ≤ s ∧ s ≤ u + 88 * a * 2 ^ M ∧ schedPos σ a c s = z := by
  obtain ⟨g, w, hw, rfl⟩ := exists_phase σ ha u
  have hq : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have hq2 : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [pow_succ]; ring
  have hg1 : 2 ^ M ≤ g := by
    by_contra hlt
    have h : phaseStart σ a g + phaseLen σ a g ≤ phaseStart σ a (2 ^ M) :=
      phaseStart_mono σ (show g + 1 ≤ 2 ^ M by omega)
    omega
  have hg2 : g < 2 ^ (M + 1) := by
    by_contra hge
    have := phaseStart_mono (a := a) σ (show 2 ^ (M + 1) ≤ g by omega)
    omega
  have he := ep_eq hg1 hg2
  have hg : 1 ≤ g := by omega
  have hlen := phaseLen_eq σ a hg
  have hst : stage2 σ a g = 36 * 2 ^ ep g * a + 4 * g * a + sweepLen σ a g := rfl
  have hsw : g ≠ 2 ^ M → sweepLen σ a g = 0 := fun h => by
    unfold sweepLen; rw [ite_eq_right]; unfold ep at he; rw [show Nat.log 2 g = M by omega]; exact h
  have hsw' : g = 2 ^ M → stage2 σ a g ≤ 76 * a * 2 ^ M + 24 * σ * a * 4 ^ M := fun h => by
    have h3 := phaseLen_epoch (a := a) σ (M := M) (k := 0) (by omega)
    rw [ite_eq_left rfl, add_zero, ← h, hlen, he, hq2, h] at h3
    rw [h]; nlinarith
  rw [he, hq2] at hlen hst
  have hga : g * a ≤ 2 * (2 ^ M * a) := by
    rw [← mul_assoc, ← hq2]; exact Nat.mul_le_mul_right _ hg2.le
  have hqa : 2 ^ M ≤ 2 ^ M * a := Nat.le_mul_of_pos_right _ ha
  have e1 : 36 * (2 * 2 ^ M) * a = 72 * (2 ^ M * a) := by ring
  have e2 : 4 * g * a = 4 * (g * a) := by ring
  have e3 : 88 * a * 2 ^ M = 88 * (2 ^ M * a) := by ring
  rw [e1, e2] at hst
  rw [e3]
  have hzw : ∀ g', 2 ^ M ≤ g' → |z| ≤ (g' * a : ℕ) := fun g' h => hz.trans (by
    exact_mod_cast h.trans (Nat.le_mul_of_pos_right _ ha))
  have hzb : |z| ≤ (2 ^ ep g : ℕ) := hz.trans (by rw [he, hq2]; exact_mod_cast (by omega))
  -- a search in block `k` of this phase
  have hblock : ∀ k < 9 * a, searches (c g) (k % 9) = true → ∃ v ≤ 6 * 2 ^ M,
      schedPos σ a c (phaseStart σ a g + (stage2 σ a g + (k * (8 * 2 ^ M) + v))) = z := by
    intro k hk hs
    obtain ⟨v, hv, hz⟩ := zwalk_cover (2 ^ ep g) z hzb
    have := sched_block σ c ha hg hk (v := v) (by omega)
    rw [ite_eq_left hs, hz, he, hq2, show 4 * (2 * 2 ^ M) = 8 * 2 ^ M by ring] at this
    rw [he, hq2] at hv
    exact ⟨v, by omega, this⟩
  by_cases hc1 : w ≤ 72 * (2 ^ M * a)
  · -- Stage 0
    obtain ⟨v, hv, hs⟩ := sched_walk σ c ha hg (hzw g hg1)
    rw [he, hq2, e1] at hs
    exact ⟨_, by omega, by omega, hs⟩
  by_cases hc2 : w < stage2 σ a g
  · -- Stage 1
    have h0 : g ≠ 2 ^ M := fun h => by
      have h3 := hsw' h
      have h4 : phaseStart σ a g = phaseStart σ a (2 ^ M) := by rw [h]
      omega
    rw [hsw h0] at hst
    obtain ⟨k, -, hk, -, hs⟩ := searches_soon (c g) 0 (by omega)
    obtain ⟨v, hv, hs⟩ := hblock k (by omega) (by rwa [Nat.mod_eq_of_lt (by omega)])
    have : k * (8 * 2 ^ M) ≤ 4 * (8 * 2 ^ M) := Nat.mul_le_mul_right _ (by omega)
    exact ⟨_, by omega, by omega, hs⟩
  -- Stage 2
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.1 hc2)
  have hB : 0 < 8 * 2 ^ M := by omega
  have hdm := Nat.div_add_mod' w (8 * 2 ^ M)
  have hml := Nat.mod_lt w hB
  set k := w / (8 * 2 ^ M) with hk
  have hk9 : k < 9 * a := by
    rw [hk, Nat.div_lt_iff_lt_mul hB]
    rw [show 4 * (2 * 2 ^ M) = 8 * 2 ^ M by ring] at hlen
    omega
  by_cases hlast : k + 1 < 9 * a
  · obtain ⟨i, hi1, hi2, hi3, hs⟩ := searches_soon (c g) ((k + 1) % 9) (Nat.mod_lt _ (by omega))
    obtain ⟨n, hn⟩ : ∃ n, n = k + 1 + (i - (k + 1) % 9) := ⟨_, rfl⟩
    obtain ⟨v, hv, hs⟩ := hblock n (by omega) (by rwa [show n % 9 = i by omega])
    have h3 : n * (8 * 2 ^ M) ≤ (k + 5) * (8 * 2 ^ M) := Nat.mul_le_mul_right _ (by omega)
    have h4 : (k + 1) * (8 * 2 ^ M) ≤ n * (8 * 2 ^ M) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at h3 h4
    exact ⟨_, by omega, by omega, hs⟩
  by_cases hr : w % (8 * 2 ^ M) = 0
  · -- exactly at the start of the last block
    obtain ⟨v, hv, hs⟩ := hblock k hk9 (by rw [show k % 9 = 8 by omega]; simp [searches])
    exact ⟨_, by omega, by omega, hs⟩
  · -- the last block: Stage 1 of the next phase
    have hk' : (k + 1) * (8 * 2 ^ M) = 9 * a * (4 * (2 * 2 ^ M)) := by
      rw [show k + 1 = 9 * a by omega]; ring
    rw [Nat.add_mul, one_mul] at hk'
    have hnext : phaseStart σ a (g + 1) = phaseStart σ a g + phaseLen σ a g := rfl
    have hg3 : g + 1 < 2 ^ (M + 1) := by
      rcases Nat.lt_or_ge (g + 1) (2 ^ (M + 1)) with h | h
      · exact h
      · rw [show 2 ^ (M + 1) = g + 1 by omega] at h2
        omega
    obtain ⟨v, hv, hs⟩ := sched_walk σ c ha (g := g + 1) (by omega) (hzw (g + 1) (by omega))
    rw [ep_eq (by omega) hg3, hq2, e1] at hs
    have hga' : (g + 1) * a ≤ 2 * (2 ^ M * a) := by
      rw [← mul_assoc, ← hq2]; exact Nat.mul_le_mul_right _ hg3.le
    exact ⟨_, by omega, by omega, hs⟩

end Run

end MobilityMatters.Survey.Rendezvous.NodeLabels.ArvNoD
