module

public import MobilityMatters.Papers.RendezvousModel
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
# Deterministic Rendezvous in Graphs (Dessmark, Fraigniaud, Kowalski and Pelc, 2006)

Anders Dessmark, Pierre Fraigniaud, Dariusz R. Kowalski and Andrzej Pelc, *Deterministic
Rendezvous in Graphs*, Algorithmica 46:69–96, 2006 (DOI 10.1007/s00453-006-0074-2).  The PDF is
`papers/Dessmark2006Deterministic.pdf`.

## The model

The model is the paper's §1.1, formalised in `RendezvousModel.lean`: two agents with distinct
labels (integers larger than `1`), each knowing only its own label; an anonymous connected
graph whose port numbering (with no coherence) is chosen by the adversary; synchronous steps,
in each of which an agent stays or crosses one edge; an agent sees the degree of its node and
the port by which it entered; agents meet only at a node (crossing on an edge is not noticed);
the adversary chooses the start nodes and the startup times, an agent does not exist before
its startup; the **cost** is the number of steps from the startup of the later agent until
rendezvous, in the worst case over the adversary's choices.

## What is formalised

1. **Theorem 2.3, the `Ω(log l)` part, on the two-node graph** (p. 74–75), with the paper's
   proof: for every algorithm and every `m ≥ 1` there are two distinct labels of `m + 1` bits
   (so `⌊log₂ l⌋ = m`) for which, with simultaneous startup at the two ends of `K₂`, the agents
   do not meet within `m − 1` steps (`theorem2_3_log`, `theorem2_3_log_cost`).  The proof:
   on `K₂` the run of an agent is determined by its move/stay sequence, which is a function of
   its label (`k2_pos`); there are `2^m` labels of `m + 1` bits and only `2^(m−1)` sequences of
   length `m − 1`, so two labels share one (pigeonhole); two agents with the same sequence at
   the two ends of the edge are never on the same node (`same_moves_no_meet`).
2. **Procedure Extend-Labels and Theorem 2.1** (p. 73–74), with the paper's four cases: on
   `K₂`, with arbitrary startup, Extend-Labels achieves rendezvous within `2⌊log l⌋ + 6` steps
   (`theorem2_1`).  This is the witness that the lower bound of item 1 is not vacuous: on `K₂`
   the optimal cost lies between `⌊log₂ l⌋` and `2⌊log₂ l⌋ + 6` (`k2_optimal_cost`).
3. **Proposition 3.1, the `Ω(n)` part** (p. 77–78), with the paper's argument: on the
   `n`-node ring with arbitrary startup, for every algorithm and every two distinct labels,
   either the algorithm fails on the instance with antipodal starts and simultaneous startup,
   or for every distance `D' ≤ n/2` there is an instance with start nodes at distance `D'`
   whose cost exceeds every `t` with `4t + 2D' < ⌊n/2⌋` (`prop3_1_linear`); in particular
   every algorithm has an instance of cost `≥ (⌊n/2⌋ − 2)/4` on the ring
   (`prop3_1_linear_cost`).  The bound holds for algorithms that know `n` (and even both
   labels), as the paper notes.
4. **Non-vacuity of item 3**: for each pair of labels, the program "the agent with label `L₁`
   waits, the other one walks clockwise" achieves rendezvous within `n − 1` steps on every
   instance on the oriented ring with these labels (`waitOrWalk_meets`), and it meets in the
   antipodal instance (`waitOrWalk_antipodal`), so the second alternative of
   `prop3_1_linear` is the one that occurs.  This witness is for the *fixed* pair of labels
   (the lower bound is per pair of labels, so this is the right quantifier); the paper's
   universal ring algorithms (Theorems 3.2 and 3.3) are not formalised.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| §1.1 model (synchrony, startup, adversary, cost, labels, local knowledge) | `RendezvousModel.Algo`, `solo`, `Instance`, `Admissible`, `posAt`, `MeetsAt`, `MeetsWithin` | DEFINED |
| `K₂`, the oriented ring | `RendezvousModel.k2`, `RendezvousModel.ring` (connected: `k2_connected`, `ring_connected`) | DEFINED |
| Procedure Extend-Labels (p. 73) | `elBit`, `extendLabels` | DEFINED (checked against Fig. 1: `elBit_fig1`) |
| Theorem 2.1 (p. 73): Extend-Labels meets on `K₂` within `2⌊log l⌋ + 6` steps, arbitrary startup | `theorem2_1` | PROVED |
| Theorem 2.1, the four cases of the proof | `exists_diff` (cases 1–4), `k2_meet_of_diff` | PROVED |
| Theorem 2.2 (p. 74): `O(n + log l)` on trees | — | NOT STATED (tree exploration and the central node/edge not formalised) |
| Theorem 2.3 (p. 74), `Ω(log l)` part, on the two-node graph, simultaneous startup | `theorem2_3_log`, `theorem2_3_log_cost` | PROVED |
| Theorem 2.3, `Ω(n)` part (two stars) | — | NOT STATED |
| optimality of Extend-Labels on `K₂` ("this also proves that Procedure Extend-Label is optimal for the two-node graph", p. 75) | `k2_optimal_cost` | PROVED (up to the constant factor 2) |
| Lemmas 3.1, 3.2, Theorem 3.1 (`Θ(D log l)`, ring, simultaneous) | — | NOT STATED |
| Proposition 3.1 (p. 78), `Ω(n)` part, ring, arbitrary startup | `prop3_1_linear`, `prop3_1_linear_cost` | PROVED |
| Proposition 3.1, `Ω(D log l)` part | — | NOT STATED (it is Theorem 3.1's lower bound) |
| non-vacuity of the `Ω(n)` bound (per pair of labels) | `waitOrWalk_meets`, `waitOrWalk_antipodal` | PROVED |
| Theorems 3.2, 3.3 (ring upper bounds) | — | NOT STATED |
| Lemma 4.1–4.11, Theorems 4.1–4.3 (arbitrary graphs) | — | NOT STATED |
| Theorem 4.4 (p. 94): `Ω(n²)` in some graphs | — | NOT STATED |

## Remarks on the paper (checked against the PDF, rendered pages 73, 75, 77, 78)

* `pdftotext` drops the floor and ceiling symbols; the rendered page 73 reads
  `2⌊log L⌋ + 4` and `bit ⌈(i − 2)/2⌉`, consistent with Fig. 1 (period 8 for the label `101`).
* Proposition 3.1's argument says that "each of the agents must at some point travel at
  distance at least `n/4` from its starting node, unless he meets the other agent before".
  The formal proof uses this in the form it needs: at the meeting in the antipodal
  simultaneous run, *one* of the agents is at distance at least `⌊n/2⌋/2` from its start
  (triangle inequality), and the adversary makes *that* agent the earlier one.  This is not an
  error of the paper (the adversary chooses which agent starts first), only a precision.
* The ring of Proposition 3.1 is the oriented ring (the adversary's choice of ports), and the
  constant is explicit: no meeting within `t` steps when `4t + 2D' < ⌊n/2⌋`.
-/

set_option linter.unusedSectionVars false

namespace MobilityMatters.Papers.Dessmark2006Deterministic

open MobilityMatters.Papers.RendezvousModel

variable {Mem : Type}

/-! ## Agents on `K₂` -/

/-- On `K₂`, two agents whose moves differ in step `j` (their own steps `σ₀ + j` and `σ₁ + j`,
`j` counted from the later startup) have met by time `j + 1`: on two nodes, if exactly one of
them crosses the edge, the two agents either were together before the step or are together
after it. -/
theorem k2_meet_of_diff (A : Algo Mem) (I : Instance (ZMod 2) 1) (hG : I.G = k2) (j : ℕ)
    (hj : k2Move A (I.label 0) (I.later - I.wake 0 + j) ≠
      k2Move A (I.label 1) (I.later - I.wake 1 + j)) :
    MeetsWithin A I (j + 1) := by
  have hpos : ∀ i t, posAt A I i (I.later + t) =
      I.start i + ∑ k ∈ Finset.range (I.later - I.wake i + t), k2Move A (I.label i) k := by
    intro i t
    unfold posAt
    rw [later_add_sub, hG, k2_pos]
  have hstep : ∀ i, posAt A I i (I.later + (j + 1)) =
      posAt A I i (I.later + j) + k2Move A (I.label i) (I.later - I.wake i + j) := by
    intro i
    rw [hpos, hpos, ← add_assoc (I.later - I.wake i) j 1, Finset.sum_range_succ, add_assoc]
  by_cases h0 : MeetsAt A I j
  · exact ⟨j, by omega, h0⟩
  · refine ⟨j + 1, le_rfl, ?_⟩
    unfold MeetsAt at h0 ⊢
    rw [hstep 0, hstep 1]
    generalize posAt A I 0 (I.later + j) = a at h0 ⊢
    generalize posAt A I 1 (I.later + j) = b at h0 ⊢
    generalize k2Move A (I.label 0) (I.later - I.wake 0 + j) = x at hj ⊢
    generalize k2Move A (I.label 1) (I.later - I.wake 1 + j) = y at hj ⊢
    revert a b x y; decide

/-! ## Theorem 2.3, the `Ω(log l)` part (p. 74–75) -/

/-- The instance of the proof: `K₂`, the agents at its two ends, simultaneous startup. -/
def k2Sim (L₁ L₂ : ℕ) : Instance (ZMod 2) 1 :=
  ⟨k2, ![0, 1], ![L₁, L₂], fun _ => 0⟩

theorem k2Sim_admissible {L₁ L₂ : ℕ} (hne : L₁ ≠ L₂) (h1 : 1 < L₁) (h2 : 1 < L₂) :
    Admissible (k2Sim L₁ L₂) ∧ (k2Sim L₁ L₂).Simultaneous :=
  ⟨⟨k2_connected, hne, h1, h2⟩, rfl⟩

/-- "During the first `t` steps, agents exhibit the same move/stay behavior, and hence they
cannot meet." -/
theorem same_moves_no_meet (A : Algo Mem) (L₁ L₂ t : ℕ)
    (h : ∀ j < t, k2Move A L₁ j = k2Move A L₂ j) : ¬ MeetsAt A (k2Sim L₁ L₂) t := by
  unfold MeetsAt posAt
  simp only [k2Sim, Instance.later, max_self, zero_add, Nat.sub_zero, k2_pos]
  have hs : ∑ j ∈ Finset.range t, k2Move A L₁ j = ∑ j ∈ Finset.range t, k2Move A L₂ j :=
    Finset.sum_congr rfl fun j hj => h j (Finset.mem_range.1 hj)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hs]
  intro h'
  have := add_right_cancel h'
  exact absurd this (by decide)

/-- **Theorem 2.3, the `Ω(log l)` part** ([Dessmark2006Deterministic], p. 74–75: "For any
integer `x > 2` and any rendezvous algorithm working in `t < x − 1` steps, we show two labels
`L₁` and `L₂` of length `x`, such that the algorithm fails if agents placed on both ends of the
edge have these labels").  Here `m = x − 1 = ⌊log₂ L⌋`: for every algorithm and every `m ≥ 1`
there are two distinct labels with `⌊log₂ L₁⌋ = ⌊log₂ L₂⌋ = m` (so larger than `1`) on which,
with simultaneous startup at the two ends of `K₂`, the agents are not together at any time
`t < m`. -/
theorem theorem2_3_log (A : Algo Mem) (m : ℕ) (hm : 1 ≤ m) :
    ∃ L₁ L₂, L₁ ≠ L₂ ∧ Nat.log 2 L₁ = m ∧ Nat.log 2 L₂ = m ∧ 1 < L₁ ∧ 1 < L₂ ∧
      ∀ t < m, ¬ MeetsAt A (k2Sim L₁ L₂) t := by
  -- the move/stay sequence of length `m - 1` of each label (`S_i` in the paper)
  let f : ℕ → (Fin (m - 1) → ZMod 2) := fun L j => k2Move A L j
  have hpow : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hcard : (Finset.univ : Finset (Fin (m - 1) → ZMod 2)).card <
      (Finset.Ico (2 ^ m) (2 ^ (m + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.card_Ico,
      pow_succ]
    omega
  obtain ⟨L₁, hL₁, L₂, hL₂, hne, hf⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := f)
      (fun _ _ => Finset.mem_univ _)
  rw [Finset.mem_Ico] at hL₁ hL₂
  have hlog : ∀ L, 2 ^ m ≤ L → L < 2 ^ (m + 1) → Nat.log 2 L = m :=
    fun L h1 h2 => Nat.log_eq_of_pow_le_of_lt_pow h1 h2
  have h2m : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  refine ⟨L₁, L₂, hne, hlog _ hL₁.1 hL₁.2, hlog _ hL₂.1 hL₂.2, by omega, by omega, ?_⟩
  intro t ht
  apply same_moves_no_meet
  intro j hj
  exact congrFun hf ⟨j, by omega⟩

/-- **Theorem 2.3, the `Ω(log l)` part, as a cost bound**: for every algorithm and every
`m ≥ 1` there is an admissible instance on `K₂`, with simultaneous startup and the smaller
label `l` satisfying `⌊log₂ l⌋ = m`, whose cost is at least `m = ⌊log₂ l⌋`. -/
theorem theorem2_3_log_cost (A : Algo Mem) (m : ℕ) (hm : 1 ≤ m) :
    ∃ I : Instance (ZMod 2) 1, I.G = k2 ∧ Admissible I ∧ I.Simultaneous ∧
      Nat.log 2 (min (I.label 0) (I.label 1)) = m ∧ ¬ MeetsWithin A I (m - 1) := by
  obtain ⟨L₁, L₂, hne, h1, h2, hL₁, hL₂, hno⟩ := theorem2_3_log A m hm
  refine ⟨k2Sim L₁ L₂, rfl, (k2Sim_admissible hne hL₁ hL₂).1, rfl, ?_, ?_⟩
  · show Nat.log 2 (min L₁ L₂) = m
    rcases min_choice L₁ L₂ with h | h <;> rw [h] <;> assumption
  · rintro ⟨t, ht, hmeet⟩
    exact hno t (by omega) hmeet

/-! ## Procedure Extend-Labels and Theorem 2.1 (p. 73–74) -/

/-- The length `2⌊log L⌋ + 4` of the string `L*` (the bits `10`, then every bit of `L`
written twice). -/
def period (L : ℕ) : ℕ := 2 * Nat.log 2 L + 4

/-- **Procedure Extend-Labels**: the action in the agent's step `k + 1` (`true` = move).
"In step 1 move.  In step 2 stay.  In steps `3 ≤ i ≤ 2⌊log L⌋ + 4`, move if bit `⌈(i − 2)/2⌉`
of `L` is 1, otherwise, stay.  In steps `i > 2⌊log L⌋ + 4` behave as for step
`1 + (i − 1 mod 2⌊log L⌋ + 4)`."  Bit `b` (from the left, from `1`) of `L` is
`L.testBit (⌊log L⌋ + 1 − b)`. -/
def elBit (L k : ℕ) : Bool :=
  if k % period L = 0 then true
  else if k % period L = 1 then false
  else L.testBit (Nat.log 2 L - (k % period L - 2) / 2)

/-- Fig. 1 of the paper: the extension of the label `101` is `10110011` repeated. -/
theorem elBit_fig1 :
    (List.range 18).map (elBit 5) =
      [true, false, true, true, false, false, true, true,
       true, false, true, true, false, false, true, true, true, false] := by
  decide

/-- The program of Procedure Extend-Labels: the memory is the label and the step counter. -/
def extendLabels : Algo (ℕ × ℕ) where
  init L _ := (L, 0)
  act s := if elBit s.1 s.2 then some 0 else none
  update s _ _ := (s.1, s.2 + 1)

theorem extendLabels_mem (L : ℕ) (k : ℕ) : (solo extendLabels k2 L 0 k).2 = (L, k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (soloStep extendLabels k2 (solo extendLabels k2 L 0 k)).2 = _
    generalize hs : solo extendLabels k2 L 0 k = s at ih
    obtain ⟨x, m⟩ := s
    simp only at ih
    subst ih
    unfold soloStep
    split
    · split <;> rfl
    · rfl

theorem extendLabels_move (L k : ℕ) :
    k2Move extendLabels L k = if elBit L k then 1 else 0 := by
  unfold k2Move
  rw [extendLabels_mem]
  by_cases h : elBit L k <;> simp [extendLabels, h]

theorem period_pos (L : ℕ) : 4 ≤ period L := by unfold period; omega

theorem elBit_of_mod_zero {L k : ℕ} (h : k % period L = 0) : elBit L k = true := by
  simp [elBit, h]

theorem elBit_of_mod_one {L k : ℕ} (h : k % period L = 1) : elBit L k = false := by
  simp [elBit, h]

/-- The doubled bits: in an even position `≥ 2` of `L*` and the next one the action is the
same. -/
theorem elBit_pair {L k : ℕ} (h2 : 2 ≤ k % period L) (hev : k % period L % 2 = 0) :
    elBit L (k + 1) = elBit L k := by
  have hP := period_pos L
  have hPev : period L % 2 = 0 := by unfold period; omega
  have hlt := Nat.mod_lt k (show 0 < period L by omega)
  have hsucc : (k + 1) % period L = k % period L + 1 := by
    rw [Nat.add_mod, Nat.one_mod_eq_one.2 (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  unfold elBit
  rw [hsucc]
  simp only [show k % period L + 1 ≠ 0 by omega, show k % period L + 1 ≠ 1 by omega,
    show k % period L ≠ 0 by omega, show k % period L ≠ 1 by omega, ↓reduceIte]
  congr 2
  omega

theorem elBit_add_period {L τ : ℕ} (hτ : τ % period L = 0) (j : ℕ) :
    elBit L (τ + j) = elBit L j := by
  unfold elBit
  rw [Nat.add_mod, hτ, zero_add, Nat.mod_mod]

/-- Bit `b ≤ ⌊log L⌋` of `L`, in the position `2 + 2(⌊log L⌋ − b)` of `L*`. -/
theorem elBit_testBit (L b : ℕ) (hb : b ≤ Nat.log 2 L) :
    elBit L (2 + 2 * (Nat.log 2 L - b)) = L.testBit b := by
  have hmod : (2 + 2 * (Nat.log 2 L - b)) % period L = 2 + 2 * (Nat.log 2 L - b) :=
    Nat.mod_eq_of_lt (by unfold period; omega)
  unfold elBit
  rw [hmod]
  simp only [show 2 + 2 * (Nat.log 2 L - b) ≠ 0 by omega,
    show 2 + 2 * (Nat.log 2 L - b) ≠ 1 by omega, ↓reduceIte]
  congr 1
  omega

/-- The most significant bit is `1`. -/
theorem testBit_log (L : ℕ) (hL : 1 ≤ L) : L.testBit (Nat.log 2 L) = true :=
  Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.pow_log_le_self 2 (by omega))
    (Nat.lt_pow_succ_log_self (by norm_num) L)

theorem elBit_zero (L : ℕ) : elBit L 0 = true := elBit_of_mod_zero (by simp)

theorem elBit_one (L : ℕ) : elBit L 1 = false :=
  elBit_of_mod_one (Nat.mod_eq_of_lt (by have := period_pos L; omega))

theorem elBit_two (L : ℕ) (hL : 1 ≤ L) : elBit L 2 = true := by
  have := elBit_testBit L (Nat.log 2 L) le_rfl
  rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero] at this
  rw [this, testBit_log L hL]

/-- **The four cases of the proof of Theorem 2.1.**  Agent `1` (label `L₁`) started `τ` steps
before agent `2` (label `L₂`); counted from the startup of agent `2`, their actions differ in
one of the steps `1, …, 2⌊log l⌋ + 6` (here `j + 1` with `j < 2⌊log l⌋ + 6`). -/
theorem exists_diff (L₁ L₂ τ : ℕ) (hne : L₁ ≠ L₂) (h2 : 1 ≤ L₂) :
    ∃ j < 2 * Nat.log 2 (min L₁ L₂) + 6, elBit L₁ (τ + j) ≠ elBit L₂ j := by
  have hP1 := period_pos L₁
  have hPev : period L₁ % 2 = 0 := by unfold period; omega
  have hlt := Nat.mod_lt τ (show 0 < period L₁ by omega)
  have hτmod2 : τ % period L₁ % 2 = τ % 2 := Nat.mod_mod_of_dvd τ (Nat.dvd_of_mod_eq_zero hPev)
  -- the generic step: if agent 1's two actions at `τ, τ + 1` agree, they differ from
  -- agent 2's actions `move, stay` in one of the two steps
  have two_steps : elBit L₁ (τ + 1) = elBit L₁ τ →
      ∃ j < 2 * Nat.log 2 (min L₁ L₂) + 6, elBit L₁ (τ + j) ≠ elBit L₂ j := by
    intro heq
    by_cases h0 : elBit L₁ τ = true
    · refine ⟨1, by omega, ?_⟩
      rw [heq, h0, elBit_one]; decide
    · refine ⟨0, by omega, ?_⟩
      rw [Nat.add_zero, elBit_zero]; exact h0
  rcases Nat.mod_two_eq_zero_or_one τ with hev | hodd
  · by_cases hc : τ % period L₁ = 0
    · -- Cases 3 and 4: `τ` is a multiple of the period of agent 1, so agent 1 acts as if
      -- it had started with agent 2
      suffices H : ∃ j < 2 * Nat.log 2 (min L₁ L₂) + 6, elBit L₁ j ≠ elBit L₂ j by
        obtain ⟨j, hj, hd⟩ := H
        exact ⟨j, hj, by rw [elBit_add_period hc]; exact hd⟩
      by_cases hlog : Nat.log 2 L₁ = Nat.log 2 L₂
      · -- Case 3: the labels have the same length; they differ in some bit `b`
        have hb : ∃ b, L₁.testBit b ≠ L₂.testBit b := by
          by_contra hcon
          push Not at hcon
          exact hne (Nat.eq_of_testBit_eq hcon)
        obtain ⟨b, hb⟩ := hb
        have hble : b ≤ Nat.log 2 L₁ := by
          by_contra hgt
          push Not at hgt
          apply hb
          rw [Nat.testBit_eq_false_of_lt, Nat.testBit_eq_false_of_lt]
          · calc L₂ < 2 ^ (Nat.log 2 L₂ + 1) := Nat.lt_pow_succ_log_self (by norm_num) L₂
              _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
          · calc L₁ < 2 ^ (Nat.log 2 L₁ + 1) := Nat.lt_pow_succ_log_self (by norm_num) L₁
              _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hmin : Nat.log 2 (min L₁ L₂) = Nat.log 2 L₁ := by
          rcases min_choice L₁ L₂ with h | h <;> rw [h]; exact hlog.symm
        refine ⟨2 + 2 * (Nat.log 2 L₁ - b), by rw [hmin]; omega, ?_⟩
        rw [elBit_testBit L₁ b hble, hlog, elBit_testBit L₂ b (hlog ▸ hble)]
        exact hb
      · -- Case 4: the labels have different lengths; the agent with the shorter label (the
        -- smaller one) acts differently in the steps `2⌊log l⌋ + 5, 2⌊log l⌋ + 6`, the other
        -- one acts the same in both
        have key : ∀ (Ls Lb : ℕ), Nat.log 2 Ls < Nat.log 2 Lb →
            ∃ j < period Ls + 2, elBit Ls j ≠ elBit Lb j := by
          intro Ls Lb hl
          have hs0 : elBit Ls (period Ls) = true := elBit_of_mod_zero (Nat.mod_self _)
          have hs1 : elBit Ls (period Ls + 1) = false := by
            apply elBit_of_mod_one
            rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
              Nat.one_mod_eq_one.2 (by have := period_pos Ls; omega)]
          have hm : period Ls % period Lb = period Ls :=
            Nat.mod_eq_of_lt (by unfold period; omega)
          have hb : elBit Lb (period Ls + 1) = elBit Lb (period Ls) := by
            apply elBit_pair
            · rw [hm]; have := period_pos Ls; omega
            · rw [hm]; unfold period; omega
          by_cases hd : elBit Lb (period Ls) = true
          · exact ⟨period Ls + 1, by omega, by rw [hs1, hb, hd]; decide⟩
          · exact ⟨period Ls, by omega, by rw [hs0]; exact fun h => hd h.symm⟩
        have hsmall : ∀ (Ls Lb : ℕ), Nat.log 2 Ls < Nat.log 2 Lb → min Ls Lb = Ls := by
          intro Ls Lb hl
          apply min_eq_left
          by_contra hcon; push Not at hcon
          have := Nat.log_mono_right (b := 2) hcon.le
          omega
        rcases lt_or_gt_of_ne hlog with hl | hl
        · obtain ⟨j, hj, hd⟩ := key L₁ L₂ hl
          refine ⟨j, ?_, hd⟩
          rw [hsmall L₁ L₂ hl]; unfold period at hj; omega
        · obtain ⟨j, hj, hd⟩ := key L₂ L₁ hl
          refine ⟨j, ?_, fun h => hd h.symm⟩
          rw [min_comm, hsmall L₂ L₁ hl]; unfold period at hj; omega
    · -- Case 2: `τ` even, not a multiple of the period: positions `τ, τ + 1` are a pair
      apply two_steps
      apply elBit_pair (by omega) (by omega)
  · -- Case 1: `τ` odd
    by_cases hA : elBit L₁ τ = true
    · by_cases hB : elBit L₁ (τ + 1) = false
      · -- agent 1 stays in step 2, an odd step for it, so it stays in step 3 too
        have hm1 : (τ + 1) % period L₁ = τ % period L₁ + 1 := by
          rw [Nat.add_mod, Nat.one_mod_eq_one.2 (by omega)]
          apply Nat.mod_eq_of_lt
          by_contra hcon
          push Not at hcon
          have : τ % period L₁ + 1 = period L₁ := by omega
          have h0 : (τ + 1) % period L₁ = 0 := by
            rw [Nat.add_mod, Nat.one_mod_eq_one.2 (by omega), this, Nat.mod_self]
          rw [elBit_of_mod_zero h0] at hB
          exact absurd hB (by decide)
        have hpair : elBit L₁ (τ + 1 + 1) = elBit L₁ (τ + 1) :=
          elBit_pair (by omega) (by omega)
        refine ⟨2, by omega, ?_⟩
        rw [show τ + 2 = τ + 1 + 1 by omega, hpair, hB, elBit_two L₂ h2]
        decide
      · refine ⟨1, by omega, ?_⟩
        rw [elBit_one]; exact hB
    · refine ⟨0, by omega, ?_⟩
      rw [Nat.add_zero, elBit_zero]; exact hA

theorem meetsWithin_mono {V : Type} {D : ℕ} {A : Algo Mem} {I : Instance V D} {c c' : ℕ}
    (h : MeetsWithin A I c) (hc : c ≤ c') : MeetsWithin A I c' := by
  obtain ⟨t, ht, hm⟩ := h
  exact ⟨t, by omega, hm⟩

theorem ite_bool_inj {a b : Bool}
    (h : (if a then (1 : ZMod 2) else 0) = (if b then 1 else 0)) : a = b := by
  cases a <;> cases b <;> simp_all

/-- **Theorem 2.1** ([Dessmark2006Deterministic], p. 73): "Procedure Extend-Labels performs
rendezvous on graph `K₂` in at most `2⌊log l⌋ + 6` steps", with arbitrary startup: for every
start nodes and every startup times chosen by the adversary, and any two distinct labels
(`≥ 1`; the paper's are `> 1`), the agents meet within `2⌊log₂ l⌋ + 6` steps of the startup of
the later agent, `l` the smaller label. -/
theorem theorem2_1 (I : Instance (ZMod 2) 1) (hG : I.G = k2) (hne : I.label 0 ≠ I.label 1)
    (h0 : 1 ≤ I.label 0) (h1 : 1 ≤ I.label 1) :
    MeetsWithin extendLabels I (2 * Nat.log 2 (min (I.label 0) (I.label 1)) + 6) := by
  rcases later_sub_eq_zero I with hz | hz
  · -- agent `0` is the later one; agent `1` started `τ = later - wake 1` steps earlier
    obtain ⟨j, hj, hd⟩ := exists_diff (I.label 1) (I.label 0) (I.later - I.wake 1) hne.symm h0
    refine meetsWithin_mono (k2_meet_of_diff extendLabels I hG j ?_) (by rw [min_comm]; omega)
    rw [hz, zero_add, extendLabels_move, extendLabels_move]
    exact fun h => hd (ite_bool_inj h).symm
  · obtain ⟨j, hj, hd⟩ := exists_diff (I.label 0) (I.label 1) (I.later - I.wake 0) hne h1
    refine meetsWithin_mono (k2_meet_of_diff extendLabels I hG j ?_) (by omega)
    rw [hz, zero_add, extendLabels_move, extendLabels_move]
    exact fun h => hd (ite_bool_inj h)

/-- **The optimal cost on `K₂`** ("This also proves that Procedure Extend-Label is optimal
for the two-node graph", p. 75): for every `m ≥ 1`, every algorithm has an admissible instance
on `K₂` (simultaneous startup, smaller label `l` with `⌊log₂ l⌋ = m`) of cost at least `m`,
and Extend-Labels has cost at most `2m + 6` on every admissible instance on `K₂` whose smaller
label has `⌊log₂ l⌋ = m`, whatever the startup times. -/
theorem k2_optimal_cost (m : ℕ) (hm : 1 ≤ m) :
    (∀ (Mem : Type) (A : Algo Mem), ∃ I : Instance (ZMod 2) 1, I.G = k2 ∧ Admissible I ∧
      I.Simultaneous ∧ Nat.log 2 (min (I.label 0) (I.label 1)) = m ∧
      ¬ MeetsWithin A I (m - 1)) ∧
    (∀ I : Instance (ZMod 2) 1, I.G = k2 → Admissible I →
      Nat.log 2 (min (I.label 0) (I.label 1)) = m → MeetsWithin extendLabels I (2 * m + 6)) :=
  ⟨fun _ A => theorem2_3_log_cost A m hm, fun I hG hI hl => by
    have := theorem2_1 I hG hI.2.1 (by have := hI.2.2.1; omega) (by have := hI.2.2.2; omega)
    rwa [hl] at this⟩

/-! ## Proposition 3.1, the `Ω(n)` part (p. 77–78) -/

/-- The instance with antipodal start nodes (`0` and `⌊n/2⌋`) and simultaneous startup on the
oriented `n`-ring. -/
def antipodal (n : ℕ) (hn : 3 ≤ n) (L₁ L₂ : ℕ) : Instance (ZMod n) 2 :=
  ⟨ring n hn, ![0, ((n / 2 : ℕ) : ZMod n)], ![L₁, L₂], fun _ => 0⟩

/-- The instance of the proof: the earlier agent (label `Le`) starts at `s` at time `0`; the
later agent (label `Lo`) starts at distance `D'` from `s`, at time `T`. -/
def delayed (n : ℕ) (hn : 3 ≤ n) (Le Lo : ℕ) (s : ZMod n) (D' T : ℕ) : Instance (ZMod n) 2 :=
  ⟨ring n hn, ![s, s + (D' : ZMod n)], ![Le, Lo], ![0, T]⟩

/-- The step of the proof: "Suppose that the later agent starts at the time when the earlier
agent is at distance `n/4` from its starting node `v`.  The distance `D` between the starting
node of the later agent and `v` can be any number …  Then rendezvous requires cost `Ω(n)` …,
since at the startup of the later agent the distance between agents is `Ω(n)`."  If at time
`T` the earlier agent is at distance at least `⌊n/2⌋/2` from its start `s`, and the later agent
starts at time `T` at distance `D'` from `s`, then they are not together at any time `t` (after
the later startup) with `4t + 2D' < ⌊n/2⌋`: each agent moves by at most one node per step. -/
theorem delayed_no_meet (A : Algo Mem) {n : ℕ} (hn : 3 ≤ n) (Le Lo : ℕ) (s : ZMod n)
    (D' T : ℕ) (hD' : D' ≤ n / 2) (hfar : n / 2 ≤ 2 * rdist (solo A (ring n hn) Le s T).1 s)
    (t : ℕ)
    (ht : 4 * t + 2 * D' < n / 2) : ¬ MeetsAt A (delayed n hn Le Lo s D' T) t := by
  intro hmeet
  have hlater : (delayed n hn Le Lo s D' T).later = T := by
    simp [Instance.later, delayed]
  unfold MeetsAt posAt at hmeet
  rw [hlater] at hmeet
  simp only [delayed, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.sub_zero,
    Nat.add_sub_cancel_left] at hmeet
  -- the earlier agent moved by at most `t` since time `T`
  have hE := ring_solo_dist hn A Le s T t
  -- the later agent moved by at most `t` since its startup
  have hO := ring_solo_dist hn A Lo (s + (D' : ZMod n)) 0 t
  rw [zero_add] at hO
  have hO0 : (solo A (ring n hn) Lo (s + (D' : ZMod n)) 0).1 = s + (D' : ZMod n) := rfl
  rw [hO0] at hO
  have hD : rdist (s + (D' : ZMod n)) s = D' := rdist_add_nat s D' hD'
  have key : rdist (solo A (ring n hn) Le s T).1 s ≤ t + t + D' :=
    calc rdist (solo A (ring n hn) Le s T).1 s
        ≤ rdist (solo A (ring n hn) Le s T).1 (solo A (ring n hn) Le s (T + t)).1 +
          rdist (solo A (ring n hn) Le s (T + t)).1 s := rdist_triangle _ _ _
      _ ≤ t + (rdist (solo A (ring n hn) Lo (s + (D' : ZMod n)) t).1 (s + (D' : ZMod n)) +
          rdist (s + (D' : ZMod n)) s) := by
          rw [rdist_comm] at hE
          refine Nat.add_le_add hE ?_
          rw [hmeet]
          exact rdist_triangle _ _ _
      _ ≤ t + t + D' := by rw [hD]; omega
  omega

theorem delayed_admissible {n : ℕ} (hn : 3 ≤ n) {Le Lo : ℕ} (s : ZMod n) (D' T : ℕ)
    (hne : Le ≠ Lo) (h1 : 1 < Le) (h2 : 1 < Lo) : Admissible (delayed n hn Le Lo s D' T) :=
  ⟨ring_connected hn, hne, h1, h2⟩

theorem antipodal_admissible {n : ℕ} (hn : 3 ≤ n) {L₁ L₂ : ℕ}
    (hne : L₁ ≠ L₂) (h1 : 1 < L₁) (h2 : 1 < L₂) :
    Admissible (antipodal n hn L₁ L₂) ∧ (antipodal n hn L₁ L₂).Simultaneous :=
  ⟨⟨ring_connected hn, hne, h1, h2⟩, rfl⟩

/-- **Proposition 3.1, the `Ω(n)` part** ([Dessmark2006Deterministic], p. 77–78: "`Ω(n)` is a
natural lower bound for rendezvous cost in an `n`-node ring, if startup is arbitrary, even for
bounded distance `D` between starting nodes of the agents").  For every algorithm, every two
distinct labels and every distance `D' ≤ ⌊n/2⌋`: either the algorithm never achieves
rendezvous in the instance with antipodal starts and simultaneous startup, or there is an
admissible instance on the oriented `n`-ring with these two labels and start nodes at distance
`D'` in which the agents are not together at any time `t` (counted from the later startup)
with `4t + 2D' < ⌊n/2⌋`.

The proof is the paper's: since the starts are antipodal, at the meeting one of the agents is
at distance at least `⌊n/2⌋/2` from its start (triangle inequality); the adversary makes it the
earlier agent and starts the other agent at distance `D'` from the earlier agent's start at
that very time (`delayed_no_meet`). -/
theorem prop3_1_linear (A : Algo Mem) (n : ℕ) (hn : 3 ≤ n) (L₁ L₂ D' : ℕ) (hD' : D' ≤ n / 2) :
    ¬ Meets A (antipodal n hn L₁ L₂) ∨
    ∃ I : Instance (ZMod n) 2, I.G = ring n hn ∧
      ((I.label 0 = L₁ ∧ I.label 1 = L₂) ∨ (I.label 0 = L₂ ∧ I.label 1 = L₁)) ∧
      rdist (I.start 1) (I.start 0) = D' ∧ ∀ t, 4 * t + 2 * D' < n / 2 → ¬ MeetsAt A I t := by
  by_cases hm : Meets A (antipodal n hn L₁ L₂)
  · right
    obtain ⟨T, hT⟩ := hm
    unfold MeetsAt posAt at hT
    simp only [antipodal, Instance.later, max_self, zero_add, Nat.sub_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hT
    -- the meeting node `p`
    set s₁ : ZMod n := ((n / 2 : ℕ) : ZMod n) with hs₁
    have hanti : rdist s₁ 0 = n / 2 := by
      have := rdist_add_nat (0 : ZMod n) (n / 2) le_rfl
      rwa [zero_add] at this
    have htri : n / 2 ≤ rdist (solo A (ring n hn) L₁ 0 T).1 0 +
        rdist (solo A (ring n hn) L₁ 0 T).1 s₁ := by
      have := rdist_triangle s₁ (solo A (ring n hn) L₁ 0 T).1 0
      rw [hanti, rdist_comm s₁] at this
      omega
    by_cases hfar : n / 2 ≤ 2 * rdist (solo A (ring n hn) L₁ 0 T).1 0
    · -- the agent with label `L₁` went far: it is the earlier agent
      refine ⟨delayed n hn L₁ L₂ 0 D' T, rfl, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
      · show rdist ((0 : ZMod n) + (D' : ZMod n)) 0 = D'
        exact rdist_add_nat 0 D' hD'
      · exact delayed_no_meet A hn L₁ L₂ 0 D' T hD' hfar
    · -- the agent with label `L₂` went far
      have hfar' : n / 2 ≤ 2 * rdist (solo A (ring n hn) L₂ s₁ T).1 s₁ := by
        rw [← hT]
        omega
      refine ⟨delayed n hn L₂ L₁ s₁ D' T, rfl, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩
      · show rdist (s₁ + (D' : ZMod n)) s₁ = D'
        exact rdist_add_nat s₁ D' hD'
      · exact delayed_no_meet A hn L₂ L₁ s₁ D' T hD' hfar'
  · exact Or.inl hm

/-- **Proposition 3.1, the `Ω(n)` part, as a cost bound**: for every algorithm (even one
that knows `n`) and every two distinct labels larger than `1`, there is an admissible instance
on the oriented `n`-ring with these labels whose cost exceeds every `c` with
`4c + 2 < ⌊n/2⌋`; so the cost is at least `(⌊n/2⌋ − 2)/4`. -/
theorem prop3_1_linear_cost (A : Algo Mem) (n : ℕ) (hn : 3 ≤ n) (L₁ L₂ : ℕ)
    (hne : L₁ ≠ L₂) (h1 : 1 < L₁) (h2 : 1 < L₂) :
    ∃ I : Instance (ZMod n) 2, I.G = ring n hn ∧ Admissible I ∧
      ((I.label 0 = L₁ ∧ I.label 1 = L₂) ∨ (I.label 0 = L₂ ∧ I.label 1 = L₁)) ∧
      ∀ c, 4 * c + 2 < n / 2 → ¬ MeetsWithin A I c := by
  rcases prop3_1_linear A n hn L₁ L₂ 1 (by omega) with hno | ⟨I, hG, hl, _, hno⟩
  · refine ⟨antipodal n hn L₁ L₂, rfl, (antipodal_admissible hn hne h1 h2).1,
      Or.inl ⟨rfl, rfl⟩, fun c _ ⟨t, _, ht⟩ => hno ⟨t, ht⟩⟩
  · refine ⟨I, hG, ⟨hG ▸ ring_connected hn, ?_, ?_, ?_⟩, hl, ?_⟩
    · rcases hl with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
      · exact hne
      · exact hne.symm
    · rcases hl with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a] <;> assumption
    · rcases hl with ⟨_, b⟩ | ⟨_, b⟩ <;> rw [b] <;> assumption
    · rintro c hc ⟨t, ht, hm⟩
      exact hno t (by omega) hm

/-! ## Non-vacuity of the `Ω(n)` bound -/

/-- For a fixed pair of labels: the agent with label `L₀` waits at its start node, any other
agent walks clockwise (port `0`) forever. -/
def waitOrWalk (L₀ : ℕ) : Algo ℕ where
  init L _ := L
  act L := if L = L₀ then none else some 0
  update L _ _ := L

theorem waitOrWalk_solo {n : ℕ} (hn : 3 ≤ n) (L₀ L : ℕ) (v : ZMod n) (k : ℕ) :
    solo (waitOrWalk L₀) (ring n hn) L v k = (if L = L₀ then v else v + k, L) := by
  induction k with
  | zero => by_cases h : L = L₀ <;> simp [solo, waitOrWalk, h]
  | succ k ih =>
    show soloStep (waitOrWalk L₀) (ring n hn) (solo (waitOrWalk L₀) (ring n hn) L v k) = _
    rw [ih]
    by_cases h : L = L₀
    · simp [soloStep, waitOrWalk, h]
    · simp only [soloStep, waitOrWalk, h, ↓reduceIte]
      simp [ring]
      ring

/-- The program meets within `n − 1` steps on every instance on the oriented `n`-ring in which
exactly one agent has the label `L₀`, whatever the start nodes and the startup times. -/
theorem waitOrWalk_meets {n : ℕ} (hn : 3 ≤ n) (L₀ : ℕ) (I : Instance (ZMod n) 2)
    (hG : I.G = ring n hn)
    (hl : (I.label 0 = L₀ ∧ I.label 1 ≠ L₀) ∨ (I.label 1 = L₀ ∧ I.label 0 ≠ L₀)) :
    MeetsWithin (waitOrWalk L₀) I (n - 1) := by
  have : NeZero n := ⟨by omega⟩
  have hpos : ∀ i t, posAt (waitOrWalk L₀) I i (I.later + t) =
      if I.label i = L₀ then I.start i
      else I.start i + (((I.later - I.wake i) + t : ℕ) : ZMod n) := by
    intro i t
    unfold posAt
    rw [later_add_sub, hG, waitOrWalk_solo]
  rcases hl with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · -- agent `1` walks to agent `0`
    set x : ZMod n := I.start 0 - I.start 1 - ((I.later - I.wake 1 : ℕ) : ZMod n)
    refine ⟨x.val, by have := ZMod.val_lt x; omega, ?_⟩
    unfold MeetsAt
    rw [hpos, hpos]
    simp only [ha, hb, ↓reduceIte]
    push_cast
    rw [ZMod.natCast_zmod_val]
    simp only [x]; ring
  · set x : ZMod n := I.start 1 - I.start 0 - ((I.later - I.wake 0 : ℕ) : ZMod n)
    refine ⟨x.val, by have := ZMod.val_lt x; omega, ?_⟩
    unfold MeetsAt
    rw [hpos, hpos]
    simp only [ha, hb, ↓reduceIte]
    push_cast
    rw [ZMod.natCast_zmod_val]
    simp only [x]; ring

/-- In particular it meets in the antipodal instance, so for it the second alternative of
`prop3_1_linear` is the one that holds: the lower bound is met, up to a constant factor, by
a program that meets within `n − 1` steps on every instance with these labels. -/
theorem waitOrWalk_antipodal {n : ℕ} (hn : 3 ≤ n) (L₁ L₂ : ℕ) (hne : L₁ ≠ L₂) :
    Meets (waitOrWalk L₁) (antipodal n hn L₁ L₂) := by
  obtain ⟨t, _, ht⟩ := waitOrWalk_meets hn L₁ (antipodal n hn L₁ L₂) rfl
    (Or.inl ⟨rfl, fun h => hne h.symm⟩)
  exact ⟨t, ht⟩

end MobilityMatters.Papers.Dessmark2006Deterministic
