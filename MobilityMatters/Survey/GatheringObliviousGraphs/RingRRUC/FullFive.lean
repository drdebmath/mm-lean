module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers11
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Capc

@[expose] public section

/-!
# Every node of the 5-ring occupied, one robot per node

Subtask of hub task 268 (row `obligation_lb_Navarra2025Oblivious_ring_rr_0`, per start on
`Models.unsolvableStart_ring_rr`).  [Navarra2025Oblivious] Lemma III.3 (p.6).  Stated for every axes
with no multiplicity detection and a sequential round-robin scheduler, so that it serves `ring-rr` and
`ring-rr-distinct` alike: for the given program and start, the adversary has an execution (a
round-robin order and orientations) that never gathers.

**The proof is a checked certificate**, as in `RingRRFive` (four robots).  With no multiplicity
detection the view of a robot on the ring of five nodes is its occupancy pattern, a number below `16`
(`pat`, `view_eq`), so a rule acts through `R m = mv 5 (toView m)`.  The certificate `cert`
(computed by the search of `search/gathering-ring-rr/cert.py` run on the start `0, 1, 2, 3, 4`, with
the orders that activate robot `0` first) is a tree: an inner node asks the rule's answer at one pattern and has a subtree for
each answer; a leaf gives a round-robin order and a lasso of orientations (a prefix, then a cycle
repeated forever) whose run, with the answers fixed on the branch, never gathers and comes back to the
configuration it started the cycle from.  The checker `ok` runs by `decide +kernel` (`cert_ok`).
The tree has 1030 nodes and 687 leaves; the lassos have at most 175 rounds.

**Transport.**  Every node occupied with at most five robots means exactly five robots, one per node
(`fullFive_never`): the start is `s0 ∘ τ` for the bijection `τ j = start j` of the robots onto the
nodes, and the certificate's execution from `s0` is relabelled by `τ` (the views only see occupancy,
`occB_comp`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## 1. Views as patterns -/

/-- A configuration of five robots on the ring of five nodes. -/
abbrev FullFive.C := Fin 5 → ZMod 5

/-- Node `x` is occupied. -/
def FullFive.occB (c : C) (x : ZMod 5) : Bool :=
  decide (c 0 = x) || decide (c 1 = x) || decide (c 2 = x) || decide (c 3 = x) ||
    decide (c 4 = x)

/-- The Boolean `occB c x` is `true` exactly when some robot `j` of the configuration `c` stands on the node `x`, that is `∃ j, c j = x`. -/
theorem FullFive.occB_iff (c : C) (x : ZMod 5) : occB c x = true ↔ ∃ j, c j = x := by
  constructor
  · intro h
    simp only [occB, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (((h | h) | h) | h) | h <;> exact ⟨_, h⟩
  · rintro ⟨j, rfl⟩
    fin_cases j <;> simp [occB]

/-- With no multiplicity detection, the capped count `cap .none (count c x)` of the robots on the node `x` of `c` is `1` if `occB c x` and `0` otherwise. It follows from `Shared.cap_none_count_eq_ite_of_iff` and `occB_iff`. -/
theorem FullFive.capc (c : C) (x : ZMod 5) : cap .none (count c x) = if occB c x then 1 else 0 :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.cap_none_count_eq_ite_of_iff c x
    (occB c x) (occB_iff c x)

/-- The bit of a Boolean: `bitv b` is `1` if `b` is `true` and `0` otherwise. -/
def FullFive.bitv (b : Bool) : ℕ := if b then 1 else 0

/-- The occupancy pattern of the nodes `1, 2, 3, 4` of the frame. -/
def FullFive.pat (c : C) (p : ZMod 5) (o : Bool) : ℕ :=
  bitv (occB c (p + sign o * 1)) + 2 * bitv (occB c (p + sign o * 2)) +
    4 * bitv (occB c (p + sign o * 3)) + 8 * bitv (occB c (p + sign o * 4))

/-- The view of a pattern. -/
def FullFive.toView (m : ℕ) : ZMod 5 → ℕ := ![1, m % 2, m / 2 % 2, m / 4 % 2, m / 8 % 2]

/-- Decoding a pattern: for all Booleans `a b c d`, the number `bitv a + 2 * bitv b + 4 * bitv c + 8 * bitv d` has the bits `bitv a`, `bitv b`, `bitv c`, `bitv d` at the places `% 2`, `/ 2 % 2`, `/ 4 % 2`, `/ 8 % 2`. It is checked by `decide`. -/
theorem FullFive.bits : ∀ a b c d : Bool,
    (bitv a + 2 * bitv b + 4 * bitv c + 8 * bitv d) % 2 = bitv a ∧
    (bitv a + 2 * bitv b + 4 * bitv c + 8 * bitv d) / 2 % 2 = bitv b ∧
    (bitv a + 2 * bitv b + 4 * bitv c + 8 * bitv d) / 4 % 2 = bitv c ∧
    (bitv a + 2 * bitv b + 4 * bitv c + 8 * bitv d) / 8 % 2 = bitv d := by
  decide

/-- Every element `z` of `ZMod 5` is one of `0, 1, 2, 3, 4`. It is checked by `decide`. -/
theorem FullFive.zmod5_cases : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide

/-- **The view of a robot is the view of its pattern.** -/
theorem FullFive.view_eq (c : C) (j : Fin 5) (o : Bool) :
    view .none c (c j) o = toView (pat c (c j) o) := by
  funext z
  obtain ⟨h1, h2, h3, h4⟩ := bits (occB c (c j + sign o * 1)) (occB c (c j + sign o * 2))
    (occB c (c j + sign o * 3)) (occB c (c j + sign o * 4))
  simp only [view]
  rcases zmod5_cases z with rfl | rfl | rfl | rfl | rfl
  · rw [mul_zero, add_zero, capc, (occB_iff c (c j)).2 ⟨j, rfl⟩]; rfl
  · rw [capc]; exact h1.symm
  · rw [capc]; exact h2.symm
  · rw [capc]; exact h3.symm
  · rw [capc]; exact h4.symm

/-- Relabelling the robots by a surjection does not change the occupied nodes. -/
theorem FullFive.occB_comp (c : C) {τ : Fin 5 → Fin 5} (hτ : Function.Surjective τ) :
    occB (c ∘ τ) = occB c := by
  funext x
  rw [Bool.eq_iff_iff, occB_iff, occB_iff]
  constructor
  · rintro ⟨j, hj⟩; exact ⟨τ j, hj⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, rfl⟩ := hτ j
    exact ⟨i, hj⟩

/-! ## 2. Runs with a rule given on patterns, and with a partial rule -/

/-- The robot of round `t` under the order `perm`. -/
def FullFive.rob (perm : Fin 5 → Fin 5) (t : ℕ) : Fin 5 := perm ⟨t % 5, Nat.mod_lt _ (by norm_num)⟩

/-- One round under the rule `R` on patterns, with the orientation `o`. -/
def FullFive.stepR (R : ℕ → Move) (perm : Fin 5 → Fin 5) (c : C) (t : ℕ) (o : Bool) : C :=
  Function.update c (rob perm t)
    (c (rob perm t) + sign o * (R (pat c (c (rob perm t)) o)).delta)

/-- One round under a partial rule; `none` when its answer is not given. -/
def FullFive.stepP (P : PR) (perm : Fin 5 → Fin 5) (c : C) (t : ℕ) (o : Bool) : Option C :=
  (P.lookup (pat c (c (rob perm t)) o)).map fun m =>
    Function.update c (rob perm t) (c (rob perm t) + sign o * m.delta)

/-- Soundness of a round under a partial rule: if the rule `R` is consistent with the partial rule `P` (`hc : Consistent R P`) and `stepP P perm c t o = some c'`, then the round under the full rule, `stepR R perm c t o`, equals `c'`. -/
theorem FullFive.stepP_sound {R : ℕ → Move} {P : PR} (hc : Consistent R P) {perm : Fin 5 → Fin 5}
    {c c' : C} {t : ℕ} {o : Bool} (h : stepP P perm c t o = some c') :
    stepR R perm c t o = c' := by
  unfold stepP at h
  cases hl : P.lookup (pat c (c (rob perm t)) o) with
  | none => rw [hl] at h; simp at h
  | some m =>
    rw [hl] at h; simp only [Option.map_some, Option.some.injEq] at h
    subst h; unfold stepR; rw [hc _ _ hl]

/-- Gathered, as a Boolean. -/
def FullFive.gB (c : C) : Bool :=
  decide (c 0 = c 1) && decide (c 1 = c 2) && decide (c 2 = c 3) && decide (c 3 = c 4)

/-- If the configuration `c` is `Gathered`, then the Boolean `gB c` is `true`. -/
theorem FullFive.gB_of {c : C} (h : Gathered c) : gB c = true := by
  simp [gB, h 0 1, h 1 2, h 2 3, h 3 4]

/-- The run from `c` at round `t0`, `i` rounds on, orientations `w`. -/
def FullFive.runFrom (R : ℕ → Move) (perm : Fin 5 → Fin 5) (w : ℕ → Bool) (t0 : ℕ) (c : C) : ℕ → C
  | 0 => c
  | i + 1 => stepR R perm (runFrom R perm w t0 c i) (t0 + i) (w (t0 + i))

/-- Peeling off the first round of `runFrom`: the run of `i + 1` rounds from `c` at round `t0` equals the run of `i` rounds at round `t0 + 1` from `stepR R perm c t0 (w t0)`, for the same `R`, `perm` and orientations `w`. -/
theorem FullFive.runFrom_succ' (R : ℕ → Move) (perm : Fin 5 → Fin 5) (w : ℕ → Bool) (t0 : ℕ) (c : C) :
    ∀ i, runFrom R perm w t0 c (i + 1) = runFrom R perm w (t0 + 1) (stepR R perm c t0 (w t0)) i
  | 0 => by simp [runFrom]
  | i + 1 => by
    rw [runFrom, runFrom_succ' R perm w t0 c i, runFrom,
      show t0 + (i + 1) = t0 + 1 + i by omega]

/-- Splitting a run: the run of `a + b` rounds from `c` at round `t0` equals the run of `b` rounds at round `t0 + a`, started from the configuration `runFrom R perm w t0 c a` reached after `a` rounds. -/
theorem FullFive.runFrom_add (R : ℕ → Move) (perm : Fin 5 → Fin 5) (w : ℕ → Bool) (t0 : ℕ) (c : C)
    (a : ℕ) : ∀ b, runFrom R perm w t0 c (a + b) =
      runFrom R perm w (t0 + a) (runFrom R perm w t0 c a) b
  | 0 => rfl
  | b + 1 => by
    rw [← Nat.add_assoc, runFrom, runFrom_add R perm w t0 c a b, runFrom,
      show t0 + (a + b) = t0 + a + b by omega]

/-- Every configuration of `f` rounds from `c` is not gathered, and every answer is given. -/
def FullFive.walk (P : PR) (perm : Fin 5 → Fin 5) (w : ℕ → Bool) : ℕ → ℕ → C → Bool
  | 0, _, _ => true
  | f + 1, t, c => !gB c && (match stepP P perm c t (w t) with
      | none => false
      | some c' => walk P perm w f (t + 1) c')

/-- The configuration `f` rounds from `c` under a partial rule. -/
def FullFive.runOpt (P : PR) (perm : Fin 5 → Fin 5) (w : ℕ → Bool) : ℕ → ℕ → C → Option C
  | 0, _, c => some c
  | f + 1, t, c => match stepP P perm c t (w t) with
      | none => none
      | some c' => runOpt P perm w f (t + 1) c'

/-- Soundness of `walk`: if `hc : Consistent R P` and `walk P perm w f t c = true`, then for every `i < f` the configuration `runFrom R perm w t c i` of the run under the full rule `R` is not `Gathered`. -/
theorem FullFive.walk_sound {R : ℕ → Move} {P : PR} (hc : Consistent R P) (perm : Fin 5 → Fin 5)
    (w : ℕ → Bool) : ∀ (f t : ℕ) (c : C), walk P perm w f t c = true →
      ∀ i < f, ¬ Gathered (runFrom R perm w t c i)
  | 0, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | f + 1, t, c, h, i, hi => by
    simp only [walk, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hg, hs⟩ := h
    cases hst : stepP P perm c t (w t) with
    | none => rw [hst] at hs; simp at hs
    | some c' =>
      rw [hst] at hs
      cases i with
      | zero =>
        intro hgc
        have h1 : gB c = true := gB_of (c := c) hgc
        rw [h1] at hg; exact Bool.noConfusion hg
      | succ i =>
        rw [runFrom_succ', stepP_sound hc hst]
        exact walk_sound hc perm w f (t + 1) c' hs i (by omega)

/-- Soundness of `runOpt`: if `hc : Consistent R P` and `runOpt P perm w f t c = some c'`, then the run of `f` rounds under the full rule `R`, `runFrom R perm w t c f`, equals `c'`. -/
theorem FullFive.runOpt_sound {R : ℕ → Move} {P : PR} (hc : Consistent R P) (perm : Fin 5 → Fin 5)
    (w : ℕ → Bool) : ∀ (f t : ℕ) (c c' : C), runOpt P perm w f t c = some c' →
      runFrom R perm w t c f = c'
  | 0, _, c, c', h => by simp [runOpt] at h; exact h
  | f + 1, t, c, c', h => by
    simp only [runOpt] at h
    cases hst : stepP P perm c t (w t) with
    | none => rw [hst] at h; simp at h
    | some c₁ =>
      rw [hst] at h
      rw [runFrom_succ', stepP_sound hc hst]
      exact runOpt_sound hc perm w f (t + 1) c₁ c' h

/-! ## 3. The certificate and its checker -/

/-- The start: robot `j` on node `j`. -/
def FullFive.s0 : C := fun j => (j.val : ZMod 5)

/-- The orientations of a lasso. -/
def FullFive.ori (pre cyc : List Bool) (t : ℕ) : Bool :=
  if t < pre.length then pre.getD t true else cyc.getD ((t - pre.length) % cyc.length) true

/-- A leaf: the order is a permutation, the cycle is a non-empty number of epochs, the run of
the prefix and one cycle is never gathered, and the cycle comes back. -/
def FullFive.leafOk (P : PR) (perm : Fin 5 → Fin 5) (pre cyc : List Bool) : Bool :=
  decide (Function.Injective perm) && decide (0 < cyc.length) && decide (cyc.length % 5 = 0) &&
    walk P perm (ori pre cyc) (pre.length + cyc.length) 0 s0 &&
    (match runOpt P perm (ori pre cyc) pre.length 0 s0 with
      | none => false
      | some a => decide (runOpt P perm (ori pre cyc) cyc.length pre.length a = some a))

/-- A certificate. -/
inductive FullFive.Cert where
  | leaf (perm : Fin 5 → Fin 5) (pre cyc : List Bool)
  | node (v : ℕ) (a b c : Cert)

/-- The checker. -/
def FullFive.ok : Cert → PR → Bool
  | .leaf perm pre cyc, P => leafOk P perm pre cyc
  | .node v a b c, P => ok a ((v, .stay) :: P) && ok b ((v, .fwd) :: P) && ok c ((v, .bwd) :: P)

/-- **Soundness of the tree**: some accepted leaf agrees with the rule. -/
theorem FullFive.ok_sound (R : ℕ → Move) : ∀ (t : Cert) (P : PR), ok t P = true → Consistent R P →
    ∃ P' perm pre cyc, Consistent R P' ∧ leafOk P' perm pre cyc = true
  | .leaf perm pre cyc, P, h, hc => ⟨P, perm, pre, cyc, hc, h⟩
  | .node v a b c, P, h, hc => by
    simp only [ok, Bool.and_eq_true] at h
    obtain ⟨⟨ha, hb⟩, hcc⟩ := h
    rcases hR : R v with _ | _ | _
    · exact ok_sound R a _ ha (by rw [← hR]; exact hc.cons v)
    · exact ok_sound R b _ hb (by rw [← hR]; exact hc.cons v)
    · exact ok_sound R c _ hcc (by rw [← hR]; exact hc.cons v)

/-- A round is periodic in the round number: if `L % 5 = 0` (`hL`), the robot of round `t + L` is that of round `t`, so `stepR R perm c (t + L) o = stepR R perm c t o`. -/
theorem FullFive.stepR_period (R : ℕ → Move) (perm : Fin 5 → Fin 5) (c : C) (t L : ℕ) (hL : L % 5 = 0)
    (o : Bool) : stepR R perm c (t + L) o = stepR R perm c t o := by
  have : rob perm (t + L) = rob perm t := by
    unfold rob; congr 1; apply Fin.ext; simp only; omega
  unfold stepR; rw [this]

/-- **A leaf never gathers.** -/
theorem FullFive.leaf_never {R : ℕ → Move} {P : PR} (hc : Consistent R P) {perm : Fin 5 → Fin 5}
    {pre cyc : List Bool} (h : leafOk P perm pre cyc = true) :
    ∀ t, ¬ Gathered (runFrom R perm (ori pre cyc) 0 s0 t) := by
  simp only [leafOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨-, hL0⟩, hL5⟩, hwalk⟩, hrun⟩ := h
  set p := pre.length
  set L := cyc.length
  set w := ori pre cyc
  set pos := runFrom R perm w 0 s0
  cases hra : runOpt P perm w p 0 s0 with
  | none => rw [hra] at hrun; simp at hrun
  | some a =>
    rw [hra] at hrun
    simp only [decide_eq_true_eq] at hrun
    have hpa : pos p = a := runOpt_sound hc perm w p 0 s0 a hra
    have hcyc : runFrom R perm w p a L = a := runOpt_sound hc perm w L p a a hrun
    have hw : ∀ i, w (p + i + L) = w (p + i) := fun i => by
      show ori pre cyc _ = ori pre cyc _
      unfold ori
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        show p + i + L - pre.length = i + L by omega, show p + i - pre.length = i by omega,
        Nat.add_mod_right]
    have hper : ∀ i, pos (p + i + L) = pos (p + i) := by
      intro i
      induction i with
      | zero =>
        show runFrom R perm w 0 s0 (p + 0 + L) = runFrom R perm w 0 s0 (p + 0)
        rw [Nat.add_zero, runFrom_add R perm w 0 s0 p L, Nat.zero_add]
        exact (show runFrom R perm w p (pos p) L = pos p by rw [hpa]; exact hcyc)
      | succ i ih =>
        rw [show p + (i + 1) + L = (p + i + L) + 1 by omega,
          show p + (i + 1) = (p + i) + 1 by omega]
        show runFrom R perm w 0 s0 (p + i + L + 1) = runFrom R perm w 0 s0 (p + i + 1)
        rw [runFrom, runFrom]
        rw [show 0 + (p + i + L) = (p + i) + L by omega, show 0 + (p + i) = p + i by omega]
        have := ih
        simp only [pos] at this
        rw [this, hw i, stepR_period R perm _ _ L hL5]
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      by_cases ht : t < p + L
      · exact walk_sound hc perm w (p + L) 0 s0 hwalk t ht
      · have e : t = p + (t - L - p) + L := by omega
        have := hper (t - L - p)
        rw [← e] at this
        show ¬ Gathered (pos t)
        rw [this]
        exact ih _ (by omega)


/-- The certificate (start `0, 1, 2, 3, 4`). -/
def FullFive.cert : Cert :=
  (.node 15
    (.leaf ![0, 1, 2, 3, 4] []
      [true, true, true, true, true])
    (.node 7
      (.node 11
        (.leaf ![0, 1, 2, 3, 4] [true]
          [true, true, false, false, true])
        (.node 13
          (.leaf ![0, 1, 2, 3, 4] [true]
            [true, false, true, false, true])
          (.node 5
            (.node 6
              (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                [true, false, true, true, true])
              (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                [true, false, true, true, true, true, false, false, false, false, false, true, false, true, true])
              (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                [true, false, false, true, true, true, true, false, true, false, false, false, false, true, true]))
            (.node 6
              (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                [true, false, true, true, true, false, true, true, true, false])
              (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                [false, false, false, true, true, true, true, false, true, false])
              (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                [false, true, false, true, true, false, true, false, true, false]))
            (.leaf ![0, 1, 2, 3, 4] [true]
              [true, true, true, false, true, true, false, false, false, true]))
          (.node 5
            (.node 6
              (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                [true, false, true, true, true])
              (.leaf ![0, 1, 2, 3, 4] [true]
                [true, true, true, false, false, false, true, true, true, true, false, false, false, true, true, true, true, false, false, false, true, true, true, true, false, false, false, true, true, true, true, false, false, false, true])
              (.leaf ![0, 1, 2, 3, 4] [true]
                [true, true, true, false, true, false, true, true, true, true, false, true, false, true, true, true, true, false, true, false, true, true, true, true, false, true, false, true, true, true, true, false, true, false, true]))
            (.node 6
              (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                [true, false, true, true, true, false, true, true, true, false])
              (.leaf ![0, 1, 3, 4, 2] [false]
                [true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false])
              (.leaf ![0, 1, 3, 4, 2] [false]
                [true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false]))
            (.leaf ![0, 1, 2, 3, 4] [true]
              [true, true, true, false, true, true, true, false, false, true])))
        (.node 13
          (.leaf ![0, 1, 2, 3, 4] [true]
            [true, false, true, false, true])
          (.node 5
            (.node 6
              (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                [true, false, true, true, true])
              (.leaf ![0, 1, 2, 3, 4] [false]
                [true, true, true, false, false, false, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, false, false, false, false])
              (.leaf ![0, 1, 2, 3, 4] [false]
                [true, true, true, false, false, true, false, true, true, true, true, false, false, true, true, true, false, false, true, true, true, false, true, false, false]))
            (.node 2
              (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                [true, false, false, false, true])
              (.node 3
                (.node 4
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                    [false, true, true, true, false])
                  (.node 6
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                      [true, false, true, true, true, false, true, true, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [false]
                      [true, true, true, false, false, true, true, false, true, true, false, true, false, false, false])
                    (.leaf ![0, 1, 2, 3, 4] [false]
                      [true, true, true, false, false, false, true, false, true, true, false, true, true, false, false]))
                  (.node 9
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true]
                      [false, false, false, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                      [true, false, false, false, true, false, true, false, false, true, true, true, true, false, true, true, false, true, true, true, true, false, false, true, true, true, false, false, false, false])
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                      [true, false, false, false, true, true, true, false, false, true, true, false, true, false, true, true, false, false, true, true, true, false, false, false, true, true, false, false, false, true])))
                (.node 1
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, false, false, false]
                    [true, false, false, false, false])
                  (.node 4
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                      [false, true, true, true, false])
                    (.node 6
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                        [true, false, true, true, true, false, true, true, true, true])
                      (.leaf ![0, 1, 2, 3, 4] [false]
                        [true, true, true, false, false, true, true, false, true, true, false, true, false, false, false])
                      (.leaf ![0, 1, 2, 3, 4] [false]
                        [true, true, true, false, false, false, true, false, true, true, false, true, true, false, false]))
                    (.node 8
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, false, false, false]
                        [false, true, true, true, true])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true]
                        [false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true])
                      (.node 10
                        (.node 6
                          (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                            [false, true, true, true, true])
                          (.leaf ![0, 1, 2, 3, 4] [false, true, true, false, false]
                            [true, true, true, true, true, false, true, false, true, true, true, false, true, false, false])
                          (.leaf ![0, 1, 2, 3, 4] [false, true, true, false, false]
                            [true, false, true, true, true, true, true, true, true, true, false, false, true, false, false]))
                        (.leaf ![0, 2, 4, 3, 1] [false]
                          [true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false])
                        (.node 12
                          (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, false, false, false]
                            [true, true, true, true, true, true, true, true, true, true])
                          (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                            [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                          (.node 6
                            (.leaf ![0, 1, 2, 4, 3] [false, true, true]
                              [true, true, true, true, true, true, true, true, true, true])
                            (.leaf ![0, 1, 2, 4, 3] [false, true, true, true, true, true, false, false, true, true]
                              [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                            (.leaf ![0, 1, 2, 4, 3] [false, true, true, true, true, true, true, false, true, true]
                              [false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true]))))))
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true]
                    [false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false]))
                (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                  [true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true]))
              (.node 6
                (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                  [true, true, true, true, true, false, false, true, true, true])
                (.leaf ![0, 1, 2, 3, 4] [false]
                  [true, true, true, true, false, true, true, false, true, true, false, false, false, false, false])
                (.leaf ![0, 1, 2, 3, 4] [false]
                  [true, true, true, true, false, false, true, false, true, true, false, false, true, false, false])))
            (.leaf ![0, 2, 4, 3, 1] [false]
              [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false]))
          (.node 5
            (.node 6
              (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                [true, false, true, true, true])
              (.leaf ![0, 1, 2, 3, 4] [true, true, false]
                [true, false, true, true, false, false, false, true, false, true, true, true, false, false, true])
              (.leaf ![0, 1, 2, 3, 4] [true, true, false]
                [true, false, false, true, false, false, true, true, true, true, true, false, false, false, true]))
            (.node 6
              (.leaf ![0, 1, 2, 3, 4] [true, true, false]
                [true, false, true, true, true, false, true, true, true, false])
              (.leaf ![0, 1, 2, 3, 4] [true, true, false, true]
                [false, false, false, true, false, true, false, false, true, true])
              (.leaf ![0, 1, 2, 3, 4] [true, true, false, true]
                [false, true, false, true, false, false, false, false, true, true]))
            (.leaf ![0, 1, 2, 3, 4] [true]
              [true, false, true, false, true, true, true, false, false, true]))))
      (.node 11
        (.node 14
          (.leaf ![0, 1, 2, 3, 4] [true]
            [false, true, false, true, false])
          (.leaf ![0, 1, 2, 3, 4] [true, false]
            [false, false, false, true, false, true, true, false, false, false, false, true, true, false, true, true, true, false, true, true])
          (.node 3
            (.node 9
              (.leaf ![0, 1, 2, 3, 4] [false, true]
                [true, true, false, false, true])
              (.node 2
                (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                  [false, false, true, true, false])
                (.leaf ![0, 1, 2, 3, 4] [false, true]
                  [true, true, false, false, true, true, false, true, false, true, true, false, false, true, true, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true])
                (.node 4
                  (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                    [true, true, false, false, true])
                  (.node 12
                    (.node 5
                      (.node 6
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true]
                          [true, true, true, true, false])
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true]
                          [true, true, true, true, true, false, true, true, true, false, false, false, true, true, false])
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true]
                          [true, true, true, false, true, false, true, true, true, false, false, true, true, true, false]))
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, false]
                        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                      (.node 6
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true, false, true, true, true]
                          [false, true, true, true, false, true, true, true, true, false, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true])
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true, false, true, true, true, false, false]
                          [true, true, true, true, true, true, true, true, true, true, true, false, true, false, true])
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true, false, true, true, true, false, false]
                          [true, true, true, true, true, true, false, true, true, true, true, false, true, true, true])))
                    (.leaf ![0, 1, 2, 4, 3] [false, true]
                      [true, true, true, false, true, true, false, false, false, true, true, true, true, true, true, true, false, true, false, true, false, false, true, true, false])
                    (.leaf ![0, 1, 2, 3, 4] [false, true]
                      [false, true, true, false, true, false, true, true, false, true]))
                  (.leaf ![0, 1, 2, 3, 4] [false, true]
                    [true, true, true, false, true, true, false, true, true, true, true, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, true])))
              (.node 2
                (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                  [false, false, true, true, true])
                (.leaf ![0, 1, 2, 3, 4] [false, true]
                  [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true])
                (.node 4
                  (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                    [true, true, false, false, false])
                  (.node 12
                    (.node 5
                      (.node 6
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true]
                          [true, true, true, true, false])
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true]
                          [true, true, true, true, true, true, true, true, true, false, false, false, false, true, true])
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true]
                          [true, true, true, false, true, true, true, true, true, false, false, true, false, true, true]))
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                      (.node 6
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true, false, true, true, false]
                          [true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true, false, true, true])
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true, false, false]
                          [true, true, true, false, false, true, true, true, true, true, true, true, true, false, true])
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true, false, false]
                          [true, true, true, false, false, true, false, true, true, true, true, true, true, true, true])))
                    (.leaf ![0, 1, 2, 4, 3] [false, true]
                      [true, true, true, false, true, true, false, false, false, true, true, true, true, true, true, true, false, true, false, true, false, false, true, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [false, true]
                      [false, true, true, false, true, true, false, false, false, true]))
                  (.leaf ![0, 1, 2, 3, 4] [false, true]
                    [true, true, true, false, true, true, true, false, true, true, true, true, false, false, false, true, true, false, false, true, false, true, false, false, true, true, false, false, false, true]))))
            (.node 12
              (.node 9
                (.leaf ![0, 1, 2, 3, 4] [false, true]
                  [false, true, true, true, false])
                (.leaf ![0, 1, 2, 3, 4] [false, true]
                  [true, true, true, false, false, false, false, true, true, false])
                (.leaf ![0, 1, 2, 3, 4] [false, true]
                  [true, true, true, true, true, true, true, true, true, true]))
              (.node 13
                (.node 1
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true]
                    [true, true, false, false, true])
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true]
                    [true, true, false, false, true, false, false, true, true, false])
                  (.leaf ![0, 1, 2, 4, 3] [false, true, true]
                    [true, true, true, true, true, false, true, true, true, true, true, true, false, true, false]))
                (.node 1
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, false, true, true]
                    [true, true, false, false, true])
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, false, true, true]
                    [true, true, false, false, true, false, false, true, true, false])
                  (.leaf ![0, 1, 2, 3, 4] [true, true, false, false, true, false, false, true, true]
                    [true, true, false, false, true, false, true, true, true, false, false, false, false, true, false]))
                (.leaf ![0, 1, 4, 3, 2] [true, true]
                  [true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true]))
              (.node 13
                (.node 1
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true]
                    [true, true, false, false, true])
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true]
                    [true, true, false, false, true, false, false, true, true, false])
                  (.node 9
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true, true, true]
                      [true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [false, true]
                      [true, true, true, true, true, true, true, false, true, false])
                    (.leaf ![0, 1, 2, 3, 4] [false, true]
                      [true, false, true, true, true, true, true, false, false, true])))
                (.node 9
                  (.node 1
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, false, true, true]
                      [true, true, false, false, true])
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, false, true, true]
                      [true, true, false, false, true, false, false, true, true, false])
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, false, true, true, true, true, true]
                      [true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true]))
                  (.leaf ![0, 1, 4, 3, 2] [true, true, true]
                    [true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true])
                  (.leaf ![0, 1, 4, 3, 2] [true, true, true]
                    [true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false]))
                (.node 1
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, false, true, true]
                    [true, true, false, false, true])
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, false, true, true]
                    [true, true, false, false, true, false, false, true, true, false])
                  (.node 9
                    (.leaf ![0, 1, 2, 3, 4] [true, true, false, true, true, true, true, true]
                      [true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [false, true]
                      [true, true, true, true, true, true, true, false, true, false])
                    (.leaf ![0, 1, 2, 3, 4] [false, true]
                      [true, false, true, true, true, true, true, false, false, true])))))
            (.node 13
              (.node 12
                (.node 9
                  (.leaf ![0, 1, 2, 3, 4] [false, true]
                    [false, true, true, true, false])
                  (.leaf ![0, 1, 2, 4, 3] [false, true]
                    [false, false, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, false])
                  (.leaf ![0, 1, 2, 4, 3] [false, true]
                    [false, false, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true]))
                (.node 5
                  (.node 6
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true]
                      [true, true, false, false, true])
                    (.leaf ![0, 1, 2, 3, 4] [true, true]
                      [true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, false, false, false, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, false, false, false, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, false, false, false, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, false, false, false, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, false, false, false, false, true, true, true, true, false, false, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [true, true]
                      [true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, false, true, true, true]))
                  (.node 9
                    (.node 10
                      (.node 2
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true, true]
                          [true, true, false, true, true])
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true]
                          [true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false])
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, false, false]
                          [false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false]))
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true, true, false, true, true, true, true, true, false, false, true]
                        [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true])
                      (.node 6
                        (.leaf ![0, 1, 2, 4, 3] [true, true, true, true, true, true, true, true, true, true, true, true]
                          [true, true, true, true, true, true, true, true, true, true])
                        (.leaf ![0, 1, 2, 4, 3] [true, true, true, true, true, true, true, true, true, true, true, true]
                          [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                        (.leaf ![0, 1, 2, 4, 3] [true, true, true, true, true, true, true, true, true, true, true, true]
                          [true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true])))
                    (.node 2
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true]
                        [true, false, false, false, false])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true, true, true]
                        [true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true]
                        [true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false]))
                    (.node 2
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true]
                        [true, false, false, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true, true, true]
                        [true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, false]
                        [true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false])))
                  (.node 9
                    (.node 6
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true, true]
                        [false, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, false, true, true, true, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true, true]
                        [true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true, true]
                        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]))
                    (.node 10
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true, true, true]
                        [true, true, false, true, false, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true])
                      (.node 2
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true]
                          [true, false, false, false, false])
                        (.leaf ![0, 1, 2, 3, 4] [false, true]
                          [true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false])
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true]
                          [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true]))
                      (.leaf ![0, 1, 3, 2, 4] [true, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true]
                        [true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false]))
                    (.node 10
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true, true, true]
                        [true, true, false, true, false, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true])
                      (.node 2
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true]
                          [true, false, false, false, true])
                        (.leaf ![0, 1, 2, 3, 4] [false, true]
                          [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true])
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true]
                          [true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true]))
                      (.leaf ![0, 1, 3, 2, 4] [true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true]
                        [true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false]))))
                (.node 1
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, false]
                    [true, true, false, false, true])
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, false]
                    [true, true, false, false, true, false, false, true, true, false])
                  (.leaf ![0, 1, 2, 4, 3] [false, true, false]
                    [false, true, true, true, false, true, true, false, true, true, true, true, true, true, true])))
              (.node 9
                (.leaf ![0, 1, 3, 2, 4] [false]
                  [true, true, true, true, true, true, false, true, true, true, true, true, true, false, true])
                (.node 5
                  (.node 6
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                      [true, true, false, false, true])
                    (.leaf ![0, 1, 2, 3, 4] [true]
                      [true, true, true, false, true, true, true, true, false, false])
                    (.leaf ![0, 1, 2, 3, 4] [true]
                      [true, true, true, true, true, true, true, true, false, false]))
                  (.node 2
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, false, true, true, true]
                      [true, false, false, false, false])
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, false, true]
                      [true, false, true, false, false, true, true, true, true, false])
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, false, true, true, true]
                      [true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false]))
                  (.leaf ![0, 1, 2, 3, 4] [true]
                    [true, false, false, true, true, false, true, true, true, true, false, true, true, true, true, false, false, true, false, false, true, true, false, true, true, true, true, false, true, true, true, true, false, false, true, false, false, true, true, false, true, true, true, true, false, true, true, true, true, false, false, true, false, false, true, true, false, true, true, true, true, false, true, true, true, true, false, false, true, false, false, true, true, false, true, true, true, true, false, true, true, true, true, false, false]))
                (.node 5
                  (.node 6
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                      [true, true, false, false, true])
                    (.leaf ![0, 1, 2, 3, 4] [true]
                      [true, true, true, false, true, true, true, true, false, false])
                    (.leaf ![0, 1, 2, 3, 4] [true]
                      [true, true, true, true, true, true, true, true, false, false]))
                  (.node 2
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, false, true, true, true]
                      [true, false, false, false, true])
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, false, true]
                      [true, true, true, false, false, true, true, true, true, false])
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, false, true, true, false]
                      [true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false]))
                  (.leaf ![0, 1, 2, 3, 4] [true]
                    [true, false, false, true, true, false, true, true, true, true, false, true, true, true, true, false, false, true, false, false, true, true, false, true, true, true, true, false, true, true, true, true, false, false, true, false, false, true, true, false, true, true, true, true, false, true, true, true, true, false, false, true, false, false, true, true, false, true, true, true, true, false, true, true, true, true, false, false, true, false, false, true, true, false, true, true, true, true, false, true, true, true, true, false, false])))
              (.leaf ![0, 1, 4, 3, 2] [true, true]
                [true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true]))))
        (.node 13
          (.node 14
            (.leaf ![0, 1, 2, 3, 4] [true]
              [false, false, true, true, false])
            (.leaf ![0, 1, 2, 3, 4] [true, true, true]
              [false, true, false, false, true, true, true, false, true, true, false, false, true, false, false])
            (.node 3
              (.node 9
                (.leaf ![0, 1, 2, 3, 4] [false, true]
                  [true, true, false, false, true])
                (.node 2
                  (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                    [false, false, true, true, false])
                  (.leaf ![0, 1, 2, 3, 4] [false, true]
                    [true, true, false, false, true, true, false, true, false, true, true, false, false, true, true, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true])
                  (.node 4
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                      [true, true, false, false, true])
                    (.node 5
                      (.node 6
                        (.leaf ![0, 1, 2, 3, 4] [true, true, false, false]
                          [true, true, false, false, false])
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true]
                          [true, true, true, true, true, false, false, true, true, false, false, false, true, true, false])
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true]
                          [true, true, true, false, true, false, false, true, true, false, false, true, true, true, false]))
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, false]
                        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, false, true]
                        [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true]))
                    (.leaf ![0, 1, 2, 3, 4] [false, true]
                      [true, true, true, false, true, true, false, true, true, true, true, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, true])))
                (.node 2
                  (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                    [false, false, true, true, true])
                  (.leaf ![0, 1, 2, 3, 4] [false, true]
                    [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true])
                  (.node 4
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                      [true, true, false, false, false])
                    (.node 5
                      (.node 6
                        (.leaf ![0, 1, 2, 3, 4] [true, true, false, false]
                          [true, true, false, false, false])
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true]
                          [true, true, true, true, true, true, false, true, true, false, false, false, false, true, true])
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true]
                          [true, true, true, false, true, true, false, true, true, false, false, true, false, true, true]))
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true]
                        [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true]))
                    (.leaf ![0, 1, 2, 3, 4] [false, true]
                      [true, true, true, false, true, true, true, false, true, true, true, true, false, false, false, true, true, false, false, true, false, true, false, false, true, true, false, false, false, true]))))
              (.node 12
                (.node 9
                  (.leaf ![0, 1, 2, 3, 4] [false, true]
                    [false, true, true, true, false])
                  (.leaf ![0, 1, 2, 3, 4] [false, true]
                    [true, true, true, false, false, false, false, true, true, false])
                  (.leaf ![0, 1, 2, 3, 4] [false, true]
                    [true, true, true, true, true, true, true, true, true, true]))
                (.leaf ![0, 1, 4, 3, 2] [true, true]
                  [true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false])
                (.node 1
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true]
                    [true, false, false, false, true])
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true]
                    [true, false, false, false, true, false, true, true, true, false])
                  (.node 9
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, false, true, true, true, true]
                      [true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [false, true]
                      [true, true, true, true, true, true, true, false, true, false])
                    (.leaf ![0, 1, 2, 3, 4] [false, true]
                      [true, false, true, true, true, true, true, false, false, true]))))
              (.leaf ![0, 1, 4, 3, 2] [true, true]
                [true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, false])))
          (.node 14
            (.leaf ![0, 1, 2, 3, 4] [true, true]
              [true, false, true, false, true, false, true, true, false, false])
            (.leaf ![0, 1, 2, 3, 4] []
              [true, true, true, true, true, false, false, false, false, false])
            (.node 5
              (.node 6
                (.leaf ![0, 1, 2, 3, 4] [true, true, false, true]
                  [true, true, false, true, true])
                (.leaf ![0, 1, 3, 2, 4] [true, true, true, false, true, false]
                  [true, true, true, false, true, false, false, true, true, true, true, false, false, false, false])
                (.leaf ![0, 1, 3, 2, 4] [true, true, true, false, false, false]
                  [false, true, true, true, true, false, false, false, true, true, true, true, false, false, false]))
              (.node 6
                (.leaf ![0, 1, 2, 3, 4] [true, true, false, true]
                  [true, true, false, true, true, true, false, true, false, true])
                (.leaf ![0, 2, 1, 3, 4] [true, false]
                  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                (.leaf ![0, 2, 1, 3, 4] [true, false]
                  [false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true]))
              (.leaf ![0, 2, 4, 1, 3] [true, true, false, false, true]
                [true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true])))
          (.node 14
            (.leaf ![0, 1, 2, 3, 4] [true, true]
              [true, true, true, false, true, true, true, true, false, true])
            (.leaf ![0, 1, 2, 3, 4] [false, false, false, false, true, false, false, true, true]
              [true, true, true, true, true, true, true, true, true, true])
            (.node 5
              (.node 6
                (.leaf ![0, 1, 3, 2, 4] [true, true, true]
                  [false, true, true, false, false])
                (.node 3
                  (.node 9
                    (.leaf ![0, 1, 2, 3, 4] [false, true]
                      [true, true, false, false, true])
                    (.node 2
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                        [false, false, true, true, false])
                      (.leaf ![0, 1, 2, 3, 4] [false, true]
                        [true, true, false, false, true, true, false, true, false, true, true, false, false, true, true, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true]
                        [true, false, true, true, true, false, false, true, true, false, false, false, true, true, false]))
                    (.node 2
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                        [false, false, true, true, true])
                      (.leaf ![0, 1, 2, 3, 4] [false, true]
                        [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true]
                        [true, false, true, true, true, true, false, true, true, false, false, false, false, true, true])))
                  (.node 9
                    (.node 1
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true]
                        [true, false, true, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true]
                        [true, false, true, false, true, false, true, false, true, false])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true, false]
                        [true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true]))
                    (.leaf ![0, 1, 4, 3, 2] [true, true, true]
                      [false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true])
                    (.leaf ![0, 1, 4, 3, 2] [true, true, true]
                      [false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false]))
                  (.leaf ![0, 1, 2, 3, 4] [true, true]
                    [true, true, true, true, true, false, true, false, false, true, true, true, true, true, true, true, false, true, false, false, true, true, true, true, true, true, true, false, true, false, false, true, true, true, true, true, true, true, false, true, false, false, true, true, true, true, true, true, true, false, true, false, false, true, true]))
                (.node 3
                  (.node 9
                    (.leaf ![0, 1, 2, 3, 4] [false, true]
                      [true, true, false, false, true])
                    (.node 2
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                        [false, false, true, true, false])
                      (.leaf ![0, 1, 2, 3, 4] [false, true]
                        [true, true, false, false, true, true, false, true, false, true, true, false, false, true, true, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true]
                        [true, false, true, false, true, false, false, true, true, false, false, true, true, true, false]))
                    (.node 2
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                        [false, false, true, true, true])
                      (.leaf ![0, 1, 2, 3, 4] [false, true]
                        [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true]
                        [true, false, true, false, true, true, false, true, true, false, false, true, false, true, true])))
                  (.node 9
                    (.node 1
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true]
                        [true, false, true, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true]
                        [true, false, true, false, true, false, true, false, true, false])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true, false]
                        [true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true]))
                    (.leaf ![0, 1, 4, 3, 2] [true, true, true]
                      [false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true])
                    (.leaf ![0, 1, 4, 3, 2] [true, true, true]
                      [false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false]))
                  (.leaf ![0, 1, 2, 3, 4] [true, true]
                    [true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, false, true, false, true, true, true])))
              (.node 6
                (.leaf ![0, 1, 3, 2, 4] [true, true, true]
                  [false, true, true, false, false, true, true, false, true, true])
                (.node 3
                  (.node 9
                    (.leaf ![0, 1, 2, 3, 4] [false, true]
                      [true, true, false, false, true])
                    (.node 2
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                        [false, false, true, true, false])
                      (.leaf ![0, 1, 2, 3, 4] [false, true]
                        [true, true, false, false, true, true, false, true, false, true, true, false, false, true, true, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true]
                        [false, false, false, false, true, true, false, true, true, true, false, true, true, true, false]))
                    (.node 2
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                        [false, false, true, true, true])
                      (.leaf ![0, 1, 2, 3, 4] [false, true]
                        [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true]
                        [false, true, false, false, true, true, false, true, false, false, true, true, true, true, true])))
                  (.node 9
                    (.node 1
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true]
                        [true, false, true, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true]
                        [true, false, true, false, true, false, true, false, true, false])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true, false]
                        [true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true]))
                    (.leaf ![0, 1, 4, 3, 2] [true, true, true]
                      [false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true])
                    (.leaf ![0, 1, 4, 3, 2] [true, true, true]
                      [false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false]))
                  (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                    [true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true]))
                (.node 3
                  (.node 9
                    (.leaf ![0, 1, 2, 3, 4] [false, true]
                      [true, true, false, false, true])
                    (.node 2
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                        [false, false, true, true, false])
                      (.leaf ![0, 1, 2, 3, 4] [false, true]
                        [true, true, false, false, true, true, false, true, false, true, true, false, false, true, true, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true]
                        [false, false, false, true, true, true, false, true, true, true, false, false, true, true, false]))
                    (.node 2
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                        [false, false, true, true, true])
                      (.leaf ![0, 1, 2, 3, 4] [false, true]
                        [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true]
                        [false, true, false, true, true, true, false, true, false, false, true, false, true, true, true])))
                  (.node 9
                    (.node 1
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true]
                        [true, false, true, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true]
                        [true, false, true, false, true, false, true, false, true, false])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true, false]
                        [true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true]))
                    (.leaf ![0, 1, 4, 3, 2] [true, true, true]
                      [false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true])
                    (.leaf ![0, 1, 4, 3, 2] [true, true, true]
                      [false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false]))
                  (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                    [false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true])))
              (.leaf ![0, 2, 4, 1, 3] [true, true, false, false, true]
                [true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true]))))
        (.node 13
          (.node 14
            (.leaf ![0, 1, 2, 3, 4] [true]
              [false, false, true, true, false])
            (.leaf ![0, 1, 2, 3, 4] [true]
              [true, true, true, true, false, true, false, true, false, false, false, false, false, false, true])
            (.node 3
              (.node 9
                (.leaf ![0, 1, 2, 3, 4] [false, true]
                  [true, true, false, false, true])
                (.node 2
                  (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                    [false, false, true, true, false])
                  (.leaf ![0, 1, 2, 3, 4] [false, true]
                    [true, true, false, false, true, true, false, true, false, true, true, false, false, true, true, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true])
                  (.node 4
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                      [true, true, false, false, true])
                    (.node 5
                      (.node 6
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true, false]
                          [true, true, false, true, true])
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true]
                          [true, true, true, true, true, false, false, true, true, false, false, false, true, true, false])
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true]
                          [true, true, true, false, true, false, false, true, true, false, false, true, true, true, false]))
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, false]
                        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, false, true, true]
                        [true, false, false, true, true, true, false, false, true, true]))
                    (.leaf ![0, 1, 2, 3, 4] [false, true]
                      [true, true, true, false, true, true, false, true, true, true, true, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, true])))
                (.node 2
                  (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                    [false, false, true, true, true])
                  (.leaf ![0, 1, 2, 3, 4] [false, true]
                    [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true])
                  (.node 4
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                      [true, true, false, false, false])
                    (.node 5
                      (.node 6
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true, false]
                          [true, true, false, true, true])
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true]
                          [true, true, true, true, true, true, false, true, true, false, false, false, false, true, true])
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true]
                          [true, true, true, false, true, true, false, true, true, false, false, true, false, true, true]))
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true]
                        [true, false, false, true, true, true, true, true, true, true]))
                    (.leaf ![0, 1, 2, 3, 4] [false, true]
                      [true, true, true, false, true, true, true, false, true, true, true, true, false, false, false, true, true, false, false, true, false, true, false, false, true, true, false, false, false, true]))))
              (.node 12
                (.node 9
                  (.leaf ![0, 1, 2, 3, 4] [false, true]
                    [false, true, true, true, false])
                  (.leaf ![0, 1, 2, 3, 4] [false, true]
                    [true, true, true, false, false, false, false, true, true, false])
                  (.leaf ![0, 1, 2, 3, 4] [false, true]
                    [true, true, true, true, true, true, true, true, true, true]))
                (.node 1
                  (.leaf ![0, 1, 2, 3, 4] [true, true, false, true, true, true]
                    [true, true, false, false, true])
                  (.leaf ![0, 1, 2, 3, 4] [true, true, false, true, true, true]
                    [true, true, false, false, true, false, false, true, true, false])
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, false, true, false, true]
                    [true, true, false, false, false, true, false, true, true, false, false, false, true, false, true]))
                (.node 9
                  (.node 1
                    (.leaf ![0, 1, 2, 3, 4] [true, true, false, true, true, true]
                      [true, true, false, false, true])
                    (.leaf ![0, 1, 2, 3, 4] [true, true, false, true, true, true]
                      [true, true, false, false, true, false, false, true, true, false])
                    (.leaf ![0, 1, 2, 3, 4] [true, true, false, true, true, true, true, true, true]
                      [true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true]))
                  (.leaf ![0, 1, 4, 3, 2] [true, true, true]
                    [true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true])
                  (.leaf ![0, 1, 4, 3, 2] [true, true, true]
                    [true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false])))
              (.node 9
                (.leaf ![0, 1, 3, 2, 4] [false]
                  [true, true, true, true, true, true, false, true, true, true, true, true, true, false, false])
                (.node 5
                  (.node 6
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, false]
                      [true, true, false, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [true]
                      [true, true, false, false, true, true, true, true, false, true])
                    (.leaf ![0, 1, 2, 3, 4] [true]
                      [true, true, false, true, true, true, true, true, false, true]))
                  (.node 2
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true]
                      [true, false, false, false, false])
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true]
                      [true, false, true, false, true, false, true, true, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true]
                      [true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false]))
                  (.leaf ![0, 1, 2, 3, 4] [true]
                    [true, true, true, true, true, true, false, true, true, true, false, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, true, false, true, false, true]))
                (.node 5
                  (.node 6
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, false]
                      [true, true, false, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [true]
                      [true, true, false, false, true, true, true, true, false, true])
                    (.leaf ![0, 1, 2, 3, 4] [true]
                      [true, true, false, true, true, true, true, true, false, true]))
                  (.node 2
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true]
                      [true, false, false, false, true])
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true]
                      [true, true, true, false, true, false, true, true, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, false]
                      [true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false]))
                  (.leaf ![0, 1, 2, 3, 4] [true]
                    [true, true, true, true, true, true, false, true, true, true, false, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, true, false, true, false, true])))))
          (.node 14
            (.node 5
              (.node 6
                (.leaf ![0, 1, 2, 3, 4] [true, false, true]
                  [true, false, true, true, true])
                (.leaf ![0, 1, 2, 3, 4] [true]
                  [true, true, true, true, true, false, true, false, true, false, true, false, false, true, true])
                (.leaf ![0, 1, 2, 3, 4] [true]
                  [true, true, true, true, true, true, true, true, true, false, true, false, true, true, true]))
              (.node 6
                (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                  [true, true, false, true, true, true, false, true, false, true])
                (.leaf ![0, 1, 2, 3, 4] [true]
                  [true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, false, true, false, false, true, true, false, true, false, true, true])
                (.leaf ![0, 1, 2, 3, 4] [true]
                  [true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true]))
              (.leaf ![0, 1, 4, 2, 3] [true, true, true, true]
                [true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false]))
            (.leaf ![0, 1, 2, 3, 4] []
              [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false])
            (.node 5
              (.node 6
                (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                  [true, true, false, true, true])
                (.leaf ![0, 2, 1, 3, 4] [true, true]
                  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                (.leaf ![0, 2, 1, 3, 4] [true, true]
                  [false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true]))
              (.node 6
                (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                  [true, true, false, true, true, true, false, true, false, true])
                (.leaf ![0, 2, 1, 3, 4] [true, true]
                  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                (.leaf ![0, 2, 1, 3, 4] [true, true]
                  [false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true]))
              (.node 3
                (.node 9
                  (.leaf ![0, 1, 2, 3, 4] [false, true]
                    [true, true, false, false, true])
                  (.node 2
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                      [false, false, true, true, false])
                    (.leaf ![0, 1, 2, 3, 4] [false, true]
                      [true, true, false, false, true, true, false, true, false, true, true, false, false, true, true, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true])
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, false, false, true]
                      [true, true, true, true, true, true, false, false, false, false]))
                  (.node 2
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                      [false, false, true, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [false, true]
                      [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true])
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, false, true]
                      [true, true, true, true, true, true, true, true, false, false])))
                (.node 9
                  (.node 1
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, false, false]
                      [true, false, false, false, false])
                    (.leaf ![0, 1, 3, 2, 4] [true, true, true, false, true, true, true, false]
                      [false, false, true, false, false, true, true, false, true, true])
                    (.leaf ![0, 1, 3, 2, 4] [true, true, true, false, true, true, true]
                      [false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true]))
                  (.leaf ![0, 1, 4, 3, 2] [true, true, true]
                    [false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true])
                  (.leaf ![0, 1, 4, 3, 2] [true, true, true]
                    [false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false]))
                (.leaf ![0, 2, 4, 3, 1] [false, true]
                  [false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true]))))
          (.node 14
            (.leaf ![0, 1, 2, 3, 4] [true, true]
              [false, true, true, false, false, true, false, true, false, true])
            (.leaf ![0, 1, 2, 3, 4] []
              [true, true, false, false, true, false, false, false, false, false])
            (.node 5
              (.node 6
                (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                  [true, true, false, true, false])
                (.leaf ![0, 1, 3, 2, 4] [true, true, false, false, true, true]
                  [true, false, true, false, true, true, false, true, false, false, true, false, true, false, false])
                (.leaf ![0, 1, 3, 2, 4] [true, true, false, false, false, true]
                  [false, false, true, true, true, true, false, false, false, false, true, true, true, false, false]))
              (.node 6
                (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                  [true, true, false, true, false, true, false, true, false, true])
                (.leaf ![0, 2, 1, 3, 4] [true, true]
                  [true, false, true, false, false, true, false, true, false, false, true, false, true, false, false, true, false, true, false, false, true, false, true, false, false])
                (.leaf ![0, 2, 1, 3, 4] [true, true]
                  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]))
              (.leaf ![0, 2, 4, 1, 3] [true, false, false, false, true]
                [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false])))))
      (.leaf ![0, 1, 2, 3, 4] []
        [false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true]))
    (.node 7
      (.node 11
        (.leaf ![0, 1, 2, 3, 4] [true]
          [true, true, false, false, false])
        (.node 13
          (.leaf ![0, 1, 2, 3, 4] [true]
            [true, false, true, false, false])
          (.node 5
            (.node 6
              (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                [true, false, false, true, true])
              (.leaf ![0, 1, 2, 3, 4] [false, true, true]
                [true, false, true, true, true, true, false, false, false, false, false, true, false, true, true])
              (.leaf ![0, 1, 2, 3, 4] [false, true, true]
                [true, false, false, true, true, true, true, false, true, false, false, false, false, true, true]))
            (.node 6
              (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                [true, false, false, true, true, false, true, true, true, false])
              (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                [false, false, false, true, true, true, true, false, true, false])
              (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                [false, true, false, true, true, false, true, false, true, false]))
            (.leaf ![0, 1, 2, 3, 4] [true]
              [true, true, true, false, false, true, false, false, false, false]))
          (.node 5
            (.node 6
              (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                [true, false, false, true, true])
              (.leaf ![0, 1, 2, 3, 4] [false]
                [true, true, true, false, false, false, true, true, true, true, false, false, false, true, true, true, true, false, false, false, true, true, true, true, false, false, false, true, true, true, true, false, false, false, true])
              (.leaf ![0, 1, 2, 3, 4] [false]
                [true, true, true, false, true, false, true, true, true, true, false, true, false, true, true, true, true, false, true, false, true, true, true, true, false, true, false, true, true, true, true, false, true, false, true]))
            (.node 6
              (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                [true, false, false, true, true, false, true, true, true, false])
              (.leaf ![0, 1, 3, 4, 2] [true]
                [true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false])
              (.leaf ![0, 1, 3, 4, 2] [true]
                [true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false]))
            (.leaf ![0, 1, 2, 3, 4] [true]
              [true, true, true, false, false, true, true, false, false, false])))
        (.node 13
          (.leaf ![0, 1, 2, 3, 4] [true]
            [true, false, true, false, false])
          (.node 5
            (.node 6
              (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                [true, false, false, true, true])
              (.leaf ![0, 1, 2, 3, 4] [true]
                [true, true, true, false, false, false, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, false, false, false, false])
              (.leaf ![0, 1, 2, 3, 4] [true]
                [true, true, true, false, false, true, false, true, true, true, true, false, false, true, true, true, false, false, true, true, true, false, true, false, false]))
            (.node 2
              (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                [true, true, false, false, true])
              (.node 3
                (.node 4
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                    [false, false, true, true, false])
                  (.node 6
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                      [true, false, false, true, true, false, true, true, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [true]
                      [true, true, true, false, false, true, true, false, true, true, false, true, false, false, false])
                    (.leaf ![0, 1, 2, 3, 4] [true]
                      [true, true, true, false, false, false, true, false, true, true, false, true, true, false, false]))
                  (.node 9
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true]
                      [true, false, false, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                      [true, true, false, false, true, false, true, false, false, true, true, false, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, false])
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                      [true, true, false, false, true, true, true, false, false, true, true, true, true, false, true, true, true, false, true, true, true, true, false, false, true, true, true, false, false, true])))
                (.node 1
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, false, false]
                    [true, false, false, false, false])
                  (.node 4
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                      [false, false, true, true, false])
                    (.node 6
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                        [true, false, false, true, true, false, true, true, true, true])
                      (.leaf ![0, 1, 2, 3, 4] [true]
                        [true, true, true, false, false, true, true, false, true, true, false, true, false, false, false])
                      (.leaf ![0, 1, 2, 3, 4] [true]
                        [true, true, true, false, false, false, true, false, true, true, false, true, true, false, false]))
                    (.node 8
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, false, false]
                        [false, true, true, true, true])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true]
                        [false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true])
                      (.node 10
                        (.node 6
                          (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                            [false, true, true, true, true])
                          (.leaf ![0, 1, 2, 3, 4] [true, true, true, false, false]
                            [true, true, true, true, true, false, true, false, true, true, true, false, true, false, false])
                          (.leaf ![0, 1, 2, 3, 4] [true, true, true, false, false]
                            [true, false, true, true, true, true, true, true, true, true, false, false, true, false, false]))
                        (.leaf ![0, 2, 4, 3, 1] [true]
                          [true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false])
                        (.node 12
                          (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, false, false, false]
                            [true, true, true, true, true, true, true, true, true, true])
                          (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                            [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                          (.node 6
                            (.leaf ![0, 1, 2, 4, 3] [true, true, true]
                              [true, true, true, true, true, true, true, true, true, true])
                            (.leaf ![0, 1, 2, 4, 3] [true, true, true, true, true, true, false, false, true, true]
                              [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                            (.leaf ![0, 1, 2, 4, 3] [true, true, true, true, true, true, true, false, true, true]
                              [false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true]))))))
                  (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true]
                    [false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false]))
                (.leaf ![0, 1, 2, 3, 4] [false, true, true]
                  [true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true]))
              (.node 6
                (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                  [true, true, false, true, true, false, false, true, true, true])
                (.leaf ![0, 1, 2, 3, 4] [true]
                  [true, true, true, true, false, true, true, false, true, true, false, false, false, false, false])
                (.leaf ![0, 1, 2, 3, 4] [true]
                  [true, true, true, true, false, false, true, false, true, true, false, false, true, false, false])))
            (.leaf ![0, 2, 4, 3, 1] [true]
              [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false]))
          (.node 5
            (.node 6
              (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                [true, false, false, true, true])
              (.leaf ![0, 1, 2, 3, 4] [false, true, false]
                [true, false, true, true, false, false, false, true, false, true, true, true, false, false, true])
              (.leaf ![0, 1, 2, 3, 4] [false, true, false]
                [true, false, false, true, false, false, true, true, true, true, true, false, false, false, true]))
            (.node 6
              (.leaf ![0, 1, 2, 3, 4] [true, true, false]
                [true, false, false, true, true, false, true, true, true, false])
              (.leaf ![0, 1, 2, 3, 4] [false, true, false, true]
                [false, false, false, true, false, true, false, false, true, true])
              (.leaf ![0, 1, 2, 3, 4] [false, true, false, true]
                [false, true, false, true, false, false, false, false, true, true]))
            (.leaf ![0, 1, 2, 3, 4] [true]
              [true, false, true, false, false, true, true, false, false, false]))))
      (.node 11
        (.node 14
          (.leaf ![0, 1, 2, 3, 4] [true]
            [false, true, false, true, true])
          (.leaf ![0, 1, 2, 3, 4] [false, false]
            [true, false, false, true, false, true, true, false, false, false, false, false, true, false, true, true, true, false, true, true])
          (.node 3
            (.node 9
              (.leaf ![0, 1, 2, 3, 4] [true, true]
                [true, true, false, false, true])
              (.node 2
                (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                  [false, false, true, true, false])
                (.leaf ![0, 1, 2, 3, 4] [true, true]
                  [true, true, false, false, true, true, false, true, false, true, true, false, false, true, true, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true])
                (.node 4
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                    [true, true, false, false, true])
                  (.node 12
                    (.node 5
                      (.node 6
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true]
                          [true, true, true, true, false])
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                          [true, true, true, true, true, false, true, true, true, false, false, false, true, true, false])
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                          [true, true, true, false, true, false, true, true, true, false, false, true, true, true, false]))
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, false]
                        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                      (.node 6
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true, false, true, true, true]
                          [false, true, true, true, false, true, true, true, true, false, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true])
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true, false, true, true, true, false, false]
                          [true, true, true, true, true, true, true, true, true, true, true, false, true, false, true])
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true, false, true, true, true, false, false]
                          [true, true, true, true, true, true, false, true, true, true, true, false, true, true, true])))
                    (.leaf ![0, 1, 2, 4, 3] [true, true]
                      [true, true, true, false, true, true, false, false, false, true, true, true, true, true, true, true, false, true, false, true, false, false, true, true, false])
                    (.leaf ![0, 1, 2, 3, 4] [true, true]
                      [false, true, true, false, true, false, true, true, false, true]))
                  (.leaf ![0, 1, 2, 3, 4] [true, true]
                    [true, true, true, false, true, true, false, true, true, true, true, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, true])))
              (.node 2
                (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                  [false, false, true, true, true])
                (.leaf ![0, 1, 2, 3, 4] [true, true]
                  [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true])
                (.node 4
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                    [true, true, false, false, false])
                  (.node 12
                    (.node 5
                      (.node 6
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true]
                          [true, true, true, true, false])
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                          [true, true, true, true, true, true, true, true, true, false, false, false, false, true, true])
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                          [true, true, true, false, true, true, true, true, true, false, false, true, false, true, true]))
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                      (.node 6
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true, false, true, true, false]
                          [true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true, false, true, true])
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true, false, false]
                          [true, true, true, false, false, true, true, true, true, true, true, true, true, false, true])
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true, false, false]
                          [true, true, true, false, false, true, false, true, true, true, true, true, true, true, true])))
                    (.leaf ![0, 1, 2, 4, 3] [true, true]
                      [true, true, true, false, true, true, false, false, false, true, true, true, true, true, true, true, false, true, false, true, false, false, true, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [true, true]
                      [false, true, true, false, true, true, false, false, false, true]))
                  (.leaf ![0, 1, 2, 3, 4] [true, true]
                    [true, true, true, false, true, true, true, false, true, true, true, true, false, false, false, true, true, false, false, true, false, true, false, false, true, true, false, false, false, true]))))
            (.node 12
              (.node 9
                (.leaf ![0, 1, 2, 3, 4] [true, true]
                  [false, true, true, true, false])
                (.leaf ![0, 1, 2, 3, 4] [true, true]
                  [true, true, true, false, false, false, false, true, true, false])
                (.leaf ![0, 1, 2, 3, 4] [true, true]
                  [true, true, true, true, true, true, true, true, true, true]))
              (.node 13
                (.node 1
                  (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true]
                    [true, true, false, false, true])
                  (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true]
                    [true, true, false, false, true, false, false, true, true, false])
                  (.leaf ![0, 1, 2, 4, 3] [true, true, true]
                    [true, true, true, true, true, false, true, true, true, true, true, true, false, true, false]))
                (.node 1
                  (.leaf ![0, 1, 2, 3, 4] [false, true, true, false, true, true]
                    [true, true, false, false, true])
                  (.leaf ![0, 1, 2, 3, 4] [false, true, true, false, true, true]
                    [true, true, false, false, true, false, false, true, true, false])
                  (.leaf ![0, 1, 2, 3, 4] [false, true, false, false, true, false, false, true, true]
                    [true, true, false, false, true, false, true, true, true, false, false, false, false, true, false]))
                (.leaf ![0, 1, 4, 3, 2] [false, true]
                  [true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true]))
              (.node 13
                (.node 1
                  (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true]
                    [true, true, false, false, true])
                  (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true]
                    [true, true, false, false, true, false, false, true, true, false])
                  (.node 9
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true, true, true]
                      [true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [true, true]
                      [true, true, true, true, true, true, true, false, true, false])
                    (.leaf ![0, 1, 2, 3, 4] [true, true]
                      [true, false, true, true, true, true, true, false, false, true])))
                (.node 9
                  (.node 1
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true]
                      [true, false, false, false, false])
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, false, true, true]
                      [true, true, false, false, true, false, false, true, true, false])
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, false, true, true, true, true, true]
                      [true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true]))
                  (.leaf ![0, 1, 4, 3, 2] [false, true, true]
                    [true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true])
                  (.leaf ![0, 1, 4, 3, 2] [false, true, true]
                    [true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false]))
                (.node 1
                  (.leaf ![0, 1, 2, 3, 4] [false, true, true, false, true, true]
                    [true, true, false, false, true])
                  (.leaf ![0, 1, 2, 3, 4] [false, true, true, false, true, true]
                    [true, true, false, false, true, false, false, true, true, false])
                  (.node 9
                    (.leaf ![0, 1, 2, 3, 4] [false, true, false, true, true, true, true, true]
                      [true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [true, true]
                      [true, true, true, true, true, true, true, false, true, false])
                    (.leaf ![0, 1, 2, 3, 4] [true, true]
                      [true, false, true, true, true, true, true, false, false, true])))))
            (.node 13
              (.node 12
                (.node 9
                  (.leaf ![0, 1, 2, 3, 4] [true, true]
                    [false, true, true, true, false])
                  (.leaf ![0, 1, 2, 4, 3] [true, true]
                    [false, false, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, false])
                  (.leaf ![0, 1, 2, 4, 3] [true, true]
                    [false, false, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true]))
                (.node 5
                  (.node 6
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true]
                      [true, true, false, false, true])
                    (.leaf ![0, 1, 2, 3, 4] [false, true]
                      [true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, false, false, false, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, false, false, false, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, false, false, false, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, false, false, false, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, false, false, false, false, true, true, true, true, false, false, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [false, true]
                      [true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, false, true, true, true]))
                  (.node 9
                    (.node 10
                      (.node 2
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true, true]
                          [true, true, false, true, true])
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true]
                          [true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false])
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, false, false]
                          [false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false]))
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, false, true]
                        [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true])
                      (.node 6
                        (.leaf ![0, 1, 2, 4, 3] [false, true, true, true, true, true, true, true, true, true, true, true]
                          [true, true, true, true, true, true, true, true, true, true])
                        (.leaf ![0, 1, 2, 4, 3] [false, true, true, true, true, true, true, true, true, true, true, true]
                          [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                        (.leaf ![0, 1, 2, 4, 3] [false, true, true, true, true, true, true, true, true, true, true, true]
                          [true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true])))
                    (.node 2
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true]
                        [true, false, false, false, false])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true, true, true]
                        [true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true]
                        [true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false]))
                    (.node 2
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true]
                        [true, false, false, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true, true, true]
                        [true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, false]
                        [true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false])))
                  (.node 9
                    (.node 6
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true, true]
                        [false, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, false, true, true, true, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true, true]
                        [true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true, true]
                        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]))
                    (.node 10
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true, true, true]
                        [true, true, false, true, false, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true])
                      (.node 2
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true]
                          [true, false, false, false, false])
                        (.leaf ![0, 1, 2, 3, 4] [true, true]
                          [true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false])
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true]
                          [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true]))
                      (.leaf ![0, 1, 3, 2, 4] [false, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true]
                        [true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false]))
                    (.node 10
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true, true, true]
                        [true, true, false, true, false, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true])
                      (.node 2
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true]
                          [true, false, false, false, true])
                        (.leaf ![0, 1, 2, 3, 4] [true, true]
                          [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true])
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true]
                          [true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true]))
                      (.leaf ![0, 1, 3, 2, 4] [false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true]
                        [true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false]))))
                (.node 1
                  (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, false]
                    [true, true, false, false, true])
                  (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, false]
                    [true, true, false, false, true, false, false, true, true, false])
                  (.leaf ![0, 1, 2, 4, 3] [true, true, false]
                    [false, true, true, true, false, true, true, false, true, true, true, true, true, true, true])))
              (.node 9
                (.leaf ![0, 1, 3, 2, 4] [true]
                  [true, true, true, true, true, true, false, true, true, true, true, true, true, false, true])
                (.node 5
                  (.node 6
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                      [true, true, false, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [true]
                      [true, true, true, false, true, false, true, true, false, true])
                    (.leaf ![0, 1, 2, 3, 4] [true]
                      [true, true, true, true, true, false, false, true, false, true]))
                  (.node 2
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, false, true, true, true]
                      [true, false, false, false, false])
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, false, true]
                      [true, false, true, false, false, true, true, true, true, false])
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, false, true, true, true]
                      [true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false]))
                  (.leaf ![0, 1, 2, 3, 4] [false]
                    [true, false, false, true, true, false, true, true, true, true, false, true, true, true, true, false, false, true, false, false, true, true, false, true, true, true, true, false, true, true, true, true, false, false, true, false, false, true, true, false, true, true, true, true, false, true, true, true, true, false, false, true, false, false, true, true, false, true, true, true, true, false, true, true, true, true, false, false, true, false, false, true, true, false, true, true, true, true, false, true, true, true, true, false, false]))
                (.node 5
                  (.node 6
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                      [true, true, false, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [true]
                      [true, true, true, false, true, false, true, true, false, true])
                    (.leaf ![0, 1, 2, 3, 4] [true]
                      [true, true, true, true, true, false, false, true, false, true]))
                  (.node 2
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, false, true, true, true]
                      [true, false, false, false, true])
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, false, true]
                      [true, true, true, false, false, true, true, true, true, false])
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, false, true, true, false]
                      [true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false]))
                  (.leaf ![0, 1, 2, 3, 4] [false]
                    [true, false, false, true, true, false, true, true, true, true, false, true, true, true, true, false, false, true, false, false, true, true, false, true, true, true, true, false, true, true, true, true, false, false, true, false, false, true, true, false, true, true, true, true, false, true, true, true, true, false, false, true, false, false, true, true, false, true, true, true, true, false, true, true, true, true, false, false, true, false, false, true, true, false, true, true, true, true, false, true, true, true, true, false, false])))
              (.leaf ![0, 1, 4, 3, 2] [false, true]
                [true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true]))))
        (.node 13
          (.node 14
            (.leaf ![0, 1, 2, 3, 4] [true]
              [false, false, true, true, true])
            (.leaf ![0, 1, 2, 3, 4] [false, true, true]
              [false, true, false, false, true, true, true, false, true, true, false, false, true, false, false])
            (.node 3
              (.node 9
                (.leaf ![0, 1, 2, 3, 4] [true, true]
                  [true, true, false, false, true])
                (.node 2
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                    [false, false, true, true, false])
                  (.leaf ![0, 1, 2, 3, 4] [true, true]
                    [true, true, false, false, true, true, false, true, false, true, true, false, false, true, true, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true])
                  (.node 4
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                      [true, true, false, false, true])
                    (.node 5
                      (.node 6
                        (.leaf ![0, 1, 2, 3, 4] [false, true, false, false]
                          [true, true, false, false, false])
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                          [true, true, true, true, true, false, false, true, true, false, false, false, true, true, false])
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                          [true, true, true, false, true, false, false, true, true, false, false, true, true, true, false]))
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, false]
                        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, false, true]
                        [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true]))
                    (.leaf ![0, 1, 2, 3, 4] [true, true]
                      [true, true, true, false, true, true, false, true, true, true, true, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, true])))
                (.node 2
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                    [false, false, true, true, true])
                  (.leaf ![0, 1, 2, 3, 4] [true, true]
                    [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true])
                  (.node 4
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                      [true, true, false, false, false])
                    (.node 5
                      (.node 6
                        (.leaf ![0, 1, 2, 3, 4] [false, true, false, false]
                          [true, true, false, false, false])
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                          [true, true, true, true, true, true, false, true, true, false, false, false, false, true, true])
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                          [true, true, true, false, true, true, false, true, true, false, false, true, false, true, true]))
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true]
                        [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true]))
                    (.leaf ![0, 1, 2, 3, 4] [true, true]
                      [true, true, true, false, true, true, true, false, true, true, true, true, false, false, false, true, true, false, false, true, false, true, false, false, true, true, false, false, false, true]))))
              (.node 12
                (.node 9
                  (.leaf ![0, 1, 2, 3, 4] [true, true]
                    [false, true, true, true, false])
                  (.leaf ![0, 1, 2, 3, 4] [true, true]
                    [true, true, true, false, false, false, false, true, true, false])
                  (.leaf ![0, 1, 2, 3, 4] [true, true]
                    [true, true, true, true, true, true, true, true, true, true]))
                (.leaf ![0, 1, 4, 3, 2] [false, true]
                  [true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false])
                (.node 1
                  (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true]
                    [true, false, false, false, true])
                  (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true]
                    [true, false, false, false, true, false, true, true, true, false])
                  (.node 9
                    (.leaf ![0, 1, 2, 3, 4] [false, true, true, false, true, true, true, true]
                      [true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [true, true]
                      [true, true, true, true, true, true, true, false, true, false])
                    (.leaf ![0, 1, 2, 3, 4] [true, true]
                      [true, false, true, true, true, true, true, false, false, true]))))
              (.leaf ![0, 1, 4, 3, 2] [false, true]
                [true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, false])))
          (.node 14
            (.leaf ![0, 1, 2, 3, 4] [false, true]
              [true, false, true, false, true, false, true, true, false, false])
            (.leaf ![0, 1, 2, 3, 4] []
              [true, false, false, false, false, false, true, true, true, true])
            (.node 5
              (.node 6
                (.leaf ![0, 1, 2, 3, 4] [false, true, false, true]
                  [true, true, false, true, true])
                (.leaf ![0, 1, 3, 2, 4] [false, true, true, false, true, false]
                  [true, true, true, false, true, false, false, true, true, true, true, false, false, false, false])
                (.leaf ![0, 1, 3, 2, 4] [false, true, true, false, false, false]
                  [false, true, true, true, true, false, false, false, true, true, true, true, false, false, false]))
              (.node 6
                (.leaf ![0, 1, 2, 3, 4] [false, true, false, true]
                  [true, true, false, true, true, true, false, true, false, true])
                (.leaf ![0, 2, 1, 3, 4] [true, false]
                  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                (.leaf ![0, 2, 1, 3, 4] [true, false]
                  [false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true]))
              (.leaf ![0, 2, 4, 1, 3] [false, true, false, false, true]
                [true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true])))
          (.node 14
            (.leaf ![0, 1, 2, 3, 4] [false, true]
              [true, true, true, false, true, true, true, true, false, true])
            (.leaf ![0, 1, 2, 3, 4] [true, false, false, false, true, false, false, false, true]
              [true, true, true, true, true, true, true, true, true, true])
            (.node 5
              (.node 6
                (.leaf ![0, 1, 3, 2, 4] [false, true, true]
                  [false, true, true, false, false])
                (.node 3
                  (.node 9
                    (.leaf ![0, 1, 2, 3, 4] [true, true]
                      [true, true, false, false, true])
                    (.node 2
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                        [false, false, true, true, false])
                      (.leaf ![0, 1, 2, 3, 4] [true, true]
                        [true, true, false, false, true, true, false, true, false, true, true, false, false, true, true, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                        [true, false, true, true, true, false, false, true, true, false, false, false, true, true, false]))
                    (.node 2
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                        [false, false, true, true, true])
                      (.leaf ![0, 1, 2, 3, 4] [true, true]
                        [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                        [true, false, true, true, true, true, false, true, true, false, false, false, false, true, true])))
                  (.node 9
                    (.node 1
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, false, false]
                        [true, false, false, false, false])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true]
                        [true, false, true, false, true, false, true, false, true, false])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true, false]
                        [true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true]))
                    (.leaf ![0, 1, 4, 3, 2] [false, true, true]
                      [false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true])
                    (.leaf ![0, 1, 4, 3, 2] [false, true, true]
                      [false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false]))
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, false, true, true, true, true, false, false, false, true, true, true, false, true, false]
                    [false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true]))
                (.node 3
                  (.node 9
                    (.leaf ![0, 1, 2, 3, 4] [true, true]
                      [true, true, false, false, true])
                    (.node 2
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                        [false, false, true, true, false])
                      (.leaf ![0, 1, 2, 3, 4] [true, true]
                        [true, true, false, false, true, true, false, true, false, true, true, false, false, true, true, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                        [true, false, true, false, true, false, false, true, true, false, false, true, true, true, false]))
                    (.node 2
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                        [false, false, true, true, true])
                      (.leaf ![0, 1, 2, 3, 4] [true, true]
                        [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                        [true, false, true, false, true, true, false, true, true, false, false, true, false, true, true])))
                  (.node 9
                    (.node 1
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, false, false]
                        [true, false, false, false, false])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true]
                        [true, false, true, false, true, false, true, false, true, false])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true, false]
                        [true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true]))
                    (.leaf ![0, 1, 4, 3, 2] [false, true, true]
                      [false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true])
                    (.leaf ![0, 1, 4, 3, 2] [false, true, true]
                      [false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false]))
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, false, true, false, true, true, false, true, false, false, false, true, true, false, false, true, false]
                    [false, true, false, false, true, true, false, true, false, false, true, true, false, true, false, false, true, true, false, true, false, false, true, true, false, true, false, false, true, true])))
              (.node 6
                (.leaf ![0, 1, 3, 2, 4] [false, true, true]
                  [false, true, true, false, false, true, true, false, true, true])
                (.node 3
                  (.node 9
                    (.leaf ![0, 1, 2, 3, 4] [true, true]
                      [true, true, false, false, true])
                    (.node 2
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                        [false, false, true, true, false])
                      (.leaf ![0, 1, 2, 3, 4] [true, true]
                        [true, true, false, false, true, true, false, true, false, true, true, false, false, true, true, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true]
                        [false, false, false, false, true, true, false, true, true, true, false, true, true, true, false]))
                    (.node 2
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                        [false, false, true, true, true])
                      (.leaf ![0, 1, 2, 3, 4] [true, true]
                        [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true]
                        [false, true, false, false, true, true, false, true, false, false, true, true, true, true, true])))
                  (.node 9
                    (.node 1
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, false, false]
                        [true, false, false, false, false])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true]
                        [true, false, true, false, true, false, true, false, true, false])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true, false]
                        [true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true]))
                    (.leaf ![0, 1, 4, 3, 2] [false, true, true]
                      [false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true])
                    (.leaf ![0, 1, 4, 3, 2] [false, true, true]
                      [false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false]))
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                    [true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true]))
                (.node 3
                  (.node 9
                    (.leaf ![0, 1, 2, 3, 4] [true, true]
                      [true, true, false, false, true])
                    (.node 2
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                        [false, false, true, true, false])
                      (.leaf ![0, 1, 2, 3, 4] [true, true]
                        [true, true, false, false, true, true, false, true, false, true, true, false, false, true, true, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true]
                        [false, false, false, true, true, true, false, true, true, true, false, false, true, true, false]))
                    (.node 2
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                        [false, false, true, true, true])
                      (.leaf ![0, 1, 2, 3, 4] [true, true]
                        [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true]
                        [false, true, false, true, true, true, false, true, false, false, true, false, true, true, true])))
                  (.node 9
                    (.node 1
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, false, false]
                        [true, false, false, false, false])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true]
                        [true, false, true, false, true, false, true, false, true, false])
                      (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, true, true, false]
                        [true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true]))
                    (.leaf ![0, 1, 4, 3, 2] [false, true, true]
                      [false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true])
                    (.leaf ![0, 1, 4, 3, 2] [false, true, true]
                      [false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false]))
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                    [false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true])))
              (.leaf ![0, 2, 4, 1, 3] [false, true, false, false, true]
                [true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true]))))
        (.node 13
          (.node 14
            (.leaf ![0, 1, 2, 3, 4] [true]
              [false, false, true, true, true])
            (.leaf ![0, 1, 2, 3, 4] [false]
              [true, true, true, true, false, true, false, true, false, false, false, false, false, false, true])
            (.node 3
              (.node 9
                (.leaf ![0, 1, 2, 3, 4] [true, true]
                  [true, true, false, false, true])
                (.node 2
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                    [false, false, true, true, false])
                  (.leaf ![0, 1, 2, 3, 4] [true, true]
                    [true, true, false, false, true, true, false, true, false, true, true, false, false, true, true, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true])
                  (.node 4
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                      [true, true, false, false, true])
                    (.node 5
                      (.node 6
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true, false]
                          [true, true, false, true, true])
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                          [true, true, true, true, true, false, false, true, true, false, false, false, true, true, false])
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                          [true, true, true, false, true, false, false, true, true, false, false, true, true, true, false]))
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, false]
                        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, false, true, true]
                        [true, false, false, true, true, true, false, false, true, true]))
                    (.leaf ![0, 1, 2, 3, 4] [true, true]
                      [true, true, true, false, true, true, false, true, true, true, true, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, true])))
                (.node 2
                  (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                    [false, false, true, true, true])
                  (.leaf ![0, 1, 2, 3, 4] [true, true]
                    [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true])
                  (.node 4
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                      [true, true, false, false, false])
                    (.node 5
                      (.node 6
                        (.leaf ![0, 1, 2, 3, 4] [false, true, true, false]
                          [true, true, false, true, true])
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                          [true, true, true, true, true, true, false, true, true, false, false, false, false, true, true])
                        (.leaf ![0, 1, 2, 3, 4] [true, true, true]
                          [true, true, true, false, true, true, false, true, true, false, false, true, false, true, true]))
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                      (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true]
                        [true, false, false, true, true, true, true, true, true, true]))
                    (.leaf ![0, 1, 2, 3, 4] [true, true]
                      [true, true, true, false, true, true, true, false, true, true, true, true, false, false, false, true, true, false, false, true, false, true, false, false, true, true, false, false, false, true]))))
              (.node 12
                (.node 9
                  (.leaf ![0, 1, 2, 3, 4] [true, true]
                    [false, true, true, true, false])
                  (.leaf ![0, 1, 2, 3, 4] [true, true]
                    [true, true, true, false, false, false, false, true, true, false])
                  (.leaf ![0, 1, 2, 3, 4] [true, true]
                    [true, true, true, true, true, true, true, true, true, true]))
                (.node 1
                  (.leaf ![0, 1, 2, 3, 4] [false, true, false, true, true, true]
                    [true, true, false, false, true])
                  (.leaf ![0, 1, 2, 3, 4] [false, true, false, true, true, true]
                    [true, true, false, false, true, false, false, true, true, false])
                  (.leaf ![0, 1, 2, 3, 4] [false, true, true, true, true, false, true, false, true]
                    [true, true, false, false, false, true, false, true, true, false, false, false, true, false, true]))
                (.node 9
                  (.node 1
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true]
                      [true, false, false, false, false])
                    (.leaf ![0, 1, 2, 3, 4] [false, true, false, true, true, true]
                      [true, true, false, false, true, false, false, true, true, false])
                    (.leaf ![0, 1, 2, 3, 4] [false, true, false, true, true, true, true, true, true]
                      [true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true]))
                  (.leaf ![0, 1, 4, 3, 2] [false, true, true]
                    [true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true])
                  (.leaf ![0, 1, 4, 3, 2] [false, true, true]
                    [true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false])))
              (.node 9
                (.leaf ![0, 1, 3, 2, 4] [true]
                  [true, true, true, true, true, true, false, true, true, true, true, true, true, false, false])
                (.node 5
                  (.node 6
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, false]
                      [true, true, false, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [true]
                      [true, true, false, false, true, true, true, true, false, false])
                    (.leaf ![0, 1, 2, 3, 4] [true]
                      [true, true, false, true, true, true, false, true, false, false]))
                  (.node 2
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true]
                      [true, false, false, false, false])
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true]
                      [true, false, true, false, true, false, true, true, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true]
                      [true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false]))
                  (.leaf ![0, 1, 2, 3, 4] [false]
                    [true, true, true, true, true, true, false, true, true, true, false, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, true, false, true, false, true]))
                (.node 5
                  (.node 6
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, false]
                      [true, true, false, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [true]
                      [true, true, false, false, true, true, true, true, false, false])
                    (.leaf ![0, 1, 2, 3, 4] [true]
                      [true, true, false, true, true, true, false, true, false, false]))
                  (.node 2
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, true]
                      [true, false, false, false, true])
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true]
                      [true, true, true, false, true, false, true, true, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, true, true, false]
                      [true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false, true, true, false, false, false]))
                  (.leaf ![0, 1, 2, 3, 4] [false]
                    [true, true, true, true, true, true, false, true, true, true, false, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, true, false, true, false, true])))))
          (.node 14
            (.node 5
              (.node 6
                (.leaf ![0, 1, 2, 3, 4] [true, false, true]
                  [true, false, false, true, true])
                (.leaf ![0, 1, 2, 3, 4] [true]
                  [false, true, true, false, false, true, false, true, false, true, true, true, false, true, true])
                (.leaf ![0, 1, 2, 3, 4] [true]
                  [false, true, true, false, false, false, false, true, true, true, true, false, false, true, true]))
              (.node 6
                (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                  [true, true, false, true, true, true, false, true, false, true])
                (.leaf ![0, 1, 2, 3, 4] [false]
                  [true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, false, true, false, false, true, true, false, true, false, true, true])
                (.leaf ![0, 1, 2, 3, 4] [false]
                  [true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true]))
              (.leaf ![0, 1, 4, 2, 3] [true, false, false, true]
                [true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true]))
            (.leaf ![0, 1, 2, 3, 4] []
              [true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false])
            (.node 5
              (.node 6
                (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                  [true, true, false, true, true])
                (.leaf ![0, 2, 1, 3, 4] [true, true]
                  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                (.leaf ![0, 2, 1, 3, 4] [true, true]
                  [false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true]))
              (.node 6
                (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                  [true, true, false, true, true, true, false, true, false, true])
                (.leaf ![0, 2, 1, 3, 4] [true, true]
                  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])
                (.leaf ![0, 2, 1, 3, 4] [true, true]
                  [false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true]))
              (.node 3
                (.node 9
                  (.leaf ![0, 1, 2, 3, 4] [true, true]
                    [true, true, false, false, true])
                  (.node 2
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                      [false, false, true, true, false])
                    (.leaf ![0, 1, 2, 3, 4] [true, true]
                      [true, true, false, false, true, true, false, true, false, true, true, false, false, true, true, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true])
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, false, false, true]
                      [true, true, true, true, true, true, false, false, false, false]))
                  (.node 2
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true]
                      [false, false, true, true, true])
                    (.leaf ![0, 1, 2, 3, 4] [true, true]
                      [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true])
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, false, true]
                      [true, true, true, true, true, true, true, true, false, false])))
                (.node 9
                  (.node 1
                    (.leaf ![0, 1, 2, 3, 4] [true, true, true, true, false, false]
                      [true, false, false, false, false])
                    (.leaf ![0, 1, 3, 2, 4] [false, true, true, false, true, true, true, false]
                      [false, false, true, false, false, true, true, false, true, true])
                    (.leaf ![0, 1, 3, 2, 4] [false, true, true, false, true, true, true]
                      [false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true]))
                  (.leaf ![0, 1, 4, 3, 2] [false, true, true]
                    [false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true])
                  (.leaf ![0, 1, 4, 3, 2] [false, true, true]
                    [false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false]))
                (.leaf ![0, 2, 4, 3, 1] [true, true]
                  [false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true]))))
          (.node 14
            (.leaf ![0, 1, 2, 3, 4] [false, true]
              [false, true, true, false, false, true, false, true, false, true])
            (.leaf ![0, 1, 2, 3, 4] []
              [true, false, false, false, false, false, true, false, false, true])
            (.node 5
              (.node 6
                (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                  [true, true, false, true, false])
                (.leaf ![0, 1, 3, 2, 4] [false, true, false, false, true, true]
                  [true, false, true, false, true, true, false, true, false, false, true, false, true, false, false])
                (.leaf ![0, 1, 3, 2, 4] [false, true, false, false, false, true]
                  [false, false, true, true, true, true, false, false, false, false, true, true, true, false, false]))
              (.node 6
                (.leaf ![0, 1, 2, 3, 4] [false, true, true, true]
                  [true, true, false, true, false, true, false, true, false, true])
                (.leaf ![0, 2, 1, 3, 4] [true, true]
                  [true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false])
                (.leaf ![0, 2, 1, 3, 4] [true, true]
                  [false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false]))
              (.leaf ![0, 2, 4, 1, 3] [false, false, false, false, true]
                [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false])))))
      (.leaf ![0, 1, 2, 3, 4] []
        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])))

theorem FullFive.cert_ok : ok cert [] = true := by decide +kernel

/-! ## 4. The execution, relabelled to the given start -/

/-- The rule on patterns. -/
def FullFive.ruleOn (mv : (n : ℕ) → (ZMod n → ℕ) → Move) : ℕ → Move := fun m => mv 5 (toView m)

theorem FullFive.rr_of_perm (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (perm : Fin 5 → Fin 5) (hinj : Function.Injective perm) :
    axes.scheduler.allows axes.order (fun t => ({rob perm t} : Set (Fin 5))) := by
  rw [hs, ho]
  let π : Equiv.Perm (Fin 5) := Equiv.ofBijective perm (Finite.injective_iff_bijective.mp hinj)
  refine ⟨⟨fun t => ⟨rob perm t, rfl⟩, fun a t => ⟨5 * t + (π.symm a).val, by omega, ?_⟩⟩,
    ⟨π, fun t j hj => ?_⟩⟩
  · show a ∈ ({rob perm _} : Set (Fin 5))
    rw [Set.mem_singleton_iff]
    have h1 : rob perm (5 * t + (π.symm a).val) = π (π.symm a) := by
      unfold rob; congr 1; apply Fin.ext; simp only; omega
    rw [h1, Equiv.apply_symm_apply]
  · show ({rob perm t} : Set (Fin 5)) = {π j}
    congr 1; unfold rob; show perm _ = perm j; congr 1; exact Fin.ext hj

theorem FullFive.dest_comp (mv : (n : ℕ) → (ZMod n → ℕ) → Move) (c : C) {τ : Fin 5 → Fin 5}
    (hτ : Function.Surjective τ) (j : Fin 5) (o : Bool) :
    dest (n := 5) .none ⟨5, mv⟩ (c ∘ τ) o j =
      c (τ j) + sign o * (ruleOn mv (pat c (c (τ j)) o)).delta := by
  unfold dest
  have h := view_eq (c ∘ τ) j o
  have hp : pat (c ∘ τ) = pat c := by
    funext p o'; unfold pat; rw [occB_comp c hτ]
  rw [hp] at h
  exact congrArg (fun v => c (τ j) + sign o * (mv 5 v).delta) h

theorem FullFive.gathered_comp {c : C} {τ : Fin 5 → Fin 5} (hτ : Function.Surjective τ)
    (h : Gathered (c ∘ τ)) : Gathered c := by
  intro i j
  obtain ⟨i', rfl⟩ := hτ i
  obtain ⟨j', rfl⟩ := hτ j
  exact h i' j'

/-- **Every node of the 5-ring occupied, one robot per node** ([Navarra2025Oblivious] Lemma III.3 (p.6)). -/
theorem fullFive_never (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hkn : alg.robots ≤ w.n) (hng : ¬ Gathered (w.start alg.robots))
    (hc : Models.everyNodeOccupied (w.start alg.robots)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨n, h3, st⟩ := w
  obtain ⟨k, mv⟩ := alg
  simp only at h5 hkn hng hc ⊢
  subst h5
  have hsurj : Function.Surjective (st k) := fun x => hc x
  have hk : k = 5 := le_antisymm hkn (by
    have := Fintype.card_le_of_surjective _ hsurj
    simpa using this)
  subst hk
  -- the relabelling of the robots by their start nodes
  let τ : Fin 5 → Fin 5 := fun j => st 5 j
  have hτs : Function.Surjective τ := hsurj
  have hτi : Function.Injective τ := Finite.injective_iff_surjective.mpr hτs
  let π : Equiv.Perm (Fin 5) := Equiv.ofBijective τ ⟨hτi, hτs⟩
  have hπ : ∀ j, π j = τ j := fun _ => rfl
  have hst : ∀ j, FullFive.s0 (τ j) = st 5 j := fun j => by
    show ((st 5 j).val : ZMod 5) = st 5 j
    exact ZMod.natCast_zmod_val _
  obtain ⟨P, perm, pre, cyc, hcons, hleaf⟩ :=
    FullFive.ok_sound (FullFive.ruleOn mv) FullFive.cert [] FullFive.cert_ok
      (Consistent.nil _)
  have hinj : Function.Injective perm := by
    simp only [FullFive.leafOk, Bool.and_eq_true, decide_eq_true_eq] at hleaf
    exact hleaf.1.1.1.1
  let perm' : Fin 5 → Fin 5 := fun i => π.symm (perm i)
  have hinj' : Function.Injective perm' := fun a b h => hinj (π.symm.injective h)
  have hrob : ∀ t, τ (FullFive.rob perm' t) = FullFive.rob perm t := fun t => by
    show π (π.symm _) = _
    rw [Equiv.apply_symm_apply]; rfl
  let run := FullFive.runFrom (FullFive.ruleOn mv) perm (FullFive.ori pre cyc) 0 FullFive.s0
  let e : Execution axes ⟨5, h3, st⟩ ⟨5, mv⟩ :=
    { pos := fun t j => run t (τ j)
      active := fun t => {FullFive.rob perm' t}
      orient := fun t _ => FullFive.ori pre cyc t
      start := by
        funext j
        exact hst j
      step_active := fun t j hj => by
        have hj' : j = FullFive.rob perm' t := hj
        subst hj'
        rw [hm]
        show FullFive.stepR _ _ _ (0 + t) _ (τ (FullFive.rob perm' t)) = _
        rw [hrob, Nat.zero_add]
        unfold FullFive.stepR
        rw [Function.update_self]
        have := FullFive.dest_comp mv (run t) hτs (FullFive.rob perm' t) (FullFive.ori pre cyc t)
        rw [hrob] at this
        exact this.symm
      step_idle := fun t j hj => by
        have hj' : j ≠ FullFive.rob perm' t := hj
        have hne : τ j ≠ FullFive.rob perm t := by
          rw [← hrob]; exact fun h => hj' (hτi h)
        show FullFive.stepR _ _ _ (0 + t) _ (τ j) = _
        rw [Nat.zero_add]
        exact Function.update_of_ne hne _ _
      sched := FullFive.rr_of_perm axes hs ho perm' hinj' }
  exact ⟨e, not_gathers_of_forall fun t h =>
    FullFive.leaf_never hcons hleaf t (FullFive.gathered_comp hτs h)⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
