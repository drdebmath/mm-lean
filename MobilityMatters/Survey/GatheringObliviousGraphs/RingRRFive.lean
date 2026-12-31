module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Proofs
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.RingRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.WalkSound
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Capc

@[expose] public section

/-!
# The 5-node ring, four robots, a tower next to another occupied node: no rule gathers
(12 Nov 2026)

The start: robots `0, 1` on node `0`, robot `2` on node `1`, robot `3` on node `3` of the ring of
five nodes.  [Navarra2025Oblivious] Theorem III.3 puts the 5-ring starts with three occupied nodes
and a tower next to another occupied node among the unsolvable ones for `k ≥ 5` only, and its
Theorem V.1 claims GATHERRING on every other start; this start of `k = 4` robots is gathered by
**no** rule under round robin (`no_rule_gathers_five_four`), so the class of Theorem V.1 must
exclude it (`Models.fiveRingException` with `k ≥ 4`; `fiveRingException_start`).

**The proof is a checked certificate.**  On five nodes the view of a robot is its occupancy
pattern, a number below `16` (`pat`, `view_eq`), so a rule acts through `R m = mv 5 (toView m)`.
The certificate (`cert`, computed by `search/gathering-ring-rr/cert.py`) is a tree: an inner node
asks the rule's answer at one pattern and has a subtree for each answer; a leaf gives a
round-robin order and a lasso of orientations (a prefix, then a cycle repeated forever) whose run
— with the answers fixed on the branch — never gathers and comes back to the configuration it
started the cycle from.  The checker `ok` is run by `decide +kernel` (`cert_ok`); its soundness
(`ok_sound`, `leaf_never`) turns an accepted leaf into a periodic execution that is never
gathered, for every rule that agrees with the branch.  The tree has 352 nodes and 235 leaves; the
lassos have at most 100 rounds.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRFive

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
  (count_eq_zero_iff cap_none_eq PR Consistent)

/-! ## 1. Views as patterns -/

/-- A configuration of four robots on the ring of five nodes. -/
abbrev C := Fin 4 → ZMod 5

/-- Node `x` is occupied. -/
def occB (c : C) (x : ZMod 5) : Bool :=
  decide (c 0 = x) || decide (c 1 = x) || decide (c 2 = x) || decide (c 3 = x)

/-- For a configuration `c : C` and a node `x : ZMod 5`, `occB c x = true` holds exactly when some robot `j` satisfies `c j = x`, i.e. when `x` is occupied by at least one of the four robots. -/
theorem occB_iff (c : C) (x : ZMod 5) : occB c x = true ↔ ∃ j, c j = x := by
  constructor
  · intro h
    simp only [occB, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ((h | h) | h) | h <;> exact ⟨_, h⟩
  · rintro ⟨j, rfl⟩
    fin_cases j <;> simp [occB]

/-- With no multiplicity detection (`cap .none`), the capped number of robots at `x` in `c` is `1` when `occB c x` is true (some robot is at `x`) and `0` otherwise. -/
theorem capc (c : C) (x : ZMod 5) : cap .none (count c x) = if occB c x then 1 else 0 :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.cap_none_count_eq_ite_of_iff c x
    (occB c x) (occB_iff c x)

/-- The numerical value of a Boolean: `1` for `true` and `0` for `false`. -/
def bitv (b : Bool) : ℕ := if b then 1 else 0

/-- The occupancy pattern of the nodes `1, 2, 3, 4` of the frame. -/
def pat (c : C) (p : ZMod 5) (o : Bool) : ℕ :=
  bitv (occB c (p + sign o * 1)) + 2 * bitv (occB c (p + sign o * 2)) +
    4 * bitv (occB c (p + sign o * 3)) + 8 * bitv (occB c (p + sign o * 4))

/-- The view of a pattern. -/
def toView (m : ℕ) : ZMod 5 → ℕ := ![1, m % 2, m / 2 % 2, m / 4 % 2, m / 8 % 2]

/-- The four bits of the weighted sum `bitv a + 2 * bitv b + 4 * bitv c + 8 * bitv d` are recovered by successive halving: the sum modulo `2`, then the quotient by `2` modulo `2`, then by `4`, then by `8`, giving back `bitv a`, `bitv b`, `bitv c` and `bitv d` respectively. -/
theorem bits : ∀ a b c d : Bool,
    (bitv a + 2 * bitv b + 4 * bitv c + 8 * bitv d) % 2 = bitv a ∧
    (bitv a + 2 * bitv b + 4 * bitv c + 8 * bitv d) / 2 % 2 = bitv b ∧
    (bitv a + 2 * bitv b + 4 * bitv c + 8 * bitv d) / 4 % 2 = bitv c ∧
    (bitv a + 2 * bitv b + 4 * bitv c + 8 * bitv d) / 8 % 2 = bitv d := by
  decide

/-- Every element `z : ZMod 5` is one of the five literals `0`, `1`, `2`, `3` or `4`. -/
theorem zmod5_cases : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide

/-- **The view of a robot is the view of its pattern.** -/
theorem view_eq (c : C) (j : Fin 4) (o : Bool) :
    view .none c (c j) o = toView (pat c (c j) o) := by
  funext z
  obtain ⟨h1, h2, h3, h4⟩ := bits (occB c (c j + sign o * 1)) (occB c (c j + sign o * 2))
    (occB c (c j + sign o * 3)) (occB c (c j + sign o * 4))
  simp only [view]
  rcases zmod5_cases z with rfl | rfl | rfl | rfl | rfl
  · rw [mul_zero, add_zero, capc, if_pos ((occB_iff c _).2 ⟨j, rfl⟩)]; rfl
  · rw [capc]; exact h1.symm
  · rw [capc]; exact h2.symm
  · rw [capc]; exact h3.symm
  · rw [capc]; exact h4.symm

/-! ## 2. Runs with a rule given on patterns, and with a partial rule -/

/-- The robot of round `t` under the order `perm`. -/
def rob (perm : Fin 4 → Fin 4) (t : ℕ) : Fin 4 := perm ⟨t % 4, Nat.mod_lt _ (by norm_num)⟩

/-- One round under the rule `R` on patterns, with the orientation `o`. -/
def stepR (R : ℕ → Move) (perm : Fin 4 → Fin 4) (c : C) (t : ℕ) (o : Bool) : C :=
  Function.update c (rob perm t)
    (c (rob perm t) + sign o * (R (pat c (c (rob perm t)) o)).delta)

/-- One round under a partial rule; `none` when its answer is not given. -/
def stepP (P : PR) (perm : Fin 4 → Fin 4) (c : C) (t : ℕ) (o : Bool) : Option C :=
  (P.lookup (pat c (c (rob perm t)) o)).map fun m =>
    Function.update c (rob perm t) (c (rob perm t) + sign o * m.delta)

/-- If `hc : Consistent R P` (so `R` agrees with every answer given by the partial rule `P`) and a partial step `stepP P perm c t o` succeeds with value `c'`, then the full step `stepR R perm c t o` under `R` produces the same `c'`. -/
theorem stepP_sound {R : ℕ → Move} {P : PR} (hc : Consistent R P) {perm : Fin 4 → Fin 4}
    {c c' : C} {t : ℕ} {o : Bool} (h : stepP P perm c t o = some c') :
    stepR R perm c t o = c' := by
  unfold stepP at h
  cases hl : P.lookup (pat c (c (rob perm t)) o) with
  | none => rw [hl] at h; simp at h
  | some m =>
    rw [hl] at h; simp only [Option.map_some, Option.some.injEq] at h
    subst h; unfold stepR; rw [hc _ _ hl]

/-- Gathered, as a Boolean. -/
def gB (c : C) : Bool := decide (c 0 = c 1) && decide (c 1 = c 2) && decide (c 2 = c 3)

/-- If `h : Gathered c`, meaning all robots of `c` are on the same node, then the Boolean test `gB c` is `true`. -/
theorem gB_of {c : C} (h : Gathered c) : gB c = true := by
  simp [gB, h 0 1, h 1 2, h 2 3]

/-- The run from `c` at round `t0`, `i` rounds on, orientations `w`. -/
def runFrom (R : ℕ → Move) (perm : Fin 4 → Fin 4) (w : ℕ → Bool) (t0 : ℕ) (c : C) : ℕ → C
  | 0 => c
  | i + 1 => stepR R perm (runFrom R perm w t0 c i) (t0 + i) (w (t0 + i))

/-- One more round from starting time `t0` is the same as first taking the single step `stepR R perm c t0 (w t0)` and then running for `i` rounds from starting time `t0 + 1` under the orientation sequence `w`. -/
theorem runFrom_succ' (R : ℕ → Move) (perm : Fin 4 → Fin 4) (w : ℕ → Bool) (t0 : ℕ) (c : C) :
    ∀ i, runFrom R perm w t0 c (i + 1) = runFrom R perm w (t0 + 1) (stepR R perm c t0 (w t0)) i
  | 0 => by simp [runFrom]
  | i + 1 => by
    rw [runFrom, runFrom_succ' R perm w t0 c i, runFrom,
      show t0 + (i + 1) = t0 + 1 + i by omega]

/-- Running for `a + b` rounds from `t0` splits into running for `a` rounds from `t0`, then running for `b` rounds from `t0 + a` starting from the configuration reached after those `a` rounds. -/
theorem runFrom_add (R : ℕ → Move) (perm : Fin 4 → Fin 4) (w : ℕ → Bool) (t0 : ℕ) (c : C)
    (a : ℕ) : ∀ b, runFrom R perm w t0 c (a + b) =
      runFrom R perm w (t0 + a) (runFrom R perm w t0 c a) b
  | 0 => rfl
  | b + 1 => by
    rw [← Nat.add_assoc, runFrom, runFrom_add R perm w t0 c a b, runFrom,
      show t0 + (a + b) = t0 + a + b by omega]

/-- Every configuration of `f` rounds from `c` is not gathered, and every answer is given. -/
def walk (P : PR) (perm : Fin 4 → Fin 4) (w : ℕ → Bool) : ℕ → ℕ → C → Bool
  | 0, _, _ => true
  | f + 1, t, c => !gB c && (match stepP P perm c t (w t) with
      | none => false
      | some c' => walk P perm w f (t + 1) c')

/-- The configuration `f` rounds from `c` under a partial rule. -/
def runOpt (P : PR) (perm : Fin 4 → Fin 4) (w : ℕ → Bool) : ℕ → ℕ → C → Option C
  | 0, _, c => some c
  | f + 1, t, c => match stepP P perm c t (w t) with
      | none => none
      | some c' => runOpt P perm w f (t + 1) c'

/-- Thin application of the shared `walk_sound_generic`. -/
theorem walk_sound {R : ℕ → Move} {P : PR} (hc : Consistent R P) (perm : Fin 4 → Fin 4)
    (w : ℕ → Bool) : ∀ (f t : ℕ) (c : C), walk P perm w f t c = true →
      ∀ i < f, ¬ Gathered (runFrom R perm w t c i) :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.walk_sound_generic
    (fun c => Gathered c) gB (fun _ => gB_of) (fun t c => stepP P perm c t (w t))
    (fun t c => stepR R perm c t (w t)) (fun _ _ _ h => stepP_sound hc h)
    (fun f t c => walk P perm w f t c) (fun f t c h => by
      simp only [walk, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨hg, hs⟩ := h
      cases hst : stepP P perm c t (w t) with
      | none => rw [hst] at hs; simp at hs
      | some c' => rw [hst] at hs; exact ⟨hg, c', rfl, hs⟩)
    (fun t c i => runFrom R perm w t c i) (fun _ _ => rfl)
    (fun t c i => runFrom_succ' R perm w t c i)

/-- If `hc : Consistent R P` and the partial run `runOpt P perm w f t c` succeeds with value `c'`, then the full run `runFrom R perm w t c f` under `R` reaches the same `c'` after `f` rounds. -/
theorem runOpt_sound {R : ℕ → Move} {P : PR} (hc : Consistent R P) (perm : Fin 4 → Fin 4)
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

/-- The start. -/
def st (i : ℕ) : ZMod 5 := if i = 2 then 1 else if i = 3 then 3 else 0

/-- The starting configuration: robot `j` is at `st j.val`, so robots `0` and `1` are on node `0`, robot `2` is on node `1`, and robot `3` is on node `3`. -/
def s0 : C := fun j => st j.val

/-- The orientations of a lasso. -/
def ori (pre cyc : List Bool) (t : ℕ) : Bool :=
  if t < pre.length then pre.getD t true else cyc.getD ((t - pre.length) % cyc.length) true

/-- A leaf: the order is a permutation, the cycle is a non-empty number of epochs, the run of
the prefix and one cycle is never gathered, and the cycle comes back. -/
def leafOk (P : PR) (perm : Fin 4 → Fin 4) (pre cyc : List Bool) : Bool :=
  decide (Function.Injective perm) && decide (0 < cyc.length) && decide (cyc.length % 4 = 0) &&
    walk P perm (ori pre cyc) (pre.length + cyc.length) 0 s0 &&
    (match runOpt P perm (ori pre cyc) pre.length 0 s0 with
      | none => false
      | some a => decide (runOpt P perm (ori pre cyc) cyc.length pre.length a = some a))

/-- A certificate. -/
inductive Cert where
  | leaf (perm : Fin 4 → Fin 4) (pre cyc : List Bool)
  | node (v : ℕ) (a b c : Cert)

/-- The checker. -/
def ok : Cert → PR → Bool
  | .leaf perm pre cyc, P => leafOk P perm pre cyc
  | .node v a b c, P => ok a ((v, .stay) :: P) && ok b ((v, .fwd) :: P) && ok c ((v, .bwd) :: P)

/-- **Soundness of the tree**: some accepted leaf agrees with the rule. -/
theorem ok_sound (R : ℕ → Move) : ∀ (t : Cert) (P : PR), ok t P = true → Consistent R P →
    ∃ P' perm pre cyc, Consistent R P' ∧ leafOk P' perm pre cyc = true
  | .leaf perm pre cyc, P, h, hc => ⟨P, perm, pre, cyc, hc, h⟩
  | .node v a b c, P, h, hc => by
    simp only [ok, Bool.and_eq_true] at h
    obtain ⟨⟨ha, hb⟩, hcc⟩ := h
    rcases hR : R v with _ | _ | _
    · exact ok_sound R a _ ha (by rw [← hR]; exact hc.cons v)
    · exact ok_sound R b _ hb (by rw [← hR]; exact hc.cons v)
    · exact ok_sound R c _ hcc (by rw [← hR]; exact hc.cons v)

/-- If `hL : L % 4 = 0`, then a round at time `t + L` moves the same robot as a round at time `t` (the active robot depends only on the time modulo `4`), so `stepR R perm c (t + L) o` equals `stepR R perm c t o` for the same configuration `c` and orientation `o`. -/
theorem stepR_period (R : ℕ → Move) (perm : Fin 4 → Fin 4) (c : C) (t L : ℕ) (hL : L % 4 = 0)
    (o : Bool) : stepR R perm c (t + L) o = stepR R perm c t o := by
  have : rob perm (t + L) = rob perm t := by
    unfold rob; congr 1; apply Fin.ext; simp only; omega
  unfold stepR; rw [this]

/-- **A leaf never gathers.** -/
theorem leaf_never {R : ℕ → Move} {P : PR} (hc : Consistent R P) {perm : Fin 4 → Fin 4}
    {pre cyc : List Bool} (h : leafOk P perm pre cyc = true) :
    ∀ t, ¬ Gathered (runFrom R perm (ori pre cyc) 0 s0 t) := by
  simp only [leafOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨-, hL0⟩, hL4⟩, hwalk⟩, hrun⟩ := h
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
      rw [if_neg (by omega), if_neg (by omega),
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
        rw [this, hw i, stepR_period R perm _ _ L hL4]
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

/-! ## 4. The certificate -/

def cert : Cert :=
  (.node 5
    (.node 6
      (.leaf ![0, 1, 2, 3] []
        [true, true, false, true])
      (.node 3
        (.node 9
          (.leaf ![0, 1, 2, 3] [true, true, false, true]
            [true, true, false, true])
          (.node 2
            (.leaf ![0, 1, 2, 3] [true, true, false, true, true, true]
              [false, true, false, false])
            (.leaf ![0, 1, 2, 3] [true, true, false, false]
              [true, true, true, false, true, true, false, true, true, true, false, false, false, true, false, false, true, false, false, false])
            (.leaf ![0, 1, 2, 3] [true, true, false]
              [false, true, true, false, false, false, true, true, false, false, true, false, true, false, true, false]))
          (.node 2
            (.leaf ![0, 1, 2, 3] [true, true, false, true, true, true]
              [false, true, true, true])
            (.leaf ![0, 1, 2, 3] [true, true, false, false]
              [true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false])
            (.leaf ![0, 1, 2, 3] [true, true, false]
              [false, true, true, true, false, false, true, true, false, true, true, false, true, false, false, false])))
        (.node 9
          (.node 1
            (.leaf ![0, 1, 2, 3] [true, true, false, false, true, true]
              [true, false, true, true])
            (.leaf ![0, 1, 2, 3] [true, true, false, false, true, true]
              [true, false, true, true, false, true, false, false])
            (.leaf ![0, 1, 2, 3] [true, true, false, false, true]
              [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true]))
          (.node 1
            (.leaf ![0, 1, 2, 3] [true, true, false, false, true, true]
              [true, false, true, true])
            (.leaf ![0, 1, 2, 3] [true, true, false, false, true, true]
              [true, false, true, true, false, true, false, false])
            (.leaf ![0, 1, 2, 3] [true, true, false, false, true]
              [true, true, false, false, false, true, true, false]))
          (.node 1
            (.leaf ![0, 1, 2, 3] [true, true, false, false, true, true]
              [true, false, true, true])
            (.leaf ![0, 1, 2, 3] [true, true, false, false, true, true]
              [true, false, true, true, false, true, false, false])
            (.leaf ![0, 1, 2, 3] [true, true, false, false, true]
              [true, true, false, false, true, true, false, false])))
        (.node 9
          (.leaf ![0, 1, 2, 3] []
            [true, true, false, true, true, true, false, true, false, false, false, true])
          (.node 2
            (.leaf ![0, 1, 2, 3] [true, true, false, true, true, true]
              [false, true, false, false])
            (.leaf ![0, 1, 2, 3] []
              [true, true, false, true, true, true, false, true, false, false, true, false, false, false, true, false])
            (.leaf ![0, 1, 2, 3] [true, true, false]
              [true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false]))
          (.node 2
            (.leaf ![0, 1, 2, 3] [true, true, false, true, true, true]
              [false, true, true, true])
            (.leaf ![0, 1, 2, 3] []
              [true, true, false, true, false, false, false, true, false, false, true, false, true, true, true, false])
            (.leaf ![0, 1, 2, 3] [true, true, false]
              [true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false]))))
      (.node 3
        (.node 9
          (.leaf ![0, 1, 2, 3] [true, true, false, true]
            [true, true, true, false])
          (.node 2
            (.leaf ![0, 1, 2, 3] [true, true, false, false, true, true]
              [false, true, false, false])
            (.leaf ![0, 1, 2, 3] [true, true, false, true]
              [true, true, true, false, true, true, false, true, true, true, false, false, false, true, false, false, true, false, false, false])
            (.leaf ![0, 1, 2, 3] [true, true, false]
              [true, true, true, false, false, false, true, true, true, false, true, false, false, false, true, false]))
          (.node 2
            (.leaf ![0, 1, 2, 3] [true, true, false, false, true, true]
              [false, true, true, true])
            (.leaf ![0, 1, 2, 3] [true, true, false, true]
              [true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false])
            (.leaf ![0, 1, 2, 3] [true, true, false]
              [true, true, true, true, false, false, true, true, true, true, true, false, false, false, false, false])))
        (.node 9
          (.node 1
            (.leaf ![0, 1, 2, 3] [true, true, false, true, true, true]
              [true, false, true, true])
            (.leaf ![0, 1, 2, 3] [true, true, false, true, true, true]
              [true, false, true, true, false, true, false, false])
            (.leaf ![0, 1, 2, 3] [true, true, false, true, true]
              [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true]))
          (.node 1
            (.leaf ![0, 1, 2, 3] [true, true, false, true, true, true]
              [true, false, true, true])
            (.leaf ![0, 1, 2, 3] [true, true, false, true, true, true]
              [true, false, true, true, false, true, false, false])
            (.leaf ![0, 1, 2, 3] [true, true, false, true, true]
              [true, true, false, false, false, true, true, false]))
          (.node 1
            (.leaf ![0, 1, 2, 3] [true, true, false, true, true, true]
              [true, false, true, true])
            (.leaf ![0, 1, 2, 3] [true, true, false, true, true, true]
              [true, false, true, true, false, true, false, false])
            (.leaf ![0, 1, 2, 3] [true, true, false, true, true]
              [true, true, false, false, true, true, false, false])))
        (.node 9
          (.leaf ![0, 1, 2, 3] []
            [true, true, false, false, true, true, false, true, false, false, true, true])
          (.node 2
            (.leaf ![0, 1, 2, 3] [true, true, false, false, true, true]
              [false, true, false, false])
            (.leaf ![0, 1, 2, 3] []
              [true, true, false, false, true, true, false, true, false, false, true, true, false, false, true, false])
            (.leaf ![0, 1, 2, 3] [true, true, false]
              [false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false]))
          (.node 2
            (.leaf ![0, 1, 2, 3] [true, true, false, false, true, true]
              [false, true, true, true])
            (.leaf ![0, 1, 2, 3] []
              [true, true, false, false, false, false, false, true, false, false, true, true, true, true, true, false])
            (.leaf ![0, 1, 2, 3] [true, true, false]
              [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false])))))
    (.node 10
      (.node 6
        (.leaf ![0, 1, 2, 3] []
          [false, false, true, true])
        (.node 3
          (.node 9
            (.leaf ![0, 1, 2, 3] [true, false, true, true]
              [false, true, false, true])
            (.node 2
              (.leaf ![0, 1, 2, 3] [true, true]
                [true, false, true, true])
              (.leaf ![0, 1, 2, 3] [true, true, true]
                [false, true, true, true, false, true, true, false, true, true, true, false, false, false, true, false, false, true, false, false])
              (.leaf ![0, 1, 2, 3] [false, true]
                [false, true, true, false, true, true, true, true]))
            (.node 2
              (.leaf ![0, 1, 2, 3] [true, true]
                [true, false, true, true])
              (.leaf ![0, 1, 2, 3] [true, true, true]
                [false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false])
              (.leaf ![0, 1, 2, 3] [false, true]
                [false, true, false, false, false, true, true, true])))
          (.node 9
            (.node 1
              (.leaf ![0, 1, 2, 3] [true, false, false, true, false]
                [false, false, true, false])
              (.leaf ![0, 1, 2, 3] [true, false, false, true, false]
                [false, false, true, false, true, true, false, true])
              (.leaf ![0, 1, 2, 3] [true, false, true, false]
                [true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false]))
            (.node 1
              (.leaf ![0, 1, 2, 3] [true, false, false, true, false]
                [false, false, true, false])
              (.leaf ![0, 1, 2, 3] [true, false, false, true, false]
                [false, false, true, false, true, true, false, true])
              (.leaf ![0, 1, 2, 3] [true, false, true, false]
                [false, true, true, false, true, true, false, false]))
            (.node 1
              (.leaf ![0, 1, 2, 3] [true, false, false, true, false]
                [false, false, true, false])
              (.leaf ![0, 1, 2, 3] [true, false, false, true, false]
                [false, false, true, false, true, true, false, true])
              (.leaf ![0, 1, 2, 3] [true, false, true, false]
                [true, true, false, false, true, true, false, false])))
          (.leaf ![0, 1, 2, 3] []
            [true, false, false, true, false, true, false, false, true, false, false, true, true, false, true, false, true, true, false, true]))
        (.node 3
          (.node 9
            (.leaf ![0, 1, 2, 3] [true, false, true, true]
              [true, true, true, false])
            (.node 2
              (.leaf ![0, 1, 2, 3] [true, true]
                [true, false, true, true])
              (.leaf ![0, 1, 2, 3] [true, true, true]
                [false, true, true, true, false, true, true, false, true, true, true, false, false, false, true, false, false, true, false, false])
              (.leaf ![0, 1, 2, 3] [false, true]
                [false, false, true, false, true, true, true, true]))
            (.node 2
              (.leaf ![0, 1, 2, 3] [true, true]
                [true, false, true, true])
              (.leaf ![0, 1, 2, 3] [true, true, true]
                [false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false])
              (.leaf ![0, 1, 2, 3] [false, true]
                [false, false, false, false, false, true, true, true])))
          (.node 9
            (.node 1
              (.leaf ![0, 1, 2, 3] [true, false, false, false, false]
                [false, false, true, false])
              (.leaf ![0, 1, 2, 3] [true, false, false, false, false]
                [false, false, true, false, true, true, false, true])
              (.leaf ![0, 1, 2, 3] [true, false, true, true]
                [true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false]))
            (.node 1
              (.leaf ![0, 1, 2, 3] [true, false, false, false, false]
                [false, false, true, false])
              (.leaf ![0, 1, 2, 3] [true, false, false, false, false]
                [false, false, true, false, true, true, false, true])
              (.leaf ![0, 1, 2, 3] [true, false, true, true]
                [false, true, true, false, true, true, false, false]))
            (.node 1
              (.leaf ![0, 1, 2, 3] [true, false, false, false, false]
                [false, false, true, false])
              (.leaf ![0, 1, 2, 3] [true, false, false, false, false]
                [false, false, true, false, true, true, false, true])
              (.leaf ![0, 1, 2, 3] [true, false, true, true]
                [true, true, false, false, true, true, false, false])))
          (.leaf ![0, 1, 2, 3] []
            [true, false, false, false, false, true, false, false, false, false, false, true, true, true, true, false, true, true, true, true])))
      (.leaf ![0, 1, 3, 2] []
        [true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false])
      (.node 6
        (.leaf ![0, 2, 1, 3] []
          [true, true, true, true, true, true, true, true])
        (.node 3
          (.node 9
            (.leaf ![0, 2, 1, 3] [true, true, true, true]
              [false, true, false, true])
            (.node 2
              (.leaf ![0, 1, 2, 3] [true, true]
                [true, false, true, true])
              (.leaf ![0, 1, 2, 3] [true, true, true]
                [false, true, true, true, false, true, true, false, true, true, true, false, false, false, true, false, false, true, false, false])
              (.leaf ![0, 1, 2, 3] [true, true]
                [true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false]))
            (.node 2
              (.leaf ![0, 1, 2, 3] [true, true]
                [true, false, true, true])
              (.leaf ![0, 1, 2, 3] [true, true, true]
                [false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false])
              (.leaf ![0, 1, 2, 3] [true, true]
                [true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true])))
          (.node 9
            (.node 1
              (.leaf ![0, 2, 1, 3] [true, true, true, false, true, true]
                [true, false, true, true])
              (.leaf ![0, 2, 1, 3] [true, true, true, false, true, true]
                [true, false, true, true, false, true, false, false])
              (.leaf ![0, 2, 1, 3] [true, true, true, false]
                [true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false]))
            (.node 2
              (.leaf ![0, 1, 2, 3] [true, true]
                [true, false, true, true])
              (.node 1
                (.leaf ![0, 1, 2, 3] [true, true, true, false]
                  [true, true, false, false])
                (.leaf ![0, 2, 1, 3] [true, true, true, false, true, true]
                  [true, false, false, true, false, true, true, false])
                (.leaf ![0, 1, 2, 3] [true, true, true]
                  [false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false]))
              (.leaf ![0, 1, 2, 3] [true, true]
                [true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false]))
            (.node 2
              (.leaf ![0, 1, 2, 3] [true, true]
                [true, false, true, true])
              (.node 1
                (.leaf ![0, 1, 2, 3] [true, true, true, false]
                  [true, true, false, false])
                (.leaf ![0, 2, 1, 3] [true, true, true, false, false, true]
                  [true, false, false, true, false, true, true, false])
                (.leaf ![0, 1, 2, 3] [true, true, true]
                  [false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false]))
              (.leaf ![0, 1, 2, 3] [true, true]
                [true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true])))
          (.node 2
            (.leaf ![0, 1, 2, 3] [true, true]
              [true, false, true, true])
            (.leaf ![0, 1, 2, 3] []
              [true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false])
            (.leaf ![0, 1, 3, 2] []
              [true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false])))
        (.node 3
          (.node 9
            (.leaf ![0, 2, 1, 3] [true, true, true, true]
              [true, true, true, false])
            (.node 2
              (.leaf ![0, 1, 2, 3] [true, true]
                [true, false, true, true])
              (.leaf ![0, 1, 2, 3] [true, true, true]
                [false, true, true, true, false, true, true, false, true, true, true, false, false, false, true, false, false, true, false, false])
              (.leaf ![0, 1, 2, 3] [true, true]
                [true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false]))
            (.node 2
              (.leaf ![0, 1, 2, 3] [true, true]
                [true, false, true, true])
              (.leaf ![0, 1, 2, 3] [true, true, true]
                [false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false])
              (.leaf ![0, 1, 2, 3] [true, true]
                [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])))
          (.node 9
            (.node 1
              (.leaf ![0, 2, 1, 3] [true, true, true, true, true, true]
                [true, false, true, true])
              (.leaf ![0, 2, 1, 3] [true, true, true, true, true, true]
                [true, false, true, true, false, true, false, false])
              (.leaf ![0, 2, 1, 3] [true, true, true, true]
                [true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false]))
            (.node 2
              (.leaf ![0, 1, 2, 3] [true, true]
                [true, false, true, true])
              (.node 1
                (.leaf ![0, 1, 2, 3] [true, true, true, false]
                  [true, true, false, false])
                (.leaf ![0, 2, 1, 3] [true, true, true, true, true, true]
                  [true, false, false, true, false, true, true, false])
                (.leaf ![0, 1, 2, 3] [true, true, true]
                  [false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false]))
              (.leaf ![0, 1, 2, 3] [true, true]
                [true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false]))
            (.node 2
              (.leaf ![0, 1, 2, 3] [true, true]
                [true, false, true, true])
              (.node 1
                (.leaf ![0, 1, 2, 3] [true, true, true, false]
                  [true, true, false, false])
                (.leaf ![0, 2, 1, 3] [true, true, true, true, false, true]
                  [true, false, false, true, false, true, true, false])
                (.leaf ![0, 1, 2, 3] [true, true, true]
                  [false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false]))
              (.leaf ![0, 1, 2, 3] [true, true]
                [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true])))
          (.node 2
            (.leaf ![0, 1, 2, 3] [true, true]
              [true, false, true, true])
            (.leaf ![0, 1, 2, 3] []
              [true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false])
            (.leaf ![0, 1, 3, 2] []
              [true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false])))))
    (.node 10
      (.node 6
        (.leaf ![0, 1, 2, 3] []
          [false, false, true, true])
        (.node 3
          (.node 9
            (.leaf ![0, 1, 2, 3] [false, false, true, true]
              [true, true, false, true])
            (.node 2
              (.leaf ![0, 1, 2, 3] [false, false, true, true, true, true]
                [false, true, false, false])
              (.leaf ![0, 1, 2, 3] [false, false, true, false]
                [true, true, true, false, true, true, false, true, true, true, false, false, false, true, false, false, true, false, false, false])
              (.leaf ![0, 1, 2, 3] [false, false, false]
                [false, true, true, true, false, false, true, false, false, false, true, true]))
            (.node 2
              (.leaf ![0, 1, 2, 3] [false, false, true, true, true, true]
                [false, true, true, true])
              (.leaf ![0, 1, 2, 3] [false, false, true, false]
                [true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false])
              (.leaf ![0, 1, 2, 3] [false, false, false]
                [false, true, true, true, true, false, true, false, false, false, false, true])))
          (.node 9
            (.node 1
              (.leaf ![0, 1, 2, 3] [false, false, true, false, true, true]
                [true, false, true, true])
              (.leaf ![0, 1, 2, 3] [false, false, true, false, true, true]
                [true, false, true, true, false, true, false, false])
              (.leaf ![0, 1, 2, 3] [false, false, true, false, true]
                [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true]))
            (.node 1
              (.leaf ![0, 1, 2, 3] [false, false, true, false, true, true]
                [true, false, true, true])
              (.leaf ![0, 1, 2, 3] [false, false, true, false, true, true]
                [true, false, true, true, false, true, false, false])
              (.leaf ![0, 1, 2, 3] [false, false, true, false, true]
                [true, true, false, false, false, true, true, false]))
            (.node 1
              (.leaf ![0, 1, 2, 3] [false, false, true, false, true, true]
                [true, false, true, true])
              (.leaf ![0, 1, 2, 3] [false, false, true, false, true, true]
                [true, false, true, true, false, true, false, false])
              (.leaf ![0, 1, 2, 3] [false, false, true, false, true]
                [true, true, false, false, true, true, false, false])))
          (.leaf ![0, 1, 2, 3] []
            [false, false, false, false, true, true, false, true]))
        (.node 3
          (.node 9
            (.leaf ![0, 1, 2, 3] [false, false, true, true]
              [true, true, true, false])
            (.node 2
              (.leaf ![0, 1, 2, 3] [false, false, true, false, true, true]
                [false, true, false, false])
              (.leaf ![0, 1, 2, 3] [false, false, true, true]
                [true, true, true, false, true, true, false, true, true, true, false, false, false, true, false, false, true, false, false, false])
              (.leaf ![0, 1, 2, 3] [false, false, false]
                [false, true, true, false, false, false, true, false, false, true, true, true]))
            (.node 2
              (.leaf ![0, 1, 2, 3] [false, false, true, false, true, true]
                [false, true, true, true])
              (.leaf ![0, 1, 2, 3] [false, false, true, true]
                [true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false])
              (.leaf ![0, 1, 2, 3] [false, false, false]
                [false, true, true, false, true, false, true, false, false, true, false, true])))
          (.node 9
            (.node 1
              (.leaf ![0, 1, 2, 3] [false, false, true, true, true, true]
                [true, false, true, true])
              (.leaf ![0, 1, 2, 3] [false, false, true, true, true, true]
                [true, false, true, true, false, true, false, false])
              (.leaf ![0, 1, 2, 3] [false, false, true, true, true]
                [true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true]))
            (.node 1
              (.leaf ![0, 1, 2, 3] [false, false, true, true, true, true]
                [true, false, true, true])
              (.leaf ![0, 1, 2, 3] [false, false, true, true, true, true]
                [true, false, true, true, false, true, false, false])
              (.leaf ![0, 1, 2, 3] [false, false, true, true, true]
                [true, true, false, false, false, true, true, false]))
            (.node 1
              (.leaf ![0, 1, 2, 3] [false, false, true, true, true, true]
                [true, false, true, true])
              (.leaf ![0, 1, 2, 3] [false, false, true, true, true, true]
                [true, false, true, true, false, true, false, false])
              (.leaf ![0, 1, 2, 3] [false, false, true, true, true]
                [true, true, false, false, true, true, false, false])))
          (.leaf ![0, 1, 2, 3] []
            [false, false, false, false, true, true, true, true])))
      (.node 6
        (.node 7
          (.node 11
            (.leaf ![0, 1, 2, 3] [true]
              [false, false, true, true])
            (.leaf ![0, 1, 2, 3] []
              [true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true])
            (.leaf ![0, 1, 2, 3] []
              [true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true]))
          (.node 11
            (.node 14
              (.leaf ![0, 1, 2, 3] [true]
                [false, true, false, true])
              (.leaf ![0, 1, 2, 3] [true]
                [false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true])
              (.node 3
                (.node 9
                  (.leaf ![0, 1, 2, 3] [true, false, true]
                    [true, true, false, false])
                  (.node 2
                    (.leaf ![0, 1, 2, 3] [true, false, true, true, true]
                      [false, false, true, false])
                    (.leaf ![0, 1, 2, 3] [true, false, true]
                      [true, false, false, false, true, true, true, false, true, true, false, true, true, true, false, false, false, true, false, false])
                    (.leaf ![0, 1, 2, 3] [true, false, true, true, true, false]
                      [true, true, false, false, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true]))
                  (.node 2
                    (.leaf ![0, 1, 2, 3] [true, false, true, true, true]
                      [false, false, true, true])
                    (.leaf ![0, 1, 2, 3] [true, false, true]
                      [true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false])
                    (.leaf ![0, 1, 2, 3] [true, false, true, true, false, false]
                      [true, true, true, false, false, true, false, true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true])))
                (.node 1
                  (.leaf ![0, 1, 2, 3] [true, false, true, true]
                    [true, false, false, true])
                  (.leaf ![0, 1, 2, 3] [true, false, true, true]
                    [true, false, false, true, false, true, true, false])
                  (.node 9
                    (.leaf ![0, 1, 2, 3] [true, false, true, true, true, false]
                      [false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true])
                    (.leaf ![0, 1, 2, 3] [true, false, true, true, true, false]
                      [false, false, true, true, true, false, false, true])
                    (.leaf ![0, 1, 2, 3] [true, false, true, true, true, false]
                      [false, false, true, true, false, false, true, true])))
                (.leaf ![0, 1, 2, 3] []
                  [true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true])))
            (.leaf ![0, 1, 2, 3] []
              [true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true])
            (.leaf ![0, 1, 2, 3] []
              [true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true]))
          (.node 11
            (.leaf ![0, 1, 2, 3] [true]
              [false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true])
            (.leaf ![0, 1, 2, 3] []
              [true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true])
            (.leaf ![0, 1, 2, 3] []
              [true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true])))
        (.node 7
          (.node 11
            (.leaf ![0, 1, 2, 3] [true]
              [false, false, true, true])
            (.leaf ![0, 1, 3, 2] []
              [true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true])
            (.leaf ![0, 1, 2, 3] [true]
              [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true]))
          (.node 3
            (.node 9
              (.leaf ![0, 2, 1, 3] [true, false]
                [false, true, true, false])
              (.node 2
                (.leaf ![0, 2, 1, 3] [true, false, false, true, true]
                  [false, false, true, false])
                (.leaf ![0, 2, 1, 3] [true, false]
                  [false, true, false, false, false, true, true, true, false, true, true, false, true, true, true, false, false, false, true, false])
                (.leaf ![0, 2, 1, 3] [true, false, false, true, true, false, true]
                  [true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true]))
              (.node 2
                (.leaf ![0, 2, 1, 3] [true, false, false, true, true]
                  [false, false, true, true])
                (.leaf ![0, 2, 1, 3] [true, false]
                  [false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false])
                (.leaf ![0, 2, 1, 3] [true, false, false, true, false, false, true]
                  [true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true])))
            (.node 12
              (.node 9
                (.leaf ![0, 2, 1, 3] [true, false]
                  [true, false, true, true])
                (.leaf ![0, 2, 1, 3] [true, false]
                  [false, false, true, false, true, false, false, true])
                (.leaf ![0, 2, 1, 3] [true, false]
                  [false, false, false, false, false, false, false, false]))
              (.leaf ![0, 2, 1, 3] []
                [true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false])
              (.node 1
                (.leaf ![0, 2, 1, 3] [true, false, true, true]
                  [true, false, true, true])
                (.leaf ![0, 2, 1, 3] [true, false, true, true]
                  [true, false, true, true, false, true, false, false])
                (.node 9
                  (.leaf ![0, 2, 1, 3] [true, false, true]
                    [true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true])
                  (.leaf ![0, 2, 1, 3] [true, false]
                    [true, true, true, true, false, false, true, true])
                  (.leaf ![0, 2, 1, 3] [true, false]
                    [true, true, true, true, false, true, true, false]))))
            (.leaf ![0, 3, 2, 1] [true]
              [true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true]))
          (.node 11
            (.leaf ![0, 1, 2, 3] [true]
              [false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true])
            (.leaf ![0, 1, 3, 2] []
              [true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true])
            (.leaf ![0, 1, 2, 3] [true]
              [false, true, false, false, true, true, true, true])))
        (.node 7
          (.node 11
            (.leaf ![0, 1, 2, 3] [true]
              [false, false, true, true])
            (.leaf ![0, 1, 3, 2] []
              [true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true])
            (.leaf ![0, 1, 2, 3] [true]
              [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]))
          (.node 3
            (.node 9
              (.leaf ![0, 2, 1, 3] [true, false]
                [false, true, true, false])
              (.node 2
                (.leaf ![0, 2, 1, 3] [true, false, false, true, true]
                  [false, false, true, false])
                (.leaf ![0, 2, 1, 3] [true, false]
                  [false, true, false, false, false, true, true, true, false, true, true, false, true, true, true, false, false, false, true, false])
                (.leaf ![0, 2, 1, 3] [true, false, false, true, true, false, true]
                  [true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false]))
              (.node 2
                (.leaf ![0, 2, 1, 3] [true, false, false, true, true]
                  [false, false, true, true])
                (.leaf ![0, 2, 1, 3] [true, false]
                  [false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false])
                (.leaf ![0, 2, 1, 3] [true, false, false, true, false, false, true]
                  [true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false])))
            (.node 12
              (.node 9
                (.leaf ![0, 2, 1, 3] [true, false]
                  [true, false, true, true])
                (.leaf ![0, 2, 1, 3] [true, false]
                  [false, false, true, false, true, false, false, true])
                (.leaf ![0, 2, 1, 3] [true, false]
                  [false, false, false, false, false, false, false, false]))
              (.leaf ![0, 2, 1, 3] []
                [true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false])
              (.node 1
                (.leaf ![0, 2, 1, 3] [true, false, true, true]
                  [true, false, true, true])
                (.leaf ![0, 2, 1, 3] [true, false, true, true]
                  [true, false, true, true, false, true, false, false])
                (.node 9
                  (.leaf ![0, 2, 1, 3] [true, false, true]
                    [true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true])
                  (.leaf ![0, 2, 1, 3] [true, false]
                    [true, true, true, true, false, false, true, true])
                  (.leaf ![0, 2, 1, 3] [true, false]
                    [true, true, true, true, false, true, true, false]))))
            (.leaf ![0, 3, 2, 1] [true]
              [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false]))
          (.node 11
            (.leaf ![0, 1, 2, 3] [true]
              [false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true])
            (.leaf ![0, 1, 3, 2] []
              [true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true])
            (.leaf ![0, 1, 2, 3] [true]
              [false, true, true, true, true, false, false, false]))))
      (.leaf ![0, 1, 3, 2] []
        [false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true])))

theorem cert_ok : ok cert [] = true := by decide +kernel

/-! ## 5. The execution and the theorem -/

/-- The ring of five nodes with the start `0, 0, 1, 3` (robot `j ≥ 4` on node `0`). -/
def ring5 : RingInstance := ⟨5, by norm_num, fun _ j => st j.val⟩

/-- The rule on patterns. -/
def ruleOn (mv : (n : ℕ) → (ZMod n → ℕ) → Move) : ℕ → Move := fun m => mv 5 (toView m)

theorem rr_of_perm (perm : Fin 4 → Fin 4) (hinj : Function.Injective perm) :
    Models.axes_ring_rr.scheduler.allows Models.axes_ring_rr.order
      (fun t => ({rob perm t} : Set (Fin 4))) := by
  let π : Equiv.Perm (Fin 4) := Equiv.ofBijective perm (Finite.injective_iff_bijective.mp hinj)
  refine ⟨⟨fun t => ⟨rob perm t, rfl⟩, fun a t => ⟨4 * t + (π.symm a).val, by omega, ?_⟩⟩,
    ⟨π, fun t j hj => ?_⟩⟩
  · show a ∈ ({rob perm _} : Set (Fin 4))
    rw [Set.mem_singleton_iff]
    have h1 : rob perm (4 * t + (π.symm a).val) = π (π.symm a) := by
      unfold rob; congr 1; apply Fin.ext; simp only; omega
    rw [h1, Equiv.apply_symm_apply]
  · show ({rob perm t} : Set (Fin 4)) = {π j}
    congr 1; unfold rob; show perm _ = perm j; congr 1; exact Fin.ext hj

theorem dest_eq (mv : (n : ℕ) → (ZMod n → ℕ) → Move) (c : C) (j : Fin 4) (o : Bool) :
    dest (n := 5) .none ⟨4, mv⟩ c o j = c j + sign o * (ruleOn mv (pat c (c j) o)).delta := by
  unfold dest
  exact congrArg (fun v => c j + sign o * (mv 5 v).delta) (view_eq c j o)

/-- **The execution** of the rule `mv` (four robots, `ring5`) along an accepted leaf. -/
def execLeaf (mv : (n : ℕ) → (ZMod n → ℕ) → Move) (perm : Fin 4 → Fin 4)
    (hinj : Function.Injective perm) (pre cyc : List Bool) :
    Execution Models.axes_ring_rr ring5 ⟨4, mv⟩ where
  pos := runFrom (ruleOn mv) perm (ori pre cyc) 0 s0
  active t := {rob perm t}
  orient t _ := ori pre cyc t
  start := rfl
  step_active t j hj := by
    have hj' : j = rob perm t := hj
    subst hj'
    show stepR _ _ _ (0 + t) _ (rob perm t) = _
    unfold stepR
    rw [Nat.zero_add, Function.update_self]
    exact (dest_eq mv _ _ _).symm
  step_idle t j hj := by
    have hj' : j ≠ rob perm t := hj
    show stepR _ _ _ (0 + t) _ j = _
    rw [Nat.zero_add]
    exact Function.update_of_ne hj' _ _
  sched := rr_of_perm perm hinj

/-- **No rule run by four robots gathers the start `0, 0, 1, 3` of the ring of five nodes under
round robin.** -/
theorem no_rule_gathers_five_four (mv : (n : ℕ) → (ZMod n → ℕ) → Move) :
    ¬ ringSolves Models.axes_ring_rr ⟨4, mv⟩ ring5 := by
  rintro ⟨-, hall⟩
  obtain ⟨P, perm, pre, cyc, hc, hleaf⟩ :=
    ok_sound (ruleOn mv) cert [] cert_ok (Consistent.nil _)
  have hinj : Function.Injective perm := by
    simp only [leafOk, Bool.and_eq_true, decide_eq_true_eq] at hleaf
    exact hleaf.1.1.1.1
  exact not_gathers_of_forall (leaf_never hc hleaf) (hall (execLeaf mv perm hinj pre cyc))

/-- The instance of `model_ring_rr`: the ring `ring5`, four robots. -/
def w5 : TeamRingInstance := ⟨ring5, 4, by norm_num⟩

theorem w5_not_gathered : ¬ Gathered w5.start := fun h => by
  have := h ⟨0, by decide⟩ ⟨2, by decide⟩
  exact absurd this (by decide)

/-- **The instance is admitted by `model_ring_rr` and no rule meets the goal on it.** -/
theorem five_four_admitted_unsolved :
    (∀ u, Models.model_ring_rr.admits u w5) ∧ ∀ u, ¬ Models.model_ring_rr.Solves u w5 :=
  ⟨fun _ => ⟨⟨rfl, trivial⟩, w5_not_gathered⟩, fun u h => no_rule_gathers_five_four u.move h.1.2⟩

/-- **The corrected class excludes it**: the start is in `Models.fiveRingException` (the case
`k ≥ 4`), while the source's Theorem III.3 (`k ≥ 5`) does not cover it. -/
theorem fiveRingException_start : Models.fiveRingException w5.start := by
  refine ⟨rfl, Or.inr ⟨by decide, 2, 4, by decide, ?_, ?_, ⟨0, by decide⟩, ⟨1, by decide⟩,
    by decide, rfl, ⟨2, by decide⟩, Or.inl ?_⟩⟩
  · intro j; fin_cases j <;> decide
  · intro x h2 h4
    rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨0, by decide⟩, rfl⟩
    · exact ⟨⟨2, by decide⟩, rfl⟩
    · exact absurd rfl h2
    · exact ⟨⟨3, by decide⟩, rfl⟩
    · exact absurd rfl h4
  · rfl

#print axioms no_rule_gathers_five_four
#print axioms five_four_admitted_unsolved
#print axioms fiveRingException_start

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRFive
