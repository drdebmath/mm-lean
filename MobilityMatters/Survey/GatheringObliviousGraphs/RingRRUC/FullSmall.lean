module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.WalkSound
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers11

@[expose] public section

/-!
# Every node of the 3- or 4-ring occupied, one robot per node

Subtask of hub task 268 (row `obligation_lb_Navarra2025Oblivious_ring_rr_0`, per start on
`Models.unsolvableStart_ring_rr`).  [Navarra2025Oblivious] Theorem III.2 ii) (n = 3) and Lemma III.2 (n = 4, p.6).  Stated for every axes with no multiplicity detection and a
sequential round-robin scheduler, so that it serves `ring-rr` and `ring-rr-distinct` alike: for the given
program and start, the adversary has an execution (a round-robin order and orientations) that never gathers.

**The proof is a checked certificate**, one for each ring size, in the style of `FullFive` (the
5-ring, Lemma III.3) and `RingRRFive`.  With no multiplicity detection the view of a robot on the ring
of `n` nodes is its occupancy pattern, a number below `2 ^ (n - 1)` (`pat`, `view_eq`), so a rule acts
through `R m = mv n (toView m)`.  Each certificate (computed by the search of
`search/gathering-ring-rr/cert.py`, run on the start `0, 1, …, n - 1` with no answer assumed) is a tree:
an inner node asks the rule's answer at one pattern and has a subtree for each answer; a leaf gives a
round-robin order and a lasso of orientations (a prefix, then a cycle repeated forever) whose run, with
the answers fixed on the branch, never gathers and comes back to the configuration it started the cycle
from.  The checker `ok` runs by `decide +kernel` (`cert_ok`).  The 3-ring tree has 10 nodes and 7
leaves (lassos of at most 9 rounds); the 4-ring tree has 40 nodes and 27 leaves (at most 24 rounds).

**Transport.**  Every node occupied with at most `n` robots means exactly `n` robots, one per node: the
start is `s0 ∘ τ` for the bijection `τ j = start j` of the robots onto the nodes, and the certificate's
execution from `s0` is relabelled by `τ` (the views only see occupancy, `occB_comp`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## The ring of 3 nodes -/

/-! ## 1. Views as patterns -/

/-- A configuration of 3 robots on the ring of 3 nodes. -/
abbrev FullSmall3.C := Fin 3 → ZMod 3

/-- Node `x` is occupied. -/
def FullSmall3.occB (c : C) (x : ZMod 3) : Bool :=
  decide (c 0 = x) ||
    decide (c 1 = x) ||
    decide (c 2 = x)

/-- For a configuration `c : C` and a node `x : ZMod 3`, `occB c x = true` if and only if some robot `j` stands on `x`, i.e. `c j = x`. -/
theorem FullSmall3.occB_iff (c : C) (x : ZMod 3) : occB c x = true ↔ ∃ j, c j = x := by
  constructor
  · intro h
    simp only [occB, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h <;> exact ⟨_, h⟩
  · rintro ⟨j, rfl⟩
    fin_cases j <;> simp [occB]

/-- With no multiplicity detection, `cap .none (count c x)` is `1` when node `x` is occupied in `c` (`occB c x`) and `0` otherwise. -/
theorem FullSmall3.capc (c : C) (x : ZMod 3) : cap .none (count c x) = if occB c x then 1 else 0 := by
  rw [cap_none_eq]
  by_cases h : occB c x = true
  · have : count c x ≠ 0 := fun h0 => by
      obtain ⟨j, hj⟩ := (occB_iff c x).1 h
      exact (count_eq_zero_iff c x).1 h0 j hj
    simp [h, this]
  · have : count c x = 0 := (count_eq_zero_iff c x).2 fun j hj => h ((occB_iff c x).2 ⟨j, hj⟩)
    simp [h, this]

/-- The natural-number value of a Boolean: `1` if `b` is true and `0` if `b` is false, as used for the occupancy bits in `pat`. -/
def FullSmall3.bitv (b : Bool) : ℕ := if b then 1 else 0

/-- The occupancy pattern of the nodes `1, …, 2` of the frame. -/
def FullSmall3.pat (c : C) (p : ZMod 3) (o : Bool) : ℕ :=
  bitv (occB c (p + sign o * 1)) +
    2 * bitv (occB c (p + sign o * 2))

/-- The view of a pattern. -/
def FullSmall3.toView (m : ℕ) : ZMod 3 → ℕ := ![1, m % 2, m / 2 % 2]

/-- For Booleans `a` and `b`, the two-bit number `bitv a + 2 * bitv b` recovers `a` modulo `2` and recovers `b` by dividing by `2` and taking modulo `2`. -/
theorem FullSmall3.bits : ∀ a b : Bool,
    (bitv a + 2 * bitv b) % 2 = bitv a ∧
    (bitv a + 2 * bitv b) / 2 % 2 = bitv b := by
  decide

/-- Every `z : ZMod 3` is `0`, `1`, or `2`. -/
theorem FullSmall3.zmod_cases : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide

/-- **The view of a robot is the view of its pattern.** -/
theorem FullSmall3.view_eq (c : C) (j : Fin 3) (o : Bool) :
    view .none c (c j) o = toView (pat c (c j) o) := by
  funext z
  obtain ⟨h1, h2⟩ := bits (occB c (c j + sign o * 1)) (occB c (c j + sign o * 2))
  simp only [view]
  rcases zmod_cases z with rfl | rfl | rfl
  · rw [mul_zero, add_zero, capc, (occB_iff c (c j)).2 ⟨j, rfl⟩]; rfl
  · rw [capc]; exact h1.symm
  · rw [capc]; exact h2.symm

/-- Relabelling the robots by a surjection does not change the occupied nodes. -/
theorem FullSmall3.occB_comp (c : C) {τ : Fin 3 → Fin 3} (hτ : Function.Surjective τ) :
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
def FullSmall3.rob (perm : Fin 3 → Fin 3) (t : ℕ) : Fin 3 := perm ⟨t % 3, Nat.mod_lt _ (by norm_num)⟩

/-- One round under the rule `R` on patterns, with the orientation `o`. -/
def FullSmall3.stepR (R : ℕ → Move) (perm : Fin 3 → Fin 3) (c : C) (t : ℕ) (o : Bool) : C :=
  Function.update c (rob perm t)
    (c (rob perm t) + sign o * (R (pat c (c (rob perm t)) o)).delta)

/-- One round under a partial rule; `none` when its answer is not given. -/
def FullSmall3.stepP (P : PR) (perm : Fin 3 → Fin 3) (c : C) (t : ℕ) (o : Bool) : Option C :=
  (P.lookup (pat c (c (rob perm t)) o)).map fun m =>
    Function.update c (rob perm t) (c (rob perm t) + sign o * m.delta)

/-- If `hc : Consistent R P` and `stepP P perm c t o = some c'`, then the partial-rule step and the full rule `R` agree: `stepR R perm c t o = c'`. -/
theorem FullSmall3.stepP_sound {R : ℕ → Move} {P : PR} (hc : Consistent R P) {perm : Fin 3 → Fin 3}
    {c c' : C} {t : ℕ} {o : Bool} (h : stepP P perm c t o = some c') :
    stepR R perm c t o = c' := by
  unfold stepP at h
  cases hl : P.lookup (pat c (c (rob perm t)) o) with
  | none => rw [hl] at h; simp at h
  | some m =>
    rw [hl] at h; simp only [Option.map_some, Option.some.injEq] at h
    subst h; unfold stepR; rw [hc _ _ hl]

/-- Gathered, as a Boolean. -/
def FullSmall3.gB (c : C) : Bool :=
  decide (c 0 = c 1) && decide (c 1 = c 2)

/-- If `h : Gathered c`, then the Boolean gathered test `gB c` is `true`. -/
theorem FullSmall3.gB_of {c : C} (h : Gathered c) : gB c = true := by
  simp [gB, h 0 1, h 1 2]

/-- The run from `c` at round `t0`, `i` rounds on, orientations `w`. -/
def FullSmall3.runFrom (R : ℕ → Move) (perm : Fin 3 → Fin 3) (w : ℕ → Bool) (t0 : ℕ) (c : C) : ℕ → C
  | 0 => c
  | i + 1 => stepR R perm (runFrom R perm w t0 c i) (t0 + i) (w (t0 + i))

/-- Taking `i + 1` steps from `c` at round `t0` is the same as first taking one `stepR` step at round `t0` with orientation `w t0`, then taking `i` steps from the resulting configuration at round `t0 + 1`. -/
theorem FullSmall3.runFrom_succ' (R : ℕ → Move) (perm : Fin 3 → Fin 3) (w : ℕ → Bool) (t0 : ℕ) (c : C) :
    ∀ i, runFrom R perm w t0 c (i + 1) = runFrom R perm w (t0 + 1) (stepR R perm c t0 (w t0)) i
  | 0 => by simp [runFrom]
  | i + 1 => by
    rw [runFrom, runFrom_succ' R perm w t0 c i, runFrom,
      show t0 + (i + 1) = t0 + 1 + i by omega]

/-- A run of `a + b` steps from `c` at round `t0` splits into `a` steps to the intermediate configuration, followed by `b` steps from that configuration at round `t0 + a`. -/
theorem FullSmall3.runFrom_add (R : ℕ → Move) (perm : Fin 3 → Fin 3) (w : ℕ → Bool) (t0 : ℕ) (c : C)
    (a : ℕ) : ∀ b, runFrom R perm w t0 c (a + b) =
      runFrom R perm w (t0 + a) (runFrom R perm w t0 c a) b
  | 0 => rfl
  | b + 1 => by
    rw [← Nat.add_assoc, runFrom, runFrom_add R perm w t0 c a b, runFrom,
      show t0 + (a + b) = t0 + a + b by omega]

/-- Every configuration of `f` rounds from `c` is not gathered, and every answer is given. -/
def FullSmall3.walk (P : PR) (perm : Fin 3 → Fin 3) (w : ℕ → Bool) : ℕ → ℕ → C → Bool
  | 0, _, _ => true
  | f + 1, t, c => !gB c && (match stepP P perm c t (w t) with
      | none => false
      | some c' => walk P perm w f (t + 1) c')

/-- The configuration `f` rounds from `c` under a partial rule. -/
def FullSmall3.runOpt (P : PR) (perm : Fin 3 → Fin 3) (w : ℕ → Bool) : ℕ → ℕ → C → Option C
  | 0, _, c => some c
  | f + 1, t, c => match stepP P perm c t (w t) with
      | none => none
      | some c' => runOpt P perm w f (t + 1) c'

/-- Thin application of the shared `walk_sound_generic`. -/
theorem FullSmall3.walk_sound {R : ℕ → Move} {P : PR} (hc : Consistent R P) (perm : Fin 3 → Fin 3)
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

/-- If `hc : Consistent R P` and `runOpt P perm w f t c = some c'`, then the partial-rule run agrees with the full rule `R`: `runFrom R perm w t c f = c'`. -/
theorem FullSmall3.runOpt_sound {R : ℕ → Move} {P : PR} (hc : Consistent R P) (perm : Fin 3 → Fin 3)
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
def FullSmall3.s0 : C := fun j => (j.val : ZMod 3)

/-- The orientations of a lasso. -/
def FullSmall3.ori (pre cyc : List Bool) (t : ℕ) : Bool :=
  if t < pre.length then pre.getD t true else cyc.getD ((t - pre.length) % cyc.length) true

/-- A leaf: the order is a permutation, the cycle is a non-empty number of epochs, the run of
the prefix and one cycle is never gathered, and the cycle comes back. -/
def FullSmall3.leafOk (P : PR) (perm : Fin 3 → Fin 3) (pre cyc : List Bool) : Bool :=
  decide (Function.Injective perm) && decide (0 < cyc.length) && decide (cyc.length % 3 = 0) &&
    walk P perm (ori pre cyc) (pre.length + cyc.length) 0 s0 &&
    (match runOpt P perm (ori pre cyc) pre.length 0 s0 with
      | none => false
      | some a => decide (runOpt P perm (ori pre cyc) cyc.length pre.length a = some a))

/-- A certificate. -/
inductive FullSmall3.Cert where
  | leaf (perm : Fin 3 → Fin 3) (pre cyc : List Bool)
  | node (v : ℕ) (a b c : Cert)

/-- The checker. -/
def FullSmall3.ok : Cert → PR → Bool
  | .leaf perm pre cyc, P => leafOk P perm pre cyc
  | .node v a b c, P => ok a ((v, .stay) :: P) && ok b ((v, .fwd) :: P) && ok c ((v, .bwd) :: P)

/-- **Soundness of the tree**: some accepted leaf agrees with the rule. -/
theorem FullSmall3.ok_sound (R : ℕ → Move) : ∀ (t : Cert) (P : PR), ok t P = true → Consistent R P →
    ∃ P' perm pre cyc, Consistent R P' ∧ leafOk P' perm pre cyc = true
  | .leaf perm pre cyc, P, h, hc => ⟨P, perm, pre, cyc, hc, h⟩
  | .node v a b c, P, h, hc => by
    simp only [ok, Bool.and_eq_true] at h
    obtain ⟨⟨ha, hb⟩, hcc⟩ := h
    rcases hR : R v with _ | _ | _
    · exact ok_sound R a _ ha (by rw [← hR]; exact hc.cons v)
    · exact ok_sound R b _ hb (by rw [← hR]; exact hc.cons v)
    · exact ok_sound R c _ hcc (by rw [← hR]; exact hc.cons v)

/-- If `hL : L % 3 = 0`, then a `stepR` step at round `t + L` is the same as at round `t`, since the robot of the round, `rob perm _`, repeats with period `3`. -/
theorem FullSmall3.stepR_period (R : ℕ → Move) (perm : Fin 3 → Fin 3) (c : C) (t L : ℕ) (hL : L % 3 = 0)
    (o : Bool) : stepR R perm c (t + L) o = stepR R perm c t o := by
  have : rob perm (t + L) = rob perm t := by
    unfold rob; congr 1; apply Fin.ext; simp only; omega
  unfold stepR; rw [this]

/-- **A leaf never gathers.** -/
theorem FullSmall3.leaf_never {R : ℕ → Move} {P : PR} (hc : Consistent R P) {perm : Fin 3 → Fin 3}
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



/-- The certificate (start `0, …, 2`). -/
def FullSmall3.cert : Cert :=
  (.node 3
    (.leaf ![0, 1, 2] []
      [true, true, true])
    (.node 1
      (.leaf ![0, 1, 2] [true]
        [true, false, true])
      (.leaf ![0, 1, 2] [true]
        [true, false, true, false, true, false])
      (.leaf ![0, 1, 2] []
        [false, true, true, false, true, true, false, true, true]))
    (.node 1
      (.leaf ![0, 1, 2] [true]
        [true, false, false])
      (.leaf ![0, 1, 2] [false]
        [true, false, true, false, true, false])
      (.leaf ![0, 1, 2] []
        [true, true, true, true, true, true, true, true, true])))

/-- The 3-ring certificate `cert` is accepted by the checker `ok` against the empty partial rule `[]`. -/
theorem FullSmall3.cert_ok : ok cert [] = true := by decide +kernel

/-! ## 4. The execution, relabelled to the given start -/

/-- The rule on patterns. -/
def FullSmall3.ruleOn (mv : (n : ℕ) → (ZMod n → ℕ) → Move) : ℕ → Move := fun m => mv 3 (toView m)

theorem FullSmall3.rr_of_perm (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (perm : Fin 3 → Fin 3) (hinj : Function.Injective perm) :
    axes.scheduler.allows axes.order (fun t => ({rob perm t} : Set (Fin 3))) := by
  rw [hs, ho]
  let π : Equiv.Perm (Fin 3) := Equiv.ofBijective perm (Finite.injective_iff_bijective.mp hinj)
  refine ⟨⟨fun t => ⟨rob perm t, rfl⟩, fun a t => ⟨3 * t + (π.symm a).val, by omega, ?_⟩⟩,
    ⟨π, fun t j hj => ?_⟩⟩
  · show a ∈ ({rob perm _} : Set (Fin 3))
    rw [Set.mem_singleton_iff]
    have h1 : rob perm (3 * t + (π.symm a).val) = π (π.symm a) := by
      unfold rob; congr 1; apply Fin.ext; simp only; omega
    rw [h1, Equiv.apply_symm_apply]
  · show ({rob perm t} : Set (Fin 3)) = {π j}
    congr 1; unfold rob; show perm _ = perm j; congr 1; exact Fin.ext hj

theorem FullSmall3.dest_comp (mv : (n : ℕ) → (ZMod n → ℕ) → Move) (c : C) {τ : Fin 3 → Fin 3}
    (hτ : Function.Surjective τ) (j : Fin 3) (o : Bool) :
    dest (n := 3) .none ⟨3, mv⟩ (c ∘ τ) o j =
      c (τ j) + sign o * (ruleOn mv (pat c (c (τ j)) o)).delta := by
  unfold dest
  have h := view_eq (c ∘ τ) j o
  have hp : pat (c ∘ τ) = pat c := by
    funext p o'; unfold pat; rw [occB_comp c hτ]
  rw [hp] at h
  exact congrArg (fun v => c (τ j) + sign o * (mv 3 v).delta) h

theorem FullSmall3.gathered_comp {c : C} {τ : Fin 3 → Fin 3} (hτ : Function.Surjective τ)
    (h : Gathered (c ∘ τ)) : Gathered c := by
  intro i j
  obtain ⟨i', rfl⟩ := hτ i
  obtain ⟨j', rfl⟩ := hτ j
  exact h i' j'

/-- Every node of the 3-ring occupied, one robot per node: the adversary's execution. -/
theorem FullSmall3.never (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 3) (hkn : alg.robots ≤ w.n) (hng : ¬ Gathered (w.start alg.robots))
    (hc : Models.everyNodeOccupied (w.start alg.robots)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨n, h3, st⟩ := w
  obtain ⟨k, mv⟩ := alg
  simp only at h5 hkn hng hc ⊢
  subst h5
  have hsurj : Function.Surjective (st k) := fun x => hc x
  have hk : k = 3 := le_antisymm hkn (by
    have := Fintype.card_le_of_surjective _ hsurj
    simpa using this)
  subst hk
  -- the relabelling of the robots by their start nodes
  let τ : Fin 3 → Fin 3 := fun j => st 3 j
  have hτs : Function.Surjective τ := hsurj
  have hτi : Function.Injective τ := Finite.injective_iff_surjective.mpr hτs
  let π : Equiv.Perm (Fin 3) := Equiv.ofBijective τ ⟨hτi, hτs⟩
  have hπ : ∀ j, π j = τ j := fun _ => rfl
  have hst : ∀ j, FullSmall3.s0 (τ j) = st 3 j := fun j => by
    show ((st 3 j).val : ZMod 3) = st 3 j
    exact ZMod.natCast_zmod_val _
  obtain ⟨P, perm, pre, cyc, hcons, hleaf⟩ :=
    FullSmall3.ok_sound (FullSmall3.ruleOn mv) FullSmall3.cert [] FullSmall3.cert_ok
      (Consistent.nil _)
  have hinj : Function.Injective perm := by
    simp only [FullSmall3.leafOk, Bool.and_eq_true, decide_eq_true_eq] at hleaf
    exact hleaf.1.1.1.1
  let perm' : Fin 3 → Fin 3 := fun i => π.symm (perm i)
  have hinj' : Function.Injective perm' := fun a b h => hinj (π.symm.injective h)
  have hrob : ∀ t, τ (FullSmall3.rob perm' t) = FullSmall3.rob perm t := fun t => by
    show π (π.symm _) = _
    rw [Equiv.apply_symm_apply]; rfl
  let run := FullSmall3.runFrom (FullSmall3.ruleOn mv) perm (FullSmall3.ori pre cyc) 0 FullSmall3.s0
  let e : Execution axes ⟨3, h3, st⟩ ⟨3, mv⟩ :=
    { pos := fun t j => run t (τ j)
      active := fun t => {FullSmall3.rob perm' t}
      orient := fun t _ => FullSmall3.ori pre cyc t
      start := by
        funext j
        exact hst j
      step_active := fun t j hj => by
        have hj' : j = FullSmall3.rob perm' t := hj
        subst hj'
        rw [hm]
        show FullSmall3.stepR _ _ _ (0 + t) _ (τ (FullSmall3.rob perm' t)) = _
        rw [hrob, Nat.zero_add]
        unfold FullSmall3.stepR
        rw [Function.update_self]
        have := FullSmall3.dest_comp mv (run t) hτs (FullSmall3.rob perm' t) (FullSmall3.ori pre cyc t)
        rw [hrob] at this
        exact this.symm
      step_idle := fun t j hj => by
        have hj' : j ≠ FullSmall3.rob perm' t := hj
        have hne : τ j ≠ FullSmall3.rob perm t := by
          rw [← hrob]; exact fun h => hj' (hτi h)
        show FullSmall3.stepR _ _ _ (0 + t) _ (τ j) = _
        rw [Nat.zero_add]
        exact Function.update_of_ne hne _ _
      sched := FullSmall3.rr_of_perm axes hs ho perm' hinj' }
  exact ⟨e, not_gathers_of_forall fun t h =>
    FullSmall3.leaf_never hcons hleaf t (FullSmall3.gathered_comp hτs h)⟩

/-! ## The ring of 4 nodes -/

/-! ## 1. Views as patterns -/

/-- A configuration of 4 robots on the ring of 4 nodes. -/
abbrev FullSmall4.C := Fin 4 → ZMod 4

/-- Node `x` is occupied. -/
def FullSmall4.occB (c : C) (x : ZMod 4) : Bool :=
  decide (c 0 = x) ||
    decide (c 1 = x) ||
    decide (c 2 = x) ||
    decide (c 3 = x)

theorem FullSmall4.occB_iff (c : C) (x : ZMod 4) : occB c x = true ↔ ∃ j, c j = x := by
  constructor
  · intro h
    simp only [occB, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ((h | h) | h) | h <;> exact ⟨_, h⟩
  · rintro ⟨j, rfl⟩
    fin_cases j <;> simp [occB]

theorem FullSmall4.capc (c : C) (x : ZMod 4) : cap .none (count c x) = if occB c x then 1 else 0 := by
  rw [cap_none_eq]
  by_cases h : occB c x = true
  · have : count c x ≠ 0 := fun h0 => by
      obtain ⟨j, hj⟩ := (occB_iff c x).1 h
      exact (count_eq_zero_iff c x).1 h0 j hj
    simp [h, this]
  · have : count c x = 0 := (count_eq_zero_iff c x).2 fun j hj => h ((occB_iff c x).2 ⟨j, hj⟩)
    simp [h, this]

def FullSmall4.bitv (b : Bool) : ℕ := if b then 1 else 0

/-- The occupancy pattern of the nodes `1, …, 3` of the frame. -/
def FullSmall4.pat (c : C) (p : ZMod 4) (o : Bool) : ℕ :=
  bitv (occB c (p + sign o * 1)) +
    2 * bitv (occB c (p + sign o * 2)) +
    4 * bitv (occB c (p + sign o * 3))

/-- The view of a pattern. -/
def FullSmall4.toView (m : ℕ) : ZMod 4 → ℕ := ![1, m % 2, m / 2 % 2, m / 4 % 2]

theorem FullSmall4.bits : ∀ a b c : Bool,
    (bitv a + 2 * bitv b + 4 * bitv c) % 2 = bitv a ∧
    (bitv a + 2 * bitv b + 4 * bitv c) / 2 % 2 = bitv b ∧
    (bitv a + 2 * bitv b + 4 * bitv c) / 4 % 2 = bitv c := by
  decide

theorem FullSmall4.zmod_cases : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide

/-- **The view of a robot is the view of its pattern.** -/
theorem FullSmall4.view_eq (c : C) (j : Fin 4) (o : Bool) :
    view .none c (c j) o = toView (pat c (c j) o) := by
  funext z
  obtain ⟨h1, h2, h3⟩ := bits (occB c (c j + sign o * 1)) (occB c (c j + sign o * 2)) (occB c (c j + sign o * 3))
  simp only [view]
  rcases zmod_cases z with rfl | rfl | rfl | rfl
  · rw [mul_zero, add_zero, capc, (occB_iff c (c j)).2 ⟨j, rfl⟩]; rfl
  · rw [capc]; exact h1.symm
  · rw [capc]; exact h2.symm
  · rw [capc]; exact h3.symm

/-- Relabelling the robots by a surjection does not change the occupied nodes. -/
theorem FullSmall4.occB_comp (c : C) {τ : Fin 4 → Fin 4} (hτ : Function.Surjective τ) :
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
def FullSmall4.rob (perm : Fin 4 → Fin 4) (t : ℕ) : Fin 4 := perm ⟨t % 4, Nat.mod_lt _ (by norm_num)⟩

/-- One round under the rule `R` on patterns, with the orientation `o`. -/
def FullSmall4.stepR (R : ℕ → Move) (perm : Fin 4 → Fin 4) (c : C) (t : ℕ) (o : Bool) : C :=
  Function.update c (rob perm t)
    (c (rob perm t) + sign o * (R (pat c (c (rob perm t)) o)).delta)

/-- One round under a partial rule; `none` when its answer is not given. -/
def FullSmall4.stepP (P : PR) (perm : Fin 4 → Fin 4) (c : C) (t : ℕ) (o : Bool) : Option C :=
  (P.lookup (pat c (c (rob perm t)) o)).map fun m =>
    Function.update c (rob perm t) (c (rob perm t) + sign o * m.delta)

theorem FullSmall4.stepP_sound {R : ℕ → Move} {P : PR} (hc : Consistent R P) {perm : Fin 4 → Fin 4}
    {c c' : C} {t : ℕ} {o : Bool} (h : stepP P perm c t o = some c') :
    stepR R perm c t o = c' := by
  unfold stepP at h
  cases hl : P.lookup (pat c (c (rob perm t)) o) with
  | none => rw [hl] at h; simp at h
  | some m =>
    rw [hl] at h; simp only [Option.map_some, Option.some.injEq] at h
    subst h; unfold stepR; rw [hc _ _ hl]

/-- Gathered, as a Boolean. -/
def FullSmall4.gB (c : C) : Bool :=
  decide (c 0 = c 1) && decide (c 1 = c 2) && decide (c 2 = c 3)

theorem FullSmall4.gB_of {c : C} (h : Gathered c) : gB c = true := by
  simp [gB, h 0 1, h 1 2, h 2 3]

/-- The run from `c` at round `t0`, `i` rounds on, orientations `w`. -/
def FullSmall4.runFrom (R : ℕ → Move) (perm : Fin 4 → Fin 4) (w : ℕ → Bool) (t0 : ℕ) (c : C) : ℕ → C
  | 0 => c
  | i + 1 => stepR R perm (runFrom R perm w t0 c i) (t0 + i) (w (t0 + i))

theorem FullSmall4.runFrom_succ' (R : ℕ → Move) (perm : Fin 4 → Fin 4) (w : ℕ → Bool) (t0 : ℕ) (c : C) :
    ∀ i, runFrom R perm w t0 c (i + 1) = runFrom R perm w (t0 + 1) (stepR R perm c t0 (w t0)) i
  | 0 => by simp [runFrom]
  | i + 1 => by
    rw [runFrom, runFrom_succ' R perm w t0 c i, runFrom,
      show t0 + (i + 1) = t0 + 1 + i by omega]

theorem FullSmall4.runFrom_add (R : ℕ → Move) (perm : Fin 4 → Fin 4) (w : ℕ → Bool) (t0 : ℕ) (c : C)
    (a : ℕ) : ∀ b, runFrom R perm w t0 c (a + b) =
      runFrom R perm w (t0 + a) (runFrom R perm w t0 c a) b
  | 0 => rfl
  | b + 1 => by
    rw [← Nat.add_assoc, runFrom, runFrom_add R perm w t0 c a b, runFrom,
      show t0 + (a + b) = t0 + a + b by omega]

/-- Every configuration of `f` rounds from `c` is not gathered, and every answer is given. -/
def FullSmall4.walk (P : PR) (perm : Fin 4 → Fin 4) (w : ℕ → Bool) : ℕ → ℕ → C → Bool
  | 0, _, _ => true
  | f + 1, t, c => !gB c && (match stepP P perm c t (w t) with
      | none => false
      | some c' => walk P perm w f (t + 1) c')

/-- The configuration `f` rounds from `c` under a partial rule. -/
def FullSmall4.runOpt (P : PR) (perm : Fin 4 → Fin 4) (w : ℕ → Bool) : ℕ → ℕ → C → Option C
  | 0, _, c => some c
  | f + 1, t, c => match stepP P perm c t (w t) with
      | none => none
      | some c' => runOpt P perm w f (t + 1) c'

/-- Thin application of the shared `walk_sound_generic`. -/
theorem FullSmall4.walk_sound {R : ℕ → Move} {P : PR} (hc : Consistent R P) (perm : Fin 4 → Fin 4)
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

theorem FullSmall4.runOpt_sound {R : ℕ → Move} {P : PR} (hc : Consistent R P) (perm : Fin 4 → Fin 4)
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
def FullSmall4.s0 : C := fun j => (j.val : ZMod 4)

/-- The orientations of a lasso. -/
def FullSmall4.ori (pre cyc : List Bool) (t : ℕ) : Bool :=
  if t < pre.length then pre.getD t true else cyc.getD ((t - pre.length) % cyc.length) true

/-- A leaf: the order is a permutation, the cycle is a non-empty number of epochs, the run of
the prefix and one cycle is never gathered, and the cycle comes back. -/
def FullSmall4.leafOk (P : PR) (perm : Fin 4 → Fin 4) (pre cyc : List Bool) : Bool :=
  decide (Function.Injective perm) && decide (0 < cyc.length) && decide (cyc.length % 4 = 0) &&
    walk P perm (ori pre cyc) (pre.length + cyc.length) 0 s0 &&
    (match runOpt P perm (ori pre cyc) pre.length 0 s0 with
      | none => false
      | some a => decide (runOpt P perm (ori pre cyc) cyc.length pre.length a = some a))

/-- A certificate. -/
inductive FullSmall4.Cert where
  | leaf (perm : Fin 4 → Fin 4) (pre cyc : List Bool)
  | node (v : ℕ) (a b c : Cert)

/-- The checker. -/
def FullSmall4.ok : Cert → PR → Bool
  | .leaf perm pre cyc, P => leafOk P perm pre cyc
  | .node v a b c, P => ok a ((v, .stay) :: P) && ok b ((v, .fwd) :: P) && ok c ((v, .bwd) :: P)

/-- **Soundness of the tree**: some accepted leaf agrees with the rule. -/
theorem FullSmall4.ok_sound (R : ℕ → Move) : ∀ (t : Cert) (P : PR), ok t P = true → Consistent R P →
    ∃ P' perm pre cyc, Consistent R P' ∧ leafOk P' perm pre cyc = true
  | .leaf perm pre cyc, P, h, hc => ⟨P, perm, pre, cyc, hc, h⟩
  | .node v a b c, P, h, hc => by
    simp only [ok, Bool.and_eq_true] at h
    obtain ⟨⟨ha, hb⟩, hcc⟩ := h
    rcases hR : R v with _ | _ | _
    · exact ok_sound R a _ ha (by rw [← hR]; exact hc.cons v)
    · exact ok_sound R b _ hb (by rw [← hR]; exact hc.cons v)
    · exact ok_sound R c _ hcc (by rw [← hR]; exact hc.cons v)

theorem FullSmall4.stepR_period (R : ℕ → Move) (perm : Fin 4 → Fin 4) (c : C) (t L : ℕ) (hL : L % 4 = 0)
    (o : Bool) : stepR R perm c (t + L) o = stepR R perm c t o := by
  have : rob perm (t + L) = rob perm t := by
    unfold rob; congr 1; apply Fin.ext; simp only; omega
  unfold stepR; rw [this]

/-- **A leaf never gathers.** -/
theorem FullSmall4.leaf_never {R : ℕ → Move} {P : PR} (hc : Consistent R P) {perm : Fin 4 → Fin 4}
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



/-- The certificate (start `0, …, 3`). -/
def FullSmall4.cert : Cert :=
  (.node 7
    (.leaf ![0, 1, 2, 3] []
      [true, true, true, true])
    (.node 3
      (.node 5
        (.leaf ![0, 1, 2, 3] [true]
          [true, true, false, true])
        (.node 2
          (.leaf ![0, 1, 2, 3] [true, true, true]
            [true, true, true, true])
          (.leaf ![0, 1, 2, 3] [true]
            [true, true, true, false, false, true, false, true, true, false, false, false, true, false, false, true, false, false, false, true])
          (.leaf ![0, 1, 2, 3] [true]
            [true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, false, true, true, false, true]))
        (.node 2
          (.leaf ![0, 1, 2, 3] [true, true, true]
            [true, true, true, true])
          (.leaf ![0, 1, 2, 3] [true]
            [true, false, true, false, false, true, true, true, true, false, false, true, true, false, false, true, true, false, false, true])
          (.leaf ![0, 1, 2, 3] [true]
            [true, false, true, true, true, false, false, true, false, true, true, false, true, true, true, false, false, true, false, true])))
      (.node 1
        (.leaf ![0, 1, 2, 3] [false, true]
          [true, false, false, true])
        (.leaf ![0, 1, 2, 3] [false, true]
          [true, false, false, true, false, true, true, false])
        (.node 5
          (.leaf ![0, 1, 2, 3] [false, true, true, false]
            [false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true])
          (.leaf ![0, 1, 2, 3] [true]
            [true, true, false, true, true, false, false, false])
          (.leaf ![0, 1, 2, 3] [true]
            [true, false, false, true, true, false, false, true])))
      (.leaf ![0, 1, 2, 3] []
        [true, true, true, true, false, false, false, false]))
    (.node 3
      (.node 5
        (.leaf ![0, 1, 2, 3] [true]
          [true, true, false, false])
        (.node 2
          (.leaf ![0, 1, 2, 3] [true, true, true]
            [true, true, true, true])
          (.leaf ![0, 1, 2, 3] [true]
            [true, false, true, true, false, false, false, true, false, false, true, false, true, true, false, false, false, true, false, false])
          (.leaf ![0, 1, 2, 3] [true]
            [true, false, true, false, true, true, true, true, true, true, false, true, true, false, true, true, true, false, false, false]))
        (.node 2
          (.leaf ![0, 1, 2, 3] [true, true, true]
            [true, true, true, true])
          (.leaf ![0, 1, 2, 3] [true]
            [true, true, true, true, false, false, true, true, false, false, true, true, true, true, false, false, true, true, false, false])
          (.leaf ![0, 1, 2, 3] [true]
            [true, true, true, false, true, true, false, true, true, true, false, false, true, false, true, true, false, false, false, false])))
      (.node 1
        (.leaf ![0, 1, 2, 3] [true, true]
          [true, false, false, true])
        (.leaf ![0, 1, 2, 3] [true, true]
          [true, false, false, true, false, true, true, false])
        (.node 5
          (.leaf ![0, 1, 2, 3] [true, true, true, false]
            [false, false, true, true, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, true])
          (.leaf ![0, 1, 2, 3] [false]
            [true, true, false, true, true, false, false, false])
          (.leaf ![0, 1, 2, 3] [false]
            [true, false, false, true, true, false, false, true])))
      (.leaf ![0, 1, 2, 3] []
        [false, true, false, true, true, false, true, false])))

theorem FullSmall4.cert_ok : ok cert [] = true := by decide +kernel

/-! ## 4. The execution, relabelled to the given start -/

/-- The rule on patterns. -/
def FullSmall4.ruleOn (mv : (n : ℕ) → (ZMod n → ℕ) → Move) : ℕ → Move := fun m => mv 4 (toView m)

theorem FullSmall4.rr_of_perm (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (perm : Fin 4 → Fin 4) (hinj : Function.Injective perm) :
    axes.scheduler.allows axes.order (fun t => ({rob perm t} : Set (Fin 4))) := by
  rw [hs, ho]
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

theorem FullSmall4.dest_comp (mv : (n : ℕ) → (ZMod n → ℕ) → Move) (c : C) {τ : Fin 4 → Fin 4}
    (hτ : Function.Surjective τ) (j : Fin 4) (o : Bool) :
    dest (n := 4) .none ⟨4, mv⟩ (c ∘ τ) o j =
      c (τ j) + sign o * (ruleOn mv (pat c (c (τ j)) o)).delta := by
  unfold dest
  have h := view_eq (c ∘ τ) j o
  have hp : pat (c ∘ τ) = pat c := by
    funext p o'; unfold pat; rw [occB_comp c hτ]
  rw [hp] at h
  exact congrArg (fun v => c (τ j) + sign o * (mv 4 v).delta) h

theorem FullSmall4.gathered_comp {c : C} {τ : Fin 4 → Fin 4} (hτ : Function.Surjective τ)
    (h : Gathered (c ∘ τ)) : Gathered c := by
  intro i j
  obtain ⟨i', rfl⟩ := hτ i
  obtain ⟨j', rfl⟩ := hτ j
  exact h i' j'

/-- Every node of the 4-ring occupied, one robot per node: the adversary's execution. -/
theorem FullSmall4.never (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 4) (hkn : alg.robots ≤ w.n) (hng : ¬ Gathered (w.start alg.robots))
    (hc : Models.everyNodeOccupied (w.start alg.robots)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨n, h3, st⟩ := w
  obtain ⟨k, mv⟩ := alg
  simp only at h5 hkn hng hc ⊢
  subst h5
  have hsurj : Function.Surjective (st k) := fun x => hc x
  have hk : k = 4 := le_antisymm hkn (by
    have := Fintype.card_le_of_surjective _ hsurj
    simpa using this)
  subst hk
  -- the relabelling of the robots by their start nodes
  let τ : Fin 4 → Fin 4 := fun j => st 4 j
  have hτs : Function.Surjective τ := hsurj
  have hτi : Function.Injective τ := Finite.injective_iff_surjective.mpr hτs
  let π : Equiv.Perm (Fin 4) := Equiv.ofBijective τ ⟨hτi, hτs⟩
  have hπ : ∀ j, π j = τ j := fun _ => rfl
  have hst : ∀ j, FullSmall4.s0 (τ j) = st 4 j := fun j => by
    show ((st 4 j).val : ZMod 4) = st 4 j
    exact ZMod.natCast_zmod_val _
  obtain ⟨P, perm, pre, cyc, hcons, hleaf⟩ :=
    FullSmall4.ok_sound (FullSmall4.ruleOn mv) FullSmall4.cert [] FullSmall4.cert_ok
      (Consistent.nil _)
  have hinj : Function.Injective perm := by
    simp only [FullSmall4.leafOk, Bool.and_eq_true, decide_eq_true_eq] at hleaf
    exact hleaf.1.1.1.1
  let perm' : Fin 4 → Fin 4 := fun i => π.symm (perm i)
  have hinj' : Function.Injective perm' := fun a b h => hinj (π.symm.injective h)
  have hrob : ∀ t, τ (FullSmall4.rob perm' t) = FullSmall4.rob perm t := fun t => by
    show π (π.symm _) = _
    rw [Equiv.apply_symm_apply]; rfl
  let run := FullSmall4.runFrom (FullSmall4.ruleOn mv) perm (FullSmall4.ori pre cyc) 0 FullSmall4.s0
  let e : Execution axes ⟨4, h3, st⟩ ⟨4, mv⟩ :=
    { pos := fun t j => run t (τ j)
      active := fun t => {FullSmall4.rob perm' t}
      orient := fun t _ => FullSmall4.ori pre cyc t
      start := by
        funext j
        exact hst j
      step_active := fun t j hj => by
        have hj' : j = FullSmall4.rob perm' t := hj
        subst hj'
        rw [hm]
        show FullSmall4.stepR _ _ _ (0 + t) _ (τ (FullSmall4.rob perm' t)) = _
        rw [hrob, Nat.zero_add]
        unfold FullSmall4.stepR
        rw [Function.update_self]
        have := FullSmall4.dest_comp mv (run t) hτs (FullSmall4.rob perm' t) (FullSmall4.ori pre cyc t)
        rw [hrob] at this
        exact this.symm
      step_idle := fun t j hj => by
        have hj' : j ≠ FullSmall4.rob perm' t := hj
        have hne : τ j ≠ FullSmall4.rob perm t := by
          rw [← hrob]; exact fun h => hj' (hτi h)
        show FullSmall4.stepR _ _ _ (0 + t) _ (τ j) = _
        rw [Nat.zero_add]
        exact Function.update_of_ne hne _ _
      sched := FullSmall4.rr_of_perm axes hs ho perm' hinj' }
  exact ⟨e, not_gathers_of_forall fun t h =>
    FullSmall4.leaf_never hcons hleaf t (FullSmall4.gathered_comp hτs h)⟩

/-! ## The statement -/

/-- **Every node of the 3- or 4-ring occupied, one robot per node** ([Navarra2025Oblivious] Theorem III.2 ii) (n = 3) and Lemma III.2 (n = 4, p.6)). -/
theorem fullSmall_never (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h4 : w.n ≤ 4) (hkn : alg.robots ≤ w.n) (hng : ¬ Gathered (w.start alg.robots))
    (hc : Models.everyNodeOccupied (w.start alg.robots)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  have h3 := w.three_le
  rcases (show w.n = 3 ∨ w.n = 4 by omega) with h | h
  · exact FullSmall3.never axes hm hs ho alg w h hkn hng hc
  · exact FullSmall4.never axes hm hs ho alg w h hkn hng hc

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
