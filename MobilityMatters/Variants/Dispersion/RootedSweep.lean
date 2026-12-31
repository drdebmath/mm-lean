module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic

/-!
# Operational dispersion from one root on an oriented ring

Survey linkage (audit of hub task 333, 22 Nov 2026): class (c), a restricted protocol with no survey row; it is used by `Variants/Dispersion/ArbitrarySweep.lean`, which proves no survey row either. The row `Claims.dispersion.obligation_Augustine2018Tradeoffs_ring_0` is handled in `Survey/Dispersion/TourWalkRows.lean`, not here. Unreachable from the root (allowlisted).

Source: Augustine–Moses (2018), Algorithm 1 and Theorem 3, pp. 6–7.
This is a restricted, labelled, clockwise-oriented, rooted protocol inspired by its settlement
rule, not a formalisation of the full Path-Ring-Tree-LogN theorem. Distinct labels are `Fin k`,
`k ≤ n`, rounds are synchronous, and all robots start active at the same root. Each robot sees
only its own settled bit, the labels of co-located active robots, and presence of a co-located
settled robot. A settled robot remains visible forever. This last assumption is explicit:
the paper instead keeps settled robots communicating until its common `2n` deadline.

`step` applies this local rule to the actual configuration; `run` iterates it. The main
`run_exact` theorem derives the trajectory, rather than prescribing it as an execution.
`dispersed_iff` gives the exact dispersion boundary; `termination_iff` gives the exact boundary
when all settled flags are set. Settled flags are absorbing but remain observable. Thus this
is not a result on invisible terminated agents. No memory bound including labels or local
computation, arbitrary-start theorem, unoriented-ring theorem, or novelty claim is made.

Source/status table:
* Algorithm 1 settlement idea → `localRule`, `observe`, `step`, `run`: DEFINED, restricted model.
* Restricted operational trajectory → `run_exact`: PROVED.
* Restricted correctness/time/counts → the results following `run_exact`: PROVED.
* Full paper Theorem 3 and its memory bound: NOT STATED here.
-/
@[expose] public section

namespace MobilityMatters.Variants.Dispersion.RootedSweep

variable {n k : ℕ}
abbrev Config (n k : ℕ) := Fin k → ZMod n × Bool

/-- A local view contains no node, time, ring size, or distant robot information. -/
structure LocalObservation (k : ℕ) where
  self : Fin k
  activeLabels : Finset (Fin k)
  settledPresent : Bool

/-- The settling decision compares precisely the active labels seen at this node. -/
def localRule (o : LocalObservation k) : Bool :=
  !o.settledPresent && decide (∀ j ∈ o.activeLabels, o.self ≤ j)

/-- An actual view, including the settled-presence bit, extracted from a configuration. -/
def observe (c : Config n k) (i : Fin k) : LocalObservation k where
  self := i
  activeLabels := Finset.univ.filter fun j => (c j).1 = (c i).1 ∧ (c j).2 = false
  settledPresent := decide (∃ j, (c j).1 = (c i).1 ∧ (c j).2 = true)

/-- Settled robots stay. The local winner settles; every other active robot moves clockwise. -/
def step (c : Config n k) : Config n k := fun i =>
  if (c i).2 then c i
  else if localRule (observe c i) then ((c i).1, true)
  else ((c i).1 + 1, false)

/-- The synchronous operational execution from the rooted active configuration. -/
def run (r : ZMod n) : ℕ → Config n k
  | 0 => fun _ => (r, false)
  | t + 1 => step (run r t)

/-- Candidate trajectory used only as an inductive invariant. -/
def expected (r : ZMod n) (t : ℕ) : Config n k := fun i =>
  (r + (min t i.val : ℕ), decide (i.val < t))

/-- Cancellation in the ring is injective on offsets strictly below its size. -/
theorem offsets_injective (r : ZMod n) {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : r + (a : ZMod n) = r + (b : ZMod n)) : a = b := by
  have hcast := add_left_cancel h
  have hv := congrArg ZMod.val hcast
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hv

/-- In the invariant, a settled robot cannot share the active frontier node. -/
theorem expected_separation (r : ZMod n) (hn : k ≤ n) {t : ℕ} (i j : Fin k)
    (hi : i.val < t) (hj : t ≤ j.val) :
    (expected r t i).1 ≠ (expected r t j).1 := by
  simp only [expected, Nat.min_eq_right (Nat.le_of_lt hi), Nat.min_eq_left hj]
  intro h
  have hEq := offsets_injective r (by omega : i.val < n) (by omega : t < n) h
  omega

/-- An active robot's actual local view sees exactly the active suffix under the invariant. -/
theorem expected_active_view (r : ZMod n) {t : ℕ} (i : Fin k) (hi : t ≤ i.val) :
    (observe (expected r t) i).activeLabels = Finset.univ.filter (fun j => t ≤ j.val) := by
  ext j
  simp only [observe, Finset.mem_filter, Finset.mem_univ, true_and, expected,
    decide_eq_false_iff_not, Nat.not_lt]
  constructor
  · exact And.right
  · intro hj
    exact ⟨by simp [Nat.min_eq_left hi, Nat.min_eq_left hj], hj⟩

/-- No settled robot is present in an active robot's view under the invariant. -/
theorem expected_no_resident (r : ZMod n) (hn : k ≤ n) {t : ℕ}
    (i : Fin k) (hi : t ≤ i.val) : (observe (expected r t) i).settledPresent = false := by
  simp only [observe, decide_eq_false_iff_not, not_exists, not_and]
  intro j hpos hflag
  have hj : j.val < t := by simpa [expected] using hflag
  exact expected_separation r hn j i hj hi hpos

/-- The local rule elects exactly label `t` from the active suffix at boundary `t`. -/
theorem expected_winner (r : ZMod n) (hn : k ≤ n) {t : ℕ}
    (i : Fin k) (hi : t ≤ i.val) :
    localRule (observe (expected r t) i) = true ↔ i.val = t := by
  rw [localRule, expected_no_resident r hn i hi, expected_active_view r i hi]
  simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro h
    have ht : t < k := by omega
    have hm := h ⟨t, ht⟩ (by simp)
    change i.val ≤ t at hm
    omega
  · intro h j hj
    change i.val ≤ j.val
    omega

/-- The candidate invariant is preserved by the actual local transition. -/
theorem step_expected (r : ZMod n) (hn : k ≤ n) (t : ℕ) :
    step (expected (k := k) r t) = expected r (t + 1) := by
  funext i
  by_cases hi : i.val < t
  · have hi' : i.val < t + 1 := by omega
    simp [step, expected, hi, hi', Nat.min_eq_right (by omega : i.val ≤ t),
      Nat.min_eq_right (by omega : i.val ≤ t + 1)]
  · have hti : t ≤ i.val := by omega
    by_cases heq : i.val = t
    · have hw := (expected_winner r hn i hti).2 heq
      simp [step, expected, hw, heq]
    · have hw : localRule (observe (expected r t) i) = false := by
        apply Bool.eq_false_iff.mpr
        exact fun h => heq ((expected_winner r hn i hti).1 h)
      have hlt : t < i.val := by omega
      have hinext : ¬ i.val < t + 1 := by omega
      simp [step, expected, hi, hw, hinext, Nat.min_eq_left hti,
        Nat.min_eq_left (by omega : t + 1 ≤ i.val), Nat.cast_add, add_assoc]

/-- Exact trajectory of the operational run, derived by induction on its actual transitions. -/
theorem run_exact (r : ZMod n) (hn : k ≤ n) (t : ℕ) : run (k := k) r t = expected r t := by
  induction t with
  | zero => funext i; simp [run, expected]
  | succ t ih => rw [run, ih, step_expected r hn t]

/-- An absorbing settled flag also keeps its robot at the same node in every configuration. -/
theorem step_settled_immobile (c : Config n k) (i : Fin k) (hi : (c i).2 = true) :
    step c i = c i := by simp [step, hi]

/-- The precise settled prefix in the operational execution. -/
theorem run_settled_iff (r : ZMod n) (hn : k ≤ n) (t : ℕ) (i : Fin k) :
    (run r t i).2 = true ↔ i.val < t := by rw [run_exact r hn]; simp [expected]

/-- The precise active suffix in the operational execution. -/
theorem run_active_iff (r : ZMod n) (hn : k ≤ n) (t : ℕ) (i : Fin k) :
    (run r t i).2 = false ↔ t ≤ i.val := by rw [run_exact r hn]; simp [expected]

/-- Settled status persists at every later boundary of the actual run. -/
theorem settled_persists (r : ZMod n) (hn : k ≤ n) {t u : ℕ} (htu : t ≤ u)
    (i : Fin k) (hi : (run r t i).2 = true) : (run r u i).2 = true := by
  apply (run_settled_iff r hn u i).2
  have := (run_settled_iff r hn t i).1 hi
  omega

/-- Settled robots never move at any later boundary. -/
theorem settled_forever_immobile (r : ZMod n) (hn : k ≤ n) {t u : ℕ} (htu : t ≤ u)
    (i : Fin k) (hi : (run r t i).2 = true) : (run r u i).1 = (run r t i).1 := by
  have hit := (run_settled_iff r hn t i).1 hi
  rw [run_exact r hn u, run_exact r hn t]
  simp [expected, Nat.min_eq_right (by omega : i.val ≤ u),
    Nat.min_eq_right (by omega : i.val ≤ t)]

/-- All active robots occupy the same frontier node. -/
theorem active_cluster (r : ZMod n) (hn : k ≤ n) (t : ℕ) (i : Fin k)
    (hi : (run r t i).2 = false) : (run r t i).1 = r + (t : ℕ) := by
  have hit := (run_active_iff r hn t i).1 hi
  rw [run_exact r hn t]
  simp [expected, Nat.min_eq_left hit]

/-- Settled robots occupy distinct nodes. -/
theorem settled_nodes_distinct (r : ZMod n) (hn : k ≤ n) (t : ℕ) (i j : Fin k)
    (hi : (run r t i).2 = true) (hj : (run r t j).2 = true)
    (hpos : (run r t i).1 = (run r t j).1) : i = j := by
  have hit := (run_settled_iff r hn t i).1 hi
  have hjt := (run_settled_iff r hn t j).1 hj
  rw [run_exact r hn t] at hpos
  simp only [expected, Nat.min_eq_right (Nat.le_of_lt hit),
    Nat.min_eq_right (Nat.le_of_lt hjt)] at hpos
  exact Fin.ext (offsets_injective r (by omega) (by omega) hpos)

/-- An active robot and a settled robot are separated in the actual run. -/
theorem active_settled_separate (r : ZMod n) (hn : k ≤ n) (t : ℕ) (i j : Fin k)
    (hi : (run r t i).2 = true) (hj : (run r t j).2 = false) :
    (run r t i).1 ≠ (run r t j).1 := by
  have hit := (run_settled_iff r hn t i).1 hi
  have hjt := (run_active_iff r hn t j).1 hj
  rw [run_exact r hn t]
  exact expected_separation r hn i j hit hjt

/-- Exactly one robot changes from active to settled in every nonterminal round. -/
theorem unique_new_settler (r : ZMod n) (hn : k ≤ n) {t : ℕ} (ht : t < k) :
    ∃! i : Fin k, (run r t i).2 = false ∧ (run r (t + 1) i).2 = true := by
  refine ⟨⟨t, ht⟩, ?_, ?_⟩
  · simp [run_active_iff r hn, run_settled_iff r hn]
  · intro j hj
    have h1 := (run_active_iff r hn t j).1 hj.1
    have h2 := (run_settled_iff r hn (t + 1) j).1 hj.2
    apply Fin.ext
    dsimp
    omega

/-- The exact number of settled robots, counting their actual flags. -/
theorem settled_count (r : ZMod n) (hn : k ≤ n) (t : ℕ) :
    (Finset.univ.filter fun i : Fin k => (run r t i).2 = true).card = min t k := by
  simp only [run_settled_iff r hn]
  simpa only [Nat.min_comm] using (Fin.card_filter_val_lt (n := k) (m := t))

/-- The exact number of active robots, including the empty suffix after termination. -/
theorem active_count (r : ZMod n) (hn : k ≤ n) (t : ℕ) :
    (Finset.univ.filter fun i : Fin k => (run r t i).2 = false).card = k - t := by
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (p := fun i => (run r t i).2 = true)
  have hnott : (Finset.univ.filter fun i : Fin k => ¬ (run r t i).2 = true) =
      (Finset.univ.filter fun i : Fin k => (run r t i).2 = false) := by
    ext i; simp
  rw [hnott, settled_count r hn t] at hc
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- At or after boundary `k-1`, every label is already at its final node. -/
theorem final_positions (r : ZMod n) (hn : k ≤ n) {t : ℕ} (ht : k - 1 ≤ t)
    (i : Fin k) : (run r t i).1 = r + (i.val : ℕ) := by
  rw [run_exact r hn t]
  simp [expected, Nat.min_eq_right (by omega : i.val ≤ t)]

/-- Dispersion holds at every boundary at or after `k-1`. -/
theorem dispersed_after (r : ZMod n) (hn : k ≤ n) {t : ℕ} (ht : k - 1 ≤ t) :
    Function.Injective (fun i : Fin k => (run r t i).1) := by
  intro i j h
  dsimp only at h
  rw [final_positions r hn ht i, final_positions r hn ht j] at h
  exact Fin.ext (offsets_injective r (by omega) (by omega) h)

/-- Before boundary `k-1`, consecutive active labels still collide. -/
theorem collision_before (r : ZMod n) (hn : k ≤ n) {t : ℕ} (ht : t < k - 1) :
    ∃ i j : Fin k, i ≠ j ∧ (run r t i).1 = (run r t j).1 := by
  let i : Fin k := ⟨t, by omega⟩
  let j : Fin k := ⟨t + 1, by omega⟩
  refine ⟨i, j, ?_, ?_⟩
  · intro h
    have := congrArg Fin.val h
    dsimp [i, j] at this
    omega
  · rw [active_cluster r hn t i ((run_active_iff r hn t i).2 (by simp [i])),
      active_cluster r hn t j ((run_active_iff r hn t j).2 (by simp [j]))]

/-- The exact dispersion time for this operational protocol (including empty/singleton teams). -/
theorem dispersed_iff (r : ZMod n) (hn : k ≤ n) (t : ℕ) :
    Function.Injective (fun i : Fin k => (run r t i).1) ↔ k - 1 ≤ t := by
  constructor
  · intro h
    by_contra hnot
    obtain ⟨i, j, hij, hpos⟩ := collision_before r hn (by omega : t < k - 1)
    exact hij (h hpos)
  · exact dispersed_after r hn

/-- Explicitly settled flags are all set exactly from boundary `k` onward. -/
theorem termination_iff (r : ZMod n) (hn : k ≤ n) (t : ℕ) :
    (∀ i : Fin k, (run r t i).2 = true) ↔ k ≤ t := by
  simp only [run_settled_iff r hn]
  constructor
  · intro h
    by_contra hnot
    have ht : t < k := by omega
    have := h ⟨t, ht⟩
    simp at this
  · intro ht i
    omega

/-- The complete configurations are stable after the final settlement round. -/
theorem stable_after_k (r : ZMod n) (hn : k ≤ n) {t u : ℕ}
    (ht : k ≤ t) (hu : k ≤ u) : run r t = run (k := k) r u := by
  funext i
  rw [run_exact r hn t, run_exact r hn u]
  simp [expected, Nat.min_eq_right (by omega : i.val ≤ t),
    Nat.min_eq_right (by omega : i.val ≤ u), (by omega : i.val < t),
    (by omega : i.val < u)]

/-- An active robot advances exactly while its label is strictly above the round number. -/
theorem active_moves (r : ZMod n) (hn : k ≤ n) {t : ℕ} (i : Fin k)
    (hi : t < i.val) : (run r (t + 1) i).1 = (run r t i).1 + 1 := by
  rw [run_exact r hn (t + 1), run_exact r hn t]
  simp [expected, Nat.min_eq_left (by omega : t + 1 ≤ i.val),
    Nat.min_eq_left (by omega : t ≤ i.val), Nat.cast_add, add_assoc]

/-- A robot stays in place in the round when it changes its flag to settled. -/
theorem settlement_stays (r : ZMod n) (hn : k ≤ n) (i : Fin k) :
    (run r (i.val + 1) i).1 = (run r i.val i).1 := by
  rw [run_exact r hn (i.val + 1), run_exact r hn i.val]
  simp [expected]

/-- With one robot per ring node, the final operational placement covers the whole ring. -/
theorem covers_ring [NeZero n] (r : ZMod n) (heq : k = n) {t : ℕ} (ht : k - 1 ≤ t) :
    Function.Surjective (fun i : Fin k => (run r t i).1) := by
  subst k
  intro x
  refine ⟨⟨(x - r).val, (x - r).val_lt⟩, ?_⟩
  change (run r t ⟨(x - r).val, (x - r).val_lt⟩).1 = x
  rw [final_positions r (Nat.le_refl n) ht]
  simp


end MobilityMatters.Variants.Dispersion.RootedSweep
