module

public import MobilityMatters.Survey.ObliviousExploration.SourceOperational

@[expose] public section

/-!
# The five-robot tower-chain phase

Lamani, Potop-Butucaru and Tixeuil, arXiv:0910.0832v1, Algorithms 3--4
(printed p. 11) and Appendix B (printed p. 13). The normalized phase has a
tower at 0, fixed single robots at 2 and 3, and the isolated robot at `-d`.
Initially `d=1`. Only the isolated robot moves, away from the tower, until
`d=n-4`, forming the terminal tower-chain at 0,2,3,4.

The local signature below is a function of the anonymous weak whole-ring view.
The two robots in the tower have no identifiers in their observations. Robot
indices in `phasePositions` are proof coordinates for the source's fixed roles.

This file does not discharge the arbitrary-start five-robot upper bound.
The Block Module (Algorithms 1--2), phase composition, and the full pending
asynchronous/batch execution bridge remain separate required proof obligations.
In particular, the tower phase alone never visits node 1: it was visited before
tower creation, so coverage must account for the preceding five-node block.

**Survey linkage (artifact audit, hub task 336, 21 Nov 2026).** Classification (b), supporting lemma file. It is imported by `FiveSixNode` (whose `every_fair_execution` gives `Survey.ObliviousExploration.GeneratedRing.fiveSix_fair` and `ring_met`) and by `FiveAsyncPhase`. Its arbitrary-size phase results bear on record `oblivious-exploration/ring/result/Lamani2010Ring` (`Claims.oblivious_exploration.obligation_Lamani2010Ring_ring_1`). No theorem proves this row: it needs every ring size in the row's class, and the Block Module (Algorithms 1--2), phase composition and the arbitrary-size asynchronous transport are not formalized. Since hub task 99 (25 Nov 2026) the record `oblivious-exploration/ring-ssync/result/Lamani2010Ring` (`obligation_Lamani2010Ring_ring_ssync_0`) is the four-robot Exploration-odd row on odd `n > 7` (Appendix A, Algorithm 5, at most 4 robots); the five-robot Block Module results and the six-node instance lie outside its class and bound, so this file does not bear on it.
-/

namespace MobilityMatters.Variants.ObliviousExploration.FiveTerminating

open Classical MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration

/-- The complete rooted view of the isolated robot, in the direction toward
the tower; offsets `d+2,d+3` are the stationary two-robot block. -/
def signature (n d : ℕ) : RingView n := fun x =>
  if x = (d : ZMod n) then 2
  else if x = 0 ∨ x = ((d+2 : ℕ) : ZMod n) ∨ x = ((d+3 : ℕ) : ZMod n) then 1
  else 0

def mirror {n : ℕ} (v : RingView n) : RingView n := fun x => v (-x)

@[simp] theorem mirror_mirror {n : ℕ} (v : RingView n) : mirror (mirror v) = v := by
  funext x
  simp [mirror]

/-- The isolated robot has at least one empty node left to enter. -/
def MovingSignature (n : ℕ) (v : RingView n) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ d + 5 ≤ n ∧ v = signature n d

/-- Algorithm 4 as a total local rule on the phase's full weak readings.
No flag, private state, global position, or other robot's frame is an input. -/
noncomputable def towerPhaseRule (n : ℕ) (v : RingView n) : RingStep :=
  if MovingSignature n v then .backward
  else if MovingSignature n (mirror v) then .forward
  else .stay

noncomputable def towerPhaseProgram : ObliviousRingProgram where
  robots := 5
  initPos := fun _ _ _ => 0
  compute := towerPhaseRule

/-- Canonical role coordinates: the two tower robots, fixed block, walker. -/
def phasePositions (n d : ℕ) : Fin 5 → ZMod n := ![0, 0, 2, 3, -(d : ZMod n)]

private theorem cast_injective_below {n a b : ℕ} (ha : a < n) (hb : b < n)
    (he : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hm := (ZMod.natCast_eq_natCast_iff' a b n).mp he
  simpa only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hm

private theorem cast_ne_zero {n a : ℕ} (ha : 0 < a) (han : a < n) :
    (a : ZMod n) ≠ 0 := by
  intro he
  have hz := cast_injective_below han (by omega : 0 < n) (by simpa using he)
  omega

private theorem walker_ne {n d a : ℕ} (hd : 1 ≤ d) (han : d + a < n) :
    -(d : ZMod n) ≠ (a : ZMod n) := by
  intro he
  have hz := cast_ne_zero (show 0 < d+a by omega) han
  apply hz
  push_cast
  rw [← he]
  exact add_neg_cancel _

theorem signature_eq_two_iff (n d : ℕ) (x : ZMod n) :
    signature n d x = 2 ↔ x = (d : ZMod n) := by
  unfold signature
  split_ifs <;> simp_all

theorem signature_at_zero {n d : ℕ} (hd : 1 ≤ d) (hn : d+5 ≤ n) :
    signature n d 0 = 1 := by
  have hd0 : (d : ZMod n) ≠ 0 := cast_ne_zero (by omega) (by omega)
  simp [signature, Ne.symm hd0]

theorem signature_at_neg_one {n d : ℕ} (hd : 1 ≤ d) (hn : d+5 ≤ n) :
    signature n d (-1) = 0 := by
  have h1 : (-1 : ZMod n) ≠ (d : ZMod n) := by
    intro h
    have hz := cast_ne_zero (show 0 < d+1 by omega) (show d+1 < n by omega)
    apply hz
    push_cast
    rw [← h]
    simp
  have h0 : (-1 : ZMod n) ≠ 0 :=
    neg_ne_zero.mpr (by
      simpa only [Nat.cast_one] using
        cast_ne_zero (n := n) (a := 1) (by omega) (by omega))
  have h2 : (-1 : ZMod n) ≠ ((d+2 : ℕ) : ZMod n) := by
    intro h
    have hz := cast_ne_zero (show 0 < d+3 by omega) (show d+3 < n by omega)
    apply hz
    push_cast at h ⊢
    linear_combination -h
  have h3 : (-1 : ZMod n) ≠ ((d+3 : ℕ) : ZMod n) := by
    intro h
    have hz := cast_ne_zero (show 0 < d+4 by omega) (show d+4 < n by omega)
    apply hz
    push_cast at h ⊢
    linear_combination -h
  rw [signature, ite_eq_right h1]
  exact ite_eq_right (fun h => h.elim h0 (fun h => h.elim h2 h3))

theorem signature_at_one_ne_one {n d : ℕ} (hd : 1 ≤ d) (hn : d+5 ≤ n) :
    signature n d 1 ≠ 1 := by
  have h0 : (1 : ZMod n) ≠ 0 := by
    simpa only [Nat.cast_one] using
      cast_ne_zero (n := n) (a := 1) (by omega) (by omega)
  have h2 : (1 : ZMod n) ≠ ((d+2 : ℕ) : ZMod n) := by
    intro h
    have he := cast_injective_below (show 1 < n by omega) (show d+2 < n by omega)
      (by simpa using h)
    omega
  have h3 : (1 : ZMod n) ≠ ((d+3 : ℕ) : ZMod n) := by
    intro h
    have he := cast_injective_below (show 1 < n by omega) (show d+3 < n by omega)
      (by simpa using h)
    omega
  by_cases ht : (1 : ZMod n) = (d : ZMod n)
  · rw [signature, ite_eq_left ht]
    decide
  · rw [signature, ite_eq_right ht,
      ite_eq_right (fun h => h.elim h0 (fun h => h.elim h2 h3))]
    decide

/-- A root with a singleton adjacent on its negative side cannot be the source
phase's isolated walker in this orientation. -/
theorem not_movingSignature_of_negative_neighbour {n : ℕ} (v : RingView n)
    (h : v (-1) = 1) : ¬ MovingSignature n v := by
  rintro ⟨d, hd, hn, hv⟩
  rw [hv, signature_at_neg_one hd hn] at h
  omega

theorem not_movingSignature_of_positive_neighbour {n : ℕ} (v : RingView n)
    (h : v 1 = 1) : ¬ MovingSignature n v := by
  rintro ⟨d, hd, hn, hv⟩
  exact signature_at_one_ne_one hd hn (hv ▸ h)

theorem not_movingSignature_of_tower {n : ℕ} (v : RingView n)
    (h : v 0 = 2) : ¬ MovingSignature n v := by
  rintro ⟨d, hd, hn, hv⟩
  rw [hv, signature_at_zero hd hn] at h
  omega

/-- The two oriented isolated-walker signatures cannot coincide. This is the
orientation argument for the source's elected walker, not a chirality assumption. -/
theorem signature_ne_mirror {n d e : ℕ} (hn : 6 ≤ n)
    (hd : 1 ≤ d) (hdn : d+5 ≤ n) (_he : 1 ≤ e) (_hen : e+5 ≤ n) :
    signature n d ≠ mirror (signature n e) := by
  intro hv
  have hmark : -(d : ZMod n) = (e : ZMod n) := by
    apply (signature_eq_two_iff n e _).mp
    have h := congrFun hv (d : ZMod n)
    exact h.symm.trans (by simp [signature])
  have h2 : (2 : ZMod n) ≠ 0 := cast_ne_zero (n := n) (a := 2) (by omega) (by omega)
  have h4 : (4 : ZMod n) ≠ 0 := cast_ne_zero (n := n) (a := 4) (by omega) (by omega)
  have h5 : (5 : ZMod n) ≠ 0 := cast_ne_zero (n := n) (a := 5) (by omega) (by omega)
  have hxt : -((d+2 : ℕ) : ZMod n) ≠ (e : ZMod n) := by
    intro h
    apply h2
    push_cast at h
    linear_combination hmark - h
  have hx0 : -((d+2 : ℕ) : ZMod n) ≠ 0 :=
    neg_ne_zero.mpr (cast_ne_zero (by omega) (by omega))
  have hx2 : -((d+2 : ℕ) : ZMod n) ≠ ((e+2 : ℕ) : ZMod n) := by
    intro h
    apply h4
    push_cast at h
    linear_combination hmark - h
  have hx3 : -((d+2 : ℕ) : ZMod n) ≠ ((e+3 : ℕ) : ZMod n) := by
    intro h
    apply h5
    push_cast at h
    linear_combination hmark - h
  have hout : signature n e (-((d+2 : ℕ) : ZMod n)) = 0 := by
    rw [signature, ite_eq_right hxt]
    exact ite_eq_right (fun h => h.elim hx0 (fun h => h.elim hx2 hx3))
  have hself : ((d+2 : ℕ) : ZMod n) ≠ (d : ZMod n) := by
    intro h
    apply h2
    push_cast at h
    linear_combination h
  have hin : signature n d ((d+2 : ℕ) : ZMod n) = 1 := by
    rw [signature, ite_eq_right hself]
    exact ite_eq_left (Or.inr (Or.inl rfl))
  have hh := congrFun hv ((d+2 : ℕ) : ZMod n)
  change signature n d ((d+2 : ℕ) : ZMod n) =
    signature n e (-((d+2 : ℕ) : ZMod n)) at hh
  rw [hin, hout] at hh
  omega

theorem rule_signature {n d : ℕ} (hd : 1 ≤ d) (hn : d+5 ≤ n) :
    towerPhaseRule n (signature n d) = .backward := by
  apply ite_eq_left
  exact ⟨d, hd, hn, rfl⟩

theorem rule_mirror_signature {n d : ℕ} (hn : 6 ≤ n)
    (hd : 1 ≤ d) (hdn : d+5 ≤ n) :
    towerPhaseRule n (mirror (signature n d)) = .forward := by
  have hnot : ¬ MovingSignature n (mirror (signature n d)) := by
    rintro ⟨e,he,hen,hv⟩
    exact signature_ne_mirror hn he hen hd hdn hv.symm
  unfold towerPhaseRule
  rw [ite_eq_right hnot, mirror_mirror]
  apply ite_eq_left
  exact ⟨d, hd, hdn, rfl⟩

/-- Exact count of the phase's five physical robots. -/
theorem phase_count {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d) (hdn : d+4 ≤ n)
    (y : ZMod n) :
    ringCount (phasePositions n d) y =
      if y = 0 then 2 else if y = 2 ∨ y = 3 ∨ y = -(d : ZMod n) then 1 else 0 := by
  have h2 : (2 : ZMod n) ≠ 0 := cast_ne_zero (n := n) (a := 2) (by omega) (by omega)
  have h3 : (3 : ZMod n) ≠ 0 := cast_ne_zero (n := n) (a := 3) (by omega) (by omega)
  have h23 : (2 : ZMod n) ≠ 3 := by
    intro h
    have he := cast_injective_below (show 2 < n by omega) (show 3 < n by omega)
      (by simpa using h)
    omega
  have hw0 : -(d : ZMod n) ≠ 0 := by simpa using walker_ne hd (show d+0 < n by omega)
  have hw2 : -(d : ZMod n) ≠ 2 := by simpa using walker_ne hd (show d+2 < n by omega)
  have hw3 : -(d : ZMod n) ≠ 3 := by simpa using walker_ne hd (show d+3 < n by omega)
  have hsum : ringCount (phasePositions n d) y =
      ∑ i : Fin 5, if phasePositions n d i = y then 1 else 0 := by
    symm
    exact Finset.sum_boole _ _
  rw [hsum]
  clear hsum
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, phasePositions,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  by_cases hy0 : y = 0 <;> by_cases hy2 : y = 2 <;>
    by_cases hy3 : y = 3 <;> by_cases hyw : y = -(d : ZMod n) <;>
    simp_all [eq_comm]

/-- An observer's actual native weak view, with one locally chosen orientation. -/
def phaseView (n d : ℕ) (i : Fin 5) (o : Bool) : RingView n :=
  (obliviousRingSystem n 5 .weak).look (fun _ => o)
    (fun j => (phasePositions n d j, ())) i

theorem phaseView_false (n d : ℕ) (i : Fin 5) :
    phaseView n d i false = mirror (phaseView n d i true) := by
  funext x
  simp only [phaseView, mirror, obliviousRingSystem, ringSign]
  congr 2
  ring

theorem phaseView_walker {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d) (hdn : d+4 ≤ n) :
    phaseView n d 4 true = signature n d := by
  funext x
  have h0 : -(d : ZMod n) + x = 0 ↔ x = (d : ZMod n) := by
    constructor <;> intro h <;> linear_combination h
  have h2 : -(d : ZMod n) + x = 2 ↔ x = ((d+2 : ℕ) : ZMod n) := by
    push_cast
    constructor <;> intro h <;> linear_combination h
  have h3 : -(d : ZMod n) + x = 3 ↔ x = ((d+3 : ℕ) : ZMod n) := by
    push_cast
    constructor <;> intro h <;> linear_combination h
  have hw : -(d : ZMod n) + x = -(d : ZMod n) ↔ x = 0 := by
    constructor <;> intro h <;> linear_combination h
  change min (ringCount (phasePositions n d) (-(d : ZMod n) + 1*x)) 2 = signature n d x
  rw [one_mul, phase_count hn hd hdn]
  simp only [h0, h2, h3, hw, signature]
  split_ifs <;> norm_num <;> tauto

/-- The fixed two-singleton block never moves: each robot sees its neighbour
as a singleton, which no moving-walker signature permits. Tower robots see 2
at their own node and likewise cannot mistake themselves for the walker. -/
theorem phaseRule_stationary {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d) (hdn : d+4 ≤ n)
    (i : Fin 5) (hi : i ≠ 4) (o : Bool) :
    towerPhaseRule n (phaseView n d i o) = .stay := by
  have count0 : ringCount (phasePositions n d) 0 = 2 := by
    simp [phase_count hn hd hdn]
  have count2 : ringCount (phasePositions n d) 2 = 1 := by
    have h2 : (2 : ZMod n) ≠ 0 := cast_ne_zero (n := n) (a := 2) (by omega) (by omega)
    simp [phase_count hn hd hdn, h2]
  have count3 : ringCount (phasePositions n d) 3 = 1 := by
    have h3 : (3 : ZMod n) ≠ 0 := cast_ne_zero (n := n) (a := 3) (by omega) (by omega)
    simp [phase_count hn hd hdn, h3]
  have hnot : ∀ o, ¬ MovingSignature n (phaseView n d i o) := by
    intro o
    fin_cases i
    · apply not_movingSignature_of_tower
      change min (ringCount (phasePositions n d) (0 + ringSign n o * 0)) 2 = 2
      simp only [mul_zero, add_zero]
      rw [count0]
      decide
    · apply not_movingSignature_of_tower
      change min (ringCount (phasePositions n d) (0 + ringSign n o * 0)) 2 = 2
      simp only [mul_zero, add_zero]
      rw [count0]
      decide
    · cases o
      · apply not_movingSignature_of_negative_neighbour
        change min (ringCount (phasePositions n d) ((2 : ZMod n) + (-1)*(-1))) 2 = 1
        rw [show (2 : ZMod n) + (-1)*(-1) = 3 by ring, count3]
        decide
      · apply not_movingSignature_of_positive_neighbour
        change min (ringCount (phasePositions n d) ((2 : ZMod n) + 1*1)) 2 = 1
        rw [show (2 : ZMod n) + 1*1 = 3 by ring, count3]
        decide
    · cases o
      · apply not_movingSignature_of_positive_neighbour
        change min (ringCount (phasePositions n d) ((3 : ZMod n) + (-1)*1)) 2 = 1
        rw [show (3 : ZMod n) + (-1)*1 = 2 by ring, count2]
        decide
      · apply not_movingSignature_of_negative_neighbour
        change min (ringCount (phasePositions n d) ((3 : ZMod n) + 1*(-1))) 2 = 1
        rw [show (3 : ZMod n) + 1*(-1) = 2 by ring, count2]
        decide
    · exact (hi rfl).elim
  unfold towerPhaseRule
  rw [ite_eq_right (hnot o)]
  have hm : mirror (phaseView n d i o) = phaseView n d i (!o) := by
    cases o
    · simp [phaseView_false]
    · exact (phaseView_false n d i).symm
  rw [hm, ite_eq_right (hnot (!o))]

theorem phaseRule_walker {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d) (hdn : d+5 ≤ n)
    (o : Bool) :
    towerPhaseRule n (phaseView n d 4 o) = if o then .backward else .forward := by
  cases o
  · rw [phaseView_false, phaseView_walker hn hd (by omega)]
    exact rule_mirror_signature hn hd hdn
  · rw [phaseView_walker hn hd (by omega)]
    exact rule_signature hd hdn

/-- The phase's counter counts actual source walker moves; inactive robots and
activations after the terminal pattern do not decrease it. -/
noncomputable def remaining (n : ℕ) (σ : RoundSchedule (Fin 5)) : ℕ → ℕ
  | 0 => n - 5
  | t+1 => if (4 : Fin 5) ∈ σ t then remaining n σ t - 1 else remaining n σ t

theorem remaining_antitone (n : ℕ) (σ : RoundSchedule (Fin 5)) :
    Antitone (remaining n σ) := by
  apply antitone_nat_of_succ_le
  intro t
  rw [remaining]
  split_ifs <;> omega

theorem remaining_le_initial (n : ℕ) (σ : RoundSchedule (Fin 5)) (t : ℕ) :
    remaining n σ t ≤ n-5 :=
  remaining_antitone n σ (Nat.zero_le t)

theorem remaining_eventually_zero (n : ℕ) (σ : RoundSchedule (Fin 5)) (hσ : σ.Fair) :
    ∃ T, ∀ t ≥ T, remaining n σ t = 0 := by
  have hmono := remaining_antitone n σ
  have hex : ∃ t, remaining n σ t = 0 := by
    by_contra hn
    have hpos (t : ℕ) : 0 < remaining n σ t := by
      have hne : remaining n σ t ≠ 0 := fun h => hn ⟨t,h⟩
      omega
    have hbound : ∀ k : ℕ, ∃ t, remaining n σ t + k ≤ n-5 := by
      intro k
      induction k with
      | zero => exact ⟨0, by simp [remaining]⟩
      | succ k ih =>
        obtain ⟨t, ht⟩ := ih
        obtain ⟨u, hu, ha⟩ := hσ 4 t
        refine ⟨u+1, ?_⟩
        have hm := hmono hu
        have hp := hpos u
        rw [remaining, ite_eq_left ha]
        omega
    obtain ⟨t, ht⟩ := hbound (n-5+1)
    omega
  obtain ⟨T,hT⟩ := hex
  refine ⟨T, fun t ht => ?_⟩
  have hm := hmono ht
  omega

/-- Every intermediate source distance is attained, so the moving robot
cannot skip an empty node on the arc it explores. -/
theorem remaining_hits (n : ℕ) (σ : RoundSchedule (Fin 5)) (hσ : σ.Fair)
    (r : ℕ) (hr : r ≤ n-5) : ∃ t, remaining n σ t = r := by
  obtain ⟨T,hT⟩ := remaining_eventually_zero n σ hσ
  have hex : ∃ t, remaining n σ t ≤ r := ⟨T, by rw [hT T le_rfl]; omega⟩
  let t := Nat.find hex
  have htle : remaining n σ t ≤ r := Nat.find_spec hex
  cases ht : t with
  | zero =>
    refine ⟨0, ?_⟩
    have he : remaining n σ 0 ≤ r := by simpa [ht] using htle
    simp only [remaining] at he ⊢
    omega
  | succ u =>
    have hprev : ¬ remaining n σ u ≤ r := by
      exact Nat.find_min hex (by omega : u < Nat.find hex)
    refine ⟨u+1, ?_⟩
    have hnext : remaining n σ (u+1) ≤ r := by simpa [ht] using htle
    rw [remaining] at hnext ⊢
    split_ifs at hnext ⊢ <;> omega

/-- The progress measure determines the physical normalized walker position. -/
noncomputable def phaseDistance (n : ℕ) (σ : RoundSchedule (Fin 5)) (t : ℕ) : ℕ :=
  n - 4 - remaining n σ t

theorem phaseDistance_bounds {n : ℕ} (hn : 6 ≤ n) (σ : RoundSchedule (Fin 5)) (t : ℕ) :
    1 ≤ phaseDistance n σ t ∧ phaseDistance n σ t + 4 ≤ n := by
  have hr := remaining_le_initial n σ t
  simp only [phaseDistance]
  omega

def phaseConfiguration (n d : ℕ) :
    Configuration (obliviousRingSystem n 5 .weak) Unit :=
  fun i => ((phasePositions n d i, ()), ())

theorem phaseRule_terminal {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d)
    (hdn : d+4 = n) (o : Bool) :
    towerPhaseRule n (phaseView n d 4 o) = .stay := by
  have h3 : ((d+3 : ℕ) : ZMod n) = -1 := by
    have hz : ((d+4 : ℕ) : ZMod n) = 0 := by
      rw [hdn]
      exact ZMod.natCast_self n
    push_cast at hz ⊢
    linear_combination hz
  have hne : (-1 : ZMod n) ≠ (d : ZMod n) := by
    intro h
    have hz := cast_ne_zero (show 0 < d+1 by omega) (show d+1 < n by omega)
    apply hz
    push_cast
    linear_combination -h
  have hv : phaseView n d 4 true (-1) = 1 := by
    rw [phaseView_walker hn hd (by omega)]
    simp [signature, hne, h3]
  have hnot : ¬ MovingSignature n (phaseView n d 4 true) :=
    not_movingSignature_of_negative_neighbour _ hv
  have hmnot : ¬ MovingSignature n (mirror (phaseView n d 4 true)) := by
    apply not_movingSignature_of_positive_neighbour
    simpa [mirror] using hv
  cases o
  · rw [phaseView_false]
    simp [towerPhaseRule, hmnot, hnot]
  · simp [towerPhaseRule, hnot, hmnot]

theorem native_move_walker {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d) (hdn : d+5 ≤ n)
    (frames : Fin 5 → Bool) :
    (obliviousRingSystem n 5 .weak).move frames
      (fun j => (phasePositions n d j, ())) 4
      (towerPhaseRule n (phaseView n d 4 (frames 4))) =
      phasePositions n (d+1) 4 := by
  rw [phaseRule_walker hn hd hdn]
  cases hf : frames 4 <;>
    simp [obliviousRingSystem, hf, phasePositions, ringSign] <;> ring

theorem phase_step_moving {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d) (hdn : d+5 ≤ n)
    (active : Set (Fin 5)) (frames : Fin 5 → Bool) :
    step (obliviousRingSystem n 5 .weak) (towerPhaseProgram.toAlgorithm n .weak)
      active frames (phaseConfiguration n d) =
      phaseConfiguration n (if (4 : Fin 5) ∈ active then d+1 else d) := by
  funext i
  by_cases hi : i = 4
  · subst i
    by_cases ha : (4 : Fin 5) ∈ active
    · have hcalc : (towerPhaseProgram.toAlgorithm n .weak).compute
          (phaseConfiguration n d 4).2
          ((obliviousRingSystem n 5 .weak).look frames
            (fun j => (phaseConfiguration n d j).1) 4) =
          ((), (), towerPhaseRule n (phaseView n d 4 (frames 4))) := rfl
      simp only [step, ha, ite_true, hcalc]
      apply Prod.ext
      · apply Prod.ext
        · exact native_move_walker hn hd hdn frames
        · rfl
      · rfl
    · simp [step, ha, phaseConfiguration]
  · have hr := phaseRule_stationary hn hd (by omega) i hi (frames i)
    have hcalc : (towerPhaseProgram.toAlgorithm n .weak).compute
        (phaseConfiguration n d i).2
        ((obliviousRingSystem n 5 .weak).look frames
          (fun j => (phaseConfiguration n d j).1) i) = ((), (), RingStep.stay) := by
      change ((), (), towerPhaseRule n (phaseView n d i (frames i))) = _
      rw [hr]
    by_cases ha : i ∈ active
    · simp only [step, ha, ite_true, hcalc]
      apply Prod.ext
      · apply Prod.ext
        · change phasePositions n d i = phasePositions n _ i
          fin_cases i <;> simp_all [phasePositions]
        · rfl
      · rfl
    · simp only [step, ha, ite_false]
      change phaseConfiguration n d i = phaseConfiguration n _ i
      fin_cases i <;> simp_all [phasePositions, phaseConfiguration]

theorem phase_step_terminal {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d) (hdn : d+4=n)
    (active : Set (Fin 5)) (frames : Fin 5 → Bool) :
    step (obliviousRingSystem n 5 .weak) (towerPhaseProgram.toAlgorithm n .weak)
      active frames (phaseConfiguration n d) = phaseConfiguration n d := by
  funext i
  have hr : towerPhaseRule n (phaseView n d i (frames i)) = .stay := by
    by_cases hi : i = 4
    · subst i
      exact phaseRule_terminal hn hd hdn _
    · exact phaseRule_stationary hn hd (by omega) i hi _
  have hcalc : (towerPhaseProgram.toAlgorithm n .weak).compute
      (phaseConfiguration n d i).2
      ((obliviousRingSystem n 5 .weak).look frames
        (fun j => (phaseConfiguration n d j).1) i) = ((), (), RingStep.stay) := by
    change ((), (), towerPhaseRule n (phaseView n d i (frames i))) = _
    rw [hr]
  by_cases ha : i ∈ active
  · simp only [step, ha, ite_true, hcalc]
    rfl
  · simp only [step, ha, ite_false]

theorem phaseDistance_succ {n : ℕ} (hn : 6 ≤ n) (σ : RoundSchedule (Fin 5)) (t : ℕ) :
    phaseDistance n σ (t+1) =
      if (4 : Fin 5) ∈ σ t ∧ phaseDistance n σ t + 4 < n
      then phaseDistance n σ t + 1 else phaseDistance n σ t := by
  have hb := remaining_le_initial n σ t
  by_cases ha : (4 : Fin 5) ∈ σ t
  · by_cases hz : remaining n σ t = 0
    · have hnot : ¬ ((4 : Fin 5) ∈ σ t ∧ phaseDistance n σ t + 4 < n) := by
        intro h
        have hh := h.2
        simp only [phaseDistance, hz, Nat.sub_zero] at hh
        omega
      rw [ite_eq_right hnot]
      simp only [phaseDistance, remaining, ite_eq_left ha, hz, Nat.zero_sub]
    · have hp : 0 < remaining n σ t := by omega
      have hd : phaseDistance n σ t + 4 < n := by simp [phaseDistance]; omega
      rw [ite_eq_left ⟨ha,hd⟩]
      simp only [phaseDistance, remaining, ite_eq_left ha]
      omega
  · rw [ite_eq_right (fun h => ha h.1)]
    simp only [phaseDistance, remaining, ite_eq_right ha]

noncomputable def phaseExecution {n : ℕ} (hn : 6 ≤ n) (σ : RoundSchedule (Fin 5))
    (frames : ℕ → Fin 5 → Bool) :
    Execution (obliviousRingSystem n 5 .weak) (towerPhaseProgram.toAlgorithm n .weak) where
  conf := fun t => phaseConfiguration n (phaseDistance n σ t)
  sched := σ
  adv := frames
  step_eq := by
    intro t
    have hb := phaseDistance_bounds hn σ t
    by_cases hm : phaseDistance n σ t + 4 < n
    · rw [phaseDistance_succ hn]
      have hs := phase_step_moving hn hb.1 (by omega) (σ t) (frames t)
      simpa only [hm, and_true] using hs.symm
    · have ht : phaseDistance n σ t + 4 = n := by omega
      rw [phaseDistance_succ hn]
      have hs := phase_step_terminal hn hb.1 ht (σ t) (frames t)
      simpa only [hm, and_false, ite_false] using hs.symm

theorem phaseExecution_eventually_constant {n : ℕ} (hn : 6 ≤ n)
    (σ : RoundSchedule (Fin 5)) (hσ : σ.Fair) (frames : ℕ → Fin 5 → Bool) :
    ∃ T, ∀ t ≥ T, (phaseExecution hn σ frames).conf t =
      (phaseExecution hn σ frames).conf T := by
  obtain ⟨T,hT⟩ := remaining_eventually_zero n σ hσ
  refine ⟨T, fun t ht => ?_⟩
  simp [phaseExecution, phaseDistance, hT t ht, hT T le_rfl]

/-- Nodes visited before tower creation: exactly the source's five-node block. -/
noncomputable def priorBlock (n : ℕ) : Finset (ZMod n) := {0,1,2,3,-1}

theorem phaseExecution_covers_with_history {n : ℕ} (hn : 6 ≤ n)
    (σ : RoundSchedule (Fin 5)) (hσ : σ.Fair) (frames : ℕ → Fin 5 → Bool)
    (v : ZMod n) :
    v ∈ priorBlock n ∨ ∃ t i, ((phaseExecution hn σ frames).conf t i).1.1 = v := by
  let : NeZero n := ⟨by omega⟩
  have hvn : v.val < n := ZMod.val_lt v
  by_cases hsmall : v.val < 4
  · left
    have hv := ZMod.natCast_zmod_val v
    have hcases : v.val=0 ∨ v.val=1 ∨ v.val=2 ∨ v.val=3 := by omega
    rcases hcases with h | h | h | h <;> rw [← hv,h] <;> simp [priorBlock]
  · right
    have hr : v.val-4 ≤ n-5 := by omega
    obtain ⟨t,ht⟩ := remaining_hits n σ hσ (v.val-4) hr
    refine ⟨t,4,?_⟩
    have hd : phaseDistance n σ t + v.val = n := by
      have hb := remaining_le_initial n σ t
      simp only [phaseDistance, ht]
      omega
    have hc : ((phaseDistance n σ t : ℕ) : ZMod n) + (v.val : ZMod n) = 0 := by
      rw [← Nat.cast_add, hd]
      exact ZMod.natCast_self n
    change -((phaseDistance n σ t : ℕ) : ZMod n) = v
    rw [← ZMod.natCast_zmod_val v]
    linear_combination -hc

noncomputable def movedIn (n : ℕ) (σ : RoundSchedule (Fin 5)) (t : ℕ) : ℕ :=
  if (4 : Fin 5) ∈ σ t ∧ 0 < remaining n σ t then 1 else 0

noncomputable def phaseMoveCount (n : ℕ) (σ : RoundSchedule (Fin 5)) (T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, movedIn n σ t

theorem phaseMoveCount_add_remaining (n : ℕ) (σ : RoundSchedule (Fin 5)) (T : ℕ) :
    phaseMoveCount n σ T + remaining n σ T = n-5 := by
  induction T with
  | zero => simp [phaseMoveCount, remaining]
  | succ T ih =>
    have hsum : phaseMoveCount n σ (T+1) = phaseMoveCount n σ T + movedIn n σ T := by
      exact Finset.sum_range_succ _ T
    rw [hsum, remaining]
    by_cases ha : (4 : Fin 5) ∈ σ T
    · by_cases hz : remaining n σ T = 0
      · simp only [ha, ite_true, movedIn, hz, lt_self_iff_false, and_false, ite_false,
          Nat.zero_sub, Nat.add_zero]
        omega
      · have hp : 0 < remaining n σ T := by omega
        simp only [ha, ite_true, movedIn, hp, and_self]
        omega
    · simp only [ha, ite_false, movedIn, false_and, Nat.add_zero]
      exact ih

/-- The source progress counter is the actual run's move count: all four
stationary roles cost zero and the elected walker costs one exactly when it moves. -/
theorem phaseExecution_movesIn {n : ℕ} (hn : 6 ≤ n) (σ : RoundSchedule (Fin 5))
    (frames : ℕ → Fin 5 → Bool) (t : ℕ) :
    movesIn (phaseExecution hn σ frames).conf t = movedIn n σ t := by
  have hsum : movesIn (phaseExecution hn σ frames).conf t =
      if nodeOf ((phaseExecution hn σ frames).conf (t+1)) (4 : Fin 5) =
        nodeOf ((phaseExecution hn σ frames).conf t) (4 : Fin 5) then 0 else 1 := by
    unfold movesIn
    apply Finset.sum_eq_single 4
    · intro i _ hi
      have he : nodeOf ((phaseExecution hn σ frames).conf (t+1)) i =
          nodeOf ((phaseExecution hn σ frames).conf t) i := by
        fin_cases i <;> simp_all [nodeOf, phaseExecution, phaseConfiguration, phasePositions] <;> rfl
      exact ite_eq_left he
    · simp
  rw [hsum]
  have hb := phaseDistance_bounds hn σ t
  by_cases ha : (4 : Fin 5) ∈ σ t
  · by_cases hz : remaining n σ t = 0
    · have hdnext : phaseDistance n σ (t+1) = phaseDistance n σ t := by
        simp only [phaseDistance, remaining, ite_eq_left ha, hz, Nat.zero_sub]
      have he : nodeOf ((phaseExecution hn σ frames).conf (t+1)) (4 : Fin 5) =
          nodeOf ((phaseExecution hn σ frames).conf t) (4 : Fin 5) := by
        change phasePositions n (phaseDistance n σ (t+1)) 4 = phasePositions n (phaseDistance n σ t) 4
        rw [hdnext]
      rw [ite_eq_left he]
      simp [movedIn, hz]
    · have hp : 0 < remaining n σ t := by omega
      have hd : phaseDistance n σ t + 4 < n := by
        have hr := remaining_le_initial n σ t
        simp only [phaseDistance]
        omega
      have hdnext : phaseDistance n σ (t+1) = phaseDistance n σ t+1 := by
        rw [phaseDistance_succ hn, ite_eq_left ⟨ha,hd⟩]
      have hne : nodeOf ((phaseExecution hn σ frames).conf (t+1)) (4 : Fin 5) ≠
          nodeOf ((phaseExecution hn σ frames).conf t) (4 : Fin 5) := by
        change -((phaseDistance n σ (t+1) : ℕ) : ZMod n) ≠
          -((phaseDistance n σ t : ℕ) : ZMod n)
        rw [hdnext]
        intro h
        have h1 : (1 : ZMod n) ≠ 0 := by
          simpa only [Nat.cast_one] using
            cast_ne_zero (n := n) (a := 1) (by omega) (by omega)
        apply h1
        push_cast at h
        linear_combination -h
      rw [ite_eq_right hne]
      simp [movedIn, ha, hp]
  · have hdnext : phaseDistance n σ (t+1) = phaseDistance n σ t := by
      rw [phaseDistance_succ hn, ite_eq_right (by simp [ha])]
    have he : nodeOf ((phaseExecution hn σ frames).conf (t+1)) (4 : Fin 5) =
        nodeOf ((phaseExecution hn σ frames).conf t) (4 : Fin 5) := by
      change phasePositions n (phaseDistance n σ (t+1)) 4 = phasePositions n (phaseDistance n σ t) 4
      rw [hdnext]
    rw [ite_eq_left he]
    simp [movedIn, ha]

theorem phaseExecution_totalMoves {n : ℕ} (hn : 6 ≤ n) (σ : RoundSchedule (Fin 5))
    (frames : ℕ → Fin 5 → Bool) (T : ℕ) :
    totalMoves (phaseExecution hn σ frames).conf T = phaseMoveCount n σ T := by
  unfold totalMoves phaseMoveCount
  apply Finset.sum_congr rfl
  intro t _
  exact phaseExecution_movesIn hn σ frames t

/-- Appendix B's exact `n-5` phase-move bound, now for the actual native phase
execution and every fair scheduler/frame sequence. -/
theorem phaseExecution_terminates_with_exact_moves {n : ℕ} (hn : 6 ≤ n)
    (σ : RoundSchedule (Fin 5)) (hσ : σ.Fair) (frames : ℕ → Fin 5 → Bool) :
    ∃ T, totalMoves (phaseExecution hn σ frames).conf T = n-5 ∧
      ∀ t ≥ T, (phaseExecution hn σ frames).conf t =
        (phaseExecution hn σ frames).conf T := by
  obtain ⟨T,hT⟩ := remaining_eventually_zero n σ hσ
  refine ⟨T,?_,?_⟩
  · rw [phaseExecution_totalMoves]
    have hcount := phaseMoveCount_add_remaining n σ T
    rw [hT T le_rfl, Nat.add_zero] at hcount
    exact hcount
  · intro t ht
    simp [phaseExecution, phaseDistance, hT t ht, hT T le_rfl]

end MobilityMatters.Variants.ObliviousExploration.FiveTerminating
