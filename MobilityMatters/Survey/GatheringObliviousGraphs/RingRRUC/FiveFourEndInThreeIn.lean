module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TwoAdjacent
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveConverge

@[expose] public section

/-!
# The 5-ring with one hole, endpoints move inward and the three-node endpoint moves inward

Navarra2025Oblivious, Corollary III.1 (pp. 5–6) → `fiveFour_endInThreeIn` →
PROVED (CONDITIONAL: the four-node and three-node endpoints move inward).
Conditional proof piece for task #1374 under no multiplicity detection and round robin.

Numbering the hole 0, the fixed activation order visits the blocks 1, 4, 2, 3.
The first two blocks move into 2 and 3. If the rule moves toward the other node
on this pair, the two completed blocks start with a one-turn parity offset.
The effective initial bits in the fixed order are 1, 0, 0, 1.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The two endpoints precede the two interior blocks in the activation order. -/
def endIn_key (z : ZMod 5) : ℕ :=
  if z = 1 then 0 else if z = 4 then 1 else if z = 2 then 2 else 3

def endIn_node (rank : ℕ) (moved : Bool) : ZMod 5 :=
  match rank with
  | 0 => if moved then 2 else 1
  | 1 => if moved then 3 else 4
  | 2 => 2
  | _ => 3

/-- While the endpoints move, the interior blocks remain and an endpoint is occupied
exactly while it has a robot whose turn is still due. -/
private theorem endIn_occupancy {k : ℕ} (y : ZMod 5) (key place : Fin k → ℕ)
    (hkey : ∀ j, key j ≤ 3) (j2 j3 : Fin k) (h2 : key j2 = 2) (h3 : key j3 = 3)
    (t : ℕ) (z : ZMod 5) :
    (∃ j, y + endIn_node (key j) (decide (place j < t)) = y + z) ↔
      z = 2 ∨ z = 3 ∨
        (z = 1 ∧ ∃ j, key j = 0 ∧ t ≤ place j) ∨
        (z = 4 ∧ ∃ j, key j = 1 ∧ t ≤ place j) := by
  constructor
  · rintro ⟨j, hj⟩
    have he := (add_left_cancel hj).symm
    have hb := hkey j
    interval_cases hr : key j <;> by_cases hm : place j < t <;>
      simp only [hm, decide_true, decide_false, endIn_node, Bool.false_eq_true,
        ite_true, ite_false] at he <;>
      rw [he] <;>
      first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, j, hr, by omega⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨rfl, j, hr, by omega⟩))
  · rintro (rfl | rfl | ⟨rfl, j, hj, ht⟩ | ⟨rfl, j, hj, ht⟩)
    · exact ⟨j2, by simp [endIn_node, h2]⟩
    · exact ⟨j3, by simp [endIn_node, h3]⟩
    · exact ⟨j, by simp [endIn_node, hj, Nat.not_lt.mpr ht]⟩
    · exact ⟨j, by simp [endIn_node, hj, Nat.not_lt.mpr ht]⟩

/-- Three robots in increasing places with alternating bits keep the pair occupied.
Across the cut at the current round, at least one of the two successive comparisons
is between robots with the same number of turns. -/
private theorem endIn_pair {n k : ℕ} {x : ZMod n} (hx : x ≠ x + 1)
    (β : Fin k → ℕ) (π : Equiv.Perm (Fin k)) (a b d : Fin k)
    (hab : (π.symm a).val < (π.symm b).val)
    (hbd : (π.symm b).val < (π.symm d).val)
    (ha : β a = 1) (hb : β b = 0) (hd : β d = 1) (t : ℕ) :
    ta_PairOK x (ta_posF x β π t) := by
  by_cases ht : (π.symm b).val < t % k
  · refine ta_pairOK_of (fun j => ta_node_cases x _) a b ?_
    unfold ta_posF ta_flips
    rw [ha, hb, ite_eq_left (hab.trans ht), ite_eq_left ht]
    apply ta_node_ne hx
    omega
  · refine ta_pairOK_of (fun j => ta_node_cases x _) b d ?_
    unfold ta_posF ta_flips
    rw [hb, hd, ite_eq_right ht, ite_eq_right (by omega : ¬ (π.symm d).val < t % k)]
    apply ta_node_ne hx
    omega

def endIn_run (alg : RingProgram) (hk : 0 < alg.robots)
    (π : Equiv.Perm (Fin alg.robots)) (c : Fin alg.robots → ZMod 5)
    (frame : ℕ → (Fin alg.robots → ZMod 5) → Fin alg.robots → Bool) :
    ℕ → Fin alg.robots → ZMod 5
  | 0 => c
  | t + 1 =>
    let p := endIn_run alg hk π c frame t
    let j := ta_act alg.robots hk π t
    Function.update p j (dest .none alg p (frame t p j) j)

/-- A round-robin adversary when endpoints move inward and the three-node endpoint moves inward. -/
theorem fiveFour_endInThreeIn (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : ∃ y : ZMod w.n, (∀ j, w.start alg.robots j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .fwd)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨n, hn, start⟩ := w
  dsimp only at h5 hc h0 h1
  subst n
  obtain ⟨y, hh, hpop⟩ := hc
  let c := start alg.robots
  let key := fun j => endIn_key (c j - y)
  have hkey (j) : key j ≤ 3 := by
    unfold key endIn_key
    split_ifs <;> omega
  have hblock (z : ZMod 5) (hz : z ≠ 0) : ∃ j, key j = endIn_key z := by
    obtain ⟨j, hj⟩ := hpop (y + z) (by simpa using hz)
    exact ⟨j, by simp [key, c, hj]⟩
  obtain ⟨a, ha⟩ : ∃ j, key j = 0 := hblock 1 (by decide)
  obtain ⟨b, hb⟩ : ∃ j, key j = 1 := hblock 4 (by decide)
  obtain ⟨j2, hj2⟩ : ∃ j, key j = 2 := hblock 2 (by decide)
  obtain ⟨j3, hj3⟩ : ∃ j, key j = 3 := hblock 3 (by decide)
  let π := Tuple.sort key
  let place := fun j => (π.symm j).val
  have horder (i j) (h : key i < key j) : place i < place j := cv_place_lt key i j h
  have hsome : ∃ t, ∃ j, place j = t ∧ 2 ≤ key j := ⟨place j2, j2, rfl, by omega⟩
  let T := Nat.find hsome
  obtain ⟨q, hq, hqrank⟩ := Nat.find_spec hsome
  change place q = T at hq
  have hTk : T < alg.robots := hq ▸ (π.symm q).isLt
  have hcut (j) : place j < T ↔ key j < 2 := by
    constructor
    · intro hj
      by_contra! hr
      exact (Nat.find_min' hsome ⟨j, rfl, hr⟩).not_gt hj
    · intro hj
      rw [← hq]
      exact horder j q (by omega)
  have hk0 : 0 < alg.robots := by omega
  let active := ta_act alg.robots hk0 π
  have hactive (t) : place (active t) = t % alg.robots := by
    simp [place, active, ta_act]
  let P := fun t j => y + endIn_node (key j) (decide (place j < t))
  let frame := fun t (p : Fin alg.robots → ZMod 5) j =>
    if t < T then decide (key j = 0) else ta_orient p j
  let pos := endIn_run alg hk0 π c frame
  have hstep (t) : pos (t + 1) = Function.update (pos t) (active t)
      (dest .none alg (pos t) (frame t (pos t) (active t)) (active t)) := rfl
  have hstart : P 0 = c := by
    funext j
    have hlocal : ∀ z : ZMod 5, z ≠ 0 → endIn_node (endIn_key z) false = z := by decide
    have hj : c j - y ≠ 0 := sub_ne_zero.mpr (hh j)
    simp [P, key, hlocal _ hj, add_comm y]
  have hprefixMove (t) (ht : t < T) :
      P (t + 1) (active t) = dest .none alg (P t) (decide (key (active t) = 0)) (active t) := by
    let j := active t
    have hp : place j = t := (hactive t).trans (Nat.mod_eq_of_lt (ht.trans hTk))
    have hr := (hcut j).mp (hp ▸ ht)
    have hocc := endIn_occupancy y key place hkey j2 j3 hj2 hj3 t
    have hbefore : ¬ place j < t := by omega
    have hafter : place j < t + 1 := by omega
    interval_cases hj : key j
    · have hn1 : ∃ i, key i = 0 ∧ t ≤ place i := ⟨j, hj, by omega⟩
      have hn4 : ∃ i, key i = 1 ∧ t ≤ place i :=
        ⟨b, hb, by have := horder j b (by omega); omega⟩
      have hpos : P t j = y + 1 := by simp [P, hj, endIn_node, hbefore]
      have hview : view .none (P t) (P t j) true = (fun z => if z = -1 then 0 else 1) := by
        rw [hpos]
        have hv : ∀ z : ZMod 5, ((1 + sign true * z = 2 ∨ 1 + sign true * z = 3 ∨
            1 + sign true * z = 1 ∨ 1 + sign true * z = 4) ↔ z ≠ -1) := by decide
        have he := cv_view_of (P t) (y + 1) true (fun z => z ≠ -1) (fun z => by
          rw [add_assoc, hocc]
          simpa [hn1, hn4] using hv z)
        rw [he]
        funext z
        by_cases h : z = -1 <;> simp [h]
      change P (t + 1) j = dest .none alg (P t) true j
      rw [dest, hview, h0, hpos]
      simp [P, hj, endIn_node, hafter, Move.delta, sign, add_assoc]
      decide
    · have hn1 : ¬ ∃ i, key i = 0 ∧ t ≤ place i := by
        rintro ⟨i, hi, hti⟩
        have := horder i j (by omega)
        omega
      have hn4 : ∃ i, key i = 1 ∧ t ≤ place i := ⟨j, hj, by omega⟩
      have hpos : P t j = y + 4 := by simp [P, hj, endIn_node, hbefore]
      have hview : view .none (P t) (P t j) false =
          (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) := by
        rw [hpos]
        apply cv_view_of
        intro z
        rw [add_assoc, hocc]
        have hv : ∀ z : ZMod 5, ((4 + sign false * z = 2 ∨ 4 + sign false * z = 3 ∨
            4 + sign false * z = 4) ↔ z = 0 ∨ z = 1 ∨ z = 2) := by decide
        simpa [hn1, hn4] using hv z
      change P (t + 1) j = dest .none alg (P t) false j
      rw [dest, hview, h1, hpos]
      simp [P, hj, endIn_node, hafter, Move.delta, sign, add_assoc]
      decide
  have hprefix (t) : t ≤ T → pos t = P t := by
    induction t with
    | zero => exact fun _ => hstart.symm
    | succ t ih =>
      intro ht
      have htt : t < T := by omega
      rw [hstep, ih htt.le]
      unfold frame
      rw [ite_eq_left htt]
      funext j
      by_cases he : j = active t
      · subst j
        rw [Function.update_self, hprefixMove t htt]
      · rw [Function.update_of_ne he]
        have hp : place j ≠ t := fun e => he (π.symm.injective (Fin.ext
          (e.trans ((hactive t).trans (Nat.mod_eq_of_lt (htt.trans hTk))).symm)))
        have hc : place j < t + 1 ↔ place j < t := by omega
        simp [P, hc]
  let x := y + 2
  have hx : x ≠ x + 1 := by
    intro he
    exact (by decide : (0 : ZMod 5) ≠ 1) (add_left_cancel ((add_zero x).trans he))
  let β := fun j => if key j = 0 ∨ key j = 3 then 1 else 0
  have hpair (t) : ta_PairOK x (ta_posF x β π t) :=
    endIn_pair hx β π a b j3 (horder a b (by omega)) (horder b j3 (by omega))
      (by simp [β, ha]) (by simp [β, hb]) (by simp [β, hj3]) t
  have hpairT : ta_posF x β π T = P T := by
    funext j
    unfold ta_posF ta_flips
    rw [Nat.div_eq_of_lt hTk, Nat.mod_eq_of_lt hTk]
    change ta_node x (β j + (0 + if place j < T then 1 else 0)) = P T j
    have hj := hkey j
    interval_cases he : key j <;> simp [P, x, β, he, hcut, endIn_node, ta_node, add_assoc] <;>
      norm_num
  have hpair0 : ta_PairOK x (P T) := hpairT ▸ hpair T
  have hone : (1 : ZMod 5) ≠ 0 := by decide
  have htwo : (2 : ZMod 5) ≠ 0 := by decide
  have htailStep (t) (ht : T ≤ t) : pos (t + 1) = Function.update (pos t) (active t)
      (dest .none alg (pos t) (ta_orient (pos t) (active t)) (active t)) := by
    simpa [frame, Nat.not_lt.mpr ht] using hstep t
  have hagree (c0 : Fin alg.robots → ZMod 5) (he : pos T = ta_pos alg hk0 π c0 T) (s : ℕ) :
      pos (T + s) = ta_pos alg hk0 π c0 (T + s) := by
    induction s with
    | zero => exact he
    | succ s ih =>
      rw [Nat.add_succ, htailStep _ (by omega), ta_pos_succ, ih]
  have hafter (s : ℕ) : ¬ Gathered (pos (T + s)) := by
    cases hr : alg.move 5 (ta_Vc 5) with
    | stay =>
      have hstay := ta_stay_pos hk0 hone htwo π (P T) hpair0 hr
      rw [hagree (P T) ((hprefix T le_rfl).trans (hstay T).symm) s, hstay]
      exact ta_pair_not_gathered hx hpair0
    | fwd =>
      let c0 := ta_posF x β π 0
      have hfwd := ta_fwd_pos (by omega : 3 ≤ alg.robots) hk0 hone htwo π c0 β hpair rfl hr
      rw [hagree c0 ((hprefix T le_rfl).trans (hpairT.symm.trans (hfwd T).symm)) s, hfwd]
      exact ta_pair_not_gathered hx (hpair _)
    | bwd =>
      induction s with
      | zero =>
        rw [Nat.add_zero, hprefix T le_rfl]
        exact ta_pair_not_gathered hx hpair0
      | succ s ih =>
        rw [Nat.add_succ, htailStep _ (by omega)]
        exact ta_bwd_step hone htwo alg (by omega) hr _ ih _
  refine ⟨{
    pos := pos
    active := cv_sched alg.robots hk0 π
    orient := fun t => frame t (pos t)
    start := rfl
    step_active := ?_
    step_idle := ?_
    sched := ?_
  }, not_gathers_of_forall ?_⟩
  · intro t j hj
    change j = active t at hj
    subst j
    rw [hm, hstep, Function.update_self]
  · intro t j hj
    change j ≠ active t at hj
    rw [hstep, Function.update_of_ne hj]
  · rw [hs, ho]
    exact cv_sched_ok _ hk0 π
  · intro t
    change ¬ Gathered (pos t)
    by_cases ht : t ≤ T
    · rw [hprefix t ht]
      intro hg
      have he : y + (2 : ZMod 5) = y + 3 := by
        simpa [P, hj2, hj3, endIn_node] using hg j2 j3
      exact (by decide : (2 : ZMod 5) ≠ 3) (add_left_cancel he)
    · rw [← Nat.add_sub_of_le (by omega : T ≤ t)]
      exact hafter _

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
