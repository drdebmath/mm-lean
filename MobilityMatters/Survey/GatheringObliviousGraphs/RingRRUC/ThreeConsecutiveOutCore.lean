module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The greedy adversary for round-robin ring runs, and two rules it defeats

Lemmas for [Navarra2025Oblivious] Theorem III.2 ii) and Theorem III.3 (p.3-5), used by several
pieces of hub task 1641.  Moved without change from `ThreeConsecutiveOut.lean` (hub task 1390).
Views (frame `z`, orientation `o`, node `p + sign o * z`): `E = {0,1,2}`, `E' = {0,-1,-2}`,
`T = {0,1}`, `T' = {0,-1}`, `D = {0,2}`, `D' = {0,-2}`.

| statement | Lean name | status |
|---|---|---|
| if the start is outside `Bad`, every gathered configuration is in `Bad`, and outside `Bad` each robot has an orientation whose move stays outside, then some sequential round-robin execution does not gather (no multiplicity detection) | `oc_exec` | PROVED |
| `T` not forced toward: each robot can avoid a gathered configuration | `oc_core1` | PROVED |
| `D` not forced toward, `E` moves out: each robot can avoid two adjacent nodes | `oc_core2` (with `oc_side`) | PROVED |
| the views of a robot near two or three occupied nodes | `oc_view_of`, `oc_view_pat`, `oc_view2`, `oc_view3`, `oc_viewD` | PROVED |

The run activates the robots in the order `0, 1, …, k − 1` and gives each activated robot an
orientation whose move avoids `Bad`, when one exists (`oc_act`, `oc_pol`, `oc_run`).  The case with
`T` and `D` both forced toward is not treated here.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## Arithmetic and views -/

theorem oc_count_zero_iff {n k : ℕ} (c : Fin k → ZMod n) (x : ZMod n) :
    count c x = 0 ↔ ∀ j, c j ≠ x := by
  simp [count, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

theorem oc_cap_none (m : ℕ) : cap .none m = if m = 0 then 0 else 1 := by
  cases m <;> simp [cap]

theorem oc_cast_ne {n : ℕ} (m : ℕ) (h0 : 0 < m) (hm : m < n) : ((m : ℕ) : ZMod n) ≠ 0 := by
  intro h
  have := Nat.le_of_dvd h0 ((CharP.cast_eq_zero_iff (ZMod n) n m).mp h)
  omega

theorem oc_lit_ne {n : ℕ} (h5 : 5 ≤ n) :
    (1 : ZMod n) ≠ 0 ∧ (2 : ZMod n) ≠ 0 ∧ (3 : ZMod n) ≠ 0 ∧ (4 : ZMod n) ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact oc_cast_ne (n := n) 1 (by norm_num) (by omega) (by rw [Nat.cast_one]; exact h)
  · exact oc_cast_ne (n := n) 2 (by norm_num) (by omega) (by rw [Nat.cast_ofNat]; exact h)
  · exact oc_cast_ne (n := n) 3 (by norm_num) (by omega) (by rw [Nat.cast_ofNat]; exact h)
  · exact oc_cast_ne (n := n) 4 (by norm_num) (by omega) (by rw [Nat.cast_ofNat]; exact h)

theorem oc_move_cases (m : Move) : m = .stay ∨ m = .fwd ∨ m = .bwd := by
  cases m <;> simp

/-- A displacement `s * δ` equal to `s` (resp. `-s`), `s = ±1`, is the move `fwd` (resp. `bwd`). -/
theorem oc_dir {n : ℕ} (h1 : (1 : ZMod n) ≠ 0) (h2 : (2 : ZMod n) ≠ 0) (s : ZMod n)
    (hs : s * s = 1) (m : Move) :
    (s * m.delta = s → m = .fwd) ∧ (s * m.delta = -s → m = .bwd) := by
  have k0 : s ≠ 0 := fun h => h1 (by linear_combination s * h - hs)
  have k2 : 2 * s ≠ 0 := fun h => h2 (by linear_combination s * h - 2 * hs)
  cases m
  · have e : (Move.stay.delta : ZMod n) = 0 := rfl
    rw [e, mul_zero]
    exact ⟨fun h => (k0 h.symm).elim, fun h => (k0 (by linear_combination h)).elim⟩
  · have e : (Move.fwd.delta : ZMod n) = 1 := rfl
    rw [e, mul_one]
    exact ⟨fun _ => rfl, fun h => (k2 (by linear_combination h)).elim⟩
  · have e : (Move.bwd.delta : ZMod n) = -1 := rfl
    rw [e]
    exact ⟨fun h => (k2 (by linear_combination -h)).elim, fun _ => rfl⟩

theorem oc_view_of {n k : ℕ} (c : Fin k → ZMod n) (p : ZMod n) (o : Bool) (V : ZMod n → Prop)
    [DecidablePred V] (hV : ∀ z, (∃ l, c l = p + sign o * z) ↔ V z) :
    view .none c p o = fun z => if V z then 1 else 0 := by
  funext z
  simp only [view, oc_cap_none, oc_count_zero_iff]
  by_cases h : V z
  · rw [ite_eq_left h, ite_eq_right]
    obtain ⟨l, hl⟩ := (hV z).2 h
    exact fun hh => hh l hl
  · rw [ite_eq_right h, ite_eq_left]
    intro l hl
    exact h ((hV z).1 ⟨l, hl⟩)

/-- The view of a robot at `p` when the occupied nodes are `p + sign ε * w`, `w` in a pattern. -/
theorem oc_view_pat {n k : ℕ} (c : Fin k → ZMod n) (p : ZMod n) (ε : Bool) (P : ZMod n → Prop)
    [DecidablePred P] (hocc : ∀ y, (∃ l, c l = y) ↔ ∃ w, P w ∧ y = p + sign ε * w) :
    view .none c p ε = (fun z => if P z then 1 else 0) ∧
      view .none c p (!ε) = (fun z => if P (-z) then 1 else 0) := by
  have hs : (sign ε : ZMod n) * sign ε = 1 := sign_mul_self ε
  have canc : ∀ z w : ZMod n, p + sign ε * z = p + sign ε * w → z = w := fun z w h => by
    linear_combination sign ε * h - (z - w) * hs
  constructor
  · exact oc_view_of c p ε P (fun z => by
      rw [hocc]
      constructor
      · rintro ⟨w, hw, h⟩
        rw [canc z w h]
        exact hw
      · intro h
        exact ⟨z, h, rfl⟩)
  · exact oc_view_of c p (!ε) (fun z => P (-z)) (fun z => by
      rw [hocc, sign_not]
      constructor
      · rintro ⟨w, hw, h⟩
        have e : -z = w := canc (-z) w (by linear_combination h)
        show P (-z)
        rw [e]
        exact hw
      · intro h
        exact ⟨-z, h, by ring⟩)

/-- Two adjacent occupied nodes `p`, `p + sign ε`: the views `T`, `T'`. -/
theorem oc_view2 {n k : ℕ} (c : Fin k → ZMod n) (p : ZMod n) (ε : Bool)
    (hocc : ∀ y, (∃ l, c l = y) ↔ (y = p ∨ y = p + sign ε)) :
    view .none c p ε = (fun z => if z = 0 ∨ z = 1 then 1 else 0) ∧
      view .none c p (!ε) = (fun z => if z = 0 ∨ z = -1 then 1 else 0) := by
  have h := oc_view_pat c p ε (fun w => w = 0 ∨ w = 1) (fun y => by
    rw [hocc]
    constructor
    · rintro (h | h)
      · exact ⟨0, Or.inl rfl, by rw [h]; ring⟩
      · exact ⟨1, Or.inr rfl, by rw [h]; ring⟩
    · rintro ⟨w, (hw | hw), h⟩
      · left; rw [h, hw]; ring
      · right; rw [h, hw]; ring)
  refine ⟨h.1, h.2.trans ?_⟩
  funext z
  exact if_congr (by simp only [neg_eq_iff_eq_neg, neg_zero]) rfl rfl

/-- Three consecutive occupied nodes `p`, `p + sign ε`, `p + 2 sign ε`: the views `E`, `E'`. -/
theorem oc_view3 {n k : ℕ} (c : Fin k → ZMod n) (p : ZMod n) (ε : Bool)
    (hocc : ∀ y, (∃ l, c l = y) ↔ (y = p ∨ y = p + sign ε ∨ y = p + 2 * sign ε)) :
    view .none c p ε = (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ∧
      view .none c p (!ε) = (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) := by
  have h := oc_view_pat c p ε (fun w => w = 0 ∨ w = 1 ∨ w = 2) (fun y => by
    rw [hocc]
    constructor
    · rintro (h | h | h)
      · exact ⟨0, Or.inl rfl, by rw [h]; ring⟩
      · exact ⟨1, Or.inr (Or.inl rfl), by rw [h]; ring⟩
      · exact ⟨2, Or.inr (Or.inr rfl), by rw [h]; ring⟩
    · rintro ⟨w, (hw | hw | hw), h⟩
      · left; rw [h, hw]; ring
      · right; left; rw [h, hw]; ring
      · right; right; rw [h, hw]; ring)
  refine ⟨h.1, h.2.trans ?_⟩
  funext z
  exact if_congr (by simp only [neg_eq_iff_eq_neg, neg_zero]) rfl rfl

/-- Two occupied nodes `p`, `p + 2 sign ε` at distance 2: the views `D`, `D'`. -/
theorem oc_viewD {n k : ℕ} (c : Fin k → ZMod n) (p : ZMod n) (ε : Bool)
    (hocc : ∀ y, (∃ l, c l = y) ↔ (y = p ∨ y = p + 2 * sign ε)) :
    view .none c p ε = (fun z => if z = 0 ∨ z = 2 then 1 else 0) ∧
      view .none c p (!ε) = (fun z => if z = 0 ∨ z = -2 then 1 else 0) := by
  have h := oc_view_pat c p ε (fun w => w = 0 ∨ w = 2) (fun y => by
    rw [hocc]
    constructor
    · rintro (h | h)
      · exact ⟨0, Or.inl rfl, by rw [h]; ring⟩
      · exact ⟨2, Or.inr rfl, by rw [h]; ring⟩
    · rintro ⟨w, (hw | hw), h⟩
      · left; rw [h, hw]; ring
      · right; rw [h, hw]; ring)
  refine ⟨h.1, h.2.trans ?_⟩
  funext z
  exact if_congr (by simp only [neg_eq_iff_eq_neg, neg_zero]) rfl rfl

/-! ## The greedy adversary -/

/-- The configuration after robot `a` moves with orientation `o`. -/
def oc_new {n : ℕ} (alg : RingProgram) (c : Fin alg.robots → ZMod n) (o : Bool)
    (a : Fin alg.robots) : Fin alg.robots → ZMod n :=
  fun j => if j = a then dest .none alg c o j else c j

theorem oc_new_self {n : ℕ} (alg : RingProgram) (c : Fin alg.robots → ZMod n) (o : Bool)
    (a : Fin alg.robots) : oc_new alg c o a a = dest .none alg c o a := by
  unfold oc_new; rw [ite_eq_left rfl]

theorem oc_new_other {n : ℕ} (alg : RingProgram) (c : Fin alg.robots → ZMod n) (o : Bool)
    (a j : Fin alg.robots) (h : j ≠ a) : oc_new alg c o a j = c j := by
  unfold oc_new; rw [ite_eq_right h]

/-- The robot activated in round `t` (the order `0, 1, …, k − 1`). -/
def oc_act (k : ℕ) (hk : 0 < k) (t : ℕ) : Fin k := ⟨t % k, Nat.mod_lt _ hk⟩

/-- The orientation: `true`, unless the move with `true` reaches a `Bad` configuration. -/
noncomputable def oc_pol {n : ℕ} (alg : RingProgram) (Bad : (Fin alg.robots → ZMod n) → Prop)
    (c : Fin alg.robots → ZMod n) (a : Fin alg.robots) : Bool :=
  haveI := Classical.propDecidable (Bad (oc_new alg c true a))
  if Bad (oc_new alg c true a) then false else true

theorem oc_pol_good {n : ℕ} (alg : RingProgram) (Bad : (Fin alg.robots → ZMod n) → Prop)
    (c : Fin alg.robots → ZMod n) (a : Fin alg.robots)
    (h : ¬ (Bad (oc_new alg c true a) ∧ Bad (oc_new alg c false a))) :
    ¬ Bad (oc_new alg c (oc_pol alg Bad c a) a) := by
  unfold oc_pol
  split_ifs with hb
  · exact fun hf => h ⟨hb, hf⟩
  · exact hb

/-- The positions of the greedy run. -/
noncomputable def oc_run {n : ℕ} (alg : RingProgram) (s0 : Fin alg.robots → ZMod n)
    (Bad : (Fin alg.robots → ZMod n) → Prop) (hk : 0 < alg.robots) : ℕ → Fin alg.robots → ZMod n
  | 0 => s0
  | t + 1 => oc_new alg (oc_run alg s0 Bad hk t)
      (oc_pol alg Bad (oc_run alg s0 Bad hk t) (oc_act alg.robots hk t)) (oc_act alg.robots hk t)

/-- **The greedy adversary**: if from every configuration outside `Bad` every robot has an
orientation that keeps the configuration outside `Bad`, a start outside `Bad` is never gathered
when `Bad` contains the gathered configurations. -/
theorem oc_exec (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (hk : 0 < alg.robots)
    (Bad : (Fin alg.robots → ZMod w.n) → Prop) (h0 : ¬ Bad (w.start alg.robots))
    (hstep : ∀ c a, ¬ Bad c → ¬ (Bad (oc_new alg c true a) ∧ Bad (oc_new alg c false a)))
    (hng : ∀ c, ¬ Bad c → ¬ Gathered c) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  have hInv : ∀ t, ¬ Bad (oc_run alg (w.start alg.robots) Bad hk t) := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih => exact oc_pol_good alg Bad _ _ (hstep _ _ ih)
  have hrr : RoundRobin (rrSchedule alg.robots hk) :=
    ⟨Equiv.refl _, fun t j htj => by
      simp only [rrSchedule, Equiv.refl_apply]
      congr 1
      exact Fin.ext htj⟩
  have hseq : Schedule.IsSequential (rrSchedule alg.robots hk) :=
    ⟨fun t => ⟨_, rfl⟩, rrSchedule_fair _ hk⟩
  refine ⟨{ pos := oc_run alg (w.start alg.robots) Bad hk
            active := rrSchedule alg.robots hk
            orient := fun t _ => oc_pol alg Bad (oc_run alg (w.start alg.robots) Bad hk t)
              (oc_act alg.robots hk t)
            start := rfl
            step_active := fun t j hj => ?_
            step_idle := fun t j hj => ?_
            sched := ?_ }, ?_⟩
  · have hj' : j = oc_act alg.robots hk t := Set.mem_singleton_iff.mp hj
    rw [hm, hj']
    exact oc_new_self alg _ _ _
  · have hj' : j ≠ oc_act alg.robots hk t := fun h => hj (Set.mem_singleton_iff.mpr h)
    exact oc_new_other alg _ _ _ j hj'
  · rw [hs, ho]
    exact ⟨hseq, hrr⟩
  · exact not_gathers_of_forall fun t => hng _ (hInv t)

/-! ## R1: `T` not forced toward -/

theorem oc_core1 {n : ℕ} (h5 : 5 ≤ n) (alg : RingProgram)
    (hT : ¬ (alg.move n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd ∧
      alg.move n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd))
    (c : Fin alg.robots → ZMod n) (hc : ¬ Gathered c) (a : Fin alg.robots) :
    ¬ (Gathered (oc_new alg c true a) ∧ Gathered (oc_new alg c false a)) := by
  rintro ⟨g1, g2⟩
  obtain ⟨h1, h2, -, -⟩ := oc_lit_ne h5
  obtain ⟨b, hba⟩ : ∃ b, b ≠ a := by
    by_contra hno
    push Not at hno
    exact hc fun i j => by rw [hno i, hno j]
  have hoth : ∀ j, j ≠ a → c j = c b := fun j hj => by
    have := g1 j b
    rwa [oc_new_other alg c true a j hj, oc_new_other alg c true a b hba] at this
  have hpa : c a ≠ c b := fun h => hc fun i j => by
    have hi : c i = c b := if hi : i = a then by rw [hi, h] else hoth i hi
    have hj : c j = c b := if hj : j = a then by rw [hj, h] else hoth j hj
    rw [hi, hj]
  have hd : ∀ o, dest .none alg c o a = c b := fun o => by
    cases o
    · have := g2 a b
      rwa [oc_new_self, oc_new_other alg c false a b hba] at this
    · have := g1 a b
      rwa [oc_new_self, oc_new_other alg c true a b hba] at this
  obtain ⟨ε, hε⟩ : ∃ ε : Bool, c b = c a + sign ε := by
    have h := hd true
    unfold dest at h
    rcases oc_move_cases (alg.move n (view .none c (c a) true)) with hm | hm | hm <;>
      rw [hm] at h
    · exact (hpa (by rw [← h]; simp [Move.delta])).elim
    · exact ⟨true, by rw [← h]; simp [Move.delta]⟩
    · exact ⟨false, by rw [← h]; simp [sign, Move.delta]⟩
  have hocc : ∀ y, (∃ l, c l = y) ↔ (y = c a ∨ y = c a + sign ε) := by
    intro y
    constructor
    · rintro ⟨l, rfl⟩
      by_cases hl : l = a
      · left; rw [hl]
      · right; rw [hoth l hl, hε]
    · rintro (h | h)
      · exact ⟨a, h.symm⟩
      · exact ⟨b, hε.trans h.symm⟩
  obtain ⟨hv1, hv2⟩ := oc_view2 c (c a) ε hocc
  have hs : (sign ε : ZMod n) * sign ε = 1 := sign_mul_self ε
  have e1 : (sign ε : ZMod n) *
      (alg.move n (fun z => if z = 0 ∨ z = 1 then 1 else 0)).delta = sign ε := by
    have h := hd ε
    unfold dest at h
    rw [hv1, hε] at h
    linear_combination h
  have e2 : (sign ε : ZMod n) *
      (alg.move n (fun z => if z = 0 ∨ z = -1 then 1 else 0)).delta = -sign ε := by
    have h := hd (!ε)
    unfold dest at h
    rw [hv2, hε, sign_not] at h
    linear_combination -h
  exact hT ⟨(oc_dir h1 h2 _ hs _).1 e1, (oc_dir h1 h2 _ hs _).2 e2⟩

/-! ## R2: `D` not forced toward -/

/-- A step from outside the two-adjacent shapes into one: the moving robot `a` is alone, steps
to `c a + sign ε`, and the other robots are on `c a + sign ε`, `c a + 2 sign ε`, the far one
occupied. -/
theorem oc_side {n : ℕ} (_h5 : 5 ≤ n) (alg : RingProgram) (c : Fin alg.robots → ZMod n)
    (hc : ¬ Models.onTwoAdjacent c) (a : Fin alg.robots) (o : Bool)
    (h : Models.onTwoAdjacent (oc_new alg c o a)) :
    ∃ ε : Bool, dest .none alg c o a = c a + sign ε ∧
      ((∀ j, j ≠ a → c j = c a + sign ε ∨ c j = c a + 2 * sign ε) ∧
        ∃ j, j ≠ a ∧ c j = c a + 2 * sign ε) := by
  obtain ⟨y, hy⟩ := h
  have hoth : ∀ j, j ≠ a → c j = y ∨ c j = y + 1 := fun j hj => by
    have := hy j
    rwa [oc_new_other alg c o a j hj] at this
  have hdy : dest .none alg c o a = y ∨ dest .none alg c o a = y + 1 := by
    have := hy a
    rwa [oc_new_self] at this
  have hpy : ¬ (c a = y ∨ c a = y + 1) := fun hp =>
    hc ⟨y, fun j => if hj : j = a then by rw [hj]; exact hp else hoth j hj⟩
  obtain ⟨ε, hε⟩ : ∃ ε : Bool, dest .none alg c o a = c a + sign ε := by
    have hdne : dest .none alg c o a ≠ c a := fun he => hpy (he ▸ hdy)
    unfold dest at hdne ⊢
    rcases oc_move_cases (alg.move n (view .none c (c a) o)) with hm | hm | hm <;>
      rw [hm] at hdne ⊢
    · exact (hdne (by simp [Move.delta])).elim
    · exact ⟨o, by simp [Move.delta]⟩
    · exact ⟨!o, by rw [sign_not]; simp [Move.delta]⟩
  have st : (sign true : ZMod n) = 1 := rfl
  have sf : (sign false : ZMod n) = -1 := rfl
  refine ⟨ε, hε, ?_⟩
  cases ε
  · rw [sf] at hε
    have hyd : y = c a - 2 := by
      rcases hdy with h | h
      · exact (hpy (Or.inr (by linear_combination h - hε))).elim
      · linear_combination hε - h
    rw [sf]
    refine ⟨fun j hj => ?_, ?_⟩
    · rcases hoth j hj with h | h
      · right; linear_combination h + hyd
      · left; linear_combination h + hyd
    · by_contra hno
      push Not at hno
      apply hc
      refine ⟨c a - 1, fun j => ?_⟩
      by_cases hj : j = a
      · right; rw [hj]; ring
      · left
        rcases hoth j hj with h | h
        · exact (hno j hj (by linear_combination h + hyd)).elim
        · linear_combination h + hyd
  · rw [st] at hε
    have hyd : y = c a + 1 := by
      rcases hdy with h | h
      · linear_combination hε - h
      · exact (hpy (Or.inl (by linear_combination h - hε))).elim
    rw [st]
    refine ⟨fun j hj => ?_, ?_⟩
    · rcases hoth j hj with h | h
      · left; linear_combination h + hyd
      · right; linear_combination h + hyd
    · by_contra hno
      push Not at hno
      apply hc
      refine ⟨c a, fun j => ?_⟩
      by_cases hj : j = a
      · left; rw [hj]
      · right
        rcases hoth j hj with h | h
        · linear_combination h + hyd
        · exact (hno j hj (by linear_combination h + hyd)).elim

theorem oc_core2 {n : ℕ} (h5 : 5 ≤ n) (alg : RingProgram)
    (hE : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd)
    (hD : ¬ (alg.move n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd ∧
      alg.move n (fun z => if z = 0 ∨ z = -2 then 1 else 0) = .bwd))
    (c : Fin alg.robots → ZMod n) (hc : ¬ Models.onTwoAdjacent c) (a : Fin alg.robots) :
    ¬ (Models.onTwoAdjacent (oc_new alg c true a) ∧
      Models.onTwoAdjacent (oc_new alg c false a)) := by
  rintro ⟨g1, g2⟩
  obtain ⟨h1, h2, h3, h4⟩ := oc_lit_ne h5
  have st : (sign true : ZMod n) = 1 := rfl
  have sf : (sign false : ZMod n) = -1 := rfl
  obtain ⟨ε, hdt, hoth, ⟨b, hba, hb⟩⟩ := oc_side h5 alg c hc a true g1
  obtain ⟨ε', hdf, hoth', -⟩ := oc_side h5 alg c hc a false g2
  have hee : ε' = ε := by
    rcases hoth' b hba with h | h <;> rw [hb] at h <;> cases ε <;> cases ε' <;>
      simp only [st, sf] at h <;>
      first
      | rfl
      | exact (h3 (by linear_combination h)).elim
      | exact (h3 (by linear_combination -h)).elim
      | exact (h4 (by linear_combination h)).elim
      | exact (h4 (by linear_combination -h)).elim
  rw [hee] at hdf
  have hd : ∀ o, dest .none alg c o a = c a + sign ε := fun o => by
    cases o
    · exact hdf
    · exact hdt
  have hs : (sign ε : ZMod n) * sign ε = 1 := sign_mul_self ε
  by_cases hmid : ∃ j, j ≠ a ∧ c j = c a + sign ε
  · obtain ⟨m, hma, hm⟩ := hmid
    have hocc : ∀ y, (∃ l, c l = y) ↔
        (y = c a ∨ y = c a + sign ε ∨ y = c a + 2 * sign ε) := by
      intro y
      constructor
      · rintro ⟨l, rfl⟩
        by_cases hl : l = a
        · left; rw [hl]
        · right; exact hoth l hl
      · rintro (h | h | h)
        · exact ⟨a, h.symm⟩
        · exact ⟨m, hm.trans h.symm⟩
        · exact ⟨b, hb.trans h.symm⟩
    have hv := (oc_view3 c (c a) ε hocc).1
    have h := hd ε
    unfold dest at h
    rw [hv, hE] at h
    have e : (Move.bwd.delta : ZMod n) = -1 := rfl
    rw [e] at h
    have h2s : (2 : ZMod n) * sign ε = 0 := by linear_combination -h
    exact h2 (by linear_combination sign ε * h2s - 2 * hs)
  · push Not at hmid
    have hocc : ∀ y, (∃ l, c l = y) ↔ (y = c a ∨ y = c a + 2 * sign ε) := by
      intro y
      constructor
      · rintro ⟨l, rfl⟩
        by_cases hl : l = a
        · left; rw [hl]
        · right; exact (hoth l hl).resolve_left (hmid l hl)
      · rintro (h | h)
        · exact ⟨a, h.symm⟩
        · exact ⟨b, hb.trans h.symm⟩
    obtain ⟨hv1, hv2⟩ := oc_viewD c (c a) ε hocc
    have e1 : (sign ε : ZMod n) *
        (alg.move n (fun z => if z = 0 ∨ z = 2 then 1 else 0)).delta = sign ε := by
      have h := hd ε
      unfold dest at h
      rw [hv1] at h
      linear_combination h
    have e2 : (sign ε : ZMod n) *
        (alg.move n (fun z => if z = 0 ∨ z = -2 then 1 else 0)).delta = -sign ε := by
      have h := hd (!ε)
      unfold dest at h
      rw [hv2, sign_not] at h
      linear_combination -h
    exact hD ⟨(oc_dir h1 h2 _ hs _).1 e1, (oc_dir h1 h2 _ hs _).2 e2⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
