module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers11
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.IaModSucc

@[expose] public section

/-!
# Three consecutive occupied nodes: the case `OutStay` of the rule's answers

Piece of hub task 1370 (`RingRRUC.threeConsecutive_never`, [Navarra2025Oblivious] Theorem III.2 ii)
p.3-4).  Views named below (frame `z`, orientation `o`, node `p + sign o * z`): `S = {-1,0,1}`
(the centre robot), `E = {0,1,2}`, `E' = {0,-1,-2}` (an end robot facing the centre / away),
`T = {0,1}`, `T' = {0,-1}` (a robot on two adjacent occupied nodes).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The view `E` for `ZMod n`: `1` at offsets `0`, `1` and `2`, and `0` elsewhere. For a robot at `x - 1` with orientation `true`, these offsets are exactly the three consecutive occupied nodes `x - 1`, `x` and `x + 1`. -/
def os_E (n : ℕ) : ZMod n → ℕ := fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0

/-- The view `E'` for `ZMod n`: `1` at offsets `0`, `-1` and `-2`, and `0` elsewhere. For a robot at `x - 1` with orientation `false`, these offsets are exactly the three consecutive occupied nodes `x - 1`, `x` and `x + 1`, seen in the reversed frame. -/
def os_E' (n : ℕ) : ZMod n → ℕ := fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0

/-- The view `S` for `ZMod n`: `1` at offsets `-1`, `0` and `1`, and `0` elsewhere. For the centre robot at `x`, these offsets are exactly the three consecutive occupied nodes `x - 1`, `x` and `x + 1`, in either orientation. -/
def os_S (n : ℕ) : ZMod n → ℕ := fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0

/-- The view `D` for `ZMod n`: `1` at offsets `0` and `2`, and `0` elsewhere. For a robot at `x - 1` with orientation `true`, these offsets are the two occupied end nodes `x - 1` and `x + 1`, with the empty middle node `x` between them. -/
def os_D (n : ℕ) : ZMod n → ℕ := fun z => if z = 0 ∨ z = 2 then 1 else 0

/-- The view `D'` for `ZMod n`: `1` at offsets `0` and `-2`, and `0` elsewhere. For a robot at `x - 1` with orientation `false`, these offsets are the two occupied end nodes `x - 1` and `x + 1`, seen in the reversed frame, with the empty middle node `x` between them. -/
def os_D' (n : ℕ) : ZMod n → ℕ := fun z => if z = 0 ∨ z = -2 then 1 else 0

/-- If `hocc` says that `c` occupies exactly the three consecutive nodes `x - 1`, `x` and `x + 1`, then the view from the left end `x - 1` with orientation `o` is `os_E n` when `o` is `true` and `os_E' n` when `o` is `false`. -/
theorem os_vIn {n k : ℕ} {c : Fin k → ZMod n} {x : ZMod n}
    (hocc : ∀ y, (∃ l, c l = y) ↔ (y = x - 1 ∨ y = x ∨ y = x + 1)) (o : Bool) :
    view .none c (x - 1) o = cond o (os_E n) (os_E' n) := by
  cases o
  · exact view_eq_ite_of_iff c (x - 1) false (fun z => z = 0 ∨ z = -1 ∨ z = -2) (fun z => by
      rw [hocc, show (sign false : ZMod n) = -1 from rfl]
      constructor <;> rintro (h | h | h) <;>
        first
        | (left; linear_combination -h)
        | (right; left; linear_combination -h)
        | (right; right; linear_combination -h)
        | (left; linear_combination h)
        | (right; left; linear_combination h)
        | (right; right; linear_combination h))
  · exact view_eq_ite_of_iff c (x - 1) true (fun z => z = 0 ∨ z = 1 ∨ z = 2) (fun z => by
      rw [hocc, show (sign true : ZMod n) = 1 from rfl]
      constructor <;> rintro (h | h | h) <;>
        first
        | (left; linear_combination h)
        | (right; left; linear_combination h)
        | (right; right; linear_combination h))

/-- If `hocc` says that `c` occupies exactly the three consecutive nodes `x - 1`, `x` and `x + 1`, then the view from the right end `x + 1` with orientation `!o` is the same `cond o (os_E n) (os_E' n)` as the view from the left end with orientation `o`. -/
theorem os_vIn' {n k : ℕ} {c : Fin k → ZMod n} {x : ZMod n}
    (hocc : ∀ y, (∃ l, c l = y) ↔ (y = x - 1 ∨ y = x ∨ y = x + 1)) (o : Bool) :
    view .none c (x + 1) (!o) = cond o (os_E n) (os_E' n) := by
  cases o
  · exact view_eq_ite_of_iff c (x + 1) true (fun z => z = 0 ∨ z = -1 ∨ z = -2) (fun z => by
      rw [hocc, show (sign true : ZMod n) = 1 from rfl]
      constructor <;> rintro (h | h | h) <;>
        first
        | (left; linear_combination h)
        | (right; left; linear_combination h)
        | (right; right; linear_combination h))
  · exact view_eq_ite_of_iff c (x + 1) false (fun z => z = 0 ∨ z = 1 ∨ z = 2) (fun z => by
      rw [hocc, show (sign false : ZMod n) = -1 from rfl]
      constructor <;> rintro (h | h | h) <;>
        first
        | (left; linear_combination -h)
        | (right; left; linear_combination -h)
        | (right; right; linear_combination -h))

/-- If `hocc` says that `c` occupies exactly the three consecutive nodes `x - 1`, `x` and `x + 1`, then the view from the centre node `x` is `os_S n` in either orientation `o`. -/
theorem os_vS {n k : ℕ} {c : Fin k → ZMod n} {x : ZMod n}
    (hocc : ∀ y, (∃ l, c l = y) ↔ (y = x - 1 ∨ y = x ∨ y = x + 1)) (o : Bool) :
    view .none c x o = os_S n := by
  cases o
  · exact view_eq_ite_of_iff c x false (fun z => z = -1 ∨ z = 0 ∨ z = 1) (fun z => by
      rw [hocc, show (sign false : ZMod n) = -1 from rfl]
      constructor <;> rintro (h | h | h) <;>
        first
        | (left; linear_combination -h)
        | (right; left; linear_combination -h)
        | (right; right; linear_combination -h))
  · exact view_eq_ite_of_iff c x true (fun z => z = -1 ∨ z = 0 ∨ z = 1) (fun z => by
      rw [hocc, show (sign true : ZMod n) = 1 from rfl]
      constructor <;> rintro (h | h | h) <;>
        first
        | (left; linear_combination h)
        | (right; left; linear_combination h)
        | (right; right; linear_combination h))

/-- If `hocc` says that `c` occupies exactly the two end nodes `x - 1` and `x + 1` (the middle node `x` is empty), then the view from the left end `x - 1` with orientation `o` is `os_D n` when `o` is `true` and `os_D' n` when `o` is `false`. -/
theorem os_vD {n k : ℕ} {c : Fin k → ZMod n} {x : ZMod n}
    (hocc : ∀ y, (∃ l, c l = y) ↔ (y = x - 1 ∨ y = x + 1)) (o : Bool) :
    view .none c (x - 1) o = cond o (os_D n) (os_D' n) := by
  cases o
  · exact view_eq_ite_of_iff c (x - 1) false (fun z => z = 0 ∨ z = -2) (fun z => by
      rw [hocc, show (sign false : ZMod n) = -1 from rfl]
      constructor <;> rintro (h | h) <;>
        first
        | (left; linear_combination -h)
        | (right; linear_combination -h))
  · exact view_eq_ite_of_iff c (x - 1) true (fun z => z = 0 ∨ z = 2) (fun z => by
      rw [hocc, show (sign true : ZMod n) = 1 from rfl]
      constructor <;> rintro (h | h) <;>
        first
        | (left; linear_combination h)
        | (right; linear_combination h))

/-- If `hocc` says that `c` occupies exactly the two end nodes `x - 1` and `x + 1` (the middle node `x` is empty), then the view from the right end `x + 1` with orientation `!o` is the same `cond o (os_D n) (os_D' n)` as the view from the left end with orientation `o`. -/
theorem os_vD' {n k : ℕ} {c : Fin k → ZMod n} {x : ZMod n}
    (hocc : ∀ y, (∃ l, c l = y) ↔ (y = x - 1 ∨ y = x + 1)) (o : Bool) :
    view .none c (x + 1) (!o) = cond o (os_D n) (os_D' n) := by
  cases o
  · exact view_eq_ite_of_iff c (x + 1) true (fun z => z = 0 ∨ z = -2) (fun z => by
      rw [hocc, show (sign true : ZMod n) = 1 from rfl]
      constructor <;> rintro (h | h) <;>
        first
        | (left; linear_combination h)
        | (right; linear_combination h))
  · exact view_eq_ite_of_iff c (x + 1) false (fun z => z = 0 ∨ z = 2) (fun z => by
      rw [hocc, show (sign false : ZMod n) = -1 from rfl]
      constructor <;> rintro (h | h) <;>
        first
        | (left; linear_combination -h)
        | (right; linear_combination -h))

/-- From `hall` (every robot of `c` is at `x - 1`, `x` or `x + 1`) and witnesses `hl`, `hx` and `hr` that each of the three nodes is occupied, concludes that `c` occupies exactly those three nodes: `y` is occupied if and only if `y = x - 1 ∨ y = x ∨ y = x + 1`. -/
theorem os_occ_three {n k : ℕ} {c : Fin k → ZMod n} {x : ZMod n}
    (hall : ∀ j, c j = x - 1 ∨ c j = x ∨ c j = x + 1)
    (hl : ∃ j, c j = x - 1) (hx : ∃ j, c j = x) (hr : ∃ j, c j = x + 1) :
    ∀ y, (∃ j, c j = y) ↔ (y = x - 1 ∨ y = x ∨ y = x + 1) := by
  intro y
  constructor
  · rintro ⟨j, hj⟩
    rw [← hj]
    exact hall j
  · rintro (h | h | h) <;> rw [h]
    exacts [hl, hx, hr]

/-- From `hall` (every robot of `c` is at `x - 1` or `x + 1`) and witnesses `hl` and `hr` that both end nodes are occupied, concludes that `c` occupies exactly those two nodes: `y` is occupied if and only if `y = x - 1 ∨ y = x + 1`, so the middle node `x` is empty. -/
theorem os_occ_gap {n k : ℕ} {c : Fin k → ZMod n} {x : ZMod n}
    (hall : ∀ j, c j = x - 1 ∨ c j = x + 1)
    (hl : ∃ j, c j = x - 1) (hr : ∃ j, c j = x + 1) :
    ∀ y, (∃ j, c j = y) ↔ (y = x - 1 ∨ y = x + 1) := by
  intro y
  constructor
  · rintro ⟨j, hj⟩
    rw [← hj]
    exact hall j
  · rintro (h | h) <;> rw [h]
    exacts [hl, hr]

def os_act (k : ℕ) (hk : 0 < k) (t : ℕ) : Fin k := ⟨t % k, Nat.mod_lt _ hk⟩

def os_pol {n k : ℕ} (x : ZMod n) (oSt fS g : Bool) (a b : Fin k) (c : Fin k → ZMod n) : Bool :=
  if c a = x then (if c b = x + 1 then fS else !fS)
  else if ∃ j, c j = x then (if c a = x - 1 then oSt else !oSt)
  else (if c a = x - 1 then g else !g)

def os_new {n : ℕ} (alg : RingProgram) (c : Fin alg.robots → ZMod n) (o : Bool)
    (a : Fin alg.robots) : Fin alg.robots → ZMod n :=
  fun j => if j = a then dest .none alg c o j else c j

theorem os_new_self {n : ℕ} (alg : RingProgram) (c : Fin alg.robots → ZMod n) (o : Bool)
    (a : Fin alg.robots) : os_new alg c o a a = dest .none alg c o a := by
  simp [os_new]

theorem os_new_other {n : ℕ} (alg : RingProgram) (c : Fin alg.robots → ZMod n) (o : Bool)
    (a j : Fin alg.robots) (h : j ≠ a) : os_new alg c o a j = c j := by
  simp [os_new, h]

def os_run {n : ℕ} (alg : RingProgram) (s0 : Fin alg.robots → ZMod n) (x : ZMod n)
    (oSt fS g : Bool) (hk : 0 < alg.robots) : ℕ → Fin alg.robots → ZMod n
  | 0 => s0
  | t + 1 => os_new alg (os_run alg s0 x oSt fS g hk t)
      (os_pol x oSt fS g (os_act alg.robots hk t) (os_act alg.robots hk (t + 1))
        (os_run alg s0 x oSt fS g hk t)) (os_act alg.robots hk t)

theorem os_execution (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (x : ZMod w.n) (oSt fS g : Bool)
    (hk : 0 < alg.robots) :
    ∃ e : Execution axes w alg, e.pos = os_run alg (w.start alg.robots) x oSt fS g hk := by
  have hrr : RoundRobin (rrSchedule alg.robots hk) :=
    ⟨Equiv.refl _, fun t j htj => by
      simp only [rrSchedule, Equiv.refl_apply]
      congr 1
      exact Fin.ext htj⟩
  have hseq : Schedule.IsSequential (rrSchedule alg.robots hk) :=
    ⟨fun t => ⟨_, rfl⟩, rrSchedule_fair _ hk⟩
  refine ⟨{ pos := os_run alg (w.start alg.robots) x oSt fS g hk
            active := rrSchedule alg.robots hk
            orient := fun t _ => os_pol x oSt fS g (os_act alg.robots hk t)
              (os_act alg.robots hk (t + 1)) (os_run alg (w.start alg.robots) x oSt fS g hk t)
            start := rfl
            step_active := fun t j hj => ?_
            step_idle := fun t j hj => ?_
            sched := ?_ }, rfl⟩
  · have hj' : j = os_act alg.robots hk t := Set.mem_singleton_iff.mp hj
    rw [hm, hj']
    exact os_new_self alg _ _ _
  · have hj' : j ≠ os_act alg.robots hk t := fun h => hj (Set.mem_singleton_iff.mpr h)
    exact os_new_other alg _ _ _ j hj'
  · rw [hs, ho]
    exact ⟨hseq, hrr⟩

def os_Inv {n k : ℕ} (x : ZMod n) (tw : Bool) (c : Fin k → ZMod n) (a : Fin k) : Prop :=
  (∀ j, c j = x - 1 ∨ c j = x ∨ c j = x + 1) ∧ (∃ j, c j = x - 1) ∧ (∃ j, c j = x + 1) ∧
    (tw = true → (∃ j, c j = x) ∨ ∃ j, j ≠ a ∧ c j = c a)

theorem os_step {n : ℕ} (alg : RingProgram) (x : ZMod n) (h1 : (1 : ZMod n) ≠ 0)
    (h2 : (2 : ZMod n) ≠ 0) (oSt fS g tw : Bool)
    (hE : alg.move n (cond oSt (os_E n) (os_E' n)) = .stay)
    (hSf : (sign fS : ZMod n) * (alg.move n (os_S n)).delta = 1)
    (hgap : (sign g : ZMod n) * (alg.move n (cond g (os_D n) (os_D' n))).delta =
      if tw then 1 else 0)
    (c : Fin alg.robots → ZMod n) (a b : Fin alg.robots) (hab : a ≠ b) (hI : os_Inv x tw c a) :
    os_Inv x tw (os_new alg c (os_pol x oSt fS g a b c) a) b := by
  unfold os_Inv at hI ⊢
  obtain ⟨hall, ⟨jl, hjl⟩, ⟨jr, hjr⟩, htw⟩ := hI
  have hxm : x - 1 ≠ x := fun h => h1 (by linear_combination -h)
  have hxp : x + 1 ≠ x := fun h => h1 (by linear_combination h)
  have hpm : x - 1 ≠ x + 1 := fun h => h2 (by linear_combination -h)
  have hc'o : ∀ j, j ≠ a → os_new alg c (os_pol x oSt fS g a b c) a j = c j :=
    fun j hj => os_new_other alg c _ a j hj
  have hc'a : os_new alg c (os_pol x oSt fS g a b c) a a =
      dest .none alg c (os_pol x oSt fS g a b c) a := os_new_self alg c _ a
  by_cases hx : ∃ j, c j = x
  · have occ3 := os_occ_three hall ⟨jl, hjl⟩ hx ⟨jr, hjr⟩
    rcases hall a with ha | ha | ha
    · have hp : os_pol x oSt fS g a b c = oSt := by
        unfold os_pol
        rw [ite_eq_right (by rw [ha]; exact hxm), ite_eq_left hx, ite_eq_left ha]
      have hd : os_new alg c (os_pol x oSt fS g a b c) a a = c a := by
        rw [hc'a, hp]
        unfold dest
        rw [ha, os_vIn occ3 oSt, hE, show (Move.stay.delta : ZMod n) = 0 from rfl, mul_zero,
          add_zero]
      have hcc : os_new alg c (os_pol x oSt fS g a b c) a = c := funext fun j => by
        by_cases h : j = a
        · rw [h, hd]
        · exact hc'o j h
      rw [hcc]
      exact ⟨hall, ⟨jl, hjl⟩, ⟨jr, hjr⟩, fun _ => Or.inl hx⟩
    · have hp : os_pol x oSt fS g a b c = if c b = x + 1 then fS else !fS := by
        unfold os_pol
        rw [ite_eq_left ha]
      have hd : os_new alg c (os_pol x oSt fS g a b c) a a =
          if c b = x + 1 then x + 1 else x - 1 := by
        rw [hc'a, hp]
        unfold dest
        rw [ha, os_vS occ3]
        split_ifs
        · rw [hSf]
        · rw [sign_not, neg_mul, hSf]; ring
      refine ⟨fun j => ?_, ⟨jl, ?_⟩, ⟨jr, ?_⟩, fun _ => ?_⟩
      · by_cases h : j = a
        · rw [h, hd]
          split_ifs
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
        · rw [hc'o j h]; exact hall j
      · rw [hc'o jl (fun h => hxm (by rw [← hjl, h, ha]))]; exact hjl
      · rw [hc'o jr (fun h => hxp (by rw [← hjr, h, ha]))]; exact hjr
      · by_cases hx' : ∃ j, j ≠ a ∧ c j = x
        · obtain ⟨j, hja, hj⟩ := hx'
          exact Or.inl ⟨j, by rw [hc'o j hja]; exact hj⟩
        · right
          refine ⟨a, hab, ?_⟩
          rw [hd, hc'o b (Ne.symm hab)]
          have hbx : c b ≠ x := fun h => hx' ⟨b, Ne.symm hab, h⟩
          rcases hall b with hb | hb | hb
          · rw [ite_eq_right (by rw [hb]; exact hpm), hb]
          · exact absurd hb hbx
          · rw [ite_eq_left hb, hb]
    · have hp : os_pol x oSt fS g a b c = !oSt := by
        unfold os_pol
        rw [ite_eq_right (by rw [ha]; exact hxp), ite_eq_left hx,
          ite_eq_right (by rw [ha]; exact Ne.symm hpm)]
      have hd : os_new alg c (os_pol x oSt fS g a b c) a a = c a := by
        rw [hc'a, hp]
        unfold dest
        rw [ha, os_vIn' occ3 oSt, hE, show (Move.stay.delta : ZMod n) = 0 from rfl, mul_zero,
          add_zero]
      have hcc : os_new alg c (os_pol x oSt fS g a b c) a = c := funext fun j => by
        by_cases h : j = a
        · rw [h, hd]
        · exact hc'o j h
      rw [hcc]
      exact ⟨hall, ⟨jl, hjl⟩, ⟨jr, hjr⟩, fun _ => Or.inl hx⟩
  · have hall2 : ∀ j, c j = x - 1 ∨ c j = x + 1 := fun j => by
      rcases hall j with h | h | h
      · exact Or.inl h
      · exact (hx ⟨j, h⟩).elim
      · exact Or.inr h
    have occ2 := os_occ_gap hall2 ⟨jl, hjl⟩ ⟨jr, hjr⟩
    have hd : os_new alg c (os_pol x oSt fS g a b c) a a =
        c a + (if c a = x - 1 then 1 else -1) * (if tw then 1 else 0) := by
      rw [hc'a]
      rcases hall2 a with ha | ha
      · have hp : os_pol x oSt fS g a b c = g := by
          unfold os_pol
          rw [ite_eq_right (by rw [ha]; exact hxm), ite_eq_right hx, ite_eq_left ha]
        rw [hp]
        unfold dest
        rw [ha, os_vD occ2 g, hgap, ite_eq_left rfl, one_mul]
      · have hp : os_pol x oSt fS g a b c = !g := by
          unfold os_pol
          rw [ite_eq_right (by rw [ha]; exact hxp), ite_eq_right hx,
            ite_eq_right (by rw [ha]; exact Ne.symm hpm)]
        rw [hp]
        unfold dest
        rw [ha, os_vD' occ2 g, sign_not, neg_mul, hgap, ite_eq_right (Ne.symm hpm)]
        ring
    cases tw
    · have hcc : os_new alg c (os_pol x oSt fS g a b c) a = c := funext fun j => by
        by_cases h : j = a
        · rw [h, hd]; simp
        · exact hc'o j h
      rw [hcc]
      exact ⟨hall, ⟨jl, hjl⟩, ⟨jr, hjr⟩, fun h => absurd h (by decide)⟩
    · obtain ⟨p, hpa, hp⟩ : ∃ p, p ≠ a ∧ c p = c a := (htw rfl).resolve_left hx
      have hca : os_new alg c (os_pol x oSt fS g a b c) a a = x := by
        rw [hd]
        rcases hall2 a with ha | ha
        · rw [ha, ite_eq_left rfl, ite_eq_left rfl]; ring
        · rw [ha, ite_eq_right (Ne.symm hpm), ite_eq_left rfl]; ring
      refine ⟨fun j => ?_, ?_, ?_, fun _ => Or.inl ⟨a, hca⟩⟩
      · by_cases h : j = a
        · rw [h, hca]; exact Or.inr (Or.inl rfl)
        · rw [hc'o j h]; exact hall j
      · rcases hall2 a with ha | ha
        · exact ⟨p, by rw [hc'o p hpa, hp, ha]⟩
        · exact ⟨jl, by rw [hc'o jl (fun h => hpm (by rw [← hjl, h, ha])), hjl]⟩
      · rcases hall2 a with ha | ha
        · exact ⟨jr, by rw [hc'o jr (fun h => hpm (by rw [← ha, ← h, hjr])), hjr]⟩
        · exact ⟨p, by rw [hc'o p hpa, hp, ha]⟩

theorem os_mod_succ (k t : ℕ) (hk : 0 < k) :
    (t + 1) % k = if t % k + 1 < k then t % k + 1 else 0 :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.mod_succ_eq_ite k t hk

theorem os_ab (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (x : ZMod w.n)
    (hall : ∀ j, w.start alg.robots j = x - 1 ∨ w.start alg.robots j = x ∨
      w.start alg.robots j = x + 1)
    (j1 j0 j2 : Fin alg.robots) (hj1 : w.start alg.robots j1 = x - 1)
    (hj0 : w.start alg.robots j0 = x) (hj2 : w.start alg.robots j2 = x + 1)
    (h1 : (1 : ZMod w.n) ≠ 0) (h2 : (2 : ZMod w.n) ≠ 0) (oSt fS g tw : Bool)
    (hE : alg.move w.n (cond oSt (os_E w.n) (os_E' w.n)) = .stay)
    (hSf : (sign fS : ZMod w.n) * (alg.move w.n (os_S w.n)).delta = 1)
    (hgap : (sign g : ZMod w.n) * (alg.move w.n (cond g (os_D w.n) (os_D' w.n))).delta =
      if tw then 1 else 0) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  have hpm : x - 1 ≠ x + 1 := fun h => h2 (by linear_combination -h)
  have hk2 : 2 ≤ alg.robots := by
    have hne : j1 ≠ j2 := fun h => hpm (by rw [← hj1, ← hj2, h])
    by_contra hlt
    exact hne (Fin.ext (by have := j1.isLt; have := j2.isLt; omega))
  have hk0 : 0 < alg.robots := by omega
  have hnext : ∀ t, os_act alg.robots hk0 t ≠ os_act alg.robots hk0 (t + 1) := by
    intro t h
    have e : t % alg.robots = (t + 1) % alg.robots := congrArg Fin.val h
    rw [os_mod_succ _ t hk0] at e
    have hl := Nat.mod_lt t hk0
    split_ifs at e <;> omega
  have hInv : ∀ t, os_Inv x tw (os_run alg (w.start alg.robots) x oSt fS g hk0 t)
      (os_act alg.robots hk0 t) := by
    intro t
    induction t with
    | zero =>
      exact ⟨hall, ⟨j1, hj1⟩, ⟨j2, hj2⟩, fun _ => Or.inl ⟨j0, hj0⟩⟩
    | succ t ih =>
      exact os_step alg x h1 h2 oSt fS g tw hE hSf hgap _ _ _ (hnext t) ih
  obtain ⟨e, he⟩ := os_execution axes hm hs ho alg w x oSt fS g hk0
  refine ⟨e, ?_⟩
  rw [he]
  refine not_gathers_of_forall fun t hg => ?_
  obtain ⟨-, ⟨a, ha⟩, ⟨b, hb⟩, -⟩ := hInv t
  exact hpm (ha.symm.trans ((hg a b).trans hb))

theorem os_no_inward_delta {n : ℕ} (h1 : (1 : ZMod n) ≠ 0) (h2 : (2 : ZMod n) ≠ 0)
    (alg : RingProgram) (V V' : ZMod n → ℕ)
    (hf : alg.move n V ≠ .fwd) (hb : alg.move n V' ≠ .bwd) (o : Bool) :
    (sign o : ZMod n) * (alg.move n (cond o V V')).delta ≠ 1 := by
  have hn : (-1 : ZMod n) ≠ 1 := fun h => h2 (by linear_combination -h)
  cases o
  · change (-1 : ZMod n) * (alg.move n V').delta ≠ 1
    cases h : alg.move n V'
    · simpa [Move.delta] using (Ne.symm h1)
    · simpa [Move.delta] using hn
    · exact (hb h).elim
  · change (1 : ZMod n) * (alg.move n V).delta ≠ 1
    cases h : alg.move n V
    · simpa [Move.delta] using (Ne.symm h1)
    · exact (hf h).elim
    · simpa [Move.delta] using hn

theorem os_away_no_middle {n : ℕ} (alg : RingProgram)
    (h1 : (1 : ZMod n) ≠ 0) (h2 : (2 : ZMod n) ≠ 0)
    (hin : ¬ (alg.move n (os_E n) = .fwd ∨ alg.move n (os_E' n) = .bwd))
    (hD : alg.move n (os_D n) = .bwd) (hD' : alg.move n (os_D' n) = .fwd)
    (c : Fin alg.robots → ZMod n) (a : Fin alg.robots) (o : Bool) (x : ZMod n)
    (hsafe : ¬ Models.onTwoAdjacent c)
    (hall : ∀ j, c j = x - 1 ∨ c j = x ∨ c j = x + 1)
    (ha : c a = x - 1 ∨ c a = x + 1) :
    dest .none alg c o a ≠ x := by
  have hl : ∃ j, c j = x - 1 := by
    by_contra h
    apply hsafe
    refine ⟨x, fun j => ?_⟩
    rcases hall j with hj | hj | hj
    · exact (h ⟨j, hj⟩).elim
    · exact Or.inl hj
    · exact Or.inr hj
  have hr : ∃ j, c j = x + 1 := by
    by_contra h
    apply hsafe
    refine ⟨x - 1, fun j => ?_⟩
    rcases hall j with hj | hj | hj
    · exact Or.inl hj
    · exact Or.inr (by linear_combination hj)
    · exact (h ⟨j, hj⟩).elim
  obtain ⟨V, V', hf, hb, hvL, hvR⟩ :
      ∃ V V' : ZMod n → ℕ, alg.move n V ≠ .fwd ∧ alg.move n V' ≠ .bwd ∧
        (∀ f : Bool, view .none c (x - 1) f = cond f V V') ∧
        (∀ f : Bool, view .none c (x + 1) (!f) = cond f V V') := by
    by_cases hx : ∃ j, c j = x
    · have hocc := os_occ_three hall hl hx hr
      exact ⟨os_E n, os_E' n, fun h => hin (Or.inl h), fun h => hin (Or.inr h),
        os_vIn hocc, os_vIn' hocc⟩
    · have hall2 : ∀ j, c j = x - 1 ∨ c j = x + 1 := fun j => by
        rcases hall j with h | h | h
        · exact Or.inl h
        · exact (hx ⟨j, h⟩).elim
        · exact Or.inr h
      have hocc := os_occ_gap hall2 hl hr
      exact ⟨os_D n, os_D' n, by rw [hD]; decide, by rw [hD']; decide,
        os_vD hocc, os_vD' hocc⟩
  intro h
  unfold dest at h
  rcases ha with ha | ha
  · rw [ha, hvL o] at h
    exact os_no_inward_delta h1 h2 alg V V' hf hb o (by linear_combination h)
  · have hv : view .none c (x + 1) o = cond (!o) V V' := by
      cases o
      · exact hvR true
      · exact hvR false
    rw [ha, hv] at h
    exact os_no_inward_delta h1 h2 alg V V' hf hb (!o) (by
      rw [sign_not, neg_mul]
      linear_combination -h)

theorem os_dest_steps {n : ℕ} (alg : RingProgram) (c : Fin alg.robots → ZMod n)
    (o : Bool) (a : Fin alg.robots) :
    dest .none alg c o a = c a ∨ dest .none alg c o a = c a + 1 ∨
      dest .none alg c o a = c a - 1 := by
  unfold dest
  generalize alg.move n (view .none c (c a) o) = m
  cases o <;> cases m <;> simp [sign, Move.delta, sub_eq_add_neg, neg_mul, mul_neg]

/-- A first entry into two adjacent nodes would require an endpoint to move into the middle. -/
theorem os_away_step {n : ℕ} (alg : RingProgram)
    (h1 : (1 : ZMod n) ≠ 0) (h2 : (2 : ZMod n) ≠ 0)
    (hin : ¬ (alg.move n (os_E n) = .fwd ∨ alg.move n (os_E' n) = .bwd))
    (hD : alg.move n (os_D n) = .bwd) (hD' : alg.move n (os_D' n) = .fwd)
    (c : Fin alg.robots → ZMod n) (o : Bool) (a : Fin alg.robots)
    (hsafe : ¬ Models.onTwoAdjacent c) :
    ¬ Models.onTwoAdjacent (os_new alg c o a) := by
  rintro ⟨y, hy⟩
  have hidle (j : Fin alg.robots) (hj : j ≠ a) : c j = y ∨ c j = y + 1 := by
    simpa only [os_new_other alg c o a j hj] using hy j
  have haout : ¬ (c a = y ∨ c a = y + 1) := by
    intro ha
    refine hsafe ⟨y, fun j => ?_⟩
    by_cases hj : j = a
    · simpa only [hj] using ha
    · exact hidle j hj
  have hnew := hy a
  rw [os_new_self] at hnew
  rcases os_dest_steps alg c o a with hd | hp | hm
  · rw [hd] at hnew
    exact haout hnew
  · rcases hnew with hy0 | hy1
    · have ha : c a = y - 1 := by linear_combination hy0 - hp
      have hall (j : Fin alg.robots) : c j = y - 1 ∨ c j = y ∨ c j = y + 1 := by
        by_cases hj : j = a
        · exact Or.inl (hj ▸ ha)
        · exact Or.inr (hidle j hj)
      exact os_away_no_middle alg h1 h2 hin hD hD' c a o y hsafe hall (Or.inl ha) hy0
    · exact haout (Or.inl (by linear_combination hy1 - hp))
  · rcases hnew with hy0 | hy1
    · exact haout (Or.inr (by linear_combination hy0 - hm))
    · have ha : c a = (y + 1) + 1 := by linear_combination hy1 - hm
      have hall (j : Fin alg.robots) :
          c j = (y + 1) - 1 ∨ c j = y + 1 ∨ c j = (y + 1) + 1 := by
        by_cases hj : j = a
        · exact Or.inr (Or.inr (hj ▸ ha))
        · rcases hidle j hj with h | h
          · exact Or.inl (by linear_combination h)
          · exact Or.inr (Or.inl h)
      exact os_away_no_middle alg h1 h2 hin hD hD' c a o (y + 1) hsafe hall (Or.inr ha) hy1

theorem os_away (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (hc : Models.onThreeConsecutive (w.start alg.robots))
    (h1 : (1 : ZMod w.n) ≠ 0) (h2 : (2 : ZMod w.n) ≠ 0)
    (hin : ¬ (alg.move w.n (os_E w.n) = .fwd ∨ alg.move w.n (os_E' w.n) = .bwd))
    (hD : alg.move w.n (os_D w.n) = .bwd) (hD' : alg.move w.n (os_D' w.n) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨x, -, ⟨j1, hj1⟩, ⟨j0, hj0⟩, ⟨j2, hj2⟩⟩ := hc
  have hxm : x - 1 ≠ x := fun h => h1 (by linear_combination -h)
  have hxp : x + 1 ≠ x := fun h => h1 (by linear_combination h)
  have hpm : x - 1 ≠ x + 1 := fun h => h2 (by linear_combination -h)
  have hsafe0 : ¬ Models.onTwoAdjacent (w.start alg.robots) := by
    rintro ⟨y, hy⟩
    have hl := hy j1
    have hx := hy j0
    have hr := hy j2
    rw [hj1] at hl
    rw [hj0] at hx
    rw [hj2] at hr
    rcases hl with hl | hl <;> rcases hx with hx | hx <;> rcases hr with hr | hr <;>
      first
      | exact hxm (hl.trans hx.symm)
      | exact hxp (hr.trans hx.symm)
      | exact hpm (hl.trans hr.symm)
  have hk : 0 < alg.robots := by have := j0.isLt; omega
  have hsafe : ∀ t, ¬ Models.onTwoAdjacent
      (os_run alg (w.start alg.robots) x false false false hk t) := by
    intro t
    induction t with
    | zero => exact hsafe0
    | succ t ih => exact os_away_step alg h1 h2 hin hD hD' _ _ _ ih
  obtain ⟨e, he⟩ := os_execution axes hm hs ho alg w x false false false hk
  refine ⟨e, ?_⟩
  rw [he]
  refine not_gathers_of_forall fun t hg => hsafe t ?_
  exact ⟨os_run alg (w.start alg.robots) x false false false hk t j0,
    fun j => Or.inl (hg j j0)⟩

/-- **Three consecutive occupied nodes, case `OutStay`** ([Navarra2025Oblivious] Theorem III.2 ii)). -/
theorem threeConsecutive_outStay (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : 5 ≤ w.n) (hc : Models.onThreeConsecutive (w.start alg.robots))
    (hin : ¬ (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd))
    (hst : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .stay))
    (hS : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) ≠ .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  have h1 : (1 : ZMod w.n) ≠ 0 := by
    letI : Fact (1 < w.n) := ⟨by omega⟩
    exact one_ne_zero
  have h2 : (2 : ZMod w.n) ≠ 0 := two_ne_zero_of_three_le (by omega)
  by_cases hc3 : alg.move w.n (os_D w.n) = .bwd ∧ alg.move w.n (os_D' w.n) = .fwd
  · exact os_away axes hm hs ho alg w hc h1 h2 hin hc3.1 hc3.2
  · obtain ⟨x, hall, ⟨j1, hj1⟩, ⟨j0, hj0⟩, ⟨j2, hj2⟩⟩ := hc
    obtain ⟨oSt, hE⟩ : ∃ o : Bool, alg.move w.n (cond o (os_E w.n) (os_E' w.n)) = .stay := by
      rcases hst with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    obtain ⟨fS, hSf⟩ : ∃ f : Bool, (sign f : ZMod w.n) * (alg.move w.n (os_S w.n)).delta = 1 := by
      cases h : alg.move w.n (os_S w.n)
      · exact (hS h).elim
      · exact ⟨true, by simp [sign, Move.delta]⟩
      · exact ⟨false, by simp [sign, Move.delta]⟩
    obtain ⟨g, tw, hgap⟩ : ∃ g tw : Bool,
        (sign g : ZMod w.n) * (alg.move w.n (cond g (os_D w.n) (os_D' w.n))).delta =
          if tw then 1 else 0 := by
      by_cases a1 : alg.move w.n (os_D w.n) = .stay
      · exact ⟨true, false, by
          show (sign true : ZMod w.n) * (alg.move w.n (os_D w.n)).delta = _
          rw [a1]; simp [Move.delta]⟩
      by_cases a2 : alg.move w.n (os_D' w.n) = .stay
      · exact ⟨false, false, by
          show (sign false : ZMod w.n) * (alg.move w.n (os_D' w.n)).delta = _
          rw [a2]; simp [Move.delta]⟩
      by_cases a3 : alg.move w.n (os_D w.n) = .fwd
      · exact ⟨true, true, by
          show (sign true : ZMod w.n) * (alg.move w.n (os_D w.n)).delta = _
          rw [a3]; simp [sign, Move.delta]⟩
      by_cases a4 : alg.move w.n (os_D' w.n) = .bwd
      · exact ⟨false, true, by
          show (sign false : ZMod w.n) * (alg.move w.n (os_D' w.n)).delta = _
          rw [a4]; simp [sign, Move.delta]⟩
      exfalso
      apply hc3
      constructor
      · cases h : alg.move w.n (os_D w.n)
        exacts [(a1 h).elim, (a3 h).elim, rfl]
      · cases h : alg.move w.n (os_D' w.n)
        exacts [(a2 h).elim, rfl, (a4 h).elim]
    exact os_ab axes hm hs ho alg w x hall j1 j0 j2 hj1 hj0 hj2 h1 h2 oSt fS g tw hE hSf hgap

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
