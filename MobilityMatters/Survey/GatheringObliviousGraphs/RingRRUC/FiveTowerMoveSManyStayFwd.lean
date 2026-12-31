module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers11
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FweExecCommon

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 moves, a pair robot may stay: case ManyStayFwd

Piece of hub task 1402 (`RingRRUC.fiveTower_moveS`, [Navarra2025Oblivious] Theorem III.3, p.5).
Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`, at
least one on `1` and on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run, chosen by the adversary; orientation free per activation).  Views (frame `z`,
node `p + sign o * z`): `V1 = {0,1,3}`, `V2 = {0,2,4}` (pair robots), `V3 = {0,2,3}` (robot on `3`).
Here `V3` moves (the adversary picks the side) and a pair robot can be made to stay (`hS`).

Case: two or more robots on `3`; four occupied nodes: hole-behind-at-1 view `F1` stays, hole-behind-at-2 view `F2` moves forward (away from the hole).
After the first robot on `3` moves (to `4`, say), the occupied nodes are three consecutive nodes
`4, 0, 1` (one robot on `3`: centre view `S = {-1,0,1}` on `0`, end views `E = {0,1,2}` /
`E' = {0,-1,-2}` on `4` and `1`) or four nodes with hole `2` (two or more on `3`: every robot
sees the hole behind it at distance one, `F1`, or two, `F2`, in a suitable frame).
WARNING: the sibling from-start theorems (`threeConsecutive_never`, `fiveFour_never`) cannot be
chained after a prefix, because the round-robin order is fixed from round 0: build the
adversary directly (closed-form positions plus an invariant, as in `RingRRUC/FullTower.lean`,
`RingRRUC/FiveTowerToggle.lean`), or prove a continuation lemma here.  Helpers proved in
`RingRRUC/FiveTowerMoveS.lean` (`mvs_view`, `mvs_stay_of`, `mvsSched_allows`, `mvs_oneMove`,
`mvs_to4`) show the pattern; copy what you need (do not import that file: it imports this one).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
/-! Proof (hub task 1430).  The adversary uses the identity round-robin order and keeps the
invariant `msf_inv`: either a **tower state** (occupied nodes `T, T+2, T+3`, at least two robots
on `T` and on one of `T+2, T+3`), or a **four-node state** (hole `h`, nodes `h + σ m`, at least two
robots on `h + 4σ`, and every robot on `h + 3σ` is activated before every robot on `h + 2σ`).
In a tower state the pair robots stay (`hS`); the first tower robot steps (`h3`) to the side whose
far pair node holds two robots.  In a four-node state the robots next to the hole stay (`hF1`), a
robot on `h + 3σ` moves to `h + 2σ` (`hF2`), and by the round-robin order no robot on `h + 2σ` is
activated before `h + 3σ` empties; then the tower is `h + 4σ`.  At least three nodes stay
occupied, so the run never gathers.  Any team, PROVED. -/

/-- One activation of robot `r` with orientation `o` (no multiplicity detection). -/
def msf_step (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n) (r : Fin alg.robots)
    (o : Bool) : Fin alg.robots → ZMod n :=
  Function.update c r (dest .none alg c o r)

/-- An invariant kept round by round under the round robin of `π` gives an execution. -/
theorem msf_exec (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (hk : 0 < alg.robots)
    (π : Equiv.Perm (Fin alg.robots))
    (Inv : ℕ → (Fin alg.robots → ZMod w.n) → Prop) (h0 : Inv 0 (w.start alg.robots))
    (hstep : ∀ t c, Inv t c →
      ∃ o, Inv (t + 1) (msf_step alg c (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩) o))
    (hng : ∀ t c, Inv t c → ¬ Gathered c) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos :=
  fec_exec axes hm hs ho alg w hk π Inv h0 hstep hng

/-- If robot `r` at node `c r`, with orientation `o` and no multiplicity detection, has `alg.move n (view .none c (c r) o) = .stay`, then the activation `msf_step alg c r o` leaves the whole configuration `c` unchanged: the destination is `c r + sign o * 0 = c r`. -/
theorem msf_step_stay (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n)
    (r : Fin alg.robots) (o : Bool) (h : alg.move n (view .none c (c r) o) = .stay) :
    msf_step alg c r o = c := by
  unfold msf_step dest
  rw [h]
  show Function.update c r (c r + sign o * 0) = c
  rw [mul_zero, add_zero, Function.update_eq_self]

/-- Two different robots on `x`. -/
def msf_two {k n : ℕ} (c : Fin k → ZMod n) (x : ZMod n) : Prop :=
  ∃ i j, i ≠ j ∧ c i = x ∧ c j = x

/-- If `h : msf_two c x` gives two distinct robots on `x`, and the updated robot `r` is not currently on `x` (`hr : c r ≠ x`), then updating `r` to any node `y` preserves `msf_two (Function.update c r y) x`, since the two witnesses are different from `r` and keep their nodes. -/
theorem msf_two_upd {k n : ℕ} {c : Fin k → ZMod n} {x : ZMod n} (h : msf_two c x) (r : Fin k)
    (hr : c r ≠ x) (y : ZMod n) : msf_two (Function.update c r y) x := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  have hir : i ≠ r := fun e => hr (e ▸ hi)
  have hjr : j ≠ r := fun e => hr (e ▸ hj)
  exact ⟨i, j, hij, by rw [Function.update_of_ne hir, hi], by rw [Function.update_of_ne hjr, hj]⟩

/-! ### Rounds of the identity order -/

/-- For `1 < k`, the residue of `t + 1` modulo `k` either advances without wrapping, `(t + 1) % k = t % k + 1` with `t % k + 1 < k`, or wraps, `(t + 1) % k = 0` with `t % k + 1 = k`. -/
theorem msf_succ_mod {k : ℕ} (hk : 1 < k) (t : ℕ) :
    ((t + 1) % k = t % k + 1 ∧ t % k + 1 < k) ∨ ((t + 1) % k = 0 ∧ t % k + 1 = k) := by
  have hlt := Nat.mod_lt t (by omega : 0 < k)
  rw [Nat.add_mod, Nat.mod_eq_of_lt hk]
  by_cases h : t % k + 1 < k
  · exact Or.inl ⟨Nat.mod_eq_of_lt h, h⟩
  · have e : t % k + 1 = k := by omega
    exact Or.inr ⟨by rw [e, Nat.mod_self], e⟩

/-- The number of activations before robot `j` is activated, at time `t` (identity order). -/
def msf_key (k t j : ℕ) : ℕ := if t % k ≤ j then j - t % k else j + k - t % k

/-- For `0 < k` and `hj : j < k`, the cyclic distance `msf_key k t j` from `t % k` to `j` is itself a valid index below `k`. -/
theorem msf_key_lt {k t j : ℕ} (hk : 0 < k) (hj : j < k) : msf_key k t j < k := by
  have := Nat.mod_lt t hk
  unfold msf_key; split_ifs <;> omega

/-- The robot activated at time `t`, namely index `t % k`, has cyclic distance `0` from itself: `msf_key k t (t % k) = 0`. -/
theorem msf_key_self (k t : ℕ) : msf_key k t (t % k) = 0 := by
  unfold msf_key; simp

/-- For `1 < k`, the robot activated at time `t`, namely index `t % k`, is the last one to be activated in the next cycle: `msf_key k (t + 1) (t % k) = k - 1`. -/
theorem msf_key_succ_self {k : ℕ} (hk : 1 < k) (t : ℕ) : msf_key k (t + 1) (t % k) = k - 1 := by
  unfold msf_key
  rcases msf_succ_mod hk t with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> split_ifs <;> omega

/-- For `1 < k`, `hj : j < k` and `hne : j ≠ t % k`, every other robot's cyclic distance decreases by one from time `t` to `t + 1`: `msf_key k (t + 1) j + 1 = msf_key k t j`. -/
theorem msf_key_succ {k t j : ℕ} (hk : 1 < k) (hj : j < k) (hne : j ≠ t % k) :
    msf_key k (t + 1) j + 1 = msf_key k t j := by
  unfold msf_key
  rcases msf_succ_mod hk t with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> split_ifs <;> omega

/-! ### Facts on the 5-ring -/

/-- On the 5-ring, for any orientation `o`, base node `T` and offset `z`, the node `T + sign o * z` is one of the tower nodes `T`, `T + 2` or `T + 3` exactly when `z = 0`, `z = 2` or `z = 3`. -/
theorem msf_dV3 : ∀ (o : Bool) (T z : ZMod 5),
    (T + sign o * z = T ∨ T + sign o * z = T + 2 ∨ T + sign o * z = T + 3) ↔
      (z = 0 ∨ z = 2 ∨ z = 3) := by decide

/-- On the 5-ring, the four membership tests for a node at base `T + 2` or `T + 3`, in orientations `true` and `false`: being one of `T`, `T + 2` or `T + 3` is equivalent, respectively, to `z ∈ {0, 1, 3}` for `T + 2` with `true`, `z ∈ {0, 2, 4}` for `T + 2` with `false`, `z ∈ {0, 1, 3}` for `T + 3` with `false`, and `z ∈ {0, 2, 4}` for `T + 3` with `true`. -/
theorem msf_dP : ∀ T z : ZMod 5,
    ((T + 2 + sign true * z = T ∨ T + 2 + sign true * z = T + 2 ∨ T + 2 + sign true * z = T + 3) ↔
      (z = 0 ∨ z = 1 ∨ z = 3)) ∧
    ((T + 2 + sign false * z = T ∨ T + 2 + sign false * z = T + 2 ∨
        T + 2 + sign false * z = T + 3) ↔ (z = 0 ∨ z = 2 ∨ z = 4)) ∧
    ((T + 3 + sign false * z = T ∨ T + 3 + sign false * z = T + 2 ∨
        T + 3 + sign false * z = T + 3) ↔ (z = 0 ∨ z = 1 ∨ z = 3)) ∧
    ((T + 3 + sign true * z = T ∨ T + 3 + sign true * z = T + 2 ∨ T + 3 + sign true * z = T + 3) ↔
      (z = 0 ∨ z = 2 ∨ z = 4)) := by decide

/-- On the 5-ring, for any orientation `o`, hole `h` and offset `z`: `h + sign o * 1 + sign o * z ≠ h` exactly when `z ≠ -1`; `h + sign o * 4 + sign (!o) * z ≠ h` exactly when `z ≠ -1`; and `h + sign o * 3 + sign (!o) * z ≠ h` exactly when `z ≠ -2`. -/
theorem msf_dF : ∀ (o : Bool) (h z : ZMod 5),
    (h + sign o * 1 + sign o * z ≠ h ↔ ¬ z = -1) ∧
    (h + sign o * 4 + sign (!o) * z ≠ h ↔ ¬ z = -1) ∧
    (h + sign o * 3 + sign (!o) * z ≠ h ↔ ¬ z = -2) := by decide

/-- On the 5-ring, moving three steps in orientation `o` and then one step in the opposite orientation `!o` lands where moving two steps in orientation `o` lands: `h + sign o * 3 + sign (!o) * 1 = h + sign o * 2`. -/
theorem msf_dmv : ∀ (o : Bool) (h : ZMod 5), h + sign o * 3 + sign (!o) * 1 = h + sign o * 2 := by
  decide

theorem msf_dpos : ∀ (o : Bool) (h y : ZMod 5), y ≠ h →
    y = h + sign o * 1 ∨ y = h + sign o * 2 ∨ y = h + sign o * 3 ∨ y = h + sign o * 4 := by decide

theorem msf_dne : ∀ (o : Bool) (h : ZMod 5),
    h + sign o * 1 ≠ h ∧ h + sign o * 2 ≠ h ∧ h + sign o * 3 ≠ h ∧ h + sign o * 4 ≠ h ∧
    h + sign o * 1 ≠ h + sign o * 2 ∧ h + sign o * 1 ≠ h + sign o * 3 ∧
    h + sign o * 4 ≠ h + sign o * 2 ∧ h + sign o * 4 ≠ h + sign o * 3 ∧
    h + sign o * 2 ≠ h + sign o * 3 := by decide

theorem msf_dFT : ∀ (o : Bool) (h z : ZMod 5),
    ((z = h + sign o * 2 ∨ (z ≠ h ∧ z ≠ h + sign o * 3)) ↔
      (z = h + sign o * 4 ∨ z = h + sign o * 4 + 2 ∨ z = h + sign o * 4 + 3)) ∧
    (h + sign o * 2 = h + sign o * 4 + 2 ∨ h + sign o * 2 = h + sign o * 4 + 3) := by decide

theorem msf_dTF : ∀ T : ZMod 5,
    (T + 4 + sign true * 1 = T ∧ T + 4 + sign true * 2 = T + 1 ∧ T + 4 + sign true * 3 = T + 2 ∧
      T + 4 + sign true * 4 = T + 3 ∧
      ∀ z : ZMod 5, (z = T + 1 ∨ (z = T ∨ z = T + 2 ∨ z = T + 3)) ↔ z ≠ T + 4) ∧
    (T + 1 + sign false * 1 = T ∧ T + 1 + sign false * 2 = T - 1 ∧
      T + 1 + sign false * 3 = T + 3 ∧ T + 1 + sign false * 4 = T + 2 ∧
      ∀ z : ZMod 5, (z = T - 1 ∨ (z = T ∨ z = T + 2 ∨ z = T + 3)) ↔ z ≠ T + 1) ∧
    T + 2 ≠ T ∧ T + 3 ≠ T ∧ T + 2 ≠ T + 3 ∧
    ¬ (T + 1 = T ∨ T + 1 = T + 2 ∨ T + 1 = T + 3) ∧
    ¬ (T - 1 = T ∨ T - 1 = T + 2 ∨ T - 1 = T + 3) := by decide

theorem msf_F1 : (fun z : ZMod 5 => if ¬ z = -1 then 1 else 0) = fun z => if z = -1 then 0 else 1 := by
  funext z; by_cases hz : z = -1 <;> simp [hz]

theorem msf_F2 : (fun z : ZMod 5 => if ¬ z = -2 then 1 else 0) = fun z => if z = -2 then 0 else 1 := by
  funext z; by_cases hz : z = -2 <;> simp [hz]

/-! ### The invariant -/

/-- The adversary's invariant at time `t`: a tower state or a four-node state. -/
def msf_inv (k t : ℕ) (c : Fin k → ZMod 5) : Prop :=
  (∃ T : ZMod 5, (∀ y, (∃ l, c l = y) ↔ (y = T ∨ y = T + 2 ∨ y = T + 3)) ∧ msf_two c T ∧
      (msf_two c (T + 2) ∨ msf_two c (T + 3))) ∨
  (∃ (h : ZMod 5) (o : Bool), (∀ y, (∃ l, c l = y) ↔ y ≠ h) ∧ msf_two c (h + sign o * 4) ∧
      ∀ i j : Fin k, c i = h + sign o * 2 → c j = h + sign o * 3 →
        msf_key k t j.val < msf_key k t i.val)

theorem msf_ng {k t : ℕ} {c : Fin k → ZMod 5} (hc : msf_inv k t c) : ¬ Gathered c := by
  intro hg
  rcases hc with ⟨T, hocc, -, -⟩ | ⟨h, o, hocc, -, -⟩
  · obtain ⟨i, hi⟩ := (hocc T).2 (Or.inl rfl)
    obtain ⟨j, hj⟩ := (hocc (T + 2)).2 (Or.inr (Or.inl rfl))
    exact (msf_dTF T).2.2.1 (hj.symm.trans ((hg j i).trans hi))
  · obtain ⟨i, hi⟩ := (hocc (h + sign o * 1)).2 (msf_dne o h).1
    obtain ⟨j, hj⟩ := (hocc (h + sign o * 2)).2 (msf_dne o h).2.1
    exact (msf_dne o h).2.2.2.2.1 (hi.symm.trans ((hg i j).trans hj))

theorem msf_step_ok (alg : RingProgram) (hk : 1 < alg.robots)
    (h3 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
      alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay)
    (hF1 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (hF2 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .fwd)
    (t : ℕ) (c : Fin alg.robots → ZMod 5) (hc : msf_inv alg.robots t c) :
    ∃ o, msf_inv alg.robots (t + 1)
      (msf_step alg c (Equiv.refl _ ⟨t % alg.robots, Nat.mod_lt _ (by omega)⟩) o) := by
  have hk0 : 0 < alg.robots := by omega
  set r : Fin alg.robots := ⟨t % alg.robots, Nat.mod_lt _ hk0⟩ with hr
  show ∃ o, msf_inv alg.robots (t + 1) (msf_step alg c r o)
  have hkr : msf_key alg.robots t r.val = 0 := msf_key_self _ _
  have hkr' : msf_key alg.robots (t + 1) r.val = alg.robots - 1 := msf_key_succ_self hk t
  have hks : ∀ j : Fin alg.robots, j ≠ r →
      msf_key alg.robots (t + 1) j.val + 1 = msf_key alg.robots t j.val :=
    fun j hj => msf_key_succ hk j.isLt (fun e => hj (Fin.ext e))
  have hklt : ∀ j : Fin alg.robots, msf_key alg.robots t j.val < alg.robots :=
    fun j => msf_key_lt hk0 j.isLt
  rcases hc with ⟨T, hocc, h2T, hpair⟩ | ⟨h, o0, hocc, h4, hkey⟩
  · -- tower state
    have hTinv : msf_inv alg.robots (t + 1) c := Or.inl ⟨T, hocc, h2T, hpair⟩
    have hrp : c r = T ∨ c r = T + 2 ∨ c r = T + 3 := (hocc _).1 ⟨r, rfl⟩
    rcases hrp with hcr | hcr | hcr
    · -- a tower robot: it steps to the side of the far pair node with two robots
      have hV3 : ∀ o, view .none c (c r) o = fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0 :=
        fun o => view_eq_ite_of_iff c (c r) o _ (fun z => by rw [hocc, hcr]; exact msf_dV3 o T z)
      have hoth : ∀ z, (∃ l, l ≠ r ∧ c l = z) ↔ (z = T ∨ z = T + 2 ∨ z = T + 3) := by
        intro z
        constructor
        · rintro ⟨l, -, hl⟩; exact (hocc z).1 ⟨l, hl⟩
        · intro hz
          rcases hz with rfl | hz
          · obtain ⟨i, j, hij, hi, hj⟩ := h2T
            by_cases hir : i = r
            · exact ⟨j, fun e => hij (hir.trans e.symm), hj⟩
            · exact ⟨i, hir, hi⟩
          · obtain ⟨l, hl⟩ := (hocc z).2 (Or.inr hz)
            refine ⟨l, fun e => ?_, hl⟩
            rw [e, hcr] at hl
            rcases hz with rfl | rfl
            · exact (msf_dTF T).2.2.1 hl.symm
            · exact (msf_dTF T).2.2.2.1 hl.symm
      have hmove : ∀ y : ZMod 5, (y = T - 1 ∨ y = T + 1) →
          ∃ o, msf_step alg c r o = Function.update c r y := by
        intro y hy
        obtain ⟨o, ho⟩ := exists_orient_add_delta_eq _ h3 T y hy
        refine ⟨o, ?_⟩
        unfold msf_step dest
        rw [hV3 o, hcr, ho]
      have hfresh : ∀ y : ZMod 5, ¬ (y = T ∨ y = T + 2 ∨ y = T + 3) → ∀ i j : Fin alg.robots,
          Function.update c r y i = y → Function.update c r y j ≠ y →
          msf_key alg.robots (t + 1) j.val < msf_key alg.robots (t + 1) i.val := by
        intro y hy i j hi hj
        have hir : i = r := by
          by_contra hne
          rw [Function.update_of_ne hne] at hi
          exact hy ((hocc y).1 ⟨i, hi⟩)
        have hjr : j ≠ r := fun e => hj (by rw [e, Function.update_self])
        have := hks j hjr
        have := hklt j
        rw [hir, hkr']
        omega
      rcases hpair with h2 | h2
      · -- two robots on `T + 2`: step to `T - 1` (hole `T + 1`, frame `-1`)
        obtain ⟨o, ho⟩ := hmove (T - 1) (Or.inl rfl)
        obtain ⟨e1, e2, e3, e4, eocc⟩ := (msf_dTF T).2.1
        refine ⟨o, Or.inr ⟨T + 1, false, ?_, ?_, ?_⟩⟩
        · intro z; rw [ho, exists_update_eq_iff, hoth]; exact eocc z
        · rw [ho, e4]; exact msf_two_upd h2 r (by rw [hcr]; exact (msf_dTF T).2.2.1.symm) _
        · intro i j hi hj
          rw [ho] at hi hj
          rw [e2] at hi
          rw [e3] at hj
          refine hfresh (T - 1) (msf_dTF T).2.2.2.2.2.2 i j hi ?_
          rw [hj]; intro e
          exact (msf_dTF T).2.2.2.2.2.2 (Or.inr (Or.inr e.symm))
      · -- two robots on `T + 3`: step to `T + 1` (hole `T + 4`, frame `+1`)
        obtain ⟨o, ho⟩ := hmove (T + 1) (Or.inr rfl)
        obtain ⟨e1, e2, e3, e4, eocc⟩ := (msf_dTF T).1
        refine ⟨o, Or.inr ⟨T + 4, true, ?_, ?_, ?_⟩⟩
        · intro z; rw [ho, exists_update_eq_iff, hoth]; exact eocc z
        · rw [ho, e4]; exact msf_two_upd h2 r (by rw [hcr]; exact (msf_dTF T).2.2.2.1.symm) _
        · intro i j hi hj
          rw [ho] at hi hj
          rw [e2] at hi
          rw [e3] at hj
          refine hfresh (T + 1) (msf_dTF T).2.2.2.2.2.1 i j hi ?_
          rw [hj]; intro e
          exact (msf_dTF T).2.2.2.2.2.1 (Or.inr (Or.inl e.symm))
    · -- a pair robot on `T + 2` stays
      rcases hS with hV | hV
      · refine ⟨true, ?_⟩
        rw [msf_step_stay alg c r true (by
          rw [view_eq_ite_of_iff c (c r) true (fun z => z = 0 ∨ z = 1 ∨ z = 3)
            (fun z => by rw [hocc, hcr]; exact (msf_dP T z).1)]; exact hV)]
        exact hTinv
      · refine ⟨false, ?_⟩
        rw [msf_step_stay alg c r false (by
          rw [view_eq_ite_of_iff c (c r) false (fun z => z = 0 ∨ z = 2 ∨ z = 4)
            (fun z => by rw [hocc, hcr]; exact (msf_dP T z).2.1)]; exact hV)]
        exact hTinv
    · -- a pair robot on `T + 3` stays
      rcases hS with hV | hV
      · refine ⟨false, ?_⟩
        rw [msf_step_stay alg c r false (by
          rw [view_eq_ite_of_iff c (c r) false (fun z => z = 0 ∨ z = 1 ∨ z = 3)
            (fun z => by rw [hocc, hcr]; exact (msf_dP T z).2.2.1)]; exact hV)]
        exact hTinv
      · refine ⟨true, ?_⟩
        rw [msf_step_stay alg c r true (by
          rw [view_eq_ite_of_iff c (c r) true (fun z => z = 0 ∨ z = 2 ∨ z = 4)
            (fun z => by rw [hocc, hcr]; exact (msf_dP T z).2.2.2)]; exact hV)]
        exact hTinv
  · -- four-node state
    obtain ⟨n1, n2, n3, n4, n12, n13, n42, n43, n23⟩ := msf_dne o0 h
    have hrh : c r ≠ h := (hocc _).1 ⟨r, rfl⟩
    -- a robot next to the hole stays
    have hstay : ∀ o, alg.move 5 (view .none c (c r) o) = .stay →
        c r ≠ h + sign o0 * 2 → c r ≠ h + sign o0 * 3 →
        msf_inv alg.robots (t + 1) (msf_step alg c r o) := by
      intro o hmo h2 h3'
      rw [msf_step_stay alg c r o hmo]
      refine Or.inr ⟨h, o0, hocc, h4, fun i j hi hj => ?_⟩
      have hir : i ≠ r := fun e => h2 (e ▸ hi)
      have hjr : j ≠ r := fun e => h3' (e ▸ hj)
      have := hkey i j hi hj
      have := hks i hir
      have := hks j hjr
      omega
    rcases msf_dpos o0 h (c r) hrh with hcr | hcr | hcr | hcr
    · refine ⟨o0, hstay o0 ?_ (by rw [hcr]; exact n12) (by rw [hcr]; exact n13)⟩
      rw [view_eq_ite_of_iff c (c r) o0 (fun z => ¬ z = -1)
        (fun z => by rw [hocc, hcr]; exact (msf_dF o0 h z).1), msf_F1]
      exact hF1
    · exfalso
      obtain ⟨j, hj⟩ := (hocc (h + sign o0 * 3)).2 n3
      have := hkey r j hcr hj
      omega
    · -- a robot on `h + 3σ` moves to `h + 2σ`
      have hvw : view .none c (c r) (!o0) = fun z => if z = -2 then 0 else 1 := by
        rw [view_eq_ite_of_iff c (c r) (!o0) (fun z => ¬ z = -2)
          (fun z => by rw [hocc, hcr]; exact (msf_dF o0 h z).2.2), msf_F2]
      have hst : msf_step alg c r (!o0) = Function.update c r (h + sign o0 * 2) := by
        unfold msf_step dest
        rw [hvw, hF2, hcr]
        exact congrArg _ (msf_dmv o0 h)
      refine ⟨!o0, ?_⟩
      rw [hst]
      have hoth2 : ∃ l, l ≠ r ∧ c l = h + sign o0 * 2 := by
        obtain ⟨l, hl⟩ := (hocc _).2 n2
        exact ⟨l, fun e => n23 (by rw [← hl, e, hcr]), hl⟩
      have h4' : msf_two (Function.update c r (h + sign o0 * 2)) (h + sign o0 * 4) :=
        msf_two_upd h4 r (by rw [hcr]; exact n43.symm) _
      by_cases hmore : ∃ l, l ≠ r ∧ c l = h + sign o0 * 3
      · refine Or.inr ⟨h, o0, ?_, h4', ?_⟩
        · intro z
          rw [exists_update_eq_iff]
          constructor
          · rintro (rfl | ⟨l, -, hl⟩)
            · exact n2
            · exact (hocc z).1 ⟨l, hl⟩
          · intro hz
            by_cases hz3 : z = h + sign o0 * 3
            · subst hz3; exact Or.inr hmore
            · obtain ⟨l, hl⟩ := (hocc z).2 hz
              exact Or.inr ⟨l, fun e => hz3 (by rw [← hl, e, hcr]), hl⟩
        · intro i j hi hj
          have hjr : j ≠ r := fun e => n23 (by rw [← hj, e, Function.update_self])
          rw [Function.update_of_ne hjr] at hj
          have := hks j hjr
          have := hklt j
          by_cases hir : i = r
          · rw [hir, hkr']; omega
          · rw [Function.update_of_ne hir] at hi
            have := hkey i j hi hj
            have := hks i hir
            omega
      · -- `h + 3σ` empties: tower on `h + 4σ`
        have eocc := fun z => (msf_dFT o0 h z).1
        have epair := (msf_dFT o0 h 0).2
        have hoth : ∀ z, (∃ l, l ≠ r ∧ c l = z) ↔ (z ≠ h ∧ z ≠ h + sign o0 * 3) := by
          intro z
          constructor
          · rintro ⟨l, hlr, hl⟩
            exact ⟨(hocc z).1 ⟨l, hl⟩, fun e => hmore ⟨l, hlr, hl.trans e⟩⟩
          · rintro ⟨hz, hz3⟩
            obtain ⟨l, hl⟩ := (hocc z).2 hz
            exact ⟨l, fun e => hz3 (by rw [← hl, e, hcr]), hl⟩
        have hp2 : msf_two (Function.update c r (h + sign o0 * 2)) (h + sign o0 * 2) := by
          obtain ⟨l, hlr, hl⟩ := hoth2
          exact ⟨l, r, hlr, by rw [Function.update_of_ne hlr, hl], Function.update_self ..⟩
        refine Or.inl ⟨h + sign o0 * 4, fun z => ?_, h4', ?_⟩
        · rw [exists_update_eq_iff, hoth]; exact eocc z
        · rcases epair with e | e
          · exact Or.inl (e ▸ hp2)
          · exact Or.inr (e ▸ hp2)
    · refine ⟨!o0, hstay (!o0) ?_ (by rw [hcr]; exact n42) (by rw [hcr]; exact n43)⟩
      rw [view_eq_ite_of_iff c (c r) (!o0) (fun z => ¬ z = -1)
        (fun z => by rw [hocc, hcr]; exact (msf_dF o0 h z).2.1), msf_F1]
      exact hF1

/-- The start is a tower state on `3` (pair nodes `0 = 3 + 2`, `1 = 3 + 3`). -/
theorem msf_init {k : ℕ} (s : Fin k → ZMod 5)
    (hn : (∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3) ∧ (∃ i j, i ≠ j ∧ s i = 0 ∧ s j = 0) ∧
      (∃ j, s j = 1) ∧ (∃ j, s j = 3))
    (hc2 : ∃ i j, i ≠ j ∧ s i = 3 ∧ s j = 3) : msf_inv k 0 s := by
  have e2 : (3 : ZMod 5) + 2 = 0 := by decide
  have e3 : (3 : ZMod 5) + 3 = 1 := by decide
  obtain ⟨hall, h0, ⟨j1, hj1⟩, ⟨j3, hj3⟩⟩ := hn
  refine Or.inl ⟨3, fun y => ?_, hc2, Or.inl ?_⟩
  · rw [e2, e3]
    constructor
    · rintro ⟨l, rfl⟩
      rcases hall l with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · rintro (rfl | rfl | rfl)
      · exact ⟨j3, hj3⟩
      · obtain ⟨i, -, -, hi, -⟩ := h0; exact ⟨i, hi⟩
      · exact ⟨j1, hj1⟩
  · rw [e2]; exact h0


/-- **The 5-ring tower start, the robot on 3 moves, a pair robot may stay: ManyStayFwd**
([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTowerMoveS_manyStayFwd (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc2 : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hF1 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .stay)
    (hF2 : alg.move w.n (fun z => if z = -2 then 0 else 1) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨n, hn3, st⟩ := w
  change n = 5 at h5
  subst h5
  have hk : 1 < alg.robots := by
    obtain ⟨i, j, hij, -, -⟩ := hc2
    by_contra hlt
    exact hij (Fin.ext (by have := i.isLt; have := j.isLt; omega))
  exact msf_exec axes hm hs ho alg ⟨5, hn3, st⟩ (by omega) (Equiv.refl _) (msf_inv alg.robots)
    (msf_init _ hn hc2) (fun t c hc => msf_step_ok alg hk h3 hS hF1 hF2 t c hc)
    (fun _ _ hc => msf_ng hc)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
