module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TwoAdjacent
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveConverge
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.IfwExecCommon
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.IfwView

@[expose] public section

/-!
# The 5-ring with one hole, forced pair views: `E'` outward, the split view `W` stays

Navarra2025Oblivious, Corollary III.1 (pp. 5–6) → `fiveFour_eitoFr_wStay` → PROVED.
Piece of hub task #1421 (for #1395, #1374) under no multiplicity detection and round robin.

| Source | Lean | Status |
|---|---|---|
| Cor. III.1, 5-ring, one hole, `k ≥ 5`, case `S` stays, `V` forced, `E'` outward, `W` stays | `fiveFour_eitoFr_wStay` | PROVED |

The adversary (hole `y`, nodes `y+1..y+4` occupied) fixes the order
[the node-`y+1` robots but one][the node-`y+4` robots][the last node-`y+1` robot]
[the node-`y+3` robots][the node-`y+2` robots].  It uses only the four-node endpoint view
(`h0`), the three-node endpoint view (`h1`), the split views `V`, `V'` and `W`:

* phase 1 (the first cycle up to the last node-`y+1` robot): the node-`y+1` robots move inward
  to `y+2`, the node-`y+4` robots inward to `y+3`, and the last node-`y+1` robot (an endpoint
  of three consecutive nodes) moves out to the hole `y` (`ws_ph1`, closed form `wnd1`);
* phase 2 (for ever): the configuration is the split shape `{y, y+2, y+3}`; the robot on `y`
  sees `W` and stays, every robot of the pair moves to the other pair node.  Positions are in
  closed form (`wnd2`: the parity of the number of activations); the word of pair sides in the
  order changes twice (`3…3 2…2 2…2 3…3`), so both pair nodes stay occupied (`ws_cover`).

The robot on `y` and a robot of the pair never meet, so the run is never gathered.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The run: round robin in the order `π`, orientation `o t` for the robot of round `t`. -/
def ws_run (alg : RingProgram) (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    {n : ℕ} (c : Fin alg.robots → ZMod n) (o : ℕ → Bool) : ℕ → Fin alg.robots → ZMod n
  | 0 => c
  | t + 1 => Function.update (ws_run alg hk π c o t) (ta_act alg.robots hk π t)
      (dest .none alg (ws_run alg hk π c o t) (o t) (ta_act alg.robots hk π t))

/-- One round of `ws_run`: only the robot activated at round `t` is updated, to its destination under orientation `o t`. Holds by `rfl`. -/
private theorem ws_run_succ (alg : RingProgram) (hk : 0 < alg.robots)
    (π : Equiv.Perm (Fin alg.robots)) {n : ℕ} (c : Fin alg.robots → ZMod n) (o : ℕ → Bool)
    (t : ℕ) : ws_run alg hk π c o (t + 1) = Function.update (ws_run alg hk π c o t)
      (ta_act alg.robots hk π t)
      (dest .none alg (ws_run alg hk π c o t) (o t) (ta_act alg.robots hk π t)) := rfl

/-- Turns a never-gathered `ws_run` into an `Execution` of the model: for no multiplicity detection, a sequential scheduler and a round-robin order, if the run from the start configuration is never `Gathered`, there is an execution whose positions do not gather. The run supplies the positions, `cv_sched` the activations and `o t` the orientation of round `t`. -/
private theorem ws_exec (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) {n : ℕ} (hn : 3 ≤ n) (start : (k : ℕ) → Fin k → ZMod n)
    (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots)) (o : ℕ → Bool)
    (hng : ∀ t, ¬ Gathered (ws_run alg hk π (start alg.robots) o t)) :
    ∃ e : Execution axes ⟨n, hn, start⟩ alg, ¬ Gathers e.pos := by
  exact Shared.IfwExecCommon.exec_of_run axes hm hs ho alg hn start hk π o
    (ws_run alg hk π (start alg.robots) o) rfl (ws_run_succ alg hk π (start alg.robots) o) hng

/-- The view from `y + d` when the occupied offsets (from `y`) are those of `R`. -/
private theorem ws_view {k : ℕ} (y : ZMod 5) (off : Fin k → ZMod 5) (R : ZMod 5 → Prop)
    [DecidablePred R] (hocc : ∀ e, (∃ l, off l = e) ↔ R e) (d : ZMod 5) (o : Bool) :
    view .none (fun l => y + off l) (y + d) o = fun z => if R (d + sign o * z) then 1 else 0 :=
  Shared.IfwView.view_offsets_eq_ite y off R hocc d o

/-- The destination of a robot at offset `d`, from the occupied offsets and its known move. -/
private theorem ws_dest (alg : RingProgram) (y : ZMod 5) (off : Fin alg.robots → ZMod 5)
    (R : ZMod 5 → Prop) [DecidablePred R] (hocc : ∀ e, (∃ l, off l = e) ↔ R e)
    (a : Fin alg.robots) (d : ZMod 5) (had : off a = d) (o : Bool) (mv : Move)
    (V : ZMod 5 → ℕ) (hm : alg.move 5 V = mv)
    (hV : (fun z => if R (d + sign o * z) then 1 else 0) = V) :
    dest .none alg (fun l => y + off l) o a = y + (d + sign o * mv.delta) := by
  show y + off a + sign o * (alg.move 5 (view .none (fun l => y + off l) (y + off a) o)).delta = _
  rw [had, ws_view y off R hocc d o, hV, hm, add_assoc]

/-- The key of a robot (its block in the order), from its offset and whether it is the last
node-`1` robot. -/
def wkey (d : ZMod 5) (b : Bool) : ℕ :=
  if d = 1 then (if b then 2 else 0) else if d = 4 then 1 else if d = 3 then 3 else 4

/-- Phase 1 offsets, by key and whether the robot has moved. -/
def wnd1 : ℕ → Bool → ZMod 5
  | 0, false => 1
  | 0, true => 2
  | 1, false => 4
  | 1, true => 3
  | 2, false => 1
  | 2, true => 0
  | 3, _ => 3
  | _, _ => 2

/-- The pair node after `m` flips from `y+2`. -/
def wnode (m : ℕ) : ZMod 5 := if m % 2 = 0 then 2 else 3

/-- The parity offset of a key in phase 2. -/
def wbit (κ : ℕ) : ℕ := if κ = 0 ∨ κ = 3 then 1 else 0

/-- Phase 2 offsets, by key and number of activations. -/
def wnd2 (κ m : ℕ) : ZMod 5 := if κ = 2 then 0 else wnode (wbit κ + m)

/-- If two flip counts `m`, `m'` differ in parity, then every pair node `e` (`y+2` or `y+3`) is occupied by `wnode m` or by `wnode m'`. This keeps both pair nodes covered in phase 2. -/
private theorem ws_cover (m m' : ℕ) (h : m % 2 ≠ m' % 2) (e : ZMod 5) (he : e = 2 ∨ e = 3) :
    wnode m = e ∨ wnode m' = e := by
  unfold wnode
  rcases Nat.mod_two_eq_zero_or_one m with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one m' with h2 | h2
  · omega
  · rw [ite_eq_left h1, ite_eq_right (by omega)]
    rcases he with rfl | rfl <;> simp
  · rw [ite_eq_right (by omega), ite_eq_left h2]
    rcases he with rfl | rfl <;> simp
  · omega

/-- Core of the construction on the 5-ring with one hole `y` and all other nodes occupied, `k ≥ 5` robots. Given the forced moves `h0` (four-node endpoint view, forward), `h1` (three-node endpoint view, backward), `hV`, `hV'` (split views, forward and backward) and `hW` (split view `W`, stay), it returns a round-robin order `π` and orientations `o` such that the run from `c` is never `Gathered`. Phase 1 is the closed form `wnd1`, phase 2 is `wnd2`. -/
private theorem ws_core (alg : RingProgram) (hk : 5 ≤ alg.robots)
    (c : Fin alg.robots → ZMod 5) (y : ZMod 5) (hh : ∀ j, c j ≠ y)
    (hpop : ∀ x, x ≠ y → ∃ j, c j = x)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .fwd)
    (h1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd)
    (hV : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = -2 then 1 else 0) = .fwd)
    (hV' : alg.move 5 (fun z => if z = 0 ∨ z = -1 ∨ z = 2 then 1 else 0) = .bwd)
    (hW : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = -2 then 1 else 0) = .stay) :
    ∃ (hk0 : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots)) (o : ℕ → Bool),
      ∀ t, ¬ Gathered (ws_run alg hk0 π c o t) := by
  have hk0 : 0 < alg.robots := by omega
  have hk1 : 1 < alg.robots := by omega
  have hne (d : ZMod 5) (hd : d ≠ 0) : y + d ≠ y := fun h =>
    hd (add_left_cancel (h.trans (add_zero y).symm))
  have hoff (j : Fin alg.robots) (d : ZMod 5) (h : c j = y + d) : c j - y = d := by
    rw [h]; ring
  obtain ⟨i1, hi1⟩ := hpop (y + 1) (hne 1 (by decide))
  obtain ⟨j2, hj2⟩ := hpop (y + 2) (hne 2 (by decide))
  obtain ⟨j3, hj3⟩ := hpop (y + 3) (hne 3 (by decide))
  obtain ⟨j4, hj4⟩ := hpop (y + 4) (hne 4 (by decide))
  obtain ⟨key, hkey⟩ : ∃ key : Fin alg.robots → ℕ,
      ∀ j, key j = wkey (c j - y) (decide (j = i1)) := ⟨_, fun _ => rfl⟩
  obtain ⟨π, hord⟩ : ∃ π : Equiv.Perm (Fin alg.robots),
      ∀ i j, key i < key j → (π.symm i).val < (π.symm j).val := ⟨Tuple.sort key, cv_place_lt key⟩
  obtain ⟨P, hP⟩ : ∃ P : Fin alg.robots → ℕ, ∀ l, P l = (π.symm l).val := ⟨_, fun _ => rfl⟩
  have hord' : ∀ i j, key i < key j → P i < P j := fun i j h => by
    rw [hP, hP]; exact hord i j h
  have hPinj : ∀ l l', P l = P l' → l = l' := fun l l' h => by
    rw [hP, hP] at h
    exact π.symm.injective (Fin.ext h)
  have hPlt : ∀ l, P l < alg.robots := fun l => by rw [hP]; exact (π.symm l).isLt
  have hbase : ∀ l, c l = y + wnd1 (key l) false := by
    intro l
    have hd : c l - y ≠ 0 := sub_ne_zero.mpr (hh l)
    have hb : decide (l = i1) = true → c l - y = 1 := fun h => by
      rw [of_decide_eq_true h, hi1]; ring
    rw [hkey, (by decide : ∀ d : ZMod 5, d ≠ 0 → ∀ b : Bool, (b = true → d = 1) →
      wnd1 (wkey d b) false = d) _ hd _ hb]
    ring
  have hlt : ∀ l, key l < 5 := fun l => by
    rw [hkey]; exact (by decide : ∀ (d : ZMod 5) (b : Bool), wkey d b < 5) _ _
  have hk_i1 : key i1 = 2 := by
    rw [hkey, hoff i1 1 hi1, decide_eq_true rfl]; rfl
  have hk_j2 : key j2 = 4 := by
    rw [hkey, hoff j2 2 hj2]; exact (by decide : ∀ b, wkey 2 b = 4) _
  have hk_j3 : key j3 = 3 := by
    rw [hkey, hoff j3 3 hj3]; exact (by decide : ∀ b, wkey 3 b = 3) _
  have hk_j4 : key j4 = 1 := by
    rw [hkey, hoff j4 4 hj4]; exact (by decide : ∀ b, wkey 4 b = 1) _
  have huniq : ∀ l, key l = 2 → l = i1 := fun l hl => by
    rw [hkey] at hl
    exact of_decide_eq_true
      ((by decide : ∀ (d : ZMod 5) (b : Bool), wkey d b = 2 → b = true) _ _ hl)
  -- the end of phase 1
  obtain ⟨T, hTdef⟩ : ∃ T, T = P i1 + 1 := ⟨_, rfl⟩
  have hcut : ∀ l, P l < T ↔ key l ≤ 2 := by
    intro l
    constructor
    · intro h
      by_contra h'
      have := hord' i1 l (by rw [hk_i1]; omega)
      omega
    · intro h
      rcases (show key l < 2 ∨ key l = 2 by omega) with h' | h'
      · have := hord' l i1 (by rw [hk_i1]; exact h')
        omega
      · rw [huniq l h']
        omega
  have h13 := hord' i1 j3 (by rw [hk_i1, hk_j3]; omega)
  have h32 := hord' j3 j2 (by rw [hk_j3, hk_j2]; omega)
  have h41 := hord' j4 i1 (by rw [hk_j4, hk_i1]; omega)
  have hTk : T < alg.robots := by have := hPlt j3; omega
  obtain ⟨o, hodef⟩ : ∃ o : ℕ → Bool, ∀ t,
      o t = decide (T ≤ t ∨ key (ta_act alg.robots hk0 π t) ≠ 1) := ⟨_, fun _ => rfl⟩
  have hPact : ∀ t, P (ta_act alg.robots hk0 π t) = t % alg.robots := fun t => by
    rw [hP]; simp [ta_act]
  -- phase 1
  have hph1 : ∀ t, t ≤ T → ws_run alg hk0 π c o t =
      fun l => y + wnd1 (key l) (decide (P l < t)) := by
    intro t
    induction t with
    | zero =>
      intro _
      funext l
      show c l = _
      rw [decide_eq_false (Nat.not_lt_zero (P l))]
      exact hbase l
    | succ t ih =>
      intro ht
      have ht' : t < T := by omega
      have htK : t % alg.robots = t := Nat.mod_eq_of_lt (by omega)
      obtain ⟨a, ha⟩ : ∃ a, a = ta_act alg.robots hk0 π t := ⟨_, rfl⟩
      have hPa : P a = t := by rw [ha, hPact, htK]
      have hka : key a ≤ 2 := (hcut a).mp (by omega)
      have hmv : ∀ l, P l < t → key l ≤ key a := fun l hl => by
        by_contra h
        have := hord' a l (by omega)
        omega
      have hun : ∀ l, ¬ P l < t → key a ≤ key l := fun l hl => by
        by_contra h
        have := hord' l a (by omega)
        omega
      rw [ws_run_succ, ih (by omega), hodef t, ← ha]
      funext l
      by_cases hl : l = a
      · rw [hl, Function.update_self, hPa,
          decide_eq_true (Nat.lt_succ_self t)]
        have hoffa : wnd1 (key a) (decide (P a < t)) = wnd1 (key a) false := by
          rw [hPa, decide_eq_false (lt_irrefl t)]
        -- occupancy while the four nodes are occupied
        have hoccA : key a ≤ 1 → ∀ e, (∃ l, wnd1 (key l) (decide (P l < t)) = e) ↔
            (e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4) := by
          intro hka1 e
          constructor
          · rintro ⟨l, rfl⟩
            by_cases hm : P l < t
            · rw [decide_eq_true hm]
              exact (by decide : ∀ κ ≤ 1, wnd1 κ true = 1 ∨ wnd1 κ true = 2 ∨
                wnd1 κ true = 3 ∨ wnd1 κ true = 4) _ (le_trans (hmv l hm) hka1)
            · rw [decide_eq_false hm]
              exact (by decide : ∀ κ < 5, wnd1 κ false = 1 ∨ wnd1 κ false = 2 ∨
                wnd1 κ false = 3 ∨ wnd1 κ false = 4) _ (hlt l)
          · rintro (rfl | rfl | rfl | rfl)
            · exact ⟨i1, by rw [hk_i1, decide_eq_false (by omega)]; rfl⟩
            · exact ⟨j2, by rw [hk_j2, decide_eq_false (by omega)]; rfl⟩
            · exact ⟨j3, by rw [hk_j3, decide_eq_false (by omega)]; rfl⟩
            · by_cases hm : P j4 < t
              · have h1a : key a = 1 := by have := hmv j4 hm; omega
                exact ⟨a, by rw [h1a, hPa, decide_eq_false (lt_irrefl t)]; rfl⟩
              · exact ⟨j4, by rw [hk_j4, decide_eq_false hm]; rfl⟩
        generalize hκ : key a = κ at hka hoccA ⊢
        interval_cases κ
        · rw [decide_eq_true (Or.inr (by decide)), ws_dest alg y _
            (fun e => e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4) (hoccA (by omega)) a 1 (hoffa.trans (by rw [hκ]; rfl)) true .fwd _ h0
            (by funext z; revert z; decide)]
          exact congrArg (fun x => y + x) (by decide)
        · rw [decide_eq_false (by omega), ws_dest alg y _
            (fun e => e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4) (hoccA (by omega)) a 4 (hoffa.trans (by rw [hκ]; rfl)) false .fwd _ h0
            (by funext z; revert z; decide)]
          exact congrArg (fun x => y + x) (by decide)
        · have hai : a = i1 := huniq a hκ
          have hoccB : ∀ e, (∃ l, wnd1 (key l) (decide (P l < t)) = e) ↔
              (e = 1 ∨ e = 2 ∨ e = 3) := by
            intro e
            constructor
            · rintro ⟨l, rfl⟩
              by_cases hm : P l < t
              · have hl2 : key l < 2 := by
                  have := hmv l hm
                  rcases (show key l < 2 ∨ key l = 2 by omega) with h' | h'
                  · exact h'
                  · have := huniq l h'
                    rw [this, ← hai] at hm
                    omega
                rw [decide_eq_true hm]
                exact (by decide : ∀ κ < 2, wnd1 κ true = 1 ∨ wnd1 κ true = 2 ∨
                  wnd1 κ true = 3) _ hl2
              · rw [decide_eq_false hm]
                have := hun l hm
                exact (by decide : ∀ κ < 5, 2 ≤ κ → wnd1 κ false = 1 ∨ wnd1 κ false = 2 ∨
                  wnd1 κ false = 3) _ (hlt l) (by omega)
            · rintro (rfl | rfl | rfl)
              · exact ⟨a, by rw [hκ, hPa, decide_eq_false (lt_irrefl t)]; rfl⟩
              · exact ⟨j2, by rw [hk_j2, decide_eq_false (by rw [hai] at hPa; omega)]; rfl⟩
              · exact ⟨j3, by rw [hk_j3, decide_eq_false (by rw [hai] at hPa; omega)]; rfl⟩
          rw [decide_eq_true (Or.inr (by decide)), ws_dest alg y _
            (fun e => e = 1 ∨ e = 2 ∨ e = 3) hoccB a 1 (hoffa.trans (by rw [hκ]; rfl)) true .bwd _ h1
            (by funext z; revert z; decide)]
          exact congrArg (fun x => y + x) (by decide)
      · simp only [Function.update_of_ne hl]
        have hPl : P l ≠ t := fun h => hl (hPinj _ _ (h.trans hPa.symm))
        simp only [show (P l < t + 1 ↔ P l < t) from by omega]
  -- phase 2
  have hocc2 : ∀ t, ∀ e, (∃ l, wnd2 (key l) (cv_flips alg.robots (P l) t) = e) ↔
      (e = 0 ∨ e = 2 ∨ e = 3) := by
    intro t e
    constructor
    · rintro ⟨l, rfl⟩
      unfold wnd2 wnode
      split_ifs <;> simp
    · intro he
      rcases he with rfl | he
      · exact ⟨i1, by rw [hk_i1]; rfl⟩
      · have hpar : (1 + cv_flips alg.robots (P j3) t) % 2 ≠
              (0 + cv_flips alg.robots (P j2) t) % 2 ∨
            (0 + cv_flips alg.robots (P j2) t) % 2 ≠ (0 + cv_flips alg.robots (P j4) t) % 2 := by
          unfold cv_flips
          split_ifs <;> omega
        rcases hpar with hp | hp
        · rcases ws_cover _ _ hp e he with h | h
          · exact ⟨j3, by rw [hk_j3]; exact h⟩
          · exact ⟨j2, by rw [hk_j2]; exact h⟩
        · rcases ws_cover _ _ hp e he with h | h
          · exact ⟨j2, by rw [hk_j2]; exact h⟩
          · exact ⟨j4, by rw [hk_j4]; exact h⟩
  have hph2 : ∀ t, T ≤ t → ws_run alg hk0 π c o t =
      fun l => y + wnd2 (key l) (cv_flips alg.robots (P l) t) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      rw [hph1 T le_rfl]
      funext l
      congr 1
      simp only [cv_flips, Nat.div_eq_of_lt hTk, Nat.mod_eq_of_lt hTk, zero_add]
      by_cases h : P l < T
      · rw [decide_eq_true h, ite_eq_left h]
        exact (by decide : ∀ κ ≤ 2, wnd1 κ true = wnd2 κ 1) _ ((hcut l).mp h)
      · rw [decide_eq_false h, ite_eq_right h]
        have := (hcut l).not.mp h
        exact (by decide : ∀ κ < 5, ¬ κ ≤ 2 → wnd1 κ false = wnd2 κ 0) _ (hlt l) this
    | succ t ht ih =>
      obtain ⟨a, ha⟩ : ∃ a, a = ta_act alg.robots hk0 π t := ⟨_, rfl⟩
      have hPa : P a = t % alg.robots := by rw [ha, hPact]
      rw [ws_run_succ, ih, hodef t, ← ha, decide_eq_true (Or.inl ht)]
      funext l
      by_cases hl : l = a
      · rw [hl, Function.update_self, hPa, cv_flips_self _ _ hk1]
        generalize hm : cv_flips alg.robots (t % alg.robots) t = m
        by_cases h2 : key a = 2
        · rw [ws_dest alg y _ (fun e => e = 0 ∨ e = 2 ∨ e = 3) (hocc2 t) a 0
            (by rw [hPa, h2]; rfl) true .stay _ hW (by funext z; revert z; decide), h2,
            show wnd2 2 (m + 1) = 0 from rfl]
          exact congrArg (fun x => y + x) (by decide)
        · by_cases hb : (wbit (key a) + m) % 2 = 0
          · rw [ws_dest alg y _ (fun e => e = 0 ∨ e = 2 ∨ e = 3) (hocc2 t) a 2
              (by rw [hPa, hm]; unfold wnd2 wnode; rw [ite_eq_right h2, ite_eq_left hb]) true .fwd _ hV
              (by funext z; revert z; decide),
              show wnd2 (key a) (m + 1) = 3 by
                unfold wnd2 wnode; rw [ite_eq_right h2, ite_eq_right (by omega)]]
            exact congrArg (fun x => y + x) (by decide)
          · rw [ws_dest alg y _ (fun e => e = 0 ∨ e = 2 ∨ e = 3) (hocc2 t) a 3
              (by rw [hPa, hm]; unfold wnd2 wnode; rw [ite_eq_right h2, ite_eq_right hb]) true .bwd _ hV'
              (by funext z; revert z; decide),
              show wnd2 (key a) (m + 1) = 2 by
                unfold wnd2 wnode; rw [ite_eq_right h2, ite_eq_left (by omega)]]
            exact congrArg (fun x => y + x) (by decide)
      · simp only [Function.update_of_ne hl]
        have hPl : P l ≠ t % alg.robots := fun h => hl (hPinj _ _ (h.trans hPa.symm))
        rw [cv_flips_other _ _ _ hk1 (hPlt l) hPl]
  refine ⟨hk0, π, o, fun t hg => ?_⟩
  rcases le_total t T with ht | ht
  · rw [hph1 t ht] at hg
    have h := hg j3 j2
    simp only [hk_j3, hk_j2] at h
    generalize decide (P j3 < t) = b at h
    generalize decide (P j2 < t) = b' at h
    cases b <;> cases b' <;> exact absurd (add_left_cancel h) (by decide)
  · rw [hph2 t ht] at hg
    have h := hg i1 j3
    simp only [hk_i1, hk_j3] at h
    have hc : ∀ m, wnode m ≠ 0 := fun m => by unfold wnode; split_ifs <;> decide
    exact hc _ (add_left_cancel h).symm

/-- **Forced case, `S` stays, `V` forced, `E'` → `fwd` (outward), `W = {0,2,-2}` → `stay`.** -/
theorem fiveFour_eitoFr_wStay (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : ∃ y : ZMod w.n, (∀ j, w.start alg.robots j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .fwd)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd)
    (hE' : ¬ alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd)
    (hT : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd)
    (hT' : alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd)
    (hD : alg.move w.n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd)
    (hD' : alg.move w.n (fun z => if z = 0 ∨ z = -2 then 1 else 0) = .bwd)
    (hS : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay)
    (hV : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = -2 then 1 else 0) = .fwd)
    (hV' : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = 2 then 1 else 0) = .bwd)
    (hEf : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .fwd)
    (hW : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = -2 then 1 else 0) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨n, hn, start⟩ := w
  dsimp only at h5 hc h0 h1 hV hV' hW
  subst n
  obtain ⟨y, hh, hpop⟩ := hc
  obtain ⟨hk0, π, o, hng'⟩ := ws_core alg hk (start alg.robots) y hh hpop h0 h1 hV hV' hW
  exact ws_exec axes hm hs ho alg hn start hk0 π o hng'

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
