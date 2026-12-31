module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TwoAdjacent
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveConverge
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.IfwExecCommon
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.IfwView

@[expose] public section

/-!
# The 5-ring with one hole, forced pair views: `W` moves, `I` answers `fwd`

Navarra2025Oblivious, Corollary III.1 (pp. 5–6). Piece of hub task #1421 (for #1395, #1374) under
no multiplicity detection and round robin. PROVED (`fiveFour_eitoFr_iFwd`).

| Source | Lean | Status |
|---|---|---|
| Cor. III.1, 5-ring, one hole, `k ≥ 5`, case `S` stays, `V` forced, `E'` outward, `W` moves, `I` → `fwd` | `fiveFour_eitoFr_iFwd` | PROVED |

The adversary (hole `y`, nodes `y+1..y+4` occupied) uses only the four-node endpoint view (`h0`),
the interior four-node view `I` (`hI`), the split view `V` (`hV`), the view `D` (`hD`) and the
three-node endpoint view `E` (`h1`); the hypotheses on `S`, `V'`, `E'`, `W`, `T`, `T'`, `D'` are
not needed.  Keys (the blocks of the order): `0` the node-`y+1` robots but one (`i1`), `1` the
node-`y+3` robots, `2` the robot `i1`, `3` one node-`y+2` robot `C`, `4` one node-`y+4` robot `D`,
`5` the other node-`y+4` robots, `6` the other node-`y+2` robots.

* the first cycle (`ifw_w1`): key `0` moves inward to `y+2`; key `1` (view `I`) to `y+2`; `i1`
  (view `V`) to `y+2`; `C` (view `D`) to `y+3`; `D` (view `E`) out to the hole `y`; key `5`
  (view `I`) to `y+3`; key `6` (view `V`) to `y+3`.  The configuration is then `D` alone on
  `x = y`, the robots of keys `0,1,2` (`P`) on `x+2`, the others (`Q`) on `x+3`;
* every later cycle (`ifw_beta`): `P` moves to `x+3` (view `V`), `C` to `x+4` (view `D`), `D`
  out to `x+1` (view `E`), the rest of `Q` to `x+4` (view `V`): the same shape shifted by one.
  After `n` activations a robot stands on `y + n + β(key)`.

The robot `D` and a node-`y+3` robot never meet, so the run is never gathered.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The run: round robin in the order `π`, orientation `o t` for the robot of round `t`. -/
def ifw_run (alg : RingProgram) (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    {n : ℕ} (c : Fin alg.robots → ZMod n) (o : ℕ → Bool) : ℕ → Fin alg.robots → ZMod n
  | 0 => c
  | t + 1 => Function.update (ifw_run alg hk π c o t) (ta_act alg.robots hk π t)
      (dest .none alg (ifw_run alg hk π c o t) (o t) (ta_act alg.robots hk π t))

private theorem ifw_run_succ (alg : RingProgram) (hk : 0 < alg.robots)
    (π : Equiv.Perm (Fin alg.robots)) {n : ℕ} (c : Fin alg.robots → ZMod n) (o : ℕ → Bool)
    (t : ℕ) : ifw_run alg hk π c o (t + 1) = Function.update (ifw_run alg hk π c o t)
      (ta_act alg.robots hk π t)
      (dest .none alg (ifw_run alg hk π c o t) (o t) (ta_act alg.robots hk π t)) := rfl

private theorem ifw_exec (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) {n : ℕ} (hn : 3 ≤ n) (start : (k : ℕ) → Fin k → ZMod n)
    (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots)) (o : ℕ → Bool)
    (hng : ∀ t, ¬ Gathered (ifw_run alg hk π (start alg.robots) o t)) :
    ∃ e : Execution axes ⟨n, hn, start⟩ alg, ¬ Gathers e.pos := by
  exact Shared.IfwExecCommon.exec_of_run axes hm hs ho alg hn start hk π o
    (ifw_run alg hk π (start alg.robots) o) rfl (ifw_run_succ alg hk π (start alg.robots) o) hng

/-- The view from `y + d` when the occupied offsets (from `y`) are those of `R`. -/
private theorem ifw_view {k : ℕ} (y : ZMod 5) (off : Fin k → ZMod 5) (R : ZMod 5 → Prop)
    [DecidablePred R] (hocc : ∀ e, (∃ l, off l = e) ↔ R e) (d : ZMod 5) (o : Bool) :
    view .none (fun l => y + off l) (y + d) o = fun z => if R (d + sign o * z) then 1 else 0 :=
  Shared.IfwView.view_offsets_eq_ite y off R hocc d o

/-- The destination of a robot at offset `d`, from the occupied offsets and its known move. -/
private theorem ifw_dest (alg : RingProgram) (y : ZMod 5) (off : Fin alg.robots → ZMod 5)
    (R : ZMod 5 → Prop) [DecidablePred R] (hocc : ∀ e, (∃ l, off l = e) ↔ R e)
    (a : Fin alg.robots) (d : ZMod 5) (had : off a = d) (o : Bool) (mv : Move)
    (V : ZMod 5 → ℕ) (hm : alg.move 5 V = mv)
    (hV : (fun z => if R (d + sign o * z) then 1 else 0) = V) :
    dest .none alg (fun l => y + off l) o a = y + (d + sign o * mv.delta) := by
  show y + off a + sign o * (alg.move 5 (view .none (fun l => y + off l) (y + off a) o)).delta = _
  rw [had, ifw_view y off R hocc d o, hV, hm, add_assoc]

/-- The key of a robot (its block in the order), from its offset and whether it is `i1`, `C`
or `D`. -/
def ifw_key (d : ZMod 5) (b1 b2 b4 : Bool) : ℕ :=
  if d = 1 then (if b1 then 2 else 0) else if d = 3 then 1 else
    if d = 2 then (if b2 then 3 else 6) else (if b4 then 4 else 5)

/-- First-cycle offsets, by key and whether the robot has moved. -/
def ifw_w1 : ℕ → Bool → ZMod 5
  | 0, false => 1
  | 0, true => 2
  | 1, false => 3
  | 1, true => 2
  | 2, false => 1
  | 2, true => 2
  | 3, false => 2
  | 3, true => 3
  | 4, false => 4
  | 4, true => 0
  | 5, false => 4
  | 5, true => 3
  | _, false => 2
  | _, true => 3

/-- The occupied offsets in the first cycle when a robot of key `κ` moves. -/
def ifw_occ1 : ℕ → ZMod 5 → Bool
  | 0, e => decide (e ≠ 0)
  | 1, e => decide (e ≠ 0)
  | 2, e => decide (e = 1 ∨ e = 2 ∨ e = 4)
  | 3, e => decide (e = 2 ∨ e = 4)
  | 4, e => decide (e = 2 ∨ e = 3 ∨ e = 4)
  | 5, e => decide (e ≠ 1)
  | _, e => decide (e = 0 ∨ e = 2 ∨ e = 3)

/-- Orientations in the first cycle. -/
def ifw_ob1 : ℕ → Bool
  | 1 => false
  | 4 => false
  | 5 => false
  | _ => true

/-- Orientations in the later cycles. -/
def ifw_ob2 : ℕ → Bool
  | 4 => false
  | _ => true

/-- The offset of a key after `n` activations is `n + β`. -/
def ifw_beta : ℕ → ZMod 5
  | 3 => 2
  | 4 => 4
  | 5 => 2
  | 6 => 2
  | _ => 1

/-- Later-cycle offsets from `y + ⌊t/k⌋`, by key and whether the robot has moved this cycle. -/
def ifw_g2 (κ : ℕ) (b : Bool) : ZMod 5 := (bif b then 1 else 0) + ifw_beta κ

/-- The occupied offsets (from `y + ⌊t/k⌋`) in a later cycle when a robot of key `κ` moves. -/
def ifw_rel : ℕ → ZMod 5 → Bool
  | 3, e => decide (e = 2 ∨ e = 4)
  | 4, e => decide (e = 2 ∨ e = 3 ∨ e = 4)
  | 5, e => decide (e = 0 ∨ e = 2 ∨ e = 3)
  | 6, e => decide (e = 0 ∨ e = 2 ∨ e = 3)
  | _, e => decide (e = 1 ∨ e = 2 ∨ e = 4)

/-- **The occupied offsets** when the robot `a` moves: the robots before it in the order have
moved (`g κ true`), the others not (`g κ false`). -/
private theorem ifw_occ {k : ℕ} (key P : Fin k → ℕ)
    (hord : ∀ i j, key i < key j → P i < P j)
    (huniq : ∀ l l', key l = key l' → (key l = 2 ∨ key l = 3 ∨ key l = 4) → l = l')
    (hlt : ∀ l, key l < 7) (i1 j2 j3 j4 : Fin k)
    (h1 : key i1 = 2) (h2 : key j2 = 3) (h3 : key j3 = 1) (h4 : key j4 = 4)
    (g : ℕ → Bool → ZMod 5) (occ : ℕ → ZMod 5 → Bool)
    (hA : ∀ κ < 7, ∀ κ' < 7, (κ' < κ ∨ (κ' = κ ∧ κ ≠ 2 ∧ κ ≠ 3 ∧ κ ≠ 4)) →
      occ κ (g κ' true) = true)
    (hB : ∀ κ < 7, ∀ κ' < 7, κ ≤ κ' → occ κ (g κ' false) = true)
    (hC : ∀ κ < 7, ∀ e, occ κ e = true → (κ ≠ 2 ∧ e = g 2 (decide (2 < κ))) ∨
      (κ ≠ 3 ∧ e = g 3 (decide (3 < κ))) ∨ (κ ≠ 1 ∧ e = g 1 (decide (1 < κ))) ∨
      (κ ≠ 4 ∧ e = g 4 (decide (4 < κ))) ∨ e = g κ false)
    (a : Fin k) :
    ∀ e, (∃ l, g (key l) (decide (P l < P a)) = e) ↔ occ (key a) e = true := by
  have hrole : ∀ r, key r ≠ key a → decide (P r < P a) = decide (key r < key a) := by
    intro r hr
    rcases lt_or_gt_of_ne hr with h | h
    · rw [decide_eq_true (hord r a h), decide_eq_true h]
    · have := hord a r h
      rw [decide_eq_false (by omega), decide_eq_false (by omega)]
  intro e
  constructor
  · rintro ⟨l, rfl⟩
    by_cases hm : P l < P a
    · rw [decide_eq_true hm]
      apply hA _ (hlt a) _ (hlt l)
      have hle : key l ≤ key a := by
        by_contra h
        have := hord a l (by omega)
        omega
      rcases lt_or_eq_of_le hle with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h, ?_⟩
        by_contra h'
        have := huniq l a h (by omega)
        subst this
        omega
    · rw [decide_eq_false hm]
      apply hB _ (hlt a) _ (hlt l)
      by_contra h
      have := hord l a (by omega)
      omega
  · intro he
    rcases hC _ (hlt a) e he with ⟨hn, rfl⟩ | ⟨hn, rfl⟩ | ⟨hn, rfl⟩ | ⟨hn, rfl⟩ | rfl
    · exact ⟨i1, by rw [hrole i1 (by rw [h1]; exact Ne.symm hn), h1]⟩
    · exact ⟨j2, by rw [hrole j2 (by rw [h2]; exact Ne.symm hn), h2]⟩
    · exact ⟨j3, by rw [hrole j3 (by rw [h3]; exact Ne.symm hn), h3]⟩
    · exact ⟨j4, by rw [hrole j4 (by rw [h4]; exact Ne.symm hn), h4]⟩
    · exact ⟨a, by rw [decide_eq_false (lt_irrefl _)]⟩

private theorem ifw_core (alg : RingProgram) (hk : 5 ≤ alg.robots)
    (c : Fin alg.robots → ZMod 5) (y : ZMod 5) (hh : ∀ j, c j ≠ y)
    (hpop : ∀ x, x ≠ y → ∃ j, c j = x)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .fwd)
    (h1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd)
    (hD : alg.move 5 (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd)
    (hV : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = -2 then 1 else 0) = .fwd)
    (hI : alg.move 5 (fun z => if z = -2 then 0 else 1) = .fwd) :
    ∃ (hk0 : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots)) (o : ℕ → Bool),
      ∀ t, ¬ Gathered (ifw_run alg hk0 π c o t) := by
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
  obtain ⟨key, hkey⟩ : ∃ key : Fin alg.robots → ℕ, ∀ j,
      key j = ifw_key (c j - y) (decide (j = i1)) (decide (j = j2)) (decide (j = j4)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨π, hord⟩ : ∃ π : Equiv.Perm (Fin alg.robots),
      ∀ i j, key i < key j → (π.symm i).val < (π.symm j).val := ⟨Tuple.sort key, cv_place_lt key⟩
  obtain ⟨P, hP⟩ : ∃ P : Fin alg.robots → ℕ, ∀ l, P l = (π.symm l).val := ⟨_, fun _ => rfl⟩
  have hord' : ∀ i j, key i < key j → P i < P j := fun i j h => by
    rw [hP, hP]; exact hord i j h
  have hPinj : ∀ l l', P l = P l' → l = l' := fun l l' h => by
    rw [hP, hP] at h
    exact π.symm.injective (Fin.ext h)
  have hPlt : ∀ l, P l < alg.robots := fun l => by rw [hP]; exact (π.symm l).isLt
  have hbase : ∀ l, c l = y + ifw_w1 (key l) false := by
    intro l
    have hd : c l - y ≠ 0 := sub_ne_zero.mpr (hh l)
    have hb1 : decide (l = i1) = true → c l - y = 1 := fun h => by
      rw [of_decide_eq_true h, hi1]; ring
    have hb2 : decide (l = j2) = true → c l - y = 2 := fun h => by
      rw [of_decide_eq_true h, hj2]; ring
    have hb4 : decide (l = j4) = true → c l - y = 4 := fun h => by
      rw [of_decide_eq_true h, hj4]; ring
    rw [hkey, (by decide : ∀ d : ZMod 5, d ≠ 0 → ∀ b1 b2 b4 : Bool, (b1 = true → d = 1) →
      (b2 = true → d = 2) → (b4 = true → d = 4) →
      ifw_w1 (ifw_key d b1 b2 b4) false = d) _ hd _ _ _ hb1 hb2 hb4]
    ring
  have hlt : ∀ l, key l < 7 := fun l => by
    rw [hkey]; exact (by decide : ∀ (d : ZMod 5) (b1 b2 b4 : Bool), ifw_key d b1 b2 b4 < 7) _ _ _ _
  have hk_i1 : key i1 = 2 := by
    rw [hkey, hoff i1 1 hi1, decide_eq_true rfl]
    exact (by decide : ∀ b b' : Bool, ifw_key 1 true b b' = 2) _ _
  have hk_j2 : key j2 = 3 := by
    rw [hkey, hoff j2 2 hj2, decide_eq_true (rfl : j2 = j2)]
    exact (by decide : ∀ b b' : Bool, ifw_key 2 b true b' = 3) _ _
  have hk_j3 : key j3 = 1 := by
    rw [hkey, hoff j3 3 hj3]
    exact (by decide : ∀ b b' b'' : Bool, ifw_key 3 b b' b'' = 1) _ _ _
  have hk_j4 : key j4 = 4 := by
    rw [hkey, hoff j4 4 hj4, decide_eq_true (rfl : j4 = j4)]
    exact (by decide : ∀ b b' : Bool, ifw_key 4 b b' true = 4) _ _
  have hu2 : ∀ l, key l = 2 → l = i1 := fun l hl => by
    rw [hkey] at hl
    exact of_decide_eq_true
      ((by decide : ∀ (d : ZMod 5) (b1 b2 b4 : Bool), ifw_key d b1 b2 b4 = 2 → b1 = true)
        _ _ _ _ hl)
  have hu3 : ∀ l, key l = 3 → l = j2 := fun l hl => by
    rw [hkey] at hl
    exact of_decide_eq_true
      ((by decide : ∀ (d : ZMod 5) (b1 b2 b4 : Bool), ifw_key d b1 b2 b4 = 3 → b2 = true)
        _ _ _ _ hl)
  have hu4 : ∀ l, key l = 4 → l = j4 := fun l hl => by
    rw [hkey] at hl
    exact of_decide_eq_true
      ((by decide : ∀ (d : ZMod 5) (b1 b2 b4 : Bool), ifw_key d b1 b2 b4 = 4 → b4 = true)
        _ _ _ _ hl)
  have huniq : ∀ l l', key l = key l' → (key l = 2 ∨ key l = 3 ∨ key l = 4) → l = l' := by
    intro l l' h hk'
    rcases hk' with h' | h' | h'
    · exact (hu2 l h').trans (hu2 l' (h.symm.trans h')).symm
    · exact (hu3 l h').trans (hu3 l' (h.symm.trans h')).symm
    · exact (hu4 l h').trans (hu4 l' (h.symm.trans h')).symm
  have hPact : ∀ t, P (ta_act alg.robots hk0 π t) = t % alg.robots := fun t => by
    rw [hP]; simp [ta_act]
  obtain ⟨o, hodef⟩ : ∃ o : ℕ → Bool, ∀ t, o t = if alg.robots ≤ t then
      ifw_ob2 (key (ta_act alg.robots hk0 π t)) else ifw_ob1 (key (ta_act alg.robots hk0 π t)) :=
    ⟨_, fun _ => rfl⟩
  have tab1 : ∀ κ < 7, ∃ (V : ZMod 5 → ℕ) (mv : Move), alg.move 5 V = mv ∧
      (fun z => if ifw_occ1 κ (ifw_w1 κ false + sign (ifw_ob1 κ) * z) = true then 1 else 0) = V ∧
      ifw_w1 κ false + sign (ifw_ob1 κ) * mv.delta = ifw_w1 κ true := by
    intro κ hκ
    interval_cases κ
    · exact ⟨_, _, h0, by funext z; revert z; decide, by decide⟩
    · exact ⟨_, _, hI, by funext z; revert z; decide, by decide⟩
    · exact ⟨_, _, hV, by funext z; revert z; decide, by decide⟩
    · exact ⟨_, _, hD, by funext z; revert z; decide, by decide⟩
    · exact ⟨_, _, h1, by funext z; revert z; decide, by decide⟩
    · exact ⟨_, _, hI, by funext z; revert z; decide, by decide⟩
    · exact ⟨_, _, hV, by funext z; revert z; decide, by decide⟩
  have tab2 : ∀ κ < 7, ∃ (V : ZMod 5 → ℕ) (mv : Move), alg.move 5 V = mv ∧
      (fun z => if ifw_rel κ (ifw_g2 κ false + sign (ifw_ob2 κ) * z) = true then 1 else 0) = V ∧
      ifw_g2 κ false + sign (ifw_ob2 κ) * mv.delta = ifw_g2 κ true := by
    intro κ hκ
    interval_cases κ
    · exact ⟨_, _, hV, by funext z; revert z; decide, by decide⟩
    · exact ⟨_, _, hV, by funext z; revert z; decide, by decide⟩
    · exact ⟨_, _, hV, by funext z; revert z; decide, by decide⟩
    · exact ⟨_, _, hD, by funext z; revert z; decide, by decide⟩
    · exact ⟨_, _, h1, by funext z; revert z; decide, by decide⟩
    · exact ⟨_, _, hV, by funext z; revert z; decide, by decide⟩
    · exact ⟨_, _, hV, by funext z; revert z; decide, by decide⟩
  have hocc1 := ifw_occ key P hord' huniq hlt i1 j2 j3 j4 hk_i1 hk_j2 hk_j3 hk_j4 ifw_w1 ifw_occ1
    (by decide) (by decide) (by intro κ hκ; interval_cases κ <;> decide)
  have hocc2 := ifw_occ key P hord' huniq hlt i1 j2 j3 j4 hk_i1 hk_j2 hk_j3 hk_j4 ifw_g2 ifw_rel
    (by decide) (by decide) (by intro κ hκ; interval_cases κ <;> decide)
  -- the first cycle
  have hph1 : ∀ t, t ≤ alg.robots → ifw_run alg hk0 π c o t =
      fun l => y + ifw_w1 (key l) (decide (P l < t)) := by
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
      obtain ⟨a, ha⟩ : ∃ a, a = ta_act alg.robots hk0 π t := ⟨_, rfl⟩
      have hPa : P a = t := by rw [ha, hPact, Nat.mod_eq_of_lt (by omega)]
      rw [ifw_run_succ, ih (by omega)]
      funext l
      by_cases hl : l = a
      · rw [hl, ← ha, Function.update_self, hodef t, ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ alg.robots ≤ t)), ← ha]
        obtain ⟨V, mv, hmv, hVe, hres⟩ := tab1 (key a) (hlt a)
        have hocc := hocc1 a
        rw [hPa] at hocc
        rw [ifw_dest alg y _ (fun e => ifw_occ1 (key a) e = true) hocc a (ifw_w1 (key a) false)
          (by show ifw_w1 (key a) (decide (P a < t)) = _; rw [hPa, decide_eq_false (lt_irrefl t)])
          (ifw_ob1 (key a)) mv V hmv hVe, hres, hPa, decide_eq_true (Nat.lt_succ_self t)]
      · rw [← ha, Function.update_of_ne hl]
        have hPl : P l ≠ t := fun h => hl (hPinj _ _ (h.trans hPa.symm))
        simp only [show (P l < t + 1 ↔ P l < t) from by omega]
  -- the later cycles
  have hph2 : ∀ t, alg.robots ≤ t → ifw_run alg hk0 π c o t =
      fun l => y + ((cv_flips alg.robots (P l) t : ZMod 5) + ifw_beta (key l)) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      rw [hph1 _ le_rfl]
      funext l
      rw [decide_eq_true (hPlt l)]
      simp only [cv_flips, Nat.div_self hk0, Nat.mod_self, Nat.not_lt_zero, ite_false, add_zero,
        Nat.cast_one]
      congr 1
      exact (by decide : ∀ κ < 7, ifw_w1 κ true = 1 + ifw_beta κ) _ (hlt l)
    | succ t ht ih =>
      obtain ⟨a, ha⟩ : ∃ a, a = ta_act alg.robots hk0 π t := ⟨_, rfl⟩
      have hPa : P a = t % alg.robots := by rw [ha, hPact]
      have hst : (fun l => y + ((cv_flips alg.robots (P l) t : ZMod 5) + ifw_beta (key l))) =
          fun l => (y + ((t / alg.robots : ℕ) : ZMod 5)) +
            ifw_g2 (key l) (decide (P l < t % alg.robots)) := by
        funext l
        unfold cv_flips ifw_g2
        by_cases h : P l < t % alg.robots
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h), decide_eq_true h]
          simp only [Bool.cond_true]
          push_cast
          ring
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h), decide_eq_false h]
          simp only [Bool.cond_false]
          push_cast
          ring
      rw [ifw_run_succ, ih]
      funext l
      by_cases hl : l = a
      · rw [hl, ← ha, Function.update_self, hst, hodef t, ite_eq_left_of_eq_true _ _ (eq_true ht), ← ha]
        obtain ⟨V, mv, hmv, hVe, hres⟩ := tab2 (key a) (hlt a)
        have hocc := hocc2 a
        rw [hPa] at hocc
        rw [ifw_dest alg _ _ (fun e => ifw_rel (key a) e = true) hocc a (ifw_g2 (key a) false)
          (by
            show ifw_g2 (key a) (decide (P a < t % alg.robots)) = _
            rw [hPa, decide_eq_false (lt_irrefl _)])
          (ifw_ob2 (key a)) mv V hmv hVe, hres, hPa, cv_flips_self _ _ hk1]
        unfold cv_flips ifw_g2
        rw [ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl _))]
        simp only [Bool.cond_true]
        push_cast
        ring
      · rw [← ha, Function.update_of_ne hl]
        have hPl : P l ≠ t % alg.robots := fun h => hl (hPinj _ _ (h.trans hPa.symm))
        rw [cv_flips_other _ _ _ hk1 (hPlt l) hPl]
  have h34 : P j3 < P j4 := hord' j3 j4 (by rw [hk_j3, hk_j4]; omega)
  refine ⟨hk0, π, o, fun t hg => ?_⟩
  rcases le_total t alg.robots with ht | ht
  · rw [hph1 t ht] at hg
    have h := hg j3 j4
    simp only [hk_j3, hk_j4] at h
    generalize decide (P j3 < t) = b at h
    generalize decide (P j4 < t) = b' at h
    cases b <;> cases b' <;> exact absurd (add_left_cancel h) (by decide)
  · rw [hph2 t ht] at hg
    have h := add_left_cancel (hg j3 j4)
    rw [hk_j3, hk_j4] at h
    unfold cv_flips at h
    by_cases ha : P j3 < t % alg.robots <;> by_cases hb : P j4 < t % alg.robots
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha), ite_eq_left_of_eq_true _ _ (eq_true hb)] at h
      exact absurd (add_left_cancel h) (by decide)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha), ite_eq_right_of_eq_false _ _ (eq_false hb), Nat.cast_add, Nat.cast_add, add_assoc, add_assoc] at h
      exact absurd (add_left_cancel h) (by decide)
    · omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ha), ite_eq_right_of_eq_false _ _ (eq_false hb)] at h
      exact absurd (add_left_cancel h) (by decide)

/-- **Forced case, `S` stays, `V` forced, `E'` → `fwd`, `W` moves, and the interior four-node view
`I = {-1,0,1,2}` (hole at `-2`) answers `fwd`.** -/
theorem fiveFour_eitoFr_iFwd (axes : GatherAxes) (hm : axes.multiplicity = .none)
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
    (hW : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = -2 then 1 else 0) ≠ .stay)
    (hI : alg.move w.n (fun z => if z = -2 then 0 else 1) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨n, hn, start⟩ := w
  dsimp only at h5 hc h0 h1 hD hV hI
  subst n
  obtain ⟨y, hh, hpop⟩ := hc
  obtain ⟨hk0, π, o, hng'⟩ := ifw_core alg hk (start alg.robots) y hh hpop h0 h1 hD hV hI
  exact ifw_exec axes hm hs ho alg hn start hk0 π o hng'

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
