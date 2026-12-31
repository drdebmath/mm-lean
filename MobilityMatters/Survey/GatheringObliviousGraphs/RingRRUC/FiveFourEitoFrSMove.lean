module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TwoAdjacent
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveConverge
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.IfwExecCommon

@[expose] public section

/-!
# The 5-ring with one hole, forced pair views: the centre moves

Navarra2025Oblivious, Corollary III.1 (pp. 5–6) → `fiveFour_eitoFr_sMove` → PROVED.
Piece of hub task #1421 (for #1395, #1374) under no multiplicity detection and round robin.

| Source | Lean | Status |
|---|---|---|
| Cor. III.1, 5-ring, one hole, `k ≥ 5`, case where the centre view `S` moves | `fiveFour_eitoFr_sMove` | PROVED |

The adversary is a uniform **rotation** (hole `y`, counts `c₁..c₄` on `y+1..y+4`); it uses
only the four-node endpoint view (`h0`), the three-node endpoint view (`h1`), the centre view
`S` (sent toward the side the adversary picks, since `S` is symmetric) and `D` / `D'`:

* node `y+4` holds one robot: the order is [node 1][node 3][one robot of node 2][the node-4
  robot][rest of node 2]; every activated robot moves `+1`, so each cycle rotates the start by
  one (`sm_caseP`);
* node `y+4` holds two robots or more: the order is [node 1][node 3][one robot of node 4][one
  robot of node 2][rest of node 4][rest of node 2]; the node-1 robots first move inward, then
  every activated robot moves `-1` (`sm_caseQ`).

Positions are in closed form (`sm_R`: base plus `e` times the number of turns taken); the view
of the active robot is read from the occupancy of the groups (`sm_view`).  Two robots of
fixed groups never meet (`sm_ng`), so the run is never gathered.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- Positions within a cycle: robot `j` has moved by `e` iff its place is before `r`. -/
def sm_Q {n k : ℕ} (π : Equiv.Perm (Fin k)) (base : Fin k → ZMod n) (e : ZMod n)
    (r : ℕ) (j : Fin k) : ZMod n :=
  base j + e * (((if (π.symm j).val < r then 1 else 0 : ℕ)) : ZMod n)

/-- Positions of a uniform rotation: every turn moves the robot by `e`. -/
def sm_R {n k : ℕ} (π : Equiv.Perm (Fin k)) (base : Fin k → ZMod n) (e : ZMod n)
    (t : ℕ) (j : Fin k) : ZMod n :=
  base j + e * ((cv_flips k (π.symm j).val t : ℕ) : ZMod n)

/-- Decompose a uniform rotation at time `t` into whole turns and the remainder of the current
cycle: the `t / k` completed turns contribute `e * ((t / k : ℕ) : ZMod n)` to every robot, and
`sm_Q π base e (t % k)` gives the within-cycle position after the first `t % k` activations. -/
private theorem sm_R_apply {n k : ℕ} (π : Equiv.Perm (Fin k)) (base : Fin k → ZMod n)
    (e : ZMod n) (t : ℕ) (j : Fin k) :
    sm_R π base e t j = e * ((t / k : ℕ) : ZMod n) + sm_Q π base e (t % k) j := by
  simp only [sm_R, sm_Q, cv_flips, Nat.cast_add]
  ring

/-- One step of a uniform rotation: from time `t` to `t + 1`, only the active robot
`ta_act k hk π t` moves, and it moves by `e`; every other robot keeps its position. The
hypotheses `1 < k` and `0 < k` are the positivity conditions needed for the activation-count
lemmas for `cv_flips`. -/
private theorem sm_R_succ {n k : ℕ} (hk1 : 1 < k) (hk : 0 < k) (π : Equiv.Perm (Fin k))
    (base : Fin k → ZMod n) (e : ZMod n) (t : ℕ) :
    sm_R π base e (t + 1) = Function.update (sm_R π base e t) (ta_act k hk π t)
      (sm_R π base e t (ta_act k hk π t) + e) := by
  funext j
  by_cases hj : j = ta_act k hk π t
  · subst hj
    rw [Function.update_self]
    have hp : (π.symm (ta_act k hk π t)).val = t % k := by simp [ta_act]
    simp only [sm_R, hp, cv_flips_self k t hk1, Nat.cast_add, Nat.cast_one]
    ring
  · rw [Function.update_of_ne hj]
    have hne : (π.symm j).val ≠ t % k := by
      intro h
      apply hj
      have h' : π.symm j = ⟨t % k, Nat.mod_lt _ hk⟩ := Fin.ext h
      show j = π ⟨t % k, Nat.mod_lt _ hk⟩
      rw [← h', Equiv.apply_symm_apply]
    simp only [sm_R, cv_flips_other k t _ hk1 (π.symm j).isLt hne]

/-- Translating every robot position and the query position `p` by the same shift `s` does not
change the no-multiplicity-detection view: only the differences `c l - p` matter, and those are
unchanged. The orientation `o` is unchanged. -/
private theorem sm_view_add {n k : ℕ} (c : Fin k → ZMod n) (s p : ZMod n) (o : Bool) :
    view .none (fun l => s + c l) (s + p) o = view .none c p o := by
  funext z
  have h : ∀ l, (s + c l = s + p + sign o * z) ↔ (c l = p + sign o * z) := fun l => by
    rw [add_assoc, add_right_inj]
  simp only [view, count, h]

/-- The run: round robin in the order `π`, orientation `o t` for the robot of round `t`. -/
def sm_run (alg : RingProgram) (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    {n : ℕ} (c : Fin alg.robots → ZMod n) (o : ℕ → Bool) : ℕ → Fin alg.robots → ZMod n
  | 0 => c
  | t + 1 => Function.update (sm_run alg hk π c o t) (ta_act alg.robots hk π t)
      (dest .none alg (sm_run alg hk π c o t) (o t) (ta_act alg.robots hk π t))

/-- Unfolding one step of `sm_run`: at time `t + 1` only the active robot
`ta_act alg.robots hk π t` moves, to `dest .none alg` applied to the position at time `t`, the
orientation `o t`, and that robot; all other robots keep their time-`t` positions. This holds by
the definition of `sm_run`. -/
private theorem sm_run_succ (alg : RingProgram) (hk : 0 < alg.robots)
    (π : Equiv.Perm (Fin alg.robots)) {n : ℕ} (c : Fin alg.robots → ZMod n) (o : ℕ → Bool)
    (t : ℕ) : sm_run alg hk π c o (t + 1) = Function.update (sm_run alg hk π c o t)
      (ta_act alg.robots hk π t)
      (dest .none alg (sm_run alg hk π c o t) (o t) (ta_act alg.robots hk π t)) := rfl

/-- While every activated robot moves by `e`, the run follows the closed form. -/
private theorem sm_phase {n : ℕ} (alg : RingProgram) (hk : 0 < alg.robots)
    (hk1 : 1 < alg.robots) (π : Equiv.Perm (Fin alg.robots)) (c : Fin alg.robots → ZMod n)
    (o : ℕ → Bool) (base : Fin alg.robots → ZMod n) (e : ZMod n) (T T2 : ℕ)
    (hmove : ∀ t, T ≤ t → t < T2 → sign (o t) * (alg.move n (view .none
      (sm_Q π base e (t % alg.robots)) (sm_Q π base e (t % alg.robots) (ta_act _ hk π t))
        (o t))).delta = e)
    (hT : sm_run alg hk π c o T = sm_R π base e T) :
    ∀ t, T ≤ t → t ≤ T2 → sm_run alg hk π c o t = sm_R π base e t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => hT
  | succ t ht ih =>
    intro ht2
    have hR : sm_R π base e t = fun j => e * ((t / alg.robots : ℕ) : ZMod n) +
        sm_Q π base e (t % alg.robots) j := funext (sm_R_apply π base e t)
    have hv : view .none (sm_R π base e t) (sm_R π base e t (ta_act _ hk π t)) (o t) =
        view .none (sm_Q π base e (t % alg.robots))
          (sm_Q π base e (t % alg.robots) (ta_act _ hk π t)) (o t) := by
      rw [hR]
      exact sm_view_add _ _ _ _
    rw [sm_run_succ, ih (by omega), sm_R_succ hk1 hk, dest, hv, hmove t ht (by omega)]

/-- The view of the active robot, read from the groups: group `κ'` sits at `nd κ'`, the
groups before the active one have moved by `e`, the later ones have not. -/
private theorem sm_view {k : ℕ} (π : Equiv.Perm (Fin k)) (key : Fin k → ℕ) (G G0 κ : ℕ)
    (nd : ℕ → ZMod 5) (y e : ZMod 5) (base : Fin k → ZMod 5)
    (hbase : ∀ l, base l = y + nd (key l)) (hwit : ∀ κ' < G0, ∃ l, key l = κ')
    (hord : ∀ i j, key i < key j → (π.symm i).val < (π.symm j).val)
    (hlt : ∀ l, key l < G) (r : ℕ) (hr : r < k) (hκ : key (π ⟨r, hr⟩) = κ)
    (o : Bool) (U : ZMod 5 → Prop) [DecidablePred U]
    (habs : (∃ κ' < G, κ' ≠ κ ∧ nd κ' + (if κ' < κ then e else 0) = nd κ + e) ∨
      ∀ l, key l = κ → l = π ⟨r, hr⟩)
    (hout : ∀ z, ¬ U z → ¬ ∃ κ' < G, nd κ + sign o * z = nd κ' + if κ' < κ then e else 0)
    (hin : ∀ z, U z → ∃ κ' < G, (κ' = κ ∨ κ' < G0) ∧
      nd κ + sign o * z = nd κ' + if κ' < κ then e else 0) :
    view .none (sm_Q π base e r) (sm_Q π base e r (π ⟨r, hr⟩)) o =
      fun z => if U z then 1 else 0 := by
  have hpj : (π.symm (π ⟨r, hr⟩)).val = r := by simp
  have hQ (l : Fin k) : sm_Q π base e r l =
      y + (nd (key l) + if (π.symm l).val < r then e else 0) := by
    rw [sm_Q, hbase, add_assoc]
    split_ifs <;> simp
  have hpos : sm_Q π base e r (π ⟨r, hr⟩) = y + nd κ := by
    rw [hQ, hpj, hκ, ite_eq_right (lt_irrefl r), add_zero]
  rw [hpos]
  apply cv_view_of
  intro z
  rw [add_assoc]
  constructor
  · rintro ⟨l, hl⟩
    rw [hQ] at hl
    have hl' := add_left_cancel hl
    by_contra hU
    apply hout z hU
    rcases lt_trichotomy (key l) κ with h | h | h
    · have hp : (π.symm l).val < r := by
        have := hord l (π ⟨r, hr⟩) (by rw [hκ]; exact h)
        omega
      refine ⟨key l, hlt l, ?_⟩
      rw [ite_eq_left h, ← hl', ite_eq_left hp]
    · by_cases hp : (π.symm l).val < r
      · rcases habs with ⟨κ', hκ'G, -, heq⟩ | hsing
        · refine ⟨κ', hκ'G, ?_⟩
          rw [heq, ← hl', ite_eq_left hp, h]
        · have hl2 := hsing l h
          rw [hl2] at hp
          omega
      · refine ⟨κ, by rw [← h]; exact hlt l, ?_⟩
        rw [ite_eq_right (lt_irrefl κ), ← hl', ite_eq_right hp, h]
    · have hp : ¬ (π.symm l).val < r := by
        have := hord (π ⟨r, hr⟩) l (by rw [hκ]; exact h)
        omega
      refine ⟨key l, hlt l, ?_⟩
      rw [ite_eq_right (by omega), ← hl', ite_eq_right hp]
  · intro hU
    obtain ⟨κ', -, hκ'', heq⟩ := hin z hU
    by_cases hne : κ' = κ
    · subst hne
      refine ⟨π ⟨r, hr⟩, ?_⟩
      rw [hQ, hpj, hκ, heq]
      simp
    · have hκ'0 : κ' < G0 := hκ''.resolve_left hne
      obtain ⟨l, hl⟩ := hwit κ' hκ'0
      have hiff : (π.symm l).val < r ↔ κ' < κ := by
        rcases lt_or_gt_of_ne hne with h | h
        · have := hord l (π ⟨r, hr⟩) (by rw [hl, hκ]; exact h)
          exact ⟨fun _ => h, fun _ => by omega⟩
        · have := hord (π ⟨r, hr⟩) l (by rw [hl, hκ]; exact h)
          exact ⟨fun h' => by omega, fun h' => by omega⟩
      refine ⟨l, ?_⟩
      rw [hQ, heq, hl, if_congr hiff rfl rfl]

/-- Two robots whose cycle positions never coincide keep the run ungathered. -/
private theorem sm_ng {k : ℕ} (π : Equiv.Perm (Fin k)) (base : Fin k → ZMod 5) (e y : ZMod 5)
    (t : ℕ) (a b : Fin k) (da db : ZMod 5) (ha : base a = y + da) (hb : base b = y + db)
    (hne : ∀ x1 x2 : Bool, da + (if x1 then e else 0) ≠ db + (if x2 then e else 0)) :
    ¬ Gathered (sm_R π base e t) := by
  intro hg
  have h := hg a b
  rw [sm_R_apply, sm_R_apply] at h
  have h2 := add_left_cancel h
  simp only [sm_Q, ha, hb, add_assoc] at h2
  have h3 := add_left_cancel h2
  by_cases h1 : (π.symm a).val < t % k <;> by_cases h1' : (π.symm b).val < t % k
  · exact hne true true (by simpa [h1, h1'] using h3)
  · exact hne true false (by simpa [h1, h1'] using h3)
  · exact hne false true (by simpa [h1, h1'] using h3)
  · exact hne false false (by simpa [h1, h1'] using h3)

/-- Assemble an `Execution` for axes with no multiplicity detection (`hm`), sequential scheduler
(`hs`) and round-robin order (`ho`) on a ring with `3 ≤ n` (`hn`), starting from `start` and
following `sm_run` under the round-robin order `π` and orientations `o`. If `hng` says no
configuration of that run is ever gathered, the assembled execution does not gather. -/
private theorem sm_exec (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) {n : ℕ} (hn : 3 ≤ n) (start : (k : ℕ) → Fin k → ZMod n)
    (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots)) (o : ℕ → Bool)
    (hng : ∀ t, ¬ Gathered (sm_run alg hk π (start alg.robots) o t)) :
    ∃ e : Execution axes ⟨n, hn, start⟩ alg, ¬ Gathers e.pos := by
  exact Shared.IfwExecCommon.exec_of_run axes hm hs ho alg hn start hk π o
    (sm_run alg hk π (start alg.robots) o) rfl (sm_run_succ alg hk π (start alg.robots) o) hng

/-! ## Case P: node `y+4` holds one robot (rotation by `+1`) -/

/-- Group code for Case P, from the offset `d` of a robot from the hole `y` and the flag `b`
marking the distinguished robot at `y + 2`: offset `1` gives group `0`, offset `3` gives group
`1`, the distinguished robot gives group `2`, offset `4` gives group `3`, and every other case
gives group `4`. -/
def keyP (d : ZMod 5) (b : Bool) : ℕ :=
  if d = 1 then 0 else if d = 3 then 1 else if b then 2 else if d = 4 then 3 else 4

/-- The offset from the hole `y` of each Case P group: group `0` sits at offset `1`, group `1`
at offset `3`, group `2` at offset `2`, group `3` at offset `4`, and any other group index also
at offset `2`. This inverts `keyP` on the offsets `keyP` distinguishes. -/
def ndP : ℕ → ZMod 5
  | 0 => 1
  | 1 => 3
  | 2 => 2
  | 3 => 4
  | _ => 2

/-- Orientation for Case P, chosen by group: group `1` uses the parameter `s`, group `3` uses
`false`, and every other group uses `true`. -/
def oriP (s : Bool) : ℕ → Bool
  | 1 => s
  | 3 => false
  | _ => true

/-- Case P: on the 5-ring with hole `y`, where `hk` gives at least five robots, `hh` says no
robot starts on `y`, `hpop` says every other node is occupied, `ha2` singles out a robot `a2` at
`y + 2`, and `h4` says `y + 4` holds exactly one robot. Given the responses `h0`, `h1`, `hD` of
`alg` to the endpoint views and `hS`, saying the centre view `S` does not stay, this produces a
positivity fact `hk0`, a round-robin order `π` and orientations `o` such that the resulting
`sm_run` is never gathered. -/
private theorem sm_caseP (alg : RingProgram) (hk : 5 ≤ alg.robots)
    (c : Fin alg.robots → ZMod 5) (y : ZMod 5) (hh : ∀ j, c j ≠ y)
    (hpop : ∀ x, x ≠ y → ∃ j, c j = x) (a2 : Fin alg.robots) (ha2 : c a2 = y + 2)
    (h4 : ∀ i j, c i = y + 4 → c j = y + 4 → i = j)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .fwd)
    (h1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd)
    (hD : alg.move 5 (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd)
    (hS : alg.move 5 (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) ≠ .stay) :
    ∃ (hk0 : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots)) (o : ℕ → Bool),
      ∀ t, ¬ Gathered (sm_run alg hk0 π c o t) := by
  have hk0 : 0 < alg.robots := by omega
  have hk1 : 1 < alg.robots := by omega
  have hh0 : alg.move 5 (fun z : ZMod 5 => if z ≠ -1 then 1 else 0) = .fwd := by
    rw [← h0]
    congr 1
    funext z
    by_cases h : z = -1 <;> simp [h]
  have hne (d : ZMod 5) (hd : d ≠ 0) : y + d ≠ y := fun h =>
    hd (add_left_cancel (h.trans (add_zero y).symm))
  have hoff (j : Fin alg.robots) (d : ZMod 5) (h : c j = y + d) : c j - y = d := by
    rw [h]; ring
  obtain ⟨j1, hj1⟩ := hpop (y + 1) (hne 1 (by decide))
  obtain ⟨j3, hj3⟩ := hpop (y + 3) (hne 3 (by decide))
  obtain ⟨j4, hj4⟩ := hpop (y + 4) (hne 4 (by decide))
  obtain ⟨key, hkey⟩ : ∃ key : Fin alg.robots → ℕ,
      ∀ j, key j = keyP (c j - y) (decide (j = a2)) := ⟨_, fun _ => rfl⟩
  obtain ⟨π, hord⟩ : ∃ π : Equiv.Perm (Fin alg.robots),
      ∀ i j, key i < key j → (π.symm i).val < (π.symm j).val := ⟨Tuple.sort key, cv_place_lt key⟩
  obtain ⟨s, hsdef⟩ : ∃ s : Bool,
      s = decide (alg.move 5 (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .fwd) :=
    ⟨_, rfl⟩
  obtain ⟨o, hodef⟩ : ∃ o : ℕ → Bool, ∀ t, o t = oriP s (key (ta_act alg.robots hk0 π t)) :=
    ⟨_, fun _ => rfl⟩
  have hbase : ∀ l, c l = y + ndP (key l) := by
    intro l
    have hd : c l - y ≠ 0 := sub_ne_zero.mpr (hh l)
    have hb : decide (l = a2) = true → c l - y = 2 := fun h => by
      rw [of_decide_eq_true h, ha2]; ring
    rw [hkey, (by decide : ∀ d : ZMod 5, d ≠ 0 → ∀ b : Bool, (b = true → d = 2) →
      ndP (keyP d b) = d) _ hd _ hb]
    ring
  have hlt : ∀ l, key l < 5 := fun l => by
    rw [hkey]; exact (by decide : ∀ (d : ZMod 5) (b : Bool), keyP d b < 5) _ _
  have hj4a2 : decide (j4 = a2) = false := decide_eq_false fun h => by
    rw [h, ha2] at hj4
    exact absurd (add_left_cancel hj4) (by decide)
  have ha2a2 : decide (a2 = a2) = true := decide_eq_true rfl
  have hwit : ∀ κ' < 4, ∃ l, key l = κ' := by
    intro κ' hκ'
    interval_cases κ'
    · exact ⟨j1, by rw [hkey, hoff j1 1 hj1]; exact (by decide : ∀ b, keyP 1 b = 0) _⟩
    · exact ⟨j3, by rw [hkey, hoff j3 3 hj3]; exact (by decide : ∀ b, keyP 3 b = 1) _⟩
    · exact ⟨a2, by rw [hkey, hoff a2 2 ha2, ha2a2]; decide⟩
    · exact ⟨j4, by rw [hkey, hoff j4 4 hj4, hj4a2]; decide⟩
  have hs2 : ∀ l, key l = 2 → l = a2 := fun l hl => by
    rw [hkey] at hl
    exact of_decide_eq_true
      ((by decide : ∀ (d : ZMod 5) (b : Bool), keyP d b = 2 → b = true) _ _ hl)
  have hs3 : ∀ l, key l = 3 → c l = y + 4 := fun l hl => by
    rw [hkey] at hl
    exact sub_eq_iff_eq_add'.mp
      ((by decide : ∀ (d : ZMod 5) (b : Bool), keyP d b = 3 → d = 4) _ _ hl)
  have hmv : ∀ r (hr : r < alg.robots), (sign (oriP s (key (π ⟨r, hr⟩))) : ZMod 5) *
      (alg.move 5 (view .none (sm_Q π c 1 r) (sm_Q π c 1 r (π ⟨r, hr⟩))
        (oriP s (key (π ⟨r, hr⟩))))).delta = 1 := by
    intro r hr
    have hl := hlt (π ⟨r, hr⟩)
    generalize hκ : key (π ⟨r, hr⟩) = κ at hl ⊢
    interval_cases κ
    · rw [show oriP s 0 = true from rfl, sm_view π key 5 4 0 ndP y 1 c hbase hwit hord hlt r hr
        hκ true (fun z => z ≠ -1) (Or.inl (by decide)) (by decide) (by decide), hh0]
      decide
    · have hv : ∀ o, view .none (sm_Q π c 1 r) (sm_Q π c 1 r (π ⟨r, hr⟩)) o =
          fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0 := by
        intro o
        cases o
        · exact sm_view π key 5 4 1 ndP y 1 c hbase hwit hord hlt r hr hκ false
            (fun z => z = -1 ∨ z = 0 ∨ z = 1) (Or.inl (by decide)) (by decide) (by decide)
        · exact sm_view π key 5 4 1 ndP y 1 c hbase hwit hord hlt r hr hκ true
            (fun z => z = -1 ∨ z = 0 ∨ z = 1) (Or.inl (by decide)) (by decide) (by decide)
      rw [show oriP s 1 = s from rfl, hv, hsdef]
      cases hm : alg.move 5 (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0)
      · exact absurd hm hS
      · decide
      · decide
    · rw [show oriP s 2 = true from rfl, sm_view π key 5 4 2 ndP y 1 c hbase hwit hord hlt r hr
        hκ true (fun z => z = 0 ∨ z = 2) (Or.inr fun l hl => (hs2 l hl).trans (hs2 _ hκ).symm)
        (by decide) (by decide), hD]
      decide
    · rw [show oriP s 3 = false from rfl, sm_view π key 5 4 3 ndP y 1 c hbase hwit hord hlt r hr
        hκ false (fun z => z = 0 ∨ z = 1 ∨ z = 2)
        (Or.inr fun l hl => h4 _ _ (hs3 l hl) (hs3 _ hκ)) (by decide) (by decide), h1]
      decide
    · rw [show oriP s 4 = true from rfl, sm_view π key 5 4 4 ndP y 1 c hbase hwit hord hlt r hr
        hκ true (fun z => z ≠ -1) (Or.inl (by decide)) (by decide) (by decide), hh0]
      decide
  refine ⟨hk0, π, o, fun t => ?_⟩
  have hrun := sm_phase alg hk0 hk1 π c o c 1 0 t
    (fun t' _ _ => by
      rw [hodef]
      exact hmv (t' % alg.robots) (Nat.mod_lt _ hk0))
    (by funext j; simp [sm_run, sm_R, cv_flips]) t (Nat.zero_le t) le_rfl
  rw [hrun]
  exact sm_ng π c 1 y t j1 j3 1 3 hj1 hj3 (by decide)

/-! ## Case Q: node `y+4` holds two robots or more (prefix, then rotation by `-1`) -/

/-- Group code for Case Q, from the offset `d` of a robot from the hole `y` and the flags `b4`
and `b2` marking the distinguished robots at `y + 4` and `y + 2`: offset `1` gives group `0`,
offset `3` gives group `1`, `b4` gives group `2`, `b2` gives group `3`, offset `4` gives group
`4`, and every other case gives group `5`. -/
def keyQ (d : ZMod 5) (b4 b2 : Bool) : ℕ :=
  if d = 1 then 0 else if d = 3 then 1 else if b4 then 2 else if b2 then 3 else
    if d = 4 then 4 else 5

/-- The `c`-phase offset from the hole `y` of each Case Q group: group `0` sits at offset `1`,
group `1` at offset `3`, group `2` at offset `4`, group `3` at offset `2`, group `4` at offset
`4`, and any other group index also at offset `2`. -/
def ndQc : ℕ → ZMod 5
  | 0 => 1
  | 1 => 3
  | 2 => 4
  | 3 => 2
  | 4 => 4
  | _ => 2

/-- The `b`-phase offset from the hole `y` of each Case Q group: group `0` sits at offset `3`,
group `1` at offset `3`, group `2` at offset `4`, group `3` at offset `2`, group `4` at offset
`4`, and any other group index also at offset `2`. It agrees with `ndQc` on every group except
group `0`. -/
def ndQb : ℕ → ZMod 5
  | 0 => 3
  | 1 => 3
  | 2 => 4
  | 3 => 2
  | 4 => 4
  | _ => 2

def oriQ (s : Bool) : ℕ → Bool
  | 2 => true
  | 3 => true
  | 4 => false
  | _ => s

private theorem sm_ndQ (κ : ℕ) (h : κ ≠ 0) : ndQc κ = ndQb κ := by
  rcases κ with _ | _ | _ | _ | _ | _ | κ
  · exact absurd rfl h
  all_goals rfl

private theorem sm_caseQ (alg : RingProgram) (hk : 5 ≤ alg.robots)
    (c : Fin alg.robots → ZMod 5) (y : ZMod 5) (hh : ∀ j, c j ≠ y)
    (hpop : ∀ x, x ≠ y → ∃ j, c j = x) (a2 : Fin alg.robots) (ha2 : c a2 = y + 2)
    (a4 b4 : Fin alg.robots) (hab : a4 ≠ b4) (ha4 : c a4 = y + 4) (hb4 : c b4 = y + 4)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .fwd)
    (h1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd)
    (hD' : alg.move 5 (fun z => if z = 0 ∨ z = -2 then 1 else 0) = .bwd)
    (hS : alg.move 5 (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) ≠ .stay) :
    ∃ (hk0 : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots)) (o : ℕ → Bool),
      ∀ t, ¬ Gathered (sm_run alg hk0 π c o t) := by
  have hk0 : 0 < alg.robots := by omega
  have hk1 : 1 < alg.robots := by omega
  have hh0 : alg.move 5 (fun z : ZMod 5 => if z ≠ -1 then 1 else 0) = .fwd := by
    rw [← h0]
    congr 1
    funext z
    by_cases h : z = -1 <;> simp [h]
  have hne (d : ZMod 5) (hd : d ≠ 0) : y + d ≠ y := fun h =>
    hd (add_left_cancel (h.trans (add_zero y).symm))
  have hoff (j : Fin alg.robots) (d : ZMod 5) (h : c j = y + d) : c j - y = d := by
    rw [h]; ring
  have hdist (i j : Fin alg.robots) (d d' : ZMod 5) (hi : c i = y + d) (hj : c j = y + d')
      (hdd : d ≠ d') : i ≠ j := by
    rintro rfl
    exact hdd (add_left_cancel (hi.symm.trans hj))
  obtain ⟨j1, hj1⟩ := hpop (y + 1) (hne 1 (by decide))
  obtain ⟨j3, hj3⟩ := hpop (y + 3) (hne 3 (by decide))
  obtain ⟨key, hkey⟩ : ∃ key : Fin alg.robots → ℕ,
      ∀ j, key j = keyQ (c j - y) (decide (j = a4)) (decide (j = a2)) := ⟨_, fun _ => rfl⟩
  obtain ⟨π, hord⟩ : ∃ π : Equiv.Perm (Fin alg.robots),
      ∀ i j, key i < key j → (π.symm i).val < (π.symm j).val := ⟨Tuple.sort key, cv_place_lt key⟩
  have hbaseC : ∀ l, c l = y + ndQc (key l) := by
    intro l
    have hd : c l - y ≠ 0 := sub_ne_zero.mpr (hh l)
    have hb4' : decide (l = a4) = true → c l - y = 4 := fun h => by
      rw [of_decide_eq_true h, ha4]; ring
    have hb2' : decide (l = a2) = true → c l - y = 2 := fun h => by
      rw [of_decide_eq_true h, ha2]; ring
    rw [hkey, (by decide : ∀ d : ZMod 5, d ≠ 0 → ∀ b4 b2 : Bool, (b4 = true → d = 4) →
      (b2 = true → d = 2) → ndQc (keyQ d b4 b2) = d) _ hd _ _ hb4' hb2']
    ring
  have hlt : ∀ l, key l < 6 := fun l => by
    rw [hkey]; exact (by decide : ∀ (d : ZMod 5) (b4 b2 : Bool), keyQ d b4 b2 < 6) _ _ _
  have hk_j1 : key j1 = 0 := by
    rw [hkey, hoff j1 1 hj1]; exact (by decide : ∀ b4 b2, keyQ 1 b4 b2 = 0) _ _
  have hk_j3 : key j3 = 1 := by
    rw [hkey, hoff j3 3 hj3]; exact (by decide : ∀ b4 b2, keyQ 3 b4 b2 = 1) _ _
  have hk_a4 : key a4 = 2 := by
    have h' : decide (a4 = a4) = true := decide_eq_true rfl
    rw [hkey, hoff a4 4 ha4, h']; exact (by decide : ∀ b2, keyQ 4 true b2 = 2) _
  have hk_a2 : key a2 = 3 := by
    have h' : decide (a2 = a2) = true := decide_eq_true rfl
    have h'' : decide (a2 = a4) = false :=
      decide_eq_false (hdist a2 a4 2 4 ha2 ha4 (by decide))
    rw [hkey, hoff a2 2 ha2, h', h'']; decide
  have hk_b4 : key b4 = 4 := by
    have h' : decide (b4 = a4) = false := decide_eq_false (Ne.symm hab)
    have h'' : decide (b4 = a2) = false :=
      decide_eq_false (hdist b4 a2 4 2 hb4 ha2 (by decide))
    rw [hkey, hoff b4 4 hb4, h', h'']; decide
  have hwit : ∀ κ' < 5, ∃ l, key l = κ' := by
    intro κ' hκ'
    interval_cases κ'
    · exact ⟨j1, hk_j1⟩
    · exact ⟨j3, hk_j3⟩
    · exact ⟨a4, hk_a4⟩
    · exact ⟨a2, hk_a2⟩
    · exact ⟨b4, hk_b4⟩
  have hs2 : ∀ l, key l = 2 → l = a4 := fun l hl => by
    rw [hkey] at hl
    exact of_decide_eq_true
      ((by decide : ∀ (d : ZMod 5) (b4 b2 : Bool), keyQ d b4 b2 = 2 → b4 = true) _ _ _ hl)
  have hs3 : ∀ l, key l = 3 → l = a2 := fun l hl => by
    rw [hkey] at hl
    exact of_decide_eq_true
      ((by decide : ∀ (d : ZMod 5) (b4 b2 : Bool), keyQ d b4 b2 = 3 → b2 = true) _ _ _ hl)
  have hsome : ∃ t, ∃ j, (π.symm j).val = t ∧ 1 ≤ key j :=
    ⟨_, j3, rfl, by rw [hk_j3]⟩
  obtain ⟨T, ⟨q, hq, hq1⟩, hTmin⟩ : ∃ T, (∃ j, (π.symm j).val = T ∧ 1 ≤ key j) ∧
      ∀ t < T, ¬ ∃ j, (π.symm j).val = t ∧ 1 ≤ key j :=
    ⟨Nat.find hsome, Nat.find_spec hsome, fun t ht => Nat.find_min hsome ht⟩
  have hTk : T < alg.robots := hq ▸ (π.symm q).isLt
  have hcut : ∀ j, (π.symm j).val < T ↔ key j = 0 := by
    intro j
    constructor
    · intro h
      by_contra h'
      exact hTmin _ h ⟨j, rfl, by omega⟩
    · intro h
      have := hord j q (by omega)
      omega
  obtain ⟨s, hsdef⟩ : ∃ s : Bool,
      s = decide (alg.move 5 (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .bwd) :=
    ⟨_, rfl⟩
  obtain ⟨o, hodef⟩ : ∃ o : ℕ → Bool, ∀ t,
      o t = if t < T then true else oriQ s (key (ta_act alg.robots hk0 π t)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin alg.robots → ZMod 5, ∀ l, B l = y + ndQb (key l) :=
    ⟨_, fun _ => rfl⟩
  have hmv1 : ∀ r (hr : r < alg.robots), key (π ⟨r, hr⟩) = 0 → (sign true : ZMod 5) *
      (alg.move 5 (view .none (sm_Q π c 1 r) (sm_Q π c 1 r (π ⟨r, hr⟩)) true)).delta = 1 := by
    intro r hr hκ
    rw [sm_view π key 6 5 0 ndQc y 1 c hbaseC hwit hord hlt r hr hκ true (fun z => z ≠ -1)
      (Or.inl (by decide)) (by decide) (by decide), hh0]
    decide
  have hmv2 : ∀ r (hr : r < alg.robots), (sign (oriQ s (key (π ⟨r, hr⟩))) : ZMod 5) *
      (alg.move 5 (view .none (sm_Q π B (-1) r) (sm_Q π B (-1) r (π ⟨r, hr⟩))
        (oriQ s (key (π ⟨r, hr⟩))))).delta = -1 := by
    intro r hr
    have hl := hlt (π ⟨r, hr⟩)
    generalize hκ : key (π ⟨r, hr⟩) = κ at hl ⊢
    interval_cases κ
    · have hv : ∀ o, view .none (sm_Q π B (-1) r) (sm_Q π B (-1) r (π ⟨r, hr⟩)) o =
          fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0 := by
        intro o
        cases o
        · exact sm_view π key 6 5 0 ndQb y (-1) B hB hwit hord hlt r hr hκ false
            (fun z => z = -1 ∨ z = 0 ∨ z = 1) (Or.inl (by decide)) (by decide) (by decide)
        · exact sm_view π key 6 5 0 ndQb y (-1) B hB hwit hord hlt r hr hκ true
            (fun z => z = -1 ∨ z = 0 ∨ z = 1) (Or.inl (by decide)) (by decide) (by decide)
      rw [show oriQ s 0 = s from rfl, hv, hsdef]
      cases hm : alg.move 5 (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0)
      · exact absurd hm hS
      · decide
      · decide
    · have hv : ∀ o, view .none (sm_Q π B (-1) r) (sm_Q π B (-1) r (π ⟨r, hr⟩)) o =
          fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0 := by
        intro o
        cases o
        · exact sm_view π key 6 5 1 ndQb y (-1) B hB hwit hord hlt r hr hκ false
            (fun z => z = -1 ∨ z = 0 ∨ z = 1) (Or.inl (by decide)) (by decide) (by decide)
        · exact sm_view π key 6 5 1 ndQb y (-1) B hB hwit hord hlt r hr hκ true
            (fun z => z = -1 ∨ z = 0 ∨ z = 1) (Or.inl (by decide)) (by decide) (by decide)
      rw [show oriQ s 1 = s from rfl, hv, hsdef]
      cases hm : alg.move 5 (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0)
      · exact absurd hm hS
      · decide
      · decide
    · rw [show oriQ s 2 = true from rfl, sm_view π key 6 5 2 ndQb y (-1) B hB hwit hord hlt r hr
        hκ true (fun z => z = 0 ∨ z = -2) (Or.inr fun l hl => (hs2 l hl).trans (hs2 _ hκ).symm)
        (by decide) (by decide), hD']
      decide
    · rw [show oriQ s 3 = true from rfl, sm_view π key 6 5 3 ndQb y (-1) B hB hwit hord hlt r hr
        hκ true (fun z => z = 0 ∨ z = 1 ∨ z = 2)
        (Or.inr fun l hl => (hs3 l hl).trans (hs3 _ hκ).symm) (by decide) (by decide), h1]
      decide
    · rw [show oriQ s 4 = false from rfl, sm_view π key 6 5 4 ndQb y (-1) B hB hwit hord hlt r
        hr hκ false (fun z => z ≠ -1) (Or.inl (by decide)) (by decide) (by decide), hh0]
      decide
    · have hv : ∀ o, view .none (sm_Q π B (-1) r) (sm_Q π B (-1) r (π ⟨r, hr⟩)) o =
          fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0 := by
        intro o
        cases o
        · exact sm_view π key 6 5 5 ndQb y (-1) B hB hwit hord hlt r hr hκ false
            (fun z => z = -1 ∨ z = 0 ∨ z = 1) (Or.inl (by decide)) (by decide) (by decide)
        · exact sm_view π key 6 5 5 ndQb y (-1) B hB hwit hord hlt r hr hκ true
            (fun z => z = -1 ∨ z = 0 ∨ z = 1) (Or.inl (by decide)) (by decide) (by decide)
      rw [show oriQ s 5 = s from rfl, hv, hsdef]
      cases hm : alg.move 5 (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0)
      · exact absurd hm hS
      · decide
      · decide
  have hph1 : ∀ t, t ≤ T → sm_run alg hk0 π c o t = sm_R π c 1 t := fun t ht =>
    sm_phase alg hk0 hk1 π c o c 1 0 T
      (fun t' _ ht' => by
        have hr : t' % alg.robots = t' := Nat.mod_eq_of_lt (by omega)
        have hκ : key (π ⟨t' % alg.robots, Nat.mod_lt _ hk0⟩) = 0 := by
          apply (hcut _).mp
          rw [Equiv.symm_apply_apply]
          show t' % alg.robots < T
          rw [hr]
          exact ht'
        rw [hodef, ite_eq_left ht']
        exact hmv1 (t' % alg.robots) (Nat.mod_lt _ hk0) hκ)
      (by funext j; simp [sm_run, sm_R, cv_flips]) t (Nat.zero_le t) ht
  have hTeq : sm_run alg hk0 π c o T = sm_R π B (-1) T := by
    rw [hph1 T le_rfl]
    funext j
    simp only [sm_R, cv_flips, Nat.div_eq_of_lt hTk, Nat.mod_eq_of_lt hTk, zero_add]
    by_cases hp : (π.symm j).val < T
    · rw [ite_eq_left hp, hbaseC, hB, (hcut j).mp hp]
      simp only [ndQc, ndQb, Nat.cast_one]
      ring
    · rw [ite_eq_right hp, hbaseC, hB, sm_ndQ _ (fun h => hp ((hcut j).mpr h))]
      simp
  have hph2 : ∀ t, T ≤ t → sm_run alg hk0 π c o t = sm_R π B (-1) t := fun t ht =>
    sm_phase alg hk0 hk1 π c o B (-1) T t
      (fun t' ht' _ => by
        rw [hodef, ite_eq_right (by omega)]
        exact hmv2 (t' % alg.robots) (Nat.mod_lt _ hk0))
      hTeq t ht le_rfl
  have ha4B : B a4 = y + 4 := by rw [hB, hk_a4]; rfl
  have ha2B : B a2 = y + 2 := by rw [hB, hk_a2]; rfl
  refine ⟨hk0, π, o, fun t => ?_⟩
  rcases le_total t T with ht | ht
  · rw [hph1 t ht]
    exact sm_ng π c 1 y t a4 a2 4 2 ha4 ha2 (by decide)
  · rw [hph2 t ht]
    exact sm_ng π B (-1) y t a4 a2 4 2 ha4B ha2B (by decide)

/-- **Forced case, the centre view moves**: `T`, `D` forced toward, `E'` not `bwd`, and the centre view
`S = {-1,0,1}` does not answer `stay`. -/
theorem fiveFour_eitoFr_sMove (axes : GatherAxes) (hm : axes.multiplicity = .none)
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
    (hS : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) ≠ .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨n, hn, start⟩ := w
  dsimp only at h5 hc h0 h1 hD hD' hS
  subst n
  obtain ⟨y, hh, hpop⟩ := hc
  have hne (d : ZMod 5) (hd : d ≠ 0) : y + d ≠ y := fun h =>
    hd (add_left_cancel (h.trans (add_zero y).symm))
  obtain ⟨a2, ha2⟩ := hpop (y + 2) (hne 2 (by decide))
  by_cases h4 : ∃ i j, i ≠ j ∧ start alg.robots i = y + 4 ∧ start alg.robots j = y + 4
  · obtain ⟨a4, b4, hab, ha4, hb4⟩ := h4
    obtain ⟨hk0, π, o, hng'⟩ := sm_caseQ alg hk (start alg.robots) y hh hpop a2 ha2 a4 b4 hab
      ha4 hb4 h0 h1 hD' hS
    exact sm_exec axes hm hs ho alg hn start hk0 π o hng'
  · obtain ⟨hk0, π, o, hng'⟩ := sm_caseP alg hk (start alg.robots) y hh hpop a2 ha2
      (fun i j hi hj => by_contra fun hij => h4 ⟨i, j, hij, hi, hj⟩) h0 h1 hD hS
    exact sm_exec axes hm hs ho alg hn start hk0 π o hng'

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
