module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HolenearSpinstepCommon
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HolenearBefore

@[expose] public section

/-!
# The 5-ring tower start, the pair robots step away, AllHoleNear: ends forced into the hole, two robots on 1

Piece of hub task 1444 (`RingRRUC.fiveTower_moveA_allHoleNear`, [Navarra2025Oblivious] Theorem
III.3, p.5).  Same start and start-view hypotheses as `fiveTower_moveA_allHoleNear`; the four-node
views are now fully fixed: an END robot (next to the hole) always moves into the hole
(`F1p = {0,1,2,3}` gives `bwd`, `F1m = {0,2,3,4}` gives `fwd`) and an INNER robot always moves to
the end on its side (`F2p = {0,1,2,4}` gives `bwd`, `F2m = {0,1,3,4}` gives `fwd`); at least two
robots start on `1`.  The other subcases (an end can step away, or one robot on `1`) are proved in
`FiveTowerMoveAAllHoleNear.lean` (`ahn_rotation`).  Views of three consecutive nodes, of two
nodes, of one node and of all five nodes are unconstrained.

| Source | Lean name | Status |
| --- | --- | --- |
| Navarra2025Oblivious, Theorem III.3, p. 5 | `fiveTower_moveA_allHoleNear_forced` | PROVED (the forced-end subcase) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- For `g : Fin k → Fin m`, there is a permutation `π` of `Fin k` ordering the indices by the value of `g`: whenever `g (π i) < g (π j)`, then `i < j`. Equal values of `g` impose no order constraint. -/
private theorem f1552_group_order {k m : ℕ} (g : Fin k → Fin m) :
    ∃ π : Equiv.Perm (Fin k), ∀ i j, g (π i) < g (π j) → i < j := by
  classical
  induction k with
  | zero =>
    refine ⟨Equiv.refl _, ?_⟩
    intro i
    exact Fin.elim0 i
  | succ k ih =>
    have hex : ∃ v : ℕ, ∃ i : Fin (k + 1), (g i).val = v :=
      ⟨(g 0).val, 0, rfl⟩
    obtain ⟨m, hm⟩ := Nat.find_spec hex
    have hmin (i : Fin (k + 1)) : g m ≤ g i := by
      change (g m).val ≤ (g i).val
      rw [hm]
      exact Nat.find_min' hex ⟨i, rfl⟩
    let s : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 m
    have hs0 : s 0 = m := by simp [s]
    obtain ⟨q, hq⟩ := ih (fun i => g (s i.succ))
    let extendFun (f : Fin k → Fin k) (i : Fin (k + 1)) : Fin (k + 1) :=
      Fin.cases (motive := fun _ => Fin (k + 1)) 0 (fun j => (f j).succ) i
    let q' : Equiv.Perm (Fin (k + 1)) :=
      { toFun := extendFun q
        invFun := extendFun q.symm
        left_inv := by
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [extendFun]
          · simp [extendFun]
        right_inv := by
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [extendFun]
          · simp [extendFun] }
    have hq0 : q' 0 = 0 := by
      change extendFun q 0 = 0
      simp [extendFun]
    have hqs (i : Fin k) : q' i.succ = (q i).succ := by
      change extendFun q i.succ = (q i).succ
      simp [extendFun]
    refine ⟨q'.trans s, ?_⟩
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro h
        exact (lt_irrefl _ h).elim
      · intro _
        exact Nat.succ_pos _
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro h
        simp only [Equiv.trans_apply, hq0, hs0] at h
        exact (not_lt_of_ge (hmin _) h).elim
      · intro h
        simp only [Equiv.trans_apply, hqs] at h
        exact Nat.succ_lt_succ (hq i j h)

/-- Given `π` satisfying `hπ`, the order of two distinct groups is the same in the permutation rank as in `g`: for `j a : Fin k` with `hne : g j ≠ g a`, `(π.symm j).val < (π.symm a).val` if and only if `g j < g a`. -/
private theorem f1552_group_before {k m : ℕ} (g : Fin k → Fin m) (π : Equiv.Perm (Fin k))
    (hπ : ∀ i j, g (π i) < g (π j) → i < j)
    {j a : Fin k} (hne : g j ≠ g a) :
    (π.symm j).val < (π.symm a).val ↔ g j < g a :=
  Shared.HolenearBefore.group_before_of_lt g π hπ hne

/-- Group 0 contains the first robot. Its virtual starting node is 3. -/
def f1552_base (n : ℕ) (a : Fin 4) : ZMod n :=
  if a = 0 then 3 else if a = 1 then 1 else if a = 2 then 0 else 3

/-- The relative offset `d` from group `ga` to another group `gb ≠ ga`, measured from their virtual starting nodes `f1552_base n gb` and `f1552_base n ga`, with `1` added when `gb < ga` (that group has already stepped forward). -/
abbrev f1552_other (n : ℕ) (ga : Fin 4) (d : ZMod n) : Prop :=
  ∃ gb : Fin 4, gb ≠ ga ∧ f1552_base n gb + (if gb < ga then 1 else 0) - f1552_base n ga = d

/-- Whether the relative offset `d` from the active robot is occupied: `d = 0` for the active robot itself, `d = 1` when `moved = true` for a robot of the same group that has already stepped forward, or `f1552_other n ga d` for a robot of another group. -/
abbrev f1552_seen {n : ℕ} (ga : Fin 4) (moved : Bool) (d : ZMod n) : Prop :=
  d = 0 ∨ (d = 1 ∧ moved = true) ∨ f1552_other n ga d

/-- The view indicator `ZMod n → ℕ` for group `ga`, flag `moved` and orientation `o`: `1` on the offsets listed in each case and `0` elsewhere. For `ga = 0` the set is `{0, 2, 3}`; for `ga = 3` it is `{0, 1, 3, 4}` when `o` is true and `{0, 1, 2, 4}` otherwise; for the remaining groups it is every `z` when `moved` is true, and `{0, 2, 3, 4}` when `o` is true and `moved` is false, or `{0, 1, 2, 3}` when both are false. -/
def f1552_code {n : ℕ} (ga : Fin 4) (moved o : Bool) : ZMod n → ℕ :=
  if ga = 0 then fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0
  else if ga = 3 then
    if o then fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0
    else fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0
  else if moved then fun _ => 1
  else if o then fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0
  else fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0

/-- For `n = 5` and every `ga`, `moved`, `o` and `z`, subject to `moved = false` when `ga = 0`, the indicator of `f1552_seen ga moved (sign o * z)` is exactly `f1552_code ga moved o z`: the code lists precisely the seen offsets, in orientation `o`. -/
private theorem f1552_table {n : ℕ} (h5 : n = 5) :
    ∀ (ga : Fin 4) (moved o : Bool) (z : ZMod n),
      (ga = 0 → moved = false) →
      (if f1552_seen ga moved (sign o * z) then 1 else 0) = f1552_code ga moved o z := by
  subst n
  decide

/-- For `n = 5`, every group `ga` has an offset `d ≠ 0` with `f1552_other n ga d`: some other group is at a nonzero relative offset from `ga`. -/
private theorem f1552_far {n : ℕ} (h5 : n = 5) :
    ∀ ga : Fin 4, ∃ d : ZMod n, d ≠ 0 ∧ f1552_other n ga d := by
  subst n
  decide

/-- The arithmetic facts needed on the 5-ring, for `n = 5`: `1 ≠ 0`, `3 ≠ 0`, `3 ≠ 1`, and `3 + 1 = -1` in `ZMod n`. -/
private theorem f1552_nodes {n : ℕ} (h5 : n = 5) :
    (1 : ZMod n) ≠ 0 ∧ (3 : ZMod n) ≠ 0 ∧ (3 : ZMod n) ≠ 1 ∧
      (3 : ZMod n) + 1 = -(1 : ZMod n) := by
  subst n
  decide

/-- For `n = 5`, reflection of the initial occupied offsets: `-z ∈ {0, 1, 3}` if and only if `z ∈ {0, 2, 4}`. -/
private theorem f1552_initial_reflected {n : ℕ} (h5 : n = 5) :
    ∀ z : ZMod n, (-z = 0 ∨ -z = 1 ∨ -z = 3) ↔ (z = 0 ∨ z = 2 ∨ z = 4) := by
  subst n
  decide

/-- If the view of robot `j` in configuration `c`, with orientation `o`, is `V` (`hV`), and the move read from `V` is `.fwd` for `o = true` or `.bwd` for `o = false` (`ha`), then the destination of `j` is one step forward from its current node: `dest .none alg c o j = c j + 1`. -/
private theorem f1552_dest_fwd {n : ℕ} (alg : RingProgram) (c : Fin alg.robots → ZMod n)
    (j : Fin alg.robots) (o : Bool) (V : ZMod n → ℕ) (hV : view .none c (c j) o = V)
    (ha : (o = true ∧ alg.move n V = .fwd) ∨ (o = false ∧ alg.move n V = .bwd)) :
    dest .none alg c o j = c j + 1 := by
  rcases ha with ⟨rfl, ha⟩ | ⟨rfl, ha⟩
  · simp only [dest]
    rw [hV, ha]
    simp [sign, Move.delta]
  · simp only [dest]
    rw [hV, ha]
    simp [sign, Move.delta]

/-- The robot scheduled at round-robin step `t`, given `0 < k` and a permutation `π` of `Fin k`: `π` applied to the index `t % k`, i.e. the robot whose rank under `π.symm` is `t % k`. -/
def f1552_turn {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) : Fin k :=
  π ⟨t % k, Nat.mod_lt t hk⟩

/-- The rank of the robot scheduled at step `t` is the residue of `t` modulo `k`: `(π.symm (f1552_turn hk π t)).val = t % k`. -/
private theorem f1552_turn_rank {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) :
    (π.symm (f1552_turn hk π t)).val = t % k := by
  simp only [f1552_turn, Equiv.symm_apply_apply]

private theorem f1552_turn_iff {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k))
    (t : ℕ) (j : Fin k) :
    j = f1552_turn hk π t ↔ (π.symm j).val = t % k := by
  constructor
  · rintro rfl
    exact f1552_turn_rank hk π t
  · intro h
    have he : π.symm j = (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) := Fin.ext h
    simpa only [f1552_turn, Equiv.apply_symm_apply] using congrArg (fun i => π i) he

def f1552_schedule (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    ℕ → Set (Fin k) :=
  fun t => {f1552_turn hk π t}

private theorem f1552_schedule_allows (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    axes.scheduler.allows axes.order (f1552_schedule k hk π) := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.rr_schedule_allows axes hs ho k hk π

def f1552_shift (n k : ℕ) : ℕ → ZMod n :=
  Nat.rec 0 (fun t s => if t % k + 1 = k then s + 1 else s)

/-- The rotation: every activation moves the robot one step forward. -/
def f1552_vpos {n k : ℕ} (s : Fin k → ZMod n) (π : Equiv.Perm (Fin k))
    (t : ℕ) (j : Fin k) : ZMod n :=
  s j + f1552_shift n k t + (if (π.symm j).val < t % k then 1 else 0)

private theorem f1552_vpos_step {n k : ℕ} (s : Fin k → ZMod n) (hk : 0 < k) (hk1 : 1 < k)
    (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) :
    f1552_vpos s π (t + 1) j =
      if j = f1552_turn hk π t then f1552_vpos s π t j + 1 else f1552_vpos s π t j := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.rr_spin_step s hk hk1 π t j

private theorem f1552_occupied {n k : ℕ} (g : Fin k → Fin 4)
    (hsurj : Function.Surjective g) (c : Fin k → ZMod n) (a : Fin k)
    (rank : Fin k → ℕ) (cut : ℕ) (moved : Bool)
    (hmoved : moved = true ↔ ∃ j, g j = g a ∧ rank j < cut)
    (hsame : ∀ j, g j = g a → c j - c a = if rank j < cut then 1 else 0)
    (hother : ∀ j, g j ≠ g a → c j - c a =
      f1552_base n (g j) + (if g j < g a then 1 else 0) - f1552_base n (g a)) :
    ∀ x, f1552_seen (g a) moved (x - c a) ↔ ∃ j, c j = x := by
  have hcancel (j : Fin k) (x : ZMod n) (h : c j - c a = x - c a) : c j = x := by
    simpa only [sub_add_cancel] using congrArg (fun z : ZMod n => z + c a) h
  intro x
  constructor
  · rintro (hx | ⟨hx, hb⟩ | ⟨gb, hgb, hd⟩)
    · exact ⟨a, hcancel a x ((sub_self _).trans hx.symm)⟩
    · obtain ⟨j, hj, hjt⟩ := hmoved.mp hb
      exact ⟨j, hcancel j x (by rw [hsame j hj, ite_eq_left hjt, hx])⟩
    · obtain ⟨j, hj⟩ := hsurj gb
      have hne : g j ≠ g a := by rwa [hj]
      exact ⟨j, hcancel j x (by rw [hother j hne, hj, hd])⟩
  · rintro ⟨j, rfl⟩
    by_cases hj : g j = g a
    · by_cases hb : rank j < cut
      · exact Or.inr (Or.inl ⟨(hsame j hj).trans (ite_eq_left hb), hmoved.mpr ⟨j, hj, hb⟩⟩)
      · exact Or.inl ((hsame j hj).trans (ite_eq_right hb))
    · exact Or.inr (Or.inr ⟨g j, hj, (hother j hj).symm⟩)

private theorem f1552_round_occupied {n k : ℕ} (g : Fin k → Fin 4) (hsurj : Function.Surjective g)
    (hk : 0 < k) (π : Equiv.Perm (Fin k))
    (hπ : ∀ i j, g (π i) < g (π j) → i < j) (t : ℕ) (moved : Bool)
    (hmoved : moved = true ↔
      ∃ j, g j = g (f1552_turn hk π t) ∧ (π.symm j).val < t % k) :
    ∀ x, f1552_seen (g (f1552_turn hk π t)) moved
        (x - f1552_vpos (fun j => f1552_base n (g j)) π t (f1552_turn hk π t)) ↔
      ∃ j, f1552_vpos (fun j => f1552_base n (g j)) π t j = x := by
  let a := f1552_turn hk π t
  have ha : (π.symm a).val = t % k := f1552_turn_rank hk π t
  have hstay : ¬ (π.symm a).val < t % k := by
    rw [ha]
    exact lt_irrefl _
  refine f1552_occupied g hsurj (f1552_vpos (fun j => f1552_base n (g j)) π t) a
    (fun j => (π.symm j).val) (t % k) moved hmoved ?_ ?_
  · intro j hj
    simp only [f1552_vpos, ite_eq_right hstay, hj]
    by_cases hjt : (π.symm j).val < t % k
    · rw [ite_eq_left hjt]
      ring
    · rw [ite_eq_right hjt]
      ring
  · intro j hj
    have hbefore : (π.symm j).val < t % k ↔ g j < g a := by
      rw [← ha]
      exact f1552_group_before g π hπ hj
    simp only [f1552_vpos, ite_eq_right hstay, hbefore]
    ring

private theorem f1552_view {n : ℕ} (h5 : n = 5) (alg : RingProgram)
    (c : Fin alg.robots → ZMod n) (a : Fin alg.robots) (ga : Fin 4) (moved o : Bool)
    (hseen : ∀ x, f1552_seen ga moved (x - c a) ↔ ∃ j, c j = x)
    (h0 : ga = 0 → moved = false) :
    view .none c (c a) o = f1552_code ga moved o := by
  let P (x : ZMod n) : Prop := f1552_seen ga moved (x - c a)
  let _ : DecidablePred P := fun x =>
    inferInstanceAs (Decidable (f1552_seen ga moved (x - c a)))
  rw [tower5_view_indicator c P hseen (c a) o]
  funext z
  have hz : c a + sign o * z - c a = sign o * z := by ring
  change (if f1552_seen ga moved (c a + sign o * z - c a) then 1 else 0) = _
  have ht := f1552_table h5 ga moved o z h0
  rw [← hz] at ht
  exact ht

private theorem f1552_forward {n : ℕ} (h5 : n = 5) (alg : RingProgram)
    (c : Fin alg.robots → ZMod n) (a : Fin alg.robots) (ga : Fin 4) (moved : Bool)
    (hseen : ∀ x, f1552_seen ga moved (x - c a) ↔ ∃ j, c j = x)
    (h0 : ga = 0 → moved = false)
    (h3 : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hFb : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd)
    (hIb : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hF : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd)
    (hI : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd)
    (hfull : ga ≠ 0 → ga ≠ 3 → moved = true → alg.move n (fun _ => 1) ≠ .stay) :
    ∃ o, dest .none alg c o a = c a + 1 := by
  have hv (o : Bool) := f1552_view h5 alg c a ga moved o hseen h0
  by_cases g0 : ga = 0
  · let V : ZMod n → ℕ := fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0
    have he (o) : view .none c (c a) o = V := by
      simpa only [f1552_code, ite_eq_left g0, V] using hv o
    cases ha : alg.move n V with
    | stay => exact (h3 ha).elim
    | fwd => exact ⟨true, f1552_dest_fwd alg c a true V (he true) (Or.inl ⟨rfl, ha⟩)⟩
    | bwd => exact ⟨false, f1552_dest_fwd alg c a false V (he false) (Or.inr ⟨rfl, ha⟩)⟩
  · by_cases g3 : ga = 3
    · have h (o : Bool) :
          (o = true ∧ alg.move n (f1552_code ga moved o) = .fwd) ∨
          (o = false ∧ alg.move n (f1552_code ga moved o) = .bwd) := by
        cases o
        · exact Or.inr ⟨rfl, by simpa [f1552_code, g0, g3] using hIb⟩
        · exact Or.inl ⟨rfl, by simpa [f1552_code, g0, g3] using hI⟩
      exact ⟨true, f1552_dest_fwd alg c a true _ (hv true) (h true)⟩
    · cases moved
      · have h (o : Bool) :
            (o = true ∧ alg.move n (f1552_code ga false o) = .fwd) ∨
            (o = false ∧ alg.move n (f1552_code ga false o) = .bwd) := by
          cases o
          · exact Or.inr ⟨rfl, by simpa [f1552_code, g0, g3] using hFb⟩
          · exact Or.inl ⟨rfl, by simpa [f1552_code, g0, g3] using hF⟩
        exact ⟨true, f1552_dest_fwd alg c a true _ (hv true) (h true)⟩
      · let V : ZMod n → ℕ := fun _ => 1
        have he (o) : view .none c (c a) o = V := by
          simpa only [f1552_code, ite_eq_right g0, ite_eq_right g3, ↓reduceIte, V] using
            hv o
        cases ha : alg.move n V with
        | stay => exact (hfull g0 g3 rfl ha).elim
        | fwd => exact ⟨true, f1552_dest_fwd alg c a true V (he true) (Or.inl ⟨rfl, ha⟩)⟩
        | bwd => exact ⟨false, f1552_dest_fwd alg c a false V (he false) (Or.inr ⟨rfl, ha⟩)⟩

/-- **AllHoleNear, ends forced into the hole, two robots on `1`** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTower_moveA_allHoleNear_forced
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (hb2 : ∃ i j, i ≠ j ∧ w.start alg.robots i = 1 ∧ w.start alg.robots j = 1)
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hF1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd) (hF2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd)
    (hI1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd) (hI2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  obtain ⟨hall, ⟨r, i0, hri, hr, hi0⟩, _, ⟨c3, hc3⟩⟩ := hn
  obtain ⟨b1, b2, hb12, hb1, hb2⟩ := hb2
  obtain ⟨h10, h30, h31, h34⟩ := f1552_nodes h5
  let st := w.start alg.robots
  let g (j : Fin alg.robots) : Fin 4 :=
    if j = r then 0 else if st j = 1 then 1 else if st j = 0 then 2 else 3
  have hg0 (j) : g j = 0 ↔ j = r := by
    by_cases h : j = r
    · simp [g, h]
    · simp only [g, h, ↓reduceIte, iff_false]
      split_ifs <;> decide
  have hb1r : b1 ≠ r := fun e => h10 (hb1.symm.trans (e ▸ hr))
  have hb2r : b2 ≠ r := fun e => h10 (hb2.symm.trans (e ▸ hr))
  have hcr : c3 ≠ r := fun e => h30 (hc3.symm.trans (e ▸ hr))
  have gb1 : g b1 = 1 := by simp [g, hb1r, st, hb1]
  have gb2 : g b2 = 1 := by simp [g, hb2r, st, hb2]
  have hsurj : Function.Surjective g := by
    intro x
    fin_cases x
    · exact ⟨r, (hg0 r).2 rfl⟩
    · exact ⟨b1, gb1⟩
    · exact ⟨i0, by simp [g, hri.symm, st, hi0, Ne.symm h10]⟩
    · exact ⟨c3, by simp [g, hcr, st, hc3, h30, h31]⟩
  have hbase (j) (hj : j ≠ r) : f1552_base w.n (g j) = st j := by
    change f1552_base w.n (g j) = w.start alg.robots j
    rcases hall j with h | h | h
    · simp [g, f1552_base, hj, st, h, Ne.symm h10]
    · simp [g, f1552_base, hj, st, h]
    · simp [g, f1552_base, hj, st, h, h30, h31]
  have hk2 : 2 < alg.robots := by
    have h1v : b1.val ≠ r.val := fun e => hb1r (Fin.ext e)
    have h2v : b2.val ≠ r.val := fun e => hb2r (Fin.ext e)
    have h12v : b1.val ≠ b2.val := fun e => hb12 (Fin.ext e)
    have hrv := r.isLt
    have hb1v := b1.isLt
    have hb2v := b2.isLt
    omega
  have hk : 0 < alg.robots := by omega
  have hk1 : 1 < alg.robots := by omega
  obtain ⟨π, hπ⟩ := f1552_group_order g
  let rank (j : Fin alg.robots) := (π.symm j).val
  let turn := f1552_turn hk π
  have hRank (t) : rank (turn t) = t % alg.robots := f1552_turn_rank hk π t
  have hbefore (i j) (h : g i < g j) : rank i < rank j :=
    hπ (π.symm i) (π.symm j) (by simpa only [Equiv.apply_symm_apply] using h)
  have hrank : rank r = 0 := by
    by_contra hne
    have htr : turn 0 ≠ r := by
      intro he
      have hz := hRank 0
      rw [he, Nat.zero_mod] at hz
      exact hne hz
    have hlt : g r < g (turn 0) := by
      rw [(hg0 r).2 rfl]
      exact lt_of_le_of_ne (Fin.zero_le _) (Ne.symm (mt (hg0 _).1 htr))
    have h := hbefore r (turn 0) hlt
    simp only [hRank, Nat.zero_mod, Nat.not_lt_zero] at h
  have hturn0 : turn 0 = r :=
    ((f1552_turn_iff hk π 0 r).2 (hrank.trans (Nat.zero_mod _).symm)).symm
  have hg12 (t : ℕ) (ht0 : 0 < t) (ht2 : t ≤ 2) : g (turn t) = 1 := by
    have ht : rank (turn t) = t := (hRank t).trans (Nat.mod_eq_of_lt (by omega))
    have hg0' : g (turn t) ≠ 0 := by
      intro he
      rw [(hg0 _).1 he, hrank] at ht
      omega
    by_contra hg1
    have hglt : (1 : Fin 4) < g (turn t) := by
      have h0v : (g (turn t)).val ≠ 0 := fun he => hg0' (Fin.ext he)
      have h1v : (g (turn t)).val ≠ 1 := fun he => hg1 (Fin.ext he)
      change 1 < (g (turn t)).val
      omega
    have hb1t := hbefore b1 (turn t) (gb1.symm ▸ hglt)
    have hb2t := hbefore b2 (turn t) (gb2.symm ▸ hglt)
    have hne (i j : Fin alg.robots) (hij : i ≠ j) : rank i ≠ rank j :=
      fun e => hij (π.symm.injective (Fin.ext e))
    have h1r := hne b1 r hb1r
    have h2r := hne b2 r hb2r
    have h12 := hne b1 b2 hb12
    omega
  let s : Fin alg.robots → ZMod w.n := fun j => f1552_base w.n (g j)
  let spin := f1552_vpos s π
  have hspinStep (t : ℕ) (j : Fin alg.robots) :
      spin (t + 1) j = if j = turn t then spin t j + 1 else spin t j :=
    f1552_vpos_step s hk hk1 π t j
  have hspin0 (j : Fin alg.robots) : spin 0 j = s j := by
    simp [spin, f1552_vpos, f1552_shift]
  have hseen (t : ℕ) (moved : Bool)
      (hflag : moved = true ↔ ∃ j, g j = g (turn t) ∧ rank j < t % alg.robots) :
      ∀ x, f1552_seen (g (turn t)) moved (x - spin t (turn t)) ↔ ∃ j, spin t j = x :=
    f1552_round_occupied g hsurj hk π hπ t moved hflag
  have hm0 (t : ℕ) (moved : Bool)
      (hflag : moved = true ↔ ∃ j, g j = g (turn t) ∧ rank j < t % alg.robots)
      (hgt : g (turn t) = 0) : moved = false := by
    cases moved
    · rfl
    · obtain ⟨j, hj, hjt⟩ := hflag.mp rfl
      have he := ((hg0 j).1 (hj.trans hgt)).trans ((hg0 _).1 hgt).symm
      rw [he, hRank] at hjt
      exact (Nat.lt_irrefl _ hjt).elim
  have hfalse1 : false = true ↔ ∃ j, g j = g (turn 1) ∧ rank j < 1 % alg.robots := by
    constructor
    · intro h
      cases h
    · rintro ⟨j, hj, hlt⟩
      rw [Nat.mod_eq_of_lt hk1] at hlt
      have he : j = r := π.symm.injective (Fin.ext (show rank j = rank r by omega))
      rw [he, (hg0 r).2 rfl, hg12 1 (by decide) (by decide)] at hj
      exact ((show (0 : Fin 4) ≠ 1 by decide) hj).elim
  have htrue2 : true = true ↔ ∃ j, g j = g (turn 2) ∧ rank j < 2 % alg.robots := by
    refine ⟨fun _ => ⟨turn 1, ?_, ?_⟩, fun _ => rfl⟩
    · rw [hg12 1 (by decide) (by decide), hg12 2 (by decide) (by decide)]
    · rw [hRank, Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hk2]
      decide
  have hfull2 (j : Fin alg.robots) (o : Bool) : view .none (spin 2) (spin 2 j) o = fun _ => 1 := by
    have hsur : ∀ x, True ↔ ∃ j, spin 2 j = x := by
      intro x
      refine ⟨fun _ => (hseen 2 true htrue2 x).1 ?_, fun _ => trivial⟩
      have htab := f1552_table h5 (1 : Fin 4) true true (x - spin 2 (turn 2))
        (fun h => ((show (1 : Fin 4) ≠ 0 by decide) h).elim)
      rw [hg12 2 (by decide) (by decide)]
      have hcode : f1552_code (n := w.n) 1 true true (x - spin 2 (turn 2)) = 1 := by
        simp [f1552_code]
      rw [hcode] at htab
      by_contra hmiss
      have : ¬ f1552_seen (n := w.n) 1 true (sign true * (x - spin 2 (turn 2))) := by
        simpa [sign] using hmiss
      simp [this] at htab
    simpa using tower5_view_indicator (spin 2) (fun _ => True) hsur (spin 2 j) o
  have hng (t : ℕ) : ¬ Gathered (spin t) := by
    obtain ⟨moved, hflag⟩ := tower5_exists_flag
      (∃ j, g j = g (turn t) ∧ rank j < t % alg.robots)
    obtain ⟨d, hd, hother⟩ := f1552_far h5 (g (turn t))
    have hsub : spin t (turn t) + d - spin t (turn t) = d := by ring
    obtain ⟨j, hj⟩ := (hseen t moved hflag _).1
      (by rw [hsub]; exact Or.inr (Or.inr hother))
    intro hall
    have he : spin t (turn t) + d = spin t (turn t) := hj.symm.trans (hall j (turn t))
    exact hd (by rw [← hsub, he, sub_self])
  have hfirst (o : Bool) : dest .none alg st o r = -(1 : ZMod w.n) := by
    have hoccup (x : ZMod w.n) : (x = 0 ∨ x = 1 ∨ x = 3) ↔ ∃ j, st j = x := by
      constructor
      · rintro (rfl | rfl | rfl)
        exacts [⟨r, hr⟩, ⟨b1, hb1⟩, ⟨c3, hc3⟩]
      · rintro ⟨j, rfl⟩
        exact hall j
    cases o
    · have hv : view .none st (st r) false = fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0 := by
        rw [tower5_view_indicator st _ hoccup, show st r = 0 from hr]
        funext z
        simp only [sign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, zero_add,
          f1552_initial_reflected h5 z]
      simp only [dest]
      rw [hv, h2, show st r = 0 from hr]
      simp [sign, Move.delta]
    · have hv : view .none st (st r) true = fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 := by
        rw [tower5_view_indicator st _ hoccup, show st r = 0 from hr]
        simp [sign]
      simp only [dest]
      rw [hv, h1, show st r = 0 from hr]
      simp [sign, Move.delta]
  have hmove (t : ℕ) (ht : t = 1 ∨ alg.move w.n (fun _ => 1) ≠ .stay) :
      ∃ o, spin (t + 1) (turn t) = dest .none alg (spin t) o (turn t) := by
    have hlegal : ∃ o, dest .none alg (spin t) o (turn t) = spin t (turn t) + 1 := by
      rcases ht with rfl | hf
      · exact f1552_forward h5 alg _ _ _ false (hseen 1 false hfalse1) (hm0 1 false hfalse1)
          h3 hF1 hI1 hF2 hI2 (fun _ _ h => by cases h)
      · obtain ⟨moved, hflag⟩ := tower5_exists_flag
          (∃ j, g j = g (turn t) ∧ rank j < t % alg.robots)
        exact f1552_forward h5 alg _ _ _ moved (hseen t moved hflag) (hm0 t moved hflag)
          h3 hF1 hI1 hF2 hI2 (fun _ _ _ => hf)
    obtain ⟨o, ho⟩ := hlegal
    exact ⟨o, by rw [hspinStep, ite_eq_left rfl, ho]⟩
  let stop : Prop := alg.move w.n (fun _ => 1) = .stay
  let pos (t : ℕ) := if t = 0 then st else spin (if stop then min t 2 else t)
  have hzero : pos 0 = st := by simp [pos]
  have hone : pos 1 = spin 1 := by
    by_cases h : stop <;> simp [pos, h]
  have horient (t : ℕ) : ∃ o, pos (t + 1) (turn t) = dest .none alg (pos t) o (turn t) := by
    by_cases ht0 : t = 0
    · subst t
      refine ⟨true, ?_⟩
      rw [hturn0, Nat.zero_add, hone, hzero, hspinStep 0 r, ite_eq_left hturn0.symm, hspin0, hfirst true,
        show s r = 3 by simp [s, f1552_base, (hg0 r).2 rfl]]
      exact h34
    · have hnext : t + 1 ≠ 0 := Nat.succ_ne_zero _
      by_cases hf : stop
      · by_cases ht1 : t = 1
        · subst t
          obtain ⟨o, ho⟩ := hmove 1 (Or.inl rfl)
          exact ⟨o, by simpa [pos, hf] using ho⟩
        · have hmin : min t 2 = 2 := min_eq_right (by omega)
          have hmin' : min (t + 1) 2 = 2 := min_eq_right (by omega)
          refine ⟨true, ?_⟩
          have hstay : alg.move w.n (fun _ => 1) = .stay := hf
          simp only [pos, hnext, ht0, hf, hmin, hmin', ↓reduceIte, dest, hfull2, hstay, Move.delta,
            mul_zero, add_zero]
      · obtain ⟨o, ho⟩ := hmove t (Or.inr hf)
        exact ⟨o, by simpa only [pos, hnext, ht0, hf, ↓reduceIte] using ho⟩
  choose orient horient using horient
  refine ⟨⟨pos, f1552_schedule alg.robots hk π, fun t _ => orient t, by simp [pos, st], ?_, ?_,
    f1552_schedule_allows axes hs ho alg.robots hk π⟩, ?_⟩
  · intro t j hj
    change j ∈ ({turn t} : Set (Fin alg.robots)) at hj
    rw [Set.mem_singleton_iff] at hj
    rw [hj, hm]
    exact horient t
  · intro t j hj
    change j ∉ ({turn t} : Set (Fin alg.robots)) at hj
    have hne : j ≠ turn t := by simpa only [Set.mem_singleton_iff] using hj
    by_cases ht0 : t = 0
    · subst t
      rw [Nat.zero_add, hone, hspinStep 0 j, ite_eq_right hne, hspin0]
      exact hbase j (hturn0 ▸ hne)
    · have hnext : t + 1 ≠ 0 := Nat.succ_ne_zero _
      have he := hspinStep t j
      rw [ite_eq_right hne] at he
      by_cases hf : stop
      · by_cases ht1 : t = 1
        · subst t
          simpa [pos, hf] using he
        · have hmin : min t 2 = 2 := min_eq_right (by omega)
          have hmin' : min (t + 1) 2 = 2 := min_eq_right (by omega)
          simp only [pos, hnext, ht0, hf, hmin, hmin', ↓reduceIte]
      · simpa only [pos, hnext, ht0, hf, ↓reduceIte] using he
  · apply not_gathers_of_forall
    intro t
    by_cases ht : t = 0
    · subst t
      intro hg
      have h := hg b1 r
      change w.start alg.robots b1 = w.start alg.robots r at h
      exact h10 (hb1.symm.trans (h.trans hr))
    · simpa only [pos, ht, ↓reduceIte] using hng (if stop then min t 2 else t)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
