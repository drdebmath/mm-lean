module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HolenearSpinstepCommon
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HolenearBefore

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 moves, the pair robots step away: case AllHoleNear

Piece of hub task 1404 (`RingRRUC.fiveTower_moveA`, [Navarra2025Oblivious] Theorem III.3, p.5).
Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`, at
least one on `1` and on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run, chosen by the adversary; orientation free per activation).  Start views:
`V1 = {0,1,3}` (`bwd`), `V2 = {0,2,4}` (`fwd`): a pair robot steps away from its partner;
`V3 = {0,2,3}` moves (the adversary picks the side).
Case: no robot of a four-node configuration can stay; ends can move into the hole, inners only near.
WARNING: the sibling from-start theorems cannot be chained after a prefix, because the
round-robin order is fixed from round 0: build the adversary directly (closed-form positions plus
an invariant, as in `RingRRUC/FullTower.lean`, `RingRRUC/FiveTowerToggle.lean`), or prove a
continuation lemma here.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- Every assignment `g` of groups to finitely many indices admits a permutation `π` listing the indices in nondecreasing `g`-order: if `g (π i) < g (π j)`, then `i < j`. Indices in the same group may occur in any order. -/
private theorem holeNear_groupOrder {k m : ℕ} (g : Fin k → Fin m) :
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
    obtain ⟨a, ha⟩ := Nat.find_spec hex
    have hmin (i : Fin (k + 1)) : g a ≤ g i := by
      change (g a).val ≤ (g i).val
      rw [ha]
      exact Nat.find_min' hex ⟨i, rfl⟩
    let s : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 a
    have hs0 : s 0 = a := by simp [s]
    obtain ⟨q, hq⟩ := ih (fun i => g (s i.succ))
    let extend (f : Fin k → Fin k) (i : Fin (k + 1)) : Fin (k + 1) :=
      Fin.cases (motive := fun _ => Fin (k + 1)) 0 (fun j => (f j).succ) i
    let q' : Equiv.Perm (Fin (k + 1)) :=
      { toFun := extend q
        invFun := extend q.symm
        left_inv := by
          intro i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp [extend]
        right_inv := by
          intro i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp [extend] }
    have hq0 : q' 0 = 0 := by
      change extend q 0 = 0
      simp [extend]
    have hqs (i : Fin k) : q' i.succ = (q i).succ := by
      change extend q i.succ = (q i).succ
      simp [extend]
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

/-- For a permutation `π` satisfying `hπ`, the activation rank of `j` is below that of `a` exactly when `g j < g a`. The hypothesis `hne : g j ≠ g a` is needed: for indices in the same group, one rank is below the other even though neither group value is below the other. -/
private theorem holeNear_before {k m : ℕ} (g : Fin k → Fin m) (π : Equiv.Perm (Fin k))
    (hπ : ∀ i j, g (π i) < g (π j) → i < j)
    {j a : Fin k} (hne : g j ≠ g a) :
    (π.symm j).val < (π.symm a).val ↔ g j < g a :=
  Shared.HolenearBefore.group_before_of_lt g π hπ hne

/-- The first robot has virtual base `3`. The middle groups exchange order in the forced case. -/
def holeNear_base (forced : Bool) (n : ℕ) (g : Fin 4) : ZMod n :=
  if g = 0 then 3
  else if g = 1 then (if forced = true then 1 else 0)
  else if g = 2 then (if forced = true then 0 else 1)
  else 3

/-- The offset `d` from group `g` to some other group `b ≠ g`. The offset is the difference of the groups' virtual bases `holeNear_base forced n`, with `1` added for `b` when `b < g`, accounting for an earlier group having already taken its step. -/
abbrev holeNear_other (forced : Bool) (n : ℕ) (g : Fin 4) (d : ZMod n) : Prop :=
  ∃ b : Fin 4, b ≠ g ∧
    holeNear_base forced n b + (if b < g then 1 else 0) - holeNear_base forced n g = d

/-- Whether the offset `d` from the active robot's position is occupied: either `d = 0` (the active robot itself), or `d = 1` with `moved = true` (a robot in the same group that has already stepped forward), or `d` is the offset to another group via `holeNear_other`. -/
abbrev holeNear_seen {n : ℕ} (forced : Bool) (g : Fin 4) (moved : Bool)
    (d : ZMod n) : Prop :=
  d = 0 ∨ (d = 1 ∧ moved = true) ∨ holeNear_other forced n g d

/-- The indicator function for group `g` under orientation `o`, with flags `forced` and `moved`: it returns `1` at exactly the offsets prescribed by the case split on `g`, `forced`, `moved` and `o`, and `0` elsewhere. Its agreement with `holeNear_seen` is the separate statement `holeNear_table`. -/
def holeNear_code {n : ℕ} (forced : Bool) (g : Fin 4) (moved o : Bool) :
    ZMod n → ℕ :=
  if g = 0 then
    fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0
  else if g = 3 ∨ (forced = false ∧ g = 1) then
    if o then
      fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0
    else
      fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0
  else if forced = true then
    if moved then fun _ => 1
    else if o then
      fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0
    else
      fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0
  else if moved then
    if o then
      fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0
    else
      fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0
  else
    fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0

/-- On the 5-ring (`h5 : n = 5`), under the first-group condition `hfirst : g = 0 → moved = false`, the indicator of `holeNear_seen forced g moved (sign o * z)` equals `holeNear_code forced g moved o z` at every offset `z`. -/
private theorem holeNear_table {n : ℕ} (h5 : n = 5) :
    ∀ (forced : Bool) (g : Fin 4) (moved o : Bool) (z : ZMod n),
      (g = 0 → moved = false) →
      (if holeNear_seen forced g moved (sign o * z) then 1 else 0) =
        holeNear_code forced g moved o z := by
  subst n
  decide

/-- On the 5-ring (`h5 : n = 5`), for every `forced` and group `g` there is a nonzero offset `d` realised by another group, i.e. `holeNear_other forced n g d` holds. -/
private theorem holeNear_far {n : ℕ} (h5 : n = 5) :
    ∀ (forced : Bool) (g : Fin 4), ∃ d : ZMod n, d ≠ 0 ∧ holeNear_other forced n g d := by
  subst n
  decide

/-- On the 5-ring (`h5 : n = 5`), in the forced case with group `g = 1` and `moved = true`, every offset `d` is seen by `holeNear_seen`. -/
private theorem holeNear_fullSeen {n : ℕ} (h5 : n = 5) :
    ∀ d : ZMod n, holeNear_seen true 1 true d := by
  subst n
  decide

/-- On the 5-ring (`h5 : n = 5`), the arithmetic facts `1 ≠ 0`, `3 ≠ 0`, `3 ≠ 1` and `3 + 1 = 0 - 1` in `ZMod n`. -/
private theorem holeNear_nodes {n : ℕ} (h5 : n = 5) :
    (1 : ZMod n) ≠ 0 ∧ (3 : ZMod n) ≠ 0 ∧ (3 : ZMod n) ≠ 1 ∧
      (3 : ZMod n) + 1 = 0 - 1 := by
  subst n
  decide

/-- If robot `j`'s view is `V` (`hV`) and the program's move on `V` matches the orientation `o` — forward for `o = true`, backward for `o = false` (`ha`) — then `j`'s destination from configuration `c` is one step forward from `c j`, namely `c j + 1`. -/
private theorem holeNear_destPlus {n : ℕ} (alg : RingProgram) (c : Fin alg.robots → ZMod n)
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

/-- Given that `holeNear_seen forced g moved` describes exactly the occupied offsets relative to `c a` (`hseen`), that the first group has not moved (`hfirst`), and the case hypotheses `h3`, `hI`, `hinto`, `haway` and `hfull` on the program's moves on the relevant indicator views, some orientation `o` makes robot `a` move forward: `dest .none alg c o a = c a + 1`. -/
private theorem holeNear_forward {n : ℕ} (h5 : n = 5) (alg : RingProgram)
    (c : Fin alg.robots → ZMod n) (a : Fin alg.robots)
    (forced : Bool) (g : Fin 4) (moved : Bool)
    (hseen : ∀ x, holeNear_seen forced g moved (x - c a) ↔ ∃ j, c j = x)
    (hfirst : g = 0 → moved = false)
    (h3 : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hI : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd)
    (hinto : forced = true →
      alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd)
    (haway : forced = false → g = 2 → moved = true →
      alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd ∨
      alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hfull : forced = true → moved = true → alg.move n (fun _ => 1) ≠ .stay) :
    ∃ o, dest .none alg c o a = c a + 1 := by
  have hv (o : Bool) : view .none c (c a) o = holeNear_code forced g moved o := by
    let P (x : ZMod n) : Prop := holeNear_seen forced g moved (x - c a)
    let _ : DecidablePred P := fun x =>
      inferInstanceAs (Decidable (holeNear_seen forced g moved (x - c a)))
    rw [tower5_view_indicator c P hseen (c a) o]
    funext z
    have hz : c a + sign o * z - c a = sign o * z := by ring
    exact (congrArg (fun d : ZMod n => if holeNear_seen forced g moved d then (1 : ℕ) else 0)
      hz).trans (holeNear_table h5 forced g moved o z hfirst)
  have pick (o : Bool)
      (h : (o = true ∧ alg.move n (holeNear_code forced g moved o) = .fwd) ∨
        (o = false ∧ alg.move n (holeNear_code forced g moved o) = .bwd)) :
      ∃ d, dest .none alg c d a = c a + 1 :=
    ⟨o, holeNear_destPlus alg c a o _ (hv o) h⟩
  have symmetric (V : ZMod n → ℕ) (hV : ∀ o, holeNear_code forced g moved o = V)
      (hmove : alg.move n V ≠ .stay) :
      ∃ o, dest .none alg c o a = c a + 1 := by
    cases h : alg.move n V with
    | stay => exact (hmove h).elim
    | fwd => exact pick true (Or.inl ⟨rfl, (congrArg (alg.move n) (hV true)).trans h⟩)
    | bwd => exact pick false (Or.inr ⟨rfl, (congrArg (alg.move n) (hV false)).trans h⟩)
  by_cases hg0 : g = 0
  · refine symmetric _ (fun o => ?_) h3
    simp only [holeNear_code, ite_eq_left hg0]
  · by_cases hinner : g = 3 ∨ (forced = false ∧ g = 1)
    · refine pick true (Or.inl ⟨rfl, ?_⟩)
      simpa only [holeNear_code, ite_eq_right hg0, ite_eq_left hinner, ↓reduceIte] using hI
    · by_cases hf : forced = true
      · cases moved
        · refine pick true (Or.inl ⟨rfl, ?_⟩)
          simpa only [holeNear_code, ite_eq_right hg0, ite_eq_right hinner, ite_eq_left hf,
            Bool.false_eq_true, ↓reduceIte] using hinto hf
        · refine symmetric (fun _ => 1) (fun o => ?_) (hfull hf rfl)
          simp only [holeNear_code, ite_eq_right hg0, ite_eq_right hinner, ite_eq_left hf,
            ↓reduceIte]
      · cases moved
        · refine symmetric _ (fun o => ?_) h3
          simp only [holeNear_code, ite_eq_right hg0, ite_eq_right hinner, ite_eq_right hf,
            Bool.false_eq_true, ↓reduceIte]
        · have hf' : forced = false := by cases forced <;> simp_all
          have hg2 : g = 2 := by
            revert hg0 hinner
            fin_cases g <;> simp [hf']
          rcases haway hf' hg2 rfl with hp | hm
          · refine pick true (Or.inl ⟨rfl, ?_⟩)
            simpa only [holeNear_code, ite_eq_right hg0, ite_eq_right hinner, ite_eq_right hf,
              ↓reduceIte] using hp
          · refine pick false (Or.inr ⟨rfl, ?_⟩)
            simpa only [holeNear_code, ite_eq_right hg0, ite_eq_right hinner, ite_eq_right hf,
              Bool.false_eq_true, ↓reduceIte] using hm

/-- The robot activated at time `t` in the round-robin order `π`: the `t % k`-th entry of `π`, so the order cycles through `π` repeatedly. Requires `0 < k` so the residue `t % k` is a valid index. -/
def holeNear_turn {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) : Fin k :=
  π ⟨t % k, Nat.mod_lt t hk⟩

private theorem holeNear_rank {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) :
    (π.symm (holeNear_turn hk π t)).val = t % k := by
  simp only [holeNear_turn, Equiv.symm_apply_apply]

private theorem holeNear_turnIff {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k))
    (t : ℕ) (j : Fin k) :
    j = holeNear_turn hk π t ↔ (π.symm j).val = t % k := by
  constructor
  · rintro rfl
    exact holeNear_rank hk π t
  · intro h
    have he : π.symm j = (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) := Fin.ext h
    simpa only [holeNear_turn, Equiv.apply_symm_apply] using congrArg (fun i => π i) he

def holeNear_schedule (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    ℕ → Set (Fin k) :=
  fun t => {holeNear_turn hk π t}

private theorem holeNear_allows (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    axes.scheduler.allows axes.order (holeNear_schedule k hk π) := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.rr_schedule_allows axes hs ho k hk π

def holeNear_shift (n k : ℕ) : ℕ → ZMod n :=
  Nat.rec 0 (fun t s => if t % k + 1 = k then s + 1 else s)

/-- A completed pass increases every position by one. In the current pass, only earlier ranks
have taken their step. -/
def holeNear_spin {n k : ℕ} (s : Fin k → ZMod n) (π : Equiv.Perm (Fin k))
    (t : ℕ) (j : Fin k) : ZMod n :=
  s j + holeNear_shift n k t + (if (π.symm j).val < t % k then 1 else 0)

private theorem holeNear_spinStep {n k : ℕ} (s : Fin k → ZMod n) (hk : 0 < k) (hk1 : 1 < k)
    (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) :
    holeNear_spin s π (t + 1) j =
      if j = holeNear_turn hk π t then holeNear_spin s π t j + 1 else holeNear_spin s π t j := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.rr_spin_step s hk hk1 π t j

private theorem holeNear_occupied {n k : ℕ} (forced : Bool) (g : Fin k → Fin 4)
    (hsurj : Function.Surjective g) (c : Fin k → ZMod n) (a : Fin k)
    (rank : Fin k → ℕ) (cut : ℕ) (moved : Bool)
    (hmoved : moved = true ↔ ∃ j, g j = g a ∧ rank j < cut)
    (hsame : ∀ j, g j = g a → c j - c a = if rank j < cut then 1 else 0)
    (hother : ∀ j, g j ≠ g a → c j - c a =
      holeNear_base forced n (g j) + (if g j < g a then 1 else 0) - holeNear_base forced n (g a)) :
    ∀ x, holeNear_seen forced (g a) moved (x - c a) ↔ ∃ j, c j = x := by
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

private theorem holeNear_roundOccupied {n k : ℕ} (forced : Bool) (g : Fin k → Fin 4)
    (hsurj : Function.Surjective g) (hk : 0 < k) (π : Equiv.Perm (Fin k))
    (hπ : ∀ i j, g (π i) < g (π j) → i < j) (t : ℕ) (moved : Bool)
    (hmoved : moved = true ↔
      ∃ j, g j = g (holeNear_turn hk π t) ∧ (π.symm j).val < t % k) :
    ∀ x, holeNear_seen forced (g (holeNear_turn hk π t)) moved
        (x - holeNear_spin (fun j => holeNear_base forced n (g j)) π t (holeNear_turn hk π t)) ↔
      ∃ j, holeNear_spin (fun j => holeNear_base forced n (g j)) π t j = x := by
  let a := holeNear_turn hk π t
  have ha : (π.symm a).val = t % k := holeNear_rank hk π t
  have hstay : ¬ (π.symm a).val < t % k := by
    rw [ha]
    exact lt_irrefl _
  refine holeNear_occupied forced g hsurj (holeNear_spin (fun j => holeNear_base forced n (g j)) π t) a
    (fun j => (π.symm j).val) (t % k) moved hmoved ?_ ?_
  · intro j hj
    simp only [holeNear_spin, ite_eq_right hstay, hj]
    by_cases hjt : (π.symm j).val < t % k
    · rw [ite_eq_left hjt]
      ring
    · rw [ite_eq_right hjt]
      ring
  · intro j hj
    have hbefore : (π.symm j).val < t % k ↔ g j < g a := by
      rw [← ha]
      exact holeNear_before g π hπ hj
    simp only [holeNear_spin, ite_eq_right hstay, hbefore]
    ring

private theorem holeNear_execution (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧
      (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (hI : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd)
    (forced : Bool)
    (haway : forced = false →
      (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd ∨
        alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd) ∨
      (∀ i j, w.start alg.robots i = 1 → w.start alg.robots j = 1 → i = j))
    (hinto : forced = true →
      alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd)
    (htwo : forced = true →
      ∃ i j, i ≠ j ∧ w.start alg.robots i = 1 ∧ w.start alg.robots j = 1) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  obtain ⟨hall, ⟨r, i0, hri, hr, hi0⟩, ⟨b1, hb1⟩, ⟨c3, hc3⟩⟩ := hn
  obtain ⟨h10, h30, h31, h34⟩ := holeNear_nodes h5
  let st := w.start alg.robots
  let g (j : Fin alg.robots) : Fin 4 :=
    if j = r then 0
    else if st j = 0 then (if forced = true then 2 else 1)
    else if st j = 1 then (if forced = true then 1 else 2)
    else 3
  have hg0 (j) : g j = 0 ↔ j = r := by
    by_cases h : j = r
    · simp [g, h]
    · simp only [g, h, ↓reduceIte, iff_false]
      split_ifs <;> decide
  have hneR (j) (hj : st j = 1) : j ≠ r :=
    fun e => h10 (hj.symm.trans (e ▸ hr))
  have hgZ (j) (hj : j ≠ r) (hz : st j = 0) :
      g j = if forced = true then 2 else 1 := by
    simp [g, hj, hz]
  have hgB (j) (hj : st j = 1) : g j = if forced = true then 1 else 2 := by
    simp [g, hneR j hj, hj, h10]
  have hgC (j) (hj : st j = 3) : g j = 3 := by
    have hjr : j ≠ r := fun e => h30 (hj.symm.trans (e ▸ hr))
    simp [g, hjr, hj, h30, h31]
  have hgB' (j) (hf : forced = false) (hj : g j = 2) : st j = 1 := by
    by_contra h
    by_cases hjr : j = r <;> by_cases hz : st j = 0 <;>
      simp [g, hf, hjr, hz, h] at hj
  have hbase (j) (hj : j ≠ r) : holeNear_base forced w.n (g j) = st j := by
    rcases hall j with h | h | h
    · change st j = 0 at h
      rw [hgZ j hj h, h]
      cases forced <;> rfl
    · change st j = 1 at h
      rw [hgB j h, h]
      cases forced <;> rfl
    · change st j = 3 at h
      rw [hgC j h, h]
      rfl
  have hsurj : Function.Surjective g := by
    intro x
    fin_cases x
    · exact ⟨r, (hg0 r).2 rfl⟩
    · cases forced
      · exact ⟨i0, hgZ i0 hri.symm hi0⟩
      · exact ⟨b1, hgB b1 hb1⟩
    · cases forced
      · exact ⟨b1, hgB b1 hb1⟩
      · exact ⟨i0, hgZ i0 hri.symm hi0⟩
    · exact ⟨c3, hgC c3 hc3⟩
  have hk2 : 2 < alg.robots := by
    have hbi : b1 ≠ i0 := fun e => h10 (hb1.symm.trans (e ▸ hi0))
    have hvri : r.val ≠ i0.val := fun e => hri (Fin.ext e)
    have hvbr : b1.val ≠ r.val := fun e => hneR b1 hb1 (Fin.ext e)
    have hvbi : b1.val ≠ i0.val := fun e => hbi (Fin.ext e)
    have hrv := r.isLt
    have hiv := i0.isLt
    have hbv := b1.isLt
    omega
  have hk : 0 < alg.robots := by omega
  have hk1 : 1 < alg.robots := by omega
  obtain ⟨π, hπ⟩ := holeNear_groupOrder g
  let rank (j : Fin alg.robots) := (π.symm j).val
  let turn := holeNear_turn hk π
  have hRank (t) : rank (turn t) = t % alg.robots := holeNear_rank hk π t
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
    ((holeNear_turnIff hk π 0 r).2 (hrank.trans (Nat.zero_mod _).symm)).symm
  have hrankInj : Function.Injective rank := fun _ _ h => π.symm.injective (Fin.ext h)
  let s : Fin alg.robots → ZMod w.n := fun j => holeNear_base forced w.n (g j)
  let spin := holeNear_spin s π
  have hstep (t : ℕ) (j : Fin alg.robots) :
      spin (t + 1) j = if j = turn t then spin t j + 1 else spin t j :=
    holeNear_spinStep s hk hk1 π t j
  have hspin0 (j : Fin alg.robots) : spin 0 j = s j := by
    simp [spin, holeNear_spin, holeNear_shift]
  have hseen (t : ℕ) (moved : Bool)
      (hflag : moved = true ↔ ∃ j, g j = g (turn t) ∧ rank j < t % alg.robots) :
      ∀ x, holeNear_seen forced (g (turn t)) moved (x - spin t (turn t)) ↔ ∃ j, spin t j = x :=
    holeNear_roundOccupied forced g hsurj hk π hπ t moved hflag
  have hno1 : ¬ ∃ j, g j = g (turn 1) ∧ rank j < 1 % alg.robots := by
    rintro ⟨j, hj, hlt⟩
    rw [Nat.mod_eq_of_lt hk1] at hlt
    have hjr : j = r := hrankInj (by omega)
    rw [hjr, (hg0 r).2 rfl] at hj
    have he := hRank 1
    rw [(hg0 _).1 hj.symm, hrank, Nat.mod_eq_of_lt hk1] at he
    omega
  have hfull2 (hf : forced = true) (j : Fin alg.robots) (o : Bool) :
      view .none (spin 2) (spin 2 j) o = fun _ => 1 := by
    obtain ⟨b, b', hbb', hb, hb'⟩ := htwo hf
    have hgb : g b = 1 := by simpa only [hf, ↓reduceIte] using hgB b hb
    have hgb' : g b' = 1 := by simpa only [hf, ↓reduceIte] using hgB b' hb'
    have hg12 (t : ℕ) (ht0 : 0 < t) (ht2 : t ≤ 2) : g (turn t) = 1 := by
      have ht : rank (turn t) = t := (hRank t).trans (Nat.mod_eq_of_lt (by omega))
      have hne0 : g (turn t) ≠ 0 := by
        intro he
        rw [(hg0 _).1 he, hrank] at ht
        omega
      by_contra hne1
      have hlt : (1 : Fin 4) < g (turn t) := by
        have hv0 : (g (turn t)).val ≠ 0 := fun he => hne0 (Fin.ext he)
        have hv1 : (g (turn t)).val ≠ 1 := fun he => hne1 (Fin.ext he)
        change 1 < (g (turn t)).val
        omega
      have hbt := hbefore b (turn t) (hgb.symm ▸ hlt)
      have hb't := hbefore b' (turn t) (hgb'.symm ▸ hlt)
      have hbr : rank b ≠ rank r := fun he => hneR b hb (hrankInj he)
      have hb'r : rank b' ≠ rank r := fun he => hneR b' hb' (hrankInj he)
      have hbb : rank b ≠ rank b' := fun he => hbb' (hrankInj he)
      omega
    have hflag : true = true ↔ ∃ j, g j = g (turn 2) ∧ rank j < 2 % alg.robots := by
      refine ⟨fun _ => ⟨turn 1, ?_, ?_⟩, fun _ => rfl⟩
      · rw [hg12 1 (by decide) (by decide), hg12 2 (by decide) (by decide)]
      · rw [hRank, Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hk2]
        decide
    have hsur : ∀ x, True ↔ ∃ j, spin 2 j = x := by
      intro x
      refine ⟨fun _ => (hseen 2 true hflag x).1 ?_, fun _ => trivial⟩
      rw [hf, hg12 2 (by decide) (by decide)]
      exact holeNear_fullSeen h5 _
    simpa using tower5_view_indicator (spin 2) (fun _ => True) hsur (spin 2 j) o
  have hng (t : ℕ) : ¬ Gathered (spin t) := by
    obtain ⟨moved, hflag⟩ := tower5_exists_flag
      (∃ j, g j = g (turn t) ∧ rank j < t % alg.robots)
    obtain ⟨d, hd, hother⟩ := holeNear_far h5 forced (g (turn t))
    have hsub : spin t (turn t) + d - spin t (turn t) = d := by ring
    obtain ⟨j, hj⟩ := (hseen t moved hflag _).1
      (by rw [hsub]; exact Or.inr (Or.inr hother))
    intro hgat
    have he : spin t (turn t) + d = spin t (turn t) := hj.symm.trans (hgat j (turn t))
    exact hd (by rw [← hsub, he, sub_self])
  have hstartMove : dest .none alg st true r = 0 - 1 := by
    have hP (x : ZMod w.n) : (x = 0 ∨ x = 1 ∨ x = 3) ↔ ∃ j, st j = x := by
      constructor
      · rintro (rfl | rfl | rfl)
        exacts [⟨r, hr⟩, ⟨b1, hb1⟩, ⟨c3, hc3⟩]
      · rintro ⟨j, rfl⟩
        exact hall j
    have hv : view .none st (st r) true = fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 := by
      rw [tower5_view_indicator st _ hP, show st r = 0 from hr]
      simp [sign]
    simp only [dest]
    rw [hv, h1, show st r = 0 from hr]
    simp [sign, Move.delta]
  let stop : Prop := forced = true ∧ alg.move w.n (fun _ => 1) = .stay
  have hmove (t : ℕ) (ht : t = 1 ∨ ¬ stop) :
      ∃ o, spin (t + 1) (turn t) = dest .none alg (spin t) o (turn t) := by
    obtain ⟨moved, hflag⟩ := tower5_exists_flag
      (∃ j, g j = g (turn t) ∧ rank j < t % alg.robots)
    have hfirst : g (turn t) = 0 → moved = false := by
      intro hg
      cases moved
      · rfl
      · obtain ⟨j, hj, hjt⟩ := hflag.mp rfl
        have he := ((hg0 j).1 (hj.trans hg)).trans ((hg0 _).1 hg).symm
        rw [he, hRank] at hjt
        exact (Nat.lt_irrefl _ hjt).elim
    have ha (hf : forced = false) (hg : g (turn t) = 2) (hmv : moved = true) :
        alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd ∨
        alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd := by
      rcases haway hf with h | huniq
      · exact h
      · obtain ⟨j, hj, hjt⟩ := hflag.mp hmv
        have he := huniq j (turn t) (hgB' j hf (hj.trans hg)) (hgB' (turn t) hf hg)
        rw [he, hRank] at hjt
        exact (Nat.lt_irrefl _ hjt).elim
    have hfull (hf : forced = true) (hmv : moved = true) :
        alg.move w.n (fun _ => 1) ≠ .stay := by
      intro hstay
      rcases ht with he | hns
      · rw [he] at hflag
        exact hno1 (hflag.mp hmv)
      · exact hns ⟨hf, hstay⟩
    obtain ⟨o, horient⟩ := holeNear_forward h5 alg (spin t) (turn t) forced (g (turn t)) moved
      (hseen t moved hflag) hfirst h3 hI hinto ha hfull
    exact ⟨o, by rw [hstep, ite_eq_left rfl, horient]⟩
  let pos (t : ℕ) := if t = 0 then st else spin (if stop then min t 2 else t)
  have hzero : pos 0 = st := by simp [pos]
  have hone : pos 1 = spin 1 := by
    by_cases h : stop <;> simp [pos, h]
  have horient (t : ℕ) : ∃ o, pos (t + 1) (turn t) = dest .none alg (pos t) o (turn t) := by
    by_cases ht0 : t = 0
    · subst t
      refine ⟨true, ?_⟩
      rw [hturn0, Nat.zero_add, hone, hzero, hstep 0 r, ite_eq_left hturn0.symm, hspin0, hstartMove,
        show s r = 3 by simp [s, holeNear_base, (hg0 r).2 rfl]]
      exact h34
    · have hnext : t + 1 ≠ 0 := Nat.succ_ne_zero _
      by_cases hf : stop
      · by_cases ht1 : t = 1
        · subst t
          obtain ⟨o, ho'⟩ := hmove 1 (Or.inl rfl)
          exact ⟨o, by simpa [pos, hf] using ho'⟩
        · have hmin : min t 2 = 2 := min_eq_right (by omega)
          have hmin' : min (t + 1) 2 = 2 := min_eq_right (by omega)
          have hstop : forced = true ∧ alg.move w.n (fun _ => 1) = .stay := hf
          refine ⟨true, ?_⟩
          simp only [pos, hnext, ht0, hf, hmin, hmin', ↓reduceIte, dest,
            hfull2 hstop.1, hstop.2, Move.delta, mul_zero, add_zero]
      · obtain ⟨o, ho'⟩ := hmove t (Or.inr hf)
        exact ⟨o, by simpa only [pos, hnext, ht0, hf, ↓reduceIte] using ho'⟩
  have hnot : ¬ Gathers pos := by
    apply not_gathers_of_forall
    intro t
    by_cases ht : t = 0
    · subst t
      rw [hzero]
      intro hg
      have he := hg b1 r
      change st b1 = st r at he
      exact h10 (hb1.symm.trans (he.trans hr))
    · simpa only [pos, ht, ↓reduceIte] using hng (if stop then min t 2 else t)
  choose orient horient using horient
  refine ⟨⟨pos, holeNear_schedule alg.robots hk π, fun t _ => orient t, hzero, ?_, ?_,
    holeNear_allows axes hs ho alg.robots hk π⟩, hnot⟩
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
      rw [Nat.zero_add, hone, hstep 0 j, ite_eq_right hne, hspin0, hzero]
      exact hbase j (hturn0 ▸ hne)
    · have hnext : t + 1 ≠ 0 := Nat.succ_ne_zero _
      have he := hstep t j
      rw [ite_eq_right hne] at he
      by_cases hf : stop
      · by_cases ht1 : t = 1
        · subst t
          simpa [pos, hf] using he
        · have hmin : min t 2 = 2 := min_eq_right (by omega)
          have hmin' : min (t + 1) 2 = 2 := min_eq_right (by omega)
          simp only [pos, hnext, ht0, hf, hmin, hmin', ↓reduceIte]
      · simpa only [pos, hnext, ht0, hf, ↓reduceIte] using he

/-- **The 5-ring tower start, the pair robots step away: AllHoleNear** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTower_moveA_allHoleNear
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hE1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay) (hE2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hH : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd)
    (hI1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd) (hI2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  by_cases hEA :
      (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd ∨
        alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd) ∨
      (∀ i j, w.start alg.robots i = 1 → w.start alg.robots j = 1 → i = j)
  · refine holeNear_execution axes hm hs ho alg w h5 hn h3 h1 hI2 false (fun _ => hEA) ?_ ?_
    · intro h
      cases h
    · intro h
      cases h
  · have hb2 : ∃ i j, i ≠ j ∧ w.start alg.robots i = 1 ∧ w.start alg.robots j = 1 := by
      by_contra hnone
      apply hEA
      right
      intro i j hi hj
      by_contra hij
      exact hnone ⟨i, j, hij, hi, hj⟩
    have hF2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd := by
      cases h : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) with
      | stay => exact (hE2 h).elim
      | fwd => rfl
      | bwd => exact (hEA (Or.inl (Or.inr h))).elim
    refine holeNear_execution axes hm hs ho alg w h5 hn h3 h1 hI2 true ?_
      (fun _ => hF2) (fun _ => hb2)
    intro h
    cases h

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
