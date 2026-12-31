module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import Mathlib
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveConverge

@[expose] public section

/-!
# The 5-ring with one hole, forced pair views: `W` moves, `I` answers `bwd`

Five nodes, four occupied, with no multiplicity detection and a fixed round-robin order.

| Source | Lean theorem | Status |
| --- | --- | --- |
| Navarra2025Oblivious, Corollary III.1 (pp. 5–6), using Theorem III.3 | `fiveFour_eitoFr_iBwd` | PROVED (CONDITIONAL: the move hypotheses of this case) |

Choose one robot at `y + 3` as the sole member of group 2. The other robots there
form the possibly empty group 0. Order the groups as 0, 1, 2, 3, 4, with groups
1, 3, and 4 starting at `y + 1`, `y + 4`, and `y + 2`. Run this same order
every round. After two initial rounds, every round translates all positions by one.
The execution uses six views and never needs an activation with view `W`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- Initial group label of a robot starting at offset `z` from the hole, with `pivot = true` selecting the sole group `2` robot at offset `3` and `pivot = false` placing a robot at offset `3` in group `0`. The offsets `1`, `2`, and `4` are labelled `1`, `4`, and `3`, respectively; the remaining case falls through to the `pivot` branch. -/
def ffIbInitial (z : ZMod 5) (pivot : Bool) : Fin 5 :=
  if z = 1 then 1 else if z = 2 then 4 else if z = 4 then 3 else if pivot then 2 else 0

/-- Group positions before each of the two initial rounds and before the translating round. -/
def ffIbOld (q : Fin 3) (i : Fin 5) : ZMod 5 :=
  ![![3, 1, 3, 4, 2], ![4, 2, 3, 0, 3], ![0, 3, 4, 1, 4]] q i

/-- Position of group `i` after its move in phase `q`: the next phase old position for `q = 0` or `q = 1`, and `ffIbOld 2 i + 1` in the translating phase `q = 2`. -/
def ffIbNew (q : Fin 3) (i : Fin 5) : ZMod 5 :=
  if q = 0 then ffIbOld 1 i else if q = 1 then ffIbOld 2 i else ffIbOld 2 i + 1

/-- Phase of round `q`: phase `0` for round `0`, phase `1` for round `1`, and phase `2` for every later round. -/
def ffIbPhase : ℕ → Fin 3
  | 0 => 0
  | 1 => 1
  | _ => 2

/-- Global translation applied to group positions in round `q`, namely `((q - 2 : ℕ) : ZMod 5)` with truncated natural subtraction, so it is `0` for `q < 2` and `q - 2` afterwards. -/
def ffIbShift (q : ℕ) : ZMod 5 := ((q - 2 : ℕ) : ZMod 5)

/-- Boundary compatibility for every round `q` and group `i`: the old position in phase `ffIbPhase (q + 1)`, shifted by `ffIbShift (q + 1)`, equals the new position in phase `ffIbPhase q`, shifted by `ffIbShift q`. -/
private theorem ffIb_boundary (q : ℕ) (i : Fin 5) :
    ffIbShift (q + 1) + ffIbOld (ffIbPhase (q + 1)) i =
      ffIbShift q + ffIbNew (ffIbPhase q) i := by
  cases q with
  | zero => rfl
  | succ q =>
    cases q with
    | zero => rfl
    | succ q =>
      change ((q + 1 : ℕ) : ZMod 5) + ffIbOld 2 i =
        (q : ZMod 5) + (ffIbOld 2 i + 1)
      simp only [Nat.cast_add, Nat.cast_one]
      ac_rfl

/-- Occupied offsets at a group's activation. Earlier groups have moved, and the
active group occupies its old offset as well as its new offset once a member has moved. -/
abbrev ffIbSupport (q : Fin 3) (i : Fin 5) (extra entered : Bool) (x : ZMod 5) : Prop :=
  (∃ j : Fin 5, j ≠ i ∧ (j ≠ 0 ∨ extra = true) ∧
    x = (if j < i then ffIbNew q j else ffIbOld q j)) ∨
  x = ffIbOld q i ∨ (entered = true ∧ x = ffIbNew q i)

/-- View index in `Fin 6` for group `i` in phase `q`, given whether group `0` is present (`extra`) and whether a member of the active group has already moved (`entered`). Group `0` gets view `1`; groups `1` and `2` depend on `q`; group `3` depends on `entered`; and group `4` depends on `extra`. -/
def ffIbTag (q : Fin 3) (i : Fin 5) (extra entered : Bool) : Fin 6 :=
  if i = 0 then 1
  else if i = 1 then (if q = 0 then 0 else 4)
  else if i = 2 then (if q = 0 then 2 else 5)
  else if i = 3 then (if entered then 1 else 3)
  else if extra then 0 else 4

/-- Occupancy pattern of view `v` at relative offset `z`: `true` exactly for the offsets `-1`-excluded (view `0`), `-2`-excluded (view `1`), `{-1, 0, 1}` (view `2`), `{0, -1, -2}` (view `3`), `{0, 1, -2}` (view `4`), and `{0, 2}` (view `5`). -/
def ffIbPattern (v : Fin 6) (z : ZMod 5) : Bool :=
  if v = 0 then decide (z ≠ -1)
  else if v = 1 then decide (z ≠ -2)
  else if v = 2 then decide (z = -1 ∨ z = 0 ∨ z = 1)
  else if v = 3 then decide (z = 0 ∨ z = -1 ∨ z = -2)
  else if v = 4 then decide (z = 0 ∨ z = 1 ∨ z = -2)
  else decide (z = 0 ∨ z = 2)

/-- Orientation flag for view `v`: `false` only for view `1`, and `true` for every other view. -/
def ffIbDir (v : Fin 6) : Bool := decide (v ≠ 1)

/-- Move associated with view `v`: `.bwd` for view `1`, `.stay` for view `2`, and `.fwd` for every other view. -/
def ffIbAnswer (v : Fin 6) : Move :=
  if v = 1 then .bwd else if v = 2 then .stay else .fwd

/-- The local views and moves for one group activation, with two distinct occupied offsets.
Group 0 can activate only when it is present. Group 2 has a single member. -/
private theorem ffIb_table (q : Fin 3) :
    ∀ (i : Fin 5) (extra entered : Bool),
      (i = 0 → extra = true) → (i = 2 → entered = false) →
      let v := ffIbTag q i extra entered
      (∀ z : ZMod 5,
        ffIbSupport q i extra entered (ffIbOld q i + sign (ffIbDir v) * z) ↔
          ffIbPattern v z = true) ∧
      (ffIbNew q i = ffIbOld q i + sign (ffIbDir v) * (ffIbAnswer v).delta) ∧
      (∃ x z : ZMod 5, x ≠ z ∧ ffIbSupport q i extra entered x ∧
        ffIbSupport q i extra entered z) := by
  intro i extra entered
  fin_cases q <;> fin_cases i <;> cases extra <;> cases entered <;> decide

open MobilityMatters.Schedule in
/-- The permuted round-robin schedule `cv_sched k hk π` is allowed by `axes` when the scheduler is sequential (`hs`), the order is round-robin (`ho`), `k` is positive (`hk`), and `π` permutes `Fin k`. -/
private theorem ffIb_schedule (axes : GatherAxes)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    axes.scheduler.allows axes.order (cv_sched k hk π) := by
  have hmem (t : ℕ) (j : Fin k) (hj : π.symm j ∈ rrSchedule k hk t) :
      j ∈ cv_sched k hk π t := by
    change π.symm j ∈ ({⟨t % k, Nat.mod_lt _ hk⟩} : Set (Fin k)) at hj
    change j ∈ ({π ⟨t % k, Nat.mod_lt _ hk⟩} : Set (Fin k))
    apply Set.mem_singleton_iff.mpr
    simpa only [Equiv.apply_symm_apply] using congrArg π (Set.mem_singleton_iff.mp hj)
  rw [hs, ho]
  constructor
  · refine ⟨fun t => ⟨_, rfl⟩, ?_⟩
    intro j t
    obtain ⟨s, hts, hj⟩ := rrSchedule_fair k hk (π.symm j) t
    exact ⟨s, hts, hmem s j hj⟩
  · refine ⟨π, fun t j hj => ?_⟩
    have he : (⟨t % k, Nat.mod_lt _ hk⟩ : Fin k) = j := Fin.ext hj
    simp only [cv_sched, Shared.rr_sched, he]

/-- **Forced case, `S` stays, `V` forced, `E'` → `fwd`, `W` moves, and the interior four-node view
`I = {-1,0,1,2}` (hole at `-2`) answers `bwd`.** -/
theorem fiveFour_eitoFr_iBwd (axes : GatherAxes) (hm : axes.multiplicity = .none)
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
    (hI : alg.move w.n (fun z => if z = -2 then 0 else 1) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  obtain ⟨n, hn, start⟩ := w
  dsimp only at h5 hc h0 hD hS hV hEf hI
  subst n
  obtain ⟨y, hh, hpop⟩ := hc
  let c := start alg.robots
  have hget (z : ZMod 5) (hz : z ≠ 0) : ∃ j, c j - y = z := by
    obtain ⟨j, hj⟩ := hpop (y + z) (by simpa using hz)
    exact ⟨j, by simp [c, hj]⟩
  obtain ⟨d, hd⟩ := hget 3 (by decide)
  obtain ⟨a₁, ha₁⟩ := hget 1 (by decide)
  obtain ⟨a₂, ha₂⟩ := hget 2 (by decide)
  obtain ⟨a₄, ha₄⟩ := hget 4 (by decide)
  let key := fun j => ffIbInitial (c j - y) (decide (j = d))
  have hinit : ∀ (z : ZMod 5) (b : Bool), z ≠ 0 → (b = true → z = 3) →
      ffIbOld 0 (ffIbInitial z b) = z ∧ (ffIbInitial z b = 2 ↔ b = true) := by decide
  have hraw (j) : ffIbOld 0 (key j) = c j - y ∧
      (key j = 2 ↔ decide (j = d) = true) :=
    hinit _ _ (sub_ne_zero.mpr (hh j)) (fun hb => by
      simpa only [of_decide_eq_true hb] using hd)
  have hkey₂ (j) : key j = 2 ↔ j = d :=
    (hraw j).2.trans (by simp)
  have hlabels : ∀ b : Bool,
      ffIbInitial 1 b = 1 ∧ ffIbInitial 2 b = 4 ∧ ffIbInitial 4 b = 3 := by decide
  let extra := decide (∃ j, key j = 0)
  have hextra : extra = true ↔ ∃ j, key j = 0 := by simp [extra]
  have hgroup (i : Fin 5) (hi : i ≠ 0 ∨ extra = true) : ∃ j, key j = i := by
    fin_cases i
    · exact hextra.mp (hi.resolve_left (by decide))
    · refine ⟨a₁, ?_⟩
      change key a₁ = (1 : Fin 5)
      simpa only [key, ha₁] using (hlabels (decide (a₁ = d))).1
    · exact ⟨d, (hkey₂ d).2 rfl⟩
    · refine ⟨a₄, ?_⟩
      change key a₄ = (3 : Fin 5)
      simpa only [key, ha₄] using (hlabels (decide (a₄ = d))).2.2
    · refine ⟨a₂, ?_⟩
      change key a₂ = (4 : Fin 5)
      simpa only [key, ha₂] using (hlabels (decide (a₂ = d))).2.1
  let π := Tuple.sort (fun j => (key j).val)
  let place := fun j => (π.symm j).val
  have hinj : Function.Injective place := fun _ _ h => π.symm.injective (Fin.ext h)
  have hlt (j a) (h : key j < key a) : place j < place a :=
    cv_place_lt (fun j => (key j).val) j a h
  have hcut (j a) (hne : key j ≠ key a) : place j < place a ↔ key j < key a := by
    refine ⟨fun h => ?_, hlt j a⟩
    rcases lt_trichotomy (key j) (key a) with hja | hja | haj
    · exact hja
    · exact (hne hja).elim
    · exact ((hlt a j haj).asymm h).elim
  let seen := fun i s => decide (∃ j, key j = i ∧ place j < s)
  have hseen (i : Fin 5) (s : ℕ) : seen i s = true ↔ ∃ j, key j = i ∧ place j < s := by
    simp [seen]
  have hflags (a) (s : ℕ) (ha : place a = s) :
      (key a = 0 → extra = true) ∧ (key a = 2 → seen (key a) s = false) := by
    refine ⟨fun h => hextra.mpr ⟨a, h⟩, ?_⟩
    intro h
    cases hb : seen (key a) s with
    | false => rfl
    | true =>
      obtain ⟨j, hj, hs⟩ := (hseen (key a) s).mp hb
      have hja : j = a := ((hkey₂ j).mp (hj.trans h)).trans ((hkey₂ a).mp h).symm
      subst j
      omega
  have hanswer (v : Fin 6) :
      alg.move 5 (fun z => if ffIbPattern v z = true then 1 else 0) = ffIbAnswer v := by
    fin_cases v
    · change alg.move 5 (fun z => if decide (z ≠ -1) = true then 1 else 0) = .fwd
      have he : (fun z : ZMod 5 => if decide (z ≠ -1) = true then (1 : ℕ) else 0) =
          (fun z => if z = -1 then 0 else 1) := by
        funext z
        by_cases hz : z = -1 <;> simp [hz]
      rw [he]
      exact h0
    · change alg.move 5 (fun z => if decide (z ≠ -2) = true then 1 else 0) = .bwd
      have he : (fun z : ZMod 5 => if decide (z ≠ -2) = true then (1 : ℕ) else 0) =
          (fun z => if z = -2 then 0 else 1) := by
        funext z
        by_cases hz : z = -2 <;> simp [hz]
      rw [he]
      exact hI
    · change alg.move 5 (fun z => if decide (z = -1 ∨ z = 0 ∨ z = 1) = true then 1 else 0) = .stay
      simpa only [decide_eq_true_eq] using hS
    · change alg.move 5 (fun z => if decide (z = 0 ∨ z = -1 ∨ z = -2) = true then 1 else 0) = .fwd
      simpa only [decide_eq_true_eq] using hEf
    · change alg.move 5 (fun z => if decide (z = 0 ∨ z = 1 ∨ z = -2) = true then 1 else 0) = .fwd
      simpa only [decide_eq_true_eq] using hV
    · change alg.move 5 (fun z => if decide (z = 0 ∨ z = 2) = true then 1 else 0) = .fwd
      simpa only [decide_eq_true_eq] using hD
  let base := fun q => y + ffIbShift q
  let P := fun (q s : ℕ) j => base q +
    (if place j < s then ffIbNew (ffIbPhase q) (key j) else ffIbOld (ffIbPhase q) (key j))
  let tag := fun q s a => ffIbTag (ffIbPhase q) (key a) extra (seen (key a) s)
  have hsupport (q s : ℕ) (a) (ha : place a = s) (x : ZMod 5) :
      (∃ j, P q s j = base q + x) ↔
        ffIbSupport (ffIbPhase q) (key a) extra (seen (key a) s) x := by
    constructor
    · rintro ⟨j, hj⟩
      have hx : (if place j < s then ffIbNew (ffIbPhase q) (key j)
          else ffIbOld (ffIbPhase q) (key j)) = x := add_left_cancel hj
      by_cases hja : key j = key a
      · by_cases hjs : place j < s
        · exact Or.inr (Or.inr ⟨(hseen _ _).mpr ⟨j, hja, hjs⟩,
            by simpa only [hjs, ite_true, hja] using hx.symm⟩)
        · exact Or.inr (Or.inl (by simpa only [hjs, ite_false, hja] using hx.symm))
      · have he : place j < s ↔ key j < key a := ha ▸ hcut j a hja
        have hp : key j ≠ 0 ∨ extra = true := by
          by_cases hj₀ : key j = 0
          · exact Or.inr (hextra.mpr ⟨j, hj₀⟩)
          · exact Or.inl hj₀
        exact Or.inl ⟨key j, hja, hp, by simpa only [he] using hx.symm⟩
    · rintro (⟨i, hi, hp, hx⟩ | hx | ⟨hb, hx⟩)
      · obtain ⟨j, hj⟩ := hgroup i hp
        have hja : key j ≠ key a := by simpa only [hj] using hi
        have he : place j < s ↔ i < key a := by
          rw [← ha, ← hj]
          exact hcut j a hja
        exact ⟨j, by simpa only [P, he, hj] using congrArg (base q + ·) hx.symm⟩
      · exact ⟨a, by simp [P, ha, hx]⟩
      · obtain ⟨j, hj, hjs⟩ := (hseen _ _).mp hb
        exact ⟨j, by simp [P, hjs, hj, hx]⟩
  have hmove (q s : ℕ) (a) (ha : place a = s) :
      P q (s + 1) a = dest .none alg (P q s) (ffIbDir (tag q s a)) a := by
    have ht := ffIb_table (ffIbPhase q) (key a) extra (seen (key a) s)
      (hflags a s ha).1 (hflags a s ha).2
    have hhere : P q s a = base q + ffIbOld (ffIbPhase q) (key a) := by
      simp [P, ha]
    have hthere : P q (s + 1) a = base q + ffIbNew (ffIbPhase q) (key a) := by
      simp [P, ha]
    have hv : view .none (P q s) (P q s a) (ffIbDir (tag q s a)) =
        (fun z => if ffIbPattern (tag q s a) z = true then 1 else 0) := by
      apply cv_view_of
      intro z
      rw [hhere, add_assoc (base q), hsupport q s a ha]
      exact ht.1 z
    rw [dest, hv, hanswer, hhere, hthere]
    simpa only [add_assoc] using congrArg (base q + ·) ht.2.1
  have hk₀ : 0 < alg.robots := by omega
  let active := fun t => π ⟨t % alg.robots, Nat.mod_lt _ hk₀⟩
  have hactive (t : ℕ) : place (active t) = t % alg.robots := by simp [place, active]
  let lap := fun t : ℕ =>
    Nat.rec (motive := fun _ => ℕ) 0 (fun t q => if t % alg.robots + 1 < alg.robots then q else q + 1) t
  let pos := fun t => P (lap t) (t % alg.robots)
  have hboundary (q : ℕ) : P (q + 1) 0 = P q alg.robots := by
    funext j
    have hj : place j < alg.robots := (π.symm j).isLt
    simpa only [P, base, Nat.not_lt_zero, ite_false, hj, ite_true, add_assoc] using
      congrArg (y + ·) (ffIb_boundary q (key j))
  have hnext (t : ℕ) : pos (t + 1) = P (lap t) (t % alg.robots + 1) := by
    have hmod : (t + 1) % alg.robots = (t % alg.robots + 1) % alg.robots :=
      (Nat.add_mod t 1 alg.robots).trans
        (by simpa only [Nat.mod_mod] using (Nat.add_mod (t % alg.robots) 1 alg.robots).symm)
    have hlap : lap (t + 1) =
        (if t % alg.robots + 1 < alg.robots then lap t else lap t + 1) := rfl
    change P (lap (t + 1)) ((t + 1) % alg.robots) = _
    rw [hlap, hmod]
    split_ifs with ht
    · rw [Nat.mod_eq_of_lt ht]
    · have hrem := Nat.mod_lt t hk₀
      have he : t % alg.robots + 1 = alg.robots := by omega
      rw [he, Nat.mod_self]
      exact hboundary _
  have hstart : pos 0 = c := by
    funext j
    change P 0 0 j = c j
    calc
      P 0 0 j = y + ffIbOld 0 (key j) := by simp [P, base, ffIbShift, ffIbPhase]
      _ = c j := by rw [(hraw j).1]; abel
  refine ⟨{ pos := pos
            active := cv_sched alg.robots hk₀ π
            orient := fun t _ => ffIbDir (tag (lap t) (t % alg.robots) (active t))
            start := hstart
            step_active := ?_
            step_idle := ?_
            sched := ffIb_schedule axes hs ho alg.robots hk₀ π }, ?_⟩
  · intro t j hj
    have hj' : j = active t := Set.mem_singleton_iff.mp hj
    subst j
    rw [hm, hnext t]
    exact hmove (lap t) (t % alg.robots) (active t) (hactive t)
  · intro t j hj
    have hne : place j ≠ t % alg.robots := fun h =>
      hj (Set.mem_singleton_iff.mpr (hinj (h.trans (hactive t).symm)))
    have he : place j < t % alg.robots + 1 ↔ place j < t % alg.robots := by omega
    rw [hnext t]
    change P (lap t) (t % alg.robots + 1) j = P (lap t) (t % alg.robots) j
    simp only [P, he]
  · apply not_gathers_of_forall
    intro t hg
    let q := lap t
    let s := t % alg.robots
    let a := active t
    have ha : place a = s := hactive t
    have ht := ffIb_table (ffIbPhase q) (key a) extra (seen (key a) s)
      (hflags a s ha).1 (hflags a s ha).2
    obtain ⟨x, z, hxz, hx, hz⟩ := ht.2.2
    obtain ⟨j, hj⟩ := (hsupport q s a ha x).mpr hx
    obtain ⟨l, hl⟩ := (hsupport q s a ha z).mpr hz
    have he : P q s j = P q s l := by
      change pos t j = pos t l
      exact hg j l
    exact hxz (add_left_cancel (hj.symm.trans (he.trans hl)))

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
