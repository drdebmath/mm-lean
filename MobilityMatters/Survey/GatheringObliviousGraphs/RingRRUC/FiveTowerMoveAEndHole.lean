module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 moves, the pair robots step away: case EndHole

Piece of hub task 1404 (`RingRRUC.fiveTower_moveA`, [Navarra2025Oblivious] Theorem III.3, p.5).
Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`, at
least one on `1` and on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run, chosen by the adversary; orientation free per activation).  Start views:
`V1 = {0,1,3}` (`bwd`), `V2 = {0,2,4}` (`fwd`): a pair robot steps away from its partner;
`V3 = {0,2,3}` moves (the adversary picks the side).
Case: an end robot must move and can move into the hole; an inner robot can stay.
WARNING: the sibling from-start theorems cannot be chained after a prefix, because the
round-robin order is fixed from round 0: build the adversary directly (closed-form positions plus
an invariant, as in `RingRRUC/FullTower.lean`, `RingRRUC/FiveTowerToggle.lean`), or prove a
continuation lemma here.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- **At most one empty node** (the invariant of the adversary of this file).

Proof of `fiveTower_moveA_endHole` (hub task 1441): the round-robin order starts with a tower
robot, which moves `0 → 4` (view `V1`, `bwd`), giving four occupied nodes.  From then on the
adversary keeps at most one node empty: with all five nodes occupied any move is harmless; with
one hole, an inner robot gets a frame in which it stays (`hIs`) and an end robot a frame in which
it moves into the hole (`hH`).  A single move empties at most its own node, so the invariant holds
for ever, and a configuration of the 5-ring with at most one empty node is not gathered.
The orientations are chosen greedily (`ehCh`), the order is fixed from round 0 (`ehSched`).

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, p.5 (this case) | `fiveTower_moveA_endHole` | PROVED |
-/
abbrev EhInv {n k : ℕ} (c : Fin k → ZMod n) : Prop :=
  ∀ x y : ZMod n, x ≠ y → (∃ j, c j = x) ∨ (∃ j, c j = y)

/-- Moving robot `j` to `d` keeps at most one empty node when every node other than `d` and `h`
holds another robot. -/
theorem eh_inv_upd {n k : ℕ} (c : Fin k → ZMod n) (j : Fin k) (d h : ZMod n)
    (hcov : ∀ x, x ≠ d → x ≠ h → ∃ i, i ≠ j ∧ c i = x) : EhInv (Function.update c j d) := by
  intro x y hxy
  by_cases hx : x = d
  · exact Or.inl ⟨j, by rw [Function.update_self, hx]⟩
  by_cases hy : y = d
  · exact Or.inr ⟨j, by rw [Function.update_self, hy]⟩
  by_cases hxh : x = h
  · have hyh : y ≠ h := fun e => hxy (hxh.trans e.symm)
    obtain ⟨i, hij, hi⟩ := hcov y hy hyh
    exact Or.inr ⟨i, by rw [Function.update_of_ne hij, hi]⟩
  · obtain ⟨i, hij, hi⟩ := hcov x hx hxh
    exact Or.inl ⟨i, by rw [Function.update_of_ne hij, hi]⟩

/-! Finite facts on the ring of five nodes (hole `h`). -/

/-- On the ring of five nodes (`m = 5`), a node `p` distinct from the hole `h` is one of the four successors `h + 1`, `h + 2`, `h + 3` or `h + 4`. Used to case-split on the activated robot's position relative to the hole. -/
theorem eh_f_part : ∀ m, m = 5 → ∀ h p : ZMod m, p ≠ h →
    p = h + 1 ∨ p = h + 2 ∨ p = h + 3 ∨ p = h + 4 := by
  rintro m rfl
  decide

/-- Finite check on `ZMod 5`: for `m = 5`, the indicator that `h + 1 + sign true * z` differs from `h` is `1` exactly when `z` is `0`, `1`, `2` or `3`, and `0` otherwise. This is the occupancy-pattern classification for a robot at `h + 1` under orientation `true`. -/
theorem eh_f_e1t : ∀ m, m = 5 → ∀ h z : ZMod m, (if h + 1 + sign true * z ≠ h then 1 else 0 : ℕ) =
    if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0 := by
  rintro m rfl
  decide

/-- Finite check on `ZMod 5`: for `m = 5`, the indicator that `h + 1 + sign false * z` differs from `h` is `1` exactly when `z` is `0`, `2`, `3` or `4`, and `0` otherwise. This is the occupancy-pattern classification for a robot at `h + 1` under orientation `false`. -/
theorem eh_f_e1f : ∀ m, m = 5 → ∀ h z : ZMod m, (if h + 1 + sign false * z ≠ h then 1 else 0 : ℕ) =
    if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0 := by
  rintro m rfl
  decide

/-- Finite check on `ZMod 5`: for `m = 5`, the indicator that `h + 4 + sign true * z` differs from `h` is `1` exactly when `z` is `0`, `2`, `3` or `4`, and `0` otherwise. This is the occupancy-pattern classification for a robot at `h + 4` under orientation `true`. -/
theorem eh_f_e4t : ∀ m, m = 5 → ∀ h z : ZMod m, (if h + 4 + sign true * z ≠ h then 1 else 0 : ℕ) =
    if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0 := by
  rintro m rfl
  decide

/-- Finite check on `ZMod 5`: for `m = 5`, the indicator that `h + 4 + sign false * z` differs from `h` is `1` exactly when `z` is `0`, `1`, `2` or `3`, and `0` otherwise. This is the occupancy-pattern classification for a robot at `h + 4` under orientation `false`. -/
theorem eh_f_e4f : ∀ m, m = 5 → ∀ h z : ZMod m, (if h + 4 + sign false * z ≠ h then 1 else 0 : ℕ) =
    if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0 := by
  rintro m rfl
  decide

/-- Finite check on `ZMod 5`: for `m = 5`, the indicator that `h + 2 + sign true * z` differs from `h` is `1` exactly when `z` is `0`, `1`, `2` or `4`, and `0` otherwise. This is the occupancy-pattern classification for an inner robot at `h + 2` under orientation `true`. -/
theorem eh_f_i2t : ∀ m, m = 5 → ∀ h z : ZMod m, (if h + 2 + sign true * z ≠ h then 1 else 0 : ℕ) =
    if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0 := by
  rintro m rfl
  decide

/-- Finite check on `ZMod 5`: for `m = 5`, the indicator that `h + 2 + sign false * z` differs from `h` is `1` exactly when `z` is `0`, `1`, `3` or `4`, and `0` otherwise. This is the occupancy-pattern classification for an inner robot at `h + 2` under orientation `false`. -/
theorem eh_f_i2f : ∀ m, m = 5 → ∀ h z : ZMod m, (if h + 2 + sign false * z ≠ h then 1 else 0 : ℕ) =
    if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0 := by
  rintro m rfl
  decide

/-- Finite check on `ZMod 5`: for `m = 5`, the indicator that `h + 3 + sign true * z` differs from `h` is `1` exactly when `z` is `0`, `1`, `3` or `4`, and `0` otherwise. This is the occupancy-pattern classification for an inner robot at `h + 3` under orientation `true`. -/
theorem eh_f_i3t : ∀ m, m = 5 → ∀ h z : ZMod m, (if h + 3 + sign true * z ≠ h then 1 else 0 : ℕ) =
    if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0 := by
  rintro m rfl
  decide

/-- Finite check on `ZMod 5`: for `m = 5`, the indicator that `h + 3 + sign false * z` differs from `h` is `1` exactly when `z` is `0`, `1`, `2` or `4`, and `0` otherwise. This is the occupancy-pattern classification for an inner robot at `h + 3` under orientation `false`. -/
theorem eh_f_i3f : ∀ m, m = 5 → ∀ h z : ZMod m, (if h + 3 + sign false * z ≠ h then 1 else 0 : ℕ) =
    if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0 := by
  rintro m rfl
  decide

/-- Finite check on `ZMod 5`: for `m = 5`, an end robot moves into the hole `h` in each of the four orientation/move combinations: from `h + 1` via `Move.bwd` under `true` or via `Move.fwd` under `false`, and from `h + 4` via `Move.bwd` under `false` or via `Move.fwd` under `true`. -/
theorem eh_f_dest : ∀ m, m = 5 → ∀ h : ZMod m,
    h + 1 + sign true * (Move.delta Move.bwd : ZMod m) = h ∧
    h + 1 + sign false * (Move.delta Move.fwd : ZMod m) = h ∧
    h + 4 + sign false * (Move.delta Move.bwd : ZMod m) = h ∧
    h + 4 + sign true * (Move.delta Move.fwd : ZMod m) = h := by
  rintro m rfl
  decide

/-- Finite check on `ZMod 5`: for `m = 5`, the three nodes `a + 1`, `a + 2` and `a` are pairwise distinct. Used to show that a configuration occupying two distinct nodes among these cannot be gathered. -/
theorem eh_f_ng : ∀ m, m = 5 → ∀ a : ZMod m, a + 1 ≠ a + 2 ∧ a + 1 ≠ a ∧ a + 2 ≠ a := by
  rintro m rfl
  decide

/-- Finite facts about the normalised start on the ring of five nodes (`m = 5`): `0` differs from `1` and from `3`; every node other than `4` and `2` is `0`, `1` or `3`; and a robot at `0` moving `Move.bwd` under orientation `true` lands at `4`. -/
theorem eh_f_start : ∀ m, m = 5 → (0 : ZMod m) ≠ 1 ∧ (0 : ZMod m) ≠ 3 ∧
    (∀ x : ZMod m, x ≠ 4 → x ≠ 2 → x = 0 ∨ x = 1 ∨ x = 3) ∧
    (0 : ZMod m) + sign true * (Move.delta Move.bwd : ZMod m) = 4 := by
  rintro m rfl
  decide

/-- A configuration of the 5-ring with at most one empty node is not gathered. -/
theorem eh_ng {n k : ℕ} (h5 : n = 5) (c : Fin k → ZMod n) (r : Fin k) (hc : EhInv c) :
    ¬ Gathered c := by
  intro hg
  obtain ⟨h12, h1, h2⟩ := eh_f_ng n h5 (c r)
  rcases hc _ _ h12 with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact h1 (by rw [← hi]; exact hg i r)
  · exact h2 (by rw [← hi]; exact hg i r)

/-- **One step of the adversary**: from a configuration with at most one empty node, the
activated robot has a frame after whose move at most one node is empty. -/
theorem eh_step (alg : RingProgram) {n : ℕ} (h5 : n = 5)
    (hH : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd ∨
      alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd)
    (hIs : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨
      alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (c : Fin alg.robots → ZMod n) (hc : EhInv c) (j : Fin alg.robots) :
    ∃ o, EhInv (Function.update c j (dest .none alg c o j)) := by
  classical
  by_cases hfull : ∀ x, ∃ i, c i = x
  · refine ⟨true, eh_inv_upd c j _ (c j) (fun x _ hx => ?_)⟩
    obtain ⟨i, hi⟩ := hfull x
    exact ⟨i, fun hij => hx (by rw [← hi, hij]), hi⟩
  simp only [not_forall, not_exists] at hfull
  obtain ⟨h, hh⟩ := hfull
  have hP : ∀ x, x ≠ h ↔ ∃ i, c i = x := by
    intro x
    constructor
    · intro hx
      rcases hc x h hx with hx' | ⟨i, hi⟩
      · exact hx'
      · exact absurd hi (hh i)
    · rintro ⟨i, rfl⟩
      exact hh i
  have hend : ∀ o, dest .none alg c o j = h →
      EhInv (Function.update c j (dest .none alg c o j)) := by
    intro o hd
    refine eh_inv_upd c j _ (c j) (fun x hx hxj => ?_)
    rw [hd] at hx
    obtain ⟨i, hi⟩ := (hP x).1 hx
    exact ⟨i, fun hij => hxj (by rw [← hi, hij]), hi⟩
  have hstay : ∀ o, dest .none alg c o j = c j →
      EhInv (Function.update c j (dest .none alg c o j)) := by
    intro o hd
    rw [hd, Function.update_eq_self]
    exact hc
  obtain ⟨d1t, d1f, d4f, d4t⟩ := eh_f_dest n h5 h
  rcases eh_f_part n h5 h (c j) (hh j) with hp | hp | hp | hp
  · rcases hH with hb | hf
    · exact ⟨true, hend true
        ((tower5_dest_of alg c _ hP j _ hp true _ (eh_f_e1t n h5 h) _ hb).trans d1t)⟩
    · exact ⟨false, hend false
        ((tower5_dest_of alg c _ hP j _ hp false _ (eh_f_e1f n h5 h) _ hf).trans d1f)⟩
  · rcases hIs with hst | hst
    · exact ⟨true, hstay true (tower5_stay_of alg c _ hP j _ hp true _ (eh_f_i2t n h5 h) hst)⟩
    · exact ⟨false, hstay false (tower5_stay_of alg c _ hP j _ hp false _ (eh_f_i2f n h5 h) hst)⟩
  · rcases hIs with hst | hst
    · exact ⟨false, hstay false (tower5_stay_of alg c _ hP j _ hp false _ (eh_f_i3f n h5 h) hst)⟩
    · exact ⟨true, hstay true (tower5_stay_of alg c _ hP j _ hp true _ (eh_f_i3t n h5 h) hst)⟩
  · rcases hH with hb | hf
    · exact ⟨false, hend false
        ((tower5_dest_of alg c _ hP j _ hp false _ (eh_f_e4f n h5 h) _ hb).trans d4f)⟩
    · exact ⟨true, hend true
        ((tower5_dest_of alg c _ hP j _ hp true _ (eh_f_e4t n h5 h) _ hf).trans d4t)⟩

/-- The robot activated in round `t` (round robin in the order `π`). -/
def ehAct (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) : Fin k :=
  π ⟨t % k, Nat.mod_lt t hk⟩

/-- Round robin in the order `π`. -/
def ehSched (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) : Schedule.RoundSchedule (Fin k) :=
  fun t => {ehAct k hk π t}

theorem ehSched_allows (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    axes.scheduler.allows axes.order (ehSched k hk π) := by
  rw [hs, ho]
  refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, π, fun t j htj => ?_⟩
  · intro a t
    obtain ⟨t', ht', hmem⟩ := rrSchedule_fair k hk (π.symm a) t
    refine ⟨t', ht', ?_⟩
    simp only [rrSchedule, Set.mem_singleton_iff] at hmem
    simp only [ehSched, ehAct, Set.mem_singleton_iff]
    rw [← hmem]
    simp
  · have hj : (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = j := Fin.ext htj
    simp only [ehSched, ehAct, hj]

/-- The adversary's frame for robot `j` in configuration `c`: one keeping at most one empty
node, if there is one. -/
noncomputable def ehCh (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n)
    (j : Fin alg.robots) : Bool :=
  haveI := Classical.propDecidable (∃ o, EhInv (Function.update c j (dest .none alg c o j)))
  if h : ∃ o, EhInv (Function.update c j (dest .none alg c o j)) then Classical.choose h else true

theorem ehCh_spec (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n)
    (j : Fin alg.robots) (h : ∃ o, EhInv (Function.update c j (dest .none alg c o j))) :
    EhInv (Function.update c j (dest .none alg c (ehCh alg c j) j)) := by
  unfold ehCh
  split
  · rename_i h'
    exact Classical.choose_spec h'
  · contradiction

/-- The positions of the adversary's run. -/
noncomputable def ehPos (alg : RingProgram) {n : ℕ} (s0 : Fin alg.robots → ZMod n)
    (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots)) : ℕ → Fin alg.robots → ZMod n
  | 0 => s0
  | t + 1 => Function.update (ehPos alg s0 hk π t) (ehAct alg.robots hk π t)
      (dest .none alg (ehPos alg s0 hk π t)
        (ehCh alg (ehPos alg s0 hk π t) (ehAct alg.robots hk π t)) (ehAct alg.robots hk π t))

theorem ehPos_succ (alg : RingProgram) {n : ℕ} (s0 : Fin alg.robots → ZMod n)
    (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots)) (t : ℕ) :
    ehPos alg s0 hk π (t + 1) = Function.update (ehPos alg s0 hk π t) (ehAct alg.robots hk π t)
      (dest .none alg (ehPos alg s0 hk π t)
        (ehCh alg (ehPos alg s0 hk π t) (ehAct alg.robots hk π t)) (ehAct alg.robots hk π t)) :=
  rfl

/-- The adversary's run is an execution; if it is never gathered, it does not gather. -/
theorem eh_run (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    (hng : ∀ t, ¬ Gathered (ehPos alg (w.start alg.robots) hk π t)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  refine ⟨⟨ehPos alg (w.start alg.robots) hk π, ehSched alg.robots hk π,
    fun t j => ehCh alg (ehPos alg (w.start alg.robots) hk π t) j, rfl, ?_, ?_,
    ehSched_allows axes hs ho _ hk π⟩, not_gathers_of_forall hng⟩
  · intro t j hj
    simp only [ehSched, Set.mem_singleton_iff] at hj
    subst hj
    rw [hm, ehPos_succ, Function.update_self]
  · intro t j hj
    simp only [ehSched, Set.mem_singleton_iff] at hj
    rw [ehPos_succ, Function.update_of_ne hj]

/-- **The 5-ring tower start, the pair robots step away: EndHole** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTower_moveA_endHole
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hE1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay) (hE2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hH : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd)
    (hIs : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  -- The hypotheses h3, h2, hE1, hE2 are not needed: the adversary never meets those views.
  have _unused := And.intro h3 (And.intro h2 (And.intro hE1 hE2))
  obtain ⟨hall, ⟨r, i0, hri, hr, hi0⟩, ⟨b1, hb1⟩, ⟨c3, hc3⟩⟩ := hn
  have hk : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  let π : Equiv.Perm (Fin alg.robots) := Equiv.swap ⟨0, hk⟩ r
  have hπ0 : ehAct alg.robots hk π 0 = r := by
    simp [ehAct, π]
  obtain ⟨n01, n03, hcov4, hfirst⟩ := eh_f_start w.n h5
  have hP0 : ∀ x, (x = 0 ∨ x = 1 ∨ x = 3) ↔ ∃ j, w.start alg.robots j = x := by
    intro x
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨r, hr⟩, ⟨b1, hb1⟩, ⟨c3, hc3⟩]
    · rintro ⟨j, rfl⟩
      exact hall j
  have hd : dest .none alg (w.start alg.robots) true r = 4 :=
    (tower5_dest_of alg _ _ hP0 r 0 hr true _ (tower5_f_v1 w.n h5) _ h1).trans hfirst
  have hi0r : i0 ≠ r := fun h => hri h.symm
  have hb1r : b1 ≠ r := fun h => n01 (by rw [← hr, ← hb1, h])
  have hc3r : c3 ≠ r := fun h => n03 (by rw [← hr, ← hc3, h])
  refine eh_run axes hm hs ho alg w hk π (fun t => ?_)
  rcases t with _ | t
  · intro hg
    exact n01 (by rw [← hr, ← hb1]; exact hg r b1)
  refine eh_ng h5 _ r ?_
  induction t with
  | zero =>
    rw [ehPos_succ]
    apply ehCh_spec
    rw [hπ0]
    refine ⟨true, ?_⟩
    show EhInv (Function.update (w.start alg.robots) r (dest .none alg (w.start alg.robots) true r))
    rw [hd]
    refine eh_inv_upd _ r 4 2 (fun x hx4 hx2 => ?_)
    rcases hcov4 x hx4 hx2 with rfl | rfl | rfl
    · exact ⟨i0, hi0r, hi0⟩
    · exact ⟨b1, hb1r, hb1⟩
    · exact ⟨c3, hc3r, hc3⟩
  | succ t ih =>
    rw [ehPos_succ alg _ hk π (t + 1)]
    exact ehCh_spec alg _ _ (eh_step alg h5 hH hIs _ ih _)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
