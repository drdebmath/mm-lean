module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The 5-ring tower start, pair robots only toward, two or more robots on 3, hole-neighbours always move and can step in: case FarStay

Piece of hub task 1539 (`RingRRUC.fiveTower_moveT_towardManyAdjIn`, via 1436, 1403, 1375, [Navarra2025Oblivious] Theorem III.3, p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least one on `1`, at least two on `3`, any team.  No multiplicity detection, sequential round-robin scheduler (ONE fixed cyclic order for the whole run, orientation free per activation).  Pair robots only move toward the partner (`move V1 = fwd`, `move V2 = bwd`); the robot on `3` (`V3 = {0,2,3}`) moves.  Four-node views: `M1 = {0,2,3,4}` / `M4 = {0,1,2,3}` (robot next to the hole; here never stay, and `M1 = fwd` or `M4 = bwd`, so the adversary can make it step INTO the hole), `M2 = {0,1,3,4}` / `M3 = {0,1,2,4}` (robot two steps from the hole: `M2`/`fwd`, `M3`/`bwd` step toward the hole, `M2`/`bwd`, `M3`/`fwd` cross).  Full view `F = {0,1,2,3,4}` (symmetric: the adversary picks the side of a move).

Case of this file: far robots (two steps from the hole) can be frozen.  Suggested adversary (an invariant, not a closed form): round-robin order with a robot of `3` first; it sees `V3` and is sent to `2` (four occupied nodes, `3` stays occupied).  From then on keep at least four occupied nodes: a robot next to the hole is sent INTO the hole (`hin`; its node may empty, the hole moves, or all five nodes become occupied), a far robot gets the orientation of its staying view, a robot in the full configuration moves anywhere (one move empties at most one node).  Build the run by recursion with a position-dependent orientation choice (patterns `RingRRUC/FiveTowerToggle.lean`, `FiveFourEndOut.lean`) and prove the invariant by induction; two or more occupied nodes means never gathered.

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjInFarStay` | PROVED |

Proof (hub task 2028): the order is `swap 0 i` with `i` a robot of `3` that shares its node.  The
run `fsPos` is built by recursion: the active robot gets an orientation (`fsOr`, chosen
classically) after which at most one node is free (`fsBig`), if one exists.  Round 0: the robot
of `3` sees `V3`, moves (`h3`) to `2` or `4`, and `3` stays occupied (`fs_first`).  Later rounds
(`fs_exists`): a robot sharing its node, or alone with every other node occupied, keeps `fsBig`
whatever it does; a lone robot next to the single free node is sent into it (`hin`), one two
steps away stays (`hfar`) (`fs_choice`).  Four or five occupied nodes, and the start's `0 ≠ 3`,
mean never gathered.  The hypotheses `h1`, `h2`, `hA1`, `hA4` are not used.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- At most one node of the ring is free: every node other than `h` is occupied. -/
def fsBig {n k : ℕ} (c : Fin k → ZMod n) : Prop := ∃ h : ZMod n, ∀ x, x ≠ h → ∃ j, c j = x

/-- The adversary's orientation for the active robot `a` on the configuration `c`: one that
keeps at most one node free after the move, if there is one. -/
noncomputable def fsOr (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n)
    (a : Fin alg.robots) : Bool :=
  open Classical in
  if h : ∃ o, fsBig (Function.update c a (dest .none alg c o a)) then h.choose else true

/-- The orientation chosen by `fsOr` preserves `fsBig`. If `h` says that some orientation `o` makes `Function.update c a (dest .none alg c o a)` have at most one free node, then the classically chosen orientation `fsOr alg c a` does so as well. -/
theorem fsOr_spec (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n) (a : Fin alg.robots)
    (h : ∃ o, fsBig (Function.update c a (dest .none alg c o a))) :
    fsBig (Function.update c a (dest .none alg c (fsOr alg c a) a)) := by
  unfold fsOr
  split
  · next h' => exact h'.choose_spec
  · next h' => exact absurd h h'

/-- The positions of the run: round `t` activates `π (t mod k)` with the orientation `fsOr`. -/
noncomputable def fsPos (alg : RingProgram) {n : ℕ} (s : Fin alg.robots → ZMod n)
    (π : Equiv.Perm (Fin alg.robots)) (hk : 0 < alg.robots) : ℕ → Fin alg.robots → ZMod n
  | 0 => s
  | t + 1 => Function.update (fsPos alg s π hk t) (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩)
      (dest .none alg (fsPos alg s π hk t)
        (fsOr alg (fsPos alg s π hk t) (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩))
        (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩))

/-- Round `0` of the run `fsPos alg s π hk` is the initial configuration `s`, for every permutation `π` and every proof `hk : 0 < alg.robots`. -/
theorem fsPos_zero (alg : RingProgram) {n : ℕ} (s : Fin alg.robots → ZMod n)
    (π : Equiv.Perm (Fin alg.robots)) (hk : 0 < alg.robots) : fsPos alg s π hk 0 = s := rfl

/-- The step from round `t` to round `t + 1`: the active robot is `π ⟨t % alg.robots, Nat.mod_lt _ hk⟩`, it receives the orientation `fsOr alg (fsPos alg s π hk t)` for that robot, and `fsPos alg s π hk (t + 1)` is `fsPos alg s π hk t` updated at the active robot to `dest .none alg (fsPos alg s π hk t) (fsOr …) (π …)`. -/
theorem fsPos_succ (alg : RingProgram) {n : ℕ} (s : Fin alg.robots → ZMod n)
    (π : Equiv.Perm (Fin alg.robots)) (hk : 0 < alg.robots) (t : ℕ) :
    fsPos alg s π hk (t + 1) =
      Function.update (fsPos alg s π hk t) (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩)
        (dest .none alg (fsPos alg s π hk t)
          (fsOr alg (fsPos alg s π hk t) (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩))
          (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩)) := rfl

/-- Updating a different robot does not move robot `j`. If `hj : c j = x` and `ha : c a ≠ x`, then `a ≠ j`, so `Function.update c a y j = x` for every new position `y` of robot `a`. -/
theorem fs_upd_keep {n k : ℕ} (c : Fin k → ZMod n) (a j : Fin k) (x y : ZMod n) (hj : c j = x)
    (ha : c a ≠ x) : Function.update c a y j = x := by
  have hja : j ≠ a := by
    rintro rfl
    exact ha hj
  rw [Function.update_of_ne hja]
  exact hj

/-- The moving robot shares its node: every move keeps the occupied nodes other than its target. -/
theorem fs_keep {n k : ℕ} (c : Fin k → ZMod n) (a j : Fin k) (hja : j ≠ a) (hj : c j = c a)
    (hc : fsBig c) (y : ZMod n) : fsBig (Function.update c a y) := by
  obtain ⟨h, hh⟩ := hc
  refine ⟨h, fun x hx => ?_⟩
  obtain ⟨j', hj'⟩ := hh x hx
  by_cases e : j' = a
  · subst e
    refine ⟨j, ?_⟩
    rw [Function.update_of_ne hja, hj, hj']
  · exact ⟨j', by rw [Function.update_of_ne e, hj']⟩

/-- Every node other than that of the moving robot is occupied: any move keeps that. -/
theorem fs_alone_any {n k : ℕ} (c : Fin k → ZMod n) (a : Fin k)
    (hc : ∀ x, x ≠ c a → ∃ j, c j = x) (y : ZMod n) : fsBig (Function.update c a y) := by
  refine ⟨c a, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := hc x hx
  exact ⟨j, fs_upd_keep c a j x y hj (Ne.symm hx)⟩

/-- A lone robot that moves into the free node `h` keeps one free node, its own. -/
theorem fs_alone_hole {n k : ℕ} (c : Fin k → ZMod n) (a : Fin k) (h : ZMod n)
    (hh : ∀ x, x ≠ h → ∃ j, c j = x) :
    fsBig (Function.update c a h) := by
  refine ⟨c a, fun x hx => ?_⟩
  by_cases e : x = h
  · subst e
    exact ⟨a, Function.update_self _ _ _⟩
  · obtain ⟨j, hj⟩ := hh x e
    exact ⟨j, fs_upd_keep c a j x _ hj (Ne.symm hx)⟩

/-- The capped count of robots at `y` when `h` is the only possible free node. From `hh`, every `x ≠ h` is occupied, and from `hoc` no robot is at `h`; hence `cap .none (count c y)` is `0` when `y = h` and `1` otherwise. -/
theorem fs_cnt {n k : ℕ} (c : Fin k → ZMod n) (h : ZMod n) (hh : ∀ x, x ≠ h → ∃ j, c j = x)
    (hoc : ∀ j, c j ≠ h) (y : ZMod n) : cap .none (count c y) = if y = h then 0 else 1 := by
  show min (count c y) 1 = _
  split_ifs with hy
  · have : count c y = 0 := by
      unfold count
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj
      exact hoc j (hj.trans hy)
    simp [this]
  · obtain ⟨j, hj⟩ := hh y hy
    have : 0 < count c y :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    omega

/-- **The orientation choice** with one free node at offset `d` from the robot: it moves into
the free node (`hin`) or stays (`hfar`). -/
theorem fs_choice (move : (ZMod 5 → ℕ) → Move)
    (hin : move (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd ∨
      move (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd)
    (hfar : move (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay ∨
      move (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay)
    (d : ZMod 5) (hd : d ≠ 0) :
    ∃ o : Bool, (sign o : ZMod 5) *
        (move (fun z : ZMod 5 => if (sign o : ZMod 5) * z = d then 0 else 1)).delta = d ∨
      (sign o : ZMod 5) *
        (move (fun z : ZMod 5 => if (sign o : ZMod 5) * z = d then 0 else 1)).delta = 0 := by
  have hA1t : (fun z : ZMod 5 => if sign true * z = 1 then 0 else 1) =
      fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0 := by
    funext z; revert z; decide
  have hA4f : (fun z : ZMod 5 => if sign false * z = 1 then 0 else 1) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0 := by
    funext z; revert z; decide
  have hA1f : (fun z : ZMod 5 => if sign false * z = 4 then 0 else 1) =
      fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0 := by
    funext z; revert z; decide
  have hA4t : (fun z : ZMod 5 => if sign true * z = 4 then 0 else 1) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0 := by
    funext z; revert z; decide
  have hM2t : (fun z : ZMod 5 => if sign true * z = 2 then 0 else 1) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0 := by
    funext z; revert z; decide
  have hM3f : (fun z : ZMod 5 => if sign false * z = 2 then 0 else 1) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0 := by
    funext z; revert z; decide
  have hM3t : (fun z : ZMod 5 => if sign true * z = 3 then 0 else 1) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0 := by
    funext z; revert z; decide
  have hM2f : (fun z : ZMod 5 => if sign false * z = 3 then 0 else 1) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0 := by
    funext z; revert z; decide
  have hd' : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by
    revert d; decide
  rcases hd' with rfl | rfl | rfl | rfl
  · rcases hin with hA | hA
    · exact ⟨true, Or.inl (by rw [hA1t, hA]; decide)⟩
    · exact ⟨false, Or.inl (by rw [hA4f, hA]; decide)⟩
  · rcases hfar with hA | hA
    · exact ⟨true, Or.inr (by rw [hM2t, hA]; decide)⟩
    · exact ⟨false, Or.inr (by rw [hM3f, hA]; decide)⟩
  · rcases hfar with hA | hA
    · exact ⟨false, Or.inr (by rw [hM2f, hA]; decide)⟩
    · exact ⟨true, Or.inr (by rw [hM3t, hA]; decide)⟩
  · rcases hin with hA | hA
    · exact ⟨false, Or.inl (by rw [hA1f, hA]; decide)⟩
    · exact ⟨true, Or.inl (by rw [hA4t, hA]; decide)⟩

/-- **The invariant step**: with at most one free node, some orientation of the active robot
keeps at most one node free. -/
theorem fs_exists {n : ℕ} (hn : n = 5) (alg : RingProgram)
    (hin : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd ∨
      alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd)
    (hfar : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay ∨
      alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay)
    (c : Fin alg.robots → ZMod n) (hc : fsBig c) (a : Fin alg.robots) :
    ∃ o, fsBig (Function.update c a (dest .none alg c o a)) := by
  subst hn
  by_cases hsh : ∃ j, j ≠ a ∧ c j = c a
  · obtain ⟨j, hja, hj⟩ := hsh
    exact ⟨true, fs_keep c a j hja hj hc _⟩
  push Not at hsh
  obtain ⟨h, hh⟩ := hc
  by_cases hpa : c a = h
  · exact ⟨true, fs_alone_any c a (fun x hx => hh x (by rw [← hpa]; exact hx)) _⟩
  by_cases hoc : ∃ j, c j = h
  · refine ⟨true, fs_alone_any c a (fun x _ => ?_) _⟩
    by_cases hxh : x = h
    · subst hxh
      exact hoc
    · exact hh x hxh
  push Not at hoc
  have hv : ∀ o, view .none c (c a) o = fun z => if sign o * z = h - c a then 0 else 1 := by
    intro o
    funext z
    show cap .none (count c (c a + sign o * z)) = _
    rw [fs_cnt c h hh hoc]
    exact if_congr eq_sub_iff_add_eq'.symm rfl rfl
  obtain ⟨o, ho⟩ := fs_choice (alg.move 5) hin hfar (h - c a)
    (sub_ne_zero.mpr (Ne.symm hpa))
  refine ⟨o, ?_⟩
  have hd : dest .none alg c o a = h ∨ dest .none alg c o a = c a := by
    unfold dest
    rw [hv o]
    rcases ho with ho | ho
    · left
      rw [ho]
      ring
    · right
      rw [ho, add_zero]
  rcases hd with hd | hd
  · rw [hd]
    exact fs_alone_hole c a h hh
  · rw [hd, Function.update_eq_self]
    exact ⟨h, hh⟩

/-- The capped count for a start supported only on `0`, `1` and `3`. If `hall` puts every robot at `0`, `1` or `3`, and `h0`, `h1`, `h3` give one robot at each of those nodes, then `cap .none (count s y)` is `1` for `y = 0`, `y = 1` or `y = 3`, and `0` otherwise. -/
theorem fs_cnt3 {k : ℕ} (s : Fin k → ZMod 5)
    (hall : ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3) (h0 : ∃ j, s j = 0) (h1 : ∃ j, s j = 1)
    (h3 : ∃ j, s j = 3) (y : ZMod 5) :
    cap .none (count s y) = if (y = 0 ∨ y = 1 ∨ y = 3) then 1 else 0 := by
  show min (count s y) 1 = _
  split_ifs with h
  · have hex : ∃ j, s j = y := by
      rcases h with rfl | rfl | rfl
      exacts [h0, h1, h3]
    obtain ⟨j, hj⟩ := hex
    have : 0 < count s y :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    omega
  · have : count s y = 0 := by
      unfold count
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj
      have := hall j
      rw [hj] at this
      exact h this
    simp [this]

/-- **The first round**: a robot of `3` (which holds another robot) moves to `2` or `4`, and then
at most one node is free. -/
theorem fs_first {n : ℕ} (hn : n = 5) (alg : RingProgram)
    (h3 : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (s : Fin alg.robots → ZMod n) (hall : ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3)
    (h0 : ∃ j, s j = 0) (h1 : ∃ j, s j = 1) (i i' : Fin alg.robots) (hii : i ≠ i')
    (hi : s i = 3) (hi' : s i' = 3) (o : Bool) :
    fsBig (Function.update s i (dest .none alg s o i)) := by
  subst hn
  have hv : view .none s (s i) o = fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0 := by
    funext z
    show cap .none (count s (s i + sign o * z)) = _
    rw [fs_cnt3 s hall h0 h1 ⟨i, hi⟩, hi]
    revert z
    cases o <;> decide
  have hy : dest .none alg s o i = 2 ∨ dest .none alg s o i = 4 := by
    unfold dest
    rw [hv, hi]
    rcases hmv : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with _ | _ | _
    · exact absurd hmv h3
    · cases o <;> decide
    · cases o <;> decide
  have k0 : ∀ x : ZMod 5, x = 0 ∨ x = 1 → ∃ j, Function.update s i (dest .none alg s o i) j = x := by
    intro x hx
    rcases hx with rfl | rfl
    · obtain ⟨j, hj⟩ := h0
      exact ⟨j, fs_upd_keep s i j _ _ hj (by rw [hi]; decide)⟩
    · obtain ⟨j, hj⟩ := h1
      exact ⟨j, fs_upd_keep s i j _ _ hj (by rw [hi]; decide)⟩
  have k3 : ∃ j, Function.update s i (dest .none alg s o i) j = 3 :=
    ⟨i', by rw [Function.update_of_ne (Ne.symm hii)]; exact hi'⟩
  have kd : ∃ j, Function.update s i (dest .none alg s o i) j = dest .none alg s o i :=
    ⟨i, Function.update_self _ _ _⟩
  rcases hy with hy | hy
  · refine ⟨4, fun x hx => ?_⟩
    have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by revert x; decide
    rcases this with rfl | rfl | rfl | rfl
    · exact k0 _ (Or.inl rfl)
    · exact k0 _ (Or.inr rfl)
    · exact hy ▸ kd
    · exact k3
  · refine ⟨2, fun x hx => ?_⟩
    have : x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 := by revert x; decide
    rcases this with rfl | rfl | rfl | rfl
    · exact k0 _ (Or.inl rfl)
    · exact k0 _ (Or.inr rfl)
    · exact k3
    · exact hy ▸ kd

/-- On the `5`-ring, a configuration with `fsBig` is not gathered. The hypothesis `hc` gives occupied nodes `h + 1` and `h + 2` for the possible free node `h`, and those two nodes are distinct, so `c` cannot have all robots at one node. -/
theorem fs_not_gathered {n k : ℕ} (hn : n = 5) (c : Fin k → ZMod n) (hc : fsBig c) :
    ¬ Gathered c := by
  subst hn
  intro hg
  have a1 : ∀ h : ZMod 5, h + 1 ≠ h := by decide
  have a2 : ∀ h : ZMod 5, h + 2 ≠ h := by decide
  obtain ⟨h, hh⟩ := hc
  obtain ⟨j, hj⟩ := hh (h + 1) (a1 h)
  obtain ⟨j', hj'⟩ := hh (h + 2) (a2 h)
  have e := hg j j'
  rw [hj, hj'] at e
  exact absurd (add_left_cancel e) (by decide)

/-- On the `5`-ring (`hn : n = 5`), the nodes `0` and `3` are distinct: `(0 : ZMod n) ≠ 3`. -/
theorem fs_ne03 {n : ℕ} (hn : n = 5) : (0 : ZMod n) ≠ 3 := by
  subst hn
  decide

/-- The five-tower `FarStay` case: a round-robin, sequential, no-multiplicity-detection execution that never gathers. The start `w.start alg.robots` is supported only on `0`, `1` and `3`, with at least two robots on `0`, at least one on `1` and at least one on `3` (`hn`), and `hc` gives two distinct robots on `3`. The robot on `3` moves on its view (`h3`); `hin` sends a hole-neighbour into the free node and `hfar` keeps a far robot staying. The hypotheses `h1`, `h2`, `hA1` and `hA4` are not used. The conclusion is an `Execution axes w alg` whose positions `e.pos` never gather. -/
theorem fiveTower_moveT_towardManyAdjInFarStay (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hA1 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hA4 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hin : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd)
    (hfar : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨hall, ⟨T1, -, -, hT1, -⟩, ⟨B, hB⟩, -⟩ := hn
  obtain ⟨i, i', hii, hi, hi'⟩ := hc
  have hk : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let π : Equiv.Perm (Fin alg.robots) := Equiv.swap ⟨0, hk⟩ i
  have hπ0 : π ⟨0 % alg.robots, Nat.mod_lt _ hk⟩ = i := by
    rw [show (⟨0 % alg.robots, Nat.mod_lt _ hk⟩ : Fin alg.robots) = ⟨0, hk⟩ from
      Fin.ext (Nat.zero_mod _)]
    exact Equiv.swap_apply_left _ _
  have hbig : ∀ t, fsBig (fsPos alg (w.start alg.robots) π hk (t + 1)) := by
    intro t
    induction t with
    | zero =>
      rw [fsPos_succ, hπ0, fsPos_zero]
      exact fs_first h5 alg h3 _ hall ⟨T1, hT1⟩ ⟨B, hB⟩ i i' hii hi hi' _
    | succ t ih =>
      rw [fsPos_succ]
      exact fsOr_spec alg _ _ (fs_exists h5 alg hin hfar _ ih _)
  refine ⟨{ pos := fsPos alg (w.start alg.robots) π hk
            active := fun t => {π ⟨t % alg.robots, Nat.mod_lt _ hk⟩}
            orient := fun t j => fsOr alg (fsPos alg (w.start alg.robots) π hk t) j
            start := rfl
            step_active := fun t j hj => ?_
            step_idle := fun t j hj => ?_
            sched := ?_ }, ?_⟩
  · have hj' : j = π ⟨t % alg.robots, Nat.mod_lt _ hk⟩ := hj
    subst hj'
    rw [hm, fsPos_succ]
    exact Function.update_self _ _ _
  · have hj' : j ≠ π ⟨t % alg.robots, Nat.mod_lt _ hk⟩ := hj
    rw [fsPos_succ]
    exact Function.update_of_ne hj' _ _
  · rw [hs, ho]
    refine ⟨⟨fun t => ⟨_, rfl⟩, fun a t => ⟨alg.robots * t + (π.symm a).val, ?_, ?_⟩⟩,
      ⟨π, fun t j htj => ?_⟩⟩
    · have := Nat.le_mul_of_pos_left t hk
      omega
    · have hfin : (⟨(alg.robots * t + (π.symm a).val) % alg.robots, Nat.mod_lt _ hk⟩ :
          Fin alg.robots) = π.symm a :=
        Fin.ext (by simp [Nat.mod_eq_of_lt (π.symm a).isLt])
      show a = π ⟨(alg.robots * t + (π.symm a).val) % alg.robots, Nat.mod_lt _ hk⟩
      rw [hfin]
      exact (π.apply_symm_apply a).symm
    · show ({π ⟨t % alg.robots, Nat.mod_lt _ hk⟩} : Set (Fin alg.robots)) = {π j}
      rw [show (⟨t % alg.robots, Nat.mod_lt _ hk⟩ : Fin alg.robots) = j from Fin.ext htj]
  · refine not_gathers_of_forall fun t hg => ?_
    cases t with
    | zero =>
      have e : w.start alg.robots T1 = w.start alg.robots i := hg T1 i
      rw [hT1, hi] at e
      exact fs_ne03 h5 e
    | succ t => exact fs_not_gathered h5 _ (hbig t) hg

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
