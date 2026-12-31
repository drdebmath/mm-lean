module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourWalkingRow

@[expose] public section
/-!
# Two colours and the exact goal: the walking row at a side of the area

Hub task #7487 (continues #7481). Model: `ParticleModel.lean`, unchanged, with its declared restrictions (three particles,
no Δ start, "exact" means that every survivor names the black hole), rotations fixed for the run. Source:
[DiLuna2026Proximity], arXiv 2611.12170v1, Theorem 4 (p. 6); the area and its sides: §II (p. 3); pages are PDF pages. Terms of
`TwoColourWalkingRow.lean`: the row stands along `d`, back end (particle 0, frame `β`), middle particle (1, `τ`), front end
(2, `φ`); `u ≠ 0` is the other colour; `WalkingRow` is `PushRow` or `FollowRow`. "Solver": `P` solves every admitted world.
*Side position*: the back end and the middle particle do not see the boundary; the front end may see any part of it.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for walkers | `twoColourExact_left_walk` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| item (1), the targets, `PushRow`: in the side position the front end goes to one of the five nodes of `Leaves` on seeing the back end contracted; or it takes `u` in place and goes to one of them on seeing the back end push | `twoColourRowSide_targets` | PROVED (CONDITIONAL: solver; `P.colours = 2`; `u ≠ 0`; `PushRow`; proper area; side position; the front end is in the area) |
| item (1), the same for `WalkingRow`: the front end goes to one of the five nodes on seeing the back end contracted, or takes `u` in place | `twoColourRowSide_first` | PROVED (CONDITIONAL: as above, with `WalkingRow`). For `FollowRow` what comes after `u` is NOT PROVED |
| item (1): each target excluded | - | NOT PROVED and not refuted, for none of the five |
| item (2): the arrow of the walking row after ANY run, also one that has seen the boundary | `twoColourRowSide_arrow` | PROVED (CONDITIONAL: `Walks P`; solver; `WalkingRow`; particle 2 is the dead one; the hole and the node it names are more than `R` from the boundary, `R` depends on the rule) |
| item (2), not in the source: the survivors determine the hole up to a translation, after any two runs | `twoColourRowSide_slide` | PROVED (CONDITIONAL: `Walks P`; solver; areas equal up to the translation; both holes more than `R` from the boundary). Every number of colours |
| item (3): is *again* forced? | - | NOT PROVED. By hand, one table of the search: no; see below |
| item (4): the push with the front end straight on, excluded in full | - | NOT PROVED and not refuted |
| why the decisions of the row alone cannot give (4) | `twoColourRowSide_compass` | PROVED: one walker with two colours has the walking row in all frames, along three directions that add up to zero. It is no solver |

**No survey row is proved here**: `obligation_lb_DiLuna2026Proximity_exact_1` needs `thm4`. **No case is excluded in full.**
No walker that solves every admitted world is known; if there is none, the theorems with this hypothesis are vacuous, as
Theorem 4 would have it. `_compass` does not have it.

## The argument

*The targets.* The row starts in the side position, so nothing is assumed about how it came there. The middle particle
pushes and the back end takes `u`, as far from the boundary, since they do not see it (`side_reached`). If the front end then
neither leaves nor takes `u`, no turn changes anything (`side_no_rest`), and by `twoColourWalkingRow_enters` two holes next to the
back end look the same. If it takes `u`, the back end pushes, and the same argument applies again. The five nodes are straight
on, and four nodes off the line. The decisions of `twoColourRowSide_targets` are single decisions; in
`twoColourWalkingRow_stays_fails` the hypothesis was about a whole run.

*The arrow.* `twin_hole` of `TwoColourExact.lean` does not ask what the runs have seen, only that both holes are far from
the boundary. The second run is the death of the walking row on its way, in the same area. So the arrow does not
apply to a hole next to the side, and gives no contradiction for the first node that the front end enters there.

*Why the row alone is not enough.* The direction of the row depends on the frame of the middle particle only. One rule can
walk along `τ + 1`, `τ + 3` and `τ + 5`, so its rows are not confined to a half-plane. An exclusion has to use the turn at the side.

## The search (a guide, not a proof)

About 15 CPU-minutes, ownscratch/lane3/7487, one core per run, all frames equal, row along `d = 3`, `u = 1`. **No rule was
found that survives a side, and no target was refuted.**
- One side, both slopes, start two nodes before it (`wl.cpp`): undecided after 40 to 60 s in all runs, with the decisions of the push
  fixed and with the whole table `table_both.txt` of #7481 fixed.
- The same, split by the target of the front end (five nodes, two views, two slopes, 20 cases, 17 s each): all undecided.
  Corners and whole areas were therefore not tried.
- Open field, a second start with any contracted shape within a straight, bent or Δ row and any colours, which has to walk in
  another direction than the row (`wl2.cpp`, 85 cases, 3 s each, cap 1500): a rule survives in 39, 46 are undecided, none is
  refuted. The search counts two survivors that part for good as a failure; this is a heuristic.
- `table_both.txt` itself walks along `1`, `3` and `5`; this gave `twoColourRowSide_compass`.

*Again, by hand* (`rule_41_0.txt` of #7481, middle particle in the frame `0`, `d = 3`): after one period the middle particle,
on seeing `u` behind and `0` ahead, pushes the back end. The old front end takes `u` and pushes, the old back end goes straight
on with colour `0`, and the row stands along `d + 3` with colours `u`, `0`, `0`. There the middle particle pushes on, so
the row walks along `d + 3` for good. That table is no solver as far as is known.

## What is left

The turn at the side: after the first of the five nodes, what the two others do. One of the five is straight on: then the
middle particle may see the boundary next, and neither `_first` nor `_targets` applies to that position. Both theorems also
hold in the open field, so they force no turn. The hole next to the side has no arrow.
A proof, or a rule that refutes Theorem 4, has to treat how the row gets from one of its directions into another there.

Import closure: 62 files (budget 76): the closure of `TwoColourWalkingRow` and this file.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourPush
open TwoColourFollow TwoColourTurnAbout TwoColourTurnFrames TwoColourTurnHome TwoColourTurnHop TwoColourTurnPush
open TwoColourTurnBack TwoColourTurnInPlace TwoColourTurnLeave TwoColourTurnNear TwoColourTurnStay TwoColourWalkingRow

namespace TwoColourRowSide

/-! ## The straight start, moved -/

theorem row_ok {A : Area} (hA : A.Proper) {d : ZMod 6} {v b : Node} (hs : ∀ i, A.Has (line d i + v)) (hb : A.Has b)
    (hl : ∀ i, line d i + v ≠ b) : (⟨A, b, fun i => line d i + v⟩ : World).Admitted := by
  have h := TwoColourTurn.spot_admitted d 0
  refine ⟨hA, hb, hs, hl, line_inj d v, star_connected ⟨d + 3, ?_⟩ ⟨d, ?_⟩, fun hd => h.not_delta fun i j hij => ?_⟩
  · have e : ∀ d : ZMod 6, -dirVec d = dirVec (d + 3) := by decide
    change -dirVec d + v = 0 + v + dirVec (d + 3)
    rw [e, zero_add, add_comm]
  · change dirVec d + v = 0 + v + dirVec d
    rw [zero_add, add_comm]
  · obtain ⟨e, he⟩ := hd i j hij
    refine ⟨e, add_right_cancel (b := v) ?_⟩
    exact he.trans (add_right_comm _ _ _)

/-! ## Turns in any area, the boundary in range or not -/

section Turns
variable {P : Algo} {A : Area} {b : Node} {st : Fin 3 → Node} {o : Fin 3 → LocalOrientation}

/-- A turn that does not lead to the hole. -/
theorem reach_turn {D : Config (P.extra + 1)} (h : Reached P ⟨A, b, st⟩ o ⟨D, fun _ => none⟩) (i : Fin 3)
    (ha : D.alive i = true) (hb : ((turnC P A o D (some i)).shape i).head ≠ b) :
    Reached P ⟨A, b, st⟩ o ⟨turnC P A o D (some i), fun _ => none⟩ := by
  have s := reached_turn h (fun _ => rfl) i
  rw [turn_at ha rfl rfl] at s
  have hb' : (mvS D i (decision P A D i (o i)).2).head ≠ b := by
    simpa only [turnC, Function.update_self] using hb
  rwa [decide_eq_true hb', ← ha, Function.update_eq_self] at s

/-- One turn of a particle that does not see the boundary, computed in `wide 0`. -/
theorem turn_moved (ho : CommonChirality o) {v : Node} {C : Config (P.extra + 1)} {i : Fin 3} (hs : Sound (moved v C))
    (ha : C.alive i = true) (h0 : Clear (wide 0) (C.shape i).head) (hc : Clear A ((C.shape i).head + v))
    {a : Decided (P.extra + 1)} (hd : decision P (wide 0) C i (o i) = a) {T : Silbot.Shape} (hT : mvS C i a.2 = T)
    {k : Fin (P.extra + 1)} (hk : a.1.getD (C.colour i) = k) :
    turnC P A o (moved v C) (some i) = moved v ⟨Function.update C.shape i T, Function.update C.colour i k, C.alive⟩ := by
  have e := moved_dec (P := P) (A := A) ho hs ha h0 hc
  have hm := mvS_twin (moved_twin v C) ha a.2
  rw [hd] at e
  rw [hT] at hm
  simp only [turnC, e]
  have hm' : mvS (moved v C) i ((slide v).de a.2) = (slide v).sh T := hm
  rw [hm']
  simp only [moved, Config.mk.injEq, and_true]
  refine ⟨funext fun j => ?_, by rw [← hk]⟩
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]
  · simp only [Function.update_of_ne hj]

theorem orbit_fixed {t : ℕ → Fin 3} {C : Config (P.extra + 1)} (h : ∀ i, turnC P A o C (some i) = C) (n : ℕ) :
    orbit P A o t C n = C := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit, ih, h]

/-- An expansion leads to a node of the area. -/
theorem toward_has {s : Config (P.extra + 1)} {i : Fin 3} {f : LocalOrientation} {x : Node}
    (h : (decision P A s i f).2 = .toward x) : A.Has x := by
  unfold decision at h
  split_ifs at h with h0
  · cases hr : (P.rule (look A s i f)).2 with
    | stay => rw [hr] at h; exact nomatch h
    | expand e =>
      rw [hr] at h
      simp only [resolve] at h
      split_ifs at h with hx
      injection h with h
      rwa [← h]

end Turns

/-! ## The front end at the side -/

section Side
variable (P : Algo) (A : Area) (d φ : ZMod 6) (v : Node) (u : Fin (P.extra + 1))

/-- What the front end of the row with centre `v` decides in the area `A`, the boundary in range or not: the middle
particle has pushed, the back end has colour `u` and is contracted (`t = none`) or pushes too (`t = some 0`). -/
def sideSees (t : Option Node) : Decided (P.extra + 1) := decision P A (moved v (stuck d t u 0 0)) 2 ⟨φ, false⟩

/-- **The targets.** The front end decides to enter one of the five nodes next to it that are not on the middle particle:
straight on, or one of four nodes off the line. The node is in the area. -/
def Leaves (t : Option Node) : Prop :=
  ∃ e, e ≠ d + 3 ∧ (sideSees P A d φ v u t).2 = .toward (dirVec d + v + dirVec e) ∧ A.Has (dirVec d + v + dirVec e)

variable {P A d φ v u}

theorem leaves_or {t : Option Node} (h : ¬ Leaves P A d φ v u t) (y : Node) (hy : (sideSees P A d φ v u t).2 = .toward y) :
    y = 0 + v := by
  obtain ⟨e, rfl⟩ : ∃ e, y = dirVec d + v + dirVec e := toward_next hy
  by_cases he : e = d + 3
  · have opp : ∀ d : ZMod 6, dirVec d + dirVec (d + 3) = 0 := by decide
    rw [he, add_right_comm, opp]
  · exact absurd ⟨e, he, hy, toward_has hy⟩ h

/-- If the front end does not leave, its turn changes only its colour. -/
theorem side_turn {β τ : ZMod 6} {t : Option Node} {c : Fin (P.extra + 1)} (h : ¬ Leaves P A d φ v u t) :
    turnC P A (trio β τ φ) (moved v (stuck d t u 0 c)) (some 2) =
      moved v (stuck d t u 0 ((sideSees P A d φ v u t).1.getD c)) := by
  have e : decision P A (moved v (stuck d t u 0 c)) 2 (trio β τ φ 2) = sideSees P A d φ v u t :=
    decision_own P _ _ _ (fun j hj => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · rfl
      · rfl
      · exact absurd rfl hj) _
  have hm : mvS (moved v (stuck d t u 0 c)) 2 (sideSees P A d φ v u t).2 = ⟨dirVec d + v, none⟩ := by
    cases hd : (sideSees P A d φ v u t).2 with
    | stay => exact mv_stay rfl
    | toward y =>
      rw [leaves_or h y hd]
      exact mv_still rfl ⟨1, rfl, Or.inr ⟨rfl, rfl⟩⟩
  simp only [turnC, e, hm]
  simp only [moved, stuck, Config.mk.injEq, and_true]
  refine ⟨?_, ?_⟩ <;> funext j <;> obtain rfl | rfl | rfl := TwoColourTurn.three j <;> rfl

/-- The middle particle, expanded toward the front end, waits. -/
theorem mid_waits {β τ : ZMod 6} {t : Option Node} {k c : Fin (P.extra + 1)} :
    turnC P A (trio β τ φ) (moved v (stuck d t k 0 c)) (some 1) = moved v (stuck d t k 0 c) := by
  have e : decision P A (moved v (stuck d t k 0 c)) 1 (trio β τ φ 1) = (none, .stay) :=
    committed (Option.some_ne_none _) _
  have hm : mvS (moved v (stuck d t k 0 c)) 1 .stay = (moved v (stuck d t k 0 c)).shape 1 :=
    mv_block (j := 2) rfl rfl rfl _
  simp only [turnC, e, hm, Option.getD_none, Function.update_eq_self]

/-- The back end, expanded toward the middle particle, waits. -/
theorem back_waits {β τ : ZMod 6} {k c : Fin (P.extra + 1)} :
    turnC P A (trio β τ φ) (moved v (stuck d (some 0) k 0 c)) (some 0) = moved v (stuck d (some 0) k 0 c) := by
  have e : decision P A (moved v (stuck d (some 0) k 0 c)) 0 (trio β τ φ 0) = (none, .stay) :=
    committed (Option.some_ne_none _) _
  have hm : mvS (moved v (stuck d (some 0) k 0 c)) 0 .stay = (moved v (stuck d (some 0) k 0 c)).shape 0 :=
    mv_block (j := 1) rfl rfl rfl _
  simp only [turnC, e, hm, Option.getD_none, Function.update_eq_self]

end Side

section Reach
variable {P : Algo} {A : Area} {b v : Node} {d β τ φ : ZMod 6} {u : Fin (P.extra + 1)}

/-- The particles take turns in the order 0, 1, 2. -/
def inTurn (n : ℕ) : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by decide)⟩

theorem inTurn_fair (i : Fin 3) (n : ℕ) : ∃ m ≥ n, inTurn m = i :=
  ⟨3 * n + i, by omega, Fin.ext (by have := i.isLt; simp only [inTurn]; omega)⟩

/-- A turn of the back end on seeing colour `c` at the front end. The back end does not see the boundary. -/
theorem back_moves {k k' c : Fin (P.extra + 1)} {t : Option Node} (hc : Clear A (line d 0 + v))
    (hs : Sound (moved v (stuck d none k 0 c))) (h1 : (backSees P d β 0 c).2 = t.elim .stay .toward)
    (h2 : (backSees P d β 0 c).1.getD k = k') :
    turnC P A (trio β τ φ) (moved v (stuck d none k 0 c)) (some 0) = moved v (stuck d t k' 0 c) := by
  have s := turn_moved (A := A) (trio_ok β τ φ) hs (i := 0) rfl (home_clear d 0) hc back_eq (back_mv h1) h2
  simp only [up0, stuck] at s
  exact s

/-- From the straight start, with the back end and the middle particle out of range of the boundary, the middle particle
pushes and the back end takes `u`. The front end has not acted; it may see the boundary. -/
theorem side_reached (r : RowOpens P d β τ u) (hc0 : Clear A (line d 0 + v)) (hc1 : Clear A (line d 1 + v))
    (hl : ∀ i, line d i + v ≠ b) :
    Reached P ⟨A, b, fun i => line d i + v⟩ (trio β τ φ) ⟨moved v (stuck d none u 0 0), fun _ => none⟩ := by
  have s0 : Reached P ⟨A, b, fun i => line d i + v⟩ (trio β τ φ) ⟨moved v (rowC d 0 0 0), fun _ => none⟩ := by
    rw [← row_start]; exact .start
  have hD : decision P (wide 0) (rowC d 0 0 0) 1 (trio β τ φ 1) = midSees P d τ 0 := by
    rw [rowC_bal]; exact mid_eq P d τ 0 0
  have e1 := turn_moved (A := A) (trio_ok β τ φ) (s0.sound (line_inj d v) (trio_ok β τ φ)) (i := 1) rfl (home_clear d 1)
    hc1 hD (T := ⟨0, some (dirVec d)⟩) (by
      rw [r.start.1]
      refine mv_go rfl ⟨d, (zero_add _).symm⟩ (fun j _ h => ?_) fun j _ h => ?_ <;>
        obtain rfl | rfl | rfl := TwoColourTurn.three j <;> exact nomatch h.2) r.start.2
  have s1 := reach_turn s0 1 rfl (by rw [e1]; exact hl 1)
  rw [e1] at s1
  simp only [rowC, up1] at s1
  have s1 : Reached P ⟨A, b, fun i => line d i + v⟩ (trio β τ φ) ⟨moved v (stuck d none 0 0 0), fun _ => none⟩ := s1
  have e2 := back_moves (A := A) (τ := τ) (φ := φ) (t := none) hc0 (s1.sound (line_inj d v) (trio_ok β τ φ)) r.takes.1
    r.takes.2
  have s2 := reach_turn s1 0 rfl (by rw [e2]; exact hl 0)
  rwa [e2] at s2

/-- Nobody may rest on the row. -/
theorem side_no_rest (hS : ∀ w : World, w.Admitted → Solves .exact P w) (hA : A.Proper) (hc0 : Clear A (line d 0 + v))
    (hc1 : Clear A (line d 1 + v)) (hf : A.Has (line d 2 + v)) {t : Option Node} {c : Fin (P.extra + 1)}
    (hr : ∀ b, (∀ i, line d i + v ≠ b) →
      Reached P ⟨A, b, fun i => line d i + v⟩ (trio β τ φ) ⟨moved v (stuck d t u 0 c), fun _ => none⟩)
    (fx : ∀ i, turnC P A (trio β τ φ) (moved v (stuck d t u 0 c)) (some i) = moved v (stuck d t u 0 c)) : False := by
  have off : ∀ d : ZMod 6, ∀ i, line d i ≠ line d 0 + dirVec (d + 1) ∧ line d i ≠ line d 0 + dirVec (d + 2) := by decide
  have ne : ∀ d : ZMod 6, dirVec (d + 1) ≠ dirVec (d + 2) := by decide
  have l1 : ∀ i, line d i + v ≠ line d 0 + v + dirVec (d + 1) := fun i h =>
    (off d i).1 (add_right_cancel (h.trans (add_right_comm _ _ _)))
  have l2 : ∀ i, line d i + v ≠ line d 0 + v + dirVec (d + 2) := fun i h =>
    (off d i).2 (add_right_cancel (h.trans (add_right_comm _ _ _)))
  have hs : ∀ i, A.Has (line d i + v) := fun i => by
    have z : Fresh.Box 2 (0 : Node) := by simp [Fresh.Box]
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · simpa using hc0 0 z
    · simpa using hc1 0 z
    · exact hf
  obtain ⟨n, i, h⟩ := twoColourWalkingRow_enters P hS (trio_ok β τ φ) (A := A) (st := fun i => line d i + v)
    (b₁ := line d 0 + v + dirVec (d + 1)) (b₂ := line d 0 + v + dirVec (d + 2)) (fun h => ne d (add_left_cancel h))
    (fun b hb => by
      rcases hb with rfl | rfl
      · exact row_ok hA hs (hc0.one _) l1
      · exact row_ok hA hs (hc0.one _) l2)
    (fun b hb => by
      rcases hb with rfl | rfl
      · exact hr _ l1
      · exact hr _ l2)
    (fun i => by obtain rfl | rfl | rfl := TwoColourTurn.three i <;> rfl) inTurn_fair
  rw [orbit_fixed fx] at h
  have hh : ((moved v (stuck d t u 0 c)).shape i).head = line d i + v := by
    obtain rfl | rfl | rfl := TwoColourTurn.three i <;> rfl
  rw [hh] at h
  exact h.elim (l1 i) (l2 i)

end Reach

end TwoColourRowSide

open TwoColourRowSide

section Side
variable (P : Algo) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
include hS

/-- **At a side the front end leaves or takes `u`.** `P` solves every admitted world and has the walking row, of either
kind. In any proper area let the row with centre `v` stand so that its back end and its middle particle do not see the
boundary; the front end may see any part of it (a side of either slope, or a corner). After the push of the middle particle,
the back end having colour `u`, the front end goes to one of the five nodes of `Leaves`, or it takes `u` where it is. -/
theorem twoColourRowSide_first (h2 : P.colours = 2) {A : Area} (hA : A.Proper) {d β τ φ : ZMod 6} {v : Node}
    {u : Fin (P.extra + 1)} (hu : u ≠ 0) (r : WalkingRow P d β τ φ u) (hc0 : Clear A (line d 0 + v))
    (hc1 : Clear A (line d 1 + v)) (hf : A.Has (line d 2 + v)) :
    Leaves P A d φ v u none ∨ (sideSees P A d φ v u none).1.getD 0 = u := by
  by_contra hn
  obtain ⟨n1, n2⟩ := not_or.1 hn
  have h0 : (sideSees P A d φ v u none).1.getD 0 = 0 := by
    have hx : P.extra = 1 := Nat.succ.inj h2
    have two : ∀ {n : ℕ}, n = 1 → ∀ x y : Fin (n + 1), y ≠ 0 → x ≠ y → x = 0 := by rintro _ rfl; decide
    exact two hx _ _ hu n2
  have hr := fun b hl => side_reached (P := P) (A := A) (b := b) (φ := φ) r.opens hc0 hc1 hl
  refine side_no_rest hS hA hc0 hc1 hf hr fun i => ?_
  obtain rfl | rfl | rfl := TwoColourTurn.three i
  · have hs : Sound (moved v (stuck d none u 0 (0 : Fin (P.extra + 1)))) :=
      (hr (line d 0 + v + dirVec (d + 1)) fun i h => by
        have off : ∀ d : ZMod 6, ∀ i, line d i ≠ line d 0 + dirVec (d + 1) := by decide
        exact off d i (add_right_cancel (h.trans (add_right_comm _ _ _)))).sound (line_inj d v) (trio_ok β τ φ)
    refine back_moves (t := none) hc0 hs r.opens.takes.1 ?_
    have := r.opens.takes.2
    cases hk : (backSees P d β 0 0).1 with
    | none => rfl
    | some x => rw [hk] at this; exact this
  · exact mid_waits
  · rw [side_turn n1, h0]

/-- **The targets of the front end at a side.** As in `twoColourRowSide_first`, for the row that pushes. The front end goes
to one of the five nodes of `Leaves`, on seeing the back end contracted; or it takes `u` where it is, the back end pushes,
and the front end goes to one of the five nodes on seeing that. So the first particle that leaves the row at a side is the
front end, in one of these two views, or the front end goes straight on to the side. -/
theorem twoColourRowSide_targets (h2 : P.colours = 2) {A : Area} (hA : A.Proper) {d β τ φ : ZMod 6} {v : Node}
    {u : Fin (P.extra + 1)} (hu : u ≠ 0) (r : PushRow P d β τ φ u) (hc0 : Clear A (line d 0 + v))
    (hc1 : Clear A (line d 1 + v)) (hf : A.Has (line d 2 + v)) :
    Leaves P A d φ v u none ∨ (sideSees P A d φ v u none).1.getD 0 = u ∧ Leaves P A d φ v u (some 0) := by
  by_contra hn
  obtain ⟨n1, n2⟩ := not_or.1 hn
  have hk := (twoColourRowSide_first P hS h2 hA hu (Or.inl r) hc0 hc1 hf).resolve_left n1
  have n3 : ¬ Leaves P A d φ v u (some 0) := fun h => n2 ⟨hk, h⟩
  have hr : ∀ c, c = u ∨ c = (sideSees P A d φ v u (some 0)).1.getD u → ∀ b, (∀ i, line d i + v ≠ b) →
      Reached P ⟨A, b, fun i => line d i + v⟩ (trio β τ φ) ⟨moved v (stuck d (some 0) u 0 c), fun _ => none⟩ := by
    intro c hc b hl
    have s0 := side_reached (P := P) (A := A) (b := b) (φ := φ) r.toRowOpens hc0 hc1 hl
    have e1 := side_turn (β := β) (τ := τ) (c := 0) n1
    rw [hk] at e1
    have s1 := reach_turn s0 2 rfl (by rw [e1]; exact hl 2)
    rw [e1] at s1
    have e2 := back_moves (A := A) (τ := τ) (φ := φ) (t := some 0) hc0 (s1.sound (line_inj d v) (trio_ok β τ φ)) r.push.1
      r.push.2
    have s2 := reach_turn s1 0 rfl (by rw [e2]; exact hl 0)
    rw [e2] at s2
    rcases hc with rfl | rfl
    · exact s2
    · have e3 := side_turn (β := β) (τ := τ) (c := u) n3
      have s3 := reach_turn s2 2 rfl (by rw [e3]; exact hl 2)
      rwa [e3] at s3
  refine side_no_rest hS hA hc0 hc1 hf (hr _ (Or.inr rfl)) fun i => ?_
  obtain rfl | rfl | rfl := TwoColourTurn.three i
  · exact back_waits
  · exact mid_waits
  · rw [side_turn n3]
    cases (sideSees P A d φ v u (some 0)).1 <;> rfl

end Side

section Survivors
variable (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
include hW hS

/-- **The survivors determine the hole, after any run.** `P` is a walker that solves every admitted world, with any number
of colours. There is a distance `R`, depending on `P` only, such that: if in two runs, in the same area up to a
translation by `v`, the same particle is dead and the living particles agree up to `v` (shapes, colours, pending decisions,
frames), then the holes agree up to `v`, provided both are at distance more than `R` from the boundary. The runs may have
seen the boundary (`twoColourTurnNear_slide` is for runs that have not). -/
theorem twoColourRowSide_slide : ∃ R : ℕ, ∀ {w w' : World} {v : Node}, w.Admitted → w'.Admitted →
    (∀ x, w'.area.Has (x + v) ↔ w.area.Has x) → (∀ x, Fresh.Box R (x - w.hole) → w.area.Has x) →
    (∀ x, Fresh.Box R (x - w'.hole) → w'.area.Has x) → ∀ {o o' : Fin 3 → LocalOrientation}, CommonChirality o →
    CommonChirality o' → ∀ {s s' : State (P.extra + 1)}, Reached P w o s → Reached P w' o' s' → ∀ {k : Fin 3},
    s.cfg.alive k = false → Twin (slide v) s s' → (∀ i, i ≠ k → o' i = o i) → w'.hole = w.hole + v := by
  obtain ⟨R, hR⟩ := TwoColourExact.out_bound P
  refine ⟨R + 2, fun {w w' v} hw hw' hA h1 h2 {o o'} ho ho' {s s'} h h' {k} dk tw eo => ?_⟩
  obtain ⟨r, t, hr, rfl, rfl⟩ := (reached_iff ho).1 h
  obtain ⟨r', t', hr', rfl, rfl⟩ := (reached_iff ho').1 h'
  refine twin_hole (g := slide v) hW hR h1 h2 hw.distinct hw'.distinct (hS _ hw) (hS _ hw') hA hr hr' dk tw fun i hi => ?_
  have oi : r.orient i = ⟨(r.orient i).rot, false⟩ := by rw [← ho i]
  change r'.orient i = ⟨(r.orient i).rot + 0, false⟩
  rw [add_zero, ← oi]
  exact eo i hi

/-- **The arrow after any run.** `P` is a walker that solves every admitted world, with any number of colours, and has the
walking row. There is a distance `R` such that, after ANY run from any start, also one that has seen the boundary: if
particle 2 is dead, and particle 0, of colour `u` and frame `β`, and particle 1, of colour `0` and frame `τ`, stand
contracted on `p` and `p + dirVec d` with no decision pending, then the hole is the next node of this line, provided that
this node and the hole are at distance more than `R` from the boundary. -/
theorem twoColourRowSide_arrow {d β τ φ : ZMod 6} {u : Fin (P.extra + 1)} (r : WalkingRow P d β τ φ u) :
    ∃ R : ℕ, ∀ {w : World}, w.Admitted → ∀ {o : Fin 3 → LocalOrientation}, CommonChirality o →
    ∀ {s : State (P.extra + 1)}, Reached P w o s → o 0 = ⟨β, false⟩ → o 1 = ⟨τ, false⟩ →
    s.cfg.alive 0 = true ∧ s.cfg.alive 1 = true ∧ s.cfg.alive 2 = false → ∀ {p : Node},
    s.cfg.shape 0 = ⟨p, none⟩ ∧ s.cfg.colour 0 = u ∧ s.pending 0 = none →
    s.cfg.shape 1 = ⟨p + dirVec d, none⟩ ∧ s.cfg.colour 1 = 0 ∧ s.pending 1 = none →
    (∀ x, Fresh.Box R (x - (p + (dirVec d + dirVec d))) → w.area.Has x) →
    (∀ x, Fresh.Box R (x - w.hole) → w.area.Has x) → w.hole = p + (dirVec d + dirVec d) := by
  obtain ⟨R, hR⟩ := twoColourRowSide_slide P hW hS
  refine ⟨R + 5, fun {w} hw {o} ho {s} h o0 o1 al {p} h0 h1 a1 a2 => ?_⟩
  obtain ⟨n0, n1, n2⟩ := ahead_nodes d
  have bd := dirVec_box d
  have near : ∀ x, Fresh.Box 5 (x - (p + (dirVec d + dirVec d))) → w.area.Has x := fun x hx =>
    a1 x (hx.mono (by push_cast; omega))
  have c0 : ∀ i, Clear w.area (line d i + p) := fun i x hx => near _ (by
    have := line_box d i
    simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at this bd hx ⊢
    omega)
  have c1 : ∀ i, Clear w.area (line d i + (p + dirVec d)) := fun i x hx => near _ (by
    have := line_box d i
    simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at this bd hx ⊢
    omega)
  have e0 : rowCentre d p 0 = p := by simp [rowCentre]
  have e1 : rowCentre d p 1 = p + dirVec d := by simp [rowCentre]
  have hz : ∀ i, line d i + p ≠ p + (dirVec d + dirVec d) := fun i he => by
    rw [add_comm p] at he
    have he := add_right_cancel he
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact n0 he.symm
    · exact n1 he.symm
    · exact n2 he.symm
  have s1 := twoColourWalkingRow_dies (A := w.area) (v := p) (b := p + (dirVec d + dirVec d)) r 0
    (fun m hm i => by
      obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
      · rw [e0]; exact c0 i
      · rw [e1]; exact c1 i) (fun m hm i => by
      obtain rfl : m = 0 := by omega
      rw [e0]; exact hz i) (by
      rw [e1]
      change _ = dirVec d + (p + dirVec d)
      abel)
  rw [e0] at s1
  have z : ∀ x : Node, Fresh.Box 5 (x - x) := fun x => by simp [Fresh.Box]
  have zz : Fresh.Box 2 (0 : Node) := by simp [Fresh.Box]
  have adm := row_ok hw.proper (d := d) (v := p) (fun i => by simpa using c0 i 0 zz) (near _ (z _)) hz
  have e := hR (w' := w) (v := 0) adm hw (fun x => by rw [add_zero]) (fun x hx => a1 x (hx.mono (by push_cast; omega)))
    (fun x hx => a2 x (hx.mono (by push_cast; omega))) (trio_ok β τ φ) ho (Shy.reached s1) h (k := 2) rfl ?_ fun i hi => ?_
  · rw [e, add_zero]
  · refine ⟨fun i => ?_, fun i hi => ?_⟩ <;> obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact ⟨al.1, fun _ => ⟨h0.1.trans (by simp [moved, parted, Motion.sh, slide]), h0.2.1⟩⟩
    · exact ⟨al.2.1, fun _ => ⟨h1.1.trans (by simp [moved, parted, Motion.sh, slide, add_comm]), h1.2.1⟩⟩
    · exact ⟨al.2.2, fun h => nomatch h⟩
    · exact h0.2.2
    · exact h1.2.2
    · exact nomatch hi
  · obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact o0
    · exact o1
    · exact absurd rfl hi

end Survivors

/-! ## Why the row alone gives no contradiction: a rule that walks in three directions -/

namespace TwoColourRowSide

/-- The first direction with a property, or `x`. -/
def rowSidePick (l : List (ZMod 6)) (f : ZMod 6 → Bool) (g : ZMod 6 → Option (Fin 2) × Silbot.Action)
    (x : Option (Fin 2) × Silbot.Action) : Option (Fin 2) × Silbot.Action :=
  match l.find? f with
  | some e => g e
  | none => x

/-- The rule: the middle particle of a straight row pushes the end in its own direction 1, 3 or 5, whichever is on the row;
the ends act as in a `PushRow` with `u = 1`; a particle with no neighbour expands. -/
def rowSideRule (v : View 2) : Option (Fin 2) × Silbot.Action :=
  rowSidePick [1, 3, 5] (fun e => decide (v.near e = .contracted 0) &&
      (decide (v.near (e + 3) = .contracted 0) || decide (v.near (e + 3) = .contracted 1))) (fun e => (none, .expand e)) <|
  rowSidePick dirs (fun e => decide (v.near e = .expanded 0 (some e)) && decide (v.far e e = .contracted 0))
    (fun _ => (some 1, .stay)) <|
  rowSidePick dirs (fun e => decide (v.near e = .expanded 0 (some e)) && decide (v.far e e = .contracted 1))
    (fun e => (some 1, .expand e)) <|
  rowSidePick dirs (fun e => decide (v.near e = .expanded 0 (some (e + 3))) && decide (v.far e e = .contracted 1))
    (fun _ => (some 1, .stay)) <|
  rowSidePick dirs (fun e => decide (v.near e = .expanded 0 (some (e + 3))) && decide (v.far e e = .expanded 1 (some (e + 3))))
    (fun e => (some 0, .expand (e + 3))) <|
  if ∀ e, v.near e = .empty then (none, .expand 0) else (none, .stay)

/-- The rule as an algorithm with two colours. It names nothing: it is no solver. -/
def rowSideThree : Algo := ⟨1, rowSideRule, fun _ => ∅⟩

theorem rowSideThree_mid : ∀ τ e : ZMod 6, e = 1 ∨ e = 3 ∨ e = 5 →
    midSees rowSideThree (τ + e) τ 0 = (none, .toward (dirVec (τ + e))) ∧
    rowSees rowSideThree (τ + e) τ (1 : Fin 2) = (none, .toward (dirVec (τ + e))) := by decide +kernel

theorem rowSideThree_eq {a : Decided 2} {k : Fin 2} {x : Silbot.Decision} (h : a.1.map Fin.val = some k.val ∧ a.2 = x) :
    a = (some k, x) := Prod.ext (Option.map_injective Fin.val_injective h.1) h.2

theorem rowSideThree_back (d β : ZMod 6) : backSees rowSideThree d β 0 0 = (some (1 : Fin 2), .stay) ∧
    backSees rowSideThree d β 0 (1 : Fin 2) = (some (1 : Fin 2), .toward 0) := by
  have h : ∀ d β : ZMod 6, ((backSees rowSideThree d β 0 0).1.map Fin.val = some 1 ∧
      (backSees rowSideThree d β 0 0).2 = .stay) ∧
      (backSees rowSideThree d β 0 (1 : Fin 2)).1.map Fin.val = some 1 ∧
      (backSees rowSideThree d β 0 (1 : Fin 2)).2 = .toward 0 := by decide +kernel
  exact ⟨rowSideThree_eq (h d β).1, rowSideThree_eq (h d β).2⟩

theorem rowSideThree_front (d φ : ZMod 6) :
    frontSees rowSideThree d φ none (1 : Fin 2) 0 = (some (1 : Fin 2), .stay) ∧
    frontSees rowSideThree d φ (some 0) (1 : Fin 2) 0 = (some (0 : Fin 2), .toward (dirVec d + dirVec d)) := by
  have h : ∀ d φ : ZMod 6, ((frontSees rowSideThree d φ none (1 : Fin 2) 0).1.map Fin.val = some 1 ∧
      (frontSees rowSideThree d φ none (1 : Fin 2) 0).2 = .stay) ∧
      (frontSees rowSideThree d φ (some 0) (1 : Fin 2) 0).1.map Fin.val = some 0 ∧
      (frontSees rowSideThree d φ (some 0) (1 : Fin 2) 0).2 = .toward (dirVec d + dirVec d) := by decide +kernel
  exact ⟨rowSideThree_eq (h d φ).1, rowSideThree_eq (h d φ).2⟩

theorem rowSideThree_walks : Walks rowSideThree := ⟨0, rfl⟩

theorem rowSideThree_row (β τ φ e : ZMod 6) (he : e = 1 ∨ e = 3 ∨ e = 5) :
    PushRow rowSideThree (τ + e) β τ φ (1 : Fin 2) := by
  obtain ⟨m1, m2⟩ := rowSideThree_mid τ e he
  obtain ⟨b1, b2⟩ := rowSideThree_back (τ + e) β
  obtain ⟨f1, f2⟩ := rowSideThree_front (τ + e) φ
  exact { start := by rw [m1]; exact ⟨rfl, rfl⟩
          takes := by rw [b1]; exact ⟨rfl, rfl⟩
          again := Or.inl (by rw [m2]; exact ⟨rfl, rfl⟩)
          front := by rw [f1]; exact ⟨fun _ h => (nomatch h), rfl⟩
          push := by rw [b2]; exact ⟨rfl, rfl⟩
          ahead := by rw [f2]; exact ⟨rfl, rfl⟩ }

end TwoColourRowSide

/-- **One rule has the walking row in three directions that add up to zero.** There is a walker with two colours that, in
ALL frames `β`, `τ`, `φ`, has the walking row along the three directions `τ + 1`, `τ + 3`, `τ + 5` of its middle particle.
Whatever the frames, its straight rows walk in these directions (`twoColourWalkingRow_walks`). No turn from one direction into
another is proved. So the decisions of the walking row do not contradict each other or
`Walks`, and they do not confine the rows to a half-plane. An exclusion has to use how the row turns at the boundary. It is NOT
claimed that this rule, or an extension of it, solves any world. -/
theorem twoColourRowSide_compass : ∃ P : Algo, P.colours = 2 ∧ Walks P ∧ ∃ u : Fin (P.extra + 1), u ≠ 0 ∧
    ∀ β τ φ : ZMod 6, WalkingRow P (τ + 1) β τ φ u ∧ WalkingRow P (τ + 3) β τ φ u ∧ WalkingRow P (τ + 5) β τ φ u ∧
      dirVec (τ + 1) + dirVec (τ + 3) + dirVec (τ + 5) = 0 := by
  refine ⟨rowSideThree, rfl, rowSideThree_walks, (1 : Fin 2), (by decide : (1 : Fin 2) ≠ 0), fun β τ φ => ⟨Or.inl (rowSideThree_row β τ φ 1 (by decide)),
    Or.inl (rowSideThree_row β τ φ 3 (by decide)), Or.inl (rowSideThree_row β τ φ 5 (by decide)), ?_⟩⟩
  revert τ
  decide

end MobilityMatters.Survey.BlackHoleSearchAmoebots
