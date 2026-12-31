module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourTurnStay

@[expose] public section
/-!
# Two colours and the exact goal: the row that walks on with colours `u`, `0`, `0`

Hub task #7481 (continues #7475, #7469 and #7461). Model: `ParticleModel.lean`, unchanged, with its declared
restrictions (three particles, no Δ start, "exact" means that every survivor names the black hole), rotations fixed for
the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1, Theorem 4 (p. 6); pages are PDF pages. Terms of
`TwoColourTurnStay.lean`: the middle particle (frame `τ`) pushes toward the front end (frame `φ`, on `dirVec d`) and keeps
the start colour `0` (`Split P d τ u 0`, so `m = 0`); the back end (frame `β`) is on `-dirVec d`; `u ≠ 0` is the other
colour. "Solver": `P` solves every admitted world. *The walking row* (`WalkingRow P d β τ φ u`) is a list of single
decisions, no statement about runs. It is either a `PushRow` or a `FollowRow`; both extend `RowOpens`. *Again* (`ha`): on the
row with colours `u`, `0`, `0` the middle particle pushes the front end and keeps `0`, or the back end takes `0`.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for walkers | `twoColourExact_left_walk` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| item (1): the decisions of `twoColourTurnStay_push` give the walking row | `twoColourWalkingRow_push` | PROVED (CONDITIONAL: `Walks P`; solver; `P.colours = 2`; `Split P d τ u 0`; `u ≠ 0`; `hd`: the middle particle turns off the row on seeing two ends of colour `u`; `hb`, `hl` in every frame; `hp`: in the frames `β` and `φ + 3` the back end pushes and then has `u`; `hz`: the front end goes straight on; `ha`: *again*) |
| item (1): the decisions of `twoColourTurnStay_left`, `h = 0`, give the walking row | `twoColourWalkingRow_left` | PROVED (CONDITIONAL: solver; `P.colours = 2`; walks along `δ`; `Split P d τ u 0`; `u ≠ 0`; `hd`; `hb` in every frame; `hz`: the front end goes straight on seeing `u`; `hg`: in the frames `β` and `φ + 3` the back end stays on the empty place, then follows to `0` and has `u`; `ha`: *again*) |
| item (1): the walking row moves by `dirVec d` in every period, in every area, as long as no boundary is in range | `twoColourWalkingRow_ready`, `twoColourWalkingRow_walks` | PROVED (CONDITIONAL: `WalkingRow`; the hole is on no node of the row). `P` need not solve anything; every number of colours |
| item (2), the hole on its way: the front end dies, the two others survive with colours `u`, `0` | `twoColourWalkingRow_dies` | PROVED (CONDITIONAL: `WalkingRow`). No contradiction |
| item (2): so survivors `u`, `0` side by side, in the frames `β`, `τ`, have the hole on the next node of their line, after any run from any start | `twoColourWalkingRow_arrow` | PROVED (CONDITIONAL: `Walks P`; solver; `WalkingRow`; particle 2 is the dead one; no boundary was ever in range) |
| item (2), at the boundary: from the row two nodes from a side somebody enters one of any two unvisited nodes | `twoColourWalkingRow_wall` | PROVED (CONDITIONAL: solver; `WalkingRow`; turns in an order in which everybody comes again and again) |
| item (2), at the boundary: a rule whose row then stays on its line, at rest or not, fails | `twoColourWalkingRow_stays_fails` | PROVED (CONDITIONAL: `WalkingRow`; for ONE fair order of the turns nobody leaves the line). A subclass, not the push in full |
| not in the source: two holes, any area, boundary in range or not | `twoColourWalkingRow_enters` | PROVED (CONDITIONAL: solver; both worlds admitted; the same quiet configuration is reached in both). Every number of colours |
| item (2): the walking row excluded, whatever it does at the boundary | - | NOT PROVED and not refuted |
| item (3): the same rule from the bent start | - | NOT PROVED: the search finds no contradiction in the open field; see below |
| item (4): the push with the front end straight on, or staying on the empty place for `h = 0`, excluded in full | - | NOT PROVED and not refuted |

**No survey row is proved here**: `obligation_lb_DiLuna2026Proximity_exact_1` needs `thm4`. **No case of the brief is
excluded in full.** No walker that solves every admitted world is known; if there is none, the theorems with this
hypothesis are vacuous, as Theorem 4 would have it. `_ready`, `_walks`, `_dies` and `_stays_fails` do not have it.

## The argument

*One period* (`row_period`). It is computed near the origin in `wide 0`, where the decisions of the earlier files are stated,
and moved to its place in any area (`moved_dec`, `moved_turn`): a particle that sees no boundary decides the same after a
translation. `push_run` and `follow_run` of `TwoColourTurnStay.lean` start at the straight start in `wide 0`; here the row
starts anywhere with colours `u`, `0`, `0`, so they do not apply. If the back end takes `0` on the row, this is the straight
start again, moved.

*Colours* (`_push`, `_left`). The view of the front end does not depend on the frame of the back end. So its colour in the
frame `φ` follows from `twoColourTurnStay_push`, `_left` for a back end in the frame `φ + 3`, and holds for every `β`.

*The arrow* (`_arrow`). The death on the way leaves `u` and `0` side by side; `twoColourTurnNear_slide` compares it with
the other run.

*The side* (`_enters`, `_wall`). While nobody enters one of the two holes the two worlds look the same, and particle 0
would have to name both.

## The search (a guide, not a proof)

About 16 CPU-minutes, ownscratch/lane7/7481, one core per run. A table "survives" if the search finds no contradiction.

*Open field, no boundary*: `fr` of #7421, runs up to 10 nodes from the origin, middle particle in the frame `0`, rows
`d = 0, 3`. Fixed, with the same answers in all frames: the push with colour `u` and the front end straight on with the start
colour, 4 cases. All other answers are free and may differ by frame. **With all straight AND all bent starts a table
survives in 4 of 4 cases** (3000 configurations per start and frame triple; one case also with 30000), and in each of
these four tables *again* holds for the middle particle in the frame `0`: in two the back end takes `0` in every frame, in
two the middle particle pushes on. In #7475 the bent starts were undecided. So the bent start alone gives no contradiction
that the search can find. One case also survives with two decisions pending at a time; in that table the middle particle
pushes the back end on the row with colours `u`, `0`, `0`, so it is no walking row. With three pending: undecided after 40 s.
For the row by following two cases were run with both starts: undecided after 40 s each.

*Small worlds with their boundary*: `bw.cpp`, lone survivors allowed to win, all starts, all holes, all 216 frame triples.
**Undecided in every case**: the decisions of the push fixed, on the hexagon with 37 nodes; the whole open-field table
fixed, on the hexagons with 19 and 37 nodes, the rhombus with 25 and the triangle with 28 (50 s each); no decision fixed,
on the triangle with 6 and the rhombus with 9 nodes, for walkers and for stayers (60 s each). So it is NOT known that the walking row
survives the boundary, and nothing here refutes Theorem 4.

## What is left

What the row does at a side. A proof has to follow the first particle that leaves the line there; its views contain the
boundary, and every answer to them is still free. The arrow applies only to runs that never saw the boundary.

Import closure: 61 files (budget 72): the closure of `TwoColourTurnStay` (60) and this file.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourPush
open TwoColourFollow TwoColourTurnAbout TwoColourTurnFrames TwoColourTurnHome TwoColourTurnHop TwoColourTurnPush
open TwoColourTurnBack TwoColourTurnInPlace TwoColourTurnLeave TwoColourTurnNear TwoColourTurnStay

namespace TwoColourWalkingRow

/-! ## A turn in a moved configuration, in any area -/

/-- The configuration `C` moved by `v`. -/
def moved {c : ℕ} (v : Node) (C : Config c) : Config c := ⟨fun i => (slide v).sh (C.shape i), C.colour, C.alive⟩

theorem moved_twin {c : ℕ} (v : Node) (C : Config c) : TwinC (slide v) C (moved v C) := fun _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem moved_sound {c : ℕ} {v : Node} {C : Config c} (h : Sound (moved v C)) : Sound C := by
  refine ⟨fun i j hi hj e => h.apart i j hi hj (congrArg (· + v) e), fun i w hw => ?_⟩
  obtain ⟨d, hd⟩ := h.next i (w + v) (by simp only [moved, Motion.sh, hw]; rfl)
  refine ⟨d, add_right_cancel (b := v) (hd.trans ?_)⟩
  change (C.shape i).head + v + dirVec d = _
  exact add_right_comm _ _ _

section Turn
variable {P : Algo} {A : Area} {b v : Node} {st : Fin 3 → Node} {o : Fin 3 → LocalOrientation}
  {C : Config (P.extra + 1)} {i : Fin 3}

/-- `C` is reached, with no decision pending, in the area `A` with the hole on `b`; no boundary was ever in range. -/
abbrev Met (P : Algo) (A : Area) (b : Node) (st : Fin 3 → Node) (o : Fin 3 → LocalOrientation)
    (C : Config (P.extra + 1)) : Prop :=
  Shy P ⟨A, b, st⟩ o (fun _ => False) (fun _ => False) ⟨C, fun _ => none⟩

theorem moved_dec (ho : CommonChirality o) (hs : Sound (moved v C)) (ha : C.alive i = true)
    (h0 : Clear (wide 0) (C.shape i).head) (hc : Clear A ((C.shape i).head + v)) :
    decision P A (moved v C) i (o i) =
      ((decision P (wide 0) C i (o i)).1, (slide v).de (decision P (wide 0) C i (o i)).2) := by
  have oi : o i = ⟨(o i).rot, false⟩ := by rw [← ho i]
  have e := decision_twin (P := P) (g := slide v) (slide_has (wide 0) v) (moved_sound hs) hs (moved_twin v C) ha (o i).rot
  have t0 : (o i).rot + (slide v).τ = (o i).rot := add_zero _
  rw [t0, ← oi] at e
  refine (decision_clear P (A' := slideArea (wide 0) v) hc (fun w hw => ?_) _).trans e
  change (slideArea (wide 0) v).Has ((C.shape i).head + v + w)
  rw [add_right_comm, slide_has]
  exact h0 w hw

/-- One turn, computed in `wide 0` near the origin. -/
theorem moved_turn (hw : Function.Injective st) (ho : CommonChirality o) (h : Met P A b st o (moved v C))
    (ha : C.alive i = true) (h0 : Clear (wide 0) (C.shape i).head) {a : Decided (P.extra + 1)}
    (hd : decision P (wide 0) C i (o i) = a) {T : Silbot.Shape} (hT : mvS C i a.2 = T) (hc : Clear A (T.head + v)) :
    Met P A b st o (moved v ⟨Function.update C.shape i T, Function.update C.colour i (a.1.getD (C.colour i)),
      Function.update C.alive i (decide (T.head + v ≠ b))⟩) := by
  have hs : Sound (moved v C) := (Shy.reached h).sound hw ho
  have hm := mvS_twin (moved_twin v C) ha a.2
  rw [hT] at hm
  have e := moved_dec (P := P) (A := A) ho hs ha h0 (h.clear i).1
  rw [hd] at e
  have s := shy_turn h (i := i) (fun h => h) ha e (T := (slide v).sh T) hm ⟨hc, fun h => h⟩
  have e2 : (fun j => (slide v).sh (Function.update C.shape i T j)) =
      Function.update (fun j => (slide v).sh (C.shape j)) i ((slide v).sh T) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]
  unfold moved
  simp only [e2]
  exact s

/-- One turn that does not lead to the hole. -/
theorem moved_safe (hw : Function.Injective st) (ho : CommonChirality o) (h : Met P A b st o (moved v C))
    (ha : C.alive i = true) (h0 : Clear (wide 0) (C.shape i).head) {a : Decided (P.extra + 1)}
    (hd : decision P (wide 0) C i (o i) = a) {T : Silbot.Shape} (hT : mvS C i a.2 = T) (hc : Clear A (T.head + v))
    (hb : T.head + v ≠ b) {k : Fin (P.extra + 1)} (hk : a.1.getD (C.colour i) = k) :
    Met P A b st o (moved v ⟨Function.update C.shape i T, Function.update C.colour i k, C.alive⟩) := by
  have s := moved_turn hw ho h ha h0 hd hT hc
  rwa [hk, decide_eq_true hb, ← ha, Function.update_eq_self] at s

end Turn

/-! ## The walking row -/

/-- The row: the back end on `-dirVec d`, the middle particle on `0`, the front end on `dirVec d`, all contracted. -/
def rowC {c : ℕ} (d : ZMod 6) (k m c2 : Fin c) : Config c :=
  ⟨![⟨-dirVec d, none⟩, ⟨0, none⟩, ⟨dirVec d, none⟩], ![k, m, c2], ![true, true, true]⟩

/-- What the middle particle decides in the frame `τ` when the back end has colour `u` and the front end the start
colour. No boundary is in range. -/
def rowSees (P : Algo) (d τ : ZMod 6) (u : Fin (P.extra + 1)) : Decided (P.extra + 1) :=
  decision P (wide 0) (rowC d u 0 0) 1 ⟨τ, false⟩

/-- The decisions that both kinds of walking rows share: at the start the middle particle pushes the front end and keeps
the start colour (`start`), the back end then takes `u` in place (`takes`), and on the row with colours `u`, `0`, `0`
(`again`) either the middle particle does the same as at the start, or the back end takes the start colour. -/
structure RowOpens (P : Algo) (d β τ : ZMod 6) (u : Fin (P.extra + 1)) : Prop where
  start : (midSees P d τ 0).2 = .toward (dirVec d) ∧ (midSees P d τ 0).1.getD 0 = 0
  takes : (backSees P d β 0 0).2 = .stay ∧ (backSees P d β 0 0).1.getD 0 = u
  again : ((rowSees P d τ u).2 = .toward (dirVec d) ∧ (rowSees P d τ u).1.getD 0 = 0) ∨
    ((endSees P d β 0 0).2 = .stay ∧ (endSees P d β 0 0).1.getD u = 0)

/-- **The walking row, by a push.** The front end takes `u` on seeing `u`; the back end then pushes and keeps `u`; the
front end goes straight on, with the start colour, on seeing that. -/
structure PushRow (P : Algo) (d β τ φ : ZMod 6) (u : Fin (P.extra + 1)) : Prop extends RowOpens P d β τ u where
  front : (∀ y, (frontSees P d φ none u 0).2 = .toward y → y = 0) ∧ (frontSees P d φ none u 0).1.getD 0 = u
  push : (backSees P d β 0 u).2 = .toward 0 ∧ (backSees P d β 0 u).1.getD u = u
  ahead : (frontSees P d φ (some 0) u 0).2 = .toward (dirVec d + dirVec d) ∧ (frontSees P d φ (some 0) u 0).1.getD u = 0

/-- **The walking row, by following.** The front end goes straight on, with the start colour, on seeing `u`; the back end
stays on seeing the empty place, and follows with colour `u` after the middle particle. -/
structure FollowRow (P : Algo) (d β τ φ : ZMod 6) (u : Fin (P.extra + 1)) : Prop extends RowOpens P d β τ u where
  leave : (frontSees P d φ none u 0).2 = .toward (dirVec d + dirVec d) ∧ (frontSees P d φ none u 0).1.getD 0 = 0
  wait : (gapSees P d β 0).2 = .stay
  follow : (followSees P d β 0).2 = .toward 0 ∧ (followSees P d β 0).1.getD ((gapSees P d β 0).1.getD u) = u

/-- **The walking row**, of either kind. -/
def WalkingRow (P : Algo) (d β τ φ : ZMod 6) (u : Fin (P.extra + 1)) : Prop := PushRow P d β τ φ u ∨ FollowRow P d β τ φ u

theorem WalkingRow.opens {P : Algo} {d β τ φ : ZMod 6} {u : Fin (P.extra + 1)} (h : WalkingRow P d β τ φ u) :
    RowOpens P d β τ u := h.elim (·.toRowOpens) (·.toRowOpens)

theorem rowC_bal {c : ℕ} (d : ZMod 6) (u m : Fin c) : rowC d u m u = bal (-dirVec d) none u m := by
  simp only [rowC, bal, Config.mk.injEq, neg_neg, Option.map_none, true_and]
  funext j
  obtain rfl | rfl | rfl := TwoColourTurn.three j <;> rfl

theorem ahead_nodes : ∀ d : ZMod 6, dirVec d + dirVec d ≠ -dirVec d ∧ dirVec d + dirVec d ≠ 0 ∧
    dirVec d + dirVec d ≠ dirVec d := by decide +kernel

section Period
variable {P : Algo} {A : Area} {b v : Node} {st : Fin 3 → Node} {d β τ φ : ZMod 6} {u : Fin (P.extra + 1)}

/-- The middle particle pushes the front end. -/
theorem mid_push (hw : Function.Injective st) (hc : ∀ i, Clear A (line d i + v)) (hb : ∀ i, line d i + v ≠ b)
    {k c2 : Fin (P.extra + 1)} (h : Met P A b st (trio β τ φ) (moved v (rowC d k 0 c2)))
    {a : Decided (P.extra + 1)} (hd : decision P (wide 0) (rowC d k 0 c2) 1 (trio β τ φ 1) = a)
    (h1 : a.2 = .toward (dirVec d)) (h2 : a.1.getD 0 = 0) :
    Met P A b st (trio β τ φ) (moved v (stuck d none k 0 c2)) := by
  have s := moved_safe hw (trio_ok β τ φ) h (i := 1) rfl (home_clear d 1) hd (T := ⟨0, some (dirVec d)⟩) (by
    rw [h1]
    refine mv_go rfl ⟨d, (zero_add _).symm⟩ (fun j _ h => ?_) fun j _ h => ?_ <;>
      obtain rfl | rfl | rfl := TwoColourTurn.three j <;> exact nomatch h.2) (hc 1) (hb 1) h2
  simp only [rowC, up1] at s
  exact s

/-- From the start colours to the push of the middle particle, with the back end coloured `u`. -/
theorem open_start (hw : Function.Injective st) (hc : ∀ i, Clear A (line d i + v)) (hb : ∀ i, line d i + v ≠ b)
    (r : RowOpens P d β τ u) (h : Met P A b st (trio β τ φ) (moved v (rowC d 0 0 0))) :
    Met P A b st (trio β τ φ) (moved v (stuck d none u 0 0)) := by
  have s1 := mid_push hw hc hb h (by rw [rowC_bal]; exact mid_eq P d τ 0 0) r.start.1 r.start.2
  have s2 := moved_safe hw (trio_ok β τ φ) s1 (i := 0) rfl (home_clear d 0) back_eq (T := ⟨-dirVec d, none⟩)
    (by rw [r.takes.1]; exact mv_stay rfl) (hc 0) (hb 0) r.takes.2
  simp only [stuck, up0] at s2
  exact s2

/-- The same from the row with colours `u`, `0`, `0`. -/
theorem open_row (hw : Function.Injective st) (hc : ∀ i, Clear A (line d i + v)) (hb : ∀ i, line d i + v ≠ b)
    (r : RowOpens P d β τ u) (h : Met P A b st (trio β τ φ) (moved v (rowC d u 0 0))) :
    Met P A b st (trio β τ φ) (moved v (stuck d none u 0 0)) := by
  rcases r.again with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mid_push hw hc hb h rfl h1 h2
  · refine open_start hw hc hb r ?_
    have e : decision P (wide 0) (rowC d u 0 0) 0 (trio β τ φ 0) = endSees P d β 0 0 := by
      refine Eq.trans ?_ (end_eq P d β 0 0)
      rw [← rowC_bal]
      exact decision_own P _ _ _ (fun j hj => by
        obtain rfl | rfl | rfl := TwoColourTurn.three j
        · exact absurd rfl hj
        · rfl
        · rfl) _
    have s := moved_safe hw (trio_ok β τ φ) h (i := 0) rfl (home_clear d 0) e (T := ⟨-dirVec d, none⟩)
      (by rw [h1]; exact mv_stay rfl) (hc 0) (hb 0) h2
    simp only [rowC, up0] at s
    exact s

/-- The front end enters the node `dirVec d + dirVec d` ahead of it, then the middle particle enters `dirVec d`. The
back end is contracted or expanded. -/
theorem go_ahead (hw : Function.Injective st) (hc : ∀ i, Clear A (line d i + v)) (hb : ∀ i, line d i + v ≠ b)
    (hc2 : Clear A (dirVec d + dirVec d + v)) {t : Option Node} {k c c' : Fin (P.extra + 1)}
    (h : Met P A b st (trio β τ φ) (moved v (stuck d t k 0 c)))
    (h1 : (frontSees P d φ t k 0).2 = .toward (dirVec d + dirVec d)) (h2 : (frontSees P d φ t k 0).1.getD c = c') :
    Met P A b st (trio β τ φ) (moved v ⟨![⟨-dirVec d, t⟩, ⟨0, some (dirVec d)⟩, ⟨dirVec d + dirVec d, none⟩],
      ![k, 0, c'], ![true, true, decide (dirVec d + dirVec d + v ≠ b)]⟩) := by
  obtain ⟨n0, n1, n2⟩ := ahead_nodes d
  have d0 := Fresh.dirVec_ne d
  have dn := ne_neg d0
  have s1 := moved_safe hw (trio_ok β τ φ) h (i := 2) rfl (home_clear d 2) front_eq
    (T := ⟨dirVec d, some (dirVec d + dirVec d)⟩) (by
      rw [h1]
      refine mv_go rfl ⟨d, rfl⟩ (fun j _ h => ?_) fun j _ h => ?_ <;> obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact dn h.1.symm
      · exact d0 h.1.symm
      · exact nomatch h.2
      · exact n0 h.1.symm
      · exact n1 h.1.symm
      · exact nomatch h.2) (hc 2) (hb 2) h2
  simp only [stuck, up2] at s1
  have s2 := moved_turn hw (trio_ok β τ φ) s1 (i := 2) rfl (home_clear d 2) (committed (Option.some_ne_none _) _)
    (T := ⟨dirVec d + dirVec d, none⟩) (mv_in (p := dirVec d) rfl (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact n0.symm
      · exact n1.symm
      · exact n2.symm) _) hc2
  simp only [up2] at s2
  exact s2

/-- The middle particle enters the node that the front end has left. -/
theorem mid_in (hw : Function.Injective st) (hc : ∀ i, Clear A (line d i + v)) (hb : ∀ i, line d i + v ≠ b)
    {t : Option Node} {k c : Fin (P.extra + 1)} {a : Bool}
    (h : Met P A b st (trio β τ φ) (moved v ⟨![⟨-dirVec d, t⟩, ⟨0, some (dirVec d)⟩, ⟨dirVec d + dirVec d, none⟩],
      ![k, 0, c], ![true, true, a]⟩)) :
    Met P A b st (trio β τ φ) (moved v ⟨![⟨-dirVec d, t⟩, ⟨dirVec d, none⟩, ⟨dirVec d + dirVec d, none⟩],
      ![k, 0, c], ![true, true, a]⟩) := by
  have d0 := Fresh.dirVec_ne d
  have s := moved_safe hw (trio_ok β τ φ) h (i := 1) rfl (home_clear d 1) (committed (Option.some_ne_none _) _)
    (T := ⟨dirVec d, none⟩) (mv_in (p := 0) rfl (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact (ne_neg d0).symm
      · exact d0.symm
      · exact (ahead_nodes d).2.2) _) (hc 2) (hb 2) (k := 0) rfl
  simp only [up1] at s
  exact s

/-- The back end, expanded toward `0`, enters it. -/
theorem back_in (hw : Function.Injective st) (hc : ∀ i, Clear A (line d i + v)) (hb : ∀ i, line d i + v ≠ b)
    {k c : Fin (P.extra + 1)} {a : Bool}
    (h : Met P A b st (trio β τ φ) (moved v ⟨![⟨-dirVec d, some 0⟩, ⟨dirVec d, none⟩, ⟨dirVec d + dirVec d, none⟩],
      ![k, 0, c], ![true, true, a]⟩)) :
    Met P A b st (trio β τ φ) (moved v (parted d 0 (dirVec d + dirVec d) k 0 c true a)) := by
  have d0 := Fresh.dirVec_ne d
  have s := moved_safe hw (trio_ok β τ φ) h (i := 0) rfl (home_clear d 0) (committed (Option.some_ne_none _) _)
    (T := ⟨0, none⟩) (mv_in (p := -dirVec d) rfl (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact neg_ne_zero.2 d0
      · exact d0
      · exact (ahead_nodes d).2.1) _) (hc 1) (hb 1) (k := k) rfl
  simp only [up0] at s
  exact s

/-- **One period.** After the push of the middle particle, with the back end coloured `u`, the row moves on by
`dirVec d`; the front end dies if the hole is ahead of it. -/
theorem row_period (hw : Function.Injective st) (hc : ∀ i, Clear A (line d i + v)) (hb : ∀ i, line d i + v ≠ b)
    (hc2 : Clear A (dirVec d + dirVec d + v)) (r : WalkingRow P d β τ φ u)
    (h : Met P A b st (trio β τ φ) (moved v (stuck d none u 0 0))) :
    Met P A b st (trio β τ φ) (moved v (parted d 0 (dirVec d + dirVec d) u 0 0 true
      (decide (dirVec d + dirVec d + v ≠ b)))) := by
  have d0 := Fresh.dirVec_ne d
  have dn := ne_neg d0
  rcases r with r | r
  · have s1 := moved_safe hw (trio_ok β τ φ) h (i := 2) rfl (home_clear d 2) front_eq (front_mv r.front.1) (hc 2)
      (hb 2) r.front.2
    simp only [stuck, up2] at s1
    have s2 := moved_safe hw (trio_ok β τ φ) s1 (i := 0) rfl (home_clear d 0) back_eq (T := ⟨-dirVec d, some 0⟩)
      (back_mv (t := some 0) r.push.1) (hc 0) (hb 0) r.push.2
    simp only [up0] at s2
    exact back_in hw hc hb (mid_in hw hc hb (go_ahead hw hc hb hc2 s2 r.ahead.1 r.ahead.2))
  · have o1 : ¬ Near (-dirVec d) (dirVec d + dirVec d) := by simpa using (out_nodes d 0 (Or.inl rfl)).1
    have s1 := go_ahead hw hc hb hc2 h r.leave.1 r.leave.2
    have s2 := moved_safe hw (trio_ok β τ φ) s1 (i := 0) rfl (home_clear d 0) (gap_eq o1 _) (T := ⟨-dirVec d, none⟩)
      (by rw [r.wait]; exact mv_stay rfl) (hc 0) (hb 0) rfl
    simp only [up0] at s2
    have s3 := mid_in hw hc hb s2
    have s4 := moved_safe hw (trio_ok β τ φ) s3 (i := 0) rfl (home_clear d 0) (follow_eq o1 _)
      (T := ⟨-dirVec d, some 0⟩) (by
        rw [r.follow.1]
        refine mv_go rfl ⟨d, by simp⟩ (fun j _ h => ?_) fun j _ h => ?_ <;>
          obtain rfl | rfl | rfl := TwoColourTurn.three j <;> exact nomatch h.2) (hc 0) (hb 0) r.follow.2
    simp only [up0] at s4
    exact back_in hw hc hb s4

/-- The row after one period is the row moved by `dirVec d`. -/
theorem moved_next (v : Node) : moved v (parted d 0 (dirVec d + dirVec d) u 0 0 true true) =
    moved (v + dirVec d) (rowC d u 0 0) := by
  simp only [moved, Config.mk.injEq]
  refine ⟨funext fun j => ?_, rfl, rfl⟩
  obtain rfl | rfl | rfl := TwoColourTurn.three j
  · change (⟨0 + v, none⟩ : Silbot.Shape) = ⟨-dirVec d + (v + dirVec d), none⟩
    congr 1; abel
  · change (⟨dirVec d + v, none⟩ : Silbot.Shape) = ⟨0 + (v + dirVec d), none⟩
    congr 1; abel
  · change (⟨dirVec d + dirVec d + v, none⟩ : Silbot.Shape) = ⟨dirVec d + (v + dirVec d), none⟩
    congr 1; abel

theorem row_start (P : Algo) (A : Area) (b v : Node) (d : ZMod 6) : initial P ⟨A, b, fun i => line d i + v⟩ =
    ⟨moved v (rowC d 0 0 0), fun _ => none⟩ := by
  simp only [initial, moved, rowC, State.mk.injEq, Config.mk.injEq, and_true]
  refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩ <;>
    obtain rfl | rfl | rfl := TwoColourTurn.three j <;> rfl

theorem line_inj (d : ZMod 6) (v : Node) : Function.Injective fun i => line d i + v :=
  fun _ _ h => (TwoColourTurn.spot_admitted d 0).distinct (add_right_cancel h)

/-- The middle node of the row after `n` periods. -/
abbrev rowCentre (d : ZMod 6) (v : Node) (n : ℕ) : Node := v + n • dirVec d

theorem rowCentre_succ (d : ZMod 6) (v : Node) (n : ℕ) : rowCentre d v (n + 1) = rowCentre d v n + dirVec d := by
  simp only [rowCentre, succ_nsmul, add_assoc]

theorem ahead_eq (d : ZMod 6) (v : Node) (n : ℕ) : dirVec d + dirVec d + rowCentre d v n = line d 2 + rowCentre d v (n + 1) := by
  rw [rowCentre_succ]
  change _ = dirVec d + _
  abel

end Period

end TwoColourWalkingRow

open TwoColourWalkingRow

section Walk
variable {P : Algo} {A : Area} {b v : Node} {d β τ φ : ZMod 6} {u : Fin (P.extra + 1)}

/-- **The row is ready to go on.** From the straight start along `d`, moved by `v`, in any area, the walking row stands
`n` nodes further on, the middle particle has pushed and the back end has colour `u`: if the row saw no boundary up to
there, and the hole is on none of its nodes. Every number of colours; `P` need not solve anything. -/
theorem twoColourWalkingRow_ready (r : WalkingRow P d β τ φ u) (n : ℕ)
    (hc : ∀ m ≤ n, ∀ i, Clear A (line d i + rowCentre d v m)) (hb : ∀ m ≤ n, ∀ i, line d i + rowCentre d v m ≠ b) :
    Met P A b (fun i => line d i + v) (trio β τ φ) (moved (rowCentre d v n) (stuck d none u 0 0)) := by
  induction n with
  | zero =>
    have e : rowCentre d v 0 = v := by simp [rowCentre]
    have hc := hc 0 le_rfl
    have hb := hb 0 le_rfl
    rw [e] at hc hb ⊢
    refine open_start (line_inj d v) hc hb r.opens ?_
    have : Shy P ⟨A, b, fun i => line d i + v⟩ (trio β τ φ) (fun _ => False) (fun _ => False)
      (initial P ⟨A, b, fun i => line d i + v⟩) := .start fun i => ⟨hc i, fun h => h⟩
    rwa [row_start] at this
  | succ n ih =>
    have s := row_period (line_inj d v) (hc n (by omega)) (hb n (by omega))
      (by rw [ahead_eq]; exact hc (n + 1) le_rfl 2) r (ih (fun m hm => hc m (by omega)) fun m hm => hb m (by omega))
    rw [decide_eq_true (by rw [ahead_eq]; exact hb (n + 1) le_rfl 2), moved_next, ← rowCentre_succ] at s
    exact open_row (line_inj d v) (hc _ le_rfl) (hb _ le_rfl) r.opens s

/-- **The walking row walks.** As in `twoColourWalkingRow_ready`: after `n + 1` periods all three stand contracted on the
row, `n + 1` nodes further on, with colours `u`, `0`, `0`. -/
theorem twoColourWalkingRow_walks (r : WalkingRow P d β τ φ u) (n : ℕ)
    (hc : ∀ m ≤ n + 1, ∀ i, Clear A (line d i + rowCentre d v m)) (hb : ∀ m ≤ n + 1, ∀ i, line d i + rowCentre d v m ≠ b) :
    Met P A b (fun i => line d i + v) (trio β τ φ) (moved (rowCentre d v (n + 1)) (rowC d u 0 0)) := by
  have s := row_period (line_inj d v) (hc n (by omega)) (hb n (by omega)) (by rw [ahead_eq]; exact hc (n + 1) le_rfl 2) r
    (twoColourWalkingRow_ready r n (fun m hm => hc m (by omega)) fun m hm => hb m (by omega))
  rwa [decide_eq_true (by rw [ahead_eq]; exact hb (n + 1) le_rfl 2), moved_next, ← rowCentre_succ] at s

/-- **The hole on its way.** The front end dies there; the back end, of colour `u`, and the middle particle, of colour
`0`, survive on the two nodes before the hole. -/
theorem twoColourWalkingRow_dies (r : WalkingRow P d β τ φ u) (n : ℕ)
    (hc : ∀ m ≤ n + 1, ∀ i, Clear A (line d i + rowCentre d v m)) (hb : ∀ m ≤ n, ∀ i, line d i + rowCentre d v m ≠ b)
    (hh : b = line d 2 + rowCentre d v (n + 1)) : Met P A b (fun i => line d i + v) (trio β τ φ)
      (moved (rowCentre d v n) (parted d 0 (dirVec d + dirVec d) u 0 0 true false)) := by
  have s := row_period (line_inj d v) (hc n (by omega)) (hb n (by omega)) (by rw [ahead_eq]; exact hc (n + 1) le_rfl 2) r
    (twoColourWalkingRow_ready r n (fun m hm => hc m (by omega)) hb)
  rwa [decide_eq_false (by rw [ahead_eq, hh]; exact fun h => h rfl)] at s

end Walk

namespace TwoColourWalkingRow

/-- The configurations of a run in which the particles take turns in the order `t`, while nobody dies. -/
def orbit (P : Algo) (A : Area) (o : Fin 3 → LocalOrientation) (t : ℕ → Fin 3) (C : Config (P.extra + 1)) :
    ℕ → Config (P.extra + 1)
  | 0 => C
  | n + 1 => turnC P A o (orbit P A o t C n) (some (t n))

theorem orbit_alive {P : Algo} {A : Area} {o : Fin 3 → LocalOrientation} {t : ℕ → Fin 3} {C : Config (P.extra + 1)}
    (al : ∀ i, C.alive i = true) (n : ℕ) (i : Fin 3) : (orbit P A o t C n).alive i = true := by
  induction n with
  | zero => exact al i
  | succ n ih => exact ih

/-- `wide 0` has its sides at distance 40 from the origin. -/
theorem wide_far {x : Node} (h : Fresh.Box 38 x) : Clear (wide 0) x := by
  intro y hy
  simp only [Fresh.Box] at h hy
  simp only [wide, Area.Has, OneColourFixedOpp.sy, Prod.fst_zero, Prod.snd_zero, Prod.fst_add, Prod.snd_add]
  omega

theorem row_box (d : ZMod 6) (i : Fin 3) {m : ℕ} (hm : m ≤ 37) : Fresh.Box 38 (line d i + rowCentre d 0 m) := by
  have h1 := line_box d i
  have h2 := mult_box d m
  simp only [Fresh.Box, rowCentre, zero_add, Prod.fst_add, Prod.snd_add] at h1 h2 ⊢
  omega

/-- The straight start in `wide 0`, with the hole on any other node of the area. -/
theorem wide_ok (d : ZMod 6) {b : Node} (hb : (wide 0).Has b) (hl : ∀ i, line d i ≠ b) :
    (⟨wide 0, b, line d⟩ : World).Admitted := by
  have h := ground_ok d
  exact ⟨h.proper, hb, h.start_mem, hl, h.distinct, h.connected, h.not_delta⟩

theorem line_zero (d : ZMod 6) : (fun i => line d i + (0 : Node)) = line d := funext fun _ => add_zero _

end TwoColourWalkingRow

/-- **Two holes, one of them is entered.** Let `P` solve every admitted world, with any number of colours. In an area `A`,
with the hole on `b₁` or on `b₂`, let the same configuration `C`, everybody alive and no decision pending, be reached from
the same start in the same frames. Then, for every order `t` in which everybody has a turn again and again, somebody
enters `b₁` or `b₂`. The boundary may be in range. So from `C` the turns in the order `t` leave out at most one node. -/
theorem twoColourWalkingRow_enters (P : Algo) (hS : ∀ w : World, w.Admitted → Solves .exact P w) {A : Area}
    {st : Fin 3 → Node} {o : Fin 3 → LocalOrientation} (ho : CommonChirality o) {b₁ b₂ : Node} (hb : b₁ ≠ b₂)
    (adm : ∀ b, b = b₁ ∨ b = b₂ → (⟨A, b, st⟩ : World).Admitted) {C : Config (P.extra + 1)}
    (hr : ∀ b, b = b₁ ∨ b = b₂ → Reached P ⟨A, b, st⟩ o ⟨C, fun _ => none⟩) (al : ∀ i, C.alive i = true)
    {t : ℕ → Fin 3} (ht : ∀ i n, ∃ m ≥ n, t m = i) :
    ∃ n i, ((orbit P A o t C n).shape i).head = b₁ ∨ ((orbit P A o t C n).shape i).head = b₂ := by
  by_contra hn
  have ne : ∀ b, b = b₁ ∨ b = b₂ → ∀ n i, ((orbit P A o t C n).shape i).head ≠ b := by
    rintro b (rfl | rfl) n i h
    · exact hn ⟨n, i, Or.inl h⟩
    · exact hn ⟨n, i, Or.inr h⟩
  have key : ∀ b, b = b₁ ∨ b = b₂ → ∃ T, ∀ n ≥ T, candidates P A (orbit P A o t C n) 0 (o 0) = {b} := by
    intro b hb
    have run : ∀ n, go P ⟨A, b, st⟩ o (turns t) ⟨C, fun _ => none⟩ (2 * n) = ⟨orbit P A o t C n, fun _ => none⟩ := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have hh := ne b hb (n + 1) (t n)
        change (Function.update (orbit P A o t C n).shape (t n) _ (t n)).head ≠ b at hh
        rw [Function.update_self] at hh
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, TwoColourStayers.go, TwoColourStayers.go, ih, turns_even,
          turns_odd, turn_at (orbit_alive al n _) rfl rfl, decide_eq_true hh, ← orbit_alive al n (t n),
          Function.update_eq_self]
        rfl
    obtain ⟨T, hT⟩ := (hr b hb).good (hS _ (adm b hb)) ho (turns t) (fun n => by
      obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
      · rw [run, turns_even]
        exact fun x _ => ⟨fun _ => rfl, nofun⟩
      · rw [TwoColourStayers.go, run, turns_even, turns_odd, look_at (orbit_alive al k _) rfl rfl]
        refine fun x _ => ⟨nofun, fun he => ?_⟩
        cases he
        simp) (fun x n => by
      obtain ⟨m, hm, hx⟩ := ht x n
      exact ⟨⟨2 * m, by omega, by rw [turns_even, hx]⟩, 2 * m + 1, by omega, by rw [turns_odd, hx]⟩)
    refine ⟨T, fun n hn => ?_⟩
    have := (hT (2 * n) (by omega)).2 0
    rw [run] at this
    exact this (orbit_alive al n 0)
  obtain ⟨T, hT⟩ := key _ (Or.inl rfl)
  obtain ⟨T', hT'⟩ := key _ (Or.inr rfl)
  exact hb (Finset.singleton_injective ((hT (T + T') (by omega)).symm.trans (hT' (T + T') (by omega))))

/-- **The walking row at the wall.** The area `wide 0` has its sides at distance 40. From the straight start along `d` at
the origin the walking row walks until its front end is two nodes from a side, `37` nodes further on; nobody has left the
row. Let `b₁ ≠ b₂` be two nodes of the area that the row has not visited, and `t` an order in which everybody has a turn
again and again. If `P` solves every admitted world, somebody then enters `b₁` or `b₂`. Every number of colours. -/
theorem twoColourWalkingRow_wall (P : Algo) (hS : ∀ w : World, w.Admitted → Solves .exact P w) {d β τ φ : ZMod 6}
    {u : Fin (P.extra + 1)} (r : WalkingRow P d β τ φ u) {b₁ b₂ : Node} (hb : b₁ ≠ b₂)
    (h1 : (wide 0).Has b₁ ∧ ∀ m ≤ 37, ∀ i, line d i + m • dirVec d ≠ b₁)
    (h2 : (wide 0).Has b₂ ∧ ∀ m ≤ 37, ∀ i, line d i + m • dirVec d ≠ b₂)
    {t : ℕ → Fin 3} (ht : ∀ i n, ∃ m ≥ n, t m = i) :
    ∃ n i, ((orbit P (wide 0) (trio β τ φ) t (moved ((37 : ℕ) • dirVec d) (rowC d u 0 0)) n).shape i).head = b₁ ∨
      ((orbit P (wide 0) (trio β τ φ) t (moved ((37 : ℕ) • dirVec d) (rowC d u 0 0)) n).shape i).head = b₂ := by
  have h12 : ∀ b, b = b₁ ∨ b = b₂ → (wide 0).Has b ∧ ∀ m ≤ 37, ∀ i, line d i + m • dirVec d ≠ b := by
    rintro b (rfl | rfl)
    · exact h1
    · exact h2
  refine twoColourWalkingRow_enters P hS (trio_ok β τ φ) hb (st := line d) (fun b h => ?_) (fun b h => ?_)
    (fun i => by obtain rfl | rfl | rfl := TwoColourTurn.three i <;> rfl) ht
  · exact wide_ok d (h12 b h).1 fun i => by simpa using (h12 b h).2 0 (by omega) i
  · have s := twoColourWalkingRow_walks (A := wide 0) (v := 0) (b := b) r 36
      (fun m hm i => wide_far (row_box d i (by omega))) fun m hm i => by
        have := (h12 b h).2 m (by omega) i
        simpa only [rowCentre, zero_add] using this
    rw [line_zero] at s
    have := Shy.reached s
    simpa only [rowCentre, zero_add] using this

/-- **A world in which the rule fails if it stays on the row.** Let `P` have the walking row, with any number of colours.
If, for one order `t` of the turns, everybody stays on the line through the row after it has come to the side of `wide 0`,
then `P` does not solve every admitted world. So `P` fails if at the side the row rests, or walks back along itself. -/
theorem twoColourWalkingRow_stays_fails (P : Algo) {d β τ φ : ZMod 6} {u : Fin (P.extra + 1)}
    (r : WalkingRow P d β τ φ u) {t : ℕ → Fin 3} (ht : ∀ i n, ∃ m ≥ n, t m = i)
    (hl : ∀ n i, ∃ m : ℤ, ((orbit P (wide 0) (trio β τ φ) t (moved ((37 : ℕ) • dirVec d) (rowC d u 0 0)) n).shape i).head =
      m • dirVec d) : ¬ ∀ w : World, w.Admitted → Solves .exact P w := by
  intro hS
  obtain ⟨e, he⟩ : ∃ e : ZMod 6, ∀ m : ℤ, m • dirVec d ≠ dirVec e ∧ m • dirVec d ≠ -dirVec e := by
    refine ⟨d + 1, fun m => ?_⟩
    have hd : ∀ d : ZMod 6, (dirVec d).1 * (dirVec (d + 1)).2 - (dirVec d).2 * (dirVec (d + 1)).1 = 1 := by decide
    have := hd d
    constructor <;> intro h <;> rw [Prod.ext_iff] at h <;> obtain ⟨ha, hb⟩ := h <;>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_neg, Prod.snd_neg] at ha hb <;>
      [(rw [← ha, ← hb] at this); (rw [show (dirVec (d + 1)).1 = -(m * (dirVec d).1) by omega,
        show (dirVec (d + 1)).2 = -(m * (dirVec d).2) by omega] at this)] <;> ring_nf at this <;> omega
  have on : ∀ (m : ℕ) (i : Fin 3), ∃ k : ℤ, line d i + m • dirVec d = k • dirVec d := fun m i => by
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact ⟨m - 1, by rw [sub_smul, one_smul, natCast_zsmul, sub_eq_neg_add]; rfl⟩
    · exact ⟨m, by rw [natCast_zsmul]; exact zero_add _⟩
    · exact ⟨m + 1, by rw [add_smul, one_smul, natCast_zsmul, add_comm]; rfl⟩
  have bx := dirVec_box e
  have bn : Fresh.Box 1 (-dirVec e) := Box_neg bx
  obtain ⟨n, i, h⟩ := twoColourWalkingRow_wall P hS r (b₁ := dirVec e) (b₂ := -dirVec e) (ne_neg (Fresh.dirVec_ne e))
    ⟨wide_has (bx.mono (by norm_num)), fun m _ i h => by obtain ⟨k, hk⟩ := on m i; exact (he k).1 (hk.symm.trans h)⟩
    ⟨wide_has (bn.mono (by norm_num)), fun m _ i h => by obtain ⟨k, hk⟩ := on m i; exact (he k).2 (hk.symm.trans h)⟩ ht
  obtain ⟨m, hm⟩ := hl n i
  rw [hm] at h
  exact h.elim (he m).1 (he m).2

section Main
variable (P : Algo) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
include hS

/-- **The arrow of the walking row.** `P` is a walker that solves every admitted world, with any number of colours, and has
the walking row. If in any run, from any start, particle 2 has died far from the boundary, and particle 0, of colour `u`
and frame `β`, and particle 1, of colour `0` and frame `τ`, stand contracted on `p` and `p + dirVec d` with no decision
pending, then the hole is the next node of this line. -/
theorem twoColourWalkingRow_arrow (hW : Walks P) {d β τ φ : ZMod 6} {u : Fin (P.extra + 1)} (r : WalkingRow P d β τ φ u)
    {w : World} (hw : w.Admitted) {o : Fin 3 → LocalOrientation} (ho : CommonChirality o) {J : Fin 3 → Prop}
    {F : Node → Prop} {s : State (P.extra + 1)} (h : Shy P w o J F s) (o0 : o 0 = ⟨β, false⟩) (o1 : o 1 = ⟨τ, false⟩)
    (al : s.cfg.alive 0 = true ∧ s.cfg.alive 1 = true ∧ s.cfg.alive 2 = false) {p : Node}
    (h0 : s.cfg.shape 0 = ⟨p, none⟩ ∧ s.cfg.colour 0 = u ∧ s.pending 0 = none)
    (h1 : s.cfg.shape 1 = ⟨p + dirVec d, none⟩ ∧ s.cfg.colour 1 = 0 ∧ s.pending 1 = none) :
    w.hole = p + (dirVec d + dirVec d) := by
  obtain ⟨n0, n1, n2⟩ := ahead_nodes d
  have bz : Fresh.Box 2 (dirVec d + dirVec d) := (line_box d 2).add d
  have hl : ∀ i, line d i ≠ dirVec d + dirVec d := fun i => by
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact n0.symm
    · exact n1.symm
    · exact n2.symm
  have s1 := twoColourWalkingRow_dies (A := wide 0) (v := 0) (b := dirVec d + dirVec d) r 0
    (fun m hm i => wide_far (row_box d i (by omega))) (fun m hm i => by
      obtain rfl : m = 0 := by omega
      simpa [rowCentre] using hl i) (by
      change _ = dirVec d + rowCentre d 0 1
      simp [rowCentre])
  rw [line_zero] at s1
  have e := twoColourTurnNear_slide P hW hS (row_admitted (bz.mono (by norm_num)) hl) hw (trio_ok β τ φ) ho s1 h (k := 2)
    (v := p) rfl (fun i => ?_) fun i hi => ?_
  · rw [e, add_comm]
  · obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact al.1
    · exact al.2.1
    · exact al.2.2
  · obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact ⟨o0, h0.2.1, rfl, h0.2.2, 0, by simp [moved, parted, Motion.sh, slide, rowCentre], by rw [h0.1, zero_add]⟩
    · exact ⟨o1, h1.2.1, rfl, h1.2.2, dirVec d, by simp [moved, parted, Motion.sh, slide, rowCentre], by
        rw [h1.1, add_comm]⟩
    · exact absurd rfl hi

/-- **The push gives the walking row.** The decisions are those of `twoColourTurnStay_push`: two colours; `P` is a walker
that solves every admitted world; `Split P d τ u 0`; the middle particle, in the frame `τ`, turns off the row on seeing two
ends of colour `u`; the back end takes `u` in place on seeing the start colour, and the front end does not go to a free node
on seeing `u`, in every frame. In the frames `β` and `φ + 3` the back end pushes on seeing `u` and then has colour `u`, and
the front end, in the frame `φ`, then goes straight on. On the row with colours `u`, `0`, `0` the middle particle pushes the
front end and keeps the start colour, or the back end takes the start colour. That the front end takes `u`, and later the
start colour, is proved here and not assumed. -/
theorem twoColourWalkingRow_push (hW : Walks P) (h2 : P.colours = 2) {d τ : ZMod 6} {u : Fin (P.extra + 1)}
    (sp : Split P d τ u 0) (hu : u ≠ 0) {x : Node} (hd : (midSees P d τ u).2 = .toward x) (x1 : x ≠ -dirVec d)
    (x2 : x ≠ dirVec d) (hb : ∀ β, (backSees P d β 0 0).2 = .stay ∧ (backSees P d β 0 0).1.getD 0 = u)
    (hl : ∀ φ y, (frontSees P d φ none u 0).2 = .toward y → y = 0) {β φ : ZMod 6}
    (hp : ∀ β', β' = β ∨ β' = φ + 3 → (backSees P d β' 0 u).2 = .toward 0 ∧ (backSees P d β' 0 u).1.getD u = u)
    (hz : (frontSees P d φ (some 0) u 0).2 = .toward (dirVec d + dirVec d))
    (ha : ((rowSees P d τ u).2 = .toward (dirVec d) ∧ (rowSees P d τ u).1.getD 0 = 0) ∨
      (endSees P d β 0 0).1.getD u = 0) : PushRow P d β τ φ u := by
  obtain ⟨p1, p2⟩ := hp _ (Or.inr rfl)
  obtain ⟨-, z, z0, all, h3⟩ := twoColourTurnStay_push P hS hW h2 sp hu hd x1 x2 hb hl p1
  rw [p2] at all
  have hz2 : z = dirVec d + dirVec d := by
    have := (all φ).symm.trans hz
    injection this
  have h4 := h3 p2 hz2
  rw [add_assoc, show (3 : ZMod 6) + 3 = 0 from by decide, add_zero] at h4
  exact { start := sp.push
          takes := hb β
          again := ha.imp id fun h => ⟨twoColourTurnHome_first P hW hS d β, h⟩
          front := ⟨hl φ, twoColourTurnStay_takes P hS h2 sp hu (hb β).1 (hb β).2 (hl φ)⟩
          push := hp β (Or.inl rfl)
          ahead := ⟨hz, h4⟩ }

/-- **Staying on the empty place and following gives the walking row**, for `h = 0`. The decisions are those of
`twoColourTurnStay_left`: as in `twoColourWalkingRow_push`, but the front end, in the frame `φ`, goes straight on on seeing
`u`, and the back end, in the frames `β` and `φ + 3`, stays on the empty place, then follows to `0`, and has colour `u`
there. That the front end has the start colour is proved here and not assumed. -/
theorem twoColourWalkingRow_left (h2 : P.colours = 2) {δ : ZMod 6} (hδ : (P.rule (seesNobody _)).2 = .expand δ)
    {d τ : ZMod 6} {u : Fin (P.extra + 1)} (sp : Split P d τ u 0) (hu : u ≠ 0) {x : Node}
    (hd : (midSees P d τ u).2 = .toward x) (x1 : x ≠ -dirVec d) (x2 : x ≠ dirVec d)
    (hb : ∀ β, (backSees P d β 0 0).2 = .stay ∧ (backSees P d β 0 0).1.getD 0 = u) {β φ : ZMod 6}
    (hz : (frontSees P d φ none u 0).2 = .toward (dirVec d + dirVec d))
    (hg : ∀ β', β' = β ∨ β' = φ + 3 → (gapSees P d β' 0).2 = .stay ∧ (followSees P d β' 0).2 = .toward 0 ∧
      (followSees P d β' 0).1.getD ((gapSees P d β' 0).1.getD u) = u)
    (ha : ((rowSees P d τ u).2 = .toward (dirVec d) ∧ (rowSees P d τ u).1.getD 0 = 0) ∨
      (endSees P d β 0 0).1.getD u = 0) : FollowRow P d β τ φ u := by
  obtain ⟨g1, g2, g3⟩ := hg _ (Or.inr rfl)
  obtain ⟨-, -, -, h4⟩ := twoColourTurnStay_left P hS h2 hδ sp hu hd x1 x2 hb (φ := φ) (h := 0) (Or.inl rfl)
    (by rw [add_zero]; exact hz)
  obtain ⟨q1, q2, q3⟩ := hg _ (Or.inl rfl)
  exact { start := sp.push
          takes := hb β
          again := ha.imp id fun h => ⟨twoColourTurnHome_first P ⟨δ, hδ⟩ hS d β, h⟩
          leave := ⟨hz, h4 rfl g1 g2 g3⟩
          wait := q1
          follow := ⟨q2, q3⟩ }

end Main

end MobilityMatters.Survey.BlackHoleSearchAmoebots
