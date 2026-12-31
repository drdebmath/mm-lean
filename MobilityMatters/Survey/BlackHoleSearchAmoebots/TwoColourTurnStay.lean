module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourTurnNear

@[expose] public section
/-!
# Two colours and the exact goal: the back end that pushes, hops, or stays on the empty place

Hub task #7475 (continues #7469, #7461 and #7457). Model: `ParticleModel.lean`, unchanged, with its declared
restrictions (three particles, no Δ start, "exact" means that every survivor names the black hole), rotations fixed for
the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1, Theorem 4 (p. 6); pages are PDF pages. Terms of
`TwoColourTurnLeave.lean` and `TwoColourTurnNear.lean`: the middle particle (frame `τ`) has pushed toward the front end
(frame `φ`, on `dirVec d`) and keeps the start colour `0` (`Split P d τ u 0`, so `m = 0`); the back end (frame `β`) is on
`-dirVec d`; `u ≠ 0` is the other colour. "Solver": `P` solves every admitted world. *Recolours in place* (`hb`): the back
end stays and takes `u` on seeing the start colour. *Item (1b)* (`hl`): the front end does not go to a free node on seeing
`u`. *Turns off the row* (`hd`): on seeing two contracted ends of colour `u` the middle particle, in the frame `τ`, goes to
a node `x ≠ dirVec d`, `-dirVec d`. `followSees`: the answer of the back end at home when it sees only the middle particle,
contracted on `dirVec d`. `hopSees`, `holdSees`: the answers of the back end on `y`, and of the front end to it.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for walkers | `twoColourExact_left_walk` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source: the row moved by `dirVec d` does not occur with both ends coloured `u`, in opposite frames, when the hole is on `dirVec d + x` | `twoColourTurnStay_row` | PROVED (CONDITIONAL: `Walks P`; solver; `hd`; `β = φ + 3`). Every number of colours |
| item (1b): the front end takes `u` on seeing `u` | `twoColourTurnStay_takes` | PROVED (CONDITIONAL: solver; `P.colours = 2`; `Split P d τ u 0`; `u ≠ 0`; `hb` in the frame `β`; `hl` in the frame `φ`) |
| item (1b), the push: then the front end must go to a free node | `twoColourTurnStay_forced` | PROVED (CONDITIONAL: solver; `Stuck P d β τ φ (some 0) k m c2`). Every number of colours |
| item (1b), the push: this node is the same in all frames `φ` | `twoColourTurnStay_target` | PROVED (CONDITIONAL: `Walks P`; solver; `Stuck` as in `_forced`, in both frames). Every number of colours |
| item (1b), the push, front end straight on: it does not have colour `u` afterwards | `twoColourTurnStay_straight` | PROVED (CONDITIONAL: `Walks P`; solver; `hd`; `β = φ + 3`; `Stuck P d β τ φ (some 0) u m c2`). Every number of colours |
| item (1b), the push: what is left, together | `twoColourTurnStay_push` | PROVED (CONDITIONAL: `Walks P`; solver; `P.colours = 2`; `Split P d τ u 0`; `u ≠ 0`; `hd`; `hb` and `hl` in every frame) |
| item (1b), a hop to any free node: the back end does not go home again while the front end has colour `u` | `twoColourTurnStay_home` | PROVED (CONDITIONAL: solver; `P.colours = 2`; `Split P d τ u 0`; `u ≠ 0`; `hb` in the frame `β`; `hl` in the frame `φ`) |
| item (1b), a hop to any free node: what is left | `twoColourTurnStay_hop` | PROVED (CONDITIONAL: as `_home`, and `Walks P`) |
| item (2): the front end, having left, goes nowhere but back to `dirVec d` | `twoColourTurnStay_front` | PROVED (CONDITIONAL: `Walks P`; solver; `Stuck P d β τ φ none c0 m c2`; it went to `z ≠ 0` out of sight of `-dirVec d`; the middle particle has followed; the back end has not acted since). Every number of colours |
| item (2): the back end that stays and follows to `0` in the frame `τ + 3` does not have the colour of the middle particle | `twoColourTurnStay_colour` | PROVED (CONDITIONAL: as `_front`, with `β = τ + 3`; it stays on the empty place, then goes to `0`). Every number of colours |
| item (2), `h = 0`: if the front end has colour `u` after it has left, the back end does not stay and follow to `0` with colour `u` | `twoColourTurnStay_follow` | PROVED (CONDITIONAL: `Walks P`; solver; `hd`; `β = φ + 3`; `Stuck P d β τ φ none c0 m c2`). Every number of colours |
| item (2): what is left, together; the middle particle that has followed goes to no new node, without `β = φ` | `twoColourTurnStay_left` | PROVED (CONDITIONAL: solver; `P.colours = 2`; walks along `δ`; `Split P d τ u 0`; `u ≠ 0`; `hd`; `hb` in every frame; the front end goes to `dirVec d + dirVec (d + h)`, `h = 0, 1, 5`, in the frame `φ`) |
| not in the source: `hd` holds in the frame `τ` of `twoColourTurnPush_split` | `twoColourTurnStay_split` | PROVED (CONDITIONAL: `Walks P`; solver; `P.colours = 2`; the middle particle turns off the row in some frame `ρ`) |
| item (1): the push, `hopTo d 1` or `hopTo d 5` on seeing `u` excluded in full | - | NOT PROVED and not refuted; see "What is left" |
| item (2): staying on the empty place excluded in full, for one `h` | - | NOT PROVED and not refuted |
| item (3): `h = 0`, `j = 2` in the excepted frame | - | NOT PROVED; not treated here |
| item (4): no walker with `m = 0` whose back end recolours in place | - | NOT PROVED and not refuted |

**No survey row is proved here**: `obligation_lb_DiLuna2026Proximity_exact_1` needs `thm4`. No walker that solves
every admitted world is known; if there is none, the theorems with this hypothesis are vacuous, as Theorem 4 would have
it.

## The argument

*The row again* (`_row`). The middle particle decides on the moved row as at the start (`decision_twin`), so with ends of
colour `u` it goes to `dirVec d + x`. With the hole there the two ends survive in opposite frames with equal colours, and
the hole is not their midpoint (`twoColourTurnAbout_apart`). A push of the back end with the front end straight on, and a
back end that stays and then follows, both lead to this row (`push_run`, `follow_run`).

*To and fro* (`_home`). The back end looks four times in a row: it hops and is at home again, or it rests. The front end
looks only when the back end is at home. So nobody ever visits another node, against `twoColourTurnBack_never`. `_takes`:
let the back end look first; then the front end sees `u` only, and the back end sees `0` only.

*The middle particle* (`_left`). Its view after it has followed does not depend on the frame `β`, and the back end has
colour `u` in every frame; so the case `β = φ` of `twoColourTurnNear_middle` is enough.

## What is left

(1b), the push: the front end goes to one node `z` in all frames. If `z` is straight on and the back end has `u`, the front
end in the frame `β + 3` has the start colour afterwards; its other frames are open, and so is a back end in a frame
`β ≠ τ + 3` that has the start colour after the push. Bends are open with both colours. (1b), a hop to `y`: the back end stays on `y` or pushes
toward `0`, and then the front end leaves, or takes `0` on seeing it rest there. (2): the back end follows to `0` or goes to
a new node, or it stays there too; if `h = 0`, and it follows in the frame `φ + 3` and has `u`, then the front end has `0`
(other frames of the back end are open).

**These cases cannot be excluded far from the boundary by the straight start alone**, as far as the search shows: in
each of them there is a table for which it finds no contradiction, in which the row forms again one node further on and
walks on. A proof has to use the boundary, or the bent start.

## The search (a guide, not a proof)

`fr` of #7421 (ownscratch/lane5/7475, `c1.py` to `c4.py`), about 26 CPU-minutes, middle particle in the frame `0`, `δ = 0` for
the row along `d = 0, 3`, the same answers in all frames, straight starts, runs up to 10 nodes from the origin.
- The front end takes `0` on seeing `u`: contradictory in all 12 cases, at once (this is `_takes`).
- The push with colour `u`, front end straight on with colour `u`: contradictory in all 4 cases (`_straight`). With colour
  `0`: in all 4 cases a table is left with no contradiction, also with 60000 configurations per frame triple. One of them,
  run separately in 216 combinations of frames and orders, never leaves the row. The same for some bends with colour `0`.
- A hop to `hopTo d 1` or `hopTo d 5` with colour `0`, then home: contradictory in all 32 cases (`_home`). A hop to
  `hopTo d 1` with colour `u`, after which the front end goes on in the same direction with colour `0`: a table is left in 3
  of 4 cases.
- `h = 0`, the back end stays on the empty place and follows to `0`: front end `u` and back end `u` contradictory in all 4
  cases (`_follow`); front end `0` and back end `u`: a table is left in all 4 cases.
- Six of these tables with bent starts added: undecided after 40 s each. A table that is left is no solver: the boundary is
  not tested.

Import closure: 60 files (budget 71): the closure of `TwoColourTurnNear` (59) and this file.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourPush
open TwoColourFollow TwoColourTurnAbout TwoColourTurnFrames TwoColourTurnHome TwoColourTurnHop TwoColourTurnPush
open TwoColourTurnBack TwoColourTurnInPlace TwoColourTurnLeave TwoColourTurnNear

namespace TwoColourTurnStay

/-! ## Nodes -/

theorem side_nodes : ∀ d e : ZMod 6, dirVec e ≠ -dirVec d → dirVec e ≠ dirVec d →
    dirVec d + dirVec e ≠ 0 ∧ dirVec d + dirVec e ≠ dirVec d ∧ dirVec d + dirVec e ≠ -dirVec d ∧
      dirVec d + dirVec e ≠ dirVec d + dirVec d ∧
      dirVec d + dirVec e + (dirVec d + dirVec e) ≠ 0 + (dirVec d + dirVec d) := by decide +kernel

theorem on_nodes : ∀ d : ZMod 6, dirVec d + dirVec d ≠ 0 ∧ dirVec d + dirVec d ≠ dirVec d := by decide +kernel

/-- No node that the front end can enter is the midpoint of `0` and `dirVec d`. -/
theorem mid_nodes : ∀ d f : ZMod 6, dirVec d + dirVec f + (dirVec d + dirVec f) ≠ dirVec d + 0 := by decide +kernel

/-- A step from a node that the front end can enter, out of sight of the back end, leads to `dirVec d` or to a node
that is not on the row. -/
theorem next_nodes : ∀ d f g : ZMod 6, ¬ Near (-dirVec d) (dirVec d + dirVec f) →
    dirVec d + dirVec f + dirVec g ≠ dirVec d →
      dirVec d + dirVec f + dirVec g ≠ 0 ∧ dirVec d + dirVec f + dirVec g ≠ -dirVec d := by decide +kernel

/-! ## The row one node further on -/

section Row
variable {P : Algo} {d β τ φ : ZMod 6} {x y z b : Node} {k m c2 u : Fin (P.extra + 1)}

/-- The middle particle of the row `0`, `dirVec d`, `dirVec d + dirVec d` decides as at the start, moved by `dirVec d`. -/
theorem row_mid : decision P (wide 0) (parted d 0 (dirVec d + dirVec d) u m u true true) 1 (trio β τ φ 1) =
    ((midSees P d τ u).1, (slide (dirVec d)).de (midSees P d τ u).2) := by
  have d0 := Fresh.dirVec_ne d
  obtain ⟨n0, n1⟩ := on_nodes d
  have hs := bal_sound (fit_home d (t := none) (Or.inl rfl)) u m
  have hs' : Sound (parted d 0 (dirVec d + dirVec d) u m u true true) := by
    refine ⟨fun i j _ _ h => ?_, fun i w h => ?_⟩
    · obtain rfl | rfl | rfl := TwoColourTurn.three i <;> obtain rfl | rfl | rfl := TwoColourTurn.three j
      · rfl
      · exact absurd h.symm d0
      · exact absurd h.symm n0
      · exact absurd h d0
      · rfl
      · exact absurd h.symm n1
      · exact absurd h n0
      · exact absurd h n1
      · rfl
    · obtain rfl | rfl | rfl := TwoColourTurn.three i <;> exact nomatch h
  have tw : TwinC (slide (dirVec d)) (bal (-dirVec d) none u m) (parted d 0 (dirVec d + dirVec d) u m u true true) := by
    intro i
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact ⟨rfl, fun _ => ⟨by simp [parted, bal, Motion.sh, slide], rfl⟩⟩
    · exact ⟨rfl, fun _ => ⟨by simp [parted, bal, Motion.sh, slide], rfl⟩⟩
    · exact ⟨rfl, fun _ => ⟨by simp [parted, bal, Motion.sh, slide], rfl⟩⟩
  have e := decision_twin (P := P) (g := slide (dirVec d)) (slide_has (wide 0) (dirVec d)) hs hs' tw (i := 1) rfl τ
  rw [mid_eq] at e
  have t0 : τ + (slide (dirVec d)).τ = τ := add_zero τ
  rw [t0] at e
  refine (decision_clear P (home_clear d 2) (fun v hv => ?_) _).trans e
  change (slideArea (wide 0) (dirVec d)).Has (dirVec d + v)
  rw [add_comm, slide_has]
  have := home_clear d 1 v hv
  rwa [show line d 1 + v = v from zero_add v] at this

/-- The back end pushes, the front end goes to the free node `z` on seeing it expanded, and all three finish their moves:
the back end stands on `0` and the middle particle on `dirVec d`. The hole can be on `z` or elsewhere. -/
theorem push_run (h : Stuck P d β τ φ (some 0) k m c2) (hz : (frontSees P d φ (some 0) k m).2 = .toward z) (z0 : z ≠ 0)
    (hb : Fresh.Box 5 b) (hl : ∀ i, line d i ≠ b) :
    Run P d b β τ φ ⟨parted d 0 z k m ((frontSees P d φ (some 0) k m).1.getD c2) true (decide (z ≠ b)),
      fun _ => none⟩ := by
  obtain ⟨f, hf⟩ := front_next hz
  obtain ⟨n0, n2, -, -⟩ := front_nodes d f (hf ▸ z0)
  have bz : Fresh.Box 2 z := by rw [hf]; exact (line_box d 2).add f
  rw [← hf] at n0 n2
  have d0 := Fresh.dirVec_ne d
  have dn := ne_neg d0
  have h0b : (0 : Node) ≠ b := hl 1
  have h2b : dirVec d ≠ b := hl 2
  have s := h b hb hl
  have s1 := shy_turn s (i := 2) (fun h => h) rfl front_eq (T := ⟨dirVec d, some z⟩) (by
    rw [hz]
    refine mv_go rfl ⟨f, hf⟩ (fun j _ h => ?_) fun j _ h => ?_ <;> obtain rfl | rfl | rfl := TwoColourTurn.three j
    · exact dn h.1.symm
    · exact d0 h.1.symm
    · exact nomatch h.2
    · exact n0 h.1.symm
    · exact z0 h.1.symm
    · exact nomatch h.2) (s.clear 2)
  simp only [stuck, up2, decide_eq_true h2b] at s1
  have s2 := shy_turn s1 (i := 2) (fun h => h) rfl (committed (Option.some_ne_none _) _) (T := ⟨z, none⟩)
    (mv_in (p := dirVec d) rfl (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact n0.symm
      · exact z0.symm
      · exact n2.symm) _) ⟨wide_clear bz, fun h => h⟩
  simp only [up2] at s2
  have s3 := shy_turn s2 (i := 1) (fun h => h) rfl (committed (Option.some_ne_none _) _) (T := ⟨dirVec d, none⟩)
    (mv_in (p := 0) rfl (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact dn.symm
      · exact d0.symm
      · exact n2) _) ⟨home_clear d 2, fun h => h⟩
  simp only [up1, decide_eq_true h2b] at s3
  have s4 := shy_turn s3 (i := 0) (fun h => h) rfl (committed (Option.some_ne_none _) _) (T := ⟨0, none⟩)
    (mv_in (p := -dirVec d) rfl (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact neg_ne_zero.2 d0
      · exact d0
      · exact z0) _) ⟨home_clear d 1, fun h => h⟩
  simp only [up0, decide_eq_true h0b] at s4
  exact s4

/-! ## The back end stays on the empty place and then follows -/

/-- What the back end decides at home, in the frame `β`, after the middle particle, of colour `m`, has entered `dirVec d`,
when it sees nobody else. -/
def followSees (P : Algo) (d β : ZMod 6) (m : Fin (P.extra + 1)) : Decided (P.extra + 1) :=
  decision P (wide 0) (parted d (-dirVec d) (dirVec d) 0 m 0 true false) 0 ⟨β, false⟩

/-- The back end does not see the front end on `z`, dead or alive. -/
theorem follow_eq (h : ¬ Near (-dirVec d) z) (a : Bool) :
    decision P (wide 0) (parted d (-dirVec d) z k m c2 true a) 0 (trio β τ φ 0) = followSees P d β m := by
  refine same_sight rfl fun x hx hN => ?_
  change x ≠ -dirVec d at hx
  have h1 : z ≠ x := by rintro rfl; exact h hN
  have h2 := Ne.symm hx
  by_cases h3 : dirVec d = x
  · have e : ∀ (z : Node) (k c : Fin (P.extra + 1)) (a : Bool),
        (parted d (-dirVec d) z k m c true a).at x = some 1 := fun z k c a => by
      simp_all [Config.at, parted]
    rw [e, e]
    refine ⟨rfl, fun j hj => ?_⟩
    obtain rfl := Option.some.inj hj
    exact ⟨rfl, rfl⟩
  · have e : ∀ (z : Node) (k c : Fin (P.extra + 1)) (a : Bool), (a = false ∨ z ≠ x) →
        (parted d (-dirVec d) z k m c true a).at x = none := fun z k c a h => by
      rcases h with rfl | h <;> simp_all [Config.at, parted]
    rw [e _ _ _ _ (Or.inr h1), e _ _ _ _ (Or.inl rfl)]
    exact ⟨rfl, nofun⟩

/-- The back end stays on seeing the empty place, the middle particle enters `dirVec d`, and the back end follows to `0`. -/
theorem follow_run (h : Stuck P d β τ φ none k m c2) (hz : (frontSees P d φ none k m).2 = .toward z) (z0 : z ≠ 0)
    (hn : ¬ Near (-dirVec d) z) (hg : (gapSees P d β m).2 = .stay) (hf : (followSees P d β m).2 = .toward 0)
    (hb : Fresh.Box 5 b) (hl : ∀ i, line d i ≠ b) :
    Run P d b β τ φ ⟨parted d 0 z ((followSees P d β m).1.getD ((gapSees P d β m).1.getD k)) m
      ((frontSees P d φ none k m).1.getD c2) true (decide (z ≠ b)), fun _ => none⟩ := by
  obtain ⟨-, lz⟩ := front_free hz z0
  have d0 := Fresh.dirVec_ne d
  have dn := ne_neg d0
  have h0b : (0 : Node) ≠ b := hl 1
  have hhb : -dirVec d ≠ b := hl 0
  have s := gap_act (t := none) hn (lz 2).symm hhb (hl 2) hg (gap_run h hz z0 hb hl)
  have s1 := shy_turn s (i := 0) (fun h => h) rfl (follow_eq hn _) (T := ⟨-dirVec d, some 0⟩) (by
    rw [hf]
    refine mv_go rfl ⟨d, by simp⟩ (fun j _ h => ?_) fun j _ h => ?_ <;>
      obtain rfl | rfl | rfl := TwoColourTurn.three j <;> exact nomatch h.2) (s.clear 0)
  simp only [up0, decide_eq_true hhb] at s1
  have s2 := shy_turn s1 (i := 0) (fun h => h) rfl (committed (Option.some_ne_none _) _) (T := ⟨0, none⟩)
    (mv_in (p := -dirVec d) rfl (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact neg_ne_zero.2 d0
      · exact d0
      · exact z0) _) ⟨home_clear d 1, fun h => h⟩
  simp only [up0, decide_eq_true h0b] at s2
  exact s2

end Row

/-! ## The back end hops -/

section Hop
variable {P : Algo} {d β τ φ : ZMod 6} {y b : Node} {t : Option Node} {k m c2 : Fin (P.extra + 1)}

/-- The back end stands on `y`, contracted or expanded toward `t`; the middle particle is expanded toward the front end. -/
def hold {c : ℕ} (d : ZMod 6) (y : Node) (t : Option Node) (k m c2 : Fin c) : Config c :=
  ⟨![⟨y, t⟩, ⟨0, some (dirVec d)⟩, ⟨dirVec d, none⟩], ![k, m, c2], ![true, true, true]⟩

/-- What the back end decides on `y` in the frame `β`, when the front end has colour `c2`. -/
def hopSees (P : Algo) (d β : ZMod 6) (y : Node) (m c2 : Fin (P.extra + 1)) : Decided (P.extra + 1) :=
  decision P (wide 0) (hold d y none 0 m c2) 0 ⟨β, false⟩

/-- What the front end decides at home in the frame `φ`, when the back end is on `y` with colour `k`. -/
def holdSees (P : Algo) (d φ : ZMod 6) (y : Node) (t : Option Node) (k m : Fin (P.extra + 1)) : Decided (P.extra + 1) :=
  decision P (wide 0) (hold d y t k m 0) 2 ⟨φ, false⟩

theorem hop_eq : decision P (wide 0) (hold d y none k m c2) 0 (trio β τ φ 0) = hopSees P d β y m c2 :=
  decision_own P _ _ _ (fun j hj => by
    obtain rfl | rfl | rfl := TwoColourTurn.three j
    · exact absurd rfl hj
    · rfl
    · rfl) _

theorem hold_eq : decision P (wide 0) (hold d y t k m c2) 2 (trio β τ φ 2) = holdSees P d φ y t k m :=
  decision_own P _ _ _ (fun j hj => by
    obtain rfl | rfl | rfl := TwoColourTurn.three j
    · rfl
    · rfl
    · exact absurd rfl hj) _

/-- The back end on `y` expands toward a neighbour `x` that is not joined to it by the middle particle. -/
theorem hop_mv {x : Node} (h : (hopSees P d β y m c2).2 = .toward x) (yd : y ≠ dirVec d) (y0 : y ≠ 0) :
    mvS (hold d y none k m c2) 0 (hopSees P d β y m c2).2 = ⟨y, some x⟩ := by
  rw [h]
  refine mv_go rfl (toward_next h) (fun j _ h => ?_) fun j _ h => ?_ <;>
    obtain rfl | rfl | rfl := TwoColourTurn.three j
  · exact nomatch h.2
  · exact y0 h.1.symm
  · exact nomatch h.2
  · exact nomatch h.2
  · exact yd (Option.some.inj h.2).symm
  · exact nomatch h.2

theorem back_home (h : (hopSees P d β y m c2).2 = .toward (-dirVec d)) (yd : y ≠ dirVec d) (y0 : y ≠ 0) :
    turnC P (wide 0) (trio β τ φ) (away d y k m c2 true) (some 0) =
      ret d y ((hopSees P d β y m c2).1.getD k) m c2 := by
  change turnC P (wide 0) (trio β τ φ) (hold d y none k m c2) (some 0) = _
  simp only [turnC, hop_eq, hop_mv h yd y0]
  simp only [hold, ret, up0]
  rfl

/-- The middle particle does nothing while the front end is on its node. -/
theorem hold_mid : turnC P (wide 0) (trio β τ φ) (hold d y t k m c2) (some 1) = hold d y t k m c2 := by
  have hm : ∀ a, mvS (hold d y t k m c2) 1 a = ⟨0, some (dirVec d)⟩ := fun a => mv_block rfl (j := 2) rfl rfl a
  simp only [turnC, committed (D := hold d y t k m c2) (i := 1) (Option.some_ne_none _), hm]
  simp only [hold, up1]
  rfl

/-- A front end that does not go to a free node stays where it is. -/
theorem hold_front (h : ∀ z, (holdSees P d φ y t k m).2 = .toward z → z = 0) :
    turnC P (wide 0) (trio β τ φ) (hold d y t k m c2) (some 2) =
      hold d y t k m ((holdSees P d φ y t k m).1.getD c2) := by
  have hm : mvS (hold d y t k m c2) 2 (holdSees P d φ y t k m).2 = ⟨dirVec d, none⟩ := by
    cases hd : (holdSees P d φ y t k m).2 with
    | stay => exact mv_stay rfl
    | toward x =>
      obtain rfl := h x hd
      exact mv_still rfl ⟨1, rfl, Or.inr ⟨rfl, rfl⟩⟩
  simp only [turnC, hold_eq, hm]
  simp only [hold, up2]
  rfl

theorem hold_rest (h : (hopSees P d β y m c2).2 = .stay) :
    turnC P (wide 0) (trio β τ φ) (hold d y none k m c2) (some 0) =
      hold d y none ((hopSees P d β y m c2).1.getD k) m c2 := by
  have hm : mvS (hold d y none k m c2) 0 (hopSees P d β y m c2).2 = ⟨y, none⟩ := by rw [h]; exact mv_stay rfl
  simp only [turnC, hop_eq, hm]
  simp only [hold, up0]
  rfl

theorem hold_push : turnC P (wide 0) (trio β τ φ) (hold d y (some 0) k m c2) (some 0) = hold d y (some 0) k m c2 := by
  have hm : ∀ a, mvS (hold d y (some 0) k m c2) 0 a = ⟨y, some 0⟩ := fun a => mv_block rfl (j := 1) rfl rfl a
  simp only [turnC, committed (D := hold d y (some 0) k m c2) (i := 0) (Option.some_ne_none _), hm]
  simp only [hold, up0]
  rfl

theorem hop_nodes : ∀ d g : ZMod 6, -dirVec d + dirVec g ≠ 0 → ∀ e,
    -dirVec d + dirVec g + dirVec e ≠ dirVec d ∧ -dirVec d + dirVec g + dirVec e ≠ -dirVec d + dirVec g := by
  decide +kernel

/-- The two holes of `twoColourTurnBack_never` are far from the row. -/
theorem far_hole (hb : b = ((0, 5) : Node) ∨ b = (1, 5)) : Fresh.Box 5 b ∧ ∀ x, Fresh.Box 4 x → x ≠ b := by
  refine ⟨by rcases hb with rfl | rfl <;> norm_num [Fresh.Box], ?_⟩
  rintro x hx rfl
  rcases hb with rfl | rfl <;> norm_num [Fresh.Box] at hx

end Hop

/-- The middle particle that turns off the row in the frame `ρ` also does so in the frame `ρ + 3`. -/
theorem turns_both {P : Algo} {d ρ τ : ZMod 6} {u : Fin (P.extra + 1)} {x : Node}
    (hd : (midSees P d ρ u).2 = .toward x) (x1 : x ≠ -dirVec d) (x2 : x ≠ dirVec d) (hτ : τ = ρ ∨ τ = ρ + 3) :
    ∃ x', (midSees P d τ u).2 = .toward x' ∧ x' ≠ -dirVec d ∧ x' ≠ dirVec d := by
  rcases hτ with rfl | rfl
  · exact ⟨x, hd, x1, x2⟩
  · refine ⟨0 - x, by rw [TwoColourTurnHop.mid_turn, hd]; rfl, fun h => x2 ?_, fun h => x1 ?_⟩
    · rw [zero_sub] at h; exact neg_injective h
    · rw [zero_sub] at h; rw [← h, neg_neg]

end TwoColourTurnStay

open TwoColourTurnStay

section Stay
variable (P : Algo) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
include hS

/-- **The row does not form again with both ends coloured `u`.** Let `P` be a walker that solves every admitted world, with
any number of colours, whose middle particle, in the frame `τ`, turns off the row, to `x`, when it sees contracted ends of
colour `u`. Then no run leads to the row moved by `dirVec d`, with ends of colour `u` in opposite frames, if the hole is on
`dirVec d + x`. Otherwise the middle particle dies there, the ends have equal colours and opposite frames, and the hole is
not their midpoint. -/
theorem twoColourTurnStay_row (hW : Walks P) {d β τ φ : ZMod 6} (op : β = φ + 3) {u m : Fin (P.extra + 1)} {x : Node}
    (hd : (midSees P d τ u).2 = .toward x) (x1 : x ≠ -dirVec d) (x2 : x ≠ dirVec d)
    (h : Run P d (dirVec d + x) β τ φ ⟨parted d 0 (dirVec d + dirVec d) u m u true true, fun _ => none⟩) : False := by
  obtain ⟨e, he⟩ : ∃ e, x = dirVec e := by
    obtain ⟨e, he⟩ := toward_next hd
    exact ⟨e, he.trans (zero_add _)⟩
  obtain ⟨n0, n2, n1, nz, nm⟩ := side_nodes d e (he ▸ x1) (he ▸ x2)
  have bx : Fresh.Box 2 (dirVec d + x) := by rw [he]; exact (line_box d 2).add e
  rw [← he] at n0 n1 n2 nz nm
  have hl : ∀ i, line d i ≠ dirVec d + x := fun i => by
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact n1.symm
    · exact n0.symm
    · exact n2.symm
  have hd' : ((slide (dirVec d)).de (midSees P d τ u).2) = .toward (dirVec d + x) := by
    rw [hd, add_comm]; rfl
  have s1 := shy_turn h (i := 1) (fun h => h) rfl row_mid (T := ⟨dirVec d, some (dirVec d + x)⟩) (by
    rw [hd']
    refine mv_go rfl ⟨e, by rw [he]⟩ (fun j _ h => ?_) fun j _ h => ?_ <;>
      obtain rfl | rfl | rfl := TwoColourTurn.three j <;> exact nomatch h.2) (h.clear 1)
  simp only [parted, up1, decide_eq_true n2.symm] at s1
  have s2 := shy_turn s1 (i := 1) (fun h => h) rfl (committed (Option.some_ne_none _) _) (T := ⟨dirVec d + x, none⟩)
    (mv_in (p := dirVec d) rfl (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact n0.symm
      · exact n2.symm
      · exact nz.symm) _) ⟨wide_clear bx, fun h => h⟩
  simp only [up1, ne_eq, not_true_eq_false, decide_false] at s2
  exact nm (twoColourTurnAbout_apart P hW hS (row_admitted (bx.mono (by norm_num)) hl) (trio_ok _ _ _) s2 (i := 2)
    (j := 0) (k := 1) (by decide) (by decide) (by decide) (Or.inr op) rfl rfl rfl (p := dirVec d + dirVec d)
    (q := 0) rfl rfl rfl rfl rfl |>.trans (add_comm _ _))

/-! ## The back end pushes -/

/-- **After the push of the back end the front end must leave.** The middle particle and the back end are both expanded and
cannot move; so the front end goes to a free node on seeing them, with the colour that the back end really has. Every
number of colours; `P` need not be a walker. -/
theorem twoColourTurnStay_forced {d β τ φ : ZMod 6} {k m c2 : Fin (P.extra + 1)}
    (h : Stuck P d β τ φ (some 0) k m c2) : ∃ z, z ≠ 0 ∧ (frontSees P d φ (some 0) k m).2 = .toward z := by
  by_contra hn
  have no : ∀ z, (frontSees P d φ (some 0) k m).2 = .toward z → z = 0 := fun z hz => by
    by_contra z0
    exact hn ⟨z, z0, hz⟩
  have boxes : ∀ i, Fresh.Box 4 (line d i) := fun i => (line_box d i).mono (by norm_num)
  refine twoColourTurnBack_never P hS (Inv := fun _ C => ∃ c, C = stuck d (some 0) k m c) ⟨c2, rfl⟩ (fun b hb =>
    h b (by rcases hb with rfl | rfl <;> norm_num [Fresh.Box]) fun i he => ?_) ?_ ?_
  · have := boxes i
    rw [he] at this
    rcases hb with rfl | rfl <;> norm_num [Fresh.Box] at this
  · rintro n C ⟨c, rfl⟩
    refine ⟨fun i => by obtain rfl | rfl | rfl := TwoColourTurn.three i <;> rfl, fun i => ?_⟩
    have hb := boxes i
    obtain rfl | rfl | rfl := TwoColourTurn.three i <;> exact hb
  · rintro n C ⟨c, rfl⟩
    obtain h6 | h6 | h6 := TwoColourTurn.three (six n) <;> rw [h6]
    · refine ⟨c, ?_⟩
      have hm : ∀ a, mvS (stuck d (some 0) k m c) 0 a = ⟨-dirVec d, some 0⟩ := fun a =>
        mv_block rfl (j := 1) rfl rfl a
      simp only [turnC, committed (D := stuck d (some 0) k m c) (i := 0) (Option.some_ne_none _), hm]
      simp only [stuck, up0]
      rfl
    · refine ⟨c, ?_⟩
      obtain ⟨m1, m2⟩ := mid_still (P := P) (d := d) (t := some 0) (c0 := k) (m := m) (c2 := c) (trio β τ φ 1)
      simp only [turnC, m1, m2, Function.update_eq_self]
    · refine ⟨(frontSees P d φ (some 0) k m).1.getD c, ?_⟩
      simp only [turnC, front_eq, front_mv no]
      simp only [stuck, up2]
      rfl

/-- **One target of the front end after the push**, in all its frames: with the hole there, the survivors are the same.
`P` is a walker that solves every admitted world, with any number of colours. -/
theorem twoColourTurnStay_target (hW : Walks P) {d β τ φ φ' : ZMod 6} {k m c2 : Fin (P.extra + 1)}
    (h : Stuck P d β τ φ (some 0) k m c2) (h' : Stuck P d β τ φ' (some 0) k m c2) {z z' : Node}
    (hz : (frontSees P d φ (some 0) k m).2 = .toward z) (hz' : (frontSees P d φ' (some 0) k m).2 = .toward z')
    (z0 : z ≠ 0) (z0' : z' ≠ 0) : z' = z := by
  have run : ∀ φ, Stuck P d β τ φ (some 0) k m c2 → ∀ z, (frontSees P d φ (some 0) k m).2 = .toward z → z ≠ 0 →
      (⟨wide 0, z, line d⟩ : World).Admitted ∧ ∃ c, Run P d z β τ φ ⟨parted d 0 z k m c true false, fun _ => none⟩ := by
    intro φ h z hz z0
    obtain ⟨f, hf⟩ := front_next hz
    obtain ⟨n0, n2, -, -⟩ := front_nodes d f (hf ▸ z0)
    have bz : Fresh.Box 2 z := by rw [hf]; exact (line_box d 2).add f
    rw [← hf] at n0 n2
    have lz : ∀ i, line d i ≠ z := fun i => by
      obtain rfl | rfl | rfl := TwoColourTurn.three i
      · exact n0.symm
      · exact z0.symm
      · exact n2.symm
    have s := push_run h hz z0 (bz.mono (by norm_num)) lz
    simp only [ne_eq, not_true_eq_false, decide_false] at s
    exact ⟨row_admitted (bz.mono (by norm_num)) lz, _, s⟩
  obtain ⟨a, c, s⟩ := run φ h z hz z0
  obtain ⟨a', c', s'⟩ := run φ' h' z' hz' z0'
  refine twoColourTurnHop_same P hW hS a a' (trio_ok _ _ _) (trio_ok _ _ _) s s' (k := 2) rfl (fun _ => rfl)
    fun i hi => ?_
  obtain rfl | rfl | rfl := TwoColourTurn.three i
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact absurd rfl hi

/-- **The push, straight on.** The back end pushes and then has colour `u`; the front end, in the frame opposite to it, goes
straight on to `dirVec d + dirVec d` on seeing it expanded. Then the front end does not have colour `u` afterwards, if the
middle particle turns off the row on seeing two ends of colour `u`. Every number of colours. -/
theorem twoColourTurnStay_straight (hW : Walks P) {d β τ φ : ZMod 6} (op : β = φ + 3) {u m c2 : Fin (P.extra + 1)}
    {x : Node} (hd : (midSees P d τ u).2 = .toward x) (x1 : x ≠ -dirVec d) (x2 : x ≠ dirVec d)
    (h : Stuck P d β τ φ (some 0) u m c2) (hz : (frontSees P d φ (some 0) u m).2 = .toward (dirVec d + dirVec d)) :
    (frontSees P d φ (some 0) u m).1.getD c2 ≠ u := by
  intro hc
  obtain ⟨e, he⟩ : ∃ e, x = dirVec e := by
    obtain ⟨e, he⟩ := toward_next hd
    exact ⟨e, he.trans (zero_add _)⟩
  obtain ⟨n0, n2, n1, nz, -⟩ := side_nodes d e (he ▸ x1) (he ▸ x2)
  have bx : Fresh.Box 2 (dirVec d + x) := by rw [he]; exact (line_box d 2).add e
  rw [← he] at n0 n1 n2 nz
  have s := push_run h hz (on_nodes d).1 (b := dirVec d + x) (bx.mono (by norm_num)) fun i => by
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact n1.symm
    · exact n0.symm
    · exact n2.symm
  rw [hc, decide_eq_true nz.symm] at s
  exact twoColourTurnStay_row P hS hW op hd x1 x2 s

/-- **The front end takes `u` on seeing `u`.** Two colours, the middle particle keeps the start colour, the back end, in the
frame `β`, stays and takes `u` on seeing the start colour, and the front end, in the frame `φ`, does not go to a free node on
seeing `u`. Then it takes `u`. Otherwise let the back end look first: from then on the front end sees `u` only and has the
start colour after each look, and nobody ever leaves. In `twoColourTurnLeave_open` this was one of two possibilities. -/
theorem twoColourTurnStay_takes (h2 : P.colours = 2) {d τ : ZMod 6} {u : Fin (P.extra + 1)} (sp : Split P d τ u 0)
    (hu : u ≠ 0) {β φ : ZMod 6} (hb0 : (backSees P d β 0 0).2 = .stay) (hbu : (backSees P d β 0 0).1.getD 0 = u)
    (hl : ∀ y, (frontSees P d φ none u 0).2 = .toward y → y = 0) : (frontSees P d φ none u 0).1.getD 0 = u := by
  by_contra hc
  have h0 : (frontSees P d φ none u 0).1.getD 0 = 0 := by
    by_contra h0
    exact hc (two_colours h2 h0 hu)
  have st := (Stuck.start sp.push.1 sp.push.2 β φ).back (t := none) hb0
  rw [hbu] at st
  have again : (backSees P d β 0 0).1.getD u = u := by
    cases hq : (backSees P d β 0 0).1 with
    | none => rfl
    | some v => rw [hq] at hbu; exact hbu
  refine twoColourTurnInPlace_closed P hS st (S := fun a e => a = u ∧ e = 0) ⟨rfl, rfl⟩ (fun a e he => ?_) fun a e he => ?_
  · obtain ⟨rfl, rfl⟩ := he
    exact ⟨hb0, again, rfl⟩
  · obtain ⟨rfl, rfl⟩ := he
    exact ⟨hl, rfl, h0⟩

/-- **The back end that pushes on seeing `u`: what is left.** Two colours; `P` is a walker that solves every admitted world;
the middle particle, in the frame `τ`, pushes and keeps the start colour (`Split P d τ u 0`), and it turns off the row on
seeing two ends of colour `u`; the back end stays and takes `u` on seeing the start colour, and the front end does not go to
a free node on seeing `u`, both in every frame. If the back end pushes in the frame `β` on seeing `u`, let `k` be its colour
afterwards. Then (1) `k = u` if `β = τ + 3`; (2) there is one free node `z` to which the front end goes, in every frame, on
seeing the pushing back end; (3) if `k = u` and `z` is straight on, the front end in the frame `β + 3` has the start colour
afterwards. Not excluded: a push with `β ≠ τ + 3` that leaves the back end with the start colour, for either colour of the
front end; and, if `k = u`, colour `u` of a front end straight on in a frame other than `β + 3`. -/
theorem twoColourTurnStay_push (hW : Walks P) (h2 : P.colours = 2) {d τ : ZMod 6} {u : Fin (P.extra + 1)}
    (sp : Split P d τ u 0) (hu : u ≠ 0) {x : Node} (hd : (midSees P d τ u).2 = .toward x) (x1 : x ≠ -dirVec d)
    (x2 : x ≠ dirVec d) (hb : ∀ β, (backSees P d β 0 0).2 = .stay ∧ (backSees P d β 0 0).1.getD 0 = u)
    (hl : ∀ φ y, (frontSees P d φ none u 0).2 = .toward y → y = 0) {β : ZMod 6}
    (hp : (backSees P d β 0 u).2 = .toward 0) :
    (β = τ + 3 → (backSees P d β 0 u).1.getD u = u) ∧
      ∃ z, z ≠ 0 ∧ (∀ φ, (frontSees P d φ (some 0) ((backSees P d β 0 u).1.getD u) 0).2 = .toward z) ∧
        ((backSees P d β 0 u).1.getD u = u → z = dirVec d + dirVec d →
          (frontSees P d (β + 3) (some 0) u 0).1.getD u = 0) := by
  have st : ∀ φ, Stuck P d β τ φ (some 0) ((backSees P d β 0 u).1.getD u) 0 u := fun φ => by
    have s := (Stuck.start sp.push.1 sp.push.2 β φ).back (t := none) (hb β).1
    rw [(hb β).2] at s
    have s := s.front (hl φ)
    rw [twoColourTurnStay_takes P hS h2 sp hu (hb β).1 (hb β).2 (hl φ)] at s
    exact s.back (t := some 0) hp
  obtain ⟨z, z0, hz⟩ := twoColourTurnStay_forced P hS (st 0)
  have all : ∀ φ, (frontSees P d φ (some 0) ((backSees P d β 0 u).1.getD u) 0).2 = .toward z := fun φ => by
    obtain ⟨z', z0', hz'⟩ := twoColourTurnStay_forced P hS (st φ)
    rw [hz', twoColourTurnStay_target P hS hW (st 0) (st φ) hz hz' z0 z0']
  refine ⟨?_, z, z0, all, fun hk hz2 => ?_⟩
  · rintro rfl
    by_contra hk
    have k0 : (backSees P d (τ + 3) 0 u).1.getD u = 0 := by
      by_contra k0
      exact hk (two_colours h2 k0 hu)
    rw [k0] at st all
    exact z0 (twoColourTurnPush_front P hW hS (Or.inr rfl) (st 0) (all 0))
  · rw [hk] at st all
    subst hz2
    by_contra hc
    have op : β = β + 3 + 3 := by
      rw [add_assoc, show (3 : ZMod 6) + 3 = 0 from by decide, add_zero]
    exact twoColourTurnStay_straight P hS hW op hd x1 x2 (st _) (all _) (two_colours h2 hc hu)

/-! ## The back end hops -/

/-- **The back end does not come home from a hop.** Two colours, the middle particle keeps the start colour, the back end
stays and takes `u` on seeing the start colour, and the front end does not go to a free node on seeing `u`. If the back end
goes to a free node `y` on seeing `u`, any of the five, then on `y` it does not go back to its start node while the front
end still has colour `u`. Otherwise it goes to and fro, the front end looks only when it is at home, and nobody ever visits
another node. No condition on the direction of its walk, nor on the answers of the front end to the hop. -/
theorem twoColourTurnStay_home (h2 : P.colours = 2) {d τ : ZMod 6} {u : Fin (P.extra + 1)} (sp : Split P d τ u 0)
    (hu : u ≠ 0) {β φ : ZMod 6} (hb0 : (backSees P d β 0 0).2 = .stay) (hbu : (backSees P d β 0 0).1.getD 0 = u)
    (hl : ∀ y, (frontSees P d φ none u 0).2 = .toward y → y = 0) {y : Node} (hy : (backSees P d β 0 u).2 = .toward y)
    (y0 : y ≠ 0) : (hopSees P d β y 0 u).2 ≠ .toward (-dirVec d) := by
  intro hh
  have st := (Stuck.start sp.push.1 sp.push.2 β φ).back (t := none) hb0
  rw [hbu] at st
  have st := st.front hl
  rw [twoColourTurnStay_takes P hS h2 sp hu hb0 hbu hl] at st
  have no : ∀ a y, (frontSees P d φ none a 0).2 = .toward y → y = 0 := fun a => by
    by_cases a0 : a = 0
    · subst a0; exact (sp.kept hu).1 φ
    · obtain rfl := two_colours h2 a0 hu; exact hl
  obtain ⟨g, hg⟩ := back_next hy
  obtain ⟨g1, g2⟩ := back_nodes d g
  rw [← hg] at g1 g2
  have ly : ∀ i, line d i ≠ y := fun i => by
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact g1.symm
    · exact y0.symm
    · exact g2.symm
  have b4 : Fresh.Box 4 y := by rw [hg]; exact ((line_box d 0).add g).mono (by norm_num)
  have boxes : ∀ i, Fresh.Box 4 (line d i) := fun i => (line_box d i).mono (by norm_num)
  have uc : ∀ c : Fin (P.extra + 1), c = 0 ∨ c = u := fun c => by
    by_cases c0 : c = 0
    · exact Or.inl c0
    · exact Or.inr (two_colours h2 c0 hu)
  refine twoColourTurnBack_never P hS (Inv := fun n C => ∃ k c,
      (n % 6 = 0 ∨ n % 6 = 4 ∨ n % 6 = 5) ∧ C = stuck d none k 0 c ∨
      (n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3) ∧ c = 0 ∧ C = stuck d none k 0 c ∨
      n % 6 = 1 ∧ c = u ∧ C = stuck d (some y) k 0 c ∨ n % 6 = 2 ∧ c = u ∧ C = away d y k 0 c true ∨
      n % 6 = 3 ∧ c = u ∧ C = ret d y k 0 c)
    ⟨u, u, Or.inl ⟨Or.inl rfl, rfl⟩⟩ (fun b hb => st b (far_hole hb).1 fun i => (far_hole hb).2 _ (boxes i)) ?_ ?_
  · rintro n C ⟨k, c, ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩
    all_goals
      refine ⟨fun i => by obtain rfl | rfl | rfl := TwoColourTurn.three i <;> rfl, fun i => ?_⟩
      obtain rfl | rfl | rfl := TwoColourTurn.three i
      · first | exact b4 | exact boxes 0
      · exact boxes 1
      · exact boxes 2
  · have six0 : ∀ n, n % 6 ≠ 4 → n % 6 ≠ 5 → six n = 0 := fun n h4 h5 => by simp [six, h4, h5]
    rintro n C ⟨k, c, ⟨hn, rfl⟩ | ⟨hn, rfl, rfl⟩ | ⟨hn, rfl, rfl⟩ | ⟨hn, rfl, rfl⟩ | ⟨hn, rfl, rfl⟩⟩
    · rcases hn with h0 | h4 | h5
      · rw [six0 n (by omega) (by omega)]
        rcases uc c with rfl | rfl
        · exact ⟨_, 0, Or.inr (Or.inl ⟨by omega, rfl, back_turn hb0⟩)⟩
        · exact ⟨_, c, Or.inr (Or.inr (Or.inl ⟨by omega, rfl, home_turn hy⟩))⟩
      · rw [show six n = 2 by simp [six, h4]]
        exact ⟨k, _, Or.inl ⟨by omega, front_turn (no k)⟩⟩
      · rw [show six n = 1 by simp [six, h5]]
        exact ⟨k, c, Or.inl ⟨by omega, TwoColourTurnInPlace.mid_turn⟩⟩
    · rw [six0 n (by omega) (by omega)]
      rcases hn with h1 | h1 | h1
      · exact ⟨_, 0, Or.inr (Or.inl ⟨by omega, rfl, back_turn hb0⟩)⟩
      · exact ⟨_, 0, Or.inr (Or.inl ⟨by omega, rfl, back_turn hb0⟩)⟩
      · exact ⟨_, 0, Or.inl ⟨by omega, back_turn hb0⟩⟩
    · rw [six0 n (by omega) (by omega)]
      exact ⟨k, c, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl, enter_turn ly⟩)))⟩
    · rw [six0 n (by omega) (by omega)]
      exact ⟨_, c, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl, back_home hh g2 y0⟩)))⟩
    · rw [six0 n (by omega) (by omega)]
      exact ⟨k, c, Or.inl ⟨by omega, back_home_turn ly⟩⟩

/-- **The back end that hops on seeing `u`: what is left.** As in `twoColourTurnStay_home`; `P` is a walker. Let the back end
go to the free node `y` on seeing `u`, any of the five, and let `k` be its colour after its next look, on `y`, while the
front end has colour `u`. Then one of two cases holds. It stays on `y`, and the front end, on seeing it there with colour
`k`, goes to a free node or takes the start colour. Or it pushes toward `0`, and the front end goes to a free node on seeing
it expanded. -/
theorem twoColourTurnStay_hop (hW : Walks P) (h2 : P.colours = 2) {d τ : ZMod 6} {u : Fin (P.extra + 1)}
    (sp : Split P d τ u 0) (hu : u ≠ 0) {β φ : ZMod 6} (hb0 : (backSees P d β 0 0).2 = .stay)
    (hbu : (backSees P d β 0 0).1.getD 0 = u) (hl : ∀ y, (frontSees P d φ none u 0).2 = .toward y → y = 0) {y : Node}
    (hy : (backSees P d β 0 u).2 = .toward y) (y0 : y ≠ 0) :
    ((hopSees P d β y 0 u).2 = .stay ∧
        ((∃ z, z ≠ 0 ∧ (holdSees P d φ y none ((hopSees P d β y 0 u).1.getD ((backSees P d β 0 u).1.getD u)) 0).2 =
          .toward z) ∨
          (holdSees P d φ y none ((hopSees P d β y 0 u).1.getD ((backSees P d β 0 u).1.getD u)) 0).1.getD u = 0)) ∨
      ((hopSees P d β y 0 u).2 = .toward 0 ∧ ∃ z, z ≠ 0 ∧
        (holdSees P d φ y (some 0) ((hopSees P d β y 0 u).1.getD ((backSees P d β 0 u).1.getD u)) 0).2 = .toward z) := by
  have home := twoColourTurnStay_home P hS h2 sp hu hb0 hbu hl hy y0
  have st := (Stuck.start sp.push.1 sp.push.2 β φ).back (t := none) hb0
  rw [hbu] at st
  have st := st.front hl
  rw [twoColourTurnStay_takes P hS h2 sp hu hb0 hbu hl] at st
  obtain ⟨g, hg⟩ := back_next hy
  obtain ⟨g1, g2⟩ := back_nodes d g
  have gn := hop_nodes d g (hg ▸ y0)
  rw [← hg] at g1 g2 gn
  have b4 : Fresh.Box 4 y := by rw [hg]; exact ((line_box d 0).add g).mono (by norm_num)
  have boxes : ∀ i, Fresh.Box 4 (line d i) := fun i => (line_box d i).mono (by norm_num)
  generalize hk0 : (backSees P d β 0 u).1.getD u = k0
  have gone : ∀ b, b = ((0, 5) : Node) ∨ b = (1, 5) → Run P d b β τ φ ⟨hold d y none k0 0 u, fun _ => none⟩ := by
    intro b hb
    have s := back_goes st hy y0 (far_hole hb).1 fun i => (far_hole hb).2 _ (boxes i)
    rw [decide_eq_true ((far_hole hb).2 _ b4), hk0] at s
    exact s
  generalize hk : (hopSees P d β y 0 u).1.getD k0 = k
  have alive : ∀ t k c, (∀ i, (hold d y t k (0 : Fin (P.extra + 1)) c).alive i = true) ∧
      ∀ i, Fresh.Box 4 ((hold d y t k (0 : Fin (P.extra + 1)) c).shape i).head := fun t k c => by
    refine ⟨fun i => by obtain rfl | rfl | rfl := TwoColourTurn.three i <;> rfl, fun i => ?_⟩
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact b4
    · exact boxes 1
    · exact boxes 2
  have next : ∀ b, b = ((0, 5) : Node) ∨ b = (1, 5) → ∀ t, mvS (hold d y none k0 0 u) 0 (hopSees P d β y 0 u).2 = ⟨y, t⟩ →
      Run P d b β τ φ ⟨hold d y t k 0 u, fun _ => none⟩ := fun b hb t ht => by
    have s := shy_turn (gone b hb) (i := 0) (fun h => h) rfl hop_eq ht ((gone b hb).clear 0)
    simp only [hold, up0, decide_eq_true ((far_hole hb).2 _ b4)] at s
    rw [← hk]
    exact s
  cases hd : (hopSees P d β y 0 u).2 with
  | stay =>
    refine Or.inl ⟨rfl, ?_⟩
    by_contra hcon
    obtain ⟨hz, hc⟩ := not_or.1 hcon
    have no : ∀ z, (holdSees P d φ y none k 0).2 = .toward z → z = 0 := fun z h => by
      by_contra z0
      exact hz ⟨z, z0, h⟩
    refine twoColourTurnBack_never P hS (Inv := fun _ C => C = hold d y none k 0 u) rfl
      (fun b hb => next b hb none (by rw [hd]; exact mv_stay rfl)) ?_ ?_
    · rintro n C rfl
      exact alive _ _ _
    · rintro n C rfl
      obtain h6 | h6 | h6 := TwoColourTurn.three (six n) <;> rw [h6]
      · rw [hold_rest hd, ← hk, getD_twice]
      · exact hold_mid
      · rw [hold_front no, two_colours h2 hc hu]
  | toward x =>
    obtain ⟨e, he⟩ : ∃ e, x = y + dirVec e := toward_next hd
    obtain rfl : x = 0 := by
      rcases twoColourTurnPush_second P hW hS st hy y0 (z := x) (by rw [hk0]; exact (congrArg Prod.snd (hop_eq (τ := τ) (φ := φ))).trans hd)
        with h | ⟨i, hi⟩
      · exact absurd (he.symm.trans h) (gn e).2
      · obtain rfl | rfl | rfl := TwoColourTurn.three i
        · exact absurd (hd.trans (congrArg _ hi.symm)) home
        · exact hi.symm
        · exact absurd (he.symm.trans hi.symm) (gn e).1
    refine Or.inr ⟨rfl, ?_⟩
    by_contra hz
    have no : ∀ z, (holdSees P d φ y (some 0) k 0).2 = .toward z → z = 0 := fun z h => by
      by_contra z0
      exact hz ⟨z, z0, h⟩
    refine twoColourTurnBack_never P hS (Inv := fun _ C => ∃ c, C = hold d y (some 0) k 0 c) ⟨u, rfl⟩
      (fun b hb => next b hb (some 0) (hop_mv hd g2 y0)) ?_ ?_
    · rintro n C ⟨c, rfl⟩
      exact alive _ _ _
    · rintro n C ⟨c, rfl⟩
      obtain h6 | h6 | h6 := TwoColourTurn.three (six n) <;> rw [h6]
      · exact ⟨c, hold_push⟩
      · exact ⟨c, hold_mid⟩
      · exact ⟨_, hold_front no⟩

/-! ## The front end has left, and the back end stays on the empty place -/

/-- **The front end does not go on alone.** The front end has gone to `z`, out of sight of the back end, and the middle
particle has followed onto `dirVec d`. If the front end then goes to a node, it is `dirVec d`: with the hole on another node,
or on `z`, the survivors would be the same. `P` is a walker that solves every admitted world; every number of colours, every
frame, whatever the back end does on seeing the empty place. -/
theorem twoColourTurnStay_front (hW : Walks P) {d β τ φ : ZMod 6} {c0 m c2 : Fin (P.extra + 1)}
    (h : Stuck P d β τ φ none c0 m c2) {z : Node} (hz : (frontSees P d φ none c0 m).2 = .toward z) (z0 : z ≠ 0)
    (hn : ¬ Near (-dirVec d) z) {w : Node}
    (hw : (decision P (wide 0) (parted d (-dirVec d) z c0 m ((frontSees P d φ none c0 m).1.getD c2) true true) 2
      ⟨φ, false⟩).2 = .toward w) : w = dirVec d := by
  by_contra w2
  obtain ⟨bz, lz⟩ := front_free hz z0
  obtain ⟨f, hf⟩ := front_next hz
  obtain ⟨g, hg⟩ : ∃ g, w = z + dirVec g := toward_next hw
  obtain ⟨w0, w1⟩ : w ≠ 0 ∧ w ≠ -dirVec d := by
    have := next_nodes d f g (hf ▸ hn)
    rw [← hf, ← hg] at this
    exact this w2
  have wz : z ≠ w := fun h => Fresh.dirVec_ne g (by simpa using hg.symm.trans h.symm)
  have bw : Fresh.Box 3 w := by rw [hg]; exact bz.add g
  have lw : ∀ i, line d i ≠ w := fun i => by
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact w1.symm
    · exact w0.symm
    · exact Ne.symm w2
  have r1 := gap_middle (lz 2).symm (lz 2) (gap_run h hz z0 (bz.mono (by norm_num)) lz)
  have r2 := gap_middle (lz 2).symm (lw 2) (gap_run h hz z0 (bw.mono (by norm_num)) lw)
  simp only [ne_eq, not_true_eq_false, decide_false] at r1
  rw [decide_eq_true wz] at r2
  obtain ⟨e, he⟩ : ∃ e, decision P (wide 0) (parted d (-dirVec d) z c0 m ((frontSees P d φ none c0 m).1.getD c2) true
      true) 2 (trio β τ φ 2) = (e, .toward w) := ⟨_, Prod.ext rfl hw⟩
  have s1 := shy_turn r2 (i := 2) (fun h => h) rfl he (T := ⟨z, some w⟩) (by
    refine mv_go rfl ⟨g, hg⟩ (fun j _ h => ?_) fun j _ h => ?_ <;>
      obtain rfl | rfl | rfl := TwoColourTurn.three j <;> exact nomatch h.2) (r2.clear 2)
  simp only [parted, up2, decide_eq_true wz] at s1
  have s2 := shy_turn s1 (i := 2) (fun h => h) rfl (committed (Option.some_ne_none _) _) (T := ⟨w, none⟩)
    (mv_in (p := z) rfl (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact w1.symm
      · exact Ne.symm w2
      · exact wz) _) ⟨clear_box (bw.mono (by norm_num)), fun h => h⟩
  simp only [up2, ne_eq, not_true_eq_false, decide_false] at s2
  refine wz (twoColourTurnHop_same P hW hS (row_admitted (bw.mono (by norm_num)) lw)
    (row_admitted (bz.mono (by norm_num)) lz) (trio_ok _ _ _) (trio_ok _ _ _) s2 r1 (k := 2) rfl (fun i => ?_)
    fun i hi => ?_)
  · obtain rfl | rfl | rfl := TwoColourTurn.three i <;> rfl
  · obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact absurd rfl hi

/-- **The back end that stays and then follows: its colour.** The front end goes to `z`, out of sight of the back end. The
back end, in the frame opposite to the middle particle, stays on seeing the empty place and goes to `0` after the middle
particle has entered `dirVec d`. Then it does not have the colour of the middle particle. Every number of colours. -/
theorem twoColourTurnStay_colour (hW : Walks P) {d τ φ : ZMod 6} {c0 m c2 : Fin (P.extra + 1)}
    (h : Stuck P d (τ + 3) τ φ none c0 m c2) {z : Node} (hz : (frontSees P d φ none c0 m).2 = .toward z) (z0 : z ≠ 0)
    (hn : ¬ Near (-dirVec d) z) (hg : (gapSees P d (τ + 3) m).2 = .stay) (hf : (followSees P d (τ + 3) m).2 = .toward 0) :
    (followSees P d (τ + 3) m).1.getD ((gapSees P d (τ + 3) m).1.getD c0) ≠ m := by
  intro hc
  obtain ⟨bz, lz⟩ := front_free hz z0
  obtain ⟨f, hf'⟩ := front_next hz
  have s := follow_run h hz z0 hn hg hf (bz.mono (by norm_num)) lz
  simp only [hc, ne_eq, not_true_eq_false, decide_false] at s
  have e := twoColourTurnAbout_apart P hW hS (row_admitted (bz.mono (by norm_num)) lz) (trio_ok _ _ _) s (i := 1)
    (j := 0) (k := 2) (by decide) (by decide) (by decide) (Or.inr rfl) rfl rfl rfl (p := dirVec d) (q := 0) rfl rfl rfl
    rfl rfl
  change z + z = dirVec d + 0 at e
  rw [hf'] at e
  exact mid_nodes d f e

/-- **The back end that stays and then follows, straight on.** The front end goes to `dirVec d + dirVec d` (`h = 0`) and has
colour `u` afterwards. Then the back end, in the frame opposite to it, does not stay on the empty place and follow to `0`
with colour `u`, if the middle particle turns off the row on seeing two ends of colour `u`. Every number of colours. -/
theorem twoColourTurnStay_follow (hW : Walks P) {d β τ φ : ZMod 6} (op : β = φ + 3) {u c0 m c2 : Fin (P.extra + 1)}
    {x : Node} (hd : (midSees P d τ u).2 = .toward x) (x1 : x ≠ -dirVec d) (x2 : x ≠ dirVec d)
    (h : Stuck P d β τ φ none c0 m c2) (hz : (frontSees P d φ none c0 m).2 = .toward (dirVec d + dirVec d))
    (hc : (frontSees P d φ none c0 m).1.getD c2 = u) (hg : (gapSees P d β m).2 = .stay)
    (hf : (followSees P d β m).2 = .toward 0) :
    (followSees P d β m).1.getD ((gapSees P d β m).1.getD c0) ≠ u := by
  intro hk
  obtain ⟨e, he⟩ : ∃ e, x = dirVec e := by
    obtain ⟨e, he⟩ := toward_next hd
    exact ⟨e, he.trans (zero_add _)⟩
  obtain ⟨n0, n2, n1, nz, -⟩ := side_nodes d e (he ▸ x1) (he ▸ x2)
  have bx : Fresh.Box 2 (dirVec d + x) := by rw [he]; exact (line_box d 2).add e
  rw [← he] at n0 n1 n2 nz
  have o1 : ¬ Near (-dirVec d) (dirVec d + dirVec d) := by simpa using (out_nodes d 0 (Or.inl rfl)).1
  have s := follow_run h hz (on_nodes d).1 o1 hg hf (b := dirVec d + x) (bx.mono (by norm_num)) fun i => by
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact n1.symm
    · exact n0.symm
    · exact n2.symm
  rw [hc, hk, decide_eq_true nz.symm] at s
  exact twoColourTurnStay_row P hS hW op hd x1 x2 s

/-- **The front end goes on seeing `u`, and the back end stays on the empty place: what is left.** Two colours; a particle
that sees nobody walks along `δ`; `P` solves every admitted world; the middle particle, in the frame `τ`, pushes and keeps the
start colour (`Split P d τ u 0`), and it turns off the row on seeing two ends of colour `u`; the back end, in every frame,
stays and takes `u` on seeing the start colour; the front end, in the frame `φ`, goes to `z = dirVec d + dirVec (d + h)`,
`h = 0, 1, 5`, on seeing `u`, and has colour `c` afterwards. The back end is at home with colour `u`.
(1) After the middle particle has followed onto `dirVec d`, it goes to `0`, pushes the front end, or stays.
(2) The front end then goes nowhere but to `dirVec d`.
(3) If the back end in the frame `τ + 3` stays on the empty place and then follows to `0`, it has colour `u` there.
(4) If `h = 0` and the back end does this in the frame `φ + 3`, and has colour `u` on `0`, then `c = 0`. -/
theorem twoColourTurnStay_left (h2 : P.colours = 2) {δ : ZMod 6} (hδ : (P.rule (seesNobody _)).2 = .expand δ)
    {d τ : ZMod 6} {u : Fin (P.extra + 1)} (sp : Split P d τ u 0) (hu : u ≠ 0) {x : Node}
    (hd : (midSees P d τ u).2 = .toward x) (x1 : x ≠ -dirVec d) (x2 : x ≠ dirVec d)
    (hb : ∀ β, (backSees P d β 0 0).2 = .stay ∧ (backSees P d β 0 0).1.getD 0 = u) {φ h : ZMod 6}
    (hh : h = 0 ∨ h = 1 ∨ h = 5) (hz : (frontSees P d φ none u 0).2 = .toward (dirVec d + dirVec (d + h))) :
    (∀ y, (twoColourTurnNear_middleSees P d τ (dirVec d + dirVec (d + h)) u 0
        ((frontSees P d φ none u 0).1.getD 0)).2 = .toward y → y = 0 ∨ y = dirVec d + dirVec (d + h)) ∧
      (∀ y, (decision P (wide 0) (parted d (-dirVec d) (dirVec d + dirVec (d + h)) u 0
        ((frontSees P d φ none u 0).1.getD 0) true true) 2 ⟨φ, false⟩).2 = .toward y → y = dirVec d) ∧
      ((gapSees P d (τ + 3) 0).2 = .stay → (followSees P d (τ + 3) 0).2 = .toward 0 →
        (followSees P d (τ + 3) 0).1.getD ((gapSees P d (τ + 3) 0).1.getD u) = u) ∧
      (h = 0 → (gapSees P d (φ + 3) 0).2 = .stay → (followSees P d (φ + 3) 0).2 = .toward 0 →
        (followSees P d (φ + 3) 0).1.getD ((gapSees P d (φ + 3) 0).1.getD u) = u →
          (frontSees P d φ none u 0).1.getD 0 = 0) := by
  have st : ∀ β, Stuck P d β τ φ none u 0 0 := fun β => by
    have s := (Stuck.start sp.push.1 sp.push.2 β φ).back (t := none) (hb β).1
    rwa [(hb β).2] at s
  have hW : Walks P := ⟨δ, hδ⟩
  obtain ⟨o1, z0, -⟩ := out_nodes d h hh
  refine ⟨fun y hy => twoColourTurnNear_middle P hS hδ hh (st φ) hz hy,
    fun y hy => twoColourTurnStay_front P hS hW (st φ) hz z0 o1 hy, fun hg hf => ?_, ?_⟩
  · exact two_colours h2 (twoColourTurnStay_colour P hS hW (st _) hz z0 o1 hg hf) hu
  · rintro rfl hg hf hk
    by_contra hc
    rw [add_zero] at hz
    exact twoColourTurnStay_follow P hS hW rfl hd x1 x2 (st _) hz (two_colours h2 hc hu) hg hf hk

/-- **Both cases from the first turn of the middle particle.** If some middle particle, in the frame `ρ`, turns off the row on
seeing two ends of colour `u`, then the frame `τ` of `twoColourTurnPush_split` has the property `hd` of the theorems above. -/
theorem twoColourTurnStay_split (hW : Walks P) (h2 : P.colours = 2) {d ρ : ZMod 6} {u : Fin (P.extra + 1)} {x : Node}
    (hd : (midSees P d ρ u).2 = .toward x) (x1 : x ≠ -dirVec d) (x2 : x ≠ dirVec d) :
    ∃ τ, (τ = ρ ∨ τ = ρ + 3) ∧ (∃ x', (midSees P d τ u).2 = .toward x' ∧ x' ≠ -dirVec d ∧ x' ≠ dirVec d) ∧
      ∃ m, (m = 0 ∨ m = u) ∧ Split P d τ u m := by
  obtain ⟨τ, hτ, hm⟩ := twoColourTurnPush_split P h2 hW hS hd x1 x2
  exact ⟨τ, hτ, turns_both hd x1 x2 hτ, hm⟩

end Stay

end MobilityMatters.Survey.BlackHoleSearchAmoebots
