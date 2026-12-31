module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourTurnHop

@[expose] public section

/-!
# Two colours and the exact goal: what the ends do after the middle particle has pushed

Hub task #7443 (continues #7436). Model: `ParticleModel.lean`, unchanged, with its declared restrictions
(three particles, no Δ start, "exact" means that every survivor names the black hole), and rotations fixed
for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages.
`Walks P` (`TwoColourExact.lean`): a particle that sees nobody and no boundary expands. A *push*: a particle
expands toward a node on which a living particle stands. "Solver" below: `P` solves every admitted world.
`Stuck P d β τ φ t c0 m c2`: some run from the straight start along `d`, in which nobody has left the start nodes,
leads to this: the middle particle (frame `τ`, colour `m`) is expanded toward the *front end* (frame `φ`, colour `c2`,
on `dirVec d`); the *back end* (frame `β`, colour `c0`, on `-dirVec d`) is contracted (`t = none`) or expanded toward
`t`. `backSees`, `frontSees`: what the ends decide there. The middle particle has no say until the front end leaves.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for walkers | `twoColourExact_left_walk` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; not treated here |
| not in the source: the front end does not go to a free node while the back end has the colour of the middle particle | `twoColourTurnPush_front` | PROVED (CONDITIONAL: `Walks P`; solver; `Stuck` with `β = τ + 3`, `c0 = m`, and `t = none` or `t = some 0`). Every frame of the front end, every number of colours |
| not in the source: if the front end goes to a free node, the back end, seeing the same configuration, does not end with the colour of the middle particle | `twoColourTurnPush_meet` | PROVED (CONDITIONAL: `Walks P`; solver; `Stuck` with `β = τ + 3`, `t = none`). Every number of colours |
| not in the source: the back end does not push and end with the colour of the middle particle | `twoColourTurnPush_back` | PROVED (CONDITIONAL: `Walks P`; solver; `Stuck` with `β = τ + 3`, `t = none`). Every number of colours |
| not in the source: in no frames are both ends idle | `twoColourTurnPush_acts` | PROVED (CONDITIONAL: solver; `Stuck` with `t = none`). Every number of colours; `P` need not be a walker |
| not in the source: the free node to which the back end goes is the same in all its frames | `twoColourTurnPush_target` | PROVED (CONDITIONAL: `Walks P`; solver; `Stuck` with `t = none` for both frames, with the same `τ`, `φ`, `m`, `c2`) |
| not in the source: the same for the front end | `twoColourTurnPush_target_front` | PROVED (CONDITIONAL: `Walks P`; solver; `Stuck` with `t = none` for both frames, with the same `β`, `τ`, `c0`, `m`) |
| not in the source: after its hop the back end does not go on to a second new node | `twoColourTurnPush_second` | PROVED (CONDITIONAL: `Walks P`; solver; `Stuck` with `t = none`; the other two have not moved since) |
| not in the source: item (1) of the task, what is left of the push split | `twoColourTurnPush_split` | PROVED (CONDITIONAL: `Walks P`; solver; `P.colours = 2`; the middle particle in the frame `ρ` goes to a free node when it sees contracted ends of colour `u` on the row) |
| not in the source: item (1), the push split is impossible | - | NOT PROVED and not refuted. Excluded: the front end leaves although the middle particle has kept the start colour (`TwoColourTurnPush.Split.kept`) |
| not in the source: item (2) of the task, case (b), structure `Pushed`, is impossible | - | NOT PROVED and not refuted; not treated here |
| not in the source: item (3) of the task, the ends are not next to the middle particle | - | NOT PROVED and not refuted; not treated here |

**No survey row is proved here**: `obligation_lb_DiLuna2026Proximity_exact_1` needs `thm4`. No walker that
solves every admitted world is known; if there is none, the theorems with this hypothesis are vacuous, as
Theorem 4 would have it.

## The argument

*Equal colours* (`gone`). The front end goes to a free node `y`, and the hole is there. The middle particle then enters
`dirVec d`, and the back end finishes its own move, if it has begun one. If these two survivors have the same colour and
opposite frames, the hole is their midpoint (`twoColourTurnAbout_apart`). But `y` is not the midpoint, wherever the back
end is (`front_nodes`). In `_meet` the front end looks first, and its decision is pending while the back end acts.

*The back end pushes with the colour of the middle particle.* Then the front end does not go to a free node, and its own
push fails because the edge is taken. It does not know its own colour, so it recolours at most once. Then nothing
changes any more, against `twoColourTurnHome_frozen`.

*One target.* The hole is on the node of the hop. The survivors do not depend on the frame of the dead particle, so the
node does not either (`twoColourTurnHop_same`). `_second` compares the hole on the first and on the second new node.

*What is left.* If the middle particle has kept the start colour, the front end takes `u` in every frame, or the back
end acts in every frame. If the middle particle has taken `u`, the front end can go to a free node, but then the back
end in the frame `τ + 3` keeps the start colour.

## The search (a guide, not a proof)

`fr.cpp` of #7421 with the decisions fixed by `g.py`, `g2.py` and `g3.py` (ownscratch/lane7/7443), about 17
CPU-minutes, straight starts in all frames. The front end leaves and the middle particle has kept the start colour:
contradictory at once for all five nodes and both directions of the push, with cores of 5 clauses; `_front` is read off
from them. All other cases (which end acts, its node, the colour of the middle particle): no contradiction in 10 to 20
seconds each. A few of them ended with a table that passes the bounded check (5000 configurations for each start);
this does not make it a solver.

Import closure: 55 files (budget 64).
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourPush
open TwoColourFollow TwoColourTurnAbout TwoColourTurnFrames TwoColourTurnHome TwoColourTurnHop

namespace TwoColourTurnPush

/-! ## The nodes -/

/-- The nodes that the front end can enter: none of them is a neighbour of the back end, and none is the midpoint of
`dirVec d` and a node on which the back end can then stand. -/
theorem front_nodes : ∀ d f : ZMod 6, dirVec d + dirVec f ≠ 0 →
    dirVec d + dirVec f ≠ -dirVec d ∧ dirVec d + dirVec f ≠ dirVec d ∧
    dirVec d + dirVec f + (dirVec d + dirVec f) ≠ dirVec d + -dirVec d ∧
    ∀ g, dirVec d + dirVec f + (dirVec d + dirVec f) ≠ dirVec d + (-dirVec d + dirVec g) := by decide +kernel

theorem back_nodes : ∀ d g : ZMod 6, -dirVec d + dirVec g ≠ -dirVec d ∧ -dirVec d + dirVec g ≠ dirVec d := by
  decide +kernel

theorem back_front : ∀ d f g : ZMod 6, dirVec d + dirVec f ≠ 0 →
    dirVec d + dirVec f ≠ -dirVec d + dirVec g := by decide +kernel

theorem up0 {α : Type*} (a b c x : α) : Function.update ![a, b, c] 0 x = ![x, b, c] := by
  funext j; obtain rfl | rfl | rfl := TwoColourTurn.three j <;> rfl

theorem up1 {α : Type*} (a b c x : α) : Function.update ![a, b, c] 1 x = ![a, x, c] := by
  funext j; obtain rfl | rfl | rfl := TwoColourTurn.three j <;> rfl

theorem up2 {α : Type*} (a b c x : α) : Function.update ![a, b, c] 2 x = ![a, b, x] := by
  funext j; obtain rfl | rfl | rfl := TwoColourTurn.three j <;> rfl

theorem no_pending {c : ℕ} : (fun _ => none : Fin 3 → Option (Decided c)) = ![none, none, none] := by
  funext j; obtain rfl | rfl | rfl := TwoColourTurn.three j <;> rfl

/-! ## The configuration after the push -/

/-- The middle particle, of colour `m`, stands on `0` and is expanded toward the *front end* (end 2) on `dirVec d`. The
*back end* (end 0) stands on `-dirVec d`, contracted (`t = none`) or expanded toward `t`. -/
def stuck {c : ℕ} (d : ZMod 6) (t : Option Node) (c0 m c2 : Fin c) : Config c :=
  ⟨![⟨-dirVec d, t⟩, ⟨0, some (dirVec d)⟩, ⟨dirVec d, none⟩], ![c0, m, c2], ![true, true, true]⟩

/-- What the back end decides in the frame `β`, when the front end has colour `c2`. No boundary is in range. It does
not know its own colour, which is taken to be `0`. -/
def backSees (P : Algo) (d β : ZMod 6) (m c2 : Fin (P.extra + 1)) : Decided (P.extra + 1) :=
  decision P Fresh.field (stuck d none 0 m c2) 0 ⟨β, false⟩

/-- What the front end decides in the frame `φ`, when the back end has colour `c0`. -/
def frontSees (P : Algo) (d φ : ZMod 6) (t : Option Node) (c0 m : Fin (P.extra + 1)) : Decided (P.extra + 1) :=
  decision P Fresh.field (stuck d t c0 m 0) 2 ⟨φ, false⟩

/-- The frames of the back end, the middle particle and the front end. -/
def trio (β τ φ : ZMod 6) : Fin 3 → LocalOrientation := ![⟨β, false⟩, ⟨τ, false⟩, ⟨φ, false⟩]

theorem trio_ok (β τ φ : ZMod 6) : CommonChirality (trio β τ φ) := fun i => by
  obtain rfl | rfl | rfl := TwoColourTurn.three i <;> rfl

/-- `s` is reached from the straight start along `d`, with the hole on `b`; no boundary was ever in range. -/
abbrev Run (P : Algo) (d : ZMod 6) (b : Node) (β τ φ : ZMod 6) (s : State (P.extra + 1)) : Prop :=
  Shy P ⟨wide 0, b, line d⟩ (trio β τ φ) (fun _ => False) (fun _ => False) s

/-- **After the push.** Some run from the straight start along `d` leads to `stuck d t c0 m c2`, no decision is
pending, and nobody has left the start nodes: the hole can be on any other node. -/
def Stuck (P : Algo) (d β τ φ : ZMod 6) (t : Option Node) (c0 m c2 : Fin (P.extra + 1)) : Prop :=
  ∀ b, Fresh.Box 5 b → (∀ i, line d i ≠ b) → Run P d b β τ φ ⟨stuck d t c0 m c2, fun _ => none⟩

section Steps
variable {P : Algo} {A : Area} {b : Node} {st : Fin 3 → Node} {o : Fin 3 → LocalOrientation} {J : Fin 3 → Prop}
  {F : Node → Prop} {D : Config (P.extra + 1)} {q : Fin 3 → Option (Decided (P.extra + 1))}

/-- A particle looks, while others may have decisions pending. -/
theorem shy_look (h : Shy P ⟨A, b, st⟩ o J F ⟨D, q⟩) {i : Fin 3} (hi : ¬ J i) (ha : D.alive i = true) (hq : q i = none)
    {a : Decided (P.extra + 1)} (hd : decision P A D i (o i) = a) :
    Shy P ⟨A, b, st⟩ o J F ⟨D, Function.update q i (some a)⟩ := by
  rw [← look_at (b := b) (st := st) ha hq hd]
  refine h.step (fun x _ => ⟨fun he => by cases he; exact hq, nofun⟩) (fun j hj he => hi (by cases he; exact hj))
    fun j => ?_
  rw [kept (by simp)]; exact h.clear j

/-- A particle executes its pending decision. -/
theorem shy_move (h : Shy P ⟨A, b, st⟩ o J F ⟨D, q⟩) {i : Fin 3} (ha : D.alive i = true)
    {a : Decided (P.extra + 1)} (hq : q i = some a) {T : Silbot.Shape} (hT : mvS D i a.2 = T)
    (hc : Clear A T.head ∧ ¬ F T.head) :
    Shy P ⟨A, b, st⟩ o J F ⟨⟨Function.update D.shape i T, Function.update D.colour i (a.1.getD (D.colour i)),
      Function.update D.alive i (decide (T.head ≠ b))⟩, Function.update q i none⟩ := by
  have e := move_at (P := P) (A := A) (b := b) (st := st) (o := o) ha hq hT
  rw [← e]
  refine h.step (fun x _ => ⟨nofun, fun he => by cases he; exact fun h0 => nomatch hq.symm.trans h0⟩) (fun _ _ => nofun)
    fun j => ?_
  rw [e]
  by_cases hj : j = i
  · subst hj; simpa using hc
  · simpa only [Function.update_of_ne hj] using h.clear j

end Steps

section Push
variable {P : Algo} {d β τ φ : ZMod 6} {t : Option Node} {c0 m c2 : Fin (P.extra + 1)} {y b : Node}

theorem back_eq : decision P (wide 0) (stuck d none c0 m c2) 0 (trio β τ φ 0) = backSees P d β m c2 := by
  refine (decision_clear P (home_clear d 0) (field_near (line_box d 0)) _).trans ?_
  exact decision_own P _ _ _ (fun j hj => by
    obtain rfl | rfl | rfl := TwoColourTurn.three j
    · exact absurd rfl hj
    · rfl
    · rfl) _

theorem front_eq : decision P (wide 0) (stuck d t c0 m c2) 2 (trio β τ φ 2) = frontSees P d φ t c0 m := by
  refine (decision_clear P (home_clear d 2) (field_near (line_box d 2)) _).trans ?_
  exact decision_own P _ _ _ (fun j hj => by
    obtain rfl | rfl | rfl := TwoColourTurn.three j
    · rfl
    · rfl
    · exact absurd rfl hj) _

theorem back_next (h : (backSees P d β m c2).2 = .toward y) : ∃ g, y = -dirVec d + dirVec g := toward_next h

theorem front_next (h : (frontSees P d φ t c0 m).2 = .toward y) : ∃ f, y = dirVec d + dirVec f := toward_next h

/-- What the move of the back end does. -/
theorem back_mv (h : (backSees P d β m c2).2 = t.elim .stay .toward) :
    mvS (stuck d none c0 m c2) 0 (backSees P d β m c2).2 = ⟨-dirVec d, t⟩ := by
  rw [h]
  cases t with
  | none => exact mv_stay rfl
  | some x =>
    obtain ⟨g, hg⟩ := back_next h
    have n1 := Fresh.dirVec_ne d
    refine mv_go rfl ⟨g, hg⟩ (fun j _ h => ?_) fun j _ h => ?_ <;>
    obtain rfl | rfl | rfl := TwoColourTurn.three j
    · exact nomatch h.2
    · exact neg_ne_zero.2 n1 h.1.symm
    · exact nomatch h.2
    · exact nomatch h.2
    · exact ne_neg n1 (Option.some.inj h.2)
    · exact nomatch h.2

theorem stay_or (D : Silbot.Decision) : ∃ t : Option Node, D = t.elim .stay .toward := by
  cases D with
  | stay => exact ⟨none, rfl⟩
  | toward x => exact ⟨some x, rfl⟩

/-- The first look of the middle particle is a push toward the front end. -/
theorem Stuck.start (h : (midSees P d τ 0).2 = .toward (dirVec d)) (hm : (midSees P d τ 0).1.getD 0 = m) (β φ : ZMod 6) :
    Stuck P d β τ φ none 0 m 0 := by
  intro b hb hl
  have s0 : Run P d b β τ φ ⟨bal (-dirVec d) none 0 0, fun _ => none⟩ := by
    rw [← initial_bal P (wide 0) b d]
    exact .start fun i => ⟨home_clear d i, fun h => h⟩
  have s1 := shy_turn s0 (i := 1) (fun h => h) rfl (mid_eq P d τ 0 0) (T := ⟨0, some (dirVec d)⟩)
    (by
      rw [h]
      refine mv_go rfl ⟨d, (zero_add _).symm⟩ (fun j _ h => ?_) fun j _ h => ?_ <;>
      obtain rfl | rfl | rfl := TwoColourTurn.three j <;> exact nomatch h.2) (s0.clear 1)
  convert s1 using 2
  have h0 : (0 : Node) ≠ b := hl 1
  simp only [stuck, Config.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;> obtain rfl | rfl | rfl := TwoColourTurn.three j <;>
    simp [bal, hm, h0]

/-- The back end acts and does not leave its node. -/
theorem Stuck.back (h : Stuck P d β τ φ none c0 m c2) (hd : (backSees P d β m c2).2 = t.elim .stay .toward) :
    Stuck P d β τ φ t ((backSees P d β m c2).1.getD c0) m c2 := by
  intro b hb hl
  have s := shy_turn (h b hb hl) (i := 0) (fun h => h) rfl back_eq (back_mv hd) ((h b hb hl).clear 0)
  have h0 : -dirVec d ≠ b := hl 0
  simp only [stuck, up0, decide_eq_true h0] at s
  exact s

/-- A front end that does not go to a free node stays where it is: its push fails. -/
theorem front_mv (h : ∀ y, (frontSees P d φ t c0 m).2 = .toward y → y = 0) :
    mvS (stuck d t c0 m c2) 2 (frontSees P d φ t c0 m).2 = ⟨dirVec d, none⟩ := by
  cases hd : (frontSees P d φ t c0 m).2 with
  | stay => exact mv_stay rfl
  | toward y =>
    obtain rfl := h y hd
    exact mv_still rfl ⟨1, rfl, Or.inr ⟨rfl, rfl⟩⟩

theorem Stuck.front (h : Stuck P d β τ φ t c0 m c2) (hd : ∀ y, (frontSees P d φ t c0 m).2 = .toward y → y = 0) :
    Stuck P d β τ φ t c0 m ((frontSees P d φ t c0 m).1.getD c2) := by
  intro b hb hl
  have s := shy_turn (h b hb hl) (i := 2) (fun h => h) rfl front_eq (front_mv hd) ((h b hb hl).clear 2)
  have h0 : dirVec d ≠ b := hl 2
  simp only [stuck, up2, decide_eq_true h0] at s
  exact s

/-- The middle particle does nothing while the front end is on its node. -/
theorem mid_still (o : LocalOrientation) : Motionless P (wide 0) (stuck d t c0 m c2) 1 o := by
  unfold Motionless
  rw [committed (Option.some_ne_none _) o]
  exact ⟨mv_block rfl (j := 2) rfl rfl _, rfl⟩

theorem getD_twice {c : ℕ} (a : Option (Fin c)) (x : Fin c) : a.getD (a.getD x) = a.getD x := by cases a <;> rfl

/-- The front end walks into the hole, on `y`, and the middle particle enters `dirVec d`; the back end finishes its
move. The two survivors have the same colour and opposite frames, but `y` is not their midpoint. -/
theorem gone (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w) {a : Option (Fin (P.extra + 1))}
    (ht : ∀ x, t = some x → ∃ g, x = -dirVec d + dirVec g) (hy : ∃ f, y = dirVec d + dirVec f) (y0 : y ≠ 0)
    (h : Run P d y (τ + 3) τ φ ⟨stuck d t m m c2, ![none, none, some (a, .toward y)]⟩) : False := by
  obtain ⟨f, hf⟩ := hy
  obtain ⟨n0, n2, m0, mg⟩ := front_nodes d f (hf ▸ y0)
  have by2 : Fresh.Box 2 y := by rw [hf]; exact (line_box d 2).add f
  rw [← hf] at n0 n2 m0 mg
  have d0 := Fresh.dirVec_ne d
  have dn := ne_neg d0
  have hl : ∀ i, line d i ≠ y := fun i => by
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact n0.symm
    · exact y0.symm
    · exact n2.symm
  have s1 := shy_move h (i := 2) rfl (a := (a, .toward y)) rfl (T := ⟨dirVec d, some y⟩) (by
    refine mv_go rfl ⟨f, hf⟩ (fun j _ h => ?_) fun j _ h => ?_ <;> obtain rfl | rfl | rfl := TwoColourTurn.three j
    · exact dn h.1.symm
    · exact d0 h.1.symm
    · exact nomatch h.2
    · exact n0 h.1.symm
    · exact y0 h.1.symm
    · exact nomatch h.2) (h.clear 2)
  simp only [stuck, up2, ← no_pending, decide_eq_true n2.symm] at s1
  have s2 := shy_turn s1 (i := 2) (fun h => h) rfl (committed (Option.some_ne_none _) _) (T := ⟨y, none⟩)
    (mv_in (p := dirVec d) rfl (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact n0.symm
      · exact y0.symm
      · exact n2.symm) _) ⟨wide_clear by2, fun h => h⟩
  simp only [up2, ne_eq, not_true_eq_false, decide_false] at s2
  have s3 := shy_turn s2 (i := 1) (fun h => h) rfl (committed (Option.some_ne_none _) _) (T := ⟨dirVec d, none⟩)
    (mv_in (p := 0) rfl (fun j hj => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact dn.symm
      · exact d0.symm
      · exact nomatch hj) _) ⟨home_clear d 2, fun h => h⟩
  simp only [up1, ne_eq, n2.symm, not_false_eq_true, decide_true] at s3
  have adm := row_admitted (by2.mono (by norm_num)) hl
  cases t with
  | none =>
    exact m0 (twoColourTurnAbout_apart P hW hS adm (trio_ok _ _ _) s3 (i := 1) (j := 0) (k := 2) (by decide) (by decide)
      (by decide) (Or.inr rfl) rfl rfl rfl (p := dirVec d) (q := -dirVec d) rfl rfl rfl rfl rfl)
  | some x =>
    obtain ⟨g, hg⟩ := ht x rfl
    obtain ⟨g1, g2⟩ := back_nodes d g
    rw [← hg] at g1 g2
    have bx : Fresh.Box 2 x := by rw [hg]; exact (line_box d 0).add g
    have s4 := shy_turn s3 (i := 0) (fun h => h) rfl (committed (Option.some_ne_none _) _) (T := ⟨x, none⟩)
      (mv_in (p := -dirVec d) rfl (fun j hj => by
        obtain rfl | rfl | rfl := TwoColourTurn.three j
        · exact g1.symm
        · exact g2.symm
        · exact nomatch hj) _) ⟨wide_clear bx, fun h => h⟩
    have xy : x ≠ y := by
      rintro rfl
      exact back_front d f g (hf ▸ y0) (hf.symm.trans hg)
    simp only [up0, ne_eq, xy, not_false_eq_true, decide_true] at s4
    refine mg g ?_
    rw [← hg]
    exact twoColourTurnAbout_apart P hW hS adm (trio_ok _ _ _) s4 (i := 1) (j := 0) (k := 2) (by decide) (by decide)
      (by decide) (Or.inr rfl) rfl rfl rfl (p := dirVec d) (q := x) rfl rfl rfl rfl rfl

/-- The back end goes to the free node `y`; the hole can be there. -/
theorem back_goes (h : Stuck P d β τ φ none c0 m c2) (hd : (backSees P d β m c2).2 = .toward y) (y0 : y ≠ 0)
    (hb : Fresh.Box 5 b) (hl : ∀ i, line d i ≠ b) :
    Run P d b β τ φ ⟨⟨![⟨y, none⟩, ⟨0, some (dirVec d)⟩, ⟨dirVec d, none⟩],
      ![(backSees P d β m c2).1.getD c0, m, c2], ![decide (y ≠ b), true, true]⟩, fun _ => none⟩ := by
  have s := h.back (t := some y) hd b hb hl
  obtain ⟨g, hg⟩ := back_next hd
  obtain ⟨g1, g2⟩ := back_nodes d g
  rw [← hg] at g1 g2
  have s2 := shy_turn s (i := 0) (fun h => h) rfl (committed (Option.some_ne_none _) _) (T := ⟨y, none⟩)
    (mv_in (p := -dirVec d) rfl (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact g1.symm
      · exact y0.symm
      · exact g2.symm) _) ⟨wide_clear (by rw [hg]; exact (line_box d 0).add g), fun h => h⟩
  simp only [stuck, up0] at s2
  exact s2

/-- The front end goes to the free node `y`, where the hole is, and the middle particle still points at `dirVec d`. -/
theorem front_goes (h : Stuck P d β τ φ none c0 m c2) (hd : (frontSees P d φ none c0 m).2 = .toward y) (y0 : y ≠ 0) :
    (⟨wide 0, y, line d⟩ : World).Admitted ∧ ∃ k, Run P d y β τ φ
      ⟨⟨![⟨-dirVec d, none⟩, ⟨0, some (dirVec d)⟩, ⟨y, none⟩], ![c0, m, k], ![true, true, false]⟩, fun _ => none⟩ := by
  obtain ⟨f, hf⟩ := front_next hd
  obtain ⟨n0, n2, -, -⟩ := front_nodes d f (hf ▸ y0)
  have by2 : Fresh.Box 2 y := by rw [hf]; exact (line_box d 2).add f
  rw [← hf] at n0 n2
  have hl : ∀ i, line d i ≠ y := fun i => by
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact n0.symm
    · exact y0.symm
    · exact n2.symm
  have s := h y (by2.mono (by norm_num)) hl
  have d0 := Fresh.dirVec_ne d
  have s1 := shy_turn s (i := 2) (fun h => h) rfl front_eq (T := ⟨dirVec d, some y⟩) (by
    rw [hd]
    refine mv_go rfl ⟨f, hf⟩ (fun j _ h => ?_) fun j _ h => ?_ <;> obtain rfl | rfl | rfl := TwoColourTurn.three j
    · exact nomatch h.2
    · exact d0 h.1.symm
    · exact nomatch h.2
    · exact nomatch h.2
    · exact y0 h.1.symm
    · exact nomatch h.2) (s.clear 2)
  simp only [stuck, up2, ne_eq, n2.symm, not_false_eq_true, decide_true] at s1
  have s2 := shy_turn s1 (i := 2) (fun h => h) rfl (committed (Option.some_ne_none _) _) (T := ⟨y, none⟩)
    (mv_in (p := dirVec d) rfl (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact n0.symm
      · exact y0.symm
      · exact n2.symm) _) ⟨wide_clear by2, fun h => h⟩
  simp only [up2, ne_eq, not_true_eq_false, decide_false] at s2
  exact ⟨row_admitted (by2.mono (by norm_num)) hl, _, s2⟩

end Push
end TwoColourTurnPush

open TwoColourTurnPush

section Main
variable (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
include hW hS

/-- **The front end does not leave a back end of the colour of the middle particle.** Let `P` be a walker that solves
every admitted world, with any number of colours. The middle particle has pushed toward the front end, and the back
end, in the frame opposite to it, has its colour and is contracted or expanded toward `0`. Then the front end does not
go to a free node, in any frame. With the hole there, the middle particle and the back end would be survivors of equal
colour in opposite frames, and the hole is not their midpoint. -/
theorem twoColourTurnPush_front {d τ φ : ZMod 6} {t : Option Node} (ht : t = none ∨ t = some 0)
    {m c2 : Fin (P.extra + 1)} (h : Stuck P d (τ + 3) τ φ t m m c2) {y : Node}
    (hd : (frontSees P d φ t m m).2 = .toward y) : y = 0 := by
  by_contra y0
  obtain ⟨f, hf⟩ := front_next hd
  obtain ⟨n0, n2, -, -⟩ := front_nodes d f (hf ▸ y0)
  rw [← hf] at n0 n2
  have s := h y (by rw [hf]; exact ((line_box d 2).add f).mono (by norm_num)) fun i => by
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact n0.symm
    · exact Ne.symm y0
    · exact n2.symm
  have s1 := shy_look s (i := 2) (fun h => h) rfl rfl (front_eq.trans (Prod.ext rfl hd :
    frontSees P d φ t m m = ((frontSees P d φ t m m).1, .toward y)))
  rw [no_pending, up2] at s1
  refine gone hW hS (fun x hx => ?_) ⟨f, hf⟩ y0 s1
  rcases ht with rfl | rfl
  · exact nomatch hx
  · obtain rfl := Option.some.inj hx
    exact ⟨d, by simp⟩

/-- **The two ends together.** As before, but the back end, of any colour, has not looked at the push yet. If the front
end goes to a free node on seeing the same configuration, then the decision of the back end does not leave it with the
colour of the middle particle, whether it stays, pushes or goes to a free node. -/
theorem twoColourTurnPush_meet {d τ φ : ZMod 6} {c0 m c2 : Fin (P.extra + 1)}
    (h : Stuck P d (τ + 3) τ φ none c0 m c2) {y : Node} (hd : (frontSees P d φ none c0 m).2 = .toward y)
    (y0 : y ≠ 0) : (backSees P d (τ + 3) m c2).1.getD c0 ≠ m := by
  intro hm
  obtain ⟨f, hf⟩ := front_next hd
  obtain ⟨n0, n2, -, -⟩ := front_nodes d f (hf ▸ y0)
  rw [← hf] at n0 n2
  have s := h y (by rw [hf]; exact ((line_box d 2).add f).mono (by norm_num)) fun i => by
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact n0.symm
    · exact y0.symm
    · exact n2.symm
  have s1 := shy_look s (i := 2) (fun h => h) rfl rfl (front_eq.trans (Prod.ext rfl hd :
    frontSees P d φ none c0 m = ((frontSees P d φ none c0 m).1, .toward y)))
  rw [no_pending, up2] at s1
  have s2 := shy_look s1 (i := 0) (fun h => h) rfl rfl back_eq
  rw [up0] at s2
  obtain ⟨t, ht⟩ := stay_or (backSees P d (τ + 3) m c2).2
  have s3 := shy_move s2 (i := 0) rfl rfl (back_mv ht) (s2.clear 0)
  have hc : (backSees P d (τ + 3) m c2).1.getD ((stuck d none c0 m c2).colour 0) = m := hm
  rw [hc] at s3
  simp only [stuck, up0, ne_eq, n0.symm, not_false_eq_true, decide_true] at s3
  exact gone hW hS (fun x hx => by subst hx; exact back_next ht) ⟨f, hf⟩ y0 s3

/-- **The back end does not push with the colour of the middle particle.** Otherwise the front end could not go to a
free node (`twoColourTurnPush_front`), its push would fail, and after at most one recolouring nothing would change. -/
theorem twoColourTurnPush_back {d τ φ : ZMod 6} {c0 m c2 : Fin (P.extra + 1)}
    (h : Stuck P d (τ + 3) τ φ none c0 m c2) (hd : (backSees P d (τ + 3) m c2).2 = .toward 0) :
    (backSees P d (τ + 3) m c2).1.getD c0 ≠ m := by
  intro hm
  have h1 := h.back (t := some 0) hd
  rw [hm] at h1
  have stay := fun y => twoColourTurnPush_front P hW hS (Or.inr rfl) h1 (y := y)
  have h2 := h1.front stay
  have s := h2 (0, 5) (by norm_num [Fresh.Box]) fun i => box_ne ((line_box d i).mono (by norm_num))
  obtain ⟨i, hi⟩ := twoColourTurnHome_frozen P hS (ground_ok d) (trio_ok _ _ _) s (fun i => by
    obtain rfl | rfl | rfl := TwoColourTurn.three i <;> rfl) fun _ => rfl
  apply hi
  obtain rfl | rfl | rfl := TwoColourTurn.three i
  · unfold Motionless
    rw [committed (Option.some_ne_none _)]
    exact ⟨mv_block rfl (j := 1) rfl rfl _, rfl⟩
  · exact mid_still _
  · unfold Motionless
    change mvS _ 2 (decision P (wide 0) _ 2 _).2 = _ ∧ (decision P (wide 0) _ 2 _).1.getD _ = _
    rw [front_eq]
    exact ⟨front_mv stay, getD_twice _ _⟩

omit hW in
/-- **An end acts on seeing the push.** In no frames are both ends idle: the back end stays with its colour, and the
front end stays or pushes, with its colour. `P` need not be a walker. -/
theorem twoColourTurnPush_acts {d β τ φ : ZMod 6} {c0 m c2 : Fin (P.extra + 1)}
    (h : Stuck P d β τ φ none c0 m c2) :
    ¬ (((backSees P d β m c2).2 = .stay ∧ (backSees P d β m c2).1.getD c0 = c0) ∧
      (∀ y, (frontSees P d φ none c0 m).2 = .toward y → y = 0) ∧ (frontSees P d φ none c0 m).1.getD c2 = c2) := by
  rintro ⟨⟨b1, b2⟩, f1, f2⟩
  have s := h (0, 5) (by norm_num [Fresh.Box]) fun i => box_ne ((line_box d i).mono (by norm_num))
  obtain ⟨i, hi⟩ := twoColourTurnHome_frozen P hS (ground_ok d) (trio_ok _ _ _) s (fun i => by
    obtain rfl | rfl | rfl := TwoColourTurn.three i <;> rfl) fun _ => rfl
  apply hi
  obtain rfl | rfl | rfl := TwoColourTurn.three i
  · unfold Motionless
    change mvS _ 0 (decision P (wide 0) _ 0 _).2 = _ ∧ (decision P (wide 0) _ 0 _).1.getD _ = _
    rw [back_eq, b1]
    exact ⟨mv_stay rfl, b2⟩
  · exact mid_still _
  · unfold Motionless
    change mvS _ 2 (decision P (wide 0) _ 2 _).2 = _ ∧ (decision P (wide 0) _ 2 _).1.getD _ = _
    rw [front_eq]
    exact ⟨front_mv f1, f2⟩

/-- **The back end has one target**, the same in all its frames. The hole can be there, and the survivors are the
same. -/
theorem twoColourTurnPush_target {d β β' τ φ : ZMod 6} {c0 c0' m c2 : Fin (P.extra + 1)}
    (h : Stuck P d β τ φ none c0 m c2) (h' : Stuck P d β' τ φ none c0' m c2) {y y' : Node}
    (hd : (backSees P d β m c2).2 = .toward y) (hd' : (backSees P d β' m c2).2 = .toward y') (y0 : y ≠ 0)
    (y0' : y' ≠ 0) : y' = y := by
  have out : ∀ {β y}, (backSees P d β m c2).2 = .toward y → y ≠ 0 → Fresh.Box 4 y ∧ ∀ i, line d i ≠ y := by
    intro β y hd y0
    obtain ⟨g, hg⟩ := back_next hd
    obtain ⟨g1, g2⟩ := back_nodes d g
    rw [← hg] at g1 g2
    refine ⟨by rw [hg]; exact ((line_box d 0).add g).mono (by norm_num), fun i => ?_⟩
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact g1.symm
    · exact y0.symm
    · exact g2.symm
  obtain ⟨b1, l1⟩ := out hd y0
  obtain ⟨b2, l2⟩ := out hd' y0'
  have s := back_goes h hd y0 (b1.mono (by norm_num)) l1
  have s' := back_goes h' hd' y0' (b2.mono (by norm_num)) l2
  refine twoColourTurnHop_same P hW hS (row_admitted b1 l1) (row_admitted b2 l2) (trio_ok _ _ _) (trio_ok _ _ _) s s'
    (k := 0) (by simp) (fun i => ?_) fun i hi => ?_
  · obtain rfl | rfl | rfl := TwoColourTurn.three i <;> simp
  · obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact absurd rfl hi
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The front end has one target**, the same in all its frames. -/
theorem twoColourTurnPush_target_front {d β τ φ φ' : ZMod 6} {c0 m c2 c2' : Fin (P.extra + 1)}
    (h : Stuck P d β τ φ none c0 m c2) (h' : Stuck P d β τ φ' none c0 m c2') {y y' : Node}
    (hd : (frontSees P d φ none c0 m).2 = .toward y) (hd' : (frontSees P d φ' none c0 m).2 = .toward y') (y0 : y ≠ 0)
    (y0' : y' ≠ 0) : y' = y := by
  obtain ⟨a, k, s⟩ := front_goes h hd y0
  obtain ⟨a', k', s'⟩ := front_goes h' hd' y0'
  refine twoColourTurnHop_same P hW hS a a' (trio_ok _ _ _) (trio_ok _ _ _) s s' (k := 2) rfl (fun _ => rfl)
    fun i hi => ?_
  obtain rfl | rfl | rfl := TwoColourTurn.three i
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact absurd rfl hi

/-- **The back end does not go on.** After its hop to the free node `y`, while the other two have not moved, it does
not go on to a node `z` that nobody has visited. -/
theorem twoColourTurnPush_second {d β τ φ : ZMod 6} {c0 m c2 : Fin (P.extra + 1)}
    (h : Stuck P d β τ φ none c0 m c2) {y z : Node} (hd : (backSees P d β m c2).2 = .toward y) (y0 : y ≠ 0)
    (hz : (decision P (wide 0) ⟨![⟨y, none⟩, ⟨0, some (dirVec d)⟩, ⟨dirVec d, none⟩],
      ![(backSees P d β m c2).1.getD c0, m, c2], ![true, true, true]⟩ 0 ⟨β, false⟩).2 = .toward z) :
    z = y ∨ ∃ i, line d i = z := by
  by_contra hcon
  obtain ⟨zy, hl⟩ := not_or.1 hcon
  replace hl : ∀ i, line d i ≠ z := fun i he => hl ⟨i, he⟩
  obtain ⟨g, hg⟩ := back_next hd
  obtain ⟨g1, g2⟩ := back_nodes d g
  rw [← hg] at g1 g2
  have by2 : Fresh.Box 2 y := by rw [hg]; exact (line_box d 0).add g
  obtain ⟨e, he⟩ : ∃ e, z = y + dirVec e := toward_next hz
  have bz : Fresh.Box 3 z := by rw [he]; exact by2.add e
  have ly : ∀ i, line d i ≠ y := fun i => by
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact g1.symm
    · exact y0.symm
    · exact g2.symm
  have s := back_goes h hd y0 (by2.mono (by norm_num)) ly
  have r := back_goes h hd y0 (bz.mono (by norm_num)) hl
  simp only [ne_eq, Ne.symm zy, not_false_eq_true, decide_true] at r
  obtain ⟨k, hk⟩ := (⟨_, Prod.ext rfl hz⟩ : ∃ k, decision P (wide 0) ⟨![⟨y, none⟩, ⟨0, some (dirVec d)⟩,
    ⟨dirVec d, none⟩], ![(backSees P d β m c2).1.getD c0, m, c2], ![true, true, true]⟩ 0 ⟨β, false⟩ = (k, .toward z))
  have r1 := shy_turn r (i := 0) (fun h => h) rfl hk (T := ⟨y, some z⟩) (by
    refine mv_go rfl ⟨e, he⟩ (fun j _ h => ?_) fun j _ h => ?_ <;> obtain rfl | rfl | rfl := TwoColourTurn.three j
    · exact nomatch h.2
    · exact y0 h.1.symm
    · exact nomatch h.2
    · exact nomatch h.2
    · exact hl 1 h.1
    · exact nomatch h.2) (r.clear 0)
  simp only [up0, ne_eq, Ne.symm zy, not_false_eq_true, decide_true] at r1
  have r2 := shy_turn r1 (i := 0) (fun h => h) rfl (committed (Option.some_ne_none _) _) (T := ⟨z, none⟩)
    (mv_in (p := y) rfl (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact Ne.symm zy
      · exact hl 1
      · exact hl 2) _) ⟨clear_box (bz.mono (by norm_num)), fun h => h⟩
  simp only [up0, ne_eq, not_true_eq_false, decide_false] at r2
  refine zy (twoColourTurnHop_same P hW hS (row_admitted (by2.mono (by norm_num)) ly)
    (row_admitted (bz.mono (by norm_num)) hl) (trio_ok _ _ _) (trio_ok _ _ _) s r2 (k := 0) (by simp) (fun i => ?_)
    fun i hi => ?_)
  · obtain rfl | rfl | rfl := TwoColourTurn.three i <;> simp
  · obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact absurd rfl hi
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩

end Main

namespace TwoColourTurnPush

/-- **What is left of the push split.** At its first look the middle particle, in the frame `τ`, pushes toward the
front end on `dirVec d` and then has colour `m`; `u` is the colour that is not the start colour. Both ends still have
the start colour. -/
structure Split (P : Algo) (d τ : ZMod 6) (u m : Fin (P.extra + 1)) : Prop where
  push : (midSees P d τ 0).2 = .toward (dirVec d) ∧ (midSees P d τ 0).1.getD 0 = m
  /-- If the front end goes to a free node, in some frame, the middle particle has taken `u`, and the back end, in the
  frame opposite to the middle particle, keeps the start colour whatever else it does. -/
  front : ∀ φ y, (frontSees P d φ none 0 m).2 = .toward y → y ≠ 0 → m = u ∧ (backSees P d (τ + 3) m 0).1.getD 0 = 0
  /-- If the back end pushes, in the frame opposite to the middle particle, it takes the colour that the middle
  particle does not have. -/
  back : (backSees P d (τ + 3) m 0).2 = .toward 0 → (backSees P d (τ + 3) m 0).1.getD 0 ≠ m
  /-- One of the ends acts, in every frame: the front end goes to a free node or takes `u`, or the back end is not
  idle. -/
  acts : (∀ φ, (∃ y ≠ 0, (frontSees P d φ none 0 m).2 = .toward y) ∨ (frontSees P d φ none 0 m).1.getD 0 = u) ∨
    ∀ β, ¬ ((backSees P d β m 0).2 = .stay ∧ (backSees P d β m 0).1.getD 0 = 0)
  /-- The free node to which the back end goes does not depend on its frame. -/
  backNode : ∃ y, ∀ β z, (backSees P d β m 0).2 = .toward z → z ≠ 0 → z = y
  /-- The free node to which the front end goes does not depend on its frame. -/
  frontNode : ∃ y, ∀ φ z, (frontSees P d φ none 0 m).2 = .toward z → z ≠ 0 → z = y

/-- If the middle particle keeps the start colour, the front end does not leave: it takes `u` in every frame, or the
back end acts in every frame. -/
theorem Split.kept {P : Algo} {d τ : ZMod 6} {u : Fin (P.extra + 1)} (hu : u ≠ 0) (h : Split P d τ u 0) :
    (∀ φ y, (frontSees P d φ none 0 0).2 = .toward y → y = 0) ∧
      ((∀ φ, (frontSees P d φ none 0 0).1.getD 0 = u) ∨
        ∀ β, ¬ ((backSees P d β 0 0).2 = .stay ∧ (backSees P d β 0 0).1.getD 0 = 0)) := by
  have no : ∀ φ y, (frontSees P d φ none 0 0).2 = .toward y → y = 0 := fun φ y hy => by
    by_contra y0
    exact hu (h.front φ y hy y0).1.symm
  refine ⟨no, h.acts.imp_left fun ha φ => (ha φ).resolve_left ?_⟩
  rintro ⟨y, y0, hy⟩
  exact y0 (no φ y hy)

end TwoColourTurnPush

/-- **The push split of the 60 degree turn.** Let `P` be a two-colour walker that solves every admitted world. If the
middle particle, in the frame `ρ`, goes to a free node when it sees contracted ends of colour `u` on `-dirVec d` and
`dirVec d`, then at its first look at the straight start along `d` it pushes toward `dirVec d` in the frame `ρ` or in
the opposite one, and `Split` holds for this frame. -/
theorem twoColourTurnPush_split (P : Algo) (h2 : P.colours = 2) (hW : Walks P)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w) {d ρ : ZMod 6} {u : Fin (P.extra + 1)} {x : Node}
    (hd : (midSees P d ρ u).2 = .toward x) (x1 : x ≠ -dirVec d) (x2 : x ≠ dirVec d) :
    ∃ τ, (τ = ρ ∨ τ = ρ + 3) ∧ ∃ m, (m = 0 ∨ m = u) ∧ Split P d τ u m := by
  have hu := (twoColourTurnHome_split P h2 hW hS hd x1 x2).colour
  obtain ⟨τ, hτ, hp⟩ : ∃ τ, (τ = ρ ∨ τ = ρ + 3) ∧ (midSees P d τ 0).2 = .toward (dirVec d) := by
    obtain ⟨y, hy, rfl | rfl⟩ := twoColourTurnHop_push P h2 hW hS hd x1 x2
    · refine ⟨ρ + 3, Or.inr rfl, ?_⟩
      rw [mid_turn, hy]
      refine congrArg Silbot.Decision.toward ?_
      change (0 : Node) - -dirVec d = dirVec d
      rw [zero_sub, neg_neg]
    · exact ⟨ρ, Or.inl rfl, hy⟩
  refine ⟨τ, hτ, _, ?_, ⟨hp, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h0 : (midSees P d τ 0).1.getD 0 = 0
    · exact Or.inl h0
    · exact Or.inr (two_colours h2 h0 hu)
  all_goals
    have st := fun β φ => Stuck.start hp rfl β φ
    generalize (midSees P d τ 0).1.getD 0 = m at st ⊢
  · intro φ y hy y0
    have key := twoColourTurnPush_meet P hW hS (st (τ + 3) φ) hy y0
    have hm : m ≠ 0 := by
      rintro rfl
      exact y0 (twoColourTurnPush_front P hW hS (Or.inl rfl) (st (τ + 3) φ) hy)
    refine ⟨two_colours h2 hm hu, ?_⟩
    by_contra h0
    exact key (two_colours h2 h0 hm)
  · exact fun h => twoColourTurnPush_back P hW hS (st (τ + 3) 0) h
  · by_contra hcon
    obtain ⟨h1, h3⟩ := not_or.1 hcon
    push Not at h1 h3
    obtain ⟨φ, f1, f2⟩ := h1
    obtain ⟨β, hb⟩ := h3
    refine twoColourTurnPush_acts P hS (st β φ) ⟨hb, fun y hy => ?_, ?_⟩
    · by_contra y0
      exact f1 y y0 hy
    · by_contra h0
      exact f2 (two_colours h2 h0 hu)
  · by_cases h : ∃ β y, (backSees P d β m 0).2 = .toward y ∧ y ≠ 0
    · obtain ⟨β, y, hy, y0⟩ := h
      exact ⟨y, fun β' z hz z0 => twoColourTurnPush_target P hW hS (st β 0) (st β' 0) hy hz y0 z0⟩
    · exact ⟨0, fun β' z hz z0 => absurd ⟨β', z, hz, z0⟩ h⟩
  · by_cases h : ∃ φ y, (frontSees P d φ none 0 m).2 = .toward y ∧ y ≠ 0
    · obtain ⟨φ, y, hy, y0⟩ := h
      exact ⟨y, fun φ' z hz z0 => twoColourTurnPush_target_front P hW hS (st 0 φ) (st 0 φ') hy hz y0 z0⟩
    · exact ⟨0, fun φ' z hz z0 => absurd ⟨φ', z, hz, z0⟩ h⟩

end MobilityMatters.Survey.BlackHoleSearchAmoebots
