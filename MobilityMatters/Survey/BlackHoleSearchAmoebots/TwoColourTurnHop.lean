module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourTurnHome

@[expose] public section

/-!
# Two colours and the exact goal: the middle particle does not recolour before the 60 degree turn

Hub task #7436 (continues #7430). Model: `ParticleModel.lean`, unchanged, with its declared restrictions
(three particles, no Δ start, "exact" means that every survivor names the black hole), and rotations fixed
for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages.
`Walks P` (`TwoColourExact.lean`): a particle that sees nobody and no boundary expands. A *push*: a particle
expands toward a node on which a living particle stands. `endSees`, `midSees` (`TwoColourTurnHome.lean`): the
decisions of end 0 and of the middle particle on the row along `d`. `Rec P d τ u`: at the straight start along `d`
the middle particle, in the frame `τ`, stays at its first look and then has colour `u`. `hopTo d j` is the node
`-dirVec d + dirVec (d + j)`. "Solver" below: `P` solves every admitted world. "The hop": the middle particle has
recoloured first, and then the ends go to the free nodes `y` and `-y`.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for walkers | `twoColourExact_left_walk` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; not treated here |
| not in the source: two survivors in the same state name the same hole, whatever happened before | `twoColourTurnHop_same` | PROVED (CONDITIONAL: `Walks P`; solver; one particle dead, the same in both runs; the two survivors have the same frames, shapes, colours and pending decisions; in each run the frames have a common chirality and no boundary was in range so far (`Shy`)). Every number of colours |
| not in the source: the hop keeps the start colour | `twoColourTurnHop_keep` | PROVED (CONDITIONAL: `Walks P`; solver; `P.colours = 2`; `Rec P d (σ + 3) u` with `u ≠ 0`; the end in the frame `σ` goes to `y`, and `y`, `-y` are outside the row) |
| not in the source: after the hop an end does not go on to a second new node | `twoColourTurnHop_second` | PROVED (CONDITIONAL: `Walks P`; solver; `Rec P d τ u`; `y`, `-y` are outside the row; the hop to `y` keeps the start colour). Every number of colours |
| not in the source: after the hop an end that stays keeps its colour | `twoColourTurnHop_rests` | PROVED (CONDITIONAL: as for `_keep`; the ends at `y`, `-y` do not see each other) |
| not in the source: item (1) of the task, `j = 1` and `j = 5` | `twoColourTurnHop_ring` | PROVED (CONDITIONAL: `Walks P`; solver; `P.colours = 2`; `Rec P d ρ u` with `u ≠ 0`; the hop goes to `hopTo d j` in every frame of the end; this node and its negative are outside the row) |
| not in the source: item (1) of the task, `j = 2, 3, 4` | `twoColourTurnHop_outward` | PROVED (CONDITIONAL: as for `_ring`; the ends are idle at their first look; the middle particle in the frame `ρ` goes to a free node when it sees contracted ends of colour `u` on the row) |
| not in the source: item (1) of the task, the split *recolour* is impossible | `twoColourTurnHop_push` | PROVED (CONDITIONAL: `Walks P`; solver; `P.colours = 2`; the middle particle in the frame `ρ` goes to a free node when it sees contracted ends of colour `u` on the row) |
| not in the source: what is left of case (1) of `twoColourFollow_left` | `twoColourTurnHop_turn` | PROVED (CONDITIONAL: `Walks P`; solver; `P.colours = 2`; straight start; the ends have opposite frames) |
| not in the source: item (2) of the task, the split *push* is impossible | - | NOT PROVED and not refuted |
| not in the source: item (3) of the task, case (b), structure `Pushed`, is impossible | - | NOT PROVED and not refuted |

**No survey row is proved here**: `obligation_lb_DiLuna2026Proximity_exact_1` needs `thm4`. No walker that
solves every admitted world is known; if there is none, the theorems with this hypothesis are vacuous, as
Theorem 4 would have it.

## The argument

The middle particle `M` has taken the colour `u`, and the ends, of colour `0`, go to `y` and `-y`.

*The hop keeps the start colour.* Otherwise let the hole be on `-y`. The survivors are `M` and end 0, both of colour
`u`. The view of `M` between equal ends is symmetric, so `M` also recolours in the opposite frame, and the frames
of the two survivors can be opposite. Then the hole is their midpoint, but it is not. So the case "some hop
recolours", which the task expected, does not occur in the end frames `ρ` and `ρ + 3`, where `ρ` is the frame of `M`; only these
are needed.

*No second new node.* Let end 0 go on from `y` to a new node `z`. If the hole is on `z`, then `M` and end 2 survive,
end 2 on `-y` with the start colour. If the hole is on `y`, end 2 has looked before end 0 dies, so it also enters
`-y`, and the survivors are the same.

*`j = 1, 5`.* After the hop the ends see the same picture on the next row, so they do go on to a new node.

*`j = 2, 3, 4`.* Now the ends on `y` and `-y` do not see each other. While `M` stays, an end can only stay or go back
home. It does not come home with colour `u`, because then `M` would go to a new node between ends of equal colour. By
the same mirror argument the ends do not go to a new node if `M` has taken the start colour again. So the ends stay on
four nodes until `M` expands (`first_expansion`). `M` does not go to a new node, so it goes to a start node, `dirVec d`
or `-dirVec d`. The end on the other side then sees nobody and walks. In one of the two opposite frames its way leads
away from the others, over two new nodes, and the survivors are the same for both (`twoColourFollow_lone`).

## The search (a guide, not a proof)

`fr.cpp` of #7421 with the first decisions fixed by `gen7436.py` (ownscratch/lane7/7436), about 5 CPU-minutes, straight
starts in all frames, one case for each `j` and each of the two free targets of `M`. `j = 1, 5`: contradictory in at
most 7 seconds, with cores of 7 to 13 clauses that do not use the target of `M`; the first two steps above are read off
from them. `j = 2, 3, 4`: undecided in 45 seconds each.

Import closure: 54 files (budget 62).
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourPush
open TwoColourFollow TwoColourTurnAbout TwoColourTurnFrames TwoColourTurnHome

namespace TwoColourTurnHop

/-! ## The nodes -/

/-- Neither a start node of the row along `d`, nor `y` or `-y`. -/
def New (d : ZMod 6) (y v : Node) : Prop := (v ≠ -dirVec d ∧ v ≠ 0 ∧ v ≠ dirVec d) ∧ v ≠ y ∧ v ≠ -y

instance (d : ZMod 6) (y v : Node) : Decidable (New d y v) := by unfold New; infer_instance

theorem New.out {d : ZMod 6} {y v : Node} (h : New d y v) (i : Fin 3) : line d i ≠ v := by
  obtain rfl | rfl | rfl := TwoColourTurn.three i
  · exact h.1.1.symm
  · exact h.1.2.1.symm
  · exact h.1.2.2.symm

theorem not_new_line (d : ZMod 6) (y : Node) (i : Fin 3) : ¬ New d y (line d i) := fun h => h.out i rfl

/-- The node to which an end goes from `-dirVec d`. -/
abbrev hopTo (d j : ZMod 6) : Node := -dirVec d + dirVec (d + j)

theorem hop_ring : ∀ d : ZMod 6, hopTo d 1 = -dirVec (d + 5) ∧ hopTo d 5 = -dirVec (d + 1) ∧
    New d (hopTo d 1) (hopTo (d + 5) 1) ∧ New d (hopTo d 5) (hopTo (d + 1) 5) := by decide +kernel

theorem hop_far : ∀ d j : ZMod 6, j = 2 ∨ j = 3 ∨ j = 4 →
    ¬ Near (hopTo d j) (-hopTo d j) ∧
    (∀ f, (hopTo d j + dirVec f = -dirVec d ∨ New d (hopTo d j) (hopTo d j + dirVec f)) ∧
      hopTo d j + dirVec f + (hopTo d j + dirVec f) ≠ 0 + -hopTo d j) ∧
    ∀ f, dirVec f = -dirVec d ∨ dirVec f = dirVec d ∨ New d (hopTo d j) (dirVec f) := by decide +kernel

/-- An end at `p` that walks along `f` sees neither `a` nor `b` at its first two looks, and its first two nodes
are new. -/
def Way (d : ZMod 6) (y p a b : Node) (f : ZMod 6) : Prop :=
  (¬ Near p a ∧ ¬ Near p b) ∧ (¬ Near (p + dirVec f) a ∧ ¬ Near (p + dirVec f) b) ∧
    New d y (p + dirVec f) ∧ New d y (p + 2 • dirVec f)

instance (d : ZMod 6) (y p a b : Node) (f : ZMod 6) : Decidable (Way d y p a b f) := by unfold Way; infer_instance

/-- The end that is left behind by the middle particle has a free way in one of two opposite frames. -/
theorem way_out : ∀ d j f : ZMod 6, j = 2 ∨ j = 3 ∨ j = 4 → ∃ s : ZMod 6, (s = 0 ∨ s = 3) ∧
    Way d (hopTo d j) (hopTo d j) (dirVec d) (-hopTo d j) (f + s) ∧
    Way d (hopTo d j) (-hopTo d j) (-dirVec d) (hopTo d j) (f + s + 3) := by decide +kernel

theorem clear_box {x : Node} (h : Fresh.Box 5 x) : Clear (wide 0) x := by
  intro v hv
  apply wide_has
  simp only [Fresh.Box, Prod.fst_add, Prod.snd_add] at h hv ⊢
  omega

theorem box_ne {x : Node} (h : Fresh.Box 4 x) : x ≠ (0, 5) := by
  rintro rfl; norm_num [Fresh.Box] at h

theorem hop_box (d e : ZMod 6) : Fresh.Box 2 (-dirVec d + dirVec e) := (line_box d 0).add e

theorem row_admitted {d : ZMod 6} {b : Node} (hb : Fresh.Box 4 b) (hl : ∀ i, line d i ≠ b) :
    (⟨wide 0, b, line d⟩ : World).Admitted := wide_admitted 0 d (hb.mono (by norm_num)) hl

/-! ## A sixth of a turn -/

/-- The rotation by 60 degrees. -/
def sixth : Motion where
  T x := (-x.2, x.1 + x.2)
  τ := 1
  π := 1
  add x d := by
    have h : ∀ d, dirVec (d + 1) = (-(dirVec d).2, (dirVec d).1 + (dirVec d).2) := by decide
    rw [h]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  inj x y h := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    exact Prod.ext (by omega) (by omega)

theorem sixth_dir : ∀ d, sixth.T (dirVec d) = dirVec (d + 1) ∧ sixth.T (-dirVec d) = -dirVec (d + 1) := by
  unfold sixth; decide

/-- A hexagon about the origin. -/
def hexagon : Area := ⟨-9, 9, -9, 9, -9, 9⟩

theorem hexagon_clear {x : Node} (h : Fresh.Box 1 x) : Clear hexagon x := by
  intro v hv
  simp only [Fresh.Box] at h hv
  simp only [Area.Has, hexagon, Prod.fst_add, Prod.snd_add]
  omega

theorem hexagon_turn (x : Node) : hexagon.Has (sixth.T x) ↔ hexagon.Has x := by
  simp only [Area.Has, hexagon, sixth]
  omega

section Sees
variable {P : Algo}

/-- What an end does on the next row, in the next frame. -/
theorem end_turn (P : Algo) (d σ : ZMod 6) (u m : Fin (P.extra + 1)) :
    endSees P (d + 1) (σ + 1) u m = ((endSees P d σ u m).1, sixth.de (endSees P d σ u m).2) := by
  have h1 : ∀ d σ, endSees P d σ u m = decision P hexagon (bal (-dirVec d) none u m) 0 ⟨σ, false⟩ := fun d σ =>
    decision_clear P (field_near (line_box d 0)) (hexagon_clear (line_box d 0)) _
  rw [h1, h1]
  refine decision_twin (g := sixth) hexagon_turn (bal_sound (fit_home d (Or.inl rfl)) u m)
    (bal_sound (fit_home (d + 1) (Or.inl rfl)) u m) (fun i => ⟨rfl, fun _ => ?_⟩) (i := 0) rfl σ
  obtain ⟨e1, e2⟩ := sixth_dir d
  obtain rfl | rfl | rfl := TwoColourTurn.three i
  · exact ⟨congrArg (fun x => (⟨x, none⟩ : Silbot.Shape)) e2.symm, rfl⟩
  · exact ⟨congrArg (fun x => (⟨x, none⟩ : Silbot.Shape)) (by simp [sixth, bal]; rfl), rfl⟩
  · refine ⟨congrArg (fun x => (⟨x, none⟩ : Silbot.Shape)) ?_, rfl⟩
    change - -dirVec (d + 1) = sixth.T (- -dirVec d)
    rw [neg_neg, neg_neg, e1]

/-- If an end hops in all frames to the node `hopTo d j` on one row, it does so on every row. -/
theorem hop_rows {d j : ZMod 6} {u m : Fin (P.extra + 1)}
    (h : ∀ σ, (endSees P d σ u m).2 = .toward (hopTo d j)) (n : ℕ) :
    ∀ σ, (endSees P (d + n) σ u m).2 = .toward (hopTo (d + n) j) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro σ
    have e := end_turn P (d + n) (σ - 1) u m
    rw [sub_add_cancel] at e
    rw [show d + ((n + 1 : ℕ) : ZMod 6) = d + n + 1 by push_cast; ring, e, ih]
    change Silbot.Decision.toward (sixth.T (-dirVec (d + n) + dirVec (d + n + j))) = _
    rw [sixth.add, (sixth_dir _).2]
    change Silbot.Decision.toward (_ + dirVec (d + n + j + 1)) = _
    rw [show d + (n : ZMod 6) + j + 1 = d + n + 1 + j by ring]

/-- The middle particle in the opposite frame. -/
theorem mid_turn (P : Algo) (d ρ : ZMod 6) (u : Fin (P.extra + 1)) :
    midSees P d (ρ + 3) u = ((midSees P d ρ u).1, (halfTurn 0 0 2).de (midSees P d ρ u).2) := by
  rw [← mid_eq P d ρ u 0, ← mid_eq P d (ρ + 3) u 0]
  have hf := bal_sound (fit_home d (t := none) (Or.inl rfl)) u (0 : Fin (P.extra + 1))
  exact decision_twin (P := P) (g := halfTurn 0 0 2) (wide_turn 0) hf hf (bal_twin u 0) (i := 1) rfl ρ

/-- An end that does not see the other end does not depend on it. -/
theorem end_alone {A : Area} {y : Node} (h : ¬ Near y (-y)) (c0 c2 u m : Fin (P.extra + 1)) (a : Bool)
    (o : LocalOrientation) :
    decision P A ⟨![⟨y, none⟩, ⟨0, none⟩, ⟨-y, none⟩], ![c0, m, c2], ![true, true, a]⟩ 0 o =
      decision P A (bal y none u m) 0 o := by
  have key : ∀ x, x = y ∨ InN2 y x →
      cell A (⟨![⟨y, none⟩, ⟨0, none⟩, ⟨-y, none⟩], ![c0, m, c2], ![true, true, a]⟩ : Config (P.extra + 1)) y o x =
        cell A (bal y none u m) y o x := by
    intro x hx
    have h2 : -y ≠ x := by rintro rfl; exact h hx
    unfold cell
    split_ifs with h0 h1
    · rfl
    swap
    · rfl
    have e0 : y ≠ x := Ne.symm h1
    by_cases h3 : (0 : Node) = x
    · simp [Config.at, bal, e0, h3]
    · simp [Config.at, bal, h2, e0, h3]
  have hl : look A (⟨![⟨y, none⟩, ⟨0, none⟩, ⟨-y, none⟩], ![c0, m, c2], ![true, true, a]⟩ : Config (P.extra + 1)) 0 o =
      look A (bal y none u m) 0 o := by
    unfold look
    simp only [View.mk.injEq]
    refine ⟨funext fun d => key _ ?_, funext fun d => funext fun e => key _ ?_, rfl⟩
    · exact Or.inr ⟨fun h => Fresh.dirVec_ne _ (by simpa using h), _, Or.inl rfl⟩
    · by_cases hx : y + dirVec (o.toGlobal d) + dirVec (o.toGlobal e) = y
      · exact Or.inl hx
      · exact Or.inr ⟨hx, _, Or.inr ⟨_, rfl⟩⟩
  unfold decision
  rw [hl]
  rfl

end Sees

/-! ## Rounds of the ends -/

section Rounds
variable {P : Algo} {o : Fin 3 → LocalOrientation} {J : Fin 3 → Prop} {F : Node → Prop}

/-- Both ends act together. -/
theorem shy_both {w : World} {s : State (P.extra + 1)} (h : Shy P w o J F s) (j0 : ¬ J 0) (j2 : ¬ J 2)
    (q : ∀ x, s.pending x = none)
    (safe : ∀ i, Clear w.area ((ends P w o s).cfg.shape i).head ∧ ¬ F ((ends P w o s).cfg.shape i).head) :
    Shy P w o J F (ends P w o s) := by
  obtain ⟨l1, l2, l3, l4, -⟩ := ends_legal (P := P) (w := w) (o := o) (s := s) fun x _ => q x
  have a1 := h.step (a := .look 0) l1 (fun i hi he => j0 (by cases he; exact hi)) fun i => by
    rw [kept (by simp)]; exact h.clear i
  have a2 := a1.step (a := .look 2) l2 (fun i hi he => j2 (by cases he; exact hi)) fun i => by
    rw [kept (by simp)]; exact a1.clear i
  have a3 := a2.step (a := .move 0) l3 (by simp) fun i => by
    by_cases hi : i = 0
    · subst hi
      have := safe 0
      unfold ends at this
      rwa [kept (by decide)] at this
    · rw [kept (by simpa using Ne.symm hi)]; exact a2.clear i
  exact a3.step (a := .move 2) l4 (by simp) safe

variable {d : ZMod 6} {b p z : Node} {u m : Fin (P.extra + 1)}

/-- One round of contracted ends. -/
theorem ends_bal (ho : CommonChirality o) (hopp : (o 2).rot = (o 0).rot + 3) (hp : p ≠ 0) {t : Option Node}
    (hd : (decision P (wide 0) (bal p none u m) 0 (o 0)).2 = t.elim .stay .toward) (h1 : p ≠ b) (h2 : -p ≠ b)
    (st : Fin 3 → Node) :
    ends P ⟨wide 0, b, st⟩ o ⟨bal p none u m, fun _ => none⟩ =
      ⟨bal p t ((decision P (wide 0) (bal p none u m) 0 (o 0)).1.getD u) m, fun _ => none⟩ := by
  obtain ⟨p1, t1, u1, -, e1, hr⟩ := ends_round (P := P) (wide_turn 0) ho hopp (p := p) (t := none) ⟨hp, nofun⟩ u m
  obtain rfl : p1 = p := e1.elim id fun h => nomatch h
  have he : ends P ⟨wide 0, b, st⟩ o ⟨bal p1 none u m, fun _ => none⟩ = ⟨bal p1 t1 u1 m, fun _ => none⟩ :=
    hr st b h1 h2
  have e2 : (⟨p1, t1⟩ : Silbot.Shape) = mvS (bal p1 none u m) 0 (decision P (wide 0) (bal p1 none u m) 0 (o 0)).2 := by
    rw [← ends_zero (P := P) (o := o) (A := wide 0) (b := b) (st := st)]
    exact (congrArg (fun s : State (P.extra + 1) => s.cfg.shape 0) he).symm
  have e3 : u1 = (decision P (wide 0) (bal p1 none u m) 0 (o 0)).1.getD u := by
    rw [← ends_colour (P := P) (o := o) (A := wide 0) (b := b) (st := st)]
    exact (congrArg (fun s : State (P.extra + 1) => s.cfg.colour 0) he).symm
  obtain rfl : t1 = t := by
    rw [hd] at e2
    cases t with
    | none => exact congrArg (fun S : Silbot.Shape => S.tail) (e2.trans (mv_stay (p := p1) rfl))
    | some z =>
      refine congrArg (fun S : Silbot.Shape => S.tail) (e2.trans (mv_go (p := p1) rfl (toward_next hd) ?_ ?_)) <;>
      · intro j _ h
        obtain rfl | rfl | rfl := TwoColourTurn.three j <;> exact nomatch h.2
  rw [he, e3]

/-- The heads of a balanced configuration. -/
theorem bal_safe {A : Area} {t : Option Node} (h0 : Clear A 0 ∧ ¬ F 0) (hp : Clear A p ∧ ¬ F p)
    (hn : Clear A (-p) ∧ ¬ F (-p)) (i : Fin 3) :
    Clear A ((bal p t u m).shape i).head ∧ ¬ F ((bal p t u m).shape i).head := by
  obtain rfl | rfl | rfl := TwoColourTurn.three i
  · exact hp
  · exact h0
  · exact hn

/-- The ends stay. -/
theorem settle_stay (ho : CommonChirality o) (hopp : (o 2).rot = (o 0).rot + 3) (hp : p ≠ 0) (j0 : ¬ J 0) (j2 : ¬ J 2)
    {st : Fin 3 → Node} (h : Shy P ⟨wide 0, b, st⟩ o J F ⟨bal p none u m, fun _ => none⟩)
    (hd : (decision P (wide 0) (bal p none u m) 0 (o 0)).2 = .stay) (h1 : p ≠ b) (h2 : -p ≠ b) :
    settle P ⟨wide 0, b, st⟩ o ⟨bal p none u m, fun _ => none⟩ =
      ⟨bal p none ((decision P (wide 0) (bal p none u m) 0 (o 0)).1.getD u) m, fun _ => none⟩ ∧
    Shy P ⟨wide 0, b, st⟩ o J F
      ⟨bal p none ((decision P (wide 0) (bal p none u m) 0 (o 0)).1.getD u) m, fun _ => none⟩ := by
  have e := ends_bal (t := none) ho hopp hp hd h1 h2 st
  refine ⟨?_, ?_⟩
  · unfold settle
    rw [e]
    exact ite_eq_right (by simp [half, bal])
  · rw [← e]
    exact shy_both h j0 j2 (fun _ => rfl) (by rw [e]; exact bal_safe (h.clear 1) (h.clear 0) (h.clear 2))

/-- The ends go to `z` and `-z`. -/
theorem settle_go (ho : CommonChirality o) (hopp : (o 2).rot = (o 0).rot + 3) (hp : p ≠ 0) (j0 : ¬ J 0) (j2 : ¬ J 2)
    {st : Fin 3 → Node} (h : Shy P ⟨wide 0, b, st⟩ o J F ⟨bal p none u m, fun _ => none⟩)
    (hd : (decision P (wide 0) (bal p none u m) 0 (o 0)).2 = .toward z) (h1 : p ≠ b) (h2 : -p ≠ b)
    (hz : z ≠ 0) (z1 : z ≠ b) (z2 : -z ≠ b) (c1 : Clear (wide 0) z ∧ ¬ F z) (c2 : Clear (wide 0) (-z) ∧ ¬ F (-z)) :
    settle P ⟨wide 0, b, st⟩ o ⟨bal p none u m, fun _ => none⟩ =
      ⟨bal z none ((decision P (wide 0) (bal p none u m) 0 (o 0)).1.getD u) m, fun _ => none⟩ ∧
    Shy P ⟨wide 0, b, st⟩ o J F
      ⟨bal z none ((decision P (wide 0) (bal p none u m) 0 (o 0)).1.getD u) m, fun _ => none⟩ := by
  have e := ends_bal (t := some z) ho hopp hp hd h1 h2 st
  have hs := shy_both h j0 j2 (fun _ => rfl) (by rw [e]; exact bal_safe (h.clear 1) (h.clear 0) (h.clear 2))
  rw [e] at hs
  have hf : Fit p (some z) := ⟨hp, fun x hx => by cases hx; exact toward_next hd⟩
  have e2 := ends_in (P := P) (A := wide 0) (b := b) (st := st) (o := o) hf hz
    ((decision P (wide 0) (bal p none u m) 0 (o 0)).1.getD u) m z1 z2
  refine ⟨?_, ?_⟩
  · unfold settle
    rw [e, e2]
    exact ite_eq_left (by simp [half, bal, hz])
  · rw [← e2]
    exact shy_both hs j0 j2 (fun _ => rfl) (by rw [e2]; exact bal_safe (h.clear 1) c1 c2)

end Rounds

/-! ## The first hop -/

/-- At the straight start along `d` the middle particle, in the frame `τ`, recolours in place at its first look. -/
def Rec (P : Algo) (d τ : ZMod 6) (u : Fin (P.extra + 1)) : Prop :=
  (midSees P d τ 0).2 = .stay ∧ (midSees P d τ 0).1.getD 0 = u

section Hop
variable {P : Algo} {d σ τ : ZMod 6} {u : Fin (P.extra + 1)} {y b : Node} {F : Node → Prop}

theorem Rec.opp (h : Rec P d τ u) : Rec P d (τ + 3) u := by
  unfold Rec
  rw [mid_turn, h.1]
  exact ⟨rfl, h.2⟩

/-- The three contracted particles after the hop. The ends have colour `c`; a particle on the hole is dead. -/
def spread {c : ℕ} (y b : Node) (k m : Fin c) : Config c :=
  ⟨![⟨y, none⟩, ⟨0, none⟩, ⟨-y, none⟩], ![k, m, k], ![decide (y ≠ b), true, decide (-y ≠ b)]⟩

theorem spread_bal {c : ℕ} {k m : Fin c} (h1 : y ≠ b) (h2 : -y ≠ b) : spread y b k m = bal y none k m := by
  unfold spread bal
  rw [decide_eq_true h1, decide_eq_true h2]
  congr 1
  funext j
  obtain rfl | rfl | rfl := TwoColourTurn.three j <;> rfl

/-- **The first hop.** The middle particle has recoloured, both ends have looked, and both enter their nodes, one
after the other. The hole can be on one of these nodes. -/
theorem landed (hr : Rec P d τ u) (hy : (endSees P d σ 0 u).2 = .toward y) (oy : Out d y) (oy' : Out d (-y))
    (hb : ∀ i, line d i ≠ b) (hF : ∀ i, ¬ F (line d i)) (f1 : ¬ F y) (f2 : ¬ F (-y)) :
    Shy P ⟨wide 0, b, line d⟩ (frames σ τ) (fun _ => False) F
      ⟨spread y b ((endSees P d σ 0 u).1.getD 0) u, fun _ => none⟩ := by
  have hn := fit_home d (t := none) (Or.inl rfl)
  obtain ⟨e, he⟩ : ∃ e, y = -dirVec d + dirVec e := toward_next hy
  have by2 : Fresh.Box 2 y := by rw [he]; exact hop_box d e
  have s0 : Shy P ⟨wide 0, b, line d⟩ (frames σ τ) (fun _ => False) F ⟨bal (-dirVec d) none 0 0, fun _ => none⟩ := by
    rw [← initial_bal P (wide 0) b d]
    exact .start fun i => ⟨home_clear d i, hF i⟩
  have s1 := shy_mid (hb 1) s0 (fun h => h)
    (by rw [show frames σ τ 1 = ⟨τ, false⟩ from rfl, mid_eq, hr.1]; exact mv_stay rfl)
  rw [show frames σ τ 1 = ⟨τ, false⟩ from rfl, mid_eq, hr.2] at s1
  have b2 : - -dirVec d ≠ b := by rw [neg_neg]; exact hb 2
  have dd : decision P (wide 0) (bal (-dirVec d) none 0 u) 0 (frames σ τ 0) = endSees P d σ 0 u := end_eq P d σ 0 u
  have e1 := ends_bal (P := P) (o := frames σ τ) (t := some y) (frames_ok σ τ) rfl hn.ne (by rw [dd]; exact hy)
    (hb 0) b2 (line d)
  have s2 := shy_both s1 (fun h => h) (fun h => h) (fun _ => rfl)
    (by rw [e1]; exact bal_safe (s1.clear 1) (s1.clear 0) (s1.clear 2))
  rw [e1, dd] at s2
  have y0 : y ≠ 0 := (oy 1).symm
  have s3 := shy_turn s2 (i := 0) (fun h => h) rfl (a := (none, .stay)) (committed (by simp [bal]) _) (T := ⟨y, none⟩)
    (mv_in (p := -dirVec d) rfl (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact oy 0
      · exact oy 1
      · change - -dirVec d ≠ y
        rw [neg_neg]; exact oy 2) _) ⟨wide_clear by2, f1⟩
  have s4 := shy_turn s3 (i := 2) (fun h => h) (by simp [bal]) (a := (none, .stay)) (committed (by simp [bal]) _)
    (T := ⟨-y, none⟩) (mv_in (p := - -dirVec d) (by simp [bal]) (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · simpa using ne_neg y0
      · simpa [bal] using y0
      · simpa [bal, line] using oy' 2) _) ⟨wide_clear (Box_neg by2), f2⟩
  convert s4 using 2
  simp only [spread, Config.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;> obtain rfl | rfl | rfl := TwoColourTurn.three j <;> simp [bal]

end Hop

end TwoColourTurnHop

open TwoColourTurnHop

/-- **The survivors determine the hole**, in two runs of any length; the start nodes may differ. The frames, the
shapes, the colours and the pending decisions of the two survivors are the same. `P` is a walker that solves every
admitted world, with any number of colours. -/
theorem twoColourTurnHop_same (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {w w' : World} (hw : w.Admitted) (hw' : w'.Admitted) {o o' : Fin 3 → LocalOrientation}
    (ho : CommonChirality o) (ho' : CommonChirality o') {J J' : Fin 3 → Prop} {F F' : Node → Prop}
    {s s' : State (P.extra + 1)} (h : Shy P w o J F s) (h' : Shy P w' o' J' F' s') {k : Fin 3}
    (dk : s.cfg.alive k = false) (al : ∀ i, s'.cfg.alive i = s.cfg.alive i)
    (eq : ∀ i, i ≠ k → o' i = o i ∧ s'.cfg.shape i = s.cfg.shape i ∧ s'.cfg.colour i = s.cfg.colour i ∧
      s'.pending i = s.pending i) : w'.hole = w.hole := by
  obtain ⟨R, key⟩ := twoColourExact_walker_determined P hW
  obtain ⟨N, -, n2, hm⟩ := h.moves
  obtain ⟨N', -, n2', hm'⟩ := h'.moves
  obtain ⟨H, hH⟩ := in_box w.hole
  obtain ⟨H', hH'⟩ := in_box w'.hole
  obtain ⟨A, hA, -, big⟩ := room 0 ((N + H + R + 2) + (N' + H' + R + 2))
  obtain ⟨a1, a2, a3⟩ := world_ok (R := R) hw hA hH n2 hw.start_safe fun x hx =>
    big x (hx.mono (by push_cast; omega))
  obtain ⟨b1, b2, b3⟩ := world_ok (R := R) hw' hA hH' n2' hw'.start_safe fun x hx =>
    big x (hx.mono (by push_cast; omega))
  obtain ⟨r, t, hr, hor, ht⟩ := (reached_iff ho).1 (hm A w.hole o (fun _ _ => rfl) a3 (Or.inl rfl))
  obtain ⟨r', t', hr', hor', ht'⟩ := (reached_iff ho').1 (hm' A w'.hole o' (fun _ _ => rfl) b3 (Or.inl rfl))
  refine key ⟨A, w.hole, w.start⟩ ⟨A, w'.hole, w'.start⟩ a1 b1 (hS _ a1) (hS _ b1) rfl a2 b2 r r' hr hr' t t' k
    (by rw [ht]; exact dk) (fun x => by rw [ht, ht']; exact al x) fun x hx => ?_
  rw [ht, ht', hor, hor']
  exact eq x hx

section Main
variable (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
include hW hS

/-- **The first hop keeps the start colour.** Let `P` be a two-colour walker that solves every admitted world. At
the straight start along `d` the middle particle, in the frame `σ + 3`, takes the colour `u` in place, and end 0, in
the frame `σ`, then goes to a node `y` outside the row. Then this end keeps the start colour. Otherwise it and the
middle particle would be survivors of equal colour in opposite frames, with the hole on `-y`. -/
theorem twoColourTurnHop_keep (h2 : P.colours = 2) {d σ : ZMod 6} {u : Fin (P.extra + 1)} (hu : u ≠ 0) {y : Node}
    (hr : Rec P d (σ + 3) u) (hy : (endSees P d σ 0 u).2 = .toward y) (oy : Out d y) (oy' : Out d (-y)) :
    (endSees P d σ 0 u).1.getD 0 = 0 := by
  by_contra hc
  have hc := two_colours h2 hc hu
  obtain ⟨e, he⟩ : ∃ e, y = -dirVec d + dirVec e := toward_next hy
  have by2 : Fresh.Box 2 y := by rw [he]; exact hop_box d e
  have y0 : y ≠ 0 := (oy 1).symm
  have s := landed (b := -y) (F := fun _ => False) hr hy oy oy' oy' (fun _ h => h) (fun h => h) fun h => h
  have := twoColourTurnAbout_apart P hW hS (row_admitted ((Box_neg by2).mono (by norm_num)) oy') (frames_ok _ _) s
    (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (Or.inr rfl) (by simp [spread])
    (by simpa [spread] using ne_neg y0) rfl (p := y) (q := 0) rfl rfl rfl rfl hc
  have h1 := congrArg Prod.fst this
  have h2 := congrArg Prod.snd this
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero] at h1 h2
  exact y0 (Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega))

/-- **No second hop to a new node.** As in `twoColourTurnHop_keep`, for any number of colours and any frame `τ` of
the middle particle; the first hop keeps the start colour. Then end 0, on `y`, does not go on to a node that
nobody has visited. The hole can be on `y`, or on this node, and the survivors are the same. -/
theorem twoColourTurnHop_second {d σ τ : ZMod 6} {u : Fin (P.extra + 1)} {y z : Node}
    (hr : Rec P d τ u) (hy : (endSees P d σ 0 u).2 = .toward y) (oy : Out d y) (oy' : Out d (-y))
    (hc : (endSees P d σ 0 u).1.getD 0 = 0)
    (hz : (decision P (wide 0) (bal y none 0 u) 0 ⟨σ, false⟩).2 = .toward z) : ¬ New d y z := by
  intro nz
  obtain ⟨e, he⟩ : ∃ e, y = -dirVec d + dirVec e := toward_next hy
  obtain ⟨f, hf⟩ : ∃ f, z = y + dirVec f := toward_next hz
  have by2 : Fresh.Box 2 y := by rw [he]; exact hop_box d e
  have bz : Fresh.Box 3 z := by rw [hf]; exact by2.add f
  have y0 : y ≠ 0 := (oy 1).symm
  have n1 : -y ≠ y := (ne_neg y0).symm
  obtain ⟨⟨-, z0, -⟩, z1, z2⟩ := id nz
  have s := landed (b := y) (F := fun _ => False) hr hy oy oy' oy (fun _ h => h) (fun h => h) fun h => h
  have t := landed (b := z) (F := fun _ => False) hr hy oy oy' nz.out (fun _ h => h) (fun h => h) fun h => h
  rw [hc] at s t
  rw [spread_bal z1.symm z2.symm] at t
  have hd : decision P (wide 0) (bal y none 0 u) 0 (frames σ τ 0) =
      ((decision P (wide 0) (bal y none 0 u) 0 ⟨σ, false⟩).1, .toward z) := Prod.ext rfl hz
  have t1 := shy_turn t (i := 0) (fun h => h) rfl hd (T := ⟨y, some z⟩)
    (mv_go rfl ⟨f, hf⟩ (fun j _ h => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j <;> exact nomatch h.2) fun j _ h => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j <;> exact nomatch h.2) (t.clear 0)
  have t2 := shy_turn t1 (i := 0) (fun h => h) (by simpa using z1.symm) (a := (none, .stay)) (committed (by simp) _)
    (T := ⟨z, none⟩) (mv_in (p := y) (by simp) (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · simpa using z1.symm
      · simpa [bal] using z0.symm
      · simpa [bal] using z2.symm) _) ⟨clear_box (bz.mono (by norm_num)), fun h => h⟩
  refine z1 (twoColourTurnHop_same P hW hS (row_admitted (by2.mono (by norm_num)) oy)
    (row_admitted (bz.mono (by norm_num)) nz.out) (frames_ok _ _) (frames_ok _ _) s t2 (k := 0)
    (by simp [spread]) (fun i => ?_) fun i hi => ?_)
  · obtain rfl | rfl | rfl := TwoColourTurn.three i <;> simp [spread, bal, n1]
  · obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact absurd rfl hi
    · exact ⟨rfl, by simp [spread, bal], by simp [spread, bal], rfl⟩
    · exact ⟨rfl, by simp [spread, bal], by simp [spread, bal], rfl⟩

/-- **After the first hop an end that stays keeps its colour**, if it does not see the other end. Same argument as
`twoColourTurnHop_keep`, one look later. -/
theorem twoColourTurnHop_rests (h2 : P.colours = 2) {d σ : ZMod 6} {u : Fin (P.extra + 1)} (hu : u ≠ 0) {y : Node}
    (hr : Rec P d (σ + 3) u) (hy : (endSees P d σ 0 u).2 = .toward y) (oy : Out d y) (oy' : Out d (-y))
    (far : ¬ Near y (-y)) (hz : (decision P (wide 0) (bal y none 0 u) 0 ⟨σ, false⟩).2 = .stay) :
    (decision P (wide 0) (bal y none 0 u) 0 ⟨σ, false⟩).1.getD 0 = 0 := by
  by_contra hc
  have hc := two_colours h2 hc hu
  obtain ⟨e, he⟩ : ∃ e, y = -dirVec d + dirVec e := toward_next hy
  have by2 : Fresh.Box 2 y := by rw [he]; exact hop_box d e
  have y0 : y ≠ 0 := (oy 1).symm
  have s := landed (b := -y) (F := fun _ => False) hr hy oy oy' oy' (fun _ h => h) (fun h => h) fun h => h
  rw [twoColourTurnHop_keep P hW hS h2 hu hr hy oy oy'] at s
  have a0 : decide (y ≠ -y) = true := decide_eq_true (ne_neg y0)
  have hd : decision P (wide 0) (spread y (-y) 0 u) 0 (frames σ (σ + 3) 0) =
      decision P (wide 0) (bal y none 0 u) 0 ⟨σ, false⟩ := by
    unfold spread
    rw [a0]
    exact end_alone far 0 0 0 u _ _
  have t := shy_turn s (i := 0) (fun h => h) (by simpa [spread] using ne_neg y0) hd (T := ⟨y, none⟩)
    (by rw [hz]; exact mv_stay rfl) (s.clear 0)
  have := twoColourTurnAbout_apart P hW hS (row_admitted ((Box_neg by2).mono (by norm_num)) oy') (frames_ok _ _) t
    (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (Or.inr rfl) (by simp [spread])
    (by simpa using ne_neg y0) (by simp [spread]) (p := y) (q := 0) (by simp) (by simp [spread]) rfl rfl
    (by simpa [spread] using hc)
  have h1 := congrArg Prod.fst this
  have h2 := congrArg Prod.snd this
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero] at h1 h2
  exact y0 (Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega))

/-- **The hop along the ring is impossible.** If the ends hop to the next node of the ring about the middle particle
(`j = 1` or `j = 5`), they see the same picture on the next row and go on to a third new node. -/
theorem twoColourTurnHop_ring (h2 : P.colours = 2) {d ρ j : ZMod 6} {u : Fin (P.extra + 1)} (hu : u ≠ 0)
    (hr : Rec P d ρ u) (hy : ∀ σ, (endSees P d σ 0 u).2 = .toward (hopTo d j)) (oy : Out d (hopTo d j))
    (oy' : Out d (-hopTo d j)) : j ≠ 1 ∧ j ≠ 5 := by
  have hc := twoColourTurnHop_keep P hW hS h2 hu hr.opp (hy ρ) oy oy'
  obtain ⟨g1, g2, g3, g4⟩ := hop_ring d
  constructor
  · rintro rfl
    refine twoColourTurnHop_second P hW hS hr (hy ρ) oy oy' hc ?_ g3
    rw [g1, end_eq]
    exact_mod_cast hop_rows hy 5 ρ
  · rintro rfl
    refine twoColourTurnHop_second P hW hS hr (hy ρ) oy oy' hc ?_ g4
    rw [g2, end_eq]
    exact_mod_cast hop_rows hy 1 ρ

end Main

/-! ## The ends leave the ring -/

namespace TwoColourTurnHop

section Away
variable {P : Algo} {d j σ : ZMod 6} {u : Fin (P.extra + 1)}

/-- With colour `0` of the middle particle, an end on `hopTo d j` does not go to a new node. -/
def Tame (P : Algo) (d j σ : ZMod 6) : Prop :=
  ∀ z, (decision P (wide 0) (bal (hopTo d j) none 0 0) 0 ⟨σ, false⟩).2 = .toward z → ¬ New d (hopTo d j) z

/-- What holds between two rounds: the ends are at home with the start colour, or on the nodes of the first hop. -/
def Kept (P : Algo) (d j σ : ZMod 6) (u : Fin (P.extra + 1)) (p : Node) (v m : Fin (P.extra + 1)) : Prop :=
  p = -dirVec d ∧ v = 0 ∨ p = hopTo d j ∧ (Tame P d j σ ∨ v = 0 ∧ m = u)

/-- **When the middle particle leaves.** The ends hop to nodes outside the ring. In the run of `sched`, all in the
frame `σ` or its opposite, the middle particle first expands when the ends are there, and toward a start node. -/
theorem leaves_home (h2 : P.colours = 2) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (hj : j = 2 ∨ j = 3 ∨ j = 4) (hu : u ≠ 0) (hr : Rec P d σ u)
    (he : (endSees P d σ 0 0).2 = .stay ∧ (endSees P d σ 0 0).1.getD 0 = 0)
    (hy : (endSees P d σ 0 u).2 = .toward (hopTo d j)) (oy : Out d (hopTo d j)) (oy' : Out d (-hopTo d j))
    {x : Node} (hx : (midSees P d σ u).2 = .toward x) (x1 : x ≠ -dirVec d) (x2 : x ≠ dirVec d) :
    ∃ v m x', Shy P (ground 0 d) (frames σ σ) (fun _ => False) (New d (hopTo d j))
        ⟨bal (hopTo d j) none v m, fun _ => none⟩ ∧
      (decision P (wide 0) (bal (hopTo d j) none v m) 1 ⟨σ, false⟩).2 = .toward x' ∧
      (x' = -dirVec d ∨ x' = dirVec d) := by
  classical
  obtain ⟨far, nbr, ring⟩ := hop_far d j hj
  generalize hyy : hopTo d j = y at *
  have by2 : Fresh.Box 2 y := by rw [← hyy]; exact hop_box d _
  have y0 : y ≠ 0 := (oy 1).symm
  have ho := frames_ok σ σ
  have adm := ground_ok d
  have hn := fit_home d (t := none) (Or.inl rfl)
  have ny : ¬ New d y y := fun h => h.2.1 rfl
  have ny' : ¬ New d y (-y) := fun h => h.2.2 rfl
  have nl := not_new_line d y
  have hc : (endSees P d σ 0 u).1.getD 0 = 0 := twoColourTurnHop_keep P hW hS h2 hu hr.opp hy oy oy'
  have hb1 : -dirVec d ≠ ((0, 5) : Node) := box_ne ((line_box d 0).mono (by norm_num))
  have hb2 : - -dirVec d ≠ ((0, 5) : Node) := by
    rw [neg_neg]; exact box_ne ((line_box d 2).mono (by norm_num))
  have hb3 : y ≠ ((0, 5) : Node) := box_ne (by2.mono (by norm_num))
  have hb4 : -y ≠ ((0, 5) : Node) := box_ne ((Box_neg by2).mono (by norm_num))
  have nl2 : ¬ New d y (- -dirVec d) := by rw [neg_neg]; exact nl 2
  have cl2 : Clear (wide 0) (- -dirVec d) := by rw [neg_neg]; exact home_clear d 2
  -- the ends never come home with the other colour
  have no1 : ∀ {m}, ¬ Shy P (ground 0 d) (frames σ σ) (fun _ => False) (New d y)
      ⟨bal (-dirVec d) none u m, fun _ => none⟩ := by
    intro m h
    obtain ⟨f, hf⟩ : ∃ f, x = 0 + dirVec f := toward_next hx
    rw [zero_add] at hf
    have nx : New d y x := by
      rw [hf] at x1 x2 ⊢
      exact ((ring f).resolve_left x1).resolve_left x2
    refine (twoColourTurnAbout_hop P hW hS adm ho h (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)
      (Or.inr rfl) (fun h => h) (fun _ => rfl) (fun _ => rfl) rfl rfl rfl
      ((congrArg Prod.snd (mid_eq P d σ u m)).trans hx) nx).elim (fun h => h rfl) fun h => ?_
    rw [add_neg_cancel] at h
    exact ne_neg nx.1.2.1 (eq_neg_of_add_eq_zero_left h)
  -- the decision of an end on its new node
  have own : ∀ v m, decision P (wide 0) (bal y none v m) 0 (frames σ σ 0) =
      decision P (wide 0) (bal y none 0 m) 0 ⟨σ, false⟩ := fun v m => end_alone far v v 0 m true _
  have second : ∀ z, (decision P (wide 0) (bal y none 0 u) 0 ⟨σ, false⟩).2 = .toward z → ¬ New d y z := fun z hz =>
    twoColourTurnHop_second P hW hS hr hy oy oy' hc hz
  -- one round of the ends
  have round : ∀ p v m, Kept P d j σ u p v m →
      Shy P (ground 0 d) (frames σ σ) (fun _ => False) (New d y) ⟨bal p none v m, fun _ => none⟩ →
      ∃ p' v', Kept P d j σ u p' v' m ∧ settle P (ground 0 d) (frames σ σ) ⟨bal p none v m, fun _ => none⟩ =
        ⟨bal p' none v' m, fun _ => none⟩ ∧
        Shy P (ground 0 d) (frames σ σ) (fun _ => False) (New d y) ⟨bal p' none v' m, fun _ => none⟩ := by
    intro p v m hk hs
    rcases hk with ⟨rfl, rfl⟩ | ⟨hp, hk⟩
    · have dd : decision P (wide 0) (bal (-dirVec d) none 0 m) 0 (frames σ σ 0) = endSees P d σ 0 m := end_eq P d σ 0 m
      by_cases hm : m = 0
      · subst hm
        obtain ⟨e1, e2⟩ := settle_stay ho rfl hn.ne (fun h => h) (fun h => h) hs (by rw [dd]; exact he.1) hb1 hb2
        rw [dd, he.2] at e1 e2
        exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, e1, e2⟩
      · obtain rfl := two_colours h2 hm hu
        obtain ⟨e1, e2⟩ := settle_go ho rfl hn.ne (fun h => h) (fun h => h) hs (by rw [dd]; exact hy) hb1 hb2 y0 hb3 hb4
          ⟨wide_clear by2, ny⟩ ⟨wide_clear (Box_neg by2), ny'⟩
        rw [dd, hc] at e1 e2
        exact ⟨_, _, Or.inr ⟨hyy.symm, Or.inr ⟨rfl, rfl⟩⟩, e1, e2⟩
    · obtain rfl : p = y := hp.trans hyy
      have tame : ∀ z, (decision P (wide 0) (bal p none 0 m) 0 ⟨σ, false⟩).2 = .toward z → ¬ New d p z := by
        by_cases hm : m = 0
        · subst hm
          have := hk.resolve_right fun h => hu h.2.symm
          unfold Tame at this
          rwa [hyy] at this
        · obtain rfl := two_colours h2 hm hu
          exact second
      cases hd : (decision P (wide 0) (bal p none 0 m) 0 ⟨σ, false⟩).2 with
      | stay =>
        obtain ⟨e1, e2⟩ := settle_stay ho rfl y0 (fun h => h) (fun h => h) hs (by rw [own]; exact hd) hb3 hb4
        rw [own] at e1 e2
        refine ⟨_, _, Or.inr ⟨hyy.symm, hk.imp_right ?_⟩, e1, e2⟩
        rintro ⟨rfl, rfl⟩
        exact ⟨twoColourTurnHop_rests P hW hS h2 hu hr.opp hy oy oy' far hd, rfl⟩
      | toward z =>
        obtain ⟨f, hf⟩ : ∃ f, z = p + dirVec f := toward_next hd
        obtain rfl : z = -dirVec d := by
          rw [hf]
          exact (nbr f).1.resolve_right fun h => tame z hd (by rw [hf]; exact h)
        obtain ⟨e1, e2⟩ := settle_go ho rfl y0 (fun h => h) (fun h => h) hs (by rw [own]; exact hd) hb3 hb4 hn.ne hb1 hb2
          ⟨home_clear d 0, nl 0⟩ ⟨cl2, nl2⟩
        refine ⟨_, _, Or.inl ⟨rfl, ?_⟩, e1, e2⟩
        by_contra h0
        rw [two_colours h2 h0 hu] at e2
        exact no1 e2
  -- the first expansion of the middle particle
  have adm2 : ∀ b, b = ((0, 5) : Node) ∨ b = (0, 6) → (⟨wide 0, b, line d⟩ : World).Admitted := by
    intro b hb
    refine wide_admitted 0 d (by rcases hb with rfl | rfl <;> norm_num [Fresh.Box]) fun i he => ?_
    have := line_box d i
    rw [he] at this
    rcases hb with rfl | rfl <;> norm_num [Fresh.Box] at this
  obtain ⟨n0, p0, t0, u0, m0, x0, -, -, -, hgo, -, hd⟩ := first_expansion hW ho rfl 0 d fun b hb => hS _ (adm2 b hb)
  have ex : ∃ n, ∃ x, (decision P (wide 0) (settle P (ground 0 d) (frames σ σ) (sig P (ground 0 d) (frames σ σ) n)).cfg
      1 (frames σ σ 1)).2 = .toward x := by
    refine ⟨n0, x0, ?_⟩
    rw [← go_eight (go_sig (P := P) (w := ground 0 d) (o := frames σ σ) n0), hgo]; exact hd
  obtain ⟨n, ⟨x', hx'⟩, hmin⟩ : ∃ n, (∃ x, (decision P (wide 0) (settle P (ground 0 d) (frames σ σ)
      (sig P (ground 0 d) (frames σ σ) n)).cfg 1 (frames σ σ 1)).2 = .toward x) ∧ ∀ k < n, ¬ ∃ x, (decision P (wide 0)
        (settle P (ground 0 d) (frames σ σ) (sig P (ground 0 d) (frames σ σ) k)).cfg 1 (frames σ σ 1)).2 = .toward x :=
    ⟨Nat.find ex, Nat.find_spec ex, fun k hk => Nat.find_min ex hk⟩
  have inv : ∀ k ≤ n, ∃ p v m, Kept P d j σ u p v m ∧ sig P (ground 0 d) (frames σ σ) k = ⟨bal p none v m, fun _ => none⟩ ∧
      Shy P (ground 0 d) (frames σ σ) (fun _ => False) (New d y) ⟨bal p none v m, fun _ => none⟩ := by
    intro k
    induction k with
    | zero =>
      refine fun _ => ⟨-dirVec d, 0, 0, Or.inl ⟨rfl, rfl⟩, initial_bal P _ _ d, ?_⟩
      rw [← initial_bal P (wide 0) (0, 5) d]
      exact .start fun i => ⟨home_clear d i, nl i⟩
    | succ k ih =>
      intro hk
      obtain ⟨p, v, m, hK, hs, hY⟩ := ih (by omega)
      obtain ⟨p', v', hK', s8, hY'⟩ := round p v m hK hY
      have hst : (decision P (wide 0) (bal p' none v' m) 1 (frames σ σ 1)).2 = .stay := by
        have := hmin k (by omega)
        rw [hs, s8] at this
        cases h : (decision P (wide 0) (bal p' none v' m) 1 (frames σ σ 1)).2 with
        | stay => rfl
        | toward x => exact absurd ⟨x, h⟩ this
      obtain ⟨c, hc⟩ : ∃ c, decision P (wide 0) (bal p' none v' m) 1 (frames σ σ 1) = (c, .stay) := ⟨_, Prod.ext rfl hst⟩
      have hY'' := shy_mid (show (0 : Node) ≠ (0, 5) by decide) hY' (fun h => h) (by rw [hst]; exact mv_stay rfl)
      rw [hc] at hY''
      refine ⟨p', v', c.getD m, ?_, ?_, hY''⟩
      · rcases hK' with h | ⟨hp, h | ⟨rfl, rfl⟩⟩
        · exact Or.inl h
        · exact Or.inr ⟨hp, Or.inl h⟩
        · refine Or.inr ⟨hp, ?_⟩
          by_cases h0 : c.getD m = 0
          · -- the middle particle has the start colour again, like the ends
            left
            intro z hz nz
            rw [hyy] at hz nz
            obtain rfl : p' = y := hp.trans hyy
            obtain ⟨f, hf⟩ : ∃ f, z = p' + dirVec f := toward_next hz
            simp only at hY''
            rw [h0] at hY''
            refine (twoColourTurnAbout_hop P hW hS adm ho hY'' (i := 1) (j := 2) (k := 0) (by decide) (by decide)
              (by decide) (Or.inr rfl) (fun h => h) (fun _ => rfl) (fun _ => rfl) rfl rfl rfl hz nz).elim
              (fun h => h rfl) fun h => ?_
            rw [hf] at h
            exact (nbr f).2 h
          · exact Or.inr ⟨rfl, two_colours h2 h0 hu⟩
      · rw [sig, hs, s8]; exact mid_round hc (line d) (by decide)
  obtain ⟨p, v, m, hK, hs, hY⟩ := inv n le_rfl
  obtain ⟨p', v', hK', s8, hY'⟩ := round p v m hK hY
  rw [hs, s8] at hx'
  rcases hK' with ⟨rfl, rfl⟩ | ⟨hp, -⟩
  · exfalso
    have := (congrArg Prod.snd (mid_eq P d σ 0 m)).symm.trans hx'
    rw [hr.1] at this
    exact nomatch this
  · obtain rfl : p' = y := hp.trans hyy
    refine ⟨v', m, x', hY', hx', ?_⟩
    obtain ⟨f, hf⟩ : ∃ f, x' = 0 + dirVec f := toward_next hx'
    rw [zero_add] at hf
    have h3 := ring f
    rw [← hf] at h3
    rcases h3 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      refine (twoColourTurnAbout_hop P hW hS adm ho hY' (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)
        (Or.inr rfl) (fun h => h) (fun _ => rfl) (fun _ => rfl) rfl rfl rfl hx' h).elim (fun h => h rfl) fun h' => ?_
      rw [add_neg_cancel] at h'
      exact ne_neg h.1.2.1 (eq_neg_of_add_eq_zero_left h')

/-- **An end with a free way.** All are contracted, no decision is pending, and particle `i`, alone, would walk over
two new nodes without seeing anybody. Then `P` does not solve every admitted world. -/
theorem walks_off {δ : ZMod 6} (hδ : (P.rule (seesNobody _)).2 = .expand δ)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w) {w : World} (hw : w.Admitted) {o : Fin 3 → LocalOrientation}
    (ho : CommonChirality o) {J : Fin 3 → Prop} {y : Node} {C : Config (P.extra + 1)}
    (hs : Shy P w o J (New d y) ⟨C, fun _ => none⟩) (al : ∀ i, C.alive i = true) (hst : w.start = line d) {i : Fin 3}
    {p a b : Node} {f : ZMod 6} (hf : (o i).toGlobal δ = f) (hi : C.shape i = ⟨p, none⟩)
    (oth : ∀ k, k ≠ i → (C.shape k).head = a ∨ (C.shape k).head = b) (way : Way d y p a b f) : False := by
  obtain ⟨R, lone⟩ := twoColourFollow_lone P hδ
  obtain ⟨N, n1, n2, hm⟩ := hs.moves
  obtain ⟨H, hH⟩ := in_box p
  obtain ⟨A, hA, -, big⟩ := room 0 (N + (H + 2) + (R + 2) + 2)
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, c1, c2⟩ := way
  have bx : ∀ k ≤ 2, Fresh.Box (H + 2 : ℕ) (p + k • dirVec f) := by
    intro k hk
    have h1 := mult_box f k
    simp only [Fresh.Box, Prod.fst_add, Prod.snd_add] at h1 hH ⊢
    push_cast; omega
  refine lone A w.start o i p (dirVec f) 1 2 C ho (by rw [hf]) (by omega) (by omega) (fun h hh => ?_) (al i) hi
    fun k hk => ⟨fun v hv => big _ ?_, fun x hx => ?_⟩
  · obtain ⟨nh, bh⟩ : New d y h ∧ Fresh.Box (H + 2 : ℕ) h := by
      rcases hh with rfl | rfl
      · exact ⟨by rw [one_nsmul]; exact c1, bx 1 (by omega)⟩
      · exact ⟨c2, bx 2 le_rfl⟩
    obtain ⟨w1, w2, w3⟩ := world_ok (R := R + 2) hw hA bh n2 (fun x => by rw [hst]; exact nh.out x) big
    exact ⟨w1, hS _ w1, fun x hx => w2 x (hx.mono (by push_cast; omega)),
      hm A h o (fun _ _ => rfl) w3 (Or.inr ⟨al, Or.inl nh⟩)⟩
  · have := bx k (by omega)
    simp only [Fresh.Box, Prod.fst_add, Prod.snd_add] at this hv ⊢
    push_cast at this ⊢; omega
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · rw [zero_nsmul, add_zero]
      rcases oth x hx with h | h <;> rw [h]
      · exact a0
      · exact b0
    · rw [one_nsmul]
      rcases oth x hx with h | h <;> rw [h]
      · exact a1
      · exact b1

end Away

end TwoColourTurnHop

/-- **The ends do not leave the ring.** Let `P` be a two-colour walker that solves every admitted world, with
`Turned P d ρ u`, whose middle particle in the frame `ρ` recolours at its first look at the straight start along `d`.
Then the ends do not hop to `-dirVec d + dirVec (d + j)` with `j = 2, 3, 4`. -/
theorem twoColourTurnHop_outward (P : Algo) (h2 : P.colours = 2) (hW : Walks P)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w) {d ρ j : ZMod 6} {u : Fin (P.extra + 1)} (hu : u ≠ 0)
    (hr : Rec P d ρ u) (he : ∀ σ, (endSees P d σ 0 0).2 = .stay ∧ (endSees P d σ 0 0).1.getD 0 = 0)
    (hy : ∀ σ, (endSees P d σ 0 u).2 = .toward (hopTo d j)) (oy : Out d (hopTo d j)) (oy' : Out d (-hopTo d j))
    {x : Node} (hx : (midSees P d ρ u).2 = .toward x) (x1 : x ≠ -dirVec d) (x2 : x ≠ dirVec d) :
    ¬ (j = 2 ∨ j = 3 ∨ j = 4) := by
  intro hj
  obtain ⟨δ, hδ⟩ := id hW
  obtain ⟨s, hs, way1, way2⟩ := way_out d j (ρ + δ) hj
  -- the frame in which the way is free
  obtain ⟨hr', x', hx', x1', x2'⟩ : Rec P d (ρ + s) u ∧ ∃ x', (midSees P d (ρ + s) u).2 = .toward x' ∧
      x' ≠ -dirVec d ∧ x' ≠ dirVec d := by
    rcases hs with rfl | rfl
    · rw [add_zero]; exact ⟨hr, x, hx, x1, x2⟩
    · refine ⟨hr.opp, -x, ?_, fun h => x2 (neg_injective h), fun h => x1 (by rw [← h, neg_neg])⟩
      rw [mid_turn, hx]
      exact congrArg _ (zero_sub x)
  obtain ⟨v, m, z, hY, hz, zz⟩ := leaves_home h2 hW hS hj hu hr' (he _) (hy _) oy oy' hx' x1' x2'
  obtain ⟨c, hc⟩ : ∃ c, decision P (wide 0) (bal (hopTo d j) none v m) 1 (frames (ρ + s) (ρ + s) 1) = (c, .toward z) :=
    ⟨_, Prod.ext rfl hz⟩
  have z0 : z ≠ 0 := by
    rcases zz with rfl | rfl
    · exact neg_ne_zero.2 (Fresh.dirVec_ne d)
    · exact Fresh.dirVec_ne d
  have zy : hopTo d j ≠ z ∧ -hopTo d j ≠ z := by
    rcases zz with rfl | rfl
    · exact ⟨(oy 0).symm, (oy' 0).symm⟩
    · exact ⟨(oy 2).symm, (oy' 2).symm⟩
  have nz : Clear (wide 0) z ∧ ¬ New d (hopTo d j) z := by
    rcases zz with rfl | rfl
    · exact ⟨home_clear d 0, not_new_line d _ 0⟩
    · exact ⟨home_clear d 2, not_new_line d _ 2⟩
  have zb : z ≠ ((0, 5) : Node) := by
    rcases zz with rfl | rfl
    · exact box_ne ((line_box d 0).mono (by norm_num))
    · exact box_ne ((line_box d 2).mono (by norm_num))
  have t1 := shy_turn hY (i := 1) (fun h => h) rfl hc (T := ⟨0, some z⟩)
    (mv_go rfl (toward_next hz) (fun j _ h => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j <;> exact nomatch h.2) fun j _ h => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j <;> exact nomatch h.2) (hY.clear 1)
  have t2 := shy_turn t1 (i := 1) (fun h => h) (by simpa using show (0 : Node) ≠ (0, 5) by decide) (a := (none, .stay)) (committed (by simp) _)
    (T := ⟨z, none⟩) (mv_in (p := 0) (by simp) (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · simpa [bal] using zy.1
      · simpa using z0.symm
      · simpa [bal] using zy.2) _) nz
  have al : ∀ i : Fin 3, (Function.update (Function.update (bal (hopTo d j) none v m).alive 1
      (decide ((⟨0, some z⟩ : Silbot.Shape).head ≠ (0, 5)))) 1
      (decide ((⟨z, none⟩ : Silbot.Shape).head ≠ (0, 5)))) i = true := by
    intro i
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · rfl
    · simpa using zb
    · rfl
  rcases zz with rfl | rfl
  · -- end 2 is left behind
    refine walks_off hδ hS (ground_ok d) (frames_ok _ _) t2 al rfl (i := 2) (f := ρ + δ + s + 3) ?_
      (p := -hopTo d j) (by simp [bal]) (a := -dirVec d) (b := hopTo d j) (fun k hk => ?_) way2
    · change ρ + s + 3 + δ = _; ring
    · obtain rfl | rfl | rfl := TwoColourTurn.three k
      · exact Or.inr rfl
      · exact Or.inl (by simp)
      · exact absurd rfl hk
  · -- end 0 is left behind
    refine walks_off hδ hS (ground_ok d) (frames_ok _ _) t2 al rfl (i := 0) (f := ρ + δ + s) ?_
      (p := hopTo d j) (by simp [bal]) (a := dirVec d) (b := -hopTo d j) (fun k hk => ?_) way1
    · change ρ + s + δ = _; ring
    · obtain rfl | rfl | rfl := TwoColourTurn.three k
      · exact absurd rfl hk
      · exact Or.inl (by simp)
      · exact Or.inr (by simp [bal])

/-- **The recolour split is impossible.** Let `P` be a two-colour walker that solves every admitted world. If the
middle particle, in the frame `ρ`, goes to a free node when it sees contracted ends of colour `u` on `-dirVec d` and
`dirVec d`, then at its first look at the straight start along `d`, in the frame `ρ`, it pushes an end. -/
theorem twoColourTurnHop_push (P : Algo) (h2 : P.colours = 2) (hW : Walks P)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w) {d ρ : ZMod 6} {u : Fin (P.extra + 1)} {x : Node}
    (hd : (midSees P d ρ u).2 = .toward x) (x1 : x ≠ -dirVec d) (x2 : x ≠ dirVec d) :
    ∃ y, (midSees P d ρ 0).2 = .toward y ∧ (y = -dirVec d ∨ y = dirVec d) := by
  have T := twoColourTurnHome_split P h2 hW hS hd x1 x2
  refine (T.mid ρ).resolve_right fun hr => ?_
  obtain ⟨y, oy, hy⟩ := T.hop hr.1
  obtain ⟨e, he⟩ : ∃ e, y = -dirVec d + dirVec e := toward_next (hy 0)
  obtain ⟨j, rfl⟩ : ∃ j, e = d + j := ⟨e - d, by ring⟩
  obtain rfl : y = hopTo d j := he
  have oy' : Out d (-hopTo d j) := fun i h => by
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact oy 2 (neg_injective h)
    · exact oy 1 (neg_injective (neg_zero.trans h))
    · exact oy 0 (by rw [← neg_neg (hopTo d j), ← h]; rfl)
  have r := twoColourTurnHop_ring P hW hS h2 T.colour hr hy oy oy'
  have r' := twoColourTurnHop_outward P h2 hW hS T.colour hr T.ends hy oy oy' hd x1 x2
  have r0 : j ≠ 0 := by
    rintro rfl
    exact oy 1 (by simp [hopTo, line])
  have all : ∀ j : ZMod 6, j = 0 ∨ j = 1 ∨ j = 5 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
  rcases all j with h | h | h | h
  · exact r0 h
  · exact r.1 h
  · exact r.2 h
  · exact r' h

/-- **What is left of the 60 degree turn, two colours.** Let `P` be a two-colour walker that solves every admitted
world. Take a straight start along `d` whose ends have opposite frames. In some admissible run the middle particle
expands; when it does so first, the ends are at `p` and `-p`, both of colour `u`, contracted (`q = none`) or expanded
toward it (`q = some 0`), it goes to `x`, and one of these holds:
* it is a push;
* the ends are not next to the middle particle;
* the ends are contracted on `-dirVec e` and `dirVec e`, `Turned P e ρ u` for the frame `ρ` of the middle particle,
  and at its first look at the straight start along `e`, in the frame `ρ`, the middle particle pushes an end;
* the ends push from there, and `Pushed P e σ v m u` for the frame `σ` of end 0 and the colour `v` that the ends had
  before. -/
theorem twoColourTurnHop_turn (P : Algo) (h2 : P.colours = 2) (hW : Walks P)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w) (d : ZMod 6) {o : Fin 3 → LocalOrientation}
    (ho : CommonChirality o) (hopp : (o 2).rot = (o 0).rot + 3) :
    ∃ w r t p x q u m, FirstMove P d o w r t p x ∧ states P w r t = ⟨bal p q u m, fun _ => none⟩ ∧
      ((x = p ∨ x = -p) ∨ (¬ ∃ e, p = dirVec e) ∨
        ∃ e, p = -dirVec e ∧ (q = none ∧ Turned P e (o 1).rot u ∧
            (∃ y, (midSees P e (o 1).rot 0).2 = .toward y ∧ (y = -dirVec e ∨ y = dirVec e)) ∨
          q = some 0 ∧ ∃ v, Pushed P e (o 0).rot v m u)) := by
  have adm : ∀ b, b = ((0, 5) : Node) ∨ b = (0, 6) → (⟨wide 0, b, line d⟩ : World).Admitted := by
    intro b hb
    refine wide_admitted 0 d (by rcases hb with rfl | rfl <;> norm_num [Fresh.Box]) fun i he => ?_
    have := line_box d i
    rw [he] at this
    rcases hb with rfl | rfl <;> norm_num [Fresh.Box] at this
  obtain ⟨n, p, t, u, m, x, hf, ht, hgo, hcalm, hd, hl⟩ := first_look hW ho hopp d fun b hb => hS _ (adm b hb)
  have hst : ∀ v, states P (ground 0 d) ⟨sched P (ground 0 d) o, o⟩ v = play P o 0 d v := states_go _
  have hT := (hst (10 * n + 8)).trans hgo
  have F : FirstMove P d o (ground 0 d) ⟨sched P (ground 0 d) o, o⟩ (10 * n + 8) p x := by
    refine ⟨adm _ (Or.inl rfl), rfl, sched_plays.admissible ho, rfl, sched_at n 8 (by omega), fun i => ?_,
      fun v hv => ?_, ?_, ?_, ?_, hf.ne, ?_⟩
    · rw [hT]; exact ⟨rfl, rfl⟩
    · rw [hst]; exact (hcalm v hv).1
    · rintro y ⟨v, hv, j, rfl⟩
      rw [hst]; exact (hcalm v hv).2 j
    · rw [hT]; rfl
    · rw [hT]; rfl
    · rw [hT]; exact hd
  refine ⟨_, _, _, p, x, t, u, m, F, hT, ?_⟩
  by_cases push : x = p ∨ x = -p
  · exact Or.inl push
  by_cases ring : ∃ e, p = dirVec e
  swap
  · exact Or.inr (Or.inl ring)
  obtain ⟨e', he'⟩ := ring
  obtain ⟨e, rfl⟩ : ∃ e, p = -dirVec e := ⟨e' + 3, by rw [dirVec_add_three, neg_neg]; exact he'⟩
  obtain ⟨x1, x2⟩ := not_or.1 push
  rw [neg_neg] at x2
  refine Or.inr (Or.inr ⟨e, rfl, ?_⟩)
  rcases ht with rfl | rfl
  · rw [oriented (ho 1), mid_eq] at hd
    exact Or.inl ⟨rfl, twoColourTurnHome_split P h2 hW hS hd x1 x2, twoColourTurnHop_push P h2 hW hS hd x1 x2⟩
  · obtain ⟨v, h1, h3⟩ := hl rfl
    rw [oriented (ho 0), end_eq] at h1 h3
    exact Or.inr ⟨rfl, v, pushed_from P hW hS h1 h3⟩

end MobilityMatters.Survey.BlackHoleSearchAmoebots
