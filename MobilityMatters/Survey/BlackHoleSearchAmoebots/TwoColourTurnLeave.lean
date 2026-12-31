module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourTurnInPlace

@[expose] public section

/-!
# Two colours and the exact goal: the back end recolours in place and the front end leaves

Hub task #7461 (continues #7457 and #7450). Model: `ParticleModel.lean`, unchanged, with its declared restrictions
(three particles, no Δ start, "exact" means that every survivor names the black hole), rotations fixed for the run.
Source: [DiLuna2026Proximity], arXiv 2611.12170v1, Theorem 4 (p. 6); pages are PDF pages. Terms of
`TwoColourTurnPush.lean`, `TwoColourTurnBack.lean` and `TwoColourTurnInPlace.lean`: after its first look the middle
particle (frame `τ`) is expanded toward the front end (frame `φ`, on `dirVec d`) and keeps the start colour `0`
(`Split P d τ u 0`, so `m = 0`); the back end (frame `β`) is contracted on `-dirVec d`; `u ≠ 0` is the other colour.
`backSees P d β 0 c` is the view of the back end when the front end has colour `c`; `frontSees P d φ none a 0` is the
view of the front end when the back end has colour `a`. *The empty place* (`gapSees P d β m`): the front end has left, and
the back end, at home, sees only the middle particle, still expanded toward `dirVec d`. "Solver": `P` solves every admitted
world. "Walks along `δ`": `(P.rule (seesNobody _)).2 = .expand δ`. `hopTo d j = -dirVec d + dirVec (d + j)`. *Its walk
leads home*: `hopTo d j + dirVec (β + δ) = -dirVec d`, which is one frame `β` for each `j`.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for walkers | `twoColourExact_left_walk` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source: if the back end stays (recolouring or not) on seeing the start colour, then the front end, on seeing `u`, goes to a free node, or it takes `u` on seeing `0` or on seeing `u` | `twoColourTurnLeave_keep` | PROVED (CONDITIONAL: solver; `P.colours = 2`; `Split P d τ u 0`; `u ≠ 0`; `hb0`: `(backSees P d β 0 0).2 = .stay` in the frame `β`; any frame `φ`) |
| not in the source: under the same hypotheses, the front end goes to a free node on seeing `u`, or the back end does not stay on seeing `u` | `twoColourTurnLeave_split` | PROVED (CONDITIONAL: as above) |
| not in the source: both of these together | `twoColourTurnLeave_left` | PROVED (CONDITIONAL: as above) |
| item (1a): after the front end has gone to `z`, the back end does not go to `hopTo d j`, `j = 2, 3, 4`, on seeing the empty place, unless its walk leads home | `twoColourTurnLeave_walk` | PROVED (CONDITIONAL: solver; walks along `δ`; `Stuck P d β τ φ none c0 m c2`; the front end goes to `z ≠ 0` on seeing `c0`; `z` out of sight of `-dirVec d` and of `hopTo d j`). Every number of colours, every `m` |
| item (1a), the 36 cases of the search with the same hop in every frame `β`: contradictory, among them the three it left undecided (Q3r0g3, Q3r1g2, Q3r1g3) | `twoColourTurnLeave_all` | PROVED (CONDITIONAL: solver; walks along `δ`; `Split P d τ u 0`; in every frame `β` the back end stays and takes `u` on seeing `0`, and goes to `hopTo d j` on seeing the empty place; `h = 0, 1, 5`) |
| item (1a): in the frame `β = τ + 3` the back end, whatever it does on seeing the empty place, does not have the colour of the middle particle afterwards | `twoColourTurnLeave_colour` | PROVED (CONDITIONAL: `Walks P`; solver; `Stuck P d (τ + 3) τ φ none c0 m c2`; the front end goes to `z ≠ 0` out of sight of `-dirVec d`). Every number of colours, every `m` |
| not in the source: a front end that does not leave takes `u` in some run | `twoColourTurnLeave_reach` | PROVED (CONDITIONAL: as `_keep`; `hl`: the front end does not go to a free node on seeing `u`) |
| item (1b): the back end does not go to `hopTo d j`, `j = 2, 3, 4`, on seeing `u` | `twoColourTurnLeave_far` | PROVED (CONDITIONAL: as `_reach`; walks along `δ`; `hw`: its walk does not lead home; `near`: seeing only the middle particle, the front end does not go to a free node in sight of `hopTo d j`) |
| item (1b): if the back end pushes on seeing `u`, the front end goes to a free node on seeing it expanded | `twoColourTurnLeave_push` | PROVED (CONDITIONAL: as `_reach`; `(backSees P d β 0 u).2 = .toward 0`) |
| item (1), the decisions that are left, named | `twoColourTurnLeave_open` | PROVED (CONDITIONAL: solver; `P.colours = 2`; walks along `δ`; `Split P d τ u 0`; `u ≠ 0`; in the frame `β` the back end stays and takes `u` on seeing `0`; any frame `φ`) |
| item (1a), excluding the front end that leaves, for one `h` in all cases | - | NOT PROVED and not refuted; see "What is left" |
| item (1b), in full | - | NOT PROVED and not refuted; see "What is left" |
| item (2), the excepted frame of `Hops` | - | NOT PROVED and not refuted; not treated here |
| item (3), `m = u` | - | NOT PROVED: `Split.kept` needs `m = 0`; with `m = u` the front end may already leave on seeing the start colour (`Split.front`). `_walk` and `_colour` hold for every `m` |

**No survey row is proved here**: `obligation_lb_DiLuna2026Proximity_exact_1` needs `thm4`. No walker that solves
every admitted world is known; if there is none, the theorems with this hypothesis are vacuous, as Theorem 4 would have
it.

## The argument

*Both stay* (`_keep`). `twoColourTurnInPlace_closed` with the set `S a e := e = 0`. For `_split`: if the back end also
stays on seeing `u`, `twoColourTurnInPlace_zero` applies.

*The empty place* (`_walk`). The front end is on `z`, the back end hops to `y` and the middle particle enters `dirVec d`.
Now the back end sees nobody and walks on to `w`. If `w` is a new node, the hole can be on `y` or on `w`, and the survivors
are the same (`twoColourTurnHop_same`). This is the argument of `ready_walks` (#7450) with the look of the back end after
the front end has left. `_colour`: with the hole on `z` the two survivors would have equal colours and opposite frames, but
`z` is not their midpoint (`twoColourTurnAbout_apart`).

*To and fro* (`_far`). The front end leaves neither from the row nor on seeing only the middle particle
(`twoColourTurnBack_answer`). The back end stays on seeing `0`, hops on seeing `u`, and from `hopTo d j` it rests or goes
home. So nobody ever visits another node, against `twoColourTurnBack_never`. `_push`: both others are committed.

## What is left

(1a), `h = 0, 1, 5`: on seeing the empty place the back end stays, pushes toward `0` (`j = 0`), hops to `hopTo d 1` or
`hopTo d 5`, or goes to `hopTo d j`, `j = 2, 3, 4`, in the one frame in which its walk leads home. The search of #7450 did
not decide staying and `j = 0, 1, 5` in 2 s. (1a'), `h = 2, 4`: the front end goes to a node next to the middle particle, in
sight of the back end; not in the search and not excluded here. (1b): the back end, on seeing `u`, pushes, or hops to
`hopTo d 1` or `hopTo d 5`, or to `hopTo d j`, `j = 2, 3, 4`, in the excepted frame or, for `j = 2, 4`, when the front end, on
seeing only the middle particle, goes to a node in sight of it.

## The search

No new search was run. The log and the encoder of #7450 (ownscratch/lane7/7450, `h3.py`) were read: its 36 cases fix the
same hop in all six frames.

Import closure: 58 files (budget 68): the closure of `TwoColourTurnInPlace` (57) and this file.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourPush
open TwoColourFollow TwoColourTurnAbout TwoColourTurnFrames TwoColourTurnHome TwoColourTurnHop TwoColourTurnPush
open TwoColourTurnBack TwoColourTurnInPlace

/-- **The front end must change something.** Let `P` be a two-colour algorithm that solves every admitted world, the
middle particle keeping the start colour after its push. If the back end, in the frame `β`, stays (recolouring or not)
on seeing the front end with the start colour, then in every frame `φ` the front end goes to a free node on seeing the
back end with colour `u`, or it takes a colour other than `0` on seeing `0` or on seeing `u`. -/
theorem twoColourTurnLeave_keep (P : Algo) (h2 : P.colours = 2) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {d τ : ZMod 6} {u : Fin (P.extra + 1)} (sp : Split P d τ u 0) (hu : u ≠ 0) {β : ZMod 6}
    (hb0 : (backSees P d β 0 0).2 = .stay) (φ : ZMod 6) :
    (∃ y, y ≠ 0 ∧ (frontSees P d φ none u 0).2 = .toward y) ∨
      (frontSees P d φ none 0 0).1.getD 0 ≠ 0 ∨ (frontSees P d φ none u 0).1.getD 0 ≠ 0 := by
  by_contra hn
  simp only [not_or, not_exists, not_and, not_not] at hn
  obtain ⟨hl, k0, ku⟩ := hn
  refine twoColourTurnInPlace_closed P hS (Stuck.start sp.push.1 sp.push.2 β φ) (S := fun _ e => e = 0) rfl
    (fun a e he => ?_) (fun a e he => ?_)
  · subst he
    exact ⟨hb0, rfl⟩
  · subst he
    by_cases a0 : a = 0
    · subst a0
      exact ⟨(sp.kept hu).1 φ, k0⟩
    · obtain rfl := two_colours h2 a0 hu
      refine ⟨fun y hy => ?_, ku⟩
      by_contra y0
      exact hl y y0 hy

/-- **Item (1a) or item (1b).** Under the same hypotheses, in every frame `φ` the front end goes to a free node on seeing
the back end with colour `u`, or the back end, in the frame `β`, does not stay on seeing the front end with colour `u`. -/
theorem twoColourTurnLeave_split (P : Algo) (h2 : P.colours = 2) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {d τ : ZMod 6} {u : Fin (P.extra + 1)} (sp : Split P d τ u 0) (hu : u ≠ 0) {β : ZMod 6}
    (hb0 : (backSees P d β 0 0).2 = .stay) (φ : ZMod 6) :
    (∃ y, y ≠ 0 ∧ (frontSees P d φ none u 0).2 = .toward y) ∨ (backSees P d β 0 u).2 ≠ .stay := by
  by_cases hbu : (backSees P d β 0 u).2 = .stay
  · left
    refine twoColourTurnInPlace_zero P h2 hS sp hu (β := β) (fun c => ?_) φ
    by_cases c0 : c = 0
    · subst c0
      exact hb0
    · obtain rfl := two_colours h2 c0 hu
      exact hbu
  · exact Or.inr hbu

/-- **The decisions that are left in item (1).** Under the same hypotheses, in every frame `φ`: either the front end goes
to a free node on seeing the back end with colour `u` (item (1a)), or the back end does not stay on seeing the front end
with colour `u` and the front end takes `u` on seeing `0` or on seeing `u` (item (1b)). -/
theorem twoColourTurnLeave_left (P : Algo) (h2 : P.colours = 2) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {d τ : ZMod 6} {u : Fin (P.extra + 1)} (sp : Split P d τ u 0) (hu : u ≠ 0) {β : ZMod 6}
    (hb0 : (backSees P d β 0 0).2 = .stay) (φ : ZMod 6) :
    (∃ y, y ≠ 0 ∧ (frontSees P d φ none u 0).2 = .toward y) ∨
      ((backSees P d β 0 u).2 ≠ .stay ∧
        ((frontSees P d φ none 0 0).1.getD 0 = u ∨ (frontSees P d φ none u 0).1.getD 0 = u)) := by
  rcases twoColourTurnLeave_split P h2 hS sp hu hb0 φ with h | hb
  · exact Or.inl h
  · rcases twoColourTurnLeave_keep P h2 hS sp hu hb0 φ with h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨hb, Or.inl (two_colours h2 h hu)⟩
    · exact Or.inr ⟨hb, Or.inr (two_colours h2 h hu)⟩

namespace TwoColourTurnLeave

/-! ## The front end has left, and the middle particle still points at its place -/

/-- The nodes `dirVec d + dirVec (d + h)`, `h = 0, 1, 5`, are free, out of sight of the back end at home, and out of
sight of it on `hopTo d j`, `j = 2, 3, 4`. -/
theorem out_nodes : ∀ d h : ZMod 6, h = 0 ∨ h = 1 ∨ h = 5 → ¬ Near (-dirVec d) (dirVec d + dirVec (d + h)) ∧
    dirVec d + dirVec (d + h) ≠ 0 ∧
      ∀ j : ZMod 6, j = 2 ∨ j = 3 ∨ j = 4 → ¬ Near (hopTo d j) (dirVec d + dirVec (d + h)) := by
  decide +kernel

theorem six_cases : ∀ d g : ZMod 6, g = d + 0 ∨ g = d + 1 ∨ g = d + 2 ∨ g = d + 3 ∨ g = d + 4 ∨ g = d + 5 := by
  decide +kernel

/-- The back end is at home, the middle particle is expanded toward `dirVec d`, and the front end has gone on to `z`. -/
def gap {c : ℕ} (d : ZMod 6) (z : Node) (k m c2 : Fin c) (a : Bool) : Config c :=
  ⟨![⟨-dirVec d, none⟩, ⟨0, some (dirVec d)⟩, ⟨z, none⟩], ![k, m, c2], ![true, true, a]⟩

/-- What the back end decides at home, in the frame `β`, *on seeing the empty place*: it sees only the middle particle,
of colour `m`, expanded toward `dirVec d`, where nobody stands. -/
def gapSees (P : Algo) (d β : ZMod 6) (m : Fin (P.extra + 1)) : Decided (P.extra + 1) :=
  decision P (wide 0) (gap d (dirVec d) 0 m 0 false) 0 ⟨β, false⟩

variable {P : Algo} {d β τ φ : ZMod 6} {y z b : Node} {k m c0 c2 : Fin (P.extra + 1)}

/-- The back end does not see the front end on `z`, dead or alive. -/
theorem gap_eq (h : ¬ Near (-dirVec d) z) (a : Bool) :
    decision P (wide 0) (gap d z k m c2 a) 0 (trio β τ φ 0) = gapSees P d β m := by
  refine same_sight rfl fun x hx hN => ?_
  change x ≠ -dirVec d at hx
  have h1 : z ≠ x := by rintro rfl; exact h hN
  have h2 := Ne.symm hx
  by_cases h3 : (0 : Node) = x
  · have e : ∀ (z : Node) (k c : Fin (P.extra + 1)) (a : Bool), (gap d z k m c a).at x = some 1 := fun z k c a => by
      simp_all [Config.at, gap]
    rw [e, e]
    refine ⟨rfl, fun j hj => ?_⟩
    obtain rfl := Option.some.inj hj
    exact ⟨rfl, rfl⟩
  · have e : ∀ (z : Node) (k c : Fin (P.extra + 1)) (a : Bool), (a = false ∨ z ≠ x) →
        (gap d z k m c a).at x = none := fun z k c a h => by
      rcases h with rfl | h <;> simp_all [Config.at, gap]
    rw [e _ _ _ _ (Or.inr h1), e _ _ _ _ (Or.inl rfl)]
    exact ⟨rfl, nofun⟩

/-- The front end goes to the free node `z`; the hole can be there or elsewhere. -/
theorem gap_run (h : Stuck P d β τ φ none c0 m c2) (hd : (frontSees P d φ none c0 m).2 = .toward z) (z0 : z ≠ 0)
    (hb : Fresh.Box 5 b) (hl : ∀ i, line d i ≠ b) :
    Run P d b β τ φ ⟨gap d z c0 m ((frontSees P d φ none c0 m).1.getD c2) (decide (z ≠ b)), fun _ => none⟩ := by
  obtain ⟨f, hf⟩ := front_next hd
  obtain ⟨n0, n2, -, -⟩ := front_nodes d f (hf ▸ z0)
  have bz : Fresh.Box 2 z := by rw [hf]; exact (line_box d 2).add f
  rw [← hf] at n0 n2
  have s := h b hb hl
  have d0 := Fresh.dirVec_ne d
  have s1 := shy_turn s (i := 2) (fun h => h) rfl front_eq (T := ⟨dirVec d, some z⟩) (by
    rw [hd]
    refine mv_go rfl ⟨f, hf⟩ (fun j _ h => ?_) fun j _ h => ?_ <;> obtain rfl | rfl | rfl := TwoColourTurn.three j
    · exact nomatch h.2
    · exact d0 h.1.symm
    · exact nomatch h.2
    · exact nomatch h.2
    · exact z0 h.1.symm
    · exact nomatch h.2) (s.clear 2)
  have hb2 : dirVec d ≠ b := hl 2
  simp only [stuck, up2, decide_eq_true hb2] at s1
  have s2 := shy_turn s1 (i := 2) (fun h => h) rfl (committed (Option.some_ne_none _) _) (T := ⟨z, none⟩)
    (mv_in (p := dirVec d) rfl (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact n0.symm
      · exact z0.symm
      · exact n2.symm) _) ⟨wide_clear bz, fun h => h⟩
  simp only [up2] at s2
  exact s2

/-- The back end acts on seeing the empty place, and then the middle particle enters `dirVec d`. -/
theorem gap_act {t : Option Node} {c : Fin (P.extra + 1)} {a : Bool} (hn : ¬ Near (-dirVec d) z) (h2 : z ≠ dirVec d)
    (h0b : -dirVec d ≠ b) (h2b : dirVec d ≠ b) (hd : (gapSees P d β m).2 = t.elim .stay .toward)
    (h : Run P d b β τ φ ⟨gap d z k m c a, fun _ => none⟩) :
    Run P d b β τ φ ⟨⟨![⟨-dirVec d, t⟩, ⟨dirVec d, none⟩, ⟨z, none⟩], ![(gapSees P d β m).1.getD k, m, c],
      ![true, true, a]⟩, fun _ => none⟩ := by
  have d0 := Fresh.dirVec_ne d
  have dn := ne_neg d0
  have s1 := shy_turn h (i := 0) (fun h => h) rfl (gap_eq hn a) (T := ⟨-dirVec d, t⟩) (by
    rw [hd]
    cases t with
    | none => exact mv_stay rfl
    | some x =>
      refine mv_go rfl (toward_next hd) (fun j _ h => ?_) fun j _ h => ?_ <;>
        obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact nomatch h.2
      · exact neg_ne_zero.2 d0 h.1.symm
      · exact nomatch h.2
      · exact nomatch h.2
      · exact dn (Option.some.inj h.2)
      · exact nomatch h.2) (h.clear 0)
  simp only [gap, up0, decide_eq_true h0b] at s1
  have s2 := shy_turn s1 (i := 1) (fun h => h) rfl (committed (Option.some_ne_none _) _) (T := ⟨dirVec d, none⟩)
    (mv_in (p := 0) rfl (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact dn.symm
      · exact d0.symm
      · exact h2) _) ⟨home_clear d 2, fun h => h⟩
  simp only [up1, decide_eq_true h2b] at s2
  exact s2

/-- The back end then finishes its move to `y`, which is a free node or the node `0` that the middle particle has left. -/
theorem gap_enter {c : Fin (P.extra + 1)} {a : Bool} (hy : ∃ g, y = -dirVec d + dirVec g) (zy : z ≠ y)
    (h : Run P d b β τ φ ⟨⟨![⟨-dirVec d, some y⟩, ⟨dirVec d, none⟩, ⟨z, none⟩], ![k, m, c], ![true, true, a]⟩,
      fun _ => none⟩) :
    Run P d b β τ φ ⟨parted d y z k m c (decide (y ≠ b)) a, fun _ => none⟩ := by
  obtain ⟨g, hg⟩ := hy
  obtain ⟨g1, g2⟩ := back_nodes d g
  rw [← hg] at g1 g2
  have s := shy_turn h (i := 0) (fun h => h) rfl (committed (Option.some_ne_none _) _) (T := ⟨y, none⟩)
    (mv_in (p := -dirVec d) rfl (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact g1.symm
      · exact g2.symm
      · exact zy) _) ⟨wide_clear (by rw [hg]; exact (line_box d 0).add g), fun h => h⟩
  simp only [up0] at s
  exact s

/-! ## The single turns of the back end that goes to and fro, `y` out of sight -/

theorem home_turn (h : (backSees P d β m c2).2 = .toward y) :
    turnC P (wide 0) (trio β τ φ) (stuck d none k m c2) (some 0) =
      stuck d (some y) ((backSees P d β m c2).1.getD k) m c2 := by
  simp only [turnC, back_eq, back_mv (t := some y) h]
  simp only [stuck, up0]
  rfl

theorem enter_turn (ly : ∀ i, line d i ≠ y) :
    turnC P (wide 0) (trio β τ φ) (stuck d (some y) k m c2) (some 0) = away d y k m c2 true := by
  have hm : ∀ a, mvS (stuck d (some y) k m c2) 0 a = ⟨y, none⟩ := mv_in (p := -dirVec d) rfl fun j _ => by
    obtain rfl | rfl | rfl := TwoColourTurn.three j
    · exact ly 0
    · exact ly 1
    · exact ly 2
  simp only [turnC, committed (D := stuck d (some y) k m c2) (i := 0) (Option.some_ne_none _), hm]
  simp only [away, stuck, up0]
  rfl

theorem rest_turn (far : ¬ Near y (dirVec d)) (h : (outSees P d β y m).2 = .stay) :
    turnC P (wide 0) (trio β τ φ) (away d y k m c2 true) (some 0) =
      away d y ((outSees P d β y m).1.getD k) m c2 true := by
  have hm : mvS (away d y k m c2 true) 0 (outSees P d β y m).2 = ⟨y, none⟩ := by rw [h]; exact mv_stay rfl
  simp only [turnC, out_eq far, hm]
  simp only [away, up0]
  rfl

theorem return_turn (far : ¬ Near y (dirVec d)) (h : (outSees P d β y m).2 = .toward (-dirVec d)) (y0 : y ≠ 0) :
    turnC P (wide 0) (trio β τ φ) (away d y k m c2 true) (some 0) =
      ret d y ((outSees P d β y m).1.getD k) m c2 := by
  have hm : mvS (away d y k m c2 true) 0 (outSees P d β y m).2 = ⟨y, some (-dirVec d)⟩ := by
    rw [h]
    refine mv_go rfl (toward_next h) (fun j _ h => ?_) fun j _ h => ?_ <;>
      obtain rfl | rfl | rfl := TwoColourTurn.three j
    · exact nomatch h.2
    · exact y0 h.1.symm
    · exact nomatch h.2
    · exact nomatch h.2
    · exact neg_ne_zero.2 (Fresh.dirVec_ne d) h.1.symm
    · exact nomatch h.2
  simp only [turnC, out_eq far, hm]
  simp only [away, ret, up0]
  rfl

theorem back_home_turn (ly : ∀ i, line d i ≠ y) :
    turnC P (wide 0) (trio β τ φ) (ret d y k m c2) (some 0) = stuck d none k m c2 := by
  have d0 := Fresh.dirVec_ne d
  have hm : ∀ a, mvS (ret d y k m c2) 0 a = ⟨-dirVec d, none⟩ := mv_in (p := y) rfl fun j _ => by
    obtain rfl | rfl | rfl := TwoColourTurn.three j
    · exact (ly 0).symm
    · exact (neg_ne_zero.2 d0).symm
    · exact ne_neg d0
  simp only [turnC, committed (D := ret d y k m c2) (i := 0) (Option.some_ne_none _), hm]
  simp only [ret, stuck, up0]
  rfl

theorem lone_turn (far : ¬ Near (dirVec d) y) (h : ∀ x, (loneSees P d φ m).2 = .toward x → x = 0) :
    turnC P (wide 0) (trio β τ φ) (away d y k m c2 true) (some 2) =
      away d y k m ((loneSees P d φ m).1.getD c2) true := by
  have hm : mvS (away d y k m c2 true) 2 (loneSees P d φ m).2 = ⟨dirVec d, none⟩ := by
    cases hd : (loneSees P d φ m).2 with
    | stay => exact mv_stay rfl
    | toward x =>
      obtain rfl := h x hd
      exact mv_still rfl ⟨1, rfl, Or.inr ⟨rfl, rfl⟩⟩
  simp only [turnC, lone_eq far, hm]
  simp only [away, up2]
  rfl

theorem mid_away_turn :
    turnC P (wide 0) (trio β τ φ) (away d y k m c2 true) (some 1) = away d y k m c2 true := by
  have hm : ∀ a, mvS (away d y k m c2 true) 1 a = ⟨0, some (dirVec d)⟩ := fun a => mv_block rfl (j := 2) rfl rfl a
  simp only [turnC, committed (D := away d y k m c2 true) (i := 1) (Option.some_ne_none _), hm]
  simp only [away, up1]
  rfl

end TwoColourTurnLeave

open TwoColourTurnLeave

section Leave
variable (P : Algo) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
include hS

/-- **The back end does not hop out of sight on seeing the empty place.** Let `P` solve every admitted world, with any
number of colours, and let a particle that sees nobody walk along `δ`. After the push of the middle particle the front
end goes to a free node `z` out of sight of the back end. If the back end, on seeing the empty place, goes to `hopTo d j`,
`j = 2, 3, 4`, out of sight of `z`, then its walk from there leads home. Otherwise the middle particle enters `dirVec d`,
the back end sees nobody and walks on to a second new node, and the hole on either node leaves the same survivors. -/
theorem twoColourTurnLeave_walk {δ : ZMod 6} (hδ : (P.rule (seesNobody _)).2 = .expand δ) {d β τ φ j : ZMod 6}
    (hj : j = 2 ∨ j = 3 ∨ j = 4) {c0 m c2 : Fin (P.extra + 1)} (h : Stuck P d β τ φ none c0 m c2) {z : Node}
    (hz : (frontSees P d φ none c0 m).2 = .toward z) (z0 : z ≠ 0) (hn : ¬ Near (-dirVec d) z)
    (hn' : ¬ Near (hopTo d j) z) (hy : (gapSees P d β m).2 = .toward (hopTo d j)) :
    hopTo d j + dirVec (β + δ) = -dirVec d := by
  by_contra hw
  obtain ⟨f1, -, y0, f3⟩ := far_nodes d j hj
  have hf : Free d (hopTo d j) z := ⟨toward_next hy, front_next hz, y0, z0⟩
  have lw : ∀ i, line d i ≠ hopTo d j + dirVec (β + δ) := fun i hi => by
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact hw hi.symm
    · exact (f3 _).1 hi.symm
    · exact (f3 _).2.1 hi.symm
  generalize hopTo d j = y at *
  have ly := hf.y_line
  have yz : z ≠ y := hf.ne
  have run : ∀ b, Fresh.Box 3 b → (∀ i, line d i ≠ b) → Run P d b β τ φ
      ⟨parted d y z ((gapSees P d β m).1.getD c0) m ((frontSees P d φ none c0 m).1.getD c2) (decide (y ≠ b))
        (decide (z ≠ b)), fun _ => none⟩ := fun b hb hl =>
    gap_enter hf.hop yz (gap_act (t := some y) hn (hf.z_line 2).symm (hl 0) (hl 2) hy
      (gap_run h hz z0 (hb.mono (by norm_num)) hl))
  have bw : Fresh.Box 3 (y + dirVec (β + δ)) := hf.y_box.add _
  have hd := walk_eq (β := β) (τ := τ) (φ := φ) (k := (gapSees P d β m).1.getD c0) (m := m)
    (c2 := (frontSees P d φ none c0 m).1.getD c2) hδ hf.y_box f1 hn' true true
  have r1 := run y (hf.y_box.mono (by norm_num)) ly
  have r2 := run _ bw lw
  have wy : y ≠ y + dirVec (β + δ) := fun h => Fresh.dirVec_ne _ (by simpa using h.symm)
  have wz : z ≠ y + dirVec (β + δ) := fun he => hn' (Or.inr ⟨yz, _, Or.inl he⟩)
  generalize hw' : y + dirVec (β + δ) = w at *
  simp only [ne_eq, not_true_eq_false, decide_false, yz, not_false_eq_true, decide_true] at r1
  simp only [ne_eq, wy, wz, not_false_eq_true, decide_true] at r2
  obtain ⟨e, he⟩ : ∃ e, decision P (wide 0) (parted d y z ((gapSees P d β m).1.getD c0) m
      ((frontSees P d φ none c0 m).1.getD c2) true true) 0 (trio β τ φ 0) = (e, .toward w) := ⟨_, Prod.ext rfl hd⟩
  have s1 := shy_turn r2 (i := 0) (fun h => h) rfl he (T := ⟨y, some w⟩) (by
    refine mv_go rfl ⟨_, hw'.symm⟩ (fun j _ h => ?_) fun j _ h => ?_ <;>
      obtain rfl | rfl | rfl := TwoColourTurn.three j <;> exact nomatch h.2) (r2.clear 0)
  simp only [parted, up0, ne_eq, wy, not_false_eq_true, decide_true] at s1
  have s2 := shy_turn s1 (i := 0) (fun h => h) rfl (committed (Option.some_ne_none _) _) (T := ⟨w, none⟩)
    (mv_in (p := y) rfl (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact wy
      · exact lw 2
      · exact wz) _) ⟨clear_box (bw.mono (by norm_num)), fun h => h⟩
  simp only [up0, ne_eq, not_true_eq_false, decide_false] at s2
  refine wy (twoColourTurnHop_same P ⟨δ, hδ⟩ hS (row_admitted (bw.mono (by norm_num)) lw)
    (row_admitted (hf.y_box.mono (by norm_num)) ly) (trio_ok _ _ _) (trio_ok _ _ _) s2 r1 (k := 0) rfl (fun i => ?_)
    fun i hi => ?_)
  · obtain rfl | rfl | rfl := TwoColourTurn.three i <;> rfl
  · obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact absurd rfl hi
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The 36 cases of the search with a hop out of sight are impossible.** The back end stays and takes `u` on seeing the
start colour, and on seeing the empty place it goes to `hopTo d j`, `j = 2, 3, 4`, the same in every frame. Then the front
end does not go to `dirVec d + dirVec (d + h)`, `h = 0, 1, 5`, on seeing `u`, in any frame. -/
theorem twoColourTurnLeave_all {δ : ZMod 6} (hδ : (P.rule (seesNobody _)).2 = .expand δ)
    {d τ : ZMod 6} {u : Fin (P.extra + 1)} (sp : Split P d τ u 0) {j : ZMod 6} (hj : j = 2 ∨ j = 3 ∨ j = 4)
    (hb : ∀ β, (backSees P d β 0 0).2 = .stay ∧ (backSees P d β 0 0).1.getD 0 = u ∧
      (gapSees P d β 0).2 = .toward (hopTo d j)) (φ : ZMod 6) {h : ZMod 6} (hh : h = 0 ∨ h = 1 ∨ h = 5) :
    (frontSees P d φ none u 0).2 ≠ .toward (dirVec d + dirVec (d + h)) := by
  intro hy
  obtain ⟨β, hβ⟩ := (by decide +kernel : ∀ d j δ : ZMod 6, ∃ β : ZMod 6, hopTo d j + dirVec (β + δ) ≠ -dirVec d) d j δ
  obtain ⟨b1, b2, b3⟩ := hb β
  have st := (Stuck.start sp.push.1 sp.push.2 β φ).back (t := none) b1
  rw [b2] at st
  obtain ⟨o1, o2, o3⟩ := out_nodes d h hh
  exact hβ (twoColourTurnLeave_walk P hS hδ hj st hy o2 o1 (o3 j hj) b3)

/-- **The colour of the back end after the empty place.** Let `P` be a walker that solves every admitted world, with any
number of colours, and let the back end have the frame opposite to the middle particle. If the front end goes to a free
node out of sight of the back end, then the back end, whatever it does on seeing the empty place (stay, push or hop), does
not have the colour of the middle particle afterwards. Otherwise, with the hole on `z`, the survivors would have equal
colours and opposite frames, and `z` is not their midpoint. -/
theorem twoColourTurnLeave_colour (hW : Walks P) {d τ φ : ZMod 6} {c0 m c2 : Fin (P.extra + 1)}
    (h : Stuck P d (τ + 3) τ φ none c0 m c2) {z : Node} (hz : (frontSees P d φ none c0 m).2 = .toward z) (z0 : z ≠ 0)
    (hn : ¬ Near (-dirVec d) z) : (gapSees P d (τ + 3) m).1.getD c0 ≠ m := by
  intro hc
  obtain ⟨f, hf⟩ := front_next hz
  obtain ⟨n0, n2, m0, mg⟩ := front_nodes d f (hf ▸ z0)
  have bz : Fresh.Box 2 z := by rw [hf]; exact (line_box d 2).add f
  rw [← hf] at n0 n2 m0 mg
  have hl : ∀ i, line d i ≠ z := fun i => by
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact n0.symm
    · exact z0.symm
    · exact n2.symm
  have adm := row_admitted (bz.mono (by norm_num)) hl
  obtain ⟨t, ht⟩ := stay_or (gapSees P d (τ + 3) m).2
  have s := gap_act hn n2 (hl 0) (hl 2) ht (gap_run h hz z0 (bz.mono (by norm_num)) hl)
  rw [hc] at s
  simp only [ne_eq, not_true_eq_false, decide_false] at s
  cases t with
  | none =>
    exact m0 (twoColourTurnAbout_apart P hW hS adm (trio_ok _ _ _) s (i := 1) (j := 0) (k := 2) (by decide) (by decide)
      (by decide) (Or.inr rfl) rfl rfl rfl (p := dirVec d) (q := -dirVec d) rfl rfl rfl rfl rfl)
  | some x =>
    obtain ⟨g, hg⟩ : ∃ g, x = -dirVec d + dirVec g := toward_next ht
    have zx : z ≠ x := by
      rintro rfl
      exact back_front d f g (hf ▸ z0) (hf.symm.trans hg)
    have s2 := gap_enter ⟨g, hg⟩ zx s
    rw [decide_eq_true zx.symm] at s2
    refine mg g ?_
    rw [← hg]
    exact twoColourTurnAbout_apart P hW hS adm (trio_ok _ _ _) s2 (i := 1) (j := 0) (k := 2) (by decide) (by decide)
      (by decide) (Or.inr rfl) rfl rfl rfl (p := dirVec d) (q := x) rfl rfl rfl rfl rfl

/-- **The front end takes the other colour.** Two colours, the middle particle keeps the start colour, the back end stays
on seeing the start colour, and the front end does not go to a free node on seeing `u`. Then some run leads to the
configuration in which the front end has colour `u` and nobody has left. -/
theorem twoColourTurnLeave_reach (h2 : P.colours = 2) {d τ : ZMod 6} {u : Fin (P.extra + 1)} (sp : Split P d τ u 0)
    (hu : u ≠ 0) {β φ : ZMod 6} (hb0 : (backSees P d β 0 0).2 = .stay)
    (hl : ∀ y, (frontSees P d φ none u 0).2 = .toward y → y = 0) : ∃ a, Stuck P d β τ φ none a 0 u := by
  by_contra hn
  refine twoColourTurnInPlace_closed P hS (Stuck.start sp.push.1 sp.push.2 β φ)
    (S := fun a e => e = 0 ∧ Stuck P d β τ φ none a 0 e) ⟨rfl, Stuck.start sp.push.1 sp.push.2 β φ⟩
    (fun a e he => ?_) fun a e he => ?_
  · obtain ⟨rfl, st⟩ := he
    exact ⟨hb0, rfl, st.back (t := none) hb0⟩
  · obtain ⟨rfl, st⟩ := he
    have no : ∀ y, (frontSees P d φ none a 0).2 = .toward y → y = 0 := by
      by_cases a0 : a = 0
      · subst a0; exact (sp.kept hu).1 φ
      · obtain rfl := two_colours h2 a0 hu; exact hl
    have st' := st.front no
    refine ⟨no, ?_, st'⟩
    by_contra e0
    rw [two_colours h2 e0 hu] at st'
    exact hn ⟨a, st'⟩

/-- **Item (1b) for the back end that hops out of sight.** As in `twoColourTurnLeave_reach`; a particle that sees nobody
walks along `δ`. Then the back end does not go to `hopTo d j`, `j = 2, 3, 4`, on seeing the front end with colour `u`,
unless its walk from there leads home (`hw`), or the front end, on seeing only the middle particle, goes to a free node in
sight of `hopTo d j` (`near`; there is none for `j = 3`). Otherwise the back end would go to and fro, or rest, and nobody
would ever visit another node. -/
theorem twoColourTurnLeave_far (h2 : P.colours = 2) {δ : ZMod 6} (hδ : (P.rule (seesNobody _)).2 = .expand δ)
    {d τ : ZMod 6} {u : Fin (P.extra + 1)} (sp : Split P d τ u 0) (hu : u ≠ 0) {β φ j : ZMod 6}
    (hb0 : (backSees P d β 0 0).2 = .stay) (hl : ∀ y, (frontSees P d φ none u 0).2 = .toward y → y = 0)
    (hj : j = 2 ∨ j = 3 ∨ j = 4) (hw : hopTo d j + dirVec (β + δ) ≠ -dirVec d)
    (near : ∀ z, (loneSees P d φ 0).2 = .toward z → z ≠ 0 → ¬ Near (hopTo d j) z) :
    (backSees P d β 0 u).2 ≠ .toward (hopTo d j) := by
  intro hy
  obtain ⟨a, st⟩ := twoColourTurnLeave_reach P hS h2 sp hu hb0 hl
  have lone := (twoColourTurnBack_answer P hS hδ hj st hy hw near).1
  have no : ∀ a y, (frontSees P d φ none a 0).2 = .toward y → y = 0 := fun a => by
    by_cases a0 : a = 0
    · subst a0; exact (sp.kept hu).1 φ
    · obtain rfl := two_colours h2 a0 hu; exact hl
  obtain ⟨f1, f2, y0, f3⟩ := far_nodes d j hj
  have second : (outSees P d β (hopTo d j) 0).2 = .stay ∨
      (outSees P d β (hopTo d j) 0).2 = .toward (-dirVec d) := by
    cases hd : (outSees P d β (hopTo d j) 0).2 with
    | stay => exact Or.inl rfl
    | toward z =>
      right
      obtain ⟨g, hg⟩ : ∃ g, z = hopTo d j + dirVec g := toward_next hd
      rcases twoColourTurnPush_second P ⟨δ, hδ⟩ hS st hy y0 (z := z)
        ((congrArg Prod.snd (out_eq (β := β) (τ := τ) (φ := φ) f1)).trans hd) with he | ⟨i, hi⟩
      · exact absurd (hg ▸ he) (f3 g).2.2
      · obtain rfl | rfl | rfl := TwoColourTurn.three i
        · exact congrArg _ hi.symm
        · exact absurd (hi.trans hg).symm (f3 g).1
        · exact absurd (hi.trans hg).symm (f3 g).2.1
  have by2 : Fresh.Box 2 (hopTo d j) := hop_box d _
  have ly : ∀ i, line d i ≠ hopTo d j := by
    obtain ⟨g1, g2⟩ := back_nodes d (d + j)
    intro i
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact g1.symm
    · exact y0.symm
    · exact g2.symm
  generalize hopTo d j = y at *
  have ne : ∀ b, b = ((0, 5) : Node) ∨ b = (1, 5) → ∀ x, Fresh.Box 4 x → x ≠ b := by
    rintro b hb x hx rfl
    rcases hb with rfl | rfl <;> norm_num [Fresh.Box] at hx
  have boxes : ∀ i, Fresh.Box 4 (line d i) := fun i => (line_box d i).mono (by norm_num)
  have b4 : Fresh.Box 4 y := by2.mono (by norm_num)
  -- one turn of the back end from an even moment, and one from an odd moment
  have even : ∀ k c, (∃ k', turnC P (wide 0) (trio β τ φ) (stuck d none k 0 c) (some 0) = stuck d none k' 0 c ∧ c = 0) ∨
      ∃ k', turnC P (wide 0) (trio β τ φ) (stuck d none k 0 c) (some 0) = stuck d (some y) k' 0 c := fun k c => by
    by_cases hc : c = 0
    · subst hc; exact Or.inl ⟨_, back_turn hb0, rfl⟩
    · obtain rfl := two_colours h2 hc hu; exact Or.inr ⟨_, home_turn hy⟩
  refine twoColourTurnBack_never P hS (Inv := fun n C => ∃ k c,
      (n % 6 = 0 ∨ n % 6 = 2 ∨ n % 6 = 4 ∨ n % 6 = 5) ∧ (C = stuck d none k 0 c ∨ C = away d y k 0 c true) ∨
      (n % 6 = 1 ∨ n % 6 = 3) ∧ (C = stuck d none k 0 c ∧ c = 0 ∨ C = stuck d (some y) k 0 c ∨
        C = away d y k 0 c true ∧ (outSees P d β y 0).2 = .stay ∨ C = ret d y k 0 c))
    ⟨a, u, Or.inl ⟨Or.inl rfl, Or.inl rfl⟩⟩ (fun b hb => st b (by rcases hb with rfl | rfl <;> norm_num [Fresh.Box])
      fun i => ne b hb _ (boxes i)) ?_ ?_
  · rintro n C ⟨k, c, ⟨-, rfl | rfl⟩ | ⟨-, ⟨rfl, -⟩ | rfl | ⟨rfl, -⟩ | rfl⟩⟩
    all_goals
      refine ⟨fun i => by obtain rfl | rfl | rfl := TwoColourTurn.three i <;> rfl, fun i => ?_⟩
      obtain rfl | rfl | rfl := TwoColourTurn.three i
      · first | exact b4 | exact boxes 0
      · exact boxes 1
      · exact boxes 2
  · have six0 : ∀ n, n % 6 ≠ 4 → n % 6 ≠ 5 → six n = 0 := fun n h4 h5 => by simp [six, h4, h5]
    rintro n C ⟨k, c, ⟨hn, hC⟩ | ⟨hn, hC⟩⟩
    · by_cases h4 : n % 6 = 4
      · rw [show six n = 2 by simp [six, h4]]
        rcases hC with rfl | rfl
        · exact ⟨k, _, Or.inl ⟨by omega, Or.inl (front_turn (no k))⟩⟩
        · exact ⟨k, _, Or.inl ⟨by omega, Or.inr (lone_turn f2 lone)⟩⟩
      by_cases h5 : n % 6 = 5
      · rw [show six n = 1 by simp [six, h5]]
        rcases hC with rfl | rfl
        · exact ⟨k, c, Or.inl ⟨by omega, Or.inl mid_turn⟩⟩
        · exact ⟨k, c, Or.inl ⟨by omega, Or.inr mid_away_turn⟩⟩
      rw [six0 n h4 h5]
      rcases hC with rfl | rfl
      · rcases even k c with ⟨k', e, hc⟩ | ⟨k', e⟩
        · exact ⟨k', c, Or.inr ⟨by omega, Or.inl ⟨e, hc⟩⟩⟩
        · exact ⟨k', c, Or.inr ⟨by omega, Or.inr (Or.inl e)⟩⟩
      · rcases second with hs | hs
        · exact ⟨_, c, Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨rest_turn f1 hs, hs⟩))⟩⟩
        · exact ⟨_, c, Or.inr ⟨by omega, Or.inr (Or.inr (Or.inr (return_turn f1 hs y0)))⟩⟩
    · rw [six0 n (by omega) (by omega)]
      rcases hC with ⟨rfl, rfl⟩ | rfl | ⟨rfl, hs⟩ | rfl
      · exact ⟨_, 0, Or.inl ⟨by omega, Or.inl (back_turn hb0)⟩⟩
      · exact ⟨k, c, Or.inl ⟨by omega, Or.inr (enter_turn ly)⟩⟩
      · exact ⟨_, c, Or.inl ⟨by omega, Or.inr (rest_turn f1 hs)⟩⟩
      · exact ⟨k, c, Or.inl ⟨by omega, Or.inl (back_home_turn ly)⟩⟩

/-- **Item (1b) for the back end that pushes.** As in `twoColourTurnLeave_reach`. If the back end, on seeing the front end
with colour `u`, pushes toward the middle particle, then the front end goes to a free node on seeing it expanded, with
some colour `a`: the other two are committed and cannot move before. -/
theorem twoColourTurnLeave_push (h2 : P.colours = 2) {d τ : ZMod 6} {u : Fin (P.extra + 1)} (sp : Split P d τ u 0)
    (hu : u ≠ 0) {β φ : ZMod 6} (hb0 : (backSees P d β 0 0).2 = .stay)
    (hl : ∀ y, (frontSees P d φ none u 0).2 = .toward y → y = 0) (hy : (backSees P d β 0 u).2 = .toward 0) :
    ∃ a z, z ≠ 0 ∧ (frontSees P d φ (some 0) a 0).2 = .toward z := by
  by_contra hn
  obtain ⟨a, st⟩ := twoColourTurnLeave_reach P hS h2 sp hu hb0 hl
  have st' := st.back (t := some 0) hy
  generalize (backSees P d β 0 u).1.getD a = k at st'
  have no : ∀ z, (frontSees P d φ (some 0) k 0).2 = .toward z → z = 0 := fun z hz => by
    by_contra z0
    exact hn ⟨k, z, z0, hz⟩
  have boxes : ∀ i, Fresh.Box 4 (line d i) := fun i => (line_box d i).mono (by norm_num)
  refine twoColourTurnBack_never P hS (Inv := fun _ C => ∃ c, C = stuck d (some 0) k 0 c) ⟨u, rfl⟩ (fun b hb =>
    st' b (by rcases hb with rfl | rfl <;> norm_num [Fresh.Box]) fun i he => ?_) ?_ ?_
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
      have hm : ∀ a, mvS (stuck d (some 0) k 0 c) 0 a = ⟨-dirVec d, some 0⟩ := fun a =>
        mv_block rfl (j := 1) rfl rfl a
      simp only [turnC, committed (D := stuck d (some 0) k 0 c) (i := 0) (Option.some_ne_none _), hm]
      simp only [stuck, up0]
      rfl
    · refine ⟨c, ?_⟩
      obtain ⟨m1, m2⟩ := mid_still (P := P) (d := d) (t := some 0) (c0 := k) (m := 0) (c2 := c) (trio β τ φ 1)
      simp only [turnC, m1, m2, Function.update_eq_self]
    · refine ⟨(frontSees P d φ (some 0) k 0).1.getD c, ?_⟩
      simp only [turnC, front_eq, front_mv no]
      simp only [stuck, up2]
      rfl

/-- **The decisions that are left when the back end recolours in place**, with the answer of the back end on seeing the
empty place. Let `P` be a two-colour algorithm that solves every admitted world, in which a particle that sees nobody walks
along `δ`; the middle particle keeps the start colour after its push; the back end, in the frame `β`, stays and takes `u`
on seeing the start colour. Then for every frame `φ` of the front end one of three cases holds.
(1a) On seeing `u` the front end goes to `dirVec d + dirVec (d + h)`, `h = 0, 1, 5`. Then the back end, on seeing the empty
place, goes to `hopTo d j` with `j = 2, 3, 4` only if its walk from there leads home, and in the frame `τ + 3` it has the
colour `u` afterwards.
(1a') The front end goes to one of the two free nodes next to the middle particle, `h = 2, 4`.
(1b) The front end takes `u` on seeing `0` or on seeing `u`, and the back end, on seeing `u`, pushes, and then the front end
goes to a free node on seeing it expanded; or it hops to `hopTo d 1` or `hopTo d 5`; or it hops to `hopTo d j`, `j = 2, 3, 4`,
and its walk from there leads home, or the front end, on seeing only the middle particle, goes to a free node in sight of
`hopTo d j`. -/
theorem twoColourTurnLeave_open (h2 : P.colours = 2) {δ : ZMod 6} (hδ : (P.rule (seesNobody _)).2 = .expand δ)
    {d τ : ZMod 6} {u : Fin (P.extra + 1)} (sp : Split P d τ u 0) (hu : u ≠ 0) {β : ZMod 6}
    (hb0 : (backSees P d β 0 0).2 = .stay) (hbu : (backSees P d β 0 0).1.getD 0 = u) (φ : ZMod 6) :
    (∃ h : ZMod 6, (h = 0 ∨ h = 1 ∨ h = 5) ∧ (frontSees P d φ none u 0).2 = .toward (dirVec d + dirVec (d + h)) ∧
        (∀ j : ZMod 6, j = 2 ∨ j = 3 ∨ j = 4 → (gapSees P d β 0).2 = .toward (hopTo d j) →
          hopTo d j + dirVec (β + δ) = -dirVec d) ∧
        (β = τ + 3 → (gapSees P d β 0).1.getD u = u)) ∨
      (∃ h : ZMod 6, (h = 2 ∨ h = 4) ∧ (frontSees P d φ none u 0).2 = .toward (dirVec d + dirVec (d + h))) ∨
      (((frontSees P d φ none 0 0).1.getD 0 = u ∨ (frontSees P d φ none u 0).1.getD 0 = u) ∧
        (((backSees P d β 0 u).2 = .toward 0 ∧ ∃ a z, z ≠ 0 ∧ (frontSees P d φ (some 0) a 0).2 = .toward z) ∨
          (backSees P d β 0 u).2 = .toward (hopTo d 1) ∨ (backSees P d β 0 u).2 = .toward (hopTo d 5) ∨
          ∃ j : ZMod 6, (j = 2 ∨ j = 3 ∨ j = 4) ∧ (backSees P d β 0 u).2 = .toward (hopTo d j) ∧
            (hopTo d j + dirVec (β + δ) = -dirVec d ∨
              ∃ z, z ≠ 0 ∧ (loneSees P d φ 0).2 = .toward z ∧ Near (hopTo d j) z))) := by
  by_cases hf : ∃ y, y ≠ 0 ∧ (frontSees P d φ none u 0).2 = .toward y
  · obtain ⟨y, y0, hy⟩ := hf
    have st := (Stuck.start sp.push.1 sp.push.2 β φ).back (t := none) hb0
    rw [hbu] at st
    have one : ∀ h : ZMod 6, h = 0 ∨ h = 1 ∨ h = 5 → y = dirVec d + dirVec (d + h) →
        (∀ j : ZMod 6, j = 2 ∨ j = 3 ∨ j = 4 → (gapSees P d β 0).2 = .toward (hopTo d j) →
          hopTo d j + dirVec (β + δ) = -dirVec d) ∧ (β = τ + 3 → (gapSees P d β 0).1.getD u = u) := by
      rintro h hh rfl
      obtain ⟨o1, -, o3⟩ := out_nodes d h hh
      refine ⟨fun j hj hg => twoColourTurnLeave_walk P hS hδ hj st hy y0 o1 (o3 j hj) hg, ?_⟩
      rintro rfl
      exact two_colours h2 (twoColourTurnLeave_colour P hS ⟨δ, hδ⟩ st hy y0 o1) hu
    obtain ⟨f, hf⟩ := front_next hy
    obtain rfl | rfl | rfl | rfl | rfl | rfl := six_cases d f
    · exact Or.inl ⟨0, Or.inl rfl, hf ▸ hy, one 0 (Or.inl rfl) hf⟩
    · exact Or.inl ⟨1, Or.inr (Or.inl rfl), hf ▸ hy, one 1 (Or.inr (Or.inl rfl)) hf⟩
    · exact Or.inr (Or.inl ⟨2, Or.inl rfl, hf ▸ hy⟩)
    · exact absurd (hf.trans ((by decide +kernel : ∀ d : ZMod 6, dirVec d + dirVec (d + 3) = 0) d)) y0
    · exact Or.inr (Or.inl ⟨4, Or.inr rfl, hf ▸ hy⟩)
    · exact Or.inl ⟨5, Or.inr (Or.inr rfl), hf ▸ hy, one 5 (Or.inr (Or.inr rfl)) hf⟩
  · have hl : ∀ y, (frontSees P d φ none u 0).2 = .toward y → y = 0 := fun y hy => by
      by_contra y0
      exact hf ⟨y, y0, hy⟩
    obtain ⟨hb, ht⟩ := (twoColourTurnLeave_left P h2 hS sp hu hb0 φ).resolve_left hf
    refine Or.inr (Or.inr ⟨ht, ?_⟩)
    have far : ∀ j : ZMod 6, j = 2 ∨ j = 3 ∨ j = 4 → (backSees P d β 0 u).2 = .toward (hopTo d j) →
        hopTo d j + dirVec (β + δ) = -dirVec d ∨
          ∃ z, z ≠ 0 ∧ (loneSees P d φ 0).2 = .toward z ∧ Near (hopTo d j) z := fun j hj hy => by
      by_contra hcon
      obtain ⟨hw, hz⟩ := not_or.1 hcon
      exact twoColourTurnLeave_far P hS h2 hδ sp hu hb0 hl hj hw (fun z h1 h0 hN => hz ⟨z, h0, h1, hN⟩) hy
    cases hd : (backSees P d β 0 u).2 with
    | stay => exact absurd hd hb
    | toward y =>
      rw [hd] at far
      obtain ⟨g, hg⟩ := back_next hd
      obtain rfl | rfl | rfl | rfl | rfl | rfl := six_cases d g
      · obtain rfl : y = 0 := hg.trans (by simp)
        exact Or.inl ⟨rfl, twoColourTurnLeave_push P hS h2 sp hu hb0 hl hd⟩
      · exact Or.inr (Or.inl (congrArg _ hg))
      · have e : Silbot.Decision.toward y = .toward (hopTo d 2) := congrArg _ hg
        exact Or.inr (Or.inr (Or.inr ⟨2, Or.inl rfl, e, far 2 (Or.inl rfl) e⟩))
      · have e : Silbot.Decision.toward y = .toward (hopTo d 3) := congrArg _ hg
        exact Or.inr (Or.inr (Or.inr ⟨3, Or.inr (Or.inl rfl), e, far 3 (Or.inr (Or.inl rfl)) e⟩))
      · have e : Silbot.Decision.toward y = .toward (hopTo d 4) := congrArg _ hg
        exact Or.inr (Or.inr (Or.inr ⟨4, Or.inr (Or.inr rfl), e, far 4 (Or.inr (Or.inr rfl)) e⟩))
      · exact Or.inr (Or.inr (Or.inl (congrArg _ hg)))

end Leave

end MobilityMatters.Survey.BlackHoleSearchAmoebots
