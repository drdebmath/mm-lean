module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourTurnPush

@[expose] public section

/-!
# Two colours and the exact goal: the back end after the push of the middle particle

Hub task #7450 (continues #7443). Model: `ParticleModel.lean`, unchanged, with its declared restrictions
(three particles, no Δ start, "exact" means that every survivor names the black hole), and rotations fixed
for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages.
Terms of `TwoColourTurnPush.lean`: the middle particle (frame `τ`, colour `m`) is expanded toward the *front end* (frame
`φ`, on `dirVec d`); the *back end* (frame `β`) is on `-dirVec d`; `Stuck`: some run leads there and nobody has left the
start nodes. "Solver": `P` solves every admitted world. `δ`: the local direction in which a particle walks that sees
nobody, so the back end then walks along `β + δ`. *Out of sight*: the back end is on `hopTo d j`, `j = 2, 3, 4`, more than
two hops from `dirVec d`. `loneSees`: what the front end decides when it sees only the middle particle.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for walkers | `twoColourExact_left_walk` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; not treated here |
| not in the source: a run in which nobody ever leaves | `twoColourTurnBack_never` | PROVED (CONDITIONAL: solver; the configuration is reached with the hole on `(0, 5)` and on `(1, 5)`; an invariant under the turns `six`; under it everybody is alive and in `Box 4`). `P` need not be a walker; every number of colours |
| not in the source: after a hop with the colour of the middle particle, the front end does not leave | `twoColourTurnBack_equal` | PROVED (CONDITIONAL: `Walks P`; solver; `Stuck` with `t = none` and `β = τ + 3`; the back end goes to a free node and then has colour `m`). Every node of the hop, every number of colours |
| not in the source: when the back end goes out of sight, the front end does not leave, before or after the hop | `twoColourTurnBack_walk` | PROVED (CONDITIONAL: `P` walks along `δ`; solver; `Stuck` with `t = none`; the back end goes to `hopTo d j`, `j = 2, 3, 4`; `hw`: its walk from there does not lead to `-dirVec d`; `hn`: the node of the front end is not in sight of `hopTo d j`). Every number of colours |
| not in the source: then the front end must take another colour, and the back end must answer with another decision | `twoColourTurnBack_answer` | PROVED (CONDITIONAL: as `_walk`, with `near` in place of `hn`: seeing only the middle particle, the front end does not go to a free node in sight of `hopTo d j`). Every number of colours |
| not in the source: item (1) and part of item (2) of the task, for the back end that hops | `twoColourTurnBack_split` | PROVED (CONDITIONAL: `P` walks along `δ`; solver; `P.colours = 2`; the middle particle in the frame `ρ` goes to a free node when it sees contracted ends of colour `u` on the row) |
| the same for the hop straight away from the middle particle, `j = 3` | `TwoColourTurnBack.Hops.straight` | PROVED (CONDITIONAL: `Hops`; `hw`). No condition on the front end |
| not in the source: item (1), `m = 0` is impossible | - | NOT PROVED and not refuted; what is left is named below |
| not in the source: item (2), `m = u` is impossible | - | NOT PROVED and not refuted |
| not in the source: item (3), case (b), structure `Pushed`, is impossible | - | NOT PROVED and not refuted; not treated here |
| not in the source: item (4), the ends are not next to the middle particle | - | NOT PROVED and not refuted; not treated here |

**No survey row is proved here**: `obligation_lb_DiLuna2026Proximity_exact_1` needs `thm4`. No walker that
solves every admitted world is known; if there is none, the theorems with this hypothesis are vacuous, as
Theorem 4 would have it.

## The argument

*Walking on* (`ready_walks`). The back end is on `y`, out of sight, the front end goes to `z` and the middle particle
enters `dirVec d`. Now the back end sees nobody and walks on to `w = y + dirVec (β + δ)`. If `w` is a new node, the hole can
be on `y` or on `w`, and the two survivors are the same (`twoColourTurnHop_same`). The front end cannot tell whether the
back end on `y` is dead or alive, and its decision can also be taken before the hop, or during it.

*Equal colours* (`equal_false`). The hole is on `z`. The middle particle and the back end on `y` survive in opposite frames
with the same colour, so the hole is their midpoint (`twoColourTurnAbout_apart`), which it is not.

*To and fro* (`_answer`). Out of sight, each end sees only the middle particle, so both decisions are fixed once and for
all: the front end stays, and the back end rests on `y` or goes back to its start node (`twoColourTurnPush_second`). If it
goes to `y` again for each colour that the front end then has, nobody ever visits another node, against `_never`.

## What is left

For a back end that goes out of sight on seeing the start colour, in the frame `β`: the frame with
`hopTo d j + dirVec (β + δ) = -dirVec d` (one for each `j`); for `j = 2, 4` a front end that goes to the one free node in
sight of `hopTo d j`; or the front end takes `u` on seeing only the middle particle, and the back end does something else
on seeing `u`. For a back end that hops next to the middle particle (`j = 1, 5`) only `twoColourTurnBack_equal` is known. A
back end that recolours in place is not treated beyond `Split`.

## The search (a guide, not a proof)

`fr.cpp` of #7421 with the decisions fixed by `h1.py`, `h2.py`, `h3.py` (ownscratch/lane7/7450), about 15 CPU-minutes,
straight starts in all frames, middle particle in the frame `d` or `d + 3`. The back end hops out of sight in all its
frames and the front end then leaves: contradictory in 0.4 s for every pair of nodes. The same with the hop in the one
excepted frame: mostly no contradiction in 4 s. A hop to `j = 1, 5` with the start colour, `m = 0`, and the front end then
leaves: contradictory at once; with the colour `u`: no contradiction in 2 s. The back end recolours in place, the front
end leaves, and the back end follows with a hop: many cases are contradictory within 1.5 s, but others, and a back end that
then stays, are not decided in 2 s.

Import closure: 56 files (budget 64).
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourPush
open TwoColourFollow TwoColourTurnAbout TwoColourTurnFrames TwoColourTurnHome TwoColourTurnHop TwoColourTurnPush

namespace TwoColourTurnBack

/-! ## The nodes -/

/-- The nodes `hopTo d j` with `j = 2, 3, 4` are not in sight of `dirVec d`, and their only neighbour on the row is
`-dirVec d`. -/
theorem far_nodes : ∀ d j : ZMod 6, j = 2 ∨ j = 3 ∨ j = 4 →
    ¬ Near (hopTo d j) (dirVec d) ∧ ¬ Near (dirVec d) (hopTo d j) ∧ hopTo d j ≠ 0 ∧
      ∀ g, hopTo d j + dirVec g ≠ 0 ∧ hopTo d j + dirVec g ≠ dirVec d ∧ hopTo d j + dirVec g ≠ hopTo d j := by
  decide +kernel

/-- From `hopTo d 3`, two steps behind the middle particle, no node that the front end can enter is in sight. -/
theorem straight_far : ∀ d f : ZMod 6, dirVec d + dirVec f ≠ 0 → ¬ Near (hopTo d 3) (dirVec d + dirVec f) := by
  decide +kernel

/-! ## The configurations after the hop of the back end -/

/-- The back end stands on `y`, contracted; the middle particle is still expanded toward the front end. -/
def away {c : ℕ} (d : ZMod 6) (y : Node) (k m c2 : Fin c) (a : Bool) : Config c :=
  ⟨![⟨y, none⟩, ⟨0, some (dirVec d)⟩, ⟨dirVec d, none⟩], ![k, m, c2], ![a, true, true]⟩

/-- The front end has gone on to `z`, and the middle particle has entered `dirVec d`. -/
def parted {c : ℕ} (d : ZMod 6) (y z : Node) (k m c2 : Fin c) (a a' : Bool) : Config c :=
  ⟨![⟨y, none⟩, ⟨dirVec d, none⟩, ⟨z, none⟩], ![k, m, c2], ![a, true, a']⟩

/-- The back end on `y` is expanded toward its start node. -/
def ret {c : ℕ} (d : ZMod 6) (y : Node) (k m c2 : Fin c) : Config c :=
  ⟨![⟨y, some (-dirVec d)⟩, ⟨0, some (dirVec d)⟩, ⟨dirVec d, none⟩], ![k, m, c2], ![true, true, true]⟩

/-- What the front end decides in the frame `φ`, when it sees only the middle particle, of colour `m`, expanded toward
it. No boundary is in range. -/
def loneSees (P : Algo) (d φ : ZMod 6) (m : Fin (P.extra + 1)) : Decided (P.extra + 1) :=
  decision P (wide 0) (away d (-dirVec d) 0 m 0 false) 2 ⟨φ, false⟩

/-- What the back end decides on `y` in the frame `β`, when it sees only the middle particle, of colour `m`. -/
def outSees (P : Algo) (d β : ZMod 6) (y : Node) (m : Fin (P.extra + 1)) : Decided (P.extra + 1) :=
  decision P (wide 0) (away d y 0 m 0 true) 0 ⟨β, false⟩

section Sees
variable {P : Algo} {d β τ φ : ZMod 6} {y z b : Node} {k m c2 : Fin (P.extra + 1)}

/-- Cells that agree up to two hops give the same decision. -/
theorem same_sight {A : Area} {C C' : Config (P.extra + 1)} {i : Fin 3} {o : LocalOrientation}
    (hs : C.shape i = C'.shape i)
    (h : ∀ x, x ≠ (C'.shape i).head → Near (C'.shape i).head x → C.at x = C'.at x ∧
      ∀ j, C'.at x = some j → C.shape j = C'.shape j ∧ C.colour j = C'.colour j) :
    decision P A C i o = decision P A C' i o := by
  have key : ∀ x, Near (C'.shape i).head x →
      cell A C (C'.shape i).head o x = cell A C' (C'.shape i).head o x := by
    intro x hx
    unfold cell
    split_ifs with h0 h1
    · rfl
    swap
    · rfl
    obtain ⟨e1, e2⟩ := h x h1 hx
    rw [e1]
    cases hj : C'.at x with
    | none => rfl
    | some j =>
      obtain ⟨e3, e4⟩ := e2 j hj
      simp only [e3, e4]
  have hl : look A C i o = look A C' i o := by
    unfold look
    simp only [hs, View.mk.injEq]
    refine ⟨funext fun d => key _ ?_, funext fun d => funext fun e => key _ ?_, trivial⟩
    · exact Or.inr ⟨fun h => Fresh.dirVec_ne _ (by simpa using h), _, Or.inl rfl⟩
    · by_cases hx : (C'.shape i).head + dirVec (o.toGlobal d) + dirVec (o.toGlobal e) = (C'.shape i).head
      · exact Or.inl hx
      · exact Or.inr ⟨hx, _, Or.inr ⟨_, rfl⟩⟩
  unfold decision
  rw [hl, hs]

/-- The front end does not see the back end on `y`, dead or alive. -/
theorem lone_eq (h : ¬ Near (dirVec d) y) (a : Bool) :
    decision P (wide 0) (away d y k m c2 a) 2 (trio β τ φ 2) = loneSees P d φ m := by
  refine same_sight rfl fun x hx hN => ?_
  change x ≠ dirVec d at hx
  have h1 : y ≠ x := by rintro rfl; exact h hN
  by_cases h3 : (0 : Node) = x
  · subst h3
    have e : ∀ (y : Node) (k c : Fin (P.extra + 1)) (a : Bool), (a = false ∨ y ≠ 0) →
        (away d y k m c a).at 0 = some 1 := fun y k c a h => by
      rcases h with rfl | h <;> simp_all [Config.at, away]
    rw [e _ _ _ _ (Or.inr h1), e _ _ _ _ (Or.inl rfl)]
    refine ⟨rfl, fun j hj => ?_⟩
    obtain rfl := Option.some.inj hj
    exact ⟨rfl, rfl⟩
  · have e : ∀ (y : Node) (k c : Fin (P.extra + 1)) (a : Bool), (a = false ∨ y ≠ x) →
        (away d y k m c a).at x = none := fun y k c a h => by
      have := Ne.symm hx
      rcases h with rfl | h <;> simp_all [Config.at, away]
    rw [e _ _ _ _ (Or.inr h1), e _ _ _ _ (Or.inl rfl)]
    exact ⟨rfl, nofun⟩

/-- The back end on `y` does not see the front end. -/
theorem out_eq (h : ¬ Near y (dirVec d)) :
    decision P (wide 0) (away d y k m c2 true) 0 (trio β τ φ 0) = outSees P d β y m := by
  refine same_sight rfl fun x hx hN => ?_
  change x ≠ y at hx
  have h1 : dirVec d ≠ x := by rintro rfl; exact h hN
  have h2 := Ne.symm hx
  by_cases h3 : (0 : Node) = x
  · have e : ∀ k c : Fin (P.extra + 1), (away d y k m c true).at x = some 1 := fun k c => by
      simp_all [Config.at, away]
    rw [e, e]
    refine ⟨rfl, fun j hj => ?_⟩
    obtain rfl := Option.some.inj hj
    exact ⟨rfl, rfl⟩
  · have e : ∀ k c : Fin (P.extra + 1), (away d y k m c true).at x = none := fun k c => by
      simp_all [Config.at, away]
    rw [e, e]
    exact ⟨rfl, nofun⟩

/-- A back end that sees nobody walks on in its own direction. -/
theorem walk_eq {δ : ZMod 6} (hδ : (P.rule (seesNobody _)).2 = .expand δ) (hy : Fresh.Box 2 y)
    (h1 : ¬ Near y (dirVec d)) (h2 : ¬ Near y z) (a a' : Bool) :
    (decision P (wide 0) (parted d y z k m c2 a a') 0 (trio β τ φ 0)).2 = .toward (y + dirVec (β + δ)) := by
  have hl : look (wide 0) (parted d y z k m c2 a a') 0 ⟨β, false⟩ = seesNobody _ :=
    look_unseen (fun j _ hj hN => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact hj rfl
      · exact h1 (Or.inr hN)
      · exact h2 (Or.inr hN)) rfl (wide_clear hy) β
  have hb : (wide 0).Has (y + dirVec (β + δ)) := (wide_clear hy).one _
  change (decision P (wide 0) (parted d y z k m c2 a a') 0 ⟨β, false⟩).2 = _
  unfold decision
  rw [hl]
  change resolve _ _ _ (P.rule (seesNobody _)).2 = _
  rw [hδ]
  exact ite_eq_left hb

end Sees

/-! ## The front end leaves while the back end is on its new node -/

section Leave
variable {P : Algo} {A : Area} {b : Node} {st : Fin 3 → Node} {o : Fin 3 → LocalOrientation} {J : Fin 3 → Prop}
  {F : Node → Prop} {D : Config (P.extra + 1)} {q : Fin 3 → Option (Decided (P.extra + 1))}

/-- A particle looks and moves at once, while others may have decisions pending. -/
theorem shy_act (h : Shy P ⟨A, b, st⟩ o J F ⟨D, q⟩) {i : Fin 3} (hi : ¬ J i) (ha : D.alive i = true) (hq : q i = none)
    {a : Decided (P.extra + 1)} (hd : decision P A D i (o i) = a) {T : Silbot.Shape} (hT : mvS D i a.2 = T)
    (hc : Clear A T.head ∧ ¬ F T.head) :
    Shy P ⟨A, b, st⟩ o J F ⟨⟨Function.update D.shape i T, Function.update D.colour i (a.1.getD (D.colour i)),
      Function.update D.alive i (decide (T.head ≠ b))⟩, q⟩ := by
  have s := shy_move (shy_look h hi ha hq hd) (i := i) ha (Function.update_self _ _ _) hT hc
  rwa [Function.update_idem, ← hq, Function.update_eq_self] at s

end Leave

section Trip
variable {P : Algo} {d β τ φ : ZMod 6} {y z b : Node} {k m c0 c2 : Fin (P.extra + 1)}
  {a : Option (Fin (P.extra + 1))}

/-- The nodes: the back end stands on `y` and the front end is about to go to `z`. -/
structure Free (d : ZMod 6) (y z : Node) : Prop where
  hop : ∃ g, y = -dirVec d + dirVec g
  go : ∃ f, z = dirVec d + dirVec f
  y0 : y ≠ 0
  z0 : z ≠ 0

theorem Free.ne (h : Free d y z) : z ≠ y := by
  obtain ⟨g, hg⟩ := h.hop
  obtain ⟨f, hf⟩ := h.go
  rw [hf, hg]
  exact back_front d f g (hf ▸ h.z0)

theorem Free.y_line (h : Free d y z) (i : Fin 3) : line d i ≠ y := by
  obtain ⟨g, hg⟩ := h.hop
  obtain ⟨g1, g2⟩ := back_nodes d g
  rw [← hg] at g1 g2
  obtain rfl | rfl | rfl := TwoColourTurn.three i
  · exact g1.symm
  · exact h.y0.symm
  · exact g2.symm

theorem Free.z_line (h : Free d y z) (i : Fin 3) : line d i ≠ z := by
  obtain ⟨f, hf⟩ := h.go
  obtain ⟨n0, n2, -, -⟩ := front_nodes d f (hf ▸ h.z0)
  rw [← hf] at n0 n2
  obtain rfl | rfl | rfl := TwoColourTurn.three i
  · exact n0.symm
  · exact h.z0.symm
  · exact n2.symm

theorem Free.y_box (h : Free d y z) : Fresh.Box 2 y := by
  obtain ⟨g, hg⟩ := h.hop
  rw [hg]; exact (line_box d 0).add g

theorem Free.z_box (h : Free d y z) : Fresh.Box 2 z := by
  obtain ⟨f, hf⟩ := h.go
  rw [hf]; exact (line_box d 2).add f

/-- The front end carries out its decision to go to `z`, and the middle particle enters `dirVec d`. -/
theorem leave (hf : Free d y z) (hb : dirVec d ≠ b)
    (h : Run P d b β τ φ ⟨away d y k m c2 (decide (y ≠ b)), ![none, none, some (a, .toward z)]⟩) :
    Run P d b β τ φ ⟨parted d y z k m (a.getD c2) (decide (y ≠ b)) (decide (z ≠ b)), fun _ => none⟩ := by
  have ly := hf.y_line
  have lz := hf.z_line
  have d0 := Fresh.dirVec_ne d
  obtain ⟨f, hz⟩ := hf.go
  have s1 := shy_move h (i := 2) rfl (a := (a, .toward z)) rfl (T := ⟨dirVec d, some z⟩) (by
    refine mv_go rfl ⟨f, hz⟩ (fun j _ h => ?_) fun j _ h => ?_ <;> obtain rfl | rfl | rfl := TwoColourTurn.three j
    · exact nomatch h.2
    · exact d0 h.1.symm
    · exact nomatch h.2
    · exact nomatch h.2
    · exact lz 1 h.1
    · exact nomatch h.2) (h.clear 2)
  simp only [away, up2, ← no_pending, decide_eq_true hb] at s1
  have s2 := shy_turn s1 (i := 2) (fun h => h) rfl (committed (Option.some_ne_none _) _) (T := ⟨z, none⟩)
    (mv_in (p := dirVec d) rfl (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact hf.ne.symm
      · exact lz 1
      · exact lz 2) _) ⟨wide_clear hf.z_box, fun h => h⟩
  simp only [up2] at s2
  have s3 := shy_turn s2 (i := 1) (fun h => h) rfl (committed (Option.some_ne_none _) _) (T := ⟨dirVec d, none⟩)
    (mv_in (p := 0) rfl (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact (ly 2).symm
      · exact d0.symm
      · exact (lz 2).symm) _) ⟨home_clear d 2, fun h => h⟩
  simp only [up1, decide_eq_true hb] at s3
  exact s3

/-- The back end is on its new node `y`, and the front end is about to go to `z`; the hole can be on any other node near
the row, and also on `y`. -/
def Ready (P : Algo) (d β τ φ : ZMod 6) (y z : Node) (k m c2 : Fin (P.extra + 1)) (a : Option (Fin (P.extra + 1))) :
    Prop :=
  ∀ b, Fresh.Box 3 b → (∀ i, line d i ≠ b) →
    Run P d b β τ φ ⟨away d y k m c2 (decide (y ≠ b)), ![none, none, some (a, .toward z)]⟩

/-- **Equal colours.** The hole is on `z`; the back end on `y` and the middle particle survive, and the hole is not
their midpoint. -/
theorem equal_false (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w) (hf : Free d y z)
    (h : Run P d z (τ + 3) τ φ ⟨away d y m m c2 true, ![none, none, some (a, .toward z)]⟩) : False := by
  have hy : decide (y ≠ z) = true := decide_eq_true hf.ne.symm
  rw [← hy] at h
  have s := leave hf (hf.z_line 2) h
  simp only [hy, ne_eq, not_true_eq_false, decide_false] at s
  obtain ⟨g, hg⟩ := hf.hop
  obtain ⟨f, hz⟩ := hf.go
  refine (front_nodes d f (hz ▸ hf.z0)).2.2.2 g ?_
  rw [← hz, ← hg]
  exact twoColourTurnAbout_apart P hW hS (row_admitted (hf.z_box.mono (by norm_num)) hf.z_line) (trio_ok _ _ _) s
    (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) (Or.inr rfl) rfl rfl rfl rfl rfl rfl rfl rfl

/-- **The back end walks on.** If it sees nobody from `y`, its next node is a start node: otherwise the hole could be
there or on `y`, and the two survivors would be the same. -/
theorem ready_walks {δ : ZMod 6} (hδ : (P.rule (seesNobody _)).2 = .expand δ)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w) (hf : Free d y z) (h1 : ¬ Near y (dirVec d)) (h2 : ¬ Near y z)
    (h : Ready P d β τ φ y z k m c2 a) : ∃ i, line d i = y + dirVec (β + δ) := by
  by_contra hcon
  have lw : ∀ i, line d i ≠ y + dirVec (β + δ) := fun i he => hcon ⟨i, he⟩
  have ly := hf.y_line
  have yz : z ≠ y := hf.ne
  have bw : Fresh.Box 3 (y + dirVec (β + δ)) := hf.y_box.add _
  have hd := walk_eq (β := β) (τ := τ) (φ := φ) (k := k) (m := m) (c2 := a.getD c2) hδ hf.y_box h1 h2 true true
  have r1 := leave hf (ly 2) (h y (hf.y_box.mono (by norm_num)) ly)
  have r2 := leave hf (lw 2) (h _ bw lw)
  have wy : y ≠ y + dirVec (β + δ) := fun h => Fresh.dirVec_ne _ (by simpa using h.symm)
  have wz : z ≠ y + dirVec (β + δ) := fun he => h2 (Or.inr ⟨yz, _, Or.inl he⟩)
  generalize hw : y + dirVec (β + δ) = w at *
  simp only [ne_eq, not_true_eq_false, decide_false, yz, not_false_eq_true, decide_true] at r1
  simp only [ne_eq, wy, wz, not_false_eq_true, decide_true] at r2
  obtain ⟨e, he⟩ : ∃ e, decision P (wide 0) (parted d y z k m (a.getD c2) true true) 0 (trio β τ φ 0) =
      (e, .toward w) := ⟨_, Prod.ext rfl hd⟩
  have s1 := shy_turn r2 (i := 0) (fun h => h) rfl he (T := ⟨y, some w⟩) (by
    refine mv_go rfl ⟨_, hw.symm⟩ (fun j _ h => ?_) fun j _ h => ?_ <;>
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

/-- The last step of the hop, with a decision of the front end pending. -/
theorem enter (hf : Free d y z)
    (h : Run P d b β τ φ ⟨stuck d (some y) k m c2, ![none, none, some (a, .toward z)]⟩) :
    Run P d b β τ φ ⟨away d y k m c2 (decide (y ≠ b)), ![none, none, some (a, .toward z)]⟩ := by
  have ly := hf.y_line
  have s := shy_act h (i := 0) (fun h => h) rfl rfl (committed (Option.some_ne_none _) _) (T := ⟨y, none⟩)
    (mv_in (p := -dirVec d) rfl (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact ly 0
      · exact ly 1
      · exact ly 2) _) ⟨wide_clear hf.y_box, fun h => h⟩
  simp only [stuck, up0] at s
  exact s

/-- The front end looks while the back end is expanded toward `y`. -/
theorem ready_out (hf : Free d y z) (h : Stuck P d β τ φ (some y) k m c2)
    (hd : (frontSees P d φ (some y) k m).2 = .toward z) :
    Ready P d β τ φ y z k m c2 (frontSees P d φ (some y) k m).1 := by
  intro b hb hl
  have s := shy_look (h b (hb.mono (by norm_num)) hl) (i := 2) (fun h => h) rfl rfl (front_eq.trans (Prod.ext rfl hd :
    frontSees P d φ (some y) k m = ((frontSees P d φ (some y) k m).1, .toward z)))
  rw [no_pending, up2] at s
  exact enter hf s

/-- The front end looks while the back end is still at home; then the back end hops. -/
theorem ready_home (hf : Free d y z) (h : Stuck P d β τ φ none c0 m c2) (hy : (backSees P d β m c2).2 = .toward y)
    (hd : (frontSees P d φ none c0 m).2 = .toward z) :
    Ready P d β τ φ y z ((backSees P d β m c2).1.getD c0) m c2 (frontSees P d φ none c0 m).1 := by
  intro b hb hl
  have s := shy_look (h b (hb.mono (by norm_num)) hl) (i := 2) (fun h => h) rfl rfl (front_eq.trans (Prod.ext rfl hd :
    frontSees P d φ none c0 m = ((frontSees P d φ none c0 m).1, .toward z)))
  rw [no_pending, up2] at s
  have s2 := shy_act s (i := 0) (fun h => h) rfl rfl back_eq (back_mv (t := some y) hy) (s.clear 0)
  have h0 : -dirVec d ≠ b := hl 0
  simp only [stuck, up0, decide_eq_true h0] at s2
  exact enter hf s2

/-- The front end looks when the back end is on `y`, out of sight. -/
theorem ready_away (hf : Free d y z) (far : ¬ Near (dirVec d) y) (h : Stuck P d β τ φ none c0 m c2)
    (hy : (backSees P d β m c2).2 = .toward y) (hd : (loneSees P d φ m).2 = .toward z) :
    Ready P d β τ φ y z ((backSees P d β m c2).1.getD c0) m c2 (loneSees P d φ m).1 := by
  intro b hb hl
  have s := shy_look (i := 2) (back_goes h hy hf.y0 (hb.mono (by norm_num)) hl) (fun h => h) rfl rfl
    ((lone_eq far _).trans (Prod.ext rfl hd : loneSees P d φ m = ((loneSees P d φ m).1, .toward z)))
  rw [no_pending, up2] at s
  exact s

end Trip

/-! ## Runs in which nobody ever leaves -/

/-- The configuration after a turn of `t`, if nobody enters the hole; `none` is no turn. -/
def turnC (P : Algo) (A : Area) (o : Fin 3 → LocalOrientation) (C : Config (P.extra + 1)) :
    Option (Fin 3) → Config (P.extra + 1)
  | none => C
  | some i => ⟨Function.update C.shape i (mvS C i (decision P A C i (o i)).2),
      Function.update C.colour i ((decision P A C i (o i)).1.getD (C.colour i)), C.alive⟩

theorem Shy.reached {P : Algo} {w : World} {o : Fin 3 → LocalOrientation} {J : Fin 3 → Prop} {F : Node → Prop}
    {s : State (P.extra + 1)} (h : Shy P w o J F s) : Reached P w o s := by
  induction h with
  | start _ => exact .start
  | step _ hl _ _ ih => exact ih.step hl

/-- The events of a sequence of turns. -/
def turns (t : ℕ → Fin 3) (n : ℕ) : Silbot.Event (Fin 3) := if n % 2 = 0 then .look (t (n / 2)) else .move (t (n / 2))

theorem turns_even (t : ℕ → Fin 3) (n : ℕ) : turns t (2 * n) = .look (t n) := by
  unfold turns
  rw [show 2 * n % 2 = 0 by omega, show 2 * n / 2 = n by omega]; rfl

theorem turns_odd (t : ℕ → Fin 3) (n : ℕ) : turns t (2 * n + 1) = .move (t n) := by
  unfold turns
  rw [show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]; rfl

/-- Six turns: the back end four times, then the front end, then the middle particle. -/
def six (n : ℕ) : Fin 3 := if n % 6 = 4 then 2 else if n % 6 = 5 then 1 else 0

end TwoColourTurnBack

open TwoColourTurnBack

/-- **Nobody ever leaves.** Let `P` solve every admitted world, with any number of colours; it need not be a walker. No
configuration `C` that is reached from the straight start, with the hole on `(0, 5)` or on `(1, 5)`, has an invariant
`Inv` under the turns of `six` that keeps everybody alive and near the row. The survivors could not tell the two holes
apart. -/
theorem twoColourTurnBack_never (P : Algo) (hS : ∀ w : World, w.Admitted → Solves .exact P w) {d β τ φ : ZMod 6}
    {Inv : ℕ → Config (P.extra + 1) → Prop} {C : Config (P.extra + 1)} (h0 : Inv 0 C)
    (hr : ∀ b, b = ((0, 5) : Node) ∨ b = (1, 5) → Run P d b β τ φ ⟨C, fun _ => none⟩)
    (al : ∀ n C, Inv n C → (∀ i, C.alive i = true) ∧ ∀ i, Fresh.Box 4 (C.shape i).head)
    (step : ∀ n C, Inv n C → Inv (n + 1) (turnC P (wide 0) (trio β τ φ) C (some (six n)))) : False := by
  let D : ℕ → Config (P.extra + 1) := fun n => Nat.rec C (fun n C => turnC P (wide 0) (trio β τ φ) C (some (six n))) n
  have inv : ∀ n, Inv n (D n) := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih => exact step n _ ih
  have ne : ∀ b, b = ((0, 5) : Node) ∨ b = (1, 5) → ∀ x, Fresh.Box 4 x → x ≠ b := by
    rintro b hb x hx rfl
    rcases hb with rfl | rfl <;> norm_num [Fresh.Box] at hx
  have key : ∀ b, b = ((0, 5) : Node) ∨ b = (1, 5) → ∃ T, ∀ t ≥ T,
      candidates P (wide 0) (D t) 0 (trio β τ φ 0) = {b} := by
    intro b hb
    have run : ∀ n, go P ⟨wide 0, b, line d⟩ (trio β τ φ) (turns six) ⟨C, fun _ => none⟩ (2 * n) =
        ⟨D n, fun _ => none⟩ := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        obtain ⟨a1, -⟩ := al _ _ (inv n)
        obtain ⟨-, a2⟩ := al _ _ (inv (n + 1))
        have hh := a2 (six n)
        change Fresh.Box 4 (Function.update (D n).shape (six n) _ (six n)).head at hh
        rw [Function.update_self] at hh
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, TwoColourStayers.go, TwoColourStayers.go, ih, turns_even,
          turns_odd, turn_at (a1 _) rfl rfl, decide_eq_true (ne b hb _ hh), ← a1 (six n), Function.update_eq_self]
        rfl
    have adm : (⟨wide 0, b, line d⟩ : World).Admitted :=
      wide_admitted 0 d (by rcases hb with rfl | rfl <;> norm_num [Fresh.Box]) fun i =>
        ne b hb _ ((line_box d i).mono (by norm_num))
    obtain ⟨T, hT⟩ := (Shy.reached (hr b hb)).good (hS _ adm) (trio_ok β τ φ) (turns six) (fun n => by
      obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
      · rw [run, turns_even]
        exact fun x _ => ⟨fun _ => rfl, nofun⟩
      · rw [TwoColourStayers.go, run, turns_even, turns_odd, look_at ((al _ _ (inv k)).1 _) rfl rfl]
        refine fun x _ => ⟨nofun, fun he => ?_⟩
        cases he
        simp) (fun x t => by
      obtain ⟨n, hn, hx⟩ : ∃ n ≥ t, six n = x := by
        obtain rfl | rfl | rfl := TwoColourTurn.three x
        · exact ⟨6 * t, by omega, by unfold six; rw [show 6 * t % 6 = 0 by omega]; rfl⟩
        · exact ⟨6 * t + 5, by omega, by unfold six; rw [show (6 * t + 5) % 6 = 5 by omega]; rfl⟩
        · exact ⟨6 * t + 4, by omega, by unfold six; rw [show (6 * t + 4) % 6 = 4 by omega]; rfl⟩
      exact ⟨⟨2 * n, by omega, by rw [turns_even, hx]⟩, 2 * n + 1, by omega, by rw [turns_odd, hx]⟩)
    refine ⟨T, fun t ht => ?_⟩
    have := (hT (2 * t) (by omega)).2 0
    rw [run] at this
    exact this ((al _ _ (inv t)).1 0)
  obtain ⟨T, hT⟩ := key _ (Or.inl rfl)
  obtain ⟨T', hT'⟩ := key _ (Or.inr rfl)
  have := Finset.singleton_injective ((hT (T + T') (by omega)).symm.trans (hT' (T + T') (by omega)))
  exact absurd this (by decide)

section Main
variable (P : Algo) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
include hS

/-- **After a hop with the colour of the middle particle.** Let `P` be a walker that solves every admitted world, with
any number of colours. The back end, in the frame opposite to the middle particle, goes to the free node `y`, in sight
of the front end or not, and then has the colour of the middle particle. Then the front end, on seeing it there or on
seeing it expanded toward `y`, does not go to a free node. -/
theorem twoColourTurnBack_equal (hW : Walks P) {d τ φ : ZMod 6} {c0 m c2 : Fin (P.extra + 1)}
    (h : Stuck P d (τ + 3) τ φ none c0 m c2) {y z : Node} (hy : (backSees P d (τ + 3) m c2).2 = .toward y) (y0 : y ≠ 0)
    (hc : (backSees P d (τ + 3) m c2).1.getD c0 = m)
    (hd : (decision P (wide 0) (away d y m m c2 true) 2 ⟨φ, false⟩).2 = .toward z ∨
      (frontSees P d φ (some y) m m).2 = .toward z) : z = 0 := by
  by_contra z0
  have hz : ∃ f, z = dirVec d + dirVec f := hd.elim (fun h => toward_next h) front_next
  have hf : Free d y z := ⟨back_next hy, hz, y0, z0⟩
  rcases hd with hd | hd
  · have s := back_goes h hy y0 (hf.z_box.mono (by norm_num)) hf.z_line
    rw [hc, decide_eq_true hf.ne.symm] at s
    obtain ⟨e, he⟩ : ∃ e, decision P (wide 0) (away d y m m c2 true) 2 ⟨φ, false⟩ = (e, .toward z) :=
      ⟨_, Prod.ext rfl hd⟩
    have s1 := shy_look s (i := 2) (fun h => h) rfl rfl he
    rw [no_pending, up2] at s1
    exact equal_false hW hS hf s1
  · have h1 := h.back (t := some y) hy
    rw [hc] at h1
    have s := ready_out hf h1 hd z (hf.z_box.mono (by norm_num)) hf.z_line
    rw [decide_eq_true hf.ne.symm] at s
    exact equal_false hW hS hf s

/-- **When the back end goes out of sight, the front end does not leave.** Let `P` be a walker that solves every
admitted world, with any number of colours, and `δ` the local direction in which a particle walks that sees nobody. The
back end goes to `hopTo d j` with `j = 2, 3, 4`, and from there its walk does not lead back to its start node (this
excludes one frame `β`). Then the front end does not go to a free node `z` out of sight of `hopTo d j`: neither on seeing
the back end at home, before the hop, nor on seeing it expanded, nor on seeing only the middle particle. Otherwise the
back end, left alone, would walk on to a second new node. -/
theorem twoColourTurnBack_walk {δ : ZMod 6} (hδ : (P.rule (seesNobody _)).2 = .expand δ) {d β τ φ j : ZMod 6}
    (hj : j = 2 ∨ j = 3 ∨ j = 4) {c0 m c2 : Fin (P.extra + 1)} (h : Stuck P d β τ φ none c0 m c2)
    (hy : (backSees P d β m c2).2 = .toward (hopTo d j)) (hw : hopTo d j + dirVec (β + δ) ≠ -dirVec d) {z : Node}
    (hn : ¬ Near (hopTo d j) z)
    (hd : (frontSees P d φ none c0 m).2 = .toward z ∨
      (frontSees P d φ (some (hopTo d j)) ((backSees P d β m c2).1.getD c0) m).2 = .toward z ∨
      (loneSees P d φ m).2 = .toward z) : z = 0 := by
  by_contra z0
  obtain ⟨f1, f2, y0, f3⟩ := far_nodes d j hj
  have hz : ∃ f, z = dirVec d + dirVec f := by
    rcases hd with h | h | h
    · exact front_next h
    · exact front_next h
    · exact toward_next h
  have hf : Free d (hopTo d j) z := ⟨back_next hy, hz, y0, z0⟩
  have fin : ∀ {k a}, ¬ Ready P d β τ φ (hopTo d j) z k m c2 a := fun h' => by
    obtain ⟨i, hi⟩ := ready_walks hδ hS hf f1 hn h'
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact hw hi.symm
    · exact (f3 _).1 hi.symm
    · exact (f3 _).2.1 hi.symm
  rcases hd with hd | hd | hd
  · exact fin (ready_home hf h hy hd)
  · exact fin (ready_out hf (h.back (t := some _) hy) hd)
  · exact fin (ready_away hf f2 h hy hd)

/-- **The front end must answer with a new colour.** As before; `near` says that the front end, when it sees only the
middle particle, does not go to a free node in sight of `hopTo d j` (for `j = 3` there is none). Then the front end does
not leave, and after it has acted, with the colour `c'` it then has, the back end no longer goes to `hopTo d j` from its
start node. In particular `c' ≠ c2`. Otherwise the back end would go to and fro between two nodes, or rest on the second,
and nobody would ever leave. -/
theorem twoColourTurnBack_answer {δ : ZMod 6} (hδ : (P.rule (seesNobody _)).2 = .expand δ) {d β τ φ j : ZMod 6}
    (hj : j = 2 ∨ j = 3 ∨ j = 4) {c0 m c2 : Fin (P.extra + 1)} (h : Stuck P d β τ φ none c0 m c2)
    (hy : (backSees P d β m c2).2 = .toward (hopTo d j)) (hw : hopTo d j + dirVec (β + δ) ≠ -dirVec d)
    (near : ∀ z, (loneSees P d φ m).2 = .toward z → z ≠ 0 → ¬ Near (hopTo d j) z) :
    (∀ z, (loneSees P d φ m).2 = .toward z → z = 0) ∧
      (backSees P d β m ((loneSees P d φ m).1.getD c2)).2 ≠ .toward (hopTo d j) := by
  have hz : ∀ z, (loneSees P d φ m).2 = .toward z → z = 0 := fun z hd => by
    by_contra z0
    exact z0 (twoColourTurnBack_walk P hS hδ hj h hy hw (near z hd z0) (Or.inr (Or.inr hd)))
  refine ⟨hz, fun hy' => ?_⟩
  obtain ⟨f1, f2, y0, f3⟩ := far_nodes d j hj
  have second : ∀ z, (outSees P d β (hopTo d j) m).2 = .toward z → z = -dirVec d := fun z hd => by
    obtain ⟨g, hg⟩ : ∃ g, z = hopTo d j + dirVec g := toward_next hd
    have := twoColourTurnPush_second P ⟨δ, hδ⟩ hS h hy y0 (z := z)
      ((congrArg Prod.snd (out_eq (β := β) (τ := τ) (φ := φ) f1)).trans hd)
    rcases this with he | ⟨i, hi⟩
    · exact absurd (hg ▸ he) (f3 g).2.2
    · obtain rfl | rfl | rfl := TwoColourTurn.three i
      · exact hi.symm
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
  have start : ∀ b, b = ((0, 5) : Node) ∨ b = (1, 5) → Run P d b β τ φ
      ⟨away d (hopTo d j) ((backSees P d β m c2).1.getD c0) m c2 true, fun _ => none⟩ := by
    intro b hb
    have ne : ∀ x, Fresh.Box 4 x → x ≠ b := by
      rintro x hx rfl
      rcases hb with rfl | rfl <;> norm_num [Fresh.Box] at hx
    have s := back_goes h hy y0 (b := b) (by rcases hb with rfl | rfl <;> norm_num [Fresh.Box]) fun i =>
      ne _ ((line_box d i).mono (by norm_num))
    rwa [decide_eq_true (ne _ (by2.mono (by norm_num)))] at s
  have hop : ∀ c, c = c2 ∨ c = (loneSees P d φ m).1.getD c2 → (backSees P d β m c).2 = .toward (hopTo d j) := by
    rintro c (rfl | rfl)
    · exact hy
    · exact hy'
  generalize hopTo d j = y at *
  -- the single turns
  have front : ∀ k c, turnC P (wide 0) (trio β τ φ) (away d y k m c true) (some 2) =
      away d y k m ((loneSees P d φ m).1.getD c) true := by
    intro k c
    have hm : mvS (away d y k m c true) 2 (loneSees P d φ m).2 = ⟨dirVec d, none⟩ := by
      cases hd : (loneSees P d φ m).2 with
      | stay => exact mv_stay rfl
      | toward z =>
        obtain rfl := hz z hd
        exact mv_still rfl ⟨1, rfl, Or.inr ⟨rfl, rfl⟩⟩
    simp only [turnC, lone_eq f2, hm]
    simp only [away, up2]
    rfl
  have mid : ∀ k c, turnC P (wide 0) (trio β τ φ) (away d y k m c true) (some 1) = away d y k m c true := by
    intro k c
    have hm : ∀ a, mvS (away d y k m c true) 1 a = ⟨0, some (dirVec d)⟩ := fun a => mv_block rfl (j := 2) rfl rfl a
    simp only [turnC, committed (D := away d y k m c true) (i := 1) (Option.some_ne_none _), hm]
    simp only [away, up1]
    rfl
  have boxes : ∀ i, Fresh.Box 4 (line d i) := fun i => (line_box d i).mono (by norm_num)
  have b4 : Fresh.Box 4 y := by2.mono (by norm_num)
  have ok : ∀ k c, (∀ i, (away d y k m c true).alive i = true) ∧
      ∀ i, Fresh.Box 4 ((away d y k m c true).shape i).head := fun k c =>
    ⟨fun i => by obtain rfl | rfl | rfl := TwoColourTurn.three i <;> rfl, fun i => by
      obtain rfl | rfl | rfl := TwoColourTurn.three i
      · exact b4
      · exact boxes 1
      · exact boxes 2⟩
  have six0 : ∀ n, n % 6 ≠ 4 → n % 6 ≠ 5 → six n = 0 := fun n h4 h5 => by simp [six, h4, h5]
  have six1 : ∀ n, n % 6 = 5 → six n = 1 := fun n h => by simp [six, h]
  have six2 : ∀ n, n % 6 = 4 → six n = 2 := fun n h => by simp [six, h]
  have getc : ∀ c, c = c2 ∨ c = (loneSees P d φ m).1.getD c2 →
      (loneSees P d φ m).1.getD c = c2 ∨ (loneSees P d φ m).1.getD c = (loneSees P d φ m).1.getD c2 := by
    rintro c (rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inr (getD_twice _ _)
  cases hd : (outSees P d β y m).2 with
  | stay =>
    -- the back end rests on its new node
    have back : ∀ k c, turnC P (wide 0) (trio β τ φ) (away d y k m c true) (some 0) =
        away d y ((outSees P d β y m).1.getD k) m c true := by
      intro k c
      have hm : mvS (away d y k m c true) 0 (outSees P d β y m).2 = ⟨y, none⟩ := by rw [hd]; exact mv_stay rfl
      simp only [turnC, out_eq f1, hm]
      simp only [away, up0]
      rfl
    refine twoColourTurnBack_never P hS (Inv := fun _ C => ∃ k c, C = away d y k m c true) ⟨_, _, rfl⟩ start ?_ ?_
    · rintro n C ⟨k, c, rfl⟩
      exact ok k c
    · rintro n C ⟨k, c, rfl⟩
      by_cases h4 : n % 6 = 4
      · rw [six2 n h4, front]; exact ⟨_, _, rfl⟩
      by_cases h5 : n % 6 = 5
      · rw [six1 n h5, mid]; exact ⟨_, _, rfl⟩
      · rw [six0 n h4 h5, back]; exact ⟨_, _, rfl⟩
  | toward x =>
    -- the back end goes to and fro
    obtain rfl := second x hd
    have d0 := Fresh.dirVec_ne d
    have dn := ne_neg d0
    have t0 : ∀ k c, ∃ k', turnC P (wide 0) (trio β τ φ) (away d y k m c true) (some 0) = ret d y k' m c := by
      intro k c
      have hm : mvS (away d y k m c true) 0 (outSees P d β y m).2 = ⟨y, some (-dirVec d)⟩ := by
        rw [hd]
        refine mv_go rfl (toward_next hd) (fun j _ h => ?_) fun j _ h => ?_ <;>
          obtain rfl | rfl | rfl := TwoColourTurn.three j
        · exact nomatch h.2
        · exact ly 1 h.1
        · exact nomatch h.2
        · exact nomatch h.2
        · exact neg_ne_zero.2 d0 h.1.symm
        · exact nomatch h.2
      refine ⟨(outSees P d β y m).1.getD k, ?_⟩
      simp only [turnC, out_eq f1, hm]
      simp only [away, ret, up0]
      rfl
    have t1 : ∀ k c, turnC P (wide 0) (trio β τ φ) (ret d y k m c) (some 0) = stuck d none k m c := by
      intro k c
      have hm : ∀ a, mvS (ret d y k m c) 0 a = ⟨-dirVec d, none⟩ := mv_in (p := y) rfl fun j _ => by
        obtain rfl | rfl | rfl := TwoColourTurn.three j
        · exact (ly 0).symm
        · exact (neg_ne_zero.2 d0).symm
        · exact dn
      simp only [turnC, committed (D := ret d y k m c) (i := 0) (Option.some_ne_none _), hm]
      simp only [ret, stuck, up0]
      rfl
    have t2 : ∀ k c, (c = c2 ∨ c = (loneSees P d φ m).1.getD c2) → ∃ k',
        turnC P (wide 0) (trio β τ φ) (stuck d none k m c) (some 0) = stuck d (some y) k' m c := by
      intro k c hc
      refine ⟨(backSees P d β m c).1.getD k, ?_⟩
      simp only [turnC, back_eq, back_mv (t := some y) (hop c hc)]
      simp only [stuck, up0]
      rfl
    have t3 : ∀ k c, turnC P (wide 0) (trio β τ φ) (stuck d (some y) k m c) (some 0) = away d y k m c true := by
      intro k c
      have hm : ∀ a, mvS (stuck d (some y) k m c) 0 a = ⟨y, none⟩ := mv_in (p := -dirVec d) rfl fun j _ => by
        obtain rfl | rfl | rfl := TwoColourTurn.three j
        · exact ly 0
        · exact ly 1
        · exact ly 2
      simp only [turnC, committed (D := stuck d (some y) k m c) (i := 0) (Option.some_ne_none _), hm]
      simp only [away, stuck, up0]
      rfl
    refine twoColourTurnBack_never P hS (Inv := fun n C => ∃ k c, (c = c2 ∨ c = (loneSees P d φ m).1.getD c2) ∧
      ((n % 6 = 0 ∨ n % 6 = 4 ∨ n % 6 = 5) ∧ C = away d y k m c true ∨ n % 6 = 1 ∧ C = ret d y k m c ∨
        n % 6 = 2 ∧ C = stuck d none k m c ∨ n % 6 = 3 ∧ C = stuck d (some y) k m c))
      ⟨_, _, Or.inl rfl, Or.inl ⟨Or.inl rfl, rfl⟩⟩ start ?_ ?_
    · rintro n C ⟨k, c, -, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · exact ok k c
      all_goals
        refine ⟨fun i => by obtain rfl | rfl | rfl := TwoColourTurn.three i <;> rfl, fun i => ?_⟩
        obtain rfl | rfl | rfl := TwoColourTurn.three i
        · first | exact b4 | exact boxes 0
        · exact boxes 1
        · exact boxes 2
    · rintro n C ⟨k, c, hc, ⟨h0 | h0 | h0, rfl⟩ | ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | ⟨h0, rfl⟩⟩
      · obtain ⟨k', e⟩ := t0 k c
        rw [six0 n (by omega) (by omega), e]
        exact ⟨k', c, hc, Or.inr (Or.inl ⟨by omega, rfl⟩)⟩
      · rw [six2 n h0, front]
        exact ⟨k, _, getc c hc, Or.inl ⟨by omega, rfl⟩⟩
      · rw [six1 n h0, mid]
        exact ⟨k, c, hc, Or.inl ⟨by omega, rfl⟩⟩
      · rw [six0 n (by omega) (by omega), t1]
        exact ⟨k, c, hc, Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))⟩
      · obtain ⟨k', e⟩ := t2 k c hc
        rw [six0 n (by omega) (by omega), e]
        exact ⟨k', c, hc, Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))⟩
      · rw [six0 n (by omega) (by omega), t3]
        exact ⟨k, c, hc, Or.inl ⟨by omega, rfl⟩⟩

end Main

namespace TwoColourTurnBack

/-- **What is left of the push split when the back end hops.** `Split` holds, and `δ` is the local direction in which a
particle walks that sees nobody. All frames `φ` of the front end; both ends have the start colour before the hop. -/
structure Hops (P : Algo) (d τ δ : ZMod 6) (u m : Fin (P.extra + 1)) : Prop where
  split : Split P d τ u m
  other : u ≠ 0
  /-- After a hop to any free node with the colour of the middle particle, in the frame opposite to it, the front end does
  not leave on seeing the back end there. -/
  equal : ∀ φ y z, (backSees P d (τ + 3) m 0).2 = .toward y → y ≠ 0 → (backSees P d (τ + 3) m 0).1.getD 0 = m →
    (decision P (wide 0) (away d y m m 0 true) 2 ⟨φ, false⟩).2 = .toward z → z = 0
  /-- If the back end goes out of sight, in a frame in which its walk does not lead home, then the front end does not
  leave for a node out of sight of it, neither before the hop nor after it. -/
  stays : ∀ β φ j z, (j = 2 ∨ j = 3 ∨ j = 4) → (backSees P d β m 0).2 = .toward (hopTo d j) →
    hopTo d j + dirVec (β + δ) ≠ -dirVec d → ¬ Near (hopTo d j) z →
    (frontSees P d φ none 0 m).2 = .toward z ∨ (loneSees P d φ m).2 = .toward z → z = 0
  /-- If moreover the front end does not go to a free node in sight of `hopTo d j`, it takes the colour `u` when it sees
  only the middle particle, and then the back end no longer goes to `hopTo d j` from its start node. -/
  answer : ∀ β φ j, (j = 2 ∨ j = 3 ∨ j = 4) → (backSees P d β m 0).2 = .toward (hopTo d j) →
    hopTo d j + dirVec (β + δ) ≠ -dirVec d →
    (∀ z, (loneSees P d φ m).2 = .toward z → z ≠ 0 → ¬ Near (hopTo d j) z) →
    (loneSees P d φ m).1.getD 0 = u ∧ (backSees P d β m u).2 ≠ .toward (hopTo d j)

/-- The hop straight away from the middle particle, `j = 3`: no exception for the nodes of the front end. In every frame
but one, the front end stays and takes the colour `u`, and then the back end does something else. -/
theorem Hops.straight {P : Algo} {d τ δ : ZMod 6} {u m : Fin (P.extra + 1)} (h : Hops P d τ δ u m) {β : ZMod 6}
    (hy : (backSees P d β m 0).2 = .toward (hopTo d 3)) (hw : hopTo d 3 + dirVec (β + δ) ≠ -dirVec d) (φ : ZMod 6) :
    (∀ z, (frontSees P d φ none 0 m).2 = .toward z ∨ (loneSees P d φ m).2 = .toward z → z = 0) ∧
      (loneSees P d φ m).1.getD 0 = u ∧ (backSees P d β m u).2 ≠ .toward (hopTo d 3) := by
  have hj : (3 : ZMod 6) = 2 ∨ (3 : ZMod 6) = 3 ∨ (3 : ZMod 6) = 4 := Or.inr (Or.inl rfl)
  have far : ∀ z, (∃ f, z = dirVec d + dirVec f) → z ≠ 0 → ¬ Near (hopTo d 3) z := by
    rintro z ⟨f, rfl⟩ z0
    exact straight_far d f z0
  refine ⟨fun z hz => ?_, h.answer β φ 3 hj hy hw fun z hz z0 => far z (toward_next hz) z0⟩
  by_contra z0
  exact z0 (h.stays β φ 3 z hj hy hw (far z (hz.elim front_next fun h => toward_next h) z0) hz)

end TwoColourTurnBack

/-- **The push split, with the hops of the back end followed.** Let `P` be a two-colour walker that solves every
admitted world, and `δ` its direction when it sees nobody. If the middle particle, in the frame `ρ`, goes to a free node
when it sees contracted ends of colour `u` on `-dirVec d` and `dirVec d`, then `Hops` holds for the frame `ρ` or for the
opposite one. The split is not excluded. -/
theorem twoColourTurnBack_split (P : Algo) (h2 : P.colours = 2) {δ : ZMod 6}
    (hδ : (P.rule (seesNobody _)).2 = .expand δ) (hS : ∀ w : World, w.Admitted → Solves .exact P w) {d ρ : ZMod 6}
    {u : Fin (P.extra + 1)} {x : Node} (hd : (midSees P d ρ u).2 = .toward x) (x1 : x ≠ -dirVec d) (x2 : x ≠ dirVec d) :
    ∃ τ, (τ = ρ ∨ τ = ρ + 3) ∧ ∃ m, (m = 0 ∨ m = u) ∧ Hops P d τ δ u m := by
  have hW : Walks P := ⟨δ, hδ⟩
  have hu := (twoColourTurnHome_split P h2 hW hS hd x1 x2).colour
  obtain ⟨τ, hτ, m, hm, sp⟩ := twoColourTurnPush_split P h2 hW hS hd x1 x2
  have st := fun β φ => Stuck.start sp.push.1 sp.push.2 β φ
  refine ⟨τ, hτ, m, hm, sp, hu, ?_, ?_, ?_⟩
  · intro φ y z hy y0 hc hz
    exact twoColourTurnBack_equal P hS hW (st _ φ) hy y0 hc (Or.inl hz)
  · intro β φ j z hj hy hw hn hz
    exact twoColourTurnBack_walk P hS hδ hj (st β φ) hy hw hn (hz.imp_right Or.inr)
  · intro β φ j hj hy hw near
    have key := (twoColourTurnBack_answer P hS hδ hj (st β φ) hy hw near).2
    have hc : (loneSees P d φ m).1.getD 0 = u := by
      by_contra hne
      by_cases h0 : (loneSees P d φ m).1.getD 0 = 0
      · rw [h0] at key; exact key hy
      · exact hne (two_colours h2 h0 hu)
    exact ⟨hc, hc ▸ key⟩

end MobilityMatters.Survey.BlackHoleSearchAmoebots
