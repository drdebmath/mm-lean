module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourTurnLeave

@[expose] public section

/-!
# Two colours and the exact goal: the answers of the back end on the empty place

Hub task #7469 (continues #7461, #7457 and #7450). Model: `ParticleModel.lean`, unchanged, with its declared
restrictions (three particles, no Δ start, "exact" means that every survivor names the black hole), rotations fixed for
the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1, Theorem 4 (p. 6); pages are PDF pages. Terms of
`TwoColourTurnLeave.lean`: the middle particle (frame `τ`) has pushed toward the front end (frame `φ`, on `dirVec d`) and
keeps the start colour `0` (`Split P d τ u 0`, so `m = 0`); the back end (frame `β`) is on `-dirVec d`; `u ≠ 0` is the
other colour. `gapSees P d β m` is the answer of the back end on *the empty place*: the front end has left, and the middle
particle still points at its place. `hopTo d j = -dirVec d + dirVec (d + j)`. "Solver": `P` solves every admitted world.
"Walks along `δ`": `(P.rule (seesNobody _)).2 = .expand δ`; a particle in the frame `β` that sees nobody then goes in
direction `β + δ`. "After the push": `Stuck P d β τ φ none c0 m c2`. "The front end goes to `z`":
`(frontSees P d φ none c0 m).2 = .toward z`, `z ≠ 0`.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for walkers | `twoColourExact_left_walk` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source: after one death nobody else dies | `twoColourTurnNear_one` | PROVED (CONDITIONAL: `Walks P`; solver; a reached state, no boundary in range so far). Every number of colours |
| not in the source: the survivors determine the hole up to a translation | `twoColourTurnNear_slide` | PROVED (CONDITIONAL: `Walks P`; solver; the same particle dead in both runs; survivors contracted, nothing pending, equal frames and colours, moved by `v`; no boundary in range so far). Every number of colours |
| not in the source: two survivors in equal frames do not lose sight of each other | `twoColourTurnNear_parallel` | PROVED (CONDITIONAL: solver; walks along `δ`; area `wide 0`; survivors contracted on `p`, `q` in `Box 3`, not on the hole, nothing pending, equal frames; `far`: they do not see each other; `go`: nor after the first step of `i`). Every start, every number of colours |
| item (1): the free node to which the back end goes on seeing the empty place is the same in all its frames | `twoColourTurnNear_target` | PROVED (CONDITIONAL: `Walks P`; solver; after the push, in both frames; the front end goes to `z` out of sight of `-dirVec d`). Every number of colours, every `m` |
| item (1): `hopTo d j`, `j = 2, 3, 4`, is the answer in one frame at most; in the other five the back end stays or pushes | `twoColourTurnNear_once` | PROVED (CONDITIONAL: solver; walks along `δ`; as `_target`; `z` also out of sight of `hopTo d j`) |
| items (1) and (2), every `h`: in the frame `β = τ` the answer is not `hopTo d j`, `j = 2, 3, 4` | `twoColourTurnNear_frame` | PROVED (CONDITIONAL: solver; walks along `δ`; after the push with `β = τ`; the front end goes to any free node `z`) |
| item (1), the excepted frame: `hopTo d j` is excluded in all frames if `τ + δ = d + j + 3` | `twoColourTurnNear_never` | PROVED (CONDITIONAL: solver; walks along `δ`; `hτ`: that equation; as `_once`) |
| item (1), the excepted frame for `h = 0`: `hopTo d 3` is excluded in all frames unless `τ + δ = d + 3` | `twoColourTurnNear_straight` | PROVED (CONDITIONAL: solver; walks along `δ`; `hτ : τ + δ ≠ d + 3`; after the push; the front end goes to `dirVec d + dirVec d`) |
| item (1), whatever the back end answers: the middle particle, having followed, does not go on to a new node | `twoColourTurnNear_middle` | PROVED (CONDITIONAL: solver; walks along `δ`; after the push; `h = 0, 1, 5`; `β = φ`; the back end has not acted since the front end left) |
| items (1) and (2): what is left, together | `twoColourTurnNear_left` | PROVED (CONDITIONAL: solver; walks along `δ`; `Split P d τ u 0`; in every frame the back end stays and takes `u` on seeing `0`; in the frame `φ` the front end goes to `dirVec d + dirVec (d + h)` on seeing `u`, `h ≠ 3`) |
| item (1): staying, the push, `hopTo d 1`, `hopTo d 5` excluded | - | NOT PROVED and not refuted; see "What is left" |
| item (2), `h = 2, 4`, in the frames `β ≠ τ` | - | NOT PROVED and not refuted |
| item (3), (1b): the push, `hopTo d 1`, `hopTo d 5` on seeing `u` | - | NOT PROVED; not treated here |
| item (4): no walker with `m = 0` whose back end recolours in place | - | NOT PROVED and not refuted |

**No survey row is proved here**: `obligation_lb_DiLuna2026Proximity_exact_1` needs `thm4`. No walker that solves
every admitted world is known; if there is none, the theorems with this hypothesis are vacuous, as Theorem 4 would have
it.

## The argument

*Translations.* The area is not fixed: a run in which nobody has seen the boundary is a run in every larger area
(`Shy.moves`). So the second run can take place in the area moved by `v`, and `twin_hole` applies to the translation.

*Parallel walks* (`_parallel`). Two survivors that see nobody and have equal frames walk in the same direction and get the
same colours at each step. After one step and after two steps of each they are the same pair, moved by one node, but the
hole has not moved.

*The empty place.* `_target`: with the hole on the target the survivors are the middle particle and the front end, in the
same state for all frames of the back end. `_frame`: with the hole on `z`, the back end on `hopTo d j` and the middle
particle on `dirVec d` do not see each other. `_never`: by `twoColourTurnLeave_walk` the only frame left has
`β + δ = d + j + 3`. `_straight`: the middle particle walks four steps away, then the back end walks four steps along the
row, onto the hole. `_middle`: with the hole on the new node both ends see nobody.

## What is left

For `h = 0, 1, 5` the back end stays or pushes in some frames, and in the others it goes to one node: `hopTo d 1` or
`hopTo d 5`, in any number of frames, or `hopTo d j`, `j = 2, 3, 4`, in one frame `β ≠ τ` with `β + δ = d + j + 3`
(for `h = 0` and `j = 3` only if also `τ + δ = d + 3`). No near answer is excluded in all frames. For `h = 2, 4` only `β = τ` with `j = 2, 3, 4` is excluded.

## The search (a guide, not a proof)

`fr` of #7421 with the encoder of #7450 (ownscratch/lane7/7469, `e1.py` to `e4.py`), about 30 CPU-minutes, middle particle in
the frame `0`, `δ = 1`, `d = 0, 3`, the same answers in all frames unless said otherwise.
- `h = 0, 1, 5`, staying or `j = 0, 1, 5`, 48 cases, 20 s each: 46 undecided. Two, both with staying, end with a table
  that the search does not refute with 5000 configurations per frame triple. This is no solver.
- The same, split by the colour of the back end after the answer, 6 s each: colour `0` is contradictory in 31 of 48
  cases, as `twoColourTurnLeave_colour` says for one frame; colour `u` is never decided.
- Colour `u`, with the added assumption that a particle whose only sight is a contracted neighbour of colour `0` stays,
  5 s each: 47 undecided, one table not refuted. This assumption is not proved here.
- `h = 2, 4`, no answer fixed, 8 cases, 15 s each: undecided.
- `h = 0, 1, 5`, `j = 2, 3, 4` in the excepted frame only, 36 cases, 2 s each: 10 contradictory, all with
  `d = 0`: `j = 4` for all `h` (this is `_never`), and `j = 2, 3` for `h = 0` (`j = 3` is `_straight`; `j = 2` is not proved
  here); the others undecided. For `d = 3`, `h = 0`, `j = 3` the search was undecided, but `_straight` excludes it.

Import closure: 59 files (budget 70): the closure of `TwoColourTurnLeave` (58) and this file.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourPush
open TwoColourFollow TwoColourTurnAbout TwoColourTurnFrames TwoColourTurnHome TwoColourTurnHop TwoColourTurnPush
open TwoColourTurnBack TwoColourTurnInPlace TwoColourTurnLeave

namespace TwoColourTurnNear

/-! ## Translations -/

/-- The translation by `v`; nobody is renamed and no frame changes. -/
def slide (v : Node) : Motion where
  T x := x + v
  τ := 0
  π := 1
  add x d := by rw [add_zero, add_right_comm]
  inj := add_left_injective v

/-- The area moved by `v`. -/
def slideArea (A : Area) (v : Node) : Area :=
  ⟨A.x0 + v.1, A.x1 + v.1, A.y0 + v.2, A.y1 + v.2, A.s0 + (v.1 + v.2), A.s1 + (v.1 + v.2)⟩

theorem slide_has (A : Area) (v x : Node) : (slideArea A v).Has (x + v) ↔ A.Has x := by
  simp only [Area.Has, slideArea, Prod.fst_add, Prod.snd_add]
  omega

theorem slide_side {A : Area} {v : Node} {p q : Node → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ x, q (x + v) ↔ p x) (hs : SideOK (A.nodes.filter p)) : SideOK ((slideArea A v).nodes.filter q) := by
  have e : (A.nodes.filter p).card = ((slideArea A v).nodes.filter q).card := by
    refine Finset.card_bij (fun x _ => x + v) (fun x hx => ?_) (fun x _ y _ hxy => add_right_cancel hxy)
      fun y hy => ⟨y - v, ?_, sub_add_cancel y v⟩
    · rw [Finset.mem_filter, Area.mem_nodes] at hx ⊢
      exact ⟨(slide_has A v x).2 hx.1, (h x).2 hx.2⟩
    · rw [Finset.mem_filter, Area.mem_nodes] at hy ⊢
      rw [← sub_add_cancel y v] at hy
      exact ⟨(slide_has A v _).1 hy.1, (h _).1 hy.2⟩
  unfold SideOK at hs ⊢
  rwa [← e]

theorem slide_proper {A : Area} (h : A.Proper) (v : Node) : (slideArea A v).Proper := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d1, d2⟩ := h
  refine ⟨⟨by simp only [slideArea]; omega, by simp only [slideArea]; omega, by simp only [slideArea]; omega⟩,
    ⟨slide_side (fun x => ?_) b1, slide_side (fun x => ?_) b2⟩,
    ⟨slide_side (fun x => ?_) c1, slide_side (fun x => ?_) c2⟩, slide_side (fun x => ?_) d1,
    slide_side (fun x => ?_) d2⟩ <;> simp only [slideArea, Prod.fst_add, Prod.snd_add] <;> omega

theorem others {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : Fin 3) : x = i ∨ x = j ∨ x = k := by
  revert i j k x
  decide

theorem near_next (p : Node) (e : ZMod 6) : Near p (p + dirVec e) :=
  Or.inr ⟨fun h => Fresh.dirVec_ne e (by simpa using h), e, Or.inl rfl⟩

theorem near_slide (v p q : Node) : Near (p + v) (q + v) ↔ Near p q := by
  simp only [Near, InN2, add_left_inj, ne_eq, add_right_comm _ v]

end TwoColourTurnNear

open TwoColourTurnNear

section Survivors
variable (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
include hW hS

/-- **Nobody else dies.** `P` is a walker that solves every admitted world, with any number of colours. No reached state
in which nobody has seen the boundary has two dead particles. -/
theorem twoColourTurnNear_one {w : World} (hw : w.Admitted) {o : Fin 3 → LocalOrientation} (ho : CommonChirality o)
    {J : Fin 3 → Prop} {F : Node → Prop} {s : State (P.extra + 1)} (h : Shy P w o J F s) {i k : Fin 3} (hik : i ≠ k)
    (dk : s.cfg.alive k = false) : s.cfg.alive i = true := by
  obtain ⟨R, hR⟩ := TwoColourExact.out_bound P
  obtain ⟨N, -, n2, hm⟩ := h.moves
  obtain ⟨H, hH⟩ := in_box w.hole
  obtain ⟨A, hA, -, big⟩ := room 0 (N + H + (R + 2) + 2)
  obtain ⟨a1, a2, a3⟩ := world_ok (R := R + 2) hw hA hH n2 hw.start_safe big
  obtain ⟨r, t, hr, -, ht⟩ := (reached_iff ho).1 (hm A w.hole o (fun _ _ => rfl) a3 (Or.inl rfl))
  have := both_live hW hR (w := ⟨A, w.hole, w.start⟩) a2 hw.distinct hr (hS _ a1 r hr) (t := t) (k := k)
    (by rw [ht]; exact dk) 0 i hik
  rwa [add_zero, ht] at this

/-- **The survivors determine the hole, up to a translation.** In two runs the same particle has died, and the two
survivors, contracted and with no decision pending, have the same frames and colours. If the survivors of the second run
stand on the nodes of those of the first, moved by `v`, then the second hole is the first one moved by `v`. The algorithm
is a walker that solves every admitted world, with any number of colours. -/
theorem twoColourTurnNear_slide {w w' : World} (hw : w.Admitted) (hw' : w'.Admitted) {o o' : Fin 3 → LocalOrientation}
    (ho : CommonChirality o) (ho' : CommonChirality o') {J J' : Fin 3 → Prop} {F F' : Node → Prop}
    {s s' : State (P.extra + 1)} (h : Shy P w o J F s) (h' : Shy P w' o' J' F' s') {k : Fin 3} {v : Node}
    (dk : s.cfg.alive k = false) (al : ∀ i, s'.cfg.alive i = s.cfg.alive i)
    (eq : ∀ i, i ≠ k → o' i = o i ∧ s'.cfg.colour i = s.cfg.colour i ∧ s.pending i = none ∧ s'.pending i = none ∧
      ∃ p, s.cfg.shape i = ⟨p, none⟩ ∧ s'.cfg.shape i = ⟨p + v, none⟩) : w'.hole = w.hole + v := by
  obtain ⟨R, hR⟩ := TwoColourExact.out_bound P
  obtain ⟨N, -, n2, hm⟩ := h.moves
  obtain ⟨N', -, n2', hm'⟩ := h'.moves
  obtain ⟨H, hH⟩ := in_box w.hole
  obtain ⟨H', hH'⟩ := in_box w'.hole
  obtain ⟨V, hV⟩ := in_box v
  obtain ⟨A, hA, -, big⟩ := room 0 ((N + H + (R + 2) + 2) + (N' + H' + (R + 2) + 2) + V)
  have big' : ∀ x, Fresh.Box (N' + H' + (R + 2) + 2 : ℕ) x → (slideArea A v).Has x := fun x hx => by
    rw [← sub_add_cancel x v, slide_has]
    refine big _ ?_
    simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub] at hx hV ⊢
    push_cast at hx ⊢
    omega
  obtain ⟨a1, a2, a3⟩ := world_ok (R := R + 2) hw hA hH n2 hw.start_safe fun x hx =>
    big x (hx.mono (by push_cast; omega))
  obtain ⟨b1, b2, b3⟩ := world_ok (R := R + 2) hw' (slide_proper hA v) hH' n2' hw'.start_safe big'
  obtain ⟨r, t, hr, hor, ht⟩ := (reached_iff ho).1 (hm A w.hole o (fun _ _ => rfl) a3 (Or.inl rfl))
  obtain ⟨r', t', hr', hor', ht'⟩ :=
    (reached_iff ho').1 (hm' (slideArea A v) w'.hole o' (fun _ _ => rfl) b3 (Or.inl rfl))
  have ne : ∀ i, s.cfg.alive i = true → i ≠ k := by
    rintro i hi rfl
    rw [dk] at hi
    exact nomatch hi
  refine twin_hole (g := slide v) (w := ⟨A, w.hole, w.start⟩) (w' := ⟨slideArea A v, w'.hole, w'.start⟩) hW hR a2 b2
    hw.distinct hw'.distinct (hS _ a1) (hS _ b1) (slide_has A v) hr hr' (t := t) (t' := t') (k := k)
    (by rw [ht]; exact dk) ?_ fun i hi => ?_
  · rw [ht, ht']
    refine ⟨fun i => ⟨al i, fun hi => ?_⟩, fun i hi => ?_⟩
    · obtain ⟨-, h2, -, -, p, h3, h4⟩ := eq i (ne i hi)
      exact ⟨by rw [h3]; exact h4, h2⟩
    · obtain ⟨-, -, h3, h4, -⟩ := eq i (ne i hi)
      rw [h3]
      exact h4
  · rw [hor, hor']
    refine (eq i hi).1.trans ?_
    change o i = ⟨(o i).rot + 0, false⟩
    rw [add_zero, ← ho i]

end Survivors

namespace TwoColourTurnNear

/-! ## A survivor that sees nobody -/

section Lone
variable {P : Algo} {δ : ZMod 6} {b : Node} {st : Fin 3 → Node} {o : Fin 3 → LocalOrientation}
  {D : Config (P.extra + 1)} {i j k : Fin 3} {p q : Node}

/-- `s` is reached in the area `wide 0` with the hole on `b`; no boundary was ever in range. -/
abbrev Seen0 (P : Algo) (b : Node) (st : Fin 3 → Node) (o : Fin 3 → LocalOrientation) (D : Config (P.extra + 1)) : Prop :=
  Shy P ⟨wide 0, b, st⟩ o (fun _ => False) (fun _ => False) ⟨D, fun _ => none⟩

/-- A particle that sees nobody makes one step in its walking direction. -/
theorem lone_go (hδ : (P.rule (seesNobody _)).2 = .expand δ) (ho : CommonChirality o) (h : Seen0 P b st o D)
    (ai : D.alive i = true) (hp : D.shape i = ⟨p, none⟩)
    (hl : ∀ l, D.alive l = true → l ≠ i → ¬ Near p (D.shape l).head) (pb : p ≠ b) (bp : Fresh.Box 5 p)
    (bq : Fresh.Box 5 (p + dirVec ((o i).rot + δ))) :
    Seen0 P b st o ⟨Function.update D.shape i ⟨p + dirVec ((o i).rot + δ), none⟩,
      Function.update D.colour i ((P.rule (seesNobody _)).1.getD (D.colour i)),
      Function.update D.alive i (decide (p + dirVec ((o i).rot + δ) ≠ b))⟩ := by
  have oi : o i = ⟨(o i).rot, false⟩ := by rw [← ho i]
  have pg : p ≠ p + dirVec ((o i).rot + δ) := fun h => Fresh.dirVec_ne _ (by simpa using h.symm)
  have hv : look (wide 0) D i (o i) = seesNobody _ := by
    rw [oi]
    exact look_unseen (fun l al hli hN => hl l al hli (by rw [hp] at hN; exact Or.inr hN)) (by rw [hp])
      (by rw [hp]; exact clear_box bp) _
  have hd : decision P (wide 0) D i (o i) = ((P.rule (seesNobody _)).1, .toward (p + dirVec ((o i).rot + δ))) := by
    have hh : (wide 0).Has (p + dirVec ((o i).rot + δ)) := (clear_box bp).one _
    have hg : (o i).toGlobal δ = (o i).rot + δ := by rw [oi]; rfl
    unfold decision
    rw [hv, hδ, hp]
    simp only [↓reduceIte, resolve, hg, hh]
  have s1 := shy_turn h (i := i) (fun h => h) ai hd (T := ⟨p, some (p + dirVec ((o i).rot + δ))⟩)
    (mv_go hp ⟨_, rfl⟩ (fun l al hh => by
      by_cases hli : l = i
      · subst hli; rw [hp] at hh; exact nomatch hh.2
      · exact hl l al hli (Or.inl hh.1)) fun l al hh => by
      by_cases hli : l = i
      · subst hli; rw [hp] at hh; exact nomatch hh.2
      · exact hl l al hli (by rw [hh.1]; exact near_next _ _)) ⟨clear_box bp, fun h => h⟩
  have s2 := shy_turn s1 (i := i) (fun h => h) (by simp [pb])
    (committed (by simp) _) (T := ⟨p + dirVec ((o i).rot + δ), none⟩)
    (mv_in (p := p) (Function.update_self _ _ _) (fun l al hh => by
      by_cases hli : l = i
      · subst hli; simp only [Function.update_self] at hh; exact pg hh
      · simp only [Function.update_of_ne hli] at hh al
        exact hl l al hli (by rw [hh]; exact near_next _ _)) _) ⟨clear_box bq, fun h => h⟩
  simpa only [Function.update_idem, Function.update_self, Option.getD_none] using s2

variable (hS : ∀ w : World, w.Admitted → Solves .exact P w)
include hS

/-- The same after a death: the next node is not the hole. -/
theorem lone_safe (hδ : (P.rule (seesNobody _)).2 = .expand δ) (ho : CommonChirality o)
    (hw : (⟨wide 0, b, st⟩ : World).Admitted) (h : Seen0 P b st o D) (hik : i ≠ k) (dk : D.alive k = false)
    (ai : D.alive i = true) (hp : D.shape i = ⟨p, none⟩)
    (hl : ∀ l, D.alive l = true → l ≠ i → ¬ Near p (D.shape l).head) (pb : p ≠ b) (bp : Fresh.Box 5 p)
    (bq : Fresh.Box 5 (p + dirVec ((o i).rot + δ))) :
    p + dirVec ((o i).rot + δ) ≠ b ∧ Seen0 P b st o ⟨Function.update D.shape i ⟨p + dirVec ((o i).rot + δ), none⟩,
      Function.update D.colour i ((P.rule (seesNobody _)).1.getD (D.colour i)), D.alive⟩ := by
  have s := lone_go hδ ho h ai hp hl pb bp bq
  have hb := twoColourTurnNear_one P ⟨δ, hδ⟩ hS hw ho s hik (by simpa [Function.update_of_ne hik.symm] using dk)
  simp only [Function.update_self] at hb
  refine ⟨of_decide_eq_true hb, ?_⟩
  rw [hb, ← ai, Function.update_eq_self] at s
  exact s

/-- A survivor that sees nobody walks `n` steps, and none of them leads onto the hole. -/
theorem lone_many (hδ : (P.rule (seesNobody _)).2 = .expand δ) (ho : CommonChirality o)
    (hw : (⟨wide 0, b, st⟩ : World).Admitted) (h : Seen0 P b st o D) (hik : i ≠ k) (dk : D.alive k = false)
    (ai : D.alive i = true) (hp : D.shape i = ⟨p, none⟩) (pb : p ≠ b) (n : ℕ)
    (hl : ∀ m < n, ∀ l, D.alive l = true → l ≠ i → ¬ Near (p + m • dirVec ((o i).rot + δ)) (D.shape l).head)
    (bp : ∀ m ≤ n, Fresh.Box 5 (p + m • dirVec ((o i).rot + δ))) :
    p + n • dirVec ((o i).rot + δ) ≠ b ∧ ∃ D', Seen0 P b st o D' ∧ D'.alive = D.alive ∧
      D'.shape i = ⟨p + n • dirVec ((o i).rot + δ), none⟩ ∧ ∀ l, l ≠ i → D'.shape l = D.shape l := by
  induction n with
  | zero => exact ⟨by simpa using pb, D, h, rfl, by simpa using hp, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨h1, D', h2, h3, h4, h5⟩ := ih (fun m hm => hl m (by omega)) fun m hm => bp m (by omega)
    have e : p + (n + 1) • dirVec ((o i).rot + δ) =
        p + n • dirVec ((o i).rot + δ) + dirVec ((o i).rot + δ) := by rw [succ_nsmul, add_assoc]
    have bq := bp (n + 1) le_rfl
    rw [e] at bq ⊢
    obtain ⟨g1, g2⟩ := lone_safe hS hδ ho hw h2 hik (by rw [h3]; exact dk) (by rw [h3]; exact ai) h4
      (fun l al hli => by rw [h5 l hli]; rw [h3] at al; exact hl n (by omega) l al hli) h1 (bp n (by omega)) bq
    exact ⟨g1, _, g2, h3, Function.update_self _ _ _, fun l hli => (Function.update_of_ne hli _ _).trans (h5 l hli)⟩

/-- Both survivors make one step in the same direction, `i` first. -/
theorem pair_round (hδ : (P.rule (seesNobody _)).2 = .expand δ) (ho : CommonChirality o)
    (hw : (⟨wide 0, b, st⟩ : World).Admitted) (h : Seen0 P b st o D) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ro : (o j).rot = (o i).rot) (dk : D.alive k = false) (ai : D.alive i = true) (aj : D.alive j = true)
    (hp : D.shape i = ⟨p, none⟩) (hq : D.shape j = ⟨q, none⟩) (far : ¬ Near p q)
    (go : ¬ Near q (p + dirVec ((o i).rot + δ))) (pb : p ≠ b) (qb : q ≠ b) (bp : Fresh.Box 4 p) (bq : Fresh.Box 4 q) :
    p + dirVec ((o i).rot + δ) ≠ b ∧ q + dirVec ((o i).rot + δ) ≠ b ∧ ∃ D', Seen0 P b st o D' ∧ D'.alive = D.alive ∧
      D'.shape i = ⟨p + dirVec ((o i).rot + δ), none⟩ ∧ D'.shape j = ⟨q + dirVec ((o i).rot + δ), none⟩ ∧
      D'.colour i = (P.rule (seesNobody _)).1.getD (D.colour i) ∧
      D'.colour j = (P.rule (seesNobody _)).1.getD (D.colour j) := by
  have only : ∀ l, D.alive l = true → l = i ∨ l = j := fun l al => by
    rcases others hij hik hjk l with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · rw [h, dk] at al; exact nomatch al
  obtain ⟨g1, s1⟩ := lone_safe hS hδ ho hw h hik dk ai hp (fun l al hli => by
    obtain rfl := (only l al).resolve_left hli
    rw [hq]; exact far) pb (bp.mono (by norm_num)) (bp.add _)
  have bq' : Fresh.Box 5 (q + dirVec ((o j).rot + δ)) := bq.add _
  obtain ⟨g2, s2⟩ := lone_safe hS hδ ho hw s1 hjk dk aj ((Function.update_of_ne hij.symm _ _).trans hq)
    (fun l al hlj => by
      obtain rfl := (only l al).resolve_right hlj
      simp only [Function.update_self]
      exact go) qb (bq.mono (by norm_num)) bq'
  rw [ro] at g2 s2
  refine ⟨g1, g2, _, s2, rfl, (Function.update_of_ne hij _ _).trans (Function.update_self _ _ _),
    Function.update_self _ _ _, (Function.update_of_ne hij _ _).trans (Function.update_self _ _ _), ?_⟩
  simp only [Function.update_self, Function.update_of_ne hij.symm]

end Lone

end TwoColourTurnNear

/-- **Two survivors do not lose sight of each other in equal frames.** Let `P` solve every admitted world, with any number
of colours, and let a particle that sees nobody walk along `δ`. In the area `wide 0`, particle `k` has died; the survivors
`i` and `j` are contracted on `p` and `q`, both in `Box 3` and not on the hole, have no decision pending and equal frames, and do not see each other (`far`), also not after
the first step of `i` (`go`). This is impossible: both walk in the same direction, so after one step and after two steps
of each they are the same pair, moved by one node, and they would name two holes. Every start. -/
theorem twoColourTurnNear_parallel (P : Algo) (hS : ∀ w : World, w.Admitted → Solves .exact P w) {δ : ZMod 6}
    (hδ : (P.rule (seesNobody _)).2 = .expand δ) {b : Node} {st : Fin 3 → Node} {o : Fin 3 → LocalOrientation}
    (ho : CommonChirality o) (hw : (⟨wide 0, b, st⟩ : World).Admitted) {D : Config (P.extra + 1)}
    (h : Seen0 P b st o D) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (ro : (o j).rot = (o i).rot)
    (dk : D.alive k = false) (ai : D.alive i = true) (aj : D.alive j = true) {p q : Node} (hp : D.shape i = ⟨p, none⟩)
    (hq : D.shape j = ⟨q, none⟩) (far : ¬ Near p q) (go : ¬ Near q (p + dirVec ((o i).rot + δ))) (pb : p ≠ b) (qb : q ≠ b)
    (bp : Fresh.Box 3 p) (bq : Fresh.Box 3 q) : False := by
  obtain ⟨p1, q1, X, sX, aX, iX, jX, cX, eX⟩ := pair_round hS hδ ho hw h hij hik hjk ro dk ai aj hp hq far go pb qb
    (bp.mono (by norm_num)) (bq.mono (by norm_num))
  obtain ⟨-, -, Y, sY, aY, iY, jY, cY, eY⟩ := pair_round hS hδ ho hw sX hij hik hjk ro (by rw [aX]; exact dk)
    (by rw [aX]; exact ai) (by rw [aX]; exact aj) iX jX (by rw [near_slide]; exact far)
    (by rw [near_slide]; exact go) p1 q1 (bp.add _) (bq.add _)
  have e := twoColourTurnNear_slide P ⟨δ, hδ⟩ hS hw hw ho ho sX sY (k := k) (v := dirVec ((o i).rot + δ))
    (by change X.alive k = false; rw [aX]; exact dk) (fun l => congrFun aY l) fun l hl => by
      rcases others hij hik hjk l with rfl | rfl | rfl
      · exact ⟨rfl, by change Y.colour _ = X.colour _; rw [cY, cX, getD_twice], rfl, rfl, _, iX, iY⟩
      · exact ⟨rfl, by change Y.colour _ = X.colour _; rw [eY, eX, getD_twice], rfl, rfl, _, jX, jY⟩
      · exact absurd rfl hl
  exact Fresh.dirVec_ne ((o i).rot + δ) (by simpa using e.symm)

namespace TwoColourTurnNear

/-! ## The front end has died on its new node, and the back end acts on seeing the empty place -/

section Gap
variable {P : Algo} {d β τ φ : ZMod 6} {y z b : Node} {k m c2 : Fin (P.extra + 1)}

/-- A dead front end is not seen, wherever it was. -/
theorem gap_dead : decision P (wide 0) (gap d z k m c2 false) 0 (trio β τ φ 0) = gapSees P d β m := by
  refine same_sight rfl fun x hx _ => ?_
  change x ≠ -dirVec d at hx
  have h2 := Ne.symm hx
  by_cases h3 : (0 : Node) = x
  · have e : ∀ (z : Node) (k c : Fin (P.extra + 1)), (gap d z k m c false).at x = some 1 := fun z k c => by
      simp_all [Config.at, gap]
    rw [e, e]
    refine ⟨rfl, fun j hj => ?_⟩
    obtain rfl := Option.some.inj hj
    exact ⟨rfl, rfl⟩
  · have e : ∀ (z : Node) (k c : Fin (P.extra + 1)), (gap d z k m c false).at x = none := fun z k c => by
      simp_all [Config.at, gap]
    rw [e, e]
    exact ⟨rfl, nofun⟩

/-- The middle particle enters the place that the front end has left; the back end has not acted. -/
theorem gap_middle {a : Bool} (h2 : z ≠ dirVec d) (h2b : dirVec d ≠ b)
    (h : Run P d b β τ φ ⟨gap d z k m c2 a, fun _ => none⟩) :
    Run P d b β τ φ ⟨parted d (-dirVec d) z k m c2 true a, fun _ => none⟩ := by
  have d0 := Fresh.dirVec_ne d
  have s := shy_turn h (i := 1) (fun h => h) rfl (committed (Option.some_ne_none _) _) (T := ⟨dirVec d, none⟩)
    (mv_in (p := 0) rfl (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact (ne_neg d0).symm
      · exact d0.symm
      · exact h2) _) ⟨home_clear d 2, fun h => h⟩
  simp only [gap, up1, decide_eq_true h2b] at s
  exact s

/-- The front end has died on `z`. The back end decides, on seeing the empty place, to go to the free node `y`, the middle
particle enters `dirVec d`, and the back end enters `y`. -/
theorem gap_hop (hy : (gapSees P d β m).2 = .toward y) (zy : z ≠ y) (h0b : -dirVec d ≠ b)
    (h2b : dirVec d ≠ b) (h : Run P d b β τ φ ⟨gap d z k m c2 false, fun _ => none⟩) :
    Run P d b β τ φ ⟨parted d y z ((gapSees P d β m).1.getD k) m c2 (decide (y ≠ b)) false, fun _ => none⟩ := by
  have d0 := Fresh.dirVec_ne d
  have dn := ne_neg d0
  have hn := toward_next hy
  have s1 := shy_turn h (i := 0) (fun h => h) rfl gap_dead (T := ⟨-dirVec d, some y⟩) (by
    rw [hy]
    refine mv_go rfl hn (fun j _ h => ?_) fun j _ h => ?_ <;> obtain rfl | rfl | rfl := TwoColourTurn.three j
    · exact nomatch h.2
    · exact neg_ne_zero.2 d0 h.1.symm
    · exact nomatch h.2
    · exact nomatch h.2
    · exact dn (Option.some.inj h.2)
    · exact nomatch h.2) (h.clear 0)
  simp only [gap, up0, decide_eq_true h0b] at s1
  have s2 := shy_turn s1 (i := 1) (fun h => h) rfl (committed (Option.some_ne_none _) _) (T := ⟨dirVec d, none⟩)
    (mv_in (p := 0) rfl (fun j hj => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact dn.symm
      · exact d0.symm
      · exact nomatch hj) _) ⟨home_clear d 2, fun h => h⟩
  simp only [up1, decide_eq_true h2b] at s2
  exact gap_enter hn zy s2

end Gap

/-! ## Nodes -/

theorem sight_hop : ∀ d j g : ZMod 6, j = 2 ∨ j = 3 ∨ j = 4 →
    ¬ Near (hopTo d j) (dirVec d + dirVec g) ∨ ¬ Near (dirVec d) (hopTo d j + dirVec g) := by decide +kernel

theorem sight_ends : ∀ d h g : ZMod 6, h = 0 ∨ h = 1 ∨ h = 5 →
    ¬ Near (dirVec d + dirVec (d + h)) (-dirVec d) ∧ (¬ Near (dirVec d + dirVec (d + h)) (-dirVec d + dirVec g) ∨
      ¬ Near (-dirVec d) (dirVec d + dirVec (d + h) + dirVec g)) := by decide +kernel

theorem dir_inj : ∀ a b : ZMod 6, dirVec a = dirVec b → a = b := by decide +kernel

theorem home_dir : ∀ d j e : ZMod 6, hopTo d j + dirVec e = -dirVec d → e = d + j + 3 := by decide +kernel

theorem row_middle : ∀ d g : ZMod 6, g ≠ d + 3 → ∀ m : Fin 4,
    ¬ Near (dirVec d + (m : ℕ) • dirVec g) (hopTo d 3) := by decide +kernel

theorem row_back : ∀ d g : ZMod 6, g ≠ d + 3 → ∀ m : Fin 4,
    ¬ Near (hopTo d 3 + (m : ℕ) • dirVec d) (dirVec d + 4 • dirVec g) := by decide +kernel

theorem row_end : ∀ d : ZMod 6, hopTo d 3 + 4 • dirVec d = dirVec d + dirVec (d + 0) := by decide +kernel

theorem many_box {n : ℤ} {p : Node} (h : Fresh.Box n p) (g : ZMod 6) (m : ℕ) : Fresh.Box (n + m) (p + m • dirVec g) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [succ_nsmul, ← add_assoc]
    exact (ih.add g).mono (by push_cast; omega)

theorem front_free {P : Algo} {d φ : ZMod 6} {c0 m : Fin (P.extra + 1)} {z : Node}
    (hz : (frontSees P d φ none c0 m).2 = .toward z) (z0 : z ≠ 0) : Fresh.Box 2 z ∧ ∀ i, line d i ≠ z := by
  obtain ⟨f, hf⟩ := front_next hz
  obtain ⟨n0, n2, -, -⟩ := front_nodes d f (hf ▸ z0)
  rw [← hf] at n0 n2
  refine ⟨by rw [hf]; exact (line_box d 2).add f, fun i => ?_⟩
  obtain rfl | rfl | rfl := TwoColourTurn.three i
  · exact n0.symm
  · exact z0.symm
  · exact n2.symm

end TwoColourTurnNear

section Answers
variable (P : Algo) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
include hS

/-- **One target for all frames.** After the push of the middle particle the front end goes to a free node `z` out of
sight of the back end. If the back end, on seeing the empty place, goes to a free node in the frame `β` and to a free node
in the frame `β'`, then these nodes are equal: with the hole there the survivors are the same. So at most one of the five
free nodes next to it is ever its answer. `P` is a walker that solves every admitted world, with any number of colours. -/
theorem twoColourTurnNear_target (hW : Walks P) {d β β' τ φ : ZMod 6} {c0 m c2 : Fin (P.extra + 1)}
    (h : Stuck P d β τ φ none c0 m c2) (h' : Stuck P d β' τ φ none c0 m c2) {z : Node}
    (hz : (frontSees P d φ none c0 m).2 = .toward z) (z0 : z ≠ 0) (hn : ¬ Near (-dirVec d) z) {y y' : Node}
    (hy : (gapSees P d β m).2 = .toward y) (hy' : (gapSees P d β' m).2 = .toward y') (y0 : y ≠ 0) (y0' : y' ≠ 0) :
    y' = y := by
  have run : ∀ β, Stuck P d β τ φ none c0 m c2 → ∀ y, (gapSees P d β m).2 = .toward y → y ≠ 0 →
      (⟨wide 0, y, line d⟩ : World).Admitted ∧ ∃ k, Run P d y β τ φ ⟨parted d y z k m
        ((frontSees P d φ none c0 m).1.getD c2) false true, fun _ => none⟩ := by
    intro β h y hy y0
    have hf : Free d y z := ⟨toward_next hy, front_next hz, y0, z0⟩
    have s := gap_enter hf.hop hf.ne (gap_act (t := some y) hn (hf.z_line 2).symm (hf.y_line 0) (hf.y_line 2) hy
      (gap_run h hz z0 (hf.y_box.mono (by norm_num)) hf.y_line))
    simp only [ne_eq, not_true_eq_false, decide_false, hf.ne, not_false_eq_true, decide_true] at s
    exact ⟨row_admitted (hf.y_box.mono (by norm_num)) hf.y_line, _, s⟩
  obtain ⟨a, k, s⟩ := run β h y hy y0
  obtain ⟨a', k', s'⟩ := run β' h' y' hy' y0'
  refine twoColourTurnHop_same P hW hS a a' (trio_ok _ _ _) (trio_ok _ _ _) s s' (k := 0) rfl (fun _ => rfl)
    fun i hi => ?_
  obtain rfl | rfl | rfl := TwoColourTurn.three i
  · exact absurd rfl hi
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- **A hop out of sight occurs in one frame only.** As in `twoColourTurnNear_target`; a particle that sees nobody walks
along `δ`, and `z` is out of sight of `hopTo d j` too. If the back end goes to `hopTo d j`, `j = 2, 3, 4`, on seeing the
empty place in the frame `β`, then in every other frame it stays or pushes toward `0`. -/
theorem twoColourTurnNear_once {δ : ZMod 6} (hδ : (P.rule (seesNobody _)).2 = .expand δ) {d β β' τ φ j : ZMod 6}
    (hj : j = 2 ∨ j = 3 ∨ j = 4) {c0 m c2 : Fin (P.extra + 1)} (h : Stuck P d β τ φ none c0 m c2)
    (h' : Stuck P d β' τ φ none c0 m c2) {z : Node} (hz : (frontSees P d φ none c0 m).2 = .toward z) (z0 : z ≠ 0)
    (hn : ¬ Near (-dirVec d) z) (hn' : ¬ Near (hopTo d j) z) (hy : (gapSees P d β m).2 = .toward (hopTo d j))
    (hb : β' ≠ β) : (gapSees P d β' m).2 = .stay ∨ (gapSees P d β' m).2 = .toward 0 := by
  cases hd : (gapSees P d β' m).2 with
  | stay => exact Or.inl rfl
  | toward y =>
    right
    by_contra hc
    have y0 : y ≠ 0 := fun h => hc (congrArg _ h)
    obtain rfl := twoColourTurnNear_target P hS ⟨δ, hδ⟩ h h' hz z0 hn hy hd (far_nodes d j hj).2.2.1 y0
    have e1 := twoColourTurnLeave_walk P hS hδ hj h hz z0 hn hn' hy
    have e2 := twoColourTurnLeave_walk P hS hδ hj h' hz z0 hn hn' hd
    exact hb (add_right_cancel (dir_inj _ _ (add_left_cancel (e2.trans e1.symm))))

/-- **In the frame of the middle particle the back end does not hop out of sight**, wherever the front end has gone. After
the push the front end goes to a free node `z`, any of the five. Then the back end in the frame `τ`, the frame of the
middle particle, does not go to `hopTo d j`, `j = 2, 3, 4`, on seeing the empty place. Otherwise, with the hole on `z`, it
and the middle particle would see nobody and walk in parallel (`twoColourTurnNear_parallel`). Every number of colours. -/
theorem twoColourTurnNear_frame {δ : ZMod 6} (hδ : (P.rule (seesNobody _)).2 = .expand δ) {d τ φ j : ZMod 6}
    (hj : j = 2 ∨ j = 3 ∨ j = 4) {c0 m c2 : Fin (P.extra + 1)} (h : Stuck P d τ τ φ none c0 m c2) {z : Node}
    (hz : (frontSees P d φ none c0 m).2 = .toward z) (z0 : z ≠ 0) :
    (gapSees P d τ m).2 ≠ .toward (hopTo d j) := by
  intro hy
  obtain ⟨bz, lz⟩ := front_free hz z0
  obtain ⟨f1, f2, y0, -⟩ := far_nodes d j hj
  have hf : Free d (hopTo d j) z := ⟨toward_next hy, front_next hz, y0, z0⟩
  have s := gap_run h hz z0 (bz.mono (by norm_num)) lz
  simp only [ne_eq, not_true_eq_false, decide_false] at s
  have s := gap_hop hy hf.ne (lz 0) (lz 2) s
  rw [decide_eq_true hf.ne.symm] at s
  have adm := row_admitted (bz.mono (by norm_num)) lz
  have b1 : Fresh.Box 3 (dirVec d) := (line_box d 2).mono (by norm_num)
  have b2 : Fresh.Box 3 (hopTo d j) := hf.y_box.mono (by norm_num)
  rcases sight_hop d j (τ + δ) hj with hg | hg
  · exact twoColourTurnNear_parallel P hS hδ (trio_ok _ _ _) adm s (i := 1) (j := 0) (k := 2) (by decide) (by decide)
      (by decide) rfl rfl rfl rfl (p := dirVec d) (q := hopTo d j) rfl rfl f2 hg (lz 2) hf.ne.symm b1 b2
  · exact twoColourTurnNear_parallel P hS hδ (trio_ok _ _ _) adm s (i := 0) (j := 1) (k := 2) (by decide) (by decide)
      (by decide) rfl rfl rfl rfl (p := hopTo d j) (q := dirVec d) rfl rfl f1 hg hf.ne.symm (lz 2) b2 b1

/-- **One of the hops out of sight is excluded in every frame.** As in `twoColourTurnNear_once`. If the direction
`d + j + 3` from `hopTo d j` back home is the direction `τ + δ` in which the middle particle walks when it sees nobody,
then the back end does not go to `hopTo d j` on seeing the empty place, in any frame. -/
theorem twoColourTurnNear_never {δ : ZMod 6} (hδ : (P.rule (seesNobody _)).2 = .expand δ) {d β τ φ j : ZMod 6}
    (hj : j = 2 ∨ j = 3 ∨ j = 4) (hτ : τ + δ = d + j + 3) {c0 m c2 : Fin (P.extra + 1)}
    (h : Stuck P d β τ φ none c0 m c2) {z : Node} (hz : (frontSees P d φ none c0 m).2 = .toward z) (z0 : z ≠ 0)
    (hn : ¬ Near (-dirVec d) z) (hn' : ¬ Near (hopTo d j) z) : (gapSees P d β m).2 ≠ .toward (hopTo d j) := by
  intro hy
  have e := home_dir d j _ (twoColourTurnLeave_walk P hS hδ hj h hz z0 hn hn' hy)
  obtain rfl : β = τ := add_right_cancel (e.trans hτ.symm)
  exact twoColourTurnNear_frame P hS hδ hj h hz z0 hy

/-- **Straight back and straight on.** The front end goes straight on, to `dirVec d + dirVec d` (`h = 0`). Then the back
end does not go straight back, to `hopTo d 3`, on seeing the empty place, in any frame, unless the middle particle, seeing
nobody, walks toward the start node of the back end (`hτ`). Otherwise let the hole be on the node of the front end: the
middle particle walks away, and the back end walks along the row onto the hole. Every number of colours. -/
theorem twoColourTurnNear_straight {δ : ZMod 6} (hδ : (P.rule (seesNobody _)).2 = .expand δ) {d β τ φ : ZMod 6}
    (hτ : τ + δ ≠ d + 3) {c0 m c2 : Fin (P.extra + 1)} (h : Stuck P d β τ φ none c0 m c2)
    (hz : (frontSees P d φ none c0 m).2 = .toward (dirVec d + dirVec (d + 0))) :
    (gapSees P d β m).2 ≠ .toward (hopTo d 3) := by
  intro hy
  have hj : (3 : ZMod 6) = 2 ∨ (3 : ZMod 6) = 3 ∨ (3 : ZMod 6) = 4 := Or.inr (Or.inl rfl)
  obtain ⟨o1, z0, o3⟩ := out_nodes d 0 (Or.inl rfl)
  have e := home_dir d 3 _ (twoColourTurnLeave_walk P hS hδ hj h hz z0 o1 (o3 3 hj) hy)
  have e : β + δ = d := e.trans (by rw [add_assoc]; exact add_eq_left.2 (by decide))
  obtain ⟨bz, lz⟩ := front_free hz z0
  have y0 := (far_nodes d 3 hj).2.2.1
  have hf : Free d (hopTo d 3) (dirVec d + dirVec (d + 0)) := ⟨toward_next hy, front_next hz, y0, z0⟩
  have s := gap_run h hz z0 (bz.mono (by norm_num)) lz
  simp only [ne_eq, not_true_eq_false, decide_false] at s
  have s := gap_hop hy hf.ne (lz 0) (lz 2) s
  rw [decide_eq_true hf.ne.symm] at s
  have adm := row_admitted (bz.mono (by norm_num)) lz
  obtain ⟨-, D, s1, a1, m1, r1⟩ := lone_many hS hδ (trio_ok _ _ _) adm s (i := 1) (k := 2) (p := dirVec d) (by decide)
    rfl rfl rfl (lz 2) 4 (fun n hn l al hl => by
      obtain rfl | rfl | rfl := TwoColourTurn.three l
      · exact row_middle d (τ + δ) hτ ⟨n, hn⟩
      · exact absurd rfl hl
      · exact nomatch al) fun n hn => (many_box (line_box d 2) (τ + δ) n).mono (by omega)
  have w0 : (trio β τ φ 0).rot + δ = d := e
  obtain ⟨hb, -⟩ := lone_many hS hδ (trio_ok _ _ _) adm s1 (i := 0) (k := 2) (p := hopTo d 3) (by decide)
    (by rw [a1]; rfl) (by rw [a1]; rfl) (r1 0 (by decide)) hf.ne.symm 4 (fun n hn l al hl => by
      rw [w0]
      obtain rfl | rfl | rfl := TwoColourTurn.three l
      · exact absurd rfl hl
      · rw [m1]; exact row_back d (τ + δ) hτ ⟨n, hn⟩
      · rw [a1] at al; exact nomatch al) fun n hn => by
      rw [w0]
      interval_cases n
      · exact (many_box hf.y_box d 0).mono (by norm_num)
      · exact (many_box hf.y_box d 1).mono (by norm_num)
      · exact (many_box hf.y_box d 2).mono (by norm_num)
      · exact (many_box hf.y_box d 3).mono (by norm_num)
      · rw [row_end]; exact bz.mono (by norm_num)
  rw [w0] at hb
  exact hb (row_end d)

/-- What the middle particle decides on `dirVec d`, in the frame `τ`, after it has followed the front end, which stands on
`z`, while the back end is still at home. -/
def twoColourTurnNear_middleSees (P : Algo) (d τ : ZMod 6) (z : Node) (k m c2 : Fin (P.extra + 1)) : Decided (P.extra + 1) :=
  decision P (wide 0) (parted d (-dirVec d) z k m c2 true true) 1 ⟨τ, false⟩

/-- **The middle particle does not go on to a new node.** The front end goes to `dirVec d + dirVec (d + h)`, `h = 0, 1, 5`,
and the middle particle follows onto `dirVec d`, while the back end, in the same frame as the front end, has not acted.
Then the middle particle goes to `0`, pushes the front end, or stays. Otherwise, with the hole on its new node, the two
ends would see nobody and walk in parallel. Every number of colours, whatever the back end does on seeing the empty
place. -/
theorem twoColourTurnNear_middle {δ : ZMod 6} (hδ : (P.rule (seesNobody _)).2 = .expand δ) {d τ φ h : ZMod 6}
    (hh : h = 0 ∨ h = 1 ∨ h = 5) {c0 m c2 : Fin (P.extra + 1)} (st : Stuck P d φ τ φ none c0 m c2)
    (hz : (frontSees P d φ none c0 m).2 = .toward (dirVec d + dirVec (d + h))) {x : Node}
    (hx : (twoColourTurnNear_middleSees P d τ (dirVec d + dirVec (d + h)) c0 m ((frontSees P d φ none c0 m).1.getD c2)).2 = .toward x) :
    x = 0 ∨ x = dirVec d + dirVec (d + h) := by
  by_contra hcon
  obtain ⟨x0, xz⟩ := not_or.1 hcon
  obtain ⟨n0, z0, -⟩ := out_nodes d h hh
  obtain ⟨bz, lz⟩ := front_free hz z0
  obtain ⟨n1, n2⟩ := sight_ends d h (φ + δ) hh
  generalize dirVec d + dirVec (d + h) = z at *
  obtain ⟨f, hf⟩ : ∃ f, x = dirVec d + dirVec f := toward_next hx
  obtain ⟨m0, m2, -, -⟩ := front_nodes d f (hf ▸ x0)
  have bx : Fresh.Box 2 x := by rw [hf]; exact (line_box d 2).add f
  rw [← hf] at m0 m2
  have lx : ∀ i, line d i ≠ x := fun i => by
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact m0.symm
    · exact Ne.symm x0
    · exact m2.symm
  have s := gap_middle (lz 2).symm (lx 2) (gap_run st hz z0 (bx.mono (by norm_num)) lx)
  rw [decide_eq_true (Ne.symm xz)] at s
  obtain ⟨e, he⟩ : ∃ e, decision P (wide 0) (parted d (-dirVec d) z c0 m ((frontSees P d φ none c0 m).1.getD c2) true
      true) 1 (trio φ τ φ 1) = (e, .toward x) := ⟨_, Prod.ext rfl hx⟩
  have s1 := shy_turn s (i := 1) (fun h => h) rfl he (T := ⟨dirVec d, some x⟩) (by
    refine mv_go rfl ⟨f, hf⟩ (fun j _ h => ?_) fun j _ h => ?_ <;>
      obtain rfl | rfl | rfl := TwoColourTurn.three j <;> exact nomatch h.2) (s.clear 1)
  have l2 : dirVec d ≠ x := lx 2
  simp only [parted, up1, decide_eq_true l2] at s1
  have s2 := shy_turn s1 (i := 1) (fun h => h) rfl (committed (Option.some_ne_none _) _) (T := ⟨x, none⟩)
    (mv_in (p := dirVec d) rfl (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact lx 0
      · exact lx 2
      · exact Ne.symm xz) _) ⟨clear_box (bx.mono (by norm_num)), fun h => h⟩
  simp only [up1, ne_eq, not_true_eq_false, decide_false] at s2
  have adm := row_admitted (bx.mono (by norm_num)) lx
  have b0 : Fresh.Box 3 (-dirVec d) := (line_box d 0).mono (by norm_num)
  have bz : Fresh.Box 3 z := bz.mono (by norm_num)
  rcases n2 with hg | hg
  · exact twoColourTurnNear_parallel P hS hδ (trio_ok _ _ _) adm s2 (i := 0) (j := 2) (k := 1) (by decide) (by decide)
      (by decide) rfl rfl rfl rfl (p := -dirVec d) (q := z) rfl rfl n0 hg (lx 0) (Ne.symm xz) b0 bz
  · exact twoColourTurnNear_parallel P hS hδ (trio_ok _ _ _) adm s2 (i := 2) (j := 0) (k := 1) (by decide) (by decide)
      (by decide) rfl rfl rfl rfl (p := z) (q := -dirVec d) rfl rfl n1 hg (Ne.symm xz) (lx 0) bz b0

/-- **What is left of the answers on the empty place.** Let `P` be a two-colour algorithm that solves every admitted world,
in which a particle that sees nobody walks along `δ`; the middle particle keeps the start colour after its push; the back
end, in every frame, stays and takes `u` on seeing the start colour; and the front end, in the frame `φ`, goes to
`dirVec d + dirVec (d + h)` on seeing `u`.
(1) If `h = 0, 1, 5`, one free node `y` is the target in all frames in which the back end goes to a free node on seeing the
empty place. If `y = hopTo d j` with `j = 2, 3, 4`, this happens in one frame `β` only, `β + δ = d + j + 3`, which is not
the frame `τ`; in the other five the back end stays or pushes; and if `h = 0` and `j = 3`, then `τ + δ = d + 3`.
(2) For every `h ≠ 3`, also `h = 2, 4`, the back end in the frame `τ` does not go to `hopTo d j`, `j = 2, 3, 4`. -/
theorem twoColourTurnNear_left {δ : ZMod 6} (hδ : (P.rule (seesNobody _)).2 = .expand δ)
    {d τ : ZMod 6} {u : Fin (P.extra + 1)} (sp : Split P d τ u 0)
    (hb : ∀ β, (backSees P d β 0 0).2 = .stay ∧ (backSees P d β 0 0).1.getD 0 = u) {φ h : ZMod 6} (h3 : h ≠ 3)
    (hz : (frontSees P d φ none u 0).2 = .toward (dirVec d + dirVec (d + h))) :
    ((h = 0 ∨ h = 1 ∨ h = 5) →
      (∀ β β' y y', (gapSees P d β 0).2 = .toward y → (gapSees P d β' 0).2 = .toward y' → y ≠ 0 → y' ≠ 0 → y' = y) ∧
      ∀ β j : ZMod 6, j = 2 ∨ j = 3 ∨ j = 4 → (gapSees P d β 0).2 = .toward (hopTo d j) →
        β + δ = d + j + 3 ∧ β ≠ τ ∧ (h = 0 → j = 3 → τ + δ = d + 3) ∧
        ∀ β', β' ≠ β → (gapSees P d β' 0).2 = .stay ∨ (gapSees P d β' 0).2 = .toward 0) ∧
    ∀ j : ZMod 6, j = 2 ∨ j = 3 ∨ j = 4 → (gapSees P d τ 0).2 ≠ .toward (hopTo d j) := by
  have st : ∀ β, Stuck P d β τ φ none u 0 0 := fun β => by
    have s := (Stuck.start sp.push.1 sp.push.2 β φ).back (t := none) (hb β).1
    rwa [(hb β).2] at s
  have z0 : dirVec d + dirVec (d + h) ≠ 0 := (by decide +kernel : ∀ d h : ZMod 6, h ≠ 3 → dirVec d + dirVec (d + h) ≠ 0) d h h3
  refine ⟨fun hh => ?_, fun j hj => twoColourTurnNear_frame P hS hδ hj (st τ) hz z0⟩
  obtain ⟨o1, -, o3⟩ := out_nodes d h hh
  refine ⟨fun β β' y y' hy hy' y0 y0' =>
    twoColourTurnNear_target P hS ⟨δ, hδ⟩ (st β) (st β') hz z0 o1 hy hy' y0 y0', fun β j hj hy => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact home_dir d j _ (twoColourTurnLeave_walk P hS hδ hj (st β) hz z0 o1 (o3 j hj) hy)
  · rintro rfl
    exact twoColourTurnNear_frame P hS hδ hj (st β) hz z0 hy
  · rintro rfl rfl
    by_contra hτ
    exact twoColourTurnNear_straight P hS hδ hτ (st β) hz hy
  · exact fun β' hne => twoColourTurnNear_once P hS hδ hj (st β) (st β') hz z0 o1 (o3 j hj) hy hne

end Answers

end MobilityMatters.Survey.BlackHoleSearchAmoebots
