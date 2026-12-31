module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourFarOpposite

@[expose] public section

/-!
# Two-colour stayers and the exact goal: the third particle goes far away at once in at most one rotation

Hub task #7498 (continues #7490, #7486 and #7480). Model: `ParticleModel.lean`, unchanged, with its declared
restrictions (three particles, no Δ start, "exact" means that every survivor names the black hole), rotations
fixed for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1, Theorem 4 (p. 6); non-atomic asynchronous
scheduler, and the rule that an expanded particle contracts into its target as soon as that is free: pp. 3-4 (PDF
pages). *`P` solves* means: `P` solves the exact goal on every admitted world. The start is `r, (0,0), (1,0)` with
`Far r`: particle 0 (the end on `r`), particle 1 (the end on the origin), the middle particle 2 on `(1,0)`.

Names of hypotheses (as in `TwoColourFarOpposite.lean`). `hP`: `OneSearches P`. `h2`: two colours. `h3`, `hx`, `h0`:
the straight start `(-1,0), (0,0), (1,0)` is opened by the middle with colour `c`, and the end on `(-1,0)` enters the
free node `x ≠ (0,0)` in rotation `f`. `hc`: `c ≠ 0`. `hr`: `Far r`. `hm`, `hm2`: the end on the origin, then the end
on `r`, takes `c`, in every rotation. `hA`: in the rotations `A` the middle pushes an end and keeps colour 0. `hi`: in
every rotation that pushed end does not move and then has the colour `a`. The third particle is the other end. A
rotation `ρ` of the third particle is *opposed* if `ρ - 3` is in `A`. *Far*: free, and more than two hops from the
pushed end. A *far rotation* is an opposed rotation in which the third particle enters a far node at once. *The later
push*: the third particle, back on its node with colour 0, pushes the middle, after the pushed end has changed its
colour too.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| row `obligation_lb_DiLuna2026Proximity_exact_1` | - | NOT PROVED here: it needs `thm4` |
| items (1), (2): **at most one far rotation**, every `r`, every `x`, both `a`; the end on `r` is the third particle: `AtMostOneFar.one` | `twoColourFarMixed_origin` | PROVED (CONDITIONAL: `P` solves; `hP`; `h2`; `h3`, `hx`, `h0`, `hc`; `hr`; `hm`, `hm2`; `hA`; `hi`) |
| the same, the end on the origin is the third particle | `twoColourFarMixed_far` | PROVED (CONDITIONAL: as before) |
| item (3), part: in the far rotation that is left the later push does not have the colour 0: `AtMostOneFar.colour` | the same two theorems | PROVED (CONDITIONAL: as before) |
| the same for any start and history, either end | `TwoColourFarMixed.third_one` | PROVED (CONDITIONAL: `P` solves; `hP`; two colours; `Chain`, `Geo`, the nodes in `Box 2`; the shapes and colours of the push; `hi`; all rotations of `i` and `k`; the first steps of the straight start, `x ≠ (0,0)`, `c ≠ 0`) |
| no two opposite rotations are far | `TwoColourFarMixed.AtMostOneFar.opposite` | PROVED (CONDITIONAL: `AtMostOneFar`) |
| if the middle pushes in all six rotations: in five of them the third particle enters no far node at once | `TwoColourFarMixed.AtMostOneFar.near` | PROVED (CONDITIONAL: `AtMostOneFar` with every rotation in `A`; says nothing for `r = (2,0)`, where `straight_push` excludes such an `A`) |
| not in the source: two survivors of equal colour in opposite rotations that look together never die | `TwoColourFarMixed.sync_lives` | PROVED (CONDITIONAL: `hP`; an admitted world on the open field; a reached state with nothing pending; the two are contracted on different nodes off the hole, in `Box 10`) |
| not in the source: such survivors do not belong to two holes; any number of colours, one pair of rotations | `TwoColourFarMixed.equal_opposite`, `mirror_one` | PROVED (CONDITIONAL: `P` solves; `hP`; both holes belong to them: `Left` twice, `Leaves` twice) |
| not in the source: `side_two`, `zero_once` (#7490) for one opposed rotation instead of two | `TwoColourFarMixed.side_single`, `zero_never` | PROVED (CONDITIONAL: `P` solves; `hP`; two colours; `c ≠ 0`; `a' ≠ a`; `First`; the nodes in `Box 2`) |
| item (3), rest: one far rotation, whose later push has the colour `c` | - | NOT PROVED, not refuted; see below |
| item (4) | - | NOT PROVED (not attempted) |

`AtMostTwo` (#7490) left two far rotations with later push colours 0 and `c`; these are excluded here, opposite or not.
**No survey row is proved here, and Theorem 4 is not refuted here.** If no rule solves every admitted world, the
theorems are vacuous; their content is that the rules outside their conclusions fail.

## The argument

1. *Looking at the same time (`sync_lives`).* Two survivors have equal colours and opposite rotations. The adversary
   lets both look, then both move, again and again. While nobody has moved, the half-turn about their midpoint
   exchanges them, so they decide alike. If both want to enter a node, both change their shape; `OneSearches` forbids
   that. The only exception is that each wants the node of the other one: then the first gets the edge, is blocked for
   ever, and the second never moves again. In all cases nobody enters a hole. The earlier files let one particle act
   at a time, and there the first move breaks the symmetry; this is why they needed two or three rotations.
2. *Two holes (`equal_opposite`).* If the survivors belong to two holes, somebody has to die on one of the two
   (`pair_death`). By 1 nobody does.
3. *A later push with colour 0 (`zero_never`).* It leaves two survivors of colour 0, the pusher in a rotation `κ - 3`
   and the third particle in `κ`. The half-turn that exchanges them gives a second hole. So 2 applies, already to one
   far rotation.
4. *Counting (`third_one`).* With two colours every later push has the colour `c`, and two far rotations with that
   colour are excluded by `colour_once` (#7490).

What happens after the row `z, p_i, p_j` forms again is not needed for this.

## Search

Programs in `ownscratch/lane7/7498/`, about 22 CPU-minutes in all; a limit decides nothing, and nothing in the proofs
rests on the search. All of them let one particle act at a time, so they do not see the argument above.
* `h2.cpp` (`h.cpp` of #7490, the return from the far node prescribed, up to two new nodes), `r = (2,-1)`, `a = 0`, two
  opposite far rotations, push colours 0 and `c`: with the end on the origin pushed 23 of 90 cases are contradictory
  by forced decisions alone, with the end on `r` pushed 26 of 90; there the row forms again and the run closes. The
  others reach a limit of 1 to 50 s.
* `pr2.cpp`: only the two survivors, one of which keeps its shape. One far rotation, later push with colour `c`, and
  the straight start in all rotations: in two of six cases a rule passes (`x = (-2,0)`, the lone rear survivor names
  the hole of the push), four reach a limit of 18 s. So for these two the survivors of that push alone give no
  contradiction, and a proof of the rest of item (3) needs the other configurations or a non-atomic schedule there too.
Import closure: 64 files (budget 76), by `scripts/check_closure.py`.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace TwoColourFarMixed

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourSearching
open TwoColourFixedTarget TwoColourBentOpen TwoColourSecondOpen TwoColourBothMarked TwoColourMarkedPush
open TwoColourTwoPushes TwoColourThirdActs TwoColourThirdMoves TwoColourThirdEnters TwoColourThirdNear
open TwoColourThirdLong TwoColourFarOpposite

/-! ## Two survivors that look at the same time -/

section Sync
variable {P : Algo} {w : World} {o : Fin 3 → LocalOrientation} {i j k : Fin 3} {u v : Node}

/-- The survivor `j` is expanded toward the node of the other survivor `k`, which is contracted. -/
structure SyncBlocked (i j k : Fin 3) (u v : Node) {c : ℕ} (s : State c) : Prop where
  aj : s.cfg.alive j = true
  ak : s.cfg.alive k = true
  ai : s.cfg.alive i = false
  sj : s.cfg.shape j = ⟨u, some v⟩
  sk : s.cfg.shape k = ⟨v, none⟩

/-- If `k` keeps its shape in the event, `j` stays blocked. -/
theorem SyncBlocked.step (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (uh : u ≠ w.hole) (vh : v ≠ w.hole)
    {s : State (P.extra + 1)} (h : SyncBlocked i j k u v s) (e : Silbot.Event (Fin 3))
    (hk : (stepS P w o s e).cfg.shape k = ⟨v, none⟩) : SyncBlocked i j k u v (stepS P w o s e) := by
  cases e with
  | idle => exact h
  | look x =>
    have : (stepS P w o s (.look x)).cfg = s.cfg := by simp only [stepS]; split_ifs <;> rfl
    exact ⟨by rw [this]; exact h.aj, by rw [this]; exact h.ak, by rw [this]; exact h.ai, by rw [this]; exact h.sj, hk⟩
  | move x =>
    by_cases hx : s.cfg.alive x = true
    swap
    · have : stepS P w o s (.move x) = s := by simp [stepS, hx]
      rw [this]; exact h
    cases hp : s.pending x with
    | none =>
      have : stepS P w o s (.move x) = s := by simp [stepS, hp]
      rw [this]; exact h
    | some a =>
      have e1 : stepS P w o s (.move x) = ⟨actS s.cfg w.hole x a, Function.update s.pending x none⟩ := by
        simp only [stepS, hx, ↓reduceIte, hp]
      rw [e1] at hk ⊢
      rcases three ij ik jk x with rfl | rfl | rfl
      · rw [h.ai] at hx; exact nomatch hx
      · have hm : mvS s.cfg x a.2 = ⟨u, some v⟩ := by
          have hf : Full s.cfg v := ⟨k, h.ak, by rw [h.sk]⟩
          unfold mvS
          simp only [h.sj, hf, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_, hk⟩
        · simp only [actS, hm, Function.update_self]; simpa using uh
        · simp only [actS, Function.update_of_ne jk.symm]; exact h.ak
        · simp only [actS, Function.update_of_ne ij]; exact h.ai
        · simp only [actS, hm, Function.update_self]
      · have hm : mvS s.cfg x a.2 = ⟨v, none⟩ := by
          have := hk
          simp only [actS, Function.update_self] at this
          exact this
        refine ⟨?_, ?_, ?_, ?_, hk⟩
        · simp only [actS, Function.update_of_ne jk]; exact h.aj
        · simp only [actS, hm, Function.update_self]; simpa using vh
        · simp only [actS, Function.update_of_ne ik]; exact h.ai
        · simp only [actS, Function.update_of_ne jk]; exact h.sj

/-- **Two survivors of equal colour in opposite rotations that look at the same time never die**, if at most one of
them ever moves. As long as nobody moves, the half-turn about their midpoint exchanges them, so they decide alike.
If both decide to enter a node, both change their shape, which `OneSearches` forbids, unless they want the edge
between them; then the first one gets it and is blocked for ever, and the other one never moves again. -/
theorem sync_lives (hP : OneSearches P) (hw : w.Admitted) (ho : CommonChirality o) (area : w.area = Fresh.field)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {κ : ZMod 6} (oj : o j = ⟨κ, false⟩) (ok : o k = ⟨κ + 3, false⟩)
    {s : State (P.extra + 1)} (hr : Reached P w o s) (pn : ∀ m, s.pending m = none) (uv : u ≠ v)
    (bu : Fresh.Box 10 u) (bv : Fresh.Box 10 v) (uh : u ≠ w.hole) (vh : v ≠ w.hole) {c : Fin (P.extra + 1)}
    (h : Duo j k i s ⟨u, none⟩ ⟨v, none⟩ c c none none) (n : ℕ) (m : Fin 3) (hm : m ≠ i) :
    (go P w o (cyc j k i) s n).cfg.alive m = true := by
  have hpl : Plays P w o s (cyc j k i) := plays_cyc jk ij.symm ik.symm fun m _ => pn m
  have const := hP w o s j k i hw ho hr jk ij.symm ik.symm h.ai h.aj h.ak (by rw [h.si]) (by rw [h.sj]) pn _ hpl
  rw [h.si, h.sj] at const
  -- once `j` is blocked, it stays so
  have stay : ∀ N, SyncBlocked i j k u v (go P w o (cyc j k i) s N) → ∀ M, SyncBlocked i j k u v (go P w o (cyc j k i) s (N + M)) := by
    intro N hN M
    have hk := const.resolve_left fun hc => by have := hc N; rw [hN.sj] at this; simp at this
    induction M with
    | zero => exact hN
    | succ M ih => exact ih.step ij ik jk uh vh _ (hk (N + M + 1))
  have key : ∀ N, (∃ c, Duo j k i (go P w o (cyc j k i) s (6 * N)) ⟨u, none⟩ ⟨v, none⟩ c c none none) ∨
      SyncBlocked i j k u v (go P w o (cyc j k i) s (6 * N)) := by
    intro N
    induction N with
    | zero => exact Or.inl ⟨c, h⟩
    | succ N ih =>
      rcases ih with ⟨c, D⟩ | hB
      swap
      · exact Or.inr (stay _ hB 6)
      have snd := (hr.plays hpl (6 * N)).sound hw.distinct ho
      have e0 : cyc j k i (6 * N) = .look j := by simp [cyc]
      have e1 : cyc j k i (6 * N + 1) = .look k := by simp [cyc, show (6 * N + 1) % 6 = 1 by omega]
      have e2 : cyc j k i (6 * N + 2) = .move j := by simp [cyc, show (6 * N + 2) % 6 = 2 by omega]
      have e3 : cyc j k i (6 * N + 3) = .move k := by simp [cyc, show (6 * N + 3) % 6 = 3 by omega]
      have e4 : cyc j k i (6 * N + 4) = .look i := by simp [cyc, show (6 * N + 4) % 6 = 4 by omega]
      have e5 : cyc j k i (6 * N + 5) = .move i := by simp [cyc, show (6 * N + 5) % 6 = 5 by omega]
      have g1 : go P w o (cyc j k i) s (6 * N + 1) = stepS P w o (go P w o (cyc j k i) s (6 * N)) (.look j) := by
        rw [go, e0]
      have g2 : go P w o (cyc j k i) s (6 * N + 2) = stepS P w o (go P w o (cyc j k i) s (6 * N + 1)) (.look k) := by
        rw [go, e1]
      have g3 : go P w o (cyc j k i) s (6 * N + 3) = stepS P w o (go P w o (cyc j k i) s (6 * N + 2)) (.move j) := by
        rw [go, e2]
      have g4 : go P w o (cyc j k i) s (6 * N + 4) = stepS P w o (go P w o (cyc j k i) s (6 * N + 3)) (.move k) := by
        rw [go, e3]
      have g5 : go P w o (cyc j k i) s (6 * N + 5) = stepS P w o (go P w o (cyc j k i) s (6 * N + 4)) (.look i) := by
        rw [go, e4]
      have g6 : go P w o (cyc j k i) s (6 * (N + 1)) = stepS P w o (go P w o (cyc j k i) s (6 * N + 5)) (.move i) := by
        rw [show 6 * (N + 1) = 6 * N + 5 + 1 by ring, go, e5]
      have D' : Duo j k i (go P w o (cyc j k i) s (6 * N)) ⟨u, none⟩ ⟨u + v - u, (none : Option Node).map (u + v - ·)⟩
          c c none none := by
        rw [add_sub_cancel_left]; exact D
      have tw := Sym.twin jk ij.symm ik.symm D'
      obtain ⟨f1, d1⟩ := D.look (w := w) (o := o) jk
      obtain ⟨-, d2⟩ := d1.swap.look (w := w) (o := o) jk.symm
      rw [← g1] at f1 d2
      rw [← g2] at d2
      -- both decide alike
      have hde : decision P w.area (go P w o (cyc j k i) s (6 * N)).cfg k (o k) =
          ((decision P w.area (go P w o (cyc j k i) s (6 * N)).cfg j (o j)).1,
            (halfTurn (u + v) j k).de (decision P w.area (go P w o (cyc j k i) s (6 * N)).cfg j (o j)).2) := by
        have := carry (P := P) (A := Fresh.field) (A' := Fresh.field) (g := halfTurn (u + v) j k) snd snd (i := j)
          (fun m => (tw m).1) (fun m hm => ((tw m).2 hm).1) (fun m _ hm => ((tw m).2 hm).2) D.ai
          (by rw [D.si]; exact box_clear bu le_rfl)
          (by rw [D.si]; change Clear _ (u + v - u); rw [add_sub_cancel_left]; exact box_clear bv le_rfl) κ
        rw [show (halfTurn (u + v) j k).π j = k from Equiv.swap_apply_left j k] at this
        rw [area, oj, ok]; exact this
      rw [f1, hde] at d2
      have d2 := d2.swap
      obtain ⟨b, x, hb⟩ : ∃ b x, decision P w.area (go P w o (cyc j k i) s (6 * N)).cfg j (o j) = (b, x) := ⟨_, _, rfl⟩
      have nx := fun y (hy : x = .toward y) => toward_next (P := P) (A := w.area)
        (s := (go P w o (cyc j k i) s (6 * N)).cfg) (i := j) (o := o j) (x := y) (by rw [hb]; exact hy)
      rw [hb] at d2
      rw [D.si] at nx
      cases x with
      | stay =>
        have d3 := d2.move (w := w) (o := o) jk ij.symm d2.mv_stay uh
        rw [← g3] at d3
        have d4 := d3.swap.move (w := w) (o := o) jk.symm ik.symm d3.swap.mv_stay vh
        rw [← g4] at d4
        have g5' : go P w o (cyc j k i) s (6 * N + 5) = go P w o (cyc j k i) s (6 * N + 4) := by
          rw [g5]; simp [stepS, d4.ak]
        have g6' : go P w o (cyc j k i) s (6 * (N + 1)) = go P w o (cyc j k i) s (6 * N + 4) := by
          rw [g6, g5']; simp [stepS, d4.ak]
        rw [g6']
        exact Or.inl ⟨_, d4.swap⟩
      | toward y =>
        obtain ⟨d, hy⟩ := nx y rfl
        have d3 := d2.move (w := w) (o := o) jk ij.symm
          (d2.mv_go jk ij.symm ik.symm ⟨d, hy⟩ uv fun h => nomatch h.2) uh
        rw [← g3] at d3
        by_cases yv : y = v
        · subst yv
          exact Or.inr (stay (6 * N + 3) ⟨d3.ai, d3.aj, d3.ak, d3.si, d3.sj⟩ 3)
        · have hy' : ∃ d, u + v - y = v + dirVec d := ⟨d + 3, by
            change y = u + dirVec d at hy
            rw [hy, dirVec_add_three]; abel⟩
          have d4 := d3.swap.move (w := w) (o := o) jk.symm ik.symm
            (d3.swap.mv_go jk.symm ik.symm ij.symm hy' uv.symm fun h => yv (Option.some.inj h.2)) vh
          rw [← g4] at d4
          rcases const with hc | hc
          · have := hc (6 * N + 4); rw [d4.sj] at this; simp at this
          · have := hc (6 * N + 4); rw [d4.si] at this; simp at this
  by_contra hd
  have hd := dead_go (P := P) (w := w) (o := o) (Bool.not_eq_true _ ▸ hd :
    (go P w o (cyc j k i) s n).cfg.alive m = false) (5 * n)
  rw [show n + 5 * n = 6 * n by ring] at hd
  rcases key n with ⟨c, D⟩ | hB <;> rcases three ij ik jk m with rfl | rfl | rfl
  · exact hm rfl
  · rw [D.ai] at hd; exact nomatch hd
  · rw [D.aj] at hd; exact nomatch hd
  · exact hm rfl
  · rw [hB.aj] at hd; exact nomatch hd
  · rw [hB.ak] at hd; exact nomatch hd

/-- **Two survivors of equal colour in opposite rotations do not belong to two holes.** Any number of colours, one
rotation of each survivor. -/
theorem equal_opposite (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w) {n : Fin 3 → Node}
    {y y' : Node} (Q : Site i n y y') (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {a : Fin 3 → Fin (P.extra + 1)}
    (ha : a j = a k) {ρ : Fin 3 → ZMod 6} (hρ : ρ k = ρ j + 3) (h : Left P i n a ρ y) (h' : Left P i n a ρ y') :
    False := by
  obtain ⟨w, o, t, e1, e2, hw, ho, hO, hr, hi, hs, hp⟩ := h ρ fun _ _ => rfl
  obtain ⟨w', o', t', e1', e2', hw', ho', hO', hr', hi', hs', hp'⟩ := h' ρ fun _ _ => rfl
  have pl : Plays P w o t (cyc j k i) := plays_cyc jk ij.symm ik.symm fun m _ => hp m
  have pl' : Plays P w' o' t' (cyc j k i) := plays_cyc jk ij.symm ik.symm fun m _ => hp' m
  have njk : n j ≠ n k := fun h => jk (Q.apart j k ij.symm ik.symm h)
  obtain ⟨N, m, hm, hd | hd⟩ := pair_death (hS _ hw) (hS _ hw') (e1'.trans e1.symm) (by rw [e2, e2']; exact Q.two.symm)
    hw.distinct hw'.distinct ho ho' (fun m hm => (hO' m hm).trans (hO m hm).symm) hr hr' hi hi'
    (fun m hm => by
      rw [(hs m hm).1, (hs m hm).2.1, (hs m hm).2.2, (hs' m hm).1, (hs' m hm).2.1, (hs' m hm).2.2]
      exact ⟨rfl, rfl, rfl⟩) hp hp' pl pl'
  · have := sync_lives hP hw ho e1 ij ik jk (hO j ij.symm) (by rw [hO k ik.symm, hρ]) hr hp njk (Q.box j ij.symm)
      (Q.box k ik.symm) (by rw [e2]; exact (Q.off j ij.symm).1) (by rw [e2]; exact (Q.off k ik.symm).1) (c := a j)
      ⟨(hs j ij.symm).1, (hs k ik.symm).1, hi, (hs j ij.symm).2.1, (hs k ik.symm).2.1, (hs j ij.symm).2.2,
        (hs k ik.symm).2.2.trans ha.symm, hp j, hp k⟩ N m hm
    rw [this] at hd; exact nomatch hd
  · have := sync_lives hP hw' ho' e1' ij ik jk (hO' j ij.symm) (by rw [hO' k ik.symm, hρ]) hr' hp' njk
      (Q.box j ij.symm) (Q.box k ik.symm) (by rw [e2']; exact (Q.off j ij.symm).2)
      (by rw [e2']; exact (Q.off k ik.symm).2) (c := a j)
      ⟨(hs' j ij.symm).1, (hs' k ik.symm).1, hi', (hs' j ij.symm).2.1, (hs' k ik.symm).2.1, (hs' j ij.symm).2.2,
        (hs' k ik.symm).2.2.trans ha.symm, hp' j, hp' k⟩ N m hm
    rw [this] at hd; exact nomatch hd

end Sync

/-! ## The survivors of a push with colour 0 -/

section Push
variable {P : Algo} {p : Fin 3 → Node} {i j k : Fin 3} {a a' b c : Fin (P.extra + 1)} {A B : ZMod 6 → Prop}
  {κ : ZMod 6} {z : Node}

/-- **Two survivors that a half-turn exchanges, in one pair of opposite rotations: impossible.** `mirror_pair`
(#7490) needs two such pairs. -/
theorem mirror_one (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w) (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) {v v' : Fin 3 → Node} {e e' : Fin 3 → Fin (P.extra + 1)} (L : Leaves P i v e (Rot j k A B) z)
    (L' : Leaves P i v' e' (Rot k j (fun κ => A (κ - 3)) (fun κ => B (κ - 3))) (v j + v k - z))
    (hv : ∀ m, m ≠ i → v m = v' m ∧ e m = e' m) (he : e j = e k) (hb : ∀ m, m ≠ i → Fresh.Box 10 (v m))
    (vjk : v j ≠ v k) (zj : v j ≠ z) (zk : v k ≠ z) (hz : z ≠ v j + v k - z) (B1 : B κ) (A1 : A (κ - 3)) : False := by
  have Q : Site i v z (v j + v k - z) := by
    refine ⟨fun m n hm hn h => ?_, hb, fun m hm => ?_, hz⟩
    · rcases three ij ik jk m with rfl | rfl | rfl <;> rcases three ij ik jk n with rfl | rfl | rfl
      all_goals first | rfl | exact absurd rfl hm | exact absurd rfl hn | exact absurd h vjk | exact absurd h.symm vjk
    · rcases three ij ik jk m with rfl | rfl | rfl
      · exact absurd rfl hm
      · exact ⟨zj, fun h => zk (by rw [add_sub_assoc] at h; exact (sub_eq_zero.1 (left_eq_add.1 h)))⟩
      · exact ⟨zk, fun h => zj (by rw [add_comm, add_sub_assoc] at h; exact (sub_eq_zero.1 (left_eq_add.1 h)))⟩
  let ρ : Fin 3 → ZMod 6 := fun m => if m = j then κ - 3 else κ
  have e1 : ρ j = κ - 3 := ite_eq_left rfl
  have e2 : ρ k = κ := ite_eq_right jk.symm
  refine equal_opposite hP hS Q ij ik jk he (ρ := ρ) (by rw [e1, e2, sub_add_cancel])
    (pinned L (fun _ _ => ⟨rfl, rfl⟩) fun m _ => ⟨?_, ?_⟩) (pinned L' hv fun m _ => ⟨?_, ?_⟩)
  · rintro rfl; rw [e1]; exact A1
  · rintro rfl; rw [e2]; exact B1
  · rintro rfl; rw [e2]; exact A1
  · rintro rfl; rw [e1, sub3]; exact B1

/-- `side_two` (#7490) with one opposed rotation instead of two. -/
theorem side_single (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ha : a' ≠ a)
    (H : First P p i j k a c A B) (hp2 : ∀ m, Fresh.Box 2 (p m)) (B1 : B κ) (A1 : A (κ - 3)) (μ : ZMod 6) :
    Keeps p j (decision P Fresh.field (F p i j ⟨p k, none⟩ 0 0) i ⟨μ, false⟩).2 := by
  intro z hd
  by_contra hz
  have g := H.geo
  have hp := all_inj g.trip
  have hb : ∀ m, Fresh.Box 6 (half (p i + p k) p j k m) := half_box hp2 ⟨i, k, rfl⟩
  have bk : Fresh.Box 10 (p i + p k - p k) := by rw [add_sub_cancel_right]; exact (g.box i).mono (by norm_num)
  have nz := toward_next hd
  rw [F_i] at nz
  have hf := out_free g nz hz
  have L1 := leaves_side hP hS two hc ha H hd hz
  have e := half_dec (P := P) (a := 0) (c := 0) g hb (S := ⟨p k, none⟩) (hp.ne g.ik.symm) (hp.ne g.jk.symm)
    (fun _ h => nomatch h) ((g.box k).mono (by norm_num)) bk i μ
  rw [Equiv.swap_apply_of_ne_of_ne g.ij g.ik, hd,
    show (halfTurn (p i + p k) j k).sh ⟨p k, none⟩ = ⟨half (p i + p k) p j k j, none⟩ by rw [half_j]; rfl] at e
  have L2 := leaves_side hP hS two hc ha (H.turned hb) (κ := μ + 3) (z := p i + p k - z) (by rw [e]; rfl)
    (by rw [half_k]; exact fun h => hz (sub_right_injective h))
  have vj : Function.update p j (p i) j = p i := Function.update_self ..
  have vk : Function.update p j (p i) k = p k := Function.update_of_ne g.jk.symm ..
  refine mirror_one (v := Function.update p j (p i)) hP hS g.ij g.ik g.jk L1 (by rw [vj, vk]; exact L2)
    (fun m hm => ⟨?_, rfl⟩) rfl (fun m hm => ?_) (by rw [vj, vk]; exact hp.ne g.ik) (by rw [vj]; exact hf i)
    (by rw [vk]; exact hf k) ?_ B1 A1
  · rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
    · exact absurd rfl hm
    · rw [Function.update_self, Function.update_of_ne g.jk, half_j]; abel
    · rw [Function.update_self, Function.update_of_ne g.jk.symm, half_i g]; abel
  · by_cases h : m = j
    · subst h; rw [Function.update_self]; exact (g.box _).mono (by norm_num)
    · rw [Function.update_of_ne h]; exact (g.box _).mono (by norm_num)
  · rw [vj, vk]
    intro key
    have hw := spot g (b := (9, 9)) (by simp [Fresh.Box]) fun m h => by
      have := g.box m; rw [h] at this; simp [Fresh.Box] at this
    exact no_midpoint (s := p) hp hw.connected g.ij.symm g.jk g.ik hz (sub_eq_iff_eq_add.1 key.symm).symm

/-- **The later push never has the colour 0**, not even in one far rotation. `zero_once` (#7490) needs two. -/
theorem zero_never (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ha : a' ≠ a)
    (H : First P p i j k a c A B) (hp2 : ∀ m, Fresh.Box 2 (p m)) (B1 : B κ) (A1 : A (κ - 3)) :
    pushColour P p i j k a' κ ≠ 0 := by
  intro b1
  have g := H.geo
  have hp := all_inj g.trip
  have K := side_single hP hS two hc ha H hp2 B1 A1
  obtain ⟨z, hd, hz⟩ := goes_one hP hS two hc ha H K B1 A1 b1
  have H1 := in_one H B1
  unfold leaving at hd
  have nz := toward_next hd
  rw [F_i] at nz
  have hf := out_free g nz hz
  have L1 := leaves_push hP hS two hc ha H1 K (b := 0) (fun x hx => by rw [hx]; exact b1) hd hz
  have hB6 : ∀ m, Fresh.Box 6 (half (p i + p j) p j k m) := half_box hp2 ⟨i, j, rfl⟩
  have H' := H1.turned hB6
  have bk : Fresh.Box 10 (p i + p j - p k) := by
    have := hB6 j; rw [half_j] at this; exact this.mono (by norm_num)
  have D := fun (S : Silbot.Shape) (hS : S.head = p k) (ht : ∀ v, S.tail = some v → Nb S.head v)
      (a c : Fin (P.extra + 1)) (m : Fin 3) (κ : ZMod 6) =>
    half_dec (P := P) (a := a) (c := c) g hB6 (S := S) (by rw [hS]; exact hp.ne g.ik.symm)
      (by rw [hS]; exact hp.ne g.jk.symm) ht (by rw [hS]; exact (g.box k).mono (by norm_num))
      (by rw [hS]; exact bk) m κ
  have es : (halfTurn (p i + p j) j k).sh ⟨p k, none⟩ = ⟨half (p i + p j) p j k j, none⟩ := by rw [half_j]; rfl
  have hb' : ∀ x, x - 3 = κ → (decision P Fresh.field (F (half (p i + p j) p j k) i k
      ⟨half (p i + p j) p j k j, none⟩ a' 0) j ⟨x, false⟩).1.getD 0 = 0 := by
    intro x hx
    have e := D ⟨p k, none⟩ rfl (fun _ h => nomatch h) a' 0 k (x - 3)
    rw [Equiv.swap_apply_right, sub_add_cancel, es] at e
    rw [e, hx]; exact b1
  have K2 : ∀ x : ZMod 6, Keeps (half (p i + p j) p j k) k (decision P Fresh.field (F (half (p i + p j) p j k) i k
      ⟨half (p i + p j) p j k j, none⟩ 0 0) i ⟨x, false⟩).2 := by
    intro x v hv
    have e := D ⟨p k, none⟩ rfl (fun _ h => nomatch h) 0 0 i (x - 3)
    rw [Equiv.swap_apply_of_ne_of_ne g.ij g.ik, sub_add_cancel, es] at e
    rw [e] at hv
    cases hq : (decision P Fresh.field (F p i j ⟨p k, none⟩ 0 0) i ⟨x - 3, false⟩).2 with
    | stay => rw [hq] at hv; exact nomatch hv
    | toward u =>
      rw [hq, K _ u hq] at hv; rw [half_k]; exact (Silbot.Decision.toward.inj hv).symm
  have e := D ⟨p k, some (p j)⟩ rfl (fun v h => by obtain rfl := Option.some.inj h; exact g.kj) a' 0 i 0
  rw [Equiv.swap_apply_of_ne_of_ne g.ij g.ik, hd,
    show (halfTurn (p i + p j) j k).sh ⟨p k, some (p j)⟩ =
      ⟨half (p i + p j) p j k j, some (half (p i + p j) p j k k)⟩ by rw [half_j, half_k]; rfl] at e
  have L2 := leaves_push hP hS two hc ha H' K2 hb' (κ := 0 + 3) (z := p i + p j - z) (by rw [e]; rfl)
    (by rw [half_k]; exact fun h => hz (sub_right_injective h))
  refine mirror_one (v := shifted p i j k) hP hS g.ij g.ik g.jk L1 (by rw [shifted_j g, shifted_k]; exact L2)
    (fun m hm => ⟨?_, by simp only [ite_self]⟩) (by simp only [ite_self])
    (shifted_box (fun m => (g.box m).mono (by norm_num)) g.ij g.ik g.jk)
    (by rw [shifted_j g, shifted_k]; exact hp.ne g.ij) (by rw [shifted_j g]; exact hf i)
    (by rw [shifted_k]; exact hf j) (by rw [shifted_j g, shifted_k, add_comm]; exact half_moves g.ji)
    (κ := κ) rfl A1
  rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
  · exact absurd rfl hm
  · rw [shifted_j g, shifted_k (p := half (p i + p m) p m k) (i := i) (j := k), half_k]; abel
  · rw [shifted_k, shifted_j H'.geo, half_i g]; abel

end Push

/-! ## The third particle after a push -/

section One
variable {P : Algo} {p : Fin 3 → Node} {R : Fin 3 → ZMod 6 → Prop} {C : Config (P.extra + 1)} {A : ZMod 6 → Prop}
  {i j k : Fin 3} {a c : Fin (P.extra + 1)} {x : Node}

/-- **At most one far rotation.** `C` is the configuration in which `j` is expanded toward `i` (in its rotations
`A`) and `i` changes nothing any more; `k` is the third particle. -/
structure AtMostOneFar (P : Algo) (p : Fin 3 → Node) (A : ZMod 6 → Prop) (C : Config (P.extra + 1)) (i j k : Fin 3) :
    Prop where
  /-- Two far rotations are equal; opposite or not, whatever the colours of the later pushes. -/
  one : ∀ ρ ρ', (Flies P p C i k ρ ∧ A (ρ - 3)) → (Flies P p C i k ρ' ∧ A (ρ' - 3)) → ρ = ρ'
  /-- In the one that is left the third particle does not push with colour 0, after both ends have changed theirs. -/
  colour : ∀ ρ, (Flies P p C i k ρ ∧ A (ρ - 3)) → ∀ a', a' ≠ C.colour i → ¬ Next P (twice C i k a') k (p j) 0 ρ

/-- **`AtMostOneFar` holds after every push** that the pushed end answers with a change of colour at most: any start,
any history `Chain`, either end. The hypotheses are those of `third_two` (#7490). -/
theorem third_one (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (h : Chain P p R C) (g : Geo p i j k) (hp2 : ∀ m, Fresh.Box 2 (p m)) (sj : C.shape j = ⟨p j, some (p i)⟩)
    (si : (C.shape i).tail = none) (sk : (C.shape k).tail = none)
    (Ri : ∀ ρ, R i ρ) (Rk : ∀ ρ, R k ρ) (hA : ∀ ρ, A ρ → R j ρ) (cj : C.colour j = 0)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ck : C.colour k = c)
    (hi : ∀ κ, mvS C i (decision P Fresh.field C i ⟨κ, false⟩).2 = C.shape i ∧
      (decision P Fresh.field C i ⟨κ, false⟩).1.getD (C.colour i) = a)
    (hs : Runs P (-1, 0) (1, 0) Every ![0, c, 0])
    (hx : Goes P (-1, 0) (1, 0) Every ![0, c, 0] 0 x) (x0 : x ≠ (0, 0)) :
    AtMostOneFar P p A (recoloured C i a) i j k := by
  have ea : (recoloured C i a).colour i = a := Function.update_self (β := fun _ => Fin (P.extra + 1)) ..
  have fst := fun (s : Finset (ZMod 6)) (hf : ∀ ρ ∈ s, Flies P p (recoloured C i a) i k ρ ∧ A (ρ - 3)) =>
    flies_first h g sj si sk Ri Rk hA cj ck hi hf
  have col : ∀ ρ, (Flies P p (recoloured C i a) i k ρ ∧ A (ρ - 3)) → ∀ a', a' ≠ a → pushColour P p i j k a' ρ ≠ 0 :=
    fun ρ hf a' ha => zero_never hP hS two hc ha
      (fst {ρ} fun x hx => by rw [Finset.mem_singleton.1 hx]; exact hf) hp2 (Finset.mem_singleton_self ρ) hf.2
  refine ⟨fun ρ ρ' f1 f2 => ?_, fun ρ hf a' ha hn => ?_⟩
  · by_contra hn
    obtain ⟨a', ha⟩ : ∃ a', a' ≠ a := by
      by_cases h : a = 0
      · exact ⟨c, by rw [h]; exact hc⟩
      · exact ⟨0, Ne.symm h⟩
    have H := fst {ρ, ρ'} fun x hx => by
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact f1
      · rw [Finset.mem_singleton.1 hx]; exact f2
    exact colour_once hP hS two hc ha H hp2 hn (by simp) (by simp) f1.2 f2.2 hs hx x0
      (two c 0 _ hc (col ρ f1 a' ha)) (two c 0 _ hc (col ρ' f2 a' ha))
  · rw [ea] at ha
    refine col ρ hf a' ha ?_
    have H1 : Chain P p R (recoloured C i a) := by
      have := h.act (m := i) (S := C.shape i) (c := a) si (h.inv i).2 fun ρ _ => hi ρ
      rw [Function.update_eq_self] at this
      exact this
    have e := as_F H1 g sj si sk ((Function.update_of_ne (β := fun _ => Fin (P.extra + 1)) g.ij.symm ..).trans cj)
    have := hn.2
    rw [e, twice_F g, G_k g] at this
    exact this

/-- **No two opposite rotations are far.** -/
theorem AtMostOneFar.opposite (T : AtMostOneFar P p A C i j k) {ρ : ZMod 6} (h : Flies P p C i k ρ ∧ A (ρ - 3)) :
    ¬ (Flies P p C i k (ρ + 3) ∧ A (ρ + 3 - 3)) := fun h' => by
  have := T.one _ _ h h'
  clear * - this
  revert ρ; decide

/-- **If the middle pushes in every rotation**, then in five of the six rotations at least the third particle does
not go far away at once. -/
theorem AtMostOneFar.near (T : AtMostOneFar P p (fun _ => True) C i j k) : ∃ ρ₀, ∀ ρ, ρ ≠ ρ₀ → ¬ Flies P p C i k ρ := by
  by_cases h : ∃ ρ, Flies P p C i k ρ
  · obtain ⟨ρ₀, h⟩ := h
    exact ⟨ρ₀, fun ρ hn hf => hn (T.one _ _ ⟨hf, trivial⟩ ⟨h, trivial⟩)⟩
  · exact ⟨0, fun ρ _ hf => h ⟨ρ, hf⟩⟩

end One

end TwoColourFarMixed

section Results
open TwoColourMarkedPush TwoColourBothMarked TwoColourBentOpen TwoColourSearching TwoColourSecondOpen
open TwoColourTwoPushes TwoColourThirdActs TwoColourThirdMoves TwoColourThirdEnters TwoColourThirdNear
open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourFixedTarget
open TwoColourThirdLong TwoColourFarOpposite TwoColourFarMixed
variable (P : Algo) (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
  {c : Fin (P.extra + 1)} {x r : Node} {f : ZMod 6}

include hP hS

/-- **Items (1) and (2), the end on `r` is the third particle: at most one far rotation**, for every `r`, every `x`
and both colours `a`. The hypotheses of `twoColourFarOpposite_origin`. -/
theorem twoColourFarMixed_origin (h2 : P.colours = 2) (h3 : Marks P (-1, 0) (1, 0) c) (hc : c ≠ 0)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x) (h0 : x ≠ (0, 0))
    (hr : Far r) (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {A : ZMod 6 → Prop} (hA : ∀ ρ, A ρ → Pushes P r ![c, c, 0] 2 1 0 ρ) {a : Fin (P.extra + 1)}
    (hi : ∀ ρ, mvS (shoved P r ![c, c, 0] 2 1 0) 1
        (decision P Fresh.field (shoved P r ![c, c, 0] 2 1 0) 1 ⟨ρ, false⟩).2 =
          (shoved P r ![c, c, 0] 2 1 0).shape 1 ∧
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 1 0) 1 ⟨ρ, false⟩).1.getD
        ((shoved P r ![c, c, 0] 2 1 0).colour 1) = a) :
    AtMostOneFar P (trio r (1, 0)) A (recoloured (shoved P r ![c, c, 0] 2 1 0) 1 a) 1 2 0 :=
  third_one hP hS (Chain.hist (hist_shoved (runs_both hm hm2) (i := 1) (j := 2) (by decide)
      (show Nb (1, 0) (0, 0) by decide) hA))
    ⟨far_trip hr, fun m => (far_box hr m).mono (by norm_num), by decide, by decide, by decide,
      show Nb (1, 0) (0, 0) by decide, (far_nb hr).symm, by
        change ¬ Nb (0, 0) r; rcases hr with rfl | rfl | rfl <;> decide⟩
    (far_box hr) rfl rfl rfl (but_ne (by decide)) (but_ne (by decide)) (fun _ hρ _ => hρ) rfl (other h2) hc rfl hi
    (runs_one Every h3) ⟨f, trivial, hx⟩ h0

/-- **Items (1) and (2), the end on the origin is the third particle.** The same with the two ends exchanged. -/
theorem twoColourFarMixed_far (h2 : P.colours = 2) (h3 : Marks P (-1, 0) (1, 0) c) (hc : c ≠ 0)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x) (h0 : x ≠ (0, 0))
    (hr : Far r) (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {A : ZMod 6 → Prop} (hA : ∀ ρ, A ρ → Pushes P r ![c, c, 0] 2 0 0 ρ) {a : Fin (P.extra + 1)}
    (hi : ∀ ρ, mvS (shoved P r ![c, c, 0] 2 0 0) 0
        (decision P Fresh.field (shoved P r ![c, c, 0] 2 0 0) 0 ⟨ρ, false⟩).2 =
          (shoved P r ![c, c, 0] 2 0 0).shape 0 ∧
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 0 0) 0 ⟨ρ, false⟩).1.getD
        ((shoved P r ![c, c, 0] 2 0 0).colour 0) = a) :
    AtMostOneFar P (trio r (1, 0)) A (recoloured (shoved P r ![c, c, 0] 2 0 0) 0 a) 0 2 1 :=
  third_one hP hS (Chain.hist (hist_shoved (runs_both hm hm2) (i := 0) (j := 2) (by decide) (far_nb hr) hA))
    ⟨far_trip hr, fun m => (far_box hr m).mono (by norm_num), by decide, by decide, by decide, far_nb hr,
      show Nb (0, 0) (1, 0) by decide, by
        change ¬ Nb r (0, 0); rcases hr with rfl | rfl | rfl <;> decide⟩
    (far_box hr) rfl rfl rfl (but_ne (by decide)) (but_ne (by decide)) (fun _ hρ _ => hρ) rfl (other h2) hc rfl hi
    (runs_one Every h3) ⟨f, trivial, hx⟩ h0

end Results

end MobilityMatters.Survey.BlackHoleSearchAmoebots
