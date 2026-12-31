module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourTurnBack

@[expose] public section

/-!
# Two colours and the exact goal: the back end that stays in place after the push of the middle particle

Hub task #7457 (continues #7450). Model: `ParticleModel.lean`, unchanged, with its declared restrictions (three
particles, no Δ start, "exact" means that every survivor names the black hole), rotations fixed for the run. Source:
[DiLuna2026Proximity], arXiv 2611.12170v1, Theorem 4 (p. 6); pages are PDF pages. Terms of `TwoColourTurnPush.lean` and
`TwoColourTurnBack.lean`: after its first look the middle particle (frame `τ`, colour `m`) is expanded toward the front
end (frame `φ`, on `dirVec d`); the back end (frame `β`) is contracted on `-dirVec d`; `Stuck`: some run leads there and
nobody has left the start nodes. The back end does not see its own colour (`backSees` takes it to be `0`), so a back end
that recolours in place sees the same view again as long as the others keep theirs.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for walkers | `twoColourExact_left_walk` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source: both ends stay on their start nodes for every pair of colours in a set closed under their turns | `twoColourTurnInPlace_closed` | PROVED (CONDITIONAL: solver, any number of colours, `P` need not be a walker; `Stuck P d β τ φ none c0 m c2`; `S c0 c2`; `back`: if `S a e`, the back end stays (with or without a new colour) on seeing the front end with colour `e`, and `S` holds after it; `front`: if `S a e`, the front end does not go to a free node on seeing the back end with colour `a`, and `S` holds after it) |
| not in the source: the same for all pairs of colours | `twoColourTurnInPlace_still` | PROVED (CONDITIONAL: solver; `Stuck ... none c0 m c2`; the back end stays for every colour of the front end; the front end does not go to a free node for any colour of the back end) |
| not in the source: item (1) of the task for the back end that stays (recolouring or not) whatever the colour of the front end: with `m = 0` the front end, on seeing the back end with colour `u`, goes to a free node, in every frame | `twoColourTurnInPlace_zero` | PROVED (CONDITIONAL: solver; `P.colours = 2`; `Split P d τ u 0`; `u ≠ 0`; `hb`: in the frame `β`, `(backSees P d β 0 c).2 = .stay` for both colours `c`) |
| item (1), the decisions that are left: the back end that recolours in place on seeing the start colour but leaves on seeing `u`; or the front end leaves on seeing `u` (the search of #7450 found 33 of 36 such cases contradictory) | - | NOT PROVED and not refuted |
| item (2), the excepted frame of `Hops` | - | NOT PROVED and not refuted; not treated here |
| item (3), the answer of the back end to `u` after a hop out of sight | - | NOT PROVED and not refuted; not treated here |
| item (4), `m = u` | - | `twoColourTurnInPlace_closed` and `_still` hold for every `m`; the analogue of `_zero` is NOT PROVED |

**No survey row is proved here**: `obligation_lb_DiLuna2026Proximity_exact_1` needs `thm4`. No walker that solves
every admitted world is known; if there is none, the theorems with this hypothesis are vacuous, as Theorem 4 would have
it.

## The argument

While both ends stay on their start nodes, the middle particle cannot complete its push (`mid_still`), so the
configuration stays `stuck d none a m e` for some colours `a`, `e`. The invariant "the configuration is `stuck d none a m e`
with `S a e`" is kept by the turns `six` and keeps everybody alive in `Box 1`; `twoColourTurnBack_never` refutes it. For
`m = 0`, `Split.kept` says that the front end does not leave on seeing the start colour, so it must leave on seeing `u`.

## The search

No new search was run (the brief forbids repeating h1 to h3, and the cores of ownscratch/lane7/7450 are not readable
through the hub).

Import closure: 57 files (budget 66): the closure of `TwoColourTurnBack` (56) and this file.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourPush
open TwoColourFollow TwoColourTurnAbout TwoColourTurnFrames TwoColourTurnHome TwoColourTurnHop TwoColourTurnPush
open TwoColourTurnBack

namespace TwoColourTurnInPlace

variable {P : Algo} {d β τ φ : ZMod 6} {a m e : Fin (P.extra + 1)}

/-- A turn of the back end that stays. -/
theorem back_turn (hb : (backSees P d β m e).2 = .stay) :
    turnC P (wide 0) (trio β τ φ) (stuck d none a m e) (some 0) =
      stuck d none ((backSees P d β m e).1.getD a) m e := by
  simp only [turnC]
  rw [back_eq, back_mv (t := none) hb]
  simp only [stuck, Config.mk.injEq, and_true]
  refine ⟨?_, ?_⟩ <;> funext j <;> obtain rfl | rfl | rfl := TwoColourTurn.three j <;> rfl

/-- A turn of the front end that does not go to a free node. -/
theorem front_turn (hf : ∀ y, (frontSees P d φ none a m).2 = .toward y → y = 0) :
    turnC P (wide 0) (trio β τ φ) (stuck d none a m e) (some 2) =
      stuck d none a m ((frontSees P d φ none a m).1.getD e) := by
  simp only [turnC]
  rw [front_eq, front_mv hf]
  simp only [stuck, Config.mk.injEq, and_true]
  refine ⟨?_, ?_⟩ <;> funext j <;> obtain rfl | rfl | rfl := TwoColourTurn.three j <;> rfl

/-- A turn of the middle particle changes nothing. -/
theorem mid_turn :
    turnC P (wide 0) (trio β τ φ) (stuck d none a m e) (some 1) = stuck d none a m e := by
  obtain ⟨m1, m2⟩ := mid_still (P := P) (d := d) (t := none) (c0 := a) (m := m) (c2 := e) (trio β τ φ 1)
  simp only [turnC, m1, m2, Function.update_eq_self]

end TwoColourTurnInPlace

open TwoColourTurnInPlace

/-- **Both ends stay at home.** Let `P` solve every admitted world, with any number of colours; it need not be a walker.
After the push of the middle particle, let `S` be a set of pairs (colour of the back end, colour of the front end) that
holds now and is kept by the turns of the ends, in each of which the back end stays and the front end does not go to a
free node. This is impossible: nobody would ever leave. -/
theorem twoColourTurnInPlace_closed (P : Algo) (hS : ∀ w : World, w.Admitted → Solves .exact P w) {d β τ φ : ZMod 6}
    {c0 m c2 : Fin (P.extra + 1)} (h : Stuck P d β τ φ none c0 m c2) {S : Fin (P.extra + 1) → Fin (P.extra + 1) → Prop}
    (h0 : S c0 c2)
    (back : ∀ a e, S a e → (backSees P d β m e).2 = .stay ∧ S ((backSees P d β m e).1.getD a) e)
    (front : ∀ a e, S a e → (∀ y, (frontSees P d φ none a m).2 = .toward y → y = 0) ∧
      S a ((frontSees P d φ none a m).1.getD e)) : False := by
  have ne : ∀ b, b = ((0, 5) : Node) ∨ b = (1, 5) → ∀ x, Fresh.Box 4 x → x ≠ b := by
    rintro b hb x hx rfl
    rcases hb with rfl | rfl <;> norm_num [Fresh.Box] at hx
  refine twoColourTurnBack_never P hS (Inv := fun _ C => ∃ a e, S a e ∧ C = stuck d none a m e)
    ⟨c0, c2, h0, rfl⟩ (fun b hb => h b (by rcases hb with rfl | rfl <;> norm_num [Fresh.Box])
      fun i => ne b hb _ ((line_box d i).mono (by norm_num))) ?_ ?_
  · rintro n C ⟨a, e, -, rfl⟩
    refine ⟨fun i => by obtain rfl | rfl | rfl := TwoColourTurn.three i <;> rfl, fun i => ?_⟩
    have hb := (line_box d i).mono (show 1 ≤ 4 by norm_num)
    obtain rfl | rfl | rfl := TwoColourTurn.three i <;> exact hb
  · rintro n C ⟨a, e, hs, rfl⟩
    obtain h6 | h6 | h6 := TwoColourTurn.three (six n) <;> rw [h6]
    · exact ⟨_, e, (back a e hs).2, back_turn (back a e hs).1⟩
    · exact ⟨a, e, hs, mid_turn⟩
    · exact ⟨a, _, (front a e hs).2, front_turn (front a e hs).1⟩

/-- **Both ends stay at home, for all colours.** If the back end stays whatever the colour of the front end, and the
front end does not go to a free node whatever the colour of the back end, `P` does not solve every admitted world. -/
theorem twoColourTurnInPlace_still (P : Algo) (hS : ∀ w : World, w.Admitted → Solves .exact P w) {d β τ φ : ZMod 6}
    {c0 m c2 : Fin (P.extra + 1)} (h : Stuck P d β τ φ none c0 m c2) (hb : ∀ c, (backSees P d β m c).2 = .stay)
    (hf : ∀ c y, (frontSees P d φ none c m).2 = .toward y → y = 0) : False :=
  twoColourTurnInPlace_closed P hS h (S := fun _ _ => True) trivial (fun _ e _ => ⟨hb e, trivial⟩)
    fun a _ _ => ⟨hf a, trivial⟩

/-- **Item (1) for the back end that stays in place.** Let `P` be a two-colour algorithm that solves every admitted
world, and let the middle particle keep the start colour after its push (`Split P d τ u 0`). If the back end, in the
frame `β`, stays on its start node (recolouring or not) whatever the colour of the front end, then in every frame `φ` the
front end, on seeing the back end with colour `u`, goes to a free node. -/
theorem twoColourTurnInPlace_zero (P : Algo) (h2 : P.colours = 2) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {d τ : ZMod 6} {u : Fin (P.extra + 1)} (sp : Split P d τ u 0) (hu : u ≠ 0) {β : ZMod 6}
    (hb : ∀ c, (backSees P d β 0 c).2 = .stay) (φ : ZMod 6) :
    ∃ y, y ≠ 0 ∧ (frontSees P d φ none u 0).2 = .toward y := by
  by_contra hn
  refine twoColourTurnInPlace_still P hS (Stuck.start sp.push.1 sp.push.2 β φ) hb fun c y hy => ?_
  by_cases c0 : c = 0
  · subst c0
    exact (sp.kept hu).1 φ y hy
  · obtain rfl := two_colours h2 c0 hu
    by_contra y0
    exact hn ⟨y, y0, hy⟩

end MobilityMatters.Survey.BlackHoleSearchAmoebots
