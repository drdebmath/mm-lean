module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourTwoPushes

@[expose] public section

/-!
# Two-colour stayers and the exact goal: after a push, a pushed particle that only changes its colour

Hub task #7458 (continues #7451). Model: `ParticleModel.lean`, unchanged, with its declared restrictions
(three particles, no Δ start, "exact" means that every survivor names the black hole), rotations fixed for the
run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1, Theorem 4 (p. 6); the rule that an expanded particle
contracts into its target as soon as that is free is on pp. 3-4 (PDF pages). `OneSearches P`
(`TwoColourSearching.lean`) is not used here. *`P` solves* means: `P` solves the exact goal on every admitted
world. The start is `r, (0,0), (1,0)` with `Far r`: particle 0 on `r`, particle 1 (the end on the origin) on
`(0,0)`, the middle particle 2 on `(1,0)`.

Names of hypotheses. `hm`, `hm2`: the end on the origin, then the end on `r`, takes `c`, in every rotation.
`hB`: in the rotations of `B` the middle pushes an end and keeps colour 0; `hne`: `B` is not empty.
`hi`: in every rotation the pushed end does not move (it stays, or its expansion is not carried out) and then
has the colour `a`. `a` may be its old colour (no change at all); a colour that depends on the rotation is not covered.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| row `obligation_lb_DiLuna2026Proximity_exact_1` | - | NOT PROVED here: it needs `thm4` |
| not in the source: in any history `Chain`, if a pushed particle only changes its colour (one effect in all its rotations), then the third particle changes something next, in every rotation | `TwoColourAfterPushes.recolour_forces` | PROVED (CONDITIONAL: `P` solves; a history `Chain`; the pusher expanded toward the pushed particle; `hi`) |
| item (2), named action: the middle pushed the end on the origin with colour 0 and that end only changes its colour: then the end on `r` changes something, in every rotation | `twoColourAfterPushes_origin` | PROVED (CONDITIONAL: `P` solves; `Far r`; `hm`, `hm2`; `hB`, `hne`; `hi`) |
| item (2), named action: the same with the two ends exchanged | `twoColourAfterPushes_far` | PROVED (CONDITIONAL: as before) |
| item (2): exclusion of the push of the middle with colour 0 | - | NOT PROVED: the pushed end that only recolours is not excluded; the other end is forced to act. Informal, not proved here: `twoColourTwoPushes_middle` (#7451), which is about the configuration before the change of colour, suggests that it does not push the middle |
| item (1): the run after the end on `r` has entered `g x` | - | NOT PROVED (not attempted in Lean): it needs a history whose nodes change |
| item (3): the end on `r` enters a free node while the pusher is still expanded | - | NOT PROVED (not attempted) |
| item (4): `c` in one or two rotations only | - | NOT PROVED (not attempted) |

Any number of colours. **No survey row is proved here, and Theorem 4 is not refuted here.** If no rule solves
every admitted world, the theorems with "`P` solves" are vacuous; their content is that the rules outside
their conclusions fail.

## The argument

The pushed particle `i` changes only its colour. Afterwards it sees the same as before (a particle does not see
its own colour, `Chain.own`), so it decides the same and changes nothing any more; the pusher waits
(`Chain.waits`). If the third particle changed nothing either, nobody would ever change anything, and the first
particle would name two different holes (`Chain.no_stop`).

## Search

No new search was run: the statements here follow from the model alone. Import closure: 58 files (the 57 of
`TwoColourTwoPushes.lean` and this file; budget 66).
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace TwoColourAfterPushes

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourSearching
open TwoColourFixedTarget TwoColourBentOpen TwoColourSecondOpen TwoColourBothMarked TwoColourMarkedPush
open TwoColourTwoPushes

/-- **A pushed particle that only changes its colour forces the third particle to act.** Particle `j` is
expanded toward `i`; in all rotations of `i` its decision does not change its shape and leaves it the colour
`a`. Then, after this change of colour, the third particle `k` changes its shape or its colour in its rotation. -/
theorem recolour_forces {P : Algo} (hS : ∀ w : World, w.Admitted → Solves .exact P w) {p : Fin 3 → Node}
    {R : Fin 3 → ZMod 6 → Prop} {C : Config (P.extra + 1)} {i j k : Fin 3} (h : Chain P p R C)
    (ht : Trip (p 0) (p 1) (p 2)) (hb : ∀ m, Fresh.Box 2 (p m)) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (sj : C.shape j = ⟨p j, some (p i)⟩) (si : (C.shape i).tail = none) {a : Fin (P.extra + 1)}
    (hi : ∀ ρ, R i ρ → mvS C i (decision P Fresh.field C i ⟨ρ, false⟩).2 = C.shape i ∧
      (decision P Fresh.field C i ⟨ρ, false⟩).1.getD (C.colour i) = a)
    {ρs : Fin 3 → ZMod 6} (hρ : ∀ m, R m (ρs m)) :
    Alters P ⟨C.shape, Function.update C.colour i a, C.alive⟩ k (ρs k) := by
  have hp := all_inj ht
  have h2 := h.act (m := i) (S := C.shape i) (c := a) si (h.inv i).2 hi
  rw [Function.update_eq_self] at h2
  by_contra hk
  refine h2.no_stop hS ht hb hρ fun m => ?_
  rcases three hij hik hjk m with rfl | rfl | rfl
  · unfold Alters
    rw [h.own hp (fun m => (hb m).mono (by norm_num)), not_or, not_not, not_not]
    obtain ⟨e1, e2⟩ := hi _ (hρ m)
    refine ⟨e1, ?_⟩
    simp only [Function.update_self]
    cases hd : (decision P Fresh.field C m ⟨ρs m, false⟩).1 with
    | none => rfl
    | some b => rw [hd] at e2; exact e2
  · exact h2.waits (n := i) sj _
  · exact hk

end TwoColourAfterPushes

section Results
open TwoColourMarkedPush TwoColourBothMarked TwoColourBentOpen TwoColourSearching TwoColourSecondOpen
open TwoColourTwoPushes TwoColourAfterPushes
open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourFixedTarget
variable (P : Algo) (hS : ∀ w : World, w.Admitted → Solves .exact P w) {c : Fin (P.extra + 1)} {r : Node}

include hS

/-- **Item (2), a named action: the end on the origin, pushed by the middle with colour 0, only changes its
colour.** Both ends have taken `c`; in the rotations of `B` the middle pushes the end on the origin and keeps
colour 0. If that end, in every rotation, does not move and then has the colour `a`, the end on `r` changes its
shape or its colour next, in every rotation. Any number of colours. -/
theorem twoColourAfterPushes_origin (hr : Far r) (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {B : ZMod 6 → Prop} (hB : ∀ ρ, B ρ → Pushes P r ![c, c, 0] 2 1 0 ρ) (hne : ∃ ρ, B ρ)
    {a : Fin (P.extra + 1)}
    (hi : ∀ ρ, mvS (shoved P r ![c, c, 0] 2 1 0) 1
        (decision P Fresh.field (shoved P r ![c, c, 0] 2 1 0) 1 ⟨ρ, false⟩).2 =
          (shoved P r ![c, c, 0] 2 1 0).shape 1 ∧
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 1 0) 1 ⟨ρ, false⟩).1.getD
        ((shoved P r ![c, c, 0] 2 1 0).colour 1) = a) (ρ : ZMod 6) :
    Alters P ⟨(shoved P r ![c, c, 0] 2 1 0).shape, Function.update (shoved P r ![c, c, 0] 2 1 0).colour 1 a,
      (shoved P r ![c, c, 0] 2 1 0).alive⟩ 0 ρ := by
  obtain ⟨ρ2, hρ2⟩ := hne
  have H := Chain.hist (hist_shoved (runs_both hm hm2) (i := 1) (j := 2) (by decide)
    (show Nb (1, 0) (0, 0) by decide) hB)
  exact recolour_forces hS H (far_trip hr) (far_box hr) (i := 1) (j := 2) (k := 0) (by decide) (by decide)
    (by decide) rfl rfl (fun κ _ => hi κ) (ρs := ![ρ, ρ, ρ2]) fun m => by
      by_cases e : m = 2
      · subst e; exact fun _ => hρ2
      · exact but_ne e _

/-- **Item (2), a named action: the end on `r`, pushed by the middle with colour 0, only changes its colour.**
Then the end on the origin changes its shape or its colour next, in every rotation. Any number of colours. -/
theorem twoColourAfterPushes_far (hr : Far r) (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {B : ZMod 6 → Prop} (hB : ∀ ρ, B ρ → Pushes P r ![c, c, 0] 2 0 0 ρ) (hne : ∃ ρ, B ρ)
    {a : Fin (P.extra + 1)}
    (hi : ∀ ρ, mvS (shoved P r ![c, c, 0] 2 0 0) 0
        (decision P Fresh.field (shoved P r ![c, c, 0] 2 0 0) 0 ⟨ρ, false⟩).2 =
          (shoved P r ![c, c, 0] 2 0 0).shape 0 ∧
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 0 0) 0 ⟨ρ, false⟩).1.getD
        ((shoved P r ![c, c, 0] 2 0 0).colour 0) = a) (ρ : ZMod 6) :
    Alters P ⟨(shoved P r ![c, c, 0] 2 0 0).shape, Function.update (shoved P r ![c, c, 0] 2 0 0).colour 0 a,
      (shoved P r ![c, c, 0] 2 0 0).alive⟩ 1 ρ := by
  obtain ⟨ρ2, hρ2⟩ := hne
  have H := Chain.hist (hist_shoved (runs_both hm hm2) (i := 0) (j := 2) (by decide) (far_nb hr) hB)
  exact recolour_forces hS H (far_trip hr) (far_box hr) (i := 0) (j := 2) (k := 1) (by decide) (by decide)
    (by decide) rfl rfl (fun κ _ => hi κ) (ρs := ![ρ, ρ, ρ2]) fun m => by
      by_cases e : m = 2
      · subst e; exact fun _ => hρ2
      · exact but_ne e _

end Results

end MobilityMatters.Survey.BlackHoleSearchAmoebots
