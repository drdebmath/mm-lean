module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourTwoPushes

@[expose] public section

/-!
# Two-colour stayers and the exact goal: the third particle does not push the middle

Hub task #7463 (continues #7458 and #7451). Model: `ParticleModel.lean`, unchanged, with its declared restrictions
(three particles, no Δ start, "exact" means that every survivor names the black hole), rotations fixed for the
run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1, Theorem 4 (p. 6); the rule that an expanded particle
contracts into its target as soon as that is free is on pp. 3-4 (PDF pages). *`P` solves* means: `P` solves the
exact goal on every admitted world. The start is `r, (0,0), (1,0)` with `Far r`: particle 0 (the end on `r`),
particle 1 (the end on the origin) on `(0,0)`, the middle particle 2 on `(1,0)`.

Names of hypotheses (as in `twoColourTwoPushes_middle`, #7451, and `twoColourAfterPushes_origin`, #7458).
`hP`: `OneSearches P`. `h3`, `hx`, `h0`: the straight start `(-1,0), (0,0), (1,0)` is opened by the middle with
colour `c` and the end on `(-1,0)` enters the free node `x ≠ (0,0)` in rotation `f`. `hc`: `c ≠ 0`. `hm`, `hm2`:
the end on the origin, then the end on `r`, takes `c`, in every rotation. `hA`: in the rotations `A` the middle
pushes an end and keeps colour 0. `hi`: in every rotation that pushed end does not move and then has the colour
`a` (any colour; `a` may be its old colour). `hb`: the colour `b` of the other end after its push is 0 or `c`.
`hM`: three rotations of `B` (the other end) are opposite to rotations of `A`.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| row `obligation_lb_DiLuna2026Proximity_exact_1` | - | NOT PROVED here: it needs `thm4` |
| item (1), the action "push": the middle pushed the end on the origin with colour 0, that end only changed its colour to `a`; then the end on `r` does not push the middle (colour 0 or `c` afterwards, rotations `B`) | `twoColourThirdActs_origin` | PROVED (CONDITIONAL: `P` solves; `hP`; `h3`, `hx`, `h0`, `hc`; `Far r`; `hm`, `hm2`; `hA`; `hi`; `hb`; `hM`) |
| item (1), the action "push", ends exchanged: the middle pushed the end on `r`, that end only recoloured; the end on the origin does not push the middle | `twoColourThirdActs_far` | PROVED (CONDITIONAL: as before) |
| item (1), the actions "recolour" and "enter a free node" of the third particle | - | NOT PROVED (open) |
| items (2), (3), (4) | - | NOT PROVED (not attempted) |

Any number of colours for the two theorems (the colours after the pushes lie in `{0, c}`; with two colours that
is every colour). **No survey row is proved here, and Theorem 4 is not refuted here.** If no rule solves every
admitted world, the theorems are vacuous; their content is that the rules outside their conclusions fail.

## The argument

The history (push of the middle, change of colour of the pushed end, push of the middle by the other end) is a
`Chain` (#7451). In it the other end pushes the middle and the middle pushes the end that changed its colour:
two pushes in a row. `chain_back` / `chain_front` (#7451, any history `Chain`) then force the middle to have colour
`c`; but it kept colour 0, and `c ≠ 0`. This carries `twoColourTwoPushes_middle` over to the configuration after
the change of colour.

## Search

No search was run in this task (the statements follow from the model and #7451 alone). Import closure: 58 files
(the 57 of `TwoColourTwoPushes.lean` and this file; budget 68).
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace TwoColourThirdActs

/-- The configuration `C` after particle `i` has changed only its colour, to `a`. -/
def recoloured {c : ℕ} (C : Config c) (i : Fin 3) (a : Fin c) : Config c :=
  ⟨C.shape, Function.update C.colour i a, C.alive⟩

end TwoColourThirdActs

section Results
open TwoColourMarkedPush TwoColourBothMarked TwoColourBentOpen TwoColourSearching TwoColourSecondOpen
open TwoColourTwoPushes TwoColourThirdActs
open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourFixedTarget
variable (P : Algo) (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
  {c : Fin (P.extra + 1)} {x r : Node} {f : ZMod 6}

include hP hS

/-- **Item (1), the action "push" is excluded: the end on `r` does not push the middle.** The middle pushed the
end on the origin and kept colour 0 (rotations `A`); that end only changed its colour, to `a`, in every rotation.
Then the end on `r` does not push the middle with colour 0 or `c` in three rotations opposite to rotations of
`A`. Any number of colours. -/
theorem twoColourThirdActs_origin (h3 : Marks P (-1, 0) (1, 0) c) (hc : c ≠ 0)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x) (h0 : x ≠ (0, 0))
    (hr : Far r) (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {A B : ZMod 6 → Prop} (hA : ∀ ρ, A ρ → Pushes P r ![c, c, 0] 2 1 0 ρ) {a b : Fin (P.extra + 1)}
    (hi : ∀ ρ, mvS (shoved P r ![c, c, 0] 2 1 0) 1
        (decision P Fresh.field (shoved P r ![c, c, 0] 2 1 0) 1 ⟨ρ, false⟩).2 =
          (shoved P r ![c, c, 0] 2 1 0).shape 1 ∧
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 1 0) 1 ⟨ρ, false⟩).1.getD
        ((shoved P r ![c, c, 0] 2 1 0).colour 1) = a)
    (hb : b = 0 ∨ b = c) (hM : Many fun ρ => B ρ ∧ A (ρ - 3)) :
    ¬ ∀ ρ, B ρ → Next P (recoloured (shoved P r ![c, c, 0] 2 1 0) 1 a) 0 (1, 0) b ρ := by
  intro hB
  let R' : Fin 3 → ZMod 6 → Prop := fun m ρ => (m = 2 → A ρ) ∧ (m = 0 → B ρ)
  have H0 : Hist P (trio r (1, 0)) R' (shoved P r ![c, c, 0] 2 1 0) :=
    (hist_shoved (runs_both hm hm2) (i := 1) (j := 2) (by decide) (show Nb (1, 0) (0, 0) by decide)
      hA).mono fun m ρ hρ => hρ.1
  have H1 : Chain P (trio r (1, 0)) R' (recoloured (shoved P r ![c, c, 0] 2 1 0) 1 a) := by
    have := (Chain.hist H0).act (m := 1) (S := (shoved P r ![c, c, 0] 2 1 0).shape 1) (c := a) rfl
      ((Chain.hist H0).inv 1).2 fun ρ _ => hi ρ
    rw [Function.update_eq_self] at this
    exact this
  have hu : ¬ Used (recoloured (shoved P r ![c, c, 0] 2 1 0) 1 a) r (1, 0) := by
    rintro ⟨m, -, hm⟩
    rcases hr with rfl | rfl | rfl <;> fin_cases m <;>
      simp [recoloured, shoved, trio] at hm
  have H2 := H1.act (m := 0) (S := ⟨r, some (1, 0)⟩) (c := b) rfl
    ⟨rfl, fun v hv => by
      obtain rfl := Option.some.inj hv
      exact ⟨(far_nb hr).symm, 2, by decide, rfl⟩⟩ fun ρ hρ => by
      obtain ⟨e1, e2⟩ := hB ρ (hρ.2 rfl)
      refine ⟨?_, e2⟩
      rw [e1]
      unfold mvS
      exact ite_eq_left ⟨(far_nb hr).symm, hu⟩
  exact hc (chain_back hP hS (runs_one Every h3) ⟨f, trivial, hx⟩ h0 hr H2 rfl rfl rfl
    (but_swap' (by decide) hM) ⟨1, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩ hb
    (Or.inl rfl)).2.1.symm

/-- **Item (1), the action "push" is excluded, ends exchanged.** The middle pushed the end on `r` and kept colour
0 (rotations `A`); that end only changed its colour, to `a`, in every rotation. Then the end on the origin does
not push the middle with colour 0 or `c` in three rotations opposite to rotations of `A`. Any number of colours. -/
theorem twoColourThirdActs_far (h3 : Marks P (-1, 0) (1, 0) c) (hc : c ≠ 0)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x) (h0 : x ≠ (0, 0))
    (hr : Far r) (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {A B : ZMod 6 → Prop} (hA : ∀ ρ, A ρ → Pushes P r ![c, c, 0] 2 0 0 ρ) {a b : Fin (P.extra + 1)}
    (hi : ∀ ρ, mvS (shoved P r ![c, c, 0] 2 0 0) 0
        (decision P Fresh.field (shoved P r ![c, c, 0] 2 0 0) 0 ⟨ρ, false⟩).2 =
          (shoved P r ![c, c, 0] 2 0 0).shape 0 ∧
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 0 0) 0 ⟨ρ, false⟩).1.getD
        ((shoved P r ![c, c, 0] 2 0 0).colour 0) = a)
    (hb : b = 0 ∨ b = c) (hM : Many fun ρ => B ρ ∧ A (ρ - 3)) :
    ¬ ∀ ρ, B ρ → Next P (recoloured (shoved P r ![c, c, 0] 2 0 0) 0 a) 1 (1, 0) b ρ := by
  intro hB
  let R' : Fin 3 → ZMod 6 → Prop := fun m ρ => (m = 2 → A ρ) ∧ (m = 1 → B ρ)
  have H0 : Hist P (trio r (1, 0)) R' (shoved P r ![c, c, 0] 2 0 0) :=
    (hist_shoved (runs_both hm hm2) (i := 0) (j := 2) (by decide) (far_nb hr) hA).mono fun m ρ hρ => hρ.1
  have H1 : Chain P (trio r (1, 0)) R' (recoloured (shoved P r ![c, c, 0] 2 0 0) 0 a) := by
    have := (Chain.hist H0).act (m := 0) (S := (shoved P r ![c, c, 0] 2 0 0).shape 0) (c := a) rfl
      ((Chain.hist H0).inv 0).2 fun ρ _ => hi ρ
    rw [Function.update_eq_self] at this
    exact this
  have hu : ¬ Used (recoloured (shoved P r ![c, c, 0] 2 0 0) 0 a) (0, 0) (1, 0) := by
    rintro ⟨m, -, hm⟩
    rcases hr with rfl | rfl | rfl <;> fin_cases m <;>
      simp [recoloured, shoved, trio] at hm
  have H2 := H1.act (m := 1) (S := ⟨(0, 0), some (1, 0)⟩) (c := b) rfl
    ⟨rfl, fun v hv => by
      obtain rfl := Option.some.inj hv
      exact ⟨show Nb (0, 0) (1, 0) by decide, 2, by decide, rfl⟩⟩ fun ρ hρ => by
      obtain ⟨e1, e2⟩ := hB ρ (hρ.2 rfl)
      refine ⟨?_, e2⟩
      rw [e1]
      unfold mvS
      exact ite_eq_left ⟨show Nb (0, 0) (1, 0) by decide, hu⟩
  exact hc (chain_front hP hS (runs_one Every h3) ⟨f, trivial, hx⟩ h0 hr H2 rfl rfl rfl
    (but_swap' (by decide) hM) ⟨0, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩ hb
    (Or.inl rfl)).2.1.symm

end Results

end MobilityMatters.Survey.BlackHoleSearchAmoebots
