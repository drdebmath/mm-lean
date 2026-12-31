module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourThirdNear

@[expose] public section

/-!
# Two-colour stayers and the exact goal: which three rotations are left for a third particle that goes far away

Hub task #7486 (continues #7480, #7474 and #7468). Model: `ParticleModel.lean`, unchanged, with its declared
restrictions (three particles, no Δ start, "exact" means that every survivor names the black hole), rotations
fixed for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1, Theorem 4 (p. 6); the rule that an expanded
particle contracts into its target as soon as that is free is on pp. 3-4 (PDF pages). *`P` solves* means: `P`
solves the exact goal on every admitted world. The start is `r, (0,0), (1,0)` with `Far r`: particle 0 (the end on
`r`), particle 1 (the end on the origin), the middle particle 2 on `(1,0)`.

Names of hypotheses (as in `TwoColourThirdNear.lean`). `hP`: `OneSearches P`. `h2`: two colours. `h3`, `hx`, `h0`:
the straight start `(-1,0), (0,0), (1,0)` is opened by the middle with colour `c`, and the end on `(-1,0)` enters the
free node `x ≠ (0,0)` in rotation `f`. `hc`: `c ≠ 0`. `hm`, `hm2`: the end on the origin, then the end on `r`, takes
`c`, in every rotation. `hA`: in the rotations `A` the middle pushes an end and keeps colour 0. `hi`: in every
rotation that pushed end does not move and then has the colour `a`. The third particle is the other end. A rotation
`ρ` of the third particle is *opposed* if `ρ - 3` is in `A`. *Far*: free, and more than two hops from the pushed end.
A *far rotation* is an opposed rotation in which the third particle enters a far node at once.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| row `obligation_lb_DiLuna2026Proximity_exact_1` | - | NOT PROVED here: it needs `thm4` |
| item (3), part: `r = (2,0)` and `x = (-2,1), (-2,0)` or `(-1,-1)`: at most two far rotations, the end on `r` is the third particle, both colours `a` | `twoColourThirdLong_origin_straight` | PROVED (CONDITIONAL: `P` solves; `hP`; `h2`; `h3`, `hx`, `hc`; `hm`, `hm2`; `hi`) |
| the same, the end on the origin is the third particle | `twoColourThirdLong_far_straight` | PROVED (CONDITIONAL: as before) |
| item (3), part, every `r`: three far rotations are `κ, κ+1, κ+3` if `x = (-2,1)`, and `κ, κ+2, κ+3` if `x = (-1,-1)`; never `κ, κ+2, κ+4`, for any `x`: `Long` | `twoColourThirdLong_origin`, `twoColourThirdLong_far` | PROVED (CONDITIONAL: `P` solves; `hP`; `h2`; `h3`, `hx`, `h0`, `hc`; `Far r`; `hm`, `hm2`; `hA`; `hi`) |
| the same for any start and history, either end | `TwoColourThirdLong.third_long` | PROVED (CONDITIONAL: `P` solves; `hP`; two colours; `Chain`, `Geo`; the first steps of the straight start) |
| `A` without two opposite rotations: three far rotations are successive, and there are at most two if `x` is not next to the origin | `TwoColourThirdLong.Long.successive`, `TwoColourThirdLong.Long.two` | PROVED (CONDITIONAL: `Long`) |
| not in the source: on the straight row the middle does not push the same end in two opposite rotations | `TwoColourThirdLong.straight_push` | PROVED (CONDITIONAL: the ends have the same colour) |
| item (3), rest: one or two far rotations; three in the cases left by `Long` | - | NOT PROVED; no rule is given either, see below |
| items (1), (2): `y` at two hops of the pushed end | - | NOT EXCLUDED: searched only, see below |
| item (4) | - | NOT PROVED (not attempted) |

`Wide` (#7480) allows three far rotations of any kind unless `x = (-2,0)`. New here is which ones are left, and that
none are left for the straight row with `x` not next to the origin. **No survey row is proved here, and Theorem 4 is
not refuted here.** If no rule solves every admitted world, the theorems are vacuous; their content is that the
rules outside their conclusions fail.

## The argument

1. *One vector (`first_long`).* By `values` (#7480) the lone rear survivor names, in each far rotation `κ`, one of
   the four displacements `spots`. `first_wide` used only that these have equal length. But they are one vector,
   turned by the difference of the rotations (`disp_turn`). Of the four kinds of three rotations (`triples`), the
   evenly spread one never fits in `spots` (`spots_spread`); if `x` is not next to the origin, successive rotations
   do not fit either (`spots_next`), and of the two other kinds `x` allows at most one (`spots_right`, `spots_left`).
2. *The straight row (`straight_push`).* Both kinds that are left hold two opposite rotations `κ, κ + 3`, so the
   middle would push the same end in two opposite rotations. On the straight row the half-turn about the middle
   exchanges the two ends, which have the same colour, so in the opposite rotation the middle pushes the other end.

## Search

Programs in `ownscratch/lane6/7486/`, about 29 CPU-minutes in all; a rule that passes meets only the constraints
given to it, a limit decides nothing, and nothing in the proofs rests on the search.
* *Items (1), (2)* (`a.cpp`: the program of #7480 with activities and restarts; rules that decide alike in all
  rotations, `y` entered at once). The six cases of #7480 with three new nodes that had reached the limit all pass.
  Up to four new nodes, `y` within two hops, all `x`: 317 of 320 cases pass; 3 reach a limit of 8 s (all with `y` at
  two hops, `x = (-1,-1)`, `a = 1`). Up to five new nodes, limit 0.5 s: 253 of 320 pass, 67 reach the limit. No case
  is contradictory. All 280 cases with a far `y` are contradictory, as they should be. The longer history contains
  every event after the entry into `y`, so one more forced event alone excludes none of the cases that pass.
* *Item (3)* (`d.cpp`, `e.cpp`, `e6.cpp`: decisions may depend on the rotation, a lone particle names one fixed
  displacement of its own frame; samples only). With one far rotation some rules pass with one or two new nodes when
  3 to 12 combinations of rotations are checked; with all 432 combinations of both starts the seven rules tried did
  not finish (six at 17 s, one ran out of table slots). So one far rotation is neither excluded nor shown to be possible.
  With two far rotations no rule was found, but nearly all cases reach the limit; some with two opposite far
  rotations are contradictory after the forced decisions alone, because the row forms again and the rule repeats itself.
Import closure: 62 files (budget 76), by `scripts/check_closure.py`.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace TwoColourThirdLong

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourSearching
open TwoColourFixedTarget TwoColourBentOpen TwoColourSecondOpen TwoColourBothMarked TwoColourMarkedPush
open TwoColourTwoPushes TwoColourThirdActs TwoColourThirdMoves TwoColourThirdEnters TwoColourThirdNear

/-! ## One vector, turned -/

/-- A displacement, turned by 60 degrees. -/
def turn (v : Node) : Node := (-v.2, v.1 + v.2)

theorem disp_turn (κ : ZMod 6) (l : List (ZMod 6)) :
    Fresh.disp (κ + 1) l = turn (Fresh.disp κ l) ∧ Fresh.disp (κ + 2) l = turn (turn (Fresh.disp κ l)) ∧
      Fresh.disp (κ + 3) l = turn (turn (turn (Fresh.disp κ l))) ∧
      Fresh.disp (κ + 4) l = turn (turn (turn (turn (Fresh.disp κ l)))) := by
  have h : ∀ κ, Fresh.disp (κ + 1) l = turn (Fresh.disp κ l) := fun κ => disp_succ κ l
  have e2 : κ + 2 = κ + 1 + 1 := by ring
  have e3 : κ + 3 = κ + 1 + 1 + 1 := by ring
  have e4 : κ + 4 = κ + 1 + 1 + 1 + 1 := by ring
  refine ⟨h κ, ?_, ?_, ?_⟩
  · rw [e2, h, h]
  · rw [e3, h, h, h]
  · rw [e4, h, h, h, h]

/-- The four nodes of `spots` never hold a displacement together with its turns by 120 and 240 degrees. -/
theorem spots_spread : ∀ t d d' e : ZMod 6, ∀ v ∈ spots t d d' e, v ≠ 0 →
    ¬ (turn (turn v) ∈ spots t d d' e ∧ turn (turn (turn (turn v))) ∈ spots t d d' e) := by decide +kernel

/-- Three displacements in successive rotations: only if the target of the straight start is next to the
origin. -/
theorem spots_next : ∀ t d d' e : ZMod 6, e = 2 ∨ e = 3 ∨ e = 4 → ∀ v ∈ spots t d d' e, v ≠ 0 →
    ¬ (turn v ∈ spots t d d' e ∧ turn (turn v) ∈ spots t d d' e) := by decide +kernel

theorem spots_right : ∀ t d d' e : ZMod 6, e = 2 ∨ e = 3 → ∀ v ∈ spots t d d' e, v ≠ 0 →
    ¬ (turn (turn v) ∈ spots t d d' e ∧ turn (turn (turn v)) ∈ spots t d d' e) := by decide +kernel

theorem spots_left : ∀ t d d' e : ZMod 6, e = 3 ∨ e = 4 → ∀ v ∈ spots t d d' e, v ≠ 0 →
    ¬ (turn v ∈ spots t d d' e ∧ turn (turn (turn v)) ∈ spots t d d' e) := by decide +kernel

/-- Three rotations are successive, or evenly spread, or two of them are opposite. -/
theorem triples : ∀ s : Finset (ZMod 6), s.card = 3 → ∃ κ, s = {κ, κ + 1, κ + 2} ∨ s = {κ, κ + 2, κ + 4} ∨
    s = {κ, κ + 1, κ + 3} ∨ s = {κ, κ + 2, κ + 3} := by decide +kernel

/-! ## Three rotations -/

section Three
variable {P : Algo} {p : Fin 3 → Node} {i j k : Fin 3} {a a' c : Fin (P.extra + 1)} {A : ZMod 6 → Prop} {x : Node}

/-- **Which three opposed rotations are left** for a third particle that goes far away at once: they are never
evenly spread, and if `x` is not next to the origin, they are of one kind for `x = (-2,1)` and of its mirror image
for `x = (-1,-1)`. -/
theorem first_long (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ha : a' ≠ a) {s : Finset (ZMod 6)}
    (H : First P p i j k a c A (· ∈ s)) (hp2 : ∀ m, Fresh.Box 2 (p m)) (hA : ∀ κ ∈ s, A (κ - 3))
    (hs : Runs P (-1, 0) (1, 0) Every ![0, c, 0]) (hx : Goes P (-1, 0) (1, 0) Every ![0, c, 0] 0 x)
    (x0 : x ≠ (0, 0)) (h3 : 3 ≤ s.card) :
    (x = (-2, 1) → ∃ κ, s = {κ, κ + 1, κ + 3}) ∧ (x = (-1, -1) → ∃ κ, s = {κ, κ + 2, κ + 3}) ∧
      ∃ κ, s = {κ, κ + 1, κ + 2} ∨ s = {κ, κ + 1, κ + 3} ∨ s = {κ, κ + 2, κ + 3} := by
  have c3 : s.card = 3 := le_antisymm (first_wide hP hS two hc ha H hp2 hA hs hx x0 h3).1 h3
  obtain ⟨e, he⟩ := Enters.next (hist_runs hs) (i := 0) (R := Every) hx
  change x = (-1, 0) + dirVec e at he
  obtain ⟨l, t, d, d', hv⟩ := values (a' := a') hP hS two hc ha H hp2
    (many_card h3 fun κ hκ => ⟨hκ, hA κ hκ⟩) hs hx x0 he
  have mem : ∀ κ ∈ s, Fresh.disp κ l ∈ spots t d d' e := by
    intro κ hκ
    simp only [spots, Finset.mem_insert, Finset.mem_singleton]
    rcases (hv κ hκ (hA κ hκ)).2 with ⟨h | h, -⟩ | ⟨h | h, -⟩ <;> simp only [h, true_or, or_true]
  have ne : ∀ κ ∈ s, Fresh.disp κ l ≠ 0 := fun κ hκ => (hv κ hκ (hA κ hκ)).1
  have e2 : x = (-2, 1) → e = 2 := by rw [he]; clear * -; revert e; decide
  have e4 : x = (-1, -1) → e = 4 := by rw [he]; clear * -; revert e; decide
  obtain ⟨κ, h | h | h | h⟩ := triples s c3
  · have m0 : κ ∈ s := by rw [h]; simp
    have m1 := mem (κ + 1) (by rw [h]; simp)
    have m2 := mem (κ + 2) (by rw [h]; simp)
    rw [(disp_turn κ l).1] at m1
    rw [(disp_turn κ l).2.1] at m2
    have no := fun he => spots_next t d d' e he _ (mem κ m0) (ne κ m0) ⟨m1, m2⟩
    exact ⟨fun hx => absurd (Or.inl (e2 hx)) no, fun hx => absurd (Or.inr (Or.inr (e4 hx))) no, κ, Or.inl h⟩
  · have m0 : κ ∈ s := by rw [h]; simp
    have m2 := mem (κ + 2) (by rw [h]; simp)
    have m4 := mem (κ + 4) (by rw [h]; simp)
    rw [(disp_turn κ l).2.1] at m2
    rw [(disp_turn κ l).2.2.2] at m4
    exact absurd ⟨m2, m4⟩ (spots_spread t d d' e _ (mem κ m0) (ne κ m0))
  · have m0 : κ ∈ s := by rw [h]; simp
    have m1 := mem (κ + 1) (by rw [h]; simp)
    have m3 := mem (κ + 3) (by rw [h]; simp)
    rw [(disp_turn κ l).1] at m1
    rw [(disp_turn κ l).2.2.1] at m3
    have no := fun he => spots_left t d d' e he _ (mem κ m0) (ne κ m0) ⟨m1, m3⟩
    exact ⟨fun _ => ⟨κ, h⟩, fun hx => absurd (Or.inr (e4 hx)) no, κ, Or.inr (Or.inl h)⟩
  · have m0 : κ ∈ s := by rw [h]; simp
    have m2 := mem (κ + 2) (by rw [h]; simp)
    have m3 := mem (κ + 3) (by rw [h]; simp)
    rw [(disp_turn κ l).2.1] at m2
    rw [(disp_turn κ l).2.2.1] at m3
    have no := fun he => spots_right t d d' e he _ (mem κ m0) (ne κ m0) ⟨m2, m3⟩
    exact ⟨fun hx => absurd (Or.inl (e2 hx)) no, fun _ => ⟨κ, h⟩, κ, Or.inr (Or.inr h)⟩

end Three

/-! ## The third particle after a push -/

section Long
variable {P : Algo} {p : Fin 3 → Node} {R : Fin 3 → ZMod 6 → Prop} {C : Config (P.extra + 1)} {A : ZMod 6 → Prop}
  {i j k : Fin 3} {a c : Fin (P.extra + 1)} {x : Node}

/-- **Which three opposed rotations are left.** Notation as in `Wide`: `s` is a set of rotations opposed to `A` in
which the third particle `k` enters a far node at once. -/
structure Long (P : Algo) (p : Fin 3 → Node) (A : ZMod 6 → Prop) (C : Config (P.extra + 1)) (i j k : Fin 3)
    (x : Node) : Prop where
  /-- `Wide`: at most three, and at most two if `x = (-2,0)`. -/
  wide : Wide P p A C i j k x
  /-- Three are never evenly spread. -/
  kinds : ∀ s : Finset (ZMod 6), (∀ ρ ∈ s, Flies P p C i k ρ ∧ A (ρ - 3)) → 3 ≤ s.card →
    ∃ κ, s = {κ, κ + 1, κ + 2} ∨ s = {κ, κ + 1, κ + 3} ∨ s = {κ, κ + 2, κ + 3}
  /-- For `x = (-2,1)` one kind is left. -/
  right : x = (-2, 1) → ∀ s : Finset (ZMod 6), (∀ ρ ∈ s, Flies P p C i k ρ ∧ A (ρ - 3)) → 3 ≤ s.card →
    ∃ κ, s = {κ, κ + 1, κ + 3}
  /-- For `x = (-1,-1)` its mirror image. -/
  left : x = (-1, -1) → ∀ s : Finset (ZMod 6), (∀ ρ ∈ s, Flies P p C i k ρ ∧ A (ρ - 3)) → 3 ≤ s.card →
    ∃ κ, s = {κ, κ + 2, κ + 3}

/-- The hypotheses `First` of #7474 for the rotations in `s`, if the third particle goes far away in all of
them. -/
theorem flies_first (h : Chain P p R C) (g : Geo p i j k) (sj : C.shape j = ⟨p j, some (p i)⟩)
    (si : (C.shape i).tail = none) (sk : (C.shape k).tail = none)
    (Ri : ∀ ρ, R i ρ) (Rk : ∀ ρ, R k ρ) (hA : ∀ ρ, A ρ → R j ρ) (cj : C.colour j = 0) (ck : C.colour k = c)
    (hi : ∀ κ, mvS C i (decision P Fresh.field C i ⟨κ, false⟩).2 = C.shape i ∧
      (decision P Fresh.field C i ⟨κ, false⟩).1.getD (C.colour i) = a) {s : Finset (ZMod 6)}
    (hs : ∀ ρ ∈ s, Flies P p (recoloured C i a) i k ρ ∧ A (ρ - 3)) : First P p i j k a c A (· ∈ s) := by
  have hp := all_inj g.trip
  have H1 : Chain P p R (recoloured C i a) := by
    have := h.act (m := i) (S := C.shape i) (c := a) si (h.inv i).2 fun ρ _ => hi ρ
    rw [Function.update_eq_self] at this
    exact this
  have hi' := fun κ => settled h hp (fun m => (g.box m).mono (by norm_num)) (hi κ)
  have ea : (recoloured C i a).colour i = a := Function.update_self (β := fun _ => Fin (P.extra + 1)) ..
  have e := as_F H1 g sj si sk ((Function.update_of_ne (β := fun _ => Fin (P.extra + 1)) g.ij.symm ..).trans cj)
  rw [ea, show (recoloured C i a).colour k = c from
    (Function.update_of_ne (β := fun _ => Fin (P.extra + 1)) g.ik.symm ..).trans ck] at e
  have fi : C.shape i = ⟨p i, none⟩ := by rw [← (h.inv i).2.1, ← si]
  have own := fun κ => own_i (P := P) (p := p) (i := i) (j := j) (S := ⟨p k, none⟩) (b := c) (ρ := fun _ => κ) 0 a
  unfold dc at own
  rw [e] at H1 hi' hs
  refine ⟨g, H1.mono ?_, fun κ => ⟨fun v hv => ?_, ?_⟩, fun κ hκ => ?_⟩
  · intro m κ hκ
    rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
    exacts [Ri κ, hA κ (hκ.1 rfl), Rk κ]
  · rw [own κ] at hv
    have h1 := (hi' κ).1
    rw [fi] at h1
    have hq : mvS (F p i j ⟨p k, none⟩ a c) i (decision P Fresh.field (F p i j ⟨p k, none⟩ a c) i ⟨κ, false⟩).2 =
        ⟨p i, none⟩ := by rw [← e] at h1 ⊢; exact h1
    exact keeps_of g hq (fun h => by have := toward_next h; rw [F_i] at this; exact this) hv
  · rw [own κ]; exact (hi' κ).2
  · obtain ⟨y, h1, h2, h3⟩ := (hs κ hκ).1
    have o := own_k (P := P) (S := ⟨p k, none⟩) (a := a) (ρ := fun _ => κ) g 0 c
    unfold dc at o
    refine ⟨y, ⟨h2, ?_, h3⟩, by rw [o]; exact h1⟩
    have := toward_next h1; rwa [F_k g] at this

/-- **`Long` holds after every push** that the pushed end answers with a change of colour at most: any start, any
history `Chain`, either end. -/
theorem third_long (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (h : Chain P p R C) (g : Geo p i j k) (hp2 : ∀ m, Fresh.Box 2 (p m)) (sj : C.shape j = ⟨p j, some (p i)⟩)
    (si : (C.shape i).tail = none) (sk : (C.shape k).tail = none)
    (Ri : ∀ ρ, R i ρ) (Rk : ∀ ρ, R k ρ) (hA : ∀ ρ, A ρ → R j ρ) (cj : C.colour j = 0)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ck : C.colour k = c)
    (hi : ∀ κ, mvS C i (decision P Fresh.field C i ⟨κ, false⟩).2 = C.shape i ∧
      (decision P Fresh.field C i ⟨κ, false⟩).1.getD (C.colour i) = a)
    (hs : Runs P (-1, 0) (1, 0) Every ![0, c, 0])
    (hx : Goes P (-1, 0) (1, 0) Every ![0, c, 0] 0 x) (x0 : x ≠ (0, 0)) :
    Long P p A (recoloured C i a) i j k x := by
  obtain ⟨a0, ha0⟩ : ∃ a', a' ≠ a := by
    by_cases h : a = 0
    · exact ⟨c, by rw [h]; exact hc⟩
    · exact ⟨0, Ne.symm h⟩
  have L := fun (s : Finset (ZMod 6)) (hf : ∀ ρ ∈ s, Flies P p (recoloured C i a) i k ρ ∧ A (ρ - 3))
      (h3 : 3 ≤ s.card) =>
    first_long hP hS two hc ha0 (flies_first h g sj si sk Ri Rk hA cj ck hi hf) hp2 (fun κ hκ => (hf κ hκ).2)
      hs hx x0 h3
  exact ⟨third_wide hP hS h g hp2 sj si sk Ri Rk hA cj two hc ck hi hs hx x0, fun s hf h3 => (L s hf h3).2.2,
    fun hx s hf h3 => (L s hf h3).1 hx, fun hx s hf h3 => (L s hf h3).2.1 hx⟩

/-- **No two opposite rotations in `A`: then at most two far rotations**, if `x` is not next to the origin. -/
theorem Long.two (L : Long P p A C i j k x) (hA : ∀ α, A α → ¬ A (α + 3))
    (hx : x = (-2, 1) ∨ x = (-2, 0) ∨ x = (-1, -1)) {s : Finset (ZMod 6)}
    (hs : ∀ ρ ∈ s, Flies P p C i k ρ ∧ A (ρ - 3)) : s.card ≤ 2 := by
  by_contra h
  have h3 : 3 ≤ s.card := by omega
  have opp : ∀ κ ∈ s, κ + 3 ∉ s := fun κ h1 h2 => hA _ (hs κ h1).2 (by
    have := (hs _ h2).2
    rwa [show κ + 3 - 3 = κ - 3 + 3 by ring] at this)
  rcases hx with hx | hx | hx
  · obtain ⟨κ, e⟩ := L.right hx s hs h3
    exact opp κ (by rw [e]; simp) (by rw [e]; simp)
  · exact h (L.wide.ahead hx s hs)
  · obtain ⟨κ, e⟩ := L.left hx s hs h3
    exact opp κ (by rw [e]; simp) (by rw [e]; simp)

/-- **No two opposite rotations in `A`**: three far rotations are successive. -/
theorem Long.successive (L : Long P p A C i j k x) (hA : ∀ α, A α → ¬ A (α + 3)) {s : Finset (ZMod 6)}
    (hs : ∀ ρ ∈ s, Flies P p C i k ρ ∧ A (ρ - 3)) (h3 : 3 ≤ s.card) : ∃ κ, s = {κ, κ + 1, κ + 2} := by
  have opp : ∀ κ ∈ s, κ + 3 ∉ s := fun κ h1 h2 => hA _ (hs κ h1).2 (by
    have := (hs _ h2).2
    rwa [show κ + 3 - 3 = κ - 3 + 3 by ring] at this)
  obtain ⟨κ, e | e | e⟩ := L.kinds s hs h3
  · exact ⟨κ, e⟩
  · exact absurd (by rw [e]; simp) (opp κ (by rw [e]; simp))
  · exact absurd (by rw [e]; simp) (opp κ (by rw [e]; simp))

end Long

/-! ## The straight row -/

/-- **On the straight row the middle does not push the same end in two opposite rotations**: the half-turn about
the middle exchanges the two ends, which have the same colour. -/
theorem straight_push {P : Algo} {c : Fin (P.extra + 1)} {i : Fin 3} (hi : i = 0 ∨ i = 1) {α : ZMod 6}
    (h : Pushes P (2, 0) ![c, c, 0] 2 i 0 α) : ¬ Pushes P (2, 0) ![c, c, 0] 2 i 0 (α + 3) := by
  intro h'
  have e := pose_carry (P := P) (r := (2, 0)) (q := (1, 0)) (r' := (2, 0)) (q' := (1, 0))
    (halfTurn (2, 0) 0 1) (by decide) (by decide) (by decide) ![c, c, 0] 2 α
  have ec : (fun m => (![c, c, 0] : Fin 3 → Fin (P.extra + 1)) ((halfTurn (2, 0) 0 1).π.symm m)) = ![c, c, 0] := by
    funext m; fin_cases m <;> rfl
  rw [ec, h.1] at e
  have e2 := (congrArg Prod.snd e).symm.trans h'.1
  have e3 := Silbot.Decision.toward.inj e2
  rcases hi with rfl | rfl <;> exact absurd e3 (by decide)

end TwoColourThirdLong

section Results
open TwoColourMarkedPush TwoColourBothMarked TwoColourBentOpen TwoColourSearching TwoColourSecondOpen
open TwoColourTwoPushes TwoColourThirdActs TwoColourThirdMoves TwoColourThirdEnters TwoColourThirdNear
open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourFixedTarget
open TwoColourThirdLong
variable (P : Algo) (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
  {c : Fin (P.extra + 1)} {x r : Node} {f : ZMod 6}

include hP hS

/-- **Item (3), the end on `r` is the third particle.** The hypotheses of `twoColourThirdNear_origin`. -/
theorem twoColourThirdLong_origin (h2 : P.colours = 2) (h3 : Marks P (-1, 0) (1, 0) c) (hc : c ≠ 0)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x) (h0 : x ≠ (0, 0))
    (hr : Far r) (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {A : ZMod 6 → Prop} (hA : ∀ ρ, A ρ → Pushes P r ![c, c, 0] 2 1 0 ρ) {a : Fin (P.extra + 1)}
    (hi : ∀ ρ, mvS (shoved P r ![c, c, 0] 2 1 0) 1
        (decision P Fresh.field (shoved P r ![c, c, 0] 2 1 0) 1 ⟨ρ, false⟩).2 =
          (shoved P r ![c, c, 0] 2 1 0).shape 1 ∧
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 1 0) 1 ⟨ρ, false⟩).1.getD
        ((shoved P r ![c, c, 0] 2 1 0).colour 1) = a) :
    Long P (trio r (1, 0)) A (recoloured (shoved P r ![c, c, 0] 2 1 0) 1 a) 1 2 0 x :=
  third_long hP hS (Chain.hist (hist_shoved (runs_both hm hm2) (i := 1) (j := 2) (by decide)
      (show Nb (1, 0) (0, 0) by decide) hA))
    ⟨far_trip hr, fun m => (far_box hr m).mono (by norm_num), by decide, by decide, by decide,
      show Nb (1, 0) (0, 0) by decide, (far_nb hr).symm, by
        change ¬ Nb (0, 0) r; rcases hr with rfl | rfl | rfl <;> decide⟩
    (far_box hr) rfl rfl rfl (but_ne (by decide)) (but_ne (by decide)) (fun _ hρ _ => hρ) rfl (other h2) hc rfl hi
    (runs_one Every h3) ⟨f, trivial, hx⟩ h0

/-- **Item (3), the end on the origin is the third particle.** The same with the two ends exchanged. -/
theorem twoColourThirdLong_far (h2 : P.colours = 2) (h3 : Marks P (-1, 0) (1, 0) c) (hc : c ≠ 0)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x) (h0 : x ≠ (0, 0))
    (hr : Far r) (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {A : ZMod 6 → Prop} (hA : ∀ ρ, A ρ → Pushes P r ![c, c, 0] 2 0 0 ρ) {a : Fin (P.extra + 1)}
    (hi : ∀ ρ, mvS (shoved P r ![c, c, 0] 2 0 0) 0
        (decision P Fresh.field (shoved P r ![c, c, 0] 2 0 0) 0 ⟨ρ, false⟩).2 =
          (shoved P r ![c, c, 0] 2 0 0).shape 0 ∧
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 0 0) 0 ⟨ρ, false⟩).1.getD
        ((shoved P r ![c, c, 0] 2 0 0).colour 0) = a) :
    Long P (trio r (1, 0)) A (recoloured (shoved P r ![c, c, 0] 2 0 0) 0 a) 0 2 1 x :=
  third_long hP hS (Chain.hist (hist_shoved (runs_both hm hm2) (i := 0) (j := 2) (by decide) (far_nb hr) hA))
    ⟨far_trip hr, fun m => (far_box hr m).mono (by norm_num), by decide, by decide, by decide, far_nb hr,
      show Nb (0, 0) (1, 0) by decide, by
        change ¬ Nb r (0, 0); rcases hr with rfl | rfl | rfl <;> decide⟩
    (far_box hr) rfl rfl rfl (but_ne (by decide)) (but_ne (by decide)) (fun _ hρ _ => hρ) rfl (other h2) hc rfl hi
    (runs_one Every h3) ⟨f, trivial, hx⟩ h0

/-- **The straight row `r = (2,0)` and `x` not next to the origin: three far rotations are excluded**, for the end
on `r`. Here every rotation in which the middle pushes counts; none is assumed. -/
theorem twoColourThirdLong_origin_straight (h2 : P.colours = 2) (h3 : Marks P (-1, 0) (1, 0) c) (hc : c ≠ 0)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x)
    (h0 : x = (-2, 1) ∨ x = (-2, 0) ∨ x = (-1, -1)) (hm : Marks P (2, 0) (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P (2, 0) (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {a : Fin (P.extra + 1)}
    (hi : ∀ ρ, mvS (shoved P (2, 0) ![c, c, 0] 2 1 0) 1
        (decision P Fresh.field (shoved P (2, 0) ![c, c, 0] 2 1 0) 1 ⟨ρ, false⟩).2 =
          (shoved P (2, 0) ![c, c, 0] 2 1 0).shape 1 ∧
      (decision P Fresh.field (shoved P (2, 0) ![c, c, 0] 2 1 0) 1 ⟨ρ, false⟩).1.getD
        ((shoved P (2, 0) ![c, c, 0] 2 1 0).colour 1) = a) {s : Finset (ZMod 6)}
    (hs : ∀ ρ ∈ s, Flies P (trio (2, 0) (1, 0)) (recoloured (shoved P (2, 0) ![c, c, 0] 2 1 0) 1 a) 1 0 ρ ∧
      Pushes P (2, 0) ![c, c, 0] 2 1 0 (ρ - 3)) : s.card ≤ 2 :=
  (twoColourThirdLong_origin P hP hS h2 h3 hc hx (by rcases h0 with rfl | rfl | rfl <;> decide) (Or.inl rfl) hm hm2
    (fun _ h => h) hi).two (fun _ h => straight_push (Or.inr rfl) h) h0 hs

/-- **The same for the end on the origin.** -/
theorem twoColourThirdLong_far_straight (h2 : P.colours = 2) (h3 : Marks P (-1, 0) (1, 0) c) (hc : c ≠ 0)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x)
    (h0 : x = (-2, 1) ∨ x = (-2, 0) ∨ x = (-1, -1)) (hm : Marks P (2, 0) (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P (2, 0) (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {a : Fin (P.extra + 1)}
    (hi : ∀ ρ, mvS (shoved P (2, 0) ![c, c, 0] 2 0 0) 0
        (decision P Fresh.field (shoved P (2, 0) ![c, c, 0] 2 0 0) 0 ⟨ρ, false⟩).2 =
          (shoved P (2, 0) ![c, c, 0] 2 0 0).shape 0 ∧
      (decision P Fresh.field (shoved P (2, 0) ![c, c, 0] 2 0 0) 0 ⟨ρ, false⟩).1.getD
        ((shoved P (2, 0) ![c, c, 0] 2 0 0).colour 0) = a) {s : Finset (ZMod 6)}
    (hs : ∀ ρ ∈ s, Flies P (trio (2, 0) (1, 0)) (recoloured (shoved P (2, 0) ![c, c, 0] 2 0 0) 0 a) 0 1 ρ ∧
      Pushes P (2, 0) ![c, c, 0] 2 0 0 (ρ - 3)) : s.card ≤ 2 :=
  (twoColourThirdLong_far P hP hS h2 h3 hc hx (by rcases h0 with rfl | rfl | rfl <;> decide) (Or.inl rfl) hm hm2
    (fun _ h => h) hi).two (fun _ h => straight_push (Or.inl rfl) h) h0 hs

end Results

end MobilityMatters.Survey.BlackHoleSearchAmoebots
