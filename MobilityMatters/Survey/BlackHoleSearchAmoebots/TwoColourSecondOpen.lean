module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourBentOpen

@[expose] public section

/-!
# Two-colour stayers and the exact goal: after both ends of a start have recoloured

Hub task #7435 (continues #7429). Model: `ParticleModel.lean`, unchanged, with its declared restrictions
(three particles, no Δ start, "exact" means that every survivor names the black hole), and rotations fixed
for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1, Theorem 4 (p. 6); pages are PDF pages.
`OneSearches P` (`TwoColourSearching.lean`): of two survivors at most one ever moves. *`P` solves* means:
`P` solves the exact goal on every admitted world.

`twoColourBentOpen_second` (#7429) leaves two cases on a start `r, (0,0), (1,0)` with `Far r` (a bent start,
or the straight one for `r = (2,0)`), after the end on the origin has taken the colour `c` in every rotation
(`Marks P r (1,0) c`): the middle particle acts next, or the other end (particle 0 on `r`) acts next. This file
treats the case in which **that other end recolours too**, to the same colour `c`, in every rotation
(hypothesis `hm2`). With two colours, `c = 1` and "recolours" means exactly this. Then the two ends have the
same colour and the middle has colour 0.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| row `obligation_lb_DiLuna2026Proximity_exact_1` | - | NOT PROVED here: it needs `thm4` |
| not in the source: after both ends have colour `c`, the middle enters no free node | `twoColourSecondOpen_mid_blocked` | PROVED (CONDITIONAL: `OneSearches P`; `P` solves; `Far r`; `Marks P r (1,0) c` (`hm`); particle 0 then takes `c` in every rotation (`hm2`)) |
| not in the source: then the other end enters no free node either, if the straight start is opened by the middle and an end | `twoColourSecondOpen_end_blocked` | PROVED (CONDITIONAL: as above, and `Marks P (-1,0) (1,0) c` (`h3`), and on the straight start an end then enters a free node `x` (`hx`, `h0`)) |
| the same, as failure statements | `twoColourSecondOpen_mid_fails`, `twoColourSecondOpen_end_fails` | PROVED (CONDITIONAL: the same hypotheses, and the entry into a free node) |
| item (1) of #7435: exclude the case "the other end recolours too" | - | NOT PROVED: left are the end on the origin entering a free node; the end on `r` entering one when the straight start is opened otherwise than in `h3`, `hx`; rules in which particle 0 takes `c` in some rotations only; a further change of colour; and expansions toward an occupied node |
| item (2): the case "the middle acts next" | - | NOT PROVED, not stated |
| item (3): the lines where an end opens the straight start | - | NOT PROVED, not stated |

No theorem has a hypothesis on lone particles or on clashes; the number of colours is arbitrary (with two
colours `hm2` is "particle 0 recolours in every rotation"). **No survey row is proved here, and Theorem 4 is not
refuted here.** If no rule solves every admitted world, the theorems with "`P` solves" are vacuous; their content
is that the rules outside their conclusions fail.

## The half-turn about the two ends

After both ends have colour `c`, let the middle particle, on `(1,0)`, enter a free node `x` in some rotation.
Turn the whole start by the half-turn `y ↦ r - y` about the midpoint of the two ends. It exchanges the two
ends, and they have the same colour; their two changes of colour happen in every rotation, so the turned run
reaches the same two survivors, on the same nodes, with the same colours and any rotations. The middle particle
of the turned start, on `r - (1,0)`, enters `r - x`. The holes `x` and `r - x` differ, because `2x = r` is
impossible next to `(1,0)`. By `starts_point` (#7414) a survivor points at one of the two holes by its rotation
alone, and six rotations do not fit on two nodes (`no_six`). So the middle enters no free node
(`twoColourSecondOpen_mid_blocked`).

## One target for the other end

If instead particle 0 on `r` enters a free node `y`, the survivors are particle 1 on the origin with colour
`c` and particle 2 on `(1,0)` with colour 0, with free rotations. If on the straight start the middle takes `c`
and an end then enters a free node `x`, the survivors there are the same. `starts_point` and `no_six` give
`x = y` (as in `one_target`), but `x` is next to `(-1,0)` and `y` next to `r`, and these have no common
neighbour (`far_apart`). The colour of the victim does not matter, so `one_target` itself (which needs
colour 0 for the victim) is not used.

## Search

None was made: both results are symmetry arguments on the start nodes and need no case search. The search of
#7429 (`ownscratch/lane3/t7429`) found the open lines satisfiable on the start nodes alone; the two results
here compare a start with its half-turn (hole at `r - x`), and the bent start with the straight one.
Import closure: the closure of `TwoColourBentOpen.lean` (53, as reported in #7429) and this file, 54
(budget 62).
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace TwoColourSecondOpen

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourSearching
open TwoColourFixedTarget TwoColourBentOpen

/-- The three particles contracted on `trio r q`, alive, with the colours `col`. -/
def pose (P : Algo) (r q : Node) (col : Fin 3 → Fin (P.extra + 1)) : Config (P.extra + 1) :=
  ⟨fun m => ⟨trio r q m, none⟩, col, fun _ => true⟩

/-- Particle `m` takes the colour `c` and stays; nothing else changes. -/
theorem mark {P : Algo} {r q b : Node} {o : Fin 3 → LocalOrientation} {col : Fin 3 → Fin (P.extra + 1)}
    {m : Fin 3} {c : Fin (P.extra + 1)} (hb : trio r q m ≠ b)
    (hr : Reached P (trioW r q b) o ⟨pose P r q col, fun _ => none⟩)
    (hd : decision P Fresh.field (pose P r q col) m (o m) = (some c, .stay)) :
    Reached P (trioW r q b) o ⟨pose P r q (Function.update col m c), fun _ => none⟩ := by
  have r1 := hr.step (a := .look m) (fun x _ => ⟨fun _ => rfl, nofun⟩)
  have e1 : stepS P (trioW r q b) o ⟨pose P r q col, fun _ => none⟩ (.look m) =
      ⟨pose P r q col, Function.update (fun _ => none) m (some (some c, .stay))⟩ := by
    simp only [stepS]
    rw [ite_eq_left ⟨rfl, trivial⟩]
    exact congrArg (fun z => (⟨pose P r q col, Function.update (fun _ => none) m (some z)⟩ :
      State (P.extra + 1))) hd
  rw [e1] at r1
  have r2 := r1.step (a := .move m) (by
    intro x _
    refine ⟨nofun, fun he => ?_⟩
    obtain rfl := Silbot.Event.move.inj he
    simp)
  have al : (pose P r q col).alive m = true := rfl
  have e2 : stepS P (trioW r q b) o ⟨pose P r q col, Function.update (fun _ => none) m (some (some c, .stay))⟩
      (.move m) = ⟨pose P r q (Function.update col m c), fun _ => none⟩ := by
    simp only [stepS, al, ↓reduceIte, Function.update_self, Function.update_idem]
    rw [TwoColourClash.act_stay (b := (trioW r q b).hole) (p := trio r q m) al rfl hb]
    simp only [pose, State.mk.injEq, true_and, Option.getD_some]
    all_goals first
      | rfl
      | (funext k; by_cases hk : k = m <;> simp [hk])
  rw [e2] at r2
  exact r2

/-- Both ends of the start `r, (0,0), (1,0)` take the colour `c`: first particle 1 on the origin, then
particle 0 on `r`, each in every rotation. -/
theorem both_reached {P : Algo} {c : Fin (P.extra + 1)} {r b : Node} (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    (hb : ∀ m, trio r (1, 0) m ≠ b) (ρ k f : ZMod 6) :
    Reached P (trioW r (1, 0) b) ![⟨ρ, false⟩, ⟨k, false⟩, ⟨f, false⟩]
      ⟨pose P r (1, 0) ![c, c, 0], fun _ => none⟩ := by
  have r1 := reach_team (P := P) hb ![⟨ρ, false⟩, ⟨k, false⟩, ⟨f, false⟩] (hm k)
  have r2 := mark (col := ![0, c, 0]) (m := 0) (hb 0) r1 (hm2 ρ)
  have e : Function.update ![0, c, 0] 0 c = ![c, c, 0] := by
    funext j; fin_cases j <;> rfl
  rwa [e] at r2

/-- A box around a difference. -/
theorem sub_box {m n : ℤ} {a b : Node} (ha : Fresh.Box m a) (hb : Fresh.Box n b) :
    Fresh.Box (m + n) (a - b) := by
  simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub] at *
  omega

/-- Two survivors on `u` and `v`; if for all their rotations one of them points at `y` or `y'` by its
rotation alone, six rotations would fit on two nodes. -/
theorem pin {l : List (ZMod 6)} {u v y y' : Node} (hu : u ≠ y) (hu' : u ≠ y') (hv : v ≠ y) (hv' : v ≠ y')
    (h : ∀ k ρ : ZMod 6, (u + Fresh.disp k l = y ∨ u + Fresh.disp k l = y') ∨
      (v + Fresh.disp ρ l = y ∨ v + Fresh.disp ρ l = y')) : False := by
  by_cases hM : ∀ k, u + Fresh.disp k l = y ∨ u + Fresh.disp k l = y'
  · refine no_six (l := l) (y := y - u) (y' := y' - u) (sub_ne_zero.2 hu.symm) (sub_ne_zero.2 hu'.symm)
      fun k => ?_
    rcases hM k with e | e
    · exact Or.inl (by rw [← e]; abel)
    · exact Or.inr (by rw [← e]; abel)
  · push Not at hM
    obtain ⟨k, n1, n2⟩ := hM
    refine no_six (l := l) (y := y - v) (y' := y' - v) (sub_ne_zero.2 hv.symm) (sub_ne_zero.2 hv'.symm)
      fun ρ => ?_
    rcases (h k ρ).resolve_left (not_or.2 ⟨n1, n2⟩) with e | e
    · exact Or.inl (by rw [← e]; abel)
    · exact Or.inr (by rw [← e]; abel)

end TwoColourSecondOpen

/-- **After both ends have recoloured, the middle enters no free node.** Start `r, (0,0), (1,0)` with `Far r`.
The end on the origin takes the colour `c` in every rotation, then the end on `r` takes `c` in every rotation.
Then the middle particle, on `(1,0)`, decides to expand only toward the node of an end, in every rotation. The
half-turn about the midpoint of the two ends exchanges them, and they have the same colour. Any number of
colours. -/
theorem twoColourSecondOpen_mid_blocked (P : Algo) (hP : TwoColourSearching.OneSearches P)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w) {c : Fin (P.extra + 1)} {r : Node}
    (hr : TwoColourBentOpen.Far r) (hm : TwoColourBentOpen.Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6,
      decision P Fresh.field (TwoColourBentOpen.team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    (f : ZMod 6) (x : Node)
    (hx : (decision P Fresh.field (TwoColourSecondOpen.pose P r (1, 0) ![c, c, 0]) 2 ⟨f, false⟩).2 =
      .toward x) :
    x = (0, 0) ∨ x = r := by
  open TwoColourBentOpen TwoColourSecondOpen TwoColourExact TwoColourWalkers TwoColourFixedTarget
    TwoColourStayers TwoColourClash TwoColourOpens TwoColourSearching in
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, hrx⟩ := hcon
  obtain ⟨d, hd⟩ := toward_next hx
  change x = (1, 0) + dirVec d at hd
  have ht : Trip r (0, 0) (1, 0) := far_trip hr
  have ht' : Trip r (0, 0) (r - (1, 0)) := by rcases hr with rfl | rfl | rfl <;> decide
  have hg : ∀ i, trio r (r - (1, 0)) ((halfTurn r 0 1).π i) = (halfTurn r 0 1).T (trio r (1, 0) i) := by
    rcases hr with rfl | rfl | rfl <;> decide
  have hmid : r - x ≠ x := by
    rw [hd]; clear * - hr; rcases hr with rfl | rfl | rfl <;> revert d <;> decide
  have x1 : x ≠ (1, 0) := by
    rw [hd]; exact fun h => Fresh.dirVec_ne d (by simpa using h)
  have free : ∀ m, trio r (1, 0) m ≠ x := by
    intro m
    fin_cases m
    · exact fun h => hrx h.symm
    · exact fun h => h0 h.symm
    · exact fun h => x1 h.symm
  have free' : ∀ m, trio r (r - (1, 0)) m ≠ r - x := by
    intro m
    fin_cases m
    · change r ≠ r - x
      intro h; apply h0
      have h1 : r.1 = r.1 - x.1 := congrArg Prod.fst h
      have h2 : r.2 = r.2 - x.2 := congrArg Prod.snd h
      exact Prod.ext (show x.1 = 0 by omega) (show x.2 = 0 by omega)
    · change (0, 0) ≠ r - x
      intro h; apply hrx
      have h1 : (0 : ℤ) = r.1 - x.1 := congrArg Prod.fst h
      have h2 : (0 : ℤ) = r.2 - x.2 := congrArg Prod.snd h
      exact Prod.ext (show x.1 = r.1 by omega) (show x.2 = r.2 by omega)
    · change r - (1, 0) ≠ r - x
      intro h; exact x1 (sub_right_injective h).symm
  have bx : Fresh.Box 3 x := by rw [hd]; exact (trip_box ht 2).add d
  have hw : (trioW r (1, 0) x).Admitted := trip_admitted ht (bx.mono (by norm_num)) free
  have hw' : (trioW r (r - (1, 0)) (r - x)).Admitted :=
    trip_admitted ht' ((sub_box (trip_box ht 0) bx).mono (by norm_num)) free'
  have shp : ∀ (col col' : Fin 3 → Fin (P.extra + 1)) m, (pose P r (1, 0) col).alive m = true →
      (pose P r (r - (1, 0)) col').shape ((halfTurn r 0 1).π m) =
        (halfTurn r 0 1).sh ((pose P r (1, 0) col).shape m) := by
    intro col col' m _
    change (⟨trio r (r - (1, 0)) ((halfTurn r 0 1).π m), none⟩ : Silbot.Shape) =
      (halfTurn r 0 1).sh ⟨trio r (1, 0) m, none⟩
    rw [hg]; rfl
  have clr' : ∀ m, Clear Fresh.field ((halfTurn r 0 1).T (trio r (1, 0) m)) := by
    intro m; rw [← hg m]; exact box_clear (trip_box ht' _) (by norm_num)
  -- the turned start: first particle 0 on `r` takes `c`, then particle 1 on the origin
  have A1 : ∀ ρ : ZMod 6,
      decision P Fresh.field (team P r (r - (1, 0)) 0) 0 ⟨ρ, false⟩ = (some c, .stay) := by
    intro ρ
    have := carry_start (P := P) (g := halfTurn r 0 1) (A := Fresh.field) (s := team P r (1, 0) 0)
      (trip_inj ht) (fun _ => rfl) (fun _ => rfl) (team_zero P r (1, 0)) ht' hg (i := 1)
      (box_clear (trip_box ht 1) (by norm_num)) (ρ - (halfTurn r 0 1).τ)
    rw [hm _, sub_add_cancel] at this
    exact this
  have A2 : ∀ k : ZMod 6,
      decision P Fresh.field (pose P r (r - (1, 0)) ![c, 0, 0]) 1 ⟨k, false⟩ = (some c, .stay) := by
    intro k
    have := carry (P := P) (g := halfTurn r 0 1) (A := Fresh.field) (A' := Fresh.field)
      (s := pose P r (1, 0) ![0, c, 0]) (s' := pose P r (r - (1, 0)) ![c, 0, 0]) (i := 0)
      (flat_sound (trip_inj ht) fun _ => rfl) (flat_sound (trip_inj ht') fun _ => rfl)
      (fun _ => rfl) (shp _ _) (fun m _ _ => by fin_cases m <;> rfl) rfl
      (box_clear (trip_box ht 0) (by norm_num)) (clr' 0) (k - (halfTurn r 0 1).τ)
    rw [show decision P Fresh.field (pose P r (1, 0) ![0, c, 0]) 0 ⟨k - (halfTurn r 0 1).τ, false⟩ =
      (some c, .stay) from hm2 _, sub_add_cancel] at this
    exact this
  have R' : ∀ ρ k : ZMod 6, Reached P (trioW r (r - (1, 0)) (r - x))
      ![⟨ρ, false⟩, ⟨k, false⟩, ⟨f + 3, false⟩] ⟨pose P r (r - (1, 0)) ![c, c, 0], fun _ => none⟩ := by
    intro ρ k
    have r0 : Reached P (trioW r (r - (1, 0)) (r - x)) ![⟨ρ, false⟩, ⟨k, false⟩, ⟨f + 3, false⟩]
        ⟨team P r (r - (1, 0)) 0, fun _ => none⟩ := start_eq ▸ .start
    have r1 := mark (col := ![0, 0, 0]) (m := 0) (free' 0) r0 (A1 ρ)
    have e1 : Function.update ![0, 0, 0] 0 c = ![c, 0, 0] := by
      funext j; fin_cases j <;> rfl
    rw [e1] at r1
    have r2 := mark (col := ![c, 0, 0]) (m := 1) (free' 1) r1 (A2 k)
    have e2 : Function.update ![c, 0, 0] 1 c = ![c, c, 0] := by
      funext j; fin_cases j <;> rfl
    rwa [e2] at r2
  -- the middle of the turned start enters `r - x`
  have G : (decision P Fresh.field (pose P r (r - (1, 0)) ![c, c, 0]) 2 ⟨f + 3, false⟩).2 =
      .toward (r - x) := by
    have := carry (P := P) (g := halfTurn r 0 1) (A := Fresh.field) (A' := Fresh.field)
      (s := pose P r (1, 0) ![c, c, 0]) (s' := pose P r (r - (1, 0)) ![c, c, 0]) (i := 2)
      (flat_sound (trip_inj ht) fun _ => rfl) (flat_sound (trip_inj ht') fun _ => rfl)
      (fun _ => rfl) (shp _ _) (fun m _ _ => by fin_cases m <;> rfl) rfl
      (box_clear (trip_box ht 2) (by norm_num)) (clr' 2) f
    change decision P Fresh.field (pose P r (r - (1, 0)) ![c, c, 0]) 2 ⟨f + 3, false⟩ = _ at this
    rw [this, hx]; rfl
  have key : ∀ k ρ : ZMod 6, (P.out (seesNobody _)).Nonempty ∧ ∀ l ∈ P.out (seesNobody _),
      ((0, 0) + Fresh.disp k l = x ∨ (0, 0) + Fresh.disp k l = r - x) ∨
      (r + Fresh.disp ρ l = x ∨ r + Fresh.disp ρ l = r - x) := by
    intro k ρ
    obtain ⟨j, hj, h1, h2⟩ := starts_point hP (w := trioW r (1, 0) x) (w' := trioW r (r - (1, 0)) (r - x))
      (o := ![⟨ρ, false⟩, ⟨k, false⟩, ⟨f, false⟩]) (o' := ![⟨ρ, false⟩, ⟨k, false⟩, ⟨f + 3, false⟩])
      (i := 2) (hS _ hw) (hS _ hw') rfl hmid hw hw' (by intro m; fin_cases m <;> rfl)
      (by intro m; fin_cases m <;> rfl) (by intro m hm; fin_cases m <;> first | rfl | exact absurd rfl hm)
      (both_reached hm hm2 free ρ k f) (R' ρ k)
      (by intro m hm; fin_cases m <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl hm)
      (fun m => box_clear (trip_box ht m) (by norm_num)) (fun m => box_clear (trip_box ht' m) (by norm_num))
      ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, free, hx⟩ ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, free', G⟩
    refine ⟨h1, fun l hl => ?_⟩
    have := h2 l hl
    fin_cases j
    · exact Or.inr this
    · exact Or.inl this
    · exact absurd rfl hj
  obtain ⟨l, hl⟩ := (key 0 0).1
  exact pin (l := l) (u := (0, 0)) (v := r) (y := x) (y' := r - x) (fun h => h0 h.symm) (free' 1)
    (fun h => hrx h.symm) (free' 0) fun k ρ => (key k ρ).2 l hl

/-- **After both ends have recoloured, the other end enters no free node**, if the straight start is opened
by the middle (colour `c`) and then an end that enters a free node. The survivors are the same in both runs:
a particle of colour `c` on the origin, one of colour 0 on `(1,0)`. Any number of colours. -/
theorem twoColourSecondOpen_end_blocked (P : Algo) (hP : TwoColourSearching.OneSearches P)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w) {c : Fin (P.extra + 1)} {x r : Node} {f : ZMod 6}
    (h3 : TwoColourBentOpen.Marks P (-1, 0) (1, 0) c)
    (hx : (decision P Fresh.field (TwoColourBentOpen.team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x)
    (h0 : x ≠ (0, 0)) (hr : TwoColourBentOpen.Far r) (hm : TwoColourBentOpen.Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6,
      decision P Fresh.field (TwoColourBentOpen.team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    (f' : ZMod 6) (y : Node)
    (hy : (decision P Fresh.field (TwoColourSecondOpen.pose P r (1, 0) ![c, c, 0]) 0 ⟨f', false⟩).2 =
      .toward y) :
    y = (1, 0) := by
  open TwoColourBentOpen TwoColourSecondOpen TwoColourExact TwoColourWalkers TwoColourFixedTarget in
  by_contra y1
  obtain ⟨d, hd⟩ := toward_next hx
  obtain ⟨e, he⟩ := toward_next hy
  change x = (-1, 0) + dirVec d at hd
  change y = r + dirVec e at he
  have x1 : x ≠ (1, 0) := by
    rw [hd]; clear * -; revert d; decide
  have y0 : y ≠ (0, 0) := by
    rw [he]; clear * - hr
    rcases hr with rfl | rfl | rfl <;> revert e <;> decide
  have yr : y ≠ r := by
    rw [he]; exact fun h => Fresh.dirVec_ne e (by simpa using h)
  have hne : x ≠ y := by
    rw [hd, he]; exact far_apart hr d e
  have ht : Trip r (0, 0) (1, 0) := far_trip hr
  have free : ∀ m, trio r (1, 0) m ≠ y := by
    intro m
    fin_cases m
    · exact fun h => yr h.symm
    · exact fun h => y0 h.symm
    · exact fun h => y1 h.symm
  have T : Takes P (-1, 0) (1, 0) c x := ⟨by decide, Or.inr h3, ⟨f, hx⟩, h0, x1⟩
  have hw : (trioW r (1, 0) y).Admitted := by
    refine trip_admitted ht ?_ free
    rw [he]; exact ((trip_box ht 0).add e).mono (by norm_num)
  have key : ∀ k ρ : ZMod 6, (P.out (seesNobody _)).Nonempty ∧ ∀ l ∈ P.out (seesNobody _),
      ((0, 0) + Fresh.disp k l = y ∨ (0, 0) + Fresh.disp k l = x) ∨
      ((1, 0) + Fresh.disp ρ l = y ∨ (1, 0) + Fresh.disp ρ l = x) := by
    intro k ρ
    obtain ⟨j, hj, h1, h2⟩ := starts_point hP (w := trioW r (1, 0) y) (w' := trioW (-1, 0) (1, 0) x)
      (o := ![⟨f', false⟩, ⟨k, false⟩, ⟨ρ, false⟩]) (o' := ![⟨f, false⟩, ⟨k, false⟩, ⟨ρ, false⟩])
      (i := 0) (hS _ hw) (hS _ T.admitted) rfl hne hw T.admitted (by intro m; fin_cases m <;> rfl)
      (by intro m; fin_cases m <;> rfl) (by intro m hm; fin_cases m <;> first | rfl | exact absurd rfl hm)
      (both_reached hm hm2 free f' k ρ) (T.reached _ (by intro m; fin_cases m <;> rfl))
      (by intro m hm; fin_cases m <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl hm)
      (fun m => box_clear (trip_box ht m) (by norm_num)) (fun m => box_clear (trip_box T.trip m) (by norm_num))
      ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, free, hy⟩ ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, T.free, hx⟩
    refine ⟨h1, fun l hl => ?_⟩
    have := h2 l hl
    fin_cases j
    · exact absurd rfl hj
    · exact Or.inl this
    · exact Or.inr this
  obtain ⟨l, hl⟩ := (key 0 0).1
  exact pin (l := l) (u := (0, 0)) (v := (1, 0)) (y := y) (y' := x) (fun h => y0 h.symm)
    (fun h => h0 h.symm) (fun h => y1 h.symm) (fun h => x1 h.symm) fun k ρ => (key k ρ).2 l hl

/-- **Failure form of `twoColourSecondOpen_mid_blocked`**: if both ends take `c` in every rotation and then the
middle enters a free node in some rotation, some admitted world is not solved. -/
theorem twoColourSecondOpen_mid_fails (P : Algo) (hP : TwoColourSearching.OneSearches P)
    {c : Fin (P.extra + 1)} {r x : Node} {f : ZMod 6}
    (hr : TwoColourBentOpen.Far r) (hm : TwoColourBentOpen.Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6,
      decision P Fresh.field (TwoColourBentOpen.team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    (hx : (decision P Fresh.field (TwoColourSecondOpen.pose P r (1, 0) ![c, c, 0]) 2 ⟨f, false⟩).2 =
      .toward x) (h0 : x ≠ (0, 0)) (h1 : x ≠ r) : ∃ w : World, w.Admitted ∧ ¬ Solves .exact P w := by
  by_contra hcon
  push Not at hcon
  rcases twoColourSecondOpen_mid_blocked P hP hcon hr hm hm2 f x hx with h | h
  · exact h0 h
  · exact h1 h

/-- **Failure form of `twoColourSecondOpen_end_blocked`.** -/
theorem twoColourSecondOpen_end_fails (P : Algo) (hP : TwoColourSearching.OneSearches P)
    {c : Fin (P.extra + 1)} {x r y : Node} {f f' : ZMod 6}
    (h3 : TwoColourBentOpen.Marks P (-1, 0) (1, 0) c)
    (hx : (decision P Fresh.field (TwoColourBentOpen.team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x)
    (h0 : x ≠ (0, 0)) (hr : TwoColourBentOpen.Far r) (hm : TwoColourBentOpen.Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6,
      decision P Fresh.field (TwoColourBentOpen.team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    (hy : (decision P Fresh.field (TwoColourSecondOpen.pose P r (1, 0) ![c, c, 0]) 0 ⟨f', false⟩).2 =
      .toward y) (h1 : y ≠ (1, 0)) : ∃ w : World, w.Admitted ∧ ¬ Solves .exact P w := by
  by_contra hcon
  push Not at hcon
  exact h1 (twoColourSecondOpen_end_blocked P hP hcon h3 hx h0 hr hm hm2 f' y hy)

end MobilityMatters.Survey.BlackHoleSearchAmoebots
