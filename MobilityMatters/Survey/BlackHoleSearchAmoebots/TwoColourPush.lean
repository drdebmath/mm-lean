module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourTurn
public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourClash

@[expose] public section

/-!
# Two colours and the exact goal: the first move of the middle particle, and what a push forces

Hub task #7404 (continues #7395). Model: `ParticleModel.lean`, unchanged, with its declared restrictions
(three particles, no Δ start, "exact" means that every survivor names the black hole), and rotations fixed
for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages.
`Walks P` (`TwoColourExact.lean`): a particle that sees nobody and no boundary expands. *Idle*, *enabled*:
`TwoColourTurn.Idle`. A *push*: a particle expands toward a node on which a living particle stands.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for walkers | `twoColourExact_left_walk` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source: from a straight start with the ends in opposite frames, the middle particle expands in some admissible run, and its first expansion is a push or goes to a node on which an end has stood | `twoColourPush_first` | PROVED (CONDITIONAL: `Walks P`; `P` solves every admitted world; the ends have opposite frames). Every number of colours. No condition on how many ends are enabled |
| not in the source: the stronger claim that this first expansion is always a push | - | NOT PROVED and not refuted without the hypothesis `one` of `twoColourTurn_push` |
| not in the source: a rule that enables both ends, does not push and solves more than one hole for each direction | - | NOT STATED; no such rule was found |
| not in the source: after a push at the start an end is enabled | `twoColourPush_next` | PROVED (CONDITIONAL: `P` solves the two worlds `lineW d (spot 0)`, `lineW d (spot 1)`; the first decision of the middle particle is this push). All frames, walkers and stayers |
| not in the source: configuration and frames of the survivors when the pushed end leaves and dies | `twoColourPush_survivors` | PROVED for every algorithm and all frames (CONDITIONAL: the middle particle first decides on the push; the pushed end then decides to go to `y`, not the origin) |
| not in the source: such a push gives the middle particle a colour other than 0 | `twoColourPush_colour` | PROVED (CONDITIONAL: `Walks P`; `P` solves every admitted world; the two decisions as above) |
| the hypotheses on the two decisions can hold together | `twoColourPush_shover` | PROVED, for a rule that is not claimed to solve anything |

**No survey row is proved here**: `obligation_lb_DiLuna2026Proximity_exact_1` needs `thm4`. No walker that
solves every admitted world is known; if there is none, the theorems with this hypothesis are vacuous, as
Theorem 4 would have it.

## The first expansion (`twoColourPush_first`)

`twoColourTurn_push` (#7395) assumes that for each colour of the middle particle at most one end is enabled.
Here the scheduler lets both ends look, then both move, then the middle particle looks and moves (`beat`).
The ends have opposite frames, so the configuration stays its own image under the half-turn about the middle
particle (`bal`, `ends_round`) until the middle particle expands. Suppose that it never does. A walker that
sees nobody expands, so whenever it looks, an end is within two hops, hence both are (`mid_near`). So nobody
ever comes to a node more than three hops away, and two such places for the hole give the same run; but the
survivors name only one node. So the middle particle expands at some time, toward a node `x`. If nobody has
stood on `x`, the hole can be there. The middle particle dies, the ends are still images of each other, and
by `twin_hole` the hole is the image of itself, hence the origin: a contradiction. So an end stands on `x`,
or one has stood there before.

Compared with `twoColourTurn_push` the hypothesis `one` is gone, and the conclusion has a second case: both
ends leave the start nodes, and the middle particle follows into a node that is known to be free. This case
is open. When the middle particle moves, one of the ends may lose sight of the two others and then walks.

## After a push

A pushing particle stays expanded until the pushed one leaves. So an end must act (`twoColourPush_next`).
If the pushed end leaves for a free node and dies, the survivors stand at distance two on the line of the
start, the hole being next to the one of them that has pushed (`twoColourPush_survivors`). The end that has
not acted has colour 0 and its frame is free, so the scheduler can make the two frames opposite. With equal
colours the hole would be the midpoint, by `twoColourExact_walker_mirror`. So with two colours the push
colours the middle particle 1 (`twoColourPush_colour`). NOT covered: the other end acts first, the pushed
end only recolours, or it pushes back; and pushes later in a run.

No table search was run for this file (item (3) of the task).
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash

namespace TwoColourPush

/-! ## Single events, computed -/

section Events
variable {c : ℕ} {C : Config c} {i : Fin 3} {p x : Node}

theorem mv_go (hi : C.shape i = ⟨p, none⟩) (hx : ∃ d, x = p + dirVec d)
    (h1 : ∀ j, C.alive j = true → ¬ ((C.shape j).head = p ∧ (C.shape j).tail = some x))
    (h2 : ∀ j, C.alive j = true → ¬ ((C.shape j).head = x ∧ (C.shape j).tail = some p)) :
    mvS C i (.toward x) = ⟨p, some x⟩ := by
  have hU : ¬ Used C p x := by
    rintro ⟨j, hj, h | h⟩
    · exact h1 j hj h
    · exact h2 j hj h
  unfold mvS
  rw [hi]
  exact ite_eq_left ⟨hx, hU⟩

theorem mv_stay (hi : C.shape i = ⟨p, none⟩) : mvS C i .stay = ⟨p, none⟩ := by
  unfold mvS
  rw [hi]

theorem mv_in (hi : C.shape i = ⟨p, some x⟩) (h : ∀ j, C.alive j = true → (C.shape j).head ≠ x)
    (a : Silbot.Decision) : mvS C i a = ⟨x, none⟩ := by
  have hF : ¬ Full C x := fun ⟨j, hj, he⟩ => h j hj he
  unfold mvS
  rw [hi]
  exact ite_eq_right hF

theorem mv_block (hi : C.shape i = ⟨p, some x⟩) {j : Fin 3} (hj : C.alive j = true)
    (h : (C.shape j).head = x) (a : Silbot.Decision) : mvS C i a = ⟨p, some x⟩ := by
  have hF : Full C x := ⟨j, hj, h⟩
  unfold mvS
  rw [hi]
  exact ite_eq_left hF

variable {P : Algo} {A : Area} {b : Node} {st : Fin 3 → Node} {o : Fin 3 → LocalOrientation}
  {D : Config (P.extra + 1)} {q : Fin 3 → Option (Decided (P.extra + 1))}

theorem look_at (ha : D.alive i = true) (hq : q i = none) {a : Decided (P.extra + 1)}
    (hd : decision P A D i (o i) = a) :
    stepS P ⟨A, b, st⟩ o ⟨D, q⟩ (.look i) = ⟨D, Function.update q i (some a)⟩ := by
  rw [← hd]
  simp only [stepS]
  exact ite_eq_left ⟨ha, hq⟩

theorem move_at (ha : D.alive i = true) {a : Decided (P.extra + 1)} (hq : q i = some a) {T : Silbot.Shape}
    (hT : mvS D i a.2 = T) :
    stepS P ⟨A, b, st⟩ o ⟨D, q⟩ (.move i) = ⟨⟨Function.update D.shape i T,
      Function.update D.colour i (a.1.getD (D.colour i)), Function.update D.alive i (decide (T.head ≠ b))⟩,
      Function.update q i none⟩ := by
  simp only [stepS, ha, ↓reduceIte, hq, actS, hT]

/-- An atomic turn of a particle, no decision being pending. -/
theorem turn_at (ha : D.alive i = true) {a : Decided (P.extra + 1)} (hd : decision P A D i (o i) = a)
    {T : Silbot.Shape} (hT : mvS D i a.2 = T) :
    stepS P ⟨A, b, st⟩ o (stepS P ⟨A, b, st⟩ o ⟨D, fun _ => none⟩ (.look i)) (.move i) =
      ⟨⟨Function.update D.shape i T, Function.update D.colour i (a.1.getD (D.colour i)),
        Function.update D.alive i (decide (T.head ≠ b))⟩, fun _ => none⟩ := by
  rw [look_at ha rfl hd, move_at ha (Function.update_self ..) hT]
  simp only [Function.update_idem, State.mk.injEq, true_and]
  exact Function.update_eq_self i _

theorem committed (h : (D.shape i).tail ≠ none) (f : LocalOrientation) : decision P A D i f = (none, .stay) :=
  ite_eq_right h

theorem reached_turn {w : World} {s : State (P.extra + 1)} (h : Reached P w o s)
    (h0 : ∀ x, s.pending x = none) (i : Fin 3) :
    Reached P w o (stepS P w o (stepS P w o s (.look i)) (.move i)) := by
  refine (h.step (a := .look i) fun x _ => ⟨fun _ => h0 x, nofun⟩).step fun x hx => ⟨nofun, fun he => ?_⟩
  obtain rfl := Silbot.Event.move.inj he
  have hx' := alive_step hx
  simp only [stepS, hx', h0, and_self, ↓reduceIte, Function.update_self]
  exact nofun

end Events

/-! ## The balanced configurations -/

/-- The middle particle is contracted at the origin; the ends, of equal colour, are images of each other
under the half-turn about it. -/
def bal {c : ℕ} (p : Node) (t : Option Node) (u m : Fin c) : Config c :=
  ⟨![⟨p, t⟩, ⟨0, none⟩, ⟨-p, t.map (- ·)⟩], ![u, m, u], fun _ => true⟩

/-- The end does not stand on the middle particle, and an expanded end points at a neighbour. -/
structure Fit (p : Node) (t : Option Node) : Prop where
  ne : p ≠ 0
  next : ∀ x, t = some x → ∃ d, x = p + dirVec d

theorem step_ne (p : Node) (d : ZMod 6) : p + dirVec d ≠ -p ∧ p + dirVec d ≠ p := by
  have odd : ∀ d, (dirVec d).1 % 2 ≠ 0 ∨ (dirVec d).2 % 2 ≠ 0 := by decide
  refine ⟨fun h => ?_, fun h => Fresh.dirVec_ne d (by simpa using h)⟩
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at h1 h2
  have := odd d
  omega

theorem ne_neg {p : Node} (h : p ≠ 0) : p ≠ -p := by
  intro he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  simp only [Prod.fst_neg, Prod.snd_neg] at h1 h2
  exact h (Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega))

theorem neg_step {p x : Node} (h : ∃ d, x = p + dirVec d) : ∃ d, -x = -p + dirVec d := by
  obtain ⟨d, rfl⟩ := h
  exact ⟨d + 3, by rw [dirVec_add_three]; abel⟩

variable {c : ℕ} {p : Node} {t : Option Node}

theorem bal_sound (hf : Fit p t) (u m : Fin c) : Sound (bal p t u m) := by
  have h1 := ne_neg hf.ne
  have h2 : -p ≠ 0 := neg_ne_zero.2 hf.ne
  refine ⟨fun i j _ _ h => ?_, fun i w h => ?_⟩
  · obtain rfl | rfl | rfl := TwoColourTurn.three i <;> obtain rfl | rfl | rfl := TwoColourTurn.three j
    · rfl
    · exact absurd h hf.ne
    · exact absurd h h1
    · exact absurd h.symm hf.ne
    · rfl
    · exact absurd h.symm h2
    · exact absurd h.symm h1
    · exact absurd h h2
    · rfl
  · obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact hf.next w h
    · exact nomatch h
    · change t.map (- ·) = some w at h
      cases ht : t with
      | none => rw [ht] at h; exact nomatch h
      | some x =>
        rw [ht] at h
        obtain rfl := Option.some.inj h
        exact neg_step (hf.next x ht)

theorem bal_twin (u m : Fin c) : TwinC (halfTurn 0 0 2) (bal p t u m) (bal p t u m) := by
  have e : (halfTurn 0 0 2).π 1 = 1 := by decide
  intro i
  refine ⟨rfl, fun _ => ?_⟩
  obtain rfl | rfl | rfl := TwoColourTurn.three i
  · refine ⟨?_, rfl⟩
    change (⟨-p, t.map (- ·)⟩ : Silbot.Shape) = ⟨0 - p, t.map (0 - ·)⟩
    simp only [zero_sub]
  · rw [e]
    exact ⟨by simp [bal, halfTurn, Motion.sh], rfl⟩
  · refine ⟨?_, rfl⟩
    change (⟨p, t⟩ : Silbot.Shape) = ⟨0 - -p, (t.map (- ·)).map (0 - ·)⟩
    cases t <;> simp

section Round
variable {P : Algo} {A : Area} {o : Fin 3 → LocalOrientation}

/-- **Both ends act together.** The configuration stays balanced; the result does not depend on where
the hole is, as long as no end stands on it. -/
theorem ends_round (hA : ∀ x, A.Has (0 - x) ↔ A.Has x) (ho : CommonChirality o)
    (hopp : (o 2).rot = (o 0).rot + 3) (hf : Fit p t) (u m : Fin (P.extra + 1)) :
    ∃ p' t' u', Fit p' t' ∧ (p' = p ∨ t = some p') ∧ ∀ st b, p' ≠ b → -p' ≠ b →
      stepS P ⟨A, b, st⟩ o (stepS P ⟨A, b, st⟩ o (stepS P ⟨A, b, st⟩ o (stepS P ⟨A, b, st⟩ o
        ⟨bal p t u m, fun _ => none⟩ (.look 0)) (.look 2)) (.move 0)) (.move 2) =
        ⟨bal p' t' u' m, fun _ => none⟩ := by
  obtain ⟨k, a, h0⟩ : ∃ k a, decision P A (bal p t u m) 0 (o 0) = (k, a) := ⟨_, _, rfl⟩
  have h2 : decision P A (bal p t u m) 2 (o 2) = (k, (halfTurn 0 0 2).de a) := by
    have := decision_twin (P := P) (g := halfTurn 0 0 2) hA (bal_sound hf u m) (bal_sound hf u m)
      (bal_twin u m) (i := 0) rfl (o 0).rot
    rw [← oriented (ho 0), h0] at this
    rw [← this, oriented (ho 2), hopp]
    rfl
  -- enough: where each end goes
  have key : ∀ p' t', Fit p' t' → (p' = p ∨ t = some p') → mvS (bal p t u m) 0 a = ⟨p', t'⟩ →
      (∀ k' : Fin 3 → Fin (P.extra + 1), mvS ⟨![⟨p', t'⟩, ⟨0, none⟩, ⟨-p, t.map (- ·)⟩], k', fun _ => true⟩ 2 ((halfTurn 0 0 2).de a) =
        ⟨-p', t'.map (- ·)⟩) →
      ∃ p' t' u', Fit p' t' ∧ (p' = p ∨ t = some p') ∧ ∀ st b, p' ≠ b → -p' ≠ b →
        stepS P ⟨A, b, st⟩ o (stepS P ⟨A, b, st⟩ o (stepS P ⟨A, b, st⟩ o (stepS P ⟨A, b, st⟩ o
          ⟨bal p t u m, fun _ => none⟩ (.look 0)) (.look 2)) (.move 0)) (.move 2) =
          ⟨bal p' t' u' m, fun _ => none⟩ := by
    intro p' t' hf' hp m0 m2
    refine ⟨p', t', k.getD u, hf', hp, fun st b b0 b2 => ?_⟩
    rw [look_at (a := (k, a)) rfl rfl h0, look_at (a := (k, (halfTurn 0 0 2).de a)) rfl rfl h2,
      move_at (a := (k, a)) (T := ⟨p', t'⟩) rfl rfl m0]
    have e : (⟨Function.update (bal p t u m).shape 0 ⟨p', t'⟩,
        Function.update (bal p t u m).colour 0 (k.getD ((bal p t u m).colour 0)),
        Function.update (bal p t u m).alive 0 (decide (p' ≠ b))⟩ : Config (P.extra + 1)) =
        ⟨![⟨p', t'⟩, ⟨0, none⟩, ⟨-p, t.map (- ·)⟩], ![k.getD u, m, u], fun _ => true⟩ := by
      simp only [Config.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> funext j <;> obtain rfl | rfl | rfl := TwoColourTurn.three j <;>
        first | rfl | exact decide_eq_true b0
    simp only at e ⊢
    rw [e, move_at (a := (k, (halfTurn 0 0 2).de a)) (T := ⟨-p', t'.map (- ·)⟩) rfl rfl (m2 _)]
    simp only [State.mk.injEq, bal, Config.mk.injEq]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> funext j <;> obtain rfl | rfl | rfl := TwoColourTurn.three j <;>
      first | rfl | exact decide_eq_true b2
  have n1 := ne_neg hf.ne
  have n2 : -p ≠ 0 := neg_ne_zero.2 hf.ne
  cases ht : t with
  | some x =>
    subst ht
    obtain ⟨d, hx⟩ := hf.next x rfl
    obtain ⟨q1, q2⟩ := step_ne p d
    rw [← hx] at q1 q2
    by_cases h : x = 0
    · subst h
      refine key p (some 0) hf (Or.inl rfl) (mv_block (j := 1) rfl rfl rfl _) fun k' => ?_
      exact mv_block (x := -0) (j := 1) rfl rfl neg_zero.symm _
    · refine key x none ⟨h, nofun⟩ (Or.inr rfl) (mv_in rfl (fun j _ => ?_) _) fun k' =>
        mv_in rfl (fun j _ => ?_) _
      · obtain rfl | rfl | rfl := TwoColourTurn.three j
        · exact q2.symm
        · exact Ne.symm h
        · exact q1.symm
      · obtain rfl | rfl | rfl := TwoColourTurn.three j
        · exact ne_neg h
        · exact (neg_ne_zero.2 h).symm
        · exact fun he => q2 (neg_injective he).symm
  | none =>
    subst ht
    cases a with
    | stay => exact key p none hf (Or.inl rfl) (mv_stay rfl) fun k' => mv_stay rfl
    | toward x =>
      have hx : ∃ d, x = p + dirVec d := toward_next (congrArg Prod.snd h0)
      have hx' := neg_step hx
      obtain ⟨q1, q2⟩ : x ≠ -p ∧ x ≠ p := by
        obtain ⟨d, rfl⟩ := hx; exact step_ne p d
      have hz : (halfTurn 0 0 2).de (.toward x) = .toward (-x) := congrArg _ (zero_sub x)
      refine key p (some x) ⟨hf.ne, fun y hy => by cases hy; exact hx⟩ (Or.inl rfl)
        (mv_go rfl hx (fun j _ => ?_) fun j _ => ?_) fun k' => ?_
      · obtain rfl | rfl | rfl := TwoColourTurn.three j <;> exact fun h => nomatch h.2
      · obtain rfl | rfl | rfl := TwoColourTurn.three j <;> exact fun h => nomatch h.2
      · rw [hz]
        refine mv_go rfl hx' (fun j _ => ?_) fun j _ => ?_
        · obtain rfl | rfl | rfl := TwoColourTurn.three j
          · exact fun h => n1 h.1
          · exact fun h => nomatch h.2
          · exact fun h => nomatch h.2
        · obtain rfl | rfl | rfl := TwoColourTurn.three j
          · exact fun h => q1 (by rw [show p = -x from h.1, neg_neg])
          · exact fun h => nomatch h.2
          · exact fun h => nomatch h.2

/-- The middle particle acts and stays. -/
theorem mid_round {u m : Fin (P.extra + 1)} {k : Option (Fin (P.extra + 1))}
    (h : decision P A (bal p t u m) 1 (o 1) = (k, .stay)) (st : Fin 3 → Node) {b : Node} (hb : (0 : Node) ≠ b) :
    stepS P ⟨A, b, st⟩ o (stepS P ⟨A, b, st⟩ o ⟨bal p t u m, fun _ => none⟩ (.look 1)) (.move 1) =
      ⟨bal p t u (k.getD m), fun _ => none⟩ := by
  rw [turn_at (T := ⟨0, none⟩) rfl h (mv_stay rfl)]
  simp only [State.mk.injEq, bal, Config.mk.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;> obtain rfl | rfl | rfl := TwoColourTurn.three j <;>
    first | rfl | exact decide_eq_true hb

/-- If a walker in the middle stays, both ends are in its range. -/
theorem mid_near (hW : Walks P) (ho : CommonChirality o) (hc : Clear A 0) {u m : Fin (P.extra + 1)}
    (h : (decision P A (bal p t u m) 1 (o 1)).2 = .stay) : Fresh.Box 2 p := by
  by_contra hp
  have far : ∀ x : Node, (x = p ∨ x = -p) → ¬ InN2 0 x := by
    intro x hx hn
    have := inN2_box hn
    apply hp
    rcases hx with rfl | rfl <;>
      simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, Prod.fst_neg,
        Prod.snd_neg] at this ⊢ <;> omega
  have hl : look A (bal p t u m) 1 (o 1) = seesNobody _ := by
    rw [oriented (ho 1)]
    refine look_unseen (fun j _ hj => ?_) rfl hc _
    obtain rfl | rfl | rfl := TwoColourTurn.three j
    · exact far _ (Or.inl rfl)
    · exact absurd rfl hj
    · exact far _ (Or.inr rfl)
  obtain ⟨d, hd⟩ := hW
  have h1 : A.Has ((0 : Node) + dirVec ((o 1).toGlobal d)) := hc.one _
  unfold decision at h
  rw [hl, hd] at h
  rw [ite_eq_left (show ((bal p t u m).shape 1).tail = none from rfl)] at h
  change (if A.Has ((0 : Node) + dirVec ((o 1).toGlobal d)) then _ else _) = _ at h
  rw [ite_eq_left h1] at h
  exact nomatch h

end Round

/-! ## Moving the hole -/

/-- As long as nobody has stood on either place, the hole can be moved without changing the run. -/
theorem go_same {P : Algo} {w : World} {o : Fin 3 → LocalOrientation} {e : ℕ → Silbot.Event (Fin 3)}
    {s : State (P.extra + 1)} (b : Node) (n : ℕ) (hal : ∀ i, (go P w o e s n).cfg.alive i = true)
    (hb : ∀ u ≤ n, ∀ j, ((go P w o e s u).cfg.shape j).head ≠ b) :
    go P ⟨w.area, b, w.start⟩ o e s n = go P w o e s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h0 : ∀ i, (go P w o e s n).cfg.alive i = true := fun i => alive_step (hal i)
    have h1 := hb (n + 1) le_rfl
    rw [go, ih h0 fun u hu => hb u (by omega)]
    rw [go] at hal h1 ⊢
    generalize go P w o e s n = z at h0 h1 hal
    generalize e n = a at h1 hal ⊢
    cases a with
    | idle => rfl
    | look i => rfl
    | move i =>
      simp only [stepS, h0 i, ↓reduceIte] at h1 hal ⊢
      cases hp : z.pending i with
      | none => rfl
      | some a =>
        rw [hp] at h1 hal
        have k1 := h1 i
        have k2 := hal i
        simp only [actS, Function.update_self] at k1 k2 ⊢
        rw [k2, decide_eq_true k1]

/-! ## The worlds -/

/-- The straight start along direction `d`. -/
def line (d : ZMod 6) : Fin 3 → Node := ![-dirVec d, 0, dirVec d]

/-- A large rhombus, symmetric about the origin. -/
def wide (R : ℕ) : Area := OneColourFixedOpp.sy ((R : ℤ) + 40) 0

theorem wide_turn (R : ℕ) (x : Node) : (wide R).Has (0 - x) ↔ (wide R).Has x :=
  OneColourFixedOpp.sy_rot _ 0 x

theorem wide_has {R : ℕ} {x : Node} (h : Fresh.Box (R + 30) x) : (wide R).Has x := by
  simp only [Fresh.Box] at h
  simp only [wide, Area.Has, OneColourFixedOpp.sy, Prod.fst_zero, Prod.snd_zero]
  omega

theorem wide_clear {R : ℕ} {x : Node} (h : Fresh.Box 2 x) : Clear (wide R) x := by
  intro v hv
  apply wide_has
  simp only [Fresh.Box, Prod.fst_add, Prod.snd_add] at h hv ⊢
  omega

theorem line_box (d : ZMod 6) (i : Fin 3) : Fresh.Box 1 (line d i) := by
  have := dirVec_box d
  obtain rfl | rfl | rfl := TwoColourTurn.three i
  · change Fresh.Box 1 (-dirVec d)
    simp only [Fresh.Box, Prod.fst_neg, Prod.snd_neg] at this ⊢; omega
  · change Fresh.Box 1 0; simp [Fresh.Box]
  · exact this

theorem wide_admitted (R : ℕ) (d : ZMod 6) {b : Node} (hb : Fresh.Box 12 b) (hf : ∀ i, line d i ≠ b) :
    (⟨wide R, b, line d⟩ : World).Admitted := by
  have h := TwoColourTurn.spot_admitted d 0
  refine ⟨sy_proper (M := 0) (by simp [Fresh.Box]) (by omega), wide_has (hb.mono (by omega)),
    fun i => wide_has ((line_box d i).mono (by omega)), hf, h.distinct, h.connected, h.not_delta⟩

theorem initial_bal (P : Algo) (A : Area) (b : Node) (d : ZMod 6) :
    initial P ⟨A, b, line d⟩ = ⟨bal (-dirVec d) none 0 0, fun _ => none⟩ := by
  simp only [initial, bal, State.mk.injEq, Config.mk.injEq, and_true]
  constructor <;> funext j <;> obtain rfl | rfl | rfl := TwoColourTurn.three j <;> first | rfl | skip
  change (⟨dirVec d, none⟩ : Silbot.Shape) = ⟨- -dirVec d, none⟩
  rw [neg_neg]

/-! ## The first move of the middle particle -/

/-- The schedule: both ends look, both move, the middle particle looks and moves. -/
abbrev beat : ℕ → Silbot.Event (Fin 3) := cyc 0 2 1

theorem beat_at (n : ℕ) : beat (6 * n) = .look 0 ∧ beat (6 * n + 1) = .look 2 ∧ beat (6 * n + 2) = .move 0 ∧
    beat (6 * n + 3) = .move 2 ∧ beat (6 * n + 4) = .look 1 ∧ beat (6 * n + 5) = .move 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [cyc]
  · simp [cyc, show (6 * n + 1) % 6 = 1 by omega]
  · simp [cyc, show (6 * n + 2) % 6 = 2 by omega]
  · simp [cyc, show (6 * n + 3) % 6 = 3 by omega]
  · simp [cyc, show (6 * n + 4) % 6 = 4 by omega]
  · simp [cyc, show (6 * n + 5) % 6 = 5 by omega]

section First
variable {P : Algo} {o : Fin 3 → LocalOrientation}

theorem beat_plays (w : World) : Plays P w o (initial P w) beat :=
  plays_cyc (by decide) (by decide) (by decide) fun _ _ => rfl

/-- Events other than a move of the middle particle do not change its shape. -/
theorem mid_kept {w : World} {s : State (P.extra + 1)} {a : Silbot.Event (Fin 3)} (h : a ≠ .move 1) :
    (stepS P w o s a).cfg.shape 1 = s.cfg.shape 1 := by
  cases a with
  | idle => rfl
  | look i => simp only [stepS]; split_ifs <;> rfl
  | move i =>
    have hi : (1 : Fin 3) ≠ i := fun he => h (by rw [he])
    simp only [stepS]
    split_ifs
    · cases s.pending i with
      | none => rfl
      | some x => exact Function.update_of_ne hi _ _
    · rfl

/-- The state after `n` rounds and the turn of the ends, while the middle particle has not moved. -/
def Before (P : Algo) (o : Fin 3 → LocalOrientation) (w : World) (n : ℕ) (C : Config (P.extra + 1)) : Prop :=
  go P w o beat (initial P w) (6 * n + 4) = ⟨C, fun _ => none⟩ ∧
    ∀ v ≤ 6 * n + 4, (go P w o beat (initial P w) v).cfg.shape 1 = ⟨0, none⟩

/-- **The middle particle of a walker expands at some time**, if the algorithm wins for two places of the
hole that are more than three hops away. -/
theorem mid_expands (hW : Walks P) (ho : CommonChirality o) (hopp : (o 2).rot = (o 0).rot + 3) (R : ℕ)
    (d : ZMod 6) (hS : ∀ b, b = (0, 5) ∨ b = (0, 6) → Solves .exact P ⟨wide R, b, line d⟩) :
    ∃ n p t u m x, Fit p t ∧ Before P o ⟨wide R, (0, 5), line d⟩ n (bal p t u m) ∧
      (decision P (wide R) (bal p t u m) 1 (o 1)).2 = .toward x := by
  by_contra hcon
  have stuck : ∀ n p t u m, Fit p t → Before P o ⟨wide R, (0, 5), line d⟩ n (bal p t u m) →
      (decision P (wide R) (bal p t u m) 1 (o 1)).2 = .stay := by
    intro n p t u m hf hB
    cases h : (decision P (wide R) (bal p t u m) 1 (o 1)).2 with
    | stay => rfl
    | toward x => exact absurd ⟨n, p, t, u, m, x, hf, hB, h⟩ hcon
  have h0 : Clear (wide R) 0 := wide_clear (by simp [Fresh.Box])
  have inv : ∀ n, ∃ p t u m, Fit p t ∧ Fresh.Box 2 p ∧ (∀ b, b = (0, 5) ∨ b = (0, 6) →
      go P ⟨wide R, b, line d⟩ o beat (initial P ⟨wide R, b, line d⟩) (6 * n) =
        ⟨bal p t u m, fun _ => none⟩) ∧ ∀ v ≤ 6 * n, (go P ⟨wide R, (0, 5), line d⟩ o beat
        (initial P ⟨wide R, (0, 5), line d⟩) v).cfg.shape 1 = ⟨0, none⟩ := by
    intro n
    induction n with
    | zero =>
      refine ⟨-dirVec d, none, 0, 0, ⟨neg_ne_zero.2 (Fresh.dirVec_ne d), nofun⟩,
        (line_box d 0).mono (by norm_num), fun b _ => initial_bal P _ b d, fun v hv => ?_⟩
      obtain rfl : v = 0 := by omega
      rfl
    | succ n ih =>
      obtain ⟨p, t, u, m, hf, hp, hgo, hmid⟩ := ih
      obtain ⟨e0, e1, e2, e3, e4, e5⟩ := beat_at n
      obtain ⟨p', t', u', hf', hp', hr⟩ := ends_round (P := P) (wide_turn R) ho hopp hf u m
      have b3 : Fresh.Box 3 p' := by
        rcases hp' with rfl | h
        · exact hp.mono (by norm_num)
        · obtain ⟨a, rfl⟩ := hf.next p' h
          exact hp.add a
      have off : ∀ b, b = ((0, 5) : Node) ∨ b = (0, 6) → p' ≠ b ∧ -p' ≠ b := by
        intro b hb
        simp only [Fresh.Box] at b3
        constructor <;> rintro he <;> rcases hb with rfl | rfl <;>
          · have := congrArg Prod.snd he
            simp only [Prod.snd_neg] at this
            omega
      have s4 : ∀ b, b = (0, 5) ∨ b = (0, 6) →
          go P ⟨wide R, b, line d⟩ o beat (initial P ⟨wide R, b, line d⟩) (6 * n + 4) =
            ⟨bal p' t' u' m, fun _ => none⟩ := by
        intro b hb
        rw [← hr (line d) b (off b hb).1 (off b hb).2, ← hgo b hb]
        simp only [go, e0, e1, e2, e3]
      have m4 : ∀ v ≤ 6 * n + 4, (go P ⟨wide R, (0, 5), line d⟩ o beat
          (initial P ⟨wide R, (0, 5), line d⟩) v).cfg.shape 1 = ⟨0, none⟩ := by
        intro v hv
        obtain hv | rfl | rfl | rfl | rfl : v ≤ 6 * n ∨ v = 6 * n + 1 ∨ v = 6 * n + 2 ∨ v = 6 * n + 3 ∨
          v = 6 * n + 4 := by omega
        · exact hmid v hv
        all_goals
          simp only [go, e0, e1, e2, e3]
          repeat rw [mid_kept (by simp)]
          exact hmid _ le_rfl
      have hst := stuck n p' t' u' m hf' ⟨s4 _ (Or.inl rfl), m4⟩
      obtain ⟨k, hk⟩ : ∃ k, decision P (wide R) (bal p' t' u' m) 1 (o 1) = (k, .stay) := ⟨_, Prod.ext rfl hst⟩
      have s6 : ∀ b, b = (0, 5) ∨ b = (0, 6) →
          go P ⟨wide R, b, line d⟩ o beat (initial P ⟨wide R, b, line d⟩) (6 * (n + 1)) =
            ⟨bal p' t' u' (k.getD m), fun _ => none⟩ := by
        intro b hb
        rw [← mid_round hk (line d) (b := b) (by rcases hb with rfl | rfl <;> decide), ← s4 b hb]
        change go P _ o beat _ (6 * n + 4 + 1 + 1) = _
        rw [go, go, e4, e5]
      refine ⟨p', t', u', k.getD m, hf', mid_near hW ho h0 hst, s6, fun v hv => ?_⟩
      obtain hv | rfl | rfl : v ≤ 6 * n + 4 ∨ v = 6 * n + 4 + 1 ∨ v = 6 * (n + 1) := by omega
      · exact m4 v hv
      · rw [go, e4, mid_kept (by simp)]; exact m4 _ le_rfl
      · rw [s6 _ (Or.inl rfl)]; rfl
  have win : ∀ b, b = (0, 5) ∨ b = (0, 6) → ∃ T, ∀ v ≥ T, Named P ⟨wide R, b, line d⟩ o
      (go P ⟨wide R, b, line d⟩ o beat (initial P ⟨wide R, b, line d⟩) v) := fun b hb =>
    ((Reached.start (P := P) (w := ⟨wide R, b, line d⟩) (o := o)).good (hS b hb) ho).cyc (by decide)
      (by decide) (by decide) fun _ _ => rfl
  obtain ⟨T, hT⟩ := win _ (Or.inl rfl)
  obtain ⟨T', hT'⟩ := win _ (Or.inr rfl)
  obtain ⟨p, t, u, m, -, -, hgo, -⟩ := inv (T + T')
  have n1 := hT (6 * (T + T')) (by omega)
  have n2 := hT' (6 * (T + T')) (by omega)
  rw [hgo _ (Or.inl rfl)] at n1
  rw [hgo _ (Or.inr rfl)] at n2
  have := (n1.2 0 rfl).symm.trans (n2.2 0 rfl)
  exact absurd (show ((0, 5) : Node) = (0, 6) from Finset.singleton_injective this) (by decide)

/-- The middle particle enters a free node, which is the hole; the ends have not acted meanwhile. -/
theorem mid_dies {p : Node} {t : Option Node} (hf : Fit p t) {u m : Fin (P.extra + 1)} {A : Area}
    {st : Fin 3 → Node} {x : Node}
    (hd : (decision P A (bal p t u m) 1 (o 1)).2 = .toward x) (h1 : x ≠ p) (h2 : x ≠ -p)
    (hr : Reached P ⟨A, x, st⟩ o ⟨bal p t u m, fun _ => none⟩) : x ≠ 0 ∧
    ∃ k, Reached P ⟨A, x, st⟩ o ⟨⟨![⟨p, t⟩, ⟨x, none⟩, ⟨-p, t.map (- ·)⟩], ![u, k, u], ![true, false, true]⟩,
      fun _ => none⟩ := by
  obtain ⟨k, hk⟩ : ∃ k, decision P A (bal p t u m) 1 (o 1) = (k, .toward x) := ⟨_, Prod.ext rfl hd⟩
  have hx : ∃ d, x = 0 + dirVec d := toward_next hd
  have x0 : x ≠ 0 := by
    obtain ⟨d, rfl⟩ := hx
    rw [zero_add]; exact Fresh.dirVec_ne d
  have r2 := reached_turn hr (fun _ => rfl) 1
  rw [turn_at (T := ⟨0, some x⟩) rfl hk (mv_go rfl hx (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact fun h => hf.ne h.1
      · exact fun h => nomatch h.2
      · exact fun h => neg_ne_zero.2 hf.ne h.1) fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact fun h => h1 h.1.symm
      · exact fun h => nomatch h.2
      · exact fun h => h2 h.1.symm)] at r2
  have r4 := reached_turn r2 (fun _ => rfl) 1
  rw [turn_at (a := (none, .stay)) (T := ⟨x, none⟩) (by simpa using x0.symm) (committed (by simp) _)
    (mv_in (p := 0) (by simp) (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact h1.symm
      · exact x0.symm
      · exact h2.symm) _)] at r4
  refine ⟨x0, k.getD m, ?_⟩
  convert r4 using 2
  simp only [Config.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;> obtain rfl | rfl | rfl := TwoColourTurn.three j <;>
    first | rfl | simp [bal]

end First

end TwoColourPush

open TwoColourPush

/-- **A straight start whose ends have opposite frames, without a condition on the ends.** Let `P` be a
walker that solves every admitted world, with any number of colours. In the schedule in which both ends
act together, there is an admitted straight start along `d` and a time at which everybody is alive, the
middle particle has not moved before, it looks, and it decides to expand toward a node `x` such that
* an end stands on `x` (**a push**), or
* an end has stood on `x` before. -/
theorem twoColourPush_first (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (d : ZMod 6) {o : Fin 3 → LocalOrientation} (ho : CommonChirality o)
    (hopp : (o 2).rot = (o 0).rot + 3) :
    ∃ w : World, w.Admitted ∧ w.start = ![-dirVec d, 0, dirVec d] ∧ ∃ r, Admissible P w r ∧ r.orient = o ∧
      ∃ t x, r.ev t = .look 1 ∧
        (∀ i, (states P w r t).cfg.alive i = true ∧ (states P w r t).pending i = none) ∧
        (∀ v ≤ t, (states P w r v).cfg.shape 1 = ⟨0, none⟩) ∧
        (decision P w.area (states P w r t).cfg 1 (o 1)).2 = .toward x ∧
        ((∃ j, j ≠ 1 ∧ ((states P w r t).cfg.shape j).head = x) ∨
          ∃ v < t, ∃ j, j ≠ 1 ∧ ((states P w r v).cfg.shape j).head = x) := by
  obtain ⟨R, hR⟩ := out_bound P
  have adm : ∀ b, b = ((0, 5) : Node) ∨ b = (0, 6) → (⟨wide R, b, line d⟩ : World).Admitted := by
    intro b hb
    refine wide_admitted R d (by rcases hb with rfl | rfl <;> norm_num [Fresh.Box]) fun i he => ?_
    have := line_box d i
    rw [he] at this
    rcases hb with rfl | rfl <;> norm_num [Fresh.Box] at this
  obtain ⟨n, p, t, u, m, x, hf, ⟨hgo, hmid⟩, hd⟩ := mid_expands hW ho hopp R d fun b hb => hS _ (adm b hb)
  let w : World := ⟨wide R, (0, 5), line d⟩
  have hst : ∀ v, states P w ⟨beat, o⟩ v = go P w o beat (initial P w) v := states_go beat
  refine ⟨w, adm _ (Or.inl rfl), rfl, ⟨beat, o⟩, (beat_plays w).admissible ho, rfl, 6 * n + 4, x,
    (beat_at n).2.2.2.2.1, fun i => ?_, fun v hv => ?_, ?_, ?_⟩
  · rw [hst, hgo]; exact ⟨rfl, rfl⟩
  · rw [hst]; exact hmid v hv
  · rw [hst, hgo]; exact hd
  simp only [hst]
  by_contra hno
  push Not at hno
  obtain ⟨no1, no2⟩ := hno
  have x0 : x ≠ 0 := by
    obtain ⟨e, he⟩ := toward_next hd
    change x = 0 + dirVec e at he
    rw [he, zero_add]; exact Fresh.dirVec_ne e
  -- nobody has stood on `x`, so the hole can be there
  have unseen : ∀ v ≤ 6 * n + 4, ∀ j, ((go P w o beat (initial P w) v).cfg.shape j).head ≠ x := by
    intro v hv j
    by_cases hj : j = 1
    · subst hj; rw [hmid v hv]; exact x0.symm
    · rcases Nat.lt_or_ge v (6 * n + 4) with h | h
      · exact no2 v h j hj
      · obtain rfl : v = 6 * n + 4 := by omega
        exact no1 j hj
  have same := go_same x (6 * n + 4) (fun i => by rw [hgo]; rfl) unseen
  rw [hgo] at same
  have r0 : Reached P ⟨wide R, x, line d⟩ o ⟨bal p t u m, fun _ => none⟩ := by
    rw [← same]
    exact Reached.start.plays (beat_plays _) _
  have q1 := no1 0 (by decide)
  have q2 := no1 2 (by decide)
  rw [hgo] at q1 q2
  obtain ⟨-, k, r4⟩ := mid_dies hf hd (Ne.symm q1) (Ne.symm q2) r0
  obtain ⟨r, T, hr, hor, hT⟩ := (reached_iff ho).1 r4
  have bx : Fresh.Box 1 x := by
    obtain ⟨e, he⟩ := toward_next hd
    change x = 0 + dirVec e at he
    rw [he, zero_add]; exact dirVec_box e
  have hx : (⟨wide R, x, line d⟩ : World).Admitted :=
    wide_admitted R d (bx.mono (by norm_num)) fun i => unseen 0 (by omega) i
  have room : ∀ y, Fresh.Box (R + 2 : ℕ) (y - x) → (wide R).Has y := by
    intro y hy
    apply wide_has
    simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub] at hy bx ⊢
    push_cast at hy
    omega
  have key := twin_hole (g := halfTurn 0 0 2) (w := ⟨wide R, x, line d⟩) (w' := ⟨wide R, x, line d⟩) hW hR
    room room hx.distinct hx.distinct (hS _ hx) (hS _ hx) (wide_turn R) hr hr (t := T) (t' := T) (k := 1)
    (by rw [hT]; rfl) ?_ ?_
  · change x = 0 - x at key
    rw [zero_sub] at key
    exact ne_neg x0 key
  · rw [hT]
    refine ⟨fun i => ?_, fun i _ => rfl⟩
    have hb := bal_twin (p := p) (t := t) u m i
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact ⟨rfl, fun _ => hb.2 rfl⟩
    · exact ⟨rfl, fun h => nomatch h⟩
    · exact ⟨rfl, fun _ => hb.2 rfl⟩
  · intro i hi
    rw [hor]
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · change o 2 = _
      rw [oriented (ho 2), hopp]; rfl
    · exact absurd rfl hi
    · change o 0 = ⟨(o 2).rot + 3, false⟩
      rw [oriented (ho 0), hopp]
      congr 1
      generalize (o 0).rot = z
      revert z; decide

/-! ## What a push forces next -/

namespace TwoColourPush

/-- After the push along `d`: the middle particle, of colour `k`, is expanded toward the end on `dirVec d`. -/
def pushed {c : ℕ} (d : ZMod 6) (k : Fin (c + 1)) : Config (c + 1) :=
  ⟨![⟨-dirVec d, none⟩, ⟨0, some (dirVec d)⟩, ⟨dirVec d, none⟩], ![0, k, 0], fun _ => true⟩

section Push
variable {P : Algo} {o : Fin 3 → LocalOrientation} {d : ZMod 6} {A : Area} {b : Node}
  {k : Option (Fin (P.extra + 1))}

theorem initial_row (P : Algo) (A : Area) (b : Node) (d : ZMod 6) :
    initial P ⟨A, b, line d⟩ = ⟨TwoColourTurn.row d 0, fun _ => none⟩ := by
  simp only [initial, TwoColourTurn.row, State.mk.injEq, Config.mk.injEq, and_true]
  constructor <;> funext j <;> obtain rfl | rfl | rfl := TwoColourTurn.three j <;> rfl

theorem neg_dir_ne (d : ZMod 6) : -dirVec d ≠ 0 ∧ dirVec d ≠ 0 ∧ -dirVec d ≠ dirVec d := by
  revert d; decide

/-- The push itself. -/
theorem reached_pushed (hk : decision P A (TwoColourTurn.row d 0) 1 (o 1) = (k, .toward (dirVec d)))
    (hb : (0 : Node) ≠ b) :
    Reached P ⟨A, b, line d⟩ o ⟨pushed d (k.getD 0), fun _ => none⟩ := by
  obtain ⟨n1, n2, -⟩ := neg_dir_ne d
  have r := reached_turn (Reached.start (P := P) (w := ⟨A, b, line d⟩) (o := o)) (fun _ => rfl) 1
  rw [initial_row, turn_at (T := ⟨0, some (dirVec d)⟩) rfl hk (mv_go rfl ⟨d, (zero_add _).symm⟩ (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j <;> exact fun h => nomatch h.2) fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j <;> exact fun h => nomatch h.2)] at r
  convert r using 2
  simp only [pushed, Config.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;> obtain rfl | rfl | rfl := TwoColourTurn.three j <;>
    first | rfl | exact (decide_eq_true hb).symm

/-- If both ends are idle after the push, a round changes nothing. -/
theorem pushed_round {m : Fin (P.extra + 1)} (hb : ∀ i, line d i ≠ b)
    (h0 : TwoColourTurn.Idle P A (pushed d m) 0 (o 0)) (h2 : TwoColourTurn.Idle P A (pushed d m) 2 (o 2))
    (i : Fin 3) : stepS P ⟨A, b, line d⟩ o (stepS P ⟨A, b, line d⟩ o ⟨pushed d m, fun _ => none⟩ (.look i))
      (.move i) = ⟨pushed d m, fun _ => none⟩ := by
  obtain ⟨a, ha⟩ : ∃ a, decision P A (pushed d m) i (o i) = a := ⟨_, rfl⟩
  have hT : mvS (pushed d m) i a.2 = (pushed d m).shape i ∧
      a.1.getD ((pushed d m).colour i) = (pushed d m).colour i := by
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · rw [← ha, h0.1]; exact ⟨mv_stay rfl, h0.2⟩
    · rw [committed (show ((pushed d m).shape 1).tail ≠ none from nofun)] at ha
      subst ha
      exact ⟨mv_block (j := 2) rfl rfl rfl _, rfl⟩
    · rw [← ha, h2.1]; exact ⟨mv_stay rfl, h2.2⟩
  have hh : ((pushed d m).shape i).head ≠ b := by
    have := hb i
    obtain rfl | rfl | rfl := TwoColourTurn.three i <;> exact this
  rw [turn_at rfl ha hT.1, hT.2, Function.update_eq_self, Function.update_eq_self,
    show decide (((pushed d m).shape i).head ≠ b) = (pushed d m).alive i from decide_eq_true hh,
    Function.update_eq_self]

end Push

end TwoColourPush

/-- **After a push an end must act.** All frames, every number of colours, walkers and stayers. If the
first decision of the middle particle is to push the end on `dirVec d`, and `P` solves the two worlds
`lineW d (spot 0)` and `lineW d (spot 1)`, then in the pushed configuration one of the ends is enabled. (The
middle particle is committed: it stays expanded until the pushed end leaves.) -/
theorem twoColourPush_next (P : Algo) (d : ZMod 6)
    (hS : ∀ m, Solves .exact P (TwoColourTurn.lineW d (TwoColourTurn.spot m)))
    {o : Fin 3 → LocalOrientation} (ho : CommonChirality o) {k : Option (Fin (P.extra + 1))}
    (hk : decision P Fresh.field (TwoColourTurn.row d 0) 1 (o 1) = (k, .toward (dirVec d))) :
    ¬ TwoColourTurn.Idle P Fresh.field (pushed d (k.getD 0)) 0 (o 0) ∨
      ¬ TwoColourTurn.Idle P Fresh.field (pushed d (k.getD 0)) 2 (o 2) := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨h0, h2⟩ := hcon
  have key : ∀ m, candidates P Fresh.field (pushed d (k.getD 0)) 0 (o 0) = {TwoColourTurn.spot m} := by
    intro m
    have hb : ∀ i, line d i ≠ TwoColourTurn.spot m := by
      intro i
      have := TwoColourTurn.spot_free d m i
      obtain rfl | rfl | rfl := TwoColourTurn.three i <;> exact this
    let w : World := ⟨Fresh.field, TwoColourTurn.spot m, line d⟩
    have hr : Reached P w o ⟨pushed d (k.getD 0), fun _ => none⟩ := reached_pushed hk (hb 1)
    -- one particle after the other
    let e : ℕ → Silbot.Event (Fin 3) :=
      (turns (fun n => ⟨n % 3, Nat.mod_lt _ (by decide)⟩) o).ev
    have ev0 : ∀ n, e (2 * n) = .look ⟨n % 3, Nat.mod_lt _ (by decide)⟩ := fun n => by simp [e, turns]
    have ev1 : ∀ n, e (2 * n + 1) = .move ⟨n % 3, Nat.mod_lt _ (by decide)⟩ := fun n => by
      have h1 : (2 * n + 1) / 2 = n := by omega
      simp [e, turns, h1]
    have still : ∀ n, go P w o e ⟨pushed d (k.getD 0), fun _ => none⟩ (2 * n) =
        ⟨pushed d (k.getD 0), fun _ => none⟩ := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        change stepS P w o (stepS P w o (go P w o e _ (2 * n)) (e (2 * n))) (e (2 * n + 1)) = _
        rw [ih, ev0, ev1]
        exact pushed_round hb h0 h2 _
    obtain ⟨T, hT⟩ := hr.good (show Solves .exact P w from hS m) ho e (fun n x _ => by
      obtain ⟨n, rfl | rfl⟩ : ∃ q, n = 2 * q ∨ n = 2 * q + 1 := ⟨n / 2, by omega⟩
      · rw [ev0, still]; exact ⟨fun _ => rfl, nofun⟩
      · rw [ev1, go, still, ev0]
        refine ⟨nofun, fun he => ?_⟩
        obtain rfl := Silbot.Event.move.inj he
        rw [look_at rfl rfl rfl]
        simp) fun x n => by
      have hx : (⟨(3 * n + x.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = x := by
        have := x.isLt
        exact Fin.ext (by simp only; omega)
      exact ⟨⟨2 * (3 * n + x.val), by omega, by rw [ev0, hx]⟩, 2 * (3 * n + x.val) + 1, by omega, by rw [ev1, hx]⟩
    have := (hT (2 * T) (by omega)).2 0
    rw [still] at this
    exact this rfl
  exact absurd (Finset.singleton_injective ((key 0).symm.trans (key 1))) (by decide)

/-- **The survivors after a push.** The middle particle pushes the end on `dirVec d`, and this end, when it
sees the pushed configuration, goes to a free node `y`, which is the hole. Then, for all frames, an
admissible run reaches the state in which the other end is still at `-dirVec d`, with colour 0, and the
middle particle is contracted at `dirVec d`, with the colour it took at the push; the pushed end is dead. -/
theorem twoColourPush_survivors (P : Algo) (d : ZMod 6) {A : Area} {y : Node} (hy : y ≠ 0)
    {o : Fin 3 → LocalOrientation} (ho : CommonChirality o) {k : Option (Fin (P.extra + 1))}
    (hk : decision P A (TwoColourTurn.row d 0) 1 (o 1) = (k, .toward (dirVec d)))
    (h2 : (decision P A (pushed d (k.getD 0)) 2 (o 2)).2 = .toward y) :
    ∃ r t, Admissible P ⟨A, y, ![-dirVec d, 0, dirVec d]⟩ r ∧ r.orient = o ∧
      ∃ k', states P ⟨A, y, ![-dirVec d, 0, dirVec d]⟩ r t =
        ⟨⟨![⟨-dirVec d, none⟩, ⟨dirVec d, none⟩, ⟨y, none⟩], ![0, k.getD 0, k'], ![true, true, false]⟩,
          fun _ => none⟩ := by
  obtain ⟨n1, n2, n3⟩ := neg_dir_ne d
  obtain ⟨k2, hk2⟩ : ∃ k2, decision P A (pushed d (k.getD 0)) 2 (o 2) = (k2, .toward y) := ⟨_, Prod.ext rfl h2⟩
  have hn : ∃ e, y = dirVec d + dirVec e := toward_next h2
  obtain ⟨y1, y2⟩ : y ≠ -dirVec d ∧ y ≠ dirVec d := by
    obtain ⟨e, rfl⟩ := hn; exact step_ne _ e
  have r2 := reached_pushed (b := y) hk hy.symm
  -- the pushed end expands
  have r4 := reached_turn r2 (fun _ => rfl) 2
  rw [turn_at (T := ⟨dirVec d, some y⟩) rfl hk2 (mv_go rfl hn (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact fun h => nomatch h.2
      · exact fun h => n2 h.1.symm
      · exact fun h => nomatch h.2) fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact fun h => nomatch h.2
      · exact fun h => hy h.1.symm
      · exact fun h => nomatch h.2)] at r4
  -- it enters the hole
  have r6 := reached_turn r4 (fun _ => rfl) 2
  rw [turn_at (a := (none, .stay)) (T := ⟨y, none⟩) (by simpa using y2.symm) (committed (by simp) _)
    (mv_in (p := dirVec d) (by simp) (fun j _ => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact y1.symm
      · exact hy.symm
      · exact y2.symm) _)] at r6
  -- the middle particle takes its place
  have r8 := reached_turn r6 (fun _ => rfl) 1
  rw [turn_at (a := (none, .stay)) (T := ⟨dirVec d, none⟩) rfl (committed (by simp [pushed]) _)
    (mv_in (p := 0) rfl (fun j hj => by
      obtain rfl | rfl | rfl := TwoColourTurn.three j
      · exact n3
      · exact n2.symm
      · simp at hj) _)] at r8
  obtain ⟨r, t, hr, hor, ht⟩ := (reached_iff ho).1 r8
  refine ⟨r, t, hr, hor, k2.getD 0, ht.trans ?_⟩
  simp only [State.mk.injEq, and_true, Config.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;> obtain rfl | rfl | rfl := TwoColourTurn.three j <;>
    first | rfl | simp [pushed, y2.symm]

namespace TwoColourPush

/-- The middle of a row pushes in its direction 0 and takes colour 1; a particle that is pushed goes on. -/
def shover : Algo := ⟨1, fun v => if v.near 0 = .contracted 0 ∧ v.near 3 = .contracted 0 then (some 1, .expand 0)
  else if v.near 3 = .expanded 1 (some 0) then (none, .expand 0) else (none, .stay), fun _ => ∅⟩

end TwoColourPush

/-- The two hypotheses of `twoColourPush_survivors` on the decisions can hold together, with two colours. -/
theorem twoColourPush_shover : shover.colours = 2 ∧
    decision shover Fresh.field (TwoColourTurn.row (n := 1) 0 0) 1 ⟨0, false⟩ = (some 1, .toward (dirVec 0)) ∧
    (decision shover Fresh.field (pushed (c := 1) 0 1) 2 ⟨0, false⟩).2 = .toward (2, 0) := by
  decide +kernel

/-- **A push must change the colour of the middle particle**, if the pushed end then leaves for a free
node. Let `P` be a walker that solves every admitted world. If the middle particle, in some frame, first
decides to push the end on `dirVec d`, and this end, in some frame, decides in the pushed configuration to
expand toward a node other than the origin, then the push gives the middle particle a colour other than 0. -/
theorem twoColourPush_colour (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (d ρ ρ' : ZMod 6) {k : Option (Fin (P.extra + 1))}
    (hk : decision P Fresh.field (TwoColourTurn.row d 0) 1 ⟨ρ, false⟩ = (k, .toward (dirVec d))) {y : Node}
    (hy : y ≠ 0) (h2 : (decision P Fresh.field (pushed d (k.getD 0)) 2 ⟨ρ', false⟩).2 = .toward y) :
    k.getD 0 ≠ 0 := by
  intro h0
  obtain ⟨R, key⟩ := twoColourExact_walker_mirror P hW
  let o : Fin 3 → LocalOrientation := ![⟨ρ + 3, false⟩, ⟨ρ, false⟩, ⟨ρ', false⟩]
  have ho : CommonChirality o := fun i => by obtain rfl | rfl | rfl := TwoColourTurn.three i <;> rfl
  have cl : ∀ x, Fresh.Box 1 x → Clear Fresh.field x := by
    intro x hx v hv
    apply Fresh.Box.has
    simp only [Fresh.Box, Prod.fst_add, Prod.snd_add] at hx hv ⊢
    omega
  have b0 : Fresh.Box 1 (0 : Node) := line_box d 1
  have b2 := dirVec_box d
  have hk' : decision P (wide R) (TwoColourTurn.row d 0) 1 (o 1) = (k, .toward (dirVec d)) := by
    rw [← hk]
    exact decision_clear P (wide_clear (b0.mono (by norm_num))) (cl 0 b0) _
  have h2' : (decision P (wide R) (pushed d (k.getD 0)) 2 (o 2)).2 = .toward y := by
    rw [← h2]
    exact congrArg Prod.snd (decision_clear P (wide_clear (b2.mono (by norm_num))) (cl _ b2) _)
  obtain ⟨e, he⟩ : ∃ e, y = dirVec d + dirVec e := toward_next h2
  obtain ⟨y1, y2⟩ : y ≠ -dirVec d ∧ y ≠ dirVec d := by rw [he]; exact step_ne _ e
  have by2 : Fresh.Box 2 y := by rw [he]; exact b2.add e
  have hw : (⟨wide R, y, line d⟩ : World).Admitted := by
    refine wide_admitted R d (by2.mono (by norm_num)) fun i => ?_
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact y1.symm
    · exact hy.symm
    · exact y2.symm
  obtain ⟨r, t, hr, hor, k', ht⟩ := twoColourPush_survivors P d hy ho hk' h2'
  have hm := key _ hw (hS _ hw) (fun x hx => wide_has (by
      change Fresh.Box R (x - y) at hx
      simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub] at hx by2 ⊢
      omega)) 1 0 2 (by decide) (by decide) (by decide) (dirVec d) (-dirVec d)
    (fun x => by rw [add_neg_cancel]; exact wide_turn R x) r hr (by rw [hor]; rfl) t
    (by change (states P ⟨wide R, y, ![-dirVec d, 0, dirVec d]⟩ r t).cfg.alive 2 = _; rw [ht]; rfl)
    (by change (states P ⟨wide R, y, ![-dirVec d, 0, dirVec d]⟩ r t).cfg.alive 1 = _; rw [ht]; rfl)
    (by change (states P ⟨wide R, y, ![-dirVec d, 0, dirVec d]⟩ r t).cfg.alive 0 = _; rw [ht]; rfl)
    (by change (states P ⟨wide R, y, ![-dirVec d, 0, dirVec d]⟩ r t).cfg.shape 1 = _; rw [ht]; rfl)
    (by change (states P ⟨wide R, y, ![-dirVec d, 0, dirVec d]⟩ r t).cfg.shape 0 = _; rw [ht]; rfl)
    (by change (states P ⟨wide R, y, ![-dirVec d, 0, dirVec d]⟩ r t).cfg.colour 1 =
          (states P ⟨wide R, y, ![-dirVec d, 0, dirVec d]⟩ r t).cfg.colour 0
        rw [ht]; exact h0)
    (by change (states P ⟨wide R, y, ![-dirVec d, 0, dirVec d]⟩ r t).pending 1 = _; rw [ht])
    (by change (states P ⟨wide R, y, ![-dirVec d, 0, dirVec d]⟩ r t).pending 0 = _; rw [ht])
  rw [add_neg_cancel] at hm
  exact ne_neg hy (eq_neg_of_add_eq_zero_left hm)

end MobilityMatters.Survey.BlackHoleSearchAmoebots
