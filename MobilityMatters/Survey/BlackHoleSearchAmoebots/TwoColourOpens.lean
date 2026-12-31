module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourClash

@[expose] public section

/-!
# Two-colour stayers and the exact goal: ends that enter a free node after a change of colour

Hub task #7403 (continues #7394). Model: `ParticleModel.lean`, unchanged, with its declared restrictions
(three particles, no Δ start, "exact" means that every survivor names the black hole), and rotations fixed
for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages. A *stayer* is a rule
in which a particle that sees nobody and no boundary does not expand. *Case (1)* of the brief: on a
straight start an end enters a free node while the middle and the other end differ in colour (the first
part of `Opens` in `TwoColourClash.lean`).

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| row `obligation_lb_DiLuna2026Proximity_exact_1` | - | NOT PROVED here: it needs `thm4` |
| not in the source: one pair of survivors, two holes | `TwoColourOpens.second_search` | PROVED. Hypotheses: `P` solves both worlds; they have the same area and different holes, with distinct start nodes; common chirality; the rotations differ at the first victim `i` only; both runs reach the same configuration (`Reached`), and there `i` is about to enter the hole of its world (`Entry`) |
| not in the source: settled survivors, one hole | `TwoColourOpens.Settled.one_hole` | PROVED (CONDITIONAL: `Settled P`; otherwise the hypotheses of `second_search`, without "different holes") |
| not in the source: a class of case (1) that fails | `twoColourOpens_compass_fails` | PROVED (CONDITIONAL: `Settled P`; for some rotation `g` the middle of the straight start takes a colour `c`; then the end goes to two different free nodes in the rotations `f` and `f'`) |
| not in the source: that class is not empty | `TwoColourOpens.fan_settled`, `TwoColourOpens.fan_fails` | PROVED. `fan` never names a node, so it fails the exact goal in any case: it shows only that the hypotheses can hold together |
| not in the source: a stayer of case (1) that solves six worlds | `twoColourOpens_opener` | PROVED for the worlds `lane d` (`TwoColourWalkers.lean`) only, all rotations and schedules |
| case (1) in general; case (2), somebody expands toward an occupied node; case (3), stayers with a reached clash | - | NOT PROVED, and not stated here |

The conditional theorems hold for any number of colours.  `second_search` asks for neither a stayer nor the
absence of clashes.  `Settled` is a strong hypothesis: with exactly two survivors, both contracted, nobody
expands, whether the other is in sight or not, so it rules out a clash of two survivors and every rule
whose survivors go on searching.  **No survey row is proved here, and Theorem 4 is not refuted here.**

## Two holes for one pair of survivors

The first victim takes its compass with it. Suppose the adversary turns only the compass of the end that
enters the free node, and the end then goes to `x'` instead of `x`. With the hole at `x`, or at `x'`, the
two survivors are the same: same nodes, same colours, same rotations. Until one of them dies or stands on
the other hole, the two runs cannot be told apart, and at the end they would name the same node. So one of
the two must happen in every continuation (`second_search`). If two survivors only recolour (`Settled`),
it cannot happen, so the target of the first victim must not depend on its compass.

What is left of case (1): rules whose survivors go on searching, and rules in which the target does not
depend on the compass. For the second kind the first death gives no contradiction by itself: `opener`.

## The stayer `opener`

It is `relay` of `TwoColourWalkers.lean`, except that a particle that sees nobody stays. The middle of the
straight start takes colour 1, and then each end goes straight away from it. It has no clash and is not
hasty, so the accepted theorems about stayers do not apply to it. In the worlds `lane d` (straight start in
direction `d` in the rhombus with 25 nodes on each side, hole on the next node of the line) nobody ever
sees nobody, so its runs are those of `relay` (`opener_states`), and it solves them. Nothing is claimed for
other holes or starts.

## A blocked expansion is not undone

A particle that expands toward an occupied node stays expanded until the node is free (commitment,
pp. 3-4; `mvS`). So the adversary cannot treat such an expansion, or the loser of a clash, as if nothing
had happened, and cases (2) and (3) do not reduce to case (1) in this way. `swap` in `TwoColourExact.lean`
uses exactly this.

## Search (no evidence for the row)

`ownscratch/lane6/t7403`, `cadical` with failed runs added as clauses, the open plane without boundary,
particles that act in any order with stale decisions; a rule that walks off is not counted as failing.
* Pairs of survivors of different colours next to each other, all 36 rotations, two possible holes next to
  the dead end: tables were found for some pairs of holes, the others were not decided.
* Three particles from the straight or bent start, rules without a clash and without a decision toward an
  occupied node: not decided.
The runs for pairs treated a blocked expansion as undone, which is wrong in the model, so they say
nothing about rules with such expansions.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace TwoColourOpens

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash

/-! ## The first death, from any reached state -/

section Fall
variable {P : Algo} {w w' : World} {o o' : Fin 3 → LocalOrientation} {i : Fin 3}

/-- Particle `i` looks and expands, then looks and contracts. Nobody else acts. -/
def fall (P : Algo) (w : World) (o : Fin 3 → LocalOrientation) (i : Fin 3) (s : State (P.extra + 1)) :
    State (P.extra + 1) :=
  stepS P w o (stepS P w o (stepS P w o (stepS P w o s (.look i)) (.move i)) (.look i)) (.move i)

/-- All three particles are alive and contracted, no decision is pending, and `i` decides to expand toward
the hole. The two others may have any colours. -/
structure Entry (P : Algo) (w : World) (o : Fin 3 → LocalOrientation) (i : Fin 3)
    (s : State (P.extra + 1)) : Prop where
  live : ∀ m, s.cfg.alive m = true
  flat : ∀ m, (s.cfg.shape m).tail = none
  idle : ∀ m, s.pending m = none
  free : ∀ m, (s.cfg.shape m).head ≠ w.hole
  goes : (decision P w.area s.cfg i (o i)).2 = .toward w.hole

/-- `i` dies, and nothing else changes. -/
theorem Entry.fall {s : State (P.extra + 1)} (h : Entry P w o i s) (hr : Reached P w o s) :
    Reached P w o (fall P w o i s) ∧ (fall P w o i s).cfg.alive i = false ∧
    (∀ m, m ≠ i → (fall P w o i s).cfg.alive m = true ∧ (fall P w o i s).cfg.shape m = s.cfg.shape m ∧
      (fall P w o i s).cfg.colour m = s.cfg.colour m) ∧ ∀ m, (fall P w o i s).pending m = none := by
  obtain ⟨hal, hfl, hpe, hfr, hdec⟩ := h
  have hsh : ∀ m, s.cfg.shape m = ⟨(s.cfg.shape m).head, none⟩ := fun m => by rw [← hfl m]
  obtain ⟨c, a, hca⟩ : ∃ c a, decision P w.area s.cfg i (o i) = (c, a) := ⟨_, _, rfl⟩
  have hx := toward_next hdec
  rw [hca] at hdec
  obtain rfl : a = .toward w.hole := hdec
  unfold TwoColourOpens.fall
  have r1 := hr.step (a := .look i) (fun x _ => ⟨fun _ => hpe x, nofun⟩)
  have e1 : stepS P w o s (.look i) = ⟨s.cfg, Function.update s.pending i (some (c, .toward w.hole))⟩ := by
    simp only [stepS]; rw [ite_eq_left ⟨hal i, hpe i⟩, hca]
  rw [e1] at r1 ⊢
  have r2 := r1.step (a := .move i) (by
    intro x _
    refine ⟨nofun, fun he => ?_⟩
    obtain rfl := Silbot.Event.move.inj he
    simp)
  have m1 : mvS s.cfg i (.toward w.hole) = ⟨(s.cfg.shape i).head, some w.hole⟩ := by
    have hu : ¬ Used s.cfg (s.cfg.shape i).head w.hole := by
      rintro ⟨m, -, h | h⟩ <;> rw [hfl m] at h <;> exact nomatch h.2
    unfold mvS
    rw [hfl i]
    simp only
    rw [ite_eq_left ⟨hx, hu⟩]
  have e2 : stepS P w o ⟨s.cfg, Function.update s.pending i (some (c, .toward w.hole))⟩ (.move i) =
      ⟨actS s.cfg w.hole i (c, .toward w.hole), s.pending⟩ := by
    simp only [stepS, hal i, ↓reduceIte, Function.update_self, State.mk.injEq, true_and,
      Function.update_idem]
    rw [← hpe i, Function.update_eq_self]
  rw [e2] at r2 ⊢
  generalize hS2 : actS s.cfg w.hole i (c, .toward w.hole) = S at r2 ⊢
  have a2 : S.shape i = ⟨(s.cfg.shape i).head, some w.hole⟩ := by
    rw [← hS2]; simp only [actS, m1, Function.update_self]
  have a1 : S.alive i = true := by
    rw [← hS2]; simp only [actS, m1, Function.update_self]; simpa using hfr i
  have a3 : ∀ m, m ≠ i → S.alive m = true ∧ S.shape m = s.cfg.shape m ∧ S.colour m = s.cfg.colour m := by
    intro m hm
    rw [← hS2]; simp only [actS, Function.update_of_ne hm]; exact ⟨hal m, trivial, trivial⟩
  have r3 := r2.step (a := .look i) (fun x _ => ⟨fun _ => hpe x, nofun⟩)
  have e3 : stepS P w o ⟨S, s.pending⟩ (.look i) =
      ⟨S, Function.update s.pending i (some (none, .stay))⟩ := by
    have : decision P w.area S i (o i) = (none, .stay) := by unfold decision; rw [a2]; simp
    simp only [stepS]; rw [ite_eq_left ⟨a1, hpe i⟩, this]
  rw [e3] at r3 ⊢
  have r4 := r3.step (a := .move i) (by
    intro x _
    refine ⟨nofun, fun he => ?_⟩
    obtain rfl := Silbot.Event.move.inj he
    simp)
  have m2 : mvS S i .stay = ⟨w.hole, none⟩ := by
    have hn : ¬ Full S w.hole := by
      rintro ⟨m, -, h⟩
      by_cases hm : m = i
      · subst hm; rw [a2] at h; exact hfr m h
      · rw [(a3 m hm).2.1] at h; exact hfr m h
    unfold mvS
    rw [a2]
    simp only [hn, ↓reduceIte]
  have e4 : stepS P w o ⟨S, Function.update s.pending i (some (none, .stay))⟩ (.move i) =
      ⟨actS S w.hole i (none, .stay), s.pending⟩ := by
    simp only [stepS, a1, ↓reduceIte, Function.update_self, State.mk.injEq, true_and,
      Function.update_idem]
    rw [← hpe i, Function.update_eq_self]
  rw [e4] at r4 ⊢
  refine ⟨r4, by simp only [actS, m2, Function.update_self]; simp, fun m hm => ?_, hpe⟩
  simp only [actS, Function.update_of_ne hm]; exact a3 m hm

/-! ## Two holes for one pair of survivors -/

theorem rest_de (a : Silbot.Decision) : rest.de a = a := by cases a <;> rfl

theorem rest_sh (S : Silbot.Shape) : rest.sh S = S := by
  obtain ⟨h, t⟩ := S
  cases t <;> rfl

theorem rest_evt (e : Silbot.Event (Fin 3)) : rest.evt e = e := by cases e <;> rfl

/-- The living particles are the same in both states, in two worlds with the same area. As long as the two
survivors live in the first world and stay off the hole of the second one, this remains so. -/
theorem same_step (ha : w'.area = w.area) (ho : CommonChirality o) (hO : ∀ m, m ≠ i → o' m = o m)
    {s s' : State (P.extra + 1)} (hs : Sound s.cfg) (hs' : Sound s'.cfg) (tw : Twin rest s s')
    (hi : s.cfg.alive i = false) (e : Silbot.Event (Fin 3))
    (h : ∀ m, m ≠ i → (stepS P w o s e).cfg.alive m = true ∧
      ((stepS P w o s e).cfg.shape m).head ≠ w'.hole) :
    Twin rest (stepS P w o s e) (stepS P w' o' s' e) := by
  have hi' : s'.cfg.alive i = false := (tw.1 i).1.trans hi
  have key := step_twin (P := P) (g := rest) (w := w) (w' := w') (o := o) (o' := o')
    (fun x => by rw [ha]; rfl) hs hs' tw ho (fun m hm => by
      have hne : m ≠ i := by rintro rfl; rw [hi] at hm; exact nomatch hm
      change o' m = ⟨(o m).rot + 0, false⟩
      rw [hO m hne, add_zero, ← ho m]) e
  rw [rest_evt] at key
  refine key fun m => ?_
  change (stepS P w' o' s' e).cfg.alive m = _
  by_cases hm : m = i
  · subst hm
    have h1 : (stepS P w o s e).cfg.alive m = false := by
      by_contra hc
      have := alive_step (Bool.not_eq_false _ ▸ hc)
      rw [hi] at this; exact nomatch this
    have h2 : (stepS P w' o' s' e).cfg.alive m = false := by
      by_contra hc
      have := alive_step (Bool.not_eq_false _ ▸ hc)
      rw [hi'] at this; exact nomatch this
    rw [h1, h2]
  · obtain ⟨h1, h2⟩ := h m hm
    rw [h1]
    have b1 : s.cfg.alive m = true := alive_step h1
    have b2 : s'.cfg.alive m = true := (tw.1 m).1.trans b1
    cases e with
    | idle => exact b2
    | look k => simp only [stepS]; split_ifs <;> exact b2
    | move k =>
      simp only [stepS]
      split_ifs with hk
      swap
      · exact b2
      cases hp : s'.pending k with
      | none => exact b2
      | some a =>
        by_cases hkm : m = k
        · subst hkm
          have hp' : s.pending m = some a := by
            have := tw.2 m b1
            change s'.pending m = _ at this
            rw [hp] at this
            cases hq : s.pending m with
            | none => rw [hq] at this; exact nomatch this
            | some b =>
              rw [hq] at this
              simp only [Option.map_some, rest_de] at this
              exact this.symm
          simp only [stepS, b1, ↓reduceIte, hp', actS, Function.update_self] at h2
          have := mvS_twin tw.1 b1 a.2
          rw [rest_de, rest_sh] at this
          change mvS s'.cfg m a.2 = _ at this
          simp only [actS, Function.update_self, this]
          simpa using h2
        · simp only [actS, Function.update_of_ne hkm]; exact b2

/-- **Two holes for one pair of survivors.** The worlds `w` and `w'` differ in the hole only, the rotations
`o` and `o'` differ at `i` only. Both runs reach the same configuration, and there `i` enters the hole of
its world. So the compass of `i` decides which hole it finds, and the survivors are the same. Then in
every continuation in `w` one of the two survivors dies too, or stands on the hole of `w'` at some time.
Any number of colours, no condition on lone particles or on clashes. -/
theorem second_search (hS : Solves .exact P w) (hS' : Solves .exact P w') (ha : w'.area = w.area)
    (hb : w'.hole ≠ w.hole) (hw : Function.Injective w.start) (hw' : Function.Injective w'.start)
    (ho : CommonChirality o) (ho' : CommonChirality o') (hO : ∀ m, m ≠ i → o' m = o m)
    {s s' : State (P.extra + 1)} (hr : Reached P w o s) (hr' : Reached P w' o' s') (hc : s'.cfg = s.cfg)
    (h : Entry P w o i s) (h' : Entry P w' o' i s') {e : ℕ → Silbot.Event (Fin 3)}
    (he : Plays P w o (fall P w o i s) e) :
    ∃ n m, m ≠ i ∧ ((go P w o e (fall P w o i s) n).cfg.alive m = false ∨
      ((go P w o e (fall P w o i s) n).cfg.shape m).head = w'.hole) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r1, a1, b1, c1⟩ := h.fall hr
  obtain ⟨r2, a2, b2, c2⟩ := h'.fall hr'
  generalize fall P w o i s = t at he hcon r1 a1 b1 c1
  generalize fall P w' o' i s' = t' at r2 a2 b2 c2
  have tw0 : Twin rest t t' := by
    refine ⟨fun m => ?_, fun m _ => ?_⟩
    · change t'.cfg.alive m = _ ∧ (_ → t'.cfg.shape m = _ ∧ t'.cfg.colour m = _)
      by_cases hm : m = i
      · subst hm; rw [a1, a2]; exact ⟨rfl, nofun⟩
      · obtain ⟨p1, p2, p3⟩ := b1 m hm
        obtain ⟨q1, q2, q3⟩ := b2 m hm
        rw [p1, p2, p3, q1, q2, q3, hc, rest_sh]
        exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
    · change t'.pending m = _
      rw [c1, c2]; rfl
  have dead : ∀ n, (go P w o e t n).cfg.alive i = false := by
    intro n
    induction n with
    | zero => exact a1
    | succ n ih =>
      by_contra hx
      have := alive_step (Bool.not_eq_false _ ▸ hx : (stepS P w o _ _).cfg.alive i = true)
      rw [ih] at this; exact nomatch this
  have s1 : ∀ n, Sound (go P w o e t n).cfg := by
    intro n
    induction n with
    | zero => exact r1.sound hw ho
    | succ n ih => exact ih.step _
  have s2 : ∀ n, Sound (go P w' o' e t' n).cfg := by
    intro n
    induction n with
    | zero => exact r2.sound hw' ho'
    | succ n ih => exact ih.step _
  have tw : ∀ n, Twin rest (go P w o e t n) (go P w' o' e t' n) := by
    intro n
    induction n with
    | zero => exact tw0
    | succ n ih =>
      refine same_step ha ho hO (s1 n) (s2 n) ih (dead n) (e n) fun m hm => ?_
      have := hcon (n + 1) m hm
      exact ⟨(by simpa using this.1 : (go P w o e t (n + 1)).cfg.alive m = true), this.2⟩
  obtain ⟨T, hT⟩ := (r1.good hS ho) e he.1 he.2
  obtain ⟨T', hT'⟩ := (r2.good hS' ho') e (fun n x hx => by
    have hx1 : (go P w o e t n).cfg.alive x = true := ((tw n).1 x).1.symm.trans hx
    have hp := (tw n).2 x hx1
    change (go P w' o' e t' n).pending x = _ at hp
    have hl := he.1 n x hx1
    rw [hp]
    simpa using hl) he.2
  have n1 := hT (T + T') (by omega)
  have n2 := hT' (T + T') (by omega)
  obtain ⟨m, hm⟩ := n1.1
  have hmi : m ≠ i := by rintro rfl; rw [dead] at hm; exact nomatch hm
  have k1 := n1.2 m hm
  have k2 := n2.2 m (((tw (T + T')).1 m).1.trans hm)
  have hk : o m = ⟨(o m).rot, false⟩ := by rw [← ho m]
  have := candidates_twin (P := P) (g := rest) (A := w.area) (A' := w'.area) (fun x => by rw [ha]; rfl)
    (s1 (T + T')) (s2 (T + T')) (tw (T + T')).1 hm (o m).rot
  rw [← hk, k1, Finset.image_singleton] at this
  change candidates P w'.area _ m ⟨(o m).rot + 0, false⟩ = {w.hole} at this
  rw [add_zero, ← hk, ← hO m hmi, k2] at this
  exact hb (Finset.singleton_injective this)

/-- **Settled pairs**: with exactly two living particles, contracted, nobody decides to expand. They may
change their colours. -/
def Settled (P : Algo) : Prop := ∀ (A : Area) (s : Config (P.extra + 1)) (o : LocalOrientation) (i j k : Fin 3),
  i ≠ j → i ≠ k → j ≠ k → s.alive i = true → s.alive j = true → s.alive k = false →
  (s.shape i).tail = none → (s.shape j).tail = none → (decision P A s i o).2 = .stay

/-- Settled survivors stand still for ever. -/
theorem Settled.still (hP : Settled P) {t : State (P.extra + 1)} (hi : t.cfg.alive i = false)
    (h1 : ∀ m, m ≠ i → t.cfg.alive m = true ∧ (t.cfg.shape m).tail = none ∧ (t.cfg.shape m).head ≠ w.hole)
    (hp : ∀ m, t.pending m = none) (e : ℕ → Silbot.Event (Fin 3)) (n : ℕ) :
    (go P w o e t n).cfg.alive i = false ∧ ∀ m, m ≠ i → (go P w o e t n).cfg.alive m = true ∧
      (go P w o e t n).cfg.shape m = t.cfg.shape m ∧
      ∀ a, (go P w o e t n).pending m = some a → a.2 = .stay := by
  induction n with
  | zero => exact ⟨hi, fun m hm => ⟨(h1 m hm).1, rfl, fun a h => by
      change t.pending m = _ at h; rw [hp] at h; exact nomatch h⟩⟩
  | succ n ih =>
    obtain ⟨j1, j2⟩ := ih
    rw [go]
    generalize go P w o e t n = z at j1 j2
    cases e n with
    | idle => exact ⟨j1, j2⟩
    | look x =>
      simp only [stepS]
      split_ifs with hx
      swap
      · exact ⟨j1, j2⟩
      refine ⟨j1, fun m hm => ⟨(j2 m hm).1, (j2 m hm).2.1, fun a h => ?_⟩⟩
      by_cases hmx : m = x
      · subst hmx
        simp only [Function.update_self, Option.some.injEq] at h
        rw [← h]
        obtain ⟨y, y1, y2⟩ : ∃ y, m ≠ y ∧ y ≠ i := by
          clear * - hm
          revert m i; decide
        exact hP _ _ _ m y i y1 hm y2 (j2 m hm).1 (j2 y y2).1 j1 (by rw [(j2 m hm).2.1]; exact (h1 m hm).2.1)
          (by rw [(j2 y y2).2.1]; exact (h1 y y2).2.1)
      · simp only [Function.update_of_ne hmx] at h
        exact (j2 m hm).2.2 a h
    | move x =>
      simp only [stepS]
      split_ifs with hx
      swap
      · exact ⟨j1, j2⟩
      have hxi : x ≠ i := by rintro rfl; rw [j1] at hx; exact nomatch hx
      cases hq : z.pending x with
      | none => exact ⟨j1, j2⟩
      | some a =>
        have hm : mvS z.cfg x a.2 = z.cfg.shape x := by
          rw [(j2 x hxi).2.2 a hq]
          unfold mvS
          rw [(j2 x hxi).2.1, (h1 x hxi).2.1]
        refine ⟨by simp only [actS, Function.update_of_ne hxi.symm]; exact j1, fun m hmi => ?_⟩
        by_cases hmx : m = x
        · subst hmx
          simp only [actS, hm, Function.update_self]
          refine ⟨?_, (j2 m hmi).2.1, nofun⟩
          rw [(j2 m hmi).2.1]
          simpa using (h1 m hmi).2.2
        · simp only [actS, Function.update_of_ne hmx]; exact j2 m hmi

/-- **With settled pairs the compass of the first victim does not matter**: the two holes of
`second_search` are the same. -/
theorem Settled.one_hole (hP : Settled P) (hS : Solves .exact P w) (hS' : Solves .exact P w')
    (ha : w'.area = w.area) (hw : Function.Injective w.start) (hw' : Function.Injective w'.start)
    (ho : CommonChirality o) (ho' : CommonChirality o') (hO : ∀ m, m ≠ i → o' m = o m)
    {s s' : State (P.extra + 1)} (hr : Reached P w o s) (hr' : Reached P w' o' s') (hc : s'.cfg = s.cfg)
    (h : Entry P w o i s) (h' : Entry P w' o' i s') : w'.hole = w.hole := by
  by_contra hb
  obtain ⟨e, he⟩ := plays_exists (P := P) (w := w) (o := o) (fall P w o i s)
  obtain ⟨-, a1, b1, c1⟩ := h.fall hr
  obtain ⟨n, m, hm, hx⟩ := second_search hS hS' ha hb hw hw' ho ho' hO hr hr' hc h h' he
  have := (hP.still (w := w) (o := o) a1 (fun m hm => ⟨(b1 m hm).1, by rw [(b1 m hm).2.1]; exact h.flat m,
    by rw [(b1 m hm).2.1]; exact h.free m⟩) c1 e n).2 m hm
  rcases hx with hx | hx
  · rw [this.1] at hx; exact nomatch hx
  · rw [this.2.1, (b1 m hm).2.1, ← hc] at hx
    exact h'.free m hx

end Fall

/-! ## The straight start, after the middle has changed its colour -/

section Line
variable {P : Algo} {b : Node}

/-- Only the middle particle acts, once: the ends keep colour 0 and the middle has colour `c`. -/
theorem reach_row (hb : Fresh.Free b) (o : Fin 3 → LocalOrientation) {c : Fin (P.extra + 1)}
    (hd : decision P Fresh.field (TwoColourClash.row P 0 0) 1 (o 1) = (some c, .stay)) :
    Reached P (Fresh.line b) o ⟨TwoColourClash.row P 0 c, fun _ => none⟩ := by
  have e0 : initial P (Fresh.line b) = ⟨TwoColourClash.row P 0 0, fun _ => none⟩ := by
    simp only [initial, TwoColourClash.row, State.mk.injEq, Config.mk.injEq, and_true]
    refine ⟨rfl, ?_⟩
    funext m
    fin_cases m <;> rfl
  have r0 : Reached P (Fresh.line b) o ⟨TwoColourClash.row P 0 0, fun _ => none⟩ := e0 ▸ .start
  have r1 := r0.step (a := .look 1) (fun x _ => ⟨fun _ => rfl, nofun⟩)
  have e1 : stepS P (Fresh.line b) o ⟨TwoColourClash.row P 0 0, fun _ => none⟩ (.look 1) =
      ⟨TwoColourClash.row P 0 0, Function.update (fun _ => none) 1 (some (some c, .stay))⟩ := by
    simp only [stepS]
    rw [ite_eq_left ⟨rfl, trivial⟩]
    exact congrArg (fun z => (⟨TwoColourClash.row P 0 0, Function.update (fun _ => none) 1 (some z)⟩ : State (P.extra + 1))) hd
  rw [e1] at r1
  have r2 := r1.step (a := .move 1) (by
    intro x _
    refine ⟨nofun, fun he => ?_⟩
    obtain rfl := Silbot.Event.move.inj he
    simp)
  have al : (TwoColourClash.row P 0 0).alive 1 = true := rfl
  have e2 : stepS P (Fresh.line b) o ⟨TwoColourClash.row P 0 0, Function.update (fun _ => none) 1 (some (some c, .stay))⟩
      (.move 1) = ⟨TwoColourClash.row P 0 c, fun _ => none⟩ := by
    simp only [stepS, al, ↓reduceIte, Function.update_self, Function.update_idem]
    rw [TwoColourClash.act_stay (b := (Fresh.line b).hole) (p := (0, 0)) al rfl (line_has hb 1)]
    simp only [TwoColourClash.row, State.mk.injEq, Config.mk.injEq, true_and, and_true, Option.getD_some]
    constructor <;> funext m <;> fin_cases m <;> simp [Function.update]
  rw [e2] at r2
  exact r2

theorem entry_row (hb : Fresh.Free b) {o : Fin 3 → LocalOrientation} {c : Fin (P.extra + 1)}
    (hd : (decision P Fresh.field (TwoColourClash.row P 0 c) 0 (o 0)).2 = .toward b) :
    Entry P (Fresh.line b) o 0 ⟨TwoColourClash.row P 0 c, fun _ => none⟩ :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, line_has hb, hd⟩

end Line

end TwoColourOpens

/-! ## The results -/

/-- **A class that fails: openings that use the compass, with settled survivors.** On the straight start
the middle particle first changes its colour (for some rotation `g`), and then an end, whose neighbour has
colour `c` and whose other end has colour 0, goes to the free node `x` in rotation `f` and to another free
node `x'` in rotation `f'`. If two survivors do not expand any more, the algorithm fails. The survivors
are the middle and the other end, of colours `c` and 0. Any number of colours. `Settled`
already says that two survivors do not expand, so it covers clashes of survivors. -/
theorem twoColourOpens_compass_fails (P : Algo) (hP : TwoColourOpens.Settled P) (f f' g : ZMod 6)
    (c : Fin (P.extra + 1)) {x x' : Node} (hx : Fresh.Free x) (hx' : Fresh.Free x') (hne : x' ≠ x)
    (hm : TwoColourClash.midDoes P g 0 0 = (some c, .stay))
    (h : (TwoColourClash.endDoes P f 0 c).2 = .toward x)
    (h' : (TwoColourClash.endDoes P f' 0 c).2 = .toward x') : ∃ w : World, w.Admitted ∧ ¬ Solves .exact P w := by
  open TwoColourOpens TwoColourClash in
  by_contra hcon
  push Not at hcon
  let o : ZMod 6 → Fin 3 → LocalOrientation := fun a => ![⟨a, false⟩, ⟨g, false⟩, ⟨0, false⟩]
  have ho : ∀ a, CommonChirality (o a) := by
    intro a m; fin_cases m <;> rfl
  have a1 := line_admitted hx
  have a2 := line_admitted hx'
  exact hne (hP.one_hole (w := Fresh.line x) (w' := Fresh.line x') (o := o f) (o' := o f') (i := 0)
    (hcon _ a1) (hcon _ a2) rfl a1.distinct a2.distinct (ho f) (ho f') (by
      intro m hm
      fin_cases m
      · exact absurd rfl hm
      · rfl
      · rfl) (reach_row hx (o f) hm) (reach_row hx' (o f') hm) rfl (entry_row hx h) (entry_row hx' h'))

namespace TwoColourOpens

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash

/-! ## A stayer that opens the line by a colour and solves a family of worlds -/

/-- The rule of `relay`, but a particle that sees nobody stays. -/
def openerRule (v : View 2) : Option (Fin 2) × Silbot.Action :=
  if (∀ d, v.near d = .empty) ∧ ∀ d e, v.far d e = .empty ∨ v.far d e = .self then (none, .stay)
  else relayRule v

/-- **The stayer `opener`**, with two colours and the output rule of `relay`. -/
abbrev opener : Algo := ⟨1, openerRule, relayOut⟩

theorem opener_stays : (opener.rule (seesNobody _)).2 = .stay := by
  have h3 : (∀ d, (seesNobody 2).near d = .empty) ∧
      ∀ d e, (seesNobody 2).far d e = .empty ∨ (seesNobody 2).far d e = .self := by decide
  change (openerRule (seesNobody 2)).2 = _
  unfold openerRule
  rw [ite_eq_left h3]

theorem dec_same : ∀ (d : ZMod 6) (c : Fin 2) (a b : Fin 3) (ρ : ZMod 6) (i : Fin 3), Ok c a b →
    (cf d c a b).alive i = true → decision opener Fresh.field (cf d c a b) i ⟨ρ, false⟩ =
      decision relay Fresh.field (cf d c a b) i ⟨ρ, false⟩ := by decide +kernel

theorem relay_inv (d : ZMod 6) {r : Silbot.Run (Fin 3)} (ho : CommonChirality r.orient) (t : ℕ) :
    ∃ c a b, TwoColourWalkers.Inv d (states relay (lane d) r t) c a b := by
  induction t with
  | zero =>
    have : ∀ d, SameC (initial relay (lane d)).cfg (cf d 0 0 0) := by decide +kernel
    exact ⟨0, 0, 0, (this d).eq, fun _ => ⟨rfl, rfl⟩, nofun, nofun, nofun⟩
  | succ t ih =>
    obtain ⟨c, a, b, h⟩ := ih
    obtain ⟨c', a', b', h', -⟩ := TwoColourWalkers.inv_step ho h (r.ev t)
    exact ⟨c', a', b', by rw [states_succ]; exact h'⟩

/-- In the worlds `lane d` the stayer and the walker have the same runs. -/
theorem opener_states (d : ZMod 6) {r : Silbot.Run (Fin 3)} (ho : CommonChirality r.orient) (t : ℕ) :
    states opener (lane d) r t = states relay (lane d) r t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨c, a, b, h⟩ := relay_inv d ho t
    rw [states_succ, states_succ, ih]
    generalize states relay (lane d) r t = s at h
    cases r.ev t with
    | idle => rfl
    | move i =>
      simp only [stepS]
      split_ifs
      · cases s.pending i <;> rfl
      · rfl
    | look i =>
      simp only [stepS]
      split_ifs with hi
      · have hk : r.orient i = ⟨(r.orient i).rot, false⟩ := oriented (ho i)
        have : decision opener (lane d).area s.cfg i (r.orient i) =
            decision relay (lane d).area s.cfg i (r.orient i) := by
          rw [hk, h.cfg]
          exact dec_same d c a b _ i h.ok (by rw [← h.cfg]; exact hi.1)
        exact congrArg (fun z => (⟨s.cfg, Function.update s.pending i (some z)⟩ : State 2)) this
      · rfl

theorem opener_run (d : ZMod 6) : Solves .exact opener (lane d) := by
  intro r hr
  have hs := opener_states d hr.1
  have hr' : Admissible relay (lane d) r := by
    refine ⟨hr.1, fun t i ha => ?_, hr.2.2⟩
    have := hr.2.1 t i
    rw [hs] at this
    exact this ha
  obtain ⟨t, ⟨h1, h2, h3⟩, -⟩ := relay_run d hr'
  refine ⟨t, ?_, fun u hu => ?_, ?_⟩
  · rw [hs]; exact h1
  · rw [hs, hs]; exact h2 u hu
  · rw [hs]; exact h3

/-- On the straight start the middle takes colour 1, and then the ends leave, in every rotation. -/
theorem opener_line : ∀ f : ZMod 6, ((endDoes opener f 0 0).2 = .stay ∧
    (midDoes opener f 0 0).2 = .stay) ∧ tint opener f 1 = (0, 1) ∧
    (endDoes opener f 0 1).2 = .toward (-2, 0) := by decide +kernel

/-- What a particle reads as `contracted a` is a living particle of colour `a`. -/
theorem cell_live {c : ℕ} {A : Area} {s : Config c} {u x : Node} {o : LocalOrientation} {a : Fin c}
    (h : cell A s u o x = .contracted a) : ∃ m, s.alive m = true ∧ (s.shape m).head = x ∧ x ≠ u ∧
      s.colour m = a := by
  unfold cell at h
  split_ifs at h with h1 h2
  cases ha : s.at x with
  | none => rw [ha] at h; exact nomatch h
  | some m =>
    rw [ha] at h
    simp only at h
    have hm := List.find?_some ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    split at h
    · exact ⟨m, hm.1, hm.2, h2, Cell.contracted.inj h⟩
    · exact nomatch h

/-- `opener` expands only away from a neighbour of colour 1. -/
theorem opener_toward {A : Area} {s : Config 2} {i : Fin 3} {ρ : ZMod 6} {x : Node}
    (h : (decision opener A s i ⟨ρ, false⟩).2 = .toward x) : ∃ a, (look A s i ⟨ρ, false⟩).near a = .contracted 1 ∧
      x = (s.shape i).head + dirVec (ρ + (a + 3)) := by
  unfold decision at h
  split_ifs at h
  change resolve _ _ _ (openerRule _).2 = _ at h
  generalize look A s i ⟨ρ, false⟩ = v at h
  unfold openerRule at h
  split_ifs at h with h0
  · exact nomatch h
  unfold relayRule at h
  split at h
  · rename_i a ha
    have := List.find?_some ha
    simp only [decide_eq_true_eq] at this
    refine ⟨a, this, ?_⟩
    simp only [resolve, LocalOrientation.toGlobal, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h
    exact (Silbot.Decision.toward.inj h).symm
  · split_ifs at h <;> exact nomatch h

/-- `opener` has no clash at all, reached or not. -/
theorem opener_no_clash : ¬ Clashes opener := by
  rintro ⟨A, s, i, j, ρ, p, q, x, -, hi, hj, hm, si, sj, -, hd, hx⟩
  obtain ⟨a, h1, h2⟩ := opener_toward hd
  obtain ⟨m, m1, m2, m3, -⟩ := cell_live h1
  have f1 : m = j := (hm m m1).resolve_left (by rintro rfl; exact m3 m2.symm)
  rw [f1, sj, si] at m2
  rw [si] at h2
  simp only [LocalOrientation.toGlobal, Bool.false_eq_true, ↓reduceIte] at m2
  rw [← add_assoc, dirVec_add_three] at h2
  have hv := Fresh.dirVec_ne (ρ + a)
  generalize dirVec (ρ + a) = v at m2 h2 hv
  subst m2 h2
  refine hv (Prod.ext ?_ ?_)
  · rcases hx with hx | hx <;> have := congrArg Prod.fst hx <;>
      simp only [Prod.fst_add, Prod.fst_neg, Prod.fst_zero] at this ⊢ <;> omega
  · rcases hx with hx | hx <;> have := congrArg Prod.snd hx <;>
      simp only [Prod.snd_add, Prod.snd_neg, Prod.snd_zero] at this ⊢ <;> omega

theorem opener_not_hasty : ¬ Hasty opener := by
  rintro ⟨w, i, ρ, x, -, -, hd, -⟩
  obtain ⟨a, h, -⟩ := opener_toward hd
  obtain ⟨m, -, -, -, h⟩ := cell_live (o := ⟨ρ, false⟩) h
  exact absurd (show (0 : Fin 2) = 1 from h) (by decide)

end TwoColourOpens

/-- **Openings by a colour are not hopeless**: the stayer `opener` has two colours; for every rotation it
opens the straight line in the first way of `Opens` (an end enters a free node while the middle has
colour 1 and the other end colour 0); and it solves the six worlds `lane d` in every admissible run, so
for all rotations and all schedules. In `lane d` the start is straight along `d` and the hole is the next
node of the line. This does not say that `opener` solves any other world. -/
theorem twoColourOpens_opener : TwoColourOpens.opener.colours = 2 ∧
    (TwoColourOpens.opener.rule (TwoColourExact.seesNobody _)).2 = .stay ∧
    ¬ TwoColourClash.ClashReached TwoColourOpens.opener ∧ ¬ TwoColourWalkers.Hasty TwoColourOpens.opener ∧
    (∀ f, TwoColourClash.Quiet TwoColourOpens.opener f (TwoColourClash.tint TwoColourOpens.opener f 0) ∧
      TwoColourClash.Opens TwoColourOpens.opener f (TwoColourClash.tint TwoColourOpens.opener f 1)) ∧
    ∀ d, (TwoColourWalkers.lane d).Admitted ∧ Solves .exact TwoColourOpens.opener (TwoColourWalkers.lane d) := by
  refine ⟨rfl, TwoColourOpens.opener_stays, fun h => TwoColourOpens.opener_no_clash h.clashes,
    TwoColourOpens.opener_not_hasty, fun f => ?_, fun d =>
    ⟨TwoColourWalkers.lane_admitted d, TwoColourOpens.opener_run d⟩⟩
  obtain ⟨h1, h2, h3⟩ := TwoColourOpens.opener_line f
  refine ⟨h1, Or.inl ⟨(-2, 0), ?_, Or.inl ?_⟩⟩
  · rw [h2]; exact h3
  · rw [h2]; exact Fin.zero_ne_one

/-! ## The class that fails is not empty -/

namespace TwoColourOpens

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash

/-- A particle between two others of colour 0 takes colour 1. An end that sees colour 1 next to it and
colour 0 behind goes, in its own frame, to its neighbour in direction 1 if the line lies in direction 0,
and in direction 3 if the line lies in direction 1. Everybody else stays. -/
def fanRule (v : View 2) : Option (Fin 2) × Silbot.Action :=
  if ∃ a, v.near a = .contracted 0 ∧ v.near (a + 3) = .contracted 0 then (some 1, .stay)
  else if v.near 0 = .contracted 1 ∧ v.far 0 0 = .contracted 0 then (none, .expand 1)
  else if v.near 1 = .contracted 1 ∧ v.far 1 1 = .contracted 0 then (none, .expand 3)
  else (none, .stay)

/-- The algorithm with this rule. It names nothing. -/
abbrev fan : Algo := ⟨1, fanRule, fun _ => ∅⟩

theorem fan_settled : Settled fan := by
  intro A s o i j k hij hik hjk hi hj hk _ _
  -- the two cells of a rule that expands show two particles
  have two : ∀ {x y : Node} {a b : Fin 2}, a ≠ b → cell A s (s.shape i).head o x = .contracted a →
      cell A s (s.shape i).head o y = .contracted b → False := by
    intro x y a b hab h1 h2
    obtain ⟨m, m1, m2, m3, m4⟩ := cell_live h1
    obtain ⟨n, n1, n2, n3, n4⟩ := cell_live h2
    have only : ∀ l, s.alive l = true → (s.shape l).head ≠ (s.shape i).head → l = j := by
      intro l hl hne
      rcases three hij hik hjk l with rfl | rfl | rfl
      · exact absurd rfl hne
      · rfl
      · rw [hk] at hl; exact nomatch hl
    have e1 := only m m1 (m2 ▸ m3)
    have e2 := only n n1 (n2 ▸ n3)
    rw [e1] at m4
    rw [e2] at n4
    exact hab (m4.symm.trans n4)
  unfold decision
  split_ifs
  · change resolve _ _ _ (fanRule _).2 = _
    unfold fanRule
    split_ifs with h1 h2 h3
    · rfl
    · exact (two (by decide) h2.1 h2.2).elim
    · exact (two (by decide) h3.1 h3.2).elim
    · rfl

/-- `fan` satisfies the conditions of `twoColourOpens_compass_fails`: with the rotations 0 and 5 the end
`(-1,0)` goes to `(-1,1)` and to `(-2,1)`. -/
theorem fan_fails : ∃ w : World, w.Admitted ∧ ¬ Solves .exact fan w := by
  have h1 : midDoes fan 0 0 0 = (some 1, .stay) := by decide +kernel
  have h2 : (endDoes fan 0 0 1).2 = .toward (-1, 1) := by decide +kernel
  have h3 : (endDoes fan 5 0 1).2 = .toward (-2, 1) := by decide +kernel
  exact twoColourOpens_compass_fails fan fan_settled 0 5 0 1 (by decide) (by decide) (by decide) h1 h2 h3

end TwoColourOpens

end MobilityMatters.Survey.BlackHoleSearchAmoebots
