module

public import MobilityMatters.Survey.Separation.Async.SevenOddWrongCalls

/-!
# Seventh revision, seven robots, three colours: the final phase can be left before the start is over

`SevenOddWrongCalls.account` follows every run after an `Entry` until it is `Ended`: over (`Over`), or in `LastPhase`.  `LastPhase`: the leader is on the middle column, and all followers but at most one show a pattern of last signals.
Task 7565 asks for the end of the run from `LastPhase`, or for a run that comes to it and leaves it while the start is not over.

**Results.**  Seven robots, three colours.

* `last_left`: **the second alternative of item (1).**  There is an admitted run after an `Entry`, with every hypothesis of `account`, that is in `LastPhase` at a time `t` and not in it at a time `t' > t`, and at no time from the
  entry to `t'` the start is over.  So "a run stays in `LastPhase` until it is over" is **REFUTED**, and the account can not be ended at `LastPhase` on that ground.
* `called_twice_open`: **the gap of `SevenOddWrongCalls.called_twice` is closed.**  There "not over" is proved only at the second call; here at every time from the entry to the second call.
* `open_run`, the tool for both: after an opening as in `SevenOddArrive.Opened`, a run that is not over at `t` was not over at any time between the entry and `t`, if at every time from the first rest of the leader on it is nearer
  than `2/5` to the middle and some follower is on its way.

**What this does not say.**  The run does **not** refute "from `LastPhase` the run is `Soon` over or at rest": nothing is proved here about the run after `t'`.  `SevenOddDrain.LooseDrain` stays OPEN.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision (`RevisedSeven`), not the program of the paper; rule W
is ours.  `LastPhase`, the account and this run are ours and are not in the paper.

## The run

Columns `-3, ..., 3`, leader robot `3`, ranks `1, 3, 2, -, 2, 1, 3`.  The opening is the one of `SevenOddArrive`: the robots `0, 1, 5, 6` have old targets of rule W at `-1/10`, robot `4` has one at `Z ≈ -.046`.

1. As in `SevenOddArrive` (`part_one`, `part_two`): robot `2` gets a wrong call under the row, with the target `-7/2`; the level falls to `Z`; the leader goes home, serves robot `4`, and goes home.
2. `part_to_call`, `part_from_call`: robot `4` rests on its row under `Z`, and gets a wrong call under `W ≈ -.054`, with the target `W - 7/2`.  Then the level falls to `-1/10`: **here all old targets are reached**, and the robots
   `0, 1, 5, 6` are at rest.
3. `part_serve`: the robots `5, 1, 6` are served under `-1/10` (`serve_one`, three times).  The robots `2` and `4` are on their rows, on their way, and do not move.  Now all followers but robot `0` are exactly on their rows: `LastPhase`.
4. Robot `2` goes on to its wrong target, by `1/2`.  Now no pattern fits, whichever follower is left out (`last_out`).

So the follower outside the pattern is one that is not served yet, and the pattern is broken by a follower **inside** it, that was called for a wrong rank and is stopped on its right row.

## Why it is not over at any time

A clean state stays clean (`clean_keeps`).  When the leader is nearer than `2/5` and a follower is on its way, there is no complete break and no homecoming (`open_live`), and on the row before that there is none either (`open_level`).
So over at some time gives clean at the end; and the last state is not clean (`out_open`).

## Status

| statement | status | hypotheses |
|---|---|---|
| `last_left` (item (1), second alternative) | PROVED | `0 < δ ≤ 1/100`; spacing `1`, `n = 7`, three colours, the colouring `shade` |
| `called_twice_open` (the gap of `called_twice`) | PROVED | the same |
| `clean_later` | PROVED | `0 < δ`, an admitted run, `n ≥ 5`, two colours or more, clean at `u ≤ t` |
| `open_live` | PROVED | `Fix`, the leader nearer than `2/5`, a follower that is not at its target |
| `open_level` | PROVED | all robots on one height, the leader at `d` with `0 < abs d ≤ 1/2`, its target `(-C 3, 0)` |
| `open_run` | PROVED | `0 < δ`, an admitted run of `World` (`n = 7`, colouring `shade`), `Opened`, an `Entry` at `s`, robot `3` leads at `s`, `s ≤ N₄`, `Dropped` for the row `0` at `N₄`, every state from `N₄` to `t` is `Live`, not over at `t` |
| `serve_one` | PROVED | `0 ≤ q ≤ 1/100`; the leader and its target at `(0, Ξ)`; all followers on `Ξ` or on their rows; `i` rests on `Ξ` and is the first one off its row; another one on `Ξ`; a follower other than `i` on its way |
| item (1), first alternative: from `Acc` at the first time of `LastPhase` the run is `Soon` over or at rest | OPEN | |
| item (2): the end from a far target in columns `±2` only | PROVED in `SevenOddPastPhase.far_end` | see there |
| item (3): a leader of the last rank, a follower of the first rank with a target at the level `- 5/2` or lower | PROVED in `SevenOddPastPhase.far_end`, `first_high` | see there |
| item (4): arrival from every `Entry`; `SevenOddDrain.LooseDrain` for `n = 7`, three colours | OPEN | |

## Limits

* `t` is a time in `LastPhase`; it is not proved that it is the first one.  Every such time is `Ended`, so `account` says nothing from `t` on.
* One colouring and one leader column.  Two colours, other `n` and even teams are not treated.
* No search was run: the run was found by hand, and Lean checks it.
* Import closure: 155 modules of this library with this file.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

namespace SevenOddLastPhase

open SevenSpan (plc tgt)
open SevenSpanMid (rr row_eq Pat)
open SevenRow (offs_mid)
open SevenRowRest (Dropped)
open SevenOddHeld (Fix)
open SevenOddEnter (Entry)
open SevenOddTwo (cost)
open SevenOddWrongCalls (Wrong LastPhase account call_two chain_one chain_two open_two wrong_two form_mid price_two)
open SevenOddArrive (shade shade_twice two_shades card_shade C D Z bounds sig_two sig_four sig_five rk_mid rk_shade row_shade row_mid row_far rows_eq Ch Mid mid_hts mid_home home_abs falls out side
  obeys home home_look serves good_mid off_far part_one part_two opened_ex olds olds_all st_team abs_neg_pos Runs Opened numbers)
open SevenOddLoose (plane plane_shape World Norm Ext vis Fr chain_ext fair_run Go)
open SevenOddEntry (goes_first odd7 seven seat st hts st_l st_f st_cells st_leads seat_two seat_four seat_five far hts_g upd_st upd_lead arrives near_two between level level_f level_hts level_cells
  level_leads passing first first_inj first_no_frame)
open SevenColumnFirst (sight_ex obeys_any)
open SevenLossRun (Act toward_down way_one)
open SevenIdleLoss (look_act)
open SevenCalledEnds (inner_ne)

/-! ## A start that is not over stays not over backwards -/

section persist

variable {δ : ℝ}

/-- A clean state stays clean. -/
theorem clean_later {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {u t : ℕ} (h : u ≤ t) (hC : Clean α c (r.posAt u) (aimAt r u) w.1.col) : Clean α c (r.posAt t) (aimAt r t) w.1.col := by
  induction t, h using Nat.le_induction with
  | base => exact hC
  | succ t _ ih => exact clean_keeps δ hδ w r hr hn h2 α c t ih

/-- **With a leader nearer than `2/5` and a follower on its way the start is over only if the state is clean**: no complete break, and no homecoming, which asks that all followers are at their targets. -/
theorem open_live {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l f : Fin n} (F : Fix col x y e l) (hx : |(x l).1| < 2 / 5) (hf : f ≠ l) (hp : y f ≠ x f) :
    ¬ Settled x y ∧ ¬ Homing x y := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := (h 0 l F.hl).1.1
    rw [offs_mid] at h1; linarith
  · rintro ⟨H, hH, hy, -⟩
    have h1 := ((SevenSpan.home_iff (SevenSpan.image_iff x)).1 hH).1 f (F.inn hf)
    have h2 := hy f (F.inn hf)
    exact hp (Prod.ext (F.yx hf) (by rw [h2]; linarith))

/-- The same on the row before the leader rests: it is on the height of the followers and not on the middle column, so there is no homecoming, and its target is nearer than `2/5`. -/
theorem open_level {d : ℝ} {y : Fin 7 → ℝ × ℝ} (h0 : d ≠ 0) (h1 : |d| ≤ 1 / 2) (hy : y 3 = (-C 3, 0)) : ¬ Settled (level d) y ∧ ¬ Homing (level d) y := by
  obtain ⟨n1, n2, n3, -⟩ := numbers
  have hc := level_cells h1
  have hl := level_leads h1
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := (h 0 3 hl).1.2
    rw [offs_mid, hy] at h1
    have h1 : |-C 3| = 2 / 5 := h1
    rw [abs_neg_pos (by linarith)] at h1; linarith
  · rintro ⟨H, hH, -⟩
    obtain ⟨h1, h2, -⟩ := (SevenSpan.home_iff (SevenSpan.image_iff _)).1 hH
    have a1 := h1 0 ((inner_ne odd7 seven hc hl).2 (by decide))
    have a2 := (h2 0 3 hl).2
    rw [level_f _ (by decide)] at a1
    rw [offs_mid] at a2
    have a1 : (0 : ℝ) - 0 = H := a1
    have a2 : (0 : ℝ) - 0 = H + |d| / 4 := a2
    exact h0 (abs_eq_zero.1 (by linarith))

/-- What every state after the row has: the leader is nearer than `2/5` to the middle, and some follower is on its way. -/
def Live (p : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ)) : Prop := |(p.1 3).1| < 2 / 5 ∧ ∃ f, f ≠ 3 ∧ p.2 f ≠ p.1 f

theorem Live.of_mid {A : ℝ} {p : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ)} (h : SevenOddArrive.Mid A p) : Live p := ⟨h.1.1, h.1.2.2⟩

/-- **From the entry to a time `t` the start is not over**, if it is not over at `t` and all states after the first part are `Live`. -/
theorem open_run {r : Runs δ} {N₂ N₃ N₄ s t : ℕ} (h0 : 0 < δ) (hr : EAdmitted (axesAt δ) (World seven shade_twice first_inj).1 r) (O : Opened r N₂ N₃ N₄) (hE : Entry r 1 0 s)
    (hl : Leads (plc r 1 0 s) 0 (3 : Fin 7)) (hs : s ≤ N₄) (hD : Dropped r 1 0 0 N₄) (hm : ∀ u, N₄ ≤ u → u ≤ t → Live (vis (r.state u))) (hT : ¬ Over r 1 0 t) :
    ∀ u, s ≤ u → u ≤ t → ¬ Over r 1 0 u := by
  obtain ⟨n1, n2, n3, -⟩ := numbers
  obtain ⟨e, H⟩ := account h0 hr rfl card_shade hE hl hs hD
  intro u h1 h2 hO
  refine hT (.inl (clean_later h0 hr seven two_shades h2 (hO.resolve_right fun h => ?_)))
  suffices K : ¬ Settled (vis (r.state u)).1 (vis (r.state u)).2 ∧ ¬ Homing (vis (r.state u)).1 (vis (r.state u)).2 from h.elim K.1 K.2
  rcases Nat.lt_or_ge u N₄ with h3 | h3
  · have a2 : |-C 3| = C 3 := abs_neg_pos (by linarith)
    have p25 : |(-(2 / 5) : ℝ)| ≤ 1 / 2 := by rw [passing]; norm_num
    have k1 : ∀ y, y 3 = (-C 3, 0) → ¬ Settled (level (-(2 / 5))) y ∧ ¬ Homing (level (-(2 / 5))) y := fun y hy => open_level (by norm_num) p25 hy
    rcases Nat.lt_or_ge N₃ u with h4 | h4
    · rcases O.three u h4.le h3.le with e' | e' <;> rw [e']
      · exact k1 _ rfl
      · exact open_level (by linarith) (by rw [a2]; linarith) rfl
    rcases Nat.lt_or_ge N₂ u with h5 | h5
    · obtain ⟨e1, e2⟩ := O.two u h5.le h4
      rw [e1]; exact k1 _ e2
    · rcases O.one u h5 with e' | e'
      · have e2 : r.posAt u = plane first := (plane_shape odd7 (r.posAt u)).symm.trans (congrArg plane e')
        have hF := (p2_frame δ h0 _ r hr seven two_shades 1 0 _ hE.framed u h1).isFrame
        rw [e2] at hF
        exact absurd hF first_no_frame
      · rw [e']; exact k1 _ rfl
  · obtain ⟨a1, f, hf, hp⟩ := hm u h3 h2
    exact open_live (H u h3).1 a1 hf hp

end persist

/-! ## The gap of `SevenOddWrongCalls.called_twice` -/

section twice

variable {δ : ℝ}

/-- **A follower gets the same wrong call twice, and the start is over at no time from the entry to the second call.**  `SevenOddWrongCalls.called_twice` says "not over" only at the second call. -/
theorem called_twice_open (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ r : Runs δ, EAdmitted (axesAt δ) (World seven shade_twice first_inj).1 r ∧ ∃ s t₁ t₂, s ≤ t₁ ∧ t₁ < t₂ ∧ Entry r 1 0 s ∧ (∀ i, r.posAt s i 1 / 1 = 0) ∧ (palette shade).card = 3 ∧
      Wrong r 1 0 (3 : Fin 7) (2 : Fin 7) 0 3 t₁ ∧ Wrong r 1 0 (3 : Fin 7) (2 : Fin 7) (-(1 / 100)) 3 t₂ ∧ (∀ u, s ≤ u → u ≤ t₂ → ¬ Over r 1 0 u) ∧
      0 < -(1 / 100) + cost 7 (palette shade).card (plc r 1 0 t₁ (2 : Fin 7)).1 3 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := numbers
  obtain ⟨r₁, N₂, N₃, N₄, g₁, O₁, m₁, F₁⟩ := opened_ex h0 h1
  have iN := O₁.le₁.trans O₁.le₂
  have hZ0 : Z < 0 := by linarith
  have el := level_hts (-C 3)
  have eo := olds_all
  rw [el, eo] at m₁
  obtain ⟨r₂, N₅, g₂, E₂, m₂, d2⟩ := chain_ext odd7 two_shades h0 (chain_one h0 h1) (form_mid (by norm_num) le_rfl hZ0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) g₁ iN F₁ m₁
  have F₂ : Fr (r₂.state N₂) := by rw [E₂.old _ iN]; exact F₁
  obtain ⟨r₃, N₆, g₃, E₃, m₃, k, k1, k2, kL, kv, kv'⟩ := call_two (A := 0) (Ξ := 0) (t := -(1 / 100)) h0 g₂ m₂ (by norm_num) (by linarith) d2
    (form_mid (by linarith) (by linarith) hZ0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have i₅ : N₂ ≤ N₅ := iN.trans E₂.le
  have F₃ : Fr (r₃.state N₂) := by rw [E₃.old _ i₅]; exact F₂
  obtain ⟨r₄, N₇, g₄, E₄, m₄, d4⟩ := chain_ext odd7 two_shades h0 (chain_two h0 h1) (form_mid (by linarith) (by linarith) hZ0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) g₃
    (i₅.trans E₃.le) F₃ m₃
  obtain ⟨r₅, N₈, g₅, E₅, m₅, k', k1', k2', kL', kv₂, kv₂'⟩ := call_two (A := 0) (Ξ := -(1 / 100)) (t := -(1 / 100) - 7 / 2) h0 g₄ m₄ (by norm_num) (by linarith) d4
    (form_mid (by linarith) (by linarith) hZ0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨r, hr, sr, ev⟩ := fair_run g₅ N₈
  have E := E₂.trans (E₃.trans (E₄.trans E₅))
  have j5 := E₃.le
  have j6 := E₄.le
  have j7 := E₅.le
  have j4 := E₂.le
  have s3 : ∀ t ≤ N₆, r.state t = r₃.state t := fun t h => (sr t (by omega)).trans ((E₅.old t (by omega)).trans (E₄.old t h))
  have O : Opened r N₂ N₃ N₄ := O₁.congr fun t h => (sr t (by omega)).trans (E.old t h)
  obtain ⟨s, sN, hE, hρ, hl, -, hD, -⟩ := O.entry h0 hr
  have v1 := (congrArg vis (s3 k k2.le)).trans kv
  have v1' := (congrArg vis (s3 (k + 1) k2)).trans kv'
  have v2 := (congrArg vis (sr k' k2'.le)).trans kv₂
  have v2' := (congrArg vis (sr (k' + 1) k2')).trans kv₂'
  have p1 : plc r 1 0 k = st (-C 3, 0 - D 3) (hts 0 0 0) := congrArg Prod.fst v1
  have p2 : plc r 1 0 k' = st (-C 3, -(1 / 100) - D 3) (hts (-(1 / 100)) (-(1 / 100)) (-(1 / 100))) := congrArg Prod.fst v2
  have p2' : tgt r 1 0 k' = st (-C 3, -(1 / 100) - D 3) (hts (-(1 / 100)) Z (-(1 / 10))) := congrArg Prod.snd v2
  have L1 : r.Looks k (2 : Fin 7) := ⟨(ev k (by omega)).trans ((E₅.evs k (by omega)).trans ((E₄.evs k k2).trans kL.1)), by rw [s3 k k2.le]; exact kL.2⟩
  have L2 : r.Looks k' (2 : Fin 7) := ⟨(ev k' k2').trans kL'.1, by rw [sr k' k2'.le]; exact kL'.2⟩
  have hp : plc r 1 0 k (2 : Fin 7) = (seat 2, 0) := congrFun p1 2
  refine ⟨r, hr, s, k, k', by omega, by omega, hE, hρ, card_shade, wrong_two L1 p1 (congrArg Prod.snd v1) (congrArg Prod.snd v1') (by norm_num),
    wrong_two L2 p2 p2' (congrArg Prod.snd v2') (by norm_num), open_run h0 hr O hE hl (by omega) hD (fun u h h' => ?_) (open_two p2 p2'), ?_⟩
  · rw [sr u (by omega)]; exact .of_mid (E.ok u h (by omega))
  · rw [hp, seat_two]; linarith [price_two]

end twice

/-! ## Events in `Live` states -/

section events

variable {q : ℝ} {L M z d : ℝ × ℝ} {h h' k k' : Fin 7 → ℝ} {Ξ : ℝ}

/-- A chain of literal events through `Live` states. -/
abbrev Lc (q : ℝ) := Relation.ReflTransGen (Go shade q Live)

theorem lc_of {A : ℝ} {p p' : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ)} (h : Ch q A p p') : Lc q p p' := by
  induction h with
  | refl => exact .refl
  | tail _ g ih => exact ih.tail ⟨g.1, .of_mid g.2⟩

theorem live_st {f : Fin 7} (hL : |L.1| < 2 / 5) (hf : f ≠ 3) (hp : k f ≠ h f) : Live (st L h, st M k) :=
  ⟨hL, f, hf, fun e' => hp (by have e' : st M k f = st L h f := e'; rw [st_f hf, st_f hf] at e'; exact congrArg Prod.snd e')⟩

/-- The leader looks and goes to its target. -/
theorem lead_to (hs : ∀ Q, Sight (lower (st L h 3).2 (st L h)) shade 3 Q → GridStep 1 7 (palette shade) Q (st L h 3).1 d) (hT : SevenOver.Toward q L z d)
    (h1 : |L.1| < 2 / 5) (h2 : |z.1| < 2 / 5) {f : Fin 7} (hf : f ≠ 3) (hp : k f ≠ h f) : Lc q (st L h, st L k) (st z h, st z k) := by
  obtain ⟨Q, hQ⟩ := sight_ex (st L h) shade 3 (st L h 3).2
  refine (Relation.ReflTransGen.single ⟨look_act (z := z) rfl hQ (hs Q hQ) upd_lead.symm hT, live_st h1 hf hp⟩).tail ⟨?_, live_st h2 hf hp⟩
  have := Act.move (col := shade) (q := q) (st L h) (st z k) 3 1 zero_le_one le_rfl
  rwa [show partWay (st L h 3) (st z k 3) 1 = z from by rw [st_l, st_l]; unfold partWay; exact Prod.ext (by simp) (by simp), upd_lead] at this

theorem other_shade : ∀ i : Fin 7, ∃ j, j ≠ 3 ∧ j ≠ i ∧ shade j ≠ shade i := by decide

/-- One follower goes to a place between its place and its target. -/
theorem goes_to {i f : Fin 7} (hi : i ≠ 3) {t : ℝ} (t1 : k i ≤ t) (t2 : t ≤ h i) (hL : |L.1| < 2 / 5) (hf : f ≠ 3) (hp : k f ≠ Function.update h i t f) :
    Lc q (st L h, st M k) (st L (Function.update h i t), st M k) := by
  refine .single ⟨?_, live_st hL hf hp⟩
  obtain ⟨β, b0, b1, hβ⟩ : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ h i + β * (k i - h i) = t := by
    rcases (t1.trans t2).eq_or_lt with e' | hlt
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · have hD : 0 < h i - k i := sub_pos.2 hlt
      refine ⟨(h i - t) / (h i - k i), div_nonneg (by linarith) hD.le, (div_le_one hD).2 (by linarith), ?_⟩
      have := div_mul_cancel₀ (h i - t) hD.ne'
      linear_combination -this
  have := Act.move (col := shade) (q := q) (st L h) (st M k) i β b0 b1
  rwa [st_f hi, st_f hi, show partWay (seat i, h i) (seat i, k i) β = (seat i, t) from by rw [← hβ]; unfold partWay; exact Prod.ext (by simp) rfl,
    upd_st hi (h' := Function.update h i t) (Function.update_self ..) fun j hj _ => Function.update_of_ne hj ..] at this

/-- **One service.**  The leader is at home on `(0, Ξ)`, all followers are on `Ξ` or on their rows, `i` is the first one off its row and rests, another one, `o`, is off its row too, and `f` is on its way.  The leader goes
to the signal point of `i`, `i` obeys and goes to its row, and the leader goes home. -/
theorem serve_one {i o f : Fin 7} (hi : i ≠ 3) (ho : o ≠ 3) (hf : f ≠ 3) (hoi : o ≠ i) (hfi : f ≠ i) (good : ∀ j, j ≠ 3 → h j = Ξ ∨ h j = rowOf shade Ξ j)
    (near : ∀ j, j ≠ 3 → |seat j| < |seat i| → h j = rowOf shade Ξ j)
    (hfirst : ∀ j, j ≠ 3 → j ≠ i → h j ≠ rowOf shade Ξ j → |seat i| < |seat j| ∨ |seat i| = |seat j| ∧ seat j < seat i)
    (xi : h i = Ξ) (yi : k i = Ξ) (xo : h o = Ξ) (hp : k f ≠ h f) (q0 : 0 ≤ q) (q1 : q ≤ 1 / 100) :
    Lc q (st (0, Ξ) h, st (0, Ξ) k) (st (0, Ξ) (Function.update h i (rowOf shade Ξ i)), st (0, Ξ) (Function.update k i (rowOf shade Ξ i))) := by
  set R := rowOf shade Ξ i with hR
  set S := sig 7 (palette shade).card 0 Ξ (seat i) (rk (palette shade) (shade i)) with hS
  have hRl : R ≤ Ξ - 3 / 2 := row_far Ξ i
  have z0 : |((0, Ξ) : ℝ × ℝ).1| < 1 / 3 := by show |(0 : ℝ)| < _; rw [abs_zero]; norm_num
  have z5 := home_abs Ξ
  have F : Fix shade (st (0, Ξ) h) (st (0, Ξ) h) (Equiv.refl _) 3 :=
    ⟨odd7, seven, two_shades, shade_twice, st_cells (by linarith), st_cells (by linarith), st_leads (by linarith)⟩
  have r1 := rk_pos (mem_palette shade i)
  have r2 := rk_le (palette shade) (shade i)
  obtain ⟨-, S2, -, -, S5⟩ := F.facts (p := S) (Ξ := Ξ) hi r1 r2 (by rw [st_f hi])
  have S5' : |S.1| < 2 / 5 := by linarith
  have esig : ∀ {L : ℝ × ℝ} {g : Fin 7 → ℝ}, signalFor shade (st L g) 0 Ξ i = S := fun {L g} => by unfold signalFor; rw [st_f hi]
  have rf : ∀ j, Ξ ≠ rowOf shade Ξ j := off_far Ξ
  -- out
  have A1 : Lc q (st (0, Ξ) h, st (0, Ξ) k) (st S h, st S k) := by
    obtain ⟨hSv, hO⟩ := serves (L := (0, Ξ)) (Ξ := Ξ) hi z0 le_rfl zero_le_one (by unfold onWay; exact Prod.ext (by simp) (by simp)) good fun h => absurd h (lt_irrefl _)
    refine lead_to (fun Q hQ => ?_) ?_ z5 S5' hf hp (d := ((signalFor shade (st (0, Ξ) h) 0 Ξ i).1, (signalFor shade (st (0, Ξ) h) 0 Ξ i).2 - Ξ))
    · obtain ⟨t, ht, -⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) (SevenHeightFinal.facts_of seven F.hc hQ)
      have := goes_first odd7 (st_team z0) F.hc F.hl rfl hSv hO hi (by rw [st_f hi, xi]; exact rf i) (fun j hj hji hr => by
        rw [st_f hj] at hr ⊢; rw [st_f hi]; exact hfirst j hj hji hr) hQ ht
      rw [this] at ht; exact ht
    · rw [esig]
      exact ⟨1, zero_le_one, le_rfl, by unfold partWay; exact Prod.ext (by simp) (by simp), .inl rfl⟩
  -- the call
  have A2 : Lc q (st S h, st S k) (st S h, st S (Function.update k i R)) := by
    obtain ⟨Q, hQ⟩ := sight_ex (st S h) shade i (st S h i).2
    obtain ⟨g, g1, g2, g3⟩ := other_shade i
    have hs := obeys_any (σ := 1) (k := rk (palette shade) (shade i)) (Ξ := Ξ) odd7 seven (st_cells (by linarith)) (st_leads (by linarith)) hi ⟨r1, r2⟩ (by rw [st_f hi]; rfl)
      (by rw [st_f hi, xi]; exact ⟨by show R < Ξ; linarith, le_rfl⟩)
      (fun j hj hji => by
        rw [st_f hj, st_f hi]
        rcases good j hj with g | g
        · exact .inr ⟨g, fun hlt => rf j (g.symm.trans (near j hj hlt))⟩
        · exact .inl g)
      ⟨g, g1, g2, fun h => g3 (by rw [rk_shade, rk_shade] at h; exact Fin.ext (by omega))⟩ hQ
    refine .single ⟨look_act (z := (seat i, R)) (by rw [st_f hi, st_f hi, yi, xi]) hQ hs
      (upd_st hi (Function.update_self ..) fun j hj _ => Function.update_of_ne hj ..).symm ?_, live_st S5' hf (by rw [Function.update_of_ne hfi]; exact hp)⟩
    rw [st_f hi]
    have hrow : row Ξ (rk (palette shade) (shade i)) = R := rfl
    have := toward_down (q := q) (p := (seat i, h i)) (D := row Ξ (rk (palette shade) (shade i)) - h i) (w := R - h i) (by rw [hrow]; linarith) (by rw [hrow]) (by linarith) q0 (by linarith)
    rwa [show ((seat i, h i).1, (seat i, h i).2 + (R - h i)) = (seat i, R) from Prod.ext rfl (by simp)] at this
  -- the follower goes to its row
  have hp' : Function.update k i R f ≠ Function.update h i R f := by rw [Function.update_of_ne hfi, Function.update_of_ne hfi]; exact hp
  have A3 : Lc q (st S h, st S (Function.update k i R)) (st S (Function.update h i R), st S (Function.update k i R)) :=
    goes_to hi (by rw [Function.update_self]) (by linarith) S5' hf hp'
  -- home
  have A4 : Lc q (st S (Function.update h i R), st S (Function.update k i R)) (st (0, Ξ) (Function.update h i R), st (0, Ξ) (Function.update k i R)) := by
    have hu : ∀ j, j ≠ i → Function.update h i R j = h j := fun j hj => Function.update_of_ne hj ..
    have hv : Function.update h i R i = R := Function.update_self ..
    refine lead_to (home_look hi ho S5 esig.symm (fun j hj => ?_) (fun j hj hlt => ?_) hv (by rw [hu o hoi, xo]; exact rf o) S2 (by rw [hv, hu o hoi, xo]; linarith)).1
      (arrives rfl (by show Ξ = Ξ - S.2 + S.2; ring)) S5' z5 hf hp'
    · by_cases hj' : j = i
      · rw [hj', hv]; exact .inr rfl
      · rw [hu j hj']; exact good j hj
    · have hj' : j ≠ i := fun h' => by rw [h'] at hlt; exact lt_irrefl _ hlt
      rw [hu j hj']; exact near j hj hlt
  exact A1.trans (A2.trans (A3.trans A4))

end events

/-! ## The run -/

section run

variable {q : ℝ}

/-- The level between: a wrong call of robot `4` under `W` leads to the level `-1/10`, where the targets of rule W are reached. -/
def W : ℝ := -(1 / 10) - Z

/-- The part of the way from `(0, Z)` to the signal point of robot `5` at which the leader is stopped. -/
def share : ℝ := (Z - W + D 3) / D 4

theorem counts : -(1 / 20) < Z ∧ Z ≤ -(1 / 25) ∧ W < Z - 1 / 1000 ∧ -(3 / 50) < W ∧ 0 < share ∧ share < 1 ∧ share * D 4 = Z - W + D 3 ∧ 1 / 100 < share * C 4 ∧ share * C 4 + 1 / 100 ≤ C 3 ∧
    W - D 3 = -(1 / 10) - D 2 := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩, g1, g2⟩ := bounds
  have hz : Z = D 2 - D 3 := rfl
  have hw : W = -(1 / 10) - Z := rfl
  have hp : share * D 4 = Z - W + D 3 := div_mul_cancel₀ _ (by linarith)
  have p0 : 0.7 ≤ share := (le_div_iff₀ (by linarith)).2 (by linarith)
  have p1 : share ≤ 0.9 := (div_le_iff₀ (by linarith)).2 (by linarith)
  obtain ⟨q1, q2⟩ := between (by norm_num) p0 p1 (by norm_num) c1 c2
  norm_num at q1 q2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hp, ?_, ?_, ?_⟩ <;> linarith

/-- **To the wrong signal point.**  The leader is stopped on its way to robot `5`, the level falls to `W`, and the leader goes sideways to the signal point of robot `4` for the wrong rank under `W`. -/
theorem part_to_call (q0 : 0 ≤ q) (q1 : q ≤ 1 / 100) : Ch q (-(7 / 2)) (st (0, Z) (hts (Z - 5 / 2) (Z - 5 / 2) Z), st (0, Z) (hts (-(7 / 2)) (Z - 5 / 2) (-(1 / 10))))
    (st (C 3, W - D 3) (hts (W - 5 / 2) (Z - 5 / 2) W), st (C 3, W - D 3) (hts (-(7 / 2)) (Z - 5 / 2) (-(1 / 10)))) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, -⟩ := numbers
  obtain ⟨z1, z2, w1, w2, p0, p1, p2, p3, p4, p5⟩ := counts
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = -(7 / 2) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = -(1 / 10) := ⟨_, rfl⟩
  rw [← hA, ← hU]
  rw [← hU] at p5
  have yh : ∀ {t : ℝ}, -(1 / 2) ≤ t → t ≤ 0 → -(1 / 2) ≤ ((0, t) : ℝ × ℝ).2 ∧ ((0, t) : ℝ × ℝ).2 ≤ 0 := fun h h' => ⟨h, h'⟩
  have y3 : ∀ x : ℝ, -(1 / 2) ≤ ((x, W - D 3) : ℝ × ℝ).2 ∧ ((x, W - D 3) : ℝ × ℝ).2 ≤ 0 := fun x => by constructor <;> simp only <;> linarith
  have low : ∀ {p : Prop}, p ∨ Z - 5 / 2 ≤ Z - 5 / 2 ∧ A = A := .inr ⟨le_rfl, rfl⟩
  have low' : ∀ {p : Prop}, p ∨ W - 5 / 2 ≤ Z - 5 / 2 ∧ A = A := .inr ⟨by linarith, rfl⟩
  have pen : A < Z - 5 / 2 := by linarith
  have pen' : A < W - 5 / 2 := by linarith
  have b1 : |((share * C 4, W - D 3) : ℝ × ℝ).1| = share * C 4 := abs_of_pos (by linarith)
  have xb : (0 : ℝ) ≤ ((share * C 4, W - D 3) : ℝ × ℝ).1 := by simp only; linarith
  have x3 : (0 : ℝ) ≤ ((C 3, W - D 3) : ℝ × ℝ).1 := by simp only; linarith
  have d3 : |((C 3, W - D 3) : ℝ × ℝ).1| = C 3 := abs_of_pos (by linarith)
  -- towards robot 5, stopped
  have E1 : Ch q A (st (0, Z) (hts (Z - 5 / 2) (Z - 5 / 2) Z), st (0, Z) (hts A (Z - 5 / 2) U))
      (st (share * C 4, W - D 3) (hts (Z - 5 / 2) (Z - 5 / 2) Z), st (share * C 4, W - D 3) (hts A (Z - 5 / 2) U)) :=
    out (f := 5) (s := share) (by decide) (good_mid rfl (.inr rfl)) (off_far Z 5) (fun j hj hj5 hr => by
        have h2 : j ≠ 2 := fun h => hr (by rw [h]; exact (row_mid (.inl rfl) Z).symm)
        have h4 : j ≠ 4 := fun h => hr (by rw [h]; exact (row_mid (.inr rfl) Z).symm)
        clear hr
        fin_cases j <;> first | exact absurd rfl h2 | exact absurd rfl h4 | exact absurd rfl hj | exact absurd rfl hj5 | (unfold seat; norm_num [abs_of_neg, abs_of_pos])) p0.le p1.le
      (by rw [show rk (palette shade) (shade 5) = 1 from by rw [rk_shade]; rfl, sig_five]; unfold onWay; exact Prod.ext (by simp) (by simp only; linear_combination p2))
      (.inr (by simp only; nlinarith [sq_nonneg (W - D 3 - Z)]))
      (mid_hts (home_abs Z) (yh (by linarith) (by linarith)) (by linarith) (by linarith) (by linarith) low (.inr ⟨by linarith, pen, le_refl (0 : ℝ)⟩) (.inl pen))
      (mid_hts (by rw [b1]; linarith) (y3 _) (by linarith) (by linarith) (by linarith) low (.inr ⟨by linarith, pen, xb⟩) (.inl pen))
  -- the others pass `W`, robot 2 its row under `W`
  have E2 : Ch q A (st (share * C 4, W - D 3) (hts (Z - 5 / 2) (Z - 5 / 2) Z), st (share * C 4, W - D 3) (hts A (Z - 5 / 2) U))
      (st (share * C 4, W - D 3) (hts (W - 5 / 2) (Z - 5 / 2) W), st (share * C 4, W - D 3) (hts A (Z - 5 / 2) U)) :=
    falls pen' (by linarith) le_rfl le_rfl (by linarith) (by linarith) (by rw [b1]; linarith) (y3 _) (by linarith) (by linarith) (by linarith) low low' (.inr ⟨by linarith, xb⟩)
  -- sideways to the wrong signal point of robot 4 under `W`
  have E3 : Ch q A (st (share * C 4, W - D 3) (hts (W - 5 / 2) (Z - 5 / 2) W), st (share * C 4, W - D 3) (hts A (Z - 5 / 2) U))
      (st (C 3, W - D 3) (hts (W - 5 / 2) (Z - 5 / 2) W), st (C 3, W - D 3) (hts A (Z - 5 / 2) U)) := by
    have := side (q := q) (A := A) (L := (share * C 4, W - D 3)) (σ := 1) (s := share * C 4) (t := C 3) (v := W - D 3) (H := W) (h := hts (W - 5 / 2) (Z - 5 / 2) W)
      (k := hts A (Z - 5 / 2) U) (.inl rfl)
      (by rw [one_mul]) (by linarith) (by linarith) (by linarith) q0 (i := 0) (j := 1) (b := 4) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl (by linarith) (by show Z - 5 / 2 ≠ W; intro h; linarith) (by rw [row_mid (.inr rfl)]; show Z - 5 / 2 ≠ W - 5 / 2; intro h; linarith)
      (by rw [rk_mid (.inr rfl), sig_four]; intro h; have := congrArg Prod.fst h; simp only at this; linarith) (by show Z - 5 / 2 + 3 / 4 < W - D 3; linarith)
    rw [one_mul] at this
    exact this (mid_hts (by rw [b1]; linarith) (y3 _) (by linarith) (by linarith) (by linarith) low' (.inr ⟨by linarith, pen', xb⟩) (.inl pen'))
      (mid_hts (by rw [d3]; linarith) (y3 _) (by linarith) (by linarith) (by linarith) low' (.inr ⟨by linarith, pen', x3⟩) (.inl pen'))
  exact E1.trans (E2.trans E3)

/-- **The second wrong call, and the level `-1/10`**, where all old targets of the robots `0, 1, 5, 6` are.  Robot `4` is called for the wrong rank under `W`; the leader goes sideways to its right signal point under `-1/10`, all
come to that level, and the leader goes home. -/
theorem part_from_call (q0 : 0 ≤ q) (q1 : q ≤ 1 / 100) : Ch q (-(7 / 2)) (st (C 3, W - D 3) (hts (W - 5 / 2) (Z - 5 / 2) W), st (C 3, W - D 3) (hts (-(7 / 2)) (Z - 5 / 2) (-(1 / 10))))
    (st (0, -(1 / 10)) (hts (-(1 / 10) - 5 / 2) (-(1 / 10) - 5 / 2) (-(1 / 10))), st (0, -(1 / 10)) (hts (-(7 / 2)) (W - 7 / 2) (-(1 / 10)))) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, -⟩ := numbers
  obtain ⟨z1, z2, w1, w2, p0, p1, p2, p3, p4, p5⟩ := counts
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = -(7 / 2) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = -(1 / 10) := ⟨_, rfl⟩
  rw [← hA, ← hU]
  rw [← hU] at p5
  have yh : ∀ {t : ℝ}, -(1 / 2) ≤ t → t ≤ 0 → -(1 / 2) ≤ ((0, t) : ℝ × ℝ).2 ∧ ((0, t) : ℝ × ℝ).2 ≤ 0 := fun h h' => ⟨h, h'⟩
  have y3 : ∀ x : ℝ, -(1 / 2) ≤ ((x, W - D 3) : ℝ × ℝ).2 ∧ ((x, W - D 3) : ℝ × ℝ).2 ≤ 0 := fun x => by constructor <;> simp only <;> linarith
  have low' : ∀ {p : Prop}, p ∨ W - 5 / 2 ≤ Z - 5 / 2 ∧ A = A := .inr ⟨by linarith, rfl⟩
  have low2 : ∀ {p : Prop}, p ∨ U - 5 / 2 ≤ Z - 5 / 2 ∧ A = A := .inr ⟨by linarith, rfl⟩
  have pen' : A < W - 5 / 2 := by linarith
  have pen2 : A < U - 5 / 2 := by linarith
  have x3 : (0 : ℝ) ≤ ((C 3, W - D 3) : ℝ × ℝ).1 := by simp only; linarith
  have x2 : (0 : ℝ) ≤ ((C 2, W - D 3) : ℝ × ℝ).1 := by simp only; linarith
  have d3 : |((C 3, W - D 3) : ℝ × ℝ).1| = C 3 := abs_of_pos (by linarith)
  have d2 : |((C 2, W - D 3) : ℝ × ℝ).1| = C 2 := abs_of_pos (by linarith)
  -- the second wrong call
  have E4 : Ch q A (st (C 3, W - D 3) (hts (W - 5 / 2) (Z - 5 / 2) W), st (C 3, W - D 3) (hts A (Z - 5 / 2) U))
      (st (C 3, W - D 3) (hts (W - 5 / 2) (Z - 5 / 2) W), st (C 3, W - D 3) (hts A (W - 7 / 2) U)) := by
    refine obeys (i := 4) (r := 3) (Ξ := W) (t := W - 7 / 2) (by decide) ⟨by norm_num, le_rfl⟩ (by rw [d3]; linarith) (sig_four W 3).symm
      (by rw [(rows_eq W).2]; exact ⟨by show W - 7 / 2 < Z - 5 / 2; linarith, by show Z - 5 / 2 ≤ W; linarith⟩)
      (fun j hj hji => ?_) ⟨2, by decide, by decide, by rw [rk_mid (.inl rfl)]; norm_num⟩ rfl (by rw [(rows_eq W).2]) q0
      (by show q ≤ Z - 5 / 2 - (W - 7 / 2); linarith) rfl (fun j h4 h3 => ?_)
      (mid_hts (by rw [d3]; linarith) (y3 _) (by linarith) (by linarith) (by linarith) low' (.inr ⟨by linarith, pen', x3⟩) (.inl pen'))
    · by_cases h2 : j = 2
      · subst h2; exact .inl (row_mid (.inl rfl) W).symm
      · exact .inr ⟨hts_g j h2 hj hji, by rw [seat_four, abs_one]; exact near_two j hj⟩
    · by_cases h2 : j = 2
      · subst h2; rfl
      · rw [hts_g j h2 h3 h4, hts_g j h2 h3 h4]
  -- robot 4 passes its row under `-1/10`
  have E5 : Ch q A (st (C 3, W - D 3) (hts (W - 5 / 2) (Z - 5 / 2) W), st (C 3, W - D 3) (hts A (W - 7 / 2) U))
      (st (C 3, W - D 3) (hts (W - 5 / 2) (U - 5 / 2) W), st (C 3, W - D 3) (hts A (W - 7 / 2) U)) :=
    falls pen' le_rfl (by linarith) (by linarith) (by linarith) le_rfl (by rw [d3]; linarith) (y3 _) (by linarith) (by linarith) (by linarith) low' low' (.inr ⟨by linarith, x3⟩)
  -- sideways to its right signal point under `-1/10`
  have E6 : Ch q A (st (C 3, W - D 3) (hts (W - 5 / 2) (U - 5 / 2) W), st (C 3, W - D 3) (hts A (W - 7 / 2) U))
      (st (C 2, W - D 3) (hts (W - 5 / 2) (U - 5 / 2) W), st (C 2, W - D 3) (hts A (W - 7 / 2) U)) := by
    have := side (q := q) (A := A) (L := (C 3, W - D 3)) (σ := 1) (s := C 3) (t := C 2) (v := W - D 3) (H := W) (h := hts (W - 5 / 2) (U - 5 / 2) W)
      (k := hts A (W - 7 / 2) U) (.inl rfl)
      (by rw [one_mul]) (by linarith) (by linarith) (by linarith) q0 (i := 0) (j := 1) (b := 4) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl (by linarith) (by show U - 5 / 2 ≠ W; intro h; linarith) (by rw [row_mid (.inr rfl)]; show U - 5 / 2 ≠ W - 5 / 2; intro h; linarith)
      (by rw [rk_mid (.inr rfl), sig_four]; intro h; have := congrArg Prod.fst h; simp only at this; linarith) (by show U - 5 / 2 + 3 / 4 < W - D 3; linarith)
    rw [one_mul] at this
    exact this (mid_hts (by rw [d3]; linarith) (y3 _) (by linarith) (by linarith) (by linarith) low' (.inr ⟨by linarith, pen', x3⟩) (.inl pen'))
      (mid_hts (by rw [d2]; linarith) (y3 _) (by linarith) (by linarith) (by linarith) low' (.inr ⟨by linarith, pen', x2⟩) (.inl pen'))
  -- all come to the level `-1/10`
  have E7 : Ch q A (st (C 2, W - D 3) (hts (W - 5 / 2) (U - 5 / 2) W), st (C 2, W - D 3) (hts A (W - 7 / 2) U))
      (st (C 2, W - D 3) (hts (U - 5 / 2) (U - 5 / 2) U), st (C 2, W - D 3) (hts A (W - 7 / 2) U)) :=
    falls pen2 (by linarith) (by linarith) le_rfl le_rfl (by linarith) (by rw [d2]; linarith) (y3 _) (by linarith) (by linarith) (by linarith) low' low2 (.inr ⟨by linarith, x2⟩)
  -- home
  have E8 : Ch q A (st (C 2, W - D 3) (hts (U - 5 / 2) (U - 5 / 2) U), st (C 2, W - D 3) (hts A (W - 7 / 2) U))
      (st (0, U) (hts (U - 5 / 2) (U - 5 / 2) U), st (0, U) (hts A (W - 7 / 2) U)) :=
    SevenOddArrive.home (f := 4) (o := 0) (by decide) (by decide) (by rw [d2]; exact n3) (by
        unfold signalFor; rw [st_f (by decide), rk_mid (.inr rfl), sig_four, p5]) (good_mid rfl (.inr rfl))
      (fun j hj hlt => absurd (by rwa [seat_four, abs_one] at hlt) (near_two j hj)) (row_mid (.inr rfl) U).symm (off_far U 0)
      (by show W - D 3 < U; linarith) (by show U - 5 / 2 ≠ U; intro h; linarith)
      (mid_hts (by rw [d2]; linarith) (y3 _) (by linarith) (by linarith) (by linarith) low2 (.inr ⟨by linarith, pen2, x2⟩) (.inl pen2))
      (mid_hts (home_abs U) (yh (by linarith) (by linarith)) (by linarith) (by linarith) (by linarith) low2 (.inr ⟨by linarith, pen2, le_refl (0 : ℝ)⟩) (.inl pen2))
  exact E4.trans (E5.trans (E6.trans (E7.trans E8)))

/-- The heights in the final phase: robot `0` is on the level `-1/10`, all others are on their rows under it, robot `2` perhaps lower, at `a`. -/
def lasts (a : ℝ) : Fin 7 → ℝ := ![-(1 / 10), -(1 / 10) - 7 / 2, a, -(1 / 10), -(1 / 10) - 5 / 2, -(1 / 10) - 3 / 2, -(1 / 10) - 7 / 2]

/-- The targets then: only the robots `2` and `4` are on their way. -/
def goals : Fin 7 → ℝ := ![-(1 / 10), -(1 / 10) - 7 / 2, -(7 / 2), -(1 / 10), W - 7 / 2, -(1 / 10) - 3 / 2, -(1 / 10) - 7 / 2]

theorem rows_all (Ξ : ℝ) : rowOf shade Ξ 0 = Ξ - 3 / 2 ∧ rowOf shade Ξ 1 = Ξ - 7 / 2 ∧ rowOf shade Ξ 2 = Ξ - 5 / 2 ∧ rowOf shade Ξ 4 = Ξ - 5 / 2 ∧ rowOf shade Ξ 5 = Ξ - 3 / 2 ∧
    rowOf shade Ξ 6 = Ξ - 7 / 2 := by
  have e0 : ((shade 0 : Fin 3) : ℕ) = 0 := rfl
  have e1 : ((shade 1 : Fin 3) : ℕ) = 2 := rfl
  have e2 : ((shade 2 : Fin 3) : ℕ) = 1 := rfl
  have e4 : ((shade 4 : Fin 3) : ℕ) = 1 := rfl
  have e5 : ((shade 5 : Fin 3) : ℕ) = 0 := rfl
  have e6 : ((shade 6 : Fin 3) : ℕ) = 2 := rfl
  simp only [row_shade, e0, e1, e2, e4, e5, e6]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring

/-- **The robots `5`, `1` and `6` are served** in this order, while `2` and `4` stay on their rows with their old targets.  Then the leader is at home, and all followers but `0` are exactly on their rows. -/
theorem part_serve (q0 : 0 ≤ q) (q1 : q ≤ 1 / 100) : Lc q (st (0, -(1 / 10)) (hts (-(1 / 10) - 5 / 2) (-(1 / 10) - 5 / 2) (-(1 / 10))), st (0, -(1 / 10)) (hts (-(7 / 2)) (W - 7 / 2) (-(1 / 10))))
    (st (0, -(1 / 10)) (lasts (-(1 / 10) - 5 / 2)), st (0, -(1 / 10)) goals) := by
  obtain ⟨R0, R1, R2, R4, R5, R6⟩ := rows_all (-(1 / 10))
  have s0 : |seat 0| = 3 ∧ seat 0 = -3 := by unfold seat; norm_num
  have s1 : |seat 1| = 2 ∧ seat 1 = -2 := by unfold seat; norm_num
  have s2 : |seat 2| = 1 ∧ seat 2 = -1 := by unfold seat; norm_num
  have s4 : |seat 4| = 1 ∧ seat 4 = 1 := by unfold seat; norm_num
  have s5 : |seat 5| = 2 ∧ seat 5 = 2 := by unfold seat; norm_num
  have s6 : |seat 6| = 3 ∧ seat 6 = 3 := by unfold seat; norm_num
  have six : ∀ {P : Fin 7 → Prop}, P 0 → P 1 → P 2 → P 4 → P 5 → P 6 → ∀ j, j ≠ 3 → P j := fun {P} a b c d e f j hj => by
    fin_cases j <;> first | assumption | exact absurd rfl hj
  set U : ℝ := -(1 / 10) with hU
  have nn : ∀ {a b : ℝ}, a = b → a ≠ b → False := fun h h' => h' h
  have B1 := serve_one (q := q) (i := 5) (o := 0) (f := 2) (Ξ := U) (h := hts (U - 5 / 2) (U - 5 / 2) U) (k := hts (-(7 / 2)) (W - 7 / 2) U) (by decide) (by decide) (by decide) (by decide) (by decide)
    (six (.inl rfl) (.inl rfl) (.inr R2.symm) (.inr R4.symm) (.inl rfl) (.inl rfl))
    (six (fun h => by rw [s0.1, s5.1] at h; norm_num at h) (fun h => by rw [s1.1, s5.1] at h; norm_num at h) (fun _ => R2.symm) (fun _ => R4.symm) (fun h => absurd h (lt_irrefl _))
      (fun h => by rw [s6.1, s5.1] at h; norm_num at h))
    (six (fun _ _ => .inl (by rw [s5.1, s0.1]; norm_num)) (fun _ _ => .inr ⟨by rw [s5.1, s1.1], by rw [s5.2, s1.2]; norm_num⟩) (fun _ h => absurd R2.symm h) (fun _ h => absurd R4.symm h)
      (fun h => absurd rfl h) (fun _ _ => .inl (by rw [s5.1, s6.1]; norm_num)))
    rfl rfl rfl (by show -(7 / 2) ≠ U - 5 / 2; rw [hU]; norm_num) q0 q1
  rw [R5] at B1
  have B2 := serve_one (q := q) (i := 1) (o := 0) (f := 2) (Ξ := U) (h := Function.update (hts (U - 5 / 2) (U - 5 / 2) U) 5 (U - 3 / 2)) (k := Function.update (hts (-(7 / 2)) (W - 7 / 2) U) 5 (U - 3 / 2))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (six (.inl rfl) (.inl rfl) (.inr R2.symm) (.inr R4.symm) (.inr R5.symm) (.inl rfl))
    (six (fun h => by rw [s0.1, s1.1] at h; norm_num at h) (fun h => absurd h (lt_irrefl _)) (fun _ => R2.symm) (fun _ => R4.symm) (fun _ => R5.symm)
      (fun h => by rw [s6.1, s1.1] at h; norm_num at h))
    (six (fun _ _ => .inl (by rw [s1.1, s0.1]; norm_num)) (fun h => absurd rfl h) (fun _ h => absurd R2.symm h) (fun _ h => absurd R4.symm h) (fun _ h => absurd R5.symm h)
      (fun _ _ => .inl (by rw [s1.1, s6.1]; norm_num)))
    rfl rfl rfl (by show -(7 / 2) ≠ U - 5 / 2; rw [hU]; norm_num) q0 q1
  rw [R1] at B2
  have B3 := serve_one (q := q) (i := 6) (o := 0) (f := 2) (Ξ := U) (h := Function.update (Function.update (hts (U - 5 / 2) (U - 5 / 2) U) 5 (U - 3 / 2)) 1 (U - 7 / 2))
    (k := Function.update (Function.update (hts (-(7 / 2)) (W - 7 / 2) U) 5 (U - 3 / 2)) 1 (U - 7 / 2)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (six (.inl rfl) (.inr R1.symm) (.inr R2.symm) (.inr R4.symm) (.inr R5.symm) (.inl rfl))
    (six (fun h => by rw [s0.1, s6.1] at h; norm_num at h) (fun _ => R1.symm) (fun _ => R2.symm) (fun _ => R4.symm) (fun _ => R5.symm) (fun h => absurd h (lt_irrefl _)))
    (six (fun _ _ => .inr ⟨by rw [s6.1, s0.1], by rw [s6.2, s0.2]; norm_num⟩) (fun _ h => absurd R1.symm h) (fun _ h => absurd R2.symm h) (fun _ h => absurd R4.symm h)
      (fun _ h => absurd R5.symm h) (fun h => absurd rfl h))
    rfl rfl rfl (by show -(7 / 2) ≠ U - 5 / 2; rw [hU]; norm_num) q0 q1
  rw [R6] at B3
  have eh : Function.update (Function.update (Function.update (hts (U - 5 / 2) (U - 5 / 2) U) 5 (U - 3 / 2)) 1 (U - 7 / 2)) 6 (U - 7 / 2) = lasts (U - 5 / 2) := by
    funext j; fin_cases j <;> rfl
  have ek : Function.update (Function.update (Function.update (hts (-(7 / 2)) (W - 7 / 2) U) 5 (U - 3 / 2)) 1 (U - 7 / 2)) 6 (U - 7 / 2) = goals := by
    funext j; fin_cases j <;> rfl
  rw [eh, ek] at B3
  exact B1.trans (B2.trans B3)

/-- **The final phase**: all followers but robot `0` are exactly on the pattern. -/
theorem last_in : LastPhase shade (st (0, -(1 / 10)) (lasts (-(1 / 10) - 5 / 2))) 3 := by
  refine ⟨rfl, 0, -(1 / 10) - 1 / 2, ?_⟩
  obtain ⟨-, R1, R2, R4, R5, R6⟩ := rows_all (-(1 / 10))
  have key : ∀ j, j ≠ 3 ∧ j ≠ 0 → (st (0, -(1 / 10)) (lasts (-(1 / 10) - 5 / 2)) j).2 = -(1 / 10) - 1 / 2 - rr shade j := by
    rintro j ⟨h3, h0⟩
    have : lasts (-(1 / 10) - 5 / 2) j = rowOf shade (-(1 / 10)) j := by
      fin_cases j
      · exact absurd rfl h0
      · exact R1.symm
      · exact R2.symm
      · exact absurd rfl h3
      · exact R4.symm
      · exact R5.symm
      · exact R6.symm
    rw [st_f h3]
    show lasts _ j = _
    rw [this, row_eq]; ring
  exact ⟨fun j hj => by rw [key j hj]; constructor <;> linarith, fun j g hj _ h _ => absurd (key j hj) h⟩

/-- **It is left** when robot `2` is `1/2` lower: no level `M` and no exempt follower are left. -/
theorem last_out : ¬ LastPhase shade (st (0, -(1 / 10)) (lasts (-(1 / 10) - 3))) 3 := by
  rintro ⟨-, i, M, h, -⟩
  have hr : ∀ j, rr shade j = ((shade j : Fin 3) : ℕ) + 1 := rk_shade
  have g0 : i ≠ 0 → _ := fun hi => h 0 ⟨by decide, hi.symm⟩
  have g2 : i ≠ 2 → _ := fun hi => h 2 ⟨by decide, hi.symm⟩
  have g4 : i ≠ 4 → _ := fun hi => h 4 ⟨by decide, hi.symm⟩
  have g5 : i ≠ 5 → _ := fun hi => h 5 ⟨by decide, hi.symm⟩
  rw [hr, show ((shade 0 : Fin 3) : ℕ) = 0 from rfl] at g0
  rw [hr, show ((shade 2 : Fin 3) : ℕ) = 1 from rfl] at g2
  rw [hr, show ((shade 4 : Fin 3) : ℕ) = 1 from rfl] at g4
  rw [hr, show ((shade 5 : Fin 3) : ℕ) = 0 from rfl] at g5
  have g0 : i ≠ 0 → M - ((0 + 1 : ℕ) : ℝ) - 1 / 4 ≤ -(1 / 10) ∧ -(1 / 10) ≤ M - ((0 + 1 : ℕ) : ℝ) := g0
  have g2 : i ≠ 2 → M - ((1 + 1 : ℕ) : ℝ) - 1 / 4 ≤ -(1 / 10) - 3 ∧ -(1 / 10) - 3 ≤ M - ((1 + 1 : ℕ) : ℝ) := g2
  have g4 : i ≠ 4 → M - ((1 + 1 : ℕ) : ℝ) - 1 / 4 ≤ -(1 / 10) - 5 / 2 ∧ -(1 / 10) - 5 / 2 ≤ M - ((1 + 1 : ℕ) : ℝ) := g4
  have g5 : i ≠ 5 → M - ((0 + 1 : ℕ) : ℝ) - 1 / 4 ≤ -(1 / 10) - 3 / 2 ∧ -(1 / 10) - 3 / 2 ≤ M - ((0 + 1 : ℕ) : ℝ) := g5
  push_cast at g0 g2 g4 g5
  by_cases h0 : i = 0
  · have a := g2 (by rw [h0]; decide)
    have b := g4 (by rw [h0]; decide)
    linarith [a.1, a.2, b.1, b.2]
  · have a := g0 h0
    by_cases h4 : i = 4
    · have b := g5 (by rw [h4]; decide)
      linarith [a.1, a.2, b.1, b.2]
    · have b := g4 h4
      linarith [a.1, a.2, b.1, b.2]

variable {δ : ℝ}

/-- **The start is not over there**: robot `2` is on its way with an old target and is not being served, and the robots `0` and `5`, of one rank, are not at one height. -/
theorem out_open {r : Runs δ} {t : ℕ} (ex : plc r 1 0 t = st (0, -(1 / 10)) (lasts (-(1 / 10) - 3))) (ey : tgt r 1 0 t = st (0, -(1 / 10)) goals) : ¬ Over r 1 0 t := by
  obtain ⟨n1, n2, -⟩ := numbers
  have ex : shape 7 1 0 (r.posAt t) = _ := ex
  have ey : shape 7 1 0 (aimAt r t) = _ := ey
  have hL := (home_abs (-(1 / 10))).le
  have hL' : |((0, -(1 / 10)) : ℝ × ℝ).1| ≤ 1 / 2 := by linarith
  have F : Fix shade (st (0, -(1 / 10)) (lasts (-(1 / 10) - 3))) (st (0, -(1 / 10)) goals) (Equiv.refl _) 3 :=
    ⟨odd7, seven, two_shades, shade_twice, st_cells hL', st_cells hL', st_leads hL'⟩
  have fo : ∀ {j}, j ≠ 3 → Foll 7 (st (0, -(1 / 10)) (lasts (-(1 / 10) - 3)) j).1 := fun hj => SevenSideEnds.foll_of (F.inn hj)
  have pend : st (0, -(1 / 10)) goals 2 ≠ st (0, -(1 / 10)) (lasts (-(1 / 10) - 3)) 2 := fun h => by
    have h : -(7 / 2 : ℝ) = -(1 / 10) - 3 := congrArg Prod.snd h
    norm_num at h
  obtain ⟨k1, k2⟩ := open_live F (home_abs _) (by decide : (2 : Fin 7) ≠ 3) pend
  rintro (hc | hs | hm)
  · obtain ⟨⟨-, -, Ξ, hS | hF⟩, -⟩ := hc
    · have hS : Serve shade (shape 7 1 0 (r.posAt t)) (shape 7 1 0 (aimAt r t)) Ξ := hS
      rw [ex, ey] at hS
      rcases (hS.foll 2 (fo (by decide))).2 with ⟨h3, -⟩ | h3
      · exact pend h3
      · obtain ⟨-, -, -, b, l, hl, -, h1, -⟩ := h3
        obtain ⟨rfl, rfl⟩ := F.ld hl
        have h1 := congrArg Prod.fst h1
        unfold signalFor at h1
        rw [st_f (j := 2) (by decide), rk_mid (.inl rfl), sig_two] at h1
        have h1 : (0 : ℝ) = -C 2 := h1
        linarith
    · have hF : Finish shade (shape 7 1 0 (r.posAt t)) (shape 7 1 0 (aimAt r t)) Ξ := hF
      rw [ex, ey] at hF
      have g0 := abs_le.1 (hF.foll 0 (fo (by decide))).2.1
      have g5 := abs_le.1 (hF.foll 5 (fo (by decide))).2.1
      unfold gap at g0 g5
      obtain ⟨R0, -, -, -, R5, -⟩ := rows_all Ξ
      rw [R0] at g0
      rw [R5] at g5
      have g0 : -(1 / 4) ≤ -(1 / 10) - (Ξ - 3 / 2) ∧ -(1 / 10) - (Ξ - 3 / 2) ≤ 1 / 4 := g0
      have g5 : -(1 / 4) ≤ -(1 / 10) - 3 / 2 - (Ξ - 3 / 2) ∧ -(1 / 10) - 3 / 2 - (Ξ - 3 / 2) ≤ 1 / 4 := g5
      linarith [g0.1, g5.2]
  · exact k1 (by rw [← ex, ← ey]; exact hs)
  · exact k2 (by rw [← ex, ← ey]; exact hm)

/-- **A run comes to the final phase and leaves it, and the start is not over.**  Seven robots, three colours, spacing `1`, `0 < δ ≤ 1/100`.  There is an admitted run from idle robots with an `Entry` at `s`, all robots at the height
`0` then, and a `Dropped` row at `t₀`, the hypotheses of `SevenOddWrongCalls.account`; at `t > t₀` the state is `LastPhase`, at `t' > t` it is not; and **at no time from the entry to `t'` the start is over**. -/
theorem last_left (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ r : Runs δ, EAdmitted (axesAt δ) (World seven shade_twice first_inj).1 r ∧ ∃ s t₀ t t', s ≤ t₀ ∧ t₀ < t ∧ t < t' ∧ Entry r 1 0 s ∧ (∀ i, r.posAt s i 1 / 1 = 0) ∧
      Leads (plc r 1 0 s) 0 (3 : Fin 7) ∧ Dropped r 1 0 0 t₀ ∧ (palette shade).card = 3 ∧ LastPhase shade (plc r 1 0 t) (3 : Fin 7) ∧ ¬ LastPhase shade (plc r 1 0 t') (3 : Fin 7) ∧
      ∀ u, s ≤ u → u ≤ t' → ¬ Over r 1 0 u := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := numbers
  have a0 : |((-C 3, 0) : ℝ × ℝ).1| = C 3 := abs_neg_pos (by linarith)
  have a2 : |((-C 2, 0 - D 3) : ℝ × ℝ).1| = C 2 := abs_neg_pos (by linarith)
  have hA : -(7 / 2) < SevenOddArrive.U - 5 / 2 := by linarith
  obtain ⟨r₁, N₂, N₃, N₄, g₁, O₁, m₁, F₁⟩ := opened_ex h0 h1
  have iN := O₁.le₁.trans O₁.le₂
  have S4 := O₁.stop
  have el := level_hts (-C 3)
  have eo := olds_all
  rw [el, eo] at m₁ S4
  -- the first good view, and home
  have H1 : Ch δ (-(7 / 2)) (st (-C 2, 0 - D 3) (hts (Z - 5 / 2) Z Z), st (-C 2, 0 - D 3) (hts (-(7 / 2)) Z (-(1 / 10)))) (st (0, Z) (hts (Z - 5 / 2) Z Z), st (0, Z) (hts (-(7 / 2)) Z (-(1 / 10)))) :=
    SevenOddArrive.home (f := 2) (o := 0) (by decide) (by decide) (by rw [a2]; exact n3) (by
        unfold signalFor; rw [st_f (by decide), rk_mid (.inl rfl), sig_two]; exact Prod.ext rfl (by simp only; unfold Z; ring)) (good_mid rfl (.inl rfl))
      (fun j hj hlt => absurd (by rwa [seat_two, abs_neg, abs_one] at hlt) (near_two j hj)) (row_mid (.inl rfl) Z).symm (off_far Z 0)
      (by show 0 - D 3 < Z; linarith) (by show Z - 5 / 2 ≠ Z; intro h; linarith) (mid_home hA).1 (mid_home hA).2
  have all := (lc_of ((part_one h0.le h1 le_rfl hA).trans (H1.trans ((part_two h0.le h1 hA).trans ((part_to_call h0.le h1).trans (part_from_call h0.le h1)))))).trans (part_serve h0.le h1)
  obtain ⟨r₂, N₅, g₂, E₂, m₂, d2⟩ := chain_ext odd7 two_shades h0 all (live_st (f := 0) (by rw [a0]; linarith) (by decide) (by show -(1 / 10 : ℝ) ≠ 0; norm_num)) g₁ iN F₁ m₁
  have F₂ : Fr (r₂.state N₂) := by rw [E₂.old _ iN]; exact F₁
  have leave : Lc δ (st (0, -(1 / 10)) (lasts (-(1 / 10) - 5 / 2)), st (0, -(1 / 10)) goals) (st (0, -(1 / 10)) (lasts (-(1 / 10) - 3)), st (0, -(1 / 10)) goals) := by
    have := goes_to (q := δ) (L := (0, -(1 / 10))) (M := (0, -(1 / 10))) (h := lasts (-(1 / 10) - 5 / 2)) (k := goals) (i := 2) (f := 2) (t := -(1 / 10) - 3) (by decide)
      (by show -(7 / 2 : ℝ) ≤ _; norm_num) (by show _ ≤ -(1 / 10 : ℝ) - 5 / 2; norm_num) (home_abs _) (by decide)
      (by rw [Function.update_self]; show -(7 / 2 : ℝ) ≠ _; norm_num)
    rwa [show Function.update (lasts (-(1 / 10) - 5 / 2)) 2 (-(1 / 10) - 3) = lasts (-(1 / 10) - 3) from by funext j; fin_cases j <;> rfl] at this
  obtain ⟨r₃, N₆, g₃, E₃, m₃, -⟩ := chain_ext odd7 two_shades h0 leave d2 g₂ (iN.trans E₂.le) F₂ m₂
  obtain ⟨r, hr, sr, -⟩ := fair_run g₃ N₆
  have E := E₂.trans E₃
  have j4 := E₂.le
  have j5 := E₃.le
  have O : Opened r N₂ N₃ N₄ := O₁.congr fun t h => (sr t (by omega)).trans (E.old t h)
  obtain ⟨s, sN, hE, hρ, hl, -, hD, -⟩ := O.entry h0 hr
  have V4 : vis (r.state N₄) = _ := (congrArg vis ((sr N₄ (by omega)).trans (E.old N₄ le_rfl))).trans S4
  have V5 : vis (r.state N₅) = _ := (congrArg vis ((sr N₅ j5).trans (E₃.old N₅ le_rfl))).trans (m₂.vis odd7)
  have V6 : vis (r.state N₆) = _ := (congrArg vis (sr N₆ le_rfl)).trans (m₃.vis odd7)
  have p5 : plc r 1 0 N₅ = st (0, -(1 / 10)) (lasts (-(1 / 10) - 5 / 2)) := congrArg Prod.fst V5
  have p6 : plc r 1 0 N₆ = st (0, -(1 / 10)) (lasts (-(1 / 10) - 3)) := congrArg Prod.fst V6
  have x45 : N₄ ≠ N₅ := fun h => by
    rw [← h, V4] at V5
    have : -C 3 = 0 := congrArg (fun p : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) => (p.1 3).1) V5
    linarith
  have x56 : N₅ ≠ N₆ := fun h => last_out (by rw [← p6, ← h, p5]; exact last_in)
  exact ⟨r, hr, s, N₄, N₅, N₆, by omega, by omega, by omega, hE, hρ, hl, hD, card_shade, by rw [p5]; exact last_in, by rw [p6]; exact last_out,
    open_run h0 hr O hE hl (by omega) hD (fun u h h' => by rw [sr u h']; exact E.ok u h h') (out_open p6 (congrArg Prod.snd V6))⟩

end run

end SevenOddLastPhase

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
