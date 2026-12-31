module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCuts

@[expose] public section


/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `Plunge` is struck from the residual

Hub task 7916, after 7901 (`SevenLastHomeOutCuts.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: from a `Plunge` the start is over in time, or the run comes to a `Reunion` or to `Cuts`.  Neither of these two is shown to end here, nor shown to be impossible.

`SevenLastHomeOutCuts.lean` left three states after `Rising`: `Reunion`, `Plunge` and `Cuts`.  In a `Plunge` the leaders are `Apart` (one colour, which no follower has); only `l` looks, and has a final view for a height above `H`; `l'` is exactly at `(b', H)` with an old target
strictly inside; all followers are exactly on their rows.

## Results

1. **`plunge_on`**: from a `Plunge`, a condition on one state, and whatever came before it: over in time, or a `Reunion` or `Cuts` at some later state.
2. **`rising_bare`**: from `Rising`, over in time, or a `Reunion` or `Cuts`.  This is `rising_cuts` without `Plunge`.
3. **The residual** (`over_or_homeBare`): `over_or_homeCuts` without `Plunge`.  It is **contained in the old one**: `BareLeaves.cuts`, `OutBare.cuts`, `HomeBare.cuts`.  The price is `plungeEpochs` more epochs.
4. `half_one`, `not_mixed`: in a `Plunge` all followers of the half of `l` have one colour.

## Why

* **`l'` leaves its end inwards** (`inn_next`).  Its target is strictly inside, so it does not look before it has left `(b', H)`, and then it is strictly inside.
* **It does not come back, or a `Reunion` comes.**  When it is on its base column or outside again, its target is not inside either (a robot goes on the segment to its target); `l` is not inside; the leaders are `Apart`; so `apart_reunion` applies.
* **`Stays` lasts** (`Dive.next`).  While `l'` is still at its end, more `Lifts` may follow; each is a look of `l` that changes only the target of `l`, which stays on its base column (`lifts_next`).  Once `l'` is strictly inside there is no `Lifts`, which needs both leaders
  on their base columns.  Some follower is more than `1/4` below `H`, for ever (`Core.final_sunk`, `Stays.sunk_next`).
* **The next look of `l`** finds it at rest and not inside.  Each such place is on a `Way` or `Done` (`rest_way`); so by `Stays.ends` and `done_ends` a `Lifts` or a `Spoils` comes.  It is a `Spoils`, and `cuts_of` gives `Cuts` or a `Reunion`.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where it is named.  *Eight* is `n8 : 8 ≤ n`.  *Colours* is
`hu : Hues` (two followers have different colours).  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last
step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Crew* is `C : Crew` for `g`, `g'`.  `hE` gives the number of epochs that is named in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeBare`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeBare` for one of the two leaders; `homeBareEpochs` |
| `outBare_of` | Open, Eight, Low, `h : OutCuts` up to `T₁`, `hE` from `T₁` | PROVED: `OutBare`; `plungeEpochs` |
| `bareLeaves_of` | Open, Eight, Low, `h : CutLeaves` up to `T₁`, `hE` from `T₁` | PROVED: `BareLeaves`; `plungeEpochs` |
| `HomeBare.cuts`, `OutBare.cuts`, `BareLeaves.cuts` | `h`, the new residual | PROVED: the old residual (containment) |
| **`rising_bare`** | Open, Eight, Low, `h : Rising` at `s`, `hE` | PROVED: `Reunion` or `Cuts` at some `u`; `risingBareEpochs` |
| **`plunge_on`** | `P : Plunge` at `t`, Open, Eight, Colours, Low, `hE` | PROVED: `Reunion` or `Cuts` at some `u`; `plungeEpochs` |
| `Dive.next` | `S : Dive` at `t`, Open, Eight, `A : Apart`, Crew, Low, `noR` (no `Reunion` from `t` to `T`), `noS` (no `Spoils` at `t`), `hG`, `hE` (from `t + 1`: `goneEpochs`, `apartEpochs`) | PROVED, one event |
| `inn_next` | `S : Dive`, Duo, `no` (after the event `l'` is inside with its place or its target) | PROVED, one event |
| `lifts_next` | `S : Dive`, `L : Lifts`, Open with `ht`, Crew | PROVED, one event |
| `dive_of` | `P : Plunge`, Duo, Colours, Crew, `K : Stays` for `g`, `g'` | PROVED, one state |
| `rest_way` | `hb : b ≠ 0`, `o` (the place is not inside) | PROVED, one place |
| `not_mixed` | `P : Plunge` | PROVED, one state |
| `half_one` | `P : Plunge`, Crew, `K : Stays` for `g`, `g'`, `hj` (`j` is a follower of the half of `l`) | PROVED, one state |
| `Dive`, `BareLeaves`, `OutBare`, `HomeBare`, `plungeEpochs`, `risingBareEpochs`, `homeBareEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.

**Not covered here.**

* **Whether `Plunge` occurs after `Rising`**: not proved either way, and no state or run with it is given.  By hand (a note on the task) it is expected not to occur.  The results above do not need this.
* **`Cuts`**: what follows it, and whether it occurs, after `Rising` or after a `Plunge`; its own task.
* **`Reunion`**: taken over from `SevenLastHomeOutHalf.lean`; its own task (7905).
* So it is not shown that a `Plunge` is over in time without condition.
* **`Inside`**: taken over as it is; its own task.
* **A false start** (`SomeFalse`), of either leader, taken over as it is; and `Falsely`, with the leaders `Apart` and the half of `l` not `Mixed`.
* **`OldFoll`**, an old target of a follower, taken over as it is; its own task.
* Whether `OutBare` occurs at a first last step.
* **The target of `l'` strictly inside at `t`**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; its own task.  If the targets of both leaders are off their base columns, `HomeBare` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns).
* **`n = 6`**, odd teams, case A2.1.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so does the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
-/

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

namespace SevenLastHomeOutPlunge

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo)
open SevenSeenInside (seenBy)
open SevenNoSink (looks_same)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (ne_of)
open SevenLooseInner (LastStep)
open SevenLooseReturn (LastRise)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOld (not_out)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutBack (Past Edge Falsely goneEpochs)
open SevenLastHomeOutCalled (AllAt SomeFalse OldFoll)
open SevenLastHomeOutFalse (Mixed)
open SevenLastHomeOutHalfway (InHalf Crew Apart)
open SevenLastHomeOutArrived (Rising Inside)
open SevenLastHomeOutRising (Way Done Sunk at_end)
open SevenLastHomeOutHalf (Free Reunion apart_reunion apartEpochs)
open SevenLastHomeOutSpoiled
open SevenLastHomeOutCuts

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g g' f i j p : Fin w.1.n}
  {s t u v σ T T₁ N J τ : ℕ} {H B X Z β : ℝ}

/-! ## 1. One state -/

/-- **In a `Plunge` all followers of the half of `l` have the colour of `g`**: they are exactly on their rows under one height, and within `1/4` of `H`. -/
theorem half_one (P : Plunge r α c b b' l l' H t) (C : Crew r α c b g g') (K : Stays r α c b b' l l' g g' H t) (hj : InHalf r α c b j) : w.1.col j = w.1.col g := by
  obtain ⟨Z, -, rows⟩ := P.rows
  have h1 := (K.half j hj).1
  have h2 := (K.rest g (.inl rfl)).1
  have h3 := rows j hj.1
  have h4 := rows g C.mg.1
  refine SevenLastFalls.rk_close (mem_palette _ j) (mem_palette _ g) ?_
  rw [h3, ← h2, h4] at h1
  unfold rowOf row at h1
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- So the half of `l` is not `Mixed`. -/
theorem not_mixed (P : Plunge r α c b b' l l' H t) : ¬ Mixed r α c b := fun M => by
  obtain ⟨g, g', C, K⟩ := P.state
  obtain ⟨f, f', -, -, h1, h2, h3⟩ := M l
  exact h3 ((half_one P C K h1).trans (half_one P C K h2).symm)

/-- **A robot at rest that is not inside** is on a `Way`, or at the end of one: every place above the home line, on it, or below it. -/
theorem rest_way (hb : b ≠ 0) {z : ℝ × ℝ} (o : 0 ≤ offs b z.1) : Way b H z z ∨ Done b H z z := by
  rcases o.eq_or_lt with o0 | o0
  · rcases lt_trichotomy z.2 H with h | h | h
    · exact .inr (.inl ⟨⟨o, h.le⟩, o, h⟩)
    · have := at_end hb o0.symm h
      exact .inr (.inr (.inr ⟨this, this⟩))
    · exact .inl (.inl ⟨⟨o0.symm, o0.symm⟩, h.le, h⟩)
  rcases lt_trichotomy z.2 (H + min (2 / 5) (offs b z.1) / 4) with h | h | h
  · exact .inr (.inr (.inl ⟨⟨o0, h.le⟩, o0, .inl h⟩))
  · by_cases k : offs b z.1 ≤ 2 / 5
    · have L : SevenMixed.Line b H z := ⟨⟨o, k⟩, by rw [h, min_eq_right k]⟩
      exact .inl (.inr (.inr (.inr ⟨⟨L, L⟩, le_rfl, o0⟩)))
    · have k := not_le.1 k
      exact .inr (.inr (.inl ⟨⟨o0, h.le⟩, o0, .inr ⟨k, by rw [h, min_eq_left k.le]; linarith⟩⟩))
  · exact .inl (.inr (.inl ⟨⟨o, rfl⟩, le_rfl, h⟩))

/-- **The state from a `Plunge` on**, places and targets: `Stays`; some follower is more than `1/4` below `H`; the target of `l` is not inside; `l'` is on its course, and either still exactly at `(b', H)` with its target strictly inside, or strictly inside. -/
structure Dive (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  stays : Stays r α c b b' l l' g g' H t
  sunk : Sunk r α c H t
  aim : 0 ≤ offs b (tgt r α c t l).1
  course : Course r α c b' l' H t
  inn : (plc r α c t l' = (b', H) ∧ offs b' (tgt r α c t l').1 < 0) ∨ offs b' (plc r α c t l').1 < 0

/-- A `Plunge` is such a state, if the followers have two colours. -/
theorem dive_of (P : Plunge r α c b b' l l' H t) (D : Duo r α c e b b' l l') (hu : Hues r α c) (C : Crew r α c b g g') (K : Stays r α c b b' l l' g g' H t) : Dive r α c b b' l l' g g' H t := by
  obtain ⟨f, hf, y, ⟨y0, y1⟩, ey⟩ := P.dive
  have z : offs b (plc r α c t l).1 = 0 := by rw [P.lifts.home, offs_base D.b0]
  have z' : offs b' (plc r α c t l').1 = 0 := by rw [P.lifts.home', offs_base D.b0']
  obtain ⟨β, p, a, Z, ⟨hp, -⟩, ⟨-, hF⟩, -⟩ := P.lifts.view
  refine ⟨K, K.final_sunk D C hu z.le (SevenLastMono.team_in D z.le z'.le) hp hF, P.aim, .inl ⟨f, hf, 0, y, ⟨le_rfl, zero_le_one⟩, ⟨y0.le, y1⟩, ?_, ey⟩, .inl ⟨P.place, ?_⟩⟩
  · rw [P.place]; unfold onWay; exact Prod.ext (by simp) (by simp)
  · rw [ey]
    obtain ⟨h1, -, h3⟩ := ray_in (H := H) D hf y0.le
    exact h1.lt_of_ne fun h => y0.ne' (h3 h.ge)

/-! ## 2. One event -/

/-- **A `Lifts` in this state is a look of `l`**, and `l'` is still at its end; the look leaves the target of `l` on its base column and changes nothing else. -/
theorem lifts_next (S : Dive r α c b b' l l' g g' H t) (L : Lifts r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Crew r α c b g g') :
    Dive r α c b b' l l' g g' H (t + 1) := by
  have D := O.duo
  have z : offs b (plc r α c t l).1 = 0 := by rw [L.home, offs_base D.b0]
  have z' : offs b' (plc r α c t l').1 = 0 := by rw [L.home', offs_base D.b0']
  have tm := SevenLastMono.team_in D z.le z'.le
  have dn : offs b' (tgt r α c t l').1 < 0 := S.inn.elim (fun h => h.2) fun h => absurd z' h.ne
  obtain ⟨β, p, a, Z, ⟨hp, hl⟩, ⟨ha, hF⟩, -⟩ := L.view
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  swap
  · exact absurd (by rw [(D.look hl).1, z']) dn.ne
  obtain ⟨-, e1, hT⟩ := D.look hl
  have keep : ∀ k, k ≠ p → tgt r α c (t + 1) k = tgt r α c t k := fun k hk => by
    rcases D.one t k with ⟨β, -, -, -, h2⟩ | h'
    · exact h2
    · exact absurd (looks_same h'.1 hl) hk
  have fo : ∀ {j}, Fo r α c j → tgt r α c (t + 1) j = tgt r α c t j := fun hj => keep _ (ne_of tm (D.inner t hj).foll hp)
  have kl : tgt r α c (t + 1) l' = tgt r α c t l' := keep l' (Ne.symm (by rintro rfl; exact absurd (by rw [(D.look hl).1, z']) dn.ne))
  have g0 := (S.stays.final D C z.le tm hp hF).1
  obtain ⟨zt, s, -, -, ez, -, h⟩ := SevenSeenOver.lead_go tm D.even hp hT (S.stays.no_home D C L.home) (O.no_wait ht) (fun γ q hq => by
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [not_out D.b0 z.le, not_out D.b0' z'.le]) ha hF ⟨g, (D.inner t C.mg.1).foll, g0⟩
  have h1 : zt.1 = β := by rcases h with ⟨-, h⟩ | ⟨-, h, -⟩ <;> [rw [h]; exact h]
  have h2 : (tgt r α c (t + 1) p).1 = β := by
    rw [ez]; show (plc r α c t p).1 + s * (zt.1 - (plc r α c t p).1) = β
    rw [h1, L.home]; ring
  have K := S.stays
  refine ⟨⟨⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, by rw [e1]; exact K.side, by rw [e1, kl]; exact K.other⟩, fun j hj => ?_, by rw [e1, kl]; exact K.out'⟩, K.sunk_next D S.sunk,
    by rw [h2, offs_base D.b0], ?_, by rw [e1, kl]; exact S.inn⟩
  · rw [e1, fo hj.1]; exact K.half j hj
  · rw [e1, fo hj]; exact K.low j hj
  · rw [e1, fo (by rcases hj with rfl | rfl; exacts [C.mg.1, C.mg'.1])]; exact K.rest j hj
  · rw [e1, fo hj]; exact K.sunk j hj
  · rcases S.course with ⟨f, hf, x, y, hx, hy, ex, ey⟩ | k
    · exact .inl ⟨f, hf, x, y, hx, hy, by rw [e1]; exact ex, by rw [kl]; exact ey⟩
    · exact .inr ⟨by rw [e1]; exact k.inn, by rw [e1]; exact k.top, by rw [e1, kl]; exact k.out, by rw [e1, kl]; exact k.down, by rw [e1, kl]; exact k.one⟩

/-- **One event of `l'`**: from its end with its target strictly inside, or from strictly inside, it stays so, or it comes back to its base column or outside with its target not inside either.  The condition `no` excludes the last case; then a leader strictly inside stays there. -/
theorem inn_next (S : Dive r α c b b' l l' g g' H t) (D : Duo r α c e b b' l l') (no : ¬ (0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1)) :
    ((plc r α c (t + 1) l' = (b', H) ∧ offs b' (tgt r α c (t + 1) l').1 < 0) ∨ offs b' (plc r α c (t + 1) l').1 < 0) ∧
      (offs b' (plc r α c t l').1 < 0 → offs b' (plc r α c (t + 1) l').1 < 0) := by
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have eo : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [e1]; exact offs_mix D.b0' _ _ _
    have key : offs b' (plc r α c t l').1 < 0 → offs b' (plc r α c (t + 1) l').1 < 0 := fun h => by
      by_contra h'
      have h' := not_lt.1 h'
      rw [e2] at no
      have h2 := not_le.1 fun h2 => no ⟨h', h2⟩
      rw [eo] at h'
      rcases b0.eq_or_lt with b0 | b0
      · rw [← b0] at h'; linarith
      · nlinarith [mul_pos b0 (neg_pos.2 h2), mul_nonneg (sub_nonneg.2 b1) (neg_nonneg.2 h.le)]
    refine ⟨?_, key⟩
    rcases S.inn with ⟨h1, h2⟩ | h
    · rcases b0.eq_or_lt with b0 | b0
      · refine .inl ⟨?_, by rw [e2]; exact h2⟩
        rw [e1, ← b0, ← h1]; unfold partWay; exact Prod.ext (by simp) (by simp)
      · right
        rw [eo, h1, offs_base D.b0']
        nlinarith [mul_pos b0 (neg_pos.2 h2)]
    · exact .inr (key h)
  · rw [e1]
    refine ⟨.inr ?_, id⟩
    rcases S.inn with ⟨h1, h2⟩ | h
    · rw [(D.look hl).1, h1, offs_base D.b0'] at h2; exact absurd h2 (lt_irrefl _)
    · exact h

/-- **One event from a `Dive`**, if the leaders are `Apart`, no `Reunion` comes and there is no `Spoils`: it is a `Dive` again, and `l'` stays strictly inside if it is there. -/
theorem Dive.next (S : Dive r α c b b' l l' g g' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (C : Crew r α c b g g') (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (noR : ∀ X v, t ≤ v → v ≤ T → ¬ Reunion r α c b b' l l' X v) (noS : ¬ Spoils r α c b b' l l' H t)
    (hG : r.EpochsBetween (goneEpochs J N) (t + 1) T) (hE : r.EpochsBetween (apartEpochs J N (SevenStartEnds.size δ w.1)) (t + 1) T) :
    Dive r α c b b' l l' g g' H (t + 1) ∧ (offs b' (plc r α c t l').1 < 0 → offs b' (plc r α c (t + 1) l').1 < 0) := by
  have D := O.duo
  have hT := epochs_le hG
  have fin : Stays r α c b b' l l' g g' H (t + 1) → 0 ≤ offs b (tgt r α c (t + 1) l).1 → ¬ (0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1) := fun K a h => by
    obtain ⟨X, v, h1, h2, h3⟩ := apart_reunion O n8 hB hN hJ A ⟨⟨K.side, a⟩, h⟩ hE
    exact noR X v (by omega) h2 h3
  by_cases L : Lifts r α c b b' l l' H t
  · have S' := lifts_next S L O (by omega) C
    exact ⟨S', (inn_next S D (fin S'.stays S'.aim)).2⟩
  · obtain ⟨K, a, k⟩ := stays_run (u := t + 1) O C hB hN hJ S.stays S.aim S.course (fun τ h1 h2 => by
      obtain rfl : τ = t := by omega
      exact not_or.2 ⟨L, noS⟩) hG (t + 1) (by omega) le_rfl
    obtain ⟨h1, h2⟩ := inn_next S D (fin K a)
    exact ⟨⟨K, S.stays.sunk_next D S.sunk, a, k, h1⟩, h2⟩

/-! ## 3. What follows a `Plunge` -/

/-- The epochs of `plunge_on`. -/
@[irreducible] def plungeEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := (1 + (1 + staysEpochs J N S)) + cutEpochs n κ ρ B J N S

/-- **From a `Plunge`: over in time, or a `Reunion`, or `Cuts`.** -/
theorem plunge_on (P : Plunge r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (plungeEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    ∃ u, t ≤ u ∧ u ≤ T ∧ ((∃ X, Reunion r α c b b' l l' X u) ∨ Cuts r α c b b' l l' H u) := by
  have D := O.duo
  have A := P.lifts.apart
  obtain ⟨g, g', C, K₀⟩ := P.state
  by_contra no
  have noR : ∀ X v, t ≤ v → v ≤ T → ¬ Reunion r α c b b' l l' X v := fun X v h1 h2 h3 => no ⟨v, h1, h2, .inl ⟨X, h3⟩⟩
  unfold plungeEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have O₁ := O.mono (epochs_le hE₂)
  have noS : ∀ v, t ≤ v → v ≤ T₁ → Dive r α c b b' l l' g g' H v → ¬ Spoils r α c b b' l l' H v := fun v h1 h2 S L => by
    rcases cuts_of L S.course (fun M => absurd M (not_mixed P)) (fun _ => ⟨g, g', C, S.stays⟩) O n8 hB hN hJ (epochs_earlier h2 hE₂) with ⟨X, x, h3, h4, h5⟩ | h
    · exact noR X x (h1.trans h3) h4 h5
    · exact no ⟨v, h1, h2.trans (epochs_le hE₂), .inr h⟩
  have step : ∀ τ, t ≤ τ → τ + 1 ≤ T₁ → Dive r α c b b' l l' g g' H τ →
      Dive r α c b b' l l' g g' H (τ + 1) ∧ (offs b' (plc r α c τ l').1 < 0 → offs b' (plc r α c (τ + 1) l').1 < 0) := fun τ h1 h2 S => by
    have E := epochs_earlier h2 hE₂
    unfold cutEpochs at E
    exact S.next O n8 A C hB hN hJ (fun X v a1 => noR X v (h1.trans a1)) (noS τ h1 (by omega) S) (epochs_fewer E (by omega)) (epochs_fewer E (by omega))
  have run : ∀ τ, t ≤ τ → τ ≤ T₁ → Dive r α c b b' l l' g g' H τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => dive_of P D hu C K₀
    | succ τ hτ ih => exact fun h => (step τ hτ h (ih (by omega))).1
  obtain ⟨u₁, ⟨u₁', E₁, h1⟩, hE₁⟩ := epochs_add 1 hE₁
  obtain ⟨u₂, ⟨u₂', E₂, h2⟩, hE₁⟩ := epochs_add 1 hE₁
  have h1 : u₁' ≤ u₁ := h1
  have h2 : u₂' ≤ u₂ := h2
  have h3 := epochs_le hE₁
  -- the first look of `l'`: it has left its end
  obtain ⟨x, x1, x2, x3, -⟩ := SevenLooseCut.next_look D E₁ l'
  obtain ⟨y, y1, y2, y3, -⟩ := SevenLooseCut.next_look D E₂ l
  have hx : offs b' (plc r α c x l').1 < 0 := by
    rcases (run x x1 (by omega)).inn with ⟨a1, a2⟩ | h
    · rw [(D.look x3).1, a1, offs_base D.b0'] at a2; exact absurd a2 (lt_irrefl _)
    · exact h
  have inside : ∀ τ, x ≤ τ → τ ≤ T₁ → offs b' (plc r α c τ l').1 < 0 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => hx
    | succ τ hτ ih => exact fun h => (step τ (by omega) h (run τ (by omega) (by omega))).2 (ih (by omega))
  -- the next look of `l`: it is at rest, on a way or at the end of one
  have S := run y (by omega) (by omega)
  have ey := (D.look y3).1
  have E₃ := epochs_earlier (show y ≤ u₂ by omega) hE₁
  obtain ⟨u, v1, v2, v3⟩ : ∃ u, y ≤ u ∧ u ≤ T₁ ∧ (Lifts r α c b b' l l' H u ∨ Spoils r α c b b' l l' H u) := by
    rcases rest_way (H := H) D.b0 S.stays.side with W | W
    · exact S.stays.ends (by rw [ey]; exact W) (.inl S.sunk) O₁ n8 hu C hB hN hJ E₃
    · exact done_ends (by rw [ey]; exact W) (by rw [ey]; exact id) S.stays O₁ n8 hu C hB hN hJ (epochs_fewer E₃ (by unfold staysEpochs; omega))
  rcases v3 with L | L
  · exact absurd (by rw [L.home', offs_base D.b0']) (inside u (by omega) v2).ne
  · exact noS u (by omega) v2 (run u (by omega) v2) L

/-- The epochs of `rising_bare`. -/
@[irreducible] def risingBareEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := risingCutsEpochs n κ ρ B J N S + plungeEpochs n κ ρ B J N S

/-- **From `Rising`: over in time, or a `Reunion`, or `Cuts`.**  This is `rising_cuts` without `Plunge`. -/
theorem rising_bare (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (risingBareEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ ((∃ X, Reunion r α c b b' l l' X u) ∨ Cuts r α c b b' l l' H u) := by
  unfold risingBareEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have h0 := epochs_le hE₂
  obtain ⟨u, h1, h2, h3 | h3 | h3⟩ := rising_cuts (O.mono h0) n8 hB hN hJ h hE₁
  · exact ⟨u, h1, h2.trans h0, .inl h3⟩
  · obtain ⟨v, a1, a2, a3⟩ := plunge_on h3 O n8 h.hues hB hN hJ (epochs_earlier h2 hE₂)
    exact ⟨v, h1.trans a1, a2, a3⟩
  · exact ⟨u, h1, h2.trans h0, .inr h3⟩

/-! ## 4. The residual of case B with both leaders home, without `Plunge` -/

/-- **`CutLeaves` without `Plunge`.** -/
def BareLeaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧
    (Inside r α c b b' l l' H τ ∨ (Hues r α c ∧ ((∃ X, Reunion r α c b b' l l' X τ) ∨ Cuts r α c b b' l l' H τ)))

/-- `BareLeaves` is contained in `CutLeaves`. -/
theorem BareLeaves.cuts (h : BareLeaves r α c b b' l l' H s T) : CutLeaves r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun ⟨hu, k⟩ => ⟨hu, k.imp id .inr⟩⟩

/-- `CutLeaves` up to `T₁`, and `plungeEpochs` more: `BareLeaves`. -/
theorem bareLeaves_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : CutLeaves r α c b b' l l' H s T₁)
    (hE : r.EpochsBetween (plungeEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : BareLeaves r α c b b' l l' H s T := by
  have h0 := epochs_le hE
  rcases h with ⟨τ, a1, a2, a3⟩ | ⟨τ, a1, a2, a3 | ⟨hu, a3 | a3 | a3⟩⟩
  · exact .inl ⟨τ, a1, a2.trans h0, a3⟩
  · exact .inr ⟨τ, a1, a2.trans h0, .inl a3⟩
  · exact .inr ⟨τ, a1, a2.trans h0, .inr ⟨hu, .inl a3⟩⟩
  · obtain ⟨u, v1, v2, v3⟩ := plunge_on a3 O n8 hu hB hN hJ (epochs_earlier a2 hE)
    exact .inr ⟨u, a1.trans v1, v2, .inr ⟨hu, v3⟩⟩
  · exact .inr ⟨τ, a1, a2.trans h0, .inr ⟨hu, .inr a3⟩⟩

/-- **`OutCuts` with `BareLeaves` in place of `CutLeaves`.** -/
structure OutBare (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : SevenLastHomeOutFar.OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ BareLeaves r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      (Falsely r α c b b' l l' σ T ∧ Apart r α c l l' ∧ ¬ Mixed r α c b))

/-- `OutBare` is contained in `OutCuts`. -/
theorem OutBare.cuts (h : OutBare r α c b b' l l' X t T) : OutCuts r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, k⟩, k'⟩ => ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, a3.cuts⟩⟩, k'⟩) id⟩

/-- `OutCuts` up to `T₁`, and `plungeEpochs` more: `OutBare`. -/
theorem outBare_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OutCuts r α c b b' l l' X t T₁)
    (hE : r.EpochsBetween (plungeEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : OutBare r α c b b' l l' X t T := by
  have h0 := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans h0⟩, h4, h5.imp (fun ⟨⟨H, k⟩, k'⟩ => ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, bareLeaves_of O n8 hB hN hJ a3 hE⟩⟩, k'⟩) fun ⟨k, k'⟩ => ⟨?_, k'⟩⟩
  obtain ⟨H, k1, k2, τ, k3, k4, k5⟩ := k
  exact ⟨H, k1, k2, τ, k3, k4.trans h0, k5⟩

/-- The epochs of `over_or_homeBare`. -/
def homeBareEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := homeCutsEpochs n κ ρ B J N S + plungeEpochs n κ ρ B J N S

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutBare`, or `InLess` as it is. -/
def HomeBare (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutBare r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- `HomeBare` is contained in `HomeCuts`. -/
theorem HomeBare.cuts (h : HomeBare r α c b b' l l' t T) : HomeCuts r α c b b' l l' t T := h.imp fun _ ⟨R, k⟩ => ⟨R, k.imp OutBare.cuts id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeBare` for one of the leaders.  This is `over_or_homeCuts` without `Plunge`. -/
theorem over_or_homeBare (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (homeBareEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeBare r α c b b' l l' t T ∨ HomeBare r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold homeBareEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases over_or_homeCuts D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outBare_of O n8 hB hN hJ h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outBare_of O.symm n8 hB.symm hN hJ h hE₂) id⟩)

end time
end SevenLastHomeOutPlunge
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
