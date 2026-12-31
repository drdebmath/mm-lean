module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutSpoilt
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutHalf

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `Stain`

Hub task 7897, after 7883 (`SevenLastHomeOutSpoilt.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the
printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: of `Stain`, case (iv) is closed unless the leaders share a colour that no follower has (`Apart`), and is smaller if they do; cases (i) and (ii)
are left as they are.  The residual `Blot` is a condition on one state and is contained in `Stain`.

The words of `SevenLastHomeOutSpoilt.lean` are used.  A *homecoming* (`HomeX`) on `H`: all followers on `H`, each leader on its *home line*, which goes from its *end* `(b, H)` up to `2/5` outside with slope `1/4`, not both at their ends.  A *good view* (`Snd`)
is a view of a service or of a final phase.  *Mostly*: every follower rests on `H` (`Near`), or it is in the half of `l` and was called down (`Sent`).  *Sinking*: `l'` is not inside and not above `H`, and its target is not inside and below `H`.  `κ` is the number of colours.
`Stain`: *Mostly*, `l'` on its base column, `l` not outside, and (i) `l'` looks from its end with the good view of a service on `H` that the targets do not fit; or (ii) `l'` rests at its end and a final phase is read beside a follower that is not `Near` `H`; or (iv) *Sinking*,
`l` above `H` with its place or its target, and a final phase is read beside such a follower.

## Results

1. **Case (iv), leaders not `Apart`: over in time** (`sinking_apart`).  Nothing is asked of `l`, and no reading is assumed.  It is a corollary of `SevenLastHomeOutHalf.low_apart` (task 7890).
2. **Case (iv), leaders `Apart`: over in time, or `Late`** at the same time (`sinking_late`).  `Late`: the half of `l'` has one colour; the target of `l'` is on its base column and at most `κ - 1` below `H`; and a *leader* reads the final phase, or `l'` is still exactly at
   its end `(b', H)` when a follower reads.  So if a follower reads when `l'` is already below `H`, the start is over in time (`astray_low`); so it is if the target of `l'` is lower or off its base column (`deep_ends`).
3. **The residual `Blot`** (`stain_blot`): `Stain`, and `Late` in its case (iv).  If the leaders are not `Apart`, `l'` rests at its end in every `Blot`, so only (i) and (ii) are left (`Blot.rest`).
4. **`Blot` takes out states that are not over** (`two_open`): a state of the case (iv) with two colours in the half of `l'` is not over, and by `Blot.sunk` and `Late.one` it is not a `Blot` (this last step is not a lemma here).  It is not proved that such a state occurs in a run.
5. **Cases (i) and (ii), no smaller condition.**  `end_look`: if `l'` rests at its end, *Mostly* holds and the leaders are not `Apart`, then the start is over in time, or at its next look `l'` is still at its end and sees a homecoming on `H` or has a good view.  It has
   the same end as `SevenLastHomeOutMeets.half_serves`, for a half of one colour too.
6. **Case B with both leaders home** (`over_or_homeBlot`): over in time, or `HomeBlot`, which is `HomeStain` with `Blot` in place of `Stain` (`HomeBlot.homeStain`).

## Why

* **Three followers of the half of `l'` hold `H`** as long as `l'` is not inside, whatever the others do (`SevenLastHomeOutCalled.Holds.next`).  If they have two colours, `low_ends` ends the start.  Else the middle one, `g`, is exactly on its row in every final view of `l'`, and this fixes
  the height that is read.  From below `H` each good view of `l'` is a final one, and then `l'` is not lower than the lowest row, which is `H + 1 - κ` or higher (`view_low`).  A bad look never brings the target up.  So below this `l'` is blind, and `blind_over` ends the start (`sink_run`).
* **While `l'` is below `H` no follower obeys a signal**, wherever `l` is (`look_low`, by `SevenLastHomeOutRest.still_off`).  If the leaders are `Apart`, a follower that reads and moves has taken the colour of the leaders for its own (`look_astray`).  Then it is within `1/4` of the row of that colour
  and stays there.  No follower has this colour, so it is off its own row by `3/4` or more, and `l'` never has a good view (`astray_low`).
* **Case (i) stops here** (by hand): the new target of `l'` is on a ray to a signal point, so `l'` goes inside.  Then the three followers need not hold `H`: the nearest one is called, and a bad look from the ray, stopped short, can leave `l'` at a signal point of a wrong rank.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where "`ht`" is written.  *Eight* is `n8 : 8 ≤ n`.
*Two colours* is `hu : Hues` (two followers have different colours).  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Mostly* is `F : Mostly`.  *Trio* is `C : Trio` and `F : Holds` (three followers of the half of `l'`
hold `H`), *One* is `eq` (they have one colour).  *Place* and *Aim* are `Beneath` or `Below` for the place, and `Below` for the target, of `l'`.  `hE` gives the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeBlot`** | Duo, Eight, Low, `hF : IsFrame`, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeBlot` for one of the two leaders; `allEpochs` of 7883 `+ lateEpochs` |
| `HomeBlot.homeStain`; `OutBlot.outStain`; `BlotLeft.left`; **`Blot.stain`** (a field) | `h`, the smaller residual | PROVED: the residual of 7883, at the same times |
| `outBlot_of`; `blotLeft_of` | Open, Eight, Low, `h : OutStain` up to `σ`; `h : StainLeft` up to `σ`; `hE` from `σ` on | PROVED: `OutBlot`; `BlotLeft`; `lateEpochs` |
| **`stain_blot`** | `h : Stain`, Open, Eight, Low, `hE` | PROVED: `Blot` at the same time; `lateEpochs` |
| `Blot.rest` | `h : Blot`, `A : ¬ Apart` | PROVED: `l'` rests at `(b', H)`, one state |
| **`sinking_apart`** (case (iv)) | `S : Sinking`, Mostly, Open, Eight, Two colours, Low, `hE` | PROVED: `Apart`; `goneEpochs + lowEpochs` |
| **`sinking_late`** (case (iv)) | `S : Sinking`, Mostly, `R : Reading`, Open, Eight, Two colours, Low, `hE` | PROVED: `Late` at the same time; `lateEpochs` |
| `two_open` | `S : Sinking`, Mostly, Duo, Eight, Two colours, `home'` (`l'` is on its base column), `h2 : TwoIn` | PROVED: not over, one state |
| **`end_look`** | Mostly, `hr` (`l'` rests at `(b', H)`), `A : ¬ Apart`, Open, Eight, Two colours, Low, `hE` | PROVED: a homecoming on `H` or a good view at the next look of `l'`; `1 + lateEpochs` |
| `deep_ends` | Open, Low, Trio, One, Place, Aim, `h : Lost` (the target of `l'` is outside, or lower than `H + 1 - κ`), `hE` | PROVED: contradiction; `goneEpochs` |
| `astray_low` | Open, Eight, Low, `A : Apart`, Trio, One, Place (`Below`), Aim, `hi` (`i` is a follower), `gi : g ≠ i`, `hX` (the row of `g` under `X` is `H`), `h : Astray`, `hE` | PROVED: contradiction; `goneEpochs` |
| `sink_run` | Open, Low, Trio, Place, Aim, `K0`, `step`, `bl` (a condition `K` that holds at `s`, lasts, and makes `l'` blind), `hE` | PROVED: contradiction; `goneEpochs` |
| `look_low` | Open, `ht`, Eight, `hg`, `gH` (a follower `g` on `H`), Place (`Below`), `hi`, `hl` (the follower `i` looks), `gi : g ≠ i` | PROVED, one look |
| `look_astray` | the same, and `A : Apart` | PROVED, one look |
| `view_low` | Duo, Trio, One, Place (`Below`), Aim, `hS` (`l'` has a good view) | PROVED, one state |
| `split_near` | Mostly, Duo, Eight, Two colours, `h2 : TwoIn` | PROVED: `Split`, one state |
| `beneath_of`; `below_of` | `h` (not inside, and not above `H`; below `H`) | PROVED |
| `Late`, `Blot`, `BlotLeft`, `OutBlot`, `HomeBlot`, `Astray`, `lateEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.  `SevenLastHomeOutHalf.lean` (task 7890) was submitted but not yet accepted when this file was written; results 1, 2, 3, 5 and 6 rest on it.
`sink_run` follows the proof of `SevenLastHomeOutMeets.low_ends`, `end_look` that of `half_serves` there, and `look_astray` that of `SevenLastHomeOutHalf.look_apart`, under other hypotheses; those files are not changed.

**Not covered here.**

* **`Blot`**, its three cases.  Nothing is proved from it on; neither a run with it is given, nor a proof that there is none:
  * (i) `l'` looks from its end with the good view of a service on `H`, and the places and targets do not fit this service: **no progress**, any colours;
  * (ii) `l'` rests at its end, and a final phase is read beside a follower that is not `Near` `H`: not smaller, any colours; only `end_look` is proved from it, if the leaders are not `Apart`;
  * (iv) with `Late`: the leaders are `Apart`, `l'` goes down with its target at most `κ - 1` below `H`, `l` is above `H` with its place or its target, and a leader reads the final phase, or a follower reads it while `l'` is still exactly at its end.
  So item (1) and item (3) of the task are not closed, and item (2) is closed only for leaders that are not `Apart`.  That a state of `Stain` that is not a `Blot` occurs in a run is not proved.
* **`Lift`** with the leaders exchanged; **`Rising`**; **a false start** (`SomeFalse`, `Falsely`); **`OldFoll`**, an old target of a follower: taken over from 7883 as they are; later results on them are not joined here.
* **`Reunion`** (`SevenLastHomeOutHalf.apart_reunion`) for leaders that are `Apart`, neither inside: not joined here.
* Whether `OutBlot` occurs at a first last step.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `HomeBlot` is stated for one only.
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

namespace SevenLastHomeOutStain

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo)
open SevenSeenInside (seenBy)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastFalls (Views rk_close)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo Hues Two)
open SevenLastHomeOutBack (Past Falsely goneEpochs look_out)
open SevenLastHomeOutCalled (At By SomeFalse OldFoll AllAt Trio Holds trio_ex Beneath)
open SevenLastHomeOutArrived (Rising)
open SevenLastHomeOutMeets (Below TwoIn Split low_ends beneath_end)
open SevenLastHomeOutHalfway (Lift Apart Middle)
open SevenLastHomeOutCrossing (Mostly Sinking past_out bad_end foll_rest trio_two)
open SevenLastHomeOutHalf (Sinks1 Lost middle_of middle_final view_exact leadRow rk_far abs_mix low_apart lowEpochs steepMoves apart_symm)
open SevenLastHomeOutSpoilt (Stain StainLeft OutStain HomeStain stainEpochs)

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k q f i j p : Fin w.1.n}
  {s t u σ T T₁ N J τ : ℕ} {H B X Z β R : ℝ}

theorem beneath_of {z : ℝ × ℝ} (h : 0 ≤ offs β z.1 ∧ z.2 ≤ H) : Beneath β H z :=
  ⟨h.1, by have : 0 ≤ min (2 / 5) (offs β z.1) := le_min (by norm_num) h.1; linarith [h.2]⟩

theorem below_of {z : ℝ × ℝ} (h : 0 ≤ offs β z.1 ∧ z.2 < H) : Below β H z :=
  ⟨h.1, .inl (by have : 0 ≤ min (2 / 5) (offs β z.1) := le_min (by norm_num) h.1; linarith [h.2])⟩

/-! ## 1. `l'` below `H`, beside three followers of its half on `H` with one colour -/

/-- **A good view of `l'` from below its home line** is a final view under the height that has the row of `g` at `H`; `l'` is on its base column, and at most `κ - 1` below `H`. -/
theorem view_low (D : Duo r α c e b b' l l') (C : Trio r α c b' g k q) (eq : w.1.col q = w.1.col g) (F : Holds r α c H g k q t) (P : Below b' H (plc r α c t l')) (A : Below b' H (tgt r α c t l'))
    (hS : Snd w.1.col (plc r α c t) l') : (plc r α c t l').1 = b' ∧ H + 1 - (palette w.1.col).card ≤ (plc r α c t l').2 ∧
      ∃ a Z, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l' a) Z ∧ rowOf w.1.col Z g = H := by
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have S : Sinks1 r α c b' l' H g k q t := ⟨F, P, A, fun h => absurd h (not_lt.2 z')⟩
  obtain ⟨⟨a, ha, Z, hF⟩, home, -⟩ := S.view D.symm C.foll.1 (D.symm.lead t) hS
  have g0 := middle_final D.symm ⟨C.foll.1, C.own.1⟩ (middle_of C eq) tm (D.symm.lead t) hF
  have hr : rowOf w.1.col Z g = H := by
    have := F.1.1; unfold gap at g0; linarith
  have hZ := rowOf_le w.1.col Z g
  refine ⟨home, ?_, a, Z, hF, hr⟩
  have hκ : row Z (palette w.1.col).card = Z - (palette w.1.col).card - 1 / 2 := by unfold row; ring
  have h1 : (1 : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast Finset.card_pos.2 ⟨_, mem_palette w.1.col g⟩
  rcases hF.2 b' (D.lead' t).1 (plc r α c t l', if l' = l' then a else w.1.col l') (Finset.mem_image.2 ⟨l', Finset.mem_univ _, rfl⟩) (D.lead' t).2 with ⟨-, -, h⟩ | h | ⟨-, h, -⟩ | ⟨-, h | ⟨-, -, h, -⟩⟩
  · have h : (plc r α c t l').2 = row Z _ := h
    rw [h]; unfold row
    have : (rk (palette w.1.col) (if l' = l' then a else w.1.col l') : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    simp only at this ⊢
    linarith
  · have h : plc r α c t l' = (b', Z) := h
    rw [h]; simp only; linarith
  · have h : row Z _ ≤ (plc r α c t l').2 := h
    refine le_trans ?_ h
    unfold row
    have : (rk (palette w.1.col) (if l' = l' then a else w.1.col l') : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    simp only at this ⊢
    linarith
  · have h : Z - 1 / 3 ≤ (plc r α c t l').2 := SevenLastMono.service_high h
    linarith
  · have h : row Z _ ≤ (plc r α c t l').2 := h
    linarith

/-- **`l'` below its home line, and blind by a condition `K` that lasts**: over in time.  Nothing is asked of `l`. -/
theorem sink_run (K : ℕ → Prop) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Trio r α c b' g k q) (F : Holds r α c H g k q s) (hp : Beneath b' H (plc r α c s l')) (hz : Below b' H (tgt r α c s l')) (K0 : K s)
    (step : ∀ τ, s ≤ τ → τ ≤ T → Holds r α c H g k q τ → Beneath b' H (plc r α c τ l') → Below b' H (tgt r α c τ l') → Below b' H (tgt r α c (τ + 1) l') → K τ → K (τ + 1))
    (bl : ∀ τ, s ≤ τ → τ ≤ T → Holds r α c H g k q τ → Below b' H (plc r α c τ l') → tgt r α c τ l' = plc r α c τ l' → K τ → ¬ Snd w.1.col (plc r α c τ) l')
    (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have D := O.duo
  unfold goneEpochs at hE
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have hT := epochs_le hE
  have run : ∀ τ, s ≤ τ → τ ≤ T → (Beneath b' H (plc r α c τ l') ∧ Below b' H (tgt r α c τ l')) ∧ Holds r α c H g k q τ ∧ K τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨⟨hp, hz⟩, F, K0⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨⟨i1, i2⟩, i3, i4⟩ := ih (by omega)
      have key : Beneath b' H (plc r α c (τ + 1) l') ∧ Below b' H (tgt r α c (τ + 1) l') := by
        rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
        · rw [e1, e2]; exact ⟨i1.mix D.b0' i2.beneath b0 b1, i2⟩
        · have i2' := i2
          rw [e0] at i2'
          rw [e1]
          refine ⟨i1, ?_⟩
          rcases look_out O (by omega) hl (i2'.no_home D C.foll.1 i3.1.1) (bl τ hτ (by omega) i3 i2' e0 i4) C.foll.1 i3.1.1 i1.1 i1.2 with k | ⟨k1, k2, k3⟩
          · exact .of_past k
          · rcases i1.1.eq_or_lt with z | z
            · have := i2'.lt z.symm
              refine ⟨by rw [k1]; exact i1.1, .inl ?_⟩
              rw [k1, ← z, min_eq_right (by norm_num)]; linarith
            · rw [k3 z]; exact i2'
      exact ⟨key, i3.next C O (by omega) i1.1, step τ hτ (by omega) i3 i1 i2 key.2 i4⟩
  obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l'
  have low : ∀ τ, v ≤ τ → τ ≤ T → Below b' H (plc r α c τ l') := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; rw [v3]; exact hz
    | succ τ hτ ih =>
      intro h
      rcases D.one τ l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]; exact (ih (by omega)).mix D.b0' (run τ (by omega) (by omega)).1.2 b0 b1
      · rw [e1]; exact ih (by omega)
  exact SevenLastHomeAlone.blind_over (g := g) (y := H) (v := v) O hB hN hJ C.foll.1 (fun τ a1 a2 => (low τ a1 a2).no_home D C.foll.1 (run τ (by omega) a2).2.1.1.1)
    (fun τ a1 a2 hl => bl τ (by omega) a2 (run τ (by omega) a2).2.1 (low τ a1 a2) (D.look hl).1 (run τ (by omega) a2).2.2) (fun τ a1 a2 => (run τ (by omega) a2).2.1.1)
    (epochs_earlier (by omega) hE)

/-- **The target of `l'` is off its base column, or lower than `H + 1 - κ`**: below all rows of every final view that it could have.  Over in time. -/
theorem deep_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Trio r α c b' g k q) (eq : w.1.col q = w.1.col g) (F : Holds r α c H g k q s) (hp : Beneath b' H (plc r α c s l')) (hz : Below b' H (tgt r α c s l'))
    (h : Lost b' (H + 1 - (palette w.1.col).card) (tgt r α c s l')) (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have D := O.duo
  have bl : ∀ τ, s ≤ τ → τ ≤ T → Holds r α c H g k q τ → Below b' H (plc r α c τ l') → tgt r α c τ l' = plc r α c τ l' → Lost b' (H + 1 - (palette w.1.col).card) (tgt r α c τ l') →
      ¬ Snd w.1.col (plc r α c τ) l' := fun τ _ _ F P e0 L hS => by
    obtain ⟨home, hi, -⟩ := view_low D C eq F P (by rw [e0]; exact P) hS
    rw [e0] at L
    rcases L.2 with h | h
    · exact absurd hi (not_le.2 h)
    · rw [home, offs_base D.b0'] at h; exact lt_irrefl _ h
  refine sink_run (fun τ => Lost b' (H + 1 - (palette w.1.col).card) (tgt r α c τ l')) O hB hN hJ C F hp hz h (fun τ a1 a2 F P A _ L => ?_) bl hE
  rcases D.one τ l' with ⟨β, -, -, -, e2⟩ | ⟨hl, e0, -, -⟩
  · rw [e2]; exact L
  · have A' := A
    have L' := L
    rw [e0] at A' L'
    rcases look_out O a2 hl (A'.no_home D C.foll.1 F.1.1) (bl τ a1 a2 F A' e0 L) C.foll.1 F.1.1 P.1 P.2 with k | ⟨k1, k2, -⟩
    · exact ⟨k.1.le, .inr k.1⟩
    · exact ⟨by rw [k1]; exact L'.1, by rw [k1]; exact L'.2.imp (fun h => k2.trans_lt h) id⟩

/-! ## 2. A follower takes the colour of the leaders for its own -/

/-- **A look of a follower while `l'` is below its home line**, beside another follower `g` on `H`: it keeps its height, or both leaders are on their base columns and it has read a final phase.  So it obeys no signal, wherever `l` is. -/
theorem look_low (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (hg : Fo r α c g) (gH : (plc r α c t g).2 = H) (P : Below b' H (plc r α c t l')) (hi : Fo r α c i) (hl : r.Looks t i) (gi : g ≠ i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨ ∃ a X, Views w.1.col (plc r α c t) i a X ∧ ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧
      (tgt r α c (t + 1) i).2 = (plc r α c t i).2 + β * (row X (rk (palette w.1.col) a) + s - (plc r α c t i).2) ∧ |s| ≤ 1 / 4 ∧
      (s ≠ 0 → ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = a) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have hi' := D.inner t hi
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (by rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z])
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (by rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z'])
  have tm := SevenLastMono.team_in D z z'
  have o := le_antisymm z' P.1
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' (o.trans (offs_base D.b0').symm)
  have low := P.lt o
  have hH := P.no_home D hg gH
  by_cases home : (plc r α c t l).1 = b
  · have homes : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := SevenLastHomeStrip.homes D home home'
    rcases SevenLastFalls.look_read tm D.even hi'.foll hT homes with h | ⟨a, X, V, γ, s, g0, g1, ez, hs, hs0⟩
    · exact .inl (by rw [h])
    · exact .inr ⟨a, X, V, γ, s, g0, g1, ez, hs, fun h => by obtain ⟨β, p, h1, h2, -⟩ := hs0 h; exact ⟨β, p, h1, h2⟩⟩
  · left
    have kg : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    have g0 : gap w.1.col (plc r α c t) (H + rk (palette w.1.col) (w.1.col g) + 1 / 2) g = 0 := by unfold gap rowOf row; rw [gH]; ring
    exact SevenLastHomeOutRest.still_off (X := H + rk (palette w.1.col) (w.1.col g) + 1 / 2) (d := 0) tm (by omega) D.even (D.lead t) (D.lead' t) D.ne (fun β p hp => D.third hp) home home' (by linarith) (by norm_num)
      hH (O.no_wait ht) hi' hT ⟨g, gi, D.inner t hg, by rw [g0]; norm_num, by rw [g0]⟩
      fun _ => .inr ⟨g, gi, D.inner t hg, by unfold SevenLastHomeRest.Win; rw [g0]; norm_num, by rw [gH]; exact low.ne'⟩

/-- `i` is by the row of the leaders under `X`, place and target. -/
def Astray (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l i : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  |(plc r α c t i).2 - leadRow w l X| ≤ 1 / 4 ∧ |(tgt r α c t i).2 - leadRow w l X| ≤ 1 / 4

/-- A look of a follower, `l'` below `H` and the leaders `Apart`: it keeps its height, or it takes the colour of the leaders for its own and is by their row, with its new target. -/
theorem look_astray (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hg : Fo r α c g) (gH : (plc r α c t g).2 = H) (P : Below b' H (plc r α c t l'))
    (hi : Fo r α c i) (hl : r.Looks t i) (gi : g ≠ i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨ ∃ X, rowOf w.1.col X g = H ∧ |(plc r α c t i).2 - leadRow w l X| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) i).2 - leadRow w l X| ≤ 1 / 4 := by
  have D := O.duo
  rcases look_low O ht n8 hg gH P hi hl gi with h | ⟨a, X, V, γ, s, g0, g1, ez, hs, hs0⟩
  · exact .inl h
  by_cases ha : a = w.1.col l
  · subst ha
    refine .inr ⟨X, (view_exact D A V hg gi).symm.trans gH, V.own.1, ?_⟩
    have h1 := V.own.1
    unfold leadRow
    generalize row X (rk (palette w.1.col) (w.1.col l)) = R at h1 ez ⊢
    rw [ez, show (plc r α c t i).2 + γ * (R + s - (plc r α c t i).2) - R = ((plc r α c t i).2 - R) + γ * (s - ((plc r α c t i).2 - R)) by ring]
    exact abs_mix h1 hs g0 g1
  · left
    have no : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a → False := fun β p hp h => ha (h.symm.trans (SevenLastHomeOutHalf.lead_col D A hp))
    have h0 : s = 0 := by
      by_contra h
      obtain ⟨β, p, hp, hc⟩ := hs0 h
      exact no β p hp hc
    have h1 : (plc r α c t i).2 - row X (rk (palette w.1.col) a) = 0 := by
      by_contra h
      obtain ⟨β, p, hp, hc, -⟩ := V.own.2 h
      exact no β p hp hc
    rw [ez, h0]
    linear_combination -γ * h1

/-- **`l'` is below `H`, and a follower is by the row of the leaders, whose colour no follower has**: over in time.  The follower stays there, so it is off its own row in every view that `l'` can have. -/
theorem astray_low (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (C : Trio r α c b' g k q) (eq : w.1.col q = w.1.col g) (F : Holds r α c H g k q s) (hp : Below b' H (plc r α c s l'))
    (hz : Below b' H (tgt r α c s l')) (hi : Fo r α c i) (gi : g ≠ i) (hX : rowOf w.1.col X g = H) (h : Astray r α c l i X s) (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have D := O.duo
  have same : ∀ {Y}, rowOf w.1.col Y g = H → Y = X := fun {Y} h => by unfold rowOf row at h hX; linarith
  refine sink_run (fun τ => Below b' H (plc r α c τ l') ∧ Astray r α c l i X τ) O hB hN hJ C F hp.beneath hz ⟨hp, h⟩ (fun τ a1 a2 F _ z _ ⟨p, h1, h2⟩ => ⟨?_, ?_⟩) (fun τ a1 a2 F P e0 ⟨_, h1, _⟩ hS => ?_) hE
  · rcases D.one τ l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1]; exact p.mix D.b0' z b0 b1
    · rw [e1]; exact p
  · unfold Astray
    rcases D.one τ i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]
      refine ⟨?_, h2⟩
      show |(plc r α c τ i).2 + β * ((tgt r α c τ i).2 - (plc r α c τ i).2) - leadRow w l X| ≤ 1 / 4
      rw [show (plc r α c τ i).2 + β * ((tgt r α c τ i).2 - (plc r α c τ i).2) - leadRow w l X = ((plc r α c τ i).2 - leadRow w l X) + β * (((tgt r α c τ i).2 - leadRow w l X) - ((plc r α c τ i).2 - leadRow w l X)) by ring]
      exact abs_mix h1 h2 b0 b1
    · rw [e1]
      refine ⟨h1, ?_⟩
      rcases look_astray O a2 n8 A C.foll.1 F.1.1 p hi hl gi with h | ⟨Y, y1, -, y3⟩
      · rw [h]; exact h1
      · rwa [same y1] at y3
  · obtain ⟨-, -, a, Y, hF, y1⟩ := view_low D C eq F P (by rw [e0]; exact P) hS
    obtain rfl := same y1
    have h3 := SevenLastHomeOutFalse.gap_final D (D.lead' τ) hF hi
    have far := rk_far (mem_palette w.1.col i) (mem_palette w.1.col l) (A.2 i hi)
    unfold gap rowOf at h3
    unfold leadRow at h1
    unfold row at h1 h3
    refine absurd far (not_le.2 (abs_lt.2 ?_))
    obtain ⟨c1, c2⟩ := abs_le.1 h1
    obtain ⟨c3, c4⟩ := abs_le.1 h3
    exact ⟨by linarith, by linarith⟩

/-! ## 3. Case (iv): what is left -/

/-- *Mostly*, and the half of `l'` has two colours: it holds `H` with two colours. -/
theorem split_near (F : Mostly r α c b H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (h2 : TwoIn r α c b') : Split r α c b' H t := by
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  rcases C.kind with ⟨c1, -⟩ | ⟨⟨c1, c2⟩, -⟩
  · exact ⟨g, k, q, C, F.holds D hu C, c1⟩
  obtain ⟨m, hm, om, ne⟩ : ∃ m, Fo r α c m ∧ Own b' (plc r α c 0 m).1 ∧ w.1.col m ≠ w.1.col g := by
    obtain ⟨f, f', ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h2
    by_cases hf : w.1.col f = w.1.col g
    · exact ⟨f', h3, h4, fun h => h5 (hf.trans h.symm)⟩
    · exact ⟨f, h1, h2, hf⟩
  have nk : w.1.col m ≠ w.1.col k := c1 ▸ ne
  have C' : Trio r α c b' g k m := ⟨⟨C.foll.1, C.foll.2.1, hm⟩, ⟨C.own.1, C.own.2.1, om⟩, ⟨C.ne.1, fun h => ne (h ▸ rfl), fun h => nk (h ▸ rfl)⟩, .inl ⟨ne, nk⟩⟩
  exact ⟨g, k, m, C', F.holds D hu C', ne⟩

/-- **What is left of the case (iv)**, a condition on one state: the leaders share a colour that no follower has; the half of `l'` has one colour; the target of `l'` is on its base column, at most `κ - 1` below `H`; and a *leader* reads the
final phase, or `l'` is still exactly at its end when a follower reads. -/
structure Late (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  apart : Apart r α c l l'
  one : ¬ TwoIn r α c b'
  aim : (tgt r α c t l').1 = b' ∧ H + 1 - (palette w.1.col).card ≤ (tgt r α c t l').2
  view : (∃ Z β p a, Leads (plc r α c t) β p ∧ r.Looks t p ∧ a ∈ palette w.1.col ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) ∨
    (plc r α c t l' = (b', H) ∧ ∃ i a Z, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a Z)

/-- The epochs of `sinking_late`; `S` is `SevenStartEnds.size`, `m` is `steepMoves`. -/
def lateEpochs (J N S m : ℕ) : ℕ := 1 + (goneEpochs J N + lowEpochs J N S m)

/-- **`l'` goes down, and the leaders are not `Apart`**: over in time.  Nothing is asked of `l`, and no reading is assumed. -/
theorem sinking_apart (S : Sinking r α c b' l' H s) (F : Mostly r α c b H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (goneEpochs J N + lowEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) s T) : Apart r α c l l' := by
  obtain ⟨g, k, q, C⟩ := trio_ex O.duo n8
  exact apart_symm (low_apart O.symm n8 hB.symm hN hJ ⟨g, k, q, C, F.holds O.duo hu C⟩ (beneath_of S.1) (below_of S.2) hE)

/-- **Case (iv)**: `l'` goes down and a robot reads a final phase: over in time, or `Late` at the same time.  Nothing is asked of `l` but that it is not outside. -/
theorem sinking_late (S : Sinking r α c b' l' H t) (F : Mostly r α c b H t) (R : SevenLastHomeOutSpoilt.Reading r α c b' t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (lateEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) t T) : Late r α c b b' l l' H t := by
  have D := O.duo
  unfold lateEpochs at hE
  have hE₀ := epochs_fewer hE (Nat.le_add_left _ _)
  have hG := epochs_fewer hE₀ (Nat.le_add_right _ _)
  have tT := epochs_le hE
  have A := sinking_apart S F O n8 hu hB hN hJ hE₀
  have hp := beneath_of S.1
  have hz := below_of S.2
  have one : ¬ TwoIn r α c b' := fun h2 => low_ends O hB hN hJ (split_near F D n8 hu h2) hp hz hG
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  have Hd := F.holds D hu C
  have same : ∀ {j}, Fo r α c j → Own b' (plc r α c 0 j).1 → w.1.col j = w.1.col g := fun {j} hj oj => by
    by_contra h
    exact one ⟨j, g, ⟨hj, oj⟩, ⟨C.foll.1, C.own.1⟩, h⟩
  have eq := same C.foll.2.2 C.own.2.2
  refine ⟨A, one, ?_, ?_⟩
  · by_contra h
    refine deep_ends O hB hN hJ C eq Hd hp hz ⟨S.2.1, ?_⟩ hG
    rcases S.2.1.eq_or_lt with o | o
    · exact .inl (not_le.1 fun h' => h ⟨offs_inj D.b0' (o.symm.trans (offs_base D.b0').symm), h'⟩)
    · exact .inr o
  · obtain ⟨Z, ⟨i, a, hc, V, -⟩ | ⟨-, β, p, a, h⟩⟩ := R
    swap
    · exact .inl ⟨Z, β, p, a, h⟩
    refine .inr ⟨?_, i, a, Z, hc, V⟩
    by_contra hne
    obtain ⟨inn, hl, ne⟩ := hc
    have hi : Fo r α c i := D.inner 0 inn
    -- `l'` is below `H` by now
    have low : Below b' H (plc r α c t l') := by
      refine ⟨S.1.1, .inl ?_⟩
      rcases S.1.1.eq_or_lt with o | o
      · rw [← o, min_eq_right (by norm_num)]
        have := lt_of_le_of_ne S.1.2 fun h => hne (Prod.ext (offs_inj D.b0' (o.symm.trans (offs_base D.b0').symm)) h)
        linarith
      · have : 0 < min (2 / 5) (offs b' (plc r α c t l').1) := lt_min (by norm_num) o
        linarith [S.1.2]
    have e1 := (D.look hl).2.1
    have uT : t + 1 ≤ T := by
      obtain ⟨x, ⟨x', E, hx⟩, hE'⟩ := epochs_add 1 hE
      have hx : x' ≤ x := hx
      obtain ⟨v, v1, v2, -⟩ := SevenLooseCut.next_look D E i
      have := epochs_le hE'
      omega
    have Hd' := Hd.next C O tT S.1.1
    have keep : ∀ {j}, Fo r α c j → (tgt r α c (t + 1) j).2 = (plc r α c t j).2 → tgt r α c (t + 1) j = plc r α c t j := fun {j} hj h => by
      have := foll_rest (H := (plc r α c t j).2) (t := t + 1) D hj ⟨by rw [e1], h⟩
      rwa [e1] at this
    have gi : g ≠ i := by
      rintro rfl
      exact ne (keep hi (Hd'.1.2.trans Hd.1.1.symm))
    rcases look_astray O tT n8 A C.foll.1 Hd.1.1 low hi hl gi with h | ⟨X, x1, x2, x3⟩
    · exact ne (keep hi h)
    have z' : tgt r α c (t + 1) l' = tgt r α c t l' := by
      rcases D.one t l' with ⟨_, -, -, -, e2⟩ | ⟨hl', -⟩
      · exact e2
      · obtain rfl := SevenNoSink.looks_same hl hl'
        exact absurd (D.lead' t).2 (inn b' (D.lead' t).1)
    obtain ⟨x, ⟨x', E, hx⟩, hE'⟩ := epochs_add 1 hE
    have hx : x' ≤ x := hx
    obtain ⟨v, v1, v2, -⟩ := SevenLooseCut.next_look D E i
    exact astray_low O n8 hB hN hJ A C eq Hd' (by rw [e1]; exact low) (by rw [z']; exact hz) hi gi x1 ⟨by rw [e1]; exact x2, x3⟩
      (epochs_fewer (epochs_earlier (by omega) hE') (Nat.le_add_right _ _))

/-- **A state of the case (iv) with two colours in the half of `l'` is not over**: so `Late` takes out states that are not over already, if such states occur. -/
theorem two_open (S : Sinking r α c b' l' H t) (F : Mostly r α c b H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (home' : (plc r α c t l').1 = b') (h2 : TwoIn r α c b') : ¬ Over r α c t := by
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  have gH := (F.holds D hu C).1.1
  have fg := D.inner t C.foll.1
  have o' : offs b' (plc r α c t l').1 = 0 := by rw [home']; exact offs_base D.b0'
  rintro (h | h | ⟨H', hH, -, h⟩)
  · obtain ⟨hFr, hN, Ξ, hO, -⟩ := (Service.clean_iff D.n5 D.two w.2.2.2).1 h
    have tm : Team (plc r α c t) w.1.col e := team_of D.n5 D.two w.2.2.2 (D.cells t) hN
    rcases hO with ⟨Sv, -⟩ | Fi
    · obtain ⟨f, hf, ho, s, s', -, -, s0', -, ex, ey, -⟩ := Sv.lead b' l' (D.lead' t)
      have sg := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even (D.lead' t).1 (tm.onCol hf) ho hf (rk_pos (mem_palette w.1.col f)) (rk_le (palette w.1.col) (w.1.col f))).1
      have mix : ∀ v : ℝ, offs b' (b' + v * ((signalFor w.1.col (plc r α c t) b' Ξ f).1 - b')) = v * offs b' (signalFor w.1.col (plc r α c t) b' Ξ f).1 := fun v => by
        rw [offs_mix D.b0', offs_base D.b0']; ring
      have sg : offs b' (signalFor w.1.col (plc r α c t) b' Ξ f).1 < 0 := sg
      have hs : s = 0 := by
        have h1 := congrArg (fun z : ℝ × ℝ => offs b' z.1) ex
        have h1 : offs b' (plc r α c t l').1 = offs b' (b' + s * ((signalFor w.1.col (plc r α c t) b' Ξ f).1 - b')) := h1
        rw [o', mix] at h1
        exact (mul_eq_zero.1 h1.symm).resolve_right sg.ne
      have hs' : s' = 0 := by
        have h1 := congrArg (fun z : ℝ × ℝ => offs b' z.1) ey
        have h1 : offs b' (tgt r α c t l').1 = offs b' (b' + s' * ((signalFor w.1.col (plc r α c t) b' Ξ f).1 - b')) := h1
        rw [mix] at h1
        have h2 := S.2.1
        rw [h1] at h2
        exact le_antisymm (by by_contra h; exact absurd h2 (not_le.2 (mul_neg_of_pos_of_neg (not_le.1 h) sg))) s0'
      have e1 : (tgt r α c t l').2 = Ξ := by
        have ey : tgt r α c t l' = _ := ey
        rw [ey, hs']; unfold onWay; simp
      have hrow := rowOf_le w.1.col Ξ g
      have le : H ≤ Ξ := by
        rcases (Sv.foll g fg.foll).2 with ⟨-, h1 | h1⟩ | ⟨-, -, h1, -⟩
        · exact (gH.symm.trans h1).le
        · have h1 : (plc r α c t g).2 = _ := h1
          linarith
        · have h1 : (plc r α c t g).2 ≤ Ξ := h1
          linarith
      linarith [S.2.2]
    · exact SevenLastHomeOutSpoilt.no_two (Z := Ξ) F D n8 hu h2 fun j hj _ => (Fi.foll j (D.inner t hj).foll).2.1
  · have h1 : offs b' (plc r α c t l').1 = 2 / 5 := (h b' l' (D.lead' t)).1.1
    rw [o'] at h1; norm_num at h1
  · have e1 : (plc r α c t g).2 = H' := hH.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ g)) fg
    obtain ⟨⟨h1, h2⟩, h3⟩ := h b' l' (D.lead' t)
    have h2 : offs b' (tgt r α c t l').1 ≤ offs b' (plc r α c t l').1 := h2
    have h1 : 0 ≤ offs b' (tgt r α c t l').1 := h1
    have h3 : (tgt r α c t l').2 = H' + offs b' (tgt r α c t l').1 / 4 := h3
    linarith [S.2.2]

/-! ## 4. The cases (i) and (ii): the next look of `l'` -/

/-- **`l'` rests at its end and *Mostly*, the leaders not `Apart`**: over in time, or at its next look, within one epoch, `l'` is still at its end with three followers of its half on `H`, and it sees a homecoming on `H` or has a good view. -/
theorem end_look (F : Mostly r α c b H s) (hr : plc r α c s l' = (b', H) ∧ tgt r α c s l' = (b', H)) (A : ¬ Apart r α c l l') (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (1 + lateEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) s T) :
    ∃ σ, s ≤ σ ∧ σ ≤ T ∧ r.Looks σ l' ∧ plc r α c σ l' = (b', H) ∧ SevenLastHomeOutFoll.HalfHolds r α c b' H σ ∧ (HomeX (plc r α c σ) H ∨ Snd w.1.col (plc r α c σ) l') := by
  have D := O.duo
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, v3, -⟩ := SevenLooseCut.next_look D E l'
  have hx : ∃ v, s ≤ v ∧ r.Looks v l' := ⟨v, v1, v3⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Nat.find hx := ⟨_, rfl⟩
  obtain ⟨s1, s2⟩ : s ≤ σ ∧ r.Looks σ l' := hσ ▸ Nat.find_spec hx
  have before : ∀ x, s ≤ x → x < σ → ¬ r.Looks x l' := fun x a1 a2 a3 => Nat.find_min hx (hσ ▸ a2) ⟨a1, a3⟩
  have σv : σ ≤ v := hσ ▸ Nat.find_min' hx ⟨v1, v3⟩
  have run : ∀ τ, s ≤ τ → τ ≤ σ → (plc r α c τ l' = (b', H) ∧ tgt r α c τ l' = (b', H)) ∧ Holds r α c H g k q τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨hr, F.holds D hu C⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨⟨i1, i2⟩, i3⟩ := ih (by omega)
      refine ⟨?_, i3.next C O (by omega) (by rw [i1]; exact (offs_base D.b0').ge)⟩
      rcases D.one τ l' with ⟨β, -, -, e1, e2⟩ | ⟨hl, -⟩
      · rw [e1, e2, i1, i2]
        exact ⟨by unfold partWay; exact Prod.ext (by simp) (by simp), rfl⟩
      · exact absurd hl (before τ hτ (by omega))
  obtain ⟨⟨r1, -⟩, r3⟩ := run σ s1 le_rfl
  refine ⟨σ, s1, by omega, s2, r1, ⟨g, k, q, C, r3⟩, ?_⟩
  by_contra no
  rw [not_or] at no
  have hH : ¬ ∃ H, HomeX (plc r α c σ) H := fun ⟨H', hH⟩ => by
    obtain rfl : H' = H := (hH.1 g (D.inner σ C.foll.1)).symm.trans r3.1.1
    exact no.1 hH
  have r4 := r3.next C O (by omega) (by rw [r1]; exact (offs_base D.b0').ge)
  have hE := epochs_earlier (show σ + 1 ≤ u by omega) hE
  unfold lateEpochs at hE
  obtain ⟨p', h | h⟩ := bad_end O (by omega) s2 hH no.2 C.foll.1 r3.1.1 r1
  · exact past_out C r4 p' h O hB hN hJ (epochs_fewer hE (by omega))
  · exact A (apart_symm (low_apart O.symm n8 hB.symm hN hJ ⟨g, k, q, C, r4⟩ (beneath_of h.1) (below_of h.2) (epochs_fewer hE (Nat.le_add_left _ _))))

/-! ## 5. The residual -/

/-- **The residual, a condition on one state**: `Stain`, and in its case (iv), where the target of `l'` is below `H`, also `Late`. -/
structure Blot (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  stain : Stain r α c b b' l l' H t
  sunk : (tgt r α c t l').2 < H → Late r α c b b' l l' H t

/-- **If the leaders are not `Apart`, only the cases (i) and (ii) are left**: `l'` rests at its end. -/
theorem Blot.rest (h : Blot r α c b b' l l' H t) (A : ¬ Apart r α c l l') : plc r α c t l' = (b', H) ∧ tgt r α c t l' = (b', H) := by
  rcases h.stain.why with ⟨hr, -⟩ | ⟨S, -⟩
  · exact hr
  · exact absurd (h.sunk S.2.2).apart A

/-- **From `Stain`**: over in time, or `Blot` at the same time. -/
theorem stain_blot (h : Stain r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (lateEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) t T) : Blot r α c b b' l l' H t := by
  refine ⟨h, fun lt => ?_⟩
  rcases h.why with ⟨hr, -⟩ | ⟨S, -, R, -⟩
  · rw [hr.2] at lt; exact absurd lt (lt_irrefl _)
  · exact sinking_late S h.foll R O n8 h.hues hB hN hJ hE

/-- `StainLeft` with `Blot` in place of `Stain`. -/
def BlotLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Rising r α c b b' l l' H τ ∨ Lift r α c b' b l' l H τ ∨ Blot r α c b b' l l' H τ)

theorem BlotLeft.left (h : BlotLeft r α c b b' l l' H s T) : StainLeft r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun h => h.imp id Blot.stain⟩

theorem blotLeft_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : StainLeft r α c b b' l l' H s σ)
    (hE : r.EpochsBetween (lateEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) σ T) : BlotLeft r α c b b' l l' H s T := by
  have σT := epochs_le hE
  rcases h with ⟨τ, h1, h2, h3⟩ | ⟨τ, h1, h2, h3⟩
  · exact .inl ⟨τ, h1, h2.trans σT, h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, h3.imp id fun h => h.imp id fun h => stain_blot h O n8 hB hN hJ (epochs_earlier h2 hE)⟩

/-- **`OutStain` with `Blot` in place of `Stain`.** -/
structure OutBlot (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ BlotLeft r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T)

/-- **`OutBlot` is contained in `OutStain`.** -/
theorem OutBlot.outStain (h : OutBlot r α c b b' l l' X t T) : OutStain r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, k3.left⟩⟩, h4⟩) id⟩

theorem outBlot_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OutStain r α c b b' l l' X t σ)
    (hE : r.EpochsBetween (lateEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) σ T) : OutBlot r α c b b' l l' X t T := by
  have σT := epochs_le hE
  obtain ⟨u, ρ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, ρ, ⟨h1, h2, h3.trans σT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, blotLeft_of O n8 hB hN hJ k3 hE⟩⟩, h6⟩
  · exact .inr ⟨H, h5, h6, τ, h7, h8.trans σT, h9⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutBlot`, or `InLess` as it is. -/
def HomeBlot (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutBlot r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HomeBlot` is contained in `HomeStain`.** -/
theorem HomeBlot.homeStain (h : HomeBlot r α c b b' l l' t T) : HomeStain r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutBlot.outStain id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeBlot` for one of the leaders. -/
theorem over_or_homeBlot (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (SevenLastHomeOutSpoilt.allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1) +
      lateEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeBlot r α c b b' l l' t T ∨ HomeBlot r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutSpoilt.over_or_homeStain D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outBlot_of O n8 hB hN hJ h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outBlot_of O.symm n8 hB.symm hN hJ h hE₂) id⟩)

end time

end SevenLastHomeOutStain

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
