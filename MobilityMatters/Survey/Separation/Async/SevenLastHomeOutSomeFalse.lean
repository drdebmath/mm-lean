module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCalled
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutDropped

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: false starts of either leader after a homecoming

Hub task 7966, after 7844 (`SevenLastHomeOutCalled.lean`), 7845 (`SevenLastHomeOutFalse.lean`), 7905 (`SevenLastHomeOutReunion.lean`) and 7941 (`SevenLastHomeOutDropped.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of
[Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **The case `SomeFalse` of
`SevenLastHomeOutCalled.rest_ends` is closed**, for both orders of the leaders and any colours, from the hypotheses of that theorem.

A **homecoming** (`HomeX`) on `H` is a state with all followers on `H` and each leader on its *home line*, from its *end* `(b, H)` on the base column to `2/5` outside with the slope `1/4`, not both at their ends.  An *old target* is one from a look before the
present state.  In a **false start** (`FalseStart`) all followers are on `H`, both leaders are at their ends, and `l'` looks and has a good view, but `l` still has an old target straight below.  `SomeFalse` is a false start with `l` and `l'` in one of the two
orders.  `AllAt`: all followers rest on `H`, with place and target.  `Falls`: `l` goes below its home line, `l'` is not inside, and the followers are on `H`, but for one of a colour of its own, which may be up to `1/4` off.

## Results

1. **`falls_ends`**: `Falls` at `s`, with `l` staying on its column, all followers at rest on `H`, and two colours or more among them.  Then the start is over in time.  No homecoming is asked for, so no `Drop`.
2. **`start_ends`**: a false start with all followers at rest on `H` at that time is over in time, for any colours.
3. **`rest_over`**: from the hypotheses of `rest_ends` (a homecoming on `H` with all followers at rest and `l'` outside, any old target of `l`) the start is over in time, or `Arrived`.  The case `SomeFalse` is gone.  **`still_over`** is the same for `still_ends`,
   where either leader may be the one that is outside.
4. **`stale_of_someFalse`**: any `SomeFalse`, with no history given, is over in time or a **`StaleStart`**: at this very false start some follower has its target off `H`.  So these are the only false starts that evade 2.
5. **Case B with both leaders home** (`over_or_homeCome`): over in time, or `HomeCome`, which has neither `SomeFalse` nor `Falsely`.  It is contained in the residuals of 7844 (`OutOld`) and of 7941 (`HomeMet`).

## Why

* **`Falsely` asks for more than its proof needs.**  `SevenLastHomeOutSkewed.falsely_or_dropped` starts at a homecoming that `l` drops off (`Drop`), and it uses this state only for `Falls` and for the followers at rest.  A false start is no homecoming, as both
  leaders are at their ends, so `Falsely` does not apply to it; but `Falls` holds there, if the followers rest.  So the same way leads from there to `Dropped`, and `dropped_ends` ends the start.
* **One colour**: `Flat.drop_ends` of `SevenLastHomeOutBack.lean`.
* **`AllAt` need not last up to the false start.**  In `rest_ends` a false start comes only from `sinks_ends`, so after a state where all followers rest, `l` goes down on its base column and `l'` is on its home line.  This earlier state itself is over in time
  (`sinks_over`).  The conclusion of `rest_ends` does not name it; so `sinks_ends`, `meet`, `arrives` and `rest_ends` are proved here once more without the false start.

## Status

PROVED: proved here in full, from the accepted files.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no
leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *All* is `F : AllAt` at `s`.  *Colours* is `hu : Hues` (two followers have different colours).  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t`
and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  `hE` gives the number of epochs in the last column.  "Contradiction" means: over in time, as the
run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`rest_over`** | Open, Eight, Low, `hH : HomeX` at `s`, `rest` (all targets of followers are on `H`), `out` (`l'` is outside), `hE` | PROVED: `Arrived` at some time; `comeEpochs` |
| **`still_over`** | as `rest_over`, without `out` | PROVED: `Arrived` at some time for one of the two leaders; `comeEpochs` |
| **`start_ends`** | Open, Eight, Low, `h : FalseStart` at `s`, `rest` (all targets of followers are on `H` at `s`), `hE` | PROVED: contradiction; `startEpochs` |
| **`stale_of_someFalse`** | Open, Eight, Low, `h : SomeFalse` up to `T₁`, `hE` from `T₁` on | PROVED: `StaleStart` up to `T₁`; `startEpochs` |
| **`falls_ends`** | `F₀ : Falls` at `σ`, `Q : AllAt` at `σ`, `hx` (the target of `l` is on its column), Open, Eight, Colours, Low, `hE` | PROVED: contradiction; `fallEpochs` of 7941 |
| `falls_or_dropped` | as `falls_ends` | PROVED: `Dropped` at some time; `dropAllEpochs` of 7924 |
| `sinks_over` | Open, Eight, Low, All, `h : Sinks` (`l` goes down on its base column), `h' : Along` (`l'` is on its home line and goes along it), `hE` | PROVED: contradiction; `startEpochs` |
| `meet_over` | Open, Eight, Low, All, `p`, `p'` (both leaders `Beneath` their home lines), `h`, `h'` (each goes `Along` it, `Past` it, or `Sinks`), `some` (not both sink), `hE` | PROVED: contradiction; `startEpochs` |
| `arrives_over` | Open, Eight, Low, All, `home` (`l'` rests at its end), `o` (`l` is not outside), `h` (`l` is `Tame` or `Unmoved`), `hE` | PROVED: `Arrived` at `s`; `startEpochs` |
| `called_over` | Open, Eight, Low, `h : Called`, `hE` | PROVED: `OldFoll` or `LeadHome`; `comeEpochs` |
| **`over_or_homeCome`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeCome` for one of the two leaders; `allComeEpochs` |
| **`over_or_outCome`** | Duo, Eight, Bounds, Rooted, `hE`, Home, Read, `h : OutLeft` | PROVED: over in time, or `OutCome`; `allComeEpochs` |
| `outCome_of` | Open, Eight, Low, `h : OutCalled` up to `T₁`, `hE` from `T₁` on | PROVED: `OutCome`; `comeEpochs` |
| `StaleStart.someFalse`, `StaleStart.symm`, `LeadHome.oldLead`, `OutCome.outOld`, `OutCome.outMet`, `HomeCome.homeMet` | `h`, the smaller residual | PROVED: the older residual, at the same times |
| `StaleStart`, `LeadHome`, `OutCome`, `HomeCome`, `startEpochs`, `comeEpochs`, `allComeEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  The proofs of `falls_or_dropped`, `sinks_over`, `meet_over`, `arrives_over` and `rest_over` follow those of `falsely_or_dropped` (7924), `sinks_ends`, `meet`, `arrives` and `rest_ends`
(7844); the accepted files are not changed.

**Not covered here.**

* **`StaleStart`**: a false start at which some follower has a target off `H`.  Nothing is proved from it on, and it is not shown that it occurs.  It is left where a later file (as 7852, 7853, 7860, 7862) names a `SomeFalse` that does not come from `rest_ends` or
  `still_ends`; those files are not restated here.
* **`Arrived`**, for either leader: taken over from 7844 as it is.
* **`OldFoll`** (`Called` with an old target of a follower): taken over as it is.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is.  If the targets of both leaders are off their base columns, `HomeCome` is stated for one only.
* Strictness: that a run reaches one of the states taken out is not proved, only the containments.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**; odd teams; case A2.1.
* The numbers of epochs are not sharp.
* So the correctness of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutSomeFalse

/-! ## 1. From a leader that goes down beside followers at rest to `Dropped` -/

section chain

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOld (not_out in_of_snd)
open SevenLastHomeOutLess (Fo Hues Two FalseStart Falls Drop)
open SevenLastHomeOutFalse (Halfway Mixed Served half_two falseEpochs servedEpochs)
open SevenLastHomeOutHalfway
open SevenLastHomeOutLift
open SevenLastHomeOutRegained

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' : Fin w.1.n} {σ T N J : ℕ} {H B : ℝ}

/-- **`Falls` with all followers at rest and two colours or more: over in time, or some state is `Dropped`.**  The proof is that of `SevenLastHomeOutSkewed.falsely_or_dropped`, which begins at a homecoming; only `Falls` and the followers at rest are used of it. -/
theorem falls_or_dropped (F₀ : Falls r α c b b' l l' H σ) (Q : SevenLastHomeOutCalled.AllAt r α c H σ) (hx : (plc r α c σ l).1 = (tgt r α c σ l).1) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c)
    (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (SevenLastHomeOutSkewed.dropAllEpochs J N (SevenStartEnds.size δ w.1)) σ T) : ∃ y, σ ≤ y ∧ y ≤ T ∧ SevenLastHomeOutSkewed.Dropped r α c b b' l l' H y := by
  have D := O.duo
  unfold SevenLastHomeOutSkewed.dropAllEpochs at hE
  obtain ⟨T₂, E, E₃⟩ := epochs_add _ hE
  obtain ⟨T₃, E₃, E₄⟩ := epochs_add _ E₃
  unfold falseEpochs at E
  obtain ⟨T₄, E₁, E₂⟩ := epochs_add (1 + (J + (N + 2 + 1) + 1)) E
  have q1 := epochs_le E₂
  have q2 := epochs_le E₃
  have q3 := epochs_le E₄
  -- the false start at `τ`
  obtain ⟨τ, t1, t2, t3, al, t4, Fr⟩ := SevenLastHomeOutSkewed.falls_first F₀ (O.mono (by omega)) n8 hB hN hJ hx E₁
  obtain ⟨-, -, p1, p2, p3, p4⟩ := id t3
  have tm := SevenLastMono.team_in D (t := τ) (by rw [p1, offs_base D.b0]) (by rw [p2, offs_base D.b0'])
  obtain ⟨g₀, -, hg, og, tg⟩ := half_two D n8 hu tm l
  -- the first `Halfway` at `x`
  obtain ⟨x₀, x1, x2, x3⟩ := t4.ends (O.mono (by omega)) n8 hu hB hN hJ hg og tg (epochs_earlier t2 E₂)
  have ex : ∃ x, τ ≤ x ∧ Halfway r α c b b' l l' H x := ⟨x₀, x1, x3⟩
  have xT : Nat.find ex ≤ T₂ := (Nat.find_min' ex ⟨x1, x3⟩).trans x2
  obtain ⟨y1, X⟩ := Nat.find_spec ex
  have mx : ∀ t, τ ≤ t → t < Nat.find ex → ¬ Halfway r α c b b' l l' H t := fun t h1 h2 h3 => Nat.find_min ex h2 ⟨h1, h3⟩
  generalize Nat.find ex = x at xT y1 X mx
  have sv : ∀ t, τ ≤ t → t ≤ x → Served r α c b b' l l' H t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => t4
    | succ t ht ih => exact fun h => ((ih (by omega)).next O (by omega) n8 hu (mx t ht (by omega)) hg og tg).1
  -- the first `Lift` at `v`
  have E₃ := epochs_earlier xT E₃
  obtain ⟨v₀, v1, v2, v3⟩ := halfway_or_lift X (O.mono (by omega)) n8 hu hB hN hJ E₃
  have ev : ∃ v, x ≤ v ∧ Lift r α c b b' l l' H v := ⟨v₀, v1, v3⟩
  have vT : Nat.find ev ≤ T₃ := (Nat.find_min' ev ⟨v1, v3⟩).trans v2
  obtain ⟨w1, L⟩ := Nat.find_spec ev
  have mv : ∀ t, x ≤ t → t < Nat.find ev → ¬ Lift r α c b b' l l' H t := fun t h1 h2 h3 => Nat.find_min ev h2 ⟨h1, h3⟩
  generalize Nat.find ev = v at vT w1 L mv
  have tx := SevenLastMono.team_in D (t := x) (by rw [X.home, offs_base D.b0]) (by rw [X.home', offs_base D.b0'])
  obtain ⟨g, g', Cr⟩ := crew_of D n8 tx (X.one D n8)
  obtain ⟨h, mh, gh, hc⟩ : ∃ h, InHalf r α c b h ∧ g ≠ h ∧ w.1.col h = w.1.col g := by
    rcases Cr.kind with ⟨-, h, -, ⟨m, hc⟩, -, d, -⟩ | ⟨h1, h2, -⟩
    · exact ⟨h, m, fun h' => by rw [h'] at d; exact lt_irrefl _ d, hc⟩
    · exact ⟨g', Cr.mg', h1, h2⟩
  have kp : ∀ t, x ≤ t → t ≤ v → Kept r α c b b' l l' g g' H t ∧ Past r α c b H g l t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨kept_of X.serv D hu X.home X.home' Cr, past_of X.serv D⟩
    | succ t ht ih =>
      intro h'
      obtain ⟨h1, h2⟩ := ih (by omega)
      exact ⟨(h1.next O (by omega) Cr (mv t ht (by omega))).1, h2.next h1 O (by omega) Cr L.apart mh gh hc⟩
  obtain ⟨Kv, Pv⟩ := kp v w1 le_rfl
  obtain ⟨g₁, Z, K, A⟩ := aloft_of L Kv Pv D n8 hu Cr
  -- at the `Lift` all followers are on their rows under `Z`
  have rows : ∀ j, Fo r α c j → (plc r α c v j).2 = rowOf w.1.col Z j := by
    obtain ⟨β, p, a, Z', -, -, -, hr⟩ := L.view
    have h1 := hr g₁ K.mg.1
    have h2 := (A.rest g₁ K.mg).1
    have h3 := K.lev
    intro j hj
    have h4 := hr j hj
    unfold gap rowOf row at h1 h4
    unfold rowOf row at h3 ⊢
    linarith
  -- the run from `τ` to `v`
  have flat := SevenLastHomeOutSkewed.flat_run O K (by omega) Fr (fun j hj => ⟨(Q j hj).1, (Q j hj).2⟩) τ t1 le_rfl
  have Tr := SevenLastHomeOutSkewed.tracked_run O n8 K (SevenLastHomeOutSkewed.wait_of t3 al flat D n8 hu) p4 (y1.trans w1) (by omega) (fun j hj => flat j hj.1)
    (fun t h1 h2 => by
      rcases le_total t x with h | h
      · have S := sv t h1 h
        exact ⟨S.place.1, S.other.1, S.no_home D hg (S.rest D hg og tg).1⟩
      · have S := (kp t h h2).1
        exact ⟨S.place.1, S.other.1, S.no_home D Cr⟩)
    (fun t h1 h2 y hl hS => by
      rcases lt_or_ge t x with h | h
      · exact y.ne ((sv t h1 h.le).good D n8 hu (mx t h1 h) (D.lead' t) hl hS).1
      · have S := (kp t h h2.le).1
        obtain ⟨z, z'⟩ := in_of_snd D hS
        have tt := SevenLastMono.team_in D z z'
        rcases S.good O (by omega) Cr (mv t h h2) (D.lead' t) hl hS with ⟨k, -⟩ | ⟨⟨a, ha, Z', hF⟩, -⟩
        · exact y.ne k
        · exact mv t h h2 (S.lift D Cr L.apart z tt (D.lead' t) hl ha hF))
    (fun t h1 h2 y => by
      rcases lt_or_ge t x with h | h
      · exact ((sv t h1 h.le).next O (by omega) n8 hu (mx t h1 h) hg og tg).2 y
      · exact ((kp t h h2.le).1.next O (by omega) Cr (mv t h h2)).2 y) rows
  -- one follower is off `H`
  obtain ⟨m, hm, cm⟩ := K.low
  have m1 : (plc r α c v m).2 < H := by rw [rows m hm]; linarith [K.below hm cm]
  obtain ⟨f, hf, others, h'⟩ := Tr.resolve_left fun k => m1.ne (k.1 m hm).1
  have mf : m = f := by_contra fun k => m1.ne (others m hm k).1
  subst mf
  have hv : offs b' (plc r α c v l').1 = 0 := by rw [L.home', offs_base D.b0']
  obtain ⟨-, -, k3, k4⟩ := h'.resolve_left fun k => m1.ne k.1
  obtain ⟨y, y1', y2', R⟩ := SevenLastHomeOutSkewed.aloft_or_dropped (g := g₁) (f := m) A ⟨⟨hv.ge, k4 hv.ge⟩, others, k3⟩ O n8 K hf cm (fun k => absurd k (by rw [hv]; exact lt_irrefl _)) hB hN hJ (epochs_earlier vT E₄)
  exact ⟨y, by omega, y2', R⟩

/-- **A leader that goes down on its column beside followers at rest, with two colours or more: over in time.**  No homecoming is asked for. -/
theorem falls_ends (F₀ : Falls r α c b b' l l' H σ) (Q : SevenLastHomeOutCalled.AllAt r α c H σ) (hx : (plc r α c σ l).1 = (tgt r α c σ l).1) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c)
    (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (SevenLastHomeOutDropped.fallEpochs J N (SevenStartEnds.size δ w.1)) σ T) : False := by
  unfold SevenLastHomeOutDropped.fallEpochs at hE
  obtain ⟨T₂, E, E'⟩ := epochs_add _ hE
  obtain ⟨y, -, y2, R⟩ := falls_or_dropped F₀ Q hx (O.mono (epochs_le E')) n8 hu hB hN hJ E
  exact SevenLastHomeOutDropped.dropped_ends R O hB hN hJ (epochs_earlier y2 E')

end chain

section time

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo Hues FalseStart Falls)
open SevenLastHomeOutBack (Past goneEpochs dropEpochs look_out look_home kinds_home)
open SevenLastHomeOutCalled
open SevenLastHomeOutDropped (fallEpochs)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' : Fin w.1.n} {s t σ T T₁ N J : ℕ} {H B X : ℝ}

/-! ## 2. A false start beside followers at rest -/

/-- The epochs of `start_ends`. -/
def startEpochs (J N S : ℕ) : ℕ := dropEpochs J N + fallEpochs J N S

/-- **`l` goes down on its base column while `l'` goes home**, all followers at rest: over in time.  `sinks_ends` of `SevenLastHomeOutCalled.lean` leaves a false start here. -/
theorem sinks_over (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (F : AllAt r α c H s) (h : Sinks b H (plc r α c s l) (tgt r α c s l)) (h' : Along b' H (plc r α c s l') (tgt r α c s l'))
    (hE : r.EpochsBetween (startEpochs J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := O.duo
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  obtain ⟨k1, k2, k3⟩ := h'
  by_cases hu : Hues r α c
  · have S : Falls r α c b b' l l' H s := by
      refine ⟨fun j hj => ⟨(F j hj).by, fun _ => F j hj⟩, h1.ge, ?_, ⟨h2.ge, ?_⟩, ⟨k1.1.1, k2.1.1⟩, .inl hu⟩
      · rw [h1]; norm_num; exact h3
      · rw [h2]; norm_num; exact h4
    exact falls_ends S F (offs_inj D.b0 (h1.trans h2.symm)) O n8 hu hB hN hJ (epochs_fewer hE (Nat.le_add_left _ _))
  · exact SevenLastHomeOutBack.Flat.drop_ends ⟨F, ⟨h1.ge, h2.ge⟩, k1.1.1, k2.1.1⟩ O n8 hu hB hN hJ k1 ⟨k2, k3⟩ h1 h2 h3 h4 (epochs_fewer hE (Nat.le_add_right _ _))

/-- **A false start with all followers at rest is over in time**, any colours, any history. -/
theorem start_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : FalseStart r α c b b' l l' H s) (rest : ∀ f, Fo r α c f → (tgt r α c s f).2 = H)
    (hE : r.EpochsBetween (startEpochs J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := O.duo
  obtain ⟨⟨hl, -⟩, h1, p1, p2, p3, p4⟩ := h
  refine sinks_over O n8 hB hN hJ (fun j hj => ⟨h1 j (D.inner s hj), rest j hj⟩) ⟨⟨?_, ?_⟩, ?_, p4⟩ ?_ hE
  · rw [p1]; exact offs_base D.b0
  · rw [p3]; exact offs_base D.b0
  · rw [p1]
  · rw [(D.look hl).1, p2]; exact along_base b' H

/-- **A false start of either leader at which some follower has its target off `H`.** -/
def StaleStart (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (FalseStart r α c b b' l l' H τ ∨ FalseStart r α c b' b l' l H τ) ∧ ∃ f, Fo r α c f ∧ (tgt r α c τ f).2 ≠ H

/-- `StaleStart` is part of `SomeFalse`. -/
theorem StaleStart.someFalse (h : StaleStart r α c b b' l l' H s T) : SomeFalse r α c b b' l l' H s T := by
  obtain ⟨τ, h1, h2, h3, -⟩ := h
  exact ⟨τ, h1, h2, h3⟩

theorem StaleStart.symm (h : StaleStart r α c b b' l l' H s T) : StaleStart r α c b' b l' l H s T := by
  obtain ⟨τ, h1, h2, h3, h4⟩ := h
  exact ⟨τ, h1, h2, h3.symm, h4⟩

/-- **`SomeFalse` with no history**: over in time, or a `StaleStart`. -/
theorem stale_of_someFalse (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : SomeFalse r α c b b' l l' H s T₁) (hE : r.EpochsBetween (startEpochs J N (SevenStartEnds.size δ w.1)) T₁ T) :
    StaleStart r α c b b' l l' H s T₁ := by
  obtain ⟨τ, h1, h2, h3⟩ := h
  refine ⟨τ, h1, h2, h3, ?_⟩
  by_contra no
  push Not at no
  rcases h3 with h3 | h3
  · exact start_ends O n8 hB hN hJ h3 no (epochs_earlier h2 hE)
  · exact start_ends O.symm n8 hB.symm hN hJ h3 no (epochs_earlier h2 hE)

/-! ## 3. A homecoming with all followers at rest -/

/-- **Both leaders `Beneath` their home lines and `Tame`, not both sinking**, all followers at rest: over in time.  `SevenLastHomeOutCalled.meet` leaves a false start here. -/
theorem meet_over (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (F : AllAt r α c H s) (p : Beneath b H (plc r α c s l)) (p' : Beneath b' H (plc r α c s l'))
    (h : Along b H (plc r α c s l) (tgt r α c s l) ∨ Past b H (tgt r α c s l) ∨ Sinks b H (plc r α c s l) (tgt r α c s l))
    (h' : Along b' H (plc r α c s l') (tgt r α c s l') ∨ Past b' H (tgt r α c s l') ∨ Sinks b' H (plc r α c s l') (tgt r α c s l'))
    (some : ¬ (Sinks b H (plc r α c s l) (tgt r α c s l) ∧ Sinks b' H (plc r α c s l') (tgt r α c s l'))) (hE : r.EpochsBetween (startEpochs J N (SevenStartEnds.size δ w.1)) s T) : False := by
  have D := O.duo
  have hE' : r.EpochsBetween (1 + goneEpochs J N) s T := epochs_fewer hE (by unfold startEpochs dropEpochs; omega)
  rcases h with h | h | h
  · rcases h' with h' | h' | h'
    · refine O.opn s (epochs_le hE) ?_
      exact SevenLastManyEightAligned.over_of_homeward (Ξ := H) D (fun f hf => (F f (D.inner 0 hf)).1) (fun f hf => (F f (D.inner 0 hf)).2) h.1 h'.1 ⟨⟨h.2.1.1.1, h.2.2⟩, h.2.1.2⟩
        ⟨⟨h'.2.1.1.1, h'.2.2⟩, h'.2.1.2⟩
    · exact past_ends O n8 hB hN hJ F p' h' hE'
    · exact sinks_over O.symm n8 hB.symm hN hJ F h' h hE
  · exact past_ends O.symm n8 hB.symm hN hJ F p h hE'
  · rcases h' with h' | h' | h'
    · exact sinks_over O n8 hB hN hJ F h h' hE
    · exact past_ends O n8 hB hN hJ F p' h' hE'
    · exact some ⟨h, h'⟩

/-- **`l'` rests at its end, `l` is not outside**: over in time, or `Arrived`. -/
theorem arrives_over (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (F : AllAt r α c H s) (home : plc r α c s l' = (b', H) ∧ tgt r α c s l' = (b', H)) (o : offs b (plc r α c s l).1 ≤ 0)
    (h : Tame b H (plc r α c s l) (tgt r α c s l) ∨ Unmoved b H (plc r α c s l) (tgt r α c s l)) (hE : r.EpochsBetween (startEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    Arrived r α c b b' l l' H s := by
  have D := O.duo
  by_contra no2
  have nw := fun h => no2 ⟨F, home, o, h⟩
  have nw1 := fun h => nw (.inl h)
  have p0 : offs b (plc r α c s l).1 = 0 := le_antisymm o (not_lt.1 fun h => nw1 (.inl h))
  have z0 : 0 ≤ offs b (tgt r α c s l).1 := not_lt.1 fun h => nw1 (.inr h)
  have pb : (plc r α c s l).1 = b := offs_inj D.b0 (p0.trans (offs_base D.b0).symm)
  have nw2 := fun h => nw (.inr ⟨pb, h⟩)
  -- one colour and all on the base columns is over
  have hues : (tgt r α c s l).1 = b → Hues r α c := fun h => by
    by_contra hu
    exact quiet_ends O n8 hu hB hN hJ F pb h (by rw [home.1]) (by rw [home.2]) (epochs_fewer hE (Nat.le_add_right _ _))
  have p1 : (plc r α c s l).2 ≤ H := not_lt.1 fun h => nw2 (.inl ⟨h, by
    rcases z0.eq_or_lt with h' | h'
    · exact .inl (hues (offs_inj D.b0 (h'.symm.trans (offs_base D.b0).symm)))
    · exact .inr h'⟩)
  have p : Beneath b H (plc r α c s l) := ⟨p0.ge, by rw [p0]; norm_num; exact p1⟩
  have k' : Along b' H (plc r α c s l') (tgt r α c s l') := by rw [home.1, home.2]; exact along_base b' H
  have q : Along b H (plc r α c s l) (tgt r α c s l) ∨ Past b H (tgt r α c s l) ∨ Sinks b H (plc r α c s l) (tgt r α c s l) := by
    rcases h with h | ⟨-, h⟩ | ⟨⟨-, h1⟩, h2, h3⟩
    · exact h.cases D.b0 p
    · exact absurd h (not_lt.2 z0)
    · have zb : (tgt r α c s l).1 = b := offs_inj D.b0 (h1.trans (offs_base D.b0).symm)
      have z1 : (tgt r α c s l).2 ≤ H := not_lt.1 fun h => nw2 (.inr ⟨hues zb, zb, h⟩)
      have a1 : plc r α c s l = (b, H) := Prod.ext pb (le_antisymm p1 h2)
      have a2 : tgt r α c s l = (b, H) := Prod.ext zb (le_antisymm z1 (h2.trans h3))
      left; rw [a1, a2]; exact along_base b H
  refine meet_over O n8 hB hN hJ F p (.of_line k'.1) q (.inl k') (fun h => ?_) hE
  have := h.2.2.2
  rw [home.2] at this
  exact lt_irrefl _ this

/-- The epochs of `rest_over`. -/
def comeEpochs (J N S : ℕ) : ℕ := 1 + ((J + (N + 2 + 1) + 1) + startEpochs J N S)

/-- **Any homecoming on `H` with all followers at rest, `l'` outside: over in time, or `Arrived`.**  These are the hypotheses of `SevenLastHomeOutCalled.rest_ends`, which leaves a false start of either leader too. -/
theorem rest_over (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hH : HomeX (plc r α c s) H) (rest : ∀ f, Fo r α c f → (tgt r α c s f).2 = H)
    (out : 0 < offs b' (plc r α c s l').1) (hE : r.EpochsBetween (comeEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Arrived r α c b b' l l' H τ := by
  have D := O.duo
  unfold comeEpochs at hE
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add (J + (N + 2 + 1) + 1) hE
  have uT := epochs_le hE₁
  have T1T := epochs_le hE₂
  obtain ⟨v, v1, v2, vl, -, -⟩ := SevenLooseCut.next_look D E l
  have F₀ : AllAt r α c H s := fun j hj => ⟨hH.1 j (D.inner s hj), rest j hj⟩
  let Out : ℕ → Prop := fun τ => 0 < offs b (plc r α c τ l).1 ∨ 0 < offs b' (plc r α c τ l').1
  -- the two leaders at `s`
  have P := hH.2.1 b l (D.lead s)
  have P' := hH.2.1 b' l' (D.lead' s)
  have L₀ : Tame b H (plc r α c s l) (tgt r α c s l) ∨ Unmoved b H (plc r α c s l) (tgt r α c s l) := by
    rcases kinds_home O.symm (by omega) hH with ⟨k1, k2⟩ | ⟨-, k⟩ | ⟨k, k2⟩
    · exact .inl (.inl ⟨P, k1, k2⟩)
    · exact .inl (.inr (.inr (.inr ⟨.of_line P, k⟩)))
    · have o : offs b (plc r α c s l).1 = 0 := by rw [k]; exact offs_base D.b0
      have h2 : (plc r α c s l).2 = H := by rw [k]
      rcases lt_trichotomy (offs b (tgt r α c s l).1) 0 with z | z | z
      · exact .inr (.inl ⟨o.le, z⟩)
      · rcases le_total (tgt r α c s l).2 (plc r α c s l).2 with h | h
        · exact .inl (.inr (.inl ⟨z.trans o.symm, h⟩))
        · exact .inr (.inr ⟨⟨o, z⟩, h2.ge, h⟩)
      · exact .inl (.inr (.inr (.inr ⟨.of_line P, k2 z⟩)))
  have L₀' : Tame b' H (plc r α c s l') (tgt r α c s l') ∧ Beneath b' H (tgt r α c s l') := by
    rcases kinds_home O (by omega) hH with ⟨k1, k2⟩ | ⟨-, k⟩ | ⟨k, -⟩
    · exact ⟨.inl ⟨P', k1, k2⟩, .of_line k1⟩
    · exact ⟨.inr (.inr (.inr ⟨.of_line P', k⟩)), .of_past k⟩
    · rw [k] at out; simp only [offs_base D.b0', lt_self_iff_false] at out
  -- as long as a leader is outside
  have run : ∀ τ, s ≤ τ → τ ≤ T → (∀ x, s ≤ x → x < τ → Out x) → AllAt r α c H τ ∧
      ((Tame b H (plc r α c τ l) (tgt r α c τ l) ∨ Unmoved b H (plc r α c τ l) (tgt r α c τ l)) ∧ (v < τ → Tame b H (plc r α c τ l) (tgt r α c τ l))) ∧
      Tame b' H (plc r α c τ l') (tgt r α c τ l') ∧ Beneath b' H (plc r α c τ l') ∧ Beneath b' H (tgt r α c τ l') := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ _ => ⟨F₀, ⟨L₀, fun h => absurd h (by omega)⟩, L₀'.1, .of_line P', L₀'.2⟩
    | succ τ hτ ih =>
      intro h hx
      obtain ⟨i1, ⟨i2, i3⟩, i4, i5, i6⟩ := ih (by omega) fun x a1 a2 => hx x a1 (by omega)
      have ho : Out τ := hx τ hτ (by omega)
      refine ⟨i1.next O (by omega) ho, ?_, ?_⟩
      · rcases D.one τ l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · rw [e1, e2]
          refine ⟨i2.imp (fun h => h.mix D.b0 b0 b1) fun h => h.mix D.b0 b0 b1, fun hv => ?_⟩
          rcases (show v ≤ τ by omega).lt_or_eq with h' | rfl
          · exact (i3 h').mix D.b0 b0 b1
          · have hv := (look_tame O.symm (by omega) vl i1 ho.symm).1
            rw [e2] at hv
            rwa [← e1, show plc r α c (v + 1) l = plc r α c v l from congrFun (D.look vl).2.1 l]
        · have h' := (look_tame O.symm (by omega) hl i1 ho.symm).1
          rw [e1]
          exact ⟨.inl h', fun _ => h'⟩
      · rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · rw [e1, e2]
          exact ⟨i4.mix D.b0' b0 b1, i5.mix D.b0' i6 b0 b1, i6⟩
        · obtain ⟨h1, h2⟩ := look_tame O (by omega) hl i1 ho
          rw [e1]
          exact ⟨h1, i5, h2 i5⟩
  by_cases hx : ∃ τ, s ≤ τ ∧ τ ≤ T₁ ∧ ¬ Out τ
  · -- the first time that nobody is outside
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = Nat.find hx := ⟨_, rfl⟩
    obtain ⟨s1, s2, s3⟩ : s ≤ τ ∧ τ ≤ T₁ ∧ ¬ Out τ := hτ ▸ Nat.find_spec hx
    have before : ∀ x, s ≤ x → x < τ → Out x := fun x a1 a2 => by
      by_contra h
      exact Nat.find_min hx (hτ ▸ a2) ⟨a1, by omega, h⟩
    have sτ : s ≠ τ := by rintro rfl; exact s3 (.inr out)
    obtain ⟨m, rfl⟩ : ∃ m, τ = m + 1 := ⟨τ - 1, by omega⟩
    obtain ⟨i1, ⟨i2, -⟩, i4, i5, i6⟩ := run m (by omega) (by omega) fun x a1 a2 => before x a1 (by omega)
    obtain ⟨j1, ⟨j2, -⟩, j4, j5, j6⟩ := run (m + 1) (by omega) (by omega) before
    have s4 : ¬ 0 < offs b (plc r α c (m + 1) l).1 := fun h => s3 (.inl h)
    have s5 : ¬ 0 < offs b' (plc r α c (m + 1) l').1 := fun h => s3 (.inr h)
    have hE₃ := epochs_earlier s2 hE₂
    rcases before m (by omega) (by omega) with ho | ho
    · -- `l` comes home
      have back : plc r α c (m + 1) l = (b, H) ∧ tgt r α c (m + 1) l = (b, H) := by
        have h1 : Tame b H (plc r α c m l) (tgt r α c m l) := i2.resolve_right fun h => by
          rcases h with ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩ <;> linarith
        rcases D.one m l with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, -⟩
        · rw [e1, e2]; rw [e1] at s4; exact h1.back D.b0 ho b0 b1 (not_lt.1 s4)
        · rw [e1] at s4; exact absurd ho s4
      have k : Along b H (plc r α c (m + 1) l) (tgt r α c (m + 1) l) := by rw [back.1, back.2]; exact along_base b H
      exact (meet_over O n8 hB hN hJ j1 (.of_line k.1) j5 (.inl k) (j4.cases D.b0' j5) (fun h => by
        have := h.1.2.2
        rw [back.2] at this
        exact lt_irrefl _ this) hE₃).elim
    · -- `l'` comes home
      have back : plc r α c (m + 1) l' = (b', H) ∧ tgt r α c (m + 1) l' = (b', H) := by
        rcases D.one m l' with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, -⟩
        · rw [e1, e2]; rw [e1] at s5; exact i4.back D.b0' ho b0 b1 (not_lt.1 s5)
        · rw [e1] at s5; exact absurd ho s5
      exact ⟨m + 1, s1, by omega, arrives_over O n8 hB hN hJ j1 back (not_lt.1 s4) j2 hE₃⟩
  -- a leader is outside up to `T₁`
  exfalso
  push Not at hx
  have all := fun τ (a1 : s ≤ τ) (a2 : τ ≤ T₁) => run τ a1 (by omega) fun x a3 a4 => hx x a3 (by omega)
  by_cases hh : ∃ σ, u ≤ σ ∧ σ ≤ T₁ ∧ ∃ H, HomeX (plc r α c σ) H
  · -- a homecoming after `l` has looked
    obtain ⟨σ, s1, s2, h⟩ := hh
    obtain ⟨j1, ⟨-, j2⟩, j4, j5, -⟩ := all σ (by omega) s2
    have h := j1.home D h
    have p : Beneath b H (plc r α c σ l) := .of_line (h.2.1 b l (D.lead σ))
    exact meet_over O n8 hB hN hJ j1 p j5 ((j2 (by omega)).cases D.b0 p) (j4.cases D.b0' j5) (fun ⟨h1, h2⟩ => by
      rcases hx σ (by omega) s2 with h | h
      · exact h.ne' h1.1.1
      · exact h.ne' h2.1.1) (epochs_earlier s2 hE₂)
  · -- no homecoming any more
    push Not at hh
    obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
    exact SevenLastHomeAlone.blind_over (g := g) (y := H) (v := u) (T := T₁) ⟨D, O.frame, fun v hv => O.opn v (hv.trans T1T)⟩ hB hN hJ hg (fun τ a1 a2 ⟨H', h⟩ => hh τ a1 a2 H' h)
      (fun τ a1 a2 _ => by
        rcases hx τ (by omega) a2 with h | h
        · exact SevenMixed.out_not_snd (D.lead τ) h D.b0 l'
        · exact SevenMixed.out_not_snd (D.lead' τ) h D.b0' l') (fun τ a1 a2 => (all τ (by omega) a2).1 g hg) hE₁

/-- **Any homecoming with all followers at rest**: over in time, or one of the leaders has come home and the other one is not ready.  These are the hypotheses of `SevenLastHomeOutCalled.still_ends`. -/
theorem still_over (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hH : HomeX (plc r α c s) H) (rest : ∀ f, Fo r α c f → (tgt r α c s f).2 = H)
    (hE : r.EpochsBetween (comeEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Arrived r α c b b' l l' H τ ∨ Arrived r α c b' b l' l H τ) := by
  have D := O.duo
  obtain ⟨β, p, hp, hne⟩ := hH.2.2
  have h0 := (hH.2.1 β p hp).1.1
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have out := lt_of_le_of_ne h0 fun h => hne (offs_inj D.b0 (h.symm.trans (offs_base D.b0).symm))
    obtain ⟨τ, h1, h2, h3⟩ := rest_over O.symm n8 hB.symm hN hJ hH rest out hE
    exact ⟨τ, h1, h2, .inr h3⟩
  · have out := lt_of_le_of_ne h0 fun h => hne (offs_inj D.b0' (h.symm.trans (offs_base D.b0').symm))
    obtain ⟨τ, h1, h2, h3⟩ := rest_over O n8 hB hN hJ hH rest out hE
    exact ⟨τ, h1, h2, .inl h3⟩

/-! ## 4. The residual of case B -/

/-- **`Called` by an old target of `l`, and what is left of it**: all followers rest, and between `s` and `T` the leader `l'` comes home and `l` is not ready. -/
def LeadHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SevenLastHomeOutBack.Called r α c b b' l l' H s ∧ AllAt r α c H s ∧ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ Arrived r α c b b' l l' H τ

/-- `LeadHome` is `OldLead` without the case `SomeFalse`. -/
theorem LeadHome.oldLead (h : LeadHome r α c b b' l l' H s T) : OldLead r α c b b' l l' H s T := ⟨h.1, h.2.1, .inr h.2.2⟩

/-- **`Called`: over in time, or `OldFoll`, or `LeadHome`.** -/
theorem called_over (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : SevenLastHomeOutBack.Called r α c b b' l l' H s) (hE : r.EpochsBetween (comeEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    OldFoll r α c b b' l l' H s ∨ LeadHome r α c b b' l l' H s T := by
  rcases h.why with h1 | ⟨h1, -⟩
  · exact .inl ⟨h, h1⟩
  · exact .inr ⟨h, fun j hj => ⟨h.home.1 j (O.duo.inner s hj), h1 j hj⟩, rest_over O n8 hB hN hJ h.home h1 h.out hE⟩

/-- **What is left of `OutCalled`**: `OutLess` at `t`; a last signal lifts a follower at some `u`; after it `l'` looks at a homecoming at `σ`, its first since `t`, and it is `OldFoll` or `LeadHome`. -/
structure OutCome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧ (∃ H, OldFoll r α c b b' l l' H σ ∨ LeadHome r α c b b' l l' H σ T) ∧
    (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ

/-- `OutCome` is contained in `OutOld`, the residual of 7844. -/
theorem OutCome.outOld (h : OutCome r α c b b' l l' X t T) : OutOld r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, ⟨H, h3⟩, h4⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, .inl ⟨⟨H, h3.imp id LeadHome.oldLead⟩, h4⟩⟩

/-- `OutCome` is contained in `OutMet`, the residual of 7941. -/
theorem OutCome.outMet (h : OutCome r α c b b' l l' X t T) : SevenLastHomeOutDropped.OutMet r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, ⟨H, h3⟩, h4⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, ⟨H, h3.elim (fun k => k.1) fun k => k.1⟩, h4⟩

/-- `OutCalled` up to `T₁`, and `comeEpochs` more: over in time, or `OutCome`. -/
theorem outCome_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : SevenLastHomeOutBack.OutCalled r α c b b' l l' X t T₁) (hE : r.EpochsBetween (comeEpochs J N (SevenStartEnds.size δ w.1)) T₁ T) :
    OutCome r α c b b' l l' X t T := by
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, hu, ⟨⟨H, h4⟩, h5⟩ | h4⟩ := h.back
  · exact ⟨h.old, u, σ, ⟨h1, h2, h3.trans (epochs_le hE)⟩, hu, ⟨H, called_over O n8 hB hN hJ h4 (epochs_earlier h3 hE)⟩, h5⟩
  · exact (SevenLastHomeOutDropped.falsely_ends O n8 hB hN hJ h4 (epochs_fewer (epochs_earlier h3 hE) (by unfold comeEpochs startEpochs; omega))).elim

/-- The epochs of `over_or_outCome` and `over_or_homeCome`. -/
def allComeEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := SevenLastHomeOutBack.lateEpochs n κ ρ B J N S + comeEpochs J N S

/-- **`OutLeft` at the first last step: over in time or `OutCome`**, any even `n ≥ 8`, any colours. -/
theorem over_or_outCome (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (allComeEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ OutCome r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold allComeEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutBack.over_or_outCalled D n8 hF hB hN hJ K st first hE₁ home home' R h with ⟨v, hv, h⟩ | h
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (outCome_of O n8 hB hN hJ h hE₂)

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutCome`, or `InLess` as it is. -/
def HomeCome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutCome r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- `HomeCome` is contained in `HomeMet`, the residual of 7941. -/
theorem HomeCome.homeMet (h : HomeCome r α c b b' l l' t T) : SevenLastHomeOutDropped.HomeMet r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutCome.outMet id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeCome` for one of the leaders. -/
theorem over_or_homeCome (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (allComeEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeCome r α c b b' l l' t T ∨ HomeCome r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold allComeEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutBack.over_or_homeCalled D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outCome_of O n8 hB hN hJ h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outCome_of O.symm n8 hB.symm hN hJ h hE₂) id⟩)

end time

end SevenLastHomeOutSomeFalse

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
