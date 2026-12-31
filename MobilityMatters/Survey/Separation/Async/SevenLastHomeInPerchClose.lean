module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInAllOld
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInStalled

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: `Clear` with `Close` at `Perch` is over in time unless each follower under its row truly calls its own leader

Hub task 7957, after 7935 (`SevenLastHomeInAllOld.lean`) and 7936 (`SevenLastHomeInStalled.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: the branch `Clear` with `Close` is reduced, not closed.

**The state.**  `Perch` (`SevenLastHomeInTop.Perch`) at the first last step `t` after a rest: both leaders are on their base columns, `l'` at the height `X` that is read, with a target strictly inside; `j` is the farthest follower of the half of `l'`.  *Row* means the row under `X`.
7935 leaves `Shallow` and `Stalled`; 7936 leaves `Stuck`: `Clear` fails (there are no two marks of different colours off the companions of `j`), or `Close` holds (every target is at most `1/4` under its row, and not under it at all if another follower of the same colour is nearer to the base of the half).

## Results, every even `n ≥ 8`, any number of colours, every scheduler

* **`strange_ends`**: `Perch` at `t`, `Clear`, and **one** follower `g`, of either half, with a target under its row at all, whose colour is **not** the colour of the leader of its own half: the start is over in time.  `Close` is not used, and no covering companion is needed.
* **`Snug`**, what is left of `Close`: `Close`, and each target under its row belongs to a follower with the colour of the leader of its own half.  In words (`Snug.caller`): such a follower is the true `Caller` of the leader of its own half, and its target is at most `1/4` under its row.  `Snug.one`: there is at most one in each half.
* **`snug_rest`**: if `l` has the colour of `j`, then under `Snug` the whole half of `l` is on its rows with its targets.
* **`Alien.not_over`**: a state that is taken out here, with both leaders home, is not over at `t`.
* **`PerchCaught`**, the residual, is a condition on the state at `t` only: `Shallow`, and `Clear` fails or `Snug` holds.  It is part of `PerchShallow` (7935) and of `PerchStuck` (7936).  **`over_or_homePerchCaught`** puts it into the residual of case B.  `Perch` is **not** removed.

## Why

* **No level but `X`.**  With the two marks no level under `X` fits (`level_top`), and nobody reads one above `X` (`Flat.level`).
* **A strange follower fits no view of the other leader** (`strange_shut`).  Let `g` be under its row, in the half of the leader `P`, with another colour than `P`.  In a service a follower that is called is above its row, so no service fits.  In a final phase `g` could only be a caller of the leader of its own half, with the colour of this leader; and the other leader sees `P` in its true colour.
* **No other follower moves** (`Alien.still`).  The gate of a follower may give the leaders any colours, so a final phase may fit its view.  But with `g` off its row it needs both leaders on their base columns (`final_home`).  Then the move goes by a reading (`SevenLastFalls.Views`), which uses the true colours, and `g` excludes it (`strange_views`).
* **`g` stays under its row when it looks** (`strange_look`): to read its own colour it would have to call its own leader; a colour of a higher rank sends it down, one of a lower rank is too far away.
* So once `g` has arrived, the leader of the other half is blind for ever beside a follower at rest, and `SevenLastHomeAlone.blind_over` ends the start.  For `g` in the half of `l'` this is used with the two leaders exchanged.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), and `ht` is `t ≤ T`.  *Bounds'* are `hH : Low` (at the start no leader is more than `H` over a robot) and `hN` (a lower bound for `N`); *Bounds* are also `hJ` (a lower bound for `J`).
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Inside* is `inw` (the target of `l'` is strictly inside).  *Exit* is `hE` with `SevenLooseReturn.outEpochs N` epochs from `t` to `T`; *Blind time* is `hE'` with `1 + restEpochs J N` epochs.
*Team* is `tm : Team` (with `ho`, `n` even, where `D` is not given).  *Strange* is `S : Strange` (`P` is the leader of the half of `g` and has another colour).  *Under* is `lg` or `L` (`g` is under its row).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homePerchCaught`** | Duo, `8 ≤ n`, `hF : IsFrame`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` with `crestEpochs` | PROVED: over in time, or `HomePerchCaught` for one of the two leaders |
| `over_or_caught` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, Exit, Blind time, Home, `h : HomePerchShallow` | PROVED: over in time, or `HomePerchCaught` |
| **`over_or_perchCaught`** | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, Exit, Blind time, Home, Inside, `h : Perch` | PROVED: over in time, or `PerchCaught` |
| `caught_ends` | Open, `8 ≤ n`, Bounds, Rooted, Exit, Blind time, Home, Inside, `h : Perch`, `no` (not `Caught`) | PROVED: impossible, so the start is over by `T` |
| **`strange_ends`** | Open, `8 ≤ n`, Bounds, Rooted, Exit, Blind time, Home, Inside, `h : Perch`, `cl : Clear`, `hg`, Strange, `lg` (the target of `g` is under its row) | PROVED: impossible, so the start is over by `T` |
| `alien_of_perch` | Open, `8 ≤ n`, Bounds', Rooted, Exit, Home, Inside, `h : Perch`, `cl : Clear`, `hg`, Strange, `lg` | PROVED: `Alien` at `t` |
| `HomePerchCaught.shallow`, `HomePerchCaught.stuck` | Duo, Home, `h` (the state); for the second only `h` | PROVED: `HomePerchShallow`; `HomePerchStuck` |
| `PerchCaught.shallow`, `PerchCaught.stuck`, `Caught.stuck` | the state; for the first also Duo, Home | PROVED: `PerchShallow`; `PerchStuck`; `Stuck` |
| **`Snug.caller`** | Duo, Team, `S : Snug`, `hg`, `lg` (the target of `g` is under its row) | PROVED, one state |
| `Snug.one` | Duo, Team, `S : Snug`, `hg`, `hg'`, `hb`, `og`, `og'` (two followers of one half), `lg`, `lg'` (both targets under their rows) | PROVED, one state: they are equal |
| **`snug_rest`** | Open, `8 ≤ n`, Bounds', Rooted, Exit, Home, `h : Perch`, `S : Snug`, `same` (`l` has the colour of `j`), `hk` (`k` is in the half of `l`) | PROVED, the state at `t` |
| **`Alien.not_over`** | Duo, `S : Alien`, Home | PROVED, one state: not `Over` |
| **`Alien.ends`** | Open, `8 ≤ n`, Bounds, `tm` at `t`, `S : Alien`, Blind time | PROVED: impossible, so the start is over by `T` |
| `Alien.still` | Open, `8 ≤ n`, `ht`, `S : Alien`, Under | PROVED, one look of the other leader or of a follower beside `p`, `q`, `g` |
| **`Alien.next`** | Open, `8 ≤ n`, `ht`, `S : Alien` | PROVED, one event: the state again, and `g` stays under its row; or `l'` is outside (`Off`) |
| `Alien.top` | Duo, `S : Alien`, `out` (no leader is outside), `pi`, `qi` (the marks do not look), `hc`, `cf` (present colours, true ones for the other followers), `hS` (a level `Ξ` fits) | PROVED, one view: `X ≤ Ξ + v` |
| `Alien.pair`, `Alien.no_home`, `Alien.apart` | `S : Alien` | PROVED, one state |
| `strange_at` | Duo, `hg`, Strange | PROVED: it does not change |
| `strange_look` | Team, `R : Reading`, `hY` (each level it can read is at least `X`), `hg`, Strange, Under | PROVED, one look |
| `strange_views` | Team, `V : Views` at `Y`, `hY : X ≤ Y`, `gi` (`g` does not look), `hg`, Strange, Under | PROVED: impossible |
| **`strange_shut`** | Team, `hX : X ≤ Ξ + v`, `hg`, `cg`, `cP` (`g` and `P` are shown with their colours), Strange, Under | PROVED, one view: it does not fit |
| `final_home` | `hX`, `hg`, `cg`, `lg`, `hl` (a leader), `hI : InFinal` | PROVED, one view: the leader is on its base column |
| `under_service` | `hX`, `hg`, `cg`, `lg` | PROVED, one view: no service fits |
| `Strange`, `Alien`, `Snug`, `Caught`, `PerchCaught`, `InPerchCaught`, `HomePerchCaught` | | DEFINED |

No computation and no simulation was made for this file (0 CPU-minutes).  `Alien.next` and `Alien.not_over` follow the proofs of `SevenLastHomeInStalled.Lost.next` and `Lost.not_over`, with another reason why `g` stays low.

## Not covered here

* **`Caught`**: not shown to end, nor to be impossible.  Its two cases are open:
  * *`Clear` fails*: there are no two marks off the companions.  Nothing is proved here for it.
  * *`Clear` and `Snug`*: in each half all targets are on their rows or above, but for at most one follower, which truly calls the leader of its half from at most `1/4` under its row.  By hand only: such a call fits a final phase, so nobody need be blind, and another argument is needed.
* **Whether an admitted run reaches `Perch` or a state that is taken out here**: not treated.  `Alien.not_over` speaks of the state only.
* **A foreign colour is read** (`Foreign`), and **the target of `l'` outside** (`OutRest`): kept in `HomePerchCaught` as they are.
* **A leader off its base column at `t`** (with `Drift`); case C; **`n = 6`**; odd teams; case A2.1.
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

namespace SevenLastHomeInPerchClose

/-! ## 1. One view -/

section view

open SevenLastFalls (Views)
open SevenLastBadInside (Shown svc_foll rank_ge)
open SevenLastHomeInTop (off_shown)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {g i l P : Fin n} {a : Fin m} {β v X Y Ξ : ℝ} {z : ℝ × ℝ}

/-- **`g` is strange in its half**: `P` is the leader of the half of `g`, and it has another colour than `g`. -/
def Strange (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (g : Fin n) (β : ℝ) (P : Fin n) : Prop := Leads x β P ∧ Own β (x g).1 ∧ col P ≠ col g

/-- A follower under its row for `X` fits no service from `X` on. -/
theorem under_service (hX : X ≤ Ξ + v) (hg : Foll n (x g).1) (cg : c g = col g) (lg : (x g).2 < rowOf col X g) : ¬ InService n (palette col) (Shown x c v) Ξ := by
  have r1 := rank_ge col g
  unfold rowOf row at lg
  intro hI
  rcases svc_foll cg hg hI with h | h | ⟨-, -, -, -, -, h, -⟩
  · linarith
  · unfold rowOf row at h; linarith
  · unfold rowOf row at h; linarith

/-- **A final phase with a follower under its row has every leader on its base column**, whatever colours the leaders are shown with. -/
theorem final_home (hX : X ≤ Ξ + v) (hg : Foll n (x g).1) (cg : c g = col g) (lg : (x g).2 < rowOf col X g) (hl : Leads x β l) (hI : InFinal n (palette col) (Shown x c v) Ξ) : (x l).1 = β := by
  rcases hI.2 β hl.1 _ (Shown.mem l) hl.2 with h | h | h | ⟨h, -⟩
  · exact h.2.1
  · exact congrArg Prod.fst h
  · exact h.1
  · exfalso
    have h : (x g).2 - v = Ξ - ((rk (palette col) (c g) : ℝ) + 1 / 2) := h _ (Shown.mem g) hg
    rw [cg] at h
    unfold rowOf row at lg
    linarith

/-- **A strange follower under its row for `X` fits no level from `X` on**, in each view that shows it and the leader of its half with their colours. -/
theorem strange_shut (tm : Team x col e) (hX : X ≤ Ξ + v) (hg : Foll n (x g).1) (cg : c g = col g) (cP : c P = col P) (S : Strange x col g β P) (lg : (x g).2 < rowOf col X g) :
    ¬ (InService n (palette col) (Shown x c v) Ξ ∨ InFinal n (palette col) (Shown x c v) Ξ) := by
  obtain ⟨hP, og, ne⟩ := S
  rintro (hI | hI)
  · exact under_service hX hg cg lg hI
  · have h2 := (hI.1 _ (Shown.mem g) hg).2
    rw [off_shown cg] at h2
    have neg : gap col x (Ξ + v) g < 0 := by unfold gap rowOf row; unfold rowOf row at lg; linarith
    obtain ⟨-, ⟨β', q, hq, hw, hc, hb, -, hs⟩, -⟩ := h2 neg.ne
    rw [off_shown cg] at hs
    rcases hs with ⟨-, ow⟩ | ⟨h, -⟩
    · obtain rfl := own_unique hP.1 hb (tm.onCol hg) og ow
      obtain ⟨k, rfl⟩ := Shown.ex hq
      obtain rfl := tm.lead_one hP ⟨hb, hw⟩
      have hc : c P = c g := hc
      rw [cP, cg] at hc
      exact ne hc
    · linarith

/-- **No other follower reads a level from `X` on** beside a strange follower under its row. -/
theorem strange_views (tm : Team x col e) (V : Views col x i a Y) (hY : X ≤ Y) (gi : g ≠ i) (hg : Foll n (x g).1) (S : Strange x col g β P) (lg : (x g).2 < rowOf col X g) : False := by
  obtain ⟨hP, og, ne⟩ := S
  have neg : gap col x Y g < 0 := by unfold gap rowOf row; unfold rowOf row at lg; linarith
  obtain ⟨β', P', hP', hPc, hw, -⟩ := (V.others g gi hg).2 neg.ne
  rcases hw with ⟨-, hw⟩ | ⟨hw, -⟩
  · obtain rfl := own_unique hP.1 hP'.1 (tm.onCol hg) og hw
    obtain rfl := tm.lead_one hP hP'
    exact ne hPc
  · linarith

/-- **A strange follower stays under its row when it looks** and reads the level `X`. -/
theorem strange_look (tm : Team x col e) (R : SevenLastHomeInMarks.Reading x col g X z) (hY : ∀ a Y, Views col x g a Y → X ≤ Y) (hg : Foll n (x g).1) (S : Strange x col g β P) (lg : (x g).2 < rowOf col X g) : z.2 < rowOf col X g := by
  obtain ⟨hP, og, ne⟩ := S
  obtain ⟨a, Y, γ, s, V, ⟨-, y2⟩, ⟨g0, g1⟩, ez, s4, -⟩ := R
  obtain rfl := le_antisymm y2 (hY a Y V)
  have own := (abs_le.1 V.own.1).1
  rcases lt_trichotomy (rk (palette col) (col g)) (rk (palette col) a) with hr | hr | hr
  · have hr : (rk (palette col) (col g) : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast hr
    have u : row Y (rk (palette col) a) + s ≤ max (x g).2 (rowOf col Y g - 3 / 4) := le_trans (by unfold rowOf row; linarith) (le_max_right _ _)
    rw [ez]; exact (SevenLastHomeInMarks.Reading.mix g0 g1 (le_max_left _ _) u).trans_lt (max_lt lg (by linarith))
  · exfalso
    obtain rfl := rk_eq_of_mem (mem_palette col g) V.mem hr
    have lg' : (x g).2 - row Y (rk (palette col) (col g)) < 0 := by unfold rowOf at lg; linarith
    obtain ⟨β', P', hP', hPc, hw, -⟩ := V.own.2 lg'.ne
    rcases hw with ⟨-, hw⟩ | ⟨hw, -⟩
    · obtain rfl := own_unique hP.1 hP'.1 (tm.onCol hg) og hw
      obtain rfl := tm.lead_one hP hP'
      exact ne hPc
    · linarith
  · have hr : (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) (col g) := by exact_mod_cast hr
    exfalso
    unfold row at own
    unfold rowOf row at lg
    linarith

end view

/-! ## 2. One event -/

section event

open SevenOver (HomeX)
open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenLastFalls (Views)
open SevenLastBadInside (Shown)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenRowGroups (offs_base)
open SevenLastManyEightRest (Off)
open SevenLastHomeInPerchThree (Held Sight3 row_deep same_level)
open SevenLastHomeInFallen (Band Pair Mark held_next lead_stays)
open SevenLastHomeInMarks (look_inside deep deep_at Rises up_reads mark_next)
open SevenLastHomeInStalled (Flat level_top mark_look in_team in_home)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k o p q P : Fin w.1.n} {t T : ℕ}

/-- Robots keep their halves, so a strange follower stays strange. -/
theorem strange_at (D : Duo r α c e b b' l l') (hg : Inner w.1.n (plc r α c t g).1) (S : Strange (plc r α c t) w.1.col g β P) (t' : ℕ) : Strange (plc r α c t') w.1.col g β P := by
  obtain ⟨hP, og, ne⟩ := S
  refine ⟨?_, by rw [D.column t' hg]; exact og, ne⟩
  rcases D.third hP with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h, h']; exact D.lead t'
  · rw [h, h']; exact D.lead' t'

/-- **The state with two marks `p`, `q` of different colours, `q` in the half of `l`, `p` there too or `p = j`, and one strange follower `g` under its row**, with its target.  `l` is not strictly inside; `l'` is up at `φ`, or not strictly inside either.  This is `SevenLastHomeInStalled.Lost` with `Strange` in place of `Bar`. -/
structure Alien (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j g p q : Fin w.1.n) (β : ℝ) (P : Fin w.1.n) (X φ : ℝ) (t : ℕ) : Prop where
  flat : Flat r α c b b' l l' j X t
  inn : Inner w.1.n (plc r α c t g).1
  odd : Strange (plc r α c t) w.1.col g β P
  aims : (plc r α c t g).2 ≤ rowOf w.1.col X g ∧ (tgt r α c t g).2 < rowOf w.1.col X g
  held : Held r α c b l t
  lead' : Rises r α c b b' l l' p q X φ t ∨ Held r α c b' l' t
  mp : Mark r α c X p t
  mq : Mark r α c X q t
  ne : w.1.col p ≠ w.1.col q
  op : p = j ∨ Own b (plc r α c t p).1
  oq : Own b (plc r α c t q).1

theorem Alien.pair (S : Alien r α c b b' l l' j g p q β P X φ t) : Pair (plc r α c t) w.1.col X p q := ⟨S.mp.inn.foll, S.mq.inn.foll, S.ne, S.mp.place, S.mq.place⟩

theorem Alien.no_home (S : Alien r α c b b' l l' j g p q β P X φ t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h, -⟩
  exact S.pair.apart ((h p S.mp.inn).trans (h q S.mq.inn).symm)

/-- The strange follower is not a mark. -/
theorem Alien.apart (S : Alien r α c b b' l l' j g p q β P X φ t) : p ≠ g ∧ q ≠ g := by
  constructor
  · rintro rfl; linarith [S.aims.2, S.mp.aim.1]
  · rintro rfl; linarith [S.aims.2, S.mq.aim.1]

/-- Each level that fits the view of a robot beside the two marks is at least `X`, while nobody is outside. -/
theorem Alien.top (D : Duo r α c e b b' l l') (S : Alien r α c b b' l l' j g p q β P X φ t) (out : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) (pi : p ≠ i) (qi : q ≠ i)
    {h : Fin w.1.n → Fin w.1.m} {v Ξ : ℝ} (hc : ∀ j, h j ∈ palette w.1.col) (cf : ∀ f, f ≠ i → Foll w.1.n (plc r α c t f).1 → h f = w.1.col f)
    (hS : InService w.1.n (palette w.1.col) (Shown (plc r α c t) h v) Ξ ∨ InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) h v) Ξ) : X ≤ Ξ + v := by
  refine level_top (in_team D out) D.even (D.lead t) S.held.1 S.pair S.oq pi qi hc cf ?_ hS
  rcases S.lead' with R | H'
  · exact .inr ⟨b', l', D.lead' t, by linarith [R.up.high.1, R.high]⟩
  · exact .inl (in_home D S.held H' out)

/-- **One event of the state**: the state again, or `l'` has left its base outwards. -/
theorem Alien.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : Alien r α c b b' l l' j g p q β P X φ t) :
    (Alien r α c b b' l l' j g p q β P X φ (t + 1) ∧ ((plc r α c t g).2 < rowOf w.1.col X g → (plc r α c (t + 1) g).2 < rowOf w.1.col X g)) ∨ ∃ Y, Off r α c b b' Y l l' g (t + 1) := by
  have D := O.duo
  have hH := S.no_home
  have M := S.pair
  have C := S.flat
  obtain ⟨pg, qg⟩ := S.apart
  have col : ∀ {k}, Inner w.1.n (plc r α c t k).1 → (plc r α c (t + 1) k).1 = (plc r α c t k).1 := fun hk => D.column (t + 1) hk
  have opn : p = j ∨ Own b (plc r α c (t + 1) p).1 := by rw [col S.mp.inn]; exact S.op
  have oqn : Own b (plc r α c (t + 1) q).1 := by rw [col S.mq.inn]; exact S.oq
  -- a mark that looks
  have look : ∀ p q, Mark r α c X p t → Pair (plc r α c t) w.1.col X p q → (¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → (plc r α c t l').1 ≠ b' → r.Looks t p → Band w.1.col X p (tgt r α c (t + 1) p).2) →
      Mark r α c X p (t + 1) := fun p q m M ins => mark_next D m fun hl => by
    by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
    · obtain ⟨β, P, hP, h⟩ := out
      rw [SevenLastInsideOld.out_still O ht m.inn (D.look hl).2.2 hP h]; exact m.place
    by_cases h' : (plc r α c t l').1 = b'
    · have tm := in_team D out
      have home : ∀ β P, Leads (plc r α c t) β P → (plc r α c t P).1 = β := fun β P hP => by
        rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm (not_lt.1 fun h => out ⟨_, _, hP, h⟩) S.held.1), h']
      exact mark_look tm D.even n8 (O.no_wait ht) hH home M m.firm (fun k hk => (C.ceil k (inner_of tm hk)).1) (fun a Y V => C.level D tm n8 V) (D.look hl).2.2
    · exact ins out h' hl
  -- the strange follower
  have lost : (∀ i, Inner w.1.n (plc r α c t i).1 → r.Looks t i → SevenLastHomeInStalled.Sees r α c X e i t) →
      ((plc r α c (t + 1) g).2 ≤ rowOf w.1.col X g ∧ (tgt r α c (t + 1) g).2 < rowOf w.1.col X g) ∧
        ((plc r α c t g).2 < rowOf w.1.col X g → (plc r α c (t + 1) g).2 < rowOf w.1.col X g) := fun rd => by
    obtain ⟨a1, a2⟩ := S.aims
    rcases D.one t g with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · refine ⟨⟨by rw [e1, SevenOver.part_snd]; exact SevenLastHomeInMarks.Reading.mix g0 g1 a1 a2.le, by rw [e2]; exact a2⟩, fun h => ?_⟩
      rw [e1, SevenOver.part_snd]; exact SevenLastManyEight.mix_lt g0 g1 h a2
    have lk : (plc r α c t g).2 < rowOf w.1.col X g := by rw [← e0]; exact a2
    refine ⟨⟨by rw [e1]; exact a1, ?_⟩, fun h => by rw [e1]; exact h⟩
    rcases rd g S.inn hl with h | ⟨home, tm, lo⟩
    · exact h.trans_lt lk
    rcases SevenLastBadInside.gate tm (O.no_wait ht) hH S.inn.foll (D.look hl).2.2 with h | ⟨h, hc, cf, Ξ, hS⟩
    · rw [h]; exact lk
    have out : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1 := by
      rintro ⟨β, P, hP, h⟩
      rw [home β P hP, SevenOver.offs_self] at h; exact lt_irrefl _ h
    have h1 := S.top D out pg qg hc cf hS
    rcases C.read D n8 S.inn hl (rd g S.inn hl) with h | R
    · exact h.trans_lt lk
    · refine strange_look tm R (fun a Y V => ?_) S.inn.foll S.odd lk
      rw [same_level tm D.even n8 home V hc cf hS fun f hf => by linarith [(C.ceil f (inner_of tm hf)).1]]
      exact h1
  have odd := strange_at D S.inn S.odd (t + 1)
  rcases S.lead' with R | H'
  · -- `l'` is up
    have V : Sight3 r α c (φ + 1 / 3) t := ⟨fun k hk => by linarith [(C.ceil k hk).1, R.high], ⟨g, S.inn, by linarith [S.aims.1, row_deep (w := w) X g, R.high]⟩, ⟨p, q, S.mp.inn, S.mq.inn, S.ne⟩, ⟨b', l', D.lead' t, R.up.high.1, R.up.inn⟩⟩
    obtain ⟨⟨u1, u2⟩, u3, u4⟩ := R.up
    have hφ : φ ≤ (plc r α c t l').2 := by linarith
    have rd : ∀ i, Inner w.1.n (plc r α c t i).1 → r.Looks t i → SevenLastHomeInStalled.Sees r α c X e i t := fun i hi hl =>
      up_reads O n8 ht hH (fun k hk => (C.ceil k hk).1) ⟨b', l', D.lead' t, R.high.trans hφ⟩ hi hl
    have C' := C.next D n8 rd
    obtain ⟨L, L'⟩ := lost rd
    have ins : ∀ p, p = j ∨ Own b (plc r α c t p).1 → Mark r α c X p t → (Own b (plc r α c t p).1 ∨ (Own b' (plc r α c t p).1 ∧ X - deep (plc r α c t) w.1.col b' p ≤ φ ∧ ∃ q, q ≠ p ∧ (Foll w.1.n (plc r α c t q).1 ∧ Own b (plc r α c t q).1) ∧ Band w.1.col X q (plc r α c t q).2)) →
        ¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → (plc r α c t l').1 ≠ b' → r.Looks t p → Band w.1.col X p (tgt r α c (t + 1) p).2 := fun p op m kin out off' hl => by
      have tm := in_team D out
      obtain ⟨f, fj, hf, lf⟩ := C.mate D tm n8
      have fp : f ≠ p := by
        rcases op with rfl | op
        · exact fj
        · rintro rfl; exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hf.1) op hf.2)
      exact look_inside tm D.even (O.no_wait ht) hH (D.lead t) (D.lead' t) S.held.1 hφ R.high off' hf fp lf m.inn.foll m.place kin (D.look hl).2.2
    have mp := look p q S.mp M (ins p S.op S.mp (R.op.imp id fun ⟨h1, h2⟩ => ⟨h1, h2, q, fun h => S.ne (by rw [h]), ⟨S.mq.inn.foll, S.oq⟩, S.mq.place⟩))
    have mq := look q p S.mq M.symm (ins q (.inr S.oq) S.mq (.inl S.oq))
    have held := S.held.next O.symm ht V
    have rim := V.rim D.symm R.rim
    rcases R.up.next O ht V with h | ⟨a1, a2, a3⟩ | ⟨-, -, h⟩
    · refine .inl ⟨⟨C', D.inner _ S.inn, odd, L, held, .inl ⟨h, R.high, rim, oqn, ?_⟩, mp, mq, S.ne, opn, oqn⟩, L'⟩
      rw [col S.mp.inn, deep_at D S.mp.inn]; exact R.op
    · have := row_deep (w := w) X g
      have := R.high
      exact .inr ⟨_, a1, rim, D.inner _ S.inn, ⟨by linarith [L.1], by linarith [L.2]⟩, .inl ⟨rfl, a3⟩⟩
    · exact .inl ⟨⟨C', D.inner _ S.inn, odd, L, held, .inr h, mp, mq, S.ne, opn, oqn⟩, L'⟩
  · -- both leaders are home or outside
    have rd : ∀ i, Inner w.1.n (plc r α c t i).1 → r.Looks t i → SevenLastHomeInStalled.Sees r α c X e i t := fun i hi hl => by
      by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
      · obtain ⟨β, P, hP, h⟩ := out
        exact .inl (by rw [SevenLastInsideOld.out_still O ht hi (D.look hl).2.2 hP h])
      · refine .inr ⟨in_home D S.held H' out, in_team D out, fun a Y V => ?_⟩
        have near : ∀ k, k ≠ i → Foll w.1.n (plc r α c t k).1 → rowOf w.1.col X k ≤ (plc r α c t k).2 → X - 1 / 3 ≤ Y := fun k ki hk h => by
          have := (abs_le.1 (V.others k ki hk).1).2
          unfold gap rowOf row at this
          unfold rowOf row at h
          linarith
        by_cases h : p = i
        · exact near q (fun h' => M.ne (by rw [h, h'])) M.fq M.bq.1
        · exact near p h M.fp M.bp.1
    obtain ⟨L, L'⟩ := lost rd
    have no : ∀ p, ¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → (plc r α c t l').1 ≠ b' → r.Looks t p → Band w.1.col X p (tgt r α c (t + 1) p).2 := fun p out h =>
      absurd (in_home D S.held H' out b' l' (D.lead' t)) h
    have good : ∀ {β P}, Leads (plc r α c t) β P → Snd w.1.col (plc r α c t) P → r.Looks t P → (tgt r α c (t + 1) P).1 = β := fun {β P} hP hS hl => by
      have out : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1 := by
        rintro ⟨β', P', hP', h⟩
        exact SevenMixed.out_not_snd hP' h (SevenRowGroups.ne_zero D.n5 D.even hP'.1) P hS
      have tm := in_team D out
      exact lead_stays tm D.even (O.no_wait ht) (in_home D S.held H' out) M (fun k hk => (C.ceil k (inner_of tm hk)).1) hP (D.look hl).2.2 hS
    exact .inl ⟨⟨C.next D n8 rd, D.inner _ S.inn, odd, L, held_next D.symm hH S.held (good (D.lead t)), .inr (held_next D hH H' (good (D.lead' t))), look p q S.mp M (no p), look q p S.mq M.symm (no q), S.ne, opn, oqn⟩, L'⟩

/-- **`g` under its row: the leader `o` of the other half has no good view, and each follower beside the marks and `g` stays where it is when it looks.** -/
theorem Alien.still (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : Alien r α c b b' l l' j g p q β P X φ t) (L : (plc r α c t g).2 < rowOf w.1.col X g) :
    (∀ o, (o = l ∨ o = l') → P ≠ o → ¬ Snd w.1.col (plc r α c t) o) ∧ ∀ f, Inner w.1.n (plc r α c t f).1 → f ≠ p → f ≠ q → f ≠ g → r.Looks t f → tgt r α c (t + 1) f = plc r α c t f := by
  have D := O.duo
  by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
  · obtain ⟨β, P, hP, h⟩ := out
    exact ⟨fun o _ _ => SevenMixed.out_not_snd hP h (SevenRowGroups.ne_zero D.n5 D.even hP.1) o, fun f hf _ _ _ hl => SevenLastInsideOld.out_still O ht hf (D.look hl).2.2 hP h⟩
  have tm := in_team D out
  constructor
  · rintro o ho Po ⟨a, ha, -, Ξ, h1⟩
    have nl : ∀ {f}, Inner w.1.n (plc r α c t f).1 → f ≠ o := fun hf h => by
      rcases ho with ho | ho
      · exact tm.not_foll (D.lead t) (ho ▸ h ▸ hf.foll)
      · exact tm.not_foll (D.lead' t) (ho ▸ h ▸ hf.foll)
    have e1 : Shown (plc r α c t) (fun j => if j = o then a else w.1.col j) 0 = Finset.univ.image fun j => (plc r α c t j, if j = o then a else w.1.col j) := by
      unfold Shown; simp only [sub_zero]
    rw [← e1] at h1
    have cf : ∀ f, f ≠ o → (if f = o then a else w.1.col f) = w.1.col f := fun f hf => ite_eq_right hf
    have h2 := S.top D out (nl S.mp.inn) (nl S.mq.inn) (fun j => by show (if j = o then a else w.1.col j) ∈ _; split_ifs; exacts [ha, mem_palette _ j]) (fun f hf _ => cf f hf) h1
    exact strange_shut tm h2 S.inn.foll (cf g (nl S.inn)) (cf P Po) S.odd L h1
  · intro f hf fp fq fg hl
    rcases SevenLastBadInside.gate tm (O.no_wait ht) S.no_home hf.foll (D.look hl).2.2 with h | ⟨h, hc, cf, Ξ, hS⟩
    · exact h
    have h1 := S.top D out fp.symm fq.symm hc cf hS
    have cg := cf g fg.symm S.inn.foll
    have hI := hS.resolve_left (under_service h1 S.inn.foll cg L)
    have home : ∀ β P, Leads (plc r α c t) β P → (plc r α c t P).1 = β := fun β P hP => final_home h1 S.inn.foll cg L hP hI
    rcases SevenLastDown.look_why tm D.even hf.foll (D.look hl).2.2 home with h | ⟨a, Y, V, -⟩
    · exact h
    · refine (strange_views tm V ?_ fg.symm S.inn.foll S.odd L).elim
      rw [same_level tm D.even n8 home V hc cf hS fun k hk => by linarith [(S.flat.ceil k (inner_of tm hk)).1]]
      exact h1

end event

/-! ## 3. The run -/

section time

open SevenOver (HomeX)
open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastBadInside (Shown)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInPerch (Early InPerchMany)
open SevenLastManyEightRest (Off restEpochs)
open SevenLastHomeInPerchThree (Up Shallow row_deep)
open SevenLastHomeInFallen (Pair)
open SevenLastHomeInMarks (deep aim_floor)
open SevenLastHomeInAllOld (PerchShallow HomePerchShallow perch_ends over_or_homePerchShallow)
open SevenLastHomeInStalled (Cover Close Stuck PerchStuck HomePerchStuck Flat level_top perch_places lost_ends)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' j f g g' k p q P : Fin w.1.n} {s t T N J : ℕ}

/-- **The state with two marks and one strange follower under its row does not last**: `1 + restEpochs J N` epochs, and the start is over. -/
theorem Alien.ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (tm : Team (plc r α c t) w.1.col e) (S : Alien r α c b b' l l' j g p q β P X φ t) (hE : r.EpochsBetween (1 + restEpochs J N) t T) : False := by
  have D := O.duo
  have ll : l ≠ l' := fun h => D.ne (tm.lead_base (D.lead t) (h ▸ D.lead' t))
  -- a follower beside the marks and `g`
  obtain ⟨f, fp, fq, fg, hf⟩ := SevenHaltSix.foll_ne tm (by omega) D.even p q g
  have hf : Inner w.1.n (plc r α c t f).1 := inner_of tm hf
  have hE : r.EpochsBetween (1 + (1 + (J + (N + 2 + 1) + 1))) t T := epochs_fewer hE (by unfold restEpochs SevenLastAloneAfter.darkEpochs; omega)
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨z, ⟨z', E', hz⟩, hE⟩ := epochs_add 1 hE
  have hz : z' ≤ z := hz
  have hzT := epochs_le hE
  obtain ⟨vg, g1, g2, -, g4, -⟩ := SevenLooseCut.next_look D E g
  obtain ⟨vf, f1, f2, -, f4, f5⟩ := SevenLooseCut.next_look D E' f
  have main : ∀ τ, t ≤ τ → τ ≤ T → (Alien r α c b b' l l' j g p q β P X φ τ ∧ (vg ≤ τ → (plc r α c τ g).2 < rowOf w.1.col X g)) ∨ ∃ Y, Off r α c b b' Y l l' g τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      refine fun _ => .inl ⟨S, fun h => ?_⟩
      obtain rfl := le_antisymm h g1
      rw [g4]; exact S.aims.2
    | succ τ hτ ih =>
      intro hT
      rcases ih (by omega) with ⟨S', l1⟩ | ⟨Y, F⟩
      · refine (S'.next O n8 (by omega)).imp (fun ⟨S₁, l2⟩ => ⟨S₁, fun h => ?_⟩) id
        rcases h.lt_or_eq with h | h
        · exact l2 (l1 (by omega))
        · rw [← h, g4]; exact S.aims.2
      · exact .inr ⟨Y, F.next O (by omega)⟩
  have dark : ∀ τ, vf ≤ τ → τ ≤ T → (¬ ∃ H, HomeX (plc r α c τ) H) ∧ (∀ o, (o = l ∨ o = l') → P ≠ o → ¬ Snd w.1.col (plc r α c τ) o) ∧ (r.Looks τ f → tgt r α c (τ + 1) f = plc r α c τ f) := fun τ h1 h2 => by
    rcases main τ (by omega) h2 with ⟨S', l1⟩ | ⟨Y, F⟩
    · obtain ⟨a1, a2⟩ := S'.still O n8 h2 (l1 (by omega))
      exact ⟨S'.no_home, a1, a2 f (D.inner _ hf) fp fq fg⟩
    · exact ⟨F.no_home O h2, fun o _ _ => (F.blind D).not_snd D o, fun hl => ((F.blind D).stay O h2 (F.no_home O h2) (D.inner _ hf)).trans (D.look hl).1⟩
  have rest : ∀ τ, vf ≤ τ → τ ≤ T → plc r α c τ f = tgt r α c u f ∧ tgt r α c τ f = tgt r α c u f := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨f4, f5⟩
    | succ τ hτ ih =>
      intro hT
      obtain ⟨h1, h2⟩ := ih (by omega)
      rcases D.one τ f with ⟨γ, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · exact ⟨by rw [e1, h1, h2]; exact Prod.ext (by rw [SevenOver.part_fst]; ring) (by rw [SevenOver.part_snd]; ring), by rw [e2, h2]⟩
      · exact ⟨by rw [e1, h1], by rw [(dark τ hτ (by omega)).2.2 hl, h1]⟩
  have hy : ∀ τ, vf ≤ τ → τ ≤ T → (plc r α c τ f).2 = (tgt r α c u f).2 ∧ (tgt r α c τ f).2 = (tgt r α c u f).2 := fun τ h1 h2 => by
    obtain ⟨h3, h4⟩ := rest τ h1 h2; rw [h3, h4]; exact ⟨rfl, rfl⟩
  have hE := epochs_earlier (show vf ≤ z by omega) hE
  rcases D.third S.odd.1 with ⟨-, h⟩ | ⟨-, h⟩
  · exact SevenLastHomeAlone.blind_over (g := f) (v := vf) O hH hN hJ (D.inner 0 hf) (fun τ h1 h2 => (dark τ h1 h2).1)
      (fun τ h1 h2 _ => (dark τ h1 h2).2.1 l' (.inr rfl) (by rw [h]; exact ll)) hy hE
  · exact SevenLastHomeAlone.blind_over (g := f) (v := vf) O.symm hH.symm hN hJ (D.inner 0 hf) (fun τ h1 h2 => (dark τ h1 h2).1)
      (fun τ h1 h2 _ => (dark τ h1 h2).2.1 l (.inl rfl) (by rw [h]; exact ll.symm)) hy hE

/-- **`Perch` at the first last step with `Clear` and one strange follower whose target is under its row: the state `Alien` holds at `t`.** -/
theorem alien_of_perch (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (cl : SevenLastHomeInShallow.Clear r α c b j X t)
    (hg : Inner w.1.n (plc r α c t g).1) (S : Strange (plc r α c t) w.1.col g β P) (lg : (tgt r α c t g).2 < rowOf w.1.col X g) :
    ∃ p q φ, Alien r α c b b' l l' j g p q β P X φ t := by
  have D := O.duo
  obtain ⟨p, q, hp, hq, ne, op, oq⟩ := cl
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  obtain ⟨sink, low, j1, j2⟩ := perch_places O n8 hH hN K st first hE h
  have gj : g ≠ j := by rintro rfl; linarith
  have rows : ∀ k, Inner w.1.n (plc r α c t k).1 → k ≠ j → SevenLastHomeInShallow.Sits r α c X k t := fun k hk kj => ⟨low k hk kj, (sink k hk).trans (low k hk kj)⟩
  have ceil : ∀ k, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ X - 1 := fun k hk => by
    have h1 := row_deep (w := w) X k
    by_cases kj : k = j
    · rw [kj] at h1 ⊢; linarith
    · linarith [low k hk kj]
  have jb : ∀ k, Own b (plc r α c t k).1 → k ≠ j := fun k ok hk => by
    rw [hk] at ok; exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 h.mem).1) ok (mem_half.1 h.mem).2)
  have C : Flat r α c b b' l l' j X t := ⟨fun k hk => ⟨ceil k hk, (sink k hk).trans (ceil k hk)⟩, fun k hk ok => .inl (rows k hk (jb k ok)), fun k hk _ kj => .inl (rows k hk kj)⟩
  have o : offs b (plc r α c t l).1 = 0 := by rw [home, offs_base D.b0]
  have o' : offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0']
  have G := SevenLastHomeInside.signs_of tm D.even (D.lead' t).1
  have r1 := rk_pos (mem_palette w.1.col j)
  have r2 := rk_le (palette w.1.col) (w.1.col j)
  have d1 : deep (plc r α c t) w.1.col b' j ≤ 1 / 3 := G.third h.mem r1 r2
  have d0 : 0 < deep (plc r α c t) w.1.col b' j := (G.pos j h.mem _ r1 r2).2.1
  have floor := aim_floor O n8 hH hN K st first hE home' inw h.mem h.last
  rw [h.level] at floor
  have up : Up r α c b' (X - deep (plc r α c t) w.1.col b' j + 1 / 3) l' t := ⟨⟨by rw [h.level]; linarith, by linarith⟩, o'.le, .inl inw.le⟩
  refine ⟨p, q, X - deep (plc r α c t) w.1.col b' j, C, hg, S, ⟨low g hg gj, lg⟩, ⟨o.ge, h.aim⟩, .inl ⟨up, by linarith, fun h => by linarith, oq, ?_⟩, hp, hq, ne, op, oq⟩
  rcases op with rfl | ho
  · exact .inr ⟨(mem_half.1 h.mem).2, le_rfl⟩
  · exact .inl ho

/-- **`Perch` with two marks off the companions and one strange follower whose target is under its row at all: impossible in a run that is not over up to `T`.** -/
theorem strange_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (cl : SevenLastHomeInShallow.Clear r α c b j X t)
    (hg : Inner w.1.n (plc r α c t g).1) (S : Strange (plc r α c t) w.1.col g β P) (lg : (tgt r α c t g).2 < rowOf w.1.col X g) : False := by
  have D := O.duo
  obtain ⟨p, q, φ, A⟩ := alien_of_perch O n8 hH hN K st first hE home home' inw h cl hg S lg
  exact A.ends O n8 hH hN hJ (SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])) hE'

/-- **A state `Alien` with both leaders on their base columns is not over**: no waiting line, no homecoming, and not clean, since no level fits as soon as `g` has arrived. -/
theorem Alien.not_over (D : Duo r α c e b b' l l') (S : Alien r α c b b' l l' j g p q β P X φ t) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') : ¬ Over r α c t := by
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have nl : ∀ {f}, Inner w.1.n (plc r α c t f).1 → f ≠ l' := fun hf h => tm.not_foll (D.lead' t) (h ▸ hf.foll)
  rintro (⟨-, h⟩ | h | ⟨H', h, -⟩)
  · -- `g` at its target, all others at their places
    obtain ⟨x, hx⟩ : ∃ x : Fin w.1.n → ℝ × ℝ, x = fun i => if i = g then tgt r α c t g else plc r α c t i := ⟨_, rfl⟩
    have xg : x g = tgt r α c t g := by rw [hx]; exact ite_eq_left rfl
    have xo : ∀ {i}, i ≠ g → x i = plc r α c t i := fun h => by rw [hx]; exact ite_eq_right h
    have h1 := (h (fun i => if i = g then 1 else 0) fun i => by split_ifs <;> constructor <;> norm_num).2
    have h2 : (Finset.univ.image fun i => (((plc r α c t i).1 + (if i = g then 1 else 0) * ((tgt r α c t i).1 - (plc r α c t i).1),
        (plc r α c t i).2 + (if i = g then 1 else 0) * ((tgt r α c t i).2 - (plc r α c t i).2)), w.1.col i)) = Shown x w.1.col 0 := by
      unfold Shown
      refine Finset.image_congr fun i _ => ?_
      by_cases h : i = g
      · subst h; rw [xg, ite_eq_left rfl]; simp
      · rw [xo h, ite_eq_right h]; simp
    have g1 : (tgt r α c t g).1 = (plc r α c t g).1 := by
      have hc : Settle.Cells (tgt r α c t) e := fun j => ((D.stay t).2 j).2
      rw [Settle.inner_at D.n5 hc (Settle.same_inner D.n5 (D.cells t) hc S.inn), Settle.inner_at D.n5 (D.cells t) S.inn]
    have x1 : ∀ i, (x i).1 = (plc r α c t i).1 := fun i => by
      by_cases h : i = g
      · rw [h, xg, g1]
      · rw [xo h]
    have ld : ∀ {β P}, Leads x β P → Leads (plc r α c t) β P := fun h => ⟨h.1, by have := h.2; rwa [x1] at this⟩
    have tm' : Team x w.1.col e := ⟨tm.n5, fun i => by rw [x1]; exact tm.cell i, tm.two, tm.twice⟩
    obtain ⟨pg, qg⟩ := S.apart
    have M := S.pair
    have M' : Pair x w.1.col X p q := ⟨by rw [xo pg]; exact M.fp, by rw [xo qg]; exact M.fq, M.ne, by rw [xo pg]; exact M.bp, by rw [xo qg]; exact M.bq⟩
    have hl : Leads x b l := ⟨(D.lead t).1, by rw [x1]; exact (D.lead t).2⟩
    have B : Strange x w.1.col g β P := ⟨⟨S.odd.1.1, by rw [x1]; exact S.odd.1.2⟩, by rw [x1]; exact S.odd.2.1, S.odd.2.2⟩
    obtain ⟨Ξ, h3⟩ := h1
    have h3 : InService w.1.n (palette w.1.col) (Shown x w.1.col 0) Ξ ∨ InFinal w.1.n (palette w.1.col) (Shown x w.1.col 0) Ξ := by rw [← h2]; exact h3
    have h4 := level_top tm' D.even hl (by rw [x1]; exact S.held.1) M' (by rw [x1]; exact S.oq) (nl S.mp.inn) (nl S.mq.inn) (fun j => mem_palette _ j) (fun _ _ _ => rfl)
      (.inl fun β P hP => by
        rw [x1]
        rcases D.third (ld hP) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [home, home']) h3
    exact strange_shut tm' h4 (by rw [x1]; exact S.inn.foll) rfl rfl B (by rw [xg]; exact S.aims.2) h3
  · have h1 := (h b' l' (D.lead' t)).1.1
    have h1 : offs b' (plc r α c t l').1 = 2 / 5 := h1
    rw [home', offs_base D.b0'] at h1; norm_num at h1
  · exact S.no_home (SevenMixed.home_x.1 ⟨H', h⟩)

/-! ## 4. What is left -/

/-- **What is left of `Close`**: `Close`, and a target under its row belongs only to a follower with the colour of the leader of its own half. -/
def Snug (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (t : ℕ) : Prop :=
  Close r α c X t ∧ ∀ g β P, Inner w.1.n (plc r α c t g).1 → Strange (plc r α c t) w.1.col g β P → rowOf w.1.col X g ≤ (tgt r α c t g).2

/-- **What is left of `Stuck`, a condition on the state at `t`**: there are no two marks off the companions of `j`; or `Snug`. -/
def Caught (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop := ¬ SevenLastHomeInShallow.Clear r α c b j X t ∨ Snug r α c X t

theorem Caught.stuck (h : Caught r α c b j X t) : Stuck r α c b j X t := h.imp id And.left

/-- **`Snug` in words**: a follower whose target is under its row is the true caller of the leader of its own half, at most `1/4` under its row. -/
theorem Snug.caller (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (S : Snug r α c X t) (hg : Inner w.1.n (plc r α c t g).1) (lg : (tgt r α c t g).2 < rowOf w.1.col X g) :
    ∃ β P, Leads (plc r α c t) β P ∧ Own β (plc r α c t g).1 ∧ Caller w.1.col (plc r α c t) β P g ∧ rowOf w.1.col X g - 1 / 4 ≤ (tgt r α c t g).2 := by
  obtain ⟨β, P, hP, og⟩ : ∃ β P, Leads (plc r α c t) β P ∧ Own β (plc r α c t g).1 := by
    rcases SevenLastCaseOne.half_own D (plc r α c t g).1 with h | h
    exacts [⟨b, l, D.lead t, h⟩, ⟨b', l', D.lead' t, h⟩]
  have hc : w.1.col P = w.1.col g := by_contra fun ne => absurd (S.2 g β P hg ⟨hP, og, ne⟩) (not_le.2 lg)
  refine ⟨β, P, hP, og, ⟨hg.foll, hc.symm, fun k hk kc => not_lt.1 fun near => ?_⟩, (S.1 g hg).1⟩
  refine absurd ((S.1 g hg).2 k ⟨inner_of tm hk, kc.trans hc, fun β' hb' o' => ?_⟩) (not_le.2 lg)
  obtain rfl := own_unique hP.1 hb' (tm.onCol hg.foll) og o'
  exact near

/-- **Under `Snug` at most one target of each half is under its row.** -/
theorem Snug.one (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (S : Snug r α c X t) (hg : Inner w.1.n (plc r α c t g).1) (hg' : Inner w.1.n (plc r α c t g').1) (hb : Base w.1.n β)
    (og : Own β (plc r α c t g).1) (og' : Own β (plc r α c t g').1) (lg : (tgt r α c t g).2 < rowOf w.1.col X g) (lg' : (tgt r α c t g').2 < rowOf w.1.col X g') : g = g' := by
  obtain ⟨β₁, P₁, h1, o1, ⟨-, c1, n1⟩, -⟩ := S.caller D tm hg lg
  obtain ⟨β₂, P₂, h2, o2, ⟨-, c2, n2⟩, -⟩ := S.caller D tm hg' lg'
  obtain rfl := own_unique hb h1.1 (tm.onCol hg.foll) og o1
  obtain rfl := own_unique hb h2.1 (tm.onCol hg'.foll) og' o2
  obtain rfl := tm.lead_one h1 h2
  exact SevenHaltSix.only_one tm D.even hb hg.foll hg'.foll (n1 g' hg'.foll c2) (n2 g hg.foll c1)

/-- **`l` has the colour of `j`: under `Snug` the whole half of `l` is on its rows**, with its targets. -/
theorem snug_rest (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : Perch r α c b b' l l' j X t) (S : Snug r α c X t) (same : w.1.col l = w.1.col j) (hk : k ∈ halfOf (plc r α c t) b) :
    (plc r α c t k).2 = rowOf w.1.col X k ∧ (tgt r α c t k).2 = rowOf w.1.col X k := by
  have D := O.duo
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  obtain ⟨fk, ok⟩ := mem_half.1 hk
  have ik := inner_of tm fk
  obtain ⟨sink, -, -, -⟩ := perch_places O n8 hH hN K st first hE h
  obtain ⟨h1, h2⟩ := h.rows k hk
  have h1 : (plc r α c t k).2 - rowOf w.1.col X k = 0 := h1
  have h3 := S.2 k b l ik ⟨D.lead t, ok, fun hc => h2 (hc.symm.trans same)⟩
  have h4 := sink k ik
  constructor <;> linarith

/-- **`Perch` ends unless it is `Caught`**: else it is impossible in a run that is not over up to `T`. -/
theorem caught_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (no : ¬ Caught r α c b j X t) : False := by
  obtain ⟨n1, n2⟩ := not_or.1 no
  have cl := not_not.1 n1
  by_cases near : Close r α c X t
  · refine n2 ⟨near, fun g β P hg S => not_lt.1 fun lg => ?_⟩
    exact strange_ends O n8 hH hN hJ K st first hE hE' home home' inw h cl hg S lg
  · exact lost_ends O n8 hH hN hJ K st first hE hE' home home' inw h fun st' => st'.elim (fun h => h cl) near

/-- **What is left of `Perch`, a condition on the state at `t` only**: some companion of `j` is shallow, and `Caught`. -/
def PerchCaught (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop := Shallow r α c b' j X t ∧ Caught r α c b j X t

/-- It is part of the residual of 7935. -/
theorem PerchCaught.shallow (D : Duo r α c e b b' l l') (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : PerchCaught r α c b b' j X t) : PerchShallow r α c b b' l j X t :=
  ⟨h.1, h.2.stuck.stalled D home home'⟩

/-- It is part of the residual of 7936. -/
theorem PerchCaught.stuck (h : PerchCaught r α c b b' j X t) : PerchStuck r α c b b' l l' j X t T := ⟨.inl h.1, fun _ => h.2.stuck⟩

/-- **`Perch` at a first last step: over in time or `PerchCaught`**, every even `n ≥ 8`, any number of colours. -/
theorem over_or_perchCaught (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) :
    (∃ v ≤ T, Over r α c v) ∨ PerchCaught r α c b b' j X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  exact .inr ⟨(perch_ends O n8 hH hN hJ K st first hE hE' home home' inw h).1, by_contra fun no => caught_ends O n8 hH hN hJ K st first hE hE' home home' inw h no⟩

/-- **What is left with the target of `l'` strictly inside**: a foreign colour is read; or none is read, `n = 8`, there are three colours or more, and the state is `Perch` with `PerchCaught`. -/
structure InPerchCaught (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InPerchMany r α c b b' l l' X t
  why : Foreign r α c X t ∨ (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ 3 ≤ (palette w.1.col).card ∧ Early r α c b b' t ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchCaught r α c b b' j X t)

/-- **The residual of this file**, for the leader `l'` whose target is off its base column; a condition on the state at `t`. -/
def HomePerchCaught (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InPerchCaught r α c b b' l l' X t)

/-- It is part of `HomePerchShallow`. -/
theorem HomePerchCaught.shallow (D : Duo r α c e b b' l l') (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : HomePerchCaught r α c b b' l l' t) : HomePerchShallow r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, h5, h6⟩⟩⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr ⟨h, .inl h1⟩⟩, ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, h5, h6.shallow D home home'⟩⟩⟩]

/-- It is part of `HomePerchStuck`. -/
theorem HomePerchCaught.stuck (h : HomePerchCaught r α c b b' l l' t) : HomePerchStuck r α c b b' l l' t T := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, h5, h6⟩⟩⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr ⟨h, .inl h1⟩⟩, ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, h5, h6.stuck⟩⟩⟩]

/-- `HomePerchShallow` at the first last step: over in time or `HomePerchCaught`. -/
theorem over_or_caught (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : HomePerchShallow r α c b b' l l' t) : (∃ v ≤ T, Over r α c v) ∨ HomePerchCaught r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, hP, -⟩⟩⟩ := h
  · exact .inr ⟨X, R, .inl h⟩
  · exact .inr ⟨X, R, .inr ⟨h, .inl h1⟩⟩
  · exact (over_or_perchCaught D n8 hF hH hN hJ K st first hE hE' home home' h.old.old.old.old.old.old.old.old.old.inw hP).imp id fun h5 => ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, hP, h5⟩⟩⟩

/-- **Case B with both leaders home, the residuals of 7935 and 7936 joined and reduced to `PerchCaught`**, with the shared bounds. -/
theorem over_or_homePerchCaught (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchCaught r α c b b' l l' t ∨ HomePerchCaught r α c b' b l' l t := by
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have E2 : r.EpochsBetween (1 + restEpochs J N) t T :=
    epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs SevenLastHomeFar.outEpochs restEpochs; omega)
  rcases over_or_homePerchShallow D n8 hF hH hN hJ K st first St home home' off hE with h | h | h
  · exact .inl h
  · exact (over_or_caught D n8 hF hH hN hJ K st first E1 E2 home home' h).imp id .inl
  · exact (over_or_caught D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first E1 E2 home' home h).imp id .inr

end time

end SevenLastHomeInPerchClose

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
