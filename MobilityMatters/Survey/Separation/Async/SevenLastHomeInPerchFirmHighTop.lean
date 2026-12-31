module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInPerchFirmHigh

@[expose] public section


/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: `Perch` is over in time if `l` has another colour than `j`, is under `X`, and some follower has the colour of `l'`

Hub task 8125, after 8109 (`SevenLastHomeInPerchFirmHigh.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: of the first of the three open cases of `PerchFirmHighTop` most of the part with `l` under `X`, and more conditions on the state in the rest of the first case and in the second.  None of the three cases is closed in full, and `Perch` is **not** removed.

**The state.**  `Perch` (`SevenLastHomeInTop.Perch`) at the first last step `t` after a rest: both leaders are on their base columns, `l'` at the height `X` that is read, with a target strictly inside; `j` is the farthest follower of the half of `l'`, `0` to `1/4` above its row, and `l'` cannot call it down (`PerchFirm`).  *Row* means the row under `X`; a later colour means a lower row.
`Early`: no follower of the half of `l'` has the last colour, and some follower of the half of `l` has not the last colour either.
`PerchFirmHighTop` (8109): (1) `l` has another colour than `j` (then `l` looks at `t`); or `l` has the colour of `j`, it is above the row of `j` with its target not under it, and (2) `l` is at `X`, or (3) `l'` has the colour of `j` too.

## Results, every even `n ≥ 8`, any number of colours, every scheduler

* **`perchFirmHighTop_under_ends`**: `Perch` with `PerchFirm`, `l` has another colour than `j` and is not at `X`, and some follower has the colour of `l'`: the start is over within `calmEpochs J N` epochs.
* **`perchFirmHighTop_called`**: if `l` has another colour than `j`, is at `X` and makes a last step at `t`, then `j` is exactly `1/4` above its row, and `l` gets a target under `X`, not under the row of `j`.
* **`perchFirmHighTop_rests`**: if `l` has the colour of `j` and is at `X` (with `Early`), its target is its place.
* **`PerchFirmHighTopRest`**, `HomePerchFirmHighTopRest`: what is left, a condition on the state at `t` (see *Not covered here*).  It is part of the old residual (`PerchFirmHighTopRest.above`, `HomePerchFirmHighTopRest.above`), and what is taken out is over in time or impossible.
* **`over_or_homePerchFirmHighTopRest`** puts it into the residual of case B, with the `crestEpochs + (blindEpochs + calmEpochs)` epochs of 8109.

## Why

* **Only `l` can have a good view.**  With `l` on its base column under `X` no service is seen (`SevenLastHomeInPerchFirmHigh.perchFirmHigh_unserved`), so a good view of a leader is a final phase for the level `X` (`perchFirmHighTop_final`).
  In a final phase a follower off its row calls a leader of its own colour.  `j` is above its row, so by its side it calls `l`; but `l` has another colour.  Every robot except `l` reads the colour of `l`, so `l'` is blind (`perchFirmHighTop_blind`) and no follower moves (`perchFirmHighTop_shut`).  `l` does not know its own colour, so it may take that of `j` for its own.
* **`l` does not come back to `X`** (`perchFirmHighTop_lead`): a good look takes it up only if no follower has the colour of some leader, and a blind look does not take a leader up.
* So the state `PerchFirmHighTopStill` is kept by every event (`PerchFirmHighTopStill.next`), `l'` is blind all the time, and `SevenLastHomeAlone.blind_over` gives the end (`PerchFirmHighTopStill.ends`).
* **`l` at `X`**: no service fits, since `j` is above its row (`SevenLastHomeInTop.perch_no_service`), so the last step is made in a final phase for `X`, where `l` leaves `X` only for a follower exactly `1/4` off its row on the calling side; that is `j`.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Bounds'* are `hH : Low` (at the start no leader is more than `H` over a robot) and `hN` (a lower bound for `N`); *Bounds* are also `hJ` (a lower bound for `J`).
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Inside* is `inw` (the target of `l'` is strictly inside).  *Hue* is `hue` (`l` has another colour than `j`).  *Last* is `St : LastStep` at `t`.  *State* is `S : PerchFirmHighTopStill` at `t`.

For places `x`: *Team* is `tm`, *Even* is `ho` (`n` is even).  *Leaders* are `hl`, `hl'` (`l` leads `b`, `l'` leads `b'`), *Only* is `third` (there is no other leader).  *Under* is `hx`, `lo` (`l` is on its base column, under `X`), *High* is `high` (`l'` is at `X - 1/3` or higher).
*Two* are `ne`, `hq`, `hq'`, `q0`, `q0'` (two followers of the half of `l` on their rows).  *Above* is `hj`, `j0` (`j` is a follower, in the half of `l'` where Hue is assumed, above its row).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homePerchFirmHighTopRest`** | Duo, `8 ≤ n`, `hF : IsFrame`, Bounds, Rooted, Last, Home, `off` (the target of a leader is off its base column), `hE` with `crestEpochs + (blindEpochs + calmEpochs)` | PROVED: over in time, or `HomePerchFirmHighTopRest` for one of the two leaders |
| `over_or_firmHighTopRest` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, Last, `hE` with `calmEpochs`, Home, `h : HomePerchFirmHighTop` | PROVED: over in time, or `HomePerchFirmHighTopRest` |
| `over_or_perchFirmHighTopRest` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, Last, `hE` with `calmEpochs`, Home, Inside, `h : Perch`, `E : Early`, `P : PerchFirmHighTop` | PROVED: over in time, or `PerchFirmHighTopRest` |
| `HomePerchFirmHighTopRest.above`, `PerchFirmHighTopRest.above` | `h` (the state) | PROVED: `HomePerchFirmHighTop`, `PerchFirmHighTop` |
| **`perchFirmHighTop_called`** | Open, `8 ≤ n`, `ht : t ≤ T`, Home, Last, `h : Perch`, Hue, `top` (`l` is at `X`) | PROVED, one look: `j` is exactly `1/4` above its row; the new target of `l` is under `X`, not under the row of `j` |
| **`perchFirmHighTop_rests`** | Open, `8 ≤ n`, Bounds', Rooted, `hE` with `calmEpochs`, Home, Inside, `h : Perch`, `P : PerchFirm`, `E : Early`, `hue` (here: `l` has the colour of `j`), `top` (`l` is at `X`) | PROVED, the state at `t`: the target of `l` is its place |
| **`perchFirmHighTop_under_ends`** | Open, `8 ≤ n`, Bounds, Rooted, `hE` with `calmEpochs`, Home, Inside, `h : Perch`, `P : PerchFirm`, Hue, `lo` (`l` is not at `X`), `call` (some follower has the colour of `l'`) | PROVED: impossible, so the start is over by `T` |
| `perchFirmHighTop_core` | Open, `8 ≤ n`, Bounds', Rooted, `hE` with `outEpochs`, Home, Inside, `h : Perch`, `P : PerchFirm`, Hue, `hk`, `hz` (`k` is in the half of `l`, its target not under its row) | PROVED, the state at `t`: `NearCore` |
| **`PerchFirmHighTopStill.ends`** | Open, `8 ≤ n`, Bounds, State, `hE` with `blindEpochs + tailEpochs` | PROVED: impossible, so the start is over by `T` |
| **`PerchFirmHighTopStill.next`** | Open, `8 ≤ n`, Bounds', State, `hE` with `tailEpochs` from `t + 1` | PROVED, one event: the state again |
| `PerchFirmHighTopStill.blind` | State, Duo | PROVED: `l'` is blind |
| `PerchFirmHighTopStill.out` | State, Duo | PROVED: no leader is outside |
| `perchFirmHighTop_hues` | Duo, `tm` (`Team` at `t`), `call` | PROVED: some follower has the colour of `l`, and one that of `l'` |
| `perchFirmHighTop_shut` | Team, Even, `hW`, `hH` (no complete break, no homecoming), Leaders, Only, Under, High, Two, Hue, Above, `j1` (by at most `1/4`), `hi` (`i` is a follower), `lvl` (it can read no other level than `X`), `hT : Turn` for `i` | PROVED, one look: `i` does not move |
| `perchFirmHighTop_lead` | Team, Even, `hW`, Leaders, Only, Under, High, Two, Above, `call` (every leader has the colour of some follower), `hT : Turn` and `hS : Snd` for `l` | PROVED, one look: `l` does not aim higher |
| `perchFirmHighTop_blind` | Team, Even, Leaders, `nb : b ≠ b'`, Only, Under, High, Two, Hue, Above | PROVED, one view: `l'` is blind |
| `perchFirmHighTop_final` | Team, Even, Leaders, Only, Under, High, Two, `hp` (`p` is a leader), `hS : Snd` for `p` | PROVED, one view: a final phase for `X` |
| `PerchFirmHighTopStill`, `PerchFirmHighTopRest`, `InPerchFirmHighTopRest`, `HomePerchFirmHighTopRest` | | DEFINED |

No computation and no simulation was made for this file (0 CPU-minutes); all statements are Lean proofs.

## Not covered here

* **`PerchFirmHighTopRest`**: not shown to end, nor to be impossible, and no run that is never over is given.  Its cases are, all open:
  * (1a) *`l` has another colour than `j` and looks at `t`, it is at `X`, and `j` is exactly `1/4` above its row*.  The target that `l` gets is known (`perchFirmHighTop_called`), but the run after `t` is not followed: while `l` is still at `X`, a service for `X` may come up again;
  * (1b) *`l` has another colour than `j` and looks at `t`, it is under `X`, it has the colour of `l'`, and no follower has this colour*.  Here a good look may take `l` up to `X`;
  * (2) *`l` has the colour of `j` and rests at `X`*.  A service for the level `X` is not excluded;
  * (3) *both leaders have the colour of `j`, `l` is strictly between this row and `X`, its target is not under the row, and `j` is exactly `1/4` above its row*: unchanged from 8109, nothing is proved about it here.
* In `HomePerchFirmHighTopRest` the state (1a) to (3) comes with `n = 8`, three colours or more and `Early`; the other cases there are **a foreign colour is read** (`Foreign`) and **the target of `l'` outside** (`OutRest`), kept as they are.
* **Whether an admitted run reaches `PerchFirmHighTopRest`, or the states that are taken out here**: not treated.  It is not proved that a state taken out here is not over at `t`, and strictness of the inclusion in `HomePerchFirmHighTop` has no witness in Lean.
* **A leader off its base column at `t`** (with `Drift`); case C; **`n = 6`**; odd teams; case A2.1.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so does the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, p. 184 (every colour is on at least two robots), pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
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

namespace SevenLastHomeInPerchFirmHighTop

/-! ## 1. One state: `l`, of another colour than `j`, on its base column under `X`, and `j` above its row -/

section state

open SevenMixed (Turn Snd)
open SevenOver (HomeX WaitX)
open SevenSeenInside (seenBy)
open SevenLastFalls (Views)
open SevenLastHomeInNearCalm (calm_seen)
open SevenLastHomeInPerchFirmHigh (perchFirmHigh_unserved perchFirmHigh_level perchFirmHigh_shut)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {a : Fin m} {i j l l' q q' : Fin n} {b b' X ρ : ℝ} {z : ℝ × ℝ}

/-- **A good view of a leader is a final phase for the level `X`**, if `l` is on its base column under `X` and two followers of its half are on their rows. -/
theorem perchFirmHighTop_final {p : Fin n} {β : ℝ} (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (hl' : Leads x b' l') (third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l'))
    (hx : (x l).1 = b) (lo : (x l).2 < X) (high : X - 1 / 3 ≤ (x l').2) (ne : q ≠ q') (hq : Foll n (x q).1 ∧ Own b (x q).1) (hq' : Foll n (x q').1 ∧ Own b (x q').1)
    (q0 : gap col x X q = 0) (q0' : gap col x X q' = 0) (hp : Leads x β p) (hS : Snd col x p) : ∃ a ∈ palette col, InFinal n (palette col) (seenBy col x p a) X := by
  obtain ⟨a, ha, -, Ξ, hI⟩ := hS
  have hI : InService n (palette col) (seenBy col x p a) Ξ ∨ InFinal n (palette col) (seenBy col x p a) Ξ := hI
  have nl : ∀ {f}, Foll n (x f).1 → f ≠ p := fun hf h => tm.not_foll hp (h ▸ hf)
  rcases hI with hI | hI
  · exfalso
    rw [calm_seen] at hI
    refine perchFirmHigh_unserved tm ho hl hl' hx lo high hq q0 (ite_eq_right (nl hq.1)) (fun i => ?_) hI
    by_cases h : i = p
    · simp only [h, ite_true]; exact ha
    · simp only [h, ite_false]; exact mem_palette col i
  · have hI' := hI
    rw [calm_seen] at hI'
    have lv := perchFirmHigh_level tm ho hl third (fun f hf => ite_eq_right (nl hf)) hI' ne hq hq' q0 q0'
    rw [add_zero] at lv
    subst lv
    exact ⟨a, ha, hI⟩

/-- **`l'` is blind**, wherever it is: it sees that `j`, above its row, calls a leader of another colour. -/
theorem perchFirmHighTop_blind (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (hl' : Leads x b' l') (nb : b ≠ b') (third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l'))
    (hx : (x l).1 = b) (lo : (x l).2 < X) (high : X - 1 / 3 ≤ (x l').2) (ne : q ≠ q') (hq : Foll n (x q).1 ∧ Own b (x q).1) (hq' : Foll n (x q').1 ∧ Own b (x q').1)
    (q0 : gap col x X q = 0) (q0' : gap col x X q' = 0) (hue : col l ≠ col j) (hj : Foll n (x j).1 ∧ Own b' (x j).1) (j0 : 0 < gap col x X j) : ¬ Snd col x l' := fun hS => by
  obtain ⟨a, -, hI⟩ := perchFirmHighTop_final tm ho hl hl' third hx lo high ne hq hq' q0 q0' hl' hS
  have nl : ∀ {f}, Foll n (x f).1 → f ≠ l' := fun hf h => tm.not_foll hl' (h ▸ hf)
  rw [calm_seen] at hI
  obtain ⟨-, -, ⟨β, p, hp, hc, -, tw⟩, -⟩ := SevenLastHomeInTop.calls_of (fun f hf => ite_eq_right (nl hf)) hI hj.1 (by rw [add_zero]; exact j0.ne')
  rw [add_zero] at tw
  have ll : l ≠ l' := fun h => nb (tm.lead_base hl (h ▸ hl'))
  rcases third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ite_eq_right ll] at hc
    exact hue hc
  · rcases tw with ⟨h, -⟩ | ⟨-, h⟩
    · linarith
    · exact h hj.2

/-- **A good look of `l`** does not take it up, if some follower has the colour of `l'` and one that of `l`. -/
theorem perchFirmHighTop_lead (tm : Team x col e) (ho : ¬ Odd n) (hW : ¬ ∃ H, WaitX x H) (hl : Leads x b l) (hl' : Leads x b' l') (third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l'))
    (hx : (x l).1 = b) (lo : (x l).2 < X) (high : X - 1 / 3 ≤ (x l').2) (ne : q ≠ q') (hq : Foll n (x q).1 ∧ Own b (x q).1) (hq' : Foll n (x q').1 ∧ Own b (x q').1)
    (q0 : gap col x X q = 0) (q0' : gap col x X q' = 0) (hj : Foll n (x j).1) (j0 : 0 < gap col x X j) (call : ∀ β p, Leads x β p → ∃ f, Foll n (x f).1 ∧ col f = col p) (hT : Turn col x l ρ z) (hS : Snd col x l) :
    z.2 ≤ (x l).2 := by
  obtain ⟨a, ha, hI⟩ := perchFirmHighTop_final tm ho hl hl' third hx lo high ne hq hq' q0 q0' hl hS
  have nl : ∀ f, Foll n (x f).1 → f ≠ l := fun f hf h => tm.not_foll hl (h ▸ hf)
  have on : (x l').1 = b' := by_contra fun h => j0.ne' ((SevenSeenOver.off_ray hI nl hl' h).1 j hj)
  exact (SevenHaltSix.final_look tm ho hl (fun β p hp => by rcases third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption) hT hW ha hI ⟨q, hq.1, q0⟩).2 call

/-- **No follower moves**, if it can read no other level than `X`: with `l'` on its base column it would see that `j` calls a leader of another colour. -/
theorem perchFirmHighTop_shut (tm : Team x col e) (ho : ¬ Odd n) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hl : Leads x b l) (hl' : Leads x b' l') (third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l'))
    (hx : (x l).1 = b) (lo : (x l).2 < X) (high : X - 1 / 3 ≤ (x l').2) (ne : q ≠ q') (hq : Foll n (x q).1 ∧ Own b (x q).1) (hq' : Foll n (x q').1 ∧ Own b (x q').1)
    (q0 : gap col x X q = 0) (q0' : gap col x X q' = 0) (hue : col l ≠ col j) (hj : Foll n (x j).1 ∧ Own b' (x j).1) (j0 : 0 < gap col x X j) (j1 : gap col x X j ≤ 1 / 4)
    (hi : Foll n (x i).1) (lvl : ∀ a Y, Views col x i a Y → Y = X) (hT : Turn col x i ρ z) : z = x i := by
  by_cases on : (x l').1 = b'
  swap
  · exact perchFirmHigh_shut tm ho hW hH hl hl' hx lo high ne hq hq' q0 q0' on hj.1 j0 j1 hi hT
  refine (SevenLastFalls.look_read tm ho hi hT fun β p hp => by rcases third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption).resolve_right ?_
  rintro ⟨a, Y, V, -⟩
  obtain rfl := lvl a Y V
  have key : ∀ β p, Leads x β p → col p = col j → Towards x β j (gap col x Y j) → False := fun β p hp hc tw => by
    rcases third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hue hc
    · rcases tw with ⟨h, -⟩ | ⟨-, h⟩
      · linarith
      · exact h hj.2
  by_cases ij : j = i
  · subst ij
    obtain ⟨o1, o2⟩ := V.own
    have ha : a = col j := by
      obtain ⟨u1, u2⟩ := abs_le.1 o1
      unfold gap rowOf at j0 j1
      unfold row at u1 u2 j0 j1
      have v1 : (rk (palette col) a : ℝ) < rk (palette col) (col j) + 1 := by linarith
      have v2 : (rk (palette col) (col j) : ℝ) < rk (palette col) a + 1 := by linarith
      have v1 : rk (palette col) a < rk (palette col) (col j) + 1 := by exact_mod_cast v1
      have v2 : rk (palette col) (col j) < rk (palette col) a + 1 := by exact_mod_cast v2
      exact rk_eq_of_mem V.mem (mem_palette col j) (by omega)
    subst ha
    obtain ⟨β, p, hp, hc, tw, -⟩ := o2 j0.ne'
    exact key β p hp hc tw
  · obtain ⟨β, p, hp, hc, tw, -⟩ := (V.others j ij hj.1).2 j0.ne'
    exact key β p hp hc tw

end state

/-! ## 2. One event -/

section event

open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenRowGroups (offs_base)
open SevenLastHomeInStalled (in_team)
open SevenLastHomeInPerchNear (NearCore)
open SevenLastHomeInNearCalm (calm_row calm_quiet calm_col tailEpochs)
open SevenLastHomeInPerchFirm (perchFirm_step)
open SevenLastHomeInPerchFirmLeft (perchFirmLeft_inn)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g i j k : Fin w.1.n} {t T N J : ℕ}

/-- **The state that is followed: nothing moves but `l`, and `l` stays under `X`.**  `l` has another colour than `j` and is on its base column, with its target, under `X`; `j` is `0` to `1/4` above its row, strictly above it with its target;
the followers `k` and `g` of the half of `l` rest on their rows; `l'` is up and not outside; some follower has the colour of `l'`. -/
structure PerchFirmHighTopStill (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j k g : Fin w.1.n) (X φ : ℝ) (t : ℕ) : Prop where
  core : NearCore r α c b b' l l' j k True X φ t
  base : (plc r α c t l).1 = b ∧ (tgt r α c t l).1 = b
  under : (plc r α c t l).2 < X ∧ (tgt r α c t l).2 < X
  hue : w.1.col l ≠ w.1.col j
  gk : g ≠ k
  half : Inner w.1.n (plc r α c t g).1 ∧ Own b (plc r α c t g).1
  rest : (gap w.1.col (plc r α c t) X k = 0 ∧ gap w.1.col (tgt r α c t) X k = 0) ∧ gap w.1.col (plc r α c t) X g = 0 ∧ gap w.1.col (tgt r α c t) X g = 0
  strip : (0 < gap w.1.col (plc r α c t) X j ∧ gap w.1.col (plc r α c t) X j ≤ 1 / 4) ∧ 0 < gap w.1.col (tgt r α c t) X j ∧ gap w.1.col (tgt r α c t) X j ≤ 1 / 4
  high : X - 1 / 3 ≤ (plc r α c t l').2 ∧ X - 1 / 3 ≤ (tgt r α c t l').2
  inn : offs b' (plc r α c t l').1 ≤ 0 ∧ offs b' (tgt r α c t l').1 ≤ 0
  call : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l'

theorem PerchFirmHighTopStill.out (S : PerchFirmHighTopStill r α c b b' l l' j k g X φ t) (D : Duo r α c e b b' l l') : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1 := by
  rintro ⟨β, P, hP, h⟩
  rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [S.base.1, offs_base D.b0] at h; exact lt_irrefl _ h
  · exact absurd h (not_lt.2 S.inn.1)

/-- **`l'` is blind.** -/
theorem PerchFirmHighTopStill.blind (S : PerchFirmHighTopStill r α c b b' l l' j k g X φ t) (D : Duo r α c e b b' l l') : ¬ Snd w.1.col (plc r α c t) l' := by
  obtain ⟨⟨ij, ik, -, -⟩, -, -⟩ := S.core.pair
  exact perchFirmHighTop_blind (in_team D (S.out D)) D.even (D.lead t) (D.lead' t) D.ne (fun β p h => D.third h) S.base.1 S.under.1 S.high.1 S.gk ⟨S.half.1.foll, S.half.2⟩ ⟨ik.foll, S.core.ok⟩ S.rest.2.1 S.rest.1.1 S.hue
    ⟨ij.foll, S.core.oj⟩ S.strip.1.1

/-- Some follower has the colour of `l`, and one that of `l'`. -/
theorem perchFirmHighTop_hues (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (call : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l') :
    ∀ β p, Leads (plc r α c t) β p → ∃ f, Foll w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col p := fun β p hp => by
  obtain ⟨f, hf, hc⟩ := call
  rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  swap
  · exact ⟨f, hf.foll, hc⟩
  obtain ⟨i, ne, hi⟩ := w.2.2.2 p
  rcases tm.foll_or i with h | ⟨γ, h⟩
  · exact ⟨i, h, hi⟩
  · rcases D.third h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact absurd rfl ne
    · exact ⟨f, hf.foll, hc.trans hi⟩

/-- **One event of the state**, if enough epochs are left: the state again. -/
theorem PerchFirmHighTopStill.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (S : PerchFirmHighTopStill r α c b b' l l' j k g X φ t) (hE : r.EpochsBetween (tailEpochs J N) (t + 1) T) : PerchFirmHighTopStill r α c b b' l l' j k g X φ (t + 1) := by
  have D := O.duo
  have tT : t + 1 ≤ T := epochs_le hE
  have ht : t ≤ T := by omega
  have tm := in_team D (S.out D)
  have K := S.core
  have hHX := K.no_home
  have hW := O.no_wait ht
  obtain ⟨⟨ij, ik, -, -⟩, -, -⟩ := K.pair
  obtain ⟨⟨k0, k1⟩, g0, g1⟩ := S.rest
  obtain ⟨⟨j0, j1⟩, j2, j3⟩ := S.strip
  obtain ⟨ig, og⟩ := S.half
  have K' : NearCore r α c b b' l l' j k True X φ (t + 1) := (K.next O n8 ht).resolve_right fun ⟨Y, F⟩ => F.ends O hH hN (epochs_fewer hE (by unfold tailEpochs; omega))
  obtain ⟨q1, q2⟩ := calm_quiet O n8 hH hN K' (epochs_fewer hE (by unfold tailEpochs; omega))
  have base : (plc r α c (t + 1) l).1 = b ∧ (tgt r α c (t + 1) l).1 = b := by
    refine ⟨?_, SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm q1 K'.held.2)⟩
    rcases D.one t l with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1, SevenOver.part_fst, S.base.1, S.base.2]; ring
    · rw [e1]; exact S.base.1
  -- a follower that looks stays
  have still : ∀ i, Inner w.1.n (plc r α c t i).1 → r.Looks t i → tgt r α c (t + 1) i = plc r α c t i := fun i ii hl => by
    obtain ⟨-, -, hT⟩ := D.look hl
    exact perchFirmHighTop_shut tm D.even hW hHX (D.lead t) (D.lead' t) (fun β p h => D.third h) S.base.1 S.under.1 S.high.1 S.gk ⟨ig.foll, og⟩ ⟨ik.foll, K.ok⟩ g0 k0 S.hue ⟨ij.foll, K.oj⟩ j0 j1 ii.foll
      (fun a Y V => le_antisymm (K.flat.level D tm n8 V) (K.level_ge V)) hT
  have rest : ∀ i, Inner w.1.n (plc r α c t i).1 → gap w.1.col (plc r α c t) X i = 0 → gap w.1.col (tgt r α c t) X i = 0 → gap w.1.col (plc r α c (t + 1)) X i = 0 ∧ gap w.1.col (tgt r α c (t + 1)) X i = 0 := fun i ii h0 h1 => by
    rcases D.one t i with ⟨γ, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · obtain ⟨h2, h3⟩ := perchFirm_step (X := X) e1 e2
      rw [h2, h3, h0, h1]; constructor <;> ring
    · have h := still i ii hl
      unfold gap at h0 ⊢
      rw [e1, h]; exact ⟨h0, h0⟩
  have strip : (0 < gap w.1.col (plc r α c (t + 1)) X j ∧ gap w.1.col (plc r α c (t + 1)) X j ≤ 1 / 4) ∧ 0 < gap w.1.col (tgt r α c (t + 1)) X j ∧ gap w.1.col (tgt r α c (t + 1)) X j ≤ 1 / 4 := by
    rcases D.one t j with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · obtain ⟨h2, h3⟩ := perchFirm_step (X := X) e1 e2
      rw [h2, h3]
      refine ⟨⟨?_, by nlinarith [mul_nonneg c0 (sub_nonneg.2 j3), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 j1)]⟩, j2, j3⟩
      rcases c1.eq_or_lt with rfl | c1
      · linarith
      · nlinarith [mul_nonneg c0 j2.le, mul_pos (sub_pos.2 c1) j0]
    · have h := still j ij hl
      unfold gap at j0 j1 ⊢
      rw [e1, h]; exact ⟨⟨j0, j1⟩, j0, j1⟩
  have under : (plc r α c (t + 1) l).2 < X ∧ (tgt r α c (t + 1) l).2 < X := by
    obtain ⟨u1, u2⟩ := S.under
    rcases D.one t l with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · refine ⟨?_, by rw [e2]; exact u2⟩
      rw [e1, SevenOver.part_snd]; exact SevenLastManyEight.mix_lt c0 c1 u1 u2
    · rw [e1]
      refine ⟨u1, lt_of_le_of_lt ?_ u1⟩
      by_cases hS : Snd w.1.col (plc r α c t) l
      · exact perchFirmHighTop_lead tm D.even hW (D.lead t) (D.lead' t) (fun β p h => D.third h) S.base.1 u1 S.high.1 S.gk ⟨ig.foll, og⟩ ⟨ik.foll, K.ok⟩ g0 k0 ij.foll j0 (perchFirmHighTop_hues D tm S.call) hT hS
      · exact (D.symm.bad_mono hl ⟨hHX, hS⟩).2
  have high : X - 1 / 3 ≤ (plc r α c (t + 1) l').2 ∧ X - 1 / 3 ≤ (tgt r α c (t + 1) l').2 := by
    obtain ⟨u1, u2⟩ := S.high
    rcases D.one t l' with ⟨γ, c0, c1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · refine ⟨?_, by rw [e2]; exact u2⟩
      rw [e1, SevenOver.part_snd]; nlinarith [mul_nonneg c0 (sub_nonneg.2 u2), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 u1)]
    rw [e1]
    refine ⟨u1, ?_⟩
    obtain ⟨W, ⟨-, hm⟩, h⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' hT (lt_of_le_of_lt S.inn.1 (by norm_num)) hHX hW (S.blind D)
    have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    have wk := hm k ik
    have rk := calm_row w.1.col X k
    have k0' := k0
    unfold gap at k0'
    have wj := hm j ij
    have rj := calm_row w.1.col X j
    unfold gap at j1
    rcases h with h | ⟨h, -⟩ | ⟨-, -, h⟩
    · linarith
    · rw [h]; exact u1
    · linarith
  obtain ⟨f, hf, hc⟩ := S.call
  exact ⟨K', base, under, S.hue, S.gk, ⟨D.inner _ ig, by rw [D.column (t + 1) ig]; exact og⟩, ⟨rest k ik k0 k1, rest g ig g0 g1⟩, strip, high, ⟨perchFirmLeft_inn D S.inn, q2⟩, f, D.inner _ hf, hc⟩

end event

/-! ## 3. The run, and the state at `t` -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInPerch (Early InPerchMany)
open SevenLastHomeInPerchThree (Up row_deep)
open SevenLastHomeInMarks (deep)
open SevenLastHomeInShallow (Sits)
open SevenLastHomeInUnmarked (Strip)
open SevenLastHomeInStalled (Flat perch_places)
open SevenLastHomeInMarks (aim_floor)
open SevenLastHomeInPerchClose (snug_rest)
open SevenLastHomeInPerchNear (NearCore)
open SevenLastHomeInNearCalm (calm_quiet calm_lead calm_row tailEpochs blindEpochs calmEpochs)
open SevenLastHomeInPerchClear (PerchFirm)
open SevenLastHomeInPerchFirm (perchFirm_core)
open SevenLastHomeInPerchFirmLeft (perchFirmLeft_other)
open SevenLastHomeInPerchFirmHigh (PerchFirmHighTop InPerchFirmHighTop HomePerchFirmHighTop over_or_homePerchFirmHighTop)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g j k : Fin w.1.n} {s t T N J : ℕ}

/-- **The state `PerchFirmHighTopStill` does not last**: `l'` is blind all the time. -/
theorem PerchFirmHighTopStill.ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : PerchFirmHighTopStill r α c b b' l l' j k g X φ t) (hE : r.EpochsBetween (blindEpochs J N + tailEpochs J N) t T) : False := by
  have D := O.duo
  obtain ⟨T₀, A, E₃⟩ := epochs_add _ hE
  have tT := epochs_le E₃
  have R : ∀ τ, t ≤ τ → τ ≤ T₀ → PerchFirmHighTopStill r α c b b' l l' j k g X φ τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun hT => (ih (by omega)).next (J := J) O n8 hH hN (epochs_earlier hT E₃)
  refine SevenLastHomeAlone.blind_over (g := k) (y := rowOf w.1.col X k) (v := t) (T := T₀) ⟨O.duo, O.frame, fun v hv => O.opn v (by omega)⟩ hH hN hJ (D.inner 0 S.core.pair.1.2.1) (fun σ h3 h4 => (R σ h3 h4).core.no_home)
    (fun σ h3 h4 _ => (R σ h3 h4).blind D) (fun σ h3 h4 => ?_) A
  obtain ⟨⟨k0, k1⟩, -⟩ := (R σ h3 h4).rest
  exact ⟨sub_eq_zero.1 k0, sub_eq_zero.1 k1⟩

/-- **`Perch` with `j` firm and `l` of another colour: `NearCore` at `t`** for every follower `k` of the half of `l` that rests on its row (the first case of `SevenLastHomeInPerchNear.near_core_of_perch`, which has `¬ Clear` in the place of this colour). -/
theorem perchFirmHighTop_core (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (P : PerchFirm r α c b b' j X t) (hue : w.1.col l ≠ w.1.col j) (hk : k ∈ halfOf (plc r α c t) b) (hz : rowOf w.1.col X k ≤ (tgt r α c t k).2) :
    NearCore r α c b b' l l' j k True X (X - deep (plc r α c t) w.1.col b' j) t := by
  have D := O.duo
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  obtain ⟨sink, low, j1, j2⟩ := perch_places O n8 hH hN K st first hE h
  obtain ⟨fj, oj⟩ := mem_half.1 h.mem
  obtain ⟨fk, ok⟩ := mem_half.1 hk
  have ij := inner_of tm fj
  have ik := inner_of tm fk
  obtain ⟨c1, c2⟩ := h.rows k hk
  have yk : (plc r α c t k).2 = rowOf w.1.col X k := by unfold gap at c1; linarith
  have zk : (tgt r α c t k).2 = rowOf w.1.col X k := le_antisymm ((sink k ik).trans yk.le) hz
  have sj := sink j ij
  have rows : ∀ k, Inner w.1.n (plc r α c t k).1 → k ≠ j → Sits r α c X k t := fun k hk kj => ⟨low k hk kj, (sink k hk).trans (low k hk kj)⟩
  have ceil : ∀ k, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ X - 1 := fun k hk => by
    have h1 := row_deep (w := w) X k
    by_cases kj : k = j
    · rw [kj] at h1 ⊢; linarith
    · linarith [low k hk kj]
  have jb : ∀ k, Own b (plc r α c t k).1 → k ≠ j := fun k ok hk => by
    rw [hk] at ok; exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol fj) ok oj)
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
  have qk : Strip w.1.col X k (plc r α c t k).2 ∧ Strip w.1.col X k (tgt r α c t k).2 := by
    rw [yk, zk]; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  refine ⟨C, ⟨o.ge, h.aim⟩, .inl ⟨up, fun h => by linarith⟩, by linarith, le_rfl, oj, ok, ?_⟩
  refine .inl ⟨trivial, ⟨ij, ik, c2.symm, P.2, fun β P hP ho => ?_, by linarith, ⟨by linarith, by linarith⟩, qk, .inr ⟨yk, zk⟩⟩, .inr ⟨⟨yk, zk⟩, fun _ => ⟨by linarith, j1⟩⟩⟩
  rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hue
  · exact absurd oj ho

/-- **`l` has another colour than `j` and is under `X`, and some follower has the colour of `l'`: impossible in a run that is not over up to `T`.** -/
theorem perchFirmHighTop_under_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (calmEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (P : PerchFirm r α c b b' j X t) (hue : w.1.col l ≠ w.1.col j)
    (lo : (plc r α c t l).2 ≠ X) (call : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col l') : False := by
  have D := O.duo
  have hE1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold calmEpochs blindEpochs tailEpochs SevenLooseReturn.outEpochs; omega)
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  obtain ⟨sink, -, -, -⟩ := perch_places O n8 hH hN K st first hE1 h
  have Z := P.1.2.2
  have rj := calm_row w.1.col X j
  have lo : (plc r α c t l).2 < X := by
    rcases h.lead with h4 | h4 | ⟨-, -, h5⟩
    exacts [absurd h4 lo, by linarith, lt_of_le_of_ne h5 lo]
  have eT : tgt r α c t l = plc r α c t l := (D.look (h.hue.resolve_left hue)).1
  -- two followers of the half of `l` rest: under `Snug` at most one of them aims under its row
  obtain ⟨k, hk, g, hg, gk, zk, zg⟩ : ∃ k ∈ halfOf (plc r α c t) b, ∃ g ∈ halfOf (plc r α c t) b, g ≠ k ∧ rowOf w.1.col X k ≤ (tgt r α c t k).2 ∧ rowOf w.1.col X g ≤ (tgt r α c t g).2 := by
    have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
    have one : ((halfOf (plc r α c t) b).filter fun f => (tgt r α c t f).2 < rowOf w.1.col X f).card ≤ 1 := Finset.card_le_one.2 fun f hf f' hf' => by
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hf
      obtain ⟨a1', a2'⟩ := Finset.mem_filter.1 hf'
      exact Z.one D tm (inner_of tm (mem_half.1 a1).1) (inner_of tm (mem_half.1 a1').1) (D.lead t).1 (mem_half.1 a1).2 (mem_half.1 a1').2 a2 a2'
    have sum := Finset.card_filter_add_card_filter_not (s := halfOf (plc r α c t) b) fun f => (tgt r α c t f).2 < rowOf w.1.col X f
    obtain ⟨k, hk, g, hg, ne⟩ := Finset.one_lt_card.1 (show 1 < ((halfOf (plc r α c t) b).filter fun f => ¬ (tgt r α c t f).2 < rowOf w.1.col X f).card by omega)
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hk
    obtain ⟨a3, a4⟩ := Finset.mem_filter.1 hg
    exact ⟨k, a1, g, a3, ne.symm, not_lt.1 a2, not_lt.1 a4⟩
  have rest : ∀ f ∈ halfOf (plc r α c t) b, rowOf w.1.col X f ≤ (tgt r α c t f).2 → gap w.1.col (plc r α c t) X f = 0 ∧ gap w.1.col (tgt r α c t) X f = 0 := fun f hf hz => by
    have h1 := (h.rows f hf).1
    have h2 := sink f (inner_of tm (mem_half.1 hf).1)
    refine ⟨h1, ?_⟩
    unfold gap at h1 ⊢
    linarith
  have K₀ := perchFirmHighTop_core O n8 hH hN K st first hE1 home home' inw h P hue hk zk
  obtain ⟨Up', -⟩ := K₀.lead'.resolve_right fun H' => absurd H'.2 (not_le.2 inw)
  obtain ⟨u1, u2⟩ := Up'.high
  have hφ := K₀.high
  obtain ⟨j1, j2, j3⟩ := h.up
  obtain ⟨fg, og⟩ := mem_half.1 hg
  have S : PerchFirmHighTopStill r α c b b' l l' j k g X (X - deep (plc r α c t) w.1.col b' j) t :=
    ⟨K₀, ⟨home, by rw [eT]; exact home⟩, ⟨lo, by rw [eT]; exact lo⟩, hue, gk, ⟨inner_of tm fg, og⟩, ⟨rest k hk zk, rest g hg zg⟩, ⟨⟨j1.trans_le j2, j3⟩, j1, j2.trans j3⟩, ⟨by linarith, by linarith⟩,
      ⟨by rw [home', offs_base D.b0'], inw.le⟩, call⟩
  exact S.ends O n8 hH hN hJ (epochs_fewer hE (by unfold calmEpochs; omega))

/-- **`l` has the colour of `j` and is at `X`: it rests there.**  An old target under it would need two followers of its half that aim at most `3/4` under `X`. -/
theorem perchFirmHighTop_rests (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (calmEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (P : PerchFirm r α c b b' j X t) (E : Early r α c b b' t) (hue : w.1.col l = w.1.col j) (top : (plc r α c t l).2 = X) : tgt r α c t l = plc r α c t l := by
  have D := O.duo
  have hE1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold calmEpochs blindEpochs tailEpochs SevenLooseReturn.outEpochs; omega)
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have half : ∀ g ∈ halfOf (plc r α c t) b, (tgt r α c t g).2 = rowOf w.1.col X g := fun g hg => (snug_rest O n8 hH hN K st first hE1 home home' h P.1.2.2 hue hg).2
  obtain ⟨k, hk, kl⟩ := perchFirmLeft_other D tm h E hue
  have K₀ := perchFirm_core O n8 hH hN K st first hE1 home home' inw h hue hk kl (half k hk).ge
  obtain ⟨q1, -⟩ := calm_quiet O n8 hH hN K₀ (epochs_fewer hE (by unfold calmEpochs blindEpochs tailEpochs; omega))
  have aim : (tgt r α c t l).1 = b := SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm q1 h.aim)
  rcases calm_lead O.symm n8 hH.symm hN (SevenLastHomeInside.rooted_symm K) st first hE1 home aim with h1 | ⟨-, ν, hν⟩
  · exact Prod.ext (aim.trans home.symm) h1
  · exfalso
    have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
    obtain ⟨g, hg, gν⟩ := Finset.exists_mem_ne (show 1 < (halfOf (plc r α c t) b).card by omega) ν
    have h1 := hν g hg gν
    have h2 := calm_row w.1.col X g
    rw [half g hg, top] at h1
    linarith

/-- **`l` has another colour than `j`, is at `X`, and makes a last step at `t`**: then `j` is exactly `1/4` above its row; and `l` aims under `X`, not under the row of `j`. -/
theorem perchFirmHighTop_called (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (St : LastStep r α c t)
    (h : Perch r α c b b' l l' j X t) (hue : w.1.col l ≠ w.1.col j) (top : (plc r α c t l).2 = X) :
    gap w.1.col (plc r α c t) X j = 1 / 4 ∧ rowOf w.1.col X j ≤ (tgt r α c (t + 1) l).2 ∧ (tgt r α c (t + 1) l).2 < X := by
  have D := O.duo
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have hl := h.hue.resolve_left hue
  have only : ∀ i, r.Looks t i → i = l := fun i hi => by
    have h1 := hi.1.symm.trans hl.1
    injection h1
  have homes : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  obtain ⟨-, -, hT⟩ := D.look hl
  obtain ⟨hS, mv⟩ : Snd w.1.col (plc r α c t) l ∧ tgt r α c (t + 1) l ≠ plc r α c t l := by
    rcases St with ⟨g, ⟨ig, hg, -⟩, -⟩ | ⟨β, p, -, -, hp, h1, h2, -⟩
    · rw [only g hg] at ig
      exact absurd ig.foll (tm.not_foll (D.lead t))
    · rw [only p hp] at h1 h2; exact ⟨h1, h2⟩
  have hHX : ¬ ∃ H, SevenOver.HomeX (plc r α c t) H := by
    rintro ⟨H, -, -, β, p, hp, hne⟩
    exact hne (homes β p hp)
  have hin : ∀ β p, Leads (plc r α c t) β p → ¬ Outside β (plc r α c t p).1 := fun β p hp hO => by
    rw [homes β p hp] at hO
    unfold Outside at hO
    rw [ite_eq_right (SevenRowGroups.ne_zero D.n5 D.even hp.1), sub_self, mul_zero] at hO
    exact lt_irrefl _ hO
  have nl : ∀ {f}, Foll w.1.n (plc r α c t f).1 → f ≠ l := fun hf h => tm.not_foll (D.lead t) (h ▸ hf)
  obtain ⟨fj, oj⟩ := mem_half.1 h.mem
  obtain ⟨j1, j2, j3⟩ := h.up
  have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
  obtain ⟨k, hk, g, hg, ne⟩ := Finset.one_lt_card.1 (show 1 < (halfOf (plc r α c t) b).card by omega)
  have k0 := (h.rows k hk).1
  have g0 := (h.rows g hg).1
  obtain ⟨a, ha, -, Ξ, hI⟩ := hS
  have hI : InService w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) l a) Ξ ∨ InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) l a) Ξ := hI
  have hc : ∀ f, Foll w.1.n (plc r α c t f).1 → (if f = l then a else w.1.col f) = w.1.col f := fun f hf => ite_eq_right (nl hf)
  have near : ∀ f, Inner w.1.n (plc r α c t f).1 → |gap w.1.col (plc r α c t) X f| ≤ 1 / 4 := fun f hf => by
    rcases SevenLastCaseOne.half_own D (plc r α c t f).1 with o | o
    · rw [(h.rows f (mem_half.2 ⟨hf.foll, o⟩)).1, abs_zero]; norm_num
    by_cases fj' : f = j
    · rw [fj']; exact abs_le.2 ⟨by linarith, j3⟩
    rcases h.mates f (mem_half.2 ⟨hf.foll, o⟩) fj' with h0 | ⟨⟨h1, h2⟩, -⟩
    · rw [h0, abs_zero]; norm_num
    · exact abs_le.2 ⟨h1, by linarith⟩
  rcases hI with hI | hI
  · exfalso
    rw [SevenLastHomeInNearCalm.calm_seen] at hI
    refine SevenLastHomeInTop.perch_no_service (i := l) (k := k) (j := j) tm homes (D.lead' t) (fun f _ hf => hc f hf) (fun f => ?_) hI ⟨inner_of tm fj, oj⟩ (by rw [h.level]; linarith) near (by rw [h.level]; linarith) (mem_half.1 hk).1 (nl (mem_half.1 hk).1) k0
    by_cases hf : f = l
    · simp only [hf, ite_true]; exact ha
    · simp only [hf, ite_false]; exact mem_palette _ f
  have lv : Ξ = X := by
    have hI' := hI
    rw [SevenLastHomeInNearCalm.calm_seen] at hI'
    have := SevenLastHomeInPerchFirmHigh.perchFirmHigh_level tm D.even (D.lead t) (fun β p h => D.third h) hc hI' ne (mem_half.1 hk) (mem_half.1 hg) k0 g0
    rwa [add_zero] at this
  subst lv
  obtain ⟨zt, γ, c0, c1, ez, -, hz⟩ := SevenSeenOver.lead_go tm D.even (D.lead t) hT hHX (O.no_wait ht) hin ha hI ⟨k, (mem_half.1 hk).1, k0⟩
  -- `l` moves, so its aim is not its place
  have aim : zt ≠ plc r α c t l := fun h' => mv (by rw [ez, h']; unfold partWay; ext <;> simp)
  have same : zt.1 = b → zt.2 ≠ Ξ := fun h1 h2 => aim (Prod.ext (h1.trans home.symm) (h2.trans top.symm))
  rcases hz with ⟨-, h'⟩ | ⟨-, z1, ⟨f, hf, hF, z2⟩ | ⟨-, ⟨h', -⟩ | ⟨h', -⟩⟩⟩
  · exact absurd (by rw [h']) (same (by rw [h']))
  · have fj' : f = j := by
      by_contra fj'
      rcases SevenLastCaseOne.half_own D (plc r α c t f).1 with o | o
      · have h1 := (h.rows f (mem_half.2 ⟨hf, o⟩)).1
        rcases hF with ⟨-, h2⟩ | ⟨h2, -⟩
        · rw [h1] at h2; norm_num at h2
        · exact h2 o
      · have h1 : gap w.1.col (plc r α c t) Ξ f ≤ 0 := (h.mates f (mem_half.2 ⟨hf, o⟩) fj').elim (fun h => h.le) fun h => h.1.2.le
        rcases hF with ⟨h2, -⟩ | ⟨-, h2⟩
        · exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hf) h2 o)
        · linarith
    subst fj'
    have rj := calm_row w.1.col Ξ f
    have e2 : (tgt r α c (t + 1) l).2 = Ξ + γ * (rowOf w.1.col Ξ f - Ξ) := by rw [ez, SevenOver.part_snd, top, z2]
    refine ⟨?_, by rw [e2]; nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 (show rowOf w.1.col Ξ f ≤ Ξ by linarith))], ?_⟩
    · rcases hF with ⟨-, h2⟩ | ⟨-, h2⟩
      · linarith
      · exact h2
    · have g0 : 0 < γ := lt_of_le_of_ne c0 fun h' => mv (by rw [ez, ← h']; unfold partWay; ext <;> simp)
      rw [e2]; nlinarith [mul_pos g0 (show 0 < Ξ - rowOf w.1.col Ξ f by linarith)]
  · exact absurd h' aim
  · exact absurd h' (same z1)

/-! ## 4. What is left -/

/-- **What is left of `Perch`, a condition on the state at `t` only**: `PerchFirm`, and
* `l` has another colour than `j` and looks at `t`, and it is at `X` with `j` exactly `1/4` above its row, or it is under `X`, has the colour of `l'`, and no follower has this colour; or
* `l` has the colour of `j` and rests at `X`; or
* both leaders have the colour of `j`, `l` is strictly between the row of `j` and `X`, its target is not under this row, and `j` is exactly `1/4` above it. -/
def PerchFirmHighTopRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  PerchFirm r α c b b' j X t ∧ ((w.1.col l ≠ w.1.col j ∧ r.Looks t l ∧ (((plc r α c t l).2 = X ∧ gap w.1.col (plc r α c t) X j = 1 / 4) ∨
      ((plc r α c t l).2 < X ∧ w.1.col l = w.1.col l' ∧ ∀ f, Inner w.1.n (plc r α c t f).1 → w.1.col f ≠ w.1.col l'))) ∨
    (w.1.col l = w.1.col j ∧ (plc r α c t l).2 = X ∧ tgt r α c t l = plc r α c t l) ∨
    ((w.1.col l = w.1.col j ∧ w.1.col l' = w.1.col j) ∧ (rowOf w.1.col X j < (plc r α c t l).2 ∧ (plc r α c t l).2 < X ∧ rowOf w.1.col X j ≤ (tgt r α c t l).2) ∧ gap w.1.col (plc r α c t) X j = 1 / 4))

/-- **It is part of the residual of 8109.** -/
theorem PerchFirmHighTopRest.above (h : PerchFirmHighTopRest r α c b b' l l' j X t) : PerchFirmHighTop r α c b b' l l' j X t := by
  obtain ⟨P, ⟨h1, -⟩ | ⟨-, h1, h2⟩ | ⟨⟨-, h1⟩, ⟨h2, -, h3⟩, -⟩⟩ := h
  · exact ⟨P, .inl h1⟩
  · have := calm_row w.1.col X j
    exact ⟨P, .inr ⟨⟨by linarith, by rw [h2]; linarith⟩, .inl h1⟩⟩
  · exact ⟨P, .inr ⟨⟨h2, h3⟩, .inr h1⟩⟩

/-- **`PerchFirmHighTop` at a first last step, with `Early`: over in time or `PerchFirmHighTopRest`**, every even `n ≥ 8`, any number of colours. -/
theorem over_or_perchFirmHighTopRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t) (hE : r.EpochsBetween (calmEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (E : Early r α c b b' t) (P : PerchFirmHighTop r α c b b' l l' j X t) :
    (∃ v ≤ T, Over r α c v) ∨ PerchFirmHighTopRest r α c b b' l l' j X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  refine .inr ⟨P.1, ?_⟩
  rcases P.cases h with ⟨h1, h2⟩ | ⟨h1, h2, -⟩ | h1
  · refine .inl ⟨h1, h2, ?_⟩
    by_cases top : (plc r α c t l).2 = X
    · exact .inl ⟨top, (perchFirmHighTop_called O n8 (epochs_le hE) home home' St h h1 top).1⟩
    have none : ∀ f, Inner w.1.n (plc r α c t f).1 → w.1.col f ≠ w.1.col l' := fun f hf hc => perchFirmHighTop_under_ends O n8 hH hN hJ K st first hE home home' inw h P.1 h1 top ⟨f, hf, hc⟩
    have rj := calm_row w.1.col X j
    refine .inr ⟨?_, ?_, none⟩
    · rcases h.lead with h4 | h4 | ⟨-, -, h5⟩
      exacts [absurd h4 top, by linarith, lt_of_le_of_ne h5 top]
    · have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
      obtain ⟨i, ne, hi⟩ := w.2.2.2 l'
      rcases tm.foll_or i with hf | ⟨β, hp⟩
      · exact absurd hi (none i (inner_of tm hf))
      · rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
        exacts [hi, absurd rfl ne]
  · exact .inr (.inl ⟨h1, h2, perchFirmHighTop_rests O n8 hH hN K st first hE home home' inw h P.1 E h1 h2⟩)
  · exact .inr (.inr h1)

/-- **What is left with the target of `l'` strictly inside**: a foreign colour is read; or none is read, `n = 8`, there are three colours or more, `Early` holds, and the state is `Perch` with `PerchFirmHighTopRest`. -/
structure InPerchFirmHighTopRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InPerchMany r α c b b' l l' X t
  why : Foreign r α c X t ∨ (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ 3 ≤ (palette w.1.col).card ∧ Early r α c b b' t ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchFirmHighTopRest r α c b b' l l' j X t)

/-- **The residual of this file**, for the leader `l'` whose target is off its base column; a condition on the state at `t`. -/
def HomePerchFirmHighTopRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InPerchFirmHighTopRest r α c b b' l l' X t)

/-- It is part of `HomePerchFirmHighTop`. -/
theorem HomePerchFirmHighTopRest.above (h : HomePerchFirmHighTopRest r α c b b' l l' t) : HomePerchFirmHighTop r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, h5, h6⟩⟩⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr ⟨h, .inl h1⟩⟩, ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, h5, h6.above⟩⟩⟩]

/-- `HomePerchFirmHighTop` at the first last step: over in time or `HomePerchFirmHighTopRest`. -/
theorem over_or_firmHighTopRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t) (hE : r.EpochsBetween (calmEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : HomePerchFirmHighTop r α c b b' l l' t) : (∃ v ≤ T, Over r α c v) ∨ HomePerchFirmHighTopRest r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, hP, h5⟩⟩⟩ := h
  · exact .inr ⟨X, R, .inl h⟩
  · exact .inr ⟨X, R, .inr ⟨h, .inl h1⟩⟩
  · exact (over_or_perchFirmHighTopRest D n8 hF hH hN hJ K st first St hE home home' h.old.old.old.old.old.old.old.old.old.inw hP h4 h5).imp id fun h6 => ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, hP, h6⟩⟩⟩

/-- **Case B with both leaders home, reduced to `PerchFirmHighTopRest`**: `crestEpochs + (blindEpochs + calmEpochs)` epochs, as in 8109. -/
theorem over_or_homePerchFirmHighTopRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1) + (blindEpochs J N + calmEpochs J N)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchFirmHighTopRest r α c b b' l l' t ∨ HomePerchFirmHighTopRest r α c b' b l' l t := by
  have E2 : r.EpochsBetween (calmEpochs J N) t T := epochs_fewer hE (by omega)
  rcases over_or_homePerchFirmHighTop D n8 hF hH hN hJ K st first St home home' off hE with h | h | h
  · exact .inl h
  · exact (over_or_firmHighTopRest D n8 hF hH hN hJ K st first St E2 home home' h).imp id .inl
  · exact (over_or_firmHighTopRest D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first St E2 home' home h).imp id .inr

end time

end SevenLastHomeInPerchFirmHighTop

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
