module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInStalled
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInAllOld

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: `Perch` without `Clear` is over in time if one old target is far

Hub task 7958, after 7936 (`SevenLastHomeInStalled.lean`) and 7935 (`SevenLastHomeInAllOld.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: a strict condition on one state for what is left when `Clear` fails.  Failure of `Clear` with all old targets near their rows stays open.

**The state.**  `Perch` (`SevenLastHomeInTop.Perch`) at the first last step `t` after a rest: both leaders are on their base columns, `l'` at the height `X` that is read, with a target strictly inside.  `j` is the farthest follower of the half of `l'`; the others of this half are its *companions*.
A *mark* (`SevenLastHomeInFallen.Mark`) is a follower `0` to `1/4` above its row for `X`, with its target, that the leader of its own half cannot call down (it is *firm*).  `Clear` (`SevenLastHomeInShallow`) says that there are two marks of different colours, one in the half of `l`, the other one there too or `j`.
`Stuck`, left by 7936, was: (a) `Clear` fails; or (b) no old target is far (`Close`).  Here (a) is treated.  It is **not** assumed that there are two marks, or two marks of different colours.

## Results, every even `n ≥ 8`, any number of colours, every scheduler

* **`unclear_ends`**: `Perch` at `t`, `Clear` fails, and **one** follower `g`, of either half, has its old target more than `1/4` under its row for `X`: the start is over in time.
* **`Unclear`**, what is left of `Stuck`: `Clear` fails **and** no old target is more than `1/4` under its row (`UnclearNear`); or `Close`.  So in both cases all old targets are at most `1/4` under their rows (`Unclear.near`).  `Unclear.stuck`: it is part of `Stuck`.
* **`UnclearSunk.not_over`**: a followed state (`UnclearSunk`) with both leaders on their base columns is not over at `t`.  The states taken away lead to `UnclearSunk` (`unclear_sunk_of_perch`) under the hypotheses of a run that is not over up to `T`.  No run that reaches such a state is given.
* **`over_or_homePerchUnclear`** puts it into the residual of case B.  `HomePerchUnclear.stuck` and `HomePerchUnclear.shallow`: the new residual is part of the one of 7936 and of the one of 7935.  `Perch` is **not** removed.

## Why

* **One firm follower is enough, with a second one near its row.**  By 7935 some follower `k` of the half of `l` rests on its row.  If `j` and `k` were both firm, `Clear` would hold.  If only `j` is firm, `k` has the colour of `l`; if `j` is not, it has the colour of both leaders, and `k` is firm.
  So `j` and `k` are `Tied` (`SevenLastHomeInUnmarked`) in one order or the other, and in both cases **`l` has not the colour of the firm one**.
* **Both leaders on their base columns: `l'` fits no view** (`unclear_lead_shut`), whatever colour it takes for itself.  A service has a level of at least `X`, and `g` is too low for it.  A final phase under a level below `X` has the firm follower and `g` off their rows, so they have one colour and both call a leader of this colour as its closest follower.
  This leader is not `l`, so it is `l'`, and two followers are not both the closest one.
* **`l'` off its base column** (`unclear_off_shut`): `k` is exactly on its row for the level of the view, so this level is at least `X - 1/4`, and `g` is too low again.
* So as soon as `g` has arrived, `l'` has no good view and `j` stays where it is when it looks (`UnclearSunk.still`).  A leader that is blind for ever beside a follower at rest ends the start (`SevenLastHomeAlone.blind_over`).
* **Where this stops**: `1/4` is needed.  If `j` is not firm, `k` may be up to `1/4` above the row of a level under `X`; `l'` may then take the colour of `k` for its own and see a final phase under this level, in which a follower at most `1/4` under its row can fit.  By hand only.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), and `ht` is `t ≤ T`.  *Bounds'* are `hH : Low` (at the start no leader is more than `H` over a robot) and `hN` (a lower bound for `N`); *Bounds* are also `hJ` (a lower bound for `J`).
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Inside* is `inw` (the target of `l'` is strictly inside).  *Exit* is `hE` with `SevenLooseReturn.outEpochs N` epochs from `t` to `T`; *Short time* is `hE'` with `1 + restEpochs J N` epochs.
*Team* is `tm : Team` with `ho` (`n` even).  *Leaders* are `hl`, `hl'` (`Leads` for `l` and `l'`).  *Colours* is `hc`, `cf` (the view shows present colours, and followers with their own).  *Low one* is `hg`, `lg` (`g` is a follower more than `1/4` under its row for `X`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homePerchUnclear`** | Duo, `8 ≤ n`, `hF : IsFrame`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` with `crestEpochs` | PROVED: over in time, or `HomePerchUnclear` for one of the two leaders |
| `over_or_unclear` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, Exit, Short time, Home, `h : HomePerchShallow` | PROVED: over in time, or `HomePerchUnclear` |
| `HomePerchUnclear.stuck`; `PerchUnclear.stuck`; `Unclear.stuck` | `h` (the state) | PROVED: `HomePerchStuck`; `PerchStuck`; `Stuck` |
| `HomePerchUnclear.shallow`; `PerchUnclear.shallow` | Duo, Home, `h` (the state) | PROVED: `HomePerchShallow`; `PerchShallow` |
| `Unclear.near` | `h : Unclear` | PROVED: `UnclearNear` |
| **`over_or_perchUnclear`** | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, Exit, Short time, Home, Inside, `h : Perch` | PROVED: over in time, or `PerchUnclear` |
| `perch_unclear_ends` | Open, `8 ≤ n`, Bounds, Rooted, Exit, Short time, Home, Inside, `h : Perch` | PROVED: `PerchUnclear` |
| **`unclear_ends`** | Open, `8 ≤ n`, Bounds, Rooted, Exit, Short time, Home, Inside, `h : Perch`, `no` (not `Clear`), `far` (not `UnclearNear`) | PROVED: impossible, so the start is over by `T` |
| `unclear_sunk_of_perch` | Open, `8 ≤ n`, Bounds', Rooted, Exit, Home, Inside, `h : Perch`, `no`, `hg`, `lg` (the target of the follower `g` is more than `1/4` under its row) | PROVED: `UnclearSunk` at `t` for some `k` and `φ` |
| **`UnclearSunk.not_over`** | Duo, `S : UnclearSunk`, Home | PROVED, one state: not `Over` |
| **`UnclearSunk.ends`** | Open, `8 ≤ n`, Bounds, `S : UnclearSunk`, Short time | PROVED: impossible, so the start is over by `T` |
| `UnclearSunk.still` | Open, `ht`, `S : UnclearSunk`, `L` (`g` has arrived under its row) | PROVED, one look of `l'` or of a follower beside `k` and `g` |
| **`UnclearSunk.next`** | Open, `8 ≤ n`, `ht`, `S : UnclearSunk` | PROVED, one event: the state again, and `g` stays low; or `l'` is outside (`Off`) |
| `UnclearSunk.level_ge` | `S : UnclearSunk`, `V : Views` at the level `Y` | PROVED, one view: `X ≤ Y` |
| `UnclearSunk.pair`, `UnclearSunk.no_home`, `UnclearSunk.apart` | `S : UnclearSunk` | PROVED, one state |
| `unclear_home` | Duo, `h1` (`l` is not strictly inside), `h'` (`l'` is on its base column), `out` (no leader is outside) | PROVED, one state |
| **`unclear_lead_shut`** | Team, `home` (every leader is on its base column), `M : Brace`, `hl`, `two` (the leaders are `l` and `l'`), `hue` (`l` has not the colour of the firm one), Colours, `cl` (`l` is shown with its colour), Low one | PROVED, one view: it does not fit |
| **`unclear_off_shut`** | Team, Leaders, `held` (`l` is not strictly inside), `off'`, `high` (`l'` is off its base column, at `X - 1/3` or higher), `hk`, `ki`, `sk` (`k` in the half of `l`, at most `1/4` from its row, does not look), Colours, Low one, `gi` (`g` does not look) | PROVED, one view: it does not fit |
| `UnclearSunk`, `UnclearNear`, `Unclear`, `PerchUnclear`, `InPerchUnclear`, `HomePerchUnclear` | | DEFINED |

No computation and no simulation was made for this file.  `UnclearSunk.next` follows the proof of `SevenLastHomeInUnmarked.Braced.next`, and `UnclearSunk.ends` the one of `SevenLastHomeInStalled.Lost.ends`.

## Not covered here

* **`Unclear`**: not shown to end, nor to be impossible, and no run that is never over is given.  Its two cases are open:
  * *`Clear` fails and every old target, in either half, is at most `1/4` under its row*.  A covered follower that is under its row by at most `1/4` is kept here, other than in `Close`.
  * *`Clear` and `Close`*, as 7936 left it: not treated.
* **Whether an admitted run reaches `Perch`, `Shallow` or `Unclear`**: not treated.  No such run is given in Lean, so it is also not shown that `unclear_ends` speaks of a run that exists.
* **A foreign colour is read** (`Foreign`): not treated, kept as it is in `InPerchUnclear`.
* **The target of `l'` outside** (`OutRest`): not treated, kept in `HomePerchUnclear` as it is.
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

namespace SevenLastHomeInPerchUnclear

/-! ## 1. One view -/

section view

open SevenLastBadInside (Shown svc_foll)
open SevenLastHomeInPerchThree (lead_le)
open SevenLastHomeInUnmarked (Brace Strip)
open SevenLastHomeInStalled (lost_shut)
open SevenLastHomeInTop (calls_of)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {g i k l l' p q : Fin n} {b b' v X Ξ : ℝ}

/-- **`l'` is off its base column, at `X - 1/3` or higher, `l` is not strictly inside, and a follower `k` of the half of `l` is within `1/4` of its row for `X`: a view of a robot beside `k` and `g` does not fit**, if `g` is more than `1/4` under its row.
For `k` is exactly on its row for the level of the view, so this level is at least `X - 1/4`; and no follower is under its row for it. -/
theorem unclear_off_shut (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (hl' : Leads x b' l') (held : 0 ≤ offs b (x l).1) (off' : (x l').1 ≠ b') (high : X - 1 / 3 ≤ (x l').2)
    (hk : Foll n (x k).1 ∧ Own b (x k).1) (ki : k ≠ i) (sk : Strip col X k (x k).2) (hc : ∀ j, c j ∈ palette col) (cf : ∀ f, f ≠ i → Foll n (x f).1 → c f = col f)
    (hg : Foll n (x g).1) (gi : g ≠ i) (lg : (x g).2 < rowOf col X g - 1 / 4) : ¬ (InService n (palette col) (Shown x c v) Ξ ∨ InFinal n (palette col) (Shown x c v) Ξ) := by
  intro hS
  have l1 := lead_le tm ho hl' hc hS
  have rk1 := SevenLastBadInside.rank_ge col k
  have rg := SevenLastBadInside.rank_ge col g
  obtain ⟨q1, q2⟩ := sk
  suffices h : (x k).2 = rowOf col (Ξ + v) k ∧ rowOf col (Ξ + v) g ≤ (x g).2 by
    obtain ⟨h1, h2⟩ := h
    unfold rowOf row at h1 h2 q1 lg
    linarith
  rcases hS with hI | hI
  · constructor
    · rcases svc_foll (cf k ki hk.1) hk.1 hI with h | h | ⟨β, P, hP, op, h, -⟩
      · unfold rowOf row at q2; linarith
      · exact h
      · exfalso
        obtain rfl := own_unique hl.1 hP.1 (tm.onCol hk.1) hk.2 op
        obtain rfl := tm.lead_one hl hP
        have h1 := (SevenRowGroups.sig_point (Ξ := Ξ + v) tm.n5 ho hl.1 (tm.onCol hk.1) op hk.1 (rk_pos (mem_palette col k)) (rk_le _ _)).1
        have h : x l = sig n (palette col).card b (Ξ + v) (x k).1 (rk (palette col) (col k)) := h
        rw [← h] at h1
        exact absurd held (not_le.2 h1)
    · rcases svc_foll (cf g gi hg) hg hI with h | h | ⟨-, -, -, -, -, h, -⟩
      · unfold rowOf row; linarith
      · exact h.ge
      · exact h.le
  · have all : ∀ q ∈ Shown x c v, Foll n q.1.1 → Right (palette col) Ξ q := by
      rcases hI.2 b' hl'.1 _ (Shown.mem l') hl'.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h off'
      · exact absurd (congrArg Prod.fst h) off'
      · exact absurd h off'
      · exact h
    have on : ∀ f, f ≠ i → Foll n (x f).1 → (x f).2 = rowOf col (Ξ + v) f := fun f fi hf => by
      have h : (x f).2 - v = Ξ - ((rk (palette col) (c f) : ℝ) + 1 / 2) := all _ (Shown.mem f) hf
      rw [cf f fi hf] at h
      unfold rowOf row; linarith
    exact ⟨on k ki hk.1, (on g gi hg).ge⟩

/-- **Both leaders on their base columns, a `Brace`, and `l` has not the colour of its firm follower `p`: no level fits a view that shows `l` and the followers with their colours**, whatever colour it gives to `l'`, if a follower `g` is more than `1/4` under its row.
For under a level below `X` both `p` and `g` would be off their rows, so of one colour, and both would call `l'` as the closest one of this colour. -/
theorem unclear_lead_shut (tm : Team x col e) (ho : ¬ Odd n) (home : ∀ b l, Leads x b l → (x l).1 = b) (M : Brace x col X p q) (hl : Leads x b l)
    (two : ∀ β P, Leads x β P → (β = b ∧ P = l) ∨ (β = b' ∧ P = l')) (hue : col l ≠ col p) (hc : ∀ j, c j ∈ palette col) (cf : ∀ f, Foll n (x f).1 → c f = col f) (cl : c l = col l)
    (hg : Foll n (x g).1) (lg : (x g).2 < rowOf col X g - 1 / 4) : ¬ (InService n (palette col) (Shown x c v) Ξ ∨ InFinal n (palette col) (Shown x c v) Ξ) := by
  intro hS
  have ne : ∀ {f}, Foll n (x f).1 → f ≠ l := fun hf h => tm.not_foll hl (h ▸ hf)
  by_cases hX : X ≤ Ξ + v
  · exact lost_shut (i := l) (k := g) (d := 1 / 4) hX (fun f _ hf => cf f hf) (ne hg) hg (.inl rfl) (fun h => absurd h (by norm_num)) lg hS
  rcases id hS with hI | hI
  · exact hX (M.serve_ge tm ho home hc (cf p M.fp) (cf q M.fq) hI)
  have h3 := M.any_ge (i := l) tm ho home hc (fun f _ hf => cf f hf) hS
  have hX := not_le.1 hX
  have p1 := M.bp.1
  have gp : gap col x (Ξ + v) p ≠ 0 := by unfold gap; unfold rowOf row at p1 ⊢; intro h; linarith
  have gg : gap col x (Ξ + v) g ≠ 0 := by unfold gap; unfold rowOf row at lg ⊢; intro h; linarith
  obtain ⟨-, one, ⟨β, P, hP, hcP, cP, -⟩, -⟩ := calls_of cf hI M.fp gp
  obtain ⟨-, -, ⟨β₂, P₂, hP₂, hcP₂, cP₂, -⟩, -⟩ := calls_of cf hI hg gg
  have same : col g = col p := one g hg gg
  rcases two β P hP with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
  · exact hue (by rw [← hcP, cl])
  rcases two β₂ P₂ hP₂ with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
  · exact hue (by rw [← same, ← hcP₂, cl])
  obtain rfl := SevenHaltSix.only_one tm ho hP.1 M.fp hg (cP g hg same) (cP₂ p M.fp same.symm)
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
open SevenLastHomeInPerchThree (Up Held Sight3 row_deep)
open SevenLastHomeInFallen (held_next)
open SevenLastHomeInMarks (deep deep_at up_reads)
open SevenLastHomeInUnmarked (Strip Tied Brace look_beside look_called)
open SevenLastHomeInStalled (Flat lost_look in_team)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p q : Fin w.1.n} {t T : ℕ}

/-- **The state that is followed when there are no two marks**: the followers are `Flat`; one follower `g`, of either half, is not above its row for `X` and has its target more than `1/4` under it; `l` is not strictly inside; `l'` is up at `φ`, not lower than the signal point of `j`
under `X`, or not strictly inside either; `j` in the half of `l'` and `k` in the one of `l` are `Tied` in one order or the other, and `l` has not the colour of the firm one. -/
structure UnclearSunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g j k : Fin w.1.n) (X φ : ℝ) (t : ℕ) : Prop where
  flat : Flat r α c b b' l l' j X t
  inn : Inner w.1.n (plc r α c t g).1
  aims : (plc r α c t g).2 ≤ rowOf w.1.col X g ∧ (tgt r α c t g).2 < rowOf w.1.col X g - 1 / 4
  held : Held r α c b l t
  lead' : (Up r α c b' (φ + 1 / 3) l' t ∧ (2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1)) ∨ Held r α c b' l' t
  high : X - 1 / 3 ≤ φ
  depth : X - deep (plc r α c t) w.1.col b' j ≤ φ
  oj : Own b' (plc r α c t j).1
  ok : Own b (plc r α c t k).1
  tied : (Tied r α c X j k t ∧ w.1.col l ≠ w.1.col j) ∨ (Tied r α c X k j t ∧ w.1.col l ≠ w.1.col k)

theorem UnclearSunk.pair (S : UnclearSunk r α c b b' l l' g j k X φ t) :
    (Inner w.1.n (plc r α c t j).1 ∧ Inner w.1.n (plc r α c t k).1 ∧ w.1.col j ≠ w.1.col k ∧ (plc r α c t j).2 ≠ (plc r α c t k).2) ∧
    (Strip w.1.col X j (plc r α c t j).2 ∧ Strip w.1.col X j (tgt r α c t j).2) ∧ Strip w.1.col X k (plc r α c t k).2 ∧ Strip w.1.col X k (tgt r α c t k).2 := by
  have st : ∀ {p q}, Tied r α c X p q t → Strip w.1.col X p (plc r α c t p).2 ∧ Strip w.1.col X p (tgt r α c t p).2 := fun T => by
    obtain ⟨a1, a2⟩ := T.aim
    have := T.top
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rcases S.tied with ⟨T, -⟩ | ⟨T, -⟩
  · exact ⟨⟨T.ip, T.iq, T.ne, T.brace.apart⟩, st T, T.sq⟩
  · exact ⟨⟨T.iq, T.ip, T.ne.symm, T.brace.apart.symm⟩, T.sq, st T⟩

theorem UnclearSunk.no_home (S : UnclearSunk r α c b b' l l' g j k X φ t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h, -⟩
  obtain ⟨⟨h1, h2, -, h3⟩, -⟩ := S.pair
  exact h3 ((h j h1).trans (h k h2).symm)

/-- `g` is neither `j` nor `k`. -/
theorem UnclearSunk.apart (S : UnclearSunk r α c b b' l l' g j k X φ t) : g ≠ j ∧ g ≠ k := by
  obtain ⟨-, ⟨-, sj⟩, -, sk⟩ := S.pair
  constructor
  · rintro rfl; linarith [S.aims.2, sj.1]
  · rintro rfl; linarith [S.aims.2, sk.1]

/-- A follower that moves reads a level that is at least `X`. -/
theorem UnclearSunk.level_ge (S : UnclearSunk r α c b b' l l' g j k X φ t) {a : Fin w.1.m} {Y : ℝ} (V : Views w.1.col (plc r α c t) i a Y) : X ≤ Y :=
  S.tied.elim (fun T => T.1.brace.level_ge V) fun T => T.1.brace.level_ge V

/-- Nobody outside, `l` not strictly inside and `l'` on its base column: both leaders are on their base columns. -/
theorem unclear_home (D : Duo r α c e b b' l l') (h1 : 0 ≤ offs b (plc r α c t l).1) (h' : (plc r α c t l').1 = b') (out : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) :
    ∀ β P, Leads (plc r α c t) β P → (plc r α c t P).1 = β := fun β P hP => by
  rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact SevenReturns.offs_inj D.b0 (by rw [offs_base D.b0]; exact le_antisymm (not_lt.1 fun h => out ⟨_, _, hP, h⟩) h1)
  · exact h'

/-- **One event of the state**: the state again, and `g` stays more than `1/4` under its row; or `l'` has left its base outwards. -/
theorem UnclearSunk.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : UnclearSunk r α c b b' l l' g j k X φ t) :
    (UnclearSunk r α c b b' l l' g j k X φ (t + 1) ∧ ((plc r α c t g).2 < rowOf w.1.col X g - 1 / 4 → (plc r α c (t + 1) g).2 < rowOf w.1.col X g - 1 / 4)) ∨ ∃ Y, Off r α c b b' Y l l' g (t + 1) := by
  have D := O.duo
  have hH := S.no_home
  have C := S.flat
  obtain ⟨⟨ij, ik, hjk, -⟩, ⟨sj, sj'⟩, sk, -⟩ := S.pair
  have col : ∀ {k}, Inner w.1.n (plc r α c t k).1 → (plc r α c (t + 1) k).1 = (plc r α c t k).1 := fun hk => D.column (t + 1) hk
  -- the two leaders on their base columns: what `p` and `q` do
  have athome : ∀ {p q}, Tied r α c X p q t → (¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → (plc r α c t l').1 = b') → Tied r α c X p q (t + 1) := fun {p q} T h' => by
    have row : rowOf w.1.col X p ≤ (plc r α c t p).2 := T.aim.1.trans T.aim.2
    by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
    · obtain ⟨β, P, hP, h⟩ := out
      refine T.next D (fun hl => ?_) fun hl => .inl ?_
      · rw [SevenLastInsideOld.out_still O ht T.ip (D.look hl).2.2 hP h]; exact ⟨row, le_rfl⟩
      · rw [SevenLastInsideOld.out_still O ht T.iq (D.look hl).2.2 hP h]
    have home := unclear_home D S.held.1 (h' out) out
    have tm := in_team D out
    refine T.next D (fun hl => ?_) fun hl => ?_
    · exact T.brace.look_firm tm D.even home (fun a Y V => C.level D tm n8 V) (D.look hl).2.2
    · exact (T.brace.look_free tm D.even home (fun a Y V => C.level D tm n8 V) (D.look hl).2.2).imp (fun h => by rw [h]) id
  have depth : X - deep (plc r α c (t + 1)) w.1.col b' j ≤ φ := by
    rw [deep_at D ij]; exact S.depth
  have oj : Own b' (plc r α c (t + 1) j).1 := by rw [col ij]; exact S.oj
  have ok : Own b (plc r α c (t + 1) k).1 := by rw [col ik]; exact S.ok
  -- the follower `g`
  have lost : (∀ i, Inner w.1.n (plc r α c t i).1 → r.Looks t i → SevenLastHomeInStalled.Sees r α c X e i t) →
      ((plc r α c (t + 1) g).2 ≤ rowOf w.1.col X g ∧ (tgt r α c (t + 1) g).2 < rowOf w.1.col X g - 1 / 4) ∧
        ((plc r α c t g).2 < rowOf w.1.col X g - 1 / 4 → (plc r α c (t + 1) g).2 < rowOf w.1.col X g - 1 / 4) := fun rd => by
    obtain ⟨a1, a2⟩ := S.aims
    rcases D.one t g with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · refine ⟨⟨by rw [e1, SevenOver.part_snd]; exact SevenLastHomeInMarks.Reading.mix g0 g1 a1 (by linarith), by rw [e2]; exact a2⟩, fun h => ?_⟩
      rw [e1, SevenOver.part_snd]; exact SevenLastManyEight.mix_lt g0 g1 h a2
    have lk : (plc r α c t g).2 < rowOf w.1.col X g - 1 / 4 := by rw [← e0]; exact a2
    refine ⟨⟨by rw [e1]; exact a1, ?_⟩, fun h => by rw [e1]; exact h⟩
    rcases C.read D n8 S.inn hl (rd g S.inn hl) with h | R
    · exact h.trans_lt lk
    · exact lost_look (k := g) R (fun a Y V => S.level_ge V) (.inl rfl) lk
  rcases S.lead' with ⟨R, rim⟩ | H'
  · -- `l'` is up
    have V : Sight3 r α c (φ + 1 / 3) t :=
      ⟨fun k hk => by linarith [(C.ceil k hk).1, S.high], ⟨g, S.inn, by linarith [S.aims.1, row_deep (w := w) X g, S.high]⟩, ⟨j, k, ij, ik, hjk⟩, ⟨b', l', D.lead' t, R.high.1, R.inn⟩⟩
    obtain ⟨⟨u1, u2⟩, u3, u4⟩ := id R
    have hφ : φ ≤ (plc r α c t l').2 := by linarith
    have rd : ∀ i, Inner w.1.n (plc r α c t i).1 → r.Looks t i → SevenLastHomeInStalled.Sees r α c X e i t := fun i hi hl =>
      up_reads O n8 ht hH (fun k hk => (C.ceil k hk).1) ⟨b', l', D.lead' t, S.high.trans hφ⟩ hi hl
    have C' := C.next D n8 rd
    obtain ⟨L, L'⟩ := lost rd
    have tied : (Tied r α c X j k (t + 1) ∧ w.1.col l ≠ w.1.col j) ∨ (Tied r α c X k j (t + 1) ∧ w.1.col l ≠ w.1.col k) := by
      by_cases h' : (plc r α c t l').1 = b'
      · exact S.tied.imp (fun T => ⟨athome T.1 fun _ => h', T.2⟩) fun T => ⟨athome T.1 fun _ => h', T.2⟩
      have lk : r.Looks t k → (tgt r α c (t + 1) k).2 = (plc r α c t k).2 := fun hl => by
        by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
        · obtain ⟨β, P, hP, h⟩ := out
          rw [SevenLastInsideOld.out_still O ht ik (D.look hl).2.2 hP h]
        · rw [look_beside (in_team D out) D.even (O.no_wait ht) hH (D.lead t) (D.lead' t) S.held.1 h' ⟨ik.foll, S.ok⟩ (D.look hl).2.2]
      have lj : r.Looks t j → (tgt r α c (t + 1) j).2 = (plc r α c t j).2 ∨ (rowOf w.1.col X j ≤ (tgt r α c (t + 1) j).2 ∧ (tgt r α c (t + 1) j).2 ≤ (plc r α c t j).2) := fun hl => by
        by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
        · obtain ⟨β, P, hP, h⟩ := out
          exact .inl (by rw [SevenLastInsideOld.out_still O ht ij (D.look hl).2.2 hP h])
        · have tm := in_team D out
          obtain ⟨f, fj, hf, lf⟩ := C.mate D tm n8
          exact (look_called tm D.even (O.no_wait ht) hH (D.lead t) (D.lead' t) S.held.1 hφ S.high h' hf fj lf ⟨ij.foll, S.oj⟩ S.depth ⟨ik.foll, S.ok⟩
            (fun h => hjk (by rw [h])) sk (D.look hl).2.2).imp (fun h => by rw [h]) id
      rcases S.tied with ⟨T, hc⟩ | ⟨T, hc⟩
      · exact .inl ⟨T.next D (fun hl => (lj hl).elim (fun h => by rw [h]; exact ⟨T.aim.1.trans T.aim.2, le_rfl⟩) id) fun hl => .inl (lk hl), hc⟩
      · refine .inr ⟨T.next D (fun hl => by rw [lk hl]; exact ⟨T.aim.1.trans T.aim.2, le_rfl⟩) fun hl => ?_, hc⟩
        rcases lj hl with h | ⟨h1, h2⟩
        · exact .inl h
        · rcases T.tight with h | ⟨h, -⟩
          · exact .inr ⟨h, by linarith, h2.trans sj.2⟩
          · exact .inl (le_antisymm h2 (h.le.trans h1))
    have held := S.held.next O.symm ht V
    have rim := V.rim D.symm rim
    rcases R.next O ht V with h | ⟨a1, a2, a3⟩ | ⟨-, -, h⟩
    · exact .inl ⟨⟨C', D.inner _ S.inn, L, held, .inl ⟨h, rim⟩, S.high, depth, oj, ok, tied⟩, L'⟩
    · have := row_deep (w := w) X g
      have := S.high
      exact .inr ⟨_, a1, rim, D.inner _ S.inn, ⟨by linarith [L.1], by linarith [L.2]⟩, .inl ⟨rfl, a3⟩⟩
    · exact .inl ⟨⟨C', D.inner _ S.inn, L, held, .inr h, S.high, depth, oj, ok, tied⟩, L'⟩
  · -- both leaders are home or outside
    have base' : ¬ (∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) → (plc r α c t l').1 = b' := fun out =>
      SevenReturns.offs_inj D.b0' (by rw [offs_base D.b0']; exact le_antisymm (not_lt.1 fun h => out ⟨_, _, D.lead' t, h⟩) H'.1)
    have rd : ∀ i, Inner w.1.n (plc r α c t i).1 → r.Looks t i → SevenLastHomeInStalled.Sees r α c X e i t := fun i hi hl => by
      by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
      · obtain ⟨β, P, hP, h⟩ := out
        exact .inl (by rw [SevenLastInsideOld.out_still O ht hi (D.look hl).2.2 hP h])
      · exact .inr ⟨unclear_home D S.held.1 (base' out) out, in_team D out, fun a Y V => by linarith [S.level_ge V]⟩
    obtain ⟨L, L'⟩ := lost rd
    have good : ∀ {β P}, Leads (plc r α c t) β P → Snd w.1.col (plc r α c t) P → r.Looks t P → (tgt r α c (t + 1) P).1 = β := fun {β P} hP hS hl => by
      have out : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1 := by
        rintro ⟨β', P', hP', h⟩
        exact SevenMixed.out_not_snd hP' h (SevenRowGroups.ne_zero D.n5 D.even hP'.1) P hS
      have tm := in_team D out
      have home := unclear_home D S.held.1 (base' out) out
      have ceil : ∀ k, Foll w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ X - 1 := fun k hk => (C.ceil k (inner_of tm hk)).1
      exact S.tied.elim (fun T => T.1.brace.lead_stays tm D.even (O.no_wait ht) home ceil hP (D.look hl).2.2 hS) fun T => T.1.brace.lead_stays tm D.even (O.no_wait ht) home ceil hP (D.look hl).2.2 hS
    exact .inl ⟨⟨C.next D n8 rd, D.inner _ S.inn, L, held_next D.symm hH S.held (good (D.lead t)), .inr (held_next D hH H' (good (D.lead' t))), S.high, depth, oj, ok,
      S.tied.imp (fun T => ⟨athome T.1 base', T.2⟩) fun T => ⟨athome T.1 base', T.2⟩⟩, L'⟩

/-- **`g` more than `1/4` under its row: `l'` has no good view, and each follower beside `j`, `k` and `g` stays where it is when it looks.** -/
theorem UnclearSunk.still (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (S : UnclearSunk r α c b b' l l' g j k X φ t) (L : (plc r α c t g).2 < rowOf w.1.col X g - 1 / 4) :
    ¬ Snd w.1.col (plc r α c t) l' ∧ ∀ f, Inner w.1.n (plc r α c t f).1 → f ≠ k → f ≠ g → r.Looks t f → tgt r α c (t + 1) f = plc r α c t f := by
  have D := O.duo
  by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
  · obtain ⟨β, P, hP, h⟩ := out
    exact ⟨SevenMixed.out_not_snd hP h (SevenRowGroups.ne_zero D.n5 D.even hP.1) l', fun f hf _ _ hl => SevenLastInsideOld.out_still O ht hf (D.look hl).2.2 hP h⟩
  have tm := in_team D out
  obtain ⟨⟨-, ik, -, -⟩, -, sk, -⟩ := S.pair
  have nl : ∀ {f}, Inner w.1.n (plc r α c t f).1 → f ≠ l' := fun hf h => tm.not_foll (D.lead' t) (h ▸ hf.foll)
  have nll : l ≠ l' := fun h => D.ne (tm.lead_base (D.lead t) (h ▸ D.lead' t))
  -- the view of `l'` under a colour `a`
  have snd : (∀ h : Fin w.1.n → Fin w.1.m, (∀ j, h j ∈ palette w.1.col) → (∀ f, f ≠ l' → h f = w.1.col f) → ∀ Ξ,
      ¬ (InService w.1.n (palette w.1.col) (Shown (plc r α c t) h 0) Ξ ∨ InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) h 0) Ξ)) → ¬ Snd w.1.col (plc r α c t) l' := fun no => by
    rintro ⟨a, ha, -, Ξ, h1⟩
    have e1 : Shown (plc r α c t) (fun j => if j = l' then a else w.1.col j) 0 = Finset.univ.image fun j => (plc r α c t j, if j = l' then a else w.1.col j) := by
      unfold Shown; simp only [sub_zero]
    rw [← e1] at h1
    exact no _ (fun j => by show (if j = l' then a else w.1.col j) ∈ _; split_ifs; exacts [ha, mem_palette _ j]) (fun f hf => ite_eq_right hf) Ξ h1
  by_cases h' : (plc r α c t l').1 = b'
  · have home := unclear_home D S.held.1 h' out
    refine ⟨snd fun h hc hf Ξ => ?_, fun f hf fk fg hl => ?_⟩
    · have cf : ∀ f, Foll w.1.n (plc r α c t f).1 → h f = w.1.col f := fun f h => hf f (nl (inner_of tm h))
      rcases S.tied with ⟨T, hue⟩ | ⟨T, hue⟩
      · exact unclear_lead_shut tm D.even home T.brace (D.lead t) (fun β P hP => D.third hP) hue hc cf (hf l nll) S.inn.foll L
      · exact unclear_lead_shut tm D.even home T.brace (D.lead t) (fun β P hP => D.third hP) hue hc cf (hf l nll) S.inn.foll L
    · rcases SevenLastDown.look_why tm D.even hf.foll (D.look hl).2.2 home with h | ⟨a, Y, V, -⟩
      · exact h
      · exfalso
        have h1 := (abs_le.1 (V.others g (Ne.symm fg) S.inn.foll).1).1
        have h2 := S.level_ge V
        unfold gap at h1
        unfold rowOf row at h1 L
        linarith
  · have high : X - 1 / 3 ≤ (plc r α c t l').2 := by
      rcases S.lead' with ⟨R, -⟩ | H'
      · linarith [R.high.1, S.high]
      · exact absurd (SevenReturns.offs_inj D.b0' (by rw [offs_base D.b0']; exact le_antisymm (not_lt.1 fun h => out ⟨_, _, D.lead' t, h⟩) H'.1)) h'
    refine ⟨snd fun h hc hf Ξ => ?_, fun f hf fk fg hl => ?_⟩
    · exact unclear_off_shut (i := l') tm D.even (D.lead t) (D.lead' t) S.held.1 h' high ⟨ik.foll, S.ok⟩ (nl ik) sk hc (fun f h _ => hf f h) S.inn.foll (nl S.inn) L
    · refine (SevenLastBadInside.gate tm (O.no_wait ht) S.no_home hf.foll (D.look hl).2.2).resolve_right ?_
      rintro ⟨h, hc, cf, Ξ, hS⟩
      exact unclear_off_shut tm D.even (D.lead t) (D.lead' t) S.held.1 h' high ⟨ik.foll, S.ok⟩ fk.symm sk hc cf S.inn.foll fg.symm L hS

end event

/-! ## 3. The run -/

section time

open SevenOver (HomeX)
open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenSeenService (halfOf mem_half far)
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
open SevenLastHomeInPerchThree (Up Held Shallow row_deep)
open SevenLastHomeInFallen (Firm Mark firm_other)
open SevenLastHomeInMarks (deep aim_floor)
open SevenLastHomeInUnmarked (Strip Tied Brace hues_of_not_firm)
open SevenLastHomeInShallow (Sits)
open SevenLastHomeInStalled (Flat Close Stuck PerchStuck InPerchStuck HomePerchStuck perch_places lost_ends)
open SevenLastHomeInAllOld (PerchShallow InPerchShallow HomePerchShallow perch_not_allOld perch_ends over_or_homePerchShallow)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' j f g k : Fin w.1.n} {s t T N J : ℕ}

/-- **The state `UnclearSunk` does not last**: `1 + restEpochs J N` epochs, and the start is over. -/
theorem UnclearSunk.ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : UnclearSunk r α c b b' l l' g j k X φ t) (hE : r.EpochsBetween (1 + restEpochs J N) t T) : False := by
  have D := O.duo
  -- `j` itself comes to rest
  have hf := S.pair.1.1
  have fk : j ≠ k := fun h => S.pair.1.2.2.1 (by rw [h])
  have fg := S.apart.1.symm
  have hE : r.EpochsBetween (1 + (1 + (J + (N + 2 + 1) + 1))) t T := epochs_fewer hE (by unfold restEpochs SevenLastAloneAfter.darkEpochs; omega)
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨z, ⟨z', E', hz⟩, hE⟩ := epochs_add 1 hE
  have hz : z' ≤ z := hz
  have hzT := epochs_le hE
  obtain ⟨vg, g1, g2, -, g4, -⟩ := SevenLooseCut.next_look D E g
  obtain ⟨vf, f1, f2, -, f4, f5⟩ := SevenLooseCut.next_look D E' j
  have main : ∀ τ, t ≤ τ → τ ≤ T → (UnclearSunk r α c b b' l l' g j k X φ τ ∧ (vg ≤ τ → (plc r α c τ g).2 < rowOf w.1.col X g - 1 / 4)) ∨ ∃ Y, Off r α c b b' Y l l' g τ := by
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
  have dark : ∀ τ, vf ≤ τ → τ ≤ T → (¬ ∃ H, HomeX (plc r α c τ) H) ∧ ¬ Snd w.1.col (plc r α c τ) l' ∧ (r.Looks τ j → tgt r α c (τ + 1) j = plc r α c τ j) := fun τ h1 h2 => by
    rcases main τ (by omega) h2 with ⟨S', l1⟩ | ⟨Y, F⟩
    · obtain ⟨a1, a2⟩ := S'.still O h2 (l1 (by omega))
      exact ⟨S'.no_home, a1, a2 j (D.inner _ hf) fk fg⟩
    · exact ⟨F.no_home O h2, (F.blind D).not_snd D l', fun hl => ((F.blind D).stay O h2 (F.no_home O h2) (D.inner _ hf)).trans (D.look hl).1⟩
  have rest : ∀ τ, vf ≤ τ → τ ≤ T → plc r α c τ j = tgt r α c u j ∧ tgt r α c τ j = tgt r α c u j := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨f4, f5⟩
    | succ τ hτ ih =>
      intro hT
      obtain ⟨h1, h2⟩ := ih (by omega)
      rcases D.one τ j with ⟨γ, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · exact ⟨by rw [e1, h1, h2]; exact Prod.ext (by rw [SevenOver.part_fst]; ring) (by rw [SevenOver.part_snd]; ring), by rw [e2, h2]⟩
      · exact ⟨by rw [e1, h1], by rw [(dark τ hτ (by omega)).2.2 hl, h1]⟩
  exact SevenLastHomeAlone.blind_over (g := j) (v := vf) (y := (tgt r α c u j).2) O hH hN hJ (D.inner 0 hf) (fun τ h1 h2 => (dark τ h1 h2).1) (fun τ h1 h2 _ => (dark τ h1 h2).2.1)
    (fun τ h1 h2 => by obtain ⟨h3, h4⟩ := rest τ h1 h2; rw [h3, h4]; exact ⟨rfl, rfl⟩) (epochs_earlier (by omega) hE)

/-- **No old target is more than `1/4` under its row for `X`**, in either half: the first half of `Close`. -/
def UnclearNear (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (t : ℕ) : Prop := ∀ g, Inner w.1.n (plc r α c t g).1 → rowOf w.1.col X g - 1 / 4 ≤ (tgt r α c t g).2

/-- **What is left of `Stuck`, a condition on the state at `t`**: there are no two marks off the companions of `j` (`Clear` fails), and every old target is at most `1/4` under its row; or no old target is far under its row (`Close`). -/
def Unclear (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop := (¬ SevenLastHomeInShallow.Clear r α c b j X t ∧ UnclearNear r α c X t) ∨ Close r α c X t

/-- It is part of `Stuck`. -/
theorem Unclear.stuck (h : Unclear r α c b j X t) : Stuck r α c b j X t := h.imp And.left id

/-- In both cases every old target is at most `1/4` under its row. -/
theorem Unclear.near (h : Unclear r α c b j X t) : UnclearNear r α c X t := h.elim And.right fun h g hg => (h g hg).1

/-- **`Perch` at the first last step, `Clear` fails, and one follower `g` has its target more than `1/4` under its row: the state `UnclearSunk` holds at `t`**, for some follower `k` of the half of `l` that rests on its row. -/
theorem unclear_sunk_of_perch (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (no : ¬ SevenLastHomeInShallow.Clear r α c b j X t) (hg : Inner w.1.n (plc r α c t g).1) (lg : (tgt r α c t g).2 < rowOf w.1.col X g - 1 / 4) :
    ∃ k φ, UnclearSunk r α c b b' l l' g j k X φ t := by
  have D := O.duo
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  obtain ⟨sink, low, j1, j2⟩ := perch_places O n8 hH hN K st first hE h
  -- a follower of the half of `l` at rest on its row
  obtain ⟨k, hk, hz⟩ : ∃ k ∈ halfOf (plc r α c t) b, rowOf w.1.col X k ≤ (tgt r α c t k).2 := by
    by_contra hn
    push Not at hn
    exact perch_not_allOld O n8 hH hN K st first hE h hn
  obtain ⟨fj, oj⟩ := mem_half.1 h.mem
  obtain ⟨fk, ok⟩ := mem_half.1 hk
  have ij := inner_of tm fj
  have ik := inner_of tm fk
  obtain ⟨c1, c2⟩ := h.rows k hk
  have yk : (plc r α c t k).2 = rowOf w.1.col X k := by unfold gap at c1; linarith
  have zk : (tgt r α c t k).2 = rowOf w.1.col X k := le_antisymm ((sink k ik).trans yk.le) hz
  have sj := sink j ij
  have gj : g ≠ j := by rintro rfl; linarith
  -- the followers
  have rows : ∀ k, Inner w.1.n (plc r α c t k).1 → k ≠ j → Sits r α c X k t := fun k hk kj => ⟨low k hk kj, (sink k hk).trans (low k hk kj)⟩
  have ceil : ∀ k, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ X - 1 := fun k hk => by
    have h1 := row_deep (w := w) X k
    by_cases kj : k = j
    · rw [kj] at h1 ⊢; linarith
    · linarith [low k hk kj]
  have jb : ∀ k, Own b (plc r α c t k).1 → k ≠ j := fun k ok hk => by
    rw [hk] at ok; exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol fj) ok oj)
  have C : Flat r α c b b' l l' j X t := ⟨fun k hk => ⟨ceil k hk, (sink k hk).trans (ceil k hk)⟩, fun k hk ok => .inl (rows k hk (jb k ok)), fun k hk _ kj => .inl (rows k hk kj)⟩
  -- the leaders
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
  refine ⟨k, X - deep (plc r α c t) w.1.col b' j, C, hg, ⟨low g hg gj, lg⟩, ⟨o.ge, h.aim⟩, .inl ⟨up, fun h => by linarith⟩, by linarith, le_rfl, oj, ok, ?_⟩
  have qk : Strip w.1.col X k (plc r α c t k).2 ∧ Strip w.1.col X k (tgt r α c t k).2 := by
    rw [yk, zk]; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  by_cases F : Firm (plc r α c t) w.1.col j
  · by_cases Fk : Firm (plc r α c t) w.1.col k
    · -- two marks
      exact absurd ⟨j, k, ⟨ij, ⟨by linarith, j2⟩, ⟨j1.le, by linarith⟩, F⟩, ⟨ik, ⟨yk.ge, by linarith⟩, ⟨hz, by linarith⟩, Fk⟩, c2.symm, .inl rfl, ok⟩ no
    have hc : w.1.col k = w.1.col l := by_contra fun hc => Fk (firm_other D tm fk ok hc)
    refine .inl ⟨⟨ij, ik, c2.symm, F, fun β P hP ho => ?_, by linarith, ⟨by linarith, by linarith⟩, qk, .inr ⟨yk, zk⟩⟩, by rw [← hc]; exact c2⟩
    rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← hc]; exact c2
    · exact absurd oj ho
  · obtain ⟨e1, e2, -⟩ := hues_of_not_firm D tm h F
    refine .inr ⟨⟨ik, ij, c2, firm_other D tm fk ok (by rw [e2]; exact c2), fun β P hP ho => ?_, by linarith, ⟨hz, sink k ik⟩, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, .inl yk⟩,
      by rw [e2]; exact c2.symm⟩
    rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd ok ho
    · rw [e1]; exact c2.symm

/-- **`Perch`, `Clear` fails, and one follower, of either half, has its target more than `1/4` under its row: impossible in a run that is not over up to `T`.**  Nothing is assumed on two marks, nor on colours. -/
theorem unclear_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (no : ¬ SevenLastHomeInShallow.Clear r α c b j X t) (far : ¬ UnclearNear r α c X t) : False := by
  unfold UnclearNear at far
  push Not at far
  obtain ⟨g, hg, lg⟩ := far
  obtain ⟨k, φ, S⟩ := unclear_sunk_of_perch O n8 hH hN K st first hE home home' inw h no hg lg
  exact S.ends O n8 hH hN hJ hE'

/-- **A state `UnclearSunk` with both leaders on their base columns is not over**: no waiting line, no homecoming, and not clean, since no level fits as soon as `g` has arrived. -/
theorem UnclearSunk.not_over (D : Duo r α c e b b' l l') (S : UnclearSunk r α c b b' l l' g j k X φ t) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') : ¬ Over r α c t := by
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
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
    have hm : ∀ β P, Leads x β P → (x P).1 = β := fun β P hP => by
      rw [x1]
      rcases D.third (ld hP) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [home, home']
    have hl : Leads x b l := ⟨(D.lead t).1, by rw [x1]; exact (D.lead t).2⟩
    obtain ⟨gj, gk⟩ := S.apart
    have br : ∀ {p q}, p ≠ g → q ≠ g → Brace (plc r α c t) w.1.col X p q → Brace x w.1.col X p q := fun {p q} pg qg M =>
      ⟨by rw [x1]; exact M.fp, by rw [x1]; exact M.fq, M.ne, fun β P hP h1 h2 => by
        rw [x1] at h2
        obtain ⟨k', a1, a2, a3⟩ := M.firm β P (ld hP) h1 h2
        exact ⟨k', by rw [x1]; exact a1, a2, by rw [x1, x1]; exact a3⟩, fun β P hP h => by rw [x1] at h; exact M.opp β P (ld hP) h, by rw [xo pg]; exact M.bp, by rw [xo qg]; exact M.sq,
        by rw [xo pg, xo qg]; exact M.tight⟩
    obtain ⟨Ξ, h3⟩ := h1
    have h3 : InService w.1.n (palette w.1.col) (Shown x w.1.col 0) Ξ ∨ InFinal w.1.n (palette w.1.col) (Shown x w.1.col 0) Ξ := by rw [← h2]; exact h3
    have fg : Foll w.1.n (x g).1 := by rw [x1]; exact S.inn.foll
    have lg : (x g).2 < rowOf w.1.col X g - 1 / 4 := by rw [xg]; exact S.aims.2
    rcases S.tied with ⟨T, hue⟩ | ⟨T, hue⟩
    · exact unclear_lead_shut tm' D.even hm (br gj.symm gk.symm T.brace) hl (fun β P hP => D.third (ld hP)) hue (fun j => mem_palette _ j) (fun _ _ => rfl) rfl fg lg h3
    · exact unclear_lead_shut tm' D.even hm (br gk.symm gj.symm T.brace) hl (fun β P hP => D.third (ld hP)) hue (fun j => mem_palette _ j) (fun _ _ => rfl) rfl fg lg h3
  · have h1 := (h b' l' (D.lead' t)).1.1
    have h1 : offs b' (plc r α c t l').1 = 2 / 5 := h1
    rw [home', offs_base D.b0'] at h1; norm_num at h1
  · exact S.no_home (SevenMixed.home_x.1 ⟨H', h⟩)

/-! ## 4. What is left -/

/-- **What is left of `Perch`, a condition on the state at `t` only**: some companion of `j` is shallow, and `Unclear`. -/
def PerchUnclear (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop := Shallow r α c b' j X t ∧ Unclear r α c b j X t

/-- It is part of the residual of 7936. -/
theorem PerchUnclear.stuck (h : PerchUnclear r α c b b' j X t) : PerchStuck r α c b b' l l' j X t T := ⟨.inl h.1, fun _ => h.2.stuck⟩

/-- It is part of the residual of 7935. -/
theorem PerchUnclear.shallow (D : Duo r α c e b b' l l') (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : PerchUnclear r α c b b' j X t) : PerchShallow r α c b b' l j X t :=
  ⟨h.1, h.2.stuck.stalled D home home'⟩

/-- **`Perch` ends unless it is `PerchUnclear`**: else it is impossible in a run that is not over up to `T`. -/
theorem perch_unclear_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) : PerchUnclear r α c b b' j X t := by
  refine ⟨(perch_ends O n8 hH hN hJ K st first hE hE' home home' inw h).1, by_contra fun no => ?_⟩
  obtain ⟨n1, n2⟩ := not_or.1 no
  by_cases cl : SevenLastHomeInShallow.Clear r α c b j X t
  · exact lost_ends O n8 hH hN hJ K st first hE hE' home home' inw h fun h' => h'.elim (fun h => h cl) n2
  · exact unclear_ends O n8 hH hN hJ K st first hE hE' home home' inw h cl fun h => n1 ⟨cl, h⟩

/-- **`Perch` at a first last step: over in time or `PerchUnclear`**, every even `n ≥ 8`, any number of colours. -/
theorem over_or_perchUnclear (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) :
    (∃ v ≤ T, Over r α c v) ∨ PerchUnclear r α c b b' j X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  · exact .inr (perch_unclear_ends ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩ n8 hH hN hJ K st first hE hE' home home' inw h)

/-- **What is left with the target of `l'` strictly inside**: a foreign colour is read; or none is read, `n = 8`, there are three colours or more, and the state is `Perch` with `PerchUnclear`. -/
structure InPerchUnclear (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InPerchMany r α c b b' l l' X t
  why : Foreign r α c X t ∨ (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ 3 ≤ (palette w.1.col).card ∧ Early r α c b b' t ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchUnclear r α c b b' j X t)

/-- **The residual of this file**, for the leader `l'` whose target is off its base column; a condition on the state at `t`. -/
def HomePerchUnclear (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InPerchUnclear r α c b b' l l' X t)

/-- It is part of `HomePerchStuck`. -/
theorem HomePerchUnclear.stuck (h : HomePerchUnclear r α c b b' l l' t) : HomePerchStuck r α c b b' l l' t T := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, h5, h6⟩⟩⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr ⟨h, .inl h1⟩⟩, ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, h5, h6.stuck⟩⟩⟩]

/-- It is part of `HomePerchShallow`. -/
theorem HomePerchUnclear.shallow (D : Duo r α c e b b' l l') (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : HomePerchUnclear r α c b b' l l' t) : HomePerchShallow r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, h5, h6⟩⟩⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr ⟨h, .inl h1⟩⟩, ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, h5, h6.shallow D home home'⟩⟩⟩]

/-- `HomePerchShallow` at the first last step: over in time or `HomePerchUnclear`. -/
theorem over_or_unclear (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : HomePerchShallow r α c b b' l l' t) : (∃ v ≤ T, Over r α c v) ∨ HomePerchUnclear r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, hP, -⟩⟩⟩ := h
  · exact .inr ⟨X, R, .inl h⟩
  · exact .inr ⟨X, R, .inr ⟨h, .inl h1⟩⟩
  · exact (over_or_perchUnclear D n8 hF hH hN hJ K st first hE hE' home home' h.old.old.old.old.old.old.old.old.old.inw hP).imp id fun h5 => ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, hP, h5⟩⟩⟩

/-- **Case B with both leaders home, the residual with `PerchUnclear` for `PerchShallow` and `PerchStuck`.** -/
theorem over_or_homePerchUnclear (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchUnclear r α c b b' l l' t ∨ HomePerchUnclear r α c b' b l' l t := by
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have E2 : r.EpochsBetween (1 + restEpochs J N) t T :=
    epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs SevenLastHomeFar.outEpochs restEpochs; omega)
  rcases over_or_homePerchShallow D n8 hF hH hN hJ K st first St home home' off hE with h | h | h
  · exact .inl h
  · exact (over_or_unclear D n8 hF hH hN hJ K st first E1 E2 home home' h).imp id .inl
  · exact (over_or_unclear D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first E1 E2 home' home h).imp id .inr

end time

end SevenLastHomeInPerchUnclear

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
