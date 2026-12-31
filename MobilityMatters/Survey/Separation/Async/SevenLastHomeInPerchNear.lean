module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInPerchClose
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInPerchUnclear

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: `Perch` without `Clear` is over in time if one old target is under its row at all

Hub task 7986, after 7957 (`SevenLastHomeInPerchClose.lean`) and 7958 (`SevenLastHomeInPerchUnclear.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: one residual in place of two, and a smaller one.  `Perch` is **not** removed.

**The state.**  `Perch` (`SevenLastHomeInTop.Perch`) at the first last step `t` after a rest: both leaders are on their base columns, `l'` at the height `X` that is read, with a target strictly inside; `j` is the farthest follower of the half of `l'`, `0` to `1/4` above its row, and the others of this half are its *companions*.  *Row* means the row under `X`.  The followers of the half of `l` are on their rows, and none has the colour of `j`.
`Clear` (`SevenLastHomeInShallow`) says that there are two *marks* of different colours, one in the half of `l`, the other one there too or `j`; a mark is `0` to `1/4` above its row, with its target, and the leader of its own half cannot call it down (it is *firm*).
7957 left `PerchCaught`: `Clear` fails, or `Snug`.  7958 left `PerchUnclear`: `Clear` fails and all old targets are at most `1/4` under their rows, or `Close`.

## Results, every even `n ≥ 8`, any number of colours, every scheduler

* **`near_ends`**: `Perch` at `t`, `Clear` fails, and **one** old target, of either half, is under its row **at all**: the start is over in time.  The bound `1/4` of 7958 is not needed.
* **`near_firm_ends`**: `Perch` at `t`, `Clear` fails and `j` is firm: the start is over in time, wherever the old targets are.
* **`NearCalm`**, what is left when `Clear` fails (`near_calm_of`): `l` and `l'` have the colour of `j`, no other follower has it, **every follower but `j` is at rest exactly on its row**, the target of `j` is not under its row, and the half of `l` has one colour.
* **`PerchNear`**, the joined residual, a condition on the state at `t` only: some companion is shallow, and `Clear` with `Snug`, or `NearCalm`.  In both cases `Snug` holds (`PerchNear.snug`).  It is part of `PerchCaught` (`PerchNear.caught`) **and** of `PerchUnclear` (`PerchNear.unclear`).
* **`over_or_homePerchNear`** puts it into the residual of case B, with the shared time bound `crestEpochs`.  `HomePerchNear.caught`, `HomePerchNear.unclear`: it is part of both old ones.

## Why

* **`j` firm.**  A follower of the half of `l` that rests on its row has the colour of `l` and is the closest one of this colour, else `Clear` would hold.  So at most one, `k`, rests.  The half has three followers or more, so some `g` has its target under its row; it has another colour than `l`, or `k` covers it.  Then `l'` is blind once `g` has arrived: `g` fits no level from `X` on, and under a level below `X` the follower `j` would call `l`, which has another colour.
* **`j` not firm.**  Then `l`, `l'` and `j` share a colour that no other follower has.  So a follower `g` under its row has another colour than the leader of its half, and the other leader sees that.  The followers `k` that rest in the half of `l` stay exactly on their rows.
  * *`g` in the half of `l'`*: `l` is blind.  A level below `X` would make `k` call `l'`, which has another colour.
  * *Two such followers in the half of `l`*: `l` is blind, for both would be the closest one to the base of `l` (`near_two_shut`).
  * *Exactly one in the half of `l`*: two others rest there, and `l'` is blind, for under a level below `X` both would be the closest one to the base of `l'` (`near_pair_shut`).
* **While `l'` is off its base column** a follower `k` exactly on its row fixes the level at `X`, and `g` excludes it (`near_off_shut`).  `k` is there: as long as `l'` has not left its base column nobody has a view, `j` being strictly above its row (`near_frozen`); then `l'` is off the column; and it comes back only with a target that is not strictly inside (`near_comes_back`).
* A leader that is blind for ever beside a follower at rest (`j`) ends the start (`SevenLastHomeAlone.blind_over`).

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), and `ht` is `t ≤ T`.  *Bounds'* are `hH : Low` (at the start no leader is more than `H` over a robot) and `hN` (a lower bound for `N`); *Bounds* are also `hJ` (a lower bound for `J`).
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Inside* is `inw` (the target of `l'` is strictly inside).  *Exit* is `hE` with `SevenLooseReturn.outEpochs N` epochs from `t` to `T`; *Blind time* is `hE'` with `1 + restEpochs J N` epochs.
*Team* is `tm : Team` with `ho` (`n` even) where it is given.  *Colours* is `cf` (the view shows the followers with their own colours).  *Core* is `S : NearCore`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homePerchNear`** | Duo, `8 ≤ n`, `hF : IsFrame`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` with `crestEpochs` | PROVED: over in time, or `HomePerchNear` for one of the two leaders |
| `over_or_near` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, Exit, Blind time, Home, `h : HomePerchShallow` | PROVED: over in time, or `HomePerchNear` |
| **`over_or_perchNear`** | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, Exit, Blind time, Home, Inside, `h : Perch` | PROVED: over in time, or `PerchNear` |
| `perch_near_ends` | Open, `8 ≤ n`, Bounds, Rooted, Exit, Blind time, Home, Inside, `h : Perch` | PROVED: `PerchNear` |
| **`near_calm_of`** | Open, `8 ≤ n`, Bounds, Rooted, Exit, Blind time, Home, Inside, `h : Perch`, `no` (not `Clear`) | PROVED: `NearCalm` |
| **`near_ends`** | the same, `hg`, `lg` (the target of the follower `g` is under its row) | PROVED: impossible, so the start is over by `T` |
| **`near_firm_ends`** | as `near_calm_of`, `F` (`j` is firm) | PROVED: impossible, so the start is over by `T` |
| `HomePerchNear.caught`, `HomePerchNear.unclear`; `PerchNear.caught`, `PerchNear.unclear` | `h` (the state) | PROVED: `HomePerchCaught`, `HomePerchUnclear`; `PerchCaught`, `PerchUnclear` |
| `PerchNear.snug`, `NearCalm.snug` | `h` (the state) | PROVED: `Snug` |
| `near_core_of_perch` | Open, `8 ≤ n`, Bounds', Rooted, Exit, Home, Inside, `h : Perch`, `no`, `hk`, `hz` (`k` in the half of `l` has its target not under its row) | PROVED: `NearCore` at `t`; and if `j` is firm, `k` is not |
| **`near_run`** | Open, `8 ≤ n`, Bounds, Blind time, `ho` (`o` is a leader), Core for `k` and for `k₂` at `t`, `A` (each `g` of `G` is not `j`, and `NearLow`), `hG` (`G` is not empty), `bl` (`o` has no good view in such states when all of `G` are under their rows) | PROVED: impossible, so the start is over by `T` |
| `NearCore.blind` | Duo, Core, `hg`, `lg` (`g` is under its row), `ho`, `hi`, `lo` (what fits no view of `o` with a level from `X` on, and no final phase below `X`) | PROVED, one view: not good |
| `NearCore.stay` | Open, `ht`, Core, `L : NearLow`, `gj` (`g` is not `j`), `lg`, `hl` (`j` looks) | PROVED, one look: `j` stays |
| **`NearCore.next`** | Open, `8 ≤ n`, `ht`, Core | PROVED, one event: the state again, or `l'` is outside (`Off`) |
| `NearLow.next` | Open, `8 ≤ n`, `ht`, Core, `L : NearLow` | PROVED, one event: low again, and it stays under its row |
| `NearCore.sees` | Open, `8 ≤ n`, `ht`, Core | PROVED, what a follower reads |
| `NearCore.pair`, `NearCore.no_home`, `NearCore.level_ge`, `NearCore.exact` | Core; for the third a view `V`, for the fourth `h` (`l'` is strictly inside, or its target is) | PROVED, one state |
| `near_exact` | Duo, `S : Tied`, `h` (`p` is exactly on its row) | PROVED, one event: it stays there |
| `near_comes_back` | Duo, `h0`, `h1`, `h2` (`l'` is strictly inside at `t` and on its base column at `t + 1`) | PROVED: its target is not strictly inside |
| `near_base` | Duo, `H'` (`l'` is not strictly inside), `out` (no leader is outside) | PROVED, one state |
| `near_why_at` | Duo, `hg`, `W : NearWhy` | PROVED: it does not change |
| `near_frozen` | `M : Brace`, `up` (`p` is strictly above its row), `V : Views` at `Y`, `hY : Y ≤ X` | PROVED: impossible |
| `near_look` | Team, `R : Reading`, `hY` (each level it can read is at least `X`), `hg`, `W : NearWhy`, `lg` | PROVED, one look: `g` stays under its row |
| `near_views` | Team, `V : Views` at `Y`, `hY : X ≤ Y`, `gi`, `ki` (`g` and `k` do not look), `hg`, `W : NearWhy`, `lg` | PROVED: impossible |
| **`near_pair_shut`** | Team, `hX` (the level is below `X`), Colours, `ne`, `hk`, `hk'`, `ak`, `ak'` (two followers at their rows or above), `uniq` (the leader of the other half is the same one for both) | PROVED, one view: no final phase |
| `near_above_shut` | `hX` (the level is below `X`), Colours, `hf`, `af` (a follower at its row or above), `opp` (the leader of the other half is shown with another colour) | PROVED, one view: no final phase |
| **`near_two_shut`** | Team, `hX` (the level is at least `X`), Colours, `hb`, `ne`, `hg`, `hf`, `lg`, `lf` (two followers of one half under their rows) | PROVED, one view: it does not fit |
| **`near_off_shut`** | Team, `hl`, `hl'` (the leaders), `held` (`l` is not strictly inside), `off'`, `high` (`l'` is off its base column, at `X - 1/3` or higher), `hk`, `ki`, `sk` (`k` in the half of `l`, exactly on its row, does not look), `hc` (present colours), Colours for the followers that do not look, `hg`, `gi`, `lg` (`g` under its row does not look) | PROVED, one view: it does not fit |
| `NearWhy`, `NearCore`, `NearLow`, `NearCalm`, `PerchNear`, `InPerchNear`, `HomePerchNear` | | DEFINED |

No computation and no simulation was made for this file (0 CPU-minutes).  `NearCore.next` follows the proof of `SevenLastHomeInPerchUnclear.UnclearSunk.next`, without its low follower and with a sharper condition on `k`; `near_off_shut` and `near_run` follow `unclear_off_shut` and `UnclearSunk.ends` there.

## Not covered here

* **`PerchNear`**: not shown to end, nor to be impossible, and no run that is never over is given.  Its two cases are open:
  * *`NearCalm`* (`Clear` fails and no old target is under its row): the leaders still have old moves, `l'` strictly inwards, and `j` is above its row.  By hand only: `l'` need not be blind, since it can come to the signal point of `j`, and another argument is needed.
  * *`Clear` with `Snug`*, as 7957 left it: at most one follower of each half has its target under its row, by at most `1/4`, and it truly calls the leader of its half.  Item (3) of the task; nothing is proved here for it.
* **Whether an admitted run reaches `PerchNear`, or a state that is taken out here**: not treated.  `SevenLastHomeInPerchReach.lean` (7956) gives a run that reaches `Perch`; it is not checked here on which side it falls.  It is not proved that a state taken out here is not over at `t`, and strictness of the two inclusions has no witness in Lean.
* **A foreign colour is read** (`Foreign`), and **the target of `l'` outside** (`OutRest`): kept in `HomePerchNear` as they are.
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

namespace SevenLastHomeInPerchNear

/-! ## 1. One view -/

section view

open SevenLastFalls (Views)
open SevenLastBadInside (Shown svc_foll)
open SevenLastHomeInPerchThree (lead_le)
open SevenLastHomeInUnmarked (Brace own_colour)
open SevenLastHomeInStalled (Cover lost_shut lost_look)
open SevenLastHomeInPerchClose (Strange strange_shut strange_views strange_look under_service)
open SevenLastHomeInTop (calls_of)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {a : Fin m} {f g i k k' l l' p q : Fin n} {b b' β v X Y Ξ : ℝ} {z : ℝ × ℝ}

/-- **Why a follower `g` under its row stays there**: it has another colour than the leader of its half, or `k` covers it. -/
def NearWhy (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (g k : Fin n) : Prop := (∃ β P, Strange x col g β P) ∨ Cover x col g k

/-- **`l'` is off its base column, at `X - 1/3` or higher, `l` is not strictly inside, and a follower `k` of the half of `l` is exactly on its row for `X`: a view of a robot beside `k` and `g` does not fit**, if `g` is under its row at all.  For `k` fixes the level of the view at `X`. -/
theorem near_off_shut (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (hl' : Leads x b' l') (held : 0 ≤ offs b (x l).1) (off' : (x l').1 ≠ b') (high : X - 1 / 3 ≤ (x l').2)
    (hk : Foll n (x k).1 ∧ Own b (x k).1) (ki : k ≠ i) (sk : (x k).2 = rowOf col X k) (hc : ∀ j, c j ∈ palette col) (cf : ∀ f, f ≠ i → Foll n (x f).1 → c f = col f)
    (hg : Foll n (x g).1) (gi : g ≠ i) (lg : (x g).2 < rowOf col X g) : ¬ (InService n (palette col) (Shown x c v) Ξ ∨ InFinal n (palette col) (Shown x c v) Ξ) := by
  intro hS
  have l1 := lead_le tm ho hl' hc hS
  have rk1 := SevenLastBadInside.rank_ge col k
  suffices h : (x k).2 = rowOf col (Ξ + v) k ∧ rowOf col (Ξ + v) g ≤ (x g).2 by
    obtain ⟨h1, h2⟩ := h
    unfold rowOf row at h1 h2 sk lg
    linarith
  rcases hS with hI | hI
  · constructor
    · rcases svc_foll (cf k ki hk.1) hk.1 hI with h | h | ⟨β, P, hP, op, h, -⟩
      · unfold rowOf row at sk; linarith
      · exact h
      · exfalso
        obtain rfl := own_unique hl.1 hP.1 (tm.onCol hk.1) hk.2 op
        obtain rfl := tm.lead_one hl hP
        have h1 := (SevenRowGroups.sig_point (Ξ := Ξ + v) tm.n5 ho hl.1 (tm.onCol hk.1) op hk.1 (rk_pos (mem_palette col k)) (rk_le _ _)).1
        have h : x l = sig n (palette col).card b (Ξ + v) (x k).1 (rk (palette col) (col k)) := h
        rw [← h] at h1
        exact absurd held (not_le.2 h1)
    · have rg := SevenLastBadInside.rank_ge col g
      rcases svc_foll (cf g gi hg) hg hI with h | h | ⟨-, -, -, -, -, h, -⟩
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

/-- **Two followers of one half under their rows for `X` fit no level from `X` on**, whatever colours the leaders are shown with: both would be the closest one to one base. -/
theorem near_two_shut (tm : Team x col e) (ho : ¬ Odd n) (hX : X ≤ Ξ + v) (cf : ∀ f, Foll n (x f).1 → c f = col f) (hb : Base n β) (ne : g ≠ f) (hg : Foll n (x g).1 ∧ Own β (x g).1)
    (hf : Foll n (x f).1 ∧ Own β (x f).1) (lg : (x g).2 < rowOf col X g) (lf : (x f).2 < rowOf col X f) : ¬ (InService n (palette col) (Shown x c v) Ξ ∨ InFinal n (palette col) (Shown x c v) Ξ) := by
  rintro (hI | hI)
  · exact under_service hX hg.1 (cf g hg.1) lg hI
  have neg : ∀ {h}, (x h).2 < rowOf col X h → gap col x (Ξ + v) h < 0 := fun lh => by unfold gap rowOf row; unfold rowOf row at lh; linarith
  obtain ⟨-, one, ⟨β₁, P₁, h1, -, c1, w1⟩, -⟩ := calls_of cf hI hg.1 (neg lg).ne
  obtain ⟨-, -, ⟨β₂, P₂, h2, -, c2, w2⟩, -⟩ := calls_of cf hI hf.1 (neg lf).ne
  have same := one f hf.1 (neg lf).ne
  have o1 : Own β₁ (x g).1 := w1.elim And.right fun h => absurd h.1 (not_lt.2 (neg lg).le)
  have o2 : Own β₂ (x f).1 := w2.elim And.right fun h => absurd h.1 (not_lt.2 (neg lf).le)
  obtain rfl := own_unique hb h1.1 (tm.onCol hg.1) hg.2 o1
  obtain rfl := own_unique hb h2.1 (tm.onCol hf.1) hf.2 o2
  exact ne (SevenHaltSix.only_one tm ho hb hg.1 hf.1 (c1 f hf.1 same) (c2 g hg.1 same.symm))

/-- **A follower at its row for `X` or above fits no final phase under a level below `X`**, if the leader of the other half is shown with another colour. -/
theorem near_above_shut (hX : Ξ + v < X) (cf : ∀ f, Foll n (x f).1 → c f = col f) (hf : Foll n (x f).1) (af : rowOf col X f ≤ (x f).2) (opp : ∀ β P, Leads x β P → ¬ Own β (x f).1 → c P ≠ col f) :
    ¬ InFinal n (palette col) (Shown x c v) Ξ := fun hI => by
  have pos : 0 < gap col x (Ξ + v) f := by unfold gap rowOf row; unfold rowOf row at af; linarith
  obtain ⟨-, -, ⟨β, P, hP, hc, -, hw⟩, -⟩ := calls_of cf hI hf pos.ne'
  rcases hw with ⟨h, -⟩ | ⟨-, h⟩
  · linarith
  · exact opp β P hP h hc

/-- **Two followers of one half at their rows for `X` or above fit no final phase under a level below `X`**, whatever colours the leaders are shown with: both would call the leader of the other half as the closest one. -/
theorem near_pair_shut (tm : Team x col e) (ho : ¬ Odd n) (hX : Ξ + v < X) (cf : ∀ f, Foll n (x f).1 → c f = col f) (ne : k ≠ k') (hk : Foll n (x k).1) (hk' : Foll n (x k').1)
    (ak : rowOf col X k ≤ (x k).2) (ak' : rowOf col X k' ≤ (x k').2) (uniq : ∀ β P β' P', Leads x β P → Leads x β' P' → ¬ Own β (x k).1 → ¬ Own β' (x k').1 → β = β') :
    ¬ InFinal n (palette col) (Shown x c v) Ξ := fun hI => by
  have pos : ∀ {h}, rowOf col X h ≤ (x h).2 → 0 < gap col x (Ξ + v) h := fun lh => by unfold gap rowOf row; unfold rowOf row at lh; linarith
  obtain ⟨-, one, ⟨β₁, P₁, h1, -, c1, w1⟩, -⟩ := calls_of cf hI hk (pos ak).ne'
  obtain ⟨-, -, ⟨β₂, P₂, h2, -, c2, w2⟩, -⟩ := calls_of cf hI hk' (pos ak').ne'
  have same := one k' hk' (pos ak').ne'
  have o1 : ¬ Own β₁ (x k).1 := w1.elim (fun h => absurd h.1 (not_lt.2 (pos ak).le)) And.right
  have o2 : ¬ Own β₂ (x k').1 := w2.elim (fun h => absurd h.1 (not_lt.2 (pos ak').le)) And.right
  obtain rfl := uniq β₁ P₁ β₂ P₂ h1 h2 o1 o2
  exact ne (SevenHaltSix.only_one tm ho h1.1 hk hk' (c1 k' hk' same) (c2 k hk same.symm))

/-- No robot beside `g` and `k` reads a level from `X` on, if `g` is under its row. -/
theorem near_views (tm : Team x col e) (V : Views col x i a Y) (hY : X ≤ Y) (gi : g ≠ i) (ki : k ≠ i) (hg : Foll n (x g).1) (W : NearWhy x col g k) (lg : (x g).2 < rowOf col X g) : False := by
  rcases W with ⟨β, P, S⟩ | ⟨C1, C2, C3⟩
  · exact strange_views tm V hY gi hg S lg
  have neg : gap col x Y g < 0 := by unfold gap rowOf row; unfold rowOf row at lg; linarith
  obtain ⟨β', P', hP', -, hw, cl, -⟩ := (V.others g gi hg).2 neg.ne
  rcases hw with ⟨-, hw⟩ | ⟨hw, -⟩
  · exact absurd (cl k ki C1.foll C2) (not_le.2 (C3 β' hP'.1 hw))
  · linarith

/-- A follower `g` under its row stays there when it looks and reads the level `X`. -/
theorem near_look (tm : Team x col e) (R : SevenLastHomeInMarks.Reading x col g X z) (hY : ∀ a Y, Views col x g a Y → X ≤ Y) (hg : Foll n (x g).1) (W : NearWhy x col g k) (lg : (x g).2 < rowOf col X g) : z.2 < rowOf col X g := by
  rcases W with ⟨β, P, S⟩ | C
  · exact strange_look tm R hY hg S lg
  · have h := lost_look (d := 0) R hY (.inr ⟨rfl, C⟩) (by linarith)
    linarith

/-- **While the firm follower `p` of a `Brace` is strictly above its row, no follower has a view at all** (no level above `X` being read): `p` would call the leader of the other half, which has another colour. -/
theorem near_frozen (M : Brace x col X p q) (up : rowOf col X p < (x p).2) (V : Views col x i a Y) (hY : Y ≤ X) : False := by
  obtain rfl := le_antisymm hY (M.level_ge V)
  by_cases h : p = i
  · subst h
    obtain rfl := own_colour V.mem ⟨by linarith, M.bp.2⟩ V.own.1
    have pos : 0 < (x p).2 - row Y (rk (palette col) (col p)) := sub_pos.2 up
    obtain ⟨β, P, hP, hPc, tw, -⟩ := V.own.2 pos.ne'
    rcases tw with ⟨h, -⟩ | ⟨-, h⟩
    · linarith
    · exact M.opp β P hP h hPc
  · exact absurd (M.not_above V h) (not_le.2 up)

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
open SevenLastHomeInStalled (Flat Cover in_team)
open SevenLastHomeInPerchClose (Strange strange_at)
open SevenLastHomeInPerchUnclear (unclear_home)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k k₂ o p q : Fin w.1.n} {s : Prop} {t T : ℕ}

/-- **The state that is followed, without a low follower**: the followers are `Flat`; `l` is not strictly inside; `l'` is up at `φ`, not lower than the signal point of `j` under `X`, or not strictly inside either; `j` in the half of `l'` and `k` in the one of `l` are `Tied`.
`s` says which one is firm.  If it is `j`: `k` rests exactly on its row until `l'` has come back, and `j` is strictly above its row as long as `l'` has not left its base column.  If it is `k`: `k` is exactly on its row. -/
structure NearCore (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j k : Fin w.1.n) (s : Prop) (X φ : ℝ) (t : ℕ) : Prop where
  flat : Flat r α c b b' l l' j X t
  held : Held r α c b l t
  lead' : (Up r α c b' (φ + 1 / 3) l' t ∧ (2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1)) ∨ Held r α c b' l' t
  high : X - 1 / 3 ≤ φ
  depth : X - deep (plc r α c t) w.1.col b' j ≤ φ
  oj : Own b' (plc r α c t j).1
  ok : Own b (plc r α c t k).1
  tied : (s ∧ Tied r α c X j k t ∧ (Held r α c b' l' t ∨ (((plc r α c t k).2 = rowOf w.1.col X k ∧ (tgt r α c t k).2 = rowOf w.1.col X k) ∧
      ((plc r α c t l').1 = b' → rowOf w.1.col X j < (plc r α c t j).2 ∧ rowOf w.1.col X j < (tgt r α c t j).2)))) ∨
    (¬ s ∧ Tied r α c X k j t ∧ (plc r α c t k).2 = rowOf w.1.col X k)

theorem NearCore.pair (S : NearCore r α c b b' l l' j k s X φ t) :
    (Inner w.1.n (plc r α c t j).1 ∧ Inner w.1.n (plc r α c t k).1 ∧ w.1.col j ≠ w.1.col k ∧ (plc r α c t j).2 ≠ (plc r α c t k).2) ∧
    (Strip w.1.col X j (plc r α c t j).2 ∧ Strip w.1.col X j (tgt r α c t j).2) ∧ Strip w.1.col X k (plc r α c t k).2 := by
  have st : ∀ {p q}, Tied r α c X p q t → Strip w.1.col X p (plc r α c t p).2 ∧ Strip w.1.col X p (tgt r α c t p).2 := fun T => by
    obtain ⟨a1, a2⟩ := T.aim
    have := T.top
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rcases S.tied with ⟨-, T, -⟩ | ⟨-, T, -⟩
  · exact ⟨⟨T.ip, T.iq, T.ne, T.brace.apart⟩, st T, T.sq.1⟩
  · exact ⟨⟨T.iq, T.ip, T.ne.symm, T.brace.apart.symm⟩, T.sq, (st T).1⟩

theorem NearCore.no_home (S : NearCore r α c b b' l l' j k s X φ t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h, -⟩
  obtain ⟨⟨h1, h2, -, h3⟩, -⟩ := S.pair
  exact h3 ((h j h1).trans (h k h2).symm)

/-- A follower that moves reads a level that is at least `X`. -/
theorem NearCore.level_ge (S : NearCore r α c b b' l l' j k s X φ t) {a : Fin w.1.m} {Y : ℝ} (V : Views w.1.col (plc r α c t) i a Y) : X ≤ Y :=
  S.tied.elim (fun T => T.2.1.brace.level_ge V) fun T => T.2.1.brace.level_ge V

/-- `k` is exactly on its row while `l'` is strictly inside, or has a target there. -/
theorem NearCore.exact (S : NearCore r α c b b' l l' j k s X φ t) (h : ¬ Held r α c b' l' t) : (plc r α c t k).2 = rowOf w.1.col X k := by
  rcases S.tied with ⟨-, -, h' | h'⟩ | ⟨-, -, h'⟩
  exacts [absurd h' h, h'.1.1, h']

/-- Nobody outside and `l'` not strictly inside: `l'` is on its base column. -/
theorem near_base (D : Duo r α c e b b' l l') (H' : Held r α c b' l' t) (out : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1) : (plc r α c t l').1 = b' :=
  SevenReturns.offs_inj D.b0' (by rw [offs_base D.b0']; exact le_antisymm (not_lt.1 fun h => out ⟨_, _, D.lead' t, h⟩) H'.1)

/-- What the followers see. -/
theorem NearCore.sees (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : NearCore r α c b b' l l' j k s X φ t) : ∀ i, Inner w.1.n (plc r α c t i).1 → r.Looks t i → SevenLastHomeInStalled.Sees r α c X e i t := fun i hi hl => by
  have D := O.duo
  rcases S.lead' with ⟨R, -⟩ | H'
  · have := R.high.1
    exact up_reads O n8 ht S.no_home (fun k hk => (S.flat.ceil k hk).1) ⟨b', l', D.lead' t, by linarith [S.high]⟩ hi hl
  · by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
    · obtain ⟨β, P, hP, h⟩ := out
      exact .inl (by rw [SevenLastInsideOld.out_still O ht hi (D.look hl).2.2 hP h])
    · exact .inr ⟨unclear_home D S.held.1 (near_base D H' out) out, in_team D out, fun a Y V => by linarith [S.level_ge V]⟩

/-- A firm follower that is exactly on its row stays there. -/
theorem near_exact (D : Duo r α c e b b' l l') (S : Tied r α c X p q t) (h : (plc r α c t p).2 = rowOf w.1.col X p) : (plc r α c (t + 1) p).2 = rowOf w.1.col X p := by
  rcases D.one t p with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
  · have h' : (tgt r α c t p).2 = rowOf w.1.col X p := le_antisymm (S.aim.2.trans h.le) S.aim.1
    rw [e1, SevenOver.part_snd, h, h']; ring
  · rw [e1]; exact h

/-- **`l'` comes back to its base column only with a target that is not strictly inside.** -/
theorem near_comes_back (D : Duo r α c e b b' l l') (h0 : offs b' (plc r α c t l').1 ≤ 0) (h1 : (plc r α c t l').1 ≠ b') (h2 : (plc r α c (t + 1) l').1 = b') : Held r α c b' l' (t + 1) := by
  have h3 : offs b' (plc r α c t l').1 ≠ 0 := fun h => h1 (SevenReturns.offs_inj D.b0' (by rw [h, offs_base D.b0']))
  have h3 := lt_of_le_of_ne h0 h3
  have h4 : offs b' (plc r α c (t + 1) l').1 = 0 := by rw [h2, offs_base D.b0']
  refine ⟨h4.ge, ?_⟩
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨-, -, e1, -⟩
  · rw [e1, SevenOver.part_fst, SevenReturns.offs_mix D.b0'] at h4
    rw [e2]
    by_contra h
    have h := not_le.1 h
    nlinarith [mul_nonneg (sub_nonneg.2 g1) (neg_nonneg.2 h3.le), mul_nonneg g0 (neg_nonneg.2 h.le), mul_pos_of_neg_of_neg h3 h]
  · rw [e1] at h2; exact absurd h2 h1

/-- **One event of the state**: the state again, or `l'` has left its base outwards. -/
theorem NearCore.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : NearCore r α c b b' l l' j k s X φ t) :
    NearCore r α c b b' l l' j k s X φ (t + 1) ∨ ∃ Y, Off r α c b b' Y l l' j (t + 1) := by
  have D := O.duo
  have hH := S.no_home
  have C := S.flat
  obtain ⟨⟨ij, ik, hjk, -⟩, ⟨sj, sj'⟩, sk⟩ := S.pair
  have col : ∀ {k}, Inner w.1.n (plc r α c t k).1 → (plc r α c (t + 1) k).1 = (plc r α c t k).1 := fun hk => D.column (t + 1) hk
  have rd := S.sees O n8 ht
  have C' := C.next D n8 rd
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
  by_cases H' : Held r α c b' l' t
  · -- both leaders are home or outside
    have base' := near_base D H'
    have good : ∀ {β P}, Leads (plc r α c t) β P → Snd w.1.col (plc r α c t) P → r.Looks t P → (tgt r α c (t + 1) P).1 = β := fun {β P} hP hS hl => by
      have out : ¬ ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1 := by
        rintro ⟨β', P', hP', h⟩
        exact SevenMixed.out_not_snd hP' h (SevenRowGroups.ne_zero D.n5 D.even hP'.1) P hS
      have tm := in_team D out
      have home := unclear_home D S.held.1 (base' out) out
      have ceil : ∀ k, Foll w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ X - 1 := fun k hk => (C.ceil k (inner_of tm hk)).1
      exact S.tied.elim (fun T => T.2.1.brace.lead_stays tm D.even (O.no_wait ht) home ceil hP (D.look hl).2.2 hS) fun T => T.2.1.brace.lead_stays tm D.even (O.no_wait ht) home ceil hP (D.look hl).2.2 hS
    have held' := held_next D hH H' (good (D.lead' t))
    exact .inl ⟨C', held_next D.symm hH S.held (good (D.lead t)), .inr held', S.high, depth, oj, ok,
      S.tied.imp (fun ⟨h, T, _⟩ => ⟨h, athome T base', .inl held'⟩) fun ⟨h, T, hk⟩ => ⟨h, athome T base', near_exact D T hk⟩⟩
  -- `l'` is up
  obtain ⟨R, rim⟩ := S.lead'.resolve_right H'
  have ek := S.exact H'
  have V : Sight3 r α c (φ + 1 / 3) t :=
    ⟨fun k hk => (by linarith [(C.ceil k hk).1, S.high]), ⟨k, ik, (by linarith [row_deep (w := w) X k, S.high])⟩, ⟨j, k, ij, ik, hjk⟩, ⟨b', l', D.lead' t, R.high.1, R.inn⟩⟩
  obtain ⟨⟨u1, u2⟩, u3, u4⟩ := id R
  have hφ : φ ≤ (plc r α c t l').2 := by linarith
  have lk : (plc r α c t l').1 ≠ b' → r.Looks t k → (tgt r α c (t + 1) k).2 = (plc r α c t k).2 := fun h' hl => by
    by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
    · obtain ⟨β, P, hP, h⟩ := out
      rw [SevenLastInsideOld.out_still O ht ik (D.look hl).2.2 hP h]
    · rw [look_beside (in_team D out) D.even (O.no_wait ht) hH (D.lead t) (D.lead' t) S.held.1 h' ⟨ik.foll, S.ok⟩ (D.look hl).2.2]
  have lj : (plc r α c t l').1 ≠ b' → r.Looks t j → (tgt r α c (t + 1) j).2 = (plc r α c t j).2 ∨ (rowOf w.1.col X j ≤ (tgt r α c (t + 1) j).2 ∧ (tgt r α c (t + 1) j).2 ≤ (plc r α c t j).2) := fun h' hl => by
    by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
    · obtain ⟨β, P, hP, h⟩ := out
      exact .inl (by rw [SevenLastInsideOld.out_still O ht ij (D.look hl).2.2 hP h])
    · have tm := in_team D out
      obtain ⟨f, fj, hf, lf⟩ := C.mate D tm n8
      exact (look_called tm D.even (O.no_wait ht) hH (D.lead t) (D.lead' t) S.held.1 hφ S.high h' hf fj lf ⟨ij.foll, S.oj⟩ S.depth ⟨ik.foll, S.ok⟩
        (fun h => hjk (by rw [h])) sk (D.look hl).2.2).imp (fun h => by rw [h]) id
  have tied : (s ∧ Tied r α c X j k (t + 1) ∧ (Held r α c b' l' (t + 1) ∨ (((plc r α c (t + 1) k).2 = rowOf w.1.col X k ∧ (tgt r α c (t + 1) k).2 = rowOf w.1.col X k) ∧
      ((plc r α c (t + 1) l').1 = b' → rowOf w.1.col X j < (plc r α c (t + 1) j).2 ∧ rowOf w.1.col X j < (tgt r α c (t + 1) j).2)))) ∨
      (¬ s ∧ Tied r α c X k j (t + 1) ∧ (plc r α c (t + 1) k).2 = rowOf w.1.col X k) := by
    rcases S.tied with ⟨hs, T, hT⟩ | ⟨hs, T, hk⟩
    · obtain ⟨⟨k1, k2⟩, str⟩ := hT.resolve_left H'
      refine .inl ⟨hs, ?_, ?_⟩
      · by_cases h' : (plc r α c t l').1 = b'
        · exact athome T fun _ => h'
        · exact T.next D (fun hl => (lj h' hl).elim (fun h => by rw [h]; exact ⟨T.aim.1.trans T.aim.2, le_rfl⟩) id) fun hl => .inl (lk h' hl)
      -- on the base column nobody has a view, `j` being strictly above its row
      have froz : (plc r α c t l').1 = b' → ∀ i, Inner w.1.n (plc r α c t i).1 → r.Looks t i → tgt r α c (t + 1) i = plc r α c t i := fun h' i hi hl => by
        by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
        · obtain ⟨β, P, hP, h⟩ := out
          exact SevenLastInsideOld.out_still O ht hi (D.look hl).2.2 hP h
        have tm := in_team D out
        rcases SevenLastDown.look_why tm D.even hi.foll (D.look hl).2.2 (unclear_home D S.held.1 h' out) with h | ⟨a, Y, V, -⟩
        · exact h
        · exact (near_frozen T.brace (str h').1 V (C.level D tm n8 V)).elim
      by_cases h1 : (plc r α c t l').1 ≠ b' ∧ (plc r α c (t + 1) l').1 = b'
      · exact .inl (near_comes_back D u3 h1.1 h1.2)
      refine .inr ⟨?_, fun h2 => ?_⟩
      · rcases D.one t k with ⟨γ, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · rw [e1, e2, SevenOver.part_snd, k1, k2]; exact ⟨by ring, rfl⟩
        · rw [e1]
          refine ⟨k1, ?_⟩
          by_cases h' : (plc r α c t l').1 = b'
          · rw [froz h' k ik hl]; exact k1
          · rw [lk h' hl]; exact k1
      · have h' : (plc r α c t l').1 = b' := by_contra fun h => h1 ⟨h, h2⟩
        obtain ⟨j1, j2⟩ := str h'
        rcases D.one t j with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · rw [e1, e2, SevenOver.part_snd]
          refine ⟨?_, j2⟩
          rcases g0.eq_or_lt with h | h
          · rw [← h]; linarith
          · nlinarith [mul_pos h (sub_pos.2 j2), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 j1.le)]
        · rw [e1, froz h' j ij hl]; exact ⟨j1, j1⟩
    · refine .inr ⟨hs, ?_, near_exact D T hk⟩
      by_cases h' : (plc r α c t l').1 = b'
      · exact athome T fun _ => h'
      refine T.next D (fun hl => by rw [lk h' hl]; exact ⟨T.aim.1.trans T.aim.2, le_rfl⟩) fun hl => ?_
      rcases lj h' hl with h | ⟨h1, h2⟩
      · exact .inl h
      · exact .inr ⟨hk, by linarith, h2.trans sj.2⟩
  have held := S.held.next O.symm ht V
  have rim := V.rim D.symm rim
  rcases R.next O ht V with h | ⟨a1, a2, a3⟩ | ⟨-, -, h⟩
  · exact .inl ⟨C', held, .inl ⟨h, rim⟩, S.high, depth, oj, ok, tied⟩
  · have := row_deep (w := w) X j
    have := S.high
    have low : (plc r α c (t + 1) j).2 ≤ rowOf w.1.col X j + 1 / 4 ∧ (tgt r α c (t + 1) j).2 ≤ rowOf w.1.col X j + 1 / 4 := by
      rcases tied with ⟨-, T, -⟩ | ⟨-, T, -⟩
      · exact ⟨T.top, T.aim.2.trans T.top⟩
      · exact ⟨T.sq.1.2, T.sq.2.2⟩
    exact .inr ⟨_, a1, rim, D.inner _ ij, ⟨by linarith [low.1], by linarith [low.2]⟩, .inl ⟨rfl, a3⟩⟩
  · exact .inl ⟨C', held, .inr h, S.high, depth, oj, ok, tied⟩

/-- **A low follower `g`**, of either half: not above its row for `X`, with its target under it, and it cannot call the leader of its own half (`NearWhy`). -/
structure NearLow (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (g k : Fin w.1.n) (t : ℕ) : Prop where
  inn : Inner w.1.n (plc r α c t g).1
  why : NearWhy (plc r α c t) w.1.col g k
  aims : (plc r α c t g).2 ≤ rowOf w.1.col X g ∧ (tgt r α c t g).2 < rowOf w.1.col X g

theorem near_why_at (D : Duo r α c e b b' l l') (hg : Inner w.1.n (plc r α c t g).1) (W : NearWhy (plc r α c t) w.1.col g k) (t' : ℕ) : NearWhy (plc r α c t') w.1.col g k :=
  W.imp (fun ⟨β, P, S⟩ => ⟨β, P, strange_at D hg S t'⟩) fun ⟨C1, C2, C3⟩ => ⟨D.inner _ C1, C2, by rw [D.column t' hg, D.column t' C1]; exact C3⟩

/-- **One event of a low follower**: it stays low, and under its row once it is there. -/
theorem NearLow.next (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (S : NearCore r α c b b' l l' j k s X φ t) (L : NearLow r α c X g k t) :
    NearLow r α c X g k (t + 1) ∧ ((plc r α c t g).2 < rowOf w.1.col X g → (plc r α c (t + 1) g).2 < rowOf w.1.col X g) := by
  have D := O.duo
  obtain ⟨a1, a2⟩ := L.aims
  have mk := fun h => (⟨D.inner _ L.inn, near_why_at D L.inn L.why _, h⟩ : NearLow r α c X g k (t + 1))
  rcases D.one t g with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · refine ⟨mk ⟨by rw [e1, SevenOver.part_snd]; exact SevenLastHomeInMarks.Reading.mix g0 g1 a1 a2.le, by rw [e2]; exact a2⟩, fun h => ?_⟩
    rw [e1, SevenOver.part_snd]; exact SevenLastManyEight.mix_lt g0 g1 h a2
  have lk : (plc r α c t g).2 < rowOf w.1.col X g := by rw [← e0]; exact a2
  refine ⟨mk ⟨by rw [e1]; exact a1, ?_⟩, fun h => by rw [e1]; exact h⟩
  rcases S.sees O n8 ht g L.inn hl with h | ⟨home, tm, lo⟩
  · exact h.trans_lt lk
  rcases S.flat.read D n8 L.inn hl (.inr ⟨home, tm, lo⟩) with h | R
  · exact h.trans_lt lk
  · exact near_look tm R (fun a Y V => S.level_ge V) L.inn.foll L.why lk

/-- **A low follower `g` under its row: `j` stays where it is when it looks.** -/
theorem NearCore.stay (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (S : NearCore r α c b b' l l' j k s X φ t) (L : NearLow r α c X g k t) (gj : g ≠ j) (lg : (plc r α c t g).2 < rowOf w.1.col X g) (hl : r.Looks t j) :
    tgt r α c (t + 1) j = plc r α c t j := by
  have D := O.duo
  obtain ⟨⟨ij, ik, hjk, -⟩, -⟩ := S.pair
  have kj : k ≠ j := fun h => hjk (by rw [h])
  by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
  · obtain ⟨β, P, hP, h⟩ := out
    exact SevenLastInsideOld.out_still O ht ij (D.look hl).2.2 hP h
  have tm := in_team D out
  by_cases h' : (plc r α c t l').1 = b'
  · rcases SevenLastDown.look_why tm D.even ij.foll (D.look hl).2.2 (unclear_home D S.held.1 h' out) with h | ⟨a, Y, V, -⟩
    · exact h
    · exact (near_views tm V (S.level_ge V) gj kj L.inn.foll L.why lg).elim
  · have H' : ¬ Held r α c b' l' t := fun H' => h' (near_base D H' out)
    have := (S.lead'.resolve_right H').1.high.1
    refine (SevenLastBadInside.gate tm (O.no_wait ht) S.no_home ij.foll (D.look hl).2.2).resolve_right ?_
    rintro ⟨h, hc, cf, Ξ, hS⟩
    exact near_off_shut tm D.even (D.lead t) (D.lead' t) S.held.1 h' (by linarith [S.high]) ⟨ik.foll, S.ok⟩ kj (S.exact H') hc cf L.inn.foll gj lg hS

/-- **A leader `o` has no good view while a follower `g` is under its row**, if no level from `X` on fits its view (`hi`), and no final phase under a level below `X` (`lo`), both leaders being on their base columns. -/
theorem NearCore.blind (D : Duo r α c e b b' l l') (S : NearCore r α c b b' l l' j k s X φ t) (hg : Inner w.1.n (plc r α c t g).1) (lg : (plc r α c t g).2 < rowOf w.1.col X g) (ho : o = l ∨ o = l')
    (hi : Team (plc r α c t) w.1.col e → ∀ h : Fin w.1.n → Fin w.1.m, (∀ f, f ≠ o → h f = w.1.col f) → (∀ f, Foll w.1.n (plc r α c t f).1 → h f = w.1.col f) → ∀ Ξ, X ≤ Ξ + 0 →
      ¬ (InService w.1.n (palette w.1.col) (Shown (plc r α c t) h 0) Ξ ∨ InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) h 0) Ξ))
    (lo : Team (plc r α c t) w.1.col e → ∀ h : Fin w.1.n → Fin w.1.m, (∀ f, f ≠ o → h f = w.1.col f) → (∀ f, Foll w.1.n (plc r α c t f).1 → h f = w.1.col f) → ∀ Ξ, Ξ + 0 < X →
      ¬ InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) h 0) Ξ) : ¬ Snd w.1.col (plc r α c t) o := by
  by_cases out : ∃ β P, Leads (plc r α c t) β P ∧ 0 < offs β (plc r α c t P).1
  · obtain ⟨β, P, hP, h⟩ := out
    exact SevenMixed.out_not_snd hP h (SevenRowGroups.ne_zero D.n5 D.even hP.1) o
  have tm := in_team D out
  obtain ⟨⟨ij, ik, -, -⟩, -⟩ := S.pair
  have nl : ∀ {f}, Foll w.1.n (plc r α c t f).1 → f ≠ o := fun hf h => by
    rcases ho with ho | ho
    · exact tm.not_foll (D.lead t) (ho ▸ h ▸ hf)
    · exact tm.not_foll (D.lead' t) (ho ▸ h ▸ hf)
  rintro ⟨a, ha, -, Ξ, h1⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin w.1.n → Fin w.1.m, h = fun j => if j = o then a else w.1.col j := ⟨_, rfl⟩
  have e1 : Shown (plc r α c t) h 0 = Finset.univ.image fun j => (plc r α c t j, if j = o then a else w.1.col j) := by
    rw [hh]; unfold Shown; simp only [sub_zero]
  rw [← e1] at h1
  have hc : ∀ j, h j ∈ palette w.1.col := fun j => by rw [hh]; show (if j = o then a else w.1.col j) ∈ _; split_ifs; exacts [ha, mem_palette _ j]
  have hf : ∀ f, f ≠ o → h f = w.1.col f := fun f hf => by rw [hh]; exact ite_eq_right hf
  have cf : ∀ f, Foll w.1.n (plc r α c t f).1 → h f = w.1.col f := fun f h => hf f (nl h)
  by_cases h' : (plc r α c t l').1 = b'
  · have home := unclear_home D S.held.1 h' out
    by_cases hX : X ≤ Ξ + 0
    · exact hi tm h hf cf Ξ hX h1
    rcases h1 with h1 | h1
    · refine hX ?_
      rcases S.tied with ⟨-, T, -⟩ | ⟨-, T, -⟩
      · exact T.brace.serve_ge tm D.even home hc (cf _ ij.foll) (cf _ ik.foll) h1
      · exact T.brace.serve_ge tm D.even home hc (cf _ ik.foll) (cf _ ij.foll) h1
    · exact lo tm h hf cf Ξ (not_le.1 hX) h1
  · have H' : ¬ Held r α c b' l' t := fun H' => h' (near_base D H' out)
    have := (S.lead'.resolve_right H').1.high.1
    exact near_off_shut (i := o) tm D.even (D.lead t) (D.lead' t) S.held.1 h' (by linarith [S.high]) ⟨ik.foll, S.ok⟩ (nl ik.foll) (S.exact H') hc (fun f h _ => hf f h) hg.foll (nl hg.foll) lg h1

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
open SevenLastHomeInStalled (Flat Close Cover perch_places lost_shut)
open SevenLastHomeInAllOld (HomePerchShallow perch_not_allOld perch_ends over_or_homePerchShallow)
open SevenLastHomeInPerchClose (Strange Snug Caught PerchCaught HomePerchCaught strange_at strange_shut caught_ends)
open SevenLastHomeInPerchUnclear (UnclearNear Unclear PerchUnclear HomePerchUnclear)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X φ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' j f g k k₂ o : Fin w.1.n} {q : Prop} {s t T N J : ℕ}

/-- **The state with a set `G` of low followers does not last if a leader `o` has no good view once they are under their rows** (`bl`): `1 + restEpochs J N` epochs, and the start is over.  Two states `NearCore` are followed at once, for `k` and `k₂`. -/
theorem near_run (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) {G : Set (Fin w.1.n)} (ho : o = l ∨ o = l') (S : NearCore r α c b b' l l' j k q X φ t) (S₂ : NearCore r α c b b' l l' j k₂ q X φ t)
    (A : ∀ g ∈ G, g ≠ j ∧ NearLow r α c X g k t) (hG : g ∈ G)
    (bl : ∀ τ, NearCore r α c b b' l l' j k q X φ τ → NearCore r α c b b' l l' j k₂ q X φ τ → (∀ g ∈ G, (plc r α c τ g).2 < rowOf w.1.col X g) → ¬ Snd w.1.col (plc r α c τ) o)
    (hE : r.EpochsBetween (1 + restEpochs J N) t T) : False := by
  have D := O.duo
  have hf := S.pair.1.1
  have hE : r.EpochsBetween (1 + (1 + (J + (N + 2 + 1) + 1))) t T := epochs_fewer hE (by unfold restEpochs SevenLastAloneAfter.darkEpochs; omega)
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨z, ⟨z', E', hz⟩, hE⟩ := epochs_add 1 hE
  have hz : z' ≤ z := hz
  have hzT := epochs_le hE
  obtain ⟨_, g1, g2, -⟩ := SevenLooseCut.next_look D E j
  obtain ⟨vf, f1, f2, -, f4, f5⟩ := SevenLooseCut.next_look D E' j
  have main : ∀ τ, t ≤ τ → τ ≤ T → (NearCore r α c b b' l l' j k q X φ τ ∧ NearCore r α c b b' l l' j k₂ q X φ τ ∧ ∀ g ∈ G, NearLow r α c X g k τ ∧
      ∀ v, t ≤ v → v ≤ τ → plc r α c v g = tgt r α c t g → (plc r α c τ g).2 < rowOf w.1.col X g) ∨ ∃ Y, Off r α c b b' Y l l' j τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      refine fun _ => .inl ⟨S, S₂, fun g hg => ⟨(A g hg).2, fun v h1 h2 h3 => ?_⟩⟩
      obtain rfl := le_antisymm h2 h1
      rw [h3]; exact (A g hg).2.aims.2
    | succ τ hτ ih =>
      intro hT
      rcases ih (by omega) with ⟨R, R₂, L⟩ | ⟨Y, F⟩
      · rcases R.next O n8 (by omega) with R' | h
        swap
        · exact .inr h
        rcases R₂.next O n8 (by omega) with R₂' | h
        swap
        · exact .inr h
        refine .inl ⟨R', R₂', fun g hg => ?_⟩
        obtain ⟨L1, L2⟩ := L g hg
        obtain ⟨L3, L4⟩ := L1.next O n8 (by omega) R
        refine ⟨L3, fun v h1 h2 h3 => ?_⟩
        rcases h2.lt_or_eq with h | h
        · exact L4 (L2 v h1 (by omega) h3)
        · rw [← h, h3]; exact (A g hg).2.aims.2
      · exact .inr ⟨Y, F.next O (by omega)⟩
  have dark : ∀ τ, vf ≤ τ → τ ≤ T → (¬ ∃ H, HomeX (plc r α c τ) H) ∧ ¬ Snd w.1.col (plc r α c τ) o ∧ (r.Looks τ j → tgt r α c (τ + 1) j = plc r α c τ j) := fun τ h1 h2 => by
    rcases main τ (by omega) h2 with ⟨R, R₂, L⟩ | ⟨Y, F⟩
    · have lo : ∀ g ∈ G, (plc r α c τ g).2 < rowOf w.1.col X g := fun g hg => by
        obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E g
        exact (L g hg).2 v v1 (by omega) v4
      exact ⟨R.no_home, bl τ R R₂ lo, R.stay O h2 (L g hG).1 (A g hG).1 (lo g hG)⟩
    · exact ⟨F.no_home O h2, (F.blind D).not_snd D o, fun hl => ((F.blind D).stay O h2 (F.no_home O h2) (D.inner _ hf)).trans (D.look hl).1⟩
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
  have hy : ∀ τ, vf ≤ τ → τ ≤ T → (plc r α c τ j).2 = (tgt r α c u j).2 ∧ (tgt r α c τ j).2 = (tgt r α c u j).2 := fun τ h1 h2 => by
    obtain ⟨h3, h4⟩ := rest τ h1 h2; rw [h3, h4]; exact ⟨rfl, rfl⟩
  have hE := epochs_earlier (show vf ≤ z by omega) hE
  rcases ho with rfl | rfl
  · exact SevenLastHomeAlone.blind_over (g := j) (v := vf) O.symm hH.symm hN hJ (D.inner 0 hf) (fun τ h1 h2 => (dark τ h1 h2).1) (fun τ h1 h2 _ => (dark τ h1 h2).2.1) hy hE
  · exact SevenLastHomeAlone.blind_over (g := j) (v := vf) O hH hN hJ (D.inner 0 hf) (fun τ h1 h2 => (dark τ h1 h2).1) (fun τ h1 h2 _ => (dark τ h1 h2).2.1) hy hE

/-- **`Perch` at the first last step without `Clear`: the state `NearCore` holds at `t` for each follower `k` of the half of `l` that rests on its row**; and if `j` is firm, `k` is not. -/
theorem near_core_of_perch (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (no : ¬ SevenLastHomeInShallow.Clear r α c b j X t) (hk : k ∈ halfOf (plc r α c t) b) (hz : rowOf w.1.col X k ≤ (tgt r α c t k).2) :
    NearCore r α c b b' l l' j k (Firm (plc r α c t) w.1.col j) X (X - deep (plc r α c t) w.1.col b' j) t ∧ (Firm (plc r α c t) w.1.col j → ¬ Firm (plc r α c t) w.1.col k) := by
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
  have nf : Firm (plc r α c t) w.1.col j → ¬ Firm (plc r α c t) w.1.col k := fun F Fk =>
    no ⟨j, k, ⟨ij, ⟨by linarith, j2⟩, ⟨j1.le, by linarith⟩, F⟩, ⟨ik, ⟨yk.ge, by linarith⟩, ⟨hz, by linarith⟩, Fk⟩, c2.symm, .inl rfl, ok⟩
  refine ⟨⟨C, ⟨o.ge, h.aim⟩, .inl ⟨up, fun h => by linarith⟩, by linarith, le_rfl, oj, ok, ?_⟩, nf⟩
  by_cases F : Firm (plc r α c t) w.1.col j
  · have hc : w.1.col k = w.1.col l := by_contra fun hc => nf F (firm_other D tm fk ok hc)
    refine .inl ⟨F, ⟨ij, ik, c2.symm, F, fun β P hP ho => ?_, by linarith, ⟨by linarith, by linarith⟩, qk, .inr ⟨yk, zk⟩⟩, .inr ⟨⟨yk, zk⟩, fun _ => ⟨by linarith, j1⟩⟩⟩
    rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← hc]; exact c2
    · exact absurd oj ho
  · obtain ⟨e1, e2, -⟩ := hues_of_not_firm D tm h F
    refine .inr ⟨F, ⟨ik, ij, c2, firm_other D tm fk ok (by rw [e2]; exact c2), fun β P hP ho => ?_, by linarith, ⟨hz, sink k ik⟩, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, .inl yk⟩, yk⟩
    rcases D.third hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd ok ho
    · rw [e1]; exact c2.symm

/-- **`Perch` without `Clear`, `j` firm: impossible in a run that is not over up to `T`**, wherever the old targets are.  At most one follower of the half of `l` rests on its row; another one, `g`, has its target under its row, and `l'` is blind once `g` has arrived. -/
theorem near_firm_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (no : ¬ SevenLastHomeInShallow.Clear r α c b j X t) (F : Firm (plc r α c t) w.1.col j) : False := by
  have D := O.duo
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have ll : l ≠ l' := fun h => D.ne (tm.lead_base (D.lead t) (h ▸ D.lead' t))
  obtain ⟨sink, low, j1, j2⟩ := perch_places O n8 hH hN K st first hE h
  obtain ⟨k, hk, hz⟩ : ∃ k ∈ halfOf (plc r α c t) b, rowOf w.1.col X k ≤ (tgt r α c t k).2 := by
    by_contra hn
    push Not at hn
    exact perch_not_allOld O n8 hH hN K st first hE h hn
  obtain ⟨fk, ok⟩ := mem_half.1 hk
  -- a follower that rests is the closest one of the colour of `l`
  have near : ∀ k ∈ halfOf (plc r α c t) b, rowOf w.1.col X k ≤ (tgt r α c t k).2 → w.1.col l = w.1.col k ∧ ∀ g, Foll w.1.n (plc r α c t g).1 → w.1.col g = w.1.col k → |(plc r α c t k).1 - b| ≤ |(plc r α c t g).1 - b| := fun k hk hz => by
    obtain ⟨fk, ok⟩ := mem_half.1 hk
    have Fk := (near_core_of_perch O n8 hH hN K st first hE home home' inw h no hk hz).2 F
    unfold Firm at Fk
    push Not at Fk
    obtain ⟨β, P, hP, hc, hw, cl⟩ := Fk
    obtain rfl := own_unique (D.lead t).1 hP.1 (tm.onCol fk) ok hw
    obtain rfl := tm.lead_one (D.lead t) hP
    exact ⟨hc, fun g hg hgc => cl g (inner_of tm hg) hgc⟩
  obtain ⟨hc, cl⟩ := near k hk hz
  obtain ⟨g, hg, gk⟩ : ∃ g ∈ halfOf (plc r α c t) b, g ≠ k := by
    have h1 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
    obtain ⟨g, hg, h2⟩ := Finset.exists_mem_ne (show 1 < (halfOf (plc r α c t) b).card by omega) k
    exact ⟨g, hg, h2⟩
  obtain ⟨fg, og⟩ := mem_half.1 hg
  have ig := inner_of tm fg
  have lg : (tgt r α c t g).2 < rowOf w.1.col X g := not_le.1 fun hz' => by
    obtain ⟨hc', cl'⟩ := near g hg hz'
    exact gk (SevenHaltSix.only_one tm D.even (D.lead t).1 fg fk (cl' k fk (hc.symm.trans hc')) (cl g fg (hc'.symm.trans hc)))
  have gj : g ≠ j := by rintro rfl; linarith
  have why : Strange (plc r α c t) w.1.col g b l ∨ Cover (plc r α c t) w.1.col g k := by
    by_cases hcg : w.1.col l = w.1.col g
    · refine .inr ⟨inner_of tm fk, hc.symm.trans hcg, fun β hb ho => ?_⟩
      obtain rfl := own_unique (D.lead t).1 hb (tm.onCol fg) og ho
      exact not_le.1 fun h' => gk (SevenHaltSix.only_one tm D.even (D.lead t).1 fg fk h' (cl g fg (hcg.symm.trans hc)))
    · exact .inl ⟨D.lead t, og, hcg⟩
  have S := (near_core_of_perch O n8 hH hN K st first hE home home' inw h no hk hz).1
  refine near_run O n8 hH hN hJ (G := {g}) (o := l') (.inr rfl) S S (fun f hf => ?_) rfl (fun τ R _ L => ?_) hE'
  · obtain rfl : f = g := hf
    exact ⟨gj, ig, why.imp (fun h => ⟨_, _, h⟩) id, low f ig gj, lg⟩
  have ig' := D.inner τ ig
  have L := L g rfl
  obtain ⟨⟨ij', ik', -, -⟩, -⟩ := R.pair
  refine R.blind D ig' L (.inr rfl) (fun tm' h1 hf cf Ξ hX => ?_) fun tm' h1 hf cf Ξ hX => ?_
  · have nl : ∀ {f}, Foll w.1.n (plc r α c τ f).1 → f ≠ l' := fun hf h => tm'.not_foll (D.lead' τ) (h ▸ hf)
    rcases why with S₁ | C
    · exact strange_shut tm' hX ig'.foll (cf g ig'.foll) (hf l ll) (strange_at D ig S₁ τ) L
    · have C' : Cover (plc r α c τ) w.1.col g k := ⟨ik', C.2.1, by rw [D.column τ ig, D.column τ C.1]; exact C.2.2⟩
      exact lost_shut (i := l') (d := 0) hX (fun f _ h => cf f h) (nl ig'.foll) ig'.foll (.inr ⟨rfl, C'⟩) (fun _ => nl ik'.foll) (by linarith)
  · obtain ⟨-, T', -⟩ := R.tied.resolve_right fun h => h.1 F
    refine near_above_shut hX cf ij'.foll (T'.aim.1.trans T'.aim.2) fun β P hP hw => ?_
    have : P ≠ l' := fun h' => by
      rcases D.third hP with ⟨-, h⟩ | ⟨h, -⟩
      · exact ll (h.symm.trans h')
      · rw [h] at hw; exact hw R.oj
    rw [hf P this]
    exact T'.opp β P hP hw

/-- **`Perch` without `Clear`, and one old target, of either half, under its row at all: impossible in a run that is not over up to `T`.** -/
theorem near_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (no : ¬ SevenLastHomeInShallow.Clear r α c b j X t) (hg : Inner w.1.n (plc r α c t g).1) (lg : (tgt r α c t g).2 < rowOf w.1.col X g) : False := by
  have D := O.duo
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have ll : l ≠ l' := fun h => D.ne (tm.lead_base (D.lead t) (h ▸ D.lead' t))
  by_cases F : Firm (plc r α c t) w.1.col j
  · exact near_firm_ends O n8 hH hN hJ K st first hE hE' home home' inw h no F
  obtain ⟨sink, low, j1, j2⟩ := perch_places O n8 hH hN K st first hE h
  obtain ⟨e1, e2, e3⟩ := hues_of_not_firm D tm h F
  have core := fun {k} (hk : k ∈ halfOf (plc r α c t) b) hz => (near_core_of_perch O n8 hH hN K st first hE home home' inw h no hk hz).1
  -- a follower under its row is strange in its half
  have odd : ∀ {g β P}, Inner w.1.n (plc r α c t g).1 → (tgt r α c t g).2 < rowOf w.1.col X g → Leads (plc r α c t) β P → Own β (plc r α c t g).1 → g ≠ j ∧ Strange (plc r α c t) w.1.col g β P := fun {g β P} ig lg hP og => by
    have gj : g ≠ j := by rintro rfl; linarith
    refine ⟨gj, hP, og, fun hc => e3 g ig.foll gj (hc.symm.trans ?_)⟩
    rcases D.third hP with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [e2, e1]
  have lows : ∀ {g β P k}, Inner w.1.n (plc r α c t g).1 → (tgt r α c t g).2 < rowOf w.1.col X g → Leads (plc r α c t) β P → Own β (plc r α c t g).1 → g ≠ j ∧ NearLow r α c X g k t := fun {g β P k} ig lg hP og => by
    obtain ⟨h1, h2⟩ := odd ig lg hP og
    exact ⟨h1, ig, .inl ⟨β, P, h2⟩, low g ig h1, lg⟩
  -- under a level below `X` the resting follower `k` would call `l'`, which `l` sees in its true colour
  have lo : ∀ {k τ}, NearCore r α c b b' l l' j k (Firm (plc r α c t) w.1.col j) X (X - deep (plc r α c t) w.1.col b' j) τ → ∀ h : Fin w.1.n → Fin w.1.m, (∀ f, f ≠ l → h f = w.1.col f) → (∀ f, Foll w.1.n (plc r α c τ f).1 → h f = w.1.col f) →
      ∀ Ξ, Ξ + 0 < X → ¬ InFinal w.1.n (palette w.1.col) (Shown (plc r α c τ) h 0) Ξ := fun {k τ} R h1 hf cf Ξ hX => by
    obtain ⟨-, T', yk⟩ := R.tied.resolve_left fun h => F h.1
    refine near_above_shut hX cf T'.ip.foll yk.ge fun β P hP hw => ?_
    have : P ≠ l := fun h' => by
      rcases D.third hP with ⟨h, -⟩ | ⟨-, h⟩
      · rw [h] at hw; exact hw R.ok
      · exact ll (h'.symm.trans h)
    rw [hf P this]
    exact T'.opp β P hP hw
  obtain ⟨k, hk, hz⟩ : ∃ k ∈ halfOf (plc r α c t) b, rowOf w.1.col X k ≤ (tgt r α c t k).2 := by
    by_contra hn
    push Not at hn
    exact perch_not_allOld O n8 hH hN K st first hE h hn
  rcases SevenLastCaseOne.half_own D (plc r α c t g).1 with og | og
  swap
  · -- `g` in the half of `l'`: `l` is blind
    have S₁ := (odd hg lg (D.lead' t) og).2
    refine near_run O n8 hH hN hJ (G := {g}) (o := l) (.inl rfl) (core hk hz) (core hk hz) (fun f hf => ?_) rfl (fun τ R _ L => ?_) hE'
    · obtain rfl : f = g := hf
      exact lows hg lg (D.lead' t) og
    have ig' := D.inner τ hg
    exact R.blind D ig' (L g rfl) (.inl rfl) (fun tm' h1 hf cf Ξ hX => strange_shut tm' hX ig'.foll (cf g ig'.foll) (hf l' ll.symm) (strange_at D hg S₁ τ) (L g rfl)) fun _ h1 hf cf Ξ hX => lo R h1 hf cf Ξ hX
  have S₁ := (odd hg lg (D.lead t) og).2
  by_cases two : ∃ f ∈ halfOf (plc r α c t) b, f ≠ g ∧ (tgt r α c t f).2 < rowOf w.1.col X f
  · -- two of the half of `l`: `l` is blind
    obtain ⟨f, hf, fg, lf⟩ := two
    obtain ⟨ff, of⟩ := mem_half.1 hf
    have jf := inner_of tm ff
    refine near_run O n8 hH hN hJ (G := {g, f}) (g := g) (o := l) (.inl rfl) (core hk hz) (core hk hz) (fun i hi => ?_) (.inl rfl) (fun τ R _ L => ?_) hE'
    · rcases hi with hi | hi
      · rw [hi]; exact lows hg lg (D.lead t) og
      · have hi : i = f := hi
        rw [hi]; exact lows jf lf (D.lead t) of
    have ig' := D.inner τ hg
    have if' := D.inner τ jf
    have og' : Own b (plc r α c τ g).1 := by rw [D.column τ hg]; exact og
    have of' : Own b (plc r α c τ f).1 := by rw [D.column τ jf]; exact of
    exact R.blind D ig' (L g (.inl rfl)) (.inl rfl) (fun tm' h1 _ cf Ξ hX => near_two_shut tm' D.even hX cf (D.lead t).1 fg.symm ⟨ig'.foll, og'⟩ ⟨if'.foll, of'⟩ (L g (.inl rfl)) (L f (.inr rfl))) fun _ h1 hf cf Ξ hX => lo R h1 hf cf Ξ hX
  · -- `g` alone in the half of `l`: two others rest there, and `l'` is blind
    push Not at two
    obtain ⟨k₁, h1, k₂, h2, ne⟩ : ∃ k₁ ∈ (halfOf (plc r α c t) b).erase g, ∃ k₂ ∈ (halfOf (plc r α c t) b).erase g, k₁ ≠ k₂ := by
      have h1 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
      have h2 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b) (a := g)
      exact Finset.one_lt_card.1 (by omega)
    obtain ⟨n1, h1⟩ := Finset.mem_erase.1 h1
    obtain ⟨n2, h2⟩ := Finset.mem_erase.1 h2
    refine near_run O n8 hH hN hJ (G := {g}) (o := l') (.inr rfl) (core h1 (two k₁ h1 n1)) (core h2 (two k₂ h2 n2)) (fun f hf => ?_) rfl (fun τ R R₂ L => ?_) hE'
    · obtain rfl : f = g := hf
      exact lows hg lg (D.lead t) og
    have ig' := D.inner τ hg
    refine R.blind D ig' (L g rfl) (.inr rfl) (fun tm' h1 hf cf Ξ hX => strange_shut tm' hX ig'.foll (cf g ig'.foll) (hf l ll) (strange_at D hg S₁ τ) (L g rfl)) fun tm' h1 hf cf Ξ hX => ?_
    obtain ⟨-, T₁, y1⟩ := R.tied.resolve_left fun h => F h.1
    obtain ⟨-, T₂, y2⟩ := R₂.tied.resolve_left fun h => F h.1
    refine near_pair_shut tm' D.even hX cf ne T₁.ip.foll T₂.ip.foll y1.ge y2.ge fun β P β' P' hP hP' w1 w2 => ?_
    rcases D.third hP with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h] at w1; exact absurd R.ok w1
    rcases D.third hP' with ⟨h', -⟩ | ⟨h', -⟩
    · rw [h'] at w2; exact absurd R₂.ok w2
    · rw [h, h']

/-! ## 4. What is left -/

/-- **What is left when `Clear` fails, a condition on the state at `t`**: `l` and `l'` have the colour of `j`, and no other follower has it; every follower but `j` is at rest exactly on its row for `X`; the target of `j` is not under its row; and the followers of the half of `l` have one colour. -/
structure NearCalm (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l l' j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  hue : w.1.col l = w.1.col j ∧ w.1.col l' = w.1.col j
  rest : ∀ k, Inner w.1.n (plc r α c t k).1 → k ≠ j → w.1.col k ≠ w.1.col j ∧ (plc r α c t k).2 = rowOf w.1.col X k ∧ (tgt r α c t k).2 = rowOf w.1.col X k
  above : rowOf w.1.col X j ≤ (tgt r α c t j).2
  one : ∀ k ∈ halfOf (plc r α c t) b, ∀ k' ∈ halfOf (plc r α c t) b, w.1.col k = w.1.col k'

/-- `NearCalm` is part of `Snug`: no target is under its row at all. -/
theorem NearCalm.snug (h : NearCalm r α c b l l' j X t) : Snug r α c X t := by
  have up : ∀ g, Inner w.1.n (plc r α c t g).1 → rowOf w.1.col X g ≤ (tgt r α c t g).2 := fun g hg => by
    by_cases gj : g = j
    · rw [gj]; exact h.above
    · exact (h.rest g hg gj).2.2.ge
  exact ⟨fun g hg => ⟨by linarith [up g hg], fun _ _ => up g hg⟩, fun g _ _ hg _ => up g hg⟩

/-- **`Perch` without `Clear` is `NearCalm`** in a run that is not over up to `T`. -/
theorem near_calm_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) (no : ¬ SevenLastHomeInShallow.Clear r α c b j X t) : NearCalm r α c b l l' j X t := by
  have D := O.duo
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have F : ¬ Firm (plc r α c t) w.1.col j := fun F => near_firm_ends O n8 hH hN hJ K st first hE hE' home home' inw h no F
  obtain ⟨sink, low, j1, j2⟩ := perch_places O n8 hH hN K st first hE h
  obtain ⟨e1, e2, e3⟩ := hues_of_not_firm D tm h F
  have up : ∀ g, Inner w.1.n (plc r α c t g).1 → rowOf w.1.col X g ≤ (tgt r α c t g).2 := fun g hg => not_lt.1 fun lg => near_ends O n8 hH hN hJ K st first hE hE' home home' inw h no hg lg
  have rest : ∀ k, Inner w.1.n (plc r α c t k).1 → k ≠ j → w.1.col k ≠ w.1.col j ∧ (plc r α c t k).2 = rowOf w.1.col X k ∧ (tgt r α c t k).2 = rowOf w.1.col X k := fun k hk kj =>
    ⟨e3 k hk.foll kj, le_antisymm (low k hk kj) ((up k hk).trans (sink k hk)), le_antisymm ((sink k hk).trans (low k hk kj)) (up k hk)⟩
  refine ⟨⟨e2, e1⟩, rest, j1.le, fun k hk k' hk' => by_contra fun ne => no ?_⟩
  have mark : ∀ k ∈ halfOf (plc r α c t) b, Mark r α c X k t ∧ Own b (plc r α c t k).1 := fun k hk => by
    obtain ⟨fk, ok⟩ := mem_half.1 hk
    have ik := inner_of tm fk
    have c2 := (h.rows k hk).2
    obtain ⟨-, h1, h2⟩ := rest k ik fun h => c2 (by rw [h])
    exact ⟨⟨ik, ⟨h1.ge, by linarith⟩, ⟨h2.ge, by linarith⟩, firm_other D tm fk ok (by rw [e2]; exact c2)⟩, ok⟩
  exact ⟨k, k', (mark k hk).1, (mark k' hk').1, ne, .inr (mark k hk).2, (mark k' hk').2⟩

/-- **What is left of `Perch`, a condition on the state at `t` only**: some companion of `j` is shallow, and either `Clear` with `Snug`, or `NearCalm`. -/
def PerchNear (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop := Shallow r α c b' j X t ∧ ((SevenLastHomeInShallow.Clear r α c b j X t ∧ Snug r α c X t) ∨ NearCalm r α c b l l' j X t)

/-- In both cases `Snug` holds, so all old targets are at most `1/4` under their rows. -/
theorem PerchNear.snug (h : PerchNear r α c b b' l l' j X t) : Snug r α c X t := h.2.elim And.right NearCalm.snug

/-- **It is part of the residual of 7957.** -/
theorem PerchNear.caught (h : PerchNear r α c b b' l l' j X t) : PerchCaught r α c b b' j X t := ⟨h.1, .inr h.snug⟩

/-- **It is part of the residual of 7958.** -/
theorem PerchNear.unclear (h : PerchNear r α c b b' l l' j X t) : PerchUnclear r α c b b' j X t := ⟨h.1, .inr h.snug.1⟩

/-- **`Perch` ends unless it is `PerchNear`**: else it is impossible in a run that is not over up to `T`. -/
theorem perch_near_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) : PerchNear r α c b b' l l' j X t := by
  refine ⟨(perch_ends O n8 hH hN hJ K st first hE hE' home home' inw h).1, ?_⟩
  by_cases cl : SevenLastHomeInShallow.Clear r α c b j X t
  · refine .inl ⟨cl, by_contra fun no => ?_⟩
    exact caught_ends O n8 hH hN hJ K st first hE hE' home home' inw h fun h' => h'.elim (fun h => h cl) no
  · exact .inr (near_calm_of O n8 hH hN hJ K st first hE hE' home home' inw h cl)

/-- **`Perch` at a first last step: over in time or `PerchNear`**, every even `n ≥ 8`, any number of colours. -/
theorem over_or_perchNear (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) :
    (∃ v ≤ T, Over r α c v) ∨ PerchNear r α c b b' l l' j X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  · exact .inr (perch_near_ends ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩ n8 hH hN hJ K st first hE hE' home home' inw h)

/-- **What is left with the target of `l'` strictly inside**: a foreign colour is read; or none is read, `n = 8`, there are three colours or more, and the state is `Perch` with `PerchNear`. -/
structure InPerchNear (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InPerchMany r α c b b' l l' X t
  why : Foreign r α c X t ∨ (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ 3 ≤ (palette w.1.col).card ∧ Early r α c b b' t ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchNear r α c b b' l l' j X t)

/-- **The residual of this file**, for the leader `l'` whose target is off its base column; a condition on the state at `t`. -/
def HomePerchNear (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InPerchNear r α c b b' l l' X t)

/-- It is part of `HomePerchCaught`. -/
theorem HomePerchNear.caught (h : HomePerchNear r α c b b' l l' t) : HomePerchCaught r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, h5, h6⟩⟩⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr ⟨h, .inl h1⟩⟩, ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, h5, h6.caught⟩⟩⟩]

/-- It is part of `HomePerchUnclear`. -/
theorem HomePerchNear.unclear (h : HomePerchNear r α c b b' l l' t) : HomePerchUnclear r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, h5, h6⟩⟩⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr ⟨h, .inl h1⟩⟩, ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, h5, h6.unclear⟩⟩⟩]

/-- `HomePerchShallow` at the first last step: over in time or `HomePerchNear`. -/
theorem over_or_near (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : HomePerchShallow r α c b b' l l' t) : (∃ v ≤ T, Over r α c v) ∨ HomePerchNear r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, hP, -⟩⟩⟩ := h
  · exact .inr ⟨X, R, .inl h⟩
  · exact .inr ⟨X, R, .inr ⟨h, .inl h1⟩⟩
  · exact (over_or_perchNear D n8 hF hH hN hJ K st first hE hE' home home' h.old.old.old.old.old.old.old.old.old.inw hP).imp id fun h5 => ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, hP, h5⟩⟩⟩

/-- **Case B with both leaders home, the residuals of 7957 and 7958 joined and reduced to `PerchNear`**, with the shared bounds. -/
theorem over_or_homePerchNear (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchNear r α c b b' l l' t ∨ HomePerchNear r α c b' b l' l t := by
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have E2 : r.EpochsBetween (1 + restEpochs J N) t T :=
    epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs SevenLastHomeFar.outEpochs restEpochs; omega)
  rcases over_or_homePerchShallow D n8 hF hH hN hJ K st first St home home' off hE with h | h | h
  · exact .inl h
  · exact (over_or_near D n8 hF hH hN hJ K st first E1 E2 home home' h).imp id .inl
  · exact (over_or_near D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first E1 E2 home' home h).imp id .inr

end time

end SevenLastHomeInPerchNear

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
