module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInStray

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: the residual `Drift`

Hub task 7910, after 7894 (`SevenLastHomeInStray.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: both cases of `Drift` are cut down to one condition on the state at `t`; no case is closed in full.

**The state.**  At the first last step `t` after a rest both leaders are exactly on their base columns, and the target of `l'` is strictly inside.  `X` is the level read at `t`, and `Y` the height of `l'` at `t`.  A follower `i` is called at `t` for a colour that is not its own (it is *the misreader*), it is `3/4` or more above its own row for `X`,
and `X ≤ Y`.  `Drift` has two cases: (1) `i` is the one follower `j` of the half of `l'` above its row for `Y`; (2) `i` is in the half of `l`, and the target of `l` is strictly inside too, so that both leaders are at the height `Y`.

## Results

1. **The two cases are one** (`lured_ends`), every even `n ≥ 8`, any number of colours, every scheduler.  Let `p` be the leader of the half of `i`: `l'` in case (1), `l` in case (2).  In both cases it is on its base column at `Y ≥ X` with its target strictly inside.  The start is over in time if
   `X < Y`; or if the target of `p` is not the whole way to the signal point, so less than `1/3` from the base point; or if two followers beside `i` are strictly under their rows for `X`.
2. **What is left is `Primed`** (`primed_of`), a condition on the state at `t`: `p` is exactly at the height `X`; its target is **exactly the signal point of the misreader `i` itself**, for the true rank of `i` under `X`; and of any two other followers one is not under its row for `X`.
3. **The residual** (`over_or_lure`, `over_or_inDrift`, `over_or_homeDrift`): `Lure` in place of `Drift`.  `Lure.drift` and `HomeDrift.stray` give the containment in the old ones.

## Why

* **Where the leader aims** (`aim_point`).  The target of `p` was set at a look on the base column at the height `Y`, in a service under `Y`.  So it is on the way from the base point to the signal point of a follower `g` of its half that was at `Y`.  A second follower of the half at `Y` that has sunk since cannot be there:
  both would have been under way, and then the nearer one is under the leader (`SevenLastHomeInside.Flow.nearer`).  The misreader was at `Y` and has sunk, so `g` is the misreader.
* **`ShortOf`.**  A signal point under a level `Ξ` is at distance exactly `1/3` from the base point at `Ξ`, inside and below.  Call a point short for `W` if its offset inwards and its depth under `W`, both cut off at `0`, give a distance less than `1/3`.  Such a point is at no signal point under a level `Ξ ≤ W` (`ShortOf.no_point`).
  The short points are a convex set (`ShortOf.mix`), and a level break outwards does not leave it (`ShortOf.out`).  So a leader that aims at a short point stays short until it leaves its base outwards.
* **Only the misreader sees a level** (`blank_short`).  For another robot, `i` on its row or within `1/4` of it puts the level at `X + 1/2` or higher, but two followers of the other half are not above their rows for `X`.  The one way out is a service in which `i` is on its way down, and there `p` is exactly at the signal point of `i`, under a level
  that is not above `W`, because two followers are not above their rows for `W`.  A short leader is not there.
* **The misreader is never called rightly** (`Lured.next`).  A signal for it needs `p` at one of its signal points, again under a level not above `W`.  While both leaders are home, it stays `3/4` or more above its row for the level that it reads (`SevenLastHomeInStray.look_high`).
* So the state `Lured` lasts, or `p` leaves its base outwards (`LeftBase`), and `SevenLastHomeInStray.alone_ends` ends the start.  In 7894 this argument asked that the leader of the half of `i` is not inside at all.
* **Why not `Primed`.**  There `p` can come to the signal point of `i` under `X` while all others are on their rows for `X`, and `i` is then called to its own row.  From there on this argument says nothing.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Bounds* are `hH : Low` (at the start no leader is more than `H` over a robot), `hN` and `hJ` (lower bounds for `N` and `J`); *Frame* is `hF : IsFrame`.
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Phase* is `P : Past … s₀ t` (the last phase before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Inside* is `inw` (the target of `l'` is strictly inside).  *Exit* is `hE` with `SevenLooseReturn.outEpochs N`
epochs from `t` to `T`; *Dark* is `lostEpochs J N` epochs from `t` to `T`; *Long* is `crestEpochs` of them.  *In time* is `ht : t ≤ T`.  *Misread* is `hc` (`i` looks at `t`), `V : Views` of `i` at the level `X` for a colour `a`, `hi` (`i` in the half of `l'`), `high` (`i` is `3/4` or more above its row for `X`), `XY` (`X ≤ Y`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`lured_ends`** | Open, Eight, Bounds, Rooted, Exit, Dark, Home, Inside, Misread, `kk`, `ik`, `ik'`, `hk`, `hk'` (two different followers `k`, `k'`, not `i`), `lk`, `lk'` (not above their rows for `W`), `WY` (`W ≤ Y`), `part` (`W < Y`, or the target of `l'` is less than `1/3` from its place) | PROVED: contradiction, so the start is over by `T` |
| **`primed_of`** | Open, Eight, Bounds, Rooted, Exit, Dark, Home, Inside, Misread | PROVED: `Primed` for `l'` and `i` |
| **`over_or_lure`** | Duo, Eight, Frame, Bounds, Rooted, Exit, Dark, Home, Inside, `h : Drift` | PROVED: over in time, or `Lure` |
| **`over_or_inDrift`** | Duo, Eight, Frame, Bounds, Rooted, Long, Home, `h : InStray` | PROVED: over in time, or `InDrift` |
| **`over_or_homeDrift`** | Duo, Eight, Frame, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Long | PROVED: over in time, or `HomeDrift` for one of the two leaders |
| `Lure.drift`; `HomeDrift.stray` | `h : Lure`; `h : HomeDrift` | PROVED: `Drift`; `HomeStray` |
| **`aim_point`** | Phase, Open, Eight, `hH`, `hN`, Exit, `home'`, Inside | PROVED: the target of `l'` is on the way to the signal point of a follower `g` under `Y`, and `g` is the only follower of the half that can be above its row for `Y`, if both are under `Y` |
| `Lured.ends` | `S : Lured` at `t`, Open, Eight, Bounds, `rim` (if `l` is `2/5` or more outside, so is its target), Dark | PROVED: contradiction |
| `Lured.next` | `S : Lured`, Open, Eight, In time, `A : Alone` (only `i` sees a level) | PROVED: `Lured` or `LeftBase` after one event |
| `LeftBase.next`; `SunkMate.next` | `S : LeftBase`, Duo, `il'` (`i ≠ l'`), `A : Alone`; `S : SunkMate`, Duo, `A : Alone` | PROVED: the same after one event |
| `Lured.other`; `Lured.sunk`; `SunkMate.below` | `S : Lured`, Duo, `hp` (a follower `p` of the half of `l`); `S : Lured`, Duo; `S : SunkMate` | PROVED: `i ≠ p`; `SunkMate`; `Below` |
| `look_kinds` | Open, Eight, In time, `nh` (no home line), `hi` (`i` a follower), `hl` (`i` looks) | PROVED |
| `blank_short` | `tm`, `ho` (a team of even size on its columns), `hl` (the leader `l` of the base `b`), `high` (it is at `Y - 1/3` or higher), `ceil` (`i` at `Y - 1` or lower), `hi` (`i` in its half), `S : ShortOf` for `W`, `raise` (`i` is `3/4` or more above its row for `Z`), `io` (`i ≠ o`), `hp`, `hq`, `pq`, `lp`, `lq` (two followers not above their rows for `Z`), `hk`, `hk'`, `kk`, `lk`, `lk'` (two not above their rows for `W`) | PROVED: `Blank` for `o`, one view |
| `serve_ge` | `hf` (a follower), `h : InService` | PROVED, one view |
| `ShortOf.no_point` | `S : ShortOf`, `h1`, `h2`, `h3` (the point is inside, under `Ξ`, at distance `1/3` from the base point), `h` (`Ξ ≤ W`) | PROVED: contradiction |
| `ShortOf.mix`; `ShortOf.out` | `hb` (`b ≠ 0`), `S`, `S'` (two short points), `g0`, `g1` (a part of the way); `S : ShortOf`, `h1`, `h2` (outwards, or `2/5` outside, on one height) | PROVED |
| `ShortOf`, `Lured`, `LeftBase`, `SunkMate`, `Primed`, `Lure`, `InDrift`, `HomeDrift` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **What follows `InDrift`**, and which of its cases occur at a first last step.  In full they are, all with `n = 8` and the fields of `InStray`:
  * *case (1), `Primed` for `l'`*: a misread colour, `Crest`, the misreader is `j` itself, `3/4` or more above its own row, `Y = X`, the target of `l'` is exactly the signal point of `j` under `X`, of any two other followers one is not under its row for `X`, and no follower is more than `7/12` under its row for `X`;
  * *case (2), `Primed` for `l`*: a misread colour, `Crest`, the misreader `i` in the half of `l`, `3/4` or more above its own row, both leaders at the height `X`, the target of `l` is exactly the signal point of `i` under `X`, of any two other followers one is not under its row for `X`, no follower of the half of `l` is more than `7/12` under its row for `X`,
    and `j` is `Shallow` for `X`, or the run passes through `Fallen` for `X` within one epoch; the last is a condition on a later state;
  * *no misread colour, `Perch`* with at least three colours and `PerchLeft`.  Nothing new here.
  None of them is shown to end, nor to be impossible, and no run with one of them is given.  Nor is a run given with one of the states of `Drift` that are taken out here.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomeDrift` as it is, for every even `n ≥ 8`.
* **A leader off its base column at `t`**; case C; **`n = 6`**; odd teams; case A2.1.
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

namespace SevenLastHomeInDrift

/-! ## 1. Points that are no signal points -/

section short

open SevenReturns (offs_mix)

variable {b W Ξ γ : ℝ} {z z' : ℝ × ℝ}

/-- **The point `z` is short for the base `b` and the level `W`**: its offset inwards and its depth under `W`, each read as `0` if negative, give a point at distance less than `1/3`. -/
def ShortOf (b W : ℝ) (z : ℝ × ℝ) : Prop := ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ -offs b z.1 ≤ p ∧ W - z.2 ≤ q ∧ p ^ 2 + q ^ 2 < 1 / 9

/-- A short point is at no signal point under a level `Ξ ≤ W`. -/
theorem ShortOf.no_point (S : ShortOf b W z) (h1 : offs b z.1 < 0) (h2 : z.2 < Ξ) (h3 : (offs b z.1) ^ 2 + (Ξ - z.2) ^ 2 = 1 / 9) (h : Ξ ≤ W) : False := by
  obtain ⟨p, q, -, -, a1, a2, a3⟩ := S
  have e1 : (-offs b z.1) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (by linarith) a1 2
  have e2 : (Ξ - z.2) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  rw [neg_sq] at e1
  linarith

/-- The short points form a convex set. -/
theorem ShortOf.mix (hb : b ≠ 0) (S : ShortOf b W z) (S' : ShortOf b W z') (g0 : 0 ≤ γ) (g1 : γ ≤ 1) : ShortOf b W (partWay z z' γ) := by
  obtain ⟨p, q, p0, q0, a1, a2, a3⟩ := S
  obtain ⟨p', q', p0', q0', a1', a2', a3'⟩ := S'
  have g2 := sub_nonneg.2 g1
  refine ⟨(1 - γ) * p + γ * p', (1 - γ) * q + γ * q', by positivity, by positivity, ?_, ?_, ?_⟩
  · rw [SevenOver.part_fst, offs_mix hb]
    linarith [mul_le_mul_of_nonneg_left a1 g2, mul_le_mul_of_nonneg_left a1' g0]
  · rw [SevenOver.part_snd]
    linarith [mul_le_mul_of_nonneg_left a2 g2, mul_le_mul_of_nonneg_left a2' g0]
  · have e : ((1 - γ) * p + γ * p') ^ 2 + ((1 - γ) * q + γ * q') ^ 2 = (1 - γ) * (p ^ 2 + q ^ 2) + γ * (p' ^ 2 + q' ^ 2) - γ * (1 - γ) * ((p - p') ^ 2 + (q - q') ^ 2) := by ring
    have h1 : 0 ≤ γ * (1 - γ) * ((p - p') ^ 2 + (q - q') ^ 2) := by positivity
    have h2 := SevenLooseHalves.lt_mix (a := -(1 / 9)) (v := -(p ^ 2 + q ^ 2)) (v' := -(p' ^ 2 + q' ^ 2)) g0 g1 (by linarith) (by linarith)
    rw [e]; linarith

/-- Going outwards on one height keeps a point short. -/
theorem ShortOf.out (S : ShortOf b W z) (h1 : min (2 / 5) (offs b z.1) ≤ offs b z'.1) (h2 : z'.2 = z.2) : ShortOf b W z' := by
  obtain ⟨p, q, p0, q0, a1, a2, a3⟩ := S
  refine ⟨p, q, p0, q0, ?_, by rw [h2]; exact a2, a3⟩
  rcases min_le_iff.1 h1 with h | h <;> linarith

end short

/-! ## 2. One view -/

section view

open SevenLastBadInside (Shown)
open SevenLastHomeWide (Mem)
open SevenLastHomeInPerchThree (lead_le foll_ge)
open SevenLastHomeInStray (Blank)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {f i k k' l o p q : Fin n} {b h v W Y Z Ξ : ℝ}

/-- In a service no follower is under its row. -/
theorem serve_ge (hf : Foll n (x f).1) (h : InService n (palette col) (Shown x c v) Ξ) : Ξ - ((rk (palette col) (c f) : ℝ) + 1 / 2) ≤ (x f).2 - v := by
  have k0 : (0 : ℝ) ≤ rk (palette col) (c f) := Nat.cast_nonneg _
  rcases h.2.1 _ (Shown.mem f) hf with (h2 | h2) | ⟨-, -, -, ⟨h2, -⟩, -⟩
  · have h2 : (x f).2 - v = Ξ := h2
    linarith
  · have h2 : (x f).2 - v = Ξ - ((rk (palette col) (c f) : ℝ) + 1 / 2) := h2
    linarith
  · have h2 : Ξ - ((rk (palette col) (c f) : ℝ) + 1 / 2) < (x f).2 - v := h2
    linarith

/-- **A follower `i` that is `3/4` or more above its row for `Z`, its leader `l` up and short for `W`, two followers not above their rows for `Z` and two not above their rows for `W`: another robot sees no level.** -/
theorem blank_short (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (high : Y - 1 / 3 ≤ (x l).2) (ceil : (x i).2 ≤ Y - 1) (hi : Mem x b i) (S : ShortOf b W (x l))
    (raise : rowOf col Z i + 3 / 4 ≤ (x i).2) (io : i ≠ o) (hp : Foll n (x p).1) (hq : Foll n (x q).1) (pq : p ≠ q) (lp : (x p).2 ≤ rowOf col Z p) (lq : (x q).2 ≤ rowOf col Z q)
    (hk : Foll n (x k).1) (hk' : Foll n (x k').1) (kk : k ≠ k') (lk : (x k).2 ≤ rowOf col W k) (lk' : (x k').2 ≤ rowOf col W k') : Blank x col o := fun c h Ξ hc cf hS => by
  have h1 := lead_le tm ho hl hc hS
  have fi := hi.1.foll
  have other : ∀ {p q : Fin n} {Z : ℝ}, Foll n (x p).1 → Foll n (x q).1 → p ≠ q → (x p).2 ≤ rowOf col Z p → (x q).2 ≤ rowOf col Z q → ∃ u, u ≠ o ∧ Foll n (x u).1 ∧ (x u).2 ≤ rowOf col Z u := by
    intro p q Z hp hq pq lp lq
    by_cases h : p = o
    · exact ⟨q, fun h' => pq (h.trans h'.symm), hq, lq⟩
    · exact ⟨p, h, hp, lp⟩
  obtain ⟨u, uo, hu, lu⟩ := other hp hq pq lp lq
  have h2 := foll_ge hu hS
  rw [cf u uo hu] at h2
  unfold rowOf row at raise lu
  rcases hS with hS | hS
  · rcases hS.2.1 _ (Shown.mem i) fi with (h3 | h3) | ⟨β₀, hβ, hown, -, l₀, hl₀, hw, hpt⟩
    · have h3 : (x i).2 - h = Ξ := h3
      linarith
    · have h3 : (x i).2 - h = Ξ - ((rk (palette col) (c i) : ℝ) + 1 / 2) := h3
      rw [cf i io fi] at h3; linarith
    · obtain ⟨j, rfl⟩ := Shown.ex hl₀
      obtain rfl : β₀ = b := own_unique hβ hl.1 (tm.onCol fi) hown hi.2
      obtain rfl := tm.lead_one ⟨hβ, hw⟩ hl
      obtain ⟨g, go, hg, lg⟩ := other hk hk' kk lk lk'
      have h4 := serve_ge hg hS
      rw [cf g go hg] at h4
      unfold rowOf row at lg
      obtain ⟨s1, s2, -, s4⟩ := SevenRowGroups.sig_point (Ξ := Ξ) tm.n5 ho hβ (tm.onCol fi) hown fi (rk_pos (hc i)) (rk_le (palette col) (c i))
      have h5 : ((x j).1, (x j).2 - h) = sig n (palette col).card β₀ Ξ (x i).1 (rk (palette col) (c i)) := hpt
      rw [← h5] at s1 s2 s4
      exact S.no_point (Ξ := Ξ + h) s1 (by linarith [show (x j).2 - h < Ξ from s2]) (by rw [← s4]; ring) (by linarith)
  · have h3 : |(x i).2 - h - (Ξ - ((rk (palette col) (c i) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hS.1 _ (Shown.mem i) fi).1
    rw [cf i io fi] at h3
    linarith [(abs_le.1 h3).2]

end view

/-! ## 3. The state, and its end -/

section event

open SevenOver (HomeX)
open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenReturns (offs_mix)
open SevenLastHomeWide (Mem)
open SevenLastHomeInPerchThree (Up row_deep)
open SevenLastHomeInCrestEight (lostEpochs)
open SevenLastHomeInStray (Alone Below Blank le_next ge_next mem_next look_high alone_ends)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H W Y : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i k p : Fin w.1.n} {t T N J : ℕ}

/-- **What a look of a follower needs besides `Opn`**, as `SevenLastHomeInStray.look_cases`, with the whole signal: it is no move, or no leader is outside, and then both are on their base columns or the look is `SevenLateSignals.Reads`. -/
theorem look_kinds (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (nh : ¬ ∃ H, HomeX (plc r α c t) H) (hi : Inner w.1.n (plc r α c t i).1) (hl : r.Looks t i) :
    tgt r α c (t + 1) i = plc r α c t i ∨ Team (plc r α c t) w.1.col e ∧ ((∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∨
      ∃ β p Ξ κ, SevenLateSignals.Reads w.1.col (plc r α c t) β Ξ p i κ) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := out
    exact .inl (SevenLastInsideOld.out_still O ht hi hT hp h)
  have tm := team_le D fun β p hp => not_lt.1 fun h => out ⟨β, p, hp, h⟩
  by_cases hz : tgt r α c (t + 1) i = plc r α c t i
  · exact .inl hz
  refine .inr ⟨tm, ?_⟩
  by_cases home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β
  · exact .inl home
  push Not at home
  obtain ⟨β, p, Ξ, κ, R, -, -⟩ := SevenLateSignals.gate_both tm (by omega) D.even (O.no_wait ht) nh hi.foll hT hz home
  exact .inr ⟨β, p, Ξ, κ, R⟩

/-- **The state with a raised follower `i` in the half of a leader `l'` that is up and short**: for some level `Z ≤ Y`, `i` is `3/4` or more above its row with its target, and two followers of the other half are not above theirs (`lev`); `i` is at `Y - 1` or lower (`ceil`); no other follower has its target
above its place (`sink`); two followers beside `i` are not above their rows for `W` (`caps`), and `l'` is short for `W` with its target (`short`). -/
structure Lured (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' W Y : ℝ) (l' i : Fin w.1.n) (t : ℕ) : Prop where
  mem : Mem (plc r α c t) b' i
  up : Up r α c b' Y l' t
  short : ShortOf b' W (plc r α c t l') ∧ ShortOf b' W (tgt r α c t l')
  ceil : (plc r α c t i).2 ≤ Y - 1 ∧ (tgt r α c t i).2 ≤ Y - 1
  sink : ∀ k, i ≠ k → Inner w.1.n (plc r α c t k).1 → (tgt r α c t k).2 ≤ (plc r α c t k).2
  lev : ∃ Z ≤ Y, (rowOf w.1.col Z i + 3 / 4 ≤ (plc r α c t i).2 ∧ rowOf w.1.col Z i + 3 / 4 ≤ (tgt r α c t i).2) ∧
    ∃ p q, p ≠ q ∧ (Mem (plc r α c t) b p ∧ Mem (plc r α c t) b q) ∧ (plc r α c t p).2 ≤ rowOf w.1.col Z p ∧ (plc r α c t q).2 ≤ rowOf w.1.col Z q
  caps : ∃ k k', k ≠ k' ∧ (i ≠ k ∧ i ≠ k') ∧ (Inner w.1.n (plc r α c t k).1 ∧ Inner w.1.n (plc r α c t k').1) ∧ (plc r α c t k).2 ≤ rowOf w.1.col W k ∧ (plc r α c t k').2 ≤ rowOf w.1.col W k'

/-- The leader has left its base outwards, with its target. -/
def LeftBase (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop := 0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1

/-- Some follower beside `i` is far under the leader, with its target. -/
def SunkMate (r : SepERun (axesAt δ) program w.1 w.junk) (α c Y : ℝ) (i : Fin w.1.n) (t : ℕ) : Prop := ∃ d, i ≠ d ∧ Inner w.1.n (plc r α c t d).1 ∧ (plc r α c t d).2 ≤ Y - 3 / 2 ∧ (tgt r α c t d).2 ≤ Y - 3 / 2

theorem Lured.other (S : Lured r α c b b' W Y l' i t) (D : Duo r α c e b b' l l') (hp : Mem (plc r α c t) b p) : i ≠ p := fun h => by
  subst h
  exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 ⟨e i, (e i).isLt, Settle.inner_at D.n5 (D.cells t) hp.1⟩ hp.2 S.mem.2)

theorem Lured.sunk (S : Lured r α c b b' W Y l' i t) (D : Duo r α c e b b' l l') : SunkMate r α c Y i t := by
  obtain ⟨Z, ZY, -, p, -, -, ⟨mp, -⟩, lp, -⟩ := S.lev
  have h1 := row_deep (w := w) Z p
  exact ⟨p, S.other D mp, mp.1, by linarith, by linarith [S.sink p (S.other D mp) mp.1]⟩

theorem SunkMate.below (S : SunkMate r α c Y i t) : Below r α c Y t := by
  obtain ⟨d, -, hd, h1, h2⟩ := S
  exact ⟨d, hd, by linarith, by linarith⟩

theorem SunkMate.next (S : SunkMate r α c Y i t) (D : Duo r α c e b b' l l') (A : Alone r α c i t) : SunkMate r α c Y i (t + 1) := by
  obtain ⟨d, id, hd, h1, h2⟩ := S
  exact ⟨d, id, D.inner _ hd, le_next D h1 h2, by rw [A.stay d id hd]; exact h2⟩

theorem LeftBase.next (S : LeftBase r α c b' l' t) (D : Duo r α c e b b' l l') (il' : i ≠ l') (A : Alone r α c i t) : LeftBase r α c b' l' (t + 1) := by
  obtain ⟨h1, h2⟩ := S
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · refine ⟨?_, by rw [e2]; exact h2⟩
    rw [e1, SevenOver.part_fst, offs_mix D.b0']
    have := SevenLooseHalves.lt_mix g0 g1 h1 h2
    linarith
  · exact ⟨by rw [e1]; exact h1, (lt_min (by norm_num) h1).trans_le (D.bad_mono hl ⟨A.no_home, A.not_snd l' il'⟩).1⟩

/-- **One event**, while only `i` sees a level: the state goes on, or `l'` leaves its base outwards. -/
theorem Lured.next (S : Lured r α c b b' W Y l' i t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (A : Alone r α c i t) : Lured r α c b b' W Y l' i (t + 1) ∨ LeftBase r α c b' l' (t + 1) := by
  have D := O.duo
  have il' : i ≠ l' := fun h => S.mem.1 b' (D.lead' t).1 (by rw [h]; exact (D.lead' t).2)
  have B := (S.sunk D).below
  rcases A.up O ht il' S.up B with U | ⟨h, -, -⟩
  swap
  · exact .inr h
  left
  have short : ShortOf b' W (plc r α c (t + 1) l') ∧ ShortOf b' W (tgt r α c (t + 1) l') := by
    obtain ⟨h1, h2⟩ := S.short
    rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · exact ⟨by rw [e1]; exact h1.mix D.b0' h2 g0 g1, by rw [e2]; exact h2⟩
    · exact ⟨by rw [e1]; exact h1, h1.out (D.bad_mono hl ⟨A.no_home, A.not_snd l' il'⟩).1 (A.level O ht il' S.up B hl)⟩
  have sink : ∀ k, i ≠ k → Inner w.1.n (plc r α c (t + 1) k).1 → (tgt r α c (t + 1) k).2 ≤ (plc r α c (t + 1) k).2 := fun k ik hk => by
    have hk := D.inner t hk
    rw [A.stay k ik hk]
    exact ge_next D (S.sink k ik hk) le_rfl
  have fall : ∀ {k y}, i ≠ k → Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 ≤ y → (plc r α c (t + 1) k).2 ≤ y := fun ik hk h => le_next D h ((S.sink _ ik hk).trans h)
  obtain ⟨k, k', kk, ⟨ik, ik'⟩, ⟨hk, hk'⟩, lk, lk'⟩ := id S.caps
  have caps' : ∃ k k', k ≠ k' ∧ (i ≠ k ∧ i ≠ k') ∧ (Inner w.1.n (plc r α c (t + 1) k).1 ∧ Inner w.1.n (plc r α c (t + 1) k').1) ∧ (plc r α c (t + 1) k).2 ≤ rowOf w.1.col W k ∧ (plc r α c (t + 1) k').2 ≤ rowOf w.1.col W k' :=
    ⟨k, k', kk, ⟨ik, ik'⟩, ⟨D.inner _ hk, D.inner _ hk'⟩, fall ik hk lk, fall ik' hk' lk'⟩
  obtain ⟨Z, ZY, ⟨r1, r2⟩, p, q, pq, ⟨mp, mq⟩, lp, lq⟩ := S.lev
  have same : tgt r α c (t + 1) i = tgt r α c t i ∨ tgt r α c (t + 1) i = plc r α c t i → Lured r α c b b' W Y l' i (t + 1) := fun h =>
    ⟨mem_next D S.mem, U, short, ⟨le_next D S.ceil.1 S.ceil.2, by rcases h with h | h <;> rw [h]; exacts [S.ceil.2, S.ceil.1]⟩, sink,
      ⟨Z, ZY, ⟨ge_next D r1 r2, by rcases h with h | h <;> rw [h]; exacts [r2, r1]⟩, p, q, pq, ⟨mem_next D mp, mem_next D mq⟩, fall (S.other D mp) mp.1 lp, fall (S.other D mq) mq.1 lq⟩, caps'⟩
  rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨hl, -, e1, hT⟩
  · exact same (.inl e2)
  rcases look_kinds O n8 ht A.no_home S.mem.1 hl with h | ⟨tm, home | ⟨β, o, Ξ, κ, R⟩⟩
  · exact same (.inr h)
  · rcases look_high tm D.even n8 home hT (D.lead' t).1 (D.lead t).1 D.ne.symm S.mem mp mq pq lp lq r1 with h | ⟨Ξ, h1, ⟨h2, h3⟩, h4, p', q', pq', ⟨mp', mq'⟩, lp', lq'⟩
    · exact same (.inr h)
    refine ⟨mem_next D S.mem, U, short, ⟨le_next D S.ceil.1 S.ceil.2, ?_⟩, sink, ⟨Ξ, h1.trans ZY, ⟨by rw [e1]; exact h2, h3⟩, p', q', pq', ⟨mem_next D mp', mem_next D mq'⟩, fall (S.other D mp') mp'.1 lp', fall (S.other D mq') mq'.1 lq'⟩, caps'⟩
    rcases h4 with h4 | h4
    · exact h4.trans S.ceil.1
    · linarith
  · exfalso
    obtain rfl : β = b' := own_unique R.lead.1 (D.lead' t).1 (tm.onCol S.mem.1.foll) R.own S.mem.2
    obtain rfl := tm.lead_one R.lead (D.lead' t)
    have k0 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col k) := Nat.cast_nonneg _
    have h1 : Ξ ≤ W := by
      unfold rowOf row at lk
      rcases R.other k hk.foll ik.symm with (h | h) | ⟨h, -⟩
      · linarith
      · unfold rowOf row at h; linarith
      · unfold rowOf row at h; linarith
    obtain ⟨s1, s2, -, s4⟩ := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even R.lead.1 (tm.onCol S.mem.1.foll) R.own S.mem.1.foll R.k1 R.k2
    rw [← R.point] at s1 s2 s4
    exact S.short.1.no_point s1 s2 s4 h1

/-- **The start ends from this state.** -/
theorem Lured.ends (S : Lured r α c b b' W Y l' i t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (rim : 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1) (hE : r.EpochsBetween (lostEpochs J N) t T) : False := by
  have D := O.duo
  have il' : i ≠ l' := fun h => S.mem.1 b' (D.lead' t).1 (by rw [h]; exact (D.lead' t).2)
  obtain ⟨k, -, -, ⟨ik, -⟩, ⟨hk, -⟩, -⟩ := id S.caps
  refine alone_ends (V := Y) O hH hN hJ (fun τ => SunkMate r α c Y i τ ∧ (Lured r α c b b' W Y l' i τ ∨ LeftBase r α c b' l' τ)) S.mem.1 hk ik (fun τ _ G => G.1.below) (fun τ _ G U tm o io => ?_) (fun τ h G A => ⟨G.1.next D A, ?_⟩)
    ⟨S.sunk D, .inl S⟩ S.up rim hE
  · rcases G.2 with S | G
    · obtain ⟨Z, -, ⟨h, -⟩, p, q, pq, ⟨mp, mq⟩, lp, lq⟩ := S.lev
      obtain ⟨k, k', kk, -, ⟨hk, hk'⟩, lk, lk'⟩ := S.caps
      exact blank_short tm D.even (D.lead' τ) U.high.1 S.ceil.1 S.mem S.short.1 h io mp.1.foll mq.1.foll pq lp lq hk.foll hk'.foll kk lk lk'
    · exact absurd U.inn (not_le.2 G.1)
  · rcases G.2 with S | G
    · exact S.next O n8 h A
    · exact .inr (G.next D il' A)

end event

/-! ## 4. The first last step -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenSeenService (halfOf mem_half far below)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastFalls (Views)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_end offs_inj)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest Crest)
open SevenLastHomeWide (Mem)
open SevenLastHomeInRest (Past)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInPerchThree (Up Shallow Fallen PerchLeft aim_high)
open SevenLastHomeInCrestEight (lostEpochs not_both)
open SevenLastHomeInStray (Drift InStray HomeStray two_of over_or_homeStray)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i k k' : Fin w.1.n} {a : Fin w.1.m} {s s₀ t T N J : ℕ} {H X W : ℝ}

/-- **Where `l'` aims at the first last step**, on its base column at the height `Y` with its target strictly inside: at a point of the ray to the signal point under `Y` of a follower `g` of its half, for the true rank of `g`.  And if two followers of the half are under `Y` now, one of them above its row for `Y`, then this one is `g`. -/
theorem aim_point (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) :
    ∃ g ∈ halfOf (plc r α c t) b', ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ offs b' (tgt r α c t l').1 = σ * offs b' (signalFor w.1.col (plc r α c t) b' (plc r α c t l').2 g).1 ∧
      (tgt r α c t l').2 = (plc r α c t l').2 - σ * ((plc r α c t l').2 - (signalFor w.1.col (plc r α c t) b' (plc r α c t l').2 g).2) ∧
      ∀ i ∈ halfOf (plc r α c t) b', rowOf w.1.col (plc r α c t l').2 i < (plc r α c t i).2 → (plc r α c t i).2 < (plc r α c t l').2 → (plc r α c t g).2 < (plc r α c t l').2 → i = g := by
  have D := O.duo
  have n6 : 6 ≤ w.1.n := by omega
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have R := SevenLastHomeInside.raw_of (N := N) O n6 (O.rels hH).1 (O.rels hH).2 (by linarith) (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)) P.le P.rest P.loose P.inn P.first
  have tm₀ := P.team D le_rfl P.le
  have tmt := P.team D P.le le_rfl
  have hh : ∀ {g}, g ∈ halfOf (plc r α c t) b' ↔ g ∈ halfOf (plc r α c s₀) b' := fun {g} => by rw [SevenSeenService.same_half tm₀ tmt, mem_half]
  obtain ⟨ν, a, V, q, hq⟩ := SevenLooseHalves.nearest_ex tm₀ (D.cells s₀) n6 D.even (D.lead' s₀).1
  have F := R.flow V.mem V.min hq
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (plc r α c t l').2 := ⟨_, rfl⟩
  rw [← hY]
  have p0 : -offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0', neg_zero]
  have p1 : 0 < -offs b' (tgt r α c t l').1 := neg_pos.2 inw
  rcases F.leg P.le le_rfl with ⟨⟨h, -⟩, -⟩ | ⟨w₀, w1, w2, -, mv, way⟩
  · have h : -offs b' (tgt r α c t l').1 = -offs b' (plc r α c t l').1 := h
    linarith
  obtain ⟨γ, c0, c1, e1, e2, -⟩ := way t w2.le le_rfl
  rw [p0] at e1
  rcases mv with ⟨h, -⟩ | ⟨X₁, g, hg, σ, σ', s0, s1, s0', s1', ⟨a1, a2⟩, ⟨a3, a4⟩, seen, -, dir⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
  · rw [h] at e1 p1; linarith
  · obtain ⟨A0, d0, -, -⟩ := F.sg.nums hg
    have pw := a1
    rw [a1, a3] at e1
    have s2 : 0 < σ' := by
      rw [a3] at p1
      exact pos_of_mul_pos_left p1 A0.le
    have e3 : (1 - γ) * σ + γ * σ' = 0 := by
      have : ((1 - γ) * σ + γ * σ') * SevenLooseCut.inA w.1.col (plc r α c s₀) b' g = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right A0.ne'
    have e4 : γ = 0 := by
      have h1 := mul_nonneg (sub_nonneg.2 c1) s0
      have h2 := mul_nonneg c0 s0'
      have h3 : γ * σ' = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_right s2.ne'
    have e5 : σ = 0 := by rw [e4] at e3; linarith
    rw [e4, a2, e5] at e2
    have XY : X₁ = Y := by rw [hY, e2]; ring
    subst XY
    have ig : Inner w.1.n (plc r α c t g).1 := inner_of tmt (mem_half.1 (hh.2 hg)).1
    have pt : ∀ Z, signalFor w.1.col (plc r α c t) b' Z g = ((signalFor w.1.col (plc r α c s₀) b' 0 g).1, (signalFor w.1.col (plc r α c s₀) b' 0 g).2 + Z) := fun Z => by
      unfold signalFor sig
      rw [D.column s₀ ig]
      exact Prod.ext rfl (by simp only; ring)
    have eA : SevenLooseCut.inA w.1.col (plc r α c s₀) b' g = -offs b' (signalFor w.1.col (plc r α c s₀) b' 0 g).1 := by
      rw [offs_end D.b0']; rfl
    have eD : SevenSeenService.sigD w.1.col (plc r α c s₀) b' g = -(signalFor w.1.col (plc r α c s₀) b' 0 g).2 := rfl
    refine ⟨g, hh.2 hg, σ', s2, s1', ?_, ?_, fun i hi up lo lg => ?_⟩
    · rw [pt]
      have h := a3
      rw [eA] at h
      linarith
    · rw [pt]
      have h := a4
      rw [eD] at h
      simp only
      linarith
    by_contra ne
    have hi := hh.1 hi
    have yg : (plc r α c w₀ g).2 = X₁ := dir.elim (fun h => h.2) fun h => absurd h.1 (by rw [e5]; exact not_lt.2 s0')
    have yi : (plc r α c w₀ i).2 = X₁ := (seen i hi).resolve_right fun h => by
      have h1 : (plc r α c t i).2 ≤ (plc r α c w₀ i).2 := F.anti hi w1 w2.le le_rfl
      have h : (plc r α c w₀ i).2 = X₁ - below w.1.col i := h
      have h2 : rowOf w.1.col X₁ i = X₁ - below w.1.col i := rfl
      linarith
    -- `l'` stays on its base column from `w₀` on, so nobody of the half is called
    have pz : -offs b' (plc r α c w₀ l').1 = 0 := by rw [pw, e5, zero_mul]
    have P0 : ∀ x, w₀ ≤ x → x ≤ t → -offs b' (plc r α c x l').1 = 0 := fun x h1 h2 => by
      obtain ⟨γ', d0', -, e1', -, h3⟩ := way x h1 h2
      have h3 := h3 (by rw [pz]; exact p1.le)
      rw [pz] at e1'
      rw [p0] at h3
      have := mul_nonneg d0' p1.le
      linarith
    have low : ∀ {f}, f ∈ halfOf (plc r α c s₀) b' → (plc r α c w₀ f).2 = X₁ → (plc r α c t f).2 < X₁ → (tgt r α c w₀ f).2 < (plc r α c w₀ f).2 := fun {f} hf h1 h2 =>
      lt_of_le_of_ne (F.sink w₀ w1 w2.le f hf) fun h => by
        have h3 : (plc r α c t f).2 = (plc r α c w₀ f).2 := (F.still hf w1 w2.le h le_rfl fun x h2 h3 => (F.foll x (by omega) h3 f hf).resolve_right fun ⟨_, k, q1, q2, q3, _⟩ => by
          have h5 := (F.sg.pos f hf k q1 q2).1
          have h6 := P0 x h2 h3.le
          linarith).1
        linarith
    have vw : (plc r α c w₀ l').2 = X₁ := by
      have h : (plc r α c w₀ l').2 = X₁ - σ * SevenSeenService.sigD w.1.col (plc r α c s₀) b' g := a2
      rw [h, e5]; ring
    rcases lt_trichotomy (far (plc r α c s₀) b' i) (far (plc r α c s₀) b' g) with h | h | h
    · have h3 : (plc r α c w₀ i).2 < (plc r α c w₀ l').2 := F.nearer hg w1 w2.le (low hg yg lg) hi h
      linarith
    · exact ne (F.fan.key i hi g hg h)
    · have h3 : (plc r α c w₀ g).2 < (plc r α c w₀ l').2 := F.nearer hi w1 w2.le (low hi yi lo) hg h
      linarith
  · rw [← sub_nonneg] at h
    nlinarith
  · rw [h] at e1 p1; linarith

/-- **A misreader `i` in the half of a leader `l'` that is home with its target strictly inside, `3/4` or more above its own row, ends the start in time**, if some level `W` is not above `l'`, two followers beside `i` are not above their rows for `W`, and `W` is under `l'` or the target of `l'` is less than `1/3` away.
Every even `n ≥ 8`. -/
theorem lured_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE₂ : r.EpochsBetween (lostEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (hc : r.Looks t i) (V : Views w.1.col (plc r α c t) i a X) (hi : i ∈ halfOf (plc r α c t) b')
    (high : 3 / 4 ≤ gap w.1.col (plc r α c t) X i) (XY : X ≤ (plc r α c t l').2) (kk : k ≠ k') (ik : i ≠ k) (ik' : i ≠ k') (hk : Inner w.1.n (plc r α c t k).1) (hk' : Inner w.1.n (plc r α c t k').1)
    (lk : (plc r α c t k).2 ≤ rowOf w.1.col W k) (lk' : (plc r α c t k').2 ≤ rowOf w.1.col W k') (WY : W ≤ (plc r α c t l').2)
    (part : W < (plc r α c t l').2 ∨ (offs b' (tgt r α c t l').1) ^ 2 + ((plc r α c t l').2 - (tgt r α c t l').2) ^ 2 < 1 / 9) : False := by
  have D := O.duo
  have hb := D.lead t
  have hb' := D.lead' t
  have o : offs b (plc r α c t l).1 = 0 := by rw [home, offs_base D.b0]
  have o' : offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0']
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D o.le o'.le
  obtain ⟨sink, -⟩ := SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega))
  obtain ⟨s₀, P⟩ := Past.of O hH hN K st first hE
  have mem : ∀ {β k}, k ∈ halfOf (plc r α c t) β → Mem (plc r α c t) β k := fun hk => ⟨inner_of tm (mem_half.1 hk).1, (mem_half.1 hk).2⟩
  have apart : ∀ {k}, k ∈ halfOf (plc r α c t) b → k ≠ i := fun h2 h => by
    subst h
    exact D.ne (own_unique hb.1 hb'.1 (tm.onCol (mem_half.1 h2).1) (mem_half.1 h2).2 (mem_half.1 hi).2)
  have aim := aim_high O n8 hH hN K st first hE home' inw
  have gp : ∀ Z k, gap w.1.col (plc r α c t) Z k = (plc r α c t k).2 - rowOf w.1.col Z k := fun _ _ => rfl
  obtain ⟨p, hp, q, hq, pq, gapp, gapq⟩ := two_of (Q := fun k => gap w.1.col (plc r α c t) X k ≤ 0) (SevenLateSignals.half_three tm D.even n8 hb.1) fun u hu v hv uv => by
    by_contra h
    push Not at h
    exact (not_both tm D.even hb.1 hb'.1 D.ne (mem hu) (mem hv) uv (apart hu) (apart hv) V).2 h
  rw [gp] at gapp gapq high
  have own := (abs_le.1 V.own.1).2
  have a1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
  unfold row at own
  have rest : tgt r α c t i = plc r α c t i := (D.look hc).1
  have short : ShortOf b' W (tgt r α c t l') := by
    obtain ⟨g, hg, σ, s0, s1, e1, e2, -⟩ := aim_point P O n8 hH hN hE home' inw
    obtain ⟨c1, c2, -, c4⟩ := SevenRowGroups.sig_point (Ξ := (plc r α c t l').2) D.n5 D.even hb'.1 (tm.onCol (mem_half.1 hg).1) (mem_half.1 hg).2 (mem_half.1 hg).1 (rk_pos (mem_palette w.1.col g)) (rk_le (palette w.1.col) (w.1.col g))
    change offs b' (signalFor w.1.col (plc r α c t) b' (plc r α c t l').2 g).1 < 0 at c1
    change (signalFor w.1.col (plc r α c t) b' (plc r α c t l').2 g).2 < _ at c2
    change offs b' (signalFor w.1.col (plc r α c t) b' (plc r α c t l').2 g).1 ^ 2 + (_ - (signalFor w.1.col (plc r α c t) b' (plc r α c t l').2 g).2) ^ 2 = _ at c4
    have h1 : 0 < (plc r α c t l').2 - (tgt r α c t l').2 := by
      have := mul_pos s0 (sub_pos.2 c2)
      linarith
    have h2 : (offs b' (tgt r α c t l').1) ^ 2 + ((plc r α c t l').2 - (tgt r α c t l').2) ^ 2 ≤ 1 / 9 := by
      have h3 : (offs b' (tgt r α c t l').1) ^ 2 + ((plc r α c t l').2 - (tgt r α c t l').2) ^ 2 = σ ^ 2 * (1 / 9) := by
        rw [← c4, e1, e2]; ring
      have h4 : σ ^ 2 ≤ 1 := pow_le_one₀ s0.le s1
      rw [h3]; linarith
    refine ⟨-offs b' (tgt r α c t l').1, max 0 (W - (tgt r α c t l').2), by linarith, le_max_left _ _, le_rfl, le_max_right _ _, ?_⟩
    rw [neg_sq]
    rcases part with h | h
    · have h3 : (max 0 (W - (tgt r α c t l').2)) ^ 2 < ((plc r α c t l').2 - (tgt r α c t l').2) ^ 2 := pow_lt_pow_left₀ (max_lt h1 (by linarith)) (le_max_left _ _) two_ne_zero
      linarith
    · have h3 : (max 0 (W - (tgt r α c t l').2)) ^ 2 ≤ ((plc r α c t l').2 - (tgt r α c t l').2) ^ 2 := pow_le_pow_left₀ (le_max_left _ _) (max_le h1.le (by linarith)) 2
      linarith
  have S : Lured r α c b b' W (plc r α c t l').2 l' i t :=
    ⟨mem hi, ⟨⟨by linarith, aim⟩, o'.le, .inl inw.le⟩, ⟨⟨0, 0, le_rfl, le_rfl, by rw [o', neg_zero], by linarith, by norm_num⟩, short⟩, ⟨by linarith, by rw [rest]; linarith⟩, fun k _ hk => sink k hk,
      ⟨X, XY, ⟨by linarith, by rw [rest]; linarith⟩, p, q, pq, ⟨mem hp, mem hq⟩, by linarith, by linarith⟩, k, k', kk, ⟨ik, ik'⟩, ⟨hk, hk'⟩, lk, lk'⟩
  exact S.ends O n8 hH hN hJ (fun h => by linarith) hE₂

/-- **The leader `p` of the base `β` is about to call the misreader `i` rightly**: it is at the height `X` that `i` reads, its target is exactly the signal point of `i` under `X` for the true rank of `i`, and of any two other followers one is not under its row for `X`. -/
def Primed (r : SepERun (axesAt δ) program w.1 w.junk) (α c β : ℝ) (p i : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  (plc r α c t p).2 = X ∧ tgt r α c t p = signalFor w.1.col (plc r α c t) β X i ∧
    ∀ k k', Inner w.1.n (plc r α c t k).1 → Inner w.1.n (plc r α c t k').1 → i ≠ k → i ≠ k' → k ≠ k' → rowOf w.1.col X k ≤ (plc r α c t k).2 ∨ rowOf w.1.col X k' ≤ (plc r α c t k').2

/-- **What is left of a raised misreader in the half of a leader with its target strictly inside** is `Primed`. -/
theorem primed_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE₂ : r.EpochsBetween (lostEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (hc : r.Looks t i) (V : Views w.1.col (plc r α c t) i a X) (hi : i ∈ halfOf (plc r α c t) b')
    (high : 3 / 4 ≤ gap w.1.col (plc r α c t) X i) (XY : X ≤ (plc r α c t l').2) : Primed r α c b' l' i X t := by
  have D := O.duo
  have hb := D.lead t
  have hb' := D.lead' t
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  obtain ⟨s₀, P⟩ := Past.of O hH hN K st first hE
  have mem : ∀ {β k}, k ∈ halfOf (plc r α c t) β → Mem (plc r α c t) β k := fun hk => ⟨inner_of tm (mem_half.1 hk).1, (mem_half.1 hk).2⟩
  have apart : ∀ {k}, k ∈ halfOf (plc r α c t) b → k ≠ i := fun h2 h => by
    subst h
    exact D.ne (own_unique hb.1 hb'.1 (tm.onCol (mem_half.1 h2).1) (mem_half.1 h2).2 (mem_half.1 hi).2)
  have gp : ∀ Z k, gap w.1.col (plc r α c t) Z k = (plc r α c t k).2 - rowOf w.1.col Z k := fun _ _ => rfl
  obtain ⟨p, hp, q, hq, pq, gapp, gapq⟩ := two_of (Q := fun k => gap w.1.col (plc r α c t) X k ≤ 0) (SevenLateSignals.half_three tm D.even n8 hb.1) fun u hu v hv uv => by
    by_contra h
    push Not at h
    exact (not_both tm D.even hb.1 hb'.1 D.ne (mem hu) (mem hv) uv (apart hu) (apart hv) V).2 h
  rw [gp] at gapp gapq
  have ends : (X < (plc r α c t l').2 ∨ (offs b' (tgt r α c t l').1) ^ 2 + ((plc r α c t l').2 - (tgt r α c t l').2) ^ 2 < 1 / 9) → False := fun h =>
    lured_ends (W := X) O n8 hH hN hJ K st first hE hE₂ home home' inw hc V hi high XY pq (apart hp).symm (apart hq).symm (mem hp).1 (mem hq).1 (by linarith) (by linarith) XY h
  have top : (plc r α c t l').2 = X := le_antisymm (not_lt.1 fun h => ends (.inl h)) XY
  refine ⟨top, ?_, fun k k' hk hk' ik ik' kk => ?_⟩
  · obtain ⟨g, hg, σ, s0, s1, e1, e2, only⟩ := aim_point P O n8 hH hN hE home' inw
    rw [top] at e1 e2 only
    have own := (abs_le.1 V.own.1).2
    have a1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
    unfold row at own
    have high' := high
    rw [gp] at high'
    obtain rfl : i = g := by
      by_contra h
      have h1 := (abs_le.1 (V.others g (Ne.symm h) (mem_half.1 hg).1).1).2
      have h2 := SevenLastHomeInPerchThree.row_deep (w := w) X g
      rw [gp] at h1
      exact h (only i hi (by linarith) (by linarith) (by linarith))
    obtain ⟨-, -, -, c4⟩ := SevenRowGroups.sig_point (Ξ := X) D.n5 D.even hb'.1 (tm.onCol (mem_half.1 hg).1) (mem_half.1 hg).2 (mem_half.1 hg).1 (rk_pos (mem_palette w.1.col i)) (rk_le (palette w.1.col) (w.1.col i))
    change offs b' (signalFor w.1.col (plc r α c t) b' X i).1 ^ 2 + (_ - (signalFor w.1.col (plc r α c t) b' X i).2) ^ 2 = _ at c4
    have full : σ = 1 := by
      by_contra h
      have h1 : σ < 1 := lt_of_le_of_ne s1 h
      refine ends (.inr ?_)
      have h3 : (offs b' (tgt r α c t l').1) ^ 2 + ((plc r α c t l').2 - (tgt r α c t l').2) ^ 2 = σ ^ 2 * (1 / 9) := by
        rw [← c4, top, e1, e2]; ring
      have h4 : σ ^ 2 < 1 := pow_lt_one₀ s0.le h1 two_ne_zero
      rw [h3]; linarith
    rw [full] at e1 e2
    exact Prod.ext (offs_inj D.b0' (by linarith)) (by linarith)
  · by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    have m0 : max (gap w.1.col (plc r α c t) X k) (gap w.1.col (plc r α c t) X k') < 0 := max_lt (by rw [gp]; linarith) (by rw [gp]; linarith)
    have m1 := le_max_left (gap w.1.col (plc r α c t) X k) (gap w.1.col (plc r α c t) X k')
    have m2 := le_max_right (gap w.1.col (plc r α c t) X k) (gap w.1.col (plc r α c t) X k')
    refine lured_ends (W := X + max (gap w.1.col (plc r α c t) X k) (gap w.1.col (plc r α c t) X k')) O n8 hH hN hJ K st first hE hE₂ home home' inw hc V hi high XY kk ik ik' hk hk' ?_ ?_ (by linarith) (.inl (by linarith))
    · nth_rw 1 [gp] at m1
      unfold rowOf row at m1 ⊢; linarith
    · nth_rw 1 [gp] at m2
      unfold rowOf row at m2 ⊢; linarith

/-- **What is left of `Drift`**: its two cases, each with the leader of the half of the misreader `Primed`. -/
def Lure (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  ∃ i a j, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a X ∧ a ≠ w.1.col i ∧ j ∈ halfOf (plc r α c t) b' ∧ 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j ∧
    (∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f ≤ 0) ∧ 3 / 4 ≤ gap w.1.col (plc r α c t) X i ∧ (plc r α c t l').2 = X ∧
    ((i = j ∧ Primed r α c b' l' i X t ∧ ∀ k, Inner w.1.n (plc r α c t k).1 → rowOf w.1.col (plc r α c t l').2 k - 7 / 12 ≤ (plc r α c t k).2) ∨
      (i ∈ halfOf (plc r α c t) b ∧ Primed r α c b l i X t ∧ offs b (tgt r α c t l).1 < 0 ∧ (plc r α c t l).2 = (plc r α c t l').2 ∧
        (∀ k ∈ halfOf (plc r α c t) b, rowOf w.1.col (plc r α c t l').2 k - 7 / 12 ≤ (plc r α c t k).2) ∧
        (Shallow r α c b' j (plc r α c t l').2 t ∨
          ∃ f g, f ∈ halfOf (plc r α c t) b' ∧ g ∈ halfOf (plc r α c t) b' ∧ f ≠ j ∧ g ≠ j ∧ ∃ u v, r.Epoch t u ∧ t < v ∧ v < u ∧ Fallen r α c b b' l l' j f g (plc r α c t l').2 v)))

/-- It is a part of `Drift`. -/
theorem Lure.drift (h : Lure r α c b b' l l' X t) : Drift r α c b b' l l' X t := by
  obtain ⟨i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, ⟨h, -, h'⟩ | ⟨h, -, h'⟩⟩ := h
  · exact ⟨i, a, j, h1, h2, h3, h4, h5, h6, h7, h8.ge, .inl ⟨h, h'⟩⟩
  · exact ⟨i, a, j, h1, h2, h3, h4, h5, h6, h7, h8.ge, .inr ⟨h, h'⟩⟩

/-- **`Drift` leads in time to the end of the start, or it is `Lure`.** -/
theorem over_or_lure (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (hE₂ : r.EpochsBetween (lostEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : Drift r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ Lure r α c b b' l l' X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  refine .inr ?_
  obtain ⟨i, a, j, h1, V, ne, hj, up, oth, h7, h8, ⟨ij, h'⟩ | ⟨hi, h, lv, h'⟩⟩ := h
  · have Q := primed_of O n8 hH hN hJ K st first hE hE₂ home home' inw h1.2.1 V (by rw [ij]; exact hj) h7 h8
    exact ⟨i, a, j, h1, V, ne, hj, up, oth, h7, Q.1, .inl ⟨ij, Q, h'⟩⟩
  · have Q := primed_of O.symm n8 hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first hE hE₂ home' home h h1.2.1 V hi h7 (by rw [lv]; exact h8)
    exact ⟨i, a, j, h1, V, ne, hj, up, oth, h7, lv.symm.trans Q.1, .inr ⟨hi, Q, h, lv, h'⟩⟩

/-! ## 5. The joined statements -/

/-- `InStray` with `Lure` in place of `Drift`. -/
structure InDrift (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InStray r α c b b' l l' X t
  why : (Foreign r α c X t ∧ Crest r α c b' l' X t ∧ Lure r α c b b' l l' X t) ∨
    (¬ Foreign r α c X t ∧ 3 ≤ (palette w.1.col).card ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchLeft r α c b b' l l' j X t)

/-- **`InStray` leads in time to the end of the start, or it is `InDrift`.** -/
theorem over_or_inDrift (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : InStray r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ InDrift r α c b b' l l' X t := by
  have inw := h.old.old.old.old.old.old.old.old.old.old.old.old.inw
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have E3 : r.EpochsBetween (lostEpochs J N) t T :=
    epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs SevenLastHomeFar.outEpochs lostEpochs; omega)
  rcases h.why with ⟨hf, hC, hS⟩ | h'
  · exact (over_or_lure D n8 hF hH hN hJ K st first E1 E3 home home' inw hS).imp id fun h1 => ⟨h, .inl ⟨hf, hC, h1⟩⟩
  · exact .inr ⟨h, .inr h'⟩

/-- `HomeStray` with its second part cut down to `InDrift`; `OutRest` is untouched. -/
def HomeDrift (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InDrift r α c b b' l l' X t)

/-- It is a part of `HomeStray`. -/
theorem HomeDrift.stray (h : HomeDrift r α c b b' l l' t) : HomeStray r α c b b' l l' t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp id fun h => h.old⟩

/-- **Case B with both leaders on their base columns, at least eight robots: over in time, or `HomeDrift` for one order of the two leaders.** -/
theorem over_or_homeDrift (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomeDrift r α c b b' l l' t ∨ HomeDrift r α c b' b l' l t := by
  rcases over_or_homeStray D n8 hF hH hN hJ K st first St home home' off hE with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, .inl h⟩)
  · exact (over_or_inDrift D n8 hF hH hN hJ K st first hE home home' h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact .inr (.inr ⟨X, R, .inl h⟩)
  · exact (over_or_inDrift D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first hE home' home h).imp id fun h => .inr ⟨X, R, .inr h⟩

end time

end SevenLastHomeInDrift

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
