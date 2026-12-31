module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInDrift

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: the residual `Lure`

Hub task 7926, after 7910 (`SevenLastHomeInDrift.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: `Primed` is cut down in both cases of `Lure` to a stronger condition on the state at `t`; no case is closed in full, and what follows a right call of the misreader is not treated.

**The state.**  At the first last step `t` after a rest both leaders are exactly on their base columns.  A follower `i` (*the misreader*) is called at `t` for a colour that is not its own, under the level `X`; it is `3/4` or more above its own row for `X`.  Its leader `p` is `Primed`: at the height `X`, with its target exactly at the signal point of `i` under `X`.
`q` is the other leader.  In case (1) `p = l'` and `q = l`; in case (2) `p = l` and `q = l'`, and both targets are strictly inside.

## Results

1. **A follower that is off its row for good ends the start** (`primed_ends`), every even `n ≥ 8`, any number of colours, every scheduler.  Let `k` be a follower beside `i`.  The start is over in time if `k` is under its row for `X` at `t`; or if `k` is above it, place and target, and is in the half of `i`, or the target of `q` is not strictly inside.
2. **What is left is `Ready`** (`ready_of`), a condition on the state at `t`: `Primed`; **no follower beside `i` is under its row for `X`**; and one that is above its row has its target not above it, or is in the half of `q` while the target of `q` is strictly inside.  Then two followers of the half of `q` are exactly on their rows (`Ready.exact`).
   Before, one follower beside `i` could be under its row, and nothing was known of the targets.
3. **The residual** (`over_or_snare`, `over_or_inLure`, `over_or_homeLure`): `Snare` in place of `Lure`.  In both cases the followers of the half of `l'` other than `j` are now exactly on their rows for `X`.  `Snare.lure` and `HomeLure.drift` give the containment in the old ones.

## Why

* **Only one level can be seen, and only at one place of the leader** (`one_level`).  Two followers of the half of `q` are not above their rows for `X`, so nobody reads a level above `X` (not even with an error of `1/4`, since `i` is `3/4` too high).  So a robot other than `i` can only see a service with `i` on its way down, and `p` at a signal point of `i` under a level `Ξ ≤ X`.
  Up to its next look `p` is on the way from its base point to the signal point under `X`, and that way meets a signal point under `Ξ ≤ X` only at its end, with `Ξ = X` (`Within3.level`).  After a look without a good view `p` leaves outwards on one height, and this gives nothing new (`Within3.out`).
* **There every other follower must fit `X`** (`blank_misfit`): it is on its row, or on its way down with its own leader at its signal point.  A follower under its row does not, and neither does one above it that nobody can call: `p` is at the point of `i`, and `q` is not inside.  So `i` is never called rightly either (`Barred.next`).
* **The follower `k` itself is an exception.**  It does not know its colour; under its row it may stand on the row of another colour and see a good service.  So `SevenLastHomeInStray.Alone`, where only `i` sees a level, is false here, and `Apart` allows `i` and `k`.  A look of `k` does not lift it, and above its row it stays (`Barred.look_off`).
* The end is that of `SevenLastHomeInStray.alone_ends`: `p` stays on one height, or leaves its base outwards.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Bounds* are `hH : Low` (at the start no leader is more than `H` over a robot), `hN` and `hJ` (lower bounds for `N` and `J`); *Frame* is `hF : IsFrame`.
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Exit* is `hE` with `SevenLooseReturn.outEpochs N` epochs from `t` to `T`; *Dark* is `lostEpochs J N` epochs from `t` to `T`; *Long* is `crestEpochs` of them.
*In time* is `ht : t ≤ T`.  *Team* is `tm` (the team on its columns).  *Misread* is `hc` (`i` looks at `t`), `V : Views` of `i` at the level `X` for a colour `a`, `hi` (`i` in the half of `l'`), `high` (`i` is `3/4` or more above its row for `X`), `Q : Primed` for `l'` and `i`.
*View* is Team, `ho` (even size), `hl` (the leader `l` of the base `b`), `high` (it is at `Y - 1/3` or higher), `ceil` (`i` at `Y - 1` or lower), `hi` (`i` in its half), `S : Within3` for `W`, `raise` (`i` is `3/4` or more above its row for `Z`), `io` (`i ≠ o`), `hp`, `hq`, `pq`, `lp`, `lq` (two followers not above their rows for `Z`), `ZW` (`Z ≤ W`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`primed_ends`** | Open, Eight, Bounds, Rooted, Exit, Dark, Home, Misread, `ik` (`i ≠ k`), `hk` (`k` a follower), `off` (`k` is under its row for `X`; or above it, place and target, and in the half of `l'`, or the target of `l` is not strictly inside) | PROVED: contradiction, so the start is over by `T` |
| **`ready_of`** | Open, Eight, Bounds, Rooted, Exit, Dark, Home, Misread | PROVED: `Ready` for `l'`, `l` and `i` |
| `Ready.exact`; `two_low` | `Q : Ready`, Team, Duo, Eight, `V`, `hi` (as in Misread); the same without `Q` | PROVED: two followers of the half of `l` are exactly on their rows for `X`; not above them |
| **`over_or_snare`** | Duo, Eight, Frame, Bounds, Rooted, Exit, Dark, Home, `h : Lure` | PROVED: over in time, or `Snare` |
| **`over_or_inLure`** | Duo, Eight, Frame, Bounds, Rooted, Long, Home, `h : InDrift` | PROVED: over in time, or `InLure` |
| **`over_or_homeLure`** | Duo, Eight, Frame, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Long | PROVED: over in time, or `HomeLure` for one of the two leaders |
| `Snare.lure`; `HomeLure.drift` | `h : Snare`, Team; `h : HomeLure` | PROVED: `Lure`; `HomeDrift` |
| `Barred.ends` | `S : Barred` at `t`, Open, Eight, Bounds, `rim₀` (if `l` is `2/5` or more outside, so is its target), Dark | PROVED: contradiction |
| `Barred.next`; `Barred.sink_next`; `Barred.look_off` | `S : Barred`, Open, Eight, In time; for `look_off` also `hl` (`k` looks) | PROVED: `Barred` after one event, or `l'` is outside, place and target, on one height; no other target above its place; the look of `k` |
| `Barred.apart`; `Barred.lead_next` | `S : Barred`, Open, In time | PROVED: `Apart`; one event of `l'` |
| `Barred.other`; `Barred.misfit`; `Barred.mate`; `Barred.below`; `Barred.blank` | `S : Barred`, Duo; for `other` also `hp` (`p` in the half of `l`); for `blank` also Team, `io`, `ko` (`o` is neither `i` nor `k`) | PROVED: `i ≠ p`; `Misfit`; a third follower far under `l'`; `Below`; `Blank` for `o` |
| `one_level` | View, `hc`, `cf` (the colours that `o` can think of), `hS` (`o` sees a service or a final phase under `Ξ`) | PROVED: it is a service under `W`, and `l` is at the signal point of `i`, one view |
| `blank_misfit` | View, `hk`, `ik`, `ko` (a follower `k`, neither `i` nor `o`), `M : Misfit` of `k` for `W` | PROVED: `Blank` for `o`, one view |
| `Within3.level` | `S : Within3`, `h1`, `h2`, `h3` (the point is inside, under `Ξ`, at distance `1/3` from the base point), `h` (`Ξ ≤ W`) | PROVED: `Ξ = W` |
| `Within3.mix`; `Within3.out` | `hb` (`b ≠ 0`), `S`, `S'` (two such points), `g0`, `g1` (a part of the way); `S : Within3`, `h1`, `h2` (outwards, or `2/5` outside, on one height) | PROVED |
| `Within3`, `Misfit`, `Apart`, `Barred`, `Ready`, `Snare`, `InLure`, `HomeLure` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **What follows `InLure`**, and which of its cases occur at a first last step.  In full they are, all with `n = 8` and the fields of `InDrift`:
  * *case (1), `Ready` for `l'`*: a misread colour, `Crest`, the misreader is `j` itself, `3/4` or more above its own row, `l'` at the height `X` with its target exactly at the signal point of `j` under `X`; the other followers of the half of `l'` are exactly on their rows for `X`, those of the half of `l` are not under them, and two of these are exactly on them;
    a follower above its row has its target on the row or lower, or the target of `l` is strictly inside;
  * *case (2), `Ready` for `l`*: a misread colour, `Crest`, the misreader `i` in the half of `l`, `3/4` or more above its own row, both leaders at the height `X`, the target of `l` exactly at the signal point of `i` under `X`, that of `l'` strictly inside; the followers of the half of `l'` other than `j` are exactly on their rows for `X`, `j` is above its row, and no follower of the half of `l` beside `i` is under its row,
    nor above it with its target above it too; and `j` is `Shallow` for `X`, or the run passes through `Fallen` for `X` within one epoch.  **The last is still a condition on a later state**; it was not replaced;
  * *no misread colour, `Perch`* with at least three colours and `PerchLeft`.  Nothing new here.
  None of them is shown to end, nor to be impossible, and no run with one of them is given.  Nor is a run given with one of the states of `Lure` that are taken out here.
* **After a right call of the misreader** nothing is proved.  The open point is a follower that is exactly on its row at `t` with an old target under it (its target is not restricted by `Ready`): it can be on its row at the call and sink later.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomeLure` as it is, for every even `n ≥ 8`.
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

namespace SevenLastHomeInLure

/-! ## 1. Points not beyond a signal point -/

section near

open SevenReturns (offs_mix)

variable {b W Ξ γ : ℝ} {z z' : ℝ × ℝ}

/-- **The point `z` is not beyond the signal points under `W`**: as `SevenLastHomeInDrift.ShortOf`, with `1/3` allowed. -/
def Within3 (b W : ℝ) (z : ℝ × ℝ) : Prop := ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ -offs b z.1 ≤ p ∧ W - z.2 ≤ q ∧ p ^ 2 + q ^ 2 ≤ 1 / 9

/-- Such a point is at a signal point under a level `Ξ ≤ W` only for `Ξ = W`. -/
theorem Within3.level (S : Within3 b W z) (h1 : offs b z.1 < 0) (h2 : z.2 < Ξ) (h3 : (offs b z.1) ^ 2 + (Ξ - z.2) ^ 2 = 1 / 9) (h : Ξ ≤ W) : Ξ = W := by
  obtain ⟨p, q, -, -, a1, a2, a3⟩ := S
  refine le_antisymm h (not_lt.1 fun hlt => ?_)
  have e1 : (-offs b z.1) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (by linarith) a1 2
  have e2 : (Ξ - z.2) ^ 2 < q ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
  rw [neg_sq] at e1
  linarith

theorem Within3.mix (hb : b ≠ 0) (S : Within3 b W z) (S' : Within3 b W z') (g0 : 0 ≤ γ) (g1 : γ ≤ 1) : Within3 b W (partWay z z' γ) := by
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
    rw [e]
    linarith [mul_le_mul_of_nonneg_left a3 g2, mul_le_mul_of_nonneg_left a3' g0]

theorem Within3.out (S : Within3 b W z) (h1 : min (2 / 5) (offs b z.1) ≤ offs b z'.1) (h2 : z'.2 = z.2) : Within3 b W z' := by
  obtain ⟨p, q, p0, q0, a1, a2, a3⟩ := S
  refine ⟨p, q, p0, q0, ?_, by rw [h2]; exact a2, a3⟩
  rcases min_le_iff.1 h1 with h | h <;> linarith

end near

/-! ## 2. One view -/

section view

open SevenLastBadInside (Shown)
open SevenLastHomeWide (Mem)
open SevenLastHomeInPerchThree (lead_le foll_ge)
open SevenLastHomeInStray (Blank)
open SevenLastHomeInDrift (serve_ge)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {f i k l o p q : Fin n} {b h W Y Z Ξ : ℝ}

/-- **Only one level can be seen.**  The follower `i` is `3/4` or more above its row for `Z`, its leader `l` is up and not beyond the signal points under `W`, and two followers `p`, `q` are not above their rows for `Z ≤ W`.  If another robot sees a level, then it sees a service, the level is `W`, and `l` is exactly at the
signal point of `i` under `W`. -/
theorem one_level (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (high : Y - 1 / 3 ≤ (x l).2) (ceil : (x i).2 ≤ Y - 1) (hi : Mem x b i) (S : Within3 b W (x l))
    (raise : rowOf col Z i + 3 / 4 ≤ (x i).2) (io : i ≠ o) (hp : Foll n (x p).1) (hq : Foll n (x q).1) (pq : p ≠ q) (lp : (x p).2 ≤ rowOf col Z p) (lq : (x q).2 ≤ rowOf col Z q)
    (ZW : Z ≤ W) (hc : ∀ j, c j ∈ palette col) (cf : ∀ f, f ≠ o → Foll n (x f).1 → c f = col f)
    (hS : InService n (palette col) (Shown x c h) Ξ ∨ InFinal n (palette col) (Shown x c h) Ξ) :
    InService n (palette col) (Shown x c h) Ξ ∧ Ξ + h = W ∧ x l = signalFor col x b W i := by
  have h1 := lead_le tm ho hl hc hS
  have fi := hi.1.foll
  obtain ⟨u, uo, hu, lu⟩ : ∃ u, u ≠ o ∧ Foll n (x u).1 ∧ (x u).2 ≤ rowOf col Z u := by
    by_cases h : p = o
    · exact ⟨q, fun h' => pq (h.trans h'.symm), hq, lq⟩
    · exact ⟨p, h, hp, lp⟩
  have h2 := foll_ge hu hS
  rw [cf u uo hu] at h2
  unfold rowOf row at raise lu
  rcases hS with hS | hS
  · refine ⟨hS, ?_⟩
    rcases hS.2.1 _ (Shown.mem i) fi with (h3 | h3) | ⟨β₀, hβ, hown, -, l₀, hl₀, hw, hpt⟩
    · have h3 : (x i).2 - h = Ξ := h3
      linarith
    · have h3 : (x i).2 - h = Ξ - ((rk (palette col) (c i) : ℝ) + 1 / 2) := h3
      rw [cf i io fi] at h3; linarith
    · obtain ⟨j, rfl⟩ := Shown.ex hl₀
      obtain rfl : β₀ = b := own_unique hβ hl.1 (tm.onCol fi) hown hi.2
      obtain rfl := tm.lead_one ⟨hβ, hw⟩ hl
      have h4 := serve_ge hu hS
      rw [cf u uo hu] at h4
      obtain ⟨s1, s2, -, s4⟩ := SevenRowGroups.sig_point (Ξ := Ξ) tm.n5 ho hβ (tm.onCol fi) hown fi (rk_pos (hc i)) (rk_le (palette col) (c i))
      have h5 : ((x j).1, (x j).2 - h) = sig n (palette col).card β₀ Ξ (x i).1 (rk (palette col) (c i)) := hpt
      have h6 := h5
      rw [← h5] at s1 s2 s4
      have e1 : Ξ + h = W := S.level (Ξ := Ξ + h) s1 (by linarith [show (x j).2 - h < Ξ from s2]) (by rw [← s4]; ring) (by linarith)
      refine ⟨e1, ?_⟩
      rw [cf i io fi] at h6
      have a1 := congrArg Prod.fst h6
      have a2 := congrArg Prod.snd h6
      refine Prod.ext a1 ?_
      unfold sig at a2
      unfold signalFor sig
      simp only at a2 ⊢
      rw [← e1]; linarith
  · exfalso
    have h3 : |(x i).2 - h - (Ξ - ((rk (palette col) (c i) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hS.1 _ (Shown.mem i) fi).1
    rw [cf i io fi] at h3
    linarith [(abs_le.1 h3).2]

/-- **`k` does not fit the level `W`**: it is under its row; or above it and under `W`, and no leader is at its signal point, since it is in the half of `b`, where the leader is at another point, or the other leader is not strictly inside. -/
def Misfit (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (b W : ℝ) (k : Fin n) : Prop :=
  (x k).2 < rowOf col W k ∨ ((rowOf col W k < (x k).2 ∧ (x k).2 < W) ∧ (Own b (x k).1 ∨ ∀ β p, Leads x β p → β ≠ b → 0 ≤ offs β (x p).1))

/-- **If moreover some follower `k` does not fit `W`, every robot but `i` and `k` sees no level.** -/
theorem blank_misfit (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (high : Y - 1 / 3 ≤ (x l).2) (ceil : (x i).2 ≤ Y - 1) (hi : Mem x b i) (S : Within3 b W (x l))
    (raise : rowOf col Z i + 3 / 4 ≤ (x i).2) (io : i ≠ o) (hp : Foll n (x p).1) (hq : Foll n (x q).1) (pq : p ≠ q) (lp : (x p).2 ≤ rowOf col Z p) (lq : (x q).2 ≤ rowOf col Z q)
    (ZW : Z ≤ W) (hk : Foll n (x k).1) (ik : i ≠ k) (ko : k ≠ o) (M : Misfit x col b W k) : Blank x col o := fun c h Ξ hc cf hS => by
  obtain ⟨hS, e1, e2⟩ := one_level tm ho hl high ceil hi S raise io hp hq pq lp lq ZW hc cf hS
  have k0 := rowOf_le col W k
  have ck := cf k ko hk
  have er : ∀ y : ℝ, y - h = Ξ - ((rk (palette col) (c k) : ℝ) + 1 / 2) ↔ y = rowOf col W k := fun y => by
    unfold rowOf row; rw [ck]; constructor <;> intro h <;> linarith
  rcases hS.2.1 _ (Shown.mem k) hk with (h3 | h3) | ⟨β₀, hβ, hown, ⟨h3, -⟩, l₀, hl₀, hw, hpt⟩
  · have h3 : (x k).2 - h = Ξ := h3
    rcases M with M | ⟨⟨-, M⟩, -⟩ <;> linarith
  · have h3 := (er _).1 h3
    rcases M with M | ⟨⟨M, -⟩, -⟩ <;> linarith
  · obtain ⟨j, rfl⟩ := Shown.ex hl₀
    have h3 : Ξ - ((rk (palette col) (c k) : ℝ) + 1 / 2) < (x k).2 - h := h3
    rcases M with M | ⟨-, M⟩
    · unfold rowOf row at M
      rw [ck] at h3; linarith
    have hj : Leads x β₀ j := ⟨hβ, hw⟩
    have h5 : ((x j).1, (x j).2 - h) = sig n (palette col).card β₀ Ξ (x k).1 (rk (palette col) (c k)) := hpt
    by_cases hb : β₀ = b
    · subst hb
      obtain rfl := tm.lead_one hj hl
      rw [ck] at h5
      have a1 := congrArg Prod.fst h5
      have a2 := congrArg Prod.snd h5
      have e3 : x j = signalFor col x β₀ W k := by
        refine Prod.ext a1 ?_
        unfold sig at a2
        unfold signalFor sig
        simp only at a2 ⊢
        rw [← e1]; linarith
      exact ik (tm.signal_inj hβ hi.1.foll hi.2 hk hown zero_le_one le_rfl (by rw [← e3, e2]; unfold onWay; ext <;> simp)).2
    · have h4 := (SevenRowGroups.sig_point (Ξ := Ξ) tm.n5 ho hβ (tm.onCol hk) hown hk (rk_pos (hc k)) (rk_le _ _)).1
      rw [← h5] at h4
      rcases M with M | M
      · exact hb (own_unique hβ hl.1 (tm.onCol hk) hown M)
      · exact absurd (M β₀ j hj hb) (not_le.2 h4)

end view

/-! ## 3. The state, and its end -/

section event

open SevenOver (HomeX)
open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenReturns (offs_mix)
open SevenLastManyEightRest (Off rim_next)
open SevenLastHomeWide (Mem)
open SevenLastHomeInPerchThree (Up Held row_deep)
open SevenLastAloneAfter (dark_over darkEpochs)
open SevenLastHomeInCrestEight (lostEpochs)
open SevenLastHomeInStray (Below Blank le_next ge_next gt_next mem_next look_high)
open SevenLastHomeInDrift (look_kinds)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Y : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i k p : Fin w.1.n} {t T N J : ℕ}

/-- **What one event needs, with two exceptions** `i` and `k`: `SevenLastHomeInStray.Alone`, but `k` may see a level too. -/
structure Apart (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' i k : Fin w.1.n) (t : ℕ) : Prop where
  no_home : ¬ ∃ H, HomeX (plc r α c t) H
  snd : ¬ Snd w.1.col (plc r α c t) l
  snd' : ¬ Snd w.1.col (plc r α c t) l'
  stay : ∀ j, i ≠ j → k ≠ j → Inner w.1.n (plc r α c t j).1 → tgt r α c (t + 1) j = tgt r α c t j

/-- **The state**: `i` is a raised follower in the half of the leader `l'`, which is up and not beyond the signal points under `Y`, with its target; two followers of the other half are not above their rows for a level `Z ≤ Y`, and `i` is `3/4` or more above its row for `Z`, with its target; no other target is above its
place; and the follower `k` is off its row for `Y` for good. -/
structure Barred (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Y : ℝ) (l l' i k : Fin w.1.n) (t : ℕ) : Prop where
  mem : Mem (plc r α c t) b' i
  up : Up r α c b' Y l' t
  near : Within3 b' Y (plc r α c t l') ∧ Within3 b' Y (tgt r α c t l')
  ceil : (plc r α c t i).2 ≤ Y - 1 ∧ (tgt r α c t i).2 ≤ Y - 1
  sink : ∀ j, i ≠ j → Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2
  lev : ∃ Z ≤ Y, (rowOf w.1.col Z i + 3 / 4 ≤ (plc r α c t i).2 ∧ rowOf w.1.col Z i + 3 / 4 ≤ (tgt r α c t i).2) ∧
    ∃ p q, p ≠ q ∧ (Mem (plc r α c t) b p ∧ Mem (plc r α c t) b q) ∧ (plc r α c t p).2 ≤ rowOf w.1.col Z p ∧ (plc r α c t q).2 ≤ rowOf w.1.col Z q
  ik : i ≠ k
  foll : Inner w.1.n (plc r α c t k).1
  off : (plc r α c t k).2 < rowOf w.1.col Y k ∨
    ((rowOf w.1.col Y k < (plc r α c t k).2 ∧ rowOf w.1.col Y k < (tgt r α c t k).2 ∧ (plc r α c t k).2 < Y) ∧ (Own b' (plc r α c t k).1 ∨ Held r α c b l t))

namespace Barred

theorem other (S : Barred r α c b b' Y l l' i k t) (D : Duo r α c e b b' l l') (hp : Mem (plc r α c t) b p) : i ≠ p := fun h => by
  subst h
  exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 ⟨e i, (e i).isLt, Settle.inner_at D.n5 (D.cells t) hp.1⟩ hp.2 S.mem.2)

theorem misfit (S : Barred r α c b b' Y l l' i k t) (D : Duo r α c e b b' l l') : Misfit (plc r α c t) w.1.col b' Y k :=
  S.off.imp id fun ⟨⟨h1, _, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, h3.imp id fun h β p hp hβ => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · exact h.1
    · exact absurd rfl hβ⟩

/-- A follower beside `i` and `k` that is far under `l'`. -/
theorem mate (S : Barred r α c b b' Y l l' i k t) (D : Duo r α c e b b' l l') : ∃ d, i ≠ d ∧ k ≠ d ∧ Inner w.1.n (plc r α c t d).1 ∧ (plc r α c t d).2 ≤ Y - 3 / 2 ∧ (tgt r α c t d).2 ≤ Y - 3 / 2 := by
  obtain ⟨Z, ZY, -, p, q, pq, ⟨mp, mq⟩, lp, lq⟩ := S.lev
  have go : ∀ {d}, Mem (plc r α c t) b d → (plc r α c t d).2 ≤ rowOf w.1.col Z d → k ≠ d → ∃ d, i ≠ d ∧ k ≠ d ∧ Inner w.1.n (plc r α c t d).1 ∧ (plc r α c t d).2 ≤ Y - 3 / 2 ∧ (tgt r α c t d).2 ≤ Y - 3 / 2 := fun {d} md ld kd => by
    have h1 := row_deep (w := w) Z d
    exact ⟨d, S.other D md, kd, md.1, by linarith, by linarith [S.sink d (S.other D md) md.1]⟩
  by_cases h : k = p
  · exact go mq lq fun h' => pq (h.symm.trans h')
  · exact go mp lp h

theorem below (S : Barred r α c b b' Y l l' i k t) (D : Duo r α c e b b' l l') : Below r α c Y t := by
  obtain ⟨d, -, -, hd, h1, h2⟩ := S.mate D
  exact ⟨d, hd, by linarith, by linarith⟩

/-- Every robot but `i` and `k` sees no level. -/
theorem blank (S : Barred r α c b b' Y l l' i k t) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) {o : Fin w.1.n} (io : i ≠ o) (ko : k ≠ o) : Blank (plc r α c t) w.1.col o := by
  obtain ⟨Z, ZY, ⟨h, -⟩, p, q, pq, ⟨mp, mq⟩, lp, lq⟩ := S.lev
  exact blank_misfit tm D.even (D.lead' t) S.up.high.1 S.ceil.1 S.mem S.near.1 h io mp.1.foll mq.1.foll pq lp lq ZY S.foll.foll S.ik ko (S.misfit D)

theorem apart (S : Barred r α c b b' Y l l' i k t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : Apart r α c l l' i k t := by
  have D := O.duo
  have nh : ¬ ∃ H, HomeX (plc r α c t) H := by
    rintro ⟨H, h, h', -⟩
    obtain ⟨d, hd, h1, -⟩ := S.below D
    have h2 := h d hd
    obtain ⟨⟨h3, -⟩, h4⟩ := h' b' l' (D.lead' t)
    linarith [S.up.high.1, S.up.inn]
  have lead : ∀ {β o}, Leads (plc r α c t) β o → ∀ {j}, Inner w.1.n (plc r α c t j).1 → j ≠ o := fun ho _ hj h => hj _ ho.1 (by rw [h]; exact ho.2)
  have dark : ∀ {β o}, Leads (plc r α c t) β o → ¬ Snd w.1.col (plc r α c t) o := fun {β o} ho => by
    by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
    · obtain ⟨β, q, hq, h⟩ := out
      exact SevenMixed.out_not_snd hq h (SevenRowGroups.ne_zero D.n5 D.even hq.1) o
    · exact (S.blank D (team_le D fun β p hp => not_lt.1 fun h => out ⟨β, p, hp, h⟩) (lead ho S.mem.1) (lead ho S.foll)).not_snd
  refine ⟨nh, dark (D.lead t), dark (D.lead' t), fun j ij kj hj => ?_⟩
  rcases D.one t j with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, hT⟩
  · exact e2
  rw [e0]
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := out
    exact SevenLastInsideOld.out_still O ht hj hT hp h
  have tm := team_le D fun β p hp => not_lt.1 fun h => out ⟨β, p, hp, h⟩
  refine (SevenLastBadInside.gate tm (O.no_wait ht) nh hj.foll hT).resolve_right ?_
  rintro ⟨c, hc, cf, Ξ, hS⟩
  exact S.blank D tm ij kj c _ Ξ hc cf hS

/-- **A look of `k`**: its new target is not above its place, and if `k` is not under its row for `Y`, it stays. -/
theorem look_off (S : Barred r α c b b' Y l l' i k t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (hl : r.Looks t k) :
    (tgt r α c (t + 1) k).2 ≤ (plc r α c t k).2 ∧ (¬ (plc r α c t k).2 < rowOf w.1.col Y k → tgt r α c (t + 1) k = plc r α c t k) := by
  have D := O.duo
  have A := S.apart O ht
  obtain ⟨-, -, hT⟩ := D.look hl
  by_cases hz : tgt r α c (t + 1) k = plc r α c t k
  · exact ⟨by rw [hz], fun _ => hz⟩
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := out
    exact absurd (SevenLastInsideOld.out_still O ht S.foll hT hp h) hz
  have tm := team_le D fun β p hp => not_lt.1 fun h => out ⟨β, p, hp, h⟩
  obtain ⟨Z, ZY, ⟨raise, -⟩, p, q, pq, ⟨mp, mq⟩, lp, lq⟩ := id S.lev
  obtain ⟨c', hc, cf, Ξ₀, hS⟩ := (SevenLastBadInside.gate tm (O.no_wait ht) A.no_home S.foll.foll hT).resolve_left hz
  obtain ⟨-, -, e2⟩ := one_level tm D.even (D.lead' t) S.up.high.1 S.ceil.1 S.mem S.near.1 raise S.ik mp.1.foll mq.1.foll pq lp lq ZY hc cf hS
  have inw : offs b' (plc r α c t l').1 < 0 := by
    rw [e2]
    exact (SevenRowGroups.sig_point D.n5 D.even (D.lead' t).1 (tm.onCol S.mem.1.foll) S.mem.2 S.mem.1.foll (rk_pos (mem_palette _ _)) (rk_le _ _)).1
  obtain ⟨β, o, Ξ, κ, R, -, h⟩ := SevenLateSignals.gate_both tm (by omega) D.even (O.no_wait ht) A.no_home S.foll.foll hT hz
    ⟨b', l', D.lead' t, fun h => by rw [h, SevenRowGroups.offs_base D.b0'] at inw; exact lt_irrefl _ inw⟩
  refine ⟨h, fun hn => ?_⟩
  exfalso
  obtain ⟨-, hoff⟩ := S.off.resolve_left hn
  obtain ⟨s1, s2, -, -⟩ := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even R.lead.1 (tm.onCol S.foll.foll) R.own S.foll.foll R.k1 R.k2
  rw [← R.point] at s1 s2
  by_cases hβ : β = b'
  · subst hβ
    obtain rfl := tm.lead_one R.lead (D.lead' t)
    obtain ⟨u, ku, hu, lu⟩ : ∃ u, u ≠ k ∧ Foll w.1.n (plc r α c t u).1 ∧ (plc r α c t u).2 ≤ rowOf w.1.col Z u := by
      by_cases h : p = k
      · exact ⟨q, fun h' => pq (h.trans h'.symm), mq.1.foll, lq⟩
      · exact ⟨p, h, mp.1.foll, lp⟩
    have h1 : Ξ ≤ Z := by
      have k0 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col u) := Nat.cast_nonneg _
      unfold rowOf row at lu
      rcases R.other u hu ku with (h | h) | ⟨h, -⟩
      · linarith
      · unfold rowOf row at h; linarith
      · unfold rowOf row at h; linarith
    unfold rowOf row at raise
    rcases R.half i S.mem.1.foll S.mem.2 S.ik with h | h
    · linarith [S.ceil.1, S.up.high.1]
    · unfold rowOf row at h; linarith
  · rcases hoff with h | h
    · exact hβ (own_unique R.lead.1 (D.lead' t).1 (tm.onCol S.foll.foll) R.own h)
    · rcases D.third R.lead with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
      · exact absurd h.1 (not_le.2 s1)
      · exact hβ rfl

/-- **One event of `l'`**: it stays up and near, or it leaves its base outwards on one height; a look of it is level. -/
theorem lead_next (S : Barred r α c b b' Y l l' i k t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) :
    (r.Looks t l' → (tgt r α c (t + 1) l').2 = (plc r α c t l').2) ∧
    ((Up r α c b' Y l' (t + 1) ∧ Within3 b' Y (plc r α c (t + 1) l') ∧ Within3 b' Y (tgt r α c (t + 1) l')) ∨
      (0 < offs b' (plc r α c (t + 1) l').1 ∧ 0 < offs b' (tgt r α c (t + 1) l').1) ∧ Y - 1 / 3 ≤ (plc r α c (t + 1) l').2 ∧ (tgt r α c (t + 1) l').2 = (plc r α c (t + 1) l').2) := by
  have D := O.duo
  have A := S.apart O ht
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨⟨u1, u2⟩, u3, u4⟩ := id S.up
  obtain ⟨n1, n2⟩ := S.near
  have lev : r.Looks t l' → (tgt r α c (t + 1) l').2 = (plc r α c t l').2 := fun hl => by
    obtain ⟨m, ⟨-, hm⟩, h1⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' (D.look hl).2.2 (by linarith) A.no_home (O.no_wait ht) A.snd'
    obtain ⟨d, hd, h2, -⟩ := S.below D
    have h3 := hm d hd
    rcases h1 with h1 | ⟨h1, -⟩ | ⟨-, -, h1⟩
    · linarith
    · exact h1
    · linarith
  refine ⟨lev, ?_⟩
  have h1 := ge_next D u1 u2
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · have near' : Within3 b' Y (plc r α c (t + 1) l') ∧ Within3 b' Y (tgt r α c (t + 1) l') := ⟨by rw [e1]; exact n1.mix D.b0' n2 g0 g1, by rw [e2]; exact n2⟩
    have x1 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1, SevenOver.part_fst, offs_mix D.b0']
    have x2 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1, SevenOver.part_snd]
    rcases le_or_gt (offs b' (tgt r α c t l').1) 0 with h | h
    · refine .inl ⟨⟨⟨h1, by rw [e2]; exact u2⟩, ?_, .inl (by rw [e2]; exact h)⟩, near'⟩
      rw [x1]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (neg_nonneg.2 u3), mul_nonneg g0 (neg_nonneg.2 h)]
    · have h2 := u4.resolve_left (not_le.2 h)
      have h3 : (tgt r α c (t + 1) l').2 = (plc r α c (t + 1) l').2 := by rw [e2, x2, h2]; ring
      rcases le_or_gt (offs b' (plc r α c (t + 1) l').1) 0 with h4 | h4
      · exact .inl ⟨⟨⟨h1, by rw [e2]; exact u2⟩, h4, .inr h3⟩, near'⟩
      · exact .inr ⟨⟨h4, by rw [e2]; exact h⟩, h1, h3⟩
  · have h2 := lev hl
    exact .inl ⟨⟨⟨h1, by rw [h2]; exact u1⟩, by rw [e1]; exact u3, .inr (by rw [h2, e1])⟩, by rw [e1]; exact n1, n1.out (D.bad_mono hl ⟨A.no_home, A.snd'⟩).1 h2⟩

/-- No other target is above its place after one event. -/
theorem sink_next (S : Barred r α c b b' Y l l' i k t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) :
    ∀ j, i ≠ j → Inner w.1.n (plc r α c (t + 1) j).1 → (tgt r α c (t + 1) j).2 ≤ (plc r α c (t + 1) j).2 := fun j ij hj => by
  have D := O.duo
  have hj := D.inner t hj
  by_cases kj : k = j
  · subst kj
    rcases D.one t k with ⟨γ, -, -, -, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2]; exact ge_next D (S.sink k ij hj) le_rfl
    · rw [e1]; exact (S.look_off O n8 ht hl).1
  · rw [(S.apart O ht).stay j ij kj hj]
    exact ge_next D (S.sink j ij hj) le_rfl

/-- **One event**: the state goes on, or `l'` leaves its base outwards on one height. -/
theorem next (S : Barred r α c b b' Y l l' i k t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) : Barred r α c b b' Y l l' i k (t + 1) ∨
    (0 < offs b' (plc r α c (t + 1) l').1 ∧ 0 < offs b' (tgt r α c (t + 1) l').1) ∧ Y - 1 / 3 ≤ (plc r α c (t + 1) l').2 ∧ (tgt r α c (t + 1) l').2 = (plc r α c (t + 1) l').2 := by
  have D := O.duo
  have A := S.apart O ht
  refine (S.lead_next O ht).2.imp (fun ⟨U, near'⟩ => ?_) id
  have sink := S.sink_next O n8 ht
  have fall : ∀ {j y}, i ≠ j → Inner w.1.n (plc r α c t j).1 → (plc r α c t j).2 ≤ y → (plc r α c (t + 1) j).2 ≤ y := fun ij hj h => le_next D h ((S.sink _ ij hj).trans h)
  have col1 := D.column (t + 1) S.foll
  have off' : (plc r α c (t + 1) k).2 < rowOf w.1.col Y k ∨
      ((rowOf w.1.col Y k < (plc r α c (t + 1) k).2 ∧ rowOf w.1.col Y k < (tgt r α c (t + 1) k).2 ∧ (plc r α c (t + 1) k).2 < Y) ∧ (Own b' (plc r α c (t + 1) k).1 ∨ Held r α c b l (t + 1))) := by
    by_cases hlow : (plc r α c t k).2 < rowOf w.1.col Y k
    · exact .inl ((fall S.ik S.foll le_rfl).trans_lt hlow)
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := S.off.resolve_left hlow
    refine .inr ⟨⟨gt_next D h1 h2, ?_, (fall S.ik S.foll le_rfl).trans_lt h3⟩, ?_⟩
    · rcases D.one t k with ⟨γ, -, -, -, e2⟩ | ⟨hl, -, -, -⟩
      · rw [e2]; exact h2
      · rw [(S.look_off O n8 ht hl).2 hlow]; exact h1
    · refine h4.imp (fun h => by rw [col1]; exact h) fun ⟨a1, a2⟩ => ?_
      rcases D.one t l with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · refine ⟨?_, by rw [e2]; exact a2⟩
        rw [e1, SevenOver.part_fst, offs_mix D.b0]
        nlinarith [mul_nonneg g0 a2, mul_nonneg (sub_nonneg.2 g1) a1]
      · exact ⟨by rw [e1]; exact a1, (le_min (by norm_num) a1).trans (D.symm.bad_mono hl ⟨A.no_home, A.snd⟩).1⟩
  obtain ⟨Z, ZY, ⟨r1, r2⟩, p, q, pq, ⟨mp, mq⟩, lp, lq⟩ := S.lev
  have ip := S.other D mp
  have iq := S.other D mq
  have same : tgt r α c (t + 1) i = tgt r α c t i ∨ tgt r α c (t + 1) i = plc r α c t i → Barred r α c b b' Y l l' i k (t + 1) := fun h =>
    ⟨mem_next D S.mem, U, near', ⟨le_next D S.ceil.1 S.ceil.2, by rcases h with h | h <;> rw [h]; exacts [S.ceil.2, S.ceil.1]⟩, sink,
      ⟨Z, ZY, ⟨ge_next D r1 r2, by rcases h with h | h <;> rw [h]; exacts [r2, r1]⟩, p, q, pq, ⟨mem_next D mp, mem_next D mq⟩, fall ip mp.1 lp, fall iq mq.1 lq⟩,
      S.ik, D.inner _ S.foll, off'⟩
  rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨hl, -, e1, hT⟩
  · exact same (.inl e2)
  rcases look_kinds O n8 ht A.no_home S.mem.1 hl with h | ⟨tm, home | ⟨β, o, Ξ, κ, R⟩⟩
  · exact same (.inr h)
  · rcases look_high tm D.even n8 home hT (D.lead' t).1 (D.lead t).1 D.ne.symm S.mem mp mq pq lp lq r1 with h | ⟨Ξ, h1, ⟨h2, h3⟩, h4, p', q', pq', ⟨mp', mq'⟩, lp', lq'⟩
    · exact same (.inr h)
    refine ⟨mem_next D S.mem, U, near', ⟨le_next D S.ceil.1 S.ceil.2, ?_⟩, sink, ⟨Ξ, h1.trans ZY, ⟨by rw [e1]; exact h2, h3⟩, p', q', pq', ⟨mem_next D mp', mem_next D mq'⟩, fall (S.other D mp') mp'.1 lp', fall (S.other D mq') mq'.1 lq'⟩,
      S.ik, D.inner _ S.foll, off'⟩
    rcases h4 with h4 | h4
    · exact h4.trans S.ceil.1
    · linarith
  · exfalso
    obtain rfl : β = b' := own_unique R.lead.1 (D.lead' t).1 (tm.onCol S.mem.1.foll) R.own S.mem.2
    obtain rfl := tm.lead_one R.lead (D.lead' t)
    have k0 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col p) := Nat.cast_nonneg _
    have h1 : Ξ ≤ Y := by
      unfold rowOf row at lp
      rcases R.other p mp.1.foll ip.symm with (h | h) | ⟨h, -⟩
      · linarith
      · unfold rowOf row at h; linarith
      · unfold rowOf row at h; linarith
    obtain ⟨s1, s2, -, s4⟩ := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even R.lead.1 (tm.onCol S.mem.1.foll) R.own S.mem.1.foll R.k1 R.k2
    rw [← R.point] at s1 s2 s4
    obtain rfl := S.near.1.level s1 s2 s4 h1
    have k1 := row_deep (w := w) Ξ k
    rcases R.other k S.foll.foll S.ik.symm with (h | h) | ⟨h, -, β₂, p₂, a1, a2, a3, a4⟩
    · rcases S.off with M | ⟨⟨-, -, M⟩, -⟩ <;> linarith
    · rcases S.off with M | ⟨⟨M, -⟩, -⟩ <;> linarith
    · rcases S.off with M | ⟨-, M | M⟩
      · linarith
      · exact a3 (own_unique a1.1 (D.lead' t).1 (tm.onCol S.foll.foll) a2 M)
      · rcases D.third a1 with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
        · have h4 := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even a1.1 (tm.onCol S.foll.foll) a2 S.foll.foll (rk_pos (mem_palette w.1.col k)) (rk_le _ _)).1
          have h5 : offs β₂ (plc r α c t p₂).1 < 0 := by rw [a4]; exact h4
          exact absurd M.1 (not_le.2 h5)
        · exact a3 rfl

/-- **The start ends from this state.** -/
theorem ends (S : Barred r α c b b' Y l l' i k t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (rim₀ : 2 / 5 ≤ offs b (plc r α c t l).1 → 2 / 5 ≤ offs b (tgt r α c t l).1) (hE : r.EpochsBetween (lostEpochs J N) t T) : False := by
  have D := O.duo
  unfold lostEpochs at hE
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have t1 := epochs_le E₁
  have t2 := epochs_le E₂
  -- up to `T₁` the state goes on
  have main : ∀ τ, t ≤ τ → τ ≤ T₁ → Barred r α c b b' Y l l' i k τ ∧ (2 / 5 ≤ offs b (plc r α c τ l).1 → 2 / 5 ≤ offs b (tgt r α c τ l).1) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨S, rim₀⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨S', rim⟩ := ih (by omega)
      have A := S'.apart O (by omega)
      have rim' := rim_next D.symm A.no_home A.snd rim
      rcases S'.next O n8 (by omega) with S'' | ⟨out, h1, h2⟩
      · exact ⟨S'', rim'⟩
      · obtain ⟨d, id', -, hd, d1, d2⟩ := S'.mate D
        have d3 := le_next D d1 d2
        have d4 := S'.sink_next O n8 (by omega) d id' (D.inner _ hd)
        exact (Off.ends O hH hN (f := d) (X := (plc r α c (τ + 1) l').2) ⟨out, rim', D.inner _ hd, ⟨by linarith, by linarith⟩, .inl ⟨rfl, h2⟩⟩ (epochs_earlier h E₂)).elim
  obtain ⟨d, di, dk, hd, -, -⟩ := S.mate D
  obtain ⟨v, v1, v2, -, v4, v5⟩ := SevenLooseCut.next_look D E l'
  obtain ⟨q, q1, q2, -, q4, q5⟩ := SevenLooseCut.next_look D E d
  have flat : ∀ τ, v ≤ τ → τ ≤ T₁ → (plc r α c τ l').2 = (plc r α c v l').2 ∧ (tgt r α c τ l').2 = (plc r α c v l').2 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, by rw [v4, v5]⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one τ l' with ⟨γ, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · exact ⟨by rw [e1, SevenOver.part_snd, i1, i2]; ring, by rw [e2]; exact i2⟩
      · exact ⟨by rw [e1]; exact i1, by rw [((main τ (by omega) (by omega)).1.lead_next O (by omega)).1 hl]; exact i1⟩
  have rest : ∀ τ, q ≤ τ → τ ≤ T₁ → plc r α c τ d = plc r α c q d ∧ tgt r α c τ d = plc r α c q d := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, by rw [q4, q5]⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      refine ⟨?_, by rw [((main τ (by omega) (by omega)).1.apart O (by omega)).stay d di dk (D.inner τ hd), i2]⟩
      rcases D.one τ d with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1, i1, i2]; exact mix_self _ _
      · rw [e1]; exact i1
  obtain ⟨-, hrel⟩ := O.rels hH
  obtain ⟨f1, f2⟩ := flat u (by omega) (by omega)
  obtain ⟨u₀, h1, h2⟩ := dark_over (k := d) (y := (plc r α c q d).2) (F := (plc r α c v l').2 - (H + 4 * (palette w.1.col).card + 5)) (s := u) (T := T₁) D O.frame hH hN hJ (D.inner 0 hd)
    ⟨fun τ h1 h2 => ((main τ (by omega) h2).1.apart O (by omega)).no_home, fun τ h1 h2 => ((main τ (by omega) h2).1.apart O (by omega)).snd',
      fun τ h1 h2 j hj => by
        have h3 := ((hrel τ (by omega)).2 j hj).1.1
        rw [(flat τ (by omega) h2).1] at h3
        linarith,
      fun τ h1 h2 => ⟨congrArg Prod.snd (rest τ (by omega) h2).1, congrArg Prod.snd (rest τ (by omega) h2).2⟩⟩
    ⟨by rw [f1]; linarith, by rw [f2]; linarith⟩ E₁
  exact O.opn u₀ (by omega) h2

end Barred

end event

/-! ## 4. The first last step -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenSeenService (halfOf mem_half)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastFalls (Views)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest Crest)
open SevenLastHomeWide (Mem)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInPerchThree (Shallow Fallen PerchLeft)
open SevenLastHomeInCrestEight (lostEpochs not_both)
open SevenLastHomeInStray (two_of)
open SevenLastHomeInDrift (Primed Lure InDrift HomeDrift over_or_homeDrift)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i k : Fin w.1.n} {a : Fin w.1.m} {s t T N J : ℕ} {H X : ℝ}

/-- In the half of `b`, without `i`, two followers are not above their rows for the level that `i` reads. -/
theorem two_low (tm : Team (plc r α c t) w.1.col e) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (V : Views w.1.col (plc r α c t) i a X) (hi : i ∈ halfOf (plc r α c t) b') :
    ∃ p q, p ≠ q ∧ (Mem (plc r α c t) b p ∧ Mem (plc r α c t) b q) ∧ (plc r α c t p).2 ≤ rowOf w.1.col X p ∧ (plc r α c t q).2 ≤ rowOf w.1.col X q := by
  have hb := D.lead t
  have hb' := D.lead' t
  have mem : ∀ {k}, k ∈ halfOf (plc r α c t) b → Mem (plc r α c t) b k := fun hk => ⟨inner_of tm (mem_half.1 hk).1, (mem_half.1 hk).2⟩
  have apart : ∀ {k}, k ∈ halfOf (plc r α c t) b → k ≠ i := fun h2 h => by
    subst h
    exact D.ne (own_unique hb.1 hb'.1 (tm.onCol (mem_half.1 h2).1) (mem_half.1 h2).2 (mem_half.1 hi).2)
  obtain ⟨p, hp, q, hq, pq, gapp, gapq⟩ := two_of (Q := fun k => gap w.1.col (plc r α c t) X k ≤ 0) (SevenLateSignals.half_three tm D.even n8 hb.1) fun u hu v hv uv => by
    by_contra h
    push Not at h
    exact (not_both tm D.even hb.1 hb'.1 D.ne (mem hu) (mem hv) uv (apart hu) (apart hv) V).2 h
  unfold gap at gapp gapq
  exact ⟨p, q, pq, ⟨mem hp, mem hq⟩, by linarith, by linarith⟩

/-- **From `Primed` the start ends in time, if some follower `k` beside `i` is off its row for `X` for good**: it is under the row; or it is above it with its target, and it is in the half of `i`, or the target of the other leader is not strictly inside.  Every even `n ≥ 8`. -/
theorem primed_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE₂ : r.EpochsBetween (lostEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (hc : r.Looks t i) (V : Views w.1.col (plc r α c t) i a X) (hi : i ∈ halfOf (plc r α c t) b')
    (high : 3 / 4 ≤ gap w.1.col (plc r α c t) X i) (Q : Primed r α c b' l' i X t) (ik : i ≠ k) (hk : Inner w.1.n (plc r α c t k).1)
    (off : (plc r α c t k).2 < rowOf w.1.col X k ∨ ((rowOf w.1.col X k < (plc r α c t k).2 ∧ rowOf w.1.col X k < (tgt r α c t k).2) ∧ (Own b' (plc r α c t k).1 ∨ 0 ≤ offs b (tgt r α c t l).1))) : False := by
  have D := O.duo
  have o : offs b (plc r α c t l).1 = 0 := by rw [home, offs_base D.b0]
  have o' : offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0']
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D o.le o'.le
  obtain ⟨sink, -⟩ := SevenLastHomeJoin.at_step O (by omega) hH hN K st first (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega))
  obtain ⟨p, q, pq, hpq, lp, lq⟩ := two_low tm D n8 V hi
  have rest : tgt r α c t i = plc r α c t i := (D.look hc).1
  have own := (abs_le.1 V.own.1).2
  have a1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
  unfold row at own
  unfold gap at high
  obtain ⟨top, aim, -⟩ := Q
  obtain ⟨c1, c2, c3, c4⟩ := SevenRowGroups.sig_point (Ξ := X) D.n5 D.even (D.lead' t).1 (tm.onCol (mem_half.1 hi).1) (mem_half.1 hi).2 (mem_half.1 hi).1 (rk_pos (mem_palette w.1.col i)) (rk_le (palette w.1.col) (w.1.col i))
  change offs b' (signalFor w.1.col (plc r α c t) b' X i).1 < 0 at c1
  change (signalFor w.1.col (plc r α c t) b' X i).2 < X at c2
  change X - 1 / 3 ≤ (signalFor w.1.col (plc r α c t) b' X i).2 at c3
  change offs b' (signalFor w.1.col (plc r α c t) b' X i).1 ^ 2 + (X - (signalFor w.1.col (plc r α c t) b' X i).2) ^ 2 = 1 / 9 at c4
  rw [← aim] at c1 c2 c3 c4
  have k1 := (abs_le.1 (V.others k ik.symm hk.foll).1).2
  have k2 := SevenLastHomeInPerchThree.row_deep (w := w) X k
  unfold gap at k1
  have S : Barred r α c b b' X l l' i k t :=
    ⟨⟨inner_of tm (mem_half.1 hi).1, (mem_half.1 hi).2⟩, ⟨⟨by linarith, c3⟩, o'.le, .inl c1.le⟩,
      ⟨⟨0, 0, le_rfl, le_rfl, by rw [o', neg_zero], by linarith, by norm_num⟩, ⟨_, _, by linarith, by linarith, le_rfl, le_rfl, by rw [neg_sq]; exact c4.le⟩⟩,
      ⟨by linarith, by rw [rest]; linarith⟩, fun j _ hj => sink j hj, ⟨X, le_rfl, ⟨by linarith, by rw [rest]; linarith⟩, p, q, pq, hpq, lp, lq⟩, ik, hk,
      off.imp id fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2, by linarith⟩, h3.imp id fun h => ⟨o.ge, h⟩⟩⟩
  exact S.ends O n8 hH hN hJ (fun h => by linarith) hE₂

/-- **What is left of `Primed`**, for the leader `p` of the base `β` and the other leader `q` of the base `β'`: moreover no follower beside `i` is under its row for `X`; and if one is above its row, then its target is not above it, or it is in the half of `q` and the target of `q` is strictly inside. -/
def Ready (r : SepERun (axesAt δ) program w.1 w.junk) (α c β β' : ℝ) (p q i : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  Primed r α c β p i X t ∧ ∀ k, i ≠ k → Inner w.1.n (plc r α c t k).1 → rowOf w.1.col X k ≤ (plc r α c t k).2 ∧
    (rowOf w.1.col X k < (plc r α c t k).2 → (tgt r α c t k).2 ≤ rowOf w.1.col X k ∨ (¬ Own β (plc r α c t k).1 ∧ offs β' (tgt r α c t q).1 < 0))

theorem ready_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE₂ : r.EpochsBetween (lostEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (hc : r.Looks t i) (V : Views w.1.col (plc r α c t) i a X) (hi : i ∈ halfOf (plc r α c t) b')
    (high : 3 / 4 ≤ gap w.1.col (plc r α c t) X i) (Q : Primed r α c b' l' i X t) : Ready r α c b' b l' l i X t := by
  refine ⟨Q, fun k ik hk => ?_⟩
  have key := primed_ends (k := k) O n8 hH hN hJ K st first hE hE₂ home home' hc V hi high Q ik hk
  refine ⟨not_lt.1 fun h => key (.inl h), fun h1 => ?_⟩
  by_contra h
  push Not at h
  exact key (.inr ⟨⟨h1, h.1⟩, or_iff_not_imp_left.2 h.2⟩)

/-- **In `Ready` two followers of the half of the other leader are exactly on their rows for `X`.** -/
theorem Ready.exact (Q : Ready r α c b' b l' l i X t) (tm : Team (plc r α c t) w.1.col e) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (V : Views w.1.col (plc r α c t) i a X) (hi : i ∈ halfOf (plc r α c t) b') :
    ∃ p q, p ≠ q ∧ (Mem (plc r α c t) b p ∧ Mem (plc r α c t) b q) ∧ (plc r α c t p).2 = rowOf w.1.col X p ∧ (plc r α c t q).2 = rowOf w.1.col X q := by
  obtain ⟨p, q, pq, ⟨mp, mq⟩, lp, lq⟩ := two_low tm D n8 V hi
  have ne : ∀ {j}, Mem (plc r α c t) b j → i ≠ j := fun hj h => by
    subst h
    exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 hi).1) hj.2 (mem_half.1 hi).2)
  exact ⟨p, q, pq, ⟨mp, mq⟩, le_antisymm lp (Q.2 p (ne mp) mp.1).1, le_antisymm lq (Q.2 q (ne mq) mq.1).1⟩

/-- **What is left of `Lure`**: `Ready` in place of `Primed`; in case (1) the other followers of the half of `l'` are exactly on their rows for `X`. -/
def Snare (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  ∃ i a j, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a X ∧ a ≠ w.1.col i ∧ j ∈ halfOf (plc r α c t) b' ∧ 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j ∧
    (∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f = 0) ∧ 3 / 4 ≤ gap w.1.col (plc r α c t) X i ∧ (plc r α c t l').2 = X ∧
    ((i = j ∧ Ready r α c b' b l' l i X t) ∨
      (i ∈ halfOf (plc r α c t) b ∧ Ready r α c b b' l l' i X t ∧ offs b (tgt r α c t l).1 < 0 ∧ (plc r α c t l).2 = (plc r α c t l').2 ∧
        (Shallow r α c b' j (plc r α c t l').2 t ∨
          ∃ f g, f ∈ halfOf (plc r α c t) b' ∧ g ∈ halfOf (plc r α c t) b' ∧ f ≠ j ∧ g ≠ j ∧ ∃ u v, r.Epoch t u ∧ t < v ∧ v < u ∧ Fallen r α c b b' l l' j f g (plc r α c t l').2 v)))

/-- It is a part of `Lure`. -/
theorem Snare.lure (h : Snare r α c b b' l l' X t) (tm : Team (plc r α c t) w.1.col e) : Lure r α c b b' l l' X t := by
  obtain ⟨i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ := h
  have near : ∀ {β β' p q}, Ready r α c β β' p q i X t → ∀ k, Inner w.1.n (plc r α c t k).1 → rowOf w.1.col (plc r α c t l').2 k - 7 / 12 ≤ (plc r α c t k).2 := fun Q k hk => by
    rw [h8]
    by_cases ik : i = k
    · subst ik
      unfold gap at h7; linarith
    · linarith [(Q.2 k ik hk).1]
  refine ⟨i, a, j, h1, h2, h3, h4, h5, fun f hf fj => (h6 f hf fj).le, h7, h8, ?_⟩
  rcases h with ⟨h, Q⟩ | ⟨h, Q, a1, a2, a3⟩
  · exact .inl ⟨h, Q.1, near Q⟩
  · exact .inr ⟨h, Q.1, a1, a2, fun k hk => near Q k (inner_of tm (mem_half.1 hk).1), a3⟩

/-- **`Lure` leads in time to the end of the start, or it is `Snare`.** -/
theorem over_or_snare (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (hE₂ : r.EpochsBetween (lostEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : Lure r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ Snare r α c b b' l l' X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  refine .inr ?_
  obtain ⟨i, a, j, h1, V, ne, hj, up, oth, h7, h8, h⟩ := h
  have flat : ∀ {β β' p q}, Ready r α c β β' p q i X t → (∀ f ∈ halfOf (plc r α c t) b', f ≠ j → i ≠ f) → ∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f = 0 := fun Q hne f hf fj => by
    refine le_antisymm (oth f hf fj) ?_
    rw [h8]
    exact sub_nonneg.2 (Q.2 f (hne f hf fj) (inner_of tm (mem_half.1 hf).1)).1
  rcases h with ⟨ij, Q, -⟩ | ⟨hi, Q, a1, a2, -, a3⟩
  · have R := ready_of O n8 hH hN hJ K st first hE hE₂ home home' h1.2.1 V (by rw [ij]; exact hj) h7 Q
    exact ⟨i, a, j, h1, V, ne, hj, up, flat R fun f _ fj h => fj (h.symm.trans ij), h7, h8, .inl ⟨ij, R⟩⟩
  · have R := ready_of O.symm n8 hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first hE hE₂ home' home h1.2.1 V hi h7 Q
    refine ⟨i, a, j, h1, V, ne, hj, up, flat R fun f hf _ h => ?_, h7, h8, .inr ⟨hi, R, a1, a2, a3⟩⟩
    subst h
    exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 hi).1) (mem_half.1 hi).2 (mem_half.1 hf).2)

/-! ## 5. The joined statements -/

/-- `InDrift` with `Snare` in place of `Lure`. -/
structure InLure (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InDrift r α c b b' l l' X t
  why : (Foreign r α c X t ∧ Crest r α c b' l' X t ∧ Snare r α c b b' l l' X t) ∨
    (¬ Foreign r α c X t ∧ 3 ≤ (palette w.1.col).card ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchLeft r α c b b' l l' j X t)

/-- **`InDrift` leads in time to the end of the start, or it is `InLure`.** -/
theorem over_or_inLure (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : InDrift r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ InLure r α c b b' l l' X t := by
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have E3 : r.EpochsBetween (lostEpochs J N) t T :=
    epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs SevenLastHomeFar.outEpochs lostEpochs; omega)
  rcases h.why with ⟨hf, hC, hS⟩ | h'
  · exact (over_or_snare D n8 hF hH hN hJ K st first E1 E3 home home' hS).imp id fun h1 => ⟨h, .inl ⟨hf, hC, h1⟩⟩
  · exact .inr ⟨h, .inr h'⟩

/-- `HomeDrift` with its second part cut down to `InLure`; `OutRest` is untouched. -/
def HomeLure (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InLure r α c b b' l l' X t)

/-- It is a part of `HomeDrift`. -/
theorem HomeLure.drift (h : HomeLure r α c b b' l l' t) : HomeDrift r α c b b' l l' t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp id fun h => h.old⟩

/-- **Case B with both leaders on their base columns, at least eight robots: over in time, or `HomeLure` for one order of the two leaders.** -/
theorem over_or_homeLure (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomeLure r α c b b' l l' t ∨ HomeLure r α c b' b l' l t := by
  rcases over_or_homeDrift D n8 hF hH hN hJ K st first St home home' off hE with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, .inl h⟩)
  · exact (over_or_inLure D n8 hF hH hN hJ K st first hE home home' h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact .inr (.inr ⟨X, R, .inl h⟩)
  · exact (over_or_inLure D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first hE home' home h).imp id fun h => .inr ⟨X, R, .inr h⟩

end time

end SevenLastHomeInLure

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
