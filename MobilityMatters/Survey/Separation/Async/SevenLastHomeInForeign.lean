module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInKept

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: a foreign colour read in the half of `l'`

Hub task 7868, after 7857 (`SevenLastHomeInKept.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: the case `ForeignIn` is settled for even `n ≥ 10`, where it cannot occur; for `n = 8` it is reduced to `Crest`, which stays open.

**Case B, both leaders home**: at the first last step `t` after a rest both leaders are exactly on their base columns, and the target of `l'` is off its base column, here strictly inside.  `X` is the height that the robot reads which looks at
`t` (`Reads`).  `ForeignIn`: a follower `i` of the half of `l'` looks, takes a colour `a'` that is not its own, and is more than `1/2` from its own row under `X`; all others are at most `1/4` from their rows.  `Crest`: `l'` is at `X - 1/4` or higher, and exactly one follower of its half
is above its row under the height of `l'`.

## Results

1. **`ForeignIn` implies `n = 8` and `Crest`** (`crest_of_foreignIn`), every even `n ≥ 8`, any number of colours.  `Kept` is not used.  So **for even `n ≥ 10` it cannot occur** (`no_foreignIn`) while the start is open (*Open* and *Exit* below).
2. **The residual** (`over_or_inEight`, `over_or_homeEight`), even `n ≥ 8`: over in time, or `InEight` in place of `InKept`.  `InEight` has `n = 8`, and a foreign colour with `Kept` and `Crest`, or no foreign colour and `Perch`.
3. **For even `n ≥ 10`** (`over_or_outRest`): over in time, or `OutRest` for one of the two leaders.  Nothing is left there of the cases with the target of `l'` strictly inside (`InKept`).

## Why

`Y` is the height of `l'`, `u` the last look of `l'` before `t`.  At `u` each follower of the half of `l'` is at `Y` or on its row under `Y`, and none of them is called after `u`.

* **If another one than `i` rests at `Y`** (`split_home`, first case), then `Y ≤ X - 5/4`, and `i` is at `Y` or exactly on its row under `Y`: else `SevenLastHomeInKept.sunk_low`, used for the half of `l'` itself, would put `l'` below `Y`.
  * Two followers of the half of `l` are at `Y` (`other_two`).  They have one colour `a`, and `Y` is exactly the row of `a` in each view of `i`: off their rows both would be the closest one of `a` to the same leader (`exact_two`).
  * If `i` is on its row under `Y`, it is `1/2` from the rows of all colours under `X`, and takes none.
  * If `i` is at `Y`, it takes `a` and is on this row.  It would move only as the closest one of `a` to a leader that is not at `Y` (`look_caller`).  `l'` is at `Y`, and to the base of `l` the two others are closer.  So `i` does not move, but it does at `t`.
* **If not**, `X ≤ Y + 1/4`, and exactly one follower `j` of the half is at `Y` at `u`, with a lower target; the others are on their rows (`split_home`, second case).  `j` may be `i`.
  * `j` is not the nearest follower of the half (`nearest_rests`): before `u` the others never moved, so the leader read `Y` whenever it had a good view, with the nearest one at `Y`; it never went up, and after a call of the nearest one it is below `Y` for good.  This asks nothing of the place of `j` at `t`, as
    `Flow.near_lands` does in `SevenLastHomeInCrest.no_crest`.
  * For `n ≥ 10` there are two more followers, and `SevenLastHomeInCrest.no_ridge` excludes this.  For `n = 8` it is `Crest`.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Bounds'* are `hH : Low` (at the start no leader is more than `H` over a robot) and
`hN` (a lower bound for `N`); *Bounds* are also `hF : IsFrame` (a frame at the start) and `hJ` (a lower bound for `J`).  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base
columns at `t`).  *Inside* is `inw` (the target of `l'` is strictly inside).  *Exit* is `hE` with `SevenLooseReturn.outEpochs N` epochs from `t` to `T`, *Long* with `crestEpochs`.  *Past* is `P : Past` (`s₀ ≤ t`, all rest at `s₀`; from `s₀` to `t` `Loose` and no leader outside; no last
step before `t`).  *Flow* is `F : SevenLastHomeInside.Flow` (one half in numbers from `s₀` to `t`).  *Team* is `tm` (or `h`) and `ho` (a team of even size on its columns).

| Statement | Hypotheses | Status |
|---|---|---|
| **`crest_of_foreignIn`** (item 1 of the task) | Open, `8 ≤ n`, Bounds', Rooted, Exit, Home, Inside, `h : ForeignIn` | PROVED: `n = 8` and `Crest` |
| **`no_foreignIn`** (item 1) | Open, `10 ≤ n`, Bounds', Rooted, Exit, Home, Inside | PROVED: `ForeignIn` does not hold |
| **`over_or_inEight`** (item 3, in part) | Duo, `8 ≤ n`, `hF`, Bounds', Rooted, Exit, Home, `h : InKept` | PROVED: over in time, or `InEight` |
| **`over_or_homeEight`** (item 3, in part) | Duo, `8 ≤ n`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Long | PROVED: over in time, or `HomeEight` for one of the two leaders |
| **`over_or_outRest`** | as `over_or_homeEight`, with `10 ≤ n` | PROVED: over in time, or `OutRest` for one of the two leaders |
| `HomeEight.kept` | `h : HomeEight` | PROVED: `HomeKept` holds |
| `HomeEight.out` | `h : HomeEight`, `10 ≤ n` | PROVED: `OutRest` holds for some reading |
| `other_two` | Past, Open, `8 ≤ n`, Bounds', Exit, `home'` (`l'` home), Inside, `near` (the half of `l` at most `1/4` from its rows under `X`), `deep` (`l'` at `X - 5/4` or lower) | PROVED: two followers of the half of `l` are at the height of `l'` |
| **`nearest_rests`** | Flow; `q` in the half, not `ν`; `s₀ ≤ u ≤ t`; `yu` (`ν` at the height of the leader at `u`); `rows` (all others on their rows under this height) | PROVED, numbers: `ν` has no lower target |
| **`split_home`** | Flow, `s₀ ≤ t`, `three` (three followers or more), `P0`, `in'` (the leader at home, its target strictly inside), `hi`, `rest` (`i` rests), `near` (the others at most `1/4` from their rows under `X`), `low` (`i` at `X - 5/4` or lower) | PROVED, numbers |
| `split_two` | Flow, `three`, `s₀ ≤ u ≤ t`, `base`, `up` (the leader and the half not above `Y` at `u`), `top` (of any two one is at `Y` at `u`), `fl` (at `t` all are `1` or more above their rows under `Y`); `Y` is called `X` there | PROVED, numbers |
| `exact_two` | Team, `hb` (a base), `hj`, `hh`, `jh`, `ji`, `hi` (two followers of one half, not `i`), `lev` (at one height), `V : Views` of `i` | PROVED, one view |
| `look_caller` | Team, `hi` (a follower), `hT` (its *Look*), `home` (all leaders on their base columns) | PROVED, one look |
| `InEight`, `HomeEight` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  `look_caller` joins `SevenLastFalls.look_read` and `SevenLastCaseOne.look_exact`, and its proof follows theirs: each says one thing of a leader that is called, but not that it is the same leader.  The first part of `split_home` follows
`SevenLastHomeInside.Flow.home`, which asks `near` of all followers.

**Not covered here.**

* **What follows `InEight`**, and which of its cases occur at a first last step.  In full they are, all with `n = 8` and the fields of `InKept`:
  * *a foreign colour is read, `Crest`*, with `Kept`; the misreading follower may be in either half.  Item (2) of the task: `ForeignIn` is now a part of it, and else nothing is new here.  Not shown to end, nor to be impossible, and no run with it is given;
  * *no foreign colour, `Perch`*.  Not treated.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomeEight` and in `over_or_outRest` as it is, for every even `n ≥ 8`.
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

namespace SevenLastHomeInForeign

/-! ## 1. One half in numbers -/

section numbers

open SevenLastHomeInside (Cal Flow Down)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f g h i j q : Fin N} {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t u : ℕ} {X : ℝ}

/-- **The nearest follower `ν`, at the height of the leader at `u` while all others are on their rows under this height, has no lower target.**  The others never moved before (`Flow.half`), so each reading of the leader was this height, with `ν` at it; a ride was inwards on the ray of
`ν`, and the leader never went up.  After a call of `ν` it would be below this height for good. -/
theorem nearest_rests (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hq : q ∈ H) (qν : q ≠ ν) (h0 : s₀ ≤ u) (h1 : u ≤ t) (yu : y u ν = v u) (rows : ∀ f ∈ H, f ≠ ν → y u f = v u - ρ f) :
    z u ν = y u ν := by
  by_contra hne
  have pend : z u ν < y u ν := lt_of_le_of_ne (F.sink u h0 h1 ν F.mem) hne
  have rν := (F.sg.nums F.mem).2.2.2
  have rq := (F.sg.nums hq).2.2.2
  have rest : ∀ w, s₀ ≤ w → w ≤ u → ∀ g ∈ H, g ≠ ν → z w g = y w g := fun w a b g hg gν => by
    obtain ⟨_, -, -, ⟨-, h⟩ | h⟩ := F.half w a (b.trans h1)
    · exact h g hg gν
    · exfalso
      have := (F.down_on F.mem a b ⟨by linarith [h.1], by linarith [h.2.1]⟩ h1).1
      linarith
  have same : ∀ w w', s₀ ≤ w → w ≤ w' → w' ≤ u → ∀ g ∈ H, g ≠ ν → y w' g = y w g := by
    intro w w' a h
    induction w', h using Nat.le_induction with
    | base => exact fun _ _ _ _ => rfl
    | succ x h ih =>
      intro b g hg gν
      obtain ⟨f1, f2⟩ := F.fall x (by omega) (by omega) g hg
      have h2 := ih (by omega) g hg gν
      have h3 := rest x (by omega) (by omega) g hg gν
      exact le_antisymm (f1.trans h2.le) (by rw [← h2, ← h3]; exact f2)
  have yq : ∀ w, s₀ ≤ w → w ≤ u → y w q = v u - ρ q := fun w a b => (same w u a b le_rfl q hq qν).symm.trans (rows q hq qν)
  have high : ∀ w, s₀ ≤ w → w ≤ u → v u ≤ y w ν := fun w a b => by rw [← yu]; exact F.anti F.mem a b h1
  have top : ∀ w X, s₀ ≤ w → w ≤ u → (y w q = X ∨ y w q = X - ρ q) → v u ≤ X → X = v u := fun w X a b o h => by
    have := yq w a b
    rcases o with o | o <;> linarith
  -- the target of the leader is never above its place
  have aim : ∀ w, s₀ ≤ w → w ≤ u → v' w ≤ v w := by
    intro w h
    induction w, h using Nat.le_induction with
    | base => exact fun _ => F.root.1.2.le
    | succ w h ih =>
      intro hw
      have i1 := ih (by omega)
      rcases F.lead w h (by omega) with ⟨⟨-, a2⟩, β, b0, b1, -, a4⟩ | ⟨⟨-, a2⟩, -, mv⟩
      · rw [a2, a4]; exact Flow.way_le b1 i1
      rw [a2]
      rcases mv with ⟨-, e⟩ | ⟨X, g, hg, s, s', t0, t1, t0', t1', ⟨-, b1⟩, ⟨-, b2⟩, al, nr, dir⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
      · exact e.le
      · have hν := high w h (by omega)
        have dg := (F.sg.nums hg).2.1
        have eX := top w X h (by omega) (al q hq) (by rcases al ν F.mem with o | o <;> linarith)
        rcases dir with ⟨ss, -⟩ | ⟨-, yg⟩
        · rw [b1, b2]; nlinarith
        · exfalso
          have : y w ν = X - ρ ν := by
            by_cases gν : g = ν
            · rw [← gν]; exact yg
            · exact nr ν F.mem (F.min g hg gν)
          linarith
      · exact e.le
      · exact e
  have fall : ∀ w w', s₀ ≤ w → w ≤ w' → w' ≤ u → v w' ≤ v w := by
    intro w w' a h
    induction w', h using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ x h ih =>
      intro b
      refine le_trans ?_ (ih (by omega))
      rcases F.lead x (by omega) (by omega) with ⟨-, β, b0, -, -, a4⟩ | ⟨⟨-, a2⟩, -⟩
      · rw [a4]; exact Flow.way_ge b0 (aim x (by omega) (by omega))
      · exact a2.le
  obtain ⟨x, x1, x2, ⟨X, k, k1, k2, -, e2, oth, -, le, -⟩, -⟩ := F.last F.mem h0 h1 pend
  have eX := top x X x1 x2.le (oth q hq qν) ((high x x1 x2.le).trans le)
  have := (F.sg.pos ν F.mem k k1 k2).2.1
  linarith [fall x u x1 x2.le le_rfl]

/-- **A half whose leader is at home with its target strictly inside, while the follower `i` may be far from its row**: it rests, `5/4` or more under the reading `X`; the others are at most `1/4` from their rows under `X`.  Either another one is at the height of the leader, and `i`
is at this height or exactly on its row under it; or the height is not less than `X - 1/4`, the half has three followers only, and exactly one is above its row under this height. -/
theorem split_home (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (st : s₀ ≤ t) (three : 3 ≤ H.card) (P0 : P t = 0) (in' : 0 < P' t) (hi : i ∈ H) (rest : z t i = y t i)
    (near : ∀ g ∈ H, g ≠ i → |y t g - (X - ρ g)| ≤ 1 / 4) (low : y t i ≤ X - 5 / 4) :
    ((∃ h ∈ H, h ≠ i ∧ y t h = v t) ∧ (y t i = v t ∨ y t i = v t - ρ i)) ∨
      (X - 1 / 4 ≤ v t ∧ H.card = 3 ∧ ∃ j ∈ H, v t - ρ j < y t j ∧ ∀ f ∈ H, f ≠ j → y t f ≤ v t - ρ f) := by
  have other : ∀ a b : Fin N, ∃ f ∈ H, f ≠ a ∧ f ≠ b := fun a b => by
    have h1 := Finset.pred_card_le_card_erase (s := H) (a := a)
    have h2 := Finset.pred_card_le_card_erase (s := H.erase a) (a := b)
    obtain ⟨f, hf⟩ := Finset.card_pos.1 (by omega : 0 < ((H.erase a).erase b).card)
    obtain ⟨h3, h4⟩ := Finset.mem_erase.1 hf
    obtain ⟨h4, h5⟩ := Finset.mem_erase.1 h4
    exact ⟨f, h5, h4, h3⟩
  obtain ⟨q, hq, qν, -⟩ := other ν ν
  rcases F.leg st le_rfl with ⟨⟨a, -⟩, -⟩ | ⟨u, u1, u2, -, m, way⟩
  · linarith
  obtain ⟨γ, g0, g1, a3, a4, -⟩ := way t u2.le le_rfl
  rw [P0] at a3
  rcases m with ⟨b1, -⟩ | ⟨X', g, hg, s, s', s0, s1, s0', s1', b1, b2, all, nr, dir⟩ | ⟨-, b2, -⟩ | ⟨b1, -, -⟩
  · rw [b1] at a3 in'; linarith
  rotate_left
  · nlinarith
  · rw [b1] at a3 in'; linarith
  have Ag := (F.sg.nums hg).1
  have hs' : 0 < s' := by
    refine lt_of_le_of_ne s0' fun h => ?_
    rw [b2.1, ← h] at in'; linarith
  have hs : s = 0 := by
    by_contra h
    have h2 : 0 < s := lt_of_le_of_ne s0 (Ne.symm h)
    have h3 : 0 < P u := by rw [b1.1]; positivity
    have h4 : 0 < P u + γ * (P' t - P u) := by
      rcases g1.lt_or_eq with h5 | h5
      · nlinarith [mul_pos (sub_pos.2 h5) h3, mul_nonneg g0 in'.le]
      · rw [h5]; linarith
    linarith
  subst hs
  have Pu : P u = 0 := by rw [b1.1]; ring
  have vu : v u = X' := by rw [b1.2]; ring
  subst vu
  have yg : y u g = v u := by
    rcases dir with h | h
    · exact h.2
    · linarith [h.1]
  have Pw : ∀ w, u ≤ w → w ≤ t → P w = 0 ∧ v w = v u := fun w h h' => by
    obtain ⟨γ, g0, g1, a3, a4, a5⟩ := way w h h'
    have h2 := a5 (by rw [Pu]; exact in'.le)
    rw [P0] at h2
    rw [Pu, zero_add, sub_zero] at a3
    have h3 : γ = 0 := by
      by_contra h3
      have : 0 < γ * P' t := mul_pos (lt_of_le_of_ne g0 (Ne.symm h3)) in'
      linarith
    exact ⟨by rw [a3, h3]; ring, by rw [a4, h3]; ring⟩
  have vt := (Pw t u2.le le_rfl).2
  have no : ∀ f ∈ H, ∀ x, u ≤ x → x < t → ¬ Cal H ρ κ M C S f (y x) (P x) (v x) (z (x + 1) f) := fun f hf x h h' ⟨_, k, q1, q2, q3, _⟩ => by
    rw [(Pw x h h'.le).1] at q3
    linarith [(F.sg.pos f hf k q1 q2).1]
  have stay : ∀ f ∈ H, z u f = y u f → y t f = y u f := fun f hf h =>
    (F.still hf u1 u2.le h le_rfl fun x a b => (F.foll x (by omega) b f hf).resolve_right (no f hf x a b)).1
  have fall : ∀ f ∈ H, y t f ≤ y u f := fun f hf => F.anti hf u1 u2.le le_rfl
  have r3 : ∀ f ∈ H, 3 / 2 ≤ ρ f := fun f hf => (F.sg.nums hf).2.2.2
  have up : ∀ f ∈ H, y u f ≤ v u := fun f hf => by rcases all f hf with h | h <;> linarith [r3 f hf]
  -- a follower beside `i` that was on its row makes the height of the leader high
  have lift : ∀ f ∈ H, f ≠ i → y u f = v u - ρ f → X - 1 / 4 ≤ v u := fun f hf fi h => by
    linarith [(abs_le.1 (near f hf fi)).1, fall f hf]
  rw [vt]
  by_cases hh : ∃ h ∈ H, h ≠ i ∧ y u h = v u ∧ z u h = y u h
  · obtain ⟨h, hh, hi', yh, zh⟩ := hh
    have yt : y t h = v u := (stay h hh zh).trans yh
    have lw : v u ≤ X - 5 / 4 := by linarith [(abs_le.1 (near h hh hi')).2, r3 h hh]
    refine .inl ⟨⟨h, hh, hi', yt⟩, ?_⟩
    by_cases hall : ∀ f ∈ H, y u f = v u
    · exact .inl ((stay i hi (F.all_rest hq qν u1 u2.le hall hi)).trans (hall i hi))
    obtain ⟨f₀, hf₀, h2⟩ := not_forall₂.1 hall
    have fi : f₀ = i := by
      by_contra fi
      linarith [lift f₀ hf₀ fi ((all f₀ hf₀).resolve_left h2)]
    subst fi
    have yi := (all f₀ hf₀).resolve_left h2
    refine .inr ?_
    by_contra hne
    obtain ⟨p, hp, pi, ph⟩ := other f₀ h
    have := (SevenLastHomeInKept.sunk_low (Y := v u) F u1 u2.le hi hh hp hi' pi ph.symm yt (fun g hg gi => by linarith [(abs_le.1 (near g hg gi)).1]) up le_rfl
      (fun g hg => (all g hg).imp id .inl) (fun h => by linarith [fall f₀ hi, r3 f₀ hi]) hne rest).1
    linarith
  push Not at hh
  have pend : ∀ f ∈ H, f ≠ i → y u f = v u → z u f < y u f := fun f hf fi h => lt_of_le_of_ne (F.sink u u1 u2.le f hf) (hh f hf fi h)
  -- two followers with lower targets are not both at the height of the leader
  have one : ∀ f ∈ H, ∀ f' ∈ H, f ≠ f' → y u f = v u → y u f' = v u → z u f < y u f → z u f' < y u f' → False := fun f hf f' hf' ne e e' p p' => by
    rcases lt_trichotomy (κ f) (κ f') with h | h | h
    · linarith [F.nearer hf' u1 u2.le p' hf h]
    · exact ne (F.fan.key f hf f' hf' h)
    · linarith [F.nearer hf u1 u2.le p hf' h]
  have hX : X - 1 / 4 ≤ v u := by
    obtain ⟨f, hf, fi, -⟩ := other i i
    obtain ⟨f', hf', fi', ff⟩ := other i f
    rcases all f hf with h | h
    · rcases all f' hf' with h' | h'
      · exact (one f hf f' hf' ff.symm h h' (pend f hf fi h) (pend f' hf' fi' h')).elim
      · exact lift f' hf' fi' h'
    · exact lift f hf fi h
  have pend' : ∀ f ∈ H, y u f = v u → z u f < y u f := fun f hf h => by
    by_cases fi : f = i
    · subst fi
      refine lt_of_le_of_ne (F.sink u u1 u2.le f hf) fun h' => ?_
      linarith [stay f hf h']
    · exact pend f hf fi h
  have rows : ∀ f ∈ H, f ≠ g → y u f = v u - ρ f := fun f hf fg =>
    (all f hf).resolve_left fun h => one f hf g hg fg h yg (pend' f hf h) (pend' g hg yg)
  have pg := pend' g hg yg
  have gν : g ≠ ν := fun h => by
    subst h
    exact pg.ne (nearest_rests F hq qν u1 u2.le yg rows)
  refine .inr ⟨hX, ?_, g, hg, ?_, fun f hf fg => (fall f hf).trans (rows f hf fg).le⟩
  · by_contra h4
    have h5 := Finset.pred_card_le_card_erase (s := H) (a := ν)
    have h6 := Finset.pred_card_le_card_erase (s := H.erase ν) (a := g)
    obtain ⟨f, hf, f', hf', ff⟩ := Finset.one_lt_card.1 (by omega : 1 < ((H.erase ν).erase g).card)
    obtain ⟨fj, hf⟩ := Finset.mem_erase.1 hf
    obtain ⟨fν, hf⟩ := Finset.mem_erase.1 hf
    obtain ⟨fj', hf'⟩ := Finset.mem_erase.1 hf'
    obtain ⟨fν', hf'⟩ := Finset.mem_erase.1 hf'
    rcases lt_trichotomy (κ f) (κ f') with h | h | h
    · exact SevenLastHomeInCrest.no_ridge F hg gν hf fν fj hf' fν' fj' h u1 u2.le yg pg rows
    · exact ff (F.fan.key f hf f' hf' h)
    · exact SevenLastHomeInCrest.no_ridge F hg gν hf' fν' fj' hf fν fj h u1 u2.le yg pg rows
  · obtain ⟨f, hf, fν, fg⟩ := other ν g
    have h2 := F.far_lands hg gν hf fν fg u1 u2.le yg pg rows
    have h3 := F.sink t st le_rfl g hg
    rw [F.same hg u1 u2.le le_rfl (no g hg)] at h3
    exact h2.trans_le h3

/-- **Two followers of a half are at `Y`**, if the leader is not above `Y` at `u`, no follower is, each is at `Y` at `u` but for one at most, and at `t` all are `1` or more above their rows under `Y`: of any two one is at `Y` (`SevenLastHomeInKept.pair_sunk`). -/
theorem split_two (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (three : 3 ≤ H.card) (h0 : s₀ ≤ u) (h1 : u ≤ t) (base : v u ≤ X) (up : ∀ g ∈ H, y u g ≤ X)
    (top : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → y u g = X ∨ y u h = X) (fl : ∀ g ∈ H, X + 1 - ρ g ≤ y t g) : ∃ g ∈ H, ∃ h ∈ H, g ≠ h ∧ y t g = X ∧ y t h = X := by
  have flu : ∀ g ∈ H, X + 1 - ρ g ≤ y u g := fun g hg => (fl g hg).trans (F.anti hg h0 h1 le_rfl)
  have pair : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → y t g = X ∨ y t h = X := fun g hg h hh gh => by
    by_contra hn
    obtain ⟨n1, n2⟩ := not_or.1 hn
    have base' := SevenLastHomeInKept.aim_base F h0 h1 hg hh gh base (flu g hg) (flu h hh) (up g hg) (up h hh)
    have vt := (SevenLastHomeInKept.under F h0 hg (fl g hg) (up g hg) base base' h1 le_rfl).1
    have le : ∀ k ∈ H, y t k ≤ X := fun k hk => (F.anti hk h0 h1 le_rfl).trans (up k hk)
    exact SevenLastHomeInKept.pair_sunk F hg hh gh h0 h1 le_rfl (top g hg h hh gh) (lt_of_le_of_ne (le g hg) n1) (lt_of_le_of_ne (le h hh) n2) (by linarith [fl g hg]) (by linarith [fl h hh])
  obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := Finset.two_lt_card_iff.1 (by omega : 2 < H.card)
  rcases pair a ha b hb ab with h | h
  · rcases pair b hb c hc bc with h' | h'
    · exact ⟨a, ha, b, hb, ab, h, h'⟩
    · exact ⟨a, ha, c, hc, ac, h, h'⟩
  · rcases pair a ha c hc ac with h' | h'
    · exact ⟨a, ha, b, hb, ab, h', h⟩
    · exact ⟨b, hb, c, hc, bc, h, h'⟩

end numbers

/-! ## 2. One look -/

section static

open SevenMixed (Turn)
open SevenLastFalls (Views)
open SevenLastHomeWide (Mem)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b ρ X : ℝ} {i j h : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- **Two followers of one half at one height are exactly on their rows** in the view of a third robot `i`: they have one colour, and off their rows both would be the closest one of it to the same leader. -/
theorem exact_two (tm : Team x col e) (ho : ¬ Odd n) (hb : Base n b) (hj : Mem x b j) (hh : Mem x b h) (jh : j ≠ h) (ji : j ≠ i) (hi : h ≠ i) (lev : (x j).2 = (x h).2) (V : Views col x i a X) :
    gap col x X j = 0 := by
  by_contra h0
  obtain ⟨n1, k1⟩ := V.others j ji hj.1.foll
  obtain ⟨n2, k2⟩ := V.others h hi hh.1.foll
  have hc := SevenLastHomeJoin.one_hue n1 n2 lev
  have eg : gap col x X h = gap col x X j := by unfold gap rowOf; rw [hc, lev]
  obtain ⟨β, p, hp, -, t1, H1, -⟩ := k1 h0
  obtain ⟨β', p', hp', -, t2, H2, -⟩ := k2 (by rw [eg]; exact h0)
  rw [eg] at t2
  have oj := tm.onCol hj.1.foll
  have oh := tm.onCol hh.1.foll
  have bb : β = β' := by
    rcases t1 with ⟨s1, o1⟩ | ⟨s1, o1⟩ <;> rcases t2 with ⟨s2, o2⟩ | ⟨s2, o2⟩
    · rw [own_unique hp.1 hb oj o1 hj.2, own_unique hp'.1 hb oh o2 hh.2]
    · linarith
    · linarith
    · by_contra hne
      rcases SevenLastHomeFew.own_or (SevenLastHomeWide.bases ho hp.1 hp'.1 hne) (x j).1 with h | h
      · exact o1 h
      · have e1 := own_unique hp'.1 hb oj h hj.2
        exact o2 (by rw [e1]; exact hh.2)
  subst bb
  exact jh (tm.foll_inj hj.1.foll hh.1.foll (dist_one ho hp.1 oj oh (le_antisymm (H1 h hi hh.1.foll hc.symm) (H2 j ji hj.1.foll hc))))

/-- **One look of a follower while the leaders are on their base columns**, with all that `SevenLastFalls.look_read` and `SevenLastCaseOne.look_exact` say of the leader that it calls, for one leader: it aims beside the row only for a leader of the colour that it takes for its own,
as the closest one of this colour, and only if this leader is not at the height of the row. -/
theorem look_caller (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x i ∨ ∃ a X, Views col x i a X ∧ ∃ β s : ℝ, z.1 = (x i).1 ∧ z.2 = (x i).2 + β * (row X (rk (palette col) a) + s - (x i).2) ∧
      (s ≠ 0 → ∃ β p, Leads x β p ∧ col p = a ∧ (x p).2 ≠ row X (rk (palette col) a) ∧ ∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β|) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := SevenLooseHalt.inner_of h hi
  have stay : t = ((x i).1, 0) → z = x i := fun h => by
    rw [hz, h]; exact SevenSpan.way_self (x i) β
  obtain ⟨b₀, hb₀⟩ := Team.base_ex n
  obtain ⟨l₀, hl₀⟩ := h.lead_ex hb₀
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu', -⟩⟩ | ⟨-, ⟨-, H, hW, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact .inl (stay ht)
  · exact absurd hu hu'
  · exfalso
    have := (((SevenOver.waitAt_iff hA).1 hW).1 b₀ l₀ hl₀).1
    rw [home b₀ l₀ hl₀, SevenOver.offs_self] at this
    norm_num at this
  swap
  · exact absurd hu hu'
  rcases hs with ⟨-, ht⟩ | ⟨-, ht⟩
  swap
  · exact .inl (stay ht)
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨⟨t', hO⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, a, ha, X, hRd, hS⟩ | ⟨-, ht⟩⟩⟩
  · exfalso
    obtain ⟨b', hb', q, hq, hn, X, k, ⟨hs1, k1, k2, hog, hg, -⟩, -⟩ := hO
    obtain ⟨l', -, rfl⟩ := (hQ q).1 hq
    have h1 := home b' l' ⟨hb', wide_of_near hn⟩
    have hs1 : lower (x i).2 x l' = _ := hs1
    have hs1 := congrArg Prod.fst hs1
    exact SevenMixed.sig_off hb' (h.onCol hg) hog hg k1 k2 (hs1.symm.trans h1)
  · exact .inl (stay ht)
  swap
  · exact .inl (stay ht)
  obtain ⟨W, hWd⟩ : ∃ W : GridView m, W = insert (((x i).1, (0 : ℝ)), a) Q := ⟨_, rfl⟩
  rw [← hWd] at hRd hS
  obtain ⟨⟨⟨-, hP, -⟩, -⟩, -, -⟩ := hRd
  have mem : ∀ {f}, f ≠ i → (lower (x i).2 x f, col f) ∈ W := fun hf => by
    rw [hWd]; exact Finset.mem_insert_of_mem (hQ.mem hf)
  have own : (((x i).1, (0 : ℝ)), a) ∈ W := by rw [hWd]; exact Finset.mem_insert_self _ _
  have offs : ∀ f, off (palette col) X (lower (x i).2 x f, col f) = gap col x (X + (x i).2) f := fun f => by
    unfold off gap rowOf row lower; ring
  have offi : off (palette col) X (((x i).1, (0 : ℝ)), a) = (x i).2 - row (X + (x i).2) (rk (palette col) a) := by
    unfold off row; ring
  have needs : ∀ β, Needs n (palette col) W X (x i).1 a β → ∃ β p, Leads x β p ∧ col p = a ∧ (x p).2 ≠ row (X + (x i).2) (rk (palette col) a) ∧
      ∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β| := by
    rintro β ⟨hβ, hcl, q, hq, q1, q2, q3⟩
    have hq' := hq
    rw [hWd] at hq'
    rcases Finset.mem_insert.1 hq' with rfl | hq'
    · have q1 : (x i).1 = β := q1
      exact absurd (by rw [q1]; unfold Near; rw [sub_self, abs_zero]; norm_num) (hi β hβ)
    · obtain ⟨p, -, rfl⟩ := (hQ q).1 hq'
      have q1 : (x p).1 = β := q1
      have q3 : (x p).2 - (x i).2 ≠ row X (rk (palette col) a) := q3
      refine ⟨β, p, ⟨hβ, by rw [q1]; exact wide_of_near (by unfold Near; rw [sub_self, abs_zero]; norm_num)⟩, q2, fun h => q3 ?_, fun k hk hf hc => hcl _ (mem hk) hf hc⟩
      rw [h]; unfold row; ring
  have fst : t.1 = (x i).1 → z.1 = (x i).1 := fun h => by
    rw [hz]
    show (x i).1 + β * (t.1 - (x i).1) = _
    rw [h]; ring
  have aim : ∀ s, t.2 = row X (rk (palette col) a) + s → z.2 = (x i).2 + β * (row (X + (x i).2) (rk (palette col) a) + s - (x i).2) := by
    intro s hd
    rw [hz]
    show (x i).2 + β * (t.2 + (x i).2 - (x i).2) = _
    rw [hd]
    unfold row; ring
  rcases hS with ⟨-, ht⟩ | ⟨hLg, hS⟩
  · exact .inl (stay ht)
  have hLg : Legit n (palette col) W X := by_contra fun h => hLg ⟨ho, h⟩
  have V : Views col x i a (X + (x i).2) := by
    refine ⟨ha, fun f hfi hf => ?_, ?_⟩
    · have h1 := hP _ (mem hfi) hf
      rw [offs f] at h1
      refine ⟨h1.1, fun h0 => ?_⟩
      obtain ⟨β, hC⟩ := h1.2 h0
      obtain ⟨p, hp⟩ := h.lead_ex hC.1
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      have hpc : col p = col f := hLg _ (mem hfi) hf β hC _ (mem hpi) (h.lead_near hp)
      have h2 := hC.2.2
      rw [offs f] at h2
      exact ⟨β, p, hp, hpc, h2, fun k hk hkf hc => hC.2.1 _ (mem hk) hkf hc, fun hc => hC.2.1 _ own hi hc⟩
    · have h1 := hP _ own hi
      rw [offi] at h1
      refine ⟨h1.1, fun h0 => ?_⟩
      obtain ⟨β, hC⟩ := h1.2 h0
      obtain ⟨p, hp⟩ := h.lead_ex hC.1
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      have hpc : col p = a := hLg _ own hi β hC _ (mem hpi) (h.lead_near hp)
      have h2 := hC.2.2
      rw [offi] at h2
      exact ⟨β, p, hp, hpc, h2, fun k hk hkf hc => hC.2.1 _ (mem hk) hkf hc⟩
  rcases hS with ⟨⟨⟨β', hN⟩, -⟩, ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩
  · exact .inr ⟨a, _, V, β, -(1 / 4), fst (by rw [ht]), aim _ (by rw [ht]; ring), fun _ => needs β' hN⟩
  · exact .inr ⟨a, _, V, β, 1 / 4, fst (by rw [ht]), aim _ (by rw [ht]), fun _ => needs β' hN⟩
  · exact .inl (stay ht)
  · exact .inr ⟨a, _, V, β, 0, fst (by rw [ht]), aim _ (by rw [ht, add_zero]), fun h => absurd rfl h⟩

end static

/-! ## 3. A foreign colour read in the half of `l'` -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenSeenService (halfOf mem_half below)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest Crest)
open SevenLastHomeInRest (ForeignIn Kept Past)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInKept (InKept HomeKept)
open SevenLastFalls (Views rk_close)
open SevenLastHomeWide (Mem)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i : Fin w.1.n} {s s₀ t T N J : ℕ} {H X Y : ℝ}

/-- **Two followers of the half of `l` are at the height of `l'`**, at home with its target strictly inside, if this height is `5/4` or more under `X` and the half of `l` is at most `1/4` from its rows under `X`. -/
theorem other_two (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0)
    (near : ∀ g, Mem (plc r α c t) b g → |gap w.1.col (plc r α c t) X g| ≤ 1 / 4) (deep : (plc r α c t l').2 ≤ X - 5 / 4) :
    ∃ g h, Mem (plc r α c t) b g ∧ Mem (plc r α c t) b h ∧ g ≠ h ∧ (plc r α c t g).2 = (plc r α c t l').2 ∧ (plc r α c t h).2 = (plc r α c t l').2 := by
  have D := O.duo
  have n6 : 6 ≤ w.1.n := by omega
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (plc r α c t l').2 := ⟨_, rfl⟩
  obtain ⟨u, u1, u2, -, S⟩ := P.look D n6 home' inw
  rw [← hY] at S deep ⊢
  have tm₀ := P.team D le_rfl P.le
  have tmu := P.team D u1 u2.le
  obtain ⟨hB0, hR⟩ := O.symm.rels hH.symm
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have W := SevenLastHomeInside.raw_of (N := N) O.symm n6 hB0 hR (by linarith) (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)) P.symm.le P.symm.rest P.symm.loose P.symm.inn P.symm.first
  obtain ⟨ν, _, Vν, q₀, hq₀⟩ := SevenLooseHalves.nearest_ex tm₀ (D.cells s₀) n6 D.even (D.lead s₀).1
  have G := W.flow Vν.mem Vν.min hq₀
  have mem : ∀ {g} v, g ∈ halfOf (plc r α c s₀) b → Mem (plc r α c v) b g := fun {g} v hg => by
    have h1 := inner_of tm₀ (mem_half.1 hg).1
    exact ⟨D.inner v h1, by rw [D.column v h1]; exact (mem_half.1 hg).2⟩
  have fl : ∀ g ∈ halfOf (plc r α c s₀) b, Y + 1 - below w.1.col g ≤ (plc r α c t g).2 := fun g hg => by
    have h1 := (abs_le.1 (near g (mem t hg))).1
    unfold gap rowOf row at h1
    unfold below
    linarith
  have flu : ∀ g ∈ halfOf (plc r α c s₀) b, Y + 1 - below w.1.col g ≤ (plc r α c u g).2 := fun g hg => (fl g hg).trans (G.anti hg u1 u2.le le_rfl)
  have base : (plc r α c u l).2 ≤ Y := by
    obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := S.lead b l (D.lead u)
    have := (tmu.way_facts (col := w.1.col) (Ξ := Y) (D.lead u).1 hf ho s0 s1).2.2.1
    rwa [← ex] at this
  have called : ∀ g ∈ halfOf (plc r α c s₀) b, (plc r α c u g).2 ≤ Y ∧ ((plc r α c u g).2 = Y ∨ plc r α c u l = signalFor w.1.col (plc r α c u) b Y g) := fun g hg => by
    obtain ⟨m1, m2⟩ := mem u hg
    rcases (S.foll g m1.foll).2 with ⟨-, h | h⟩ | ⟨-, -, h0, β, p, hp, hO, h, -⟩
    · exact ⟨h.le, .inl h⟩
    · exfalso
      have h1 := flu g hg
      unfold rowOf row at h; unfold below at h1; linarith
    · obtain rfl : β = b := own_unique hp.1 (D.lead u).1 (tmu.onCol m1.foll) hO m2
      obtain rfl := SevenSpan.lead_one D.n5 (D.cells u) hp (D.lead u)
      exact ⟨h0, .inr h⟩
  obtain ⟨f₀, hf₀⟩ := SevenLastHomeInRest.signal_once (col := w.1.col) tmu (D.lead u).1 (plc r α c u l) Y
  obtain ⟨g, hg, h, hh, gh, y1, y2⟩ := split_two (X := Y) G (SevenLateSignals.half_three tm₀ D.even n8 (D.lead s₀).1) u1 u2.le base (fun g hg => (called g hg).1) (fun g hg h hh gh => by
    rcases (called g hg).2 with h1 | h1
    · exact .inl h1
    rcases (called h hh).2 with h2 | h2
    · exact .inr h2
    exact absurd ((hf₀ g (mem u hg).1.foll (mem u hg).2 h1).trans (hf₀ h (mem u hh).1.foll (mem u hh).2 h2).symm) gh) fl
  exact ⟨g, h, mem t hg, mem t hh, gh, y1, y2⟩

/-- **A foreign colour read in the half of `l'` leaves only `n = 8` and `Crest`**, at the first last step after a rest, both leaders home, the target of `l'` strictly inside; every even `n ≥ 8`, any number of colours. -/
theorem crest_of_foreignIn (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : ForeignIn r α c b' X t) : w.1.n = 8 ∧ Crest r α c b' l' X t := by
  have D := O.duo
  have n6 : 6 ≤ w.1.n := by omega
  obtain ⟨s₀, P⟩ := Past.of O hH hN K st first hE
  have tm₀ := P.team D le_rfl P.le
  have tm := P.team D P.le le_rfl
  obtain ⟨i, hi, a', call, V, -, -, near⟩ := h
  have oi := (mem_half.1 hi).2
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  have ra' : (1 : ℝ) ≤ rk (palette w.1.col) a' := by exact_mod_cast rk_pos V.mem
  have hh : halfOf (plc r α c t) b' = halfOf (plc r α c s₀) b' := by
    ext g; rw [SevenSeenService.same_half tm₀ tm, mem_half]
  obtain ⟨hB0, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have W := SevenLastHomeInside.raw_of (N := N) O n6 hB0 hR (by linarith) (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)) P.le P.rest P.loose P.inn P.first
  obtain ⟨ν, _, Vν, q₀, hq₀⟩ := SevenLooseHalves.nearest_ex tm₀ (D.cells s₀) n6 D.even (D.lead' s₀).1
  have F := W.flow Vν.mem Vν.min hq₀
  have gp : ∀ (Z : ℝ) g, gap w.1.col (plc r α c t) Z g = (plc r α c t g).2 - (Z - below w.1.col g) := fun Z g => rfl
  have inn : ∀ g ∈ halfOf (plc r α c s₀) b', Inner w.1.n (plc r α c t g).1 := fun g hg => inner_of tm (mem_half.1 (hh ▸ hg)).1
  rcases split_home (X := X) F P.le (SevenLateSignals.half_three tm₀ D.even n8 (D.lead' s₀).1) (by show -offs b' (plc r α c t l').1 = 0; rw [home', offs_base D.b0', neg_zero]) (neg_pos.2 inw) (hh ▸ hi)
      (congrArg Prod.snd (D.look call.2.1).1) (fun g hg gi => near g gi (inn g hg)) (show (plc r α c t i).2 ≤ X - 5 / 4 by unfold row at o2; linarith) with ⟨⟨h, hh', hi', yh⟩, yi⟩ | ⟨hX, c3, j, hj, up, oth⟩
  swap
  · refine ⟨?_, hX, j, hh ▸ hj, by rw [gp]; linarith, fun f hf fj => by rw [gp]; linarith [oth f (hh ▸ hf) fj]⟩
    by_contra n10
    have := SevenLastHomeInRest.half_four tm₀ D.even (by
      have : w.1.n ≠ 9 := fun h => D.even (by rw [h]; decide)
      omega) (D.lead' s₀).1
    omega
  exfalso
  have yh : (plc r α c t h).2 = (plc r α c t l').2 := yh
  have nh := near h hi' (inn h hh')
  have deep : (plc r α c t l').2 ≤ X - 5 / 4 := by
    have h1 := (abs_le.1 nh).2
    have h2 := rowOf_le w.1.col X h
    unfold gap at h1; linarith
  have ne_i : ∀ {k}, Mem (plc r α c t) b k → k ≠ i := fun hk h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hk.1.foll) hk.2 (by rw [h]; exact oi))
  obtain ⟨g, k, hg, hk, gk, yg, yk⟩ := other_two P O n8 hH hN hE home' inw (fun g hg => near g (ne_i hg) hg.1) deep
  obtain ⟨a, ha⟩ : ∃ a, a = w.1.col g := ⟨_, rfl⟩
  have hma : a ∈ palette w.1.col := ha ▸ mem_palette _ _
  -- the height of `l'` is exactly the row of `a` in each view of `i`
  have exact' : ∀ {a'' X'}, Views w.1.col (plc r α c t) i a'' X' → (plc r α c t l').2 = row X' (rk (palette w.1.col) a) := fun V' => by
    have h1 := exact_two tm D.even (D.lead t).1 hg hk gk (ne_i hg) (ne_i hk) (yg.trans yk.symm) V'
    unfold gap rowOf at h1
    rw [← ha, yg] at h1; linarith
  rcases yi with yi | yi
  · have yi : (plc r α c t i).2 = (plc r α c t l').2 := yi
    rcases look_caller tm D.even call.1.foll (D.look call.2.1).2.2 (SevenLastHomeStrip.homes D home home') with h1 | ⟨a'', X', V', β, σ, z1, z2, hs⟩
    · exact call.2.2 h1
    have eY := exact' V'
    have h1 := V'.own.1
    rw [yi, eY] at h1
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    have ea : a = a'' := rk_close hma V'.mem (abs_lt.2 (by unfold row at h2 h3; constructor <;> linarith))
    subst ea
    by_cases s0 : σ = 0
    · refine call.2.2 (Prod.ext z1 ?_)
      rw [z2, s0, ← eY, yi]; ring
    · obtain ⟨β', p, hp, -, hne, cl⟩ := hs s0
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact SevenLastHomeInside.closer tm D.even (D.lead' t).1 (D.lead t).1 D.ne.symm ⟨call.1, oi⟩ hg (cl g (ne_i hg) hg.1.foll ha.symm)
      · exact hne eY
  · have yi : (plc r α c t i).2 = (plc r α c t l').2 - below w.1.col i := yi
    rw [yi, exact' V] at o1 o2
    unfold row below at o1 o2
    have h1 : (rk (palette w.1.col) a : ℝ) + rk (palette w.1.col) (w.1.col i) < rk (palette w.1.col) a' := by linarith
    have h2 : (rk (palette w.1.col) a' : ℝ) < rk (palette w.1.col) a + rk (palette w.1.col) (w.1.col i) + 1 := by linarith
    have h1 : rk (palette w.1.col) a + rk (palette w.1.col) (w.1.col i) < rk (palette w.1.col) a' := by exact_mod_cast h1
    have h2 : rk (palette w.1.col) a' < rk (palette w.1.col) a + rk (palette w.1.col) (w.1.col i) + 1 := by exact_mod_cast h2
    omega

/-- **So for even `n ≥ 10` no foreign colour is read in the half of `l'`**. -/
theorem no_foreignIn (O : Opn r α c e b b' l l' T) (n10 : 10 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) : ¬ ForeignIn r α c b' X t := fun h => by
  have := (crest_of_foreignIn O (by omega) hH hN K st first hE home home' inw h).1
  omega

/-! ## 4. The smaller residual -/

/-- **What is left with the target of `l'` strictly inside**: eight robots, and a foreign colour is read, with `Crest` and `Kept`; or none is read, and the state is `Perch`. -/
structure InEight (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InKept r α c b b' l l' X t
  eight : w.1.n = 8
  why : (Foreign r α c X t ∧ Kept r α c b b' l l' X t ∧ Crest r α c b' l' X t) ∨ (¬ Foreign r α c X t ∧ ∃ j, SevenLastHomeInTop.Perch r α c b b' l l' j X t)

/-- `InKept` at the first last step: over in time or `InEight`. -/
theorem over_or_inEight (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : InKept r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ InEight r α c b b' l l' X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases h.why with ⟨hf, hk, ⟨h8, hC⟩ | hin⟩ | ⟨own, h8, hP⟩
  · exact .inr ⟨h, h8, .inl ⟨hf, hk, hC⟩⟩
  · obtain ⟨h8, hC⟩ := crest_of_foreignIn O n8 hH hN K st first hE home home' h.old.old.old.old.old.old.old.old.old.inw hin
    exact .inr ⟨h, h8, .inl ⟨hf, hk, hC⟩⟩
  · exact .inr ⟨h, h8, .inr ⟨own, hP⟩⟩

/-- **The residual of this file**, for the leader `l'` whose target is off its base column. -/
def HomeEight (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InEight r α c b b' l l' X t)

/-- It is part of `HomeKept`. -/
theorem HomeEight.kept (h : HomeEight r α c b b' l l' t) : HomeKept r α c b b' l l' t := by
  obtain ⟨X, R, h | h⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr h.old⟩]

/-- For `n ≥ 10` only `OutRest` is left in it. -/
theorem HomeEight.out (h : HomeEight r α c b b' l l' t) (n10 : 10 ≤ w.1.n) : ∃ X, Reads r α c t X ∧ OutRest r α c b b' l l' X t := by
  obtain ⟨X, R, h | h⟩ := h
  · exact ⟨X, R, h⟩
  · have := h.eight
    omega

/-- **Case B with both leaders home, the residual with `InEight` for `InKept`.** -/
theorem over_or_homeEight (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomeEight r α c b b' l l' t ∨ HomeEight r α c b' b l' l t := by
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  rcases SevenLastHomeInKept.over_or_homeKept D n8 hF hH hN hJ K st first St home home' off hE with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, .inl h⟩)
  · exact (over_or_inEight D n8 hF hH hN K st first E1 home home' h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact .inr (.inr ⟨X, R, .inl h⟩)
  · exact (over_or_inEight D.symm n8 hF hH.symm hN (SevenLastHomeInside.rooted_symm K) st first E1 home' home h).imp id fun h => .inr ⟨X, R, .inr h⟩

/-- **For even `n ≥ 10`, case B with both leaders home**: over in time, or the target of a leader is outside and the state is `OutRest`.  Nothing is left with a target strictly inside alone. -/
theorem over_or_outRest (D : Duo r α c e b b' l l') (n10 : 10 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ OutRest r α c b' b l' l X t) := by
  rcases over_or_homeEight D (by omega) hF hH hN hJ K st first St home home' off hE with h | h | h
  · exact .inl h
  · obtain ⟨X, R, h⟩ := h.out n10
    exact .inr ⟨X, R, .inl h⟩
  · obtain ⟨X, R, h⟩ := h.out n10
    exact .inr ⟨X, R, .inr h⟩

end time

end SevenLastHomeInForeign

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
