module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInTop

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: `Flat` with a foreign colour is over in time

Hub task 7857, after 7849 (`SevenLastHomeInTop.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: one of the two shapes of the case with a foreign colour is settled for every even `n ≥ 8`, and a smaller residual `InKept` replaces `InPerch`.

**Case B, both leaders home**: at the first last step `t` after a rest both leaders are exactly on their base columns, and the target of `l'` is off its base column, here strictly inside.  `X` is the height that the robot reads which looks at
`t` (`Reads`).  `Foreign`: a follower `i` looks, takes a colour `a'` that is not its own, and is more than `1/2` from its own row under `X`.  `Flat`: the whole half of `l'` rests at the height of `l'` and has one colour `a`.  `ForeignIn`: `i` is in the half of `l'`.

## Results

1. **`Flat` with a foreign colour is over in time** (`over_of_flat_foreign`), every even `n ≥ 8`, any number of colours.  `Kept` is not used.
2. **The residual** (`over_or_inKept`, `over_or_homeKept`), even `n ≥ 8`: over in time, or `InKept` in place of `InPerch`.  With a foreign colour only `ForeignIn`, or `n = 8` with `Crest`, is left.

## Why

`Y` is the height of `l'`, `u` the last look of `l'` before `t`.

* **`i` is in the half of `l`**: in the half of `l'` it would be as far from its row as the others there, which are at most `1/4` off.  So all others of the half of `l` are at most `1/4` from their rows under `X`.
* **At most one of them is below `Y`** (`pair_sunk`).  At `u` each is at `Y`, or calls `l`, and only one can call at one place of `l`.  And of two followers of one half that were at the top or are under it, not both are under it while the leader is low: a call of the
  farther one puts the nearer one on its row, and each call of the nearer one from the top finds the farther one on its row.
* So a follower of the half of `l` beside `i` is at `Y`.  It has the colour `a`, so **`Y` is exactly the row of `a` under `X`** (`flat_exact`), and there is a free follower of colour `a` on its row in each half, with its target there (`SevenLastHomeInFlat.flat_pair`).
* **`l` is strictly below `Y`, place and target.**  If `i` is below `Y`, it was called to its place under `Y` for a rank greater than its own, and `l` has stayed under the ray of this call (`sunk_low`).  If `i` is at `Y`, all of the half of `l` are high, so `l` does not aim up
  (`SevenLastHomeInFew.aim_under`), and `l` is not at `Y`: else `i` would see both leaders on the row that it reads, and would not move (`no_call`).
* So the target of `l` is not strictly inside, as both leaders would be at one height then (`Past.level`).  The state is `SevenLastHomeInFew.Sinks`: two free followers on their rows, `i` is lost to them, and both leaders are low.  `over_of_sinks` ends the run.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases).  *Bounds* are `hF : IsFrame` (a frame at the start), `hH : Low` (at the start no leader is more than `H` over a robot), `hN` and `hJ` (lower bounds for `N` and `J`).
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Inside* is `inw` (the target of `l'` is strictly inside) and
`sink'` (this target is not above `l'`).  *Long* is `hE` with `crestEpochs J N _` epochs from `t` to `T`.  *Flow* is `F : SevenLastHomeInside.Flow` (one half in numbers from `s₀` to `t`), with followers of this half and times between `s₀` and `t`.  *Floor* is `fl` (each follower of the half,
in `sunk_low` each beside `i`, is `1` or more above its row under `Y`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_flat_foreign`** (item 1 of the task, for `Flat`) | Duo, `8 ≤ n`, Bounds, Rooted, Long, Home, Inside, `F : Flat`, `h : Foreign` | PROVED: over in time |
| **`over_or_inKept`** | Duo, `8 ≤ n`, Bounds, Rooted, Long, Home, `h : InPerch` | PROVED: over in time, or `InKept` |
| **`over_or_homeKept`** | Duo, `8 ≤ n`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Long | PROVED: over in time, or `HomeKept` for one of the two leaders |
| `HomeKept.perch` | `h : HomeKept` | PROVED: `HomePerch` holds |
| `flat_exact` | Duo, `8 ≤ n`, Home, `F : Flat`, `hue` (a follower of the half of `l` has the colour `a`), `up` (no follower is above `l'`), Read | PROVED, one state |
| `no_call` | Duo, Home, `hl` (both leaders at one height), `yi` (`i` at this height), `ha` (`a` is a colour of the team), `exact'` (this height is the row of `a` under each reading) | PROVED, one state: `i` is not `Called` |
| **`pair_sunk`**, `pair_near` | Flow; `jh` or `hκ` (two followers; `j` nearer than `h`); `h0`, `hw`, `hτ` (`s₀ ≤ w ≤ τ ≤ t`); `top` (one is at `T` at `w`); `sj`, `sh` (both below `T` at `τ`); `mj`, `mh` (the leader is more than `1/3` under the reading with each on its row) | PROVED, numbers: impossible |
| **`sunk_low`** | Flow, Floor; `h0`, `h1`; `i`, `f`, `q` in the half, different; `yf` (`f` at `Y`); `up`, `base` (the half and the leader not above `Y` at `u`); `spot` (each follower at `u` at `Y`, or on its row under `Y`, or the leader below `Y`); `yi`, `yi'`, `rest` (`i` rests, not at `Y` and not on its row under `Y`) | PROVED, numbers |
| `aim_base`, `under` | Flow; the times; followers `1` or more above their rows under `Y` and not above `Y`; the leader not above `Y` at `u` (`under`: also its target) | PROVED, numbers |
| `hold`, `last_call`, `mix_top` | Flow, a follower, the times; `hold`: `a`, `a'` (the leader is at most `1/3` under the reading with `q` on its row); `mix_top`: numbers only | PROVED, numbers |
| `InKept`, `HomeKept` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  That `Flat` with a foreign colour occurs at a first last step is not claimed.

**Not covered here.**

* **What follows `InKept`**, and which of its cases occur at a first last step.  In full they are, all with the fields of `InPerch`:
  * *a foreign colour is read in the half of `l'`* (`ForeignIn`), with `Kept`, every even `n ≥ 8`.  Item (2) of the task: nothing is new here.  The way of this file does not apply: `over_of_sinks` asks for the misreading follower in the half of the leader whose target is not
    strictly inside;
  * *a foreign colour is read, `n = 8`, `Crest`*, with `Kept`.  Item (3) of the task: nothing is new here;
  * *no foreign colour, `n = 8`, `Perch`*.  Not treated.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomeKept` as it is.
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

namespace SevenLastHomeInKept

/-! ## 1. One half in numbers -/

section numbers

open SevenLastHomeInside (Cal Flow Down)
open SevenLooseHalves (le_mix' lt_mix)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f g h i j q : Fin N} {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t u w x τ : ℕ} {Y T : ℝ}

/-- A point between two numbers that are at most `c` is at most `c`. -/
theorem mix_top {a b c γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (h : a ≤ c) (h' : b ≤ c) : a + γ * (b - a) ≤ c := by
  nlinarith [mul_nonneg g0 (sub_nonneg.2 h'), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h)]

/-- **A leader that is at most `1/3` below the reading under which `q` is on its row stays so**, place and target, while `q` sinks: a reading with `q` at the top would be lower than the leader, and a dive needs `q` near the leader. -/
theorem hold (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hq : q ∈ H) (h0 : s₀ ≤ x) (h : x ≤ w) (a : y x q + ρ q - 1 / 3 ≤ v x) (a' : y x q + ρ q - 1 / 3 ≤ v' x) :
    w ≤ t → y w q + ρ q - 1 / 3 ≤ v w ∧ y w q + ρ q - 1 / 3 ≤ v' w := by
  have rq := (F.sg.nums hq).2.2.2
  induction w, h using Nat.le_induction with
  | base => exact fun _ => ⟨a, a'⟩
  | succ w h ih =>
    intro hw
    obtain ⟨i1, i2⟩ := ih (by omega)
    have fl := (F.fall w (by omega) (by omega) q hq).1
    rcases F.lead w (by omega) (by omega) with ⟨⟨-, e2⟩, β, b0, b1, -, e4⟩ | ⟨⟨-, e2⟩, -, mv⟩
    · have := le_mix' b0 b1 i1 i2
      exact ⟨by rw [e4]; linarith, by rw [e2]; linarith⟩
    refine ⟨by rw [e2]; linarith, ?_⟩
    rcases mv with ⟨-, e⟩ | ⟨X, g, hg, s, s', t0, t1, t0', t1', ⟨-, b1⟩, ⟨-, b2⟩, al, -, -⟩ | ⟨e, -⟩ | ⟨-, -, dv⟩
    · rw [e]; linarith
    · have n1 := (F.ray_near hg (X := X) t0 t1).1
      have n2 := (F.ray_near hg (X := X) t0' t1').2
      rcases al q hq with o | o <;> linarith
    · rw [e]; linarith
    · linarith [dv q (F.sub hq)]

/-- **Of two followers of one half that were at the top `T` or are now under it, not both are under it**, if the leader is low then: `j` nearer than `h`.  A call of `h` puts `j` on its row, and the leader stays high over it (`hold`).  So `h` is static, and
each call of `j` from the top finds `h` on its row, with the same result. -/
theorem pair_near (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) (hh : h ∈ H) (hκ : κ j < κ h) (h0 : s₀ ≤ w) (hw : w ≤ τ) (hτ : τ ≤ t) (top : y w j = T ∨ y w h = T)
    (sj : y τ j < T) (sh : y τ h < T) (mj : v τ < y τ j + ρ j - 1 / 3) (mh : v τ < y τ h + ρ h - 1 / 3) : False := by
  have hν : h ≠ ν := by
    rintro rfl
    by_cases e : j = h
    · rw [e] at hκ; exact lt_irrefl _ hκ
    · exact lt_asymm hκ (F.min j hj e)
  have hj' : h ≠ j := fun e => by rw [e] at hκ; exact lt_irrefl _ hκ
  have rh := (F.sg.nums hh).2.2.2
  have noc : ∀ x z', s₀ ≤ x → x < τ → ¬ Cal H ρ κ M C S h (y x) (P x) (v x) z' := by
    rintro x z' a b ⟨X, k, k1, k2, e1, e2, -, nr, -, -⟩
    have yj := nr j hj hκ
    obtain ⟨c1, c2, -⟩ := F.at_call hh hν a (by omega) k1 k2 e1 e2 nr
    have := (hold F hj a b.le (by rw [yj]; linarith) (by rw [yj]; linarith) hτ).1
    linarith
  have st : ∀ x, s₀ ≤ x → x ≤ τ → y x h = y s₀ h := fun x a b =>
    (F.still hh le_rfl a (F.root.2 h hh) (b.trans hτ) fun x' a' b' => (F.foll x' a' (by omega) h hh).resolve_right (noc x' _ a' (by omega))).1
  have yh : ∀ x, s₀ ≤ x → x ≤ τ → y x h = y τ h := fun x a b => (st x a b).trans (st τ (by omega) le_rfl).symm
  have yw : y w j = T := top.resolve_right (by rw [yh w h0 hw]; exact sh.ne)
  have call : ∀ x z', s₀ ≤ x → x < τ → T ≤ y x j → ¬ Cal H ρ κ M C S j (y x) (P x) (v x) z' := by
    rintro x z' a b yx ⟨X, k, k1, k2, e1, e2, oth, -, le, -⟩
    have hx := yh x a b.le
    have s1 := F.sg.third hj k1 k2
    rcases oth h hh hj' with o | o
    · linarith
    have tg : X - 1 / 3 ≤ v' x := by
      rcases F.leg a (by omega) with ⟨⟨-, e⟩, -⟩ | ⟨w₀, u1, u2, -, mv, way⟩
      · rw [e]; linarith
      obtain ⟨γ, g0, g1, -, a4, -⟩ := way x u2.le le_rfl
      have hy := yh w₀ u1 (by omega)
      rcases mv with ⟨-, e⟩ | ⟨X', g, hg, s, s', t0, t1, t0', t1', ⟨-, b1⟩, ⟨-, b2⟩, al, -, -⟩ | ⟨e, -⟩ | ⟨-, e, dv⟩
      · rw [e, sub_self, mul_zero, add_zero] at a4; linarith
      · have n1 := F.ray_near hg (X := X') t0 t1
        have n2 := F.ray_near hg (X := X') t0' t1'
        rcases al h hh with o' | o'
        · have := mix_top g0 g1 (by rw [b1]; exact n1.1 : v w₀ ≤ X') (by rw [b2]; exact n2.1 : v' x ≤ X')
          rw [← a4] at this; linarith
        · linarith
      · rw [e, sub_self, mul_zero, add_zero] at a4; linarith
      · have := dv h (F.sub hh)
        have := Flow.way_ge g0 e
        rw [← a4] at this; linarith
    have := (hold F hh a b.le (by linarith) (by linarith) hτ).1
    linarith
  by_cases pend : z w j < y w j
  · obtain ⟨x, x1, x2, cal, -⟩ := F.last hj h0 (hw.trans hτ) pend
    exact call x _ x1 (by omega) (by rw [← yw]; exact F.anti hj x1 x2.le (hw.trans hτ)) cal
  · have rest : z w j = y w j := le_antisymm (F.sink w h0 (hw.trans hτ) j hj) (not_lt.1 pend)
    have key : ∀ x, w ≤ x → x ≤ τ → y x j = T ∧ z x j = T := by
      intro x hx
      induction x, hx using Nat.le_induction with
      | base => exact fun _ => ⟨yw, rest.trans yw⟩
      | succ x hx ih =>
        intro hx'
        obtain ⟨i1, i2⟩ := ih (by omega)
        obtain ⟨f1, f2⟩ := F.fall x (by omega) (by omega) j hj
        refine ⟨by linarith, ?_⟩
        rcases F.foll x (by omega) (by omega) j hj with e | cal
        · rw [e]; exact i2
        · exact absurd cal (call x _ (by omega) (by omega) i1.ge)
    exact sj.ne (key τ hw le_rfl).1

/-- The same without an order of the two. -/
theorem pair_sunk (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) (hh : h ∈ H) (jh : j ≠ h) (h0 : s₀ ≤ w) (hw : w ≤ τ) (hτ : τ ≤ t) (top : y w j = T ∨ y w h = T)
    (sj : y τ j < T) (sh : y τ h < T) (mj : v τ < y τ j + ρ j - 1 / 3) (mh : v τ < y τ h + ρ h - 1 / 3) : False := by
  rcases lt_trichotomy (κ j) (κ h) with e | e | e
  · exact pair_near F hj hh e h0 hw hτ top sj sh mj mh
  · exact jh (F.fan.key j hj h hh e)
  · exact pair_near F hh hj e h0 hw hτ top.symm sh sj mh mj

/-- **The target of a leader that is not above `Y` is not above `Y`**, if two followers of its half are not above `Y` and `1` or more above their rows under it: it could only be on the way up along a ray, with both at the top of this reading before. -/
theorem aim_base (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (h0 : s₀ ≤ u) (h1 : u ≤ t) (hj : j ∈ H) (hh : h ∈ H) (jh : j ≠ h) (base : v u ≤ Y)
    (fj : Y + 1 - ρ j ≤ y u j) (fh : Y + 1 - ρ h ≤ y u h) (uj : y u j ≤ Y) (uh : y u h ≤ Y) : v' u ≤ Y := by
  by_contra hc
  have hc := not_le.1 hc
  rcases F.leg h0 h1 with ⟨⟨-, e⟩, -⟩ | ⟨w₀, u1, u2, -, mv, way⟩
  · linarith
  obtain ⟨γ, g0, g1, -, a4, -⟩ := way u u2.le le_rfl
  have low : v w₀ ≤ Y := by
    by_contra h
    have := lt_mix g0 g1 (not_le.1 h) hc
    linarith
  rcases mv with ⟨-, e⟩ | ⟨X, g, hg, s, s', t0, t1, t0', t1', ⟨-, b1⟩, ⟨-, b2⟩, al, -, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
  · linarith
  · have n1 := (F.ray_near hg (X := X) t0 t1).2
    have n2 := (F.ray_near hg (X := X) t0' t1').1
    have aj := F.anti hj u1 u2.le h1
    have tj : y w₀ j = X := (al j hj).resolve_right fun o => by linarith
    exact pair_sunk F hj hh jh u1 u2.le h1 (.inl tj) (by linarith) (by linarith) (by linarith) (by linarith)
  · linarith
  · linarith

/-- **From then on the leader is not above `Y`**, place and target. -/
theorem under (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (h0 : s₀ ≤ u) (hq : q ∈ H) (fq : Y + 1 - ρ q ≤ y t q) (uq : y u q ≤ Y) (base : v u ≤ Y) (base' : v' u ≤ Y) (h : u ≤ w) :
    w ≤ t → v w ≤ Y ∧ v' w ≤ Y := by
  induction w, h using Nat.le_induction with
  | base => exact fun _ => ⟨base, base'⟩
  | succ w h ih =>
    intro hw
    obtain ⟨i1, i2⟩ := ih (by omega)
    rcases F.lead w (by omega) (by omega) with ⟨⟨-, e2⟩, β, b0, b1, -, e4⟩ | ⟨⟨-, e2⟩, -, mv⟩
    · exact ⟨by rw [e4]; exact mix_top b0 b1 i1 i2, by rw [e2]; exact i2⟩
    refine ⟨by rw [e2]; exact i1, ?_⟩
    rcases mv with ⟨-, e⟩ | ⟨X, g, hg, s, s', t0, t1, t0', t1', ⟨-, b1⟩, ⟨-, b2⟩, al, -, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
    · rw [e]; exact i1
    · have n1 := (F.ray_near hg (X := X) t0 t1).2
      have n2 := (F.ray_near hg (X := X) t0' t1').1
      have a1 := F.anti hq h0 h (by omega)
      have a2 := F.anti hq (by omega) (by omega : w ≤ t) le_rfl
      rcases al q hq with o | o <;> linarith
    · rw [e]; exact i1
    · exact e.trans i1

/-- **The last call of a follower**, pending or not: it has not moved up to `w`, or it was called at some `x < w`, and has kept this target since. -/
theorem last_call (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hf : f ∈ H) (h0 : s₀ ≤ w) : w ≤ t →
    ((∀ x, s₀ ≤ x → x ≤ w → y x f = y s₀ f) ∧ z w f = y s₀ f) ∨ ∃ x, s₀ ≤ x ∧ x < w ∧ Cal H ρ κ M C S f (y x) (P x) (v x) (z w f) ∧ ∀ x', x < x' → x' ≤ w → z x' f = z w f := by
  induction w, h0 using Nat.le_induction with
  | base => exact fun _ => .inl ⟨fun x a b => by rw [le_antisymm b a], F.root.2 f hf⟩
  | succ w h0 ih =>
    intro hw
    rcases F.foll w h0 (by omega) f hf with e | cal
    · rcases ih (by omega) with ⟨i1, i2⟩ | ⟨x, x1, x2, x3, x4⟩
      · refine .inl ⟨fun x a b => ?_, e.trans i2⟩
        rcases b.lt_or_eq with b | rfl
        · exact i1 x a (by omega)
        · obtain ⟨f1, f2⟩ := F.fall w h0 (by omega) f hf
          rw [i1 w h0 le_rfl] at f1
          rw [i2] at f2
          exact le_antisymm f1 f2
      · refine .inr ⟨x, x1, by omega, by rw [e]; exact x3, fun x' a b => ?_⟩
        rcases b.lt_or_eq with b | rfl
        · rw [e]; exact x4 x' a (by omega)
        · rfl
    · exact .inr ⟨w, h0, Nat.lt_succ_self w, cal, fun x' a b => by rw [show x' = w + 1 by omega]⟩

set_option maxHeartbeats 1000000 in
/-- **The leader is strictly below `Y`**, place and target, if the follower `i` rests below `Y` and not on its row under `Y`, while `f` is at `Y` and `q` is `1` or more above its row.  At the last call of `i` the reading was `Y` (`pair_sunk`), and from then on
the leader is not above the ray of this call.  It would come home to `Y` only on the ray of `i`, with `i` on its row; but `i` goes lower, so it was called for a greater rank, and the ray of `i` is above that of the call. -/
theorem sunk_low (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (h0 : s₀ ≤ u) (h1 : u ≤ t) (hi : i ∈ H) (hf : f ∈ H) (hq : q ∈ H) (fi : f ≠ i) (qi : q ≠ i) (fq : f ≠ q)
    (yf : y t f = Y) (fl : ∀ g ∈ H, g ≠ i → Y + 1 - ρ g ≤ y t g) (up : ∀ g ∈ H, y u g ≤ Y) (base : v u ≤ Y) (spot : ∀ g ∈ H, y u g = Y ∨ y u g = Y - ρ g ∨ v u < Y)
    (yi : y t i ≠ Y) (yi' : y t i ≠ Y - ρ i) (rest : z t i = y t i) : v t < Y ∧ v' t < Y := by
  have rf := (F.sg.nums hf).2.2.2
  have rq := (F.sg.nums hq).2.2.2
  have flq := fl q hq qi
  have hif : ∀ x, s₀ ≤ x → x ≤ t → Y ≤ y x f := fun x a b => by rw [← yf]; exact F.anti hf a b le_rfl
  have hiq : ∀ x, s₀ ≤ x → x ≤ t → Y + 1 - ρ q ≤ y x q := fun x a b => flq.trans (F.anti hq a b le_rfl)
  have uf : y u f = Y := le_antisymm (up f hf) (hif u h0 h1)
  have base' : v' u ≤ Y := aim_base F h0 h1 hf hq fq base (by linarith) (hiq u h0 h1) (up f hf) (up q hq)
  have und : ∀ w, u ≤ w → w ≤ t → v w ≤ Y ∧ v' w ≤ Y := fun w a b => under F h0 hf (by linarith) (up f hf) base base' a b
  -- a ride of a leader that is not above `Y` has the reading `Y`, if `f` is at `Y`
  have read : ∀ {w g X s}, g ∈ H → 0 ≤ s → s ≤ 1 → v w = X - s * d g → v w ≤ Y → y w f = Y → (y w f = X ∨ y w f = X - ρ f) → X = Y := fun {w g X s} hg t0 t1 b1 hv e o => by
    have n1 := (F.ray_near hg (X := X) t0 t1).2
    rcases o with o | o <;> linarith
  rcases last_call F hi (h0.trans h1) le_rfl with ⟨st, -⟩ | ⟨x, x1, x2, ⟨X, k, k1, k2, e1, e2, oth, near, le, land⟩, zc⟩
  · -- never called
    have si : ∀ w, s₀ ≤ w → w ≤ t → y w i = y t i := fun w a b => (st w a b).trans (st t (by omega) le_rfl).symm
    have vu : v u < Y := by
      rcases spot i hi with h | h | h
      · exact absurd ((si u h0 h1).symm.trans h) yi
      · exact absurd ((si u h0 h1).symm.trans h) yi'
      · exact h
    have start : v' u < Y := by
      refine lt_of_le_of_ne base' fun hc => ?_
      rcases F.leg h0 h1 with ⟨⟨-, e⟩, -⟩ | ⟨w₀, u1, u2, -, mv, way⟩
      · linarith
      obtain ⟨γ, g0, g1, -, a4, -⟩ := way u u2.le le_rfl
      rcases mv with ⟨-, e⟩ | ⟨X, g, hg, s, s', t0, t1, t0', t1', ⟨-, b1⟩, ⟨-, b2⟩, al, -, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
      · rw [e, sub_self, mul_zero, add_zero] at a4; linarith
      · have n1 := (F.ray_near hg (X := X) t0 t1).2
        have n2 := F.ray_near hg (X := X) t0' t1'
        have yw := hif w₀ u1 (by omega)
        have tf : y w₀ f = X := (al f hf).resolve_right fun o => by
          have := le_mix' g0 g1 (by rw [b1]; exact n1 : X - 1 / 3 ≤ v w₀) (by rw [b2]; exact n2.2 : X - 1 / 3 ≤ v' u)
          rw [← a4] at this; linarith
        have eX : X = Y := by
          by_contra hne
          have : Y < X := lt_of_le_of_ne (by linarith) (Ne.symm hne)
          exact pair_sunk F hf hq fq u1 u2.le h1 (.inl tf) (by linarith) (by linarith [up q hq]) (by linarith) (by linarith [hiq u h0 h1])
        rcases al i hi with o | o
        · exact yi (by rw [← si w₀ u1 (by omega), o, eX])
        · exact yi' (by rw [← si w₀ u1 (by omega), o, eX])
      · rw [e, sub_self, mul_zero, add_zero] at a4; linarith
      · have := Flow.way_le g1 e
        rw [← a4] at this; linarith
    have key : ∀ w, u ≤ w → w ≤ t → v w < Y ∧ v' w < Y := by
      intro w h
      induction w, h using Nat.le_induction with
      | base => exact fun _ => ⟨vu, start⟩
      | succ w h ih =>
        intro hw
        obtain ⟨i1, i2⟩ := ih (by omega)
        rcases F.lead w (by omega) (by omega) with ⟨⟨-, a2⟩, β, b0, b1, -, a4⟩ | ⟨⟨-, a2⟩, -, mv⟩
        · exact ⟨by rw [a4]; exact SevenLooseHalves.mix_lt b0 b1 i1 i2, by rw [a2]; exact i2⟩
        refine ⟨by rw [a2]; exact i1, ?_⟩
        rcases mv with ⟨-, e⟩ | ⟨X, g, hg, s, s', t0, t1, t0', t1', ⟨-, b1⟩, -, al, -, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
        · rw [e]; exact i1
        · exfalso
          have fw : y w f = Y := le_antisymm ((F.anti hf h0 h (by omega)).trans uf.le) (hif w (by omega) (by omega))
          have eX := read hg t0 t1 b1 i1.le fw (al f hf)
          rcases al i hi with o | o
          · exact yi (by rw [← si w (by omega) (by omega), o, eX])
          · exact yi' (by rw [← si w (by omega) (by omega), o, eX])
        · rw [e]; exact i1
        · exact e.trans_lt i1
    exact key t h1 le_rfl
  · -- called at `x` for the last time
    obtain ⟨c0, s0, cs⟩ := F.sg.pos i hi k k1 k2
    have s3 := F.sg.third hi k1 k2
    have vt := (und t h1 le_rfl).1
    -- a follower on its row at `x` is `Down` from then on
    have down : ∀ g ∈ H, g ≠ i → y x g = X - ρ g → SevenLastHomeInside.Down y v v' g x := fun g hg gi o => by
      by_cases iν : i = ν
      · have rg := (F.sg.nums hg).2.2.2
        have h3 : y x g + 3 / 4 < v x := by rw [o, e2]; linarith
        obtain ⟨a, a1, a2, ⟨T, -⟩ | K⟩ := F.half x x1 x2.le
        · exact ⟨h3, T.others g hg (by rw [← iν]; exact gi) h3⟩
        · exfalso
          have := a2 k k1 k2
          rw [← iν] at this
          linarith [K.2.2.1]
      · exact (F.at_call hi iν x1 x2.le k1 k2 e1 e2 near).2.2 g hg o
    have tf : y x f = X := (oth f hf fi).resolve_right fun o => by
      have := (F.down_on hf x1 x2.le (down f hf fi o) le_rfl).1
      linarith
    have eX : X = Y := by
      by_contra hne
      have hlt : Y < X := lt_of_le_of_ne (by rw [← tf]; exact hif x x1 x2.le) (Ne.symm hne)
      have xu : x < u := by
        by_contra hxu
        have := F.anti hf h0 (not_lt.1 hxu) x2.le
        linarith
      exact pair_sunk F hf hq fq x1 xu.le h1 (.inl tf) (by linarith) (by linarith [up q hq]) (by linarith) (by linarith [hiq u h0 h1])
    subst eX
    have yq : y x q ≤ X := by rcases oth q hq qi with o | o <;> linarith
    -- the ray of `i` is not reached with `i` on its row
    have ray_i : ∀ w, s₀ ≤ w → w ≤ t → y w i = X - ρ i → rnk i < k := fun w a b o => by
      have h2 := F.anti hi a b le_rfl
      by_contra hk
      have hk : (k : ℝ) ≤ rnk i := by exact_mod_cast not_lt.1 hk
      have := F.sg.row i hi
      rw [rest] at land
      exact yi' (le_antisymm (h2.trans o.le) (by linarith))
    have start : v' x < X ∧ P' x * S i k ≤ (X - v' x) * C i k := by
      rcases F.leg x1 x2.le with ⟨⟨a1, a2⟩, -⟩ | ⟨w₀, w1, w2, -, mv, way⟩
      · rw [a1, a2, e1, e2]; exact ⟨by linarith, by nlinarith⟩
      obtain ⟨γ, g0, g1, a3, a4, -⟩ := way x w2.le le_rfl
      rcases mv with ⟨b1, b2⟩ | ⟨X', g, hg, s, s', t0, t1, t0', t1', b1, b2, al, -, dir⟩ | ⟨b1, b2, -⟩ | ⟨b1, b2, -⟩
      · rw [b1, sub_self, mul_zero, add_zero] at a3
        rw [b2, sub_self, mul_zero, add_zero] at a4
        rw [b1, b2, ← a3, ← a4, e1, e2]; exact ⟨by linarith, by nlinarith⟩
      · have c1 : P x = (s + γ * (s' - s)) * A g := by rw [a3, b1.1, b2.1]; ring
        have c2 : v x = X' - (s + γ * (s' - s)) * d g := by rw [a4, b1.2, b2.2]; ring
        have q0 : 0 ≤ s + γ * (s' - s) := le_mix' g0 g1 t0 t0'
        have q1 : s + γ * (s' - s) ≤ 1 := mix_top g0 g1 t1 t1'
        have n1 := (F.ray_near hg (X := X') q0 q1).2
        rw [← c2] at n1
        have yw := hif w₀ w1 (by omega)
        have tf' : y w₀ f = X' := (al f hf).resolve_right fun o => by linarith
        have eX' : X' = X := by
          by_contra hne
          have : X < X' := lt_of_le_of_ne (by linarith) (Ne.symm hne)
          exact pair_sunk F hf hq fq w1 w2.le x2.le (.inl tf') (by linarith) (by linarith) (by linarith) (by linarith [hiq x x1 x2.le])
        subst eX'
        obtain ⟨Ag, dg, -, -⟩ := F.sg.nums hg
        have nm := F.fan.norm g hg
        have c3 : (s + γ * (s' - s)) * A g = C i k := c1.symm.trans e1
        have c4 : (s + γ * (s' - s)) * d g = S i k := by linarith
        have σ1 : s + γ * (s' - s) = 1 := by
          have h5 : (s + γ * (s' - s)) ^ 2 * (A g ^ 2 + d g ^ 2) = 1 / 9 := by rw [← cs, ← c3, ← c4]; ring
          rw [nm] at h5
          nlinarith
        rw [σ1, one_mul] at c3 c4
        have gi : g = i := by
          by_contra hne
          have o2 := (F.sg.own g hg).2
          rcases lt_trichotomy (κ g) (κ i) with h | h | h
          · have := F.sg.far g hg i hi h _ _ (F.sg.rk1 g hg) (F.sg.rkM g hg) k1 k2
            linarith
          · exact hne (F.fan.key g hg i hi h)
          · have := F.sg.far i hi g hg h _ _ k1 k2 (F.sg.rk1 g hg) (F.sg.rkM g hg)
            linarith
        subst gi
        have s'0 : 0 < s' := by
          refine lt_of_le_of_ne t0' fun hz => ?_
          rcases dir with ⟨ss, -⟩ | ⟨-, yg⟩
          · linarith
          have hk := ray_i w₀ w1 (by omega) yg
          have := F.sg.turn g hg _ _ (F.sg.rk1 g hg) k2 hk
          have := (F.sg.own g hg).2
          linarith
        rw [b2.1, b2.2, c3, c4]
        exact ⟨by linarith [mul_pos s'0 s0], by nlinarith⟩
      · have a5 : P' x ≤ P x := by rw [a3]; exact Flow.way_le g1 b2
        have a6 : v' x = v x := by rw [a4, b1]; ring
        rw [a6, e2]; rw [e1] at a5; exact ⟨by linarith, by nlinarith⟩
      · have a5 : P' x = P x := by rw [a3, b1]; ring
        have a6 : v' x ≤ v x := by rw [a4]; exact Flow.way_le g1 b2
        rw [a5, e1]; rw [e2] at a6; exact ⟨by linarith, by nlinarith⟩
    have key : ∀ w, x ≤ w → w ≤ t → (v w < X ∧ P w * S i k ≤ (X - v w) * C i k) ∧ v' w < X ∧ P' w * S i k ≤ (X - v' w) * C i k := by
      intro w h
      induction w, h using Nat.le_induction with
      | base => exact fun _ => ⟨⟨by rw [e2]; linarith, by rw [e1, e2]; nlinarith⟩, start⟩
      | succ w h ih =>
        intro hw
        obtain ⟨⟨i1, i2⟩, i3, i4⟩ := ih (by omega)
        rcases F.lead w (by omega) (by omega) with ⟨⟨a1, a2⟩, β, b0, b1, a3, a4⟩ | ⟨⟨a1, a2⟩, -, mv⟩
        · refine ⟨⟨by rw [a4]; exact SevenLooseHalves.mix_lt b0 b1 i1 i3, ?_⟩, by rw [a2]; exact i3, by rw [a1, a2]; exact i4⟩
          rw [a3, a4]; nlinarith [mul_le_mul_of_nonneg_left i2 (sub_nonneg.2 b1), mul_le_mul_of_nonneg_left i4 b0]
        refine ⟨⟨by rw [a2]; exact i1, by rw [a1, a2]; exact i2⟩, ?_⟩
        rcases mv with ⟨b1, b2⟩ | ⟨X', g, hg, s, s', t0, t1, t0', t1', b1, b2, al, -, dir⟩ | ⟨b1, b2, -⟩ | ⟨b1, b2, -⟩
        · rw [b1, b2]; exact ⟨i1, i2⟩
        · have fw : y w f = X := le_antisymm ((F.anti hf x1 h (by omega)).trans tf.le) (hif w (by omega) (by omega))
          have eX' := read hg t0 t1 b1.2 i1.le fw (al f hf)
          subst eX'
          obtain ⟨Ag, dg, -, -⟩ := F.sg.nums hg
          have sp : 0 < s := lt_of_le_of_ne t0 fun h => by rw [b1.2, ← h] at i1; linarith
          rw [b1.1, b1.2] at i2
          have i5 : A g * S i k ≤ d g * C i k := by
            have : s * (A g * S i k) ≤ s * (d g * C i k) := by linarith
            exact le_of_mul_le_mul_left this sp
          have s'0 : 0 < s' := by
            refine lt_of_le_of_ne t0' fun hz => ?_
            rcases dir with ⟨ss, -⟩ | ⟨-, yg⟩
            · linarith
            have gi : g = i := by
              by_contra hne
              linarith [(fl g hg hne).trans (F.anti hg (by omega) (by omega : w ≤ t) le_rfl)]
            subst gi
            have hk := ray_i w (by omega) (by omega) yg
            have h3 := F.sg.turn g hg _ _ (F.sg.rk1 g hg) k2 hk
            have h4 := F.sg.wide hg hg (F.sg.rk1 g hg) (F.sg.rkM g hg) k1 k2 h3
            rw [← (F.sg.own g hg).2] at h3; rw [← (F.sg.own g hg).1] at h4
            linarith [mul_lt_mul_of_pos_right h4 s0, mul_lt_mul_of_pos_left h3 c0]
          rw [b2.1, b2.2]
          exact ⟨by linarith [mul_pos s'0 dg], by linarith [mul_le_mul_of_nonneg_left i5 t0']⟩
        · rw [b1]; exact ⟨i1, by nlinarith⟩
        · rw [b1]; exact ⟨by linarith, by nlinarith⟩
    exact ⟨(key t x2.le le_rfl).1.1, (key t x2.le le_rfl).2.1⟩

end numbers

/-! ## 2. `Flat` with a foreign colour -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenSeenService (halfOf mem_half below far)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OnRow Foreign)
open SevenLastHomeRest (OutRest Crest Flat)
open SevenLastHomeInRest (ForeignIn Kept Past)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInTop (InPerch HomePerch)
open SevenLastFalls (rk_close)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i : Fin w.1.n} {a a' : Fin w.1.m} {s s₀ t T N J : ℕ} {H X : ℝ}

/-- **With `Flat` the height of `l'` is exactly the row of the colour `a`** under each reading, if some follower of the half of `l` has this colour, and no follower is above `l'`. -/
theorem flat_exact (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (F : Flat r α c b' l' a t)
    (hue : ∃ h, SevenLastHomeWide.Mem (plc r α c t) b h ∧ w.1.col h = a) (up : ∀ g, Inner w.1.n (plc r α c t g).1 → (plc r α c t g).2 ≤ (plc r α c t l').2) (R : Reads r α c t X) :
    (plc r α c t l').2 = row X (rk (palette w.1.col) a) := by
  obtain ⟨g, -, -, ⟨hg, -⟩, -, cg, -⟩ := SevenLastHomeInFlat.flat_pair D n8 home home' R F hue
  have h1 := hg.2
  unfold gap rowOf at h1
  rw [cg] at h1
  refine le_antisymm (not_lt.1 fun hn => ?_) (by linarith [up g hg.1.1])
  refine SevenLastHomeJoin.half_not_above D n8 home home' R (fun f hf f' hf' => (F f hf).1.trans (F f' hf').1.symm) fun f hf => ?_
  obtain ⟨c0, y0, -⟩ := F f hf
  unfold gap rowOf
  rw [c0, y0]
  linarith

/-- **A follower does not move** if it is exactly on the row that it reads and both leaders are at its height: whom it would call is on the row of its colour. -/
theorem no_call (D : Duo r α c e b b' l l') (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (hl : (plc r α c t l).2 = (plc r α c t l').2) (yi : (plc r α c t i).2 = (plc r α c t l').2)
    (ha : a ∈ palette w.1.col) (exact' : ∀ X, Reads r α c t X → (plc r α c t l').2 = row X (rk (palette w.1.col) a)) : ¬ SevenLooseCut.Called r α c t i := fun call => by
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  rcases SevenLastCaseOne.look_exact tm D.even call.1.foll (D.look call.2.1).2.2 (SevenLastHomeStrip.homes D home home') with h | ⟨a'', X, V, β, σ, -, -, z1, z2, hs, -⟩
  · exact call.2.2 h
  have eY := exact' X (.inl ⟨i, a'', call, V⟩)
  have h1 := V.own.1
  rw [yi, eY] at h1
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  have ea : a = a'' := rk_close ha V.mem (abs_lt.2 (by unfold row at h2 h3; constructor <;> linarith))
  subst ea
  by_cases s0 : σ = 0
  · refine call.2.2 (Prod.ext z1 ?_)
    rw [z2, s0, ← eY, yi]; ring
  · obtain ⟨β', p, hp, hne⟩ := hs s0
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hne (hl.trans eY)
    · exact hne eY

/-- **`Flat` with a foreign colour is over in time**, at the first last step after a rest, both leaders home, the target of `l'` strictly inside; every even `n ≥ 8`, any number of colours. -/
theorem over_of_flat_foreign (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (sink' : (tgt r α c t l').2 ≤ (plc r α c t l').2)
    (F : Flat r α c b' l' a t) (h : Foreign r α c X t) : ∃ v ≤ T, Over r α c v := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have n6 : 6 ≤ w.1.n := by omega
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  obtain ⟨s₀, P⟩ := Past.of O hH hN K st first E1
  obtain ⟨i, a', call, V, ne, far'⟩ := h
  have hi := call.1
  have R : Reads r α c t X := .inl ⟨i, a', call, V⟩
  have near : ∀ j, j ≠ i → Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4 := fun j ji hj => (V.others j ji hj.foll).1
  have tm₀ := P.team D le_rfl P.le
  have tmt := P.team D P.le le_rfl
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (plc r α c t l').2 := ⟨_, rfl⟩
  -- a follower of the half of `l'` beside `i`; `i` is in the other half
  obtain ⟨k₀, hk₀, ki⟩ := Finset.exists_mem_ne (lt_of_lt_of_le (by norm_num) (SevenLateSignals.half_three tmt D.even n8 (D.lead' t).1)) i
  obtain ⟨ck, ky, -⟩ := F k₀ hk₀
  have i₀ : Inner w.1.n (plc r α c t k₀).1 := inner_of tmt (mem_half.1 hk₀).1
  have ho : Own b (plc r α c t i).1 := by
    refine (SevenLastHomeFew.own_or (SevenLastHomeWide.bases D.even (D.lead t).1 (D.lead' t).1 D.ne) (plc r α c t i).1).resolve_right fun h => ?_
    obtain ⟨c1, y1, -⟩ := F i (mem_half.2 ⟨hi.foll, h⟩)
    have h1 := near k₀ ki i₀
    unfold gap rowOf at h1 far'
    rw [ky, ck] at h1
    rw [y1, c1] at far'
    linarith
  rw [← hY] at ky
  have hma : a ∈ palette w.1.col := by rw [← ck]; exact mem_palette _ _
  have ra : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos hma
  have kX := near k₀ ki i₀
  unfold gap rowOf row at kX
  rw [ky, ck] at kX
  obtain ⟨kX1, kX2⟩ := abs_le.1 kX
  -- the last look of `l'`
  obtain ⟨u, u1, u2, -, S⟩ := P.look D n6 home' inw
  rw [← hY] at S
  have tmu := P.team D u1 u2.le
  have upper : ∀ {j}, Inner w.1.n (plc r α c t j).1 → (plc r α c u j).2 ≤ Y := fun {j} hj => by
    rcases (S.foll j (D.inner u hj).foll).2 with ⟨-, h | h⟩ | ⟨-, -, h, -⟩
    · exact h.le
    · rw [h]; linarith [rowOf_le w.1.col Y j]
    · exact h
  have upt : ∀ {j}, Inner w.1.n (plc r α c t j).1 → (plc r α c t j).2 ≤ Y := fun {j} hj =>
    (SevenLastOutsideOld.sinks D P.loose (D.inner 0 hj) u t u1 u2.le le_rfl).trans (upper hj)
  -- the half of `l` in numbers
  obtain ⟨hB0, hR⟩ := O.symm.rels hH.symm
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have W := SevenLastHomeInside.raw_of (N := N) O.symm n6 hB0 hR (by linarith) (epochs_fewer E1 (by unfold SevenLooseReturn.outEpochs; omega)) P.symm.le P.symm.rest P.symm.loose P.symm.inn P.symm.first
  obtain ⟨ν, _, Vν, q₀, hq₀⟩ := SevenLooseHalves.nearest_ex tm₀ (D.cells s₀) n6 D.even (D.lead s₀).1
  have G := W.flow Vν.mem Vν.min hq₀
  have mem : ∀ {g} v, g ∈ halfOf (plc r α c s₀) b → Inner w.1.n (plc r α c v g).1 ∧ Own b (plc r α c v g).1 := fun {g} v hg => by
    have h1 := inner_of tm₀ (mem_half.1 hg).1
    exact ⟨D.inner v h1, by rw [D.column v h1]; exact (mem_half.1 hg).2⟩
  have hi₀ : i ∈ halfOf (plc r α c s₀) b := (SevenSeenService.same_half tm₀ tmt).2 ⟨hi.foll, ho⟩
  have rowY : ∀ g, rowOf w.1.col Y g = Y - below w.1.col g := fun g => by unfold rowOf row below; ring
  have r1 : ∀ g, 3 / 2 ≤ below w.1.col g := fun g => by linarith [rowOf_le w.1.col Y g, rowY g]
  have fl : ∀ g ∈ halfOf (plc r α c s₀) b, g ≠ i → Y + 1 - below w.1.col g ≤ (plc r α c t g).2 := fun g hg gi => by
    have h1 := (abs_le.1 (near g gi (mem t hg).1)).1
    unfold gap rowOf row at h1
    unfold below
    linarith
  have base : (plc r α c u l).2 ≤ Y := by
    obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := S.lead b l (D.lead u)
    have := (tmu.way_facts (col := w.1.col) (Ξ := Y) (D.lead u).1 hf ho s0 s1).2.2.1
    rwa [← ex] at this
  have called : ∀ g ∈ halfOf (plc r α c s₀) b, (plc r α c u g).2 = Y ∨ (plc r α c u g).2 = Y - below w.1.col g ∨ plc r α c u l = signalFor w.1.col (plc r α c u) b Y g := fun g hg => by
    obtain ⟨m1, m2⟩ := mem u hg
    rcases (S.foll g m1.foll).2 with ⟨-, h | h⟩ | ⟨-, -, h0, β, p, hp, hO, h, -⟩
    · exact .inl h
    · exact .inr (.inl (h.trans (rowY g)))
    · obtain rfl : β = b := own_unique hp.1 (D.lead u).1 (tmu.onCol m1.foll) hO m2
      obtain rfl := SevenSpan.lead_one D.n5 (D.cells u) hp (D.lead u)
      exact .inr (.inr h)
  have spot : ∀ g ∈ halfOf (plc r α c s₀) b, (plc r α c u g).2 = Y ∨ (plc r α c u g).2 = Y - below w.1.col g ∨ (plc r α c u l).2 < Y := fun g hg => by
    refine (called g hg).imp id fun h => h.imp id fun h => ?_
    obtain ⟨m1, m2⟩ := mem u hg
    obtain ⟨σ, A, E, -, -, hE', -, -, F'⟩ := sig_form (D.lead u).1 (tmu.onCol m1.foll) m2 m1.foll (rk_pos (mem_palette w.1.col g)) (rk_le (palette w.1.col) (w.1.col g))
    have h2 : (plc r α c u l).2 = Y - E := by unfold signalFor at h; rw [F' Y] at h; exact congrArg Prod.snd h
    linarith
  have hup : ∀ g ∈ halfOf (plc r α c s₀) b, (plc r α c u g).2 ≤ Y := fun g hg => upper (mem t hg).1
  have flu : ∀ g ∈ halfOf (plc r α c s₀) b, g ≠ i → Y + 1 - below w.1.col g ≤ (plc r α c u g).2 := fun g hg gi => (fl g hg gi).trans (G.anti hg u1 u2.le le_rfl)
  -- two followers of the half of `l` beside `i`, one of them at `Y`
  obtain ⟨j, hj, h, hh, jh⟩ := Finset.one_lt_card.1 (by
    have h3 := SevenLateSignals.half_three tm₀ D.even n8 (D.lead s₀).1
    have := Finset.pred_card_le_card_erase (s := halfOf (plc r α c s₀) b) (a := i)
    omega : 1 < ((halfOf (plc r α c s₀) b).erase i).card)
  obtain ⟨ji, hj⟩ := Finset.mem_erase.1 hj
  obtain ⟨hi', hh⟩ := Finset.mem_erase.1 hh
  have base' : (tgt r α c u l).2 ≤ Y := aim_base G u1 u2.le hj hh jh base (flu j hj ji) (flu h hh hi') (hup j hj) (hup h hh)
  have vt : (plc r α c t l).2 ≤ Y ∧ (tgt r α c t l).2 ≤ Y := under G u1 hj (fl j hj ji) (hup j hj) base base' u2.le le_rfl
  obtain ⟨f, q, hf, hq, fi, qi, fq, yf⟩ : ∃ f q, f ∈ halfOf (plc r α c s₀) b ∧ q ∈ halfOf (plc r α c s₀) b ∧ f ≠ i ∧ q ≠ i ∧ f ≠ q ∧ (plc r α c t f).2 = Y := by
    by_cases yj : (plc r α c t j).2 = Y
    · exact ⟨j, h, hj, hh, ji, hi', jh, yj⟩
    by_cases yh : (plc r α c t h).2 = Y
    · exact ⟨h, j, hh, hj, hi', ji, jh.symm, yh⟩
    exfalso
    have top : (plc r α c u j).2 = Y ∨ (plc r α c u h).2 = Y := by
      obtain ⟨f₀, hf₀⟩ := SevenLastHomeInRest.signal_once (col := w.1.col) tmu (D.lead u).1 (plc r α c u l) Y
      rcases called j hj with h1 | h1 | h1
      · exact .inl h1
      · linarith [flu j hj ji]
      rcases called h hh with h2 | h2 | h2
      · exact .inr h2
      · linarith [flu h hh hi']
      exact absurd ((hf₀ j (mem u hj).1.foll (mem u hj).2 h1).trans (hf₀ h (mem u hh).1.foll (mem u hh).2 h2).symm) jh
    have m1 : (plc r α c t l).2 < (plc r α c t j).2 + below w.1.col j - 1 / 3 := by linarith [fl j hj ji]
    have m2 : (plc r α c t l).2 < (plc r α c t h).2 + below w.1.col h - 1 / 3 := by linarith [fl h hh hi']
    exact pair_sunk G hj hh jh u1 u2.le le_rfl top (lt_of_le_of_ne (upt (mem t hj).1) yj) (lt_of_le_of_ne (upt (mem t hh).1) yh) m1 m2
  have cf : w.1.col f = a := by
    have h1 := near f fi (mem t hf).1
    unfold gap rowOf row at h1
    rw [yf] at h1
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    exact rk_close (mem_palette w.1.col f) hma (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hue : ∃ h, SevenLastHomeWide.Mem (plc r α c t) b h ∧ w.1.col h = a := ⟨f, ⟨(mem t hf).1, (mem t hf).2⟩, cf⟩
  have exact' : ∀ X, Reads r α c t X → (plc r α c t l').2 = row X (rk (palette w.1.col) a) := fun X R => flat_exact D n8 home home' F hue (fun g hg => by rw [← hY]; exact upt hg) R
  have eY : Y = row X (rk (palette w.1.col) a) := hY.trans (exact' X R)
  obtain ⟨o1, o2⟩ := abs_le.1 V.own.1
  have e0 := (D.look call.2.1).1
  -- `l` is below `Y`, place and target
  have low : (plc r α c t l).2 < Y ∧ (tgt r α c t l).2 < Y := by
    by_cases yi : (plc r α c t i).2 = Y
    · have fl' : ∀ g ∈ halfOf (plc r α c s₀) b, Y + 1 - below w.1.col g ≤ (plc r α c t g).2 := fun g hg => by
        by_cases gi : g = i
        · rw [gi, yi]; linarith [r1 i]
        · exact fl g hg gi
      have h1 : (plc r α c t l).2 < Y := lt_of_le_of_ne vt.1 fun h => no_call D home home' (h.trans hY) (yi.trans hY) hma exact' call
      have h2 : (tgt r α c t l).2 ≤ (plc r α c t l).2 := SevenLastHomeInFew.aim_under G fl' P.le le_rfl vt.1
      exact ⟨h1, h2.trans_lt h1⟩
    · refine sunk_low G u1 u2.le hi₀ hf hq fi qi fq yf fl hup base spot yi (fun h => ?_) (congrArg Prod.snd e0)
      have h : (plc r α c t i).2 = Y - below w.1.col i := h
      rw [h, eY] at o1 o2
      unfold row below at o1 o2
      have h1 : (rk (palette w.1.col) a : ℝ) + rk (palette w.1.col) (w.1.col i) < rk (palette w.1.col) a' := by linarith
      have h2 : (rk (palette w.1.col) a' : ℝ) < rk (palette w.1.col) a + rk (palette w.1.col) (w.1.col i) + 1 := by linarith
      have h1 : rk (palette w.1.col) a + rk (palette w.1.col) (w.1.col i) < rk (palette w.1.col) a' := by exact_mod_cast h1
      have h2 : rk (palette w.1.col) a' < rk (palette w.1.col) a + rk (palette w.1.col) (w.1.col i) + 1 := by exact_mod_cast h2
      omega
  have aim : 0 ≤ offs b (tgt r α c t l).1 := not_lt.1 fun h => by
    have := P.level D n6 home home' h inw
    rw [← hY] at this
    exact low.1.ne this
  obtain ⟨g, g', gg, ⟨hg, hg'⟩, ⟨g0, g0'⟩, cg, cg'⟩ := SevenLastHomeInFlat.flat_pair D n8 home home' R F hue
  have yg : ∀ k, OnRow r α c b b' l l' X t k → w.1.col k = a → (plc r α c t k).2 = Y := fun k hk ck => by
    have h1 := hk.2
    unfold gap rowOf at h1
    rw [ck] at h1
    linarith
  have band : SevenLastHomeInRest.Band w.1.col X 0 a' (plc r α c t i).2 := ⟨by linarith, o2⟩
  have Yle : Y ≤ X - 5 / 6 := by rw [eY]; unfold row; linarith
  refine hO (SevenLastHomeInFew.over_of_sinks (g := g) (g' := g') (i := i) (X := X) D hF hH hN hJ ⟨gg, ?_, ⟨hi, ho⟩, .inr (.inr ⟨a', V.mem, ne, band, by rw [e0]; exact band⟩),
    ⟨⟨by rw [home, offs_base D.b0], aim⟩, fun k hk => ?_⟩, ⟨by rw [← hY]; exact Yle, sink'.trans (by rw [← hY]; exact Yle)⟩⟩
    (epochs_fewer hE (by unfold crestEpochs SevenLastHomeInLess.flatEpochs SevenLastHomeInLess.fallEpochs; omega)))
  · rintro k (rfl | rfl)
    exacts [⟨hg.1, hg.2, g0⟩, ⟨hg'.1, hg'.2, g0'⟩]
  · have h : (plc r α c t k).2 = Y := by
      rcases hk with rfl | rfl
      exacts [yg _ hg cg, yg _ hg' cg']
    rw [h]; exact low

/-! ## 3. The smaller residual -/

/-- **What is left with the target of `l'` strictly inside**: a foreign colour is read with `Kept`, and it is read in the half of `l'`, or `n = 8` with `Crest`; or none is read, `n = 8`, and the state is `Perch`, as in `InPerch`. -/
structure InKept (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InPerch r α c b b' l l' X t
  why : (Foreign r α c X t ∧ Kept r α c b b' l l' X t ∧ ((w.1.n = 8 ∧ Crest r α c b' l' X t) ∨ ForeignIn r α c b' X t)) ∨ (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ ∃ j, SevenLastHomeInTop.Perch r α c b b' l l' j X t)

/-- `InPerch` at the first last step: over in time or `InKept`. -/
theorem over_or_inKept (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : InPerch r α c b b' l l' X t) : (∃ v ≤ T, Over r α c v) ∨ InKept r α c b b' l l' X t := by
  have k := h.old.old.old.old.old.old.old.old
  rcases h.why with ⟨hf, hk, h1⟩ | h1
  · by_cases hin : ForeignIn r α c b' X t
    · exact .inr ⟨h, .inl ⟨hf, hk, .inr hin⟩⟩
    by_cases hfl : ∃ a, Flat r α c b' l' a t
    · obtain ⟨a, F⟩ := hfl
      exact .inl (over_of_flat_foreign D n8 hF hH hN hJ K st first hE home home' k.inw k.down.le F hf)
    · exact .inr ⟨h, .inl ⟨hf, hk, .inl ⟨h1.resolve_right (not_or.2 ⟨hfl, hin⟩), (h.old.old.old.old.old.old.shape.resolve_right hin).resolve_right hfl⟩⟩⟩
  · exact .inr ⟨h, .inr h1⟩

/-- **The residual of this file**, for the leader `l'` whose target is off its base column. -/
def HomeKept (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InKept r α c b b' l l' X t)

/-- It is part of `HomePerch`. -/
theorem HomeKept.perch (h : HomeKept r α c b b' l l' t) : HomePerch r α c b b' l l' t := by
  obtain ⟨X, R, h | h⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr h.old⟩]

/-- **Case B with both leaders home, the residual with `InKept` for `InPerch`.** -/
theorem over_or_homeKept (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomeKept r α c b b' l l' t ∨ HomeKept r α c b' b l' l t := by
  rcases SevenLastHomeInTop.over_or_homePerch D n8 hF hH hN hJ K st first St home home' off hE with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, .inl h⟩)
  · exact (over_or_inKept D n8 hF hH hN hJ K st first hE home home' h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact .inr (.inr ⟨X, R, .inl h⟩)
  · exact (over_or_inKept D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first hE home' home h).imp id fun h => .inr ⟨X, R, .inr h⟩

end time

end SevenLastHomeInKept

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
