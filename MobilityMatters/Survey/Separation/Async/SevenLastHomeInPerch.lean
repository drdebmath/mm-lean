module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInTop
public import MobilityMatters.Survey.Separation.Async.SevenLastManyHuesSmall

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: the state `Perch` needs three colours

Hub task 7856, after 7849 (`SevenLastHomeInTop.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: `Perch` is impossible with two colours, and a smaller residual `InPerchMany` replaces `InPerch`.

**The state.**  At the first last step `t` after a rest both leaders are exactly on their base columns, the target of `l'` is strictly inside, and no foreign colour is read.  `Perch` (`SevenLastHomeInTop.Perch`): `l'` is at the height `X` that is read; one follower `j` of its half, the farthest
one, is above its row under `X` by at most `1/4`; the others are on their rows or, at most one, just below; the half of `l` is on its rows and has no follower of the colour of `j`.  By `SevenLastHomeInTop.perch_of_crest` it was the only state left here, for `n = 8`.

## Results

The colours are ordered; the *last colour* is the greatest one of the team.  In `Perch` at such a step, for any number of colours:

1. **No follower of the half of `l'` has the last colour** (`Early.half'`).
2. **Some follower of the half of `l` has not the last colour** (`Early.half`).
3. **So the team has three colours or more** (`three_colours`): `j` and the follower of item 2 have different colours, and neither is the last one.
4. **With two colours `Perch` does not occur in a run that is not over in time** (`no_perch_two`; hypotheses Open and Exit).  So for two colours: over in time, or no `Perch`.

**Together** (`over_or_inPerchMany`, `over_or_homePerchMany`), even `n ≥ 8`: over in time, or `InPerchMany` in place of `InPerch`.  With two colours only a foreign colour or the target of `l'` outside is left (`HomePerchMany.two`).

## Why

* **Item 1, a follower `g` beside `j`** (`no_last_rank`).  At the last call of `j`, under a reading above `X`, `g` was on its row, and it is on its row under `X` later.  From this call on no nearer follower is called (`SevenLastManyHuesSmall.no_nearer`), so `g` had been called before, to a target under its row.  A call
  sends a follower down by at most `M + 1/2`, with `M` the number of colours, and this is just the depth of the row of the last colour; and the reading at the call of `g` was not lower than the later one at the call of `j`.  So the target of `g` would not be low enough.
* **Item 1, `j` itself** (`seen_lead`).  Some colour of the team is later than the one of `j` (in the proof it is the colour that the view at `t` shows for `l'`; the statement does not say so), or another follower of the half of `l'` has the colour of `j`.  If `j` had the last colour, the first is impossible, and the second is the case before.
* **Item 2** (`seen_at_call`, `no_step`).  At its last call `j` sees the half of `l` between `X₁` and its rows under `X₁`, and of two of its followers one is at an end; `X₁ - X` is less than `M + 1/2`.  At `t` this half is on its rows under `X`.  If all its followers had the last colour, the first call to a target under
  the rows of `X₁` would be one of the nearest follower, with the two others at rest at the reading of this call, never called before.  The next call of one of these needs the nearest one on its row, and has the same reading; so there is no moment at which the half is as `j` saw it.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Bounds'* are `hH : Low` (at the start no leader is more than `H` over a robot) and `hN` (a lower
bound for `N`); *Bounds* are also `hF : IsFrame` and `hJ` (a lower bound for `J`).  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`,
*Own* is `own` (not `Foreign`).  *Inside* is `inw` (the target of `l'` is strictly inside).  *Exit* is `hE` with `SevenLooseReturn.outEpochs N` epochs from `t` to `T`, *Long* with `crestEpochs`.  *Past* is `P : Past` (`s₀ ≤ t`, all rest at `s₀`; from `s₀` to `t` `Loose` and no leader outside; no last
step before `t`).  *Flow* is `F : SevenLastHomeInside.Flow` (one half in numbers from `s₀` to `t`).  *State* is `h : Perch`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homePerchMany`** | Duo, `8 ≤ n`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Long | PROVED: over in time, or `HomePerchMany` for one of the two leaders |
| **`over_or_inPerchMany`** | Duo, `8 ≤ n`, `hF`, Bounds', Rooted, Exit, Home, Read, `h : InPerch` | PROVED: over in time, or `InPerchMany` |
| **`no_perch_two`** (item 1 of the task, for two colours) | Open, `8 ≤ n`, Bounds', Rooted, Exit, Home, Read, Own, Inside, `two` (exactly two colours) | PROVED: `Perch` holds for no `j` |
| **`early_of_perch`** | Open, `8 ≤ n`, Bounds', Rooted, Exit, Home, Read, Own, Inside, State | PROVED: `Early` |
| `three_colours` | State, `E : Early` | PROVED, one state: three colours or more |
| `HomePerchMany.two` | `h : HomePerchMany`, `two` | PROVED: `OutRest`, or a foreign colour with `InPerch` |
| `HomePerchMany.perch` | `h : HomePerchMany` | PROVED: `HomePerch` holds |
| **`seen_lead`** | Duo, `tm` (a team on its columns at `t`), `8 ≤ n`, Home, Read, Own, Inside, State | PROVED: some colour of the team is later than the one of `j`, or another follower of the half of `l'` has the colour of `j` |
| **`perch_ranks`** | Past, Open, `8 ≤ n`, Bounds', Exit, `home'` (`l'` home), Inside, State | PROVED: item 1 for the followers beside `j`, and item 2 |
| `perch_past` | Past, Open, `8 ≤ n`, `home'`, Inside, `F` (Flow for the half of `l'`), State | PROVED: at the last look of `l'` before `t` it is at `X`, `j` is at `X` with a lower target, which it keeps up to `t`, and the others are on their rows |
| `seen_at_call` | `tm`, `ho` (a team of even size on its columns), `hl'`, `hb`, `ne` (`l'` leads at `b'`; `b` is the other base), `mj`, `mν`, `nj`, `cl` (`ν`, nearer than `j`, in the half of `b'`), `yν` (`ν` on its row under `X₁`), `k1`, `k2`, `hs` (`l'` on the signal point of `j` for the rank `k` under `X₁`), `hκ`, `hK` (the view shows the followers beside `j` with their colours, and only colours of the team), `hI` (it is a service or a final phase) | PROVED, one view: the half of `b` is not under its rows for `X₁`, and of two of its followers one is at `X₁` or on its row |
| **`no_last_rank`** | Flow; `j`, `f`, `g` in the half, `j` and `f` are not the nearest one, `f ≠ j`, `g ≠ j`; `s₀ ≤ u ≤ t`; `yu`, `pend` (`j` at the height of the leader at `u`, with a lower target); `rows` (all others on their rows) | PROVED: numbers, `g` has not the last rank |
| **`no_step`** | Flow; `f ≠ h` in the half, both not the nearest one; `last` (all have the rank `M`), `eR` (`R = M + 1/2`); `s₀ ≤ x ≤ t`; `X - R < Y < X`; `low`, `at_x` (at `x` none is under its row for `X`, and `f` or `h` is at `X` or on its row); `fin` (at `t` all are on their rows under `Y`) | PROVED: numbers, impossible |
| `look_le` | Flow; `f` in the half at `Z` at `w`; `0 ≤ γ ≤ 1`; `m` (a move of the leader decided at `w`); `le` (its height at the part `γ` of the way is at most `Z`) | PROVED: numbers, its target is at most `Z` |
| `Early`, `InPerchMany`, `HomePerchMany` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**By hand only, not in Lean**: with three colours or more `Perch` seems to be reached from rest for `n = 8`.  In the half of `l'` the two followers beside `j` have the first colour and are called for a wrong rank, in a dive and in a level way outwards, and then `j`, of the second colour, is called truly.  The half of `l`
does the same with two wrong calls, and its third follower is stopped at the height `X` and called again under `X`.  `l` has the colour of `j`, and `l'` a later one.  This was not checked in every detail, and it was not simulated; it is only the reason why no proof was tried that `Perch` is impossible for three colours.

**Not covered here.**

* **`Perch` with three colours or more, `n = 8`, no foreign colour** (`InPerchMany`): not shown to occur, no run is given, and not shown to end or to be impossible.
* **A foreign colour is read** (`Foreign`, with `Kept`, and `n = 8`, or `Flat`, or this colour read in the half of `l'`, `ForeignIn`), with two colours too: not treated, kept as it is in `InPerch`.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomePerchMany` as it is.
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

namespace SevenLastHomeInPerch

/-! ## 1. One half in numbers -/

section numbers

open SevenLastHomeInside (Cal Flow Move)
open SevenLastManyHuesSmall (no_nearer)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f g h j : Fin N} {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t : ℕ}

/-- **No follower beside `j` has the last rank `M`**, if `j`, not the nearest one, is pending at the height of the leader at `u` while all others of the half are on their rows under it; `f` is a third follower.  A follower of the last rank is sent at most to its row, and
the reading at its last call was not lower than the one at the last call of `j`, under which it was on its row; so it would not sink after this call. -/
theorem no_last_rank (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) (jν : j ≠ ν) (hf : f ∈ H) (fν : f ≠ ν) (fj : f ≠ j) (hg : g ∈ H) (gj : g ≠ j) {u : ℕ} (h0 : s₀ ≤ u) (h1 : u ≤ t)
    (yu : y u j = v u) (pend : z u j < y u j) (rows : ∀ q ∈ H, q ≠ j → y u q = v u - ρ q) : rnk g < M := by
  by_contra hM
  have eM : rnk g = M := le_antisymm (F.sg.rkM g hg) (not_lt.1 hM)
  have rg : ρ g = M + 1 / 2 := by rw [F.sg.row g hg, eM]
  obtain ⟨x, x1, x2, cj, -⟩ := F.last hj h0 h1 pend
  obtain ⟨X, k, k1, k2, e1, e2, oth, near, le, -⟩ := id cj
  have nd : ∀ w, s₀ ≤ w → w ≤ u → ¬ SevenLastHomeInside.Down y v v' j w := fun w a b h => by linarith [(F.down_on hj a b h h1).1]
  have low : ∀ g ∈ H, κ g < κ j → SevenLastHomeInside.Down y v v' g x := fun g hg h => (F.at_call hj jν x1 (by omega) k1 k2 e1 e2 near).2.2 g hg (near g hg h)
  have hX := F.sunk hj h1 nd yu x1 x2 k1 k2 e1 e2 le low
  rw [yu] at hX
  have yν := near ν F.mem (F.min j hj jν)
  -- each other follower was pending at the last call of `j`
  have key : ∀ q ∈ H, q ≠ j → ∃ m, s₀ ≤ m ∧ m < x ∧ Cal H ρ κ M C S q (y m) (P m) (v m) (z u q) := fun q hq qj => by
    have qκ := SevenLastHomeInTop.farthest F hj jν hq qj h0 h1 yu pend rows
    have yq := near q hq qκ
    have nocall : ∀ w, x ≤ w → w < u → ¬ Cal H ρ κ M C S q (y w) (P w) (v w) (z (w + 1) q) := fun w a b => no_nearer F hj hq qκ x1 cj a (by omega)
    have pq : z x q < y x q := by
      refine lt_of_le_of_ne (F.sink x x1 (by omega) q hq) fun h => ?_
      have := (F.still hq x1 x2.le h h1 fun x' a b => (F.foll x' (by omega) (by omega) q hq).resolve_right (nocall x' a b)).1
      linarith [rows q hq qj]
    obtain ⟨m, m1, m2, hc, -⟩ := F.last hq x1 (by omega) pq
    rw [← F.same hq x1 x2.le h1 nocall] at hc
    exact ⟨m, m1, m2, hc⟩
  obtain ⟨m, m1, m2, cg⟩ := key g hg gj
  obtain ⟨X', k', c1, c2, -, -, oth', near', -, c8⟩ := id cg
  have h2 : (k' : ℝ) ≤ M := by exact_mod_cast c2
  have h3 := F.sink u h0 h1 g hg
  rw [rows g hg gj] at h3
  have hX' : X' < X := by linarith
  by_cases gν : g = ν
  · subst gν
    obtain ⟨m', m1', m2', cf⟩ := key f hf fj
    obtain ⟨X₂, k₂, a1, a2, a3, a4, a5, a6, -, -⟩ := id cf
    rcases Nat.lt_or_ge m' m with h4 | h4
    · exact no_nearer F hf hg (F.min f hf fν) m1' cf h4.le (by omega) cg
    · have h5 := F.anti hg m1' m2'.le (by omega)
      have h6 := (F.call_at hj hf fν fj m1' (by omega) (nd m' m1' (by omega)) a1 a2 a3 a4 a5 a6).1
      have h7 := F.anti hj m1 h4 (by omega)
      have h8 := a6 g hg (F.min f hf fν)
      have h9 := (F.sg.nums hj).2.2.2
      rcases oth' j hj (Ne.symm gj) with h | h <;> linarith
  · have h5 := F.anti F.mem m1 m2.le (by omega)
    have h6 := near' ν F.mem (F.min g hg gν)
    linarith

/-- A look of the leader while a follower `f` is at `Z`, seen later at a height at most `Z` on the way: its target is at most `Z`. -/
theorem look_le (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hf : f ∈ H) {w : ℕ} {p₁ v₁ γ Z : ℝ} (yf : y w f = Z) (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (m : Move H I A d ρ κ (y w) (P w) (v w) p₁ v₁)
    (le : v w + γ * (v₁ - v w) ≤ Z) : v₁ ≤ Z := by
  rcases m with ⟨-, e⟩ | ⟨X, g, hg, s, s', a0, a1, b0, b1, ⟨-, a2⟩, ⟨-, b2⟩, all, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
  · rw [e, sub_self, mul_zero, add_zero] at le; rw [e]; exact le
  · have n1 := (F.ray_near hg (X := X) a0 a1).2
    have n2 := F.ray_near hg (X := X) b0 b1
    rw [← a2] at n1
    rw [← b2] at n2
    have h1 := SevenLooseHalves.le_mix' g0 g1 n1 n2.2
    have h2 := (F.sg.nums hf).2.2.2
    rcases all f hf with h | h
    · linarith [n2.1]
    · linarith
  · rw [e, sub_self, mul_zero, add_zero] at le; rw [e]; exact le
  · exact (SevenLastHomeInside.Flow.way_le g1 e).trans le

/-- **A half in which all followers have the last rank does not go from one reading to a slightly lower one.**  At `x` its followers are between `X` and their rows under `X`, and `f` or `h`, two followers beside the nearest one, is at `X` or on its row; at `t` all are on their
rows under `Y`, with `X - R < Y < X`.  This is impossible. -/
theorem no_step (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hf : f ∈ H) (fν : f ≠ ν) (hh : h ∈ H) (hν : h ≠ ν) (fh : f ≠ h) (last : ∀ g ∈ H, rnk g = M) {R X Y : ℝ} (eR : R = M + 1 / 2) {x : ℕ}
    (x0 : s₀ ≤ x) (x1 : x ≤ t) (YX : Y < X) (XY : X - R < Y) (low : ∀ g ∈ H, X - R ≤ y x g) (at_x : (y x f = X ∨ y x f = X - R) ∨ (y x h = X ∨ y x h = X - R)) (fin : ∀ g ∈ H, y t g = Y - R) : False := by
  have row : ∀ g ∈ H, ρ g = R := fun g hg => by rw [F.sg.row g hg, last g hg, eR]
  have R2 : 3 / 2 ≤ R := by rw [← row ν F.mem]; exact (F.sg.nums F.mem).2.2.2
  have st := x0.trans x1
  -- the first call with a target under the rows of `X`
  have drop : ∃ w, s₀ ≤ w ∧ w < t ∧ (∀ g ∈ H, X - R ≤ z w g) ∧ ∃ c ∈ H, z (w + 1) c < X - R := by
    by_contra no
    push Not at no
    have key : ∀ w, s₀ ≤ w → w ≤ t → ∀ g ∈ H, X - R ≤ z w g := by
      intro w hw
      induction w, hw using Nat.le_induction with
      | base => exact fun _ g hg => by rw [F.root.2 g hg]; exact (low g hg).trans (F.anti hg le_rfl x0 x1)
      | succ w hw ih => exact fun h1 => no w hw h1 (ih (by omega))
    have h1 := key t st le_rfl ν F.mem
    have h2 := F.sink t st le_rfl ν F.mem
    linarith [fin ν F.mem]
  obtain ⟨w, w0, w1, hz, c, hc, zc⟩ := drop
  have call := (F.foll w w0 w1 c hc).resolve_left fun e => by linarith [hz c hc]
  obtain ⟨Z, k, k1, k2, e1, e2, oth, near, -, tg⟩ := id call
  have kM : (k : ℝ) ≤ M := by exact_mod_cast k2
  have ZX : Z < X := by linarith
  have rest : ∀ q ∈ H, q ≠ c → y w q = Z := fun q hq qc => (oth q hq qc).resolve_right fun h => by
    rw [row q hq] at h; linarith [hz q hq, F.sink w w0 w1.le q hq]
  obtain rfl : c = ν := by
    by_contra h
    have h1 := near ν F.mem (F.min c hc h)
    rw [rest ν F.mem (Ne.symm h), row ν F.mem] at h1
    linarith
  -- the two others were not called before
  have before : ∀ q ∈ H, q ≠ c → ∀ m, s₀ ≤ m → m ≤ w → y m q = Z ∧ z m q = Z := fun q hq qc m m0 m1 => by
    have no : ∀ m, s₀ ≤ m → m < w → z (m + 1) q = z m q := fun m a b => (F.foll m a (by omega) q hq).resolve_right fun hC => no_nearer F hq hc (F.min q hq qc) a hC b.le w1.le call
    have h1 := F.still hq le_rfl w0 (F.root.2 q hq) w1.le fun m a b => no m a b
    have h2 := F.still hq le_rfl m0 (F.root.2 q hq) (by omega) fun m a b => no m a (by omega)
    rw [rest q hq qc] at h1
    rw [h1.1]; exact h2
  -- the first call of one of them after it
  have hex : ∃ p, w ≤ p ∧ p < t ∧ ∃ q, (q = f ∨ q = h) ∧ Cal H ρ κ M C S q (y p) (P p) (v p) (z (p + 1) q) := by
    by_contra no
    have h1 := F.still hf w0 w1.le (by rw [(before f hf fν w w0 le_rfl).1, (before f hf fν w w0 le_rfl).2]) le_rfl fun m a b => (F.foll m (by omega) b f hf).resolve_right fun hC => no ⟨m, a, b, f, .inl rfl, hC⟩
    rw [fin f hf, rest f hf fν] at h1
    linarith [h1.1, hz f hf, (before f hf fν w w0 le_rfl).2]
  obtain ⟨p0, p1, q, hq, cq⟩ := Nat.find_spec hex
  have first : ∀ m, w ≤ m → m < Nat.find hex → ∀ q, (q = f ∨ q = h) → ¬ Cal H ρ κ M C S q (y m) (P m) (v m) (z (m + 1) q) := fun m a b q hq hC => Nat.find_min hex b ⟨a, by omega, q, hq, hC⟩
  generalize Nat.find hex = p at p0 p1 cq first
  have memq : ∀ q, (q = f ∨ q = h) → q ∈ H ∧ q ≠ c := fun q hq => by
    rcases hq with rfl | rfl
    exacts [⟨hf, fν⟩, ⟨hh, hν⟩]
  have stay : ∀ q, (q = f ∨ q = h) → ∀ m, s₀ ≤ m → m ≤ p → y m q = Z := fun q hq m m0 m1 => by
    obtain ⟨a1, a2⟩ := memq q hq
    rcases le_total m w with h | h
    · exact (before q a1 a2 m m0 h).1
    · rw [(F.still a1 w0 h (by rw [(before q a1 a2 w w0 le_rfl).1, (before q a1 a2 w w0 le_rfl).2]) (by omega) fun m' a b => (F.foll m' (by omega) (by omega) q a1).resolve_right (first m' a (by omega) q hq)).1]
      exact (before q a1 a2 w w0 le_rfl).1
  -- up to it the leader is not above `Z`
  have sk := (F.sg.pos c hc k k1 k2).2.1
  have lead : ∀ m, w ≤ m → m ≤ p → v m ≤ Z ∧ v' m ≤ Z := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      have vw : v w ≤ Z := by linarith
      refine ⟨vw, ?_⟩
      rcases F.leg w0 w1.le with ⟨⟨-, a⟩, -⟩ | ⟨w₀, u1, u2, -, mv, way⟩
      · rw [a]; exact vw
      · obtain ⟨γ, g0, g1, -, a4, -⟩ := way w u2.le le_rfl
        exact look_le F hf (stay f (.inl rfl) w₀ u1 (by omega)) g0 g1 mv (by rw [← a4]; exact vw)
    | succ m hm ih =>
      intro h2
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases F.lead m (by omega) (by omega) with ⟨⟨-, a2⟩, β, b0, b1, -, a4⟩ | ⟨⟨-, a2⟩, -, mv⟩
      · refine ⟨?_, by rw [a2]; exact i2⟩
        have := SevenLooseHalves.le_mix' b0 b1 (neg_le_neg i1) (neg_le_neg i2)
        rw [a4]; linarith
      · refine ⟨by rw [a2]; exact i1, ?_⟩
        exact look_le F hf (stay f (.inl rfl) m (by omega) (by omega)) le_rfl zero_le_one mv (by rw [zero_mul, add_zero]; exact i1)
  -- the reading at this call is `Z`, so the nearest follower is on its row under `Z`
  obtain ⟨hqH, qc⟩ := memq q hq
  obtain ⟨q', hq', qq⟩ : ∃ q', (q' = f ∨ q' = h) ∧ q' ≠ q := by
    rcases hq with rfl | rfl
    exacts [⟨h, .inr rfl, fh.symm⟩, ⟨f, .inl rfl, fh⟩]
  obtain ⟨Z', k', c1, c2, -, c4, c5, c6, -, -⟩ := id cq
  have h3 := F.sg.third hqH c1 c2
  have h4 := (lead p p0 le_rfl).1
  have eZ : Z = Z' := by
    have := c5 q' (memq q' hq').1 qq
    rw [stay q' hq' p (by omega) le_rfl, row q' (memq q' hq').1] at this
    exact this.resolve_right fun h => by linarith
  have yc := c6 c hc (F.min q hqH qc)
  rw [← eZ, row c hc] at yc
  have hY := F.anti hc (by omega) p1.le le_rfl
  rw [fin c hc, yc] at hY
  rcases le_total x p with h5 | h5
  · rw [stay f (.inl rfl) x x0 h5, stay h (.inr rfl) x x0 h5] at at_x
    rcases at_x with (h | h) | (h | h) <;> linarith
  · have h6 := F.anti hc (by omega) h5 x1
    linarith [low c hc]

end numbers

/-! ## 2. The runs -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenSeenService (halfOf mem_half below far)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenLastHomeInside (ptC ptS)
open SevenLastHomeWide (Mem)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest Flat)
open SevenLastHomeInRest (ForeignIn Kept Past)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInTop (Perch InPerch HomePerch off_shown)
open SevenLastFalls (Views)
open SevenLastBadInside (Shown)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' j : Fin w.1.n} {s s₀ t T N J : ℕ} {H X : ℝ}

/-- **The view in which `j` is called**, at `x`, under the reading `X₁`; `j` is in the half of `b'`, and two others of this half, `ν` and `f`, are on their rows.  Each follower of the half of `b` is at `X₁` or on its row under `X₁`, or between them, and of two of them one is not
between them. -/
theorem seen_at_call {n m : ℕ} {x : Fin n → ℝ × ℝ} {col κ : Fin n → Fin m} {e : Fin n ≃ Fin n} {l' j ν : Fin n} {X₁ v Z : ℝ} {k : ℕ} (tm : Team x col e) (ho : ¬ Odd n) (hl' : Leads x b' l') (hb : Base n b) (ne : b ≠ b')
    (mj : j ∈ halfOf x b') (mν : ν ∈ halfOf x b') (nj : ν ≠ j) (cl : |(x ν).1 - b'| < |(x j).1 - b'|) (yν : (x ν).2 = rowOf col X₁ ν) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (hs : x l' = sig n (palette col).card b' X₁ (x j).1 k)
    (hκ : ∀ f, f ≠ j → Foll n (x f).1 → κ f = col f) (hK : ∀ f, κ f ∈ palette col) (hI : InService n (palette col) (Shown x κ v) Z ∨ InFinal n (palette col) (Shown x κ v) Z) :
    (∀ g ∈ halfOf x b, rowOf col X₁ g ≤ (x g).2) ∧
      ∀ g ∈ halfOf x b, ∀ g' ∈ halfOf x b, g ≠ g' → ((x g).2 = X₁ ∨ (x g).2 = rowOf col X₁ g) ∨ ((x g').2 = X₁ ∨ (x g').2 = rowOf col X₁ g') := by
  obtain ⟨fj, oj⟩ := mem_half.1 mj
  obtain ⟨fν, oν⟩ := mem_half.1 mν
  have b0' : b' ≠ 0 := SevenRowGroups.ne_zero tm.n5 ho hl'.1
  have off' : (x l').1 ≠ b' := by rw [hs]; exact SevenMixed.sig_off hl'.1 (tm.onCol fj) oj fj k1 k2
  obtain ⟨-, p2, p3, -⟩ := SevenRowGroups.sig_point (Ξ := X₁) tm.n5 ho hl'.1 (tm.onCol fj) oj fj k1 k2
  rw [← hs] at p2 p3
  have rν := SevenLastBadInside.rank_ge col ν
  have rge : ∀ g, rowOf col X₁ g ≤ X₁ := fun g => by have := SevenLastBadInside.rank_ge col g; unfold rowOf row; linarith
  have notj : ∀ g ∈ halfOf x b, g ≠ j := fun g hg h => by subst h; exact ne (own_unique hb hl'.1 (tm.onCol fj) (mem_half.1 hg).2 oj)
  -- the level of the view is `X₁`
  rcases hI with hI | hI
  · have eX : Z + v = X₁ := by
      have h1 : (x l').2 - v ≤ Z := SevenLastManyStates.reach_le tm ho hl'.1 hK (hI.2.2 b' hl'.1 _ (Shown.mem l') hl'.2)
      rcases SevenLastBadInside.svc_foll (hκ ν nj fν) fν hI with h | h | ⟨β, p, hp, op, h, -⟩
      · rw [yν] at h; unfold rowOf row at h; linarith
      · rw [yν] at h; unfold rowOf row at h; linarith
      · exfalso
        obtain rfl := own_unique hp.1 hl'.1 (tm.onCol fν) op oν
        obtain rfl := tm.lead_one hp hl'
        -- the leader would be on the signal points of two followers
        have G := SevenLastHomeInside.signs_of tm ho hp.1
        have q1 := rk_pos (mem_palette col ν)
        have q2 := rk_le (palette col) (col ν)
        have h1 := G.wide mν mj q1 q2 k1 k2 (G.far ν mν j mj cl _ k q1 q2 k1 k2)
        have h2 := congrArg Prod.fst (h.symm.trans hs)
        have h3 := congrArg (fun a : ℝ => -offs β a) h2
        exact h1.ne' h3
    have sv : ∀ g ∈ halfOf x b, (x g).2 = X₁ ∨ (x g).2 = rowOf col X₁ g ∨ ∃ β p, Leads x β p ∧ Own β (x g).1 ∧ x p = signalFor col x β X₁ g ∧ rowOf col X₁ g < (x g).2 ∧ (x g).2 < X₁ := fun g hg => by
      have := SevenLastBadInside.svc_foll (hκ g (notj g hg) (mem_half.1 hg).1) (mem_half.1 hg).1 hI
      rwa [eX] at this
    refine ⟨fun g hg => ?_, fun g hg g' hg' hne => ?_⟩
    · rcases sv g hg with h | h | ⟨-, -, -, -, -, h, -⟩
      · rw [h]; exact rge g
      · exact h.ge
      · exact h.le
    · rcases sv g hg with h | h | ⟨β, p, hp, op, h, -⟩
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      rcases sv g' hg' with h' | h' | ⟨β', p', hp', op', h', -⟩
      · exact .inr (.inl h')
      · exact .inr (.inr h')
      exfalso
      obtain ⟨fg, og⟩ := mem_half.1 hg
      obtain ⟨fg', og'⟩ := mem_half.1 hg'
      obtain rfl := own_unique hp.1 hb (tm.onCol fg) op og
      obtain rfl := own_unique hp'.1 hb (tm.onCol fg') op' og'
      obtain rfl := tm.lead_one hp hp'
      exact hne (tm.signal_inj (Ξ := X₁) hb fg og fg' og' zero_le_one le_rfl (by rw [onWay_one, ← h, h'])).2
  · have all : ∀ q ∈ Shown x κ v, Foll n q.1.1 → Right (palette col) Z q := by
      rcases hI.2 b' hl'.1 _ (Shown.mem l') hl'.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h off'
      · exact absurd (congrArg Prod.fst h) off'
      · exact absurd h off'
      · exact h
    have on : ∀ g, g ≠ j → Foll n (x g).1 → (x g).2 = rowOf col (Z + v) g := fun g gj fg => by
      have h : (x g).2 - v = Z - ((rk (palette col) (κ g) : ℝ) + 1 / 2) := all _ (Shown.mem g) fg
      rw [hκ g gj fg] at h
      unfold rowOf row; linarith
    have eX : Z + v = X₁ := by
      have h := on ν nj fν
      rw [yν] at h; unfold rowOf row at h; linarith
    rw [eX] at on
    exact ⟨fun g hg => (on g (notj g hg) (mem_half.1 hg).1).ge, fun g hg _ _ _ => .inl (.inr (on g (notj g hg) (mem_half.1 hg).1))⟩

/-- **The last look of `l'` before `Perch`**, at `u`: `j` is at the height `X` of `l'` with its old target, the others of its half are on their rows, and the target of `j` is still the one at `t`. -/
theorem perch_past (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) {ν : Fin w.1.n} {M : ℕ} {I : Finset (Fin w.1.n)} {A d : Fin w.1.n → ℝ} {rnk : Fin w.1.n → ℕ} {C S : Fin w.1.n → ℕ → ℝ}
    (F : SevenLastHomeInside.Flow (halfOf (plc r α c s₀) b') I A d (below w.1.col) (far (plc r α c s₀) b') rnk M C S ν (fun u g => (plc r α c u g).2) (fun u g => (tgt r α c u g).2) (fun u => -offs b' (plc r α c u l').1) (fun u => (plc r α c u l').2)
      (fun u => -offs b' (tgt r α c u l').1) (fun u => (tgt r α c u l').2) s₀ t) (h : Perch r α c b b' l l' j X t) :
    ∃ u, s₀ ≤ u ∧ u < t ∧ (plc r α c u l').2 = X ∧ (plc r α c u j).2 = X ∧ (tgt r α c u j).2 < X ∧ (tgt r α c t j).2 = (tgt r α c u j).2 ∧
      ∀ q ∈ halfOf (plc r α c s₀) b', q ≠ j → (plc r α c u q).2 = X - below w.1.col q := by
  have D := O.duo
  have n6 : 6 ≤ w.1.n := by omega
  have tm₀ := P.team D le_rfl P.le
  have tmt := P.team D P.le le_rfl
  have hh : ∀ {g}, g ∈ halfOf (plc r α c t) b' ↔ g ∈ halfOf (plc r α c s₀) b' := fun {g} => by rw [SevenSeenService.same_half tm₀ tmt, mem_half]
  obtain ⟨u, u1, u2, u3, Sv⟩ := P.look D n6 home' inw
  have tmu := P.team D u1 u2.le
  have hY := h.level
  rw [hY] at Sv
  have vu : (plc r α c u l').2 = X := by rw [u3 u le_rfl u2.le, hY]
  have P0 : ∀ x, u ≤ x → x ≤ t → -offs b' (plc r α c x l').1 = 0 := fun x h h' => by rw [u3 x h h', home', offs_base D.b0', neg_zero]
  have low : ∀ g ∈ halfOf (plc r α c s₀) b', 3 / 2 ≤ below w.1.col g := fun g hg => (F.sg.nums hg).2.2.2
  have at_u : ∀ g ∈ halfOf (plc r α c s₀) b', (plc r α c u g).2 = X ∨ (plc r α c u g).2 = X - below w.1.col g := fun g hg => by
    obtain ⟨m1, m2⟩ := (SevenSeenService.same_half tm₀ tmu).1 hg
    rcases (Sv.foll g m1).2 with ⟨-, h1⟩ | ⟨-, -, -, β, p, hp, ho, h1, -⟩
    · exact h1
    · exfalso
      obtain rfl : β = b' := own_unique hp.1 (D.lead' u).1 (tmu.onCol m1) ho m2
      obtain rfl := SevenSpan.lead_one D.n5 (D.cells u) hp (D.lead' u)
      exact SevenMixed.sig_off hp.1 (tmu.onCol m1) ho m1 (rk_pos (mem_palette w.1.col g)) (rk_le _ _) ((congrArg Prod.fst h1).symm.trans (by rw [u3 u le_rfl u2.le]; exact home'))
  have nocall : ∀ g ∈ halfOf (plc r α c s₀) b', ∀ x, u ≤ x → x < t → (tgt r α c (x + 1) g).2 = (tgt r α c x g).2 := fun g hg x h2 h3 =>
    (F.foll x (by omega) h3 g hg).resolve_right fun ⟨_, k, q1, q2, q3, _⟩ => by
      have h5 := (F.sg.pos g hg k q1 q2).1
      have h6 := P0 x h2 h3.le
      linarith
  have rest : ∀ g ∈ halfOf (plc r α c s₀) b', (tgt r α c u g).2 = (plc r α c u g).2 → (plc r α c t g).2 = (plc r α c u g).2 := fun g hg h =>
    (F.still hg u1 u2.le h le_rfl (nocall g hg)).1
  have fall : ∀ g ∈ halfOf (plc r α c s₀) b', (plc r α c t g).2 ≤ (plc r α c u g).2 := fun g hg => F.anti hg u1 u2.le le_rfl
  have sink : ∀ g ∈ halfOf (plc r α c s₀) b', (tgt r α c u g).2 ≤ (plc r α c u g).2 := fun g hg => F.sink u u1 u2.le g hg
  have hj := hh.1 h.mem
  have gp : ∀ (x : Fin w.1.n → ℝ × ℝ) g, gap w.1.col x X g = (x g).2 - (X - below w.1.col g) := fun x g => rfl
  obtain ⟨a1, a2, a3⟩ := h.up
  rw [gp] at a1 a2 a3
  rw [gp] at a2
  have yj : (plc r α c u j).2 = X := (at_u j hj).resolve_right fun h => by linarith [fall j hj]
  have pend : (tgt r α c u j).2 < X := by
    rw [← yj]
    refine lt_of_le_of_ne (sink j hj) fun h => ?_
    linarith [rest j hj h, low j hj]
  refine ⟨u, u1, u2, vu, yj, pend, F.same hj u1 u2.le le_rfl fun x h2 h3 ⟨_, k, q1, q2, q3, _⟩ => ?_, fun f hf fj => (at_u f hf).resolve_left fun hX => ?_⟩
  · have h5 := (F.sg.pos j hj k q1 q2).1
    have h6 := P0 x h2 h3.le
    linarith
  -- a second one at `X` would be pending too; the nearer of the two was on its row then
  have oth : (plc r α c t f).2 ≤ X - below w.1.col f := by
    rcases h.mates f (hh.2 hf) fj with h | ⟨⟨-, h⟩, -⟩ <;> rw [gp] at h <;> linarith
  have pf : (tgt r α c u f).2 < (plc r α c u f).2 := lt_of_le_of_ne (sink f hf) fun h' => by linarith [rest f hf h', low f hf]
  rcases lt_trichotomy (far (plc r α c s₀) b' f) (far (plc r α c s₀) b' j) with h2 | h2 | h2
  · have h3 : (plc r α c u f).2 < (plc r α c u l').2 := F.nearer hj u1 u2.le (by show (tgt r α c u j).2 < (plc r α c u j).2; rw [yj]; exact pend) hf h2
    linarith
  · exact fj (F.fan.key f hf j hj h2)
  · have h3 : (plc r α c u j).2 < (plc r α c u l').2 := F.nearer hf u1 u2.le pf hj h2
    linarith

/-- **The colours of `Perch`**, any number of colours, at the first last step after a rest: no other follower of the half of `l'` has the last colour, and some follower of the half of `l` has not the last colour. -/
theorem perch_ranks (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) :
    (∀ f ∈ halfOf (plc r α c t) b', f ≠ j → rk (palette w.1.col) (w.1.col f) < (palette w.1.col).card) ∧ ∃ k ∈ halfOf (plc r α c t) b, rk (palette w.1.col) (w.1.col k) < (palette w.1.col).card := by
  have D := O.duo
  have n6 : 6 ≤ w.1.n := by omega
  have hM : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have E1 := epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega : N + 2 + 1 ≤ SevenLooseReturn.outEpochs N)
  have tm₀ := P.team D le_rfl P.le
  have tmt := P.team D P.le le_rfl
  have flow : ∀ {b b' : ℝ} {l l' : Fin w.1.n}, Past r α c b b' l l' s₀ t → Opn r α c e b b' l l' T → Low r α c H l l' → _ := fun {b b' l l'} P O hH =>
    SevenLastHomeInside.raw_of (N := N) O n6 (O.rels hH).1 (O.rels hH).2 (by linarith) E1 P.le P.rest P.loose P.inn P.first
  have R := flow P O hH
  have R₂ := flow P.symm O.symm hH.symm
  have hh : ∀ {g β}, g ∈ halfOf (plc r α c t) β ↔ g ∈ halfOf (plc r α c s₀) β := fun {g β} => by rw [SevenSeenService.same_half tm₀ tmt, mem_half]
  obtain ⟨ν, a, V, q, hq⟩ := SevenLooseHalves.nearest_ex tm₀ (D.cells s₀) n6 D.even (D.lead' s₀).1
  have F := R.flow V.mem V.min hq
  obtain ⟨u, u1, u2, vu, yj, pend, zj, rows⟩ := perch_past P O n8 home' inw F h
  have hj := hh.1 h.mem
  have gp : ∀ (x : Fin w.1.n → ℝ × ℝ) g, gap w.1.col x X g = (x g).2 - (X - below w.1.col g) := fun x g => rfl
  obtain ⟨-, a2, a3⟩ := h.up
  rw [gp] at a2 a3
  rw [gp] at a2
  -- `j` is not the nearest one
  have jν : j ≠ ν := fun e => by
    have h1 : far (plc r α c s₀) b' ν < far (plc r α c s₀) b' q := V.min q hq.1 hq.2
    have h2 := h.last q (hh.2 hq.1) (fun h => hq.2 (h.trans e))
    unfold far at h1 h2
    rw [D.column s₀ (inner_of tmt (mem_half.1 (hh.2 hq.1)).1), D.column s₀ (inner_of tmt (mem_half.1 (hh.2 V.mem)).1), ← e] at h1
    exact lt_asymm h1 h2
  have third : ∀ {β : ℝ} (i i' : Fin w.1.n), Base w.1.n β → ∃ f ∈ halfOf (plc r α c s₀) β, f ≠ i ∧ f ≠ i' := fun {β} i i' hb => by
    have h5 := SevenLateSignals.half_three tm₀ D.even n8 hb
    have h6 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c s₀) β) (a := i)
    have h7 := Finset.pred_card_le_card_erase (s := (halfOf (plc r α c s₀) β).erase i) (a := i')
    obtain ⟨f, hf⟩ := Finset.card_pos.1 (by omega : 0 < (((halfOf (plc r α c s₀) β).erase i).erase i').card)
    obtain ⟨h8, h9⟩ := Finset.mem_erase.1 hf
    obtain ⟨h9, h10⟩ := Finset.mem_erase.1 h9
    exact ⟨f, h10, h9, h8⟩
  have rows' : ∀ q ∈ halfOf (plc r α c s₀) b', q ≠ j → (plc r α c u q).2 = (plc r α c u l').2 - below w.1.col q := fun q hq qj => by rw [vu]; exact rows q hq qj
  have pend' : (tgt r α c u j).2 < (plc r α c u j).2 := by rw [yj]; exact pend
  refine ⟨fun g hg gj => ?_, ?_⟩
  · obtain ⟨f, hf, fν, fj⟩ := third ν j (D.lead' s₀).1
    exact no_last_rank (rnk := fun g => rk (palette w.1.col) (w.1.col g)) F hj jν hf fν fj (hh.1 hg) gj u1 u2.le (yj.trans vu.symm) pend' rows'
  by_contra no
  push Not at no
  have last : ∀ g ∈ halfOf (plc r α c s₀) b, rk (palette w.1.col) (w.1.col g) = (palette w.1.col).card := fun g hg => le_antisymm (rk_le _ _) (no g (hh.2 hg))
  -- the last call of `j`
  have ij := inner_of tmt (mem_half.1 h.mem).1
  obtain ⟨x, x1, x2, ⟨ix, hl, hne⟩, zx⟩ := SevenLastManyStates.pending_call D u1 P.rest (D.inner u ij) fun e => by rw [e] at pend'; exact lt_irrefl _ pend'
  have xt : x < t := by omega
  obtain ⟨e0, ep, turn⟩ := D.look hl
  have cj := (F.foll x x1 xt j hj).resolve_left fun nz => by
    have := SevenLastManyTrue.height_ne D (t := x + 1) (D.inner (x + 1) ix) (by rw [ep]; exact hne)
    rw [ep, ← e0] at this
    exact this nz
  obtain ⟨X₁, k, k1, k2, c3, c4, c5, c6, c7, c8⟩ := id cj
  simp only at c3 c4 c5 c6 c7 c8
  have nd : ∀ w', s₀ ≤ w' → w' ≤ u → ¬ SevenLastHomeInside.Down (fun u g => (plc r α c u g).2) (fun u => (plc r α c u l').2) (fun u => (tgt r α c u l').2) j w' := fun w' a b h => by
    have := (F.down_on hj a b h u2.le).1
    simp only at this; linarith
  have hX := F.sunk hj u2.le nd (yj.trans vu.symm) x1 x2 k1 k2 c3 c4 c7 fun g hg h => (F.at_call hj jν x1 xt.le k1 k2 c3 c4 c6).2.2 g hg (c6 g hg h)
  simp only [yj] at hX
  have hk : (k : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast k2
  have rj : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col j) := SevenLastBadInside.rank_ge _ _
  rw [zx, ← zj] at c8
  have bj : below w.1.col j = rk (palette w.1.col) (w.1.col j) + 1 / 2 := rfl
  have hX' : X₁ - ((palette w.1.col).card + 1 / 2) < X := by linarith
  -- the view of `j` at this call
  have tmx := P.team D x1 xt.le
  have hx : ∀ {g β}, g ∈ halfOf (plc r α c x) β ↔ g ∈ halfOf (plc r α c s₀) β := fun {g β} => by rw [SevenSeenService.same_half tm₀ tmx, mem_half]
  have col₀ : ∀ {g β}, g ∈ halfOf (plc r α c s₀) β → (plc r α c x g).1 = (plc r α c s₀ g).1 := fun {g β} hg => D.column x (inner_of tm₀ (mem_half.1 hg).1)
  have hin := (P.inn x x1 xt.le).all D
  obtain ⟨κ, hK, hκ, Z, hF⟩ := (SevenLastBadInside.gate tmx (SevenLooseOver.no_wait (D.lead x) hin) (SevenLooseOver.no_home hin D.even D.n5) ix.foll turn).resolve_left hne
  have hs : plc r α c x l' = sig w.1.n (palette w.1.col).card b' X₁ (plc r α c x j).1 k := by
    refine Prod.ext ?_ ?_
    · have h1 : -offs b' (plc r α c x l').1 = -offs b' (sig w.1.n (palette w.1.col).card b' 0 (plc r α c s₀ j).1 k).1 := c3
      rw [col₀ hj]
      exact SevenLastOutsideOld.offs_inj D.b0' (neg_injective h1)
    · have h1 : (plc r α c x l').2 = X₁ - -(sig w.1.n (palette w.1.col).card b' 0 (plc r α c s₀ j).1 k).2 := c4
      rw [col₀ hj, h1]
      unfold sig; ring
  have hν := V.mem
  have clν : |(plc r α c x ν).1 - b'| < |(plc r α c x j).1 - b'| := by rw [col₀ hν, col₀ hj]; exact F.min j hj jν
  obtain ⟨v1, v2⟩ := seen_at_call tmx D.even (D.lead' x) (D.lead x).1 D.ne (hx.2 hj) (hx.2 hν) jν.symm clν (c6 ν hν (F.min j hj jν)) k1 k2 hs hκ hK hF
  -- the half of `l`
  obtain ⟨ν₂, a', V₂, q₂, hq₂⟩ := SevenLooseHalves.nearest_ex tm₀ (D.cells s₀) n6 D.even (D.lead s₀).1
  have F₂ := R₂.flow V₂.mem V₂.min hq₂
  obtain ⟨h₂, hh₂, n1, n2⟩ := third ν₂ q₂ (D.lead s₀).1
  have below_last : ∀ g ∈ halfOf (plc r α c s₀) b, below w.1.col g = (palette w.1.col).card + 1 / 2 := fun g hg => by unfold below; rw [last g hg]
  have row_last : ∀ g ∈ halfOf (plc r α c s₀) b, rowOf w.1.col X₁ g = X₁ - ((palette w.1.col).card + 1 / 2) := fun g hg => by rw [← below_last g hg]; rfl
  refine no_step F₂ hq₂.1 hq₂.2 hh₂ n1 (Ne.symm n2) last rfl x1 xt.le hX hX' (fun g hg => ?_) ?_ fun g hg => ?_
  · rw [← row_last g hg]; exact v1 g (hx.2 hg)
  · rw [← row_last _ hq₂.1]
    have := v2 q₂ (hx.2 hq₂.1) h₂ (hx.2 hh₂) (Ne.symm n2)
    rw [row_last _ hh₂, ← row_last _ hq₂.1] at this
    exact this
  · have h1 := (h.rows g (hh.2 hg)).1
    rw [gp, below_last g hg] at h1
    show (plc r α c t g).2 = _
    linarith

/-! ## 3. The first last step -/

/-- **What the view gives about the colour of `j`**: some colour `a` of the team is later than the one of `j`, or another follower of the half of `l'` has the colour of `j`.  In the proof `a` is the colour that the robot that looks reads for `l'`; the statement does not record this.  If `l` looks this is `Perch.turn`; here a follower may look too. -/
theorem seen_lead (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (n8 : 8 ≤ w.1.n) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (own : ¬ Foreign r α c X t)
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) : ∃ a ∈ palette w.1.col, w.1.col j < a ∨ ∃ f ∈ halfOf (plc r α c t) b', f ≠ j ∧ w.1.col f = w.1.col j := by
  have hm := SevenLastHomeStrip.homes D home home'
  have near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4 :=
    (SevenLastHomeStrip.near_of_reads D home home' R).resolve_right fun ⟨i, a, h1, h2, h3, h4, _⟩ => own ⟨i, a, h1, h2, h3, h4⟩
  have mem : ∀ {β g}, g ∈ halfOf (plc r α c t) β ↔ Mem (plc r α c t) β g := fun {β g} => ⟨fun h => ⟨inner_of tm (mem_half.1 h).1, (mem_half.1 h).2⟩, fun h => mem_half.2 ⟨h.1.foll, h.2⟩⟩
  have mj := mem.1 h.mem
  rcases R with ⟨i, a, ⟨hi, hl, hne⟩, -⟩ | ⟨β, p, a, hp, hl, -, -⟩
  · have hW : ¬ ∃ H, SevenOver.WaitX (plc r α c t) H := fun ⟨H, h, _⟩ => by
      have := (h b l (D.lead t)).1
      rw [home, offs_base D.b0] at this; norm_num at this
    have hX : ¬ ∃ H, SevenOver.HomeX (plc r α c t) H := fun ⟨H, _, _, β, p, hp, h⟩ => h (hm β p hp)
    obtain ⟨κ, hK, hκ, Z, hF⟩ := (SevenLastBadInside.gate tm hW hX hi.foll (D.look hl).2.2).resolve_left hne
    -- a follower beside `i` in the half of `l` is exactly on its row
    obtain ⟨k, ki, mk⟩ : ∃ k, k ≠ i ∧ k ∈ halfOf (plc r α c t) b := by
      have h5 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
      have h6 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b) (a := i)
      obtain ⟨k, hk⟩ := Finset.card_pos.1 (by omega : 0 < ((halfOf (plc r α c t) b).erase i).card)
      exact ⟨k, Finset.mem_erase.1 hk⟩
    have k0 := (h.rows k mk).1
    have fk := (mem_half.1 mk).1
    have up : 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j := by rw [h.level]; exact h.up.1.trans_le h.up.2.1
    have oth : ∀ f, Mem (plc r α c t) b' f → f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f ≤ 0 := fun f hf fj => by
      rw [h.level]
      rcases h.mates f (mem.2 hf) fj with h | ⟨⟨-, h⟩, -⟩ <;> linarith
    have F := hF.resolve_left fun hS => SevenLastHomeInTop.perch_no_service tm hm (D.lead' t) hκ hK hS mj up near (by rw [h.level]; linarith) fk ki k0
    have close : |X - (Z + (plc r α c t i).2)| ≤ 1 / 4 := by
      have h4 := (F.1 _ (Shown.mem k) fk).1
      rw [off_shown (hκ k ki fk)] at h4
      have h5 : gap w.1.col (plc r α c t) (Z + (plc r α c t i).2) k = X - (Z + (plc r α c t i).2) := by
        unfold gap rowOf row at k0 ⊢; linarith
      rwa [h5] at h4
    have κi : κ i = w.1.col i := by
      have h5 : |(plc r α c t i).2 - (plc r α c t i).2 - (Z - ((rk (palette w.1.col) (κ i) : ℝ) + 1 / 2))| ≤ 1 / 4 := (F.1 _ (Shown.mem i) hi.foll).1
      obtain ⟨a1, a2⟩ := abs_le.1 h5
      obtain ⟨a3, a4⟩ := abs_le.1 (near i hi)
      obtain ⟨a5, a6⟩ := abs_le.1 close
      unfold gap rowOf row at a3 a4
      exact SevenLastFalls.rk_close (hK i) (mem_palette w.1.col i) (abs_lt.2 ⟨by linarith, by linarith⟩)
    have hκ' : ∀ f, Foll w.1.n (plc r α c t f).1 → κ f = w.1.col f := fun f hf => by
      by_cases fi : f = i
      · rw [fi]; exact κi
      · exact hκ f fi hf
    have lev := SevenLastHomeInTop.perch_level tm D.even n8 (D.lead' t) home' hκ' hK F mj up oth (by rw [h.level]; linarith [(abs_le.1 close).1])
    obtain ⟨-, -, -, -, -, v6⟩ := SevenLastHomeInTop.perch_rest tm D.even (D.lead t) (D.lead' t) D.ne (fun β p hp => D.third hp) hκ' F mj lev (by rw [← lev]; exact up) (by rw [← lev]; exact oth)
    exact ⟨κ l', hK l', v6.imp id fun ⟨f, mf, fj, hf, _⟩ => ⟨f, mem.2 mf, fj, hf⟩⟩
  · obtain ⟨rfl, rfl⟩ : β = b ∧ p = l := (D.third hp).resolve_right fun h => by
      have hl' := h.2 ▸ hl
      rw [(D.look hl').1, home', offs_base D.b0'] at inw; exact lt_irrefl _ inw
    exact ⟨w.1.col l', mem_palette _ _, h.turn hl⟩

/-- **The colours of the state**: no follower of the half of `l'` has the last colour of the team, and a follower of the half of `l` has not the last colour either. -/
structure Early (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (t : ℕ) : Prop where
  half' : ∀ f ∈ halfOf (plc r α c t) b', rk (palette w.1.col) (w.1.col f) < (palette w.1.col).card
  half : ∃ k ∈ halfOf (plc r α c t) b, rk (palette w.1.col) (w.1.col k) < (palette w.1.col).card

/-- **`Perch` at a first last step has these colours**, for any number of colours. -/
theorem early_of_perch (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (own : ¬ Foreign r α c X t) (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) :
    Early r α c b b' t := by
  obtain ⟨s₀, P⟩ := Past.of O hH hN K st first hE
  obtain ⟨h1, h2⟩ := perch_ranks P O n8 hH hN hE home' inw h
  refine ⟨fun f hf => ?_, h2⟩
  by_cases fj : f = j
  · subst fj
    obtain ⟨a, ha, h3 | ⟨g, hg, gf, hc⟩⟩ := seen_lead O.duo (P.team O.duo P.le le_rfl) n8 home home' R own inw h
    · exact (rk_lt ha h3).trans_le (rk_le _ _)
    · rw [← hc]; exact h1 g hg gf
  · exact h1 f hf fj

/-- **So there are three colours or more**: `j` and that follower of the half of `l` have two different colours, and neither is the last one. -/
theorem three_colours (h : Perch r α c b b' l l' j X t) (E : Early r α c b b' t) : 3 ≤ (palette w.1.col).card := by
  obtain ⟨k, hk, k1⟩ := E.half
  have h1 := E.half' j h.mem
  have h2 := rk_pos (mem_palette w.1.col k)
  have h3 := rk_pos (mem_palette w.1.col j)
  have h4 : rk (palette w.1.col) (w.1.col k) ≠ rk (palette w.1.col) (w.1.col j) := fun e => (h.rows k hk).2 (rk_inj (mem_palette _ _) (mem_palette _ _) e)
  omega

/-- **`Perch` does not occur with two colours** in a run that is not over up to `T` (`O`, `hE`), at a first last step after a rest, both leaders home, the target of `l'` strictly inside, no foreign colour read.  Every even `n ≥ 8`. -/
theorem no_perch_two (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (own : ¬ Foreign r α c X t) (inw : offs b' (tgt r α c t l').1 < 0) (two : (palette w.1.col).card = 2) :
    ¬ ∃ j, Perch r α c b b' l l' j X t := fun ⟨_, h⟩ => by
  have := three_colours h (early_of_perch O n8 hH hN K st first hE home home' R own inw h)
  omega

/-! ## 4. The smaller residual -/

/-- **What is left with the target of `l'` strictly inside**: a foreign colour is read, as in `InPerch`; or none is read, `n = 8`, there are three colours or more, and the state is `Perch` with the colours of `Early`. -/
structure InPerchMany (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InPerch r α c b b' l l' X t
  why : Foreign r α c X t ∨ (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ 3 ≤ (palette w.1.col).card ∧ Early r α c b b' t ∧ ∃ j, Perch r α c b b' l l' j X t)

/-- `InPerch` at the first last step: over in time or `InPerchMany`. -/
theorem over_or_inPerchMany (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : InPerch r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ InPerchMany r α c b b' l l' X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  refine .inr ⟨h, h.why.imp And.left fun ⟨own, h8, j, hP⟩ => ?_⟩
  have E := early_of_perch O n8 hH hN K st first hE home home' R own h.old.old.old.old.old.old.old.old.inw hP
  exact ⟨own, h8, three_colours hP E, E, j, hP⟩

/-- **The residual of this file**, for the leader `l'` whose target is off its base column. -/
def HomePerchMany (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InPerchMany r α c b b' l l' X t)

/-- It is part of `HomePerch`. -/
theorem HomePerchMany.perch (h : HomePerchMany r α c b b' l l' t) : HomePerch r α c b b' l l' t := by
  obtain ⟨X, R, h | h⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr h.old⟩]

/-- **With two colours** only the target outside (`OutRest`) or a foreign colour is left. -/
theorem HomePerchMany.two (h : HomePerchMany r α c b b' l l' t) (two : (palette w.1.col).card = 2) :
    ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ (Foreign r α c X t ∧ InPerch r α c b b' l l' X t)) := by
  obtain ⟨X, R, h | h⟩ := h
  · exact ⟨X, R, .inl h⟩
  · exact ⟨X, R, .inr ⟨h.why.resolve_right fun h => by have := h.2.2.1; omega, h.old⟩⟩

/-- **Case B with both leaders home, the residual with `InPerchMany` for `InPerch`.** -/
theorem over_or_homePerchMany (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchMany r α c b b' l l' t ∨ HomePerchMany r α c b' b l' l t := by
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  rcases SevenLastHomeInTop.over_or_homePerch D n8 hF hH hN hJ K st first St home home' off hE with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, .inl h⟩)
  · exact (over_or_inPerchMany D n8 hF hH hN K st first E1 home home' R h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact .inr (.inr ⟨X, R, .inl h⟩)
  · exact (over_or_inPerchMany D.symm n8 hF hH.symm hN (SevenLastHomeInside.rooted_symm K) st first E1 home' home R h).imp id fun h => .inr ⟨X, R, .inr h⟩

end time

end SevenLastHomeInPerch

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
