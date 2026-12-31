module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInSnare

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: the right call of the misreader

Hub task 7984, after 7943 (`SevenLastHomeInSnare.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: in case (1) of `Noose` it treats what follows the right call of the misreader, if the other leader is at `(b, X)` and the other followers rest on their rows.  Case (2) and `Perch` are as before.

**The state.**  At the first last step `t` after a rest both leaders are exactly on their base columns.  In case (1) a follower `i` of the half of `l'` (*the misreader*) is called at `t` for a colour that is not its own, under the level `X`; it is `3/4` or more above its own row for `X`.
`l'` is at `(b', X)` and its target is exactly the signal point of `i` under `X` (`Primed`).  `l` is the other leader.

## Results

1. **The state `FitTight` ends the start** (`fitTight_ends`), within `N + 5` epochs, every even `n ≥ 8`, any number of colours, every scheduler.  `FitTight` is a condition on the state at `t`: `l` is at `(b, X)`, where it rests (item 1 of the task) or from where it aims outwards on the height `X` (item 2: it has looked before);
   every follower beside `i` rests on its row for `X`; and two followers have different colours.  It is **not** assumed that `i` does not rise.
2. **What is left is `FitLoose`** (`fitLoose_iff`), the negation, written as a list of four cases.
3. **The residual** (`over_or_fitNoose`, `over_or_inFit`, `over_or_homeFit`): `FitNoose` in place of `Noose`, with `FitLoose` added to case (1).  `FitNoose.noose` and `HomeFit.snare` give the containment in the old ones.
4. **What is taken out is not over at `t`** (`fitTight_not_over`).

## Why

* **Before the signal** (`FitCocked`).  Until `l'` is at the signal point only `i` can see a level (`SevenLastHomeInLure.one_level`).  `l'` does not look, since its target is ahead.  A look of `i` finds the level `X` only, since the others are exactly on their rows, and its target stays `3/4` above its row.  If `l` looks now, it aims outwards on the height `X`.
* **At the signal** the places are those of a service under `X` (`fit_order`).  A look of any robot but `i` changes nothing (`fit_still`).  So a rising `i` does no harm: at its next look, within one epoch, it is at its target.
* **If `l` rests then, the state is clean** (`FitShadow.over`), and the start is over.
* **If `l` aims outwards**, its target is replaced by its place in the description only.  That state is in order (`FitShadow`), and an event of any other robot keeps it so.  Within one epoch `l` leaves its base outwards (`FitExit`); then nobody has a good view, and `SevenLastManyEightRest.Off.ends` applies to `l`.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Bounds* are `hH : Low` (at the start no leader is more than `H` over a robot) and `hN` (a lower bound for `N`); `hJ` is one for `J`; *Frame* is `hF : IsFrame`.
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Short* is `hE` with `1 + (1 + (1 + (N + 2)))` epochs from `t` to `T`; *Long* is `crestEpochs` of them.
*In time* is `ht : t ≤ T`.  *Misread* is `hc` (`i` looks at `t`), `V : Views` of `i` at the level `X` for a colour `a`, `hi` (`i` in the half of `l'`), `high` (`i` is `3/4` or more above its row for `X`), `Q : Primed` for `l'` and `i`.  *Hues* is `hue` (two followers of different colours).
*Team* is `tm` (the team on its columns), `ho` its even size, where it is listed.  *Order* is `hC : InOrder` (the places `x` and the targets `y` are those of a service in order or of a final phase, for the level `Ξ`).  *Raised* is `hi`, `own`, `raise` (`i` is a follower of the half of `b'` above its row), `rest` (the others are on their rows), `pt` (`l'` at the signal point of `i`), `at_` (`l` at `(b, Ξ)`), with `hl`, `hl'`, `third` (the two leaders).

| Statement | Hypotheses | Status |
|---|---|---|
| **`fitTight_ends`** | Open, Eight, Bounds, Short, `home'`, Misread, `F : FitTight` for `l`, `i`, `X` at `t` | PROVED: contradiction, so the start is over by `T` |
| `fitLoose_iff` | none | PROVED: `FitLoose` is the negation of `FitTight` |
| **`over_or_fitNoose`** | Duo, Eight, Frame, Bounds, Short, `home'`, `h : Noose` | PROVED: over in time, or `FitNoose` |
| **`over_or_inFit`** | Duo, Eight, Frame, Bounds, Short, `home'`, `h : InSnare` | PROVED: over in time, or `InFit` |
| **`over_or_homeFit`** | Duo, Eight, Frame, Bounds, `hJ`, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Long | PROVED: over in time, or `HomeFit` for one of the two leaders |
| `FitNoose.noose`; `HomeFit.snare` | `h : FitNoose`; `h : HomeFit` | PROVED: `Noose`; `HomeSnare` |
| **`fitTight_not_over`** | Duo, Home, `top` (`l'` at `X`), `inw` (its target strictly inside), `hi`, `own` (`i` a follower of the half of `l'`), `high` (`3/4` or more above its row for `X`), `ceil` (under `X`) | PROVED: not over at `t` |
| `FitCocked.ends` | `S : FitCocked` at `t`, Open, Eight, Bounds, Hues, Short | PROVED: contradiction |
| `FitCocked.next` | `S`, Open, Eight, In time, Hues, `wait` (not both `l'` and `i` at their targets) | PROVED: `FitCocked` or `FitExit` after one event |
| `FitCocked.shadow`; `FitCocked.order` | `S`, Duo, Hues, `at_` (`l'` at its target); for `shadow` also `hi` (`i` at its target) | PROVED: `FitShadow`; the places are in order, all at rest |
| `FitCocked.alone`; `FitCocked.look`; `FitCocked.look_top` | `S`, Open, In time, `go` (`l'` not at its target); for `look` also Eight and `hl` (`i` looks); for `look_top` also `hl` (`l` looks) | PROVED: only `i` sees a level; its target stays `3/4` above its row and at `X - 1` or lower; `l` stays or aims outwards on the height `X` |
| `FitCocked.inn`, `.team`, `.pair`, `.near`; `.held` | `S`, Duo; for `held` also `s0`, `s1`, `h`, `h'` (a part `s` of the way is the signal point) | PROVED: `l'` is not outside; the team is on its columns; two followers of the half of `l` on their rows; `l'` is not beyond the signal points; `s = 1` |
| `FitShadow.ends` | `S : FitShadow` at `t`, Open, Bounds, `hE` (`1 + (N + 2)` epochs) | PROVED: contradiction |
| `FitShadow.next`; `FitShadow.over`; `FitShadow.team` | `S`, Duo; for `next` also `out` (`l` not at its target); for `over` also `h` (`l` at its target) | PROVED: `FitShadow` or `FitExit` after one event; over at `t`; the team is on its columns |
| `FitExit.ends` | `S : FitExit` at `t`, Open, Bounds, `hE` (`N + 2` epochs) | PROVED: contradiction |
| `FitTop.move` | `S : FitTop`, Duo, `g0`, `e1`, `e2` (`l` goes a part of its way and keeps its target) | PROVED: `l` is still there, or outside on the height `X` |
| `fit_event` | Duo | PROVED: one event concerns one robot |
| **`fit_still`** | Team, Order for `x`, `x`, Raised with `raise` by `3/4`, `ne` (`b ≠ b'`), `hp` (`p` is not `i`), `hT` (a look of `p`) | PROVED: `p` stays, one view |
| `fit_order` | Team, `hue`, Raised, `ceil` (`i` not above `Ξ`) | PROVED: `InOrder` for `x`, `x`, one view |
| `fit_turn` | Team, Order, `hy` (`i` at its target), `hT` (a look of `i`) | PROVED: `InOrder` for the same level after the look |
| `fit_inn`; `fit_low` | Team, Order, `hl` (a leader); Order, `hf` (a follower) | PROVED: the leader is not outside; the target is not above the place, or it is `5/4` or more under the level |
| `FitTop`, `FitExit`, `FitShadow`, `FitCocked`, `FitTight`, `FitLoose`, `FitNoose`, `InFit`, `HomeFit` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **What follows `InFit`**, and which of its cases occur at a first last step.  In full they are, all with the fields of `InSnare`:
  * *case (1), `Ready`, `CanFit` and `FitLoose`*: a misread colour, `Crest`, the misreader is `j` itself, `3/4` or more above its own row, `l'` at `(b', X)` with its target exactly at the signal point of `j` under `X`; the fields of `Ready` and `CanFit` as in `SevenLastHomeInSnare.lean`; **and** one of these four:
    `l` is on its base column but not at the height `X`; or `l` is at `(b, X)` and its target is another point that is strictly inside, on the base column, or outside on another height; or a follower beside `j` does not rest on its row for `X`, that is, it has an old target or it is above its row (item 3 of the task); or all followers have one colour.
  * *case (2), `Ready` for `l`*: as in `SevenLastHomeInSnare.lean`, with `Shallow` or a later state `Fallen`.  Nothing new here.
  * *no misread colour, `Perch`* with at least three colours and `PerchLeft`.  Nothing new here.
  None of them is shown to end, nor to be impossible, and no run with one of them is given.  Nor is a run given with one of the states that are taken out here.
* **A follower under way (item 3)**: nothing is proved.
* **All followers of one colour**: at the signal the places are then no service, since a service needs two colours among the followers, so the argument above does not apply.
* **The target of `l'` outside** (`OutRest`): not treated, and kept in `HomeFit` as it is, for every even `n ≥ 8`.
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

namespace SevenLastHomeInFit

/-! ## 1. States in order, one view -/

section view

open Service (InOrder)
open SevenReturns (offs_end offs_inj)
open SevenRowGroups (ne_zero offs_base)
open SevenMixed (Turn)

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {f i k l l' p : Fin n} {b b' ρ Ξ : ℝ} {z : ℝ × ℝ}

/-- **A *Look* in a state in order** keeps the order, for the same level. -/
theorem fit_turn (tm : Team x col e) (hC : InOrder col x y Ξ) (hy : y i = x i) (hT : Turn col x i ρ z) : InOrder col x (Function.update y i z) Ξ := by
  obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
  obtain ⟨v, hv⟩ : ∃ v, v = (x i).2 := ⟨_, rfl⟩
  have tl : Team (lower v x) col e := ⟨tm.n5, tm.cell, tm.two, tm.twice⟩
  have h0 : (lower v x i).2 = 0 := by unfold lower; rw [hv]; simp
  rw [← hv] at hQ hz
  have hs := (look_six tl (Service.inOrder_shift v hC) hQ h0).1 hs
  have h1 := Service.inOrder_look (y' := lower v (Function.update y i z)) (σ := σ) (t := s) (β := β) tl (Service.inOrder_shift v hC) hQ h0 hs (by unfold lower; rw [hy]) b0 b1
    (by
      unfold lower
      rw [Function.update_self, hz]
      unfold partWay
      ext <;> simp only
      ring)
    (fun j hj => by unfold lower; rw [Function.update_of_ne hj])
  have h2 := Service.inOrder_shift (-v) h1
  rwa [lower_lower, lower_lower, sub_neg_eq_add, sub_add_cancel] at h2

/-- In a state in order no leader is outside. -/
theorem fit_inn (tm : Team x col e) (ho : ¬ Odd n) (hC : InOrder col x y Ξ) (hl : Leads x b l) : offs b (x l).1 ≤ 0 := by
  have b0 := ne_zero tm.n5 ho hl.1
  have h : ¬ Outside b (x l).1 := by
    rcases hC.1 with h | h
    · exact serve_inside tm h.1 hl
    · exact finish_inside tm h hl
  unfold Outside at h
  rw [ite_eq_right b0] at h
  rw [offs_end b0]
  exact not_lt.1 h

/-- In a state in order the target of a follower is not above its place, or it is `5/4` or more under the level. -/
theorem fit_low (hC : InOrder col x y Ξ) (hf : Foll n (x f).1) : (y f).2 ≤ (x f).2 ∨ (y f).2 ≤ Ξ - 5 / 4 := by
  rcases hC.1 with ⟨h, -⟩ | h
  · rcases (h.foll f hf).2 with ⟨h, -⟩ | ⟨-, h, -⟩
    · exact .inl (by rw [h])
    · exact .inl h
  · have h1 := (abs_le.1 (h.foll f hf).2.2).2
    have h2 := rowOf_le col Ξ f
    unfold gap at h1
    exact .inr (by linarith)

/-- **The leader `l'` holds the signal for the raised follower `i`, the leader `l` is at `(b, Ξ)` and every other follower is on its row**: the places are in order for `Ξ`, all at rest. -/
theorem fit_order (tm : Team x col e) (hue : ∃ f f', Foll n (x f).1 ∧ Foll n (x f').1 ∧ col f ≠ col f') (hl : Leads x b l) (hl' : Leads x b' l') (third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l'))
    (hi : Foll n (x i).1) (own : Own b' (x i).1) (raise : rowOf col Ξ i ≤ (x i).2) (ceil : (x i).2 ≤ Ξ) (rest : ∀ k, i ≠ k → Foll n (x k).1 → (x k).2 = rowOf col Ξ k)
    (pt : x l' = signalFor col x b' Ξ i) (at_ : x l = (b, Ξ)) : InOrder col x x Ξ := by
  have hS : Serve col x x Ξ := by
    refine ⟨hue, fun k hk => ⟨rfl, ?_⟩, fun β p hp => ?_⟩
    · by_cases h : i = k
      · subst h
        exact .inr ⟨raise, le_rfl, ceil, b', l', hl', own, pt, rfl⟩
      · exact .inl ⟨rfl, .inr (rest k h hk)⟩
    · rcases third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨g, -, hg, -, og, -⟩ := tm.served_two hl.1
        exact ⟨g, hg, og, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by rw [onWay_zero, at_], by rw [onWay_zero, at_], fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
      · exact ⟨i, hi, own, 1, 1, zero_le_one, le_rfl, zero_le_one, le_rfl, by rw [onWay_one, pt], by rw [onWay_one, pt], fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  refine ⟨.inl ⟨hS, fun β p hp => ?_⟩, SevenSeenService.serve_notLow tm hS⟩
  have h : OrdAt col x β Ξ (x p) := by
    intro f hf of s s0 s1 he g hg og hlt
    rcases third β p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd ((tm.way_facts (col := col) (Ξ := Ξ) hl.1 hf of s0.le s1).2.2.2.2.2.1 (by rw [← he, at_])) s0.ne'
    · obtain ⟨-, rfl⟩ := tm.signal_inj hl'.1 hf of hi own s0.le s1 (by rw [← he, pt])
      exact rest g (fun h => by subst h; exact lt_irrefl _ hlt) hg
  exact ⟨h, h⟩

/-- **In these places a *Look* of any other robot than `i` changes nothing.** -/
theorem fit_still (tm : Team x col e) (ho : ¬ Odd n) (hC : InOrder col x x Ξ) (hl : Leads x b l) (hl' : Leads x b' l') (third : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l')) (ne : b ≠ b')
    (hi : Foll n (x i).1) (own : Own b' (x i).1) (raise : rowOf col Ξ i + 3 / 4 ≤ (x i).2) (rest : ∀ k, i ≠ k → Foll n (x k).1 → (x k).2 = rowOf col Ξ k)
    (pt : x l' = signalFor col x b' Ξ i) (at_ : x l = (b, Ξ)) (hp : i ≠ p) (hT : Turn col x p ρ z) : z = x p := by
  have b0 := ne_zero tm.n5 ho hl.1
  have h := fit_turn tm hC rfl hT
  have hS : Serve col x (Function.update x p z) Ξ := by
    rcases h.1 with h | h
    · exact h.1
    · have := (abs_le.1 (h.foll i hi).2.1).2
      unfold gap at this
      linarith
  have up : Function.update x p z p = z := Function.update_self ..
  by_cases hf : Foll n (x p).1
  · obtain ⟨h1, ⟨h2, -⟩ | ⟨h2, h3, -⟩⟩ := hS.foll p hf
    · rw [← up, h2]
    · rw [up] at h1 h2 h3
      exact Prod.ext h1 (le_antisymm h3 (by rw [rest p hp hf]; exact h2))
  · obtain ⟨β, hβ⟩ := (tm.foll_or (j := p)).resolve_left hf
    obtain ⟨f, ff, of, s, s', s0, s1, s0', s1', e1, e2, e3, e4⟩ := hS.lead β p hβ
    rw [up] at e2
    rcases third β p hβ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hs : s = 0 := (tm.way_facts (col := col) (Ξ := Ξ) hl.1 ff of s0 s1).2.2.2.2.2.1 (by rw [← e1, at_])
      have fi : i ≠ f := fun h => by
        subst h
        exact ne (own_unique hl.1 hl'.1 (tm.onCol hi) of own)
      have hs' : s' = 0 := by
        by_contra h
        exact e3 (by rw [hs]; exact lt_of_le_of_ne s0' (Ne.symm h)) (rest f fi ff)
      rw [e2, e1, hs, hs']
    · obtain ⟨hs, rfl⟩ := tm.signal_inj hl'.1 ff of hi own s0 s1 (by rw [← e1, pt])
      have hs' : s' = 1 := by
        by_contra h
        have := e4 (by rw [hs]; exact lt_of_le_of_ne s1' h)
        linarith
      rw [e2, e1, hs, hs']

end view

/-! ## 2. The run -/

section event

open Service (InOrder)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLoosePending (team_le)
open SevenReturns (offs_mix offs_end offs_inj)
open SevenRowGroups (ne_zero offs_base sig_point)
open SevenLastManyEight (mix_lt)
open SevenLastManyEightRest (Off)
open SevenLastHomeWide (Mem)
open SevenLastHomeInPerchThree (Up)
open SevenLastHomeInStray (Alone Below alone_of le_next ge_next mem_next look_high)
open SevenLastHomeInLure (Within3 one_level)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i : Fin w.1.n} {s t v T N : ℕ}

/-- **One event concerns one robot**: every other one keeps its place and its target. -/
theorem fit_event (D : Duo r α c e b b' l l') (t : ℕ) : ∃ i, ∀ j, j ≠ i → plc r α c (t + 1) j = plc r α c t j ∧ tgt r α c (t + 1) j = tgt r α c t j := by
  have hx := (D.stay t).framed.inj D.n5
  have key : ∀ i, (∀ j, j ≠ i → r.posAt (t + 1) j = r.posAt t j ∧ aimAt r (t + 1) j = aimAt r t j) → ∃ i, ∀ j, j ≠ i → plc r α c (t + 1) j = plc r α c t j ∧ tgt r α c (t + 1) j = tgt r α c t j := fun i h =>
    ⟨i, fun j hj => ⟨by unfold plc shape; rw [(h j hj).1], by unfold tgt shape; rw [(h j hj).2]⟩⟩
  rcases (run_event D.adm (fun a b e => hx (congrArg (fun q : P => q 0) e))).1 with ⟨hp, hg⟩ | ⟨i, q, -, hp, hg⟩ | ⟨i, z, -, -, -, -, -, hp, hg, -⟩
  · exact key l fun j _ => ⟨by rw [hp], by rw [hg]⟩
  · exact key i fun j hj => ⟨by rw [hp, Function.update_of_ne hj], by rw [hg]⟩
  · exact key i fun j hj => ⟨by rw [hp], by rw [hg, Function.update_of_ne hj]⟩

/-- **The leader `l` is at `(b, X)`**, where it stays or from where it aims outwards on the height `X`. -/
def FitTop (r : SepERun (axesAt δ) program w.1 w.junk) (α c b X : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  plc r α c t l = (b, X) ∧ (tgt r α c t l = plc r α c t l ∨ (0 < offs b (tgt r α c t l).1 ∧ (tgt r α c t l).2 = X))

/-- **The leader `l` has left its base outwards** on the height `X`, the other leader `l'` is not outside, and some follower is more than `3/4` under `X` with its target. -/
structure FitExit (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop where
  out : 0 < offs b (plc r α c t l).1 ∧ 0 < offs b (tgt r α c t l).1
  lev : (plc r α c t l).2 = X ∧ (tgt r α c t l).2 = X
  inn : offs b' (plc r α c t l').1 ≤ 0
  low : ∃ d, Inner w.1.n (plc r α c t d).1 ∧ (plc r α c t d).2 < X - 3 / 4 ∧ (tgt r α c t d).2 < X - 3 / 4

/-- From there the start ends. -/
theorem FitExit.ends (S : FitExit r α c b b' X l l' t) (O : Opn r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (N + 2) t T) : False := by
  obtain ⟨d, hd, h1, h2⟩ := S.low
  exact Off.ends O.symm hH.symm hN (f := d) (X := X) ⟨S.out, fun h => by linarith [S.inn], hd, ⟨h1, h2⟩, .inl S.lev⟩ hE

/-- **One move of `l`** from its place in `FitTop`: it is still there, or it has left its base outwards. -/
theorem FitTop.move (S : FitTop r α c b X l t) (D : Duo r α c e b b' l l') {γ : ℝ} (g0 : 0 ≤ γ) (e1 : plc r α c (t + 1) l = partWay (plc r α c t l) (tgt r α c t l) γ) (e2 : tgt r α c (t + 1) l = tgt r α c t l) :
    (plc r α c (t + 1) l = plc r α c t l ∧ FitTop r α c b X l (t + 1)) ∨
      ((0 < offs b (plc r α c (t + 1) l).1 ∧ 0 < offs b (tgt r α c (t + 1) l).1) ∧ (plc r α c (t + 1) l).2 = X ∧ (tgt r α c (t + 1) l).2 = X) := by
  obtain ⟨h1, h2 | ⟨h2, h3⟩⟩ := S
  · rw [h2, mix_self] at e1
    exact .inl ⟨e1, by rw [e1, h1], .inl (by rw [e1, e2, h2])⟩
  rcases g0.eq_or_lt with rfl | g0
  · have e1 : plc r α c (t + 1) l = plc r α c t l := by rw [e1]; unfold partWay; ext <;> simp
    exact .inl ⟨e1, by rw [e1, h1], .inr (by rw [e2]; exact ⟨h2, h3⟩)⟩
  · refine .inr ⟨⟨?_, by rw [e2]; exact h2⟩, ?_, by rw [e2]; exact h3⟩
    · rw [e1, SevenOver.part_fst, offs_mix D.b0, h1, offs_base D.b0]
      have := mul_pos g0 h2
      linarith
    · rw [e1, SevenOver.part_snd, h1, h3]; ring

/-- **After the signal has been read**: `l` is in `FitTop`, and if its target is replaced by its place, the state is in order for `X`.  Some follower is more than `3/4` under `X` with its target. -/
structure FitShadow (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop where
  top : FitTop r α c b X l t
  inn : offs b' (plc r α c t l').1 ≤ 0
  order : InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) l (plc r α c t l)) X
  low : ∃ d, Inner w.1.n (plc r α c t d).1 ∧ (plc r α c t d).2 < X - 3 / 4 ∧ (tgt r α c t d).2 < X - 3 / 4

theorem FitShadow.team (S : FitShadow r α c b b' X l l' t) (D : Duo r α c e b b' l l') : Team (plc r α c t) w.1.col e :=
  SevenLastMono.team_in D (by rw [S.top.1, offs_base D.b0]) S.inn

/-- If `l` rests, this is a clean state. -/
theorem FitShadow.over (S : FitShadow r α c b b' X l l' t) (D : Duo r α c e b b' l l') (h : tgt r α c t l = plc r α c t l) : Over r α c t := by
  have tm := S.team D
  have ho := S.order
  rw [← h, Function.update_eq_self] at ho
  exact .inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay t).framed, fun β p hp => tm.lead_near hp, X, ho⟩)

/-- **One event**: the state goes on, or `l` leaves its base outwards. -/
theorem FitShadow.next (S : FitShadow r α c b b' X l l' t) (D : Duo r α c e b b' l l') (out : tgt r α c t l ≠ plc r α c t l) : FitShadow r α c b b' X l l' (t + 1) ∨ FitExit r α c b b' X l l' (t + 1) := by
  have tm := S.team D
  have ll : l' ≠ l := fun h => D.ne (by
    have h1 := D.lead' t
    rw [h] at h1
    exact (tm.lead_base (D.lead t) h1))
  obtain ⟨j, hj⟩ := fit_event D t
  obtain ⟨d, hd, d1, d2⟩ := S.low
  have dl : d ≠ l := fun h => hd b (D.lead t).1 (by rw [h]; exact (D.lead t).2)
  by_cases jl : j = l
  · subst jl
    rcases D.one t j with ⟨γ, g0, g1, e1, e2⟩ | ⟨-, h, -⟩
    swap
    · exact absurd h out
    have low : ∃ d, Inner w.1.n (plc r α c (t + 1) d).1 ∧ (plc r α c (t + 1) d).2 < X - 3 / 4 ∧ (tgt r α c (t + 1) d).2 < X - 3 / 4 :=
      ⟨d, D.inner _ hd, by rw [(hj d dl).1]; exact d1, by rw [(hj d dl).2]; exact d2⟩
    have inn : offs b' (plc r α c (t + 1) l').1 ≤ 0 := by rw [(hj l' ll).1]; exact S.inn
    rcases S.top.move D g0 e1 e2 with ⟨h, h'⟩ | ⟨h1, h2, h3⟩
    · have p : plc r α c (t + 1) = plc r α c t := funext fun k => by
        by_cases hk : k = j
        · rw [hk, h]
        · exact (hj k hk).1
      have g : tgt r α c (t + 1) = tgt r α c t := funext fun k => by
        by_cases hk : k = j
        · rw [hk, e2]
        · exact (hj k hk).2
      exact .inl ⟨h', inn, by rw [p, g]; exact S.order, low⟩
    · exact .inr ⟨h1, ⟨h2, h3⟩, inn, low⟩
  · have lj := hj l (Ne.symm jl)
    have top : FitTop r α c b X l (t + 1) := by unfold FitTop; rw [lj.1, lj.2]; exact S.top
    have uj : Function.update (tgt r α c t) l (plc r α c t l) j = tgt r α c t j := Function.update_of_ne jl _ _
    left
    rcases D.one t j with ⟨γ, g0, g1, e1, e2⟩ | ⟨-, h, e1, hT⟩
    · have g : tgt r α c (t + 1) = tgt r α c t := funext fun k => by
        by_cases hk : k = j
        · rw [hk, e2]
        · exact (hj k hk).2
      obtain ⟨tm', o'⟩ := Service.inOrder_move tm S.order g0 g1 (by rw [uj]; exact e1) fun k hk => (hj k hk).1
      refine ⟨top, fit_inn tm' D.even o' (D.lead' _), by rw [g, lj.1]; exact o', d, D.inner _ hd, ?_, by rw [g]; exact d2⟩
      by_cases hk : d = j
      · subst hk
        rw [e1, SevenOver.part_snd]
        exact mix_lt g0 g1 d1 d2
      · rw [(hj d hk).1]; exact d1
    · have o' := fit_turn tm S.order (by rw [uj]; exact h) hT
      have g : Function.update (Function.update (tgt r α c t) l (plc r α c t l)) j (tgt r α c (t + 1) j) = Function.update (tgt r α c (t + 1)) l (plc r α c (t + 1) l) := funext fun k => by
        by_cases hk : k = j
        · subst hk; rw [Function.update_self, Function.update_of_ne jl]
        · rw [Function.update_of_ne hk]
          by_cases hl : k = l
          · subst hl; rw [Function.update_self, Function.update_self, e1]
          · rw [Function.update_of_ne hl, Function.update_of_ne hl, (hj k hk).2]
      rw [g] at o'
      refine ⟨top, by rw [e1]; exact S.inn, by rw [e1] at o' ⊢; exact o', d, D.inner _ hd, by rw [e1]; exact d1, ?_⟩
      have h1 := fit_low o' hd.foll
      rw [Function.update_of_ne dl] at h1
      rcases h1 with h1 | h1 <;> linarith

/-- **From there the start ends.** -/
theorem FitShadow.ends (S : FitShadow r α c b b' X l l' t) (O : Opn r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (1 + (N + 2)) t T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E l
  have out : ∀ {τ}, τ ≤ T → FitShadow r α c b b' X l l' τ → tgt r α c τ l ≠ plc r α c τ l := fun h S h' => O.opn _ h (S.over D h')
  have t0 := out (by omega) S
  have main : ∀ τ, t ≤ τ → τ ≤ v → FitShadow r α c b b' X l l' τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih =>
      intro h
      have S' := ih (by omega)
      exact (S'.next D (out (by omega) S')).resolve_right fun F => F.ends O hH hN (epochs_earlier (by omega) hE)
  exact t0 (by rw [← v4, (main v v1 le_rfl).top.1, S.top.1])

/-- **Before the signal is read**: the follower `i` of the half of `l'` is `3/4` or more above its row for `X` with its target, and at `X - 1` or lower; every other follower rests on its row; `l'` is on the way from `(b', X)` to the signal point of `i`, its target; `l` is in `FitTop`. -/
structure FitCocked (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' X : ℝ) (l l' i : Fin w.1.n) (t : ℕ) : Prop where
  mem : Mem (plc r α c t) b' i
  raise : rowOf w.1.col X i + 3 / 4 ≤ (plc r α c t i).2 ∧ rowOf w.1.col X i + 3 / 4 ≤ (tgt r α c t i).2
  ceil : (plc r α c t i).2 ≤ X - 1 ∧ (tgt r α c t i).2 ≤ X - 1
  rest : ∀ k, i ≠ k → Inner w.1.n (plc r α c t k).1 → tgt r α c t k = plc r α c t k ∧ (plc r α c t k).2 = rowOf w.1.col X k
  way : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ plc r α c t l' = onWay b' X (signalFor w.1.col (plc r α c t) b' X i) s
  aim : tgt r α c t l' = signalFor w.1.col (plc r α c t) b' X i
  top : FitTop r α c b X l t

namespace FitCocked

theorem inn (S : FitCocked r α c b b' X l l' i t) (D : Duo r α c e b b' l l') : offs b' (plc r α c t l').1 ≤ 0 := by
  obtain ⟨s, s0, s1, h⟩ := S.way
  have cell := Settle.inner_at D.n5 (D.cells t) S.mem.1
  have h1 := (sig_point (Ξ := X) D.n5 D.even (D.lead' t).1 ⟨e i, (e i).isLt, cell⟩ S.mem.2 S.mem.1.foll (rk_pos (mem_palette w.1.col i)) (rk_le (palette w.1.col) (w.1.col i))).1
  have h2 : (plc r α c t l').1 = b' + s * ((signalFor w.1.col (plc r α c t) b' X i).1 - b') := congrArg Prod.fst h
  rw [h2, offs_mix D.b0', offs_base D.b0']
  have h1 : offs b' (signalFor w.1.col (plc r α c t) b' X i).1 < 0 := h1
  nlinarith [mul_nonneg s0 (neg_nonneg.2 h1.le)]

theorem team (S : FitCocked r α c b b' X l l' i t) (D : Duo r α c e b b' l l') : Team (plc r α c t) w.1.col e :=
  SevenLastMono.team_in D (by rw [S.top.1, offs_base D.b0]) (S.inn D)

/-- Two followers of the half of `l`, at rest on their rows. -/
theorem pair (S : FitCocked r α c b b' X l l' i t) (D : Duo r α c e b b' l l') : ∃ p q, p ≠ q ∧ (i ≠ p ∧ i ≠ q) ∧ (Mem (plc r α c t) b p ∧ Mem (plc r α c t) b q) ∧
    (plc r α c t p).2 = rowOf w.1.col X p ∧ (plc r α c t q).2 = rowOf w.1.col X q := by
  have tm := S.team D
  obtain ⟨p, q, hp, hq, op, oq, hlt⟩ := tm.served_two (D.lead t).1
  have ne : ∀ {j}, Own b (plc r α c t j).1 → i ≠ j := fun oj h => by
    subst h
    exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol S.mem.1.foll) oj S.mem.2)
  exact ⟨p, q, fun h => by rw [h] at hlt; exact lt_irrefl _ hlt, ⟨ne op, ne oq⟩, ⟨⟨inner_of tm hp, op⟩, ⟨inner_of tm hq, oq⟩⟩, (S.rest p (ne op) (inner_of tm hp)).2, (S.rest q (ne oq) (inner_of tm hq)).2⟩

/-- `l'` is at its target if and only if it is at the signal point. -/
theorem held (S : FitCocked r α c b b' X l l' i t) (D : Duo r α c e b b' l l') {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (h : plc r α c t l' = onWay b' X (signalFor w.1.col (plc r α c t) b' X i) s)
    (h' : plc r α c t l' = signalFor w.1.col (plc r α c t) b' X i) : s = 1 :=
  ((S.team D).signal_inj (D.lead' t).1 S.mem.1.foll S.mem.2 S.mem.1.foll S.mem.2 s0 s1 (by rw [← h, h'])).1

theorem near (S : FitCocked r α c b b' X l l' i t) (D : Duo r α c e b b' l l') : Within3 b' X (plc r α c t l') ∧ X - 1 / 3 ≤ (plc r α c t l').2 := by
  obtain ⟨s, s0, s1, h⟩ := S.way
  have tm := S.team D
  obtain ⟨c1, c2, c3, c4⟩ := sig_point (Ξ := X) D.n5 D.even (D.lead' t).1 (tm.onCol S.mem.1.foll) S.mem.2 S.mem.1.foll (rk_pos (mem_palette w.1.col i)) (rk_le (palette w.1.col) (w.1.col i))
  have a : Within3 b' X (b', X) := ⟨0, 0, le_rfl, le_rfl, by simp only; rw [offs_base D.b0', neg_zero], by simp, by norm_num⟩
  have a' : Within3 b' X (signalFor w.1.col (plc r α c t) b' X i) := ⟨_, _, neg_nonneg.2 c1.le, sub_nonneg.2 c2.le, le_rfl, le_rfl, by rw [neg_sq]; exact c4.le⟩
  refine ⟨by rw [h]; exact a.mix D.b0' a' s0 s1, ?_⟩
  rw [h]
  exact (tm.way_facts (col := w.1.col) (Ξ := X) (D.lead' t).1 S.mem.1.foll S.mem.2 s0 s1).2.2.2.1.le

/-- **While `l'` is on its way**, only `i` can see a level. -/
theorem alone (S : FitCocked r α c b b' X l l' i t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (go : plc r α c t l' ≠ tgt r α c t l') : Alone r α c i t := by
  have D := O.duo
  obtain ⟨p, q, pq, ⟨ip, -⟩, ⟨mp, mq⟩, ep, eq⟩ := S.pair D
  obtain ⟨n1, n2⟩ := S.near D
  have tm := S.team D
  obtain ⟨c1, -, c3, -⟩ := sig_point (Ξ := X) D.n5 D.even (D.lead' t).1 (tm.onCol S.mem.1.foll) S.mem.2 S.mem.1.foll (rk_pos (mem_palette w.1.col i)) (rk_le (palette w.1.col) (w.1.col i))
  have h1 := rowOf_le w.1.col X p
  refine alone_of (V := X) O ht ⟨⟨n2, by rw [S.aim]; exact c3⟩, S.inn D, .inl (by rw [S.aim]; exact c1.le)⟩ ⟨p, mp.1, by linarith, by rw [(S.rest p ip mp.1).1]; linarith⟩ fun _ o io c h Ξ hc cf hS => ?_
  exact go ((one_level tm D.even (D.lead' t) n2 S.ceil.1 S.mem n1 S.raise.1 io mp.1.foll mq.1.foll pq ep.le eq.le le_rfl hc cf hS).2.2.trans S.aim.symm)

/-- **A look of `i` while `l'` is on its way**: its target stays between `3/4` above its row and `X - 1`. -/
theorem look (S : FitCocked r α c b b' X l l' i t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (go : plc r α c t l' ≠ tgt r α c t l') (hl : r.Looks t i) :
    rowOf w.1.col X i + 3 / 4 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ X - 1 := by
  have D := O.duo
  have tm := S.team D
  have A := S.alone O ht go
  obtain ⟨-, -, hT⟩ := D.look hl
  obtain ⟨p, q, pq, ⟨ip, iq⟩, ⟨mp, mq⟩, ep, eq⟩ := S.pair D
  by_cases hz : tgt r α c (t + 1) i = plc r α c t i
  · rw [hz]; exact ⟨S.raise.1, S.ceil.1⟩
  by_cases home : (plc r α c t l').1 = b'
  · have hh : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β p hp => by
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [S.top.1]
      · exact home
    obtain ⟨Ξ, h1, ⟨-, h3⟩, h4, p', -, -, ⟨mp', -⟩, lp', -⟩ := (look_high tm D.even n8 hh hT (D.lead' t).1 (D.lead t).1 D.ne.symm S.mem mp mq pq ep.le eq.le S.raise.1).resolve_left hz
    have ip' : i ≠ p' := fun h => by
      subst h
      exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol S.mem.1.foll) mp'.2 S.mem.2)
    have h5 := (S.rest p' ip' mp'.1).2
    obtain rfl : Ξ = X := le_antisymm h1 (by rw [h5] at lp'; unfold rowOf row at lp'; linarith)
    refine ⟨h3, ?_⟩
    rcases h4 with h4 | h4
    · exact h4.trans S.ceil.1
    · exact h4
  exfalso
  obtain ⟨β, o, Ξ, κ, R, -, -⟩ := SevenLateSignals.gate_both tm (by omega) D.even (O.no_wait ht) A.no_home S.mem.1.foll hT hz ⟨b', l', D.lead' t, home⟩
  obtain rfl : β = b' := own_unique R.lead.1 (D.lead' t).1 (tm.onCol S.mem.1.foll) R.own S.mem.2
  obtain rfl := tm.lead_one R.lead (D.lead' t)
  have h1 : Ξ ≤ X := by
    have k0 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col p) := Nat.cast_nonneg _
    have ep := ep
    unfold rowOf row at ep
    rcases R.other p mp.1.foll ip.symm with (h | h) | ⟨h, -⟩
    · linarith
    · unfold rowOf row at h; linarith
    · unfold rowOf row at h; linarith
  obtain ⟨s1, s2, -, s4⟩ := sig_point (Ξ := Ξ) D.n5 D.even R.lead.1 (tm.onCol S.mem.1.foll) R.own S.mem.1.foll R.k1 R.k2
  have pt := R.point
  rw [← pt] at s1 s2 s4
  obtain rfl := (S.near D).1.level s1 s2 s4 h1
  obtain ⟨s, s0, s1, h⟩ := S.way
  obtain ⟨rfl, -, -⟩ := tm.way_decode R.lead.1 S.mem.1.foll S.mem.2 S.mem.1.foll R.own s0 s1 R.k1 R.k2 (h.symm.trans pt)
  exact go (by rw [h, onWay_one, S.aim])

/-- **A look of `l` at `(b, X)` while `l'` is on its way**: it stays, or it aims outwards on the height `X`. -/
theorem look_top (S : FitCocked r α c b b' X l l' i t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (go : plc r α c t l' ≠ tgt r α c t l') (hl : r.Looks t l) :
    tgt r α c (t + 1) l = plc r α c t l ∨ (0 < offs b (tgt r α c (t + 1) l).1 ∧ (tgt r α c (t + 1) l).2 = X) := by
  have D := O.duo
  have A := S.alone O ht go
  have il : i ≠ l := fun h => S.mem.1 b (D.lead t).1 (by rw [h]; exact (D.lead t).2)
  obtain ⟨p, -, -, ⟨ip, -⟩, ⟨mp, -⟩, ep, -⟩ := S.pair D
  have h1 := rowOf_le w.1.col X p
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have o : offs b (plc r α c t l).1 = 0 := by rw [S.top.1, offs_base D.b0]
  have h2 : (plc r α c t l).2 = X := by rw [S.top.1]
  obtain ⟨W, ⟨-, hm⟩, h⟩ := SevenLooseHalves.break_in D.n5 (D.lead t) D.b0 (D.look hl).2.2 (by rw [o]; norm_num) A.no_home (O.no_wait ht) (A.not_snd l il)
  have h3 := hm p mp.1
  rcases h with h | ⟨h4, h5, -⟩ | ⟨-, -, h⟩
  · linarith
  · rw [o] at h5
    rcases h5.eq_or_lt with h5 | h5
    · exact .inl (Prod.ext (offs_inj D.b0 (by rw [← h5, o])) h4)
    · exact .inr ⟨h5, h4.trans h2⟩
  · linarith

/-- At the signal the places are in order for `X`, all at rest. -/
theorem order (S : FitCocked r α c b b' X l l' i t) (D : Duo r α c e b b' l l') (hue : ∃ f f', Inner w.1.n (plc r α c t f).1 ∧ Inner w.1.n (plc r α c t f').1 ∧ w.1.col f ≠ w.1.col f')
    (at_ : plc r α c t l' = tgt r α c t l') : InOrder w.1.col (plc r α c t) (plc r α c t) X := by
  have tm := S.team D
  obtain ⟨f, f', hf, hf', hc⟩ := hue
  exact fit_order tm ⟨f, f', hf.foll, hf'.foll, hc⟩ (D.lead t) (D.lead' t) (fun β p hp => D.third hp) S.mem.1.foll S.mem.2 (by linarith [S.raise.1]) (by linarith [S.ceil.1]) (fun k ik hk => (S.rest k ik (inner_of tm hk)).2) (at_.trans S.aim) S.top.1

/-- **If `i` is at its target when `l'` is at the signal point**, the state is `FitShadow`. -/
theorem shadow (S : FitCocked r α c b b' X l l' i t) (D : Duo r α c e b b' l l') (hue : ∃ f f', Inner w.1.n (plc r α c t f).1 ∧ Inner w.1.n (plc r α c t f').1 ∧ w.1.col f ≠ w.1.col f')
    (at_ : plc r α c t l' = tgt r α c t l') (hi : tgt r α c t i = plc r α c t i) : FitShadow r α c b b' X l l' t := by
  have tm := S.team D
  obtain ⟨p, -, -, ⟨ip, -⟩, ⟨mp, -⟩, ep, -⟩ := S.pair D
  have h1 := rowOf_le w.1.col X p
  refine ⟨S.top, S.inn D, ?_, p, mp.1, by linarith, by rw [(S.rest p ip mp.1).1]; linarith⟩
  have g : Function.update (tgt r α c t) l (plc r α c t l) = plc r α c t := funext fun k => by
    by_cases hk : k = l
    · subst hk; exact Function.update_self ..
    rw [Function.update_of_ne hk]
    by_cases ik : i = k
    · subst ik; exact hi
    rcases tm.foll_or k with h | ⟨β, h⟩
    · exact (S.rest k ik (inner_of tm h)).1
    · rcases D.third h with ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd h hk
      · rw [h, at_]
  rw [g]
  exact S.order D hue at_

/-- **One event** before the signal is read: the state goes on, or `l` leaves its base outwards. -/
theorem next (S : FitCocked r α c b b' X l l' i t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (hue : ∃ f f', Inner w.1.n (plc r α c t f).1 ∧ Inner w.1.n (plc r α c t f').1 ∧ w.1.col f ≠ w.1.col f')
    (wait : ¬ (plc r α c t l' = tgt r α c t l' ∧ tgt r α c t i = plc r α c t i)) : FitCocked r α c b b' X l l' i (t + 1) ∨ FitExit r α c b b' X l l' (t + 1) := by
  have D := O.duo
  have tm := S.team D
  have il : i ≠ l := fun h => S.mem.1 b (D.lead t).1 (by rw [h]; exact (D.lead t).2)
  have il' : i ≠ l' := fun h => S.mem.1 b' (D.lead' t).1 (by rw [h]; exact (D.lead' t).2)
  have ll : l' ≠ l := fun h => D.ne (by
    have h1 := D.lead' t
    rw [h] at h1
    exact (tm.lead_base (D.lead t) h1))
  have sg : signalFor w.1.col (plc r α c (t + 1)) b' X i = signalFor w.1.col (plc r α c t) b' X i := by
    unfold signalFor; rw [D.column (t + 1) S.mem.1]
  obtain ⟨j, hj⟩ := fit_event D t
  have mem := mem_next D S.mem
  obtain ⟨p, -, -, ⟨ip, -⟩, ⟨mp, -⟩, ep, -⟩ := S.pair D
  -- a look of any other robot than `i` at the signal, or of a follower or `l'` before it, changes nothing
  have quiet : r.Looks t j → i ≠ j → (j = l → plc r α c t l' = tgt r α c t l') → tgt r α c (t + 1) j = plc r α c t j := fun hl ij hjl => by
    obtain ⟨h0, -, hT⟩ := D.look hl
    by_cases at_ : plc r α c t l' = tgt r α c t l'
    · exact fit_still tm D.even (S.order D hue at_) (D.lead t) (D.lead' t) (fun β p hp => D.third hp) D.ne S.mem.1.foll S.mem.2 S.raise.1 (fun k ik hk => (S.rest k ik (inner_of tm hk)).2) (at_.trans S.aim) S.top.1 ij hT
    · rcases tm.foll_or j with h | ⟨β, h⟩
      · rw [(S.alone O ht at_).stay j ij (inner_of tm h), h0]
      · rcases D.third h with ⟨-, h⟩ | ⟨-, h⟩
        · exact absurd (hjl h) at_
        · subst h; exact absurd h0.symm at_
  -- everything but the robot `j` is as before
  have build : (rowOf w.1.col X i + 3 / 4 ≤ (plc r α c (t + 1) i).2 ∧ rowOf w.1.col X i + 3 / 4 ≤ (tgt r α c (t + 1) i).2) → ((plc r α c (t + 1) i).2 ≤ X - 1 ∧ (tgt r α c (t + 1) i).2 ≤ X - 1) →
      (∀ k, i ≠ k → Inner w.1.n (plc r α c t k).1 → tgt r α c (t + 1) k = plc r α c t k ∧ plc r α c (t + 1) k = plc r α c t k) →
      (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ plc r α c (t + 1) l' = onWay b' X (signalFor w.1.col (plc r α c t) b' X i) s) → tgt r α c (t + 1) l' = tgt r α c t l' → FitTop r α c b X l (t + 1) → FitCocked r α c b b' X l l' i (t + 1) :=
    fun h1 h2 h3 h4 h5 h6 => ⟨mem, h1, h2, fun k ik hk => by
      have hk := D.inner t hk
      obtain ⟨a, b⟩ := h3 k ik hk
      rw [a, b]; exact ⟨rfl, (S.rest k ik hk).2⟩, by rw [sg]; exact h4, by rw [sg, h5]; exact S.aim, h6⟩
  have same : ∀ k, k ≠ j → Inner w.1.n (plc r α c t k).1 → i ≠ k → tgt r α c (t + 1) k = plc r α c t k ∧ plc r α c (t + 1) k = plc r α c t k := fun k hk h ik => ⟨by rw [(hj k hk).2, (S.rest k ik h).1], (hj k hk).1⟩
  have ne_l : ∀ {k}, Inner w.1.n (plc r α c t k).1 → k ≠ l := fun hk h => hk b (D.lead t).1 (by rw [h]; exact (D.lead t).2)
  have ne_l' : ∀ {k}, Inner w.1.n (plc r α c t k).1 → k ≠ l' := fun hk h => hk b' (D.lead' t).1 (by rw [h]; exact (D.lead' t).2)
  have top : j ≠ l → FitTop r α c b X l (t + 1) := fun h => by
    unfold FitTop; rw [(hj l h.symm).1, (hj l h.symm).2]; exact S.top
  have old : j ≠ i → (rowOf w.1.col X i + 3 / 4 ≤ (plc r α c (t + 1) i).2 ∧ rowOf w.1.col X i + 3 / 4 ≤ (tgt r α c (t + 1) i).2) ∧ ((plc r α c (t + 1) i).2 ≤ X - 1 ∧ (tgt r α c (t + 1) i).2 ≤ X - 1) := fun h => by
    rw [(hj i h.symm).1, (hj i h.symm).2]; exact ⟨S.raise, S.ceil⟩
  have way : j ≠ l' → (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ plc r α c (t + 1) l' = onWay b' X (signalFor w.1.col (plc r α c t) b' X i) s) ∧ tgt r α c (t + 1) l' = tgt r α c t l' := fun h => by
    rw [(hj l' h.symm).1, (hj l' h.symm).2]; exact ⟨S.way, rfl⟩
  by_cases ji : j = i
  · subst ji
    refine .inl (build ⟨ge_next D S.raise.1 S.raise.2, ?_⟩ ⟨le_next D S.ceil.1 S.ceil.2, ?_⟩ (fun k ik hk => same k ik.symm hk ik) (way il').1 (way il').2 (top il))
    all_goals
      rcases D.one t j with ⟨-, -, -, -, e2⟩ | ⟨hl, h0, -, -⟩
      · rw [e2]; first | exact S.raise.2 | exact S.ceil.2
      · have h := S.look O n8 ht (fun h => wait ⟨h, h0⟩) hl
        first | exact h.1 | exact h.2
  by_cases jl : j = l
  · subst jl
    have go : FitTop r α c b X j (t + 1) → FitCocked r α c b b' X j l' i (t + 1) := build (old ji).1 (old ji).2 (fun k ik hk => same k (ne_l hk) hk ik) (way ll.symm).1 (way ll.symm).2
    rcases D.one t j with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, h0, e1, -⟩
    · rcases S.top.move D g0 e1 e2 with ⟨-, h⟩ | ⟨h1, h2, h3⟩
      · exact .inl (go h)
      · have h4 := rowOf_le w.1.col X p
        have pj := ne_l mp.1
        exact .inr ⟨h1, ⟨h2, h3⟩, by rw [(hj l' ll).1]; exact S.inn D, p, D.inner _ mp.1, by rw [(hj p pj).1]; linarith, by rw [(hj p pj).2, (S.rest p ip mp.1).1]; linarith⟩
    · refine .inl (go ⟨by rw [e1]; exact S.top.1, ?_⟩)
      by_cases at_ : plc r α c t l' = tgt r α c t l'
      · exact .inl (by rw [quiet hl (Ne.symm ji) (fun _ => at_), e1])
      · rw [e1]; exact S.look_top O ht at_ hl
  by_cases jl' : j = l'
  · subst jl'
    left
    have go := build (old ji).1 (old ji).2 (fun k ik hk => same k (ne_l' hk) hk ik)
    obtain ⟨s, s0, s1, h⟩ := S.way
    rcases D.one t j with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, h0, e1, -⟩
    · refine go ⟨s + γ * (1 - s), ?_, ?_, ?_⟩ e2 (top jl)
      · nlinarith [mul_nonneg g0 (sub_nonneg.2 s1)]
      · nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 s1)]
      · rw [e1, S.aim, h, ← mix_onWay, onWay_one]
    · exact go ⟨s, s0, s1, by rw [e1]; exact h⟩ (by rw [quiet hl (Ne.symm ji) fun h => absurd h jl, h0]) (top jl)
  · left
    refine build (old ji).1 (old ji).2 (fun k ik hk => ?_) (way jl').1 (way jl').2 (top jl)
    by_cases kj : k = j
    · subst kj
      rcases D.one t k with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, h0, e1, -⟩
      · rw [(S.rest k ik hk).1] at e1 e2
        exact ⟨e2, by rw [e1, mix_self]⟩
      · exact ⟨quiet hl ik fun h => absurd h jl, by rw [e1]⟩
    · exact same k kj hk ik

/-- **The start ends from this state**, if two followers have different colours. -/
theorem ends (S : FitCocked r α c b b' X l l' i t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hue : ∃ f f', Inner w.1.n (plc r α c t f).1 ∧ Inner w.1.n (plc r α c t f').1 ∧ w.1.col f ≠ w.1.col f') (hE : r.EpochsBetween (1 + (1 + (1 + (N + 2)))) t T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨u₂, ⟨u₂', E', hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u₂' ≤ u₂ := hu'
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, -, v4, v5⟩ := SevenLooseCut.next_look D E l'
  obtain ⟨q, q1, q2, q3, -, -⟩ := SevenLooseCut.next_look D E' i
  have hues : ∀ τ, ∃ f f', Inner w.1.n (plc r α c τ f).1 ∧ Inner w.1.n (plc r α c τ f').1 ∧ w.1.col f ≠ w.1.col f' := fun τ => by
    obtain ⟨f, f', h, h', hc⟩ := hue
    exact ⟨f, f', D.inner _ h, D.inner _ h', hc⟩
  have stop : ∀ {τ}, τ ≤ u₂ → FitCocked r α c b b' X l l' i τ → ¬ (plc r α c τ l' = tgt r α c τ l' ∧ tgt r α c τ i = plc r α c τ i) := fun h S h' =>
    (S.shadow D (hues _) h'.1 h'.2).ends O hH hN (epochs_earlier h hE)
  have main : ∀ τ, t ≤ τ → τ ≤ q → FitCocked r α c b b' X l l' i τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih =>
      intro h
      have S' := ih (by omega)
      exact (S'.next O n8 (by omega) (hues τ) (stop (by omega) S')).resolve_right fun F => F.ends O hH hN (epochs_earlier (by omega) (epochs_fewer hE (by omega)))
  have held : ∀ τ, v ≤ τ → τ ≤ q → plc r α c τ l' = tgt r α c τ l' := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => by rw [v4, v5]
    | succ τ hτ ih =>
      intro h
      have i1 := ih (by omega)
      have S₁ := main τ (by omega) (by omega)
      have S₂ := main (τ + 1) (by omega) h
      have sg : signalFor w.1.col (plc r α c (τ + 1)) b' X i = signalFor w.1.col (plc r α c τ) b' X i := by
        unfold signalFor; rw [D.column (τ + 1) S₁.mem.1]
      rw [S₂.aim, sg, ← S₁.aim, ← i1]
      rcases D.one τ l' with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1, ← i1, mix_self]
      · rw [e1]
  exact stop (by omega) (main q (by omega) le_rfl) ⟨held q (by omega) le_rfl, (D.look q3).1⟩

end FitCocked

end event

/-! ## 3. The first last step -/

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
open SevenLastHomeInTop (Perch)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInPerchThree (Shallow Fallen PerchLeft)
open SevenLastHomeInCrestEight (lostEpochs)
open SevenLastHomeInDrift (Primed)

open SevenLastHomeInSnare (CanFit Noose InSnare HomeSnare snare_way over_or_homeSnare)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' i : Fin w.1.n} {a : Fin w.1.m} {s t T N J : ℕ} {H X : ℝ}

/-- **What this file closes**, a condition on the state at `t`: `l` is at `(b, X)`, where it stays or from where it aims outwards on the height `X`; every follower beside `i` rests on its row for `X`; and two followers have different colours. -/
def FitTight (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l i : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  FitTop r α c b X l t ∧ (∀ k, i ≠ k → Inner w.1.n (plc r α c t k).1 → tgt r α c t k = plc r α c t k ∧ (plc r α c t k).2 = rowOf w.1.col X k) ∧
    ∃ f f', Inner w.1.n (plc r α c t f).1 ∧ Inner w.1.n (plc r α c t f').1 ∧ w.1.col f ≠ w.1.col f'

/-- **From `Primed` the start ends in time, if the state is `FitTight`**: the right call of the misreader comes, and it ends the start, or `l` leaves its base before.  Every even `n ≥ 8`. -/
theorem fitTight_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (1 + (1 + (1 + (N + 2)))) t T)
    (home' : (plc r α c t l').1 = b') (hc : r.Looks t i) (V : Views w.1.col (plc r α c t) i a X) (hi : i ∈ halfOf (plc r α c t) b')
    (high : 3 / 4 ≤ gap w.1.col (plc r α c t) X i) (Q : Primed r α c b' l' i X t) (F : FitTight r α c b l i X t) : False := by
  have D := O.duo
  obtain ⟨top, rest, hue⟩ := F
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [top.1, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have still : tgt r α c t i = plc r α c t i := (D.look hc).1
  have own := (abs_le.1 V.own.1).2
  have a1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
  unfold row at own
  unfold gap at high
  have S : FitCocked r α c b b' X l l' i t :=
    ⟨⟨inner_of tm (mem_half.1 hi).1, (mem_half.1 hi).2⟩, ⟨by linarith, by rw [still]; linarith⟩, ⟨by linarith, by rw [still]; linarith⟩, rest,
      ⟨0, le_rfl, zero_le_one, by rw [onWay_zero]; exact Prod.ext home' Q.1⟩, Q.2.1, top⟩
  exact S.ends O n8 hH hN hue hE

/-- **What is taken out is not over yet**: both leaders on their base columns, `l'` at the height `X` with its target strictly inside, and a follower `i` that rests `3/4` or more above its row for `X` and under `X`. -/
theorem fitTight_not_over (D : Duo r α c e b b' l l') (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (top : (plc r α c t l').2 = X) (inw : offs b' (tgt r α c t l').1 < 0)
    (hi : Inner w.1.n (plc r α c t i).1) (own : Own b' (plc r α c t i).1) (high : 3 / 4 ≤ gap w.1.col (plc r α c t) X i) (ceil : (plc r α c t i).2 < X) : ¬ Over r α c t := by
  have o : offs b (plc r α c t l).1 = 0 := by rw [home, offs_base D.b0]
  have o' : offs b' (plc r α c t l').1 = 0 := by rw [home', offs_base D.b0']
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D o.le o'.le
  have ne : (tgt r α c t l').1 ≠ b' := fun h => by rw [h, offs_base D.b0'] at inw; exact lt_irrefl _ inw
  unfold gap at high
  rintro (k | k | ⟨Z, k1, -⟩)
  · obtain ⟨-, -, Ξ, S | F⟩ := k.1
    · obtain ⟨f', hf', hown', s₁, -, -, -, -, -, hx', -⟩ := S.lead b' l' (D.lead' t)
      obtain rfl : X = Ξ := top.symm.trans (snare_way tm D.even (D.lead' t).1 hf' hown' home' hx')
      rcases (S.foll i hi.foll).2 with ⟨-, h | h⟩ | ⟨-, -, -, β, p, hp, op, h, -⟩
      · exact absurd h ceil.ne
      · have h : (plc r α c t i).2 = rowOf w.1.col X i := h
        linarith
      · obtain rfl : β = b' := own_unique hp.1 (D.lead' t).1 (tm.onCol hi.foll) op own
        obtain rfl := tm.lead_one hp (D.lead' t)
        have h1 := (SevenRowGroups.sig_point (Ξ := X) D.n5 D.even hp.1 (tm.onCol hi.foll) own hi.foll (rk_pos (mem_palette w.1.col i)) (rk_le (palette w.1.col) (w.1.col i))).1
        have h2 : offs β (plc r α c t p).1 < 0 := by
          have h : plc r α c t p = signalFor w.1.col (plc r α c t) β X i := h
          rw [h]; exact h1
        linarith
    · rcases F.lead b' l' (D.lead' t) with ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨rows, ⟨f, hf, hown, s₀, -, -, -, -, hx, -⟩ | ⟨-, -, h, -⟩⟩
      · exact ne ((congrArg Prod.fst h).trans home')
      · exact ne ((congrArg Prod.fst h).trans home')
      · exact ne h
      · have h2 := snare_way tm D.even (D.lead' t).1 hf hown home' hx
        have h3 : (plc r α c t i).2 = rowOf w.1.col Ξ i := (rows i hi.foll).1
        rw [h3, ← h2, top] at high; linarith
      · exact ne h
  · have h1 : offs b' (plc r α c t l').1 = 2 / 5 := (k b' l' (D.lead' t)).1.1
    rw [o'] at h1; norm_num at h1
  · obtain ⟨z, hz, β, hβ, hw, off⟩ := k1.2.2
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hz
    have hp : Leads (plc r α c t) β p := ⟨hβ, hw⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [off home, off home']

/-- **What is left beside `CanFit`**, a condition on the state at `t`: `l` is not at `(b, X)`; or it is there and has another target than its place or a point outside on the height `X`; or some follower beside `i` does not rest on its row for `X`; or all followers have one colour. -/
def FitLoose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l i : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  plc r α c t l ≠ (b, X) ∨ (tgt r α c t l ≠ plc r α c t l ∧ (offs b (tgt r α c t l).1 ≤ 0 ∨ (tgt r α c t l).2 ≠ X)) ∨
    (∃ k, i ≠ k ∧ Inner w.1.n (plc r α c t k).1 ∧ (tgt r α c t k ≠ plc r α c t k ∨ (plc r α c t k).2 ≠ rowOf w.1.col X k)) ∨
    ∀ f f', Inner w.1.n (plc r α c t f).1 → Inner w.1.n (plc r α c t f').1 → w.1.col f = w.1.col f'

/-- The two conditions exclude each other, and one of them holds. -/
theorem fitLoose_iff : FitLoose r α c b l i X t ↔ ¬ FitTight r α c b l i X t := by
  unfold FitLoose FitTight FitTop
  constructor
  · rintro h ⟨⟨h1, h2⟩, h3, f, f', hf, hf', h4⟩
    rcases h with h | ⟨h, h'⟩ | ⟨k, ik, hk, h⟩ | h
    · exact h h1
    · obtain ⟨h5, h6⟩ := h2.resolve_left h
      rcases h' with h' | h'
      · linarith
      · exact h' h6
    · obtain ⟨h5, h6⟩ := h3 k ik hk
      exact h.elim (fun h => h h5) fun h => h h6
    · exact h4 (h f f' hf hf')
  · intro h
    by_contra h'
    push Not at h'
    obtain ⟨h1, h2, h3, h4⟩ := h'
    refine h ⟨⟨h1, or_iff_not_imp_left.2 h2⟩, h3, h4⟩

/-- **What is left of `Noose`**: in case (1) moreover the state is `FitLoose`. -/
def FitNoose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  ∃ i a j, SevenLooseCut.Called r α c t i ∧ Views w.1.col (plc r α c t) i a X ∧ a ≠ w.1.col i ∧ j ∈ halfOf (plc r α c t) b' ∧ 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j ∧
    (∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f = 0) ∧ 3 / 4 ≤ gap w.1.col (plc r α c t) X i ∧ (plc r α c t l').2 = X ∧
    ((i = j ∧ SevenLastHomeInLure.Ready r α c b' b l' l i X t ∧ CanFit r α c b l X t ∧ FitLoose r α c b l i X t) ∨
      (i ∈ halfOf (plc r α c t) b ∧ SevenLastHomeInLure.Ready r α c b b' l l' i X t ∧ offs b (tgt r α c t l).1 < 0 ∧ (plc r α c t l).2 = (plc r α c t l').2 ∧
        (Shallow r α c b' j (plc r α c t l').2 t ∨
          ∃ f g, f ∈ halfOf (plc r α c t) b' ∧ g ∈ halfOf (plc r α c t) b' ∧ f ≠ j ∧ g ≠ j ∧ ∃ u v, r.Epoch t u ∧ t < v ∧ v < u ∧ Fallen r α c b b' l l' j f g (plc r α c t l').2 v)))

/-- It is a part of `Noose`. -/
theorem FitNoose.noose (h : FitNoose r α c b b' l l' X t) : Noose r α c b b' l l' X t := by
  obtain ⟨i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ := h
  exact ⟨i, a, j, h1, h2, h3, h4, h5, h6, h7, h8, h.imp (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) id⟩

/-- **`Noose` leads in time to the end of the start, or it is `FitNoose`.** -/
theorem over_or_fitNoose (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (1 + (1 + (1 + (N + 2)))) t T) (home' : (plc r α c t l').1 = b') (h : Noose r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ FitNoose r α c b b' l l' X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  refine .inr ?_
  obtain ⟨i, a, j, h1, V, ne, hj, up, oth, h7, h8, h⟩ := h
  exact ⟨i, a, j, h1, V, ne, hj, up, oth, h7, h8, h.imp (fun ⟨ij, Q, C⟩ => ⟨ij, Q, C, fitLoose_iff.2 fun F => fitTight_ends O n8 hH hN hE home' h1.2.1 V (by rw [ij]; exact hj) h7 Q.1 F⟩) id⟩

/-! ## 4. The joined statements -/

/-- `InSnare` with `FitNoose` in place of `Noose`. -/
structure InFit (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InSnare r α c b b' l l' X t
  why : (Foreign r α c X t ∧ Crest r α c b' l' X t ∧ FitNoose r α c b b' l l' X t) ∨
    (¬ Foreign r α c X t ∧ 3 ≤ (palette w.1.col).card ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchLeft r α c b b' l l' j X t)

/-- **`InSnare` leads in time to the end of the start, or it is `InFit`.** -/
theorem over_or_inFit (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (1 + (1 + (1 + (N + 2)))) t T) (home' : (plc r α c t l').1 = b') (h : InSnare r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ InFit r α c b b' l l' X t := by
  rcases h.why with ⟨hf, hC, hS⟩ | h'
  · exact (over_or_fitNoose D n8 hF hH hN hE home' hS).imp id fun h1 => ⟨h, .inl ⟨hf, hC, h1⟩⟩
  · exact .inr ⟨h, .inr h'⟩

/-- `HomeSnare` with its second part cut down to `InFit`; `OutRest` is untouched. -/
def HomeFit (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InFit r α c b b' l l' X t)

/-- It is a part of `HomeSnare`. -/
theorem HomeFit.snare (h : HomeFit r α c b b' l l' t) : HomeSnare r α c b b' l l' t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp id fun h => h.old⟩

/-- **Case B with both leaders on their base columns, at least eight robots: over in time, or `HomeFit` for one order of the two leaders.** -/
theorem over_or_homeFit (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomeFit r α c b b' l l' t ∨ HomeFit r α c b' b l' l t := by
  have E : r.EpochsBetween (1 + (1 + (1 + (N + 2)))) t T := epochs_fewer hE (by
    unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs SevenLastHomeFar.outEpochs SevenLastAloneAfter.darkEpochs; omega)
  rcases over_or_homeSnare D n8 hF hH hN hJ K st first St home home' off hE with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, .inl h⟩)
  · exact (over_or_inFit D n8 hF hH hN E home' h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact .inr (.inr ⟨X, R, .inl h⟩)
  · exact (over_or_inFit D.symm n8 hF hH.symm hN E home h).imp id fun h => .inr ⟨X, R, .inr h⟩

end time

end SevenLastHomeInFit

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
