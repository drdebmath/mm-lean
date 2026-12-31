module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutFalse

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: what follows `Halfway`, a sent follower between the rows

Hub task 7864, after 7845 (`SevenLastHomeOutFalse.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not
the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: after `Halfway` the start is over in time if some follower has the colour of `l`; so it is with exactly two colours, if the
followers have both.  In the other case the two leaders share a colour that no follower has, and what is left is a condition on one state, `Lift`.  `Lift` is not shown to end, nor shown to be impossible.

## Results

1. **`halfway_ends`**, item (1) if some follower has the colour of `l`: from `Halfway` the start is over in time, whatever the scheduler does.  `drop_ends`: so it is from `Drop`, the state before the false start.
2. **`two_colours_end`**, item (2) in full: exactly two colours, followers of both.  (If all followers have one colour, there is no `Falsely`, which asks for followers of two colours, so `Halfway` is not a residual there.)
3. **`halfway_or_lift`**, any colours: from `Halfway` the start is over in time, or some later state is `Lift`: the leaders share a colour that no follower has (`Apart`); both are on their base columns and not above `H`; one of them looks and has a final
   view for a height `Z > H`; and every follower is *exactly* on its row under `Z`.
4. **`over_or_outLift`, `over_or_homeLift`**, item (3) up to `Lift`: the residual of case B with both leaders home, with `Halfway` replaced by a false start, `Halfway` and `Lift`, in this order and on one height.  `OutLift.only`: if some follower has
   the colour of `l`, only `Called` is left, which is another task.

## Why

* **Some follower rests on `H` for ever** (`crew_of`, `Kept.read`).  At `Halfway` all followers of the half of `l` but one have one colour (`Halfway.one`), and there are at least three.  Either three of them have one colour: then the middle one, `g`, has a
  follower of its colour closer to `b` and one closer to `b'`, so it is never the closest one and gives no last signal.  Or two of one colour, `g` and `g'`, stand beside a third one of another colour: then all three are within `1/4` of `H`, so only the
  third one can read a final phase, and `g`, `g'` do not move.  In both cases the row of the colour of `g` is `H` under every final reading.
* **No leader gets above `H`** (`Kept.good`, `final_descend`).  Once `l` is below `H`, no good view is a service, since `g` rests on `H` and `l` is not inside.  A final view has both leaders on their base columns.  If each colour occurs among the
  followers, it never raises a leader: a leader with a full call goes to its row, and it is on or above this row; else it stays.  Each colour occurs among the followers if that of `l` does, since each colour is on two robots.
* **The end** (`Kept.count`).  A bad look lowers a leader by a least move or sends it outside, and a leader outside or deep ends the start.  So there are few bad looks, and between them is a long stretch with final views only, which ends the start
  (`SevenSeenService.over_of_final`).  This is the potential of `SevenLastHomeStrip.Tame.ends`.
* **Why `Apart` is left.**  A final view under `Apart` sends a leader to `(b, Z)`, above `H` (rule `CallStep`: the other leader has a colour that no follower has).  Then a leader can pass `H` on its column while the other one is at home, and `Kept` is lost.

This agrees with the hint of the task (one other reading, at the level `H + k + 1/2`, `k` the rank of the colour on `H`): `Kept.read` and `Kept.final` prove it, and place what is left in the teams with `Apart`.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Eight* is
`n8 : 8 ≤ n`.  *Colours* is `hu : Hues` (two followers have different colours).  *Hue* is `hue` (some follower has the colour of `l`).  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`);
*Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` to `t`).  *Home* is `home`, `home'` (both leaders on their base columns), *Read* is `R : Reads` at `t`.  *Crew* is `K : Crew`,
*Kept* is `S : Kept`, both for `g`, `g'`.  *None* is `no` (the state is not `Lift`).  *Team* is `tm : Team` (no leader outside).  `hE` is the number of epochs, given in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeLift`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomeLift` for one of the two leaders; `liftEpochs` |
| **`over_or_outLift`** | Duo, Eight, Bounds, Rooted, `hE`, Home, Read, `h : OutLeft` | PROVED: over in time, or `OutLift`; `liftEpochs` |
| **`OutLift.only`** | `h : OutLift`, Hue | PROVED: only `Called` is left |
| `lift_of_called` | Open (no `ht`), Eight, Low, `h : OutCalled` up to `T₁`, `hE` from `T₁` | PROVED: `OutLift`; `dropEpochs` |
| `falsely_or_lift` | Open (no `ht`), Eight, Low, `h : Falsely` at `σ`, `hE` from `σ` | PROVED: the half of `l` is not `Mixed`, and a `FalseStart`, `Halfway`, `Lift`; `dropEpochs` |
| **`two_colours_end`** (item 2) | Open (no `ht`), Eight, `h2` (exactly two colours), Colours, Low, `hD : Drop` at `s`, `hE` | PROVED: contradiction, so over in time; `dropEpochs` |
| **`drop_ends`** | Open (no `ht`), Eight, Colours, Hue, Low, `hD : Drop` at `s`, `hE` | PROVED: contradiction, so over in time; `dropEpochs` |
| `drop_or_lift` | Open (no `ht`), Eight, Colours, Low, `hD : Drop` at `s`, `hE` | PROVED: a `FalseStart`, `Halfway` after it, `Lift` after that; `dropEpochs` |
| **`halfway_ends`** (item 1 under Hue) | `S : Halfway` at `s`, Open (no `ht`), Eight, Colours, Hue, Low, `hE` | PROVED: contradiction, so over in time; `keptEpochs` |
| **`halfway_or_lift`** | `S : Halfway` at `s`, Open (no `ht`), Eight, Colours, Low, `hE` | PROVED: `Lift` at some `u`; `keptEpochs` |
| `Kept.ends` | Kept, Open (no `ht`), Eight, Crew, Low, `hE` | PROVED: `Lift` at some `u`; `keptEpochs` |
| `Kept.count` | Eight, Open (no `ht`), Crew, `hB0`, `hR` (the bound `B` on the heights of the leaders, up to `T`), `hN`, `no` (no `Lift` from `v₀` to `T`), Kept and `l` below `H` at `s ≥ v₀`, a bound on the potentials, epochs | PROVED: contradiction |
| `Kept.keep` | Kept, Open, Crew, None, `lo` (`l` below `H`), `b0`, `hp`, `h` (the target of `p` is not outside), `good` (if `p` looks, its view is good) | PROVED, one event |
| `Kept.next` | Kept, Open, Crew, None | PROVED, one event |
| `Kept.look_foll` | Kept, Open, Crew, `hi`, `hl` (a follower looks) | PROVED, one look |
| `Kept.good` | Kept, Open, Crew, None, `hp`, `hl`, `hS` (a leader looks and has a good view) | PROVED, one look |
| `Kept.lift` | Kept, Duo, Crew, `A : Apart`, `z` (`l` is not outside), Team, `hp`, `hl`, `ha`, `hF` (a leader looks, with a final view) | PROVED: `Lift`, one state |
| `Kept.no_home` | Kept, Duo, Crew | PROVED: no homecoming, one state |
| `Kept.final` | Kept, Duo, Crew, `z`, Team, `hp`, `hF` (a final view of a leader) | PROVED, one state |
| `Kept.read` | Kept, Duo, Crew, Team, `V : Views` (a final reading by the follower `i`) | PROVED, one state |
| `kept_of` | `S : Served`, Duo, Colours, Home, Crew | PROVED, one state |
| `crew_of` | Duo, Eight, Team, `one` (all followers of the half of `l` but one have one colour) | PROVED |
| `Middle.closer` | Duo, Team, `hg` (`g` in the half of `l`), `M : Middle`, `hp` | PROVED |
| `Apart.three` | `h : Apart`, Colours | PROVED: at least three colours |
| `all_or_apart` | Duo | PROVED: each colour occurs among the followers, or `Apart` |
| `all_of_two` | `h2`, Colours | PROVED |
| `final_descend` | `tm : Team`, `even`, `hP` (each colour occurs among the followers), `hp`, `hT`, `hH`, `hW` (no homecoming, no complete break), `inn` (no leader outside), `hc`, `hF`, `hl`, `hx` (a final view of a leader on its base column) | PROVED, one look; the argument is that of `SevenLastHomeStrip.Pane.descend` |
| `dist_sum`, `out_mix` | as stated | PROVED: numbers |
| `InHalf`, `Middle`, `Crew`, `Kept`, `Apart`, `Lift`, `OutLift`, `HomeLift`, `keptEpochs`, `dropEpochs`, `liftEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.

**Not covered here.**

* **`Lift`**: what follows it, and whether it occurs.  Neither a state nor a run with it is given, nor a proof that there is none.  It needs `Apart`, so at least three colours (`Apart.three`); item (1) is open there, and item (3) with it.
* **`Called`**, with an old target of a follower or of `l`: taken over from `SevenLastHomeOutBack.lean` as it is; it is its own task.
* Whether `Halfway` occurs is not settled for any colours; here it is only shown to end under Hue.  The history of a sent follower (that `l'` called it to a signal) is not recorded, so `Halfway` and `Lift` may admit states that no run reaches.
* That `OutLift` is strictly smaller than `SevenLastHomeOutFalse.OutHalf` is not proved; it contains `OutCalled` as a part (`OutLift.called`).  Whether `OutLift` occurs at a first last step is not known.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.  If the targets of both leaders are off their base columns, `HomeLift` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns).
* **`n = 6`**, odd teams, case A2.1.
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

namespace SevenLastHomeOutHalfway

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenSeenInside (seenBy)
open SevenSeenOver (lev_gap)
open SevenSeenService (halfOf mem_half SeesFinal)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj offs_end)
open SevenLastFalls (Views rk_close)
open SevenLastHomeOld (not_out in_of_snd)
open SevenLastHomeWide (height)
open SevenLastHomeFew (hull)
open SevenLastHomeStrip (Reads pot pot_drop pot_end all_hues)
open SevenLastHomeJoin (OutLeft)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo Hues Two Drop FalseStart)
open SevenLastHomeOutBack (Falsely OutCalled)
open SevenLastHomeOutFalse (Served Halfway Mixed Sent gap_final falseEpochs drop_or_halfway mixed_ends)

/-! ## 1. One final view of a leader -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {β ρ Z : ℝ} {p : Fin n} {z : ℝ × ℝ} {c : Fin m}

/-- **A final view never raises a leader on its base column**, if each colour occurs among the followers.  (`SevenLastHomeStrip.Pane.descend` with the final view given, and with no condition on the places of the followers or on the
colours of a half.) -/
theorem final_descend (tm : Team x col e) (even : ¬ Odd n) (hP : ∀ a ∈ palette col, ∃ f, Inner n (x f).1 ∧ col f = a) (hp : Leads x β p) (hT : Turn col x p ρ z) (hH : ¬ ∃ H, HomeX x H)
    (hW : ¬ ∃ H, WaitX x H) (inn : ∀ β p, Leads x β p → ¬ Outside β (x p).1) (hc : c ∈ palette col) (hF : InFinal n (palette col) (seenBy col x p c) Z) (hl : ∃ f, Foll n (x f).1 ∧ gap col x Z f = 0)
    (hx : (x p).1 = β) : z.1 = β ∧ z.2 ≤ (x p).2 := by
  have pl := SevenSeenOver.home_place tm (fun f hf => ne_of tm hf hp) hF hp hx
  simp only [↓reduceIte] at pl
  obtain ⟨f₀, i0, c0⟩ := hP c hc
  have n0 := ne_of tm i0.foll hp
  obtain ⟨zt, s, s0, s1, ez, -, h⟩ := SevenSeenOver.lead_go tm even hp hT hH hW inn hc hF hl
  have h1 : zt.1 = β ∧ zt.2 ≤ (x p).2 := by
    rcases h with ⟨h | ⟨β', q, hq, hne, hall⟩, -⟩ | ⟨-, hz, ⟨f, hf, hfu, h⟩ | ⟨hno, ⟨h, -⟩ | ⟨h, hk⟩⟩⟩
    · exact absurd hx h
    · obtain ⟨f, hf, hfc⟩ := hP _ (mem_palette col q)
      exact absurd hfc (hall f hf.foll)
    · refine ⟨hz, ?_⟩
      have hg : gap col x Z f ≠ 0 := by rcases hfu with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
      obtain ⟨β', q, hq, hcq, -, hdir⟩ := SevenSeenInside.final_off hF (inner_of tm hf) (ne_of tm hf hp) (fun h => hg (by rw [← lev_gap, h, sub_self]))
      have elv := lev_gap (col := col) (x := x) (i := f) (Ξ := Z)
      have hb : β = β' := by
        by_contra hne
        have bb := SevenLastHomeWide.bases even hq.1 hp.1 (Ne.symm hne)
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hfu with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact hne (own_unique hp.1 hq.1 (tm.onCol hf) h3 h2)
        · linarith
        · linarith
        · have h2 : ¬ 0 ≤ (x f).1 * β' := h2
          have h3 : ¬ 0 ≤ (x f).1 * β := h3
          rw [bb, mul_neg] at h3
          linarith [not_le.1 h2, not_le.1 h3]
      subst hb
      rw [ite_eq_left (tm.lead_one hq hp)] at hcq
      have ezt : zt.2 = row Z (rk (palette col) c) := by rw [h, hcq]; rfl
      rcases pl with ⟨h2, -⟩ | h2 | ⟨h2, -⟩ | ⟨h2, -⟩
      · rw [ezt, h2]
      · rw [h, h2]; linarith [rowOf_le col Z f]
      · rw [ezt]; exact h2
      · exact absurd ((ite_eq_right n0).trans c0) (h2 f₀ i0.foll)
    · rw [h]; exact ⟨hx, le_rfl⟩
    · refine ⟨hz, ?_⟩
      rcases pl with ⟨h2, -⟩ | h2 | ⟨-, -, f, hf, -, hcall, hoff⟩ | ⟨h2, -⟩
      · exact absurd h2 (hk _ (rk_pos hc) (rk_le _ _))
      · rw [h, h2]
      · exfalso
        have e1 : (if f = p then c else col f) = col f := ite_eq_right (ne_of tm hf hp)
        rw [e1] at hoff hcall
        have hoff : |gap col x Z f| = 1 / 4 := hoff
        obtain ⟨-, -, ⟨h, h'⟩ | ⟨h, h'⟩⟩ := hcall
        · have h : gap col x Z f < 0 := h
          rw [abs_of_neg h] at hoff
          exact hno ⟨f, hf, .inl ⟨h', by linarith⟩⟩
        · have h : 0 < gap col x Z f := h
          rw [abs_of_pos h] at hoff
          exact hno ⟨f, hf, .inr ⟨h', hoff⟩⟩
      · exact absurd ((ite_eq_right n0).trans c0) (h2 f₀ i0.foll)
  rw [ez]
  unfold partWay
  dsimp only
  refine ⟨by rw [h1.1, hx]; ring, by nlinarith [h1.2]⟩

/-- The distances of a column from the two end bases add up to the width. -/
theorem dist_sum {b b' u : ℝ} (ho : ¬ Odd n) (h1 : Base n b) (h2 : Base n b') (ne : b ≠ b') (hu : OnCol n u) : |u - b| + |u - b'| = 2 * half n := by
  obtain ⟨u1, u2⟩ := abs_le.1 (onCol_abs hu)
  rw [SevenLastHomeWide.bases ho h1 h2 ne]
  rcases (base_even ho).1 h1 with rfl | rfl
  · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring

end static

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g g' f i j p : Fin w.1.n}
  {s t σ τ T T₁ N J : ℕ} {H B X Z β : ℝ} {a : Fin w.1.m}

/-! ## 2. Two followers that never move -/

/-- `j` is a follower of the half with base `b`. -/
def InHalf (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (j : Fin w.1.n) : Prop := Fo r α c j ∧ Own b (plc r α c 0 j).1

/-- `g` has a follower of its own colour and half on each side, so it is never the closest one of its colour. -/
def Middle (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (g : Fin w.1.n) : Prop :=
  ∃ h h', (InHalf r α c b h ∧ w.1.col h = w.1.col g) ∧ (InHalf r α c b h' ∧ w.1.col h' = w.1.col g) ∧
    |(plc r α c 0 h).1 - b| < |(plc r α c 0 g).1 - b| ∧ |(plc r α c 0 g).1 - b| < |(plc r α c 0 h').1 - b|

/-- **What is fixed in the run**: `g`, `g'` in the half of `l`; they are one robot, which is `Middle`, or two of one colour beside a third follower of the half with another colour. -/
structure Crew (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (g g' : Fin w.1.n) : Prop where
  mg : InHalf r α c b g
  mg' : InHalf r α c b g'
  kind : (g' = g ∧ Middle r α c b g) ∨ (g ≠ g' ∧ w.1.col g' = w.1.col g ∧ ∃ i, InHalf r α c b i ∧ w.1.col i ≠ w.1.col g)

/-- **A `Crew` exists** if all followers of the half but one have one colour, `n ≥ 8`. -/
theorem crew_of (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (tm : Team (plc r α c t) w.1.col e)
    (one : ∃ i, ∀ f f', f ≠ i → f' ≠ i → Fo r α c f → Fo r α c f' → Own b (plc r α c 0 f).1 → Own b (plc r α c 0 f').1 → w.1.col f = w.1.col f') : ∃ g g', Crew r α c b g g' := by
  obtain ⟨i, one⟩ := one
  have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
  obtain ⟨p, hp, q, hq, k, hk, pq, pk, qk⟩ := Finset.two_lt_card.1 (by omega : 2 < (halfOf (plc r α c t) b).card)
  have get : ∀ {j}, j ∈ halfOf (plc r α c t) b → InHalf r α c b j := fun {j} hj => by
    obtain ⟨k3, k4⟩ := mem_half.1 hj
    have k5 := inner_of tm k3
    exact ⟨D.inner 0 k5, by rw [D.column 0 k5]; exact k4⟩
  have hp := get hp
  have hq := get hq
  have hk := get hk
  have mid : ∀ {p q k}, InHalf r α c b p → InHalf r α c b q → InHalf r α c b k → w.1.col p = w.1.col q → w.1.col k = w.1.col q →
      |(plc r α c 0 p).1 - b| < |(plc r α c 0 q).1 - b| → |(plc r α c 0 q).1 - b| < |(plc r α c 0 k).1 - b| → ∃ g g', Crew r α c b g g' := fun {p q k} hp hq hk c1 c2 d1 d2 =>
    ⟨q, q, hq, hq, .inl ⟨rfl, p, k, ⟨hp, c1⟩, ⟨hk, c2⟩, d1, d2⟩⟩
  have dne : ∀ {u v}, InHalf r α c b u → InHalf r α c b v → u ≠ v → |(plc r α c 0 u).1 - b| ≠ |(plc r α c 0 v).1 - b| := fun {u v} hu hv uv h => by
    have hu' := (D.inner t hu.1).foll
    have hv' := (D.inner t hv.1).foll
    have e1 := D.column t hu.1
    have e2 := D.column t hv.1
    rw [← e1, ← e2] at h
    exact uv (tm.foll_inj hu' hv' (dist_one D.even (D.lead 0).1 (tm.onCol hu') (tm.onCol hv') h))
  by_cases same : w.1.col p = w.1.col q ∧ w.1.col q = w.1.col k
  · obtain ⟨c1, c2⟩ := same
    rcases lt_or_gt_of_ne (dne hp hq pq) with a1 | a1 <;> rcases lt_or_gt_of_ne (dne hp hk pk) with a2 | a2 <;> rcases lt_or_gt_of_ne (dne hq hk qk) with a3 | a3
    · exact mid hp hq hk c1 c2.symm a1 a3
    · exact mid hp hk hq (c1.trans c2) c2 a2 a3
    · exact (lt_asymm (a1.trans a3) a2).elim
    · exact mid hk hp hq (c1.trans c2).symm c1.symm a2 a1
    · exact mid hq hp hk c1.symm (c1.trans c2).symm a1 a2
    · exact (lt_asymm (a3.trans a1) a2).elim
    · exact mid hq hk hp c2 (c1.trans c2) a3 a2
    · exact mid hk hq hp c2.symm c1 a3 a1
  · have o1 : p ≠ i → q ≠ i → w.1.col p = w.1.col q := fun h h' => one p q h h' hp.1 hq.1 hp.2 hq.2
    have o2 : p ≠ i → k ≠ i → w.1.col p = w.1.col k := fun h h' => one p k h h' hp.1 hk.1 hp.2 hk.2
    have o3 : q ≠ i → k ≠ i → w.1.col q = w.1.col k := fun h h' => one q k h h' hq.1 hk.1 hq.2 hk.2
    by_cases ip : p = i
    · have c1 := o3 (fun h => pq (ip.trans h.symm)) fun h => pk (ip.trans h.symm)
      exact ⟨q, k, hq, hk, .inr ⟨qk, c1.symm, p, hp, fun h => same ⟨h, c1⟩⟩⟩
    by_cases iq : q = i
    · have c1 := o2 ip fun h => qk (iq.trans h.symm)
      exact ⟨p, k, hp, hk, .inr ⟨pk, c1.symm, q, hq, fun h => same ⟨h.symm, h.trans c1⟩⟩⟩
    · have c1 := o1 ip iq
      refine ⟨p, q, hp, hq, .inr ⟨pq, c1.symm, k, hk, fun h => same ⟨c1, (h.trans c1).symm⟩⟩⟩

/-- `Middle`: for each leader some follower of the colour of `g` in its half is closer than `g`. -/
theorem Middle.closer (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hg : InHalf r α c b g) (M : Middle r α c b g) (hp : Leads (plc r α c t) β p) :
    ∃ h, InHalf r α c b h ∧ w.1.col h = w.1.col g ∧ |(plc r α c t h).1 - β| < |(plc r α c t g).1 - β| := by
  obtain ⟨h, h', ⟨m1, c1⟩, ⟨m2, c2⟩, d1, d2⟩ := M
  rw [← D.column t m1.1, ← D.column t hg.1] at d1
  rw [← D.column t m2.1, ← D.column t hg.1] at d2
  rcases D.third hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact ⟨h, m1, c1, d1⟩
  · have s1 := dist_sum D.even (D.lead 0).1 (D.lead' 0).1 D.ne (tm.onCol (D.inner t hg.1).foll)
    have s2 := dist_sum D.even (D.lead 0).1 (D.lead' 0).1 D.ne (tm.onCol (D.inner t m2.1).foll)
    exact ⟨h', m2, c2, by linarith⟩

/-- **The two leaders have one colour, and no follower has it.** -/
def Apart (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) : Prop := w.1.col l = w.1.col l' ∧ ∀ f, Fo r α c f → w.1.col f ≠ w.1.col l

/-- Each colour occurs among the followers, or the leaders are `Apart`. -/
theorem all_or_apart (D : Duo r α c e b b' l l') : (∀ a ∈ palette w.1.col, ∃ f, Fo r α c f ∧ w.1.col f = a) ∨ Apart r α c l l' := by
  by_cases h : ∃ f, Fo r α c f ∧ w.1.col f = w.1.col l
  · exact .inl (all_hues (t := 0) D h)
  push Not at h
  refine .inr ⟨?_, h⟩
  obtain ⟨k, k1, k2⟩ := w.2.2.2 l
  by_cases hk : Fo r α c k
  · exact absurd k2 (h k hk)
  · unfold Fo Inner at hk
    push Not at hk
    obtain ⟨β, h1, h2⟩ := hk
    rcases D.third ⟨h1, h2⟩ with ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd h k1
    · rw [← h]; exact k2.symm

/-! ## 3. The state that lasts -/

/-- **The state from `Halfway` on**, places and targets: the half of `l` is within `1/4` of `H`, no follower is more than `1/4` above `H`, `g` and `g'` rest on `H`; `l` is not inside, not above `H`, and its target is below `H`; `l'` and its target
are not above `H`; a leader outside has its target outside. -/
structure Kept (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g g' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  half : ∀ j, InHalf r α c b j → |(plc r α c t j).2 - H| ≤ 1 / 4 ∧ |(tgt r α c t j).2 - H| ≤ 1 / 4
  low : ∀ j, Fo r α c j → (plc r α c t j).2 ≤ H + 1 / 4 ∧ (tgt r α c t j).2 ≤ H + 1 / 4
  rest : ∀ j, j = g ∨ j = g' → (plc r α c t j).2 = H ∧ (tgt r α c t j).2 = H
  place : 0 ≤ offs b (plc r α c t l).1 ∧ (plc r α c t l).2 ≤ H
  aim : 0 ≤ offs b (tgt r α c t l).1 ∧ (tgt r α c t l).2 < H
  other : (plc r α c t l').2 ≤ H ∧ (tgt r α c t l').2 ≤ H
  out : 0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c t l).1
  out' : 0 < offs b' (plc r α c t l').1 → 0 < offs b' (tgt r α c t l').1

/-- **`Served` with both leaders home is `Kept`.** -/
theorem kept_of (S : Served r α c b b' l l' H t) (D : Duo r α c e b b' l l') (hu : Hues r α c) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (K : Crew r α c b g g') :
    Kept r α c b b' l l' g g' H t := by
  have near : ∀ {j}, InHalf r α c b j → SevenLastHomeOutLess.Near r α c H t j := fun {j} hj => (S.foll j hj.1).resolve_right fun k =>
    D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e j, (e j).2, Settle.inner_at D.n5 (D.cells 0) hj.1⟩ hj.2 k.1)
  have two : ∀ {j k}, k ≠ j → Fo r α c k → w.1.col k = w.1.col j → Two r α c j := fun {j k} kj hk hc => by
    obtain ⟨f, f', h1, h2, h3⟩ := hu
    by_cases fj : f = j
    · exact ⟨k, f', kj, fun h => h3 (by rw [fj, h]), hk, h2, by rw [hc, ← fj]; exact h3⟩
    by_cases fj' : f' = j
    · exact ⟨f, k, fj, kj, h1, hk, by rw [hc, ← fj']; exact h3⟩
    · exact ⟨f, f', fj, fj', h1, h2, h3⟩
  have tw : Two r α c g ∧ Two r α c g' := by
    rcases K.kind with ⟨rfl, h, -, ⟨m, hc⟩, -, d, -⟩ | ⟨h1, h2, -⟩
    · have := two (fun h' => by rw [h'] at d; exact lt_irrefl _ d) m.1 hc
      exact ⟨this, this⟩
    · exact ⟨two h1.symm K.mg'.1 h2, two h1 K.mg.1 h2.symm⟩
  refine ⟨fun j hj => (near hj).1, fun j hj => ?_, fun j hj => ?_, S.place, S.aim, S.other, fun h => ?_, fun h => ?_⟩
  · rcases S.foll j hj with ⟨⟨h1, h2⟩, -⟩ | ⟨-, h1, h2, -⟩
    · exact ⟨by linarith [(abs_le.1 h1).2], by linarith [(abs_le.1 h2).2]⟩
    · exact ⟨h2, h1.trans h2⟩
  · rcases hj with rfl | rfl
    exacts [(near K.mg).2 (.inl tw.1), (near K.mg').2 (.inl tw.2)]
  · rw [home, offs_base D.b0] at h; exact absurd h (lt_irrefl _)
  · rw [home', offs_base D.b0'] at h; exact absurd h (lt_irrefl _)

/-- **A follower that looks and reads a final phase**: the row of the colour of `g` is `H`; if the robot is in the half of `l`, it takes this colour for its own; and `g`, `g'` call no leader. -/
theorem Kept.read (S : Kept r α c b b' l l' g g' H t) (D : Duo r α c e b b' l l') (K : Crew r α c b g g') (tm : Team (plc r α c t) w.1.col e) (V : Views w.1.col (plc r α c t) i a Z) :
    rowOf w.1.col Z g = H ∧ (InHalf r α c b i → a = w.1.col g) ∧
      (i = g ∨ i = g' → ∀ β p, Leads (plc r α c t) β p → ¬ ∀ k, k ≠ i → Foll w.1.n (plc r α c t k).1 → w.1.col k = a → |(plc r α c t i).1 - β| ≤ |(plc r α c t k).1 - β|) := by
  have hgt := height w.1.col (plc r α c t) Z
  have fo : ∀ {j}, Fo r α c j → Foll w.1.n (plc r α c t j).1 := fun hj => (D.inner t hj).foll
  have own := V.own.1
  unfold row at own
  obtain ⟨o1, o2⟩ := abs_le.1 own
  have gH := (S.rest g (.inl rfl)).1
  -- a robot at most `1/4` from another one takes its colour
  have same : ∀ {j}, Fo r α c j → j ≠ i → |(plc r α c t i).2 - (plc r α c t j).2| ≤ 1 / 4 → a = w.1.col j := fun {j} hj ji h => by
    obtain ⟨h1, h2⟩ := abs_le.1 (V.others j ji (fo hj)).1
    obtain ⟨h3, h4⟩ := abs_le.1 h
    exact rk_close V.mem (mem_palette w.1.col j) (abs_lt.2 ⟨by linarith [hgt j], by linarith [hgt j]⟩)
  have row0 : gap w.1.col (plc r α c t) Z g = 0 → rowOf w.1.col Z g = H := fun h => by unfold gap at h; linarith
  rcases K.kind with ⟨rfl, M⟩ | ⟨gg, cg, i₀, m0, c0⟩
  · by_cases ig : i = g'
    · subst ig
      have ha : a = w.1.col i := by
        obtain ⟨h, -, ⟨m, hc⟩, -, d, -⟩ := M
        have hi : h ≠ i := fun h' => by rw [h'] at d; exact lt_irrefl _ d
        rw [← hc]
        refine same m.1 hi ?_
        rw [gH, abs_sub_comm]; exact (S.half h m).1
      have no : ∀ β p, Leads (plc r α c t) β p → ¬ ∀ k, k ≠ i → Foll w.1.n (plc r α c t k).1 → w.1.col k = a → |(plc r α c t i).1 - β| ≤ |(plc r α c t k).1 - β| := fun β p hp hk => by
        obtain ⟨h, m, hc, d⟩ := M.closer D tm K.mg hp
        exact absurd (hk h (fun h' => by rw [h'] at d; exact lt_irrefl _ d) (fo m.1) (hc.trans ha.symm)) (not_le.2 d)
      refine ⟨row0 ?_, fun _ => ha, fun _ => no⟩
      by_contra hne
      have hne : (plc r α c t i).2 - row Z (rk (palette w.1.col) a) ≠ 0 := by rw [ha]; exact hne
      obtain ⟨β, p, hp, -, -, hk⟩ := V.own.2 hne
      exact no β p hp hk
    · have hh : InHalf r α c b i → a = w.1.col g' := fun hi => same K.mg.1 (Ne.symm ig) (by rw [gH]; exact (S.half i hi).1)
      refine ⟨row0 ?_, hh, fun h => (ig (or_self_iff.1 h)).elim⟩
      by_contra hne
      obtain ⟨β, p, hp, -, -, hk, hk'⟩ := (V.others g' (Ne.symm ig) (fo K.mg.1)).2 hne
      obtain ⟨h, m, hc, d⟩ := M.closer D tm K.mg hp
      by_cases hi : h = i
      · subst hi; exact absurd (hk' (hh m)) (not_le.2 d)
      · exact absurd (hk h hi (fo m.1) hc) (not_le.2 d)
  · by_cases h0 : i = i₀
    · subst h0
      have n1 : g ≠ i := fun h => c0 (by rw [h])
      have n2 : g' ≠ i := fun h => c0 (by rw [← h, cg])
      refine ⟨row0 ?_, fun hi => same K.mg.1 n1 (by rw [gH]; exact (S.half i hi).1), fun h => (h.elim (fun h => n1 h.symm) fun h => n2 h.symm).elim⟩
      by_contra hne
      have eg : gap w.1.col (plc r α c t) Z g' = gap w.1.col (plc r α c t) Z g := by
        unfold gap rowOf; rw [cg, gH, (S.rest g' (.inr rfl)).1]
      obtain ⟨β, p, hp, -, d1, hk, -⟩ := (V.others g n1 (fo K.mg.1)).2 hne
      obtain ⟨β', p', hp', -, d2, hk', -⟩ := (V.others g' n2 (fo K.mg'.1)).2 (by rw [eg]; exact hne)
      rw [eg] at d2
      have og : ∀ {j}, InHalf r α c b j → Own b (plc r α c t j).1 := fun hj => by rw [D.column t hj.1]; exact hj.2
      have base : ∀ {j γ q}, InHalf r α c b j → Leads (plc r α c t) γ q → Own γ (plc r α c t j).1 → γ = b := fun hj hq h => own_unique hq.1 (D.lead t).1 (tm.onCol (fo hj.1)) h (og hj)
      have base' : ∀ {j γ q}, InHalf r α c b j → Leads (plc r α c t) γ q → ¬ Own γ (plc r α c t j).1 → γ = b' := fun hj hq h => by
        rcases D.third hq with ⟨rfl, -⟩ | ⟨h', -⟩
        exacts [absurd (og hj) h, h']
      have bb : β = β' := by
        rcases d1 with ⟨v1, d1⟩ | ⟨v1, d1⟩ <;> rcases d2 with ⟨v2, d2⟩ | ⟨v2, d2⟩
        · exact (base K.mg hp d1).trans (base K.mg' hp' d2).symm
        · exact (lt_asymm v1 v2).elim
        · exact (lt_asymm v1 v2).elim
        · exact (base' K.mg hp d1).trans (base' K.mg' hp' d2).symm
      subst bb
      exact gg (tm.foll_inj (fo K.mg.1) (fo K.mg'.1) (dist_one D.even hp.1 (tm.onCol (fo K.mg.1)) (tm.onCol (fo K.mg'.1)) (le_antisymm (hk g' n2 (fo K.mg'.1) cg) (hk' g n1 (fo K.mg.1) cg.symm))))
    · exfalso
      obtain ⟨u, hu, ui, cu⟩ : ∃ u, (u = g ∨ u = g') ∧ u ≠ i ∧ w.1.col u = w.1.col g := by
        by_cases h : g = i
        · exact ⟨g', .inr rfl, fun h' => gg (h.trans h'.symm), cg⟩
        · exact ⟨g, .inl rfl, h, rfl⟩
      have mu : InHalf r α c b u := by rcases hu with rfl | rfl; exacts [K.mg, K.mg']
      have uH := (S.rest u hu).1
      obtain ⟨h1, h2⟩ := abs_le.1 (V.others u ui (fo mu.1)).1
      obtain ⟨h3, h4⟩ := abs_le.1 (V.others i₀ (Ne.symm h0) (fo m0.1)).1
      obtain ⟨h5, h6⟩ := abs_le.1 (S.half i₀ m0).1
      exact c0 ((rk_close (mem_palette w.1.col i₀) (mem_palette w.1.col u) (abs_lt.2 ⟨by linarith [hgt u, hgt i₀], by linarith [hgt u, hgt i₀]⟩)).trans cu)

/-- **In a final view of a leader `g` is exactly on its row**, and both leaders are on their base columns. -/
theorem Kept.final (S : Kept r α c b b' l l' g g' H t) (D : Duo r α c e b b' l l') (K : Crew r α c b g g') (z : offs b (plc r α c t l).1 ≤ 0) (tm : Team (plc r α c t) w.1.col e)
    (hp : Leads (plc r α c t) β p) (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) :
    gap w.1.col (plc r α c t) Z g = 0 ∧ (plc r α c t l).1 = b ∧ (plc r α c t l').1 = b' := by
  have hgt := height w.1.col (plc r α c t) Z
  have fo : ∀ {j}, Fo r α c j → Foll w.1.n (plc r α c t j).1 := fun hj => (D.inner t hj).foll
  have gH := (S.rest g (.inl rfl)).1
  have g0 : gap w.1.col (plc r α c t) Z g = 0 := by
    rcases K.kind with ⟨-, M⟩ | ⟨-, -, i₀, m0, c0⟩
    · by_contra hne
      obtain ⟨β', q, hq, -, hcl, -⟩ := SevenSeenInside.final_off hF (D.inner t K.mg.1) (ne_of tm (fo K.mg.1) hp) fun h => hne (by rw [← lev_gap, h, sub_self])
      obtain ⟨h, m, hc, d⟩ := M.closer D tm K.mg hq
      exact absurd (hcl h (ne_of tm (fo m.1) hp) (D.inner t m.1) hc) (not_le.2 d)
    · exfalso
      obtain ⟨h1, h2⟩ := abs_le.1 (gap_final D hp hF K.mg.1)
      obtain ⟨h3, h4⟩ := abs_le.1 (gap_final D hp hF m0.1)
      obtain ⟨h5, h6⟩ := abs_le.1 (S.half i₀ m0).1
      exact c0 (rk_close (mem_palette w.1.col i₀) (mem_palette w.1.col g) (abs_lt.2 ⟨by linarith [hgt g, hgt i₀], by linarith [hgt g, hgt i₀]⟩))
  refine ⟨g0, offs_inj D.b0 ((le_antisymm z S.place.1).trans (offs_base D.b0).symm), ?_⟩
  rcases hF.2 b' (D.lead' t).1 (plc r α c t l', if l' = p then a else w.1.col l') (Finset.mem_image.2 ⟨l', Finset.mem_univ _, rfl⟩) (D.lead' t).2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨-, h | ⟨-, h, -⟩⟩
  · exact h
  · exact congrArg Prod.fst h
  · exact h
  · exfalso
    have h1 : Z - 1 / 3 ≤ (plc r α c t l').2 := SevenLastMono.service_high h
    have kg : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    linarith [hgt g, S.other.1]
  · exact h

/-- There is no homecoming. -/
theorem Kept.no_home (S : Kept r α c b b' l l' g g' H t) (D : Duo r α c e b b' l l') (K : Crew r α c b g g') : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', hH⟩
  obtain rfl : H = H' := (S.rest g (.inl rfl)).1.symm.trans (hH.1 g (D.inner t K.mg.1))
  obtain ⟨⟨h1, -⟩, h2⟩ := hH.2.1 b l (D.lead t)
  obtain ⟨⟨h3, -⟩, h4⟩ := hH.2.1 b' l' (D.lead' t)
  have h5 := S.place.2
  have h6 := S.other.1
  obtain ⟨β, p, hp, hne⟩ := hH.2.2
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne (offs_inj D.b0 ((le_antisymm (by linarith) h1).trans (offs_base D.b0).symm))
  · exact hne (offs_inj D.b0' ((le_antisymm (by linarith) h3).trans (offs_base D.b0').symm))

/-- **What is left, a condition on one state**: the leaders are `Apart`; the state is `Kept`; both leaders are on their base columns; a leader `p` looks and has a final view for a height `Z` above `H`; and every follower is exactly on its
row under `Z`. -/
structure Lift (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  apart : Apart r α c l l'
  kept : ∃ g g', Crew r α c b g g' ∧ Kept r α c b b' l l' g g' H t
  home : (plc r α c t l).1 = b
  home' : (plc r α c t l').1 = b'
  view : ∃ β p a Z, (Leads (plc r α c t) β p ∧ r.Looks t p) ∧ (a ∈ palette w.1.col ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) ∧ H < Z ∧
    ∀ j, Fo r α c j → gap w.1.col (plc r α c t) Z j = 0

/-- **A final view of a leader while the leaders are `Apart`** has every follower exactly on its row: the other leader has a colour that no follower has, and it is below the height of the view. -/
theorem Kept.lift (S : Kept r α c b b' l l' g g' H t) (D : Duo r α c e b b' l l') (K : Crew r α c b g g') (A : Apart r α c l l') (z : offs b (plc r α c t l).1 ≤ 0) (tm : Team (plc r α c t) w.1.col e)
    (hp : Leads (plc r α c t) β p) (hl : r.Looks t p) (ha : a ∈ palette w.1.col) (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) : Lift r α c b b' l l' H t := by
  obtain ⟨g0, home, home'⟩ := S.final D K z tm hp hF
  have hZ : H < Z := by
    have h1 := rowOf_le w.1.col Z g
    have h2 := (S.rest g (.inl rfl)).1
    unfold gap at g0; linarith
  have ll : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead t).1 (D.lead' t).1 (D.lead t).2 (h ▸ (D.lead' t).2))
  obtain ⟨γ, q, hq, qp, qc, qH⟩ : ∃ γ q, Leads (plc r α c t) γ q ∧ q ≠ p ∧ w.1.col q = w.1.col l ∧ (plc r α c t q).2 ≤ H := by
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨b', l', D.lead' t, ll.symm, A.1.symm, S.other.1⟩
    · exact ⟨b, l, D.lead t, ll, rfl, S.place.2⟩
  have no : ∀ v ∈ seenBy w.1.col (plc r α c t) p a, Foll w.1.n v.1.1 → v.2 ≠ w.1.col q := fun v hv hf hc => by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
    have hf : Foll w.1.n (plc r α c t k).1 := hf
    have hc : (if k = p then a else w.1.col k) = w.1.col q := hc
    rw [ite_eq_right (ne_of tm hf hp), qc] at hc
    exact A.2 k (D.inner 0 (inner_of tm hf)) hc
  have rows : ∀ v ∈ seenBy w.1.col (plc r α c t) p a, Foll w.1.n v.1.1 → Right (palette w.1.col) Z v := by
    have h := hF.2 γ hq.1 (plc r α c t q, if q = p then a else w.1.col q) (Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩) hq.2
    rw [ite_eq_right qp] at h
    rcases h with ⟨⟨v, h1, h2, h3⟩, -⟩ | h | ⟨-, -, -, v, h1, h2, h3, -⟩ | ⟨h, -⟩
    · exact absurd h3 (no v h1 h2)
    · have h : (plc r α c t q).2 = Z := congrArg Prod.snd h
      linarith
    · exact absurd h3 (no v h1 h2)
    · exact h
  refine ⟨A, ⟨g, g', K, S⟩, home, home', β, p, a, Z, ⟨hp, hl⟩, ⟨ha, hF⟩, hZ, fun j hj => ?_⟩
  have hf := (D.inner t hj).foll
  have h := rows (plc r α c t j, if j = p then a else w.1.col j) (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩) hf
  rw [ite_eq_right (ne_of tm hf hp)] at h
  have h : (plc r α c t j).2 = rowOf w.1.col Z j := h
  unfold gap; rw [h, sub_self]

/-- **A good view of a leader**, if the state is not `Lift`: it is a service on `H` with `l` still on `H`, and the target is not above `H`; or it is a final view, the leader is on its base column, stays on it, and does not go up. -/
theorem Kept.good (S : Kept r α c b b' l l' g g' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Crew r α c b g g') (no : ¬ Lift r α c b b' l l' H t)
    (hp : Leads (plc r α c t) β p) (hl : r.Looks t p) (hS : Snd w.1.col (plc r α c t) p) :
    ((plc r α c t l).2 = H ∧ (tgt r α c (t + 1) p).2 ≤ H) ∨
      SeesFinal r α c t p ∧ (plc r α c t p).1 = β ∧ (tgt r α c (t + 1) p).1 = β ∧ (tgt r α c (t + 1) p).2 ≤ (plc r α c t p).2 := by
  have D := O.duo
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have hT := (D.look hl).2.2
  by_cases hf : SeesFinal r α c t p
  · obtain ⟨a, ha, Z, hF⟩ := id hf
    have hP : ∀ a ∈ palette w.1.col, ∃ f, Fo r α c f ∧ w.1.col f = a := (all_or_apart D).resolve_right fun A => no (S.lift D K A z tm hp hl ha hF)
    obtain ⟨g0, home, home'⟩ := S.final D K z tm hp hF
    have hx : (plc r α c t p).1 = β := by
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [home, home']
    refine .inr ⟨hf, hx, final_descend tm D.even (fun a ha => (hP a ha).imp fun f h => ⟨D.inner t h.1, h.2⟩) hp hT (S.no_home D K) (O.no_wait ht) (fun γ q hq => ?_) ha hF
      ⟨g, (D.inner t K.mg.1).foll, g0⟩ hx⟩
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [not_out D.b0 z, not_out D.b0' z']
  left
  obtain ⟨q, hq, -, Ξ, hI | hF⟩ := hS
  swap
  · exact absurd ⟨q, hq, Ξ, hF⟩ hf
  have home : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z S.place.1).trans (offs_base D.b0).symm)
  have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead t) home).1
  obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
  have gH := (S.rest g (.inl rfl)).1
  have hrow := rowOf_le w.1.col Ξ g
  have le : H ≤ Ξ := by rcases (Sv.foll g (D.inner t K.mg.1).foll).2 with ⟨-, h1 | h1⟩ | ⟨-, -, h1, -⟩ <;> linarith
  have := S.place.2
  have eΞ : Ξ = H := le_antisymm (by linarith) le
  refine ⟨top.trans eΞ, ?_⟩
  rw [← eΞ]
  exact (SevenLastMono.service_target tm D.even hp hT hI hf).2

/-- **One look of a follower.** -/
theorem Kept.look_foll (S : Kept r α c b b' l l' g g' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Crew r α c b g g') (hi : Fo r α c i) (hl : r.Looks t i) :
    (InHalf r α c b i → |(tgt r α c (t + 1) i).2 - H| ≤ 1 / 4) ∧ (tgt r α c (t + 1) i).2 ≤ H + 1 / 4 ∧ (i = g ∨ i = g' → (tgt r α c (t + 1) i).2 = H) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have hi' := D.inner t hi
  have stay : tgt r α c (t + 1) i = plc r α c t i → (InHalf r α c b i → |(tgt r α c (t + 1) i).2 - H| ≤ 1 / 4) ∧ (tgt r α c (t + 1) i).2 ≤ H + 1 / 4 ∧ (i = g ∨ i = g' → (tgt r α c (t + 1) i).2 = H) := fun h => by
    rw [h]; exact ⟨fun h => (S.half i h).1, (S.low i hi).1, fun h => (S.rest i h).1⟩
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact stay (SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact stay (SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  rcases SevenSeenService.foll_look tm (O.no_wait ht) (S.no_home D K) hi'.foll hT with h | h | ⟨β, p, hp, own, Ξ, k, k1, k2, hs, -, -, -, low⟩
  · exact stay h
  · rcases SevenLastFalls.look_read tm D.even hi'.foll hT h with h | ⟨a, Z, V, γ, s, g0, g1, ez, hs, hs0⟩
    · exact stay h
    obtain ⟨hr, ha, hn⟩ := S.read D K tm V
    obtain ⟨s1, s2⟩ := abs_le.1 hs
    have hr' : H = Z - (rk (palette w.1.col) (w.1.col g) + 1 / 2) := hr.symm
    have own := V.own.1
    unfold row at own ez
    obtain ⟨o1, o2⟩ := abs_le.1 own
    refine ⟨fun h => ?_, ?_, fun h => ?_⟩
    · obtain ⟨h1, h2⟩ := abs_le.1 (S.half i h).1
      have e2 : (tgt r α c (t + 1) i).2 - H = ((plc r α c t i).2 - H) + γ * (s - ((plc r α c t i).2 - H)) := by rw [ez, ha h, hr']; ring
      rw [e2]
      exact abs_le.2 (hull h1 h2 s1 s2 g0 g1)
    · have h1 := (S.low i hi).1
      have h2 : (rk (palette w.1.col) (w.1.col g) : ℝ) ≤ rk (palette w.1.col) a := by
        by_contra h
        have h : rk (palette w.1.col) a + 1 ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast not_le.1 h
        have h : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast h
        linarith
      rw [ez]
      nlinarith [mul_nonneg g0 (by linarith : 0 ≤ H + 1 / 4 - (Z - (rk (palette w.1.col) a + 1 / 2) + s)), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h1)]
    · have mi : InHalf r α c b i := by rcases h with rfl | rfl; exacts [K.mg, K.mg']
      have h0 : s = 0 := by
        by_contra h0
        obtain ⟨β, p, hp, -, hk⟩ := hs0 h0
        exact hn h β p hp hk
      rw [ez, ha mi, h0, (S.rest i h).1, hr']; ring
  · -- a signal of the own leader, which is `l'`
    have sg := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2).1
    rw [← hs] at sg
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd S.place.1 (not_le.2 sg)
    have no : ¬ InHalf r α c b i := fun h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hi'.foll) (by rw [D.column t hi]; exact h.2) own)
    refine ⟨fun h => absurd h no, low.trans (S.low i hi).1, fun h => absurd ?_ no⟩
    rcases h with rfl | rfl
    exacts [K.mg, K.mg']

/-- The way of a leader that has its target outside whenever it is outside. -/
theorem out_mix {u v : ℝ} (hb : b ≠ 0) (b0 : 0 ≤ β) (b1 : β ≤ 1) (h : 0 < offs b u → 0 < offs b v) (h' : 0 < offs b (u + β * (v - u))) : 0 < offs b v := by
  rw [offs_mix hb] at h'
  by_contra h2
  have h1 := not_lt.1 fun h1 => h2 (h h1)
  nlinarith [mul_nonneg b0 (neg_nonneg.2 (not_lt.1 h2)), mul_nonneg (sub_nonneg.2 b1) (neg_nonneg.2 h1)]

/-- **`Kept` lasts**, while the start is open, unless the state is `Lift`; and once `l` is below `H`, it stays below. -/
theorem Kept.next (S : Kept r α c b b' l l' g g' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Crew r α c b g g') (no : ¬ Lift r α c b b' l l' H t) :
    Kept r α c b b' l l' g g' H (t + 1) ∧ ((plc r α c t l).2 < H → (plc r α c (t + 1) l).2 < H) := by
  have D := O.duo
  have hH := S.no_home D K
  have mv : ∀ {j β}, plc r α c (t + 1) j = partWay (plc r α c t j) (tgt r α c t j) β → (plc r α c (t + 1) j).2 = (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) := fun h => by rw [h]; rfl
  have foll : ∀ j, Fo r α c j → (InHalf r α c b j → |(plc r α c (t + 1) j).2 - H| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) j).2 - H| ≤ 1 / 4) ∧
      ((plc r α c (t + 1) j).2 ≤ H + 1 / 4 ∧ (tgt r α c (t + 1) j).2 ≤ H + 1 / 4) ∧ (j = g ∨ j = g' → (plc r α c (t + 1) j).2 = H ∧ (tgt r α c (t + 1) j).2 = H) := fun j hj => by
    rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, mv e1]
      refine ⟨fun h => ?_, ⟨?_, (S.low j hj).2⟩, fun h => ?_⟩
      · obtain ⟨h1, h2⟩ := S.half j h
        obtain ⟨a1, a2⟩ := abs_le.1 h1
        obtain ⟨a3, a4⟩ := abs_le.1 h2
        have := hull a1 a2 a3 a4 b0 b1
        rw [show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) - H = ((plc r α c t j).2 - H) + β * (((tgt r α c t j).2 - H) - ((plc r α c t j).2 - H)) by ring]
        exact ⟨abs_le.2 this, h2⟩
      · obtain ⟨h1, h2⟩ := S.low j hj
        nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
      · obtain ⟨h1, h2⟩ := S.rest j h
        rw [h1, h2]; exact ⟨by ring, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := S.look_foll O ht K hj hl
      rw [e1]
      exact ⟨fun h => ⟨(S.half j h).1, h1 h⟩, ⟨(S.low j hj).1, h2⟩, fun h => ⟨(S.rest j h).1, h3 h⟩⟩
  have lead : (0 ≤ offs b (plc r α c (t + 1) l).1 ∧ (plc r α c (t + 1) l).2 ≤ H) ∧ (0 ≤ offs b (tgt r α c (t + 1) l).1 ∧ (tgt r α c (t + 1) l).2 < H) ∧
      (0 < offs b (plc r α c (t + 1) l).1 → 0 < offs b (tgt r α c (t + 1) l).1) ∧ ((plc r α c t l).2 < H → (plc r α c (t + 1) l).2 < H) := by
    obtain ⟨p1, p2⟩ := S.place
    obtain ⟨a1, a2⟩ := S.aim
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · have k1 : (plc r α c (t + 1) l).1 = (plc r α c t l).1 + β * ((tgt r α c t l).1 - (plc r α c t l).1) := by rw [e1]; rfl
      rw [e2, mv e1, k1]
      refine ⟨⟨?_, ?_⟩, ⟨a1, a2⟩, out_mix D.b0 b0 b1 S.out, fun h => SevenLastBadInside.mix_lt b0 b1 h a2⟩
      · rw [offs_mix D.b0]; nlinarith [mul_nonneg b0 a1, mul_nonneg (sub_nonneg.2 b1) p1]
      · nlinarith [mul_nonneg b0 (sub_nonneg.2 a2.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 p2)]
    · rw [e0] at a2
      rw [e1]
      by_cases hS : Snd w.1.col (plc r α c t) l
      · rcases S.good O ht K no (D.lead t) hl hS with ⟨h, -⟩ | ⟨-, -, h1, h2⟩
        · exact absurd h a2.ne
        · exact ⟨⟨p1, p2⟩, ⟨by rw [h1, offs_base D.b0], h2.trans_lt a2⟩, fun h => absurd h (not_lt.2 (in_of_snd D hS).1), id⟩
      · obtain ⟨m1, m2⟩ := D.symm.bad_mono hl ⟨hH, hS⟩
        exact ⟨⟨p1, p2⟩, ⟨(le_min (by norm_num) p1).trans m1, m2.trans_lt a2⟩, fun h => (lt_min (by norm_num) h).trans_le m1, id⟩
  have other : ((plc r α c (t + 1) l').2 ≤ H ∧ (tgt r α c (t + 1) l').2 ≤ H) ∧ (0 < offs b' (plc r α c (t + 1) l').1 → 0 < offs b' (tgt r α c (t + 1) l').1) := by
    obtain ⟨p1, p2⟩ := S.other
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have k1 : (plc r α c (t + 1) l').1 = (plc r α c t l').1 + β * ((tgt r α c t l').1 - (plc r α c t l').1) := by rw [e1]; rfl
      rw [e2, mv e1, k1]
      exact ⟨⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 p2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 p1)], p2⟩, out_mix D.b0' b0 b1 S.out'⟩
    · rw [e1]
      by_cases hS : Snd w.1.col (plc r α c t) l'
      · refine ⟨⟨p1, ?_⟩, fun h => absurd h (not_lt.2 (in_of_snd D hS).2)⟩
        rcases S.good O ht K no (D.lead' t) hl hS with ⟨-, h⟩ | ⟨-, -, -, h⟩
        exacts [h, h.trans p1]
      · obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨hH, hS⟩
        exact ⟨⟨p1, m2.trans p1⟩, fun h => (lt_min (by norm_num) h).trans_le m1⟩
  exact ⟨⟨fun j hj => (foll j hj.1).1 hj, fun j hj => (foll j hj).2.1, fun j hj => (foll j (by rcases hj with rfl | rfl; exacts [K.mg.1, K.mg'.1])).2.2 hj, lead.1, lead.2.1, other.1, lead.2.2.1, other.2⟩, lead.2.2.2⟩

/-! ## 4. The end -/

/-- **One event without a bad look of `p`**, with `l` below `H`: the target of `p` does not get outside, and its potential does not rise. -/
theorem Kept.keep (S : Kept r α c b b' l l' g g' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (K : Crew r α c b g g') (no : ¬ Lift r α c b b' l l' H t)
    (lo : (plc r α c t l).2 < H) (b0 : β ≠ 0) (hp : Leads (plc r α c t) β p) (h : offs β (tgt r α c t p).1 ≤ 0) (good : r.Looks t p → Snd w.1.col (plc r α c t) p) :
    offs β (tgt r α c (t + 1) p).1 ≤ 0 ∧ pot r α c β p (t + 1) ≤ pot r α c β p t := by
  unfold pot
  rcases O.duo.one t p with ⟨-, -, -, -, e2⟩ | ⟨hl, e0, -, -⟩
  · rw [e2]; exact ⟨h, le_rfl⟩
  · rcases S.good O ht K no hp hl (good hl) with ⟨h, -⟩ | ⟨-, h1, h2, h3⟩
    · exact absurd h lo.ne
    rw [e0, h1, h2, offs_base b0]
    exact ⟨le_rfl, by linarith⟩

/-- **From `Kept` with `l` below `H` an open run has fewer than `43 k · size + N + 4` epochs**, if no state is `Lift` from `v₀` on and the potentials of the two leaders are together at most `k` least moves above twice the height `κ + 1` below `H`.  (The count is that of
`SevenLastHomeStrip.Tame.ends`.) -/
theorem Kept.count (n8 : 8 ≤ w.1.n) (O : Opn r α c e b b' l l' T) (K : Crew r α c b g g') {v₀ : ℕ} (no : ∀ t, v₀ ≤ t → t ≤ T → ¬ Lift r α c b b' l l' H t)
    (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, SevenLooseBreak.Rel r α c B l t ∧ SevenLooseBreak.Rel r α c B l' t) (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) : ∀ (k s : ℕ), v₀ ≤ s →
    Kept r α c b b' l l' g g' H s → (plc r α c s l).2 < H → pot r α c b l s + pot r α c b' l' s ≤ 2 * (H - (palette w.1.col).card - 1) + k * (δ / α) →
    r.EpochsBetween (k * (43 * SevenStartEnds.size δ w.1) + (N + 2 + 1 + 1)) s T → False := by
  have D := O.duo
  have hg := K.mg.1
  have hR' : ∀ t ≤ T, SevenLooseBreak.Rel r α c B l' t ∧ SevenLooseBreak.Rel r α c B l t := fun t ht => (hR t ht).symm
  have und : ∀ {s}, v₀ ≤ s → Kept r α c b b' l l' g g' H s → (plc r α c s l).2 < H → ∀ t, s ≤ t → t ≤ T → Kept r α c b b' l l' g g' H t ∧ (plc r α c t l).2 < H := by
    intro s vs S lo t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨S, lo⟩
    | succ t ht ih =>
      intro h
      obtain ⟨S', lo'⟩ := ih (by omega)
      obtain ⟨h1, h2⟩ := S'.next O (by omega) K (no t (by omega) (by omega))
      exact ⟨h1, h2 lo'⟩
  have stop : ∀ {s}, v₀ ≤ s → Kept r α c b b' l l' g g' H s → (plc r α c s l).2 < H → r.EpochsBetween (N + 2 + 1) s T →
      ((0 < offs b (tgt r α c s l).1 ∨ pot r α c b l s ≤ H - (palette w.1.col).card - 1) ∨ (0 < offs b' (tgt r α c s l').1 ∨ pot r α c b' l' s ≤ H - (palette w.1.col).card - 1)) → False := fun {s} vs S lo E h => by
    have c1 : ∀ τ, s ≤ τ → τ ≤ T → ¬ ∃ H, HomeX (plc r α c τ) H := fun τ m1 m2 => (und vs S lo τ m1 m2).1.no_home D K
    have c2 : ∀ τ, s ≤ τ → τ ≤ T → H ≤ (plc r α c τ g).2 ∧ H ≤ (tgt r α c τ g).2 := fun τ m1 m2 => by
      obtain ⟨h1, h2⟩ := (und vs S lo τ m1 m2).1.rest g (.inl rfl)
      exact ⟨h1.ge, h2.ge⟩
    rcases h with h | h
    · exact pot_end O.symm hB0 hR' hN hg c1 c2 h E
    · exact pot_end O hB0 hR hN hg c1 c2 h E
  intro k
  induction k with
  | zero =>
    intro s vs S lo h E
    refine stop vs S lo (epochs_fewer E (by omega)) ?_
    by_contra hn
    simp only [not_or, not_lt, not_le] at hn
    push_cast at h
    linarith [hn.1.2, hn.2.2]
  | succ k ih =>
    intro s vs S lo h E
    by_cases h1 : 0 < offs b (tgt r α c s l).1
    · exact stop vs S lo (epochs_fewer E (by omega)) (.inl (.inl h1))
    by_cases h1' : 0 < offs b' (tgt r α c s l').1
    · exact stop vs S lo (epochs_fewer E (by omega)) (.inr (.inl h1'))
    rw [show (k + 1) * (43 * SevenStartEnds.size δ w.1) + (N + 2 + 1 + 1) = 43 * SevenStartEnds.size δ w.1 + (k * (43 * SevenStartEnds.size δ w.1) + (N + 2 + 1 + 1)) by ring] at E
    obtain ⟨u, E1, E2⟩ := epochs_add _ E
    have hsu := epochs_le E1
    have huT := epochs_le E2
    -- while all looks of the leaders are good
    have calm : ∀ v, s ≤ v → v ≤ u → (∀ τ, s ≤ τ → τ < v → ∀ β p, Leads (plc r α c τ) β p → r.Looks τ p → Snd w.1.col (plc r α c τ) p) →
        (offs b (tgt r α c v l).1 ≤ 0 ∧ pot r α c b l v ≤ pot r α c b l s) ∧ (offs b' (tgt r α c v l').1 ≤ 0 ∧ pot r α c b' l' v ≤ pot r α c b' l' s) := by
      intro v hv
      induction v, hv using Nat.le_induction with
      | base => exact fun _ _ => ⟨⟨not_lt.1 h1, le_rfl⟩, not_lt.1 h1', le_rfl⟩
      | succ v hv iv =>
        intro h2 G
        obtain ⟨⟨a1, a2⟩, a3, a4⟩ := iv (by omega) fun τ m1 m2 => G τ m1 (by omega)
        obtain ⟨Sv, lv⟩ := und vs S lo v hv (by omega)
        obtain ⟨c1, c2⟩ := Sv.keep O (by omega) K (no v (by omega) (by omega)) lv D.b0 (D.lead v) a1 (G v hv (by omega) b l (D.lead v))
        obtain ⟨c3, c4⟩ := Sv.keep O (by omega) K (no v (by omega) (by omega)) lv D.b0' (D.lead' v) a3 (G v hv (by omega) b' l' (D.lead' v))
        exact ⟨⟨c1, c2.trans a2⟩, c3, c4.trans a4⟩
    by_cases bad : ∃ v, s ≤ v ∧ v < u ∧ ∃ β p, Leads (plc r α c v) β p ∧ r.Looks v p ∧ ¬ Snd w.1.col (plc r α c v) p
    · obtain ⟨v1, v2, β, p, hp, hl, hS⟩ := Nat.find_spec bad
      have mn := fun τ (h : τ < Nat.find bad) => Nat.find_min bad h
      generalize Nat.find bad = v at v1 v2 hp hl hS mn
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := calm v v1 v2.le fun τ m1 m2 β p hp hl => by_contra fun h => mn τ m2 ⟨m1, by omega, β, p, hp, hl, h⟩
      obtain ⟨Sv, -⟩ := und vs S lo v v1 (by omega)
      obtain ⟨S1, l1⟩ := und vs S lo (v + 1) (by omega) (by omega)
      have hy : (plc r α c v g).2 ≤ H + 1 := by linarith [(Sv.rest g (.inl rfl)).1]
      have E3 := epochs_earlier (by omega : v + 1 ≤ u) E2
      have E4 : r.EpochsBetween (N + 2 + 1) (v + 1) T := epochs_fewer E3 (by omega)
      have ll : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead v).1 (D.lead' v).1 (D.lead v).2 (h ▸ (D.lead' v).2))
      have other : ∀ q, q ≠ p → tgt r α c (v + 1) q = tgt r α c v q := fun q hq => by
        rcases D.one v q with ⟨-, -, -, -, e2⟩ | ⟨hl', -⟩
        · exact e2
        · exact absurd (SevenNoSink.looks_same hl' hl) hq
      push_cast at h
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases pot_drop (g := g) O.symm hB0 hR' hN hl (Sv.no_home D K) hS (D.inner v hg) hy a1 E4 with h2 | h2
        · refine ih (v + 1) (by omega) S1 l1 ?_ E3
          have : pot r α c b' l' (v + 1) = pot r α c b' l' v := by unfold pot; rw [other l' ll.symm]
          linarith
        · exact stop (by omega) S1 l1 E4 (.inl (.inr h2))
      · rcases pot_drop (g := g) O hB0 hR hN hl (Sv.no_home D K) hS (D.inner v hg) hy a3 E4 with h2 | h2
        · refine ih (v + 1) (by omega) S1 l1 ?_ E3
          have : pot r α c b l (v + 1) = pot r α c b l v := by unfold pot; rw [other l ll]
          linarith
        · exact stop (by omega) S1 l1 E4 (.inr (.inr h2))
    · -- a long stretch with good looks only
      have G : ∀ τ, s ≤ τ → τ < u → ∀ β p, Leads (plc r α c τ) β p → r.Looks τ p → Snd w.1.col (plc r α c τ) p := fun τ m1 m2 β p hp hl => by_contra fun h => bad ⟨τ, m1, m2, β, p, hp, hl, h⟩
      have ins : ∀ τ, s ≤ τ → τ ≤ u → (offs b (tgt r α c τ l).1 ≤ 0 ∧ offs b' (tgt r α c τ l').1 ≤ 0) ∧ offs b (plc r α c τ l).1 ≤ 0 ∧ offs b' (plc r α c τ l').1 ≤ 0 := fun τ m1 m2 => by
        obtain ⟨⟨a1, -⟩, a3, -⟩ := calm τ m1 m2 fun σ k1 k2 => G σ k1 (by omega)
        obtain ⟨Sτ, -⟩ := und vs S lo τ m1 (by omega)
        exact ⟨⟨a1, a3⟩, not_lt.1 fun h => absurd (Sτ.out h) (not_lt.2 a1), not_lt.1 fun h => absurd (Sτ.out' h) (not_lt.2 a3)⟩
      obtain ⟨x, hx, hO⟩ := SevenSeenService.over_of_final D.pos n8 D.even D.two D.adm O.frame E1
        (fun q τ m1 m2 hL => SevenMixed.Duo.sees_iff.2 (.inr (by obtain ⟨hl, ⟨β, hp⟩, -⟩ := hL; exact G τ m1 m2 β q hp hl)))
        (fun τ m1 m2 β p hp => by
          obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ins τ m1 m2
          rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [⟨not_out D.b0 a3, not_out D.b0 a1⟩, ⟨not_out D.b0' a4, not_out D.b0' a2⟩])
        (fun τ m1 m2 β p hp hl => by
          obtain ⟨Sτ, lτ⟩ := und vs S lo τ m1 (by omega)
          rcases Sτ.good O (by omega) K (no τ (by omega) (by omega)) hp hl (G τ m1 m2 β p hp hl) with ⟨h, -⟩ | ⟨h, -⟩
          exacts [absurd h lτ.ne, h])
      exact O.opn x (by omega) hO

/-- The epochs of `Kept.ends`; `S` is `SevenStartEnds.size`. -/
@[irreducible] def keptEpochs (J N S : ℕ) : ℕ := 1 + (J * (43 * S) + (N + 2 + 1 + 1))

/-- **From `Kept` the start is over in time, or some state is `Lift`.** -/
theorem Kept.ends (S : Kept r α c b b' l l' g g' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (K : Crew r α c b g g')
    (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (keptEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ Lift r α c b b' l l' H u := by
  have D := O.duo
  by_contra no
  push Not at no
  obtain ⟨hB0, hR⟩ := O.rels hB
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  unfold keptEpochs at hE
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have huT := epochs_le hE
  obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l
  have und : ∀ t, s ≤ t → t ≤ T → Kept r α c b b' l l' g g' H t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih => exact fun h => ((ih (by omega)).next O (by omega) K (no t ht (by omega))).1
  have Sv := und v v1 (by omega)
  refine Kept.count n8 O K no hB0 hR (by linarith) J v v1 Sv (by rw [v3]; exact S.aim.2) ?_ (epochs_earlier (by omega) hE)
  have h1 : -(1 / 3) ≤ offs b' (tgt r α c v l').1 := by
    by_contra h
    have h := not_le.1 h
    have hp : Leads (tgt r α c v) b' l' := Settle.same_lead D.n5 (D.cells v) (fun j => ((D.stay v).2 j).2) (D.lead' v)
    obtain ⟨h1, h2⟩ := abs_lt.1 (SevenSeenOver.inside_abs D.b0' hp.2 (not_out D.b0' (by linarith)))
    rw [offs_end D.b0'] at h
    rcases sign_cases D.b0' with hs | hs <;> rw [hs] at h <;> linarith
  unfold pot
  linarith [Sv.aim.1, Sv.aim.2, Sv.other.2, hB.1]

/-! ## 5. After `Halfway` -/

/-- **`Halfway` is over in time, or some state after it is `Lift`.** -/
theorem halfway_or_lift (S : Halfway r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c)
    (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (keptEpochs J N (SevenStartEnds.size δ w.1)) s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ Lift r α c b b' l l' H u := by
  have D := O.duo
  have tm := SevenLastMono.team_in D (t := s) (by rw [S.home, offs_base D.b0]) (by rw [S.home', offs_base D.b0'])
  obtain ⟨g, g', K⟩ := crew_of D n8 tm (S.one D n8)
  exact (kept_of S.serv D hu S.home S.home' K).ends O n8 K hB hN hJ hE

/-- **Item (1) if some follower has the colour of `l`**: `Halfway` is over in time. -/
theorem halfway_ends (S : Halfway r α c b b' l l' H s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hue : ∃ f, Fo r α c f ∧ w.1.col f = w.1.col l)
    (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (keptEpochs J N (SevenStartEnds.size δ w.1)) s T) : False := by
  obtain ⟨u, -, -, h⟩ := halfway_or_lift S O n8 hu hB hN hJ hE
  obtain ⟨f, hf, hc⟩ := hue
  exact h.apart.2 f hf hc

/-- The epochs of `drop_or_lift`. -/
@[irreducible] def dropEpochs (J N S : ℕ) : ℕ := falseEpochs J N + keptEpochs J N S

/-- **`Drop` with followers of two colours or more: over in time, or a false start, `Halfway` after it, and `Lift` after that.** -/
theorem drop_or_lift (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hD : Drop r α c b l H s) (hE : r.EpochsBetween (dropEpochs J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ τ v u, (s ≤ τ ∧ τ ≤ v ∧ v ≤ u ∧ u ≤ T) ∧ FalseStart r α c b b' l l' H τ ∧ Halfway r α c b b' l l' H v ∧ Lift r α c b b' l l' H u := by
  unfold dropEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  obtain ⟨τ, v, ⟨h1, h2, h⟩, F, S⟩ := drop_or_halfway (O.mono (epochs_le hE₂)) n8 hu hB hN hJ hD hE₁
  obtain ⟨u, h3, h4, L⟩ := halfway_or_lift S O n8 hu hB hN hJ (epochs_earlier h hE₂)
  exact ⟨τ, v, u, ⟨h1, h2, h3, h4⟩, F, S, L⟩

/-- **`Drop` with followers of two colours or more is over in time if some follower has the colour of `l`.** -/
theorem drop_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hue : ∃ f, Fo r α c f ∧ w.1.col f = w.1.col l) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hD : Drop r α c b l H s) (hE : r.EpochsBetween (dropEpochs J N (SevenStartEnds.size δ w.1)) s T) : False := by
  obtain ⟨-, -, u, -, -, -, h⟩ := drop_or_lift O n8 hu hB hN hJ hD hE
  obtain ⟨f, hf, hc⟩ := hue
  exact h.apart.2 f hf hc

/-- **With exactly two colours each colour occurs among the followers**, if they have two. -/
theorem all_of_two (h2 : (palette w.1.col).card = 2) (hu : Hues r α c) : ∀ a ∈ palette w.1.col, ∃ f, Fo r α c f ∧ w.1.col f = a := by
  obtain ⟨f, f', hf, hf', hne⟩ := hu
  have hs : ({w.1.col f, w.1.col f'} : Finset (Fin w.1.m)) = palette w.1.col := by
    refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by rw [h2, Finset.card_pair hne])
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact mem_palette _ f
    · rw [Finset.mem_singleton.1 ha]; exact mem_palette _ f'
  intro a ha
  rw [← hs] at ha
  rcases Finset.mem_insert.1 ha with rfl | ha
  · exact ⟨f, hf, rfl⟩
  · exact ⟨f', hf', (Finset.mem_singleton.1 ha).symm⟩

/-- **Item (2): exactly two colours.**  `Drop` with followers of both colours is over in time. -/
theorem two_colours_end (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h2 : (palette w.1.col).card = 2) (hu : Hues r α c) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hD : Drop r α c b l H s) (hE : r.EpochsBetween (dropEpochs J N (SevenStartEnds.size δ w.1)) s T) : False :=
  drop_ends O n8 hu (all_of_two h2 hu _ (mem_palette _ l)) hB hN hJ hD hE

/-! ## 6. The residual -/

/-- With `Apart` and followers of two colours there are at least three colours. -/
theorem Apart.three (h : Apart r α c l l') (hu : Hues r α c) : 3 ≤ (palette w.1.col).card := by
  by_contra h3
  obtain ⟨f, f', hf, hf', hne⟩ := hu
  have hs : ({w.1.col f, w.1.col f', w.1.col l} : Finset (Fin w.1.m)) ⊆ palette w.1.col := fun a ha => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> exact mem_palette _ _
  have := Finset.card_le_card hs
  rw [Finset.card_eq_three.2 ⟨_, _, _, hne, h.2 f hf, h.2 f' hf', rfl⟩] at this
  exact h3 this

/-- **`Falsely` up to `T₁`: over in time, or a false start at `τ`, `Halfway` at `v`, and `Lift` at `u`**, in this order and on one height; and the half of `l` is not mixed. -/
theorem falsely_or_lift (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : Falsely r α c b b' l l' σ T₁) (hE : r.EpochsBetween (dropEpochs J N (SevenStartEnds.size δ w.1)) σ T) :
    ¬ Mixed r α c b ∧ ∃ H τ v u, (σ ≤ τ ∧ τ ≤ v ∧ v ≤ u ∧ u ≤ T) ∧ FalseStart r α c b b' l l' H τ ∧ Halfway r α c b b' l l' H v ∧ Lift r α c b b' l l' H u := by
  obtain ⟨H, h1, hu, -⟩ := h
  have E : r.EpochsBetween (falseEpochs J N) σ T := epochs_fewer hE (by unfold dropEpochs; omega)
  exact ⟨fun hM => mixed_ends O n8 hM hB hN hJ h1 E, H, drop_or_lift O n8 hu hB hN hJ h1 hE⟩

/-- **What is left of `OutCalled`**: `OutCalled` itself; a last signal lifts a follower at some `u`; and after it `l'` is `Called` at `σ`, its first look at a homecoming since `t`; or there is a false start at
`τ`, `Halfway` at `v` and `Lift` at `σ`, on one height `H`, and the half of `l` is not mixed. -/
structure OutLift (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  called : OutCalled r α c b b' l l' X t T
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, SevenLastHomeOutBack.Called r α c b b' l l' H σ) ∧ (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      ¬ Mixed r α c b ∧ ∃ H τ v, (u < τ ∧ τ ≤ v ∧ v ≤ σ) ∧ FalseStart r α c b b' l l' H τ ∧ Halfway r α c b b' l l' H v ∧ Lift r α c b b' l l' H σ)

/-- **Item (3) where some follower has the colour of `l`**, so with exactly two colours if the followers have both: only `Called` is left. -/
theorem OutLift.only (h : OutLift r α c b b' l l' X t T) (hue : ∃ f, Fo r α c f ∧ w.1.col f = w.1.col l) :
    ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧ (∃ H, SevenLastHomeOutBack.Called r α c b b' l l' H σ) ∧ (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ := by
  obtain ⟨u, σ, h1, h2, h3 | ⟨-, H, τ, v, -, -, -, h3⟩⟩ := h.back
  · exact ⟨u, σ, h1, h2, h3⟩
  · obtain ⟨f, hf, hc⟩ := hue
    exact absurd hc (h3.apart.2 f hf)

/-- `OutCalled` up to `T₁`, and some more epochs: over in time or `OutLift`. -/
theorem lift_of_called (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : OutCalled r α c b b' l l' X t T₁) (hE : r.EpochsBetween (dropEpochs J N (SevenStartEnds.size δ w.1)) T₁ T) : OutLift r α c b b' l l' X t T := by
  have TT := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, hu, h4 | h4⟩ := h.back
  · exact ⟨⟨h.old, u, σ, ⟨h1, h2, h3.trans TT⟩, hu, .inl h4⟩, u, σ, ⟨h1, h2, h3.trans TT⟩, hu, .inl h4⟩
  · obtain ⟨hM, H, τ, v, x, ⟨v1, v2, v3, v4⟩, F, S, L⟩ := falsely_or_lift O n8 hB hN hJ h4 (epochs_earlier h3 hE)
    obtain ⟨H₀, a1, a2, τ₀, a3, a4, a5⟩ := h4
    exact ⟨⟨h.old, u, σ, ⟨h1, h2, h3.trans TT⟩, hu, .inr ⟨H₀, a1, a2, τ₀, a3, a4.trans TT, a5⟩⟩, u, x, ⟨h1, by omega, v4⟩, hu, .inr ⟨hM, H, τ, v, ⟨by omega, v2, v3⟩, F, S, L⟩⟩

/-- The epochs of `over_or_outLift`. -/
@[irreducible] def liftEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := SevenLastHomeOutBack.lateEpochs n κ ρ B J N S + dropEpochs J N S

/-- **`OutLeft` at the first last step: over in time or `OutLift`**, any even `n ≥ 8`, any colours. -/
theorem over_or_outLift (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (liftEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ OutLift r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  unfold liftEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutBack.over_or_outCalled D n8 hF hB hN hJ K st first hE₁ home home' R h with ⟨v, hv, h⟩ | h
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (lift_of_called ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩ n8 hB hN hJ h hE₂)

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutLift`, or `InLess` as it is. -/
def HomeLift (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutLift r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeLift` for one of the leaders. -/
theorem over_or_homeLift (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (liftEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeLift r α c b b' l l' t T ∨ HomeLift r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold liftEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutBack.over_or_homeCalled D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, .inl (lift_of_called O n8 hB hN hJ h hE₂)⟩)
  · exact .inr (.inl ⟨X, R, .inr h⟩)
  · exact .inr (.inr ⟨X, R, .inl (lift_of_called O.symm n8 hB.symm hN hJ h hE₂)⟩)
  · exact .inr (.inr ⟨X, R, .inr h⟩)

end time
end SevenLastHomeOutHalfway
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
