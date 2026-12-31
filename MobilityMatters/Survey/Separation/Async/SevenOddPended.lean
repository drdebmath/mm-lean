module

public import MobilityMatters.Survey.Separation.Async.SevenOddSignal
public import MobilityMatters.Survey.Separation.Async.SevenOddEntry

/-!
# Seventh revision, seven robots, two colours: a signal for a follower that is lower than its level, and a follower that rises

`SevenOddSignal.signal_ends` ends the run after a signal for the waiting follower `f` under four points of its hypothesis `Signal`: `f` is on the level `v` (1), two other followers rest (2), a follower that is the only one of its colour
(`Alone`) has no target above its place (3), and if the leader goes down, these two are on `v` (4).  This file refutes point 3 and weakens point 1.

**Results.**

* `raised_signal`: **point 3 does not follow from an `Entry`.**  There is an admitted run of seven robots with an `Entry`, the start not over and `f` near the height of the entry, in which `f` *Looks* at a signal under `v` while the only follower
  of the rank `2` has a target above its place.  The signal is for the wrong rank.  In the same run `f` can be lower than `v` or on `v` (`p ≤ v` is free), so **a signal with `f` lower than its level does occur**.
* `low_ends`: `signal_ends` with `f` on `v` **or lower**.  The bounds on all heights are read from another follower `g` on `v`, which has not risen (`not_up`).  One more case is left in the conclusion: `f` is lower than `v`, the leader does not go
  down, and every other follower with a partner of its colour is on its right row for `v`.
* `answered_apart`: when `f` is served (`Answered`) and two followers have old targets, the state is **not** a start of `SevenOddServed.pending`: the leader is on a signal point, not on the middle column as `Served` says, and `pending` asks that
  all robots but one rest.

**What this does not say.**  Item (1) of task 7540, fewer than two other followers at rest, is **open**, in both directions.  Points 2, 3 and 4 are still hypotheses of `low_ends`; by `raised_signal` point 3 cannot be derived.  Point 4 is neither
derived nor refuted.  `raised_signal` does not say that the run is long: it is a counterexample to point 3, not to a bound on the epochs.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision (`RevisedSeven`), not the program of the paper; rule W is ours.
The run, the statements, the states and the numbers here are ours and are not in the paper.

## The run of `raised_signal`

Write `D k = sin (kπ/14) / 3` and `C k = cos (kπ/14) / 3`.  The leader (robot `3`) and robot `2`, in the column `-1`, have the rank `2`; the five others have the rank `1`.  So robot `2` is `Alone`.  `f` is robot `4`, in the column `1`.
The heights are `-1/10 ≤ p ≤ v ≤ -3/40`, the entry is on the height `0`, and `δ ≤ 1/100`.

1. The leader starts at `-3/5`, *Looks* and goes to the middle column.  It passes `-2/5`; this is the `Entry`.  All followers *Look* there and get targets by rule W: `f` the target `p`, the others `v`.
2. The leader comes to `(0, 0)`.  All followers are still on `0`, so it goes towards the right signal point of `f`.  It is stopped at the abscissa `C 2`, at the height `-(C 2 / C 1) D 1`, about `-0.07`.
3. Before it moves, robot `2` comes to `v` and *Looks*: the leader is on the middle column and all others are on `0`.  This is a last signal, and robot `2` gets the target `0`, above its place (`raises`).
4. The leader moves to its stop, and the other followers fall to their targets, `f` to `p`.
5. The leader sees places that are not sound and goes straight down.  It is stopped at the height `v - D 2`: this is the signal point of `f` for the **wrong** rank `2` under `v`.
6. The leader rests, all others but robot `2` rest, and `f` *Looks* and obeys.  Robot `2` has still its target `0`.

From the `Entry` to the end of step 5 no state is over (`fresh_open`).

## Status

`Run`, `Near f`, `Open` and `Signal` are as in `SevenOddSignal`: `Run` is `0 < δ`, admitted run, `n = 7`, two colours or more, `palette` of size `2`, an `Entry` at `s`, `l` leads the middle column at `s`, `f ≠ l`, `f` not `Alone`; `Near f` is:
from `s` to the last time of the statement `f` is at most `1/10` lower than at `s`; `Open` is: the start is not `Over` at these times.  `Fix` is the hypothesis on places of `SevenOddHeld`.  `Low` is `Signal` with `f` on `v` or lower in place of point 1:
at `t` `f` *Looks*, the leader is on its signal point for the rank `k` (`1` or `2`) under `v`, all other followers are good for `v`, and points 2, 3 and 4 hold.

| statement | status | hypotheses |
|---|---|---|
| `raises` | PROVED | odd `n ≥ 5`, a frame, `l` leads and is on `(0, H)`; all followers but `i` are on `H` and have one colour, not that of `l`; none is nearer than `i`; two of them have different distances; `i` is under `H` by at most `1/4` |
| `raised_chain` | PROVED | `n = 7`, the colours above, `0 ≤ q ≤ 1/100` (`q` is the least distance before an early stop), `-1/10 ≤ p ≤ v ≤ -3/40` |
| `fresh_open` | PROVED | a state `Fresh`, `n = 7`, the colours above |
| `raised_signal`: point 3 of `Signal` after an `Entry` is **REFUTED** | PROVED | `n = 7`, the colours above, spacing `1`, `0 < δ ≤ 1/100`, `-1/10 ≤ p ≤ v ≤ -3/40` |
| `road_look`, `Road.move`, `Road.signal` | PROVED | `Fix`; for a move `f` and `g` do not rise; for `signal` the leader on the signal point of `f` under the height of `g`, `f` less than `3/2` under `g` |
| `not_both` | PROVED | `Fix`, two colours, two different followers |
| `not_up` | PROVED | `Run`, `Near f` and `Open` before `t`, `g ≠ l` not `Alone` |
| `road_run` | PROVED | `Run`, `Near f` and `Near g` before `t`, `g ≠ l` not `Alone` |
| `low_state` | PROVED | `Run`, `Near f`, `Open`, `Low`, a follower `g`, not `l`, not `Alone`, on `v` at `t` |
| `low_ends` | PROVED | `Run`, `Near f`, `Open`, `Low`, `257` times `epochs` epochs from `t`; **alternatives in the conclusion**: those of `signal_ends`, and the case named above |
| `answered_apart` | PROVED | `Answered`, `Fix`, `f ≠ l`, two robots with a pending move |
| point 4 of `Signal` after an `Entry` | OPEN | |
| fewer than two other followers at rest | OPEN | |
| the last case of `low_ends`; `Answered` with two old targets | OPEN | |
| `SevenOddLeft.LooseTwo` | OPEN, not attempted | |

**No search was run for this file.**  The run was found by hand, and the theorem proves every step of it.

## Open, with remarks by hand that are not proved

1. **Fewer than two other followers at rest.**  Step 2 of the run of `SevenOddEntry` is such a signal: `a` is called for the wrong rank under `0` while the others still have targets of rule W.  There the run goes on: the others come to `Z`, `a`
   passes its row under `Z`, and the leader shows it a second signal, now the right one.  So the end is not reached from the first signal alone.  Every further level costs some of the `1/10` of rule W, but by any small amount, so a bound on the number of
   levels needs one more argument.  We have neither a bound nor a long run.
2. Point 4: whether the leader can go down from the signal point of `f` while one of the two followers at rest is on its row.
3. The last case of `low_ends`.  We do not know if it occurs: `f` would have to stop on `v` on its way to an old target of rule W while all others are served.
4. What follows a signal while an `Alone` follower has a target above its place, as in `raised_signal`.  `low_ends` and `signal_ends` assume point 3, so they do not cover this run; `LooseTwo` needs this case.
5. After `Answered` with two other old targets.  A theorem from there has to start with the leader on a signal point and with two pending followers.

Import closure: 149 files of `MobilityMatters`, this one included.
-/

@[expose] public section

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

namespace SevenOddPended

/-! ## A last signal that raises a follower, by the literal rule -/

section rule

open Settle (Cells)
open SevenOver (homeAt_iff waitAt_iff view_pts)
open SevenSideEnds (foll_of onCol_of own_zero)
open SevenCalledEnds (inner_ne)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i a b : Fin n} {col : Fin n → Fin m} {c : Fin m} {H σ : ℝ} {Q : GridView m}

/-- **A follower is raised by a last signal** (literal rule).  The leader is on `(0, H)`, all followers but `i` have one colour `c`, not that of the leader, and are on `H`; `i` is a nearest follower and at most `1/4` lower.  Then `i` takes the
others to be on their row and `c` for its own colour, and goes up to `H`. -/
theorem raises (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (hi : i ≠ l) (hcl : c ≠ col l) (hx : x l = (0, H))
    (oth : ∀ j, j ≠ l → j ≠ i → (x j).2 = H ∧ col j = c) (near : ∀ j, j ≠ l → |(x i).1| ≤ |(x j).1|)
    (al : a ≠ l) (ai : a ≠ i) (bl : b ≠ l) (bi : b ≠ i) (hab : |(x a).1| < |(x b).1|) (h1 : H - 1 / 4 ≤ (x i).2) (h2 : (x i).2 < H)
    (hQ : Sight (lower (x i).2 x) col i Q) : GridStep σ n (palette col) Q (x i).1 ((x i).1, H - (x i).2) := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  have hv := view_pts hQ
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho hn hc hl).2 h
  have fi := inn i hi
  have fo := foll_of fi
  have hcK : c ∈ palette col := by rw [← (oth a al ai).2]; exact mem_palette col a
  have x0 : (x l).1 = 0 := by rw [hx]
  have n0 : Near (0 : ℝ) 0 := by unfold Near; norm_num
  have w0 : Wide (0 : ℝ) 0 := by have := hl.2; rwa [x0] at this
  have ne0 : ∀ {u : ℝ}, Foll n u → u ≠ 0 := fun hu e' => hu 0 hb (by rw [e']; exact n0)
  obtain ⟨d, hd⟩ : ∃ d, d = H - (x i).2 := ⟨_, rfl⟩
  have d0 : 0 < d := by linarith
  have d1 : d ≤ 1 / 4 := by linarith
  set K := palette col with hK
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ, row Ξ (rk K c) = d := ⟨d + ((rk K c : ℕ) + 1 / 2), by unfold row; ring⟩
  have memQ : ∀ q ∈ Q, q = (((0 : ℝ), d), col l) ∨ ∃ j, j ≠ l ∧ j ≠ i ∧ q = (((x j).1, d), c) := fun q hq => by
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    by_cases hjl : j = l
    · subst hjl
      exact .inl (Prod.ext (Prod.ext x0 (by show (x j).2 - _ = d; rw [hx, hd])) rfl)
    · exact .inr ⟨j, hjl, hj, Prod.ext (Prod.ext rfl (by show (x j).2 - _ = d; rw [(oth j hjl hj).1, hd])) (oth j hjl hj).2⟩
  have lQ : (((0 : ℝ), d), col l) ∈ Q := by
    have h : (lower (x i).2 x l, col l) = (((0 : ℝ), d), col l) := Prod.ext (Prod.ext x0 (by show (x l).2 - _ = d; rw [hx, hd])) rfl
    rw [← h]; exact hQ.mem hi.symm
  have oQ : ∀ j, j ≠ l → j ≠ i → (((x j).1, d), c) ∈ Q := fun j hjl hj => by
    have h : (lower (x i).2 x j, col j) = (((x j).1, d), c) := Prod.ext (Prod.ext rfl (by show (x j).2 - _ = d; rw [(oth j hjl hj).1, hd])) (oth j hjl hj).2
    rw [← h]; exact hQ.mem hj
  have ht : tidy n Q = Q := tidy_eq fun q hq b' hb' hw => by
    obtain rfl := (base_odd ho).1 hb'
    rcases memQ q hq with rfl | ⟨j, h, -, rfl⟩
    · exact n0
    · exact absurd hw (inn j h 0 hb)
  have offc : ∀ u h : ℝ, off K Ξ ((u, h), c) = h - d := fun u h => by unfold off; rw [hΞ]
  -- the view with the own colour `c`
  have memS : ∀ q ∈ insert (((x i).1, (0 : ℝ)), c) Q, q = (((x i).1, (0 : ℝ)), c) ∨ q = (((0 : ℝ), d), col l) ∨ ∃ j, j ≠ l ∧ j ≠ i ∧ q = (((x j).1, d), c) :=
    fun q hq => (Finset.mem_insert.1 hq).imp_right (memQ q)
  have hue : ∀ q ∈ insert (((x i).1, (0 : ℝ)), c) Q, Foll n q.1.1 → q.2 = c := fun q hq hf => by
    rcases memS q hq with rfl | rfl | ⟨j, -, -, rfl⟩
    · rfl
    · exact absurd n0 (hf 0 hb)
    · rfl
  have clo : ∀ q ∈ insert (((x i).1, (0 : ℝ)), c) Q, Foll n q.1.1 → |(x i).1| ≤ |q.1.1| := fun q hq hf => by
    rcases memS q hq with rfl | rfl | ⟨j, h, -, rfl⟩
    · exact le_rfl
    · exact absurd n0 (hf 0 hb)
    · exact near j h
  have own : (((x i).1, (0 : ℝ)), c) ∈ insert (((x i).1, (0 : ℝ)), c) Q := Finset.mem_insert_self _ _
  have call : Calls n K (insert (((x i).1, (0 : ℝ)), c) Q) Ξ (((x i).1, (0 : ℝ)), c) 0 :=
    ⟨hb, fun q hq hf _ => by rw [sub_zero, sub_zero]; exact clo q hq hf, .inl ⟨by rw [offc]; linarith, own_zero _⟩⟩
  have pat : OnePattern n K (insert (((x i).1, (0 : ℝ)), c) Q) Ξ := by
    refine ⟨⟨⟨_, Finset.mem_insert_of_mem (oQ a al ai), foll_of (inn a al), hΞ.symm⟩, fun q hq hf => ?_, fun q hq q' hq' hf hf' _ _ _ => by rw [hue q hq hf, hue q' hq' hf']⟩,
      fun q hq q' hq' hf hf' _ _ => by rw [hue q hq hf, hue q' hq' hf']⟩
    rcases memS q hq with rfl | rfl | ⟨j, h, -, rfl⟩
    · exact ⟨by rw [offc, zero_sub, abs_neg, abs_of_pos d0]; exact d1, fun _ => ⟨0, call⟩⟩
    · exact absurd n0 (hf 0 hb)
    · rw [offc, sub_self, abs_zero]; exact ⟨by norm_num, fun h => absurd rfl h⟩
  have only : ∀ Ξ', OnePattern n K (insert (((x i).1, (0 : ℝ)), c) Q) Ξ' → Ξ' = Ξ := fun Ξ' h => by
    have mb := Finset.mem_insert_of_mem (b := (((x i).1, (0 : ℝ)), c)) (oQ b bl bi)
    have h0 : off K Ξ' (((x b).1, d), c) = 0 := by
      by_contra hne
      obtain ⟨b', hb', hC, -⟩ := (h.1.2.1 _ mb (foll_of (inn b bl))).2 hne
      obtain rfl := (base_odd ho).1 hb'
      have := hC _ (Finset.mem_insert_of_mem (oQ a al ai)) (foll_of (inn a al)) rfl
      rw [sub_zero, sub_zero] at this
      exact absurd hab (not_lt.2 this)
    unfold off row at h0
    unfold row at hΞ
    simp only at h0; linarith
  have illegal : ¬ Legit n K (insert (((x i).1, (0 : ℝ)), c) Q) Ξ := fun h =>
    hcl (h _ own fo 0 call _ (Finset.mem_insert_of_mem lQ) n0).symm
  have hR : Reading n K (insert (((x i).1, (0 : ℝ)), c) (tidy n Q)) Ξ := by
    rw [ht]
    exact ⟨pat, .inr fun Ξ' h => by rw [only Ξ' h]; exact illegal, fun Ξ' h _ => (only Ξ' h).le⟩
  have hRep : Reply n K (insert (((x i).1, (0 : ℝ)), c) (tidy n Q)) (x i).1 c Ξ ((x i).1, H - (x i).2) := by
    rw [ht]
    refine .inr ⟨fun h => h.1 ho, .inr ⟨?_, by rw [hΞ, hd]⟩⟩
    rintro ⟨⟨b', hb', -, q, hq, q1, q2, -⟩, -⟩
    obtain rfl := (base_odd ho).1 hb'
    rcases memS q hq with rfl | rfl | ⟨j, h, -, rfl⟩
    · exact ne0 fo q1
    · exact hcl q2.symm
    · exact ne0 (foll_of (inn j h)) q1
  refine .inr ⟨?_, .inr ⟨?_, .inl ⟨fi, .inl ⟨?_, .inr ⟨?_, .inr ⟨?_, .inl ⟨⟨c, hcK, Ξ, hR⟩, c, hcK, Ξ, hR, hRep⟩⟩⟩⟩⟩⟩⟩
  · rintro ⟨V, h⟩
    have h := (homeAt_iff hv).1 h
    have e1 := h.1 i fi
    have e2 := h.1 a (inn a al)
    rw [(oth a al ai).1] at e2
    linarith
  · rintro ⟨V, h⟩
    have h := (((waitAt_iff hv).1 h).1 0 l hl).1
    rw [SevenRow.offs_mid, x0, abs_zero] at h
    norm_num at h
  · -- the gate, with the colour `c` for the leader too
    have memP : ∀ q ∈ Paint n (fun _ => c) (insert (((x i).1, (0 : ℝ)), c) Q), q = (((x i).1, (0 : ℝ)), c) ∨ q = (((0 : ℝ), d), c) ∨
        ∃ j, j ≠ l ∧ j ≠ i ∧ q = (((x j).1, d), c) := fun q hq => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      rcases memS p hp with rfl | rfl | ⟨j, h, h', rfl⟩
      · exact .inl (Prod.ext rfl (by simp))
      · exact .inr (.inl (Prod.ext rfl (ite_eq_right fun h => h 0 hb w0)))
      · exact .inr (.inr ⟨j, h, h', Prod.ext rfl (by simp)⟩)
    have pin : ∀ q ∈ insert (((x i).1, (0 : ℝ)), c) Q, (q.1, c) ∈ Paint n (fun _ => c) (insert (((x i).1, (0 : ℝ)), c) Q) := fun q hq =>
      Finset.mem_image.2 ⟨q, hq, Prod.ext rfl (by
        by_cases h : Inner n q.1.1
        · exact (ite_eq_left h).trans (hue q hq (foll_of h))
        · exact ite_eq_right h)⟩
    have wide : ∀ b', Base n b' → ∀ q ∈ Paint n (fun _ => c) (insert (((x i).1, (0 : ℝ)), c) Q), Wide q.1.1 b' → b' = 0 ∧ q = (((0 : ℝ), d), c) := by
      intro b' hb' q hq hw
      obtain rfl := (base_odd ho).1 hb'
      rcases memP q hq with rfl | rfl | ⟨j, h, -, rfl⟩
      · exact absurd hw (fi 0 hb)
      · exact ⟨rfl, rfl⟩
      · exact absurd hw (inn j h 0 hb)
    refine ⟨c, hcK, fun _ => c, fun _ => hcK, fun b' hb' q hq hw => ?_, Ξ, .inr ⟨fun q hq hf => ?_, fun b' hb' q hq hw => ?_⟩⟩
    · obtain ⟨rfl, rfl⟩ := wide b' hb' q hq hw
      refine ⟨n0, ?_⟩
      unfold Outside; rw [ite_eq_left rfl]; norm_num
    · rcases memP q hq with rfl | rfl | ⟨j, h, -, rfl⟩
      · refine ⟨by rw [offc, zero_sub, abs_neg, abs_of_pos d0]; exact d1, fun _ => ⟨fun q' hq' hf' _ => ?_, ⟨0, _, pin _ (Finset.mem_insert_of_mem lQ), w0, rfl, hb, ?_, ?_⟩, ?_⟩⟩
        · rcases memP q' hq' with rfl | rfl | ⟨j, -, -, rfl⟩ <;> rfl
        · intro q' hq' hf' _
          rw [sub_zero, sub_zero]
          rcases memP q' hq' with rfl | rfl | ⟨j, h, -, rfl⟩
          · exact le_rfl
          · exact absurd n0 (hf' 0 hb)
          · exact near j h
        · exact .inl ⟨by rw [offc]; linarith, own_zero _⟩
        · intro b' hb' q' hq' hw
          obtain ⟨rfl, rfl⟩ := wide b' hb' q' hq' hw
          exact ⟨fun h => absurd h (by rw [offc]; linarith), fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
      · exact absurd n0 (hf 0 hb)
      · rw [offc, sub_self, abs_zero]; exact ⟨by norm_num, fun h => absurd rfl h⟩
    · obtain ⟨rfl, rfl⟩ := wide b' hb' q hq hw
      exact .inl ⟨⟨_, pin _ own, fo, rfl⟩, rfl, hΞ.symm⟩
  · -- no signal from the middle column
    rw [ht]
    rintro ⟨t', b', hb', q, hq, hN, Ξ', k, ⟨h, k1, k2, -⟩, -⟩
    obtain rfl := (base_odd ho).1 hb'
    rcases memQ q hq with rfl | ⟨j, h', -, rfl⟩
    · exact (SevenRow.sig_circle ho (onCol_of hn hc fi) fo k1 k2 Ξ').2.2 (congrArg Prod.fst h).symm
    · exact foll_of (inn j h') 0 hb hN
  · rintro ⟨b', hb', q, hq, hw, hne⟩
    obtain rfl := (base_odd ho).1 hb'
    rcases memQ q hq with rfl | ⟨j, h', -, rfl⟩
    · exact hne rfl
    · exact inn j h' 0 hb hw

end rule

/-! ## The run -/

section run

open Settle (Cells lead_one)
open SevenOver (view_pts homeAt_iff waitAt_iff WaitX HomeX)
open SevenRow (offs_mid)
open SevenSideEnds (foll_of onCol_of team_near)
open SevenCalledEnds (inner_ne)
open SevenColumnFixed (View)
open SevenColumnFirst (sight_ex obeys_any)
open SevenLossRun (Act leads_of toward_down look_full move_full break_step bottom_ex sound_weak serve_order)
open SevenIdleLoss (look_act)
open SevenOddLoose (Go)
open SevenOddEntry (odd7 seven seat st hts st_l st_f half_seven st_cells st_leads upd_st upd_lead C D bounds card_hue seat_two seat_four sig_two sig_four far hts_g near_two goes_first level
  level_f level_hts level_cells level_leads passing)

/-- The colours: the leader (robot `3`) and robot `2` have rank `2`, the other followers rank `1`. -/
def tint : Fin 7 → Fin 2 := ![0, 0, 1, 1, 0, 0, 0]

theorem tint_twice : ∀ i : Fin 7, ∃ j, j ≠ i ∧ tint j = tint i := by decide

theorem tint_two : ∃ i j : Fin 7, tint i ≠ tint j := ⟨0, 2, by decide⟩

theorem card_tint : (palette tint).card = 2 := by decide

theorem rk_tint (j : Fin 7) : rk (palette tint) (tint j) = (tint j : ℕ) + 1 := by
  have : palette tint = Finset.univ := by unfold palette; decide
  rw [this]; unfold rk; revert j; decide

theorem row_tint (Ξ : ℝ) (j : Fin 7) : rowOf tint Ξ j = Ξ - (((tint j : ℕ) : ℝ) + 3 / 2) := by
  show Ξ - (((rk (palette tint) (tint j) : ℕ) : ℝ) + 1 / 2) = _
  rw [rk_tint]; push_cast; ring

theorem tint_sig_two (Ξ : ℝ) (k : ℕ) : sig 7 (palette tint).card 0 Ξ (seat 2) k = (-C k, Ξ - D k) := by
  rw [card_tint, ← card_hue]; exact sig_two Ξ k

theorem tint_sig_four (Ξ : ℝ) (k : ℕ) : sig 7 (palette tint).card 0 Ξ (seat 4) k = (C k, Ξ - D k) := by
  rw [card_tint, ← card_hue]; exact sig_four Ξ k

/-- How far below home the leader is stopped, on the ray to the right signal point of robot `4`, at the abscissa of the wrong one. -/
def pit : ℝ := C 2 / C 1 * D 1

/-- The place of that stop. -/
def halt : ℝ × ℝ := (C 2, -pit)

theorem pit_bounds : 0.067 ≤ pit ∧ pit ≤ 0.071 ∧ C 2 / C 1 * C 1 = C 2 ∧ 0 ≤ C 2 / C 1 ∧ C 2 / C 1 ≤ 1 := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, -, ⟨d1, d2⟩, -⟩ := bounds
  have h0 : 0 < C 1 := by linarith
  have p0 : 0.918 ≤ C 2 / C 1 := (le_div_iff₀ h0).2 (by linarith)
  have p1 : C 2 / C 1 ≤ 0.941 := (div_le_iff₀ h0).2 (by linarith)
  obtain ⟨q1, q2⟩ := SevenOddEntry.between (by norm_num) p0 p1 (by norm_num) d1 d2
  norm_num at q1 q2
  refine ⟨?_, ?_, div_mul_cancel₀ _ h0.ne', by linarith, by linarith⟩ <;> unfold pit <;> linarith

variable {q p v : ℝ} {L M : ℝ × ℝ} {h k : Fin 7 → ℝ}

/-- **What all states of the run have**: the followers are at most `1/10` under the row `0`; the leader is not on a home line; and either it is far out, or it is on the middle column with a pending move of a follower, or robot `2` is on its way up. -/
def Fresh (s : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ)) : Prop :=
  ∃ L M h k, s = (st L h, st M k) ∧ |L.1| ≤ 2 / 5 ∧ |M.1| < 2 / 5 ∧ (∀ j, j ≠ 3 → -(1 / 10) ≤ h j ∧ h j ≤ 0) ∧
    (L.1 = 0 ∨ ∃ f, f ≠ 3 ∧ L.2 < h f + |L.1| / 4) ∧ (1 / 3 ≤ |L.1| ∨ (L.1 = 0 ∧ ∃ f, f ≠ 3 ∧ k f ≠ h f) ∨ h 2 < k 2)

/-- Heights of the three groups. -/
theorem hts_of {P : ℝ → Prop} {a c g : ℝ} (h2 : P a) (h4 : P c) (hg : P g) : ∀ j, j ≠ 3 → P (hts a c g j) := fun j hj => by
  by_cases j2 : j = 2
  · subst j2; exact h2
  by_cases j4 : j = 4
  · subst j4; exact h4
  rw [hts_g j j2 hj j4]; exact hg

/-- Robot `2` at another height. -/
theorem upd_two {a c g b : ℝ} : Function.update (st L (hts a c g)) 2 (seat 2, b) = st L (hts b c g) :=
  upd_st (by decide) rfl fun j h2 h3 => by
    by_cases h4 : j = 4
    · subst h4; rfl
    · rw [hts_g j h2 h3 h4, hts_g j h2 h3 h4]

theorem abs_two : |C 2| = C 2 := abs_of_pos (by have := bounds.2.1.1; linarith)

/-- Such a state with the leader off the middle column and robot `2` on its way up. -/
theorem fresh_up (hL : |L.1| = C 2) (hM : |M.1| = C 2) (hh : ∀ j, j ≠ 3 → -(1 / 10) ≤ h j ∧ h j ≤ 0) (h0 : L.2 < h 0 + C 2 / 4) (h2 : h 2 < k 2) : Fresh (st L h, st M k) := by
  have b := bounds.2.1
  exact ⟨L, M, h, k, rfl, by rw [hL]; linarith, by rw [hM]; linarith, hh, .inr ⟨0, by decide, by rw [hL]; exact h0⟩, .inr (.inr h2)⟩

/-- Such a state with the leader at home. -/
theorem fresh_home (hM : |M.1| < 2 / 5) (hh : ∀ j, j ≠ 3 → -(1 / 10) ≤ h j ∧ h j ≤ 0) {f : Fin 7} (hf : f ≠ 3) (hk : k f ≠ h f) : Fresh (st (0, 0) h, st M k) :=
  ⟨(0, 0), M, h, k, rfl, by show |(0 : ℝ)| ≤ _; rw [abs_zero]; norm_num, hM, hh, .inl rfl, .inr (.inl ⟨rfl, f, hf, hk⟩)⟩

/-- The targets after the looks of rule W of the robots in `S`; the leader is on its way to `(0, 0)`. -/
def aims (v p : ℝ) (S : Finset (Fin 7)) : Fin 7 → ℝ × ℝ := st (0, 0) fun j => if j ∈ S then hts v p v j else 0

/-- **Rule W for one follower**, while the leader passes `(-2/5, 0)`. -/
theorem drop_look (hq : 0 ≤ q ∧ q ≤ 1 / 100) (hp : -(1 / 10) ≤ p) (hpv : p ≤ v) (hv : v ≤ -(3 / 40)) {i : Fin 7} (h3 : i ≠ 3) {S : Finset (Fin 7)} (hS : i ∉ S) :
    Act tint q (level (-(2 / 5)), aims v p S) (level (-(2 / 5)), aims v p (insert i S)) := by
  obtain ⟨b1, b2⟩ : -(1 / 10) ≤ hts v p v i ∧ hts v p v i ≤ -(3 / 40) :=
    hts_of (P := fun t => -(1 / 10) ≤ t ∧ t ≤ -(3 / 40)) ⟨by linarith, hv⟩ ⟨hp, by linarith⟩ ⟨by linarith, hv⟩ i h3
  have p25 : |(-(2 / 5) : ℝ)| ≤ 1 / 2 := by rw [passing]; norm_num
  have hc := level_cells p25
  have hl := level_leads p25
  have xi := level_f (-(2 / 5)) h3
  have xl : level (-(2 / 5)) 3 = (-(2 / 5), 0) := rfl
  have inn : ∀ {f}, Inner 7 (level (-(2 / 5)) f).1 ↔ f ≠ 3 := inner_ne odd7 seven hc hl
  obtain ⟨Q, hQ⟩ := sight_ex (level (-(2 / 5))) tint i (level (-(2 / 5)) i).2
  have hw := view_pts hQ
  have hwt : WaitX (level (-(2 / 5))) (0 + (level (-(2 / 5)) i).2) := by
    rw [xi]
    refine ⟨fun b l h => ?_, fun f hf => ?_⟩
    · obtain rfl := (base_odd odd7).1 h.1
      obtain rfl := lead_one seven hc h hl
      rw [xl, offs_mid]
      exact ⟨passing, by norm_num⟩
    · rw [level_f _ (inn.1 hf)]; norm_num
  have hwt := (waitAt_iff hw).2 hwt
  have hs : GridStep 1 7 (palette tint) Q (level (-(2 / 5)) i).1 ((level (-(2 / 5)) i).1, 0 - 1 / 10) := by
    refine .inr ⟨?_, .inl ⟨⟨0, hwt⟩, 0, hwt, .inl ⟨inn.2 h3, rfl⟩⟩⟩
    rintro ⟨H, h⟩
    obtain ⟨h1, h2, -⟩ := (homeAt_iff hw).1 h
    have a1 := h1 0 (inn.2 (by decide))
    have a2 := (h2 0 3 hl).2
    rw [level_f _ (by decide)] at a1
    rw [xl, offs_mid] at a2
    have a1 : (0 : ℝ) = _ := a1
    have a2 : (0 : ℝ) = _ + |(-(2 / 5) : ℝ)| / 4 := a2
    rw [passing] at a2
    linarith
  have hy : aims v p S i = level (-(2 / 5)) i := by
    rw [xi]; unfold aims; rw [st_f h3]; simp only [hS, ite_false]
  refine look_act (z := (seat i, hts v p v i)) hy hQ hs (upd_st h3 (by simp) fun j hj _ => by simp [hj]).symm ?_
  rw [xi]
  have := toward_down (p := (seat i, (0 : ℝ))) (D := 0 - 1 / 10) (w := hts v p v i) (by norm_num) (by linarith) (by linarith) hq.1 (by linarith [hq.2])
  rwa [show ((seat i, (0 : ℝ)).1, (seat i, (0 : ℝ)).2 + hts v p v i) = (seat i, hts v p v i) from by rw [zero_add]] at this

/-- A chain of literal events through states `Fresh`. -/
abbrev Chain (q : ℝ) := Relation.ReflTransGen (Go tint q Fresh)

theorem fresh_out (S : Finset (Fin 7)) : Fresh (level (-(2 / 5)), aims v p S) :=
  ⟨(-(2 / 5), 0), (0, 0), _, _, rfl, by show |(-(2 / 5) : ℝ)| ≤ _; rw [passing], by show |(0 : ℝ)| < _; rw [abs_zero]; norm_num, fun _ _ => ⟨by norm_num, le_rfl⟩,
    .inr ⟨0, by decide, by show (0 : ℝ) < 0 + |(-(2 / 5) : ℝ)| / 4; rw [passing]; norm_num⟩, .inl (by show _ ≤ |(-(2 / 5) : ℝ)|; rw [passing]; norm_num)⟩

theorem drop_looks (hq : 0 ≤ q ∧ q ≤ 1 / 100) (hp : -(1 / 10) ≤ p) (hpv : p ≤ v) (hv : v ≤ -(3 / 40)) (S : Finset (Fin 7)) :
    Chain q (level (-(2 / 5)), aims v p ∅) (level (-(2 / 5)), aims v p S) := by
  induction S using Finset.induction_on with
  | empty => exact .refl
  | insert i S hi ih =>
    by_cases h : i = 3
    · have e1 : aims v p (insert i S) = aims v p S := funext fun j => by
        by_cases h3 : j = 3
        · rw [h3]; rfl
        unfold aims; rw [st_f h3, st_f h3]
        simp only [Finset.mem_insert, show j ≠ i from fun e' => h3 (e'.trans h), false_or]
      rw [e1]; exact ih
    · exact ih.tail ⟨drop_look hq hp hpv hv h hi, fresh_out _⟩

/-- The followers in `S` arrive, one after the other. -/
theorem arrive (hF : ∀ S : Finset (Fin 7), 2 ∉ S → Fresh (st L (fun j => if j ∈ S then k j else h j), st M k)) (S : Finset (Fin 7)) :
    2 ∉ S → Chain q (st L h, st M k) (st L (fun j => if j ∈ S then k j else h j), st M k) := by
  induction S using Finset.induction_on with
  | empty => intro _; simp only [Finset.notMem_empty, ite_false]; exact .refl
  | insert i S hi ih =>
    intro h2
    have ih := ih fun h => h2 (Finset.mem_insert_of_mem h)
    by_cases h3 : i = 3
    · have : st L (fun j => if j ∈ insert i S then k j else h j) = st L (fun j => if j ∈ S then k j else h j) := funext fun j => by
        by_cases hj : j = 3
        · rw [hj]; rfl
        · rw [st_f hj, st_f hj]
          simp only [Finset.mem_insert, show j ≠ i from fun e' => hj (e'.trans h3), false_or]
      rw [this]; exact ih
    · refine ih.tail ⟨?_, hF _ h2⟩
      have := move_full (col := tint) (q := q) (st L (fun j => if j ∈ S then k j else h j)) (st M k) i (st_f h3)
      rwa [upd_st h3 (h' := fun j => if j ∈ insert i S then k j else h j) (by simp) fun j hj _ => by simp [hj]] at this

/-- **From the level row the leader starts towards the right signal point of robot `4`**, and is stopped at the abscissa of the wrong one. -/
theorem start_out (hq : 0 ≤ q ∧ q ≤ 1 / 100) : Act tint q (st (0, 0) (hts 0 0 0), st (0, 0) k) (st (0, 0) (hts 0 0 0), st halt k) := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := pit_bounds
  have b := bounds.2.1
  have z0 : |((0, 0) : ℝ × ℝ).1| = 0 := abs_zero
  have hc := st_cells (L := (0, 0)) (h := hts 0 0 0) (by rw [z0]; norm_num)
  have hl := st_leads (L := (0, 0)) (h := hts 0 0 0) (by rw [z0]; norm_num)
  have hN : Near (st (0, 0) (hts 0 0 0) 3).1 0 := by rw [st_l]; unfold Near; norm_num
  have hT : Team (st (0, 0) (hts 0 0 0)) tint (Equiv.refl _) := team_near seven odd7 hc tint_two tint_twice hl hN
  have zero : ∀ j, j ≠ 3 → hts 0 0 0 j = 0 := hts_of (P := fun t => t = 0) rfl rfl rfl
  have esig : signalFor tint (st (0, 0) (hts 0 0 0)) 0 0 4 = (C 1, 0 - D 1) := by
    unfold signalFor; rw [st_f (by decide), rk_tint]; exact tint_sig_four 0 1
  obtain ⟨hS, hO⟩ := serve_order (g := 4) (s := 0) (Ξ := 0) odd7 hT hc hl hN (by decide) le_rfl zero_le_one (by rw [st_l]; unfold onWay; exact Prod.ext (by simp) (by simp))
    (fun j hj => .inl (by rw [st_f hj]; exact zero j hj)) (fun h => absurd h (lt_irrefl _)) ⟨0, 2, by decide, by decide, by decide⟩
  obtain ⟨Q, hQ⟩ := sight_ex (st (0, 0) (hts 0 0 0)) tint 3 (st (0, 0) (hts 0 0 0) 3).2
  obtain ⟨s, hs, -⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) (SevenHeightFinal.facts_of seven hc hQ)
  have e1 := goes_first odd7 hT hc hl rfl hS hO (p := 4) (by decide) (by rw [st_f (by decide), row_tint]; show (0 : ℝ) ≠ 0 - (((0 : ℕ) : ℝ) + 3 / 2); norm_num)
    (fun j hj h4 _ => by
      rw [st_f hj, st_f (by decide)]
      show |seat 4| < |seat j| ∨ |seat 4| = |seat j| ∧ seat j < seat 4
      rw [seat_four, abs_one]
      by_cases h2 : j = 2
      · subst h2; rw [seat_two]; exact .inr ⟨by norm_num, by norm_num⟩
      · exact .inl (by linarith [far j h2 hj h4])) hQ hs
  rw [esig] at e1
  refine look_act (z := halt) rfl hQ hs upd_lead.symm ?_
  rw [e1, st_l]
  refine ⟨C 2 / C 1, m4, m5, ?_, .inr ?_⟩
  · unfold halt partWay
    refine Prod.ext ?_ ?_
    · show C 2 = 0 + C 2 / C 1 * (C 1 - 0); linear_combination -m3
    · show -pit = 0 + C 2 / C 1 * (0 - D 1 - 0 + 0 - 0); unfold pit; ring
  · unfold Six.Service.sqDist halt
    show q ^ 2 ≤ (C 2 - 0) ^ 2 + (-pit - 0) ^ 2
    nlinarith

/-- **Robot `2`, alone of its colour, is lower than the others and goes up again.** -/
theorem goes_up (hv0 : -(1 / 10) ≤ v) (hv : v ≤ -(3 / 40)) : Act tint q (st (0, 0) (hts v 0 0), st halt (hts v p v)) (st (0, 0) (hts v 0 0), st halt (hts 0 p v)) := by
  have z0 : |((0, 0) : ℝ × ℝ).1| = 0 := abs_zero
  have hc := st_cells (L := (0, 0)) (h := hts v 0 0) (by rw [z0]; norm_num)
  have hl := st_leads (L := (0, 0)) (h := hts v 0 0) (by rw [z0]; norm_num)
  obtain ⟨Q, hQ⟩ := sight_ex (st (0, 0) (hts v 0 0)) tint 2 (st (0, 0) (hts v 0 0) 2).2
  have e2 : st (0, 0) (hts v 0 0) 2 = (seat 2, v) := st_f (by decide)
  have s2 : |seat 2| = 1 := by rw [seat_two]; norm_num
  have hs := raises (σ := 1) (c := 0) (H := 0) (a := 4) (b := 0) odd7 seven hc hl (i := 2) (by decide) (by decide) rfl
    (fun j hj h2 => by
      rw [st_f hj]
      by_cases h4 : j = 4
      · subst h4; exact ⟨rfl, rfl⟩
      · exact ⟨hts_g j h2 hj h4, by revert hj h2 h4; revert j; decide⟩)
    (fun j hj => by rw [e2, st_f hj]; show |seat 2| ≤ |seat j|; rw [s2]; exact not_lt.1 (near_two j hj)) (by decide) (by decide) (by decide) (by decide)
    (by rw [st_f (by decide), st_f (by decide)]; show |seat 4| < |seat 0|; rw [seat_four, abs_one]; linarith [far 0 (by decide) (by decide) (by decide)])
    (by rw [e2]; show 0 - 1 / 4 ≤ v; linarith) (by rw [e2]; show v < 0; linarith) hQ
  have := look_full (q := q) (y := st halt (hts v p v)) (by rw [e2]; exact st_f (by decide)) hQ hs
  rwa [show (((st (0, 0) (hts v 0 0) 2).1, 0 - (st (0, 0) (hts v 0 0) 2).2).1, ((st (0, 0) (hts v 0 0) 2).1, 0 - (st (0, 0) (hts v 0 0) 2).2).2 + (st (0, 0) (hts v 0 0) 2).2) =
    (seat 2, (0 : ℝ)) from by rw [e2]; exact Prod.ext rfl (by simp), upd_two] at this

/-- **The leader sees places that are not sound, goes straight down**, and is stopped at the wrong signal point of robot `4` under `v`. -/
theorem goes_deep (hq : 0 ≤ q ∧ q ≤ 1 / 100) (hp : -(1 / 10) ≤ p) (hpv : p ≤ v) (hv : v ≤ -(3 / 40)) :
    Act tint q (st halt (hts v p v), st halt k) (st halt (hts v p v), st (C 2, v - D 2) k) := by
  obtain ⟨m1, m2, -⟩ := pit_bounds
  obtain ⟨-, b, -, -, b', -⟩ := bounds
  have aL : |halt.1| = C 2 := abs_two
  have L0 : halt.1 ≠ 0 := by show C 2 ≠ 0; linarith
  have L2 : halt.2 = -pit := rfl
  have hc := st_cells (L := halt) (h := hts v p v) (by rw [aL]; linarith)
  have hl := st_leads (L := halt) (h := hts v p v) (by rw [aL]; linarith)
  obtain ⟨Q, hQ⟩ := sight_ex (st halt (hts v p v)) tint 3 (st halt (hts v p v) 3).2
  have e2 : st halt (hts v p v) 2 = (seat 2, v) := st_f (by decide)
  have low : ∀ j, j ≠ 3 → p ≤ (st halt (hts v p v) j).2 := fun j hj => by
    rw [st_f hj]; exact hts_of (P := fun t => p ≤ t) hpv le_rfl hpv j hj
  have hs : GridStep 1 7 (palette tint) Q (st halt (hts v p v) 3).1 (halt.1, p + pit - 2 * ((palette tint).card : ℝ) - 2) := by
    refine break_step odd7 hl (by rw [st_l, aL]; linarith) ?_ (fun S hV hS => ?_) hQ ?_
    · rintro ⟨H, h1, h2, -⟩
      have a1 := h1 2 ((inner_ne odd7 seven hc hl).2 (by decide))
      have a2 := (h2 0 3 hl).2
      rw [offs_mid, st_l, aL, L2] at a2
      rw [e2] at a1
      have a1 : v = H := a1
      linarith
    · obtain ⟨Ξ, h1, h2, h3⟩ := sound_weak odd7 seven hc hl (by rw [st_l]; exact L0) hV hS
      rw [st_l, L2] at h1
      have h1 := (abs_le.1 h1).1
      obtain rfl : v = Ξ := by
        rcases h2 2 (by decide) with h | h | h
        · rw [e2] at h; exact h
        · rw [e2, row_tint] at h
          have h : v = Ξ - (((1 : ℕ) : ℝ) + 3 / 2) := h
          push_cast at h; linarith
        · unfold signalFor at h
          rw [st_l, e2, rk_tint] at h
          have h : halt = sig 7 (palette tint).card 0 Ξ (seat 2) 2 := h
          rw [tint_sig_two] at h
          have : C 2 = -C 2 := congrArg Prod.fst h
          linarith
      rcases h3 with h3 | ⟨f, hf, s, s0, hx⟩
      · have h := h3 2 (by decide)
        rw [e2, row_tint] at h
        have h : v = v - (((1 : ℕ) : ℝ) + 3 / 2) := h
        push_cast at h; linarith
      · have fi := (inner_ne odd7 seven hc hl).2 hf
        have c2 : (signalFor tint (st halt (hts v p v)) 0 v f).2 < v :=
          (SevenRow.sig_circle odd7 (onCol_of seven hc fi) (foll_of fi) (rk_pos (mem_palette tint f)) (rk_le _ _) v).2.1
        have a2 : -pit = v + s * ((signalFor tint (st halt (hts v p v)) 0 v f).2 - v) := congrArg Prod.snd hx
        nlinarith
    · obtain ⟨j, hj, hjp, hB⟩ := bottom_ex (f := 4) odd7 seven hc hl (by decide) hQ
      have e : (st halt (hts v p v) j).2 = p := le_antisymm hjp (low j hj)
      rw [e, st_l, L2] at hB
      refine ⟨_, hB, ?_⟩
      unfold BreakAt
      rw [offs_mid, st_l, aL, card_tint]
      refine .inr ⟨by linarith, .inr ⟨by push_cast; linarith, .inr ⟨fun h => by linarith [h.2], Prod.ext rfl ?_⟩⟩⟩
      show p + pit - 2 * ((2 : ℕ) : ℝ) - 2 = _
      ring
  refine look_act (z := (C 2, v - D 2)) rfl hQ hs upd_lead.symm ?_
  have := toward_down (q := q) (p := halt) (D := p + pit - 2 * ((palette tint).card : ℝ) - 2) (w := v - D 2 + pit) (by rw [card_tint]; push_cast; linarith)
    (by rw [card_tint]; push_cast; linarith) (by linarith) hq.1 (by linarith [hq.2])
  rwa [show (halt.1, halt.2 + (v - D 2 + pit)) = (C 2, v - D 2) from Prod.ext rfl (by rw [L2]; ring)] at this

/-- **The run as a chain of literal events**, from the row to the wrong signal. -/
theorem raised_chain (hq : 0 ≤ q ∧ q ≤ 1 / 100) (hp : -(1 / 10) ≤ p) (hpv : p ≤ v) (hv : v ≤ -(3 / 40)) :
    Chain q (level (-(2 / 5)), aims v p ∅) (st (C 2, v - D 2) (hts v p v), st (C 2, v - D 2) (hts 0 p v)) := by
  obtain ⟨m1, m2, -⟩ := pit_bounds
  obtain ⟨-, b, -, -, b', -⟩ := bounds
  have hh := abs_two
  have ah : |halt.1| = C 2 := abs_two
  have ho : |halt.1| < 2 / 5 := by rw [ah]; linarith
  have z0 : |((0, 0) : ℝ × ℝ).1| < 2 / 5 := by show |(0 : ℝ)| < _; rw [abs_zero]; norm_num
  have pv : ∀ {a c g : ℝ}, (-(1 / 10) ≤ a ∧ a ≤ 0) → (-(1 / 10) ≤ c ∧ c ≤ 0) → (-(1 / 10) ≤ g ∧ g ≤ 0) → ∀ j, j ≠ 3 → -(1 / 10) ≤ hts a c g j ∧ hts a c g j ≤ 0 :=
    fun h1 h2 h3 => hts_of (P := fun t => -(1 / 10) ≤ t ∧ t ≤ 0) h1 h2 h3
  have o : -(1 / 10) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0 := ⟨by norm_num, le_rfl⟩
  have ov : -(1 / 10) ≤ v ∧ v ≤ 0 := ⟨by linarith, by linarith⟩
  have op : -(1 / 10) ≤ p ∧ p ≤ 0 := ⟨hp, by linarith⟩
  have ne : ∀ {a c : ℝ}, hts a c v 0 ≠ 0 := by intro a c; show v ≠ 0; linarith
  have eall : aims v p Finset.univ = st (0, 0) (hts v p v) := by unfold aims; simp only [Finset.mem_univ, ite_true]
  have S1 := drop_looks hq hp hpv hv Finset.univ
  rw [eall] at S1
  have S2 : Chain q (level (-(2 / 5)), st (0, 0) (hts v p v)) (st (0, 0) (hts 0 0 0), st (0, 0) (hts v p v)) := by
    refine .single ⟨?_, fresh_home z0 (pv o o o) (f := 0) (by decide) ne⟩
    have := move_full (col := tint) (q := q) (level (-(2 / 5))) (st (0, 0) (hts v p v)) 3 (t := (0, 0)) rfl
    rw [level_hts, upd_lead] at this
    rw [level_hts]; exact this
  have S3 : Chain q (st (0, 0) (hts 0 0 0), st (0, 0) (hts v p v)) (st (0, 0) (hts 0 0 0), st halt (hts v p v)) :=
    .single ⟨start_out hq, fresh_home ho (pv o o o) (f := 0) (by decide) ne⟩
  have S4 : Chain q (st (0, 0) (hts 0 0 0), st halt (hts v p v)) (st (0, 0) (hts v 0 0), st halt (hts v p v)) := by
    refine .single ⟨?_, fresh_home ho (pv ov o o) (f := 0) (by decide) ne⟩
    have := move_full (col := tint) (q := q) (st (0, 0) (hts 0 0 0)) (st halt (hts v p v)) 2 (st_f (by decide))
    have e : Function.update (st (0, 0) (hts 0 0 0)) 2 (seat 2, hts v p v 2) = st (0, 0) (hts v 0 0) := upd_two
    rwa [e] at this
  have S5 : Chain q (st (0, 0) (hts v 0 0), st halt (hts v p v)) (st (0, 0) (hts v 0 0), st halt (hts 0 p v)) :=
    .single ⟨goes_up ov.1 hv, fresh_home ho (pv ov o o) (f := 0) (by decide) ne⟩
  have S6 : Chain q (st (0, 0) (hts v 0 0), st halt (hts 0 p v)) (st halt (hts v 0 0), st halt (hts 0 p v)) := by
    refine .single ⟨?_, fresh_up ah ah (pv ov o o) (by show -pit < 0 + C 2 / 4; linarith) (by show v < 0; linarith)⟩
    have := move_full (col := tint) (q := q) (st (0, 0) (hts v 0 0)) (st halt (hts 0 p v)) 3 (t := halt) rfl
    rwa [upd_lead] at this
  have S7 : Chain q (st halt (hts v 0 0), st halt (hts 0 p v)) (st halt (hts v p v), st halt (hts 0 p v)) := by
    have := arrive (q := q) (L := halt) (M := halt) (h := hts v 0 0) (k := hts 0 p v) (fun S hS => ?_) {0, 1, 4, 5, 6} (by decide)
    · rwa [show (fun j : Fin 7 => if j ∈ ({0, 1, 4, 5, 6} : Finset (Fin 7)) then hts 0 p v j else hts v 0 0 j) = fun j => if j = 3 then 0 else hts v p v j from by
        funext j; fin_cases j <;> rfl, show st halt (fun j => if j = 3 then 0 else hts v p v j) = st halt (hts v p v) from by
          funext j
          by_cases hj : j = 3
          · rw [hj]; rfl
          · rw [st_f hj, st_f hj]; simp only [hj, ite_false]] at this
    · refine fresh_up ah ah (fun j hj => ?_) ?_ ?_
      · by_cases h : j ∈ S
        · simp only [h, ite_true]; exact pv o op ov j hj
        · simp only [h, ite_false]; exact pv ov o o j hj
      · show -pit < (if (0 : Fin 7) ∈ S then v else 0) + C 2 / 4
        split_ifs <;> linarith
      · simp only [hS, ite_false]; show v < 0; linarith
  have S8 : Chain q (st halt (hts v p v), st halt (hts 0 p v)) (st halt (hts v p v), st (C 2, v - D 2) (hts 0 p v)) :=
    .single ⟨goes_deep hq hp hpv hv, fresh_up ah hh (pv ov op ov) (by show -pit < v + C 2 / 4; linarith) (by show v < 0; linarith)⟩
  have S9 : Chain q (st halt (hts v p v), st (C 2, v - D 2) (hts 0 p v)) (st (C 2, v - D 2) (hts v p v), st (C 2, v - D 2) (hts 0 p v)) := by
    refine .single ⟨?_, fresh_up hh hh (pv ov op ov) (by show v - D 2 < v + C 2 / 4; linarith) (by show v < 0; linarith)⟩
    have := move_full (col := tint) (q := q) (st halt (hts v p v)) (st (C 2, v - D 2) (hts 0 p v)) 3 (t := (C 2, v - D 2)) rfl
    rwa [upd_lead] at this
  exact S1.trans (S2.trans (S3.trans (S4.trans (S5.trans (S6.trans (S7.trans (S8.trans S9)))))))

end run

/-! ## The run after an `Entry` -/

section start

open Settle (Cells)
open SevenCalledEnds (inner_ne)
open SevenColumnFirst (sight_ex obeys_any)
open SevenOddLoose (plane shape_plane plane_shape World Run Norm Ext vis Fr fr_of init look_ext move_ext chain_ext dest_grid fair_run isFrame_of)
open SevenOddEnter (Entry)
open SevenSpan (plc tgt)
open SevenOddCalm (Alone)
open SevenOddEntry (odd7 seven seat st hts st_l st_f st_cells st_leads upd_st upd_lead C D bounds seat_four hts_g near_two level level_f level_cells level_leads passing
  first first_lt first_inj first_no_frame first_left first_right seat_far)

/-- **Rule C at the start `first`**, for any colours: the leader has three robots on each side, so its place is the middle. -/
theorem to_middle {m : ℕ} {col : Fin 7 → Fin m} (tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) {a b : Fin 7} (ha : a ≠ 3) (hb : b ≠ 3) (hab : col a ≠ col b) :
    worldDest 1 (plane first 3) (othersOf (fun j => (plane first j, col j)) 3) = pt 0 0 := by
  have hv := Two.viewOf (c := col) first_inj tw 3
  have hsc := scene_of_world (World seven tw first_inj).2 (p := plane first) first_inj (3 : Fin 7)
  refine step_unique (.inl rfl) hsc (worldDest_spec (.inl rfl) hsc) ?_
  change Step 1 (plane first 3) (othersOf (fun j => (plane first j, col j)) 3) (pt 0 0)
  set O := othersOf (fun j => (plane first j, col j)) 3
  have hO : O.card + 1 = 7 := hv.card
  have mO : ∀ j : Fin 7, j ≠ 3 → (plane first j, col j) ∈ O := fun j hj => (hv.mem _).2 ⟨j, hj, rfl⟩
  have hK : 1 < (pal O).card := Finset.one_lt_card.2
    ⟨col a, Finset.mem_image.2 ⟨_, mO a ha, rfl⟩, col b, Finset.mem_image.2 ⟨_, mO b hb, rfl⟩, hab⟩
  have hS : pos (plane first 3) O = Finset.univ.image (plane first) := hv.pos_eq
  have p0 : ∀ j, plane first j 0 = (first j).1 := fun j => pt_zero _ _
  have ff : ∀ {j : Fin 7}, j ≠ 3 → first j = (seat j, 0) := fun h => level_f _ h
  have fl : first 3 = (-(3 / 5), 0) := rfl
  have p1 : ∀ j, plane first j 1 = 0 := fun j => by
    unfold plane; rw [pt_one]
    by_cases hj : j = 3
    · rw [hj, fl]
    · rw [ff hj]
  have f0 : (first 0).1 = -3 := by rw [ff (by decide)]; show (((0 : Fin 7) : ℕ) : ℝ) - 3 = -3; norm_num
  have f6 : (first 6).1 = 3 := by rw [ff (by decide)]; show (((6 : Fin 7) : ℕ) : ℝ) - 3 = 3; norm_num
  have mS : ∀ j, plane first j ∈ pos (plane first 3) O := fun j => by rw [hS]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  refine .inr ⟨fun h => absurd h.1 (by omega), .inr ⟨?_, .inr ⟨by omega, .inr ⟨by omega, .inl ⟨⟨?_, ?_⟩, ?_⟩⟩⟩⟩⟩
  · rintro ⟨p, hp, q, hq, hne, h⟩
    rw [hS] at hp hq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    rw [p0, p0] at h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact (first_lt h').ne h
    · exact hne (by rw [h'])
    · exact (first_lt h').ne' h
  · intro q hq
    obtain ⟨j, -, rfl⟩ := (hv.mem q).1 hq
    exact (p1 j).trans (p1 3).symm
  · rintro ⟨α, c, h⟩
    rw [hO, hS] at h
    exact first_no_frame h
  · refine ⟨by rw [pt_one, p1], plane first 0, mS 0, plane first 6, mS 6, fun z hz => ?_, 0, ?_, .inr ⟨?_, pt_zero _ _⟩⟩
    · rw [hS] at hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      rw [p0, p0, p0]
      constructor
      · rcases eq_or_ne j 0 with rfl | h
        · exact le_rfl
        · exact (first_lt (Fin.pos_of_ne_zero h)).le
      · rcases eq_or_ne j 6 with rfl | h
        · exact le_rfl
        · exact (first_lt (by
            have h1 := j.isLt
            have h2 : (j : ℕ) ≠ 6 := fun k => h (Fin.ext k)
            show (j : ℕ) < 6; omega)).le
    · unfold IsSpot
      rw [hS, first_left, first_right, p0, p0, f0, f6]; norm_num
    · rintro ⟨q, hq, h⟩
      obtain ⟨j, hj, rfl⟩ := (hv.mem q).1 hq
      have h : (plane first j 0 - plane first 3 0) * (plane first j 0 - 0) ≤ 0 := h
      rw [p0, p0, ff hj, fl] at h
      have h : (seat j - -(3 / 5)) * (seat j - 0) ≤ 0 := h
      have hs := seat_far j hj
      rcases le_abs.1 hs with h1 | h1 <;> nlinarith

variable {δ p v : ℝ}

/-- **No state `Fresh` is over.** -/
theorem fresh_open {r : Run seven tint_twice first_inj δ} {t : ℕ} (h : Fresh (vis (r.state t))) : ¬ Over r 1 0 t := by
  obtain ⟨L, M, h, k, e, hL, hM, hh, hhome, hserve⟩ := h
  have ex : shape 7 1 0 (r.posAt t) = st L h := congrArg Prod.fst e
  have ey : shape 7 1 0 (aimAt r t) = st M k := congrArg Prod.snd e
  have F : SevenOddHeld.Fix tint (st L h) (st M k) (Equiv.refl _) 3 := ⟨odd7, seven, tint_two, tint_twice, st_cells (by linarith), st_cells (by linarith), st_leads (by linarith)⟩
  have fo : ∀ {j}, j ≠ 3 → Foll 7 (st L h j).1 := fun hj => SevenSideEnds.foll_of (F.inn hj)
  rintro (hc | hs | hm)
  · obtain ⟨⟨-, hN, Ξ, hS | hF⟩, -⟩ := hc
    · have hN : Near (shape 7 1 0 (r.posAt t) 3).1 0 := hN 0 3 (by show Leads (shape 7 1 0 (r.posAt t)) 0 3; rw [ex]; exact F.hl)
      have hS : Serve tint (shape 7 1 0 (r.posAt t)) (shape 7 1 0 (aimAt r t)) Ξ := hS
      rw [ex] at hN
      rw [ex, ey] at hS
      have hN : |L.1 - 0| < 1 / 3 := hN
      rw [sub_zero] at hN
      rcases hserve with h1 | ⟨h0, f, hf, hk⟩ | h1
      · linarith
      · rcases (hS.foll f (fo hf)).2 with ⟨h1, -⟩ | ⟨-, -, -, b, l, hl, -, h1, -⟩
        · rw [st_f hf, st_f hf] at h1; exact hk (congrArg Prod.snd h1)
        · obtain ⟨-, rfl⟩ := F.ld hl
          exact (F.facts (p := st L h 3) (Ξ := Ξ) hf (rk_pos (mem_palette tint f)) (rk_le _ _) (by
            obtain ⟨rfl, -⟩ := F.ld hl; exact h1)).2.2.2.1 h0
      · rcases (hS.foll 2 (fo (by decide))).2 with ⟨h3, -⟩ | ⟨-, h3, -⟩
        · rw [st_f (by decide), st_f (by decide)] at h3; exact h1.ne' (congrArg Prod.snd h3)
        · rw [st_f (by decide), st_f (by decide)] at h3; exact absurd h3 (not_le.2 h1)
    · have hF : Finish tint (shape 7 1 0 (r.posAt t)) (shape 7 1 0 (aimAt r t)) Ξ := hF
      rw [ex, ey] at hF
      have g0 := abs_le.1 (hF.foll 0 (fo (by decide))).2.1
      have g2 := abs_le.1 (hF.foll 2 (fo (by decide))).2.1
      unfold gap at g0 g2
      rw [row_tint, st_f (by decide)] at g0 g2
      have g0 : -(1 / 4) ≤ h 0 - (Ξ - (((0 : ℕ) : ℝ) + 3 / 2)) ∧ h 0 - (Ξ - (((0 : ℕ) : ℝ) + 3 / 2)) ≤ 1 / 4 := g0
      have g2 : -(1 / 4) ≤ h 2 - (Ξ - (((1 : ℕ) : ℝ) + 3 / 2)) ∧ h 2 - (Ξ - (((1 : ℕ) : ℝ) + 3 / 2)) ≤ 1 / 4 := g2
      push_cast at g0 g2
      linarith [(hh 0 (by decide)).1, (hh 2 (by decide)).2, (hh 2 (by decide)).1, (hh 0 (by decide)).2, g0.1, g0.2, g2.1, g2.2]
  · have hs : Settled (shape 7 1 0 (r.posAt t)) (shape 7 1 0 (aimAt r t)) := hs
    rw [ex, ey] at hs
    have h1 := (hs 0 3 F.hl).1.2
    rw [SevenRow.offs_mid, st_l] at h1
    linarith
  · have hm : Homing (shape 7 1 0 (r.posAt t)) (shape 7 1 0 (aimAt r t)) := hm
    rw [ex, ey] at hm
    obtain ⟨H, hH, -⟩ := hm
    obtain ⟨h1, h3, b, l, hl, hne⟩ := (SevenSpan.home_iff (SevenSpan.image_iff (st L h))).1 hH
    obtain ⟨rfl, rfl⟩ := F.ld hl
    have h4 := (h3 0 3 F.hl).2
    rw [SevenRow.offs_mid, st_l] at h4
    rcases hhome with h0 | ⟨f, hf, h0⟩
    · exact hne h0
    · have h5 := h1 f (F.inn hf)
      rw [st_f hf] at h5
      simp only at h5
      linarith

/-- **REFUTATION of point 3 of `Signal` (`SevenOddSignal`) after an `Entry`, and a signal with `f` lower than its level**, for `n = 7` and two colours, for all heights `-1/10 ≤ p ≤ v ≤ -3/40`.  There is an admitted run from
idle robots with an `Entry` at `s`, all robots at the height `0`, and a time `t` such that from `s` to `t` the start is not over and `f = 4` is at most `1/10` under its height at `s`; at `t` `f`, not `Alone`, *Looks* at the height `p`; the leader
rests on its signal point for the rank `2` under `v`, which is wrong; the others are on `v`, and all rest but robot `2`, the only one of its colour, which has the target `0` above its place `v`. -/
theorem raised_signal (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) (hp : -(1 / 10) ≤ p) (hpv : p ≤ v) (hv : v ≤ -(3 / 40)) :
    ∃ r : Run seven tint_twice first_inj δ, EAdmitted (axesAt δ) (World seven tint_twice first_inj).1 r ∧ ∃ s t, s ≤ t ∧
      Entry r 1 0 s ∧ (∀ i, (plc r 1 0 s i).2 = 0) ∧ Leads (plc r 1 0 s) 0 (3 : Fin 7) ∧
      (∀ u, s ≤ u → u ≤ t → ¬ Over r 1 0 u ∧ (plc r 1 0 s (4 : Fin 7)).2 ≤ (plc r 1 0 u (4 : Fin 7)).2 + 1 / 10) ∧
      r.Looks t (4 : Fin 7) ∧ ¬ Alone tint 3 4 ∧ Alone tint 3 2 ∧ (palette tint).card = 2 ∧ rk (palette tint) (tint 4) = 1 ∧
      plc r 1 0 t (3 : Fin 7) = sig 7 (palette tint).card 0 v (plc r 1 0 t (4 : Fin 7)).1 2 ∧ (plc r 1 0 t (4 : Fin 7)).2 = p ∧
      (∀ j : Fin 7, j ≠ 3 → j ≠ 4 → (plc r 1 0 t j).2 = v) ∧ (∀ j : Fin 7, j ≠ 2 → tgt r 1 0 t j = plc r 1 0 t j) ∧ (tgt r 1 0 t (2 : Fin 7)).2 = 0 := by
  obtain ⟨-, b, -, -, b', -⟩ := bounds
  have hq : 0 ≤ δ ∧ δ ≤ 1 / 100 := ⟨h0.le, h1⟩
  have fl : first 3 = (-(3 / 5), 0) := rfl
  have eA : aims v p ∅ = level 0 := funext fun j => by
    by_cases hj : j = 3
    · rw [hj]; rfl
    · unfold aims; rw [st_f hj, level_f _ hj]; simp only [Finset.notMem_empty, ite_false]
  obtain ⟨r₀, g₀, m₀⟩ := init (x₀ := first) seven tint_twice δ first_inj
  obtain ⟨r₁, N₁, g₁, E₁, m₁, -⟩ := look_ext (O := fun p => p.1 = first ∨ p = (level (-(2 / 5)), level 0)) odd7 g₀ m₀ (i := 3) (d := (0, 0)) rfl
    (to_middle tint_twice (a := 0) (b := 2) (by decide) (by decide) (by decide)) (z := (0, 0)) (β := 1) zero_le_one le_rfl
    (by rw [fl]; unfold partWay; exact Prod.ext (by simp) (by simp)) (.inl rfl) (y' := level 0) upd_lead (.inl rfl) (.inl rfl)
  obtain ⟨r₂, N₂, g₂, E₂, m₂⟩ := move_ext (O := fun p => p.1 = first ∨ p = (level (-(2 / 5)), level 0)) (i := 3) (β := 1 / 3) odd7 g₁ m₁
    (by norm_num) (by norm_num) (.inl rfl) (x' := level (-(2 / 5))) (by
      have e : partWay (first 3) (level 0 3) (1 / 3) = (-(2 / 5), 0) := by
        rw [fl]; show partWay _ (0, 0) _ = _
        unfold partWay
        exact Prod.ext (by norm_num) (by norm_num)
      rw [e]; exact upd_lead) (.inr rfl)
  have p25 : |(-(2 / 5) : ℝ)| ≤ 1 / 2 := by rw [passing]; norm_num
  have p00 : |(0 : ℝ)| ≤ 1 / 2 := by rw [abs_zero]; norm_num
  have F₂ : Fr (r₂.state N₂) := fr_of (m₂.vis odd7) (level_cells p25) (level_cells p00)
  have ch := raised_chain hq hp hpv hv
  have fr0 := fresh_out (v := v) (p := p) ∅
  rw [eA] at ch fr0
  obtain ⟨r₃, N₃, g₃, E₃, m₃, fr3⟩ := chain_ext odd7 tint_two h0 ch fr0 g₂ le_rfl F₂ m₂
  have m₃ : Norm tint (r₃.state N₃) (st (C 2, v - D 2) (hts v p v)) (st (C 2, v - D 2) (hts 0 p v)) := m₃
  -- the *Look* of `f`
  have aL : |((C 2, v - D 2) : ℝ × ℝ).1| ≤ 1 / 2 := by show |C 2| ≤ _; rw [abs_two]; linarith
  have hc := st_cells (h := hts v p v) aL
  have hl := st_leads (h := hts v p v) aL
  have e4 : st (C 2, v - D 2) (hts v p v) 4 = (seat 4, p) := st_f (by decide)
  obtain ⟨Q, hQ⟩ := sight_ex (st (C 2, v - D 2) (hts v p v)) tint 4 (st (C 2, v - D 2) (hts v p v) 4).2
  have hg := obeys_any (σ := 1) (Ξ := v) (k := 2) odd7 seven hc hl (f := 4) (by decide) ⟨by norm_num, by rw [card_tint]⟩
    (by rw [st_l, e4]; exact (tint_sig_four v 2).symm) (by rw [e4]; unfold row; push_cast; exact ⟨by linarith, hpv⟩)
    (fun g hg hg4 => by
      rw [st_f hg, e4]
      refine .inr ⟨?_, by show ¬ |seat g| < |seat 4|; rw [seat_four, abs_one]; exact near_two g hg⟩
      by_cases h2 : g = 2
      · subst h2; rfl
      · exact hts_g g h2 hg hg4)
    ⟨0, by decide, by decide, by rw [rk_tint]; decide⟩ hQ
  have go : worldDest 1 (plane (st (C 2, v - D 2) (hts v p v)) 4) (othersOf (fun j => (plane (st (C 2, v - D 2) (hts v p v)) j, tint j)) 4) = pt (seat 4) (row v 2) := by
    refine (dest_grid odd7 seven tint_two tint_twice hc hQ hg).trans ?_
    rw [e4]
    exact congrArg (pt (seat 4)) (by show row v 2 - p + p = row v 2; ring)
  obtain ⟨r₄, N₄, g₄, E₄, -, t, t1, t2, tL, tv, -, tb, -⟩ := look_ext (O := fun _ => True) odd7 g₃ m₃ (i := 4) (show st (C 2, v - D 2) (hts 0 p v) 4 = st (C 2, v - D 2) (hts v p v) 4 from (st_f (by decide)).trans e4.symm)
    (d := (seat 4, row v 2)) go (β := 1) zero_le_one le_rfl rfl (.inl rfl) rfl trivial trivial
  obtain ⟨r, hr, sr, ev⟩ := fair_run g₄ N₄
  have i3 := E₃.le
  have s3 : ∀ u ≤ N₃, r.state u = r₃.state u := fun u hu => (sr u (by omega)).trans (E₄.old u hu)
  have s2 : ∀ u ≤ N₂, r.state u = r₂.state u := fun u hu => (s3 u (by omega)).trans (E₃.old u hu)
  have H1 : ∀ u ≤ N₂, (vis (r.state u)).1 = first ∨ vis (r.state u) = (level (-(2 / 5)), level 0) := fun u hu => by
    rw [s2 u hu]; exact (E₁.trans E₂).ok u (Nat.zero_le u) hu
  have V2 : vis (r.state N₂) = (level (-(2 / 5)), level 0) := by rw [s2 _ le_rfl]; exact m₂.vis odd7
  have Vt : vis (r.state t) = (st (C 2, v - D 2) (hts v p v), st (C 2, v - D 2) (hts 0 p v)) := by rw [sr t t2.le]; exact tv
  have isF : ∀ u, vis (r.state u) = (level (-(2 / 5)), level 0) → IsFrame 7 1 0 (Finset.univ.image (r.posAt u)) := fun u hu =>
    isFrame_of (e := Equiv.refl _) (by
      have : shape 7 1 0 (r.posAt u) = level (-(2 / 5)) := congrArg Prod.fst hu
      rw [this]; exact level_cells p25)
  have noF : ∀ u, (vis (r.state u)).1 = first → ∀ α c, ¬ IsFrame 7 α c (Finset.univ.image (r.posAt u)) := fun u hu α c => by
    have e : r.posAt u = plane first := (plane_shape odd7 (r.posAt u)).symm.trans (congrArg plane hu)
    rw [e]; exact first_no_frame
  obtain ⟨s, sN, ⟨α, c, hs⟩, hmin⟩ := first_frame (r := r) ⟨1, 0, isF N₂ V2⟩
  have Vs : vis (r.state s) = (level (-(2 / 5)), level 0) := (H1 s sN).resolve_left fun h => noF s h α c hs
  have s0 : s ≠ 0 := by
    rintro rfl
    have h1 : (vis (r.state 0)).1 = first := by
      have e : r.posAt 0 = plane first := start_at hr
      show shape 7 1 0 (r.posAt 0) = first
      rw [e]; exact shape_plane odd7 first
    exact noF 0 h1 α c hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero s0
  have hF := isF _ Vs
  have hE : Entry r 1 0 (d + 1) := ⟨hmin, p2_enter δ h0 _ r hr seven tint_two 1 0 _ hF,
    enterRow δ h0 _ r hr seven tint_two 1 0 d (fun u hu => hmin u (by omega)) hF, spacing δ h0 _ r hr seven tint_two 1 0 _ hmin hF⟩
  have fresh : ∀ u, d + 1 ≤ u → u ≤ t → Fresh (vis (r.state u)) := fun u u1 u2 => by
    rcases le_total u N₂ with h | h
    · rcases H1 u h with h' | h'
      · exact absurd (p2_frame δ h0 _ r hr seven tint_two 1 0 _ hE.framed u u1).isFrame (noF u h' 1 0)
      · rw [h']; exact fr0
    rcases le_total u N₃ with h' | h'
    · rw [s3 u h']; exact E₃.ok u h h'
    · rw [sr u (by omega), tb u h' u2]; exact fr3
  have hs0 : ∀ i, (plc r 1 0 (d + 1) i).2 = 0 := fun i => by
    show ((vis (r.state (d + 1))).1 i).2 = 0
    rw [Vs]
    by_cases hi : i = 3
    · rw [hi]; rfl
    · exact congrArg Prod.snd (level_f _ hi)
  refine ⟨r, hr, d + 1, t, by omega, hE, hs0, ?_, fun u u1 u2 => ⟨fresh_open (fresh u u1 u2), ?_⟩, ⟨(ev t t2).trans tL.1, by rw [sr t t2.le]; exact tL.2⟩,
    fun h => h 0 (by decide) (by decide) rfl, by unfold Alone; decide, card_tint, by rw [rk_tint]; rfl, ?_, ?_, fun j j3 j4 => ?_, fun j j2 => ?_, ?_⟩
  · show Leads (vis (r.state (d + 1))).1 0 3
    rw [Vs]; exact level_leads p25
  · rw [hs0]
    obtain ⟨L, M, h, k, e, -, -, hh, -⟩ := fresh u u1 u2
    show 0 ≤ ((vis (r.state u)).1 4).2 + 1 / 10
    rw [e]; show 0 ≤ h 4 + 1 / 10; linarith [(hh 4 (by decide)).1]
  · show (vis (r.state t)).1 3 = sig 7 _ 0 v ((vis (r.state t)).1 4).1 2
    rw [Vt]; exact (tint_sig_four v 2).symm
  · show ((vis (r.state t)).1 4).2 = p
    rw [Vt]; rfl
  · show ((vis (r.state t)).1 j).2 = v
    rw [Vt]; show (st _ (hts v p v) j).2 = v
    rw [st_f j3]
    by_cases h2 : j = 2
    · subst h2; rfl
    · exact hts_g j h2 j3 j4
  · show (vis (r.state t)).2 j = (vis (r.state t)).1 j
    rw [Vt]; show st _ (hts 0 p v) j = st _ (hts v p v) j
    by_cases h3 : j = 3
    · subst h3; rfl
    rw [st_f h3, st_f h3]
    by_cases h4 : j = 4
    · subst h4; rfl
    · rw [hts_g j j2 h3 h4, hts_g j j2 h3 h4]
  · show ((vis (r.state t)).2 2).2 = 0
    rw [Vt]; rfl

end start

/-! ## A signal with `f` lower than its level -/

section low

open SevenSpan (plc tgt)
open SevenSpanMid (rr row_eq rr_one Gd Mv)
open SevenSpanOdd (Out)
open SevenMixed (Turn)
open SevenOddHeld (Fix ExAt event look_turn rad rad_eq)
open SevenOddPrice (Free Ray gd_le lead_kind way_end entry_fix)
open SevenOddCalm (Alone)
open SevenOddEnter (Entry Soon entry_shape)
open SevenOddSignal (ShownAt AnsweredAt Answered under_run signal_ends shown_two)

variable {n m k : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l f g a b : Fin n} {z : ℝ × ℝ} {ρ v : ℝ}

/-- **The way of the leader, with the heights read from another follower `g`**: as `SevenOddSignal.Course`, but the level of the ray is compared with `g`, and the leader goes home from the signal point of `f` only if `f` is at least `3/2` under
the level of the ray. -/
def Road (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l g f : Fin n) (z : ℝ × ℝ) : Prop :=
  Free x l z ∨ ((x g).2 ≤ (x l).2 ∧ (x g).2 ≤ z.2) ∨
    ∃ Ξ q t t', (x g).2 ≤ Ξ ∧ Ray col x l z Ξ q t t' ∧ (t ≤ t' ∨ t < 1 ∨ q ≠ f ∨ (x f).2 + 3 / 2 ≤ Ξ)

theorem road_look (C : Fix col x y e l) (hg : g ≠ l) (hT : Turn col x l ρ z) : Road col x l g f z := by
  rcases lead_kind C hT with h | ⟨Ξ, hG, h | ⟨q, t, t', h, h'⟩⟩
  · exact .inl h
  · have h1 := gd_le (hG g hg)
    exact .inr (.inl ⟨h1.trans h.high.1, h1.trans h.high.2⟩)
  · refine .inr (.inr ⟨Ξ, q, t, t', gd_le (hG g hg), h, ?_⟩)
    rcases h' with h' | ⟨-, h'⟩
    · exact .inl h'
    rcases h.t1.lt_or_eq with h1 | h1
    · exact .inr (.inl h1)
    by_cases hq : q = f
    · subst hq
      have := h' q h.ql (by rw [h.at_x, h1, way_end])
      rw [row_eq] at this
      exact .inr (.inr (.inr (by linarith [rr_one col q])))
    · exact .inr (.inr (.inl hq))

theorem Road.move {β : ℝ} (h : Road col x l g f z) (C : Fix col x y e l) (C' : Fix col x' y' e l) (b0 : 0 ≤ β) (b1 : β ≤ 1) (hm : x' l = partWay (x l) z β)
    (hg : (x' g).2 ≤ (x g).2) (hf : (x' f).2 ≤ (x f).2) : Road col x' l g f z := by
  rcases h with h | ⟨h, h'⟩ | ⟨Ξ, q, t, t', hΞ, h, hc⟩
  · exact .inl (h.move b0 b1 hm)
  · have e2 : (x' l).2 = (x l).2 + β * (z.2 - (x l).2) := by rw [hm]; rfl
    exact .inr (.inl ⟨by rw [e2]; nlinarith, by linarith⟩)
  · refine .inr (.inr ⟨Ξ, q, _, t', hg.trans hΞ, h.move C C' b0 b1 hm, ?_⟩)
    rcases le_total t t' with ht | ht
    · exact .inl (by nlinarith)
    rcases hc with hc | hc | hc | hc
    · exact .inl (by nlinarith)
    · exact .inr (.inl (by nlinarith))
    · exact .inr (.inr (.inl hc))
    · exact .inr (.inr (.inr (by linarith)))

/-- **A signal for `f` under the height of `g`, right or wrong, while `f` is above its rows**: the leader rests, or it is on its way outwards and does not go up. -/
theorem Road.signal (h : Road col x l g f z) (C : Fix col x y e l) (hf : f ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card)
    (hs : x l = sig n (palette col).card 0 (x g).2 (x f).1 k) (hlow : (x g).2 - 3 / 2 < (x f).2) :
    z = x l ∨ (Out (x l) z (fun _ : Fin n => False) x ∧ z.2 ≤ (x l).2) := by
  obtain ⟨-, c2, -, c4, -⟩ := C.facts hf k1 k2 hs
  rcases h with h | ⟨h, -⟩ | ⟨Ξ, q, t, t', hΞ, h, hc⟩
  · exact .inr (h.out c4)
  · linarith
  · obtain ⟨h1, h3, -, h4⟩ := h.sig C hf k1 k2 hs hΞ
    have ht : t ≤ t' := by
      rcases hc with hc | hc | hc | hc
      · exact hc
      · linarith
      · exact absurd h3.symm hc
      · linarith
    left
    rw [h.at_z, h.at_x, h1, le_antisymm h.s1 (h1 ▸ ht)]

/-- With two colours at most one follower is the only one of its colour. -/
theorem not_both (C : Fix col x y e l) (hκ : (palette col).card = 2) (bl : b ≠ l) (ab : a ≠ b) : ¬ Alone col l a ∨ ¬ Alone col l b := by
  by_contra h
  push Not at h
  obtain ⟨ha, hb⟩ := h
  obtain ⟨d, d1, d2, d3⟩ := SevenSpanOdd.fourth C.hn l a b
  have : 2 < (palette col).card := Finset.two_lt_card.2
    ⟨col a, mem_palette col a, col b, mem_palette col b, col d, mem_palette col d, (ha b bl ab.symm).symm, (ha d d1 d2).symm, (hb d d1 d3).symm⟩
  omega

/-- **The state `Answered` is not a start of `SevenOddServed.pending`** when two followers have old targets: the leader is on a signal point, not on the middle column as in `SevenOddPending.Served`, and no single follower is the only one with
a pending move. -/
theorem answered_apart (A : Answered col x y l v f) (C : Fix col x y e l) (hf : f ≠ l) (h2 : ∃ i j, i ≠ j ∧ y i ≠ x i ∧ y j ≠ x j) :
    (∀ V c, ¬ SevenOddPending.Served col x y l V c) ∧ ∀ c, ¬ ∀ j, j ≠ c → y j = x j := by
  refine ⟨fun V c h => (C.facts hf (rk_pos (mem_palette col f)) (rk_le _ _) A.sg).2.2.2.1 h.1, fun c h => ?_⟩
  obtain ⟨i, j, hij, hi, hj⟩ := h2
  by_cases hc : i = c
  · exact hj (h j fun h' => hij (hc.trans h'.symm))
  · exact hi (h i hc)

end low

section lowrun

open SevenSpan (plc tgt)
open SevenSpanMid (rr row_eq rr_one Gd Mv)
open SevenSpanOdd (Out)
open SevenOddHeld (Fix ExAt event look_turn rad rad_eq)
open SevenOddPrice (gd_le entry_fix)
open SevenOddCalm (Alone)
open SevenOddEnter (Entry Soon entry_shape)
open SevenOddSignal (ShownAt AnsweredAt under_run signal_ends shown_two)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c v : ℝ} {l f g a b : Fin w.1.n} {k s t T : ℕ}

/-- **A follower with a partner of its colour never rises** while `f` waits and the start is not over. -/
theorem not_up (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (ha : ¬ Alone w.1.col l f) (hg : g ≠ l) (hga : ¬ Alone w.1.col l g) (st : s ≤ t) :
    (∀ u, s ≤ u → u < t → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10) → (∀ u, s ≤ u → u < t → ¬ Over r α c u) →
    ∀ u, s ≤ u → u ≤ t → (plc r α c t g).2 ≤ (plc r α c u g).2 := by
  obtain ⟨e, C⟩ := entry_fix hr (by rw [h7]; decide) (by omega) h2 hE hl
  induction t, st using Nat.le_induction with
  | base => intro _ _ u u1 u2; rw [le_antisymm u2 u1]
  | succ t st ih =>
    intro hB hO u u1 u2
    rcases Nat.lt_or_ge t u with h | h
    · rw [show u = t + 1 by omega]
    have hB' := fun v (v1 : s ≤ v) (v2 : v < t) => hB v v1 (by omega)
    have hO' := fun v (v1 : s ≤ v) (v2 : v < t) => hO v v1 (by omega)
    have U := under_run hδ hr h7 h2 hκ hE hl hf ha st hB' hO'
    refine le_trans ?_ (ih hB' hO' u u1 h)
    rcases event hδ hr (by omega) h2 (C t st).1 with ⟨-, hm⟩ | ⟨i, -, h3, -⟩
    · exact hm.le le_rfl (U.down g hg hga)
    · rw [h3]

/-- The way of the leader along the run, as long as `f` and `g` are near the height of the entry. -/
theorem road_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (ha : ¬ Alone w.1.col l f) (hg : g ≠ l) (hga : ¬ Alone w.1.col l g) (st : s ≤ t) :
    (∀ u, s ≤ u → u < t → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10) → (∀ u, s ≤ u → u < t → (plc r α c s g).2 ≤ (plc r α c u g).2 + 1 / 10) →
    Road w.1.col (plc r α c t) l g f (tgt r α c t l) := by
  have ho : Odd w.1.n := by rw [h7]; decide
  have hn : 5 ≤ w.1.n := by omega
  obtain ⟨e, C⟩ := entry_fix hr ho hn h2 hE hl
  induction t, st using Nat.le_induction with
  | base =>
    intro _ _
    obtain ⟨h1, -, h4, -⟩ := entry_shape ho hn hE.framed hE.row hl
    refine .inr (.inl ⟨?_, ?_⟩)
    · show (r.posAt s g 1 - 0) / α ≤ (r.posAt s l 1 - 0) / α
      rw [h1 g l]
    · show (r.posAt s g 1 - 0) / α ≤ (aimAt r s l 1 - 0) / α
      rw [h4, h1 g l]
  | succ t st ih =>
    intro hB hG
    have hB' := fun v (v1 : s ≤ v) (v2 : v < t) => hB v v1 (by omega)
    have hG' := fun v (v1 : s ≤ v) (v2 : v < t) => hG v v1 (by omega)
    obtain ⟨hS, F⟩ := C t st
    rcases event hδ hr hn h2 hS with ⟨e1, hm⟩ | ⟨i, h1, h3, h4, hT⟩
    · obtain ⟨β, b0, b1, hx⟩ := hm l
      rw [e1]
      exact (ih hB' hG').move F (C (t + 1) (by omega)).2 b0 b1 hx (hm.le le_rfl (SevenOddCalm.falls hδ hr h7 h2 hκ hE hl hg hga st hG').2)
        (hm.le le_rfl (SevenOddCalm.falls hδ hr h7 h2 hκ hE hl hf ha st hB').2)
    · rw [h3]
      by_cases hi : i = l
      · subst hi; exact road_look F hg hT
      · rw [h4 l fun h => hi h.symm]; exact ih hB' hG'

/-- **After an entry, a signal for the waiting follower `f`, which can be lower than the level `v` of the signal**, gives the state `Shown`, or `Ex` if the leader is on its way outwards, if some other follower `g` with a partner of its colour is
on `v`: the bounds are read from `g`. -/
theorem low_state (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (ha : ¬ Alone w.1.col l f) (st : s ≤ t)
    (hB : ∀ u, s ≤ u → u ≤ t → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10) (hO : ∀ u, s ≤ u → u ≤ t → ¬ Over r α c u) (hL : r.Looks t f)
    (k1 : 1 ≤ k) (k2 : k ≤ 2) (hs : plc r α c t l = sig w.1.n (palette w.1.col).card 0 v (plc r α c t f).1 k)
    (hgd : ∀ j, j ≠ l → j ≠ f → Gd w.1.col (plc r α c t) v j) (hx : (plc r α c t f).2 ≤ v)
    (hg : g ≠ l) (hga : ¬ Alone w.1.col l g) (hgv : (plc r α c t g).2 = v)
    (hal : ∀ j, j ≠ l → Alone w.1.col l j → (tgt r α c t j).2 ≤ (plc r α c t j).2)
    (al : a ≠ l) (bl : b ≠ l) (af : a ≠ f) (bf : b ≠ f) (ab : a ≠ b) (ra : tgt r α c t a = plc r α c t a) (rb : tgt r α c t b = plc r α c t b)
    (hdn : (tgt r α c t l).2 < (plc r α c t l).2 → (plc r α c t a).2 = v ∧ (plc r α c t b).2 = v) :
    ShownAt r α c v l f a b k t ∨ ExAt r α c v l t f a b := by
  have ho : Odd w.1.n := by rw [h7]; decide
  have hn : 5 ≤ w.1.n := by omega
  obtain ⟨e, C⟩ := entry_fix hr ho hn h2 hE hl
  have F := (C t st).2
  have hB' := fun u (u1 : s ≤ u) (u2 : u < t) => hB u u1 u2.le
  have hO' := fun u (u1 : s ≤ u) (u2 : u < t) => hO u u1 u2.le
  -- `g` is near the height of the entry as well
  have esf : (plc r α c s g).2 = (plc r α c s f).2 := by
    show (r.posAt s g 1 - 0) / α = (r.posAt s f 1 - 0) / α
    rw [(entry_shape ho hn hE.framed hE.row hl).1 g f]
  have hG : ∀ u, s ≤ u → u ≤ t → (plc r α c s g).2 ≤ (plc r α c u g).2 + 1 / 10 := fun u u1 u2 => by
    have h1 := not_up hδ hr h7 h2 hκ hE hl hf ha hg hga st hB' hO' u u1 u2
    have h3 := hB t st le_rfl
    rw [esf]; linarith
  have hG' := fun u (u1 : s ≤ u) (u2 : u < t) => hG u u1 u2.le
  have U := under_run hδ hr h7 h2 hκ hE hl hg hga st hG' hO'
  have P := SevenOddWait.pre_run hδ hr h7 h2 hκ hE hl hg st hG' fun u u1 u2 =>
    SevenOddWait.wait_high hδ hr h7 h2 hκ hE hl hg u1 (fun u' a1 a2 => hG u' a1 (by omega)) fun u' a1 a2 => hO u' a1 (by omega)
  have I := SevenOddCalm.inv_run hδ hr h7 h2 hκ hE hl hg st hG'
  have rf : tgt r α c t f = plc r α c t f := (look_turn hδ hr hn h2 (C t st).1 hL).1
  have hK : ((palette w.1.col).card : ℝ) = 2 := by rw [hκ]; norm_num
  have k2' : k ≤ (palette w.1.col).card := by rw [hκ]; exact k2
  obtain ⟨c1, c2, c3, c4, c5⟩ := F.facts hf k1 k2' hs
  have hR : v ≤ (plc r α c s g).2 := by rw [← hgv]; exact (I.top g hg).1
  have hR' : (plc r α c s g).2 - 1 / 10 ≤ v := by rw [← hgv]; linarith [hG t st le_rfl]
  have hfl : v - 1 / 10 ≤ (plc r α c t f).2 := by linarith [hB t st le_rfl]
  have le : ∀ j, j ≠ l → (plc r α c t j).2 ≤ v := fun j hj => by
    by_cases h : j = f
    · rw [h]; exact hx
    · exact gd_le (hgd j hj h)
  have fo : ∀ j, j ≠ l → v - (palette w.1.col).card - 1 / 2 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ (plc r α c t j).2 ∧ (plc r α c t j).2 ≤ v := fun j hj => by
    refine ⟨?_, ?_, le j hj⟩
    · have := (U.foll j hj).2
      rw [hgv] at this; rw [hK]; linarith
    · by_cases h : Alone w.1.col l j
      · exact hal j hj h
      · exact U.down j hj h
  have ul := U.lead
  rw [hgv] at ul
  have xl : v - 3 * (palette w.1.col).card - 5 / 2 ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ v := by rw [hK]; constructor <;> linarith
  by_cases rest : tgt r α c t l = plc r α c t l
  · left
    refine ⟨⟨fo, xl, by rw [rest]; exact xl, by rw [rest]; exact mul_self_nonneg _, fun h => by rw [rest]; exact h, fun _ => .inl (by rw [rest]; linarith)⟩,
      hf, al, bl, af, bf, ab, ⟨ra, hgd a al af⟩, ⟨rb, hgd b bl bf⟩, rest, k1, k2', hs, ?_⟩
    have : (1 : ℝ) ≤ k := by exact_mod_cast k1
    rw [rf]; unfold row; linarith
  right
  obtain ⟨hO1, hO2⟩ := ((road_run hδ hr h7 h2 hκ hE hl hf ha hg hga st hB' hG').signal F hf k1 k2' (by rw [hgv]; exact hs) (by rw [hgv]; linarith)).resolve_left rest
  have hyl : v - 3 * (palette w.1.col).card - 5 / 2 ≤ (tgt r α c t l).2 ∧ (tgt r α c t l).2 ≤ v := by rw [hK]; constructor <;> linarith [ul.2]
  have bk : |(tgt r α c t l).1| < 2 / 5 ∨ ((tgt r α c t l).2 = (plc r α c t l).2 ∧ ∃ j, j ≠ l ∧ (plc r α c t j).2 < (plc r α c t l).2 - 1 / 10) := by
    rcases P.stage with ⟨p1, -⟩ | ⟨⟨-, p1⟩, -, p3⟩ | ⟨p1, j, hj, p2, -⟩ | ⟨-, -, p1⟩ | ⟨p1, -⟩
    · linarith
    · rcases p1.lt_or_eq with h | h
      · exact .inl h
      · linarith [p3 h]
    · exact .inr ⟨p1, j, hj, p2⟩
    · linarith
    · linarith
  refine ⟨⟨fo, xl, hyl, hO1.side.le, fun h => by linarith, fun _ => bk.imp_right .inl⟩, hf, al, bl, af, bf, ab, ⟨ra, hgd a al af⟩, ⟨rb, hgd b bl bf⟩, c4,
    ⟨hO1.side, fun h => ⟨(hO1.near h).1, hO2, fun hlt j ⟨hj, hd⟩ => ?_⟩, hO1.far⟩, c1.ge, not_le.1 fun h => rest (rad_eq hO1 c2 c1 h),
    fun _ => ⟨k, k1, k2', hs⟩, fun h _ => ⟨c3.le, ?_⟩⟩
  · obtain ⟨h1, h3⟩ := hdn hlt
    rcases hj with rfl | rfl
    · linarith
    · linarith
  · by_contra hlt
    obtain ⟨h1, h3⟩ := hdn (by linarith)
    rcases h with h | h
    · have := h.2; rw [row_eq] at this; linarith [rr_one w.1.col a]
    · have := h.2; rw [row_eq] at this; linarith [rr_one w.1.col b]

/-- **After any signal of the waiting follower `f`, on the level of the signal or lower, seven robots, two colours**: `SevenOddSignal.signal_ends` without point 1 of `Signal`.  One more case is left in the conclusion: `f` is lower than the
level, the leader does not go down, and every other follower with a partner of its colour is already on its right row. -/
theorem low_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (ha : ¬ Alone w.1.col l f) (st : s ≤ t)
    (hB : ∀ u, s ≤ u → u ≤ t → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10) (hO : ∀ u, s ≤ u → u ≤ t → ¬ Over r α c u) (hL : r.Looks t f)
    (k1 : 1 ≤ k) (k2 : k ≤ 2) (hs : plc r α c t l = sig w.1.n (palette w.1.col).card 0 v (plc r α c t f).1 k)
    (hgd : ∀ j, j ≠ l → j ≠ f → Gd w.1.col (plc r α c t) v j) (hx : (plc r α c t f).2 ≤ v)
    (hal : ∀ j, j ≠ l → Alone w.1.col l j → (tgt r α c t j).2 ≤ (plc r α c t j).2)
    (al : a ≠ l) (bl : b ≠ l) (af : a ≠ f) (bf : b ≠ f) (ab : a ≠ b) (ra : tgt r α c t a = plc r α c t a) (rb : tgt r α c t b = plc r α c t b)
    (hdn : (tgt r α c t l).2 < (plc r α c t l).2 → (plc r α c t a).2 = v ∧ (plc r α c t b).2 = v)
    (hT : r.EpochsBetween (257 * epochs δ w.1) t T) :
    (∃ Y, Soon r α c Y t T) ∨ (k = rr w.1.col f ∧ ∃ t', t ≤ t' ∧ t' ≤ T ∧ AnsweredAt r α c v l f t' ∧
      ((∃ i j, i ≠ j ∧ (i ≠ l ∧ i ≠ f ∧ tgt r α c t' i ≠ plc r α c t' i) ∧ j ≠ l ∧ j ≠ f ∧ tgt r α c t' j ≠ plc r α c t' j) ∨
        ∃ i, i ≠ l ∧ i ≠ f ∧ (∀ j, j ≠ i → tgt r α c t' j = plc r α c t' j) ∧ (plc r α c t' i).2 = v ∧ rowOf w.1.col v i ≤ (tgt r α c t' i).2 ∧
          (tgt r α c t' i).2 < v)) ∨
      ((plc r α c t f).2 < v ∧ (plc r α c t l).2 ≤ (tgt r α c t l).2 ∧
        ∀ j, j ≠ l → j ≠ f → ¬ Alone w.1.col l j → (plc r α c t j).2 = rowOf w.1.col v j) := by
  have ho : Odd w.1.n := by rw [h7]; decide
  have hn : 5 ≤ w.1.n := by omega
  rcases hx.lt_or_eq with hlt | heq
  swap
  · exact (signal_ends hδ hr h7 h2 hκ hE hl hf ha st hB hO hL k1 k2 hs hgd heq hal al bl af bf ab ra rb hdn hT).imp_right .inl
  obtain ⟨e, C⟩ := entry_fix hr ho hn h2 hE hl
  by_cases hg : ∃ g, g ≠ l ∧ ¬ Alone w.1.col l g ∧ (plc r α c t g).2 = v
  · obtain ⟨g, g1, g2, g3⟩ := hg
    have hN := SevenOddEqual.time_le hδ hE.framed.1 hn hE.size
    have h1 := (SevenRowRest.budget hδ hE.framed.1 hn hE.size).1
    exact (shown_two hδ hr ho hn h2 hκ (C t st).1.framed (C t st).2.hl
      (low_state hδ hr h7 h2 hκ hE hl hf ha st hB hO hL k1 k2 hs hgd hx g1 g2 g3 hal al bl af bf ab ra rb hdn) (epochs_fewer hT (by omega))).imp_right .inl
  push Not at hg
  refine .inr (.inr ⟨hlt, not_lt.1 fun h => ?_, fun j j1 j2 j3 => (hgd j j1 j2).resolve_left (hg j j1 j3)⟩)
  obtain ⟨h1, h3⟩ := hdn h
  rcases not_both (C t st).2 hκ bl ab with h' | h'
  · exact hg a al h' h1
  · exact hg b bl h' h3

end lowrun


end SevenOddPended

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
