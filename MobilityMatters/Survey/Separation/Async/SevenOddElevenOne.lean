module

public import MobilityMatters.Survey.Separation.Async.SevenOddPerSize
public import MobilityMatters.Survey.Separation.Async.SevenOddTwoEleven

/-!
# Seventh revision, 11 to 29 robots, two colours: the end after `ElevenLeft`, and every team

Hub task 7615, after task 7608 (`SevenOddTwoEleven.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals p. 187, the last signals p. 188).
**The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  The account, the states and the numbers are ours.  No survey row is booked.

**Results.**  Odd `n` with `11 ≤ n ≤ 29`, two colours, a leader `l` of any rank, every admitted run.  "The run ends" means `SevenOddEnter.Soon`: at some moment the start is over (`Over`) or all robots rest, near some height.

* `elevenOne_last_ends`: **from the first `LastPhase` the run ends**, for every team.  This closes both cases of `SevenOddTwoEleven.ElevenLeft`, in which only one follower has the colour of the leader.
* `elevenOne_loose`: from `Held` the run ends within `612 * epochs` epochs.  This is the statement of `SevenOddLeft.LooseTwo` for these `n`, without its last four hypotheses; one constant serves all of them.
* `elevenOne_per_size`: `SevenOddPerSize.PerSizeTwoAt n` for these `n`; `elevenOne_eleven` is `n = 11`.
* `elevenOne_solved`: every team of `n` robots with two colours is solved from every start, in the sense of `SevenOddPerSize.PerSizeSolved`.

**What this does not say.**  For odd `n ≥ 31` only `elevenOne_sys_of`, `elevenOne_last_ends_of` and `elevenOne_held_of` say something, for `n = 31` (`SevenOddTwoEleven` names the reason: the price of a homecoming; `SevenOddHomecoming.lean` goes on), and nothing for four colours or more.  `Soon` is said of one moment.  The constants are not sharp.

## The proof

**1. `StopLevel`** (the missing follower `i` of the pattern is the only one with the colour of the leader, and all others have old targets).  `SevenOddLevel.level_run` is the argument of `SevenOddLevel` without its bound on `n`; it asks for `LevSys`.  For `n ≤ 9` at most one follower is paid.
For `n ≥ 11` two or more can be paid, but `eleven_dear` still gives an unpaid follower besides any two robots, and this is all the argument needs.  The companion of the account is `ElevenStrict`, and the *Look* lemmas are those of `SevenOddTwoEleven` (`elevenOne_sys`).

**2. A leader of the last rank.**  Let `h` be the only follower of the last rank and `v` the level.  A view beside the middle column in which all followers but one are good has the level `v`, unless the one is `h` and all followers of the first rank are at `v - 3/2`; then `v - 3/2` is possible too.
For this the leader has to be below `v - 3/2`, above the lowest row and beside the middle column.  `ElevenOneOk` excludes it.  It is `SevenOddShort.Ok` with "every follower of the first rank" and "some follower of the first rank" in place of the one follower `a`:

* The leader starts near its level.  On the middle column it goes below `v - 3/2` only after the last signal of `h` is complete, and it reads this signal while no follower of the first rank is off its row (two followers off their rows in a pattern have one colour).
* As long as that signal is complete, no follower of the first rank goes up: for a target above its place it must see all others of another colour on their rows (the clause that `ElevenSet.foll` now has).
* The leader leaves the middle column there only if some follower `a` of the first rank is below its row; otherwise its view is good (`SevenOddSingle.snd_called`) and it stays on the column.  Beside the column followers only get calls, which go down.  So `a` stays below its row, and not all of them are at `v - 3/2`.

When all followers of the first rank rest on their rows, the state is `SevenOddMate.St0` with `SevenOddShort.Ep` (`elevenOne_ep`), and `SevenOddShort.done` ends the run.

**3. The epochs.**  `SevenOddReach.steps ≤ 54 * epochs` and `SevenOddEqual.time ≤ 252 * epochs` for all these `n` (`eleven_steps`, `SevenOddEqual.time_le`), and `5 (⌊B / min d 1⌋ + 1) + 10 ≤ SevenOddEqual.time n d` for `n ≥ 11` and `B ≤ 8` (`elevenOne_time_of`; here `B = 7`).  Together at most `2 * 54 + 2 * 252 = 612` times `epochs`.

## Status

`Set`: `ElevenSet`.  `Team`: `ElevenTeam`, which `eleven_team` proves from `Fix`.  `One`: `SevenOddSingle.One`, `h` is the only follower of the last rank.  `Ok`: `ElevenOneOk`.  `Quiet`: no complete break (`WaitAt`).  `Going`: `SevenOddHeld.Going`, a run that goes on, and not `Soon` for any height.
`Run`: `0 < δ`, an admitted run, `n` odd, `11 ≤ n ≤ 29`, two different colours, `palette` of size `2`, an `Entry` at `s`.

| statement | status | hypotheses |
|---|---|---|
| `elevenOne_sys_of` | PROVED | `11 ≤ n ≤ 31`, two colours (hub task 7616) |
| `elevenOne_sys` | PROVED | `11 ≤ n ≤ 29`, two colours |
| `elevenOne_rank` | PROVED | `One`, `Team`, a follower that is not `h` |
| `elevenOne_lev` | PROVED | `Set`, `Team`, `One`, `Ok` |
| `elevenOne_move` | PROVED | `Set`, `Fix`, `Ok`, a move |
| `elevenOne_foll`, `elevenOne_lead` | PROVED | `Set` before and after, `Team`, `Fix` (for `_foll` also after), `One`, `Ok`, `Quiet`, one *Look* of a follower or of the leader; for `_foll` `0 < ρ` |
| `elevenOne_ep` | PROVED | `Set`, `Team`, `One`, `Ok`, a follower `a` of the first rank with `SevenOddMate.Crew0`, all followers of the first rank rest on their rows |
| `elevenOne_keeps` | PROVED | `Going`, `Team`, `One`, `Set` at `t` and `t + 1`, `Ok` at `t` |
| `elevenOne_done` | PROVED | `Going`, `Team`, `One`, `Set`, `Ok`, all followers of the first rank rest on their rows, `4 (n cap + 1)` epochs |
| `elevenOne_set_end` | PROVED | `Going`, `Team`, `One`, `Set`, `Ok`, `n ≥ 7`, `1 + 6 (n cap + 1)` epochs |
| `elevenOne_low_end` | PROVED | `Going`, `ElevenFree`, two colours, `ElevenLow`, `2 + SevenOddEqual.time` epochs; a world of `SepWorld` |
| `elevenOne_last_ends_of` | PROVED | as `elevenOne_last_ends`, with `n ≤ 31`, a number `B ≥ n/10 + 41/10` and the epochs of `SevenOddLevel.level_run` for `B` (hub task 7616) |
| `elevenOne_last_ends` | PROVED | `Run`, `l` leads at `s`, `Dropped` at `t₀ ≥ s`, the first `LastPhase` at `t`, `elevenOneTime` epochs |
| `elevenOne_held_of` | PROVED | as `elevenOne_held`, with `n ≤ 31`, a number `B ≥ n/10 + 41/10` and `steps` plus the epochs of `elevenOne_last_ends_of` for `B` (hub task 7665) |
| `elevenOne_held` | PROVED | `Run`, `Held` at `t₁`, `steps + elevenOneTime` epochs |
| `elevenOne_time_of` | PROVED | `B ≤ 8`, `0 < δ`, `0 < α`, `n ≥ 11`, the size of the start (hub task 7665) |
| `elevenOne_time_le` | PROVED | `0 < δ`, `0 < α`, `n ≥ 11`, the size of the start |
| `elevenOne_loose` | PROVED | `Run`, `Held`, `612 * epochs` epochs |
| `elevenOne_per_size`, `elevenOne_eleven` | PROVED | `n` odd, `11 ≤ n ≤ 29`; `n = 11` |
| `elevenOne_solved` | PROVED | `n` odd, `11 ≤ n ≤ 29`; a team of `n` robots with two colours |
| `SevenOddLeft.LooseTwo` for odd `n ≥ 31` | OPEN here | in part in `SevenOddHomecoming.lean` |

**Adapted, not reused.**  `elevenOne_move`, `elevenOne_foll` and `elevenOne_lead` follow `SevenOddShort.Ep.move`, `.foll` and `.lead_ok`, which are stated for `SevenOddMate.St0` with one low follower.

**No search was run for this file.**  Import closure: 182 modules of this library with this file (limit 190).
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

namespace SevenOddElevenOne

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out offs_mid foll_iff mix_abs)
open SevenSpanMid (rr row_eq Mv Pat Gd)
open SevenMixed (Snd Turn)
open SevenOddHeld (Fix lead_see way_ray event out_step)
open SevenOddAfterLast (Sid Md)
open SevenOddEnter (Entry Soon Held)
open SevenRowRest (Dropped)
open SevenOddLeftLast (Ev persist later not_soon)
open SevenOddWrongCalls (LastPhase)
open SevenOddStopped
open SevenOddServed (mv_lt)
open SevenOddMate (Fd Crew0 St0 breaks_low mid_kin)
open SevenOddSingle (One)
open SevenOddLevel
open SevenOddTwoEleven

/-! ## The state `StopLevel` for `11 ≤ n ≤ 29` -/

section level

variable {n m : ℕ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l : Fin n} {ρ : ℝ}

/-- **The system of `SevenOddLevel` for 11 to 31 robots**, with `ElevenStrict` as companion of the account. -/
theorem elevenOne_sys_of (h11 : 11 ≤ n) (h31 : n ≤ 31) (c2 : (palette col).card = 2) : LevSys (fun x y V q => ElevenStrict col x y l V q) col e l ρ where
  c2 := c2
  pin := fun I C i j => by
    obtain ⟨p, p1, p2, p3⟩ := eleven_dear c2 C h11 I.nl (by linarith [I.lv, I.pay]) {i, j} (Finset.card_le_two.trans (by norm_num))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at p2
    exact ⟨p, p1, p2.1, p2.2, p3⟩
  put := fun {x y x₂ y₂ V i q} _ hV hx hy a Y j j1 j2 => by
    by_cases hj : j = i
    · exact .inl (by rw [hj]; linarith)
    · have := Y j j1 j2
      unfold SevenOddHeld.Dn at this ⊢
      rw [hx j hj, hy j hj]; exact this
  raise := fun {x y y₂ V i q} _ hy a0 a1 a2 Y j j1 j2 => by
    by_cases hj : j = i
    · subst hj
      rcases Y j j1 j2 with h | ⟨h, h'⟩
      · exact .inl (h.trans_le a1)
      · exact .inr ⟨Prod.ext (by rw [a0, h]) (le_antisymm a2 (by rw [h] at a1; exact a1)), h'⟩
    · have := Y j j1 j2
      unfold SevenOddHeld.Dn at this ⊢
      rw [hy j hj]; exact this
  move := fun H _ h _ => H.Y.move h
  look := fun {x y y' V d P q g k} H C hW hyi hy hT => by
    by_cases hg : g = l
    · subst hg
      exact (eleven_lead_any H.I H.Y C c2 H.D hW hyi hy hT).imp (fun ⟨h0, M, hP⟩ => ⟨h0, g, M, hP.mono fun _ hj => hj.1⟩) fun ⟨V', P', q', k', h1, h2, h3⟩ => ⟨V', P', q', k', stop_sid_lead H.S H.I C c2 hW hyi hy hT, h1, h3, h2⟩
    · rcases eleven_foll H.I H.Y C c2 hW hg hyi hy hT with h | ⟨-, h⟩ | ⟨h0, V', P', q', k', h1, h2⟩
      · exact .inl h
      · rw [h]; exact .inr ⟨V, P, q, k, H⟩
      · exact (eleven_sid_of H.I C c2 h31 H.S hW hg hyi hy hT).imp_right fun h => ⟨V', P', q', k', h, h1, fun h => absurd h h0, h2⟩
  lead := fun {x y y' V d P q k} H C h0 hW hyl hy hT lo => by
    rcases eleven_lead_any H.I H.Y C c2 H.D hW hyl hy hT with ⟨-, h⟩ | ⟨V', P', q', k', h1, h2, h3⟩
    · exact .inl h
    · refine (lev_deep_mid (fun j j1 => ?_) C c2 h0 hW hT lo).imp_right fun h => ⟨h, V', P', q', k', stop_sid_lead H.S H.I C c2 hW hyl hy hT, h1, h3, h2⟩
      have := H.I.fo j j1
      linarith [H.I.lv]

/-- `elevenOne_sys_of` for at most `29` robots. -/
theorem elevenOne_sys (h11 : 11 ≤ n) (h29 : n ≤ 29) (c2 : (palette col).card = 2) : LevSys (fun x y V q => ElevenStrict col x y l V q) col e l ρ :=
  elevenOne_sys_of h11 (h29.trans (by norm_num)) c2

end level

/-! ## A leader of the last rank with one follower of its colour: the invariant -/

section state

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a h : Fin n} {u : Fin n → ℝ} {v ρ : ℝ} {P : Finset (Fin n)}

/-- The last signal of `h` is complete: `h` rests `1/4` below its row. -/
def ElevenOneSig (x y : Fin n → ℝ × ℝ) (v : ℝ) (h : Fin n) : Prop := (x h).2 = v - 11 / 4 ∧ y h = x h

/-- **Where the leader is**, `SevenOddShort.Ok` for any number of followers of the first rank: high; far out; low; on the middle column while the signal of `h` is complete and no follower of the first rank goes up; or
one follower of the first rank is below its row and does not go up, and the leader is on its way outwards or that signal is complete. -/
def ElevenOneOk (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (h : Fin n) : Prop :=
  (v - 3 / 2 ≤ (x l).2 ∧ v - 3 / 2 ≤ (y l).2) ∨ (2 / 5 ≤ |(x l).1| ∧ 2 / 5 ≤ |(y l).1|) ∨ SevenOddShort.Down x y l v ∨
    ((x l).1 = 0 ∧ (y l).1 = 0 ∧ ElevenOneSig x y v h ∧ ∀ f, f ≠ l → rr col f = 1 → (y f).2 ≤ (x f).2) ∨
    ∃ a, a ≠ l ∧ rr col a = 1 ∧ (x a).2 < v - 3 / 2 ∧ (y a).2 ≤ (x a).2 ∧ (((x l).1 ≠ 0 ∧ Out (x l) (y l) (fun _ : Fin n => False) x) ∨ ElevenOneSig x y v h)

/-- With one follower `h` of the last rank all others have the first. -/
theorem elevenOne_rank (O : One col l h) (K : ElevenTeam col u l P) (hj : j ≠ l) (hjh : j ≠ h) : rr col j = 1 :=
  (K.num j).elim (fun h => h.1) fun h' => absurd (O.one j hj h'.1) hjh

/-- **The level of every view beside the middle column is `v`.** -/
theorem elevenOne_lev (I : ElevenSet col x y u l v P) (K : ElevenTeam col u l P) (O : One col l h) (E : ElevenOneOk col x y l v h) : ElevenLev col x l v := by
  intro i Ξ h0 hi r1 r2 hlt hG
  by_cases hih : h = i
  swap
  · exact I.lev K ⟨h, O.hl, hih, O.rh⟩ hG
  subst hih
  obtain ⟨p, p1, p2, p3, p4, -⟩ := K.free h h
  have hp := (I.dn p p1 (.inl p2) p3).2
  have gp := hG p p1 p4
  simp only [Gd, row_eq] at gp
  rw [elevenOne_rank O K p1 p4] at hp gp
  push_cast at hp gp
  by_contra hne
  have hΞ : Ξ = v - 3 / 2 := by
    rcases gp with h | h
    · linarith
    · exact absurd (by linarith) hne
  rcases E with ⟨f, -⟩ | ⟨f, -⟩ | ⟨f, -⟩ | ⟨f, -⟩ | ⟨a, a1, ra, f, -⟩
  · linarith
  · linarith
  · linarith
  · exact h0 f
  · have ga := hG a a1 fun h' => by rw [h', O.rh] at ra; omega
    simp only [Gd, row_eq] at ga
    rw [ra] at ga; push_cast at ga
    rcases ga with ga | ga <;> linarith [(I.f1 a a1 ra).1.1]

/-- **A move keeps the invariant.** -/
theorem elevenOne_move (I : ElevenSet col x y u l v P) (C : Fix col x y e l) (E : ElevenOneOk col x y l v h) (H : Mv x y x') : ElevenOneOk col x' y l v h := by
  obtain ⟨β, b0, b1, hβ⟩ := id H l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have sg : ElevenOneSig x y v h → ElevenOneSig x' y v h := fun g => by unfold ElevenOneSig; rw [H.fix g.2]; exact g
  rcases E with ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2, f3, f5⟩ | ⟨a, a1, ra, f1, f2, f3⟩
  · exact .inl ⟨H.ge f1 f2, f2⟩
  · have hs : 0 < (x l).1 * (y l).1 := by
      rcases I.ld with (⟨-, o⟩ | ⟨g, -⟩) | ⟨q, hq, t, t', t0, t1, t2, p1, -⟩
      · exact o.side
      · rw [g, abs_zero] at f1; norm_num at f1
      · linarith [(C.ray hq (t0.trans t1) t2 p1).2.2.2]
    refine .inr (.inl ⟨?_, f2⟩)
    rw [e1, (mix_abs hs b0 b1).1]
    nlinarith [mul_nonneg b0 (sub_nonneg.2 f2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 f1)]
  · exact .inr (.inr (.inl ⟨H.le f1 f2, f2⟩))
  · exact .inr (.inr (.inr (.inl ⟨by rw [e1, f1, f2]; ring, f2, sg f3, fun f g1 g2 => H.ge (f5 f g1 g2) le_rfl⟩)))
  · refine .inr (.inr (.inr (.inr ⟨a, a1, ra, mv_lt H f1 (f2.trans_lt f1), H.ge f2 le_rfl, f3.imp (fun ⟨g0, o⟩ => ?_) sg⟩)))
    have hs := out_step (x := x) o b0 b1
    have hm := o.move b0 b1
    rw [← hβ] at hs hm
    exact ⟨fun h' => by have := hs.side; rw [h', mul_zero] at this; exact lt_irrefl _ this, hm.mono fun j hj => hj.elim⟩

/-- **A follower looks.** -/
theorem elevenOne_foll (I : ElevenSet col x y u l v P) (I' : ElevenSet col x y' u l v P) (K : ElevenTeam col u l P) (C : Fix col x y e l) (C' : Fix col x y' e l) (O : One col l h) (E : ElevenOneOk col x y l v h)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hρ : 0 < ρ) (hT : Turn col x i ρ (y' i)) : ElevenOneOk col x y' l v h := by
  have hyl : y' l = y l := hy l hi.symm
  have hL : Look col x i (y' i) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  -- the signal of `h` stays complete, or the leader is low
  have sg : ElevenOneSig x y v h → ElevenOneSig x y' v h ∨ SevenOddShort.Down x y' l v := fun ⟨g1, _⟩ => by
    have h1 := (I'.f2 h O.hl O.rh).2.1
    rcases h1.lt_or_eq with h2 | h2
    · exact .inr (I'.rs h O.hl O.rh (by linarith))
    · exact .inl ⟨g1, Prod.ext (C'.yx O.hl) (by linarith)⟩
  -- no follower of the first rank goes up
  have dn : (x l).1 ≠ 0 ∨ ElevenOneSig x y v h → ∀ f, f ≠ l → rr col f = 1 → (y f).2 ≤ (x f).2 → (y' f).2 ≤ (x f).2 := fun hc f f1 rf hle => by
    by_cases hif : f = i
    swap
    · rw [hy f hif]; exact hle
    subst hif
    by_cases h0 : (x l).1 = 0
    · have hs := hc.resolve_left fun h => h h0
      rcases I.foll K C (elevenOne_lev I K O E) hW hi hyi hy hρ hT with h' | ⟨p, q, X⟩ | ⟨-, ⟨-, g⟩, -⟩
      · rw [h']; exact hle
      · exact absurd h0 X.o0
      · linarith [g rf h O.hl O.rh, hs.1]
    · rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL with h' | ⟨Ξ, k, k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
      · rw [h']
      · exact z3
  rcases E with ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2, f3, f5⟩ | ⟨a, a1, ra, f1, f2, f3⟩
  · exact .inl ⟨f1, by rw [hyl]; exact f2⟩
  · exact .inr (.inl ⟨f1, by rw [hyl]; exact f2⟩)
  · exact .inr (.inr (.inl ⟨f1, by rw [hyl]; exact f2⟩))
  · rcases sg f3 with g | g
    · exact .inr (.inr (.inr (.inl ⟨f1, by rw [hyl]; exact f2, g, fun f g1 g2 => dn (.inr f3) f g1 g2 (f5 f g1 g2)⟩)))
    · exact .inr (.inr (.inl g))
  · have ha := dn (f3.imp_left fun h => h.1) a a1 ra f2
    rcases f3 with ⟨g0, o⟩ | g
    · exact .inr (.inr (.inr (.inr ⟨a, a1, ra, f1, ha, .inl ⟨g0, by rw [hyl]; exact o⟩⟩)))
    · rcases sg g with g | g
      · exact .inr (.inr (.inr (.inr ⟨a, a1, ra, f1, ha, .inr g⟩)))
      · exact .inr (.inr (.inl g))

/-- **The leader looks.** -/
theorem elevenOne_lead (I : ElevenSet col x y u l v P) (I' : ElevenSet col x y' u l v P) (K : ElevenTeam col u l P) (C : Fix col x y e l) (O : One col l h) (E : ElevenOneOk col x y l v h)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) : ElevenOneOk col x y' l v h := by
  have L := elevenOne_lev I K O E
  have hL : Look col x l (y' l) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  have xh := (I.f2 h O.hl O.rh).1
  have hkh : ((rr col h : ℕ) : ℝ) = 2 := by rw [O.rh]; norm_num
  have eh := hy h O.hl
  have sg : ElevenOneSig x y v h → ElevenOneSig x y' v h := fun g => by unfold ElevenOneSig; rw [eh]; exact g
  by_cases hD : SevenOddShort.Down x y l v
  · refine .inr (.inr (.inl ⟨hD.1, ?_⟩))
    by_cases h0 : (x l).1 = 0
    · rcases I'.up h0 with h | h
      · exact h.trans hD.1
      · linarith [hD.1]
    · rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, h2, h3⟩ | K' | ⟨h, -⟩
      · exfalso
        refine I.no_home K C V ⟨fun f hf => h1 f ((foll_iff C.ho C.hn C.hc C.hl).1 hf), fun b' l' hb => ?_, 0, l, C.hl, h0⟩
        obtain ⟨rfl, rfl⟩ := C.ld hb
        rw [offs_mid]
        exact ⟨⟨abs_nonneg _, h2⟩, h3⟩
      · exact K'.le.trans hD.1
      · obtain ⟨-, q, hq, t, t0, t1, ht⟩ := I.snd_off K C L h0 h
        linarith [(C.ray hq t0 t1 ht).2.1, hD.1]
  by_cases h0 : (x l).1 = 0
  · have cs : (v - 3 / 2 ≤ (x l).2) ∨ (ElevenOneSig x y v h ∧ ((∀ f, f ≠ l → rr col f = 1 → (y f).2 ≤ (x f).2) ∨ ∃ a, a ≠ l ∧ rr col a = 1 ∧ (x a).2 < v - 3 / 2 ∧ (y a).2 ≤ (x a).2)) := by
      rcases E with ⟨f, -⟩ | ⟨f, -⟩ | f | ⟨-, -, f, f'⟩ | ⟨a, a1, ra, f1, f2, ⟨f, -⟩ | f⟩
      · exact .inl f
      · rw [h0, abs_zero] at f; norm_num at f
      · exact absurd f hD
      · exact .inr ⟨f, .inl f'⟩
      · exact absurd h0 f
      · exact .inr ⟨f, .inr ⟨a, a1, ra, f1, f2⟩⟩
    rcases cs with f | ⟨f, f' | ⟨a, a1, ra, f1, f2⟩⟩
    rotate_left 2
    · exact .inr (.inr (.inr (.inr ⟨a, a1, ra, f1, by rw [hy a a1]; exact f2, .inr (sg f)⟩)))
    · -- the leader is high
      by_cases hS : Snd col x l
      · rcases mid_kin C h0 hS hL with h1 | ⟨Ξ, hG, j, j1, j2⟩ | ⟨z1, M, hP, hco, β, τ, b0, b1, hz, hT'⟩
        · exact .inl ⟨f, by rw [h1]; exact f⟩
        · exfalso
          obtain ⟨rfl, h⟩ := I.lev_mid K hG
          exact j2 (by rw [row_eq]; exact h j j1)
        · obtain rfl := I.pin K C O.hl (hP.mono fun j hj => hj.1)
          have high : v - 3 / 2 ≤ τ → ElevenOneOk col x y' l v h := fun g => .inl ⟨f, by rw [hz]; nlinarith⟩
          rcases hT' with ⟨g, -⟩ | g | ⟨j, j1, j2, g⟩
          · exact high (by linarith)
          · exact high (by linarith)
          rcases K.num j with ⟨-, e'⟩ | ⟨e', e''⟩
          · exact high (by rw [g, e']; linarith)
          obtain rfl := O.one j j1 e'
          rw [e''] at j2
          have g1 : (x j).2 = v - 11 / 4 := by linarith
          have g2 : ElevenOneSig x y v j := ⟨g1, Prod.ext (C.yx j1) (le_antisymm (not_lt.1 fun h' => hD (I.rs j j1 e' h')) (by linarith [(I.f2 j j1 e').2.1]))⟩
          refine .inr (.inr (.inr (.inl ⟨h0, z1, sg g2, fun f f1 rf => ?_⟩)))
          rw [hy f f1]
          refine not_lt.1 fun h' => ?_
          have := hco f j f1 j1 (by rw [rf]; push_cast; intro h''; linarith [(I.f1 f f1 rf).2.2]) (by rw [e'', g1]; intro h''; linarith)
          have : rr col f = rr col j := by unfold rr; rw [this]
          omega
      · obtain ⟨β, s, w, t, ⟨b0, b1⟩, -, ⟨-, hw⟩, ⟨e1, e2⟩, -, hB⟩ := breaks_low C hS hW (I.no_home K C) hT
        have hwh := hw h O.hl
        rw [K.kc, h0, abs_zero] at hB
        rcases hB with ⟨g, -⟩ | ⟨-, ⟨g, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨g, rfl⟩⟩⟩
        · norm_num at g
        · linarith
        · exact .inl ⟨f, by rw [e2]; simpa using f⟩
        · exact absurd ⟨by norm_num, by linarith⟩ g
    · -- the signal of `h` is complete
      have mid : (y' l).1 = 0 → ElevenOneOk col x y' l v h := fun z => .inr (.inr (.inr (.inl ⟨h0, z, sg f, fun g g1 g2 => by rw [hy g g1]; exact f' g g1 g2⟩)))
      by_cases hS : Snd col x l
      · rcases mid_kin C h0 hS hL with h1 | ⟨Ξ, hG, j, j1, j2⟩ | ⟨z1, -⟩
        · exact mid (by rw [h1]; exact h0)
        · exfalso
          obtain ⟨rfl, h⟩ := I.lev_mid K hG
          exact j2 (by rw [row_eq]; exact h j j1)
        · exact mid z1
      · obtain ⟨β, s, w, t, ⟨b0, b1⟩, -, ⟨-, hw⟩, ⟨e1, e2⟩, -, hB⟩ := breaks_low C hS hW (I.no_home K C) hT
        have hwh := hw h O.hl
        rw [K.kc, h0, abs_zero] at hB
        rcases hB with ⟨g, -⟩ | ⟨-, ⟨g, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨g, rfl⟩⟩⟩
        · norm_num at g
        · have z2 : (y' l).2 = (x l).2 := by rw [e2]; ring
          exact .inr (.inr (.inl ⟨by linarith, by linarith⟩))
        · have z2 : (y' l).2 = (x l).2 := by rw [e2]; ring
          by_cases hlo : (x l).2 ≤ v - 5 / 2
          · exact .inr (.inr (.inl ⟨hlo, by rw [z2]; exact hlo⟩))
          obtain ⟨a, a1, ra, hxa⟩ : ∃ a, a ≠ l ∧ rr col a = 1 ∧ (x a).2 ≠ v - 3 / 2 := by
            by_contra hN
            push Not at hN
            refine hS (SevenOddSingle.snd_called C O K.rl h0 ⟨(not_le.1 hlo).le, I.xl.2⟩ (fun j j1 j2 => ?_) f.1)
            have rj := elevenOne_rank O K j1 j2
            rw [hN j j1 rj, rj]; push_cast; ring
          exact .inr (.inr (.inr (.inr ⟨a, a1, ra, lt_of_le_of_ne (I.f1 a a1 ra).1.2 hxa, by rw [hy a a1]; exact f' a a1 ra, .inr (sg f)⟩)))
        · exact mid (by rw [e1, h0]; ring)
  · by_cases hS : Snd col x l
    · obtain ⟨hE, q, hq, t, t0, t1, ht⟩ := I.snd_off K C L h0 hS
      obtain ⟨β, b0, b1, h⟩ := SevenOddSingle.ray_home C hE h0 hS hW (I.no_home K C) hL
      have e0 : ((0 : ℝ), v) = onWay 0 v (signalFor col x 0 v q) 0 := by unfold onWay; simp
      have h : y' l = onWay 0 v (signalFor col x 0 v q) (t + β * (0 - t)) := by rw [h, e0]; nth_rw 1 [ht]; rw [way_ray]
      have r1 := (C.ray hq t0 t1 ht).2.1
      have r2 := (C.ray hq (by nlinarith) (by nlinarith) h).2.1
      exact .inl ⟨by linarith, by linarith⟩
    · rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, h2, h3⟩ | K' | ⟨h, -⟩
      · exfalso
        refine I.no_home K C V ⟨fun f hf => h1 f ((foll_iff C.ho C.hn C.hc C.hl).1 hf), fun b' l' hb => ?_, 0, l, C.hl, h0⟩
        obtain ⟨rfl, rfl⟩ := C.ld hb
        rw [offs_mid]
        exact ⟨⟨abs_nonneg _, h2⟩, h3⟩
      swap
      · exact absurd h hS
      have hO := (I.lead_brk K C hW hy h0 hS K' hT).1
      by_cases far : 2 / 5 ≤ |(x l).1|
      · exact .inr (.inl ⟨far, hO.far far⟩)
      rcases E with ⟨f, -⟩ | ⟨f, -⟩ | f | ⟨f, -⟩ | ⟨a, a1, ra, f1, f2, -⟩
      · refine .inl ⟨f, f.trans (not_lt.1 fun hlt => ?_)⟩
        linarith [K'.dn (not_le.1 far) hlt h O.hl]
      · exact absurd f far
      · exact absurd f hD
      · exact absurd f h0
      · exact .inr (.inr (.inr (.inr ⟨a, a1, ra, f1, by rw [hy a a1]; exact f2, .inl ⟨h0, hO⟩⟩)))

/-- **All followers of the first rank rest on their rows**: the state is `SevenOddMate.St0` with the invariant `SevenOddShort.Ep`, for each of them. -/
theorem elevenOne_ep (I : ElevenSet col x y u l v P) (K : ElevenTeam col u l P) (O : One col l h) (E : ElevenOneOk col x y l v h) (al : a ≠ l) (ra : rr col a = 1)
    (hR : ∀ a, a ≠ l → rr col a = 1 → y a = x a ∧ (x a).2 = v - 3 / 2) (K' : Crew0 col u l a) : St0 col x y u l v a a ∧ SevenOddShort.Ep col x y u l v a h := by
  have hf : ∀ p, Fd col u l a p → y p = x p ∧ (x p).2 = v - 3 / 2 := fun p hp => hR p hp.1 (by exact_mod_cast (O.fd K' hp).1)
  refine ⟨⟨I.ab, fun j hj _ => ?_, I.fx K, I.fy K, I.xl, I.yl, I.hh, I.up, fun j j1 h' => ?_, .inl ⟨rfl, I.ld⟩⟩, .inl hf, .inl (.inr (hR a al ra).1), ?_⟩
  · obtain ⟨b1, b2⟩ := hf j hj
    exact ⟨b1, by rw [(O.fd K' hj).1]; linarith⟩
  · rcases K.num j with ⟨r, -⟩ | ⟨r, -⟩
    · rw [(hR j j1 r).1] at h'; exact absurd h' (lt_irrefl _)
    · exact .inl (I.rs j j1 r h')
  · rcases E with f | f | f | ⟨f1, f2, f3, f4⟩ | ⟨b, b1, rb, f1, -⟩
    · exact .inl f
    · exact .inr (.inl f)
    · exact .inr (.inr (.inl f))
    · exact .inr (.inr (.inr (.inl ⟨f1, f2, f3, f4 a al ra⟩)))
    · linarith [(hR b b1 rb).2]

end state

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ V : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l i h : Fin w.1.n} {s t t₀ t₁ T : ℕ} {P : Finset (Fin w.1.n)} {u : Fin w.1.n → ℝ}

/-- **The invariant goes on with the state** `ElevenSet`. -/
theorem elevenOne_keeps (hno : ∀ Y, ¬ Soon r α c Y s T) (G : SevenOddHeld.Going r α c V e l (fun j => j ≠ l) s T) (K : ElevenTeam w.1.col u l P) (O : One w.1.col l h) (h1 : s ≤ t) (h2 : t < T)
    (S : ElevenSet w.1.col (plc r α c t) (tgt r α c t) u l V P) (S' : ElevenSet w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) u l V P) (E : ElevenOneOk w.1.col (plc r α c t) (tgt r α c t) l V h) :
    ElevenOneOk w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) l V h := by
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  have C := G.fix h1
  have C' := G.fix (t := t + 1) (by omega)
  have hW := (eleven_set_goes hno G K h1 h2.le S).2
  rcases event G.pos G.adm G.n5 G.two (G.stay t h1) with ⟨g1, g3⟩ | ⟨i, g1, g3, g4, hT⟩
  · rw [g1]
    exact elevenOne_move S C E g3
  · rw [g3] at C' S' ⊢
    by_cases hi : i = l
    · subst hi; exact elevenOne_lead S S' K C O E hW g4 hT
    · exact elevenOne_foll S S' K C C' O E hW hi g1 g4 hρ hT

/-- **When all followers of the first rank rest on their rows the run ends** (`SevenOddShort.done`). -/
theorem elevenOne_done (hno : ∀ Y, ¬ Soon r α c Y s T) (G : SevenOddHeld.Going r α c V e l (fun j => j ≠ l) s T) (K : ElevenTeam w.1.col u l P) (O : One w.1.col l h)
    (S : ElevenSet w.1.col (plc r α c s) (tgt r α c s) u l V P) (E : ElevenOneOk w.1.col (plc r α c s) (tgt r α c s) l V h)
    (hR : ∀ a, a ≠ l → rr w.1.col a = 1 → tgt r α c s a = plc r α c s a ∧ (plc r α c s a).2 = V - 3 / 2)
    (hE : r.EpochsBetween (4 * (w.1.n * SevenOddShort.cap (δ / α) + 1)) s T) : False := by
  obtain ⟨a, a1, -, ra⟩ := K.one l
  have K' : Crew0 w.1.col u l a := SevenOddSingle.crew_of (G.fix le_rfl) O K.k2 a1 ra K.rl
  obtain ⟨S0, E0⟩ := elevenOne_ep S K O E a1 ra hR K'
  have hg : ∀ q b, s ≤ q → q ≤ T → St0 w.1.col (plc r α c q) (tgt r α c q) u l V a b → tgt r α c q ≠ plc r α c q ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c q)) h :=
    fun q b q1 q2 S' => SevenOddMate.st0_goes G K' ⟨le_rfl, by linarith⟩ le_rfl (hno _) q1 q2 S'
  refine SevenOddShort.done G K' (fun q q1 q2 ⟨b, S'⟩ => ?_) S0 (by rw [(hR a a1 ra).1]) hE
  have F := (SevenOddShort.ep_run G K' O hg ⟨a, S0⟩ E0 q1 q2).2
  exact ⟨(hg q b q1 q2 S').1, (hg q b q1 q2 S').2, fun b S => F.lev S K' O⟩

/-- **From `ElevenSet` with the leader near its level the run ends** within `1 + 6 (n cap + 1)` epochs, if one follower `h` has the last rank. -/
theorem elevenOne_set_end (hno : ∀ Y, ¬ Soon r α c Y s T) (G : SevenOddHeld.Going r α c V e l (fun j => j ≠ l) s T) (K : ElevenTeam w.1.col u l P) (O : One w.1.col l h) (h7 : 7 ≤ w.1.n)
    (S : ElevenSet w.1.col (plc r α c s) (tgt r α c s) u l V P) (E : ElevenOneOk w.1.col (plc r α c s) (tgt r α c s) l V h)
    (hE : r.EpochsBetween (1 + (2 * (w.1.n * SevenOddShort.cap (δ / α) + 1) + 4 * (w.1.n * SevenOddShort.cap (δ / α) + 1))) s T) : False :=
  eleven_set_end_of (J := fun t => ElevenOneOk w.1.col (plc r α c t) (tgt r α c t) l V h) (fun _ _ _ S E => elevenOne_lev S K O E) E
    (fun _ t1 t2 S S' E => elevenOne_keeps hno G K O t1 t2 S S' E)
    (fun _ t1 _ S E hR hE => elevenOne_done (fun Y => not_soon (hno Y) t1) (later G t1) K O S E hR hE) hno G K h7 S hE

/-- **Nobody above its row**: the run ends, for every team. -/
theorem elevenOne_low_end (hno : ∀ Y, ¬ Soon r α c Y s T) (G : SevenOddHeld.Going r α c V e l (fun j => j ≠ l) s T) (h7 : ElevenFree l P) (c2 : (palette w.1.col).card = 2)
    (S : ElevenLow w.1.col (plc r α c s) (tgt r α c s) l V P) (hE : r.EpochsBetween (2 + SevenOddEqual.time w.1.n (δ / α)) s T) : False := by
  rcases level_teams w l with ⟨h, h1, h2, h3⟩ | hm
  swap
  · exact eleven_low_end hno G h7 c2 (fun _ => hm) S hE
  refine eleven_low_end_of hno G h7 c2 (fun t t1 rl S h0 => ?_) S hE
  have O : One w.1.col l h := ⟨h1, by rw [← rl]; unfold rr; rw [h2], fun j j1 rj => by_contra fun hj => h3 j j1 hj (SevenSpanMid.rr_col (rj.trans rl.symm))⟩
  obtain ⟨m1, -⟩ := S.ld.md h0
  have ly := (S.ld.dp (by rw [h0, abs_zero]; norm_num)).2
  exact elevenOne_set_end (fun Y => not_soon (hno Y) t1) (later G t1) (eleven_team (G.fix t1) c2 h7 rl) O h7.n7 (S.set h0) (.inl ⟨by linarith, by linarith⟩)

/-- The number of epochs from the first `LastPhase` on. -/
def elevenOneTime (n : ℕ) (d : ℝ) : ℕ := 5 * (⌊7 / min d 1⌋₊ + 1) + (1 + (SevenOddReach.steps n d + (7 + (2 + SevenOddEqual.time n d))))

/-- **From the first `LastPhase` the run ends**: 11 to 31 robots, two colours, any team, a leader of any rank.  `B` is the number of `SevenOddLevel.level_run`. -/
theorem elevenOne_last_ends_of {B : ℝ} (hB : (w.1.n : ℝ) / 10 + 41 / 10 ≤ B) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h11 : 11 ≤ w.1.n) (h31 : w.1.n ≤ 31) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2)
    (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀) (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t)
    (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hL : LastPhase w.1.col (plc r α c t) l)
    (hE : r.EpochsBetween (5 * (⌊B / min (δ / α) 1⌋₊ + 1) + (1 + (SevenOddReach.steps w.1.n (δ / α) + (7 + (2 + SevenOddEqual.time w.1.n (δ / α)))))) t T) : ∃ Y, Soon r α c Y t T := by
  have hn : 5 ≤ w.1.n := by omega
  obtain ⟨e, H⟩ := eleven_account_of hδ hr ho hn h31 h2 c2 hEn hl hs hD
  -- from the final phase with the true account
  have fin : ∀ u : ℕ, t ≤ u → Fix w.1.col (plc r α c u) (tgt r α c u) e l → LevEndA (fun x y V q => ElevenStrict w.1.col x y l V q) w.1.col (plc r α c u) (tgt r α c u) e l ρ →
      r.EpochsBetween (7 + (2 + SevenOddEqual.time w.1.n (δ / α))) u T → ∃ Y, Soon r α c Y u T := fun u hu C ⟨⟨V, P, q, k, F⟩, h0, g, M, hP, T2⟩ hE => by
    have hF : ElevenFree l P := ⟨by omega, fun Q hQ => eleven_dear c2 C h11 F.I.nl (by linarith [F.I.lv, F.I.pay]) Q hQ⟩
    have hFr := p2_frame δ hδ _ r hr hn h2 α c s hEn.framed u (by omega)
    exact eleven_two_ends hδ hr ho hn h2 c2 hFr C hF T2 F.I F.S F.D F.Y h0 hP (fun _ _ _ hN G S => elevenOne_low_end hN G hF c2 S) hE
  obtain ⟨C, h | ⟨S, V, P, q, k, I, W, D⟩⟩ := H t ht
  · obtain ⟨u, u1, u2, h⟩ := h
    exact absurd h (not_or.2 (hno u u1 u2))
  obtain ⟨h0, i, M, hP⟩ := hL
  by_cases T2 : StopTwo w.1.col (tgt r α c t) l i ρ
  · exact fin t le_rfl C ⟨⟨V, P, q, k, S, I, D, W⟩, h0, i, M, hP, T2⟩ (epochs_fewer hE (by omega))
  have X : StopLevel w.1.col (plc r α c t) (tgt r α c t) l i ρ := by
    clear hE H fin
    exact stopped_level T2 I C h0
  refine level_run (by omega) (elevenOne_sys_of h11 h31 c2) hB fin hδ hr ho hn h2 hEn hs ht (fun u hu => (H u hu).1) ?_ hno X hE
  rcases (H t₀ le_rfl).2 with ⟨u', h1, h3, -⟩ | ⟨S, V, P, q, k, I, W, D⟩
  · omega
  · obtain ⟨d1, d2⟩ := hD.1.lead l (H t₀ le_rfl).1.hl
    have d1 : (plc r α c t₀ l).2 = ρ := d1
    have d2 : (tgt r α c t₀ l).2 = ρ := d2
    exact ⟨⟨V, P, q, k, S, I, D, W⟩, by rw [d1]; linarith, by rw [d2]; linarith⟩

/-- **From the first `LastPhase` the run ends**: 11 to 29 robots, two colours, any team, a leader of any rank. -/
theorem elevenOne_last_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h11 : 11 ≤ w.1.n) (h29 : w.1.n ≤ 29) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2)
    (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀) (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t)
    (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hL : LastPhase w.1.col (plc r α c t) l)
    (hE : r.EpochsBetween (elevenOneTime w.1.n (δ / α)) t T) : ∃ Y, Soon r α c Y t T :=
  elevenOne_last_ends_of (B := 7) (by have : (w.1.n : ℝ) ≤ 29 := by exact_mod_cast h29
                                      linarith) hδ hr ho h11 (h29.trans (by norm_num)) h2 c2 hEn hl hs hD ht hno hL hE

/-- **From `Held` the run ends**: 11 to 31 robots, two colours, any team.  `B` is the number of `SevenOddLevel.level_run`. -/
theorem elevenOne_held_of {B : ℝ} (hB : (w.1.n : ℝ) / 10 + 41 / 10 ≤ B) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h11 : 11 ≤ w.1.n) (h31 : w.1.n ≤ 31) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2)
    (hEn : Entry r α c s) (hH : Held r α c ρ s t₁ l) (hE : r.EpochsBetween (SevenOddReach.steps w.1.n (δ / α) + (5 * (⌊B / min (δ / α) 1⌋₊ + 1) + (1 + (SevenOddReach.steps w.1.n (δ / α) + (7 + (2 + SevenOddEqual.time w.1.n (δ / α))))))) t₁ T) : ∃ Y, Soon r α c Y s T := by
  obtain ⟨t₀, h1, h3, hD, -⟩ := hH.drop
  obtain ⟨T₁, e1, e2⟩ := epochs_add _ (epochs_earlier h3 hE)
  have l2 := epochs_le e2
  rcases stopped_last hδ hr ho (by omega) h2 c2 hEn hH.lead h1 hD le_rfl (fun u g1 g2 => absurd g1 (not_le.2 g2)) e1 with ⟨u, u1, u2, h⟩ | ⟨u, u1, u2, h4, h5, -⟩
  · exact ⟨_, u, h1.trans u1, u2.trans l2, h⟩
  · obtain ⟨Y, u', g1, g2, h⟩ := elevenOne_last_ends_of hB hδ hr ho h11 h31 h2 c2 hEn hH.lead h1 hD u1 h4 h5 (epochs_earlier u2 e2)
    exact ⟨Y, u', h1.trans (u1.trans g1), g2, h⟩

/-- **From `Held` the run ends**: 11 to 29 robots, two colours, any team. -/
theorem elevenOne_held (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h11 : 11 ≤ w.1.n) (h29 : w.1.n ≤ 29) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2)
    (hEn : Entry r α c s) (hH : Held r α c ρ s t₁ l) (hE : r.EpochsBetween (SevenOddReach.steps w.1.n (δ / α) + elevenOneTime w.1.n (δ / α)) t₁ T) : ∃ Y, Soon r α c Y s T :=
  elevenOne_held_of (B := 7) (by have : (w.1.n : ℝ) ≤ 29 := by exact_mod_cast h29
                                 linarith) hδ hr ho h11 (h29.trans (by norm_num)) h2 c2 hEn hH hE

/-- **One constant for the epochs** for all `n ≥ 11` and every `B ≤ 8`. -/
theorem elevenOne_time_of {B : ℝ} (hB : B ≤ 8) (hδ : 0 < δ) (hα : 0 < α) (h11 : 11 ≤ w.1.n) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) :
    SevenOddReach.steps w.1.n (δ / α) + (5 * (⌊B / min (δ / α) 1⌋₊ + 1) + (1 + (SevenOddReach.steps w.1.n (δ / α) + (7 + (2 + SevenOddEqual.time w.1.n (δ / α)))))) ≤ 612 * epochs δ w.1 := by
  have h1 := eleven_steps (w := w) hδ hα (by omega) hsp
  have h3 := SevenOddEqual.time_le (w := w) hδ hα (by omega) hsp
  have hd : 0 < δ / α := div_pos hδ hα
  have key : 5 * (⌊B / min (δ / α) 1⌋₊ + 1) + 10 ≤ SevenOddEqual.time w.1.n (δ / α) := by
    generalize δ / α = d at hd
    have h4 : ⌊B / min d 1⌋₊ ≤ 6 * ⌊3 / 2 / d⌋₊ + 13 := by
      refine (Nat.floor_le_floor (div_le_div_of_nonneg_right hB (lt_min hd one_pos).le)).trans (Nat.lt_succ_iff.1 ((Nat.floor_lt (div_nonneg (by norm_num) (lt_min hd one_pos).le)).2 ?_))
      have h5 := Nat.lt_floor_add_one (3 / 2 / d)
      have h6 : 0 < 3 / 2 / d := by positivity
      push_cast
      rcases le_total d 1 with h' | h'
      · rw [min_eq_left h', show 8 / d = 16 / 3 * (3 / 2 / d) by ring]; linarith
      · rw [min_eq_right h', div_one]
        have : (0 : ℝ) ≤ (⌊3 / 2 / d⌋₊ : ℝ) := Nat.cast_nonneg _
        linarith
    have h5 := Nat.mul_le_mul_right (⌊3 / 2 / d⌋₊ + 4) h11
    unfold SevenOddEqual.time SevenOddEqual.Nn SevenOddEqual.top
    omega
  omega

/-- `elevenOne_time_of` for `elevenOneTime`, where `B = 7`. -/
theorem elevenOne_time_le (hδ : 0 < δ) (hα : 0 < α) (h11 : 11 ≤ w.1.n) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) :
    SevenOddReach.steps w.1.n (δ / α) + elevenOneTime w.1.n (δ / α) ≤ 612 * epochs δ w.1 :=
  elevenOne_time_of (B := 7) (by norm_num) hδ hα h11 hsp

end runs

/-- **`SevenOddLeft.LooseTwo` for odd `n` with `11 ≤ n ≤ 29`, with one constant**, for every team and without its last four hypotheses. -/
theorem elevenOne_loose : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 11 ≤ w.1.n → w.1.n ≤ 29 → Odd w.1.n → (palette w.1.col).card = 2 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → Held r α c ρ s t₁ l →
    ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T → ∃ Y, Soon r α c Y s T :=
  ⟨612, fun _ hδ _ h11 h29 ho c2 _ hr _ _ _ _ _ _ hEn hH _ hT => elevenOne_held hδ hr ho h11 h29 (SevenOddPerSize.perSize_differ c2.ge) c2 hEn hH (epochs_fewer hT (elevenOne_time_le hδ hEn.framed.1 h11 hEn.size))⟩

/-- **`SevenOddPerSize.PerSizeTwoAt n` for every odd `n` from 11 to 29.** -/
theorem elevenOne_per_size {n : ℕ} (h11 : 11 ≤ n) (h29 : n ≤ 29) (ho : Odd n) : SevenOddPerSize.PerSizeTwoAt n := by
  obtain ⟨K, h⟩ := elevenOne_loose
  exact ⟨K, fun δ hδ w hw c2 r hr α c ρ s t₁ l hEn _ _ hH _ T hT _ _ _ => h δ hδ w (hw ▸ h11) (hw ▸ h29) (hw ▸ ho) c2 r hr α c ρ s t₁ l hEn hH T hT⟩

/-- **Eleven robots, two colours.** -/
theorem elevenOne_eleven : SevenOddPerSize.PerSizeTwoAt 11 := elevenOne_per_size le_rfl (by norm_num) (by decide)

/-- **Two colours, every odd `n` from 11 to 29: all teams are solved**, from every start and for every `δ` (`SevenOddPerSize.PerSizeSolved`). -/
theorem elevenOne_solved {n : ℕ} (h11 : 11 ≤ n) (h29 : n ≤ 29) (ho : Odd n) : ∃ C : ℕ, ∀ w : SepWorld, w.1.n = n → (palette w.1.col).card = 2 → SevenOddPerSize.PerSizeSolved C w := by
  obtain ⟨K, h⟩ := elevenOne_loose
  exact SevenOddPerSize.perSize_solved_colours ho ⟨K, fun δ hδ w hw c2 r hr α c ρ s t₁ l hEn _ _ hH _ T hT => h δ hδ w (hw ▸ h11) (hw ▸ h29) (hw ▸ ho) c2 r hr α c ρ s t₁ l hEn hH T hT⟩

end SevenOddElevenOne

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
