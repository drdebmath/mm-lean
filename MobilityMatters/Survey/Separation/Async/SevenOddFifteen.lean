module

public import MobilityMatters.Survey.Separation.Async.SevenOddThirteen

/-!
# Seventh revision, every odd `n ≥ 9`, three colours: the run ends from the first `LastPhase`

Hub task 7609, after task 7606 (`SevenOddThirteen.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals p. 187, the last
signals p. 188).  **The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.  The states, the account and the numbers of epochs are
ours and are not in the paper.

**Since task 7614 the argument is for three or four colours** (`κ`): `odd_ends_of`, for every odd `n ≥ 9` for which any four robots leave an unpaid follower (`SpareFour`).  For three colours and `n ≥ 15` this is `SevenOddThirteen.spare_of`, and `odd_ends` has its old statement; for four colours and `n ≥ 11` it is
`SevenOddFourColours.fourColours_spare`.  In the text below, written for three colours, read `V - κ + 1/2` for `V - 5/2`, "the rank `κ - 1`" for "the second rank", and "the ranks below `κ - 1`" for "the first rank" in `Mc` and `Under.r1`.

* **Item (1), every odd `n ≥ 15`** (`odd_ends`): from the first `LastPhase` after `Dropped` the run is over or all robots rest within `2 (7 + SevenOddRank.time n (δ / α)) + SevenOddReach.steps n (δ / α)` epochs, for a leader of any rank, with no
  hypothesis on the state and none on the colours.  The case that was open is a leader of the last rank with only one follower of its colour.
* **Item (2)** (`drain_all`): the statement of `SevenOddDrain.LooseDrain` for every fixed odd `n ≥ 9` and three colours, a leader of any rank and no condition on the colours.  The constant depends on `n`: `312 n + 176` for `n ≥ 15`.

## Why

*The only call that is not under the level `V`* (`SevenOddRank.Mc`).  In the final phase all followers but one, `i`, can look right for a lower level only if this is `V - 5/2`, `i` is the only follower of the last rank, and all others are exactly at the height
`V - 5/2` (`SevenOddRank.Fv.lev_or`).  Then the second rank rests on its row for `V`, and the first rank has passed there after wrong calls.  The leader can also see a good view for `V - 5/2` at a signal point of `i`; then it stays (`SevenOddRank.snd_live`).  So
`SevenOddTwoOff.two_ends_or` gives the end of the run or a time with the call `Mc`.

*After this call the level cannot go down again* (`Under`).  Let `u = V - 5/2`.  All followers but `i` are at `u`, with targets at `u - 5/4` or higher.  The unpaid ones rest at `u`.  So the account `SevenOddCount.Acct` holds anew, for the level `u`, the row
`u + 1/10` and the old set `P` of paid followers (`under_of`).  A level of this account is at least `u`, by `Acct.lv`, and levels never go up; so it is `u` for ever.  A wrong call that is followed by another call or by a service would lower the
level by its price (`SevenOddWrongCalls.pays`).  So each call is followed only by calls of the same follower for the same rank, or by the service for its own rank (`Under.again`).  Hence no follower but the one that is called now ever has a target below its row for
`u` (`Under.up`).

*The second final phase.*  The count of `SevenOddReach` gives the end or a second `LastPhase` within `steps n (δ / α)` epochs.  An unpaid follower of its pattern rests on its row for `u` (`Under.rest`): all followers of the first rank are paid (`Under.r1`), and an
unpaid one of another rank that is still at `u` would put a follower of the first rank above `u`.  So the state is `SevenOddFinal.Last`, and nobody is low.  Then it is not `SevenOddFinal.TwoOff`, and `SevenOddFinal.last_ends_of` ends the run (`under_ends`).

Whether a run after an `Entry` comes to `Mc` at all is **not decided**; the proof does not need it.

## Status

`Fix`: as in `SevenOddHeld`.  `Run`: `0 < δ`, an admitted run, three or four colours, an `Entry` at `s`, `l` leads at `s`.  `First`: a time `t₀ ≥ s` with `Dropped` for the row `ρ`, `t ≥ t₀`, `LastPhase` at `t`, and the run neither over nor in `LastPhase` between `t₀` and `t`.
`Look`: a `Turn` of one robot that rests, the other targets unchanged, no `WaitAt`.

| statement | status | hypotheses |
|---|---|---|
| `SpareFour` | DEFINED | |
| `under_of` | PROVED | `SevenOddRank.Fv` with the set `B`, `Mc` for the new target of `i`, `y i = x i`, the other targets unchanged, `Fix`, `Nest`, `B ⊆ P`, the prices of `P` together at most `1/10`, the leader not in `P` |
| `Under.move` | PROVED | `Under`, `Fix` before and after the move |
| `Under.again` | PROVED | `Under`, `Fix`, `q ≠ l` and `g ≠ l`, `1 ≤ k' ≤ (palette col).card`, `0 ≤ t ≤ 1`, a follower `q` is called, the leader is on the ray of a signal under `u` |
| `Under.foll`, `Under.lead` | PROVED | `Under`, `Fix` (for `foll` also after the *Look*), three or four colours, `n ≥ 9`, `Look` |
| `Under.rest`, `Under.last` | PROVED | `Under`, `Fix`, three or four colours, a leader of the last rank, a pattern of last signals of all followers but one; for `rest` an unpaid follower of the pattern and no call pending; for `last` `n ≥ 9` and the leader on the middle column |
| `under_ends` | PROVED | `Run`, odd `n ≥ 9`, a leader of the last rank, `Fix` from `t ≥ s` on, `Under` at `t`, the leader at `t` not lower than `u - 3 κ - 5/2`, place and target |
| `odd_ends_of` | PROVED | `Run`, `First`, odd `n ≥ 9`, `SpareFour` |
| `odd_ends` (item (1)) | PROVED | `Run` with exactly three colours, `First`, odd `n ≥ 15` |
| `drain_all` (item (2)) | PROVED | one odd `n ≥ 9`, `0 < δ`, an admitted run, three colours, an `Entry`, `Held` |
| a run after an `Entry` with a call `Mc` | OPEN, not needed | |
| the same for exactly four colours | not here: `SevenOddFourColours.fourColours_ends` | see there |
| `SevenOddDrain.LooseDrain` with one constant for all `n`; five colours or more (hub task 7620) | OPEN, no attempt here | |

## Limits

* Three or four colours; `drain_all` is for exactly three.  "All robots rest" is said of one moment, as in `Soon`.  The constant of `drain_all` depends on `n`; `LooseDrain` asks for one constant for all `n`.
* No run was searched for.
* Import closure: 166 modules of this library with this file (limit 180).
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

namespace SevenOddFifteen

open SevenSpan (plc tgt)
open SevenSpanOdd (Out same_col)
open SevenSpanMid (rr row_eq rr_one Mv Pat Gd)
open SevenMixed (Turn)
open SevenOddHeld (Fix Dn event)
open SevenOddEnter (Entry Soon Held)
open SevenOddWrongCalls (LastPhase Fl nearer pays)
open SevenRowRest (Dropped)
open SevenOddFinal (Nest Home Last TwoOff)
open SevenOddRank (time Fv Mc McAt)
open SevenOddBottom (two_of)
open SevenOddSink (wt wt_pos)
open SevenOddCount (Acct homecoming_pays)
open SevenOddReach (steps stepsM)

section state

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q p : Fin n} {v u M δ : ℝ} {k : ℕ} {P B : Finset (Fin n)}

/-! ## The state after a call under the lower level -/

/-- **Any four robots leave a follower that has not been paid**, in every state of the team with nested paid followers: this is what `odd_ends_of` asks of the prices. -/
def SpareFour {n m : ℕ} (col : Fin n → Fin m) (l : Fin n) : Prop := ∀ {x y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {P : Finset (Fin n)}, Fix col x y e l → l ∉ P → ∑ j ∈ P, wt n (palette col).card e j ≤ 1 / 10 → Nest x l P →
  ∀ Q : Finset (Fin n), Q.card ≤ 4 → ∃ j, j ∉ Q ∧ j ≠ l ∧ j ∉ P

/-- **The state after a call under `u = v - κ + 1/2`, `κ` colours**: the account of `SevenOddCount` for the level `u` and the row `u + 1/10`, so that the level cannot go down any more (`Acct.lv`); all followers before the last rank but one are among the paid ones (`r1`), and **no
follower but the one that is called now has a target below its row for `u`** (`up`). -/
structure Under (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (u : ℝ) (P : Finset (Fin n)) (q : Fin n) (k : ℕ) : Prop where
  ac : Acct col x y e l (u + 1 / 10) u P q k fun _ => False
  ho : Home x y l (u + 1 / 10) u P
  ne : Nest x l P
  r1 : ∀ j, j ≠ l → rr col j + 1 < (palette col).card → j ∈ P
  up : ∀ j, j ≠ l → j ≠ q → rowOf col u j ≤ (y j).2

/-- **The start**: just after the call `SevenOddRank.Mc` of the follower `i` of the last rank.  `P` are the followers that were paid before the final phase; they contain those that can be off their rows (`hB`). -/
theorem under_of (I : Fv col x y l v B p) (H : Mc col x y l v p i (y' i)) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (C : Fix col x y e l)
    (hP : ∑ j ∈ P, wt n (palette col).card e j ≤ 1 / 10) (hB : B ⊆ P) (nl : l ∉ P) (N : Nest x l P) : ∃ k, Under col x y' e l (v - (palette col).card + 1 / 2) P i k := by
  obtain ⟨hil, ri⟩ := H.il
  obtain ⟨k, k1, k2, hs, hz⟩ := H.sg
  have k3 : ((k : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast k2
  have kk : (3 : ℝ) ≤ (palette col).card := I.cm.k3
  have ri' : ((rr col i : ℕ) : ℝ) = (palette col).card := by exact_mod_cast ri
  have hr := rr_one col
  obtain ⟨-, c2, c3, -, c5⟩ := C.facts hil k1 k2 hs
  have hl := hy l hil.symm
  have hxi := (I.cm.fx i hil).2
  have hlt := H.lt
  -- the leader goes outwards
  have hO : Out (x l) (y l) (fun _ : Fin n => False) x := by
    rcases I.cm.ld with (⟨-, h⟩ | ⟨h, -⟩) | ⟨g, hg, t, t', t0', h1, h2, h3, -⟩
    · exact h
    · exact absurd h H.h0
    · linarith [(C.ray hg (t0'.trans h1) h2 h3).2.1]
  have hyl : (y l).2 ≤ (x l).2 := (hO.near (by linarith)).2.1
  have old : ∀ j, j ≠ l → j ≠ i → j ∉ P → v - (palette col).card + 1 / 2 ≤ (y' j).2 := fun j j1 j2 j3 => by
    have hx := H.al j j1 j2
    have h3 : rr col j < (palette col).card := by
      by_contra h
      have h : ((palette col).card : ℝ) ≤ rr col j := by exact_mod_cast not_lt.1 h
      linarith [(I.cm.fx j j1).2]
    rw [hy j j2, (I.ex j j1 (fun h => j3 (hB h)) h3).1, hx]
  refine ⟨k, ⟨by linarith, by linarith, nl, fun j hj => ?_, fun j j1 j2 j3 => .inl (by linarith [old j j1 j2 j3]), fun _ h => h.elim, by rw [hl]; constructor <;> linarith,
    fun _ => .inr fun j j1 j2 j3 => by linarith [old j j1 j2 j3], fun _ => ?_, .inr ⟨hil, k1, k2, ⟨x l, hs, Fl.self H.h0⟩, by rw [hl]; exact hO, hz, fun j j1 h => ?_⟩, N⟩,
    fun h => absurd h H.h0, N, fun j j1 h1 => ?_, fun j j1 j2 => ?_⟩
  · by_cases h : j = i
    · subst h; exact ⟨by linarith, hlt.le, by linarith⟩
    have hx := H.al j hj h
    have g1 := I.cm.fy j hj
    rw [hy j h, hx]
    refine ⟨by linarith, ?_, le_rfl⟩
    by_cases h1 : rr col j + 1 < (palette col).card
    · exact H.p2.2 j hj h1 hx.le
    · have : ((palette col).card : ℝ) ≤ rr col j + 1 := by exact_mod_cast not_lt.1 h1
      linarith
  · rw [hl]
    rcases I.cm.hh (.inl (by linarith)) with h | ⟨h, -⟩ | ⟨-, -, h⟩
    · exact .inl h
    · exact .inr (.inl ⟨h, i, hil, by linarith⟩)
    · linarith
  · -- no follower is nearer than `i`
    exfalso
    obtain ⟨Ξ, k', a1, a2, a3, -, a4, -⟩ := nearer C H.nw H.h0 hil H.lk fun h' => by rw [h'] at hlt; exact lt_irrefl _ hlt
    obtain ⟨-, rfl⟩ := C.dec hil hil k1 k2 a1 a2 hs a3
    obtain rfl := SevenOddReach.sig_level (hs.symm.trans a3)
    have h1 := a4 j j1 h
    rw [H.al j j1 fun h' => by rw [h'] at h; exact lt_irrefl _ h, row_eq] at h1
    linarith [hr j]
  · refine hB (by_contra fun h => ?_)
    have h2 := (I.ex j j1 h (by omega)).2
    rw [H.al j j1 fun h' => by rw [h', ri] at h1; omega] at h2
    have h1 : ((rr col j : ℕ) : ℝ) + 1 + 1 ≤ (palette col).card := by exact_mod_cast h1
    linarith
  · rw [hy j j2, row_eq]; linarith [(I.cm.fy j j1).1, hr j]

namespace Under

variable (S : Under col x y e l u P q k) (C : Fix col x y e l)
include S C

/-- **A move.** -/
theorem move (C' : Fix col x' y e l) (h : Mv x y x') : Under col x' y e l u P q k :=
  ⟨S.ac.move C h C', S.ho.move S.ac C h, S.ne.move C C' S.ac.nl, S.r1, S.up⟩

/-- The next call or the next service has the same level: the call before was for the same follower and the same rank. -/
theorem again {g : Fin n} {k' : ℕ} {t : ℝ} (hq : q ≠ l) (hg : g ≠ l) (k1 : 1 ≤ k') (k2 : k' ≤ (palette col).card) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (h : x l = onWay 0 u (sig n (palette col).card 0 u (x g).1 k') t) : t = 1 ∧ g = q ∧ k' = k := by
  obtain ⟨-, m1, m2, ⟨p, hp, hF⟩, -⟩ := S.ac.ld.resolve_left fun h => hq h.1
  exact ((pays C hq hg m1 m2 k1 k2 hp hF t0 t1 h).resolve_left fun h => by
    linarith [wt_pos C hq, SevenOddSink.wt_le C hq m1 m2]).2

/-- **A follower looks.** -/
theorem foll (C' : Fix col x y' e l) (c3 : (palette col).card = 3 ∨ (palette col).card = 4) (h9 : 9 ≤ n) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i)
    (hy : ∀ j, j ≠ i → y' j = y j) (hT : Turn col x i δ (y' i)) : LastPhase col x l ∨ ∃ q k, Under col x y' e l u P q k := by
  rcases S.ac.foll_step C c3 h9 hW hi hyi hy hT (B' := fun _ => False) (fun _ h => h.elim) with h | ⟨h, -⟩ | ⟨Ξ, P', k', ⟨k1, k2, hs⟩, h0, hV, -, -, J, H⟩
  · exact .inl h
  · rw [h]; exact .inr ⟨q, k, S⟩
  obtain rfl : Ξ = u := le_antisymm hV (by linarith [J.lv])
  have HM : Home x y' l (Ξ + 1 / 10) Ξ P := fun h => absurd h h0
  right
  by_cases hq : q = l
  · obtain rfl : P' = P := H.resolve_right fun h => h.1 hq
    exact ⟨i, k', J, HM, S.ne, S.r1, fun j j1 j2 => by rw [hy j j2]; exact S.up j j1 (by rw [hq]; exact j1)⟩
  obtain ⟨-, rfl, -⟩ := S.again C hq hi k1 k2 zero_le_one le_rfl (by rw [onWay_one]; exact hs)
  have J' : Acct col x y' e l (Ξ + 1 / 10) Ξ P i k' fun _ => False := by
    rcases H with rfl | ⟨-, rfl, -⟩
    · exact J
    · exact SevenOddTwoOff.drop_q J C' hi S.ac.nl S.ne
  exact ⟨i, k', J', HM, S.ne, S.r1, fun j j1 j2 => by rw [hy j j2]; exact S.up j j1 j2⟩

/-- **The leader looks.** -/
theorem lead (c3 : (palette col).card = 3 ∨ (palette col).card = 4) (h9 : 9 ≤ n) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j)
    (hT : Turn col x l δ (y' l)) : LastPhase col x l ∨ ∃ q k, Under col x y' e l u P q k := by
  by_cases hz : y' l = x l
  · have : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, hz, hyl]
      · exact hy j hj
    rw [this]; exact .inr ⟨q, k, S⟩
  -- nobody is called after a service or a homecoming, and nobody is low
  have all : (q ≠ l → rowOf col u q ≤ (y q).2) → ∀ j, j ≠ l → j ≠ l → rowOf col u j ≤ (y' j).2 := fun h j j1 _ => by
    rw [hy j j1]
    by_cases hj : j = q
    · subst hj; exact h j1
    · exact S.up j j1 hj
  rcases S.ac.lead_step C c3 h9 hW hyl hy hT (B' := fun _ => False) (fun _ h => h) with h | ⟨J, h⟩ | ⟨h0, hlt, ⟨H, hH, h1, h3⟩, -⟩ | ⟨Ξ, P', hV, J, H, hG, hS, hSd, g, t, t', hg, b1, b2⟩
  · exact .inl h
  · refine .inr ⟨q, k, J, ?_, S.ne, S.r1, fun j j1 j2 => by rw [hy j j1]; exact S.up j j1 j2⟩
    rcases h with h | K
    · rw [h]; exact S.ho
    · exact S.ho.brk S.ac hy K
  · right
    obtain rfl : H = u := le_antisymm (by
      obtain ⟨j, j1, -⟩ := S.ac.pin C c3 h9 l
      rw [← h1 j j1]; exact (S.ac.fo j j1).2.2) (by linarith)
    have hq : q = l := by_contra fun hq => by
      obtain ⟨-, m1, m2, ⟨p, hp, hF⟩, -⟩ := S.ac.ld.resolve_left fun h => hq h.1
      obtain ⟨f1, f2⟩ := hF.2 hlt
      linarith [homecoming_pays C hq m1 m2 hp, wt_pos C hq, SevenOddSink.wt_le C hq m1 m2]
    obtain ⟨J, -⟩ := SevenOddTwoOff.home_step S.ac C hy hT h0 hlt hH h1 h3 (Finset.Subset.refl P) (fun h => absurd hq h) S.ac.nl (fun _ => S.ne) S.ac.pay le_rfl
    exact ⟨l, 0, J, fun h => absurd h h0, S.ne, S.r1, all fun h => absurd hq h⟩
  right
  obtain rfl : Ξ = u := le_antisymm hV (by linarith [J.lv])
  by_cases hq : q = l
  · obtain rfl : P' = P := H.resolve_right fun h => h.1 hq
    exact ⟨l, 0, J, fun h0 => .inl ⟨SevenOddTwoOff.ray_mid C hg b1 h0, SevenOddTwoOff.ray_mid C hg b2⟩, S.ne, S.r1, all fun h => absurd hq h⟩
  have h0 : (x l).1 ≠ 0 := fun h => hq (SevenOddFinal.none_called S.ac h)
  clear H b1 b2 hg
  obtain ⟨Λ, g, hg, hG', t, t', t0, t1, t0', t1', b1, b2, b3⟩ := SevenOddSink.serve C h0 hS hSd hz
  obtain ⟨g₁, g₂, n1, n2, n3⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
  obtain rfl := SevenOddHeld.gd_two (hG g₁ n1) (hG g₂ n2) (hG' g₁ n1) (hG' g₂ n2) n3
  obtain ⟨ht, rfl, hk⟩ := S.again C hq hg (rk_pos (mem_palette col g)) (rk_le _ _) t0 t1 b1
  have hk : ((k : ℕ) : ℝ) = rr col g := by exact_mod_cast hk.symm
  have xg := b3 ht
  obtain ⟨-, -, -, -, -, hyq, -⟩ := S.ac.ld.resolve_left fun h => hq h.1
  have yg : rowOf col Λ g ≤ (y g).2 := by rw [row_eq]; linarith
  refine ⟨l, 0, S.ac.of_view C hy hg hG t0 t1 t0' t1' b1 b2 b3 S.ac.lv le_rfl S.ac.pay S.ac.nl S.ne (fun j j1 j3 => ?_) fun _ h => h.elim, fun h => absurd h h0, S.ne, S.r1, all fun _ => yg⟩
  by_cases hj : j = g
  · subst hj
    exact .inr ⟨Prod.ext (C.yx j1) (le_antisymm (S.ac.fo j j1).2.1 (by rw [xg]; exact yg)), xg⟩
  · exact S.ac.gd j j1 hj j3

/-! ## The second final phase -/

/-- **An unpaid follower of the pattern rests on its row for `u`.**  Else it is at `u`, and so it does not have the first rank; but then a follower of the first rank in the pattern would be above `u`.  (`SevenOddLarge.last_rest` has this from `Sides`, which
does not hold here.) -/
theorem rest (c3 : (palette col).card = 3 ∨ (palette col).card = 4) (rl : rr col l = (palette col).card) (hP : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) (hj : j ≠ l) (hji : j ≠ i) (hjP : j ∉ P) (hq : q = l) : Dn col x y u j := by
  refine (S.ac.gd j hj (by rw [hq]; exact hj) hjP).resolve_left fun near => ?_
  obtain ⟨-, f2, f3⟩ := S.ac.fo j hj
  have h2 : 2 ≤ rr col j := by
    have := rk_pos (mem_palette col j)
    have h1 : rr col j ≠ 1 := fun h => hjP (S.r1 j hj (by omega))
    unfold rr at h1 ⊢; omega
  have h2 : (2 : ℝ) ≤ rr col j := by exact_mod_cast h2
  obtain ⟨g₁, g₂, g3, ⟨g4, g5⟩, g6, g7⟩ := two_of C rl (k := 1) le_rfl (by omega)
  have key : ∀ g, g ≠ l → g ≠ i → rr col g = 1 → False := fun g a1 a2 a3 => by
    have a3 : ((rr col g : ℕ) : ℝ) = 1 := by exact_mod_cast a3
    linarith [(hP.1 g ⟨a1, a2⟩).1, (hP.1 j ⟨hj, hji⟩).2, (S.ac.fo g a1).2.2]
  by_cases h : g₁ = i
  · exact key g₂ g6 (fun h' => g3 (h.trans h'.symm)) g7
  · exact key g₁ g4 h g5

/-- **The state at the second final phase** is `SevenOddFinal.Last` for the level `u`, and no follower has a target below its row. -/
theorem last (c3 : (palette col).card = 3 ∨ (palette col).card = 4) (h9 : 9 ≤ n) (rl : rr col l = (palette col).card) (h0 : (x l).1 = 0) (hP : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) :
    Last col x y e l i (u + 1 / 10) u P k ∧ ∀ j, j ≠ l → rowOf col u j ≤ (y j).2 := by
  have hr := rr_one col
  obtain rfl := SevenOddFinal.none_called S.ac h0
  have all : ∀ j, j ≠ q → j ≠ i → j ∉ P → Dn col x y u j := fun j j1 j2 j3 => S.rest C c3 rl hP j1 j2 j3 rfl
  have tr : ∀ a b, ∃ j, j ≠ q ∧ j ≠ i ∧ j ≠ a ∧ j ≠ b ∧ j ∉ P := SevenOddFinal.dear_nest34 C c3 h9 S.ac.nl (by linarith [S.ac.pay]) S.ne i
  obtain ⟨a, a1, a2, -, -, a3⟩ := tr i i
  obtain ⟨b, b1, b2, ba, -, b3⟩ := tr a a
  obtain ⟨c, c1, c2, ca, cb, c4⟩ := tr a b
  -- three followers on their rows are not in two columns
  have hM : M = u - 1 / 2 := by
    by_contra hM
    have off : ∀ j, j ≠ q → j ≠ i → j ∉ P → (x j).2 ≠ M - rr col j := fun j j1 j2 j3 h => hM (by
      have := (all j j1 j2 j3).2
      rw [row_eq] at this; linarith)
    exact SevenOddSink.three_far C a1 b1 c1 ba.symm ca.symm cb.symm (hP.2 a b ⟨a1, a2⟩ ⟨b1, b2⟩ (off a a1 a2 a3) (off b b1 b2 b3)) (hP.2 a c ⟨a1, a2⟩ ⟨c1, c2⟩ (off a a1 a2 a3) (off c c1 c2 c4))
  have low : ¬ u + 1 / 10 - 1 / 10 ≤ (y a).2 := fun h => by
    obtain ⟨d1, d2⟩ := all a a1 a2 a3
    rw [d1, d2, row_eq] at h; linarith [hr a]
  obtain ⟨m1, m2⟩ := (S.ho h0).resolve_right fun h => low (h a a1 a3)
  exact ⟨⟨S.ac, h0, m1, m2, ((S.ac.hh (by rw [h0, abs_zero]; norm_num)).resolve_right fun h => low (h a a1 a1 a3)).2, fun j j1 j2 => by rw [row_eq]; linarith [(hP.1 j ⟨j1, j2⟩).2], all, tr⟩,
    fun j j1 => S.up j j1 j1⟩

end Under

end state

/-! ## The run -/

section run

variable {δ α c ρ u : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {l : Fin w.1.n} {e : Fin w.1.n ≃ Fin w.1.n} {s t t₀ T : ℕ} {P : Finset (Fin w.1.n)}

/-- **From the state `Under` to the end**: within `steps n (δ / α)` epochs the run is over or all robots rest, or there is a second final phase; its level is `u` again and no follower is low, so it is not `SevenOddFinal.TwoOff`, and the run ends within
`7 + SevenOddRank.time n (δ / α)` epochs. -/
theorem under_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h9 : 9 ≤ w.1.n) (c3 : (palette w.1.col).card = 3 ∨ (palette w.1.col).card = 4) (rl : rr w.1.col l = (palette w.1.col).card) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t)
    (Fx : ∀ t', t ≤ t' → Fix w.1.col (plc r α c t') (tgt r α c t') e l) (hd : u - 3 * (palette w.1.col).card - 5 / 2 ≤ (plc r α c t l).2 ∧ u - 3 * (palette w.1.col).card - 5 / 2 ≤ (tgt r α c t l).2)
    (S : ∃ q k, Under w.1.col (plc r α c t) (tgt r α c t) e l u P q k) (hE : r.EpochsBetween (stepsM w.1.n (δ / α) (palette w.1.col).card + (7 + time w.1.n (δ / α))) t T) :
    ∃ v, (u ≤ v ∧ v ≤ u + 9 / 40) ∧ Soon r α c (v * α) t T := by
  have hn : 5 ≤ w.1.n := le_trans (by norm_num) h9
  obtain ⟨T₁, e1, e2⟩ := epochs_add _ hE
  have l2 := epochs_le e2
  have hA : ∃ V P q k, Acct w.1.col (plc r α c t) (tgt r α c t) e l (u + 1 / 10) V P q k fun _ => False := by
    obtain ⟨q, k, S⟩ := S
    exact ⟨u, P, q, k, S.ac⟩
  rcases SevenOddReach.run_lastM_at hδ hr hn ho rfl hEn hs ⟨by linarith [hd.1], by linarith [hd.2]⟩ (SevenOddCount.sys_nine c3 h9) Fx hA le_rfl (fun u' g1 g2 => absurd g1 (not_le.2 g2)) e1 with
    ⟨u', u1, u2, h⟩ | ⟨u', u1, u2, hF, h0, i, M, hP⟩
  · exact ⟨u + 1 / 10, ⟨by linarith, by linarith⟩, u', u1, u2.trans l2, h⟩
  have h2 : ∃ i j, w.1.col i ≠ w.1.col j := (Fx t le_rfl).h2
  obtain ⟨hα, e', he⟩ := id hEn.framed
  have sy : ∀ t ≥ s, SevenReturns.Stay r α c e' t := SevenReturns.stay_run hr hn h2 ⟨hα, he⟩
  -- the state is kept up to the second final phase
  have along : ∀ t', t ≤ t' → t' ≤ u' → ∃ q k, Under w.1.col (plc r α c t') (tgt r α c t') e l u P q k := fun t' t1 => by
    induction t', t1 using Nat.le_induction with
    | base => exact fun _ => S
    | succ t' t1 ih =>
      intro t2
      obtain ⟨q, k, S⟩ := ih (by omega)
      have C := Fx t' t1
      have C' := Fx (t' + 1) (by omega)
      obtain ⟨n1, n2⟩ := hF t' t1 (by omega)
      have hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t')) h := fun h => n1 (.inr (.inl (S.ac.settled C c3 h)))
      rcases event hδ hr hn h2 (sy t' (hs.trans t1)) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
      · rw [h1] at C' ⊢
        exact ⟨q, k, S.move C C' h3⟩
      · rw [h3] at C' ⊢
        by_cases hi : i = l
        · subst hi; exact (S.lead C c3 h9 hW h1 h4 hT).resolve_left n2
        · exact (S.foll C C' c3 h9 hW hi h1 h4 hT).resolve_left n2
  obtain ⟨q, k, S'⟩ := along u' u1 le_rfl
  have C := Fx u' u1
  obtain ⟨L, no⟩ := S'.last C c3 h9 rl h0 hP
  rcases SevenOddFinal.last_ends_of34 hδ hr ho h9 c3 hEn hl hs u1 C (by linarith) (by linarith) L with ⟨v, ⟨v1, v2⟩, h⟩ | ⟨-, a, -, a1, -, -, ⟨-, a2⟩, -⟩
  · obtain ⟨p, p1, p2, p3⟩ := h T (epochs_earlier u2 e2)
    exact ⟨v, ⟨by linarith, by linarith⟩, p, u1.trans p1, p2, p3⟩
  · exact absurd a2 (not_lt.2 (no a a1))

/-- **From the first `LastPhase` to the end, three or four colours**, every odd `n ≥ 9` for which any four robots leave an unpaid follower (`SpareFour`), a leader of any rank, no other hypothesis on the state or on the colours.  Within
`2 (7 + SevenOddRank.time n (δ / α)) + SevenOddReach.stepsM n (δ / α) κ` epochs the run is over or all robots rest.  The height is within `1/8` of the row, or about `κ - 1/2` below it. -/
theorem odd_ends_of (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h9 : 9 ≤ w.1.n) (c3 : (palette w.1.col).card = 3 ∨ (palette w.1.col).card = 4) (l3 : SpareFour w.1.col l) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t) (hF : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hL : LastPhase w.1.col (plc r α c t) l)
    (hE : r.EpochsBetween (7 + time w.1.n (δ / α) + (stepsM w.1.n (δ / α) (palette w.1.col).card + (7 + time w.1.n (δ / α)))) t T) :
    ∃ v, (ρ - (palette w.1.col).card + 2 / 5 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ Soon r α c (v * α) t T := by
  have kq : 1 ≤ (palette w.1.col).card - 1 ∧ (palette w.1.col).card - 1 < (palette w.1.col).card ∧ (palette w.1.col).card - 1 + 1 = (palette w.1.col).card ∧ 3 ≤ (palette w.1.col).card := by
    generalize (palette w.1.col).card = κ at c3 ⊢; omega
  obtain ⟨T₁, e1, e2⟩ := epochs_add _ hE
  have l2 := epochs_le e2
  obtain ⟨e, H⟩ := SevenOddTwoOff.book_run34 hδ hr ho h9 c3 hEn hl hs hD
  obtain ⟨C, h⟩ := H t ht
  obtain ⟨Sd, V, P, q, k, F, I, D, N, E⟩ := h.resolve_left fun ⟨u, u1, u2, h⟩ => h.elim (hF u u1 u2).1 (hF u u1 u2).2
  obtain ⟨h0, i, M, hP⟩ := hL
  obtain ⟨-, S⟩ := SevenOddFinal.last_rows34 I Sd D N C c3 h9 h0 hP
  obtain rfl := SevenOddFinal.none_called I h0
  have hv1 := I.lv
  have hv2 := I.top C
  have kk : (3 : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast kq.2.2.2
  have near : ∀ {v}, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ + 1 / 8) → Soon r α c (v * α) t T₁ → ∃ v, (ρ - (palette w.1.col).card + 2 / 5 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ Soon r α c (v * α) t T := fun {v} hv ⟨p, p1, p2, p3⟩ =>
    ⟨v, ⟨by linarith [hv.1, kk], hv.2⟩, p, p1, p2.trans l2, p3⟩
  rcases SevenOddFinal.last_ends_of34 hδ hr ho h9 c3 hEn hl hs ht C hv1 hv2 S with ⟨v, hv, h⟩ | hO
  · exact near hv (h T₁ e1)
  have rl := hO.1
  have hpay : ∑ j ∈ P, wt w.1.n (palette w.1.col).card e j ≤ 1 / 10 := by linarith [I.pay]
  obtain ⟨p, -, -, ⟨p1, p2⟩, -⟩ := two_of C rl (k := (palette w.1.col).card - 1) kq.1 kq.2.1
  have p3 : rr w.1.col p + 1 = (palette w.1.col).card := by rw [p2]; exact kq.2.2.1
  have p4 : rr w.1.col p < (palette w.1.col).card := by rw [p2]; exact kq.2.1
  obtain ⟨v, hv, h⟩ := SevenOddTwoOff.two_ends_or hδ hr ho h9 c3 hEn hl (hs.trans ht) C S p1 p4 (E.st p p1 p1 p4) (.inr (.inr p3))
    (.inr ⟨SevenOddThirteen.fixed_of S C (l3 C I.nl hpay N), SevenOddThirteen.second C kq.2.2.2 E rl⟩) hO
  rcases h T₁ e1 with h | ⟨u, u1, u2, J, hx, i', ⟨h1, h4⟩, W⟩
  · exact near hv h
  -- a call under `V - κ + 1/2`
  have Cu := (H u (ht.trans u1)).1
  have Cu' := (H (u + 1) (by omega)).1
  have B := under_of J W h1 h4 Cu hpay (fun j hj => by
    obtain ⟨-, j1, j2⟩ := Finset.mem_filter.1 hj
    exact SevenOddTwoOff.low_paid S C j1 j2) I.nl (N.move C Cu I.nl)
  obtain ⟨v, ⟨v1, v2⟩, p', g1, g2, g3⟩ := under_ends (t := u + 1) (T := T) (u := V - (palette w.1.col).card + 1 / 2) hδ hr ho h9 c3 rl hEn hl (by omega) (fun t' h' => (H t' (by omega)).1) (by
      rw [hx, h4 _ W.il.1.symm]
      exact ⟨by linarith [J.cm.xl.1], by linarith [J.cm.yl.1]⟩) (by rw [hx]; exact ⟨i', B⟩) (epochs_earlier (by omega) e2)
  exact ⟨v, ⟨by linarith, by linarith⟩, p', by omega, g2, g3⟩

/-- **Item (1): from the first `LastPhase` to the end, every odd `n ≥ 15`**, three colours, a leader of any rank, no hypothesis on the state or on the colours.  Within `2 (7 + SevenOddRank.time n (δ / α)) + SevenOddReach.steps n (δ / α)` epochs the run is over or
all robots rest.  The height is within `1/8` of the row, or about `5/2` below it. -/
theorem odd_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h15 : 15 ≤ w.1.n) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t) (hF : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hL : LastPhase w.1.col (plc r α c t) l)
    (hE : r.EpochsBetween (7 + time w.1.n (δ / α) + (steps w.1.n (δ / α) + (7 + time w.1.n (δ / α)))) t T) :
    ∃ v, (ρ - 13 / 5 ≤ v ∧ v ≤ ρ + 1 / 8) ∧ Soon r α c (v * α) t T := by
  have h := odd_ends_of hδ hr ho (by omega) (.inl c3) (fun C hl hp _ => SevenOddThirteen.spare_of C c3 h15 hl hp) hEn hl hs hD ht hF hL (by rw [c3, SevenOddReach.stepsM_three]; exact hE)
  rw [c3] at h
  obtain ⟨v, ⟨v1, v2⟩, h⟩ := h
  exact ⟨v, ⟨by push_cast at v1; linarith, v2⟩, h⟩

/-- **Item (2): the statement of `SevenOddDrain.LooseDrain` for every fixed odd `n ≥ 9` and three colours**, a leader of any rank and no condition on the colours.  The last two hypotheses of `LooseDrain` are not needed.  The constant depends on `n`:
`312 n + 176` for `n ≥ 15`. -/
theorem drain_all (n : ℕ) (ho : Odd n) (h9 : 9 ≤ n) : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), w.1.n = n → (palette w.1.col).card = 3 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → Held r α c ρ s t₁ l →
      ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T → ∃ Y, Soon r α c Y s T := by
  by_cases h15 : 15 ≤ n
  swap
  · have : n = 9 ∨ n = 11 ∨ n = 13 := by obtain ⟨h, hn⟩ := ho; omega
    rcases this with rfl | rfl | rfl
    · exact SevenOddTwoOff.drain_nine
    · exact SevenOddEleven.drain_eleven
    · exact SevenOddThirteen.drain_thirteen
  refine ⟨312 * n + 176, fun δ hδ w hwn c3 r hr α c ρ s t₁ l hEn hH T hT => ?_⟩
  obtain ⟨t₀, h1, h2, hD, -⟩ := hH.drop
  subst hwn
  have hn : 5 ≤ w.1.n := by omega
  have a1 := SevenOddCount.steps_le hδ hEn.framed.1 hn hEn.size
  have a2 := SevenOddFinal.time_le hδ hEn.framed.1 hn hEn.size
  rw [show (312 * w.1.n + 176) * epochs δ w.1 = 108 * w.1.n * epochs δ w.1 + ((48 * w.1.n + 88) * epochs δ w.1 + (108 * w.1.n * epochs δ w.1 + (48 * w.1.n + 88) * epochs δ w.1)) by ring] at hT
  obtain ⟨m, e1, e2⟩ := epochs_add _ hT
  have l2 := epochs_le e2
  rcases SevenOddCount.drop_last hδ hr ho h9 c3 hEn hH.lead h1 hD (epochs_earlier h2 (epochs_fewer e1 a1)) with ⟨u, u1, u2, h⟩ | ⟨u, u1, u2, h3, h4⟩
  · exact ⟨_, u, h1.trans u1, u2.trans l2, h⟩
  obtain ⟨v, -, u', g1, g2, g3⟩ := odd_ends hδ hr ho h15 c3 hEn hH.lead h1 hD u1 h3 h4 (epochs_earlier u2 (epochs_fewer e2 (Nat.add_le_add a2 (Nat.add_le_add a1 a2))))
  exact ⟨_, u', (h1.trans u1).trans g1, g2, g3⟩

end run

end SevenOddFifteen

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
