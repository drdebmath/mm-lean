module

public import MobilityMatters.Survey.Separation.Async.SevenOddCount

/-!
# Seventh revision, eleven robots or more, three colours: the first final phase shows the pattern of the level of the account

Hub task 7597, after task 7593 (`SevenOddCount.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals p. 187, the last
signals p. 188).  **The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**Since task 7614 `account_sides` is for three or four colours**, with `others`, `last_rest` (three or more) and `call_goes`, `lead_goes`, `Sides.foll`, `Sides.lead` (three or four).  `dear_three`, `last_level`, `first_last` and `held_level` are for exactly three; for four colours `SevenOddFinal.first_rows` gives what `first_last` says.

**The question.**  For `n ≥ 21` a leader at a signal point can have a homecoming while the call is pending (`SevenOddCount.low_fails`), so the proof for `n = 7` (`SevenOddAfterLast.last_rows`) does not carry over.  Can a run after an `Entry` reach its
first `LastPhase` with the pattern of a level other than the one its followers stand on?

**The answer is no** (`first_last`), for every odd `n ≥ 11`, so for every odd `n ≥ 21`: three colours, a leader of any rank, every admitted run after an `Entry`.  At the first `LastPhase` after `Dropped` no call is pending, every pattern of all
followers but one is that of the level `V` of the account (`M = V - 1/2`), and its unpaid followers rest on their rows for `V`.

## Why

*What a false pattern needs* (`last_rest`).  An unpaid follower has a target at `ρ - 1/10` or higher, or rests on its row for `V`.  If one of the first kind is in the pattern, all followers of the pattern stand **above** their rows, and those of
the other two colours are too low to have such a target: they were called and are on their way.  Without the leader and the follower `i` outside the pattern there are at least two of them (`others`).  When a follower obeys a call, all followers
nearer to the middle are on their rows, and later they only sink.  So only `i` can be nearer, and the two called ones are the two followers next to the middle, one on each side.

*What the leader can do* (`Sides`).  At a call it is on the side of the called follower.  As long as this follower is above its row, the leader leaves the side only by a homecoming: a break goes outwards, and in a good view it is on the ray of this very
follower (`SevenOddAfterLast.ray_keeps`).  So there is one homecoming between the two calls, and one more before the leader is on the middle column.

*The price* (`sig_low`).  A homecoming from a signal point is lower than the level by `(sin θ) / 3 + (cos θ) / 12`, which is at least `1/12` for every `n`, column and rank.  Two of them cost `1/6`, more than the `1/10` that the account allows.

One homecoming with a pending call is possible as far as the bounds go.  Its price for the column `1` and the rank `1`, computed in floating point, not in Lean:

| `n` | 19 | 21 | 23 | 31 | 51 |
|---|---|---|---|---|---|
| price | above .1 | .0998 | .0984 | .0945 | .0902 (rank `2`: .0969) |

*The level* (`last_level`).  Three unpaid followers besides `i` (`dear_three`) cannot all be off their rows for `M`, because followers that give a last signal are in two columns.  This is the only step that needs `n ≥ 11`.

## Status

`Fix`: as in `SevenOddHeld` (odd `n ≥ 5`, two colours, each used twice, the leader and the columns).  `Run`: `0 < δ`, an admitted run, odd `n`, three colours, an `Entry` at `s`, `l` leads at `s`, a time `t₀ ≥ s` with `Dropped` for the row `ρ`.
`Look`: a robot at rest looks, and the break is not complete.

| statement | status | hypotheses |
|---|---|---|
| `one_of`, `beside` | PROVED | `Fix`; for `one_of` a follower |
| `others` | PROVED | `Fix`, three colours or more |
| `dear_three` | PROVED | `Fix`, three colours, `n ≥ 11`, a set of followers whose prices are together at most `1/10` |
| `sig_low` | PROVED | `Fix`, a signal point of a follower; any number of colours |
| `row_le` | PROVED | `Ξ ≤ ρ` |
| `Gone.off`, `Gone.move` | PROVED | `Gone`; for `move` a move |
| `call_goes` | PROVED | `Acct`, `Fix`, three or four colours, `n ≥ 9`, a call that is obeyed |
| `lead_goes` | PROVED | `Acct`, `Fix`, three or four colours, `n ≥ 9`, a *Look* of the leader on the side of a follower next to the middle that is above its row for `ρ` |
| `Sides.move` | PROVED | `Sides`, `Acct`, `Fix` before and after, a move |
| `Sides.foll`, `Sides.lead` | PROVED | `Sides`, `Acct`, `Fix`, three or four colours, `n ≥ 9`, a *Look*; `foll` concludes `LastPhase` or `Sides` |
| `last_rest` | PROVED | `Acct`, `Sides`, `Fix`, three colours or more, the leader on the middle column, a pattern of all followers but `i` |
| `last_level` | PROVED | the same, exactly three colours and `n ≥ 11` |
| `account_sides` | PROVED | `Run` with three or four colours, `n ≥ 9`; the conclusion at each `t ≥ t₀` is `Acct` and `Sides`, or the run was over or in `LastPhase` before `t` |
| `first_last` (item (1)) | PROVED | `Run`, `n ≥ 11`, `LastPhase` at `t ≥ t₀`, the run neither over nor in `LastPhase` between `t₀` and `t` |
| `held_level` | PROVED | `0 < δ`, an admitted run, odd `n ≥ 11`, three colours, an `Entry`, `Held`; the constant depends on `n` |
| item (2): how a run with a false first pattern goes on | does not arise | there is no such run |
| the end from the first `LastPhase`; `SevenOddDrain.LooseDrain` for `n ≥ 9` | OPEN, not a part of this task | |

## Limits

* Only the **first** `LastPhase` after `Dropped`.  The phase can be left again, and nothing is said about later ones.
* `i`, the paid followers and the exact height of the leader on the middle column are not fixed: the leader is between `V - 1/3` and `ρ`.
* For `n = 9` everything but `M = V - 1/2` is proved (`account_sides`, `last_rest`).
* That a run has a homecoming with a pending call is neither proved nor excluded.  No search was run: the question is decided by proof.
* Exactly three colours, but for the statements named at the top.  Import closure: 161 modules of this library with this file (limit 175).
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

namespace SevenOddLarge

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out Srv offs_mid foll_iff same_col col_at)
open SevenSpanMid (rr row_eq rr_one rr_col Mv Pat Gd)
open SevenMixed (Turn)
open SevenOddHeld (Fix Dn rad lead_see event)
open SevenOddShort (goal)
open SevenOddSink (wt wt_pos)
open SevenOddEnter (Entry Soon Held)
open SevenOddWrongCalls (LastPhase same_side nearer)
open SevenOddCount (Acct tau_le wt_step wt_all lead_col)
open SevenRowRest (Dropped)

/-! ## Columns, colours and prices -/

section team

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l : Fin n} {p : ℝ × ℝ} {V : ℝ} {k : ℕ}

/-- The columns of the followers are at distance at least `1` from the middle. -/
theorem one_of (C : Fix col x y e l) (hj : j ≠ l) : 1 ≤ |(x j).1| := by
  have hm := lead_col C
  rw [col_at C.hc (C.inn hj), ← hm]
  have hne : (e j : ℕ) ≠ (e l : ℕ) := fun h => hj (e.injective (Fin.ext h))
  rcases lt_or_gt_of_ne hne with h | h
  · have : ((e j : ℕ) : ℝ) + 1 ≤ (e l : ℕ) := by exact_mod_cast h
    rw [abs_sub_comm]; exact (by linarith : (1 : ℝ) ≤ _).trans (le_abs_self _)
  · have : ((e l : ℕ) : ℝ) + 1 ≤ (e j : ℕ) := by exact_mod_cast h
    exact (by linarith : (1 : ℝ) ≤ _).trans (le_abs_self _)

/-- **The two followers next to the middle.** -/
theorem beside (C : Fix col x y e l) : ∃ a b, a ≠ l ∧ b ≠ l ∧ a ≠ b ∧ |(x a).1| = 1 ∧ |(x b).1| = 1 := by
  have hm := lead_col C
  obtain ⟨h, hn⟩ := C.ho
  have h5 := C.hn
  have hh : half n = h := by unfold half; rw [hn]; push_cast; ring
  have hel : (e l : ℕ) = h := by rw [hh] at hm; exact_mod_cast hm
  have ha : ((e (e.symm ⟨h - 1, by omega⟩) : Fin n) : ℕ) = h - 1 := by rw [e.apply_symm_apply]
  have hb : ((e (e.symm ⟨h + 1, by omega⟩) : Fin n) : ℕ) = h + 1 := by rw [e.apply_symm_apply]
  have a1 : e.symm ⟨h - 1, by omega⟩ ≠ l := fun h' => by rw [h', hel] at ha; omega
  have b1 : e.symm ⟨h + 1, by omega⟩ ≠ l := fun h' => by rw [h', hel] at hb; omega
  refine ⟨_, _, a1, b1, fun h' => by rw [h', hb] at ha; omega, ?_, ?_⟩
  · rw [col_at C.hc (C.inn a1), ha, hh, Nat.cast_sub (by omega)]; norm_num
  · rw [col_at C.hc (C.inn b1), hb, hh]; norm_num

/-- **Besides the leader and any robot `i` there are two followers whose colours are not that of `j`**, three colours or more, each used twice. -/
theorem others (C : Fix col x y e l) (c3 : 3 ≤ (palette col).card) (i j : Fin n) : ∃ p g, p ≠ l ∧ p ≠ i ∧ g ≠ l ∧ g ≠ i ∧ p ≠ g ∧ rr col p ≠ rr col j ∧ rr col g ≠ rr col j := by
  have h1 : 1 < ((palette col).erase (col j)).card := by rw [Finset.card_erase_of_mem (mem_palette col j)]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h1
  obtain ⟨ha1, ha⟩ := Finset.mem_erase.1 ha
  obtain ⟨hb1, hb⟩ := Finset.mem_erase.1 hb
  unfold palette at ha hb
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hb
  obtain ⟨u', u1, u2⟩ := C.tw u
  obtain ⟨v', v1, v2⟩ := C.tw v
  have n1 : u ≠ v := fun h => hab (by rw [h])
  have n2 : u ≠ v' := fun h => hab (by rw [h, v2])
  have n3 : u' ≠ v := fun h => hab (by rw [← u2, h])
  have n4 : u' ≠ v' := fun h => hab (by rw [← u2, h, v2])
  have hS : ({u, u', v, v'} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [u1.symm, n1, n2]), Finset.card_insert_of_notMem (by simp [n3, n4]), Finset.card_pair v1.symm]
  have h3 := Finset.le_card_sdiff ({l, i} : Finset (Fin n)) {u, u', v, v'}
  have h4 : ({l, i} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  obtain ⟨p, hp, g, hg, hpg⟩ := Finset.one_lt_card.1 (by omega : 1 < (({u, u', v, v'} : Finset (Fin n)) \ {l, i}).card)
  have key : ∀ z ∈ ({u, u', v, v'} : Finset (Fin n)) \ {l, i}, z ≠ l ∧ z ≠ i ∧ rr col z ≠ rr col j := fun z hz => by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    refine ⟨hz.2.1, hz.2.2, fun h => ?_⟩
    have h := rr_col h
    rcases hz.1 with rfl | rfl | rfl | rfl
    · exact ha1 h
    · exact ha1 (u2 ▸ h)
    · exact hb1 h
    · exact hb1 (v2 ▸ h)
  obtain ⟨p1, p2, p3⟩ := key p hp
  obtain ⟨g1, g2, g3⟩ := key g hg
  exact ⟨p, g, p1, p2, g1, g2, hpg, p3, g3⟩

/-- **All followers but three cost more than `1/10`**, three colours, eleven robots or more; `SevenOddCount.dear` says this of all but two, from nine robots on. -/
theorem dear_three (C : Fix col x y e l) (c3 : (palette col).card = 3) (h11 : 11 ≤ n) {P : Finset (Fin n)} (hl : l ∉ P) (hp : ∑ j ∈ P, wt n (palette col).card e j ≤ 1 / 10) (a b c : Fin n) :
    ∃ j, j ≠ l ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ∉ P := by
  by_contra h
  push Not at h
  have h9 : 9 ≤ n := le_trans (by norm_num) h11
  have t0 := (tau_le h9).1
  have t1 : Real.pi / ((n : ℝ) * (3 : ℕ)) ≤ 0.0953 := by
    have hn : (11 : ℝ) ≤ n := by exact_mod_cast h11
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [Real.pi_lt_d4]
  have pos : ∀ j, j ≠ l → 0 ≤ wt n (palette col).card e j := fun j hj => (wt_pos C hj).le
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Fin n), Q = ({a, b, c} : Finset (Fin n)).erase l := ⟨_, rfl⟩
  have a1 : ∑ j ∈ Finset.univ.erase l, wt n (palette col).card e j ≤ ∑ j ∈ P ∪ Q, wt n (palette col).card e j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => pos j fun h' => ?_
    · have hj := Finset.ne_of_mem_erase hj
      by_cases h0 : j ∈ Q
      · exact Finset.mem_union_right _ h0
      rw [hQ, Finset.mem_erase] at h0
      simp only [Finset.mem_insert, Finset.mem_singleton, not_and, not_or] at h0
      obtain ⟨h1, h2, h3⟩ := h0 hj
      exact Finset.mem_union_left _ (h j hj h1 h2 h3)
    · subst h'
      rcases Finset.mem_union.1 hj with h' | h'
      · exact hl h'
      · rw [hQ] at h'; exact Finset.ne_of_mem_erase h' rfl
  have a2 := Finset.sum_union_inter (s₁ := P) (s₂ := Q) (f := fun j => wt n (palette col).card e j)
  have a3 : 0 ≤ ∑ j ∈ P ∩ Q, wt n (palette col).card e j := Finset.sum_nonneg fun j hj => pos j fun h' => hl (h' ▸ (Finset.mem_inter.1 hj).1)
  have a4 := Finset.sum_le_card_nsmul Q (fun j => wt n (palette col).card e j) (Real.pi / ((n : ℝ) * (3 : ℕ)) / 3) fun j _ => by
    simp only [c3]; exact wt_step h9
  have a5 : ((Q.card : ℕ) : ℝ) ≤ 3 := by rw [hQ]; exact_mod_cast (Finset.card_le_card (Finset.erase_subset _ _)).trans Finset.card_le_three
  rw [nsmul_eq_mul] at a4
  have a6 := wt_all C.ho h9 (lead_col C)
  rw [c3] at a1 a2 a3 a4 hp
  generalize Real.pi / ((n : ℝ) * (3 : ℕ)) = t at *
  have b1 := Real.sin_le t0.le
  have b2 := Real.one_sub_sq_div_two_le_cos (x := t / 2)
  have b3 : ((Q.card : ℕ) : ℝ) * (t / 3) ≤ 3 * (t / 3) := mul_le_mul_of_nonneg_right a5 (by linarith)
  nlinarith

/-- **A homecoming from a signal point costs at least `1/12`**, for every number of robots, every column and every rank: the leader is at the signal point `p` under `V`, and the height of a homecoming from there is `p.2 - |p.1| / 4`. -/
theorem sig_low (C : Fix col x y e l) (hi : i ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) (hp : p = sig n (palette col).card 0 V (x i).1 k) : p.2 - |p.1| / 4 ≤ V - 1 / 12 := by
  obtain ⟨h1, h2, -, -, -⟩ := C.facts hi k1 k2 hp
  unfold rad at h1
  rw [← sq_abs p.1] at h1
  have h3 := abs_nonneg p.1
  generalize |p.1| = c at *
  by_contra h
  have h4 : 0 < V - p.2 := by linarith
  have h5 : c + 4 * (V - p.2) < 1 / 3 := by linarith
  nlinarith [mul_nonneg h3 h4.le]

end team

/-! ## The sides of the leader -/

/-- `a` is **called and above its row**: its target is more than `1/10` below the row `ρ` of the entry, its place is higher than its own row for `ρ`. -/
def Cl {n m : ℕ} (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (ρ : ℝ) (a : Fin n) : Prop := (y a).2 < ρ - 1 / 10 ∧ rowOf col ρ a < (x a).2

/-- The leader **has gone outwards or down**, and a homecoming from its place would have the height `b` or less. -/
def Gone {n : ℕ} (x y : Fin n → ℝ × ℝ) (l : Fin n) (b : ℝ) : Prop := Out (x l) (y l) (fun _ : Fin n => False) x ∧ (|(x l).1| < 2 / 5 → (x l).2 - |(x l).1| / 4 ≤ b)

/-- **Where the leader is while followers are called and above their rows.**  `nr`: all followers nearer to the middle than such a follower are on their rows or lower.  `one`: if it is next to the middle, the leader is still on its side, or a
homecoming has brought all followers `1/12` below `ρ`.  `two`: if both followers next to the middle are such, the leader is off the middle column, and one more homecoming would be `1/6` below `ρ`. -/
structure Sides {n m : ℕ} (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (ρ : ℝ) : Prop where
  nr : ∀ a, a ≠ l → Cl col x y ρ a → ∀ j, j ≠ l → |(x j).1| < |(x a).1| → (x j).2 ≤ rowOf col ρ j
  one : ∀ a, a ≠ l → Cl col x y ρ a → |(x a).1| = 1 → (0 < (x l).1 * (x a).1 ∧ Gone x y l (ρ - 1 / 12)) ∨ ∀ j, j ≠ l → (x j).2 ≤ ρ - 1 / 12
  two : ∀ a b, a ≠ l → b ≠ l → Cl col x y ρ a → Cl col x y ρ b → |(x a).1| = 1 → (x b).1 = -(x a).1 → Gone x y l (ρ - 1 / 6)

section state

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q a : Fin n} {ρ V Ξ M δ b : ℝ} {k : ℕ} {P : Finset (Fin n)} {B : Fin n → Prop}

/-- The row for a lower level is lower. -/
theorem row_le (h : Ξ ≤ ρ) (j : Fin n) : rowOf col Ξ j ≤ rowOf col ρ j := by rw [row_eq, row_eq]; linarith

theorem Gone.off (G : Gone x y l b) : (x l).1 ≠ 0 := fun h => by have := G.1.side; rw [h, zero_mul] at this; exact lt_irrefl _ this

/-- **A move keeps it**, and the leader stays on its side. -/
theorem Gone.move (G : Gone x y l b) (h : Mv x y x') : Gone x' y l b ∧ 0 < (x l).1 * (x' l).1 := by
  obtain ⟨u2, u3⟩ := G
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have hw := u2.way b0 b1
  have hm := u2.move b0 b1
  have hst := (SevenOddHeld.out_step (x := x) u2 b0 b1).side
  rw [← hβ] at hw hm hst
  refine ⟨⟨hm.mono fun j hj => hj.elim, fun hx => ?_⟩, hst⟩
  obtain ⟨w1, w2, w3⟩ := hw.1 hx
  linarith [u3 w1]

theorem Sides.move (S : Sides col x y l ρ) (I : Acct col x y e l ρ V P q k B) (C : Fix col x y e l) (h : Mv x y x') (C' : Fix col x' y e l) : Sides col x' y l ρ := by
  have le : ∀ j, j ≠ l → (x' j).2 ≤ (x j).2 := fun j hj => h.le le_rfl (I.fo j hj).2.1
  have cl : ∀ {a}, a ≠ l → Cl col x' y ρ a → Cl col x y ρ a := fun {a} ha h => ⟨h.1, h.2.trans_le (le a ha)⟩
  refine ⟨fun a ha h1 j hj hlt => ?_, fun a ha h1 h3 => ?_, fun a b ha hb h1 h2 h3 h4 => ?_⟩
  · rw [C.same C' hj, C.same C' ha] at hlt
    exact (le j hj).trans (S.nr a ha (cl ha h1) j hj hlt)
  · rw [C.same C' ha] at h3 ⊢
    rcases S.one a ha (cl ha h1) h3 with ⟨s, G⟩ | h'
    · obtain ⟨g1, g2⟩ := G.move h
      have a1 : 0 < (x a).1 * (x l).1 := by linarith
      have := same_side a1 g2
      exact .inl ⟨by linarith, g1⟩
    · exact .inr fun j hj => (le j hj).trans (h' j hj)
  · rw [C.same C' ha] at h3 h4
    rw [C.same C' hb] at h4
    exact ((S.two a b ha hb (cl ha h1) (cl hb h2) h3 h4).move h).1

/-- **When a call is obeyed the leader is on its way outwards or down**, as `SevenOddAfterLast.call_out` for seven robots. -/
theorem call_goes (I : Acct col x y e l ρ V P q k B) (C : Fix col x y e l) (c3 : (palette col).card = 3 ∨ (palette col).card = 4) (h9 : 9 ≤ n) {k' : ℕ} {z : ℝ × ℝ} (h0 : (x l).1 ≠ 0) (hi : i ≠ l) (k1 : 1 ≤ k') (k2 : k' ≤ (palette col).card)
    (hs : x l = sig n (palette col).card 0 Ξ (x i).1 k') (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (z1 : z.1 = (x i).1) (z2 : row Ξ k' ≤ z.2) (z3 : z.2 ≤ (x i).2) (hz : z ≠ x i) :
    Out (x l) (y l) (fun _ : Fin n => False) x := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := C.facts hi k1 k2 hs
  have hlt : |(x l).1| < 2 / 5 := by linarith
  obtain ⟨v1, v2, v3⟩ := I.level C c3 h9 hG f3.le f2.le hlt
  rcases I.ld with ⟨rfl, H⟩ | ⟨hq, H⟩
  swap
  · exact H.2.2.2.1
  rcases H with ⟨-, h⟩ | ⟨g, hg, t, t', t0, t1, -, -, h1, h3, h4⟩ | ⟨h, -⟩ | ⟨-, -, -, h5, h6⟩
  · exact h
  · obtain ⟨g1, -, g3, -⟩ := C.ray hg t0 t1 h1
    obtain ⟨ht, hV⟩ := SevenOddWrongCalls.on_ring t0 t1 g1 f1 f2 v2
    rw [ht, onWay_one] at h1
    obtain ⟨rfl, hk⟩ := C.dec hi hg k1 k2 (rk_pos (mem_palette col g)) (rk_le _ _) hs h1
    rcases h4 ht with h4 | h4
    · rw [h4, onWay_one, ← h1] at h3
      rw [h3]; exact Out.self h0
    · exfalso
      have hr : (x i).2 ≤ row Ξ k' := by rw [hk, hV]; exact h4
      exact hz (Prod.ext z1 (le_antisymm z3 (hr.trans z2)))
  · exact absurd h h0
  · exfalso
    obtain ⟨j, j1, j2, -, j4⟩ := I.pin C c3 h9 i
    have hr := rr_one col j
    rcases hG j j1 j2 with g | g
    · linarith [(h5 j j1).1]
    · rw [row_eq] at g
      linarith [h6 j j1 j4, (I.fo j j1).2.1, I.top C]

/-- **A follower looks.** -/
theorem Sides.foll (S : Sides col x y l ρ) (I : Acct col x y e l ρ V P q k B) (C : Fix col x y e l) (c3 : (palette col).card = 3 ∨ (palette col).card = 4) (h9 : 9 ≤ n) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l)
    (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hT : Turn col x i δ (y' i)) : LastPhase col x l ∨ Sides col x y' l ρ := by
  by_cases hz : y' i = x i
  · have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, hz, hyi]
      · exact hy j hj
    rw [this]; exact .inr S
  by_cases h0 : (x l).1 = 0
  · rcases goal C hi hW hT hz with ⟨-, M, _, -, -, h, -⟩ | ⟨h, -⟩
    · exact .inl ⟨h0, i, M, h⟩
    · exact absurd h0 h
  right
  have hL : Look col x i (y' i) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  obtain ⟨Ξ, k', k1, k2, hs, hG, hN, r1, r2, z1, z2, z3⟩ := nearer C hW h0 hi hL hz
  obtain ⟨f1, f2, f3, f4, f5⟩ := C.facts hi k1 k2 hs
  obtain ⟨v1, v2, v3⟩ := I.level C c3 h9 hG f3.le f2.le (by linarith)
  have hρ : Ξ ≤ ρ := v2.trans (I.top C)
  have hO := call_goes I C c3 h9 h0 hi k1 k2 hs hG z1 z2 z3 hz
  have hlow := sig_low C hi k1 k2 hs
  have hsd : 0 < (x l).1 * (x i).1 := by rw [hs]; exact SevenSpanMid.sig_side C.ho (C.onc hi) (C.fol hi) k1 k2 Ξ
  have hyl : y' l = y l := hy l hi.symm
  have old : ∀ {a}, a ≠ i → Cl col x y' ρ a → Cl col x y ρ a := fun {a} ha h => ⟨by rw [← hy a ha]; exact h.1, h.2⟩
  have gn : ∀ {b}, Gone x y l b → Gone x y' l b := fun {b} G => ⟨by rw [hyl]; exact G.1, G.2⟩
  -- the other follower next to the middle was called before: a homecoming lies between the two calls
  have pair : ∀ b, b ≠ l → b ≠ i → Cl col x y ρ b → |(x b).1| = 1 → (x b).1 = -(x i).1 → Gone x y' l (ρ - 1 / 6) := fun b hb hbi h1 h3 h4 => by
    refine ⟨by rw [hyl]; exact hO, fun _ => ?_⟩
    rcases S.one b hb h1 h3 with ⟨s, -⟩ | h
    · rw [h4] at s; linarith
    · rcases hG b hb hbi with g | g
      · linarith [h b hb]
      · linarith [h1.2, row_le (col := col) hρ b]
  refine ⟨fun a ha h1 j hj hlt => ?_, fun a ha h1 h3 => ?_, fun a b ha hb h1 h2 h3 h4 => ?_⟩
  · by_cases hai : a = i
    · subst hai; exact (hN j hj hlt).le.trans (row_le hρ j)
    · exact S.nr a ha (old hai h1) j hj hlt
  · by_cases hai : a = i
    · subst hai; exact .inl ⟨hsd, by rw [hyl]; exact hO, fun _ => by linarith⟩
    · exact (S.one a ha (old hai h1) h3).imp_left fun ⟨s, G⟩ => ⟨s, gn G⟩
  · have hab : a ≠ b := fun h => by
      rw [← h] at h4
      have : (x a).1 = 0 := by linarith
      rw [this, abs_zero] at h3; norm_num at h3
    by_cases hai : a = i
    · subst hai
      exact pair b hb hab.symm (old hab.symm h2) (by rw [h4, abs_neg]; exact h3) h4
    by_cases hbi : b = i
    · subst hbi
      exact pair a ha hai (old hai h1) h3 (by rw [h4, neg_neg])
    · exact gn (S.two a b ha hb (old hai h1) (old hbi h2) h3 h4)

/-- **The leader looks on the side of a follower next to the middle that is above its row**: it is a homecoming, at `ρ - 1/10` or higher, or the leader goes outwards or down. -/
theorem lead_goes (I : Acct col x y e l ρ V P q k B) (C : Fix col x y e l) (c3 : (palette col).card = 3 ∨ (palette col).card = 4) (h9 : 9 ≤ n) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hT : Turn col x l δ (y' l))
    (ha : a ≠ l) (h2 : rowOf col ρ a < (x a).2) (h3 : |(x a).1| = 1) (u1 : 0 < (x l).1 * (x a).1) :
    (∃ H, (∀ j, j ≠ l → (x j).2 = H) ∧ |(x l).1| < 2 / 5 ∧ (x l).2 = H + |(x l).1| / 4 ∧ ρ - 1 / 10 ≤ H) ∨ Out (x l) (y' l) (fun _ : Fin n => False) x := by
  have h0 : (x l).1 ≠ 0 := fun h => by rw [h, zero_mul] at u1; exact lt_irrefl _ u1
  have hr := rr_one col
  have hlv := I.lv
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, H, b1, b2, b3⟩ | K | ⟨hS, hSd⟩
  · have hlt : |(x l).1| < 2 / 5 := by
      refine lt_of_le_of_ne b2 fun h => hW (SevenMixed.wait_x.2 ⟨(x l).2, fun b l' hb => ?_, fun f hf => ?_⟩)
      · obtain ⟨rfl, rfl⟩ := C.ld hb
        exact ⟨by rw [offs_mid]; exact h, rfl⟩
      · rw [b1 f ((foll_iff C.ho C.hn C.hc C.hl).1 hf), b3, h]; linarith
    obtain ⟨j, j1, j2, j3, j4⟩ := I.pin C c3 h9 l
    refine .inl ⟨H, b1, hlt, b3, ?_⟩
    rw [← b1 j j1]
    rcases I.gd j j1 j3 j4 with g | ⟨g1, g2⟩
    · exact g.trans (I.fo j j1).2.1
    · exfalso
      rw [b1 j j1, row_eq] at g2
      rcases I.hh hlt with h | h
      · linarith [h.1, hr j]
      · have := h j j1 j3 j4
        rw [g1, b1 j j1] at this
        linarith [hr j, I.top C]
  · exact .inr ((K.out h0).mono fun j hj => hj.elim)
  right
  by_cases hz : y' l = x l
  · rw [hz]; exact Out.self h0
  obtain ⟨-, Ξ, hSr⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hS
  have hg := (hSd.resolve_left hz).1 Ξ h0 hSr
  obtain ⟨g, hg', ⟨t, t0, t1, ht⟩, hN, -⟩ := hSr
  obtain ⟨-, a1, a2, a3⟩ := C.ray hg' t0 t1 ht
  have hlt : |(x l).1| < 2 / 5 := by linarith
  have hG' : ∀ j, j ≠ l → j ≠ l → Gd col x Ξ j := fun j h _ => hg j h
  obtain ⟨-, v2, -⟩ := I.level C c3 h9 hG' a1 a2 hlt
  have hρ : Ξ ≤ ρ := v2.trans (I.top C)
  have hne : (x a).2 ≠ rowOf col Ξ a := fun h => by linarith [row_le (col := col) hρ a]
  have hg1 : |(x g).1| = 1 := le_antisymm (not_lt.1 fun h => hne (hN a ha (by rw [h3]; exact h))) (one_of C hg')
  have tp : 0 < t := t0.lt_of_ne fun h => h0 (by rw [ht, ← h, onWay_zero])
  have hs : 0 < (x l).1 * (x g).1 := by
    have h4 : 0 < (signalFor col x 0 Ξ g).1 * (x g).1 := SevenSpanMid.sig_side C.ho (C.onc hg') (C.fol hg') (rk_pos (mem_palette col g)) (rk_le _ _) Ξ
    have h5 : (x l).1 = t * (signalFor col x 0 Ξ g).1 := by rw [ht]; unfold onWay; simp only; ring
    rw [h5, mul_assoc]; exact mul_pos tp h4
  have hag : a = g := by
    refine same_col C.hc (C.inn ha) (C.inn hg') ?_
    have h6 : 0 < (x a).1 * (x g).1 := same_side (by linarith) hs
    rcases abs_eq_abs.1 (h3.trans hg1.symm) with h | h
    · exact h
    · rw [h, neg_mul] at h6; exact absurd h6 (not_lt.2 (neg_nonpos.2 (mul_self_nonneg _)))
  subst hag
  exact SevenOddAfterLast.ray_keeps C h0 hW hS hT hg ha tp t1 ht hne

/-- **The leader looks.** -/
theorem Sides.lead (S : Sides col x y l ρ) (I : Acct col x y e l ρ V P q k B) (C : Fix col x y e l) (c3 : (palette col).card = 3 ∨ (palette col).card = 4) (h9 : 9 ≤ n) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l δ (y' l)) : Sides col x y' l ρ := by
  have old : ∀ {a}, a ≠ l → Cl col x y' ρ a → Cl col x y ρ a := fun {a} ha h => ⟨by rw [← hy a ha]; exact h.1, h.2⟩
  refine ⟨fun a ha h1 => S.nr a ha (old ha h1), fun a ha h1 h3 => ?_, fun a b ha hb h1 h2 h3 h4 => ?_⟩
  · rcases S.one a ha (old ha h1) h3 with ⟨s, G⟩ | h
    · rcases lead_goes I C c3 h9 hW hT ha h1.2 h3 s with ⟨H, g1, g2, g3, -⟩ | h
      · exact .inr fun j hj => by rw [g1 j hj]; linarith [G.2 g2]
      · exact .inl ⟨s, h, G.2⟩
    · exact .inr h
  · have G := S.two a b ha hb (old ha h1) (old hb h2) h3 h4
    have a0 : (x a).1 ≠ 0 := fun h => by rw [h, abs_zero] at h3; norm_num at h3
    have key : (∃ H, (∀ j, j ≠ l → (x j).2 = H) ∧ |(x l).1| < 2 / 5 ∧ (x l).2 = H + |(x l).1| / 4 ∧ ρ - 1 / 10 ≤ H) ∨ Out (x l) (y' l) (fun _ : Fin n => False) x := by
      rcases lt_or_gt_of_ne (mul_ne_zero G.off a0) with h | h
      · exact lead_goes I C c3 h9 hW hT hb h2.2 (by rw [h4, abs_neg]; exact h3) (by rw [h4]; linarith)
      · exact lead_goes I C c3 h9 hW hT ha h1.2 h3 h
    rcases key with ⟨H, -, g2, g3, g4⟩ | h
    · exfalso; linarith [G.2 g2]
    · exact ⟨h, G.2⟩

/-! ## The first final phase -/

/-- **No follower of the pattern is near the row of the entry**: if the leader is on the middle column and all followers but `i` show a pattern of last signals, then no call is pending, and every unpaid follower of the pattern rests on its row for
the level `V` of the account.  From nine robots on. -/
theorem last_rest (I : Acct col x y e l ρ V P q k B) (S : Sides col x y l ρ) (C : Fix col x y e l) (c3 : 3 ≤ (palette col).card) (h0 : (x l).1 = 0) (hP : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) :
    q = l ∧ ∀ j, j ≠ l → j ≠ i → j ∉ P → Dn col x y V j := by
  have hr := rr_one col
  have hρ := I.top C
  have ql : q = l := by
    rcases I.ld with ⟨h, -⟩ | ⟨-, -, -, ⟨p, -, hF⟩, -⟩
    · exact h
    · have := hF.1; rw [h0, mul_zero] at this; exact absurd this (lt_irrefl _)
  refine ⟨ql, fun j₀ a1 a2 a3 => (I.gd j₀ a1 (by rw [ql]; exact a1) a3).resolve_left fun near => ?_⟩
  obtain ⟨-, n2, n3⟩ := I.fo j₀ a1
  obtain ⟨m1, m2⟩ := hP.1 j₀ ⟨a1, a2⟩
  have hr₀ := hr j₀
  have up : ∀ j, j ≠ l → j ≠ i → rowOf col ρ j < (x j).2 := fun j j1 j2 => by rw [row_eq]; linarith [(hP.1 j ⟨j1, j2⟩).1]
  have called : ∀ j, j ≠ l → j ≠ i → rr col j ≠ rr col j₀ → Cl col x y ρ j ∧ |(x j).1| = 1 := fun j j1 j2 hne => by
    obtain ⟨b1, b2⟩ := hP.1 j ⟨j1, j2⟩
    obtain ⟨-, d2, d3⟩ := I.fo j j1
    have hc : Cl col x y ρ j := by
      refine ⟨?_, up j j1 j2⟩
      rcases SevenOddSeveral.rank_gap hne with h | h <;> linarith
    refine ⟨hc, ?_⟩
    by_contra h1
    have h1 : 1 < |(x j).1| := lt_of_le_of_ne (one_of C j1) (Ne.symm h1)
    obtain ⟨a, b, ha, hb, hab, xa, xb⟩ := beside C
    have hi : ∀ c, c ≠ l → |(x c).1| = 1 → c = i := fun c hc' xc => by
      by_contra hne
      exact absurd (S.nr j j1 hc c hc' (by rw [xc]; exact h1)) (not_le.2 (up c hc' hne))
    exact hab ((hi a ha xa).trans (hi b hb xb).symm)
  obtain ⟨p, g, p1, p2, g1, g2, hpg, p3, g3⟩ := others C c3 i j₀
  obtain ⟨c1, d1⟩ := called p p1 p2 p3
  obtain ⟨c2, d2⟩ := called g g1 g2 g3
  have hop : (x g).1 = -(x p).1 := (abs_eq_abs.1 (d2.trans d1.symm)).resolve_left fun h => hpg (same_col C.hc (C.inn g1) (C.inn p1) h).symm
  exact (S.two p g p1 g1 c1 c2 d1 hop).off h0

/-- **The pattern is that of the level of the account**, eleven robots or more: `M = V - 1/2`, every follower of the pattern is at `ρ - 3/2` or lower, and the leader is at most `1/3` below `V`. -/
theorem last_level (I : Acct col x y e l ρ V P q k B) (S : Sides col x y l ρ) (C : Fix col x y e l) (c3 : (palette col).card = 3) (h11 : 11 ≤ n) (h0 : (x l).1 = 0) (hP : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) :
    M = V - 1 / 2 ∧ (∀ j, j ≠ l → j ≠ i → (x j).2 ≤ ρ - 3 / 2) ∧ V - 1 / 3 ≤ (x l).2 := by
  obtain ⟨ql, all⟩ := last_rest I S C c3.ge h0 hP
  have hr := rr_one col
  have hρ := I.top C
  have hpr : ∑ j ∈ P, wt n (palette col).card e j ≤ 1 / 10 := by linarith [I.pay, I.lv]
  obtain ⟨a, ha, a1, -, -, a2⟩ := dear_three C c3 h11 I.nl hpr i i i
  obtain ⟨b, hb, b1, b3, -, b2⟩ := dear_three C c3 h11 I.nl hpr i a a
  obtain ⟨c, hc, c1, c3', c4, c2⟩ := dear_three C c3 h11 I.nl hpr i a b
  have hM : M = V - 1 / 2 := by
    by_contra hM
    have off : ∀ j, j ≠ l → j ≠ i → j ∉ P → (x j).2 ≠ M - rr col j := fun j j1 j2 j3 h => hM (by
      have := (all j j1 j2 j3).2
      rw [row_eq] at this; linarith)
    have eab := hP.2 a b ⟨ha, a1⟩ ⟨hb, b1⟩ (off a ha a1 a2) (off b hb b1 b2)
    have eac := hP.2 a c ⟨ha, a1⟩ ⟨hc, c1⟩ (off a ha a1 a2) (off c hc c1 c2)
    have col_ne : ∀ {f g}, f ≠ l → g ≠ l → f ≠ g → (x f).1 ≠ (x g).1 := fun {f g} h1 h2 h h' => h (same_col C.hc (C.inn h1) (C.inn h2) h')
    have p1 := (abs_eq_abs.1 eab).resolve_left (col_ne ha hb b3.symm)
    have p2 := (abs_eq_abs.1 eac).resolve_left (col_ne ha hc c3'.symm)
    exact col_ne hb hc c4.symm (by linarith)
  refine ⟨hM, fun j j1 j2 => by linarith [(hP.1 j ⟨j1, j2⟩).2, hr j], ?_⟩
  refine ((I.hh (by rw [h0, abs_zero]; norm_num)).resolve_right fun h => ?_).1
  obtain ⟨d1, d2⟩ := all a ha a1 a2
  have := h a ha (by rw [ql]; exact ha) a2
  rw [d1, d2, row_eq] at this
  linarith [hr a]

end state

/-! ## Every run after an `Entry` -/

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ : ℝ} {l : Fin w.1.n} {s t₀ t : ℕ}

/-- **The account together with `Sides`**, along every run after an `Entry`, for every odd `n ≥ 9` and three or four colours, as long as the run has not been over or in the final phase **before** the time `t`; so it still holds at the first time of `LastPhase`. -/
theorem account_sides (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h9 : 9 ≤ w.1.n) (c3 : (palette w.1.col).card = 3 ∨ (palette w.1.col).card = 4) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) : ∃ e : Fin w.1.n ≃ Fin w.1.n, ∀ t, t₀ ≤ t → Fix w.1.col (plc r α c t) (tgt r α c t) e l ∧ ((∃ u, t₀ ≤ u ∧ u < t ∧ (Over r α c u ∨ LastPhase w.1.col (plc r α c u) l)) ∨
      (Sides w.1.col (plc r α c t) (tgt r α c t) l ρ ∧ ∃ V P q k, Acct w.1.col (plc r α c t) (tgt r α c t) e l ρ V P q k (fun _ => False))) := by
  obtain ⟨e, H⟩ := SevenOddCount.account_nine hδ hr ho h9 c3 hEn hl hs hD
  obtain ⟨⟨n, m, col, st⟩, hw⟩ := w
  have h2 : ∃ i j, col i ≠ col j := SevenOddSink.two_of_three (c3.elim (fun h => h.ge) fun h => (by norm_num : 3 ≤ 4).trans h.ge)
  have hn : 5 ≤ n := le_trans (by norm_num) h9
  obtain ⟨hα, e', he⟩ := id hEn.framed
  have sy : ∀ t ≥ s, SevenReturns.Stay r α c e' t := SevenReturns.stay_run hr hn h2 ⟨hα, he⟩
  refine ⟨e, fun t ht => ⟨(H t ht).1, ?_⟩⟩
  induction t, ht using Nat.le_induction with
  | base =>
    right
    have C := (H t₀ le_rfl).1
    obtain ⟨D, hx⟩ := hD
    obtain ⟨hx1, hx2⟩ := hx l C.hl
    have d1 : (plc r α c t₀ l).2 = ρ := (D.lead l C.hl).1
    have df : ∀ j, j ≠ l → ρ - 1 / 10 ≤ (tgt r α c t₀ j).2 ∧ (tgt r α c t₀ j).2 ≤ (plc r α c t₀ j).2 ∧ (plc r α c t₀ j).2 ≤ ρ := fun j hj => D.foll j (C.inn hj)
    have hx1 : tgt r α c t₀ l = plc r α c t₀ l := hx1
    have hx2 : |(plc r α c t₀ l).1| < 2 / 5 := hx2
    have no : ∀ a, a ≠ l → ¬ Cl col (plc r α c t₀) (tgt r α c t₀) ρ a := fun a ha h => absurd h.1 (not_lt.2 (df a ha).1)
    refine ⟨⟨fun a ha h => absurd h (no a ha), fun a ha h => absurd h (no a ha), fun a b ha _ h => absurd h (no a ha)⟩, ρ, ∅, l, 0,
      ⟨by linarith, by simp, by simp, fun j hj => ⟨by linarith [df j hj], (df j hj).2⟩, fun j hj _ _ => .inl (df j hj).1, fun _ h => h.elim,
      by rw [hx1, d1]; exact ⟨le_rfl, le_rfl⟩, fun _ => .inl (by rw [hx1, d1]; constructor <;> linarith), fun _ => .inl (by rw [hx1]; exact hx2), .inl ⟨rfl, ?_⟩, fun c hc => absurd hc (Finset.notMem_empty c)⟩⟩
    by_cases h0 : (plc r α c t₀ l).1 = 0
    · exact .inr (.inr (.inl ⟨h0, by rw [hx1], .inr (by rw [hx1])⟩))
    · exact .inl ⟨h0, by rw [hx1]; exact Out.self h0⟩
  | succ t ht ih =>
    rcases ih with ⟨u, u1, u2, h⟩ | ⟨S, V, P, q, k, I⟩
    · exact .inl ⟨u, u1, by omega, h⟩
    have C := (H t ht).1
    have C' := (H (t + 1) (by omega)).1
    by_cases hW : ∃ h, WaitAt n (Finset.univ.image (plc r α c t)) h
    · exact .inl ⟨t, ht, by omega, .inl (.inr (.inl (I.settled C c3 hW)))⟩
    have fin : LastPhase col (plc r α c t) l → ∃ u, t₀ ≤ u ∧ u < t + 1 ∧ (Over r α c u ∨ LastPhase col (plc r α c u) l) := fun h => ⟨t, ht, by omega, .inr h⟩
    rcases event hδ hr hn h2 (sy t (hs.trans ht)) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
    · right
      rw [h1] at C' ⊢
      exact ⟨S.move I C h3 C', V, P, q, k, I.move C h3 C'⟩
    · rw [h3]
      by_cases hi : i = l
      · subst hi
        rcases I.lead_look C c3 h9 hW h1 h4 hT (B' := fun _ => False) fun _ h => h.elim with h | h
        · exact .inl (fin h)
        · exact .inr ⟨S.lead I C c3 h9 hW h4 hT, h⟩
      · rcases I.foll_look C c3 h9 hW hi h1 h4 hT (B' := fun _ => False) fun _ h => h.elim with h | h
        · exact .inl (fin h)
        · exact (S.foll I C c3 h9 hW hi h1 h4 hT).imp fin fun h' => ⟨h', h⟩

/-- **The first `LastPhase` after `Dropped` shows the pattern of the level of the account**, for every odd `n ≥ 11` and three colours, so for every odd `n ≥ 21`: whatever pattern `M` of all followers but `i` is seen, `M = V - 1/2`, the unpaid
followers of the pattern rest on their rows for `V`, and no follower of the pattern is higher than `ρ - 3/2`. -/
theorem first_last (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h11 : 11 ≤ w.1.n) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t) (hF : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hL : LastPhase w.1.col (plc r α c t) l) :
    ∃ e V P k, Fix w.1.col (plc r α c t) (tgt r α c t) e l ∧ Acct w.1.col (plc r α c t) (tgt r α c t) e l ρ V P l k (fun _ => False) ∧ (V - 1 / 3 ≤ (plc r α c t l).2 ∧ (plc r α c t l).2 ≤ ρ) ∧
      ∀ i M, Pat w.1.col (plc r α c t) (fun j => j ≠ l ∧ j ≠ i) M → M = V - 1 / 2 ∧ (∀ j, j ≠ l → j ≠ i → j ∉ P → Dn w.1.col (plc r α c t) (tgt r α c t) V j) ∧
        ∀ j, j ≠ l → j ≠ i → (plc r α c t j).2 ≤ ρ - 3 / 2 := by
  obtain ⟨e, H⟩ := account_sides hδ hr ho (le_trans (by norm_num) h11) (.inl c3) hEn hl hs hD
  obtain ⟨C, h⟩ := H t ht
  obtain ⟨S, V, P, q, k, I⟩ := h.resolve_left fun ⟨u, u1, u2, h⟩ => h.elim (hF u u1 u2).1 (hF u u1 u2).2
  obtain ⟨h0, i₀, M₀, hP₀⟩ := hL
  obtain ⟨rfl, -⟩ := last_rest I S C c3.ge h0 hP₀
  refine ⟨e, V, P, k, C, I, ⟨(last_level I S C c3 h11 h0 hP₀).2.2, I.xl.1⟩, fun i M hP => ?_⟩
  obtain ⟨g1, g2, -⟩ := last_level I S C c3 h11 h0 hP
  exact ⟨g1, (last_rest I S C c3.ge h0 hP).2, g2⟩

/-- **From `Held` to the end or to a first final phase with the right pattern**, for every fixed odd `n ≥ 11` and three colours: `SevenOddCount.held_last` together with `first_last`.  The constant depends on `n`. -/
theorem held_level (n : ℕ) (ho : Odd n) (h11 : 11 ≤ n) : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), w.1.n = n → (palette w.1.col).card = 3 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → Held r α c ρ s t₁ l → ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T →
      (∃ Y, Soon r α c Y s T) ∨ ∃ u, s ≤ u ∧ u ≤ T ∧ LastPhase w.1.col (plc r α c u) l ∧ ∃ e V P k, Fix w.1.col (plc r α c u) (tgt r α c u) e l ∧
        Acct w.1.col (plc r α c u) (tgt r α c u) e l ρ V P l k (fun _ => False) ∧ (V - 1 / 3 ≤ (plc r α c u l).2 ∧ (plc r α c u l).2 ≤ ρ) ∧
          ∀ i M, Pat w.1.col (plc r α c u) (fun j => j ≠ l ∧ j ≠ i) M → M = V - 1 / 2 ∧ (∀ j, j ≠ l → j ≠ i → j ∉ P → Dn w.1.col (plc r α c u) (tgt r α c u) V j) ∧
            ∀ j, j ≠ l → j ≠ i → (plc r α c u j).2 ≤ ρ - 3 / 2 := by
  obtain ⟨K, hK⟩ := SevenOddCount.held_last n ho (le_trans (by norm_num) h11)
  refine ⟨K, fun δ hδ w hn c3 r hr α c ρ s t₁ l hEn hH T hT => ?_⟩
  rcases hK δ hδ w hn c3 r hr α c ρ s t₁ l hEn hH T hT with h | ⟨t₀, u, ⟨h1, hD⟩, u1, u2, hF, hL⟩
  · exact .inl h
  · subst hn
    exact .inr ⟨u, h1.trans u1, u2, hL, first_last hδ hr ho h11 c3 hEn hH.lead h1 hD u1 hF hL⟩

end run

end SevenOddLarge

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
