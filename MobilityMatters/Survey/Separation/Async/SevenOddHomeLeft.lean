module

public import MobilityMatters.Survey.Separation.Async.SevenOddHomecoming
public import MobilityMatters.Survey.Separation.Async.SevenOddSolvedList

/-!
# Seventh revision, two colours, odd `n ≥ 33`: the end from `HomecomingLeft`

Hub task 7622, after task 7616 (`SevenOddHomecoming.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals p. 187, the last signals p. 188).
**The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  The states, the account and the numbers are ours.  No survey row is booked.

**Results.**  "The run ends" means `SevenOddEnter.Soon`: at some moment the start is over (`Over`) or all robots rest, near some height.

* `homeLeft_last_ends`, `homeLeft_ends`: **from the first final phase the run ends, also from `HomecomingLeft`**, for every admitted run, two colours, odd `n ≥ 33`, two followers of the colour of the leader.
* `homeLeft_mates`: **`SevenOddHomecoming.homecoming_two` without its alternative**, for `n ≥ 33`, with one constant for all `n`.
* `homeLeft_solved_three`: **two colours, each used by at least three robots, odd `n ≥ 33`: solved from every start.**
* `homeLeft_list_solved`: **every odd team that is not in the list `HomeLeftList` is solved.**  The list has the starts that are in no frame, with four colours or more, or with two colours, `n ≥ 33` and a colour that exactly two robots use (`homeLeft_list_pair`).
* `homeLeft_one`: with only one follower `h` of the colour of the leader the first final phase leaves two cases.  Alternative (B) is now closed by `SevenOddHomeOne.homeOne_left_ends`; alternative (A) stays open for `n ≥ 33`.

## The proof

`a` is the called follower of `HomecomingLeft`, `i` the other follower of the last rank, `ρ` the row.  All other followers have the first rank.

**1. The stronger state** (`homeLeft_first`, from `homecoming_account` and `homecoming_rest`).  All followers of the first rank have old targets, at `ρ - 1/10` or higher.  `a` is at `ρ - 5/6` or lower.  `i` is at `ρ - 7/20` or higher, or it is on its row or lower and does not rise.

**2. The leader is on the middle column** (`HomeLeftMid`).  Every pattern without one follower other than `i` has `i` in it together with a follower of the first rank, and their heights do not fit.  So only `i` can read a last signal, and only for the first rank; it stays between `ρ - 7/20` and the level.
The leader can only break.  Each *Look* takes it to `6` below the lowest follower, or down by `d` or more, or sideways (`homeLeft_break`), and the lowest follower does not change after one epoch.  So the leader leaves the column within `N + 3` epochs, `N > 43 / (5 d)` (`HomeLeftRun.mid`).

**3. The account starts afresh** (`homeLeft_start`) when the leader has left the column: the level is `min V (ρ - 1/12)`, and `a` and `i` are paid.  The two prices are at most `1/24` each (`homeLeft_price`).  The companion `HomeLeftAux` takes the place of `Sides`: since `a` stays `1/2` below `ρ`, no further homecoming is possible.

**4. If `i` still rises** (`HomeLeftRise`), the account holds with the target of `i` put at its place.  Within one epoch `i` arrives, or it is above a level at which the account holds with `i` put on this level.  This is `SevenOddLevel.LevDead`: no follower gets a new target any more (`homeLeft_dead`), and all robots rest within two epochs.

**5. The next final phase.**  The count of `SevenOddReach` leads to it.  There no called follower is above its row, all unpaid followers of the pattern rest on their rows (`homeLeft_rest`), and `eleven_ends_of` ends the run.

## Status

`Run`: `0 < δ`, an admitted run, `n` odd, `palette` of size `2`, an `Entry` at `s`.  `First`: `l` leads at `s`, `Dropped` at `t₀ ≥ s`, the first `LastPhase` after `t₀` at `t`, not over before `t`.  `Ranks`: whatever follower is left out, two others have different ranks.  `Account`: `StopAcc` with `ElevenStrict` and `Md`.
`Team`: `HomeLeftTeam`.  The column "about" says whether a theorem is about prices, about one state or event, or about runs.  Everything is a proof for all `n` in the range; nothing is a finite computation.  The estimate of the prices is a Taylor bound.

| statement | status | about | hypotheses |
|---|---|---|---|
| `homeLeft_price` | PROVED | a price | `Fix`, two colours, `n ≥ 33` |
| `homeLeft_first` | PROVED | a state | `Ranks`, `Account` without `Md`, `Sides`, `Fix`, two colours, the leader on the middle column and at most `43/5` deep, a pattern without `i`, an unpaid follower of it with an old target |
| `HomeLeftMid.look`, `HomeLeftMid.move` | PROVED | one event | `HomeLeftMid`, `Team`, `Fix`; for a *Look* `n ≥ 7`, two colours, no complete break; for a move the leader stays on the middle column |
| `homeLeft_break` | PROVED | one event | `Fix`, two colours, the leader on the middle column, an unsound view, no complete break, `0 < d`, the height of the lowest follower |
| `HomeLeftMid.leave` | PROVED | one event | `HomeLeftMid`, `Team`, `Fix` before and after, two colours, `n ≥ 33`, a move with `(x' l).1 ≠ 0`; the conclusion is `HomeLeftAcc` or `HomeLeftRise` |
| `homeLeft_start` | PROVED | a state | `Team`, `Fix`, two colours, `n ≥ 33`, the leader off the middle column (`(x l).1 ≠ 0`), the level `v` and the state bounds named in the statement (`Out`, `StopBk`, depth `43/5`, `rest`, `near`, `ca`, `ci`, `ci'`) |
| `HomeLeftAcc.step` | PROVED | one event | `HomeLeftAcc`, `Fix`, two colours, no complete break, no `LastPhase` |
| `HomeLeftRise.step` | PROVED | one event | `HomeLeftRise`, `Team`, `Fix`, two colours, no complete break; **alternatives in the conclusion**: `LevDead`, `HomeLeftAcc` |
| `homeLeft_dead` | PROVED | one event | `LevDead`, `Team`, `Fix`, two colours, `n ≥ 11`, no complete break, `0 < d` |
| `homeLeft_rest` | PROVED | a state | `StopAcc`, `HomeLeftAux`, two ranks among the followers without `i`, `Fix`, the leader on the middle column, a pattern without `i` |
| `HomeLeftRun.ends` | PROVED | runs | `HomeLeftRun` (a list of facts of a run that does not end; `homeLeft_last_ends` proves them from `Run`), `43/5 < N * d`, `b ≤ s`, `HomeLeftMid`, `(1 + (N + (1 + 1))) + (1 + (SevenOddReach.steps n d + K))` epochs |
| `homeLeft_fin` | PROVED | runs | `Run`, `n ≥ 11`, `t ≥ s`, `Fix`, `Account`, the leader on the middle column (`0`), a pattern without `i`, `q = l`, the unpaid followers rest on their rows, `7 + (2 + SevenOddEqual.time w.1.n (δ / α))` epochs |
| `homeLeft_last_ends` | PROVED | runs | `Run`, `n ≥ 33`, `First`, `Ranks`, `homeLeftTime` epochs |
| `homeLeft_ends` | PROVED | runs | `Run`, `n ≥ 33`, `First`, `ElevenMates`, `HomecomingLeft` at `t` (not used in the proof: the case is covered by `homeLeft_last_ends`), `homeLeftTime` epochs |
| `homeLeft_mates` | PROVED | runs | `Run`, `n ≥ 33`, `Held`, `ElevenMates`, `612 * epochs` epochs |
| `homeLeft_solved_three` | PROVED | runs | `n ≥ 33` odd, two colours, each used by at least three robots |
| `homeLeft_list_solved` | PROVED | runs | `n` odd, a team of `n` robots not in `HomeLeftList`; the constant depends on `n` |
| `homeLeft_one` | PROVED | runs | `Run`, `n ≥ 11`, `First`, only `h` has the colour of the leader, `9 + SevenOddEqual.time` epochs; **alternatives in the conclusion**: a pattern of all followers but `h`, or `HomecomingLeft` with `h` called and a leader of the last rank |
| the end for one follower of the colour of the leader, `n ≥ 33` | OPEN | | alternative (B) of `homeLeft_one` is now closed by `SevenOddHomeOne.homeOne_left_ends`; alternative (A) stays OPEN |
| the teams of `HomeLeftList` | OPEN | | |
| whether an admitted run reaches `HomecomingLeft` | OPEN | | by hand only, see `SevenOddHomecoming.lean`; the theorems do not need it |

**Adapted, not reused.**  `homeLeft_set`, `homeLeft_ld` and `homeLeft_swap` follow `lev_set`, `lev_ld` and `lev_swap` of `SevenOddLevel.lean`, which need `i` at `ρ - 1/10` or higher.  `homeLeft_dead` and `HomeLeftRun` follow `LevDead.step` and `LevRun`, which are for a team in which only `i` has the colour of the leader.
`HomeLeftAux.move`, `.foll` and `.lead` follow `homecoming_move`, `homecoming_foll` and `homecoming_lead`; the first part of `homeLeft_break` follows `SevenOddMate.breaks_low`.

**No search was run for this file.**  Import closure: 186 modules of this library with this file (limit 195).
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

open scoped Classical

noncomputable section

namespace SevenOddHomeLeft

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out offs_mid foll_iff same_col)
open SevenSpanMid (rr row_eq rr_one Mv Pat Gd)
open SevenMixed (Turn Snd)
open SevenOddHeld (Fix Dn Brk Sd lead_see event)
open SevenOddShort (goal)
open SevenOddSink (wt)
open SevenOddAfterLast (Md)
open SevenOddEnter (Entry Soon Held NearRow)
open SevenRowRest (Dropped)
open SevenOddWrongCalls (LastPhase Free Pend same_side nearer)
open SevenOddLarge (Cl Sides row_le sig_low one_of beside)
open SevenOddLeftLast (Ev look_of persist)
open SevenOddLevel
open SevenOddStopped
open SevenOddTwoEleven
open SevenOddElevenOne
open SevenOddHomecoming
open SevenOddPerSize
open SevenOddSolvedList (solvedList_mono solvedList_solved SolvedListLeft)

section state

variable {n m : ℕ} {x y x' y' x₂ y₂ w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q a g : Fin n} {ρ v V V' Ξ M δ d : ℝ} {k : ℕ} {P : Finset (Fin n)}

/-- **The team of `HomecomingLeft`**: `a` and `i` are exactly the followers of the last rank. -/
structure HomeLeftTeam (col : Fin n → Fin m) (l i a : Fin n) : Prop where
  il : i ≠ l
  al : a ≠ l
  ai : a ≠ i
  ri : rr col i = 2
  ra : rr col a = 2
  oth : ∀ j, j ≠ l → j ≠ i → j ≠ a → rr col j = 1

/-- **The state while the leader is on the middle column** after `HomecomingLeft`. -/
structure HomeLeftMid (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l i a : Fin n) (ρ v : ℝ) : Prop where
  hv : ρ - 1 / 10 ≤ v ∧ v ≤ ρ - 1 / 12
  mid : (x l).1 = 0
  xl : (x l).2 ≤ ρ ∧ (y l).2 ≤ ρ
  deep : ρ - 43 / 5 ≤ (x l).2 ∧ ρ - 43 / 5 ≤ (y l).2
  side : (y l).1 ≠ 0 → (y l).2 ≤ (x l).2
  bk : |(y l).1| < 2 / 5 ∨ ((y l).2 = (x l).2 ∧ ∃ j, j ≠ l ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 < (x l).2 - 1 / 10) ∨ (|(y l).1| = 2 / 5 ∧ (y l).2 = (x l).2 ∧ (x l).2 ≤ ρ - 6)
  rest : ∀ j, j ≠ l → j ≠ i → j ≠ a → ρ - 1 / 10 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ v
  near : |(x a).1| = 1
  ca : (x a).2 ≤ ρ - 5 / 6 ∧ (y a).2 ≤ (x a).2 ∧ v - 5 / 2 < (y a).2
  ci : (ρ - 7 / 20 ≤ (x i).2 ∧ (x i).2 ≤ v ∧ ρ - 7 / 20 ≤ (y i).2 ∧ (y i).2 ≤ v) ∨
    ((y i).2 ≤ (x i).2 ∧ (x i).2 ≤ ρ - 5 / 2 ∧ v - 5 / 2 ≤ (y i).2 ∧ ((y i).2 = v - 5 / 2 → (x i).2 = v - 5 / 2))

/-- **Two followers of the first rank on different distances from the middle column**: `n ≥ 7`. -/
theorem homeLeft_two (_T : HomeLeftTeam col l i a) (C : Fix col x y e l) (h7 : 7 ≤ n) (h1 : |(x a).1| = 1) (g : Fin n) :
    ∃ p p', (p ≠ l ∧ p ≠ i ∧ p ≠ a) ∧ (p' ≠ l ∧ p' ≠ i ∧ p' ≠ a) ∧ |(x p).1| ≠ |(x p').1| ∧ p ≠ g := by
  have pick : ∀ d : ℕ, 2 ≤ d → 2 * d + 1 ≤ n → ∃ j, (j ≠ l ∧ j ≠ i ∧ j ≠ a) ∧ |(x j).1| = d := fun d d1 d2 => by
    obtain ⟨b, c, b1, c1, bc, b2, c2⟩ := SevenOddFinal.at_col C (by omega : 1 ≤ d) d2
    have hd : (2 : ℝ) ≤ d := by exact_mod_cast d1
    have na : ∀ j, |(x j).1| = d → j ≠ a := fun j hj h => by rw [h, h1] at hj; linarith
    by_cases h : b = i
    · exact ⟨c, ⟨c1, fun h' => bc (h.trans h'.symm), na c c2⟩, c2⟩
    · exact ⟨b, ⟨b1, h, na b b2⟩, b2⟩
  obtain ⟨p, p1, p2⟩ := pick 2 le_rfl (by omega)
  obtain ⟨p', q1, q2⟩ := pick 3 (by norm_num) (by omega)
  have hne : |(x p).1| ≠ |(x p').1| := by rw [p2, q2]; norm_num
  by_cases h : p = g
  · exact ⟨p', p, q1, p1, hne.symm, fun h' => hne (by rw [h, h'])⟩
  · exact ⟨p, p', p1, q1, hne, h⟩

theorem HomeLeftTeam.one (T : HomeLeftTeam col l i a) (h : j ≠ l ∧ j ≠ i ∧ j ≠ a) : (rr col j : ℝ) = 1 := by rw [T.oth j h.1 h.2.1 h.2.2]; norm_num
theorem HomeLeftTeam.i2 (T : HomeLeftTeam col l i a) : (rr col i : ℝ) = 2 := by rw [T.ri]; norm_num
theorem HomeLeftTeam.a2 (T : HomeLeftTeam col l i a) : (rr col a : ℝ) = 2 := by rw [T.ra]; norm_num

namespace HomeLeftMid

variable (S : HomeLeftMid col x y l i a ρ v) (T : HomeLeftTeam col l i a) (C : Fix col x y e l)
include S T C

omit C in
/-- No pattern has `i` and a follower of the first rank. -/
theorem nopat {F : Fin n → Prop} {p : Fin n} (hi : F i) (hp : F p) (h : p ≠ l ∧ p ≠ i ∧ p ≠ a) : ¬ Pat col x F M := fun hP => by
  obtain ⟨a1, a2⟩ := hP.1 i hi
  obtain ⟨a3, a4⟩ := hP.1 p hp
  rw [T.i2] at a1 a2
  rw [T.one h] at a3 a4
  obtain ⟨r1, r2, r3⟩ := S.rest p h.1 h.2.1 h.2.2
  have := S.hv
  rcases S.ci with ⟨c1, c2, -⟩ | ⟨-, c2, -⟩ <;> linarith

/-- **The other followers do not get a new target.** -/
theorem foll (h7 : 7 ≤ n) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hg : g ≠ l) (hgi : g ≠ i) (hT : Turn col x g d (y' g)) : y' g = x g := by
  by_contra hz
  obtain ⟨p, -, hp, -, -, pg⟩ := homeLeft_two T C h7 S.near g
  rcases goal C hg hW hT hz with ⟨-, M, _, -, -, h, -⟩ | ⟨h, -⟩
  · exact S.nopat T (F := fun j => j ≠ l ∧ j ≠ g) ⟨T.il, hgi.symm⟩ ⟨hp.1, pg⟩ hp h
  · exact h S.mid

/-- **`i` looks**: it stays, or it goes to a place in the band. -/
theorem look_i (h7 : 7 ≤ n) (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hT : Turn col x i d (y' i)) :
    y' i = x i ∨ (ρ - 7 / 20 ≤ (x i).2 ∧ ρ - 7 / 20 ≤ (y' i).2 ∧ (y' i).2 ≤ v) := by
  refine (SevenSpanMid.last_look C.ho C.hn C.hc C.hl S.mid T.il hW (look_of hT)).imp_right fun ⟨M, k, L⟩ => ?_
  obtain ⟨p, p', hp, hp', hne, -⟩ := homeLeft_two T C h7 S.near l
  obtain ⟨p1, p2⟩ := L.pat.1 p ⟨hp.1, hp.2.1⟩
  obtain ⟨q1, q2⟩ := L.pat.1 p' ⟨hp'.1, hp'.2.1⟩
  have eq := L.pat.2 p p' ⟨hp.1, hp.2.1⟩ ⟨hp'.1, hp'.2.1⟩
  rw [T.one hp] at p1 p2 eq
  rw [T.one hp'] at q1 q2 eq
  obtain ⟨r1, r2, r3⟩ := S.rest p hp.1 hp.2.1 hp.2.2
  obtain ⟨s1, s2, s3⟩ := S.rest p' hp'.1 hp'.2.1 hp'.2.2
  have hv := S.hv
  obtain ⟨o1, o2⟩ := L.own
  obtain ⟨n1, n2⟩ := L.new
  have hM : ρ - 1 / 10 ≤ M - 1 ∧ M - 1 ≤ v := by
    refine ⟨by linarith, ?_⟩
    by_contra hc
    exact hne (eq (fun h => by linarith) (fun h => by linarith))
  have hk : k = 1 := by
    have h1 := L.k1
    have h2 := L.k2
    rw [c2] at h2
    have : k = 1 ∨ k = 2 := by omega
    refine this.resolve_right fun h => ?_
    rw [h] at o1 o2; push_cast at o1 o2
    rcases S.ci with ⟨c1, -⟩ | ⟨-, c1, -⟩ <;> linarith
  rw [hk] at o1 o2 n1 n2; push_cast at o1 o2 n1 n2
  refine ⟨?_, by linarith, by linarith⟩
  rcases S.ci with ⟨c1, -⟩ | ⟨-, c1, -⟩ <;> linarith

/-- **The leader looks**: it breaks. -/
theorem look_l (h7 : 7 ≤ n) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hT : Turn col x l d (y' l)) : Brk col x l (y' l) ∧ ¬ Snd col x l := by
  obtain ⟨p, p', hp, hp', hne, -⟩ := homeLeft_two T C h7 S.near l
  have nS : ¬ Snd col x l := fun hS => by
    rcases SevenOdd.seen_mid C.ho C.hn C.hc C.hl S.mid hS with ⟨M, h⟩ | h
    · exact S.nopat T (F := fun j => j ≠ l) T.il hp.1 hp h
    · have h1 := h a T.al
      have h2 := h p hp.1
      unfold Gd at h1 h2
      rw [row_eq, T.a2] at h1
      rw [row_eq, T.one hp] at h2
      obtain ⟨r1, r2, r3⟩ := S.rest p hp.1 hp.2.1 hp.2.2
      have hv := S.hv
      have hl := S.xl
      have ha := S.ca
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h, -⟩ | K | ⟨hS, -⟩
  · exact absurd S.mid h
  · exact ⟨K, nS⟩
  · exact absurd hS nS

/-- **One *Look* keeps the state.** -/
theorem look (h7 : 7 ≤ n) (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyg : y g = x g) (hy : ∀ j, j ≠ g → y' j = y j) (hT : Turn col x g d (y' g)) :
    HomeLeftMid col x y' l i a ρ v ∧ ∀ j, j ≠ l → j ≠ i → y' j = y j := by
  have same : y' g = x g → HomeLeftMid col x y' l i a ρ v ∧ ∀ j, j ≠ l → j ≠ i → y' j = y j := fun h => by
    have : y' = y := funext fun j => by
      by_cases hj : j = g
      · rw [hj, h, hyg]
      · exact hy j hj
    rw [this]; exact ⟨S, fun _ _ _ => rfl⟩
  have hv := S.hv
  by_cases hgl : g = l
  · subst hgl
    obtain ⟨K, -⟩ := S.look_l T C h7 hW hT
    have hxl := S.deep.1
    refine ⟨⟨S.hv, S.mid, ⟨S.xl.1, K.le.trans S.xl.1⟩, ⟨hxl, ?_⟩, fun _ => K.le, ?_, fun j j1 j2 j3 => by rw [hy j j1]; exact S.rest j j1 j2 j3, S.near, by rw [hy a T.al]; exact S.ca, by rw [hy i T.il]; exact S.ci⟩, fun j h _ => hy j h⟩
    · have := K.ge (ρ - 13 / 5) (fun j hj => by
        by_cases hji : j = i
        · rw [hji]; rcases S.ci with h | h <;> linarith [h.1, h.2.1, h.2.2.1]
        by_cases hja : j = a
        · rw [hja]; have := S.ca; linarith
        · have := S.rest j hj hji hja; linarith) (by rw [c2]; push_cast; linarith)
      rw [c2] at this; push_cast at this; linarith
    · rcases K.bk (.inl (by rw [S.mid, abs_zero]; norm_num)) with h | ⟨h, j, j1, j2⟩ | ⟨h1, h2, h3⟩
      · exact .inl h
      · refine .inr (.inl ⟨h, ?_⟩)
        by_cases hx : (x a).2 < (x g).2 - 1 / 10
        · exact ⟨a, T.al, by rw [hy a T.al]; exact S.ca.2.1, hx⟩
        · refine ⟨j, j1, ?_, j2⟩
          rw [hy j j1]
          have ha := S.ca
          by_cases hji : j = i
          · subst hji
            rcases S.ci with h | h
            · linarith [h.1]
            · exact h.1
          · by_cases hja : j = a
            · exact absurd (hja ▸ j2) hx
            · exact (S.rest j j1 hji hja).2.1
      · have := h3 a T.al
        rw [c2] at this; push_cast at this
        exact .inr (.inr ⟨h1, h2, by linarith [S.ca]⟩)
  by_cases hgi : g = i
  · subst hgi
    rcases S.look_i T C h7 c2 hW hT with h | ⟨h1, h2, h3⟩
    · exact same h
    refine ⟨⟨S.hv, S.mid, by rw [hy l T.il.symm]; exact S.xl, by rw [hy l T.il.symm]; exact S.deep, by rw [hy l T.il.symm]; exact S.side, ?_, fun j j1 j2 j3 => by rw [hy j j2]; exact S.rest j j1 j2 j3, S.near, by rw [hy a T.ai]; exact S.ca, .inl ⟨h1, ?_, h2, h3⟩⟩, fun j _ h => hy j h⟩
    · rw [hy l T.il.symm]
      refine S.bk.imp_right (Or.imp_left fun ⟨h, j, j1, j2, j3⟩ => ⟨h, ?_⟩)
      have := S.xl
      have ha := S.ca
      by_cases hj : j = g
      · subst hj; exact ⟨a, T.al, by rw [hy a T.ai]; exact ha.2.1, by linarith⟩
      · exact ⟨j, j1, by rw [hy j hj]; exact j2, j3⟩
    · rcases S.ci with h | h
      · exact h.2.1
      · linarith [h.2.1]
  · exact same (S.foll T C h7 hW hgl hgi hT)

/-- **A move keeps the state as long as the leader stays on the middle column.** -/
theorem move (h : Mv x y x') (C' : Fix col x' y e l) (h0 : (x' l).1 = 0) : HomeLeftMid col x' y l i a ρ v := by
  have hv := S.hv
  have le : ∀ j, (y j).2 ≤ (x j).2 → (y j).2 ≤ (x' j).2 ∧ (x' j).2 ≤ (x j).2 := fun j hj => ⟨h.ge hj le_rfl, h.le le_rfl hj⟩
  refine ⟨S.hv, h0, ⟨h.le S.xl.1 S.xl.2, S.xl.2⟩, ⟨h.ge S.deep.1 S.deep.2, S.deep.2⟩, fun h' => (le l (S.side h')).1, ?_, fun j j1 j2 j3 => ?_, by rw [C.same C' T.al]; exact S.near, ?_, ?_⟩
  · refine S.bk.imp_right (Or.imp (fun ⟨h1, j, j1, j2, j3⟩ => ?_) fun ⟨h1, h2, h3⟩ => ⟨h1, le_antisymm (le l h2.le).1 ((le l h2.le).2.trans h2.ge), (le l h2.le).2.trans h3⟩)
    have e1 : (x' l).2 = (x l).2 := le_antisymm (le l h1.le).2 (h1.ge.trans (le l h1.le).1)
    exact ⟨by rw [e1]; exact h1, j, j1, (le j j2).1, by rw [e1]; exact (le j j2).2.trans_lt j3⟩
  · obtain ⟨r1, r2, r3⟩ := S.rest j j1 j2 j3
    exact ⟨r1, (le j r2).1, (le j r2).2.trans r3⟩
  · obtain ⟨r1, r2, r3⟩ := S.ca
    exact ⟨(le a r2).2.trans r1, (le a r2).1, r3⟩
  · rcases S.ci with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
    · exact .inl ⟨h.ge c1 c3, h.le c2 c4, c3, c4⟩
    · obtain ⟨d1, d2⟩ := le i c1
      exact .inr ⟨d1, d2.trans c2, c3, fun h' => le_antisymm (d2.trans (c4 h').le) (h'.ge.trans d1)⟩

end HomeLeftMid

end state

section account

variable {n m : ℕ} {x y x' y' x₂ y₂ w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q a g b : Fin n} {ρ v V V' Ξ M δ d : ℝ} {k : ℕ} {P : Finset (Fin n)}

/-- **Where the followers are after the leader has left the middle column.**  `low`: the follower `a` stays `1/2` below `ρ`, so no homecoming is possible any more.  `nr`: all followers nearer to the middle than a called one that is above its row are
on their rows or lower.  `out`: if a called follower next to the middle column is above its row, the leader is off the middle column and goes outwards or down, and it is on the side of this follower, or the follower is `1/2` below `ρ`. -/
structure HomeLeftAux (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l a : Fin n) (ρ : ℝ) : Prop where
  al : a ≠ l
  low : (x a).2 ≤ ρ - 1 / 2
  nr : ∀ b, b ≠ l → (y b).2 ≤ ρ - 1 / 2 → rowOf col ρ b < (x b).2 → ∀ j, j ≠ l → |(x j).1| < |(x b).1| → (x j).2 ≤ rowOf col ρ j
  out : ∀ b, b ≠ l → |(x b).1| = 1 → (y b).2 ≤ ρ - 1 / 2 → rowOf col ρ b < (x b).2 → Out (x l) (y l) (fun _ : Fin n => False) x ∧ (0 < (x l).1 * (x b).1 ∨ (x b).2 ≤ ρ - 1 / 2)

/-- **The account after the leader has left the middle column**: `StopAcc` with its companions, and the depth of the leader. -/
def HomeLeftAcc (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l a : Fin n) (ρ : ℝ) : Prop :=
  (∃ V P q k, StopAcc col x y e l ρ V P q k ∧ ElevenStrict col x y l V q ∧ Md x y l ρ V P) ∧ HomeLeftAux col x y l a ρ ∧ ρ - 43 / 5 ≤ (x l).2 ∧ ρ - 43 / 5 ≤ (y l).2

/-- **One price is less than `1/24`** for two colours and `n ≥ 33`.  This is a Taylor estimate, for every such `n`. -/
theorem homeLeft_price (C : Fix col x y e l) (c2 : (palette col).card = 2) (h33 : 33 ≤ n) (hj : j ≠ l) : wt n (palette col).card e j ≤ 1 / 24 := by
  have hnr : (33 : ℝ) ≤ n := by exact_mod_cast h33
  rw [SevenOddSink.wt_eq C hj, c2]
  unfold SevenOddTwo.cost
  obtain ⟨t, ht⟩ : ∃ t, t = Real.pi / ((n : ℝ) * (2 : ℕ)) := ⟨_, rfl⟩
  have hpi : (n : ℝ) * t = Real.pi / 2 := by rw [ht]; push_cast; field_simp
  have t0 : 0 < t := by rw [ht]; have := Real.pi_pos; positivity
  have t1 : t ≤ 0.1 := by nlinarith [Real.pi_lt_d4]
  rw [← ht]
  linarith [SevenOddCount.sin_step_le (a := ang n 2 0 (x j).1 2) t0.le (by linarith)]

/-- **The account starts afresh** when the leader leaves the middle column: level `v`, and `a` and `i` are paid. -/
theorem homeLeft_start (T : HomeLeftTeam col l i a) (C : Fix col x w e l) (c2 : (palette col).card = 2) (h33 : 33 ≤ n) (hv : ρ - 1 / 10 ≤ v ∧ v ≤ ρ - 1 / 12) (h0 : (x l).1 ≠ 0)
    (hO : Out (x l) (w l) (fun _ : Fin n => False) x) (xl : (x l).2 ≤ ρ ∧ (w l).2 ≤ ρ) (hb : StopBk x w l ρ) (deep : ρ - 43 / 5 ≤ (x l).2 ∧ ρ - 43 / 5 ≤ (w l).2)
    (rest : ∀ j, j ≠ l → j ≠ i → j ≠ a → ρ - 1 / 10 ≤ (w j).2 ∧ (w j).2 ≤ (x j).2 ∧ (x j).2 ≤ v) (near : |(x a).1| = 1) (ca : (x a).2 ≤ ρ - 5 / 6 ∧ (w a).2 ≤ (x a).2 ∧ v - 5 / 2 < (w a).2)
    (ci : (w i).2 ≤ (x i).2 ∧ (x i).2 ≤ v ∧ v - 5 / 2 ≤ (w i).2 ∧ ((w i).2 = v - 5 / 2 → (x i).2 = v - 5 / 2)) (ci' : ρ - 7 / 20 ≤ (w i).2 ∨ (x i).2 ≤ ρ - 5 / 2) : HomeLeftAcc col x w e l a ρ := by
  have cases : ∀ {F : Fin n → Prop}, F i → F a → (∀ j, j ≠ l → j ≠ i → j ≠ a → F j) → ∀ j, j ≠ l → F j := fun {F} h1 h2 h3 j hj => by
    by_cases hi : j = i
    · rw [hi]; exact h1
    by_cases ha : j = a
    · rw [ha]; exact h2
    · exact h3 j hj hi ha
  have mem : ∀ {j}, j ∉ ({a, i} : Finset (Fin n)) → j ≠ i ∧ j ≠ a := fun h => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact ⟨h.2, h.1⟩
  refine ⟨⟨v, {a, i}, l, 0, ⟨hv.1, ?_, ?_, fun h => by omega, fun h => by omega, ?_, fun j j1 _ j3 => ?_, xl, fun _ => .inr fun j j1 _ j3 => ?_, hb, .inl ⟨rfl, .inl ⟨h0, hO⟩⟩⟩, ?_, fun h => absurd h h0⟩, ⟨T.al, by linarith [ca.1], ?_, ?_⟩, deep⟩
  · rw [Finset.sum_pair T.ai]
    linarith [homeLeft_price C c2 h33 T.al, homeLeft_price C c2 h33 T.il]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨T.al.symm, T.il.symm⟩
  · exact cases ⟨ci.2.2.1, ci.1, ci.2.1⟩ ⟨ca.2.2.le, ca.2.1, by linarith [ca.1]⟩ fun j j1 j2 j3 => by obtain ⟨r1, r2, r3⟩ := rest j j1 j2 j3; exact ⟨by linarith, r2, r3⟩
  · exact .inl (rest j j1 (mem j3).1 (mem j3).2).1
  · exact (rest j j1 (mem j3).1 (mem j3).2).1
  · refine fun j j1 _ => cases (F := fun j => v - 5 / 2 < (w j).2 ∨ Dn col x w v j) ?_ (.inl ca.2.2) (fun j j1 j2 j3 => .inl (by linarith [(rest j j1 j2 j3).1])) j j1
    rcases ci.2.2.1.lt_or_eq with h | h
    · exact .inl h
    · have := ci.2.2.2 h.symm
      exact .inr ⟨Prod.ext (C.yx T.il) (by rw [this, h]), by rw [row_eq, T.i2, this]; ring⟩
  · refine cases (F := fun b => (w b).2 ≤ ρ - 1 / 2 → rowOf col ρ b < (x b).2 → ∀ j, j ≠ l → |(x j).1| < |(x b).1| → (x j).2 ≤ rowOf col ρ j) (fun h1 h2 => ?_) (fun _ _ j j1 j2 => ?_) fun j j1 j2 j3 h => ?_
    · rw [row_eq, T.i2] at h2; rcases ci' with h | h <;> linarith
    · rw [near] at j2; exact absurd (one_of C j1) (not_le.2 j2)
    · linarith [(rest j j1 j2 j3).1]
  · refine cases (F := fun b => |(x b).1| = 1 → (w b).2 ≤ ρ - 1 / 2 → rowOf col ρ b < (x b).2 → Out (x l) (w l) (fun _ : Fin n => False) x ∧ (0 < (x l).1 * (x b).1 ∨ (x b).2 ≤ ρ - 1 / 2)) (fun _ h1 h2 => ?_) (fun _ _ _ => ⟨hO, .inr (by linarith [ca.1])⟩) fun j j1 j2 j3 _ h => ?_
    · rw [row_eq, T.i2] at h2; rcases ci' with h | h <;> linarith
    · linarith [(rest j j1 j2 j3).1]

/-- **The state while `i` still rises**: the account holds with the target of `i` put at its place. -/
structure HomeLeftRise (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l i a : Fin n) (ρ : ℝ) : Prop where
  lo : ρ - 7 / 20 ≤ (x i).2
  up : (x i).2 < (y i).2
  hi : (y i).2 ≤ ρ
  acc : HomeLeftAcc col x (Function.update y i (x i)) e l a ρ

/-- **The leader leaves the middle column**: the account holds, or it holds with the target of `i` put at its place. -/
theorem HomeLeftMid.leave (S : HomeLeftMid col x y l i a ρ v) (T : HomeLeftTeam col l i a) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h33 : 33 ≤ n) (h : Mv x y x') (C' : Fix col x' y e l) (h0 : (x' l).1 ≠ 0) :
    HomeLeftAcc col x' y e l a ρ ∨ HomeLeftRise col x' y e l i a ρ := by
  have hv := S.hv
  have le : ∀ j, (y j).2 ≤ (x j).2 → (y j).2 ≤ (x' j).2 ∧ (x' j).2 ≤ (x j).2 := fun j hj => ⟨h.ge hj le_rfl, h.le le_rfl hj⟩
  obtain ⟨β, b0, b1', hβ⟩ := h l
  have ex : (x' l).1 = β * (y l).1 := by rw [hβ]; unfold partWay; simp only; rw [S.mid]; ring
  have hy0 : (y l).1 ≠ 0 := fun hy => h0 (by rw [ex, hy, mul_zero])
  have ey : (y l).2 ≤ (x l).2 := S.side hy0
  have hO : Out (x' l) (y l) (fun _ : Fin n => False) x' := by
    have p0 : 0 < β := lt_of_le_of_ne b0 fun h' => h0 (by rw [ex, ← h', zero_mul])
    have hle : |(x' l).1| ≤ |(y l).1| := by rw [ex, abs_mul, abs_of_pos p0]; nlinarith [abs_nonneg (y l).1]
    exact ⟨by rw [ex, mul_assoc]; exact mul_pos p0 (mul_self_pos.2 hy0), fun _ => ⟨hle, (le l ey).1, fun _ _ hj => hj.elim⟩, fun h' => h'.trans hle⟩
  have e1 : (y l).2 = (x l).2 → (x' l).2 = (x l).2 := fun h' => le_antisymm (le l ey).2 (h'.ge.trans (le l ey).1)
  have hb : ∀ w : Fin n → ℝ × ℝ, w l = y l → StopBk x' w l ρ := fun w hw _ => by
    rw [hw]
    exact S.bk.imp_right (Or.imp (fun ⟨h1, j, j1, j2, j3⟩ => ⟨by rw [e1 h1]; exact h1, j, j1, by rw [e1 h1]; exact (le j j2).2.trans_lt j3⟩) fun ⟨h1, h2, h3⟩ => ⟨h1, by rw [e1 h2]; exact h2, by rw [e1 h2]; exact h3⟩)
  have rest : ∀ j, j ≠ l → j ≠ i → j ≠ a → ρ - 1 / 10 ≤ (y j).2 ∧ (y j).2 ≤ (x' j).2 ∧ (x' j).2 ≤ v := fun j j1 j2 j3 => by
    obtain ⟨r1, r2, r3⟩ := S.rest j j1 j2 j3
    exact ⟨r1, (le j r2).1, (le j r2).2.trans r3⟩
  have ca : (x' a).2 ≤ ρ - 5 / 6 ∧ (y a).2 ≤ (x' a).2 ∧ v - 5 / 2 < (y a).2 := by
    obtain ⟨r1, r2, r3⟩ := S.ca
    exact ⟨(le a r2).2.trans r1, (le a r2).1, r3⟩
  have near : |(x' a).1| = 1 := by rw [C.same C' T.al]; exact S.near
  have xl : (x' l).2 ≤ ρ ∧ (y l).2 ≤ ρ := ⟨h.le S.xl.1 S.xl.2, S.xl.2⟩
  have deep : ρ - 43 / 5 ≤ (x' l).2 ∧ ρ - 43 / 5 ≤ (y l).2 := ⟨h.ge S.deep.1 S.deep.2, S.deep.2⟩
  rcases S.ci with ⟨c1, c2', c3, c4⟩ | ⟨c1, c2', c3, c4⟩
  · have d1 : ρ - 7 / 20 ≤ (x' i).2 := h.ge c1 c3
    have d2 : (x' i).2 ≤ v := h.le c2' c4
    by_cases hc : (y i).2 ≤ (x' i).2
    · exact .inl (homeLeft_start T C' c2 h33 S.hv h0 hO xl (hb y rfl) deep rest near ca ⟨hc, d2, by linarith, fun h' => by linarith⟩ (.inl c3))
    · right
      obtain ⟨w, hw⟩ : ∃ w, w = Function.update y i (x' i) := ⟨_, rfl⟩
      have s1 : w i = x' i := by rw [hw]; exact Function.update_self _ _ _
      have o1 : ∀ j, j ≠ i → w j = y j := fun j hj => by rw [hw]; exact Function.update_of_ne hj _ _
      have Cw : Fix col x' w e l := LevSt.fix C' o1 (by rw [s1]) T.il
      have ol := o1 l T.il.symm
      refine ⟨d1, not_le.1 hc, by linarith, ?_⟩
      rw [← hw]
      exact homeLeft_start T Cw c2 h33 S.hv h0 (by rw [ol]; exact hO) (by rw [ol]; exact xl) (hb w ol) (by rw [ol]; exact deep) (fun j j1 j2 j3 => by rw [o1 j j2]; exact rest j j1 j2 j3) near
        (by rw [o1 a T.ai]; exact ca) (by rw [s1]; exact ⟨le_rfl, d2, by linarith, fun h' => h'⟩) (.inl (by rw [s1]; exact d1))
  · obtain ⟨d1, d2⟩ := le i c1
    exact .inl (homeLeft_start T C' c2 h33 S.hv h0 hO xl (hb y rfl) deep rest near ca ⟨d1, by linarith, c3, fun h' => le_antisymm (d2.trans (c4 h').le) (h'.ge.trans d1)⟩ (.inr (d2.trans c2')))

/-! ## The events of the account -/

/-- **A move keeps `HomeLeftAux`.** -/
theorem HomeLeftAux.move (S : HomeLeftAux col x y l a ρ) (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (h : Mv x y x') (C' : Fix col x' y e l) : HomeLeftAux col x' y l a ρ := by
  have le : ∀ j, j ≠ l → (x' j).2 ≤ (x j).2 := fun j hj => h.le le_rfl (I.fo j hj).2.1
  refine ⟨S.al, (le a S.al).trans S.low, fun b hb h1 h2 j hj hlt => ?_, fun b hb h1 h2 h3 => ?_⟩
  · rw [C.same C' hj, C.same C' hb] at hlt
    exact (le j hj).trans (S.nr b hb h1 (h2.trans_le (le b hb)) j hj hlt)
  · rw [C.same C' hb] at h1 ⊢
    obtain ⟨hO, s⟩ := S.out b hb h1 h2 (h3.trans_le (le b hb))
    obtain ⟨β, b0, b1, hβ⟩ := h l
    have hO' : Out (x' l) (y l) (fun _ : Fin n => False) x' := lev_out (by rw [hβ]; exact hO.move b0 b1)
    refine ⟨hO', s.imp (fun s => ?_) fun s => (le b hb).trans s⟩
    have h4 : 0 < (y l).1 * (x b).1 := same_side (by linarith [hO.side]) s
    exact same_side hO'.side (by linarith)

/-- **A follower looks** while the leader is off the middle column. -/
theorem HomeLeftAux.foll (S : HomeLeftAux col x y l a ρ) (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l)
    (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hT : Turn col x i δ (y' i)) (h0 : (x l).1 ≠ 0) : HomeLeftAux col x y' l a ρ := by
  by_cases hz : y' i = x i
  · have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, hz, hyi]
      · exact hy j hj
    rw [this]; exact S
  obtain ⟨Ξ, k', k1, k2, hs, hG, hN, r1, r2, z1, z2, z3⟩ := nearer C hW h0 hi (look_of hT) hz
  obtain ⟨f1, f2, f3, f4, f5⟩ := C.facts hi k1 k2 hs
  obtain ⟨v1, v2, v3⟩ := I.level C c2 hG f3.le f2.le (by linarith)
  have hρ : Ξ ≤ ρ := v2.trans (I.top C)
  have hO := stop_call_out I C c2 h0 hi k1 k2 hs hG z1 z2 z3 hz
  have hsd : 0 < (x l).1 * (x i).1 := by rw [hs]; exact SevenSpanMid.sig_side C.ho (C.onc hi) (C.fol hi) k1 k2 Ξ
  have hyl : y' l = y l := hy l hi.symm
  refine ⟨S.al, S.low, fun b hb h1 h2 j hj hlt => ?_, fun b hb h1 h2 h3 => ?_⟩
  · by_cases hbi : b = i
    · subst hbi; exact (hN j hj hlt).le.trans (row_le hρ j)
    · exact S.nr b hb (by rw [← hy b hbi]; exact h1) h2 j hj hlt
  · rw [hyl]
    by_cases hbi : b = i
    · subst hbi; exact ⟨hO, .inl hsd⟩
    · exact S.out b hb h1 (by rw [← hy b hbi]; exact h2) h3

/-- **The leader looks off the middle column under a follower that is `1/2` below `ρ` and above its row**: it goes outwards or down. -/
theorem homeLeft_goes (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hT : Turn col x l δ (y' l)) (h0 : (x l).1 ≠ 0)
    (hb : b ≠ l) (h2 : rowOf col ρ b < (x b).2) (h3 : (x b).2 ≤ ρ - 1 / 2) : Out (x l) (y' l) (fun _ : Fin n => False) x := by
  have hr := rr_one col
  have hlv := I.lv
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, H, b1, b2, b3⟩ | K | ⟨hS, hSd⟩
  · exfalso
    have hlt : |(x l).1| < 2 / 5 := by
      refine lt_of_le_of_ne b2 fun h => hW (SevenMixed.wait_x.2 ⟨(x l).2, fun b l' hb => ?_, fun f hf => ?_⟩)
      · obtain ⟨rfl, rfl⟩ := C.ld hb
        exact ⟨by rw [offs_mid]; exact h, rfl⟩
      · rw [b1 f ((foll_iff C.ho C.hn C.hc C.hl).1 hf), b3, h]; linarith
    obtain ⟨j, j1, j2, j3, j4⟩ := I.pin C c2 l
    have hH := b1 b hb
    rcases I.gd j j1 j3 j4 with g | ⟨g1, g2⟩
    · linarith [(I.fo j j1).2.1, b1 j j1]
    · rw [b1 j j1, row_eq] at g2
      rcases I.hh hlt with h | h
      · linarith [h.1, hr j]
      · have := h j j1 j3 j4
        rw [g1, b1 j j1] at this
        linarith [hr j, I.top C]
  · exact (K.out h0).mono fun j hj => hj.elim
  by_cases hz : y' l = x l
  · rw [hz]; exact Out.self h0
  exfalso
  obtain ⟨-, Ξ, hSr⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hS
  have hg := (hSd.resolve_left hz).1 Ξ h0 hSr
  obtain ⟨g, hg', ⟨t, t0, t1, ht⟩, hN, -⟩ := hSr
  obtain ⟨-, a1, a2, a3⟩ := C.ray hg' t0 t1 ht
  obtain ⟨v1, v2, -⟩ := I.level C c2 (i := l) (fun j h _ => hg j h) a1 a2 (by linarith)
  rcases hg b hb with h | h
  · linarith
  · linarith [row_le (col := col) (v2.trans (I.top C)) b]

/-- **The leader looks.** -/
theorem HomeLeftAux.lead (S : HomeLeftAux col x y l a ρ) (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l δ (y' l)) : HomeLeftAux col x y' l a ρ := by
  refine ⟨S.al, S.low, fun b hb h1 => S.nr b hb (by rw [← hy b hb]; exact h1), fun b hb h1 h2 h3 => ?_⟩
  obtain ⟨hO, s⟩ := S.out b hb h1 (by rw [← hy b hb]; exact h2) h3
  refine ⟨?_, s⟩
  have h0 : (x l).1 ≠ 0 := fun h => by have := hO.side; rw [h, zero_mul] at this; exact lt_irrefl _ this
  rcases s with s | s
  · refine (homecoming_goes I C c2 hW hT hb h3 h1 s).resolve_left fun ⟨H, g1, _, _, g4⟩ => ?_
    linarith [g1 a S.al, S.low]
  · exact homeLeft_goes I C c2 hW hT h0 hb h3 s

/-- **A move keeps the account.** -/
theorem HomeLeftAcc.move (A : HomeLeftAcc col x y e l a ρ) (C : Fix col x y e l) (h : Mv x y x') (C' : Fix col x' y e l) : HomeLeftAcc col x' y e l a ρ := by
  obtain ⟨⟨V, P, q, k, I, Q, D⟩, S, d1, d2⟩ := A
  exact ⟨⟨V, P, q, k, I.move C h C', Q.move h, stop_md_move D I C h⟩, S.move I C h C', h.ge d1 d2, d2⟩

/-- **A *Look* keeps the account**, if the leader is off the middle column or not all followers show a pattern. -/
theorem HomeLeftAcc.lead (A : HomeLeftAcc col x y e l a ρ) (C : Fix col x y e l) (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l δ (y' l))
    (hP : (x l).1 = 0 → ¬ ∃ M, Pat col x (fun j => j ≠ l) M) : HomeLeftAcc col x y' e l a ρ := by
  obtain ⟨⟨V, P, q, k, I, Q, D⟩, S, d1, d2⟩ := A
  have low : ∀ j, j ≠ l → ρ - 13 / 5 ≤ (x j).2 := fun j hj => by obtain ⟨f1, f2, -⟩ := I.fo j hj; linarith [I.lv]
  refine ⟨(eleven_lead_any I Q C c2 D hW hyl hy hT).resolve_left fun h => hP h.1 h.2, S.lead I C c2 hW hy hT, d1, ?_⟩
  by_cases h0 : (x l).1 = 0
  · exact (lev_deep_mid low C c2 h0 hW hT d1).resolve_left (hP h0)
  · exact stop_deep low C c2 (fun h => h0 h.1) hW hT d1

/-- **A *Look* of a follower keeps the account**, if it does not read a pattern. -/
theorem HomeLeftAcc.foll (A : HomeLeftAcc col x y e l a ρ) (C : Fix col x y e l) (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hg : g ≠ l) (hyg : y g = x g) (hy : ∀ j, j ≠ g → y' j = y j) (hT : Turn col x g δ (y' g))
    (hP : (x l).1 = 0 → ¬ ∃ M, Pat col x (fun j => j ≠ l ∧ j ≠ g) M) : HomeLeftAcc col x y' e l a ρ := by
  obtain ⟨⟨V, P, q, k, I, Q, D⟩, S, d1, d2⟩ := A
  by_cases h0 : (x l).1 = 0
  · have hz : y' g = x g := by
      by_contra hz
      rcases goal C hg hW hT hz with ⟨-, M, _, -, -, h, -⟩ | ⟨h, -⟩
      · exact hP h0 ⟨M, h⟩
      · exact h h0
    have : y' = y := funext fun j => by
      by_cases hj : j = g
      · rw [hj, hz, hyg]
      · exact hy j hj
    rw [this]; exact ⟨⟨V, P, q, k, I, Q, D⟩, S, d1, d2⟩
  rcases eleven_foll I Q C c2 hW hg hyg hy hT with h | h | ⟨-, V', P', q', k', I', Q'⟩
  · exact absurd h.1 h0
  · exact absurd h.1 h0
  · exact ⟨⟨V', P', q', k', I', Q', fun h => absurd h h0⟩, S.foll I C c2 hW hg hyg hy hT h0, d1, by rw [hy l hg.symm]; exact d2⟩

/-- **An event keeps the account before the final phase.** -/
theorem HomeLeftAcc.step (A : HomeLeftAcc col x y e l a ρ) (C : Fix col x y e l) (C' : Fix col x' y' e l) (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hL : ¬ LastPhase col x l) (H : Ev col x y x' y' d) :
    HomeLeftAcc col x' y' e l a ρ := by
  rcases H with ⟨rfl, H⟩ | ⟨g, hyg, rfl, hy, hT⟩
  · exact A.move C H C'
  by_cases hg : g = l
  · subst hg
    exact A.lead C c2 hW hyg hy hT fun h0 ⟨M, h⟩ => hL ⟨h0, g, M, h.mono fun j hj => hj.1⟩
  · exact A.foll C c2 hW hg hyg hy hT fun h0 ⟨M, h⟩ => hL ⟨h0, g, M, h⟩

end account

section rise

variable {n m : ℕ} {x y x' y' x₂ y₂ w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q a g b p : Fin n} {ρ v V V' Ξ M δ d : ℝ} {k : ℕ} {P : Finset (Fin n)}

/-- **The account does not depend on the height of a paid or called follower `i`** between `ρ - 7/20` and the level (as `SevenOddLevel.lev_set`, where `i` is at `ρ - 1/10` or higher).  `a` is another follower that stays `1/2` below `ρ`. -/
theorem homeLeft_set (I : StopAcc col x y e l ρ V P q k) (hi : i ≠ l) (b0 : ρ - 7 / 20 ≤ (x i).2) (hx : ∀ j, j ≠ i → x₂ j = x j) (hy : ∀ j, j ≠ i → y₂ j = y j) (al : a ≠ l) (ai : a ≠ i) (low : (x a).2 ≤ ρ - 1 / 2)
    (a0 : V' - 5 / 2 ≤ (y₂ i).2) (a1 : i ≠ q → i ∉ P → ρ - 1 / 10 ≤ (y₂ i).2) (a2 : (y₂ i).2 ≤ (x₂ i).2) (a3 : (x₂ i).2 ≤ V') (hv : ρ - 1 / 10 ≤ V') (hle : V' ≤ V)
    (hV : V' = V ∨ ((∀ j, j ≠ l → j ≠ i → j ∉ P → ρ - 1 / 10 ≤ (y j).2) ∧ ∀ j, j ≠ l → j ≠ i → (x j).2 ≤ V')) (hd : LevLd col x₂ y₂ l ρ V' P q k) :
    StopAcc col x₂ y₂ e l ρ V' P q k := by
  have xl : x₂ l = x l := hx l hi.symm
  have yl : y₂ l = y l := hy l hi.symm
  refine ⟨hv, by linarith [I.pay], I.nl, I.no, I.nr, fun j hj => ?_, fun j j1 j2 j3 => ?_, by rw [xl, yl]; exact I.xl, fun h => ?_, ?_, hd⟩
  · by_cases hj' : j = i
    · rw [hj']; exact ⟨a0, a2, a3⟩
    · rw [hx j hj', hy j hj']
      obtain ⟨f1, f2, f3⟩ := I.fo j hj
      refine ⟨by linarith, f2, ?_⟩
      rcases hV with h | ⟨-, h⟩
      · rw [h]; exact f3
      · exact h j hj hj'
  · by_cases hj' : j = i
    · subst hj'; exact .inl (a1 j2 j3)
    · unfold Dn
      rw [hx j hj', hy j hj']
      rcases hV with h | ⟨h, -⟩
      · rw [h]; exact I.gd j j1 j2 j3
      · exact .inl (h j j1 hj' j3)
  · rw [xl] at h
    rw [xl, yl]
    refine (I.hh h).imp (fun h => ⟨by linarith [h.1], by linarith [h.2]⟩) fun h j j1 j2 j3 => ?_
    by_cases hj' : j = i
    · subst hj'; exact a1 j2 j3
    · rw [hy j hj']; exact h j j1 j2 j3
  · unfold StopBk
    rw [xl, yl]
    refine fun h => (I.bk h).imp_right fun h => h.imp_left fun ⟨h1, j, h2, h3⟩ => ⟨h1, ?_⟩
    by_cases hj' : j = i
    · subst hj'; exact ⟨a, al, by rw [hx a ai]; linarith [I.xl.1]⟩
    · exact ⟨j, h2, by rw [hx j hj']; exact h3⟩

/-- The way of the leader and the call do not depend on the height of `i` either, if the leader is not on its way home (as `SevenOddLevel.lev_ld`). -/
theorem homeLeft_ld (I : StopAcc col x y e l ρ V P q k) (hi : i ≠ l) (b0 : ρ - 7 / 20 ≤ (x i).2) (hr : V ≤ ρ) :
    (∀ x₂ y₂ : Fin n → ℝ × ℝ, (∀ j, j ≠ i → x₂ j = x j) → (∀ j, j ≠ i → y₂ j = y j) → (x₂ i).1 = (x i).1 → ρ - 7 / 20 ≤ (y₂ i).2 → LevLd col x₂ y₂ l ρ V P q k) ∨
      (q = l ∧ |(x l).1| < 2 / 5 ∧ 0 ≤ (x l).1 * (y l).1 ∧ |(y l).1| ≤ |(x l).1| ∧ (∀ j, j ≠ l → (x j).2 ≤ (x l).2 ∧ (x j).2 ≤ (y l).2) ∧ ∀ j, j ≠ l → j ∉ P → ρ - 1 / 10 ≤ (y j).2) := by
  by_cases h4 : (q = l ∧ |(x l).1| < 2 / 5 ∧ 0 ≤ (x l).1 * (y l).1 ∧ |(y l).1| ≤ |(x l).1| ∧ (∀ j, j ≠ l → (x j).2 ≤ (x l).2 ∧ (x j).2 ≤ (y l).2) ∧ ∀ j, j ≠ l → j ∉ P → ρ - 1 / 10 ≤ (y j).2)
  · exact .inr h4
  refine .inl fun x₂ y₂ hx hy hx1 a1 => ?_
  have xl : x₂ l = x l := hx l hi.symm
  have yl : y₂ l = y l := hy l hi.symm
  have rone := rr_one col
  have x1 : ∀ j, (x₂ j).1 = (x j).1 := fun j => by
    by_cases h : j = i
    · rw [h]; exact hx1
    · rw [hx j h]
  have sg : ∀ g, signalFor col x₂ 0 V g = signalFor col x 0 V g := fun g => by unfold signalFor; rw [x1]
  rcases I.ld with ⟨hq, h | ⟨g, hg, t, t', t0, t1, t0', t1', h1, h2, h3⟩ | h | h⟩ | ⟨hq, k1, k2, ⟨p, hp, hF⟩, hO, hyq, hn⟩
  · exact .inl ⟨hq, .inl (by rw [xl, yl]; exact ⟨h.1, lev_out h.2⟩)⟩
  · refine .inl ⟨hq, .inr (.inl ⟨g, hg, t, t', t0, t1, t0', t1', by rw [xl, sg]; exact h1, by rw [yl, sg]; exact h2, fun ht => ?_⟩)⟩
    refine (h3 ht).imp_right fun h => ?_
    have hgi : g ≠ i := fun h' => by rw [h', row_eq] at h; linarith [rone i]
    rw [hx g hgi]; exact h
  · exact .inl ⟨hq, .inr (.inr (.inl (by rw [xl, yl]; exact h)))⟩
  · exact absurd ⟨hq, h⟩ h4
  · refine .inr ⟨hq, k1, k2, ⟨p, by rw [x1]; exact hp, by rw [xl]; exact hF⟩, by rw [xl, yl]; exact lev_out hO, ?_, fun j j1 j2 => ?_⟩
    · by_cases hqi : q = i
      · have : (1 : ℝ) ≤ k := by exact_mod_cast k1
        rw [hqi]; linarith
      · rw [hy q hqi]; exact hyq
    · rw [x1, x1] at j2
      refine (hn j j1 j2).imp_right fun h => ?_
      have hji : j ≠ i := fun h' => by
        have := h.2
        rw [h', row_eq] at this; linarith [rone i]
      unfold Dn at h ⊢; rw [hx j hji, hy j hji]; exact h

/-- **`i` rises**: the account goes on, or `i` is above a level at which the account holds with `i` put on this level. -/
theorem homeLeft_swap (A : HomeLeftAcc col x y e l a ρ) (C : Fix col x y e l) (c2 : (palette col).card = 2) (hi : i ≠ l) (ai : a ≠ i) (b0 : ρ - 7 / 20 ≤ (x i).2) (b1 : y i = x i) (hx : ∀ j, j ≠ i → x₂ j = x j) (hy : ∀ j, j ≠ i → y₂ j = y j)
    (hx1 : (x₂ i).1 = (x i).1) (a1 : (x i).2 ≤ (x₂ i).2) (a2 : y₂ i = x₂ i) :
    HomeLeftAcc col x₂ y₂ e l a ρ ∨ ∃ V' P q k, V' < (x₂ i).2 ∧ (x i).2 < (x₂ i).2 ∧ StopAcc col (levG x₂ i V') (levG y₂ i V') e l ρ V' P q k := by
  obtain ⟨⟨V, P, q, k, I, Q, D⟩, S, d1, d2⟩ := A
  have xl : x₂ l = x l := hx l hi.symm
  have yl : y₂ l = y l := hy l hi.symm
  have hr := I.top C
  have hlv := I.lv
  have rone := rr_one col
  have gx : ∀ v j, j ≠ i → levG x₂ i v j = x j := fun v j h => (levG_ne v h).trans (hx j h)
  have gy : ∀ v j, j ≠ i → levG y₂ i v j = y j := fun v j h => (levG_ne v h).trans (hy j h)
  have old : i ≠ q → i ∉ P → ρ - 1 / 10 ≤ (x i).2 := fun h1 h2 => by
    rcases I.gd i hi h1 h2 with h | ⟨-, h⟩
    · rw [b1] at h; exact h
    · rw [row_eq] at h; linarith [rone i]
  have x1 : ∀ j, (x₂ j).1 = (x j).1 := fun j => by
    by_cases h : j = i
    · rw [h]; exact hx1
    · rw [hx j h]
  have full : StopAcc col x₂ y₂ e l ρ V P q k → HomeLeftAcc col x₂ y₂ e l a ρ := fun I' => by
    refine ⟨⟨V, P, q, k, I', fun j j1 j2 => ?_, fun h0 => ?_⟩, ⟨S.al, by rw [hx a ai]; exact S.low, fun b hb h1 h2 j hj hlt => ?_, fun b hb h1 h2 h3 => ?_⟩, by rw [xl]; exact d1, by rw [yl]; exact d2⟩
    · by_cases h : j = i
      · rw [h, a2]; exact .inl (by linarith)
      · unfold Dn; rw [hx j h, hy j h]; exact Q j j1 j2
    · rw [xl] at h0; rw [xl, yl]
      refine (D h0).imp_right fun h j j1 j2 => ?_
      by_cases hj : j = i
      · have := h i hi (hj ▸ j2)
        rw [b1] at this
        rw [hj, a2]; linarith
      · rw [hy j hj]; exact h j j1 j2
    · have hbi : b ≠ i := fun h => by rw [h, a2] at h1; linarith
      rw [hy b hbi] at h1
      rw [hx b hbi] at h2
      rw [x1, x1] at hlt
      have := S.nr b hb h1 h2 j hj hlt
      have hji : j ≠ i := fun h => by rw [h, row_eq] at this; linarith [rone i]
      rw [hx j hji]; exact this
    · have hbi : b ≠ i := fun h => by rw [h, a2] at h2; linarith
      rw [hy b hbi] at h2
      rw [hx b hbi] at h1 h3 ⊢
      obtain ⟨hO, s⟩ := S.out b hb h1 h2 h3
      rw [xl, yl]; exact ⟨lev_out hO, s⟩
  rcases homeLeft_ld I hi b0 hr with h | ⟨hq, h1, h2, h3, h4, h5⟩
  · by_cases hV : (x₂ i).2 ≤ V
    · exact .inl (full (homeLeft_set I hi b0 hx hy S.al ai S.low (by rw [a2]; linarith) (fun h1 h2 => by rw [a2]; exact (old h1 h2).trans a1) (by rw [a2]) hV hlv le_rfl (.inl rfl) (h x₂ y₂ hx hy hx1 (by rw [a2]; linarith))))
    · exact .inr ⟨V, P, q, k, not_le.1 hV, (I.fo i hi).2.2.trans_lt (not_le.1 hV), homeLeft_set I hi b0 (gx V) (gy V) S.al ai S.low (by rw [levG_self]; show V - 5 / 2 ≤ V; linarith) (fun _ _ => by rw [levG_self]; exact hlv) (by rw [levG_self, levG_self]) (by rw [levG_self]) hlv le_rfl (.inl rfl)
        (h _ _ (gx V) (gy V) ((levG_one V i).trans hx1) (by rw [levG_self]; show ρ - 7 / 20 ≤ V; linarith))⟩
  · obtain ⟨c1, c2'⟩ := h4 i hi
    have home : ∀ (x₃ y₃ : Fin n → ℝ × ℝ) (V' : ℝ), (∀ j, j ≠ i → x₃ j = x j) → (∀ j, j ≠ i → y₃ j = y j) → (x₃ i).2 ≤ (x l).2 → (x₃ i).2 ≤ (y l).2 → (i ∉ P → ρ - 1 / 10 ≤ (y₃ i).2) → LevLd col x₃ y₃ l ρ V' P q k :=
      fun x₃ y₃ V' g1 g2 g3 g4 g5 => by
        refine .inl ⟨hq, .inr (.inr (.inr ?_))⟩
        rw [g1 l hi.symm, g2 l hi.symm]
        refine ⟨h1, h2, h3, fun j hj => ?_, fun j j1 j2 => ?_⟩
        · by_cases h : j = i
          · rw [h]; exact ⟨g3, g4⟩
          · rw [g1 j h]; exact h4 j hj
        · by_cases h : j = i
          · subst h; exact g5 j2
          · rw [g2 j h]; exact h5 j j1 j2
    have iq : i ≠ q := by rw [hq]; exact hi
    by_cases hm : (x₂ i).2 ≤ min V (min (x l).2 (y l).2)
    · obtain ⟨m1, m2⟩ := le_min_iff.1 hm
      obtain ⟨m2, m3⟩ := le_min_iff.1 m2
      exact .inl (full (homeLeft_set I hi b0 hx hy S.al ai S.low (by rw [a2]; linarith) (fun h1 h2 => by rw [a2]; exact (old h1 h2).trans a1) (by rw [a2]) m1 hlv le_rfl (.inl rfl) (home _ _ V hx hy m2 m3 fun h => by rw [a2]; exact (old iq h).trans a1)))
    · obtain ⟨u, hme⟩ : ∃ u, u = min V (min (x l).2 (y l).2) := ⟨_, rfl⟩
      rw [← hme] at hm
      have m1 : u ≤ V := hme ▸ min_le_left _ _
      have m2 : u ≤ (x l).2 := hme ▸ (min_le_right _ _).trans (min_le_left _ _)
      have m3 : u ≤ (y l).2 := hme ▸ (min_le_right _ _).trans (min_le_right _ _)
      obtain ⟨p, p1, -, -, p4⟩ := I.pin C c2 i
      have hp : ρ - 1 / 10 ≤ (x p).2 := (h5 p p1 p4).trans (I.fo p p1).2.1
      have m0 : ρ - 1 / 10 ≤ u := hme ▸ le_min hlv (le_min (hp.trans (h4 p p1).1) (hp.trans (h4 p p1).2))
      have m4 : (x i).2 ≤ u := hme ▸ le_min (I.fo i hi).2.2 (le_min c1 c2')
      exact .inr ⟨u, P, q, k, not_le.1 hm, m4.trans_lt (not_le.1 hm), homeLeft_set I hi b0 (gx u) (gy u) S.al ai S.low (by rw [levG_self]; show u - 5 / 2 ≤ u; linarith) (fun _ _ => by rw [levG_self]; exact m0) (by rw [levG_self, levG_self]) (by rw [levG_self]) m0 m1
        (.inr ⟨fun j j1 _ j3 => h5 j j1 j3, fun j j1 _ => hme ▸ le_min (I.fo j j1).2.2 (le_min (h4 j j1).1 (h4 j j1).2)⟩)
        (home _ _ u (gx u) (gy u) (by rw [levG_self]; exact m2) (by rw [levG_self]; exact m3) fun _ => by rw [levG_self]; exact m0)⟩

/-- A follower besides the leader and three others. -/
theorem homeLeft_other (h5 : 5 ≤ n) (l i a g : Fin n) : ∃ p, p ≠ l ∧ p ≠ i ∧ p ≠ a ∧ p ≠ g := by
  by_contra hc
  push Not at hc
  have h : (Finset.univ : Finset (Fin n)) ⊆ {l, i, a, g} := fun p _ => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    simp only [not_or] at h
    exact h.2.2.2 (hc p h.1 h.2.1 h.2.2.1)
  have := (Finset.card_le_card h).trans Finset.card_le_four
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

/-- **While `i` rises no pattern has `i` in it.** -/
theorem HomeLeftRise.nopat (R : HomeLeftRise col x y e l i a ρ) (T : HomeLeftTeam col l i a) (C : Fix col x y e l) (hg : i ≠ g) : ¬ Pat col x (fun j => j ≠ l ∧ j ≠ g) M := fun hP => by
  obtain ⟨⟨V, P, q, k, I, -⟩, -⟩ := R.acc
  have Cw : Fix col x (Function.update y i (x i)) e l := LevSt.fix C (fun j hj => Function.update_of_ne hj _ _) (by rw [Function.update_self]) T.il
  obtain ⟨p, p1, p2, p3, p4⟩ := homeLeft_other C.hn l i a g
  obtain ⟨a1, a2⟩ := hP.1 i ⟨T.il, hg⟩
  obtain ⟨a3, a4⟩ := hP.1 p ⟨p1, p4⟩
  rw [T.i2] at a1 a2
  rw [T.one ⟨p1, p2, p3⟩] at a3 a4
  linarith [(I.fo p p1).2.2, I.top Cw, R.lo]

/-- **A move while `i` rises**: `i` still rises, or it has come to its target, or it is above a level at which the account holds with `i` put on this level. -/
theorem HomeLeftRise.move (R : HomeLeftRise col x y e l i a ρ) (T : HomeLeftTeam col l i a) (C : Fix col x y e l) (C' : Fix col x' y e l) (c2 : (palette col).card = 2) (h : Mv x y x') :
    LevDead col x' y e l i ρ ∨ HomeLeftRise col x' y e l i a ρ ∨ HomeLeftAcc col x' y e l a ρ := by
  obtain ⟨w, hw⟩ : ∃ w, w = Function.update y i (x i) := ⟨_, rfl⟩
  have A := R.acc
  rw [← hw] at A
  have s0 : w i = x i := by rw [hw]; exact Function.update_self _ _ _
  have o0 : ∀ j, j ≠ i → w j = y j := fun j hj => by rw [hw]; exact Function.update_of_ne hj _ _
  have Cw : Fix col x w e l := LevSt.fix C o0 (by rw [s0]) T.il
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, x₁ = Function.update x' i (x i) := ⟨_, rfl⟩
  have s1 : x₁ i = x i := by rw [hx₁]; exact Function.update_self _ _ _
  have o1 : ∀ j, j ≠ i → x₁ j = x' j := fun j hj => by rw [hx₁]; exact Function.update_of_ne hj _ _
  have e1 : (x' i).1 = (x i).1 := C.same C' T.il
  have C₁ : Fix col x₁ w e l := lev_fix C' (fun j => by
    by_cases hj : j = i
    · rw [hj, s1, e1]
    · rw [o1 j hj]) fun j => by
    by_cases hj : j = i
    · rw [hj, s0, C.yx T.il]
    · rw [o0 j hj]
  have m1 : Mv x w x₁ := fun j => by
    by_cases hj : j = i
    · exact ⟨0, le_rfl, zero_le_one, by rw [hj, s1, s0, mix_self]⟩
    · rw [o1 j hj, o0 j hj]; exact h j
  have r1 : (x i).2 ≤ (x' i).2 := h.ge le_rfl R.up.le
  have r2 : (x' i).2 ≤ (y i).2 := h.le R.up.le le_rfl
  obtain ⟨w', hw'⟩ : ∃ w', w' = Function.update y i (x' i) := ⟨_, rfl⟩
  have s2 : w' i = x' i := by rw [hw']; exact Function.update_self _ _ _
  have o2 : ∀ j, j ≠ i → w' j = y j := fun j hj => by rw [hw']; exact Function.update_of_ne hj _ _
  rcases homeLeft_swap (x₂ := x') (y₂ := w') (A.move Cw m1 C₁) C₁ c2 T.il T.ai (by rw [s1]; exact R.lo) (by rw [s1, s0]) (fun j hj => (o1 j hj).symm) (fun j hj => (o2 j hj).trans (o0 j hj).symm) (by rw [s1, e1]) (by rw [s1]; exact r1) s2 with A' | ⟨V', P, q, k, v1, v2, I'⟩
  · right
    rcases r2.lt_or_eq with r | r
    · exact .inl ⟨R.lo.trans r1, r, R.hi, hw' ▸ A'⟩
    · right
      have : w' = y := funext fun j => by
        by_cases hj : j = i
        · rw [hj, s2]; exact Prod.ext (C'.yx T.il).symm r
        · exact o2 j hj
      rw [← this]; exact A'
  · left
    have : levG w' i V' = levG y i V' := funext fun j => by
      by_cases hj : j = i
      · rw [hj, levG_self, levG_self, s2, e1, C.yx T.il]
      · rw [levG_ne _ hj, levG_ne _ hj, o2 j hj]
    rw [this] at I'
    have d2 : ρ - 43 / 5 ≤ (y l).2 := by have := A.2.2.2; rwa [o0 l T.il.symm] at this
    exact ⟨⟨V', P, q, k, I', v1, v1.trans_le r2⟩, ⟨r2.trans R.hi, R.hi⟩, h.ge A.2.2.1 d2, d2⟩

/-- **One event while `i` rises.** -/
theorem HomeLeftRise.step (R : HomeLeftRise col x y e l i a ρ) (T : HomeLeftTeam col l i a) (C : Fix col x y e l) (C' : Fix col x' y' e l) (c2 : (palette col).card = 2) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (H : Ev col x y x' y' d) :
    LevDead col x' y' e l i ρ ∨ HomeLeftRise col x' y' e l i a ρ ∨ HomeLeftAcc col x' y' e l a ρ := by
  rcases H with ⟨rfl, H⟩ | ⟨g, hyg, rfl, hy, hT⟩
  · exact R.move T C C' c2 H
  right; left
  have hgi : g ≠ i := fun h => by have := R.up; rw [← h, hyg] at this; exact lt_irrefl _ this
  obtain ⟨w, hw⟩ : ∃ w, w = Function.update y i (x' i) := ⟨_, rfl⟩
  have A := R.acc
  rw [← hw] at A
  have s0 : w i = x' i := by rw [hw]; exact Function.update_self _ _ _
  have o0 : ∀ j, j ≠ i → w j = y j := fun j hj => by rw [hw]; exact Function.update_of_ne hj _ _
  have Cw : Fix col x' w e l := LevSt.fix C o0 (by rw [s0]) T.il
  obtain ⟨w', hw'⟩ : ∃ w', w' = Function.update y' i (x' i) := ⟨_, rfl⟩
  have s2 : w' i = x' i := by rw [hw']; exact Function.update_self _ _ _
  have o2 : ∀ j, j ≠ i → w' j = y' j := fun j hj => by rw [hw']; exact Function.update_of_ne hj _ _
  have hwg : w g = x' g := (o0 g hgi).trans hyg
  have hw1 : ∀ j, j ≠ g → w' j = w j := fun j hj => by
    by_cases hji : j = i
    · rw [hji, s2, s0]
    · rw [o2 j hji, o0 j hji, hy j hj]
  have hT' : Turn col x' g d (w' g) := by rw [o2 g hgi]; exact hT
  refine ⟨R.lo, by rw [hy i hgi.symm]; exact R.up, by rw [hy i hgi.symm]; exact R.hi, ?_⟩
  rw [← hw']
  by_cases hg : g = l
  · subst hg
    exact A.lead Cw c2 hW hwg hw1 hT' fun _ ⟨M, h⟩ => R.nopat T C T.il (g := g) (h.mono fun j hj => hj.1)
  · exact A.foll Cw c2 hW hg hwg hw1 hT' fun _ ⟨M, h⟩ => R.nopat T C hgi.symm h

end rise

section dead

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i l q a g : Fin n} {ρ V M d : ℝ} {k : ℕ} {P : Finset (Fin n)}

/-- **In the dead state no follower gets a new target**, if `i` has the last rank and all but at most one other follower have the first (`SevenOddLevel.LevDead.step` is for a team in which only `i` has the colour of the leader). -/
theorem homeLeft_dead (D : LevDead col x y e l i ρ) (T : HomeLeftTeam col l i a) (C : Fix col x y e l) (C' : Fix col x' y' e l) (c2 : (palette col).card = 2) (h11 : 11 ≤ n) (hd : 0 < d) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (H : Ev col x y x' y' d) :
    LevDead col x' y' e l i ρ ∧ ∀ j, j ≠ l → y' j = y j := by
  have F := D.foll C T.il
  obtain ⟨V, P, q, k, I, v1, v2⟩ := D.ex
  have CG := lev_fix C (levG_one (x := x) (i := i) V) (levG_one (x := y) (i := i) V)
  have hρ := I.top CG
  have hv := I.lv
  have xi := D.hi.1
  have hF : ElevenFree l P := ⟨by omega, fun Q hQ => eleven_dear c2 CG h11 I.nl (by linarith [I.lv, I.pay]) Q hQ⟩
  have xle : ∀ a, a ≠ l → a ≠ i → (x a).2 ≤ V := fun a a1 a2 => by have := (I.fo a a1).2.2; rwa [levG_ne V a2] at this
  -- unpaid followers of the first rank
  have pin : ∀ g p₀, (q = l ∨ (g = l ∧ p₀ = l)) → ∃ p, (p ≠ l ∧ p ≠ i ∧ p ≠ a) ∧ p ≠ g ∧ p ≠ p₀ ∧ (x p).2 ≤ V ∧ (ρ - 1 / 10 ≤ (x p).2 ∨ (x p).2 = V - 3 / 2) := fun g p₀ hg => by
    obtain ⟨p, p1, p2, p5⟩ : ∃ p, p ≠ l ∧ (p ≠ i ∧ p ≠ a ∧ p ≠ g ∧ p ≠ p₀ ∧ p ≠ q) ∧ p ∉ P := by
      rcases hg with hq | ⟨h1, h2⟩
      · obtain ⟨p, p1, p2, p3⟩ := hF.free {i, a, g, p₀} Finset.card_le_four
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at p2
        exact ⟨p, p1, ⟨p2.1, p2.2.1, p2.2.2.1, p2.2.2.2, by rw [hq]; exact p1⟩, p3⟩
      · obtain ⟨p, p1, p2, p3⟩ := hF.free {i, a, q} (Finset.card_le_three.trans (by norm_num))
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at p2
        exact ⟨p, p1, ⟨p2.1, p2.2.1, by rw [h1]; exact p1, by rw [h2]; exact p1, p2.2.2⟩, p3⟩
    obtain ⟨p2, p3, p4, p6, p7⟩ := p2
    have h := lev_old I p1 p7 p5
    rw [levG_ne V p2, row_eq, T.one ⟨p1, p2, p3⟩] at h
    exact ⟨p, ⟨p1, p2, p3⟩, p4, p6, xle p p1 p2, h.imp_right fun h => by linarith⟩
  have mq : (x l).1 = 0 → q = l := fun h => level_mid I (by rw [levG_one]; exact h)
  have nog : ∀ {Ξ : ℝ} {g : Fin n}, g ≠ i → (q = l ∨ g = l) → ¬ ∀ j, j ≠ l → j ≠ g → Gd col x Ξ j := fun {Ξ g} hg hq hG => by
    obtain ⟨p, hp, p3, -, p4, p5⟩ := pin g l (hq.imp_right fun h => ⟨h, rfl⟩)
    have a1 := hG i T.il hg.symm
    have a2 := hG p hp.1 p3
    unfold Gd at a1 a2
    rw [row_eq, T.i2] at a1
    rw [row_eq, T.one hp] at a2
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rcases p5 with p5 | p5 <;> linarith
  have nop : ∀ {M : ℝ} {g : Fin n}, g ≠ i → (q = l ∨ g = l) → ¬ Pat col x (fun j => j ≠ l ∧ j ≠ g) M := fun {M g} hg hq hP => by
    obtain ⟨p, hp, p3, -, p4, p5⟩ := pin g l (hq.imp_right fun h => ⟨h, rfl⟩)
    obtain ⟨a1, a2⟩ := hP.1 i ⟨T.il, hg.symm⟩
    obtain ⟨a3, a4⟩ := hP.1 p ⟨hp.1, p3⟩
    rw [T.i2] at a1 a2
    rw [T.one hp] at a3 a4
    linarith
  rcases H with ⟨rfl, H⟩ | ⟨g, hyg, rfl, hy, hT⟩
  · have e1 : (x' i).1 = (x i).1 := C.same C' T.il
    refine ⟨⟨⟨V, P, q, k, I.move CG (fun j => ?_) (lev_fix C' (levG_one V) (levG_one V)), ?_, v2⟩, ⟨H.le xi D.hi.2, D.hi.2⟩, H.ge D.lo.1 D.lo.2, D.lo.2⟩, fun _ _ => rfl⟩
    · by_cases hj : j = i
      · refine ⟨0, le_rfl, zero_le_one, ?_⟩
        rw [hj, levG_self, levG_self, e1]; unfold partWay; ext <;> simp
      · rw [levG_ne V hj, levG_ne V hj, levG_ne V hj]; exact H j
    · obtain ⟨β, b0, b1, h⟩ := H i
      have : (x' i).2 = (x i).2 + β * ((y' i).2 - (x i).2) := by rw [h]; rfl
      rw [this]
      rcases b0.eq_or_lt with h' | h'
      · rw [← h', zero_mul, add_zero]; exact v1
      · nlinarith [mul_pos h' (sub_pos.2 v2), mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 v1).le]
  by_cases hz : y' g = x' g
  · have : y' = y := funext fun j => by
      by_cases hj : j = g
      · rw [hj, hz, hyg]
      · exact hy j hj
    rw [this]; exact ⟨D, fun _ _ => rfl⟩
  by_cases hgl : g = l
  · subst hgl
    refine ⟨?_, fun j hj => hy j hj⟩
    obtain ⟨p, hp, -, -, p4, -⟩ := pin g g (.inr ⟨rfl, rfl⟩)
    have p1 := hp.1
    have K : Brk col x' g (y' g) := by
      rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, H, h, -⟩ | K | ⟨-, hS⟩
      · linarith [h i T.il, h p p1]
      · exact K
      · rcases (hS.resolve_left hz).2 with ⟨M, hP, -⟩ | ⟨Ξ, hG, -⟩
        · exact (nop (g := g) T.il.symm (.inr rfl) (hP.mono fun j hj => hj.1)).elim
        · exact (nog (g := g) T.il.symm (.inr rfl) fun j hj _ => hG j hj).elim
    have xl : levG x' i V g = x' g := levG_ne V T.il.symm
    have yl : levG y' i V g = y' g := levG_ne V T.il.symm
    have K' : Brk col (levG x' i V) g (levG y' i V g) := by
      rw [yl]
      refine ⟨by rw [xl]; exact K.le, fun L hL hL' => ?_, fun h1 h2 j hj => ?_, fun h => ?_, fun h => by rw [xl] at h ⊢; exact K.mid h, fun h => ?_⟩
      · rw [xl] at hL'
        refine K.ge L (fun j hj => ?_) hL'
        have := hL j hj
        by_cases h : j = i
        · subst h; rw [levG_self] at this; exact le_trans this v1.le
        · rwa [levG_ne V h] at this
      · rw [xl] at h1 h2 ⊢
        by_cases h : j = i
        · subst h; rw [levG_self]; exact (K.dn h1 h2 p p1).trans p4
        · rw [levG_ne V h]; exact K.dn h1 h2 j hj
      · rw [xl] at h ⊢
        have O := K.out h
        exact ⟨O.side, fun h' => ⟨(O.near h').1, (O.near h').2.1, fun h2 j hj => by
          by_cases hj' : j = i
          · subst hj'; rw [levG_self]; exact ((O.near h').2.2 h2 p p1).trans p4
          · rw [levG_ne V hj']; exact (O.near h').2.2 h2 j hj⟩, O.far⟩
      · rw [xl] at h ⊢
        refine (K.bk h).imp_right (Or.imp (fun ⟨a1, j, j1, j2⟩ => ⟨a1, ?_⟩) fun ⟨a1, a2, a3⟩ => ⟨a1, a2, fun j hj => ?_⟩)
        · by_cases hj' : j = i
          · subst hj'; exact ⟨j, j1, by rw [levG_self]; exact v1.trans j2⟩
          · exact ⟨j, j1, by rw [levG_ne V hj']; exact j2⟩
        · by_cases hj' : j = i
          · subst hj'; rw [levG_self]; exact (a3 p p1).trans p4
          · rw [levG_ne V hj']; exact a3 j hj
    have hyi : y' i = y i := hy i T.il
    have I' := lev_brk (y' := levG y' i V) I CG c2 (fun j hj => by
      by_cases h : j = i
      · rw [h, levG_self, levG_self, hyi]
      · rw [levG_ne V h, levG_ne V h, hy j hj]) K'
    refine ⟨⟨V, P, q, k, I', v1, by rw [hyi]; exact v2⟩, ⟨xi, by rw [hyi]; exact D.hi.2⟩, D.lo.1, ?_⟩
    have := K.ge (ρ - 13 / 5) (fun j hj => (F.2 j hj).1.1) (by rw [c2]; push_cast; linarith [D.lo.1])
    rw [c2] at this; push_cast at this; linarith
  · exfalso
    by_cases h0 : (x' l).1 = 0
    · by_cases hgi : g = i
      · subst hgi
        rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hgl hW (look_of hT) with h | ⟨M, k', L⟩
        · exact hz h
        have hk1 : (1 : ℝ) ≤ k' := by exact_mod_cast L.k1
        -- an unpaid follower of the first rank that is exactly on its height
        have top : ∃ p, (p ≠ l ∧ p ≠ g ∧ p ≠ a) ∧ (x' p).2 ≤ V ∧ (x' p).2 = M - 1 := by
          by_contra hc
          push Not at hc
          obtain ⟨p, hp, -, -, p4, -⟩ := pin l l (.inl (mq h0))
          obtain ⟨p₀, hp₀⟩ : ∃ p₀, ∀ j, j ≠ l → j ≠ p → |(x' j).1| = |(x' p).1| → j = p₀ := by
            by_cases h : ∃ p₀, p₀ ≠ l ∧ p₀ ≠ p ∧ |(x' p₀).1| = |(x' p).1|
            · obtain ⟨p₀, u1, u2, u3⟩ := h
              refine ⟨p₀, fun j j1 j2 j3 => same_col C.hc (C.inn j1) (C.inn u1) ?_⟩
              have t1 := (abs_eq_abs.1 j3).resolve_left fun h => j2 (same_col C.hc (C.inn j1) (C.inn hp.1) h)
              have t2 := (abs_eq_abs.1 u3).resolve_left fun h => u2 (same_col C.hc (C.inn u1) (C.inn hp.1) h)
              rw [t1, t2]
            · exact ⟨p, fun j j1 j2 j3 => absurd ⟨j, j1, j2, j3⟩ h⟩
          obtain ⟨p', hp', q1, q2, q4, -⟩ := pin p p₀ (.inl (mq h0))
          refine q2 (hp₀ p' hp'.1 q1 ?_)
          refine L.pat.2 p' p ⟨hp'.1, hp'.2.1⟩ ⟨hp.1, hp.2.1⟩ ?_ ?_
          · rw [T.one hp']; exact hc p' hp' q4
          · rw [T.one hp]; exact hc p hp p4
        obtain ⟨p, -, p4, p5⟩ := top
        linarith [L.own.2]
      · rcases goal C hgl hW hT hz with ⟨-, M, k', -, -, hP, -⟩ | ⟨h, -⟩
        · exact nop hgi (.inl (mq h0)) hP
        · exact absurd h0 h
    · obtain ⟨z', Ξ, k', -, -, -, -, -, -, -, -, -, hG, z7, z8, -⟩ := lev_call C c2 hd h0 hW hgl hT hz
      by_cases hgi : g = i
      · subst hgi
        obtain ⟨p, p1, p2, p4, p5⟩ : ∃ p, p ≠ l ∧ p ≠ g ∧ (x' p).2 ≤ V ∧ (ρ - 1 / 10 ≤ (x' p).2 ∨ (x' p).2 = rowOf col V p) := by
          obtain ⟨p, p1, p2, p4, p5⟩ := I.pin CG c2 g
          exact ⟨p, p1, p2, xle p p1 p2, by have := lev_old I p1 p4 p5; rwa [levG_ne V p2] at this⟩
        have := hG p p1 p2
        unfold Gd at this
        rw [row_eq] at this p5
        have hr := rr_one col p
        rcases this with h | h
        · linarith
        · rcases p5 with p5 | p5 <;> linarith [F.1.1]
      · by_cases hq : q = l
        · exact nog hgi (.inl hq) hG
        obtain ⟨Ξ', k₁, m1, m2, hs, hG', -⟩ := nearer C hW h0 hgl (look_of hT) hz
        obtain ⟨-, m3, m4, -, -⟩ := C.facts hgl m1 m2 hs
        have hi := hG' i T.il (Ne.symm hgi)
        unfold Gd at hi
        rw [row_eq] at hi
        have hr := rr_one col i
        have hΞ : (x' i).2 = Ξ' := hi.resolve_right fun h => by linarith [F.1.1]
        exact lev_over I CG hq hgl (Ξ := Ξ') (by linarith) m1 m2 (by rw [levG_ne V T.il.symm, levG_one]; exact hs)

/-- **A final phase of the account**: no call is pending, and all unpaid followers of the pattern rest on their rows for the level (as `SevenOddHomecoming.homecoming_rest`, and here nothing is left). -/
theorem homeLeft_rest (S : HomeLeftAux col x y l a ρ) (T : ∃ p g, p ≠ l ∧ p ≠ i ∧ g ≠ l ∧ g ≠ i ∧ rr col p ≠ rr col g) (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (h0 : (x l).1 = 0)
    (hP : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) : q = l ∧ ∀ j, j ≠ l → j ≠ i → j ∉ P → Dn col x y V j := by
  have hr := rr_one col
  have hlv := I.lv
  have hρ := I.top C
  have ql := level_mid I h0
  refine ⟨ql, fun j₀ a1 a2 a3 => (I.gd j₀ a1 (by rw [ql]; exact a1) a3).resolve_left fun near => ?_⟩
  obtain ⟨-, n2, n3⟩ := I.fo j₀ a1
  obtain ⟨m1, m2⟩ := hP.1 j₀ ⟨a1, a2⟩
  have hr₀ := hr j₀
  have up : ∀ j, j ≠ l → j ≠ i → rowOf col ρ j < (x j).2 := fun j j1 j2 => by rw [row_eq]; linarith [(hP.1 j ⟨j1, j2⟩).1]
  obtain ⟨j, j1, j2, hne⟩ : ∃ a, a ≠ l ∧ a ≠ i ∧ rr col a ≠ rr col j₀ := by
    obtain ⟨p, g, p1, p2, g1, g2, h⟩ := T
    by_cases hp : rr col p = rr col j₀
    · exact ⟨g, g1, g2, fun h' => h (hp.trans h'.symm)⟩
    · exact ⟨p, p1, p2, hp⟩
  obtain ⟨b1, b2⟩ := hP.1 j ⟨j1, j2⟩
  obtain ⟨-, d2, d3⟩ := I.fo j j1
  have hj : (rr col j₀ : ℝ) + 1 ≤ rr col j := by
    rcases SevenOddSeveral.rank_gap hne with h | h <;> linarith
  have lowj : (y j).2 ≤ ρ - 1 / 2 := by linarith
  by_cases h1 : |(x j).1| = 1
  · have := (S.out j j1 h1 lowj (up j j1 j2)).1.side
    rw [h0, zero_mul] at this; exact lt_irrefl _ this
  have h1 : 1 < |(x j).1| := lt_of_le_of_ne (one_of C j1) (Ne.symm h1)
  obtain ⟨a, b, ha, hb, hab, xa, xb⟩ := beside C
  have hi : ∀ c, c ≠ l → |(x c).1| = 1 → c = i := fun c hc' xc => by
    by_contra hne
    exact absurd (S.nr j j1 lowj (up j j1 j2) c hc' (by rw [xc]; exact h1)) (not_le.2 (up c hc' hne))
  exact hab ((hi a ha xa).trans (hi b hb xb).symm)

end dead

/-! ## The leader on the middle column: how far one *Look* takes it -/

section break_

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l : Fin n} {d μ : ℝ} {z : ℝ × ℝ}

open MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Service in
/-- **A break from the middle column**, two colours: under the lowest follower `μ` the leader goes sideways, or down to `μ - 6`, or down by `d` or more; and from `μ - 6` or lower it goes sideways.  The first part of the proof follows `SevenOddMate.breaks_low`,
which does not give the distance. -/
theorem homeLeft_break (C : Fix col x y e l) (c2 : (palette col).card = 2) (h0 : (x l).1 = 0) (hS : ¬ Snd col x l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hd0 : 0 < d) (hT : Turn col x l d z)
    (hμ : (∃ j, j ≠ l ∧ (x j).2 = μ) ∧ ∀ j, j ≠ l → μ ≤ (x j).2) : z.1 ≠ 0 ∨ (μ - 6 < (x l).2 ∧ (z.2 = μ - 6 ∨ z.2 ≤ (x l).2 - d)) := by
  have hl := C.hl
  have hH : ∀ H, ¬ SevenOver.HomeX x H := fun H ⟨_, _, b, l', hb, h⟩ => by
    obtain ⟨rfl, rfl⟩ := C.ld hb
    exact h h0
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hTq : tidy n Q = Q := tidy_eq fun q hq b hb hw => by
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    exact absurd hw (C.inn hj b hb)
  have e1 : z.1 = β * t.1 := by rw [hz]; unfold partWay; simp only; rw [h0]; ring
  have e2 : z.2 = (x l).2 + β * t.2 := by rw [hz]; unfold partWay; simp only; ring
  have pos : 0 < β := by
    refine lt_of_le_of_ne b0 fun h => ?_
    rcases hd with hd | hd
    · rw [← h] at hd; norm_num at hd
    · have : z = x l := by rw [hz, ← h]; unfold partWay; simp
      rw [this] at hd
      unfold sqDist at hd
      nlinarith
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact absurd ((SevenOver.homeAt_iff hA).1 hH') (hH _)
  · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW'
    exact absurd ⟨h + (x l).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
      ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hW
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', -, hs⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := (base_odd C.ho).1 hb'
  rcases hs with ⟨⟨c, hcK, hS'⟩, -⟩ | ⟨-, w, hBot, hB⟩
  · refine absurd ⟨c, hcK, ?_⟩ hS
    rw [Length.sight_insert _ hQ rfl] at hS'
    have h := Length.sound_down (-(x l).2) hS'
    have back : ∀ S : GridView m, Length.down (-(x l).2) (Length.down (x l).2 S) = S := fun S => by
      unfold Length.down
      rw [Finset.image_image]
      refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
      show (((q.1.1, q.1.2 - (x l).2 - -(x l).2), q.2) : (ℝ × ℝ) × Fin m) = q
      rw [sub_neg_eq_add, sub_add_cancel]
    rwa [back] at h
  rw [hTq] at hBot
  have hw : (x l).2 + w = μ := by
    obtain ⟨⟨q, hq, -, hqw⟩, hlow⟩ := hBot
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    have hqw : (x j).2 - (x l).2 = w := hqw
    obtain ⟨⟨j', j1, j2⟩, j3⟩ := hμ
    have h1 : w ≤ (x j').2 - (x l).2 := hlow _ (hQ.mem j1) (C.fol j1)
    linarith [j3 j hj]
  have hs1 : outward σ 0 (x l).1 ≠ 0 := by
    unfold outward
    rw [ite_eq_left rfl, ite_eq_left h0]
    rcases hσ with h | h <;> rw [h] <;> norm_num
  unfold BreakAt at hB
  rw [offs_mid, h0, abs_zero, c2] at hB
  push_cast at hB
  have side : ∀ u : ℝ, u ≠ 0 → t.1 = u → z.1 ≠ 0 := fun u hu h => by rw [e1, h]; exact mul_ne_zero pos.ne' hu
  rcases hB with ⟨h, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨h6, ⟨-, ht⟩ | ⟨-, ht⟩⟩⟩
  · norm_num at h
  · exact .inl (side _ (by rw [h0] at hs1; exact mul_ne_zero hs1 (by norm_num : (2 / 5 : ℝ) ≠ 0)) (by rw [ht]; simp only; ring))
  · exact .inl (side _ (by rw [h0] at hs1; exact mul_ne_zero hs1 (by norm_num : (1 / 2 : ℝ) ≠ 0)) (by rw [ht]; simp only; ring))
  · right
    have t2 : t.2 = w - 6 := by rw [ht]; simp only; ring
    have t1 : t.1 = 0 := by rw [ht]
    have hneg : w - 6 < 0 := by linarith [not_le.1 h6]
    refine ⟨by linarith, ?_⟩
    rcases hd with hd | hd
    · left; rw [e2, hd, t2]; linarith
    · right
      unfold sqDist at hd
      rw [e1, e2, t1, t2, h0] at hd
      rw [e2, t2]
      have := mul_neg_of_pos_of_neg pos hneg
      nlinarith

end break_

section middle

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i l a : Fin n} {ρ v μ d : ℝ}

/-- Nobody waits while the leader is on the middle column. -/
theorem homeLeft_nowait (C : Fix col x y e l) (h0 : (x l).1 = 0) : ¬ ∃ h, WaitAt n (Finset.univ.image x) h := fun h => by
  obtain ⟨h, h1, -⟩ := SevenMixed.wait_x.1 h
  have := (h1 0 l C.hl).1
  rw [offs_mid, h0, abs_zero] at this
  norm_num at this

/-- **The lowest follower is `a` or `i`, and it rests**: `μ` is its height. -/
def HomeLeftBot (x y : Fin n → ℝ × ℝ) (l i a : Fin n) (ρ μ : ℝ) : Prop :=
  y a = x a ∧ (ρ - 7 / 20 ≤ (x i).2 ∨ y i = x i) ∧ (∃ j, j ≠ l ∧ (x j).2 = μ) ∧ ∀ j, j ≠ l → μ ≤ (x j).2

/-- One event does not change the lowest follower. -/
theorem HomeLeftBot.step (B : HomeLeftBot x y l i a ρ μ) (S : HomeLeftMid col x y l i a ρ v) (T : HomeLeftTeam col l i a) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h7 : 7 ≤ n) (H : Ev col x y x' y' d) : HomeLeftBot x' y' l i a ρ μ := by
  obtain ⟨b1, b2, ⟨j, j1, j2⟩, b3⟩ := B
  have hv := S.hv
  have ha := S.ca
  rcases H with ⟨rfl, H⟩ | ⟨g, hyg, rfl, hy, hT⟩
  · have ea := H.fix b1
    have hi : ρ - 7 / 20 ≤ (x i).2 → ρ - 7 / 20 ≤ (x' i).2 := fun h => H.ge h (by
      rcases S.ci with h' | h'
      · exact h'.2.2.1
      · linarith [h'.2.1])
    have hb := b3 a T.al
    refine ⟨by rw [ea]; exact b1, b2.imp hi fun h => by rw [H.fix h]; exact h, ⟨j, j1, ?_⟩, fun g g1 => ?_⟩
    · by_cases hja : j = a
      · rw [hja, ea, ← hja]; exact j2
      by_cases hji : j = i
      · rcases b2 with h | h
        · rw [← hji, j2] at h; linarith
        · rw [hji, H.fix h, ← hji]; exact j2
      · obtain ⟨r1, r2, -⟩ := S.rest j j1 hji hja
        linarith
    · by_cases hja : g = a
      · rw [hja, ea]; exact hb
      by_cases hji : g = i
      · rw [hji]
        rcases b2 with h | h
        · linarith [hi h]
        · rw [H.fix h]; exact b3 i T.il
      · obtain ⟨r1, r2, -⟩ := S.rest g g1 hji hja
        linarith [H.ge (r1.trans r2) r1]
  · have hW := homeLeft_nowait C S.mid
    refine ⟨((S.look T C h7 c2 hW hyg hy hT).2 a T.al T.ai).trans b1, ?_, ⟨j, j1, j2⟩, b3⟩
    by_cases hgi : g = i
    · subst hgi
      rcases S.look_i T C h7 c2 hW hT with h | h
      · exact .inr h
      · exact .inl h.1
    · exact b2.imp_right fun h => (hy i (Ne.symm hgi)).trans h

/-- After one *Look* of `a` and one of `i` such a height exists. -/
theorem homeLeft_bot (C : Fix col x y e l) (h1 : y a = x a) (h2 : ρ - 7 / 20 ≤ (x i).2 ∨ y i = x i) : ∃ μ, HomeLeftBot x y l i a ρ μ := by
  obtain ⟨p, hp, -⟩ := SevenSpanOdd.fourth C.hn l l l
  obtain ⟨j, hj, h⟩ := Finset.exists_min_image (Finset.univ.erase l) (fun j => (x j).2) ⟨p, Finset.mem_erase.2 ⟨hp, Finset.mem_univ _⟩⟩
  exact ⟨(x j).2, h1, h2, ⟨j, Finset.ne_of_mem_erase hj, rfl⟩, fun g hg => h g (Finset.mem_erase.2 ⟨hg, Finset.mem_univ _⟩)⟩

/-- **What counts the breaks** on the middle column: the target of the leader is off the column, or at `μ - 6` or lower, or it has come down by `N` steps. -/
def HomeLeftDeep (y : Fin n → ℝ × ℝ) (l : Fin n) (ρ μ d : ℝ) (N : ℕ) : Prop := (y l).1 ≠ 0 ∨ (y l).2 ≤ μ - 6 ∨ (y l).2 ≤ ρ - N * d

/-- One *Look* of the leader brings it one step on. -/
theorem HomeLeftDeep.look {N : ℕ} (D : HomeLeftDeep y l ρ μ d N) (B : HomeLeftBot x y l i a ρ μ) (S : HomeLeftMid col x y l i a ρ v) (T : HomeLeftTeam col l i a) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h7 : 7 ≤ n) (hd : 0 < d) (hyl : y l = x l)
    (hT : Turn col x l d (y' l)) : HomeLeftDeep y' l ρ μ d (N + 1) ∧ ((y l).2 ≤ μ - 6 → (y' l).1 ≠ 0) := by
  have hW := homeLeft_nowait C S.mid
  have hB := homeLeft_break C c2 S.mid (S.look_l T C h7 hW hT).2 hW hd hT B.2.2
  unfold HomeLeftDeep at D ⊢
  rw [hyl] at D ⊢
  refine ⟨hB.imp_right fun ⟨h1, h⟩ => h.imp (fun h => h.le) fun h => ?_, fun h => hB.resolve_right fun h' => absurd h (not_le.2 h'.1)⟩
  have := (D.resolve_left (not_not.2 S.mid)).resolve_left (not_le.2 h1)
  push_cast; linarith

theorem HomeLeftDeep.mono {N : ℕ} (D : HomeLeftDeep y l ρ μ d (N + 1)) (hd : 0 < d) : HomeLeftDeep y l ρ μ d N :=
  D.imp_right (Or.imp_right fun h => by push_cast at h; linarith)

end middle

/-! ## The count -/

section count

variable {n m : ℕ} {col : Fin n → Fin m} {x y : ℕ → Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i a : Fin n} {ρ v μ d : ℝ} {b T K u s : ℕ} {E : ℕ → ℕ → ℕ → Prop}

/-- **What the count needs of a run**, as `SevenOddLevel.LevRun`: it is not over and never at rest near the row, and the end is known within `K` epochs from a final phase of the account `HomeLeftAcc`. -/
structure HomeLeftRun (col : Fin n → Fin m) (x y : ℕ → Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l i a : Fin n) (ρ d : ℝ) (b T K : ℕ) (E : ℕ → ℕ → ℕ → Prop) : Prop where
  pos : 0 < d
  c2 : (palette col).card = 2
  h33 : 33 ≤ n
  tm : HomeLeftTeam col l i a
  fx : ∀ t, b ≤ t → Fix col (x t) (y t) e l
  ev : ∀ t, b ≤ t → Ev col (x t) (y t) (x (t + 1)) (y (t + 1)) d
  go : ∀ t, b ≤ t → t ≤ T → LevBd (x t) (y t) l ρ → ((∃ h, WaitAt n (Finset.univ.image (x t)) h) → Settled (x t) (y t)) → y t ≠ x t ∧ ¬ ∃ h, WaitAt n (Finset.univ.image (x t)) h
  en : ∀ t, b ≤ t → t ≤ T → HomeLeftAcc col (x t) (y t) e l a ρ → LastPhase col (x t) l → ¬ E K t T
  two : 2 ≤ K
  ad : ∀ p {q s t}, E (p + q) s t → ∃ u, E p s u ∧ E q u t
  le : ∀ {p s t}, E p s t → s ≤ t
  er : ∀ {p s s' t}, s' ≤ s → E p s t → E p s' t
  fe : ∀ {p q s t}, E p s t → q ≤ p → E q s t
  lk : ∀ {s t}, b ≤ s → E 1 s t → ∀ i, ∃ p, s ≤ p ∧ p < t ∧ y p i = x p i ∧ Turn col (x p) i d (y (p + 1) i)

/-- The bounds of the account, and a complete break is settled. -/
theorem homeLeft_bd {x y w : Fin n → ℝ × ℝ} (A : HomeLeftAcc col x w e l a ρ) (C : Fix col x w e l) (hw : ∀ j, j ≠ i → w j = y j) (hi : i ≠ l) (h1 : ρ - 13 / 5 ≤ (y i).2 ∧ (y i).2 ≤ ρ) : LevBd x y l ρ ∧ ((∃ h, WaitAt n (Finset.univ.image x) h) → Settled x y) := by
  obtain ⟨⟨V, P, q, k, I, -⟩, -, d⟩ := A
  have hl := hw l hi.symm
  have hρ := I.top C
  have hv := I.lv
  have fo : ∀ j, j ≠ l → (ρ - 13 / 5 ≤ (x j).2 ∧ (x j).2 ≤ ρ) ∧ ρ - 13 / 5 ≤ (y j).2 ∧ (y j).2 ≤ ρ := fun j hj => by
    obtain ⟨f1, f2, f3⟩ := I.fo j hj
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    by_cases h : j = i
    · rw [h]; exact h1
    · rw [hw j h] at f1 f2; constructor <;> linarith
  refine ⟨⟨by rw [← hl]; exact d, by rw [← hl]; exact I.xl, fo⟩, fun h => ?_⟩
  exact lev_wait I C (fun _ _ => rfl) rfl (fun _ _ h => h) h (fun j hj => (fo j hj).2.1) hl.symm

theorem HomeLeftAcc.bd {x y : Fin n → ℝ × ℝ} (A : HomeLeftAcc col x y e l a ρ) (C : Fix col x y e l) (hi : i ≠ l) : LevBd x y l ρ ∧ ((∃ h, WaitAt n (Finset.univ.image x) h) → Settled x y) := by
  refine homeLeft_bd A C (fun _ _ => rfl) hi ?_
  obtain ⟨⟨V, P, q, k, I, -⟩, -⟩ := A
  obtain ⟨f1, f2, f3⟩ := I.fo i hi
  have := I.top C
  have := I.lv
  constructor <;> linarith

theorem HomeLeftRise.bd {x y : Fin n → ℝ × ℝ} (R : HomeLeftRise col x y e l i a ρ) (C : Fix col x y e l) (hi : i ≠ l) : LevBd x y l ρ ∧ ((∃ h, WaitAt n (Finset.univ.image x) h) → Settled x y) :=
  homeLeft_bd R.acc (LevSt.fix C (fun j hj => Function.update_of_ne hj _ _) (by rw [Function.update_self]) hi) (fun j hj => Function.update_of_ne hj _ _) hi ⟨by linarith [R.lo, R.up], R.hi⟩

namespace HomeLeftRun

variable (H : HomeLeftRun col x y e l i a ρ d b T K E)
include H

/-- A robot that rests stays at rest until it gets a new target. -/
theorem idle {j : Fin n} {t : ℕ} (ht : b ≤ t) (h : y t j = x t j) (h' : y (t + 1) j = y t j) : y (t + 1) j = x (t + 1) j := by
  rcases H.ev t ht with ⟨-, h1⟩ | ⟨g, -, h1, -⟩
  · rw [h', h1.fix h, h]
  · rw [h', h1, h]

/-- **The dead state ends** within two epochs. -/
theorem dead (hu : b ≤ u) (D : LevDead col (x u) (y u) e l i ρ) (hE : E 2 u T) : False := by
  have go : ∀ t, u ≤ t → t ≤ T → LevDead col (x t) (y t) e l i ρ → y t ≠ x t ∧ ¬ ∃ h, WaitAt n (Finset.univ.image (x t)) h := fun t h1 h2 D =>
    H.go t (by omega) h2 ⟨D.lo, D.foll (H.fx t (by omega)) H.tm.il⟩ (D.settled (H.fx t (by omega)) H.tm.il)
  have st := fun t (h1 : u ≤ t) (h2 : t < T) (D : LevDead col (x t) (y t) e l i ρ) =>
    homeLeft_dead D H.tm (H.fx t (by omega)) (H.fx (t + 1) (by omega)) H.c2 (by have := H.h33; omega) H.pos (go t h1 h2.le D).2 (H.ev t (by omega))
  have at_ := persist (T := T) (P := fun t => LevDead col (x t) (y t) e l i ρ) D fun t h1 h2 D => (st t h1 h2 D).1
  obtain ⟨c, e1, e2⟩ := H.ad 1 (q := 1) hE
  have l1 := H.le e1
  have l2 := H.le e2
  obtain ⟨p, p1, p2, p3, -⟩ := H.lk (hu.trans l1) e2 l
  refine (go p (by omega) p2.le (at_ p (by omega) p2.le)).1 (funext fun j => ?_)
  by_cases hj : j = l
  · rw [hj]; exact p3
  · obtain ⟨p', q1, q2, q3, -⟩ := H.lk hu e1 j
    exact persist (T := T) (P := fun t => y t j = x t j) q3 (fun t h1 h2 h => H.idle (by omega) h ((st t (by omega) h2 (at_ t (by omega) h2.le)).2 j hj)) p (by omega) p2.le

/-- **The account ends**: the count of `SevenOddReach` to the final phase, and `en`. -/
theorem acc (hu : b ≤ u) (A : HomeLeftAcc col (x u) (y u) e l a ρ) (hE : E (SevenOddReach.steps n d + K) u T) : False := by
  obtain ⟨v, e1, e2⟩ := H.ad _ hE
  have l1 := H.le e1
  have l2 := H.le e2
  have go : ∀ t, u ≤ t → t ≤ T → HomeLeftAcc col (x t) (y t) e l a ρ → y t ≠ x t ∧ ¬ ∃ h, WaitAt n (Finset.univ.image (x t)) h := fun t h1 h2 A => by
    obtain ⟨h3, h4⟩ := A.bd (H.fx t (by omega)) H.tm.il
    exact H.go t (by omega) h2 h3 h4
  have nl : ∀ t, u ≤ t → t ≤ v → HomeLeftAcc col (x t) (y t) e l a ρ → ¬ LastPhase col (x t) l := fun t h1 h2 A hL => H.en t (by omega) (by omega) A hL (H.er h2 e2)
  have at_ := persist (T := v) (P := fun t => HomeLeftAcc col (x t) (y t) e l a ρ) A fun t h1 h2 A =>
    A.step (H.fx t (by omega)) (H.fx (t + 1) (by omega)) H.c2 (go t h1 (by omega) A).2 (nl t h1 h2.le A) (H.ev t (by omega))
  refine SevenOddReach.Tr.ends (col := col) (x := x) (y := y) (e := e) (l := l) (ρ := ρ) (d := d) (E := E) (a := u) (T := v) (A := fun R x y => ∃ V P q k, StopAcc col x y e l R V P q k)
    ⟨H.pos, stop_sys H.c2, H.c2.le.trans (by norm_num), fun t h => H.fx t (hu.trans h), fun t h => H.ev t (hu.trans h), fun t h1 h2 => ?_, fun t h1 h2 => nl t h1 h2 (at_ t h1 h2),
      fun t h1 h2 => (go t h1 (by omega) (at_ t h1 h2)).2, fun t h1 h2 => (go t h1 (by omega) (at_ t h1 h2)).1, H.ad, H.le, H.er, fun h1 h i => ?_⟩ l1 e1
  · obtain ⟨⟨V, P, q, k, I, -⟩, -⟩ := at_ t h1 h2
    exact ⟨V, P, q, k, I⟩
  · obtain ⟨p, p1, p2, p3, -⟩ := H.lk (hu.trans h1) h i
    exact ⟨p, p1, p2, p3⟩

/-- **While `i` rises**: within one epoch it comes to its target, or the state is dead. -/
theorem rise (hu : b ≤ u) (R : HomeLeftRise col (x u) (y u) e l i a ρ) (hE : E (1 + (SevenOddReach.steps n d + K)) u T) : False := by
  obtain ⟨v, e1, e2⟩ := H.ad _ hE
  have l2 := H.le e2
  obtain ⟨p, p1, p2, p3, -⟩ := H.lk hu e1 i
  have := persist (T := p) (P := fun t => HomeLeftRise col (x t) (y t) e l i a ρ) R (fun t h1 h2 R => by
    have go : ¬ ∃ h, WaitAt n (Finset.univ.image (x t)) h := by
      obtain ⟨h3, h4⟩ := R.bd (H.fx t (by omega)) H.tm.il
      exact (H.go t (by omega) (by omega) h3 h4).2
    rcases R.step H.tm (H.fx t (by omega)) (H.fx (t + 1) (by omega)) H.c2 go (H.ev t (by omega)) with D | R | A
    · exact (H.dead (by omega) D (H.er (by omega) (H.fe e2 (by have := H.two; omega)))).elim
    · exact R
    · exact (H.acc (by omega) A (H.er (by omega) e2)).elim) p p1 le_rfl
  have h := this.up
  rw [p3] at h; exact lt_irrefl _ h

/-- **The leader leaves the middle column** within `N + 3` epochs, if `N * d > 43/5`. -/
theorem mid {N T₁ : ℕ} (hN : 43 / 5 < N * d) (hs : b ≤ s) (S : HomeLeftMid col (x s) (y s) l i a ρ v) (hE : E (1 + (N + (1 + 1))) s T₁) :
    ∃ u, s ≤ u ∧ u < T₁ ∧ HomeLeftMid col (x u) (y u) l i a ρ v ∧ (x (u + 1) l).1 ≠ 0 := by
  by_contra hc
  push Not at hc
  have h7 : 7 ≤ n := by have := H.h33; omega
  have T' := H.tm
  have st : ∀ t, s ≤ t → t < T₁ → HomeLeftMid col (x t) (y t) l i a ρ v → HomeLeftMid col (x (t + 1)) (y (t + 1)) l i a ρ v := fun t h1 h2 S => by
    have h0 := hc t h1 h2 S
    have C := H.fx t (by omega)
    have C' := H.fx (t + 1) (by omega)
    rcases H.ev t (by omega) with ⟨h3, h4⟩ | ⟨g, h3, h4, h5, h6⟩
    · rw [h3] at C' ⊢; exact S.move T' C h4 C' h0
    · rw [h4]; exact (S.look T' C h7 H.c2 (homeLeft_nowait C S.mid) h3 h5 h6).1
  have at_ := persist (T := T₁) (P := fun t => HomeLeftMid col (x t) (y t) l i a ρ v) S st
  obtain ⟨u₁, e1, hE⟩ := H.ad 1 hE
  obtain ⟨u₂, e2, hE⟩ := H.ad N hE
  obtain ⟨u₃, e3, e4⟩ := H.ad 1 (q := 1) hE
  have l1 := H.le e1
  have l2 := H.le e2
  have l3 := H.le e3
  have l4 := H.le e4
  -- `a` rests, and `i` rests or is high
  have ra : y u₁ a = x u₁ a := by
    obtain ⟨p, p1, p2, p3, -⟩ := H.lk hs e1 a
    refine persist (T := u₁) (P := fun t => y t a = x t a) p3 (fun t h1 h2 h => H.idle (by omega) h ?_) u₁ p2.le le_rfl
    rcases H.ev t (by omega) with ⟨h3, -⟩ | ⟨g, h3, -, h5, h6⟩
    · rw [h3]
    · have C := H.fx t (by omega)
      have S := at_ t (by omega) (by omega)
      exact (S.look T' C h7 H.c2 (homeLeft_nowait C S.mid) h3 h5 h6).2 a T'.al T'.ai
  have ri : ρ - 7 / 20 ≤ (x u₁ i).2 ∨ y u₁ i = x u₁ i := by
    obtain ⟨p, p1, p2, p3, -⟩ := H.lk hs e1 i
    refine persist (T := u₁) (P := fun t => ρ - 7 / 20 ≤ (x t i).2 ∨ y t i = x t i) (.inr p3) (fun t h1 h2 h => ?_) u₁ p2.le le_rfl
    have S := at_ t (by omega) (by omega)
    have C := H.fx t (by omega)
    have hv := S.hv
    rcases H.ev t (by omega) with ⟨h3, h4⟩ | ⟨g, h3, h4, h5, h6⟩
    · rcases h with h | h
      · refine .inl (h4.ge h ?_)
        rcases S.ci with h' | h'
        · exact h'.2.2.1
        · linarith [h'.2.1]
      · exact .inr (H.idle (by omega) h (by rw [h3]))
    · rw [h4]
      by_cases hgi : g = i
      · subst hgi
        rcases S.look_i T' C h7 H.c2 (homeLeft_nowait C S.mid) h6 with h | h
        · exact .inr h
        · exact .inl h.1
      · exact h.imp_right fun h => (h5 i (Ne.symm hgi)).trans h
  obtain ⟨μ, B⟩ := homeLeft_bot (H.fx u₁ (by omega)) ra ri
  have bot := persist (T := T₁) (P := fun t => HomeLeftBot (x t) (y t) l i a ρ μ) B fun t h1 h2 B => B.step (at_ t (by omega) h2.le) T' (H.fx t (by omega)) H.c2 h7 (H.ev t (by omega))
  -- one event: the target of the leader stays, or it looks
  have new : ∀ t, u₁ ≤ t → t < T₁ → y (t + 1) l = y t l ∨ (y t l = x t l ∧ Turn col (x t) l d (y (t + 1) l)) := fun t h1 h2 => by
    rcases H.ev t (by omega) with ⟨h3, -⟩ | ⟨g, h3, -, h5, h6⟩
    · exact .inl (by rw [h3])
    · by_cases hg : g = l
      · subst hg; exact .inr ⟨h3, h6⟩
      · exact .inl (h5 l (Ne.symm hg))
  have lk : ∀ {N t}, u₁ ≤ t → t < T₁ → HomeLeftDeep (y t) l ρ μ d N → y t l = x t l → Turn col (x t) l d (y (t + 1) l) → HomeLeftDeep (y (t + 1)) l ρ μ d (N + 1) ∧ ((y t l).2 ≤ μ - 6 → (y (t + 1) l).1 ≠ 0) := fun {N t} h1 h2 D h3 h4 =>
    D.look (bot t h1 h2.le) (at_ t (by omega) h2.le) T' (H.fx t (by omega)) H.c2 h7 H.pos h3 h4
  have keep : ∀ {N p}, u₁ ≤ p → HomeLeftDeep (y p) l ρ μ d N → ∀ t, p ≤ t → t ≤ T₁ → HomeLeftDeep (y t) l ρ μ d N := fun {N p} hp D => persist (P := fun t => HomeLeftDeep (y t) l ρ μ d N) D fun t h1 h2 D => by
    rcases new t (by omega) h2 with h | ⟨h3, h4⟩
    · unfold HomeLeftDeep; rw [h]; exact D
    · exact (lk (by omega) h2 D h3 h4).1.mono H.pos
  have down : ∀ N {t}, E N u₁ t → t ≤ T₁ → HomeLeftDeep (y t) l ρ μ d N := fun N => by
    induction N with
    | zero => exact fun {t} h ht => keep le_rfl (.inr (.inr (by push_cast; linarith [(at_ u₁ l1 (by omega)).xl.2]))) t (H.le h) ht
    | succ N ih =>
      intro t h ht
      obtain ⟨t', f1, f2⟩ := H.ad N h
      have m1 := H.le f1
      have m2 := H.le f2
      obtain ⟨p, p1, p2, p3, p4⟩ := H.lk (by omega) f2 l
      exact keep (p := p + 1) (by omega) (lk (by omega) (by omega) (keep m1 (ih f1 (by omega)) p p1 (by omega)) p3 p4).1 t p2 ht
  have D2 := down N e2 (by omega)
  have off : ∀ {t}, u₁ ≤ t → t ≤ T₁ → y t l = x t l → (y t l).1 = 0 := fun h1 h2 h => by rw [h]; exact (at_ _ (by omega) h2).mid
  have q2 : (y u₂ l).1 ≠ 0 ∨ (y u₂ l).2 ≤ μ - 6 := D2.imp_right fun h => h.resolve_right fun h => by linarith [(at_ u₂ (by omega) (by omega)).deep.2]
  have k2 := persist (T := T₁) (P := fun t => (y t l).1 ≠ 0 ∨ (y t l).2 ≤ μ - 6) q2 fun t h1 h2 h => by
    rcases new t (by omega) h2 with h' | ⟨h3, h4⟩
    · rw [h']; exact h
    · exact .inl ((lk (by omega) h2 (keep l2 D2 t h1 h2.le) h3 h4).2 (h.resolve_left (not_not.2 (off (by omega) h2.le h3))))
  obtain ⟨p, p1, p2, p3, p4⟩ := H.lk (by omega) e3 l
  have q3 := (lk (by omega) (by omega) (keep l2 D2 p p1 (by omega)) p3 p4).2 ((k2 p p1 (by omega)).resolve_left (not_not.2 (off (by omega) (by omega) p3)))
  have k3 := persist (T := T₁) (P := fun t => (y t l).1 ≠ 0) q3 fun t h1 h2 h => by
    rcases new t (by omega) h2 with h' | ⟨h3, -⟩
    · rw [h']; exact h
    · exact absurd (off (by omega) h2.le h3) h
  obtain ⟨p', r1, r2, r3, -⟩ := H.lk (by omega) e4 l
  exact k3 p' (by omega) r2.le (off (by omega) r2.le r3)

/-- **From the state on the middle column the run ends.** -/
theorem ends {N : ℕ} (hN : 43 / 5 < N * d) (hs : b ≤ s) (S : HomeLeftMid col (x s) (y s) l i a ρ v) (hE : E ((1 + (N + (1 + 1))) + (1 + (SevenOddReach.steps n d + K))) s T) : False := by
  obtain ⟨v', e1, e2⟩ := H.ad _ hE
  have l1 := H.le e1
  have l2 := H.le e2
  by_cases hc : ∃ u, s ≤ u ∧ u < v' ∧ HomeLeftMid col (x u) (y u) l i a ρ v ∧ (x (u + 1) l).1 ≠ 0
  · obtain ⟨u, u1, u2, S', h0⟩ := hc
    have C := H.fx u (by omega)
    have C' := H.fx (u + 1) (by omega)
    rcases H.ev u (by omega) with ⟨h3, h4⟩ | ⟨g, -, h4, -⟩
    · rw [h3] at C'
      rcases S'.leave H.tm C H.c2 H.h33 h4 C' h0 with A | R
      · exact H.acc (u := u + 1) (by omega) (by rw [h3]; exact A) (H.er u2 (H.fe e2 (by omega)))
      · exact H.rise (u := u + 1) (by omega) (by rw [h3]; exact R) (H.er u2 e2)
    · rw [h4] at h0; exact h0 S'.mid
  · exact hc (H.mid hN hs S e1)

end HomeLeftRun

end count

/-! ## The first final phase -/

section first

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i l q j₀ : Fin n} {ρ V M : ℝ} {k : ℕ} {P : Finset (Fin n)}

/-- **The state `HomecomingLeft` has everything that the argument needs**: if at a first pattern of all followers but `i` an unpaid follower `j₀` of the pattern has an old target, then the team is `HomeLeftTeam` and the state is `HomeLeftMid`. -/
theorem homeLeft_first (T : ∀ i, ∃ p g, p ≠ l ∧ p ≠ i ∧ g ≠ l ∧ g ≠ i ∧ rr col p ≠ rr col g) (I : StopAcc col x y e l ρ V P q k) (W : ElevenStrict col x y l V q) (S : Sides col x y l ρ) (C : Fix col x y e l) (c2 : (palette col).card = 2) (h0 : (x l).1 = 0)
    (deep : ρ - 43 / 5 ≤ (x l).2 ∧ ρ - 43 / 5 ≤ (y l).2) (hP : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) (a1 : j₀ ≠ l) (a2 : j₀ ≠ i) (a3 : j₀ ∉ P) (a4 : ρ - 1 / 10 ≤ (y j₀).2) :
    ∃ a v, HomeLeftTeam col l i a ∧ HomeLeftMid col x y l i a ρ v := by
  have hr := rr_one col
  have hlv := I.lv
  have hρ := I.top C
  obtain ⟨ql, h⟩ := homecoming_rest (T i) I S C c2 h0 hP
  obtain ⟨a, L⟩ := h.resolve_left fun h => by
    obtain ⟨d1, d2⟩ := h j₀ a1 a2 a3
    rw [d1, d2, row_eq] at a4
    linarith [hr j₀]
  obtain ⟨il, two⟩ := L.pair c2 T
  have TT : HomeLeftTeam col l i a := ⟨il, L.ne.1, L.ne.2, (two i il).2 (.inr rfl), L.last, fun j j1 j2 j3 => L.first j j1 j2 j3⟩
  obtain ⟨ca, cr⟩ := L.call
  have hja : j₀ ≠ a := fun h => by rw [← h] at ca; linarith
  obtain ⟨m1, m2⟩ := hP.1 j₀ ⟨a1, a2⟩
  rw [TT.one ⟨a1, a2, hja⟩] at m1 m2
  obtain ⟨-, f2, -⟩ := I.fo j₀ a1
  have l0 := L.low j₀ a1
  -- a follower that is called and above its row is `a`
  have only : ∀ j, j ≠ l → j ≠ a → ¬ Cl col x y ρ j := fun j j1 j2 h => by
    by_cases hj : |(x j).1| = 1
    · refine (S.two a j L.ne.1 j1 L.call h L.near ?_).off h0
      exact (abs_eq_abs.1 (hj.trans L.near.symm)).resolve_left fun h => j2 (same_col C.hc (C.inn j1) (C.inn L.ne.1) h)
    · have := S.nr j j1 h a L.ne.1 (by rw [L.near]; exact lt_of_le_of_ne (one_of C j1) (Ne.symm hj))
      linarith
  have hv : ∀ j, j ≠ l → (x j).2 ≤ min V (ρ - 1 / 12) := fun j hj => le_min (I.fo j hj).2.2 (L.low j hj)
  have v1 : min V (ρ - 1 / 12) ≤ V := min_le_left _ _
  have h05 : |(x l).1| ≤ 2 / 5 := by rw [h0, abs_zero]; norm_num
  have nq : ∀ j, j ≠ l → j ≠ q := fun j hj => by rw [ql]; exact hj
  refine ⟨a, min V (ρ - 1 / 12), TT, ⟨⟨le_min hlv (by linarith), min_le_right _ _⟩, h0, I.xl, deep, fun hy => ?_, (I.bk (.inl h05)).imp_right (Or.imp_left fun ⟨h1, j, j1, j2⟩ => ⟨h1, j, j1, (I.fo j j1).2.1, j2⟩), fun j j1 j2 j3 => ⟨?_, (I.fo j j1).2.1, hv j j1⟩, L.near, ⟨?_, (I.fo a L.ne.1).2.1, ?_⟩, ?_⟩⟩
  · rcases I.ld with ⟨-, h | ⟨g, hg, t, t', t0, t1, t0', t1', h1, h2, -⟩ | h | h⟩ | ⟨h, -⟩
    · exact absurd h0 h.1
    · obtain ⟨-, -, -, c4, -⟩ := C.facts (p := signalFor col x 0 V g) (Ξ := V) hg (rk_pos (mem_palette col g)) (rk_le _ _) rfl
      have q4 : (x l).1 = t * (signalFor col x 0 V g).1 := by rw [h1]; unfold onWay; simp only; ring
      have t00 : t = 0 := (mul_eq_zero.1 (q4.symm.trans h0)).resolve_right c4
      have hx : (x l).2 = V := by rw [h1, t00, onWay_zero]
      rw [hx]; exact (C.ray hg t0' t1' h2).2.2.1
    · exact h.2.1
    · have := h.2.2.1
      rw [h0, abs_zero] at this
      exact absurd (abs_nonpos_iff.1 this) hy
    · exact absurd ql h
  · by_contra hc
    refine only j j1 j3 ⟨not_le.1 hc, ?_⟩
    rw [row_eq, TT.one ⟨j1, j2, j3⟩]
    have := (hP.1 j ⟨j1, j2⟩).1
    rw [TT.one ⟨j1, j2, j3⟩] at this
    linarith
  · have := (hP.1 a L.ne).2
    rw [TT.a2] at this; linarith
  · rcases W a L.ne.1 (nq a L.ne.1) with h | h
    · linarith
    · have := h.2
      rw [row_eq, TT.a2] at this
      rw [row_eq, TT.a2] at cr
      linarith
  · by_cases hc : ρ - 1 / 10 ≤ (y i).2
    · obtain ⟨-, g2, -⟩ := I.fo i il
      exact .inl ⟨by linarith, hv i il, by linarith, g2.trans (hv i il)⟩
    · right
      obtain ⟨g1, g2, -⟩ := I.fo i il
      have hrow : (x i).2 ≤ rowOf col ρ i := not_lt.1 fun h => only i il L.ne.2.symm ⟨not_le.1 hc, h⟩
      rw [row_eq, TT.i2] at hrow
      refine ⟨g2, by linarith, by linarith, fun h => ?_⟩
      rcases W i il (nq i il) with h' | h'
      · linarith
      · rw [← h, h'.1]

end first

/-! ## Every run after an `Entry` -/

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ V M : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l i q : Fin w.1.n} {s t₀ t₁ t T k : ℕ} {P : Finset (Fin w.1.n)}

/-- **A final phase in which all unpaid followers of the pattern rest on their rows**: the run ends (the last part of `SevenOddHomecoming.homecoming_last_ends`). -/
theorem homeLeft_fin (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h11 : 11 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2) (hEn : Entry r α c s) (ht : s ≤ t)
    (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (I : StopAcc w.1.col (plc r α c t) (tgt r α c t) e l ρ V P q k) (W : ElevenStrict w.1.col (plc r α c t) (tgt r α c t) l V q) (D : Md (plc r α c t) (tgt r α c t) l ρ V P)
    (h0 : (plc r α c t l).1 = 0) (hP : Pat w.1.col (plc r α c t) (fun j => j ≠ l ∧ j ≠ i) M) (ql : q = l) (all : ∀ j, j ≠ l → j ≠ i → j ∉ P → Dn w.1.col (plc r α c t) (tgt r α c t) V j)
    (hE : r.EpochsBetween (7 + (2 + SevenOddEqual.time w.1.n (δ / α))) t T) : ∃ Y, Soon r α c Y t T := by
  have hF : ElevenFree l P := ⟨by omega, fun Q hQ => eleven_dear c2 C h11 I.nl (by linarith [I.lv, I.pay]) Q hQ⟩
  have hFr := p2_frame δ hδ _ r hr (by omega : 5 ≤ w.1.n) h2 α c s hEn.framed t ht
  have key : ElevenLow w.1.col (plc r α c t) (tgt r α c t) l V P ∨ ElevenUp w.1.col (plc r α c t) (tgt r α c t) l i V P ∨ SevenOddHeld.In w.1.col (plc r α c t) (tgt r α c t) l V (fun j => j ≠ l) := by
    clear hE
    exact eleven_final_of ⟨ql, eleven_rows_of C hF hP all, all⟩ I D W C c2 h0 hP
  exact eleven_ends_of hδ hr ho (by omega) h2 c2 hFr C hF key (fun _ _ _ hN G S => elevenOne_low_end hN G hF c2 S) hE

/-- The number of epochs from the first final phase to the end, for the least step `d` in grid units. -/
def homeLeftTime (n : ℕ) (d : ℝ) : ℕ := (1 + ((⌊43 / 5 / d⌋₊ + 1) + (1 + 1))) + (1 + (SevenOddReach.steps n d + (7 + (2 + SevenOddEqual.time n d))))

/-- **From the first `LastPhase` the run ends**, for every odd `n ≥ 33`, two colours and two ranks among the followers without any one (`hT`). -/
theorem homeLeft_last_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h33 : 33 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2)
    (hT : ∀ i, ∃ p g, p ≠ l ∧ p ≠ i ∧ g ≠ l ∧ g ≠ i ∧ rr w.1.col p ≠ rr w.1.col g)
    (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀) (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t)
    (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hL : LastPhase w.1.col (plc r α c t) l)
    (hE : r.EpochsBetween (homeLeftTime w.1.n (δ / α)) t T) : ∃ Y, Soon r α c Y t T := by
  have hn : 5 ≤ w.1.n := by omega
  obtain ⟨e, H⟩ := homecoming_account hδ hr ho hn h2 c2 hEn hl hs hD
  obtain ⟨hα, e', he⟩ := id hEn.framed
  have sy : ∀ t ≥ s, SevenReturns.Stay r α c e' t := SevenReturns.stay_run hr hn h2 ⟨hα, he⟩
  have ev : ∀ t, t₀ ≤ t → Ev w.1.col (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) (tgt r α c (t + 1)) (δ / α) := fun t h => event hδ hr hn h2 (sy t (hs.trans h))
  have deep : ∀ u, t₀ ≤ u → u ≤ t → ρ - 43 / 5 ≤ (plc r α c u l).2 ∧ ρ - 43 / 5 ≤ (tgt r α c u l).2 := by
    refine persist (T := t) (P := fun u => ρ - 43 / 5 ≤ (plc r α c u l).2 ∧ ρ - 43 / 5 ≤ (tgt r α c u l).2) ?_ fun u hu hu' ⟨b1, b2⟩ => ?_
    · obtain ⟨d1, d2⟩ := hD.1.lead l (H t₀ le_rfl).1.hl
      have d1 : (plc r α c t₀ l).2 = ρ := d1
      have d2 : (tgt r α c t₀ l).2 = ρ := d2
      rw [d1, d2]; constructor <;> linarith
    · obtain ⟨n1, n2⟩ := hno u hu hu'
      obtain ⟨C, ⟨u', u1, u2, h⟩ | ⟨-, V, P, q, k, I, -⟩⟩ := H u hu
      · exact absurd h (not_or.2 (hno u' u1 (by omega)))
      rcases ev u hu with ⟨g1, g2⟩ | ⟨i, g1, g2, g3, g4⟩
      · rw [g1]; exact ⟨g2.ge b1 b2, b2⟩
      · rw [g2]
        refine ⟨b1, ?_⟩
        by_cases hi : i = l
        · subst hi
          exact stop_deep (fun j hj => by obtain ⟨f1, f2, -⟩ := I.fo j hj; linarith [I.lv]) C c2 n2 (fun hW => n1 (.inr (.inl (I.settled C hW)))) g4 b1
        · rw [g3 l (Ne.symm hi)]; exact b2
  obtain ⟨C, ⟨u, u1, u2, h⟩ | ⟨S, V, P, q, k, I, W, D⟩⟩ := H t ht
  · exact absurd h (not_or.2 (hno u u1 u2))
  obtain ⟨h0, i, M, hP⟩ := hL
  by_cases hj : ∃ j, j ≠ l ∧ j ≠ i ∧ j ∉ P ∧ ρ - 1 / 10 ≤ (tgt r α c t j).2
  swap
  · have ql := level_mid I h0
    exact homeLeft_fin hδ hr ho (by omega) h2 c2 hEn (hs.trans ht) C I W D h0 hP ql (fun j j1 j2 j3 => (I.gd j j1 (by rw [ql]; exact j1) j3).resolve_left fun h => hj ⟨j, j1, j2, j3, h⟩)
      (epochs_fewer hE (by unfold homeLeftTime; omega))
  obtain ⟨j₀, a1, a2, a3, a4⟩ := hj
  obtain ⟨a, v, TT, S₀⟩ := homeLeft_first hT I W S C c2 h0 (deep t ht le_rfl) hP a1 a2 a3 a4
  by_contra hN
  push Not at hN
  have hd : 0 < δ / α := div_pos hδ hα
  have R : HomeLeftRun w.1.col (plc r α c) (tgt r α c) e l i a ρ (δ / α) t T (7 + (2 + SevenOddEqual.time w.1.n (δ / α))) (fun k s t => r.EpochsBetween k s t) := by
    refine ⟨hd, c2, h33, TT, fun u hu => (H u (ht.trans hu)).1, fun u hu => ev u (ht.trans hu), fun u u1 u2 B hW => ?_, fun u u1 u2 A hL hE => ?_, by omega, fun p => epochs_add p, epochs_le, fun h h' => epochs_earlier h h', fun h h' => epochs_fewer h h',
      fun {u v} hu h i => ?_⟩
    · have near : NearRow r α (ρ * α) u := by
        have kk : ((palette w.1.col).card : ℝ) = 2 := by exact_mod_cast c2
        refine SevenOddEnter.near_of_close (c := c) hα fun i => ?_
        change |(plc r α c u i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c u i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
        rw [kk]
        obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5⟩ := B
        by_cases hi : i = l
        · rw [hi]; constructor <;> rw [abs_le] <;> constructor <;> linarith
        · obtain ⟨⟨f1, f2⟩, f3, f4⟩ := b5 i hi
          constructor <;> rw [abs_le] <;> constructor <;> linarith
      exact ⟨fun h => hN _ ⟨u, u1, u2, .inr (SevenOddEnter.rests_of_units (c := c) ho hα h), near⟩, fun h => hN _ ⟨u, u1, u2, .inl (.inr (.inl (hW h))), near⟩⟩
    · obtain ⟨⟨V, P, q, k, I, W, D⟩, S, -⟩ := A
      obtain ⟨h0, i', M, hP⟩ := hL
      have C := (H u (ht.trans u1)).1
      obtain ⟨ql, all⟩ := homeLeft_rest S (hT i') I C h0 hP
      obtain ⟨Y, u', g1, g2, h⟩ := homeLeft_fin hδ hr ho (by omega) h2 c2 hEn (hs.trans (ht.trans u1)) C I W D h0 hP ql all hE
      exact hN Y ⟨u', u1.trans g1, g2, h⟩
    · obtain ⟨p, p1, p2, p3⟩ := SevenQuiet.looks_in h i
      exact ⟨p, p1, p2, SevenOddHeld.look_turn hδ hr hn h2 (sy p (by omega)) p3⟩
  refine R.ends (N := ⌊43 / 5 / (δ / α)⌋₊ + 1) ?_ le_rfl S₀ hE
  have := Nat.lt_floor_add_one (43 / 5 / (δ / α))
  rw [div_lt_iff₀ hd] at this
  push_cast; exact this

/-- **From `HomecomingLeft` at the first final phase the run ends.** -/
theorem homeLeft_ends {a : Fin w.1.n} (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h33 : 33 ≤ w.1.n) (c2 : (palette w.1.col).card = 2) (hm : ElevenMates w l)
    (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀) (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t)
    (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hL : LastPhase w.1.col (plc r α c t) l)
    (_h : HomecomingLeft w.1.col (plc r α c t) (tgt r α c t) l i a ρ) (hE : r.EpochsBetween (homeLeftTime w.1.n (δ / α)) t T) : ∃ Y, Soon r α c Y t T := by
  have h2 := perSize_differ c2.ge
  obtain ⟨e, H⟩ := homecoming_account hδ hr ho (by omega) h2 c2 hEn hl hs hD
  exact homeLeft_last_ends hδ hr ho h33 h2 c2 (stopped_two (H t₀ le_rfl).1 hm) hEn hl hs hD ht hno hL hE

/-- The number of epochs in the size of the start. -/
theorem homeLeft_time (hδ : 0 < δ) (hα : 0 < α) (h5 : 5 ≤ w.1.n) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) : SevenOddReach.steps w.1.n (δ / α) + homeLeftTime w.1.n (δ / α) ≤ 612 * epochs δ w.1 := by
  have h1 := eleven_steps (w := w) hδ hα h5 hsp
  have h3 := SevenOddEqual.time_le (w := w) hδ hα h5 hsp
  have hd : 0 < δ / α := div_pos hδ hα
  have key : ⌊43 / 5 / (δ / α)⌋₊ + 14 ≤ SevenOddEqual.time w.1.n (δ / α) := by
    generalize δ / α = d at hd
    have h4 : ⌊43 / 5 / d⌋₊ ≤ 6 * ⌊3 / 2 / d⌋₊ + 6 := by
      refine Nat.lt_succ_iff.1 ((Nat.floor_lt (div_nonneg (by norm_num) hd.le)).2 ?_)
      have h5 := Nat.lt_floor_add_one (3 / 2 / d)
      have h6 : 0 < 3 / 2 / d := by positivity
      push_cast
      rw [show 43 / 5 / d = 86 / 15 * (3 / 2 / d) by ring]; linarith
    have h5 := Nat.mul_le_mul_right (⌊3 / 2 / d⌋₊ + 4) h5
    unfold SevenOddEqual.time SevenOddEqual.Nn SevenOddEqual.top
    omega
  unfold homeLeftTime
  omega

end run

/-! ## The results for worlds -/

/-- **Two colours, every odd `n ≥ 33`, two followers of the colour of the leader: the run ends from `Held`** within `612 * epochs` epochs; one constant for all `n`.  This is `SevenOddHomecoming.homecoming_two` without its alternative. -/
theorem homeLeft_mates : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 33 ≤ w.1.n → Odd w.1.n → (palette w.1.col).card = 2 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → Held r α c ρ s t₁ l → ElevenMates w l →
    ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T → ∃ Y, Soon r α c Y s T := by
  refine ⟨612, fun δ hδ w h33 ho c2 r hr α c ρ s t₁ l hEn hH hm T hT => ?_⟩
  have h2 := perSize_differ c2.ge
  obtain ⟨t₀, h1, h3, hD, -⟩ := hH.drop
  obtain ⟨T₁, e1, e2⟩ := epochs_add _ (epochs_earlier h3 (epochs_fewer hT (homeLeft_time hδ hEn.framed.1 (by omega) hEn.size)))
  have l2 := epochs_le e2
  rcases stopped_last hδ hr ho (by omega) h2 c2 hEn hH.lead h1 hD le_rfl (fun u g1 g2 => absurd g1 (not_le.2 g2)) e1 with ⟨u, u1, u2, h⟩ | ⟨u, u1, u2, h4, h5, e, C, -⟩
  · exact ⟨_, u, h1.trans u1, u2.trans l2, h⟩
  · obtain ⟨Y, u', g1, g2, h⟩ := homeLeft_last_ends hδ hr ho h33 h2 c2 (stopped_two C hm) hEn hH.lead h1 hD u1 h4 h5 (epochs_earlier u2 e2)
    exact ⟨Y, u', h1.trans (u1.trans g1), g2, h⟩

/-- **Every colour is used by at least three robots.** -/
def HomeLeftThree (w : SepWorld) : Prop := ∀ i : Fin w.1.n, 3 ≤ (Finset.univ.filter fun j => w.1.col j = w.1.col i).card

/-- Then every leader has two followers of its colour. -/
theorem homeLeft_three {w : SepWorld} (H : HomeLeftThree w) (l : Fin w.1.n) : ElevenMates w l := by
  have h := Finset.pred_card_le_card_erase (s := Finset.univ.filter fun j => w.1.col j = w.1.col l) (a := l)
  obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.1 (by have := H l; omega : 1 < ((Finset.univ.filter fun j => w.1.col j = w.1.col l).erase l).card)
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact ⟨a, b, ab, ha.1, hb.1, ha.2, hb.2⟩

/-- **Two colours, each used by at least three robots, every odd `n ≥ 33`: solved from every start** and for every `δ`, within a constant times `epochs`; one constant for all `n`. -/
theorem homeLeft_solved_three : ∃ C : ℕ, ∀ w : SepWorld, 33 ≤ w.1.n → Odd w.1.n → (palette w.1.col).card = 2 → HomeLeftThree w → PerSizeSolved C w := by
  obtain ⟨K, h⟩ := homeLeft_mates
  obtain ⟨C, h'⟩ := SevenOddExact.separates_of_any_at
  exact ⟨C + K, fun w h33 ho c2 H δ hδ => h' K δ hδ w ho fun _ _ r hr α c ρ s t₁ l hEn _ _ hH _ T hT => h δ hδ w h33 ho c2 r hr α c ρ s t₁ l hEn hH (homeLeft_three H l) T hT⟩

/-! ## The teams that are left -/

/-- **The odd teams that are left**: the start is not in a frame, and the team has two colours, `n ≥ 33` and a colour that fewer than three robots use, or four colours or more. -/
def HomeLeftList (w : SepWorld) : Prop := (¬ ∃ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start)) ∧
  ((33 ≤ w.1.n ∧ (palette w.1.col).card = 2 ∧ ¬ HomeLeftThree w) ∨ 4 ≤ (palette w.1.col).card)

/-- The new list is part of `SevenOddSolvedList.SolvedListLeft`. -/
theorem homeLeft_list_old {w : SepWorld} (h : HomeLeftList w) : SolvedListLeft w :=
  ⟨h.1, h.2.imp_left fun h => ⟨by have := h.1; omega, h.2.1⟩⟩

/-- In a team of the list with at most three colours **some colour is used by exactly two robots**. -/
theorem homeLeft_list_pair {w : SepWorld} (h : HomeLeftList w) (h3 : (palette w.1.col).card ≤ 3) : ∃ i : Fin w.1.n, (Finset.univ.filter fun j => w.1.col j = w.1.col i).card = 2 := by
  have h := (h.2.resolve_right (by omega)).2.2
  unfold HomeLeftThree at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, j1, j2⟩ := w.2.2.2 i
  have : 1 < (Finset.univ.filter fun j => w.1.col j = w.1.col i).card :=
    Finset.one_lt_card.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, j2⟩, i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, j1⟩
  exact ⟨i, by omega⟩

/-- **Every odd team that is not in the list `HomeLeftList` is solved**, with no other hypothesis.  The constant depends on `n`. -/
theorem homeLeft_list_solved (n : ℕ) (ho : Odd n) : ∃ C : ℕ, ∀ w : SepWorld, w.1.n = n → ¬ HomeLeftList w → PerSizeSolved C w := by
  obtain ⟨C₀, old⟩ := solvedList_solved n ho
  obtain ⟨C₁, three⟩ := homeLeft_solved_three
  obtain ⟨C₂, t31⟩ := homecoming_solved_31 (n := 31) (by norm_num) le_rfl (by decide)
  refine ⟨C₀ + C₁ + C₂, fun w hw hL => ?_⟩
  by_cases hP : SolvedListLeft w
  swap
  · exact solvedList_mono (by omega) (old w hw hP)
  rcases hP.2 with ⟨h31, c2⟩ | c4
  · by_cases h : w.1.n = 31
    · exact solvedList_mono (by omega) (t31 w h c2)
    have h33 : 33 ≤ w.1.n := by obtain ⟨m, hm⟩ := ho; omega
    have hF : HomeLeftThree w := by_contra fun h => hL ⟨hP.1, .inl ⟨h33, c2, h⟩⟩
    exact solvedList_mono (by omega) (three w h33 (hw ▸ ho) c2 hF)
  · exact absurd ⟨hP.1, .inr c4⟩ hL

/-! ## One follower of the colour of the leader: what is left -/

section one

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ : ℝ} {l h : Fin w.1.n} {s t₀ t T : ℕ}

/-- **Only the follower `h` has the colour of the leader, every odd `n ≥ 11`**: from the first `LastPhase` the run ends, or the pattern is one of all followers but `h`, or the leader and `h` have the last rank and the state is `HomecomingLeft` with `h` in the place of the called follower. -/
theorem homeLeft_one (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h11 : 11 ≤ w.1.n) (c2 : (palette w.1.col).card = 2) (hl' : h ≠ l) (hc : w.1.col h = w.1.col l) (hu : ∀ j, j ≠ l → j ≠ h → w.1.col j ≠ w.1.col l)
    (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀) (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t)
    (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hL : LastPhase w.1.col (plc r α c t) l)
    (hE : r.EpochsBetween (7 + (2 + SevenOddEqual.time w.1.n (δ / α))) t T) :
    (∃ Y, Soon r α c Y t T) ∨ (∃ M, Pat w.1.col (plc r α c t) (fun j => j ≠ l ∧ j ≠ h) M) ∨ (rr w.1.col l = 2 ∧ ∃ i, i ≠ h ∧ HomecomingLeft w.1.col (plc r α c t) (tgt r α c t) l i h ρ) := by
  have h2 := perSize_differ c2.ge
  obtain ⟨e, H⟩ := homecoming_account hδ hr ho (by omega) h2 c2 hEn hl hs hD
  obtain ⟨C, ⟨u, u1, u2, h'⟩ | ⟨S, V, P, q, k, I, W, D⟩⟩ := H t ht
  · exact absurd h' (not_or.2 (hno u u1 u2))
  obtain ⟨h0, i, M, hP⟩ := hL
  by_cases hi : i = h
  · exact .inr (.inl ⟨M, hi ▸ hP⟩)
  have rh : rr w.1.col h = rr w.1.col l := by unfold rr; rw [hc]
  have rk : ∀ j, j ≠ l → j ≠ h → rr w.1.col j ≠ rr w.1.col h := fun j j1 j2 hj => hu j j1 j2 (SevenSpanMid.rr_col (hj.trans rh))
  have r1 : ∀ j, 1 ≤ rr w.1.col j := fun j => rk_pos (mem_palette _ j)
  have r2 : ∀ j, rr w.1.col j ≤ 2 := fun j => by rw [← c2]; exact rk_le _ _
  obtain ⟨g, g1, g2, g3, -⟩ := homeLeft_other (by omega : 5 ≤ w.1.n) l h i i
  obtain ⟨ql, all | ⟨a, L⟩⟩ := homecoming_rest ⟨h, g, hl', Ne.symm hi, g1, g3, (rk g g1 g2).symm⟩ I S C c2 h0 hP
  · exact .inl (homeLeft_fin hδ hr ho h11 h2 c2 hEn (hs.trans ht) C I W D h0 hP ql all hE)
  right; right
  have ha : a = h := by
    by_contra ha
    obtain ⟨j, j1, j2, j3, j4⟩ := homeLeft_other (by omega : 5 ≤ w.1.n) l h i a
    have t1 := L.first j j1 j3 j4
    have t2 := rk j j1 j2
    have t3 := rk a L.ne.1 ha
    have := L.last
    have := r1 h; have := r2 h
    omega
  subst ha
  exact ⟨by rw [← rh]; exact L.last, i, hi, L⟩

end one

end SevenOddHomeLeft

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
