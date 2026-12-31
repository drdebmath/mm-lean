module

public import MobilityMatters.Survey.Separation.Async.SevenOdd

@[expose] public section

/-!
# Odd teams from a pattern: every odd team that starts in a frame separates (our revised program, seventh revision)

Hub task 7413, after task 7410 (`SevenOdd.lean`).  This is about **OUR** seventh revision (`RevisedSeven.lean`) of the program for
[Flocchini2025Separation], Theorem 2 (pp. 186-189: the algorithm with its signals and the final phase, pp. 187-188), never about the printed program.  No
survey row is booked here.
"Two colours" in the statements means at least two (`∃ i j, col i ≠ col j`).

`SevenOdd.lean` proves the case of a `Free` start and leaves one statement open, `SevenOdd.PatternOver`: the leader is exactly on the middle column, and all
followers but one are near the rows of one level `M` (`Pat`).  There the leader can see final phases before the run is `Over`.

## Result

**`PatternOver` is true** (`patternOver`), for every odd `n ≥ 5` with two colours, with `1342 · size` epochs.  Neither `Rich` nor `OnRows` is needed; the
form with both, which the task asked for, is the special case `richPatternOver`.  So every start in a frame of such a team is over in time
(`over_from_frame`), and such a team separates in time (`separates`).

The question of the task was whether the leader, in the state `SevenSpanMid.Rt`, sees final phases only boundedly often.  The answer is stronger: in an open
run a good view on the middle column, with a pattern, is a contradiction after a bounded time (`Stays.ends`), and off the column a good view is
already `Over` (`off_over`).

## Why

A *good view* shows a final phase or a homecoming.  `SevenQuietOdd.quiet_ends` (task 7217) is used as it is: an open run has a good view of the leader in
every window of `267 · size` epochs (`seen_in`).

1. **Beside the middle column** (`Off`).  One epoch after the leader left it, all followers are at rest, or a last signal was given for a wrong rank
   and no good view comes any more (`Lost`, `off_rest`).  At rest, a good view of the leader makes the state `Over` (`idle_over`; the case together: `off_over`).  If the leader comes
   back to the column on its ray, the state is clean (`Fin1`, `clean_fin`).
2. **On the column without a pattern** (`Np`).  There is no good view (`Np.unseen`), and none arises (`np_run`).
3. **On the column with a pattern** (`Co`, `Stays`).  A good view belongs to one colour `a`: only closest followers of `a` are off their rows (`Vw`).  If `a` is
   the colour of the leader, the state is clean (`Stays.not_own`).  Otherwise, two epochs later no call is complete (`no_full`).  While a follower of
   another colour than the leader's is off its row, the leader stays (`station`) and that follower climbs, a step `δ` in each epoch
   (`climbs`), so after `size + 1` epochs all of them are exact (`settled`).  The next good view then has the leader on the row of `a` and all followers exact
   (`on_row`), and two epochs after it there is no good view again (`no_more`).  The window lemma gives one: contradiction (`ends`).

## Status

| Statement | Lean name | Status | Hypotheses |
|---|---|---|---|
| what a good view on the middle column shows | `seen_col` | PROVED, one state | odd `n ≥ 5`, every colour twice, places in the cells of a frame, leader on the column |
| the final state of the leader's own colour is clean | `clean_fin` | PROVED, one state | `Fin1`, `Framed`, odd `n ≥ 5`, two colours, every colour twice |
| a good view in every window of `267 · size` epochs | `seen_in` | PROVED | `Odds`, `Solo`, open up to `T` |
| off the column the run is over after `1 + 267 · size` epochs | `off_over` | PROVED | `Odds`, `Solo`, open up to `T` (the conclusion is `False`), the state `Off` |
| the leader cannot stay on the column with a pattern | `Stays.ends` | PROVED | `Stays`; `N · δ / α > 1/4` (holds for `N = size`, shown in `mid_over`) |
| a start with the leader on the column is over in `1342 · size` epochs | `mid_over` | PROVED | `Odds`, leader exactly on the column |
| `SevenOdd.PatternOver` | `patternOver` | PROVED | none left (its own: `δ > 0`, admitted run, odd `n ≥ 5`, two colours, frame, not `Free`) |
| the same with `Rich` and `OnRows` | `richPatternOver` | PROVED | none left (those of `RichPatternOver`) |
| every odd start in a frame is over in time | `over_from_frame` | PROVED | `δ > 0`, admitted run, odd `n ≥ 5`, two colours, `IsFrame` at the start |
| such a team separates in time | `separates` | PROVED | `δ > 0`, odd `n ≥ 5`, two colours, `IsFrame` at the start |
| there is a start in a frame that is not `Free` | `nineP_ok`, `nineP_pattern` | PROVED | none |
| Theorem 2 of the paper | | NOT STATED here | |

`SepWorld` holds the model's own condition that every colour occurs at least twice.  `Odds` is the setting of `SevenOdd.lean`; `Solo` follows from it
(`Odds.solo`).  `Co`, `Bk`, `Np`, `Off`, `Lost`, `Stays` are states that are proved along the run, not assumptions of a result.

## The search, before the proof (evidence, not a proof)

C++, exact arithmetic, the rules of our program written out by hand with the rule `Legit` of the seventh revision, random asynchronous
schedulers; about 4.3 CPU-minutes in all.  Starts that are not `Free`, `Rich` and `OnRows`, leader on the column: `(n, colours) = (9, 2)`, 36546 starts;
`(11, 3)`, 6662 starts.  With the leader at `Ξ` or on a row at the start: `(9, 2)`, 27900 starts; `(11, 3)`, 1745 starts.  **All were over**, with at most one
stretch of good views before.  Limits: the test for the end was "idle and sound", which is weaker than `Clean`; a return of the leader to the column on
a ray was never seen, though the proof covers it.

## What still separates this from the row

* Even `n` (task 7401 for `Rich` teams), and starts that are not `OnRows` for even `n`.
* Starts that are not in a frame, in particular runs that enter the frame as a level row (`RowOver` is refuted as stated).

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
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

namespace SevenOddPattern

open SevenSpan (Look Event Calm plc tgt)
open SevenSpanOdd (Srv Out Called1 Silent Inv foll_iff on_col same_col fourth sig_facts sig_dec offs_mid own_mid)
open SevenSpanMid (Pat pat_of Gd Fl Ctx Mv Jv Tail Fz Wr Rt Cl rr row_eq rr_one rr_col nat_near pat_one pat_good two_ranks ev_cases col_move)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Turn)
open SevenOdd (Odds)

/-! ## A good view on the middle column -/

section states

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l g f : Fin n} {z : ℝ × ℝ}
  {M M' Ξ L v ρ : ℝ} {k : ℕ} {a : Fin m}

/-- The follower `j` is a closest one of its colour. -/
def Cls (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l j : Fin n) : Prop :=
  ∀ g, g ≠ l → col g = col j → |(x j).1| ≤ |(x g).1|

/-- **What a good view on the middle column shows**: all followers are on their rows for the level `M`, but closest ones of the
colour `a`, which are at most `1/4` below; and the leader is at `Ξ = M + 1/2`, on the row of `a`, or between them while a follower
of the colour `a` calls, exactly `1/4` below its row. -/
structure Vw (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l : Fin n) (M : ℝ) (a : Fin m) : Prop where
  mem : a ∈ palette col
  near : ∀ j, j ≠ l → M - rr col j - 1 / 4 ≤ (x j).2 ∧ (x j).2 ≤ M - rr col j
  off : ∀ j, j ≠ l → (x j).2 ≠ M - rr col j → col j = a ∧ Cls col x l j
  mid : (x l).1 = 0
  lo : M - rk (palette col) a ≤ (x l).2
  hi : (x l).2 ≤ M + 1 / 2
  pl : (x l).2 = M + 1 / 2 ∨ (x l).2 = M - rk (palette col) a ∨
    ∃ f, f ≠ l ∧ col f = a ∧ (x f).2 = M - rk (palette col) a - 1 / 4

theorem Vw.pat (h : Vw col x l M a) : Pat col x (fun j => j ≠ l) M :=
  ⟨h.near, fun j g hj hg h1 h2 => by
    obtain ⟨a1, a2⟩ := h.off j hj h1
    obtain ⟨b1, b2⟩ := h.off g hg h2
    exact le_antisymm (a2 g hg (b1.trans a1.symm)) (b2 j hj (a1.trans b1.symm))⟩

/-- Every present colour has a follower. -/
theorem has_foll (tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (l : Fin n) (h : a ∈ palette col) : ∃ j, j ≠ l ∧ col j = a := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
  by_cases hi : i = l
  · obtain ⟨j, a, b⟩ := tw i; exact ⟨j, hi ▸ a, b⟩
  · exact ⟨i, hi, rfl⟩

theorem off_eq (v : ℝ) (j : Fin n) : off (palette col) (M + 1 / 2 - v) (lower v x j, col j) = (x j).2 - (M - rr col j) := by
  unfold off row lower; simp only; ring

/-- A set of coloured places that holds the followers, and else only robots that are no followers. -/
theorem one_pat (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) (h : Vw col x l M a) {S : GridView m}
    (h1 : ∀ j, j ≠ l → (lower v x j, col j) ∈ S) (h2 : ∀ q ∈ S, Foll n q.1.1 → ∃ j, j ≠ l ∧ q = (lower v x j, col j)) :
    OnePattern n (palette col) S (M + 1 / 2 - v) := by
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have lone : Lone n (palette col) S (M + 1 / 2 - v) := fun q hq q' hq' hf hf' h0 h0' => by
    obtain ⟨j, hj, rfl⟩ := h2 q hq hf
    obtain ⟨g, hg, rfl⟩ := h2 q' hq' hf'
    rw [off_eq, sub_ne_zero] at h0 h0'
    exact (h.off j hj h0).1.trans (h.off g hg h0').1.symm
  have ne : ∀ {q b}, Calls n (palette col) S (M + 1 / 2 - v) q b → off (palette col) (M + 1 / 2 - v) q ≠ 0 := fun h => by
    rcases h.2.2 with h | h
    · exact h.1.ne
    · exact h.1.ne'
  refine ⟨⟨?_, fun q hq hf => ?_, fun q hq q' hq' hf hf' b hC hC' => lone q hq q' hq' hf hf' (ne hC) (ne hC')⟩, lone⟩
  · obtain ⟨i, hi, -⟩ := fourth hn l l l
    obtain ⟨g, g1, -, g2⟩ := (h.pat.mono (F' := fun j => j ≠ l ∧ j ≠ i) fun j hj => hj.1).exact ho hn hc hl hi
    exact ⟨_, h1 g g1, (inn g1).foll, sub_eq_zero.1 ((off_eq (M := M) v g).trans (sub_eq_zero.2 g2))⟩
  · obtain ⟨j, hj, rfl⟩ := h2 q hq hf
    obtain ⟨a1, a2⟩ := h.near j hj
    rw [off_eq]
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun h0 => ⟨0, hl.1, fun q' hq' hf' hq2 => ?_, .inl ⟨?_, own_mid _⟩⟩⟩
    · obtain ⟨g, hg, rfl⟩ := h2 q' hq' hf'
      show |(x j).1 - 0| ≤ |(x g).1 - 0|
      rw [sub_zero, sub_zero]
      exact (h.off j hj (sub_ne_zero.1 h0)).2 g hg hq2
    · rw [off_eq]
      exact lt_of_le_of_ne (by linarith) h0

/-- **Such places are sound** if the leader has the colour `a`. -/
theorem sound_of (ho : Odd n) (hn : 5 ≤ n) (tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l)
    (h : Vw col x l M a) {S : GridView m} (h1 : ∀ j, j ≠ l → (lower v x j, col j) ∈ S) (h0 : (lower v x l, a) ∈ S)
    (h2 : ∀ q ∈ S, q = (lower v x l, a) ∨ ∃ j, j ≠ l ∧ q = (lower v x j, col j)) : Sound n (palette col) S := by
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have mid : (lower v x l).1 = 0 := h.mid
  have lnear : Near (lower v x l).1 0 := by unfold Near; rw [mid]; norm_num
  have h3 : ∀ q ∈ S, Foll n q.1.1 → ∃ j, j ≠ l ∧ q = (lower v x j, col j) := fun q hq hf => (h2 q hq).resolve_left fun h' => by
    subst h'; exact hf 0 hl.1 lnear
  have h4 : ∀ b, Base n b → ∀ q ∈ S, Wide q.1.1 b → b = 0 ∧ q = (lower v x l, a) := fun b hb q hq hw => by
    refine ⟨(base_odd ho).1 hb, (h2 q hq).resolve_right ?_⟩
    rintro ⟨j, hj, rfl⟩
    exact inn hj b hb hw
  obtain ⟨⟨-, hP, -⟩, hlone⟩ := one_pat ho hn hc hl h h1 h3
  refine ⟨fun b hb q hq hw => ?_, M + 1 / 2 - v, .inr ⟨fun q hq hf => ⟨(hP q hq hf).1, fun h0' => ⟨fun q' hq' hf' h0'' =>
    (hlone q hq q' hq' hf hf' h0' h0'').symm, ?_, fun b hb q' hq' hw => ?_⟩⟩, fun b hb q hq hw => ?_⟩⟩
  · obtain ⟨rfl, rfl⟩ := h4 b hb q hq hw
    refine ⟨lnear, ?_⟩
    unfold Outside
    rw [ite_eq_left rfl, mid, abs_zero]; norm_num
  · obtain ⟨b, hC⟩ := (hP q hq hf).2 h0'
    obtain rfl := (base_odd ho).1 hC.1
    obtain ⟨j, hj, rfl⟩ := h3 q hq hf
    rw [off_eq, sub_ne_zero] at h0'
    exact ⟨0, _, h0, wide_of_near lnear, (h.off j hj h0').1.symm, hC⟩
  · obtain ⟨rfl, rfl⟩ := h4 b hb q' hq' hw
    obtain ⟨j, hj, rfl⟩ := h3 q hq hf
    have h5 := h0'
    rw [off_eq, sub_ne_zero] at h5
    have ec := (h.off j hj h5).1
    refine ⟨fun hpos => ?_, fun hlt => absurd ec hlt.ne', fun hlt => absurd ec hlt.ne⟩
    rw [off_eq] at hpos
    linarith [(h.near j hj).2]
  · obtain ⟨rfl, rfl⟩ := h4 b hb q hq hw
    obtain ⟨g, hg, hga⟩ := has_foll tw l h.mem
    rcases h.pl with h' | h' | ⟨f, hf, hfa, h'⟩
    · exact .inr (.inl (Prod.ext mid (by show (x l).2 - v = _; rw [h'])))
    · exact .inl ⟨⟨_, h1 g hg, (inn hg).foll, hga⟩, mid, by
        show (x l).2 - v = row _ _
        rw [h']; unfold row; ring⟩
    · have eo : off (palette col) (M + 1 / 2 - v) (lower v x f, col f) = -(1 / 4) := by
        rw [off_eq, h']; unfold rr; rw [hfa]; ring
      obtain ⟨b, hC⟩ := (hP _ (h1 f hf) (inn hf).foll).2 (by rw [eo]; norm_num)
      obtain rfl := (base_odd ho).1 hC.1
      refine .inr (.inr (.inl ⟨mid, ?_, ?_, _, h1 f hf, (inn hf).foll, hfa, hC, by rw [eo]; norm_num [abs_of_pos]⟩))
      · show row _ _ ≤ (x l).2 - v
        have := h.lo
        unfold row; simp only; linarith
      · show (x l).2 - v ≤ _
        linarith [h.hi]

theorem snd_of (ho : Odd n) (hn : 5 ≤ n) (tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l)
    (h : Vw col x l M a) : Snd col x l := by
  have e0 : ∀ j, lower 0 x j = x j := fun j => Prod.ext rfl (sub_zero _)
  refine ⟨a, h.mem, sound_of (v := 0) ho hn tw hc hl h (fun j hj => ?_) ?_ fun q hq => ?_⟩
  · exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, by rw [ite_eq_right hj, e0]⟩
  · exact Finset.mem_image.2 ⟨l, Finset.mem_univ _, by rw [ite_eq_left rfl, e0]⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    by_cases hj : j = l
    · subst hj; exact .inl (by rw [ite_eq_left rfl, e0])
    · exact .inr ⟨j, hj, by rw [ite_eq_right hj, e0]⟩

/-- **A sound view of a leader on the middle column**, with the place of the leader (`SevenOdd.seen_mid` has the pattern only). -/
theorem seen_col (ho : Odd n) (hn : 5 ≤ n) (tw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l)
    (h0 : (x l).1 = 0) (h : Snd col x l) : (∃ M a, Vw col x l M a) ∨ ∀ j, j ≠ l → Gd col x (x l).2 j := by
  obtain ⟨a, haK, hN, Ξ, hS⟩ := h
  have hb0 : Base n 0 := hl.1
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have hin : ∀ {j}, j ≠ l → (x j, col j) ∈ Finset.univ.image fun j => (x j, if j = l then a else col j) := fun {j} hj =>
    Finset.mem_image.2 ⟨j, Finset.mem_univ _, by rw [ite_eq_right hj]⟩
  have hlS : (x l, a) ∈ Finset.univ.image fun j => (x j, if j = l then a else col j) :=
    Finset.mem_image.2 ⟨l, Finset.mem_univ _, by rw [ite_eq_left rfl]⟩
  have hld : ∀ q ∈ Finset.univ.image fun j => (x j, if j = l then a else col j), Wide q.1.1 0 → q = (x l, a) := by
    intro q hq hw
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    by_cases hj : j = l
    · subst hj; rw [ite_eq_left rfl]
    · exact absurd hw (inn hj 0 hb0)
  have hfo : ∀ q ∈ Finset.univ.image fun j => (x j, if j = l then a else col j), Foll n q.1.1 → ∃ j, j ≠ l ∧ q = (x j, col j) := by
    intro q hq hf
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    by_cases hj : j = l
    · subst hj; exact absurd (hN 0 hb0 _ hq hl.2).1 (hf 0 hb0)
    · exact ⟨j, hj, by rw [ite_eq_right hj]⟩
  generalize (Finset.univ.image fun j => (x j, if j = l then a else col j)) = S at *
  have ray : Reach n (palette col) S 0 Ξ (x l) → (x l).2 = Ξ := fun hr => by
    rcases hr with h | ⟨q₀, hq₀, hf₀, -, ⟨t, t0, t1, e1, e2⟩, -⟩
    · exact congrArg Prod.snd h
    obtain ⟨q, hq, rfl⟩ := hfo q₀ hq₀ hf₀
    have sq := (sig_facts ho (on_col hc (inn hq)) (inn hq).foll (rk_pos (mem_palette col q)) (rk_le _ _) Ξ).2.2.2.1
    have e1 : (x l).1 - 0 = t * ((signalFor col x 0 Ξ q).1 - 0) := e1
    have e2 : (x l).2 - Ξ = t * ((signalFor col x 0 Ξ q).2 - Ξ) := e2
    have ht : t = 0 := by
      rcases mul_eq_zero.1 (show t * (signalFor col x 0 Ξ q).1 = 0 by linarith) with h | h
      · exact h
      · exact absurd h sq
    rw [ht] at e2; linarith
  rcases hS with ⟨-, hg, hr⟩ | ⟨hf, hr⟩
  · right
    have e2 := ray (hr 0 hb0 _ hlS hl.2)
    intro j hj
    rcases hg _ (hin hj) (inn hj).foll with (h | h) | ⟨b, hb, -, -, q', hq', hw, e'⟩
    · exact .inl (by rw [e2]; exact h)
    · exact .inr (by rw [e2]; exact h)
    · obtain rfl := (base_odd ho).1 hb
      rw [hld q' hq' hw] at e'
      exact absurd ((congrArg Prod.fst e').symm.trans h0)
        (sig_facts ho (on_col hc (inn hj)) (inn hj).foll (rk_pos (mem_palette col j)) (rk_le _ _) Ξ).2.2.2.1
  · left
    have eo : ∀ j, off (palette col) Ξ (x j, col j) = (x j).2 - (Ξ - 1 / 2 - rr col j) := fun j => by unfold off row; simp only; ring
    have rkp : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos haK
    have base : ∀ j, j ≠ l → |(x j).2 - (Ξ - 1 / 2 - rr col j)| ≤ 1 / 4 ∧ ((x j).2 ≠ Ξ - 1 / 2 - rr col j →
        (col j = a ∧ Cls col x l j) ∧ (x j).2 < Ξ - 1 / 2 - rr col j) := fun j hj => by
      obtain ⟨h1, h2⟩ := hf _ (hin hj) (inn hj).foll
      rw [eo] at h1
      refine ⟨h1, fun hne => ?_⟩
      obtain ⟨-, ⟨b, l', hl', hw, hcol, hC⟩, -⟩ := h2 (by rw [eo]; exact sub_ne_zero.2 hne)
      obtain rfl := (base_odd ho).1 hC.1
      rw [hld l' hl' hw] at hcol
      refine ⟨⟨hcol.symm, fun g hg hcg => ?_⟩, ?_⟩
      · have := hC.2.1 _ (hin hg) (inn hg).foll hcg
        change |(x j).1 - 0| ≤ |(x g).1 - 0| at this
        rwa [sub_zero, sub_zero] at this
      · have := (hC.2.2.resolve_right fun h => h.2 (own_mid _)).1
        rw [eo] at this; linarith
    have nr : ∀ j, j ≠ l → Ξ - 1 / 2 - rr col j - 1 / 4 ≤ (x j).2 ∧ (x j).2 ≤ Ξ - 1 / 2 - rr col j := fun j hj => by
      obtain ⟨h1, h2⟩ := base j hj
      refine ⟨by linarith [(abs_le.1 h1).1], ?_⟩
      by_cases hne : (x j).2 = Ξ - 1 / 2 - rr col j
      · exact hne.le
      · exact (h2 hne).2.le
    have mk : Ξ - 1 / 2 - rk (palette col) a ≤ (x l).2 → (x l).2 ≤ Ξ - 1 / 2 + 1 / 2 → ((x l).2 = Ξ - 1 / 2 + 1 / 2 ∨
        (x l).2 = Ξ - 1 / 2 - rk (palette col) a ∨
          ∃ f, f ≠ l ∧ col f = a ∧ (x f).2 = Ξ - 1 / 2 - rk (palette col) a - 1 / 4) → ∃ M a, Vw col x l M a := fun hlo hhi hpl =>
      ⟨_, a, haK, nr, fun j hj hne => ((base j hj).2 hne).1, h0, hlo, hhi, hpl⟩
    have top : (x l).2 = Ξ → ∃ M a, Vw col x l M a := fun h => mk (by linarith) (by linarith) (.inl (by linarith))
    rcases hr 0 hb0 _ hlS hl.2 with ⟨-, -, h⟩ | h | ⟨-, h1, h2, q, hq, hqf, hqa, hC, hq4⟩ | ⟨-, h | ⟨h, -⟩⟩
    · have h : (x l).2 = row Ξ (rk (palette col) a) := h
      unfold row at h
      exact mk (by linarith) (by linarith) (.inr (.inl (by linarith)))
    · exact top (congrArg Prod.snd h)
    · obtain ⟨f, hf', rfl⟩ := hfo q hq hqf
      have h1 : row Ξ (rk (palette col) a) ≤ (x l).2 := h1
      have h2 : (x l).2 ≤ Ξ := h2
      have hqa : col f = a := hqa
      unfold row at h1
      refine mk (by linarith) (by linarith) (.inr (.inr ⟨f, hf', hqa, ?_⟩))
      rw [eo, abs_of_nonpos (by linarith [(nr f hf').2])] at hq4
      unfold rr at hq4
      rw [hqa] at hq4
      linarith
    · exact top (ray h)
    · obtain ⟨g, hg, hga⟩ := has_foll tw l haK
      exact absurd hga (h _ (hin hg) (inn hg).foll)

end states

/-! ## One *Look* on the middle column -/

section states

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l g f : Fin n} {z : ℝ × ℝ}
  {M M' Ξ L v ρ : ℝ} {k : ℕ} {a : Fin m}

/-- The follower `i` has the colour of the leader, is a closest one, and the leader is not on the row of this colour. -/
def Nd (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l i : Fin n) (M : ℝ) : Prop :=
  col i = col l ∧ Cls col x l i ∧ (x l).2 ≠ M - rr col i

/-- The followers of other colours are exactly on their rows, and the leader is at `Ξ` or on a row. -/
def Sd (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l i : Fin n) (M : ℝ) : Prop :=
  (∀ j, j ≠ l → col j ≠ col i → (x j).2 = M - rr col j) ∧
    ((x l).2 = M + 1 / 2 ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ (palette col).card ∧ (x l).2 = M - k)

/-- The rule of a follower while the leader is on the middle column and all followers are near their rows. -/
theorem foll_rule (C : Ctx col x y e l) (h0 : (x l).1 = 0) (hi : i ≠ l) (hP : Pat col x (fun j => j ≠ l) M) {Q : GridView m} {σ : ℝ}
    {t : ℝ × ℝ} (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 t) :
    (t = ((x i).1, 0) ∧ ((∀ a, ¬ Vw col x l M a) ∨ (Nd col x l i M ∧ ¬ Sd col x l i M))) ∨
      (t = ((x i).1, M - rr col i - (x i).2) ∧ ¬ Nd col x l i M) ∨
      (t = ((x i).1, M - rr col i - 1 / 4 - (x i).2) ∧ Nd col x l i M ∧ Sd col x l i M) := by
  have ho := C.ho
  have hn := C.hn
  have hc := C.hc
  have hl := C.hl
  have hA := SevenSpan.pts_iff hQ
  have hb0 : Base n 0 := hl.1
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => C.inn hj
  have lnear : Near (x l).1 0 := by unfold Near; rw [h0]; norm_num
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    obtain rfl := (base_odd ho).1 hb
    by_cases hj : j = l
    · subst hj; exact lnear
    · exact absurd hw (inn hj 0 hb0)
  have self0 : (((x i).1, (0 : ℝ)) : ℝ × ℝ) = lower (x i).2 x i := Prod.ext rfl (sub_self _).symm
  -- the view with the true colour
  obtain ⟨W, hWd⟩ : ∃ W : GridView m, W = insert (((x i).1, (0 : ℝ)), col i) Q := ⟨_, rfl⟩
  have memW : ∀ j, (lower (x i).2 x j, col j) ∈ W := fun j => by
    rw [hWd]
    by_cases hj : j = i
    · subst hj; rw [self0]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hQ.mem hj)
  have allW : ∀ q ∈ W, ∃ j, q = (lower (x i).2 x j, col j) := fun q hq => by
    rw [hWd] at hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact ⟨i, by rw [self0]⟩
    · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq; exact ⟨j, rfl⟩
  have folW : ∀ q ∈ W, Foll n q.1.1 → ∃ j, j ≠ l ∧ q = (lower (x i).2 x j, col j) := fun q hq hf => by
    obtain ⟨j, rfl⟩ := allW q hq
    exact ⟨j, fun h => hf 0 hb0 (h ▸ lnear), rfl⟩
  have patW : ∀ {Ξ}, OnePattern n (palette col) W Ξ → Ξ = M + 1 / 2 - (x i).2 := fun {Ξ} h => by
    have p := pat_of ho (F := fun j => j ≠ l) (v := (x i).2) (fun j _ => memW j) (fun j hj => (inn hj).foll) h
    have := pat_one ho hn hc hl hi (p.mono fun j hj => hj.1) (hP.mono fun j hj => hj.1)
    linarith
  -- a view with a pattern has a reading
  have rdW : ∀ {a}, Vw col x l M a → Reading n (palette col) W (M + 1 / 2 - (x i).2) := fun {a} hV => by
    have h1 := one_pat (v := (x i).2) ho hn hc hl hV (fun j _ => memW j) folW
    refine ⟨h1, ?_, fun Ξ' h _ => (patW h).le⟩
    by_cases hL : Legit n (palette col) W (M + 1 / 2 - (x i).2)
    · exact .inl hL
    · exact .inr fun Ξ' h => by rw [patW h]; exact hL
  rcases hs with ⟨-, H, hH, -⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exfalso
    obtain ⟨b, j, hj, hne⟩ := ((SevenSpan.home_iff hA).1 hH).2.2
    obtain rfl := (base_odd ho).1 hj.1
    obtain rfl := SevenSpan.lead_one hn hc hj hl
    exact hne h0
  · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW'
    exact absurd ⟨h + (x i).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
      ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ C.nw
  rcases hs with ⟨-, hs⟩ | ⟨hu, -⟩
  swap
  · exact absurd (inn hi) hu
  rcases hs with ⟨-, ht⟩ | ⟨hgate, ht⟩
  swap
  · refine .inl ⟨ht, .inl fun a hV => hgate ⟨col i, mem_palette col i, fun _ => a, fun _ => hV.mem, ?_⟩⟩
    rw [← hWd]
    refine sound_of (v := (x i).2) ho hn C.tw hc hl hV (fun j hj => ?_) ?_ fun q hq => ?_
    · exact Finset.mem_image.2 ⟨_, memW j, by rw [ite_eq_left (show Inner n (lower (x i).2 x j, col j).1.1 from inn hj)]⟩
    · exact Finset.mem_image.2 ⟨_, memW l, by
        rw [ite_eq_right (show ¬ Inner n (lower (x i).2 x l, col l).1.1 from fun h => SevenSpan.not_lead h hl)]⟩
    · obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨j, rfl⟩ := allW q₁ hq₁
      by_cases hj : j = l
      · subst hj
        exact .inl (by rw [ite_eq_right (show ¬ Inner n (lower (x i).2 x j, col j).1.1 from fun h => SevenSpan.not_lead h hl)])
      · exact .inr ⟨j, hj, by rw [ite_eq_left (show Inner n (lower (x i).2 x j, col j).1.1 from inn hj)]⟩
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨⟨t', b, hb, l', hl', hnear, Ξ, k, ⟨hsig, k1, k2, -, hfo, -⟩, -⟩, -⟩ | ⟨-, ⟨⟨b, hb, l', hl', hw, hne⟩, -⟩ | ⟨-, ht⟩⟩
  · exfalso
    obtain rfl := (base_odd ho).1 hb
    obtain ⟨j, -, rfl⟩ := (hQ l').1 hl'
    obtain rfl : j = l := SevenSpan.lead_one hn hc ⟨hb0, wide_of_near hnear⟩ hl
    exact (sig_facts ho (on_col hc (inn hi)) hfo k1 k2 Ξ).2.2.2.1 ((congrArg Prod.fst hsig).symm.trans h0)
  · exfalso
    obtain rfl := (base_odd ho).1 hb
    obtain ⟨j, -, rfl⟩ := (hQ l').1 hl'
    obtain rfl : j = l := SevenSpan.lead_one hn hc ⟨hb0, hw⟩ hl
    exact hne h0
  rcases ht with ⟨-, c', hc', Ξ, hR, hRep⟩ | ⟨hno, ht⟩
  swap
  · exact .inl ⟨ht, .inl fun a hV => hno ⟨col i, mem_palette col i, _, by rw [← hWd]; exact rdW hV⟩⟩
  -- the colour is the true one
  obtain rfl : c' = col i := by
    have hself : (((x i).1, (0 : ℝ)), c') ∈ insert (((x i).1, (0 : ℝ)), c') Q := Finset.mem_insert_self _ _
    have hpat := pat_of ho (F := fun j => j ≠ l ∧ j ≠ i) (v := (x i).2) (fun j hj => Finset.mem_insert_of_mem (hQ.mem hj.2))
      (fun j hj => (inn hj.1).foll) hR.1
    have eM := pat_one ho hn hc hl hi hpat (hP.mono fun j hj => hj.1)
    obtain ⟨own1, own2⟩ := hR.1.1.2.1 _ hself (inn hi).foll
    have eo : off (palette col) Ξ (((x i).1, (0 : ℝ)), c') = (x i).2 - (M - (rk (palette col) c' : ℕ)) := by
      rw [← eM]; unfold off row; simp only; ring
    have own3 : (x i).2 ≤ M - (rk (palette col) c' : ℕ) := by
      by_contra hlt
      obtain ⟨b, hb, -, h3⟩ := own2 (by rw [eo]; exact fun h => hlt (by linarith))
      obtain rfl := (base_odd ho).1 hb
      have := (h3.resolve_right fun h => h.2 (own_mid _)).1
      rw [eo] at this; exact hlt (by linarith)
    rw [eo] at own1
    obtain ⟨u1, u2⟩ := hP.1 i hi
    exact rk_inj hc' (mem_palette col i) (nat_near (by linarith [(abs_le.1 own1).1]) (by linarith [(abs_le.1 own1).1]))
  rw [← hWd] at hR hRep
  obtain rfl := patW hR.1
  have er : ∀ k : ℕ, row (M + 1 / 2 - (x i).2) k = M - k - (x i).2 := fun k => by unfold row; ring
  have nd : (∃ b, Needs n (palette col) W (M + 1 / 2 - (x i).2) (x i).1 (col i) b) ↔ Nd col x l i M := by
    constructor
    · rintro ⟨b, hb, hcl, q, hq, q1, q2, q3⟩
      obtain rfl := (base_odd ho).1 hb
      obtain ⟨j, rfl⟩ := allW q hq
      have hjl : j = l := by_contra fun hj => SevenSpanMid.foll_zero ho hn hc hl hj q1
      subst hjl
      refine ⟨q2.symm, fun g hg hcg => ?_, fun h => q3 ?_⟩
      · have := hcl _ (memW g) (inn hg).foll hcg
        change |(x i).1 - 0| ≤ |(x g).1 - 0| at this
        rwa [sub_zero, sub_zero] at this
      · show (x j).2 - (x i).2 = _
        rw [er, h]
    · rintro ⟨a1, a2, a3⟩
      refine ⟨0, hb0, fun q hq hf hcq => ?_, _, memW l, h0, a1.symm, fun h => a3 ?_⟩
      · obtain ⟨g, hg, rfl⟩ := folW q hq hf
        show |(x i).1 - 0| ≤ |(x g).1 - 0|
        rw [sub_zero, sub_zero]; exact a2 g hg hcq
      · have h : (x l).2 - (x i).2 = _ := h
        rw [er] at h; linarith
  have sd : Three.Settled n (palette col) W (M + 1 / 2 - (x i).2) (col i) ↔ Sd col x l i M := by
    constructor
    · rintro ⟨a1, a2⟩
      refine ⟨fun j hj hcj => ?_, ?_⟩
      · have : (x j).2 - (x i).2 = _ := a2 _ (memW j) (inn hj).foll hcj
        rw [er] at this; linarith
      · rcases (a1 0 hb0 _ (memW l) lnear).2 with h | ⟨k, k1, k2, h⟩
        · have h : (x l).2 - (x i).2 = _ := h
          exact .inl (by linarith)
        · have h : (x l).2 - (x i).2 = _ := h
          rw [er] at h
          exact .inr ⟨k, k1, k2, by linarith⟩
    · rintro ⟨a1, a2⟩
      refine ⟨fun b hb q hq hqn => ?_, fun q hq hf hcq => ?_⟩
      · obtain rfl := (base_odd ho).1 hb
        obtain ⟨j, rfl⟩ := allW q hq
        have hjl : j = l := by_contra fun hj => (inn hj).foll 0 hb0 hqn
        subst hjl
        refine ⟨h0, a2.imp (fun h => ?_) fun ⟨k, k1, k2, h⟩ => ⟨k, k1, k2, ?_⟩⟩
        · show (x j).2 - (x i).2 = _
          rw [h]
        · show (x j).2 - (x i).2 = _
          rw [er, h]
      · obtain ⟨g, hg, rfl⟩ := folW q hq hf
        show (x g).2 - (x i).2 = _
        rw [er, a1 g hg hcq]
  have nlow : (∃ b, Needs n (palette col) W (M + 1 / 2 - (x i).2) (x i).1 (col i) b) →
      ¬ Three.LowerOff n (palette col) W (M + 1 / 2 - (x i).2) (col i) := fun h => by
    rintro ⟨b, hb, q, hq, hqn, hlt, -⟩
    obtain rfl := (base_odd ho).1 hb
    obtain ⟨j, rfl⟩ := allW q hq
    have hjl : j = l := by_contra fun hj => (inn hj).foll 0 hb0 hqn
    subst hjl
    exact absurd (nd.1 h).1.symm hlt.ne
  rcases hRep with ⟨⟨h, -⟩, -⟩ | ⟨-, ⟨⟨hN, -⟩, ⟨hSt, ⟨-, ht⟩ | ⟨hno, -⟩⟩ | ⟨hSt, ht⟩⟩ | ⟨hN, ht⟩⟩
  · exact absurd ho h
  · exact .inr (.inr ⟨by rw [ht, er]; (ext <;> simp only); ring, nd.1 hN, sd.1 hSt⟩)
  · obtain ⟨b, hN⟩ := hN
    exact (hno ⟨b, hN, by rw [(base_odd ho).1 hN.1]; exact own_mid _⟩).elim
  · exact .inl ⟨ht, .inr ⟨nd.1 hN, fun h => hSt (sd.2 h)⟩⟩
  · exact .inr (.inl ⟨by rw [ht, er], fun h => hN ⟨nd.2 h, nlow (nd.2 h)⟩⟩)

/-- **One *Look* of a follower** while the leader is on the middle column and all followers are near their rows. -/
theorem foll_look (C : Ctx col x y e l) (h0 : (x l).1 = 0) (hi : i ≠ l) (hP : Pat col x (fun j => j ≠ l) M) (hρ : 0 < ρ)
    (hT : Turn col x i ρ z) : z.1 = (x i).1 ∧
      ((z = x i ∧ ((∀ a, ¬ Vw col x l M a) ∨ (Nd col x l i M ∧ ¬ Sd col x l i M))) ∨
        (¬ Nd col x l i M ∧ (x i).2 ≤ z.2 ∧ z.2 ≤ M - rr col i ∧ (z.2 = M - rr col i ∨ (x i).2 + ρ ≤ z.2)) ∨
        (Nd col x l i M ∧ Sd col x l i M ∧ M - rr col i - 1 / 4 ≤ z.2 ∧ z.2 ≤ (x i).2 ∧
          ((x i).2 = M - rr col i → z.2 < (x i).2))) := by
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, hz, hd⟩ := hT
  obtain ⟨u1, u2⟩ := hP.1 i hi
  have e1 : t.1 = (x i).1 → z.1 = (x i).1 := fun h => by rw [hz]; unfold partWay; simp only; rw [h]; ring
  have e2 : z.2 = (x i).2 + β * t.2 := by rw [hz]; unfold partWay; simp only; ring
  have dst : z.1 = (x i).1 → β = 1 ∨ ρ ≤ |β * t.2| := fun h => hd.imp_right fun hd => by
    have e3 : Service.sqDist (x i) z = (β * t.2) ^ 2 := by unfold Service.sqDist; rw [h, e2]; ring
    rw [e3] at hd
    have := sq_le_sq.1 hd
    rwa [abs_of_pos hρ] at this
  rcases foll_rule C h0 hi hP hQ hs with ⟨ht, h⟩ | ⟨ht, h⟩ | ⟨ht, h, h'⟩
  · exact ⟨e1 (by rw [ht]), .inl ⟨by rw [hz, ht]; exact SevenSpan.way_self (x i) β, h⟩⟩
  · have ez := e1 (by rw [ht])
    have et : t.2 = M - rr col i - (x i).2 := by rw [ht]
    have t0 : 0 ≤ t.2 := by linarith
    refine ⟨ez, .inr (.inl ⟨h, by rw [e2]; linarith [mul_nonneg b0 t0], by rw [e2]; nlinarith, ?_⟩)⟩
    rcases dst ez with h' | h'
    · left; rw [e2, h', et]; ring
    · right; rw [abs_of_nonneg (mul_nonneg b0 t0)] at h'; rw [e2]; linarith
  · have ez := e1 (by rw [ht])
    have et : t.2 = M - rr col i - 1 / 4 - (x i).2 := by rw [ht]
    have t0 : t.2 ≤ 0 := by linarith
    refine ⟨ez, .inr (.inr ⟨h, h', by rw [e2]; nlinarith, by rw [e2]; nlinarith, fun hx => ?_⟩)⟩
    have t1 : t.2 = -(1 / 4) := by rw [et, hx]; ring
    have : 0 < β := by
      rcases dst ez with h' | h'
      · rw [h']; exact one_pos
      · refine lt_of_le_of_ne b0 fun hb => ?_
        rw [← hb, zero_mul, abs_zero] at h'; linarith
    rw [e2, t1]; linarith

/-- **One *Look* of the leader on the middle column**: in a view that is not good it goes straight sideways, or straight down and then no
follower is more than `3/4` lower; in a good view it stays, or it goes down towards the row of its caller. -/
theorem lead_look (C : Ctx col x y e l) (h0 : (x l).1 = 0) (hρ : 0 < ρ) (hT : Turn col x l ρ z) :
    (¬ Snd col x l ∧ ((z.1 ≠ 0 ∧ z.2 = (x l).2) ∨ (z.1 = 0 ∧ z.2 ≤ (x l).2 ∧ ∀ j, j ≠ l → (x l).2 - 3 / 4 ≤ (x j).2))) ∨
      (Snd col x l ∧ ∀ M a, Vw col x l M a → z.1 = 0 ∧ M - rk (palette col) a ≤ z.2 ∧ z.2 ≤ (x l).2 ∧
        ((∀ f, f ≠ l → col f = a → (x f).2 ≠ M - rk (palette col) a - 1 / 4) → z = x l)) := by
  have ho := C.ho
  have hn := C.hn
  have hc := C.hc
  have hl := C.hl
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hb0 : Base n 0 := hl.1
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => C.inn hj
  have e1 : z.1 = β * t.1 := by rw [hz]; unfold partWay; simp only; rw [h0]; ring
  have e2 : z.2 = (x l).2 + β * t.2 := by rw [hz]; unfold partWay; simp only; ring
  rcases hs with ⟨-, H, hH, -⟩ | ⟨-, ⟨⟨h, hW⟩, -⟩ | ⟨-, hs⟩⟩
  · exfalso
    obtain ⟨b, j, hj, hne⟩ := ((SevenSpan.home_iff hA).1 hH).2.2
    obtain rfl := (base_odd ho).1 hj.1
    obtain rfl := SevenSpan.lead_one hn hc hj hl
    exact hne h0
  · exfalso
    have := (((SevenSpan.wait_iff hA).1 hW).1 0 l hl).1
    rw [offs_mid, h0, abs_zero] at this
    norm_num at this
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', -, hs⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := (base_odd ho).1 hb'
  have back : ∀ S : GridView m, Length.down (-(x l).2) (Length.down (x l).2 S) = S := fun S => by
    unfold Length.down
    rw [Finset.image_image]
    refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
    show (((q.1.1, q.1.2 - (x l).2 - -(x l).2), q.2) : (ℝ × ℝ) × Fin m) = q
    rw [sub_neg_eq_add, sub_add_cancel]
  rcases hs with ⟨⟨c, hcK, hS⟩, hT⟩ | ⟨hno, w, ⟨-, hmin⟩, hB⟩
  · right
    refine ⟨⟨c, hcK, ?_⟩, fun M a hV => ?_⟩
    · rw [Length.sight_insert _ hQ rfl] at hS
      have h := Length.sound_down (-(x l).2) hS
      rwa [back] at h
    have hO : ¬ Outside 0 (x l).1 := by unfold Outside; rw [ite_eq_left rfl, h0, abs_zero]; norm_num
    have memQ : ∀ j, j ≠ l → (lower (x l).2 x j, col j) ∈ Q := fun j hj => hQ.mem hj
    have folQ : ∀ q ∈ Q, Foll n q.1.1 → ∃ j, j ≠ l ∧ q = (lower (x l).2 x j, col j) := fun q hq _ => by
      obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq; exact ⟨j, hj, rfl⟩
    have hOne := one_pat (v := (x l).2) ho hn hc hl hV memQ folQ
    have stay : t = ((x l).1, 0) → z.1 = 0 ∧ M - rk (palette col) a ≤ z.2 ∧ z.2 ≤ (x l).2 ∧
        ((∀ f, f ≠ l → col f = a → (x f).2 ≠ M - rk (palette col) a - 1 / 4) → z = x l) := fun ht => by
      have : z = x l := by rw [hz, ht]; exact SevenSpan.way_self (x l) β
      rw [this]; exact ⟨h0, hV.lo, le_rfl, fun _ => rfl⟩
    have hgood : ∃ Ξ, InFinal n (palette col) (insert (((x l).1, (0 : ℝ)), c) Q) Ξ ∨
        ∀ q ∈ Q, Foll n q.1.1 → Good (palette col) Ξ q := by
      obtain ⟨-, Ξ, ⟨-, hg, -⟩ | h⟩ := hS
      · refine ⟨Ξ, .inr fun q hq hf => (hg q (Finset.mem_insert_of_mem hq) hf).resolve_right ?_⟩
        rintro ⟨b, hb, -, -, q', hq', hw, e'⟩
        obtain rfl := (base_odd ho).1 hb
        obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
        rcases Finset.mem_insert.1 hq' with rfl | hq'
        · exact (sig_facts ho (on_col hc (inn hj)) (inn hj).foll (rk_pos (mem_palette col j)) (rk_le _ _) Ξ).2.2.2.1
            ((congrArg Prod.fst e').symm.trans h0)
        · obtain ⟨g, hg, rfl⟩ := (hQ q').1 hq'
          exact inn hg 0 hb0 hw
      · exact ⟨Ξ, .inl h⟩
    rcases SevenSpanMid.sound_step ho hn hc hl hQ hO hgood hT with ht | ⟨Ξ, hP, ht⟩ | ⟨Ξ, hSv, ht⟩
    · exact stay ht
    · obtain ⟨i, hi, -⟩ := fourth hn l l l
      have eM := pat_one ho hn hc hl hi ((pat_of ho (F := fun j => j ≠ l) (v := (x l).2) memQ (fun j hj => (inn hj).foll) hP).mono
        fun j hj => hj.1) (hV.pat.mono fun j hj => hj.1)
      obtain rfl : Ξ = M + 1 / 2 - (x l).2 := by linarith
      have eo : ∀ {k}, Called n (palette col) Q 0 (M + 1 / 2 - (x l).2) k → k = rk (palette col) a ∧
          ∃ f, f ≠ l ∧ col f = a ∧ (x f).2 = M - rk (palette col) a - 1 / 4 := fun {k} h => by
        obtain ⟨q, hq, hf, hk, h⟩ := h
        obtain ⟨g, hg, rfl⟩ := folQ q hq hf
        have h := (h.resolve_right fun h => h.1 (own_mid _)).2
        rw [off_eq] at h
        have ea := (hV.off g hg (fun h' => by rw [h'] at h; norm_num at h)).1
        have hk : rr col g = k := hk
        refine ⟨by rw [← hk]; unfold rr; rw [ea], g, hg, ea, ?_⟩
        have : rr col g = rk (palette col) a := by unfold rr; rw [ea]
        rw [← this]; linarith
      rcases ht with ⟨h | ⟨b, hb, hne, -⟩, -⟩ | ⟨-, ⟨-, k, hk, ht⟩ | ⟨hun, ⟨⟨n1, n2⟩, -⟩ | ⟨-, ht⟩⟩⟩
      · exact absurd h0 h
      · exact absurd ((base_odd ho).1 hb) hne
      · obtain ⟨rfl, f, hf, hfa, hfx⟩ := eo hk
        have et : t.2 = M - rk (palette col) a - (x l).2 := by rw [ht]; unfold row; ring
        have t0 : t.2 ≤ 0 := by linarith [hV.lo]
        refine ⟨by rw [e1, ht, mul_zero], by rw [e2]; nlinarith, by rw [e2]; nlinarith, fun h => absurd hfx (h f hf hfa)⟩
      · exfalso
        rcases hV.pl with h | h | ⟨f, hf, hfa, hfx⟩
        · exact n1 (by linarith)
        · exact n2 _ (rk_pos hV.mem) (rk_le _ _) (by unfold row; linarith)
        · refine hun ⟨rk (palette col) a, ⟨_, memQ f hf, (inn hf).foll, by rw [← hfa], .inl ⟨own_mid _, ?_⟩⟩, fun k hk =>
            (eo hk).1⟩
          rw [off_eq, hfx]; unfold rr; rw [hfa]; ring
      · exact stay ht
    · exfalso
      obtain ⟨s1, j, hj, s2⟩ := SevenSpanMid.serves ho hn hc hl hQ hSv
      exact s2 ((pat_good ho hn C.h2 C.tw hc hl hV.pat s1).2 j hj)
  · left
    refine ⟨fun ⟨c, hcK, hS⟩ => hno ⟨c, hcK, ?_⟩, ?_⟩
    · rw [Length.sight_insert _ hQ rfl]
      exact Length.sound_down _ hS
    have hw : ∀ j, j ≠ l → w ≤ (x j).2 - (x l).2 := fun j hj => hmin _ (inner_tidy (hQ.mem hj) (inn hj)) (inn hj).foll
    have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
    have side : ∀ {d : ℝ}, 0 < d → t = (0 + outward σ 0 (x l).1 * d, 0) → z.1 ≠ 0 ∧ z.2 = (x l).2 := fun {d} hd0 ht => by
      have a1 := Settle.outward_abs (b := 0) (u := (x l).1) hσ (x := d) hd0.le
      rw [sub_zero] at a1
      have a2 : t.1 ≠ 0 := fun h => by
        have h : 0 + outward σ 0 (x l).1 * d = 0 := (congrArg Prod.fst ht).symm.trans h
        rw [h, abs_zero] at a1; exact hd0.ne a1
      have a3 : z.2 = (x l).2 := by rw [e2, ht]; ring
      refine ⟨fun h => ?_, a3⟩
      rw [e1] at h
      have hβ := (mul_eq_zero.1 h).resolve_right a2
      rcases hd with hd | hd
      · rw [hβ] at hd; exact zero_ne_one hd
      · have : Service.sqDist (x l) z = 0 := by unfold Service.sqDist; rw [a3, e1, h0, hβ]; ring
        rw [this] at hd; nlinarith
    unfold BreakAt at hB
    rw [offs_mid, h0, abs_zero] at hB
    rcases hB with ⟨h, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨hd', ⟨-, ht⟩ | ⟨hnd, ht⟩⟩⟩
    · norm_num at h
    · exact .inl (side (d := 2 / 5) (by norm_num) (by rw [h0]; exact ht))
    · exact .inl (side (d := 1 / 2) (by norm_num) (by rw [h0, ht, mul_one_div]))
    · right
      rw [not_le] at hd'
      refine ⟨by rw [e1, ht, mul_zero], by rw [e2, ht]; nlinarith, fun j hj => ?_⟩
      have : ¬ w + 3 / 4 < 0 := fun h => hnd ⟨by norm_num, h⟩
      linarith [hw j hj]

end states

/-! ## The final phase is a clean state -/

section states

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l g f : Fin n} {z : ℝ × ℝ}
  {M M' Ξ L v ρ : ℝ} {k : ℕ} {a : Fin m}

/-- **Places and targets of a final phase** under `Ξ = M + 1/2`, for the one leader on the middle column: only closest followers of the
colour of the leader are off their rows. -/
structure Fin1 (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (M : ℝ) : Prop where
  xr : ∀ j, j ≠ l → M - rr col j - 1 / 4 ≤ (x j).2 ∧ (x j).2 ≤ M - rr col j
  yr : ∀ j, j ≠ l → M - rr col j - 1 / 4 ≤ (y j).2 ∧ (y j).2 ≤ M - rr col j
  y1 : ∀ j, j ≠ l → (y j).1 = (x j).1
  off : ∀ j, j ≠ l → ((x j).2 ≠ M - rr col j ∨ (y j).2 ≠ M - rr col j) → col j = col l ∧ Cls col x l j
  mid : (x l).1 = 0
  yl : y l = x l
  lo : M - rr col l ≤ (x l).2
  hi : (x l).2 ≤ M + 1 / 2
  pl : (x l).2 = M + 1 / 2 ∨ (x l).2 = M - rr col l ∨ ∃ f, f ≠ l ∧ col f = col l ∧ (x f).2 = M - rr col l - 1 / 4
  up : ∀ j, j ≠ l → (x j).2 < (y j).2 → (x l).2 ≤ M - rr col l

/-- **Such a state is clean.** -/
theorem clean_fin (ho : Odd n) (hn : 5 ≤ n) (h2 : ∃ i j, col i ≠ col j) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) {α c : ℝ}
    {p g : Fin n → P} (hFr : Framed α c p g) (hl : Leads (shape n α c p) 0 l)
    (h : Fin1 col (shape n α c p) (shape n α c g) l M) : Clean α c p g col := by
  obtain ⟨-, e, he⟩ := id hFr
  have hc : ∀ j, FCol n (e j) (shape n α c p j).1 := fun j => (he j).1
  generalize hyd : shape n α c g = y at *
  generalize hxd : shape n α c p = x at *
  have inn : ∀ {j}, j ≠ l → Foll n (x j).1 := fun hj => ((foll_iff ho hn hc hl).2 hj).foll
  have hN : Near (x l).1 0 := by unfold Near; rw [h.mid]; norm_num
  have nl : ∀ {f}, Foll n (x f).1 → f ≠ l := fun hf h' => hf 0 hl.1 (h' ▸ hN)
  have ld : ∀ {b l'}, Leads x b l' → b = 0 ∧ l' = l := fun {b l'} hb => by
    obtain rfl := (base_odd ho).1 hb.1
    exact ⟨rfl, SevenSpan.lead_one hn hc hb hl⟩
  have er : ∀ j, rowOf col (M + 1 / 2) j = M - rr col j := fun j => by rw [row_eq]; ring
  have gx : ∀ j, gap col x (M + 1 / 2) j = (x j).2 - (M - rr col j) := fun j => by unfold gap; rw [er]
  have gy : ∀ j, gap col y (M + 1 / 2) j = (y j).2 - (M - rr col j) := fun j => by unfold gap; rw [er]
  have xle : ∀ {j}, j ≠ l → gap col x (M + 1 / 2) j ≤ 0 := fun {j} hj => by rw [gx]; linarith [(h.xr j hj).2]
  have yle : ∀ {j}, j ≠ l → gap col y (M + 1 / 2) j ≤ 0 := fun {j} hj => by rw [gy]; linarith [(h.yr j hj).2]
  have cal : ∀ {f}, f ≠ l → (gap col x (M + 1 / 2) f ≠ 0 ∨ gap col y (M + 1 / 2) f ≠ 0) → Caller col x 0 l f := fun {f} hf h0 => by
    rw [gx, gy, sub_ne_zero, sub_ne_zero] at h0
    obtain ⟨a1, a2⟩ := h.off f hf h0
    exact ⟨inn hf, a1, fun f' hf' hcf => by rw [sub_zero, sub_zero]; exact a2 f' (nl hf') (hcf.trans a1.symm)⟩
  obtain ⟨q, hq, hql⟩ := htw l
  have done : (x l).2 = M - rr col l → LeadDone col x y (M + 1 / 2) 0 l := fun h' =>
    ⟨⟨q, inn hq, hql⟩, Prod.ext h.mid (by rw [h', er]), h.yl⟩
  refine (Six.Service.clean_iff hn h2 htw).2 ⟨hFr, ?_, M + 1 / 2, ?_, ?_⟩ <;> simp only [hxd, hyd]
  · intro b l' hb; obtain ⟨rfl, rfl⟩ := ld hb; exact hN
  · refine .inr ⟨fun f hf => ?_, fun f hf h0 => ⟨0, l, hl, cal (nl hf) (.inl h0), ?_, fun hlt => ?_⟩, fun f hf h0 =>
      ⟨0, l, hl, cal (nl hf) (.inr h0), .inl ⟨lt_of_le_of_ne (yle (nl hf)) h0, own_mid _⟩, fun _ => .inl ho⟩, fun f hf h0 => ?_,
      fun b l' hb => ?_, fun f hf h0 => ⟨fun f' hf' h0' => ?_, fun b l' hb => ?_⟩⟩
    · have hf := nl hf
      obtain ⟨a1, a2⟩ := h.xr f hf
      obtain ⟨b1, b2⟩ := h.yr f hf
      exact ⟨h.y1 f hf, by rw [gx]; exact abs_le.2 ⟨by linarith, by linarith⟩, by rw [gy]; exact abs_le.2 ⟨by linarith, by linarith⟩⟩
    · exact .inl ⟨lt_of_le_of_ne (xle (nl hf)) h0, own_mid _⟩
    · have hf := nl hf
      have a1 := lt_of_le_of_ne (xle hf) h0
      refine done (le_antisymm (h.up f hf ?_) h.lo)
      by_contra hle
      have : gap col y (M + 1 / 2) f ≤ gap col x (M + 1 / 2) f := by rw [gx, gy]; linarith
      nlinarith
    · exact absurd h0 (not_or.2 ⟨not_lt.2 (xle (nl hf)), not_lt.2 (yle (nl hf))⟩)
    · obtain ⟨rfl, rfl⟩ := ld hb
      by_cases hd : (x l').2 = M - rr col l'
      · exact .inl (done hd)
      rcases h.pl with h' | h' | ⟨f, hf, hfl, h'⟩
      · exact .inr (.inl ⟨Prod.ext h.mid h', h.yl⟩)
      · exact absurd h' hd
      · have hr : rr col f = rr col l' := by unfold rr; rw [hfl]
        have hg : gap col x (M + 1 / 2) f = -(1 / 4) := by rw [gx, h', hr]; ring
        refine .inr (.inr (.inl ⟨h.mid, by rw [h.yl]; exact h.mid, by rw [er, h.yl]; exact h.lo, by rw [h.yl], h.hi, f,
          cal hf (.inl (by rw [hg]; norm_num)), Prod.ext (h.y1 f hf) (le_antisymm (not_lt.1 fun hlt => ?_) ?_), by
            rw [hg]; norm_num [abs_of_pos], .inl ⟨by rw [hg]; norm_num, own_mid _⟩⟩))
        · exact hd (le_antisymm (h.up f hf hlt) h.lo)
        · rw [h', ← hr]; exact (h.yr f hf).1
    · exact (cal (nl hf') h0').2.1.trans (cal (nl hf) h0).2.1.symm
    · obtain ⟨rfl, rfl⟩ := ld hb
      have := (cal (nl hf) h0).2.1
      exact ⟨fun hlt => absurd this hlt.ne', fun hlt => absurd this hlt.ne⟩
  · intro b l' hb hno _
    obtain ⟨rfl, rfl⟩ := ld hb
    exact absurd hql (hno q (inn hq))

/-! ## The leader on the middle column, all followers in a pattern -/

/-- **The state while the leader has never left the middle column**, from a start with the pattern of the level `M`. -/
structure Co (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (L M : ℝ) : Prop where
  rt : Rt col x y l L M
  mid : (x l).1 = 0
  yl : (y l).1 = 0 ∨ (y l).2 = (x l).2
  ul : (y l).2 ≤ (x l).2
  nn : ∀ f, f ≠ l → col f ≠ col l → (x f).2 ≠ M - rr col f → ∀ j, j ≠ l → (x j).2 ≤ (y j).2
  up : ∀ j, j ≠ l → col j = col l → Cls col x l j → (x j).2 < (y j).2 → (x l).2 ≤ M - rr col l

theorem Cls.congr (h : Cls col x l j) (hj : j ≠ l) (hab : ∀ j, j ≠ l → (x' j).1 = (x j).1) : Cls col x' l j := fun g hg hc => by
  rw [hab j hj, hab g hg]; exact h g hg hc

namespace Co

variable (h : Co col x y l L M)
include h

theorem dn (hj : j ≠ l) (hlt : (y j).2 < (x j).2) : col j = col l ∧ Cls col x l j := by
  obtain ⟨a, b⟩ := h.rt.dn j hj hlt
  exact ⟨rr_col a, fun g hg hc => b g hg (by unfold rr; rw [hc])⟩

/-- A follower of another colour does not sink. -/
theorem rise (hj : j ≠ l) (hc : col j ≠ col l) : (x j).2 ≤ (y j).2 := not_lt.1 fun hlt => hc (h.dn hj hlt).1

theorem move (hab : ∀ j, j ≠ l → (x' j).1 = (x j).1) (hm : Mv x y x') (h0 : (x' l).1 = 0) : Co col x' y l L M := by
  have hv : (x' l).2 ≤ (x l).2 := hm.le le_rfl h.ul
  refine ⟨h.rt.move hab hm, h0, ?_, hm.ge h.ul le_rfl, fun f hf hcf hne j hj => ?_, fun j hj hcj hC hlt => ?_⟩
  · rcases col_move (F := fun j => j ≠ l) (s := x) hm h.mid h.yl with ⟨-, h' | h'⟩ | hO
    · exact .inl h'
    · exact .inr (h'.1.trans h'.2.symm)
    · exact absurd h0 (left_ne_zero_of_mul hO.side.ne')
  · refine hm.le (h.nn f hf hcf (fun hx => hne ?_) j hj) le_rfl
    have hy : (y f).2 = M - rr col f := le_antisymm (h.rt.fl.yr f hf).2 (hx ▸ h.rise hf hcf)
    exact le_antisymm (hm.le hx.le hy.le) (hm.ge hx.ge hy.ge)
  · refine hv.trans (h.up j hj hcj (hC.congr hj fun g hg => (hab g hg).symm) (not_le.1 fun hle => ?_))
    exact absurd (hm.ge hle le_rfl) (not_le.2 hlt)

theorem foll (C : Ctx col x y e l) (hρ : 0 < ρ) (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j)
    (hT : Turn col x i ρ (y' i)) (hK : Look col x i (y' i)) (hyi : y i = x i) : Co col x y' l L M := by
  have hyl : y' l = y l := hy l (Ne.symm hi)
  have hrt : Rt col x y' l L M := by
    rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h.mid hi C.nw hK with hz | ⟨M', k, S⟩
    · have : y' = y := funext fun j => by
        by_cases hj : j = i
        · rw [hj, hz, hyi]
        · exact hy j hj
      rw [this]; exact h.rt
    · exact h.rt.last C hi hy S
  obtain ⟨-, hF⟩ := foll_look C h.mid hi h.rt.fl.pat hρ hT
  refine ⟨hrt, h.mid, by rw [hyl]; exact h.yl, by rw [hyl]; exact h.ul, fun f hf hcf hne j hj => ?_, fun j hj hcj hC hlt => ?_⟩
  · by_cases hji : j = i
    · subst hji
      rcases hF with ⟨hz, -⟩ | ⟨-, hz, -⟩ | ⟨hN, hS, -⟩
      · rw [hz]
      · exact hz
      · exact absurd (hS.1 f hf fun h' => hcf (h'.trans hN.1)) hne
    · rw [hy j hji]; exact h.nn f hf hcf hne j hj
  · by_cases hji : j = i
    · subst hji
      rcases hF with ⟨hz, -⟩ | ⟨hN, -⟩ | ⟨-, -, -, hz, -⟩
      · rw [hz] at hlt; exact absurd hlt (lt_irrefl _)
      · refine (not_not.1 fun hne => hN ⟨hcj, hC, fun h' => hne (h'.trans ?_)⟩).le
        unfold rr; rw [hcj]
      · exact absurd hlt (not_lt.2 hz)
    · rw [hy j hji] at hlt; exact h.up j hj hcj hC hlt

theorem lead (C : Ctx col x y e l) (hρ : 0 < ρ) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l))
    (hS : Snd col x l → ∃ a, Vw col x l M a) : Co col x y' l L M := by
  have key : ((y' l).1 = 0 ∨ (y' l).2 = (x l).2) ∧ (y' l).2 ≤ (x l).2 := by
    rcases lead_look C h.mid hρ hT with ⟨-, ⟨-, a⟩ | ⟨a, b, -⟩⟩ | ⟨a, b⟩
    · exact ⟨.inr a, a.le⟩
    · exact ⟨.inl a, b⟩
    · obtain ⟨a, hV⟩ := hS a
      obtain ⟨b1, -, b2, -⟩ := b M a hV
      exact ⟨.inl b1, b2⟩
  exact ⟨h.rt.lead hy (.inl ⟨h.mid, key.1⟩), h.mid, key.1, key.2, fun f hf hcf hne j hj => by
    rw [hy j hj]; exact h.nn f hf hcf hne j hj, fun j hj hcj hC hlt => h.up j hj hcj hC (by rwa [hy j hj] at hlt)⟩

/-- **A good view for the true colour of the leader is a final phase.** -/
theorem fin1 (hyl : y l = x l) (hV : Vw col x l M (col l)) : Fin1 col x y l M := by
  have hoff : ∀ j, j ≠ l → ((x j).2 ≠ M - rr col j ∨ (y j).2 ≠ M - rr col j) → col j = col l ∧ Cls col x l j := fun j hj h0 => by
    by_cases hx : (x j).2 = M - rr col j
    · have hy := h0.resolve_left (not_not.2 hx)
      exact h.dn hj (by rw [hx]; exact lt_of_le_of_ne (h.rt.fl.yr j hj).2 hy)
    · exact hV.off j hj hx
  exact ⟨h.rt.fl.xr, h.rt.fl.yr, h.rt.fl.y1, hoff, h.mid, hyl, hV.lo, hV.hi, hV.pl, fun j hj hlt => by
    obtain ⟨a, b⟩ := hoff j hj (.inl fun hx => absurd (h.rt.fl.yr j hj).2 (not_le.2 (hx ▸ hlt)))
    exact h.up j hj a b hlt⟩

/-- All followers on their rows, and the leader at `Ξ` or on its own row: a good view for the true colour. -/
theorem vw_of (hV : Vw col x l M a) (hx : ∀ j, j ≠ l → (x j).2 = M - rr col j)
    (hv : (x l).2 = M + 1 / 2 ∨ (x l).2 = M - rr col l) : Vw col x l M (col l) := by
  have := rr_one col l
  refine ⟨mem_palette col l, hV.near, fun j hj hne => absurd (hx j hj) hne, h.mid, ?_, hV.hi, hv.imp_right .inl⟩
  show M - rr col l ≤ _
  rcases hv with hv | hv <;> linarith

end Co

end states

/-! ## The leader beside the middle column -/

section states

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l g f : Fin n} {z : ℝ × ℝ}
  {M M' Ξ L v ρ : ℝ} {k : ℕ} {a : Fin m}

/-- **The states without a way back**: a robot was called for a wrong rank, or the state is `Silent` or `Called1` of `SevenSpanOdd`. -/
def Lost (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (L : ℝ) : Prop :=
  (∃ i k M, Cl col x y l L i k M) ∨ ∃ s, (∀ j, j ≠ l → (x j).1 = (s j).1) ∧ (∀ j, j ≠ l → L - 1 / 4 ≤ (s j).2) ∧
    (Silent x y s l ∨ ∃ a Ξ k P, Called1 col x y s l a Ξ k P)

theorem Lost.off (h : Lost col x y l L) : (x l).1 ≠ 0 := by
  rcases h with ⟨i, k, M, h⟩ | ⟨s, -, -, h | ⟨a, Ξ, k, P, h⟩⟩
  · exact right_ne_zero_of_mul h.side.ne'
  · exact left_ne_zero_of_mul h.2.side.ne'
  · exact left_ne_zero_of_mul h.out.side.ne'

/-- A tail of `SevenSpanMid` that is not calm. -/
theorem Lost.of_tail (h : Tail col x y l L) (hV : ∀ V, ¬ Calm V x y) : Lost col x y l L := by
  obtain ⟨s, h1, h2, ⟨V, -, h⟩ | h⟩ := h
  · exact absurd h (hV V)
  · exact .inr ⟨s, h1, h2, h⟩

/-- **After a wrong call the leader has no good view.** -/
theorem cl_unseen (h : Cl col x y l L i k M) (C : Ctx col x y e l) : (∀ H, ¬ HomeX x H) ∧ ∀ Ξ, ¬ Srv col x l Ξ := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := sig_facts C.ho (C.onc h.il) (C.fol h.il) h.k1 h.k2 (M + 1 / 2)
  constructor
  · rintro V ⟨v1, v2, -⟩
    obtain ⟨⟨-, v2⟩, v3⟩ := v2 0 l C.hl
    rw [offs_mid] at v2 v3
    obtain ⟨j, hj, hji, -⟩ := fourth C.hn l i i
    have hr := rr_one col j
    rcases v2.lt_or_eq with hlt | heq
    · have a1 := (h.lev hlt).1
      have a2 := v1 j (C.inn hj)
      have a3 := (h.fl.xr j ⟨hj, hji⟩).2
      have a4 := abs_nonneg (x l).1
      linarith
    · refine C.nw ⟨V + 1 / 10, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2 ⟨fun b l' hb => ?_, fun f hf => ?_⟩⟩
      · obtain rfl := (base_odd C.ho).1 hb.1
        obtain rfl := SevenSpan.lead_one C.hn C.hc hb C.hl
        rw [offs_mid]
        exact ⟨heq, by rw [v3, heq]; norm_num⟩
      · rw [v1 f hf]; linarith
  · rintro Ξ ⟨q, hq, ⟨t, t0, t1, ht⟩, -, hall⟩
    have rq := rk_pos (mem_palette col q)
    have sq := sig_facts C.ho (C.onc hq) (C.fol hq) rq (rk_le (palette col) (col q)) Ξ
    obtain ⟨S, hSS⟩ : ∃ S, S = signalFor col x 0 Ξ q := ⟨_, rfl⟩
    change (signalFor col x 0 Ξ q).1 ^ 2 + ((signalFor col x 0 Ξ q).2 - Ξ) ^ 2 = 1 / 9 ∧
      (signalFor col x 0 Ξ q).2 < Ξ ∧ _ at sq
    rw [← hSS] at sq ht
    have e1 : (x l).1 = t * S.1 := by rw [ht]; unfold onWay; simp only; ring
    have e2 : (x l).2 - Ξ = t * (S.2 - Ξ) := by rw [ht]; unfold onWay; simp only; ring
    have hdisc : (x l).1 ^ 2 + ((x l).2 - Ξ) ^ 2 = t ^ 2 / 9 := by
      rw [e1, e2]; linear_combination t ^ 2 * sq.1
    have good : ∃ f, f ≠ l ∧ (x f).2 = M - rr col f ∧ Gd col x Ξ f := by
      by_cases hb : ∃ j, j ≠ l ∧ x l = signalFor col x 0 Ξ j
      · obtain ⟨j, hj, hj'⟩ := hb
        have sj := SevenSpanMid.sig_side C.ho (C.onc hj) (C.fol hj) (rk_pos (mem_palette col j)) (rk_le (palette col) (col j)) Ξ
        have ej : (sig n (palette col).card 0 Ξ (x j).1 (rk (palette col) (col j))).1 = (x l).1 := (congrArg Prod.fst hj').symm
        rw [ej] at sj
        obtain ⟨f, f1, -, f2, f3⟩ := h.exact' C hj sj
        refine ⟨f, f1, f3, ?_⟩
        rcases hall f f1 with h' | h' | ⟨-, -, h'⟩
        · exact .inl h'
        · exact .inr h'
        · exact absurd (same_col C.hc (C.inn f1) (C.inn hj) (sig_dec C.ho (C.onc f1) (C.fol f1) (C.onc hj) (C.fol hj)
            (rk_pos (mem_palette col f)) (rk_le _ _) (rk_pos (mem_palette col j)) (rk_le _ _) (h'.symm.trans hj')).1) f2
      · obtain ⟨f, f1, f2, f3⟩ := h.fl.pat.exact C.ho C.hn C.hc C.hl h.il
        refine ⟨f, f1, f3, ?_⟩
        rcases hall f f1 with h' | h' | ⟨-, -, h'⟩
        · exact .inl h'
        · exact .inr h'
        · exact absurd ⟨f, f1, h'⟩ hb
    obtain ⟨f, f1, f2, f3⟩ := good
    obtain ⟨rfl, hXP⟩ := h.disc C (by rw [hdisc]; nlinarith) (by nlinarith [sq.2.1]) f2 f3
    rw [hXP, p1] at hdisc
    have t1' : t = 1 := by nlinarith
    rw [t1', onWay_one, hXP, hSS] at ht
    obtain ⟨d1, d2⟩ := sig_dec C.ho (C.onc h.il) (C.fol h.il) (C.onc hq) (C.fol hq) h.k1 h.k2 rq (rk_le (palette col) (col q)) ht
    obtain rfl : i = q := same_col C.hc (C.inn h.il) (C.inn hq) d1
    exact h.ne d2

/-- **All last signals were for the right ranks, and the leader is beside the middle column**: outwards or down, or on a ray back to
`(0, M + 1/2)`, and then only closest followers of its colour are off their rows and none of them goes up. -/
structure Bk (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (L M : ℝ) : Prop where
  rt : Rt col x y l L M
  out : (x l).1 ≠ 0
  ld : Out (x l) (y l) (fun j => j ≠ l) (fun j => (0, M - rr col j)) ∨
    ((∃ q t t', q ≠ l ∧ 0 ≤ t' ∧ t' ≤ t ∧ t ≤ 1 ∧ x l = onWay 0 (M + 1 / 2) (signalFor col x 0 (M + 1 / 2) q) t ∧
      y l = onWay 0 (M + 1 / 2) (signalFor col x 0 (M + 1 / 2) q) t') ∧ (∀ j, j ≠ l → (y j).2 ≤ (x j).2) ∧
      ∀ j, j ≠ l → ((x j).2 ≠ M - rr col j ∨ (y j).2 ≠ M - rr col j) → col j = col l ∧ Cls col x l j)

/-- The leader leaves the middle column. -/
theorem Co.leave (h : Co col x y l L M) (hab : ∀ j, j ≠ l → (x' j).1 = (x j).1) (hm : Mv x y x') (h0 : (x' l).1 ≠ 0) :
    Bk col x' y l L M := by
  have hr := h.rt.move hab hm
  rcases col_move (F := fun j => j ≠ l) (s := fun j => (0, M - rr col j)) hm h.mid h.yl with ⟨a, -⟩ | hO
  · exact absurd a h0
  · exact ⟨hr, h0, .inl hO⟩

/-- **A move**: the leader stays beside the column, or it is back at `(0, M + 1/2)` in a final phase. -/
theorem Bk.move (h : Bk col x y l L M) (C : Ctx col x y e l) (hab : ∀ j, j ≠ l → (x' j).1 = (x j).1) (hm : Mv x y x') :
    Bk col x' y l L M ∨ Fin1 col x' y l M := by
  have hr := h.rt.move hab hm
  rcases h.ld with hO | ⟨⟨q, t, t', hq, t0, tt, t1, e1, e2⟩, hdn, hoff⟩
  · obtain ⟨β, b0, b1, hx⟩ := hm l
    have hO' := hO.move b0 b1
    rw [← hx] at hO'
    exact .inl ⟨hr, left_ne_zero_of_mul hO'.side.ne', .inl hO'⟩
  obtain ⟨β, b0, b1, hx⟩ := hm l
  have es : signalFor col x' 0 (M + 1 / 2) q = signalFor col x 0 (M + 1 / 2) q := by unfold signalFor; rw [hab q hq]
  have s0 : t' ≤ t + β * (t' - t) := by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 tt)]
  have s1 : t + β * (t' - t) ≤ 1 := by nlinarith [mul_nonneg b0 (sub_nonneg.2 tt)]
  have ex : x' l = onWay 0 (M + 1 / 2) (signalFor col x' 0 (M + 1 / 2) q) (t + β * (t' - t)) := by
    rw [es, hx, e1, e2]; unfold partWay onWay; ext <;> simp only <;> ring
  have hdn' : ∀ j, j ≠ l → (y j).2 ≤ (x' j).2 := fun j hj => hm.ge (hdn j hj) le_rfl
  have hoff' : ∀ j, j ≠ l → ((x' j).2 ≠ M - rr col j ∨ (y j).2 ≠ M - rr col j) → col j = col l ∧ Cls col x' l j := fun j hj h0 => by
    have : (x j).2 ≠ M - rr col j ∨ (y j).2 ≠ M - rr col j := by
      by_contra hno
      push Not at hno
      exact h0.elim (fun h' => h' (le_antisymm (hm.le hno.1.le hno.2.le) (hm.ge hno.1.ge hno.2.ge))) fun h' => h' hno.2
    obtain ⟨a, b⟩ := hoff j hj this
    exact ⟨a, b.congr hj hab⟩
  by_cases h0 : (x' l).1 = 0
  · right
    have sq := (sig_facts C.ho (C.onc hq) (C.fol hq) (rk_pos (mem_palette col q)) (rk_le (palette col) (col q)) (M + 1 / 2)).2.2.2.1
    have t2 : t + β * (t' - t) = 0 := by
      have e3 : (x' l).1 = (t + β * (t' - t)) * (signalFor col x 0 (M + 1 / 2) q).1 := by
        rw [ex, es]; unfold onWay; simp only; ring
      rw [e3] at h0
      exact (mul_eq_zero.1 h0).resolve_right sq
    have t3 : t' = 0 := le_antisymm (t2 ▸ s0) t0
    have x0 : x' l = (0, M + 1 / 2) := by rw [ex, t2, onWay_zero]
    have y0 : y l = (0, M + 1 / 2) := by rw [e2, t3, onWay_zero]
    have := rr_one col l
    refine ⟨hr.fl.xr, hr.fl.yr, hr.fl.y1, hoff', by rw [x0], y0.trans x0.symm, ?_, by rw [x0], .inl (by rw [x0]), fun j hj hlt =>
      absurd hlt (not_lt.2 (hdn' j hj))⟩
    rw [x0]; show _ ≤ M + 1 / 2; linarith
  · exact .inl ⟨hr, h0, .inr ⟨⟨q, _, t', hq, t0, s0, s1, ex, by rw [es]; exact e2⟩, hdn', hoff'⟩⟩


/-- **A *Look* of a follower** then changes nothing, or it is a call and there is no way back. -/
theorem Bk.foll (h : Bk col x y l L M) (C : Ctx col x y e l) (hgl : g ≠ l) (hg : y g = x g) (hy : ∀ j, j ≠ g → y' j = y j)
    (hK : Look col x g (y' g)) : y' g = x g ∨ Lost col x y' l L := by
  have h0 := h.out
  have hyl : y' l = y l := hy l (Ne.symm hgl)
  have hr := h.rt
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hgl C.nw hK with hz | ⟨Ξ, k, k1, k2, hX, hG, r1, r2, z1, z2, z3⟩
  · exact .inl hz
  obtain ⟨p1, p2, p3, p4, p5⟩ := sig_facts C.ho (C.onc hgl) (C.fol hgl) k1 k2 Ξ
  rw [← hX] at p1 p2 p3 p4 p5
  obtain ⟨u1, u2⟩ := hr.fl.xr g hgl
  have hpat : Pat col x (fun j => j ≠ l ∧ j ≠ g) M := hr.fl.pat.mono fun j hj => hj.1
  obtain ⟨f, f1, f2, f3⟩ := hpat.exact C.ho C.hn C.hc C.hl hgl
  have rf := rr_one col f
  have right : Ξ = M + 1 / 2 → k = rr col g → y' g = x g := fun hΞ hk => by
    subst hΞ; subst hk
    refine Prod.ext z1 (le_antisymm z3 (le_trans ?_ z2))
    unfold row; linarith
  rcases h.ld with hO | ⟨⟨q, t, t', hq, t0, tt, t1, e1, -⟩, -, -⟩
  swap
  · have sq := sig_facts C.ho (C.onc hq) (C.fol hq) (rk_pos (mem_palette col q)) (rk_le (palette col) (col q)) (M + 1 / 2)
    have ht0 := t0.trans tt
    rcases SevenSpanMid.gd_exact f3 (hG f f1 f2) with rfl | rfl
    · have := SevenSpanMid.way_one sq.1 p1 ht0 e1
      obtain ⟨d1, d2⟩ := sig_dec C.ho (C.onc hgl) (C.fol hgl) (C.onc hq) (C.fol hq) k1 k2 (rk_pos (mem_palette col q))
        (rk_le (palette col) (col q)) (hX.symm.trans this)
      obtain rfl : g = q := same_col C.hc (C.inn hgl) (C.inn hq) d1
      exact .inl (right rfl d2)
    · exfalso
      have e2 : (x l).2 = M + 1 / 2 + t * ((signalFor col x 0 (M + 1 / 2) q).2 - (M + 1 / 2)) := congrArg Prod.snd e1
      have s3 : M + 1 / 2 - 1 / 3 < (signalFor col x 0 (M + 1 / 2) q).2 := sq.2.2.1
      nlinarith
  rcases SevenSpanMid.gd_exact f3 (hG f f1 f2) with rfl | rfl
  · by_cases hk : k = rr col g
    · exact .inl (right rfl hk)
    refine .inr (.inl ⟨g, k, M, hgl, k1, k2, hk, (hr.fl.mono fun j hj => hj.1).look fun j hj => hy j hj.2, z1, ?_, ?_, ?_,
      fun hlt => ?_⟩)
    · rw [hyl]; exact ⟨hO.side, fun h' => ⟨(hO.near h').1, (hO.near h').2.1, fun _ _ hf => hf.elim⟩, hO.far⟩
    · rw [← hX]; have := sq_pos_of_ne_zero h0; nlinarith
    · rw [← hX]
    · rw [← hX, hyl]
      refine ⟨rfl, le_antisymm (hO.near hlt).2.1 (not_lt.1 fun hz => ?_)⟩
      have := (hO.near hlt).2.2 hz f f1
      simp only at this
      linarith
  · have all : ∀ j, j ≠ l → j ≠ g → rr col j = rr col f ∧ (x j).2 = M - rr col f := fun j hj hjg => by
      obtain ⟨a1, a2⟩ := hpat.1 j ⟨hj, hjg⟩
      obtain ⟨b1, b2⟩ := SevenSpanMid.gd_low a1 a2 (hG j hj hjg)
      exact ⟨b1, by rw [b2, b1]⟩
    have hne : rr col f ≠ rr col g := fun hfg => by
      obtain ⟨p, q, hp, hq, hpq⟩ := two_ranks C.h2 C.tw l
      have key : ∀ p, p ≠ l → rr col p = rr col f := fun p hp => by
        by_cases hpg : p = g
        · rw [hpg, hfg]
        · exact (all p hp hpg).1
      exact hpq ((key p hp).trans (key q hq).symm)
    have idle : ∀ j, j ≠ l → y j = x j := fun j hj => by
      by_cases hjg : j = g
      · rw [hjg]; exact hg
      · obtain ⟨b1, b2⟩ := all j hj hjg
        refine Prod.ext (hr.fl.y1 j hj) (le_antisymm (by rw [b2, ← b1]; exact (hr.fl.yr j hj).2) (not_lt.1 fun hlt => ?_))
        exact SevenSpanMid.no_twin C.tw (fun j hj hjg => (all j hj hjg).1) (b1.symm.trans (hr.dn j hj hlt).1) hne
    refine .inr (.inr ⟨x, fun _ _ => rfl, fun j hj => hr.low hj, .inr ⟨g, _, k, _, C.called idle h0 hgl ?_ k1 k2 hX hG r1 r2 hy⟩⟩)
    exact ⟨hO.side, fun h' => ⟨(hO.near h').1, (hO.near h').2.1, fun _ j hj => by rw [(all j hj.1 hj.2).2]; linarith⟩, hO.far⟩

/-- **A *Look* of the leader** keeps these states. -/
theorem Bk.lead (h : Bk col x y l L M) (C : Ctx col x y e l) (hy : ∀ j, j ≠ l → y' j = y j) (hK : Look col x l (y' l)) :
    Bk col x y' l L M := by
  have h0 := h.out
  have hr := h.rt
  have out : Out (x l) (y' l) (fun j => j ≠ l) (fun j => (0, M - rr col j)) → Bk col x y' l L M := fun hO =>
    ⟨hr.lead hy (.inr (.inl hO)), h0, .inl hO⟩
  rcases SevenSpanMid.off_look C.ho C.hn C.hc C.hl h0 hK with ⟨V, v1, -, -⟩ | hw | ⟨hN, Ξ, hS, hz | ⟨hG, ⟨M', hP, β, b0, b1, hz⟩ | ⟨Ξ', a, j, hj, hj'⟩⟩⟩ | hO
  · exfalso
    obtain ⟨p, q, hp, hq, hpq⟩ := two_ranks C.h2 C.tw l
    obtain ⟨p1, p2⟩ := hr.fl.xr p hp
    obtain ⟨q1, q2⟩ := hr.fl.xr q hq
    rw [v1 p hp] at p1 p2
    rw [v1 q hq] at q1 q2
    exact hpq (nat_near (by linarith) (by linarith))
  · exact absurd hw C.nw
  · exact out (by rw [hz]; exact Out.self h0)
  · obtain ⟨rfl, hrow⟩ := hr.gd C hG
    obtain ⟨i, hi, -⟩ := fourth C.hn l l l
    obtain rfl := pat_one C.ho C.hn C.hc C.hl hi (hr.fl.pat.mono fun j hj => hj.1) (hP.mono fun j hj => hj.1)
    obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -⟩ := hS
    have hx : ∀ j, j ≠ l → (x j).2 = M - rr col j := fun j hj => by rw [hrow j hj, row_eq]; ring
    have hray : ∃ q t t', q ≠ l ∧ 0 ≤ t' ∧ t' ≤ t ∧ t ≤ 1 ∧ x l = onWay 0 (M + 1 / 2) (signalFor col x 0 (M + 1 / 2) q) t ∧
        y' l = onWay 0 (M + 1 / 2) (signalFor col x 0 (M + 1 / 2) q) t' := by
      refine ⟨q, t, t * (1 - β), hq, mul_nonneg t0 (sub_nonneg.2 b1), by nlinarith [mul_nonneg t0 b0], t1, ht, ?_⟩
      rw [hz]
      have e1 := congrArg Prod.fst ht
      have e2 := congrArg Prod.snd ht
      unfold onWay at e1 e2 ⊢
      unfold partWay
      simp only at e1 e2
      ext <;> simp only
      · rw [e1]; ring
      · rw [e2]; ring
    refine ⟨hr.lead hy (.inr (.inr hray)), h0, .inr ⟨hray, fun j hj => ?_, fun j hj hne => ?_⟩⟩
    · rw [hy j hj, hx j hj]; exact (hr.fl.yr j hj).2
    · have hne := hne.resolve_left (not_not.2 (hx j hj))
      rw [hy j hj] at hne
      obtain ⟨a, b⟩ := hr.dn j hj (by rw [hx j hj]; exact lt_of_le_of_ne (hr.fl.yr j hj).2 hne)
      exact ⟨rr_col a, fun g hg hc => b g hg (by unfold rr; rw [hc])⟩
  · exact absurd ((hr.gd C a).2 j hj) hj'
  · exact out ⟨hO.side, fun h' => ⟨(hO.near h').1, (hO.near h').2.1, fun hz j hj =>
      ((hO.near h').2.2 hz j hj).trans (hr.fl.xr j hj).2⟩, hO.far⟩

/-- A state after a wrong last signal shows no pattern of all followers. -/
theorem wr_pat (h : Wr col x y l L i k M) (C : Ctx col x y e l) : ¬ Pat col x (fun j => j ≠ l) M' := fun h' =>
  SevenSpanMid.wrong_pat C.ho C.hn C.hc C.hl h.il h.pat h.xi.1 h.xi.2 h.ne h'

/-- **The same after a wrong last signal**, for a *Look* of a follower. -/
theorem wr_foll (h : Wr col x y l L i k M) (C : Ctx col x y e l) (h0 : (x l).1 ≠ 0) (hgl : g ≠ l) (hg : y g = x g)
    (hy : ∀ j, j ≠ g → y' j = y j) (hK : Look col x g (y' g)) : y' g = x g ∨ Lost col x y' l L := by
  have hO := h.ld.resolve_left fun h' => h0 h'.1
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hgl C.nw hK with hz | ⟨Ξ, k', k1, k2, hX, hG, r1, r2, -, -, -⟩
  · exact .inl hz
  refine .inr (.inr ⟨x, fun _ _ => rfl, fun j hj => h.low hj, .inr ⟨g, Ξ, k', _, C.called (i := g) (Ξ := Ξ) (k := k') ?_ h0 hgl ?_
    k1 k2 hX hG r1 r2 hy⟩⟩)
  all_goals
    have hfa := sig_facts C.ho (C.onc hgl) (C.fol hgl) k1 k2 Ξ
    rw [← hX] at hfa
    obtain ⟨-, p2, p3, -, p5⟩ := hfa
  · intro j hj
    by_cases hji : j = i
    · subst hji
      by_cases hgj : g = j
      · rw [← hgj]; exact hg
      · exact (h.other C hgl hgj hG p3 p2 (by linarith)).1
    · exact h.idle j hj hji
  · by_cases hgi : g = i
    · subst hgi; exact hO
    · have ho := (h.other C hgl hgi hG p3 p2 (by linarith)).2
      exact ⟨hO.side, fun h' => ⟨(hO.near h').1, (hO.near h').2.1, fun _ j hj => by rw [ho j hj.1 hj.2]; linarith⟩, hO.far⟩

/-- **The states with the leader beside the middle column.** -/
def Off (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (L : ℝ) : Prop :=
  Lost col x y l L ∨ (x l).1 ≠ 0 ∧ ((∃ i k M, Wr col x y l L i k M) ∨ ∃ M, Bk col x y l L M)

theorem Off.ne (h : Off col x y l L) : (x l).1 ≠ 0 := h.elim (fun h => h.off) fun h => h.1

/-- **The states with the leader on the middle column and no pattern of all followers.** -/
def Np (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (L : ℝ) : Prop :=
  (x l).1 = 0 ∧ (∀ M, ¬ Pat col x (fun j => j ≠ l) M) ∧ (Fz col x y l L ∨ ∃ i k M, Wr col x y l L i k M)

/-- **One event without a pattern**: no pattern comes up. -/
theorem Np.step (h : Np col x y l L) (C : Ctx col x y e l) (C' : Ctx col x' y' e l) (hab : ∀ j, j ≠ l → (x' j).1 = (x j).1)
    (hE : Event col x y x' y') (hV : ∀ V, ¬ Calm V x' y') : Np col x' y' l L ∨ Off col x' y' l L := by
  obtain ⟨-, hP, hs⟩ := h
  have hP' : ∀ M, ¬ Pat col x' (fun j => j ≠ l) M := fun M hM => by
    rcases ev_cases hE with ⟨-, hm⟩ | ⟨-, -, hx, -⟩
    · rcases hs with h | ⟨i, k, M', h⟩
      · exact hP M (hM.congr fun j hj => (hm.fix (h.idle j hj)).symm)
      · have hw := h.move hab hm
        exact SevenSpanMid.wrong_pat C'.ho C'.hn C'.hc C'.hl hw.il hw.pat hw.xi.1 hw.xi.2 hw.ne hM
    · exact hP M (hx ▸ hM)
  have hJ : Jv col x' y' l L := by
    rcases hs with h | ⟨i, k, M, h⟩
    · exact h.step C hE
    · exact h.step C hab hE
  rcases hJ with h | ⟨i, k, M, h⟩ | ⟨M, h⟩ | h | h
  · exact .inl ⟨h.mid, hP', .inl h⟩
  · by_cases h0 : (x' l).1 = 0
    · exact .inl ⟨h0, hP', .inr ⟨i, k, M, h⟩⟩
    · exact .inr (.inr ⟨h0, .inl ⟨i, k, M, h⟩⟩)
  · exact absurd h.fl.pat (hP' M)
  · exact .inr (.inl (.inl h))
  · exact .inr (.inl (Lost.of_tail h hV))

/-- **In such a state the leader has no good view.** -/
theorem Np.unseen (h : Np col x y l L) (C : Ctx col x y e l) (hyl : y l = x l) : ¬ ((∃ H, HomeX x H) ∨ Snd col x l) := by
  obtain ⟨h0, hP, hs⟩ := h
  rintro (⟨H, -, -, b, l₁, h1, h2⟩ | hS)
  · obtain rfl := (base_odd C.ho).1 h1.1
    obtain rfl := SevenSpan.lead_one C.hn C.hc h1 C.hl
    exact h2 h0
  · rcases seen_col C.ho C.hn C.tw C.hc C.hl h0 hS with ⟨M, a, hV⟩ | hG
    · exact hP M hV.pat
    · refine C.nm (Ctx.idle ?_ hyl) h0 _ rfl hG
      rcases hs with h | ⟨i, k, M, h⟩
      · exact h.idle
      · exact h.still C hG

end states

/-! ## Runs: the leader beside the middle column -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c L M : ℝ} {l : Fin w.1.n} {e : Fin w.1.n ≃ Fin w.1.n}
  {s t u v T : ℕ} {a : Fin w.1.m} {f g : Fin w.1.n}

theorem look_of {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {i : Fin n} {ρ : ℝ} {z : ℝ × ℝ} (h : Turn col x i ρ z) :
    Look col x i z := by
  obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := h
  exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩

/-- One event: all robots move or rest, or one robot looks. -/
theorem ev (S : SevenQuiet.Solo r α c e l) (t : ℕ) :
    (tgt r α c (t + 1) = tgt r α c t ∧ Mv (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) ∧ ∀ i, ¬ r.Looks t i) ∨
    ∃ i, r.Looks t i ∧ tgt r α c t i = plc r α c t i ∧ plc r α c (t + 1) = plc r α c t ∧
      (∀ j, j ≠ i → tgt r α c (t + 1) j = tgt r α c t j) ∧ Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i) := by
  by_cases h : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := h
    obtain ⟨a1, a2, a3⟩ := S.look hi
    refine .inr ⟨i, hi, a1, a2, fun j hj => ?_, a3⟩
    rcases S.one t j with ⟨-, -, -, -, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd (SevenNoSink.looks_same h hi) hj
  · push Not at h
    have k := fun j => (S.one t j).resolve_right fun h' => h j h'.1
    exact .inl ⟨funext fun j => by obtain ⟨-, -, -, -, h⟩ := k j; exact h, fun j => by
      obtain ⟨β, b0, b1, h, -⟩ := k j; exact ⟨β, b0, b1, h⟩, h⟩

theorem cols (S : SevenQuiet.Solo r α c e l) (D : Odds r α c l) (s t : ℕ) (j : Fin w.1.n) (hj : j ≠ l) :
    (plc r α c t j).1 = (plc r α c s j).1 :=
  S.column t ((foll_iff D.odd D.n5 (S.cells s) (S.lead s)).2 hj)

/-- An idle state with a good view of a leader beside the middle column is over. -/
theorem idle_over (D : Odds r α c l) (S : SevenQuiet.Solo r α c e l) (hO : ∀ u ≤ T, ¬ Over r α c u) (ht : t ≤ T)
    (hyx : tgt r α c t = plc r α c t) (h0 : (plc r α c t l).1 ≠ 0) :
    ¬ ((∃ H, HomeX (plc r α c t) H) ∨ Snd w.1.col (plc r α c t) l) := by
  obtain ⟨-, X⟩ := D.open_ctx S hO ht
  rintro (⟨H, hH⟩ | hS)
  · refine hO t ht (.inr (.inr ⟨H, (SevenOver.homeAt_iff (SevenSpan.image_iff _)).2 (by rw [add_zero]; exact hH),
      fun f hf => ?_, fun b l₁ h1 => ?_⟩))
    · show (tgt r α c t f).2 = H
      rw [hyx]; exact hH.1 f hf
    · obtain ⟨h3, h4⟩ := hH.2.1 b l₁ h1
      show (0 ≤ offs b (tgt r α c t l₁).1 ∧ offs b (tgt r α c t l₁).1 ≤ offs b (plc r α c t l₁).1) ∧
        (tgt r α c t l₁).2 = H + offs b (tgt r α c t l₁).1 / 4
      rw [hyx]; exact ⟨⟨h3.1, le_rfl⟩, h4⟩
  · obtain ⟨hN, Ξ, h3⟩ := SevenOdd.seen_off D.odd D.n5 (S.cells t) (S.lead t) h0 hS
    exact X.ns hyx h0 hN Ξ h3

/-- **In a state without a way back the leader has no good view.** -/
theorem lost_unseen (D : Odds r α c l) (S : SevenQuiet.Solo r α c e l) (hO : ∀ u ≤ T, ¬ Over r α c u) (ht : t ≤ T)
    (h : Lost w.1.col (plc r α c t) (tgt r α c t) l L) (hyl : tgt r α c t l = plc r α c t l) :
    ¬ ((∃ H, HomeX (plc r α c t) H) ∨ Snd w.1.col (plc r α c t) l) := by
  have h0 := h.off
  obtain ⟨⟨-, hW⟩, X⟩ := D.open_ctx S hO ht
  have hW : ¬ ∃ h, WaitX (plc r α c t) h := fun h => X.nw (SevenMixed.wait_x.2 h)
  rcases h with ⟨i, k, M, h⟩ | ⟨s, hs, -, h | ⟨a, Ξ, k, P, h⟩⟩
  · obtain ⟨h1, h2⟩ := cl_unseen h X
    rintro (⟨H, hH⟩ | hS)
    · exact h1 H hH
    · obtain ⟨-, Ξ, h3⟩ := SevenOdd.seen_off D.odd D.n5 (S.cells t) (S.lead t) h0 hS
      exact h2 Ξ h3
  · exact idle_over D S hO ht (Ctx.idle (fun j hj => (h.1 j hj).2.trans (h.1 j hj).1.symm) hyl) h0
  · rintro (⟨H, hH⟩ | hS)
    · exact SevenOdd.called_away D.odd D.n5 (S.cells t) (S.lead t) hW h hs hH
    · obtain ⟨-, Ξ', h3⟩ := SevenOdd.seen_off D.odd D.n5 (S.cells t) (S.lead t) h0 hS
      exact SevenOdd.called_unseen D.odd D.n5 (S.cells t) (S.lead t) hs h hyl h3

/-- **One event with the leader beside the middle column** in an open run: it does not come back; a follower that looks is at rest then,
or there is no way back. -/
theorem off_step (D : Odds r α c l) (S : SevenQuiet.Solo r α c e l) (hO : ∀ u ≤ T, ¬ Over r α c u) (ht : t + 1 ≤ T)
    (h : Off w.1.col (plc r α c t) (tgt r α c t) l L) :
    Off w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) l L ∧
      (Lost w.1.col (plc r α c t) (tgt r α c t) l L → Lost w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) l L) ∧
      ∀ g, g ≠ l → r.Looks t g → Lost w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) l L ∨
        tgt r α c (t + 1) g = plc r α c (t + 1) g := by
  obtain ⟨⟨-, hW⟩, X⟩ := D.open_ctx S hO (show t ≤ T by omega)
  have hE := SevenSpan.run_units D.adm D.n5 D.two (D.framed t)
  have hab := cols S D t (t + 1)
  have hV : ∀ V, ¬ Calm V (plc r α c (t + 1)) (tgt r α c (t + 1)) := fun V h => hO _ ht (D.over_of_calm h)
  have lost : Lost w.1.col (plc r α c t) (tgt r α c t) l L → Lost w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) l L := by
    rintro (⟨i, k, M, h⟩ | ⟨s, hs, hL, h⟩)
    · exact .inl ⟨i, k, M, h.step X hab hE⟩
    · exact Lost.of_tail ⟨s, fun j hj => (hab j hj).trans (hs j hj), hL,
        SevenSpanOdd.inv_step D.odd D.n5 (S.cells t) (S.lead t) hs hL X.nw X.ns h hE⟩ hV
  rcases h with h | ⟨h0, h⟩
  · exact ⟨.inl (lost h), lost, fun _ _ _ => .inl (lost h)⟩
  have only : ∀ {P : Prop}, P → P ∧ (Lost w.1.col (plc r α c t) (tgt r α c t) l L →
      Lost w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) l L) := fun h => ⟨h, lost⟩
  have hE' := ev S t
  rcases hE' with ⟨hy, hm, hno⟩ | ⟨i, hi, hyi, hx, hy, hT⟩
  · refine ⟨?_, lost, fun g _ hg => absurd hg (hno g)⟩
    rw [hy]
    rcases h with ⟨i, k, M, h⟩ | ⟨M, h⟩
    · have hO' := h.ld.resolve_left fun h' => h0 h'.1
      obtain ⟨β, b0, b1, hx⟩ := hm l
      have hO' := hO'.move b0 b1
      rw [← hx] at hO'
      exact .inr ⟨left_ne_zero_of_mul hO'.side.ne', .inl ⟨i, k, M, h.move hab hm⟩⟩
    · rcases h.move X hab hm with h | h
      · exact .inr ⟨h.out, .inr ⟨M, h⟩⟩
      · rw [← hy] at h
        exact absurd (.inl (clean_fin D.odd D.n5 D.two w.2.2.2 (D.framed (t + 1)) (S.lead (t + 1)) h)) (hO _ ht)
  by_cases hil : i = l
  · subst hil
    refine ⟨?_, lost, fun g hg hg' => absurd (SevenNoSink.looks_same hg' hi) hg⟩
    rcases h with ⟨i, k, M, h⟩ | ⟨M, h⟩
    · rcases h.step X hab hE with h' | ⟨i', k', M', h'⟩ | ⟨M', h'⟩ | h' | h'
      · exact absurd (hx ▸ h'.mid) h0
      · exact .inr ⟨by rw [hx]; exact h0, .inl ⟨i', k', M', h'⟩⟩
      · exact absurd (hx ▸ h'.fl.pat) (wr_pat h X)
      · exact .inl (.inl h')
      · exact .inl (Lost.of_tail h' hV)
    · rw [hx]
      exact .inr ⟨h0, .inr ⟨M, h.lead X hy (look_of hT)⟩⟩
  · have key : tgt r α c (t + 1) i = plc r α c t i ∨ Lost w.1.col (plc r α c t) (tgt r α c (t + 1)) l L := by
      rcases h with ⟨i', k, M, h⟩ | ⟨M, h⟩
      · exact wr_foll h X h0 hil hyi hy (look_of hT)
      · exact h.foll X hil hyi hy (look_of hT)
    rw [hx]
    rw [hx] at lost
    rcases key with hz | hL
    · have hyy : tgt r α c (t + 1) = tgt r α c t := funext fun j => by
        by_cases hj : j = i
        · rw [hj, hz, hyi]
        · exact hy j hj
      exact ⟨by rw [hyy]; exact .inr ⟨h0, h⟩, lost, fun g _ hg => .inr (by rw [SevenNoSink.looks_same hg hi]; exact hz)⟩
    · exact ⟨.inl hL, lost, fun _ _ _ => .inl hL⟩

theorem off_run (D : Odds r α c l) (S : SevenQuiet.Solo r α c e l) (hO : ∀ u ≤ T, ¬ Over r α c u)
    (h : Off w.1.col (plc r α c s) (tgt r α c s) l L) (hst : s ≤ t) (ht : t ≤ T) :
    Off w.1.col (plc r α c t) (tgt r α c t) l L := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact (off_step D S hO ht (ih (by omega))).1

/-- **One epoch after the leader has left the column** all followers are at rest, or there is no way back. -/
theorem off_rest (D : Odds r α c l) (S : SevenQuiet.Solo r α c e l) (hO : ∀ u ≤ T, ¬ Over r α c u)
    (h : Off w.1.col (plc r α c s) (tgt r α c s) l L) (hE : r.EpochsBetween 1 s u) (hut : u ≤ t) (ht : t ≤ T) :
    Lost w.1.col (plc r α c t) (tgt r α c t) l L ∨ ∀ g, g ≠ l → tgt r α c t g = plc r α c t g := by
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hL, hg⟩ := hno
  push Not at hg
  obtain ⟨g, hgl, hg⟩ := hg
  obtain ⟨a, h1, h2, h3⟩ := SevenQuiet.looks_in hE g
  have key : ∀ v, a + 1 ≤ v → v ≤ t → Lost w.1.col (plc r α c v) (tgt r α c v) l L ∨ tgt r α c v g = plc r α c v g := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => exact fun _ => (off_step D S hO (by omega) (off_run D S hO h h1 (by omega))).2.2 g hgl h3
    | succ v hv ih =>
      intro hvt
      obtain ⟨-, k1, k2⟩ := off_step D S hO (show v + 1 ≤ T by omega) (off_run D S hO h (by omega) (by omega))
      rcases ih (by omega) with h4 | h4
      · exact .inl (k1 h4)
      · rcases ev S v with ⟨hy, hm, -⟩ | ⟨i, hi, -, hx, hy, -⟩
        · right; rw [hy, hm.fix h4, h4]
        · by_cases hig : g = i
          · subst hig; exact k2 g hgl hi
          · right; rw [hy g hig, hx, h4]
  rcases key t (by omega) le_rfl with h | h
  · exact hL h
  · exact hg h

/-- **A stretch without a good view of the leader ends**: `SevenQuietOdd.quiet_ends` for the one leader. -/
theorem seen_in (D : Odds r α c l) (S : SevenQuiet.Solo r α c e l) (hO : ∀ u ≤ T, ¬ Over r α c u) (hu : u ≤ T)
    (hE : r.EpochsBetween (267 * SevenStartEnds.size δ w.1) s u) : ∃ t, s ≤ t ∧ t < u ∧ r.Looks t l ∧
      ((∃ H, HomeX (plc r α c t) H) ∨ Snd w.1.col (plc r α c t) l) := by
  by_contra hno
  obtain ⟨u', hu', h⟩ := SevenQuietOdd.quiet_ends D.pos w D.n5 D.odd D.two r D.adm D.frame hE fun l' t h1 h2 h3 h4 => by
    obtain ⟨h5, ⟨b, hb⟩, -⟩ := h3
    obtain ⟨rfl, rfl⟩ := S.third hb
    exact hno ⟨t, h1, h2, h5, SevenMixed.Duo.sees_iff.1 h4⟩
  exact hO u' (hu'.trans hu) h

/-- **After the leader has left the middle column the start is over in time.** -/
theorem off_over (D : Odds r α c l) (S : SevenQuiet.Solo r α c e l) (hO : ∀ u ≤ T, ¬ Over r α c u)
    (h : Off w.1.col (plc r α c s) (tgt r α c s) l L)
    (hE : r.EpochsBetween (1 + 267 * SevenStartEnds.size δ w.1) s T) : False := by
  obtain ⟨u, h1, h2⟩ := epochs_add 1 hE
  obtain ⟨t, t1, t2, t3, t4⟩ := seen_in D S hO le_rfl h2
  have hyl := (S.look t3).1
  rcases off_rest D S hO h h1 t1 t2.le with h' | h'
  · exact lost_unseen D S hO t2.le h' hyl t4
  · exact idle_over D S hO t2.le (Ctx.idle h' hyl) (off_run D S hO h ((epochs_le h1).trans t1) t2.le).ne t4

end runs

/-! ## Runs: the leader on the middle column -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c L M : ℝ} {l : Fin w.1.n} {e : Fin w.1.n ≃ Fin w.1.n}
  {s t u v T N : ℕ} {a : Fin w.1.m} {f g : Fin w.1.n}

/-- **An open run up to `T` in which the leader has not left the middle column**, from a start with a pattern. -/
structure Stays (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (e : Fin w.1.n ≃ Fin w.1.n) (L M : ℝ) (T : ℕ) :
    Prop where
  D : Odds r α c l
  S : SevenQuiet.Solo r α c e l
  op : ∀ u ≤ T, ¬ Over r α c u
  co : ∀ t ≤ T, Co w.1.col (plc r α c t) (tgt r α c t) l L M

namespace Stays

variable (R : Stays r α c l e L M T)
include R

theorem ctx (ht : t ≤ T) : Ctx w.1.col (plc r α c t) (tgt r α c t) e l := (R.D.open_ctx R.S R.op ht).2

/-- The true colour of the leader is not that of a good view: the start would be over. -/
theorem not_own (ht : t ≤ T) (hyl : tgt r α c t l = plc r α c t l) : ¬ Vw w.1.col (plc r α c t) l M (w.1.col l) := fun h =>
  R.op t ht (.inl (clean_fin R.D.odd R.D.n5 R.D.two w.2.2.2 (R.D.framed t) (R.S.lead t) ((R.co t ht).fin1 hyl h)))

/-- **A good view** shows the level `M`, for another colour than that of the leader. -/
theorem good (ht : t ≤ T) (hyl : tgt r α c t l = plc r α c t l) (hS : Snd w.1.col (plc r α c t) l) :
    ∃ a, a ≠ w.1.col l ∧ Vw w.1.col (plc r α c t) l M a := by
  have X := R.ctx ht
  have h := R.co t ht
  rcases seen_col X.ho X.hn X.tw X.hc X.hl h.mid hS with ⟨M', a, hV⟩ | hG
  · obtain ⟨i, hi, -⟩ := fourth X.hn l l l
    obtain rfl := pat_one X.ho X.hn X.hc X.hl hi (hV.pat.mono fun j hj => hj.1) (h.rt.fl.pat.mono fun j hj => hj.1)
    exact ⟨a, fun hc => R.not_own ht hyl (hc ▸ hV), hV⟩
  · exfalso
    obtain ⟨e1, e2⟩ := h.rt.gd X hG
    have hx : ∀ j, j ≠ l → (plc r α c t j).2 = M - rr w.1.col j := fun j hj => by rw [e2 j hj, e1, row_eq]; ring
    have := rr_one w.1.col l
    refine R.not_own ht hyl ⟨mem_palette _ l, h.rt.fl.xr, fun j hj hne => absurd (hx j hj) hne, h.mid, ?_, e1.le, .inl e1⟩
    show M - rr w.1.col l ≤ _
    rw [e1]; linarith

/-- After `267 · size` epochs there is a *Look* of the leader in a good view. -/
theorem seen (hu : u ≤ T) (hE : r.EpochsBetween (267 * SevenStartEnds.size δ w.1) s u) : ∃ t, s ≤ t ∧ t < u ∧ r.Looks t l ∧
    tgt r α c t l = plc r α c t l ∧ ∃ a, a ≠ w.1.col l ∧ Vw w.1.col (plc r α c t) l M a := by
  obtain ⟨t, t1, t2, t3, t4⟩ := seen_in R.D R.S R.op hu hE
  have hyl := (R.S.look t3).1
  refine ⟨t, t1, t2, t3, hyl, R.good (by omega) hyl (t4.resolve_left ?_)⟩
  rintro ⟨H, -, -, b, l₁, h1, h2⟩
  obtain ⟨rfl, rfl⟩ := R.S.third h1
  exact h2 (R.co t (by omega)).mid

/-- **Followers of other colours never sink.** -/
theorem mono (hf : f ≠ l) (hc : w.1.col f ≠ w.1.col l) (hst : s ≤ t) (ht : t ≤ T) :
    (plc r α c s f).2 ≤ (plc r α c t f).2 ∧ (tgt r α c s f).2 ≤ (tgt r α c t f).2 := by
  induction t, hst using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ t _ ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    have h1 := (R.co t (by omega)).rise hf hc
    have h2 := (R.co (t + 1) ht).rise hf hc
    rcases ev R.S t with ⟨hy, hm, -⟩ | ⟨i, -, hyi, hx, hy, -⟩
    · exact ⟨i1.trans (hm.ge le_rfl h1), by rw [hy]; exact i2⟩
    · refine ⟨by rw [hx]; exact i1, i2.trans ?_⟩
      by_cases hfi : f = i
      · rw [hx] at h2; rw [hfi, hyi, ← hfi]; exact h2
      · rw [hy f hfi]

/-- The leader never rises. -/
theorem sinks (hst : s ≤ t) (ht : t ≤ T) :
    (plc r α c t l).2 ≤ (plc r α c s l).2 ∧ (tgt r α c t l).2 ≤ (tgt r α c s l).2 := by
  induction t, hst using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ t _ ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    have h1 := (R.co t (by omega)).ul
    have h2 := (R.co (t + 1) ht).ul
    rcases ev R.S t with ⟨hy, hm, -⟩ | ⟨i, -, hyi, hx, hy, -⟩
    · exact ⟨(hm.le le_rfl h1).trans i1, by rw [hy]; exact i2⟩
    · refine ⟨by rw [hx]; exact i1, le_trans ?_ i2⟩
      by_cases hli : l = i
      · rw [hx] at h2; rw [← hli] at hyi; rw [hyi]; exact h2
      · rw [hy l hli]

/-- A follower of another colour that is off its row was off before. -/
theorem was_off (hf : f ≠ l) (hc : w.1.col f ≠ w.1.col l) (hst : s ≤ t) (ht : t ≤ T)
    (h : (plc r α c t f).2 ≠ M - rr w.1.col f) : (plc r α c s f).2 ≠ M - rr w.1.col f := fun h' =>
  h (le_antisymm ((R.co t ht).rt.fl.xr f hf).2 (h' ▸ (R.mono hf hc hst ht).1))

/-- **While a follower of another colour is off its row, no follower leaves its row.** -/
theorem offs_back (hf : f ≠ l) (hc : w.1.col f ≠ w.1.col l) (hst : s ≤ t) (ht : t ≤ T)
    (h : (plc r α c t f).2 ≠ M - rr w.1.col f) (hg : g ≠ l) (hx : (plc r α c s g).2 = M - rr w.1.col g) :
    (plc r α c t g).2 = M - rr w.1.col g := by
  have key : ∀ v, s ≤ v → v ≤ t → (plc r α c v g).2 = M - rr w.1.col g := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => exact fun _ => hx
    | succ v hv ih =>
      intro hvt
      have ih := ih (by omega)
      have h1 := (R.co v (by omega)).nn f hf hc (R.was_off hf hc (by omega) ht h) g hg
      have h2 := ((R.co v (by omega)).rt.fl.yr g hg).2
      rcases ev R.S v with ⟨-, hm, -⟩ | ⟨i, -, -, hx, -, -⟩
      · exact le_antisymm (hm.le ih.le h2) (hm.ge ih.ge (ih ▸ h1))
      · rw [hx]; exact ih
  exact key t hst le_rfl

/-- **A good view stays good**, for the colour `a` of a follower `f` off its row, as long as the leader has a place for it. -/
theorem keep (hf : f ≠ l) (hc : w.1.col f ≠ w.1.col l) (hst : s ≤ t) (ht : t ≤ T) (h : (plc r α c t f).2 ≠ M - rr w.1.col f)
    (hV : Vw w.1.col (plc r α c s) l M a) (hlo : M - rk (palette w.1.col) a ≤ (plc r α c t l).2)
    (hpl : (plc r α c t l).2 = M + 1 / 2 ∨ (plc r α c t l).2 = M - rk (palette w.1.col) a ∨
      ∃ f, f ≠ l ∧ w.1.col f = a ∧ (plc r α c t f).2 = M - rk (palette w.1.col) a - 1 / 4) :
    Vw w.1.col (plc r α c t) l M a := by
  have h1 := R.co t ht
  refine ⟨hV.mem, h1.rt.fl.xr, fun j hj hne => ?_, h1.mid, hlo, (R.sinks hst ht).1.trans hV.hi, hpl⟩
  obtain ⟨b1, b2⟩ := hV.off j hj fun hx => hne (R.offs_back hf hc hst ht h hj hx)
  exact ⟨b1, b2.congr hj (cols R.S R.D s t)⟩

/-- **No complete call after two epochs**: a good view opens the gate of every follower that calls, and it goes up. -/
theorem no_full (hyl : tgt r α c s l = plc r α c s l) (hV : Vw w.1.col (plc r α c s) l M a) (hE : r.EpochsBetween 2 s t) (ht : t ≤ T)
    (hf : f ≠ l) (hc : w.1.col f ≠ w.1.col l) : (plc r α c t f).2 ≠ M - rr w.1.col f - 1 / 4 := by
  intro hx
  obtain ⟨u, h1, h2⟩ := epochs_add 1 (b := 1) hE
  have h2' := epochs_le h2
  have full : ∀ v, v ≤ t → (plc r α c v f).2 = M - rr w.1.col f - 1 / 4 := fun v hv =>
    le_antisymm (hx ▸ (R.mono hf hc hv ht).1) ((R.co v (by omega)).rt.fl.xr f hf).1
  have offf : ∀ v, v ≤ t → (plc r α c v f).2 ≠ M - rr w.1.col f := fun v hv => by rw [full v hv]; intro h; linarith
  have hst := (epochs_le h1).trans h2'
  have ea : w.1.col f = a := (hV.off f hf (offf s hst)).1
  have er : (rr w.1.col f : ℝ) = rk (palette w.1.col) a := by unfold rr; rw [ea]
  have key : ∀ v, s ≤ v → v ≤ t → M - rk (palette w.1.col) a ≤ (plc r α c v l).2 ∧ M - rk (palette w.1.col) a ≤ (tgt r α c v l).2 := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => exact fun _ => ⟨hV.lo, by rw [hyl]; exact hV.lo⟩
    | succ v hv ih =>
      intro hvt
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases ev R.S v with ⟨hy, hm, -⟩ | ⟨i, -, hyi, hx', hy, hT⟩
      · exact ⟨hm.ge i1 i2, by rw [hy]; exact i2⟩
      · refine ⟨by rw [hx']; exact i1, ?_⟩
        by_cases hil : i = l
        · subst hil
          have X := R.ctx (show v ≤ T by omega)
          have hVv := R.keep hf hc hv (by omega) (offf v (by omega)) hV i1 (.inr (.inr ⟨f, hf, ea, by rw [full v (by omega), er]⟩))
          rcases lead_look X (R.co v (by omega)).mid R.S.step_pos hT with ⟨h, -⟩ | ⟨-, h⟩
          · exact absurd (snd_of X.ho X.hn X.tw X.hc X.hl hVv) h
          · exact (h M a hVv).2.1
        · rw [hy l (Ne.symm hil)]; exact i2
  obtain ⟨t₁, a1, a2, a3⟩ := SevenQuiet.looks_in h1 f
  obtain ⟨t₂, b1, b2, b3⟩ := SevenQuiet.looks_in h2 f
  have X := R.ctx (show t₁ ≤ T by omega)
  have hV₁ := R.keep hf hc a1 (by omega) (offf t₁ (by omega)) hV (key t₁ a1 (by omega)).1
    (.inr (.inr ⟨f, hf, ea, by rw [full t₁ (by omega), er]⟩))
  have hup : M - rr w.1.col f - 1 / 4 < (tgt r α c (t₁ + 1) f).2 := by
    have hρ := R.S.step_pos
    rcases (foll_look X (R.co t₁ (by omega)).mid hf hV₁.pat hρ (R.S.look a3).2.2).2 with ⟨-, h | ⟨h, -⟩⟩ | ⟨-, -, -, h | h⟩ | ⟨h, -⟩
    · exact absurd hV₁ (h a)
    · exact absurd h.1 hc
    · rw [h]; linarith
    · rw [full t₁ (by omega)] at h; linarith
    · exact absurd h.1 hc
  have h3 := (R.mono hf hc (show t₁ + 1 ≤ t₂ by omega) (by omega)).2
  rw [(R.S.look b3).1, full t₂ (by omega)] at h3
  linarith

/-- **The leader waits while a follower of another colour is on its way to its row**: it is at `Ξ` or on the row of `a`, and no call is
complete. -/
theorem station (hf : f ≠ l) (hc : w.1.col f ≠ w.1.col l) (hst : s ≤ t) (ht : t ≤ T) (h : (plc r α c t f).2 ≠ M - rr w.1.col f)
    (hyl : tgt r α c s l = plc r α c s l) (hV : Vw w.1.col (plc r α c s) l M a)
    (hnf : ∀ v, s ≤ v → v ≤ t → ∀ g, g ≠ l → w.1.col g ≠ w.1.col l → (plc r α c v g).2 ≠ M - rr w.1.col g - 1 / 4) :
    Vw w.1.col (plc r α c t) l M a := by
  have ea : w.1.col f = a := (hV.off f hf (R.was_off hf hc hst ht h)).1
  have nf : ∀ v, s ≤ v → v ≤ t → ∀ g, g ≠ l → w.1.col g = a → (plc r α c v g).2 ≠ M - rk (palette w.1.col) a - 1 / 4 :=
    fun v h1 h2 g hg hga => by
      have := hnf v h1 h2 g hg (by rw [hga, ← ea]; exact hc)
      unfold rr at this; rwa [hga] at this
  have hpl : (plc r α c s l).2 = M + 1 / 2 ∨ (plc r α c s l).2 = M - rk (palette w.1.col) a := by
    rcases hV.pl with h' | h' | ⟨g, hg, hga, h'⟩
    · exact .inl h'
    · exact .inr h'
    · exact absurd h' (nf s le_rfl hst g hg hga)
  have key : ∀ v, s ≤ v → v ≤ t → plc r α c v l = plc r α c s l ∧ tgt r α c v l = plc r α c s l := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, hyl⟩
    | succ v hv ih =>
      intro hvt
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases ev R.S v with ⟨hy, hm, -⟩ | ⟨i, -, -, hx', hy, hT⟩
      · exact ⟨(hm.fix (i2.trans i1.symm)).trans i1, by rw [hy]; exact i2⟩
      · refine ⟨by rw [hx']; exact i1, ?_⟩
        by_cases hil : i = l
        · subst hil
          have X := R.ctx (show v ≤ T by omega)
          have hVv := R.keep hf hc hv (by omega) (R.was_off hf hc (by omega) ht h) hV (by rw [i1]; exact hV.lo)
            (by rw [i1]; exact hpl.imp_right .inl)
          rcases lead_look X (R.co v (by omega)).mid R.S.step_pos hT with ⟨h, -⟩ | ⟨-, h⟩
          · exact absurd (snd_of X.ho X.hn X.tw X.hc X.hl hVv) h
          · exact ((h M a hVv).2.2.2 (nf v hv (by omega))).trans i1
        · rw [hy l (Ne.symm hil)]; exact i2
  exact R.keep hf hc hst ht h hV (by rw [(key t hst le_rfl).1]; exact hV.lo) (by rw [(key t hst le_rfl).1]; exact hpl.imp_right .inl)

/-- **In `N` epochs of such a stretch a follower of another colour comes `N` steps nearer to its row.** -/
theorem climbs (hf : f ≠ l) (hc : w.1.col f ≠ w.1.col l) (ht : t ≤ T)
    (hV : ∀ v, s ≤ v → v ≤ t → Vw w.1.col (plc r α c v) l M a) : ∀ (N : ℕ) {u v : ℕ}, s ≤ u → v ≤ t → r.EpochsBetween N u v →
    (tgt r α c v f).2 = M - rr w.1.col f ∨ (tgt r α c u f).2 + N * (δ / α) ≤ (tgt r α c v f).2 := by
  intro N
  induction N with
  | zero =>
    intro u v hu hv hE
    right
    have := (R.mono hf hc (epochs_le hE) (by omega)).2
    push_cast; linarith
  | succ N ih =>
    intro u v hu hv hE
    obtain ⟨u', h1, h2⟩ := epochs_add 1 (show r.EpochsBetween (1 + N) u v by rwa [Nat.add_comm])
    have h1' := epochs_le h1
    have h2' := epochs_le h2
    rcases ih (by omega) hv h2 with h | h
    · exact .inl h
    obtain ⟨t₁, a1, a2, a3⟩ := SevenQuiet.looks_in h1 f
    have hV₁ := hV t₁ (by omega) (by omega)
    have m1 := (R.mono hf hc (show u ≤ t₁ by omega) (by omega)).2
    have m2 := (R.mono hf hc (show t₁ + 1 ≤ v by omega) (by omega)).2
    have m3 := (R.mono hf hc (show t₁ + 1 ≤ u' by omega) (by omega)).2
    rcases (foll_look (R.ctx (show t₁ ≤ T by omega)) hV₁.mid hf hV₁.pat R.S.step_pos (R.S.look a3).2.2).2 with
      ⟨-, h' | ⟨h', -⟩⟩ | ⟨-, -, -, h' | h'⟩ | ⟨h', -⟩
    · exact absurd hV₁ (h' a)
    · exact absurd h'.1 hc
    · exact .inl (le_antisymm ((R.co v (by omega)).rt.fl.yr f hf).2 (h' ▸ m2))
    · right
      rw [(R.S.look a3).1] at m1
      push_cast; linarith
    · exact absurd h'.1 hc

/-- **All followers of other colours are on their rows in time.** -/
theorem settled (hyl : tgt r α c s l = plc r α c s l) (hV : Vw w.1.col (plc r α c s) l M a)
    (hnf : ∀ v, s ≤ v → v ≤ T → ∀ g, g ≠ l → w.1.col g ≠ w.1.col l → (plc r α c v g).2 ≠ M - rr w.1.col g - 1 / 4)
    (hN : 1 / 4 < N * (δ / α)) (hE : r.EpochsBetween (N + 1) s t) (ht : t ≤ T) (hf : f ≠ l) (hc : w.1.col f ≠ w.1.col l) :
    (plc r α c t f).2 = M - rr w.1.col f := by
  by_contra hoff
  have hVv : ∀ v, s ≤ v → v ≤ t → Vw w.1.col (plc r α c v) l M a := fun v h1 h2 =>
    R.station hf hc h1 (by omega) (R.was_off hf hc h2 ht hoff) hyl hV fun u u1 u2 => hnf u u1 (by omega)
  obtain ⟨u, h1, h2⟩ := epochs_add N hE
  have h2' := epochs_le h2
  obtain ⟨t₁, a1, a2, a3⟩ := SevenQuiet.looks_in h2 f
  rcases R.climbs hf hc ht hVv N le_rfl h2' h1 with h | h
  · have m1 := (R.mono hf hc a1 (by omega)).2
    have m2 := (R.mono hf hc (show t₁ ≤ t by omega) ht).1
    rw [(R.S.look a3).1, h] at m1
    exact hoff (le_antisymm ((R.co t ht).rt.fl.xr f hf).2 (m1.trans m2))
  · have := ((R.co s (by have := epochs_le h1; omega)).rt.fl.yr f hf).1
    have := ((R.co u (by omega)).rt.fl.yr f hf).2
    linarith

/-- **A good view then** has the leader on the row of another colour and all followers on their rows. -/
theorem on_row (ht : t ≤ T) (hyl : tgt r α c t l = plc r α c t l) (hc : a ≠ w.1.col l) (hV : Vw w.1.col (plc r α c t) l M a)
    (hx : ∀ f, f ≠ l → w.1.col f ≠ w.1.col l → (plc r α c t f).2 = M - rr w.1.col f) :
    (∀ f, f ≠ l → (plc r α c t f).2 = M - rr w.1.col f) ∧ (plc r α c t l).2 = M - rk (palette w.1.col) a := by
  have all : ∀ f, f ≠ l → (plc r α c t f).2 = M - rr w.1.col f := fun f hf => by
    by_contra hne
    exact hne (hx f hf (by rw [(hV.off f hf hne).1]; exact hc))
  refine ⟨all, ?_⟩
  rcases hV.pl with h | h | ⟨f, hf, hfa, h⟩
  · exact absurd ((R.co t ht).vw_of hV all (.inl h)) (R.not_own ht hyl)
  · exact h
  · have := all f hf
    unfold rr at this
    rw [hfa, h] at this
    linarith

/-- **Two epochs after such a view there is no other one**: the closest follower of the colour of the leader calls, and the leader does
not come. -/
theorem no_more (hyl : tgt r α c s l = plc r α c s l) (hc : a ≠ w.1.col l) (hV : Vw w.1.col (plc r α c s) l M a)
    (hx : ∀ v, s ≤ v → v ≤ T → ∀ f, f ≠ l → w.1.col f ≠ w.1.col l → (plc r α c v f).2 = M - rr w.1.col f)
    (hE : r.EpochsBetween 2 s t) (ht : t ≤ T) (hyt : tgt r α c t l = plc r α c t l) {b : Fin w.1.m} (hb : b ≠ w.1.col l) :
    ¬ Vw w.1.col (plc r α c t) l M b := by
  intro hW
  have hst := epochs_le hE
  obtain ⟨s1, s2⟩ := R.on_row (by omega) hyl hc hV (hx s le_rfl (by omega))
  obtain ⟨t1, t2⟩ := R.on_row ht hyt hb hW (hx t hst ht)
  -- the leader has not moved
  have hab : (plc r α c t l).2 = (plc r α c s l).2 := by
    by_contra hne
    have hlt := lt_of_le_of_ne (R.sinks hst ht).1 hne
    have hgap : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) b := by
      have : (rk (palette w.1.col) a : ℝ) < rk (palette w.1.col) b := by rw [s2, t2] at hlt; linarith
      exact_mod_cast this
    obtain ⟨j, hj, hjb⟩ := has_foll w.2.2.2 l hW.mem
    have key : ∀ v, s ≤ v → v ≤ t → (plc r α c v l).2 = (plc r α c s l).2 ∧ (tgt r α c v l).2 = (plc r α c s l).2 := by
      intro v hv
      induction v, hv using Nat.le_induction with
      | base => exact fun _ => ⟨rfl, by rw [hyl]⟩
      | succ v hv ih =>
        intro hvt
        obtain ⟨i1, i2⟩ := ih (by omega)
        rcases ev R.S v with ⟨hy, hm, -⟩ | ⟨i, -, hyi, hx', hy, hT⟩
        · exact ⟨le_antisymm (hm.le i1.le i2.le) (hm.ge i1.ge i2.ge), by rw [hy]; exact i2⟩
        · refine ⟨by rw [hx']; exact i1, ?_⟩
          by_cases hil : i = l
          · subst hil
            have X := R.ctx (show v ≤ T by omega)
            rcases lead_look X (R.co v (by omega)).mid R.S.step_pos hT with ⟨-, ⟨-, h⟩ | ⟨-, -, h⟩⟩ | ⟨h, h'⟩
            · exact h.trans i1
            · have h1 := h j hj
              have h2 := ((R.co v (by omega)).rt.fl.xr j hj).2
              have h3 : (rr w.1.col j : ℝ) = rk (palette w.1.col) b := by unfold rr; rw [hjb]
              rw [i1, s2] at h1; linarith
            · obtain ⟨a', ha', hV'⟩ := R.good (by omega) hyi h
              refine (congrArg Prod.snd ((h' M a' hV').2.2.2 fun f hf hfa hfx => ?_)).trans i1
              have := hx v hv (by omega) f hf (by rw [hfa]; exact ha')
              unfold rr at this
              rw [hfa, hfx] at this; linarith
          · rw [hy l (Ne.symm hil)]; exact i2
    exact hne (key t hst le_rfl).1
  have lx : ∀ v, s ≤ v → v ≤ t → (plc r α c v l).2 = M - rk (palette w.1.col) a := fun v h1 h2 =>
    (le_antisymm (R.sinks h1 (by omega)).1 (hab ▸ (R.sinks h2 ht).1)).trans s2
  have hne : ∀ {j : Fin w.1.n}, w.1.col j = w.1.col l → M - (rk (palette w.1.col) a : ℝ) ≠ M - rr w.1.col j := fun {j} hj h => by
    have : rk (palette w.1.col) a = rk (palette w.1.col) (w.1.col l) := by
      have h : (rk (palette w.1.col) a : ℝ) = rr w.1.col j := by linarith
      unfold rr at h; rw [hj] at h; exact_mod_cast h
    exact hc (rk_inj hV.mem (mem_palette _ l) this)
  -- the followers of the colour of the leader do not go up
  have low : ∀ v, s ≤ v → v ≤ t → ∀ h, h ≠ l → w.1.col h = w.1.col l → (tgt r α c v h).2 ≤ (plc r α c v h).2 ∧
      ((plc r α c v h).2 ≠ M - rr w.1.col h → Cls w.1.col (plc r α c v) l h) := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => exact fun _ h hh _ => ⟨by rw [s1 h hh]; exact ((R.co s (by omega)).rt.fl.yr h hh).2, fun h' => absurd (s1 h hh) h'⟩
    | succ v hv ih =>
      intro hvt h hh hhc
      obtain ⟨i1, i2⟩ := ih (by omega) h hh hhc
      have hC := R.co v (by omega)
      rcases ev R.S v with ⟨hy, hm, -⟩ | ⟨i, -, hyi, hx', hy, hT⟩
      · refine ⟨by rw [hy]; exact hm.ge i1 le_rfl, fun hoff => Cls.congr ?_ hh (cols R.S R.D v (v + 1))⟩
        by_cases hxv : (plc r α c v h).2 = M - rr w.1.col h
        · refine (hC.dn hh (lt_of_le_of_ne i1 fun h' => hoff ?_)).2
          exact le_antisymm (hm.le hxv.le (h'.trans hxv).le) (hm.ge hxv.ge (h'.trans hxv).ge)
        · exact i2 hxv
      · rw [hx']
        refine ⟨?_, i2⟩
        by_cases hhi : h = i
        · subst hhi
          rcases (foll_look (R.ctx (show v ≤ T by omega)) hC.mid hh hC.rt.fl.pat R.S.step_pos hT).2 with ⟨h', -⟩ | ⟨h1, h2, h3, -⟩ | ⟨-, -, -, h', -⟩
          · rw [h']
          · by_cases hxv : (plc r α c v h).2 = M - rr w.1.col h
            · rw [hxv]; exact h3
            · exact absurd ⟨hhc, i2 hxv, by rw [lx v hv (by omega)]; exact hne hhc⟩ h1
          · exact h'
        · rw [hy h hhi]; exact i1
  have stay : ∀ {u v : ℕ} {h : Fin w.1.n}, s ≤ u → u ≤ v → v ≤ t → h ≠ l → w.1.col h = w.1.col l →
      (tgt r α c u h).2 < M - rr w.1.col h → (tgt r α c v h).2 < M - rr w.1.col h ∧
        ((plc r α c u h).2 < M - rr w.1.col h → (plc r α c v h).2 < M - rr w.1.col h) := by
    intro u v h hu huv
    induction v, huv using Nat.le_induction with
    | base => exact fun _ _ _ h' => ⟨h', id⟩
    | succ v huv ih =>
      intro hvt hh hhc hlt
      obtain ⟨i1, i2⟩ := ih (by omega) hh hhc hlt
      have h1 := (low (v + 1) (by omega) hvt h hh hhc).1
      rcases ev R.S v with ⟨hy, hm, -⟩ | ⟨i, -, hyi, hx', hy, -⟩
      · refine ⟨by rw [hy]; exact i1, fun h2 => ?_⟩
        exact lt_of_le_of_lt (hm.le (le_max_left _ (tgt r α c v h).2) (le_max_right _ _)) (max_lt (i2 h2) i1)
      · refine ⟨?_, fun h2 => by rw [hx']; exact i2 h2⟩
        by_cases hhi : h = i
        · subst hhi; rw [hx', ← hyi] at h1; exact lt_of_le_of_lt h1 i1
        · rw [hy h hhi]; exact i1
  obtain ⟨u, h1, h2⟩ := epochs_add 1 (b := 1) hE
  have h2' := epochs_le h2
  -- a closest follower of the colour of the leader
  obtain ⟨g, hg, hgc, hgm⟩ : ∃ g, g ≠ l ∧ w.1.col g = w.1.col l ∧ ∀ v, Cls w.1.col (plc r α c v) l g := by
    obtain ⟨q, hq, hqc⟩ := w.2.2.2 l
    obtain ⟨g, hg, hgm⟩ := Finset.exists_min_image (Finset.univ.filter fun g => g ≠ l ∧ w.1.col g = w.1.col l)
      (fun g => |(plc r α c s g).1|) ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq, hqc⟩⟩
    obtain ⟨-, g1, g2⟩ := Finset.mem_filter.1 hg
    exact ⟨g, g1, g2, fun v => Cls.congr (x := plc r α c s) (fun j hj hjc =>
      hgm j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, hjc.trans g2⟩)) g1 (cols R.S R.D s v)⟩
  obtain ⟨t₁, a1, a2, a3⟩ := SevenQuiet.looks_in h1 g
  obtain ⟨h, hh, hhc, hlt⟩ : ∃ h, h ≠ l ∧ w.1.col h = w.1.col l ∧ (tgt r α c (t₁ + 1) h).2 < M - rr w.1.col h := by
    have hC := R.co t₁ (by omega)
    by_cases hall : ∀ h, h ≠ l → (plc r α c t₁ h).2 = M - rr w.1.col h
    · have hl₁ := lx t₁ a1 (by omega)
      have hV₁ : Vw w.1.col (plc r α c t₁) l M a := ⟨hV.mem, hC.rt.fl.xr, fun j hj hne => absurd (hall j hj) hne, hC.mid, hl₁.ge,
        (R.sinks a1 (by omega)).1.trans hV.hi, .inr (.inl hl₁)⟩
      have hN : Nd w.1.col (plc r α c t₁) l g M := ⟨hgc, hgm t₁, by rw [hl₁]; exact hne hgc⟩
      rcases (foll_look (R.ctx (show t₁ ≤ T by omega)) hC.mid hg hC.rt.fl.pat R.S.step_pos (R.S.look a3).2.2).2 with
        ⟨-, h' | ⟨-, h'⟩⟩ | ⟨h', -⟩ | ⟨-, -, -, -, h'⟩
      · exact absurd hV₁ (h' a)
      · exact absurd ⟨fun j hj _ => hall j hj, .inr ⟨_, rk_pos hV.mem, rk_le _ _, hl₁⟩⟩ h'
      · exact absurd hN h'
      · exact ⟨g, hg, hgc, by have := h' (hall g hg); rwa [hall g hg] at this⟩
    · push Not at hall
      obtain ⟨h, hh, hoff⟩ := hall
      have hhc : w.1.col h = w.1.col l := by_contra fun h' => hoff (hx t₁ a1 (by omega) h hh h')
      refine ⟨h, hh, hhc, lt_of_le_of_lt (low (t₁ + 1) (by omega) (by omega) h hh hhc).1 ?_⟩
      rw [(R.S.look a3).2.1]
      exact lt_of_le_of_ne (hC.rt.fl.xr h hh).2 hoff
  obtain ⟨t₂, b1, b2, b3⟩ := SevenQuiet.looks_in h2 h
  have k1 := (stay (show s ≤ t₁ + 1 by omega) (show t₁ + 1 ≤ t₂ by omega) (by omega) hh hhc hlt).1
  have k2 := (stay (show s ≤ t₂ by omega) b2.le le_rfl hh hhc k1).2 (by rw [← (R.S.look b3).1]; exact k1)
  exact k2.ne (t1 h hh)

/-- **The leader leaves the middle column in time.** -/
theorem ends (hN : 1 / 4 < N * (δ / α))
    (hE : r.EpochsBetween (267 * SevenStartEnds.size δ w.1 + (2 + (267 * SevenStartEnds.size δ w.1 + ((N + 1) +
      (267 * SevenStartEnds.size δ w.1 + (2 + 267 * SevenStartEnds.size δ w.1)))))) 0 T) : False := by
  obtain ⟨u₁, h1, hE⟩ := epochs_add _ hE
  obtain ⟨u₂, h2, hE⟩ := epochs_add _ hE
  obtain ⟨u₃, h3, hE⟩ := epochs_add _ hE
  obtain ⟨u₄, h4, hE⟩ := epochs_add _ hE
  obtain ⟨u₅, h5, hE⟩ := epochs_add _ hE
  obtain ⟨u₆, h6, h7⟩ := epochs_add _ hE
  have o1 := epochs_le h1
  have o2 := epochs_le h2
  have o3 := epochs_le h3
  have o4 := epochs_le h4
  have o5 := epochs_le h5
  have o6 := epochs_le h6
  have o7 := epochs_le h7
  obtain ⟨s₀, a1, a2, -, a4, a, ha, hV₀⟩ := R.seen (by omega) h1
  obtain ⟨s₁, b1, b2, -, b4, b, hb, hV₁⟩ := R.seen (by omega) h3
  have hnf : ∀ v, s₁ ≤ v → v ≤ T → ∀ g, g ≠ l → w.1.col g ≠ w.1.col l → (plc r α c v g).2 ≠ M - rr w.1.col g - 1 / 4 :=
    fun v v1 v2 g hg hgc => R.no_full a4 hV₀ (epochs_later (epochs_earlier a2.le h2) (by omega)) v2 hg hgc
  have hx : ∀ v, u₄ ≤ v → v ≤ T → ∀ f, f ≠ l → w.1.col f ≠ w.1.col l → (plc r α c v f).2 = M - rr w.1.col f :=
    fun v v1 v2 f hf hfc => R.settled b4 hV₁ hnf hN (epochs_later (epochs_earlier b2.le h4) v1) v2 hf hfc
  obtain ⟨s₂, c1, c2, -, c4, d, hd, hV₂⟩ := R.seen (by omega) h5
  obtain ⟨s₃, d1, d2, -, d4, d', hd', hV₃⟩ := R.seen le_rfl h7
  exact R.no_more c4 hd hV₂ (fun v v1 v2 => hx v (by omega) v2) (epochs_later (epochs_earlier c2.le h6) d1) d2.le d4 hd' hV₃

end Stays

end runs

/-! ## The start is over -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c L M : ℝ} {l : Fin w.1.n} {e : Fin w.1.n ≃ Fin w.1.n}
  {s t T : ℕ}

/-- **An open run without a pattern at the start**: no pattern comes up as long as the leader is on the middle column. -/
theorem np_run (D : Odds r α c l) (S : SevenQuiet.Solo r α c e l) (hO : ∀ u ≤ T, ¬ Over r α c u) (h0 : (plc r α c 0 l).1 = 0)
    (hP : ∀ M, ¬ Pat w.1.col (plc r α c 0) (fun j => j ≠ l) M) (hL : ∀ j, L ≤ (plc r α c 0 j).2) (ht : t ≤ T) :
    Np w.1.col (plc r α c t) (tgt r α c t) l L ∨ ∃ s ≤ t, Off w.1.col (plc r α c s) (tgt r α c s) l L := by
  induction t with
  | zero =>
    exact .inl ⟨h0, hP, .inl ⟨fun j _ => by rw [D.idle0], fun j _ => hL j, h0, .inr (.inl (by rw [D.idle0]))⟩⟩
  | succ t ih =>
    rcases ih (by omega) with h | ⟨s, hs, h⟩
    · rcases h.step (D.open_ctx S hO (show t ≤ T by omega)).2 (D.open_ctx S hO ht).2 (cols S D t (t + 1))
        (SevenSpan.run_units D.adm D.n5 D.two (D.framed t)) (fun V h => hO _ ht (D.over_of_calm h)) with h | h
      · exact .inl h
      · exact .inr ⟨t + 1, le_rfl, h⟩
    · exact .inr ⟨s, by omega, h⟩

/-- **An open run with a pattern at the start** keeps it as long as the leader is on the middle column. -/
theorem co_run (D : Odds r α c l) (S : SevenQuiet.Solo r α c e l) (hO : ∀ u ≤ T, ¬ Over r α c u) (h0 : (plc r α c 0 l).1 = 0)
    (hP : Pat w.1.col (plc r α c 0) (fun j => j ≠ l) M) (hL : ∀ j, L ≤ (plc r α c 0 j).2) :
    ∀ t ≤ T, (∀ s ≤ t, Co w.1.col (plc r α c s) (tgt r α c s) l L M) ∨ ∃ s ≤ t, Off w.1.col (plc r α c s) (tgt r α c s) l L := by
  intro t
  induction t with
  | zero =>
    refine fun _ => .inl fun s hs => ?_
    obtain rfl : s = 0 := by omega
    have hi := D.idle0
    refine ⟨⟨⟨hP.1, by rw [hi]; exact hP.1, fun j hj => (hL j).trans (hP.1 j hj).2, fun j _ => by rw [hi], fun j g hj hg a b => ?_⟩,
      fun j _ hlt => ?_, .inl ⟨h0, .inr (by rw [hi])⟩⟩, h0, .inr (by rw [hi]), by rw [hi], fun f _ _ _ j _ => by rw [hi],
      fun j _ _ _ hlt => ?_⟩
    · rw [hi, or_self] at a b; exact hP.2 j g hj hg a b
    · rw [hi] at hlt; exact absurd hlt (lt_irrefl _)
    · rw [hi] at hlt; exact absurd hlt (lt_irrefl _)
  | succ t ih =>
    intro ht
    rcases ih (by omega) with h | ⟨s, hs, h⟩
    swap
    · exact .inr ⟨s, by omega, h⟩
    have R : Stays r α c l e L M t := ⟨D, S, fun u hu => hO u (by omega), h⟩
    have X := R.ctx le_rfl
    have hC := h t le_rfl
    have hab := cols S D t (t + 1)
    have ext : Co w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) l L M →
        ∀ s ≤ t + 1, Co w.1.col (plc r α c s) (tgt r α c s) l L M := fun h' s hs => by
      rcases Nat.lt_or_ge t s with h1 | h1
      · obtain rfl : s = t + 1 := by omega
        exact h'
      · exact h s h1
    rcases ev S t with ⟨hy, hm, -⟩ | ⟨i, -, hyi, hx, hy, hT⟩
    · by_cases h1 : (plc r α c (t + 1) l).1 = 0
      · exact .inl (ext (by rw [hy]; exact hC.move hab hm h1))
      · exact .inr ⟨t + 1, le_rfl, .inr ⟨h1, .inr ⟨M, by rw [hy]; exact hC.leave hab hm h1⟩⟩⟩
    · refine .inl (ext ?_)
      rw [hx]
      by_cases hil : i = l
      · subst hil
        exact hC.lead X S.step_pos hy hT fun hS => by
          obtain ⟨a, -, hV⟩ := R.good le_rfl hyi hS
          exact ⟨a, hV⟩
      · exact hC.foll X S.step_pos hil hy hT (look_of hT) hyi

/-- **Every start with the leader exactly on the middle column is over in `1342 · size` epochs.** -/
theorem mid_over (D : Odds r α c l) (h0 : (plc r α c 0 l).1 = 0) (hE : r.EpochsBetween (1342 * SevenStartEnds.size δ w.1) 0 T) :
    ∃ u ≤ T, Over r α c u := by
  by_contra hno
  have hO : ∀ u ≤ T, ¬ Over r α c u := fun u hu h => hno ⟨u, hu, h⟩
  obtain ⟨e, S⟩ := D.solo
  have hα : 0 < α := D.frame.1
  -- the spacing in steps
  have hN : 1 / 4 < (SevenStartEnds.size δ w.1 : ℝ) * (δ / α) := by
    have hF₀ : IsFrame w.1.n α c (Finset.univ.image (r.posAt 0)) := by rw [start_at D.adm]; exact D.frame
    have hb := spacing_budget (κ := (palette w.1.col).card) hα D.n5 (two_colours_le w)
      (spacing δ D.pos w r D.adm D.n5 D.two α c 0 (fun u hu => absurd hu (Nat.not_lt_zero u)) hF₀)
    have c1 := Nat.le_ceil (height w.1 / δ)
    have c2 := Nat.le_ceil (width w.1 / δ)
    rw [div_le_iff₀ D.pos] at c1 c2
    have hκα := mul_nonneg (Nat.cast_nonneg (palette w.1.col).card : (0 : ℝ) ≤ _) hα.le
    have hw : (0 : ℝ) ≤ ⌈width w.1 / δ⌉₊ * δ := mul_nonneg (Nat.cast_nonneg _) D.pos.le
    have e3 : (SevenStartEnds.size δ w.1 : ℝ) = ⌈height w.1 / δ⌉₊ + ⌈width w.1 / δ⌉₊ := by
      unfold SevenStartEnds.size; push_cast; ring
    rw [← mul_div_assoc, lt_div_iff₀ hα, e3]
    nlinarith
  have hz : 1 ≤ SevenStartEnds.size δ w.1 := Nat.one_le_iff_ne_zero.2 fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hN; norm_num at hN
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j => (plc r α c 0 j).2) ⟨l, Finset.mem_univ _⟩
  have hL : ∀ j, (plc r α c 0 j₀).2 ≤ (plc r α c 0 j).2 := fun j => hj₀ j (Finset.mem_univ _)
  obtain ⟨z, hzd⟩ : ∃ z, z = SevenStartEnds.size δ w.1 := ⟨_, rfl⟩
  rw [← hzd] at hE hz hN
  obtain ⟨T₁, h1, h2⟩ := epochs_add (267 * z + (2 + (267 * z + ((z + 1) + (267 * z + (2 + 267 * z)))))) (b := 1 + 267 * z)
    (epochs_fewer hE (by omega))
  have hT₁ := epochs_le h2
  have off : ∀ s ≤ T₁, ¬ Off w.1.col (plc r α c s) (tgt r α c s) l (plc r α c 0 j₀).2 := fun s hs h =>
    off_over D S hO h (hzd ▸ epochs_earlier hs h2)
  by_cases hP : ∃ M, Pat w.1.col (plc r α c 0) (fun j => j ≠ l) M
  · obtain ⟨M, hP⟩ := hP
    rcases co_run D S hO h0 hP hL T₁ hT₁ with h | ⟨s, hs, h⟩
    · exact Stays.ends ⟨D, S, fun u hu => hO u (by omega), h⟩ hN (hzd ▸ h1)
    · exact off s hs h
  · push Not at hP
    have h3 : r.EpochsBetween (267 * z) 0 T₁ := epochs_fewer h1 (by omega)
    rw [hzd] at h3
    obtain ⟨t, -, t2, t3, t4⟩ := seen_in D S hO hT₁ h3
    rcases np_run D S hO h0 hP hL (show t ≤ T by omega) with h | ⟨s, hs, h⟩
    · exact h.unseen (D.open_ctx S hO (by omega)).2 (S.look t3).1 t4
    · exact off s (by omega) h

/-- **`SevenOdd.PatternOver`, PROVED**, with the constant `1342`: the last class of odd starts in a frame. -/
theorem patternOver : SevenOdd.PatternOver := by
  refine ⟨1342, fun δ hδ w hn ho h2 r hr α c hF l hl hs T hE => ?_⟩
  unfold SevenOdd.Free at hs
  push Not at hs
  exact mid_over ⟨hδ, hr, hn, ho, h2, hF, hl⟩ hs.1 hE

/-- **Every start in a frame of an odd team with two colours is over in time**, no hypothesis on the places of the followers. -/
theorem over_from_frame : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
    ∀ T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) 0 T → ∃ u ≤ T, Over r α c u :=
  SevenOdd.over_of_pattern patternOver

open SevenRowGroups (Rich) in
open SevenRowsNear (OnRows) in
/-- **`PatternOver` with `Rich` and `OnRows` added**: the class that was searched first. -/
def RichPatternOver : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) →
  ∀ l, Leads (plc r α c 0) 0 l → ¬ SevenOdd.Free w.1.col (plc r α c 0) l →
  ∀ e, SevenQuiet.Solo r α c e l → Rich e w.1.col → ∀ Ξ, OnRows e w.1.col Ξ (plc r α c 0) →
  ∀ T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) 0 T → ∃ u ≤ T, Over r α c u

/-- It is a special case. -/
theorem richPatternOver : RichPatternOver := by
  obtain ⟨C, h⟩ := patternOver
  exact ⟨C, fun δ hδ w hn ho h2 r hr α c hF l hl hs _ _ _ _ _ => h δ hδ w hn ho h2 r hr α c hF l hl hs⟩

/-- **Every odd team of two colours that starts in a frame separates in time**, `n ≥ 5`, for OUR seventh revision of the program
(`SevenOdd.separates` has this for `FreeStart`). -/
theorem separates : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
    (∃ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start)) → (modelAt δ).Solves program w ∧
      ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1) := by
  obtain ⟨C₀, hf⟩ := over_from_frame
  obtain ⟨C₁, hc⟩ := SevenEvenClimb.overClean
  obtain ⟨C₂, hg⟩ := cleanServes
  refine ⟨C₀ + (27 * C₁ + C₂), fun δ hδ w hn ho h2 ⟨α, c, hF⟩ => ?_⟩
  have key : ETimeBound (axesAt δ) asyncGoal program w.1 w.junk ((C₀ + (27 * C₁ + C₂)) * epochs δ w.1) := by
    intro r hr T hE
    rw [add_mul, add_mul] at hE
    obtain ⟨T₁, e₁, hE⟩ := epochs_add _ hE
    obtain ⟨T₂, e₂, e₃⟩ := epochs_add _ hE
    have hsz : SevenStartEnds.size δ w.1 ≤ epochs δ w.1 := by
      unfold SevenStartEnds.size epochs
      exact Nat.le_mul_of_pos_left _ (by omega)
    obtain ⟨u, hu, hO⟩ := hf δ hδ w hn ho h2 r hr α c hF T₁ (epochs_fewer e₁ (Nat.mul_le_mul_left _ hsz))
    have hframed := p2_frame δ hδ w r hr hn h2 α c 0 (SevenFirstTargets.start_framed hr hn hF).1 u (Nat.zero_le u)
    have hκ := two_colours_le w
    have hH := height_nonneg w
    have hF₀ : IsFrame w.1.n α c (Finset.univ.image (r.posAt 0)) := by rw [start_at hr]; exact hF
    have hα := spacing δ hδ w r hr hn h2 α c 0 (fun s hs => absurd hs (Nat.not_lt_zero _)) hF₀
    have hα0 : 0 < α := hF.1
    have hb := spacing_budget (κ := (palette w.1.col).card) hα0 hn hκ hα
    have hκα := mul_nonneg (Nat.cast_nonneg (palette w.1.col).card : (0 : ℝ) ≤ _) hα0.le
    have clean : ∃ v ≤ T₂, Clean α c (r.posAt v) (aimAt r v) w.1.col := by
      have l₂ := epochs_le e₂
      by_cases hcl : ∃ v ≤ u, Clean α c (r.posAt v) (aimAt r v) w.1.col
      · obtain ⟨v, hv, h⟩ := hcl
        exact ⟨v, by omega, h⟩
      have hB := height_bounds w
      have ha : ∀ v ≤ u, ∀ i, (⨅ i, w.1.start i 1) - (3 * (palette w.1.col).card + 3) * α ≤ aimAt r v i 1 ∧
          aimAt r v i 1 ≤ (⨆ i, w.1.start i 1) + ((palette w.1.col).card + 1) * α := fun v hv =>
        SevenQuietOdd.spanOdd δ hδ w hn ho h2 r hr α c hF _ _ hB v fun s hs h => hcl ⟨s, by omega, h⟩
      have hpos := band hδ hr (A := (⨅ i, w.1.start i 1) - (3 * (palette w.1.col).card + 3) * α)
        (B := (⨆ i, w.1.start i 1) + ((palette w.1.col).card + 1) * α)
        (fun i => ⟨by nlinarith [(hB i).1], by nlinarith [(hB i).2]⟩) u fun s hs => ha s hs.le
      obtain ⟨v, -, hv, h⟩ := clean_of_over hc hδ hn h2 hr hframed hO (ha u le_rfl) hpos (by
        have e : height w.1 = (⨆ i, w.1.start i 1) - ⨅ i, w.1.start i 1 := rfl
        nlinarith) (epochs_earlier hu e₂)
      exact ⟨v, hv, h⟩
    obtain ⟨v, hv, h⟩ := clean
    exact hg δ hδ w hn h2 r hr α c v h hα T (epochs_earlier hv e₃)
  exact ⟨solves_of_time key, key⟩

end runs

/-! ## The new class is not empty -/

section nine

open SevenOdd (hue half_nine odd_nine)

/-- Nine robots: the leader `4` is exactly on the middle column at the height `0`, and every follower is on its row for `M = 0`. -/
def nineAt (i : Fin 9) : ℝ × ℝ := (((i : ℕ) : ℝ) - 4, if i = 4 then 0 else -(((hue i : ℕ) : ℝ) + 1))

/-- The world with these places and the colours `hue`. -/
def nineP : ColouredWorld := ⟨9, 2, hue, fun i => !₂[(nineAt i).1, (nineAt i).2]⟩

theorem nineP_shape : shape 9 1 0 nineP.start = nineAt := by
  funext i
  show shape 9 1 0 (fun i => !₂[(nineAt i).1, (nineAt i).2]) i = nineAt i
  unfold shape spot
  rw [fold_odd odd_nine]
  refine Prod.ext ?_ ?_ <;> simp

theorem nineP_cells (i : Fin 9) : FCol 9 i (nineAt i).1 := by
  unfold FCol nineAt
  rw [half_nine, base_odd odd_nine]
  by_cases h : i = 4
  · subst h
    refine .inl ⟨by norm_num, ?_⟩
    unfold Wide; norm_num
  · refine .inr ⟨fun h' => h (Fin.ext ?_), rfl⟩
    have : ((i : ℕ) : ℝ) = (4 : ℕ) := by push_cast; linarith
    exact_mod_cast this

theorem nineP_ok : nineP.WellFormed := by
  refine ⟨by show 0 < 9; norm_num, fun i j h => ?_, ?_⟩
  · have e : (nineAt i).1 = (nineAt j).1 := by
      have h0 : (!₂[(nineAt i).1, (nineAt i).2] : P) = !₂[(nineAt j).1, (nineAt j).2] := h
      simpa using congrArg (fun p : P => p 0) h0
    exact Fin.ext ((nineP_cells i).index (by norm_num) (e ▸ nineP_cells j))
  · show ∀ i : Fin 9, ∃ j, j ≠ i ∧ hue j = hue i
    decide

/-- **A start in a frame that is not `Free`**: `SevenOdd.separates` does not speak of it, and `separates` does. -/
theorem nineP_pattern : IsFrame 9 1 0 (Finset.univ.image nineP.start) ∧ Leads (shape 9 1 0 nineP.start) 0 (4 : Fin 9) ∧
    ¬ SevenOdd.Free nineP.col (shape 9 1 0 nineP.start) (4 : Fin 9) := by
  have hs := nineP_shape
  refine ⟨⟨one_pos, fun i hi => ⟨nineP.start ⟨i, hi⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩⟩, ?_, ?_⟩
  · have := nineP_cells ⟨i, hi⟩
    rw [← hs] at this
    exact this
  · rw [hs]
    refine ⟨(base_odd odd_nine).2 rfl, ?_⟩
    show Wide (((4 : ℕ) : ℝ) - 4) 0
    unfold Wide; norm_num
  · rw [hs]
    have hr : ∀ i : Fin 9, rr hue i = (hue i : ℕ) + 1 := by unfold rr palette rk; decide
    have hx : ∀ j : Fin 9, j ≠ 4 → (nineAt j).2 = 0 - rr hue j := fun j hj => by
      unfold nineAt; simp only; rw [ite_eq_right hj, hr]; push_cast; ring
    rintro (h | h)
    · exact h (by unfold nineAt; norm_num)
    · have hP : Pat hue nineAt (fun j => j ≠ 4 ∧ j ≠ 0) 0 :=
        ⟨fun j hj => by have := hx j hj.1; constructor <;> linarith, fun j g hj _ h1 _ => absurd (hx j hj.1) h1⟩
      exact h (0 : Fin 9) (by decide : (0 : Fin 9) ≠ 4) 0 hP

end nine

end SevenOddPattern

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
